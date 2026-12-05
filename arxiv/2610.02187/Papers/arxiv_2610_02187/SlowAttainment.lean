module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Minimal
   Experiments for Robust Stabilization: Information, Spectral Geometry, and Duration",
   arXiv:2610.02187 (v1), https://arxiv.org/abs/2610.02187v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LeastSingularValue
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2610_02187.Model
public import Papers.arxiv_2610_02187.SlowAttainmentEuler
public import Papers.arxiv_2610_02187.SlowHoldGramian
public import Papers.arxiv_2610_02187.SlowObstruction
public import Papers.arxiv_2610_02187.Tolerance
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Basic

import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Optimization.Control.Controllability.Gramian
import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Slow-Plant Hold Attainment and Perturbation Bounds

This module formalizes continuous-time Bass stabilization, hold-sequence trajectory and regressor
perturbation bounds, discrete Lyapunov certification, and constant-order tolerance attainment
(`slow_hold_attainment`) from Section 5 (`main.tex` line 54) and Appendix H
(`\label{app:duration}`, `main.tex` line 101) of Peregudin and Dinh (`arXiv:2610.02187v1`).

## Main declarations

- `exists_continuous_stabilizing_certificate`: continuous-time Bass stabilization via the shifted
  infinite-horizon controllability Gramian inverse.
- `slow_hold_traj_perturb_le`, `compatible_block_sub_le`, `slow_hold_perturbed_regressor_lower`,
  `slow_hold_subtraction_identity`, `slow_hold_param_error_le`,
  `slow_hold_discrete_lyapunov_cert`, `slow_hold_attainment`: perturbation bounds and uniform
  constant-order hold attainment.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_02187

open Matrix Filter Topology
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### 1. Continuous-Time Bass Stabilization -/

section ContinuousBass

lemma l2VecNormC_map_ofReal_mulVec_le {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℂ) :
    l2VecNormC ((G.map (algebraMap ℝ ℂ)) *ᵥ v) ≤ ‖G‖ * l2VecNormC v := by
  let vr : Fin n → ℝ := fun i ↦ (v i).re; let vi : Fin n → ℝ := fun i ↦ (v i).im
  have hmul : ∀ i : Fin n, ((G.map (algebraMap ℝ ℂ)) *ᵥ v) i =
      ((G *ᵥ vr) i : ℂ) + ((G *ᵥ vi) i : ℂ) * Complex.I := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap]
    calc ∑ j : Fin n, (G i j : ℂ) * v j
        = ∑ j : Fin n, ((G i j * vr j : ℝ) + (G i j * vi j : ℝ) * Complex.I) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← Complex.re_add_im (v j)]; push_cast; ring
      _ = ((∑ j : Fin n, G i j * vr j : ℝ) : ℂ) +
            ((∑ j : Fin n, G i j * vi j : ℝ) : ℂ) * Complex.I := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]; push_cast; rfl
  have hsq : l2VecNormC ((G.map (algebraMap ℝ ℂ)) *ᵥ v) ^ 2 ≤ (‖G‖ * l2VecNormC v) ^ 2 := by
    rw [l2VecNormC_sq, mul_pow, l2VecNormC_sq]
    have hsum_eq : ∑ i : Fin n, ‖((G.map (algebraMap ℝ ℂ)) *ᵥ v) i‖ ^ 2 =
        l2VecNorm (G *ᵥ vr) ^ 2 + l2VecNorm (G *ᵥ vi) ^ 2 := by
      rw [l2VecNorm_sq, l2VecNorm_sq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hmul i, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have hv_eq : ∑ i : Fin n, ‖v i‖ ^ 2 = l2VecNorm vr ^ 2 + l2VecNorm vi ^ 2 := by
      rw [l2VecNorm_sq, l2VecNorm_sq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hr := pow_le_pow_left₀ (l2VecNorm_nonneg _) (l2VecNorm_mulVec_le G vr) 2
    have hi := pow_le_pow_left₀ (l2VecNorm_nonneg _) (l2VecNorm_mulVec_le G vi) 2
    rw [hsum_eq, hv_eq]; nlinarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg G) (l2VecNormC_nonneg v)) hsq

lemma l2VecNormC_pos_of_ne_zero {n : ℕ} {v : Fin n → ℂ} (hv : v ≠ 0) :
    0 < l2VecNormC v := lt_of_le_of_ne (l2VecNormC_nonneg v) fun h0 ↦ hv <| by
  have hsq : l2VecNormC v ^ 2 = 0 := by rw [← h0]; norm_num
  rw [l2VecNormC_sq] at hsq; ext i
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖v j‖).mp hsq i (Finset.mem_univ i)))

/-- Continuous-time Bass stabilization: for any controllable pair `(G, B)` with `n ≥ 1`, there exist
a state-feedback gain `K_ct` and a symmetric positive definite `P` satisfying the strict continuous
Lyapunov inequality `-((G + B * K_ct)ᵀ * P + P * (G + B * K_ct)) ≻ 0`. -/
theorem exists_continuous_stabilizing_certificate {n m : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : G.IsControllable B) :
    ∃ (K_ct : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ),
      P.PosDef ∧ (-((G + B * K_ct)ᵀ * P + P * (G + B * K_ct))).PosDef := by
  let α : ℝ := ‖G‖ + 1; have hα : 0 < α := by positivity
  let As : Matrix (Fin n) (Fin n) ℝ := -(G + α • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hAs_hurwitz : As.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff_forall_eigenvector]; intro z v hv heig
    have hGv : (G.map (algebraMap ℝ ℂ)) *ᵥ v = (-(z + (α : ℂ))) • v := by
      have hmap : As.map (algebraMap ℝ ℂ) =
          -(G.map (algebraMap ℝ ℂ) + (α : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [As, hij, Complex.coe_algebraMap]
      rw [hmap, Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at heig
      ext i; have hi := congrFun heig i
      simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hi ⊢; linear_combination -hi
    have hnorm : l2VecNormC ((G.map (algebraMap ℝ ℂ)) *ᵥ v) = ‖z + (α : ℂ)‖ * l2VecNormC v := by
      rw [hGv, l2VecNormC_def, l2VecNormC_def]
      change ‖(-(z + (α : ℂ))) • WithLp.toLp 2 v‖ = _; rw [norm_smul, norm_neg]
    have hle : ‖z + (α : ℂ)‖ ≤ ‖G‖ :=
      le_of_mul_le_mul_right (hnorm ▸ l2VecNormC_map_ofReal_mulVec_le G v)
        (l2VecNormC_pos_of_ne_zero hv)
    have hre : z.re + α ≤ ‖z + (α : ℂ)‖ := by simpa using Complex.re_le_norm (z + (α : ℂ))
    dsimp [α] at hre ⊢; linarith
  have hAs_ctrl : As.IsControllable B := by
    rw [Matrix.isControllable_real_iff_pbh] at hctrl ⊢; intro lam v hv heig
    have hGTv : (Gᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = (-(lam + (α : ℂ))) • v := by
      have hmap : Asᵀ.map (algebraMap ℝ ℂ) =
          -(Gᵀ.map (algebraMap ℝ ℂ) + (α : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [As, hij, Complex.coe_algebraMap]
      rw [hmap, Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at heig
      ext i; have hi := congrFun heig i
      simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hi ⊢; linear_combination -hi
    exact hctrl (-(lam + (α : ℂ))) v hv hGTv
  let W := Matrix.infiniteControllabilityGramian As B
  have hW : W.PosDef := hAs_hurwitz.posDef_infiniteControllabilityGramian hAs_ctrl
  have hlyap : As * W + W * Asᵀ = -(B * Bᵀ) :=
    hAs_hurwitz.mul_infiniteControllabilityGramian_add_mul_transpose B
  let P := W⁻¹; let Kct := -(Bᵀ * W⁻¹); have hP : P.PosDef := hW.inv
  have hW_det : IsUnit W.det := isUnit_iff_ne_zero.mpr hW.det_pos.ne'
  have hWP : W * P = 1 := Matrix.mul_nonsing_inv W hW_det
  have hPW : P * W = 1 := Matrix.nonsing_inv_mul W hW_det
  have hPT : Pᵀ = P := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
  refine ⟨Kct, P, hP, ?_⟩
  have hid : -((G + B * Kct)ᵀ * P + P * (G + B * Kct)) = (2 * α) • P + (P * B) * (P * B)ᵀ := by
    have hG_eq : G = -As - α • (1 : Matrix (Fin n) (Fin n) ℝ) := by dsimp [As]; abel
    have hPM : P * (G + B * Kct) = -P * As - α • P - P * (B * Bᵀ) * P := by
      rw [hG_eq, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one]
      simp only [Kct, Matrix.mul_neg, Matrix.neg_mul, P, Matrix.mul_assoc]; abel
    have hMTP : (G + B * Kct)ᵀ * P = -(Asᵀ * P) - α • P - P * (B * Bᵀ) * P := by
      rw [transpose_add, transpose_mul, show Kctᵀ = -P * B by
        simp only [Kct, transpose_neg, transpose_mul, transpose_transpose, hPT, P, Matrix.neg_mul]]
      rw [hG_eq, transpose_sub, transpose_neg, transpose_smul, transpose_one, Matrix.add_mul,
        Matrix.sub_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.one_mul]
      simp only [Matrix.mul_assoc, Matrix.neg_mul]; abel
    have hBBT : P * (B * Bᵀ) * P = -P * As - Asᵀ * P := by
      calc P * (B * Bᵀ) * P = -(P * (-(B * Bᵀ)) * P) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
        _ = -(P * (As * W + W * Asᵀ) * P) := by rw [hlyap]
        _ = -(P * As * (W * P) + (P * W) * Asᵀ * P) := by
            rw [Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
        _ = -P * As - Asᵀ * P := by
            rw [hWP, hPW, Matrix.mul_one, Matrix.one_mul]; simp only [Matrix.neg_mul]; abel
    have hPBBTP : (P * B) * (P * B)ᵀ = P * (B * Bᵀ) * P := by
      rw [transpose_mul, hPT]; simp only [Matrix.mul_assoc]
    rw [hMTP, hPM, hPBBTP, show (2 * α) • P = α • P + α • P by rw [two_mul, add_smul], hBBT]
    abel
  rw [hid]
  exact (hP.smul (by linarith)).add_posSemidef (Matrix.posSemidef_mul_transpose_self (P * B))

end ContinuousBass

/-! ### 2. Hold-Sequence Perturbation Bounds and Attainment -/

section PerturbationAndAttainment

lemma l2OpNorm_fromRows_zero_left {r₁ r₂ c : Type*} [Fintype r₁] [Fintype r₂] [Fintype c]
    [DecidableEq c] (M : Matrix r₁ c ℝ) :
    ‖Matrix.fromRows M (0 : Matrix r₂ c ℝ)‖ ≤ ‖M‖ := by
  classical
  refine l2OpNorm_le_of_mulVec (norm_nonneg M) fun x ↦ ?_
  have hsq : ‖(EuclideanSpace.equiv (r₁ ⊕ r₂) ℝ).symm
      (Matrix.fromRows M (0 : Matrix r₂ c ℝ) *ᵥ x.ofLp)‖ ^ 2 =
      ‖(EuclideanSpace.equiv r₁ ℝ).symm (M *ᵥ x.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; simp
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg M) (norm_nonneg x))
    (hsq ▸ pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec x) 2)

lemma l2OpNorm_fromCols_le_add {r c₁ c₂ : Type*} [Fintype r] [Fintype c₁] [Fintype c₂]
    [DecidableEq c₁] [DecidableEq c₂] (M₁ : Matrix r c₁ ℝ) (M₂ : Matrix r c₂ ℝ) :
    ‖Matrix.fromCols M₁ M₂‖ ≤ ‖M₁‖ + ‖M₂‖ := by
  classical
  have h1 := l2OpNorm_fromRows_zero_left (r₂ := c₂) M₁ᵀ
  have h2 : ‖Matrix.fromRows (0 : Matrix c₁ r ℝ) M₂ᵀ‖ ≤ ‖M₂‖ := by
    refine l2OpNorm_le_of_mulVec (norm_nonneg M₂) fun x ↦ ?_
    have hsq : ‖(EuclideanSpace.equiv (c₁ ⊕ c₂) ℝ).symm
        (Matrix.fromRows (0 : Matrix c₁ r ℝ) M₂ᵀ *ᵥ x.ofLp)‖ ^ 2 =
        ‖(EuclideanSpace.equiv c₂ ℝ).symm (M₂ᵀ *ᵥ x.ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; simp
    have hle := hsq ▸ pow_le_pow_left₀ (norm_nonneg _) (M₂ᵀ.l2_opNorm_mulVec x) 2
    rw [Matrix.l2_opNorm_transpose] at hle
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg M₂) (norm_nonneg x)) hle
  have hT : (Matrix.fromCols M₁ M₂)ᵀ =
      Matrix.fromRows M₁ᵀ (0 : Matrix c₂ r ℝ) + Matrix.fromRows (0 : Matrix c₁ r ℝ) M₂ᵀ := by
    ext (i | i) j <;> simp
  rw [← Matrix.l2_opNorm_transpose, hT]
  exact (norm_add_le _ _).trans (add_le_add (by simpa [Matrix.l2_opNorm_transpose] using h1) h2)

lemma l2OpNorm_fromCols_bounds_sa {r c₁ c₂ : Type*} [Fintype r] [Fintype c₁] [Fintype c₂]
    [DecidableEq c₁] [DecidableEq c₂] (M₁ : Matrix r c₁ ℝ) (M₂ : Matrix r c₂ ℝ) :
    ‖M₁‖ ≤ ‖Matrix.fromCols M₁ M₂‖ ∧ ‖M₂‖ ≤ ‖Matrix.fromCols M₁ M₂‖ := by
  classical
  have hy (x₁ : EuclideanSpace ℝ c₁) (x₂ : EuclideanSpace ℝ c₂) :
      ‖WithLp.toLp 2 (Sum.elim x₁.ofLp x₂.ofLp)‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_sum_type]; simp
  refine ⟨l2OpNorm_le_of_mulVec (norm_nonneg _) fun x ↦ ?_,
    l2OpNorm_le_of_mulVec (norm_nonneg _) fun x ↦ ?_⟩
  · let y := WithLp.toLp 2 (Sum.elim x.ofLp (0 : c₂ → ℝ))
    have hy' : ‖y‖ = ‖x‖ := by
      have h0 := hy x 0; simp at h0; nlinarith [norm_nonneg y, norm_nonneg x]
    simpa only [show M₁ *ᵥ x.ofLp = Matrix.fromCols M₁ M₂ *ᵥ y.ofLp by
      ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, y], hy'] using
      (Matrix.fromCols M₁ M₂).l2_opNorm_mulVec y
  · let y := WithLp.toLp 2 (Sum.elim (0 : c₁ → ℝ) x.ofLp)
    have hy' : ‖y‖ = ‖x‖ := by
      have h0 := hy 0 x; simp at h0; nlinarith [norm_nonneg y, norm_nonneg x]
    simpa only [show M₂ *ᵥ x.ofLp = Matrix.fromCols M₁ M₂ *ᵥ y.ofLp by
      ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, y], hy'] using
      (Matrix.fromCols M₁ M₂).l2_opNorm_mulVec y

lemma mul_pinv_eq_one_of_pos_sa {r c : Type*} [Fintype r] [DecidableEq r]
    [Fintype c] [Nonempty r] {Z : Matrix r c ℝ} (hZ_pos : 0 < Matrix.leastSingularValue Z) :
    Z * Z.pinv = 1 := by
  have hpd : (Z * Zᵀ).PosDef := (Matrix.leastSingularValue_pos_iff_posDef_mul_transpose Z).mp hZ_pos
  have hunit : IsUnit (Z * Zᴴ) := by
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact hpd.det_pos.ne'
  rw [Matrix.pinv_eq_of_vecMul_injective
    ((Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective Z).mp hunit), ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv (Z * Zᴴ) ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

private def shiftMat (T d : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun s t ↦ if s.1 + d = t.1 then 1 else 0

private lemma l2OpNorm_shiftMat_le_one (T d : ℕ) : ‖shiftMat T d‖ ≤ 1 := by
  refine l2OpNorm_le_of_mulVec zero_le_one fun x ↦ ?_
  rw [one_mul]; refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hrow : ∀ s : Fin T,
      ‖(shiftMat T d *ᵥ x.ofLp) s‖ ^ 2 = ∑ t : Fin T, if s.1 + d = t.1 then ‖x t‖ ^ 2 else 0 := by
    intro s; simp only [Matrix.mulVec, dotProduct, shiftMat, Matrix.of_apply]
    by_cases hs : s.1 + d < T
    · rw [Finset.sum_eq_single ⟨s.1 + d, hs⟩, Finset.sum_eq_single ⟨s.1 + d, hs⟩] <;>
        simp_all [Fin.ext_iff, eq_comm]
    · have h0 : ∀ t : Fin T, s.1 + d ≠ t.1 := fun t h ↦ hs (h ▸ t.isLt)
      simp [h0]
  calc ∑ s : Fin T, ‖((EuclideanSpace.equiv (Fin T) ℝ).symm (shiftMat T d *ᵥ x.ofLp)) s‖ ^ 2
      = ∑ s : Fin T, ∑ t : Fin T, if s.1 + d = t.1 then ‖x t‖ ^ 2 else 0 :=
        Finset.sum_congr rfl fun s _ ↦ hrow s
    _ = ∑ t : Fin T, ∑ s : Fin T, if s.1 + d = t.1 then ‖x t‖ ^ 2 else 0 := Finset.sum_comm
    _ ≤ ∑ t : Fin T, ‖x t‖ ^ 2 := Finset.sum_le_sum fun t _ ↦ by
        by_cases ht : d ≤ t.1
        · rw [Finset.sum_eq_single ⟨t.1 - d, by omega⟩]
          · simp [show t.1 - d + d = t.1 by omega]
          · intro s _ hne; simp [show s.1 + d ≠ t.1 from fun h ↦ hne (Fin.ext (by dsimp; omega))]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero fun s _ ↦ by simp [show s.1 + d ≠ t.1 by omega]]
          exact sq_nonneg _

private lemma colVec_errorTraj_sum {n T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin T) ℝ) {e : Matrix (Fin n) (Fin (T + 1)) ℝ}
    (he0 : ∀ i : Fin n, e i 0 = 0) (hedyn : nextBlock e = A * prevBlock e + W)
    (k : ℕ) (hk : k < T + 1) :
    colVec e ⟨k, hk⟩ = ∑ s ∈ Finset.range k,
      (A ^ (k - 1 - s)) *ᵥ (if hs : s < T then colVec W ⟨s, hs⟩ else 0) := by
  induction k with
  | zero => ext i; simp [colVec_apply, he0 i]
  | succ k ih =>
    have hkT : k < T := Nat.lt_of_succ_lt_succ hk; let t : Fin T := ⟨k, hkT⟩
    have hsucc : colVec e t.succ = A *ᵥ colVec e t.castSucc + colVec W t := by
      ext i; simpa [colVec_apply, nextBlock_apply, prevBlock_apply, Matrix.add_apply,
        Matrix.mul_apply, mulVec, dotProduct] using congrFun (congrFun hedyn i) t
    have hprev := ih (Nat.lt_trans hkT (Nat.lt_succ_self T))
    change colVec e t.succ = ∑ s ∈ Finset.range (k + 1),
      (A ^ (k + 1 - 1 - s)) *ᵥ (if hs : s < T then colVec W ⟨s, hs⟩ else 0)
    rw [hsucc, show t.castSucc = ⟨k, Nat.lt_trans hkT (Nat.lt_succ_self T)⟩ from rfl,
      hprev, Matrix.mulVec_sum, Finset.sum_range_succ
      (fun s ↦ (A ^ (k + 1 - 1 - s)) *ᵥ (if hs : s < T then colVec W ⟨s, hs⟩ else 0)) k]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec, hkT, ↓reduceDIte]
    congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsk : s < k := Finset.mem_range.mp hs
    rw [Matrix.mulVec_mulVec, ← pow_succ', show k - 1 - s + 1 = k - s by omega]

private lemma shiftedBlock_error_eq_sum {n T : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin T) ℝ) {e : Matrix (Fin n) (Fin (T + 1)) ℝ}
    (he0 : ∀ i : Fin n, e i 0 = 0) (hedyn : nextBlock e = A * prevBlock e + W)
    (d : ℕ) (hd : d ≤ 1) :
    Matrix.of (fun i (t : Fin T) ↦ e i ⟨t.1 + (1 - d), by omega⟩) =
      ∑ j ∈ Finset.range T, A ^ j * W * shiftMat T (j + d) := by
  ext i t; have ht : t.1 < T := t.isLt
  have hcol := congrFun (colVec_errorTraj_sum A W he0 hedyn (t.1 + (1 - d)) (by omega)) i
  rw [colVec_apply] at hcol
  rw [Matrix.of_apply, hcol, Finset.sum_apply, Matrix.sum_apply]
  have hsplit : (∑ s ∈ Finset.range (t.1 + (1 - d)),
      ((A ^ (t.1 + (1 - d) - 1 - s)) *ᵥ (if hs : s < T then colVec W ⟨s, hs⟩ else 0)) i) =
      ∑ j ∈ Finset.range (t.1 + (1 - d)), (A ^ j * W) i ⟨t.1 + (1 - d) - 1 - j, by omega⟩ := by
    refine Finset.sum_bij (fun s _ ↦ t.1 + (1 - d) - 1 - s)
      (fun s hs ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hs; omega))
      (fun s₁ hs₁ s₂ hs₂ heq ↦ by
        have h1 := Finset.mem_range.mp hs₁; have h2 := Finset.mem_range.mp hs₂; omega)
      (fun j hj ↦ ⟨t.1 + (1 - d) - 1 - j, Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hj; omega), by
        have := Finset.mem_range.mp hj; omega⟩)
      (fun s hs ↦ by
        have hs' : s < t.1 + (1 - d) := Finset.mem_range.mp hs
        have hsT : s < T := by omega
        simp only [hsT, ↓reduceDIte, Matrix.mulVec, dotProduct, Matrix.mul_apply, colVec_apply]
        exact Finset.sum_congr rfl fun k _ ↦
          congrArg₂ (· * ·) rfl (congrArg (W k) (Fin.ext (by dsimp; omega))))
  rw [hsplit]
  have hrhs : ∀ j ∈ Finset.range T, (A ^ j * W * shiftMat T (j + d)) i t =
      if j < t.1 + (1 - d) then (A ^ j * W) i ⟨t.1 + (1 - d) - 1 - j, by omega⟩ else 0 :=
    fun j _ ↦ by
      simp only [Matrix.mul_apply, shiftMat, Matrix.of_apply]
      by_cases hj : j < t.1 + (1 - d)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
          Finset.sum_eq_single ⟨t.1 + (1 - d) - 1 - j, by omega⟩]
        · simp [show t.1 + (1 - d) - 1 - j + (j + d) = t.1 by omega]
        · intro s _ hne; simp [show s.1 + (j + d) ≠
          t.1 from fun h ↦ hne (Fin.ext (by dsimp; omega))]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
        exact Finset.sum_eq_zero fun s _ ↦ by simp [show s.1 + (j + d) ≠ t.1 by omega]
  rw [Finset.sum_congr rfl hrhs, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ ↦ j)
    (fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), Finset.mem_range.mp hj⟩)
    (fun _ _ _ _ h ↦ h)
    (fun j hj ↦ ⟨j, Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, rfl⟩)
    fun _ _ ↦ rfl

/-- Uniform finite-convolution state perturbation bound: for `h > 0` and `(T : ℝ) * h ≤ 2 * m`,
both `‖h • (prevBlock x - prevBlock x⁰)‖` and `‖h • (nextBlock x - nextBlock x⁰)‖` are bounded by
`β₀ * ‖W‖`, where `β₀ = 2 * m * exp (2 * m * ‖G‖) + 1` depends only on `n, m, G`. -/
theorem slow_hold_traj_perturb_le {n m T : ℕ}
    (G : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {h : ℝ} (hh0 : 0 < h) (hTh : (T : ℝ) * h ≤ 2 * (m : ℝ))
    {U : Matrix (Fin m) (Fin T) ℝ} {W : Matrix (Fin n) (Fin T) ℝ}
    {x : Matrix (Fin n) (Fin (T + 1)) ℝ} (hx0 : ∀ i : Fin n, x i 0 = 0)
    (hdyn : nextBlock x = slowStateMatrix G h * prevBlock x + B * U + W) :
    let x0 := stateTrajMat (slowStateMatrix G h) B U 0
    let β₀ : ℝ := 2 * (m : ℝ) * Real.exp (2 * (m : ℝ) * ‖G‖) + 1
    ‖h • (prevBlock x - prevBlock x0)‖ ≤ β₀ * ‖W‖ ∧
      ‖h • (nextBlock x - nextBlock x0)‖ ≤ β₀ * ‖W‖ := by
  intro x0 β₀
  let e : Matrix (Fin n) (Fin (T + 1)) ℝ := x - x0
  have he0 : ∀ i : Fin n, e i 0 = 0 := fun i ↦ by dsimp [e, x0]; simp [hx0 i]
  have hedyn : nextBlock e = slowStateMatrix G h * prevBlock e + W := by
    have h0 := nextBlock_stateTrajMat (slowStateMatrix G h) B U 0; rw [add_zero] at h0
    have hp : prevBlock e = prevBlock x - prevBlock x0 := by ext i t; simp [e, prevBlock_apply]
    have hn : nextBlock e = nextBlock x - nextBlock x0 := by ext i t; simp [e, nextBlock_apply]
    rw [hn, hp, hdyn, h0, Matrix.mul_sub]; abel
  have hsum_bd : ∀ d : ℕ,
      ‖h • ∑ j ∈ Finset.range T, slowStateMatrix G h ^ j * W * shiftMat T (j + d)‖ ≤ β₀ * ‖W‖ := by
    intro d; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh0]
    have hnorm : ‖∑ j ∈ Finset.range T, slowStateMatrix G h ^ j * W * shiftMat T (j + d)‖ ≤
        ∑ _j ∈ Finset.range T, Real.exp (2 * (m : ℝ) * ‖G‖) * ‖W‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      have hjT : (j : ℝ) ≤ (T : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
      have hexp : ‖slowStateMatrix G h ^ j‖ ≤ Real.exp (2 * (m : ℝ) * ‖G‖) :=
        (l2OpNorm_pow_slowStateMatrix_le_exp G hh0.le j).trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hjT hh0.le).trans hTh)
            (norm_nonneg G)))
      calc ‖slowStateMatrix G h ^ j * W * shiftMat T (j + d)‖
          ≤ ‖slowStateMatrix G h ^ j * W‖ * ‖shiftMat T (j + d)‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖slowStateMatrix G h ^ j‖ * ‖W‖) * 1 :=
            mul_le_mul (Matrix.l2_opNorm_mul _ _) (l2OpNorm_shiftMat_le_one T (j + d))
              (norm_nonneg _) (by positivity)
        _ ≤ Real.exp (2 * (m : ℝ) * ‖G‖) * ‖W‖ := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right hexp (norm_nonneg W)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hnorm
    have hmul : h * ((T : ℝ) * (Real.exp (2 * (m : ℝ) * ‖G‖) * ‖W‖)) ≤
        (2 * (m : ℝ) * Real.exp (2 * (m : ℝ) * ‖G‖)) * ‖W‖ := by
      calc h * ((T : ℝ) * (Real.exp (2 * (m : ℝ) * ‖G‖) * ‖W‖))
          = ((T : ℝ) * h) * (Real.exp (2 * (m : ℝ) * ‖G‖) * ‖W‖) := by ring
        _ ≤ (2 * (m : ℝ)) * (Real.exp (2 * (m : ℝ) * ‖G‖) * ‖W‖) :=
            mul_le_mul_of_nonneg_right hTh (by positivity)
        _ = (2 * (m : ℝ) * Real.exp (2 * (m : ℝ) * ‖G‖)) * ‖W‖ := by ring
    have htr := (mul_le_mul_of_nonneg_left hnorm hh0.le).trans hmul
    nlinarith [norm_nonneg W]
  refine ⟨?_, ?_⟩
  · have hprev : prevBlock x - prevBlock x0 =
        Matrix.of (fun i (t : Fin T) ↦ e i ⟨t.1 + (1 - 1), by omega⟩) := by
      ext i t; simp only [Matrix.sub_apply, prevBlock_apply, Matrix.of_apply, e]
      exact congrArg (e i) (Fin.ext (by simp))
    rw [hprev, shiftedBlock_error_eq_sum (slowStateMatrix G h) W he0 hedyn 1 le_rfl]
    exact hsum_bd 1
  · have hnext : nextBlock x - nextBlock x0 =
        Matrix.of (fun i (t : Fin T) ↦ e i ⟨t.1 + (1 - 0), by omega⟩) := by
      ext i t; simp only [Matrix.sub_apply, nextBlock_apply, Matrix.of_apply, e]
      exact congrArg (e i) (Fin.ext (by simp [Fin.val_succ]))
    rw [hnext, shiftedBlock_error_eq_sum (slowStateMatrix G h) W he0 hedyn 0 zero_le_one]
    exact hsum_bd 0

/-- Compatible alternative block bound: if `xTilde = x + V` with `‖V‖ ≤ δ_v`, and `x'` is a
compatible state witness with `xTilde = x' + V'` and `‖V'‖ ≤ δ_v`, then
`‖prevBlock x' - prevBlock x‖ ≤ 2 * δ_v` and `‖nextBlock x' - nextBlock x‖ ≤ 2 * δ_v`. -/
theorem compatible_block_sub_le {n T : ℕ} {δv : ℝ}
    {x x' xTilde V V' : Matrix (Fin n) (Fin (T + 1)) ℝ}
    (hx : xTilde = x + V) (hx' : xTilde = x' + V') (hV : ‖V‖ ≤ δv) (hV' : ‖V'‖ ≤ δv) :
    ‖prevBlock x' - prevBlock x‖ ≤ 2 * δv ∧ ‖nextBlock x' - nextBlock x‖ ≤ 2 * δv := by
  have hdiff : x' - x = V - V' := by rw [← add_sub_cancel_right x V, ← hx, hx']; abel
  have hnorm : ‖x' - x‖ ≤ 2 * δv := hdiff ▸ (norm_sub_le V V').trans (by linarith)
  have hp : prevBlock x' - prevBlock x = prevBlock (x' - x) := by ext i t; simp [prevBlock_apply]
  have hn : nextBlock x' - nextBlock x = nextBlock (x' - x) := by ext i t; simp [nextBlock_apply]
  exact ⟨hp ▸ (l2OpNorm_prevBlock_le _).trans hnorm, hn ▸ (l2OpNorm_nextBlock_le _).trans hnorm⟩

lemma hold_T_mul_h_le {m : ℕ} {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    ((m * Nat.ceil (1 / h) : ℕ) : ℝ) * h ≤ 2 * (m : ℝ) := by
  have hN_le : (Nat.ceil (1 / h) : ℝ) ≤ 2 / h := by
    have hlt : (Nat.ceil (1 / h) : ℝ) < 1 / h + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1h : 1 ≤ 1 / h := (one_le_div hh0).mpr hh1
    linarith [show 1 / h + 1 / h = 2 / h by ring]
  rw [Nat.cast_mul, mul_assoc]
  exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hN_le hh0.le).trans_eq
    (div_mul_cancel₀ 2 hh0.ne')) (Nat.cast_nonneg m)).trans_eq (by ring)

lemma sqrt_hold_T_le {m : ℕ} {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    Real.sqrt (m * Nat.ceil (1 / h) : ℕ) ≤ Real.sqrt (2 * (m : ℝ)) / Real.sqrt h := by
  rw [← Real.sqrt_div (by positivity)]
  exact Real.sqrt_le_sqrt ((le_div_iff₀ hh0).mpr (hold_T_mul_h_le hh0 hh1))

/-- Perturbed regressor singular-value lower bound: for controllable `(G, B)`, sufficiently small
`h > 0`, and sufficiently small `ε_w + ε_v`, every physical run and every compatible alternative
witness `x'` satisfy `α₂ / √h ≤ σ_min([h prevBlock x'; holdInput m ⌈1 / h⌉])`. -/
theorem slow_hold_perturbed_regressor_lower {n m : ℕ} [NeZero n]
    {G : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : G.IsControllable B) :
    ∃ (α₂ h₀ ε₀ : ℝ), 0 < α₂ ∧ 0 < h₀ ∧ 0 < ε₀ ∧
      ∀ (h : ℝ), 0 < h → h ≤ h₀ →
        let N := Nat.ceil (1 / h)
        let T := m * N
        ∀ (εw εv : ℝ), 0 ≤ εw → 0 ≤ εv → εw + εv ≤ ε₀ →
          ∀ (W : Matrix (Fin n) (Fin T) ℝ) (V V' : Matrix (Fin n) (Fin (T + 1)) ℝ)
            (x x' xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ),
            (∀ i : Fin n, x i 0 = 0) →
            nextBlock x = slowStateMatrix G h * prevBlock x + B * holdInput m N + W →
            xTilde = x + V → xTilde = x' + V' →
            ‖W‖ ≤ εw * Real.sqrt T → ‖V‖ ≤ εv * Real.sqrt T → ‖V'‖ ≤ εv * Real.sqrt T →
            α₂ / Real.sqrt h ≤
              Matrix.leastSingularValue (Matrix.fromRows (h • prevBlock x') (holdInput m N)) := by
  obtain ⟨α₁, h₁, hα₁, hh₁, hlow⟩ := leastSingularValue_fromRows_hold_lower hctrl
  let β₀ : ℝ := 2 * (m : ℝ) * Real.exp (2 * (m : ℝ) * ‖G‖) + 1
  let C_Z : ℝ := (β₀ + 2) * Real.sqrt (2 * (m : ℝ)) + 1
  have hCZ : 0 < C_Z := by positivity
  refine ⟨α₁ / 2, min h₁ 1, α₁ / (2 * C_Z), by positivity, by positivity, by positivity, ?_⟩
  intro h hh0 hh_le N T εw εv hεw hεv hsum W V V' x x' xTilde hx0 hdyn hxT hxT' hW hV hV'
  have hh1 : h ≤ 1 := hh_le.trans (min_le_right _ _)
  have hTh := hold_T_mul_h_le (m := m) hh0 hh1
  have hsqrtT := sqrt_hold_T_le (m := m) hh0 hh1
  have htraj := (slow_hold_traj_perturb_le G B hh0 hTh hx0 hdyn).1
  have hcomp := (compatible_block_sub_le hxT hxT' hV hV').1
  have hN_eq : N = Nat.ceil h⁻¹ := by simp [N, one_div]
  let Z0 := slowHoldData G B h; let Z' := Matrix.fromRows (h • prevBlock x') (holdInput m N)
  have hZ0_eq : Z0 = Matrix.fromRows
      (h • prevBlock (stateTrajMat (slowStateMatrix G h) B (holdInput m N) 0))
      (holdInput m N) := by simp [Z0, slowHoldData_def, N]
  have hZ_diff_half : ‖Z' - Z0‖ ≤ (α₁ / 2) / Real.sqrt h := by
    have hsub : Z' - Z0 = Matrix.fromRows (h • (prevBlock x' - prevBlock x) +
        h • (prevBlock x - prevBlock (stateTrajMat (slowStateMatrix G h) B (holdInput m N) 0)))
        (0 : Matrix (Fin m) (Fin T) ℝ) := by
      rw [hZ0_eq]; ext (i | i) t <;> simp [Z', smul_sub]
    have h1 : ‖Z' - Z0‖ ≤ ‖h • (prevBlock x' - prevBlock x)‖ +
        ‖h • (prevBlock x - prevBlock (stateTrajMat (slowStateMatrix G h) B (holdInput m N) 0))‖ :=
      hsub ▸ (l2OpNorm_fromRows_zero_left _).trans (norm_add_le _ _)
    have h2 : ‖h • (prevBlock x' - prevBlock x)‖ ≤ 2 * εv * Real.sqrt T := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh0]
      exact (mul_le_mul hh1 hcomp (norm_nonneg _) zero_le_one).trans_eq (by ring)
    have h3 : ‖h • (prevBlock x -
        prevBlock (stateTrajMat (slowStateMatrix G h) B (holdInput m N) 0))‖ ≤
        β₀ * εw * Real.sqrt T :=
      htraj.trans ((mul_le_mul_of_nonneg_left hW (by positivity)).trans_eq (by ring))
    have h4 : (2 * εv + β₀ * εw) * Real.sqrt T ≤ C_Z * (εw + εv) / Real.sqrt h := by
      calc (2 * εv + β₀ * εw) * Real.sqrt T
          ≤ ((β₀ + 2) * (εw + εv)) * (Real.sqrt (2 * (m : ℝ)) / Real.sqrt h) :=
            mul_le_mul (by nlinarith [show (0 : ℝ) ≤ β₀ by positivity]) hsqrtT
              (Real.sqrt_nonneg _) (by positivity)
        _ = ((β₀ + 2) * Real.sqrt (2 * (m : ℝ))) * (εw + εv) / Real.sqrt h := by ring
        _ ≤ C_Z * (εw + εv) / Real.sqrt h := by gcongr; dsimp [C_Z]; linarith
    refine (h1.trans (by nlinarith)).trans (h4.trans (div_le_div_of_nonneg_right ?_
      (Real.sqrt_nonneg h)))
    exact (mul_le_mul_of_nonneg_left hsum hCZ.le).trans_eq (by field_simp [hCZ.ne'])
  have hZ0_low := hlow h hh0 (hh_le.trans (min_le_left _ _))
  have habs := Matrix.abs_leastSingularValue_sub_le_l2OpNorm Z0 (Z' - Z0)
  rw [add_sub_cancel] at habs
  change |Matrix.leastSingularValue Z' - Matrix.leastSingularValue Z0| ≤ ‖Z' - Z0‖ at habs
  linarith [(abs_le.mp habs).1,
    show α₁ / Real.sqrt h - (α₁ / 2) / Real.sqrt h = (α₁ / 2) / Real.sqrt h by ring]

/-- Subtraction identity (`main.tex` line 101): for `h ≠ 0`, `G' = h⁻¹ • (A' - 1)`,
`E_X = prevBlock x' - prevBlock x`, `E_Y = nextBlock x' - nextBlock x`, we have
`fromCols (G' - G) (B' - B) * fromRows (h • prevBlock x') U =
  E_Y - E_X - h • (G * E_X) + W - W'`. -/
theorem slow_hold_subtraction_identity {n m T : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {h : ℝ} (hh : h ≠ 0)
    {A' : Matrix (Fin n) (Fin n) ℝ} {B' : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin T) ℝ} {W W' : Matrix (Fin n) (Fin T) ℝ}
    {x x' : Matrix (Fin n) (Fin (T + 1)) ℝ}
    (hx : nextBlock x = slowStateMatrix G h * prevBlock x + B * U + W)
    (hx' : nextBlock x' = A' * prevBlock x' + B' * U + W') :
    let G' := h⁻¹ • (A' - 1)
    let EX := prevBlock x' - prevBlock x
    let EY := nextBlock x' - nextBlock x
    Matrix.fromCols (G' - G) (B' - B) * Matrix.fromRows (h • prevBlock x') U =
      EY - EX - h • (G * EX) + W - W' := by
  intro G' EX EY
  have hA' : h • G' = A' - 1 := by dsimp [G']; rw [smul_smul, mul_inv_cancel₀ hh, one_smul]
  have h1 : (G' - G) * (h • prevBlock x') = (A' - 1) * prevBlock x' - h • (G * prevBlock x') := by
    rw [Matrix.mul_smul, Matrix.sub_mul, smul_sub, ← Matrix.smul_mul, hA']
  have h2 : nextBlock x - prevBlock x = h • (G * prevBlock x) + B * U + W := by
    rw [hx, slowStateMatrix_def, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]; abel
  have h3 : nextBlock x' - prevBlock x' = (A' - 1) * prevBlock x' + B' * U + W' := by
    rw [hx', Matrix.sub_mul, Matrix.one_mul]; abel
  have h4 : h • (G * prevBlock x') = h • (G * prevBlock x) + h • (G * EX) := by
    dsimp [EX]; rw [← smul_add, ← Matrix.mul_add, add_sub_cancel]
  have hsub := congrArg₂ (· - ·) h3 h2
  have heq : (A' - 1) * prevBlock x' - h • (G * prevBlock x') + (B' - B) * U =
      (nextBlock x' - prevBlock x') - (nextBlock x - prevBlock x) - h • (G * EX) + W - W' := by
    rw [Matrix.sub_mul B' B U, hsub, h4]; abel
  rw [Matrix.fromCols_mul_fromRows, h1, heq]; dsimp [EY, EX]; abel

/-- Parameter-error bound (`main.tex` line 101): under `slow_hold_perturbed_regressor_lower`,
every compatible alternative `(A', B')` satisfies `‖fromCols (h⁻¹ • (A' - 1) - G) (B' - B)‖ ≤
β₁ * (ε_w + ε_v)` uniformly for small `h` and small `ε_w + ε_v`. -/
theorem slow_hold_param_error_le {n m : ℕ} [NeZero n]
    {G : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : G.IsControllable B) :
    ∃ (β₁ h₀ ε₀ : ℝ), 0 < β₁ ∧ 0 < h₀ ∧ 0 < ε₀ ∧
      ∀ (h : ℝ), 0 < h → h ≤ h₀ →
        let N := Nat.ceil (1 / h)
        let T := m * N
        ∀ (εw εv : ℝ), 0 ≤ εw → 0 ≤ εv → εw + εv ≤ ε₀ →
          ∀ (W : Matrix (Fin n) (Fin T) ℝ) (V : Matrix (Fin n) (Fin (T + 1)) ℝ)
            (x xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ),
            (∀ i : Fin n, x i 0 = 0) →
            nextBlock x = slowStateMatrix G h * prevBlock x + B * holdInput m N + W →
            xTilde = x + V → ‖W‖ ≤ εw * Real.sqrt T → ‖V‖ ≤ εv * Real.sqrt T →
            ∀ {A' : Matrix (Fin n) (Fin n) ℝ} {B' : Matrix (Fin n) (Fin m) ℝ},
              (A', B') ∈ compatibilitySet (εw * Real.sqrt T) (εv * Real.sqrt T)
                xTilde (holdInput m N) →
              ‖Matrix.fromCols (h⁻¹ • (A' - 1) - G) (B' - B)‖ ≤ β₁ * (εw + εv) := by
  obtain ⟨α₂, h₀, ε₀, hα₂, hh₀, hε₀, hreg⟩ := slow_hold_perturbed_regressor_lower hctrl
  let β₁ := ((4 + 2 * ‖G‖) * Real.sqrt (2 * (m : ℝ))) / α₂ + 1
  refine ⟨β₁, min h₀ 1, ε₀, by positivity, by positivity, hε₀, ?_⟩
  intro h hh0 hh_le N T εw εv hεw hεv hsum W V x xTilde hx0 hdyn hxT hW hV A' B' hmem
  have hh1 : h ≤ 1 := hh_le.trans (min_le_right _ _)
  obtain ⟨x', W', V', _, hdyn', hxT', hW', hV'⟩ := mem_compatibilitySet_iff.mp hmem
  have hσ := hreg h hh0 (hh_le.trans (min_le_left _ _)) εw εv hεw hεv hsum W V V' x x' xTilde
    hx0 hdyn hxT hxT' hW hV hV'
  let Z' := Matrix.fromRows (h • prevBlock x') (holdInput m N)
  have hZ'_pos : 0 < Matrix.leastSingularValue Z' := lt_of_lt_of_le (by positivity) hσ
  have hZ'pinv : Z' * Z'.pinv = 1 := mul_pinv_eq_one_of_pos_sa hZ'_pos
  have hpinv_le : ‖Z'.pinv‖ ≤ Real.sqrt h / α₂ :=
    (Matrix.l2OpNorm_pinv_le_inv_leastSingularValue hZ'_pos).trans
      ((inv_anti₀ (by positivity) hσ).trans_eq (inv_div _ _))
  have hΔ : Matrix.fromCols (h⁻¹ • (A' - 1) - G) (B' - B) =
      (nextBlock x' - nextBlock x - (prevBlock x' - prevBlock x) -
        h • (G * (prevBlock x' - prevBlock x)) + W - W') * Z'.pinv := by
    calc Matrix.fromCols (h⁻¹ • (A' - 1) - G) (B' - B)
        = (Matrix.fromCols (h⁻¹ • (A' - 1) - G) (B' - B) * Z') * Z'.pinv := by
            rw [Matrix.mul_assoc, hZ'pinv, Matrix.mul_one]
      _ = _ := by rw [slow_hold_subtraction_identity hh0.ne' hdyn hdyn']
  have hcomp := compatible_block_sub_le hxT hxT' hV hV'
  have hG_bd : ‖h • (G * (prevBlock x' - prevBlock x))‖ ≤ ‖G‖ * (2 * (εv * Real.sqrt T)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh0]
    exact (mul_le_mul hh1 ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_left hcomp.1 (norm_nonneg G))) (by positivity) zero_le_one).trans_eq
      (one_mul _)
  have hres_le : ‖nextBlock x' - nextBlock x - (prevBlock x' - prevBlock x) -
      h • (G * (prevBlock x' - prevBlock x)) + W - W'‖ ≤
      (4 + 2 * ‖G‖) * (εw + εv) * Real.sqrt T := by
    have htri := (norm_sub_le _ W').trans (add_le_add
      ((norm_add_le _ W).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add hcomp.2 hcomp.1)) hG_bd)) hW)) hW')
    have hεwT : 0 ≤ εw * Real.sqrt T := mul_nonneg hεw (Real.sqrt_nonneg _)
    have hGεwT : 0 ≤ ‖G‖ * (εw * Real.sqrt T) := mul_nonneg (norm_nonneg G) hεwT
    linarith
  have hsqrtT := sqrt_hold_T_le (m := m) hh0 hh1
  rw [hΔ]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  calc _ ≤ ((4 + 2 * ‖G‖) * (εw + εv) * (Real.sqrt (2 * (m : ℝ)) / Real.sqrt h)) *
          (Real.sqrt h / α₂) :=
          mul_le_mul (hres_le.trans (mul_le_mul_of_nonneg_left hsqrtT (by positivity)))
            hpinv_le (norm_nonneg _) (by positivity)
    _ = (((4 + 2 * ‖G‖) * Real.sqrt (2 * (m : ℝ))) / α₂) * (εw + εv) := by
          field_simp [(Real.sqrt_pos.mpr hh0).ne']
    _ ≤ β₁ * (εw + εv) :=
          mul_le_mul_of_nonneg_right (by dsimp [β₁]; linarith) (add_nonneg hεw hεv)

lemma discrete_lyapunov_from_ct_ball {n m : ℕ} [NeZero n]
    {G : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Kct : Matrix (Fin m) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : (-((G + B * Kct)ᵀ * P + P * (G + B * Kct))).PosDef) :
    ∃ r_ct h_ct : ℝ, 0 < r_ct ∧ 0 < h_ct ∧
      ∀ {h : ℝ} {G' : Matrix (Fin n) (Fin n) ℝ} {B' : Matrix (Fin n) (Fin m) ℝ},
        0 < h → h ≤ h_ct → ‖Matrix.fromCols (G' - G) (B' - B)‖ ≤ r_ct →
        (P - ((1 + h • G') + h • B' * Kct)ᵀ * P * ((1 + h • G') + h • B' * Kct)).PosDef := by
  let M := G + B * Kct; let Q := -(Mᵀ * P + P * M)
  let lam := hQ.isHermitian.minEigenvalue; have hlam : 0 < lam := hQ.minEigenvalue_pos
  let C_K := ‖Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℝ) Kct‖ + 1
  let r_ct := min (1 / C_K) (lam / (8 * (‖P‖ + 1) * C_K))
  let h_ct := lam / (4 * ((‖M‖ + 1) ^ 2 * ‖P‖ + 1))
  have hCK : 0 < C_K := by positivity
  refine ⟨r_ct, h_ct, by positivity, by positivity, fun {h G' B'} hh0 hh_le hr_le ↦ ?_⟩
  let M' := G' + B' * Kct; let Q' := -(M'ᵀ * P + P * M')
  have hM'_diff : ‖M' - M‖ ≤ C_K * r_ct := by
    have heq : M' - M = Matrix.fromCols (G' - G) (B' - B) *
        Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℝ) Kct := by
      rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one]
      dsimp [M', M]; simp only [Matrix.sub_mul]; abel
    rw [heq]; refine (Matrix.l2_opNorm_mul _ _).trans ?_
    calc _ ≤ r_ct * C_K := mul_le_mul hr_le (by dsimp [C_K]; linarith) (norm_nonneg _)
            (by positivity)
      _ = C_K * r_ct := mul_comm _ _
  have hM'_norm : ‖M'‖ ≤ ‖M‖ + 1 := by
    have h := norm_add_le M (M' - M); rw [add_sub_cancel] at h
    have h1 : ‖M' - M‖ ≤ 1 := hM'_diff.trans <|
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hCK.le).trans_eq (mul_one_div_cancel hCK.ne')
    linarith
  have hPT : Pᵀ = P := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
  have hQ'_symm : Q'.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]; simp [Q', transpose_add, transpose_mul, hPT,
      add_comm]
  have hQ_sub_Q' : ‖Q - Q'‖ ≤ lam / 4 := by
    have heq : Q - Q' = (M' - M)ᵀ * P + P * (M' - M) := by
      dsimp [Q, Q']; simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
    have h1 : ‖Q - Q'‖ ≤ 2 * ‖P‖ * ‖M' - M‖ := by
      rw [heq]; refine (norm_add_le _ _).trans ?_
      have ha : ‖(M' - M)ᵀ * P‖ ≤ ‖M' - M‖ * ‖P‖ :=
        (Matrix.l2_opNorm_mul _ _).trans_eq (by rw [Matrix.l2_opNorm_transpose])
      have hb : ‖P * (M' - M)‖ ≤ ‖P‖ * ‖M' - M‖ := Matrix.l2_opNorm_mul _ _
      linarith
    calc ‖Q - Q'‖ ≤ 2 * ‖P‖ * (C_K * r_ct) :=
          h1.trans (mul_le_mul_of_nonneg_left hM'_diff (by positivity))
      _ ≤ 2 * (‖P‖ + 1) * (C_K * (lam / (8 * (‖P‖ + 1) * C_K))) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (min_le_right _ _) hCK.le)
            (by positivity) (by positivity)
      _ = lam / 4 := by field_simp [(by positivity : 0 < ‖P‖ + 1).ne', hCK.ne']; ring
  let Q'' := Q' - h • (M'ᵀ * P * M')
  have hQ''_herm : Q''.IsHermitian := hQ'_symm.sub <| by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, transpose_smul, transpose_mul,
      transpose_mul, transpose_transpose, hPT, Matrix.mul_assoc]
  have hQ_sub_Q'' : ‖Q - Q''‖ ≤ (1 / 2 : ℝ) * lam := by
    have heq : Q - Q'' = (Q - Q') + h • (M'ᵀ * P * M') := by dsimp [Q'']; abel
    have hM'PM'_norm : ‖M'ᵀ * P * M'‖ ≤ (‖M‖ + 1) ^ 2 * ‖P‖ := by
      calc ‖M'ᵀ * P * M'‖ ≤ ‖M'ᵀ * P‖ * ‖M'‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖M'ᵀ‖ * ‖P‖) * ‖M'‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ = ‖M'‖ ^ 2 * ‖P‖ := by rw [Matrix.l2_opNorm_transpose]; ring
        _ ≤ (‖M‖ + 1) ^ 2 * ‖P‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hM'_norm 2) (norm_nonneg _)
    have hh_term : ‖h • (M'ᵀ * P * M')‖ ≤ lam / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh0]
      calc h * ‖M'ᵀ * P * M'‖ ≤ h_ct * ((‖M‖ + 1) ^ 2 * ‖P‖ + 1) :=
            mul_le_mul hh_le (by linarith) (norm_nonneg _) (by positivity)
        _ = lam / 4 := by
            dsimp [h_ct]; field_simp [(by positivity : 0 < (‖M‖ + 1) ^ 2 * ‖P‖ + 1).ne']
    rw [heq]; refine (norm_add_le _ _).trans (by linarith)
  have hQ''_pos : Q''.PosDef := hQ.posDef_of_l2_opNorm_sub_le hQ''_herm (by norm_num) hQ_sub_Q''
  have hlyap_eq : P - ((1 + h • G') + h • B' * Kct)ᵀ * P * ((1 + h • G') + h • B' * Kct) =
      h • Q'' := by
    have hcl : (1 + h • G') + h • B' * Kct = 1 + h • M' := by
      dsimp [M']; rw [smul_add, Matrix.smul_mul]; abel
    calc P - ((1 + h • G') + h • B' * Kct)ᵀ * P * ((1 + h • G') + h • B' * Kct)
        = P - (1 + h • M'ᵀ) * P * (1 + h • M') := by
          rw [hcl, transpose_add, transpose_one, transpose_smul]
      _ = P - (P + h • (M'ᵀ * P) + h • (P * M') + (h * h) • (M'ᵀ * P * M')) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, Matrix.mul_assoc]; abel
      _ = h • Q'' := by
          dsimp [Q'', Q']; simp only [smul_sub, smul_neg, smul_add, smul_smul]; abel
  rw [hlyap_eq]; exact hQ''_pos.smul hh0

/-- Discrete Lyapunov certificate: for controllable `(G, B)`, sufficiently small `ε_w + ε_v`, and
sufficiently small `h > 0`, `(h • K_ct,
  P)` certifies `compatibilitySet δ_w δ_v xTilde (holdInput m N)`. -/
theorem slow_hold_discrete_lyapunov_cert {n m : ℕ} [NeZero n]
    {G : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : G.IsControllable B) :
    ∃ (Kct : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (h₀ ε₀ : ℝ),
      P.PosDef ∧ 0 < h₀ ∧ 0 < ε₀ ∧
      ∀ (h : ℝ), 0 < h → h ≤ h₀ →
        let N := Nat.ceil (1 / h)
        let T := m * N
        ∀ (εw εv : ℝ), 0 ≤ εw → 0 ≤ εv → εw + εv ≤ ε₀ →
          ∀ (W : Matrix (Fin n) (Fin T) ℝ) (V : Matrix (Fin n) (Fin (T + 1)) ℝ)
            (x xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ),
            (∀ i : Fin n, x i 0 = 0) →
            nextBlock x = slowStateMatrix G h * prevBlock x + B * holdInput m N + W →
            xTilde = x + V → ‖W‖ ≤ εw * Real.sqrt T → ‖V‖ ≤ εv * Real.sqrt T →
            IsCertificate
              (compatibilitySet (εw * Real.sqrt T) (εv * Real.sqrt T) xTilde (holdInput m N))
              (h • Kct) P := by
  obtain ⟨Kct, P, hP, hQ⟩ := exists_continuous_stabilizing_certificate hctrl
  obtain ⟨r_ct, h_ct, hr_ct, hh_ct, hball⟩ := discrete_lyapunov_from_ct_ball hP hQ
  obtain ⟨β₁, h₀, ε₀, hβ₁, hh₀, hε₀, hparam⟩ := slow_hold_param_error_le hctrl
  refine ⟨Kct, P, min h₀ h_ct, min ε₀ (r_ct / β₁), hP, by positivity, by positivity, ?_⟩
  intro h hh0 hh_le N T εw εv hεw hεv hsum W V x xTilde hx0 hdyn hxT hW hV
  rw [isCertificate_iff]; refine ⟨hP, fun ⟨A', B'⟩ hmem ↦ ?_⟩
  have hperr := hparam h hh0 (hh_le.trans (min_le_left _ _)) εw εv hεw hεv
    (hsum.trans (min_le_left _ _)) W V x xTilde hx0 hdyn hxT hW hV hmem
  have hr_bd : ‖Matrix.fromCols (h⁻¹ • (A' - 1) - G) (B' - B)‖ ≤ r_ct :=
    hperr.trans ((mul_le_mul_of_nonneg_left (hsum.trans (min_le_right _ _)) hβ₁.le).trans_eq
      (mul_div_cancel₀ r_ct hβ₁.ne'))
  have hlyap := hball hh0 (hh_le.trans (min_le_right _ _)) hr_bd
  have hA'_eq : A' = 1 + h • (h⁻¹ • (A' - 1)) := by
    rw [smul_smul, mul_inv_cancel₀ hh0.ne', one_smul]; abel
  have hcl_eq : A' + B' * (h • Kct) = (1 + h • (h⁻¹ • (A' - 1))) + h • B' * Kct := by
    rw [← hA'_eq, Matrix.mul_smul, Matrix.smul_mul]
  rwa [hcl_eq]

lemma neZero_m_of_isControllable {n m : ℕ} [NeZero n]
    {G : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : G.IsControllable B) : NeZero m := by
  refine ⟨fun hm0 ↦ ?_⟩; subst hm0
  have htop := Matrix.isControllable_iff.mp hctrl
  have hbot : Matrix.reachableSubmodule G B = ⊥ := by
    rw [Matrix.reachableSubmodule_def, eq_bot_iff]
    refine iSup_le fun k ↦ ?_; rintro x ⟨u, rfl⟩; simp [Subsingleton.elim u 0]
  rw [htop] at hbot
  have h0 : (1 : Fin n → ℝ) = 0 := by
    have hmem : (1 : Fin n → ℝ) ∈ (⊤ : Submodule ℝ (Fin n → ℝ)) := Submodule.mem_top
    rwa [hbot, Submodule.mem_bot] at hmem
  exact one_ne_zero (congrFun h0 0)

/-- Constant-order hold attainment (`main.tex` line 101): for controllable `(G, B)` with `n ≥ 1`
and any `κ ≥ 0`, there exist `c_att > 0` and `h₀ > 0` such that for all `h ∈ (0, h₀]`,
the hold sequence of duration `m * ⌈1 / h⌉` achieves tolerance at least `c_att` (and hence
`Γ(I + h G, B) ≥ c_att`). -/
theorem slow_hold_attainment {n m : ℕ} [NeZero n]
    {G : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : G.IsControllable B) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ (c_att h₀ : ℝ), 0 < c_att ∧ 0 < h₀ ∧
      ∀ h ∈ Set.Ioc (0 : ℝ) h₀,
        let N := Nat.ceil (1 / h)
        c_att ≤ tolerance κ (m * N) (predeterminedPolicy (holdInput m N))
          (slowStateMatrix G h) B ∧
        c_att ≤ oracleTolerance (slowStateMatrix G h) B := by
  have : NeZero m := neZero_m_of_isControllable hctrl
  obtain ⟨Kct, P, h₀, ε₀, _, hh₀, hε₀, hcert⟩ := slow_hold_discrete_lyapunov_cert hctrl
  let c_att := ε₀ / (1 + κ)
  refine ⟨c_att, h₀, div_pos hε₀ (by linarith), hh₀, fun h ⟨hh0, hh_le⟩ ↦ ?_⟩
  let N := Nat.ceil (1 / h)
  have hT_pos : 1 ≤ m * N := Nat.mul_pos (NeZero.pos m) (Nat.ceil_pos.mpr (by positivity))
  have hπ : IsCausalPolicy (n := n) (predeterminedPolicy (holdInput m N)) :=
    isCausalPolicy_predeterminedPolicy (holdInput_colVec_norm_le_one m N)
  have htol : c_att ≤ tolerance κ (m * N) (predeterminedPolicy (holdInput m N))
      (slowStateMatrix G h) B := by
    refine le_tolerance_of_forall_lt hκ hπ fun eps heps0 heps ↦ isCertifiedLevel_iff.mpr
      ⟨heps0, fun W V x xTilde U hrun hW hV ↦ ?_⟩
    have hrun' := isPhysicalRun_iff.mp hrun
    have hU : U = holdInput m N := hrun'.2.2.1.trans (predeterminedPolicy_apply _ _)
    have hdyn : nextBlock x = slowStateMatrix G h * prevBlock x + B * holdInput m N + W :=
      hU ▸ hrun'.2.2.2
    have hsum : eps + κ * eps ≤ ε₀ := by
      calc eps + κ * eps = (1 + κ) * eps := by ring
        _ ≤ (1 + κ) * c_att := mul_le_mul_of_nonneg_left heps.le (by linarith)
        _ = ε₀ := mul_div_cancel₀ ε₀ (by linarith)
    have hW' : ‖W‖ ≤ eps * Real.sqrt (m * N : ℕ) := by simpa only [Nat.cast_mul] using hW
    have hV' : ‖V‖ ≤ (κ * eps) * Real.sqrt (m * N : ℕ) := by
      simpa only [Nat.cast_mul, mul_assoc] using hV
    have hKP := hcert h hh0 hh_le eps (κ * eps) heps0 (mul_nonneg hκ heps0) hsum W V x xTilde
      hrun'.1 hdyn hrun'.2.1 hW' hV'
    have hcompat : IsCertificate (compatibilitySet (eps * Real.sqrt ↑(m * N))
        (κ * eps * Real.sqrt ↑(m * N)) xTilde (holdInput m N)) (h • Kct) P := by
      simpa only [mul_assoc] using hKP
    rw [hU]
    exact isCertifiable_iff.mpr
      ⟨⟨(slowStateMatrix G h, B), hU ▸ hrun.mem_compatibilitySet hW hV⟩, h • Kct, P, hcompat⟩
  exact ⟨htol, htol.trans (tolerance_le_oracleTolerance hκ hT_pos hπ _ B)⟩

end PerturbationAndAttainment

end Papers.arxiv_2610_02187
