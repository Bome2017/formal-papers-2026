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

public import Papers.arxiv_2610_02187.InformationCriteria
public import Papers.arxiv_2610_02187.Model
public import Papers.arxiv_2610_02187.RecordDuality
public import Papers.arxiv_2610_02187.Tolerance
public import Papers.arxiv_2610_02187.TransferAndParseval
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Basic

import PaperLib.Optimization.Conic.YakubovichSLemma
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Modal Bound and Complex Actuator Perturbation Certificate

This module formalizes the modal pencil bound and complex actuator perturbation estimates from
Appendix G of Peregudin and Dinh (`arXiv:2610.02187v1`):

1. **Modal bound (`\eqref{eq:app-modal}`)**: for any certified level `ε ≥ 0` under a causal policy
   and any left eigenvector `vᵀ A = λ vᵀ`, `max{1, |λ|} · ε ‖v‖₂ ≤ √m ‖vᵀ B‖₂`.
2. **Complex extension of real quadratic certificates and actuator gain bound
   (`\eqref{eq:app-actuator-gain}`)**: via Yakubovich's homogeneous $\mathcal{S}$-lemma, any
   common quadratic Lyapunov certificate `(K, P)` on the real ball `{E : ‖E‖ ≤ r_B}` extends
   strictly to complex perturbations `‖E_c‖ ≤ r_B`, ruling out unit-circle closed-loop eigenvalues
   and yielding `‖K (z I - D)⁻¹‖ < r_B⁻¹` for all `|z| = 1`.

Spectral-group estimates (`\eqref{eq:app-group}`) are formalized in `SpectralGroupBounds`.

## Main declarations

- `max_one_norm_mul_modal_bound_of_isCertifiedLevel`, `modal_bound_of_isCertifiedLevel`:
  modal pencil bound `\eqref{eq:app-modal}` for left eigenvectors of `A`.
- `complex_actuator_certificate_of_real`: complex S-lemma extension of a real quadratic
  certificate and strict unit-circle actuator gain bound `\eqref{eq:app-actuator-gain}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.02187v1`), Appendix G
(`\label{app:boundary}`, `\eqref{eq:app-modal}`, `\eqref{eq:app-actuator-gain}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_02187

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Complex Vector Norms, Matrix Action Helpers, and Modal Bound -/

section ModalBound

private lemma l2VecNormC_eq_zero_iff {k : Type*} [Fintype k] (v : k → ℂ) :
    l2VecNormC v = 0 ↔ v = 0 := by
  rw [l2VecNormC_def, norm_eq_zero]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ by simp [h]⟩

lemma l2VecNormC_smul {k : Type*} [Fintype k] (c : ℂ) (v : k → ℂ) :
    l2VecNormC (c • v) = ‖c‖ * l2VecNormC v := by
  simp [l2VecNormC_def, norm_smul]

lemma l2VecNormC_star {k : Type*} [Fintype k] (v : k → ℂ) :
    l2VecNormC (star v) = l2VecNormC v := by
  refine le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero (l2VecNormC_nonneg _) ?_)
    (le_of_pow_le_pow_left₀ two_ne_zero (l2VecNormC_nonneg _) ?_)
  · rw [l2VecNormC_sq, l2VecNormC_sq]; simp
  · rw [l2VecNormC_sq, l2VecNormC_sq]; simp

private lemma l2VecNormC_mulVec_le {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq b] (M : Matrix a b ℂ) (v : b → ℂ) :
    l2VecNormC (M *ᵥ v) ≤ ‖M‖ * l2VecNormC v := by
  have h := M.l2_opNorm_mulVec (WithLp.toLp 2 v)
  rw [l2VecNormC_def, l2VecNormC_def]
  exact h

lemma l2VecNormC_vecMul_le {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq b] (v : a → ℂ) (M : Matrix a b ℂ) :
    l2VecNormC (v ᵥ* M) ≤ ‖M‖ * l2VecNormC v := by
  classical
  have h1 : v ᵥ* M = star (Mᴴ *ᵥ star v) := by
    ext j; simp [vecMul, mulVec, dotProduct, mul_comm]
  rw [h1, l2VecNormC_star]
  calc l2VecNormC (Mᴴ *ᵥ star v)
      ≤ ‖Mᴴ‖ * l2VecNormC (star v) := l2VecNormC_mulVec_le Mᴴ (star v)
    _ = ‖M‖ * l2VecNormC v := by rw [Matrix.l2_opNorm_conjTranspose, l2VecNormC_star]

lemma l2OpNorm_le_of_mulVec_real {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq b] {M : Matrix a b ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : EuclideanSpace ℝ b,
      ‖(EuclideanSpace.equiv a ℝ).symm (M *ᵥ x.ofLp)‖ ≤ C * ‖x‖) :
    ‖M‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ h x

lemma l2OpNormC_le_of_mulVec {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq b] {M : Matrix a b ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : EuclideanSpace ℂ b,
      ‖(EuclideanSpace.equiv a ℂ).symm (M *ᵥ x.ofLp)‖ ≤ C * ‖x‖) :
    ‖M‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ h x

lemma eq_stateTrajMat_zero_of_isPhysicalRun {n m T : ℕ}
    {π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {x xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    (hrun : IsPhysicalRun π A B 0 0 x xTilde U) :
    x = stateTrajMat A B U 0 := by
  rw [isPhysicalRun_iff] at hrun
  ext i ⟨k, hk⟩
  induction k generalizing i with
  | zero =>
    change x i 0 = stateTrajMat A B U 0 i 0
    rw [hrun.1 i, stateTrajMat_zero]
  | succ k ih =>
    let t : Fin T := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    have h1 := congrFun (congrFun hrun.2.2.2 i) t
    have h2 := congrFun (congrFun (nextBlock_stateTrajMat A B U 0) i) t
    simp only [nextBlock_apply, Matrix.add_apply, Matrix.zero_apply, add_zero, Matrix.mul_apply,
      prevBlock_apply] at h1 h2
    change x i t.succ = stateTrajMat A B U 0 i t.succ
    rw [h1, h2]
    refine congrArg (· + ∑ r : Fin m, B i r * U r t) ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact congrArg (A i j * ·) (ih j (Nat.lt_trans t.isLt (Nat.lt_succ_self T)))

private lemma complex_modal_sq_identity (s y lam f : ℂ) (hy : y = lam * s + f) :
    ‖s - star lam * y‖ ^ 2 + (1 - ‖lam‖ ^ 2) * (‖y‖ ^ 2 - ‖s‖ ^ 2) = ‖f‖ ^ 2 := by
  have hy_re : y.re = lam.re * s.re - lam.im * s.im + f.re := by
    rw [hy]; simp [Complex.add_re, Complex.mul_re]
  have hy_im : y.im = lam.re * s.im + lam.im * s.re + f.im := by
    rw [hy]; simp [Complex.add_im, Complex.mul_im]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, hy_re,
    hy_im]
  ring

/-- Unnormalized modal bound (`\eqref{eq:app-modal}`, Appendix G): if `ε ≥ 0` is certified under a
causal policy `π` and `vᵀ A = λ vᵀ` is a left eigenvector of `A`, then
`max{1, |λ|} · ε ‖v‖₂ ≤ √m ‖vᵀ B‖₂`. -/
theorem max_one_norm_mul_modal_bound_of_isCertifiedLevel {n m T : ℕ} [NeZero n]
    (hT : 1 ≤ T)
    {π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ} (hπ : IsCausalPolicy π)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {eps : ℝ}
    (hcert : IsCertifiedLevel 0 T π A B eps)
    {v : Fin n → ℂ} {lam : ℂ} (hv : v ᵥ* (A.map Complex.ofRealHom) = lam • v) :
    max 1 ‖lam‖ * (eps * l2VecNormC v) ≤
      Real.sqrt m * l2VecNormC (fun r : Fin m ↦ (v ᵥ* (B.map Complex.ofRealHom)) r) := by
  have heps0 : 0 ≤ eps := (isCertifiedLevel_iff.mp hcert).1
  obtain ⟨⟨x0, xTilde0, U0⟩, hrun, -⟩ := existsUnique_physicalRun hπ A B 0 0
  dsimp only at hrun
  have hrun' := isPhysicalRun_iff.mp hrun
  have hxTilde : xTilde0 = x0 := by rw [hrun'.2.1, add_zero]
  have hcompat := (isCertifiedLevel_iff.mp hcert).2 0 0 x0 xTilde0 U0 hrun
    (by rw [norm_zero]; positivity) (by rw [norm_zero]; simp)
  rw [hxTilde, zero_mul, zero_mul,
    compatibilitySet_zero_eq_algCompatibilitySet (eps * Real.sqrt T) hrun'.1 U0] at hcompat
  have hdyn0 : nextBlock x0 = A * prevBlock x0 + B * U0 := by
    simpa only [add_zero] using hrun'.2.2.2
  have hmargin_lt :=
    (isCertifiable_algCompatibilitySet_iff_lt_recordMargin_of_exactFit
      (mul_nonneg heps0 (Real.sqrt_nonneg _)) hdyn0).mp hcompat
  let X0 := prevBlock x0
  let Y0 := nextBlock x0
  let Ac := A.map Complex.ofRealHom
  let Bc := B.map Complex.ofRealHom
  let s : Fin T → ℂ := fun t ↦ ∑ i : Fin n, v i * (X0 i t : ℂ)
  let y : Fin T → ℂ := fun t ↦ ∑ i : Fin n, v i * (Y0 i t : ℂ)
  let f : Fin T → ℂ := fun t ↦ ∑ r : Fin m, (v ᵥ* Bc) r * (U0 r t : ℂ)
  have hy_step : ∀ t : Fin T, y t = lam * s t + f t := fun t ↦ by
    have hcol : ∀ i : Fin n,
        (Y0 i t : ℂ) = ∑ j : Fin n, Ac i j * (X0 j t : ℂ) + ∑ r : Fin m, Bc i r * (U0 r t : ℂ) := by
      intro i
      have hreal := congrFun (congrFun hdyn0 i) t
      simp only [Matrix.add_apply, Matrix.mul_apply] at hreal
      have hc := congrArg Complex.ofRealHom hreal
      simpa only [Y0, X0, Ac, Bc, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul] using hc
    calc y t
        = ∑ i : Fin n, v i *
            (∑ j : Fin n, Ac i j * (X0 j t : ℂ) + ∑ r : Fin m, Bc i r * (U0 r t : ℂ)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hcol i]
      _ = (∑ j : Fin n, (v ᵥ* Ac) j * (X0 j t : ℂ)) +
            ∑ r : Fin m, (v ᵥ* Bc) r * (U0 r t : ℂ) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, vecMul, dotProduct,
            Finset.sum_mul]
          congr 1
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
              (mul_assoc (v i) (Ac i j) (X0 j t : ℂ)).symm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦
              (mul_assoc (v i) (Bc i r) (U0 r t : ℂ)).symm
      _ = lam * s t + f t := by
          rw [hv, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hsum_sy : ∑ t : Fin T, ‖s t‖ ^ 2 ≤ ∑ t : Fin T, ‖y t‖ ^ 2 := by
    let z : Fin (T + 1) → ℂ := fun k ↦ ∑ i : Fin n, v i * (x0 i k : ℂ)
    have hz0 : z 0 = 0 := by simp [z, hrun'.1]
    have hcast_sum :
        ∑ k : Fin (T + 1), ‖z k‖ ^ 2 = (∑ t : Fin T, ‖s t‖ ^ 2) + ‖z (Fin.last T)‖ ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [z, s, X0, prevBlock_apply]
    have hsucc_sum :
        ∑ k : Fin (T + 1), ‖z k‖ ^ 2 = ‖z 0‖ ^ 2 + ∑ t : Fin T, ‖y t‖ ^ 2 := by
      rw [Fin.sum_univ_succ]
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [z, y, Y0, nextBlock_apply]
    rw [hz0, norm_zero, sq, mul_zero, zero_add] at hsucc_sum
    linarith [sq_nonneg ‖z (Fin.last T)‖]
  have hf_sum : ∑ t : Fin T, ‖f t‖ ^ 2 ≤ (m : ℝ) * (T : ℝ) * l2VecNormC (v ᵥ* Bc) ^ 2 := by
    have hU_col := (isCausalPolicy_iff.mp hπ).1 xTilde0
    rw [← hrun'.2.2.1] at hU_col
    have hterm : ∀ t : Fin T, ‖f t‖ ^ 2 ≤ l2VecNormC (v ᵥ* Bc) ^ 2 * (m : ℝ) := fun t ↦ by
      have hcs : ‖f t‖ ^ 2 ≤
          (∑ r : Fin m, ‖(v ᵥ* Bc) r‖ ^ 2) * ∑ r : Fin m, ‖(U0 r t : ℂ)‖ ^ 2 := by
        calc ‖f t‖ ^ 2
            ≤ (∑ r : Fin m, ‖(v ᵥ* Bc) r‖ * ‖(U0 r t : ℂ)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq
                (Finset.sum_congr rfl fun r _ ↦ norm_mul _ _)) 2
          _ ≤ (∑ r : Fin m, ‖(v ᵥ* Bc) r‖ ^ 2) * ∑ r : Fin m, ‖(U0 r t : ℂ)‖ ^ 2 :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      have hu_sq : ∑ r : Fin m, ‖(U0 r t : ℂ)‖ ^ 2 ≤ (m : ℝ) := by
        calc ∑ r : Fin m, ‖(U0 r t : ℂ)‖ ^ 2
            ≤ ∑ _r : Fin m, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ by
              have hle : |U0 r t| ≤ 1 := by
                simpa only [colVec_apply, Real.norm_eq_abs] using
                  (norm_le_pi_norm (colVec U0 t) r).trans (hU_col t)
              rw [Complex.norm_real, Real.norm_eq_abs]
              nlinarith [sq_abs (U0 r t), abs_nonneg (U0 r t)]
          _ = (m : ℝ) := by simp
      rw [← l2VecNormC_sq] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_left hu_sq (sq_nonneg _))
    calc ∑ t : Fin T, ‖f t‖ ^ 2
        ≤ ∑ _t : Fin T, (l2VecNormC (v ᵥ* Bc) ^ 2 * (m : ℝ)) :=
          Finset.sum_le_sum fun t _ ↦ hterm t
      _ = (m : ℝ) * (T : ℝ) * l2VecNormC (v ᵥ* Bc) ^ 2 := by simp; ring
  have hT_pos : (0 : ℝ) < Real.sqrt T := Real.sqrt_pos.mpr (by positivity)
  have hpencil : ∀ τ : ℂ, ‖τ‖ ≤ 1 →
      eps * l2VecNormC v * Real.sqrt T ≤ l2VecNormC (fun t : Fin T ↦ s t - τ * y t) := fun τ hτ ↦ by
    have hmul := recordMargin_mul_le_pencil X0 Y0 (star v) τ hτ
    rw [l2VecNormC_star] at hmul
    have hvec : (fun t : Fin T ↦ ∑ i : Fin n, star ((star v) i) * ((X0 i t : ℂ) -
        τ * (Y0 i t : ℂ))) =
        fun t : Fin T ↦ s t - τ * y t := by
      ext t
      simp only [Pi.star_apply, star_star, s, y, mul_sub, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ mul_left_comm (v i) τ (Y0 i t : ℂ)
    rw [hvec] at hmul
    have hmul' : eps * l2VecNormC v * Real.sqrt T ≤ recordMargin X0 Y0 * l2VecNormC v := by
      calc eps * l2VecNormC v * Real.sqrt T
          = eps * Real.sqrt T * l2VecNormC v := by ring
        _ ≤ recordMargin X0 Y0 * l2VecNormC v :=
            mul_le_mul_of_nonneg_right hmargin_lt.le (l2VecNormC_nonneg v)
    exact hmul'.trans hmul
  by_cases hlam : ‖lam‖ ≤ 1
  · rw [max_eq_left hlam, one_mul]
    have hsum_id :
        ∑ t : Fin T, ‖s t - star lam * y t‖ ^ 2 +
          (1 - ‖lam‖ ^ 2) * (∑ t : Fin T, ‖y t‖ ^ 2 - ∑ t : Fin T, ‖s t‖ ^ 2) =
        ∑ t : Fin T, ‖f t‖ ^ 2 := by
      have hid := Finset.sum_congr rfl fun t (_ : t ∈ Finset.univ) ↦
        complex_modal_sq_identity (s t) (y t) lam (f t) (hy_step t)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hid
      exact hid
    have hnorm_le : l2VecNormC (fun t : Fin T ↦ s t - star lam * y t) ≤
        Real.sqrt m * l2VecNormC (v ᵥ* Bc) * Real.sqrt T := by
      have hsq : l2VecNormC (fun t : Fin T ↦ s t - star lam * y t) ^ 2 ≤
          (Real.sqrt m * l2VecNormC (v ᵥ* Bc) * Real.sqrt T) ^ 2 := by
        rw [l2VecNormC_sq]
        have hle1 : ∑ t : Fin T, ‖s t - star lam * y t‖ ^ 2 ≤ ∑ t : Fin T, ‖f t‖ ^ 2 := by
          have h1lam : 0 ≤ 1 - ‖lam‖ ^ 2 := by nlinarith [norm_nonneg lam]
          nlinarith [mul_nonneg h1lam (sub_nonneg.mpr hsum_sy)]
        calc ∑ t : Fin T, ‖s t - star lam * y t‖ ^ 2
            ≤ (m : ℝ) * (T : ℝ) * l2VecNormC (v ᵥ* Bc) ^ 2 := hle1.trans hf_sum
          _ = (Real.sqrt m * l2VecNormC (v ᵥ* Bc) * Real.sqrt T) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m),
                Real.sq_sqrt (Nat.cast_nonneg T)]; ring
      exact le_of_pow_le_pow_left₀ two_ne_zero
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg m) (l2VecNormC_nonneg _)) (Real.sqrt_nonneg T))
        hsq
    exact le_of_mul_le_mul_right ((hpencil (star lam) (by simpa using hlam)).trans hnorm_le) hT_pos
  · push Not at hlam
    rw [max_eq_right hlam.le]
    have hlam0 : lam ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hlam)
    have hdiff : ∀ t : Fin T, s t - lam⁻¹ * y t = -(lam⁻¹ * f t) := fun t ↦ by
      rw [hy_step t, mul_add, ← mul_assoc, inv_mul_cancel₀ hlam0, one_mul]; ring
    have hnorm_le : l2VecNormC (fun t : Fin T ↦ s t - lam⁻¹ * y t) ≤
        ‖lam‖⁻¹ * (Real.sqrt m * l2VecNormC (v ᵥ* Bc)) * Real.sqrt T := by
      have hsq : l2VecNormC (fun t : Fin T ↦ s t - lam⁻¹ * y t) ^ 2 ≤
          (‖lam‖⁻¹ * (Real.sqrt m * l2VecNormC (v ᵥ* Bc)) * Real.sqrt T) ^ 2 := by
        rw [l2VecNormC_sq]
        have heq : ∑ t : Fin T, ‖s t - lam⁻¹ * y t‖ ^ 2 =
            (‖lam‖⁻¹) ^ 2 * ∑ t : Fin T, ‖f t‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [hdiff t, norm_neg, norm_mul, norm_inv, mul_pow]
        rw [heq]
        calc (‖lam‖⁻¹) ^ 2 * ∑ t : Fin T, ‖f t‖ ^ 2
            ≤ (‖lam‖⁻¹) ^ 2 * ((m : ℝ) * (T : ℝ) * l2VecNormC (v ᵥ* Bc) ^ 2) :=
              mul_le_mul_of_nonneg_left hf_sum (sq_nonneg _)
          _ = (‖lam‖⁻¹ * (Real.sqrt m * l2VecNormC (v ᵥ* Bc)) * Real.sqrt T) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m),
                Real.sq_sqrt (Nat.cast_nonneg T)]; ring
      exact le_of_pow_le_pow_left₀ two_ne_zero
        (mul_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg lam))
          (mul_nonneg (Real.sqrt_nonneg m) (l2VecNormC_nonneg _))) (Real.sqrt_nonneg T)) hsq
    have hcomb := le_of_mul_le_mul_right
      ((hpencil lam⁻¹ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hlam.le)).trans hnorm_le)
      hT_pos
    have hmul := mul_le_mul_of_nonneg_left hcomb (norm_nonneg lam)
    rw [← mul_assoc] at hmul ⊢
    rwa [← mul_assoc ‖lam‖, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hlam0), one_mul] at hmul

/-- Normalized modal bound (`\eqref{eq:app-modal}`, Appendix G): if `ε ≥ 0` is certified under a
causal policy `π` and `vᵀ A = λ vᵀ` is a left eigenvector of `A`, then
`ε ‖v‖₂ ≤ √m ‖vᵀ B‖₂ / max{1, |λ|}`. -/
theorem modal_bound_of_isCertifiedLevel {n m T : ℕ} [NeZero n] (hT : 1 ≤ T)
    {π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ} (hπ : IsCausalPolicy π)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {eps : ℝ}
    (hcert : IsCertifiedLevel 0 T π A B eps)
    {v : Fin n → ℂ} {lam : ℂ} (hv : v ᵥ* (A.map Complex.ofRealHom) = lam • v) :
    eps * l2VecNormC v ≤
      Real.sqrt m * l2VecNormC (fun r : Fin m ↦ (v ᵥ* (B.map Complex.ofRealHom)) r) /
        max 1 ‖lam‖ := by
  have hmax_pos : (0 : ℝ) < max 1 ‖lam‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖lam‖)
  rw [le_div_iff₀ hmax_pos, mul_comm]
  exact max_one_norm_mul_modal_bound_of_isCertifiedLevel hT hπ hcert hv

end ModalBound

/-! ### 2. Complex Extension of Real Quadratic Certificates and Actuator Gain Bound -/

section ComplexActuatorGain

private lemma exists_l2VecNormC_eq_one_mulVec_eq_l2OpNorm {n m : ℕ} [NeZero n]
    (M : Matrix (Fin m) (Fin n) ℂ) :
    ∃ xc : Fin n → ℂ, l2VecNormC xc = 1 ∧ l2VecNormC (M *ᵥ xc) = ‖M‖ := by
  let S : Set (EuclideanSpace ℂ (Fin n)) := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  have hS_ne : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  let f : EuclideanSpace ℂ (Fin n) → ℝ := fun x ↦ ‖M.toEuclideanLin x‖
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := hS_comp.exists_isMaxOn hS_ne hf_cont.continuousOn
  have hx₀_norm : ‖x₀‖ = 1 := by simpa [S] using hx₀_mem
  have hle_op : ‖M‖ ≤ f x₀ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let u : EuclideanSpace ℂ (Fin n) := ((‖y‖⁻¹ : ℝ) : ℂ) • y
      have hu_mem : u ∈ S := by
        simp [S, u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
          inv_mul_cancel₀ hy_pos.ne']
      have hfu : f u ≤ f x₀ := hx₀_max hu_mem
      dsimp only [f, u] at hfu ⊢
      rw [map_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_le_iff₀ hy_pos, mul_comm] at hfu
      exact hfu
  have hge_op : f x₀ ≤ ‖M‖ := by
    dsimp only [f]
    rw [Matrix.l2_opNorm_def]
    have hle := M.toEuclideanLin.toContinuousLinearMap.le_opNorm x₀
    rw [hx₀_norm, mul_one] at hle
    exact hle
  refine ⟨x₀.ofLp, ?_, ?_⟩
  · simpa [l2VecNormC_def] using hx₀_norm
  · have hfeq : l2VecNormC (M *ᵥ x₀.ofLp) = f x₀ := by rw [l2VecNormC_def]; rfl
    exact hfeq.trans (le_antisymm hge_op hle_op)

private lemma exists_real_matrix_mulVec_eq_of_l2VecNorm_le {n m : ℕ} {rB : ℝ} (hrB : 0 < rB)
    {w : Fin n → ℝ} {u : Fin m → ℝ} (hw : l2VecNorm w ≤ rB * l2VecNorm u) :
    ∃ E : Matrix (Fin n) (Fin m) ℝ, ‖E‖ ≤ rB ∧ E *ᵥ u = w := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [l2VecNorm_zero, mul_zero] at hw
    have hw0 : w = 0 := (l2VecNorm_eq_zero_iff w).mp (le_antisymm hw (l2VecNorm_nonneg w))
    exact ⟨0, by simp [hrB.le], by simp [hw0]⟩
  · let c : ℝ := l2VecNorm u
    have hc_pos : 0 < c :=
      lt_of_le_of_ne (l2VecNorm_nonneg u) (Ne.symm (mt (l2VecNorm_eq_zero_iff u).mp hu0))
    let E : Matrix (Fin n) (Fin m) ℝ := (c ^ 2)⁻¹ • Matrix.vecMulVec w u
    refine ⟨E, ?_, ?_⟩
    · refine l2OpNorm_le_of_mulVec_real hrB.le fun y ↦ ?_
      have hEy : E *ᵥ y.ofLp = ((c ^ 2)⁻¹ * (u ⬝ᵥ y.ofLp)) • w := by
        ext i
        simp only [E, mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
          Pi.smul_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hcs : |u ⬝ᵥ y.ofLp| ≤ c * ‖y‖ := by
        have hsq : |u ⬝ᵥ y.ofLp| ^ 2 ≤ (c * ‖y‖) ^ 2 := by
          rw [mul_pow, show c ^ 2 = ∑ j : Fin m, u j ^ 2 from l2VecNorm_sq u,
            EuclideanSpace.norm_sq_eq]
          have h1 : |u ⬝ᵥ y.ofLp| ≤ ∑ j : Fin m, |u j| * |y.ofLp j| := by
            simpa only [dotProduct, abs_mul] using
              (Finset.abs_sum_le_sum_abs (fun j ↦ u j * y.ofLp j) Finset.univ)
          have h2 : (∑ j : Fin m, |u j| * |y.ofLp j|) ^ 2 ≤
              (∑ j : Fin m, |u j| ^ 2) * ∑ j : Fin m, |y.ofLp j| ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ |u j|) (fun j ↦ |y.ofLp j|)
          have h3 : (∑ j : Fin m, |u j| ^ 2) * ∑ j : Fin m, |y.ofLp j| ^ 2 =
              (∑ j : Fin m, u j ^ 2) * ∑ j : Fin m, ‖y j‖ ^ 2 := by
            simp only [sq_abs, Real.norm_eq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (h2.trans_eq h3)
        exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hc_pos.le (norm_nonneg y)) hsq
      change ‖WithLp.toLp 2 (E *ᵥ y.ofLp)‖ ≤ rB * ‖y‖
      rw [← l2VecNorm_def, hEy, l2VecNorm_smul, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (sq_nonneg c))]
      have hw_nonneg : 0 ≤ l2VecNorm w := l2VecNorm_nonneg w
      calc (c ^ 2)⁻¹ * |u ⬝ᵥ y.ofLp| * l2VecNorm w
          ≤ (c ^ 2)⁻¹ * (c * ‖y‖) * (rB * c) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (sq_nonneg c))) hw
              hw_nonneg (by positivity)
        _ = rB * ‖y‖ := by field_simp [hc_pos.ne']
    · ext i
      have hdot : u ⬝ᵥ u = c ^ 2 := (l2VecNorm_sq_eq_dotProduct u).symm
      simp only [E, mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      calc ∑ j : Fin m, (c ^ 2)⁻¹ * (w i * u j) * u j
          = (c ^ 2)⁻¹ * w i * ∑ j : Fin m, u j * u j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (c ^ 2)⁻¹ * w i * c ^ 2 := by rw [← dotProduct, hdot]
        _ = w i := by field_simp [hc_pos.ne']

private def realLyapStepGap {n : ℕ} (D P : Matrix (Fin n) (Fin n) ℝ) (x w : Fin n → ℝ) : ℝ :=
  (D *ᵥ x + w) ⬝ᵥ P *ᵥ (D *ᵥ x + w) - x ⬝ᵥ P *ᵥ x

private lemma realLyapStepGap_smul {n : ℕ} (D P : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x w : Fin n → ℝ) :
    realLyapStepGap D P (c • x) (c • w) = c ^ 2 * realLyapStepGap D P x w := by
  dsimp only [realLyapStepGap]
  rw [mulVec_smul, ← smul_add, mulVec_smul, dotProduct_smul, smul_dotProduct,
    mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  ring

private lemma exists_uniform_lyapunov_margin_on_ball {n m : ℕ} [NeZero n]
    {D : Matrix (Fin n) (Fin n) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {rB : ℝ} (hrB : 0 < rB)
    (hcert : ∀ E : Matrix (Fin n) (Fin m) ℝ, ‖E‖ ≤ rB →
      (P - (D + E * K)ᵀ * P * (D + E * K)).PosDef) :
    ∃ α > 0, ∀ (x w : Fin n → ℝ),
      l2VecNorm w ≤ rB * l2VecNorm (K *ᵥ x) →
      realLyapStepGap D P x w + α * (x ⬝ᵥ x) ≤ 0 := by
  let S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    {p | ‖p.1‖ = 1 ∧ ‖p.2‖ ≤ rB * l2VecNorm (K *ᵥ p.1.ofLp)}
  have hS_ne : S.Nonempty := by
    have hx₁_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨x₁, hx₁⟩ := hx₁_ne
    exact ⟨(x₁, 0), by simpa using hx₁, by simp [mul_nonneg hrB.le (l2VecNorm_nonneg _)]⟩
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | ‖p.1‖ = 1} :=
      isClosed_singleton.preimage continuous_fst.norm
    have hcont2 : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        rB * l2VecNorm (K *ᵥ p.1.ofLp) := by
      simp only [l2VecNorm_def]; fun_prop
    exact h1.inter (isClosed_le continuous_snd.norm hcont2)
  have hS_sub : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (rB * ‖K‖) := by
    rintro ⟨x, w⟩ ⟨hx, hw⟩
    refine ⟨by simp [hx], ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hKx : l2VecNorm (K *ᵥ x.ofLp) ≤ ‖K‖ * 1 := by
      simpa [l2VecNorm_def, hx] using l2VecNorm_mulVec_le K x.ofLp
    calc ‖w‖ ≤ rB * l2VecNorm (K *ᵥ x.ofLp) := hw
      _ ≤ rB * (‖K‖ * 1) := mul_le_mul_of_nonneg_left hKx hrB.le
      _ = rB * ‖K‖ := by ring
  have hS_comp : IsCompact S :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset hS_closed hS_sub
  let g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦
    realLyapStepGap D P p.1.ofLp p.2.ofLp
  have hg_cont : Continuous g := by dsimp only [g, realLyapStepGap]; fun_prop
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := hS_comp.exists_isMaxOn hS_ne hg_cont.continuousOn
  have hp₀_neg : g p₀ < 0 := by
    have hw_bd : l2VecNorm p₀.2.ofLp ≤ rB * l2VecNorm (K *ᵥ p₀.1.ofLp) := by
      rw [l2VecNorm_def]; exact hp₀_mem.2
    obtain ⟨E, hE_norm, hEw⟩ := exists_real_matrix_mulVec_eq_of_l2VecNorm_le hrB hw_bd
    have hx_ne : p₀.1.ofLp ≠ 0 := fun h0 ↦ by
      have h1 : p₀.1 = 0 := (WithLp.ofLp_injective 2).eq_iff.mp h0
      have h2 := hp₀_mem.1
      simp [h1] at h2
    have hpos := (hcert E hE_norm).dotProduct_mulVec_pos hx_ne
    have hstep : D *ᵥ p₀.1.ofLp + p₀.2.ofLp = (D + E * K) *ᵥ p₀.1.ofLp := by
      rw [← hEw, add_mulVec, mulVec_mulVec]
    have hquad :
        p₀.1.ofLp ⬝ᵥ (P - (D + E * K)ᵀ * P * (D + E * K)) *ᵥ p₀.1.ofLp = -g p₀ := by
      dsimp only [g, realLyapStepGap]
      rw [hstep, sub_mulVec, dotProduct_sub, Matrix.mul_assoc (D + E * K)ᵀ P, ← mulVec_mulVec,
        ← mulVec_mulVec, dotProduct_mulVec p₀.1.ofLp (D + E * K)ᵀ, vecMul_transpose]
      ring
    rw [star_trivial, hquad] at hpos
    linarith
  refine ⟨-g p₀, by linarith, fun x w hw ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    rw [Matrix.mulVec_zero, l2VecNorm_zero, mul_zero] at hw
    have hw0 : w = 0 := (l2VecNorm_eq_zero_iff w).mp (le_antisymm hw (l2VecNorm_nonneg w))
    subst hw0
    simp [realLyapStepGap]
  · let c : ℝ := l2VecNorm x
    have hc_pos : 0 < c :=
      lt_of_le_of_ne (l2VecNorm_nonneg x) (Ne.symm (mt (l2VecNorm_eq_zero_iff x).mp hx0))
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (c⁻¹ • x)
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (c⁻¹ • w)
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [← l2VecNorm_def, l2VecNorm_smul, abs_of_nonneg (inv_nonneg.mpr hc_pos.le)]
      exact inv_mul_cancel₀ hc_pos.ne'
    have hv_norm : ‖v‖ ≤ rB * l2VecNorm (K *ᵥ u.ofLp) := by
      dsimp only [u, v]
      rw [← l2VecNorm_def, mulVec_smul, l2VecNorm_smul, l2VecNorm_smul,
        abs_of_nonneg (inv_nonneg.mpr hc_pos.le)]
      calc c⁻¹ * l2VecNorm w ≤ c⁻¹ * (rB * l2VecNorm (K *ᵥ x)) :=
            mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hc_pos.le)
        _ = rB * (c⁻¹ * l2VecNorm (K *ᵥ x)) := by ring
    have hguv : g (u, v) ≤ g p₀ := hp₀_max ⟨hu_norm, hv_norm⟩
    have hscale : g (u, v) = (c⁻¹) ^ 2 * realLyapStepGap D P x w :=
      realLyapStepGap_smul D P c⁻¹ x w
    rw [hscale] at hguv
    have hmul := mul_le_mul_of_nonneg_left hguv (sq_nonneg c)
    have hcancel1 : c ^ 2 * ((c⁻¹) ^ 2 * realLyapStepGap D P x w) = realLyapStepGap D P x w := by
      field_simp [hc_pos.ne']
    have hcancel2 : c ^ 2 * g p₀ = -(-g p₀ * (x ⬝ᵥ x)) := by
      rw [← l2VecNorm_sq_eq_dotProduct]; dsimp only [c]; ring
    rw [hcancel1, hcancel2] at hmul
    linarith

private lemma real_block_quad_f {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (α : ℝ) (x w : Fin n → ℝ) :
    (Sum.elim x w) ⬝ᵥ
        (fromBlocks (Dᵀ * P * D - P + α • (1 : Matrix (Fin n) (Fin n) ℝ)) (Dᵀ * P) (P * D) P) *ᵥ
        (Sum.elim x w) =
      realLyapStepGap D P x w + α * (x ⬝ᵥ x) := by
  dsimp only [realLyapStepGap]
  rw [fromBlocks_mulVec]
  have h1 : x ⬝ᵥ (Dᵀ * P * D - P + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x =
      (D *ᵥ x) ⬝ᵥ P *ᵥ (D *ᵥ x) - x ⬝ᵥ P *ᵥ x + α * (x ⬝ᵥ x) := by
    rw [add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul, Matrix.mul_assoc Dᵀ P D, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec x Dᵀ, vecMul_transpose]
  have h2 : x ⬝ᵥ (Dᵀ * P) *ᵥ w = (D *ᵥ x) ⬝ᵥ P *ᵥ w := by
    rw [← mulVec_mulVec, dotProduct_mulVec x Dᵀ, vecMul_transpose]
  have h3 : w ⬝ᵥ (P * D) *ᵥ x = w ⬝ᵥ P *ᵥ (D *ᵥ x) := by
    rw [← mulVec_mulVec]
  have hrhs : (D *ᵥ x + w) ⬝ᵥ P *ᵥ (D *ᵥ x + w) =
      (D *ᵥ x) ⬝ᵥ P *ᵥ (D *ᵥ x) + (D *ᵥ x) ⬝ᵥ P *ᵥ w + w ⬝ᵥ P *ᵥ (D *ᵥ x) + w ⬝ᵥ P *ᵥ w := by
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
    ring
  have hdot : (Sum.elim x w) ⬝ᵥ
      Sum.elim
        ((Dᵀ * P * D - P + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ Sum.elim x w ∘ Sum.inl +
          (Dᵀ * P) *ᵥ Sum.elim x w ∘ Sum.inr)
        ((P * D) *ᵥ Sum.elim x w ∘ Sum.inl + P *ᵥ Sum.elim x w ∘ Sum.inr) =
      x ⬝ᵥ (Dᵀ * P * D - P + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x +
        x ⬝ᵥ (Dᵀ * P) *ᵥ w + w ⬝ᵥ (P * D) *ᵥ x + w ⬝ᵥ P *ᵥ w := by
    have hinl : Sum.elim x w ∘ Sum.inl = x := rfl
    have hinr : Sum.elim x w ∘ Sum.inr = w := rfl
    rw [hinl, hinr]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  rw [hdot, h1, h2, h3, hrhs]
  ring

private lemma real_block_quad_g {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (rB : ℝ)
    (x w : Fin n → ℝ) :
    (Sum.elim x w) ⬝ᵥ
        (fromBlocks (-(rB ^ 2) • (Kᵀ * K)) (0 : Matrix (Fin n) (Fin n) ℝ)
          (0 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
        (Sum.elim x w) =
      l2VecNorm w ^ 2 - (rB * l2VecNorm (K *ᵥ x)) ^ 2 := by
  rw [fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
    Matrix.one_mulVec]
  have h1 : x ⬝ᵥ (-(rB ^ 2) • (Kᵀ * K)) *ᵥ x = -(rB ^ 2 * ((K *ᵥ x) ⬝ᵥ (K *ᵥ x))) := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose]
    ring
  have hdot : (Sum.elim x w) ⬝ᵥ
      Sum.elim ((-(rB ^ 2) • (Kᵀ * K)) *ᵥ Sum.elim x w ∘ Sum.inl)
        (Sum.elim x w ∘ Sum.inr) =
      x ⬝ᵥ (-(rB ^ 2) • (Kᵀ * K)) *ᵥ x + w ⬝ᵥ w := by
    have hinl : Sum.elim x w ∘ Sum.inl = x := rfl
    have hinr : Sum.elim x w ∘ Sum.inr = w := rfl
    rw [hinl, hinr]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [hdot, h1, ← l2VecNorm_sq_eq_dotProduct, ← l2VecNorm_sq_eq_dotProduct]
  ring

private lemma complex_nonneg_of_real_quad_nonneg {k : Type*} [Fintype k] (Q : Matrix k k ℝ)
    (hQ : ∀ u : k → ℝ, 0 ≤ u ⬝ᵥ Q *ᵥ u) (zc : k → ℂ) :
    0 ≤ (star zc ⬝ᵥ (Q.map Complex.ofRealHom) *ᵥ zc).re := by
  let u : k → ℝ := fun i ↦ (zc i).re
  let v : k → ℝ := fun i ↦ (zc i).im
  have hre : (star zc ⬝ᵥ (Q.map Complex.ofRealHom) *ᵥ zc).re = u ⬝ᵥ Q *ᵥ u + v ⬝ᵥ Q *ᵥ v := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.map_apply, Finset.mul_sum,
      Complex.re_sum, Complex.ofRealHom_eq_coe]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, u, v]
    ring
  rw [hre]
  exact add_nonneg (hQ u) (hQ v)

private lemma complex_strict_lyapunov_of_real_ball {n m : ℕ} [NeZero n]
    {D : Matrix (Fin n) (Fin n) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {rB : ℝ} (hrB : 0 < rB)
    (hcert : ∀ E : Matrix (Fin n) (Fin m) ℝ, ‖E‖ ≤ rB →
      (P - (D + E * K)ᵀ * P * (D + E * K)).PosDef)
    (Ec : Matrix (Fin n) (Fin m) ℂ) (hEc : ‖Ec‖ ≤ rB) (xc : Fin n → ℂ) (hxc : xc ≠ 0) :
    0 < (star xc ⬝ᵥ ((P.map Complex.ofRealHom -
      (D.map Complex.ofRealHom + Ec * K.map Complex.ofRealHom)ᴴ *
        P.map Complex.ofRealHom *
        (D.map Complex.ofRealHom + Ec * K.map Complex.ofRealHom)) *ᵥ xc)).re := by
  obtain ⟨α, hα_pos, hmargin⟩ := exists_uniform_lyapunov_margin_on_ball hrB hcert
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  let M_f : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    fromBlocks (Dᵀ * P * D - P + α • (1 : Matrix (Fin n) (Fin n) ℝ)) (Dᵀ * P) (P * D) P
  let M_g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    fromBlocks (-(rB ^ 2) • (Kᵀ * K)) (0 : Matrix (Fin n) (Fin n) ℝ)
      (0 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)
  have hMf_symm : M_f.IsSymm := by
    rw [Matrix.IsSymm, fromBlocks_transpose, transpose_add, transpose_sub, transpose_mul,
      transpose_mul, transpose_mul, transpose_transpose, transpose_smul, transpose_one, hPsymm.eq,
      ← Matrix.mul_assoc]
  have hMg_symm : M_g.IsSymm := by
    rw [Matrix.IsSymm, fromBlocks_transpose, transpose_smul, transpose_mul, transpose_transpose,
      transpose_zero, transpose_one]
  let Dc := D.map Complex.ofRealHom
  let Kc := K.map Complex.ofRealHom
  let Pc := P.map Complex.ofRealHom
  let wc : Fin n → ℂ := Ec *ᵥ (Kc *ᵥ xc)
  have hquad_pos : 0 < α * l2VecNormC xc ^ 2 := by
    have hxc_pos : 0 < l2VecNormC xc :=
      lt_of_le_of_ne (l2VecNormC_nonneg xc) (Ne.symm (mt (l2VecNormC_eq_zero_iff xc).mp hxc))
    positivity
  have hleft_eq :
      (star xc ⬝ᵥ ((Pc - (Dc + Ec * Kc)ᴴ * Pc * (Dc + Ec * Kc)) *ᵥ xc)).re =
        (star xc ⬝ᵥ Pc *ᵥ xc).re -
          (star (Dc *ᵥ xc + wc) ⬝ᵥ Pc *ᵥ (Dc *ᵥ xc + wc)).re := by
    have hstep : (Dc + Ec * Kc) *ᵥ xc = Dc *ᵥ xc + wc := by
      rw [add_mulVec, ← mulVec_mulVec]
    have hconj : star xc ⬝ᵥ ((Dc + Ec * Kc)ᴴ * Pc * (Dc + Ec * Kc)) *ᵥ xc =
        star (Dc *ᵥ xc + wc) ⬝ᵥ Pc *ᵥ (Dc *ᵥ xc + wc) := by
      rw [← hstep, Matrix.mul_assoc (Dc + Ec * Kc)ᴴ Pc, ← mulVec_mulVec xc (Dc + Ec * Kc)ᴴ,
        ← mulVec_mulVec xc Pc, dotProduct_mulVec, vecMul_conjTranspose, star_star]
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re, hconj]
  have hdot_xc : (star xc ⬝ᵥ xc).re = l2VecNormC xc ^ 2 := by
    rw [l2VecNormC_sq]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  by_cases hK : K = 0
  · have hKc0 : Kc = 0 := by ext i j; simp [Kc, hK]
    have hwc0 : wc = 0 := by simp [wc, hKc0]
    have hreal_nn : ∀ u : Fin n → ℝ,
        0 ≤ u ⬝ᵥ (P - Dᵀ * P * D - α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ u := fun u ↦ by
      have hm := hmargin u 0 (by simp [hK])
      dsimp only [realLyapStepGap] at hm
      rw [add_zero] at hm
      rw [sub_mulVec, sub_mulVec, dotProduct_sub, dotProduct_sub, smul_mulVec, one_mulVec,
        dotProduct_smul, smul_eq_mul, Matrix.mul_assoc Dᵀ P D, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec u Dᵀ, vecMul_transpose]
      linarith
    have hc_nn := complex_nonneg_of_real_quad_nonneg
      (P - Dᵀ * P * D - α • (1 : Matrix (Fin n) (Fin n) ℝ)) hreal_nn xc
    have hmap : ((P - Dᵀ * P * D - α • (1 : Matrix (Fin n) (Fin n) ℝ)).map Complex.ofRealHom) =
        Pc - Dcᴴ * Pc * Dc - (α : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      by_cases hij : i = j <;>
        simp [Pc, Dc, hij, Matrix.mul_apply, conjTranspose_apply, Complex.ofRealHom_eq_coe]
    rw [hmap, sub_mulVec, sub_mulVec, dotProduct_sub, dotProduct_sub, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hc_nn
    rw [hleft_eq, hwc0, add_zero]
    have hconj0 : (star xc ⬝ᵥ (Dcᴴ * Pc * Dc) *ᵥ xc).re =
        (star (Dc *ᵥ xc) ⬝ᵥ Pc *ᵥ (Dc *ᵥ xc)).re := by
      rw [Matrix.mul_assoc Dcᴴ Pc Dc, ← mulVec_mulVec xc Dcᴴ, ← mulVec_mulVec xc Pc,
        dotProduct_mulVec,
        vecMul_conjTranspose, star_star]
    rw [hconj0, hdot_xc] at hc_nn
    linarith
  · obtain ⟨i₀, j₀, hij₀⟩ : ∃ i₀ j₀, K i₀ j₀ ≠ 0 := by
      by_contra! h0; exact hK (Matrix.ext fun i j ↦ h0 i j)
    let x₀ : Fin n → ℝ := Pi.single j₀ 1
    have hKx₀ : K *ᵥ x₀ ≠ 0 := fun h0 ↦ by
      have hi := congrFun h0 i₀
      simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply, x₀] at hi
      exact hij₀ hi
    have hSlater : (Sum.elim x₀ (0 : Fin n → ℝ)) ⬝ᵥ M_g *ᵥ (Sum.elim x₀ (0 : Fin n → ℝ)) < 0 := by
      rw [real_block_quad_g, l2VecNorm_zero]
      have hpos : 0 < l2VecNorm (K *ᵥ x₀) :=
        lt_of_le_of_ne (l2VecNorm_nonneg _) (Ne.symm (mt (l2VecNorm_eq_zero_iff _).mp hKx₀))
      nlinarith [mul_pos hrB hpos]
    have himp : ∀ z : Fin n ⊕ Fin n → ℝ, z ⬝ᵥ M_g *ᵥ z ≤ 0 → z ⬝ᵥ M_f *ᵥ z ≤ 0 := fun z hz ↦ by
      have hzeq : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (i | j) <;> rfl
      rw [hzeq, real_block_quad_g] at hz
      rw [hzeq, real_block_quad_f D]
      have hnorm_le : l2VecNorm (z ∘ Sum.inr) ≤ rB * l2VecNorm (K *ᵥ (z ∘ Sum.inl)) :=
        le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hrB.le (l2VecNorm_nonneg _)) (by linarith)
      exact hmargin (z ∘ Sum.inl) (z ∘ Sum.inr) hnorm_le
    obtain ⟨t, ht0, ht_lmi⟩ :=
      (Matrix.sLemma_homog_iff hMf_symm hMg_symm ⟨Sum.elim x₀ 0, hSlater⟩).mp himp
    let Q := t • M_g - M_f
    have hQ_nn : ∀ u : Fin n ⊕ Fin n → ℝ, 0 ≤ u ⬝ᵥ Q *ᵥ u := fun u ↦ by
      have hle := Matrix.dotProduct_mulVec_nonpos_of_le_zero ht_lmi u
      dsimp only [Q]; rw [sub_mulVec, dotProduct_sub] at hle ⊢; linarith
    let zc : Fin n ⊕ Fin n → ℂ := Sum.elim xc wc
    have hzc_nn := complex_nonneg_of_real_quad_nonneg Q hQ_nn zc
    have hQ_map : Q.map Complex.ofRealHom =
        (t : ℂ) • (M_g.map Complex.ofRealHom) - M_f.map Complex.ofRealHom := by
      ext a b; simp [Q, Complex.ofRealHom_eq_coe]
    rw [hQ_map, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at hzc_nn
    have hg_zc : (star zc ⬝ᵥ (M_g.map Complex.ofRealHom) *ᵥ zc).re =
        l2VecNormC wc ^ 2 - (rB * l2VecNormC (Kc *ᵥ xc)) ^ 2 := by
      have hmap_g : M_g.map Complex.ofRealHom =
          fromBlocks (((-(rB ^ 2) : ℝ) : ℂ) • (Kcᴴ * Kc)) (0 : Matrix (Fin n) (Fin n) ℂ)
            (0 : Matrix (Fin n) (Fin n) ℂ) (1 : Matrix (Fin n) (Fin n) ℂ) := by
        ext (i | i) (j | j) <;>
          by_cases hij : i = j <;>
          simp [M_g, Kc, hij, Matrix.mul_apply, conjTranspose_apply, Complex.ofRealHom_eq_coe]
      rw [hmap_g, fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
        Matrix.one_mulVec]
      have h1 : (star xc ⬝ᵥ (((-(rB ^ 2) : ℝ) : ℂ) • (Kcᴴ * Kc)) *ᵥ xc).re =
          -(rB ^ 2 * l2VecNormC (Kc *ᵥ xc) ^ 2) := by
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, ← mulVec_mulVec, dotProduct_mulVec,
          vecMul_conjTranspose, star_star, l2VecNormC_sq]
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
          Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        ring
      have h2 : (star wc ⬝ᵥ wc).re = l2VecNormC wc ^ 2 := by
        rw [l2VecNormC_sq]
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
          Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hdot : (star zc ⬝ᵥ Sum.elim
          ((((-(rB ^ 2) : ℝ) : ℂ) • (Kcᴴ * Kc)) *ᵥ Sum.elim xc wc ∘ Sum.inl)
          (Sum.elim xc wc ∘ Sum.inr)).re =
          (star xc ⬝ᵥ (((-(rB ^ 2) : ℝ) : ℂ) • (Kcᴴ * Kc)) *ᵥ xc).re +
            (star wc ⬝ᵥ wc).re := by
        have hinl : Sum.elim xc wc ∘ Sum.inl = xc := rfl
        have hinr : Sum.elim xc wc ∘ Sum.inr = wc := rfl
        rw [hinl, hinr]
        simp only [zc, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
          Sum.elim_inr, Pi.star_apply, Complex.add_re, Complex.re_sum]
      rw [hdot, h1, h2]
      ring
    have hg_nonpos : (star zc ⬝ᵥ (M_g.map Complex.ofRealHom) *ᵥ zc).re ≤ 0 := by
      rw [hg_zc]
      have hwc_le : l2VecNormC wc ≤ rB * l2VecNormC (Kc *ᵥ xc) :=
        (l2VecNormC_mulVec_le Ec (Kc *ᵥ xc)).trans
          (mul_le_mul_of_nonneg_right hEc (l2VecNormC_nonneg _))
      nlinarith [l2VecNormC_nonneg wc, mul_nonneg hrB.le (l2VecNormC_nonneg (Kc *ᵥ xc))]
    have hf_zc : (star zc ⬝ᵥ (M_f.map Complex.ofRealHom) *ᵥ zc).re =
        (star (Dc *ᵥ xc + wc) ⬝ᵥ Pc *ᵥ (Dc *ᵥ xc + wc)).re -
          (star xc ⬝ᵥ Pc *ᵥ xc).re + α * l2VecNormC xc ^ 2 := by
      have hmap_f : M_f.map Complex.ofRealHom =
          fromBlocks (Dcᴴ * Pc * Dc - Pc + (α : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
            (Dcᴴ * Pc) (Pc * Dc) Pc := by
        ext (i | i) (j | j) <;>
          by_cases hij : i = j <;>
          simp [M_f, Dc, Pc, hij, Matrix.mul_apply, conjTranspose_apply, Complex.ofRealHom_eq_coe]
      rw [hmap_f, fromBlocks_mulVec]
      have h1 : (star xc ⬝ᵥ ((Dcᴴ * Pc * Dc - Pc + (α : ℂ) • 1) *ᵥ xc)).re =
          (star (Dc *ᵥ xc) ⬝ᵥ Pc *ᵥ (Dc *ᵥ xc)).re - (star xc ⬝ᵥ Pc *ᵥ xc).re +
            α * l2VecNormC xc ^ 2 := by
        rw [add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub, smul_mulVec, one_mulVec,
          dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Matrix.mul_assoc Dcᴴ Pc Dc,
          ← mulVec_mulVec xc Dcᴴ, ← mulVec_mulVec xc Pc, dotProduct_mulVec, vecMul_conjTranspose,
          star_star, hdot_xc]
      have h2 : (star xc ⬝ᵥ (Dcᴴ * Pc) *ᵥ wc).re =
          (star (Dc *ᵥ xc) ⬝ᵥ Pc *ᵥ wc).re := by
        rw [← mulVec_mulVec wc Dcᴴ Pc, dotProduct_mulVec, vecMul_conjTranspose, star_star]
      have h3 : (star wc ⬝ᵥ (Pc * Dc) *ᵥ xc).re =
          (star wc ⬝ᵥ Pc *ᵥ (Dc *ᵥ xc)).re := by
        rw [← mulVec_mulVec xc Pc Dc]
      have hrhs : (star (Dc *ᵥ xc + wc) ⬝ᵥ Pc *ᵥ (Dc *ᵥ xc + wc)).re =
          (star (Dc *ᵥ xc) ⬝ᵥ Pc *ᵥ (Dc *ᵥ xc)).re +
            (star (Dc *ᵥ xc) ⬝ᵥ Pc *ᵥ wc).re +
            (star wc ⬝ᵥ Pc *ᵥ (Dc *ᵥ xc)).re +
            (star wc ⬝ᵥ Pc *ᵥ wc).re := by
        rw [mulVec_add, dotProduct_add, star_add, add_dotProduct, add_dotProduct,
          Complex.add_re, Complex.add_re, Complex.add_re]
        ring
      have hdot : (star zc ⬝ᵥ Sum.elim
          ((Dcᴴ * Pc * Dc - Pc + (α : ℂ) • 1) *ᵥ Sum.elim xc wc ∘ Sum.inl +
            (Dcᴴ * Pc) *ᵥ Sum.elim xc wc ∘ Sum.inr)
          ((Pc * Dc) *ᵥ Sum.elim xc wc ∘ Sum.inl + Pc *ᵥ Sum.elim xc wc ∘ Sum.inr)).re =
          (star xc ⬝ᵥ ((Dcᴴ * Pc * Dc - Pc + (α : ℂ) • 1) *ᵥ xc)).re +
            (star xc ⬝ᵥ (Dcᴴ * Pc) *ᵥ wc).re +
            (star wc ⬝ᵥ (Pc * Dc) *ᵥ xc).re +
            (star wc ⬝ᵥ Pc *ᵥ wc).re := by
        have hinl : Sum.elim xc wc ∘ Sum.inl = xc := rfl
        have hinr : Sum.elim xc wc ∘ Sum.inr = wc := rfl
        rw [hinl, hinr]
        simp only [zc, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
          Sum.elim_inr, Pi.star_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib,
          Complex.add_re, Complex.re_sum]
        ring
      rw [hdot, h1, h2, h3, hrhs]
      ring
    rw [hleft_eq]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ht0 hg_nonpos]

private lemma isUnit_sub_of_strict_complex_lyapunov {n : ℕ}
    {Pc M : Matrix (Fin n) (Fin n) ℂ}
    (hlyap : ∀ x : Fin n → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ ((Pc - Mᴴ * Pc * M) *ᵥ x)).re)
    {z : ℂ} (hz : ‖z‖ = 1) :
    IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - M) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨x, hx_ne, hx_eig⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hMx : M *ᵥ x = z • x := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hx_eig; exact hx_eig.symm
  have h0 : (star x ⬝ᵥ ((Pc - Mᴴ * Pc * M) *ᵥ x)).re = 0 := by
    have hconj : star x ⬝ᵥ (Mᴴ * Pc * M) *ᵥ x = star (M *ᵥ x) ⬝ᵥ Pc *ᵥ (M *ᵥ x) := by
      rw [Matrix.mul_assoc Mᴴ Pc M, ← mulVec_mulVec x Mᴴ, ← mulVec_mulVec x Pc, dotProduct_mulVec,
        vecMul_conjTranspose, star_star]
    rw [sub_mulVec, dotProduct_sub, hconj, hMx, star_smul, mulVec_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one, one_mul, sub_self,
      Complex.zero_re]
  linarith [hlyap x hx_ne]

/-- Complex extension of a real common quadratic Lyapunov certificate and strict unit-circle
actuator gain bound (`\eqref{eq:app-actuator-gain}`, Appendix G): if `(K, P)` certifies
`P - (D + E K)ᵀ P (D + E K) ≻ 0` on the real ball `{E : ‖E‖ ≤ r_B}` (`r_B > 0`), then:
1. the Hermitian Lyapunov inequality holds strictly for every complex `‖E_c‖ ≤ r_B`;
2. `z I - (D + E_c K)` is invertible for every `‖E_c‖ ≤ r_B` and `|z| = 1`;
3. `z I - D` is invertible and `‖K (z I - D)⁻¹‖ < r_B⁻¹` for every `|z| = 1`. -/
theorem complex_actuator_certificate_of_real {n m : ℕ} [NeZero n]
    {D : Matrix (Fin n) (Fin n) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {rB : ℝ} (hrB : 0 < rB)
    (hcert : ∀ E : Matrix (Fin n) (Fin m) ℝ, ‖E‖ ≤ rB →
      (P - (D + E * K)ᵀ * P * (D + E * K)).PosDef) :
    (∀ (Ec : Matrix (Fin n) (Fin m) ℂ), ‖Ec‖ ≤ rB → ∀ (x : Fin n → ℂ), x ≠ 0 →
      0 < (star x ⬝ᵥ ((P.map Complex.ofRealHom -
        (D.map Complex.ofRealHom + Ec * K.map Complex.ofRealHom)ᴴ *
          P.map Complex.ofRealHom *
          (D.map Complex.ofRealHom + Ec * K.map Complex.ofRealHom)) *ᵥ x)).re) ∧
    (∀ (Ec : Matrix (Fin n) (Fin m) ℂ), ‖Ec‖ ≤ rB → ∀ (z : ℂ), ‖z‖ = 1 →
      IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) -
        (D.map Complex.ofRealHom + Ec * K.map Complex.ofRealHom))) ∧
    (∀ (z : ℂ), ‖z‖ = 1 →
      IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - D.map Complex.ofRealHom) ∧
      ‖K.map Complex.ofRealHom *
        (z • (1 : Matrix (Fin n) (Fin n) ℂ) - D.map Complex.ofRealHom)⁻¹‖ < rB⁻¹) := by
  have h1 := fun Ec hEc x hx ↦ complex_strict_lyapunov_of_real_ball hP hrB hcert Ec hEc x hx
  have h2 : ∀ (Ec : Matrix (Fin n) (Fin m) ℂ), ‖Ec‖ ≤ rB → ∀ (z : ℂ), ‖z‖ = 1 →
      IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) -
        (D.map Complex.ofRealHom + Ec * K.map Complex.ofRealHom)) :=
    fun Ec hEc z hz ↦ isUnit_sub_of_strict_complex_lyapunov (h1 Ec hEc) hz
  refine ⟨h1, h2, fun z hz ↦ ?_⟩
  let Dc := D.map Complex.ofRealHom
  let Kc := K.map Complex.ofRealHom
  have hunitD : IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc) := by
    have h0 := h2 0 (by simp [hrB.le]) z hz
    rwa [Matrix.zero_mul, add_zero] at h0
  refine ⟨hunitD, ?_⟩
  let M : Matrix (Fin m) (Fin n) ℂ := Kc * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc)⁻¹
  obtain ⟨xc, hxc_norm, hMxc⟩ := exists_l2VecNormC_eq_one_mulVec_eq_l2OpNorm M
  by_contra! hge
  let yc : Fin m → ℂ := M *ᵥ xc
  let cy : ℝ := l2VecNormC yc
  have hcy_pos : 0 < cy := by
    dsimp only [cy, yc]; rw [hMxc]; exact lt_of_lt_of_le (inv_pos.mpr hrB) hge
  let Ec : Matrix (Fin n) (Fin m) ℂ := ((cy ^ 2)⁻¹ : ℂ) • Matrix.vecMulVec xc (star yc)
  have hEc_norm : ‖Ec‖ ≤ rB := by
    refine l2OpNormC_le_of_mulVec hrB.le fun u ↦ ?_
    have hEu : Ec *ᵥ u.ofLp = (((cy ^ 2)⁻¹ : ℂ) * (star yc ⬝ᵥ u.ofLp)) • xc := by
      ext i
      simp only [Ec, mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        Pi.smul_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hcs : ‖star yc ⬝ᵥ u.ofLp‖ ≤ cy * ‖u‖ := by
      have hsq : ‖star yc ⬝ᵥ u.ofLp‖ ^ 2 ≤ (cy * ‖u‖) ^ 2 := by
        rw [mul_pow, show cy ^ 2 = ∑ j : Fin m, ‖yc j‖ ^ 2 from l2VecNormC_sq yc,
          EuclideanSpace.norm_sq_eq]
        calc ‖star yc ⬝ᵥ u.ofLp‖ ^ 2
            ≤ (∑ j : Fin m, ‖yc j‖ * ‖u.ofLp j‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq
                (Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul, Pi.star_apply, norm_star])) 2
          _ ≤ (∑ j : Fin m, ‖yc j‖ ^ 2) * ∑ j : Fin m, ‖u.ofLp j‖ ^ 2 :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hcy_pos.le (norm_nonneg u)) hsq
    change ‖WithLp.toLp 2 (Ec *ᵥ u.ofLp)‖ ≤ rB * ‖u‖
    rw [← l2VecNormC_def, hEu, l2VecNormC_smul, hxc_norm, mul_one, norm_mul,
      norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hcy_pos.le]
    have hcy_inv : cy⁻¹ ≤ rB := by
      rw [inv_le_comm₀ hcy_pos hrB]; dsimp only [cy, yc]; rwa [hMxc]
    calc (cy ^ 2)⁻¹ * ‖star yc ⬝ᵥ u.ofLp‖
        ≤ (cy ^ 2)⁻¹ * (cy * ‖u‖) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (sq_nonneg cy))
      _ = cy⁻¹ * ‖u‖ := by field_simp [hcy_pos.ne']
      _ ≤ rB * ‖u‖ := mul_le_mul_of_nonneg_right hcy_inv (norm_nonneg u)
  have hEcyc : Ec *ᵥ yc = xc := by
    ext i
    have hdot : star yc ⬝ᵥ yc = ((cy ^ 2 : ℝ) : ℂ) := by
      rw [l2VecNormC_sq]
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.star_def,
        Complex.conj_mul', Complex.ofReal_pow]
    simp only [Ec, mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    calc ∑ j : Fin m, ((cy ^ 2)⁻¹ : ℂ) * (xc i * star (yc j)) * yc j
        = ((cy ^ 2)⁻¹ : ℂ) * xc i * ∑ j : Fin m, star (yc j) * yc j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ((cy ^ 2)⁻¹ : ℂ) * xc i * ((cy ^ 2 : ℝ) : ℂ) := by
          rw [show (∑ j : Fin m, star (yc j) * yc j) = star yc ⬝ᵥ yc from rfl, hdot]
      _ = xc i := by
          have hne : (cy : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcy_pos.ne'
          push_cast; field_simp [hne]
  let w : Fin n → ℂ := (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc)⁻¹ *ᵥ xc
  have hw_eq : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Dc) *ᵥ w = xc := by
    dsimp only [w]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunitD),
      one_mulVec]
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    rw [hw0, Matrix.mulVec_zero] at hw_eq
    rw [← hw_eq] at hxc_norm
    simp [l2VecNormC_def] at hxc_norm
  have hKw : Kc *ᵥ w = yc := by dsimp only [w, yc, M]; rw [mulVec_mulVec]
  have heig : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - (Dc + Ec * Kc)) *ᵥ w = 0 := by
    rw [sub_add_eq_sub_sub, sub_mulVec, ← mulVec_mulVec w Ec Kc, hw_eq, hKw, hEcyc, sub_self]
  exact (fun h ↦ by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at h
    exact h (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, heig⟩)) (h2 Ec hEc_norm z hz)

end ComplexActuatorGain


end Papers.arxiv_2610_02187
