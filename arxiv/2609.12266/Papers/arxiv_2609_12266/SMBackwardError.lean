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
# Backward Error Bounds for the Sherman–Morrison Algorithm

This module formalizes the floating-point backward error analysis of the standard Sherman–Morrison
(SM) algorithm (`SM:alg`) from Section 2 and Appendix A of `arXiv:2609.12266`:

- `Papers.arxiv_2609_12266.sm_backward_error_exact`,
  `Papers.arxiv_2609_12266.sm_backward_error_quad`,
  `Papers.arxiv_2609_12266.sm_backward_error_isBigO`: exact algebraic backward-error splitting
  `(eq:SM-back-bnd)` with non-asymptotic bounds, explicit quadratic remainders (`eq:DeltABnd`,
  `eq:DeltvBnd`, `eq:T_Bnd`), and $O(\varepsilon_M^2)$ asymptotic versions (`thm:SM-back-bnd`).
- `Papers.arxiv_2609_12266.smTildeC1`,
  `Papers.arxiv_2609_12266.sm_pertMatrix_norm_exact`,
  `Papers.arxiv_2609_12266.sm_pertMatrix_norm_quad`,
  `Papers.arxiv_2609_12266.sm_pertMatrix_norm_isBigO`: amplification constant $\widetilde{c}_1$
  and bounds on $\|\Delta B\|$ (`lem:C_B_prime`).
- `Papers.arxiv_2609_12266.sm_residual_and_backwardError_exact`,
  `Papers.arxiv_2609_12266.sm_residual_quad`,
  `Papers.arxiv_2609_12266.sm_backwardError_quad`,
  `Papers.arxiv_2609_12266.sm_residual_isBigO`,
  `Papers.arxiv_2609_12266.sm_backwardError_isBigO`: residual (`newResBnd1:eq`) and
  Rigal–Gaches normwise backward error (`newBackErrBnd1:eq`) bounds (`thm:new-SM-BackErrBnd`).
- `Papers.arxiv_2609_12266.sm_residual_cond_quad`,
  `Papers.arxiv_2609_12266.sm_backwardError_cond_quad`,
  `Papers.arxiv_2609_12266.sm_residual_and_backwardError_selfContained_quad`,
  `Papers.arxiv_2609_12266.sm_residual_selfContained_isBigO`,
  `Papers.arxiv_2609_12266.sm_backwardError_selfContained_isBigO`: condition-number
  residual (`newResBnd:eq`) and backward error (`newBackErrBnd:eq`) bounds (`Corollary 2.3`).

## Source correspondence

- `MSM.tex`:
  - Section 2 (`thm:SM-back-bnd`, `eq:SM-back-bnd`, `eq:DeltABnd`, `eq:DeltvBnd`, `eq:T_Bnd`,
    `eq:ADeltaADef`, `eq:vDeltavDef`, `eq:sTDef`),
  - Appendix A (`lem:C_B_prime`),
  - Section 2 (`thm:new-SM-BackErrBnd`, `newResBnd1:eq`, `newBackErrBnd1:eq`, `newResBnd:eq`,
    `newBackErrBnd:eq`).

## Source notes

- In the proof of `thm:SM-back-bnd` (`MSM.tex` L476–490), the intermediate claim
  $|\langle 2 \rangle| \le (1 + \varepsilon_M)^2$ and
  $|\langle 2 \rangle - 1| \le 2\varepsilon_M + \varepsilon_M^2$ does not hold when
  $\langle 2 \rangle = (1 + \delta_1)/(1 + \delta_2)$ contains a division (`eq:theta_alpha_beta`);
  nevertheless, the final bound on $\|\Delta F\|$ (`MSM.tex` L541–561) holds unconditionally for
  all $n \varepsilon_M < 1$ because $\Theta_1, \Theta_2$ come from pure products in `flDot`.
- In Appendix Lemma A.1 (`lem:C_B_prime`, `MSM.tex` L2464), the printed bound writes
  $\widetilde{c}_3$ as a subscript typo for $\widetilde{c}_1$ and omits $O(\varepsilon_M^2)$ terms.
-/

public section

namespace Papers.arxiv_2609_12266

open Filter Topology
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### Private algebraic and rounding-error helpers -/

section Helpers
variable {n : ℕ}

private lemma toEuclideanLin_mul_apply (M N : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  apply WithLp.ofLp_injective 2
  change Matrix.mulVec (M * N) x.ofLp = Matrix.mulVec M (Matrix.mulVec N x.ofLp)
  rw [Matrix.mulVec_mulVec]

private lemma mul_diagPertMatrix_inv_eq {d : Fin n → ℝ} {epsM : ℝ} (heps1 : epsM < 1)
    (hd : ∀ i, |d i| ≤ epsM) :
    diagPertMatrix d * (diagPertMatrix d)⁻¹ = 1 ∧
      (diagPertMatrix d)⁻¹ * diagPertMatrix d = 1 := by
  have hne : ∀ i, 1 + d i ≠ 0 := fun i ↦ by linarith [(abs_le.mp (hd i)).1]
  have hu : IsUnit (diagPertMatrix d) := diagPertMatrix_isUnit hne
  have hdet : IsUnit (diagPertMatrix d).det := (diagPertMatrix d).isUnit_iff_isUnit_det.mp hu
  exact ⟨Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet⟩

private lemma one_sub_mul_le_one_sub_pow (m : ℕ) {u : ℝ} (hu1 : u ≤ 1) :
    1 - (m : ℝ) * u ≤ (1 - u) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : (1 - (k : ℝ) * u) * (1 - u) ≤ (1 - u) ^ k * (1 - u) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 0 ≤ (k : ℝ) * u ^ 2 := by positivity
    nlinarith

private lemma flDot_eq_dotProduct_diagPertMatrix_prod :
    ∀ {m : ℕ} (v y δ η : Fin m → ℝ) {epsM : ℝ}, 0 ≤ epsM → epsM ≤ 1 →
      (∀ i, |δ i| ≤ epsM) → (∀ i, |η i| ≤ epsM) →
      ∃ d : Fin m → ℝ,
        (∀ i, FloatingPoint.IsThetaProd epsM m (d i)) ∧
        (∀ i, (1 - epsM) ^ m ≤ 1 + d i ∧ 1 + d i ≤ (1 + epsM) ^ m) ∧
        FloatingPoint.flDot v y δ η = dotProduct v (Matrix.mulVec (diagPertMatrix d) y)
  | 0, _, _, _, _, _, _, _, _, _ =>
      ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp⟩
  | 1, v, y, δ, _, _, _, _, hδ, _ => by
    refine ⟨fun _ ↦ δ 0, fun _ ↦ FloatingPoint.isThetaProd_of_abs_le (hδ 0), fun _ ↦ ?_, ?_⟩
    · have habs := abs_le.mp (hδ 0)
      simpa using ⟨by linarith, by linarith⟩
    · rw [FloatingPoint.flDot_def, FloatingPoint.flSum_one, diagPertMatrix_def]
      simp [dotProduct, Matrix.add_mulVec]; ring
  | k + 2, v, y, δ, η, epsM, h0, h1, hδ, hη => by
    obtain ⟨d₀, hd₀, hbd₀, heq₀⟩ :=
      flDot_eq_dotProduct_diagPertMatrix_prod (Fin.init v) (Fin.init y) (Fin.init δ) (Fin.init η)
        h0 h1 (fun i ↦ hδ i.castSucc) (fun i ↦ hη i.castSucc)
    let e_last : ℝ := η (Fin.last (k + 1))
    have he_abs : |e_last| ≤ epsM := hη (Fin.last (k + 1))
    have he_last : FloatingPoint.IsThetaProd epsM 1 e_last :=
      FloatingPoint.isThetaProd_of_abs_le he_abs
    let d : Fin (k + 2) → ℝ := Fin.snoc
      (fun j : Fin (k + 1) ↦ (1 + d₀ j) * (1 + e_last) - 1)
      ((1 + δ (Fin.last (k + 1))) * (1 + e_last) - 1)
    refine ⟨d, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [d, Fin.snoc_last]
        have h2 : FloatingPoint.IsThetaProd epsM 2
            ((1 + δ (Fin.last (k + 1))) * (1 + e_last) - 1) :=
          (FloatingPoint.isThetaProd_of_abs_le (hδ (Fin.last (k + 1)))).mul he_last
        exact h2.mono h0 (by omega)
      · intro j
        simp only [d, Fin.snoc_castSucc]
        exact (hd₀ j).mul he_last
    · intro i
      have h1me : 0 ≤ 1 - epsM := by linarith
      have he := abs_le.mp he_abs
      refine Fin.lastCases ?_ ?_ i
      · simp only [d, Fin.snoc_last]
        have hdl := abs_le.mp (hδ (Fin.last (k + 1)))
        have hlo2 : (1 - epsM) ^ 2 ≤ (1 + δ (Fin.last (k + 1))) * (1 + e_last) := by
          rw [sq]; exact mul_le_mul (by linarith) (by linarith) h1me (by linarith)
        have hhi2 : (1 + δ (Fin.last (k + 1))) * (1 + e_last) ≤ (1 + epsM) ^ 2 := by
          rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        have hlo : (1 - epsM) ^ (k + 2) ≤ (1 - epsM) ^ 2 :=
          pow_le_pow_of_le_one h1me (by linarith) (by omega)
        have hhi : (1 + epsM) ^ 2 ≤ (1 + epsM) ^ (k + 2) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        exact ⟨by linarith, by linarith⟩
      · intro j
        simp only [d, Fin.snoc_castSucc]
        have hj := hbd₀ j
        have hlo : (1 - epsM) ^ (k + 2) ≤ (1 + d₀ j) * (1 + e_last) := by
          rw [pow_succ]
          exact mul_le_mul hj.1 (by linarith) h1me (le_trans (pow_nonneg h1me _) hj.1)
        have hhi : (1 + d₀ j) * (1 + e_last) ≤ (1 + epsM) ^ (k + 2) := by
          rw [pow_succ]
          exact mul_le_mul hj.2 (by linarith) (by linarith) (by positivity)
        exact ⟨by linarith, by linarith⟩
    · rw [FloatingPoint.flDot_def, FloatingPoint.flSum_succ_succ]
      have hinit : FloatingPoint.flSum (Fin.init fun i ↦ v i * y i * (1 + δ i)) (Fin.init η) =
          FloatingPoint.flDot (Fin.init v) (Fin.init y) (Fin.init δ) (Fin.init η) := by
        rw [FloatingPoint.flDot_def]; rfl
      rw [hinit, heq₀]
      change (dotProduct (Fin.init v) (Matrix.mulVec (diagPertMatrix d₀) (Fin.init y)) +
          v (Fin.last (k + 1)) * y (Fin.last (k + 1)) * (1 + δ (Fin.last (k + 1)))) *
          (1 + e_last) =
        dotProduct v (Matrix.mulVec (diagPertMatrix d) y)
      simp only [dotProduct]
      rw [Fin.sum_univ_castSucc (n := k + 1), add_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [diagPertMatrix_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal,
          Pi.add_apply, Fin.init, d, Fin.snoc_castSucc]
        ring
      · simp only [diagPertMatrix_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal,
          Pi.add_apply, d, Fin.snoc_last]
        ring

private lemma norm_theta34_inv_sub_one_le {d_3 d_4 : Fin n → ℝ} {epsM : ℝ}
    (heps0 : 0 ≤ epsM) (heps1 : epsM < 1) (hd3 : ∀ i, |d_3 i| ≤ epsM)
    (hd4 : ∀ i, |d_4 i| ≤ epsM) :
    ‖(diagPertMatrix d_3)⁻¹ * (diagPertMatrix d_4)⁻¹ - 1‖ ≤
      (2 * epsM - epsM ^ 2) / (1 - epsM) ^ 2 := by
  have h1e : 0 < 1 - epsM := sub_pos.mpr heps1
  have hid : (diagPertMatrix d_3)⁻¹ * (diagPertMatrix d_4)⁻¹ - 1 =
      (diagPertMatrix d_3)⁻¹ * ((diagPertMatrix d_4)⁻¹ - 1) + ((diagPertMatrix d_3)⁻¹ - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one]; abel
  calc ‖(diagPertMatrix d_3)⁻¹ * (diagPertMatrix d_4)⁻¹ - 1‖
      ≤ ‖(diagPertMatrix d_3)⁻¹‖ * ‖(diagPertMatrix d_4)⁻¹ - 1‖ +
          ‖(diagPertMatrix d_3)⁻¹ - 1‖ := by
        rw [hid]; exact le_trans (norm_add_le _ _) (add_le_add (norm_mul_le _ _) le_rfl)
    _ ≤ (1 / (1 - epsM)) * (epsM / (1 - epsM)) + epsM / (1 - epsM) :=
        add_le_add (mul_le_mul (l2_opNorm_diagPertMatrix_inv_le heps0 heps1 hd3)
          (l2_opNorm_diagPertMatrix_inv_sub_one_le heps0 heps1 hd4) (norm_nonneg _)
          (by positivity)) (l2_opNorm_diagPertMatrix_inv_sub_one_le heps0 heps1 hd3)
    _ = (2 * epsM - epsM ^ 2) / (1 - epsM) ^ 2 := by field_simp [h1e.ne']; ring

private lemma norm_theta2_theta34_inv_sub_one_le {d_z d_3 d_4 : Fin n → ℝ} {epsM : ℝ}
    (heps0 : 0 ≤ epsM) (heps1 : epsM < 1) (hn_eps : (n : ℝ) * epsM < 1)
    (hdz : ∀ i, FloatingPoint.IsThetaProd epsM n (d_z i))
    (hd3 : ∀ i, |d_3 i| ≤ epsM) (hd4 : ∀ i, |d_4 i| ≤ epsM) :
    ‖diagPertMatrix d_z * (diagPertMatrix d_3)⁻¹ * (diagPertMatrix d_4)⁻¹ - 1‖ ≤
      (FloatingPoint.gammaConst n epsM + 2 * epsM - epsM ^ 2) / (1 - epsM) ^ 2 := by
  have h1e : 0 < 1 - epsM := sub_pos.mpr heps1
  have hgnn : 0 ≤ FloatingPoint.gammaConst n epsM :=
    FloatingPoint.gammaConst_nonneg n heps0 hn_eps
  have hid : diagPertMatrix d_z * (diagPertMatrix d_3)⁻¹ * (diagPertMatrix d_4)⁻¹ - 1 =
      ((diagPertMatrix d_3)⁻¹ * (diagPertMatrix d_4)⁻¹ - 1) +
        (diagPertMatrix d_z - 1) * (diagPertMatrix d_3)⁻¹ * (diagPertMatrix d_4)⁻¹ := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
  calc ‖diagPertMatrix d_z * (diagPertMatrix d_3)⁻¹ * (diagPertMatrix d_4)⁻¹ - 1‖
      ≤ ‖(diagPertMatrix d_3)⁻¹ * (diagPertMatrix d_4)⁻¹ - 1‖ +
          ‖diagPertMatrix d_z - 1‖ * ‖(diagPertMatrix d_3)⁻¹‖ * ‖(diagPertMatrix d_4)⁻¹‖ := by
        rw [hid]
        exact le_trans (norm_add_le _ _) (add_le_add le_rfl (le_trans (norm_mul_le _ _)
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))))
    _ ≤ (2 * epsM - epsM ^ 2) / (1 - epsM) ^ 2 +
          FloatingPoint.gammaConst n epsM * (1 / (1 - epsM)) * (1 / (1 - epsM)) :=
        add_le_add (norm_theta34_inv_sub_one_le heps0 heps1 hd3 hd4) (mul_le_mul
          (mul_le_mul (l2_opNorm_diagPertMatrix_sub_one_le_gammaConst heps0 hn_eps hdz)
            (l2_opNorm_diagPertMatrix_inv_le heps0 heps1 hd3) (norm_nonneg _) hgnn)
          (l2_opNorm_diagPertMatrix_inv_le heps0 heps1 hd4) (norm_nonneg _)
          (mul_nonneg hgnn (by positivity)))
    _ = (FloatingPoint.gammaConst n epsM + 2 * epsM - epsM ^ 2) / (1 - epsM) ^ 2 := by
        field_simp [h1e.ne']; ring

private lemma sm_k2_theta_bound_aux (n : ℕ) (hn : 1 ≤ n) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hnu : (n : ℝ) * u < 1) :
    (1 + u) ^ (n + 1) / (1 - u) - (1 - u) ^ n / (1 + u) ≤
      (1 + u) ^ 2 * FloatingPoint.gammaConst n u + 2 * u + u ^ 2 +
        (FloatingPoint.gammaConst n u + u) / (1 - u) := by
  have h1mu : 0 < 1 - u := sub_pos.mpr hu1
  have h1pu : 0 < 1 + u := by linarith
  rcases n with _ | m
  · omega
  · cases m with
    | zero =>
      simp only [zero_add, Nat.cast_one, pow_one, FloatingPoint.gammaConst_def, one_mul]
      have hden : 0 < (1 + u) * (1 - u) ^ 2 := by positivity
      rw [← sub_nonneg]
      have hid : (1 + u) ^ 2 * (u / (1 - u)) + 2 * u + u ^ 2 + (u / (1 - u) + u) / (1 - u) -
          ((1 + u) ^ (1 + 1) / (1 - u) - (1 - u) / (1 + u)) =
          u ^ 2 * (5 - 3 * u) / ((1 + u) * (1 - u) ^ 2) := by
        field_simp [h1mu.ne', h1pu.ne']; ring
      rw [hid]
      exact div_nonneg (mul_nonneg (sq_nonneg u) (by linarith)) hden.le
    | succ k =>
      set m : ℕ := k + 2
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast show 2 ≤ k + 2 by omega
      have hu_half : u ≤ 1 / 2 := by nlinarith
      have h2u : u ^ 2 ≤ 1 / 4 := by nlinarith
      have h3u : u ^ 3 ≤ 1 / 8 := by nlinarith
      have h4u : u ^ 4 ≤ 1 / 16 := by nlinarith
      have hpow_m : (1 + u) ^ m ≤ 1 + FloatingPoint.gammaConst m u := by
        linarith [FloatingPoint.one_add_pow_sub_one_le_gammaConst m hu0 hnu]
      have hbern : 1 - ((m : ℝ) + 1) * u ≤ (1 - u) ^ (m + 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using one_sub_mul_le_one_sub_pow (m + 1) hu1.le
      have hgamma_ge : (m : ℝ) * u + ((m : ℝ) * u) ^ 2 ≤ FloatingPoint.gammaConst m u := by
        rw [FloatingPoint.gammaConst_def, le_div_iff₀ (sub_pos.mpr hnu)]
        nlinarith [show 0 ≤ ((m : ℝ) * u) ^ 3 by positivity]
      have hc_nn : 0 ≤ 1 + u - u ^ 2 - 2 * u ^ 3 - u ^ 4 := by linarith
      have hm_sq : 2 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      have hpoly1 : 0 ≤ 3 + u - 4 * u ^ 2 - 5 * u ^ 3 - 2 * u ^ 4 := by linarith
      have hpoly2 : 0 ≤ 7 - 9 * u ^ 2 - 10 * u ^ 3 - 4 * u ^ 4 := by linarith
      have hgam_step : ((m : ℝ) * u + ((m : ℝ) * u) ^ 2) *
          (1 + u - u ^ 2 - 2 * u ^ 3 - u ^ 4) ≤
          FloatingPoint.gammaConst m u * (1 + u - u ^ 2 - 2 * u ^ 3 - u ^ 4) :=
        mul_le_mul_of_nonneg_right hgamma_ge hc_nn
      have hrem_ge : u ^ 2 * (7 - 9 * u ^ 2 - 10 * u ^ 3 - 4 * u ^ 4) ≤
          FloatingPoint.gammaConst m u * (1 + u - u ^ 2 - 2 * u ^ 3 - u ^ 4) +
            (u ^ 2 - 2 * u ^ 3 - u ^ 4) - (m : ℝ) * u := by
        have hm_term := mul_le_mul_of_nonneg_right hm2 (mul_nonneg (sq_nonneg u) hpoly1)
        have hmul_sq := mul_le_mul_of_nonneg_right hm_sq (mul_nonneg (sq_nonneg u) hc_nn)
        nlinarith
      have hRHS_simp : ((1 + u) ^ 2 * FloatingPoint.gammaConst m u + 2 * u + u ^ 2 +
          (FloatingPoint.gammaConst m u + u) / (1 - u)) * ((1 - u) * (1 + u)) =
          ((1 - u) * (1 + u) ^ 3 + (1 + u)) * FloatingPoint.gammaConst m u +
            (1 - u ^ 2) * (2 * u + u ^ 2) + u * (1 + u) := by
        field_simp [h1mu.ne']; ring
      have hLHS1 : (1 + u) ^ (m + 2) ≤ (1 + u) ^ 2 * (1 + FloatingPoint.gammaConst m u) := by
        rw [pow_add, mul_comm ((1 + u) ^ m)]; exact mul_le_mul_of_nonneg_left hpow_m (sq_nonneg _)
      have hup : 0 ≤ u ^ 2 * (7 - 9 * u ^ 2 - 10 * u ^ 3 - 4 * u ^ 4) :=
        mul_nonneg (sq_nonneg u) hpoly2
      have hkey : 0 ≤ (((1 - u) * (1 + u) ^ 3 + (1 + u)) - (1 + u) ^ 2) *
            FloatingPoint.gammaConst m u +
          ((1 - u ^ 2) * (2 * u + u ^ 2) + u * (1 + u) -
            (1 + u) ^ 2 + (1 - ((m : ℝ) + 1) * u)) := by linarith
      have hmain : (1 + u) ^ (m + 1) / (1 - u) - (1 - u) ^ m / (1 + u) =
          ((1 + u) ^ (m + 2) - (1 - u) ^ (m + 1)) / ((1 - u) * (1 + u)) := by
        rw [div_sub_div _ _ h1mu.ne' h1pu.ne', pow_succ (1 + u) (m + 1), pow_succ (1 - u) m]
        congr 1; ring
      rw [hmain, div_le_iff₀ (mul_pos h1mu h1pu), hRHS_simp]; nlinarith

private lemma norm_sm_k2_theta1_sub_theta2_theta3_inv_le {d_y d_z d_3 : Fin n → ℝ}
    {δ_θdiv δ_βadd epsM : ℝ} (heps0 : 0 ≤ epsM) (heps1 : epsM < 1) (hn_eps : (n : ℝ) * epsM < 1)
    (hdy : ∀ i, (1 - epsM) ^ n ≤ 1 + d_y i ∧ 1 + d_y i ≤ (1 + epsM) ^ n)
    (hdz : ∀ i, (1 - epsM) ^ n ≤ 1 + d_z i ∧ 1 + d_z i ≤ (1 + epsM) ^ n)
    (hd3 : ∀ i, |d_3 i| ≤ epsM) (hδ1 : |δ_θdiv| ≤ epsM) (hδ2 : |δ_βadd| ≤ epsM) :
    ‖((1 + δ_θdiv) / (1 + δ_βadd)) • diagPertMatrix d_y -
        diagPertMatrix d_z * (diagPertMatrix d_3)⁻¹‖ ≤
      (1 + epsM) ^ 2 * FloatingPoint.gammaConst n epsM + 2 * epsM + epsM ^ 2 +
        (FloatingPoint.gammaConst n epsM + epsM) / (1 - epsM) := by
  have h1mu : 0 < 1 - epsM := sub_pos.mpr heps1
  have h1pu : 0 < 1 + epsM := by linarith
  by_cases hn0 : n = 0
  · subst hn0
    have hmat0 : ((1 + δ_θdiv) / (1 + δ_βadd)) • diagPertMatrix d_y -
        diagPertMatrix d_z * (diagPertMatrix d_3)⁻¹ = 0 := by ext i; exact Fin.elim0 i
    rw [hmat0, norm_zero]
    have hgn : 0 ≤ FloatingPoint.gammaConst 0 epsM :=
      FloatingPoint.gammaConst_nonneg 0 heps0 hn_eps
    positivity
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hδ1m := abs_le.mp hδ1; have hδ2m := abs_le.mp hδ2
    have hk_lo : (1 - epsM) / (1 + epsM) ≤ (1 + δ_θdiv) / (1 + δ_βadd) :=
      div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
    have hk_hi : (1 + δ_θdiv) / (1 + δ_βadd) ≤ (1 + epsM) / (1 - epsM) :=
      div_le_div₀ (by linarith) (by linarith) h1mu (by linarith)
    have hd3_ne : ∀ i, 1 + d_3 i ≠ 0 := fun i ↦ by linarith [(abs_le.mp (hd3 i)).1]
    let c : Fin n → ℝ := fun i ↦
      ((1 + δ_θdiv) / (1 + δ_βadd)) * (1 + d_y i) - (1 + d_z i) * (1 + d_3 i)⁻¹
    have hmat : ((1 + δ_θdiv) / (1 + δ_βadd)) • diagPertMatrix d_y -
        diagPertMatrix d_z * (diagPertMatrix d_3)⁻¹ = Matrix.diagonal c := by
      rw [smul_diagPertMatrix, diagPertMatrix_inv_eq hd3_ne, diagPertMatrix_mul,
        diagPertMatrix_def, diagPertMatrix_def]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply, c]
      split_ifs <;> ring
    have hB_nn : 0 ≤ (1 + epsM) ^ (n + 1) / (1 - epsM) - (1 - epsM) ^ n / (1 + epsM) := by
      have h1 : (1 - epsM) ^ n / (1 + epsM) ≤ (1 + epsM) ^ n / (1 - epsM) := div_le_div₀
        (pow_nonneg h1pu.le n) (pow_le_pow_left₀ h1mu.le (by linarith) n) h1mu (by linarith)
      have h2 : (1 + epsM) ^ n / (1 - epsM) ≤ (1 + epsM) ^ (n + 1) / (1 - epsM) := by
        rw [pow_succ]; exact div_le_div_of_nonneg_right
          (le_mul_of_one_le_right (pow_nonneg h1pu.le n) (by linarith)) h1mu.le
      linarith
    have hc_le : ∀ i : Fin n, |c i| ≤
        (1 + epsM) ^ (n + 1) / (1 - epsM) - (1 - epsM) ^ n / (1 + epsM) := by
      intro i
      have hyi := hdy i; have hzi := hdz i; have hd3m := abs_le.mp (hd3 i)
      have hd3_pos : 0 < 1 + d_3 i := by linarith
      have h1_hi : ((1 + δ_θdiv) / (1 + δ_βadd)) * (1 + d_y i) ≤
          (1 + epsM) ^ (n + 1) / (1 - epsM) := by
        have hm := mul_le_mul hk_hi hyi.2 (le_trans (pow_nonneg h1mu.le n) hyi.1) (by positivity)
        rwa [show ((1 + epsM) / (1 - epsM)) * (1 + epsM) ^ n =
          (1 + epsM) ^ (n + 1) / (1 - epsM) by rw [pow_succ']; ring] at hm
      have h1_lo : (1 - epsM) ^ (n + 1) / (1 + epsM) ≤
          ((1 + δ_θdiv) / (1 + δ_βadd)) * (1 + d_y i) := by
        have hm := mul_le_mul hk_lo hyi.1 (pow_nonneg h1mu.le n)
          (div_nonneg (by linarith) (by linarith))
        rwa [show ((1 - epsM) / (1 + epsM)) * (1 - epsM) ^ n =
          (1 - epsM) ^ (n + 1) / (1 + epsM) by rw [pow_succ']; ring] at hm
      have h2_hi : (1 + d_z i) * (1 + d_3 i)⁻¹ ≤ (1 + epsM) ^ n / (1 - epsM) := by
        rw [← div_eq_mul_inv]; exact div_le_div₀ (pow_nonneg h1pu.le n) hzi.2 h1mu (by linarith)
      have h2_lo : (1 - epsM) ^ n / (1 + epsM) ≤ (1 + d_z i) * (1 + d_3 i)⁻¹ := by
        rw [← div_eq_mul_inv]
        exact div_le_div₀ (le_trans (pow_nonneg h1mu.le n) hzi.1) hzi.1 hd3_pos (by linarith)
      have hid1 : (1 + epsM) ^ (n + 1) / (1 - epsM) - (1 + epsM) ^ n / (1 - epsM) =
          epsM * (1 + epsM) ^ n / (1 - epsM) := by rw [pow_succ']; ring
      have hid2 : (1 - epsM) ^ n / (1 + epsM) - (1 - epsM) ^ (n + 1) / (1 + epsM) =
          epsM * (1 - epsM) ^ n / (1 + epsM) := by rw [pow_succ']; ring
      have hdiv : epsM * (1 - epsM) ^ n / (1 + epsM) ≤ epsM * (1 + epsM) ^ n / (1 - epsM) :=
        div_le_div₀ (mul_nonneg heps0 (pow_nonneg h1pu.le n))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1mu.le (by linarith) n) heps0)
          h1mu (by linarith)
      rw [abs_le]; exact ⟨by dsimp only [c]; linarith, by dsimp only [c]; linarith⟩
    have hdiag : ‖Matrix.diagonal c‖ ≤
        (1 + epsM) ^ (n + 1) / (1 - epsM) - (1 - epsM) ^ n / (1 + epsM) := by
      rw [Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg hB_nn).mpr fun i ↦ by simpa [Real.norm_eq_abs] using hc_le i
    rw [hmat]
    exact le_trans hdiag (sm_k2_theta_bound_aux n hn1 heps0 heps1 hn_eps)

private lemma quad_A_coeff_le {c_s u : ℝ} (hc_s : 0 ≤ c_s) (hu0 : 0 ≤ u) (hu2 : u ≤ 1 / 2) :
    ((2 + c_s) * u - u ^ 2) / (1 - u) ^ 2 ≤ (2 + c_s) * u + 4 * (3 + 2 * c_s) * u ^ 2 := by
  have h1u : (1 : ℝ) / 4 ≤ (1 - u) ^ 2 := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  have heq : ((2 + c_s) * u + 4 * (3 + 2 * c_s) * u ^ 2) * (1 - u) ^ 2 - ((2 + c_s) * u - u ^ 2) =
      u ^ 2 * ((3 + 2 * c_s) * (4 * (1 - u) ^ 2 - 1) + (2 + c_s) * u) := by ring
  have h4 : 0 ≤ 4 * (1 - u) ^ 2 - 1 := by linarith
  linarith [show 0 ≤ u ^ 2 * ((3 + 2 * c_s) * (4 * (1 - u) ^ 2 - 1) + (2 + c_s) * u) by
    positivity]

private lemma quad_v_coeff_le (n : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 1 / 2)
    (hnu2 : (n : ℝ) * u ≤ 1 / 2) :
    (FloatingPoint.gammaConst n u + 2 * u - u ^ 2) / (1 - u) ^ 2 ≤
      ((n : ℝ) + 2) * u + 4 * (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) * u ^ 2 := by
  have hnu1 : (n : ℝ) * u < 1 := by linarith
  have hgam_ex := FloatingPoint.gammaConst_sub_mul n hnu1.ne
  have hgam_le : FloatingPoint.gammaConst n u ≤ (n : ℝ) * u + 2 * (n : ℝ) ^ 2 * u ^ 2 := by
    have : ((n : ℝ) * u) ^ 2 / (1 - (n : ℝ) * u) ≤ 2 * (n : ℝ) ^ 2 * u ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [show 0 ≤ (n : ℝ) ^ 2 * u ^ 2 by positivity]
    linarith
  have h1u : (1 : ℝ) / 4 ≤ (1 - u) ^ 2 := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  have ha : ((n : ℝ) + 2) * u * (1 - u) ^ 2 ≥
      ((n : ℝ) + 2) * u - 2 * ((n : ℝ) + 2) * u ^ 2 := by
    nlinarith [show 0 ≤ ((n : ℝ) + 2) * u ^ 3 by positivity]
  have hb : 4 * (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) * u ^ 2 * (1 - u) ^ 2 ≥
      (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) * u ^ 2 := by
    have hnn : 0 ≤ (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) * u ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1u hnn]
  linarith

private lemma quad_F_coeff_le (n : ℕ) {c_s u : ℝ} (hc_s : 0 ≤ c_s) (hu0 : 0 ≤ u)
    (hu2 : u ≤ 1 / 2) (hnu2 : (n : ℝ) * u ≤ 1 / 2) :
    2 * c_s * u + u / (1 - u) + c_s * u ^ 2 / (1 - u) ≤
      (2 * c_s + 1) * u +
        (4 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 3 + c_s * (9 * (n : ℝ) + 5)) * u ^ 2 ∧
    (1 + c_s * u) * ((1 + u) ^ 2 * FloatingPoint.gammaConst n u + 2 * u + u ^ 2 +
        (FloatingPoint.gammaConst n u + u) / (1 - u)) ≤
      (2 * (n : ℝ) + 3) * u +
        (4 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 3 + c_s * (9 * (n : ℝ) + 5)) * u ^ 2 := by
  have hnu1 : (n : ℝ) * u < 1 := by linarith
  have hgam_ex := FloatingPoint.gammaConst_sub_mul n hnu1.ne
  have hgam_le : FloatingPoint.gammaConst n u ≤ (n : ℝ) * u + 2 * (n : ℝ) ^ 2 * u ^ 2 := by
    have : ((n : ℝ) * u) ^ 2 / (1 - (n : ℝ) * u) ≤ 2 * (n : ℝ) ^ 2 * u ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [show 0 ≤ (n : ℝ) ^ 2 * u ^ 2 by positivity]
    linarith
  have hgam_lin : FloatingPoint.gammaConst n u ≤ 2 * ((n : ℝ) * u) :=
    FloatingPoint.gammaConst_le_two_mul n hu0 hnu2
  have hgam_nn : 0 ≤ FloatingPoint.gammaConst n u :=
    FloatingPoint.gammaConst_nonneg n hu0 hnu1
  have hu_div : u / (1 - u) ≤ u + 2 * u ^ 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hcu_div : c_s * u ^ 2 / (1 - u) ≤ 2 * c_s * u ^ 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [show 0 ≤ c_s * u ^ 2 by positivity]
  have hA : 2 * c_s * u + u / (1 - u) + c_s * u ^ 2 / (1 - u) ≤ (2 * c_s + 1) * u +
      (4 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 3 + c_s * (9 * (n : ℝ) + 5)) * u ^ 2 := by
    linarith [show 0 ≤ (4 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 1 + c_s * (9 * (n : ℝ) + 3)) * u ^ 2 by
      positivity]
  have h1u_gam : (1 + u) ^ 2 * FloatingPoint.gammaConst n u ≤
      (n : ℝ) * u + (2 * (n : ℝ) ^ 2 + 5 * (n : ℝ)) * u ^ 2 := by
    have h2u : (2 * u + u ^ 2) * FloatingPoint.gammaConst n u ≤
        (2 * u + u ^ 2) * (2 * ((n : ℝ) * u)) :=
      mul_le_mul_of_nonneg_left hgam_lin (by positivity)
    have h5 : (2 * u + u ^ 2) * (2 * ((n : ℝ) * u)) ≤ 5 * (n : ℝ) * u ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) * u ^ 2 by positivity) (by linarith : 0 ≤ 1 - 2 * u)]
    have hexp : (1 + u) ^ 2 * FloatingPoint.gammaConst n u =
        FloatingPoint.gammaConst n u + (2 * u + u ^ 2) * FloatingPoint.gammaConst n u := by ring
    linarith
  have hgu_div : (FloatingPoint.gammaConst n u + u) / (1 - u) ≤
      ((n : ℝ) + 1) * u + (2 * (n : ℝ) ^ 2 + 4 * (n : ℝ) + 2) * u ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ (4 * (n : ℝ) + 2) * u ^ 2 by positivity)
      (by linarith : 0 ≤ 1 / 2 - u)]
  set S : ℝ := (1 + u) ^ 2 * FloatingPoint.gammaConst n u + 2 * u + u ^ 2 +
    (FloatingPoint.gammaConst n u + u) / (1 - u)
  have hS_quad : S ≤ (2 * (n : ℝ) + 3) * u + (4 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 3) * u ^ 2 := by
    dsimp only [S]; linarith
  have hS_lin : S ≤ (9 * (n : ℝ) + 5) * u := by
    have hS1 : (1 + u) ^ 2 * FloatingPoint.gammaConst n u ≤ 9 / 2 * ((n : ℝ) * u) := by
      have := mul_le_mul (by nlinarith : (1 + u) ^ 2 ≤ 9 / 4) hgam_lin hgam_nn (by norm_num)
      linarith
    have hS2 : (FloatingPoint.gammaConst n u + u) / (1 - u) ≤ (4 * (n : ℝ) + 2) * u := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    dsimp only [S]
    nlinarith [show 0 ≤ (n : ℝ) * u * (1 / 2) + u * (1 / 2 - u) by
      exact add_nonneg (by positivity) (mul_nonneg hu0 (by linarith))]
  have hcsS : c_s * u * S ≤ c_s * (9 * (n : ℝ) + 5) * u ^ 2 := by
    have := mul_le_mul_of_nonneg_left hS_lin (mul_nonneg hc_s hu0); linarith
  have hUV : (1 + c_s * u) * S ≤ (2 * (n : ℝ) + 3) * u +
      (4 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 3 + c_s * (9 * (n : ℝ) + 5)) * u ^ 2 := by
    have hmul : (1 + c_s * u) * S = S + c_s * u * S := by ring
    linarith
  exact ⟨hA, hUV⟩

private lemma isBigO_max_zero_sub_of_eventually (C : ℝ) (hC : 0 ≤ C) (f g : ℝ → ℝ)
    (h : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), f ε - g ε ≤ C * ε ^ 2) :
    (fun ε ↦ max 0 (f ε - g ε)) =O[𝓝[≥] (0 : ℝ)] fun ε ↦ ε ^ 2 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [h] with ε hε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _),
    abs_of_nonneg (sq_nonneg ε)]
  exact max_le (by positivity) hε

private lemma norm_div_opNorm_mul_add_le {B : Matrix (Fin n) (Fin n) ℝ} (hBpos : 0 < ‖B‖)
    (b x : EuclideanSpace ℝ (Fin n)) : ‖x‖ / (‖B‖ * ‖x‖ + ‖b‖) ≤ 1 / ‖B‖ := by
  by_cases hp : 0 < ‖B‖ * ‖x‖ + ‖b‖
  · rw [div_le_div_iff₀ hp hBpos]; nlinarith [norm_nonneg b]
  · have h0 : ‖B‖ * ‖x‖ + ‖b‖ = 0 := le_antisymm (not_lt.mp hp) (by positivity)
    rw [h0, div_zero]; positivity

private lemma div_opNorm_mul_add_le_const (B : Matrix (Fin n) (Fin n) ℝ)
    {b x : EuclideanSpace ℝ (Fin n)} {y C : ℝ} (hC : 0 ≤ C) (hy : y ≤ C * ‖b‖) :
    y / (‖B‖ * ‖x‖ + ‖b‖) ≤ C := by
  by_cases hp : 0 < ‖B‖ * ‖x‖ + ‖b‖
  · rw [div_le_iff₀ hp]; nlinarith [show 0 ≤ ‖B‖ * ‖x‖ by positivity]
  · have h0 : ‖B‖ * ‖x‖ + ‖b‖ = 0 := le_antisymm (not_lt.mp hp) (by positivity)
    rw [h0, div_zero]; exact hC

private lemma pert_norm_xy_div_le {B : Matrix (Fin n) (Fin n) ℝ} (hBpos : 0 < ‖B‖)
    {b x : EuclideanSpace ℝ (Fin n)} {y C α : ℝ} (hC : 0 ≤ C) (hy : y ≤ C * ‖b‖) (hα : 0 ≤ α) :
    α * (‖x‖ + y) / (‖B‖ * ‖x‖ + ‖b‖) ≤ α * (1 / ‖B‖ + C) := by
  have h : α * (‖x‖ + y) / (‖B‖ * ‖x‖ + ‖b‖) =
      α * (‖x‖ / (‖B‖ * ‖x‖ + ‖b‖) + y / (‖B‖ * ‖x‖ + ‖b‖)) := by
    simp only [div_eq_mul_inv]; ring
  rw [h]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (norm_div_opNorm_mul_add_le hBpos b x) (div_opNorm_mul_add_le_const B hC hy)) hα

private lemma div_one_sub_le_two_mul {a t : ℝ} (ha : 0 ≤ a) (ht : t ≤ 1 / 2) :
    a / (1 - t) ≤ 2 * a := by
  rw [div_le_iff₀ (by linarith)]; nlinarith

private lemma mem_nhdsWithin_Ico_zero {δ : ℝ} (hδ : 0 < δ) :
    Set.Ico (0 : ℝ) δ ∈ 𝓝[≥] (0 : ℝ) := by
  rw [mem_nhdsWithin]
  exact ⟨Set.Iio δ, isOpen_Iio, Set.mem_Iio.mpr hδ, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩

end Helpers

/-! ### Theorem 2.1: Backward error representation for SM -/

section Theorem21
variable {n : ℕ}

/-- **Theorem 2.1 (exact non-asymptotic form, `thm:SM-back-bnd`, `MSM.tex` L110–591)**:
under normwise backward-stable solves for $A y = b$ and $A z = u$ with stability constant
$c_s \ge 0$, unit roundoff $0 \le \varepsilon_M < 1$ with $n \varepsilon_M < 1$, and nonzero
computed capacitance $\widehat{\beta} \ne 0$, the computed SM solution $\widehat{x}$ satisfies
$((A + \Delta A) + (u + \Delta u)(v + \Delta v)^T)\widehat{x} = b + \Delta b +
\Delta F\,\widehat{y}$ with exact non-asymptotic bounds on
$\|\Delta A\|, \|\Delta u\|, \|\Delta v\|, \|\Delta b\|, \|\Delta F\|$. -/
theorem sm_backward_error_exact {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat x_hat : EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat c_s epsM : ℝ}
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps1 : epsM < 1) (hn_eps : (n : ℝ) * epsM < 1)
    (hβ : β_hat ≠ 0)
    (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM) :
    ∃ (ΔA ΔF : Matrix (Fin n) (Fin n) ℝ) (Δu Δv Δb : EuclideanSpace ℝ (Fin n)),
      ((A + ΔA) + Matrix.vecMulVec (u + Δu).ofLp (v + Δv).ofLp).toEuclideanLin x_hat =
        b + Δb + ΔF.toEuclideanLin y_hat ∧
      ‖ΔA‖ ≤ (((2 + c_s) * epsM - epsM ^ 2) / (1 - epsM) ^ 2) * ‖A‖ ∧
      ‖Δu‖ ≤ c_s * epsM * ‖u‖ ∧
      ‖Δv‖ ≤ ((FloatingPoint.gammaConst n epsM + 2 * epsM - epsM ^ 2) /
        (1 - epsM) ^ 2) * ‖v‖ ∧
      ‖Δb‖ ≤ c_s * epsM * ‖b‖ ∧
      ‖ΔF‖ ≤ (2 * c_s * epsM + epsM / (1 - epsM) + c_s * epsM ^ 2 / (1 - epsM)) * ‖A‖ +
        (1 + c_s * epsM) * ((1 + epsM) ^ 2 * FloatingPoint.gammaConst n epsM +
          2 * epsM + epsM ^ 2 + (FloatingPoint.gammaConst n epsM + epsM) / (1 - epsM)) *
          (‖u‖ * ‖v‖) := by
  simp only [isSMFloatOutput_iff, isNormwiseBackwardStableSolve_iff] at hsm
  rcases hsm with ⟨⟨Δ₁A, Δ₁b, hy_eq, hΔ₁A, hΔ₁b⟩, ⟨Δ₂A, Δ₁u, hz_eq, hΔ₂A, hΔ₁u⟩,
    δ_α, η_α, δ_β, η_β, δ_βadd, δ_θdiv, d_3, d_4,
    hδα, hηα, hδβ, hηβ, hδβadd, hδθdiv, hd3, hd4, hα, hβ_eq, hθ, hx⟩
  obtain ⟨d_y, _, hdy_pow, hα_dot⟩ :=
    flDot_eq_dotProduct_diagPertMatrix_prod v.ofLp y_hat.ofLp δ_α η_α heps0 heps1.le hδα hηα
  obtain ⟨d_z, hdz, hdz_pow, hβ_dot⟩ :=
    flDot_eq_dotProduct_diagPertMatrix_prod v.ofLp z_hat.ofLp δ_β η_β heps0 heps1.le hδβ hηβ
  have hβ_prod : β_hat =
      (1 + dotProduct v.ofLp (Matrix.mulVec (diagPertMatrix d_z) z_hat.ofLp)) *
        (1 + δ_βadd) := by
    rw [hβ_eq, FloatingPoint.flAdd_def, hβ_dot]
  have hden_ne : 1 + dotProduct v.ofLp (Matrix.mulVec (diagPertMatrix d_z) z_hat.ofLp) ≠ 0 :=
    fun h0 ↦ hβ (by rw [hβ_prod, h0, zero_mul])
  have h1_add_ne : 1 + δ_βadd ≠ 0 := fun h0 ↦ hβ (by rw [hβ_prod, h0, mul_zero])
  let k_div : ℝ := (1 + δ_θdiv) / (1 + δ_βadd)
  have hθ_eq : θ_hat = (dotProduct v.ofLp (Matrix.mulVec (diagPertMatrix d_y) y_hat.ofLp) /
      (1 + dotProduct v.ofLp (Matrix.mulVec (diagPertMatrix d_z) z_hat.ofLp))) * k_div := by
    rw [hθ, hα, hα_dot, hβ_prod]; dsimp only [k_div]; field_simp [hden_ne, h1_add_ne]
  have hx_vec : x_hat.ofLp = Matrix.mulVec (diagPertMatrix d_4)
      (y_hat.ofLp - Matrix.mulVec (diagPertMatrix d_3) (θ_hat • z_hat.ofLp)) := by
    ext i; rw [hx i]
    simp only [FloatingPoint.flSub_def, FloatingPoint.flMul_def, diagPertMatrix_def,
      Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]; ring
  let Θ₁ : Matrix (Fin n) (Fin n) ℝ := diagPertMatrix d_y
  let Θ₂ : Matrix (Fin n) (Fin n) ℝ := diagPertMatrix d_z
  let Θ₃ : Matrix (Fin n) (Fin n) ℝ := diagPertMatrix d_3
  let Θ₄ : Matrix (Fin n) (Fin n) ℝ := diagPertMatrix d_4
  obtain ⟨_, h3_inv⟩ := mul_diagPertMatrix_inv_eq heps1 hd3
  obtain ⟨_, h4_inv⟩ := mul_diagPertMatrix_inv_eq heps1 hd4
  have hz_theta_vec : θ_hat • z_hat.ofLp =
      Matrix.mulVec Θ₃⁻¹ y_hat.ofLp - Matrix.mulVec (Θ₃⁻¹ * Θ₄⁻¹) x_hat.ofLp := by
    have h4x : Matrix.mulVec Θ₄⁻¹ x_hat.ofLp =
        y_hat.ofLp - Matrix.mulVec Θ₃ (θ_hat • z_hat.ofLp) := by
      rw [hx_vec, Matrix.mulVec_mulVec, h4_inv, Matrix.one_mulVec]
    have h34x : Matrix.mulVec (Θ₃⁻¹ * Θ₄⁻¹) x_hat.ofLp =
        Matrix.mulVec Θ₃⁻¹ y_hat.ofLp - θ_hat • z_hat.ofLp := by
      rw [← Matrix.mulVec_mulVec, h4x, Matrix.mulVec_sub, Matrix.mulVec_mulVec, h3_inv,
        Matrix.one_mulVec]
    rw [eq_sub_iff_add_eq, h34x]; abel
  have hz_theta : θ_hat • z_hat =
      Θ₃⁻¹.toEuclideanLin y_hat - (Θ₃⁻¹ * Θ₄⁻¹).toEuclideanLin x_hat :=
    WithLp.ofLp_injective 2 hz_theta_vec
  let ΔA : Matrix (Fin n) (Fin n) ℝ := (A + Δ₂A) * Θ₃⁻¹ * Θ₄⁻¹ - A
  let Δu : EuclideanSpace ℝ (Fin n) := Δ₁u
  let Δv : EuclideanSpace ℝ (Fin n) :=
    (Matrix.transpose (Θ₂ * Θ₃⁻¹ * Θ₄⁻¹ - 1)).toEuclideanLin v
  let Δb : EuclideanSpace ℝ (Fin n) := Δ₁b
  let s_tilde : EuclideanSpace ℝ (Fin n) :=
    (Matrix.transpose (k_div • Θ₁ - Θ₂ * Θ₃⁻¹)).toEuclideanLin v
  let ΔF : Matrix (Fin n) (Fin n) ℝ :=
    (Δ₂A - Δ₁A) + (A + Δ₂A) * (Θ₃⁻¹ - 1) - Matrix.vecMulVec (u + Δu).ofLp s_tilde.ofLp
  have h1e : 0 < 1 - epsM := sub_pos.mpr heps1
  refine ⟨ΔA, ΔF, Δu, Δv, Δb, ?_, ?_, hΔ₁u, ?_, hΔ₁b, ?_⟩
  · have htempor1 : (A + ΔA).toEuclideanLin x_hat + θ_hat • (u + Δu) =
        ((A + Δ₂A) * Θ₃⁻¹).toEuclideanLin y_hat := by
      have hA_eq : A + ΔA = (A + Δ₂A) * Θ₃⁻¹ * Θ₄⁻¹ := by dsimp only [ΔA]; abel
      have hA2z : (A + Δ₂A).toEuclideanLin (θ_hat • z_hat) = θ_hat • (u + Δu) := by
        rw [map_smul, hz_eq]
      rw [hz_theta, map_sub, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
        ← Matrix.mul_assoc, ← hA_eq] at hA2z
      linear_combination (norm := abel) -hA2z
    have htempor2 : ((A + Δ₂A) * Θ₃⁻¹).toEuclideanLin y_hat =
        b + Δb + ((Δ₂A - Δ₁A) + (A + Δ₂A) * (Θ₃⁻¹ - 1)).toEuclideanLin y_hat := by
      have hmat : (A + Δ₂A) * Θ₃⁻¹ = (A + Δ₁A) + ((Δ₂A - Δ₁A) + (A + Δ₂A) * (Θ₃⁻¹ - 1)) := by
        rw [Matrix.mul_sub, Matrix.mul_one]; abel
      rw [hmat, map_add, LinearMap.add_apply, hy_eq]
    have hv_pert : (v + Δv).ofLp = Matrix.mulVec (Matrix.transpose (Θ₂ * Θ₃⁻¹ * Θ₄⁻¹)) v.ofLp := by
      change v.ofLp + Matrix.mulVec (Matrix.transpose (Θ₂ * Θ₃⁻¹ * Θ₄⁻¹ - 1)) v.ofLp = _
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec, Matrix.one_mulVec]; abel
    have hθ_mul : θ_hat + dotProduct v.ofLp (Matrix.mulVec Θ₂ (θ_hat • z_hat.ofLp)) =
        dotProduct v.ofLp (Matrix.mulVec (k_div • Θ₁) y_hat.ofLp) := by
      have hθd : θ_hat * (1 + dotProduct v.ofLp (Matrix.mulVec Θ₂ z_hat.ofLp)) =
          k_div * dotProduct v.ofLp (Matrix.mulVec Θ₁ y_hat.ofLp) := by
        rw [hθ_eq]; dsimp only [Θ₁, Θ₂]; field_simp [hden_ne]
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]
      linear_combination hθd
    have hθ_split : θ_hat = dotProduct (v + Δv).ofLp x_hat.ofLp +
        dotProduct s_tilde.ofLp y_hat.ofLp := by
      have h1 : dotProduct (v + Δv).ofLp x_hat.ofLp =
          dotProduct v.ofLp (Matrix.mulVec (Θ₂ * Θ₃⁻¹ * Θ₄⁻¹) x_hat.ofLp) := by
        rw [hv_pert, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
      have h2 : dotProduct s_tilde.ofLp y_hat.ofLp =
          dotProduct v.ofLp (Matrix.mulVec (k_div • Θ₁ - Θ₂ * Θ₃⁻¹) y_hat.ofLp) := by
        change dotProduct (Matrix.mulVec (Matrix.transpose (k_div • Θ₁ - Θ₂ * Θ₃⁻¹)) v.ofLp)
          y_hat.ofLp = _
        rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
      rw [hz_theta_vec, Matrix.mulVec_sub, dotProduct_sub, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, ← Matrix.mul_assoc] at hθ_mul
      rw [h1, h2, Matrix.sub_mulVec, dotProduct_sub]; linear_combination hθ_mul
    have hrank1 : (Matrix.vecMulVec (u + Δu).ofLp (v + Δv).ofLp).toEuclideanLin x_hat =
        θ_hat • (u + Δu) - (Matrix.vecMulVec (u + Δu).ofLp s_tilde.ofLp).toEuclideanLin y_hat := by
      rw [toEuclideanLin_vecMulVec, toEuclideanLin_vecMulVec, hθ_split, add_smul]; abel
    have hΔF_lin : ΔF.toEuclideanLin y_hat =
        ((Δ₂A - Δ₁A) + (A + Δ₂A) * (Θ₃⁻¹ - 1)).toEuclideanLin y_hat -
          (Matrix.vecMulVec (u + Δu).ofLp s_tilde.ofLp).toEuclideanLin y_hat := by
      dsimp only [ΔF]; simp [map_sub]
    rw [map_add, LinearMap.add_apply, hrank1, hΔF_lin]
    linear_combination (norm := abel) htempor1 + htempor2
  · have hid : ΔA = A * (Θ₃⁻¹ * Θ₄⁻¹ - 1) + Δ₂A * (Θ₃⁻¹ * Θ₄⁻¹) := by
      dsimp only [ΔA]; rw [Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_one]; abel
    have hinv34 : ‖Θ₃⁻¹ * Θ₄⁻¹‖ ≤ 1 / (1 - epsM) ^ 2 := by
      calc ‖Θ₃⁻¹ * Θ₄⁻¹‖ ≤ ‖Θ₃⁻¹‖ * ‖Θ₄⁻¹‖ := norm_mul_le _ _
        _ ≤ (1 / (1 - epsM)) * (1 / (1 - epsM)) := mul_le_mul
            (l2_opNorm_diagPertMatrix_inv_le heps0 heps1 hd3)
            (l2_opNorm_diagPertMatrix_inv_le heps0 heps1 hd4) (norm_nonneg _) (by positivity)
        _ = 1 / (1 - epsM) ^ 2 := by rw [one_div_mul_one_div, sq]
    calc ‖ΔA‖ ≤ ‖A‖ * ‖Θ₃⁻¹ * Θ₄⁻¹ - 1‖ + ‖Δ₂A‖ * ‖Θ₃⁻¹ * Θ₄⁻¹‖ := by
          rw [hid]
          exact le_trans (norm_add_le _ _) (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ‖A‖ * ((2 * epsM - epsM ^ 2) / (1 - epsM) ^ 2) +
            (c_s * epsM * ‖A‖) * (1 / (1 - epsM) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (norm_theta34_inv_sub_one_le heps0 heps1 hd3 hd4)
            (norm_nonneg A)) (mul_le_mul hΔ₂A hinv34 (norm_nonneg _) (by positivity))
      _ = (((2 + c_s) * epsM - epsM ^ 2) / (1 - epsM) ^ 2) * ‖A‖ := by
          field_simp [h1e.ne']; ring
  · calc ‖Δv‖ ≤ ‖Matrix.transpose (Θ₂ * Θ₃⁻¹ * Θ₄⁻¹ - 1)‖ * ‖v‖ :=
          l2_opNorm_toEuclideanLin_le _ _
      _ = ‖Θ₂ * Θ₃⁻¹ * Θ₄⁻¹ - 1‖ * ‖v‖ := by rw [l2_opNorm_transpose]
      _ ≤ ((FloatingPoint.gammaConst n epsM + 2 * epsM - epsM ^ 2) / (1 - epsM) ^ 2) * ‖v‖ :=
          mul_le_mul_of_nonneg_right
            (norm_theta2_theta34_inv_sub_one_le heps0 heps1 hn_eps hdz hd3 hd4) (norm_nonneg v)
  · have h_st : ‖s_tilde‖ ≤ ((1 + epsM) ^ 2 * FloatingPoint.gammaConst n epsM +
          2 * epsM + epsM ^ 2 + (FloatingPoint.gammaConst n epsM + epsM) / (1 - epsM)) * ‖v‖ := by
      have hk := norm_sm_k2_theta1_sub_theta2_theta3_inv_le heps0 heps1 hn_eps
        hdy_pow hdz_pow hd3 hδθdiv hδβadd
      calc ‖s_tilde‖ ≤ ‖Matrix.transpose (k_div • Θ₁ - Θ₂ * Θ₃⁻¹)‖ * ‖v‖ :=
            l2_opNorm_toEuclideanLin_le _ _
        _ = ‖k_div • Θ₁ - Θ₂ * Θ₃⁻¹‖ * ‖v‖ := by rw [l2_opNorm_transpose]
        _ ≤ _ := mul_le_mul_of_nonneg_right hk (norm_nonneg v)
    have hu_pert : ‖u + Δu‖ ≤ (1 + c_s * epsM) * ‖u‖ := by
      linarith [norm_add_le u Δu]
    have hA_part : ‖(Δ₂A - Δ₁A) + (A + Δ₂A) * (Θ₃⁻¹ - 1)‖ ≤
        (2 * c_s * epsM + epsM / (1 - epsM) + c_s * epsM ^ 2 / (1 - epsM)) * ‖A‖ := by
      calc ‖(Δ₂A - Δ₁A) + (A + Δ₂A) * (Θ₃⁻¹ - 1)‖
          ≤ (‖Δ₂A‖ + ‖Δ₁A‖) + (‖A‖ + ‖Δ₂A‖) * ‖Θ₃⁻¹ - 1‖ :=
            le_trans (norm_add_le _ _) (add_le_add (norm_sub_le _ _)
              (le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right (norm_add_le _ _)
                (norm_nonneg _))))
        _ ≤ (c_s * epsM * ‖A‖ + c_s * epsM * ‖A‖) +
              (‖A‖ + c_s * epsM * ‖A‖) * (epsM / (1 - epsM)) :=
            add_le_add (add_le_add hΔ₂A hΔ₁A) (mul_le_mul (add_le_add le_rfl hΔ₂A)
              (l2_opNorm_diagPertMatrix_inv_sub_one_le heps0 heps1 hd3) (norm_nonneg _)
              (by positivity))
        _ = (2 * c_s * epsM + epsM / (1 - epsM) + c_s * epsM ^ 2 / (1 - epsM)) * ‖A‖ := by
            field_simp [h1e.ne']; ring
    have huv_part : ‖Matrix.vecMulVec (u + Δu).ofLp s_tilde.ofLp‖ ≤
        (1 + c_s * epsM) * ((1 + epsM) ^ 2 * FloatingPoint.gammaConst n epsM +
          2 * epsM + epsM ^ 2 + (FloatingPoint.gammaConst n epsM + epsM) / (1 - epsM)) *
          (‖u‖ * ‖v‖) := by
      calc ‖Matrix.vecMulVec (u + Δu).ofLp s_tilde.ofLp‖
          ≤ ‖u + Δu‖ * ‖s_tilde‖ := l2_opNorm_vecMulVec_le _ _
        _ ≤ ((1 + c_s * epsM) * ‖u‖) *
              (((1 + epsM) ^ 2 * FloatingPoint.gammaConst n epsM + 2 * epsM + epsM ^ 2 +
                (FloatingPoint.gammaConst n epsM + epsM) / (1 - epsM)) * ‖v‖) :=
            mul_le_mul hu_pert h_st (norm_nonneg _) (by positivity)
        _ = _ := by ring
    exact le_trans (by dsimp only [ΔF]; exact norm_sub_le _ _) (add_le_add hA_part huv_part)

/-- **Theorem 2.1 (first-order with explicit quadratic remainder, `eq:DeltABnd`, `eq:DeltvBnd`,
`eq:T_Bnd`)**: when `epsM ≤ 1 / 2` and `(n : ℝ) * epsM ≤ 1 / 2`, the backward perturbations in
`sm_backward_error_exact` satisfy explicit linear-plus-quadratic bounds. -/
theorem sm_backward_error_quad {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat x_hat : EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat c_s epsM : ℝ}
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps2 : epsM ≤ 1 / 2)
    (hn_eps2 : (n : ℝ) * epsM ≤ 1 / 2) (hβ : β_hat ≠ 0)
    (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM) :
    ∃ (ΔA ΔF : Matrix (Fin n) (Fin n) ℝ) (Δu Δv Δb : EuclideanSpace ℝ (Fin n)),
      ((A + ΔA) + Matrix.vecMulVec (u + Δu).ofLp (v + Δv).ofLp).toEuclideanLin x_hat =
        b + Δb + ΔF.toEuclideanLin y_hat ∧
      ‖ΔA‖ ≤ ((2 + c_s) * epsM + 4 * (3 + 2 * c_s) * epsM ^ 2) * ‖A‖ ∧
      ‖Δu‖ ≤ c_s * epsM * ‖u‖ ∧
      ‖Δv‖ ≤ (((n : ℝ) + 2) * epsM +
        4 * (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) * epsM ^ 2) * ‖v‖ ∧
      ‖Δb‖ ≤ c_s * epsM * ‖b‖ ∧
      ‖ΔF‖ ≤ ((2 * c_s + 1) * ‖A‖ + (2 * (n : ℝ) + 3) * (‖u‖ * ‖v‖)) * epsM +
        (4 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 3 + c_s * (9 * (n : ℝ) + 5)) *
          (‖A‖ + ‖u‖ * ‖v‖) * epsM ^ 2 := by
  obtain ⟨ΔA, ΔF, Δu, Δv, Δb, heq, hΔA, hΔu, hΔv, hΔb, hΔF⟩ :=
    sm_backward_error_exact hc_s heps0 (by linarith) (by linarith) hβ hsm
  obtain ⟨hqF1, hqF2⟩ := quad_F_coeff_le n hc_s heps0 heps2 hn_eps2
  refine ⟨ΔA, ΔF, Δu, Δv, Δb, heq,
    le_trans hΔA (mul_le_mul_of_nonneg_right (quad_A_coeff_le hc_s heps0 heps2) (norm_nonneg A)),
    hΔu,
    le_trans hΔv (mul_le_mul_of_nonneg_right (quad_v_coeff_le n heps0 heps2 hn_eps2)
      (norm_nonneg v)),
    hΔb, ?_⟩
  linarith [le_trans hΔF (add_le_add (mul_le_mul_of_nonneg_right hqF1 (norm_nonneg A))
    (mul_le_mul_of_nonneg_right hqF2 (mul_nonneg (norm_nonneg u) (norm_nonneg v))))]

/-- **Theorem 2.1 (asymptotic $O(\varepsilon_M^2)$ form, `thm:SM-back-bnd`)**: for any
$\varepsilon$-parameterized family of floating-point SM executions with
$\widehat{\beta}(\varepsilon) \ne 0$ near $\varepsilon = 0^+$, there exist perturbations
$(\Delta A, \Delta F, \Delta u, \Delta v, \Delta b)$ satisfying `(eq:SM-back-bnd)` near $0^+$ whose
excesses above the linear bounds of `eq:DeltABnd`, `eq:DeltvBnd`, and `eq:T_Bnd` are
$O(\varepsilon^2)$ as $\varepsilon \to 0^+$. -/
theorem sm_backward_error_isBigO {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b : EuclideanSpace ℝ (Fin n)}
    {y_hat z_hat x_hat : ℝ → EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat : ℝ → ℝ}
    {c_s : ℝ} (hc_s : 0 ≤ c_s)
    (hsm : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), β_hat ε ≠ 0 ∧
      IsSMFloatOutput A u v b (y_hat ε) (z_hat ε) (x_hat ε)
        (α_hat ε) (β_hat ε) (θ_hat ε) c_s ε) :
    ∃ (ΔA ΔF : ℝ → Matrix (Fin n) (Fin n) ℝ)
      (Δu Δv Δb : ℝ → EuclideanSpace ℝ (Fin n)),
      (∀ᶠ ε in 𝓝[≥] (0 : ℝ),
        ((A + ΔA ε) + Matrix.vecMulVec (u + Δu ε).ofLp (v + Δv ε).ofLp).toEuclideanLin
            (x_hat ε) = b + Δb ε + (ΔF ε).toEuclideanLin (y_hat ε) ∧
          ‖Δu ε‖ ≤ c_s * ε * ‖u‖ ∧ ‖Δb ε‖ ≤ c_s * ε * ‖b‖) ∧
      ((fun ε ↦ max 0 (‖ΔA ε‖ - (2 + c_s) * ε * ‖A‖)) =O[𝓝[≥] (0 : ℝ)] fun ε ↦ ε ^ 2) ∧
      ((fun ε ↦ max 0 (‖Δv ε‖ - ((n : ℝ) + 2) * ε * ‖v‖)) =O[𝓝[≥] (0 : ℝ)] fun ε ↦ ε ^ 2) ∧
      ((fun ε ↦ max 0 (‖ΔF ε‖ - ((2 * c_s + 1) * ‖A‖ + (2 * (n : ℝ) + 3) * (‖u‖ * ‖v‖)) * ε))
        =O[𝓝[≥] (0 : ℝ)] fun ε ↦ ε ^ 2) := by
  classical
  let P : ℝ → Prop := fun ε ↦
    0 ≤ ε ∧ ε ≤ 1 / 2 ∧ (n : ℝ) * ε ≤ 1 / 2 ∧ β_hat ε ≠ 0 ∧
      IsSMFloatOutput A u v b (y_hat ε) (z_hat ε) (x_hat ε) (α_hat ε) (β_hat ε) (θ_hat ε) c_s ε
  have hex : ∀ ε, P ε → ∃ w : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ((A + w.1) + Matrix.vecMulVec (u + w.2.2.1).ofLp (v + w.2.2.2.1).ofLp).toEuclideanLin
          (x_hat ε) = b + w.2.2.2.2 + w.2.1.toEuclideanLin (y_hat ε) ∧
        ‖w.1‖ ≤ ((2 + c_s) * ε + 4 * (3 + 2 * c_s) * ε ^ 2) * ‖A‖ ∧
        ‖w.2.2.1‖ ≤ c_s * ε * ‖u‖ ∧
        ‖w.2.2.2.1‖ ≤ (((n : ℝ) + 2) * ε +
          4 * (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) * ε ^ 2) * ‖v‖ ∧
        ‖w.2.2.2.2‖ ≤ c_s * ε * ‖b‖ ∧
        ‖w.2.1‖ ≤ ((2 * c_s + 1) * ‖A‖ + (2 * (n : ℝ) + 3) * (‖u‖ * ‖v‖)) * ε +
          (4 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 3 + c_s * (9 * (n : ℝ) + 5)) *
            (‖A‖ + ‖u‖ * ‖v‖) * ε ^ 2 := by
    rintro ε ⟨h0, h2, hn2, hβ, hs⟩
    obtain ⟨ΔA, ΔF, Δu, Δv, Δb, h1, h2', h3, h4, h5, h6⟩ :=
      sm_backward_error_quad hc_s h0 h2 hn2 hβ hs
    exact ⟨⟨ΔA, ΔF, Δu, Δv, Δb⟩, h1, h2', h3, h4, h5, h6⟩
  let w : ℝ → _ := fun ε ↦ if hP : P ε then Classical.choose (hex ε hP) else (0, 0, 0, 0, 0)
  let ΔA := fun ε ↦ (w ε).1; let ΔF := fun ε ↦ (w ε).2.1
  let Δu := fun ε ↦ (w ε).2.2.1; let Δv := fun ε ↦ (w ε).2.2.2.1; let Δb := fun ε ↦ (w ε).2.2.2.2
  have hP_ev : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), P ε := by
    let δ : ℝ := 1 / (2 * ((n : ℝ) + 1))
    filter_upwards [hsm, mem_nhdsWithin_Ico_zero (by positivity : 0 < δ)] with
      ε ⟨hβ, hs⟩ ⟨h0, hδ⟩
    have hδ2 : δ ≤ 1 / 2 := by
      dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hnδ : (n : ℝ) * δ ≤ 1 / 2 := by
      dsimp only [δ]; rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact ⟨h0, le_trans hδ.le hδ2,
      le_trans (mul_le_mul_of_nonneg_left hδ.le (Nat.cast_nonneg n)) hnδ, hβ, hs⟩
  refine ⟨ΔA, ΔF, Δu, Δv, Δb, ?_,
    isBigO_max_zero_sub_of_eventually (4 * (3 + 2 * c_s) * ‖A‖) (by positivity) _ _ ?_,
    isBigO_max_zero_sub_of_eventually (4 * (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) * ‖v‖)
      (by positivity) _ _ ?_,
    isBigO_max_zero_sub_of_eventually
      ((4 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 3 + c_s * (9 * (n : ℝ) + 5)) *
        (‖A‖ + ‖u‖ * ‖v‖)) (by positivity) _ _ ?_⟩
  · filter_upwards [hP_ev] with ε hP
    have hspec := Classical.choose_spec (hex ε hP)
    simp only [ΔA, ΔF, Δu, Δv, Δb, w, hP, ↓reduceDIte]
    exact ⟨hspec.1, hspec.2.2.1, hspec.2.2.2.2.1⟩
  · filter_upwards [hP_ev] with ε hP
    simp only [ΔA, w, hP, ↓reduceDIte]; linarith [(Classical.choose_spec (hex ε hP)).2.1]
  · filter_upwards [hP_ev] with ε hP
    simp only [Δv, w, hP, ↓reduceDIte]; linarith [(Classical.choose_spec (hex ε hP)).2.2.2.1]
  · filter_upwards [hP_ev] with ε hP
    simp only [ΔF, w, hP, ↓reduceDIte]; linarith [(Classical.choose_spec (hex ε hP)).2.2.2.2.2]

end Theorem21

/-! ### Appendix Lemma A.1: Bound on the combined perturbation $\Delta B$ -/

section AppendixLemmaA1
variable {n : ℕ}

/-- Amplification constant $\widetilde{c}_1 = (n + c_s + 2)(\|A\| + \|u\|\|v\|) / \|A + u v^T\|$
from Appendix Lemma A.1 (`lem:C_B_prime`, `MSM.tex` L2462). -/
noncomputable def smTildeC1 (n : ℕ) (c_s : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((n : ℝ) + c_s + 2) * ((‖A‖ + ‖u‖ * ‖v‖) / ‖rankOnePerturbed A u v‖)

/-- Definitional expansion of `smTildeC1`. -/
theorem smTildeC1_def (n : ℕ) (c_s : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    smTildeC1 n c_s A u v =
      ((n : ℝ) + c_s + 2) * ((‖A‖ + ‖u‖ * ‖v‖) / ‖rankOnePerturbed A u v‖) := by rfl

private lemma norm_sm_pertMatrix_le (ΔA : Matrix (Fin n) (Fin n) ℝ)
    (u v Δu Δv : EuclideanSpace ℝ (Fin n)) :
    ‖ΔA + Matrix.vecMulVec u.ofLp Δv.ofLp + Matrix.vecMulVec Δu.ofLp v.ofLp +
        Matrix.vecMulVec Δu.ofLp Δv.ofLp‖ ≤
      ‖ΔA‖ + ‖u‖ * ‖Δv‖ + ‖Δu‖ * ‖v‖ + ‖Δu‖ * ‖Δv‖ := by
  have h1 : ‖ΔA + Matrix.vecMulVec u.ofLp Δv.ofLp + Matrix.vecMulVec Δu.ofLp v.ofLp‖ ≤
      ‖ΔA‖ + ‖u‖ * ‖Δv‖ + ‖Δu‖ * ‖v‖ :=
    le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _)
      (add_le_add le_rfl (l2_opNorm_vecMulVec_le u Δv))) (l2_opNorm_vecMulVec_le Δu v))
  exact le_trans (norm_add_le _ _) (add_le_add h1 (l2_opNorm_vecMulVec_le Δu Δv))

private lemma norm_sm_pertMatrix_quad_unscaled {A : Matrix (Fin n) (Fin n) ℝ}
    {u v Δu Δv : EuclideanSpace ℝ (Fin n)} {ΔA : Matrix (Fin n) (Fin n) ℝ} {c_s epsM : ℝ}
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps2 : epsM ≤ 1 / 2)
    (hn_eps2 : (n : ℝ) * epsM ≤ 1 / 2)
    (hΔA : ‖ΔA‖ ≤ ((2 + c_s) * epsM + 4 * (3 + 2 * c_s) * epsM ^ 2) * ‖A‖)
    (hΔu : ‖Δu‖ ≤ c_s * epsM * ‖u‖)
    (hΔv : ‖Δv‖ ≤ (((n : ℝ) + 2) * epsM +
      4 * (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) * epsM ^ 2) * ‖v‖) :
    ‖ΔA + Matrix.vecMulVec u.ofLp Δv.ofLp + Matrix.vecMulVec Δu.ofLp v.ofLp +
        Matrix.vecMulVec Δu.ofLp Δv.ofLp‖ ≤
      ((n : ℝ) + c_s + 2) * (‖A‖ + ‖u‖ * ‖v‖) * epsM +
        (8 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 12 + c_s * (5 * (n : ℝ) + 12)) *
          (‖A‖ + ‖u‖ * ‖v‖) * epsM ^ 2 := by
  have hduv2 : ‖Δu‖ * ‖Δv‖ ≤ (c_s * (5 * (n : ℝ) + 12) * (‖u‖ * ‖v‖)) * epsM ^ 2 := by
    have h1 : ‖Δv‖ ≤ (5 * (n : ℝ) + 12) * epsM * ‖v‖ := by
      have hnsq : 8 * (n : ℝ) ^ 2 * epsM ≤ 4 * (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hn_eps2 (by positivity : 0 ≤ 8 * (n : ℝ)); linarith
      have hsq1 : (8 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 12) * epsM ^ 2 ≤ (4 * (n : ℝ) + 10) * epsM := by
        have hle : (8 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 12) * epsM ≤ 4 * (n : ℝ) + 10 := by linarith
        calc (8 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 12) * epsM ^ 2
            = ((8 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 12) * epsM) * epsM := by ring
          _ ≤ (4 * (n : ℝ) + 10) * epsM := mul_le_mul_of_nonneg_right hle heps0
      exact le_trans hΔv (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))
    calc ‖Δu‖ * ‖Δv‖ ≤ (c_s * epsM * ‖u‖) * ((5 * (n : ℝ) + 12) * epsM * ‖v‖) :=
          mul_le_mul hΔu h1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have htri := norm_sm_pertMatrix_le ΔA u v Δu Δv
  have hu_dv : ‖u‖ * ‖Δv‖ ≤ (((n : ℝ) + 2) * epsM +
      4 * (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) * epsM ^ 2) * (‖u‖ * ‖v‖) := by
    have := mul_le_mul_of_nonneg_left hΔv (norm_nonneg u); linarith
  have hdu_v : ‖Δu‖ * ‖v‖ ≤ c_s * epsM * (‖u‖ * ‖v‖) := by
    have := mul_le_mul_of_nonneg_right hΔu (norm_nonneg v); linarith
  linarith [show 0 ≤ (n : ℝ) * ‖A‖ * epsM by positivity,
    show 0 ≤ (8 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + c_s * (5 * (n : ℝ) + 4)) * ‖A‖ * epsM ^ 2 by
      positivity]

/-- **Appendix Lemma A.1 (exact non-asymptotic form, `lem:C_B_prime`)**: exact bound on
$\|\Delta B\| = \|\Delta A + u \Delta v^T + \Delta u v^T + \Delta u \Delta v^T\|$ without
dropping second-order terms. -/
theorem sm_pertMatrix_norm_exact {A ΔA : Matrix (Fin n) (Fin n) ℝ}
    {u v Δu Δv : EuclideanSpace ℝ (Fin n)} {c_s epsM : ℝ} (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM)
    (hΔA : ‖ΔA‖ ≤ (((2 + c_s) * epsM - epsM ^ 2) / (1 - epsM) ^ 2) * ‖A‖)
    (hΔu : ‖Δu‖ ≤ c_s * epsM * ‖u‖)
    (hΔv : ‖Δv‖ ≤ ((FloatingPoint.gammaConst n epsM + 2 * epsM - epsM ^ 2) /
      (1 - epsM) ^ 2) * ‖v‖) :
    ‖ΔA + Matrix.vecMulVec u.ofLp Δv.ofLp + Matrix.vecMulVec Δu.ofLp v.ofLp +
        Matrix.vecMulVec Δu.ofLp Δv.ofLp‖ ≤
      (((2 + c_s) * epsM - epsM ^ 2) / (1 - epsM) ^ 2) * ‖A‖ +
        ((1 + c_s * epsM) * ((FloatingPoint.gammaConst n epsM + 2 * epsM - epsM ^ 2) /
          (1 - epsM) ^ 2) + c_s * epsM) * (‖u‖ * ‖v‖) := by
  have h1 : ‖u‖ * ‖Δv‖ ≤ ((FloatingPoint.gammaConst n epsM + 2 * epsM - epsM ^ 2) /
      (1 - epsM) ^ 2) * (‖u‖ * ‖v‖) := by
    have := mul_le_mul_of_nonneg_left hΔv (norm_nonneg u); linarith
  have h2 : ‖Δu‖ * ‖v‖ ≤ c_s * epsM * (‖u‖ * ‖v‖) := by
    have := mul_le_mul_of_nonneg_right hΔu (norm_nonneg v); linarith
  have h3 : ‖Δu‖ * ‖Δv‖ ≤ c_s * epsM * ((FloatingPoint.gammaConst n epsM + 2 * epsM - epsM ^ 2) /
      (1 - epsM) ^ 2) * (‖u‖ * ‖v‖) := by
    have := mul_le_mul hΔu hΔv (norm_nonneg _) (by positivity); linarith
  have htri := norm_sm_pertMatrix_le ΔA u v Δu Δv
  linarith

/-- **Appendix Lemma A.1 (with explicit $O(\varepsilon_M^2)$ remainder, `lem:C_B_prime`,
`MSM.tex` L2458–2479)**: when `[NeZero n]`, `IsUnit (rankOnePerturbed A u v)`, `epsM ≤ 1 / 2`, and
`(n : ℝ) * epsM ≤ 1 / 2`, `‖ΔB‖ ≤ epsM * smTildeC1 n c_s A u v * ‖B‖ + C_B * (‖A‖ + ‖u‖ * ‖v‖) *
epsM ^ 2`. (Here `smTildeC1` corrects the paper's printed subscript typo $\widetilde{c}_3$ and
includes the explicit quadratic remainder.) -/
theorem sm_pertMatrix_norm_quad [NeZero n] {A ΔA : Matrix (Fin n) (Fin n) ℝ}
    {u v Δu Δv : EuclideanSpace ℝ (Fin n)} (hB : IsUnit (rankOnePerturbed A u v))
    {c_s epsM : ℝ} (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps2 : epsM ≤ 1 / 2)
    (hn_eps2 : (n : ℝ) * epsM ≤ 1 / 2)
    (hΔA : ‖ΔA‖ ≤ ((2 + c_s) * epsM + 4 * (3 + 2 * c_s) * epsM ^ 2) * ‖A‖)
    (hΔu : ‖Δu‖ ≤ c_s * epsM * ‖u‖)
    (hΔv : ‖Δv‖ ≤ (((n : ℝ) + 2) * epsM +
      4 * (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 3) * epsM ^ 2) * ‖v‖) :
    ‖ΔA + Matrix.vecMulVec u.ofLp Δv.ofLp + Matrix.vecMulVec Δu.ofLp v.ofLp +
        Matrix.vecMulVec Δu.ofLp Δv.ofLp‖ ≤
      epsM * smTildeC1 n c_s A u v * ‖rankOnePerturbed A u v‖ +
        (8 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 12 + c_s * (5 * (n : ℝ) + 12)) *
          (‖A‖ + ‖u‖ * ‖v‖) * epsM ^ 2 := by
  have hBpos : 0 < ‖rankOnePerturbed A u v‖ := l2_opNorm_pos_of_isUnit hB
  rw [show epsM * smTildeC1 n c_s A u v * ‖rankOnePerturbed A u v‖ =
      ((n : ℝ) + c_s + 2) * (‖A‖ + ‖u‖ * ‖v‖) * epsM by rw [smTildeC1_def]; field_simp [hBpos.ne']]
  exact norm_sm_pertMatrix_quad_unscaled hc_s heps0 heps2 hn_eps2 hΔA hΔu hΔv

/-- **Appendix Lemma A.1 (asymptotic $O(\varepsilon_M^2)$ form, `lem:C_B_prime`)**: for any family
$(\Delta A(\varepsilon), \Delta u(\varepsilon), \Delta v(\varepsilon))$ satisfying the
`Asymptotics.IsBigO` bounds of `sm_backward_error_isBigO`, the excess of `‖ΔB(ε)‖` above
`ε * smTildeC1 n c_s A u v * ‖rankOnePerturbed A u v‖` is $O(\varepsilon^2)$ as
$\varepsilon \to 0^+$. -/
theorem sm_pertMatrix_norm_isBigO [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {u v : EuclideanSpace ℝ (Fin n)} (hB : IsUnit (rankOnePerturbed A u v))
    {ΔA : ℝ → Matrix (Fin n) (Fin n) ℝ} {Δu Δv : ℝ → EuclideanSpace ℝ (Fin n)}
    {c_s : ℝ} (hc_s : 0 ≤ c_s)
    (hΔu : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), ‖Δu ε‖ ≤ c_s * ε * ‖u‖)
    (hΔA : (fun ε ↦ max 0 (‖ΔA ε‖ - (2 + c_s) * ε * ‖A‖)) =O[𝓝[≥] (0 : ℝ)] fun ε ↦ ε ^ 2)
    (hΔv : (fun ε ↦ max 0 (‖Δv ε‖ - ((n : ℝ) + 2) * ε * ‖v‖)) =O[𝓝[≥] (0 : ℝ)]
      fun ε ↦ ε ^ 2) :
    (fun ε ↦ max 0 (‖ΔA ε + Matrix.vecMulVec u.ofLp (Δv ε).ofLp +
        Matrix.vecMulVec (Δu ε).ofLp v.ofLp + Matrix.vecMulVec (Δu ε).ofLp (Δv ε).ofLp‖ -
        ε * smTildeC1 n c_s A u v * ‖rankOnePerturbed A u v‖)) =O[𝓝[≥] (0 : ℝ)]
      fun ε ↦ ε ^ 2 := by
  have hBpos : 0 < ‖rankOnePerturbed A u v‖ := l2_opNorm_pos_of_isUnit hB
  rcases Asymptotics.isBigO_iff.mp hΔA with ⟨CA, hCA⟩
  rcases Asymptotics.isBigO_iff.mp hΔv with ⟨Cv, hCv⟩
  refine isBigO_max_zero_sub_of_eventually
    (|CA| + ‖u‖ * |Cv| + c_s * ‖u‖ * (((n : ℝ) + 2) * ‖v‖ + |Cv|)) (by positivity) _ _ ?_
  filter_upwards [hΔu, hCA, hCv, mem_nhdsWithin_Ico_zero one_pos] with ε hdu hA hv ⟨h0, h1⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _),
    abs_of_nonneg (sq_nonneg ε)] at hA hv
  have hA' : ‖ΔA ε‖ ≤ (2 + c_s) * ε * ‖A‖ + |CA| * ε ^ 2 := by
    have := le_trans (le_max_right _ _) hA
    linarith [le_trans this (mul_le_mul_of_nonneg_right (le_abs_self CA) (sq_nonneg ε))]
  have hv' : ‖Δv ε‖ ≤ ((n : ℝ) + 2) * ε * ‖v‖ + |Cv| * ε ^ 2 := by
    have := le_trans (le_max_right _ _) hv
    linarith [le_trans this (mul_le_mul_of_nonneg_right (le_abs_self Cv) (sq_nonneg ε))]
  have hv1 : ‖Δv ε‖ ≤ (((n : ℝ) + 2) * ‖v‖ + |Cv|) * ε := by
    have : |Cv| * ε ^ 2 ≤ |Cv| * ε := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg Cv)
    linarith
  have hduv : ‖Δu ε‖ * ‖Δv ε‖ ≤ c_s * ‖u‖ * (((n : ℝ) + 2) * ‖v‖ + |Cv|) * ε ^ 2 := by
    have := mul_le_mul hdu hv1 (norm_nonneg _) (by positivity); linarith
  have hlin : ε * smTildeC1 n c_s A u v * ‖rankOnePerturbed A u v‖ =
      ((n : ℝ) + c_s + 2) * (‖A‖ + ‖u‖ * ‖v‖) * ε := by
    rw [smTildeC1_def]; field_simp [hBpos.ne']
  have htri := norm_sm_pertMatrix_le (ΔA ε) u v (Δu ε) (Δv ε)
  have hu_dv := mul_le_mul_of_nonneg_left hv' (norm_nonneg u)
  have hdu_v := mul_le_mul_of_nonneg_right hdu (norm_nonneg v)
  have hA_relax : 0 ≤ (n : ℝ) * ‖A‖ * ε := by positivity
  linarith

end AppendixLemmaA1

/-! ### Theorem 2.2: SM residual and Rigal–Gaches backward error bounds -/

section Theorem22
variable {n : ℕ}

private lemma sm_residual_identity {A ΔA ΔF : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat x_hat Δu Δv Δb : EuclideanSpace ℝ (Fin n)}
    (heq : ((A + ΔA) + Matrix.vecMulVec (u + Δu).ofLp (v + Δv).ofLp).toEuclideanLin x_hat =
      b + Δb + ΔF.toEuclideanLin y_hat) :
    (rankOnePerturbed A u v).linearResidual b x_hat =
      (ΔA + Matrix.vecMulVec u.ofLp Δv.ofLp + Matrix.vecMulVec Δu.ofLp v.ofLp +
        Matrix.vecMulVec Δu.ofLp Δv.ofLp).toEuclideanLin x_hat -
        Δb - ΔF.toEuclideanLin y_hat := by
  let ΔB := ΔA + Matrix.vecMulVec u.ofLp Δv.ofLp + Matrix.vecMulVec Δu.ofLp v.ofLp +
    Matrix.vecMulVec Δu.ofLp Δv.ofLp
  have hmat : (A + ΔA) + Matrix.vecMulVec (u + Δu).ofLp (v + Δv).ofLp =
      rankOnePerturbed A u v + ΔB := by
    rw [rankOnePerturbed_def, show Matrix.vecMulVec (u + Δu).ofLp (v + Δv).ofLp =
        Matrix.vecMulVec u.ofLp v.ofLp + Matrix.vecMulVec u.ofLp Δv.ofLp +
          Matrix.vecMulVec Δu.ofLp v.ofLp + Matrix.vecMulVec Δu.ofLp Δv.ofLp by
      rw [WithLp.ofLp_add, WithLp.ofLp_add, Matrix.add_vecMulVec, Matrix.vecMulVec_add,
        Matrix.vecMulVec_add]; abel]
    dsimp only [ΔB]; abel
  rw [hmat, map_add, LinearMap.add_apply] at heq
  rw [Matrix.linearResidual_def]
  change b - (rankOnePerturbed A u v).toEuclideanLin x_hat =
    ΔB.toEuclideanLin x_hat - Δb - ΔF.toEuclideanLin y_hat
  linear_combination (norm := abel) -heq

private lemma norm_sm_residual_le_of_eq {A ΔA ΔF : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat x_hat Δu Δv Δb : EuclideanSpace ℝ (Fin n)}
    (heq : ((A + ΔA) + Matrix.vecMulVec (u + Δu).ofLp (v + Δv).ofLp).toEuclideanLin x_hat =
      b + Δb + ΔF.toEuclideanLin y_hat) :
    ‖(rankOnePerturbed A u v).linearResidual b x_hat‖ ≤
      ‖ΔA + Matrix.vecMulVec u.ofLp Δv.ofLp + Matrix.vecMulVec Δu.ofLp v.ofLp +
          Matrix.vecMulVec Δu.ofLp Δv.ofLp‖ * ‖x_hat‖ +
        ‖Δb‖ + ‖ΔF‖ * ‖y_hat‖ := by
  rw [sm_residual_identity heq]
  set ΔB := ΔA + Matrix.vecMulVec u.ofLp Δv.ofLp + Matrix.vecMulVec Δu.ofLp v.ofLp +
    Matrix.vecMulVec Δu.ofLp Δv.ofLp
  exact le_trans (norm_sub_le _ _) (add_le_add (le_trans (norm_sub_le _ _)
    (add_le_add (l2_opNorm_toEuclideanLin_le ΔB x_hat) le_rfl))
    (l2_opNorm_toEuclideanLin_le ΔF y_hat))

private lemma backwardError_le_div_of_residual_le (B : Matrix (Fin n) (Fin n) ℝ)
    (b x_hat : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hr : ‖B.linearResidual b x_hat‖ ≤ R) :
    B.normwiseBackwardError b x_hat ‖B‖ ‖b‖ ≤ R / (‖B‖ * ‖x_hat‖ + ‖b‖) := by
  by_cases hpos : 0 < ‖B‖ * ‖x_hat‖ + ‖b‖
  · rw [B.normwiseBackwardError_of_pos b x_hat hpos]
    rw [B.linearResidual_def] at hr
    exact div_le_div_of_nonneg_right hr hpos.le
  · rw [B.normwiseBackwardError_of_not_pos b x_hat hpos]
    have hle : ‖B‖ * ‖x_hat‖ + ‖b‖ = 0 := le_antisymm (not_lt.mp hpos) (by positivity)
    rw [hle, div_zero]

/-- **Theorem 2.2 (exact non-asymptotic form, `thm:new-SM-BackErrBnd`, `MSM.tex` L599–629)**:
exact non-asymptotic bounds on the SM residual $r = b - (A + u v^T)\widehat{x}$ and the
Rigal–Gaches normwise backward error $\omega(\widehat{x})$ with zero dropped terms. -/
theorem sm_residual_and_backwardError_exact {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat x_hat : EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat c_s epsM : ℝ}
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps1 : epsM < 1) (hn_eps : (n : ℝ) * epsM < 1)
    (hβ : β_hat ≠ 0)
    (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM) :
    let B := rankOnePerturbed A u v
    let cA := ((2 + c_s) * epsM - epsM ^ 2) / (1 - epsM) ^ 2
    let cv := (FloatingPoint.gammaConst n epsM + 2 * epsM - epsM ^ 2) / (1 - epsM) ^ 2
    let cF1 := 2 * c_s * epsM + epsM / (1 - epsM) + c_s * epsM ^ 2 / (1 - epsM)
    let cF2 := (1 + c_s * epsM) * ((1 + epsM) ^ 2 * FloatingPoint.gammaConst n epsM +
      2 * epsM + epsM ^ 2 + (FloatingPoint.gammaConst n epsM + epsM) / (1 - epsM))
    let resBnd :=
      (cA * ‖A‖ + ((1 + c_s * epsM) * cv + c_s * epsM) * (‖u‖ * ‖v‖)) * ‖x_hat‖ +
        c_s * epsM * ‖b‖ + (cF1 * ‖A‖ + cF2 * (‖u‖ * ‖v‖)) * ‖y_hat‖
    ‖B.linearResidual b x_hat‖ ≤ resBnd ∧
      B.normwiseBackwardError b x_hat ‖B‖ ‖b‖ ≤ resBnd / (‖B‖ * ‖x_hat‖ + ‖b‖) := by
  dsimp only
  obtain ⟨ΔA, ΔF, Δu, Δv, Δb, heq, hΔA, hΔu, hΔv, hΔb, hΔF⟩ :=
    sm_backward_error_exact hc_s heps0 heps1 hn_eps hβ hsm
  have hBx := mul_le_mul_of_nonneg_right (sm_pertMatrix_norm_exact hc_s heps0 hΔA hΔu hΔv)
    (norm_nonneg x_hat)
  have hFy := mul_le_mul_of_nonneg_right hΔF (norm_nonneg y_hat)
  have hr := le_trans (norm_sm_residual_le_of_eq heq) (add_le_add (add_le_add hBx hΔb) hFy)
  exact ⟨hr, backwardError_le_div_of_residual_le _ b x_hat hr⟩

/-- **Theorem 2.2 (residual with explicit $O(\varepsilon_M^2)$ remainder, `newResBnd1:eq`)**:
when `epsM ≤ 1 / 2` and `(n : ℝ) * epsM ≤ 1 / 2`, bounds `‖(A + u v^T).linearResidual b x_hat‖`
by the first-order formula `(newResBnd1:eq)` plus an explicit quadratic remainder. -/
theorem sm_residual_quad {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat x_hat : EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat c_s epsM : ℝ}
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps2 : epsM ≤ 1 / 2)
    (hn_eps2 : (n : ℝ) * epsM ≤ 1 / 2) (hβ : β_hat ≠ 0)
    (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM) :
    let B := rankOnePerturbed A u v
    ‖B.linearResidual b x_hat‖ ≤
      epsM * ((n : ℝ) + 2 + c_s) * (‖A‖ + ‖u‖ * ‖v‖) * ‖x_hat‖ + epsM * c_s * ‖b‖ +
        epsM * (2 * (n : ℝ) + 3 + 2 * c_s) * (‖A‖ + ‖u‖ * ‖v‖) * ‖y_hat‖ +
        (8 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 12 + c_s * (9 * (n : ℝ) + 12)) *
          (‖A‖ + ‖u‖ * ‖v‖) * (‖x_hat‖ + ‖y_hat‖) * epsM ^ 2 := by
  dsimp only
  obtain ⟨ΔA, ΔF, Δu, Δv, Δb, heq, hΔA, hΔu, hΔv, hΔb, hΔF⟩ :=
    sm_backward_error_quad hc_s heps0 heps2 hn_eps2 hβ hsm
  have hB := norm_sm_pertMatrix_quad_unscaled hc_s heps0 heps2 hn_eps2 hΔA hΔu hΔv
  have hres := norm_sm_residual_le_of_eq heq
  have hBx := mul_le_mul_of_nonneg_right hB (norm_nonneg x_hat)
  have hFy := mul_le_mul_of_nonneg_right hΔF (norm_nonneg y_hat)
  linarith [show 0 ≤ ((n : ℝ) + 4 * c_s * (n : ℝ)) * (‖A‖ + ‖u‖ * ‖v‖) * ‖x_hat‖ * epsM ^ 2 by
      positivity,
    show 0 ≤ ((2 * (n : ℝ) + 2) * ‖A‖ + 2 * c_s * (‖u‖ * ‖v‖)) * ‖y_hat‖ * epsM by positivity,
    show 0 ≤ (4 * (n : ℝ) ^ 2 + 9 + 7 * c_s) * (‖A‖ + ‖u‖ * ‖v‖) * ‖y_hat‖ * epsM ^ 2 by
      positivity]

/-- **Theorem 2.2 (Rigal–Gaches backward error with explicit $O(\varepsilon_M^2)$ remainder,
`newBackErrBnd1:eq`)**: when `epsM ≤ 1 / 2` and `(n : ℝ) * epsM ≤ 1 / 2`, bounds
`B.normwiseBackwardError b x_hat ‖B‖ ‖b‖` by `(newBackErrBnd1:eq)` plus an explicit quadratic
remainder. -/
theorem sm_backwardError_quad {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat x_hat : EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat c_s epsM : ℝ}
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps2 : epsM ≤ 1 / 2)
    (hn_eps2 : (n : ℝ) * epsM ≤ 1 / 2) (hβ : β_hat ≠ 0)
    (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM) :
    let B := rankOnePerturbed A u v
    B.normwiseBackwardError b x_hat ‖B‖ ‖b‖ ≤
      epsM * ((n : ℝ) + 2 + c_s) *
          (((‖A‖ + ‖u‖ * ‖v‖) * ‖x_hat‖ + ‖b‖) / (‖B‖ * ‖x_hat‖ + ‖b‖)) +
        epsM * (2 * (n : ℝ) + 3 + 2 * c_s) *
          (((‖A‖ + ‖u‖ * ‖v‖) * ‖y_hat‖) / (‖B‖ * ‖x_hat‖ + ‖b‖)) +
        (8 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 12 + c_s * (9 * (n : ℝ) + 12)) *
          ((‖A‖ + ‖u‖ * ‖v‖) * (‖x_hat‖ + ‖y_hat‖) / (‖B‖ * ‖x_hat‖ + ‖b‖)) * epsM ^ 2 := by
  dsimp only
  have hr := sm_residual_quad hc_s heps0 heps2 hn_eps2 hβ hsm
  have hr1 : ‖(rankOnePerturbed A u v).linearResidual b x_hat‖ ≤
      epsM * ((n : ℝ) + 2 + c_s) * ((‖A‖ + ‖u‖ * ‖v‖) * ‖x_hat‖ + ‖b‖) +
        epsM * (2 * (n : ℝ) + 3 + 2 * c_s) * ((‖A‖ + ‖u‖ * ‖v‖) * ‖y_hat‖) +
        (8 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 12 + c_s * (9 * (n : ℝ) + 12)) *
          ((‖A‖ + ‖u‖ * ‖v‖) * (‖x_hat‖ + ‖y_hat‖)) * epsM ^ 2 := by
    linarith [show 0 ≤ epsM * ((n : ℝ) + 2) * ‖b‖ by positivity]
  refine le_trans (backwardError_le_div_of_residual_le _ b x_hat hr1) ?_
  simp only [div_eq_mul_inv]; exact le_of_eq (by ring)

private lemma sm_norm_xy_eventually_bounded {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {u v b : EuclideanSpace ℝ (Fin n)} (hB : IsUnit (rankOnePerturbed A u v))
    {y_hat z_hat x_hat : ℝ → EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat : ℝ → ℝ}
    {c_s : ℝ} (hc_s : 0 ≤ c_s)
    (hsm : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), β_hat ε ≠ 0 ∧
      IsSMFloatOutput A u v b (y_hat ε) (z_hat ε) (x_hat ε)
        (α_hat ε) (β_hat ε) (θ_hat ε) c_s ε) :
    ∃ My Mx : ℝ, 0 ≤ My ∧ 0 ≤ Mx ∧
      ∀ᶠ ε in 𝓝[≥] (0 : ℝ),
        0 ≤ ε ∧ ε ≤ 1 / 2 ∧ (n : ℝ) * ε ≤ 1 / 2 ∧
        2 * c_s * ε * A.l2CondNumber ≤ 1 / 2 ∧
        ‖y_hat ε‖ ≤ My ∧ ‖x_hat ε‖ ≤ Mx := by
  let B := rankOnePerturbed A u v
  let CB : ℝ := 8 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 12 + c_s * (5 * (n : ℝ) + 12)
  let CF : ℝ := 4 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 3 + c_s * (9 * (n : ℝ) + 5)
  have hκ_nn : 0 ≤ A.l2CondNumber := by rw [Matrix.l2CondNumber_def]; positivity
  let K : ℝ := 2 + 2 * (n : ℝ) + 4 * c_s * A.l2CondNumber +
    2 * ‖B⁻¹‖ * (((n : ℝ) + c_s + 2 + CB) * (‖A‖ + ‖u‖ * ‖v‖))
  have hK_ge : 2 ≤ K := by dsimp only [K]; linarith [show 0 ≤ 2 * (n : ℝ) + 4 * c_s *
    A.l2CondNumber + 2 * ‖B⁻¹‖ * (((n : ℝ) + c_s + 2 + CB) * (‖A‖ + ‖u‖ * ‖v‖)) by positivity]
  let δ : ℝ := 1 / K
  let My : ℝ := (2 + c_s) * ‖A⁻¹‖ * ‖b‖
  let R_rhs : ℝ := (1 + c_s / 2) * ‖b‖ +
    (((2 * c_s + 1) * ‖A‖ + (2 * (n : ℝ) + 3) * (‖u‖ * ‖v‖)) * (1 / 2) +
      CF * (‖A‖ + ‖u‖ * ‖v‖) * (1 / 4)) * My
  refine ⟨My, 2 * ‖B⁻¹‖ * R_rhs, by positivity, by positivity, ?_⟩
  filter_upwards [hsm, mem_nhdsWithin_Ico_zero (by positivity : 0 < δ)] with
    ε ⟨hβ, hs⟩ ⟨h0, hδ⟩
  have hεK : K * ε ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hδ.le
  have heps2 : ε ≤ 1 / 2 := by nlinarith
  have hn_eps2 : (n : ℝ) * ε ≤ 1 / 2 := by
    have : 2 * (n : ℝ) ≤ K := by dsimp only [K]; linarith [show 0 ≤ 2 + 4 * c_s *
      A.l2CondNumber + 2 * ‖B⁻¹‖ * (((n : ℝ) + c_s + 2 + CB) * (‖A‖ + ‖u‖ * ‖v‖)) by positivity]
    nlinarith
  have hcond : 2 * c_s * ε * A.l2CondNumber ≤ 1 / 2 := by
    have : 4 * c_s * A.l2CondNumber ≤ K := by dsimp only [K]; linarith [show 0 ≤ 2 + 2 * (n : ℝ) +
      2 * ‖B⁻¹‖ * (((n : ℝ) + c_s + 2 + CB) * (‖A‖ + ‖u‖ * ‖v‖)) by positivity]
    nlinarith
  have hy_bs : IsNormwiseBackwardStableSolve A b (y_hat ε) c_s ε := by
    rw [isSMFloatOutput_iff] at hs; exact hs.1
  have hy_le : ‖y_hat ε‖ ≤ My := by
    have hy1 := norm_le_of_isNormwiseBackwardStableSolve hA (by linarith) hy_bs
    have hy2 := le_trans hy1 (div_one_sub_le_two_mul (by positivity) (by linarith))
    have hmul : (1 + c_s * ε) * ‖A⁻¹‖ * ‖b‖ ≤ (1 + c_s / 2) * ‖A⁻¹‖ * ‖b‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _))
        (norm_nonneg _)
    linarith [show 2 * ((1 + c_s / 2) * ‖A⁻¹‖ * ‖b‖) = My by dsimp only [My]; ring]
  obtain ⟨ΔA, ΔF, Δu, Δv, Δb, heq, hΔA, hΔu, hΔv, hΔb, hΔF⟩ :=
    sm_backward_error_quad hc_s h0 heps2 hn_eps2 hβ hs
  let ΔB := ΔA + Matrix.vecMulVec u.ofLp Δv.ofLp + Matrix.vecMulVec Δu.ofLp v.ofLp +
    Matrix.vecMulVec Δu.ofLp Δv.ofLp
  have hΔB_le := norm_sm_pertMatrix_quad_unscaled hc_s h0 heps2 hn_eps2 hΔA hΔu hΔv
  have hBinv_half : ‖B⁻¹‖ * ‖ΔB‖ ≤ 1 / 2 := by
    have hsq : ε ^ 2 ≤ ε := by nlinarith
    have hΔB1 : ‖ΔB‖ ≤ ((n : ℝ) + c_s + 2 + CB) * (‖A‖ + ‖u‖ * ‖v‖) * ε := by
      have := mul_le_mul_of_nonneg_left hsq (show 0 ≤ CB * (‖A‖ + ‖u‖ * ‖v‖) by positivity)
      linarith
    have hK2 : 2 * (‖B⁻¹‖ * (((n : ℝ) + c_s + 2 + CB) * (‖A‖ + ‖u‖ * ‖v‖))) ≤ K := by
      dsimp only [K]; linarith [show 0 ≤ 2 + 2 * (n : ℝ) + 4 * c_s * A.l2CondNumber by positivity]
    have hm1 := mul_le_mul_of_nonneg_left hΔB1 (norm_nonneg B⁻¹)
    nlinarith
  obtain ⟨hunit, hinv_le⟩ := Matrix.isUnit_add_and_l2_opNorm_inv_le hB (by linarith)
  have hinv_le' : ‖(B + ΔB)⁻¹‖ ≤ 2 * ‖B⁻¹‖ :=
    le_trans hinv_le (div_one_sub_le_two_mul (norm_nonneg _) hBinv_half)
  have hBeq : (B + ΔB).toEuclideanLin (x_hat ε) = b + Δb + ΔF.toEuclideanLin (y_hat ε) := by
    have hmat : (A + ΔA) + Matrix.vecMulVec (u + Δu).ofLp (v + Δv).ofLp = B + ΔB := by
      dsimp only [B]; rw [rankOnePerturbed_def, show Matrix.vecMulVec (u + Δu).ofLp (v + Δv).ofLp =
          Matrix.vecMulVec u.ofLp v.ofLp + Matrix.vecMulVec u.ofLp Δv.ofLp +
            Matrix.vecMulVec Δu.ofLp v.ofLp + Matrix.vecMulVec Δu.ofLp Δv.ofLp by
        rw [WithLp.ofLp_add, WithLp.ofLp_add, Matrix.add_vecMulVec, Matrix.vecMulVec_add,
          Matrix.vecMulVec_add]; abel]
      dsimp only [ΔB]; abel
    rwa [← hmat]
  have hx_eq : x_hat ε = (B + ΔB)⁻¹.toEuclideanLin (b + Δb + ΔF.toEuclideanLin (y_hat ε)) := by
    rw [← hBeq]; apply WithLp.ofLp_injective 2
    change (x_hat ε).ofLp = Matrix.mulVec (B + ΔB)⁻¹ (Matrix.mulVec (B + ΔB) (x_hat ε).ofLp)
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((B + ΔB).isUnit_iff_isUnit_det.mp hunit),
      Matrix.one_mulVec]
  have hΔF_half : ‖ΔF‖ ≤ ((2 * c_s + 1) * ‖A‖ + (2 * (n : ℝ) + 3) * (‖u‖ * ‖v‖)) * (1 / 2) +
      CF * (‖A‖ + ‖u‖ * ‖v‖) * (1 / 4) :=
    le_trans hΔF (add_le_add (mul_le_mul_of_nonneg_left heps2 (by positivity))
      (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)))
  have hrhs_le : ‖b + Δb + ΔF.toEuclideanLin (y_hat ε)‖ ≤ R_rhs := by
    have h1 := norm_add_le (b + Δb) (ΔF.toEuclideanLin (y_hat ε))
    have h2 := norm_add_le b Δb
    have h3 := l2_opNorm_toEuclideanLin_le ΔF (y_hat ε)
    have h4 : ‖Δb‖ ≤ c_s / 2 * ‖b‖ := le_trans hΔb
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hc_s) (norm_nonneg b))
    have h5 := mul_le_mul hΔF_half hy_le (norm_nonneg _) (by positivity)
    dsimp only [R_rhs]; linarith
  have hx_le : ‖x_hat ε‖ ≤ 2 * ‖B⁻¹‖ * R_rhs := by
    calc ‖x_hat ε‖ = ‖(B + ΔB)⁻¹.toEuclideanLin (b + Δb + ΔF.toEuclideanLin (y_hat ε))‖ := by
          rw [hx_eq]
      _ ≤ ‖(B + ΔB)⁻¹‖ * ‖b + Δb + ΔF.toEuclideanLin (y_hat ε)‖ := l2_opNorm_toEuclideanLin_le _ _
      _ ≤ (2 * ‖B⁻¹‖) * R_rhs := mul_le_mul hinv_le' hrhs_le (norm_nonneg _) (by positivity)
  exact ⟨h0, heps2, hn_eps2, hcond, hy_le, hx_le⟩

/-- **Theorem 2.2 (asymptotic residual bound, `newResBnd1:eq`)**: for nonsingular $A$ and
$B = A + u v^T$, the excess of `‖(A + u v^T).linearResidual b (x_hat ε)‖` above the first-order
bound `(newResBnd1:eq)` is $O(\varepsilon^2)$ as $\varepsilon \to 0^+$. -/
theorem sm_residual_isBigO {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {u v b : EuclideanSpace ℝ (Fin n)} (hB : IsUnit (rankOnePerturbed A u v))
    {y_hat z_hat x_hat : ℝ → EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat : ℝ → ℝ}
    {c_s : ℝ} (hc_s : 0 ≤ c_s)
    (hsm : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), β_hat ε ≠ 0 ∧
      IsSMFloatOutput A u v b (y_hat ε) (z_hat ε) (x_hat ε)
        (α_hat ε) (β_hat ε) (θ_hat ε) c_s ε) :
    (fun ε ↦ max 0 (‖(rankOnePerturbed A u v).linearResidual b (x_hat ε)‖ -
      (ε * ((n : ℝ) + 2 + c_s) * (‖A‖ + ‖u‖ * ‖v‖) * ‖x_hat ε‖ + ε * c_s * ‖b‖ +
        ε * (2 * (n : ℝ) + 3 + 2 * c_s) * (‖A‖ + ‖u‖ * ‖v‖) * ‖y_hat ε‖))) =O[𝓝[≥] (0 : ℝ)]
      fun ε ↦ ε ^ 2 := by
  obtain ⟨My, Mx, hMy, hMx, hbd⟩ := sm_norm_xy_eventually_bounded hA hB hc_s hsm
  refine isBigO_max_zero_sub_of_eventually
    ((8 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 12 + c_s * (9 * (n : ℝ) + 12)) *
      (‖A‖ + ‖u‖ * ‖v‖) * (Mx + My)) (by positivity) _ _ ?_
  filter_upwards [hsm, hbd] with ε ⟨hβ, hs⟩ ⟨h0, heps2, hn_eps2, _, hy_le, hx_le⟩
  have hr := sm_residual_quad hc_s h0 heps2 hn_eps2 hβ hs
  have hrem := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hx_le hy_le)
    (show 0 ≤ (8 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 12 + c_s * (9 * (n : ℝ) + 12)) *
      (‖A‖ + ‖u‖ * ‖v‖) by positivity)) (sq_nonneg ε)
  linarith

/-- **Theorem 2.2 (asymptotic Rigal–Gaches backward error bound, `newBackErrBnd1:eq`)**: for
`[NeZero n]` and nonsingular $A, B = A + u v^T$, the excess of
`B.normwiseBackwardError b (x_hat ε) ‖B‖ ‖b‖` above `(newBackErrBnd1:eq)` is $O(\varepsilon^2)$ as
$\varepsilon \to 0^+$. -/
theorem sm_backwardError_isBigO [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {u v b : EuclideanSpace ℝ (Fin n)} (hB : IsUnit (rankOnePerturbed A u v))
    {y_hat z_hat x_hat : ℝ → EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat : ℝ → ℝ}
    {c_s : ℝ} (hc_s : 0 ≤ c_s)
    (hsm : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), β_hat ε ≠ 0 ∧
      IsSMFloatOutput A u v b (y_hat ε) (z_hat ε) (x_hat ε)
        (α_hat ε) (β_hat ε) (θ_hat ε) c_s ε) :
    let B := rankOnePerturbed A u v
    (fun ε ↦ max 0 (B.normwiseBackwardError b (x_hat ε) ‖B‖ ‖b‖ -
      (ε * ((n : ℝ) + 2 + c_s) *
          (((‖A‖ + ‖u‖ * ‖v‖) * ‖x_hat ε‖ + ‖b‖) / (‖B‖ * ‖x_hat ε‖ + ‖b‖)) +
        ε * (2 * (n : ℝ) + 3 + 2 * c_s) *
          (((‖A‖ + ‖u‖ * ‖v‖) * ‖y_hat ε‖) / (‖B‖ * ‖x_hat ε‖ + ‖b‖))))) =O[𝓝[≥] (0 : ℝ)]
      fun ε ↦ ε ^ 2 := by
  have hBpos : 0 < ‖rankOnePerturbed A u v‖ := l2_opNorm_pos_of_isUnit hB
  obtain ⟨_, _, _, _, hbd⟩ := sm_norm_xy_eventually_bounded hA hB hc_s hsm
  refine isBigO_max_zero_sub_of_eventually
    ((8 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 12 + c_s * (9 * (n : ℝ) + 12)) *
      (‖A‖ + ‖u‖ * ‖v‖) * (1 / ‖rankOnePerturbed A u v‖ + 2 * ‖A⁻¹‖ * (1 + c_s / 2)))
    (by positivity) _ _ ?_
  filter_upwards [hsm, hbd] with ε ⟨hβ, hs⟩ ⟨h0, heps2, hn_eps2, hcond, _, _⟩
  have hbe := sm_backwardError_quad hc_s h0 heps2 hn_eps2 hβ hs
  have hy_bs : IsNormwiseBackwardStableSolve A b (y_hat ε) c_s ε := by
    rw [isSMFloatOutput_iff] at hs; exact hs.1
  have hy2 : ‖y_hat ε‖ ≤ (2 * ‖A⁻¹‖ * (1 + c_s / 2)) * ‖b‖ := by
    have hy1 := norm_le_of_isNormwiseBackwardStableSolve hA (by linarith) hy_bs
    have hy' := le_trans hy1 (div_one_sub_le_two_mul (by positivity) (by linarith))
    have hnum : (1 + c_s * ε) * ‖A⁻¹‖ * ‖b‖ ≤ (1 + c_s / 2) * ‖A⁻¹‖ * ‖b‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _))
        (norm_nonneg _)
    linarith
  have hrem_ratio := pert_norm_xy_div_le hBpos (by positivity) hy2 (x := x_hat ε)
    (show 0 ≤ ‖A‖ + ‖u‖ * ‖v‖ by positivity)
  have hrem := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrem_ratio
    (show 0 ≤ 8 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 12 + c_s * (9 * (n : ℝ) + 12) by positivity))
    (sq_nonneg ε)
  linarith

end Theorem22

/-! ### Corollary 2.3: Condition-number SM residual and backward error bounds -/

section Corollary23
variable {n : ℕ}

/-- **Corollary 2.3 (general residual bound, `newResBnd:eq`, `MSM.tex` L632–642)**: given any
conditioning bound `‖y_hat‖ ≤ ‖A⁻¹‖ * ‖b‖ / (1 - c₁ * epsM * A.l2CondNumber)`, `sm_residual_quad`
yields `(newResBnd:eq)` with an explicit quadratic remainder. -/
theorem sm_residual_cond_quad {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat x_hat : EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat c_s epsM c₁ : ℝ}
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps2 : epsM ≤ 1 / 2)
    (hn_eps2 : (n : ℝ) * epsM ≤ 1 / 2)
    (hy : ‖y_hat‖ ≤ ‖A⁻¹‖ * ‖b‖ / (1 - c₁ * epsM * A.l2CondNumber)) (hβ : β_hat ≠ 0)
    (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM) :
    let B := rankOnePerturbed A u v
    ‖B.linearResidual b x_hat‖ ≤
      epsM * ((n : ℝ) + 2 + c_s) * (‖A‖ + ‖u‖ * ‖v‖) * ‖x_hat‖ + epsM * c_s * ‖b‖ +
        epsM * ((2 * (n : ℝ) + 3 + 2 * c_s) / (1 - c₁ * epsM * A.l2CondNumber)) *
          (‖A‖ + ‖u‖ * ‖v‖) * (‖A⁻¹‖ * ‖b‖) +
        (8 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 12 + c_s * (9 * (n : ℝ) + 12)) *
          (‖A‖ + ‖u‖ * ‖v‖) *
          (‖x_hat‖ + ‖A⁻¹‖ * ‖b‖ / (1 - c₁ * epsM * A.l2CondNumber)) * epsM ^ 2 := by
  dsimp only
  have hr := sm_residual_quad hc_s heps0 heps2 hn_eps2 hβ hsm
  have h1 : epsM * (2 * (n : ℝ) + 3 + 2 * c_s) * (‖A‖ + ‖u‖ * ‖v‖) * ‖y_hat‖ ≤
      epsM * ((2 * (n : ℝ) + 3 + 2 * c_s) / (1 - c₁ * epsM * A.l2CondNumber)) *
        (‖A‖ + ‖u‖ * ‖v‖) * (‖A⁻¹‖ * ‖b‖) := by
    have hm := mul_le_mul_of_nonneg_left hy
      (show 0 ≤ epsM * (2 * (n : ℝ) + 3 + 2 * c_s) * (‖A‖ + ‖u‖ * ‖v‖) by positivity)
    rwa [show epsM * (2 * (n : ℝ) + 3 + 2 * c_s) * (‖A‖ + ‖u‖ * ‖v‖) *
          (‖A⁻¹‖ * ‖b‖ / (1 - c₁ * epsM * A.l2CondNumber)) =
        epsM * ((2 * (n : ℝ) + 3 + 2 * c_s) / (1 - c₁ * epsM * A.l2CondNumber)) *
          (‖A‖ + ‖u‖ * ‖v‖) * (‖A⁻¹‖ * ‖b‖) by simp only [div_eq_mul_inv]; ring] at hm
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (le_refl ‖x_hat‖) hy)
    (show 0 ≤ (8 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 12 + c_s * (9 * (n : ℝ) + 12)) *
      (‖A‖ + ‖u‖ * ‖v‖) by positivity)) (sq_nonneg epsM)
  linarith

/-- **Corollary 2.3 (general Rigal–Gaches backward error bound, `newBackErrBnd:eq`,
`MSM.tex` L643–649)**: given `‖y_hat‖ ≤ ‖A⁻¹‖ * ‖b‖ / (1 - c₁ * epsM * A.l2CondNumber)`,
`sm_backwardError_quad` yields `(newBackErrBnd:eq)` with an explicit quadratic remainder. -/
theorem sm_backwardError_cond_quad {A : Matrix (Fin n) (Fin n) ℝ}
    {u v b y_hat z_hat x_hat : EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat c_s epsM c₁ : ℝ}
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps2 : epsM ≤ 1 / 2)
    (hn_eps2 : (n : ℝ) * epsM ≤ 1 / 2)
    (hy : ‖y_hat‖ ≤ ‖A⁻¹‖ * ‖b‖ / (1 - c₁ * epsM * A.l2CondNumber)) (hβ : β_hat ≠ 0)
    (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM) :
    let B := rankOnePerturbed A u v
    B.normwiseBackwardError b x_hat ‖B‖ ‖b‖ ≤
      epsM * ((n : ℝ) + 2 + c_s) *
          (((‖A‖ + ‖u‖ * ‖v‖) * ‖x_hat‖ + ‖b‖) / (‖B‖ * ‖x_hat‖ + ‖b‖)) +
        epsM * ((2 * (n : ℝ) + 3 + 2 * c_s) / (1 - c₁ * epsM * A.l2CondNumber)) *
          (((‖A‖ + ‖u‖ * ‖v‖) * ‖A⁻¹‖ * ‖b‖) / (‖B‖ * ‖x_hat‖ + ‖b‖)) +
        (8 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 12 + c_s * (9 * (n : ℝ) + 12)) *
          ((‖A‖ + ‖u‖ * ‖v‖) * (‖x_hat‖ + ‖A⁻¹‖ * ‖b‖ / (1 - c₁ * epsM * A.l2CondNumber)) /
            (‖B‖ * ‖x_hat‖ + ‖b‖)) * epsM ^ 2 := by
  dsimp only
  have hbe := sm_backwardError_quad hc_s heps0 heps2 hn_eps2 hβ hsm; dsimp only at hbe
  have hden_nn : 0 ≤ ‖rankOnePerturbed A u v‖ * ‖x_hat‖ + ‖b‖ := by positivity
  have h1 : epsM * (2 * (n : ℝ) + 3 + 2 * c_s) *
        (((‖A‖ + ‖u‖ * ‖v‖) * ‖y_hat‖) / (‖rankOnePerturbed A u v‖ * ‖x_hat‖ + ‖b‖)) ≤
      epsM * ((2 * (n : ℝ) + 3 + 2 * c_s) / (1 - c₁ * epsM * A.l2CondNumber)) *
        (((‖A‖ + ‖u‖ * ‖v‖) * ‖A⁻¹‖ * ‖b‖) / (‖rankOnePerturbed A u v‖ * ‖x_hat‖ + ‖b‖)) := by
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy
      (show 0 ≤ epsM * (2 * (n : ℝ) + 3 + 2 * c_s) * (‖A‖ + ‖u‖ * ‖v‖) by positivity)) hden_nn
    rwa [show epsM * (2 * (n : ℝ) + 3 + 2 * c_s) * (‖A‖ + ‖u‖ * ‖v‖) *
          (‖A⁻¹‖ * ‖b‖ / (1 - c₁ * epsM * A.l2CondNumber)) /
            (‖rankOnePerturbed A u v‖ * ‖x_hat‖ + ‖b‖) =
        epsM * ((2 * (n : ℝ) + 3 + 2 * c_s) / (1 - c₁ * epsM * A.l2CondNumber)) *
          (((‖A‖ + ‖u‖ * ‖v‖) * ‖A⁻¹‖ * ‖b‖) /
            (‖rankOnePerturbed A u v‖ * ‖x_hat‖ + ‖b‖)) by simp only [div_eq_mul_inv]; ring,
      show epsM * (2 * (n : ℝ) + 3 + 2 * c_s) * (‖A‖ + ‖u‖ * ‖v‖) * ‖y_hat‖ /
          (‖rankOnePerturbed A u v‖ * ‖x_hat‖ + ‖b‖) =
        epsM * (2 * (n : ℝ) + 3 + 2 * c_s) * (((‖A‖ + ‖u‖ * ‖v‖) * ‖y_hat‖) /
          (‖rankOnePerturbed A u v‖ * ‖x_hat‖ + ‖b‖)) by simp only [div_eq_mul_inv]; ring] at hdiv
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl ‖x_hat‖) hy)
      (show 0 ≤ ‖A‖ + ‖u‖ * ‖v‖ by positivity)) hden_nn)
    (show 0 ≤ 8 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 12 + c_s * (9 * (n : ℝ) + 12) by positivity))
    (sq_nonneg epsM)
  linarith

/-- **Corollary 2.3 (self-contained condition-number bounds with $c_1 = 2 c_s$, `newResBnd:eq`,
`newBackErrBnd:eq`)**: when `[NeZero n]`, `IsUnit A`, and `2 * c_s * epsM * A.l2CondNumber < 1`,
`norm_le_of_isNormwiseBackwardStableSolve` yields the conditioning hypothesis with `c₁ = 2 * c_s`,
establishing both `(newResBnd:eq)` and `(newBackErrBnd:eq)`. -/
theorem sm_residual_and_backwardError_selfContained_quad [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {u v b y_hat z_hat x_hat : EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat c_s epsM : ℝ}
    (hc_s : 0 ≤ c_s) (heps0 : 0 ≤ epsM) (heps2 : epsM ≤ 1 / 2)
    (hn_eps2 : (n : ℝ) * epsM ≤ 1 / 2) (hcond : 2 * c_s * epsM * A.l2CondNumber < 1)
    (hβ : β_hat ≠ 0)
    (hsm : IsSMFloatOutput A u v b y_hat z_hat x_hat α_hat β_hat θ_hat c_s epsM) :
    let B := rankOnePerturbed A u v
    ‖B.linearResidual b x_hat‖ ≤
      epsM * ((n : ℝ) + 2 + c_s) * (‖A‖ + ‖u‖ * ‖v‖) * ‖x_hat‖ + epsM * c_s * ‖b‖ +
        epsM * ((2 * (n : ℝ) + 3 + 2 * c_s) / (1 - 2 * c_s * epsM * A.l2CondNumber)) *
          (‖A‖ + ‖u‖ * ‖v‖) * (‖A⁻¹‖ * ‖b‖) +
        (8 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 12 + c_s * (9 * (n : ℝ) + 12)) *
          (‖A‖ + ‖u‖ * ‖v‖) *
          (‖x_hat‖ + ‖A⁻¹‖ * ‖b‖ / (1 - 2 * c_s * epsM * A.l2CondNumber)) * epsM ^ 2 ∧
      B.normwiseBackwardError b x_hat ‖B‖ ‖b‖ ≤
        epsM * ((n : ℝ) + 2 + c_s) *
            (((‖A‖ + ‖u‖ * ‖v‖) * ‖x_hat‖ + ‖b‖) / (‖B‖ * ‖x_hat‖ + ‖b‖)) +
          epsM * ((2 * (n : ℝ) + 3 + 2 * c_s) / (1 - 2 * c_s * epsM * A.l2CondNumber)) *
            (((‖A‖ + ‖u‖ * ‖v‖) * ‖A⁻¹‖ * ‖b‖) / (‖B‖ * ‖x_hat‖ + ‖b‖)) +
          (8 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 12 + c_s * (9 * (n : ℝ) + 12)) *
            ((‖A‖ + ‖u‖ * ‖v‖) *
              (‖x_hat‖ + ‖A⁻¹‖ * ‖b‖ / (1 - 2 * c_s * epsM * A.l2CondNumber)) /
              (‖B‖ * ‖x_hat‖ + ‖b‖)) * epsM ^ 2 := by
  have hκ : 1 ≤ A.l2CondNumber := Matrix.one_le_l2CondNumber hA
  have hsmall : c_s * epsM * A.l2CondNumber < 1 := by
    linarith [show 0 ≤ c_s * epsM * A.l2CondNumber by positivity]
  have hy_bs : IsNormwiseBackwardStableSolve A b y_hat c_s epsM := by
    rw [isSMFloatOutput_iff] at hsm; exact hsm.1
  have hy1 := norm_le_of_isNormwiseBackwardStableSolve hA hsmall hy_bs
  have hfrac : (1 + c_s * epsM) / (1 - c_s * epsM * A.l2CondNumber) ≤
      1 / (1 - 2 * c_s * epsM * A.l2CondNumber) := by
    rw [div_le_div_iff₀ (sub_pos.mpr hsmall) (sub_pos.mpr hcond), ← sub_nonneg]
    rw [show 1 * (1 - c_s * epsM * A.l2CondNumber) -
          (1 + c_s * epsM) * (1 - 2 * c_s * epsM * A.l2CondNumber) =
        c_s * epsM * (A.l2CondNumber - 1) + 2 * (c_s * epsM) ^ 2 * A.l2CondNumber by ring]
    exact add_nonneg (mul_nonneg (mul_nonneg hc_s heps0) (sub_nonneg.mpr hκ)) (by positivity)
  have hy : ‖y_hat‖ ≤ ‖A⁻¹‖ * ‖b‖ / (1 - 2 * c_s * epsM * A.l2CondNumber) := by
    have hmul := mul_le_mul_of_nonneg_right hfrac (show 0 ≤ ‖A⁻¹‖ * ‖b‖ by positivity)
    linarith [show (1 + c_s * epsM) * ‖A⁻¹‖ * ‖b‖ / (1 - c_s * epsM * A.l2CondNumber) =
        (1 + c_s * epsM) / (1 - c_s * epsM * A.l2CondNumber) * (‖A⁻¹‖ * ‖b‖) by ring,
      show ‖A⁻¹‖ * ‖b‖ / (1 - 2 * c_s * epsM * A.l2CondNumber) =
        1 / (1 - 2 * c_s * epsM * A.l2CondNumber) * (‖A⁻¹‖ * ‖b‖) by ring]
  exact ⟨sm_residual_cond_quad hc_s heps0 heps2 hn_eps2 hy hβ hsm,
    sm_backwardError_cond_quad hc_s heps0 heps2 hn_eps2 hy hβ hsm⟩

/-- **Corollary 2.3 (asymptotic condition-number residual bound, `newResBnd:eq`)**: for
`[NeZero n]` and nonsingular $A, B = A + u v^T$, the excess of the SM residual above
`(newResBnd:eq)` with $c_1 = 2 c_s$ is $O(\varepsilon^2)$ as $\varepsilon \to 0^+$. -/
theorem sm_residual_selfContained_isBigO [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) {u v b : EuclideanSpace ℝ (Fin n)} (hB : IsUnit (rankOnePerturbed A u v))
    {y_hat z_hat x_hat : ℝ → EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat : ℝ → ℝ}
    {c_s : ℝ} (hc_s : 0 ≤ c_s)
    (hsm : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), β_hat ε ≠ 0 ∧
      IsSMFloatOutput A u v b (y_hat ε) (z_hat ε) (x_hat ε)
        (α_hat ε) (β_hat ε) (θ_hat ε) c_s ε) :
    (fun ε ↦ max 0 (‖(rankOnePerturbed A u v).linearResidual b (x_hat ε)‖ -
      (ε * ((n : ℝ) + 2 + c_s) * (‖A‖ + ‖u‖ * ‖v‖) * ‖x_hat ε‖ + ε * c_s * ‖b‖ +
        ε * ((2 * (n : ℝ) + 3 + 2 * c_s) / (1 - 2 * c_s * ε * A.l2CondNumber)) *
          (‖A‖ + ‖u‖ * ‖v‖) * (‖A⁻¹‖ * ‖b‖)))) =O[𝓝[≥] (0 : ℝ)]
      fun ε ↦ ε ^ 2 := by
  obtain ⟨_, Mx, _, hMx, hbd⟩ := sm_norm_xy_eventually_bounded hA hB hc_s hsm
  refine isBigO_max_zero_sub_of_eventually
    ((8 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 12 + c_s * (9 * (n : ℝ) + 12)) *
      (‖A‖ + ‖u‖ * ‖v‖) * (Mx + 2 * ‖A⁻¹‖ * ‖b‖)) (by positivity) _ _ ?_
  filter_upwards [hsm, hbd] with ε ⟨hβ, hs⟩ ⟨h0, heps2, hn_eps2, hcond, _, hx_le⟩
  have hr := (sm_residual_and_backwardError_selfContained_quad hA hc_s h0 heps2 hn_eps2
    (by linarith) hβ hs).1
  have hdiv2 : ‖A⁻¹‖ * ‖b‖ / (1 - 2 * c_s * ε * A.l2CondNumber) ≤ 2 * ‖A⁻¹‖ * ‖b‖ := by
    have := div_one_sub_le_two_mul (show 0 ≤ ‖A⁻¹‖ * ‖b‖ by positivity) hcond; linarith
  have hrem := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hx_le hdiv2)
    (show 0 ≤ (8 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 12 + c_s * (9 * (n : ℝ) + 12)) *
      (‖A‖ + ‖u‖ * ‖v‖) by positivity)) (sq_nonneg ε)
  linarith

/-- **Corollary 2.3 (asymptotic condition-number backward error bound, `newBackErrBnd:eq`)**: for
`[NeZero n]` and nonsingular $A, B = A + u v^T$, the excess of
`B.normwiseBackwardError b (x_hat ε) ‖B‖ ‖b‖` above `(newBackErrBnd:eq)` with $c_1 = 2 c_s$ is
$O(\varepsilon^2)$ as $\varepsilon \to 0^+$. -/
theorem sm_backwardError_selfContained_isBigO [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) {u v b : EuclideanSpace ℝ (Fin n)} (hB : IsUnit (rankOnePerturbed A u v))
    {y_hat z_hat x_hat : ℝ → EuclideanSpace ℝ (Fin n)} {α_hat β_hat θ_hat : ℝ → ℝ}
    {c_s : ℝ} (hc_s : 0 ≤ c_s)
    (hsm : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), β_hat ε ≠ 0 ∧
      IsSMFloatOutput A u v b (y_hat ε) (z_hat ε) (x_hat ε)
        (α_hat ε) (β_hat ε) (θ_hat ε) c_s ε) :
    let B := rankOnePerturbed A u v
    (fun ε ↦ max 0 (B.normwiseBackwardError b (x_hat ε) ‖B‖ ‖b‖ -
      (ε * ((n : ℝ) + 2 + c_s) *
          (((‖A‖ + ‖u‖ * ‖v‖) * ‖x_hat ε‖ + ‖b‖) / (‖B‖ * ‖x_hat ε‖ + ‖b‖)) +
        ε * ((2 * (n : ℝ) + 3 + 2 * c_s) / (1 - 2 * c_s * ε * A.l2CondNumber)) *
          (((‖A‖ + ‖u‖ * ‖v‖) * ‖A⁻¹‖ * ‖b‖) / (‖B‖ * ‖x_hat ε‖ + ‖b‖))))) =O[𝓝[≥] (0 : ℝ)]
      fun ε ↦ ε ^ 2 := by
  have hBpos : 0 < ‖rankOnePerturbed A u v‖ := l2_opNorm_pos_of_isUnit hB
  obtain ⟨_, _, _, _, hbd⟩ := sm_norm_xy_eventually_bounded hA hB hc_s hsm
  refine isBigO_max_zero_sub_of_eventually
    ((8 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 12 + c_s * (9 * (n : ℝ) + 12)) *
      (‖A‖ + ‖u‖ * ‖v‖) * (1 / ‖rankOnePerturbed A u v‖ + 2 * ‖A⁻¹‖)) (by positivity) _ _ ?_
  filter_upwards [hsm, hbd] with ε ⟨hβ, hs⟩ ⟨h0, heps2, hn_eps2, hcond, _, _⟩
  have hbe := (sm_residual_and_backwardError_selfContained_quad hA hc_s h0 heps2 hn_eps2
    (by linarith) hβ hs).2
  have h1 : ‖A⁻¹‖ * ‖b‖ / (1 - 2 * c_s * ε * A.l2CondNumber) ≤ (2 * ‖A⁻¹‖) * ‖b‖ := by
    have := div_one_sub_le_two_mul (show 0 ≤ ‖A⁻¹‖ * ‖b‖ by positivity) hcond; linarith
  have hrem_ratio := pert_norm_xy_div_le hBpos (by positivity) h1 (x := x_hat ε)
    (show 0 ≤ ‖A‖ + ‖u‖ * ‖v‖ by positivity)
  have hrem := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrem_ratio
    (show 0 ≤ 8 * (n : ℝ) ^ 2 + 9 * (n : ℝ) + 12 + c_s * (9 * (n : ℝ) + 12) by positivity))
    (sq_nonneg ε)
  linarith

end Corollary23

end Papers.arxiv_2609_12266
