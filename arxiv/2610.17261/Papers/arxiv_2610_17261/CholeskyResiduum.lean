module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Kocvara, "Failure Modes of
   Interior-Point SDP Solvers on Moment--SOS Hierarchies", arXiv:2610.17261,
   https://arxiv.org/abs/2610.17261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.MatrixError
public import Papers.arxiv_2610_17261.ConditioningDiagnostics
public import Papers.arxiv_2610_17261.NumericalSensitivity

import PaperLib.Analysis.Matrix.Cholesky
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Cholesky Inverse Residuum, Higham Backward-Error Bounds, and Diagnostic Witnesses

Formalizes the Cholesky inverse residuum `choleskyInvResiduum`, invertibility and inverse-error
certificates for `ρ < 1`, Higham backward-error bounds for floating-point forward/backward
triangular substitution and Cholesky inversion, conditioning-amplified residuum bounds, and
concrete `Fin 2` diagnostic limitation witnesses (`coap.tex`,
Sections 3.7 and 3.8).

## Main declarations

`choleskyInvResiduum`, `isUnit_of_choleskyInvResiduum_lt_one`,
`l2_opNorm_inv_sub_le_choleskyInvResiduum`, `highamGamma`, `flForwardTriSolve`,
`higham_flForwardTriSolve_backwardError`, `flBackwardTriSolve`,
`higham_flBackwardTriSolve_backwardError`, `flCholeskyInv`,
`mul_sub_one_eq_of_cholesky_backwardError`, `choleskyInvResiduum_le_of_backwardError`,
`choleskyInvResiduum_flCholeskyInv_le`, `choleskyInvResiduum_growth_witness_finTwo`,
`rho_diagnostic_limitation_witness_finTwo`, `primalDualGap_not_accuracy_witness_finTwo`.
-/

@[expose] public section

namespace Papers.arxiv_2610_17261

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Cholesky Inverse Residuum & Higham Backward-Error Bounds -/

section CholeskyResiduumAndHigham
open FloatingPoint

/-- Practical Cholesky inverse residuum diagnostic `ρ = ‖S * SinvComp - 1‖` in `L2Operator`. -/
noncomputable def choleskyInvResiduum {m : ℕ} (S SinvComp : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ‖S * SinvComp - 1‖

/-- Definitional expansion of `Papers.arxiv_2610_17261.choleskyInvResiduum`. -/
theorem choleskyInvResiduum_def {m : ℕ} (S SinvComp : Matrix (Fin m) (Fin m) ℝ) :
    choleskyInvResiduum S SinvComp = ‖S * SinvComp - 1‖ := rfl

/-- `choleskyInvResiduum S SinvComp` is always nonnegative. -/
theorem choleskyInvResiduum_nonneg {m : ℕ} (S SinvComp : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ choleskyInvResiduum S SinvComp := norm_nonneg _

/-- `choleskyInvResiduum S SinvComp = 0` iff `S * SinvComp = 1`. -/
@[simp, grind =] theorem choleskyInvResiduum_eq_zero_iff {m : ℕ}
    (S SinvComp : Matrix (Fin m) (Fin m) ℝ) :
    choleskyInvResiduum S SinvComp = 0 ↔ S * SinvComp = 1 := by
  rw [choleskyInvResiduum_def, norm_eq_zero, sub_eq_zero]

/-- `choleskyInvResiduum 1 1 = 0`. -/
@[simp] theorem choleskyInvResiduum_one_self {m : ℕ} :
    choleskyInvResiduum (1 : Matrix (Fin m) (Fin m) ℝ) 1 = 0 := by simp

/-- For an invertible matrix `S`, `choleskyInvResiduum S S⁻¹ = 0`. -/
theorem choleskyInvResiduum_inv_self {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : IsUnit S) :
    choleskyInvResiduum S S⁻¹ = 0 := by
  rw [choleskyInvResiduum_eq_zero_iff,
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS)]

/-- **Invertibility certification from `ρ < 1`**. -/
theorem isUnit_of_choleskyInvResiduum_lt_one {m : ℕ} {S SinvComp : Matrix (Fin m) (Fin m) ℝ}
    (hρ : choleskyInvResiduum S SinvComp < 1) : IsUnit S ∧ IsUnit SinvComp := by
  have hnorm : ‖(1 : Matrix (Fin m) (Fin m) ℝ) - S * SinvComp‖ < 1 := by
    rw [norm_sub_rev]; exact hρ
  have hdet : IsUnit (S.det * SinvComp.det) := by
    rw [← Matrix.det_mul]; exact (Matrix.isUnit_iff_isUnit_det _).mp
      (by simpa only [sub_sub_cancel] using _root_.isUnit_one_sub_of_norm_lt_one hnorm)
  rw [isUnit_iff_ne_zero, mul_ne_zero_iff] at hdet
  exact ⟨(Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr hdet.1),
    (Matrix.isUnit_iff_isUnit_det SinvComp).mpr (isUnit_iff_ne_zero.mpr hdet.2)⟩

/-- **Inverse-error certification when `ρ < 1`**:
`‖S⁻¹ - SinvComp‖ ≤ ρ * ‖S⁻¹‖` and `‖S⁻¹ - SinvComp‖ ≤ (ρ / (1 - ρ)) * ‖SinvComp‖`. -/
theorem l2_opNorm_inv_sub_le_choleskyInvResiduum {m : ℕ} {S SinvComp : Matrix (Fin m) (Fin m) ℝ}
    (hρ : choleskyInvResiduum S SinvComp < 1) :
    ‖S⁻¹ - SinvComp‖ ≤ choleskyInvResiduum S SinvComp * ‖S⁻¹‖ ∧ ‖S⁻¹ - SinvComp‖ ≤
        (choleskyInvResiduum S SinvComp / (1 - choleskyInvResiduum S SinvComp)) * ‖SinvComp‖ := by
  obtain ⟨hS_unit, -⟩ := isUnit_of_choleskyInvResiduum_lt_one hρ
  have hid : S⁻¹ - SinvComp = S⁻¹ * (1 - S * SinvComp) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS_unit), Matrix.one_mul]
  have hbound1 : ‖S⁻¹ - SinvComp‖ ≤ choleskyInvResiduum S SinvComp * ‖S⁻¹‖ := by
    rw [hid]; exact (Matrix.l2_opNorm_mul _ _).trans
      (by rw [norm_sub_rev, mul_comm, choleskyInvResiduum_def])
  have htri : ‖S⁻¹‖ ≤ ‖SinvComp‖ + ‖S⁻¹ - SinvComp‖ := by
    simpa only [add_sub_cancel] using norm_add_le SinvComp (S⁻¹ - SinvComp)
  have hle : ‖S⁻¹‖ ≤ ‖SinvComp‖ / (1 - choleskyInvResiduum S SinvComp) :=
    (le_div_iff₀ (sub_pos.mpr hρ)).mpr (by linarith)
  exact ⟨hbound1, (hbound1.trans (mul_le_mul_of_nonneg_left hle
    (choleskyInvResiduum_nonneg S SinvComp))).trans_eq (by ring)⟩

/-- Higham's backward-error growth constant `γ(m, u) = (m * u) / (1 - m * u)`. -/
noncomputable def highamGamma (m : ℕ) (u : ℝ) : ℝ := (m : ℝ) * u / (1 - (m : ℝ) * u)

/-- Definitional expansion of `Papers.arxiv_2610_17261.highamGamma`. -/
theorem highamGamma_def (m : ℕ) (u : ℝ) :
    highamGamma m u = (m : ℝ) * u / (1 - (m : ℝ) * u) := rfl

/-- `highamGamma 0 u = 0`. -/
@[simp, grind =] theorem highamGamma_zero (u : ℝ) : highamGamma 0 u = 0 := by simp [highamGamma_def]

/-- `highamGamma m u` is nonnegative when `0 ≤ u` and `(m : ℝ) * u < 1`. -/
theorem highamGamma_nonneg {m : ℕ} {u : ℝ} (hu : 0 ≤ u) (hmu : (m : ℝ) * u < 1) :
    0 ≤ highamGamma m u := div_nonneg (mul_nonneg (Nat.cast_nonneg m) hu) (sub_pos.mpr hmu).le

/-- Monotonicity of `highamGamma k u` in `k` when `0 ≤ u` and `(m : ℝ) * u < 1`. -/
theorem highamGamma_mono_left {k m : ℕ} {u : ℝ} (hkm : k ≤ m) (hu : 0 ≤ u)
    (hmu : (m : ℝ) * u < 1) : highamGamma k u ≤ highamGamma m u := by
  have hk_le_m : (k : ℝ) * u ≤ (m : ℝ) * u := mul_le_mul_of_nonneg_right (by exact_mod_cast hkm) hu
  have hku : (k : ℝ) * u < 1 := hk_le_m.trans_lt hmu
  rw [highamGamma_def, highamGamma_def, div_le_div_iff₀ (sub_pos.mpr hku) (sub_pos.mpr hmu)]
  nlinarith

/-- `(1 + u) ^ k - 1 ≤ highamGamma k u` whenever `0 ≤ u` and `(k : ℝ) * u < 1`. -/
theorem one_add_pow_sub_one_le_highamGamma {k : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hku : (k : ℝ) * u < 1) : (1 + u) ^ k - 1 ≤ highamGamma k u := by
  have hprod : (1 + u) ^ k * (1 - (k : ℝ) * u) ≤ 1 := by
    induction k with
    | zero => simp
    | succ r ih =>
      have hru : (r : ℝ) * u < 1 := by
        have := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ r : (r : ℝ) ≤ r + 1) hu
        push_cast at hku; linarith
      have h1 : (1 + u) * (1 - ((r + 1 : ℕ) : ℝ) * u) ≤ 1 - (r : ℝ) * u := by
        push_cast; nlinarith [sq_nonneg u]
      calc (1 + u) ^ (r + 1) * (1 - ((r + 1 : ℕ) : ℝ) * u)
          = (1 + u) ^ r * ((1 + u) * (1 - ((r + 1 : ℕ) : ℝ) * u)) := by rw [pow_succ]; ring
        _ ≤ (1 + u) ^ r * (1 - (r : ℝ) * u) :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) _)
        _ ≤ 1 := ih hru
  have hden : 0 < 1 - (k : ℝ) * u := sub_pos.mpr hku; rw [highamGamma_def]
  linarith [(le_div_iff₀ hden).mpr hprod, show 1 / (1 - (k : ℝ) * u) - 1 =
    (k : ℝ) * u / (1 - (k : ℝ) * u) by field_simp [hden.ne']; ring]

private lemma abs_inv_mul_pair_sub_one_le {δ₁ δ₂ u : ℝ} (hu : 0 ≤ u) (h2u : 2 * u < 1)
    (h1 : |δ₁| ≤ u) (h2 : |δ₂| ≤ u) : |((1 + δ₁) * (1 + δ₂))⁻¹ - 1| ≤ highamGamma 2 u := by
  obtain ⟨_, _⟩ := abs_le.mp h1; obtain ⟨_, _⟩ := abs_le.mp h2
  have hlo : (1 - u) ^ 2 ≤ (1 + δ₁) * (1 + δ₂) := by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hhi : (1 + δ₁) * (1 + δ₂) ≤ (1 + u) ^ 2 := by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hinv_hi := inv_anti₀ (sq_pos_of_pos (by linarith)) hlo
  have hinv_lo := inv_anti₀ (lt_of_lt_of_le (sq_pos_of_pos (by linarith)) hlo) hhi
  have h12u : 0 < 1 - 2 * u := by linarith
  have hupper : ((1 - u) ^ 2)⁻¹ - 1 ≤ highamGamma 2 u := by
    have hinv := inv_anti₀ h12u (show 1 - 2 * u ≤ (1 - u) ^ 2 by nlinarith [sq_nonneg u])
    rw [highamGamma_def]; linarith [show (1 - 2 * u)⁻¹ - 1 = (2 : ℕ) * u / (1 - (2 : ℕ) * u) by
      push_cast; field_simp [h12u.ne']; ring]
  have hlower : 1 - ((1 + u) ^ 2)⁻¹ ≤ highamGamma 2 u := by
    have h1pu : 0 < (1 + u) ^ 2 := sq_pos_of_pos (by linarith)
    have hcmp : (2 * u + u ^ 2) / (1 + u) ^ 2 ≤ 2 * u / (1 - 2 * u) := by
      rw [div_le_div_iff₀ h1pu h12u]; nlinarith [sq_nonneg u]
    have heq : 1 - ((1 + u) ^ 2)⁻¹ = (2 * u + u ^ 2) / (1 + u) ^ 2 := by
      field_simp [h1pu.ne']; ring
    rw [highamGamma_def]; push_cast; linarith
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

private lemma abs_inv_one_add_sub_one_le {δ u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) (hδ : |δ| ≤ u) :
    |(1 + δ)⁻¹ - 1| ≤ highamGamma 1 u := by
  obtain ⟨_, _⟩ := abs_le.mp hδ; have hpos : 0 < 1 + δ := by linarith
  rw [show (1 + δ)⁻¹ - 1 = -δ / (1 + δ) by field_simp [hpos.ne']; ring,
    abs_div, abs_neg, abs_of_pos hpos, highamGamma_def, Nat.cast_one, one_mul]
  exact div_le_div₀ hu hδ (by linarith) (by linarith)

private lemma exists_backward_flSum {u : ℝ} (hu : 0 ≤ u) :
    ∀ (n : ℕ) (x η : Fin n → ℝ), (∀ i, |η i| ≤ u) →
      ∃ α : Fin n → ℝ, (∀ i, |α i| ≤ (1 + u) ^ (n - 1) - 1) ∧
        flSum x η = ∑ i : Fin n, x i * (1 + α i)
  | 0, _, _, _ => ⟨0, fun i ↦ Fin.elim0 i, by simp⟩
  | 1, x, _, _ => ⟨0, fun i ↦ by simp, by simp⟩
  | k + 2, x, η, hη => by
    obtain ⟨α', hα'_bd, hα'_eq⟩ :=
      exists_backward_flSum hu (k + 1) (Fin.init x) (Fin.init η) fun i ↦ hη i.castSucc
    let e := η (Fin.last (k + 1)); have he : |e| ≤ u := hη (Fin.last (k + 1))
    let α : Fin (k + 2) → ℝ := Fin.snoc (fun i : Fin (k + 1) ↦ (1 + α' i) * (1 + e) - 1) e
    refine ⟨α, fun i ↦ ?_, ?_⟩
    · induction i using Fin.lastCases with
      | last =>
        simp only [α, Fin.snoc_last]
        have hrem := binomQuadRem_nonneg (k + 1) hu; rw [binomQuadRem_def] at hrem
        have hku := le_mul_of_one_le_left hu (by exact_mod_cast Nat.succ_pos k : (1 : ℝ) ≤ k + 1)
        push_cast at hrem; rw [show k + 2 - 1 = k + 1 from rfl]; linarith
      | cast j =>
        simp only [α, Fin.snoc_castSucc]
        have h1α : |α' j| ≤ (1 + u) ^ k - 1 := by simpa using hα'_bd j
        have h1e : |1 + e| ≤ 1 + u := (abs_add_le 1 e).trans (by simp [he])
        rw [show (1 + α' j) * (1 + e) - 1 = α' j * (1 + e) + e by ring,
          show k + 2 - 1 = k + 1 from rfl]
        have hmul : |α' j * (1 + e)| ≤ ((1 + u) ^ k - 1) * (1 + u) := by
          rw [abs_mul]
          exact mul_le_mul h1α h1e (abs_nonneg _) (sub_nonneg.mpr (one_le_pow₀ (by linarith)))
        exact ((abs_add_le _ _).trans (add_le_add hmul he)).trans_eq (by rw [pow_succ]; ring)
    · have hinit : ∑ i : Fin (k + 1), Fin.init x i * (1 + α' i) =
          ∑ i : Fin (k + 1), x i.castSucc * (1 + α' i) := rfl
      rw [flSum_succ_succ, hα'_eq, hinit, add_mul, Finset.sum_mul]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      congr 1; · refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [α, Fin.snoc_castSucc]; ring
      · simp [e, α]

private lemma exists_backward_flDot {n : ℕ} (x y δ η : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hδ : ∀ i, |δ i| ≤ u) (hη : ∀ i, |η i| ≤ u) :
    ∃ θ : Fin n → ℝ, (∀ i, |θ i| ≤ (1 + u) ^ n - 1) ∧
      flDot x y δ η = ∑ i : Fin n, x i * y i * (1 + θ i) := by
  cases n with
  | zero => exact ⟨0, fun i ↦ Fin.elim0 i, by simp⟩
  | succ k =>
    rw [flDot_def]
    obtain ⟨α, hα_bd, hα_eq⟩ :=
      exists_backward_flSum hu (k + 1) (fun i ↦ x i * y i * (1 + δ i)) η hη
    refine ⟨fun i ↦ (1 + δ i) * (1 + α i) - 1, fun i ↦ ?_, ?_⟩
    · have hα_i : |α i| ≤ (1 + u) ^ k - 1 := by simpa using hα_bd i
      have h1α : |1 + α i| ≤ (1 + u) ^ k :=
        (abs_add_le 1 (α i)).trans (by simp only [abs_one]; linarith)
      change |(1 + δ i) * (1 + α i) - 1| ≤ (1 + u) ^ (k + 1) - 1
      rw [show (1 + δ i) * (1 + α i) - 1 = δ i * (1 + α i) + α i by ring]
      have hmul : |δ i * (1 + α i)| ≤ u * (1 + u) ^ k := by
        rw [abs_mul]; exact mul_le_mul (hδ i) h1α (abs_nonneg _) hu
      exact ((abs_add_le _ _).trans (add_le_add hmul hα_i)).trans_eq (by rw [pow_succ]; ring)
    · rw [hα_eq]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Genuine floating-point forward triangular substitution on `L : Matrix (Fin m) (Fin m) ℝ`
solving `L *ᵥ x = b` via `flDot`, `flSub`, and division rounding `1 + δDiv i`. -/
noncomputable def flForwardTriSolve {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (δMul ηAdd : (i : Fin m) → Fin i.1 → ℝ) (δSub δDiv : Fin m → ℝ) (i : Fin m) : ℝ :=
  let s := flDot (fun j : Fin i.1 ↦ L i ⟨j.1, j.isLt.trans i.isLt⟩)
    (fun j : Fin i.1 ↦ flForwardTriSolve L b δMul ηAdd δSub δDiv ⟨j.1, j.isLt.trans i.isLt⟩)
    (δMul i) (ηAdd i)
  ((if i.1 = 0 then b i else flSub (b i) s (δSub i)) / L i i) * (1 + δDiv i)
termination_by i.1
decreasing_by exact j.isLt

/-- Unfolding recurrence for `Papers.arxiv_2610_17261.flForwardTriSolve`. -/
theorem flForwardTriSolve_apply {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (δMul ηAdd : (i : Fin m) → Fin i.1 → ℝ) (δSub δDiv : Fin m → ℝ) (i : Fin m) :
    flForwardTriSolve L b δMul ηAdd δSub δDiv i = ((if i.1 = 0 then b i else flSub (b i)
        (flDot (fun j : Fin i.1 ↦ L i ⟨j.1, j.isLt.trans i.isLt⟩) (fun j : Fin i.1 ↦
            flForwardTriSolve L b δMul ηAdd δSub δDiv ⟨j.1, j.isLt.trans i.isLt⟩)
          (δMul i) (ηAdd i)) (δSub i)) / L i i) * (1 + δDiv i) := by
  conv_lhs => rw [flForwardTriSolve]

/-- Each entry of `flForwardTriSolve` satisfies `FloatingPoint.IsFloatRound u` for the final
division step. -/
theorem flForwardTriSolve_isFloatRound_step {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (δMul ηAdd : (i : Fin m) → Fin i.1 → ℝ) (δSub δDiv : Fin m → ℝ) {u : ℝ}
    (hDiv : ∀ i, |δDiv i| ≤ u) (i : Fin m) :
    IsFloatRound u ((if i.1 = 0 then b i else flSub (b i)
      (flDot (fun j : Fin i.1 ↦ L i ⟨j.1, j.isLt.trans i.isLt⟩)
        (fun j : Fin i.1 ↦ flForwardTriSolve L b δMul ηAdd δSub δDiv ⟨j.1, j.isLt.trans i.isLt⟩)
        (δMul i) (ηAdd i)) (δSub i)) / L i i)
      (flForwardTriSolve L b δMul ηAdd δSub δDiv i) := by
  rw [flForwardTriSolve_apply, isFloatRound_iff]; exact ⟨δDiv i, hDiv i, rfl⟩

private lemma sum_fin_eq_sum_lt_add_diag {m : ℕ} (i : Fin m) (f : Fin m → ℝ)
    (hgt : ∀ j : Fin m, i < j → f j = 0) :
    ∑ j : Fin m, f j = (∑ j : Fin i.1, f ⟨j.1, j.isLt.trans i.isLt⟩) + f i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m ↦ j.1 < i.1)]
  congr 1
  · refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.1, j.isLt.trans i.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩) (fun _ _ ↦ rfl)
  · refine Finset.sum_eq_single i (fun j hj hne ↦ hgt j (lt_of_le_of_ne
      (not_lt.mp (Finset.mem_filter.mp hj).2) hne.symm))
      (fun hni ↦ False.elim (hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_irrefl _⟩)))

/-- **Backward-error bound for floating-point forward triangular substitution**: for a
lower-triangular matrix `L` with nonzero diagonal, `0 ≤ u`, and `m * u < 1`, the computed solution
`xHat = flForwardTriSolve L b δMul ηAdd δSub δDiv` satisfies `(L + ΔL) *ᵥ xHat = b` for some
lower-triangular `ΔL` with `|ΔL i j| ≤ highamGamma m u * |L i j|`. -/
theorem higham_flForwardTriSolve_backwardError {m : ℕ} {L : Matrix (Fin m) (Fin m) ℝ}
    (hL : L.IsLowerTriangular) (hLdiag : ∀ i, L i i ≠ 0) (b : Fin m → ℝ)
    {δMul ηAdd : (i : Fin m) → Fin i.1 → ℝ} {δSub δDiv : Fin m → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hmu : (m : ℝ) * u < 1) (hMul : ∀ i j, |δMul i j| ≤ u) (hAdd : ∀ i j, |ηAdd i j| ≤ u)
    (hSub : ∀ i, |δSub i| ≤ u) (hDiv : ∀ i, |δDiv i| ≤ u) :
    ∃ ΔL : Matrix (Fin m) (Fin m) ℝ, ΔL.IsLowerTriangular ∧
      (∀ i j, |ΔL i j| ≤ highamGamma m u * |L i j|) ∧
      (L + ΔL) *ᵥ flForwardTriSolve L b δMul ηAdd δSub δDiv = b := by
  classical
  let xHat := flForwardTriSolve L b δMul ηAdd δSub δDiv
  have hrow : ∀ i : Fin m, ∃ row : Fin m → ℝ, (∀ j, i < j → row j = 0) ∧
      (∀ j, |row j| ≤ highamGamma m u * |L i j|) ∧
      ∑ j : Fin m, (L i j + row j) * xHat j = b i := by
    intro i
    obtain ⟨θ, hθ_bd, hθ_eq⟩ := exists_backward_flDot
      (fun j : Fin i.1 ↦ L i ⟨j.1, j.isLt.trans i.isLt⟩)
      (fun j : Fin i.1 ↦ xHat ⟨j.1, j.isLt.trans i.isLt⟩) (δMul i) (ηAdd i) hu (hMul i) (hAdd i)
    let df := if i.1 = 0 then (1 + δDiv i)⁻¹ - 1 else ((1 + δSub i) * (1 + δDiv i))⁻¹ - 1
    let row : Fin m → ℝ := fun j ↦
      if hj : j.1 < i.1 then L i j * θ ⟨j.1, hj⟩ else if j = i then L i i * df else 0
    have hrow_gt : ∀ j, i < j → row j = 0 := fun j hij ↦ by
      have hnot : ¬ j.1 < i.1 := not_lt.mpr hij.le; have hne : j ≠ i := ne_of_gt hij
      simp only [row, hnot, ↓reduceDIte, hne, ↓reduceIte]
    have h1u : u < 1 := by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Fin.pos i : (1 : ℝ) ≤ m) hu).trans_lt hmu
    have hdf_bd : |df| ≤ highamGamma m u := by
      by_cases hi0 : i.1 = 0
      · simp only [df, hi0, ↓reduceIte]
        exact (abs_inv_one_add_sub_one_le hu h1u (hDiv i)).trans
          (highamGamma_mono_left (Fin.pos i) hu hmu)
      · simp only [df, hi0, ↓reduceIte]; have hm2 : 2 ≤ m := by have := i.isLt; omega
        have h2u : 2 * u < 1 := by
          have := (mul_le_mul_of_nonneg_right
            (by exact_mod_cast hm2 : ((2 : ℕ) : ℝ) ≤ m) hu).trans_lt hmu
          norm_num at this; exact this
        exact (abs_inv_mul_pair_sub_one_le hu h2u (hSub i) (hDiv i)).trans
          (highamGamma_mono_left hm2 hu hmu)
    refine ⟨row, hrow_gt, fun j ↦ ?_, ?_⟩
    · dsimp only [row]; split_ifs with hj hji
      · rw [abs_mul]; have hiu : (i.1 : ℝ) * u < 1 :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le : (i.1 : ℝ) ≤ m) hu).trans_lt hmu
        exact (mul_le_mul_of_nonneg_left ((hθ_bd ⟨j.1, hj⟩).trans
          ((one_add_pow_sub_one_le_highamGamma hu hiu).trans
            (highamGamma_mono_left i.isLt.le hu hmu)))
          (abs_nonneg (L i j))).trans_eq (mul_comm _ _)
      · rw [hji, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hdf_bd (abs_nonneg (L i i))
      · rw [abs_zero]; exact mul_nonneg (highamGamma_nonneg hu hmu) (abs_nonneg _)
    · rw [sum_fin_eq_sum_lt_add_diag i (fun j ↦ (L i j + row j) * xHat j) fun j hj ↦ by
        rw [hrow_gt j hj, hL hj, add_zero, zero_mul]]
      rw [show ∑ j : Fin i.1, (L i ⟨j.1, j.isLt.trans i.isLt⟩ +
            row ⟨j.1, j.isLt.trans i.isLt⟩) * xHat ⟨j.1, j.isLt.trans i.isLt⟩ =
          flDot (fun j : Fin i.1 ↦ L i ⟨j.1, j.isLt.trans i.isLt⟩)
            (fun j : Fin i.1 ↦ xHat ⟨j.1, j.isLt.trans i.isLt⟩) (δMul i) (ηAdd i) from by
          rw [hθ_eq]; exact Finset.sum_congr rfl fun j _ ↦ by
            simp only [row, j.isLt, ↓reduceDIte]; ring,
        show row i = L i i * df by simp only [row, lt_irrefl, ↓reduceDIte, ↓reduceIte],
        show xHat i = flForwardTriSolve L b δMul ηAdd δSub δDiv i from rfl,
        flForwardTriSolve_apply]
      have h1d : 1 + δDiv i ≠ 0 := by linarith [(abs_le.mp (hDiv i)).1]
      by_cases hi0 : i.1 = 0
      · have hdot0 : flDot (fun j : Fin i.1 ↦ L i ⟨j.1, j.isLt.trans i.isLt⟩)
            (fun j : Fin i.1 ↦ xHat ⟨j.1, j.isLt.trans i.isLt⟩) (δMul i) (ηAdd i) = 0 := by
          have h0 : ∀ (x y δ η : Fin i.1 → ℝ), flDot x y δ η = 0 := by
            intro x y δ η; revert x y δ η; rw [hi0]; exact fun _ _ _ _ ↦ flDot_zero _ _ _ _
          exact h0 _ _ _ _
        simp only [hi0, ↓reduceIte, df, hdot0, zero_add]; field_simp [hLdiag i, h1d]; ring
      · have h1s : 1 + δSub i ≠ 0 := by linarith [(abs_le.mp (hSub i)).1]
        simp only [hi0, ↓reduceIte, df, flSub_def]; field_simp [hLdiag i, h1s, h1d]; ring
  exact ⟨Matrix.of fun i j ↦ (hrow i).choose j, fun i j hij ↦ (hrow i).choose_spec.1 j hij,
    fun i j ↦ (hrow i).choose_spec.2.1 j, funext fun i ↦ (hrow i).choose_spec.2.2⟩

/-- With zero rounding perturbations, `flForwardTriSolve` solves `L *ᵥ x = b` exactly. -/
theorem flForwardTriSolve_zero_pert {m : ℕ} {L : Matrix (Fin m) (Fin m) ℝ}
    (hL : L.IsLowerTriangular) (hLdiag : ∀ i, L i i ≠ 0) (b : Fin m → ℝ) :
    L *ᵥ flForwardTriSolve L b 0 0 0 0 = b := by
  obtain ⟨ΔL, -, hbd, heq⟩ := higham_flForwardTriSolve_backwardError hL hLdiag b
    (δMul := 0) (ηAdd := 0) (δSub := 0) (δDiv := 0) (u := 0) le_rfl (by norm_num)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
  simpa [show ΔL = 0 from Matrix.ext fun i j ↦ abs_eq_zero.mp (le_antisymm
    (by simpa [highamGamma_def] using hbd i j) (abs_nonneg _))] using heq

/-- Genuine floating-point backward triangular substitution on `U : Matrix (Fin m) (Fin m) ℝ`
solving `U *ᵥ x = b`, via order-reversed forward triangular substitution (`Fin.rev`). -/
noncomputable def flBackwardTriSolve {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (δMul ηAdd : (i : Fin m) → Fin i.1 → ℝ) (δSub δDiv : Fin m → ℝ) : Fin m → ℝ :=
  flForwardTriSolve (U.submatrix Fin.rev Fin.rev) (b ∘ Fin.rev) δMul ηAdd δSub δDiv ∘ Fin.rev

/-- Definitional expansion of `Papers.arxiv_2610_17261.flBackwardTriSolve`. -/
theorem flBackwardTriSolve_def {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (δMul ηAdd : (i : Fin m) → Fin i.1 → ℝ) (δSub δDiv : Fin m → ℝ) :
    flBackwardTriSolve U b δMul ηAdd δSub δDiv = flForwardTriSolve
      (U.submatrix Fin.rev Fin.rev) (b ∘ Fin.rev) δMul ηAdd δSub δDiv ∘ Fin.rev := rfl

/-- Entrywise evaluation of `Papers.arxiv_2610_17261.flBackwardTriSolve`. -/
@[simp, grind =] theorem flBackwardTriSolve_apply {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m → ℝ) (δMul ηAdd : (i : Fin m) → Fin i.1 → ℝ) (δSub δDiv : Fin m → ℝ) (i : Fin m) :
    flBackwardTriSolve U b δMul ηAdd δSub δDiv i = flForwardTriSolve
      (U.submatrix Fin.rev Fin.rev) (b ∘ Fin.rev) δMul ηAdd δSub δDiv (Fin.rev i) := rfl

private lemma submatrix_rev_mulVec_comp_rev {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) (i : Fin m) :
    (M *ᵥ (y ∘ Fin.rev)) i = (M.submatrix Fin.rev Fin.rev *ᵥ y) (Fin.rev i) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply, Fin.rev_rev]
  exact (Equiv.sum_comp Fin.revPerm fun j ↦ M i j * y (Fin.rev j)).symm.trans
    (Finset.sum_congr rfl fun j _ ↦ by simp)

/-- **Backward-error bound for floating-point backward triangular substitution**. -/
theorem higham_flBackwardTriSolve_backwardError {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U.IsUpperTriangular) (hUdiag : ∀ i, U i i ≠ 0) (b : Fin m → ℝ)
    {δMul ηAdd : (i : Fin m) → Fin i.1 → ℝ} {δSub δDiv : Fin m → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hmu : (m : ℝ) * u < 1) (hMul : ∀ i j, |δMul i j| ≤ u) (hAdd : ∀ i j, |ηAdd i j| ≤ u)
    (hSub : ∀ i, |δSub i| ≤ u) (hDiv : ∀ i, |δDiv i| ≤ u) :
    ∃ ΔU : Matrix (Fin m) (Fin m) ℝ, ΔU.IsUpperTriangular ∧
      (∀ i j, |ΔU i j| ≤ highamGamma m u * |U i j|) ∧
      (U + ΔU) *ᵥ flBackwardTriSolve U b δMul ηAdd δSub δDiv = b := by
  have hL : (U.submatrix Fin.rev Fin.rev).IsLowerTriangular :=
    fun i j hij ↦ hU (Fin.rev_lt_rev.mpr hij)
  obtain ⟨ΔL, hΔL_tri, hΔL_bd, hΔL_eq⟩ := higham_flForwardTriSolve_backwardError hL
    (fun i ↦ hUdiag (Fin.rev i)) (b ∘ Fin.rev) hu hmu hMul hAdd hSub hDiv
  refine ⟨ΔL.submatrix Fin.rev Fin.rev, fun i j hij ↦ hΔL_tri (Fin.rev_lt_rev.mpr hij),
    fun i j ↦ by simpa using hΔL_bd (Fin.rev i) (Fin.rev j), funext fun i ↦ ?_⟩
  rw [flBackwardTriSolve_def, submatrix_rev_mulVec_comp_rev,
    show (U + ΔL.submatrix Fin.rev Fin.rev).submatrix Fin.rev Fin.rev =
      U.submatrix Fin.rev Fin.rev + ΔL from by ext r c; simp]
  simpa using congrFun hΔL_eq (Fin.rev i)

/-- With zero rounding perturbations, `flBackwardTriSolve` solves `U *ᵥ x = b` exactly. -/
theorem flBackwardTriSolve_zero_pert {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U.IsUpperTriangular) (hUdiag : ∀ i, U i i ≠ 0) (b : Fin m → ℝ) :
    U *ᵥ flBackwardTriSolve U b 0 0 0 0 = b := by
  obtain ⟨ΔU, -, hbd, heq⟩ := higham_flBackwardTriSolve_backwardError hU hUdiag b
    (δMul := 0) (ηAdd := 0) (δSub := 0) (δDiv := 0) (u := 0) le_rfl (by norm_num)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
  have h0 : ΔU = 0 := Matrix.ext fun i j ↦ abs_eq_zero.mp (le_antisymm
    (by simpa [highamGamma_def] using hbd i j) (abs_nonneg _))
  simpa [h0] using heq

/-- Column-by-column floating-point Cholesky inverse `SinvComp` via `flForwardTriSolve` and
`flBackwardTriSolve`. -/
noncomputable def flCholeskyInv {m : ℕ} (Lhat : Matrix (Fin m) (Fin m) ℝ)
    (δMul₁ ηAdd₁ : Fin m → (i : Fin m) → Fin i.1 → ℝ) (δSub₁ δDiv₁ : Fin m → Fin m → ℝ)
    (δMul₂ ηAdd₂ : Fin m → (i : Fin m) → Fin i.1 → ℝ) (δSub₂ δDiv₂ : Fin m → Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  let Y : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦
    flForwardTriSolve Lhat (fun r ↦ (1 : Matrix (Fin m) (Fin m) ℝ) r j)
      (δMul₁ j) (ηAdd₁ j) (δSub₁ j) (δDiv₁ j) i
  Matrix.of fun i j ↦
    flBackwardTriSolve Lhatᵀ (fun r ↦ Y r j) (δMul₂ j) (ηAdd₂ j) (δSub₂ j) (δDiv₂ j) i

/-- Definitional expansion of `Papers.arxiv_2610_17261.flCholeskyInv`. -/
theorem flCholeskyInv_def {m : ℕ} (Lhat : Matrix (Fin m) (Fin m) ℝ)
    (δMul₁ ηAdd₁ : Fin m → (i : Fin m) → Fin i.1 → ℝ) (δSub₁ δDiv₁ : Fin m → Fin m → ℝ)
    (δMul₂ ηAdd₂ : Fin m → (i : Fin m) → Fin i.1 → ℝ) (δSub₂ δDiv₂ : Fin m → Fin m → ℝ) :
    flCholeskyInv Lhat δMul₁ ηAdd₁ δSub₁ δDiv₁ δMul₂ ηAdd₂ δSub₂ δDiv₂ = Matrix.of fun i j ↦
      flBackwardTriSolve Lhatᵀ (fun r ↦ flForwardTriSolve Lhat
        (fun s ↦ (1 : Matrix (Fin m) (Fin m) ℝ) s j) (δMul₁ j) (ηAdd₁ j) (δSub₁ j) (δDiv₁ j) r)
        (δMul₂ j) (ηAdd₂ j) (δSub₂ j) (δDiv₂ j) i := rfl

/-- Entrywise formula for `Papers.arxiv_2610_17261.flCholeskyInv`. -/
@[simp, grind =] theorem flCholeskyInv_apply {m : ℕ} (Lhat : Matrix (Fin m) (Fin m) ℝ)
    (δMul₁ ηAdd₁ : Fin m → (i : Fin m) → Fin i.1 → ℝ) (δSub₁ δDiv₁ : Fin m → Fin m → ℝ)
    (δMul₂ ηAdd₂ : Fin m → (i : Fin m) → Fin i.1 → ℝ) (δSub₂ δDiv₂ : Fin m → Fin m → ℝ)
    (i j : Fin m) : flCholeskyInv Lhat δMul₁ ηAdd₁ δSub₁ δDiv₁ δMul₂ ηAdd₂ δSub₂ δDiv₂ i j =
      flBackwardTriSolve Lhatᵀ (fun r ↦ flForwardTriSolve Lhat
        (fun s ↦ (1 : Matrix (Fin m) (Fin m) ℝ) s j) (δMul₁ j) (ηAdd₁ j) (δSub₁ j) (δDiv₁ j) r)
        (δMul₂ j) (ηAdd₂ j) (δSub₂ j) (δDiv₂ j) i := rfl

/-- With zero triangular-solve rounding errors, `flCholeskyInv` is an exact right inverse of
`Lhat * Lhatᵀ`. -/
theorem flCholeskyInv_zero_pert {m : ℕ} {Lhat : Matrix (Fin m) (Fin m) ℝ}
    (hL : Lhat.IsLowerTriangular) (hLdiag : ∀ i, Lhat i i ≠ 0) :
    (Lhat * Lhatᵀ) * flCholeskyInv Lhat 0 0 0 0 0 0 0 0 = 1 := by
  let Y : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦
    flForwardTriSolve Lhat (fun r ↦ (1 : Matrix (Fin m) (Fin m) ℝ) r j) 0 0 0 0 i
  rw [Matrix.mul_assoc, show Lhatᵀ * flCholeskyInv Lhat 0 0 0 0 0 0 0 0 = Y from by
      ext i j; exact congrFun (flBackwardTriSolve_zero_pert (fun a b hab ↦ hL hab) hLdiag _) i,
    show Lhat * Y = 1 from by ext i j; exact congrFun (flForwardTriSolve_zero_pert hL hLdiag _) i]

/-- **Exact Cholesky-solve residual identity**. -/
theorem mul_sub_one_eq_of_cholesky_backwardError {m : ℕ}
    {S Lhat ΔS ΔL₁ ΔU₂ Y SinvComp : Matrix (Fin m) (Fin m) ℝ}
    (hChol : Lhat * Lhatᵀ = S + ΔS) (hTri1 : (Lhat + ΔL₁) * Y = 1)
    (hTri2 : (Lhatᵀ + ΔU₂) * SinvComp = Y) :
    S * SinvComp - 1 = -(ΔS + ΔL₁ * Lhatᵀ + Lhat * ΔU₂ + ΔL₁ * ΔU₂) * SinvComp := by
  have h1 : ((Lhat + ΔL₁) * (Lhatᵀ + ΔU₂)) * SinvComp = 1 := by rw [Matrix.mul_assoc, hTri2, hTri1]
  have hfac : (Lhat + ΔL₁) * (Lhatᵀ + ΔU₂) = S + (ΔS + ΔL₁ * Lhatᵀ + Lhat * ΔU₂ + ΔL₁ * ΔU₂) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hChol]; abel
  rw [hfac, Matrix.add_mul] at h1; rw [Matrix.neg_mul]
  calc S * SinvComp - 1 = S * SinvComp - (S * SinvComp +
          (ΔS + ΔL₁ * Lhatᵀ + Lhat * ΔU₂ + ΔL₁ * ΔU₂) * SinvComp) := by rw [h1]
    _ = -((ΔS + ΔL₁ * Lhatᵀ + Lhat * ΔU₂ + ΔL₁ * ΔU₂) * SinvComp) := by abel

private lemma norm_cholesky_backward_comb_le {m : ℕ}
    {S Lhat ΔS ΔL₁ ΔU₂ : Matrix (Fin m) (Fin m) ℝ} {εChol ε₁ ε₂ : ℝ}
    (hChol : Lhat * Lhatᵀ = S + ΔS) (hε1 : 0 ≤ ε₁) (hε2 : 0 ≤ ε₂)
    (hΔS : ‖ΔS‖ ≤ εChol * ‖S‖) (hΔL₁ : ‖ΔL₁‖ ≤ ε₁ * ‖Lhat‖) (hΔU₂ : ‖ΔU₂‖ ≤ ε₂ * ‖Lhatᵀ‖) :
    ‖ΔS + ΔL₁ * Lhatᵀ + Lhat * ΔU₂ + ΔL₁ * ΔU₂‖ ≤
      (εChol + (ε₁ + ε₂ + ε₁ * ε₂) * (1 + εChol)) * ‖S‖ := by
  have hLhat_sq : ‖Lhat‖ ^ 2 ≤ (1 + εChol) * ‖S‖ := by
    have h0 := Matrix.l2_opNorm_transpose_mul_self Lhatᵀ
    rw [Matrix.transpose_transpose, Matrix.l2_opNorm_transpose, hChol] at h0; rw [← h0]
    exact (norm_add_le _ _).trans (by linarith)
  have hLt : ‖Lhatᵀ‖ = ‖Lhat‖ := Matrix.l2_opNorm_transpose Lhat
  have hT1 : ‖ΔL₁ * Lhatᵀ‖ ≤ ε₁ * (1 + εChol) * ‖S‖ := by
    have h1 := (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul hΔL₁ hLt.le (norm_nonneg _) (by positivity))
    nlinarith [mul_le_mul_of_nonneg_left hLhat_sq hε1]
  have hT2 : ‖Lhat * ΔU₂‖ ≤ ε₂ * (1 + εChol) * ‖S‖ := by
    have h2 := (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_left (hLt ▸ hΔU₂) (norm_nonneg Lhat))
    nlinarith [mul_le_mul_of_nonneg_left hLhat_sq hε2]
  have hT3 : ‖ΔL₁ * ΔU₂‖ ≤ (ε₁ * ε₂) * (1 + εChol) * ‖S‖ := by
    have h3 := (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul hΔL₁ (hLt ▸ hΔU₂) (norm_nonneg _) (by positivity))
    nlinarith [mul_le_mul_of_nonneg_left hLhat_sq (mul_nonneg hε1 hε2)]
  calc ‖ΔS + ΔL₁ * Lhatᵀ + Lhat * ΔU₂ + ΔL₁ * ΔU₂‖
      ≤ (‖ΔS‖ + ‖ΔL₁ * Lhatᵀ‖ + ‖Lhat * ΔU₂‖) + ‖ΔL₁ * ΔU₂‖ := (norm_add_le _ _).trans
          (by gcongr; exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _))
    _ ≤ (εChol + (ε₁ + ε₂ + ε₁ * ε₂) * (1 + εChol)) * ‖S‖ := by linarith

private lemma choleskyInvResiduum_le_of_norm_mul_sub_one_le {m : ℕ}
    {S SinvComp : Matrix (Fin m) (Fin m) ℝ} {E : ℝ} (hS : IsUnit S) (hE : 0 ≤ E)
    (hres : ‖S * SinvComp - 1‖ ≤ E * ‖SinvComp‖) (hsmall : (E / ‖S‖) * S.l2CondNumber < 1) :
    choleskyInvResiduum S SinvComp ≤
      ((E / ‖S‖) * S.l2CondNumber) / (1 - (E / ‖S‖) * S.l2CondNumber) := by
  by_cases hm : m = 0
  · subst hm; rw [choleskyInvResiduum_def, show S * SinvComp - 1 = 0 from Subsingleton.elim _ _,
      norm_zero, show S = 0 from Subsingleton.elim _ _, Matrix.l2CondNumber_zero]; simp
  · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)
    have hS_pos : 0 < ‖S‖ := by
      have h1 := Matrix.one_le_l2CondNumber hS; rw [Matrix.l2CondNumber_def] at h1
      by_contra! hle; rw [le_antisymm hle (norm_nonneg _), zero_mul] at h1; linarith
    have hES_eq : (E / ‖S‖) * S.l2CondNumber = E * ‖S⁻¹‖ := by
      rw [Matrix.l2CondNumber_def]; field_simp [hS_pos.ne']
    rw [hES_eq] at hsmall ⊢
    have hdecomp : SinvComp = S⁻¹ + S⁻¹ * (S * SinvComp - 1) := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS), Matrix.one_mul]; abel
    have hSinv_div : ‖SinvComp‖ ≤ ‖S⁻¹‖ / (1 - E * ‖S⁻¹‖) := by
      have h1 : ‖SinvComp‖ ≤ ‖S⁻¹‖ + ‖S⁻¹‖ * ‖S * SinvComp - 1‖ :=
        (congrArg norm hdecomp).trans_le ((norm_add_le _ _).trans
          (by gcongr; exact Matrix.l2_opNorm_mul _ _))
      have h2 := mul_le_mul_of_nonneg_left hres (norm_nonneg S⁻¹)
      rw [le_div_iff₀ (sub_pos.mpr hsmall)]; linarith
    rw [choleskyInvResiduum_def]
    exact (hres.trans (mul_le_mul_of_nonneg_left hSinv_div hE)).trans_eq (by ring)

/-- **Conditioning-amplified Cholesky-solve residual bound (matrix backward-error form)**. -/
theorem choleskyInvResiduum_le_of_backwardError {m : ℕ}
    {S Lhat ΔS ΔL₁ ΔU₂ Y SinvComp : Matrix (Fin m) (Fin m) ℝ} {εChol ε₁ ε₂ : ℝ}
    (hS : IsUnit S) (hChol : Lhat * Lhatᵀ = S + ΔS) (hTri1 : (Lhat + ΔL₁) * Y = 1)
    (hTri2 : (Lhatᵀ + ΔU₂) * SinvComp = Y) (hεC : 0 ≤ εChol) (hε1 : 0 ≤ ε₁) (hε2 : 0 ≤ ε₂)
    (hΔS : ‖ΔS‖ ≤ εChol * ‖S‖) (hΔL₁ : ‖ΔL₁‖ ≤ ε₁ * ‖Lhat‖) (hΔU₂ : ‖ΔU₂‖ ≤ ε₂ * ‖Lhatᵀ‖)
    (hsmall : ((εChol + (ε₁ + ε₂ + ε₁ * ε₂) * (1 + εChol)) * ‖S‖ / ‖S‖) * S.l2CondNumber < 1) :
    let E := (εChol + (ε₁ + ε₂ + ε₁ * ε₂) * (1 + εChol)) * ‖S‖
    ‖ΔS + ΔL₁ * Lhatᵀ + Lhat * ΔU₂ + ΔL₁ * ΔU₂‖ ≤ E ∧ choleskyInvResiduum S SinvComp ≤
        ((E / ‖S‖) * S.l2CondNumber) / (1 - (E / ‖S‖) * S.l2CondNumber) := by
  intro E; have hTot := norm_cholesky_backward_comb_le hChol hε1 hε2 hΔS hΔL₁ hΔU₂
  have hres : ‖S * SinvComp - 1‖ ≤ E * ‖SinvComp‖ := by
    rw [mul_sub_one_eq_of_cholesky_backwardError hChol hTri1 hTri2, Matrix.neg_mul, norm_neg]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hTot (norm_nonneg _))
  exact ⟨hTot, choleskyInvResiduum_le_of_norm_mul_sub_one_le hS
    (by dsimp [E]; positivity) hres hsmall⟩

private lemma l2_opNorm_le_sqrt_card_mul_of_entryAbs_le {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i j, |A i j| ≤ c * |B i j|) : ‖A‖ ≤ c * Real.sqrt m * ‖B‖ := by
  have h1 : ‖A‖ ≤ Real.sqrt (∑ i : Fin m, ∑ j : Fin m, A i j ^ 2) := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]; exact Matrix.norm_toEuclideanCLM_real_le_sqrt_sum_sq A
  have h2 : ∑ i : Fin m, ∑ j : Fin m, A i j ^ 2 ≤ c ^ 2 * ∑ i : Fin m, ∑ j : Fin m, B i j ^ 2 := by
    calc ∑ i : Fin m, ∑ j : Fin m, A i j ^ 2 ≤ ∑ i : Fin m, ∑ j : Fin m, (c * |B i j|) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [← sq_abs (A i j)]; exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
      _ = c ^ 2 * ∑ i : Fin m, ∑ j : Fin m, B i j ^ 2 := by
          simp_rw [mul_pow, sq_abs, ← Finset.mul_sum]
  have h3 : Real.sqrt (∑ i : Fin m, ∑ j : Fin m, B i j ^ 2) ≤ Real.sqrt m * ‖B‖ := by
    simpa only [Fintype.card_fin, Matrix.l2_opNorm_toEuclideanCLM] using
      Matrix.sqrt_sum_sq_le_sqrt_card_mul_norm_toEuclideanCLM B
  exact ((h1.trans (Real.sqrt_le_sqrt h2)).trans_eq (by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc])).trans
    ((mul_le_mul_of_nonneg_left h3 hc).trans_eq (by ring))

/-- **End-to-end Higham Cholesky-solve residual bound** for `SinvComp = flCholeskyInv Lhat ...`. -/
theorem choleskyInvResiduum_flCholeskyInv_le {m : ℕ} {S Lhat ΔS : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosDef) (hL_tri : Lhat.IsLowerTriangular) (hL_diag : ∀ i, Lhat i i ≠ 0)
    (hChol : Lhat * Lhatᵀ = S + ΔS) {εChol u : ℝ} (hεC : 0 ≤ εChol)
    (hΔS : ‖ΔS‖ ≤ εChol * ‖S‖) (hu : 0 ≤ u) (hmu : (m : ℝ) * u < 1)
    {δMul₁ ηAdd₁ : Fin m → (i : Fin m) → Fin i.1 → ℝ} {δSub₁ δDiv₁ : Fin m → Fin m → ℝ}
    {δMul₂ ηAdd₂ : Fin m → (i : Fin m) → Fin i.1 → ℝ} {δSub₂ δDiv₂ : Fin m → Fin m → ℝ}
    (hMul₁ : ∀ c i j, |δMul₁ c i j| ≤ u) (hAdd₁ : ∀ c i j, |ηAdd₁ c i j| ≤ u)
    (hSub₁ : ∀ c i, |δSub₁ c i| ≤ u) (hDiv₁ : ∀ c i, |δDiv₁ c i| ≤ u)
    (hMul₂ : ∀ c i j, |δMul₂ c i j| ≤ u) (hAdd₂ : ∀ c i j, |ηAdd₂ c i j| ≤ u)
    (hSub₂ : ∀ c i, |δSub₂ c i| ≤ u) (hDiv₂ : ∀ c i, |δDiv₂ c i| ≤ u)
    (hsmall : (Real.sqrt m * (εChol + (2 * Real.sqrt m * highamGamma m u +
        (m : ℝ) * highamGamma m u ^ 2) * (1 + εChol)) * ‖S‖ / ‖S‖) * S.l2CondNumber < 1) :
    let SinvComp := flCholeskyInv Lhat δMul₁ ηAdd₁ δSub₁ δDiv₁ δMul₂ ηAdd₂ δSub₂ δDiv₂
    let E := Real.sqrt m * (εChol + (2 * Real.sqrt m * highamGamma m u +
      (m : ℝ) * highamGamma m u ^ 2) * (1 + εChol)) * ‖S‖
    choleskyInvResiduum S SinvComp ≤
      ((E / ‖S‖) * S.l2CondNumber) / (1 - (E / ‖S‖) * S.l2CondNumber) := by
  intro SinvComp E
  let Y : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦
    flForwardTriSolve Lhat (fun r ↦ (1 : Matrix (Fin m) (Fin m) ℝ) r j)
      (δMul₁ j) (ηAdd₁ j) (δSub₁ j) (δDiv₁ j) i
  let γ := highamGamma m u
  let Ecol := (εChol + (2 * Real.sqrt m * γ + (m : ℝ) * γ ^ 2) * (1 + εChol)) * ‖S‖
  have hγ_nn : 0 ≤ γ := highamGamma_nonneg hu hmu
  have hU_tri : Lhatᵀ.IsUpperTriangular := fun a b hab ↦ hL_tri hab
  have hcol_bd : ∀ c : Fin m, ‖WithLp.toLp 2 (fun i ↦ (S * SinvComp - 1) i c)‖ ≤
      Ecol * ‖WithLp.toLp 2 (fun i ↦ SinvComp i c)‖ := by
    intro c
    obtain ⟨ΔL₁, -, hΔL₁_bd, hTri1⟩ := higham_flForwardTriSolve_backwardError hL_tri hL_diag
      (fun r ↦ (1 : Matrix (Fin m) (Fin m) ℝ) r c) hu hmu (hMul₁ c) (hAdd₁ c) (hSub₁ c) (hDiv₁ c)
    obtain ⟨ΔU₂, -, hΔU₂_bd, hTri2⟩ := higham_flBackwardTriSolve_backwardError hU_tri hL_diag
      (fun r ↦ Y r c) hu hmu (hMul₂ c) (hAdd₂ c) (hSub₂ c) (hDiv₂ c)
    let ΔSc := ΔS + ΔL₁ * Lhatᵀ + Lhat * ΔU₂ + ΔL₁ * ΔU₂
    have hcol_eq : (fun i ↦ (S * SinvComp - 1) i c) = -(ΔSc *ᵥ (fun i ↦ SinvComp i c)) := by
      have h1 : ((Lhat + ΔL₁) * (Lhatᵀ + ΔU₂)) *ᵥ (fun i ↦ SinvComp i c) =
          fun r ↦ (1 : Matrix (Fin m) (Fin m) ℝ) r c := by
        rw [← Matrix.mulVec_mulVec]; exact (congrArg _ hTri2).trans hTri1
      have hfac : (Lhat + ΔL₁) * (Lhatᵀ + ΔU₂) = S + ΔSc := by
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hChol]; dsimp [ΔSc]; abel
      rw [hfac, Matrix.add_mulVec] at h1; ext i; have hi := congrFun h1 i
      change (S * SinvComp) i c - (1 : Matrix (Fin m) (Fin m) ℝ) i c =
        -(ΔSc *ᵥ fun i ↦ SinvComp i c) i
      have hS_col : (S *ᵥ fun i ↦ SinvComp i c) i = (S * SinvComp) i c := rfl
      simp only [Pi.add_apply] at hi; linarith
    have hΔSc_norm : ‖ΔSc‖ ≤ Ecol := by
      have hraw := norm_cholesky_backward_comb_le hChol (by positivity) (by positivity) hΔS
        (l2_opNorm_le_sqrt_card_mul_of_entryAbs_le hγ_nn hΔL₁_bd)
        (l2_opNorm_le_sqrt_card_mul_of_entryAbs_le hγ_nn hΔU₂_bd)
      have hsq : (Real.sqrt m) ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg m)
      exact hraw.trans_eq (by dsimp [Ecol]; linear_combination γ ^ 2 * (1 + εChol) * ‖S‖ * hsq)
    rw [show WithLp.toLp 2 (fun i ↦ (S * SinvComp - 1) i c) =
        -(ΔSc.toEuclideanLin (WithLp.toLp 2 (fun i ↦ SinvComp i c))) from
      WithLp.ofLp_injective 2 hcol_eq, norm_neg]
    exact (Matrix.norm_toEuclideanLin_le ΔSc _).trans
      (mul_le_mul_of_nonneg_right hΔSc_norm (norm_nonneg _))
  have hEcol_nn : 0 ≤ Ecol := by dsimp [Ecol]; positivity
  have hcol_sq : ∀ (M : Matrix (Fin m) (Fin m) ℝ) (c : Fin m),
      ∑ i : Fin m, (M i c) ^ 2 = ‖WithLp.toLp 2 (fun i ↦ M i c)‖ ^ 2 := fun M c ↦ by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
  have hres : ‖S * SinvComp - 1‖ ≤ E * ‖SinvComp‖ := by
    have hop : ‖S * SinvComp - 1‖ ≤ Real.sqrt
        (∑ c : Fin m, ∑ i : Fin m, ((S * SinvComp - 1) i c) ^ 2) := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM, Finset.sum_comm]
      exact Matrix.norm_toEuclideanCLM_real_le_sqrt_sum_sq _
    have hsum1 : ∑ c : Fin m, ∑ i : Fin m, ((S * SinvComp - 1) i c) ^ 2 ≤
        Ecol ^ 2 * ∑ c : Fin m, ∑ i : Fin m, (SinvComp i c) ^ 2 := by
      calc ∑ c : Fin m, ∑ i : Fin m, ((S * SinvComp - 1) i c) ^ 2
          = ∑ c : Fin m, ‖WithLp.toLp 2 (fun i ↦ (S * SinvComp - 1) i c)‖ ^ 2 :=
            Finset.sum_congr rfl fun c _ ↦ hcol_sq _ c
        _ ≤ ∑ c : Fin m, (Ecol * ‖WithLp.toLp 2 (fun i ↦ SinvComp i c)‖) ^ 2 :=
            Finset.sum_le_sum fun c _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcol_bd c) 2
        _ = Ecol ^ 2 * ∑ c : Fin m, ∑ i : Fin m, (SinvComp i c) ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum, ← hcol_sq SinvComp]
    have hsum2 :
        Real.sqrt (∑ c : Fin m, ∑ i : Fin m, (SinvComp i c) ^ 2) ≤ Real.sqrt m * ‖SinvComp‖ := by
      rw [Finset.sum_comm]; simpa only [Fintype.card_fin, Matrix.l2_opNorm_toEuclideanCLM] using
        Matrix.sqrt_sum_sq_le_sqrt_card_mul_norm_toEuclideanCLM SinvComp
    exact ((hop.trans (Real.sqrt_le_sqrt hsum1)).trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hEcol_nn])).trans
      ((mul_le_mul_of_nonneg_left hsum2 hEcol_nn).trans_eq (by dsimp [E, Ecol, γ]; ring))
  exact choleskyInvResiduum_le_of_norm_mul_sub_one_le hS.isUnit
    (by dsimp [E]; positivity) hres hsmall

end CholeskyResiduumAndHigham

/-! ### 2. Concrete `Fin 2` Cholesky & Diagnostic Limitation Witnesses -/

section Witnesses
open Optimization.InteriorPoint

private lemma l2_opNorm_diagonal_finTwo_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖Matrix.diagonal ![a, b]‖ = max a b := by
  rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left ha)).mpr fun i ↦ by
    fin_cases i <;> [simp [Real.norm_eq_abs, abs_of_nonneg ha];
      simp [Real.norm_eq_abs, abs_of_nonneg hb]]) (max_le
    (by simpa [Real.norm_eq_abs, abs_of_nonneg ha] using norm_le_pi_norm ![a, b] 0)
    (by simpa [Real.norm_eq_abs, abs_of_nonneg hb] using norm_le_pi_norm ![a, b] 1))

private lemma diag_inv_finTwo {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.diagonal ![a, b])⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹] := Matrix.inv_eq_right_inv <| by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]

private lemma norm_symmSingle_zero_zero_finTwo :
    ‖Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0‖ = 1 := by
  have hsq : ‖Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0‖ ^ 2 = 1 := by
    rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq, Matrix.SymmFrobenius.toMatrix_symmSingle_self,
      Fin.sum_univ_two, Fin.sum_univ_two]; simp
  nlinarith [norm_nonneg (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0)]

private lemma posPartCond_diag_finTwo {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsHermitian)
    {a b : ℝ} (hdiag : A = Matrix.diagonal ![a, b]) (ha : 0 < a) (hb : b ≤ a)
    (hcut : (10 : ℝ) ^ (-12 : ℤ) * a < b) : posPartCond hA = a / b := by
  subst hdiag
  have hmax : spectralMaxEig hA = a := by
    have h1 := isGreatest_spectrum_spectralMaxEig hA (by decide)
    rw [_root_.spectrum_diagonal] at h1
    exact h1.unique ⟨⟨0, rfl⟩, by rintro _ ⟨i, rfl⟩; fin_cases i <;> [exact le_rfl; exact hb]⟩
  have hXpos : 0 < spectralMaxEig hA := by rw [hmax]; exact ha
  rw [posPartCond_eq_spectralMaxEig_div_inf' hXpos]
  have hspec : b ∈ spectrum ℝ (Matrix.diagonal ![a, b]) := by
    rw [_root_.spectrum_diagonal]; exact ⟨1, rfl⟩
  rw [hA.spectrum_real_eq_range_eigenvalues] at hspec; obtain ⟨i₁, hi₁⟩ := hspec
  have hcut_eq : spectralCutoff hA = (10 : ℝ) ^ (-12 : ℤ) * a := by
    rw [spectralCutoff_def, relCutoffTol_def, hmax]
  rw [show Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ((nonempty_posEigIdx_iff hA).mpr hXpos))
      (fun j : PosEigIdx hA ↦ hA.eigenvalues j.1) = b from le_antisymm
    (Finset.inf'_le (fun j : PosEigIdx hA ↦ hA.eigenvalues j.1) (Finset.mem_univ
      ⟨i₁, by rw [mem_posEigIdx_iff, hcut_eq, hi₁]; exact hcut⟩) |>.trans_eq hi₁)
    (by rw [Finset.le_inf'_iff]; intro j _; have hmem := hA.eigenvalues_mem_spectrum_real j.1
        rw [_root_.spectrum_diagonal] at hmem; obtain ⟨k, hk⟩ := hmem
        fin_cases k <;> rw [← hk] <;> [exact hb; exact le_rfl]), hmax]

/-- **Concrete `Fin 2` Cholesky residuum & floating-point forward-solve witness**: for `k ≥ 1`,
`0 < u`, `2 * u < 1`, `S = diag(k², 1)` (`κ(S) = k²`) gives `ρ = (u * κ(S)) / (1 + u * κ(S))`
certifying `IsUnit S` and `IsUnit SinvComp`, and `flForwardTriSolve` on `L = ![![1, 0], ![k, 1]]`
satisfies `(L + ΔL) *ᵥ xHat = ![1, 0]` with `|ΔL i j| ≤ highamGamma 2 u * |L i j|`, `ΔL ≠ 0`. -/
theorem choleskyInvResiduum_growth_witness_finTwo {k u : ℝ} (hk : 1 ≤ k) (hu : 0 < u)
    (h2u : 2 * u < 1) :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![k ^ 2, 1]
    let Lhat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![k, Real.sqrt (1 + u * k ^ 2)]
    let ΔS : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, u * k ^ 2]
    let SinvComp : Matrix (Fin 2) (Fin 2) ℝ := flCholeskyInv Lhat 0 0 0 0 0 0 0 0
    S.PosDef ∧ S.l2CondNumber = k ^ 2 ∧ Lhat * Lhatᵀ = S + ΔS ∧ ‖ΔS‖ = u * ‖S‖ ∧
      choleskyInvResiduum S SinvComp = (u * S.l2CondNumber) / (1 + u * S.l2CondNumber) ∧
      0 < choleskyInvResiduum S SinvComp ∧ choleskyInvResiduum S SinvComp < 1 ∧
      IsUnit S ∧ IsUnit SinvComp ∧
      (let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![k, 1]]
       let b : Fin 2 → ℝ := ![1, 0]
       let δMul : (i : Fin 2) → Fin i.1 → ℝ := fun _ _ ↦ u
       let δDiv : Fin 2 → ℝ := ![u, 0]
       let xHat := flForwardTriSolve L b δMul 0 0 δDiv
       xHat 0 = 1 + u ∧ xHat 1 = -(k * (1 + u) ^ 2) ∧
         ∃ ΔL : Matrix (Fin 2) (Fin 2) ℝ, ΔL.IsLowerTriangular ∧ ΔL ≠ 0 ∧
           (∀ i j, |ΔL i j| ≤ highamGamma 2 u * |L i j|) ∧ (L + ΔL) *ᵥ xHat = b) := by
  dsimp only
  set S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![k ^ 2, 1]
  set Lhat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![k, Real.sqrt (1 + u * k ^ 2)]
  set ΔS : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, u * k ^ 2]
  set SinvComp : Matrix (Fin 2) (Fin 2) ℝ := flCholeskyInv Lhat 0 0 0 0 0 0 0 0
  have hk_pos : 0 < k := zero_lt_one.trans_le hk
  have h1uk_pos : 0 < 1 + u * k ^ 2 := by positivity
  have hS_norm : ‖S‖ = k ^ 2 := by
    rw [show S = Matrix.diagonal ![k ^ 2, 1] from rfl,
      l2_opNorm_diagonal_finTwo_of_nonneg (sq_nonneg k) zero_le_one]
    exact max_eq_left (by nlinarith)
  have hS_cond : S.l2CondNumber = k ^ 2 := by
    rw [Matrix.l2CondNumber_def, hS_norm, show S = Matrix.diagonal ![k ^ 2, 1] from rfl,
      diag_inv_finTwo (sq_pos_of_pos hk_pos).ne' one_ne_zero, inv_one,
      l2_opNorm_diagonal_finTwo_of_nonneg (by positivity) zero_le_one,
      max_eq_right (inv_le_one_of_one_le₀ (by nlinarith)), mul_one]
  have hSD_eq : S + ΔS = Matrix.diagonal ![k ^ 2, 1 + u * k ^ 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, ΔS]
  have hChol : Lhat * Lhatᵀ = S + ΔS := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, hSD_eq]; congr 1; ext i
    fin_cases i <;> [simp [sq]; exact Real.mul_self_sqrt h1uk_pos.le]
  have hSinvComp_eq : SinvComp = Matrix.diagonal ![(k ^ 2)⁻¹, (1 + u * k ^ 2)⁻¹] := by
    have hLhat_diag : ∀ i : Fin 2, Lhat i i ≠ 0 := fun i ↦ by
      fin_cases i <;> [simpa [Lhat] using hk_pos.ne';
        simpa [Lhat] using (Real.sqrt_pos.mpr h1uk_pos).ne']
    have hSD_pd : (S + ΔS).PosDef := by
      rw [hSD_eq, Matrix.posDef_diagonal_iff]; intro i
      fin_cases i <;> [exact sq_pos_of_pos hk_pos; exact h1uk_pos]
    have hinv : SinvComp = (Lhat * Lhatᵀ)⁻¹ := by
      calc SinvComp = (Lhat * Lhatᵀ)⁻¹ * ((Lhat * Lhatᵀ) * SinvComp) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
              ((Matrix.isUnit_iff_isUnit_det _).mp (hChol ▸ hSD_pd.isUnit)), Matrix.one_mul]
        _ = (Lhat * Lhatᵀ)⁻¹ := by
            rw [flCholeskyInv_zero_pert (Matrix.blockTriangular_diagonal _) hLhat_diag,
              Matrix.mul_one]
    rw [hinv, hChol, hSD_eq, diag_inv_finTwo (sq_pos_of_pos hk_pos).ne' h1uk_pos.ne']
  have hres_diff : S * SinvComp - 1 = Matrix.diagonal ![0, -(u * k ^ 2 / (1 + u * k ^ 2))] := by
    rw [hSinvComp_eq, show S = Matrix.diagonal ![k ^ 2, 1] from rfl, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j
    · suffices k ^ 2 * (k ^ 2)⁻¹ - 1 = 0 by simpa
      rw [mul_inv_cancel₀ (sq_pos_of_pos hk_pos).ne', sub_self]
    · simp
    · simp
    · suffices 1 * (1 + u * k ^ 2)⁻¹ - 1 = -(u * k ^ 2 / (1 + u * k ^ 2)) by simpa
      field_simp [h1uk_pos.ne']; ring
  have hρ_eq :
      choleskyInvResiduum S SinvComp = (u * S.l2CondNumber) / (1 + u * S.l2CondNumber) := by
    rw [choleskyInvResiduum_def, hres_diff, hS_cond, Matrix.l2_opNorm_diagonal]
    have hnn : 0 ≤ u * k ^ 2 / (1 + u * k ^ 2) := by positivity
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hnn).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> [simpa using hnn;
        simp [Real.norm_eq_abs, abs_of_pos hu, abs_of_pos h1uk_pos]]
    · have h1 := norm_le_pi_norm ![0, -(u * k ^ 2 / (1 + u * k ^ 2))] 1
      change |-(u * k ^ 2 / (1 + u * k ^ 2))| ≤ ‖![0, -(u * k ^ 2 / (1 + u * k ^ 2))]‖ at h1
      rwa [abs_neg, abs_of_nonneg hnn] at h1
  have hρ_lt : choleskyInvResiduum S SinvComp < 1 := by
    rw [hρ_eq, hS_cond, div_lt_one (by positivity)]; linarith
  obtain ⟨hS_unit, hSc_unit⟩ := isUnit_of_choleskyInvResiduum_lt_one hρ_lt
  refine ⟨Matrix.posDef_diagonal_iff.mpr fun i ↦ by
      fin_cases i <;> [exact sq_pos_of_pos hk_pos; exact one_pos],
    hS_cond, hChol, ?_, hρ_eq, by rw [hρ_eq, hS_cond]; positivity, hρ_lt, hS_unit, hSc_unit, ?_⟩
  · rw [hS_norm, show ΔS = Matrix.diagonal ![0, u * k ^ 2] from rfl,
      l2_opNorm_diagonal_finTwo_of_nonneg le_rfl (by positivity)]
    exact max_eq_right (by positivity)
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![k, 1]]
  let b : Fin 2 → ℝ := ![1, 0]; let δMul : (i : Fin 2) → Fin i.1 → ℝ := fun _ _ ↦ u
  let δDiv : Fin 2 → ℝ := ![u, 0]; let xHat := flForwardTriSolve L b δMul 0 0 δDiv
  have hx0 : xHat 0 = 1 + u := by
    change flForwardTriSolve L b δMul 0 0 δDiv 0 = 1 + u
    rw [flForwardTriSolve_apply]; simp [L, b, δDiv]
  have hx1 : xHat 1 = -(k * (1 + u) ^ 2) := by
    change flForwardTriSolve L b δMul 0 0 δDiv 1 = -(k * (1 + u) ^ 2)
    rw [flForwardTriSolve_apply]; simp only [Fin.val_one, one_ne_zero, ↓reduceIte,
      FloatingPoint.flDot_def, FloatingPoint.flSum_one, FloatingPoint.flSub_def, Pi.zero_apply,
      L, b, δMul, δDiv]
    norm_num; rw [show flForwardTriSolve (Matrix.of ![![1, 0], ![k, 1]]) ![1, 0]
      (fun _ _ ↦ u) 0 0 ![u, 0] 0 = 1 + u from hx0]; ring
  have hL_tri : L.IsLowerTriangular := fun i j hij ↦ by
    change i < j at hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢; rfl
  obtain ⟨ΔL, hΔL_tri, hΔL_bd, hΔL_eq⟩ := higham_flForwardTriSolve_backwardError hL_tri
    (fun i ↦ by fin_cases i <;> simp [L]) b (δMul := δMul) (ηAdd := 0) (δSub := 0)
    (δDiv := δDiv) hu.le h2u (fun _ _ ↦ by simp [δMul, abs_of_pos hu])
    (fun _ _ ↦ by simpa using hu.le) (fun _ ↦ by simpa using hu.le) fun i ↦ by
      fin_cases i <;> [simp [δDiv, abs_of_pos hu]; simp [δDiv, hu.le]]
  exact ⟨hx0, hx1, ΔL, hΔL_tri, fun h0 ↦ by
    rw [h0, add_zero] at hΔL_eq; have h0' := congrFun hΔL_eq 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, L, b, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, one_mul] at h0'
    linarith [hx0], hΔL_bd, hΔL_eq⟩

/-- **Concrete `Fin 2` diagnostic limitation witness (`tab:roles`)**: `S = I₂` gives `ρ = 0` and
`posPartCond hS = 1`, while `X = diag(10⁵, 10⁻³)` has `posPartCond hX = 10⁸`,
`objAmpFactor B hX (-10⁻²) = 10⁷`, and `(sdpSchurMatrix A 1).l2CondNumber ≥ K²`. -/
theorem rho_diagnostic_limitation_witness_finTwo :
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let SinvComp : Matrix (Fin 2) (Fin 2) ℝ := 1
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(10 : ℝ) ^ (5 : ℕ), (10 : ℝ) ^ (-3 : ℤ)]
    let hS : S.IsHermitian := Matrix.isHermitian_one
    let hX : X.IsHermitian := Matrix.isHermitian_diagonal _
    let B : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
    let fRef : ℝ := -((10 : ℝ) ^ (-2 : ℤ))
    S.PosDef ∧ X.PosDef ∧ choleskyInvResiduum S SinvComp = 0 ∧ posPartCond hS = 1 ∧
      posPartCond hX = (10 : ℝ) ^ (8 : ℕ) ∧ objAmpFactor B hX fRef = (10 : ℝ) ^ (7 : ℕ) ∧
      (∀ K : ℝ, 1 ≤ K → ∃ A : Fin 2 → Matrix.SymmFrobenius (Fin 2),
        LinearIndependent ℝ A ∧ (A 0).toMatrix.l2CondNumber = K ∧
          K ^ 2 ≤ (sdpSchurMatrix A (1 : Matrix (Fin 2) (Fin 2) ℝ)).l2CondNumber) := by
  dsimp only
  set S : Matrix (Fin 2) (Fin 2) ℝ := 1
  set X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(10 : ℝ) ^ (5 : ℕ), (10 : ℝ) ^ (-3 : ℤ)]
  have hS : S.IsHermitian := Matrix.isHermitian_one
  have hX : X.IsHermitian := Matrix.isHermitian_diagonal _
  set B : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  set fRef : ℝ := -((10 : ℝ) ^ (-2 : ℤ))
  have hS_eq : S = Matrix.diagonal ![1, (1 : ℝ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hmaxX : spectralMaxEig hX = (10 : ℝ) ^ (5 : ℕ) := by
    have h1 := isGreatest_spectrum_spectralMaxEig hX (by decide)
    rw [_root_.spectrum_diagonal] at h1
    exact h1.unique ⟨⟨0, rfl⟩, by rintro _ ⟨i, rfl⟩; fin_cases i <;> norm_num⟩
  refine ⟨Matrix.PosDef.one, Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num,
    choleskyInvResiduum_one_self,
    by rw [posPartCond_diag_finTwo hS hS_eq one_pos le_rfl (by norm_num), div_one],
    by rw [posPartCond_diag_finTwo hX rfl (by norm_num) (by norm_num) (by norm_num)]; norm_num,
    by rw [objAmpFactor_def, norm_symmSingle_zero_zero_finTwo, hmaxX]
       norm_num [fRef], fun K hK ↦ ?_⟩
  let A₀ := Matrix.SymmFrobenius.ofIsSymm (Matrix.diagonal ![K, 1]) (Matrix.isSymm_diagonal _)
  let A₁ := Matrix.SymmFrobenius.ofIsSymm (Matrix.diagonal ![0, 1]) (Matrix.isSymm_diagonal _)
  let A : Fin 2 → Matrix.SymmFrobenius (Fin 2) := ![A₀, A₁]
  have hA_li : LinearIndependent ℝ A := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h00 := congrArg (fun M : Matrix.SymmFrobenius (Fin 2) ↦ M.toMatrix 0 0) hc
    have h11 := congrArg (fun M : Matrix.SymmFrobenius (Fin 2) ↦ M.toMatrix 1 1) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      map_zero, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, A, A₀, A₁,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.diagonal_apply_eq] at h00 h11
    have hc0 : c 0 = 0 := (mul_eq_zero.mp (by simpa using h00)).resolve_right (by linarith)
    have hc1 : c 1 = 0 := by linarith
    fin_cases i <;> assumption
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have hA0_cond : (A 0).toMatrix.l2CondNumber = K := by
    rw [Matrix.l2CondNumber_def, show (A 0).toMatrix = Matrix.diagonal ![K, 1] from rfl,
      l2_opNorm_diagonal_finTwo_of_nonneg hK_pos.le zero_le_one,
      diag_inv_finTwo hK_pos.ne' one_ne_zero, inv_one,
      l2_opNorm_diagonal_finTwo_of_nonneg (inv_nonneg.mpr hK_pos.le) zero_le_one,
      max_eq_left hK, max_eq_right (inv_le_one_of_one_le₀ hK), mul_one]
  let M : Matrix (Fin 2) (Fin 2) ℝ := sdpSchurMatrix A (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hM_eq : M = Matrix.of ![![K ^ 2 + 1, 1], ![1, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, sdpSchurMatrix_apply, A, A₀, A₁, Matrix.trace, Fin.sum_univ_two]; ring
  have hMinv_eq :
      M⁻¹ = Matrix.of ![![(K ^ 2)⁻¹, -((K ^ 2)⁻¹)], ![-((K ^ 2)⁻¹), (K ^ 2 + 1) / K ^ 2]] :=
    Matrix.inv_eq_right_inv <| by
      rw [hM_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      all_goals field_simp [hK_pos.ne']; ring
  have hM_lb : K ^ 2 + 1 ≤ ‖M‖ := by
    have h00 := Matrix.abs_apply_le_norm_toEuclideanCLM M 0 0
    rwa [Matrix.l2_opNorm_toEuclideanCLM, show M 0 0 = K ^ 2 + 1 by rw [hM_eq]; rfl,
      abs_of_nonneg (by positivity)] at h00
  have hMinv_lb : 1 ≤ ‖M⁻¹‖ := by
    have h11 := Matrix.abs_apply_le_norm_toEuclideanCLM M⁻¹ 1 1
    rw [Matrix.l2_opNorm_toEuclideanCLM, show M⁻¹ 1 1 = (K ^ 2 + 1) / K ^ 2 by rw [hMinv_eq]; rfl,
      abs_of_nonneg (by positivity)] at h11
    exact ((le_div_iff₀ (sq_pos_of_pos hK_pos)).mpr (by linarith)).trans h11
  exact ⟨A, hA_li, hA0_cond, by
    rw [Matrix.l2CondNumber_def]
    exact (by linarith : K ^ 2 ≤ (K ^ 2 + 1) * 1).trans (mul_le_mul hM_lb hMinv_lb zero_le_one
      (by positivity))⟩

/-- **Concrete `Fin 2` primal-dual gap limitation witness (`tab:roles`, Section 3.8)**:
even when `dimacsErr5 = 0` and `dimacsTol < 10⁻⁶`, `inner ℝ B X = c ⬝ᵥ y` still suffers
`> 1 / 3` relative error against the exact dual optimal value `fOpt`. -/
theorem primalDualGap_not_accuracy_witness_finTwo :
    let A : Fin 2 → Matrix.SymmFrobenius (Fin 2) :=
      ![Matrix.SymmFrobenius.symmSingle 1 1,
        (10 : ℝ) ^ (-19 : ℤ) • Matrix.SymmFrobenius.symmSingle 0 0]
    let B : Matrix.SymmFrobenius (Fin 2) :=
      Matrix.SymmFrobenius.symmSingle 1 1 +
        (2 * (10 : ℝ) ^ (-7 : ℤ)) • Matrix.SymmFrobenius.symmSingle 0 0
    let c : Fin 2 → ℝ := ![(10 : ℝ) ^ (-10 : ℤ), 2 * (10 : ℝ) ^ (-14 : ℤ)]
    let X : Matrix.SymmFrobenius (Fin 2) :=
      Matrix.SymmFrobenius.ofIsSymm
        (Matrix.diagonal ![(10 : ℝ) ^ (5 : ℕ), (10 : ℝ) ^ (-10 : ℤ)]) (Matrix.isSymm_diagonal _)
    let y : Fin 2 → ℝ := ![1, (10 : ℝ) ^ (12 : ℕ)]
    let S : Matrix.SymmFrobenius (Fin 2) := 0
    let yOpt : Fin 2 → ℝ := ![1, 2 * (10 : ℝ) ^ (12 : ℕ)]
    let SOpt : Matrix.SymmFrobenius (Fin 2) := 0
    let fOpt : ℝ := c ⬝ᵥ yOpt
    X.toMatrix.PosDef ∧ IsSdpMinDualFeasible A B yOpt SOpt ∧
      (∀ y' S', IsSdpMinDualFeasible A B y' S' → fOpt ≤ c ⬝ᵥ y') ∧
      dimacsErr5 B c X y = 0 ∧ dimacsTol A B c X y S < (10 : ℝ) ^ (-6 : ℤ) ∧
      (1 / 3 : ℝ) < |inner ℝ B X - fOpt| / |fOpt| := by
  dsimp only
  set A : Fin 2 → Matrix.SymmFrobenius (Fin 2) :=
    ![Matrix.SymmFrobenius.symmSingle 1 1,
      (10 : ℝ) ^ (-19 : ℤ) • Matrix.SymmFrobenius.symmSingle 0 0]
  set B : Matrix.SymmFrobenius (Fin 2) :=
    Matrix.SymmFrobenius.symmSingle 1 1 +
      (2 * (10 : ℝ) ^ (-7 : ℤ)) • Matrix.SymmFrobenius.symmSingle 0 0
  set c : Fin 2 → ℝ := ![(10 : ℝ) ^ (-10 : ℤ), 2 * (10 : ℝ) ^ (-14 : ℤ)]
  set X : Matrix.SymmFrobenius (Fin 2) :=
    Matrix.SymmFrobenius.ofIsSymm
      (Matrix.diagonal ![(10 : ℝ) ^ (5 : ℕ), (10 : ℝ) ^ (-10 : ℤ)]) (Matrix.isSymm_diagonal _)
  set y : Fin 2 → ℝ := ![1, (10 : ℝ) ^ (12 : ℕ)]; set S : Matrix.SymmFrobenius (Fin 2) := 0
  set yOpt : Fin 2 → ℝ := ![1, 2 * (10 : ℝ) ^ (12 : ℕ)]
  set SOpt : Matrix.SymmFrobenius (Fin 2) := 0; set fOpt : ℝ := c ⬝ᵥ yOpt
  have hX_pd : X.toMatrix.PosDef := by
    rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hOpt_feas : IsSdpMinDualFeasible A B yOpt SOpt := by
    refine ⟨(ProperCone.psdCone (Fin 2)).zero_mem, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sdpApply_def, Fin.sum_univ_two, A, B, yOpt, SOpt,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply]; norm_num
  have hOpt_min : ∀ y' S', IsSdpMinDualFeasible A B y' S' → fOpt ≤ c ⬝ᵥ y' := by
    rintro y' S' ⟨hS'_psd, hS'_eq⟩; rw [ProperCone.mem_psdCone_iff] at hS'_psd
    have h00 := hS'_psd.diag_nonneg (i := 0); have h11 := hS'_psd.diag_nonneg (i := 1)
    rw [← hS'_eq] at h00 h11
    simp only [map_sub, sdpApply_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_add, map_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply, A, B] at h00 h11
    norm_num at h00 h11
    have hy0 : 1 ≤ y' 0 := by linarith
    have hy1 : 2 * (10 : ℝ) ^ (12 : ℕ) ≤ y' 1 := by linarith
    simp only [fOpt, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, c, yOpt]
    linarith [show (10 : ℝ) ^ (-10 : ℤ) * 1 ≤ (10 : ℝ) ^ (-10 : ℤ) * y' 0 by gcongr,
      show 2 * (10 : ℝ) ^ (-14 : ℤ) * (2 * (10 : ℝ) ^ (12 : ℕ)) ≤
        2 * (10 : ℝ) ^ (-14 : ℤ) * y' 1 by gcongr]
  have hBX : inner ℝ B X = 2 * (10 : ℝ) ^ (-2 : ℤ) + (10 : ℝ) ^ (-10 : ℤ) := by
    rw [Matrix.SymmFrobenius.inner_eq_trace_mul]; simp [B, X, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]; norm_num
  have herr5 : dimacsErr5 B c X y = 0 := by
    rw [dimacsErr5_def, show c ⬝ᵥ y = 2 * (10 : ℝ) ^ (-2 : ℤ) + (10 : ℝ) ^ (-10 : ℤ) from by
      norm_num [dotProduct, c, y], hBX, sub_self, zero_div]
  have herr1 : dimacsErr1 A c X < (10 : ℝ) ^ (-6 : ℤ) := by
    have hdiff : sdpAdjoint A X - c = ![0, -((10 : ℝ) ^ (-14 : ℤ))] := by
      ext i; fin_cases i
      · simp [sdpAdjoint_apply, Matrix.SymmFrobenius.inner_eq_trace_mul, A, X, c,
          Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
      · simp [sdpAdjoint_apply, Matrix.SymmFrobenius.inner_eq_trace_mul, A, X, c,
          Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.SymmFrobenius.toMatrix_symmSingle_apply]; norm_num
    rw [dimacsErr1_def, show vecNorm (sdpAdjoint A X - c) = (10 : ℝ) ^ (-14 : ℤ) from by
      rw [hdiff, vecNorm_def, dotProduct, Fin.sum_univ_two]; simp]
    exact (div_le_self (by norm_num) (by linarith [vecNorm_nonneg c])).trans_lt (by norm_num)
  have herr3 : dimacsErr3 A B y S < (10 : ℝ) ^ (-6 : ℤ) := by
    have hsq : ‖sdpApply A y - B - S‖ ^ 2 = ((10 : ℝ) ^ (-7 : ℤ)) ^ 2 := by
      rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [sdpApply_def, Fin.sum_univ_two, A, B, y, S,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply]; norm_num
    rw [dimacsErr3_def, (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq]
    exact (div_le_self (by norm_num) (by linarith [norm_nonneg B])).trans_lt (by norm_num)
  have htol : dimacsTol A B c X y S < (10 : ℝ) ^ (-6 : ℤ) := by
    rw [dimacsTol_def,
      show dimacsErr2 c X = 0 by rw [dimacsErr2_def, max_eq_left (neg_nonpos.mpr
        ((symmMinEigenvalue_nonneg_iff X).mpr (ProperCone.mem_psdCone_iff.mpr hX_pd.posSemidef))),
        zero_div], show dimacsErr4 B S = 0 by rw [dimacsErr4_def, max_eq_left (neg_nonpos.mpr
        ((symmMinEigenvalue_nonneg_iff S).mpr (ProperCone.psdCone (Fin 2)).zero_mem)), zero_div],
      herr5, show dimacsErr6 B c X y S = 0 by simp [dimacsErr6_def, S]]
    simp only [max_lt_iff]; exact ⟨herr1, by norm_num, herr3, by norm_num, by norm_num, by norm_num⟩
  exact ⟨hX_pd, hOpt_feas, hOpt_min, herr5, htol, by
    rw [hBX, show fOpt = 4 * (10 : ℝ) ^ (-2 : ℤ) + (10 : ℝ) ^ (-10 : ℤ) from by
      norm_num [fOpt, dotProduct, c, yOpt]]; norm_num⟩

end Witnesses

end Papers.arxiv_2610_17261
