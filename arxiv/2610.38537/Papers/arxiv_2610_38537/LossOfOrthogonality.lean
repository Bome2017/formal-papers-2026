module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Benner, Martin Köhler, Xiaobo Liu,
   Eda Oktay, "Reduced and Mixed-Precision Block Householder QR Factorization",
   arXiv:2610.38537, https://arxiv.org/abs/2610.38537. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38537.QRBackwardError

import PaperLib.Analysis.Matrix.UnitaryProductPerturbation
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error in `Q_hat`, Factorization Residual, and Loss of Orthogonality

All-orders, explicit first-order quadratic-remainder, and raywise `O(t ^ 2)` bounds for the
computed orthogonal factor `Q_hat`, factorization residual `A - Q_hat * R_hat`, and loss of
orthogonality `Q_hatᵀ * Q_hat - 1` of mixed-precision Householder QR in Lean with standard axioms,
matching Theorem 4.5 of Benner, Köhler, Liu, and Oktay (*Reduced and Mixed-Precision Block
Householder QR Factorization*, `arXiv:2610.38537`), together with a concrete IEEE-754 fp32/fp16
non-vacuity check on `Matrix (Fin 3) (Fin 2) ℝ`:

1. **Error in the computed orthogonal factor `Q_hat`**: `‖Q_hat - Q‖_F ≤ √m ((1 + ε_m)^n - 1)`
   for all `A : Matrix (Fin m) (Fin n) ℝ` (`n ≤ m`) and bounded schedules `ρ, σQ`.
2. **Factorization residual**:
   `‖A - Q_hat * R_hat‖_F ≤ ((1 + ε_m)^n - 1) (1 + √m (1 + ε_m)^n) ‖A‖_F`.
3. **Loss of orthogonality**:
   `‖Q_hatᵀ * Q_hat - 1‖_F ≤ 2 √m ((1 + ε_m)^n - 1) + m ((1 + ε_m)^n - 1)^2`.
4. **Explicit first-order bounds and raywise `O(t ^ 2)` asymptotics**: explicit quadratic-remainder
   estimates when `n * muMixed u_h u_l (4 * m + 4) (4 * m + 25) ≤ 1 / 4` and raywise `O(t ^ 2)`
   bounds along `(u_h, u_l) = (c_h t, c_l t)` as `t → 0⁺`.
5. **IEEE-754 fp32/fp16 benchmark check**: joint non-vacuity verification of Theorems 4.4 and 4.5
   on a concrete rank-2 matrix in `Matrix (Fin 3) (Fin 2) ℝ` with nontrivial rounding schedules.

## Main declarations

In `namespace Papers.arxiv_2610_38537`:
- All-orders bounds: `frobenius_norm_mpHouseholderQHat_sub_exactQ_le`,
  `frobenius_norm_sub_mpHouseholderQHat_mul_R_le`, `frobenius_norm_mpHouseholderQHat_loo_le`,
  `mpHouseholderQR_loo_all_orders`.
- First-order and asymptotic bounds: `mpHouseholderQR_loo_first_order`,
  `isBigO_mpHouseholderQR_loo_first_order`.
- Non-vacuity benchmark: `fp32_fp16_qr_muMixed_benchmark_le_quarter`,
  `benchmark_fin_three_two_qr_and_loo`.

## Source correspondence

- `error.tex`:
  - `\label{thm:mp-householder-loo}`, `\label{eq:q-error-all-orders}`:
    `frobenius_norm_mpHouseholderQHat_sub_exactQ_le`.
  - `\label{eq:residual-all-orders}`: `frobenius_norm_sub_mpHouseholderQHat_mul_R_le`.
  - `\label{eq:loo-all-orders}`: `frobenius_norm_mpHouseholderQHat_loo_le`.
  - Combined Theorem 4.5 (all-orders, first-order, and `O(t^2)` estimates):
    `mpHouseholderQR_loo_all_orders`, `mpHouseholderQR_loo_first_order`,
    `isBigO_mpHouseholderQR_loo_first_order`.

## Formalization Notes

None.
-/

public section

open Filter Topology Matrix

namespace Papers.arxiv_2610_38537

/-! ### 1. L2-operator helpers for applying QR reflectors to `I_m` -/

section L2OpHelpers
open scoped Matrix.Norms.L2Operator

private lemma norm_toLp_reverse_prod_sub_mulVec_le {m r : ℕ}
    (P ΔP : Fin r → Matrix (Fin m) (Fin m) ℝ) {ε : ℝ}
    (hP : ∀ k, P k ∈ Matrix.unitaryGroup (Fin m) ℝ) (hε : 0 ≤ ε)
    (hΔP : ∀ k, ‖ΔP k‖ ≤ ε) (b : Fin m → ℝ) :
    ‖WithLp.toLp 2 (((List.ofFn fun k ↦ P k + ΔP k).reverse.prod -
        (List.ofFn P).reverse.prod) *ᵥ b)‖ ≤
      ((1 + ε) ^ r - 1) * ‖WithLp.toLp 2 b‖ :=
  (((List.ofFn fun k ↦ P k + ΔP k).reverse.prod -
      (List.ofFn P).reverse.prod).l2_opNorm_mulVec (WithLp.toLp 2 b)).trans
    (mul_le_mul_of_nonneg_right
      (Matrix.l2_opNorm_reverse_prod_add_sub_prod_le P ΔP hP hε hΔP) (norm_nonneg _))

private lemma mpApplyQRReflectorsStep_perturbation {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) {u_h u_l : ℝ}
    (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    {ρ : QRRound m n} (hρ : ρ.BoundedBy u_h u_l)
    {σQ : QRound m n} (hσQ : σQ.BoundedBy u_l) (j : Fin m)
    (k : Fin n) (v : Fin m → ℝ) :
    ∃ ΔP : Matrix (Fin m) (Fin m) ℝ,
      ‖ΔP‖ ≤ epsilonMp u_h u_l m ∧
      mpApplyEmbeddedReflector k.1 (lt_of_lt_of_le k.isLt hnm)
        (mpHouseholderActiveCol hnm A ρ k) (ρ.refl k) (σQ.appQ k j) v =
        (mpHouseholderExactP hnm A ρ k + ΔP) *ᵥ v := by
  have hε_nn : 0 ≤ epsilonMp u_h u_l m := epsilonMp_nonneg huh0 huh1 hul0 hul1 m
  by_cases hxk : mpHouseholderActiveCol hnm A ρ k = 0
  · refine ⟨0, by simpa using hε_nn, ?_⟩
    have : NeZero (m - k.1) := ⟨by omega⟩
    have hP_one : mpHouseholderExactP hnm A ρ k = 1 := by
      rw [mpHouseholderExactP_def, activeExactReflector_def, ← mpHouseholderActiveCol_def, hxk]
      dsimp only
      rw [householderReflector_unitVec_zero_vec, embedLowerBlock_one]
    rw [hxk, mpApplyEmbeddedReflector_of_eq_zero, add_zero, hP_one, one_mulVec]
  · have : NeZero (m - k.1) := ⟨by omega⟩
    obtain ⟨ΔM, hM_eq, hM_norm⟩ := exists_mpApplyReflector_backward_error_l2Op hxk
      (lowerTail k.1 v) huh0 huh1 hul0 hul1 (hρ.refl_bounded k) (hσQ.appQ_bounded k j)
    rw [householderBeta_householderUnitVec hxk] at hM_eq
    have hEmb_eq := mpApplyEmbeddedReflector_eq_add_mulVec_of_sub k.1
      (lt_of_lt_of_le k.isLt hnm) hxk (ρ.refl k) (σQ.appQ k j) v ΔM hM_eq
    have hM_le : ‖ΔM‖ ≤ epsilonMp u_h u_l m :=
      le_trans hM_norm (epsilonMp_mono huh0 le_rfl huh1 hul0 le_rfl hul1 (Nat.sub_le m k.1))
    refine ⟨embedLowerZeroBlock k.1 ΔM, ?_, ?_⟩
    · rw [l2_opNorm_embedLowerZeroBlock]; exact hM_le
    · rw [mpHouseholderExactP_def, activeExactReflector_def, ← mpHouseholderActiveCol_def]
      exact hEmb_eq

end L2OpHelpers

/-! ### 2. Error in `Q_hat`, residual, and loss of orthogonality (all orders, Theorem 4.5) -/

section LOOAllOrders
open scoped Matrix.Norms.Frobenius

/-- **Error in the computed orthogonal factor `Q_hat` (all orders)**:
`‖mpHouseholderQHat hnm A ρ σQ - mpHouseholderExactQ hnm A ρ‖_F ≤ √m * ((1 + ε_m)^n - 1)`. -/
theorem frobenius_norm_mpHouseholderQHat_sub_exactQ_le {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) {u_h u_l : ℝ}
    (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    {ρ : QRRound m n} (hρ : ρ.BoundedBy u_h u_l)
    {σQ : QRound m n} (hσQ : σQ.BoundedBy u_l) :
    ‖mpHouseholderQHat hnm A ρ σQ - mpHouseholderExactQ hnm A ρ‖ ≤
      Real.sqrt m * ((1 + epsilonMp u_h u_l m) ^ n - 1) := by
  set Q_hat := mpHouseholderQHat hnm A ρ σQ
  set Q_hatT := mpHouseholderQHatTranspose hnm A ρ σQ
  set Q := mpHouseholderExactQ hnm A ρ
  set QT := mpHouseholderExactQTranspose hnm A ρ
  have hε_nn : 0 ≤ epsilonMp u_h u_l m := epsilonMp_nonneg huh0 huh1 hul0 hul1 m
  have hfac_nn : 0 ≤ (1 + epsilonMp u_h u_l m) ^ n - 1 :=
    sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have hcol : ∀ j : Fin m,
      ‖WithLp.toLp 2 (fun i ↦ (Q_hatT - QT) i j)‖ ≤
        ((1 + epsilonMp u_h u_l m) ^ n - 1) *
          ‖WithLp.toLp 2 (fun i ↦ (1 : Matrix (Fin m) (Fin m) ℝ) i j)‖ := fun j ↦ by
    let Good : Fin n → Matrix (Fin m) (Fin m) ℝ → Prop := fun _ ΔP ↦
      @Norm.norm (Matrix (Fin m) (Fin m) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm ΔP ≤
        epsilonMp u_h u_l m
    obtain ⟨ΔP, hGood, hvec⟩ := mpApplyQRReflectorsVec_exists_perturbation_prod hnm A ρ
      (fun k ↦ σQ.appQ k j) (fun l ↦ (1 : Matrix (Fin m) (Fin m) ℝ) l j) Good
      (mpApplyQRReflectorsStep_perturbation hnm A huh0 huh1 hul0 hul1 hρ hσQ j)
    let Phat : Matrix (Fin m) (Fin m) ℝ :=
      (List.ofFn fun k : Fin n ↦ mpHouseholderExactP hnm A ρ k + ΔP k).reverse.prod
    have hdiff_col : (fun i ↦ (Q_hatT - QT) i j) =
        (Phat - QT) *ᵥ (fun l ↦ (1 : Matrix (Fin m) (Fin m) ℝ) l j) := by
      have hcol_hat : (fun i ↦ Q_hatT i j) =
          Phat *ᵥ (fun l ↦ (1 : Matrix (Fin m) (Fin m) ℝ) l j) := by
        dsimp only [Q_hatT]
        rw [mpHouseholderQHatTranspose_col]; exact hvec
      have hcol_exact : (fun i ↦ QT i j) =
          QT *ᵥ (fun l ↦ (1 : Matrix (Fin m) (Fin m) ℝ) l j) := by
        ext i; rw [mulVec, dotProduct]; simp [Matrix.one_apply]
      ext i
      rw [Matrix.sub_apply, sub_mulVec, Pi.sub_apply, ← congrFun hcol_hat i,
        ← congrFun hcol_exact i]
    rw [hdiff_col]
    simpa only [QT, mpHouseholderExactQTranspose_def] using
      norm_toLp_reverse_prod_sub_mulVec_le (mpHouseholderExactP hnm A ρ) ΔP
        (mpHouseholderExactP_mem_unitaryGroup hnm A ρ) hε_nn hGood _
  have hQT_frob : ‖Q_hatT - QT‖ ≤ Real.sqrt m * ((1 + epsilonMp u_h u_l m) ^ n - 1) := by
    have h := Matrix.frobenius_norm_le_of_col_norm_le hcol hfac_nn
    rw [Matrix.frobenius_norm_one, Fintype.card_fin] at h
    linarith
  have hT_eq : Q_hat - Q = (Q_hatT - QT)ᵀ := by
    dsimp only [Q_hat, Q_hatT, Q, QT]
    rw [transpose_sub, mpHouseholderQHat_def, mpHouseholderExactQTranspose_transpose]
  have hnorm_eq : ‖Q_hat - Q‖ = ‖Q_hatT - QT‖ := by
    rw [hT_eq, Matrix.frobenius_norm_transpose]
  exact hnorm_eq.trans_le hQT_frob

private lemma frobenius_norm_sub_mul_le_of_backward {m n : ℕ}
    (A R_hat ΔA : Matrix (Fin m) (Fin n) ℝ) (Q Q_hat : Matrix (Fin m) (Fin m) ℝ)
    (hΔ : ΔA = Q * R_hat - A) {c₁ c₂ c₃ : ℝ}
    (h1 : ‖ΔA‖ ≤ c₁ * ‖A‖) (h2 : ‖Q_hat - Q‖ ≤ c₂) (h3 : ‖R_hat‖ ≤ c₃ * ‖A‖)
    (hc₂ : 0 ≤ c₂) :
    ‖A - Q_hat * R_hat‖ ≤ (c₁ + c₂ * c₃) * ‖A‖ := by
  have hsplit : A - Q_hat * R_hat = -ΔA - (Q_hat - Q) * R_hat := by
    rw [hΔ, Matrix.sub_mul]; abel
  calc ‖A - Q_hat * R_hat‖
      = ‖-ΔA - (Q_hat - Q) * R_hat‖ := by rw [hsplit]
    _ ≤ ‖-ΔA‖ + ‖(Q_hat - Q) * R_hat‖ := norm_sub_le _ _
    _ = ‖ΔA‖ + ‖(Q_hat - Q) * R_hat‖ := by rw [norm_neg]
    _ ≤ ‖ΔA‖ + ‖Q_hat - Q‖ * ‖R_hat‖ :=
        add_le_add_right (Matrix.frobenius_norm_mul (Q_hat - Q) R_hat) ‖ΔA‖
    _ ≤ c₁ * ‖A‖ + c₂ * (c₃ * ‖A‖) :=
        add_le_add h1 (mul_le_mul h2 h3 (norm_nonneg _) hc₂)
    _ = (c₁ + c₂ * c₃) * ‖A‖ := by ring

/-- **Factorization residual of mixed-precision Householder QR (all orders)**:
`‖A - Q_hat * R_hat‖_F ≤ ((1 + ε_m)^n - 1) * (1 + √m * (1 + ε_m)^n) * ‖A‖_F`. -/
theorem frobenius_norm_sub_mpHouseholderQHat_mul_R_le {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) {u_h u_l : ℝ}
    (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    {ρ : QRRound m n} (hρ : ρ.BoundedBy u_h u_l)
    {σQ : QRound m n} (hσQ : σQ.BoundedBy u_l) :
    ‖A - mpHouseholderQHat hnm A ρ σQ * mpHouseholderR hnm A ρ‖ ≤
      ((1 + epsilonMp u_h u_l m) ^ n - 1) *
        (1 + Real.sqrt m * (1 + epsilonMp u_h u_l m) ^ n) * ‖A‖ := by
  have hε_nn : 0 ≤ epsilonMp u_h u_l m := epsilonMp_nonneg huh0 huh1 hul0 hul1 m
  have hc₂ : 0 ≤ Real.sqrt m * ((1 + epsilonMp u_h u_l m) ^ n - 1) :=
    mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (one_le_pow₀ (by linarith)))
  have hres := frobenius_norm_sub_mul_le_of_backward A (mpHouseholderR hnm A ρ)
    (mpHouseholderBackwardError hnm A ρ) (mpHouseholderExactQ hnm A ρ)
    (mpHouseholderQHat hnm A ρ σQ) (mpHouseholderBackwardError_def hnm A ρ)
    (mpHouseholderQR_backwardError_all_orders hnm A huh0 huh1 hul0 hul1 hρ).2.2.2.2
    (frobenius_norm_mpHouseholderQHat_sub_exactQ_le hnm A huh0 huh1 hul0 hul1 hρ hσQ)
    (frobenius_norm_mpHouseholderR_le hnm A huh0 huh1 hul0 hul1 hρ) hc₂
  refine hres.trans_eq ?_
  ring

/-- **Loss of orthogonality of mixed-precision Householder QR (all orders)**:
`‖Q_hatᵀ * Q_hat - 1‖_F ≤ 2 * √m * ((1 + ε_m)^n - 1) + m * ((1 + ε_m)^n - 1)^2`. -/
theorem frobenius_norm_mpHouseholderQHat_loo_le {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) {u_h u_l : ℝ}
    (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    {ρ : QRRound m n} (hρ : ρ.BoundedBy u_h u_l)
    {σQ : QRound m n} (hσQ : σQ.BoundedBy u_l) :
    ‖(mpHouseholderQHat hnm A ρ σQ)ᵀ * mpHouseholderQHat hnm A ρ σQ - 1‖ ≤
      2 * Real.sqrt m * ((1 + epsilonMp u_h u_l m) ^ n - 1) +
        (m : ℝ) * ((1 + epsilonMp u_h u_l m) ^ n - 1) ^ 2 := by
  set Q := mpHouseholderExactQ hnm A ρ
  set Q_hat := mpHouseholderQHat hnm A ρ σQ
  set E := Q_hat - Q
  have hQ_unit := mpHouseholderExactQ_mem_unitaryGroup hnm A ρ
  have hQT_unit := mpHouseholderExactQTranspose_mem_unitaryGroup hnm A ρ
  have hQ_err :=
    frobenius_norm_mpHouseholderQHat_sub_exactQ_le hnm A huh0 huh1 hul0 hul1 hρ hσQ
  have hQhat_eq : Q_hat = Q + E := by dsimp only [E]; abel
  have hQTQ : Qᵀ * Q = 1 := by
    dsimp only [Q]
    rw [mpHouseholderExactQ_transpose, mpHouseholderExactQTranspose_mul_exactQ]
  have hid : Q_hatᵀ * Q_hat - 1 = Qᵀ * E + Eᵀ * Q + Eᵀ * E := by
    calc Q_hatᵀ * Q_hat - 1
        = (Q + E)ᵀ * (Q + E) - 1 := by rw [hQhat_eq]
      _ = (Qᵀ + Eᵀ) * (Q + E) - 1 := by rw [transpose_add]
      _ = Qᵀ * Q + Qᵀ * E + Eᵀ * Q + Eᵀ * E - 1 := by noncomm_ring
      _ = Qᵀ * E + Eᵀ * Q + Eᵀ * E := by rw [hQTQ]; abel
  have hnorm_QTE : ‖Qᵀ * E‖ = ‖E‖ := by
    rw [show Qᵀ = mpHouseholderExactQTranspose hnm A ρ from mpHouseholderExactQ_transpose hnm A ρ]
    exact Matrix.frobenius_norm_unitary_mul ⟨_, hQT_unit⟩ E
  have hnorm_ETQ : ‖Eᵀ * Q‖ = ‖E‖ := by
    rw [Matrix.frobenius_norm_mul_unitary Eᵀ ⟨_, hQ_unit⟩, Matrix.frobenius_norm_transpose]
  have hnorm_ETE : ‖Eᵀ * E‖ ≤ ‖E‖ ^ 2 := by
    calc ‖Eᵀ * E‖
        ≤ ‖Eᵀ‖ * ‖E‖ := Matrix.frobenius_norm_mul Eᵀ E
      _ = ‖E‖ ^ 2 := by rw [Matrix.frobenius_norm_transpose, sq]
  have h2E : ‖Q_hatᵀ * Q_hat - 1‖ ≤ 2 * ‖E‖ + ‖E‖ ^ 2 := by
    have htri1 := norm_add_le (Qᵀ * E + Eᵀ * Q) (Eᵀ * E)
    have htri2 := norm_add_le (Qᵀ * E) (Eᵀ * Q)
    rw [hid]
    linarith
  have hE_sq : ‖E‖ ^ 2 ≤ (Real.sqrt m * ((1 + epsilonMp u_h u_l m) ^ n - 1)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg E) hQ_err 2
  have hsqrt_sq : (Real.sqrt m * ((1 + epsilonMp u_h u_l m) ^ n - 1)) ^ 2 =
      (m : ℝ) * ((1 + epsilonMp u_h u_l m) ^ n - 1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  linarith

/-- All-orders error in the computed factor `Q_hat`, factorization residual `A - Q_hat * R_hat`,
and loss of orthogonality `Q_hatᵀ * Q_hat - 1` for mixed-precision Householder QR (`n ≤ m`). -/
theorem mpHouseholderQR_loo_all_orders {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) {u_h u_l : ℝ}
    (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    {ρ : QRRound m n} (hρ : ρ.BoundedBy u_h u_l)
    {σQ : QRound m n} (hσQ : σQ.BoundedBy u_l) :
    let Q := mpHouseholderExactQ hnm A ρ
    let Q_hat := mpHouseholderQHat hnm A ρ σQ
    let R_hat := mpHouseholderR hnm A ρ
    ‖Q_hat - Q‖ ≤ Real.sqrt m * ((1 + epsilonMp u_h u_l m) ^ n - 1) ∧
      ‖A - Q_hat * R_hat‖ ≤
        ((1 + epsilonMp u_h u_l m) ^ n - 1) *
          (1 + Real.sqrt m * (1 + epsilonMp u_h u_l m) ^ n) * ‖A‖ ∧
      ‖Q_hatᵀ * Q_hat - 1‖ ≤
        2 * Real.sqrt m * ((1 + epsilonMp u_h u_l m) ^ n - 1) +
          (m : ℝ) * ((1 + epsilonMp u_h u_l m) ^ n - 1) ^ 2 :=
  ⟨frobenius_norm_mpHouseholderQHat_sub_exactQ_le hnm A huh0 huh1 hul0 hul1 hρ hσQ,
    frobenius_norm_sub_mpHouseholderQHat_mul_R_le hnm A huh0 huh1 hul0 hul1 hρ hσQ,
    frobenius_norm_mpHouseholderQHat_loo_le hnm A huh0 huh1 hul0 hul1 hρ hσQ⟩

end LOOAllOrders

/-! ### 3. Explicit first-order quadratic-remainder and raywise `O(t ^ 2)` bounds -/

section LOOFirstOrder
open scoped Matrix.Norms.Frobenius

private lemma sqrt_nat_le_self (m : ℕ) : Real.sqrt m ≤ (m : ℝ) := by
  cases m with
  | zero => simp
  | succ k =>
    have hm1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hsq : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := le_self_pow₀ hm1 (by norm_num)
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- Explicit first-order error, residual, and loss-of-orthogonality bounds for mixed-precision
Householder QR when `n * muMixed u_h u_l (4 * m + 4) (4 * m + 25) ≤ 1 / 4`, with explicit
quadratic remainders `9 √m (n μ)^2`, `20 (1 + √m) (n μ)^2 ‖A‖_F`, and `29 m (n μ)^2`. -/
theorem mpHouseholderQR_loo_first_order {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) {u_h u_l : ℝ}
    (huh0 : 0 ≤ u_h) (huh1 : u_h < 1) (hul0 : 0 ≤ u_l) (hul1 : u_l < 1)
    (hnmu : (n : ℝ) * FloatingPoint.muMixed u_h u_l (4 * m + 4) (4 * m + 25) ≤ 1 / 4)
    {ρ : QRRound m n} (hρ : ρ.BoundedBy u_h u_l)
    {σQ : QRound m n} (hσQ : σQ.BoundedBy u_l) :
    let Q := mpHouseholderExactQ hnm A ρ
    let Q_hat := mpHouseholderQHat hnm A ρ σQ
    let R_hat := mpHouseholderR hnm A ρ
    let μ := FloatingPoint.muMixed u_h u_l (4 * m + 4) (4 * m + 25)
    let lin := (4 * (m : ℝ) + 4) * u_h + (4 * (m : ℝ) + 25) * u_l
    ‖Q_hat - Q‖ ≤
        (n : ℝ) * Real.sqrt m * lin + 9 * Real.sqrt m * ((n : ℝ) * μ) ^ 2 ∧
      ‖A - Q_hat * R_hat‖ ≤
        ((n : ℝ) * (1 + Real.sqrt m) * lin +
          20 * (1 + Real.sqrt m) * ((n : ℝ) * μ) ^ 2) * ‖A‖ ∧
      ‖Q_hatᵀ * Q_hat - 1‖ ≤
        2 * (n : ℝ) * Real.sqrt m * lin + 29 * (m : ℝ) * ((n : ℝ) * μ) ^ 2 := by
  dsimp only
  set x := (1 + epsilonMp u_h u_l m) ^ n - 1
  set μ := FloatingPoint.muMixed u_h u_l (4 * m + 4) (4 * m + 25)
  set lin := (4 * (m : ℝ) + 4) * u_h + (4 * (m : ℝ) + 25) * u_l
  have hμ_eq : μ = lin := by
    dsimp only [μ, lin]; rw [FloatingPoint.muMixed_def]; push_cast; ring
  have hε_nn : 0 ≤ epsilonMp u_h u_l m := epsilonMp_nonneg huh0 huh1 hul0 hul1 m
  have hx_nn : 0 ≤ x := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  obtain ⟨_, hpow_quad, hpow_lin⟩ :=
    pow_one_add_epsilonMp_sub_one_first_order_le huh0 huh1 hul0 hul1 hnmu
  have hx_quad : x ≤ (n : ℝ) * lin + 9 * ((n : ℝ) * μ) ^ 2 := by
    rw [← hμ_eq]; linarith
  have hx_lin : x ≤ (13 / 4) * ((n : ℝ) * μ) := hpow_lin
  have hx_sq : x ^ 2 ≤ (169 / 16) * ((n : ℝ) * μ) ^ 2 := by
    calc x ^ 2 ≤ ((13 / 4) * ((n : ℝ) * μ)) ^ 2 := pow_le_pow_left₀ hx_nn hx_lin 2
      _ = (169 / 16) * ((n : ℝ) * μ) ^ 2 := by ring
  obtain ⟨hq, hres, hloo⟩ :=
    mpHouseholderQR_loo_all_orders hnm A huh0 huh1 hul0 hul1 hρ hσQ
  refine ⟨?_, ?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hx_quad (Real.sqrt_nonneg m)
    linarith
  · have h1m_nn : 0 ≤ 1 + Real.sqrt m := by positivity
    have hsqrt_le : Real.sqrt m ≤ 1 + Real.sqrt m := le_add_of_nonneg_left zero_le_one
    have hpoly : x * (1 + Real.sqrt m * (1 + epsilonMp u_h u_l m) ^ n) =
        x * (1 + Real.sqrt m) + Real.sqrt m * x ^ 2 := by
      dsimp only [x]; ring
    have hterm1 : x * (1 + Real.sqrt m) ≤
        ((n : ℝ) * lin + 9 * ((n : ℝ) * μ) ^ 2) * (1 + Real.sqrt m) :=
      mul_le_mul_of_nonneg_right hx_quad h1m_nn
    have hterm2 : Real.sqrt m * x ^ 2 ≤
        (1 + Real.sqrt m) * ((169 / 16) * ((n : ℝ) * μ) ^ 2) :=
      mul_le_mul hsqrt_le hx_sq (sq_nonneg x) h1m_nn
    have hcomb : x * (1 + Real.sqrt m * (1 + epsilonMp u_h u_l m) ^ n) ≤
        (n : ℝ) * (1 + Real.sqrt m) * lin + 20 * (1 + Real.sqrt m) * ((n : ℝ) * μ) ^ 2 := by
      have hsq_nn : 0 ≤ (1 + Real.sqrt m) * ((n : ℝ) * μ) ^ 2 := by positivity
      linarith
    exact hres.trans (mul_le_mul_of_nonneg_right hcomb (norm_nonneg A))
  · have hsqrt_le : Real.sqrt m ≤ (m : ℝ) := sqrt_nat_le_self m
    have h2sqrt : 2 * Real.sqrt m * x ≤
        2 * Real.sqrt m * ((n : ℝ) * lin + 9 * ((n : ℝ) * μ) ^ 2) :=
      mul_le_mul_of_nonneg_left hx_quad (by positivity)
    have hm_sq : (m : ℝ) * x ^ 2 ≤ (m : ℝ) * ((169 / 16) * ((n : ℝ) * μ) ^ 2) :=
      mul_le_mul_of_nonneg_left hx_sq (Nat.cast_nonneg m)
    have hrem : 18 * Real.sqrt m * ((n : ℝ) * μ) ^ 2 +
          (169 / 16) * (m : ℝ) * ((n : ℝ) * μ) ^ 2 ≤
        29 * (m : ℝ) * ((n : ℝ) * μ) ^ 2 := by
      have h18 : 18 * Real.sqrt m * ((n : ℝ) * μ) ^ 2 ≤
          18 * (m : ℝ) * ((n : ℝ) * μ) ^ 2 := by
        gcongr
      calc 18 * Real.sqrt m * ((n : ℝ) * μ) ^ 2 +
            (169 / 16) * (m : ℝ) * ((n : ℝ) * μ) ^ 2
          ≤ 18 * (m : ℝ) * ((n : ℝ) * μ) ^ 2 +
              (169 / 16) * (m : ℝ) * ((n : ℝ) * μ) ^ 2 := add_le_add_left h18 _
        _ = (18 + 169 / 16) * ((m : ℝ) * ((n : ℝ) * μ) ^ 2) := by ring
        _ ≤ 29 * ((m : ℝ) * ((n : ℝ) * μ) ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 29 * (m : ℝ) * ((n : ℝ) * μ) ^ 2 := by ring
    linarith

private lemma eventually_ray_nonneg_lt_one_scaled_loo {c_h c_l : ℝ} (hc_h : 0 ≤ c_h)
    (hc_l : 0 ≤ c_l) (m n : ℕ) :
    ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ),
      0 ≤ c_h * t ∧ c_h * t < 1 ∧ 0 ≤ c_l * t ∧ c_l * t < 1 ∧
        (n : ℝ) * FloatingPoint.muMixed (c_h * t) (c_l * t) (4 * m + 4) (4 * m + 25) ≤ 1 / 4 := by
  set c : ℝ := (4 * (m : ℝ) + 4) * c_h + (4 * (m : ℝ) + 25) * c_l
  have hc_nn : 0 ≤ c := by positivity
  have hnc_nn : 0 ≤ (n : ℝ) * c := mul_nonneg (Nat.cast_nonneg n) hc_nn
  let δ : ℝ := 1 / (4 * ((n : ℝ) * c + c_h + c_l + 1))
  have hδ_pos : 0 < δ := by positivity
  have hmem : Set.Ico (0 : ℝ) δ ∈ 𝓝[≥] (0 : ℝ) := by
    rw [mem_nhdsWithin]
    exact ⟨Set.Iio δ, isOpen_Iio, hδ_pos, fun x hx ↦ ⟨hx.2, hx.1⟩⟩
  filter_upwards [hmem] with t ⟨ht0, htδ⟩
  have hmul : t * (4 * ((n : ℝ) * c + c_h + c_l + 1)) < 1 :=
    (lt_div_iff₀ (by positivity)).mp htδ
  have hht : c_h * t < 1 := by nlinarith
  have hlt : c_l * t < 1 := by nlinarith
  have hmu_eq : FloatingPoint.muMixed (c_h * t) (c_l * t) (4 * m + 4) (4 * m + 25) = c * t := by
    rw [FloatingPoint.muMixed_def]; push_cast; simp only [c]; ring
  refine ⟨mul_nonneg hc_h ht0, hht, mul_nonneg hc_l ht0, hlt, ?_⟩
  rw [hmu_eq]; nlinarith

/-- Raywise `O(t ^ 2)` first-order error, residual, and loss-of-orthogonality bounds along
`(u_h, u_l) = (c_h t, c_l t)` as `t → 0⁺` (`0 ≤ c_h`, `0 ≤ c_l`): the excess of `‖Q_hat - Q‖_F`,
`‖A - Q_hat * R_hat‖_F`, and `‖Q_hatᵀ * Q_hat - 1‖_F` above their linear first-order bounds
is `O(t ^ 2)`. -/
theorem isBigO_mpHouseholderQR_loo_first_order {m n : ℕ} (hnm : n ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) {c_h c_l : ℝ} (hc_h : 0 ≤ c_h) (hc_l : 0 ≤ c_l)
    {ρ : ℝ → QRRound m n} {σQ : ℝ → QRound m n}
    (hρ : ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ), (ρ t).BoundedBy (c_h * t) (c_l * t))
    (hσQ : ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ), (σQ t).BoundedBy (c_l * t)) :
    (fun t : ℝ ↦
        max 0
          (‖mpHouseholderQHat hnm A (ρ t) (σQ t) - mpHouseholderExactQ hnm A (ρ t)‖ -
            (n : ℝ) * Real.sqrt m *
              ((4 * (m : ℝ) + 4) * (c_h * t) + (4 * (m : ℝ) + 25) * (c_l * t))))
      =O[𝓝[≥] (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) ∧
    (fun t : ℝ ↦
        max 0
          (‖A - mpHouseholderQHat hnm A (ρ t) (σQ t) * mpHouseholderR hnm A (ρ t)‖ -
            (n : ℝ) * (1 + Real.sqrt m) *
              ((4 * (m : ℝ) + 4) * (c_h * t) + (4 * (m : ℝ) + 25) * (c_l * t)) * ‖A‖))
      =O[𝓝[≥] (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) ∧
    (fun t : ℝ ↦
        max 0
          (‖(mpHouseholderQHat hnm A (ρ t) (σQ t))ᵀ * mpHouseholderQHat hnm A (ρ t) (σQ t) - 1‖ -
            2 * (n : ℝ) * Real.sqrt m *
              ((4 * (m : ℝ) + 4) * (c_h * t) + (4 * (m : ℝ) + 25) * (c_l * t))))
      =O[𝓝[≥] (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
  set c : ℝ := (4 * (m : ℝ) + 4) * c_h + (4 * (m : ℝ) + 25) * c_l
  have hmu_eq : ∀ t : ℝ,
      FloatingPoint.muMixed (c_h * t) (c_l * t) (4 * m + 4) (4 * m + 25) = c * t := fun t ↦ by
    rw [FloatingPoint.muMixed_def]; push_cast; simp only [c]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨9 * Real.sqrt m * ((n : ℝ) * c) ^ 2, ?_⟩
    filter_upwards [eventually_ray_nonneg_lt_one_scaled_loo hc_h hc_l m n, hρ, hσQ] with
      t ⟨ht0, ht1, hl0, hl1, hnmu⟩ hρt hσQt
    have hfo := (mpHouseholderQR_loo_first_order hnm A ht0 ht1 hl0 hl1 hnmu hρt hσQt).1
    rw [hmu_eq t] at hfo
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _),
      abs_of_nonneg (sq_nonneg t)]
    calc max 0
          (‖mpHouseholderQHat hnm A (ρ t) (σQ t) - mpHouseholderExactQ hnm A (ρ t)‖ -
            (n : ℝ) * Real.sqrt m *
              ((4 * (m : ℝ) + 4) * (c_h * t) + (4 * (m : ℝ) + 25) * (c_l * t)))
        ≤ 9 * Real.sqrt m * ((n : ℝ) * (c * t)) ^ 2 := max_le (by positivity) (by linarith)
      _ = 9 * Real.sqrt m * ((n : ℝ) * c) ^ 2 * t ^ 2 := by ring
  · rw [Asymptotics.isBigO_iff]
    refine ⟨20 * (1 + Real.sqrt m) * ((n : ℝ) * c) ^ 2 * ‖A‖, ?_⟩
    filter_upwards [eventually_ray_nonneg_lt_one_scaled_loo hc_h hc_l m n, hρ, hσQ] with
      t ⟨ht0, ht1, hl0, hl1, hnmu⟩ hρt hσQt
    have hfo := (mpHouseholderQR_loo_first_order hnm A ht0 ht1 hl0 hl1 hnmu hρt hσQt).2.1
    rw [hmu_eq t] at hfo
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _),
      abs_of_nonneg (sq_nonneg t)]
    calc max 0
          (‖A - mpHouseholderQHat hnm A (ρ t) (σQ t) * mpHouseholderR hnm A (ρ t)‖ -
            (n : ℝ) * (1 + Real.sqrt m) *
              ((4 * (m : ℝ) + 4) * (c_h * t) + (4 * (m : ℝ) + 25) * (c_l * t)) * ‖A‖)
        ≤ 20 * (1 + Real.sqrt m) * ((n : ℝ) * (c * t)) ^ 2 * ‖A‖ :=
          max_le (by positivity) (by linarith)
      _ = 20 * (1 + Real.sqrt m) * ((n : ℝ) * c) ^ 2 * ‖A‖ * t ^ 2 := by ring
  · rw [Asymptotics.isBigO_iff]
    refine ⟨29 * (m : ℝ) * ((n : ℝ) * c) ^ 2, ?_⟩
    filter_upwards [eventually_ray_nonneg_lt_one_scaled_loo hc_h hc_l m n, hρ, hσQ] with
      t ⟨ht0, ht1, hl0, hl1, hnmu⟩ hρt hσQt
    have hfo := (mpHouseholderQR_loo_first_order hnm A ht0 ht1 hl0 hl1 hnmu hρt hσQt).2.2
    rw [hmu_eq t] at hfo
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _),
      abs_of_nonneg (sq_nonneg t)]
    calc max 0
          (‖(mpHouseholderQHat hnm A (ρ t) (σQ t))ᵀ * mpHouseholderQHat hnm A (ρ t) (σQ t) - 1‖ -
            2 * (n : ℝ) * Real.sqrt m *
              ((4 * (m : ℝ) + 4) * (c_h * t) + (4 * (m : ℝ) + 25) * (c_l * t)))
        ≤ 29 * (m : ℝ) * ((n : ℝ) * (c * t)) ^ 2 := max_le (by positivity) (by linarith)
      _ = 29 * (m : ℝ) * ((n : ℝ) * c) ^ 2 * t ^ 2 := by ring

end LOOFirstOrder

/-! ### 4. Concrete IEEE-754 fp32/fp16 benchmark check on `Matrix (Fin 3) (Fin 2) ℝ` -/

section BenchmarkQRAndLOO
open scoped Matrix.Norms.Frobenius

/-- For `m = 3, n = 2` and IEEE-754 fp32/fp16 unit roundoffs, the first-order smallness condition
`2 * muMixed fp32UnitRoundoff fp16UnitRoundoff (4 * 3 + 4) (4 * 3 + 25) ≤ 1 / 4` holds. -/
theorem fp32_fp16_qr_muMixed_benchmark_le_quarter :
    (2 : ℝ) * FloatingPoint.muMixed fp32UnitRoundoff fp16UnitRoundoff
      (4 * 3 + 4) (4 * 3 + 25) ≤ 1 / 4 := by
  rw [FloatingPoint.muMixed_def, fp32UnitRoundoff_eq, fp16UnitRoundoff_eq]; norm_num

/-- Joint non-vacuity benchmark instantiation of the backward-error, orthogonality-error, residual,
and loss-of-orthogonality bounds on a concrete rank-2 matrix `A : Matrix (Fin 3) (Fin 2) ℝ` with
nontrivial IEEE-754 fp32/fp16 rounding schedules `ρ ≠ 0` and `σQ ≠ 0`. -/
theorem benchmark_fin_three_two_qr_and_loo :
    let A : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℝ) else if i.1 = 0 ∧ j.1 = 1 then 1 else 0
    let h23 : (2 : ℕ) ≤ 3 := by decide
    let μ := FloatingPoint.muMixed fp32UnitRoundoff fp16UnitRoundoff (4 * 3 + 4) (4 * 3 + 25)
    let lin := (4 * (3 : ℝ) + 4) * fp32UnitRoundoff + (4 * (3 : ℝ) + 25) * fp16UnitRoundoff
    ∃ (ρ : QRRound 3 2) (σQ : QRound 3 2),
      ρ ≠ QRRound.zero 3 2 ∧ σQ ≠ QRound.zero 3 2 ∧
      let Q := mpHouseholderExactQ h23 A ρ
      let Q_hat := mpHouseholderQHat h23 A ρ σQ
      let R_hat := mpHouseholderR h23 A ρ
      let ΔA := mpHouseholderBackwardError h23 A ρ
      A + ΔA = Q * R_hat ∧
        Q ∈ Matrix.unitaryGroup (Fin 3) ℝ ∧
        R_hat.IsUpperTrapezoidal ∧
        ‖ΔA‖ ≤ ((1 + epsilonMp fp32UnitRoundoff fp16UnitRoundoff 3) ^ 2 - 1) * ‖A‖ ∧
        ‖ΔA‖ ≤ (2 * lin + 9 * (2 * μ) ^ 2) * ‖A‖ ∧
        ‖Q_hat - Q‖ ≤ Real.sqrt 3 * ((1 + epsilonMp fp32UnitRoundoff fp16UnitRoundoff 3) ^ 2 - 1) ∧
        ‖Q_hat - Q‖ ≤ 2 * Real.sqrt 3 * lin + 9 * Real.sqrt 3 * (2 * μ) ^ 2 ∧
        ‖A - Q_hat * R_hat‖ ≤
          ((1 + epsilonMp fp32UnitRoundoff fp16UnitRoundoff 3) ^ 2 - 1) *
            (1 + Real.sqrt 3 * (1 + epsilonMp fp32UnitRoundoff fp16UnitRoundoff 3) ^ 2) * ‖A‖ ∧
        ‖A - Q_hat * R_hat‖ ≤
          (2 * (1 + Real.sqrt 3) * lin + 20 * (1 + Real.sqrt 3) * (2 * μ) ^ 2) * ‖A‖ ∧
        ‖Q_hatᵀ * Q_hat - 1‖ ≤
          2 * Real.sqrt 3 * ((1 + epsilonMp fp32UnitRoundoff fp16UnitRoundoff 3) ^ 2 - 1) +
            (3 : ℝ) * ((1 + epsilonMp fp32UnitRoundoff fp16UnitRoundoff 3) ^ 2 - 1) ^ 2 ∧
        ‖Q_hatᵀ * Q_hat - 1‖ ≤ 2 * 2 * Real.sqrt 3 * lin + 29 * 3 * (2 * μ) ^ 2 := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℝ) else if i.1 = 0 ∧ j.1 = 1 then 1 else 0
  have h23 : (2 : ℕ) ≤ 3 := by decide
  obtain ⟨ρ, hρ, hρ_ne⟩ := exists_qrRound_boundedBy 3 2
  obtain ⟨σQ, hσQ, hσQ_ne⟩ := exists_qRound_boundedBy h23
  have huh0 := fp32UnitRoundoff_nonneg; have huh1 := fp32UnitRoundoff_lt_one
  have hul0 := fp16UnitRoundoff_nonneg; have hul1 := fp16UnitRoundoff_lt_one
  have hnmu := fp32_fp16_qr_muMixed_benchmark_le_quarter
  obtain ⟨hEq, hQ, hR, _, hqr_all⟩ :=
    mpHouseholderQR_backwardError_all_orders h23 A huh0 huh1 hul0 hul1 hρ
  obtain ⟨_, hqr_fo⟩ :=
    mpHouseholderQR_backwardError_first_order h23 A huh0 huh1 hul0 hul1 hnmu hρ
  obtain ⟨hq_all, hres_all, hloo_all⟩ :=
    mpHouseholderQR_loo_all_orders h23 A huh0 huh1 hul0 hul1 hρ hσQ
  obtain ⟨hq_fo, hres_fo, hloo_fo⟩ :=
    mpHouseholderQR_loo_first_order h23 A huh0 huh1 hul0 hul1 hnmu hρ hσQ
  refine ⟨ρ, σQ, hρ_ne, hσQ_ne, hEq, hQ, hR, hqr_all, hqr_fo, hq_all, hq_fo,
    hres_all, hres_fo, hloo_all, hloo_fo⟩

end BenchmarkQRAndLOO

end Papers.arxiv_2610_38537
