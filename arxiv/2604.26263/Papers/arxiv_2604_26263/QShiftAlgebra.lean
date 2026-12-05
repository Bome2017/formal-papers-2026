module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sangjin Lee, Sangkook Choi, "qSHIFT: An
   Adaptive Sampling Protocol for Higher-Order Quantum Simulation", arXiv:2604.26263,
   https://arxiv.org/abs/2604.26263. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2604_26263.DiagSubst

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact qSHIFT Linear-System Theory and Multi-Round Error Parity Law

Proves the algebraic core of the qSHIFT protocol (`arXiv:2604.26263`, Section 3, Algorithm 1,
and Appendix B.1):

1. Closed-form quasi-probability solution `qshiftQuasiProb y r hist` matching all `∑_{d=0}^r L^d`
   moment equations of orders `0, 1, …, r` simultaneously for any `L`, `r`, normalized weights `y`,
   and arbitrary prior history `hist`.
2. Uniqueness from the `L^r` order-`r` equations alone and invertibility (`IsUnit det`) of the
   `L^r × L^r` order-`r` system matrix (Appendix B.1 counting argument, `main.tex:172, 545–584`).
3. Multi-round adaptive qSHIFT chain (`qshiftMultiRoundWeight`, `qshiftMultiRoundFPS`) and the
   exact degree-`(r + 1)` antipode recurrence (`δ_{k+1} = δ₁ - S(δ_k)`), yielding:
   - for **even `r`**: `δ_k = k · δ₁` (leading error `Θ((λ t)^{r+1} / N^r)` matching Table 1);
   - for **odd `r`**: `δ_k = (k % 2) · δ₁` (leading error `O((λ t)^{r+1} / N^{r+1})`, vanishing
     at degree `r + 1` whenever the round count `k = N / r` is even).

## Main definitions

* `Papers.arxiv_2604_26263.qshiftQuasiProb`: closed-form qSHIFT quasi-probabilities.
* `Papers.arxiv_2604_26263.qshiftRoundFPS`: single-round qSHIFT formal power series.
* `Papers.arxiv_2604_26263.qshiftDegMatrix`: `L^r × L^r` degree-`r` coefficient matrix.
* `Papers.arxiv_2604_26263.qshiftMultiRoundWeight`, `qshiftMultiRoundFPS`: multi-round adaptive
  ensemble weights and series.

## Main results

* `Papers.arxiv_2604_26263.qshiftRoundFPS_matches_up_to`
* `Papers.arxiv_2604_26263.qshiftQuasiProb_sum_eq_one`
* `Papers.arxiv_2604_26263.qshiftQuasiProb_unique_of_deg_eq`
* `Papers.arxiv_2604_26263.qshiftDegMatrix_isUnit_det`
* `Papers.arxiv_2604_26263.qshiftMultiRoundFPS_matches_up_to`
* `Papers.arxiv_2604_26263.qshiftMultiRoundFPS_err_even`
* `Papers.arxiv_2604_26263.qshiftMultiRoundFPS_err_odd`
-/

public section

namespace Papers.arxiv_2604_26263

open scoped BigOperators

/-! ### Exact qSHIFT quasi-probability distribution: existence, uniqueness & `L^r` rank -/

/-- Closed-form solution of the qSHIFT linear system for a round of size `r`, normalized weights
`y` (`∑ y_i = 1`), and prior outer-to-inner history `hist`:
`p_{\vec{s}} = [X_{\vec{s}}] Φ⁻¹(exp((r + |hist|) ∑ y_i X_i) · exp(-X_{hist}))`. -/
noncomputable def qshiftQuasiProb {L : ℕ} (y : Fin L → ℝ) (r : ℕ) (hist : List (Fin L))
    (s : Fin r → Fin L) : ℝ :=
  substDiag cLog
    (fpsMul (expTarget (((r + hist.length : ℕ) : ℝ) • y)) (expNegSeq hist))
    (List.ofFn s)

theorem qshiftQuasiProb_eq {L : ℕ} (y : Fin L → ℝ) (r : ℕ) (hist : List (Fin L))
    (s : Fin r → Fin L) :
    qshiftQuasiProb y r hist s =
      substDiag cLog
        (fpsMul (expTarget (((r + hist.length : ℕ) : ℝ) • y)) (expNegSeq hist))
        (List.ofFn s) := by
  rfl

/-- Single-round qSHIFT ensemble operator series `∑_{\vec{s}} p_{\vec{s}} expSeq(\vec{s})`. -/
noncomputable def qshiftRoundFPS {L : ℕ} (y : Fin L → ℝ) (r : ℕ) (hist : List (Fin L)) :
    NoncommFPS L :=
  ∑ s : Fin r → Fin L, qshiftQuasiProb y r hist s • expSeq (List.ofFn s)

theorem qshiftRoundFPS_eq {L : ℕ} (y : Fin L → ℝ) (r : ℕ) (hist : List (Fin L)) :
    qshiftRoundFPS y r hist =
      ∑ s : Fin r → Fin L, qshiftQuasiProb y r hist s • expSeq (List.ofFn s) := by
  rfl

/-- Linear projection `L_r(F) = ∑_{\vec{s} ∈ [L]^r} ([X_{\vec{s}}] Φ⁻¹(F)) expSeq(\vec{s})`. -/
noncomputable def qshiftLinearOp {L : ℕ} (r : ℕ) (F : NoncommFPS L) : NoncommFPS L :=
  ∑ s : Fin r → Fin L, substDiag cLog F (List.ofFn s) • expSeq (List.ofFn s)

theorem qshiftRoundFPS_eq_qshiftLinearOp {L : ℕ} (y : Fin L → ℝ) (r : ℕ) (hist : List (Fin L)) :
    qshiftRoundFPS y r hist =
      qshiftLinearOp r (fpsMul (expTarget (((r + hist.length : ℕ) : ℝ) • y)) (expNegSeq hist)) := by
  rfl

theorem qshiftLinearOp_add {L : ℕ} (r : ℕ) (F G : NoncommFPS L) :
    qshiftLinearOp r (F + G) = qshiftLinearOp r F + qshiftLinearOp r G := by
  simp only [qshiftLinearOp, substDiag_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem qshiftLinearOp_smul {L : ℕ} (r : ℕ) (c : ℝ) (F : NoncommFPS L) :
    qshiftLinearOp r (c • F) = c • qshiftLinearOp r F := by
  simp only [qshiftLinearOp, substDiag_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
    ← Finset.smul_sum]

theorem qshiftLinearOp_congr_le {L : ℕ} (r : ℕ) {F G : NoncommFPS L}
    (hFG : ∀ w, w.length ≤ r → F w = G w) :
    qshiftLinearOp r F = qshiftLinearOp r G := by
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [substDiag_congr_le cLog hFG (List.ofFn s) (by simp)]

theorem qshiftLinearOp_matches_of_delDeriv {L r : ℕ} {F : NoncommFPS L}
    (hF : delDeriv F = (r : ℝ) • F) :
    ∀ w, w.length ≤ r → qshiftLinearOp r F w = F w := by
  set U : NoncommFPS L := ∑ s : Fin r → Fin L,
    substDiag cLog F (List.ofFn s) • fpsProd ((List.ofFn s).map (fun i ↦ fpsOne + fpsSingle i))
  have hU_exp : substDiag cExp U = qshiftLinearOp r F := by
    simp only [U, substDiag_sum, substDiag_smul, substDiag_cExp_prod_one_add_single, qshiftLinearOp]
  have hW_del : tildeDel (U - substDiag cLog F) = (r : ℝ) • (U - substDiag cLog F) := by
    have h1 : substDiag cExp (U - substDiag cLog F) = qshiftLinearOp r F - F := by
      rw [substDiag_sub, hU_exp, substDiag_cExp_cLog]
    have h2 : delDeriv (qshiftLinearOp r F - F) = (r : ℝ) • (qshiftLinearOp r F - F) := by
      rw [delDeriv_sub, hF, qshiftLinearOp, delDeriv_sum]
      have hterm : ∀ s : Fin r → Fin L,
          delDeriv (substDiag cLog F (List.ofFn s) • expSeq (List.ofFn s)) =
            (r : ℝ) • (substDiag cLog F (List.ofFn s) • expSeq (List.ofFn s)) := by
        intro s
        rw [delDeriv_smul, delDeriv_expSeq, List.length_ofFn, smul_comm]
      rw [Finset.sum_congr rfl fun s _ ↦ hterm s, ← Finset.smul_sum, smul_sub]
    have h3 : substDiag cLog (delDeriv (substDiag cExp (U - substDiag cLog F))) =
        (r : ℝ) • (U - substDiag cLog F) := by
      rw [h1, h2, substDiag_smul, ← h1, substDiag_cLog_cExp]
    rw [delDeriv_substDiag_cExp, substDiag_cLog_cExp] at h3
    exact h3
  have hW_deg_r : ∀ w, w.length = r → (U - substDiag cLog F) w = 0 := by
    intro w hw
    simp only [U, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (fun j : Fin r ↦ w[j.1]'(by omega))]
    · have hof : List.ofFn (fun j : Fin r ↦ w[j.1]'(by omega)) = w :=
        List.ext_getElem (by simp [hw]) fun j _ _ ↦ by simp
      rw [hof, prod_one_add_single_apply_of_length_eq w w rfl]
      simp
    · intro s _ hs
      rw [prod_one_add_single_apply_of_length_eq (List.ofFn s) w (by simp [hw])]
      have hne : w ≠ List.ofFn s := by
        intro h; apply hs; funext j
        have := congr_arg (fun l ↦ l[j.1]?) h
        have hj : j.1 < w.length := by omega
        simpa [hj] using this.symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hW_zero : ∀ w, w.length ≤ r → (U - substDiag cLog F) w = 0 :=
    eq_zero_le_of_tildeDel_eq_smul hW_del hW_deg_r
  intro w hw
  have hsub : substDiag cExp (U - substDiag cLog F) w = 0 := by
    rw [substDiag_congr_le cExp (g := 0) hW_zero w hw, substDiag_zero]
    rfl
  rw [substDiag_sub, hU_exp, substDiag_cExp_cLog, Pi.sub_apply, sub_eq_zero] at hsub
  exact hsub

/-- **Fundamental qSHIFT Existence & Order-`r` Moment-Matching Theorem**
(Section 3, Algorithm 1, Appendix B.1):
for any `L`, round size `r`, normalized weights `y` (`∑ y_i = 1`), and arbitrary prior history
`hist`, `qshiftQuasiProb y r hist` satisfies ALL `∑_{d=0}^r L^d` moment-matching equations of
orders `0, 1, …, r` simultaneously. -/
theorem qshiftRoundFPS_matches_up_to {L r : ℕ} {y : Fin L → ℝ} (hy : ∑ i : Fin L, y i = 1)
    (hist : List (Fin L)) :
    ∀ w, w.length ≤ r →
      fpsMul (qshiftRoundFPS y r hist) (expSeq hist) w =
        expTarget (((r + hist.length : ℕ) : ℝ) • y) w := by
  set F : NoncommFPS L :=
    fpsMul (expTarget (((r + hist.length : ℕ) : ℝ) • y)) (expNegSeq hist)
  have hF_del : delDeriv F = (r : ℝ) • F := by
    rw [delDeriv_fpsMul, delDeriv_expTarget hy, delDeriv_expNegSeq, fpsMul_smul_left,
      fpsMul_smul_right]
    funext w
    simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add]
    ring
  have hmatch := qshiftLinearOp_matches_of_delDeriv hF_del
  intro w hw
  rw [qshiftRoundFPS_eq_qshiftLinearOp]
  calc
    fpsMul (qshiftLinearOp r F) (expSeq hist) w
        = fpsMul F (expSeq hist) w :=
      fpsMul_congr_le hmatch (fun _ _ ↦ rfl) w hw
    _ = expTarget (((r + hist.length : ℕ) : ℝ) • y) w := by
      rw [fpsMul_assoc, fpsMul_expNegSeq_expSeq, fpsMul_one_right]

/-- Normalization (`q = 0` equation, Algorithm 1 line 335):
`∑_{\vec{s}} p_{\vec{s}} = 1` for every round size `r`, normalized weights `y`, and history. -/
theorem qshiftQuasiProb_sum_eq_one {L r : ℕ} {y : Fin L → ℝ} (hy : ∑ i : Fin L, y i = 1)
    (hist : List (Fin L)) :
    ∑ s : Fin r → Fin L, qshiftQuasiProb y r hist s = 1 := by
  have h0 := qshiftRoundFPS_matches_up_to hy hist [] (Nat.zero_le r)
  simp only [qshiftRoundFPS, fpsMul_apply, List.length_nil, Nat.zero_add, Finset.sum_range_one,
    List.take_nil, List.drop_nil, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, expSeq_apply_nil,
    mul_one, expTarget_nil] at h0
  exact h0

/-- **Uniqueness & Exact `L^r`-Equation Reduction Theorem** (Appendix B.1, `main.tex:545–584`):
if `r ≥ 1`, any coefficient assignment `p : (Fin r → Fin L) → ℝ` satisfying ONLY the `L^r`
degree-`r` moment equations automatically equals `qshiftQuasiProb y r hist`. -/
theorem qshiftQuasiProb_unique_of_deg_eq {L r : ℕ} (hr : 1 ≤ r) {y : Fin L → ℝ}
    (hy : ∑ i : Fin L, y i = 1) (hist : List (Fin L)) (p : (Fin r → Fin L) → ℝ)
    (hp : ∀ w : List (Fin L), w.length = r →
      fpsMul (∑ s : Fin r → Fin L, p s • expSeq (List.ofFn s)) (expSeq hist) w =
        expTarget (((r + hist.length : ℕ) : ℝ) • y) w) :
    p = qshiftQuasiProb y r hist := by
  set d : (Fin r → Fin L) → ℝ := fun s ↦ p s - qshiftQuasiProb y r hist s
  set D : NoncommFPS L := ∑ s : Fin r → Fin L, d s • expSeq (List.ofFn s)
  have hD_deg_r : ∀ w, w.length = r → fpsMul D (expSeq hist) w = 0 := by
    intro w hw
    have hD_eq : D = (∑ s : Fin r → Fin L, p s • expSeq (List.ofFn s)) -
        qshiftRoundFPS y r hist := by
      simp only [D, d, qshiftRoundFPS, sub_smul, Finset.sum_sub_distrib]
    rw [hD_eq, fpsMul_sub_left, Pi.sub_apply, hp w hw,
      qshiftRoundFPS_matches_up_to hy hist w (le_of_eq hw), sub_self]
  have hD_del : delDeriv (fpsMul D (expSeq hist)) =
      (((r + hist.length : ℕ) : ℝ)) • fpsMul D (expSeq hist) := by
    rw [delDeriv_fpsMul, delDeriv_expSeq, fpsMul_smul_right]
    have hD1 : delDeriv D = (r : ℝ) • D := by
      simp only [D, delDeriv_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [delDeriv_smul, delDeriv_expSeq, List.length_ofFn, smul_comm]
    rw [hD1, fpsMul_smul_left]
    funext w
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add]
    ring
  have hm_ne : (((r + hist.length : ℕ) : ℝ)) ≠ 0 := by positivity
  have hDhist_zero : ∀ w, w.length ≤ r → fpsMul D (expSeq hist) w = 0 :=
    eq_zero_le_of_delDeriv_eq_smul hm_ne hD_del hD_deg_r
  have hD_zero : ∀ w, w.length ≤ r → D w = 0 := by
    intro w hw
    have h1 := fpsMul_congr_le (f₂ := 0) (g₁ := expNegSeq hist) hDhist_zero (fun _ _ ↦ rfl) w hw
    rw [fpsMul_assoc, fpsMul_expSeq_expNegSeq, fpsMul_one_right, fpsMul_zero_left] at h1
    exact h1
  have hD_log : ∀ w, w.length = r → substDiag cLog D w = 0 := by
    intro w hw
    rw [substDiag_congr_le cLog (g := 0) hD_zero w (le_of_eq hw), substDiag_zero]
    rfl
  funext s
  have hs := hD_log (List.ofFn s) (List.length_ofFn)
  have hD_log_eq : substDiag cLog D =
      ∑ t : Fin r → Fin L, d t • fpsProd ((List.ofFn t).map (fun i ↦ fpsOne + fpsSingle i)) := by
    simp only [D, substDiag_sum, substDiag_smul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← substDiag_cExp_prod_one_add_single, substDiag_cLog_cExp]
  rw [hD_log_eq] at hs
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hs
  rw [Finset.sum_eq_single s] at hs
  · rw [prod_one_add_single_apply_of_length_eq _ _ rfl] at hs
    simp only [↓reduceIte, mul_one, d, sub_eq_zero] at hs
    exact hs
  · intro t _ hts
    rw [prod_one_add_single_apply_of_length_eq _ _ (by simp)]
    have hne : List.ofFn s ≠ List.ofFn t := fun h ↦ hts (List.ofFn_injective h).symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ s) h

/-- The `L^r × L^r` coefficient matrix of the order-`r` qSHIFT linear system
(`main.tex:172, 545–584`), indexed by words `w` and sequences `s : Fin r → Fin L`. -/
noncomputable def qshiftDegMatrix (L r : ℕ) (hist : List (Fin L)) :
    Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ :=
  Matrix.of fun w s ↦ expSeq (List.ofFn s ++ hist) (List.ofFn w)

/-- Injectivity of the `L^r × L^r` degree-`r` qSHIFT linear system for any `L`, `r ≥ 1`, and
arbitrary history `hist`. -/
theorem qshiftDegMatrix_mulVec_injective (L r : ℕ) (hr : 1 ≤ r) (hist : List (Fin L)) :
    Function.Injective (qshiftDegMatrix L r hist).mulVec := by
  intro p₁ p₂ h
  set d : (Fin r → Fin L) → ℝ := fun s ↦ p₁ s - p₂ s
  set D : NoncommFPS L := ∑ s : Fin r → Fin L, d s • expSeq (List.ofFn s)
  have hD_deg_r : ∀ w, w.length = r → fpsMul D (expSeq hist) w = 0 := by
    intro w hw
    set wf : Fin r → Fin L := fun j ↦ w[j.1]'(by omega)
    have hwf : List.ofFn wf = w := List.ext_getElem (by simp [hw]) fun j _ _ ↦ by simp [wf]
    have hrow := congr_fun h wf
    simp only [Matrix.mulVec, dotProduct, qshiftDegMatrix, Matrix.of_apply, expSeq_append] at hrow
    rw [← hwf, fpsMul_finset_sum_left]
    simp only [d, Finset.sum_apply, fpsMul_smul_left, Pi.smul_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib, sub_eq_zero]
    simpa [mul_comm] using hrow
  have hD_del : delDeriv (fpsMul D (expSeq hist)) =
      (((r + hist.length : ℕ) : ℝ)) • fpsMul D (expSeq hist) := by
    rw [delDeriv_fpsMul, delDeriv_expSeq, fpsMul_smul_right]
    have hD1 : delDeriv D = (r : ℝ) • D := by
      simp only [D, delDeriv_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [delDeriv_smul, delDeriv_expSeq, List.length_ofFn, smul_comm]
    rw [hD1, fpsMul_smul_left]
    funext w
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add]
    ring
  have hm_ne : (((r + hist.length : ℕ) : ℝ)) ≠ 0 := by positivity
  have hDhist_zero : ∀ w, w.length ≤ r → fpsMul D (expSeq hist) w = 0 :=
    eq_zero_le_of_delDeriv_eq_smul hm_ne hD_del hD_deg_r
  have hD_zero : ∀ w, w.length ≤ r → D w = 0 := by
    intro w hw
    have h1 := fpsMul_congr_le (f₂ := 0) (g₁ := expNegSeq hist) hDhist_zero (fun _ _ ↦ rfl) w hw
    rw [fpsMul_assoc, fpsMul_expSeq_expNegSeq, fpsMul_one_right, fpsMul_zero_left] at h1
    exact h1
  have hD_log_eq : substDiag cLog D =
      ∑ t : Fin r → Fin L, d t • fpsProd ((List.ofFn t).map (fun i ↦ fpsOne + fpsSingle i)) := by
    simp only [D, substDiag_sum, substDiag_smul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← substDiag_cExp_prod_one_add_single, substDiag_cLog_cExp]
  funext s
  have hs : substDiag cLog D (List.ofFn s) = 0 := by
    rw [substDiag_congr_le cLog (g := 0) hD_zero (List.ofFn s) (by simp), substDiag_zero]
    rfl
  rw [hD_log_eq] at hs
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hs
  rw [Finset.sum_eq_single s] at hs
  · rw [prod_one_add_single_apply_of_length_eq _ _ rfl] at hs
    simp only [↓reduceIte, mul_one, d, sub_eq_zero] at hs
    exact hs
  · intro t _ hts
    rw [prod_one_add_single_apply_of_length_eq _ _ (by simp)]
    have hne : List.ofFn s ≠ List.ofFn t := fun h' ↦ hts (List.ofFn_injective h').symm
    simp [hne]
  · intro h'; exact absurd (Finset.mem_univ s) h'

/-- **Exact `L^r` Linear Independence Theorem** (Appendix B.1, `main.tex:172, 545–584`):
the `L^r × L^r` order-`r` qSHIFT matrix has unit (nonzero) determinant for every `L`, `r ≥ 1`,
and arbitrary history `hist`. -/
theorem qshiftDegMatrix_isUnit_det (L r : ℕ) (hr : 1 ≤ r) (hist : List (Fin L)) :
    IsUnit (qshiftDegMatrix L r hist).det := by
  have hinj := qshiftDegMatrix_mulVec_injective L r hr hist
  exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)

/-! ### Reversal symmetry and multi-round adaptive qSHIFT error parity law -/

/-- Single-round qSHIFT (`hist = []`) is reversal-symmetric:
`p_{\mathrm{rev}(\vec{s})} = p_{\vec{s}}` and
`(qshiftRoundFPS y r []) w.reverse = (qshiftRoundFPS y r []) w`. -/
theorem qshiftSingleRound_reverse_symm {L r : ℕ} (y : Fin L → ℝ) (w : List (Fin L)) :
    qshiftRoundFPS y r [] w.reverse = qshiftRoundFPS y r [] w := by
  have htar : reverseFPS (expTarget ((r : ℝ) • y)) = expTarget ((r : ℝ) • y) := by
    funext u
    simp only [reverseFPS_apply, expTarget_apply, List.length_reverse, List.map_reverse,
      List.prod_reverse]
  have hF : reverseFPS (fpsMul (expTarget (((r + ([] : List (Fin L)).length : ℕ) : ℝ) • y))
      (expNegSeq [])) =
      fpsMul (expTarget (((r + ([] : List (Fin L)).length : ℕ) : ℝ) • y)) (expNegSeq []) := by
    simp only [List.length_nil, add_zero, expNegSeq_nil, fpsMul_one_right, htar]
  have hof_rev : ∀ s : Fin r → Fin L,
      List.ofFn (fun j : Fin r ↦ s j.rev) = (List.ofFn s).reverse := by
    intro s
    refine List.ext_getElem (by simp) fun j _ _ ↦ ?_
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    congr 1
    ext
    simp only [Fin.val_rev]
    omega
  have hp_rev : ∀ s : Fin r → Fin L,
      qshiftQuasiProb y r [] (fun j ↦ s j.rev) = qshiftQuasiProb y r [] s := by
    intro s
    simp only [qshiftQuasiProb, hof_rev s, ← reverseFPS_apply, reverseFPS_substDiag, hF]
  simp only [qshiftRoundFPS, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_nbij'
    (fun s : Fin r → Fin L ↦ fun j ↦ s j.rev)
    (fun s : Fin r → Fin L ↦ fun j ↦ s j.rev)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun s _ ↦ by funext j; simp)
    (fun s _ ↦ by funext j; simp)
    (fun s _ ↦ ?_)
  rw [hp_rev s, hof_rev s, ← reverseFPS_expSeq, reverseFPS_apply]

/-- Concatenates `k` rounds of length `r` in outer-to-inner order: round `k - 1` is outermost
(leftmost), round `0` is innermost (rightmost). -/
def concatRounds {L r : ℕ} : ∀ {k : ℕ}, (Fin k → Fin r → Fin L) → List (Fin L)
  | 0, _ => []
  | k + 1, seqs => List.ofFn (seqs (Fin.last k)) ++ concatRounds (fun j ↦ seqs j.castSucc)

theorem concatRounds_length {L r : ℕ} :
    ∀ {k : ℕ} (seqs : Fin k → Fin r → Fin L), (concatRounds seqs).length = k * r
  | 0, _ => by simp [concatRounds]
  | k + 1, seqs => by
    simp only [concatRounds, List.length_append, List.length_ofFn, concatRounds_length]
    ring

/-- Multi-round adaptive qSHIFT weight `∏_{p=1}^k p^{(p)}_{\vec{s}^{(p)} \mid \text{hist}}`
for `k` rounds of size `r` (`main.tex:525`). -/
noncomputable def qshiftMultiRoundWeight {L : ℕ} (y : Fin L → ℝ) (r : ℕ) :
    ∀ (k : ℕ), (Fin k → Fin r → Fin L) → ℝ
  | 0, _ => 1
  | k + 1, seqs =>
    let prev : Fin k → Fin r → Fin L := fun j ↦ seqs j.castSucc
    qshiftMultiRoundWeight y r k prev *
      qshiftQuasiProb y r (concatRounds prev) (seqs (Fin.last k))

/-- Multi-round adaptive qSHIFT ensemble series after `k` rounds of size `r` (`N = k * r`). -/
noncomputable def qshiftMultiRoundFPS {L : ℕ} (y : Fin L → ℝ) (r k : ℕ) : NoncommFPS L :=
  ∑ seqs : Fin k → Fin r → Fin L,
    qshiftMultiRoundWeight y r k seqs • expSeq (concatRounds seqs)

theorem qshiftMultiRoundFPS_eq {L : ℕ} (y : Fin L → ℝ) (r k : ℕ) :
    qshiftMultiRoundFPS y r k =
      ∑ seqs : Fin k → Fin r → Fin L,
        qshiftMultiRoundWeight y r k seqs • expSeq (concatRounds seqs) := by
  rfl

private theorem sum_fin_succ_pi {α : Type*} [Fintype α] {k : ℕ} {β : Type*} [AddCommMonoid β]
    (F : (Fin (k + 1) → α) → β) :
    ∑ seqs : Fin (k + 1) → α, F seqs =
      ∑ prev : Fin k → α, ∑ cur : α, F (Fin.snoc prev cur) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij'
    (fun seqs ↦ (fun j : Fin k ↦ seqs j.castSucc, seqs (Fin.last k)))
    (fun p ↦ Fin.snoc p.1 p.2)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun seqs _ ↦ by
      funext j
      refine Fin.lastCases ?_ ?_ j <;> simp)
    (fun p _ ↦ by ext j <;> simp)
    (fun seqs _ ↦ by
      congr 1
      funext j
      refine Fin.lastCases ?_ ?_ j <;> simp)

theorem qshiftMultiRoundWeight_sum_eq_one {L r : ℕ} {y : Fin L → ℝ} (hy : ∑ i : Fin L, y i = 1)
    (k : ℕ) :
    ∑ seqs : Fin k → Fin r → Fin L, qshiftMultiRoundWeight y r k seqs = 1 := by
  induction k with
  | zero => simp [qshiftMultiRoundWeight]
  | succ k ih =>
    rw [sum_fin_succ_pi]
    have hinner : ∀ prev : Fin k → Fin r → Fin L,
        ∑ cur : Fin r → Fin L, qshiftMultiRoundWeight y r (k + 1) (Fin.snoc prev cur) =
          qshiftMultiRoundWeight y r k prev := by
      intro prev
      have heq : ∀ cur : Fin r → Fin L,
          qshiftMultiRoundWeight y r (k + 1) (Fin.snoc prev cur) =
            qshiftMultiRoundWeight y r k prev * qshiftQuasiProb y r (concatRounds prev) cur := by
        intro cur
        simp only [qshiftMultiRoundWeight, Fin.snoc_castSucc, Fin.snoc_last]
      simp_rw [heq, ← Finset.mul_sum, qshiftQuasiProb_sum_eq_one hy, mul_one]
    simp_rw [hinner]
    exact ih

theorem qshiftMultiRoundFPS_zero {L r : ℕ} (y : Fin L → ℝ) :
    qshiftMultiRoundFPS y r 0 = fpsOne := by
  simp [qshiftMultiRoundFPS, qshiftMultiRoundWeight, concatRounds]

theorem qshiftMultiRoundFPS_succ {L r : ℕ} (y : Fin L → ℝ) (k : ℕ) :
    qshiftMultiRoundFPS y r (k + 1) =
      ∑ prev : Fin k → Fin r → Fin L,
        qshiftMultiRoundWeight y r k prev •
          fpsMul (qshiftRoundFPS y r (concatRounds prev)) (expSeq (concatRounds prev)) := by
  rw [qshiftMultiRoundFPS, sum_fin_succ_pi]
  refine Finset.sum_congr rfl fun prev _ ↦ ?_
  have hcur : ∀ cur : Fin r → Fin L,
      qshiftMultiRoundWeight y r (k + 1) (Fin.snoc prev cur) •
          expSeq (concatRounds (Fin.snoc prev cur)) =
        qshiftMultiRoundWeight y r k prev •
          (qshiftQuasiProb y r (concatRounds prev) cur •
            fpsMul (expSeq (List.ofFn cur)) (expSeq (concatRounds prev))) := by
    intro cur
    simp only [qshiftMultiRoundWeight, concatRounds, Fin.snoc_castSucc, Fin.snoc_last,
      expSeq_append, mul_smul]
  simp_rw [hcur, ← Finset.smul_sum, qshiftRoundFPS, fpsMul_finset_sum_left, fpsMul_smul_left]

theorem qshiftMultiRoundFPS_one {L r : ℕ} (y : Fin L → ℝ) :
    qshiftMultiRoundFPS y r 1 = qshiftRoundFPS y r [] := by
  rw [qshiftMultiRoundFPS_succ]
  simp [qshiftMultiRoundWeight, concatRounds, fpsMul_one_right]

/-- Multi-round adaptive qSHIFT matches `expTarget ((k * r) • y)` on ALL words of length `≤ r`
for every `k ≥ 1`. -/
theorem qshiftMultiRoundFPS_matches_up_to {L r : ℕ} {y : Fin L → ℝ} (hy : ∑ i : Fin L, y i = 1)
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ w, w.length ≤ r →
      qshiftMultiRoundFPS y r k w = expTarget (((k * r : ℕ) : ℝ) • y) w := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  intro w hw
  rw [qshiftMultiRoundFPS_succ]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ prev : Fin k' → Fin r → Fin L,
      qshiftMultiRoundWeight y r k' prev *
          fpsMul (qshiftRoundFPS y r (concatRounds prev)) (expSeq (concatRounds prev)) w =
        qshiftMultiRoundWeight y r k' prev * expTarget ((((k' + 1) * r : ℕ) : ℝ) • y) w := by
    intro prev
    rw [qshiftRoundFPS_matches_up_to hy (concatRounds prev) w hw, concatRounds_length]
    congr 2
    have hnat : r + k' * r = (k' + 1) * r := by ring
    rw [hnat]
  simp_rw [hterm, ← Finset.sum_mul, qshiftMultiRoundWeight_sum_eq_one hy k', one_mul]

/-- Leading degree-`(r + 1)` error recurrence for multi-round adaptive qSHIFT:
`δ_{k+1} w = δ_1 w - (-1)^{r+1} δ_k w.reverse` for all `w` with `|w| = r + 1`. -/
theorem qshiftMultiRoundFPS_err_recurrence {L r : ℕ} {y : Fin L → ℝ} (hy : ∑ i : Fin L, y i = 1)
    (k : ℕ) (w : List (Fin L)) (hw : w.length = r + 1) :
    (qshiftMultiRoundFPS y r (k + 1) w - expTarget ((((k + 1) * r : ℕ) : ℝ) • y) w) =
      (qshiftMultiRoundFPS y r 1 w - expTarget (((1 * r : ℕ) : ℝ) • y) w) -
        (-1 : ℝ) ^ (r + 1) *
          (qshiftMultiRoundFPS y r k w.reverse - expTarget (((k * r : ℕ) : ℝ) • y) w.reverse) := by
  have hmul_zero_le : ∀ (R G : NoncommFPS L), (∀ u, u.length ≤ r → R u = 0) →
      G [] = 1 → fpsMul R G w = R w := by
    intro R G hR hG0
    rw [fpsMul_apply, Finset.sum_eq_single w.length]
    · simp [hG0]
    · intro j hj hne
      have hj_le : j ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hlen : (w.take j).length ≤ r := by
        rw [List.length_take, Nat.min_eq_left hj_le]; omega
      rw [hR _ hlen, zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
  have hstep_prev : ∀ prev : Fin k → Fin r → Fin L,
      fpsMul (qshiftRoundFPS y r (concatRounds prev)) (expSeq (concatRounds prev)) w -
          expTarget ((((k + 1) * r : ℕ) : ℝ) • y) w =
        qshiftLinearOp r
          (fpsMul (expTarget ((((k + 1) * r : ℕ) : ℝ) • y))
            (expNegSeq (concatRounds prev))) w -
          fpsMul (expTarget ((((k + 1) * r : ℕ) : ℝ) • y))
            (expNegSeq (concatRounds prev)) w := by
    intro prev
    have hlen : r + (concatRounds prev).length = (k + 1) * r := by
      rw [concatRounds_length]; ring
    set F : NoncommFPS L :=
      fpsMul (expTarget ((((k + 1) * r : ℕ) : ℝ) • y)) (expNegSeq (concatRounds prev))
    have hF_del : delDeriv F = (r : ℝ) • F := by
      rw [delDeriv_fpsMul, delDeriv_expTarget hy, delDeriv_expNegSeq, concatRounds_length,
        fpsMul_smul_left, fpsMul_smul_right]
      funext u
      simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      ring
    have hR0 : ∀ u, u.length ≤ r → (qshiftLinearOp r F - F) u = 0 := by
      intro u hu
      simp only [Pi.sub_apply, sub_eq_zero]
      exact qshiftLinearOp_matches_of_delDeriv hF_del u hu
    have hEq : qshiftRoundFPS y r (concatRounds prev) = qshiftLinearOp r F := by
      rw [qshiftRoundFPS_eq_qshiftLinearOp, hlen]
    have h1 := hmul_zero_le (qshiftLinearOp r F - F) (expSeq (concatRounds prev)) hR0
      (expSeq_apply_nil (concatRounds prev))
    rw [fpsMul_sub_left, Pi.sub_apply, fpsMul_assoc, fpsMul_expNegSeq_expSeq, fpsMul_one_right,
      Pi.sub_apply] at h1
    rw [hEq]
    exact h1
  have havg :
      qshiftMultiRoundFPS y r (k + 1) w - expTarget ((((k + 1) * r : ℕ) : ℝ) • y) w =
        qshiftLinearOp r
          (fpsMul (expTarget ((((k + 1) * r : ℕ) : ℝ) • y))
            (antipode (qshiftMultiRoundFPS y r k))) w -
          fpsMul (expTarget ((((k + 1) * r : ℕ) : ℝ) • y))
            (antipode (qshiftMultiRoundFPS y r k)) w := by
    have hsum1 := qshiftMultiRoundWeight_sum_eq_one (r := r) hy k
    rw [qshiftMultiRoundFPS_succ]
    have hsub :
        (∑ prev : Fin k → Fin r → Fin L,
            qshiftMultiRoundWeight y r k prev •
              fpsMul (qshiftRoundFPS y r (concatRounds prev)) (expSeq (concatRounds prev))) w -
            expTarget ((((k + 1) * r : ℕ) : ℝ) • y) w =
          ∑ prev : Fin k → Fin r → Fin L,
            qshiftMultiRoundWeight y r k prev *
              (fpsMul (qshiftRoundFPS y r (concatRounds prev)) (expSeq (concatRounds prev)) w -
                expTarget ((((k + 1) * r : ℕ) : ℝ) • y) w) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hsum1, one_mul]
    rw [hsub]
    simp_rw [hstep_prev, mul_sub, Finset.sum_sub_distrib]
    have hant : antipode (qshiftMultiRoundFPS y r k) =
        ∑ prev : Fin k → Fin r → Fin L,
          qshiftMultiRoundWeight y r k prev • expNegSeq (concatRounds prev) := by
      simp only [qshiftMultiRoundFPS, antipode_sum, antipode_smul, antipode_expSeq]
    rw [hant, fpsMul_finset_sum_right]
    have hLsum : ∀ (s : Finset (Fin k → Fin r → Fin L))
        (G : (Fin k → Fin r → Fin L) → NoncommFPS L),
        qshiftLinearOp r (∑ prev ∈ s, G prev) = ∑ prev ∈ s, qshiftLinearOp r (G prev) := by
      intro s G
      classical
      induction s using Finset.induction_on with
      | empty => simp [qshiftLinearOp, substDiag_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, qshiftLinearOp_add, ih, Finset.sum_insert ha]
    rw [hLsum]
    simp only [Finset.sum_apply, fpsMul_smul_right, qshiftLinearOp_smul, Pi.smul_apply, smul_eq_mul]
  rw [havg]
  set δk : NoncommFPS L := qshiftMultiRoundFPS y r k - expTarget (((k * r : ℕ) : ℝ) • y)
  have hδk_le : ∀ u, u.length ≤ r → δk u = 0 := by
    intro u hu
    simp only [δk, Pi.sub_apply, sub_eq_zero]
    cases k with
    | zero =>
      rw [qshiftMultiRoundFPS_zero]
      simp only [Nat.zero_mul, Nat.cast_zero, zero_smul, expTarget_apply, fpsOne_apply]
      cases u <;> simp
    | succ k' =>
      exact qshiftMultiRoundFPS_matches_up_to hy (Nat.succ_pos k') u hu
  have hant_split : antipode (qshiftMultiRoundFPS y r k) =
      expTarget (-(((k * r : ℕ) : ℝ) • y)) + antipode δk := by
    have h1 : qshiftMultiRoundFPS y r k = expTarget (((k * r : ℕ) : ℝ) • y) + δk := by
      simp [δk]
    rw [h1, antipode_add, antipode_expTarget]
  have hprod_target :
      fpsMul (expTarget ((((k + 1) * r : ℕ) : ℝ) • y)) (expTarget (-(((k * r : ℕ) : ℝ) • y))) =
        expTarget (((1 * r : ℕ) : ℝ) • y) := by
    have hneg : -(((k * r : ℕ) : ℝ) • y) = (-((k * r : ℕ) : ℝ)) • y := by
      funext i; simp
    rw [hneg, fpsMul_expTarget_smul]
    congr 1
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  have hantδ_le : ∀ u, u.length ≤ r → antipode δk u = 0 := by
    intro u hu
    simp only [antipode_apply, hδk_le u.reverse (by simpa using hu), mul_zero]
  have hprod_antδ_le : ∀ u, u.length ≤ r →
      fpsMul (expTarget ((((k + 1) * r : ℕ) : ℝ) • y)) (antipode δk) u = 0 := by
    intro u hu
    rw [fpsMul_congr_le (g₂ := 0) (fun _ _ ↦ rfl) hantδ_le u hu, fpsMul_zero_right]
    rfl
  have hprod_antδ_w :
      fpsMul (expTarget ((((k + 1) * r : ℕ) : ℝ) • y)) (antipode δk) w = antipode δk w := by
    rw [fpsMul_apply, Finset.sum_eq_single 0]
    · simp
    · intro j hj h0
      have hj_le : j ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hlen : (w.drop j).length ≤ r := by rw [List.length_drop]; omega
      rw [hantδ_le _ hlen, mul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  have hL_zero : qshiftLinearOp r (fpsMul (expTarget ((((k + 1) * r : ℕ) : ℝ) • y))
      (antipode δk)) = 0 := by
    rw [qshiftLinearOp_congr_le r (G := 0) hprod_antδ_le]
    simp [qshiftLinearOp, substDiag_zero]
  rw [hant_split, fpsMul_add_right, hprod_target, qshiftLinearOp_add, hL_zero, add_zero,
    Pi.add_apply, hprod_antδ_w]
  have h1_eq : qshiftLinearOp r (expTarget (((1 * r : ℕ) : ℝ) • y)) w =
      qshiftMultiRoundFPS y r 1 w := by
    rw [qshiftMultiRoundFPS_one, qshiftRoundFPS_eq_qshiftLinearOp]
    simp [expNegSeq_nil, fpsMul_one_right]
  rw [h1_eq]
  simp only [antipode_apply, hw, δk, Pi.sub_apply]
  ring

/-- **Exact Error Parity Theorem (Even `r`)**:
when `r` is even (e.g. `r = 2`), the degree-`(r + 1)` error of `k`-round adaptive qSHIFT in
`τ = λ t / N` units equals `k` times the single-round error `δ₁`. Converting to `t`-units
(`τ^{r+1} = (λ t / N)^{r+1}` with `k = N / r`) yields `Θ((λ t)^{r+1} / N^r)` scaling — matching
Table 1 (`main.tex:297`) and refuting a uniform `O((λ t)^{r+1} / N^{r+1})` scaling in `N`
(`main.tex:205`). -/
theorem qshiftMultiRoundFPS_err_even {L r : ℕ} (heven : Even r) {y : Fin L → ℝ}
    (hy : ∑ i : Fin L, y i = 1) (k : ℕ) (w : List (Fin L)) (hw : w.length = r + 1) :
    qshiftMultiRoundFPS y r k w - expTarget (((k * r : ℕ) : ℝ) • y) w =
      (k : ℝ) * (qshiftMultiRoundFPS y r 1 w - expTarget (((1 * r : ℕ) : ℝ) • y) w) := by
  have hsign : (-1 : ℝ) ^ (r + 1) = -1 := by
    obtain ⟨m, rfl⟩ := heven
    rw [show m + m + 1 = 2 * m + 1 by omega, pow_succ, pow_mul]
    norm_num
  have hrev1 : ∀ u : List (Fin L),
      qshiftMultiRoundFPS y r 1 u.reverse - expTarget (((1 * r : ℕ) : ℝ) • y) u.reverse =
        qshiftMultiRoundFPS y r 1 u - expTarget (((1 * r : ℕ) : ℝ) • y) u := by
    intro u
    rw [qshiftMultiRoundFPS_one, qshiftSingleRound_reverse_symm]
    congr 1
    simp [expTarget_apply, List.map_reverse, List.prod_reverse]
  induction k generalizing w with
  | zero =>
    have hne : w ≠ [] := by intro h; subst h; simp at hw
    cases w with
    | nil => exact absurd rfl hne
    | cons a t => simp [qshiftMultiRoundFPS_zero, fpsOne_cons, expTarget_apply]
  | succ k ih =>
    rw [qshiftMultiRoundFPS_err_recurrence hy k w hw, hsign,
      ih w.reverse (by simpa using hw), hrev1 w]
    push_cast
    ring

/-- **Exact Error Parity Theorem (Odd `r`)**:
when `r` is odd (e.g. `r = 1, 3`), the degree-`(r + 1)` error of `k`-round adaptive qSHIFT in
`τ = λ t / N` units equals `δ₁` for odd `k` and vanishes identically (`0`) for even `k`. -/
theorem qshiftMultiRoundFPS_err_odd {L r : ℕ} (hodd : Odd r) {y : Fin L → ℝ}
    (hy : ∑ i : Fin L, y i = 1) (k : ℕ) (w : List (Fin L)) (hw : w.length = r + 1) :
    qshiftMultiRoundFPS y r k w - expTarget (((k * r : ℕ) : ℝ) • y) w =
      if k % 2 = 1 then
        qshiftMultiRoundFPS y r 1 w - expTarget (((1 * r : ℕ) : ℝ) • y) w
      else 0 := by
  have hsign : (-1 : ℝ) ^ (r + 1) = 1 := by
    obtain ⟨m, rfl⟩ := hodd
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]
    norm_num
  have hrev1 : ∀ u : List (Fin L),
      qshiftMultiRoundFPS y r 1 u.reverse - expTarget (((1 * r : ℕ) : ℝ) • y) u.reverse =
        qshiftMultiRoundFPS y r 1 u - expTarget (((1 * r : ℕ) : ℝ) • y) u := by
    intro u
    rw [qshiftMultiRoundFPS_one, qshiftSingleRound_reverse_symm]
    congr 1
    simp [expTarget_apply, List.map_reverse, List.prod_reverse]
  induction k generalizing w with
  | zero =>
    have hne : w ≠ [] := by intro h; subst h; simp at hw
    cases w with
    | nil => exact absurd rfl hne
    | cons a t => simp [qshiftMultiRoundFPS_zero, fpsOne_cons, expTarget_apply]
  | succ k ih =>
    rw [qshiftMultiRoundFPS_err_recurrence hy k w hw, hsign, one_mul,
      ih w.reverse (by simpa using hw), hrev1 w]
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · have hk1' : (k + 1) % 2 = 1 := by omega
      simp [hk0, hk1']
    · have hk0' : (k + 1) % 2 = 0 := by omega
      simp [hk1, hk0']

end Papers.arxiv_2604_26263
