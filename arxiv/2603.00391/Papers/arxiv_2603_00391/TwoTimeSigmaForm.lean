module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shulin Lyu, Yuanfei Lyu, "Hankel
   Determinant for a Perturbed Laguerre Weight with Pole Singularities and Generalized Painlevé
   III' Equation", arXiv:2603.00391 (v1), https://arxiv.org/abs/2603.00391. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00391.TwoTimePainleve
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Generalized `σ`-Form of Painlevé III' for the Two-Time Hankel Determinant

Formalizes Section 3.3 of Lyu--Lyu (`arXiv:2603.00391v1`) for the two-variable (`m = 2`)
singularly perturbed Laguerre Hankel determinant `D_n(t₁, t₂)` and its logarithmic derivative
`H_n(t₁, t₂) = (t₁ ∂_{t₁} + 2 t₂ ∂_{t₂}) log D_n(t₁, t₂)`:

* Lemma 3.5 (`\eqref{Hnpn}`, `\eqref{HnD}`) and `\eqref{betanrnHn}`–`\eqref{betanHnD}`.
* Remark 3 (`\eqref{btR3}`, `\eqref{btDn}`, and lines 550–556): two-variable Toda operator on
  `log D_n` and its differential-difference relation with `log β_n`.
* Theorem 3.6 (`\eqref{HnRnRn*D}`, `\eqref{PDEHn}`, `\eqref{DtbtH}`) together with all proof
  intermediates (`\eqref{eq2Rn}`–`\eqref{PDEHn-1}`): expression of `H_n` in terms of `R_n`,
  `R_n^*`, and their first partial derivatives, explicit formulas for `R_n` and `R_n^*` via the
  discriminant `Δ_n`, and the second-order sixth-degree PDE satisfied by `H_n`.
* Remark 4 (lines 660–668): `t₂`-independent algebraic reduction of `\eqref{PDEHn}` to
  Chen--Its (2010) equation `(3.24)` and the Jimbo--Miwa--Okamoto `σ`-form shift.

## Main declarations

* `H2`, `H2_eq`, `H2_eq_neg_sum`, `H2_zero`, `contDiffOn_H2`: logarithmic Hankel derivative
  `H_n(t₁, t₂)` (`\eqref{defHn}`).
* `H2_eq_p2_add`, `t1_pderiv1_H2`, `two_t2_pderiv2_H2`, `beta2_eq_r_sub_H2`, `beta2_eq_H2_derivs`:
  Lemma 3.5 and `\eqref{betanrnHn}`–`\eqref{betanHnD}`.
* `beta2_eq_todaOp2_log_D2`, `beta2_eq_D2_ratio`, `todaOp2_log_D2_eq`,
  `todaOp2_log_beta2_eq_diff`, `todaOp2_log_beta2_from_D2`: Remark 3.
* `H2_eq_R2_R2Star`, `pderiv1_beta2_eq_H2`, `pderiv2_beta2_eq_H2`, `pderiv1_beta2_eq_R2`,
  `pderiv2_beta2_eq_R2Star`, `Delta2`, `Delta2_pos`, `R2_sol`, `R2Star_sol`,
  `sigmaPDE_lin_sqrt_Delta2`, `sigmaPDE_twoTime`, `sigmaPDE_twoTime_H2`: Theorem 3.6 and proof
  intermediates.
* `sigmaPDE_t2_indep_factorization`, `sigmaPDE_t2_indep_ode`, `jimbo_miwa_okamoto_sigma_eq`:
  Remark 4 (`t₂`-independent reduction and `σ_n` shift).

## Source correspondence

`pLUEdoubletime.tex` (`arXiv:2603.00391v1`, Section 3.3, lines
513–669): `\eqref{defHn}`, Lemma 3.5 (`\eqref{Hnpn}`–`\eqref{HnD}`), `\eqref{betanrnHn}`–
`\eqref{betanHnD}`, Remark 3 (`\eqref{btR3}`–`\eqref{btDn}`, lines 550–556), Theorem 3.6
(`\eqref{HnRnRn*D}`–`\eqref{DtbtH}` and proof `\eqref{eq2Rn}`–`\eqref{PDEHn-1}`), and Remark 4
(lines 660–668).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_00391

open Finset MeasureTheory Set
open scoped ContDiff Polynomial Topology

/-! ### Logarithmic Hankel derivative `H_n(t₁, t₂)` and Lemma 3.5 -/

/-- The weighted logarithmic derivative of the two-variable Hankel determinant (`\eqref{defHn}`):
`H_n(t₁, t₂) = (t₁ ∂_{t₁} + 2 t₂ ∂_{t₂}) log D_n(t₁, t₂)`. -/
@[expose] noncomputable def H2 (α t₁ t₂ : ℝ) (n : ℕ) : ℝ :=
  logHankelDeriv 2 α (tVec2 t₁ t₂) n

theorem H2_def (α t₁ t₂ : ℝ) (n : ℕ) :
    H2 α t₁ t₂ n = logHankelDeriv 2 α (tVec2 t₁ t₂) n :=
  rfl

/-- Explicit two-variable derivative formula for `H_n(t₁, t₂)` (`\eqref{defHn}`). -/
theorem H2_eq (α t₁ t₂ : ℝ) (n : ℕ) :
    H2 α t₁ t₂ n =
      t₁ * pderiv1 (fun u v ↦ Real.log (D2 α u v n)) t₁ t₂ +
        2 * t₂ * pderiv2 (fun u v ↦ Real.log (D2 α u v n)) t₁ t₂ := by
  rw [H2_def, logHankelDeriv_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_add, one_mul,
    one_add_one_eq_two, tVec2_zero, tVec2_one, D2_def]
  rw [pderiv1_tVec2 (fun s ↦ Real.log (hankelDet 2 α s n)) t₁ t₂,
    pderiv2_tVec2 (fun s ↦ Real.log (hankelDet 2 α s n)) t₁ t₂]

/-- Auxiliary-sum formula for `H_n(t₁, t₂)`: `H_n = -∑_{j < n} R_j - ∑_{j < n} R_j^*`. -/
theorem H2_eq_neg_sum (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    H2 α t₁ t₂ n =
      -(∑ j ∈ Finset.range n, R2 α t₁ t₂ j) - ∑ j ∈ Finset.range n, R2Star α t₁ t₂ j := by
  have h := logHankelDeriv_eq_neg_sum_auxR α (tVec2_mem_validParam t₁ ht₂) n
  rw [Fin.sum_univ_two] at h
  change H2 α t₁ t₂ n =
      -((∑ j ∈ Finset.range n, R2 α t₁ t₂ j) + ∑ j ∈ Finset.range n, R2Star α t₁ t₂ j) at h
  linarith

/-- At `n = 0`, `H_0(t₁, t₂) = 0` unconditionally since `D_0 = 1`. -/
@[simp]
theorem H2_zero (α t₁ t₂ : ℝ) : H2 α t₁ t₂ 0 = 0 := by
  rw [H2_eq]
  have hz1 : pderiv1 (fun u v ↦ Real.log (D2 α u v 0)) t₁ t₂ = 0 := by
    simp only [pderiv1_def, D2_zero, Real.log_one, deriv_const']
  have hz2 : pderiv2 (fun u v ↦ Real.log (D2 α u v 0)) t₁ t₂ = 0 := by
    simp only [pderiv2_def, D2_zero, Real.log_one, deriv_const']
  rw [hz1, hz2, mul_zero, mul_zero, add_zero]

/-- Joint `C^∞` smoothness of `H2` on `ValidParam 2`. -/
theorem contDiffOn_H2 (α : ℝ) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ H2 α (s 0) (s 1) n) (ValidParam 2 (by decide)) := by
  simpa only [H2_def, tVec2_eta] using contDiffOn_logHankelDeriv 2 (by decide) α n

/-- **Lemma 3.5 (part 1)** (`\eqref{Hnpn}`): `H_n(t₁, t₂) = n (n + α) + p(n, t₁, t₂)`. -/
theorem H2_eq_p2_add (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    H2 α t₁ t₂ n = (n : ℝ) * ((n : ℝ) + α) + p2 α t₁ t₂ n := by
  rw [H2_def, p2_def]
  linarith [logHankelDeriv_eq_subleadingP_add α (tVec2_mem_validParam t₁ ht₂) n]

/-- **Lemma 3.5 (part 2, `t₁`-derivative)** (`\eqref{HnD}`): `t₁ ∂_{t₁} H_n = r_n`. -/
theorem t1_pderiv1_H2 (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    t₁ * pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂ = r2 α t₁ t₂ n := by
  have h := partialDeriv_logHankelDeriv_generalM α (tVec2_mem_validParam t₁ ht₂) n 0
  rw [← pderiv1_tVec2 (fun s ↦ logHankelDeriv 2 α s n) t₁ t₂] at h
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul, tVec2_zero] at h
  exact h

/-- **Lemma 3.5 (part 2, `t₂`-derivative)** (`\eqref{HnD}`): `2 t₂ ∂_{t₂} H_n = r_n^*`. -/
theorem two_t2_pderiv2_H2 (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    2 * t₂ * pderiv2 (fun u v ↦ H2 α u v n) t₁ t₂ = r2Star α t₁ t₂ n := by
  have h := partialDeriv_logHankelDeriv_generalM α (tVec2_mem_validParam t₁ ht₂) n 1
  rw [← pderiv2_tVec2 (fun s ↦ logHankelDeriv 2 α s n) t₁ t₂] at h
  simp only [Fin.val_one, Nat.cast_one, one_add_one_eq_two, tVec2_one] at h
  exact h

/-- Identity `\eqref{betanrnHn}`: `β_n = r_n + r_n^* - H_n + n (n + α)`. -/
theorem beta2_eq_r_sub_H2 (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    beta2 α t₁ t₂ n =
      r2 α t₁ t₂ n + r2Star α t₁ t₂ n - H2 α t₁ t₂ n + (n : ℝ) * ((n : ℝ) + α) := by
  linarith [p2_eq_r_sub_beta2 α t₁ ht₂ n, H2_eq_p2_add α t₁ ht₂ n]

/-- Identity `\eqref{betanHnD}`: `β_n = (t₁ ∂_{t₁} + 2 t₂ ∂_{t₂}) H_n - H_n + n (n + α)`. -/
theorem beta2_eq_H2_derivs (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    beta2 α t₁ t₂ n =
      t₁ * pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂ +
        2 * t₂ * pderiv2 (fun u v ↦ H2 α u v n) t₁ t₂ -
        H2 α t₁ t₂ n + (n : ℝ) * ((n : ℝ) + α) := by
  rw [t1_pderiv1_H2 α t₁ ht₂ n, two_t2_pderiv2_H2 α t₁ ht₂ n]
  exact beta2_eq_r_sub_H2 α t₁ ht₂ n

/-! ### Remark 3: Toda operator identities for `D_n` and `β_n` -/

/-- **Remark 3** (`\eqref{btR3}`): `β_n = L(log D_n) + n (n + α)` where `L = todaOp2`. -/
theorem beta2_eq_todaOp2_log_D2 (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    beta2 α t₁ t₂ n =
      todaOp2 (fun u v ↦ Real.log (D2 α u v n)) t₁ t₂ + (n : ℝ) * ((n : ℝ) + α) := by
  let f : (Fin 2 → ℝ) → ℝ := fun s ↦ Real.log (hankelDet 2 α s n)
  have hf : ContDiffOn ℝ ∞ f (ValidParam 2 (by decide)) :=
    contDiffOn_log_hankelDet 2 (by decide) α n
  have hop := eulerOp_eulerOp_sub_eulerOp_eq_todaOp hf (isOpen_validParam 2 (by decide))
    (tVec2_mem_validParam t₁ ht₂)
  have he1 : eulerOp 2 f (tVec2 t₁ t₂) = H2 α t₁ t₂ n := rfl
  have he2 : eulerOp 2 (eulerOp 2 f) (tVec2 t₁ t₂) =
      eulerOp 2 (fun s ↦ logHankelDeriv 2 α s n) (tVec2 t₁ t₂) := rfl
  have hcongr : eulerOp 2 (fun s ↦ logHankelDeriv 2 α s n) (tVec2 t₁ t₂) =
      t₁ * pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂ +
        2 * t₂ * pderiv2 (fun u v ↦ H2 α u v n) t₁ t₂ := by
    rw [eulerOp_def, Fin.sum_univ_two, ← pderiv1_tVec2 (fun s ↦ logHankelDeriv 2 α s n) t₁ t₂,
      ← pderiv2_tVec2 (fun s ↦ logHankelDeriv 2 α s n) t₁ t₂]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_add, one_mul,
      one_add_one_eq_two, tVec2_zero, tVec2_one, H2_def]
  have hop' : eulerOp 2 (eulerOp 2 f) (tVec2 t₁ t₂) - eulerOp 2 f (tVec2 t₁ t₂) =
      todaOp2 (fun u v ↦ Real.log (D2 α u v n)) t₁ t₂ := by
    rw [← todaOp2_tVec2 f t₁ t₂] at hop
    simpa only [f, D2_def] using hop
  have hβ := beta2_eq_H2_derivs α t₁ ht₂ n
  linarith

/-- **Remark 3** (`\eqref{btDn}`, `1 ≤ n`): `β_n = D_{n+1} D_{n-1} / D_n^2`. -/
theorem beta2_eq_D2_ratio (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) {n : ℕ} (hn : 1 ≤ n) :
    beta2 α t₁ t₂ n =
      D2 α t₁ t₂ (n + 1) * D2 α t₁ t₂ (n - 1) / D2 α t₁ t₂ n ^ 2 := by
  simpa only [beta2_def, D2_def] using recBeta_eq_hankelDet_ratio α (tVec2_mem_validParam t₁ ht₂) hn

/-- **Remark 3** (line 552, `1 ≤ n`): second-order partial differential-difference equation
`todaOp2 (log D_n) = D_{n+1} D_{n-1} / D_n^2 - n (n + α)`. -/
theorem todaOp2_log_D2_eq (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) {n : ℕ} (hn : 1 ≤ n) :
    todaOp2 (fun u v ↦ Real.log (D2 α u v n)) t₁ t₂ =
      D2 α t₁ t₂ (n + 1) * D2 α t₁ t₂ (n - 1) / D2 α t₁ t₂ n ^ 2 -
        (n : ℝ) * ((n : ℝ) + α) := by
  linarith [beta2_eq_todaOp2_log_D2 α t₁ ht₂ n, beta2_eq_D2_ratio α t₁ ht₂ hn]

private lemma pderiv1_linear_comb3 {f g h : ℝ → ℝ → ℝ} (t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂)
    (hf : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (ValidParam 2 (by decide)))
    (hg : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ g (s 0) (s 1)) (ValidParam 2 (by decide)))
    (hh : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ h (s 0) (s 1)) (ValidParam 2 (by decide))) :
    pderiv1 (fun u v ↦ f u v + g u v - 2 * h u v) t₁ t₂ =
      pderiv1 f t₁ t₂ + pderiv1 g t₁ t₂ - 2 * pderiv1 h t₁ t₂ := by
  have df := differentiableAt_pderiv1_of_contDiffOn hf t₁ ht₂
  have dg := differentiableAt_pderiv1_of_contDiffOn hg t₁ ht₂
  have dh := differentiableAt_pderiv1_of_contDiffOn hh t₁ ht₂
  rw [pderiv1_def]
  exact ((df.hasDerivAt.add dg.hasDerivAt).sub (dh.hasDerivAt.const_mul 2)).deriv

private lemma pderiv2_linear_comb3 {f g h : ℝ → ℝ → ℝ} (t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂)
    (hf : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (ValidParam 2 (by decide)))
    (hg : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ g (s 0) (s 1)) (ValidParam 2 (by decide)))
    (hh : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ h (s 0) (s 1)) (ValidParam 2 (by decide))) :
    pderiv2 (fun u v ↦ f u v + g u v - 2 * h u v) t₁ t₂ =
      pderiv2 f t₁ t₂ + pderiv2 g t₁ t₂ - 2 * pderiv2 h t₁ t₂ := by
  have df := differentiableAt_pderiv2_of_contDiffOn hf t₁ ht₂
  have dg := differentiableAt_pderiv2_of_contDiffOn hg t₁ ht₂
  have dh := differentiableAt_pderiv2_of_contDiffOn hh t₁ ht₂
  rw [pderiv2_def]
  exact ((df.hasDerivAt.add dg.hasDerivAt).sub (dh.hasDerivAt.const_mul 2)).deriv

private lemma todaOp2_linear_comb3 {f g h : ℝ → ℝ → ℝ} (t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂)
    (hf : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (ValidParam 2 (by decide)))
    (hg : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ g (s 0) (s 1)) (ValidParam 2 (by decide)))
    (hh : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ h (s 0) (s 1)) (ValidParam 2 (by decide))) :
    todaOp2 (fun u v ↦ f u v + g u v - 2 * h u v) t₁ t₂ =
      todaOp2 f t₁ t₂ + todaOp2 g t₁ t₂ - 2 * todaOp2 h t₁ t₂ := by
  have hf1 : ∀ u v, 0 < v →
      pderiv1 (fun a b ↦ f a b + g a b - 2 * h a b) u v =
        pderiv1 f u v + pderiv1 g u v - 2 * pderiv1 h u v :=
    fun u v hv ↦ pderiv1_linear_comb3 u hv hf hg hh
  have hf2 : ∀ u v, 0 < v →
      pderiv2 (fun a b ↦ f a b + g a b - 2 * h a b) u v =
        pderiv2 f u v + pderiv2 g u v - 2 * pderiv2 h u v :=
    fun u v hv ↦ pderiv2_linear_comb3 u hv hf hg hh
  have h11 : pderiv11 (fun a b ↦ f a b + g a b - 2 * h a b) t₁ t₂ =
      pderiv11 f t₁ t₂ + pderiv11 g t₁ t₂ - 2 * pderiv11 h t₁ t₂ := by
    rw [pderiv11_def, pderiv1_congr_validParam t₁ ht₂ hf1]
    exact pderiv1_linear_comb3 t₁ ht₂ (contDiffOn_pderiv1 hf) (contDiffOn_pderiv1 hg)
      (contDiffOn_pderiv1 hh)
  have h12 : pderiv12 (fun a b ↦ f a b + g a b - 2 * h a b) t₁ t₂ =
      pderiv12 f t₁ t₂ + pderiv12 g t₁ t₂ - 2 * pderiv12 h t₁ t₂ := by
    rw [pderiv12_def, pderiv1_congr_validParam t₁ ht₂ hf2]
    exact pderiv1_linear_comb3 t₁ ht₂ (contDiffOn_pderiv2 hf) (contDiffOn_pderiv2 hg)
      (contDiffOn_pderiv2 hh)
  have h21 : pderiv21 (fun a b ↦ f a b + g a b - 2 * h a b) t₁ t₂ =
      pderiv21 f t₁ t₂ + pderiv21 g t₁ t₂ - 2 * pderiv21 h t₁ t₂ := by
    rw [pderiv21_def, pderiv2_congr_validParam t₁ ht₂ hf1]
    exact pderiv2_linear_comb3 t₁ ht₂ (contDiffOn_pderiv1 hf) (contDiffOn_pderiv1 hg)
      (contDiffOn_pderiv1 hh)
  have h22 : pderiv22 (fun a b ↦ f a b + g a b - 2 * h a b) t₁ t₂ =
      pderiv22 f t₁ t₂ + pderiv22 g t₁ t₂ - 2 * pderiv22 h t₁ t₂ := by
    rw [pderiv22_def, pderiv2_congr_validParam t₁ ht₂ hf2]
    exact pderiv2_linear_comb3 t₁ ht₂ (contDiffOn_pderiv2 hf) (contDiffOn_pderiv2 hg)
      (contDiffOn_pderiv2 hh)
  rw [todaOp2_def, todaOp2_def, todaOp2_def, todaOp2_def,
    pderiv2_linear_comb3 t₁ ht₂ hf hg hh, h11, h12, h21, h22]
  ring

private lemma todaOp2_congr_validParam {f g : ℝ → ℝ → ℝ} (t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂)
    (hfg : ∀ u v, 0 < v → f u v = g u v) :
    todaOp2 f t₁ t₂ = todaOp2 g t₁ t₂ := by
  have h1 : ∀ u v, 0 < v → pderiv1 f u v = pderiv1 g u v :=
    fun u v hv ↦ pderiv1_congr_validParam u hv hfg
  have h2 : ∀ u v, 0 < v → pderiv2 f u v = pderiv2 g u v :=
    fun u v hv ↦ pderiv2_congr_validParam u hv hfg
  have h11 : pderiv11 f t₁ t₂ = pderiv11 g t₁ t₂ :=
    pderiv1_congr_validParam t₁ ht₂ h1
  have h12 : pderiv12 f t₁ t₂ = pderiv12 g t₁ t₂ :=
    pderiv1_congr_validParam t₁ ht₂ h2
  have h21 : pderiv21 f t₁ t₂ = pderiv21 g t₁ t₂ :=
    pderiv2_congr_validParam t₁ ht₂ h1
  have h22 : pderiv22 f t₁ t₂ = pderiv22 g t₁ t₂ :=
    pderiv2_congr_validParam t₁ ht₂ h2
  rw [todaOp2_def, todaOp2_def, h2 t₁ t₂ ht₂, h11, h12, h21, h22]

/-- **Remark 3** (line 555, `1 ≤ n`):
`todaOp2 (log β_n) = todaOp2 (log D_{n+1}) + todaOp2 (log D_{n-1}) - 2 todaOp2 (log D_n)`. -/
theorem todaOp2_log_beta2_eq_diff (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) {n : ℕ} (hn : 1 ≤ n) :
    todaOp2 (fun u v ↦ Real.log (beta2 α u v n)) t₁ t₂ =
      todaOp2 (fun u v ↦ Real.log (D2 α u v (n + 1))) t₁ t₂ +
        todaOp2 (fun u v ↦ Real.log (D2 α u v (n - 1))) t₁ t₂ -
        2 * todaOp2 (fun u v ↦ Real.log (D2 α u v n)) t₁ t₂ := by
  have hcongr : ∀ u v, 0 < v →
      Real.log (beta2 α u v n) =
        Real.log (D2 α u v (n + 1)) + Real.log (D2 α u v (n - 1)) -
          2 * Real.log (D2 α u v n) := fun u v hv ↦ by
    have hD1 := D2_pos α u hv (n + 1)
    have hD0 := D2_pos α u hv (n - 1)
    have hDn := D2_pos α u hv n
    rw [beta2_eq_D2_ratio α u hv hn, Real.log_div (mul_pos hD1 hD0).ne' (pow_pos hDn 2).ne',
      Real.log_mul hD1.ne' hD0.ne', Real.log_pow]
    push_cast; ring
  rw [todaOp2_congr_validParam t₁ ht₂ hcongr]
  exact todaOp2_linear_comb3 t₁ ht₂ (contDiffOn_log_D2 α (n + 1)) (contDiffOn_log_D2 α (n - 1))
    (contDiffOn_log_D2 α n)

/-- **Remark 3** (lines 555–556, `1 ≤ n`): replacing the three `todaOp2 (log D_k)` terms via
`\eqref{btR3}` recovers `\eqref{betaDD}`. -/
theorem todaOp2_log_beta2_from_D2 (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) {n : ℕ} (hn : 1 ≤ n) :
    todaOp2 (fun u v ↦ Real.log (D2 α u v (n + 1))) t₁ t₂ +
        todaOp2 (fun u v ↦ Real.log (D2 α u v (n - 1))) t₁ t₂ -
        2 * todaOp2 (fun u v ↦ Real.log (D2 α u v n)) t₁ t₂ =
      beta2 α t₁ t₂ (n - 1) - 2 * beta2 α t₁ t₂ n + beta2 α t₁ t₂ (n + 1) - 2 := by
  have hp := beta2_eq_todaOp2_log_D2 α t₁ ht₂ (n + 1)
  have hm := beta2_eq_todaOp2_log_D2 α t₁ ht₂ (n - 1)
  have h0 := beta2_eq_todaOp2_log_D2 α t₁ ht₂ n
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hcast] at hm
  push_cast at hp
  linarith

/-! ### Theorem 3.6: Explicit `H_n` formula, discriminant `Δ_n`, and `σ`-form PDE -/

/-- **Theorem 3.6 (part 1)** (`\eqref{HnRnRn*D}`): expression for `H_n(t₁, t₂)` in terms of
`R_n, R_n^*` and the first partial derivatives of `S_n = R_n + R_n^*`, valid for all `n : ℕ`,
`t₁ ≠ 0`, and `0 < t₂`. -/
theorem H2_eq_R2_R2Star (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    H2 α t₁ t₂ n =
      -(t₁ / (8 * t₂ * R2 α t₁ t₂ n)) *
          (R2Star α t₁ t₂ n / R2 α t₁ t₂ n *
              (t₁ * pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂) -
            2 * t₂ * pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂) ^ 2 +
        (1 / 4 : ℝ) * (t₁ * pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂ / R2 α t₁ t₂ n - 1) ^ 2 -
        S2 α t₁ t₂ n ^ 2 / 4 - ((n : ℝ) + α / 2) * S2 α t₁ t₂ n +
        t₂ / (2 * t₁) * R2 α t₁ t₂ n + t₁ / 2 -
        (1 / 4 : ℝ) * (t₁ / R2 α t₁ t₂ n - α) ^ 2 +
        t₁ ^ 3 / (8 * t₂) * (R2Star α t₁ t₂ n ^ 2 / R2 α t₁ t₂ n ^ 3) := by
  have hR : R2 α t₁ t₂ n ≠ 0 := R2_ne_zero α ht₁ ht₂ n
  have h1 := riccati_S2_1 α t₁ ht₂ n
  have h2 := riccati_S2_2 α ht₁ ht₂ n
  have hβ := beta2_eq α ht₁ ht₂ n
  have hH := beta2_eq_r_sub_H2 α t₁ ht₂ n
  rw [tau2_def] at h2 hβ
  have hr_eq : r2 α t₁ t₂ n =
      (t₁ * pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂ -
        (2 * (n : ℝ) + 1 + α + S2 α t₁ t₂ n) * R2 α t₁ t₂ n + t₁) / 2 := by linarith
  have hrStar_eq : r2Star α t₁ t₂ n =
      (2 * t₂ * pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂ -
        (2 * (n : ℝ) + 1 + α + S2 α t₁ t₂ n) * R2Star α t₁ t₂ n +
        (2 * t₂ / t₁) * R2 α t₁ t₂ n) / 2 := by linarith
  have hS : S2 α t₁ t₂ n = R2 α t₁ t₂ n + R2Star α t₁ t₂ n := rfl
  have hcomb : H2 α t₁ t₂ n = r2 α t₁ t₂ n + r2Star α t₁ t₂ n - beta2 α t₁ t₂ n +
      (n : ℝ) * ((n : ℝ) + α) := by linarith
  rw [hcomb, hβ, hr_eq, hrStar_eq, hS]
  field_simp [ht₁, ht₂.ne', hR]
  ring

/-- **Theorem 3.6 (`∂_{t₁} β_n`)** (`\eqref{DtbtH}`):
`∂_{t₁} β_n = (t₁ ∂_{t₁ t₁} + 2 t₂ ∂_{t₁ t₂}) H_n`. -/
theorem pderiv1_beta2_eq_H2 (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    pderiv1 (fun u v ↦ beta2 α u v n) t₁ t₂ =
      t₁ * pderiv11 (fun u v ↦ H2 α u v n) t₁ t₂ +
        2 * t₂ * pderiv12 (fun u v ↦ H2 α u v n) t₁ t₂ := by
  let H : ℝ → ℝ → ℝ := fun u v ↦ H2 α u v n
  have hH : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ H (s 0) (s 1)) (ValidParam 2 (by decide)) :=
    contDiffOn_H2 α n
  have hdH := hasDerivAt_pderiv1_of_contDiffOn hH t₁ ht₂
  have hd1H := hasDerivAt_pderiv1_of_contDiffOn (contDiffOn_pderiv1 hH) t₁ ht₂
  have hd2H := hasDerivAt_pderiv1_of_contDiffOn (contDiffOn_pderiv2 hH) t₁ ht₂
  have hterm1 := (hasDerivAt_id t₁).mul hd1H
  have hterm2 := hd2H.const_mul (2 * t₂)
  have hrhs := ((hterm1.add hterm2).sub hdH).add_const ((n : ℝ) * ((n : ℝ) + α))
  have heq : (fun u ↦ beta2 α u t₂ n) =ᶠ[𝓝 t₁]
      (fun u ↦ u * pderiv1 H u t₂ + 2 * t₂ * pderiv2 H u t₂ - H u t₂ +
        (n : ℝ) * ((n : ℝ) + α)) := by
    filter_upwards with u
    exact beta2_eq_H2_derivs α u ht₂ n
  have hderiv := (heq.deriv_eq).trans hrhs.deriv
  change pderiv1 (fun u v ↦ beta2 α u v n) t₁ t₂ = _ at hderiv
  rw [hderiv]
  simp only [id_eq, pderiv11_def, pderiv12_def, H]
  ring

/-- **Theorem 3.6 (`∂_{t₂} β_n`)** (`\eqref{DtbtH}`):
`∂_{t₂} β_n = (t₁ ∂_{t₂ t₁} + 2 t₂ ∂_{t₂ t₂} + ∂_{t₂}) H_n`. -/
theorem pderiv2_beta2_eq_H2 (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    pderiv2 (fun u v ↦ beta2 α u v n) t₁ t₂ =
      t₁ * pderiv21 (fun u v ↦ H2 α u v n) t₁ t₂ +
        2 * t₂ * pderiv22 (fun u v ↦ H2 α u v n) t₁ t₂ +
        pderiv2 (fun u v ↦ H2 α u v n) t₁ t₂ := by
  let H : ℝ → ℝ → ℝ := fun u v ↦ H2 α u v n
  have hH : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ H (s 0) (s 1)) (ValidParam 2 (by decide)) :=
    contDiffOn_H2 α n
  have hdH := hasDerivAt_pderiv2_of_contDiffOn hH t₁ ht₂
  have hd1H := hasDerivAt_pderiv2_of_contDiffOn (contDiffOn_pderiv1 hH) t₁ ht₂
  have hd2H := hasDerivAt_pderiv2_of_contDiffOn (contDiffOn_pderiv2 hH) t₁ ht₂
  have hterm1 := hd1H.const_mul t₁
  have hterm2 := ((hasDerivAt_id t₂).const_mul (2 : ℝ)).mul hd2H
  have hrhs := ((hterm1.add hterm2).sub hdH).add_const ((n : ℝ) * ((n : ℝ) + α))
  have heq : (fun v ↦ beta2 α t₁ v n) =ᶠ[𝓝 t₂]
      (fun v ↦ t₁ * pderiv1 H t₁ v + 2 * v * pderiv2 H t₁ v - H t₁ v +
        (n : ℝ) * ((n : ℝ) + α)) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht₂] with v hv
    exact beta2_eq_H2_derivs α t₁ hv n
  have hderiv := (heq.deriv_eq).trans hrhs.deriv
  change pderiv2 (fun u v ↦ beta2 α u v n) t₁ t₂ = _ at hderiv
  rw [hderiv]
  simp only [id_eq, pderiv21_def, pderiv22_def, H]
  ring

/-- Proof step `\eqref{eq2Rn}`: `t₁ ∂_{t₁} β_n = r_n (r_n - t₁) / R_n - β_n R_n` (all `n : ℕ`). -/
theorem pderiv1_beta2_eq_R2 (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    t₁ * pderiv1 (fun u v ↦ beta2 α u v n) t₁ t₂ =
      r2 α t₁ t₂ n * (r2 α t₁ t₂ n - t₁) / R2 α t₁ t₂ n - beta2 α t₁ t₂ n * R2 α t₁ t₂ n := by
  have hR : R2 α t₁ t₂ n ≠ 0 := R2_ne_zero α ht₁ ht₂ n
  have hβ := t1_pderiv1_beta2 α t₁ ht₂ n
  have h6 := s2prime_eq6_twoTime α t₁ ht₂ n
  field_simp [hR]
  linear_combination R2 α t₁ t₂ n * hβ + h6

/-- Proof step `\eqref{eq2Rn*}`:
`2 t₂ ∂_{t₂} β_n = r_n^* (2 r_n - t₁) / R_n - r_n (r_n - t₁) R_n^* / R_n^2 - β_n R_n^*`
(all `n : ℕ`). -/
theorem pderiv2_beta2_eq_R2Star (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    2 * t₂ * pderiv2 (fun u v ↦ beta2 α u v n) t₁ t₂ =
      r2Star α t₁ t₂ n * (2 * r2 α t₁ t₂ n - t₁) / R2 α t₁ t₂ n -
        r2 α t₁ t₂ n * (r2 α t₁ t₂ n - t₁) * (R2Star α t₁ t₂ n / R2 α t₁ t₂ n ^ 2) -
        beta2 α t₁ t₂ n * R2Star α t₁ t₂ n := by
  have hβ := two_t2_pderiv2_beta2 α t₁ ht₂ n
  have hpred := beta2_mul_R2Star_pred α ht₁ ht₂ n
  linear_combination hβ + hpred

/-- The discriminant `Δ_n(t₁, t₂) = (t₁ ∂_{t₁} β_n)^2 + 4 β_n r_n (r_n - t₁)`
(`\eqref{defDelta}`). -/
@[expose] noncomputable def Delta2 (α t₁ t₂ : ℝ) (n : ℕ) : ℝ :=
  (t₁ * pderiv1 (fun u v ↦ beta2 α u v n) t₁ t₂) ^ 2 +
    4 * beta2 α t₁ t₂ n * r2 α t₁ t₂ n * (r2 α t₁ t₂ n - t₁)

theorem Delta2_def (α t₁ t₂ : ℝ) (n : ℕ) :
    Delta2 α t₁ t₂ n =
      (t₁ * pderiv1 (fun u v ↦ beta2 α u v n) t₁ t₂) ^ 2 +
        4 * beta2 α t₁ t₂ n * r2 α t₁ t₂ n * (r2 α t₁ t₂ n - t₁) :=
  rfl

/-- Expression for `Δ_n(t₁, t₂)` directly in terms of `H_n` (line 719):
`Δ_n = t₁^2 (((t₁ ∂_{t₁ t₁} + 2 t₂ ∂_{t₁ t₂}) H_n)^2 + 4 β_n ∂_{t₁} H_n (∂_{t₁} H_n - 1))`. -/
theorem Delta2_eq_H2 (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    Delta2 α t₁ t₂ n =
      t₁ ^ 2 *
        ((t₁ * pderiv11 (fun u v ↦ H2 α u v n) t₁ t₂ +
            2 * t₂ * pderiv12 (fun u v ↦ H2 α u v n) t₁ t₂) ^ 2 +
          4 * beta2 α t₁ t₂ n * pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂ *
            (pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂ - 1)) := by
  rw [Delta2_def, pderiv1_beta2_eq_H2 α t₁ ht₂ n, ← t1_pderiv1_H2 α t₁ ht₂ n]
  ring

/-- Perfect-square identity `Δ_n = (β_n (R_{n-1} + R_n))^2`. -/
theorem Delta2_eq_sq_sum (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    Delta2 α t₁ t₂ n = (beta2 α t₁ t₂ n * (R2 α t₁ t₂ (n - 1) + R2 α t₁ t₂ n)) ^ 2 := by
  rw [Delta2_def, t1_pderiv1_beta2 α t₁ ht₂ n]
  linear_combination -4 * beta2 α t₁ t₂ n * s2prime_eq6_twoTime α t₁ ht₂ n

/-- Perfect-square identity matching `\eqref{Deltasign}`:
`Δ_n = (r_n (r_n - t₁) / R_n + β_n R_n)^2`. -/
theorem Delta2_eq_sq (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    Delta2 α t₁ t₂ n =
      (r2 α t₁ t₂ n * (r2 α t₁ t₂ n - t₁) / R2 α t₁ t₂ n + beta2 α t₁ t₂ n * R2 α t₁ t₂ n) ^ 2 := by
  have hR : R2 α t₁ t₂ n ≠ 0 := R2_ne_zero α ht₁ ht₂ n
  have h6 := s2prime_eq6_twoTime α t₁ ht₂ n
  rw [Delta2_eq_sq_sum α t₁ ht₂ n]
  congr 1
  field_simp [hR]
  linear_combination h6

/-- Nonnegativity `0 ≤ Δ_n` (`\eqref{Deltasign}`). -/
theorem Delta2_nonneg (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) : 0 ≤ Delta2 α t₁ t₂ n := by
  rw [Delta2_eq_sq_sum α t₁ ht₂ n]
  exact sq_nonneg _

/-- Strict positivity `0 < Δ_n` for `1 ≤ n`, `t₁ ≠ 0`, and `0 < t₂`. -/
theorem Delta2_pos (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) {n : ℕ} (hn : 1 ≤ n) :
    0 < Delta2 α t₁ t₂ n := by
  rw [Delta2_eq_sq_sum α t₁ ht₂ n]
  refine sq_pos_of_ne_zero (mul_ne_zero (beta2_ne_zero α t₁ ht₂ hn) ?_)
  rcases lt_or_gt_of_ne ht₁ with hneg | hpos
  · exact (add_neg (R2_neg_of_neg α hneg ht₂ (n - 1)) (R2_neg_of_neg α hneg ht₂ n)).ne
  · exact (add_pos (R2_pos_of_pos α hpos ht₂ (n - 1)) (R2_pos_of_pos α hpos ht₂ n)).ne'

/-- Signed square-root identity `sgn(t₁) * √Δ_n = β_n (R_{n-1} + R_n)` for `1 ≤ n`. -/
theorem sign_mul_sqrt_Delta2_eq (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) {n : ℕ}
    (hn : 1 ≤ n) :
    Real.sign t₁ * Real.sqrt (Delta2 α t₁ t₂ n) =
      beta2 α t₁ t₂ n * (R2 α t₁ t₂ (n - 1) + R2 α t₁ t₂ n) := by
  rw [Delta2_eq_sq_sum α t₁ ht₂ n]
  have hβ : 0 < beta2 α t₁ t₂ n := beta2_pos α t₁ ht₂ hn
  rcases lt_or_gt_of_ne ht₁ with hneg | hpos
  · have hsum : beta2 α t₁ t₂ n * (R2 α t₁ t₂ (n - 1) + R2 α t₁ t₂ n) < 0 :=
      mul_neg_of_pos_of_neg hβ
        (add_neg (R2_neg_of_neg α hneg ht₂ (n - 1)) (R2_neg_of_neg α hneg ht₂ n))
    rw [Real.sign_of_neg hneg, Real.sqrt_sq_eq_abs, abs_of_neg hsum]
    ring
  · have hsum : 0 < beta2 α t₁ t₂ n * (R2 α t₁ t₂ (n - 1) + R2 α t₁ t₂ n) :=
      mul_pos hβ (add_pos (R2_pos_of_pos α hpos ht₂ (n - 1)) (R2_pos_of_pos α hpos ht₂ n))
    rw [Real.sign_of_pos hpos, Real.sqrt_sq hsum.le, one_mul]

/-- Identification of the denominator in `\eqref{Rn*}` with `sgn(t₁) √Δ_n` for `1 ≤ n`. -/
theorem denom2_eq_sign_sqrt_Delta2 (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) {n : ℕ}
    (hn : 1 ≤ n) :
    r2 α t₁ t₂ n * (r2 α t₁ t₂ n - t₁) / R2 α t₁ t₂ n + beta2 α t₁ t₂ n * R2 α t₁ t₂ n =
      Real.sign t₁ * Real.sqrt (Delta2 α t₁ t₂ n) := by
  rw [sign_mul_sqrt_Delta2_eq α ht₁ ht₂ hn]
  have hR : R2 α t₁ t₂ n ≠ 0 := R2_ne_zero α ht₁ ht₂ n
  have h6 := s2prime_eq6_twoTime α t₁ ht₂ n
  field_simp [hR]
  linear_combination -h6

/-- Explicit formula `\eqref{Rnsol}` for `R_n` (`1 ≤ n`, `t₁ ≠ 0`, `0 < t₂`):
`R_n = (-t₁ ∂_{t₁} β_n + sgn(t₁) √Δ_n) / (2 β_n)`. -/
theorem R2_sol (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) {n : ℕ} (hn : 1 ≤ n) :
    R2 α t₁ t₂ n =
      (-(t₁ * pderiv1 (fun u v ↦ beta2 α u v n) t₁ t₂) +
        Real.sign t₁ * Real.sqrt (Delta2 α t₁ t₂ n)) / (2 * beta2 α t₁ t₂ n) := by
  rw [t1_pderiv1_beta2 α t₁ ht₂ n, sign_mul_sqrt_Delta2_eq α ht₁ ht₂ hn]
  have hβ : beta2 α t₁ t₂ n ≠ 0 := beta2_ne_zero α t₁ ht₂ hn
  field_simp [hβ]
  ring

/-- Explicit formula `\eqref{Rn*sol}` for `R_n^*` (`1 ≤ n`, `t₁ ≠ 0`, `0 < t₂`):
`R_n^* = (r_n^* (2 r_n - t₁) + t₁ t₂ ∂_{t₁} β_n ∂_{t₂} β_n / β_n) / (sgn(t₁) √Δ_n)
  - t₂ ∂_{t₂} β_n / β_n`. -/
theorem R2Star_sol (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) {n : ℕ} (hn : 1 ≤ n) :
    R2Star α t₁ t₂ n =
      (r2Star α t₁ t₂ n * (2 * r2 α t₁ t₂ n - t₁) +
          t₁ * t₂ *
            (pderiv1 (fun u v ↦ beta2 α u v n) t₁ t₂ *
              pderiv2 (fun u v ↦ beta2 α u v n) t₁ t₂ / beta2 α t₁ t₂ n)) /
          (Real.sign t₁ * Real.sqrt (Delta2 α t₁ t₂ n)) -
        t₂ * (pderiv2 (fun u v ↦ beta2 α u v n) t₁ t₂ / beta2 α t₁ t₂ n) := by
  have hβ : beta2 α t₁ t₂ n ≠ 0 := beta2_ne_zero α t₁ ht₂ hn
  have hR : R2 α t₁ t₂ n ≠ 0 := R2_ne_zero α ht₁ ht₂ n
  have hsg : Real.sign t₁ ≠ 0 := mt Real.sign_eq_zero_iff.mp ht₁
  have hsq : Real.sqrt (Delta2 α t₁ t₂ n) ≠ 0 :=
    (Real.sqrt_pos.mpr (Delta2_pos α ht₁ ht₂ hn)).ne'
  have hden := denom2_eq_sign_sqrt_Delta2 α ht₁ ht₂ hn
  have h2 := pderiv2_beta2_eq_R2Star α ht₁ ht₂ n
  have hstep : R2Star α t₁ t₂ n * (Real.sign t₁ * Real.sqrt (Delta2 α t₁ t₂ n)) =
      r2Star α t₁ t₂ n * (2 * r2 α t₁ t₂ n - t₁) -
        2 * t₂ * pderiv2 (fun u v ↦ beta2 α u v n) t₁ t₂ * R2 α t₁ t₂ n := by
    rw [← hden]
    field_simp [hR] at h2 ⊢
    linear_combination h2
  rw [R2_sol α ht₁ ht₂ hn] at hstep
  field_simp [hβ, hsg, hsq] at hstep ⊢
  linear_combination hstep

/-- Coefficient `𝒜(t₁, t₂)` in the radical relation `\eqref{PDEHn-1}` (lines 637–643). -/
@[expose] noncomputable def sigmaPDE_A (α t₁ t₂ : ℝ) (n : ℕ) : ℝ :=
  let H₁ := pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂
  let H₂ := pderiv2 (fun u v ↦ H2 α u v n) t₁ t₂
  let β := beta2 α t₁ t₂ n
  let b₁ := pderiv1 (fun u v ↦ beta2 α u v n) t₁ t₂
  let b₂ := pderiv2 (fun u v ↦ beta2 α u v n) t₁ t₂
  let Γ := H₁ * (H₁ - 1);
  -4 * t₁ ^ 5 * t₂ *
    (b₁ ^ 2 *
        (b₁ ^ 2 * (b₁ + 2 * t₂ * H₂ ^ 2 - (2 * (n : ℝ) + α) * H₁ + (n : ℝ)) +
          8 * β * Γ * b₁) +
      2 * t₂ * (b₁ ^ 2 + 2 * β * Γ) * (H₂ * (1 - 2 * H₁) * b₁ * b₂ + Γ * b₂ ^ 2) +
      2 * β * b₁ ^ 2 * (t₂ * H₂ ^ 2 * (2 * Γ - 1) + 3 * Γ * (-(2 * (n : ℝ) + α) * H₁ + (n : ℝ))) +
      4 * β ^ 2 * Γ * (2 * Γ * (2 * b₁ - (2 * (n : ℝ) + α) * H₁ + (n : ℝ)) - t₂ * H₂ ^ 2))

theorem sigmaPDE_A_def (α t₁ t₂ : ℝ) (n : ℕ) :
    sigmaPDE_A α t₁ t₂ n =
      let H₁ := pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂
      let H₂ := pderiv2 (fun u v ↦ H2 α u v n) t₁ t₂
      let β := beta2 α t₁ t₂ n
      let b₁ := pderiv1 (fun u v ↦ beta2 α u v n) t₁ t₂
      let b₂ := pderiv2 (fun u v ↦ beta2 α u v n) t₁ t₂
      let Γ := H₁ * (H₁ - 1);
      -4 * t₁ ^ 5 * t₂ *
        (b₁ ^ 2 *
            (b₁ ^ 2 * (b₁ + 2 * t₂ * H₂ ^ 2 - (2 * (n : ℝ) + α) * H₁ + (n : ℝ)) +
              8 * β * Γ * b₁) +
          2 * t₂ * (b₁ ^ 2 + 2 * β * Γ) * (H₂ * (1 - 2 * H₁) * b₁ * b₂ + Γ * b₂ ^ 2) +
          2 * β * b₁ ^ 2 *
            (t₂ * H₂ ^ 2 * (2 * Γ - 1) + 3 * Γ * (-(2 * (n : ℝ) + α) * H₁ + (n : ℝ))) +
          4 * β ^ 2 * Γ * (2 * Γ * (2 * b₁ - (2 * (n : ℝ) + α) * H₁ + (n : ℝ)) - t₂ * H₂ ^ 2)) :=
  rfl

/-- Coefficient `ℬ(t₁, t₂)` in the radical relation `\eqref{PDEHn-1}` (lines 644–652). -/
@[expose] noncomputable def sigmaPDE_B (α t₁ t₂ : ℝ) (n : ℕ) : ℝ :=
  let H₁ := pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂
  let H₂ := pderiv2 (fun u v ↦ H2 α u v n) t₁ t₂
  let β := beta2 α t₁ t₂ n
  let b₁ := pderiv1 (fun u v ↦ beta2 α u v n) t₁ t₂
  let b₂ := pderiv2 (fun u v ↦ beta2 α u v n) t₁ t₂
  let Γ := H₁ * (H₁ - 1);
  -4 * t₁ ^ 4 * t₂ *
    (-b₁ *
        (b₁ ^ 2 * (b₁ + 2 * t₂ * H₂ ^ 2 - (2 * (n : ℝ) + α) * H₁ + (n : ℝ)) +
          2 * t₂ * H₂ * (1 - 2 * H₁) * b₁ * b₂ + 2 * t₂ * Γ * b₂ ^ 2) +
      2 * β * b₁ * (Γ * (-3 * b₁ + 2 * (2 * (n : ℝ) + α) * H₁ - 2 * (n : ℝ)) + t₂ * H₂ ^ 2) -
      8 * β ^ 2 * Γ ^ 2)

theorem sigmaPDE_B_def (α t₁ t₂ : ℝ) (n : ℕ) :
    sigmaPDE_B α t₁ t₂ n =
      let H₁ := pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂
      let H₂ := pderiv2 (fun u v ↦ H2 α u v n) t₁ t₂
      let β := beta2 α t₁ t₂ n
      let b₁ := pderiv1 (fun u v ↦ beta2 α u v n) t₁ t₂
      let b₂ := pderiv2 (fun u v ↦ beta2 α u v n) t₁ t₂
      let Γ := H₁ * (H₁ - 1);
      -4 * t₁ ^ 4 * t₂ *
        (-b₁ *
            (b₁ ^ 2 * (b₁ + 2 * t₂ * H₂ ^ 2 - (2 * (n : ℝ) + α) * H₁ + (n : ℝ)) +
              2 * t₂ * H₂ * (1 - 2 * H₁) * b₁ * b₂ + 2 * t₂ * Γ * b₂ ^ 2) +
          2 * β * b₁ * (Γ * (-3 * b₁ + 2 * (2 * (n : ℝ) + α) * H₁ - 2 * (n : ℝ)) + t₂ * H₂ ^ 2) -
          8 * β ^ 2 * Γ ^ 2) :=
  rfl

private lemma sign_sq_eq_one {x : ℝ} (hx : x ≠ 0) : Real.sign x ^ 2 = 1 := by
  rcases lt_or_gt_of_ne hx with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]

/-- Radical relation `\eqref{PDEHn-1}` (lines 629–652) obtained by substituting `\eqref{Rnsol}`
and `\eqref{Rn*sol}` into `\eqref{betanRnrn}` for `1 ≤ n`. -/
theorem sigmaPDE_lin_sqrt_Delta2 (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂)
    {n : ℕ} (hn : 1 ≤ n) :
    sigmaPDE_A α t₁ t₂ n + Real.sign t₁ * sigmaPDE_B α t₁ t₂ n * Real.sqrt (Delta2 α t₁ t₂ n) =
      0 := by
  have hβ : beta2 α t₁ t₂ n ≠ 0 := beta2_ne_zero α t₁ ht₂ hn
  have hR : R2 α t₁ t₂ n ≠ 0 := R2_ne_zero α ht₁ ht₂ n
  have hsg2 : Real.sign t₁ ^ 2 = 1 := sign_sq_eq_one ht₁
  have hsq2 : Real.sqrt (Delta2 α t₁ t₂ n) ^ 2 = Delta2 α t₁ t₂ n :=
    Real.sq_sqrt (Delta2_nonneg α t₁ ht₂ n)
  have hDelta : Delta2 α t₁ t₂ n =
      (t₁ * pderiv1 (fun u v ↦ beta2 α u v n) t₁ t₂) ^ 2 +
        4 * beta2 α t₁ t₂ n * (t₁ * pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂) *
          (t₁ * pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂ - t₁) := by
    rw [Delta2_def, t1_pderiv1_H2 α t₁ ht₂ n]
  have hbet : beta2 α t₁ t₂ n =
      1 / (tau2 t₁ t₂ * R2 α t₁ t₂ n) *
          (2 * t₂ * pderiv2 (fun u v ↦ H2 α u v n) t₁ t₂ -
            t₁ * pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂ *
              (R2Star α t₁ t₂ n / R2 α t₁ t₂ n)) *
          (2 * t₂ * pderiv2 (fun u v ↦ H2 α u v n) t₁ t₂ +
            (t₁ - t₁ * pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂) *
              (R2Star α t₁ t₂ n / R2 α t₁ t₂ n)) +
        t₁ * pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂ *
            (t₁ - t₁ * pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂) / R2 α t₁ t₂ n ^ 2 +
        ((n : ℝ) * t₁ - (2 * (n : ℝ) + α) * (t₁ * pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂)) /
          R2 α t₁ t₂ n := by
    rw [t1_pderiv1_H2 α t₁ ht₂ n, two_t2_pderiv2_H2 α t₁ ht₂ n]
    exact beta2_eq α ht₁ ht₂ n
  have hRsol := R2_sol α ht₁ ht₂ hn
  have hRssol := R2Star_sol α ht₁ ht₂ hn
  rw [← t1_pderiv1_H2 α t₁ ht₂ n, ← two_t2_pderiv2_H2 α t₁ ht₂ n] at hRssol
  have hsg : Real.sign t₁ ≠ 0 := mt Real.sign_eq_zero_iff.mp ht₁
  have hsq : Real.sqrt (Delta2 α t₁ t₂ n) ≠ 0 :=
    (Real.sqrt_pos.mpr (Delta2_pos α ht₁ ht₂ hn)).ne'
  rw [tau2_def] at hbet
  have hD0 : -(t₁ * pderiv1 (fun u v ↦ beta2 α u v n) t₁ t₂) +
      Real.sign t₁ * Real.sqrt (Delta2 α t₁ t₂ n) ≠ 0 := by
    intro hzero
    rw [hzero, zero_div] at hRsol
    exact hR hRsol
  rw [hRsol, hRssol] at hbet
  field_simp [ht₁, ht₂.ne', hβ, hsg, hsq] at hbet
  set H₁ := pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂
  set H₂ := pderiv2 (fun u v ↦ H2 α u v n) t₁ t₂
  set β := beta2 α t₁ t₂ n
  set b₁ := pderiv1 (fun u v ↦ beta2 α u v n) t₁ t₂
  set b₂ := pderiv2 (fun u v ↦ beta2 α u v n) t₁ t₂
  set s := Real.sign t₁
  set Δ := Delta2 α t₁ t₂ n
  set d := Real.sqrt Δ
  have hs2 : s ^ 2 = 1 := hsg2
  have hs3 : s ^ 3 = s := by rw [pow_succ, hs2, one_mul]
  have hs4 : s ^ 4 = 1 := by rw [pow_succ, hs3, ← sq, hs2]
  have hs5 : s ^ 5 = s := by rw [pow_succ, hs4, one_mul]
  have hd2 : d ^ 2 = Δ := hsq2
  have hd3 : d ^ 3 = Δ * d := by rw [pow_succ, hd2]
  have hd4 : d ^ 4 = Δ ^ 2 := by rw [pow_succ, hd3]; linear_combination Δ * hd2
  have hd5 : d ^ 5 = Δ ^ 2 * d := by rw [pow_succ, hd4]
  have hbet0 : t₂ * (s ^ 2 * d ^ 2 * (-(t₁ * b₁) + s * d) ^ 3 -
      (2 * t₁ *
          (2 *
              (t₂ *
                  (s * d * (-(t₁ * b₁) + s * d) * H₂ -
                    t₁ * H₁ *
                      (t₁ * (β * 2 * H₂ * (2 * H₁ - 1) + b₁ * b₂) - s * d * b₂)) *
                (s * d * (-(t₁ * b₁) + s * d) * H₂ +
                  t₁ * (t₁ * (β * 2 * H₂ * (2 * H₁ - 1) + b₁ * b₂) - s * d * b₂) *
                    (1 - H₁)) +
              β * t₁ * s ^ 2 * d ^ 2 * (-(t₁ * b₁) + s * d) * H₁ * (1 - H₁)) +
            s ^ 2 * d ^ 2 * (-(t₁ * b₁) + s * d) ^ 2 *
              ((n : ℝ) - H₁ * (2 * (n : ℝ) + α))))) = 0 := by
    rw [hbet, sub_self, mul_zero]
  ring_nf at hbet0
  rw [hs5, hs4, hs3, hs2, hd5, hd4, hd3, hd2, hDelta] at hbet0
  rw [sigmaPDE_A_def, sigmaPDE_B_def]
  dsimp only
  linear_combination hbet0

/-- **Theorem 3.6 (part 2)** (`\eqref{PDEHn}`): second-order sixth-degree PDE satisfied by
`H_n(t₁, t₂)` for all `n : ℕ`, `t₁ ≠ 0`, and `0 < t₂`. -/
theorem sigmaPDE_twoTime (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    (pderiv1 (fun u v ↦ beta2 α u v n) t₁ t₂ ^ 2 +
        4 * beta2 α t₁ t₂ n * pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂ *
          (pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂ - 1)) ^ 3 =
      (pderiv1 (fun u v ↦ beta2 α u v n) t₁ t₂ ^ 2 *
          (-2 * t₂ * pderiv2 (fun u v ↦ H2 α u v n) t₁ t₂ ^ 2 +
            (2 * (n : ℝ) + α) * pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂ - (n : ℝ)) +
        2 * t₂ * pderiv2 (fun u v ↦ beta2 α u v n) t₁ t₂ *
          (pderiv1 (fun u v ↦ beta2 α u v n) t₁ t₂ *
              pderiv2 (fun u v ↦ H2 α u v n) t₁ t₂ *
              (2 * pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂ - 1) -
            pderiv2 (fun u v ↦ beta2 α u v n) t₁ t₂ *
              pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂ *
              (pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂ - 1)) +
        2 * beta2 α t₁ t₂ n *
          (2 * pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂ *
              (pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂ - 1) *
              ((2 * (n : ℝ) + α) * pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂ - (n : ℝ)) +
            t₂ * pderiv2 (fun u v ↦ H2 α u v n) t₁ t₂ ^ 2)) ^ 2 := by
  have hR : R2 α t₁ t₂ n ≠ 0 := R2_ne_zero α ht₁ ht₂ n
  have h1 := pderiv1_beta2_eq_R2 α ht₁ ht₂ n
  have h2 := pderiv2_beta2_eq_R2Star α ht₁ ht₂ n
  have hβ := beta2_eq α ht₁ ht₂ n
  rw [← t1_pderiv1_H2 α t₁ ht₂ n] at h1 h2 hβ
  rw [← two_t2_pderiv2_H2 α t₁ ht₂ n] at h2 hβ
  rw [tau2_def] at hβ
  set H₁ := pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂
  set H₂ := pderiv2 (fun u v ↦ H2 α u v n) t₁ t₂
  set β := beta2 α t₁ t₂ n
  set b₁ := pderiv1 (fun u v ↦ beta2 α u v n) t₁ t₂
  set b₂ := pderiv2 (fun u v ↦ beta2 α u v n) t₁ t₂
  set R := R2 α t₁ t₂ n
  set Rs := R2Star α t₁ t₂ n
  set K : ℝ := t₁ * (H₁ * (H₁ - 1)) / R + β * R / t₁
  have hb₁ : b₁ = t₁ * (H₁ * (H₁ - 1)) / R - β * R / t₁ := by
    field_simp [ht₁, hR] at h1 ⊢
    linear_combination h1
  have hb₂ : b₂ =
      (2 * t₂ * H₂ * (2 * t₁ * H₁ - t₁) * R - t₁ ^ 2 * (H₁ * (H₁ - 1)) * Rs - β * R ^ 2 * Rs) /
        (2 * t₂ * R ^ 2) := by
    field_simp [ht₂.ne', hR] at h2 ⊢
    linear_combination h2
  have hK : b₁ ^ 2 + 4 * β * H₁ * (H₁ - 1) = K ^ 2 := by
    rw [hb₁]
    dsimp only [K]
    field_simp [ht₁, hR]
    ring
  have hβ_poly :
      2 * t₂ * R ^ 3 * β -
        (t₁ * (2 * t₂ * H₂ * R - t₁ * H₁ * Rs) * (2 * t₂ * H₂ * R + (t₁ - t₁ * H₁) * Rs) +
          2 * t₂ * R * (t₁ * H₁ * (t₁ - t₁ * H₁)) +
          2 * t₂ * R ^ 2 * ((n : ℝ) * t₁ - (2 * (n : ℝ) + α) * t₁ * H₁)) = 0 := by
    field_simp [ht₁, ht₂.ne', hR] at hβ
    linear_combination hβ
  have hM :
      b₁ ^ 2 * (-2 * t₂ * H₂ ^ 2 + (2 * (n : ℝ) + α) * H₁ - (n : ℝ)) +
          2 * t₂ * b₂ * (b₁ * H₂ * (2 * H₁ - 1) - b₂ * H₁ * (H₁ - 1)) +
          2 * β *
            (2 * H₁ * (H₁ - 1) * ((2 * (n : ℝ) + α) * H₁ - (n : ℝ)) + t₂ * H₂ ^ 2) +
        K ^ 3 = 0 := by
    have hmul : 2 * t₁ ^ 3 * t₂ * R ^ 4 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 ht₁)) ht₂.ne')
        (pow_ne_zero 4 hR)
    apply mul_left_cancel₀ hmul
    rw [mul_zero, hb₁, hb₂]
    dsimp only [K]
    field_simp [ht₁, ht₂.ne', hR]
    linear_combination (H₁ * (H₁ - 1) * t₁ ^ 2 + R ^ 2 * β) ^ 2 * hβ_poly
  rw [hK]
  have hM' :
      b₁ ^ 2 * (-2 * t₂ * H₂ ^ 2 + (2 * (n : ℝ) + α) * H₁ - (n : ℝ)) +
          2 * t₂ * b₂ * (b₁ * H₂ * (2 * H₁ - 1) - b₂ * H₁ * (H₁ - 1)) +
          2 * β * (2 * H₁ * (H₁ - 1) * ((2 * (n : ℝ) + α) * H₁ - (n : ℝ)) + t₂ * H₂ ^ 2) =
        -K ^ 3 := by
    linarith
  rw [hM']
  ring

/-- **Theorem 3.6 (expanded form in `H_n`)**: `\eqref{PDEHn}` with `β_n`, `∂_{t₁} β_n`, and
`∂_{t₂} β_n` expanded in terms of `H_n` and its first and second partial derivatives via
`\eqref{betanHnD}` and `\eqref{DtbtH}`. -/
theorem sigmaPDE_twoTime_H2 (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    let H₀ := H2 α t₁ t₂ n
    let H₁ := pderiv1 (fun u v ↦ H2 α u v n) t₁ t₂
    let H₂ := pderiv2 (fun u v ↦ H2 α u v n) t₁ t₂
    let H₁₁ := pderiv11 (fun u v ↦ H2 α u v n) t₁ t₂
    let H₁₂ := pderiv12 (fun u v ↦ H2 α u v n) t₁ t₂
    let H₂₁ := pderiv21 (fun u v ↦ H2 α u v n) t₁ t₂
    let H₂₂ := pderiv22 (fun u v ↦ H2 α u v n) t₁ t₂
    let β := t₁ * H₁ + 2 * t₂ * H₂ - H₀ + (n : ℝ) * ((n : ℝ) + α)
    let b₁ := t₁ * H₁₁ + 2 * t₂ * H₁₂
    let b₂ := t₁ * H₂₁ + 2 * t₂ * H₂₂ + H₂
    (b₁ ^ 2 + 4 * β * H₁ * (H₁ - 1)) ^ 3 =
      (b₁ ^ 2 * (-2 * t₂ * H₂ ^ 2 + (2 * (n : ℝ) + α) * H₁ - (n : ℝ)) +
        2 * t₂ * b₂ * (b₁ * H₂ * (2 * H₁ - 1) - b₂ * H₁ * (H₁ - 1)) +
        2 * β * (2 * H₁ * (H₁ - 1) * ((2 * (n : ℝ) + α) * H₁ - (n : ℝ)) + t₂ * H₂ ^ 2)) ^ 2 := by
  dsimp only
  rw [← beta2_eq_H2_derivs α t₁ ht₂ n, ← pderiv1_beta2_eq_H2 α t₁ ht₂ n,
    ← pderiv2_beta2_eq_H2 α t₁ ht₂ n]
  exact sigmaPDE_twoTime α ht₁ ht₂ n

/-! ### Remark 4: `t₂`-independent reduction and Jimbo--Miwa--Okamoto `σ`-form -/

/-- **Remark 4 (factorization, lines 661–665)**: when `t₂`-derivatives vanish (`H₂ = 0`,
`b₂ = 0`, `b₁ = t₁ H₁₁`, `β = t₁ H₁ - H₀ + n (n + α)`), the difference of the two sides of
`\eqref{PDEHn}` factors as `((t₁ H₁₁)^2 + 4 β H₁ (H₁ - 1))^2` times the `ChenIts2010` `(3.24)`
curly-bracket expression. -/
theorem sigmaPDE_t2_indep_factorization (α t₁ t₂ H₀ H₁ H₁₁ : ℝ) (n : ℕ) :
    let β := t₁ * H₁ - H₀ + (n : ℝ) * ((n : ℝ) + α)
    let b₁ := t₁ * H₁₁
    (b₁ ^ 2 + 4 * β * H₁ * (H₁ - 1)) ^ 3 -
        (b₁ ^ 2 * (-2 * t₂ * (0 : ℝ) ^ 2 + (2 * (n : ℝ) + α) * H₁ - (n : ℝ)) +
          2 * t₂ * (0 : ℝ) * (b₁ * 0 * (2 * H₁ - 1) - 0 * H₁ * (H₁ - 1)) +
          2 * β * (2 * H₁ * (H₁ - 1) * ((2 * (n : ℝ) + α) * H₁ - (n : ℝ)) + t₂ * (0 : ℝ) ^ 2)) ^ 2 =
      ((t₁ * H₁₁) ^ 2 + 4 * β * H₁ * (H₁ - 1)) ^ 2 *
        ((t₁ * H₁₁) ^ 2 + 4 * β * H₁ * (H₁ - 1) - ((2 * (n : ℝ) + α) * H₁ - (n : ℝ)) ^ 2) := by
  dsimp only
  ring

/-- **Remark 4 (lines 661–667)**: assuming the `t₂`-independent reduction satisfies `\eqref{PDEHn}`
and the square-bracket term `(t₁ H₁₁)^2 + 4 β H₁ (H₁ - 1)` (which equals `Δ_n / t₁^2 ≥ 0`) is
nonzero, the curly-bracket equation `(3.24)` of Chen--Its (2010) holds:
`(t₁ H_n'')^2 + 4 (t₁ H_n' - H_n + n (n + α)) H_n' (H_n' - 1) - ((2 n + α) H_n' - n)^2 = 0`. -/
theorem sigmaPDE_t2_indep_ode {α t₁ t₂ H₀ H₁ H₁₁ : ℝ} {n : ℕ}
    (hpde :
      let β := t₁ * H₁ - H₀ + (n : ℝ) * ((n : ℝ) + α)
      let b₁ := t₁ * H₁₁
      (b₁ ^ 2 + 4 * β * H₁ * (H₁ - 1)) ^ 3 =
        (b₁ ^ 2 * ((2 * (n : ℝ) + α) * H₁ - (n : ℝ)) +
          2 * β * (2 * H₁ * (H₁ - 1) * ((2 * (n : ℝ) + α) * H₁ - (n : ℝ)))) ^ 2)
    (hΔ : (t₁ * H₁₁) ^ 2 + 4 * (t₁ * H₁ - H₀ + (n : ℝ) * ((n : ℝ) + α)) * H₁ * (H₁ - 1) ≠ 0) :
    (t₁ * H₁₁) ^ 2 +
        4 * (t₁ * H₁ - H₀ + (n : ℝ) * ((n : ℝ) + α)) * H₁ * (H₁ - 1) -
        ((2 * (n : ℝ) + α) * H₁ - (n : ℝ)) ^ 2 = 0 := by
  have hfac := sigmaPDE_t2_indep_factorization α t₁ t₂ H₀ H₁ H₁₁ n
  have hlhs :
      (t₁ * H₁₁) ^ 2 +
          4 * (t₁ * H₁ - H₀ + (n : ℝ) * ((n : ℝ) + α)) * H₁ * (H₁ - 1) ≠ 0 := hΔ
  have hzero :
      ((t₁ * H₁₁) ^ 2 + 4 * (t₁ * H₁ - H₀ + (n : ℝ) * ((n : ℝ) + α)) * H₁ * (H₁ - 1)) ^ 2 *
        ((t₁ * H₁₁) ^ 2 + 4 * (t₁ * H₁ - H₀ + (n : ℝ) * ((n : ℝ) + α)) * H₁ * (H₁ - 1) -
          ((2 * (n : ℝ) + α) * H₁ - (n : ℝ)) ^ 2) = 0 := by
    rw [← hfac]
    dsimp only at hpde ⊢
    linear_combination hpde
  exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 hlhs)

/-- **Remark 4 (lines 667–668)**: under the Jimbo--Miwa--Okamoto shift
`σ_n(t₁) = H_n(t₁) - t₁ / 2 - n (n + α) / 2` (so `H_n' = σ_n' + 1 / 2` and `H_n'' = σ_n''`),
equation `(3.24)` transforms into the Jimbo--Miwa--Okamoto `σ`-form equation for `σ_n`. -/
theorem jimbo_miwa_okamoto_sigma_eq {α t₁ σ₀ σ₁ σ₁₁ : ℝ} {n : ℕ}
    (hode :
      let H₀ := σ₀ + t₁ / 2 + (n : ℝ) * ((n : ℝ) + α) / 2
      let H₁ := σ₁ + 1 / 2
      let H₁₁ := σ₁₁
      (t₁ * H₁₁) ^ 2 +
          4 * (t₁ * H₁ - H₀ + (n : ℝ) * ((n : ℝ) + α)) * H₁ * (H₁ - 1) -
          ((2 * (n : ℝ) + α) * H₁ - (n : ℝ)) ^ 2 = 0) :
    (t₁ * σ₁₁) ^ 2 + (4 * σ₁ ^ 2 - 1) * (t₁ * σ₁ - σ₀) -
        (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) * α + α ^ 2) * σ₁ ^ 2 -
        α * (2 * (n : ℝ) + α) * σ₁ -
        (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) * α + α ^ 2) / 4 = 0 := by
  dsimp only at hode
  linear_combination hode

end Papers.arxiv_2603_00391

end
