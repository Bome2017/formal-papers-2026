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

public import Papers.arxiv_2603_00391.TwoTimeDifference

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Two-Time Generalized Toda Equations and Coupled Painlevé III' PDE System

Formalizes Sections 3.1 and 3.2 of Lyu--Lyu (`arXiv:2603.00391v1`) for the two-variable (`m = 2`)
singularly perturbed Laguerre weight `w2 α t₁ t₂`:
* Lemma 3.1 (`\eqref{hnD1}`–`\eqref{alphaD1}`): first-order partial derivatives of `log h_n`,
  `log β_n`, `β_n`, `p(n, t₁, t₂)`, and `α_n`.
* Proposition 3.2 (`\eqref{alphaDbeta}`–`\eqref{betaDD}`): two-variable generalized Toda
  equations and second-order Toda molecule equation for `log β_n`.
* Lemma 3.3 (`\eqref{rnRD}`–`\eqref{Ric2}`): first-order Riccati-like PDE system for
  `{R_n, R_n^*, r_n, r_n^*}` valid for all `n : ℕ`.
* Theorem 3.4 (`\eqref{RnRn*PDE1}`–`\eqref{RnRn*PDE2}`): coupled second-order PDEs for
  `R_n` and `R_n^*` valid for all `n : ℕ`.
* Remark 2 (lines 499–511): exact integral ratio formula for `T_n / (2 t₂)` and the `t₂ → 0⁺`
  reduction of `\eqref{RnRn*PDE1}` to the Painlevé III' ODE (`\eqref{Rode}`) and of
  `\eqref{RnRn*PDE2}` to `0 = 0`.

## Main declarations

* `t1_pderiv1_log_h2`, `two_t2_pderiv2_log_h2`, `t1_pderiv1_log_beta2`,
  `two_t2_pderiv2_log_beta2`, `t1_pderiv1_beta2`, `two_t2_pderiv2_beta2`, `t1_pderiv1_p2`,
  `two_t2_pderiv2_p2`, `t1_pderiv1_alpha2`, `two_t2_pderiv2_alpha2`: Lemma 3.1.
* `todaOp2`, `todaOp2_eq_todaOp`, `todaOp2_tVec2`, `toda_alpha2`, `toda_log_beta2`,
  `toda_secondOrder_log_beta2`: Proposition 3.2.
* `S2`, `T2`, `Theta2`, `contDiffOn_S2`, `riccati_S2_1`, `riccati_S2_2`, `riccati_r2_1`,
  `riccati_r2_2`: Lemma 3.3.
* `coupled_pde1_twoTime`, `coupled_pde2_twoTime`: Theorem 3.4.
* `T2_div_two_t2`, `painleve_III_prime_reduction`, `coupled_pde2_tendsto_zero`: Remark 2.

## Source correspondence

`pLUEdoubletime.tex` (`arXiv:2603.00391v1`, Sections 3.1–3.2,
lines 342–512): Lemma 3.1 (`\eqref{hnD1}`–`\eqref{alphaD1}`), Proposition 3.2
(`\eqref{alphaDbeta}`–`\eqref{betaDD}`), Lemma 3.3 (`\eqref{rnRD}`–`\eqref{Ric2}`), Theorem 3.4
(`\eqref{RnRn*PDE1}`–`\eqref{RnRn*PDE2}`), Remark 2 (lines 499–511, `\eqref{Rode}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_00391

open Filter Finset MeasureTheory Set
open scoped ContDiff Polynomial Topology

/-! ### Lemma 3.1: First-order partial derivatives of `h_n`, `β_n`, `p_n`, and `α_n` -/

/-- **Lemma 3.1(i)** (`\eqref{hnD1}`, `t₁`-derivative): `t₁ ∂_{t₁} log h_n = -R_n`. -/
theorem t1_pderiv1_log_h2 (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    t₁ * pderiv1 (fun u v ↦ Real.log (h2 α u v n)) t₁ t₂ = -R2 α t₁ t₂ n := by
  have h := partialDeriv_log_normSq_generalM α (tVec2_mem_validParam t₁ ht₂) n 0
  rw [← pderiv1_tVec2 (fun s ↦ Real.log (normSq 2 α s n)) t₁ t₂] at h
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul, tVec2_zero] at h
  exact h

/-- **Lemma 3.1(i)** (`\eqref{hnD1}`, `t₂`-derivative): `2 t₂ ∂_{t₂} log h_n = -R_n^*`. -/
theorem two_t2_pderiv2_log_h2 (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    2 * t₂ * pderiv2 (fun u v ↦ Real.log (h2 α u v n)) t₁ t₂ = -R2Star α t₁ t₂ n := by
  have h := partialDeriv_log_normSq_generalM α (tVec2_mem_validParam t₁ ht₂) n 1
  rw [← pderiv2_tVec2 (fun s ↦ Real.log (normSq 2 α s n)) t₁ t₂] at h
  simp only [Fin.val_one, Nat.cast_one, one_add_one_eq_two, tVec2_one] at h
  exact h

/-- **Lemma 3.1(i)** (`\eqref{lnbetaD1}`, `t₁`-derivative, `1 ≤ n`):
`t₁ ∂_{t₁} log β_n = R_{n-1} - R_n`. -/
theorem t1_pderiv1_log_beta2 (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) {n : ℕ} (hn : 1 ≤ n) :
    t₁ * pderiv1 (fun u v ↦ Real.log (beta2 α u v n)) t₁ t₂ =
      R2 α t₁ t₂ (n - 1) - R2 α t₁ t₂ n := by
  have h := partialDeriv_log_recBeta_generalM α (tVec2_mem_validParam t₁ ht₂) hn 0
  rw [← pderiv1_tVec2 (fun s ↦ Real.log (recBeta 2 α s n)) t₁ t₂] at h
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul, tVec2_zero] at h
  exact h

/-- **Lemma 3.1(i)** (`\eqref{lnbetaD1}`, `t₂`-derivative, `1 ≤ n`):
`2 t₂ ∂_{t₂} log β_n = R_{n-1}^* - R_n^*`. -/
theorem two_t2_pderiv2_log_beta2 (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) {n : ℕ} (hn : 1 ≤ n) :
    2 * t₂ * pderiv2 (fun u v ↦ Real.log (beta2 α u v n)) t₁ t₂ =
      R2Star α t₁ t₂ (n - 1) - R2Star α t₁ t₂ n := by
  have h := partialDeriv_log_recBeta_generalM α (tVec2_mem_validParam t₁ ht₂) hn 1
  rw [← pderiv2_tVec2 (fun s ↦ Real.log (recBeta 2 α s n)) t₁ t₂] at h
  simp only [Fin.val_one, Nat.cast_one, one_add_one_eq_two, tVec2_one] at h
  exact h

/-- First-order `t₁`-derivative of `β_n` (line 459): `t₁ ∂_{t₁} β_n = β_n (R_{n-1} - R_n)`,
valid for all `n : ℕ`. -/
theorem t1_pderiv1_beta2 (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    t₁ * pderiv1 (fun u v ↦ beta2 α u v n) t₁ t₂ =
      beta2 α t₁ t₂ n * (R2 α t₁ t₂ (n - 1) - R2 α t₁ t₂ n) := by
  cases n with
  | zero => simp [pderiv1_def]
  | succ k =>
    have h := partialDeriv_recBeta_generalM α (tVec2_mem_validParam t₁ ht₂) (Nat.succ_pos k) 0
    rw [← pderiv1_tVec2 (fun s ↦ recBeta 2 α s (k + 1)) t₁ t₂] at h
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul, tVec2_zero] at h
    exact h

/-- First-order `t₂`-derivative of `β_n` (line 460): `2 t₂ ∂_{t₂} β_n = β_n (R_{n-1}^* - R_n^*)`,
valid for all `n : ℕ`. -/
theorem two_t2_pderiv2_beta2 (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    2 * t₂ * pderiv2 (fun u v ↦ beta2 α u v n) t₁ t₂ =
      beta2 α t₁ t₂ n * (R2Star α t₁ t₂ (n - 1) - R2Star α t₁ t₂ n) := by
  cases n with
  | zero => simp [pderiv2_def]
  | succ k =>
    have h := partialDeriv_recBeta_generalM α (tVec2_mem_validParam t₁ ht₂) (Nat.succ_pos k) 1
    rw [← pderiv2_tVec2 (fun s ↦ recBeta 2 α s (k + 1)) t₁ t₂] at h
    simp only [Fin.val_one, Nat.cast_one, one_add_one_eq_two, tVec2_one] at h
    exact h

/-- **Lemma 3.1(ii)** (`\eqref{pD1}`, `t₁`-derivative): `t₁ ∂_{t₁} p(n, t₁, t₂) = r_n`. -/
theorem t1_pderiv1_p2 (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    t₁ * pderiv1 (fun u v ↦ p2 α u v n) t₁ t₂ = r2 α t₁ t₂ n := by
  have h := partialDeriv_subleadingP_generalM α (tVec2_mem_validParam t₁ ht₂) n 0
  rw [← pderiv1_tVec2 (fun s ↦ subleadingP 2 α s n) t₁ t₂] at h
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul, tVec2_zero] at h
  exact h

/-- **Lemma 3.1(ii)** (`\eqref{pD1}`, `t₂`-derivative): `2 t₂ ∂_{t₂} p(n, t₁, t₂) = r_n^*`. -/
theorem two_t2_pderiv2_p2 (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    2 * t₂ * pderiv2 (fun u v ↦ p2 α u v n) t₁ t₂ = r2Star α t₁ t₂ n := by
  have h := partialDeriv_subleadingP_generalM α (tVec2_mem_validParam t₁ ht₂) n 1
  rw [← pderiv2_tVec2 (fun s ↦ subleadingP 2 α s n) t₁ t₂] at h
  simp only [Fin.val_one, Nat.cast_one, one_add_one_eq_two, tVec2_one] at h
  exact h

/-- **Lemma 3.1(ii)** (`\eqref{alphaD1}`, `t₁`-derivative): `t₁ ∂_{t₁} α_n = r_n - r_{n+1}`. -/
theorem t1_pderiv1_alpha2 (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    t₁ * pderiv1 (fun u v ↦ alpha2 α u v n) t₁ t₂ = r2 α t₁ t₂ n - r2 α t₁ t₂ (n + 1) := by
  have h := partialDeriv_recAlpha_generalM α (tVec2_mem_validParam t₁ ht₂) n 0
  rw [← pderiv1_tVec2 (fun s ↦ recAlpha 2 α s n) t₁ t₂] at h
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul, tVec2_zero] at h
  exact h

/-- **Lemma 3.1(ii)** (`\eqref{alphaD1}`, `t₂`-derivative):
`2 t₂ ∂_{t₂} α_n = r_n^* - r_{n+1}^*`. -/
theorem two_t2_pderiv2_alpha2 (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    2 * t₂ * pderiv2 (fun u v ↦ alpha2 α u v n) t₁ t₂ =
      r2Star α t₁ t₂ n - r2Star α t₁ t₂ (n + 1) := by
  have h := partialDeriv_recAlpha_generalM α (tVec2_mem_validParam t₁ ht₂) n 1
  rw [← pderiv2_tVec2 (fun s ↦ recAlpha 2 α s n) t₁ t₂] at h
  simp only [Fin.val_one, Nat.cast_one, one_add_one_eq_two, tVec2_one] at h
  exact h

/-! ### Proposition 3.2: Two-variable generalized Toda equations -/

/-- Two-variable second-order Toda differential operator (`\eqref{betaDD}`, line 403):
`t₁^2 ∂_{t₁ t₁} + 2 t₁ t₂ (∂_{t₁ t₂} + ∂_{t₂ t₁}) + 4 t₂^2 ∂_{t₂ t₂} + 2 t₂ ∂_{t₂}`. -/
noncomputable def todaOp2 (f : ℝ → ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ :=
  t₁ ^ 2 * pderiv11 f t₁ t₂ + 2 * t₁ * t₂ * (pderiv12 f t₁ t₂ + pderiv21 f t₁ t₂) +
    4 * t₂ ^ 2 * pderiv22 f t₁ t₂ + 2 * t₂ * pderiv2 f t₁ t₂

theorem todaOp2_def (f : ℝ → ℝ → ℝ) (t₁ t₂ : ℝ) :
    todaOp2 f t₁ t₂ =
      t₁ ^ 2 * pderiv11 f t₁ t₂ + 2 * t₁ * t₂ * (pderiv12 f t₁ t₂ + pderiv21 f t₁ t₂) +
        4 * t₂ ^ 2 * pderiv22 f t₁ t₂ + 2 * t₂ * pderiv2 f t₁ t₂ :=
  rfl

/-- Bridge from `todaOp2` to the general-`m` operator `todaOp 2` on `Fin 2 → ℝ`. -/
theorem todaOp2_eq_todaOp (f : ℝ → ℝ → ℝ) (t₁ t₂ : ℝ) :
    todaOp2 f t₁ t₂ = todaOp 2 (fun s : Fin 2 → ℝ ↦ f (s 0) (s 1)) (tVec2 t₁ t₂) := by
  have hf0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
  have hf1 : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by decide
  rw [todaOp_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hf0, hf1,
    Finset.sum_singleton, Finset.sum_empty, add_zero, todaOp2_def, pderiv11_eq_partialDeriv₂,
    pderiv12_eq_partialDeriv₂, pderiv21_eq_partialDeriv₂, pderiv22_eq_partialDeriv₂,
    pderiv2_eq_partialDeriv]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_add, one_add_one_eq_two,
    one_mul, mul_zero, zero_mul, tVec2_zero, tVec2_one]
  ring

/-- Evaluating `todaOp2` on `g ∘ tVec2` equals `todaOp 2 g`. -/
theorem todaOp2_tVec2 (g : (Fin 2 → ℝ) → ℝ) (t₁ t₂ : ℝ) :
    todaOp2 (fun u v ↦ g (tVec2 u v)) t₁ t₂ = todaOp 2 g (tVec2 t₁ t₂) := by
  rw [todaOp2_eq_todaOp]
  simp only [tVec2_eta]

/-- **Proposition 3.2** (`\eqref{alphaDbeta}`):
`(t₁ ∂_{t₁} + 2 t₂ ∂_{t₂}) α_n = β_n - β_{n+1} + α_n`. -/
theorem toda_alpha2 (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    t₁ * pderiv1 (fun u v ↦ alpha2 α u v n) t₁ t₂ +
        2 * t₂ * pderiv2 (fun u v ↦ alpha2 α u v n) t₁ t₂ =
      beta2 α t₁ t₂ n - beta2 α t₁ t₂ (n + 1) + alpha2 α t₁ t₂ n := by
  have h := toda_recAlpha_generalM α (tVec2_mem_validParam t₁ ht₂) n
  rw [Fin.sum_univ_two, ← pderiv1_tVec2 (fun s ↦ recAlpha 2 α s n) t₁ t₂,
    ← pderiv2_tVec2 (fun s ↦ recAlpha 2 α s n) t₁ t₂] at h
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_add, one_add_one_eq_two,
    one_mul, tVec2_zero, tVec2_one] at h
  exact h

/-- **Proposition 3.2** (`\eqref{betaDalpha}`, `1 ≤ n`):
`(t₁ ∂_{t₁} + 2 t₂ ∂_{t₂}) log β_n = α_{n-1} - α_n + 2`. -/
theorem toda_log_beta2 (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) {n : ℕ} (hn : 1 ≤ n) :
    t₁ * pderiv1 (fun u v ↦ Real.log (beta2 α u v n)) t₁ t₂ +
        2 * t₂ * pderiv2 (fun u v ↦ Real.log (beta2 α u v n)) t₁ t₂ =
      alpha2 α t₁ t₂ (n - 1) - alpha2 α t₁ t₂ n + 2 := by
  have h := toda_log_recBeta_generalM α (tVec2_mem_validParam t₁ ht₂) hn
  rw [Fin.sum_univ_two, ← pderiv1_tVec2 (fun s ↦ Real.log (recBeta 2 α s n)) t₁ t₂,
    ← pderiv2_tVec2 (fun s ↦ Real.log (recBeta 2 α s n)) t₁ t₂] at h
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_add, one_add_one_eq_two,
    one_mul, tVec2_zero, tVec2_one] at h
  exact h

/-- **Proposition 3.2** (`\eqref{betaDD}`, `1 ≤ n`): two-variable generalized Toda molecule
equation `todaOp2 (log β_n) = β_{n-1} - 2 β_n + β_{n+1} - 2`. -/
theorem toda_secondOrder_log_beta2 (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) {n : ℕ} (hn : 1 ≤ n) :
    todaOp2 (fun u v ↦ Real.log (beta2 α u v n)) t₁ t₂ =
      beta2 α t₁ t₂ (n - 1) - 2 * beta2 α t₁ t₂ n + beta2 α t₁ t₂ (n + 1) - 2 := by
  have h := toda_secondOrder_log_recBeta_generalM α (tVec2_mem_validParam t₁ ht₂) hn
  rw [← todaOp2_tVec2 (fun s ↦ Real.log (recBeta 2 α s n)) t₁ t₂] at h
  exact h

/-! ### Lemma 3.3: Riccati-like PDE system for `{R_n, R_n^*, r_n, r_n^*}` -/

/-- The sum `S_n(t₁, t₂) := R_n(t₁, t₂) + R_n^*(t₁, t₂)` (Theorem 3.4, line 495). -/
noncomputable def S2 (α t₁ t₂ : ℝ) (n : ℕ) : ℝ := R2 α t₁ t₂ n + R2Star α t₁ t₂ n

theorem S2_def (α t₁ t₂ : ℝ) (n : ℕ) : S2 α t₁ t₂ n = R2 α t₁ t₂ n + R2Star α t₁ t₂ n := rfl

/-- The ratio `T_n(t₁, t₂) := R_n^*(t₁, t₂) / R_n(t₁, t₂)` (Theorem 3.4, line 495). -/
noncomputable def T2 (α t₁ t₂ : ℝ) (n : ℕ) : ℝ := R2Star α t₁ t₂ n / R2 α t₁ t₂ n

theorem T2_def (α t₁ t₂ : ℝ) (n : ℕ) : T2 α t₁ t₂ n = R2Star α t₁ t₂ n / R2 α t₁ t₂ n := rfl

/-- The auxiliary quadratic combination `Θ_n(t₁, t₂)` appearing in Lemma 3.3 (line 447). -/
noncomputable def Theta2 (α t₁ t₂ : ℝ) (n : ℕ) : ℝ :=
  (1 / tau2 t₁ t₂) * (T2 α t₁ t₂ n * r2 α t₁ t₂ n - r2Star α t₁ t₂ n) *
      (T2 α t₁ t₂ n * (t₁ - r2 α t₁ t₂ n) + r2Star α t₁ t₂ n) +
    (2 * (n : ℝ) + α) * r2 α t₁ t₂ n - (n : ℝ) * t₁

theorem Theta2_def (α t₁ t₂ : ℝ) (n : ℕ) :
    Theta2 α t₁ t₂ n =
      (1 / tau2 t₁ t₂) * (T2 α t₁ t₂ n * r2 α t₁ t₂ n - r2Star α t₁ t₂ n) *
          (T2 α t₁ t₂ n * (t₁ - r2 α t₁ t₂ n) + r2Star α t₁ t₂ n) +
        (2 * (n : ℝ) + α) * r2 α t₁ t₂ n - (n : ℝ) * t₁ :=
  rfl

/-- Joint `C^∞` smoothness of `S2` on `ValidParam 2`. -/
theorem contDiffOn_S2 (α : ℝ) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ S2 α (s 0) (s 1) n) (ValidParam 2 (by decide)) :=
  (contDiffOn_R2 α n).add (contDiffOn_R2Star α n)

/-- **Lemma 3.3 (eq. 1)** (`\eqref{rnRD}`):
`t₁ ∂_{t₁} S_n = 2 r_n + (2 n + 1 + α + S_n) R_n - t₁`, valid for all `n : ℕ`. -/
theorem riccati_S2_1 (α t₁ : ℝ) {t₂ : ℝ} (ht₂ : 0 < t₂) (n : ℕ) :
    t₁ * pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂ =
      2 * r2 α t₁ t₂ n + (2 * (n : ℝ) + 1 + α + S2 α t₁ t₂ n) * R2 α t₁ t₂ n - t₁ := by
  have hcongr : pderiv1 (fun u v ↦ alpha2 α u v n) t₁ t₂ =
      pderiv1 (fun u v ↦ (2 * (n : ℝ) + 1 + α) + S2 α u v n) t₁ t₂ :=
    pderiv1_congr_validParam t₁ ht₂ fun u v hv ↦ by
      rw [alpha2_eq α u hv n, S2_def]; ring
  have hd : pderiv1 (fun u v ↦ alpha2 α u v n) t₁ t₂ = pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂ := by
    rw [hcongr, pderiv1_def, pderiv1_def, deriv_const_add]
  have hα := t1_pderiv1_alpha2 α t₁ ht₂ n
  have hr := diffEq_r2 α t₁ ht₂ n
  rw [hd] at hα
  rw [S2_def]
  linarith

/-- **Lemma 3.3 (eq. 2)** (`\eqref{rn*RD}`):
`2 t₂ ∂_{t₂} S_n = 2 r_n^* + (2 n + 1 + α + S_n) R_n^* - τ R_n`, valid for all `n : ℕ`. -/
theorem riccati_S2_2 (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    2 * t₂ * pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂ =
      2 * r2Star α t₁ t₂ n + (2 * (n : ℝ) + 1 + α + S2 α t₁ t₂ n) * R2Star α t₁ t₂ n -
        tau2 t₁ t₂ * R2 α t₁ t₂ n := by
  have hcongr : pderiv2 (fun u v ↦ alpha2 α u v n) t₁ t₂ =
      pderiv2 (fun u v ↦ (2 * (n : ℝ) + 1 + α) + S2 α u v n) t₁ t₂ :=
    pderiv2_congr_validParam t₁ ht₂ fun u v hv ↦ by
      rw [alpha2_eq α u hv n, S2_def]; ring
  have hd : pderiv2 (fun u v ↦ alpha2 α u v n) t₁ t₂ = pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂ := by
    rw [hcongr, pderiv2_def, pderiv2_def, deriv_const_add]
  have hα := two_t2_pderiv2_alpha2 α t₁ ht₂ n
  have hr := diffEq_r2Star α ht₁ ht₂ n
  rw [hd] at hα
  rw [S2_def]
  linarith

private lemma beta2_mul_R2_eq (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    beta2 α t₁ t₂ n * R2 α t₁ t₂ n =
      -Theta2 α t₁ t₂ n - r2 α t₁ t₂ n * (r2 α t₁ t₂ n - t₁) / R2 α t₁ t₂ n := by
  have hR : R2 α t₁ t₂ n ≠ 0 := R2_ne_zero α ht₁ ht₂ n
  have hτ : tau2 t₁ t₂ ≠ 0 := tau2_ne_zero ht₁ ht₂
  have hβ := beta2_eq α ht₁ ht₂ n
  rw [Theta2_def, T2_def]
  field_simp [hR, hτ] at hβ ⊢
  linear_combination hβ

/-- **Lemma 3.3 (eq. 3)** (`\eqref{Ric1}`):
`t₁ ∂_{t₁} (r_n + r_n^*) = Θ_n + r_n + 2 r_n (r_n - t₁) / R_n`, valid for all `n : ℕ`. -/
theorem riccati_r2_1 (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    t₁ * pderiv1 (fun u v ↦ r2 α u v n + r2Star α u v n) t₁ t₂ =
      Theta2 α t₁ t₂ n + r2 α t₁ t₂ n +
        2 * r2 α t₁ t₂ n * (r2 α t₁ t₂ n - t₁) / R2 α t₁ t₂ n := by
  have hcongr : pderiv1 (fun u v ↦ r2 α u v n + r2Star α u v n) t₁ t₂ =
      pderiv1 (fun u v ↦ p2 α u v n + beta2 α u v n) t₁ t₂ :=
    pderiv1_congr_validParam t₁ ht₂ fun u v hv ↦ by linarith [p2_eq_r_sub_beta2 α u hv n]
  have hadd : pderiv1 (fun u v ↦ p2 α u v n + beta2 α u v n) t₁ t₂ =
      pderiv1 (fun u v ↦ p2 α u v n) t₁ t₂ + pderiv1 (fun u v ↦ beta2 α u v n) t₁ t₂ :=
    deriv_fun_add
      (differentiableAt_pderiv1_of_contDiffOn (f := fun u v ↦ p2 α u v n)
        (contDiffOn_p2 α n) t₁ ht₂)
      (differentiableAt_pderiv1_of_contDiffOn (f := fun u v ↦ beta2 α u v n)
        (contDiffOn_beta2 α n) t₁ ht₂)
  have hR : R2 α t₁ t₂ n ≠ 0 := R2_ne_zero α ht₁ ht₂ n
  have hp := t1_pderiv1_p2 α t₁ ht₂ n
  have hβ := t1_pderiv1_beta2 α t₁ ht₂ n
  have h6 := s2prime_eq6_twoTime α t₁ ht₂ n
  have hβR := beta2_mul_R2_eq α ht₁ ht₂ n
  rw [hcongr, hadd, mul_add, hp, hβ]
  field_simp [hR] at hβR ⊢
  linear_combination h6 - hβR

/-- **Lemma 3.3 (eq. 4)** (`\eqref{Ric2}`):
`2 t₂ ∂_{t₂} (r_n + r_n^*) = T_n Θ_n + r_n^* + r_n^* (2 r_n - t₁) / R_n`, valid for all `n : ℕ`. -/
theorem riccati_r2_2 (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    2 * t₂ * pderiv2 (fun u v ↦ r2 α u v n + r2Star α u v n) t₁ t₂ =
      T2 α t₁ t₂ n * Theta2 α t₁ t₂ n + r2Star α t₁ t₂ n +
        r2Star α t₁ t₂ n * (2 * r2 α t₁ t₂ n - t₁) / R2 α t₁ t₂ n := by
  have hcongr : pderiv2 (fun u v ↦ r2 α u v n + r2Star α u v n) t₁ t₂ =
      pderiv2 (fun u v ↦ p2 α u v n + beta2 α u v n) t₁ t₂ :=
    pderiv2_congr_validParam t₁ ht₂ fun u v hv ↦ by linarith [p2_eq_r_sub_beta2 α u hv n]
  have hadd : pderiv2 (fun u v ↦ p2 α u v n + beta2 α u v n) t₁ t₂ =
      pderiv2 (fun u v ↦ p2 α u v n) t₁ t₂ + pderiv2 (fun u v ↦ beta2 α u v n) t₁ t₂ :=
    deriv_fun_add
      (differentiableAt_pderiv2_of_contDiffOn (f := fun u v ↦ p2 α u v n)
        (contDiffOn_p2 α n) t₁ ht₂)
      (differentiableAt_pderiv2_of_contDiffOn (f := fun u v ↦ beta2 α u v n)
        (contDiffOn_beta2 α n) t₁ ht₂)
  have hR : R2 α t₁ t₂ n ≠ 0 := R2_ne_zero α ht₁ ht₂ n
  have hp := two_t2_pderiv2_p2 α t₁ ht₂ n
  have hβ := two_t2_pderiv2_beta2 α t₁ ht₂ n
  have hpred := beta2_mul_R2Star_pred α ht₁ ht₂ n
  have hβR := beta2_mul_R2_eq α ht₁ ht₂ n
  rw [hcongr, hadd, mul_add, hp, hβ, T2_def]
  field_simp [hR] at hpred hβR ⊢
  apply mul_left_cancel₀ hR
  linear_combination hpred - R2Star α t₁ t₂ n * hβR

/-! ### Theorem 3.4: Coupled second-order PDEs for `R_n` and `R_n^*` -/

private lemma two_mul_r2_add_r2Star (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    2 * (r2 α t₁ t₂ n + r2Star α t₁ t₂ n) =
      t₁ * pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂ +
        2 * t₂ * pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂ -
        (2 * (n : ℝ) + 1 + α + S2 α t₁ t₂ n) * S2 α t₁ t₂ n + t₁ +
        (2 * t₂ / t₁) * R2 α t₁ t₂ n := by
  have h1 := riccati_S2_1 α t₁ ht₂ n
  have h2 := riccati_S2_2 α ht₁ ht₂ n
  rw [tau2_def] at h2
  have hS : S2 α t₁ t₂ n = R2 α t₁ t₂ n + R2Star α t₁ t₂ n := rfl
  linear_combination -h1 - h2 + (2 * (n : ℝ) + 1 + α + S2 α t₁ t₂ n) * hS

private lemma two_t1_pderiv1_r2_add_r2Star (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂)
    (n : ℕ) :
    2 * (t₁ * pderiv1 (fun u v ↦ r2 α u v n + r2Star α u v n) t₁ t₂) =
      t₁ ^ 2 * pderiv11 (fun u v ↦ S2 α u v n) t₁ t₂ +
        2 * t₁ * t₂ * pderiv12 (fun u v ↦ S2 α u v n) t₁ t₂ +
        (1 - (2 * (n : ℝ) + 1 + α + 2 * S2 α t₁ t₂ n)) *
          (t₁ * pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂) +
        t₁ - 2 * t₂ / t₁ * R2 α t₁ t₂ n + 2 * t₂ * pderiv1 (fun u v ↦ R2 α u v n) t₁ t₂ := by
  let S : ℝ → ℝ → ℝ := fun u v ↦ S2 α u v n
  have hS : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ S (s 0) (s 1)) (ValidParam 2 (by decide)) :=
    contDiffOn_S2 α n
  have hdS := hasDerivAt_pderiv1_of_contDiffOn hS t₁ ht₂
  have hd1S := hasDerivAt_pderiv1_of_contDiffOn (contDiffOn_pderiv1 hS) t₁ ht₂
  have hd2S := hasDerivAt_pderiv1_of_contDiffOn (contDiffOn_pderiv2 hS) t₁ ht₂
  have hdR := hasDerivAt_pderiv1_of_contDiffOn (f := fun u v ↦ R2 α u v n)
    (contDiffOn_R2 α n) t₁ ht₂
  have hterm1 := (hasDerivAt_id t₁).mul hd1S
  have hterm2 := hd2S.const_mul (2 * t₂)
  have hterm3 := (hdS.const_add (2 * (n : ℝ) + 1 + α)).mul hdS
  have hterm4 := hasDerivAt_id t₁
  have hterm5 := ((hasDerivAt_const t₁ (2 * t₂)).div (hasDerivAt_id t₁) ht₁).mul hdR
  have hrhs := (((hterm1.add hterm2).sub hterm3).add hterm4).add hterm5
  have heq : (fun u ↦ 2 * (r2 α u t₂ n + r2Star α u t₂ n)) =ᶠ[𝓝 t₁]
      (fun u ↦ u * pderiv1 S u t₂ + 2 * t₂ * pderiv2 S u t₂ -
        (2 * (n : ℝ) + 1 + α + S u t₂) * S u t₂ + u + (2 * t₂ / u) * R2 α u t₂ n) := by
    filter_upwards [isOpen_ne.mem_nhds ht₁] with u hu
    exact two_mul_r2_add_r2Star α hu ht₂ n
  have hderiv := (heq.deriv_eq).trans hrhs.deriv
  rw [deriv_const_mul_field (2 : ℝ)] at hderiv
  change 2 * pderiv1 (fun u v ↦ r2 α u v n + r2Star α u v n) t₁ t₂ = _ at hderiv
  have hmul : 2 * (t₁ * pderiv1 (fun u v ↦ r2 α u v n + r2Star α u v n) t₁ t₂) =
      t₁ * (2 * pderiv1 (fun u v ↦ r2 α u v n + r2Star α u v n) t₁ t₂) := by ring
  rw [hmul, hderiv]
  simp only [Pi.div_apply, id_eq, pderiv11_def, pderiv12_def, S]
  field_simp [ht₁]
  ring

private lemma four_t2_pderiv2_r2_add_r2Star (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂)
    (n : ℕ) :
    2 * (2 * t₂ * pderiv2 (fun u v ↦ r2 α u v n + r2Star α u v n) t₁ t₂) =
      4 * t₂ ^ 2 * pderiv22 (fun u v ↦ S2 α u v n) t₁ t₂ +
        2 * t₁ * t₂ * pderiv21 (fun u v ↦ S2 α u v n) t₁ t₂ +
        (2 - (2 * (n : ℝ) + 1 + α + 2 * S2 α t₁ t₂ n)) *
          (2 * t₂ * pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂) +
        4 * t₂ / t₁ * R2 α t₁ t₂ n + 4 * t₂ ^ 2 / t₁ * pderiv2 (fun u v ↦ R2 α u v n) t₁ t₂ := by
  let S : ℝ → ℝ → ℝ := fun u v ↦ S2 α u v n
  have hS : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ S (s 0) (s 1)) (ValidParam 2 (by decide)) :=
    contDiffOn_S2 α n
  have hdS := hasDerivAt_pderiv2_of_contDiffOn hS t₁ ht₂
  have hd1S := hasDerivAt_pderiv2_of_contDiffOn (contDiffOn_pderiv1 hS) t₁ ht₂
  have hd2S := hasDerivAt_pderiv2_of_contDiffOn (contDiffOn_pderiv2 hS) t₁ ht₂
  have hdR := hasDerivAt_pderiv2_of_contDiffOn (f := fun u v ↦ R2 α u v n)
    (contDiffOn_R2 α n) t₁ ht₂
  have hterm1 := hd1S.const_mul t₁
  have hterm2 := ((hasDerivAt_id t₂).const_mul (2 : ℝ)).mul hd2S
  have hterm3 := (hdS.const_add (2 * (n : ℝ) + 1 + α)).mul hdS
  have hterm4 := hasDerivAt_const t₂ t₁
  have hterm5 := (((hasDerivAt_id t₂).const_mul (2 : ℝ)).div_const t₁).mul hdR
  have hrhs := (((hterm1.add hterm2).sub hterm3).add hterm4).add hterm5
  have heq : (fun v ↦ 2 * (r2 α t₁ v n + r2Star α t₁ v n)) =ᶠ[𝓝 t₂]
      (fun v ↦ t₁ * pderiv1 S t₁ v + 2 * v * pderiv2 S t₁ v -
        (2 * (n : ℝ) + 1 + α + S t₁ v) * S t₁ v + t₁ + (2 * v / t₁) * R2 α t₁ v n) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht₂] with v hv
    exact two_mul_r2_add_r2Star α ht₁ hv n
  have hderiv := (heq.deriv_eq).trans hrhs.deriv
  rw [deriv_const_mul_field (2 : ℝ)] at hderiv
  change 2 * pderiv2 (fun u v ↦ r2 α u v n + r2Star α u v n) t₁ t₂ = _ at hderiv
  have hmul : 2 * (2 * t₂ * pderiv2 (fun u v ↦ r2 α u v n + r2Star α u v n) t₁ t₂) =
      2 * t₂ * (2 * pderiv2 (fun u v ↦ r2 α u v n + r2Star α u v n) t₁ t₂) := by ring
  rw [hmul, hderiv]
  simp only [id_eq, pderiv21_def, pderiv22_def, S]
  field_simp [ht₁]
  ring

/-- **Theorem 3.4 (first coupled PDE)** (`\eqref{RnRn*PDE1}`): second-order PDE satisfied by
`R_n` and `R_n^*` for all `n : ℕ` (including `n = 0`), `t₁ ≠ 0`, and `0 < t₂`. -/
theorem coupled_pde1_twoTime (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    t₁ ^ 2 * pderiv11 (fun u v ↦ S2 α u v n) t₁ t₂ +
        2 * t₁ * t₂ * pderiv12 (fun u v ↦ S2 α u v n) t₁ t₂ +
        t₁ * t₂ *
          (T2 α t₁ t₂ n / (2 * t₂) * (t₁ * pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂) -
            pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂) ^ 2 -
        t₁ ^ 2 / R2 α t₁ t₂ n * (pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂) ^ 2 +
        (1 - R2Star α t₁ t₂ n) * (t₁ * pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂) +
        2 * t₂ *
          (R2 α t₁ t₂ n * pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂ +
            pderiv1 (fun u v ↦ R2 α u v n) t₁ t₂) -
        R2 α t₁ t₂ n * S2 α t₁ t₂ n * (S2 α t₁ t₂ n + 2 * (n : ℝ) + 1 + α) +
        t₂ / t₁ * R2 α t₁ t₂ n * (R2 α t₁ t₂ n - 2) - α * t₁ + t₁ ^ 2 / R2 α t₁ t₂ n -
        t₁ ^ 3 / (4 * t₂) * T2 α t₁ t₂ n ^ 2 = 0 := by
  have hR : R2 α t₁ t₂ n ≠ 0 := R2_ne_zero α ht₁ ht₂ n
  have h1 := riccati_S2_1 α t₁ ht₂ n
  have h2 := riccati_S2_2 α ht₁ ht₂ n
  have hr1 := riccati_r2_1 α ht₁ ht₂ n
  have hd := two_t1_pderiv1_r2_add_r2Star α ht₁ ht₂ n
  have hdiff :
      t₁ ^ 2 * pderiv11 (fun u v ↦ S2 α u v n) t₁ t₂ +
          2 * t₁ * t₂ * pderiv12 (fun u v ↦ S2 α u v n) t₁ t₂ +
          (1 - (2 * (n : ℝ) + 1 + α + 2 * S2 α t₁ t₂ n)) *
            (t₁ * pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂) +
          t₁ - 2 * t₂ / t₁ * R2 α t₁ t₂ n + 2 * t₂ * pderiv1 (fun u v ↦ R2 α u v n) t₁ t₂ =
        2 * (Theta2 α t₁ t₂ n + r2 α t₁ t₂ n +
          2 * r2 α t₁ t₂ n * (r2 α t₁ t₂ n - t₁) / R2 α t₁ t₂ n) := by
    rw [← hd, hr1]
  have hr_eq : r2 α t₁ t₂ n =
      (t₁ * pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂ -
        (2 * (n : ℝ) + 1 + α + S2 α t₁ t₂ n) * R2 α t₁ t₂ n + t₁) / 2 := by linarith
  have hrStar_eq : r2Star α t₁ t₂ n =
      (2 * t₂ * pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂ -
        (2 * (n : ℝ) + 1 + α + S2 α t₁ t₂ n) * R2Star α t₁ t₂ n +
        tau2 t₁ t₂ * R2 α t₁ t₂ n) / 2 := by linarith
  rw [Theta2_def, hr_eq, hrStar_eq, tau2_def, T2_def, S2_def] at hdiff
  rw [T2_def, S2_def]
  field_simp [ht₁, ht₂.ne', hR] at hdiff ⊢
  linear_combination 4 * hdiff

/-- **Theorem 3.4 (second coupled PDE)** (`\eqref{RnRn*PDE2}`): second-order PDE satisfied by
`R_n` and `R_n^*` for all `n : ℕ` (including `n = 0`), `t₁ ≠ 0`, and `0 < t₂`. -/
theorem coupled_pde2_twoTime (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    4 * t₂ ^ 2 * pderiv22 (fun u v ↦ S2 α u v n) t₁ t₂ +
        2 * t₁ * t₂ * pderiv21 (fun u v ↦ S2 α u v n) t₁ t₂ +
        t₁ / (4 * t₂) * T2 α t₁ t₂ n *
          (T2 α t₁ t₂ n * (t₁ * pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂) -
            2 * t₂ * pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂) ^ 2 -
        2 * t₁ * t₂ / R2 α t₁ t₂ n * pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂ *
          pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂ +
        pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂ *
          (t₁ * (T2 α t₁ t₂ n + R2Star α t₁ t₂ n) - 2 * t₂) +
        (1 - R2 α t₁ t₂ n) * (2 * t₂ * pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂) +
        4 * t₂ ^ 2 / t₁ * pderiv2 (fun u v ↦ R2 α u v n) t₁ t₂ +
        (2 * t₂ / t₁ * R2 α t₁ t₂ n - R2Star α t₁ t₂ n * S2 α t₁ t₂ n) *
          (S2 α t₁ t₂ n + 2 * (n : ℝ) + 1 + α) +
        t₂ / t₁ * R2 α t₁ t₂ n * (R2Star α t₁ t₂ n + 2) - α * t₁ * T2 α t₁ t₂ n -
        t₁ ^ 3 / (4 * t₂) * T2 α t₁ t₂ n ^ 3 = 0 := by
  have hR : R2 α t₁ t₂ n ≠ 0 := R2_ne_zero α ht₁ ht₂ n
  have h1 := riccati_S2_1 α t₁ ht₂ n
  have h2 := riccati_S2_2 α ht₁ ht₂ n
  have hr2 := riccati_r2_2 α ht₁ ht₂ n
  have hd := four_t2_pderiv2_r2_add_r2Star α ht₁ ht₂ n
  have hdiff :
      4 * t₂ ^ 2 * pderiv22 (fun u v ↦ S2 α u v n) t₁ t₂ +
          2 * t₁ * t₂ * pderiv21 (fun u v ↦ S2 α u v n) t₁ t₂ +
          (2 - (2 * (n : ℝ) + 1 + α + 2 * S2 α t₁ t₂ n)) *
            (2 * t₂ * pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂) +
          4 * t₂ / t₁ * R2 α t₁ t₂ n + 4 * t₂ ^ 2 / t₁ * pderiv2 (fun u v ↦ R2 α u v n) t₁ t₂ =
        2 * (T2 α t₁ t₂ n * Theta2 α t₁ t₂ n + r2Star α t₁ t₂ n +
          r2Star α t₁ t₂ n * (2 * r2 α t₁ t₂ n - t₁) / R2 α t₁ t₂ n) := by
    rw [← hd, hr2]
  have hr_eq : r2 α t₁ t₂ n =
      (t₁ * pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂ -
        (2 * (n : ℝ) + 1 + α + S2 α t₁ t₂ n) * R2 α t₁ t₂ n + t₁) / 2 := by linarith
  have hrStar_eq : r2Star α t₁ t₂ n =
      (2 * t₂ * pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂ -
        (2 * (n : ℝ) + 1 + α + S2 α t₁ t₂ n) * R2Star α t₁ t₂ n +
        tau2 t₁ t₂ * R2 α t₁ t₂ n) / 2 := by linarith
  rw [Theta2_def, hr_eq, hrStar_eq, tau2_def, T2_def, S2_def] at hdiff
  rw [T2_def, S2_def]
  field_simp [ht₁, ht₂.ne', hR] at hdiff ⊢
  linear_combination hdiff

/-! ### Remark 2: Integral ratio for `T_n / (2 t₂)` and `t₂ → 0⁺` Painlevé III' reduction -/

/-- **Remark 2** (line 503): exact integral ratio formula for `T_n / (2 t₂)`. -/
theorem T2_div_two_t2 (α : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : 0 < t₂) (n : ℕ) :
    T2 α t₁ t₂ n / (2 * t₂) =
      (∫ y in Set.Ioi 0, ((P2 α t₁ t₂ n).eval y) ^ 2 * w2 α t₁ t₂ y / y ^ 2) /
        (t₁ * ∫ y in Set.Ioi 0, ((P2 α t₁ t₂ n).eval y) ^ 2 * w2 α t₁ t₂ y / y) := by
  have hh : h2 α t₁ t₂ n ≠ 0 := h2_ne_zero α t₁ ht₂ n
  have hI1 : (∫ y in Set.Ioi 0, ((P2 α t₁ t₂ n).eval y) ^ 2 * w2 α t₁ t₂ y / y) ≠ 0 := by
    have hpos := auxR_div_pos α (tVec2_mem_validParam t₁ ht₂) n 0
    simp only [Fin.val_zero, zero_add, pow_one] at hpos
    exact hpos.ne'
  rw [T2_def, R2Star_eq_integral, R2_eq_integral]
  field_simp [ht₁, ht₂.ne', hh, hI1]

/-- **Remark 2** (`\eqref{Rode}`, line 507): as `t₂ → 0⁺` (with `t₁ ≠ 0`), when `R_n^* → 0`,
`T_n / (2 t₂)` converges, and `R_n` and the partial derivatives of `S_n, R_n` converge with
`R₀ ≠ 0`, the first coupled PDE `\eqref{RnRn*PDE1}` reduces to the Painlevé III' ODE
`R'' = (R')^2 / R - R' / t₁ + R^3 / t₁^2 + (2 n + 1 + α) R^2 / t₁^2 + α / t₁ - 1 / R`. -/
theorem painleve_III_prime_reduction (α : ℝ) {t₁ : ℝ} (ht₁ : t₁ ≠ 0) (n : ℕ)
    {R₀ dR ddR d2S d12S d1R c : ℝ} (hR₀ : R₀ ≠ 0)
    (hR : Tendsto (fun t₂ ↦ R2 α t₁ t₂ n) (𝓝[>] 0) (𝓝 R₀))
    (hRStar : Tendsto (fun t₂ ↦ R2Star α t₁ t₂ n) (𝓝[>] 0) (𝓝 0))
    (hT : Tendsto (fun t₂ ↦ T2 α t₁ t₂ n / (2 * t₂)) (𝓝[>] 0) (𝓝 c))
    (hd1S : Tendsto (fun t₂ ↦ pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂) (𝓝[>] 0) (𝓝 dR))
    (hd11S : Tendsto (fun t₂ ↦ pderiv11 (fun u v ↦ S2 α u v n) t₁ t₂) (𝓝[>] 0) (𝓝 ddR))
    (hd2S : Tendsto (fun t₂ ↦ pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂) (𝓝[>] 0) (𝓝 d2S))
    (hd12S : Tendsto (fun t₂ ↦ pderiv12 (fun u v ↦ S2 α u v n) t₁ t₂) (𝓝[>] 0) (𝓝 d12S))
    (hd1R : Tendsto (fun t₂ ↦ pderiv1 (fun u v ↦ R2 α u v n) t₁ t₂) (𝓝[>] 0) (𝓝 d1R)) :
    ddR = dR ^ 2 / R₀ - dR / t₁ + R₀ ^ 3 / t₁ ^ 2 +
      (2 * (n : ℝ) + 1 + α) * R₀ ^ 2 / t₁ ^ 2 + α / t₁ - 1 / R₀ := by
  have hid : Tendsto (fun t₂ : ℝ ↦ t₂) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hS : Tendsto (fun t₂ ↦ S2 α t₁ t₂ n) (𝓝[>] 0) (𝓝 R₀) := by
    simpa [S2_def] using hR.add hRStar
  have h1 : Tendsto (fun t₂ ↦ t₁ ^ 2 * pderiv11 (fun u v ↦ S2 α u v n) t₁ t₂)
      (𝓝[>] 0) (𝓝 (t₁ ^ 2 * ddR)) := hd11S.const_mul (t₁ ^ 2)
  have h2 : Tendsto (fun t₂ ↦ 2 * t₁ * t₂ * pderiv12 (fun u v ↦ S2 α u v n) t₁ t₂)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hid.const_mul (2 * t₁)).mul hd12S)
  have h3 : Tendsto (fun t₂ ↦ t₁ * t₂ *
        (T2 α t₁ t₂ n / (2 * t₂) * (t₁ * pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂) -
          pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hid.const_mul t₁).mul (((hT.mul (hd1S.const_mul t₁)).sub hd2S).pow 2)
  have h4 : Tendsto (fun t₂ ↦ t₁ ^ 2 / R2 α t₁ t₂ n * (pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂) ^ 2)
      (𝓝[>] 0) (𝓝 (t₁ ^ 2 / R₀ * dR ^ 2)) :=
    (tendsto_const_nhds.div hR hR₀).mul (hd1S.pow 2)
  have h5 : Tendsto (fun t₂ ↦ (1 - R2Star α t₁ t₂ n) * (t₁ * pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂))
      (𝓝[>] 0) (𝓝 (t₁ * dR)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hRStar).mul (hd1S.const_mul t₁)
  have h6 : Tendsto (fun t₂ ↦ 2 * t₂ *
        (R2 α t₁ t₂ n * pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂ +
          pderiv1 (fun u v ↦ R2 α u v n) t₁ t₂)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hid.const_mul 2).mul ((hR.mul hd2S).add hd1R)
  have h7 : Tendsto (fun t₂ ↦ R2 α t₁ t₂ n * S2 α t₁ t₂ n *
        (S2 α t₁ t₂ n + 2 * (n : ℝ) + 1 + α))
      (𝓝[>] 0) (𝓝 (R₀ * R₀ * (R₀ + 2 * (n : ℝ) + 1 + α))) :=
    (hR.mul hS).mul (((hS.add tendsto_const_nhds).add tendsto_const_nhds).add tendsto_const_nhds)
  have h8 : Tendsto (fun t₂ ↦ t₂ / t₁ * R2 α t₁ t₂ n * (R2 α t₁ t₂ n - 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hid.div_const t₁).mul hR).mul (hR.sub tendsto_const_nhds)
  have h10 : Tendsto (fun t₂ ↦ t₁ ^ 2 / R2 α t₁ t₂ n) (𝓝[>] 0) (𝓝 (t₁ ^ 2 / R₀)) :=
    tendsto_const_nhds.div hR hR₀
  have h11 : Tendsto (fun t₂ ↦ t₁ ^ 3 / (4 * t₂) * T2 α t₁ t₂ n ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hrew : (fun t₂ ↦ t₁ ^ 3 / (4 * t₂) * T2 α t₁ t₂ n ^ 2) =ᶠ[𝓝[>] 0]
        fun t₂ ↦ t₁ ^ 3 * t₂ * (T2 α t₁ t₂ n / (2 * t₂)) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with t₂ (ht₂ : 0 < t₂)
      field_simp [ht₂.ne']; ring
    have hlim : Tendsto (fun t₂ ↦ t₁ ^ 3 * t₂ * (T2 α t₁ t₂ n / (2 * t₂)) ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (hid.const_mul (t₁ ^ 3)).mul (hT.pow 2)
    exact hlim.congr' hrew.symm
  have htot := (((((((((h1.add h2).add h3).sub h4).add h5).add h6).sub h7).add h8).sub
    (tendsto_const_nhds (x := α * t₁))).add h10).sub h11
  have hzero : Tendsto (fun t₂ ↦
      t₁ ^ 2 * pderiv11 (fun u v ↦ S2 α u v n) t₁ t₂ +
        2 * t₁ * t₂ * pderiv12 (fun u v ↦ S2 α u v n) t₁ t₂ +
        t₁ * t₂ *
          (T2 α t₁ t₂ n / (2 * t₂) * (t₁ * pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂) -
            pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂) ^ 2 -
        t₁ ^ 2 / R2 α t₁ t₂ n * (pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂) ^ 2 +
        (1 - R2Star α t₁ t₂ n) * (t₁ * pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂) +
        2 * t₂ *
          (R2 α t₁ t₂ n * pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂ +
            pderiv1 (fun u v ↦ R2 α u v n) t₁ t₂) -
        R2 α t₁ t₂ n * S2 α t₁ t₂ n * (S2 α t₁ t₂ n + 2 * (n : ℝ) + 1 + α) +
        t₂ / t₁ * R2 α t₁ t₂ n * (R2 α t₁ t₂ n - 2) - α * t₁ + t₁ ^ 2 / R2 α t₁ t₂ n -
        t₁ ^ 3 / (4 * t₂) * T2 α t₁ t₂ n ^ 2) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t₂ (ht₂ : 0 < t₂)
      exact (coupled_pde1_twoTime α ht₁ ht₂ n).symm)
  have heq := tendsto_nhds_unique htot hzero
  field_simp [ht₁, hR₀] at heq ⊢
  linarith

/-- **Remark 2** (line 509): under the `t₂ → 0⁺` limit assumptions, every term on the left-hand
side of `\eqref{RnRn*PDE2}` tends to `0`, reducing `\eqref{RnRn*PDE2}` to `0 = 0`. -/
theorem coupled_pde2_tendsto_zero (α t₁ : ℝ) (n : ℕ)
    {R₀ dR d2S d21S d22S d2R c : ℝ} (hR₀ : R₀ ≠ 0)
    (hR : Tendsto (fun t₂ ↦ R2 α t₁ t₂ n) (𝓝[>] 0) (𝓝 R₀))
    (hRStar : Tendsto (fun t₂ ↦ R2Star α t₁ t₂ n) (𝓝[>] 0) (𝓝 0))
    (hT : Tendsto (fun t₂ ↦ T2 α t₁ t₂ n / (2 * t₂)) (𝓝[>] 0) (𝓝 c))
    (hd1S : Tendsto (fun t₂ ↦ pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂) (𝓝[>] 0) (𝓝 dR))
    (hd2S : Tendsto (fun t₂ ↦ pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂) (𝓝[>] 0) (𝓝 d2S))
    (hd21S : Tendsto (fun t₂ ↦ pderiv21 (fun u v ↦ S2 α u v n) t₁ t₂) (𝓝[>] 0) (𝓝 d21S))
    (hd22S : Tendsto (fun t₂ ↦ pderiv22 (fun u v ↦ S2 α u v n) t₁ t₂) (𝓝[>] 0) (𝓝 d22S))
    (hd2R : Tendsto (fun t₂ ↦ pderiv2 (fun u v ↦ R2 α u v n) t₁ t₂) (𝓝[>] 0) (𝓝 d2R)) :
    Tendsto (fun t₂ ↦
      4 * t₂ ^ 2 * pderiv22 (fun u v ↦ S2 α u v n) t₁ t₂ +
        2 * t₁ * t₂ * pderiv21 (fun u v ↦ S2 α u v n) t₁ t₂ +
        t₁ / (4 * t₂) * T2 α t₁ t₂ n *
          (T2 α t₁ t₂ n * (t₁ * pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂) -
            2 * t₂ * pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂) ^ 2 -
        2 * t₁ * t₂ / R2 α t₁ t₂ n * pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂ *
          pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂ +
        pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂ *
          (t₁ * (T2 α t₁ t₂ n + R2Star α t₁ t₂ n) - 2 * t₂) +
        (1 - R2 α t₁ t₂ n) * (2 * t₂ * pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂) +
        4 * t₂ ^ 2 / t₁ * pderiv2 (fun u v ↦ R2 α u v n) t₁ t₂ +
        (2 * t₂ / t₁ * R2 α t₁ t₂ n - R2Star α t₁ t₂ n * S2 α t₁ t₂ n) *
          (S2 α t₁ t₂ n + 2 * (n : ℝ) + 1 + α) +
        t₂ / t₁ * R2 α t₁ t₂ n * (R2Star α t₁ t₂ n + 2) - α * t₁ * T2 α t₁ t₂ n -
        t₁ ^ 3 / (4 * t₂) * T2 α t₁ t₂ n ^ 3) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun t₂ : ℝ ↦ t₂) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hS : Tendsto (fun t₂ ↦ S2 α t₁ t₂ n) (𝓝[>] 0) (𝓝 R₀) := by
    simpa [S2_def] using hR.add hRStar
  have hT0 : Tendsto (fun t₂ ↦ T2 α t₁ t₂ n) (𝓝[>] 0) (𝓝 0) := by
    have hdiv := hRStar.div hR hR₀
    rw [zero_div] at hdiv
    exact hdiv
  have h1 : Tendsto (fun t₂ ↦ 4 * t₂ ^ 2 * pderiv22 (fun u v ↦ S2 α u v n) t₁ t₂)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hid.pow 2).const_mul 4).mul hd22S
  have h2 : Tendsto (fun t₂ ↦ 2 * t₁ * t₂ * pderiv21 (fun u v ↦ S2 α u v n) t₁ t₂)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hid.const_mul (2 * t₁)).mul hd21S
  have h3 : Tendsto (fun t₂ ↦ t₁ / (4 * t₂) * T2 α t₁ t₂ n *
        (T2 α t₁ t₂ n * (t₁ * pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂) -
          2 * t₂ * pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hrew : (fun t₂ ↦ t₁ / (4 * t₂) * T2 α t₁ t₂ n *
          (T2 α t₁ t₂ n * (t₁ * pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂) -
            2 * t₂ * pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂) ^ 2) =ᶠ[𝓝[>] 0]
        fun t₂ ↦ (t₁ / 2) * (T2 α t₁ t₂ n / (2 * t₂)) *
          (T2 α t₁ t₂ n * (t₁ * pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂) -
            2 * t₂ * pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with t₂ (ht₂ : 0 < t₂)
      field_simp [ht₂.ne']; ring
    have hlim := (hT.const_mul (t₁ / 2)).mul
      (((hT0.mul (hd1S.const_mul t₁)).sub ((hid.const_mul 2).mul hd2S)).pow 2)
    simpa using hlim.congr' hrew.symm
  have h4 : Tendsto (fun t₂ ↦ 2 * t₁ * t₂ / R2 α t₁ t₂ n * pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂ *
        pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((hid.const_mul (2 * t₁)).div hR hR₀).mul hd1S).mul hd2S
  have h5 : Tendsto (fun t₂ ↦ pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂ *
        (t₁ * (T2 α t₁ t₂ n + R2Star α t₁ t₂ n) - 2 * t₂)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hd1S.mul (((hT0.add hRStar).const_mul t₁).sub (hid.const_mul 2))
  have h6 : Tendsto (fun t₂ ↦ (1 - R2 α t₁ t₂ n) *
        (2 * t₂ * pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds.sub hR).mul ((hid.const_mul 2).mul hd2S)
  have h7 : Tendsto (fun t₂ ↦ 4 * t₂ ^ 2 / t₁ * pderiv2 (fun u v ↦ R2 α u v n) t₁ t₂)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (((hid.pow 2).const_mul 4).div_const t₁).mul hd2R
  have h8 : Tendsto (fun t₂ ↦ (2 * t₂ / t₁ * R2 α t₁ t₂ n - R2Star α t₁ t₂ n * S2 α t₁ t₂ n) *
        (S2 α t₁ t₂ n + 2 * (n : ℝ) + 1 + α)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((((hid.const_mul 2).div_const t₁).mul hR).sub (hRStar.mul hS)).mul
      (((hS.add tendsto_const_nhds).add tendsto_const_nhds).add tendsto_const_nhds)
  have h9 : Tendsto (fun t₂ ↦ t₂ / t₁ * R2 α t₁ t₂ n * (R2Star α t₁ t₂ n + 2))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hid.div_const t₁).mul hR).mul (hRStar.add tendsto_const_nhds)
  have h10 : Tendsto (fun t₂ ↦ α * t₁ * T2 α t₁ t₂ n) (𝓝[>] 0) (𝓝 0) := by
    simpa using hT0.const_mul (α * t₁)
  have h11 : Tendsto (fun t₂ ↦ t₁ ^ 3 / (4 * t₂) * T2 α t₁ t₂ n ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have hrew : (fun t₂ ↦ t₁ ^ 3 / (4 * t₂) * T2 α t₁ t₂ n ^ 3) =ᶠ[𝓝[>] 0]
        fun t₂ ↦ 2 * t₁ ^ 3 * t₂ ^ 2 * (T2 α t₁ t₂ n / (2 * t₂)) ^ 3 := by
      filter_upwards [self_mem_nhdsWithin] with t₂ (ht₂ : 0 < t₂)
      field_simp [ht₂.ne']; ring
    have hlim : Tendsto (fun t₂ ↦ 2 * t₁ ^ 3 * t₂ ^ 2 * (T2 α t₁ t₂ n / (2 * t₂)) ^ 3)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hid.pow 2).const_mul (2 * t₁ ^ 3)).mul (hT.pow 3)
    exact hlim.congr' hrew.symm
  simpa using (((((((((h1.add h2).add h3).sub h4).add h5).add h6).add h7).add h8).add h9).sub
    h10).sub h11

/-- **Remark 2** (line 510): substituting `y = -R_n` transforms the Painlevé III' ODE
`\eqref{Rode}` into `P_{III'}(-4 (2 n + 1 + α), -4 α, 4, -4)`:
`y'' = (y')^2 / y - y' / t₁ + (-4 (2 n + 1 + α) y^2 + 4 y^3) / (4 t₁^2) + (-4 α) / (4 t₁)
  + (-4) / (4 y)`. -/
theorem neg_R_satisfies_painleve_III_prime (α : ℝ) {t₁ R₀ dR ddR : ℝ} (ht₁ : t₁ ≠ 0)
    (hR₀ : R₀ ≠ 0) (n : ℕ)
    (hode : ddR = dR ^ 2 / R₀ - dR / t₁ + R₀ ^ 3 / t₁ ^ 2 +
      (2 * (n : ℝ) + 1 + α) * R₀ ^ 2 / t₁ ^ 2 + α / t₁ - 1 / R₀) :
    let Y := -R₀
    let dY := -dR
    let ddY := -ddR
    ddY = dY ^ 2 / Y - dY / t₁ +
      ((-4 * (2 * (n : ℝ) + 1 + α)) * Y ^ 2 + 4 * Y ^ 3) / (4 * t₁ ^ 2) +
      (-4 * α) / (4 * t₁) + (-4 : ℝ) / (4 * Y) := by
  dsimp only
  field_simp [ht₁, hR₀] at hode ⊢
  linarith

/-- **Remark 2** (line 510): direct corollary of `painleve_III_prime_reduction` for `y = -R_n`,
showing `(-R₀, -dR, -ddR)` satisfies `P_{III'}(-4 (2 n + 1 + α), -4 α, 4, -4)`. -/
theorem painleve_III_prime_neg_reduction (α : ℝ) {t₁ : ℝ} (ht₁ : t₁ ≠ 0) (n : ℕ)
    {R₀ dR ddR d2S d12S d1R c : ℝ} (hR₀ : R₀ ≠ 0)
    (hR : Tendsto (fun t₂ ↦ R2 α t₁ t₂ n) (𝓝[>] 0) (𝓝 R₀))
    (hRStar : Tendsto (fun t₂ ↦ R2Star α t₁ t₂ n) (𝓝[>] 0) (𝓝 0))
    (hT : Tendsto (fun t₂ ↦ T2 α t₁ t₂ n / (2 * t₂)) (𝓝[>] 0) (𝓝 c))
    (hd1S : Tendsto (fun t₂ ↦ pderiv1 (fun u v ↦ S2 α u v n) t₁ t₂) (𝓝[>] 0) (𝓝 dR))
    (hd11S : Tendsto (fun t₂ ↦ pderiv11 (fun u v ↦ S2 α u v n) t₁ t₂) (𝓝[>] 0) (𝓝 ddR))
    (hd2S : Tendsto (fun t₂ ↦ pderiv2 (fun u v ↦ S2 α u v n) t₁ t₂) (𝓝[>] 0) (𝓝 d2S))
    (hd12S : Tendsto (fun t₂ ↦ pderiv12 (fun u v ↦ S2 α u v n) t₁ t₂) (𝓝[>] 0) (𝓝 d12S))
    (hd1R : Tendsto (fun t₂ ↦ pderiv1 (fun u v ↦ R2 α u v n) t₁ t₂) (𝓝[>] 0) (𝓝 d1R)) :
    let Y := -R₀
    let dY := -dR
    let ddY := -ddR
    ddY = dY ^ 2 / Y - dY / t₁ +
      ((-4 * (2 * (n : ℝ) + 1 + α)) * Y ^ 2 + 4 * Y ^ 3) / (4 * t₁ ^ 2) +
      (-4 * α) / (4 * t₁) + (-4 : ℝ) / (4 * Y) :=
  neg_R_satisfies_painleve_III_prime α ht₁ hR₀ n
    (painleve_III_prime_reduction α ht₁ n hR₀ hR hRStar hT hd1S hd11S hd2S hd12S hd1R)

end Papers.arxiv_2603_00391

end
