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

public import Papers.arxiv_2603_00391.ThreeTime
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Three-Time Toda, Riccati, and Explicit Auxiliary Solutions

Formalizes Sections 5.2 and 5.3 of Lyu--Lyu (`arXiv:2603.00391v1`) for the three-variable
singularly perturbed Laguerre weight `w(x; t₁, t₂, t₃)`:
* Lemma 5.5 (`\eqref{Dh-3}`–`\eqref{Dal-3}`) and Proposition 5.6 (first- and second-order
  three-variable generalized Toda equations).
* Lemma 5.7 (`\eqref{t1RnRic}`–`\eqref{3t3rnric}`): six-equation Riccati-like PDE system for
  `{R_n, R_n^*, \hat{R}_n, r_n, r_n^*, \hat{r}_n}`.
* Section 5.3 (`\eqref{3Hnpn}`–`\eqref{3hatRnSolv}`): `H_n(t₁, t₂, t₃)` relations, discriminant
  `Δ_n`, and explicit solutions for `R_n`, `R_n^*`, and `\hat{R}_n`.

## Main declarations

* `pderiv3_1_log_h3`–`pderiv3_3_alpha3`, `pderiv3_1_beta3`–`pderiv3_3_beta3`,
  `toda3_alpha3`, `toda3_log_beta3`, `toda3_secondOrder_log_beta3`: Lemma 5.5 and Proposition 5.6.
* `kappa3`, `Xi3`, `riccati3_R_1`–`riccati3_r_3`: Lemma 5.7 (`\eqref{t1RnRic}`–`\eqref{3t3rnric}`).
* `H3_eq`, `H3_eq_p3_add`, `pderiv3_1_H3`–`pderiv3_3_H3`, `beta3_eq_r_sub_H3`,
  `beta3_eq_H3_derivs`, `pderiv3_1_beta3_eq`–`pderiv3_3_beta3_eq`, `Delta3`, `Delta3_pos`,
  `R3_sol`, `R3Star_sol`, `R3Hat_sol`: `H_n` relations and explicit solutions
  (`\eqref{3Hnpn}`–`\eqref{3hatRnSolv}`).

## Source correspondence

`pLUEdoubletime.tex` (`arXiv:2603.00391v1`, Sections 5.2–5.3,
lines 1231–1339): Lemma 5.5, Proposition 5.6, Lemma 5.7, `H_n` identities, and explicit formulas
`\eqref{Rnsol}`, `\eqref{Rn*sol}`, `\eqref{3hatRnSolv}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_00391

open Finset MeasureTheory Set
open scoped ContDiff Polynomial

private lemma pderiv3_1_comp_tVec3_fun (F : (Fin 3 → ℝ) → ℝ) :
    pderiv3_1 (fun u v w ↦ F (tVec3 u v w)) = fun u v w ↦ partialDeriv 0 F (tVec3 u v w) :=
  funext fun u ↦ funext fun v ↦ funext fun w ↦ pderiv3_1_comp_tVec3 F u v w

private lemma pderiv3_2_comp_tVec3_fun (F : (Fin 3 → ℝ) → ℝ) :
    pderiv3_2 (fun u v w ↦ F (tVec3 u v w)) = fun u v w ↦ partialDeriv 1 F (tVec3 u v w) :=
  funext fun u ↦ funext fun v ↦ funext fun w ↦ pderiv3_2_comp_tVec3 F u v w

private lemma pderiv3_3_comp_tVec3_fun (F : (Fin 3 → ℝ) → ℝ) :
    pderiv3_3 (fun u v w ↦ F (tVec3 u v w)) = fun u v w ↦ partialDeriv 2 F (tVec3 u v w) :=
  funext fun u ↦ funext fun v ↦ funext fun w ↦ pderiv3_3_comp_tVec3 F u v w

/-! ### Section 5.2: Lemma 5.5 and Proposition 5.6 (Three-Variable Toda Equations) -/

private lemma two_add_one_real : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num

/-- **Lemma 5.5(i)** (`\eqref{Dh-3}`, `t₁`-derivative): `t₁ ∂_{t₁} log h_n = -R_n`. -/
theorem pderiv3_1_log_h3 (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    t₁ * pderiv3_1 (fun u v w ↦ Real.log (h3 α u v w n)) t₁ t₂ t₃ = -R3 α t₁ t₂ t₃ n := by
  have h := partialDeriv_log_normSq_generalM α (tVec3_mem_validParam t₁ t₂ ht₃) n 0
  simpa only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul, tVec3_zero, ← pderiv3_1_comp_tVec3,
    ← h3_def, ← R3_def] using h

/-- **Lemma 5.5(i)** (`\eqref{Dh-3}`, `t₂`-derivative): `2 t₂ ∂_{t₂} log h_n = -R_n^*`. -/
theorem pderiv3_2_log_h3 (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    2 * t₂ * pderiv3_2 (fun u v w ↦ Real.log (h3 α u v w n)) t₁ t₂ t₃ = -R3Star α t₁ t₂ t₃ n := by
  have h := partialDeriv_log_normSq_generalM α (tVec3_mem_validParam t₁ t₂ ht₃) n 1
  simpa only [Fin.val_one, Nat.cast_one, one_add_one_eq_two, tVec3_one, ← pderiv3_2_comp_tVec3,
    ← h3_def, ← R3Star_def] using h

/-- **Lemma 5.5(i)** (`\eqref{Dh-3}`, `t₃`-derivative): `3 t₃ ∂_{t₃} log h_n = -\hat{R}_n`. -/
theorem pderiv3_3_log_h3 (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    3 * t₃ * pderiv3_3 (fun u v w ↦ Real.log (h3 α u v w n)) t₁ t₂ t₃ = -R3Hat α t₁ t₂ t₃ n := by
  have h := partialDeriv_log_normSq_generalM α (tVec3_mem_validParam t₁ t₂ ht₃) n 2
  simpa only [Fin.val_two, two_add_one_real, tVec3_two, ← pderiv3_3_comp_tVec3, ← h3_def,
    ← R3Hat_def] using h

/-- **Lemma 5.5(i)** (`\eqref{Dbt-3}`, `t₁`-derivative) for `1 ≤ n`:
`t₁ ∂_{t₁} log β_n = R_{n-1} - R_n`. -/
theorem pderiv3_1_log_beta3 (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) {n : ℕ} (hn : 1 ≤ n) :
    t₁ * pderiv3_1 (fun u v w ↦ Real.log (beta3 α u v w n)) t₁ t₂ t₃ =
      R3 α t₁ t₂ t₃ (n - 1) - R3 α t₁ t₂ t₃ n := by
  have h := partialDeriv_log_recBeta_generalM α (tVec3_mem_validParam t₁ t₂ ht₃) hn 0
  simpa only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul, tVec3_zero, ← pderiv3_1_comp_tVec3,
    ← beta3_def, ← R3_def] using h

/-- **Lemma 5.5(i)** (`\eqref{Dbt-3}`, `t₂`-derivative) for `1 ≤ n`:
`2 t₂ ∂_{t₂} log β_n = R_{n-1}^* - R_n^*`. -/
theorem pderiv3_2_log_beta3 (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) {n : ℕ} (hn : 1 ≤ n) :
    2 * t₂ * pderiv3_2 (fun u v w ↦ Real.log (beta3 α u v w n)) t₁ t₂ t₃ =
      R3Star α t₁ t₂ t₃ (n - 1) - R3Star α t₁ t₂ t₃ n := by
  have h := partialDeriv_log_recBeta_generalM α (tVec3_mem_validParam t₁ t₂ ht₃) hn 1
  simpa only [Fin.val_one, Nat.cast_one, one_add_one_eq_two, tVec3_one, ← pderiv3_2_comp_tVec3,
    ← beta3_def, ← R3Star_def] using h

/-- **Lemma 5.5(i)** (`\eqref{Dbt-3}`, `t₃`-derivative) for `1 ≤ n`:
`3 t₃ ∂_{t₃} log β_n = \hat{R}_{n-1} - \hat{R}_n`. -/
theorem pderiv3_3_log_beta3 (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) {n : ℕ} (hn : 1 ≤ n) :
    3 * t₃ * pderiv3_3 (fun u v w ↦ Real.log (beta3 α u v w n)) t₁ t₂ t₃ =
      R3Hat α t₁ t₂ t₃ (n - 1) - R3Hat α t₁ t₂ t₃ n := by
  have h := partialDeriv_log_recBeta_generalM α (tVec3_mem_validParam t₁ t₂ ht₃) hn 2
  simpa only [Fin.val_two, two_add_one_real, tVec3_two, ← pderiv3_3_comp_tVec3, ← beta3_def,
    ← R3Hat_def] using h

private lemma partialDeriv_recBeta_all (α : ℝ) {t : Fin 3 → ℝ}
    (ht : t ∈ ValidParam 3 (by decide)) (n : ℕ) (i : Fin 3) :
    ((i : ℕ) + 1 : ℝ) * t i * partialDeriv i (fun s ↦ recBeta 3 α s n) t =
      recBeta 3 α t n * (auxR 3 α t (n - 1) i - auxR 3 α t n i) := by
  cases n with
  | zero => simp [recBeta_zero]
  | succ k => exact partialDeriv_recBeta_generalM α ht (Nat.succ_pos k) i

/-- Non-logarithmic `t₁`-derivative of `β_n` (all `n : ℕ`):
`t₁ ∂_{t₁} β_n = β_n (R_{n-1} - R_n)`. -/
theorem pderiv3_1_beta3 (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    t₁ * pderiv3_1 (fun u v w ↦ beta3 α u v w n) t₁ t₂ t₃ =
      beta3 α t₁ t₂ t₃ n * (R3 α t₁ t₂ t₃ (n - 1) - R3 α t₁ t₂ t₃ n) := by
  have h := partialDeriv_recBeta_all α (tVec3_mem_validParam t₁ t₂ ht₃) n 0
  simpa only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul, tVec3_zero, ← pderiv3_1_comp_tVec3,
    ← beta3_def, ← R3_def] using h

/-- Non-logarithmic `t₂`-derivative of `β_n` (all `n : ℕ`):
`2 t₂ ∂_{t₂} β_n = β_n (R_{n-1}^* - R_n^*)`. -/
theorem pderiv3_2_beta3 (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    2 * t₂ * pderiv3_2 (fun u v w ↦ beta3 α u v w n) t₁ t₂ t₃ =
      beta3 α t₁ t₂ t₃ n * (R3Star α t₁ t₂ t₃ (n - 1) - R3Star α t₁ t₂ t₃ n) := by
  have h := partialDeriv_recBeta_all α (tVec3_mem_validParam t₁ t₂ ht₃) n 1
  simpa only [Fin.val_one, Nat.cast_one, one_add_one_eq_two, tVec3_one, ← pderiv3_2_comp_tVec3,
    ← beta3_def, ← R3Star_def] using h

/-- Non-logarithmic `t₃`-derivative of `β_n` (all `n : ℕ`):
`3 t₃ ∂_{t₃} β_n = β_n (\hat{R}_{n-1} - \hat{R}_n)`. -/
theorem pderiv3_3_beta3 (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    3 * t₃ * pderiv3_3 (fun u v w ↦ beta3 α u v w n) t₁ t₂ t₃ =
      beta3 α t₁ t₂ t₃ n * (R3Hat α t₁ t₂ t₃ (n - 1) - R3Hat α t₁ t₂ t₃ n) := by
  have h := partialDeriv_recBeta_all α (tVec3_mem_validParam t₁ t₂ ht₃) n 2
  simpa only [Fin.val_two, two_add_one_real, tVec3_two, ← pderiv3_3_comp_tVec3, ← beta3_def,
    ← R3Hat_def] using h

/-- **Lemma 5.5(ii)** (`\eqref{Dp-3}`, `t₁`-derivative): `t₁ ∂_{t₁} p(n) = r_n`. -/
theorem pderiv3_1_p3 (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    t₁ * pderiv3_1 (fun u v w ↦ p3 α u v w n) t₁ t₂ t₃ = r3 α t₁ t₂ t₃ n := by
  have h := partialDeriv_subleadingP_generalM α (tVec3_mem_validParam t₁ t₂ ht₃) n 0
  simpa only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul, tVec3_zero, ← pderiv3_1_comp_tVec3,
    ← p3_def, ← r3_def] using h

/-- **Lemma 5.5(ii)** (`\eqref{Dp-3}`, `t₂`-derivative): `2 t₂ ∂_{t₂} p(n) = r_n^*`. -/
theorem pderiv3_2_p3 (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    2 * t₂ * pderiv3_2 (fun u v w ↦ p3 α u v w n) t₁ t₂ t₃ = r3Star α t₁ t₂ t₃ n := by
  have h := partialDeriv_subleadingP_generalM α (tVec3_mem_validParam t₁ t₂ ht₃) n 1
  simpa only [Fin.val_one, Nat.cast_one, one_add_one_eq_two, tVec3_one, ← pderiv3_2_comp_tVec3,
    ← p3_def, ← r3Star_def] using h

/-- **Lemma 5.5(ii)** (`\eqref{Dp-3}`, `t₃`-derivative): `3 t₃ ∂_{t₃} p(n) = \hat{r}_n`. -/
theorem pderiv3_3_p3 (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    3 * t₃ * pderiv3_3 (fun u v w ↦ p3 α u v w n) t₁ t₂ t₃ = r3Hat α t₁ t₂ t₃ n := by
  have h := partialDeriv_subleadingP_generalM α (tVec3_mem_validParam t₁ t₂ ht₃) n 2
  simpa only [Fin.val_two, two_add_one_real, tVec3_two, ← pderiv3_3_comp_tVec3, ← p3_def,
    ← r3Hat_def] using h

/-- **Lemma 5.5(ii)** (`\eqref{Dal-3}`, `t₁`-derivative): `t₁ ∂_{t₁} α_n = r_n - r_{n+1}`. -/
theorem pderiv3_1_alpha3 (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    t₁ * pderiv3_1 (fun u v w ↦ alpha3 α u v w n) t₁ t₂ t₃ =
      r3 α t₁ t₂ t₃ n - r3 α t₁ t₂ t₃ (n + 1) := by
  have h := partialDeriv_recAlpha_generalM α (tVec3_mem_validParam t₁ t₂ ht₃) n 0
  simpa only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul, tVec3_zero, ← pderiv3_1_comp_tVec3,
    ← alpha3_def, ← r3_def] using h

/-- **Lemma 5.5(ii)** (`\eqref{Dal-3}`, `t₂`-derivative): `2 t₂ ∂_{t₂} α_n = r_n^* - r_{n+1}^*`. -/
theorem pderiv3_2_alpha3 (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    2 * t₂ * pderiv3_2 (fun u v w ↦ alpha3 α u v w n) t₁ t₂ t₃ =
      r3Star α t₁ t₂ t₃ n - r3Star α t₁ t₂ t₃ (n + 1) := by
  have h := partialDeriv_recAlpha_generalM α (tVec3_mem_validParam t₁ t₂ ht₃) n 1
  simpa only [Fin.val_one, Nat.cast_one, one_add_one_eq_two, tVec3_one, ← pderiv3_2_comp_tVec3,
    ← alpha3_def, ← r3Star_def] using h

/-- **Lemma 5.5(ii)** (`\eqref{Dal-3}`, `t₃`-derivative):
`3 t₃ ∂_{t₃} α_n = \hat{r}_n - \hat{r}_{n+1}`. -/
theorem pderiv3_3_alpha3 (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    3 * t₃ * pderiv3_3 (fun u v w ↦ alpha3 α u v w n) t₁ t₂ t₃ =
      r3Hat α t₁ t₂ t₃ n - r3Hat α t₁ t₂ t₃ (n + 1) := by
  have h := partialDeriv_recAlpha_generalM α (tVec3_mem_validParam t₁ t₂ ht₃) n 2
  simpa only [Fin.val_two, two_add_one_real, tVec3_two, ← pderiv3_3_comp_tVec3, ← alpha3_def,
    ← r3Hat_def] using h

/-- **Proposition 5.6** (first Toda equation, line 1267):
`(t₁ ∂_{t₁} + 2 t₂ ∂_{t₂} + 3 t₃ ∂_{t₃}) α_n = β_n - β_{n+1} + α_n`. -/
theorem toda3_alpha3 (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    t₁ * pderiv3_1 (fun u v w ↦ alpha3 α u v w n) t₁ t₂ t₃ +
        2 * t₂ * pderiv3_2 (fun u v w ↦ alpha3 α u v w n) t₁ t₂ t₃ +
        3 * t₃ * pderiv3_3 (fun u v w ↦ alpha3 α u v w n) t₁ t₂ t₃ =
      beta3 α t₁ t₂ t₃ n - beta3 α t₁ t₂ t₃ (n + 1) + alpha3 α t₁ t₂ t₃ n := by
  have h := toda_recAlpha_generalM α (tVec3_mem_validParam t₁ t₂ ht₃) n
  rw [Fin.sum_univ_three] at h
  simpa only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, zero_add,
    one_mul, one_add_one_eq_two, two_add_one_real, tVec3_zero, tVec3_one, tVec3_two,
    ← pderiv3_1_comp_tVec3, ← pderiv3_2_comp_tVec3, ← pderiv3_3_comp_tVec3,
    ← alpha3_def, ← beta3_def] using h

/-- **Proposition 5.6** (second Toda equation, line 1268) for `1 ≤ n`:
`(t₁ ∂_{t₁} + 2 t₂ ∂_{t₂} + 3 t₃ ∂_{t₃}) log β_n = α_{n-1} - α_n + 2`. -/
theorem toda3_log_beta3 (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) {n : ℕ} (hn : 1 ≤ n) :
    t₁ * pderiv3_1 (fun u v w ↦ Real.log (beta3 α u v w n)) t₁ t₂ t₃ +
        2 * t₂ * pderiv3_2 (fun u v w ↦ Real.log (beta3 α u v w n)) t₁ t₂ t₃ +
        3 * t₃ * pderiv3_3 (fun u v w ↦ Real.log (beta3 α u v w n)) t₁ t₂ t₃ =
      alpha3 α t₁ t₂ t₃ (n - 1) - alpha3 α t₁ t₂ t₃ n + 2 := by
  have h := toda_log_recBeta_generalM α (tVec3_mem_validParam t₁ t₂ ht₃) hn
  rw [Fin.sum_univ_three] at h
  simpa only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, zero_add,
    one_mul, one_add_one_eq_two, two_add_one_real, tVec3_zero, tVec3_one, tVec3_two,
    ← pderiv3_1_comp_tVec3, ← pderiv3_2_comp_tVec3, ← pderiv3_3_comp_tVec3,
    ← alpha3_def, ← beta3_def] using h

/-- **Proposition 5.6** (second-order three-variable Toda equation, lines 1272–1273) for `1 ≤ n`. -/
theorem toda3_secondOrder_log_beta3 (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) {n : ℕ} (hn : 1 ≤ n) :
    let f : ℝ → ℝ → ℝ → ℝ := fun u v w ↦ Real.log (beta3 α u v w n)
    t₁ ^ 2 * pderiv3_1 (pderiv3_1 f) t₁ t₂ t₃ +
        2 * t₁ * t₂ * (pderiv3_1 (pderiv3_2 f) t₁ t₂ t₃ + pderiv3_2 (pderiv3_1 f) t₁ t₂ t₃) +
        4 * t₂ ^ 2 * pderiv3_2 (pderiv3_2 f) t₁ t₂ t₃ + 2 * t₂ * pderiv3_2 f t₁ t₂ t₃ +
        9 * t₃ ^ 2 * pderiv3_3 (pderiv3_3 f) t₁ t₂ t₃ +
        3 * t₁ * t₃ * (pderiv3_1 (pderiv3_3 f) t₁ t₂ t₃ + pderiv3_3 (pderiv3_1 f) t₁ t₂ t₃) +
        6 * t₂ * t₃ * (pderiv3_2 (pderiv3_3 f) t₁ t₂ t₃ + pderiv3_3 (pderiv3_2 f) t₁ t₂ t₃) +
        6 * t₃ * pderiv3_3 f t₁ t₂ t₃ =
      beta3 α t₁ t₂ t₃ (n - 1) - 2 * beta3 α t₁ t₂ t₃ n + beta3 α t₁ t₂ t₃ (n + 1) - 2 := by
  dsimp only
  let F : (Fin 3 → ℝ) → ℝ := fun s ↦ Real.log (recBeta 3 α s n)
  have h := toda_secondOrder_log_recBeta_generalM α (tVec3_mem_validParam t₁ t₂ ht₃) hn
  rw [todaOp_def] at h
  have hf0 : (Finset.univ.filter (fun k : Fin 3 ↦ (0 : Fin 3) < k)) = {1, 2} := by decide
  have hf1 : (Finset.univ.filter (fun k : Fin 3 ↦ (1 : Fin 3) < k)) = {2} := by decide
  have hf2 : (Finset.univ.filter (fun k : Fin 3 ↦ (2 : Fin 3) < k)) = ∅ := by decide
  change (∑ i : Fin 3, (((i : ℕ) + 1 : ℝ) * tVec3 t₁ t₂ t₃ i) ^ 2 *
        partialDeriv₂ i i F (tVec3 t₁ t₂ t₃)) +
      (∑ i : Fin 3, ∑ k ∈ Finset.univ.filter (i < ·),
        ((i : ℕ) + 1 : ℝ) * ((k : ℕ) + 1 : ℝ) * tVec3 t₁ t₂ t₃ i * tVec3 t₁ t₂ t₃ k *
          (partialDeriv₂ i k F (tVec3 t₁ t₂ t₃) + partialDeriv₂ k i F (tVec3 t₁ t₂ t₃))) +
      (∑ i : Fin 3, ((i : ℕ) + 1 : ℝ) * ((i : ℕ) : ℝ) * tVec3 t₁ t₂ t₃ i *
        partialDeriv i F (tVec3 t₁ t₂ t₃)) =
    beta3 α t₁ t₂ t₃ (n - 1) - 2 * beta3 α t₁ t₂ t₃ n + beta3 α t₁ t₂ t₃ (n + 1) - 2 at h
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, hf0, hf1, hf2,
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Finset.sum_singleton, Finset.sum_empty] at h
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    tVec3_zero, tVec3_one, tVec3_two] at h
  simp only [beta3_def]
  change t₁ ^ 2 * pderiv3_1 (pderiv3_1 (fun u v w ↦ F (tVec3 u v w))) t₁ t₂ t₃ +
      2 * t₁ * t₂ * (pderiv3_1 (pderiv3_2 (fun u v w ↦ F (tVec3 u v w))) t₁ t₂ t₃ +
        pderiv3_2 (pderiv3_1 (fun u v w ↦ F (tVec3 u v w))) t₁ t₂ t₃) +
      4 * t₂ ^ 2 * pderiv3_2 (pderiv3_2 (fun u v w ↦ F (tVec3 u v w))) t₁ t₂ t₃ +
      2 * t₂ * pderiv3_2 (fun u v w ↦ F (tVec3 u v w)) t₁ t₂ t₃ +
      9 * t₃ ^ 2 * pderiv3_3 (pderiv3_3 (fun u v w ↦ F (tVec3 u v w))) t₁ t₂ t₃ +
      3 * t₁ * t₃ * (pderiv3_1 (pderiv3_3 (fun u v w ↦ F (tVec3 u v w))) t₁ t₂ t₃ +
        pderiv3_3 (pderiv3_1 (fun u v w ↦ F (tVec3 u v w))) t₁ t₂ t₃) +
      6 * t₂ * t₃ * (pderiv3_2 (pderiv3_3 (fun u v w ↦ F (tVec3 u v w))) t₁ t₂ t₃ +
        pderiv3_3 (pderiv3_2 (fun u v w ↦ F (tVec3 u v w))) t₁ t₂ t₃) +
      6 * t₃ * pderiv3_3 (fun u v w ↦ F (tVec3 u v w)) t₁ t₂ t₃ = _
  simp only [pderiv3_1_comp_tVec3_fun, pderiv3_2_comp_tVec3_fun, pderiv3_3_comp_tVec3_fun,
    ← partialDeriv₂_def]
  change _ = beta3 α t₁ t₂ t₃ (n - 1) - 2 * beta3 α t₁ t₂ t₃ n + beta3 α t₁ t₂ t₃ (n + 1) - 2
  linarith

/-! ### Section 5.3: Six-Equation Riccati System (Lemma 5.7) -/

/-- Auxiliary combination `\kappa_n` from Lemma 5.7 (line 1291). -/
noncomputable def kappa3 (α t₁ t₂ t₃ : ℝ) (n : ℕ) : ℝ :=
  (rho3 t₂ t₃ / tau3 t₁ t₂) *
    (r3Star α t₁ t₂ t₃ n / R3 α t₁ t₂ t₃ n -
      r3 α t₁ t₂ t₃ n * R3Star α t₁ t₂ t₃ n / R3 α t₁ t₂ t₃ n ^ 2) *
    (r3Star α t₁ t₂ t₃ n - (r3 α t₁ t₂ t₃ n - t₁) * R3Star α t₁ t₂ t₃ n / R3 α t₁ t₂ t₃ n)

theorem kappa3_def (α t₁ t₂ t₃ : ℝ) (n : ℕ) :
    kappa3 α t₁ t₂ t₃ n =
      (rho3 t₂ t₃ / tau3 t₁ t₂) *
        (r3Star α t₁ t₂ t₃ n / R3 α t₁ t₂ t₃ n -
          r3 α t₁ t₂ t₃ n * R3Star α t₁ t₂ t₃ n / R3 α t₁ t₂ t₃ n ^ 2) *
        (r3Star α t₁ t₂ t₃ n -
          (r3 α t₁ t₂ t₃ n - t₁) * R3Star α t₁ t₂ t₃ n / R3 α t₁ t₂ t₃ n) := rfl

/-- Auxiliary combination `\Xi_n` from Lemma 5.7 (lines 1289–1290). -/
noncomputable def Xi3 (α t₁ t₂ t₃ : ℝ) (n : ℕ) : ℝ :=
  kappa3 α t₁ t₂ t₃ n *
      (R3Star α t₁ t₂ t₃ n / tau3 t₁ t₂ - R3 α t₁ t₂ t₃ n / rho3 t₂ t₃) +
    2 * r3 α t₁ t₂ t₃ n * (t₁ - r3 α t₁ t₂ t₃ n) *
      (R3Star α t₁ t₂ t₃ n * R3Hat α t₁ t₂ t₃ n / (tau3 t₁ t₂ * R3 α t₁ t₂ t₃ n ^ 2)) +
    (2 * r3 α t₁ t₂ t₃ n - t₁) / (tau3 t₁ t₂ * R3 α t₁ t₂ t₃ n) *
      (r3Hat α t₁ t₂ t₃ n * R3Star α t₁ t₂ t₃ n + R3Hat α t₁ t₂ t₃ n * r3Star α t₁ t₂ t₃ n) -
    2 * r3Hat α t₁ t₂ t₃ n * r3Star α t₁ t₂ t₃ n / tau3 t₁ t₂ +
    (2 * (n : ℝ) + α) * r3 α t₁ t₂ t₃ n - (n : ℝ) * t₁

theorem Xi3_def (α t₁ t₂ t₃ : ℝ) (n : ℕ) :
    Xi3 α t₁ t₂ t₃ n =
      kappa3 α t₁ t₂ t₃ n *
          (R3Star α t₁ t₂ t₃ n / tau3 t₁ t₂ - R3 α t₁ t₂ t₃ n / rho3 t₂ t₃) +
        2 * r3 α t₁ t₂ t₃ n * (t₁ - r3 α t₁ t₂ t₃ n) *
          (R3Star α t₁ t₂ t₃ n * R3Hat α t₁ t₂ t₃ n / (tau3 t₁ t₂ * R3 α t₁ t₂ t₃ n ^ 2)) +
        (2 * r3 α t₁ t₂ t₃ n - t₁) / (tau3 t₁ t₂ * R3 α t₁ t₂ t₃ n) *
          (r3Hat α t₁ t₂ t₃ n * R3Star α t₁ t₂ t₃ n + R3Hat α t₁ t₂ t₃ n * r3Star α t₁ t₂ t₃ n) -
        2 * r3Hat α t₁ t₂ t₃ n * r3Star α t₁ t₂ t₃ n / tau3 t₁ t₂ +
        (2 * (n : ℝ) + α) * r3 α t₁ t₂ t₃ n - (n : ℝ) * t₁ := rfl

private lemma partialDeriv_sum_auxR_eq_alpha (α : ℝ) {t : Fin 3 → ℝ}
    (ht : t ∈ ValidParam 3 (by decide)) (n : ℕ) (i : Fin 3) :
    partialDeriv i (fun s ↦ auxR 3 α s n 0 + auxR 3 α s n 1 + auxR 3 α s n 2) t =
      partialDeriv i (fun s ↦ recAlpha 3 α s n) t := by
  have hcongr : partialDeriv i (fun s ↦ auxR 3 α s n 0 + auxR 3 α s n 1 + auxR 3 α s n 2) t =
      partialDeriv i (fun s ↦ recAlpha 3 α s n - (2 * (n : ℝ) + 1 + α)) t :=
    partialDeriv_congr_of_isOpen (isOpen_validParam 3 (by decide)) ht (fun s hs ↦ by
      have hα := recAlpha_eq_generalM α hs n; rw [Fin.sum_univ_three] at hα; linarith) i
  have hd : DifferentiableAt ℝ (fun u ↦ recAlpha 3 α (Function.update t i u) n) (t i) :=
    (hasDerivAt_update_of_contDiffOn (contDiffOn_recAlpha 3 (by decide) α n)
      (isOpen_validParam 3 (by decide)) ht i).differentiableAt
  rw [hcongr, partialDeriv_sub i hd (differentiableAt_const _), partialDeriv_const, sub_zero]

private lemma partialDeriv_sum_auxr_eq (α : ℝ) {t : Fin 3 → ℝ}
    (ht : t ∈ ValidParam 3 (by decide)) (n : ℕ) (i : Fin 3) :
    partialDeriv i (fun s ↦ auxr 3 α s n 0 + auxr 3 α s n 1 + auxr 3 α s n 2) t =
      partialDeriv i (fun s ↦ subleadingP 3 α s n) t +
        partialDeriv i (fun s ↦ recBeta 3 α s n) t := by
  have hcongr : partialDeriv i (fun s ↦ auxr 3 α s n 0 + auxr 3 α s n 1 + auxr 3 α s n 2) t =
      partialDeriv i (fun s ↦ subleadingP 3 α s n + recBeta 3 α s n) t :=
    partialDeriv_congr_of_isOpen (isOpen_validParam 3 (by decide)) ht (fun s hs ↦ by
      have hp := subleadingP_eq_sum_auxr_sub_recBeta α hs n
      rw [Fin.sum_univ_three] at hp; linarith) i
  have hdp : DifferentiableAt ℝ (fun u ↦ subleadingP 3 α (Function.update t i u) n) (t i) :=
    (hasDerivAt_update_of_contDiffOn (contDiffOn_subleadingP 3 (by decide) α n)
      (isOpen_validParam 3 (by decide)) ht i).differentiableAt
  have hdβ : DifferentiableAt ℝ (fun u ↦ recBeta 3 α (Function.update t i u) n) (t i) :=
    (hasDerivAt_update_of_contDiffOn (contDiffOn_recBeta 3 (by decide) α n)
      (isOpen_validParam 3 (by decide)) ht i).differentiableAt
  rw [hcongr, partialDeriv_add i hdp hdβ]

private lemma neg_beta3_mul_R3_eq_Xi3 (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0)
    (ht₃ : 0 < t₃) (n : ℕ) :
    -(beta3 α t₁ t₂ t₃ n * R3 α t₁ t₂ t₃ n) =
      Xi3 α t₁ t₂ t₃ n + r3 α t₁ t₂ t₃ n * (r3 α t₁ t₂ t₃ n - t₁) / R3 α t₁ t₂ t₃ n := by
  have hβ := beta3_eq α t₁ t₂ t₃ ht₁ ht₂ ht₃ n
  have hR : R3 α t₁ t₂ t₃ n ≠ 0 := R3_ne_zero α t₁ t₂ t₃ ht₁ ht₃ n
  have hτ0 : tau3 t₁ t₂ ≠ 0 := tau3_ne_zero ht₁ ht₂
  have hρ0 : rho3 t₂ t₃ ≠ 0 := rho3_ne_zero ht₂ ht₃
  rw [Xi3_def, kappa3_def, hβ]; field_simp [hR, hτ0, hρ0]; ring

/-- **Lemma 5.7** (`\eqref{t1RnRic}`):
`t₁ ∂_{t₁}(R_n + R_n^* + \hat{R}_n) = 2 r_n + (2 n + 1 + α + R_n + R_n^* + \hat{R}_n) R_n - t₁`. -/
theorem riccati3_R_1 (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    t₁ * pderiv3_1 (fun u v w ↦ R3 α u v w n + R3Star α u v w n + R3Hat α u v w n) t₁ t₂ t₃ =
      2 * r3 α t₁ t₂ t₃ n +
        (2 * (n : ℝ) + 1 + α + R3 α t₁ t₂ t₃ n + R3Star α t₁ t₂ t₃ n + R3Hat α t₁ t₂ t₃ n) *
          R3 α t₁ t₂ t₃ n - t₁ := by
  have hpd : pderiv3_1 (fun u v w ↦ R3 α u v w n + R3Star α u v w n + R3Hat α u v w n) t₁ t₂ t₃ =
      pderiv3_1 (fun u v w ↦ alpha3 α u v w n) t₁ t₂ t₃ := by
    simp only [R3_def, R3Star_def, R3Hat_def, alpha3_def]
    rw [pderiv3_1_comp_tVec3 (fun s ↦ auxR 3 α s n 0 + auxR 3 α s n 1 + auxR 3 α s n 2),
      pderiv3_1_comp_tVec3 (fun s ↦ recAlpha 3 α s n)]
    exact partialDeriv_sum_auxR_eq_alpha α (tVec3_mem_validParam t₁ t₂ ht₃) n 0
  rw [hpd]; linarith [pderiv3_1_alpha3 α t₁ t₂ t₃ ht₃ n, diffEq3_r3 α t₁ t₂ t₃ ht₃ n]

/-- **Lemma 5.7** (`\eqref{2t2RnRic}`):
`2 t₂ ∂_{t₂}(R_n + R_n^* + \hat{R}_n)
  = 2 r_n^* + (2 n + 1 + α + R_n + R_n^* + \hat{R}_n) R_n^* - τ R_n`. -/
theorem riccati3_R_2 (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₃ : 0 < t₃) (n : ℕ) :
    2 * t₂ *
        pderiv3_2 (fun u v w ↦ R3 α u v w n + R3Star α u v w n + R3Hat α u v w n) t₁ t₂ t₃ =
      2 * r3Star α t₁ t₂ t₃ n +
        (2 * (n : ℝ) + 1 + α + R3 α t₁ t₂ t₃ n + R3Star α t₁ t₂ t₃ n + R3Hat α t₁ t₂ t₃ n) *
          R3Star α t₁ t₂ t₃ n - tau3 t₁ t₂ * R3 α t₁ t₂ t₃ n := by
  have hpd : pderiv3_2 (fun u v w ↦ R3 α u v w n + R3Star α u v w n + R3Hat α u v w n) t₁ t₂ t₃ =
      pderiv3_2 (fun u v w ↦ alpha3 α u v w n) t₁ t₂ t₃ := by
    simp only [R3_def, R3Star_def, R3Hat_def, alpha3_def]
    rw [pderiv3_2_comp_tVec3 (fun s ↦ auxR 3 α s n 0 + auxR 3 α s n 1 + auxR 3 α s n 2),
      pderiv3_2_comp_tVec3 (fun s ↦ recAlpha 3 α s n)]
    exact partialDeriv_sum_auxR_eq_alpha α (tVec3_mem_validParam t₁ t₂ ht₃) n 1
  rw [hpd]; linarith [pderiv3_2_alpha3 α t₁ t₂ t₃ ht₃ n, diffEq3_r3Star α t₁ t₂ t₃ ht₁ ht₂ ht₃ n]

/-- **Lemma 5.7** (`\eqref{3t3RnRic}`):
`3 t₃ ∂_{t₃}(R_n + R_n^* + \hat{R}_n)
  = 2 \hat{r}_n + (2 n + 1 + α + R_n + R_n^* + \hat{R}_n) \hat{R}_n - ρ R_n^*`. -/
theorem riccati3_R_3 (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₃ : 0 < t₃) (n : ℕ) :
    3 * t₃ *
        pderiv3_3 (fun u v w ↦ R3 α u v w n + R3Star α u v w n + R3Hat α u v w n) t₁ t₂ t₃ =
      2 * r3Hat α t₁ t₂ t₃ n +
        (2 * (n : ℝ) + 1 + α + R3 α t₁ t₂ t₃ n + R3Star α t₁ t₂ t₃ n + R3Hat α t₁ t₂ t₃ n) *
          R3Hat α t₁ t₂ t₃ n - rho3 t₂ t₃ * R3Star α t₁ t₂ t₃ n := by
  have hpd : pderiv3_3 (fun u v w ↦ R3 α u v w n + R3Star α u v w n + R3Hat α u v w n) t₁ t₂ t₃ =
      pderiv3_3 (fun u v w ↦ alpha3 α u v w n) t₁ t₂ t₃ := by
    simp only [R3_def, R3Star_def, R3Hat_def, alpha3_def]
    rw [pderiv3_3_comp_tVec3 (fun s ↦ auxR 3 α s n 0 + auxR 3 α s n 1 + auxR 3 α s n 2),
      pderiv3_3_comp_tVec3 (fun s ↦ recAlpha 3 α s n)]
    exact partialDeriv_sum_auxR_eq_alpha α (tVec3_mem_validParam t₁ t₂ ht₃) n 2
  rw [hpd]; linarith [pderiv3_3_alpha3 α t₁ t₂ t₃ ht₃ n, diffEq3_r3Hat α t₁ t₂ t₃ ht₁ ht₂ ht₃ n]

/-- **Lemma 5.7** (`\eqref{t1rnric}`):
`t₁ ∂_{t₁}(r_n + r_n^* + \hat{r}_n) = \Xi_n + r_n + 2 r_n (r_n - t₁) / R_n`. -/
theorem riccati3_r_1 (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₃ : 0 < t₃) (n : ℕ) :
    t₁ * pderiv3_1 (fun u v w ↦ r3 α u v w n + r3Star α u v w n + r3Hat α u v w n) t₁ t₂ t₃ =
      Xi3 α t₁ t₂ t₃ n + r3 α t₁ t₂ t₃ n +
        2 * r3 α t₁ t₂ t₃ n * (r3 α t₁ t₂ t₃ n - t₁) / R3 α t₁ t₂ t₃ n := by
  have hpd : pderiv3_1 (fun u v w ↦ r3 α u v w n + r3Star α u v w n + r3Hat α u v w n) t₁ t₂ t₃ =
      pderiv3_1 (fun u v w ↦ p3 α u v w n) t₁ t₂ t₃ +
        pderiv3_1 (fun u v w ↦ beta3 α u v w n) t₁ t₂ t₃ := by
    simp only [r3_def, r3Star_def, r3Hat_def, p3_def, beta3_def]
    rw [pderiv3_1_comp_tVec3 (fun s ↦ auxr 3 α s n 0 + auxr 3 α s n 1 + auxr 3 α s n 2),
      pderiv3_1_comp_tVec3 (fun s ↦ subleadingP 3 α s n),
      pderiv3_1_comp_tVec3 (fun s ↦ recBeta 3 α s n)]
    exact partialDeriv_sum_auxr_eq α (tVec3_mem_validParam t₁ t₂ ht₃) n 0
  rw [hpd, mul_add]
  have hp := pderiv3_1_p3 α t₁ t₂ t₃ ht₃ n
  have hβ := pderiv3_1_beta3 α t₁ t₂ t₃ ht₃ n
  have h8 := s2prime3_R3_prod α t₁ t₂ t₃ ht₃ n
  have hXi := neg_beta3_mul_R3_eq_Xi3 α t₁ t₂ t₃ ht₁ ht₂ ht₃ n
  have hβRm : beta3 α t₁ t₂ t₃ n * R3 α t₁ t₂ t₃ (n - 1) =
      r3 α t₁ t₂ t₃ n * (r3 α t₁ t₂ t₃ n - t₁) / R3 α t₁ t₂ t₃ n := by
    rw [eq_div_iff (R3_ne_zero α t₁ t₂ t₃ ht₁ ht₃ n)]; linear_combination h8
  linear_combination hp + hβ + hβRm + hXi

/-- **Lemma 5.7** (`\eqref{2t2rnric}`):
`2 t₂ ∂_{t₂}(r_n + r_n^* + \hat{r}_n) = (R_n^* / R_n) \Xi_n + r_n^* + r_n^* (2 r_n - t₁) / R_n`. -/
theorem riccati3_r_2 (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₃ : 0 < t₃) (n : ℕ) :
    2 * t₂ *
        pderiv3_2 (fun u v w ↦ r3 α u v w n + r3Star α u v w n + r3Hat α u v w n) t₁ t₂ t₃ =
      R3Star α t₁ t₂ t₃ n / R3 α t₁ t₂ t₃ n * Xi3 α t₁ t₂ t₃ n + r3Star α t₁ t₂ t₃ n +
        r3Star α t₁ t₂ t₃ n * (2 * r3 α t₁ t₂ t₃ n - t₁) / R3 α t₁ t₂ t₃ n := by
  have hpd : pderiv3_2 (fun u v w ↦ r3 α u v w n + r3Star α u v w n + r3Hat α u v w n) t₁ t₂ t₃ =
      pderiv3_2 (fun u v w ↦ p3 α u v w n) t₁ t₂ t₃ +
        pderiv3_2 (fun u v w ↦ beta3 α u v w n) t₁ t₂ t₃ := by
    simp only [r3_def, r3Star_def, r3Hat_def, p3_def, beta3_def]
    rw [pderiv3_2_comp_tVec3 (fun s ↦ auxr 3 α s n 0 + auxr 3 α s n 1 + auxr 3 α s n 2),
      pderiv3_2_comp_tVec3 (fun s ↦ subleadingP 3 α s n),
      pderiv3_2_comp_tVec3 (fun s ↦ recBeta 3 α s n)]
    exact partialDeriv_sum_auxr_eq α (tVec3_mem_validParam t₁ t₂ ht₃) n 1
  rw [hpd, mul_add]
  have hp := pderiv3_2_p3 α t₁ t₂ t₃ ht₃ n
  have hβ := pderiv3_2_beta3 α t₁ t₂ t₃ ht₃ n
  have hS := beta3_mul_R3Star_pred α t₁ t₂ t₃ ht₁ ht₂ ht₃ n
  have hXi := neg_beta3_mul_R3_eq_Xi3 α t₁ t₂ t₃ ht₁ ht₂ ht₃ n
  have hR : R3 α t₁ t₂ t₃ n ≠ 0 := R3_ne_zero α t₁ t₂ t₃ ht₁ ht₃ n
  have hterm : -(beta3 α t₁ t₂ t₃ n * R3Star α t₁ t₂ t₃ n) =
      R3Star α t₁ t₂ t₃ n / R3 α t₁ t₂ t₃ n * Xi3 α t₁ t₂ t₃ n +
        r3 α t₁ t₂ t₃ n * (r3 α t₁ t₂ t₃ n - t₁) * R3Star α t₁ t₂ t₃ n /
          R3 α t₁ t₂ t₃ n ^ 2 := by
    field_simp [hR] at hXi ⊢; linear_combination R3Star α t₁ t₂ t₃ n * hXi
  linear_combination hp + hβ + hS + hterm

/-- **Lemma 5.7** (`\eqref{3t3rnric}`):
`3 t₃ ∂_{t₃}(r_n + r_n^* + \hat{r}_n)
  = (\hat{R}_n / R_n) \Xi_n + \hat{r}_n + \hat{r}_n (2 r_n - t₁) / R_n + \kappa_n`. -/
theorem riccati3_r_3 (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₃ : 0 < t₃) (n : ℕ) :
    3 * t₃ *
        pderiv3_3 (fun u v w ↦ r3 α u v w n + r3Star α u v w n + r3Hat α u v w n) t₁ t₂ t₃ =
      R3Hat α t₁ t₂ t₃ n / R3 α t₁ t₂ t₃ n * Xi3 α t₁ t₂ t₃ n + r3Hat α t₁ t₂ t₃ n +
        r3Hat α t₁ t₂ t₃ n * (2 * r3 α t₁ t₂ t₃ n - t₁) / R3 α t₁ t₂ t₃ n +
        kappa3 α t₁ t₂ t₃ n := by
  have hpd : pderiv3_3 (fun u v w ↦ r3 α u v w n + r3Star α u v w n + r3Hat α u v w n) t₁ t₂ t₃ =
      pderiv3_3 (fun u v w ↦ p3 α u v w n) t₁ t₂ t₃ +
        pderiv3_3 (fun u v w ↦ beta3 α u v w n) t₁ t₂ t₃ := by
    simp only [r3_def, r3Star_def, r3Hat_def, p3_def, beta3_def]
    rw [pderiv3_3_comp_tVec3 (fun s ↦ auxr 3 α s n 0 + auxr 3 α s n 1 + auxr 3 α s n 2),
      pderiv3_3_comp_tVec3 (fun s ↦ subleadingP 3 α s n),
      pderiv3_3_comp_tVec3 (fun s ↦ recBeta 3 α s n)]
    exact partialDeriv_sum_auxr_eq α (tVec3_mem_validParam t₁ t₂ ht₃) n 2
  rw [hpd, mul_add]
  have hp := pderiv3_3_p3 α t₁ t₂ t₃ ht₃ n
  have hβ := pderiv3_3_beta3 α t₁ t₂ t₃ ht₃ n
  have hH := beta3_mul_R3Hat_pred α t₁ t₂ t₃ ht₁ ht₂ ht₃ n
  have hXi := neg_beta3_mul_R3_eq_Xi3 α t₁ t₂ t₃ ht₁ ht₂ ht₃ n
  have hR : R3 α t₁ t₂ t₃ n ≠ 0 := R3_ne_zero α t₁ t₂ t₃ ht₁ ht₃ n
  have hτ0 : tau3 t₁ t₂ ≠ 0 := tau3_ne_zero ht₁ ht₂
  have hH' : beta3 α t₁ t₂ t₃ n * R3Hat α t₁ t₂ t₃ (n - 1) =
      r3Hat α t₁ t₂ t₃ n * (2 * r3 α t₁ t₂ t₃ n - t₁) / R3 α t₁ t₂ t₃ n +
        r3 α t₁ t₂ t₃ n * (t₁ - r3 α t₁ t₂ t₃ n) * R3Hat α t₁ t₂ t₃ n / R3 α t₁ t₂ t₃ n ^ 2 +
        kappa3 α t₁ t₂ t₃ n := by
    rw [hH, kappa3_def]; field_simp [hR, hτ0]; ring
  have hterm : -(beta3 α t₁ t₂ t₃ n * R3Hat α t₁ t₂ t₃ n) =
      R3Hat α t₁ t₂ t₃ n / R3 α t₁ t₂ t₃ n * Xi3 α t₁ t₂ t₃ n +
        r3 α t₁ t₂ t₃ n * (r3 α t₁ t₂ t₃ n - t₁) * R3Hat α t₁ t₂ t₃ n /
          R3 α t₁ t₂ t₃ n ^ 2 := by
    field_simp [hR] at hXi ⊢; linear_combination R3Hat α t₁ t₂ t₃ n * hXi
  linear_combination hp + hβ + hH' + hterm

/-! ### `H_n` relations and explicit expressions for `R_n, R_n^*, \hat{R}_n` -/

/-- Explicit definition of `H_n(t₁, t₂, t₃)` (line 1302):
`H_n = (t₁ ∂_{t₁} + 2 t₂ ∂_{t₂} + 3 t₃ ∂_{t₃}) log D_n`. -/
theorem H3_eq (α t₁ t₂ t₃ : ℝ) (n : ℕ) :
    H3 α t₁ t₂ t₃ n =
      t₁ * pderiv3_1 (fun u v w ↦ Real.log (D3 α u v w n)) t₁ t₂ t₃ +
        2 * t₂ * pderiv3_2 (fun u v w ↦ Real.log (D3 α u v w n)) t₁ t₂ t₃ +
        3 * t₃ * pderiv3_3 (fun u v w ↦ Real.log (D3 α u v w n)) t₁ t₂ t₃ := by
  rw [H3_def, logHankelDeriv_def, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, zero_add,
    one_mul, one_add_one_eq_two, two_add_one_real, tVec3_zero, tVec3_one, tVec3_two, D3_def]
  rw [pderiv3_1_comp_tVec3 (fun s ↦ Real.log (hankelDet 3 α s n)),
    pderiv3_2_comp_tVec3 (fun s ↦ Real.log (hankelDet 3 α s n)),
    pderiv3_3_comp_tVec3 (fun s ↦ Real.log (hankelDet 3 α s n))]

/-- Identity `\eqref{3Hnpn}` (line 1305): `H_n(t₁, t₂, t₃) = n (n + α) + p(n, t₁, t₂, t₃)`. -/
theorem H3_eq_p3_add (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    H3 α t₁ t₂ t₃ n = (n : ℝ) * ((n : ℝ) + α) + p3 α t₁ t₂ t₃ n := by
  rw [H3_def, p3_def]
  linarith [logHankelDeriv_eq_subleadingP_add α (tVec3_mem_validParam t₁ t₂ ht₃) n]

/-- Identity `\eqref{DHn-3}` (`t₁`-derivative, line 1309): `t₁ ∂_{t₁} H_n = r_n`. -/
theorem pderiv3_1_H3 (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    t₁ * pderiv3_1 (fun u v w ↦ H3 α u v w n) t₁ t₂ t₃ = r3 α t₁ t₂ t₃ n := by
  have h := partialDeriv_logHankelDeriv_generalM α (tVec3_mem_validParam t₁ t₂ ht₃) n 0
  simpa only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul, tVec3_zero, ← pderiv3_1_comp_tVec3,
    ← H3_def, ← r3_def] using h

/-- Identity `\eqref{DHn-3}` (`t₂`-derivative, line 1310): `2 t₂ ∂_{t₂} H_n = r_n^*`. -/
theorem pderiv3_2_H3 (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    2 * t₂ * pderiv3_2 (fun u v w ↦ H3 α u v w n) t₁ t₂ t₃ = r3Star α t₁ t₂ t₃ n := by
  have h := partialDeriv_logHankelDeriv_generalM α (tVec3_mem_validParam t₁ t₂ ht₃) n 1
  simpa only [Fin.val_one, Nat.cast_one, one_add_one_eq_two, tVec3_one, ← pderiv3_2_comp_tVec3,
    ← H3_def, ← r3Star_def] using h

/-- Identity `\eqref{DHn-3}` (`t₃`-derivative, line 1311): `3 t₃ ∂_{t₃} H_n = \hat{r}_n`. -/
theorem pderiv3_3_H3 (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    3 * t₃ * pderiv3_3 (fun u v w ↦ H3 α u v w n) t₁ t₂ t₃ = r3Hat α t₁ t₂ t₃ n := by
  have h := partialDeriv_logHankelDeriv_generalM α (tVec3_mem_validParam t₁ t₂ ht₃) n 2
  simpa only [Fin.val_two, two_add_one_real, tVec3_two, ← pderiv3_3_comp_tVec3, ← H3_def,
    ← r3Hat_def] using h

/-- Identity `\eqref{3bnHn_1}` (line 1316):
`β_n = r_n + r_n^* + \hat{r}_n - H_n + n (n + α)`. -/
theorem beta3_eq_r_sub_H3 (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    beta3 α t₁ t₂ t₃ n =
      r3 α t₁ t₂ t₃ n + r3Star α t₁ t₂ t₃ n + r3Hat α t₁ t₂ t₃ n - H3 α t₁ t₂ t₃ n +
        (n : ℝ) * ((n : ℝ) + α) := by
  linarith [p3_eq_r_sub_beta3 α t₁ t₂ t₃ ht₃ n, H3_eq_p3_add α t₁ t₂ t₃ ht₃ n]

/-- Identity `\eqref{3bnHn_2}` (line 1317):
`β_n = (t₁ ∂_{t₁} + 2 t₂ ∂_{t₂} + 3 t₃ ∂_{t₃}) H_n - H_n + n (n + α)`. -/
theorem beta3_eq_H3_derivs (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    beta3 α t₁ t₂ t₃ n =
      t₁ * pderiv3_1 (fun u v w ↦ H3 α u v w n) t₁ t₂ t₃ +
        2 * t₂ * pderiv3_2 (fun u v w ↦ H3 α u v w n) t₁ t₂ t₃ +
        3 * t₃ * pderiv3_3 (fun u v w ↦ H3 α u v w n) t₁ t₂ t₃ - H3 α t₁ t₂ t₃ n +
        (n : ℝ) * ((n : ℝ) + α) := by
  rw [pderiv3_1_H3 α t₁ t₂ t₃ ht₃ n, pderiv3_2_H3 α t₁ t₂ t₃ ht₃ n, pderiv3_3_H3 α t₁ t₂ t₃ ht₃ n]
  exact beta3_eq_r_sub_H3 α t₁ t₂ t₃ ht₃ n

/-- Equation `\eqref{bnrnRn}` (line 1324):
`t₁ ∂_{t₁} β_n = r_n (r_n - t₁) / R_n - β_n R_n`. -/
theorem pderiv3_1_beta3_eq (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₃ : 0 < t₃) (n : ℕ) :
    t₁ * pderiv3_1 (fun u v w ↦ beta3 α u v w n) t₁ t₂ t₃ =
      r3 α t₁ t₂ t₃ n * (r3 α t₁ t₂ t₃ n - t₁) / R3 α t₁ t₂ t₃ n -
        beta3 α t₁ t₂ t₃ n * R3 α t₁ t₂ t₃ n := by
  have hβ := pderiv3_1_beta3 α t₁ t₂ t₃ ht₃ n
  have h8 := s2prime3_R3_prod α t₁ t₂ t₃ ht₃ n
  have hR : R3 α t₁ t₂ t₃ n ≠ 0 := R3_ne_zero α t₁ t₂ t₃ ht₁ ht₃ n
  field_simp [hR]; linear_combination R3 α t₁ t₂ t₃ n * hβ + h8

/-- Equation `\eqref{bnrn*Rn*}` (line 1325):
`2 t₂ ∂_{t₂} β_n = r_n^* (2 r_n - t₁) / R_n + r_n (t₁ - r_n) R_n^* / R_n^2 - β_n R_n^*`. -/
theorem pderiv3_2_beta3_eq (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₃ : 0 < t₃) (n : ℕ) :
    2 * t₂ * pderiv3_2 (fun u v w ↦ beta3 α u v w n) t₁ t₂ t₃ =
      r3Star α t₁ t₂ t₃ n * (2 * r3 α t₁ t₂ t₃ n - t₁) / R3 α t₁ t₂ t₃ n +
        r3 α t₁ t₂ t₃ n * (t₁ - r3 α t₁ t₂ t₃ n) * R3Star α t₁ t₂ t₃ n / R3 α t₁ t₂ t₃ n ^ 2 -
        beta3 α t₁ t₂ t₃ n * R3Star α t₁ t₂ t₃ n := by
  linear_combination pderiv3_2_beta3 α t₁ t₂ t₃ ht₃ n +
    beta3_mul_R3Star_pred α t₁ t₂ t₃ ht₁ ht₂ ht₃ n

/-- Equation `\eqref{bnhatrnRn}` (line 1326):
`3 t₃ ∂_{t₃} β_n = \hat{r}_n (2 r_n - t₁) / R_n + r_n (t₁ - r_n) \hat{R}_n / R_n^2
  + (ρ / (τ R_n)) (r_n^* - r_n R_n^* / R_n) (r_n^* + (t₁ - r_n) R_n^* / R_n) - β_n \hat{R}_n`. -/
theorem pderiv3_3_beta3_eq (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₃ : 0 < t₃) (n : ℕ) :
    3 * t₃ * pderiv3_3 (fun u v w ↦ beta3 α u v w n) t₁ t₂ t₃ =
      r3Hat α t₁ t₂ t₃ n * (2 * r3 α t₁ t₂ t₃ n - t₁) / R3 α t₁ t₂ t₃ n +
        r3 α t₁ t₂ t₃ n * (t₁ - r3 α t₁ t₂ t₃ n) * R3Hat α t₁ t₂ t₃ n / R3 α t₁ t₂ t₃ n ^ 2 +
        rho3 t₂ t₃ / (tau3 t₁ t₂ * R3 α t₁ t₂ t₃ n) *
          (r3Star α t₁ t₂ t₃ n - r3 α t₁ t₂ t₃ n * R3Star α t₁ t₂ t₃ n / R3 α t₁ t₂ t₃ n) *
          (r3Star α t₁ t₂ t₃ n +
            (t₁ - r3 α t₁ t₂ t₃ n) * R3Star α t₁ t₂ t₃ n / R3 α t₁ t₂ t₃ n) -
        beta3 α t₁ t₂ t₃ n * R3Hat α t₁ t₂ t₃ n := by
  have hβ := pderiv3_3_beta3 α t₁ t₂ t₃ ht₃ n
  have hH := beta3_mul_R3Hat_pred α t₁ t₂ t₃ ht₁ ht₂ ht₃ n
  have hR : R3 α t₁ t₂ t₃ n ≠ 0 := R3_ne_zero α t₁ t₂ t₃ ht₁ ht₃ n
  have hτ0 : tau3 t₁ t₂ ≠ 0 := tau3_ne_zero ht₁ ht₂
  field_simp [hR, hτ0] at hH ⊢
  linear_combination tau3 t₁ t₂ * R3 α t₁ t₂ t₃ n ^ 3 * hβ + hH

/-- Discriminant `\Delta_n(t₁, t₂, t₃) = (t₁ ∂_{t₁} β_n)^2 + 4 β_n r_n (r_n - t₁)`
(cf. `\eqref{defDelta}` and Section 5.3, line 1328). -/
noncomputable def Delta3 (α t₁ t₂ t₃ : ℝ) (n : ℕ) : ℝ :=
  (t₁ * pderiv3_1 (fun u v w ↦ beta3 α u v w n) t₁ t₂ t₃) ^ 2 +
    4 * beta3 α t₁ t₂ t₃ n * r3 α t₁ t₂ t₃ n * (r3 α t₁ t₂ t₃ n - t₁)

theorem Delta3_def (α t₁ t₂ t₃ : ℝ) (n : ℕ) :
    Delta3 α t₁ t₂ t₃ n =
      (t₁ * pderiv3_1 (fun u v w ↦ beta3 α u v w n) t₁ t₂ t₃) ^ 2 +
        4 * beta3 α t₁ t₂ t₃ n * r3 α t₁ t₂ t₃ n * (r3 α t₁ t₂ t₃ n - t₁) := rfl

/-- Perfect-square identity `\Delta_n = (β_n (R_{n-1} + R_n))^2`. -/
theorem Delta3_eq_sq_sum (α t₁ t₂ t₃ : ℝ) (ht₃ : 0 < t₃) (n : ℕ) :
    Delta3 α t₁ t₂ t₃ n =
      (beta3 α t₁ t₂ t₃ n * (R3 α t₁ t₂ t₃ (n - 1) + R3 α t₁ t₂ t₃ n)) ^ 2 := by
  rw [Delta3_def, pderiv3_1_beta3 α t₁ t₂ t₃ ht₃ n]
  linear_combination -4 * beta3 α t₁ t₂ t₃ n * s2prime3_R3_prod α t₁ t₂ t₃ ht₃ n

/-- Perfect-square identity matching `\eqref{Deltasign}`:
`\Delta_n = (r_n (r_n - t₁) / R_n + β_n R_n)^2`. -/
theorem Delta3_eq_sq (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₃ : 0 < t₃) (n : ℕ) :
    Delta3 α t₁ t₂ t₃ n =
      (r3 α t₁ t₂ t₃ n * (r3 α t₁ t₂ t₃ n - t₁) / R3 α t₁ t₂ t₃ n +
        beta3 α t₁ t₂ t₃ n * R3 α t₁ t₂ t₃ n) ^ 2 := by
  have h8 := s2prime3_R3_prod α t₁ t₂ t₃ ht₃ n
  have hR : R3 α t₁ t₂ t₃ n ≠ 0 := R3_ne_zero α t₁ t₂ t₃ ht₁ ht₃ n
  rw [Delta3_eq_sq_sum α t₁ t₂ t₃ ht₃ n]; congr 1; field_simp [hR]; linear_combination h8

/-- Strict positivity `\Delta_n > 0` for `t₁ ≠ 0`, `t₃ > 0`, and `1 ≤ n`. -/
theorem Delta3_pos (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₃ : 0 < t₃) {n : ℕ} (hn : 1 ≤ n) :
    0 < Delta3 α t₁ t₂ t₃ n := by
  rw [Delta3_eq_sq_sum α t₁ t₂ t₃ ht₃ n]
  refine sq_pos_of_ne_zero (mul_ne_zero (beta3_ne_zero α t₁ t₂ t₃ ht₃ hn) ?_)
  rcases lt_or_gt_of_ne ht₁ with hneg | hpos
  · exact (add_neg (R3_neg_of_neg α t₁ t₂ t₃ hneg ht₃ (n - 1))
      (R3_neg_of_neg α t₁ t₂ t₃ hneg ht₃ n)).ne
  · exact (add_pos (R3_pos_of_pos α t₁ t₂ t₃ hpos ht₃ (n - 1))
      (R3_pos_of_pos α t₁ t₂ t₃ hpos ht₃ n)).ne'

/-- Signed square-root identity `sgn(t₁) * √\Delta_n = β_n (R_{n-1} + R_n)`. -/
theorem sign_mul_sqrt_Delta3_eq (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₃ : 0 < t₃)
    {n : ℕ} (hn : 1 ≤ n) :
    Real.sign t₁ * Real.sqrt (Delta3 α t₁ t₂ t₃ n) =
      beta3 α t₁ t₂ t₃ n * (R3 α t₁ t₂ t₃ (n - 1) + R3 α t₁ t₂ t₃ n) := by
  rw [Delta3_eq_sq_sum α t₁ t₂ t₃ ht₃ n]
  have hβ : 0 < beta3 α t₁ t₂ t₃ n := beta3_pos α t₁ t₂ t₃ ht₃ hn
  rcases lt_or_gt_of_ne ht₁ with hneg | hpos
  · have hsum : beta3 α t₁ t₂ t₃ n * (R3 α t₁ t₂ t₃ (n - 1) + R3 α t₁ t₂ t₃ n) < 0 :=
      mul_neg_of_pos_of_neg hβ
        (add_neg (R3_neg_of_neg α t₁ t₂ t₃ hneg ht₃ (n - 1)) (R3_neg_of_neg α t₁ t₂ t₃ hneg ht₃ n))
    rw [Real.sign_of_neg hneg, Real.sqrt_sq_eq_abs, abs_of_neg hsum]; ring
  · have hsum : 0 < beta3 α t₁ t₂ t₃ n * (R3 α t₁ t₂ t₃ (n - 1) + R3 α t₁ t₂ t₃ n) :=
      mul_pos hβ
        (add_pos (R3_pos_of_pos α t₁ t₂ t₃ hpos ht₃ (n - 1)) (R3_pos_of_pos α t₁ t₂ t₃ hpos ht₃ n))
    rw [Real.sign_of_pos hpos, Real.sqrt_sq hsum.le, one_mul]

/-- Identification of the denominator in `\eqref{3hatRnSolv}` with `sgn(t₁) * √\Delta_n`. -/
theorem denom3_eq_sign_sqrt_Delta3 (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₃ : 0 < t₃)
    {n : ℕ} (hn : 1 ≤ n) :
    r3 α t₁ t₂ t₃ n * (r3 α t₁ t₂ t₃ n - t₁) / R3 α t₁ t₂ t₃ n +
        beta3 α t₁ t₂ t₃ n * R3 α t₁ t₂ t₃ n =
      Real.sign t₁ * Real.sqrt (Delta3 α t₁ t₂ t₃ n) := by
  rw [sign_mul_sqrt_Delta3_eq α t₁ t₂ t₃ ht₁ ht₃ hn]
  have h8 := s2prime3_R3_prod α t₁ t₂ t₃ ht₃ n
  have hR : R3 α t₁ t₂ t₃ n ≠ 0 := R3_ne_zero α t₁ t₂ t₃ ht₁ ht₃ n
  field_simp [hR]; linear_combination -h8

/-- Explicit formula for `R_n` (Section 5.3, line 1328, matching `\eqref{Rnsol}`):
`R_n = (-t₁ ∂_{t₁} β_n + sgn(t₁) √\Delta_n) / (2 β_n)` for `1 ≤ n`. -/
theorem R3_sol (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₃ : 0 < t₃) {n : ℕ} (hn : 1 ≤ n) :
    R3 α t₁ t₂ t₃ n =
      (-(t₁ * pderiv3_1 (fun u v w ↦ beta3 α u v w n) t₁ t₂ t₃) +
        Real.sign t₁ * Real.sqrt (Delta3 α t₁ t₂ t₃ n)) / (2 * beta3 α t₁ t₂ t₃ n) := by
  rw [pderiv3_1_beta3 α t₁ t₂ t₃ ht₃ n, sign_mul_sqrt_Delta3_eq α t₁ t₂ t₃ ht₁ ht₃ hn]
  have hβ : beta3 α t₁ t₂ t₃ n ≠ 0 := beta3_ne_zero α t₁ t₂ t₃ ht₃ hn
  field_simp [hβ]; ring

/-- Explicit formula for `R_n^*` (Section 5.3, line 1328, matching `\eqref{Rn*sol}`):
`R_n^* = (r_n^* (2 r_n - t₁) + t₁ t₂ (∂_{t₁} β_n ∂_{t₂} β_n / β_n)) / (sgn(t₁) √\Delta_n)
  - t₂ (∂_{t₂} β_n / β_n)` for `1 ≤ n`. -/
theorem R3Star_sol (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₃ : 0 < t₃)
    {n : ℕ} (hn : 1 ≤ n) :
    R3Star α t₁ t₂ t₃ n =
      (r3Star α t₁ t₂ t₃ n * (2 * r3 α t₁ t₂ t₃ n - t₁) +
        t₁ * t₂ * (pderiv3_1 (fun u v w ↦ beta3 α u v w n) t₁ t₂ t₃ *
          pderiv3_2 (fun u v w ↦ beta3 α u v w n) t₁ t₂ t₃ / beta3 α t₁ t₂ t₃ n)) /
          (Real.sign t₁ * Real.sqrt (Delta3 α t₁ t₂ t₃ n)) -
        t₂ * (pderiv3_2 (fun u v w ↦ beta3 α u v w n) t₁ t₂ t₃ / beta3 α t₁ t₂ t₃ n) := by
  have hβ : beta3 α t₁ t₂ t₃ n ≠ 0 := beta3_ne_zero α t₁ t₂ t₃ ht₃ hn
  have hR : R3 α t₁ t₂ t₃ n ≠ 0 := R3_ne_zero α t₁ t₂ t₃ ht₁ ht₃ n
  have hsg : Real.sign t₁ ≠ 0 := mt Real.sign_eq_zero_iff.mp ht₁
  have hsq : Real.sqrt (Delta3 α t₁ t₂ t₃ n) ≠ 0 :=
    (Real.sqrt_pos.mpr (Delta3_pos α t₁ t₂ t₃ ht₁ ht₃ hn)).ne'
  have hden := denom3_eq_sign_sqrt_Delta3 α t₁ t₂ t₃ ht₁ ht₃ hn
  have h2 := pderiv3_2_beta3_eq α t₁ t₂ t₃ ht₁ ht₂ ht₃ n
  have hstep : R3Star α t₁ t₂ t₃ n * (Real.sign t₁ * Real.sqrt (Delta3 α t₁ t₂ t₃ n)) =
      r3Star α t₁ t₂ t₃ n * (2 * r3 α t₁ t₂ t₃ n - t₁) -
        2 * t₂ * pderiv3_2 (fun u v w ↦ beta3 α u v w n) t₁ t₂ t₃ * R3 α t₁ t₂ t₃ n := by
    rw [← hden]; field_simp [hR] at h2 ⊢; linear_combination h2
  rw [R3_sol α t₁ t₂ t₃ ht₁ ht₃ hn] at hstep
  field_simp [hβ, hsg, hsq] at hstep ⊢
  linear_combination hstep

/-- Explicit formula for `\hat{R}_n` (`\eqref{3hatRnSolv}`, line 1331) for `1 ≤ n`:
`\hat{R}_n = (\hat{r}_n (2 r_n - t₁) + (ρ/τ)(r_n^* - r_n R_n^*/R_n)(r_n^* - (r_n - t₁) R_n^*/R_n)
  - 3 t₃ ∂_{t₃} β_n R_n) / (r_n (r_n - t₁) / R_n + β_n R_n)`. -/
theorem R3Hat_sol (α t₁ t₂ t₃ : ℝ) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₃ : 0 < t₃)
    {n : ℕ} (hn : 1 ≤ n) :
    R3Hat α t₁ t₂ t₃ n =
      (r3Hat α t₁ t₂ t₃ n * (2 * r3 α t₁ t₂ t₃ n - t₁) +
          rho3 t₂ t₃ / tau3 t₁ t₂ *
            (r3Star α t₁ t₂ t₃ n -
              r3 α t₁ t₂ t₃ n * R3Star α t₁ t₂ t₃ n / R3 α t₁ t₂ t₃ n) *
            (r3Star α t₁ t₂ t₃ n -
              (r3 α t₁ t₂ t₃ n - t₁) * R3Star α t₁ t₂ t₃ n / R3 α t₁ t₂ t₃ n) -
          3 * t₃ * pderiv3_3 (fun u v w ↦ beta3 α u v w n) t₁ t₂ t₃ * R3 α t₁ t₂ t₃ n) /
        (r3 α t₁ t₂ t₃ n * (r3 α t₁ t₂ t₃ n - t₁) / R3 α t₁ t₂ t₃ n +
          beta3 α t₁ t₂ t₃ n * R3 α t₁ t₂ t₃ n) := by
  have hR : R3 α t₁ t₂ t₃ n ≠ 0 := R3_ne_zero α t₁ t₂ t₃ ht₁ ht₃ n
  have hτ0 : tau3 t₁ t₂ ≠ 0 := tau3_ne_zero ht₁ ht₂
  have hden_ne : r3 α t₁ t₂ t₃ n * (r3 α t₁ t₂ t₃ n - t₁) / R3 α t₁ t₂ t₃ n +
      beta3 α t₁ t₂ t₃ n * R3 α t₁ t₂ t₃ n ≠ 0 := by
    rw [denom3_eq_sign_sqrt_Delta3 α t₁ t₂ t₃ ht₁ ht₃ hn]
    exact mul_ne_zero (mt Real.sign_eq_zero_iff.mp ht₁)
      (Real.sqrt_pos.mpr (Delta3_pos α t₁ t₂ t₃ ht₁ ht₃ hn)).ne'
  have h3 := pderiv3_3_beta3_eq α t₁ t₂ t₃ ht₁ ht₂ ht₃ n
  rw [eq_div_iff hden_ne]
  field_simp [hR, hτ0] at h3 ⊢
  linear_combination h3

end Papers.arxiv_2603_00391

end
