module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Laura Battagliola, Oscar Peralta,
   "Least Variability in a Polynomial-Square Class of Rational Kernels", arXiv:2608.29143,
   https://arxiv.org/abs/2608.29143. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29143.LogSpacingPrufer

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic

/-!
# Strict Monotonicity of Minimal Adjacent Relative Laguerre Zero Gaps

This module completes the proof under standard Lean axioms that the minimal adjacent relative
zero gap $\Delta_n$ and minimal logarithmic zero gap $\ell_n$ of the classical Laguerre
polynomials $L_n = L_n^{(0)}$ are strictly decreasing for all $n \ge 2$ (`\Delta_{n+1} < \Delta_n`
and `\ell_{n+1} < \ell_n`). Combining the Prüfer-angle large-degree bound (`n ≥ 5`) from
`Papers.arxiv_2608_29143.LogSpacingPrufer` with explicit rational sign-change root isolation for
degrees $n = 2, 3, 4, 5$, we establish global strict monotonicity across all degrees $n \ge 2$.

## Main declarations

* `Papers.arxiv_2608_29143.minAdjGap_two`: exact value $\Delta_2 = 1$.
* `Papers.arxiv_2608_29143.minAdjGap_three_lt_two`: small-degree comparison $\Delta_3 < \Delta_2$.
* `Papers.arxiv_2608_29143.minAdjGap_four_lt_three`: small-degree comparison
  $\Delta_4 < \Delta_3$.
* `Papers.arxiv_2608_29143.minAdjGap_five_lt_four`: small-degree comparison
  $\Delta_5 < \Delta_4$.
* `Papers.arxiv_2608_29143.minAdjGap_succ_lt`: strict monotonicity $\Delta_{n+1} < \Delta_n$ for
  all $n \ge 2$.
* `Papers.arxiv_2608_29143.minLogLaguerreGap_succ_lt`: strict monotonicity
  $\ell_{n+1} < \ell_n$ for all $n \ge 2$.

## Source correspondence

* `main-square-class_CME.tex` (arXiv:2608.29143, Section 6):
  - : `minAdjGap_two`, `minAdjGap_three_lt_two`,
    `minAdjGap_four_lt_three`, `minAdjGap_five_lt_four`.
  - : `minAdjGap_succ_lt`, `minLogLaguerreGap_succ_lt`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Polynomial Set

namespace Papers.arxiv_2608_29143

/-! ### Small-Degree Comparisons (`n = 2, 3, 4`) and Global Strict Monotonicity -/

private lemma eval_genLaguerre_zero_two (x : ℝ) :
    (Polynomial.genLaguerre ℝ 0 2).eval x = 1 - 2 * x + 1 / 2 * x ^ 2 := by
  have hrec := congrArg (eval x) (Polynomial.genLaguerre_mul_add_two ℝ 0 0)
  simp only [CharP.cast_eq_zero, zero_add, mul_zero, Polynomial.genLaguerre_zero,
    Polynomial.genLaguerre_one, eval_sub, eval_mul, eval_C, eval_X, eval_one] at hrec
  ring_nf at hrec ⊢
  linarith

private lemma eval_genLaguerre_zero_three (x : ℝ) :
    (Polynomial.genLaguerre ℝ 0 3).eval x = 1 - 3 * x + 3 / 2 * x ^ 2 - 1 / 6 * x ^ 3 := by
  have hrec := congrArg (eval x) (Polynomial.genLaguerre_mul_add_two ℝ 0 1)
  simp only [Nat.cast_one, add_zero, eval_sub, eval_mul, eval_C, eval_X] at hrec
  rw [Polynomial.genLaguerre_one] at hrec
  simp only [zero_add, eval_sub, eval_C, eval_X] at hrec
  rw [eval_genLaguerre_zero_two] at hrec
  ring_nf at hrec ⊢
  linarith

private lemma eval_genLaguerre_zero_four (x : ℝ) :
    (Polynomial.genLaguerre ℝ 0 4).eval x =
      1 - 4 * x + 3 * x ^ 2 - 2 / 3 * x ^ 3 + 1 / 24 * x ^ 4 := by
  have hrec := congrArg (eval x) (Polynomial.genLaguerre_mul_add_two ℝ 0 2)
  simp only [Nat.cast_ofNat, add_zero, eval_sub, eval_mul, eval_C, eval_X] at hrec
  rw [eval_genLaguerre_zero_three, eval_genLaguerre_zero_two] at hrec
  ring_nf at hrec ⊢
  linarith

private lemma eval_genLaguerre_zero_five (x : ℝ) :
    (Polynomial.genLaguerre ℝ 0 5).eval x =
      1 - 5 * x + 5 * x ^ 2 - 5 / 3 * x ^ 3 + 5 / 24 * x ^ 4 - 1 / 120 * x ^ 5 := by
  have hrec := congrArg (eval x) (Polynomial.genLaguerre_mul_add_two ℝ 0 3)
  simp only [Nat.cast_ofNat, add_zero, eval_sub, eval_mul, eval_C, eval_X] at hrec
  rw [eval_genLaguerre_zero_four, eval_genLaguerre_zero_three] at hrec
  ring_nf at hrec ⊢
  linarith

/-- Exact value at degree 2: $\Delta_2 = 1$. -/
theorem minAdjGap_two : minAdjGap 2 = 1 := by
  set x₀ : ℝ := 2 - √2
  set x₁ : ℝ := 2 + √2
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx₀_eval : (Polynomial.genLaguerre ℝ 0 2).eval x₀ = 0 := by
    rw [eval_genLaguerre_zero_two]; nlinarith [hsq2]
  have hx₁_eval : (Polynomial.genLaguerre ℝ 0 2).eval x₁ = 0 := by
    rw [eval_genLaguerre_zero_two]; nlinarith [hsq2]
  have hne2 := Polynomial.genLaguerre_ne_zero ℝ 0 2
  obtain ⟨r₀, hr₀⟩ := (@Polynomial.mem_roots_genLaguerre_iff_exists_genLaguerreZero
    0 (by norm_num) 2 x₀).mp ((mem_roots hne2).mpr hx₀_eval)
  obtain ⟨r₁, hr₁⟩ := (@Polynomial.mem_roots_genLaguerre_iff_exists_genLaguerreZero
    0 (by norm_num) 2 x₁).mp ((mem_roots hne2).mpr hx₁_eval)
  have hx₀₁ : x₀ < x₁ := by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hr₀₁ : r₀ < r₁ :=
    (Polynomial.strictMono_genLaguerreZero (by norm_num : (-1 : ℝ) < 0) 2).lt_iff_lt.mp
      (by rw [hr₀, hr₁]; exact hx₀₁)
  have hr₀_eq : r₀ = 0 := by omega
  have hr₁_eq : r₁ = 1 := by omega
  rw [hr₀_eq] at hr₀
  rw [hr₁_eq] at hr₁
  obtain ⟨j, hj⟩ := exists_minAdjGap_eq (le_refl 2)
  have hj0 : j = 0 := Fin.eq_zero j
  rw [hj, hj0, adjGap_def]
  have hl : adjLeftIdx (0 : Fin (2 - 1)) = 0 := by ext; simp
  have hr : adjRightIdx (0 : Fin (2 - 1)) = 1 := by ext; simp
  rw [hl, hr, hr₀, hr₁]
  have hden : 4 * x₀ * x₁ = 8 := by simp only [x₀, x₁]; nlinarith [hsq2]
  have hnum : (x₁ - x₀) ^ 2 = 8 := by simp only [x₀, x₁]; nlinarith [hsq2]
  rw [hnum, hden, div_self (by norm_num)]

private lemma genLaguerreZero_mem_Ioo_of_sign_change {n : ℕ}
    (a b : Fin n → ℝ) (hab : ∀ i : Fin n, a i < b i)
    (hmono : ∀ j : Fin (n - 1), b (adjLeftIdx j) ≤ a (adjRightIdx j))
    (hsign : ∀ i : Fin n,
      (Polynomial.genLaguerre ℝ 0 n).eval (a i) *
        (Polynomial.genLaguerre ℝ 0 n).eval (b i) < 0) :
    ∀ i : Fin n, a i < Polynomial.genLaguerreZero 0 n i ∧
      Polynomial.genLaguerreZero 0 n i < b i := by
  have hex : ∀ i : Fin n, ∃ y ∈ Set.Ioo (a i) (b i),
      (Polynomial.genLaguerre ℝ 0 n).eval y = 0 := by
    intro i
    have hcont : ContinuousOn (fun x ↦ (Polynomial.genLaguerre ℝ 0 n).eval x)
        (Set.Icc (a i) (b i)) :=
      (continuous_iff_continuousAt.mpr fun x ↦
        ((Polynomial.genLaguerre ℝ 0 n).hasDerivAt x).continuousAt).continuousOn
    rcases mul_neg_iff.mp (hsign i) with ⟨ha_pos, hb_neg⟩ | ⟨ha_neg, hb_pos⟩
    · exact intermediate_value_Ioo' (hab i).le hcont ⟨hb_neg, ha_pos⟩
    · exact intermediate_value_Ioo (hab i).le hcont ⟨ha_neg, hb_pos⟩
  choose y hy_Ioo hy_zero using hex
  have hne := Polynomial.genLaguerre_ne_zero ℝ 0 n
  have hroot : ∀ i : Fin n, ∃ r : Fin n, Polynomial.genLaguerreZero 0 n r = y i := fun i ↦
    (@Polynomial.mem_roots_genLaguerre_iff_exists_genLaguerreZero 0 (by norm_num) n (y i)).mp
      ((mem_roots hne).mpr (hy_zero i))
  choose r hr using hroot
  have hy_step : ∀ j : Fin (n - 1), y (adjLeftIdx j) < y (adjRightIdx j) := by
    intro j
    have hj1 := (hy_Ioo (adjLeftIdx j)).2
    have hj2 := hmono j
    have hj3 := (hy_Ioo (adjRightIdx j)).1
    linarith
  have hy_mono : StrictMono y := by
    intro u v huv
    have hdiff : ∀ d : ℕ, ∀ u' v' : Fin n, u'.val + d = v'.val → 0 < d → y u' < y v' := by
      intro d
      induction d with
      | zero => intro _ _ _ h0; omega
      | succ d ih =>
        intro u' v' huv' _
        by_cases hd0 : d = 0
        · subst hd0
          set j : Fin (n - 1) := ⟨u'.val, by omega⟩
          have hl : adjLeftIdx j = u' := by ext; simp [j]
          have hr : adjRightIdx j = v' := by ext; simp [j, huv']
          rw [← hl, ← hr]
          exact hy_step j
        · set w' : Fin n := ⟨u'.val + d, by omega⟩
          set j : Fin (n - 1) := ⟨u'.val + d, by omega⟩
          have hl : adjLeftIdx j = w' := by ext; simp [j, w']
          have hr : adjRightIdx j = v' := by ext; simp [j]; omega
          have hstep := hy_step j
          rw [hl, hr] at hstep
          exact (ih u' w' rfl (by omega)).trans hstep
    exact hdiff (v.val - u.val) u v (by have : u.val < v.val := huv; omega)
      (by have : u.val < v.val := huv; omega)
  have hr_mono : StrictMono r := by
    intro i j hij
    have hlt : Polynomial.genLaguerreZero 0 n (r i) < Polynomial.genLaguerreZero 0 n (r j) := by
      rw [hr i, hr j]; exact hy_mono hij
    exact (Polynomial.strictMono_genLaguerreZero (by norm_num) n).lt_iff_lt.mp hlt
  have hr_id : ∀ i : Fin n, r i = i := by
    intro i
    have h1 : i ≤ r i := hr_mono.id_le i
    let r' : Fin n → Fin n := fun j ↦ ⟨n - 1 - (r ⟨n - 1 - j.val, by omega⟩).val, by omega⟩
    have hr'_mono : StrictMono r' := by
      intro u v huv
      have hsub : (⟨n - 1 - v.val, by omega⟩ : Fin n) < ⟨n - 1 - u.val, by omega⟩ := by
        rw [Fin.mk_lt_mk]; omega
      have hrv := hr_mono hsub
      rw [Fin.mk_lt_mk]
      have h1' : (r ⟨n - 1 - v.val, by omega⟩).val < n := (r _).isLt
      have h2' : (r ⟨n - 1 - u.val, by omega⟩).val < n := (r _).isLt
      omega
    have h2' := hr'_mono.id_le ⟨n - 1 - i.val, by omega⟩
    have h2 : (r i).val ≤ i.val := by
      have hid : (⟨n - 1 - (⟨n - 1 - i.val, by omega⟩ : Fin n).val, by omega⟩ : Fin n) = i := by
        ext; simp; omega
      simp only [r', hid] at h2'
      have hri_lt : (r i).val < n := (r i).isLt
      have hle_val : n - 1 - i.val ≤ n - 1 - (r i).val := h2'
      omega
    exact Fin.ext (le_antisymm h2 h1)
  intro i
  have hi := hy_Ioo i
  rw [← hr i, hr_id i] at hi
  exact hi

private lemma adjGap_val_lt_of_Ioo {x y a₁ b₁ a₂ b₂ U : ℝ}
    (ha₁ : 0 < a₁) (hb₁₂ : b₁ ≤ a₂) (hx : a₁ < x ∧ x < b₁) (hy : a₂ < y ∧ y < b₂)
    (hU : (b₂ - a₁) ^ 2 / (4 * a₁ * b₂) ≤ U) :
    (y - x) ^ 2 / (4 * x * y) < U := by
  have hx_pos : 0 < x := ha₁.trans hx.1
  have hy_pos : 0 < y := hx_pos.trans (hx.2.trans (hb₁₂.trans_lt hy.1))
  have hb₂_pos : 0 < b₂ := hy_pos.trans hy.2
  have hxy : x < y := hx.2.trans (hb₁₂.trans_lt hy.1)
  have hf1 : 0 < b₂ * x - a₁ * y := by
    have h1 : a₁ * y < a₁ * b₂ := mul_lt_mul_of_pos_left hy.2 ha₁
    have h2 : a₁ * b₂ < x * b₂ := mul_lt_mul_of_pos_right hx.1 hb₂_pos
    linarith
  have hf2 : 0 < b₂ * y - a₁ * x := by
    have h1 : a₁ * x < x * x := mul_lt_mul_of_pos_right hx.1 hx_pos
    have h2 : x * x < y * b₂ := mul_lt_mul hxy (hxy.trans hy.2).le hx_pos hy_pos.le
    linarith
  have hid : 4 * (x * y * (b₂ - a₁) ^ 2 - a₁ * b₂ * (y - x) ^ 2) =
      4 * (b₂ * x - a₁ * y) * (b₂ * y - a₁ * x) := by ring
  have hprod_pos : 0 < 4 * (b₂ * x - a₁ * y) * (b₂ * y - a₁ * x) := by positivity
  have hlt : (y - x) ^ 2 / (4 * x * y) < (b₂ - a₁) ^ 2 / (4 * a₁ * b₂) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact hlt.trans_le hU

private lemma lt_adjGap_val_of_Ioo {x y a₁ b₁ a₂ b₂ L : ℝ}
    (ha₁ : 0 < a₁) (hb₁₂ : b₁ ≤ a₂) (hx : a₁ < x ∧ x < b₁) (hy : a₂ < y ∧ y < b₂)
    (hL : L ≤ (a₂ - b₁) ^ 2 / (4 * a₂ * b₁)) :
    L < (y - x) ^ 2 / (4 * x * y) := by
  have hb₁_pos : 0 < b₁ := (ha₁.trans hx.1).trans hx.2
  have ha₂_pos : 0 < a₂ := hb₁_pos.trans_le hb₁₂
  have hx_pos : 0 < x := ha₁.trans hx.1
  have hy_pos : 0 < y := ha₂_pos.trans hy.1
  have hf1 : 0 < b₁ * y - a₂ * x := by
    have h1 : a₂ * x < a₂ * b₁ := mul_lt_mul_of_pos_left hx.2 ha₂_pos
    have h2 : b₁ * a₂ < b₁ * y := mul_lt_mul_of_pos_left hy.1 hb₁_pos
    linarith
  have hf2 : 0 < a₂ * y - b₁ * x := by
    have h1 : b₁ * x ≤ a₂ * x := mul_le_mul_of_nonneg_right hb₁₂ hx_pos.le
    have h2 : a₂ * x < a₂ * y := mul_lt_mul_of_pos_left (hx.2.trans (hb₁₂.trans_lt hy.1)) ha₂_pos
    linarith
  have hid : 4 * (a₂ * b₁ * (y - x) ^ 2 - x * y * (a₂ - b₁) ^ 2) =
      4 * (b₁ * y - a₂ * x) * (a₂ * y - b₁ * x) := by ring
  have hprod_pos : 0 < 4 * (b₁ * y - a₂ * x) * (a₂ * y - b₁ * x) := by positivity
  have hlt : (a₂ - b₁) ^ 2 / (4 * a₂ * b₁) < (y - x) ^ 2 / (4 * x * y) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact hL.trans_lt hlt

private lemma adjLeftIdx_of_val {n : ℕ} (j : Fin (n - 1)) {k : ℕ} (hk : j.val = k)
    (hkn : k < n) : adjLeftIdx j = ⟨k, hkn⟩ := by
  ext; simp [hk]

private lemma adjRightIdx_of_val {n : ℕ} (j : Fin (n - 1)) {k : ℕ} (hk : j.val + 1 = k)
    (hkn : k < n) : adjRightIdx j = ⟨k, hkn⟩ := by
  ext; simp [hk]

private lemma minAdjGap_three_bounds :
    (49 / 240 : ℝ) < minAdjGap 3 ∧ minAdjGap 3 < 81 / 208 := by
  let a : Fin 3 → ℝ | ⟨0, _⟩ => 1 / 4 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 6
  let b : Fin 3 → ℝ | ⟨0, _⟩ => 1 / 2 | ⟨1, _⟩ => 5 / 2 | ⟨2, _⟩ => 13 / 2
  have hroot : ∀ i : Fin 3, a i < Polynomial.genLaguerreZero 0 3 i ∧
      Polynomial.genLaguerreZero 0 3 i < b i := by
    refine genLaguerreZero_mem_Ioo_of_sign_change a b ?_ ?_ ?_
    · intro i; fin_cases i <;> simp only [a, b] <;> norm_num
    · intro j; fin_cases j <;>
        rw [adjLeftIdx_of_val _ rfl (by decide), adjRightIdx_of_val _ rfl (by decide)] <;>
        simp only [a, b] <;> norm_num
    · intro i; fin_cases i <;> simp only [a, b, eval_genLaguerre_zero_three] <;> norm_num
  have h0 : (1 / 4 : ℝ) < Polynomial.genLaguerreZero 0 3 ⟨0, by decide⟩ ∧
      Polynomial.genLaguerreZero 0 3 ⟨0, by decide⟩ < 1 / 2 := hroot ⟨0, by decide⟩
  have h1 : (2 : ℝ) < Polynomial.genLaguerreZero 0 3 ⟨1, by decide⟩ ∧
      Polynomial.genLaguerreZero 0 3 ⟨1, by decide⟩ < 5 / 2 := hroot ⟨1, by decide⟩
  have h2 : (6 : ℝ) < Polynomial.genLaguerreZero 0 3 ⟨2, by decide⟩ ∧
      Polynomial.genLaguerreZero 0 3 ⟨2, by decide⟩ < 13 / 2 := hroot ⟨2, by decide⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨j, hj⟩ := exists_minAdjGap_eq (by norm_num : 2 ≤ 3)
    rw [hj, adjGap_def]
    fin_cases j
    · rw [adjLeftIdx_of_val _ rfl (by decide), adjRightIdx_of_val _ rfl (by decide)]
      exact lt_adjGap_val_of_Ioo (by norm_num) (by norm_num) h0 h1 (by norm_num)
    · rw [adjLeftIdx_of_val _ rfl (by decide), adjRightIdx_of_val _ rfl (by decide)]
      exact lt_adjGap_val_of_Ioo (by norm_num) (by norm_num) h1 h2 (by norm_num)
  · refine (minAdjGap_le (by norm_num : 2 ≤ 3) 1).trans_lt ?_
    rw [adjGap_def, adjLeftIdx_of_val _ rfl (by decide), adjRightIdx_of_val _ rfl (by decide)]
    exact adjGap_val_lt_of_Ioo (by norm_num) (by norm_num) h1 h2 (by norm_num)

private lemma minAdjGap_four_bounds :
    (289 / 2736 : ℝ) < minAdjGap 4 ∧ minAdjGap 4 < 25 / 171 := by
  let a : Fin 4 → ℝ | ⟨0, _⟩ => 1 / 4 | ⟨1, _⟩ => 3 / 2 | ⟨2, _⟩ => 9 / 2 | ⟨3, _⟩ => 9
  let b : Fin 4 → ℝ | ⟨0, _⟩ => 1 / 2 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 19 / 4 | ⟨3, _⟩ => 19 / 2
  have hroot : ∀ i : Fin 4, a i < Polynomial.genLaguerreZero 0 4 i ∧
      Polynomial.genLaguerreZero 0 4 i < b i := by
    refine genLaguerreZero_mem_Ioo_of_sign_change a b ?_ ?_ ?_
    · intro i; fin_cases i <;> simp only [a, b] <;> norm_num
    · intro j; fin_cases j <;>
        rw [adjLeftIdx_of_val _ rfl (by decide), adjRightIdx_of_val _ rfl (by decide)] <;>
        simp only [a, b] <;> norm_num
    · intro i; fin_cases i <;> simp only [a, b, eval_genLaguerre_zero_four] <;> norm_num
  have h0 : (1 / 4 : ℝ) < Polynomial.genLaguerreZero 0 4 ⟨0, by decide⟩ ∧
      Polynomial.genLaguerreZero 0 4 ⟨0, by decide⟩ < 1 / 2 := hroot ⟨0, by decide⟩
  have h1 : (3 / 2 : ℝ) < Polynomial.genLaguerreZero 0 4 ⟨1, by decide⟩ ∧
      Polynomial.genLaguerreZero 0 4 ⟨1, by decide⟩ < 2 := hroot ⟨1, by decide⟩
  have h2 : (9 / 2 : ℝ) < Polynomial.genLaguerreZero 0 4 ⟨2, by decide⟩ ∧
      Polynomial.genLaguerreZero 0 4 ⟨2, by decide⟩ < 19 / 4 := hroot ⟨2, by decide⟩
  have h3 : (9 : ℝ) < Polynomial.genLaguerreZero 0 4 ⟨3, by decide⟩ ∧
      Polynomial.genLaguerreZero 0 4 ⟨3, by decide⟩ < 19 / 2 := hroot ⟨3, by decide⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨j, hj⟩ := exists_minAdjGap_eq (by norm_num : 2 ≤ 4)
    rw [hj, adjGap_def]
    fin_cases j
    · rw [adjLeftIdx_of_val _ rfl (by decide), adjRightIdx_of_val _ rfl (by decide)]
      exact lt_adjGap_val_of_Ioo (by norm_num) (by norm_num) h0 h1 (by norm_num)
    · rw [adjLeftIdx_of_val _ rfl (by decide), adjRightIdx_of_val _ rfl (by decide)]
      exact lt_adjGap_val_of_Ioo (by norm_num) (by norm_num) h1 h2 (by norm_num)
    · rw [adjLeftIdx_of_val _ rfl (by decide), adjRightIdx_of_val _ rfl (by decide)]
      exact lt_adjGap_val_of_Ioo (by norm_num) (by norm_num) h2 h3 (by norm_num)
  · refine (minAdjGap_le (by norm_num : 2 ≤ 4) 2).trans_lt ?_
    rw [adjGap_def, adjLeftIdx_of_val _ rfl (by decide), adjRightIdx_of_val _ rfl (by decide)]
    exact adjGap_val_lt_of_Ioo (by norm_num) (by norm_num) h2 h3 (by norm_num)

/-- Small-degree comparison: $\Delta_3 < \Delta_2$. -/
theorem minAdjGap_three_lt_two : minAdjGap 3 < minAdjGap 2 := by
  rw [minAdjGap_two]
  exact minAdjGap_three_bounds.2.trans (by norm_num)

/-- Small-degree comparison: $\Delta_4 < \Delta_3$. -/
theorem minAdjGap_four_lt_three : minAdjGap 4 < minAdjGap 3 :=
  minAdjGap_four_bounds.2.trans (lt_trans (by norm_num) minAdjGap_three_bounds.1)

/-- Small-degree comparison: $\Delta_5 < \Delta_4$. -/
theorem minAdjGap_five_lt_four : minAdjGap 5 < minAdjGap 4 := by
  let a : Fin 5 → ℝ
    | ⟨0, _⟩ => 1 / 5 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 7 / 2 | ⟨3, _⟩ => 7 | ⟨4, _⟩ => 12
  let b : Fin 5 → ℝ
    | ⟨0, _⟩ => 1 / 3 | ⟨1, _⟩ => 3 / 2 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 15 / 2 | ⟨4, _⟩ => 13
  have hroot : ∀ i : Fin 5, a i < Polynomial.genLaguerreZero 0 5 i ∧
      Polynomial.genLaguerreZero 0 5 i < b i := by
    refine genLaguerreZero_mem_Ioo_of_sign_change a b ?_ ?_ ?_
    · intro i; fin_cases i <;> simp only [a, b] <;> norm_num
    · intro j; fin_cases j <;>
        rw [adjLeftIdx_of_val _ rfl (by decide), adjRightIdx_of_val _ rfl (by decide)] <;>
        simp only [a, b] <;> norm_num
    · intro i; fin_cases i <;> simp only [a, b, eval_genLaguerre_zero_five] <;> norm_num
  have h3 : (7 : ℝ) < Polynomial.genLaguerreZero 0 5 ⟨3, by decide⟩ ∧
      Polynomial.genLaguerreZero 0 5 ⟨3, by decide⟩ < 15 / 2 := hroot ⟨3, by decide⟩
  have h4 : (12 : ℝ) < Polynomial.genLaguerreZero 0 5 ⟨4, by decide⟩ ∧
      Polynomial.genLaguerreZero 0 5 ⟨4, by decide⟩ < 13 := hroot ⟨4, by decide⟩
  have h5 : minAdjGap 5 < 9 / 91 := by
    refine (minAdjGap_le (by norm_num : 2 ≤ 5) 3).trans_lt ?_
    rw [adjGap_def, adjLeftIdx_of_val _ rfl (by decide), adjRightIdx_of_val _ rfl (by decide)]
    exact adjGap_val_lt_of_Ioo (by norm_num) (by norm_num) h3 h4 (by norm_num)
  exact h5.trans (lt_trans (by norm_num) minAdjGap_four_bounds.1)

/-- Strict monotonicity of the minimal adjacent relative zero gap:
$\Delta_{n+1} < \Delta_n$ for all $n \ge 2$. -/
theorem minAdjGap_succ_lt {n : ℕ} (hn : 2 ≤ n) : minAdjGap (n + 1) < minAdjGap n := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · exact minAdjGap_three_lt_two
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn3) with rfl | hn4
  · exact minAdjGap_four_lt_three
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn4) with rfl | hn5
  · exact minAdjGap_five_lt_four
  rw [minAdjGap_lt_iff_minLogLaguerreGap_lt (by omega) hn]
  exact minLogLaguerreGap_succ_lt_of_five_le' (Nat.succ_le_of_lt hn5)

/-- Strict monotonicity of the minimal logarithmic zero gap:
$\ell_{n+1} < \ell_n$ for all $n \ge 2$. -/
theorem minLogLaguerreGap_succ_lt {n : ℕ} (hn : 2 ≤ n) :
    minLogLaguerreGap (n + 1) < minLogLaguerreGap n :=
  (minAdjGap_lt_iff_minLogLaguerreGap_lt (by omega) hn).mp (minAdjGap_succ_lt hn)

end Papers.arxiv_2608_29143
