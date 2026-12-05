module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley, Chen Greif,
   "Classification of Double Saddle-Point Systems", arXiv:2605.14157 (v2),
   https://arxiv.org/abs/2605.14157. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14157.SpectralHelpers

/-!
# Reduced Block-Tridiagonal Matrices and Characteristic Cubics

Spectral properties of the reduced $3 \times 3$ matrices $R_{\mathcal{T}}^+, R_{\mathcal{T}}^-$
and root localization for the characteristic cubics $r(\lambda), s(\lambda), t(\lambda)$ of
Susanne Bradley and Chen Greif (`arXiv:2605.14157v2`, Section 4.3.3; Bradley & Greif 2022,
Corollary 2.1), verified under standard Lean axioms:

1. **Reduced $3 \times 3$ matrices and characteristic polynomials**: symmetry, Hermiticity, and
   exact characteristic polynomials `charpoly_tridiagReducedUpper` and
   `charpoly_tridiagReducedLower`.
2. **Interior cubic $r(\lambda)$ and `rPlusMin`**: factored evaluation, monicity, degree 3,
   definition and positivity/minimality API for $r^+_{\min}$, and three-real-root separation by
   $\mu_1^{\min}$ (`tridiagInteriorCubic_roots_structure`).
3. **Outer cubics $s(\lambda)$ and $t(\lambda)$**: three-real-root separation by
   $\max(\mu_1^{\max}, \mu_3^{\max})$ (`tridiagUpperCubic_roots_structure`,
   `tridiagLowerCubic_roots_structure`) and identification of $s^+_{\max}$
   (`eval_tridiagUpperCubic_maxEigenvalue`) and $t^-$ (`eval_tridiagLowerCubic_minEigenvalue`).

## References

- `bg_arxiv_R.tex` (`arXiv:2605.14157v2`), Section 4.3.3
  (`\label{eq:r}`, `\label{eq:s}`, `\label{eq:t}`, lines 1470–1495).
- Uses the repaired upper cubic `tridiagUpperCubic` fixing the `\label{eq:s}` coefficient typos;
  see `Papers/arxiv-2605.14157/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2605_14157

open Matrix Polynomial

/-! ### 1. Reduced $3 \times 3$ Matrices and Characteristic Polynomials -/

section ReducedMatrices

/-- Symmetry of $R_{\mathcal{T}}^+$. -/
theorem isSymm_tridiagReducedUpper (μ₁max μ₂min μ₃max σ₁max σ₂max : ℝ) :
    (tridiagReducedUpper μ₁max μ₂min μ₃max σ₁max σ₂max).IsSymm := by
  rw [tridiagReducedUpper_def]; ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Hermiticity of $R_{\mathcal{T}}^+$. -/
theorem isHermitian_tridiagReducedUpper (μ₁max μ₂min μ₃max σ₁max σ₂max : ℝ) :
    (tridiagReducedUpper μ₁max μ₂min μ₃max σ₁max σ₂max).IsHermitian :=
  isSymm_tridiagReducedUpper μ₁max μ₂min μ₃max σ₁max σ₂max

/-- Symmetry of $R_{\mathcal{T}}^-$. -/
theorem isSymm_tridiagReducedLower (μ₁min μ₂max μ₃min σ₁max σ₂max : ℝ) :
    (tridiagReducedLower μ₁min μ₂max μ₃min σ₁max σ₂max).IsSymm := by
  rw [tridiagReducedLower_def]; ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Hermiticity of $R_{\mathcal{T}}^-$. -/
theorem isHermitian_tridiagReducedLower (μ₁min μ₂max μ₃min σ₁max σ₂max : ℝ) :
    (tridiagReducedLower μ₁min μ₂max μ₃min σ₁max σ₂max).IsHermitian :=
  isSymm_tridiagReducedLower μ₁min μ₂max μ₃min σ₁max σ₂max

/-- Characteristic polynomial identity $\det(\lambda I - R_{\mathcal{T}}^+) = s(\lambda)$,
matching the repaired cubic `tridiagUpperCubic`. -/
theorem charpoly_tridiagReducedUpper (μ₁max μ₂min μ₃max σ₁max σ₂max : ℝ) :
    (tridiagReducedUpper μ₁max μ₂min μ₃max σ₁max σ₂max).charpoly =
      tridiagUpperCubic μ₁max μ₂min μ₃max σ₁max σ₂max := by
  apply Polynomial.funext; intro x
  rw [Matrix.eval_charpoly, tridiagReducedUpper_def, tridiagUpperCubic_def, Matrix.det_fin_three]
  simp only [Matrix.scalar_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, diagonal_apply, eval_add, eval_mul, eval_pow,
    eval_X, eval_C]
  norm_num; ring

/-- Characteristic polynomial identity $\det(\lambda I - R_{\mathcal{T}}^-) = t(\lambda)$. -/
theorem charpoly_tridiagReducedLower (μ₁min μ₂max μ₃min σ₁max σ₂max : ℝ) :
    (tridiagReducedLower μ₁min μ₂max μ₃min σ₁max σ₂max).charpoly =
      tridiagLowerCubic μ₁min μ₂max μ₃min σ₁max σ₂max := by
  apply Polynomial.funext; intro x
  rw [Matrix.eval_charpoly, tridiagReducedLower_def, tridiagLowerCubic_def, Matrix.det_fin_three]
  simp only [Matrix.scalar_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, diagonal_apply, eval_add, eval_mul, eval_pow,
    eval_X, eval_C]
  norm_num; ring

end ReducedMatrices

/-! ### 2. Root Structure of $r(\lambda)$, $s(\lambda)$, and $t(\lambda)$ -/

section CubicRoots

private lemma tridiagInteriorCubic_eq_standard (μ₁min μ₂max σ₁max σ₂min : ℝ) :
    tridiagInteriorCubic μ₁min μ₂max σ₁max σ₂min =
      X ^ 3 + C (μ₂max - μ₁min) * X ^ 2 +
        C (-(μ₁min * μ₂max + σ₁max ^ 2 + σ₂min ^ 2)) * X + C (μ₁min * σ₂min ^ 2) := by
  rw [tridiagInteriorCubic_def, C_neg, neg_mul, sub_eq_add_neg]

/-- Factored form of $r(\lambda)$ showing its behavior at $0$ and $\mu_1^{\min}$. -/
theorem eval_tridiagInteriorCubic_eq (μ₁min μ₂max σ₁max σ₂min x : ℝ) :
    (tridiagInteriorCubic μ₁min μ₂max σ₁max σ₂min).eval x =
      (x - μ₁min) * (x * (x + μ₂max) - σ₂min ^ 2) - σ₁max ^ 2 * x := by
  rw [tridiagInteriorCubic_def]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  ring

@[simp]
theorem eval_tridiagInteriorCubic_zero (μ₁min μ₂max σ₁max σ₂min : ℝ) :
    (tridiagInteriorCubic μ₁min μ₂max σ₁max σ₂min).eval 0 = μ₁min * σ₂min ^ 2 := by
  rw [eval_tridiagInteriorCubic_eq]; ring

@[simp]
theorem eval_tridiagInteriorCubic_left (μ₁min μ₂max σ₁max σ₂min : ℝ) :
    (tridiagInteriorCubic μ₁min μ₂max σ₁max σ₂min).eval μ₁min = -(μ₁min * σ₁max ^ 2) := by
  rw [eval_tridiagInteriorCubic_eq]; ring

theorem tridiagInteriorCubic_monic (μ₁min μ₂max σ₁max σ₂min : ℝ) :
    (tridiagInteriorCubic μ₁min μ₂max σ₁max σ₂min).Monic := by
  rw [tridiagInteriorCubic_eq_standard]
  exact (cubic_monic_and_natDegree _ _ _).1

theorem tridiagInteriorCubic_natDegree (μ₁min μ₂max σ₁max σ₂min : ℝ) :
    (tridiagInteriorCubic μ₁min μ₂max σ₁max σ₂min).natDegree = 3 := by
  rw [tridiagInteriorCubic_eq_standard]
  exact (cubic_monic_and_natDegree _ _ _).2

/-- Smaller positive root $r^+_{\min}$ of the interior cubic $r(\lambda)$
(Equation `\label{eq:r}`). -/
noncomputable def rPlusMin (μ₁min μ₂max σ₁max σ₂min : ℝ) : ℝ :=
  sInf {x : ℝ | 0 < x ∧ (tridiagInteriorCubic μ₁min μ₂max σ₁max σ₂min).eval x = 0}

theorem rPlusMin_def (μ₁min μ₂max σ₁max σ₂min : ℝ) :
    rPlusMin μ₁min μ₂max σ₁max σ₂min =
      sInf {x : ℝ | 0 < x ∧ (tridiagInteriorCubic μ₁min μ₂max σ₁max σ₂min).eval x = 0} := by
  rfl

private lemma rPlusMin_mem_set {μ₁min μ₂max σ₁max σ₂min : ℝ} (hμ₁ : 0 < μ₁min)
    (hσ₂ : 0 < σ₂min) :
    rPlusMin μ₁min μ₂max σ₁max σ₂min ∈
      {x : ℝ | 0 < x ∧ (tridiagInteriorCubic μ₁min μ₂max σ₁max σ₂min).eval x = 0} := by
  classical
  set r := tridiagInteriorCubic μ₁min μ₂max σ₁max σ₂min
  have hr0 : 0 < r.eval 0 := by rw [eval_tridiagInteriorCubic_zero]; positivity
  have hr1 : r.eval μ₁min ≤ 0 := by
    rw [eval_tridiagInteriorCubic_left]; exact neg_nonpos.mpr (mul_nonneg hμ₁.le (sq_nonneg _))
  obtain ⟨c, hcIcc, hc0⟩ :=
    polynomial_exists_root_Icc_of_mul_nonpos r hμ₁.le (mul_nonpos_of_nonneg_of_nonpos hr0.le hr1)
  have hc_pos : 0 < c := lt_of_le_of_ne hcIcc.1 (fun h0 ↦ by rw [← h0] at hc0; linarith)
  have hr_ne : r ≠ 0 := (tridiagInteriorCubic_monic _ _ _ _).ne_zero
  let S : Finset ℝ := r.roots.toFinset.filter (0 < ·)
  have hmem_S : ∀ x, x ∈ S ↔ x ∈ {x : ℝ | 0 < x ∧ r.eval x = 0} := fun x ↦ by
    simp only [S, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hr_ne,
      Polynomial.IsRoot.def, Set.mem_ofPred_eq]
    exact and_comm
  have hSne : S.Nonempty := ⟨c, (hmem_S c).mpr ⟨hc_pos, hc0⟩⟩
  have hleast : IsLeast {x : ℝ | 0 < x ∧ r.eval x = 0} (S.min' hSne) :=
    ⟨(hmem_S _).mp (Finset.min'_mem S hSne), fun y hy ↦ Finset.min'_le S y ((hmem_S y).mpr hy)⟩
  rw [rPlusMin_def, hleast.csInf_eq]; exact hleast.1

theorem rPlusMin_pos {μ₁min μ₂max σ₁max σ₂min : ℝ} (hμ₁ : 0 < μ₁min) (hσ₂ : 0 < σ₂min) :
    0 < rPlusMin μ₁min μ₂max σ₁max σ₂min :=
  (rPlusMin_mem_set hμ₁ hσ₂).1

theorem eval_tridiagInteriorCubic_rPlusMin {μ₁min μ₂max σ₁max σ₂min : ℝ} (hμ₁ : 0 < μ₁min)
    (hσ₂ : 0 < σ₂min) :
    (tridiagInteriorCubic μ₁min μ₂max σ₁max σ₂min).eval (rPlusMin μ₁min μ₂max σ₁max σ₂min) = 0 :=
  (rPlusMin_mem_set hμ₁ hσ₂).2

theorem rPlusMin_le {μ₁min μ₂max σ₁max σ₂min : ℝ} (hμ₁ : 0 < μ₁min) (hσ₂ : 0 < σ₂min) :
    rPlusMin μ₁min μ₂max σ₁max σ₂min ≤ μ₁min := by
  set r := tridiagInteriorCubic μ₁min μ₂max σ₁max σ₂min
  have hr0 : 0 < r.eval 0 := by rw [eval_tridiagInteriorCubic_zero]; positivity
  have hr1 : r.eval μ₁min ≤ 0 := by
    rw [eval_tridiagInteriorCubic_left]; exact neg_nonpos.mpr (mul_nonneg hμ₁.le (sq_nonneg _))
  obtain ⟨c, hcIcc, hc0⟩ :=
    polynomial_exists_root_Icc_of_mul_nonpos r hμ₁.le (mul_nonpos_of_nonneg_of_nonpos hr0.le hr1)
  have hc_pos : 0 < c := lt_of_le_of_ne hcIcc.1 (fun h0 ↦ by rw [← h0] at hc0; linarith)
  have hle : rPlusMin μ₁min μ₂max σ₁max σ₂min ≤ c := by
    rw [rPlusMin_def]; exact csInf_le ⟨0, fun _ hx ↦ hx.1.le⟩ ⟨hc_pos, hc0⟩
  exact hle.trans hcIcc.2

theorem tridiagInteriorCubic_eval_pos_of_lt_rPlusMin {μ₁min μ₂max σ₁max σ₂min : ℝ}
    (hμ₁ : 0 < μ₁min) (hσ₂ : 0 < σ₂min) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (rPlusMin μ₁min μ₂max σ₁max σ₂min)) :
    0 < (tridiagInteriorCubic μ₁min μ₂max σ₁max σ₂min).eval x := by
  by_contra hle; push Not at hle
  set r := tridiagInteriorCubic μ₁min μ₂max σ₁max σ₂min
  have hr0 : 0 < r.eval 0 := by rw [eval_tridiagInteriorCubic_zero]; positivity
  obtain ⟨c, hcIcc, hc0⟩ :=
    polynomial_exists_root_Icc_of_mul_nonpos r hx.1.le (mul_nonpos_of_nonneg_of_nonpos hr0.le hle)
  have hc_pos : 0 < c := lt_of_le_of_ne hcIcc.1 (fun h0 ↦ by rw [← h0] at hc0; linarith)
  have hinf : rPlusMin μ₁min μ₂max σ₁max σ₂min ≤ c := by
    rw [rPlusMin_def]; exact csInf_le ⟨0, fun _ hz ↦ hz.1.le⟩ ⟨hc_pos, hc0⟩
  linarith [hx.2, hcIcc.2]

theorem rPlusMin_le_of_eval_nonpos {μ₁min μ₂max σ₁max σ₂min x : ℝ} (hμ₁ : 0 < μ₁min)
    (hσ₂ : 0 < σ₂min) (hx_pos : 0 < x)
    (hx_eval : (tridiagInteriorCubic μ₁min μ₂max σ₁max σ₂min).eval x ≤ 0) :
    rPlusMin μ₁min μ₂max σ₁max σ₂min ≤ x := by
  by_contra hlt; push Not at hlt
  linarith [tridiagInteriorCubic_eval_pos_of_lt_rPlusMin hμ₁ hσ₂ ⟨hx_pos, hlt⟩]

/-- Root structure of $r(\lambda)$ (Bradley & Greif 2022, Corollary 2.1): one strictly negative
real root and two strictly positive real roots separated by $\mu_1^{\min}$. -/
theorem tridiagInteriorCubic_roots_structure {μ₁min μ₂max σ₁max σ₂min : ℝ}
    (hμ₁ : 0 < μ₁min) (hσ₁ : 0 < σ₁max) (hσ₂ : 0 < σ₂min) :
    let r := tridiagInteriorCubic μ₁min μ₂max σ₁max σ₂min
    let r₂ := rPlusMin μ₁min μ₂max σ₁max σ₂min
    ∃ r₁ r₃ : ℝ, r₁ < 0 ∧ 0 < r₂ ∧ r₂ < μ₁min ∧ μ₁min < r₃ ∧
      r.eval r₁ = 0 ∧ r.eval r₂ = 0 ∧ r.eval r₃ = 0 ∧
      r.roots = {r₁, r₂, r₃} ∧ r.roots.countP (· < 0) = 1 ∧ r.roots.countP (0 < ·) = 2 := by
  dsimp only
  set r := tridiagInteriorCubic μ₁min μ₂max σ₁max σ₂min
  set r₂ := rPlusMin μ₁min μ₂max σ₁max σ₂min
  have hr0 : 0 < r.eval 0 := by rw [eval_tridiagInteriorCubic_zero]; positivity
  have hr1 : r.eval μ₁min < 0 := by
    rw [eval_tridiagInteriorCubic_left]; exact neg_lt_zero.mpr (mul_pos hμ₁ (sq_pos_of_pos hσ₁))
  have hr₂_pos : 0 < r₂ := rPlusMin_pos hμ₁ hσ₂
  have hr₂_eval : r.eval r₂ = 0 := eval_tridiagInteriorCubic_rPlusMin hμ₁ hσ₂
  have hr₂_lt : r₂ < μ₁min :=
    lt_of_le_of_ne (rPlusMin_le hμ₁ hσ₂) (fun heq ↦ by rw [heq] at hr₂_eval; linarith)
  have hreval : ∀ x : ℝ, r.eval x = x ^ 3 + (μ₂max - μ₁min) * x ^ 2 +
      (-(μ₁min * μ₂max + σ₁max ^ 2 + σ₂min ^ 2)) * x + μ₁min * σ₂min ^ 2 := fun x ↦ by
    dsimp [r]; rw [tridiagInteriorCubic_def]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring
  obtain ⟨hμM, hr_posM, r₁, hr₁_neg, hr₁_eval⟩ :=
    cubic_large_bounds r _ _ _ μ₁min hreval hμ₁.le hr0
  obtain ⟨r₃, hr₃_Icc, hr₃_eval⟩ := polynomial_exists_root_Icc_of_mul_nonpos r hμM
    (mul_nonpos_of_nonpos_of_nonneg hr1.le hr_posM.le)
  have hr₃_gt : μ₁min < r₃ :=
    lt_of_le_of_ne hr₃_Icc.1 (fun h0 ↦ by rw [← h0] at hr₃_eval; linarith)
  obtain ⟨hroots, hcn, hcp⟩ := cubic_roots_countP_of_three_roots
    (tridiagInteriorCubic_natDegree _ _ _ _) (tridiagInteriorCubic_monic _ _ _ _).ne_zero
    hr₁_neg hr₂_pos (hr₂_lt.trans hr₃_gt) hr₁_eval hr₂_eval hr₃_eval
  exact ⟨r₁, r₃, hr₁_neg, hr₂_pos, hr₂_lt, hr₃_gt, hr₁_eval, hr₂_eval, hr₃_eval, hroots, hcn, hcp⟩

theorem eval_tridiagUpperCubic_eq (μ₁max μ₂min μ₃max σ₁max σ₂max x : ℝ) :
    (tridiagUpperCubic μ₁max μ₂min μ₃max σ₁max σ₂max).eval x =
      (x - μ₁max) * ((x + μ₂min) * (x - μ₃max) - σ₂max ^ 2) - σ₁max ^ 2 * (x - μ₃max) := by
  rw [tridiagUpperCubic_def]; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]; ring

@[simp]
theorem eval_tridiagUpperCubic_zero (μ₁max μ₂min μ₃max σ₁max σ₂max : ℝ) :
    (tridiagUpperCubic μ₁max μ₂min μ₃max σ₁max σ₂max).eval 0 =
      μ₁max * μ₂min * μ₃max + μ₁max * σ₂max ^ 2 + σ₁max ^ 2 * μ₃max := by
  rw [eval_tridiagUpperCubic_eq]; ring

theorem eval_tridiagUpperCubic_max_le (μ₁max μ₂min μ₃max σ₁max σ₂max : ℝ) :
    (tridiagUpperCubic μ₁max μ₂min μ₃max σ₁max σ₂max).eval (max μ₁max μ₃max) ≤ 0 := by
  rw [eval_tridiagUpperCubic_eq]
  rcases le_total μ₁max μ₃max with h | h
  · rw [max_eq_right h, sub_self, mul_zero, mul_zero]; nlinarith [sq_nonneg σ₂max]
  · rw [max_eq_left h, sub_self, zero_mul, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg (sq_nonneg σ₁max) (sub_nonneg.mpr h))

theorem tridiagUpperCubic_monic (μ₁max μ₂min μ₃max σ₁max σ₂max : ℝ) :
    (tridiagUpperCubic μ₁max μ₂min μ₃max σ₁max σ₂max).Monic := by
  rw [tridiagUpperCubic_def]
  exact (cubic_monic_and_natDegree _ _ _).1

theorem tridiagUpperCubic_natDegree (μ₁max μ₂min μ₃max σ₁max σ₂max : ℝ) :
    (tridiagUpperCubic μ₁max μ₂min μ₃max σ₁max σ₂max).natDegree = 3 := by
  rw [tridiagUpperCubic_def]
  exact (cubic_monic_and_natDegree _ _ _).2

theorem tridiagLowerCubic_eq_tridiagUpperCubic (μ₁min μ₂max μ₃min σ₁max σ₂max : ℝ) :
    tridiagLowerCubic μ₁min μ₂max μ₃min σ₁max σ₂max =
      tridiagUpperCubic μ₁min μ₂max μ₃min σ₁max σ₂max := by
  rw [tridiagLowerCubic_def, tridiagUpperCubic_def]

/-- Root structure of $s(\lambda)$ (Bradley & Greif 2022, Corollary 2.1): one strictly negative
real root and two strictly positive real roots separated by $\max(\mu_1^{\max}, \mu_3^{\max})$. -/
theorem tridiagUpperCubic_roots_structure {μ₁max μ₂min μ₃max σ₁max σ₂max : ℝ}
    (hμ₁ : 0 < μ₁max) (hμ₂ : 0 ≤ μ₂min) (hμ₃ : 0 ≤ μ₃max) (hσ₁ : 0 < σ₁max) (hσ₂ : 0 < σ₂max) :
    let s := tridiagUpperCubic μ₁max μ₂min μ₃max σ₁max σ₂max
    ∃ s₁ s₂ s₃ : ℝ, s₁ < 0 ∧ 0 < s₂ ∧ s₂ ≤ max μ₁max μ₃max ∧ max μ₁max μ₃max < s₃ ∧
      s.eval s₁ = 0 ∧ s.eval s₂ = 0 ∧ s.eval s₃ = 0 ∧
      s.roots = {s₁, s₂, s₃} ∧ s.roots.countP (· < 0) = 1 ∧ s.roots.countP (0 < ·) = 2 := by
  dsimp only
  set s := tridiagUpperCubic μ₁max μ₂min μ₃max σ₁max σ₂max
  have hs0 : 0 < s.eval 0 := by
    rw [eval_tridiagUpperCubic_zero]
    have h1 : 0 < μ₁max * σ₂max ^ 2 := mul_pos hμ₁ (sq_pos_of_pos hσ₂)
    have h2 : 0 ≤ μ₁max * μ₂min * μ₃max := mul_nonneg (mul_nonneg hμ₁.le hμ₂) hμ₃
    have h3 : 0 ≤ σ₁max ^ 2 * μ₃max := mul_nonneg (sq_nonneg σ₁max) hμ₃
    linarith
  set m := max μ₁max μ₃max
  have hm_pos : 0 < m := lt_of_lt_of_le hμ₁ (le_max_left _ _)
  have hseval : ∀ x : ℝ, s.eval x = x ^ 3 + (μ₂min - μ₁max - μ₃max) * x ^ 2 +
      (μ₁max * μ₃max - μ₁max * μ₂min - μ₂min * μ₃max - σ₁max ^ 2 - σ₂max ^ 2) * x +
      (μ₁max * μ₂min * μ₃max + μ₁max * σ₂max ^ 2 + σ₁max ^ 2 * μ₃max) := fun x ↦ by
    dsimp [s]; rw [tridiagUpperCubic_def]
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  set M := 1 + |μ₂min - μ₁max - μ₃max| +
    |μ₁max * μ₃max - μ₁max * μ₂min - μ₂min * μ₃max - σ₁max ^ 2 - σ₂max ^ 2| +
    |μ₁max * μ₂min * μ₃max + μ₁max * σ₂max ^ 2 + σ₁max ^ 2 * μ₃max| + m
  obtain ⟨hm_le_M, hs_posM, s₁, hs₁_neg, hs₁_eval⟩ :=
    cubic_large_bounds s _ _ _ m hseval hm_pos.le hs0
  have hroots_of : ∀ {s₂ s₃ : ℝ}, 0 < s₂ → s₂ ≤ m → m < s₃ →
      s.eval s₂ = 0 → s.eval s₃ = 0 →
      ∃ u₁ u₂ u₃ : ℝ, u₁ < 0 ∧ 0 < u₂ ∧ u₂ ≤ m ∧ m < u₃ ∧
        s.eval u₁ = 0 ∧ s.eval u₂ = 0 ∧ s.eval u₃ = 0 ∧
        s.roots = {u₁, u₂, u₃} ∧ s.roots.countP (· < 0) = 1 ∧ s.roots.countP (0 < ·) = 2 := by
    intro s₂ s₃ hs₂_pos hs₂_le hs₃_gt hs₂_eval hs₃_eval
    obtain ⟨hroots, hcn, hcp⟩ := cubic_roots_countP_of_three_roots
      (tridiagUpperCubic_natDegree _ _ _ _ _) (tridiagUpperCubic_monic _ _ _ _ _).ne_zero
      hs₁_neg hs₂_pos (hs₂_le.trans_lt hs₃_gt) hs₁_eval hs₂_eval hs₃_eval
    exact ⟨s₁, s₂, s₃, hs₁_neg, hs₂_pos, hs₂_le, hs₃_gt, hs₁_eval, hs₂_eval, hs₃_eval,
      hroots, hcn, hcp⟩
  by_cases hne : μ₁max = μ₃max
  · subst hne
    have hfac : ∀ x : ℝ, s.eval x =
        (x - μ₁max) * ((x - μ₁max) * (x + μ₂min) - (σ₁max ^ 2 + σ₂max ^ 2)) := fun x ↦ by
      rw [eval_tridiagUpperCubic_eq]; ring
    set q : ℝ[X] := (X - C μ₁max) * (X + C μ₂min) - C (σ₁max ^ 2 + σ₂max ^ 2)
    have hq_eq : ∀ x : ℝ, q.eval x = (x - μ₁max) * (x + μ₂min) - (σ₁max ^ 2 + σ₂max ^ 2) :=
      fun x ↦ by simp [q]
    have hq_m : q.eval μ₁max < 0 := by
      rw [hq_eq, sub_self, zero_mul, zero_sub]
      exact neg_lt_zero.mpr (add_pos (sq_pos_of_pos hσ₁) (sq_pos_of_pos hσ₂))
    have hq_M : 0 < q.eval M := by
      have hlt : μ₁max < M := by
        have := abs_nonneg (μ₂min - μ₁max - μ₁max)
        have := abs_nonneg (μ₁max * μ₁max - μ₁max * μ₂min - μ₂min * μ₁max - σ₁max ^ 2 - σ₂max ^ 2)
        have := abs_nonneg (μ₁max * μ₂min * μ₁max + μ₁max * σ₂max ^ 2 + σ₁max ^ 2 * μ₁max)
        dsimp [M, m]; linarith [le_max_left μ₁max μ₁max]
      rw [hfac M, ← hq_eq M] at hs_posM
      exact pos_of_mul_pos_right hs_posM (sub_nonneg.mpr hlt.le)
    obtain ⟨s₃, hs₃_Icc, hs₃_q⟩ := polynomial_exists_root_Icc_of_mul_nonpos q
      ((le_max_left μ₁max μ₁max).trans hm_le_M) (mul_nonpos_of_nonpos_of_nonneg hq_m.le hq_M.le)
    have hs₃_gt : m < s₃ := by
      rw [show m = μ₁max from max_self μ₁max]
      exact lt_of_le_of_ne hs₃_Icc.1 (fun h0 ↦ by rw [← h0] at hs₃_q; linarith)
    exact hroots_of hμ₁ (by simp [m]) hs₃_gt (by rw [hfac, sub_self, zero_mul])
      (by rw [hfac, ← hq_eq, hs₃_q, mul_zero])
  · have hsm : s.eval m < 0 := by
      dsimp [m]; rw [eval_tridiagUpperCubic_eq]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [max_eq_right hlt.le, sub_self, mul_zero, mul_zero]
        nlinarith [sq_pos_of_pos hσ₂, sub_pos.mpr hlt]
      · rw [max_eq_left hgt.le, sub_self, zero_mul, zero_sub]
        exact neg_lt_zero.mpr (mul_pos (sq_pos_of_pos hσ₁) (sub_pos.mpr hgt))
    obtain ⟨s₂, hs₂_Icc, hs₂_eval⟩ := polynomial_exists_root_Icc_of_mul_nonpos s
      hm_pos.le (mul_nonpos_of_nonneg_of_nonpos hs0.le hsm.le)
    have hs₂_pos : 0 < s₂ :=
      lt_of_le_of_ne hs₂_Icc.1 (fun h0 ↦ by rw [← h0] at hs₂_eval; linarith)
    obtain ⟨s₃, hs₃_Icc, hs₃_eval⟩ := polynomial_exists_root_Icc_of_mul_nonpos s
      hm_le_M (mul_nonpos_of_nonpos_of_nonneg hsm.le hs_posM.le)
    have hs₃_gt : m < s₃ := lt_of_le_of_ne hs₃_Icc.1 (fun h0 ↦ by rw [← h0] at hs₃_eval; linarith)
    exact hroots_of hs₂_pos hs₂_Icc.2 hs₃_gt hs₂_eval hs₃_eval

/-- Root structure of $t(\lambda)$ (Bradley & Greif 2022, Corollary 2.1): one strictly negative
real root and two strictly positive real roots separated by $\max(\mu_1^{\min}, \mu_3^{\min})$. -/
theorem tridiagLowerCubic_roots_structure {μ₁min μ₂max μ₃min σ₁max σ₂max : ℝ}
    (hμ₁ : 0 < μ₁min) (hμ₂ : 0 ≤ μ₂max) (hμ₃ : 0 ≤ μ₃min) (hσ₁ : 0 < σ₁max) (hσ₂ : 0 < σ₂max) :
    let t := tridiagLowerCubic μ₁min μ₂max μ₃min σ₁max σ₂max
    ∃ t₁ t₂ t₃ : ℝ, t₁ < 0 ∧ 0 < t₂ ∧ t₂ ≤ max μ₁min μ₃min ∧ max μ₁min μ₃min < t₃ ∧
      t.eval t₁ = 0 ∧ t.eval t₂ = 0 ∧ t.eval t₃ = 0 ∧
      t.roots = {t₁, t₂, t₃} ∧ t.roots.countP (· < 0) = 1 ∧ t.roots.countP (0 < ·) = 2 := by
  rw [tridiagLowerCubic_eq_tridiagUpperCubic]
  exact tridiagUpperCubic_roots_structure hμ₁ hμ₂ hμ₃ hσ₁ hσ₂

/-- The largest eigenvalue of $R_{\mathcal{T}}^+$ is the larger positive root $s^+_{\max}$ of
$s(\lambda)$. -/
theorem eval_tridiagUpperCubic_maxEigenvalue {μ₁max μ₂min μ₃max σ₁max σ₂max : ℝ}
    (hμ₁ : 0 < μ₁max) (hμ₂ : 0 ≤ μ₂min) (hμ₃ : 0 ≤ μ₃max) (hσ₁ : 0 < σ₁max) (hσ₂ : 0 < σ₂max)
    (hRTPlus : (tridiagReducedUpper μ₁max μ₂min μ₃max σ₁max σ₂max).IsHermitian :=
      isHermitian_tridiagReducedUpper _ _ _ _ _) :
    (tridiagUpperCubic μ₁max μ₂min μ₃max σ₁max σ₂max).eval hRTPlus.maxEigenvalue = 0 ∧
      max μ₁max μ₃max < hRTPlus.maxEigenvalue := by
  obtain ⟨s₁, s₂, s₃, hs₁, hs₂, hs₂_le, hs₃_gt, _, _, hs₃_e, hroots, _, _⟩ :=
    tridiagUpperCubic_roots_structure hμ₁ hμ₂ hμ₃ hσ₁ hσ₂
  have hchar : (tridiagUpperCubic μ₁max μ₂min μ₃max σ₁max σ₂max).roots =
      Multiset.map hRTPlus.eigenvalues Finset.univ.val := by
    rw [← charpoly_tridiagReducedUpper]
    simpa [RCLike.ofReal_real_eq_id, Function.comp_def] using
      hRTPlus.roots_charpoly_eq_eigenvalues
  obtain ⟨k₃, hk₃⟩ : ∃ k : Fin 3, hRTPlus.eigenvalues k = s₃ := by
    have hmem : s₃ ∈ (tridiagUpperCubic μ₁max μ₂min μ₃max σ₁max σ₂max).roots := by
      rw [hroots]; simp
    rw [hchar, Multiset.mem_map] at hmem; obtain ⟨k, _, hk⟩ := hmem; exact ⟨k, hk⟩
  obtain ⟨kmax, hkmax⟩ := hRTPlus.isGreatest_range_eigenvalues_maxEigenvalue.1
  have hmem_max : hRTPlus.maxEigenvalue ∈
      (tridiagUpperCubic μ₁max μ₂min μ₃max σ₁max σ₂max).roots := by
    rw [hchar, Multiset.mem_map]; exact ⟨kmax, Finset.mem_univ kmax, hkmax⟩
  have hmax_le : hRTPlus.maxEigenvalue ≤ s₃ := by
    rw [hroots, Multiset.insert_eq_cons, Multiset.insert_eq_cons] at hmem_max
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hmem_max
    rcases hmem_max with h | h | h <;> linarith [hs₁, hs₂, hs₂_le, hs₃_gt]
  rw [le_antisymm hmax_le (hk₃ ▸ hRTPlus.eigenvalues_le_maxEigenvalue k₃)]
  exact ⟨hs₃_e, hs₃_gt⟩

/-- The smallest eigenvalue of $R_{\mathcal{T}}^-$ is the unique negative root $t^-$ of
$t(\lambda)$. -/
theorem eval_tridiagLowerCubic_minEigenvalue {μ₁min μ₂max μ₃min σ₁max σ₂max : ℝ}
    (hμ₁ : 0 < μ₁min) (hμ₂ : 0 ≤ μ₂max) (hμ₃ : 0 ≤ μ₃min) (hσ₁ : 0 < σ₁max) (hσ₂ : 0 < σ₂max)
    (hRTMinus : (tridiagReducedLower μ₁min μ₂max μ₃min σ₁max σ₂max).IsHermitian :=
      isHermitian_tridiagReducedLower _ _ _ _ _) :
    (tridiagLowerCubic μ₁min μ₂max μ₃min σ₁max σ₂max).eval hRTMinus.minEigenvalue = 0 ∧
      hRTMinus.minEigenvalue < 0 := by
  obtain ⟨t₁, t₂, t₃, ht₁, ht₂, ht₂_le, ht₃_gt, ht₁_e, _, _, hroots, _, _⟩ :=
    tridiagLowerCubic_roots_structure hμ₁ hμ₂ hμ₃ hσ₁ hσ₂
  have hchar : (tridiagLowerCubic μ₁min μ₂max μ₃min σ₁max σ₂max).roots =
      Multiset.map hRTMinus.eigenvalues Finset.univ.val := by
    rw [← charpoly_tridiagReducedLower]
    simpa [RCLike.ofReal_real_eq_id, Function.comp_def] using
      hRTMinus.roots_charpoly_eq_eigenvalues
  obtain ⟨k₁, hk₁⟩ : ∃ k : Fin 3, hRTMinus.eigenvalues k = t₁ := by
    have hmem : t₁ ∈ (tridiagLowerCubic μ₁min μ₂max μ₃min σ₁max σ₂max).roots := by
      rw [hroots]; simp
    rw [hchar, Multiset.mem_map] at hmem; obtain ⟨k, _, hk⟩ := hmem; exact ⟨k, hk⟩
  obtain ⟨kmin, hkmin⟩ := hRTMinus.isLeast_range_eigenvalues_minEigenvalue.1
  have hmem_min : hRTMinus.minEigenvalue ∈
      (tridiagLowerCubic μ₁min μ₂max μ₃min σ₁max σ₂max).roots := by
    rw [hchar, Multiset.mem_map]; exact ⟨kmin, Finset.mem_univ kmin, hkmin⟩
  have hmin_ge : t₁ ≤ hRTMinus.minEigenvalue := by
    rw [hroots, Multiset.insert_eq_cons, Multiset.insert_eq_cons] at hmem_min
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hmem_min
    rcases hmem_min with h | h | h <;> linarith [ht₁, ht₂, ht₂_le, ht₃_gt]
  rw [le_antisymm (hk₁ ▸ hRTMinus.minEigenvalue_le_eigenvalues k₁) hmin_ge]
  exact ⟨ht₁_e, ht₁⟩

end CubicRoots

end Papers.arxiv_2605_14157
