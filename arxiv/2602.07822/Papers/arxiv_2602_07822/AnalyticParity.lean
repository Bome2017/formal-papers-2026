module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kruchinin, Vladimir Kruchinin, "A
   Family of Generating Functions for Reciprocal Binomial Coefficients and Its Applications",
   arXiv:2602.07822, https://arxiv.org/abs/2602.07822. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07822.AnalyticIntegral
public import Papers.arxiv_2602_07822.ParityFamily

/-!
# Analytic Convergence of Parity Modifications $A_1..A_4$ and $I_1..K_4$

Formalization of Section 3.4.3 (lines 599--615) of Dmitry Kruchinin and Vladimir Kruchinin, *"A
Family of Generating Functions for Reciprocal Binomial Coefficients and Its Applications"*
(`arXiv:2602.07822`, `ReciprecalBinomial_26_AAM_v3_engl.tex`).

## Main declarations

- **Real analytic parity functions**: `Papers.arxiv_2602_07822.genFunA₁Real`,
  `genFunA₁Real_def`, `Papers.arxiv_2602_07822.genFunA₂Real`, `genFunA₂Real_def`,
  `Papers.arxiv_2602_07822.genFunA₃Real`, `genFunA₃Real_def`,
  `Papers.arxiv_2602_07822.genFunA₄Real`, `genFunA₄Real_def`,
  `parity_domain_row_equiv`.
- **Analytic summability & `HasSum` for $A_1..A_4$**:
  `genFunA₁_real_summable`..`genFunA₄_real_summable`,
  `genFunA₁_real_hasSum`..`genFunA₄_real_hasSum`.
- **Analytic summability for $I_1..K_4$**:
  `genFunI_parity_real_summable`, `genFunJ_parity_real_summable`,
  `genFunK_parity_real_summable`.

## Source correspondence & errata

- Section 3.4.3 (lines 599--615): `genFunA₁Real`..`genFunK_parity_real_summable`.
- Source discrepancies: none in Section 3.4.3.
-/

public section

open Filter
open scoped Real

namespace Papers.arxiv_2602_07822

/-! ### Section 3.4.3: Parity Modifications `A₁..A₄` and `I₁..K₄` -/

section AnalyticParity

/-- Real analytic even-row generating function $A_1(x, y) = \frac{A(\sqrt{x}, y) +
A(-\sqrt{x}, y)}{2}$ on $0 \le x < 1$. -/
noncomputable def genFunA₁Real (x y : ℝ) : ℝ :=
  (genFunAReal (Real.sqrt x) y + genFunAReal (-Real.sqrt x) y) / 2

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunA₁Real`. -/
theorem genFunA₁Real_def (x y : ℝ) :
    genFunA₁Real x y = (genFunAReal (Real.sqrt x) y + genFunAReal (-Real.sqrt x) y) / 2 := by
  rfl

/-- Real analytic even-column generating function $A_2(x, y) = \frac{A(x, \sqrt{y}) +
A(x, -\sqrt{y})}{2}$ on $0 \le y$. -/
noncomputable def genFunA₂Real (x y : ℝ) : ℝ :=
  (genFunAReal x (Real.sqrt y) + genFunAReal x (-Real.sqrt y)) / 2

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunA₂Real`. -/
theorem genFunA₂Real_def (x y : ℝ) :
    genFunA₂Real x y = (genFunAReal x (Real.sqrt y) + genFunAReal x (-Real.sqrt y)) / 2 := by
  rfl

/-- Real analytic shifted odd-row generating function
$A_3(x, y) = \sqrt{x} \cdot \frac{A(\sqrt{x}, y) - A(-\sqrt{x}, y)}{2}$ on $0 \le x < 1$. -/
noncomputable def genFunA₃Real (x y : ℝ) : ℝ :=
  Real.sqrt x * (genFunAReal (Real.sqrt x) y - genFunAReal (-Real.sqrt x) y) / 2

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunA₃Real`. -/
theorem genFunA₃Real_def (x y : ℝ) :
    genFunA₃Real x y =
      Real.sqrt x * (genFunAReal (Real.sqrt x) y - genFunAReal (-Real.sqrt x) y) / 2 := by
  rfl

/-- Real analytic shifted odd-column generating function
$A_4(x, y) = \sqrt{y} \cdot \frac{A(x, \sqrt{y}) - A(x, -\sqrt{y})}{2}$ on $0 \le y$. -/
noncomputable def genFunA₄Real (x y : ℝ) : ℝ :=
  Real.sqrt y * (genFunAReal x (Real.sqrt y) - genFunAReal x (-Real.sqrt y)) / 2

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunA₄Real`. -/
theorem genFunA₄Real_def (x y : ℝ) :
    genFunA₄Real x y =
      Real.sqrt y * (genFunAReal x (Real.sqrt y) - genFunAReal x (-Real.sqrt y)) / 2 := by
  rfl

private lemma summable_row_of_biv {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : ℕ → ℕ → E) (hf : Summable fun p : ℕ × ℕ ↦ f p.1 p.2) (bound : ℕ → ℕ)
    (hvan : ∀ n m, bound n ≤ m → f n m = 0) :
    Summable fun n : ℕ ↦ ∑ m ∈ Finset.range (bound n), f n m :=
  hf.prod.congr fun n ↦ tsum_eq_sum (s := Finset.range (bound n)) fun m hm ↦
    hvan n m (not_lt.mp (Finset.mem_range.not.mp hm))

private lemma hasSum_row_of_biv {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : ℕ → ℕ → E) {S : E} (hf : Summable fun p : ℕ × ℕ ↦ f p.1 p.2)
    (hsum : HasSum (fun p : ℕ × ℕ ↦ f p.1 p.2) S) (bound : ℕ → ℕ)
    (hvan : ∀ n m, bound n ≤ m → f n m = 0) :
    HasSum (fun n : ℕ ↦ ∑ m ∈ Finset.range (bound n), f n m) S :=
  (hf.tsum_prod.symm.trans hsum.tsum_eq) ▸ (hf.prod.hasSum.congr_fun fun n ↦
    (tsum_eq_sum (s := Finset.range (bound n)) fun m hm ↦
      hvan n m (not_lt.mp (Finset.mem_range.not.mp hm))).symm)

private lemma summable_succ_fst_norm {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : ℕ → ℕ → E) (hf0 : ∀ m, f 0 m = 0) (hs : Summable fun p : ℕ × ℕ ↦ ‖f (p.1 + 1) p.2‖) :
    Summable fun p : ℕ × ℕ ↦ f p.1 p.2 := by
  have hg : Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)) := fun _ _ h ↦
    Prod.ext (Nat.succ.inj (Prod.mk.injEq .. ▸ h).1) (Prod.mk.injEq .. ▸ h).2
  exact Summable.of_norm ((hg.summable_iff fun p hp ↦ by
    rcases p with ⟨_ | k, m⟩
    · simp [hf0 m]
    · exact absurd ⟨(k, m), rfl⟩ hp).mp hs)

private lemma summable_succ_snd_norm {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : ℕ → ℕ → E) (hf0 : ∀ n, f n 0 = 0) (hs : Summable fun p : ℕ × ℕ ↦ ‖f p.1 (p.2 + 1)‖) :
    Summable fun p : ℕ × ℕ ↦ f p.1 p.2 := by
  have hg : Function.Injective (fun p : ℕ × ℕ ↦ (p.1, p.2 + 1)) := fun _ _ h ↦
    Prod.ext (Prod.mk.injEq .. ▸ h).1 (Nat.succ.inj (Prod.mk.injEq .. ▸ h).2)
  exact Summable.of_norm ((hg.summable_iff fun p hp ↦ by
    rcases p with ⟨n, _ | r⟩
    · simp [hf0 n]
    · exact absurd ⟨(n, r), rfl⟩ hp).mp hs)

private lemma sqrt_abs_mul_lt_one_iff {x y : ℝ} : Real.sqrt |x| * |y| < 1 ↔ |x * y ^ 2| < 1 := by
  rw [show Real.sqrt |x| * |y| = Real.sqrt |x * y ^ 2| by
    rw [← Real.sqrt_sq (abs_nonneg y), ← Real.sqrt_mul (abs_nonneg x), abs_mul, sq_abs, abs_sq],
    Real.sqrt_lt' one_pos, one_pow]

private lemma abs_mul_sqrt_lt_one_iff {x y : ℝ} : |x| * Real.sqrt |y| < 1 ↔ |x ^ 2 * y| < 1 := by
  rw [show |x| * Real.sqrt |y| = Real.sqrt |x ^ 2 * y| by
    rw [← Real.sqrt_sq (abs_nonneg x), ← Real.sqrt_mul (sq_nonneg |x|), abs_mul, abs_sq, sq_abs],
    Real.sqrt_lt' one_pos, one_pow]

/-- Equivalence of the parity convergence domains: for $x \ge 0$,
$|\sqrt{x}| < 1 \land |\sqrt{x} y| < 1 \land 1 + y - \sqrt{x} y \ne 0$ holds iff
$|x| < 1 \land (x = 0 \lor |y| < 1 / \sqrt{|x|}) \land 1 + y - \sqrt{x} y \ne 0$. -/
theorem parity_domain_row_equiv {x y : ℝ} (hx0 : 0 ≤ x) :
    (|Real.sqrt x| < 1 ∧ |Real.sqrt x * y| < 1 ∧ 1 + y - Real.sqrt x * y ≠ 0) ↔
      (|x| < 1 ∧ (x = 0 ∨ |y| < 1 / Real.sqrt |x|) ∧ 1 + y - Real.sqrt x * y ≠ 0) := by
  rw [abs_of_nonneg (Real.sqrt_nonneg x), abs_of_nonneg hx0, Real.sqrt_lt' one_pos, one_pow,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg x)]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  by_cases hxz : x = 0
  · subst hxz; simp
  · rw [or_iff_right hxz, lt_div_iff₀' (Real.sqrt_pos.mpr (lt_of_le_of_ne hx0 (Ne.symm hxz)))]

private lemma prodComm_hasSum_swap (f : ℕ → ℕ → ℝ) {S : ℝ}
    (h : HasSum (fun p : ℕ × ℕ ↦ f p.1 p.2) S) : HasSum (fun p : ℕ × ℕ ↦ f p.2 p.1) S :=
  ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr h).congr_fun fun p ↦ by
    simp only [Function.comp_def, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]

private lemma evenRowExtract_real_summable (F : MvPowerSeries (Fin 2) ℚ)
    (hF_nn : ∀ n m, 0 ≤ bivCoeff n m F) {x y : ℝ}
    (hF : Summable fun p : ℕ × ℕ ↦
      ((bivCoeff p.1 p.2 F : ℚ) : ℝ) * (Real.sqrt |x|) ^ p.1 * |y| ^ p.2) :
    Summable fun p : ℕ × ℕ ↦
      ((bivCoeff p.1 p.2 (evenRowExtract F) : ℚ) : ℝ) * x ^ p.1 * y ^ p.2 := by
  have g_inj : Function.Injective (fun p : ℕ × ℕ ↦ (2 * p.1, p.2)) := fun _ _ h ↦
    Prod.ext (by simp only [Prod.mk.injEq] at h; omega) (Prod.mk.injEq .. ▸ h).2
  refine Summable.of_norm ((hF.comp_injective g_inj).congr fun p ↦ ?_)
  rw [Function.comp_apply, bivCoeff_evenRowExtract, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (Rat.cast_nonneg.mpr (hF_nn (2 * p.1) p.2) : (0 : ℝ) ≤ _), abs_pow, abs_pow,
    pow_mul _ 2 p.1, Real.sq_sqrt (abs_nonneg x)]

private lemma oddRowExtract_real_summable (F : MvPowerSeries (Fin 2) ℚ)
    (hF_nn : ∀ n m, 0 ≤ bivCoeff n m F) {x y : ℝ}
    (hF : Summable fun p : ℕ × ℕ ↦
      ((bivCoeff p.1 p.2 F : ℚ) : ℝ) * (Real.sqrt |x|) ^ p.1 * |y| ^ p.2) :
    Summable fun p : ℕ × ℕ ↦
      ((bivCoeff p.1 p.2 (oddRowExtract F) : ℚ) : ℝ) * x ^ p.1 * y ^ p.2 := by
  refine summable_succ_fst_norm
    (fun n m ↦ ((bivCoeff n m (oddRowExtract F) : ℚ) : ℝ) * x ^ n * y ^ m)
    (fun m ↦ by simp [bivCoeff_oddRowExtract]) ?_
  have g_inj : Function.Injective (fun p : ℕ × ℕ ↦ (2 * p.1 + 1, p.2)) := fun _ _ h ↦
    Prod.ext (by simp only [Prod.mk.injEq] at h; omega) (Prod.mk.injEq .. ▸ h).2
  refine ((hF.comp_injective g_inj).mul_left (Real.sqrt |x|)).congr fun p ↦ ?_
  rw [Function.comp_apply, bivCoeff_oddRowExtract, ite_eq_right (Nat.succ_ne_zero p.1),
    show 2 * (p.1 + 1) - 1 = 2 * p.1 + 1 by omega, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (Rat.cast_nonneg.mpr (hF_nn (2 * p.1 + 1) p.2) : (0 : ℝ) ≤ _), abs_pow,
    abs_pow, pow_succ' |x| p.1, pow_succ (Real.sqrt |x|) (2 * p.1), pow_mul _ 2 p.1,
    Real.sq_sqrt (abs_nonneg x)]
  linear_combination ((bivCoeff (2 * p.1 + 1) p.2 F : ℚ) : ℝ) * |x| ^ p.1 * |y| ^ p.2 *
    Real.mul_self_sqrt (abs_nonneg x)

private lemma evenColExtract_real_summable (F : MvPowerSeries (Fin 2) ℚ)
    (hF_nn : ∀ n m, 0 ≤ bivCoeff n m F) {x y : ℝ}
    (hF : Summable fun p : ℕ × ℕ ↦
      ((bivCoeff p.1 p.2 F : ℚ) : ℝ) * |x| ^ p.1 * (Real.sqrt |y|) ^ p.2) :
    Summable fun p : ℕ × ℕ ↦
      ((bivCoeff p.1 p.2 (evenColExtract F) : ℚ) : ℝ) * x ^ p.1 * y ^ p.2 := by
  have g_inj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1, 2 * p.2)) := fun _ _ h ↦
    Prod.ext (Prod.mk.injEq .. ▸ h).1 (by simp only [Prod.mk.injEq] at h; omega)
  refine Summable.of_norm ((hF.comp_injective g_inj).congr fun p ↦ ?_)
  rw [Function.comp_apply, bivCoeff_evenColExtract, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (Rat.cast_nonneg.mpr (hF_nn p.1 (2 * p.2)) : (0 : ℝ) ≤ _), abs_pow, abs_pow,
    pow_mul _ 2 p.2, Real.sq_sqrt (abs_nonneg y)]

private lemma oddColExtract_real_summable (F : MvPowerSeries (Fin 2) ℚ)
    (hF_nn : ∀ n m, 0 ≤ bivCoeff n m F) {x y : ℝ}
    (hF : Summable fun p : ℕ × ℕ ↦
      ((bivCoeff p.1 p.2 F : ℚ) : ℝ) * |x| ^ p.1 * (Real.sqrt |y|) ^ p.2) :
    Summable fun p : ℕ × ℕ ↦
      ((bivCoeff p.1 p.2 (oddColExtract F) : ℚ) : ℝ) * x ^ p.1 * y ^ p.2 := by
  refine summable_succ_snd_norm
    (fun n m ↦ ((bivCoeff n m (oddColExtract F) : ℚ) : ℝ) * x ^ n * y ^ m)
    (fun n ↦ by simp [bivCoeff_oddColExtract]) ?_
  have g_inj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1, 2 * p.2 + 1)) := fun _ _ h ↦
    Prod.ext (Prod.mk.injEq .. ▸ h).1 (by simp only [Prod.mk.injEq] at h; omega)
  refine ((hF.comp_injective g_inj).mul_left (Real.sqrt |y|)).congr fun p ↦ ?_
  rw [Function.comp_apply, bivCoeff_oddColExtract, ite_eq_right (Nat.succ_ne_zero p.2),
    show 2 * (p.2 + 1) - 1 = 2 * p.2 + 1 by omega, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (Rat.cast_nonneg.mpr (hF_nn p.1 (2 * p.2 + 1)) : (0 : ℝ) ≤ _), abs_pow,
    abs_pow, pow_succ' |y| p.2, pow_succ (Real.sqrt |y|) (2 * p.2), pow_mul _ 2 p.2,
    Real.sq_sqrt (abs_nonneg y)]
  linear_combination ((bivCoeff p.1 (2 * p.2 + 1) F : ℚ) : ℝ) * |x| ^ p.1 * |y| ^ p.2 *
    Real.mul_self_sqrt (abs_nonneg y)

private lemma row_dom_real {x y : ℝ} (hx : |x| < 1) (hxy2 : |x * y ^ 2| < 1) :
    |(Real.sqrt |x|)| < 1 ∧ |(Real.sqrt |x| * |y|)| < 1 := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))]
  exact ⟨(Real.sqrt_lt' one_pos).mpr (by simpa using hx), sqrt_abs_mul_lt_one_iff.mpr hxy2⟩

private lemma col_dom_real {x y : ℝ} (hx : |x| < 1) (hx2y : |x ^ 2 * y| < 1) :
    |(|x|)| < 1 ∧ |(|x| * Real.sqrt |y|)| < 1 := by
  rw [abs_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
  exact ⟨hx, abs_mul_sqrt_lt_one_iff.mpr hx2y⟩

private lemma mul_rb_nonneg {q : ℚ} (hq : 0 ≤ q) (n m : ℕ) : 0 ≤ q * recipBinom n m :=
  mul_nonneg hq (recipBinom_nonneg n m)

private lemma bivCoeff_genFunA_nonneg (n m : ℕ) : 0 ≤ bivCoeff n m genFunA :=
  bivCoeff_genFunA n m ▸ recipBinom_nonneg n m

private lemma bivCoeff_genFunI_nonneg (n m : ℕ) : 0 ≤ bivCoeff n m genFunI := by
  rw [bivCoeff_genFunI]; split_ifs <;> [exact le_rfl; exact mul_rb_nonneg (by positivity) _ _]

private lemma bivCoeff_genFunJ_nonneg (n m : ℕ) : 0 ≤ bivCoeff n m genFunJ := by
  rw [bivCoeff_genFunJ]; split_ifs <;> [exact le_rfl; exact mul_rb_nonneg (by positivity) _ _]

private lemma bivCoeff_genFunK_nonneg (n m : ℕ) : 0 ≤ bivCoeff n m genFunK := by
  rw [bivCoeff_genFunK]; split_ifs <;> [exact le_rfl; exact mul_rb_nonneg (by positivity) _ _]

private lemma rowParity_summable (F : MvPowerSeries (Fin 2) ℚ)
    (hF_nn : ∀ n m, 0 ≤ bivCoeff n m F) (b₀ b₁ b₃ : ℕ → ℕ)
    (hvan : ∀ n m, b₀ n ≤ m → bivCoeff n m F = 0) (hb₁ : ∀ n, b₀ (2 * n) ≤ b₁ n)
    (hb₃ : ∀ n, 0 < n → b₀ (2 * n - 1) ≤ b₃ n) {x y : ℝ}
    (hFr : Summable fun p : ℕ × ℕ ↦
      ((bivCoeff p.1 p.2 F : ℚ) : ℝ) * (Real.sqrt |x|) ^ p.1 * |y| ^ p.2) :
    (Summable (fun p : ℕ × ℕ ↦
        ((bivCoeff p.1 p.2 (evenRowExtract F) : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
      Summable (fun n : ℕ ↦ ∑ m ∈ Finset.range (b₁ n),
        ((bivCoeff n m (evenRowExtract F) : ℚ) : ℝ) * x ^ n * y ^ m)) ∧
    (Summable (fun p : ℕ × ℕ ↦
        ((bivCoeff p.1 p.2 (oddRowExtract F) : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
      Summable (fun n : ℕ ↦ ∑ m ∈ Finset.range (b₃ n),
        ((bivCoeff n m (oddRowExtract F) : ℚ) : ℝ) * x ^ n * y ^ m)) :=
  let s1 := evenRowExtract_real_summable F hF_nn hFr
  let s3 := oddRowExtract_real_summable F hF_nn hFr
  ⟨⟨s1, summable_row_of_biv _ s1 b₁ fun n m h ↦ by
      rw [bivCoeff_evenRowExtract, hvan (2 * n) m ((hb₁ n).trans h)]; simp⟩,
   ⟨s3, summable_row_of_biv _ s3 b₃ fun n m h ↦ by rcases n with _ | k <;>
      [simp [bivCoeff_oddRowExtract];
        (rw [bivCoeff_oddRowExtract, ite_eq_right (Nat.succ_ne_zero k),
          hvan _ m ((hb₃ (k + 1) (Nat.succ_pos k)).trans h)]; simp)]⟩⟩

private lemma colParity_summable (F : MvPowerSeries (Fin 2) ℚ)
    (hF_nn : ∀ n m, 0 ≤ bivCoeff n m F) (b₀ b₂ b₄ : ℕ → ℕ)
    (hvan : ∀ n m, b₀ n ≤ m → bivCoeff n m F = 0) (hb₂ : ∀ n m, b₂ n ≤ m → b₀ n ≤ 2 * m)
    (hb₄ : ∀ n m, 0 < m → b₄ n ≤ m → b₀ n ≤ 2 * m - 1) {x y : ℝ}
    (hFc : Summable fun p : ℕ × ℕ ↦
      ((bivCoeff p.1 p.2 F : ℚ) : ℝ) * |x| ^ p.1 * (Real.sqrt |y|) ^ p.2) :
    (Summable (fun p : ℕ × ℕ ↦
        ((bivCoeff p.1 p.2 (evenColExtract F) : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
      Summable (fun n : ℕ ↦ ∑ m ∈ Finset.range (b₂ n),
        ((bivCoeff n m (evenColExtract F) : ℚ) : ℝ) * x ^ n * y ^ m)) ∧
    (Summable (fun p : ℕ × ℕ ↦
        ((bivCoeff p.1 p.2 (oddColExtract F) : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
      Summable (fun n : ℕ ↦ ∑ m ∈ Finset.range (b₄ n),
        ((bivCoeff n m (oddColExtract F) : ℚ) : ℝ) * x ^ n * y ^ m)) :=
  let s2 := evenColExtract_real_summable F hF_nn hFc
  let s4 := oddColExtract_real_summable F hF_nn hFc
  ⟨⟨s2, summable_row_of_biv _ s2 b₂ fun n m h ↦ by
      rw [bivCoeff_evenColExtract, hvan n (2 * m) (hb₂ n m h)]; simp⟩,
   ⟨s4, summable_row_of_biv _ s4 b₄ fun n m h ↦ by rcases m with _ | r <;>
      [simp [bivCoeff_oddColExtract];
        (rw [bivCoeff_oddColExtract, ite_eq_right (Nat.succ_ne_zero r),
          hvan n _ (hb₄ n (r + 1) (Nat.succ_pos r) h)]; simp)]⟩⟩

private lemma genFunA_row_parity {x y : ℝ} (hx : |x| < 1) (hxy2 : |x * y ^ 2| < 1) :
    (Summable (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunA₁ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
      Summable (fun n : ℕ ↦
        ∑ m ∈ Finset.range (2 * n + 1), ((bivCoeff n m genFunA₁ : ℚ) : ℝ) * x ^ n * y ^ m)) ∧
    (Summable (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunA₃ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
      Summable (fun n : ℕ ↦
        ∑ m ∈ Finset.range (2 * n), ((bivCoeff n m genFunA₃ : ℚ) : ℝ) * x ^ n * y ^ m)) := by
  obtain ⟨hr1, hr2⟩ := row_dom_real hx hxy2; rw [genFunA₁_def, genFunA₃_def]
  exact rowParity_summable genFunA bivCoeff_genFunA_nonneg (· + 1) (fun n ↦ 2 * n + 1) (2 * ·)
    (fun n m h ↦ by rw [bivCoeff_genFunA, recipBinom_of_lt (by omega)])
    (fun _ ↦ le_rfl) (fun _ _ ↦ by omega)
    (by simpa [bivCoeff_genFunA] using (genFunA_real_summable hr1 hr2).1)

private lemma genFunA_col_parity {x y : ℝ} (hx : |x| < 1) (hx2y : |x ^ 2 * y| < 1) :
    (Summable (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunA₂ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
      Summable (fun n : ℕ ↦
        ∑ m ∈ Finset.range (n + 1), ((bivCoeff n m genFunA₂ : ℚ) : ℝ) * x ^ n * y ^ m)) ∧
    (Summable (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunA₄ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
      Summable (fun n : ℕ ↦
        ∑ m ∈ Finset.range (n + 1), ((bivCoeff n m genFunA₄ : ℚ) : ℝ) * x ^ n * y ^ m)) := by
  obtain ⟨hc1, hc2⟩ := col_dom_real hx hx2y; rw [genFunA₂_def, genFunA₄_def]
  exact colParity_summable genFunA bivCoeff_genFunA_nonneg (· + 1) (· + 1) (· + 1)
    (fun n m h ↦ by rw [bivCoeff_genFunA, recipBinom_of_lt (by omega)])
    (fun _ _ _ ↦ by omega) (fun _ _ _ _ ↦ by omega)
    (by simpa [bivCoeff_genFunA] using (genFunA_real_summable hc1 hc2).1)

/-- Absolute summability of the bivariate and row-grouped series for $A_1(x, y)$ on
$|x| < 1, |x y^2| < 1$. -/
theorem genFunA₁_real_summable {x y : ℝ} (hx : |x| < 1) (hxy2 : |x * y ^ 2| < 1) :
    Summable (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunA₁ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
    Summable (fun n : ℕ ↦
      ∑ m ∈ Finset.range (2 * n + 1), ((bivCoeff n m genFunA₁ : ℚ) : ℝ) * x ^ n * y ^ m) :=
  (genFunA_row_parity hx hxy2).1

/-- Absolute summability of the bivariate and row-grouped series for $A_2(x, y)$ on
$|x| < 1, |x^2 y| < 1$. -/
theorem genFunA₂_real_summable {x y : ℝ} (hx : |x| < 1) (hx2y : |x ^ 2 * y| < 1) :
    Summable (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunA₂ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
    Summable (fun n : ℕ ↦
      ∑ m ∈ Finset.range (n + 1), ((bivCoeff n m genFunA₂ : ℚ) : ℝ) * x ^ n * y ^ m) :=
  (genFunA_col_parity hx hx2y).1

/-- Absolute summability of the bivariate and row-grouped series for $A_3(x, y)$ on
$|x| < 1, |x y^2| < 1$. -/
theorem genFunA₃_real_summable {x y : ℝ} (hx : |x| < 1) (hxy2 : |x * y ^ 2| < 1) :
    Summable (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunA₃ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
    Summable (fun n : ℕ ↦
      ∑ m ∈ Finset.range (2 * n), ((bivCoeff n m genFunA₃ : ℚ) : ℝ) * x ^ n * y ^ m) :=
  (genFunA_row_parity hx hxy2).2

/-- Absolute summability of the bivariate and row-grouped series for $A_4(x, y)$ on
$|x| < 1, |x^2 y| < 1$. -/
theorem genFunA₄_real_summable {x y : ℝ} (hx : |x| < 1) (hx2y : |x ^ 2 * y| < 1) :
    Summable (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunA₄ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
    Summable (fun n : ℕ ↦
      ∑ m ∈ Finset.range (n + 1), ((bivCoeff n m genFunA₄ : ℚ) : ℝ) * x ^ n * y ^ m) :=
  (genFunA_col_parity hx hx2y).2

private lemma hasSum_evenRow_of_pm (c : ℕ → ℕ → ℝ) {u x y Spos Sneg : ℝ} (hu : u ^ 2 = x)
    (hpos : HasSum (fun p : ℕ × ℕ ↦ c p.1 p.2 * u ^ p.1 * y ^ p.2) Spos)
    (hneg : HasSum (fun p : ℕ × ℕ ↦ c p.1 p.2 * (-u) ^ p.1 * y ^ p.2) Sneg) :
    HasSum (fun p : ℕ × ℕ ↦ c (2 * p.1) p.2 * x ^ p.1 * y ^ p.2) ((Spos + Sneg) / 2) := by
  have hg_inj : Function.Injective (fun p : ℕ × ℕ ↦ (2 * p.1, p.2)) := fun _ _ h ↦
    Prod.ext (by simp only [Prod.mk.injEq] at h; omega) (Prod.mk.injEq .. ▸ h).2
  refine ((hg_inj.hasSum_iff fun ⟨n, m⟩ hp ↦ ?_).mpr
    ((hpos.add hneg).div_const 2)).congr_fun fun p ↦ by
      rw [Function.comp_apply, pow_mul (-u) 2 p.1, neg_sq, pow_mul u 2 p.1, hu]; ring
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact absurd ⟨(k, m), by simp [two_mul]⟩ hp
  · rw [neg_pow, Odd.neg_one_pow ⟨k, rfl⟩]; ring

private lemma hasSum_oddRow_of_pm (c : ℕ → ℕ → ℝ) {u x y Spos Sneg : ℝ} (hu : u ^ 2 = x)
    (hpos : HasSum (fun p : ℕ × ℕ ↦ c p.1 p.2 * u ^ p.1 * y ^ p.2) Spos)
    (hneg : HasSum (fun p : ℕ × ℕ ↦ c p.1 p.2 * (-u) ^ p.1 * y ^ p.2) Sneg) :
    HasSum (fun p : ℕ × ℕ ↦ (if p.1 = 0 then 0 else c (2 * p.1 - 1) p.2) * x ^ p.1 * y ^ p.2)
      (u * (Spos - Sneg) / 2) := by
  have hg_inj : Function.Injective (fun p : ℕ × ℕ ↦ (2 * p.1 + 1, p.2)) := fun _ _ h ↦
    Prod.ext (by simp only [Prod.mk.injEq] at h; omega) (Prod.mk.injEq .. ▸ h).2
  have hodd : HasSum (fun p : ℕ × ℕ ↦ c (2 * p.1 + 1) p.2 * x ^ (p.1 + 1) * y ^ p.2)
      (u * (Spos - Sneg) / 2) := by
    refine ((hg_inj.hasSum_iff fun ⟨n, m⟩ hp ↦ ?_).mpr
      (((hpos.sub hneg).mul_left u).div_const 2)).congr_fun fun p ↦ ?_
    · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [neg_pow, Even.neg_one_pow ⟨k, rfl⟩]; ring
      · exact absurd ⟨(k, m), rfl⟩ hp
    · rw [Function.comp_apply, neg_pow, Odd.neg_one_pow ⟨p.1, rfl⟩,
        ← show u * u ^ (2 * p.1 + 1) = x ^ (p.1 + 1) by rw [← pow_succ', ← hu]; ring]; ring
  have hs_inj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)) := fun _ _ h ↦
    Prod.ext (Nat.succ.inj (Prod.mk.injEq .. ▸ h).1) (Prod.mk.injEq .. ▸ h).2
  exact (hs_inj.hasSum_iff fun p hp ↦ by
    rcases p with ⟨_ | k, m⟩
    · simp
    · exact absurd ⟨(k, m), rfl⟩ hp).mp (hodd.congr_fun fun p ↦ by
      simp [show 2 * (p.1 + 1) - 1 = 2 * p.1 + 1 by omega])

private lemma hasSum_evenCol_of_pm (c : ℕ → ℕ → ℝ) {v x y Spos Sneg : ℝ} (hv : v ^ 2 = y)
    (hpos : HasSum (fun p : ℕ × ℕ ↦ c p.1 p.2 * x ^ p.1 * v ^ p.2) Spos)
    (hneg : HasSum (fun p : ℕ × ℕ ↦ c p.1 p.2 * x ^ p.1 * (-v) ^ p.2) Sneg) :
    HasSum (fun p : ℕ × ℕ ↦ c p.1 (2 * p.2) * x ^ p.1 * y ^ p.2) ((Spos + Sneg) / 2) :=
  (prodComm_hasSum_swap (fun m n ↦ c n (2 * m) * y ^ m * x ^ n)
    (hasSum_evenRow_of_pm (fun m n ↦ c n m) hv
      ((prodComm_hasSum_swap (fun n m ↦ c n m * x ^ n * v ^ m) hpos).congr_fun fun _ ↦ by ring)
      ((prodComm_hasSum_swap (fun n m ↦ c n m * x ^ n * (-v) ^ m) hneg).congr_fun
        fun _ ↦ by ring))).congr_fun fun _ ↦ by ring

private lemma hasSum_oddCol_of_pm (c : ℕ → ℕ → ℝ) {v x y Spos Sneg : ℝ} (hv : v ^ 2 = y)
    (hpos : HasSum (fun p : ℕ × ℕ ↦ c p.1 p.2 * x ^ p.1 * v ^ p.2) Spos)
    (hneg : HasSum (fun p : ℕ × ℕ ↦ c p.1 p.2 * x ^ p.1 * (-v) ^ p.2) Sneg) :
    HasSum (fun p : ℕ × ℕ ↦ (if p.2 = 0 then 0 else c p.1 (2 * p.2 - 1)) * x ^ p.1 * y ^ p.2)
      (v * (Spos - Sneg) / 2) :=
  (prodComm_hasSum_swap (fun m n ↦ (if m = 0 then 0 else c n (2 * m - 1)) * y ^ m * x ^ n)
    (hasSum_oddRow_of_pm (fun m n ↦ c n m) hv
      ((prodComm_hasSum_swap (fun n m ↦ c n m * x ^ n * v ^ m) hpos).congr_fun fun _ ↦ by ring)
      ((prodComm_hasSum_swap (fun n m ↦ c n m * x ^ n * (-v) ^ m) hneg).congr_fun
        fun _ ↦ by ring))).congr_fun fun _ ↦ by ring

private lemma genFunA_pm_row_hasSum {x y : ℝ} (hx0 : 0 ≤ x) (hx : |x| < 1)
    (hxy2 : |x * y ^ 2| < 1) (hd1 : 1 + y - Real.sqrt x * y ≠ 0)
    (hd2 : 1 + y + Real.sqrt x * y ≠ 0) :
    HasSum (fun p : ℕ × ℕ ↦ (recipBinom p.1 p.2 : ℝ) * (Real.sqrt x) ^ p.1 * y ^ p.2)
      (genFunAReal (Real.sqrt x) y) ∧
    HasSum (fun p : ℕ × ℕ ↦ (recipBinom p.1 p.2 : ℝ) * (-Real.sqrt x) ^ p.1 * y ^ p.2)
      (genFunAReal (-Real.sqrt x) y) := by
  have hx' : |Real.sqrt x| < 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg x), Real.sqrt_lt' one_pos, one_pow]
    simpa [abs_of_nonneg hx0] using hx
  have hxy' : |Real.sqrt x * y| < 1 := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg x), ← abs_of_nonneg hx0]
    exact sqrt_abs_mul_lt_one_iff.mpr hxy2
  exact ⟨(genFunA_real_hasSum hx' hxy' hd1).1,
    (genFunA_real_hasSum (by simpa using hx') (by simpa using hxy')
      (by convert hd2 using 1; ring)).1⟩

private lemma genFunA_pm_col_hasSum {x y : ℝ} (hy0 : 0 ≤ y) (hx : |x| < 1)
    (hx2y : |x ^ 2 * y| < 1) (hd1 : 1 + Real.sqrt y - x * Real.sqrt y ≠ 0)
    (hd2 : 1 - Real.sqrt y + x * Real.sqrt y ≠ 0) :
    HasSum (fun p : ℕ × ℕ ↦ (recipBinom p.1 p.2 : ℝ) * x ^ p.1 * (Real.sqrt y) ^ p.2)
      (genFunAReal x (Real.sqrt y)) ∧
    HasSum (fun p : ℕ × ℕ ↦ (recipBinom p.1 p.2 : ℝ) * x ^ p.1 * (-Real.sqrt y) ^ p.2)
      (genFunAReal x (-Real.sqrt y)) := by
  have hy' : |x * Real.sqrt y| < 1 := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg y), ← abs_of_nonneg hy0]
    exact abs_mul_sqrt_lt_one_iff.mpr hx2y
  exact ⟨(genFunA_real_hasSum hx hy' hd1).1,
    (genFunA_real_hasSum hx (by simpa using hy') (by convert hd2 using 1; ring)).1⟩

/-- Closed-form `HasSum` evaluation for the even-row parity series $A_1(x, y)$ on
$0 \le x < 1, |x y^2| < 1$ away from denominator zeros. -/
theorem genFunA₁_real_hasSum {x y : ℝ} (hx0 : 0 ≤ x) (hx : |x| < 1) (hxy2 : |x * y ^ 2| < 1)
    (hd1 : 1 + y - Real.sqrt x * y ≠ 0) (hd2 : 1 + y + Real.sqrt x * y ≠ 0) :
    HasSum (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunA₁ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2)
      (genFunA₁Real x y) ∧
    HasSum (fun n : ℕ ↦
      ∑ m ∈ Finset.range (2 * n + 1), ((bivCoeff n m genFunA₁ : ℚ) : ℝ) * x ^ n * y ^ m)
      (genFunA₁Real x y) := by
  obtain ⟨hpos, hneg⟩ := genFunA_pm_row_hasSum hx0 hx hxy2 hd1 hd2
  have hb : HasSum (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunA₁ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2)
      (genFunA₁Real x y) := by
    rw [genFunA₁Real_def]
    exact (hasSum_evenRow_of_pm (fun n m ↦ (recipBinom n m : ℝ)) (Real.sq_sqrt hx0) hpos hneg
      ).congr_fun fun p ↦ by rw [bivCoeff_genFunA₁]
  exact ⟨hb, hasSum_row_of_biv _ (genFunA₁_real_summable hx hxy2).1 hb (fun n ↦ 2 * n + 1)
    fun n m h ↦ by simp [recipBinom_of_lt (by omega : 2 * n < m)]⟩

/-- Closed-form `HasSum` evaluation for the even-column parity series $A_2(x, y)$ on
$|x| < 1, 0 \le y, |x^2 y| < 1$ away from denominator zeros. -/
theorem genFunA₂_real_hasSum {x y : ℝ} (hy0 : 0 ≤ y) (hx : |x| < 1) (hx2y : |x ^ 2 * y| < 1)
    (hd1 : 1 + Real.sqrt y - x * Real.sqrt y ≠ 0) (hd2 : 1 - Real.sqrt y + x * Real.sqrt y ≠ 0) :
    HasSum (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunA₂ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2)
      (genFunA₂Real x y) ∧
    HasSum (fun n : ℕ ↦
      ∑ m ∈ Finset.range (n + 1), ((bivCoeff n m genFunA₂ : ℚ) : ℝ) * x ^ n * y ^ m)
      (genFunA₂Real x y) := by
  obtain ⟨hpos, hneg⟩ := genFunA_pm_col_hasSum hy0 hx hx2y hd1 hd2
  have hb : HasSum (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunA₂ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2)
      (genFunA₂Real x y) := by
    rw [genFunA₂Real_def]
    exact (hasSum_evenCol_of_pm (fun n m ↦ (recipBinom n m : ℝ)) (Real.sq_sqrt hy0) hpos hneg
      ).congr_fun fun p ↦ by rw [bivCoeff_genFunA₂]
  exact ⟨hb, hasSum_row_of_biv _ (genFunA₂_real_summable hx hx2y).1 hb (· + 1)
    fun n m h ↦ by simp [recipBinom_of_lt (by omega : n < 2 * m)]⟩

/-- Closed-form `HasSum` evaluation for the shifted odd-row parity series $A_3(x, y)$ on
$0 \le x < 1, |x y^2| < 1$ away from denominator zeros. -/
theorem genFunA₃_real_hasSum {x y : ℝ} (hx0 : 0 ≤ x) (hx : |x| < 1) (hxy2 : |x * y ^ 2| < 1)
    (hd1 : 1 + y - Real.sqrt x * y ≠ 0) (hd2 : 1 + y + Real.sqrt x * y ≠ 0) :
    HasSum (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunA₃ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2)
      (genFunA₃Real x y) ∧
    HasSum (fun n : ℕ ↦
      ∑ m ∈ Finset.range (2 * n), ((bivCoeff n m genFunA₃ : ℚ) : ℝ) * x ^ n * y ^ m)
      (genFunA₃Real x y) := by
  obtain ⟨hpos, hneg⟩ := genFunA_pm_row_hasSum hx0 hx hxy2 hd1 hd2
  have hb : HasSum (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunA₃ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2)
      (genFunA₃Real x y) := by
    rw [genFunA₃Real_def]
    exact (hasSum_oddRow_of_pm (fun n m ↦ (recipBinom n m : ℝ)) (Real.sq_sqrt hx0) hpos hneg
      ).congr_fun fun p ↦ by
        rw [bivCoeff_genFunA₃]; rcases p.1 with _ | k <;> simp
  exact ⟨hb, hasSum_row_of_biv _ (genFunA₃_real_summable hx hxy2).1 hb (2 * ·) fun n m h ↦ by
    rcases n with _ | k <;> [simp; simp [recipBinom_of_lt (by omega : 2 * (k + 1) - 1 < m)]]⟩

/-- Closed-form `HasSum` evaluation for the shifted odd-column parity series $A_4(x, y)$ on
$|x| < 1, 0 \le y, |x^2 y| < 1$ away from denominator zeros. -/
theorem genFunA₄_real_hasSum {x y : ℝ} (hy0 : 0 ≤ y) (hx : |x| < 1) (hx2y : |x ^ 2 * y| < 1)
    (hd1 : 1 + Real.sqrt y - x * Real.sqrt y ≠ 0) (hd2 : 1 - Real.sqrt y + x * Real.sqrt y ≠ 0) :
    HasSum (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunA₄ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2)
      (genFunA₄Real x y) ∧
    HasSum (fun n : ℕ ↦
      ∑ m ∈ Finset.range (n + 1), ((bivCoeff n m genFunA₄ : ℚ) : ℝ) * x ^ n * y ^ m)
      (genFunA₄Real x y) := by
  obtain ⟨hpos, hneg⟩ := genFunA_pm_col_hasSum hy0 hx hx2y hd1 hd2
  have hb : HasSum (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunA₄ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2)
      (genFunA₄Real x y) := by
    rw [genFunA₄Real_def]
    exact (hasSum_oddCol_of_pm (fun n m ↦ (recipBinom n m : ℝ)) (Real.sq_sqrt hy0) hpos hneg
      ).congr_fun fun p ↦ by
        rw [bivCoeff_genFunA₄]; rcases p.2 with _ | r <;> simp
  exact ⟨hb, hasSum_row_of_biv _ (genFunA₄_real_summable hx hx2y).1 hb (· + 1) fun n m h ↦ by
    rcases m with _ | r <;> [simp; simp [recipBinom_of_lt (by omega : n < 2 * (r + 1) - 1)]]⟩

/-- Absolute summability of the bivariate and row-grouped series for the parity modifications
$I_1, I_2, I_3, I_4$ on $|x| < 1, |x y^2| < 1, |x^2 y| < 1$. -/
theorem genFunI_parity_real_summable {x y : ℝ} (hx : |x| < 1)
    (hxy2 : |x * y ^ 2| < 1) (hx2y : |x ^ 2 * y| < 1) :
    (Summable (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunI₁ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
      Summable (fun n : ℕ ↦
        ∑ m ∈ Finset.range (2 * n), ((bivCoeff n m genFunI₁ : ℚ) : ℝ) * x ^ n * y ^ m)) ∧
    (Summable (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunI₂ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
      Summable (fun n : ℕ ↦
        ∑ m ∈ Finset.range n, ((bivCoeff n m genFunI₂ : ℚ) : ℝ) * x ^ n * y ^ m)) ∧
    (Summable (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunI₃ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
      Summable (fun n : ℕ ↦
        ∑ m ∈ Finset.range (2 * n), ((bivCoeff n m genFunI₃ : ℚ) : ℝ) * x ^ n * y ^ m)) ∧
    (Summable (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunI₄ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
      Summable (fun n : ℕ ↦
        ∑ m ∈ Finset.range n, ((bivCoeff n m genFunI₄ : ℚ) : ℝ) * x ^ n * y ^ m)) := by
  obtain ⟨hr1, hr2⟩ := row_dom_real hx hxy2; obtain ⟨hc1, hc2⟩ := col_dom_real hx hx2y
  have r := rowParity_summable genFunI bivCoeff_genFunI_nonneg (fun n ↦ n) (2 * ·) (2 * ·)
    (fun _ _ ↦ bivCoeff_genFunI_zero_of_le) (fun _ ↦ le_rfl) (fun _ _ ↦ by omega)
    (genFunI_real_summable hr1 hr2).1
  have c := colParity_summable genFunI bivCoeff_genFunI_nonneg (fun n ↦ n) (fun n ↦ n) (fun n ↦ n)
    (fun _ _ ↦ bivCoeff_genFunI_zero_of_le) (fun _ _ _ ↦ by omega) (fun _ _ _ _ ↦ by omega)
    (genFunI_real_summable hc1 hc2).1
  rw [genFunI₁_def, genFunI₂_def, genFunI₃_def, genFunI₄_def]; exact ⟨r.1, c.1, r.2, c.2⟩

/-- Absolute summability of the bivariate and row-grouped series for the parity modifications
$J_1, J_2, J_3, J_4$ on $|x| < 1, |x y^2| < 1, |x^2 y| < 1$. -/
theorem genFunJ_parity_real_summable {x y : ℝ} (hx : |x| < 1)
    (hxy2 : |x * y ^ 2| < 1) (hx2y : |x ^ 2 * y| < 1) :
    (Summable (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunJ₁ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
      Summable (fun n : ℕ ↦
        ∑ m ∈ Finset.range (2 * n + 1), ((bivCoeff n m genFunJ₁ : ℚ) : ℝ) * x ^ n * y ^ m)) ∧
    (Summable (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunJ₂ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
      Summable (fun n : ℕ ↦
        ∑ m ∈ Finset.range (n + 1), ((bivCoeff n m genFunJ₂ : ℚ) : ℝ) * x ^ n * y ^ m)) ∧
    (Summable (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunJ₃ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
      Summable (fun n : ℕ ↦
        ∑ m ∈ Finset.range (2 * n), ((bivCoeff n m genFunJ₃ : ℚ) : ℝ) * x ^ n * y ^ m)) ∧
    (Summable (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunJ₄ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
      Summable (fun n : ℕ ↦
        ∑ m ∈ Finset.range (n + 1), ((bivCoeff n m genFunJ₄ : ℚ) : ℝ) * x ^ n * y ^ m)) := by
  obtain ⟨hr1, hr2⟩ := row_dom_real hx hxy2; obtain ⟨hc1, hc2⟩ := col_dom_real hx hx2y
  have r := rowParity_summable genFunJ bivCoeff_genFunJ_nonneg (· + 1) (fun n ↦ 2 * n + 1) (2 * ·)
    (fun _ _ ↦ bivCoeff_genFunJ_zero_of_le) (fun _ ↦ le_rfl) (fun _ _ ↦ by omega)
    (genFunJ_real_summable hr1 hr2).1
  have c := colParity_summable genFunJ bivCoeff_genFunJ_nonneg (· + 1) (· + 1) (· + 1)
    (fun _ _ ↦ bivCoeff_genFunJ_zero_of_le) (fun _ _ _ ↦ by omega) (fun _ _ _ _ ↦ by omega)
    (genFunJ_real_summable hc1 hc2).1
  rw [genFunJ₁_def, genFunJ₂_def, genFunJ₃_def, genFunJ₄_def]; exact ⟨r.1, c.1, r.2, c.2⟩

/-- Absolute summability of the bivariate and row-grouped series for the parity modifications
$K_1, K_2, K_3, K_4$ on $|x| < 1, |x y^2| < 1, |x^2 y| < 1$. -/
theorem genFunK_parity_real_summable {x y : ℝ} (hx : |x| < 1)
    (hxy2 : |x * y ^ 2| < 1) (hx2y : |x ^ 2 * y| < 1) :
    (Summable (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunK₁ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
      Summable (fun n : ℕ ↦
        ∑ m ∈ Finset.range (2 * n + 2), ((bivCoeff n m genFunK₁ : ℚ) : ℝ) * x ^ n * y ^ m)) ∧
    (Summable (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunK₂ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
      Summable (fun n : ℕ ↦
        ∑ m ∈ Finset.range (n + 2), ((bivCoeff n m genFunK₂ : ℚ) : ℝ) * x ^ n * y ^ m)) ∧
    (Summable (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunK₃ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
      Summable (fun n : ℕ ↦
        ∑ m ∈ Finset.range (2 * n + 1), ((bivCoeff n m genFunK₃ : ℚ) : ℝ) * x ^ n * y ^ m)) ∧
    (Summable (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunK₄ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
      Summable (fun n : ℕ ↦
        ∑ m ∈ Finset.range (n + 2), ((bivCoeff n m genFunK₄ : ℚ) : ℝ) * x ^ n * y ^ m)) := by
  obtain ⟨hr1, hr2⟩ := row_dom_real hx hxy2; obtain ⟨hc1, hc2⟩ := col_dom_real hx hx2y
  have r := rowParity_summable genFunK bivCoeff_genFunK_nonneg (· + 2) (fun n ↦ 2 * n + 2)
    (fun n ↦ 2 * n + 1) (fun _ _ ↦ bivCoeff_genFunK_zero_of_le) (fun _ ↦ le_rfl)
    (fun _ _ ↦ by omega) (genFunK_real_summable hr1 hr2).1
  have c := colParity_summable genFunK bivCoeff_genFunK_nonneg (· + 2) (· + 2) (· + 2)
    (fun _ _ ↦ bivCoeff_genFunK_zero_of_le) (fun _ _ _ ↦ by omega) (fun _ _ _ _ ↦ by omega)
    (genFunK_real_summable hc1 hc2).1
  rw [genFunK₁_def, genFunK₂_def, genFunK₃_def, genFunK₄_def]; exact ⟨r.1, c.1, r.2, c.2⟩

end AnalyticParity

end Papers.arxiv_2602_07822
