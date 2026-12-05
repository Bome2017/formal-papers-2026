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

public import Papers.arxiv_2602_07822.MainGeneratingFunction

import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Parity Generating Functions $A_1, A_2, A_3, A_4$

Formalization of Section 3.2 (lines 295--391) of Dmitry Kruchinin and Vladimir Kruchinin, *"A
Family of Generating Functions for Reciprocal Binomial Coefficients and Its Applications"*
(`arXiv:2602.07822`, `ReciprecalBinomial_26_AAM_v3_engl.tex`), covering:
1. The even/odd row and column generating functions $A_1, A_2, A_3, A_4$ (`\eqref{A1}`,
   `\eqref{A2}`, repaired `\eqref{A3}`, repaired `\eqref{A4}`) and their reciprocal binomial
   coefficients;
2. Combinatorial triangle support, positivity, and row/column parity decomposition of $A(x, y)$;
3. The parity extraction laws on $(x^2, y)$ and $(x, y^2)$, together with explicit
   rational-logarithmic formulas for $A(-x, y)$, $A(x, -y)$, and
   $A_1(x^2, y), \dots, A_4(x, y^2)$;
4. Explicit counterexamples to the unshifted odd-extraction formulas (lines 318--325, 346--353)
   and to the sign error in the explicit formula for $A_1$ (line 365).

## Main declarations

- **Parity generating functions & coefficients**:
  `Papers.arxiv_2602_07822.genFunA₁`, `genFunA₁_def`, `bivCoeff_genFunA₁`,
  `Papers.arxiv_2602_07822.genFunA₂`, `genFunA₂_def`, `bivCoeff_genFunA₂`,
  `Papers.arxiv_2602_07822.genFunA₃`, `genFunA₃_def`, `bivCoeff_genFunA₃`,
  `Papers.arxiv_2602_07822.genFunA₄`, `genFunA₄_def`, `bivCoeff_genFunA₄`.
- **Extraction laws & explicit rational-logarithmic formulas**:
  `genFunA₁_subst_sq`, `genFunA₂_subst_sq`, `genFunA₃_subst_sq`, `genFunA₄_subst_sq`,
  `genFunA_subst_neg_X_zero`, `genFunA_subst_neg_X_one`,
  `genFunA₁_explicit_sq`, `genFunA₂_explicit_sq`, `genFunA₃_explicit_sq`, `genFunA₄_explicit_sq`.
- **Compiled-source discrepancy disproofs**:
  `erratum_printed_A3_coeff_one_one`, `erratum_printed_A4_coeff_two_one`,
  `erratum_printed_A1_sign_coeff_one_one`.

## Source correspondence

Corresponds to `ReciprecalBinomial_26_AAM_v3_engl.tex`,
Section 3.2 (lines 295--391):
- Even-row series `\eqref{A1}`: `genFunA₁`, `bivCoeff_genFunA₁`, `genFunA₁_subst_sq`;
- Even-column series `\eqref{A2}`: `genFunA₂`, `bivCoeff_genFunA₂`, `genFunA₂_subst_sq`;
- Odd-row series `\eqref{A3}` (repaired shift):
  `genFunA₃`, `bivCoeff_genFunA₃`, `genFunA₃_subst_sq`;
- Odd-column series `\eqref{A4}` (repaired shift): `genFunA₄`, `bivCoeff_genFunA₄`,
  `genFunA₄_subst_sq`;
- Explicit analytic forms (lines 358--378): `genFunA_subst_neg_X_zero`, `genFunA_subst_neg_X_one`,
  `genFunA₁_explicit_sq`, `genFunA₂_explicit_sq`, `genFunA₃_explicit_sq`, `genFunA₄_explicit_sq`;
- Combinatorial interpretation (lines 380--390): support/positivity and parity decomposition
  lemmas.

## Formalization Notes

- Lines 318--325 (Erratum 2, `\eqref{A3}`) and 346--353 (`\eqref{A4}`): the printed quotients
  `(A(\sqrt{x}, y) - A(-\sqrt{x}, y)) / (2\sqrt{x})` and
  `(A(x, \sqrt{y}) - A(x, -\sqrt{y})) / (2\sqrt{y})` place index `2n + 1` (resp. `2m + 1`) at
  `x^n` (resp. `y^m`), missing a factor `x` (resp. `y`) to match `n ≥ 1` with `2n - 1` (resp.
  `m ≥ 1` with `2m - 1`); disproved by `erratum_printed_A3_coeff_one_one` and
  `erratum_printed_A4_coeff_two_one`.
- Line 365 (Erratum 3): the printed explicit expression for `A₁` has `+` instead of `-` on the
  logarithmic term; disproved by `erratum_printed_A1_sign_coeff_one_one`.
-/

public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2602_07822

/-! ### Definitions, Coefficients, and Combinatorial Support of $A_1, A_2, A_3, A_4$ -/

section ParityDefinitions

/-- Even-row generating function $A_1(x, y) = \sum_{n, m \ge 0} \binom{2n}{m}^{-1} x^n y^m$
(`\eqref{A1}`). -/
noncomputable def genFunA₁ : MvPowerSeries (Fin 2) ℚ :=
  evenRowExtract genFunA

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunA₁`. -/
theorem genFunA₁_def : genFunA₁ = evenRowExtract genFunA := by rfl

/-- Even-column generating function $A_2(x, y) = \sum_{n, m \ge 0} \binom{n}{2m}^{-1} x^n y^m$
(`\eqref{A2}`). -/
noncomputable def genFunA₂ : MvPowerSeries (Fin 2) ℚ :=
  evenColExtract genFunA

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunA₂`. -/
theorem genFunA₂_def : genFunA₂ = evenColExtract genFunA := by rfl

/-- Repaired odd-row generating function
$A_3(x, y) = \sum_{n \ge 1, m \ge 0} \binom{2n - 1}{m}^{-1} x^n y^m$ (`\eqref{A3}` shifted by a
factor $x$ so that `[x^0 y^m] A_3 = 0` and `[x^n y^m] A_3 = \binom{2n - 1}{m}^{-1}$ for
$n \ge 1$). -/
noncomputable def genFunA₃ : MvPowerSeries (Fin 2) ℚ :=
  oddRowExtract genFunA

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunA₃`. -/
theorem genFunA₃_def : genFunA₃ = oddRowExtract genFunA := by rfl

/-- Repaired odd-column generating function
$A_4(x, y) = \sum_{n \ge 0, m \ge 1} \binom{n}{2m - 1}^{-1} x^n y^m$ (`\eqref{A4}` shifted by a
factor $y$ so that `[x^n y^0] A_4 = 0` and `[x^n y^m] A_4 = \binom{n}{2m - 1}^{-1}$ for
$m \ge 1$). -/
noncomputable def genFunA₄ : MvPowerSeries (Fin 2) ℚ :=
  oddColExtract genFunA

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunA₄`. -/
theorem genFunA₄_def : genFunA₄ = oddColExtract genFunA := by rfl

@[simp, grind =]
theorem bivCoeff_genFunA₁ (n m : ℕ) :
    bivCoeff n m genFunA₁ = recipBinom (2 * n) m := by
  rw [genFunA₁_def, bivCoeff_evenRowExtract, bivCoeff_genFunA]

@[simp, grind =]
theorem bivCoeff_genFunA₂ (n m : ℕ) :
    bivCoeff n m genFunA₂ = recipBinom n (2 * m) := by
  rw [genFunA₂_def, bivCoeff_evenColExtract, bivCoeff_genFunA]

@[simp, grind =]
theorem bivCoeff_genFunA₃ (n m : ℕ) :
    bivCoeff n m genFunA₃ = if n = 0 then 0 else recipBinom (2 * n - 1) m := by
  rw [genFunA₃_def, bivCoeff_oddRowExtract, bivCoeff_genFunA]

@[simp, grind =]
theorem bivCoeff_genFunA₄ (n m : ℕ) :
    bivCoeff n m genFunA₄ = if m = 0 then 0 else recipBinom n (2 * m - 1) := by
  rw [genFunA₄_def, bivCoeff_oddColExtract, bivCoeff_genFunA]

/-- Shifted factorization of `genFunA₃` as `X₀ * oddRowZeroBasedExtract genFunA`. -/
theorem genFunA₃_eq_X_zero_mul :
    genFunA₃ = MvPowerSeries.X 0 * oddRowZeroBasedExtract genFunA := by
  rw [genFunA₃_def, oddRowExtract_eq_X_zero_mul]

/-- Shifted factorization of `genFunA₄` as `X₁ * oddColZeroBasedExtract genFunA`. -/
theorem genFunA₄_eq_X_one_mul :
    genFunA₄ = MvPowerSeries.X 1 * oddColZeroBasedExtract genFunA := by
  rw [genFunA₄_def, oddColExtract_eq_X_one_mul]

/-- For `n ≥ 1`, `[x^n y^m] genFunA₃ = \binom{2n - 1}{m}^{-1}`. -/
theorem bivCoeff_genFunA₃_of_pos {n : ℕ} (hn : 0 < n) (m : ℕ) :
    bivCoeff n m genFunA₃ = recipBinom (2 * n - 1) m := by
  rw [bivCoeff_genFunA₃, ite_eq_right hn.ne']

/-- For `m ≥ 1`, `[x^n y^m] genFunA₄ = \binom{n}{2m - 1}^{-1}`. -/
theorem bivCoeff_genFunA₄_of_pos (n : ℕ) {m : ℕ} (hm : 0 < m) :
    bivCoeff n m genFunA₄ = recipBinom n (2 * m - 1) := by
  rw [bivCoeff_genFunA₄, ite_eq_right hm.ne']

/-- Even-row triangle vanishing outside $m \le 2n$. -/
theorem bivCoeff_genFunA₁_of_lt {n m : ℕ} (h : 2 * n < m) :
    bivCoeff n m genFunA₁ = 0 := by
  rw [bivCoeff_genFunA₁, recipBinom_of_lt h]

/-- Even-column triangle vanishing outside $2m \le n$. -/
theorem bivCoeff_genFunA₂_of_lt {n m : ℕ} (h : n < 2 * m) :
    bivCoeff n m genFunA₂ = 0 := by
  rw [bivCoeff_genFunA₂, recipBinom_of_lt h]

/-- Odd-row triangle vanishing outside $m \le 2n - 1$ (and at $n = 0$). -/
theorem bivCoeff_genFunA₃_of_lt {n m : ℕ} (h : 2 * n - 1 < m) :
    bivCoeff n m genFunA₃ = 0 := by
  rw [bivCoeff_genFunA₃]
  split_ifs
  · rfl
  · exact recipBinom_of_lt h

/-- Odd-column triangle vanishing outside $2m - 1 \le n$ (and at $m = 0$). -/
theorem bivCoeff_genFunA₄_of_lt {n m : ℕ} (h : n < 2 * m - 1) :
    bivCoeff n m genFunA₄ = 0 := by
  rw [bivCoeff_genFunA₄]
  split_ifs
  · rfl
  · exact recipBinom_of_lt h

/-- Positivity of `genFunA₁` coefficients on the even rows $m \le 2n$. -/
theorem bivCoeff_genFunA₁_pos {n m : ℕ} (h : m ≤ 2 * n) :
    0 < bivCoeff n m genFunA₁ := by
  rw [bivCoeff_genFunA₁]
  exact recipBinom_pos h

/-- Positivity of `genFunA₂` coefficients on the even columns $2m \le n$. -/
theorem bivCoeff_genFunA₂_pos {n m : ℕ} (h : 2 * m ≤ n) :
    0 < bivCoeff n m genFunA₂ := by
  rw [bivCoeff_genFunA₂]
  exact recipBinom_pos h

/-- Positivity of `genFunA₃` coefficients on the odd rows $n \ge 1$ with $m \le 2n - 1$. -/
theorem bivCoeff_genFunA₃_pos {n m : ℕ} (hn : 1 ≤ n) (h : m ≤ 2 * n - 1) :
    0 < bivCoeff n m genFunA₃ := by
  rw [bivCoeff_genFunA₃_of_pos hn]
  exact recipBinom_pos h

/-- Positivity of `genFunA₄` coefficients on the odd columns $m \ge 1$ with $2m - 1 \le n$. -/
theorem bivCoeff_genFunA₄_pos {n m : ℕ} (hm : 1 ≤ m) (h : 2 * m - 1 ≤ n) :
    0 < bivCoeff n m genFunA₄ := by
  rw [bivCoeff_genFunA₄_of_pos n hm]
  exact recipBinom_pos h

/-- Row-parity reconstruction of `[x^n y^m] genFunA` from `genFunA₁` (even rows) and `genFunA₃`
(odd rows). -/
theorem bivCoeff_genFunA_eq_parity_row (n m : ℕ) :
    bivCoeff n m genFunA =
      if Even n then bivCoeff (n / 2) m genFunA₁ else bivCoeff ((n + 1) / 2) m genFunA₃ := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have he : Even (k + k) := ⟨k, rfl⟩
    rw [ite_eq_left he, show (k + k) / 2 = k by omega, bivCoeff_genFunA₁, bivCoeff_genFunA,
      ← two_mul k]
  · have hno : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
    rw [ite_eq_right hno, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
      bivCoeff_genFunA₃_of_pos (Nat.succ_pos k), bivCoeff_genFunA,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

/-- Column-parity reconstruction of `[x^n y^m] genFunA` from `genFunA₂` (even columns) and
`genFunA₄` (odd columns). -/
theorem bivCoeff_genFunA_eq_parity_col (n m : ℕ) :
    bivCoeff n m genFunA =
      if Even m then bivCoeff n (m / 2) genFunA₂ else bivCoeff n ((m + 1) / 2) genFunA₄ := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have he : Even (k + k) := ⟨k, rfl⟩
    rw [ite_eq_left he, show (k + k) / 2 = k by omega, bivCoeff_genFunA₂, bivCoeff_genFunA,
      ← two_mul k]
  · have hno : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
    rw [ite_eq_right hno, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
      bivCoeff_genFunA₄_of_pos n (Nat.succ_pos k), bivCoeff_genFunA,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

end ParityDefinitions

/-! ### Extraction Laws and Explicit Rational-Logarithmic Formulas -/

section ExtractionAndExplicit

/-- Extraction law `\eqref{A1}`: $A_1(x^2, y) = \frac{A(x, y) + A(-x, y)}{2}$. -/
theorem genFunA₁_subst_sq :
    genFunA₁.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1] =
      (1 / 2 : ℚ) • (genFunA + genFunA.subst ![-MvPowerSeries.X 0, MvPowerSeries.X 1]) := by
  rw [genFunA₁_def]
  exact evenRowExtract_subst_sq genFunA

/-- Extraction law `\eqref{A2}`: $A_2(x, y^2) = \frac{A(x, y) + A(x, -y)}{2}$. -/
theorem genFunA₂_subst_sq :
    genFunA₂.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1 ^ 2] =
      (1 / 2 : ℚ) • (genFunA + genFunA.subst ![MvPowerSeries.X 0, -MvPowerSeries.X 1]) := by
  rw [genFunA₂_def]
  exact evenColExtract_subst_sq genFunA

/-- Repaired extraction law `\eqref{A3}`:
$A_3(x^2, y) = x \cdot \frac{A(x, y) - A(-x, y)}{2}$. -/
theorem genFunA₃_subst_sq :
    genFunA₃.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1] =
      MvPowerSeries.X 0 *
        ((1 / 2 : ℚ) • (genFunA - genFunA.subst ![-MvPowerSeries.X 0, MvPowerSeries.X 1])) := by
  rw [genFunA₃_def]
  exact oddRowExtract_subst_sq genFunA

/-- Repaired extraction law `\eqref{A4}`:
$A_4(x, y^2) = y \cdot \frac{A(x, y) - A(x, -y)}{2}$. -/
theorem genFunA₄_subst_sq :
    genFunA₄.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1 ^ 2] =
      MvPowerSeries.X 1 *
        ((1 / 2 : ℚ) • (genFunA - genFunA.subst ![MvPowerSeries.X 0, -MvPowerSeries.X 1])) := by
  rw [genFunA₄_def]
  exact oddColExtract_subst_sq genFunA

/-- Row-parity decomposition of `genFunA`:
$x A_1(x^2, y) + A_3(x^2, y) = x A(x, y)$. -/
theorem X_zero_mul_genFunA₁_subst_sq_add_genFunA₃_subst_sq :
    MvPowerSeries.X 0 * genFunA₁.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1] +
        genFunA₃.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1] =
      MvPowerSeries.X 0 * genFunA := by
  rw [genFunA₁_subst_sq, genFunA₃_subst_sq, ← mul_add, ← smul_add]
  have hsum : (genFunA + genFunA.subst ![-MvPowerSeries.X 0, MvPowerSeries.X 1]) +
      (genFunA - genFunA.subst ![-MvPowerSeries.X 0, MvPowerSeries.X 1]) = (2 : ℚ) • genFunA := by
    rw [two_smul]
    abel
  rw [hsum, smul_smul]
  norm_num

/-- Column-parity decomposition of `genFunA`:
$y A_2(x, y^2) + A_4(x, y^2) = y A(x, y)$. -/
theorem X_one_mul_genFunA₂_subst_sq_add_genFunA₄_subst_sq :
    MvPowerSeries.X 1 * genFunA₂.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1 ^ 2] +
        genFunA₄.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1 ^ 2] =
      MvPowerSeries.X 1 * genFunA := by
  rw [genFunA₂_subst_sq, genFunA₄_subst_sq, ← mul_add, ← smul_add]
  have hsum : (genFunA + genFunA.subst ![MvPowerSeries.X 0, -MvPowerSeries.X 1]) +
      (genFunA - genFunA.subst ![MvPowerSeries.X 0, -MvPowerSeries.X 1]) = (2 : ℚ) • genFunA := by
    rw [two_smul]
    abel
  rw [hsum, smul_smul]
  norm_num

/-- Explicit rational-logarithmic formula for $A(-x, y)$:
$A(-x, y) = -\frac{y \log((1 + x)(1 + xy))}{(1 + y + xy)^2} +
\frac{(-x) y^2}{(1 + xy)(1 + y + xy)} + \frac{1}{1 + x}$. -/
theorem genFunA_subst_neg_X_zero :
    genFunA.subst ![-MvPowerSeries.X 0, MvPowerSeries.X 1] =
      -(MvPowerSeries.X 1 *
          MvPowerSeries.formalLog
            ((1 + (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ)) *
              (1 + MvPowerSeries.X 0 * MvPowerSeries.X 1))) *
        Ring.inverse ((1 + MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1) ^ 2) +
      (-MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2) *
        Ring.inverse
          ((1 + MvPowerSeries.X 0 * MvPowerSeries.X 1) *
            (1 + MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1)) +
      Ring.inverse (1 + MvPowerSeries.X 0) := by
  let x : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  let y : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  have hs : MvPowerSeries.HasSubst (σ := Fin 2) ![-x, y] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp [x, y]
  have hlog :
      (MvPowerSeries.formalLog ((1 - x) * (1 - x * y))).subst ![-x, y] =
        MvPowerSeries.formalLog ((1 + x) * (1 + x * y)) := by
    rw [MvPowerSeries.subst_formalLog hs (by simp [x, y]), ← MvPowerSeries.coe_substAlgHom hs,
      map_mul, map_sub, map_sub, map_one, map_mul, MvPowerSeries.coe_substAlgHom hs,
      MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs]
    simp [sub_neg_eq_add]
  have hinv3 :
      (Ring.inverse ((1 + y - x * y) ^ 2)).subst ![-x, y] =
        Ring.inverse ((1 + y + x * y) ^ 2) := by
    rw [subst_ringInverse_of_isUnit hs (isUnit_one_add_X_one_sub_mul.pow 2),
      ← MvPowerSeries.coe_substAlgHom hs, map_pow, map_sub, map_add, map_one, map_mul,
      MvPowerSeries.coe_substAlgHom hs, MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs]
    simp [sub_neg_eq_add]
  have hinv23 :
      (Ring.inverse ((1 - x * y) * (1 + y - x * y))).subst ![-x, y] =
        Ring.inverse ((1 + x * y) * (1 + y + x * y)) := by
    rw [subst_ringInverse_of_isUnit hs
        (isUnit_one_sub_X_zero_mul_X_one.mul isUnit_one_add_X_one_sub_mul),
      ← MvPowerSeries.coe_substAlgHom hs, map_mul, map_sub, map_sub, map_add, map_one, map_mul,
      MvPowerSeries.coe_substAlgHom hs, MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs]
    simp [sub_neg_eq_add]
  have hinv1 :
      (Ring.inverse (1 - x)).subst ![-x, y] = Ring.inverse (1 + x) := by
    rw [subst_ringInverse_of_isUnit hs isUnit_one_sub_X_zero, ← MvPowerSeries.coe_substAlgHom hs,
      map_sub, map_one, MvPowerSeries.coe_substAlgHom hs, MvPowerSeries.subst_X hs]
    simp [sub_neg_eq_add]
  change genFunA.subst ![-x, y] =
    -(y * MvPowerSeries.formalLog ((1 + x) * (1 + x * y))) * Ring.inverse ((1 + y + x * y) ^ 2) +
      (-x * y ^ 2) * Ring.inverse ((1 + x * y) * (1 + y + x * y)) + Ring.inverse (1 + x)
  rw [genFunA_def, ← MvPowerSeries.coe_substAlgHom hs, map_add, map_add, map_mul, map_mul,
    map_neg, map_mul, map_mul, map_pow, MvPowerSeries.coe_substAlgHom hs,
    MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  change -(y * (MvPowerSeries.formalLog ((1 - x) * (1 - x * y))).subst ![-x, y]) *
        (Ring.inverse ((1 + y - x * y) ^ 2)).subst ![-x, y] +
      (-x * y ^ 2) * (Ring.inverse ((1 - x * y) * (1 + y - x * y))).subst ![-x, y] +
      (Ring.inverse (1 - x)).subst ![-x, y] = _
  rw [hlog, hinv3, hinv23, hinv1]

/-- Explicit rational-logarithmic formula for $A(x, -y)$:
$A(x, -y) = \frac{y \log((1 - x)(1 + xy))}{(1 - y + xy)^2} +
\frac{x y^2}{(1 + xy)(1 - y + xy)} + \frac{1}{1 - x}$. -/
theorem genFunA_subst_neg_X_one :
    genFunA.subst ![MvPowerSeries.X 0, -MvPowerSeries.X 1] =
      (MvPowerSeries.X 1 *
          MvPowerSeries.formalLog
            ((1 - (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ)) *
              (1 + MvPowerSeries.X 0 * MvPowerSeries.X 1))) *
        Ring.inverse ((1 - MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1) ^ 2) +
      (MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2) *
        Ring.inverse
          ((1 + MvPowerSeries.X 0 * MvPowerSeries.X 1) *
            (1 - MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1)) +
      Ring.inverse (1 - MvPowerSeries.X 0) := by
  let x : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  let y : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  have hs : MvPowerSeries.HasSubst (σ := Fin 2) ![x, -y] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp [x, y]
  have hlog :
      (MvPowerSeries.formalLog ((1 - x) * (1 - x * y))).subst ![x, -y] =
        MvPowerSeries.formalLog ((1 - x) * (1 + x * y)) := by
    rw [MvPowerSeries.subst_formalLog hs (by simp [x, y]), ← MvPowerSeries.coe_substAlgHom hs,
      map_mul, map_sub, map_sub, map_one, map_mul, MvPowerSeries.coe_substAlgHom hs,
      MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs]
    simp [sub_neg_eq_add]
  have hinv3 :
      (Ring.inverse ((1 + y - x * y) ^ 2)).subst ![x, -y] =
        Ring.inverse ((1 - y + x * y) ^ 2) := by
    rw [subst_ringInverse_of_isUnit hs (isUnit_one_add_X_one_sub_mul.pow 2),
      ← MvPowerSeries.coe_substAlgHom hs, map_pow, map_sub, map_add, map_one, map_mul,
      MvPowerSeries.coe_substAlgHom hs, MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs]
    simp [sub_eq_add_neg, add_assoc]
  have hinv23 :
      (Ring.inverse ((1 - x * y) * (1 + y - x * y))).subst ![x, -y] =
        Ring.inverse ((1 + x * y) * (1 - y + x * y)) := by
    rw [subst_ringInverse_of_isUnit hs
        (isUnit_one_sub_X_zero_mul_X_one.mul isUnit_one_add_X_one_sub_mul),
      ← MvPowerSeries.coe_substAlgHom hs, map_mul, map_sub, map_sub, map_add, map_one, map_mul,
      MvPowerSeries.coe_substAlgHom hs, MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs]
    simp [sub_eq_add_neg, add_assoc]
  have hinv1 :
      (Ring.inverse (1 - x)).subst ![x, -y] = Ring.inverse (1 - x) := by
    rw [subst_ringInverse_of_isUnit hs isUnit_one_sub_X_zero, ← MvPowerSeries.coe_substAlgHom hs,
      map_sub, map_one, MvPowerSeries.coe_substAlgHom hs, MvPowerSeries.subst_X hs]
    simp
  change genFunA.subst ![x, -y] =
    (y * MvPowerSeries.formalLog ((1 - x) * (1 + x * y))) * Ring.inverse ((1 - y + x * y) ^ 2) +
      (x * y ^ 2) * Ring.inverse ((1 + x * y) * (1 - y + x * y)) + Ring.inverse (1 - x)
  rw [genFunA_def, ← MvPowerSeries.coe_substAlgHom hs, map_add, map_add, map_mul, map_mul,
    map_neg, map_mul, map_mul, map_pow, MvPowerSeries.coe_substAlgHom hs,
    MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq, neg_mul, neg_neg]
  change (y * (MvPowerSeries.formalLog ((1 - x) * (1 - x * y))).subst ![x, -y]) *
        (Ring.inverse ((1 + y - x * y) ^ 2)).subst ![x, -y] +
      (x * y ^ 2) * (Ring.inverse ((1 - x * y) * (1 + y - x * y))).subst ![x, -y] +
      (Ring.inverse (1 - x)).subst ![x, -y] = _
  rw [hlog, hinv3, hinv23, hinv1]

/-- Repaired explicit rational-logarithmic formula for $A_1(x^2, y)$ matching `\eqref{A1}` with
the corrected `-` sign on the first logarithmic term. -/
theorem genFunA₁_explicit_sq :
    genFunA₁.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1] =
      (1 / 2 : ℚ) •
        ((-(MvPowerSeries.X 1 *
              MvPowerSeries.formalLog
                ((1 - (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ)) *
                  (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1))) *
            Ring.inverse ((1 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) ^ 2) +
          (MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2) *
            Ring.inverse
              ((1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) *
                (1 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1)) +
          Ring.inverse (1 - MvPowerSeries.X 0)) +
          (-(MvPowerSeries.X 1 *
              MvPowerSeries.formalLog
                ((1 + MvPowerSeries.X 0) * (1 + MvPowerSeries.X 0 * MvPowerSeries.X 1))) *
            Ring.inverse ((1 + MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1) ^ 2) +
          (-MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2) *
            Ring.inverse
              ((1 + MvPowerSeries.X 0 * MvPowerSeries.X 1) *
                (1 + MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1)) +
          Ring.inverse (1 + MvPowerSeries.X 0))) := by
  rw [genFunA₁_subst_sq, genFunA_subst_neg_X_zero, genFunA_def]

/-- Explicit rational-logarithmic formula for $A_2(x, y^2)$ from `\eqref{A2}` and
`\eqref{Lgf77}`. -/
theorem genFunA₂_explicit_sq :
    genFunA₂.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1 ^ 2] =
      (1 / 2 : ℚ) •
        ((-(MvPowerSeries.X 1 *
              MvPowerSeries.formalLog
                ((1 - (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ)) *
                  (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1))) *
            Ring.inverse ((1 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) ^ 2) +
          (MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2) *
            Ring.inverse
              ((1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) *
                (1 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1)) +
          Ring.inverse (1 - MvPowerSeries.X 0)) +
          ((MvPowerSeries.X 1 *
              MvPowerSeries.formalLog
                ((1 - MvPowerSeries.X 0) * (1 + MvPowerSeries.X 0 * MvPowerSeries.X 1))) *
            Ring.inverse ((1 - MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1) ^ 2) +
          (MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2) *
            Ring.inverse
              ((1 + MvPowerSeries.X 0 * MvPowerSeries.X 1) *
                (1 - MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1)) +
          Ring.inverse (1 - MvPowerSeries.X 0))) := by
  rw [genFunA₂_subst_sq, genFunA_subst_neg_X_one, genFunA_def]

/-- Explicit rational-logarithmic formula for $A_3(x^2, y)$ from repaired `\eqref{A3}` and
`\eqref{Lgf77}`. -/
theorem genFunA₃_explicit_sq :
    genFunA₃.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1] =
      MvPowerSeries.X 0 *
        ((1 / 2 : ℚ) •
          ((-(MvPowerSeries.X 1 *
                MvPowerSeries.formalLog
                  ((1 - (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ)) *
                    (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1))) *
              Ring.inverse ((1 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) ^ 2) +
            (MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2) *
              Ring.inverse
                ((1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) *
                  (1 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1)) +
            Ring.inverse (1 - MvPowerSeries.X 0)) -
            (-(MvPowerSeries.X 1 *
                MvPowerSeries.formalLog
                  ((1 + MvPowerSeries.X 0) * (1 + MvPowerSeries.X 0 * MvPowerSeries.X 1))) *
              Ring.inverse ((1 + MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1) ^ 2) +
            (-MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2) *
              Ring.inverse
                ((1 + MvPowerSeries.X 0 * MvPowerSeries.X 1) *
                  (1 + MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1)) +
            Ring.inverse (1 + MvPowerSeries.X 0)))) := by
  rw [genFunA₃_subst_sq, genFunA_subst_neg_X_zero, genFunA_def]

/-- Explicit rational-logarithmic formula for $A_4(x, y^2)$ from repaired `\eqref{A4}` and
`\eqref{Lgf77}`. -/
theorem genFunA₄_explicit_sq :
    genFunA₄.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1 ^ 2] =
      MvPowerSeries.X 1 *
        ((1 / 2 : ℚ) •
          ((-(MvPowerSeries.X 1 *
                MvPowerSeries.formalLog
                  ((1 - (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ)) *
                    (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1))) *
              Ring.inverse ((1 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) ^ 2) +
            (MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2) *
              Ring.inverse
                ((1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) *
                  (1 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1)) +
            Ring.inverse (1 - MvPowerSeries.X 0)) -
            ((MvPowerSeries.X 1 *
                MvPowerSeries.formalLog
                  ((1 - MvPowerSeries.X 0) * (1 + MvPowerSeries.X 0 * MvPowerSeries.X 1))) *
              Ring.inverse ((1 - MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1) ^ 2) +
            (MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2) *
              Ring.inverse
                ((1 + MvPowerSeries.X 0 * MvPowerSeries.X 1) *
                  (1 - MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1)) +
            Ring.inverse (1 - MvPowerSeries.X 0)))) := by
  rw [genFunA₄_subst_sq, genFunA_subst_neg_X_one, genFunA_def]

end ExtractionAndExplicit

/-! ### Compiled-Source Discrepancy Disproofs -/

section Errata

/-- Erratum 2 counterexample: the unshifted odd-row extraction
$\frac{A(\sqrt{x}, y) - A(-\sqrt{x}, y)}{2\sqrt{x}}$ (`\eqref{A3}` without the outer factor $x$)
has $[x^1 y^1] = \binom{3}{1}^{-1} = \frac{1}{3} \ne 1 = \binom{1}{1}^{-1}$. -/
theorem erratum_printed_A3_coeff_one_one :
    bivCoeff 1 1 (oddRowZeroBasedExtract genFunA) ≠ recipBinom (2 * 1 - 1) 1 := by
  rw [bivCoeff_oddRowZeroBasedExtract, bivCoeff_genFunA, recipBinom_def, recipBinom_def]
  norm_num

/-- Erratum 2 counterexample: the unshifted odd-column extraction
$\frac{A(x, \sqrt{y}) - A(x, -\sqrt{y})}{2\sqrt{y}}$ (`\eqref{A4}` without the outer factor $y$)
has $[x^2 y^1] = \binom{2}{3}^{-1} = 0 \ne \frac{1}{2} = \binom{2}{1}^{-1}$. -/
theorem erratum_printed_A4_coeff_two_one :
    bivCoeff 2 1 (oddColZeroBasedExtract genFunA) ≠ recipBinom 2 (2 * 1 - 1) := by
  rw [bivCoeff_oddColZeroBasedExtract, bivCoeff_genFunA, recipBinom_def, recipBinom_def]
  norm_num

/-- Erratum 3 counterexample: taking `+` instead of `-` on the first logarithmic term in the
explicit formula for $A_1(x^2, y)$ produces
$[x^2 y^1] = 0 \ne \frac{1}{2} = [x^1 y^1] A_1(x, y)$. -/
theorem erratum_printed_A1_sign_coeff_one_one :
    bivCoeff 2 1
        ((1 / 2 : ℚ) •
          (((MvPowerSeries.X 1 *
                MvPowerSeries.formalLog
                  ((1 - (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ)) *
                    (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1))) *
              Ring.inverse
                ((1 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) ^ 2) +
            (MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2) *
              Ring.inverse
                ((1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) *
                  (1 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1)) +
            Ring.inverse (1 - MvPowerSeries.X 0)) +
            genFunA.subst ![-MvPowerSeries.X 0, MvPowerSeries.X 1])) ≠
      bivCoeff 1 1 genFunA₁ := by
  let x : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  let y : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  let d3sq : MvPowerSeries (Fin 2) ℚ := (1 + y - x * y) ^ 2
  let T : MvPowerSeries (Fin 2) ℚ :=
    (y * MvPowerSeries.formalLog ((1 - x) * (1 - x * y))) * Ring.inverse d3sq
  let R2 : MvPowerSeries (Fin 2) ℚ :=
    (x * y ^ 2) * Ring.inverse ((1 - x * y) * (1 + y - x * y))
  let R3 : MvPowerSeries (Fin 2) ℚ := Ring.inverse (1 - x)
  have hrewrite :
      (1 / 2 : ℚ) • ((T + R2 + R3) + genFunA.subst ![-x, y]) =
        T + genFunA₁.subst ![x ^ 2, y] := by
    have hT_add : T + R2 + R3 = (2 : ℚ) • T + genFunA := by
      rw [genFunA_def]
      dsimp only [T, R2, R3, d3sq, x, y]
      rw [neg_mul, two_smul]
      abel
    rw [genFunA₁_subst_sq, hT_add, add_assoc, smul_add, smul_smul,
      show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_smul]
  have hsub21 :
      bivCoeff 2 1 (genFunA₁.subst ![x ^ 2, y]) = bivCoeff 1 1 genFunA₁ := by
    rw [bivCoeff_subst_finTwo_trunc (by simp [x]) (by simp [y]) genFunA₁ (N := 3) (by omega)]
    have hinner : ∀ a ∈ Finset.range 4,
        (∑ b ∈ Finset.range 4, bivCoeff a b genFunA₁ * bivCoeff 2 1 ((x ^ 2) ^ a * y ^ b)) =
          if a = 1 then bivCoeff 1 1 genFunA₁ else 0 := fun a _ ↦ by
      rw [Finset.sum_eq_single 1]
      · dsimp only [x, y]
        rw [pow_one, ← pow_mul, ← pow_one (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ),
          bivCoeff_X_zero_pow_mul_X_one_pow]
        split_ifs with h1 h2 h2
        · rw [h2, mul_one]
        · exfalso; apply h2; omega
        · exfalso; apply h1; exact ⟨by omega, rfl⟩
        · exact mul_zero _
      · intro b _ hb1
        dsimp only [x, y]
        rw [← pow_mul, bivCoeff_X_zero_pow_mul_X_one_pow,
          ite_eq_right (fun ⟨_, h⟩ ↦ hb1 h.symm), mul_zero]
      · intro hmem
        exact absurd (Finset.mem_range.mpr (by omega)) hmem
    rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single 1]
    · simp
    · intro a _ ha1
      simp [ha1]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hd3sq_zero : ∀ r : ℕ, bivCoeff r 0 d3sq = if r = 0 then 1 else 0 := by
    intro r
    have hpow : d3sq = 1 + y * (2 + y - 2 * x - 2 * x * y + x ^ 2 * y) := by
      dsimp only [d3sq, x, y]
      ring
    rw [hpow, bivCoeff_add, bivCoeff_one, bivCoeff_zero_X_one_mul, add_zero]
    simp
  have hinv_zero : ∀ k : ℕ, bivCoeff k 0 (Ring.inverse d3sq) = if k = 0 then 1 else 0 := by
    intro k
    have hmul := congrArg (bivCoeff k 0)
      (Ring.mul_inverse_cancel d3sq (isUnit_one_add_X_one_sub_mul.pow 2))
    rw [bivCoeff_mul, bivCoeff_one] at hmul
    simp only [Nat.zero_add, Finset.sum_range_one, tsub_zero] at hmul
    have h0 : (∑ i ∈ Finset.range (k + 1),
        bivCoeff i 0 d3sq * bivCoeff (k - i) 0 (Ring.inverse d3sq)) =
        bivCoeff k 0 (Ring.inverse d3sq) := by
      rw [Finset.sum_eq_single 0]
      · simp [hd3sq_zero]
      · intro i _ hi0
        rw [hd3sq_zero, ite_eq_right hi0, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) hmem
    rw [h0] at hmul
    simpa using hmul
  have hlog_z : ∀ k : ℕ, bivCoeff k 0 (MvPowerSeries.formalLog (1 - x * y)) = 0 := by
    intro k
    rw [MvPowerSeries.formalLog_def, show (1 - x * y) - 1 = -(x * y) by ring,
      bivCoeff_subst_powerSeries (PowerSeries.log ℚ) (by simp [x, y]) k 0]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rcases r with _ | r'
    · simp
    · rw [pow_succ', show -(x * y) * (-(x * y)) ^ r' = y * (-x * (-(x * y)) ^ r') by ring,
        bivCoeff_zero_X_one_mul, mul_zero]
  have hT21 : bivCoeff 2 1 T = -1 / 2 := by
    dsimp only [T]
    rw [mul_assoc y, bivCoeff_X_one_mul, bivCoeff_mul]
    simp only [Nat.zero_add, Finset.sum_range_one, tsub_zero]
    have hmul_log : MvPowerSeries.formalLog ((1 - x) * (1 - x * y)) =
        MvPowerSeries.formalLog (1 - x) + MvPowerSeries.formalLog (1 - x * y) :=
      MvPowerSeries.formalLog_mul (by simp [x]) (by simp [x, y])
    have hterm : ∀ i ∈ Finset.range 3,
        bivCoeff i 0 (MvPowerSeries.formalLog ((1 - x) * (1 - x * y))) *
          bivCoeff (2 - i) 0 (Ring.inverse d3sq) =
          if i = 2 then bivCoeff 2 0 (MvPowerSeries.formalLog (1 - x)) else 0 := by
      intro i hi
      have hi3 : i < 3 := Finset.mem_range.mp hi
      rw [hmul_log, bivCoeff_add, hlog_z, add_zero, hinv_zero]
      by_cases hi2 : i = 2
      · subst hi2
        simp
      · rw [ite_eq_right (by omega), mul_zero, ite_eq_right hi2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single 2]
    · dsimp only [x]
      simp only [↓reduceIte, bivCoeff_formalLog_one_sub_X_zero]
      norm_num
    · intro i _ hi2
      rw [ite_eq_right hi2]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  change bivCoeff 2 1 ((1 / 2 : ℚ) • ((T + R2 + R3) + genFunA.subst ![-x, y])) ≠
    bivCoeff 1 1 genFunA₁
  rw [hrewrite, bivCoeff_add, hsub21, hT21]
  norm_num

end Errata

end Papers.arxiv_2602_07822
