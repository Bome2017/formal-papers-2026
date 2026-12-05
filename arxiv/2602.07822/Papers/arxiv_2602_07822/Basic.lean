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

public import PaperLib.Combinatorics.Riordan.Basic
public import PaperLib.RingTheory.MvPowerSeries.ExpLog
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import TauCeti.RingTheory.MvPowerSeries.Primitive.Basic
public import TauCeti.RingTheory.PowerSeries.Log

import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.RingTheory.MvPowerSeries.Equiv
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Basic Reciprocal Binomial Triangle, Bivariate Indexing, and Reference Series

Foundational definitions and reference generating series for Dmitry Kruchinin and Vladimir
Kruchinin, *"A Family of Generating Functions for Reciprocal Binomial Coefficients and Its
Applications"* (`arXiv:2602.07822`, Sections 1 and 2.1--2.3 of
`ReciprecalBinomial_26_AAM_v3_engl.tex`).

## Main declarations

- **Reciprocal binomial coefficients and exponential triangle (Section 1)**:
  `Papers.arxiv_2602_07822.recipBinom`, `recipBinom_def`, `recipBinom_of_lt`,
  `recipBinom_zero_right`, `recipBinom_self`, `recipBinom_pos`, `recipBinom_mul_choose`,
  `recipBinom_symm`, `factorial_mul_recipBinom`, `recipBinom_eq_factorial_div`,
  `Papers.arxiv_2602_07822.expRecipTriangle`, `expRecipTriangle_def`,
  `expRecipTriangle_apply`, `expRecipTriangle_of_lt`,
  `expRecipTriangle_eq_factorial_mul_recipBinom`.
- **Bivariate formal power series toolkit (Section 2.1)**:
  `Papers.arxiv_2602_07822.bivIdx`, `bivIdx_def`, `Papers.arxiv_2602_07822.bivCoeff`,
  `bivCoeff_def`, `Papers.arxiv_2602_07822.mkBiv`, `mkBiv_def`, `bivExt`, `bivCoeff_mul`,
  `bivCoeff_X_zero_pow_mul`, `bivCoeff_X_one_pow_mul`, `bivCoeff_X_zero_pow_mul_X_one_pow`,
  `bivCoeff_toMvPowerSeries_zero`, `bivCoeff_toMvPowerSeries_one`, `bivCoeff_pderiv_zero`,
  `bivCoeff_pderiv_one`, `bivCoeff_primitive_zero_left`, `bivCoeff_primitive_zero_succ`,
  `bivCoeff_primitive_one_left`, `bivCoeff_primitive_one_succ`.
- **Reference generating functions (Section 2.2)**:
  `coeff_logOf_one_add_X`, `Papers.arxiv_2602_07822.dilogSeries`, `dilogSeries_def`,
  `X_mul_derivative_dilogSeries`, `Papers.arxiv_2602_07822.harmonicSeries`, `harmonicSeries_def`,
  `one_sub_X_mul_harmonicSeries`, `harmonicSeries_eq`, `Papers.arxiv_2602_07822.fibonacciSeries`,
  `fibonacciSeries_def`, `one_sub_X_sub_X_sq_mul_fibonacciSeries`,
  `Papers.arxiv_2602_07822.altShiftedFibonacciSeries`, `altShiftedFibonacciSeries_def`,
  `one_add_X_sub_X_sq_mul_altShiftedFibonacciSeries`.

## Source correspondence

Corresponds to `ReciprecalBinomial_26_AAM_v3_engl.tex`:
- Section 1 (`T(n, m) = \binom{n}{m}^{-1}`, $T_e(n, m)$):
  `recipBinom`, `expRecipTriangle`, `factorial_mul_recipBinom`, `recipBinom_eq_factorial_div`.
- Section 2.1 (`[x^n y^m] G(x, y)`): `bivIdx`, `bivCoeff`, `mkBiv`, `bivExt`.
- Section 2.2 (Reference generating functions):
  - $\log(1 + x)$: `coeff_logOf_one_add_X`;
  - $\mathrm{Li}_2(x)$: `dilogSeries`, `coeff_dilogSeries`, `X_mul_derivative_dilogSeries`;
  - $H(x)$: `harmonicSeries`, `one_sub_X_mul_harmonicSeries`, `harmonicSeries_eq`;
  - $F(x)$: `fibonacciSeries`, `one_sub_X_sub_X_sq_mul_fibonacciSeries`.
- Section 2.3 (Riordan arrays): `Combinatorics.RiordanArray` and
  `Combinatorics.RiordanArray.ltMulVec_toMatrix_apply`
  (`PaperLib.Combinatorics.Riordan.Basic`).
-/

public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2602_07822

/-! ### Reciprocal Binomial Coefficients and Exponential Triangle -/

section RecipBinom

/-- The reciprocal binomial coefficient $T(n, m) = \binom{n}{m}^{-1} \in \mathbb{Q}$, equal to
`((n.choose m : ℚ)⁻¹)` (so `0` when `n < m`). -/
def recipBinom (n m : ℕ) : ℚ :=
  (n.choose m : ℚ)⁻¹

/-- Definitional unfolding of `Papers.arxiv_2602_07822.recipBinom`. -/
theorem recipBinom_def (n m : ℕ) : recipBinom n m = (n.choose m : ℚ)⁻¹ := by rfl

@[simp, grind =]
theorem recipBinom_of_lt {n m : ℕ} (h : n < m) : recipBinom n m = 0 := by
  simp [recipBinom_def, Nat.choose_eq_zero_of_lt h]

@[simp, grind =]
theorem recipBinom_zero_right (n : ℕ) : recipBinom n 0 = 1 := by
  simp [recipBinom_def]

@[simp, grind =]
theorem recipBinom_self (n : ℕ) : recipBinom n n = 1 := by
  simp [recipBinom_def]

/-- Positivity of `recipBinom n m` whenever `m ≤ n`. -/
theorem recipBinom_pos {n m : ℕ} (h : m ≤ n) : 0 < recipBinom n m := by
  rw [recipBinom_def, inv_pos]
  exact_mod_cast Nat.choose_pos h

/-- Multiplicative inverse property `recipBinom n m * (n.choose m : ℚ) = 1` for `m ≤ n`. -/
theorem recipBinom_mul_choose {n m : ℕ} (h : m ≤ n) :
    recipBinom n m * (n.choose m : ℚ) = 1 := by
  rw [recipBinom_def]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos h).ne')

/-- Pascal symmetry for reciprocal binomial coefficients when `m ≤ n`. -/
theorem recipBinom_symm {n m : ℕ} (h : m ≤ n) :
    recipBinom n (n - m) = recipBinom n m := by
  rw [recipBinom_def, recipBinom_def, Nat.choose_symm h]

/-- Exponential triangle identity $T_e(n, m) = n! \cdot \binom{n}{m}^{-1} = m! (n - m)!$ for
`m ≤ n`. -/
theorem factorial_mul_recipBinom {n m : ℕ} (h : m ≤ n) :
    (n.factorial : ℚ) * recipBinom n m = (m.factorial * (n - m).factorial : ℚ) := by
  have hch : (n.choose m : ℚ) * (m.factorial * (n - m).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast (by simpa [Nat.mul_assoc] using Nat.choose_mul_factorial_mul_factorial h)
  calc
    (n.factorial : ℚ) * recipBinom n m
      = ((n.choose m : ℚ) * (m.factorial * (n - m).factorial : ℚ)) * recipBinom n m := by
          rw [hch]
    _ = (m.factorial * (n - m).factorial : ℚ) * (recipBinom n m * (n.choose m : ℚ)) := by ring
    _ = (m.factorial * (n - m).factorial : ℚ) := by rw [recipBinom_mul_choose h, mul_one]

/-- Factorial ratio representation $\binom{n}{m}^{-1} = \frac{m!(n - m)!}{n!}$ for `m ≤ n`. -/
theorem recipBinom_eq_factorial_div {n m : ℕ} (h : m ≤ n) :
    recipBinom n m = (m.factorial * (n - m).factorial : ℚ) / (n.factorial : ℚ) := by
  have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [eq_div_iff hfn, mul_comm]
  exact factorial_mul_recipBinom h

/-- The exponential reciprocal triangle $T_e(n, m) = m!(n - m)!$ for $m \le n$ (and $0$ for
$n < m$). -/
def expRecipTriangle (n m : ℕ) : ℕ :=
  if m ≤ n then m.factorial * (n - m).factorial else 0

/-- Definitional unfolding of `Papers.arxiv_2602_07822.expRecipTriangle`. -/
theorem expRecipTriangle_def (n m : ℕ) :
    expRecipTriangle n m = if m ≤ n then m.factorial * (n - m).factorial else 0 := by rfl

@[simp, grind =]
theorem expRecipTriangle_apply {n m : ℕ} (h : m ≤ n) :
    expRecipTriangle n m = m.factorial * (n - m).factorial := by
  rw [expRecipTriangle_def, ite_eq_left h]

@[simp, grind =]
theorem expRecipTriangle_of_lt {n m : ℕ} (h : n < m) : expRecipTriangle n m = 0 := by
  rw [expRecipTriangle_def, ite_eq_right (not_le.mpr h)]

/-- Compatibility $T_e(n, m) = n! \cdot T(n, m)$ in $\mathbb{Q}$ for $m \le n$. -/
theorem expRecipTriangle_eq_factorial_mul_recipBinom {n m : ℕ} (h : m ≤ n) :
    (expRecipTriangle n m : ℚ) = (n.factorial : ℚ) * recipBinom n m := by
  rw [expRecipTriangle_apply h]
  push_cast
  exact (factorial_mul_recipBinom h).symm

end RecipBinom

/-! ### Bivariate Formal Power Series Toolkit -/

section BivariateCoeff

/-- Monomial multi-index $x^n y^m$ in `Fin 2 →₀ ℕ`. -/
noncomputable def bivIdx (n m : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 n + Finsupp.single 1 m

/-- Definitional unfolding of `Papers.arxiv_2602_07822.bivIdx`. -/
theorem bivIdx_def (n m : ℕ) : bivIdx n m = Finsupp.single 0 n + Finsupp.single 1 m := by rfl

@[simp]
theorem bivIdx_apply_zero (n m : ℕ) : bivIdx n m 0 = n := by
  simp [bivIdx_def]

@[simp]
theorem bivIdx_apply_one (n m : ℕ) : bivIdx n m 1 = m := by
  simp [bivIdx_def]

theorem bivIdx_zero_zero : bivIdx 0 0 = 0 := by
  simp [bivIdx_def]

@[simp]
theorem bivIdx_single_zero (n : ℕ) : bivIdx n 0 = Finsupp.single 0 n := by
  simp [bivIdx_def]

@[simp]
theorem bivIdx_single_one (m : ℕ) : bivIdx 0 m = Finsupp.single 1 m := by
  simp [bivIdx_def]

theorem bivIdx_add (n₁ m₁ n₂ m₂ : ℕ) :
    bivIdx (n₁ + n₂) (m₁ + m₂) = bivIdx n₁ m₁ + bivIdx n₂ m₂ := by
  ext i
  fin_cases i <;> simp

theorem bivIdx_eq_iff {d : Fin 2 →₀ ℕ} {n m : ℕ} :
    d = bivIdx n m ↔ d 0 = n ∧ d 1 = m := by
  constructor
  · rintro rfl; exact ⟨bivIdx_apply_zero n m, bivIdx_apply_one n m⟩
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simp [h0, h1]

theorem eq_bivIdx (d : Fin 2 →₀ ℕ) : d = bivIdx (d 0) (d 1) :=
  bivIdx_eq_iff.mpr ⟨rfl, rfl⟩

@[simp]
theorem bivIdx_inj {n₁ m₁ n₂ m₂ : ℕ} :
    bivIdx n₁ m₁ = bivIdx n₂ m₂ ↔ n₁ = n₂ ∧ m₁ = m₂ := by
  rw [bivIdx_eq_iff, bivIdx_apply_zero, bivIdx_apply_one, and_comm, eq_comm,
    and_congr_right (fun _ ↦ eq_comm)]

@[simp]
theorem degree_bivIdx (n m : ℕ) : (bivIdx n m).degree = n + m := by
  rw [bivIdx_def, map_add, Finsupp.degree_single, Finsupp.degree_single]

variable {R : Type*}

/-- Coefficient `[x^n y^m] f` of a bivariate formal power series `f : MvPowerSeries (Fin 2) R`. -/
noncomputable def bivCoeff [Semiring R] (n m : ℕ) (f : MvPowerSeries (Fin 2) R) : R :=
  MvPowerSeries.coeff (bivIdx n m) f

/-- Definitional unfolding of `Papers.arxiv_2602_07822.bivCoeff`. -/
theorem bivCoeff_def [Semiring R] (n m : ℕ) (f : MvPowerSeries (Fin 2) R) :
    bivCoeff n m f = MvPowerSeries.coeff (bivIdx n m) f := by rfl

/-- Construct a bivariate formal power series from its `(n, m)` coefficient function. -/
def mkBiv (c : ℕ → ℕ → R) : MvPowerSeries (Fin 2) R :=
  fun d ↦ c (d 0) (d 1)

/-- Definitional unfolding of `Papers.arxiv_2602_07822.mkBiv`. -/
theorem mkBiv_def (c : ℕ → ℕ → R) : mkBiv c = fun d : Fin 2 →₀ ℕ ↦ c (d 0) (d 1) := by rfl

@[simp, grind =]
theorem bivCoeff_mkBiv [Semiring R] (c : ℕ → ℕ → R) (n m : ℕ) :
    bivCoeff n m (mkBiv c) = c n m := by
  rw [bivCoeff_def, MvPowerSeries.coeff_apply, mkBiv_def]
  simp

/-- Bivariate coefficient extensionality on `MvPowerSeries (Fin 2) R`. -/
theorem bivExt [Semiring R] {f g : MvPowerSeries (Fin 2) R}
    (h : ∀ n m, bivCoeff n m f = bivCoeff n m g) : f = g := by
  ext d
  rw [eq_bivIdx d]
  exact h (d 0) (d 1)

section SemiringBiv

variable [Semiring R]

@[simp]
theorem bivCoeff_zero (n m : ℕ) : bivCoeff n m (0 : MvPowerSeries (Fin 2) R) = 0 := by
  rw [bivCoeff_def, map_zero]

@[simp]
theorem bivCoeff_add (n m : ℕ) (f g : MvPowerSeries (Fin 2) R) :
    bivCoeff n m (f + g) = bivCoeff n m f + bivCoeff n m g := by
  rw [bivCoeff_def, map_add, bivCoeff_def, bivCoeff_def]

@[simp]
theorem bivCoeff_smul (a : R) (n m : ℕ) (f : MvPowerSeries (Fin 2) R) :
    bivCoeff n m (a • f) = a * bivCoeff n m f := by
  rw [bivCoeff_def, MvPowerSeries.coeff_smul, bivCoeff_def]

@[simp]
theorem bivCoeff_C (r : R) (n m : ℕ) :
    bivCoeff n m (MvPowerSeries.C r) = if n = 0 ∧ m = 0 then r else 0 := by
  rw [bivCoeff_def, MvPowerSeries.coeff_C]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; apply h2
    rw [← bivIdx_zero_zero, bivIdx_inj] at h1
    exact h1
  · exfalso; apply h1
    rw [← bivIdx_zero_zero, bivIdx_inj]
    exact h2
  · rfl

@[simp]
theorem bivCoeff_one (n m : ℕ) :
    bivCoeff n m (1 : MvPowerSeries (Fin 2) R) = if n = 0 ∧ m = 0 then 1 else 0 := by
  rw [← map_one (MvPowerSeries.C : R →+* MvPowerSeries (Fin 2) R), bivCoeff_C]

theorem bivCoeff_zero_zero (f : MvPowerSeries (Fin 2) R) :
    bivCoeff 0 0 f = MvPowerSeries.constantCoeff f := by
  rw [bivCoeff_def, bivIdx_zero_zero, MvPowerSeries.coeff_zero_eq_constantCoeff]

@[simp]
theorem bivCoeff_X_zero (n m : ℕ) :
    bivCoeff n m (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) =
      if n = 1 ∧ m = 0 then 1 else 0 := by
  rw [bivCoeff_def, MvPowerSeries.coeff_X, ← bivIdx_single_zero 1]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; apply h2; exact bivIdx_inj.mp h1
  · exfalso; apply h1; exact bivIdx_inj.mpr h2
  · rfl

@[simp]
theorem bivCoeff_X_one (n m : ℕ) :
    bivCoeff n m (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) =
      if n = 0 ∧ m = 1 then 1 else 0 := by
  rw [bivCoeff_def, MvPowerSeries.coeff_X, ← bivIdx_single_one 1]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; apply h2; exact bivIdx_inj.mp h1
  · exfalso; apply h1; exact bivIdx_inj.mpr h2
  · rfl

theorem bivCoeff_monomial (a b n m : ℕ) (r : R) :
    bivCoeff n m (MvPowerSeries.monomial (bivIdx a b) r) =
      if n = a ∧ m = b then r else 0 := by
  classical
  rw [bivCoeff_def, MvPowerSeries.coeff_monomial]
  split_ifs with h1 h2 h2
  · rfl
  · rw [bivIdx_inj] at h1; exfalso; omega
  · rw [bivIdx_inj] at h1; exfalso; omega
  · rfl

theorem bivCoeff_map {S : Type*} [Semiring S] (φ : R →+* S) (n m : ℕ)
    (f : MvPowerSeries (Fin 2) R) :
    bivCoeff n m (MvPowerSeries.map φ f) = φ (bivCoeff n m f) := by
  rw [bivCoeff_def, MvPowerSeries.coeff_map, bivCoeff_def]

/-- Bivariate Cauchy product formula for `bivCoeff n m (f * g)`. -/
theorem bivCoeff_mul (n m : ℕ) (f g : MvPowerSeries (Fin 2) R) :
    bivCoeff n m (f * g) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        bivCoeff i j f * bivCoeff (n - i) (m - j) g := by
  classical
  rw [bivCoeff_def, MvPowerSeries.coeff_mul]
  let S : Finset ((Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)) :=
    (Finset.range (n + 1) ×ˢ Finset.range (m + 1)).image
      fun ij ↦ (bivIdx ij.1 ij.2, bivIdx (n - ij.1) (m - ij.2))
  have hS : Finset.antidiagonal (bivIdx n m) = S := by
    ext ⟨a, b⟩
    simp only [Finset.mem_antidiagonal, S, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Prod.exists]
    constructor
    · intro hab
      have h0 : a 0 + b 0 = n := by
        simpa [bivIdx_apply_zero] using congrFun (congrArg DFunLike.coe hab) 0
      have h1 : a 1 + b 1 = m := by
        simpa [bivIdx_apply_one] using congrFun (congrArg DFunLike.coe hab) 1
      have ha : bivIdx (a 0) (a 1) = a := (eq_bivIdx a).symm
      have hb : bivIdx (n - a 0) (m - a 1) = b :=
        (bivIdx_eq_iff.mpr ⟨by omega, by omega⟩).symm
      exact ⟨a 0, a 1, ⟨by omega, by omega⟩, Prod.ext ha hb⟩
    · rintro ⟨i, j, ⟨hi, hj⟩, h⟩
      obtain ⟨ha, hb⟩ := Prod.mk.inj h
      rw [← ha, ← hb, ← bivIdx_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hi),
        Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hj)]
  rw [hS, Finset.sum_image]
  · rw [Finset.sum_product]
    rfl
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
    have ha := (bivIdx_inj).mp (Prod.ext_iff.mp h).1
    exact Prod.ext ha.1 ha.2

theorem bivCoeff_X_zero_mul (n m : ℕ) (f : MvPowerSeries (Fin 2) R) :
    bivCoeff (n + 1) m (MvPowerSeries.X 0 * f) = bivCoeff n m f := by
  rw [bivCoeff_def, MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
  have hle : Finsupp.single (0 : Fin 2) 1 ≤ bivIdx (n + 1) m := by
    intro i; fin_cases i <;> simp
  have hsub : bivIdx (n + 1) m - Finsupp.single 0 1 = bivIdx n m := by
    ext i; fin_cases i <;> simp
  rw [ite_eq_left hle, hsub, one_mul, bivCoeff_def]

theorem bivCoeff_zero_X_zero_mul (m : ℕ) (f : MvPowerSeries (Fin 2) R) :
    bivCoeff 0 m (MvPowerSeries.X 0 * f) = 0 := by
  rw [bivCoeff_def, MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
  have hnot : ¬ Finsupp.single (0 : Fin 2) 1 ≤ bivIdx 0 m := fun h ↦ by
    have := h 0
    simp at this
  rw [ite_eq_right hnot]

theorem bivCoeff_X_one_mul (n m : ℕ) (f : MvPowerSeries (Fin 2) R) :
    bivCoeff n (m + 1) (MvPowerSeries.X 1 * f) = bivCoeff n m f := by
  rw [bivCoeff_def, MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
  have hle : Finsupp.single (1 : Fin 2) 1 ≤ bivIdx n (m + 1) := by
    intro i; fin_cases i <;> simp
  have hsub : bivIdx n (m + 1) - Finsupp.single 1 1 = bivIdx n m := by
    ext i; fin_cases i <;> simp
  rw [ite_eq_left hle, hsub, one_mul, bivCoeff_def]

theorem bivCoeff_zero_X_one_mul (n : ℕ) (f : MvPowerSeries (Fin 2) R) :
    bivCoeff n 0 (MvPowerSeries.X 1 * f) = 0 := by
  rw [bivCoeff_def, MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
  have hnot : ¬ Finsupp.single (1 : Fin 2) 1 ≤ bivIdx n 0 := fun h ↦ by
    have := h 1
    simp at this
  rw [ite_eq_right hnot]

theorem bivCoeff_X_pow_mul (a b n m : ℕ) (f : MvPowerSeries (Fin 2) R) :
    bivCoeff (n + a) (m + b) (MvPowerSeries.X 0 ^ a * MvPowerSeries.X 1 ^ b * f) =
      bivCoeff n m f := by
  induction a with
  | zero =>
    rw [Nat.add_zero, pow_zero, one_mul]
    induction b with
    | zero => simp
    | succ b ih =>
      rw [show m + (b + 1) = m + b + 1 by omega, pow_succ', mul_assoc, bivCoeff_X_one_mul, ih]
  | succ a ih =>
    rw [show n + (a + 1) = n + a + 1 by omega, pow_succ', mul_assoc, mul_assoc,
      bivCoeff_X_zero_mul, ← mul_assoc, ih]

theorem bivCoeff_X_zero_pow_mul (a n m : ℕ) (f : MvPowerSeries (Fin 2) R) :
    bivCoeff n m (MvPowerSeries.X 0 ^ a * f) =
      if a ≤ n then bivCoeff (n - a) m f else 0 := by
  induction a generalizing n with
  | zero => simp
  | succ a ih =>
    cases n with
    | zero =>
      rw [pow_succ', mul_assoc, bivCoeff_zero_X_zero_mul, ite_eq_right (by omega)]
    | succ k =>
      rw [pow_succ', mul_assoc, bivCoeff_X_zero_mul, ih k]
      split_ifs with h1 h2 h2
      · rw [Nat.succ_sub_succ]
      · exfalso; omega
      · exfalso; omega
      · rfl

theorem bivCoeff_X_one_pow_mul (b n m : ℕ) (f : MvPowerSeries (Fin 2) R) :
    bivCoeff n m (MvPowerSeries.X 1 ^ b * f) =
      if b ≤ m then bivCoeff n (m - b) f else 0 := by
  induction b generalizing m with
  | zero => simp
  | succ b ih =>
    cases m with
    | zero =>
      rw [pow_succ', mul_assoc, bivCoeff_zero_X_one_mul, ite_eq_right (by omega)]
    | succ k =>
      rw [pow_succ', mul_assoc, bivCoeff_X_one_mul, ih k]
      split_ifs with h1 h2 h2
      · rw [Nat.succ_sub_succ]
      · exfalso; omega
      · exfalso; omega
      · rfl

theorem bivCoeff_X_zero_pow_mul_X_one_pow (a b n m : ℕ) :
    bivCoeff n m ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) ^ a * MvPowerSeries.X 1 ^ b) =
      if n = a ∧ m = b then 1 else 0 := by
  rw [bivCoeff_X_zero_pow_mul, ← mul_one (MvPowerSeries.X 1 ^ b : MvPowerSeries (Fin 2) R),
    bivCoeff_X_one_pow_mul]
  by_cases hna : n = a <;> by_cases hmb : m = b <;> simp [hna, hmb] <;> omega

end SemiringBiv

section CommSemiringBiv

variable [CommSemiring R]

theorem bivCoeff_toMvPowerSeries_zero (w : PowerSeries R) (n m : ℕ) :
    bivCoeff n m (w.toMvPowerSeries (0 : Fin 2)) = if m = 0 then PowerSeries.coeff n w else 0 := by
  rw [bivCoeff_def, PowerSeries.coeff_toMvPowerSeries, bivIdx_apply_zero]
  by_cases hm : m = 0
  · subst hm
    simp
  · have hne : bivIdx n m ≠ Finsupp.single 0 n := fun h ↦
      hm (by simpa using congrFun (congrArg DFunLike.coe h) 1)
    simp [hne, hm]

theorem bivCoeff_toMvPowerSeries_one (w : PowerSeries R) (n m : ℕ) :
    bivCoeff n m (w.toMvPowerSeries (1 : Fin 2)) = if n = 0 then PowerSeries.coeff m w else 0 := by
  rw [bivCoeff_def, PowerSeries.coeff_toMvPowerSeries, bivIdx_apply_one]
  by_cases hn : n = 0
  · subst hn
    simp
  · have hne : bivIdx n m ≠ Finsupp.single 1 m := fun h ↦
      hn (by simpa using congrFun (congrArg DFunLike.coe h) 0)
    simp [hne, hn]

theorem bivCoeff_pderiv_zero (n m : ℕ) (f : MvPowerSeries (Fin 2) R) :
    bivCoeff n m (MvPowerSeries.pderiv 0 f) = bivCoeff (n + 1) m f * ((n : R) + 1) := by
  have hidx : bivIdx n m + Finsupp.single 0 1 = bivIdx (n + 1) m := by
    ext i; fin_cases i <;> simp
  rw [bivCoeff_def, MvPowerSeries.coeff_pderiv, hidx, bivCoeff_def, bivIdx_apply_zero]

theorem bivCoeff_pderiv_one (n m : ℕ) (f : MvPowerSeries (Fin 2) R) :
    bivCoeff n m (MvPowerSeries.pderiv 1 f) = bivCoeff n (m + 1) f * ((m : R) + 1) := by
  have hidx : bivIdx n m + Finsupp.single 1 1 = bivIdx n (m + 1) := by
    ext i; fin_cases i <;> simp
  rw [bivCoeff_def, MvPowerSeries.coeff_pderiv, hidx, bivCoeff_def, bivIdx_apply_one]

section PrimitiveBiv

variable [Algebra ℚ R]

theorem bivCoeff_primitive_zero_left (m : ℕ) (f : MvPowerSeries (Fin 2) R) :
    bivCoeff 0 m (MvPowerSeries.primitive 0 f) = 0 :=
  MvPowerSeries.coeff_primitive_of_eq_zero 0 f (bivIdx_apply_zero 0 m)

theorem bivCoeff_primitive_zero_succ (n m : ℕ) (f : MvPowerSeries (Fin 2) R) :
    bivCoeff (n + 1) m (MvPowerSeries.primitive 0 f) =
      ((n : ℚ) + 1)⁻¹ • bivCoeff n m f := by
  have hidx : bivIdx (n + 1) m = bivIdx n m + Finsupp.single 0 1 := by
    ext i; fin_cases i <;> simp
  rw [bivCoeff_def, hidx, MvPowerSeries.coeff_add_single_primitive, bivIdx_apply_zero, bivCoeff_def]

theorem bivCoeff_primitive_one_left (n : ℕ) (f : MvPowerSeries (Fin 2) R) :
    bivCoeff n 0 (MvPowerSeries.primitive 1 f) = 0 :=
  MvPowerSeries.coeff_primitive_of_eq_zero 1 f (bivIdx_apply_one n 0)

theorem bivCoeff_primitive_one_succ (n m : ℕ) (f : MvPowerSeries (Fin 2) R) :
    bivCoeff n (m + 1) (MvPowerSeries.primitive 1 f) =
      ((m : ℚ) + 1)⁻¹ • bivCoeff n m f := by
  have hidx : bivIdx n (m + 1) = bivIdx n m + Finsupp.single 1 1 := by
    ext i; fin_cases i <;> simp
  rw [bivCoeff_def, hidx, MvPowerSeries.coeff_add_single_primitive, bivIdx_apply_one, bivCoeff_def]

end PrimitiveBiv

end CommSemiringBiv

section RingBiv

variable [Ring R]

@[simp]
theorem bivCoeff_neg (n m : ℕ) (f : MvPowerSeries (Fin 2) R) :
    bivCoeff n m (-f) = -bivCoeff n m f := by
  rw [bivCoeff_def, map_neg, bivCoeff_def]

@[simp]
theorem bivCoeff_sub (n m : ℕ) (f g : MvPowerSeries (Fin 2) R) :
    bivCoeff n m (f - g) = bivCoeff n m f - bivCoeff n m g := by
  rw [bivCoeff_def, map_sub, bivCoeff_def, bivCoeff_def]

end RingBiv

end BivariateCoeff

/-! ### Standard Reference Generating Functions -/

section StandardGeneratingFunctions

/-- Formal series coefficients of $\log(1 + x) = \sum_{n > 0} \frac{(-1)^{n - 1}}{n} x^n$ over
any commutative $\mathbb{Q}$-algebra `R`. -/
theorem coeff_logOf_one_add_X (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.logOf (1 + PowerSeries.X : R⟦X⟧)) =
      if n = 0 then 0 else algebraMap ℚ R ((-1 : ℚ) ^ (n - 1) / (n : ℚ)) := by
  have hneg : PowerSeries.logOf (1 + PowerSeries.X : R⟦X⟧) =
      PowerSeries.logOf (1 - PowerSeries.C (-1 : R) * PowerSeries.X) := by
    simp [sub_neg_eq_add]
  rw [hneg, PowerSeries.logOf_one_sub_C_mul_X, PowerSeries.coeff_mk]
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Algebra.smul_def]
    rw [← map_one (algebraMap ℚ R), ← map_neg, ← map_pow, ← map_neg, ← map_mul, div_eq_mul_inv]
    congr 1
    rw [pow_succ]
    ring

/-- Formal dilogarithm power series $\mathrm{Li}_2(x) = \sum_{n \ge 1} \frac{x^n}{n^2}$ over any
$\mathbb{Q}$-algebra `R`. -/
def dilogSeries (R : Type*) [Semiring R] [Algebra ℚ R] : PowerSeries R :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else algebraMap ℚ R ((n : ℚ) ^ 2)⁻¹

/-- Definitional unfolding of `Papers.arxiv_2602_07822.dilogSeries`. -/
theorem dilogSeries_def (R : Type*) [Semiring R] [Algebra ℚ R] :
    dilogSeries R = PowerSeries.mk fun n ↦
      if n = 0 then 0 else algebraMap ℚ R ((n : ℚ) ^ 2)⁻¹ := by
  rfl

@[simp, grind =]
theorem coeff_dilogSeries {R : Type*} [Semiring R] [Algebra ℚ R] (n : ℕ) :
    PowerSeries.coeff n (dilogSeries R) =
      if n = 0 then 0 else algebraMap ℚ R ((n : ℚ) ^ 2)⁻¹ := by
  rw [dilogSeries_def, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_dilogSeries (R : Type*) [Semiring R] [Algebra ℚ R] :
    PowerSeries.constantCoeff (dilogSeries R) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_dilogSeries, ite_eq_left rfl]

theorem map_dilogSeries {R S : Type*} [Semiring R] [Algebra ℚ R] [Semiring S] [Algebra ℚ S]
    (φ : R →+* S) :
    PowerSeries.map φ (dilogSeries R) = dilogSeries S := by
  ext n
  rw [PowerSeries.coeff_map, coeff_dilogSeries, coeff_dilogSeries]
  split_ifs
  · exact map_zero φ
  · exact RingHom.map_rat_algebraMap φ _

/-- Formal differential identity $x \, \mathrm{Li}_2'(x) = -\log(1 - x)$. -/
theorem X_mul_derivative_dilogSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.X * d⁄dX (dilogSeries R) = -PowerSeries.logOf (1 - PowerSeries.X) := by
  have hlog := PowerSeries.logOf_one_sub_C_mul_X (1 : R)
  simp only [map_one, one_mul] at hlog
  rw [hlog]
  ext n
  cases n with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_dilogSeries,
      map_neg, PowerSeries.coeff_mk]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, one_pow,
      Algebra.smul_def, ← map_natCast (algebraMap ℚ R)]
    have hk : (k : ℚ) + 1 ≠ 0 := by positivity
    rw [show (algebraMap ℚ R) ((↑(k + 1) : ℚ) ^ 2)⁻¹ * ((algebraMap ℚ R) ↑k + 1) =
        algebraMap ℚ R ((((k : ℚ) + 1) ^ 2)⁻¹ * ((k : ℚ) + 1)) by push_cast; simp,
      show -((algebraMap ℚ R) (↑(k + 1) : ℚ)⁻¹ * (-1 : R)) =
        algebraMap ℚ R ((k : ℚ) + 1)⁻¹ by push_cast; ring]
    congr 1
    field_simp [hk]

/-- Formal generating series $\sum_{n \ge 0} H_n x^n$ of the harmonic numbers. -/
def harmonicSeries : PowerSeries ℚ :=
  PowerSeries.mk harmonic

/-- Definitional unfolding of `Papers.arxiv_2602_07822.harmonicSeries`. -/
theorem harmonicSeries_def : harmonicSeries = PowerSeries.mk harmonic := by rfl

@[simp, grind =]
theorem coeff_harmonicSeries (n : ℕ) :
    PowerSeries.coeff n harmonicSeries = harmonic n := by
  rw [harmonicSeries_def, PowerSeries.coeff_mk]

/-- Difference equation $(1 - x) H(x) = -\log(1 - x) = \sum_{n \ge 1} \frac{x^n}{n}$. -/
theorem one_sub_X_mul_harmonicSeries :
    (1 - PowerSeries.X) * harmonicSeries = -PowerSeries.logOf (1 - PowerSeries.X) := by
  have hlog := PowerSeries.logOf_one_sub_C_mul_X (1 : ℚ)
  simp only [map_one, one_mul] at hlog
  rw [hlog]
  ext n
  cases n with
  | zero =>
    simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, PowerSeries.constantCoeff_X, zero_mul, sub_zero, map_neg]
    simp [harmonicSeries_def]
  | succ k =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, coeff_harmonicSeries,
      coeff_harmonicSeries, map_neg, PowerSeries.coeff_mk]
    simp [harmonic_succ, smul_eq_mul]

/-- Closed form $H(x) = \frac{1}{1 - x} \log(\frac{1}{1 - x}) = \sum_{n \ge 0} H_n x^n$. -/
theorem harmonicSeries_eq :
    harmonicSeries = PowerSeries.mk (1 : ℕ → ℚ) * (-PowerSeries.logOf (1 - PowerSeries.X)) := by
  calc
    harmonicSeries = (PowerSeries.mk (1 : ℕ → ℚ) * (1 - PowerSeries.X)) * harmonicSeries := by
        rw [PowerSeries.mk_one_mul_one_sub_eq_one, one_mul]
    _ = PowerSeries.mk (1 : ℕ → ℚ) * ((1 - PowerSeries.X) * harmonicSeries) := by ring
    _ = PowerSeries.mk (1 : ℕ → ℚ) * (-PowerSeries.logOf (1 - PowerSeries.X)) := by
        rw [one_sub_X_mul_harmonicSeries]

/-- Formal generating series $\sum_{n \ge 0} F_n x^n$ of the Fibonacci numbers. -/
def fibonacciSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (Nat.fib n : ℚ)

/-- Definitional unfolding of `Papers.arxiv_2602_07822.fibonacciSeries`. -/
theorem fibonacciSeries_def :
    fibonacciSeries = PowerSeries.mk fun n ↦ (Nat.fib n : ℚ) := by rfl

@[simp, grind =]
theorem coeff_fibonacciSeries (n : ℕ) :
    PowerSeries.coeff n fibonacciSeries = (Nat.fib n : ℚ) := by
  rw [fibonacciSeries_def, PowerSeries.coeff_mk]

/-- Rational generating identity $(1 - x - x^2) F(x) = x$ for the Fibonacci series. -/
theorem one_sub_X_sub_X_sq_mul_fibonacciSeries :
    (1 - PowerSeries.X - PowerSeries.X ^ 2) * fibonacciSeries = PowerSeries.X := by
  ext n
  rcases n with _ | _ | k
  · simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, map_pow, PowerSeries.constantCoeff_X, zero_mul, zero_pow two_ne_zero, sub_zero]
    simp [fibonacciSeries_def]
  · rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega : ¬ 2 ≤ 1), sub_zero]
    simp
  · rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega : 2 ≤ k + 1 + 1),
      show k + 1 + 1 - 2 = k by omega, coeff_fibonacciSeries, coeff_fibonacciSeries,
      coeff_fibonacciSeries, PowerSeries.coeff_X, ite_eq_right (by omega : k + 1 + 1 ≠ 1)]
    have hfib : (Nat.fib (k + 2) : ℚ) = (Nat.fib k : ℚ) + (Nat.fib (k + 1) : ℚ) := by
      exact_mod_cast Nat.fib_add_two
    rw [show k + 1 + 1 = k + 2 by omega, hfib]
    ring

/-- Alternating shifted Fibonacci series $\sum_{n \ge 0} (-1)^n F_{n + 1} x^n$. -/
def altShiftedFibonacciSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (-1 : ℚ) ^ n * (Nat.fib (n + 1) : ℚ)

/-- Definitional unfolding of `Papers.arxiv_2602_07822.altShiftedFibonacciSeries`. -/
theorem altShiftedFibonacciSeries_def :
    altShiftedFibonacciSeries =
      PowerSeries.mk fun n ↦ (-1 : ℚ) ^ n * (Nat.fib (n + 1) : ℚ) := by rfl

@[simp, grind =]
theorem coeff_altShiftedFibonacciSeries (n : ℕ) :
    PowerSeries.coeff n altShiftedFibonacciSeries = (-1 : ℚ) ^ n * (Nat.fib (n + 1) : ℚ) := by
  rw [altShiftedFibonacciSeries_def, PowerSeries.coeff_mk]

/-- Rational generating identity $(1 + x - x^2) \sum_{n \ge 0} (-1)^n F_{n + 1} x^n = 1$. -/
theorem one_add_X_sub_X_sq_mul_altShiftedFibonacciSeries :
    (1 + PowerSeries.X - PowerSeries.X ^ 2) * altShiftedFibonacciSeries = 1 := by
  ext n
  rcases n with _ | _ | k
  · simp only [sub_mul, add_mul, one_mul, map_sub, map_add, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, map_pow, PowerSeries.constantCoeff_X, zero_mul, zero_pow two_ne_zero,
      add_zero, sub_zero, map_one]
    simp [altShiftedFibonacciSeries_def]
  · rw [sub_mul, add_mul, one_mul, map_sub, map_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega : ¬ 2 ≤ 1), sub_zero]
    simp
  · rw [sub_mul, add_mul, one_mul, map_sub, map_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega : 2 ≤ k + 1 + 1),
      show k + 1 + 1 - 2 = k by omega, coeff_altShiftedFibonacciSeries,
      coeff_altShiftedFibonacciSeries, coeff_altShiftedFibonacciSeries, PowerSeries.coeff_one,
      ite_eq_right (by omega : k + 1 + 1 ≠ 0)]
    have hfib : (Nat.fib (k + 3) : ℚ) = (Nat.fib (k + 1) : ℚ) + (Nat.fib (k + 2) : ℚ) := by
      exact_mod_cast Nat.fib_add_two (n := k + 1)
    rw [show k + 1 + 1 + 1 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega, hfib,
      pow_succ _ (k + 1), pow_succ _ k]
    ring

end StandardGeneratingFunctions

end Papers.arxiv_2602_07822
