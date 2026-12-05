module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Abdelaidoum, El-Mehdi Mehiri, Hacène
   Belbachir, "Rotating-Memory Fibonacci Numbers and Periodic Tilings", arXiv:2609.12569,
   https://arxiv.org/abs/2609.12569. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12569.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exponential Growth of Rotating-Memory Fibonacci Numbers (`arXiv:2609.12569`)

Asymptotic growth rate $\rho_k = c_k^{1/k} = \left(3 \cdot 2^{k-2}\right)^{1/k}$ of the
rotating-memory Fibonacci sequences $R_n^{(k)}$ of period $k \ge 2$, corresponding to the
characteristic-root and periodic-modulation discussion and Section 4.3 ("Exponential growth") of
`main.tex` (`arXiv:2609.12569`).

All complex roots of the collapsed characteristic polynomial $\chi_k(z) = z^k - c_k$ lie on the
circle $|z| = \rho_k$, producing exact periodic modulation $R_{qk+r}^{(k)} = C_{k,r}\rho_k^{qk+r}$
and eventual period-$k$ periodicity of $R_n^{(k)} / \rho_k^n$. Consequently,
$(R_n^{(k)})^{1/n} \to \rho_k = 2(3/4)^{1/k}$ as $n \to \infty$, the sequence $(\rho_k)_{k \ge 2}$
increases strictly from $\rho_2 = \sqrt{3}$ to $\lim_{k \to \infty} \rho_k = 2$, and $\rho_k$
equals the geometric mean of the $k$ consecutive local term ratios across one full period.

## Main declarations

* `RotatingMemoryFib.growthRate`, `RotatingMemoryFib.growthRate_def`,
  `RotatingMemoryFib.growthRate_pos`, `RotatingMemoryFib.one_le_growthRate`,
  `RotatingMemoryFib.growthRate_pow`, `RotatingMemoryFib.growthRate_two_eq_sqrt_three`,
  `RotatingMemoryFib.growthRate_eq_two_mul`: exponential growth rate $\rho_k = c_k^{1/k}$ and its
  basic identities.
* `RotatingMemoryFib.aeval_rmCollapsePoly_growthRate_mul_exp`,
  `RotatingMemoryFib.norm_growthRate_mul_exp`,
  `RotatingMemoryFib.norm_eq_growthRate_of_aeval_rmCollapsePoly`: roots of the collapsed
  characteristic polynomial $\chi_k$ and equidistribution of root moduli on $|z| = \rho_k$.
* `RotatingMemoryFib.rotatingMemoryFib_mul_add_eq_mul_growthRate_pow`,
  `RotatingMemoryFib.rotatingMemoryFib_div_growthRate_pow_add_period`: exact periodic
  modulation and eventual period-$k$ periodicity of the normalized sequence $R_n^{(k)} / \rho_k^n$.
* `RotatingMemoryFib.tendsto_rpow_inv_rotatingMemoryFib`,
  `RotatingMemoryFib.tendsto_rpow_inv_rotatingMemoryFib_eq_two_mul`: exact exponential growth
  rate $\lim_{n \to \infty} (R_n^{(k)})^{1/n} = \rho_k = 2(3/4)^{1/k}$ for $k \ge 2$.
* `RotatingMemoryFib.growthRate_lt_of_lt`, `RotatingMemoryFib.growthRate_strictMono`,
  `RotatingMemoryFib.growthRate_lt_two`, `RotatingMemoryFib.sqrt_three_le_growthRate`,
  `RotatingMemoryFib.tendsto_growthRate`: strict monotonicity of $(\rho_k)_{k \ge 2}$, bounds
  $\sqrt{3} \le \rho_k < 2$, and limit $\lim_{k \to \infty} \rho_k = 2$.
* `RotatingMemoryFib.prod_ratio_rotatingMemoryFib`,
  `RotatingMemoryFib.growthRate_eq_prod_ratio_rpow`: product of $k$ consecutive local ratios equals
  $c_k$, realizing $\rho_k$ as their geometric mean.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.12569`, Section 4.2 lines
859–885 and Section 4.3):
* Characteristic roots of `\eqref{eq:characteristic}` and modulus $\rho_k$:
  `RotatingMemoryFib.growthRate`, `RotatingMemoryFib.aeval_rmCollapsePoly_growthRate_mul_exp`,
  `RotatingMemoryFib.norm_growthRate_mul_exp`,
  `RotatingMemoryFib.norm_eq_growthRate_of_aeval_rmCollapsePoly`.
* Periodic modulation and eventual periodicity of $R_n^{(k)} / \rho_k^n$:
  `RotatingMemoryFib.rotatingMemoryFib_mul_add_eq_mul_growthRate_pow`,
  `RotatingMemoryFib.rotatingMemoryFib_div_growthRate_pow_add_period`.
* Theorem `\label{thm:growth}` and `\eqref{eq:rho}`:
  `RotatingMemoryFib.growthRate_eq_two_mul`,
  `RotatingMemoryFib.tendsto_rpow_inv_rotatingMemoryFib`,
  `RotatingMemoryFib.tendsto_rpow_inv_rotatingMemoryFib_eq_two_mul`.
* Proposition `\label{prop:rho-monotone}`:
  `RotatingMemoryFib.growthRate_two_eq_sqrt_three`, `RotatingMemoryFib.growthRate_lt_of_lt`,
  `RotatingMemoryFib.growthRate_strictMono`, `RotatingMemoryFib.growthRate_lt_two`,
  `RotatingMemoryFib.sqrt_three_le_growthRate`, `RotatingMemoryFib.tendsto_growthRate`.
* Local multiplier product across one cycle:
  `RotatingMemoryFib.prod_ratio_rotatingMemoryFib`,
  `RotatingMemoryFib.growthRate_eq_prod_ratio_rpow`.

-/

@[expose] public section

namespace Papers.arxiv_2609_12569.RotatingMemoryFib

/-! ### Growth Rate and Characteristic Polynomial Roots -/

section GrowthRate

/-- The exponential growth rate $\rho_k = c_k^{1/k} = (3 \cdot 2^{k-2})^{1/k}$. -/
noncomputable def growthRate (k : ℕ) : ℝ :=
  (periodMultiplier k : ℝ) ^ ((k : ℝ)⁻¹)

/-- Explicit formula for `growthRate`. -/
theorem growthRate_def (k : ℕ) :
    growthRate k = (periodMultiplier k : ℝ) ^ ((k : ℝ)⁻¹) :=
  rfl

/-- For `1 ≤ k`, raising `growthRate k` to the `k`-th power recovers `periodMultiplier k`. -/
@[simp, grind =]
theorem growthRate_pow {k : ℕ} (hk : 1 ≤ k) :
    growthRate k ^ k = periodMultiplier k := by
  rw [growthRate_def, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]

/-- For `1 ≤ k`, the growth rate `growthRate k` is strictly positive. -/
theorem growthRate_pos {k : ℕ} (hk : 1 ≤ k) : 0 < growthRate k := by
  have hnonneg : 0 ≤ growthRate k := by
    rw [growthRate_def]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hne : growthRate k ≠ 0 := by
    intro h0
    have hpow := growthRate_pow hk
    rw [h0, zero_pow (by omega)] at hpow
    exact (Nat.cast_pos.mpr (periodMultiplier_pos k)).ne' hpow.symm
  exact lt_of_le_of_ne hnonneg hne.symm

/-- The growth rate `growthRate k` is always at least `1`. -/
theorem one_le_growthRate (k : ℕ) : 1 ≤ growthRate k := by
  rw [growthRate_def]
  exact Real.one_le_rpow (Nat.one_le_cast.mpr (periodMultiplier_pos k)) (by positivity)

/-- For period `k = 2`, the growth rate is `√3`. -/
@[simp, grind =]
theorem growthRate_two_eq_sqrt_three : growthRate 2 = Real.sqrt 3 := by
  rw [growthRate_def, periodMultiplier_two, Real.sqrt_eq_rpow]
  norm_num

/-- Equivalent form of the growth rate for `k ≥ 2`: `ρ_k = 2 * (3 / 4) ^ (1 / k)`. -/
theorem growthRate_eq_two_mul {k : ℕ} (hk : 2 ≤ k) :
    growthRate k = 2 * (3 / 4 : ℝ) ^ ((1 : ℝ) / k) := by
  rw [growthRate_def, periodMultiplier_def]
  have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 2) * 4 := by
    have hexp : k = (k - 2) + 2 := by omega
    conv_lhs => rw [hexp, pow_add]
    norm_num
  have hmul : ((3 * 2 ^ (k - 2) : ℕ) : ℝ) = (2 : ℝ) ^ k * (3 / 4 : ℝ) := by
    push_cast
    rw [hpow]
    ring
  rw [hmul, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
    Real.rpow_one, one_div]

/-- For `1 ≤ k`, each `ρ_k * exp (2πi j / k)` is a root of the collapsed characteristic polynomial
`rmCollapsePoly k` over `ℂ`. -/
theorem aeval_rmCollapsePoly_growthRate_mul_exp {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    (rmCollapsePoly k).aeval
      ((growthRate k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j / k)) = 0 := by
  rw [rmCollapsePoly_def, map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, map_natCast,
    mul_pow, ← Complex.ofReal_pow, growthRate_pow hk, ← Complex.exp_nat_mul]
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : (k : ℂ) * (2 * Real.pi * Complex.I * j / k) =
      (j : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp
  rw [hexp, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  simp

/-- Each root `ρ_k * exp (2πi j / k)` of `rmCollapsePoly k` has complex modulus `growthRate k`. -/
theorem norm_growthRate_mul_exp {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    ‖(growthRate k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j / k)‖ = growthRate k := by
  have harg : 2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ) =
      (((2 * Real.pi * j / k : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (growthRate_pos hk).le, harg,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- For `1 ≤ k`, every complex root `z` of `rmCollapsePoly k` has modulus `growthRate k`. -/
theorem norm_eq_growthRate_of_aeval_rmCollapsePoly {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : (rmCollapsePoly k).aeval z = 0) : ‖z‖ = growthRate k := by
  rw [rmCollapsePoly_def, map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, map_natCast,
    sub_eq_zero] at hz
  have hnorm : ‖z‖ ^ k = growthRate k ^ k := by
    calc
      ‖z‖ ^ k = ‖z ^ k‖ := (norm_pow z k).symm
      _ = ‖(periodMultiplier k : ℂ)‖ := by rw [hz]
      _ = (periodMultiplier k : ℝ) := by
        rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_natCast]
      _ = growthRate k ^ k := (growthRate_pow hk).symm
  exact (pow_left_inj₀ (norm_nonneg z) (growthRate_pos hk).le (by omega)).mp hnorm

end GrowthRate

/-! ### Periodic Modulation and Exponential Growth Limit -/

section ExponentialGrowth

/-- Exact periodic modulation for `k ≥ 2`, `q ≥ 1`, and `r < k`:
`R_{q * k + r}^(k) = C_{k, r} * ρ_k ^ (q * k + r)` with
`C_{k, r} = 2 ^ r * R_k^(k) / (c_k * ρ_k ^ r)`. -/
theorem rotatingMemoryFib_mul_add_eq_mul_growthRate_pow {k q r : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q)
    (hr : r < k) :
    (rotatingMemoryFib k (q * k + r) : ℝ) =
      ((2 : ℝ) ^ r * rotatingMemoryFib k k / (periodMultiplier k * growthRate k ^ r)) *
        growthRate k ^ (q * k + r) := by
  have hnat := rotatingMemoryFib_mul_add hk hq hr
  have hreal : (rotatingMemoryFib k (q * k + r) : ℝ) =
      (2 : ℝ) ^ r * rotatingMemoryFib k k * (periodMultiplier k : ℝ) ^ (q - 1) := by
    exact_mod_cast hnat
  have hrho : growthRate k ^ (q * k + r) =
      (periodMultiplier k : ℝ) * growthRate k ^ r * (periodMultiplier k : ℝ) ^ (q - 1) := by
    have hexp : q * k + r = k + r + k * (q - 1) := by
      have hq1 : q = 1 + (q - 1) := by omega
      calc
        q * k + r = (1 + (q - 1)) * k + r := by rw [← hq1]
        _ = k + r + k * (q - 1) := by ring
    rw [hexp, pow_add, pow_add, pow_mul, growthRate_pow (by omega)]
  have hc0 : (periodMultiplier k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (periodMultiplier_pos k).ne'
  have hrho0 : growthRate k ^ r ≠ 0 := pow_ne_zero r (growthRate_pos (by omega)).ne'
  rw [hreal, hrho]
  field_simp [hc0, hrho0]

/-- Eventual periodicity of the normalized sequence: for `k ≥ 2` and `n ≥ k`,
`R_{n + k}^(k) / ρ_k ^ (n + k) = R_n^(k) / ρ_k ^ n`. -/
theorem rotatingMemoryFib_div_growthRate_pow_add_period {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    (rotatingMemoryFib k (n + k) : ℝ) / growthRate k ^ (n + k) =
      (rotatingMemoryFib k n : ℝ) / growthRate k ^ n := by
  have hnat := rotatingMemoryFib_add_period hk hn
  have hreal : (rotatingMemoryFib k (n + k) : ℝ) =
      (periodMultiplier k : ℝ) * rotatingMemoryFib k n := by
    exact_mod_cast hnat
  have hpow : growthRate k ^ (n + k) = growthRate k ^ n * (periodMultiplier k : ℝ) := by
    rw [pow_add, growthRate_pow (by omega)]
  have hc : (periodMultiplier k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (periodMultiplier_pos k).ne'
  have hr : growthRate k ^ n ≠ 0 := pow_ne_zero n (growthRate_pos (by omega)).ne'
  rw [hreal, hpow]
  field_simp [hc, hr]

private lemma rotatingMemoryFib_bounds_mul_growthRate_pow {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    ((rotatingMemoryFib k k : ℝ) / (periodMultiplier k : ℝ) ^ 2) * growthRate k ^ n ≤
        (rotatingMemoryFib k n : ℝ) ∧
      (rotatingMemoryFib k n : ℝ) ≤
        ((2 : ℝ) ^ k * rotatingMemoryFib k k / periodMultiplier k) * growthRate k ^ n := by
  set q := n / k
  set r := n % k
  have hq : 1 ≤ q := Nat.div_pos hn (by omega)
  have hr : r < k := Nat.mod_lt n (by omega)
  have hdiv : q * k + r = n := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod n k
  have hmod := rotatingMemoryFib_mul_add_eq_mul_growthRate_pow hk hq hr
  rw [hdiv] at hmod
  have hc_pos : (0 : ℝ) < periodMultiplier k := Nat.cast_pos.mpr (periodMultiplier_pos k)
  have hR_nonneg : (0 : ℝ) ≤ rotatingMemoryFib k k := Nat.cast_nonneg _
  have hrho_nonneg : 0 ≤ growthRate k ^ n := pow_nonneg (growthRate_pos (by omega)).le n
  have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have h2_le : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hr.le
  have hrho_r_ge : 1 ≤ growthRate k ^ r := one_le_pow₀ (one_le_growthRate k)
  have hrho_r_le : growthRate k ^ r ≤ periodMultiplier k := by
    calc
      growthRate k ^ r ≤ growthRate k ^ k := pow_le_pow_right₀ (one_le_growthRate k) hr.le
      _ = periodMultiplier k := growthRate_pow (by omega)
  have hrho_r_pos : 0 < growthRate k ^ r := pow_pos (growthRate_pos (by omega)) r
  have hC_lower :
      (rotatingMemoryFib k k : ℝ) / (periodMultiplier k : ℝ) ^ 2 ≤
        (2 : ℝ) ^ r * rotatingMemoryFib k k / (periodMultiplier k * growthRate k ^ r) := by
    rw [div_le_div_iff₀ (pow_pos hc_pos 2) (mul_pos hc_pos hrho_r_pos)]
    calc
      (rotatingMemoryFib k k : ℝ) * (periodMultiplier k * growthRate k ^ r)
          ≤ (2 : ℝ) ^ r * rotatingMemoryFib k k * (periodMultiplier k * periodMultiplier k) := by
            have h1 : (rotatingMemoryFib k k : ℝ) ≤ (2 : ℝ) ^ r * rotatingMemoryFib k k :=
              le_mul_of_one_le_left hR_nonneg h2_ge
            have h2 : (periodMultiplier k : ℝ) * growthRate k ^ r ≤
                periodMultiplier k * periodMultiplier k :=
              mul_le_mul_of_nonneg_left hrho_r_le hc_pos.le
            exact mul_le_mul h1 h2 (mul_pos hc_pos hrho_r_pos).le
              (mul_nonneg (by positivity) hR_nonneg)
      _ = (2 : ℝ) ^ r * rotatingMemoryFib k k * (periodMultiplier k : ℝ) ^ 2 := by ring
  have hC_upper :
      (2 : ℝ) ^ r * rotatingMemoryFib k k / (periodMultiplier k * growthRate k ^ r) ≤
        (2 : ℝ) ^ k * rotatingMemoryFib k k / periodMultiplier k := by
    rw [div_le_div_iff₀ (mul_pos hc_pos hrho_r_pos) hc_pos]
    have h1 : (2 : ℝ) ^ r * rotatingMemoryFib k k ≤
        (2 : ℝ) ^ k * rotatingMemoryFib k k :=
      mul_le_mul_of_nonneg_right h2_le hR_nonneg
    have h2 : (periodMultiplier k : ℝ) ≤ periodMultiplier k * growthRate k ^ r :=
      le_mul_of_one_le_right hc_pos.le hrho_r_ge
    exact mul_le_mul h1 h2 hc_pos.le (mul_nonneg (by positivity) hR_nonneg)
  rw [hmod]
  exact ⟨mul_le_mul_of_nonneg_right hC_lower hrho_nonneg,
    mul_le_mul_of_nonneg_right hC_upper hrho_nonneg⟩

private lemma tendsto_const_rpow_inv_mul {C a : ℝ} (hC : 0 < C) :
    Filter.Tendsto (fun n : ℕ ↦ C ^ ((n : ℝ)⁻¹) * a) Filter.atTop (nhds a) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hrpow : Filter.Tendsto (fun n : ℕ ↦ C ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds (C ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow hC.ne').tendsto.comp hinv
  simpa [Real.rpow_zero] using hrpow.mul_const a

private lemma rpow_inv_const_mul_growthRate_pow {C : ℝ} (hC : 0 ≤ C) {k n : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) :
    (C * growthRate k ^ n) ^ ((n : ℝ)⁻¹) = C ^ ((n : ℝ)⁻¹) * growthRate k := by
  have hrho_nonneg : 0 ≤ growthRate k := (growthRate_pos hk).le
  rw [Real.mul_rpow hC (pow_nonneg hrho_nonneg n), ← Real.rpow_natCast,
    ← Real.rpow_mul hrho_nonneg, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
    Real.rpow_one]

/-- Exponential growth rate of `rotatingMemoryFib k` for `k ≥ 2`:
`((R_n^(k) : ℝ)) ^ (1 / n) → growthRate k` as `n → ∞`. -/
theorem tendsto_rpow_inv_rotatingMemoryFib {k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto (fun n : ℕ ↦ (rotatingMemoryFib k n : ℝ) ^ ((n : ℝ)⁻¹))
      Filter.atTop (nhds (growthRate k)) := by
  let C₁ : ℝ := (rotatingMemoryFib k k : ℝ) / (periodMultiplier k : ℝ) ^ 2
  let C₂ : ℝ := (2 : ℝ) ^ k * rotatingMemoryFib k k / periodMultiplier k
  have hRk_pos : (0 : ℝ) < rotatingMemoryFib k k :=
    Nat.cast_pos.mpr (rotatingMemoryFib_pos k (by omega))
  have hc_pos : (0 : ℝ) < periodMultiplier k := Nat.cast_pos.mpr (periodMultiplier_pos k)
  have hC₁_pos : 0 < C₁ := div_pos hRk_pos (pow_pos hc_pos 2)
  have hC₂_pos : 0 < C₂ := div_pos (mul_pos (by positivity) hRk_pos) hc_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_rpow_inv_mul hC₁_pos) (tendsto_const_rpow_inv_mul hC₂_pos) ?_ ?_
  · refine (Filter.eventually_ge_atTop k).mono fun n hn ↦ ?_
    have hbounds := (rotatingMemoryFib_bounds_mul_growthRate_pow hk hn).1
    have hrpow := Real.rpow_le_rpow
      (mul_nonneg hC₁_pos.le (pow_nonneg (growthRate_pos (by omega)).le n))
      hbounds (by positivity : 0 ≤ (n : ℝ)⁻¹)
    rwa [rpow_inv_const_mul_growthRate_pow hC₁_pos.le (by omega) (by omega)] at hrpow
  · refine (Filter.eventually_ge_atTop k).mono fun n hn ↦ ?_
    have hbounds := (rotatingMemoryFib_bounds_mul_growthRate_pow hk hn).2
    have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hbounds (by positivity : 0 ≤ (n : ℝ)⁻¹)
    rwa [rpow_inv_const_mul_growthRate_pow hC₂_pos.le (by omega) (by omega)] at hrpow

/-- Explicit exponential growth limit for `k ≥ 2`:
`((R_n^(k) : ℝ)) ^ (1 / n) → 2 * (3 / 4) ^ (1 / k)` as `n → ∞`. -/
theorem tendsto_rpow_inv_rotatingMemoryFib_eq_two_mul {k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto (fun n : ℕ ↦ (rotatingMemoryFib k n : ℝ) ^ ((n : ℝ)⁻¹))
      Filter.atTop (nhds (2 * (3 / 4 : ℝ) ^ ((1 : ℝ) / k))) := by
  rw [← growthRate_eq_two_mul hk]
  exact tendsto_rpow_inv_rotatingMemoryFib hk

end ExponentialGrowth

/-! ### Monotonicity, Bounds, and Limit of `growthRate` -/

section Monotonicity

/-- For `2 ≤ k₁ < k₂`, `growthRate k₁ < growthRate k₂`. -/
theorem growthRate_lt_of_lt {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (h : k₁ < k₂) :
    growthRate k₁ < growthRate k₂ := by
  rw [growthRate_eq_two_mul hk₁, growthRate_eq_two_mul (by omega)]
  have hinv : (1 : ℝ) / k₂ < (1 : ℝ) / k₁ :=
    one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (by omega)) (Nat.cast_lt.mpr h)
  have hrpow : (3 / 4 : ℝ) ^ ((1 : ℝ) / k₁) < (3 / 4 : ℝ) ^ ((1 : ℝ) / k₂) :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hinv
  linarith

/-- The growth rate `k ↦ growthRate k` is strictly increasing on `{k : ℕ // 2 ≤ k}`. -/
theorem growthRate_strictMono : StrictMono fun k : {k : ℕ // 2 ≤ k} ↦ growthRate k.1 :=
  fun k₁ k₂ h ↦ growthRate_lt_of_lt (k₂ := k₂.1) k₁.2 h

/-- For every `k ≥ 2`, `growthRate k < 2`. -/
theorem growthRate_lt_two {k : ℕ} (hk : 2 ≤ k) : growthRate k < 2 := by
  rw [growthRate_eq_two_mul hk]
  have hlt : (3 / 4 : ℝ) ^ ((1 : ℝ) / k) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  linarith

/-- For every `k ≥ 2`, `Real.sqrt 3 ≤ growthRate k`. -/
theorem sqrt_three_le_growthRate {k : ℕ} (hk : 2 ≤ k) : Real.sqrt 3 ≤ growthRate k := by
  rw [← growthRate_two_eq_sqrt_three]
  exact growthRate_strictMono.monotone (a := ⟨2, le_rfl⟩) (b := ⟨k, hk⟩) hk

/-- As the period `k → ∞`, the exponential growth rate `growthRate k` converges to `2`. -/
theorem tendsto_growthRate : Filter.Tendsto growthRate Filter.atTop (nhds 2) := by
  have hlim :
      Filter.Tendsto (fun k : ℕ ↦ 2 * (3 / 4 : ℝ) ^ ((1 : ℝ) / k)) Filter.atTop (nhds 2) := by
    have hinv : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / k) Filter.atTop (nhds 0) := by
      simpa only [one_div, Function.comp_def] using
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hrpow :
        Filter.Tendsto (fun k : ℕ ↦ (3 / 4 : ℝ) ^ ((1 : ℝ) / k)) Filter.atTop
          (nhds ((3 / 4 : ℝ) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow (by norm_num)).tendsto.comp hinv
    simpa [Real.rpow_zero] using hrpow.const_mul 2
  refine hlim.congr' ?_
  exact (Filter.eventually_ge_atTop 2).mono fun k hk ↦ (growthRate_eq_two_mul hk).symm

end Monotonicity

/-! ### Local Multiplier Product Across One Period -/

section LocalMultipliers

private lemma cast_rotatingMemoryFib_div_pred {k m : ℕ} (hk : 2 ≤ k) (hm : 4 ≤ m) :
    (rotatingMemoryFib k m : ℝ) / rotatingMemoryFib k (m - 1) =
      if m % k = 0 then (3 / 2 : ℝ) else 2 := by
  have hrat := rotatingMemoryFib_div_pred hk hm
  have hreal : ((rotatingMemoryFib k m : ℚ) / rotatingMemoryFib k (m - 1) : ℚ) =
      ((if m % k = 0 then (3 / 2 : ℚ) else 2 : ℚ)) := hrat
  have hcast := congrArg ((↑) : ℚ → ℝ) hreal
  push_cast at hcast
  split_ifs at hcast ⊢ <;> simpa using hcast

/-- For `k ≥ 2` and `n ≥ 3`, the product of the `k` consecutive term ratios
`R_{n+j}^(k) / R_{n+j-1}^(k)` (`1 ≤ j ≤ k`) across one period equals `periodMultiplier k`. -/
theorem prod_ratio_rotatingMemoryFib {k n : ℕ} (hk : 2 ≤ k) (hn : 3 ≤ n) :
    ∏ j ∈ Finset.Icc 1 k, ((rotatingMemoryFib k (n + j) : ℝ) / rotatingMemoryFib k (n + j - 1)) =
      periodMultiplier k := by
  have hcongr :
      ∏ j ∈ Finset.Icc 1 k,
          ((rotatingMemoryFib k (n + j) : ℝ) / rotatingMemoryFib k (n + j - 1)) =
        ∏ j ∈ Finset.Icc 1 k, (if (n + j) % k = 0 then (3 / 2 : ℝ) else 2) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    exact cast_rotatingMemoryFib_div_pred hk (by omega)
  rw [hcongr]
  let j₀ : ℕ := k - n % k
  have hrk : n % k < k := Nat.mod_lt n (by omega)
  have hj₀_mem : j₀ ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hmod₀ : (n + j₀) % k = 0 := by
    have hdiv : k * (n / k) + n % k = n := Nat.div_add_mod n k
    have hsum : n + j₀ = k * (n / k + 1) := by
      rw [Nat.mul_add, mul_one]
      omega
    rw [hsum, Nat.mul_mod_right]
  have huniq : ∀ j ∈ Finset.Icc 1 k, (n + j) % k = 0 → j = j₀ := by
    intro j hj hmod
    have hj_bounds := Finset.mem_Icc.mp hj
    have hdvd1 : k ∣ n + j := Nat.dvd_of_mod_eq_zero hmod
    have hdvd2 : k ∣ n + j₀ := Nat.dvd_of_mod_eq_zero hmod₀
    rcases lt_trichotomy j j₀ with hlt | rfl | hgt
    · have hdvd_sub : k ∣ j₀ - j := by
        have hsub : (n + j₀) - (n + j) = j₀ - j := by omega
        rw [← hsub]
        exact Nat.dvd_sub hdvd2 hdvd1
      have hle : k ≤ j₀ - j := Nat.le_of_dvd (by omega) hdvd_sub
      omega
    · rfl
    · have hdvd_sub : k ∣ j - j₀ := by
        have hsub : (n + j) - (n + j₀) = j - j₀ := by omega
        rw [← hsub]
        exact Nat.dvd_sub hdvd1 hdvd2
      have hle : k ≤ j - j₀ := Nat.le_of_dvd (by omega) hdvd_sub
      omega
  rw [← Finset.mul_prod_erase (Finset.Icc 1 k)
    (fun j ↦ if (n + j) % k = 0 then (3 / 2 : ℝ) else (2 : ℝ)) hj₀_mem]
  simp only [hmod₀, ↓reduceIte]
  have herase :
      ∏ j ∈ (Finset.Icc 1 k).erase j₀, (if (n + j) % k = 0 then (3 / 2 : ℝ) else (2 : ℝ)) =
        ∏ _j ∈ (Finset.Icc 1 k).erase j₀, (2 : ℝ) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    have hj_mem : j ∈ Finset.Icc 1 k := (Finset.mem_erase.mp hj).2
    have hne0 : (n + j) % k ≠ 0 := fun h0 ↦ hj_ne (huniq j hj_mem h0)
    simp [hne0]
  rw [herase, Finset.prod_const, Finset.card_erase_of_mem hj₀_mem, Nat.card_Icc,
    Nat.add_sub_cancel, periodMultiplier_def]
  have hk1 : k - 1 = (k - 2) + 1 := by omega
  push_cast
  rw [hk1, pow_succ']
  ring

/-- For `k ≥ 2` and `n ≥ 3`, `growthRate k` equals the geometric mean of the `k` consecutive
term ratios across one period. -/
theorem growthRate_eq_prod_ratio_rpow {k n : ℕ} (hk : 2 ≤ k) (hn : 3 ≤ n) :
    growthRate k =
      (∏ j ∈ Finset.Icc 1 k,
        ((rotatingMemoryFib k (n + j) : ℝ) / rotatingMemoryFib k (n + j - 1))) ^ ((k : ℝ)⁻¹) := by
  rw [prod_ratio_rotatingMemoryFib hk hn, growthRate_def]

end LocalMultipliers

end Papers.arxiv_2609_12569.RotatingMemoryFib
