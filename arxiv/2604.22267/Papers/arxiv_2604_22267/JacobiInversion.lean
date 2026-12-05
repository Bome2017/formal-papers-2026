module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shruthi C. Bhat, B. R. Srivatsa Kumar, "On
   a new modular equation of degree five and Eisenstein series identities of associated levels",
   arXiv:2604.22267, https://arxiv.org/abs/2604.22267. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22267.ThetaAddition
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.NumberTheory.Bernoulli
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Hypergeometric
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity

/-!
# Generalized Hypergeometric Bridges, Eisenstein Series, and Jacobi Inversion

This module formalizes the hypergeometric, Bernoulli–Eisenstein, and signature-two modular
equation foundations from Section 1 of *On a new modular equation of degree five and Eisenstein
series identities of associated levels* (`arXiv:2604.22267`), together with Jacobi's inversion
formula, complementary nome relation, modular-degree parameterization equivalence, and Ramanujan's
theta-to-`(z, α)` catalog evaluations on `q ∈ (0, 1)` under standard Lean axioms:

1. Rising Pochhammer–Gamma relation `(α)_m = Γ(α + m) / Γ(α)` and absolute convergence of the
   generalized hypergeometric series `_{s+1}F_s` on the open unit disk `‖z‖ < 1`.
2. Bernoulli generating power series, low-index and odd-index Bernoulli evaluations, the
   weight-`2k` Eisenstein series `eisensteinE2k`, and bridges to Ramanujan's `L`, `M`, and `N`.
3. Signature-two hypergeometric base `hypergeomZ`, modular relation `HasModularDegree`, and
   multiplier `modularMultiplier`.
4. Real theta restrictions `phiReal` and `psiReal` on `(-1, 1)`, positivity and quadratic/quartic
   theta identities on `(0, 1)`, Jacobi modulus `jacobiModulus`, Jacobi's inversion formula
   `hypergeomZ (jacobiModulus q) = phiReal q ^ 2`, Jacobi's complementary nome relation
   `hypergeomZ (1 - jacobiModulus q) / hypergeomZ (jacobiModulus q) = -Real.log q / Real.pi`,
   the nome parameterization equivalence `hasModularDegree_iff_exists_nome`, and Ramanujan's
   evaluations of `φ(±q)`, `φ(-q²)`, `ψ(q²)`, and `ψ(±q)` in terms of `z` and `α`.

## Source correspondence

* Section 1 (`\eqref{1.1}`, L81–123): `ascPochhammer_eval_eq_prod`,
  `gamma_add_nat_eq_mul_ascPochhammer`, `ascPochhammer_eval_eq_gamma_div_gamma`,
  `summable_norm_generalizedCoeff_succ`, `summable_generalizedCoeff_succ`,
  `bernoulli_generating_series`, `bernoulli_zero_eq`, `bernoulli_one_eq`, `bernoulli_two_eq`,
  `bernoulli_three_eq`, `bernoulli_four_eq`, `bernoulli_six_eq`,
  `bernoulli_two_mul_add_one_eq_zero`, `eisensteinE2k`, `eisensteinE2k_one_eq_eisensteinL`,
  `eisensteinE2k_two_eq_eisensteinM`, `eisensteinE2k_three_eq_eisensteinN`.
* Section 1 (L124–138): `hypergeomZ`, `HasModularDegree`, `modularMultiplier`,
  `phiReal`, `psiReal`, `jacobiModulus`, `hypergeomZ_jacobiModulus`,
  `hypergeomZ_one_sub_jacobiModulus_div`, `hasModularDegree_jacobiModulus`,
  `modularMultiplier_jacobiModulus`, `bijOn_jacobiModulus`, `exists_nome_of_hasModularDegree`,
  `hasModularDegree_iff_exists_nome`, `phiReal_eq_sqrt_hypergeomZ`,
  `phiReal_neg_eq_sqrt_hypergeomZ_mul`, `phiReal_neg_sq_eq_sqrt_hypergeomZ_mul`,
  `psiReal_sq_eq_sqrt_hypergeomZ_mul`, `psiReal_eq_sqrt_hypergeomZ_mul`,
  `psiReal_neg_eq_sqrt_hypergeomZ_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_22267

open scoped Real Topology NNReal

/-! ### Pochhammer–Gamma relation and generalized hypergeometric convergence -/

/-- Product evaluation of the rising Pochhammer symbol `(α)_m = ∏ k ∈ range m, (α + k)`. -/
theorem ascPochhammer_eval_eq_prod (α : ℂ) (m : ℕ) :
    (ascPochhammer ℂ m).eval α = ∏ k ∈ Finset.range m, (α + (k : ℂ)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

/-- Multiplicative Gamma shift identity `Γ(α + m) = Γ(α) * (α)_m` when `α + k ≠ 0` for `k < m`. -/
theorem gamma_add_nat_eq_mul_ascPochhammer {α : ℂ} (m : ℕ)
    (hα : ∀ k < m, α + (k : ℂ) ≠ 0) :
    Complex.Gamma (α + m) = Complex.Gamma α * (ascPochhammer ℂ m).eval α := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hαm : α + (m : ℂ) ≠ 0 := hα m (Nat.lt_succ_self m)
    have hadd : α + ((m + 1 : ℕ) : ℂ) = (α + m) + 1 := by push_cast; ring
    rw [hadd, Complex.Gamma_add_one (α + m) hαm,
      ih (fun k hk ↦ hα k (Nat.lt_succ_of_lt hk)), ascPochhammer_succ_eval]
    ring

/-- Quotient Gamma representation `(α)_m = Γ(α + m) / Γ(α)` whenever `Γ(α) ≠ 0`. -/
theorem ascPochhammer_eval_eq_gamma_div_gamma {α : ℂ} (m : ℕ) (hα : Complex.Gamma α ≠ 0) :
    (ascPochhammer ℂ m).eval α = Complex.Gamma (α + m) / Complex.Gamma α := by
  have hne : ∀ k < m, α + (k : ℂ) ≠ 0 := fun k _ hk ↦ by
    have hα_eq : α = -(k : ℂ) := eq_neg_of_add_eq_zero_left hk
    exact hα (hα_eq ▸ Complex.Gamma_neg_nat_eq_zero k)
  rw [gamma_add_nat_eq_mul_ascPochhammer m hne, mul_div_cancel_left₀ _ hα]

/-- Absolute convergence of the generalized hypergeometric series `_{s+1}F_s(x; y; z)` for
`‖z‖ < 1` when no lower parameter `y j` is a nonpositive integer. -/
theorem summable_norm_generalizedCoeff_succ {s : ℕ} (x : Fin (s + 1) → ℂ) (y : Fin s → ℂ)
    {z : ℂ} (hy : ∀ (j : Fin s) (m : ℕ), y j + (m : ℂ) ≠ 0) (hz : ‖z‖ < 1) :
    Summable fun m : ℕ ↦ ‖Hypergeometric.generalizedCoeff x y z m‖ := by
  let a : Multiset ℂ := Multiset.ofList (List.ofFn x)
  let b : Multiset ℂ := Multiset.ofList (List.ofFn y)
  have hcard : a.card = b.card + 1 := by simp [a, b]
  have hrad : (‖z‖₊ : ENNReal) < (Complex.regularizedHGFunSeries a b).radius := by
    have hlt : (‖z‖₊ : ENNReal) < 1 := by exact_mod_cast hz
    exact hlt.trans_le (Complex.radius_regularizedHGFunSeries_ge_one hcard)
  have hsum : Summable fun m : ℕ ↦ ‖Complex.regularizedHGFunCoeff a b m‖ * ‖z‖ ^ m := by
    simpa [Complex.regularizedHGFunSeries] using
      (Complex.regularizedHGFunSeries a b).summable_norm_mul_pow hrad
  have hmul := hsum.mul_left ‖∏ j : Fin s, Complex.Gamma (y j)‖
  refine hmul.congr fun m ↦ ?_
  rw [← Hypergeometric.gamma_prod_mul_regularizedHGFunCoeff_eq_generalizedCoeff x y z m hy,
    norm_mul, norm_mul, norm_pow]
  ring

/-- Convergence of the generalized hypergeometric series `_{s+1}F_s(x; y; z)` for `‖z‖ < 1` when
no lower parameter `y j` is a nonpositive integer. -/
theorem summable_generalizedCoeff_succ {s : ℕ} (x : Fin (s + 1) → ℂ) (y : Fin s → ℂ)
    {z : ℂ} (hy : ∀ (j : Fin s) (m : ℕ), y j + (m : ℂ) ≠ 0) (hz : ‖z‖ < 1) :
    Summable (Hypergeometric.generalizedCoeff x y z) :=
  (summable_norm_generalizedCoeff_succ x y hy hz).of_norm

/-! ### Bernoulli numbers and weight-`2k` Eisenstein series -/

/-- Generating power series identity `(∑ k, B_k / k! * X^k) * (exp X - 1) = X` over `ℚ`. -/
theorem bernoulli_generating_series :
    bernoulliPowerSeries ℚ * (PowerSeries.exp ℚ - 1) = PowerSeries.X :=
  bernoulliPowerSeries_mul_exp_sub_one ℚ

/-- Zeroth Bernoulli number `B_0 = 1`. -/
theorem bernoulli_zero_eq : bernoulli 0 = 1 := bernoulli_zero

/-- First Bernoulli number `B_1 = -1 / 2`. -/
theorem bernoulli_one_eq : bernoulli 1 = -1 / 2 := bernoulli_one

/-- Second Bernoulli number `B_2 = 1 / 6`. -/
theorem bernoulli_two_eq : bernoulli 2 = 1 / 6 := by
  simp [one_div]

/-- Third Bernoulli number `B_3 = 0`. -/
theorem bernoulli_three_eq : bernoulli 3 = 0 :=
  bernoulli_eq_zero_of_odd (by decide) (by decide)

/-- Fourth Bernoulli number `B_4 = -1 / 30`. -/
theorem bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  have hc2 : (5 : ℕ).choose 2 = 10 := by decide
  have h := sum_bernoulli 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_three_eq, hc2] at h
  norm_num at h
  linarith

/-- Sixth Bernoulli number `B_6 = 1 / 42`. -/
theorem bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hc2 : (7 : ℕ).choose 2 = 21 := by decide
  have hc4 : (7 : ℕ).choose 4 = 35 := by decide
  have h := sum_bernoulli 7
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_three_eq, bernoulli_four_eq, h5,
    hc2, hc4] at h
  norm_num at h
  linarith

/-- Vanishing of odd Bernoulli numbers `B_{2k+1} = 0` for `k ≥ 1`. -/
theorem bernoulli_two_mul_add_one_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    bernoulli (2 * k + 1) = 0 :=
  bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega)

/-- Normalized weight-`2k` Eisenstein series
`E_{2k}(τ) = 1 - (4k / B_{2k}) ∑_{n=1}^∞ n^{2k-1} q^n / (1 - q^n)` with `q = exp(2πiτ)`. -/
noncomputable def eisensteinE2k (k : ℕ) (τ : ℂ) : ℂ :=
  1 - (4 * (k : ℂ) / (bernoulli (2 * k) : ℂ)) *
    ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (2 * k - 1) *
      Complex.exp (2 * Real.pi * Complex.I * τ) ^ (n + 1) /
      (1 - Complex.exp (2 * Real.pi * Complex.I * τ) ^ (n + 1))

/-- Defining series for `eisensteinE2k`. -/
theorem eisensteinE2k_def (k : ℕ) (τ : ℂ) :
    eisensteinE2k k τ =
      1 - (4 * (k : ℂ) / (bernoulli (2 * k) : ℂ)) *
        ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (2 * k - 1) *
          Complex.exp (2 * Real.pi * Complex.I * τ) ^ (n + 1) /
          (1 - Complex.exp (2 * Real.pi * Complex.I * τ) ^ (n + 1)) := by rfl

/-- When `τ` lies in the upper half-plane (`0 < τ.im`), the nome `exp(2πiτ)` satisfies
`‖exp(2πiτ)‖ < 1`. -/
theorem norm_exp_two_pi_I_lt_one {τ : ℂ} (hτ : 0 < τ.im) :
    ‖Complex.exp (2 * Real.pi * Complex.I * τ)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * τ).re = -2 * Real.pi * τ.im := by
    simp [mul_assoc, Complex.mul_re]
  rw [hre]
  nlinarith [Real.pi_pos]

/-- Weight-2 Eisenstein bridge: `E_2(τ) = L(q)` for `q = exp(2πiτ)`. -/
theorem eisensteinE2k_one_eq_eisensteinL (τ : ℂ) :
    eisensteinE2k 1 τ = eisensteinL (Complex.exp (2 * Real.pi * Complex.I * τ)) := by
  rw [eisensteinE2k_def, eisensteinL_def, show 2 * 1 = 2 by rfl, bernoulli_two_eq]
  norm_num

/-- Weight-4 Eisenstein bridge: `E_4(τ) = M(q)` for `q = exp(2πiτ)`. -/
theorem eisensteinE2k_two_eq_eisensteinM (τ : ℂ) :
    eisensteinE2k 2 τ = eisensteinM (Complex.exp (2 * Real.pi * Complex.I * τ)) := by
  rw [eisensteinE2k_def, eisensteinM_def, show 2 * 2 = 4 by rfl, bernoulli_four_eq,
    show 2 * 2 - 1 = 3 by rfl]
  push_cast
  ring

/-- Weight-6 Eisenstein bridge: `E_6(τ) = N(q)` for `q = exp(2πiτ)`. -/
theorem eisensteinE2k_three_eq_eisensteinN (τ : ℂ) :
    eisensteinE2k 3 τ = eisensteinN (Complex.exp (2 * Real.pi * Complex.I * τ)) := by
  rw [eisensteinE2k_def, eisensteinN_def, show 2 * 3 = 6 by rfl, bernoulli_six_eq,
    show 2 * 3 - 1 = 5 by rfl]
  push_cast
  ring

/-! ### Signature-two hypergeometric base, modular degree, and multiplier -/

/-- Signature-two hypergeometric base `z(γ) := ₂F₁(1/2, 1/2; 1; γ)` on `ℝ`. -/
noncomputable def hypergeomZ (γ : ℝ) : ℝ := ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 γ

/-- Defining relation for `hypergeomZ`. -/
theorem hypergeomZ_def (γ : ℝ) : hypergeomZ γ = ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 γ := by rfl

/-- Evaluation `hypergeomZ 0 = 1`. -/
@[simp] theorem hypergeomZ_zero : hypergeomZ 0 = 1 := by
  rw [hypergeomZ_def, ← Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric,
    Hypergeometric.generalized_zero]

/-- Modular relation of degree `n` in signature two: `0 < γ < 1`, `0 < δ < 1`, and
`n * (₂F₁(1/2, 1/2; 1; 1 - γ) / ₂F₁(1/2, 1/2; 1; γ)) =`
`₂F₁(1/2, 1/2; 1; 1 - δ) / ₂F₁(1/2, 1/2; 1; δ)`. -/
def HasModularDegree (n : ℕ) (γ δ : ℝ) : Prop :=
  0 < γ ∧ γ < 1 ∧ 0 < δ ∧ δ < 1 ∧
    (n : ℝ) * (hypergeomZ (1 - γ) / hypergeomZ γ) = hypergeomZ (1 - δ) / hypergeomZ δ

/-- Defining equivalence for `HasModularDegree`. -/
@[simp] theorem hasModularDegree_iff (n : ℕ) (γ δ : ℝ) :
    HasModularDegree n γ δ ↔
      0 < γ ∧ γ < 1 ∧ 0 < δ ∧ δ < 1 ∧
        (n : ℝ) * (hypergeomZ (1 - γ) / hypergeomZ γ) = hypergeomZ (1 - δ) / hypergeomZ δ := by
  rfl

/-- Signature-two modular multiplier `m(γ, δ) := z₁ / zₙ = hypergeomZ γ / hypergeomZ δ`. -/
noncomputable def modularMultiplier (γ δ : ℝ) : ℝ := hypergeomZ γ / hypergeomZ δ

/-- Defining relation for `modularMultiplier`. -/
theorem modularMultiplier_def (γ δ : ℝ) :
    modularMultiplier γ δ = hypergeomZ γ / hypergeomZ δ := by rfl

/-- Bridge between `hypergeomZ` and Legendre's complete elliptic integral `K`: for `0 ≤ γ < 1`,
`K(√γ) = (π / 2) * hypergeomZ γ`. -/
theorem legendreK_sqrt_eq_pi_div_two_mul_hypergeomZ {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    TauCeti.Real.legendreK √γ = π / 2 * hypergeomZ γ := by
  have hk : (√γ) ^ 2 < 1 := by rwa [Real.sq_sqrt hγ0]
  rw [TauCeti.Real.legendreK_eq_ordinaryHypergeometric hk, Real.sq_sqrt hγ0, hypergeomZ_def]

/-- Positivity of `hypergeomZ γ` for `0 ≤ γ < 1`. -/
theorem hypergeomZ_pos {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : 0 < hypergeomZ γ := by
  have hk : (√γ) ^ 2 < 1 := by rwa [Real.sq_sqrt hγ0]
  have hK : 0 < TauCeti.Real.legendreK √γ := TauCeti.Real.legendreK_pos hk
  rw [legendreK_sqrt_eq_pi_div_two_mul_hypergeomZ hγ0 hγ1] at hK
  exact pos_of_mul_pos_right hK (by positivity)

/-! ### Real theta restrictions `phiReal` and `psiReal` on `(-1, 1)` and `(0, 1)` -/

/-- Real restriction of Ramanujan's theta function `φ(q)` for `q : ℝ`. -/
noncomputable def phiReal (q : ℝ) : ℝ := (phi (q : ℂ)).re

/-- Defining relation for `phiReal`. -/
theorem phiReal_def (q : ℝ) : phiReal q = (phi (q : ℂ)).re := by rfl

/-- Real restriction of Ramanujan's theta function `ψ(q)` for `q : ℝ`. -/
noncomputable def psiReal (q : ℝ) : ℝ := (psi (q : ℂ)).re

/-- Defining relation for `psiReal`. -/
theorem psiReal_def (q : ℝ) : psiReal q = (psi (q : ℂ)).re := by rfl

private lemma abs_lt_one_of_mem_Ioo {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) : |q| < 1 := by
  rw [abs_of_pos hq.1]
  exact hq.2

private lemma ofReal_qPochhammerInf (a : ℝ) {q : ℝ} (hq : |q| < 1) :
    ((TauCeti.qPochhammerInf a q : ℝ) : ℂ) = TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) := by
  have hqR : ‖q‖ < 1 := by simpa [Real.norm_eq_abs] using hq
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hq
  have ht1 :=
    (Complex.continuous_ofReal.tendsto (TauCeti.qPochhammerInf a q)).comp
      (TauCeti.tendsto_qPochhammer hqR a)
  have ht2 := TauCeti.tendsto_qPochhammer hqC (a : ℂ)
  refine tendsto_nhds_unique ht1 (ht2.congr fun m ↦ ?_)
  dsimp only [Function.comp_apply]
  simp [TauCeti.qPochhammer_def]

private lemma qPochhammerInf_pos_of_abs_lt_one {a q : ℝ} (ha : |a| < 1) (hq0 : 0 ≤ q)
    (hq1 : q < 1) : 0 < TauCeti.qPochhammerInf a q := by
  have ha_lt : a < 1 := (le_abs_self a).trans_lt ha
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  have ha_norm : ‖a‖ < 1 := by rwa [Real.norm_eq_abs]
  have hle : 0 ≤ TauCeti.qPochhammerInf a q :=
    ge_of_tendsto (TauCeti.tendsto_qPochhammer hq_norm a)
      (Filter.Eventually.of_forall fun m ↦ (TauCeti.qPochhammer_pos ha_lt hq0 hq1.le m).le)
  exact lt_of_le_of_ne hle (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm ha_norm).symm

/-- Infinite-product formula for `phiReal q` on `|q| < 1`. -/
theorem phiReal_eq_qPochhammerInf {q : ℝ} (hq : |q| < 1) :
    phiReal q =
      TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hq
  have hq2 : |q ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg q) hq two_ne_zero
  have h1 := ofReal_qPochhammerInf (-q) hq2
  have h2 := ofReal_qPochhammerInf (q ^ 2) hq2
  rw [Complex.ofReal_neg, Complex.ofReal_pow] at h1
  rw [Complex.ofReal_pow] at h2
  have hC : phi (q : ℂ) =
      ((TauCeti.qPochhammerInf (-q) (q ^ 2) ^ 2 *
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) : ℝ) : ℂ) := by
    rw [phi_eq_tsum, QSeries.tsum_pow_natAbs_sq_eq_qPochhammerInf hqC, ← h1, ← h2]
    push_cast
    rfl
  rw [phiReal_def, hC, Complex.ofReal_re]

/-- Compatibility `(phiReal q : ℂ) = phi (q : ℂ)` for `|q| < 1`. -/
theorem ofReal_phiReal {q : ℝ} (hq : |q| < 1) : (phiReal q : ℂ) = phi (q : ℂ) := by
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hq
  have hq2 : |q ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg q) hq two_ne_zero
  have h1 := ofReal_qPochhammerInf (-q) hq2
  have h2 := ofReal_qPochhammerInf (q ^ 2) hq2
  rw [Complex.ofReal_neg, Complex.ofReal_pow] at h1
  rw [Complex.ofReal_pow] at h2
  rw [phiReal_eq_qPochhammerInf hq, phi_eq_tsum, QSeries.tsum_pow_natAbs_sq_eq_qPochhammerInf hqC,
    ← h1, ← h2]
  push_cast
  rfl

/-- Infinite-product formula for `psiReal q` on `|q| < 1`. -/
theorem psiReal_eq_qPochhammerInf {q : ℝ} (hq : |q| < 1) :
    psiReal q =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) := by
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hq
  have hq2 : |q ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg q) hq two_ne_zero
  have h1 := ofReal_qPochhammerInf (q ^ 2) hq2
  have h2 := ofReal_qPochhammerInf q hq2
  rw [Complex.ofReal_pow] at h1 h2
  have hC : psi (q : ℂ) =
      ((TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) /
        TauCeti.qPochhammerInf q (q ^ 2) : ℝ) : ℂ) := by
    rw [psi_eq_qPochhammerInf hqC, ← h1, ← h2]
    push_cast
    rfl
  rw [psiReal_def, hC, Complex.ofReal_re]

/-- Compatibility `(psiReal q : ℂ) = psi (q : ℂ)` for `|q| < 1`. -/
theorem ofReal_psiReal {q : ℝ} (hq : |q| < 1) : (psiReal q : ℂ) = psi (q : ℂ) := by
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hq
  have hq2 : |q ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg q) hq two_ne_zero
  have h1 := ofReal_qPochhammerInf (q ^ 2) hq2
  have h2 := ofReal_qPochhammerInf q hq2
  rw [Complex.ofReal_pow] at h1 h2
  rw [psiReal_eq_qPochhammerInf hq, psi_eq_qPochhammerInf hqC, ← h1, ← h2]
  push_cast
  rfl

/-- Evaluation `phiReal 0 = 1`. -/
@[simp] theorem phiReal_zero : phiReal 0 = 1 := by
  rw [phiReal_eq_qPochhammerInf (by norm_num)]
  simp

/-- Evaluation `psiReal 0 = 1`. -/
@[simp] theorem psiReal_zero : psiReal 0 = 1 := by
  rw [psiReal_eq_qPochhammerInf (by norm_num)]
  simp

/-- One-sided series expansion `phiReal q = 1 + 2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2)` for `|q| < 1`. -/
theorem phiReal_eq_one_add_two_tsum {q : ℝ} (hq : |q| < 1) :
    phiReal q = 1 + 2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2) := by
  have hqR : ‖q‖ < 1 := by simpa [Real.norm_eq_abs] using hq
  rw [phiReal_eq_qPochhammerInf hq,
    ← QSeries.one_add_two_mul_tsum_pow_succ_sq_eq_qPochhammerInf hqR]

/-- Series expansion `psiReal q = ∑' n : ℕ, q ^ (n * (n + 1) / 2)` for `|q| < 1`. -/
theorem psiReal_eq_tsum {q : ℝ} (hq : |q| < 1) :
    psiReal q = ∑' n : ℕ, q ^ (n * (n + 1) / 2) := by
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hq
  apply Complex.ofReal_inj.mp
  rw [ofReal_psiReal hq, psi_eq_tsum hqC, Complex.ofReal_tsum]
  simp

/-- Strict positivity `0 < phiReal q` for all `|q| < 1`. -/
theorem phiReal_pos_of_abs_lt_one {q : ℝ} (hq : |q| < 1) : 0 < phiReal q := by
  have hq2 : q ^ 2 < 1 := by
    simpa [sq_abs] using pow_lt_one₀ (abs_nonneg q) hq two_ne_zero
  have h1 : 0 < TauCeti.qPochhammerInf (-q) (q ^ 2) :=
    qPochhammerInf_pos_of_abs_lt_one (by simpa using hq) (sq_nonneg q) hq2
  have h2 : 0 < TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) :=
    qPochhammerInf_pos_of_abs_lt_one (by rwa [abs_of_nonneg (sq_nonneg q)]) (sq_nonneg q) hq2
  rw [phiReal_eq_qPochhammerInf hq]
  positivity

/-- Strict positivity `0 < psiReal q` for all `|q| < 1`. -/
theorem psiReal_pos_of_abs_lt_one {q : ℝ} (hq : |q| < 1) : 0 < psiReal q := by
  have hq2 : q ^ 2 < 1 := by
    simpa [sq_abs] using pow_lt_one₀ (abs_nonneg q) hq two_ne_zero
  have h1 : 0 < TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) :=
    qPochhammerInf_pos_of_abs_lt_one (by rwa [abs_of_nonneg (sq_nonneg q)]) (sq_nonneg q) hq2
  have h2 : 0 < TauCeti.qPochhammerInf q (q ^ 2) :=
    qPochhammerInf_pos_of_abs_lt_one hq (sq_nonneg q) hq2
  rw [psiReal_eq_qPochhammerInf hq]
  positivity

/-- For `q ∈ (0, 1)`, `1 < phiReal q`. -/
theorem one_lt_phiReal {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) : 1 < phiReal q := by
  have habs : |q| < 1 := abs_lt_one_of_mem_Ioo hq
  rw [phiReal_eq_one_add_two_tsum habs]
  have hsum : Summable fun n : ℕ ↦ q ^ ((n + 1) ^ 2) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one hq.1.le hq.2) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_pow, abs_of_pos hq.1]
    exact pow_le_pow_of_le_one hq.1.le hq.2.le (by nlinarith)
  have hle : q ^ ((0 + 1) ^ 2) ≤ ∑' n : ℕ, q ^ ((n + 1) ^ 2) :=
    hsum.le_tsum 0 fun n _ ↦ pow_nonneg hq.1.le _
  linarith [hq.1, show q ^ ((0 + 1) ^ 2) = q by ring]

/-- For `q ∈ (0, 1)`, `0 < phiReal (-q)`. -/
theorem phiReal_neg_pos {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) : 0 < phiReal (-q) :=
  phiReal_pos_of_abs_lt_one (by rw [abs_neg]; exact abs_lt_one_of_mem_Ioo hq)

/-- For `q ∈ (0, 1)`, `0 < phiReal q`. -/
theorem phiReal_pos {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) : 0 < phiReal q :=
  lt_trans zero_lt_one (one_lt_phiReal hq)

/-- For `q ∈ (0, 1)`, `1 < psiReal q`. -/
theorem one_lt_psiReal {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) : 1 < psiReal q := by
  have habs : |q| < 1 := abs_lt_one_of_mem_Ioo hq
  rw [psiReal_eq_tsum habs]
  have hsum : Summable fun n : ℕ ↦ q ^ (n * (n + 1) / 2) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one hq.1.le hq.2) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_pow, abs_of_pos hq.1]
    have htri : n ≤ n * (n + 1) / 2 := by
      refine Nat.le_div_iff_mul_le two_pos |>.mpr ?_
      rcases n with _ | n
      · simp
      · nlinarith
    exact pow_le_pow_of_le_one hq.1.le hq.2.le htri
  have hle : ∑ n ∈ ({0, 1} : Finset ℕ), q ^ (n * (n + 1) / 2) ≤
      ∑' n : ℕ, q ^ (n * (n + 1) / 2) :=
    hsum.sum_le_tsum {0, 1} fun n _ ↦ pow_nonneg hq.1.le _
  have hpair : (∑ n ∈ ({0, 1} : Finset ℕ), q ^ (n * (n + 1) / 2)) = 1 + q := by
    simp
  linarith [hq.1]

/-- For `q ∈ (0, 1)`, `0 < psiReal (-q)`. -/
theorem psiReal_neg_pos {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) : 0 < psiReal (-q) :=
  psiReal_pos_of_abs_lt_one (by rw [abs_neg]; exact abs_lt_one_of_mem_Ioo hq)

/-- For `q ∈ (0, 1)`, `0 < psiReal q`. -/
theorem psiReal_pos {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) : 0 < psiReal q :=
  lt_trans zero_lt_one (one_lt_psiReal hq)

/-! ### Real quadratic and quartic theta identities and continuity at zero -/

private lemma abs_pow_lt_one {q : ℝ} (hq : |q| < 1) {n : ℕ} (hn : n ≠ 0) : |q ^ n| < 1 := by
  rw [abs_pow]
  exact pow_lt_one₀ (abs_nonneg q) hq hn

/-- Real quadratic identity `phiReal q ^ 2 + phiReal (-q) ^ 2 = 2 * phiReal (q ^ 2) ^ 2` for
`|q| < 1`. -/
theorem phiReal_sq_add_phiReal_neg_sq {q : ℝ} (hq : |q| < 1) :
    phiReal q ^ 2 + phiReal (-q) ^ 2 = 2 * phiReal (q ^ 2) ^ 2 := by
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hq
  apply Complex.ofReal_inj.mp
  push_cast
  rw [ofReal_phiReal hq, ofReal_phiReal (by simpa using hq),
    ofReal_phiReal (abs_pow_lt_one hq two_ne_zero)]
  simpa using phi_sq_add_phi_neg_sq hqC

/-- Real product identity `phiReal q * phiReal (-q) = phiReal (-(q ^ 2)) ^ 2` for `|q| < 1`. -/
theorem phiReal_mul_phiReal_neg {q : ℝ} (hq : |q| < 1) :
    phiReal q * phiReal (-q) = phiReal (-(q ^ 2)) ^ 2 := by
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hq
  apply Complex.ofReal_inj.mp
  push_cast
  rw [ofReal_phiReal hq, ofReal_phiReal (by simpa using hq),
    ofReal_phiReal (by simpa using abs_pow_lt_one hq two_ne_zero)]
  simpa using phi_mul_phi_neg hqC

/-- Real difference-of-squares identity
`phiReal q ^ 2 - phiReal (-q) ^ 2 = 8 * q * psiReal (q ^ 4) ^ 2` for `|q| < 1`. -/
theorem phiReal_sq_sub_phiReal_neg_sq {q : ℝ} (hq : |q| < 1) :
    phiReal q ^ 2 - phiReal (-q) ^ 2 = 8 * q * psiReal (q ^ 4) ^ 2 := by
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hq
  apply Complex.ofReal_inj.mp
  push_cast
  rw [ofReal_phiReal hq, ofReal_phiReal (by simpa using hq),
    ofReal_psiReal (abs_pow_lt_one hq (by decide : 4 ≠ 0))]
  simpa using phi_sq_sub_phi_neg_sq hqC

/-- Jacobi's real quartic identity
`phiReal q ^ 4 - phiReal (-q) ^ 4 = 16 * q * psiReal (q ^ 2) ^ 4` for `|q| < 1`. -/
theorem phiReal_pow_four_sub_phiReal_neg_pow_four {q : ℝ} (hq : |q| < 1) :
    phiReal q ^ 4 - phiReal (-q) ^ 4 = 16 * q * psiReal (q ^ 2) ^ 4 := by
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hq
  apply Complex.ofReal_inj.mp
  push_cast
  rw [ofReal_phiReal hq, ofReal_phiReal (by simpa using hq),
    ofReal_psiReal (abs_pow_lt_one hq two_ne_zero)]
  simpa using phi_pow_four_sub_phi_neg_pow_four hqC

/-- Real `ψ`-doubling identity `psiReal q ^ 2 = phiReal q * psiReal (q ^ 2)` for `|q| < 1`. -/
theorem psiReal_sq_eq_phiReal_mul_psiReal_sq {q : ℝ} (hq : |q| < 1) :
    psiReal q ^ 2 = phiReal q * psiReal (q ^ 2) := by
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hq
  apply Complex.ofReal_inj.mp
  push_cast
  rw [ofReal_psiReal hq, ofReal_phiReal hq, ofReal_psiReal (abs_pow_lt_one hq two_ne_zero)]
  simpa using psi_sq_eq_phi_mul_psi_sq hqC

/-- Negated real `ψ`-doubling identity `psiReal (-q) ^ 2 = phiReal (-q) * psiReal (q ^ 2)` for
`|q| < 1`. -/
theorem psiReal_neg_sq_eq_phiReal_neg_mul_psiReal_sq {q : ℝ} (hq : |q| < 1) :
    psiReal (-q) ^ 2 = phiReal (-q) * psiReal (q ^ 2) := by
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hq
  apply Complex.ofReal_inj.mp
  push_cast
  rw [ofReal_psiReal (by simpa using hq), ofReal_phiReal (by simpa using hq),
    ofReal_psiReal (abs_pow_lt_one hq two_ne_zero)]
  simpa using psi_neg_sq_eq_phi_neg_mul_psi_sq hqC

/-- Strict inequality `phiReal (-q) < phiReal q` for `q ∈ (0, 1)`. -/
theorem phiReal_neg_lt_phiReal {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    phiReal (-q) < phiReal q := by
  have hq0 : 0 < q := hq.1
  have habs : |q| < 1 := abs_lt_one_of_mem_Ioo hq
  have hpsi4 : 0 < psiReal (q ^ 4) :=
    psiReal_pos_of_abs_lt_one (abs_pow_lt_one habs (by decide : 4 ≠ 0))
  have hsub : 0 < phiReal q ^ 2 - phiReal (-q) ^ 2 := by
    rw [phiReal_sq_sub_phiReal_neg_sq habs]
    positivity
  have hsq : phiReal (-q) ^ 2 < phiReal q ^ 2 := sub_pos.mp hsub
  nlinarith [phiReal_neg_pos hq, phiReal_pos hq]

/-- Limit `phiReal x → 1` as `x → 0`. -/
theorem tendsto_phiReal_zero : Filter.Tendsto phiReal (𝓝 0) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h4 : Filter.Tendsto (fun x : ℝ ↦ 4 * |x|) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun x : ℝ ↦ 4 * |x| := continuous_const.mul continuous_abs
    simpa only [abs_zero, mul_zero] using hc.tendsto 0
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h4
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
  have hx_half : |x| < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hx1 : |x| < 1 := by linarith
  rw [phiReal_eq_one_add_two_tsum hx1, add_sub_cancel_left, Real.norm_eq_abs, abs_mul,
    abs_of_pos two_pos]
  have hdom : ∀ n : ℕ, ‖x ^ ((n + 1) ^ 2)‖ ≤ |x| * (1 / 2 : ℝ) ^ n := fun n ↦ by
    rw [Real.norm_eq_abs, abs_pow]
    calc |x| ^ ((n + 1) ^ 2)
        ≤ |x| ^ (n + 1) := pow_le_pow_of_le_one (abs_nonneg x) hx1.le (by nlinarith)
      _ = |x| * |x| ^ n := by rw [pow_succ']
      _ ≤ |x| * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx_half.le n) (abs_nonneg x)
  have hsum_dom : Summable fun n : ℕ ↦ |x| * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_two).mul_left |x|
  have hsum_norm := (Summable.of_norm_bounded hsum_dom hdom).norm
  have hle : ‖∑' n : ℕ, x ^ ((n + 1) ^ 2)‖ ≤ ∑' n : ℕ, (|x| * (1 / 2 : ℝ) ^ n) :=
    (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hdom hsum_dom)
  rw [Real.norm_eq_abs, tsum_mul_left, tsum_geometric_two] at hle
  linarith

/-- Limit `psiReal x → 1` as `x → 0`. -/
theorem tendsto_psiReal_zero : Filter.Tendsto psiReal (𝓝 0) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Filter.Tendsto (fun x : ℝ ↦ |x| * 2) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun x : ℝ ↦ |x| * 2 := continuous_abs.mul continuous_const
    simpa only [abs_zero, zero_mul] using hc.tendsto 0
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h2
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
  have hx_half : |x| < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hx1 : |x| < 1 := by linarith
  have hsum_full : Summable fun n : ℕ ↦ x ^ (n * (n + 1) / 2) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg x) hx1) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_pow]
    have htri : n ≤ n * (n + 1) / 2 := by
      refine Nat.le_div_iff_mul_le two_pos |>.mpr ?_
      rcases n with _ | n
      · simp
      · nlinarith
    exact pow_le_pow_of_le_one (abs_nonneg x) hx1.le htri
  rw [psiReal_eq_tsum hx1, hsum_full.tsum_eq_zero_add]
  simp only [Nat.zero_mul, Nat.zero_div, pow_zero, add_sub_cancel_left]
  have hdom : ∀ n : ℕ, ‖x ^ ((n + 1) * (n + 1 + 1) / 2)‖ ≤ |x| * (1 / 2 : ℝ) ^ n := fun n ↦ by
    rw [Real.norm_eq_abs, abs_pow]
    have htri : n + 1 ≤ (n + 1) * (n + 1 + 1) / 2 :=
      (Nat.le_div_iff_mul_le two_pos).mpr (by nlinarith)
    calc |x| ^ ((n + 1) * (n + 1 + 1) / 2)
        ≤ |x| ^ (n + 1) := pow_le_pow_of_le_one (abs_nonneg x) hx1.le htri
      _ = |x| * |x| ^ n := by rw [pow_succ']
      _ ≤ |x| * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx_half.le n) (abs_nonneg x)
  have hsum_dom : Summable fun n : ℕ ↦ |x| * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_two).mul_left |x|
  have hsum_norm := (Summable.of_norm_bounded hsum_dom hdom).norm
  have hle : ‖∑' n : ℕ, x ^ ((n + 1) * (n + 1 + 1) / 2)‖ ≤
      ∑' n : ℕ, (|x| * (1 / 2 : ℝ) ^ n) :=
    (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hdom hsum_dom)
  rw [tsum_mul_left, tsum_geometric_two] at hle
  exact hle

/-! ### Jacobi modulus `jacobiModulus` and basic evaluations on `(0, 1)` -/

/-- Squared Jacobi elliptic modulus `α(q) := 1 - (φ(-q) / φ(q))^4` for `q : ℝ`. -/
noncomputable def jacobiModulus (q : ℝ) : ℝ := 1 - (phiReal (-q) / phiReal q) ^ 4

/-- Defining relation for `jacobiModulus`. -/
theorem jacobiModulus_def (q : ℝ) :
    jacobiModulus q = 1 - (phiReal (-q) / phiReal q) ^ 4 := by rfl

/-- Complementary modulus formula `1 - jacobiModulus q = phiReal (-q) ^ 4 / phiReal q ^ 4`. -/
theorem one_sub_jacobiModulus (q : ℝ) :
    1 - jacobiModulus q = phiReal (-q) ^ 4 / phiReal q ^ 4 := by
  rw [jacobiModulus_def, div_pow]
  ring

/-- Quotient expression `jacobiModulus q = 16 * q * psiReal (q ^ 2) ^ 4 / phiReal q ^ 4` for
`q ∈ (0, 1)`. -/
theorem jacobiModulus_eq {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    jacobiModulus q = 16 * q * psiReal (q ^ 2) ^ 4 / phiReal q ^ 4 := by
  have habs : |q| < 1 := abs_lt_one_of_mem_Ioo hq
  have hphi : phiReal q ^ 4 ≠ 0 := pow_ne_zero 4 (phiReal_pos hq).ne'
  rw [jacobiModulus_def, div_pow, one_sub_div hphi,
    phiReal_pow_four_sub_phiReal_neg_pow_four habs]

/-- Strict positivity `0 < jacobiModulus q` for `q ∈ (0, 1)`. -/
theorem jacobiModulus_pos {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) : 0 < jacobiModulus q := by
  have hq0 : 0 < q := hq.1
  have habs : |q| < 1 := abs_lt_one_of_mem_Ioo hq
  have hpsi2 : 0 < psiReal (q ^ 2) :=
    psiReal_pos_of_abs_lt_one (abs_pow_lt_one habs two_ne_zero)
  have hphi : 0 < phiReal q := phiReal_pos hq
  rw [jacobiModulus_eq hq]
  positivity

/-- Upper bound `jacobiModulus q < 1` for `q ∈ (0, 1)`. -/
theorem jacobiModulus_lt_one {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) : jacobiModulus q < 1 := by
  have hpos : 0 < 1 - jacobiModulus q := by
    rw [one_sub_jacobiModulus]
    have h1 := phiReal_neg_pos hq
    have h2 := phiReal_pos hq
    positivity
  linarith

/-- Square-root evaluation `√(jacobiModulus q) = 4 * √q * psiReal (q ^ 2) ^ 2 / phiReal q ^ 2`
for `q ∈ (0, 1)`. -/
theorem sqrt_jacobiModulus {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    √(jacobiModulus q) = 4 * √q * psiReal (q ^ 2) ^ 2 / phiReal q ^ 2 := by
  have habs : |q| < 1 := abs_lt_one_of_mem_Ioo hq
  have hpsi2 : 0 ≤ psiReal (q ^ 2) :=
    (psiReal_pos_of_abs_lt_one (abs_pow_lt_one habs two_ne_zero)).le
  have hphi : 0 ≤ phiReal q := (phiReal_pos hq).le
  have hrhs : 0 ≤ 4 * √q * psiReal (q ^ 2) ^ 2 / phiReal q ^ 2 := by positivity
  rw [jacobiModulus_eq hq, ← Real.sqrt_sq hrhs]
  congr 1
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hq.1.le]
  ring

/-- Complementary square-root evaluation
`√(1 - jacobiModulus q) = phiReal (-q) ^ 2 / phiReal q ^ 2`. -/
theorem sqrt_one_sub_jacobiModulus (q : ℝ) :
    √(1 - jacobiModulus q) = phiReal (-q) ^ 2 / phiReal q ^ 2 := by
  have hrhs : 0 ≤ phiReal (-q) ^ 2 / phiReal q ^ 2 := by positivity
  rw [one_sub_jacobiModulus, ← Real.sqrt_sq hrhs]
  congr 1
  ring

/-! ### Jacobi's inversion formula and complementary nome relation -/

private lemma agmSequences_mul_left (c x y : ℝ≥0) (n : ℕ) :
    NNReal.agmSequences (c * x) (c * y) n =
      (c * (NNReal.agmSequences x y n).1, c * (NNReal.agmSequences x y n).2) := by
  induction n with
  | zero =>
    simp only [NNReal.agmSequences_zero, Prod.mk.injEq]
    constructor
    · rw [show c * x * (c * y) = c ^ 2 * (x * y) by ring, NNReal.sqrt_mul, NNReal.sqrt_sq]
    · rw [← mul_add, mul_div_assoc]
  | succ n ih =>
    rw [NNReal.agmSequences_succ', NNReal.agmSequences_succ', ih]
    simp only [Prod.mk.injEq]
    constructor
    · rw [show c * (NNReal.agmSequences x y n).1 * (c * (NNReal.agmSequences x y n).2) =
        c ^ 2 * ((NNReal.agmSequences x y n).1 * (NNReal.agmSequences x y n).2) by ring,
        NNReal.sqrt_mul, NNReal.sqrt_sq]
    · rw [← mul_add, mul_div_assoc]

private lemma agm_mul_left (c x y : ℝ≥0) :
    NNReal.agm (c * x) (c * y) = c * NNReal.agm x y := by
  have ht1 := NNReal.tendsto_agmSequences_snd_agm (x := c * x) (y := c * y)
  have ht2 : Filter.Tendsto (fun n ↦ c * (NNReal.agmSequences x y n).2) Filter.atTop
      (𝓝 (c * NNReal.agm x y)) :=
    NNReal.tendsto_agmSequences_snd_agm.const_mul c
  exact tendsto_nhds_unique ht1 (ht2.congr fun n ↦ by rw [agmSequences_mul_left])

private lemma agmSequences_phiReal_sq {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) :
    NNReal.agmSequences (phiReal (-q) ^ 2).toNNReal (phiReal q ^ 2).toNNReal m =
      ((phiReal (-(q ^ (2 ^ (m + 1)))) ^ 2).toNNReal,
       (phiReal (q ^ (2 ^ (m + 1))) ^ 2).toNNReal) := by
  induction m with
  | zero =>
    have habs : |q| < 1 := abs_lt_one_of_mem_Ioo hq
    rw [NNReal.agmSequences_zero, zero_add, pow_one]
    refine Prod.ext (NNReal.eq ?_) (NNReal.eq ?_)
    · rw [Real.coe_sqrt, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _),
        Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ (sq_nonneg _),
        mul_comm, ← mul_pow, phiReal_mul_phiReal_neg habs, Real.sqrt_sq (sq_nonneg _)]
    · rw [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat,
        Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ (sq_nonneg _),
        Real.coe_toNNReal _ (sq_nonneg _)]
      linarith [phiReal_sq_add_phiReal_neg_sq habs]
  | succ m ih =>
    let r : ℝ := q ^ (2 ^ (m + 1))
    have hr : r ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨pow_pos hq.1 _, pow_lt_one₀ hq.1.le hq.2 (pow_ne_zero (m + 1) two_ne_zero)⟩
    have hr_abs : |r| < 1 := abs_lt_one_of_mem_Ioo hr
    have hpow : r ^ 2 = q ^ (2 ^ (m + 2)) := by
      dsimp only [r]
      rw [← pow_mul, ← pow_succ]
    rw [NNReal.agmSequences_succ', ih]
    refine Prod.ext (NNReal.eq ?_) (NNReal.eq ?_)
    · rw [Real.coe_sqrt, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _),
        Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ (sq_nonneg _),
        mul_comm, ← mul_pow, phiReal_mul_phiReal_neg hr_abs, Real.sqrt_sq (sq_nonneg _), hpow]
    · rw [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat,
        Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ (sq_nonneg _),
        Real.coe_toNNReal _ (sq_nonneg _), ← hpow]
      linarith [phiReal_sq_add_phiReal_neg_sq hr_abs]

private lemma tendsto_pow_two_pow_zero {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun m : ℕ ↦ q ^ (2 ^ m)) Filter.atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).comp
    (tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two)

/-- **Jacobi's inversion formula**: for `q ∈ (0, 1)`,
`hypergeomZ (jacobiModulus q) = phiReal q ^ 2`. -/
theorem hypergeomZ_jacobiModulus {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    hypergeomZ (jacobiModulus q) = phiReal q ^ 2 := by
  let u : ℝ≥0 := (phiReal q ^ 2).toNNReal
  let v : ℝ≥0 := (phiReal (-q) ^ 2).toNNReal
  have ht_seq : Filter.Tendsto (fun m : ℕ ↦ ((NNReal.agmSequences v u m).2 : ℝ)) Filter.atTop
      (𝓝 (NNReal.agm v u : ℝ)) :=
    NNReal.tendsto_coe.mpr NNReal.tendsto_agmSequences_snd_agm
  have ht_one : Filter.Tendsto (fun m : ℕ ↦ phiReal (q ^ (2 ^ (m + 1))) ^ 2) Filter.atTop
      (𝓝 1) := by
    have ht0 : Filter.Tendsto (fun m : ℕ ↦ q ^ (2 ^ (m + 1))) Filter.atTop (𝓝 0) :=
      (tendsto_pow_two_pow_zero hq).comp (Filter.tendsto_add_atTop_nat 1)
    simpa using (tendsto_phiReal_zero.comp ht0).pow 2
  have hagm_vu : (NNReal.agm v u : ℝ) = 1 :=
    tendsto_nhds_unique ht_seq (ht_one.congr fun m ↦ by
      rw [agmSequences_phiReal_sq hq m, Real.coe_toNNReal _ (sq_nonneg _)])
  let k' : ℝ := √(1 - jacobiModulus q)
  have hk'_eq : k' = phiReal (-q) ^ 2 / phiReal q ^ 2 := sqrt_one_sub_jacobiModulus q
  have hk'_nn : 0 ≤ k' := Real.sqrt_nonneg _
  have hphi_sq_ne : phiReal q ^ 2 ≠ 0 := pow_ne_zero 2 (phiReal_pos hq).ne'
  have hv_eq : u * k'.toNNReal = v := by
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ hk'_nn,
      Real.coe_toNNReal _ (sq_nonneg _), hk'_eq, mul_div_cancel₀ _ hphi_sq_ne]
  have hagm_scale : phiReal q ^ 2 * (NNReal.agm 1 k'.toNNReal : ℝ) = 1 := by
    have h1 : NNReal.agm u v = u * NNReal.agm 1 k'.toNNReal := by
      calc NNReal.agm u v
          = NNReal.agm (u * 1) (u * k'.toNNReal) := by rw [mul_one, hv_eq]
        _ = u * NNReal.agm 1 k'.toNNReal := agm_mul_left u 1 k'.toNNReal
    rw [NNReal.agm_comm] at hagm_vu
    have hcoe := congrArg NNReal.toReal h1
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _)] at hcoe
    exact hcoe.symm.trans hagm_vu
  have hα0 : 0 ≤ jacobiModulus q := (jacobiModulus_pos hq).le
  have hα1 : jacobiModulus q < 1 := jacobiModulus_lt_one hq
  have hk_sq : (√(jacobiModulus q)) ^ 2 < 1 := by rwa [Real.sq_sqrt hα0]
  have hK1 := legendreK_sqrt_eq_pi_div_two_mul_hypergeomZ hα0 hα1
  have hK2 := TauCeti.Real.legendreK_eq_pi_div_two_mul_agm hk_sq
  rw [Real.sq_sqrt hα0] at hK2
  have hinv : ((NNReal.agm 1 k'.toNNReal : ℝ))⁻¹ = phiReal q ^ 2 :=
    inv_eq_of_mul_eq_one_left hagm_scale
  have heq : π / 2 * hypergeomZ (jacobiModulus q) = π / 2 * phiReal q ^ 2 := by
    calc π / 2 * hypergeomZ (jacobiModulus q)
        = π / (2 * (NNReal.agm 1 k'.toNNReal : ℝ)) := hK1.symm.trans hK2
      _ = π / 2 * ((NNReal.agm 1 k'.toNNReal : ℝ))⁻¹ := by ring
      _ = π / 2 * phiReal q ^ 2 := by rw [hinv]
  exact mul_left_cancel₀ (div_ne_zero Real.pi_ne_zero two_ne_zero) heq

private lemma landen_step_jacobiModulus {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    TauCeti.Real.legendreK √(1 - jacobiModulus x) / phiReal x ^ 2 =
      (1 / 2) *
        (TauCeti.Real.legendreK √(1 - jacobiModulus (x ^ 2)) / phiReal (x ^ 2) ^ 2) := by
  have hx_abs : |x| < 1 := abs_lt_one_of_mem_Ioo hx
  have hx2 : x ^ 2 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨pow_pos hx.1 2, pow_lt_one₀ hx.1.le hx.2 two_ne_zero⟩
  set k' := √(1 - jacobiModulus x)
  have hk'_eq : k' = phiReal (-x) ^ 2 / phiReal x ^ 2 := sqrt_one_sub_jacobiModulus x
  have hk'0 : 0 ≤ k' := Real.sqrt_nonneg _
  have hk'1 : k' < 1 := by
    rw [hk'_eq, div_lt_one (pow_pos (phiReal_pos hx) 2)]
    exact pow_lt_pow_left₀ (phiReal_neg_lt_phiReal hx) (phiReal_neg_pos hx).le two_ne_zero
  have hphi_pos : 0 < phiReal x := phiReal_pos hx
  have hphi_neg_pos : 0 < phiReal (-x) := phiReal_neg_pos hx
  have hphi2_pos : 0 < phiReal (x ^ 2) := phiReal_pos hx2
  have hsqrt_k' : √k' = phiReal (-x) / phiReal x := by
    rw [hk'_eq, ← div_pow]
    exact Real.sqrt_sq (div_pos hphi_neg_pos hphi_pos).le
  have hone_add : 1 + k' = 2 * phiReal (x ^ 2) ^ 2 / phiReal x ^ 2 := by
    rw [hk'_eq, one_add_div (pow_ne_zero 2 hphi_pos.ne'), phiReal_sq_add_phiReal_neg_sq hx_abs]
  have htwo_div : 2 * √k' / (1 + k') = √(1 - jacobiModulus (x ^ 2)) := by
    rw [hsqrt_k', hone_add, sqrt_one_sub_jacobiModulus (x ^ 2), ← phiReal_mul_phiReal_neg hx_abs]
    field_simp [hphi_pos.ne', hphi2_pos.ne']
  have hlanden := TauCeti.Real.legendreK_two_mul_sqrt_div_one_add hk'0 hk'1
  rw [htwo_div, hone_add] at hlanden
  rw [hlanden]
  field_simp [hphi_pos.ne', hphi2_pos.ne']

private lemma landen_iter_jacobiModulus {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) :
    TauCeti.Real.legendreK √(1 - jacobiModulus q) / phiReal q ^ 2 =
      (1 / (2 : ℝ) ^ m) *
        (TauCeti.Real.legendreK √(1 - jacobiModulus (q ^ (2 ^ m))) /
          phiReal (q ^ (2 ^ m)) ^ 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let r : ℝ := q ^ (2 ^ m)
    have hr : r ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨pow_pos hq.1 _, pow_lt_one₀ hq.1.le hq.2 (pow_ne_zero m two_ne_zero)⟩
    have hpow : r ^ 2 = q ^ (2 ^ (m + 1)) := by
      dsimp only [r]
      rw [← pow_mul, ← pow_succ]
    rw [ih, landen_step_jacobiModulus hr, hpow, pow_succ]
    ring

private lemma log_four_div_sqrt_jacobiModulus {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log (4 / √(1 - (√(1 - jacobiModulus x)) ^ 2)) =
      -(1 / 2) * Real.log x + Real.log (phiReal x ^ 2 / psiReal (x ^ 2) ^ 2) := by
  have hx_abs : |x| < 1 := abs_lt_one_of_mem_Ioo hx
  have hα0 : 0 ≤ 1 - jacobiModulus x := sub_nonneg.mpr (jacobiModulus_lt_one hx).le
  have hphi : 0 < phiReal x := phiReal_pos hx
  have hpsi2 : 0 < psiReal (x ^ 2) :=
    psiReal_pos_of_abs_lt_one (abs_pow_lt_one hx_abs two_ne_zero)
  have hsqrtx : 0 < √x := Real.sqrt_pos.mpr hx.1
  rw [Real.sq_sqrt hα0, sub_sub_cancel, sqrt_jacobiModulus hx]
  have hquot : 4 / (4 * √x * psiReal (x ^ 2) ^ 2 / phiReal x ^ 2) =
      (√x)⁻¹ * (phiReal x ^ 2 / psiReal (x ^ 2) ^ 2) := by
    field_simp [hphi.ne', hpsi2.ne', hsqrtx.ne']
  rw [hquot, Real.log_mul (inv_ne_zero hsqrtx.ne') (by positivity), Real.log_inv,
    Real.log_sqrt hx.1.le]
  ring

/-- **Jacobi's complementary nome relation**: for `q ∈ (0, 1)`,
`hypergeomZ (1 - jacobiModulus q) / hypergeomZ (jacobiModulus q) = -Real.log q / Real.pi`. -/
theorem hypergeomZ_one_sub_jacobiModulus_div {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    hypergeomZ (1 - jacobiModulus q) / hypergeomZ (jacobiModulus q) = -Real.log q / π := by
  let xm : ℕ → ℝ := fun m ↦ q ^ (2 ^ m)
  have hxm_mem : ∀ m : ℕ, xm m ∈ Set.Ioo (0 : ℝ) 1 := fun m ↦
    ⟨pow_pos hq.1 _, pow_lt_one₀ hq.1.le hq.2 (pow_ne_zero m two_ne_zero)⟩
  have hxm_zero : Filter.Tendsto xm Filter.atTop (𝓝 0) := tendsto_pow_two_pow_zero hq
  let km : ℕ → ℝ := fun m ↦ √(1 - jacobiModulus (xm m))
  have hkm_tendsto : Filter.Tendsto km Filter.atTop (𝓝 1) := by
    have hxm_neg : Filter.Tendsto (fun m ↦ -xm m) Filter.atTop (𝓝 0) := by
      simpa using hxm_zero.neg
    have hnum : Filter.Tendsto (fun m ↦ phiReal (-xm m) ^ 2) Filter.atTop (𝓝 1) := by
      simpa using (tendsto_phiReal_zero.comp hxm_neg).pow 2
    have hden : Filter.Tendsto (fun m ↦ phiReal (xm m) ^ 2) Filter.atTop (𝓝 1) := by
      simpa using (tendsto_phiReal_zero.comp hxm_zero).pow 2
    have hdiv := hnum.div hden one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr fun m ↦ (sqrt_one_sub_jacobiModulus (xm m)).symm
  have hkm_lt : ∀ m : ℕ, km m ∈ Set.Iio (1 : ℝ) := fun m ↦ by
    change √(1 - jacobiModulus (xm m)) < 1
    rw [sqrt_one_sub_jacobiModulus (xm m),
      div_lt_one (pow_pos (phiReal_pos (hxm_mem m)) 2)]
    exact pow_lt_pow_left₀ (phiReal_neg_lt_phiReal (hxm_mem m))
      (phiReal_neg_pos (hxm_mem m)).le two_ne_zero
  have hkm_nhdsLT : Filter.Tendsto km Filter.atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within km hkm_tendsto
      (Filter.Eventually.of_forall hkm_lt)
  have hrem : Filter.Tendsto
      (fun m ↦ TauCeti.Real.legendreK (km m) - Real.log (4 / √(1 - (km m) ^ 2)))
      Filter.atTop (𝓝 0) :=
    TauCeti.Real.tendsto_legendreK_sub_log_nhdsLT_one.comp hkm_nhdsLT
  have hhalf_pow : Filter.Tendsto (fun m : ℕ ↦ (1 / (2 : ℝ) ^ m)) Filter.atTop (𝓝 0) := by
    simpa [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hlog_ratio : Filter.Tendsto
      (fun m ↦ Real.log (phiReal (xm m) ^ 2 / psiReal (xm m ^ 2) ^ 2))
      Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun m ↦ phiReal (xm m) ^ 2) Filter.atTop (𝓝 1) := by
      simpa using (tendsto_phiReal_zero.comp hxm_zero).pow 2
    have h2 : Filter.Tendsto (fun m ↦ psiReal (xm m ^ 2) ^ 2) Filter.atTop (𝓝 1) := by
      have hsq0 : Filter.Tendsto (fun m ↦ xm m ^ 2) Filter.atTop (𝓝 0) := by
        simpa using hxm_zero.pow 2
      simpa using (tendsto_psiReal_zero.comp hsq0).pow 2
    have h12 := h1.div h2 one_ne_zero
    rw [div_one] at h12
    have hlog_c := (Real.continuousAt_log one_ne_zero).tendsto.comp h12
    rw [Real.log_one] at hlog_c
    exact hlog_c.congr fun _ ↦ rfl
  have hnum_lim : Filter.Tendsto (fun m ↦ (1 / (2 : ℝ) ^ m) * TauCeti.Real.legendreK (km m))
      Filter.atTop (𝓝 (-(1 / 2) * Real.log q)) := by
    have hsum_lim : Filter.Tendsto
        (fun m : ℕ ↦ (1 / (2 : ℝ) ^ m) *
            (TauCeti.Real.legendreK (km m) - Real.log (4 / √(1 - (km m) ^ 2))) +
          (-(1 / 2) * Real.log q) +
          (1 / (2 : ℝ) ^ m) * Real.log (phiReal (xm m) ^ 2 / psiReal (xm m ^ 2) ^ 2))
        Filter.atTop (𝓝 (0 * 0 + (-(1 / 2) * Real.log q) + 0 * 0)) :=
      ((hhalf_pow.mul hrem).add tendsto_const_nhds).add (hhalf_pow.mul hlog_ratio)
    simp only [mul_zero, zero_add, add_zero] at hsum_lim
    refine hsum_lim.congr fun m ↦ ?_
    have hlog := log_four_div_sqrt_jacobiModulus (hxm_mem m)
    have hlog_xm : Real.log (xm m) = (2 : ℝ) ^ m * Real.log q := by
      simp [xm, Real.log_pow]
    have h2ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
    dsimp only [km]
    rw [hlog, hlog_xm]
    field_simp [h2ne]
    ring
  have hden_lim : Filter.Tendsto (fun m ↦ phiReal (xm m) ^ 2) Filter.atTop (𝓝 1) := by
    simpa using (tendsto_phiReal_zero.comp hxm_zero).pow 2
  have hquot_lim : Filter.Tendsto
      (fun m ↦ (1 / (2 : ℝ) ^ m) * (TauCeti.Real.legendreK (km m) / phiReal (xm m) ^ 2))
      Filter.atTop (𝓝 (-(1 / 2) * Real.log q)) := by
    have hq_raw := hnum_lim.div hden_lim one_ne_zero
    rw [div_one] at hq_raw
    exact hq_raw.congr fun m ↦ mul_div_assoc _ _ _
  have hval : TauCeti.Real.legendreK √(1 - jacobiModulus q) / phiReal q ^ 2 =
      -(1 / 2) * Real.log q :=
    tendsto_nhds_unique tendsto_const_nhds
      (hquot_lim.congr fun m ↦ (landen_iter_jacobiModulus hq m).symm)
  have h1sub0 : 0 ≤ 1 - jacobiModulus q := sub_nonneg.mpr (jacobiModulus_lt_one hq).le
  have h1sub1 : 1 - jacobiModulus q < 1 := sub_lt_self 1 (jacobiModulus_pos hq)
  rw [legendreK_sqrt_eq_pi_div_two_mul_hypergeomZ h1sub0 h1sub1,
    ← hypergeomZ_jacobiModulus hq] at hval
  have hpi_ne : π ≠ 0 := Real.pi_ne_zero
  have hz_ne : hypergeomZ (jacobiModulus q) ≠ 0 :=
    (hypergeomZ_pos (jacobiModulus_pos hq).le (jacobiModulus_lt_one hq)).ne'
  field_simp [hpi_ne, hz_ne] at hval ⊢
  linarith

/-! ### Nome parameterization equivalence for signature-two modular equations -/

/-- For every `q ∈ (0, 1)` and `n > 0`, `jacobiModulus (q ^ n)` has modular degree `n` over
`jacobiModulus q`. -/
theorem hasModularDegree_jacobiModulus {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ}
    (hn : 0 < n) :
    HasModularDegree n (jacobiModulus q) (jacobiModulus (q ^ n)) := by
  have hqn : q ^ n ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨pow_pos hq.1 n, pow_lt_one₀ hq.1.le hq.2 hn.ne'⟩
  refine ⟨jacobiModulus_pos hq, jacobiModulus_lt_one hq,
    jacobiModulus_pos hqn, jacobiModulus_lt_one hqn, ?_⟩
  rw [hypergeomZ_one_sub_jacobiModulus_div hq, hypergeomZ_one_sub_jacobiModulus_div hqn,
    Real.log_pow]
  ring

/-- Nome formula for the modular multiplier:
`modularMultiplier (jacobiModulus q) (jacobiModulus (q ^ n)) =`
`phiReal q ^ 2 / phiReal (q ^ n) ^ 2` for `q ∈ (0, 1)` and `n > 0`. -/
theorem modularMultiplier_jacobiModulus {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ}
    (hn : 0 < n) :
    modularMultiplier (jacobiModulus q) (jacobiModulus (q ^ n)) =
      phiReal q ^ 2 / phiReal (q ^ n) ^ 2 := by
  have hqn : q ^ n ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨pow_pos hq.1 n, pow_lt_one₀ hq.1.le hq.2 hn.ne'⟩
  rw [modularMultiplier_def, hypergeomZ_jacobiModulus hq, hypergeomZ_jacobiModulus hqn]

/-- Strict decrease of the hypergeometric ratio `γ ↦ hypergeomZ (1 - γ) / hypergeomZ γ` on
`(0, 1)`. -/
theorem strictAntiOn_hypergeomZ_one_sub_div :
    StrictAntiOn (fun γ : ℝ ↦ hypergeomZ (1 - γ) / hypergeomZ γ) (Set.Ioo (0 : ℝ) 1) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  have h1_0 : 0 ≤ γ₁ := hγ₁.1.le
  have h1_1 : γ₁ < 1 := hγ₁.2
  have h2_0 : 0 ≤ γ₂ := hγ₂.1.le
  have h2_1 : γ₂ < 1 := hγ₂.2
  have h1c_0 : 0 ≤ 1 - γ₁ := sub_nonneg.mpr hγ₁.2.le
  have h2c_0 : 0 ≤ 1 - γ₂ := sub_nonneg.mpr hγ₂.2.le
  have h1c_1 : 1 - γ₁ < 1 := sub_lt_self 1 hγ₁.1
  have h2c_1 : 1 - γ₂ < 1 := sub_lt_self 1 hγ₂.1
  have hK1_lt : TauCeti.Real.legendreK √γ₁ < TauCeti.Real.legendreK √γ₂ :=
    TauCeti.Real.strictMonoOn_legendreK
      ⟨Real.sqrt_nonneg _, (Real.sqrt_lt_sqrt h1_0 h1_1).trans_eq Real.sqrt_one⟩
      ⟨Real.sqrt_nonneg _, (Real.sqrt_lt_sqrt h2_0 h2_1).trans_eq Real.sqrt_one⟩
      (Real.sqrt_lt_sqrt h1_0 hlt)
  have hKc_lt : TauCeti.Real.legendreK √(1 - γ₂) < TauCeti.Real.legendreK √(1 - γ₁) :=
    TauCeti.Real.strictMonoOn_legendreK
      ⟨Real.sqrt_nonneg _, (Real.sqrt_lt_sqrt h2c_0 h2c_1).trans_eq Real.sqrt_one⟩
      ⟨Real.sqrt_nonneg _, (Real.sqrt_lt_sqrt h1c_0 h1c_1).trans_eq Real.sqrt_one⟩
      (Real.sqrt_lt_sqrt h2c_0 (by linarith))
  have hK1_pos : 0 < TauCeti.Real.legendreK √γ₁ :=
    TauCeti.Real.legendreK_pos (by rwa [Real.sq_sqrt h1_0])
  have hK2_pos : 0 < TauCeti.Real.legendreK √γ₂ :=
    TauCeti.Real.legendreK_pos (by rwa [Real.sq_sqrt h2_0])
  have hKc2_pos : 0 < TauCeti.Real.legendreK √(1 - γ₂) :=
    TauCeti.Real.legendreK_pos (by rwa [Real.sq_sqrt h2c_0])
  have heq : ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
      hypergeomZ (1 - γ) / hypergeomZ γ =
        TauCeti.Real.legendreK √(1 - γ) / TauCeti.Real.legendreK √γ := fun γ hγ ↦ by
    rw [legendreK_sqrt_eq_pi_div_two_mul_hypergeomZ (sub_nonneg.mpr hγ.2.le) (sub_lt_self 1 hγ.1),
      legendreK_sqrt_eq_pi_div_two_mul_hypergeomZ hγ.1.le hγ.2,
      mul_div_mul_left _ _ (by positivity)]
  dsimp only
  rw [heq γ₁ hγ₁, heq γ₂ hγ₂, div_lt_div_iff₀ hK2_pos hK1_pos]
  nlinarith

/-- `jacobiModulus` restricts to a bijection from `(0, 1)` onto `(0, 1)`. -/
theorem bijOn_jacobiModulus :
    Set.BijOn jacobiModulus (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 1) := by
  refine ⟨fun q hq ↦ ⟨jacobiModulus_pos hq, jacobiModulus_lt_one hq⟩, ?_, ?_⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    have hlog : hypergeomZ (1 - jacobiModulus q₁) / hypergeomZ (jacobiModulus q₁) =
        hypergeomZ (1 - jacobiModulus q₂) / hypergeomZ (jacobiModulus q₂) :=
      congrArg (fun γ ↦ hypergeomZ (1 - γ) / hypergeomZ γ) heq
    rw [hypergeomZ_one_sub_jacobiModulus_div hq₁,
      hypergeomZ_one_sub_jacobiModulus_div hq₂] at hlog
    have hlog_eq : Real.log q₁ = Real.log q₂ := by
      have hpi_ne : π ≠ 0 := Real.pi_ne_zero
      field_simp [hpi_ne] at hlog
      linarith
    exact Real.log_injOn_pos hq₁.1 hq₂.1 hlog_eq
  · intro γ hγ
    let r : ℝ := hypergeomZ (1 - γ) / hypergeomZ γ
    have hr_pos : 0 < r :=
      div_pos (hypergeomZ_pos (sub_nonneg.mpr hγ.2.le) (sub_lt_self 1 hγ.1))
        (hypergeomZ_pos hγ.1.le hγ.2)
    let q : ℝ := Real.exp (-π * r)
    have hq : q ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])⟩
    refine ⟨q, hq, strictAntiOn_hypergeomZ_one_sub_div.injOn
      ⟨jacobiModulus_pos hq, jacobiModulus_lt_one hq⟩ hγ ?_⟩
    dsimp only [q, r]
    rw [hypergeomZ_one_sub_jacobiModulus_div hq, Real.log_exp]
    field_simp [Real.pi_ne_zero]
    rfl

/-- Converse nome parameterization: if `δ` has modular degree `n > 0` over `γ`, then there exists
`q ∈ (0, 1)` with `γ = jacobiModulus q` and `δ = jacobiModulus (q ^ n)`. -/
theorem exists_nome_of_hasModularDegree {n : ℕ} (hn : 0 < n) {γ δ : ℝ}
    (h : HasModularDegree n γ δ) :
    ∃ q ∈ Set.Ioo (0 : ℝ) 1, γ = jacobiModulus q ∧ δ = jacobiModulus (q ^ n) := by
  rcases h with ⟨hγ0, hγ1, hδ0, hδ1, hmod⟩
  obtain ⟨q, hq, hq_eq⟩ := bijOn_jacobiModulus.surjOn ⟨hγ0, hγ1⟩
  refine ⟨q, hq, hq_eq.symm, ?_⟩
  have hqn_deg := hasModularDegree_jacobiModulus hq hn
  have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ0, hδ1⟩
  have hqn_mem : jacobiModulus (q ^ n) ∈ Set.Ioo (0 : ℝ) 1 := ⟨hqn_deg.2.2.1, hqn_deg.2.2.2.1⟩
  refine strictAntiOn_hypergeomZ_one_sub_div.injOn hδ_mem hqn_mem ?_
  rw [← hmod, ← hq_eq, hqn_deg.2.2.2.2]

/-- **Nome parameterization equivalence**: for `n > 0`, `HasModularDegree n γ δ` holds if and only
if there exists `q ∈ (0, 1)` such that `γ = jacobiModulus q` and `δ = jacobiModulus (q ^ n)`. -/
theorem hasModularDegree_iff_exists_nome {n : ℕ} (hn : 0 < n) (γ δ : ℝ) :
    HasModularDegree n γ δ ↔
      ∃ q ∈ Set.Ioo (0 : ℝ) 1, γ = jacobiModulus q ∧ δ = jacobiModulus (q ^ n) := by
  constructor
  · exact exists_nome_of_hasModularDegree hn
  · rintro ⟨q, hq, rfl, rfl⟩
    exact hasModularDegree_jacobiModulus hq hn

/-! ### Ramanujan's theta-to-`(z, α)` catalog evaluations on `(0, 1)` -/

/-- Catalog evaluation `φ(q) = √z` for `q ∈ (0, 1)`, where `z = hypergeomZ (jacobiModulus q)`. -/
theorem phiReal_eq_sqrt_hypergeomZ {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    phiReal q = √(hypergeomZ (jacobiModulus q)) := by
  rw [hypergeomZ_jacobiModulus hq, Real.sqrt_sq (phiReal_pos hq).le]

/-- Catalog evaluation `φ(-q) = √z * (1 - α)^(1/4)` for `q ∈ (0, 1)`. -/
theorem phiReal_neg_eq_sqrt_hypergeomZ_mul {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    phiReal (-q) =
      √(hypergeomZ (jacobiModulus q)) * (1 - jacobiModulus q) ^ (1 / 4 : ℝ) := by
  have h1sub : 0 ≤ 1 - jacobiModulus q := sub_nonneg.mpr (jacobiModulus_lt_one hq).le
  have hphi_pos : 0 < phiReal q := phiReal_pos hq
  have hrhs : 0 ≤ phiReal q * (1 - jacobiModulus q) ^ (1 / 4 : ℝ) :=
    mul_nonneg hphi_pos.le (Real.rpow_nonneg h1sub _)
  rw [← phiReal_eq_sqrt_hypergeomZ hq]
  refine (pow_left_inj₀ (phiReal_neg_pos hq).le hrhs (by decide : 4 ≠ 0)).mp ?_
  rw [mul_pow, ← Real.rpow_natCast ((1 - jacobiModulus q) ^ (1 / 4 : ℝ)) 4,
    ← Real.rpow_mul h1sub, show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one,
    one_sub_jacobiModulus, mul_div_cancel₀ _ (pow_ne_zero 4 hphi_pos.ne')]

/-- Catalog evaluation `φ(-q²) = √z * (1 - α)^(1/8)` for `q ∈ (0, 1)`. -/
theorem phiReal_neg_sq_eq_sqrt_hypergeomZ_mul {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    phiReal (-(q ^ 2)) =
      √(hypergeomZ (jacobiModulus q)) * (1 - jacobiModulus q) ^ (1 / 8 : ℝ) := by
  have habs : |q| < 1 := abs_lt_one_of_mem_Ioo hq
  have h1sub : 0 ≤ 1 - jacobiModulus q := sub_nonneg.mpr (jacobiModulus_lt_one hq).le
  have hlhs : 0 ≤ phiReal (-(q ^ 2)) :=
    (phiReal_pos_of_abs_lt_one (by simpa using abs_pow_lt_one habs two_ne_zero)).le
  have hrhs : 0 ≤ √(hypergeomZ (jacobiModulus q)) * (1 - jacobiModulus q) ^ (1 / 8 : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg h1sub _)
  refine (pow_left_inj₀ hlhs hrhs two_ne_zero).mp ?_
  rw [← phiReal_mul_phiReal_neg habs, phiReal_neg_eq_sqrt_hypergeomZ_mul hq,
    phiReal_eq_sqrt_hypergeomZ hq, mul_pow,
    ← Real.rpow_natCast ((1 - jacobiModulus q) ^ (1 / 8 : ℝ)) 2,
    ← Real.rpow_mul h1sub, show (1 / 8 : ℝ) * (2 : ℕ) = 1 / 4 by norm_num]
  ring

/-- Catalog evaluation `ψ(q²) = (1/2) * √z * (α / q)^(1/4)` for `q ∈ (0, 1)`. -/
theorem psiReal_sq_eq_sqrt_hypergeomZ_mul {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    psiReal (q ^ 2) =
      (1 / 2) * √(hypergeomZ (jacobiModulus q)) * (jacobiModulus q / q) ^ (1 / 4 : ℝ) := by
  have habs : |q| < 1 := abs_lt_one_of_mem_Ioo hq
  have hαq : 0 ≤ jacobiModulus q / q := div_nonneg (jacobiModulus_pos hq).le hq.1.le
  have hlhs : 0 ≤ psiReal (q ^ 2) :=
    (psiReal_pos_of_abs_lt_one (abs_pow_lt_one habs two_ne_zero)).le
  have hphi_pos : 0 < phiReal q := phiReal_pos hq
  have hrhs : 0 ≤ (1 / 2) * phiReal q * (jacobiModulus q / q) ^ (1 / 4 : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) hphi_pos.le) (Real.rpow_nonneg hαq _)
  rw [← phiReal_eq_sqrt_hypergeomZ hq]
  refine (pow_left_inj₀ hlhs hrhs (by decide : 4 ≠ 0)).mp ?_
  rw [mul_pow, mul_pow, ← Real.rpow_natCast ((jacobiModulus q / q) ^ (1 / 4 : ℝ)) 4,
    ← Real.rpow_mul hαq, show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one,
    jacobiModulus_eq hq]
  field_simp [hq.1.ne', hphi_pos.ne']
  ring

/-- Catalog evaluation `ψ(q) = (1 / √2) * √z * (α / q)^(1/8)` for `q ∈ (0, 1)`. -/
theorem psiReal_eq_sqrt_hypergeomZ_mul {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    psiReal q =
      (1 / √2) * √(hypergeomZ (jacobiModulus q)) * (jacobiModulus q / q) ^ (1 / 8 : ℝ) := by
  have habs : |q| < 1 := abs_lt_one_of_mem_Ioo hq
  have hαq : 0 ≤ jacobiModulus q / q := div_nonneg (jacobiModulus_pos hq).le hq.1.le
  have hrhs : 0 ≤ (1 / √2) * √(hypergeomZ (jacobiModulus q)) *
      (jacobiModulus q / q) ^ (1 / 8 : ℝ) :=
    mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hαq _)
  refine (pow_left_inj₀ (psiReal_pos hq).le hrhs two_ne_zero).mp ?_
  rw [psiReal_sq_eq_phiReal_mul_psiReal_sq habs, psiReal_sq_eq_sqrt_hypergeomZ_mul hq,
    phiReal_eq_sqrt_hypergeomZ hq, mul_pow, mul_pow, div_pow, one_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast ((jacobiModulus q / q) ^ (1 / 8 : ℝ)) 2,
    ← Real.rpow_mul hαq, show (1 / 8 : ℝ) * (2 : ℕ) = 1 / 4 by norm_num]
  ring

/-- Catalog evaluation `ψ(-q) = (1 / √2) * √z * (α * (1 - α) / q)^(1/8)` for `q ∈ (0, 1)`. -/
theorem psiReal_neg_eq_sqrt_hypergeomZ_mul {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    psiReal (-q) =
      (1 / √2) * √(hypergeomZ (jacobiModulus q)) *
        (jacobiModulus q * (1 - jacobiModulus q) / q) ^ (1 / 8 : ℝ) := by
  have habs : |q| < 1 := abs_lt_one_of_mem_Ioo hq
  have h1sub : 0 ≤ 1 - jacobiModulus q := sub_nonneg.mpr (jacobiModulus_lt_one hq).le
  have hαq : 0 ≤ jacobiModulus q / q := div_nonneg (jacobiModulus_pos hq).le hq.1.le
  have hprod : 0 ≤ jacobiModulus q * (1 - jacobiModulus q) / q :=
    div_nonneg (mul_nonneg (jacobiModulus_pos hq).le h1sub) hq.1.le
  have hrhs : 0 ≤ (1 / √2) * √(hypergeomZ (jacobiModulus q)) *
      (jacobiModulus q * (1 - jacobiModulus q) / q) ^ (1 / 8 : ℝ) :=
    mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hprod _)
  refine (pow_left_inj₀ (psiReal_neg_pos hq).le hrhs two_ne_zero).mp ?_
  rw [psiReal_neg_sq_eq_phiReal_neg_mul_psiReal_sq habs,
    phiReal_neg_eq_sqrt_hypergeomZ_mul hq, psiReal_sq_eq_sqrt_hypergeomZ_mul hq,
    mul_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast ((jacobiModulus q * (1 - jacobiModulus q) / q) ^ (1 / 8 : ℝ)) 2,
    ← Real.rpow_mul hprod, show (1 / 8 : ℝ) * (2 : ℕ) = 1 / 4 by norm_num,
    show jacobiModulus q * (1 - jacobiModulus q) / q =
      (jacobiModulus q / q) * (1 - jacobiModulus q) by ring,
    Real.mul_rpow hαq h1sub]
  ring

end Papers.arxiv_2604_22267
