module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John B. Friedlander, "A weaker but simpler
   sieve inequality", arXiv:2607.05707, https://arxiv.org/abs/2607.05707, DOI:
   https://doi.org/10.1093/qmath/haag038. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05707.Defs
import Papers.arxiv_2607_05707.SelbergIdentities
import PaperLib.NumberTheory.Sieve.AdmissibleBetaSieve
import PaperLib.NumberTheory.EulerProduct.MeisselMertens

/-!
# Selberg $\Lambda^2$ Sieve Bounds for `arXiv:2607.05707`

Formalization of Selberg's $\Lambda^2$ upper-bound sieve construction, the trial-function
estimate $\sum_{\delta \mid P(z)} \tau^2(\delta) \theta_\delta / \varphi(\delta) = O(1)$,
and the resulting $\Lambda^2$ version of Proposition `(2.2)` from Section 2 (`atlett.tex`,
lines 226–258) of John B. Friedlander's *A weaker but simpler sieve inequality*
(`arXiv:2607.05707`), using standard Lean axioms:

- **Optimal $\Lambda^2$ sieve weights**: `selbergOptLambda`, together with normalization
  (`selbergOptLambda_one`), support (`selbergOptLambda_eq_zero_of_not_dvd`,
  `selbergOptLambda_eq_zero_of_gt`), and the $\tau_3$ bound
  `selbergOptLambda_satisfiesDivisorBound_three`.
- **Pointwise trial-function comparisons**: `log_div_selbergTrialF_le`,
  `tau_sq_div_totient_le_two_div_selbergTrialFPrime`, and `one_add_inv_selbergTrialFPrime_le_exp`.
- **Truncated Selberg denominator lower bound**:
  `exists_pos_mul_prod_le_sum_filter_inv_selbergTrialFPrime`.
- **Main Selberg $\Lambda^2$ estimates**: `exists_sum_tau_sq_mul_divisorTheta_div_totient_le` and
  `exists_sieveQuadraticU_selbergOptLambda_le`.
-/

public section

namespace Papers.arxiv_2607_05707

/-! ### Optimal Selberg $\Lambda^2$ Sieve Weights `selbergOptLambda` -/

/-- Optimal Selberg $\Lambda^2$ sieve weights of level $D$ built from `selbergOptRho` with the
trial multiplicative functions `selbergTrialF` and `selbergTrialFPrime`. -/
noncomputable def selbergOptLambda (P : ℕ) (D : ℝ) : ℕ → ℝ :=
  BoundingSieve.lambdaSquared
    (selbergOptRho P (Real.sqrt D) selbergTrialFPrime selbergTrialF)

/-- Definitional formula for `selbergOptLambda`. -/
theorem selbergOptLambda_def (P : ℕ) (D : ℝ) :
    selbergOptLambda P D =
      BoundingSieve.lambdaSquared
        (selbergOptRho P (Real.sqrt D) selbergTrialFPrime selbergTrialF) := by
  rfl

/-- Pointwise definitional formula for `selbergOptLambda`. -/
@[simp]
theorem selbergOptLambda_apply (P : ℕ) (D : ℝ) (d : ℕ) :
    selbergOptLambda P D d =
      BoundingSieve.lambdaSquared
        (selbergOptRho P (Real.sqrt D) selbergTrialFPrime selbergTrialF) d := by
  rfl

/-- Evaluation of `selbergOptLambda` at $d = 0$. -/
theorem selbergOptLambda_zero_right (P : ℕ) (D : ℝ) : selbergOptLambda P D 0 = 0 := by
  rw [selbergOptLambda_apply, BoundingSieve.lambdaSquared_zero]

private theorem one_le_sum_filter_inv_selbergTrialFPrime {P : ℕ} (hP : P ≠ 0) {y : ℝ}
    (hy : 1 ≤ y) :
    1 ≤ ∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y), 1 / selbergTrialFPrime δ := by
  have h1_mem : 1 ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y) :=
    Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hP, by simpa only [Nat.cast_one] using hy⟩
  calc (1 : ℝ) = 1 / selbergTrialFPrime 1 := by rw [selbergTrialFPrime_one, div_one]
    _ ≤ ∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ y), 1 / selbergTrialFPrime δ :=
        Finset.single_le_sum (f := fun δ : ℕ ↦ 1 / selbergTrialFPrime δ)
          (fun δ hδ ↦ (div_pos one_pos (selbergTrialFPrime_pos
            (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hδ).1).ne')).le) h1_mem

/-- Normalization $\lambda_1 = 1$ of `selbergOptLambda P D` when $P \ne 0$ and $1 \le D$. -/
theorem selbergOptLambda_one {P : ℕ} (hP : P ≠ 0) {D : ℝ} (hD : 1 ≤ D) :
    selbergOptLambda P D 1 = 1 := by
  have hy : 1 ≤ Real.sqrt D := Real.one_le_sqrt.mpr hD
  have hden := one_le_sum_filter_inv_selbergTrialFPrime hP hy
  have hrho1 := selbergOptRho_one hy (lt_of_lt_of_le zero_lt_one hden).ne' selbergTrialF_one
  rw [selbergOptLambda_apply, BoundingSieve.lambdaSquared_one, hrho1, one_pow]

/-- Support of `selbergOptLambda`: $\lambda_d = 0$ whenever $d \nmid P$. -/
theorem selbergOptLambda_eq_zero_of_not_dvd {P : ℕ} (D : ℝ) {d : ℕ} (hd : ¬ d ∣ P) :
    selbergOptLambda P D d = 0 := by
  rw [selbergOptLambda_apply, BoundingSieve.lambdaSquared_eq_sum_filter_product]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hlcm : p.1.lcm p.2 = d := (Finset.mem_filter.mp hp).2
  by_cases hp1 : p.1 ∣ P
  · rw [selbergOptRho_of_not_dvd fun h2 ↦ hd (hlcm ▸ Nat.lcm_dvd hp1 h2), mul_zero]
  · rw [selbergOptRho_of_not_dvd hp1, zero_mul]

/-- Support of `selbergOptLambda`: $\lambda_d = 0$ whenever $0 \le D$ and $D < d$. -/
theorem selbergOptLambda_eq_zero_of_gt (P : ℕ) {D : ℝ} (hD : 0 ≤ D) {d : ℕ}
    (hd : D < (d : ℝ)) : selbergOptLambda P D d = 0 := by
  rw [selbergOptLambda_apply, BoundingSieve.lambdaSquared_eq_sum_filter_product]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rcases Finset.mem_filter.mp hp with ⟨hp_prod, hlcm⟩
  rcases Finset.mem_product.mp hp_prod with ⟨hp1_mem, hp2_mem⟩
  have hp_pos : 0 < p.1 * p.2 :=
    mul_pos (Nat.pos_of_mem_divisors hp1_mem) (Nat.pos_of_mem_divisors hp2_mem)
  have hd_le_mul : (d : ℝ) ≤ (p.1 : ℝ) * (p.2 : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hp_pos (hlcm ▸ Nat.lcm_dvd_mul p.1 p.2)
  by_cases hp1 : Real.sqrt D < (p.1 : ℝ)
  · rw [selbergOptRho_of_gt hp1, zero_mul]
  · have hp2 : Real.sqrt D < (p.2 : ℝ) := by
      by_contra hp2_not
      have hmul_le := mul_le_mul (le_of_not_gt hp1) (le_of_not_gt hp2_not)
        (Nat.cast_nonneg p.2) (Real.sqrt_nonneg D)
      rw [Real.mul_self_sqrt hD] at hmul_le
      linarith
    rw [selbergOptRho_of_gt hp2, mul_zero]

/-- Divisor growth condition `SatisfiesDivisorBound D 3` for `selbergOptLambda P D` when $P$
is squarefree and $1 \le D$. -/
theorem selbergOptLambda_satisfiesDivisorBound_three {P : ℕ} (hP : Squarefree P) {D : ℝ}
    (hD : 1 ≤ D) : SatisfiesDivisorBound D 3 (selbergOptLambda P D) := by
  have hy : 1 ≤ Real.sqrt D := Real.one_le_sqrt.mpr hD
  have hrho1 : selbergOptRho P (Real.sqrt D) selbergTrialFPrime selbergTrialF 1 = 1 :=
    selbergOptRho_one_of_isMultiplicativeOnDivisors hP hy
      (isMultiplicativeOnDivisors_selbergTrialF P)
      (isMultiplicativeOnDivisors_selbergTrialFPrime P)
      fun _ hp ↦ ⟨one_lt_selbergTrialF_prime (Nat.prime_of_mem_primeFactors hp),
        selbergTrialFPrime_prime_eq_sub_one (Nat.prime_of_mem_primeFactors hp)⟩
  rw [selbergOptLambda_def]
  exact lambdaSquared_satisfiesDivisorBound_three D hrho1
    (abs_selbergOptRho_selbergTrialF_le_one hP hy)

/-! ### Pointwise Trial-Function Comparisons -/

/-- Pointwise comparison $\log p / f(p) \le 4 (\log p / p)$ for every prime $p$. -/
theorem log_div_selbergTrialF_le {p : ℕ} (hp : p.Prime) :
    Real.log (p : ℝ) / selbergTrialF p ≤ 4 * (Real.log (p : ℝ) / (p : ℝ)) := by
  rw [selbergTrialF_prime hp]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
  split_ifs with hlt
  · have hp_le : (p : ℝ) ≤ 6 := by exact_mod_cast (by omega : p ≤ 6)
    have hcoeff : (1 : ℝ) / (3 / 2 : ℝ) ≤ 4 / (p : ℝ) := by
      rw [one_div_div, div_le_div_iff₀ (by norm_num) hp_pos]; linarith
    calc Real.log (p : ℝ) / (3 / 2 : ℝ)
        = (1 / (3 / 2 : ℝ)) * Real.log (p : ℝ) := by ring
      _ ≤ (4 / (p : ℝ)) * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right hcoeff hlog_nn
      _ = 4 * (Real.log (p : ℝ) / (p : ℝ)) := by ring
  · have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
    exact le_of_eq (by field_simp)

private lemma tau_sq_div_totient_prime_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (tauK 2 p : ℝ) ^ 2 / (p.totient : ℝ) ≤ 1 / selbergTrialFPrime p := by
  rw [tauK_prime 2 hp, Nat.totient_prime hp, selbergTrialFPrime_prime hp]
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  split_ifs with hlt
  · rcases (show p = 3 ∨ p = 4 by omega) with rfl | rfl
    · norm_num
    · exact absurd hp (by decide)
  · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.le_of_not_lt hlt
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one,
      div_le_div_iff₀ (by linarith) (by linarith)]
    push_cast; linarith

/-- Pointwise comparison $\tau(d)^2 / \varphi(d) \le 2 / f'(d)$ for any squarefree
integer $d \ge 1$. -/
theorem tau_sq_div_totient_le_two_div_selbergTrialFPrime {d : ℕ} (hd : Squarefree d) :
    (tauK 2 d : ℝ) ^ 2 / (d.totient : ℝ) ≤ 2 / selbergTrialFPrime d := by
  have htau : (tauK 2 d : ℝ) ^ 2 = ∏ p ∈ d.primeFactors, (tauK 2 p : ℝ) ^ 2 := by
    rw [tauK_eq_pow_card_primeFactors_of_squarefree 2 hd,
      Finset.prod_congr rfl fun p hp ↦ by rw [tauK_prime 2 (Nat.prime_of_mem_primeFactors hp)],
      Finset.prod_const]
    push_cast; rw [← pow_mul, ← pow_mul, mul_comm]
  have htot : (d.totient : ℝ) = ∏ p ∈ d.primeFactors, (p.totient : ℝ) := by
    have hmult : Nat.IsMultiplicativeOnDivisors d (fun n ↦ (n.totient : ℝ)) :=
      ⟨by simp, fun _ _ _ _ hcop ↦ by dsimp only; exact_mod_cast Nat.totient_mul hcop⟩
    exact hmult.eq_prod_primeFactors hd dvd_rfl
  have hf' : selbergTrialFPrime d = ∏ p ∈ d.primeFactors, selbergTrialFPrime p :=
    (isMultiplicativeOnDivisors_selbergTrialFPrime d).eq_prod_primeFactors hd dvd_rfl
  rw [htau, htot, hf', ← Finset.prod_div_distrib, div_eq_mul_one_div 2, one_div,
    ← Finset.prod_inv_distrib]
  simp_rw [← one_div]
  by_cases h2 : 2 ∈ d.primeFactors
  · rw [← Finset.mul_prod_erase d.primeFactors _ h2,
      ← Finset.mul_prod_erase d.primeFactors _ h2]
    have h2_eq : (tauK 2 2 : ℝ) ^ 2 / ((2 : ℕ).totient : ℝ) =
        2 * (1 / selbergTrialFPrime 2) := by
      rw [tauK_prime 2 Nat.prime_two, Nat.totient_two, selbergTrialFPrime_prime Nat.prime_two]
      norm_num
    have hrest : ∏ p ∈ d.primeFactors.erase 2, (tauK 2 p : ℝ) ^ 2 / (p.totient : ℝ) ≤
        ∏ p ∈ d.primeFactors.erase 2, (1 / selbergTrialFPrime p) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦
        tau_sq_div_totient_prime_le
          (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2) (Finset.mem_erase.mp hp).1
    have h2_pos : 0 < selbergTrialFPrime 2 := selbergTrialFPrime_pos (by decide)
    calc ((tauK 2 2 : ℝ) ^ 2 / ((2 : ℕ).totient : ℝ)) *
            ∏ p ∈ d.primeFactors.erase 2, (tauK 2 p : ℝ) ^ 2 / (p.totient : ℝ)
        = (2 * (1 / selbergTrialFPrime 2)) *
            ∏ p ∈ d.primeFactors.erase 2, (tauK 2 p : ℝ) ^ 2 / (p.totient : ℝ) := by rw [h2_eq]
      _ ≤ (2 * (1 / selbergTrialFPrime 2)) *
            ∏ p ∈ d.primeFactors.erase 2, (1 / selbergTrialFPrime p) := by
          exact mul_le_mul_of_nonneg_left hrest (by positivity)
      _ = 2 * ((1 / selbergTrialFPrime 2) *
            ∏ p ∈ d.primeFactors.erase 2, (1 / selbergTrialFPrime p)) := by ring
  · have hprod : ∏ p ∈ d.primeFactors, (tauK 2 p : ℝ) ^ 2 / (p.totient : ℝ) ≤
        ∏ p ∈ d.primeFactors, (1 / selbergTrialFPrime p) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦
        tau_sq_div_totient_prime_le (Nat.prime_of_mem_primeFactors hp) (fun hpe ↦ h2 (hpe ▸ hp))
    have hprod_nn : 0 ≤ ∏ p ∈ d.primeFactors, (1 / selbergTrialFPrime p) :=
      Finset.prod_nonneg fun p hp ↦
        (div_pos one_pos (selbergTrialFPrime_pos (Nat.prime_of_mem_primeFactors hp).ne_zero)).le
    linarith

/-- Exponential upper bound $1 + 1 / f'(p) \le \exp(4 / p + 80 / p^2)$ for primes $p \ge 5$. -/
theorem one_add_inv_selbergTrialFPrime_le_exp {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    1 + 1 / selbergTrialFPrime p ≤ Real.exp (4 / (p : ℝ) + 80 / (p : ℝ) ^ 2) := by
  rw [selbergTrialFPrime_prime hp, ite_eq_right_iff.mpr (by omega)]
  have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hinv_le : 1 / ((p : ℝ) / 4 - 1) ≤ 4 / (p : ℝ) + 80 / (p : ℝ) ^ 2 := by
    rw [show 4 / (p : ℝ) + 80 / (p : ℝ) ^ 2 = (4 * (p : ℝ) + 80) / (p : ℝ) ^ 2 by field_simp,
      div_le_div_iff₀ (by linarith) (sq_pos_of_pos hp0)]
    nlinarith [sq_nonneg ((p : ℝ) - 5)]
  linarith [Real.add_one_le_exp (4 / (p : ℝ) + 80 / (p : ℝ) ^ 2)]

/-! ### Truncated Selberg Denominator Lower Bound -/

private lemma sum_Ico_inv_sub_eq :
    ∀ N : ℕ, 1 ≤ N →
      (∑ n ∈ Finset.Ico 2 (N + 1), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ))) = 1 - 1 / (N : ℝ) := by
  refine Nat.le_induction (by simp) fun N hN ih ↦ ?_
  rw [Finset.sum_Ico_succ_top (by omega), ih]; push_cast; ring

private lemma sum_one_div_sq_le_one {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p) :
    (∑ p ∈ S, (1 / (p : ℝ) ^ 2)) ≤ 1 := by
  let N : ℕ := max 2 (S.sup id)
  have hsub : S ⊆ Finset.Ico 2 (N + 1) := fun p hp ↦
    Finset.mem_Ico.mpr
      ⟨hS p hp, Nat.lt_succ_of_le ((Finset.le_sup (f := id) hp).trans (le_max_right _ _))⟩
  have hle : (∑ p ∈ S, (1 / (p : ℝ) ^ 2)) ≤
      ∑ n ∈ Finset.Ico 2 (N + 1), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (Finset.sum_le_sum fun n hn ↦ ?_)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    rw [div_sub_div _ _ hn1.ne' hn0.ne', one_mul, mul_one,
      show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring]
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos hn1 hn0) (by nlinarith)
  rw [sum_Ico_inv_sub_eq N (by omega)] at hle
  linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]

private theorem inv_one_sub_selbergTrialF_eq {p : ℕ} (hp : p.Prime) :
    (1 - 1 / selbergTrialF p)⁻¹ = 1 + 1 / selbergTrialFPrime p := by
  have hf1 : 1 < selbergTrialF p := one_lt_selbergTrialF_prime hp
  have hf' : selbergTrialFPrime p = selbergTrialF p - 1 := selbergTrialFPrime_prime_eq_sub_one hp
  have h0 : selbergTrialF p ≠ 0 := by linarith
  have h1 : selbergTrialFPrime p ≠ 0 := by linarith
  rw [hf']; field_simp; ring

private theorem sum_divisors_inv_selbergTrialFPrime_eq_prod {Q : ℕ} (hQ : Squarefree Q) :
    ∑ δ ∈ Q.divisors, 1 / selbergTrialFPrime δ =
      ∏ p ∈ Q.primeFactors, (1 - 1 / selbergTrialF p)⁻¹ := by
  rw [sum_divisors_inv_eq_prod_of_isMultiplicativeOnDivisors hQ
    (isMultiplicativeOnDivisors_selbergTrialFPrime Q)]
  exact Finset.prod_congr rfl fun p hp ↦
    (inv_one_sub_selbergTrialF_eq (Nat.prime_of_mem_primeFactors hp)).symm

private theorem prod_inv_one_sub_selbergTrialF_le_of_five_le {S : Finset ℕ} {w z : ℝ}
    (hw : 2 ≤ w) (hwz : w ≤ z)
    (hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ w ≤ (p : ℝ) ∧ (p : ℝ) ≤ z) :
    (∏ p ∈ S, (1 - 1 / selbergTrialF p)⁻¹) ≤
      Real.exp (4 * (Real.log (Real.log z / Real.log w) + 30 / Real.log 2 + 1 / 2) + 80) := by
  have hS_sub : S ⊆ (Finset.Icc 1 ⌊z⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ w ≤ (p : ℝ)) :=
    fun p hp ↦ by
      rcases hS p hp with ⟨hpp, _, hwp, hpz⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, Nat.le_floor hpz⟩, hpp, hwp⟩
  have hsum1 : ∑ p ∈ S, (1 / (p : ℝ)) ≤
      Real.log (Real.log z / Real.log w) + 30 / Real.log 2 + 1 / 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ by positivity).trans
      (Nat.sum_inv_primes_filter_le_of_meisselMertens hw hwz)
  have hsum2 : ∑ p ∈ S, (1 / (p : ℝ) ^ 2) ≤ 1 :=
    sum_one_div_sq_le_one fun p hp ↦ (hS p hp).1.two_le
  calc ∏ p ∈ S, (1 - 1 / selbergTrialF p)⁻¹
      ≤ ∏ p ∈ S, Real.exp (4 / (p : ℝ) + 80 / (p : ℝ) ^ 2) := by
        refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
        · have hpp := (hS p hp).1
          rw [inv_one_sub_selbergTrialF_eq hpp]
          have := selbergTrialFPrime_pos hpp.ne_zero; positivity
        · rcases hS p hp with ⟨hpp, hp5, _, _⟩
          rw [inv_one_sub_selbergTrialF_eq hpp]
          exact one_add_inv_selbergTrialFPrime_le_exp hpp hp5
    _ = Real.exp (∑ p ∈ S, (4 / (p : ℝ) + 80 / (p : ℝ) ^ 2)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (4 * (Real.log (Real.log z / Real.log w) + 30 / Real.log 2 + 1 / 2) + 80) := by
        refine Real.exp_le_exp.mpr ?_
        have hrew : ∑ p ∈ S, (4 / (p : ℝ) + 80 / (p : ℝ) ^ 2) =
            4 * (∑ p ∈ S, (1 / (p : ℝ))) + 80 * (∑ p ∈ S, (1 / (p : ℝ) ^ 2)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ ↦ by ring)
            (Finset.sum_congr rfl fun p _ ↦ by ring)
        rw [hrew]; linarith

private theorem sum_divisors_log_div_selbergTrialFPrime {Q : ℕ} (hQ : Squarefree Q) :
    ∑ δ ∈ Q.divisors, Real.log (δ : ℝ) / selbergTrialFPrime δ =
      (∑ δ ∈ Q.divisors, 1 / selbergTrialFPrime δ) *
        ∑ p ∈ Q.primeFactors, Real.log (p : ℝ) / selbergTrialF p := by
  have hlog_div : ∀ δ ∈ Q.divisors,
      Real.log (δ : ℝ) = ∑ p ∈ Q.primeFactors, if p ∣ δ then Real.log (p : ℝ) else 0 := by
    intro δ hδ
    have hδQ := Nat.dvd_of_mem_divisors hδ
    have hδ_sq := hQ.squarefree_of_dvd hδQ
    have hprod : (δ : ℝ) = ∏ p ∈ δ.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hδ_sq]
    rw [hprod, Real.log_prod fun p hp ↦ by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero]
    have hsub : δ.primeFactors = Q.primeFactors.filter (· ∣ δ) := by
      ext p
      simp only [Nat.mem_primeFactors, Finset.mem_filter, ne_eq, hδ_sq.ne_zero, hQ.ne_zero,
        not_false_eq_true, and_true]
      exact ⟨fun ⟨hp, hpδ⟩ ↦ ⟨⟨hp, hpδ.trans hδQ⟩, hpδ⟩, fun ⟨⟨hp, _⟩, hpδ⟩ ↦ ⟨hp, hpδ⟩⟩
    rw [hsub, Finset.sum_filter]
  have hrewrite :
      ∑ δ ∈ Q.divisors, Real.log (δ : ℝ) / selbergTrialFPrime δ =
        ∑ p ∈ Q.primeFactors, Real.log (p : ℝ) *
          ∑ δ ∈ Q.divisors with p ∣ δ, 1 / selbergTrialFPrime δ := by
    calc ∑ δ ∈ Q.divisors, Real.log (δ : ℝ) / selbergTrialFPrime δ
        = ∑ δ ∈ Q.divisors, ∑ p ∈ Q.primeFactors,
            (if p ∣ δ then Real.log (p : ℝ) / selbergTrialFPrime δ else 0) := by
          refine Finset.sum_congr rfl fun δ hδ ↦ ?_
          rw [hlog_div δ hδ, Finset.sum_div]
          exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
      _ = ∑ p ∈ Q.primeFactors, ∑ δ ∈ Q.divisors,
            (if p ∣ δ then Real.log (p : ℝ) / selbergTrialFPrime δ else 0) := Finset.sum_comm
      _ = ∑ p ∈ Q.primeFactors, Real.log (p : ℝ) *
            ∑ δ ∈ Q.divisors with p ∣ δ, 1 / selbergTrialFPrime δ := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun δ _ ↦ by split_ifs <;> ring
  have hinner : ∀ p ∈ Q.primeFactors,
      (∑ δ ∈ Q.divisors with p ∣ δ, 1 / selbergTrialFPrime δ) =
        (1 / selbergTrialF p) * ∑ δ ∈ Q.divisors, 1 / selbergTrialFPrime δ := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpQ := Nat.dvd_of_mem_primeFactors hp
    let R := Q / p
    have hpR : p * R = Q := Nat.mul_div_cancel' hpQ
    have hR_sq : Squarefree R := hQ.squarefree_of_dvd (Nat.div_dvd_of_dvd hpQ)
    have hcop : p.Coprime R := (Nat.squarefree_mul_iff.mp (hpR.symm ▸ hQ)).1
    have hdiv_eq : Q.divisors.filter (p ∣ ·) = R.divisors.image (p * ·) := by
      ext δ
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, ne_eq, hQ.ne_zero,
        hR_sq.ne_zero, not_false_eq_true, and_true]
      exact ⟨fun ⟨hδQ, hpδ⟩ ↦ ⟨δ / p, (mul_dvd_mul_iff_left hpp.ne_zero).mp
        (by rwa [Nat.mul_div_cancel' hpδ, hpR]), Nat.mul_div_cancel' hpδ⟩,
        fun ⟨r, hrR, h⟩ ↦ ⟨h ▸ hpR ▸ mul_dvd_mul_left p hrR, h ▸ dvd_mul_right p r⟩⟩
    have hpart : (∑ δ ∈ Q.divisors with p ∣ δ, 1 / selbergTrialFPrime δ) =
        (1 / selbergTrialFPrime p) * ∑ r ∈ R.divisors, 1 / selbergTrialFPrime r := by
      rw [hdiv_eq, Finset.sum_image (fun a _ b _ hab ↦ mul_left_cancel₀ hpp.ne_zero hab),
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun r hr ↦ by
        rw [selbergTrialFPrime_mul_of_coprime
          (hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hr)), one_div_mul_one_div]
    have hp_not_R : p ∉ R.primeFactors := fun h ↦
      Finset.disjoint_left.mp hcop.disjoint_primeFactors
        (Nat.mem_primeFactors.mpr ⟨hpp, dvd_rfl, hpp.ne_zero⟩) h
    have hpf_Q : Q.primeFactors = insert p R.primeFactors := by
      conv_lhs => rw [← hpR]
      rw [hcop.primeFactors_mul, hpp.primeFactors, Finset.singleton_union]
    have hSQ : ∑ δ ∈ Q.divisors, 1 / selbergTrialFPrime δ =
        (1 + 1 / selbergTrialFPrime p) * ∑ r ∈ R.divisors, 1 / selbergTrialFPrime r := by
      rw [sum_divisors_inv_selbergTrialFPrime_eq_prod hQ,
        sum_divisors_inv_selbergTrialFPrime_eq_prod hR_sq, hpf_Q, Finset.prod_insert hp_not_R,
        inv_one_sub_selbergTrialF_eq hpp]
    have hf1 := one_lt_selbergTrialF_prime hpp
    have hf' := selbergTrialFPrime_prime_eq_sub_one hpp
    have hf0 : selbergTrialF p ≠ 0 := by linarith
    have hf'0 : selbergTrialFPrime p ≠ 0 := by linarith
    rw [hpart, hSQ, hf']; field_simp; ring
  rw [hrewrite, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p hp ↦ by rw [hinner p hp]; ring

private theorem prod_inv_one_sub_selbergTrialF_le_of_lt_exp_600 {P : ℕ}
    {D : ℝ} (hD_lt : D < Real.exp 600) (hpD : ∀ p ∈ P.primeFactors, (p : ℝ) < D) :
    (∏ p ∈ P.primeFactors, (1 - 1 / selbergTrialF p)⁻¹) ≤
      9 * Real.exp (4 * (Real.log (600 / Real.log 2) + 30 / Real.log 2 + 1 / 2) + 80) := by
  let A := P.primeFactors.filter (fun p ↦ p < 5)
  let B := P.primeFactors.filter (fun p ↦ ¬ p < 5)
  have hA_le : (∏ p ∈ A, (1 - 1 / selbergTrialF p)⁻¹) ≤ 9 := by
    have hA_sub : A ⊆ ({2, 3} : Finset ℕ) := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpP, hplt5⟩
      have hpp := Nat.prime_of_mem_primeFactors hpP
      have hp2 := hpp.two_le
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases (show p = 2 ∨ p = 3 ∨ p = 4 by omega) with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hpp (by decide)
    have hA_val : ∀ p ∈ A, (1 - 1 / selbergTrialF p)⁻¹ = 3 := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpP, hplt5⟩
      rw [inv_one_sub_selbergTrialF_eq (Nat.prime_of_mem_primeFactors hpP),
        selbergTrialFPrime_prime (Nat.prime_of_mem_primeFactors hpP)]
      simp only [hplt5, ↓reduceIte]; norm_num
    rw [Finset.prod_congr rfl hA_val, Finset.prod_const]
    have hcard := (Finset.card_le_card hA_sub).trans (by decide : ({2, 3} : Finset ℕ).card ≤ 2)
    calc (3 : ℝ) ^ A.card ≤ (3 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hcard
      _ = 9 := by norm_num
  have hB_le : (∏ p ∈ B, (1 - 1 / selbergTrialF p)⁻¹) ≤
      Real.exp (4 * (Real.log (600 / Real.log 2) + 30 / Real.log 2 + 1 / 2) + 80) := by
    have hM := prod_inv_one_sub_selbergTrialF_le_of_five_le (S := B) (w := 2) (z := Real.exp 600)
      le_rfl (by linarith [Real.add_one_le_exp (600 : ℝ)]) fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hpP, hnot5⟩
        have hpp := Nat.prime_of_mem_primeFactors hpP
        exact ⟨hpp, Nat.le_of_not_lt hnot5, by exact_mod_cast hpp.two_le,
          ((hpD p hpP).trans hD_lt).le⟩
    rwa [Real.log_exp] at hM
  have hB_nn : 0 ≤ ∏ p ∈ B, (1 - 1 / selbergTrialF p)⁻¹ :=
    Finset.prod_nonneg fun p hp ↦ by
      have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      rw [inv_one_sub_selbergTrialF_eq hpp]
      have := selbergTrialFPrime_pos hpp.ne_zero; positivity
  rw [← Finset.prod_filter_mul_prod_filter_not P.primeFactors (fun p ↦ p < 5)
    (fun p ↦ (1 - 1 / selbergTrialF p)⁻¹)]
  exact mul_le_mul hA_le hB_le hB_nn (by norm_num)

private theorem mul_prod_le_sum_filter_inv_selbergTrialFPrime_of_exp_600_le {P : ℕ}
    (hP : Squarefree P) {D : ℝ} (hD : Real.exp 600 ≤ D)
    (hpD : ∀ p ∈ P.primeFactors, (p : ℝ) < D) :
    (10 * Real.exp (4 * (Real.log 10 + 30 / Real.log 2 + 1 / 2) + 80))⁻¹ *
        (∏ p ∈ P.primeFactors, (1 - 1 / selbergTrialF p)⁻¹) ≤
      ∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ Real.sqrt D),
        1 / selbergTrialFPrime δ := by
  let w : ℝ := D ^ (1 / 10 : ℝ)
  have hD_pos : 0 < D := lt_of_lt_of_le (Real.exp_pos 600) hD
  have hw_ge_exp60 : Real.exp 60 ≤ w := by
    have hpow : (Real.exp 600) ^ (1 / 10 : ℝ) = Real.exp 60 := by
      rw [Real.rpow_def_of_pos (Real.exp_pos 600), Real.log_exp]; norm_num
    rw [← hpow]
    exact Real.rpow_le_rpow (Real.exp_pos 600).le hD (by norm_num)
  have hw61 : (61 : ℝ) ≤ w := le_trans (by linarith [Real.add_one_le_exp (60 : ℝ)]) hw_ge_exp60
  have hw2 : (2 : ℝ) ≤ w := by linarith
  have hwD : w ≤ D := by
    calc D ^ (1 / 10 : ℝ) ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
          (by linarith [Real.add_one_le_exp (600 : ℝ)]) (by norm_num)
      _ = D := Real.rpow_one D
  have hlogD_ge : 600 ≤ Real.log D := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 600) hD
  have hlogD_pos : 0 < Real.log D := by linarith
  have hlogw_eq : Real.log w = (1 / 10 : ℝ) * Real.log D := by
    dsimp only [w]; rw [Real.log_rpow hD_pos, mul_comm]
  let P1 : ℕ := ∏ p ∈ P.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ w), p
  let P2 : ℕ := ∏ p ∈ P.primeFactors.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ w), p
  have hP1P2 : P1 * P2 = P := by
    dsimp only [P1, P2]
    rw [Finset.prod_filter_mul_prod_filter_not, Nat.prod_primeFactors_of_squarefree hP]
  have hcop12 : P1.Coprime P2 := (Nat.squarefree_mul_iff.mp (hP1P2.symm ▸ hP)).1
  have hP1_sq : Squarefree P1 := (Nat.squarefree_mul_iff.mp (hP1P2.symm ▸ hP)).2.1
  have hP1_pf : P1.primeFactors = P.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ w) :=
    Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hP2_pf : P2.primeFactors = P.primeFactors.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ w) :=
    Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  let S1 : ℝ := ∑ δ ∈ P1.divisors, 1 / selbergTrialFPrime δ
  have hS1_eq : S1 = ∏ p ∈ P1.primeFactors, (1 - 1 / selbergTrialF p)⁻¹ :=
    sum_divisors_inv_selbergTrialFPrime_eq_prod hP1_sq
  have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun δ hδ ↦
    (div_pos one_pos (selbergTrialFPrime_pos (Nat.pos_of_mem_divisors hδ).ne')).le
  have hP2_le : (∏ p ∈ P2.primeFactors, (1 - 1 / selbergTrialF p)⁻¹) ≤
      Real.exp (4 * (Real.log 10 + 30 / Real.log 2 + 1 / 2) + 80) := by
    have hM := prod_inv_one_sub_selbergTrialF_le_of_five_le (S := P2.primeFactors) hw2 hwD
      fun p hp ↦ by
        rw [hP2_pf] at hp
        rcases Finset.mem_filter.mp hp with ⟨hpP, hp_gt⟩
        have hpgt : w < (p : ℝ) := lt_of_not_ge hp_gt
        have hp5R : (5 : ℝ) ≤ (p : ℝ) := by linarith
        exact ⟨Nat.prime_of_mem_primeFactors hpP, by exact_mod_cast hp5R, hpgt.le,
          (hpD p hpP).le⟩
    have hratio : Real.log D / Real.log w = 10 := by rw [hlogw_eq]; field_simp
    rwa [hratio] at hM
  have hP1_sub : P1.primeFactors ⊆ Nat.primesLE ⌊w⌋₊ := fun p hp ↦ by
    rw [hP1_pf] at hp
    rcases Finset.mem_filter.mp hp with ⟨hpP, hpw⟩
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hpw, Nat.prime_of_mem_primeFactors hpP⟩
  have hsum1_log_le :
      ∑ δ ∈ P1.divisors, Real.log (δ : ℝ) / selbergTrialFPrime δ ≤
        (9 / 20 : ℝ) * Real.log D * S1 := by
    have hsum1_logp :
        ∑ p ∈ P1.primeFactors, Real.log (p : ℝ) / selbergTrialF p ≤ 4 * (Real.log w + 7) := by
      calc ∑ p ∈ P1.primeFactors, Real.log (p : ℝ) / selbergTrialF p
          ≤ ∑ p ∈ P1.primeFactors, 4 * (Real.log (p : ℝ) / (p : ℝ)) :=
            Finset.sum_le_sum fun p hp ↦
              log_div_selbergTrialF_le (Nat.prime_of_mem_primeFactors hp)
        _ = 4 * ∑ p ∈ P1.primeFactors, Real.log (p : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * ∑ p ∈ Nat.primesLE ⌊w⌋₊, Real.log (p : ℝ) / (p : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hP1_sub fun p _ _ ↦
              div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)) (by norm_num)
        _ ≤ 4 * (Real.log w + 7) := by
            linarith [(abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hw2)).2]
    rw [sum_divisors_log_div_selbergTrialFPrime hP1_sq]
    have hcoeff : 4 * (Real.log w + 7) ≤ (9 / 20 : ℝ) * Real.log D := by
      rw [hlogw_eq]; linarith
    calc S1 * ∑ p ∈ P1.primeFactors, Real.log (p : ℝ) / selbergTrialF p
        ≤ S1 * (4 * (Real.log w + 7)) := mul_le_mul_of_nonneg_left hsum1_logp hS1_nn
      _ ≤ S1 * ((9 / 20 : ℝ) * Real.log D) := mul_le_mul_of_nonneg_left hcoeff hS1_nn
      _ = (9 / 20 : ℝ) * Real.log D * S1 := by ring
  let A_le := P1.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ Real.sqrt D)
  let A_gt := P1.divisors.filter (fun δ : ℕ ↦ ¬ (δ : ℝ) ≤ Real.sqrt D)
  have hS1_split :
      S1 = (∑ δ ∈ A_le, 1 / selbergTrialFPrime δ) + ∑ δ ∈ A_gt, 1 / selbergTrialFPrime δ :=
    (Finset.sum_filter_add_sum_filter_not P1.divisors
      (fun δ : ℕ ↦ (δ : ℝ) ≤ Real.sqrt D) (fun δ ↦ 1 / selbergTrialFPrime δ)).symm
  have hmarkov : ((1 / 2 : ℝ) * Real.log D) * ∑ δ ∈ A_gt, 1 / selbergTrialFPrime δ ≤
      ∑ δ ∈ P1.divisors, Real.log (δ : ℝ) / selbergTrialFPrime δ := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun δ hδ ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun δ hδ _ ↦
        div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.pos_of_mem_divisors hδ))
          (selbergTrialFPrime_pos (Nat.pos_of_mem_divisors hδ).ne').le)
    rcases Finset.mem_filter.mp hδ with ⟨hδP1, hδgt⟩
    have hlog_sqrt := Real.log_le_log (Real.sqrt_pos.mpr hD_pos) (lt_of_not_ge hδgt).le
    rw [Real.log_sqrt hD_pos.le] at hlog_sqrt
    have hf'_pos := selbergTrialFPrime_pos (Nat.pos_of_mem_divisors hδP1).ne'
    calc ((1 / 2 : ℝ) * Real.log D) * (1 / selbergTrialFPrime δ)
        = (Real.log D / 2) * (1 / selbergTrialFPrime δ) := by ring
      _ ≤ Real.log (δ : ℝ) * (1 / selbergTrialFPrime δ) :=
          mul_le_mul_of_nonneg_right hlog_sqrt (div_pos one_pos hf'_pos).le
      _ = Real.log (δ : ℝ) / selbergTrialFPrime δ := by ring
  have hAgt_le : ∑ δ ∈ A_gt, 1 / selbergTrialFPrime δ ≤ (9 / 10 : ℝ) * S1 := by
    have h1 := hmarkov.trans hsum1_log_le
    rw [show (9 / 20 : ℝ) * Real.log D * S1 = ((1 / 2 : ℝ) * Real.log D) * ((9 / 10 : ℝ) * S1)
      by ring] at h1
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hAle_ge : (1 / 10 : ℝ) * S1 ≤ ∑ δ ∈ A_le, 1 / selbergTrialFPrime δ := by linarith
  have hAle_le_T : (1 / 10 : ℝ) * S1 ≤
      ∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ Real.sqrt D),
        1 / selbergTrialFPrime δ := by
    refine hAle_ge.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun δ hδ _ ↦
      (div_pos one_pos (selbergTrialFPrime_pos
        (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hδ).1).ne')).le)
    intro δ hδ
    rcases Finset.mem_filter.mp hδ with ⟨hδP1, hδsqrt⟩
    exact Finset.mem_filter.mpr
      ⟨Nat.divisors_subset_of_dvd hP.ne_zero (hP1P2 ▸ dvd_mul_right P1 P2) hδP1, hδsqrt⟩
  let C2 : ℝ := Real.exp (4 * (Real.log 10 + 30 / Real.log 2 + 1 / 2) + 80)
  have hfull : (∏ p ∈ P.primeFactors, (1 - 1 / selbergTrialF p)⁻¹) ≤
      (10 * C2) * ∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ Real.sqrt D),
        1 / selbergTrialFPrime δ := by
    calc ∏ p ∈ P.primeFactors, (1 - 1 / selbergTrialF p)⁻¹
        = S1 * ∏ p ∈ P2.primeFactors, (1 - 1 / selbergTrialF p)⁻¹ := by
          rw [← hP1P2, hcop12.primeFactors_mul, Finset.prod_union hcop12.disjoint_primeFactors,
            hS1_eq]
      _ ≤ S1 * C2 := mul_le_mul_of_nonneg_left hP2_le hS1_nn
      _ = C2 * (10 * ((1 / 10 : ℝ) * S1)) := by ring
      _ ≤ C2 * (10 * ∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ Real.sqrt D),
            1 / selbergTrialFPrime δ) := by gcongr
      _ = (10 * C2) * ∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ Real.sqrt D),
            1 / selbergTrialFPrime δ := by ring
  calc (10 * C2)⁻¹ * (∏ p ∈ P.primeFactors, (1 - 1 / selbergTrialF p)⁻¹)
      ≤ (10 * C2)⁻¹ * ((10 * C2) * ∑ δ ∈ P.divisors.filter
          (fun δ : ℕ ↦ (δ : ℝ) ≤ Real.sqrt D), 1 / selbergTrialFPrime δ) :=
        mul_le_mul_of_nonneg_left hfull (inv_nonneg.mpr (by positivity))
    _ = ∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ Real.sqrt D),
          1 / selbergTrialFPrime δ := by
        rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Truncated Selberg denominator lower bound: uniformly for $2 \le z \le D$ and any set of
primes `Pset`,
$\sum_{\delta \mid P(z),\, \delta \le \sqrt{D}} 1 / f'(\delta) \gg
\prod_{p \mid P(z)} (1 - 1 / f(p))^{-1}$. -/
theorem exists_pos_mul_prod_le_sum_filter_inv_selbergTrialFPrime :
    ∃ c : ℝ, 0 < c ∧ ∀ (Pset : Set ℕ) (z D : ℝ), 2 ≤ z → z ≤ D →
      c * (∏ p ∈ (sieveProd Pset z).primeFactors, (1 - 1 / selbergTrialF p)⁻¹) ≤
        ∑ δ ∈ (sieveProd Pset z).divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ Real.sqrt D),
          1 / selbergTrialFPrime δ := by
  let c1 : ℝ := (9 * Real.exp (4 * (Real.log (600 / Real.log 2) + 30 / Real.log 2 + 1 / 2) +
    80))⁻¹
  let c2 : ℝ := (10 * Real.exp (4 * (Real.log 10 + 30 / Real.log 2 + 1 / 2) + 80))⁻¹
  have hc1_pos : 0 < c1 := inv_pos.mpr (mul_pos (by norm_num) (Real.exp_pos _))
  have hc2_pos : 0 < c2 := inv_pos.mpr (mul_pos (by norm_num) (Real.exp_pos _))
  refine ⟨min c1 c2, lt_min hc1_pos hc2_pos, fun Pset z D hz hzD ↦ ?_⟩
  let P := sieveProd Pset z
  have hP_sq : Squarefree P := squarefree_sieveProd Pset z
  have hpD : ∀ p ∈ P.primeFactors, (p : ℝ) < D := fun p hp ↦
    (lt_of_mem_primeFactors_sieveProd hp).trans_le hzD
  have hprod_nn : 0 ≤ ∏ p ∈ P.primeFactors, (1 - 1 / selbergTrialF p)⁻¹ :=
    Finset.prod_nonneg fun p hp ↦ by
      have hpp := Nat.prime_of_mem_primeFactors hp
      rw [inv_one_sub_selbergTrialF_eq hpp]
      have := selbergTrialFPrime_pos hpp.ne_zero; positivity
  by_cases hD600 : D < Real.exp 600
  · have hD1 : 1 ≤ D := by linarith
    have hT_ge :=
      one_le_sum_filter_inv_selbergTrialFPrime hP_sq.ne_zero (Real.one_le_sqrt.mpr hD1)
    have hS_le : ∏ p ∈ P.primeFactors, (1 - 1 / selbergTrialF p)⁻¹ ≤ c1⁻¹ := by
      simpa [c1] using prod_inv_one_sub_selbergTrialF_le_of_lt_exp_600 hD600 hpD
    calc min c1 c2 * (∏ p ∈ P.primeFactors, (1 - 1 / selbergTrialF p)⁻¹)
        ≤ c1 * (∏ p ∈ P.primeFactors, (1 - 1 / selbergTrialF p)⁻¹) :=
          mul_le_mul_of_nonneg_right (min_le_left c1 c2) hprod_nn
      _ ≤ c1 * c1⁻¹ := mul_le_mul_of_nonneg_left hS_le hc1_pos.le
      _ = 1 := mul_inv_cancel₀ hc1_pos.ne'
      _ ≤ ∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ Real.sqrt D),
            1 / selbergTrialFPrime δ := hT_ge
  · calc min c1 c2 * (∏ p ∈ P.primeFactors, (1 - 1 / selbergTrialF p)⁻¹)
        ≤ c2 * (∏ p ∈ P.primeFactors, (1 - 1 / selbergTrialF p)⁻¹) :=
          mul_le_mul_of_nonneg_right (min_le_right c1 c2) hprod_nn
      _ ≤ ∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ Real.sqrt D),
            1 / selbergTrialFPrime δ :=
          mul_prod_le_sum_filter_inv_selbergTrialFPrime_of_exp_600_le
            hP_sq (le_of_not_gt hD600) hpD

/-! ### Selberg's $\Lambda^2$ Estimate and Proposition `(2.2)` -/

/-- Uniform Selberg $\Lambda^2$ weighted divisor-sum estimate: for $2 \le z \le D$,
$\sum_{\delta \mid P(z)} \tau(\delta)^2 \theta_\delta(\Lambda^2) / \varphi(\delta) = O(1)$. -/
theorem exists_sum_tau_sq_mul_divisorTheta_div_totient_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (Pset : Set ℕ) (z D : ℝ), 2 ≤ z → z ≤ D →
      ∑ δ ∈ (sieveProd Pset z).divisors,
        (tauK 2 δ : ℝ) ^ 2 *
          divisorTheta (selbergOptLambda (sieveProd Pset z) D) δ / (δ.totient : ℝ) ≤ C := by
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_pos_mul_prod_le_sum_filter_inv_selbergTrialFPrime
  refine ⟨2 * c⁻¹, mul_pos (by norm_num) (inv_pos.mpr hc_pos), fun Pset z D hz hzD ↦ ?_⟩
  let P := sieveProd Pset z
  have hP_sq : Squarefree P := squarefree_sieveProd Pset z
  have hy : 1 ≤ Real.sqrt D := Real.one_le_sqrt.mpr (by linarith)
  have hstep1 :
      ∑ δ ∈ P.divisors,
          (tauK 2 δ : ℝ) ^ 2 * divisorTheta (selbergOptLambda P D) δ / (δ.totient : ℝ) ≤
        2 * ∑ δ ∈ P.divisors, divisorTheta (selbergOptLambda P D) δ / selbergTrialFPrime δ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun δ hδ ↦ ?_
    have htheta_nn : 0 ≤ divisorTheta (selbergOptLambda P D) δ := by
      rw [selbergOptLambda_def]; exact divisorTheta_lambdaSquared_nonneg _ δ
    have hpw := mul_le_mul_of_nonneg_right
      (tau_sq_div_totient_le_two_div_selbergTrialFPrime
        (hP_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hδ))) htheta_nn
    calc (tauK 2 δ : ℝ) ^ 2 * divisorTheta (selbergOptLambda P D) δ / (δ.totient : ℝ)
        = ((tauK 2 δ : ℝ) ^ 2 / (δ.totient : ℝ)) * divisorTheta (selbergOptLambda P D) δ := by
          ring
      _ ≤ (2 / selbergTrialFPrime δ) * divisorTheta (selbergOptLambda P D) δ := hpw
      _ = 2 * (divisorTheta (selbergOptLambda P D) δ / selbergTrialFPrime δ) := by ring
  have hid213 := selberg_lambdaSquared_quadForm_eq_prod_mul_sum_divisorTheta hP_sq
    (selbergOptRho P (Real.sqrt D) selbergTrialFPrime selbergTrialF)
    selbergTrialF selbergTrialFPrime (isMultiplicativeOnDivisors_selbergTrialF P)
    (isMultiplicativeOnDivisors_selbergTrialFPrime P)
    fun _ hp ↦ ⟨one_lt_selbergTrialF_prime (Nat.prime_of_mem_primeFactors hp),
      selbergTrialFPrime_prime_eq_sub_one (Nat.prime_of_mem_primeFactors hp)⟩
  have hid29 := sum_mul_sq_selbergOptRho_selbergTrialF_eq_inv hP_sq hy
  let S := ∏ p ∈ P.primeFactors, (1 - 1 / selbergTrialF p)⁻¹
  let T := ∑ δ ∈ P.divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ Real.sqrt D),
    1 / selbergTrialFPrime δ
  have hprod_pos : 0 < ∏ p ∈ P.primeFactors, (1 - 1 / selbergTrialF p) :=
    Finset.prod_pos fun p hp ↦ by
      have hfp := one_lt_selbergTrialF_prime (Nat.prime_of_mem_primeFactors hp)
      rw [sub_pos, div_lt_one (by linarith)]; exact hfp
  have hsum_eq :
      ∑ δ ∈ P.divisors, divisorTheta (selbergOptLambda P D) δ / selbergTrialFPrime δ =
        S * T⁻¹ := by
    rw [selbergOptLambda_def]
    have heq : (∏ p ∈ P.primeFactors, (1 - 1 / selbergTrialF p)) *
        ∑ δ ∈ P.divisors, divisorTheta (BoundingSieve.lambdaSquared
          (selbergOptRho P (Real.sqrt D) selbergTrialFPrime selbergTrialF)) δ /
            selbergTrialFPrime δ = T⁻¹ := by
      rw [← hid213, hid29]
    have hS_eq : S = (∏ p ∈ P.primeFactors, (1 - 1 / selbergTrialF p))⁻¹ := by
      dsimp only [S]; rw [Finset.prod_inv_distrib]
    rw [hS_eq, ← heq, ← mul_assoc, inv_mul_cancel₀ hprod_pos.ne', one_mul]
  have hS_pos : 0 < S := Finset.prod_pos fun p hp ↦ by
    have hfp := one_lt_selbergTrialF_prime (Nat.prime_of_mem_primeFactors hp)
    exact inv_pos.mpr (sub_pos.mpr ((div_lt_one (by linarith)).mpr hfp))
  have hT_pos : 0 < T := lt_of_lt_of_le (mul_pos hc_pos hS_pos) (hc_bound Pset z D hz hzD)
  have hST_le : S * T⁻¹ ≤ c⁻¹ := by
    have hle := hc_bound Pset z D hz hzD
    change c * S ≤ T at hle
    rw [← div_eq_mul_inv, div_le_iff₀ hT_pos]
    calc S = c⁻¹ * (c * S) := by rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
      _ ≤ c⁻¹ * T := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hc_pos).le
  calc ∑ δ ∈ P.divisors,
          (tauK 2 δ : ℝ) ^ 2 * divisorTheta (selbergOptLambda P D) δ / (δ.totient : ℝ)
      ≤ 2 * ∑ δ ∈ P.divisors, divisorTheta (selbergOptLambda P D) δ / selbergTrialFPrime δ :=
        hstep1
    _ = 2 * (S * T⁻¹) := by rw [hsum_eq]
    _ ≤ 2 * c⁻¹ := mul_le_mul_of_nonneg_left hST_le (by norm_num)

/-- Uniform quadratic totient-sum bound for Selberg $\Lambda^2$ weights when $2 \le z \le D$:
$U(\Lambda^2) \ll \prod_{p \in \mathcal{P},\, p < z} (1 - 1 / p)$. -/
theorem exists_sieveQuadraticU_selbergOptLambda_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (Pset : Set ℕ) (z D : ℝ), 2 ≤ z → z ≤ D →
      sieveQuadraticU (sieveProd Pset z) (selbergOptLambda (sieveProd Pset z) D) ≤
        C * ∏ p ∈ sievePrimes Pset z, (1 - 1 / (p : ℝ)) := by
  obtain ⟨C, hC_pos, hC_bound⟩ := exists_sum_tau_sq_mul_divisorTheta_div_totient_le
  refine ⟨C, hC_pos, fun Pset z D hz hzD ↦ ?_⟩
  let P := sieveProd Pset z
  have hP_sq : Squarefree P := squarefree_sieveProd Pset z
  have hy : 1 ≤ Real.sqrt D := Real.one_le_sqrt.mpr (by linarith)
  have hsum_le :
      ∑ δ ∈ P.divisors, divisorTheta (selbergOptLambda P D) δ ^ 2 / (δ.totient : ℝ) ≤
        ∑ δ ∈ P.divisors,
          (tauK 2 δ : ℝ) ^ 2 * divisorTheta (selbergOptLambda P D) δ / (δ.totient : ℝ) := by
    refine Finset.sum_le_sum fun δ hδ ↦ div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [selbergOptLambda_def]
    exact divisorTheta_lambdaSquared_sq_le (hP_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hδ))
      fun d _ ↦ abs_selbergOptRho_selbergTrialF_le_one hP_sq hy d
  have hprod_nn : 0 ≤ ∏ p ∈ sievePrimes Pset z, (1 - 1 / (p : ℝ)) :=
    Finset.prod_nonneg fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (prime_of_mem_sievePrimes hp).two_le
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
  rw [sieveQuadraticU_sieveProd_eq Pset z (selbergOptLambda P D), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hsum_le.trans (hC_bound Pset z D hz hzD)) hprod_nn

/-! ### Non-Vacuity Sanity Check -/

/-- Non-vacuity check: `selbergOptLambda (sieveProd {2} 3) 4` satisfies
`SatisfiesDivisorBound 4 3`. -/
theorem selbergOptLambda_singleton_two_satisfiesDivisorBound :
    SatisfiesDivisorBound 4 3 (selbergOptLambda (sieveProd {2} 3) 4) :=
  selbergOptLambda_satisfiesDivisorBound_three (squarefree_sieveProd {2} 3) (by norm_num)

/-- Concrete evaluation on `({2}, 3, 4)`:
`sieveQuadraticU (sieveProd {2} 3) (selbergOptLambda (sieveProd {2} 3) 4) = 1 / 2`. -/
theorem sieveQuadraticU_selbergOptLambda_singleton_two :
    sieveQuadraticU (sieveProd {2} 3) (selbergOptLambda (sieveProd {2} 3) 4) = 1 / 2 := by
  have hP : sieveProd {2} 3 = 2 := sieveProd_singleton_two
  have hprimes : sievePrimes {2} 3 = {2} := by
    rw [← primeFactors_sieveProd, hP, Nat.prime_two.primeFactors]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hden :
      ∑ δ ∈ (2 : ℕ).divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ 2), 1 / selbergTrialFPrime δ = 3 := by
    have hfilt : (2 : ℕ).divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ 2) = {1, 2} := by
      ext δ
      rw [Finset.mem_filter, Nat.prime_two.divisors, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ by rcases h with rfl | rfl <;> exact ⟨by simp, by norm_num⟩⟩
    rw [hfilt, Finset.sum_pair (by decide), selbergTrialFPrime_one,
      selbergTrialFPrime_prime Nat.prime_two]
    norm_num
  have hrho1 : selbergOptRho 2 2 selbergTrialFPrime selbergTrialF 1 = 1 :=
    selbergOptRho_one_of_isMultiplicativeOnDivisors Nat.prime_two.squarefree (by norm_num)
      (isMultiplicativeOnDivisors_selbergTrialF 2)
      (isMultiplicativeOnDivisors_selbergTrialFPrime 2)
      fun _ hp ↦ ⟨one_lt_selbergTrialF_prime (Nat.prime_of_mem_primeFactors hp),
        selbergTrialFPrime_prime_eq_sub_one (Nat.prime_of_mem_primeFactors hp)⟩
  have hrho2 : selbergOptRho 2 2 selbergTrialFPrime selbergTrialF 2 = -1 := by
    rw [selbergOptRho_def, ite_eq_left_iff.mpr (by norm_num)]
    have hnum : ∑ δ ∈ (2 : ℕ).divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ 2 ∧ 2 ∣ δ),
        1 / selbergTrialFPrime δ = 2 := by
      have hfilt : (2 : ℕ).divisors.filter (fun δ : ℕ ↦ (δ : ℝ) ≤ 2 ∧ 2 ∣ δ) = {2} := by
        ext δ
        rw [Finset.mem_filter, Nat.prime_two.divisors, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ h1.elim (fun h ↦ absurd (h ▸ h2) (by decide)) id,
          fun h ↦ by subst h; exact ⟨Or.inr rfl, by norm_num, dvd_rfl⟩⟩
      rw [hfilt, Finset.sum_singleton, selbergTrialFPrime_prime Nat.prime_two]; norm_num
    rw [hden, hnum, ArithmeticFunction.moebius_apply_prime Nat.prime_two,
      selbergTrialF_prime Nat.prime_two]
    norm_num
  have htheta1 : divisorTheta (selbergOptLambda 2 4) 1 = 1 := by
    rw [selbergOptLambda_def, divisorTheta_lambdaSquared_eq_sq _ le_rfl, divisorTheta_one,
      hsqrt4, hrho1, one_pow]
  have htheta2 : divisorTheta (selbergOptLambda 2 4) 2 = 0 := by
    rw [selbergOptLambda_def, divisorTheta_lambdaSquared_eq_sq _ (by decide), divisorTheta_def,
      Nat.prime_two.divisors, Finset.sum_pair (by decide), hsqrt4, hrho1, hrho2]
    norm_num
  rw [sieveQuadraticU_sieveProd_eq, hP, hprimes, Finset.prod_singleton, Nat.prime_two.divisors,
    Finset.sum_pair (by decide), htheta1, htheta2]
  norm_num

/-- Non-vacuity witness showing the hypotheses and positivity of `sieveQuadraticU` for
`selbergOptLambda` at `(Pset, z, D) = ({2}, 3, 4)`. -/
theorem exists_selbergOptLambda_sieveQuadraticU_pos :
    ∃ (Pset : Set ℕ) (z D : ℝ), 2 ≤ z ∧ z ≤ D ∧
      SatisfiesDivisorBound D 3 (selbergOptLambda (sieveProd Pset z) D) ∧
      0 < sieveQuadraticU (sieveProd Pset z) (selbergOptLambda (sieveProd Pset z) D) :=
  ⟨{2}, 3, 4, by norm_num, by norm_num,
    selbergOptLambda_singleton_two_satisfiesDivisorBound,
    by rw [sieveQuadraticU_selbergOptLambda_singleton_two]; norm_num⟩

end Papers.arxiv_2607_05707
