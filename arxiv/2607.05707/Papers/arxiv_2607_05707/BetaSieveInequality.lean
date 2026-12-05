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
import Papers.arxiv_2607_05707.QuadraticWExpansion
public import PaperLib.NumberTheory.Sieve.AdmissibleBetaSieve

/-!
# Beta-Sieve Quadratic Inequalities (Lemma 6.18 and Proposition `(2.2)`) for `arXiv:2607.05707`

Formalization of the corrected Appendix Lemma 6.18 (`(1.3)` / `(3.1)`, `atlett.tex`, Section 4,
lines 308–431) and Proposition `(2.2)` (`atlett.tex`, Section 2, lines 147–156 and 201–215) in
John B. Friedlander's *A weaker but simpler sieve inequality* (`arXiv:2607.05707`), using standard
Lean axioms:

- **Auxiliary multiplicative densities**: `appendixH` ($h_W$) and `appendixG` ($g_W$) for
  the appendix bound `(3.3)`, together with `selbergH` ($h_U$) and `selbergG` ($g_U$) for the
  direct Selberg bound `(2.5)`, verified to have sieve dimension $\kappa = 2$ via
  `Nat.isOneSidedSieveDimension_of_inv_one_sub_le`.
- **Sign constancy and dual-density conversion**: sign-constancy reduction for beta-sieve
  divisor sums $\theta_b$ (`sum_abs_divisorTheta_betaSieveWeight_mul_le`), conversion between
  $\theta_b h(b)$ and $\lambda_c g(c)$ (`sum_divisorTheta_mul_eq_prod_mul_sum_dual`), and
  admissible Fundamental Lemma bounds (`abs_sum_divisors_betaSieveWeight_mul_le_of_admissible`).
- **Main inequalities**: Appendix Lemma 6.18 (`lemma_6_18`, `lemma_6_18_sievePrimes`) and
  Proposition `(2.2)` proved both via $U \le W$ (`prop_betaSieve_sieveQuadraticU_le`) and
  directly from Selberg's `(2.3)` and `(2.5)`
  (`prop_betaSieve_sieveQuadraticU_le_via_selberg_identity`).
-/

public section

namespace Papers.arxiv_2607_05707

/-! ### Multiplicative Auxiliary Functions `h_W, g_W` and `h_U, g_U` -/

private theorem primeFactors_subset_of_dvd_mem {d P p : ℕ} (hP : P ≠ 0) (hdP : d ∣ P)
    (hp : p ∈ d.primeFactors) : p ∈ P.primeFactors :=
  Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hdP, hP⟩

private theorem primeFactorProd_mul_of_coprime (φ : ℕ → ℝ) {a b : ℕ} (hab : a.Coprime b) :
    (if a * b = 0 then 0 else ∏ p ∈ (a * b).primeFactors, φ p) =
      (if a = 0 then 0 else ∏ p ∈ a.primeFactors, φ p) *
        (if b = 0 then 0 else ∏ p ∈ b.primeFactors, φ p) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  rw [ite_eq_right_iff.mpr (by exact absurd · (mul_ne_zero ha hb)),
    ite_eq_right_iff.mpr (by exact absurd · ha),
    ite_eq_right_iff.mpr (by exact absurd · hb),
    hab.primeFactors_mul, Finset.prod_union hab.disjoint_primeFactors]

/-- Multiplicative auxiliary function $h_W$ satisfying
$h_W(p) = \frac{2}{p}\bigl(1 + \frac{5}{2p}\bigr)$ on primes $p$. -/
noncomputable def appendixH (d : ℕ) : ℝ :=
  if d = 0 then 0 else ∏ p ∈ d.primeFactors, (2 / (p : ℝ)) * (1 + 5 / (2 * (p : ℝ)))

/-- Definitional formula for `appendixH`. -/
theorem appendixH_def (d : ℕ) :
    appendixH d =
      if d = 0 then 0 else ∏ p ∈ d.primeFactors, (2 / (p : ℝ)) * (1 + 5 / (2 * (p : ℝ))) := by
  rfl

/-- Evaluation of `appendixH` at $0$. -/
@[simp]
theorem appendixH_zero : appendixH 0 = 0 := by
  rw [appendixH_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Evaluation of `appendixH` at $1$. -/
@[simp]
theorem appendixH_one : appendixH 1 = 1 := by
  rw [appendixH_def, ite_eq_right_iff.mpr (by decide), Nat.primeFactors_one, Finset.prod_empty]

/-- Evaluation of `appendixH` at a prime $p$. -/
theorem appendixH_prime {p : ℕ} (hp : p.Prime) :
    appendixH p = (2 / (p : ℝ)) * (1 + 5 / (2 * (p : ℝ))) := by
  rw [appendixH_def, ite_eq_right_iff.mpr (by exact absurd · hp.ne_zero),
    hp.primeFactors, Finset.prod_singleton]

/-- Coprime multiplicativity of `appendixH`. -/
theorem appendixH_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    appendixH (a * b) = appendixH a * appendixH b := by
  simpa only [appendixH_def] using primeFactorProd_mul_of_coprime _ hab

/-- Multiplicativity of `appendixH` on divisors of any modulus $P$. -/
theorem isMultiplicativeOnDivisors_appendixH (P : ℕ) :
    Nat.IsMultiplicativeOnDivisors P appendixH :=
  ⟨appendixH_one, fun _ _ _ _ hab ↦ appendixH_mul_of_coprime hab⟩

/-- Positivity of `appendixH` at every prime $p$. -/
theorem appendixH_pos_of_prime {p : ℕ} (hp : p.Prime) : 0 < appendixH p := by
  rw [appendixH_prime hp]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  positivity

/-- Nonnegativity of `appendixH` at every prime $p$. -/
theorem appendixH_nonneg_of_prime {p : ℕ} (hp : p.Prime) : 0 ≤ appendixH p :=
  (appendixH_pos_of_prime hp).le

/-- Factorization of `appendixH` on any squarefree natural number $b$. -/
theorem appendixH_eq_tau_div_mul_prod {b : ℕ} (hb : Squarefree b) :
    appendixH b = ((tauK 2 b : ℝ) / (b : ℝ)) * ∏ p ∈ b.primeFactors, (1 + 5 / (2 * (p : ℝ))) := by
  have htau : (tauK 2 b : ℝ) / (b : ℝ) = ∏ p ∈ b.primeFactors, (2 / (p : ℝ)) := by
    rw [tauK_eq_pow_card_primeFactors_of_squarefree 2 hb]
    nth_rw 2 [← Nat.prod_primeFactors_of_squarefree hb]
    push_cast
    rw [← Finset.prod_const, ← Finset.prod_div_distrib]
  rw [appendixH_def, ite_eq_right_iff.mpr (by exact absurd · hb.ne_zero),
    htau, ← Finset.prod_mul_distrib]

/-- Dual density function $g_W$ associated with `appendixH`, satisfying
$g_W(p) = h_W(p) / (1 + h_W(p))$ at primes $p$. -/
noncomputable def appendixG (d : ℕ) : ℝ :=
  if d = 0 then 0 else ∏ p ∈ d.primeFactors, appendixH p / (1 + appendixH p)

/-- Definitional formula for `appendixG`. -/
theorem appendixG_def (d : ℕ) :
    appendixG d = if d = 0 then 0 else ∏ p ∈ d.primeFactors, appendixH p / (1 + appendixH p) := by
  rfl

/-- Evaluation of `appendixG` at $0$. -/
@[simp]
theorem appendixG_zero : appendixG 0 = 0 := by
  rw [appendixG_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Evaluation of `appendixG` at $1$. -/
@[simp]
theorem appendixG_one : appendixG 1 = 1 := by
  rw [appendixG_def, ite_eq_right_iff.mpr (by decide), Nat.primeFactors_one, Finset.prod_empty]

/-- Evaluation of `appendixG` at a prime $p$. -/
theorem appendixG_prime {p : ℕ} (hp : p.Prime) :
    appendixG p = appendixH p / (1 + appendixH p) := by
  rw [appendixG_def, ite_eq_right_iff.mpr (by exact absurd · hp.ne_zero),
    hp.primeFactors, Finset.prod_singleton]

/-- Coprime multiplicativity of `appendixG`. -/
theorem appendixG_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    appendixG (a * b) = appendixG a * appendixG b := by
  simpa only [appendixG_def] using primeFactorProd_mul_of_coprime _ hab

/-- Multiplicativity of `appendixG` on divisors of any modulus $P$. -/
theorem isMultiplicativeOnDivisors_appendixG (P : ℕ) :
    Nat.IsMultiplicativeOnDivisors P appendixG :=
  ⟨appendixG_one, fun _ _ _ _ hab ↦ appendixG_mul_of_coprime hab⟩

/-- Identity $1 - g_W(p) = (1 + h_W(p))^{-1}$ at any prime $p$. -/
theorem one_sub_appendixG_prime {p : ℕ} (hp : p.Prime) :
    1 - appendixG p = (1 + appendixH p)⁻¹ := by
  have hpos : 0 < 1 + appendixH p := by linarith [appendixH_pos_of_prime hp]
  rw [appendixG_prime hp]
  field_simp
  ring

/-- Density range $0 \le g_W(p) < 1$ at any prime $p$. -/
theorem appendixG_prime_nonneg_and_lt_one {p : ℕ} (hp : p.Prime) :
    0 ≤ appendixG p ∧ appendixG p < 1 := by
  have hx := appendixH_pos_of_prime hp
  rw [appendixG_prime hp]
  refine ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Exact reciprocal evaluation $(1 - g_W(p))^{-1} = 1 + 2/p + 5/p^2$ at any prime $p$. -/
theorem inv_one_sub_appendixG_prime {p : ℕ} (hp : p.Prime) :
    (1 - appendixG p)⁻¹ = 1 + 2 / (p : ℝ) + 5 / (p : ℝ) ^ 2 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [one_sub_appendixG_prime hp, inv_inv, appendixH_prime hp]
  field_simp
  ring

/-- One-sided sieve dimension $\kappa = 2$ for `appendixG` via `C = 5`. -/
theorem isOneSidedSieveDimension_appendixG (P : ℕ) :
    Nat.IsOneSidedSieveDimension P appendixG 2
      (Real.exp (2 * (30 / Real.log 2 + 1 / 2) + 5)) :=
  Nat.isOneSidedSieveDimension_of_inv_one_sub_le (by norm_num) (by norm_num)
    (isMultiplicativeOnDivisors_appendixG P)
    (fun p hp ↦ appendixG_prime_nonneg_and_lt_one (Nat.prime_of_mem_primeFactors hp))
    (fun p hp ↦ (inv_one_sub_appendixG_prime (Nat.prime_of_mem_primeFactors hp)).le)

/-- Multiplicative auxiliary function $h_U$ satisfying
$h_U(p) = \frac{2}{p}\bigl(1 + \frac{1}{p - 1}\bigr) = \frac{2}{p - 1}$ on primes $p$. -/
noncomputable def selbergH (d : ℕ) : ℝ :=
  if d = 0 then 0 else ∏ p ∈ d.primeFactors, (2 / (p : ℝ)) * (1 + 1 / ((p : ℝ) - 1))

/-- Definitional formula for `selbergH`. -/
theorem selbergH_def (d : ℕ) :
    selbergH d =
      if d = 0 then 0 else ∏ p ∈ d.primeFactors, (2 / (p : ℝ)) * (1 + 1 / ((p : ℝ) - 1)) := by
  rfl

/-- Evaluation of `selbergH` at $0$. -/
@[simp]
theorem selbergH_zero : selbergH 0 = 0 := by
  rw [selbergH_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Evaluation of `selbergH` at $1$. -/
@[simp]
theorem selbergH_one : selbergH 1 = 1 := by
  rw [selbergH_def, ite_eq_right_iff.mpr (by decide), Nat.primeFactors_one, Finset.prod_empty]

/-- Evaluation of `selbergH` at a prime $p$. -/
theorem selbergH_prime {p : ℕ} (hp : p.Prime) :
    selbergH p = (2 / (p : ℝ)) * (1 + 1 / ((p : ℝ) - 1)) := by
  rw [selbergH_def, ite_eq_right_iff.mpr (by exact absurd · hp.ne_zero),
    hp.primeFactors, Finset.prod_singleton]

/-- Simplified evaluation $h_U(p) = 2 / (p - 1)$ at a prime $p$. -/
theorem selbergH_prime_eq_two_div {p : ℕ} (hp : p.Prime) :
    selbergH p = 2 / ((p : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
  rw [selbergH_prime hp]
  field_simp
  ring

/-- Coprime multiplicativity of `selbergH`. -/
theorem selbergH_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    selbergH (a * b) = selbergH a * selbergH b := by
  simpa only [selbergH_def] using primeFactorProd_mul_of_coprime _ hab

/-- Multiplicativity of `selbergH` on divisors of any modulus $P$. -/
theorem isMultiplicativeOnDivisors_selbergH (P : ℕ) :
    Nat.IsMultiplicativeOnDivisors P selbergH :=
  ⟨selbergH_one, fun _ _ _ _ hab ↦ selbergH_mul_of_coprime hab⟩

/-- Positivity of `selbergH` at every prime $p$. -/
theorem selbergH_pos_of_prime {p : ℕ} (hp : p.Prime) : 0 < selbergH p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [selbergH_prime_eq_two_div hp]
  exact div_pos two_pos (by linarith)

/-- Nonnegativity of `selbergH` at every prime $p$. -/
theorem selbergH_nonneg_of_prime {p : ℕ} (hp : p.Prime) : 0 ≤ selbergH p :=
  (selbergH_pos_of_prime hp).le

/-- Factorization of `selbergH` on any squarefree natural number $b$. -/
theorem selbergH_eq_tau_div_mul_prod {b : ℕ} (hb : Squarefree b) :
    selbergH b = ((tauK 2 b : ℝ) / (b : ℝ)) * ∏ p ∈ b.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
  have htau : (tauK 2 b : ℝ) / (b : ℝ) = ∏ p ∈ b.primeFactors, (2 / (p : ℝ)) := by
    rw [tauK_eq_pow_card_primeFactors_of_squarefree 2 hb]
    nth_rw 2 [← Nat.prod_primeFactors_of_squarefree hb]
    push_cast
    rw [← Finset.prod_const, ← Finset.prod_div_distrib]
  rw [selbergH_def, ite_eq_right_iff.mpr (by exact absurd · hb.ne_zero),
    htau, ← Finset.prod_mul_distrib]

/-- Dual density function $g_U$ associated with `selbergH`, satisfying
$g_U(p) = h_U(p) / (1 + h_U(p))$ at primes $p$. -/
noncomputable def selbergG (d : ℕ) : ℝ :=
  if d = 0 then 0 else ∏ p ∈ d.primeFactors, selbergH p / (1 + selbergH p)

/-- Definitional formula for `selbergG`. -/
theorem selbergG_def (d : ℕ) :
    selbergG d = if d = 0 then 0 else ∏ p ∈ d.primeFactors, selbergH p / (1 + selbergH p) := by
  rfl

/-- Evaluation of `selbergG` at $0$. -/
@[simp]
theorem selbergG_zero : selbergG 0 = 0 := by
  rw [selbergG_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Evaluation of `selbergG` at $1$. -/
@[simp]
theorem selbergG_one : selbergG 1 = 1 := by
  rw [selbergG_def, ite_eq_right_iff.mpr (by decide), Nat.primeFactors_one, Finset.prod_empty]

/-- Evaluation of `selbergG` at a prime $p$. -/
theorem selbergG_prime {p : ℕ} (hp : p.Prime) :
    selbergG p = selbergH p / (1 + selbergH p) := by
  rw [selbergG_def, ite_eq_right_iff.mpr (by exact absurd · hp.ne_zero),
    hp.primeFactors, Finset.prod_singleton]

/-- Coprime multiplicativity of `selbergG`. -/
theorem selbergG_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    selbergG (a * b) = selbergG a * selbergG b := by
  simpa only [selbergG_def] using primeFactorProd_mul_of_coprime _ hab

/-- Multiplicativity of `selbergG` on divisors of any modulus $P$. -/
theorem isMultiplicativeOnDivisors_selbergG (P : ℕ) :
    Nat.IsMultiplicativeOnDivisors P selbergG :=
  ⟨selbergG_one, fun _ _ _ _ hab ↦ selbergG_mul_of_coprime hab⟩

/-- Identity $1 - g_U(p) = (1 + h_U(p))^{-1}$ at any prime $p$. -/
theorem one_sub_selbergG_prime {p : ℕ} (hp : p.Prime) :
    1 - selbergG p = (1 + selbergH p)⁻¹ := by
  have hpos : 0 < 1 + selbergH p := by linarith [selbergH_pos_of_prime hp]
  rw [selbergG_prime hp]
  field_simp
  ring

/-- Density range $0 \le g_U(p) < 1$ at any prime $p$. -/
theorem selbergG_prime_nonneg_and_lt_one {p : ℕ} (hp : p.Prime) :
    0 ≤ selbergG p ∧ selbergG p < 1 := by
  have hx := selbergH_pos_of_prime hp
  rw [selbergG_prime hp]
  refine ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Exact reciprocal evaluation $(1 - g_U(p))^{-1} = 1 + 2 / (p - 1)$ at any prime $p$. -/
theorem inv_one_sub_selbergG_prime {p : ℕ} (hp : p.Prime) :
    (1 - selbergG p)⁻¹ = 1 + 2 / ((p : ℝ) - 1) := by
  rw [one_sub_selbergG_prime hp, inv_inv, selbergH_prime_eq_two_div hp]

/-- Upper bound $(1 - g_U(p))^{-1} \le 1 + 2/p + 4/p^2$ at any prime $p$. -/
theorem inv_one_sub_selbergG_prime_le {p : ℕ} (hp : p.Prime) :
    (1 - selbergG p)⁻¹ ≤ 1 + 2 / (p : ℝ) + 4 / (p : ℝ) ^ 2 := by
  rw [inv_one_sub_selbergG_prime hp]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hid : 2 / ((p : ℝ) - 1) - 2 / (p : ℝ) = 2 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    field_simp
    ring
  have hdiff : 2 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 4 / (p : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (mul_pos hp0 hpm1) (pow_pos hp0 2)]
    nlinarith
  linarith

/-- One-sided sieve dimension $\kappa = 2$ for `selbergG` via `C = 4`. -/
theorem isOneSidedSieveDimension_selbergG (P : ℕ) :
    Nat.IsOneSidedSieveDimension P selbergG 2
      (Real.exp (2 * (30 / Real.log 2 + 1 / 2) + 4)) :=
  Nat.isOneSidedSieveDimension_of_inv_one_sub_le (by norm_num) (by norm_num)
    (isMultiplicativeOnDivisors_selbergG P)
    (fun p hp ↦ selbergG_prime_nonneg_and_lt_one (Nat.prime_of_mem_primeFactors hp))
    (fun p hp ↦ inv_one_sub_selbergG_prime_le (Nat.prime_of_mem_primeFactors hp))

/-! ### Sign Constancy, Dual-Density Conversion, and Fundamental Lemma Bounds -/

/-- Sign-constancy reduction for beta-sieve divisor sums:
since $\theta_1 = 1$ and $\theta_b$ has constant sign for $2 \le b \mid P$, any function $h$ with
$h(1) = 1$ satisfies $\sum_{b \mid P} |\theta_b| h(b) \le 2 + |\sum_{b \mid P} \theta_b h(b)|$. -/
theorem sum_abs_divisorTheta_betaSieveWeight_mul_le (upper : Bool) {P : ℕ}
    (hP : Squarefree P) (D β : ℝ) {h : ℕ → ℝ} (hh1 : h 1 = 1) :
    ∑ b ∈ P.divisors, |divisorTheta (Nat.betaSieveWeight upper P D β) b| * h b ≤
      2 + |∑ b ∈ P.divisors, divisorTheta (Nat.betaSieveWeight upper P D β) b * h b| := by
  cases upper
  · let lam := Nat.betaSieveWeight false P D β
    have h1_mem : 1 ∈ P.divisors := Nat.mem_divisors.mpr ⟨one_dvd P, hP.ne_zero⟩
    have hθ1 : divisorTheta lam 1 = 1 := by
      rw [divisorTheta_one]; exact Nat.betaSieveWeight_one false P D β
    have hsplit_abs :
        ∑ b ∈ P.divisors, |divisorTheta lam b| * h b =
          1 + ∑ b ∈ P.divisors.erase 1, (-divisorTheta lam b) * h b := by
      rw [← Finset.add_sum_erase P.divisors (fun b ↦ |divisorTheta lam b| * h b) h1_mem,
        hθ1, hh1, abs_one, mul_one]
      refine congrArg (1 + ·) (Finset.sum_congr rfl fun b hb ↦ ?_)
      rcases Finset.mem_erase.mp hb with ⟨hb1, hbP⟩
      have hb_pos := Nat.pos_of_mem_divisors hbP
      have hle0 := divisorTheta_betaSieveWeight_false_nonpos (D := D) (β := β) hP
        (Nat.dvd_of_mem_divisors hbP) (by omega)
      rw [abs_of_nonpos hle0]
    have hsplit_raw :
        ∑ b ∈ P.divisors, divisorTheta lam b * h b =
          1 - ∑ b ∈ P.divisors.erase 1, (-divisorTheta lam b) * h b := by
      rw [← Finset.add_sum_erase P.divisors (fun b ↦ divisorTheta lam b * h b) h1_mem,
        hθ1, hh1, mul_one, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg (1 + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    change ∑ b ∈ P.divisors, |divisorTheta lam b| * h b ≤
      2 + |∑ b ∈ P.divisors, divisorTheta lam b * h b|
    rw [hsplit_abs, hsplit_raw]
    linarith [neg_le_abs (1 - ∑ b ∈ P.divisors.erase 1, (-divisorTheta lam b) * h b)]
  · let lam := Nat.betaSieveWeight true P D β
    have hsum_eq :
        ∑ b ∈ P.divisors, |divisorTheta lam b| * h b =
          ∑ b ∈ P.divisors, divisorTheta lam b * h b :=
      Finset.sum_congr rfl fun b _ ↦ by
        rw [abs_of_nonneg (divisorTheta_betaSieveWeight_true_nonneg hP D β b)]
    change ∑ b ∈ P.divisors, |divisorTheta lam b| * h b ≤
      2 + |∑ b ∈ P.divisors, divisorTheta lam b * h b|
    rw [hsum_eq]
    linarith [le_abs_self (∑ b ∈ P.divisors, divisorTheta lam b * h b)]

/-- Conversion identity between $\theta_b h(b)$ and $\lambda_c g(c)$ when
$g(p) = h(p) / (1 + h(p))$ on prime factors of a squarefree modulus $P$. -/
theorem sum_divisorTheta_mul_eq_prod_mul_sum_dual {P : ℕ} (hP : Squarefree P)
    (lam : ℕ → ℝ) {h g : ℕ → ℝ} (hh : Nat.IsMultiplicativeOnDivisors P h)
    (hg : Nat.IsMultiplicativeOnDivisors P g)
    (hgh : ∀ p ∈ P.primeFactors, 1 + h p ≠ 0 ∧ g p = h p / (1 + h p)) :
    ∑ b ∈ P.divisors, divisorTheta lam b * h b =
      (∏ p ∈ P.primeFactors, (1 + h p)) * ∑ c ∈ P.divisors, lam c * g c := by
  have h1g : ∀ p ∈ P.primeFactors, 1 - g p = (1 + h p)⁻¹ := fun p hp ↦ by
    obtain ⟨hp1, hgp⟩ := hgh p hp
    rw [hgp]
    field_simp
    ring
  have hg_ne1 : ∀ p ∈ P.primeFactors, g p ≠ 1 := fun p hp heq ↦
    inv_ne_zero (hgh p hp).1 ((h1g p hp).symm.trans (by rw [heq, sub_self]))
  have hdual_eq : ∀ b ∈ P.divisors, Nat.sieveDualDensity g b = h b := fun b hb ↦ by
    have hbP := Nat.dvd_of_mem_divisors hb
    rw [Nat.sieveDualDensity_of_squarefree g (hP.squarefree_of_dvd hbP)
      (fun p hp ↦ hg_ne1 p (primeFactors_subset_of_dvd_mem hP.ne_zero hbP hp)),
      hh.eq_prod_primeFactors hP hbP]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpP := primeFactors_subset_of_dvd_mem hP.ne_zero hbP hp
    obtain ⟨hp1, hgp⟩ := hgh p hpP
    rw [h1g p hpP, hgp]
    field_simp
  have hconv := Nat.sum_divisors_mul_eq_prod_mul_sum_sieveDualDensity hP lam hg hg_ne1
  have hsum_eq :
      (∑ b ∈ P.divisors, (∑ d ∈ b.divisors, lam d) * Nat.sieveDualDensity g b) =
        ∑ b ∈ P.divisors, divisorTheta lam b * h b :=
    Finset.sum_congr rfl fun b hb ↦ by rw [divisorTheta_def, hdual_eq b hb]
  rw [hsum_eq] at hconv
  rw [hconv, ← mul_assoc, ← Finset.prod_mul_distrib]
  have hprod_one : (∏ p ∈ P.primeFactors, (1 + h p) * (1 - g p)) = 1 :=
    Finset.prod_eq_one fun p hp ↦ by
      rw [h1g p hp, mul_inv_cancel₀ (hgh p hp).1]
  rw [hprod_one, one_mul]

/-- Admissible Fundamental Lemma upper bound on the local-density sum for any sieve density $g$ of
dimension $\kappa = 2$ in the range $2 \le z \le D^{1 / (\beta + 1)}$, $\beta \ge 8$. -/
theorem abs_sum_divisors_betaSieveWeight_mul_le_of_admissible (upper : Bool) {P : ℕ}
    (hP : Squarefree P) {g : ℕ → ℝ} {K z D β : ℝ}
    (hdim : Nat.IsOneSidedSieveDimension P g 2 K)
    (hz : 2 ≤ z) (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z)
    (hD_nn : 0 ≤ D) (hβ : 8 ≤ β) (hzD : z ≤ D ^ ((1 : ℝ) / (β + 1))) :
    |∑ c ∈ P.divisors, Nat.betaSieveWeight upper P D β c * g c| ≤
      (1 + 450 * K ^ 5) * ∏ p ∈ P.primeFactors, (1 - g p) := by
  have hβ1 : 1 < β := by linarith
  have hβp1 : 0 < β + 1 := by linarith
  have hz_pos : 0 < z := by linarith
  have hzs_le_D : z ^ (β + 1) ≤ D := by
    calc z ^ (β + 1)
        ≤ (D ^ ((1 : ℝ) / (β + 1))) ^ (β + 1) := Real.rpow_le_rpow hz_pos.le hzD hβp1.le
      _ = D ^ (((1 : ℝ) / (β + 1)) * (β + 1)) := (Real.rpow_mul hD_nn _ _).symm
      _ = D ^ (1 : ℝ) := by rw [one_div_mul_cancel hβp1.ne']
      _ = D := Real.rpow_one D
  have hab := Nat.abs_sum_divisors_betaSieveWeight_mul_sub_prod_le_of_admissible upper hP hdim
    hz hpz hβ1 (le_refl (β + 1)) hzs_le_D (Nat.admissible_of_kappa_eq_two_of_eight_le hβ)
  simp only [sub_self, Real.exp_zero, mul_one] at hab
  set prodG := ∏ p ∈ P.primeFactors, (1 - g p)
  have hprodG_nn : 0 ≤ prodG :=
    Finset.prod_nonneg fun p hp ↦ sub_nonneg.mpr (hdim.2.2.2.1 p hp).2.le
  calc |∑ c ∈ P.divisors, Nat.betaSieveWeight upper P D β c * g c|
      = |((∑ c ∈ P.divisors, Nat.betaSieveWeight upper P D β c * g c) - prodG) + prodG| := by
        ring_nf
    _ ≤ |(∑ c ∈ P.divisors, Nat.betaSieveWeight upper P D β c * g c) - prodG| + |prodG| :=
        abs_add_le _ _
    _ ≤ 450 * K ^ 5 * prodG + prodG := add_le_add hab (le_of_eq (abs_of_nonneg hprodG_nn))
    _ = (1 + 450 * K ^ 5) * prodG := by ring

/-- Combined bound on $\sum_{b \mid P} |\theta_b| h(b)$ via sign constancy, dual-density
conversion, and the admissible beta-sieve Fundamental Lemma. -/
theorem sum_abs_divisorTheta_betaSieveWeight_mul_le_of_admissible (upper : Bool) {P : ℕ}
    (hP : Squarefree P) {h g : ℕ → ℝ} {K z D β : ℝ}
    (hh : Nat.IsMultiplicativeOnDivisors P h) (hh_nn : ∀ p ∈ P.primeFactors, 0 ≤ h p)
    (hdim : Nat.IsOneSidedSieveDimension P g 2 K)
    (hgh : ∀ p ∈ P.primeFactors, g p = h p / (1 + h p))
    (hz : 2 ≤ z) (hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z)
    (hD_nn : 0 ≤ D) (hβ : 8 ≤ β) (hzD : z ≤ D ^ ((1 : ℝ) / (β + 1))) :
    ∑ b ∈ P.divisors, |divisorTheta (Nat.betaSieveWeight upper P D β) b| * h b ≤
      3 + 450 * K ^ 5 := by
  let lam := Nat.betaSieveWeight upper P D β
  have hsign := sum_abs_divisorTheta_betaSieveWeight_mul_le upper hP D β hh.1
  have hgh' : ∀ p ∈ P.primeFactors, 1 + h p ≠ 0 ∧ g p = h p / (1 + h p) := fun p hp ↦
    ⟨by linarith [hh_nn p hp], hgh p hp⟩
  have hconv := sum_divisorTheta_mul_eq_prod_mul_sum_dual hP lam hh hdim.2.2.1 hgh'
  have hsum_g := abs_sum_divisors_betaSieveWeight_mul_le_of_admissible upper hP hdim hz hpz
    hD_nn hβ hzD
  have hprod_nn : 0 ≤ ∏ p ∈ P.primeFactors, (1 + h p) :=
    Finset.prod_nonneg fun p hp ↦ by linarith [hh_nn p hp]
  have hprod_cancel :
      (∏ p ∈ P.primeFactors, (1 + h p)) * (∏ p ∈ P.primeFactors, (1 - g p)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p hp ↦ ?_
    obtain ⟨hp1, hgp⟩ := hgh' p hp
    rw [hgp]
    field_simp
    ring
  have hbound : |∑ b ∈ P.divisors, divisorTheta lam b * h b| ≤ 1 + 450 * K ^ 5 := by
    rw [hconv, abs_mul, abs_of_nonneg hprod_nn]
    calc (∏ p ∈ P.primeFactors, (1 + h p)) * |∑ c ∈ P.divisors, lam c * g c|
        ≤ (∏ p ∈ P.primeFactors, (1 + h p)) *
            ((1 + 450 * K ^ 5) * ∏ p ∈ P.primeFactors, (1 - g p)) :=
          mul_le_mul_of_nonneg_left hsum_g hprod_nn
      _ = (1 + 450 * K ^ 5) *
            ((∏ p ∈ P.primeFactors, (1 + h p)) * ∏ p ∈ P.primeFactors, (1 - g p)) := by ring
      _ = 1 + 450 * K ^ 5 := by rw [hprod_cancel, mul_one]
  linarith

/-! ### Appendix Lemma 6.18 `(1.3)` / `(3.1)` and Proposition `(2.2)` -/

/-- Explicit-constant upper bound on `sieveQuadraticW` for upper and lower beta-sieve weights
when $2 \le z$, $0 \le D$, $\beta \ge 8$, and $z \le D^{1 / (\beta + 1)}$. -/
theorem sieveQuadraticW_betaSieveWeight_le (upper : Bool) (Pset : Set ℕ) {z D β : ℝ}
    (hz : 2 ≤ z) (hD_nn : 0 ≤ D) (hβ : 8 ≤ β) (hzD : z ≤ D ^ ((1 : ℝ) / (β + 1))) :
    sieveQuadraticW (sieveProd Pset z) (Nat.betaSieveWeight upper (sieveProd Pset z) D β) ≤
      Real.exp (9 / 2) *
        (3 + 450 * Real.exp (2 * (30 / Real.log 2 + 1 / 2) + 5) ^ 5) *
        ∏ p ∈ (sieveProd Pset z).primeFactors, (1 - 1 / (p : ℝ)) := by
  set P := sieveProd Pset z
  have hP : Squarefree P := squarefree_sieveProd Pset z
  let lam := Nat.betaSieveWeight upper P D β
  have hlam : ∀ d ∈ P.divisors, |lam d| ≤ 1 := fun d _ ↦
    Nat.abs_betaSieveWeight_le_one upper P D β d
  have hW := sieveQuadraticW_le_appendix_bound hP hlam
  have hsum_eq :
      (∑ b ∈ P.divisors, |divisorTheta lam b| * ((tauK 2 b : ℝ) / (b : ℝ)) *
          ∏ p ∈ b.primeFactors, (1 + 5 / (2 * (p : ℝ)))) =
        ∑ b ∈ P.divisors, |divisorTheta lam b| * appendixH b :=
    Finset.sum_congr rfl fun b hb ↦ by
      rw [mul_assoc,
        ← appendixH_eq_tau_div_mul_prod (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb))]
  have hsum_le := sum_abs_divisorTheta_betaSieveWeight_mul_le_of_admissible upper hP
    (isMultiplicativeOnDivisors_appendixH P)
    (fun p hp ↦ appendixH_nonneg_of_prime (Nat.prime_of_mem_primeFactors hp))
    (isOneSidedSieveDimension_appendixG P)
    (fun p hp ↦ appendixG_prime (Nat.prime_of_mem_primeFactors hp))
    hz (fun p hp ↦ lt_of_mem_primeFactors_sieveProd hp) hD_nn hβ hzD
  have hfac_nn : 0 ≤ Real.exp (9 / 2) * sieveV P :=
    mul_nonneg (Real.exp_pos _).le (sieveV_nonneg P)
  calc sieveQuadraticW P lam
      ≤ Real.exp (9 / 2) * sieveV P * ∑ b ∈ P.divisors, |divisorTheta lam b| * appendixH b := by
        rwa [← hsum_eq]
    _ ≤ Real.exp (9 / 2) * sieveV P *
          (3 + 450 * Real.exp (2 * (30 / Real.log 2 + 1 / 2) + 5) ^ 5) :=
        mul_le_mul_of_nonneg_left hsum_le hfac_nn
    _ = Real.exp (9 / 2) *
          (3 + 450 * Real.exp (2 * (30 / Real.log 2 + 1 / 2) + 5) ^ 5) *
          ∏ p ∈ P.primeFactors, (1 - 1 / (p : ℝ)) := by
        rw [sieveV_def]; ring

/-- Uniform upper bound on `sieveQuadraticW` for upper and lower beta-sieve weights when
$\beta \ge 8$: there exists $C > 0$ depending only on $\beta$ such that for all $2 \le z$,
$D \ge 0$ with $z \le D^{1 / (\beta + 1)}$,
$W \le C \prod_{p \mid P(z)} (1 - 1 / p)$. -/
theorem lemma_6_18 {β : ℝ} (hβ : 8 ≤ β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (upper : Bool) (Pset : Set ℕ) (z D : ℝ),
        2 ≤ z → 0 ≤ D → z ≤ D ^ ((1 : ℝ) / (β + 1)) →
        sieveQuadraticW (sieveProd Pset z) (Nat.betaSieveWeight upper (sieveProd Pset z) D β) ≤
          C * ∏ p ∈ (sieveProd Pset z).primeFactors, (1 - 1 / (p : ℝ)) :=
  ⟨Real.exp (9 / 2) * (3 + 450 * Real.exp (2 * (30 / Real.log 2 + 1 / 2) + 5) ^ 5),
    by positivity, fun upper Pset z D hz hD hzD ↦
      sieveQuadraticW_betaSieveWeight_le upper Pset hz hD hβ hzD⟩

/-- Uniform upper bound on `sieveQuadraticW` for upper and lower beta-sieve weights indexed
over `sievePrimes Pset z` when $\beta \ge 8$ and $2 \le z \le D^{1 / (\beta + 1)}$. -/
theorem lemma_6_18_sievePrimes {β : ℝ} (hβ : 8 ≤ β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (upper : Bool) (Pset : Set ℕ) (z D : ℝ),
        2 ≤ z → 0 ≤ D → z ≤ D ^ ((1 : ℝ) / (β + 1)) →
        sieveQuadraticW (sieveProd Pset z) (Nat.betaSieveWeight upper (sieveProd Pset z) D β) ≤
          C * ∏ p ∈ sievePrimes Pset z, (1 - 1 / (p : ℝ)) := by
  obtain ⟨C, hC, hW⟩ := lemma_6_18 hβ
  refine ⟨C, hC, fun upper Pset z D hz hD hzD ↦ ?_⟩
  simpa only [primeFactors_sieveProd] using hW upper Pset z D hz hD hzD

/-- Uniform upper bound on `sieveQuadraticU` for upper and lower beta-sieve weights when
$\beta \ge 8$ and $2 \le z \le D^{1 / (\beta + 1)}$, proved via `U ≤ W`
(`sieveQuadraticU_le_sieveQuadraticW`) and `lemma_6_18`. -/
theorem prop_betaSieve_sieveQuadraticU_le {β : ℝ} (hβ : 8 ≤ β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (upper : Bool) (Pset : Set ℕ) (z D : ℝ),
        2 ≤ z → 0 ≤ D → z ≤ D ^ ((1 : ℝ) / (β + 1)) →
        sieveQuadraticU (sieveProd Pset z) (Nat.betaSieveWeight upper (sieveProd Pset z) D β) ≤
          C * ∏ p ∈ (sieveProd Pset z).primeFactors, (1 - 1 / (p : ℝ)) := by
  obtain ⟨C, hC, hW⟩ := lemma_6_18 hβ
  exact ⟨C, hC, fun upper Pset z D hz hD hzD ↦
    (sieveQuadraticU_le_sieveQuadraticW _ _).trans (hW upper Pset z D hz hD hzD)⟩

/-- Uniform upper bound on `sieveQuadraticU` for upper and lower beta-sieve weights indexed
over `sievePrimes Pset z`, proved via $U \le W$ and `lemma_6_18`. -/
theorem prop_betaSieve_sieveQuadraticU_le_sievePrimes {β : ℝ} (hβ : 8 ≤ β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (upper : Bool) (Pset : Set ℕ) (z D : ℝ),
        2 ≤ z → 0 ≤ D → z ≤ D ^ ((1 : ℝ) / (β + 1)) →
        sieveQuadraticU (sieveProd Pset z) (Nat.betaSieveWeight upper (sieveProd Pset z) D β) ≤
          C * ∏ p ∈ sievePrimes Pset z, (1 - 1 / (p : ℝ)) := by
  obtain ⟨C, hC, hU⟩ := prop_betaSieve_sieveQuadraticU_le hβ
  refine ⟨C, hC, fun upper Pset z D hz hD hzD ↦ ?_⟩
  simpa only [primeFactors_sieveProd] using hU upper Pset z D hz hD hzD

/-- Explicit-constant direct upper bound on `sieveQuadraticU` for upper and lower beta-sieve
weights via `sieveQuadraticU_sieveProd_eq` and `sum_divisorTheta_sq_div_totient_le`. -/
theorem sieveQuadraticU_betaSieveWeight_le_via_selberg_identity (upper : Bool) (Pset : Set ℕ)
    {z D β : ℝ} (hz : 2 ≤ z) (hD_nn : 0 ≤ D) (hβ : 8 ≤ β)
    (hzD : z ≤ D ^ ((1 : ℝ) / (β + 1))) :
    sieveQuadraticU (sieveProd Pset z) (Nat.betaSieveWeight upper (sieveProd Pset z) D β) ≤
      (3 + 450 * Real.exp (2 * (30 / Real.log 2 + 1 / 2) + 4) ^ 5) *
        ∏ p ∈ (sieveProd Pset z).primeFactors, (1 - 1 / (p : ℝ)) := by
  set P := sieveProd Pset z
  have hP : Squarefree P := squarefree_sieveProd Pset z
  let lam := Nat.betaSieveWeight upper P D β
  have hlam : ∀ d ∈ P.divisors, |lam d| ≤ 1 := fun d _ ↦
    Nat.abs_betaSieveWeight_le_one upper P D β d
  have h23 := sieveQuadraticU_sieveProd_eq Pset z lam
  rw [← primeFactors_sieveProd Pset z] at h23
  have h25 := sum_divisorTheta_sq_div_totient_le hP hlam
  have hsum_eq :
      (∑ δ ∈ P.divisors, |divisorTheta lam δ| * ((tauK 2 δ : ℝ) / (δ : ℝ)) *
          ∏ p ∈ δ.primeFactors, (1 + 1 / ((p : ℝ) - 1))) =
        ∑ δ ∈ P.divisors, |divisorTheta lam δ| * selbergH δ :=
    Finset.sum_congr rfl fun δ hδ ↦ by
      rw [mul_assoc,
        ← selbergH_eq_tau_div_mul_prod (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hδ))]
  have hsum_le := sum_abs_divisorTheta_betaSieveWeight_mul_le_of_admissible upper hP
    (isMultiplicativeOnDivisors_selbergH P)
    (fun p hp ↦ selbergH_nonneg_of_prime (Nat.prime_of_mem_primeFactors hp))
    (isOneSidedSieveDimension_selbergG P)
    (fun p hp ↦ selbergG_prime (Nat.prime_of_mem_primeFactors hp))
    hz (fun p hp ↦ lt_of_mem_primeFactors_sieveProd hp) hD_nn hβ hzD
  have hV_nn : 0 ≤ ∏ p ∈ P.primeFactors, (1 - 1 / (p : ℝ)) := by
    rw [← sieveV_def]
    exact sieveV_nonneg P
  calc sieveQuadraticU P lam
      = (∏ p ∈ P.primeFactors, (1 - 1 / (p : ℝ))) *
          ∑ δ ∈ P.divisors, divisorTheta lam δ ^ 2 / (δ.totient : ℝ) := h23
    _ ≤ (∏ p ∈ P.primeFactors, (1 - 1 / (p : ℝ))) *
          ∑ δ ∈ P.divisors, |divisorTheta lam δ| * selbergH δ :=
        mul_le_mul_of_nonneg_left (h25.trans_eq hsum_eq) hV_nn
    _ ≤ (∏ p ∈ P.primeFactors, (1 - 1 / (p : ℝ))) *
          (3 + 450 * Real.exp (2 * (30 / Real.log 2 + 1 / 2) + 4) ^ 5) :=
        mul_le_mul_of_nonneg_left hsum_le hV_nn
    _ = (3 + 450 * Real.exp (2 * (30 / Real.log 2 + 1 / 2) + 4) ^ 5) *
          ∏ p ∈ P.primeFactors, (1 - 1 / (p : ℝ)) := by ring

/-- Uniform upper bound on `sieveQuadraticU` for upper and lower beta-sieve weights when
$\beta \ge 8$ and $2 \le z \le D^{1 / (\beta + 1)}$, proved directly via Selberg's identity and
totient-sum bounds without passing through $W$. -/
theorem prop_betaSieve_sieveQuadraticU_le_via_selberg_identity {β : ℝ} (hβ : 8 ≤ β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (upper : Bool) (Pset : Set ℕ) (z D : ℝ),
        2 ≤ z → 0 ≤ D → z ≤ D ^ ((1 : ℝ) / (β + 1)) →
        sieveQuadraticU (sieveProd Pset z) (Nat.betaSieveWeight upper (sieveProd Pset z) D β) ≤
          C * ∏ p ∈ (sieveProd Pset z).primeFactors, (1 - 1 / (p : ℝ)) :=
  ⟨3 + 450 * Real.exp (2 * (30 / Real.log 2 + 1 / 2) + 4) ^ 5, by positivity,
    fun upper Pset z D hz hD hzD ↦
      sieveQuadraticU_betaSieveWeight_le_via_selberg_identity upper Pset hz hD hβ hzD⟩

/-- Direct Selberg proof of the uniform `sieveQuadraticU` bound for upper and lower beta-sieve
weights indexed over `sievePrimes Pset z` when $\beta \ge 8$ and
$2 \le z \le D^{1 / (\beta + 1)}$. -/
theorem prop_betaSieve_sieveQuadraticU_le_via_selberg_identity_sievePrimes {β : ℝ} (hβ : 8 ≤ β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (upper : Bool) (Pset : Set ℕ) (z D : ℝ),
        2 ≤ z → 0 ≤ D → z ≤ D ^ ((1 : ℝ) / (β + 1)) →
        sieveQuadraticU (sieveProd Pset z) (Nat.betaSieveWeight upper (sieveProd Pset z) D β) ≤
          C * ∏ p ∈ sievePrimes Pset z, (1 - 1 / (p : ℝ)) := by
  obtain ⟨C, hC, hU⟩ := prop_betaSieve_sieveQuadraticU_le_via_selberg_identity hβ
  refine ⟨C, hC, fun upper Pset z D hz hD hzD ↦ ?_⟩
  simpa only [primeFactors_sieveProd] using hU upper Pset z D hz hD hzD

/-! ### Non-Vacuity Concrete Witnesses -/

/-- Non-vacuity boundary witness instantiating `lemma_6_18` at `Pset = Set.univ`, $z = 2$,
$\beta = 8$, and $D = 2^9$. -/
theorem nonvacuity_lemma_6_18_two_pow_nine :
    ∃ C : ℝ, 0 < C ∧ ∀ upper : Bool,
      sieveQuadraticW (sieveProd Set.univ 2)
          (Nat.betaSieveWeight upper (sieveProd Set.univ 2) ((2 : ℝ) ^ 9) 8) ≤
        C * ∏ p ∈ (sieveProd Set.univ 2).primeFactors, (1 - 1 / (p : ℝ)) := by
  obtain ⟨C, hC, hW⟩ := lemma_6_18 (β := 8) (by norm_num)
  refine ⟨C, hC, fun upper ↦ hW upper Set.univ 2 ((2 : ℝ) ^ 9) (by norm_num) (by positivity) ?_⟩
  rw [show (2 : ℝ) ^ 9 = (2 : ℝ) ^ ((9 : ℕ) : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Non-vacuity boundary witness instantiating `prop_betaSieve_sieveQuadraticU_le` at
`Pset = Set.univ`, $z = 2$, $\beta = 8$, and $D = 2^9$. -/
theorem nonvacuity_prop_2_2_two_pow_nine :
    ∃ C : ℝ, 0 < C ∧ ∀ upper : Bool,
      sieveQuadraticU (sieveProd Set.univ 2)
          (Nat.betaSieveWeight upper (sieveProd Set.univ 2) ((2 : ℝ) ^ 9) 8) ≤
        C * ∏ p ∈ (sieveProd Set.univ 2).primeFactors, (1 - 1 / (p : ℝ)) := by
  obtain ⟨C, hC, hU⟩ := prop_betaSieve_sieveQuadraticU_le (β := 8) (by norm_num)
  refine ⟨C, hC, fun upper ↦ hU upper Set.univ 2 ((2 : ℝ) ^ 9) (by norm_num) (by positivity) ?_⟩
  rw [show (2 : ℝ) ^ 9 = (2 : ℝ) ^ ((9 : ℕ) : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Non-vacuity boundary witness instantiating
`prop_betaSieve_sieveQuadraticU_le_via_selberg_identity` at `Pset = Set.univ`, $z = 2$,
$\beta = 8$, and $D = 2^9$. -/
theorem nonvacuity_prop_2_2_selberg_two_pow_nine :
    ∃ C : ℝ, 0 < C ∧ ∀ upper : Bool,
      sieveQuadraticU (sieveProd Set.univ 2)
          (Nat.betaSieveWeight upper (sieveProd Set.univ 2) ((2 : ℝ) ^ 9) 8) ≤
        C * ∏ p ∈ (sieveProd Set.univ 2).primeFactors, (1 - 1 / (p : ℝ)) := by
  obtain ⟨C, hC, hU⟩ :=
    prop_betaSieve_sieveQuadraticU_le_via_selberg_identity (β := 8) (by norm_num)
  refine ⟨C, hC, fun upper ↦ hU upper Set.univ 2 ((2 : ℝ) ^ 9) (by norm_num) (by positivity) ?_⟩
  rw [show (2 : ℝ) ^ 9 = (2 : ℝ) ^ ((9 : ℕ) : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Non-trivial composite modulus non-vacuity witness at `Pset = Set.univ`, $z = 5$, $\beta = 8$,
$D = 5^9$, where $P(5) = 6 > 1$ and $\prod_{p \mid P(5)} (1 - 1/p) = 1/3 > 0$. -/
theorem nonvacuity_composite_five_pow_nine :
    sieveProd Set.univ 5 = 6 ∧
      (∏ p ∈ (sieveProd Set.univ 5).primeFactors, (1 - 1 / (p : ℝ))) = 1 / 3 ∧
      ∃ C : ℝ, 0 < C ∧ ∀ upper : Bool,
        sieveQuadraticU (sieveProd Set.univ 5)
            (Nat.betaSieveWeight upper (sieveProd Set.univ 5) ((5 : ℝ) ^ 9) 8) ≤
          C * ∏ p ∈ (sieveProd Set.univ 5).primeFactors, (1 - 1 / (p : ℝ)) ∧
        sieveQuadraticW (sieveProd Set.univ 5)
            (Nat.betaSieveWeight upper (sieveProd Set.univ 5) ((5 : ℝ) ^ 9) 8) ≤
          C * ∏ p ∈ (sieveProd Set.univ 5).primeFactors, (1 - 1 / (p : ℝ)) := by
  have hP6 : sieveProd Set.univ 5 = 6 := by
    rw [sieveProd_def, sievePrimes_univ_five]
    decide
  have hV3 : (∏ p ∈ (sieveProd Set.univ 5).primeFactors, (1 - 1 / (p : ℝ))) = 1 / 3 := by
    rw [primeFactors_sieveProd, sievePrimes_univ_five, Finset.prod_pair (by decide)]
    norm_num
  have hzD : (5 : ℝ) ≤ ((5 : ℝ) ^ 9) ^ ((1 : ℝ) / ((8 : ℝ) + 1)) := by
    rw [show (5 : ℝ) ^ 9 = (5 : ℝ) ^ ((9 : ℕ) : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  obtain ⟨CW, hCW, hW⟩ := lemma_6_18 (β := 8) (by norm_num)
  obtain ⟨CU, hCU, hU⟩ := prop_betaSieve_sieveQuadraticU_le (β := 8) (by norm_num)
  have hV_nn : 0 ≤ ∏ p ∈ (sieveProd Set.univ 5).primeFactors, (1 - 1 / (p : ℝ)) := by
    rw [hV3]; norm_num
  refine ⟨hP6, hV3, max CU CW, lt_of_lt_of_le hCU (le_max_left _ _), fun upper ↦ ?_⟩
  exact ⟨(hU upper Set.univ 5 ((5 : ℝ) ^ 9) (by norm_num) (by positivity) hzD).trans
      (mul_le_mul_of_nonneg_right (le_max_left CU CW) hV_nn),
    (hW upper Set.univ 5 ((5 : ℝ) ^ 9) (by norm_num) (by positivity) hzD).trans
      (mul_le_mul_of_nonneg_right (le_max_right CU CW) hV_nn)⟩

end Papers.arxiv_2607_05707
