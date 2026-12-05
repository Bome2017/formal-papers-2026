module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karsten Müller, "Gain Bounds for Diagonal
   Superelliptic Equations under the Strong ABC Conjecture", arXiv:2602.19061,
   https://arxiv.org/abs/2602.19061. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2602.19061/README.md.
-/

public import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.Prime

/-!
# Explicit ABC Triples, Radicals, and Gain-Bound Arithmetic

This file establishes under standard Lean axioms all exact integer equations, greatest common
divisors, prime-factorized radicals, and rational-exponent power inequalities underlying the
sharpness analysis for diagonal superelliptic gain bounds on the Reyssat (1987), de Weger (1985),
and Nitaj (1993) triples.

## Main declarations

* `reyssat_three_pow_eq`, `reyssat_eq`, `reyssat_radical_eq`,
  `reyssat_pow_ga_lt`, `reyssat_pow_ga_gt`,
  `reyssat_pow_gp_gt`, `reyssat_pow_gp_lt`,
  `reyssat_pow_q_gt`, `reyssat_pow_q_lt`:
  exact superelliptic identity, coprimality, radical value $15042$, and integer power bounds for
  the Reyssat triple $1 \cdot 23^5 = 109 \cdot 9^5 + 2$.
* `deWeger_eq`, `deWeger_termProd_eq`, `deWeger_termProd_ne_printed_approx`,
  `deWeger_radical_eq`, `deWeger_pow_gp_gt`, `deWeger_pow_gp_lt`,
  `deWeger_pow_ga_gt`, `deWeger_pow_ga_lt`,
  `deWeger_pow_q_gt`, `deWeger_pow_q_lt`,
  `deWeger_pow_gamin_lo`, `deWeger_pow_gamin_hi`:
  exact superelliptic identity, coprimality, radical value $53130$, and integer power bounds for
  the de Weger triple $23 \cdot 128^3 = 3087 \cdot 25^3 + 121$ and its structural lower bound.
* `nitajA`, `nitajK`, `nitajActualSum`, `nitaj_printed_eq_lt`, `nitaj_printed_eq_discrepancy`:
  parameters of the printed Nitaj expression and verification that
  $1 \cdot 2^{59} < (7^2 \cdot 41^2 \cdot 311^3) \cdot 1^{59} + (11^{16} \cdot 13^2 \cdot 79)$.
* `nitaj_actual_eq`, `nitaj_actual_radical_eq`, `nitaj_actual_pow_gp_gt_three`,
  `nitaj_second_eq`, `nitaj_second_radical_eq`, `nitaj_second_pow_gp_gt_three`,
  `nitaj_diag_eq`, `nitaj_diag_gcd_eq_one`, `nitaj_diag_radical_eq`,
  `nitaj_diag_pow_gp_gt_three`:
  genuine coprime superelliptic representations from Nitaj (1993) (both with $x = 1$ and with
  $(n, x, y) = (2, 7, 5)$) whose adapted power gains strictly exceed $3$.

## Source correspondence

* `Power_bound_superelliptic.tex`, Section 6.1 (lines 170–180):
  Reyssat triple parameters, radical, and numerical gain bounds.
* `Power_bound_superelliptic.tex`, Section 6.2 (lines 182–226):
  de Weger triple parameters, term product, radical, and comparison with the structural bound.
* `Power_bound_superelliptic.tex`, Section 1 (line 69) and
  Section 7.1 (lines 232–254):
  Nitaj $x = 1$ and $x, y \ge 2$ representations demonstrating why $x \ge 2$ is required for
  de Weger's method and why $G_p < 3$ can fail when $A, B$ are large.
-/

public section

open UniqueFactorizationMonoid

namespace Papers.arxiv_2602_19061

/-! ### Private Multiplicative Helpers for `UniqueFactorizationMonoid.radical` -/

private lemma radical_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    radical (a * b) = radical a * radical b :=
  UniqueFactorizationMonoid.radical_mul (Nat.coprime_iff_isRelPrime.mp hab)

private lemma radical_prime {p : ℕ} (hp : p.Prime) : radical p = p := by
  simpa using UniqueFactorizationMonoid.radical_of_prime hp.prime

private lemma radical_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    radical (p ^ k) = p := by
  simpa using UniqueFactorizationMonoid.radical_pow_of_prime hp.prime (Nat.one_le_iff_ne_zero.mp hk)

private lemma radical_cons_prime_pow {p k m r : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hcop : Nat.Coprime p m) (hm : radical m = r) :
    radical (p ^ k * m) = p * r := by
  rw [radical_mul_of_coprime (hcop.pow_left k), radical_prime_pow hp hk, hm]

private def radical_of_list : List (ℕ × ℕ) → Prop
  | [] => True
  | (p, k) :: rest =>
      p.Prime ∧ 1 ≤ k ∧ rest.Forall (fun q => p ≠ q.1) ∧ radical_of_list rest

private lemma coprime_foldr_of_prime {p : ℕ} (hp : p.Prime) :
    ∀ l : List (ℕ × ℕ),
      radical_of_list l →
      l.Forall (fun q => p ≠ q.1) →
      Nat.Coprime p (l.foldr (fun q acc => q.1 ^ q.2 * acc) 1)
  | [], _, _ => by simp [List.foldr]
  | [(q, m)], ⟨hq, _⟩, hne => by
      simp only [List.foldr, mul_one]
      simp only [List.Forall] at hne
      exact ((Nat.coprime_primes hp hq).mpr hne).pow_right m
  | (q, m) :: r :: rest, ⟨hq, _, _, hrest⟩, ⟨hne, hrest_ne⟩ => by
      simp only [List.foldr]
      exact (((Nat.coprime_primes hp hq).mpr hne).pow_right m).mul_right
        (coprime_foldr_of_prime hp (r :: rest) hrest hrest_ne)

private lemma radical_list_eq :
    ∀ l : List (ℕ × ℕ),
      radical_of_list l →
      radical (l.foldr (fun q acc => q.1 ^ q.2 * acc) 1) =
        l.foldr (fun q acc => q.1 * acc) 1
  | [], _ => by simp [List.foldr]
  | [(p, k)], ⟨hp, hk, _, _⟩ => by
      simp only [List.foldr, mul_one]
      exact radical_prime_pow hp hk
  | (p, k) :: q :: rest, ⟨hp, hk, hne, hrest⟩ => by
      have hcop := coprime_foldr_of_prime hp (q :: rest) hrest hne
      simp only [List.foldr] at hcop ⊢
      exact radical_cons_prime_pow hp hk hcop (radical_list_eq (q :: rest) hrest)

/-! ### The Reyssat Triple -/

/-- The Reyssat identity written in exponential form $2 + 3^{10} \cdot 109 = 23^5$. -/
theorem reyssat_three_pow_eq : 2 + 3 ^ 10 * 109 = 23 ^ 5 := by
  norm_num

/-- The Reyssat triple satisfies the diagonal superelliptic equation
$B y^n = A x^n + k$ with $(n, x, y, A, B, k) = (5, 9, 23, 109, 1, 2)$. -/
theorem reyssat_eq : 1 * 23 ^ 5 = 109 * 9 ^ 5 + 2 := by
  norm_num

/-- Coprimality condition $\gcd(\gcd(109 \cdot 9, 1 \cdot 23), 2) = 1$ for the Reyssat triple. -/
theorem reyssat_gcd_eq_one : Nat.gcd (Nat.gcd (109 * 9) (1 * 23)) 2 = 1 := by
  norm_num

/-- Exact term product $x y A B k = 9 \cdot 23 \cdot 109 \cdot 1 \cdot 2 = 45126$ for the Reyssat
triple. -/
theorem reyssat_termProd_eq : 9 * 23 * 109 * 1 * 2 = 45126 := by
  norm_num

/-- Prime-radical product $2 \cdot 3 \cdot 23 \cdot 109 = 15042$ for the Reyssat triple. -/
theorem reyssat_prime_prod_eq : 2 * 3 * 23 * 109 = 15042 := by
  norm_num

/-- Exact radical $\mathrm{rad}(9 \cdot 23 \cdot 109 \cdot 1 \cdot 2) = 15042$ for the Reyssat
triple. -/
theorem reyssat_radical_eq : radical (9 * 23 * 109 * 1 * 2) = 15042 := by
  have hfact :
      9 * 23 * 109 * 1 * 2 =
        [(2, 1), (3, 2), (23, 1), (109, 1)].foldr (fun q acc => q.1 ^ q.2 * acc) 1 := by
    norm_num [List.foldr]
  rw [hfact,
    radical_list_eq _ (by norm_num [radical_of_list, List.Forall])]
  norm_num [List.foldr]

/-- Integer power inequality $(1 \cdot 23^5)^2 < 45126^3$, witnessing that the Reyssat
approximation gain satisfies $G_a < 3 / 2 = 1.5$. -/
theorem reyssat_pow_ga_lt : (1 * 23 ^ 5) ^ 2 < 45126 ^ 3 := by
  norm_num

/-- Integer power inequality $45126^{73} < (1 \cdot 23^5)^{50}$, witnessing that the Reyssat
approximation gain satisfies $73 / 50 = 1.46 < G_a$. -/
theorem reyssat_pow_ga_gt : 45126 ^ 73 < (1 * 23 ^ 5) ^ 50 := by
  have h : (1 * 23 ^ 5) ^ 50 = 23 ^ 250 := by norm_num
  rw [h]
  norm_num

/-- Integer power inequality $15042^{111} < 45126^{100}$, witnessing that the Reyssat power gain
satisfies $111 / 100 = 1.11 < G_p$. -/
theorem reyssat_pow_gp_gt : 15042 ^ 111 < 45126 ^ 100 := by
  norm_num

/-- Integer power inequality $45126^{25} < 15042^{28}$, witnessing that the Reyssat power gain
satisfies $G_p < 28 / 25 = 1.12$. -/
theorem reyssat_pow_gp_lt : 45126 ^ 25 < 15042 ^ 28 := by
  norm_num

/-- Integer power inequality $45126 < 15042^3$, directly witnessing $G_p < 3$ for the Reyssat
triple. -/
theorem reyssat_pow_gp_lt_three : 45126 < 15042 ^ 3 := by
  norm_num

/-- Integer power inequality $15042^{81} < (1 \cdot 23^5)^{50}$, witnessing that the Reyssat
quality satisfies $81 / 50 = 1.62 < q$. -/
theorem reyssat_pow_q_gt : 15042 ^ 81 < (1 * 23 ^ 5) ^ 50 := by
  have h : (1 * 23 ^ 5) ^ 50 = 23 ^ 250 := by norm_num
  rw [h]
  norm_num

/-- Integer power inequality $(1 \cdot 23^5)^{46} < 15042^{75}$, witnessing that the Reyssat
quality satisfies $q < 75 / 46$. -/
theorem reyssat_pow_q_lt : (1 * 23 ^ 5) ^ 46 < 15042 ^ 75 := by
  have h : (1 * 23 ^ 5) ^ 46 = 23 ^ 230 := by norm_num
  rw [h]
  norm_num

/-! ### The de Weger Triple -/

/-- Prime-power factorization $3^2 \cdot 7^3 = 3087$ of the coefficient $A$ in the de Weger
triple. -/
theorem deWeger_A_eq : 3 ^ 2 * 7 ^ 3 = 3087 := by
  norm_num

/-- Prime-power factorization $11^2 = 121$ of the additive offset $k$ in the de Weger triple. -/
theorem deWeger_k_eq : 11 ^ 2 = 121 := by
  norm_num

/-- Evaluation $23 \cdot 128^3 = 48234496$ of the dominant term in the de Weger triple. -/
theorem deWeger_lhs_eq : 23 * 128 ^ 3 = 48234496 := by
  norm_num

/-- The de Weger triple satisfies the diagonal superelliptic equation
$23 \cdot 128^3 = 3087 \cdot 25^3 + 121$ with $(n, x, y, A, B, k) = (3, 25, 128, 3087, 23, 121)$. -/
theorem deWeger_eq : 23 * 128 ^ 3 = 3087 * 25 ^ 3 + 121 := by
  norm_num

/-- Coprimality condition $\gcd(\gcd(3087 \cdot 25, 23 \cdot 128), 121) = 1$ for the de Weger
triple. -/
theorem deWeger_gcd_eq_one : Nat.gcd (Nat.gcd (3087 * 25) (23 * 128)) 121 = 1 := by
  norm_num

/-- Exact term product $x y A B k = 25 \cdot 128 \cdot 3087 \cdot 23 \cdot 121 = 27491587200$ for
the de Weger triple. -/
theorem deWeger_termProd_eq : 25 * 128 * 3087 * 23 * 121 = 27491587200 := by
  norm_num

/-- Arithmetic discrepancy $25 \cdot 128 \cdot 3087 \cdot 23 \cdot 121 \neq 27478000000$ between
the exact de Weger term product and the printed rounding $2.7478 \times 10^{10}$. -/
theorem deWeger_termProd_ne_printed_approx : 25 * 128 * 3087 * 23 * 121 ≠ 27478000000 := by
  norm_num

/-- Product of distinct primes $2 \cdot 3 \cdot 5 \cdot 7 \cdot 11 \cdot 23 = 53130$ dividing the
de Weger term product. -/
theorem deWeger_prime_prod_eq : 2 * 3 * 5 * 7 * 11 * 23 = 53130 := by
  norm_num

/-- Exact radical $\mathrm{rad}(25 \cdot 128 \cdot 3087 \cdot 23 \cdot 121) = 53130$ for the
de Weger triple. -/
theorem deWeger_radical_eq : radical (25 * 128 * 3087 * 23 * 121) = 53130 := by
  have hfact :
      25 * 128 * 3087 * 23 * 121 =
        [(2, 7), (3, 2), (5, 2), (7, 3), (11, 2), (23, 1)].foldr
          (fun q acc => q.1 ^ q.2 * acc) 1 := by
    norm_num [List.foldr]
  rw [hfact,
    radical_list_eq _ (by norm_num [radical_of_list, List.Forall])]
  norm_num [List.foldr]

/-- Coefficient product $A B = 3087 \cdot 23 = 71001$ for the de Weger triple. -/
theorem deWeger_AB_eq : 3087 * 23 = 71001 := by
  norm_num

/-- Integer power inequality $53130^{11} < 27491587200^5$, witnessing that the de Weger power gain
satisfies $11 / 5 = 2.20 < G_p$. -/
theorem deWeger_pow_gp_gt : 53130 ^ 11 < 27491587200 ^ 5 := by
  norm_num

/-- Integer power inequality $27491587200^{43} < 53130^{95}$, witnessing that the de Weger power
gain satisfies $G_p < 95 / 43 < 2.21$. -/
theorem deWeger_pow_gp_lt : 27491587200 ^ 43 < 53130 ^ 95 := by
  norm_num

/-- Integer power inequality $27491587200^{25} < 48234496^{34}$, witnessing that the de Weger
approximation gain satisfies $25 / 34 < G_a$. -/
theorem deWeger_pow_ga_gt : 27491587200 ^ 25 < 48234496 ^ 34 := by
  norm_num

/-- Integer power inequality $48234496^{72} < 27491587200^{53}$, witnessing that the de Weger
approximation gain satisfies $G_a < 53 / 72$. -/
theorem deWeger_pow_ga_lt : 48234496 ^ 72 < 27491587200 ^ 53 := by
  norm_num

/-- Integer power inequality $53130^{13} < 48234496^8$, witnessing that the de Weger quality
satisfies $13 / 8 = 1.625 < q$. -/
theorem deWeger_pow_q_gt : 53130 ^ 13 < 48234496 ^ 8 := by
  norm_num

/-- Integer power inequality $48234496^{51} < 53130^{83}$, witnessing that the de Weger quality
satisfies $q < 83 / 51$. -/
theorem deWeger_pow_q_lt : 48234496 ^ 51 < 53130 ^ 83 := by
  norm_num

/-- Integer power inequality $48234496^{75} < 71001^{120}$, providing a rational upper bound
$G_{a,\min} < 12 / 25 = 0.48$ on the structural approximation-gain bound for the de Weger
parameters. -/
theorem deWeger_pow_gamin_lo : 48234496 ^ 75 < 71001 ^ 120 := by
  norm_num

/-- Integer power inequality $71001^{120} < 48234496^{76}$, providing a rational lower bound
$45 / 94 < G_{a,\min}$ on the structural approximation-gain bound for the de Weger parameters. -/
theorem deWeger_pow_gamin_hi : 71001 ^ 120 < 48234496 ^ 76 := by
  norm_num

/-! ### The Nitaj Case: Printed Discrepancy and Genuine $x = 1$ Witnesses -/

/-- The coefficient $A = 7^2 \cdot 41^2 \cdot 311^3 = 2477678547239$ in the Nitaj triple. -/
@[expose] def nitajA : ℕ := 7 ^ 2 * 41 ^ 2 * 311 ^ 3

/-- Definitional unfolding of `nitajA`. -/
theorem nitajA_def : nitajA = 7 ^ 2 * 41 ^ 2 * 311 ^ 3 :=
  rfl

/-- Decimal evaluation of `nitajA`. -/
@[simp, grind =]
theorem nitajA_val : nitajA = 2477678547239 := by
  norm_num [nitajA]

/-- The additive term $k = 11^{16} \cdot 13^2 \cdot 79 = 613474843408551921511$ in the Nitaj
triple. -/
@[expose] def nitajK : ℕ := 11 ^ 16 * 13 ^ 2 * 79

/-- Definitional unfolding of `nitajK`. -/
theorem nitajK_def : nitajK = 11 ^ 16 * 13 ^ 2 * 79 :=
  rfl

/-- Decimal evaluation of `nitajK`. -/
@[simp, grind =]
theorem nitajK_val : nitajK = 613474843408551921511 := by
  norm_num [nitajK]

/-- The actual sum $2 \cdot 3^3 \cdot 5^{23} \cdot 953 = 613474845886230468750$ of `nitajA` and
`nitajK` in Nitaj's 1993 high-quality ABC triple. -/
@[expose] def nitajActualSum : ℕ := 2 * 3 ^ 3 * 5 ^ 23 * 953

/-- Definitional unfolding of `nitajActualSum`. -/
theorem nitajActualSum_def : nitajActualSum = 2 * 3 ^ 3 * 5 ^ 23 * 953 :=
  rfl

/-- Decimal evaluation of `nitajActualSum`. -/
@[simp, grind =]
theorem nitajActualSum_val : nitajActualSum = 613474845886230468750 := by
  norm_num [nitajActualSum]

/-- Strict inequality $1 \cdot 2^{59} < \mathrm{nitajA} \cdot 1^{59} + \mathrm{nitajK}$, showing
that $1 \cdot 2^{59}$ is strictly smaller than the right-hand side of the printed Nitaj expression.
-/
theorem nitaj_printed_eq_lt : 1 * 2 ^ 59 < nitajA * 1 ^ 59 + nitajK := by
  norm_num [nitajA, nitajK]

/-- Arithmetic discrepancy $1 \cdot 2^{59} \neq \mathrm{nitajA} \cdot 1^{59} + \mathrm{nitajK}$
between the two sides of the printed Nitaj expression. -/
theorem nitaj_printed_eq_discrepancy : 1 * 2 ^ 59 ≠ nitajA * 1 ^ 59 + nitajK :=
  ne_of_lt nitaj_printed_eq_lt

/-- Exact ABC identity $\mathrm{nitajA} + \mathrm{nitajK} = \mathrm{nitajActualSum}$ for Nitaj's
triple $(7^2 \cdot 41^2 \cdot 311^3) + (11^{16} \cdot 13^2 \cdot 79) =
2 \cdot 3^3 \cdot 5^{23} \cdot 953$. -/
theorem nitaj_sum_eq_actualSum : nitajA + nitajK = nitajActualSum := by
  norm_num [nitajA, nitajK, nitajActualSum]

/-- Genuine $x = 1$ superelliptic representation
$(2 \cdot 5^{23} \cdot 953) \cdot 3^3 = \mathrm{nitajA} \cdot 1^3 + \mathrm{nitajK}$ of Nitaj's
triple with $(n, x, y, A, B, k) = (3, 1, 3, \mathrm{nitajA}, 2 \cdot 5^{23} \cdot 953,
\mathrm{nitajK})$. -/
theorem nitaj_actual_eq : (2 * 5 ^ 23 * 953) * 3 ^ 3 = nitajA * 1 ^ 3 + nitajK := by
  norm_num [nitajA, nitajK]

/-- Coprimality condition
$\gcd(\gcd(\mathrm{nitajA} \cdot 1, (2 \cdot 5^{23} \cdot 953) \cdot 3), \mathrm{nitajK}) = 1$ for
the genuine Nitaj $x = 1$ representation. -/
theorem nitaj_actual_gcd_eq_one :
    Nat.gcd (Nat.gcd (nitajA * 1) ((2 * 5 ^ 23 * 953) * 3)) nitajK = 1 := by
  norm_num [nitajA, nitajK]

/-- Product of distinct primes
$2 \cdot 3 \cdot 5 \cdot 7 \cdot 11 \cdot 13 \cdot 41 \cdot 79 \cdot 311 \cdot 953 =
28828335646110$ dividing the genuine Nitaj term product. -/
theorem nitaj_actual_prime_prod_eq :
    2 * 3 * 5 * 7 * 11 * 13 * 41 * 79 * 311 * 953 = 28828335646110 := by
  norm_num

/-- Exact radical $\mathrm{rad}(1 \cdot 3 \cdot \mathrm{nitajA} \cdot (2 \cdot 5^{23} \cdot 953)
\cdot \mathrm{nitajK}) = 28828335646110$ for the genuine Nitaj $x = 1$ representation. -/
theorem nitaj_actual_radical_eq :
    radical (1 * 3 * nitajA * (2 * 5 ^ 23 * 953) * nitajK) = 28828335646110 := by
  have hfact :
      1 * 3 * nitajA * (2 * 5 ^ 23 * 953) * nitajK =
        [(2, 1), (3, 1), (5, 23), (7, 2), (11, 16), (13, 2), (41, 2), (79, 1), (311, 3),
          (953, 1)].foldr (fun q acc => q.1 ^ q.2 * acc) 1 := by
    norm_num [nitajA, nitajK, List.foldr]
  rw [hfact,
    radical_list_eq _ (by norm_num [radical_of_list, List.Forall])]
  norm_num [List.foldr]

/-- Integer power inequality $28828335646110^3 < 1 \cdot 3 \cdot \mathrm{nitajA} \cdot
(2 \cdot 5^{23} \cdot 953) \cdot \mathrm{nitajK}$, showing that the genuine Nitaj $x = 1$
representation achieves adapted power gain $G_p > 3$. -/
theorem nitaj_actual_pow_gp_gt_three :
    28828335646110 ^ 3 < 1 * 3 * nitajA * (2 * 5 ^ 23 * 953) * nitajK := by
  norm_num [nitajA, nitajK]

/-- Tighter integer power inequality $28828335646110^{39} < (1 \cdot 3 \cdot \mathrm{nitajA} \cdot
(2 \cdot 5^{23} \cdot 953) \cdot \mathrm{nitajK})^{10}$, showing $39 / 10 = 3.9 < G_p$ on the
genuine Nitaj $x = 1$ representation. -/
theorem nitaj_actual_pow_gp_gt :
    28828335646110 ^ 39 < (1 * 3 * nitajA * (2 * 5 ^ 23 * 953) * nitajK) ^ 10 := by
  norm_num [nitajA, nitajK]

/-- Companion Nitaj (1993) $x = 1$ superelliptic representation
$(3^{22} \cdot 5^4) \cdot 2^8 = (7 \cdot 29^2 \cdot 31^8) \cdot 1^8 + 19 \cdot 1307$ with
$(n, x, y, A, B, k) = (8, 1, 2, 7 \cdot 29^2 \cdot 31^8, 3^{22} \cdot 5^4, 19 \cdot 1307)$, in
which the coefficient $A$ absorbs nearly the entire volume of $B y^n$. -/
theorem nitaj_second_eq :
    (3 ^ 22 * 5 ^ 4) * 2 ^ 8 = (7 * 29 ^ 2 * 31 ^ 8) * 1 ^ 8 + 19 * 1307 := by
  norm_num

/-- Coprimality condition
$\gcd(\gcd((7 \cdot 29^2 \cdot 31^8) \cdot 1, (3^{22} \cdot 5^4) \cdot 2), 19 \cdot 1307) = 1$ for
the companion Nitaj $x = 1$ representation. -/
theorem nitaj_second_gcd_eq_one :
    Nat.gcd (Nat.gcd ((7 * 29 ^ 2 * 31 ^ 8) * 1) ((3 ^ 22 * 5 ^ 4) * 2)) (19 * 1307) = 1 := by
  norm_num

/-- Product of distinct primes
$2 \cdot 3 \cdot 5 \cdot 7 \cdot 19 \cdot 29 \cdot 31 \cdot 1307 = 4688222070$ dividing the
companion Nitaj term product. -/
theorem nitaj_second_prime_prod_eq :
    2 * 3 * 5 * 7 * 19 * 29 * 31 * 1307 = 4688222070 := by
  norm_num

/-- Exact radical $\mathrm{rad}(1 \cdot 2 \cdot (7 \cdot 29^2 \cdot 31^8) \cdot
(3^{22} \cdot 5^4) \cdot (19 \cdot 1307)) = 4688222070$ for the companion Nitaj $x = 1$
representation. -/
theorem nitaj_second_radical_eq :
    radical (1 * 2 * (7 * 29 ^ 2 * 31 ^ 8) * (3 ^ 22 * 5 ^ 4) * (19 * 1307)) = 4688222070 := by
  have hfact :
      1 * 2 * (7 * 29 ^ 2 * 31 ^ 8) * (3 ^ 22 * 5 ^ 4) * (19 * 1307) =
        [(2, 1), (3, 22), (5, 4), (7, 1), (19, 1), (29, 2), (31, 8), (1307, 1)].foldr
          (fun q acc => q.1 ^ q.2 * acc) 1 := by
    norm_num [List.foldr]
  rw [hfact,
    radical_list_eq _ (by norm_num [radical_of_list, List.Forall])]
  norm_num [List.foldr]

/-- Integer power inequality $4688222070^3 < 1 \cdot 2 \cdot (7 \cdot 29^2 \cdot 31^8) \cdot
(3^{22} \cdot 5^4) \cdot (19 \cdot 1307)$, showing that the companion Nitaj $x = 1$ representation
also achieves adapted power gain $G_p > 3$. -/
theorem nitaj_second_pow_gp_gt_three :
    4688222070 ^ 3 < 1 * 2 * (7 * 29 ^ 2 * 31 ^ 8) * (3 ^ 22 * 5 ^ 4) * (19 * 1307) := by
  norm_num

/-- Diagonal superelliptic reorganization
$(2 \cdot 3^3 \cdot 5^{21} \cdot 953) \cdot 5^2 = (41^2 \cdot 311^3) \cdot 7^2 + \mathrm{nitajK}$
of Nitaj's triple with $(n, x, y, A, B, k) =
(2, 7, 5, 41^2 \cdot 311^3, 2 \cdot 3^3 \cdot 5^{21} \cdot 953, \mathrm{nitajK})$, showing that
even with $x, y \ge 2$ large coefficients $A, B$ permit $G_p > 3$. -/
theorem nitaj_diag_eq :
    (2 * 3 ^ 3 * 5 ^ 21 * 953) * 5 ^ 2 = (41 ^ 2 * 311 ^ 3) * 7 ^ 2 + nitajK := by
  norm_num [nitajK]

/-- Coprimality condition
$\gcd(\gcd((41^2 \cdot 311^3) \cdot 7, (2 \cdot 3^3 \cdot 5^{21} \cdot 953) \cdot 5),
\mathrm{nitajK}) = 1$ for the diagonal $(n, x, y) = (2, 7, 5)$ Nitaj representation. -/
theorem nitaj_diag_gcd_eq_one :
    Nat.gcd (Nat.gcd ((41 ^ 2 * 311 ^ 3) * 7) ((2 * 3 ^ 3 * 5 ^ 21 * 953) * 5)) nitajK = 1 := by
  norm_num [nitajK]

/-- Exact radical
$\mathrm{rad}(7 \cdot 5 \cdot (41^2 \cdot 311^3) \cdot (2 \cdot 3^3 \cdot 5^{21} \cdot 953) \cdot
\mathrm{nitajK}) = 28828335646110$ for the diagonal $(n, x, y) = (2, 7, 5)$ Nitaj representation. -/
theorem nitaj_diag_radical_eq :
    radical (7 * 5 * (41 ^ 2 * 311 ^ 3) * (2 * 3 ^ 3 * 5 ^ 21 * 953) * nitajK) =
      28828335646110 := by
  have hfact :
      7 * 5 * (41 ^ 2 * 311 ^ 3) * (2 * 3 ^ 3 * 5 ^ 21 * 953) * nitajK =
        [(2, 1), (3, 3), (5, 22), (7, 1), (11, 16), (13, 2), (41, 2), (79, 1), (311, 3),
          (953, 1)].foldr (fun q acc => q.1 ^ q.2 * acc) 1 := by
    norm_num [nitajK, List.foldr]
  rw [hfact,
    radical_list_eq _ (by norm_num [radical_of_list, List.Forall])]
  norm_num [List.foldr]

/-- Integer power inequality
$28828335646110^3 < 7 \cdot 5 \cdot (41^2 \cdot 311^3) \cdot (2 \cdot 3^3 \cdot 5^{21} \cdot 953)
\cdot \mathrm{nitajK}$, showing that the diagonal $(n, x, y) = (2, 7, 5)$ Nitaj representation
achieves adapted power gain $G_p > 3$ despite $x, y \ge 2$. -/
theorem nitaj_diag_pow_gp_gt_three :
    28828335646110 ^ 3 <
      7 * 5 * (41 ^ 2 * 311 ^ 3) * (2 * 3 ^ 3 * 5 ^ 21 * 953) * nitajK := by
  norm_num [nitajK]

end Papers.arxiv_2602_19061
