module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hacène Belbachir, "Inverse trigonometric
   and hyperbolic identities,series and products for Lucas sequences", arXiv:2610.24667,
   https://arxiv.org/abs/2610.24667. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_24667/README.md.
-/

public import Papers.arxiv_2610_24667.Preliminaries

/-!
# Inverse Trigonometric and Hyperbolic Identities Built on the Duplication Formula

This module formalizes the constant-numerator duplication family of Belbachir (`arXiv:2610.24667`),
establishing the unified two-term circular and hyperbolic inverse tangent identity with numerator
$2$, the resulting telescoping and alternating infinite series along arithmetic progressions, the
circular $\pi / 8$ characterizations, the finite and infinite radical-valued products, and the
paired quotient sum/difference identities for generalized Fibonacci and companion Lucas sequences
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_24667.dupJ`, `dupJPrime`: parity-dependent sequence selectors $j, j' \in
  \{1, 2\}$ governing the right-hand quotient $W_{j,k}(x) / W_{j',n}(x)$, together with explicit
  evaluations in terms of `genFib` and `genLucas` (`binetW_dupJ_div_dupJPrime_two`,
  `binetW_dupJ_div_dupJPrime_one`).
* `Papers.arxiv_2610_24667.rhoW`, `exp_artanh_two_div_binetW`, `rhoW_two_two_mul_of_even`,
  `rhoW_two_two_mul_of_odd`: radical quantity $\rho_{i,l}(x) = \sqrt{(W_{i,l}(x)+2)/(W_{i,l}(x)-2)}$
  and its even-index rational evaluations $W_{2,l}(x)/W_{1,l}(x)$ and $W_{1,l}(x)/W_{2,l}(x)$.
* `Papers.arxiv_2610_24667.invTrig_two_div_binetW_sub`: unified two-term duplication identity
  $T_\theta(2/W_{i,n-k}) - \eta\,T_\theta(2/W_{i,n+k}) = 2\,T_\theta(W_{j,k}/W_{j',n})$ for all
  $x > 0$ and $1 \le k < n$.
* `Papers.arxiv_2610_24667.hasSum_invTrig_dup_binetW`, `tsum_invTrig_dup_binetW`,
  `tsum_arctan_dup_binetW`, `binetW_eq_two_iff_of_one_le`, `binetW_one_two_eq_two_iff`,
  `binetW_eq_two_iff_eq_two_mul_sinh`, `tsum_arctan_dup_binetW_eq_pi_div_eight_iff_of_lt_one`,
  `exists_small_param_tsum_arctan_dup_eq_pi_div_eight_ne`, `not_small_param_pi_div_eight_iff`:
  infinite series evaluations, sharp $x > 0$ and $0 < x < 1$ characterizations of when the
  circular sum equals $\pi / 8$, and counterexamples to the $0 < x < 1$ exhaustion remark.
* `Papers.arxiv_2610_24667.prod_dup_binetW`, `prod_Icc_dup_binetW`, `hasProd_dup_binetW`,
  `tprod_dup_binetW`, `tendsto_prod_dup_binetW`: finite and infinite hyperbolic product evaluations
  in terms of $\rho_{i,l}(x)$.
* `Papers.arxiv_2610_24667.invTrig_binetW_sub_div_add_two`, `invTrig_binetW_div_add_add_two`,
  `invTrig_binetW_zpow_add`, `invTrig_binetW_sub_div_sub_two`, `invTrig_binetW_div_add_sub_two`,
  `invTrig_binetW_zpow_sub`, `invTrig_binetW_sub_div_eq_half`: sum, difference, and half-sum
  relations connecting $T_\theta((W_{1,n\pm k}/W_{1,n})^{\mp 1})$ and
  $T_\theta((W_{2,n\pm k}/W_{2,n})^{\mp 1})$ to constant-numerator terms $T_\theta(2/W_{2,m})$.

## Source correspondence

* `Trig1_arxiv_final.tex`, Section 6:
  * `\label{WZ}` and quotient reductions (`dupJ`, `dupJPrime`, `binetW_dupJ_div_dupJPrime_two`,
    `binetW_dupJ_div_dupJPrime_one`).
  * Theorem 6.1 `\label{T6}` (`invTrig_two_div_binetW_sub`).
  * Theorem 6.2 `\label{T7}` (`hasSum_invTrig_dup_binetW`, `tsum_invTrig_dup_binetW`) and circular
    $\pi / 8$ characterizations (`half_arctan_two_div_binetW`, `tsum_arctan_dup_binetW`,
    `half_arctan_two_div_binetW_eq_pi_div_eight_iff`, `binetW_eq_two_iff_of_one_le`,
    `tsum_arctan_dup_binetW_eq_pi_div_eight_iff_of_one_le`, `binetW_one_two_eq_two_iff`,
    `binetW_eq_two_iff_domRoot_pow`, `binetW_eq_two_iff_eq_two_mul_sinh`,
    `tsum_arctan_dup_binetW_eq_pi_div_eight_iff`,
    `tsum_arctan_dup_binetW_eq_pi_div_eight_iff_eq_two_mul_sinh`, `binetW_eq_two_iff_of_lt_one`,
    `tsum_arctan_dup_binetW_eq_pi_div_eight_iff_of_lt_one`,
    `exists_small_param_tsum_arctan_dup_eq_pi_div_eight_ne`, `not_small_param_pi_div_eight_iff`).
  * Radical definition $\rho_{i,l}$ (`rhoW`, `exp_artanh_two_div_binetW`,
    `rhoW_two_two_mul_of_even`, `rhoW_two_two_mul_of_odd`) and Corollary 6.3 `\label{C-dup}`
    (`prod_dup_binetW`, `prod_Icc_dup_binetW`, `hasProd_dup_binetW`, `tprod_dup_binetW`,
    `tendsto_prod_dup_binetW`).
  * Theorem 6.4 `\label{T8}` (`invTrig_binetW_sub_div_add_two`, `invTrig_binetW_div_add_add_two`,
    `invTrig_binetW_zpow_add`, `invTrig_binetW_sub_div_sub_two`, `invTrig_binetW_div_add_sub_two`,
    `invTrig_binetW_zpow_sub`) and `\label{dup1}` (`invTrig_binetW_sub_div_eq_half`).

## Formalization Notes

* `Trig1_arxiv_final.tex:240`: the prose remark after Theorem
  `\label{T7}` claims that for $0 < x < 1$ the circular sum equals $\pi/8$ solely when $i = 1$,
  $s + r = 2$, and $x^2 = 2\sqrt{2} - 2$. In fact every $l = s + r \ge 2$ with
  $(-1)^{l + i - 1} = 1$ admits a unique $x = 2\sinh(\log(1 + \sqrt{2}) / l) \in (0, 1)$
  achieving sum $\pi/8$ (`tsum_arctan_dup_binetW_eq_pi_div_eight_iff_of_lt_one`), refuted for
  $(i, \eta, s, r) = (2, 1, 2, 1)$ by `exists_small_param_tsum_arctan_dup_eq_pi_div_eight_ne` and
  `not_small_param_pi_div_eight_iff`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2610_24667

/-! ### Part 1: Sequence Selectors `dupJ`, `dupJPrime` and Radical Value `rhoW` -/

private lemma neg_one_zpow_sq_real (k : ℤ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
  rw [sq, ← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num

private lemma neg_one_zpow_eq_or (k : ℤ) : (-1 : ℝ) ^ k = 1 ∨ (-1 : ℝ) ^ k = -1 :=
  sq_eq_one_iff.mp (neg_one_zpow_sq_real k)

private lemma cast_neg_one_pow_natAbs (m : ℤ) :
    (((-1 : ℤ) ^ m.natAbs : ℤ) : ℝ) = (-1 : ℝ) ^ m := by
  rw [Int.cast_pow, Int.cast_neg, Int.cast_one, ← Int.coe_negOnePow ℝ m]
  rcases Int.even_or_odd m with hm | hm
  · rw [Int.negOnePow_even m hm, hm.neg_one_zpow]; norm_num
  · rw [Int.negOnePow_odd m hm, hm.neg_one_zpow]; norm_num

private lemma neg_one_pow_natAbs_eq_or (m : ℤ) :
    (-1 : ℤ) ^ m.natAbs = 1 ∨ (-1 : ℤ) ^ m.natAbs = -1 := by
  rcases Nat.even_or_odd m.natAbs with he | ho
  · exact Or.inl he.neg_one_pow
  · exact Or.inr ho.neg_one_pow

private lemma neg_one_pow_natAbs_eq_one_iff (m : ℤ) :
    (-1 : ℤ) ^ m.natAbs = 1 ↔ Even m := by
  rcases Int.even_or_odd m with hm | hm
  · have h := cast_neg_one_pow_natAbs m
    rw [hm.neg_one_zpow] at h
    have h1 : (-1 : ℤ) ^ m.natAbs = 1 := by exact_mod_cast h
    simp [h1, hm]
  · have h := cast_neg_one_pow_natAbs m
    rw [hm.neg_one_zpow] at h
    have hm1 : (-1 : ℤ) ^ m.natAbs = -1 := by exact_mod_cast h
    simp [hm1, Int.not_even_iff_odd.mpr hm]

private lemma neg_one_pow_natAbs_eq_neg_one_iff (m : ℤ) :
    (-1 : ℤ) ^ m.natAbs = -1 ↔ Odd m := by
  rw [← Int.not_even_iff_odd, ← neg_one_pow_natAbs_eq_one_iff]
  rcases neg_one_pow_natAbs_eq_or m with h | h <;> simp [h]

private lemma mul_neg_one_pow_natAbs_eq_one_iff (η k : ℤ) :
    η * (-1 : ℤ) ^ k.natAbs = 1 ↔ (η : ℝ) * (-1 : ℝ) ^ k = 1 := by
  rw [← cast_neg_one_pow_natAbs k]
  exact_mod_cast Iff.rfl

/-- Sequence selector $j \in \{1, 2\}$ for the duplication family: equal to $1$ when
$\eta (-1)^k = 1$ and $2$ otherwise. -/
def dupJ (η : ℤ) (k : ℤ) : ℕ :=
  if η * (-1 : ℤ) ^ k.natAbs = 1 then 1 else 2

/-- Definitional unfolding of `dupJ`. -/
theorem dupJ_def (η : ℤ) (k : ℤ) :
    dupJ η k = if η * (-1 : ℤ) ^ k.natAbs = 1 then 1 else 2 := by rfl

/-- Real-power characterization of `dupJ η k`. -/
theorem dupJ_eq_ite_real (η : ℤ) (k : ℤ) :
    dupJ η k = if (η : ℝ) * (-1 : ℝ) ^ k = 1 then 1 else 2 := by
  rw [dupJ_def]; split_ifs <;> simp_all [mul_neg_one_pow_natAbs_eq_one_iff]

/-- For all $\eta, k \in \mathbb{Z}$, the index `dupJ η k` is either $1$ or $2$. -/
theorem dupJ_eq_one_or_two (η : ℤ) (k : ℤ) : dupJ η k = 1 ∨ dupJ η k = 2 := by
  rw [dupJ_def]; split_ifs <;> simp

/-- When $\eta (-1)^k = 1$, `dupJ η k = 1`. -/
theorem dupJ_of_mul_eq_one {η k : ℤ} (h : (η : ℝ) * (-1 : ℝ) ^ k = 1) : dupJ η k = 1 := by
  rw [dupJ_eq_ite_real]; split_ifs; rfl

/-- When $\eta (-1)^k \neq 1$, `dupJ η k = 2`. -/
theorem dupJ_of_mul_ne_one {η k : ℤ} (h : (η : ℝ) * (-1 : ℝ) ^ k ≠ 1) : dupJ η k = 2 := by
  rw [dupJ_eq_ite_real]; split_ifs with h'
  · exact absurd h' h
  · rfl

/-- At $\eta = 1$ and even $k$, `dupJ 1 k = 1`. -/
theorem dupJ_one_of_even {k : ℤ} (hk : Even k) : dupJ 1 k = 1 :=
  dupJ_of_mul_eq_one (by rw [hk.neg_one_zpow]; norm_num)

/-- At $\eta = 1$ and odd $k$, `dupJ 1 k = 2`. -/
theorem dupJ_one_of_odd {k : ℤ} (hk : Odd k) : dupJ 1 k = 2 :=
  dupJ_of_mul_ne_one (by rw [hk.neg_one_zpow]; norm_num)

/-- At $\eta = -1$ and even $k$, `dupJ (-1) k = 2`. -/
theorem dupJ_neg_one_of_even {k : ℤ} (hk : Even k) : dupJ (-1) k = 2 :=
  dupJ_of_mul_ne_one (by rw [hk.neg_one_zpow]; norm_num)

/-- At $\eta = -1$ and odd $k$, `dupJ (-1) k = 1`. -/
theorem dupJ_neg_one_of_odd {k : ℤ} (hk : Odd k) : dupJ (-1) k = 1 :=
  dupJ_of_mul_eq_one (by rw [hk.neg_one_zpow]; norm_num)

/-- Evaluation `dupJ 1 1 = 2`. -/
@[simp, grind =] theorem dupJ_one_one : dupJ 1 1 = 2 := by rfl
/-- Evaluation `dupJ (-1) 1 = 1`. -/
@[simp, grind =] theorem dupJ_neg_one_one : dupJ (-1) 1 = 1 := by rfl
/-- Evaluation `dupJ 1 2 = 1`. -/
@[simp, grind =] theorem dupJ_one_two : dupJ 1 2 = 1 := by rfl
/-- Evaluation `dupJ (-1) 2 = 2`. -/
@[simp, grind =] theorem dupJ_neg_one_two : dupJ (-1) 2 = 2 := by rfl

/-- Companion denominator sequence selector $j' \in \{1, 2\}$ for the duplication family: equal to
`dupJ η k` when $i = 2$ and $3 - \mathrm{dupJ}(\eta, k)$ otherwise (in particular when $i = 1$). -/
def dupJPrime (i : ℕ) (η : ℤ) (k : ℤ) : ℕ :=
  if i = 2 then dupJ η k else 3 - dupJ η k

/-- Definitional unfolding of `dupJPrime`. -/
theorem dupJPrime_def (i : ℕ) (η : ℤ) (k : ℤ) :
    dupJPrime i η k = if i = 2 then dupJ η k else 3 - dupJ η k := by rfl

/-- At $i = 2$, `dupJPrime 2 η k = dupJ η k`. -/
@[simp, grind =] theorem dupJPrime_two (η : ℤ) (k : ℤ) : dupJPrime 2 η k = dupJ η k := by rfl

/-- At $i = 1$, `dupJPrime 1 η k = 3 - dupJ η k`. -/
@[simp, grind =] theorem dupJPrime_one (η : ℤ) (k : ℤ) : dupJPrime 1 η k = 3 - dupJ η k := by rfl

/-- For all $i \in \mathbb{N}$ and $\eta, k \in \mathbb{Z}$, `dupJPrime i η k` is $1$ or $2$. -/
theorem dupJPrime_eq_one_or_two (i : ℕ) (η : ℤ) (k : ℤ) :
    dupJPrime i η k = 1 ∨ dupJPrime i η k = 2 := by
  rw [dupJPrime_def]
  rcases dupJ_eq_one_or_two η k with h | h <;> split_ifs <;> omega

/-- Quotient representation of $W_{j,k}(x) / W_{j',n}(x)$ for $i = 2$: equal to $U_k(x) / U_n(x)$
when $\eta (-1)^k = 1$ and $V_k(x) / V_n(x)$ otherwise. -/
theorem binetW_dupJ_div_dupJPrime_two (x : ℝ) (η k n : ℤ) :
    binetW x (dupJ η k) k / binetW x (dupJPrime 2 η k) n =
      if (η : ℝ) * (-1 : ℝ) ^ k = 1 then genFib x k / genFib x n
      else genLucas x k / genLucas x n := by
  rw [dupJPrime_two, dupJ_eq_ite_real]
  split_ifs
  · rw [binetW_one_eq_sqrtDisc_mul_genFib, binetW_one_eq_sqrtDisc_mul_genFib,
      mul_div_mul_left _ _ (sqrtDisc_ne_zero x)]
  · rw [binetW_two_eq_genLucas, binetW_two_eq_genLucas]

/-- Quotient representation of $W_{j,k}(x) / W_{j',n}(x)$ for $i = 1$: equal to
$\delta(x) U_k(x) / V_n(x)$ when $\eta (-1)^k = 1$ and $V_k(x) / (\delta(x) U_n(x))$ otherwise. -/
theorem binetW_dupJ_div_dupJPrime_one (x : ℝ) (η k n : ℤ) :
    binetW x (dupJ η k) k / binetW x (dupJPrime 1 η k) n =
      if (η : ℝ) * (-1 : ℝ) ^ k = 1 then sqrtDisc x * genFib x k / genLucas x n
      else genLucas x k / (sqrtDisc x * genFib x n) := by
  rw [dupJPrime_one, dupJ_eq_ite_real]
  split_ifs
  · change binetW x 1 k / binetW x 2 n = _
    rw [binetW_one_eq_sqrtDisc_mul_genFib, binetW_two_eq_genLucas]
  · change binetW x 2 k / binetW x 1 n = _
    rw [binetW_two_eq_genLucas, binetW_one_eq_sqrtDisc_mul_genFib]

/-- Radical value $\rho_{i,l}(x) = \sqrt{(W_{i,l}(x) + 2) / (W_{i,l}(x) - 2)}$ governing the
hyperbolic products of the duplication family. -/
noncomputable def rhoW (x : ℝ) (i : ℕ) (l : ℤ) : ℝ :=
  √((binetW x i l + 2) / (binetW x i l - 2))

/-- Definitional unfolding of `rhoW`. -/
theorem rhoW_def (x : ℝ) (i : ℕ) (l : ℤ) :
    rhoW x i l = √((binetW x i l + 2) / (binetW x i l - 2)) := by rfl

/-- Strict positivity $\rho_{i,l}(x) > 0$ whenever $2 < W_{i,l}(x)$. -/
theorem rhoW_pos {x : ℝ} {i : ℕ} {l : ℤ} (h : 2 < binetW x i l) : 0 < rhoW x i l := by
  rw [rhoW_def]; exact Real.sqrt_pos_of_pos (div_pos (by linarith) (by linarith))

/-- Exponential identity $\exp(\mathrm{artanh}(2 / W_{i,l}(x))) = \rho_{i,l}(x)$ whenever
$2 < W_{i,l}(x)$. -/
theorem exp_artanh_two_div_binetW {x : ℝ} {i : ℕ} {l : ℤ} (h : 2 < binetW x i l) :
    Real.exp (Real.artanh (2 / binetW x i l)) = rhoW x i l := by
  have hW : 0 < binetW x i l := by linarith
  have hmem : 2 / binetW x i l ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [div_pos zero_lt_two hW], (div_lt_one hW).mpr h⟩
  rw [Real.exp_artanh hmem, rhoW_def]
  congr 1
  have hsub : binetW x i l - 2 ≠ 0 := by linarith
  field_simp [hW.ne', hsub]

/-- For $x > 0$ and even $l \ge 1$, $\rho_{2,2l}(x) = W_{2,l}(x) / W_{1,l}(x)$. -/
theorem rhoW_two_two_mul_of_even {x : ℝ} (hx : 0 < x) {l : ℤ} (hl : 1 ≤ l) (heven : Even l) :
    rhoW x 2 (2 * l) = binetW x 2 l / binetW x 1 l := by
  have h1 : 0 < binetW x 1 l := binetW_pos hx hl
  have h2 : 0 < binetW x 2 l := binetW_pos hx hl
  have hnum : binetW x 2 (2 * l) + 2 = binetW x 2 l ^ 2 := by
    have hsq := binetW_two_sq x l
    rw [heven.neg_one_zpow, mul_one] at hsq; linarith
  have hden : binetW x 2 (2 * l) - 2 = binetW x 1 l ^ 2 := by
    have hsq := binetW_one_sq x l
    rw [heven.neg_one_zpow, mul_one] at hsq; linarith
  rw [rhoW_def, hnum, hden, ← div_pow, Real.sqrt_sq (div_pos h2 h1).le]

/-- For $x > 0$ and odd $l \ge 1$, $\rho_{2,2l}(x) = W_{1,l}(x) / W_{2,l}(x)$. -/
theorem rhoW_two_two_mul_of_odd {x : ℝ} (hx : 0 < x) {l : ℤ} (hl : 1 ≤ l) (hodd : Odd l) :
    rhoW x 2 (2 * l) = binetW x 1 l / binetW x 2 l := by
  have h1 : 0 < binetW x 1 l := binetW_pos hx hl
  have h2 : 0 < binetW x 2 l := binetW_pos hx hl
  have hnum : binetW x 2 (2 * l) + 2 = binetW x 1 l ^ 2 := by
    have hsq := binetW_one_sq x l
    rw [hodd.neg_one_zpow] at hsq; linarith
  have hden : binetW x 2 (2 * l) - 2 = binetW x 2 l ^ 2 := by
    have hsq := binetW_two_sq x l
    rw [hodd.neg_one_zpow] at hsq; linarith
  rw [rhoW_def, hnum, hden, ← div_pow, Real.sqrt_sq (div_pos h1 h2).le]

/-! ### Part 2: Unified Constant-Numerator Duplication Identity -/

private lemma sign_eq_or_neg_of_mul_ne_one {η : ℤ} (hη : η = 1 ∨ η = -1) (k : ℤ)
    (hne : (η : ℝ) * (-1 : ℝ) ^ k ≠ 1) : (η : ℝ) = -((-1 : ℝ) ^ k) := by
  rcases hη with rfl | rfl <;> rcases neg_one_zpow_eq_or k with hk | hk <;> simp_all

private lemma dupJPrime_of_mul_eq_one {i : ℕ} (hi : i = 1 ∨ i = 2) {η k : ℤ}
    (h : (η : ℝ) * (-1 : ℝ) ^ k = 1) : dupJPrime i η k = 3 - i := by
  rw [dupJPrime_def, dupJ_of_mul_eq_one h]
  rcases hi with rfl | rfl <;> simp

private lemma dupJPrime_of_mul_ne_one {i : ℕ} (hi : i = 1 ∨ i = 2) {η k : ℤ}
    (h : (η : ℝ) * (-1 : ℝ) ^ k ≠ 1) : dupJPrime i η k = i := by
  rw [dupJPrime_def, dupJ_of_mul_ne_one h]
  rcases hi with rfl | rfl <;> simp

private lemma binetW_add_sub_eq_dup (x : ℝ) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) (n k : ℤ) :
    binetW x i (n + k) - (η : ℝ) * binetW x i (n - k) =
      binetW x (dupJPrime i η k) n * binetW x (dupJ η k) k := by
  by_cases hmul : (η : ℝ) * (-1 : ℝ) ^ k = 1
  · have hη_eq : (η : ℝ) = (-1 : ℝ) ^ k := by
      rcases neg_one_zpow_eq_or k with hk | hk <;> rw [hk] at hmul ⊢ <;> linarith
    rw [dupJ_of_mul_eq_one hmul, dupJPrime_of_mul_eq_one hi hmul]
    exact binetW_add_sub_of_eq_neg_one_pow x hi n k hη_eq
  · have hη_eq := sign_eq_or_neg_of_mul_ne_one hη k hmul
    rw [dupJ_of_mul_ne_one hmul, dupJPrime_of_mul_ne_one hi hmul]
    exact binetW_add_sub_of_eq_neg_neg_one_pow x i n k hη_eq

private lemma theta_real_eq {i : ℕ} (hi : i = 1 ∨ i = 2) (n k : ℤ) :
    (((-1 : ℤ) ^ (n - k + (i : ℤ) - 1).natAbs : ℤ) : ℝ) =
      -((-1 : ℝ) ^ (i : ℤ) * (-1 : ℝ) ^ (n - k)) := by
  rw [cast_neg_one_pow_natAbs, show n - k + (i : ℤ) - 1 = ((i : ℤ) - 1) + (n - k) by ring,
    zpow_add₀ (by norm_num)]
  rcases hi with rfl | rfl <;> norm_num

private lemma binetW_mul_add_four_eq_dup (x : ℝ) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) (n k : ℤ) :
    binetW x i (n + k) * binetW x i (n - k) +
        4 * (η : ℝ) * (((-1 : ℤ) ^ (n - k + (i : ℤ) - 1).natAbs : ℤ) : ℝ) =
      binetW x (dupJPrime i η k) n ^ 2 -
        (((-1 : ℤ) ^ (n - k + (i : ℤ) - 1).natAbs : ℤ) : ℝ) * binetW x (dupJ η k) k ^ 2 := by
  rw [theta_real_eq hi n k, binetW_add_mul_sub x i n k]
  by_cases hmul : (η : ℝ) * (-1 : ℝ) ^ k = 1
  · have hη_eq : (η : ℝ) = (-1 : ℝ) ^ k := by
      rcases neg_one_zpow_eq_or k with hk | hk <;> rw [hk] at hmul ⊢ <;> linarith
    rw [dupJ_of_mul_eq_one hmul, dupJPrime_of_mul_eq_one hi hmul, hη_eq]
    have hpow : (-1 : ℝ) ^ k * (-((-1 : ℝ) ^ (i : ℤ) * (-1 : ℝ) ^ (n - k))) =
        -((-1 : ℝ) ^ (i : ℤ) * (-1 : ℝ) ^ n) := by
      have hn : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ k := by
        rw [← zpow_add₀ (by norm_num), sub_add_cancel]
      rw [hn]; ring
    linear_combination binetW_sq_sub_four_mul hi x n + 4 * hpow
  · have hη_eq := sign_eq_or_neg_of_mul_ne_one hη k hmul
    rw [dupJ_of_mul_ne_one hmul, dupJPrime_of_mul_ne_one hi hmul, hη_eq]
    linear_combination (-1 : ℝ) ^ (i : ℤ) * (-1 : ℝ) ^ (n - k) * (-binetW_two_sq_sub_one_sq x k)

private lemma binetW_lt_binetW_of_sign_le {x : ℝ} (hx : 0 < x) {j j' : ℕ} {l m : ℤ}
    (hl : 0 ≤ l) (hlm : l < m)
    (hsign : (-1 : ℝ) ^ ((j : ℤ) + l) ≤ (-1 : ℝ) ^ ((j' : ℤ) + m)) :
    binetW x j l < binetW x j' m := by
  have hα := one_lt_domRoot hx
  have hα0 := domRoot_pos x
  rcases neg_one_zpow_eq_or ((j : ℤ) + l) with hjl | hjl <;>
    rcases neg_one_zpow_eq_or ((j' : ℤ) + m) with hj'm | hj'm
  · have hprod_gt : 1 < domRoot x ^ (l + m) := one_lt_zpow₀ hα (by omega)
    have hprod_pos : 0 < domRoot x ^ (l + m) := zpow_pos hα0 (l + m)
    have hfac : 0 < 1 - 1 / domRoot x ^ (l + m) := by
      linarith [(div_lt_one hprod_pos).mpr hprod_gt]
    have hdiff : binetW x j' m - binetW x j l =
        (domRoot x ^ m - domRoot x ^ l) * (1 - 1 / domRoot x ^ (l + m)) := by
      rw [binetW_def, binetW_def, hjl, hj'm, one_mul, one_mul, zpow_add₀ hα0.ne', zpow_neg,
        zpow_neg]
      have hl0 := zpow_ne_zero l hα0.ne'; have hm0 := zpow_ne_zero m hα0.ne'
      field_simp; ring
    linarith [mul_pos (sub_pos.mpr (zpow_lt_zpow_right₀ hα hlm)) hfac]
  · linarith [hsign, hjl, hj'm]
  · rw [binetW_def, binetW_def, hjl, hj'm]
    have hlt_pow : domRoot x ^ l < domRoot x ^ m := zpow_lt_zpow_right₀ hα hlm
    linarith [zpow_pos hα0 (-l), zpow_pos hα0 (-m)]
  · rw [binetW_def, binetW_def, hjl, hj'm]
    have hlt_pow : domRoot x ^ l < domRoot x ^ m := zpow_lt_zpow_right₀ hα hlm
    have hlt_inv : domRoot x ^ (-m) < domRoot x ^ (-l) :=
      zpow_lt_zpow_right₀ hα (by omega)
    linarith

private lemma binetW_dupJ_lt_dupJPrime_of_neg_one {x : ℝ} (hx : 0 < x) {i : ℕ}
    (hi : i = 1 ∨ i = 2) (η : ℤ) {n k : ℤ} (hk : 1 ≤ k) (hkn : k < n)
    (hθ : (-1 : ℤ) ^ (n - k + (i : ℤ) - 1).natAbs = -1) :
    binetW x (dupJ η k) k < binetW x (dupJPrime i η k) n := by
  have hodd : Odd (n - k + (i : ℤ) - 1) := (neg_one_pow_natAbs_eq_neg_one_iff _).mp hθ
  have heven : Even ((i : ℤ) + (n - k)) := by
    rcases hodd with ⟨d, hd⟩; exact ⟨d + 1, by omega⟩
  refine binetW_lt_binetW_of_sign_le hx (by omega) hkn ?_
  by_cases hmul : (η : ℝ) * (-1 : ℝ) ^ k = 1
  · rw [dupJ_of_mul_eq_one hmul, dupJPrime_of_mul_eq_one hi hmul, Nat.cast_one]
    have hpar : Even (((3 - i : ℕ) : ℤ) + n - (1 + k)) := by
      rcases heven with ⟨d, hd⟩
      rcases hi with rfl | rfl
      · exact ⟨d, by push_cast; omega⟩
      · exact ⟨d - 1, by push_cast; omega⟩
    rcases hpar with ⟨d, hd⟩
    have heq : (-1 : ℝ) ^ (((3 - i : ℕ) : ℤ) + n) = (-1 : ℝ) ^ (1 + k) := by
      rw [show ((3 - i : ℕ) : ℤ) + n = (1 + k) + 2 * d by omega,
        zpow_add₀ (by norm_num), zpow_mul]; norm_num
    rw [heq]
  · rw [dupJ_of_mul_ne_one hmul, dupJPrime_of_mul_ne_one hi hmul]
    rcases heven with ⟨d, hd⟩
    have heq : (-1 : ℝ) ^ ((i : ℤ) + n) = (-1 : ℝ) ^ (((2 : ℕ) : ℤ) + k) := by
      rw [show (i : ℤ) + n = (((2 : ℕ) : ℤ) + k) + 2 * (d - 1) by push_cast; omega,
        zpow_add₀ (by norm_num), zpow_mul]; norm_num
    rw [heq]

private lemma binetW_dupJ_lt_dupJPrime_of_eta_one {x : ℝ} (hx : 0 < x) {i : ℕ}
    (hi : i = 1 ∨ i = 2) {n k : ℤ} (hk : 1 ≤ k) (hkn : k < n)
    (hθ : (-1 : ℤ) ^ (n - k + (i : ℤ) - 1).natAbs = 1) :
    binetW x (dupJ 1 k) k < binetW x (dupJPrime i 1 k) n := by
  have heven : Even (n - k + (i : ℤ) - 1) := (neg_one_pow_natAbs_eq_one_iff _).mp hθ
  refine binetW_lt_binetW_of_sign_le hx (by omega) hkn ?_
  rcases Int.even_or_odd k with hk_even | hk_odd
  · rw [dupJ_one_of_even hk_even,
      dupJPrime_of_mul_eq_one hi (by rw [hk_even.neg_one_zpow]; norm_num), Nat.cast_one]
    have h1 : Odd ((1 : ℤ) + k) := by
      rcases hk_even with ⟨d, rfl⟩; exact ⟨d, by ring⟩
    have h2 : Even (((3 - i : ℕ) : ℤ) + n) := by
      rcases heven with ⟨d, hd⟩; rcases hk_even with ⟨e, he⟩
      rcases hi with rfl | rfl
      · exact ⟨d + e + 1, by push_cast; omega⟩
      · exact ⟨d + e, by push_cast; omega⟩
    rw [h1.neg_one_zpow, h2.neg_one_zpow]; norm_num
  · rw [dupJ_one_of_odd hk_odd,
      dupJPrime_of_mul_ne_one hi (by rw [hk_odd.neg_one_zpow]; norm_num)]
    have h1 : Odd (((2 : ℕ) : ℤ) + k) := by
      rcases hk_odd with ⟨d, rfl⟩; exact ⟨d + 1, by push_cast; ring⟩
    have h2 : Even ((i : ℤ) + n) := by
      rcases heven with ⟨d, hd⟩; rcases hk_odd with ⟨e, he⟩
      exact ⟨d + e + 1, by omega⟩
    rw [h1.neg_one_zpow, h2.neg_one_zpow]; norm_num

/-- **Unified constant-numerator two-term duplication identity.** For $x > 0$, $i \in \{1, 2\}$,
$\eta \in \{1, -1\}$, and integers $1 \le k < n$, putting $\theta = (-1)^{n-k+i-1}$,
$j = \mathrm{dupJ}(\eta, k)$, and $j' = \mathrm{dupJPrime}(i, \eta, k)$, one has
$T_\theta(2 / W_{i,n-k}(x)) - \eta\,T_\theta(2 / W_{i,n+k}(x)) =
2\,T_\theta(W_{j,k}(x) / W_{j',n}(x))$. -/
theorem invTrig_two_div_binetW_sub {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {n k : ℤ} (hk : 1 ≤ k) (hkn : k < n) :
    invTrig ((-1 : ℤ) ^ (n - k + (i : ℤ) - 1).natAbs) (2 / binetW x i (n - k)) -
        (η : ℝ) * invTrig ((-1 : ℤ) ^ (n - k + (i : ℤ) - 1).natAbs) (2 / binetW x i (n + k)) =
      2 * invTrig ((-1 : ℤ) ^ (n - k + (i : ℤ) - 1).natAbs)
        (binetW x (dupJ η k) k / binetW x (dupJPrime i η k) n) := by
  let θ : ℤ := (-1 : ℤ) ^ (n - k + (i : ℤ) - 1).natAbs
  have hθ_or : θ = 1 ∨ θ = -1 := neg_one_pow_natAbs_eq_or _
  have hWnk : 0 < binetW x i (n - k) := binetW_pos hx (by omega)
  have hWnpk : 0 < binetW x i (n + k) := binetW_pos hx (by omega)
  have hWjk : 0 < binetW x (dupJ η k) k := binetW_pos hx hk
  have hWj'n : 0 < binetW x (dupJPrime i η k) n := binetW_pos hx (by omega)
  have hnum := binetW_add_sub_eq_dup x hi hη n k
  have hden := binetW_mul_add_four_eq_dup x hi hη n k
  change invTrig θ (2 / binetW x i (n - k)) - (η : ℝ) * invTrig θ (2 / binetW x i (n + k)) =
    2 * invTrig θ (binetW x (dupJ η k) k / binetW x (dupJPrime i η k) n)
  change binetW x i (n + k) * binetW x i (n - k) + 4 * (η : ℝ) * (θ : ℝ) =
    binetW x (dupJPrime i η k) n ^ 2 - (θ : ℝ) * binetW x (dupJ η k) k ^ 2 at hden
  by_cases hcase : θ = 1 ∧ η = -1
  · rcases hcase with ⟨hθ1, rfl⟩
    rw [hθ1] at hden ⊢
    simp only [invTrig_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add]
    refine arctan_add_eq_two_mul_arctan_of_pos (div_pos zero_lt_two hWnk)
      (div_pos zero_lt_two hWnpk) (div_pos hWjk hWj'n) ?_
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hnum hden
    have h1 : 2 / binetW x i (n - k) + 2 / binetW x i (n + k) =
        2 * (binetW x (dupJPrime i (-1) k) n * binetW x (dupJ (-1) k) k) /
          (binetW x i (n - k) * binetW x i (n + k)) := by
      rw [div_add_div _ _ hWnk.ne' hWnpk.ne']; congr 1; linarith
    have h2 : 1 - (binetW x (dupJ (-1) k) k / binetW x (dupJPrime i (-1) k) n) ^ 2 =
        (binetW x (dupJPrime i (-1) k) n ^ 2 - binetW x (dupJ (-1) k) k ^ 2) /
          binetW x (dupJPrime i (-1) k) n ^ 2 := by
      rw [div_pow, one_sub_div (pow_ne_zero 2 hWj'n.ne')]
    have h3 : 1 - 2 / binetW x i (n - k) * (2 / binetW x i (n + k)) =
        (binetW x (dupJPrime i (-1) k) n ^ 2 - binetW x (dupJ (-1) k) k ^ 2) /
          (binetW x i (n - k) * binetW x i (n + k)) := by
      rw [div_mul_div_comm, one_sub_div (mul_ne_zero hWnk.ne' hWnpk.ne')]; congr 1; linarith
    rw [h1, h2, h3]
    field_simp [hWnk.ne', hWnpk.ne', hWj'n.ne']
  · have hab : AdmissibleAdd θ η (2 / binetW x i (n - k)) (2 / binetW x i (n + k)) := by
      rcases hθ_or with hθ1 | hθm1
      · have hη1 : η = 1 := by rcases hη with rfl | rfl <;> tauto
        rw [hθ1, hη1, admissibleAdd_one_iff]
        refine ⟨fun _ ↦ ?_, fun h ↦ by omega⟩
        linarith [mul_pos (div_pos zero_lt_two hWnk) (div_pos zero_lt_two hWnpk)]
      · rw [hθm1, admissibleAdd_neg_one_iff]
        have hodd : Odd (n - k + (i : ℤ) - 1) := (neg_one_pow_natAbs_eq_neg_one_iff _).mp hθm1
        have he1 : Even ((i : ℤ) + (n - k)) := by rcases hodd with ⟨d, hd⟩; exact ⟨d + 1, by omega⟩
        have he2 : Even ((i : ℤ) + (n + k)) := by
          rcases he1 with ⟨d, hd⟩; exact ⟨d + k, by omega⟩
        have hgt1 : 2 < binetW x i (n - k) := two_lt_binetW_of_even hx (by omega) he1
        have hgt2 : 2 < binetW x i (n + k) := two_lt_binetW_of_even hx (by omega) he2
        exact ⟨by rw [abs_of_pos (div_pos zero_lt_two hWnk), div_lt_one hWnk]; exact hgt1,
          by rw [abs_of_pos (div_pos zero_lt_two hWnpk), div_lt_one hWnpk]; exact hgt2⟩
    have ht_lt : |binetW x (dupJ η k) k / binetW x (dupJPrime i η k) n| < 1 := by
      rw [abs_of_pos (div_pos hWjk hWj'n), div_lt_one hWj'n]
      rcases hθ_or with hθ1 | hθm1
      · have hη1 : η = 1 := by rcases hη with rfl | rfl <;> tauto
        subst hη1; exact binetW_dupJ_lt_dupJPrime_of_eta_one hx hi hk hkn hθ1
      · exact binetW_dupJ_lt_dupJPrime_of_neg_one hx hi η hk hkn hθm1
    rw [invTrig_sub_mul_eq hθ_or hη hab, two_mul_invTrig hθ_or ht_lt]
    congr 1
    have ht2_lt : (binetW x (dupJ η k) k / binetW x (dupJPrime i η k) n) ^ 2 < 1 := by
      simpa using sq_lt_sq.mpr (show |binetW x (dupJ η k) k / binetW x (dupJPrime i η k) n| < |1|
        by simpa using ht_lt)
    have h1mt : 0 < 1 - (θ : ℝ) *
        (binetW x (dupJ η k) k / binetW x (dupJPrime i η k) n) ^ 2 := by
      rcases hθ_or with h1 | hm1
      · rw [h1]; norm_num; linarith
      · rw [hm1]; norm_num; positivity
    have hnum_div : 2 / binetW x i (n - k) - (η : ℝ) * (2 / binetW x i (n + k)) =
        2 * (binetW x (dupJPrime i η k) n * binetW x (dupJ η k) k) /
          (binetW x i (n - k) * binetW x i (n + k)) := by
      rw [mul_div_assoc', div_sub_div _ _ hWnk.ne' hWnpk.ne']; congr 1; linarith
    have hden_div : 1 + (η : ℝ) * (θ : ℝ) * (2 / binetW x i (n - k)) *
        (2 / binetW x i (n + k)) =
        (binetW x (dupJPrime i η k) n ^ 2 - (θ : ℝ) * binetW x (dupJ η k) k ^ 2) /
          (binetW x i (n - k) * binetW x i (n + k)) := by
      have heq : (η : ℝ) * (θ : ℝ) * (2 / binetW x i (n - k)) * (2 / binetW x i (n + k)) =
          4 * (η : ℝ) * (θ : ℝ) / (binetW x i (n - k) * binetW x i (n + k)) := by ring
      rw [heq, one_add_div (mul_ne_zero hWnk.ne' hWnpk.ne')]; congr 1; linarith
    have hrhs_den : 1 - (θ : ℝ) *
        (binetW x (dupJ η k) k / binetW x (dupJPrime i η k) n) ^ 2 =
        (binetW x (dupJPrime i η k) n ^ 2 - (θ : ℝ) * binetW x (dupJ η k) k ^ 2) /
          binetW x (dupJPrime i η k) n ^ 2 := by
      rw [div_pow, mul_div_assoc', one_sub_div (pow_ne_zero 2 hWj'n.ne')]
    have hden_pos : 0 < binetW x (dupJPrime i η k) n ^ 2 -
        (θ : ℝ) * binetW x (dupJ η k) k ^ 2 := by
      have hmul_pos := mul_pos (sq_pos_of_pos hWj'n) h1mt
      rw [hrhs_den, mul_div_cancel₀ _ (pow_ne_zero 2 hWj'n.ne')] at hmul_pos
      exact hmul_pos
    rw [hnum_div, hden_div, div_div_div_cancel_right₀ (mul_ne_zero hWnk.ne' hWnpk.ne'),
      hrhs_den]
    field_simp [hWj'n.ne', hden_pos.ne']

/-! ### Part 3: Duplication Series and Circular $\pi / 8$ Characterizations -/

private lemma theta_prog_eq {s r i : ℕ} (hs : 1 ≤ s) (hi : i = 1 ∨ i = 2) (m : ℕ) :
    (-1 : ℤ) ^ (((2 * s * (m + 1) + r : ℕ) : ℤ) - (s : ℤ) + (i : ℤ) - 1).natAbs =
      (-1 : ℤ) ^ (s + r + i - 1) := by
  have hi1 : 1 ≤ s + r + i := by rcases hi with rfl | rfl <;> omega
  have hsub : ((2 * s * (m + 1) + r : ℕ) : ℤ) - (s : ℤ) + (i : ℤ) - 1 =
      ((2 * (s * m) + (s + r + i - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_add (2 * (s * m)), Nat.cast_sub hi1]; push_cast; ring
  rw [hsub, Int.natAbs_natCast, pow_add, pow_mul]; norm_num

/-- **Infinite series built on the duplication formula (`HasSum`).** For $x > 0$,
$i \in \{1, 2\}$, $\eta \in \{1, -1\}$, $s \ge 1$, and $r \in \mathbb{N}$ (in particular
$0 \le r < 2s$), putting $\theta = (-1)^{s+r+i-1}$, $j = \mathrm{dupJ}(\eta, s)$, and
$j' = \mathrm{dupJPrime}(i, \eta, s)$,
$\sum_{m=0}^\infty \eta^m\,T_\theta(W_{j,s}(x) / W_{j',2s(m+1)+r}(x)) =
\frac{1}{2}\,T_\theta(2 / W_{i,s+r}(x))$. -/
theorem hasSum_invTrig_dup_binetW {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {s r : ℕ} (hs : 1 ≤ s) :
    HasSum
      (fun m : ℕ ↦ (η : ℝ) ^ m *
        invTrig ((-1 : ℤ) ^ (s + r + i - 1))
          (binetW x (dupJ η s) s /
            binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ)))
      ((1 / 2 : ℝ) *
        invTrig ((-1 : ℤ) ^ (s + r + i - 1)) (2 / binetW x i ((s + r : ℕ) : ℤ))) := by
  let θ : ℤ := (-1 : ℤ) ^ (s + r + i - 1)
  let g0 : ℕ → ℝ := fun k ↦
    (1 / 2 : ℝ) * invTrig θ (2 / binetW x i ((2 * s * k + (s + r) : ℕ) : ℤ))
  let f : ℕ → ℝ := fun
    | 0 => 0
    | k + 1 => g0 k
  have hg0 : Summable g0 :=
    (summable_invTrig_const_div_binetW hx (i := i) θ 2 (a := 2 * s) (by omega) (s + r)).mul_left
      (1 / 2 : ℝ)
  have hf : Summable f := (summable_nat_add_iff 1).mp hg0
  have htel := hasSum_sign_sub_one hη hf
  have hf1 : f 1 = (1 / 2 : ℝ) * invTrig θ (2 / binetW x i ((s + r : ℕ) : ℤ)) := by
    change g0 0 = _; simp [g0]
  rw [hf1] at htel
  refine htel.congr_fun fun m ↦ ?_
  change (η : ℝ) ^ m *
      invTrig θ (binetW x (dupJ η s) s /
        binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ)) =
    (η : ℝ) ^ m * (g0 m - (η : ℝ) * g0 (m + 1))
  congr 1
  have hstep := invTrig_two_div_binetW_sub hx hi hη
    (n := ((2 * s * (m + 1) + r : ℕ) : ℤ)) (k := (s : ℤ))
    (by exact_mod_cast hs) (by exact_mod_cast (show s < 2 * s * (m + 1) + r by nlinarith))
  rw [theta_prog_eq hs hi m] at hstep
  have hidx1 : ((2 * s * (m + 1) + r : ℕ) : ℤ) - (s : ℤ) =
      ((2 * s * m + (s + r) : ℕ) : ℤ) := by push_cast; ring
  have hidx2 : ((2 * s * (m + 1) + r : ℕ) : ℤ) + (s : ℤ) =
      ((2 * s * (m + 1) + (s + r) : ℕ) : ℤ) := by push_cast; ring
  rw [hidx1, hidx2] at hstep
  dsimp only [g0, θ]
  linarith

/-- **`tsum` form of the infinite series built on the duplication formula.** -/
theorem tsum_invTrig_dup_binetW {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {s r : ℕ} (hs : 1 ≤ s) :
    (∑' m : ℕ, (η : ℝ) ^ m *
      invTrig ((-1 : ℤ) ^ (s + r + i - 1))
        (binetW x (dupJ η s) s /
          binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ))) =
      (1 / 2 : ℝ) *
        invTrig ((-1 : ℤ) ^ (s + r + i - 1)) (2 / binetW x i ((s + r : ℕ) : ℤ)) :=
  (hasSum_invTrig_dup_binetW hx hi hη hs).tsum_eq

/-- Reciprocal-argument rewrite on the circular side: for $x > 0$ and $l \ge 1$,
$\frac{1}{2}\arctan(2 / W_{i,l}(x)) = \frac{\pi}{4} - \frac{1}{2}\arctan(W_{i,l}(x) / 2)$. -/
theorem half_arctan_two_div_binetW {x : ℝ} (hx : 0 < x) (i : ℕ) {l : ℤ} (hl : 1 ≤ l) :
    (1 / 2 : ℝ) * Real.arctan (2 / binetW x i l) =
      Real.pi / 4 - (1 / 2 : ℝ) * Real.arctan (binetW x i l / 2) := by
  have hW : 0 < binetW x i l := binetW_pos hx hl
  have hinv : 2 / binetW x i l = (binetW x i l / 2)⁻¹ := (inv_div _ _).symm
  rw [hinv, Real.arctan_inv_of_pos (div_pos hW zero_lt_two)]; ring

/-- Circular specialization of `tsum_invTrig_dup_binetW`: when $(-1)^{s+r+i-1} = 1$, the series
sum equals $\frac{\pi}{4} - \frac{1}{2}\arctan(W_{i,s+r}(x) / 2)$. -/
theorem tsum_arctan_dup_binetW {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {s r : ℕ} (hs : 1 ≤ s)
    (hθ : (-1 : ℤ) ^ (s + r + i - 1) = 1) :
    (∑' m : ℕ, (η : ℝ) ^ m *
      Real.arctan (binetW x (dupJ η s) s /
        binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ))) =
      Real.pi / 4 - (1 / 2 : ℝ) * Real.arctan (binetW x i ((s + r : ℕ) : ℤ) / 2) := by
  have h := tsum_invTrig_dup_binetW (r := r) hx hi hη hs
  rw [hθ] at h
  simp only [invTrig_one] at h
  rw [h, half_arctan_two_div_binetW hx i (by exact_mod_cast (show 1 ≤ s + r by omega))]

/-- For $x > 0$ and $l \ge 1$, $\frac{1}{2}\arctan(2 / W_{i,l}(x)) = \frac{\pi}{8}$ if and only if
$W_{i,l}(x) = 2$. -/
theorem half_arctan_two_div_binetW_eq_pi_div_eight_iff {x : ℝ} (hx : 0 < x) (i : ℕ)
    {l : ℤ} (hl : 1 ≤ l) :
    (1 / 2 : ℝ) * Real.arctan (2 / binetW x i l) = Real.pi / 8 ↔ binetW x i l = 2 := by
  have hW : 0 < binetW x i l := binetW_pos hx hl
  have heq : (1 / 2 : ℝ) * Real.arctan (2 / binetW x i l) = Real.pi / 8 ↔
      Real.arctan (2 / binetW x i l) = Real.pi / 4 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq, Real.arctan_eq_pi_div_four, div_eq_one_iff_eq hW.ne', eq_comm]

/-- Parameter characterization for $x \ge 1$: among $i \in \{1, 2\}$, $s \ge 1$, and
$r \in \mathbb{N}$, the condition $W_{i,s+r}(x) = 2$ holds if and only if $i = 2$, $s = 1$,
$r = 0$, and $x = 2$ (the Pell–Lucas parameter). -/
theorem binetW_eq_two_iff_of_one_le {x : ℝ} (hx : 1 ≤ x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {s r : ℕ} (hs : 1 ≤ s) :
    binetW x i ((s + r : ℕ) : ℤ) = 2 ↔ i = 2 ∧ s = 1 ∧ r = 0 ∧ x = 2 := by
  refine ⟨fun hW ↦ ?_, ?_⟩
  · rcases hi with rfl | rfl
    · have hmono := binetW_mono_of_one_le hx (Or.inl rfl) (m := 1)
        (n := ((s + r : ℕ) : ℤ)) le_rfl (by omega)
      rw [binetW_one_one] at hmono
      have hgt : 2 < sqrtDisc x := by
        have hsq : (2 : ℝ) ^ 2 < sqrtDisc x ^ 2 := by rw [sq_sqrtDisc]; nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 (sqrtDisc_pos x).le hsq
      linarith
    · by_cases hsr : s + r = 1
      · have hs1 : s = 1 := by omega
        have hr0 : r = 0 := by omega
        subst hs1 hr0
        simpa using hW
      · have h2le : (2 : ℤ) ≤ ((s + r : ℕ) : ℤ) := by omega
        have hmono := binetW_mono_of_one_le hx (Or.inr rfl) (m := 2)
          (n := ((s + r : ℕ) : ℤ)) (by omega) h2le
        have hW2 : binetW x 2 2 = x ^ 2 + 2 := by
          have hrec := binetW_add_one x 2 1
          norm_num [binetW_two_one, binetW_two_zero] at hrec
          linarith
        linarith [show (3 : ℝ) ≤ x ^ 2 + 2 by nlinarith]
  · rintro ⟨rfl, rfl, rfl, rfl⟩; simp

/-- For $x \ge 1$ on the circular branch $(-1)^{s+r+i-1} = 1$, the duplication series equals
$\pi / 8$ if and only if $i = 2$, $s = 1$, $r = 0$, and $x = 2$. -/
theorem tsum_arctan_dup_binetW_eq_pi_div_eight_iff_of_one_le {x : ℝ} (hx : 1 ≤ x)
    {i : ℕ} (hi : i = 1 ∨ i = 2) {η : ℤ} (hη : η = 1 ∨ η = -1) {s r : ℕ}
    (hs : 1 ≤ s) (hθ : (-1 : ℤ) ^ (s + r + i - 1) = 1) :
    (∑' m : ℕ, (η : ℝ) ^ m *
      Real.arctan (binetW x (dupJ η s) s /
        binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ))) = Real.pi / 8 ↔
      i = 2 ∧ s = 1 ∧ r = 0 ∧ x = 2 := by
  have hx0 : 0 < x := by linarith
  have h := tsum_invTrig_dup_binetW (r := r) hx0 hi hη hs
  rw [hθ] at h; simp only [invTrig_one] at h
  rw [h, half_arctan_two_div_binetW_eq_pi_div_eight_iff hx0 i
    (by exact_mod_cast (show 1 ≤ s + r by omega)),
    binetW_eq_two_iff_of_one_le hx hi hs]

/-- Small-parameter $\pi / 8$ characterization at $(i, s + r) = (1, 2)$: for $x > 0$,
$W_{1,2}(x) = 2$ if and only if $x^2 = 2\sqrt{2} - 2$ (which automatically implies $x < 1$). -/
theorem binetW_one_two_eq_two_iff {x : ℝ} (hx : 0 < x) :
    binetW x 1 2 = 2 ↔ x ^ 2 = 2 * √2 - 2 := by
  have hW12 : binetW x 1 2 = x * sqrtDisc x := by
    have hrec := binetW_add_one x 1 1
    norm_num [binetW_one_one, binetW_one_zero] at hrec
    exact hrec
  rw [hW12]
  have hpos : 0 ≤ x * sqrtDisc x := mul_nonneg hx.le (sqrtDisc_pos x).le
  have hsq_eight : (2 * (√2 : ℝ)) ^ 2 = 8 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  constructor
  · intro h
    have hsq : (x * sqrtDisc x) ^ 2 = 4 := by rw [h]; norm_num
    rw [mul_pow, sq_sqrtDisc] at hsq
    have hquad : (x ^ 2 + 2) ^ 2 = (2 * √2) ^ 2 := by linarith
    have heq := (sq_eq_sq₀ (by positivity) (by positivity)).mp hquad
    linarith
  · intro hx2
    have hquad : (x ^ 2 + 2) ^ 2 = 8 := by
      have : x ^ 2 + 2 = 2 * √2 := by linarith
      rw [this, hsq_eight]
    have hprod_sq : (x * sqrtDisc x) ^ 2 = 2 ^ 2 := by
      rw [mul_pow, sq_sqrtDisc]; linarith
    exact (sq_eq_sq₀ hpos zero_le_two).mp hprod_sq

private lemma domRoot_sub_inv_eq (x : ℝ) : domRoot x - (domRoot x)⁻¹ = x := by
  have h := conjRoot_eq_neg_inv_domRoot x
  nth_rw 1 [domRoot_def]
  linarith

private lemma odd_add_of_circular {i s r : ℕ} (hi : i = 1 ∨ i = 2)
    (hθ : (-1 : ℤ) ^ (s + r + i - 1) = 1) : Odd ((i : ℤ) + ((s + r : ℕ) : ℤ)) := by
  rcases Nat.even_or_odd (s + r + i - 1) with ⟨d, hd⟩ | ho
  · refine ⟨d, ?_⟩
    have hcast : ((s + r + i - 1 : ℕ) : ℤ) = (d : ℤ) + (d : ℤ) := by exact_mod_cast hd
    rcases hi with rfl | rfl <;> omega
  · exfalso
    rw [ho.neg_one_pow] at hθ
    omega

private lemma log_one_add_sqrt_two_pos : 0 < Real.log (1 + √2) := by
  refine Real.log_pos ?_
  linarith [Real.sqrt_pos.mpr zero_lt_two]

private lemma one_add_sqrt_two_inv : (1 + √2 : ℝ)⁻¹ = √2 - 1 :=
  inv_eq_of_mul_eq_one_right (by nlinarith [Real.sq_sqrt zero_le_two])

private lemma two_mul_sinh_half_log_one_add_sqrt_two_lt_one :
    2 * Real.sinh (Real.log (1 + √2) / 2) < 1 := by
  set y : ℝ := Real.log (1 + √2) / 2
  have hy : 0 < y := div_pos log_one_add_sqrt_two_pos zero_lt_two
  have hpos : 0 ≤ 2 * Real.sinh y := (two_mul_sinh_pos hy).le
  have hexp : Real.exp (2 * y) = 1 + √2 := by
    rw [show 2 * y = Real.log (1 + √2) by dsimp [y]; ring, Real.exp_log (by positivity)]
  have hexp_neg : Real.exp (-(2 * y)) = √2 - 1 := by
    rw [Real.exp_neg, hexp, one_add_sqrt_two_inv]
  have hsq : (2 * Real.sinh y) ^ 2 = 2 * √2 - 2 := by
    rw [Real.sinh_eq]
    have h1 : (Real.exp y - Real.exp (-y)) ^ 2 =
        Real.exp (2 * y) + Real.exp (-(2 * y)) - 2 := by
      have ha : Real.exp y ^ 2 = Real.exp (2 * y) := by rw [sq, ← Real.exp_add, two_mul]
      have hb : Real.exp (-y) ^ 2 = Real.exp (-(2 * y)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hab : Real.exp y * Real.exp (-y) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination ha + hb - 2 * hab
    rw [show 2 * ((Real.exp y - Real.exp (-y)) / 2) = Real.exp y - Real.exp (-y) by ring,
      h1, hexp, hexp_neg]
    ring
  have hsqrt8 : 2 * √2 < 3 := by
    have hsq2 : (2 * √2) ^ 2 < 3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq2
  have hsq1 : (2 * Real.sinh y) ^ 2 < 1 ^ 2 := by linarith
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq1

/-- General $x > 0$ dominant-root characterization of $W_{i,s+r}(x) = 2$ on the circular branch
$(-1)^{s+r+i-1} = 1$: holds if and only if $\alpha(x)^{s+r} = 1 + \sqrt{2}$. -/
theorem binetW_eq_two_iff_domRoot_pow {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {s r : ℕ} (hs : 1 ≤ s) (hθ : (-1 : ℤ) ^ (s + r + i - 1) = 1) :
    binetW x i ((s + r : ℕ) : ℤ) = 2 ↔ domRoot x ^ (s + r) = 1 + √2 := by
  have hodd := odd_add_of_circular hi hθ
  set u : ℝ := domRoot x ^ (s + r)
  have hu1 : 1 < u := one_lt_pow₀ (one_lt_domRoot hx) (by omega)
  have hu0 : 0 < u := lt_trans zero_lt_one hu1
  have hW : binetW x i ((s + r : ℕ) : ℤ) = u - u⁻¹ := by
    rw [binetW_def, hodd.neg_one_zpow, zpow_neg, zpow_natCast]; change u + -1 * u⁻¹ = u - u⁻¹; ring
  rw [hW]
  constructor
  · intro h
    have hquad : (u - 1) ^ 2 = (√2) ^ 2 := by
      have hmul : u * (u - u⁻¹) = u * 2 := by rw [h]
      rw [mul_sub, mul_inv_cancel₀ hu0.ne'] at hmul
      rw [Real.sq_sqrt zero_le_two]
      linarith
    have heq := (sq_eq_sq₀ (by linarith) (Real.sqrt_nonneg 2)).mp hquad
    linarith
  · intro hu_eq
    have hsq : (u - 1) ^ 2 = 2 := by rw [hu_eq, add_sub_cancel_left, Real.sq_sqrt zero_le_two]
    have hmul : u ^ 2 - 2 * u - 1 = 0 := by linarith
    field_simp [hu0.ne']
    linarith

/-- General $x > 0$ parameter characterization of $W_{i,s+r}(x) = 2$ on the circular branch
$(-1)^{s+r+i-1} = 1$: holds if and only if $x = 2\sinh(\log(1 + \sqrt{2}) / (s + r))$. -/
theorem binetW_eq_two_iff_eq_two_mul_sinh {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {s r : ℕ} (hs : 1 ≤ s) (hθ : (-1 : ℤ) ^ (s + r + i - 1) = 1) :
    binetW x i ((s + r : ℕ) : ℤ) = 2 ↔
      x = 2 * Real.sinh (Real.log (1 + √2) / ((s + r : ℕ) : ℝ)) := by
  rw [binetW_eq_two_iff_domRoot_pow hx hi hs hθ]
  set y : ℝ := Real.log (1 + √2) / ((s + r : ℕ) : ℝ)
  have hsl : (0 : ℝ) < ((s + r : ℕ) : ℝ) := by exact_mod_cast (show 0 < s + r by omega)
  constructor
  · intro hpow
    have hlog := congr_arg Real.log hpow
    rw [Real.log_pow] at hlog
    have hα_log : Real.log (domRoot x) = y := by
      dsimp [y]
      rw [eq_div_iff hsl.ne']
      linarith
    have hα : domRoot x = Real.exp y := by
      rw [← Real.exp_log (domRoot_pos x), hα_log]
    have hsub := domRoot_sub_inv_eq x
    rw [hα] at hsub
    rw [Real.sinh_eq, Real.exp_neg]
    linarith
  · intro hx_eq
    rw [hx_eq, domRoot_two_mul_sinh, ← Real.exp_nat_mul]
    dsimp [y]
    rw [mul_div_cancel₀ _ hsl.ne', Real.exp_log (by positivity)]

/-- General $x > 0$ dominant-root characterization of the $\pi/8$ duplication sum evaluation:
for $(-1)^{s+r+i-1} = 1$, the circular `\label{T7}` series equals $\pi/8$ if and only if
$\alpha(x)^{s+r} = 1 + \sqrt{2}$. -/
theorem tsum_arctan_dup_binetW_eq_pi_div_eight_iff {x : ℝ} (hx : 0 < x) {i : ℕ}
    (hi : i = 1 ∨ i = 2) {η : ℤ} (hη : η = 1 ∨ η = -1) {s r : ℕ} (hs : 1 ≤ s)
    (hθ : (-1 : ℤ) ^ (s + r + i - 1) = 1) :
    (∑' m : ℕ, (η : ℝ) ^ m *
      Real.arctan (binetW x (dupJ η s) s /
        binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ))) = Real.pi / 8 ↔
      domRoot x ^ (s + r) = 1 + √2 := by
  have h := tsum_invTrig_dup_binetW (r := r) hx hi hη hs
  rw [hθ] at h; simp only [invTrig_one] at h
  rw [h, half_arctan_two_div_binetW_eq_pi_div_eight_iff hx i
    (by exact_mod_cast (show 1 ≤ s + r by omega)),
    binetW_eq_two_iff_domRoot_pow hx hi hs hθ]

/-- General $x > 0$ parameter characterization of the $\pi/8$ duplication sum evaluation: for
$(-1)^{s+r+i-1} = 1$, the circular `\label{T7}` series equals $\pi/8$ if and only if
$x = 2\sinh(\log(1 + \sqrt{2}) / (s + r))$. -/
theorem tsum_arctan_dup_binetW_eq_pi_div_eight_iff_eq_two_mul_sinh {x : ℝ} (hx : 0 < x) {i : ℕ}
    (hi : i = 1 ∨ i = 2) {η : ℤ} (hη : η = 1 ∨ η = -1) {s r : ℕ} (hs : 1 ≤ s)
    (hθ : (-1 : ℤ) ^ (s + r + i - 1) = 1) :
    (∑' m : ℕ, (η : ℝ) ^ m *
      Real.arctan (binetW x (dupJ η s) s /
        binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ))) = Real.pi / 8 ↔
      x = 2 * Real.sinh (Real.log (1 + √2) / ((s + r : ℕ) : ℝ)) := by
  have h := tsum_invTrig_dup_binetW (r := r) hx hi hη hs
  rw [hθ] at h; simp only [invTrig_one] at h
  rw [h, half_arctan_two_div_binetW_eq_pi_div_eight_iff hx i
    (by exact_mod_cast (show 1 ≤ s + r by omega)),
    binetW_eq_two_iff_eq_two_mul_sinh hx hi hs hθ]

/-- Sharp $0 < x < 1$ characterization of $W_{i,s+r}(x) = 2$ on the circular branch
$(-1)^{s+r+i-1} = 1$: holds if and only if $s + r \ge 2$ and
$x = 2\sinh(\log(1 + \sqrt{2}) / (s + r))$. -/
theorem binetW_eq_two_iff_of_lt_one {x : ℝ} (hx : 0 < x) (hx1 : x < 1) {i : ℕ}
    (hi : i = 1 ∨ i = 2) {s r : ℕ} (hs : 1 ≤ s) (hθ : (-1 : ℤ) ^ (s + r + i - 1) = 1) :
    binetW x i ((s + r : ℕ) : ℤ) = 2 ↔
      2 ≤ s + r ∧ x = 2 * Real.sinh (Real.log (1 + √2) / ((s + r : ℕ) : ℝ)) := by
  rw [binetW_eq_two_iff_eq_two_mul_sinh hx hi hs hθ]
  refine ⟨fun hx_eq ↦ ⟨?_, hx_eq⟩, fun h ↦ h.2⟩
  by_contra hlt
  have hsr1 : s + r = 1 := by omega
  rw [hsr1, Nat.cast_one, div_one, Real.sinh_eq, Real.exp_log (by positivity), Real.exp_neg,
    Real.exp_log (by positivity), one_add_sqrt_two_inv] at hx_eq
  linarith

/-- Sharp $0 < x < 1$ characterization of the $\pi/8$ duplication sum evaluation on the circular
branch $(-1)^{s+r+i-1} = 1$: holds if and only if $s + r \ge 2$ and
$x = 2\sinh(\log(1 + \sqrt{2}) / (s + r))$ (covering infinitely many solutions with
$s + r \ge 3$ omitted in the line 240 remark of `Trig1_arxiv_final.tex`). -/
theorem tsum_arctan_dup_binetW_eq_pi_div_eight_iff_of_lt_one {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    {i : ℕ} (hi : i = 1 ∨ i = 2) {η : ℤ} (hη : η = 1 ∨ η = -1) {s r : ℕ} (hs : 1 ≤ s)
    (hθ : (-1 : ℤ) ^ (s + r + i - 1) = 1) :
    (∑' m : ℕ, (η : ℝ) ^ m *
      Real.arctan (binetW x (dupJ η s) s /
        binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ))) = Real.pi / 8 ↔
      2 ≤ s + r ∧ x = 2 * Real.sinh (Real.log (1 + √2) / ((s + r : ℕ) : ℝ)) := by
  have h := tsum_invTrig_dup_binetW (r := r) hx hi hη hs
  rw [hθ] at h; simp only [invTrig_one] at h
  rw [h, half_arctan_two_div_binetW_eq_pi_div_eight_iff hx i
    (by exact_mod_cast (show 1 ≤ s + r by omega)),
    binetW_eq_two_iff_of_lt_one hx hx1 hi hs hθ]

/-- Counterexample refuting the $0 < x < 1$ exhaustion remark at
`Trig1_arxiv_final.tex:240`: taking
$(x, i, \eta, s, r) = (2\sinh(\log(1 + \sqrt{2}) / 3), 2, 1, 2, 1)$ satisfies all standing and
circular hypotheses ($0 < x < 1$, $1 \le s$, $r < 2s$, $(-1)^{s+r+i-1} = 1$) and gives series sum
$\pi / 8$, yet $i \neq 1$ and $s + r \neq 2$. -/
theorem exists_small_param_tsum_arctan_dup_eq_pi_div_eight_ne :
    ∃ (x : ℝ) (i : ℕ) (η : ℤ) (s r : ℕ),
      0 < x ∧ x < 1 ∧ (i = 1 ∨ i = 2) ∧ (η = 1 ∨ η = -1) ∧ 1 ≤ s ∧ r < 2 * s ∧
        (-1 : ℤ) ^ (s + r + i - 1) = 1 ∧
        (∑' m : ℕ, (η : ℝ) ^ m *
          Real.arctan (binetW x (dupJ η s) s /
            binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ))) = Real.pi / 8 ∧
        ¬(i = 1 ∧ s + r = 2 ∧ x ^ 2 = 2 * √2 - 2) := by
  let x : ℝ := 2 * Real.sinh (Real.log (1 + √2) / 3)
  have hx0 : 0 < x := two_mul_sinh_pos (div_pos log_one_add_sqrt_two_pos (by norm_num))
  have hle : Real.log (1 + √2) / 3 ≤ Real.log (1 + √2) / 2 :=
    div_le_div_of_nonneg_left log_one_add_sqrt_two_pos.le (by norm_num) (by norm_num)
  have hx1 : x < 1 := by
    have hs : 2 * Real.sinh (Real.log (1 + √2) / 3) ≤ 2 * Real.sinh (Real.log (1 + √2) / 2) := by
      rw [Real.sinh_eq, Real.sinh_eq]
      linarith [Real.exp_le_exp.mpr hle, Real.exp_le_exp.mpr (neg_le_neg hle)]
    exact lt_of_le_of_lt hs two_mul_sinh_half_log_one_add_sqrt_two_lt_one
  refine ⟨x, 2, 1, 2, 1, hx0, hx1, Or.inr rfl, Or.inl rfl, by omega, by omega, by decide, ?_,
    fun h ↦ by omega⟩
  exact (tsum_arctan_dup_binetW_eq_pi_div_eight_iff_eq_two_mul_sinh hx0 (Or.inr rfl)
    (Or.inl rfl) (s := 2) (r := 1) (by omega) (by decide)).mpr (by norm_num [x])

/-- Universal negation of the $0 < x < 1$ exhaustion remark at
`Trig1_arxiv_final.tex:240`. -/
theorem not_small_param_pi_div_eight_iff :
    ¬∀ (x : ℝ) (i : ℕ) (η : ℤ) (s r : ℕ),
      0 < x → x < 1 → (i = 1 ∨ i = 2) → (η = 1 ∨ η = -1) → 1 ≤ s → r < 2 * s →
        (-1 : ℤ) ^ (s + r + i - 1) = 1 →
        ((∑' m : ℕ, (η : ℝ) ^ m *
          Real.arctan (binetW x (dupJ η s) s /
            binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ))) = Real.pi / 8 ↔
          i = 1 ∧ s + r = 2 ∧ x ^ 2 = 2 * √2 - 2) := by
  intro h
  rcases exists_small_param_tsum_arctan_dup_eq_pi_div_eight_ne with
    ⟨x, i, η, s, r, hx0, hx1, hi, hη, hs, hr, hθ, hsum, hne⟩
  exact hne ((h x i η s r hx0 hx1 hi hη hs hr hθ).mp hsum)

/-! ### Part 4: Finite and Infinite Hyperbolic Products -/

private lemma two_lt_binetW_prog_of_neg_one {x : ℝ} (hx : 0 < x) {i s r : ℕ}
    (hs : 1 ≤ s) (hi : i = 1 ∨ i = 2) (hθ : (-1 : ℤ) ^ (s + r + i - 1) = -1) (N : ℕ) :
    2 < binetW x i ((2 * s * N + s + r : ℕ) : ℤ) := by
  have hi1 : 1 ≤ s + r + i := by rcases hi with rfl | rfl <;> omega
  have hodd_nat : Odd (s + r + i - 1) := by
    rcases Nat.even_or_odd (s + r + i - 1) with he | ho
    · exfalso; rw [he.neg_one_pow] at hθ; omega
    · exact ho
  have heven : Even ((i : ℤ) + ((2 * s * N + s + r : ℕ) : ℤ)) := by
    rcases hodd_nat with ⟨d, hd⟩
    have hd_int : (s : ℤ) + r + i - 1 = 2 * (d : ℤ) + 1 := by
      have hcast := congr_arg (Nat.cast (R := ℤ)) hd
      rw [Nat.cast_sub hi1] at hcast
      push_cast at hcast; linarith
    exact ⟨(s : ℤ) * N + d + 1, by push_cast; linarith⟩
  exact two_lt_binetW_of_even hx (by omega) heven

private lemma dup_arg_abs_lt_one {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    (η : ℤ) {s r : ℕ} (hs : 1 ≤ s) (hθ : (-1 : ℤ) ^ (s + r + i - 1) = -1) (m : ℕ) :
    |binetW x (dupJ η s) s /
      binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ)| < 1 := by
  have hWjk : 0 < binetW x (dupJ η s) s := binetW_pos hx (by exact_mod_cast hs)
  have hWj'n : 0 < binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ) :=
    binetW_pos hx (by exact_mod_cast (show 1 ≤ 2 * s * (m + 1) + r by nlinarith))
  rw [abs_of_pos (div_pos hWjk hWj'n), div_lt_one hWj'n]
  refine binetW_dupJ_lt_dupJPrime_of_neg_one hx hi η (by exact_mod_cast hs)
    (by exact_mod_cast (show s < 2 * s * (m + 1) + r by nlinarith)) ?_
  rwa [theta_prog_eq hs hi m]

private lemma one_add_div_one_sub_dup_arg {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    (η : ℤ) {s r : ℕ} (hs : 1 ≤ s) (hθ : (-1 : ℤ) ^ (s + r + i - 1) = -1) (m : ℕ) :
    (1 + binetW x (dupJ η s) s /
        binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ)) /
      (1 - binetW x (dupJ η s) s /
        binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ)) =
      (binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ) + binetW x (dupJ η s) s) /
        (binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ) -
          binetW x (dupJ η s) s) := by
  have hWj'n : 0 < binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ) :=
    binetW_pos hx (by exact_mod_cast (show 1 ≤ 2 * s * (m + 1) + r by nlinarith))
  have hlt : binetW x (dupJ η s) s <
      binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ) :=
    binetW_dupJ_lt_dupJPrime_of_neg_one hx hi η (by exact_mod_cast hs)
      (by exact_mod_cast (show s < 2 * s * (m + 1) + r by nlinarith))
      (by rwa [theta_prog_eq hs hi m])
  have hsub : binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ) -
      binetW x (dupJ η s) s ≠ 0 := by linarith
  field_simp [hWj'n.ne', hsub]

/-- **Finite hyperbolic product built on the duplication formula.** For $x > 0$, $i \in \{1, 2\}$,
$\eta \in \{1, -1\}$, $s \ge 1$, and any $r, N \in \mathbb{N}$ (in particular $0 \le r < 2s$ and
$N \ge 1$), when $(-1)^{s+r+i-1} = -1$, putting $j = \mathrm{dupJ}(\eta, s)$ and
$j' = \mathrm{dupJPrime}(i, \eta, s)$,
$\prod_{m=0}^{N-1} \left(\frac{W_{j',2s(m+1)+r}(x) + W_{j,s}(x)}
{W_{j',2s(m+1)+r}(x) - W_{j,s}(x)}\right)^{\eta^m} =
\rho_{i,s+r}(x)\,\rho_{i,2sN+s+r}(x)^{-\eta^N}$. -/
theorem prod_dup_binetW {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {s r : ℕ} (hs : 1 ≤ s) (N : ℕ)
    (hθ : (-1 : ℤ) ^ (s + r + i - 1) = -1) :
    ∏ m ∈ Finset.range N,
        ((binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ) + binetW x (dupJ η s) s) /
          (binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ) -
            binetW x (dupJ η s) s)) ^ (η ^ m) =
      rhoW x i ((s + r : ℕ) : ℤ) *
        (rhoW x i ((2 * s * N + s + r : ℕ) : ℤ)) ^ (-(η ^ N)) := by
  let u : ℕ → ℝ := fun m ↦
    binetW x (dupJ η s) s / binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ)
  have hu : ∀ m ∈ Finset.range N, |u m| < 1 := fun m _ ↦ dup_arg_abs_lt_one hx hi η hs hθ m
  have hprod := prod_zpow_one_add_div_one_sub_eq_exp (Finset.range N) (fun m ↦ η ^ m) hu
  have hlhs : (∏ m ∈ Finset.range N, ((1 + u m) / (1 - u m)) ^ (η ^ m)) =
      ∏ m ∈ Finset.range N,
        ((binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ) + binetW x (dupJ η s) s) /
          (binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ) -
            binetW x (dupJ η s) s)) ^ (η ^ m) :=
    Finset.prod_congr rfl fun m _ ↦ by
      dsimp only [u]; rw [one_add_div_one_sub_dup_arg hx hi η hs hθ m]
  rw [← hlhs, hprod, Finset.mul_sum]
  let f : ℕ → ℝ := fun
    | 0 => 0
    | k + 1 => Real.artanh (2 / binetW x i ((2 * s * k + (s + r) : ℕ) : ℤ))
  have hsum_eq : (∑ m ∈ Finset.range N, 2 * (((η ^ m : ℤ) : ℝ) * Real.artanh (u m))) =
      ∑ m ∈ Finset.range N, (η : ℝ) ^ m * (f (m + 1) - (η : ℝ) * f (m + 2)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hstep := invTrig_two_div_binetW_sub hx hi hη
      (n := ((2 * s * (m + 1) + r : ℕ) : ℤ)) (k := (s : ℤ))
      (by exact_mod_cast hs) (by exact_mod_cast (show s < 2 * s * (m + 1) + r by nlinarith))
    rw [theta_prog_eq hs hi m, hθ, invTrig_neg_one, invTrig_neg_one, invTrig_neg_one] at hstep
    have hidx1 : ((2 * s * (m + 1) + r : ℕ) : ℤ) - (s : ℤ) =
        ((2 * s * m + (s + r) : ℕ) : ℤ) := by push_cast; ring
    have hidx2 : ((2 * s * (m + 1) + r : ℕ) : ℤ) + (s : ℤ) =
        ((2 * s * (m + 1) + (s + r) : ℕ) : ℤ) := by push_cast; ring
    rw [hidx1, hidx2] at hstep
    rw [Int.cast_pow]
    change 2 * ((η : ℝ) ^ m * Real.artanh (u m)) =
      (η : ℝ) ^ m * (Real.artanh (2 / binetW x i ((2 * s * m + (s + r) : ℕ) : ℤ)) -
        (η : ℝ) * Real.artanh (2 / binetW x i ((2 * s * (m + 1) + (s + r) : ℕ) : ℤ)))
    dsimp only [u]; linear_combination -(η : ℝ) ^ m * hstep
  rw [hsum_eq, sum_range_sign_sub_one η f N]
  change Real.exp (Real.artanh (2 / binetW x i ((2 * s * 0 + (s + r) : ℕ) : ℤ)) -
    (η : ℝ) ^ N * Real.artanh (2 / binetW x i ((2 * s * N + (s + r) : ℕ) : ℤ))) = _
  have hgt0 := two_lt_binetW_prog_of_neg_one hx hs hi hθ 0
  have hgtN := two_lt_binetW_prog_of_neg_one hx hs hi hθ N
  simp only [mul_zero, zero_add] at hgt0 ⊢
  rw [show 2 * s * N + (s + r) = 2 * s * N + s + r by omega, sub_eq_add_neg, Real.exp_add,
    show -((η : ℝ) ^ N * Real.artanh (2 / binetW x i ((2 * s * N + s + r : ℕ) : ℤ))) =
      Real.artanh (2 / binetW x i ((2 * s * N + s + r : ℕ) : ℤ)) *
        ((-(η ^ N) : ℤ) : ℝ) by push_cast; ring,
    Real.exp_mul, Real.rpow_intCast, exp_artanh_two_div_binetW hgt0,
    exp_artanh_two_div_binetW hgtN]

/-- One-indexed closed-interval form of `prod_dup_binetW` over `m ∈ Finset.Icc 1 N`. -/
theorem prod_Icc_dup_binetW {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {s r : ℕ} (hs : 1 ≤ s) (N : ℕ)
    (hθ : (-1 : ℤ) ^ (s + r + i - 1) = -1) :
    ∏ m ∈ Finset.Icc 1 N,
        ((binetW x (dupJPrime i η s) ((2 * s * m + r : ℕ) : ℤ) + binetW x (dupJ η s) s) /
          (binetW x (dupJPrime i η s) ((2 * s * m + r : ℕ) : ℤ) -
            binetW x (dupJ η s) s)) ^ (η ^ (m - 1)) =
      rhoW x i ((s + r : ℕ) : ℤ) *
        (rhoW x i ((2 * s * N + s + r : ℕ) : ℤ)) ^ (-(η ^ N)) := by
  rw [← prod_dup_binetW hx hi hη hs N hθ]
  refine Finset.prod_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
  · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
  · intro m₁ hm₁ m₂ hm₂ heq
    rw [Finset.mem_Icc] at hm₁ hm₂; omega
  · intro k hk; rw [Finset.mem_range] at hk
    exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro m hm; rw [Finset.mem_Icc] at hm
    rw [show m - 1 + 1 = m by omega]

/-- **Infinite hyperbolic product built on the duplication formula (`HasProd`).** For $x > 0$,
$i \in \{1, 2\}$, $\eta \in \{1, -1\}$, $s \ge 1$, and $r \in \mathbb{N}$ (in particular
$0 \le r < 2s$) with $(-1)^{s+r+i-1} = -1$,
$\prod_{m=0}^\infty \left(\frac{W_{j',2s(m+1)+r}(x) + W_{j,s}(x)}
{W_{j',2s(m+1)+r}(x) - W_{j,s}(x)}\right)^{\eta^m} = \rho_{i,s+r}(x)$. -/
theorem hasProd_dup_binetW {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {s r : ℕ} (hs : 1 ≤ s)
    (hθ : (-1 : ℤ) ^ (s + r + i - 1) = -1) :
    HasProd
      (fun m : ℕ ↦
        ((binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ) + binetW x (dupJ η s) s) /
          (binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ) -
            binetW x (dupJ η s) s)) ^ (η ^ m))
      (rhoW x i ((s + r : ℕ) : ℤ)) := by
  let u : ℕ → ℝ := fun m ↦
    binetW x (dupJ η s) s / binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ)
  have hS := hasSum_invTrig_dup_binetW (r := r) hx hi hη hs
  rw [hθ] at hS; simp only [invTrig_neg_one] at hS
  have hS' : HasSum (fun m : ℕ ↦ ((η ^ m : ℤ) : ℝ) * Real.artanh (u m))
      ((1 / 2 : ℝ) * Real.artanh (2 / binetW x i ((s + r : ℕ) : ℤ))) := by
    simpa only [Int.cast_pow] using hS
  have hp := hasProd_zpow_one_add_div_one_sub_of_hasSum_artanh
    (fun m ↦ dup_arg_abs_lt_one hx hi η hs hθ m) hS'
  have hgt0 : 2 < binetW x i ((s + r : ℕ) : ℤ) := by
    simpa using two_lt_binetW_prog_of_neg_one hx hs hi hθ 0
  rw [show 2 * ((1 / 2 : ℝ) * Real.artanh (2 / binetW x i ((s + r : ℕ) : ℤ))) =
    Real.artanh (2 / binetW x i ((s + r : ℕ) : ℤ)) by ring,
    exp_artanh_two_div_binetW hgt0] at hp
  exact hp.congr fun s' ↦ Finset.prod_congr rfl fun m _ ↦ by
    dsimp only [u]; rw [one_add_div_one_sub_dup_arg hx hi η hs hθ m]

/-- **`tprod` form of the infinite hyperbolic product built on the duplication formula.** -/
theorem tprod_dup_binetW {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {s r : ℕ} (hs : 1 ≤ s)
    (hθ : (-1 : ℤ) ^ (s + r + i - 1) = -1) :
    (∏' m : ℕ,
      ((binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ) + binetW x (dupJ η s) s) /
        (binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ) -
          binetW x (dupJ η s) s)) ^ (η ^ m)) =
      rhoW x i ((s + r : ℕ) : ℤ) :=
  (hasProd_dup_binetW hx hi hη hs hθ).tprod_eq

/-- Convergence of the finite partial products to $\rho_{i,s+r}(x)$ as $N \to \infty$. -/
theorem tendsto_prod_dup_binetW {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {s r : ℕ} (hs : 1 ≤ s)
    (hθ : (-1 : ℤ) ^ (s + r + i - 1) = -1) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∏ m ∈ Finset.range N,
        ((binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ) + binetW x (dupJ η s) s) /
          (binetW x (dupJPrime i η s) ((2 * s * (m + 1) + r : ℕ) : ℤ) -
            binetW x (dupJ η s) s)) ^ (η ^ m))
      Filter.atTop (nhds (rhoW x i ((s + r : ℕ) : ℤ))) :=
  (hasProd_dup_binetW hx hi hη hs hθ).tendsto_prod_nat

/-! ### Part 5: Paired Quotient Sum, Difference, and Half-Sum Relations -/

private lemma admissibleAdd_quot_sub {x : ℝ} (hx : 0 < x) {n k : ℤ} (hk : 1 ≤ k) (hkn : k < n)
    (η : ℤ) :
    AdmissibleAdd ((-1 : ℤ) ^ (k + 1).natAbs) η
      (binetW x 1 (n - k) / binetW x 1 n) (binetW x 2 (n - k) / binetW x 2 n) := by
  have h1a : 0 < binetW x 1 (n - k) := binetW_pos hx (by omega)
  have h1b : 0 < binetW x 1 n := binetW_pos hx (by omega)
  have h2a : 0 < binetW x 2 (n - k) := binetW_pos hx (by omega)
  have h2b : 0 < binetW x 2 n := binetW_pos hx (by omega)
  rcases neg_one_pow_natAbs_eq_or (k + 1) with hθ1 | hθm1
  · rw [hθ1, admissibleAdd_one_iff]
    refine ⟨fun _ ↦ by linarith [mul_pos (div_pos h1a h1b) (div_pos h2a h2b)], fun _ ↦ ?_⟩
    have hprod_eq : (binetW x 1 (n - k) / binetW x 1 n) * (binetW x 2 (n - k) / binetW x 2 n) =
        binetW x 1 (2 * (n - k)) / binetW x 1 (2 * n) := by
      rw [div_mul_div_comm, binetW_one_mul_two, binetW_one_mul_two]
    rw [hprod_eq, div_lt_one (binetW_pos hx (by omega))]
    exact binetW_lt_binetW_of_same_parity hx (by omega) (by omega) ⟨k, by ring⟩
  · rw [hθm1, admissibleAdd_neg_one_iff]
    have hk_odd : Odd (k + 1) := (neg_one_pow_natAbs_eq_neg_one_iff _).mp hθm1
    have hk_even : Even (n - (n - k)) := by
      rcases hk_odd with ⟨d, hd⟩; exact ⟨d, by omega⟩
    have hlt1 := binetW_lt_binetW_of_same_parity (i := 1) hx (by omega) (by omega) hk_even
    have hlt2 := binetW_lt_binetW_of_same_parity (i := 2) hx (by omega) (by omega) hk_even
    exact ⟨by rw [abs_of_pos (div_pos h1a h1b), div_lt_one h1b]; exact hlt1,
      by rw [abs_of_pos (div_pos h2a h2b), div_lt_one h2b]; exact hlt2⟩

private lemma invTrig_mul_neg_one_zpow (θ : ℤ) (m : ℤ) (t : ℝ) :
    invTrig θ ((-1 : ℝ) ^ m * t) = (-1 : ℝ) ^ m * invTrig θ t := by
  rcases neg_one_zpow_eq_or m with hm | hm
  · rw [hm, one_mul, one_mul]
  · rw [hm, neg_one_mul, neg_one_mul, invTrig_neg]

/-- **Quotient sum relation (`-k` branch).** For $x > 0$ and integers $1 \le k < n$, putting
$\theta = (-1)^{k+1}$,
$T_\theta(W_{1,n-k}(x) / W_{1,n}(x)) + T_\theta(W_{2,n-k}(x) / W_{2,n}(x)) =
T_\theta(2 / W_{2,k}(x))$. -/
theorem invTrig_binetW_sub_div_add_two {x : ℝ} (hx : 0 < x) {n k : ℤ}
    (hk : 1 ≤ k) (hkn : k < n) :
    invTrig ((-1 : ℤ) ^ (k + 1).natAbs) (binetW x 1 (n - k) / binetW x 1 n) +
        invTrig ((-1 : ℤ) ^ (k + 1).natAbs) (binetW x 2 (n - k) / binetW x 2 n) =
      invTrig ((-1 : ℤ) ^ (k + 1).natAbs) (2 / binetW x 2 k) := by
  let θ : ℤ := (-1 : ℤ) ^ (k + 1).natAbs
  have hθ_or : θ = 1 ∨ θ = -1 := neg_one_pow_natAbs_eq_or _
  have hab := admissibleAdd_quot_sub hx hk hkn (-1)
  have h := invTrig_sub_mul_eq hθ_or (Or.inr rfl) hab
  simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, sub_neg_eq_add] at h
  change invTrig θ (binetW x 1 (n - k) / binetW x 1 n) +
    invTrig θ (binetW x 2 (n - k) / binetW x 2 n) = invTrig θ (2 / binetW x 2 k)
  rw [h]; congr 1
  have h1n : binetW x 1 n ≠ 0 := (binetW_pos hx (by omega)).ne'
  have h2n : binetW x 2 n ≠ 0 := (binetW_pos hx (by omega)).ne'
  have h2k : binetW x 2 k ≠ 0 := (binetW_pos hx hk).ne'
  have h1_2nk : binetW x 1 (2 * n - k) ≠ 0 := (binetW_pos hx (by omega)).ne'
  have hθ_real : (θ : ℝ) = -((-1 : ℝ) ^ k) := by
    dsimp only [θ]; rw [cast_neg_one_pow_natAbs, zpow_add_one₀ (by norm_num)]; ring
  have hnum : binetW x 1 (n - k) * binetW x 2 n + binetW x 2 (n - k) * binetW x 1 n =
      2 * binetW x 1 (2 * n - k) := by
    simpa [show n - k + n = 2 * n - k by ring] using binetW_one_mul_two_add x (n - k) n
  have hden : binetW x 1 n * binetW x 2 n + (-1 : ℝ) ^ k *
      (binetW x 1 (n - k) * binetW x 2 (n - k)) = binetW x 1 (2 * n - k) * binetW x 2 k := by
    rw [binetW_one_mul_two, binetW_one_mul_two]
    have hadd := binetW_add_sub_of_eq_neg_neg_one_pow x 1 (η := -((-1 : ℤ) ^ k.natAbs))
      (2 * n - k) k (by rw [Int.cast_neg, cast_neg_one_pow_natAbs])
    rw [show 2 * n - k + k = 2 * n by ring, show 2 * n - k - k = 2 * (n - k) by ring,
      Int.cast_neg, cast_neg_one_pow_natAbs] at hadd
    linarith
  have hnum_div : binetW x 1 (n - k) / binetW x 1 n + binetW x 2 (n - k) / binetW x 2 n =
      2 * binetW x 1 (2 * n - k) / (binetW x 1 n * binetW x 2 n) := by
    rw [div_add_div _ _ h1n h2n]; congr 1; linarith
  have hden_div : 1 + -((θ : ℝ) * (binetW x 1 (n - k) / binetW x 1 n) *
      (binetW x 2 (n - k) / binetW x 2 n)) =
      (binetW x 1 (2 * n - k) * binetW x 2 k) / (binetW x 1 n * binetW x 2 n) := by
    have heq : -((θ : ℝ) * (binetW x 1 (n - k) / binetW x 1 n) *
        (binetW x 2 (n - k) / binetW x 2 n)) =
        ((-1 : ℝ) ^ k * (binetW x 1 (n - k) * binetW x 2 (n - k))) /
          (binetW x 1 n * binetW x 2 n) := by rw [hθ_real]; ring
    rw [heq, one_add_div (mul_ne_zero h1n h2n), hden]
  rw [hnum_div, hden_div, div_div_div_cancel_right₀ (mul_ne_zero h1n h2n)]
  field_simp [h2k, h1_2nk]

/-- **Quotient sum relation (`+k` branch).** For $x > 0$ and integers $1 \le k < n$, putting
$\theta = (-1)^{k+1}$,
$T_\theta(W_{1,n}(x) / W_{1,n+k}(x)) + T_\theta(W_{2,n}(x) / W_{2,n+k}(x)) =
T_\theta(2 / W_{2,k}(x))$. -/
theorem invTrig_binetW_div_add_add_two {x : ℝ} (hx : 0 < x) {n k : ℤ}
    (hk : 1 ≤ k) (hkn : k < n) :
    invTrig ((-1 : ℤ) ^ (k + 1).natAbs) (binetW x 1 n / binetW x 1 (n + k)) +
        invTrig ((-1 : ℤ) ^ (k + 1).natAbs) (binetW x 2 n / binetW x 2 (n + k)) =
      invTrig ((-1 : ℤ) ^ (k + 1).natAbs) (2 / binetW x 2 k) := by
  simpa only [add_sub_cancel_right] using
    invTrig_binetW_sub_div_add_two hx (n := n + k) hk (by omega)

/-- **Unified signed-power quotient sum relation.** For $x > 0$, $\mathrm{sgn} \in \{1, -1\}$,
and integers $1 \le k < n$, putting $\theta = (-1)^{k+1}$,
$T_\theta((W_{1,n+\mathrm{sgn}\cdot k} / W_{1,n})^{-\mathrm{sgn}}) +
T_\theta((W_{2,n+\mathrm{sgn}\cdot k} / W_{2,n})^{-\mathrm{sgn}}) = T_\theta(2 / W_{2,k})$. -/
theorem invTrig_binetW_zpow_add {x : ℝ} (hx : 0 < x) {sgn : ℤ} (hsgn : sgn = 1 ∨ sgn = -1)
    {n k : ℤ} (hk : 1 ≤ k) (hkn : k < n) :
    invTrig ((-1 : ℤ) ^ (k + 1).natAbs) ((binetW x 1 (n + sgn * k) / binetW x 1 n) ^ (-sgn)) +
        invTrig ((-1 : ℤ) ^ (k + 1).natAbs) ((binetW x 2 (n + sgn * k) / binetW x 2 n) ^ (-sgn)) =
      invTrig ((-1 : ℤ) ^ (k + 1).natAbs) (2 / binetW x 2 k) := by
  rcases hsgn with rfl | rfl
  · simp only [one_mul, zpow_neg_one, inv_div]
    exact invTrig_binetW_div_add_add_two hx hk hkn
  · simp only [neg_one_mul, neg_neg, zpow_one, ← sub_eq_add_neg]
    exact invTrig_binetW_sub_div_add_two hx hk hkn

private lemma invTrig_binetW_sub_div_sub_pos {x : ℝ} (hx : 0 < x) {n k : ℤ}
    (hk : 1 ≤ k) (hkn : k < n) :
    invTrig ((-1 : ℤ) ^ (k + 1).natAbs) (binetW x 1 (n - k) / binetW x 1 n) -
        invTrig ((-1 : ℤ) ^ (k + 1).natAbs) (binetW x 2 (n - k) / binetW x 2 n) =
      (-1 : ℝ) ^ (n + k + 1) *
        invTrig ((-1 : ℤ) ^ (k + 1).natAbs) (2 / binetW x 2 (2 * n - k)) := by
  let θ : ℤ := (-1 : ℤ) ^ (k + 1).natAbs
  have hθ_or : θ = 1 ∨ θ = -1 := neg_one_pow_natAbs_eq_or _
  have hab := admissibleAdd_quot_sub hx hk hkn 1
  have h := invTrig_sub_mul_eq hθ_or (Or.inl rfl) hab
  simp only [Int.cast_one, one_mul] at h
  change invTrig θ (binetW x 1 (n - k) / binetW x 1 n) -
    invTrig θ (binetW x 2 (n - k) / binetW x 2 n) =
    (-1 : ℝ) ^ (n + k + 1) * invTrig θ (2 / binetW x 2 (2 * n - k))
  rw [h, ← invTrig_mul_neg_one_zpow]; congr 1
  have h1n : binetW x 1 n ≠ 0 := (binetW_pos hx (by omega)).ne'
  have h2n : binetW x 2 n ≠ 0 := (binetW_pos hx (by omega)).ne'
  have h1k : binetW x 1 k ≠ 0 := (binetW_pos hx hk).ne'
  have h2_2nk : binetW x 2 (2 * n - k) ≠ 0 := (binetW_pos hx (by omega)).ne'
  have hθ_real : (θ : ℝ) = -((-1 : ℝ) ^ k) := by
    dsimp only [θ]; rw [cast_neg_one_pow_natAbs, zpow_add_one₀ (by norm_num)]; ring
  have hnum : binetW x 1 (n - k) * binetW x 2 n - binetW x 2 (n - k) * binetW x 1 n =
      2 * (-1 : ℝ) ^ (n + k + 1) * binetW x 1 k := by
    have hsub := binetW_one_mul_two_sub x (n - k) n
    rw [show n - k - n = -k by ring, binetW_neg_index x 1 k] at hsub
    have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ ((1 : ℕ) + k) = (-1 : ℝ) ^ (n + k + 1) := by
      rw [← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    linear_combination hsub + 2 * binetW x 1 k * hpow
  have hden : binetW x 1 n * binetW x 2 n - (-1 : ℝ) ^ k *
      (binetW x 1 (n - k) * binetW x 2 (n - k)) = binetW x 2 (2 * n - k) * binetW x 1 k := by
    rw [binetW_one_mul_two, binetW_one_mul_two]
    have hadd := binetW_add_sub_of_eq_neg_one_pow x (Or.inl rfl) (η := (-1 : ℤ) ^ k.natAbs)
      (2 * n - k) k (cast_neg_one_pow_natAbs k)
    rw [show 2 * n - k + k = 2 * n by ring, show 2 * n - k - k = 2 * (n - k) by ring,
      cast_neg_one_pow_natAbs] at hadd
    linarith
  have hnum_div : binetW x 1 (n - k) / binetW x 1 n - binetW x 2 (n - k) / binetW x 2 n =
      (2 * (-1 : ℝ) ^ (n + k + 1) * binetW x 1 k) / (binetW x 1 n * binetW x 2 n) := by
    rw [div_sub_div _ _ h1n h2n]; congr 1; linarith
  have hden_div : 1 + (θ : ℝ) * (binetW x 1 (n - k) / binetW x 1 n) *
      (binetW x 2 (n - k) / binetW x 2 n) =
      (binetW x 2 (2 * n - k) * binetW x 1 k) / (binetW x 1 n * binetW x 2 n) := by
    have heq : (θ : ℝ) * (binetW x 1 (n - k) / binetW x 1 n) *
        (binetW x 2 (n - k) / binetW x 2 n) =
        (-((-1 : ℝ) ^ k * (binetW x 1 (n - k) * binetW x 2 (n - k)))) /
          (binetW x 1 n * binetW x 2 n) := by rw [hθ_real]; ring
    rw [heq, one_add_div (mul_ne_zero h1n h2n), ← sub_eq_add_neg, hden]
  rw [hnum_div, hden_div, div_div_div_cancel_right₀ (mul_ne_zero h1n h2n)]
  field_simp [h2_2nk, h1k]

/-- **Quotient difference relation (`-k` branch).** For $x > 0$ and integers $1 \le k < n$,
putting $\theta = (-1)^{k+1}$,
$T_\theta(W_{1,n-k}(x) / W_{1,n}(x)) - T_\theta(W_{2,n-k}(x) / W_{2,n}(x)) =
(-1)^{n+1}\,T_\theta(2 / W_{2,k-2n}(x))$. -/
theorem invTrig_binetW_sub_div_sub_two {x : ℝ} (hx : 0 < x) {n k : ℤ}
    (hk : 1 ≤ k) (hkn : k < n) :
    invTrig ((-1 : ℤ) ^ (k + 1).natAbs) (binetW x 1 (n - k) / binetW x 1 n) -
        invTrig ((-1 : ℤ) ^ (k + 1).natAbs) (binetW x 2 (n - k) / binetW x 2 n) =
      (-1 : ℝ) ^ (n + 1) *
        invTrig ((-1 : ℤ) ^ (k + 1).natAbs) (2 / binetW x 2 (k - 2 * n)) := by
  rw [invTrig_binetW_sub_div_sub_pos hx hk hkn]
  have hrefl : binetW x 2 (k - 2 * n) = (-1 : ℝ) ^ k * binetW x 2 (2 * n - k) := by
    rw [show k - 2 * n = -(2 * n - k) by ring, binetW_neg_index]
    have hpar : (-1 : ℝ) ^ (((2 : ℕ) : ℤ) + (2 * n - k)) = (-1 : ℝ) ^ k := by
      rw [show ((2 : ℕ) : ℤ) + (2 * n - k) = k + 2 * (n - k + 1) by push_cast; ring,
        zpow_add₀ (by norm_num), zpow_mul]; norm_num
    rw [hpar]
  have hdiv : 2 / binetW x 2 (k - 2 * n) = (-1 : ℝ) ^ k * (2 / binetW x 2 (2 * n - k)) := by
    rw [hrefl]
    have hk_sq := neg_one_zpow_sq_real k
    have hk_ne : (-1 : ℝ) ^ k ≠ 0 := zpow_ne_zero k (by norm_num)
    have hW_ne : binetW x 2 (2 * n - k) ≠ 0 := (binetW_pos hx (by omega)).ne'
    field_simp [hk_ne, hW_ne]; rw [hk_sq]
  rw [hdiv, invTrig_mul_neg_one_zpow, ← mul_assoc, ← zpow_add₀ (by norm_num)]
  congr 2; ring

/-- **Quotient difference relation (`+k` branch).** For $x > 0$ and integers $1 \le k < n$,
putting $\theta = (-1)^{k+1}$,
$T_\theta(W_{1,n}(x) / W_{1,n+k}(x)) - T_\theta(W_{2,n}(x) / W_{2,n+k}(x)) =
(-1)^{n+1}\,T_\theta(2 / W_{2,k+2n}(x))$. -/
theorem invTrig_binetW_div_add_sub_two {x : ℝ} (hx : 0 < x) {n k : ℤ}
    (hk : 1 ≤ k) (hkn : k < n) :
    invTrig ((-1 : ℤ) ^ (k + 1).natAbs) (binetW x 1 n / binetW x 1 (n + k)) -
        invTrig ((-1 : ℤ) ^ (k + 1).natAbs) (binetW x 2 n / binetW x 2 (n + k)) =
      (-1 : ℝ) ^ (n + 1) *
        invTrig ((-1 : ℤ) ^ (k + 1).natAbs) (2 / binetW x 2 (k + 2 * n)) := by
  have h := invTrig_binetW_sub_div_sub_pos hx (n := n + k) hk (by omega)
  simp only [add_sub_cancel_right] at h
  have hpow : (-1 : ℝ) ^ (n + k + k + 1) = (-1 : ℝ) ^ (n + 1) := by
    rw [show n + k + k + 1 = (n + 1) + 2 * k by ring, zpow_add₀ (by norm_num), zpow_mul]; norm_num
  rwa [hpow, show 2 * (n + k) - k = k + 2 * n by ring] at h

/-- **Unified signed-power quotient difference relation.** For $x > 0$,
$\mathrm{sgn} \in \{1, -1\}$, and integers $1 \le k < n$, putting $\theta = (-1)^{k+1}$,
$T_\theta((W_{1,n+\mathrm{sgn}\cdot k} / W_{1,n})^{-\mathrm{sgn}}) -
T_\theta((W_{2,n+\mathrm{sgn}\cdot k} / W_{2,n})^{-\mathrm{sgn}}) =
(-1)^{n+1}\,T_\theta(2 / W_{2,k+\mathrm{sgn}\cdot 2n})$. -/
theorem invTrig_binetW_zpow_sub {x : ℝ} (hx : 0 < x) {sgn : ℤ} (hsgn : sgn = 1 ∨ sgn = -1)
    {n k : ℤ} (hk : 1 ≤ k) (hkn : k < n) :
    invTrig ((-1 : ℤ) ^ (k + 1).natAbs) ((binetW x 1 (n + sgn * k) / binetW x 1 n) ^ (-sgn)) -
        invTrig ((-1 : ℤ) ^ (k + 1).natAbs) ((binetW x 2 (n + sgn * k) / binetW x 2 n) ^ (-sgn)) =
      (-1 : ℝ) ^ (n + 1) *
        invTrig ((-1 : ℤ) ^ (k + 1).natAbs) (2 / binetW x 2 (k + sgn * (2 * n))) := by
  rcases hsgn with rfl | rfl
  · simp only [one_mul, zpow_neg_one, inv_div]
    exact invTrig_binetW_div_add_sub_two hx hk hkn
  · simp only [neg_one_mul, neg_neg, zpow_one, ← sub_eq_add_neg]
    exact invTrig_binetW_sub_div_sub_two hx hk hkn

/-- **Half-sum / half-difference quotient decomposition.** For $x > 0$, $i \in \{1, 2\}$, and
integers $1 \le k < n$, putting $\theta = (-1)^{k+1}$,
$T_\theta(W_{i,n-k}(x) / W_{i,n}(x)) =
\frac{1}{2}\bigl(T_\theta(2 / W_{2,k}(x)) +
(-1)^{n+k+i}\,T_\theta(2 / W_{2,2n-k}(x))\bigr)$. -/
theorem invTrig_binetW_sub_div_eq_half {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {n k : ℤ} (hk : 1 ≤ k) (hkn : k < n) :
    invTrig ((-1 : ℤ) ^ (k + 1).natAbs) (binetW x i (n - k) / binetW x i n) =
      (1 / 2 : ℝ) * (invTrig ((-1 : ℤ) ^ (k + 1).natAbs) (2 / binetW x 2 k) +
        (-1 : ℝ) ^ (n + k + (i : ℤ)) *
          invTrig ((-1 : ℤ) ^ (k + 1).natAbs) (2 / binetW x 2 (2 * n - k))) := by
  have hsum := invTrig_binetW_sub_div_add_two hx hk hkn
  have hdiff := invTrig_binetW_sub_div_sub_pos hx hk hkn
  rcases hi with rfl | rfl
  · push_cast; linarith
  · have hpow : (-1 : ℝ) ^ (n + k + ((2 : ℕ) : ℤ)) = -((-1 : ℝ) ^ (n + k + 1)) := by
      rw [show n + k + ((2 : ℕ) : ℤ) = (n + k + 1) + 1 by push_cast; ring,
        zpow_add_one₀ (by norm_num)]; ring
    rw [hpow]; linarith

end Papers.arxiv_2610_24667
