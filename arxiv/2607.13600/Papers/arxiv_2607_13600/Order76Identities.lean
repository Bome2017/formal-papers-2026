module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipika Sarkar, S. N. Fathima, M. P.
   Thejitha, "Generalization of Ramanujan's Continued Fractions for Even Order",
   arXiv:2607.13600, https://arxiv.org/abs/2607.13600. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13600.ContinuedFractions

/-!
# Order-76 Continued Fractions `Y_n(q)` and Theorem 4.1 (with Sign Repairs)

This module formalizes Section 4 of Dipika Sarkar, S. N. Fathima, and M. P. Thejitha,
*Generalization of Ramanujan's Continued Fractions for Even Order* (`arXiv:2607.13600`),
covering the order-76 continued fractions $Y_n(q)$ for $n = 1, \dots, 9$ ($k = 76$,
$i = (n + 1)/2$), their starred series $Y_n^*(q) = q^{-n} Y_n(q)$, the sharp repaired
identities of Theorem 4.1 (Eqs. (4.1)–(4.9)), counterexamples disproving the
sign misprint in the literal printed statement of Theorem 4.1, and the infinite-product
decompositions of $Y_9(q)$ used in Section 5.

## Main declarations

* `Papers.arxiv_2607_13600.order76Y`, `order76YCF`, `order76YStar`: the order-76 continued
  fractions $Y_n(q)$, their continued fraction expansions, and $Y_n^*(q) = q^{-n} Y_n(q)$.
* `Papers.arxiv_2607_13600.order76Y_eq_qPochhammerInf`, `order76Y_eq_theta`,
  `order76YCF_tendsto`: $q$-product form, theta-function form, and convergence on `0 < ‖q‖ < 1`.
* `Papers.arxiv_2607_13600.theorem_4_1_sub`, `theorem_4_1_add`: sharp repaired Theorem 4.1
  (Eqs. (4.1)–(4.9)) for $1 \le n \le 9$, with $\phi(\mp q^{19})$ in place of
  the misprinted $\phi(\pm q^{19})$.
* `Papers.arxiv_2607_13600.theorem_4_1_literal_sub_false`,
  `theorem_4_1_literal_add_false`: explicit disproofs of the literal printed Eqs. (4.1)–(4.9)
  at $q = 1 / 2$ for every $n = 1, \dots, 9$.
* `Papers.arxiv_2607_13600.order76Y9_sub_prod`, `order76Y9_add_prod`: base-$q^{76}$ product
  identities for $Y_9(q)$ used in Section 5.
* `Papers.arxiv_2607_13600.order76_nonvacuous_witness`: non-vacuity witness at `n = 9`,
  `q = 1 / 2`.

## Source correspondence

* Section 4 (Theorem 4.1, Eqs. (4.1)–(4.9)): `order76Y`,
  `order76YCF`, `theorem_4_1_sub`, `theorem_4_1_add`, `theorem_4_1_literal_sub_false`,
  `theorem_4_1_literal_add_false`.
* Section 5: `qPochhammerInfPM`, `order76Y9_sub_prod`, `order76Y9_add_prod`.
* Section 6: `order76YStar`, `order76Y_eq_pow_mul_star`.

## Formalization notes

Theorem 4.1 (Eqs. (4.1)–(4.9), `document.tex:454-485`) states
$1/Y_n(q) \pm Y_n(q) = \phi(\pm q^{19}) f(\pm q^{2n}, \pm q^{38-2n}) / (\cdots)$, pairing
$1/Y_n + Y_n$ with $\phi(+q^{19})$ and $1/Y_n - Y_n$ with $\phi(-q^{19})$. From Theorem 1.1
(Eqs. (1.6)–(1.7)), the true signs are $\phi(+q^{19})$ for $1/Y_n - Y_n$ and
$\phi(-q^{19})$ for $1/Y_n + Y_n$. Both literal equations fail at $q = 1 / 2$ for all
$n \in \{1, \dots, 9\}$.
-/

public section

namespace Papers.arxiv_2607_13600

open scoped BigOperators Topology
open Filter TauCeti

/-! ### Order-76 continued fractions `Y_n(q)` and starred products `Y_n^*(q)` -/

/-- The order-76 continued fraction value $Y_n(q)$ obtained from $S_n(q)$ at $k = 76$ and
$i = (n + 1) / 2$. -/
noncomputable def order76Y (n : ℕ) (q : ℂ) : ℂ :=
  evenOrderS 76 (((n : ℂ) + 1) / 2) q

/-- Unfolding lemma for `order76Y`. -/
theorem order76Y_def (n : ℕ) (q : ℂ) :
    order76Y n q = evenOrderS 76 (((n : ℂ) + 1) / 2) q := by rfl

/-- Continued fraction expansion of $Y_n(q)$. -/
noncomputable def order76YCF (n : ℕ) (q : ℂ) : GenContFract ℂ :=
  evenOrderSCF 76 (((n : ℂ) + 1) / 2) q

/-- Unfolding lemma for `order76YCF`. -/
theorem order76YCF_def (n : ℕ) (q : ℂ) :
    order76YCF n q = evenOrderSCF 76 (((n : ℂ) + 1) / 2) q := by rfl

/-- The normalized quotient $Y_n^*(q) =
\frac{(q^{19-2n}, q^{57+2n}; q^{76})_\infty}{(q^{19+2n}, q^{57-2n}; q^{76})_\infty}$,
satisfying $Y_n(q) = q^n Y_n^*(q)$ (`1 ≤ n ≤ 9`). -/
noncomputable def order76YStar (n : ℕ) (q : ℂ) : ℂ :=
  qPochhammerInf₂ (q ^ (19 - 2 * n)) (q ^ (57 + 2 * n)) (q ^ 76) /
    qPochhammerInf₂ (q ^ (19 + 2 * n)) (q ^ (57 - 2 * n)) (q ^ 76)

/-- Unfolding lemma for `order76YStar`. -/
theorem order76YStar_def (n : ℕ) (q : ℂ) :
    order76YStar n q =
      qPochhammerInf₂ (q ^ (19 - 2 * n)) (q ^ (57 + 2 * n)) (q ^ 76) /
        qPochhammerInf₂ (q ^ (19 + 2 * n)) (q ^ (57 - 2 * n)) (q ^ 76) := by rfl

/-- Symmetric pair shorthand `(q^{r±}; q^t)_\infty := (q^r, q^{t-r}; q^t)_\infty`. -/
@[expose] noncomputable def qPochhammerInfPM (r t : ℕ) (q : ℂ) : ℂ :=
  qPochhammerInf₂ (q ^ r) (q ^ (t - r)) (q ^ t)

/-- Unfolding lemma for `qPochhammerInfPM`. -/
theorem qPochhammerInfPM_def (r t : ℕ) (q : ℂ) :
    qPochhammerInfPM r t q = qPochhammerInf₂ (q ^ r) (q ^ (t - r)) (q ^ t) := rfl

private lemma cpow_natCast_eq_pow (q : ℂ) (m : ℕ) (hm : 0 < m) :
    q ^ (m : ℂ) = q ^ m := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [Complex.zero_cpow (Nat.cast_ne_zero.mpr hm.ne'), zero_pow hm.ne']
  · exact Complex.cpow_natCast q m

private lemma order76_exps {n : ℕ} (hn1 : 1 ≤ n) (hn9 : n ≤ 9) :
    2 * (((n : ℂ) + 1) / 2) - 1 = (n : ℂ) ∧
      ((76 : ℕ) : ℂ) / 4 - (4 * (((n : ℂ) + 1) / 2) - 2) = ((19 - 2 * n : ℕ) : ℂ) ∧
      3 * ((76 : ℕ) : ℂ) / 4 + (4 * (((n : ℂ) + 1) / 2) - 2) = ((57 + 2 * n : ℕ) : ℂ) ∧
      ((76 : ℕ) : ℂ) / 4 + (4 * (((n : ℂ) + 1) / 2) - 2) = ((19 + 2 * n : ℕ) : ℂ) ∧
      3 * ((76 : ℕ) : ℂ) / 4 - (4 * (((n : ℂ) + 1) / 2) - 2) = ((57 - 2 * n : ℕ) : ℂ) ∧
      4 * (((n : ℂ) + 1) / 2) - 2 = ((2 * n : ℕ) : ℂ) ∧
      ((76 : ℕ) : ℂ) / 2 - (4 * (((n : ℂ) + 1) / 2) - 2) = ((38 - 2 * n : ℕ) : ℂ) := by
  have h19 : 2 * n ≤ 19 := by omega
  have h57 : 2 * n ≤ 57 := by omega
  have h38 : 2 * n ≤ 38 := by omega
  refine ⟨by ring, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.cast_sub h19]; push_cast; ring
  · push_cast; ring
  · push_cast; ring
  · rw [Nat.cast_sub h57]; push_cast; ring
  · push_cast; ring
  · rw [Nat.cast_sub h38]; push_cast; ring

/-- Infinite $q$-product representation of $Y_n(q)$ for `1 ≤ n ≤ 9`. -/
theorem order76Y_eq_qPochhammerInf {n : ℕ} (hn1 : 1 ≤ n) (hn9 : n ≤ 9) (q : ℂ) :
    order76Y n q =
      q ^ n * (qPochhammerInf₂ (q ^ (19 - 2 * n)) (q ^ (57 + 2 * n)) (q ^ 76) /
        qPochhammerInf₂ (q ^ (19 + 2 * n)) (q ^ (57 - 2 * n)) (q ^ 76)) := by
  obtain ⟨e1, e2, e3, e4, e5, _, _⟩ := order76_exps hn1 hn9
  rw [order76Y_def, evenOrderS_def, e1, e2, e3, e4, e5,
    cpow_natCast_eq_pow q n (by omega),
    cpow_natCast_eq_pow q (19 - 2 * n) (by omega),
    cpow_natCast_eq_pow q (57 + 2 * n) (by omega),
    cpow_natCast_eq_pow q (19 + 2 * n) (by omega),
    cpow_natCast_eq_pow q (57 - 2 * n) (by omega)]

/-- Factoring $Y_n(q) = q^n Y_n^*(q)$ for `1 ≤ n ≤ 9`. -/
theorem order76Y_eq_pow_mul_star {n : ℕ} (hn1 : 1 ≤ n) (hn9 : n ≤ 9) (q : ℂ) :
    order76Y n q = q ^ n * order76YStar n q := by
  rw [order76Y_eq_qPochhammerInf hn1 hn9 q, order76YStar_def]

/-- Equivalent form $Y_n^*(q) = q^{-n} Y_n(q)$ for `q ≠ 0` and `1 ≤ n ≤ 9`. -/
theorem order76YStar_eq_inv_pow_mul {n : ℕ} (hn1 : 1 ≤ n) (hn9 : n ≤ 9) {q : ℂ} (hq0 : q ≠ 0) :
    order76YStar n q = (q ^ n)⁻¹ * order76Y n q := by
  rw [order76Y_eq_pow_mul_star hn1 hn9 q, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hq0),
    one_mul]

/-- Theta-function representation of $Y_n(q)$ for `1 ≤ n ≤ 9` and `q ≠ 0`, `‖q‖ < 1`. -/
theorem order76Y_eq_theta {n : ℕ} (hn1 : 1 ≤ n) (hn9 : n ≤ 9) {q : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) :
    order76Y n q =
      q ^ n *
        (ramanujanTheta (-(q ^ (19 - 2 * n))) (-(q ^ (57 + 2 * n))) /
          ramanujanTheta (-(q ^ (19 + 2 * n))) (-(q ^ (57 - 2 * n)))) := by
  obtain ⟨e1, e2, e3, e4, e5, _, _⟩ := order76_exps hn1 hn9
  rw [order76Y_def, evenOrderS_eq_theta (k := 76) (by norm_num) hq0 hq, e1, e2, e3, e4, e5,
    cpow_natCast_eq_pow q n (by omega),
    cpow_natCast_eq_pow q (19 - 2 * n) (by omega),
    cpow_natCast_eq_pow q (57 + 2 * n) (by omega),
    cpow_natCast_eq_pow q (19 + 2 * n) (by omega),
    cpow_natCast_eq_pow q (57 - 2 * n) (by omega)]

private lemma norm_pow_lt_one {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

private lemma ramanujanTheta_neg_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) :
    ramanujanTheta (-(q ^ a)) (-(q ^ b)) ≠ 0 := by
  have hqab : ‖(-(q ^ a)) * (-(q ^ b))‖ < 1 := by
    rw [neg_mul_neg, ← pow_add]
    exact norm_pow_lt_one hq (by omega)
  rw [ramanujanTheta_eq_qPochhammerInf hqab, qPochhammerInf₃_def, neg_neg, neg_neg,
    neg_mul_neg, ← pow_add]
  have hab_lt : ‖q ^ (a + b)‖ < 1 := norm_pow_lt_one hq (by omega)
  exact mul_ne_zero
    (mul_ne_zero
      (qPochhammerInf_ne_zero_of_norm_lt_one hab_lt (norm_pow_lt_one hq ha))
      (qPochhammerInf_ne_zero_of_norm_lt_one hab_lt (norm_pow_lt_one hq hb)))
    (qPochhammerInf_ne_zero_of_norm_lt_one hab_lt hab_lt)

/-- Convergence of `order76YCF n q` to `order76Y n q` for `1 ≤ n ≤ 9`, `q ≠ 0`, `‖q‖ < 1`. -/
theorem order76YCF_tendsto {n : ℕ} (hn1 : 1 ≤ n) (hn9 : n ≤ 9) {q : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) :
    Tendsto (order76YCF n q).convs atTop (nhds (order76Y n q)) := by
  obtain ⟨_, _, _, e4, e5, _, _⟩ := order76_exps hn1 hn9
  have h76 : ‖q ^ 76‖ < 1 := norm_pow_lt_one hq (by norm_num)
  rw [order76YCF_def, order76Y_def]
  refine evenOrderSCF_tendsto (k := 76) (by norm_num) hq0 hq ?_ ?_
  · rw [e4, Complex.cpow_natCast]
    exact qPochhammerInf_ne_zero_of_norm_lt_one h76 (norm_pow_lt_one hq (by omega))
  · rw [e5, Complex.cpow_natCast]
    exact qPochhammerInf_ne_zero_of_norm_lt_one h76 (norm_pow_lt_one hq (by omega))

/-! ### Sharp Repaired Theorem 4.1 (Eqs. (4.1)–(4.9)) -/

/-- Sharp repaired difference identity for `order76Y n q` when `1 ≤ n ≤ 9`, `q ≠ 0`, and
`‖q‖ < 1`: the factor multiplying $f(-q^{2n}, -q^{38 - 2n})$ is $\phi(+q^{19})$. -/
theorem theorem_4_1_sub {n : ℕ} (hn1 : 1 ≤ n) (hn9 : n ≤ 9) {q : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) :
    1 / order76Y n q - order76Y n q =
      (ramanujanPhi (q ^ 19) * ramanujanTheta (-(q ^ (2 * n))) (-(q ^ (38 - 2 * n)))) /
        (q ^ n * ramanujanPsi (q ^ 38) *
          ramanujanTheta (-(q ^ (19 - 2 * n))) (-(q ^ (19 + 2 * n)))) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := order76_exps hn1 hn9
  have hA : ramanujanTheta (-(q ^ (((76 : ℕ) : ℂ) / 4 + (4 * (((n : ℂ) + 1) / 2) - 2))))
      (-(q ^ (3 * ((76 : ℕ) : ℂ) / 4 - (4 * (((n : ℂ) + 1) / 2) - 2)))) ≠ 0 := by
    rw [e4, e5, Complex.cpow_natCast, Complex.cpow_natCast]
    exact ramanujanTheta_neg_pow_ne_zero hq (by omega) (by omega)
  have hB : ramanujanTheta (-(q ^ (((76 : ℕ) : ℂ) / 4 - (4 * (((n : ℂ) + 1) / 2) - 2))))
      (-(q ^ (3 * ((76 : ℕ) : ℂ) / 4 + (4 * (((n : ℂ) + 1) / 2) - 2)))) ≠ 0 := by
    rw [e2, e3, Complex.cpow_natCast, Complex.cpow_natCast]
    exact ramanujanTheta_neg_pow_ne_zero hq (by omega) (by omega)
  have hth := theorem_1_1_sub (k := 76) (i := ((n : ℂ) + 1) / 2) (by norm_num) hq0 hq hA hB
  rw [← order76Y_def, e1, e2, e4, e7, e6,
    show ((76 : ℕ) : ℂ) / 4 = ((19 : ℕ) : ℂ) by norm_num,
    show ((76 : ℕ) : ℂ) / 2 = ((38 : ℕ) : ℂ) by norm_num] at hth
  simpa only [Complex.cpow_natCast] using hth

/-- Sharp repaired sum identity for `order76Y n q` when `1 ≤ n ≤ 9`, `q ≠ 0`, and `‖q‖ < 1`:
the factor multiplying $f(q^{2n}, q^{38 - 2n})$ is $\phi(-q^{19})$. -/
theorem theorem_4_1_add {n : ℕ} (hn1 : 1 ≤ n) (hn9 : n ≤ 9) {q : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) :
    1 / order76Y n q + order76Y n q =
      (ramanujanPhi (-(q ^ 19)) * ramanujanTheta (q ^ (2 * n)) (q ^ (38 - 2 * n))) /
        (q ^ n * ramanujanPsi (q ^ 38) *
          ramanujanTheta (-(q ^ (19 - 2 * n))) (-(q ^ (19 + 2 * n)))) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := order76_exps hn1 hn9
  have hA : ramanujanTheta (-(q ^ (((76 : ℕ) : ℂ) / 4 + (4 * (((n : ℂ) + 1) / 2) - 2))))
      (-(q ^ (3 * ((76 : ℕ) : ℂ) / 4 - (4 * (((n : ℂ) + 1) / 2) - 2)))) ≠ 0 := by
    rw [e4, e5, Complex.cpow_natCast, Complex.cpow_natCast]
    exact ramanujanTheta_neg_pow_ne_zero hq (by omega) (by omega)
  have hB : ramanujanTheta (-(q ^ (((76 : ℕ) : ℂ) / 4 - (4 * (((n : ℂ) + 1) / 2) - 2))))
      (-(q ^ (3 * ((76 : ℕ) : ℂ) / 4 + (4 * (((n : ℂ) + 1) / 2) - 2)))) ≠ 0 := by
    rw [e2, e3, Complex.cpow_natCast, Complex.cpow_natCast]
    exact ramanujanTheta_neg_pow_ne_zero hq (by omega) (by omega)
  have hth := theorem_1_1_add (k := 76) (i := ((n : ℂ) + 1) / 2) (by norm_num) hq0 hq hA hB
  rw [← order76Y_def, e1, e2, e4, e7, e6,
    show ((76 : ℕ) : ℂ) / 4 = ((19 : ℕ) : ℂ) by norm_num,
    show ((76 : ℕ) : ℂ) / 2 = ((38 : ℕ) : ℂ) by norm_num] at hth
  simpa only [Complex.cpow_natCast] using hth

/-! ### Disproof of the Literal Sign Misprint in Theorem 4.1 -/

private lemma ramanujanPhi_pos_real_ne_neg {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ramanujanPhi (x : ℂ) ≠ ramanujanPhi (-(x : ℂ)) := by
  have hx_norm : ‖(x : ℂ)‖ < 1 := by simpa [abs_of_pos hx0] using hx1
  have hsum1 : Summable fun n : ℤ ↦ (x : ℂ) ^ (n.natAbs ^ 2) := by
    simpa only [← pow_add, triPos_add_triNeg] using
      summable_ramanujanTheta (a := (x : ℂ)) (b := (x : ℂ))
        (by rw [← sq, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx_norm two_ne_zero)
  have hsum2 : Summable fun n : ℤ ↦ (-(x : ℂ)) ^ (n.natAbs ^ 2) := by
    simpa only [← pow_add, triPos_add_triNeg] using
      summable_ramanujanTheta (a := -(x : ℂ)) (b := -(x : ℂ))
        (by rw [neg_mul_neg, ← sq, norm_pow]
            exact pow_lt_one₀ (norm_nonneg _) hx_norm two_ne_zero)
  have hre : (ramanujanPhi (x : ℂ) - ramanujanPhi (-(x : ℂ))).re =
      ∑' n : ℤ, (((x : ℂ) ^ (n.natAbs ^ 2) - (-(x : ℂ)) ^ (n.natAbs ^ 2)).re) := by
    rw [ramanujanPhi_eq_tsum, ramanujanPhi_eq_tsum, ← hsum1.tsum_sub hsum2]
    exact Complex.re_tsum (hsum1.sub hsum2)
  have hsum_re : Summable fun n : ℤ ↦
      ((x : ℂ) ^ (n.natAbs ^ 2) - (-(x : ℂ)) ^ (n.natAbs ^ 2)).re :=
    Complex.reCLM.summable (hsum1.sub hsum2)
  have hterm_eq : ∀ n : ℤ, ((x : ℂ) ^ (n.natAbs ^ 2) - (-(x : ℂ)) ^ (n.natAbs ^ 2)).re =
      (1 - (-1 : ℝ) ^ (n.natAbs ^ 2)) * x ^ (n.natAbs ^ 2) := fun n ↦ by
    have h1 : ((x : ℂ) ^ (n.natAbs ^ 2)).re = x ^ (n.natAbs ^ 2) := by
      have hc : (x : ℂ) ^ (n.natAbs ^ 2) = ((x ^ (n.natAbs ^ 2) : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.ofReal_re]
    have h2 : ((-(x : ℂ)) ^ (n.natAbs ^ 2)).re =
        (-1 : ℝ) ^ (n.natAbs ^ 2) * x ^ (n.natAbs ^ 2) := by
      rw [neg_eq_neg_one_mul (x : ℂ), mul_pow]
      have hsub : ((-1 : ℂ) ^ (n.natAbs ^ 2) * (x : ℂ) ^ (n.natAbs ^ 2)) =
          ((((-1 : ℝ) ^ (n.natAbs ^ 2) * x ^ (n.natAbs ^ 2) : ℝ)) : ℂ) := by
        push_cast; rfl
      rw [hsub, Complex.ofReal_re]
    rw [Complex.sub_re, h1, h2]
    ring
  have hnonneg : ∀ n : ℤ, 0 ≤ ((x : ℂ) ^ (n.natAbs ^ 2) - (-(x : ℂ)) ^ (n.natAbs ^ 2)).re := by
    intro n
    rw [hterm_eq]
    have hsign : 0 ≤ 1 - (-1 : ℝ) ^ (n.natAbs ^ 2) := by
      rcases Nat.even_or_odd (n.natAbs ^ 2) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hev : Even (n.natAbs ^ 2) := ⟨k, hk⟩
        rw [hev.neg_one_pow]; norm_num
      · have hodd : Odd (n.natAbs ^ 2) := ⟨k, hk⟩
        rw [hodd.neg_one_pow]; norm_num
    exact mul_nonneg hsign (pow_nonneg hx0.le _)
  have hone : (2 * x : ℝ) ≤
      ((x : ℂ) ^ ((1 : ℤ).natAbs ^ 2) - (-(x : ℂ)) ^ ((1 : ℤ).natAbs ^ 2)).re := by
    rw [hterm_eq]
    simp only [Int.natAbs_one, one_pow, pow_one]
    linarith
  have hle : ((x : ℂ) ^ ((1 : ℤ).natAbs ^ 2) - (-(x : ℂ)) ^ ((1 : ℤ).natAbs ^ 2)).re ≤
      ∑' n : ℤ, ((x : ℂ) ^ (n.natAbs ^ 2) - (-(x : ℂ)) ^ (n.natAbs ^ 2)).re :=
    Summable.le_tsum hsum_re (1 : ℤ) fun n _ ↦ hnonneg n
  intro heq
  rw [heq, sub_self, Complex.zero_re] at hre
  linarith

private lemma order76_half_den_ne_zero {n : ℕ} (hn1 : 1 ≤ n) (hn9 : n ≤ 9) :
    (1 / 2 : ℂ) ^ n * ramanujanPsi ((1 / 2 : ℂ) ^ 38) *
      ramanujanTheta (-((1 / 2 : ℂ) ^ (19 - 2 * n))) (-((1 / 2 : ℂ) ^ (19 + 2 * n))) ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hpsi : ramanujanPsi ((1 / 2 : ℂ) ^ 38) ≠ 0 := by
    have h38 : ‖(1 / 2 : ℂ) ^ 38‖ < 1 := norm_pow_lt_one hq (by norm_num)
    have h76 : ‖((1 / 2 : ℂ) ^ 38) ^ 2‖ < 1 := by
      rw [← pow_mul]; exact norm_pow_lt_one hq (by norm_num)
    rw [ramanujanPsi_eq_qPochhammerInf h38]
    exact div_ne_zero
      (qPochhammerInf_ne_zero_of_norm_lt_one h76 h76)
      (qPochhammerInf_ne_zero_of_norm_lt_one h76 h38)
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero n (by norm_num)) hpsi)
    (ramanujanTheta_neg_pow_ne_zero hq (by omega) (by omega))

/-- Disproof of the difference identity with literal $\phi(-(1/2)^{19})$ factor: at `q = 1 / 2`,
$1 / Y_n(1/2) - Y_n(1/2)$ differs from the literal RHS for every `1 ≤ n ≤ 9`. -/
theorem theorem_4_1_literal_sub_false {n : ℕ} (hn1 : 1 ≤ n) (hn9 : n ≤ 9) :
    1 / order76Y n (1 / 2) - order76Y n (1 / 2) ≠
      (ramanujanPhi (-((1 / 2 : ℂ) ^ 19)) *
          ramanujanTheta (-((1 / 2 : ℂ) ^ (2 * n))) (-((1 / 2 : ℂ) ^ (38 - 2 * n)))) /
        ((1 / 2 : ℂ) ^ n * ramanujanPsi ((1 / 2 : ℂ) ^ 38) *
          ramanujanTheta (-((1 / 2 : ℂ) ^ (19 - 2 * n))) (-((1 / 2 : ℂ) ^ (19 + 2 * n)))) := by
  have htrue := theorem_4_1_sub hn1 hn9 (q := 1 / 2) (by norm_num) (by norm_num)
  rw [htrue]
  have hden := order76_half_den_ne_zero hn1 hn9
  have hth : ramanujanTheta (-((1 / 2 : ℂ) ^ (2 * n))) (-((1 / 2 : ℂ) ^ (38 - 2 * n))) ≠ 0 :=
    ramanujanTheta_neg_pow_ne_zero (by norm_num) (by omega) (by omega)
  have hphi : ramanujanPhi ((1 / 2 : ℂ) ^ 19) ≠ ramanujanPhi (-((1 / 2 : ℂ) ^ 19)) := by
    simpa [show (((1 / 2 : ℝ) ^ 19 : ℝ) : ℂ) = (1 / 2 : ℂ) ^ 19 by push_cast; rfl] using
      ramanujanPhi_pos_real_ne_neg (x := (1 / 2 : ℝ) ^ 19) (by positivity)
        (pow_lt_one₀ (by norm_num) (by norm_num) (by norm_num))
  intro heq
  have hnum := (div_eq_div_iff hden hden).mp heq
  have hnum' : ramanujanPhi ((1 / 2 : ℂ) ^ 19) *
      ramanujanTheta (-((1 / 2 : ℂ) ^ (2 * n))) (-((1 / 2 : ℂ) ^ (38 - 2 * n))) =
      ramanujanPhi (-((1 / 2 : ℂ) ^ 19)) *
        ramanujanTheta (-((1 / 2 : ℂ) ^ (2 * n))) (-((1 / 2 : ℂ) ^ (38 - 2 * n))) :=
    mul_right_cancel₀ hden hnum
  exact hphi (mul_right_cancel₀ hth hnum')

/-- Disproof of the sum identity with literal $\phi((1/2)^{19})$ factor: at `q = 1 / 2`,
$1 / Y_n(1/2) + Y_n(1/2)$ differs from the literal RHS for every `1 ≤ n ≤ 9`. -/
theorem theorem_4_1_literal_add_false {n : ℕ} (hn1 : 1 ≤ n) (hn9 : n ≤ 9) :
    1 / order76Y n (1 / 2) + order76Y n (1 / 2) ≠
      (ramanujanPhi ((1 / 2 : ℂ) ^ 19) *
          ramanujanTheta ((1 / 2 : ℂ) ^ (2 * n)) ((1 / 2 : ℂ) ^ (38 - 2 * n))) /
        ((1 / 2 : ℂ) ^ n * ramanujanPsi ((1 / 2 : ℂ) ^ 38) *
          ramanujanTheta (-((1 / 2 : ℂ) ^ (19 - 2 * n))) (-((1 / 2 : ℂ) ^ (19 + 2 * n)))) := by
  have htrue := theorem_4_1_add hn1 hn9 (q := 1 / 2) (by norm_num) (by norm_num)
  rw [htrue]
  have hden := order76_half_den_ne_zero hn1 hn9
  have hth : ramanujanTheta ((1 / 2 : ℂ) ^ (2 * n)) ((1 / 2 : ℂ) ^ (38 - 2 * n)) ≠ 0 := by
    have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
    have h38 : ‖(1 / 2 : ℂ) ^ (2 * n) * (1 / 2 : ℂ) ^ (38 - 2 * n)‖ < 1 := by
      rw [← pow_add, show 2 * n + (38 - 2 * n) = 38 by omega]
      exact norm_pow_lt_one hq (by norm_num)
    rw [ramanujanTheta_eq_qPochhammerInf h38, qPochhammerInf₃_def, ← pow_add,
      show 2 * n + (38 - 2 * n) = 38 by omega]
    have h38' : ‖(1 / 2 : ℂ) ^ 38‖ < 1 := norm_pow_lt_one hq (by norm_num)
    exact mul_ne_zero
      (mul_ne_zero
        (qPochhammerInf_ne_zero_of_norm_lt_one h38' (by simpa using norm_pow_lt_one hq (by omega)))
        (qPochhammerInf_ne_zero_of_norm_lt_one h38' (by simpa using norm_pow_lt_one hq (by omega))))
      (qPochhammerInf_ne_zero_of_norm_lt_one h38' h38')
  have hphi : ramanujanPhi (-((1 / 2 : ℂ) ^ 19)) ≠ ramanujanPhi ((1 / 2 : ℂ) ^ 19) := by
    symm
    simpa [show (((1 / 2 : ℝ) ^ 19 : ℝ) : ℂ) = (1 / 2 : ℂ) ^ 19 by push_cast; rfl] using
      ramanujanPhi_pos_real_ne_neg (x := (1 / 2 : ℝ) ^ 19) (by positivity)
        (pow_lt_one₀ (by norm_num) (by norm_num) (by norm_num))
  intro heq
  have hnum := (div_eq_div_iff hden hden).mp heq
  have hnum' : ramanujanPhi (-((1 / 2 : ℂ) ^ 19)) *
      ramanujanTheta ((1 / 2 : ℂ) ^ (2 * n)) ((1 / 2 : ℂ) ^ (38 - 2 * n)) =
      ramanujanPhi ((1 / 2 : ℂ) ^ 19) *
        ramanujanTheta ((1 / 2 : ℂ) ^ (2 * n)) ((1 / 2 : ℂ) ^ (38 - 2 * n)) :=
    mul_right_cancel₀ hden hnum
  exact hphi (mul_right_cancel₀ hth hnum')

/-- Bundled counterexample witness for the literal sign pairing at `q = 1 / 2` across all
`n` with `1 ≤ n ≤ 9`. -/
theorem theorem_4_1_literal_disproof :
    ∀ n : ℕ, 1 ≤ n → n ≤ 9 →
      (1 / order76Y n (1 / 2) - order76Y n (1 / 2) ≠
        (ramanujanPhi (-((1 / 2 : ℂ) ^ 19)) *
            ramanujanTheta (-((1 / 2 : ℂ) ^ (2 * n))) (-((1 / 2 : ℂ) ^ (38 - 2 * n)))) /
          ((1 / 2 : ℂ) ^ n * ramanujanPsi ((1 / 2 : ℂ) ^ 38) *
            ramanujanTheta (-((1 / 2 : ℂ) ^ (19 - 2 * n))) (-((1 / 2 : ℂ) ^ (19 + 2 * n))))) ∧
      (1 / order76Y n (1 / 2) + order76Y n (1 / 2) ≠
        (ramanujanPhi ((1 / 2 : ℂ) ^ 19) *
            ramanujanTheta ((1 / 2 : ℂ) ^ (2 * n)) ((1 / 2 : ℂ) ^ (38 - 2 * n))) /
          ((1 / 2 : ℂ) ^ n * ramanujanPsi ((1 / 2 : ℂ) ^ 38) *
            ramanujanTheta (-((1 / 2 : ℂ) ^ (19 - 2 * n))) (-((1 / 2 : ℂ) ^ (19 + 2 * n))))) :=
  fun _ hn1 hn9 ↦ ⟨theorem_4_1_literal_sub_false hn1 hn9, theorem_4_1_literal_add_false hn1 hn9⟩

/-! ### Base-$q^{76}$ Product Identities for `Y_9(q)` (Section 5) -/

private lemma qPochhammerInf_pow19_split {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (q ^ 19) (q ^ 19) =
      qPochhammerInfPM 19 76 q * qPochhammerInf (q ^ 38) (q ^ 76) *
        qPochhammerInf (q ^ 76) (q ^ 76) := by
  have h19 : ‖q ^ 19‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have h38 : ‖q ^ 38‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hs1 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 19) h19
  have hs2 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 19) h38
  have hs3 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 38) h38
  rw [show (q ^ 19) ^ 2 = q ^ 38 by ring, show q ^ 19 * q ^ 19 = q ^ 38 by ring] at hs1
  rw [show (q ^ 38) ^ 2 = q ^ 76 by ring, show q ^ 19 * q ^ 38 = q ^ 57 by ring] at hs2
  rw [show (q ^ 38) ^ 2 = q ^ 76 by ring, show q ^ 38 * q ^ 38 = q ^ 76 by ring] at hs3
  rw [hs1, hs2, hs3, qPochhammerInfPM_def, qPochhammerInf₂_def, show 76 - 19 = 57 by norm_num]
  ring

private lemma qPochhammerInf_pow38_split {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (q ^ 38) (q ^ 38) =
      qPochhammerInf (q ^ 38) (q ^ 76) * qPochhammerInf (q ^ 76) (q ^ 76) := by
  have h38 : ‖q ^ 38‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hs := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 38) h38
  simpa only [show (q ^ 38) ^ 2 = q ^ 76 by ring, show q ^ 38 * q ^ 38 = q ^ 76 by ring] using hs

private lemma ramanujanPhi_pow19_prod {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPhi (q ^ 19) =
      (qPochhammerInf (q ^ 38) (q ^ 76) ^ 3 * qPochhammerInf (q ^ 76) (q ^ 76)) /
        qPochhammerInfPM 19 76 q ^ 2 := by
  have h19 : ‖q ^ 19‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have h38 : ‖q ^ 38‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have h76 : ‖q ^ 76‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hneg19 : qPochhammerInf (-(q ^ 19)) (q ^ 38) * qPochhammerInf (q ^ 19) (q ^ 38) =
      qPochhammerInf (q ^ 38) (q ^ 76) := by
    have hs := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 19) h38
    rw [show (q ^ 19) ^ 2 = q ^ 38 by ring, show (q ^ 38) ^ 2 = q ^ 76 by ring, mul_comm] at hs
    exact hs.symm
  have hpos19 : qPochhammerInf (q ^ 19) (q ^ 38) = qPochhammerInfPM 19 76 q := by
    have hs := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 19) h38
    rw [show (q ^ 38) ^ 2 = q ^ 76 by ring, show q ^ 19 * q ^ 38 = q ^ 57 by ring] at hs
    rw [qPochhammerInfPM_def, qPochhammerInf₂_def, show 76 - 19 = 57 by norm_num]
    exact hs
  have hpm19_nz : qPochhammerInfPM 19 76 q ≠ 0 := by
    rw [qPochhammerInfPM_def, qPochhammerInf₂_def]
    exact mul_ne_zero
      (qPochhammerInf_ne_zero_of_norm_lt_one h76 (norm_pow_lt_one hq (by norm_num)))
      (qPochhammerInf_ne_zero_of_norm_lt_one h76 (norm_pow_lt_one hq (by norm_num)))
  have hneg19_eq : qPochhammerInf (-(q ^ 19)) (q ^ 38) =
      qPochhammerInf (q ^ 38) (q ^ 76) / qPochhammerInfPM 19 76 q := by
    rw [eq_div_iff hpm19_nz, ← hpos19]
    exact hneg19
  rw [ramanujanPhi_eq_qPochhammerInf_sq h19, show (q ^ 19) ^ 2 = q ^ 38 by ring, hneg19_eq,
    qPochhammerInf_pow38_split hq, div_pow]
  ring

private lemma ramanujanPhi_neg_pow19_prod {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPhi (-(q ^ 19)) =
      qPochhammerInfPM 19 76 q ^ 2 * qPochhammerInf (q ^ 38) (q ^ 76) *
        qPochhammerInf (q ^ 76) (q ^ 76) := by
  have h19 : ‖q ^ 19‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have h38 : ‖q ^ 38‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have h76 : ‖q ^ 76‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have h38_nz : qPochhammerInf (q ^ 38) (q ^ 76) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one h76 h38
  have h76_nz : qPochhammerInf (q ^ 76) (q ^ 76) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one h76 h76
  rw [ramanujanPhi_neg_eq_qPochhammerInf h19, show (q ^ 19) ^ 2 = q ^ 38 by ring,
    qPochhammerInf_pow19_split hq, qPochhammerInf_pow38_split hq]
  field_simp [h38_nz, h76_nz]

private lemma ramanujanPsi_pow38_prod {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanPsi (q ^ 38) =
      qPochhammerInf (q ^ 76) (q ^ 76) / qPochhammerInf (q ^ 38) (q ^ 76) := by
  have h38 : ‖q ^ 38‖ < 1 := norm_pow_lt_one hq (by norm_num)
  rw [ramanujanPsi_eq_qPochhammerInf h38, show (q ^ 38) ^ 2 = q ^ 76 by ring]

private lemma ramanujanTheta_neg_split38 {a : ℕ} (ha1 : 1 ≤ a) (ha37 : a ≤ 37) {q : ℂ}
    (hq : ‖q‖ < 1) :
    ramanujanTheta (-(q ^ a)) (-(q ^ (38 - a))) =
      qPochhammerInfPM a 76 q * qPochhammerInfPM (38 - a) 76 q *
        qPochhammerInf (q ^ 38) (q ^ 76) * qPochhammerInf (q ^ 76) (q ^ 76) := by
  have h38 : ‖q ^ 38‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hab : ‖(-(q ^ a)) * (-(q ^ (38 - a)))‖ < 1 := by
    rw [neg_mul_neg, ← pow_add, show a + (38 - a) = 38 by omega]
    exact h38
  have hs1 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ a) h38
  have hs2 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ (38 - a)) h38
  rw [show (q ^ 38) ^ 2 = q ^ 76 by ring, ← pow_add, show a + 38 = 76 - (38 - a) by omega] at hs1
  rw [show (q ^ 38) ^ 2 = q ^ 76 by ring, ← pow_add, show 38 - a + 38 = 76 - a by omega] at hs2
  rw [ramanujanTheta_eq_qPochhammerInf hab, qPochhammerInf₃_def, neg_neg, neg_neg, neg_mul_neg,
    ← pow_add, show a + (38 - a) = 38 by omega, hs1, hs2, qPochhammerInf_pow38_split hq,
    qPochhammerInfPM_def, qPochhammerInfPM_def, qPochhammerInf₂_def, qPochhammerInf₂_def]
  ring

private lemma ramanujanTheta_pos_18_20_prod {q : ℂ} (hq : ‖q‖ < 1) :
    ramanujanTheta (q ^ 18) (q ^ 20) =
      (qPochhammerInfPM 36 76 q * qPochhammerInf (q ^ 38) (q ^ 76) *
          qPochhammerInf (q ^ 76) (q ^ 76)) /
        (qPochhammerInfPM 18 76 q * qPochhammerInfPM 20 76 q) := by
  have h38 : ‖q ^ 38‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have h76 : ‖q ^ 76‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have h18_nz : qPochhammerInf (q ^ 18) (q ^ 38) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one h38 (norm_pow_lt_one hq (by norm_num))
  have h20_nz : qPochhammerInf (q ^ 20) (q ^ 38) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one h38 (norm_pow_lt_one hq (by norm_num))
  have hs18 := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 18) h38
  have hs20 := QCalculus.qPochhammerInf_sq_eq_mul_neg (q ^ 20) h38
  rw [show (q ^ 18) ^ 2 = q ^ 36 by ring, show (q ^ 38) ^ 2 = q ^ 76 by ring, mul_comm] at hs18
  rw [show (q ^ 20) ^ 2 = q ^ 40 by ring, show (q ^ 38) ^ 2 = q ^ 76 by ring, mul_comm] at hs20
  have hn18 : qPochhammerInf (-(q ^ 18)) (q ^ 38) =
      qPochhammerInf (q ^ 36) (q ^ 76) / qPochhammerInf (q ^ 18) (q ^ 38) :=
    (eq_div_iff h18_nz).mpr hs18.symm
  have hn20 : qPochhammerInf (-(q ^ 20)) (q ^ 38) =
      qPochhammerInf (q ^ 40) (q ^ 76) / qPochhammerInf (q ^ 20) (q ^ 38) :=
    (eq_div_iff h20_nz).mpr hs20.symm
  have ho18 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 18) h38
  have ho20 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 20) h38
  rw [show (q ^ 38) ^ 2 = q ^ 76 by ring, show q ^ 18 * q ^ 38 = q ^ 56 by ring] at ho18
  rw [show (q ^ 38) ^ 2 = q ^ 76 by ring, show q ^ 20 * q ^ 38 = q ^ 58 by ring] at ho20
  have hab : ‖q ^ 18 * q ^ 20‖ < 1 := by
    rw [← pow_add, show 18 + 20 = 38 by norm_num]; exact h38
  rw [ramanujanTheta_eq_qPochhammerInf hab, qPochhammerInf₃_def, ← pow_add,
    show 18 + 20 = 38 by norm_num, hn18, hn20, ho18, ho20, qPochhammerInf_pow38_split hq,
    qPochhammerInfPM_def, qPochhammerInfPM_def, qPochhammerInfPM_def,
    qPochhammerInf₂_def, qPochhammerInf₂_def, qPochhammerInf₂_def]
  simp only [show 76 - 36 = 40 by norm_num, show 76 - 18 = 58 by norm_num,
    show 76 - 20 = 56 by norm_num]
  ring

private lemma qPochhammerInfPM_ne_zero {r : ℕ} (hr1 : 1 ≤ r) (hr75 : r ≤ 75) {q : ℂ}
    (hq : ‖q‖ < 1) : qPochhammerInfPM r 76 q ≠ 0 := by
  have h76 : ‖q ^ 76‖ < 1 := norm_pow_lt_one hq (by norm_num)
  rw [qPochhammerInfPM_def, qPochhammerInf₂_def]
  exact mul_ne_zero
    (qPochhammerInf_ne_zero_of_norm_lt_one h76 (norm_pow_lt_one hq hr1))
    (qPochhammerInf_ne_zero_of_norm_lt_one h76 (norm_pow_lt_one hq (by omega)))

/-- Base-$q^{76}$ infinite-product difference identity for $Y_9$ when `‖q‖ < 1`, noting
`(q^{38±}; q^{76})_\infty^2 = (q^{38}; q^{76})_\infty^4`. -/
theorem order76Y9_sub_prod {q : ℂ} (hq : ‖q‖ < 1) :
    (qPochhammerInfPM 18 76 q * qPochhammerInfPM 20 76 q *
        qPochhammerInfPM 1 76 q ^ 2 * qPochhammerInfPM 38 76 q ^ 2)⁻¹ -
      q ^ 18 * (qPochhammerInfPM 18 76 q * qPochhammerInfPM 20 76 q *
        qPochhammerInfPM 37 76 q ^ 2 * qPochhammerInfPM 38 76 q ^ 2)⁻¹ =
      (qPochhammerInfPM 1 76 q ^ 2 * qPochhammerInfPM 19 76 q ^ 2 *
        qPochhammerInfPM 37 76 q ^ 2)⁻¹ := by
  by_cases hq0 : q = 0
  · subst hq0
    simp only [qPochhammerInfPM_def, qPochhammerInf₂_def]
    norm_num
  have h1 := qPochhammerInfPM_ne_zero (r := 1) (by norm_num) (by norm_num) hq
  have h18 := qPochhammerInfPM_ne_zero (r := 18) (by norm_num) (by norm_num) hq
  have h19 := qPochhammerInfPM_ne_zero (r := 19) (by norm_num) (by norm_num) hq
  have h20 := qPochhammerInfPM_ne_zero (r := 20) (by norm_num) (by norm_num) hq
  have h37 := qPochhammerInfPM_ne_zero (r := 37) (by norm_num) (by norm_num) hq
  have h38 : qPochhammerInf (q ^ 38) (q ^ 76) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one hq (by norm_num))
      (norm_pow_lt_one hq (by norm_num))
  have h38pm : qPochhammerInfPM 38 76 q = qPochhammerInf (q ^ 38) (q ^ 76) ^ 2 := by
    rw [qPochhammerInfPM_def, qPochhammerInf₂_def, show 76 - 38 = 38 by norm_num, sq]
  have h76_nz : qPochhammerInf (q ^ 76) (q ^ 76) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one hq (by norm_num))
      (norm_pow_lt_one hq (by norm_num))
  have hy9 : order76Y 9 q = q ^ 9 * (qPochhammerInfPM 1 76 q / qPochhammerInfPM 37 76 q) := by
    rw [order76Y_eq_qPochhammerInf (n := 9) (by norm_num) (by norm_num) q, qPochhammerInfPM_def,
      qPochhammerInfPM_def]
  have h49 := theorem_4_1_sub (n := 9) (by norm_num) (by norm_num) hq0 hq
  simp only [show 19 - 2 * 9 = 1 by norm_num, show 19 + 2 * 9 = 37 by norm_num,
    show 2 * 9 = 18 by norm_num, show 38 - 2 * 9 = 20 by norm_num] at h49
  have hrhs_simp :
      (ramanujanPhi (q ^ 19) * ramanujanTheta (-(q ^ 18)) (-(q ^ 20))) /
          (q ^ 9 * ramanujanPsi (q ^ 38) * ramanujanTheta (-(q ^ 1)) (-(q ^ 37))) =
        (qPochhammerInfPM 18 76 q * qPochhammerInfPM 20 76 q *
            qPochhammerInf (q ^ 38) (q ^ 76) ^ 4) /
          (q ^ 9 * qPochhammerInfPM 1 76 q * qPochhammerInfPM 37 76 q *
            qPochhammerInfPM 19 76 q ^ 2) := by
    rw [ramanujanPhi_pow19_prod hq,
      ramanujanTheta_neg_split38 (a := 18) (by norm_num) (by norm_num) hq,
      ramanujanPsi_pow38_prod hq,
      ramanujanTheta_neg_split38 (a := 1) (by norm_num) (by norm_num) hq]
    simp only [show 38 - 18 = 20 by norm_num, show 38 - 1 = 37 by norm_num]
    field_simp [hq0, h1, h18, h19, h20, h37, h38, h76_nz]
  have hq9_sub :
      qPochhammerInfPM 37 76 q / qPochhammerInfPM 1 76 q -
          q ^ 18 * (qPochhammerInfPM 1 76 q / qPochhammerInfPM 37 76 q) =
        (qPochhammerInfPM 18 76 q * qPochhammerInfPM 20 76 q *
            qPochhammerInf (q ^ 38) (q ^ 76) ^ 4) /
          (qPochhammerInfPM 1 76 q * qPochhammerInfPM 37 76 q *
            qPochhammerInfPM 19 76 q ^ 2) := by
    have hmul := congrArg (fun t : ℂ ↦ q ^ 9 * t) h49
    rw [hy9, hrhs_simp] at hmul
    have hmul_lhs : q ^ 9 * (1 / (q ^ 9 * (qPochhammerInfPM 1 76 q / qPochhammerInfPM 37 76 q)) -
        q ^ 9 * (qPochhammerInfPM 1 76 q / qPochhammerInfPM 37 76 q)) =
        qPochhammerInfPM 37 76 q / qPochhammerInfPM 1 76 q -
          q ^ 18 * (qPochhammerInfPM 1 76 q / qPochhammerInfPM 37 76 q) := by
      have hq9_nz : q ^ 9 ≠ 0 := pow_ne_zero 9 hq0
      field_simp [hq9_nz, h1, h37]
    have hmul_rhs :
        q ^ 9 * ((qPochhammerInfPM 18 76 q * qPochhammerInfPM 20 76 q *
            qPochhammerInf (q ^ 38) (q ^ 76) ^ 4) /
          (q ^ 9 * qPochhammerInfPM 1 76 q * qPochhammerInfPM 37 76 q *
            qPochhammerInfPM 19 76 q ^ 2)) =
        (qPochhammerInfPM 18 76 q * qPochhammerInfPM 20 76 q *
            qPochhammerInf (q ^ 38) (q ^ 76) ^ 4) /
          (qPochhammerInfPM 1 76 q * qPochhammerInfPM 37 76 q *
            qPochhammerInfPM 19 76 q ^ 2) := by
      have hq9_nz : q ^ 9 ≠ 0 := pow_ne_zero 9 hq0
      field_simp [hq9_nz, h1, h19, h37]
    rwa [hmul_lhs, hmul_rhs] at hmul
  rw [h38pm]
  have hscale := congrArg (fun t : ℂ ↦ t /
    (qPochhammerInfPM 18 76 q * qPochhammerInfPM 20 76 q * qPochhammerInfPM 1 76 q *
      qPochhammerInfPM 37 76 q * qPochhammerInf (q ^ 38) (q ^ 76) ^ 4)) hq9_sub
  have hl : (qPochhammerInfPM 37 76 q / qPochhammerInfPM 1 76 q -
      q ^ 18 * (qPochhammerInfPM 1 76 q / qPochhammerInfPM 37 76 q)) /
      (qPochhammerInfPM 18 76 q * qPochhammerInfPM 20 76 q * qPochhammerInfPM 1 76 q *
        qPochhammerInfPM 37 76 q * qPochhammerInf (q ^ 38) (q ^ 76) ^ 4) =
      (qPochhammerInfPM 18 76 q * qPochhammerInfPM 20 76 q * qPochhammerInfPM 1 76 q ^ 2 *
          (qPochhammerInf (q ^ 38) (q ^ 76) ^ 2) ^ 2)⁻¹ -
        q ^ 18 * (qPochhammerInfPM 18 76 q * qPochhammerInfPM 20 76 q *
          qPochhammerInfPM 37 76 q ^ 2 * (qPochhammerInf (q ^ 38) (q ^ 76) ^ 2) ^ 2)⁻¹ := by
    field_simp [h1, h18, h20, h37, h38]
  have hr : ((qPochhammerInfPM 18 76 q * qPochhammerInfPM 20 76 q *
        qPochhammerInf (q ^ 38) (q ^ 76) ^ 4) /
      (qPochhammerInfPM 1 76 q * qPochhammerInfPM 37 76 q * qPochhammerInfPM 19 76 q ^ 2)) /
      (qPochhammerInfPM 18 76 q * qPochhammerInfPM 20 76 q * qPochhammerInfPM 1 76 q *
        qPochhammerInfPM 37 76 q * qPochhammerInf (q ^ 38) (q ^ 76) ^ 4) =
      (qPochhammerInfPM 1 76 q ^ 2 * qPochhammerInfPM 19 76 q ^ 2 *
        qPochhammerInfPM 37 76 q ^ 2)⁻¹ := by
    field_simp [h1, h18, h19, h20, h37, h38]
  rwa [hl, hr] at hscale

/-- Base-$q^{76}$ infinite-product sum identity for $Y_9$ when `‖q‖ < 1`. -/
theorem order76Y9_add_prod {q : ℂ} (hq : ‖q‖ < 1) :
    (qPochhammerInfPM 36 76 q * qPochhammerInfPM 38 76 q *
        qPochhammerInfPM 1 76 q ^ 2 * qPochhammerInfPM 19 76 q ^ 2)⁻¹ +
      q ^ 18 * (qPochhammerInfPM 36 76 q * qPochhammerInfPM 38 76 q *
        qPochhammerInfPM 19 76 q ^ 2 * qPochhammerInfPM 37 76 q ^ 2)⁻¹ =
      (qPochhammerInfPM 18 76 q * qPochhammerInfPM 20 76 q *
        qPochhammerInfPM 1 76 q ^ 2 * qPochhammerInfPM 37 76 q ^ 2)⁻¹ := by
  by_cases hq0 : q = 0
  · subst hq0
    simp only [qPochhammerInfPM_def, qPochhammerInf₂_def]
    norm_num
  have h1 := qPochhammerInfPM_ne_zero (r := 1) (by norm_num) (by norm_num) hq
  have h18 := qPochhammerInfPM_ne_zero (r := 18) (by norm_num) (by norm_num) hq
  have h19 := qPochhammerInfPM_ne_zero (r := 19) (by norm_num) (by norm_num) hq
  have h20 := qPochhammerInfPM_ne_zero (r := 20) (by norm_num) (by norm_num) hq
  have h36 := qPochhammerInfPM_ne_zero (r := 36) (by norm_num) (by norm_num) hq
  have h37 := qPochhammerInfPM_ne_zero (r := 37) (by norm_num) (by norm_num) hq
  have h38 : qPochhammerInf (q ^ 38) (q ^ 76) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one hq (by norm_num))
      (norm_pow_lt_one hq (by norm_num))
  have h38pm : qPochhammerInfPM 38 76 q = qPochhammerInf (q ^ 38) (q ^ 76) ^ 2 := by
    rw [qPochhammerInfPM_def, qPochhammerInf₂_def, show 76 - 38 = 38 by norm_num, sq]
  have h76_nz : qPochhammerInf (q ^ 76) (q ^ 76) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one hq (by norm_num))
      (norm_pow_lt_one hq (by norm_num))
  have hy9 : order76Y 9 q = q ^ 9 * (qPochhammerInfPM 1 76 q / qPochhammerInfPM 37 76 q) := by
    rw [order76Y_eq_qPochhammerInf (n := 9) (by norm_num) (by norm_num) q, qPochhammerInfPM_def,
      qPochhammerInfPM_def]
  have h49 := theorem_4_1_add (n := 9) (by norm_num) (by norm_num) hq0 hq
  simp only [show 19 - 2 * 9 = 1 by norm_num, show 19 + 2 * 9 = 37 by norm_num,
    show 2 * 9 = 18 by norm_num, show 38 - 2 * 9 = 20 by norm_num] at h49
  have hrhs_simp :
      (ramanujanPhi (-(q ^ 19)) * ramanujanTheta (q ^ 18) (q ^ 20)) /
          (q ^ 9 * ramanujanPsi (q ^ 38) * ramanujanTheta (-(q ^ 1)) (-(q ^ 37))) =
        (qPochhammerInfPM 19 76 q ^ 2 * qPochhammerInfPM 36 76 q *
            qPochhammerInf (q ^ 38) (q ^ 76) ^ 2) /
          (q ^ 9 * qPochhammerInfPM 18 76 q * qPochhammerInfPM 20 76 q *
            qPochhammerInfPM 1 76 q * qPochhammerInfPM 37 76 q) := by
    rw [ramanujanPhi_neg_pow19_prod hq, ramanujanTheta_pos_18_20_prod hq,
      ramanujanPsi_pow38_prod hq,
      ramanujanTheta_neg_split38 (a := 1) (by norm_num) (by norm_num) hq]
    simp only [show 38 - 1 = 37 by norm_num]
    field_simp [hq0, h1, h18, h19, h20, h36, h37, h38, h76_nz]
  have hq9_add :
      qPochhammerInfPM 37 76 q / qPochhammerInfPM 1 76 q +
          q ^ 18 * (qPochhammerInfPM 1 76 q / qPochhammerInfPM 37 76 q) =
        (qPochhammerInfPM 19 76 q ^ 2 * qPochhammerInfPM 36 76 q *
            qPochhammerInf (q ^ 38) (q ^ 76) ^ 2) /
          (qPochhammerInfPM 18 76 q * qPochhammerInfPM 20 76 q *
            qPochhammerInfPM 1 76 q * qPochhammerInfPM 37 76 q) := by
    have hmul := congrArg (fun t : ℂ ↦ q ^ 9 * t) h49
    rw [hy9, hrhs_simp] at hmul
    have hmul_lhs : q ^ 9 * (1 / (q ^ 9 * (qPochhammerInfPM 1 76 q / qPochhammerInfPM 37 76 q)) +
        q ^ 9 * (qPochhammerInfPM 1 76 q / qPochhammerInfPM 37 76 q)) =
        qPochhammerInfPM 37 76 q / qPochhammerInfPM 1 76 q +
          q ^ 18 * (qPochhammerInfPM 1 76 q / qPochhammerInfPM 37 76 q) := by
      have hq9_nz : q ^ 9 ≠ 0 := pow_ne_zero 9 hq0
      field_simp [hq9_nz, h1, h37]
    have hmul_rhs :
        q ^ 9 * ((qPochhammerInfPM 19 76 q ^ 2 * qPochhammerInfPM 36 76 q *
            qPochhammerInf (q ^ 38) (q ^ 76) ^ 2) /
          (q ^ 9 * qPochhammerInfPM 18 76 q * qPochhammerInfPM 20 76 q *
            qPochhammerInfPM 1 76 q * qPochhammerInfPM 37 76 q)) =
        (qPochhammerInfPM 19 76 q ^ 2 * qPochhammerInfPM 36 76 q *
            qPochhammerInf (q ^ 38) (q ^ 76) ^ 2) /
          (qPochhammerInfPM 18 76 q * qPochhammerInfPM 20 76 q *
            qPochhammerInfPM 1 76 q * qPochhammerInfPM 37 76 q) := by
      have hq9_nz : q ^ 9 ≠ 0 := pow_ne_zero 9 hq0
      field_simp [hq9_nz, h1, h18, h20, h37]
    rwa [hmul_lhs, hmul_rhs] at hmul
  rw [h38pm]
  have hscale := congrArg (fun t : ℂ ↦ t /
    (qPochhammerInfPM 36 76 q * qPochhammerInf (q ^ 38) (q ^ 76) ^ 2 *
      qPochhammerInfPM 1 76 q * qPochhammerInfPM 37 76 q * qPochhammerInfPM 19 76 q ^ 2)) hq9_add
  have hl : (qPochhammerInfPM 37 76 q / qPochhammerInfPM 1 76 q +
      q ^ 18 * (qPochhammerInfPM 1 76 q / qPochhammerInfPM 37 76 q)) /
      (qPochhammerInfPM 36 76 q * qPochhammerInf (q ^ 38) (q ^ 76) ^ 2 *
        qPochhammerInfPM 1 76 q * qPochhammerInfPM 37 76 q * qPochhammerInfPM 19 76 q ^ 2) =
      (qPochhammerInfPM 36 76 q * qPochhammerInf (q ^ 38) (q ^ 76) ^ 2 *
          qPochhammerInfPM 1 76 q ^ 2 * qPochhammerInfPM 19 76 q ^ 2)⁻¹ +
        q ^ 18 * (qPochhammerInfPM 36 76 q * qPochhammerInf (q ^ 38) (q ^ 76) ^ 2 *
          qPochhammerInfPM 19 76 q ^ 2 * qPochhammerInfPM 37 76 q ^ 2)⁻¹ := by
    field_simp [h1, h19, h36, h37, h38]
  have hr : ((qPochhammerInfPM 19 76 q ^ 2 * qPochhammerInfPM 36 76 q *
        qPochhammerInf (q ^ 38) (q ^ 76) ^ 2) /
      (qPochhammerInfPM 18 76 q * qPochhammerInfPM 20 76 q *
        qPochhammerInfPM 1 76 q * qPochhammerInfPM 37 76 q)) /
      (qPochhammerInfPM 36 76 q * qPochhammerInf (q ^ 38) (q ^ 76) ^ 2 *
        qPochhammerInfPM 1 76 q * qPochhammerInfPM 37 76 q * qPochhammerInfPM 19 76 q ^ 2) =
      (qPochhammerInfPM 18 76 q * qPochhammerInfPM 20 76 q *
        qPochhammerInfPM 1 76 q ^ 2 * qPochhammerInfPM 37 76 q ^ 2)⁻¹ := by
    field_simp [h1, h18, h19, h20, h36, h37, h38]
  rwa [hl, hr] at hscale

/-- Non-vacuous witness instantiating `theorem_4_1_sub` at `n = 9`, `q = 1 / 2`. -/
theorem order76_nonvacuous_witness :
    1 / order76Y 9 (1 / 2) - order76Y 9 (1 / 2) =
      (ramanujanPhi ((1 / 2 : ℂ) ^ 19) *
          ramanujanTheta (-((1 / 2 : ℂ) ^ 18)) (-((1 / 2 : ℂ) ^ 20))) /
        ((1 / 2 : ℂ) ^ 9 * ramanujanPsi ((1 / 2 : ℂ) ^ 38) *
          ramanujanTheta (-((1 / 2 : ℂ) ^ 1)) (-((1 / 2 : ℂ) ^ 37))) := by
  simpa using theorem_4_1_sub (n := 9) (by norm_num) (by norm_num) (q := 1 / 2)
    (by norm_num) (by norm_num)

end Papers.arxiv_2607_13600
