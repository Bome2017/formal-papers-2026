module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carlos A. Cadavid, Paulina Hoyos, Jay Jorgenson, Lejla Smajlović, and J. D. Vélez,
"Diffusion Computation versus Quantum Computation: A Comparative Model for Order Finding and
Factoring", arXiv:2601.02518 (v1), https://arxiv.org/abs/2601.02518. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_02518.NumberTheoryParity

/-!
# Amplification, Dyadic Oddification, and Factoring-to-Order Reduction

Formalization of Section 3.2 of Cadavid, Hoyos, Jorgenson,
Smajlović, and Vélez (`arXiv:2601.02518v1`), together with concrete intended-domain witnesses
and sharpness/errata counterexamples at `N = 15` and `N = 21`.

## Main declarations

- `Papers.arxiv_2601_02518.strictMonoOn_successProb`,
  `Papers.arxiv_2601_02518.tendsto_successProb_atTop`,
  `Papers.arxiv_2601_02518.one_sub_successProb_le`,
  `Papers.arxiv_2601_02518.failure_prob_pow_le`: monotonicity, convergence to `1`, and
  independent-trial amplification bounds for `p(m) = 1 - (m + 1) / 2^m`.
- `Papers.arxiv_2601_02518.orderOf_generator_pow`: order formula `ord_G(u^d) = n / gcd(n, d)` in
  a finite cyclic group.
- `Papers.arxiv_2601_02518.two_pow_factorization_orderOf_lt`,
  `Papers.arxiv_2601_02518.factorization_orderOf_lt_logb`,
  `Papers.arxiv_2601_02518.odd_orderOf_pow_two_dyadicBound`: dyadic oddification of
  multiplicative orders modulo `N`.
- `Papers.arxiv_2601_02518.HasEvenOrderNontrivialSqrt`,
  `Papers.arxiv_2601_02518.orderOf_eq_two_pow_mul_oddified`,
  `Papers.arxiv_2601_02518.prob_even_orderOf_nontrivial_sqrt_ge`: reduction from integer
  factorization to computing the odd order `ord_N(a^{2^M})`.
- `Papers.arxiv_2601_02518.witness_fifteen_params`,
  `Papers.arxiv_2601_02518.witness_fifteen_nontrivial_sqrt`,
  `Papers.arxiv_2601_02518.prob_nontrivial_sqrt_twentyOne`,
  `Papers.arxiv_2601_02518.counterexample_oddify_two_pow_gt_logb`: concrete witnesses and
  sharpness/errata examples.

## Source correspondence

Corresponds to Section 3.2 of
`main_Jan1_PH_final.tex` (`arXiv:2601.02518v1`).

## Formalization Notes

Two minor wording discrepancies in Section 3 (`arXiv:2601.02518v1`) are documented in
`README.md#formalization-notes` with compiling counterexamples:
- In , the statement bounds the largest power of `2` dividing `ord_N(a)` by
  `log_2 N`, whereas the proof bounds its exponent (`v_2(ord_N(a)) < log_2 N`, equivalently
  `2^{v_2(ord_N(a))} < N`); see `counterexample_oddify_two_pow_gt_logb` at `N = 15`, `a = 2`.
- In , the exact probability `p(m) = 1 - (m + 1) / 2^m` holds for the
  sufficient decreasing-valuation parity event (`prob_isGoodParity_units`) and acts as a lower
  bound for producing a nontrivial square root of unity (`prob_even_orderOf_nontrivial_sqrt_ge`);
  see `prob_nontrivial_sqrt_twentyOne` at `N = 21`.
-/

public section

namespace Papers.arxiv_2601_02518

open Filter Topology

/-! ### Amplification and monotonicity of `successProb` -/

/-- The factoring success probability $p(m) = 1 - (m + 1) / 2^m$ is strictly increasing on
$\{m \in \mathbb{N} \mid 2 \le m\}$. -/
theorem strictMonoOn_successProb : StrictMonoOn successProb {m : ℕ | 2 ≤ m} := by
  intro a ha b _ hab
  have ha2 : 2 ≤ a := ha
  have hstep : ∀ k : ℕ, 2 ≤ k → successProb k < successProb (k + 1) := fun k hk ↦ by
    rw [successProb_def, successProb_def, show (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k by ring]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hdiff : (1 - ((k + 1 : ℕ) + 1 : ℝ) / (2 * (2 : ℝ) ^ k)) -
        (1 - (k + 1 : ℝ) / (2 : ℝ) ^ k) = (k : ℝ) / (2 * (2 : ℝ) ^ k) := by
      push_cast; field_simp [hpow_pos.ne']; ring
    linarith [div_pos (by linarith : (0 : ℝ) < (k : ℝ))
      (by positivity : (0 : ℝ) < 2 * (2 : ℝ) ^ k)]
  have hrec : ∀ d : ℕ, successProb a < successProb (a + (d + 1)) := fun d ↦ by
    induction d with
    | zero => exact hstep a ha2
    | succ k ih => exact lt_trans ih (hstep (a + (k + 1)) (by omega))
  rw [show b = a + ((b - a - 1) + 1) by omega]; exact hrec (b - a - 1)

/-- As $m \to \infty$, the success probability $p(m) = 1 - (m + 1) / 2^m$ tends to $1$. -/
theorem tendsto_successProb_atTop : Tendsto successProb atTop (𝓝 1) := by
  have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
  have h2 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa [pow_zero] using tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 2)
  have hsum : Tendsto (fun m : ℕ ↦ (m + 1 : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
    have h := h1.add h2; simp only [add_zero] at h; exact h.congr fun _ ↦ (add_div _ _ _).symm
  have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub hsum
  simp only [sub_zero] at hsub; exact hsub.congr fun m ↦ (successProb_def m).symm

/-- For every $m \ge 2$, the single-trial failure probability satisfies $1 - p(m) \le 3 / 4$. -/
theorem one_sub_successProb_le {m : ℕ} (hm : 2 ≤ m) : 1 - successProb m ≤ 3 / 4 := by
  have hle : successProb 2 ≤ successProb m := (eq_or_lt_of_le hm).elim (fun h ↦ h ▸ le_rfl)
    (fun hlt ↦ (strictMonoOn_successProb (by simp) hm hlt).le)
  rw [successProb_two] at hle; linarith

/-- For every $m \ge 2$ and every $k \in \mathbb{N}$, the failure probability over $k$ independent
trials satisfies $(1 - p(m))^k \le (3 / 4)^k$. -/
theorem failure_prob_pow_le {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    (1 - successProb m) ^ k ≤ (3 / 4 : ℝ) ^ k := by
  refine pow_le_pow_left₀ ?_ (one_sub_successProb_le hm) k
  rw [successProb_def,
    show 1 - (1 - (m + 1 : ℝ) / (2 : ℝ) ^ m) = (m + 1 : ℝ) / (2 : ℝ) ^ m by ring]; positivity

/-! ### Order of powers in cyclic groups, oddification, and factoring-to-order reduction -/

/-- In a finite cyclic group $G$ of order $n$ with generator $u$, the order of $u^d$ is
$n / \gcd(n, d)$. -/
theorem orderOf_generator_pow {G : Type*} [Group G] [Finite G] {u : G}
    (hu : ∀ g : G, g ∈ Subgroup.zpowers u) (d : ℕ) :
    orderOf (u ^ d) = Nat.card G / Nat.gcd (Nat.card G) d := by
  rw [orderOf_pow (n := d) u, orderOf_eq_card_of_forall_mem_zpowers hu]

/-- For every integer $N > 1$ and every unit $a \in (\mathbb{Z}/N\mathbb{Z})^\ast$, the $2$-part
of $\mathrm{ord}_N(a)$ is strictly less than $N$. -/
theorem two_pow_factorization_orderOf_lt {N : ℕ} (hN : 1 < N) (a : (ZMod N)ˣ) :
    2 ^ (orderOf a).factorization 2 < N := by
  have : NeZero N := ⟨by omega⟩
  have hord_dvd : orderOf a ∣ Nat.totient N := by
    rw [← ZMod.card_units_eq_totient N]; exact orderOf_dvd_card
  exact lt_of_le_of_lt ((Nat.ordProj_le 2 (orderOf_pos a).ne').trans
    (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hord_dvd)) (Nat.totient_lt N hN)

/-- For every integer $N > 1$ and every unit $a \in (\mathbb{Z}/N\mathbb{Z})^\ast$, the $2$-adic
valuation of $\mathrm{ord}_N(a)$ is strictly less than $\log_2 N$. -/
theorem factorization_orderOf_lt_logb {N : ℕ} (hN : 1 < N) (a : (ZMod N)ˣ) :
    ((orderOf a).factorization 2 : ℝ) < Real.logb 2 N := by
  have hlt : ((2 ^ (orderOf a).factorization 2 : ℕ) : ℝ) < (N : ℝ) :=
    Nat.cast_lt.mpr (two_pow_factorization_orderOf_lt hN a)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hlt
  rwa [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by positivity : (0 : ℝ) < (N : ℝ)),
    Real.rpow_natCast]

private lemma orderOf_pow_two_dyadicBound_eq_ordCompl {N : ℕ} (hN : 1 < N) (a : (ZMod N)ˣ) :
    orderOf (a ^ (2 ^ dyadicBound N)) = ordCompl[2] (orderOf a) := by
  have : NeZero N := ⟨by omega⟩
  have hord_pos : 0 < orderOf a := orderOf_pos a
  have hval_lt : (orderOf a).factorization 2 < dyadicBound N :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (lt_trans (two_pow_factorization_orderOf_lt hN a) (lt_two_pow_dyadicBound N))
  rw [orderOf_pow (n := 2 ^ dyadicBound N) a]
  have hsplit := (Nat.ordProj_mul_ordCompl_eq_self (orderOf a) 2).symm
  have hgcd : Nat.gcd (orderOf a) (2 ^ dyadicBound N) = 2 ^ (orderOf a).factorization 2 := by
    conv_lhs => rw [hsplit]
    rw [← show 2 ^ (orderOf a).factorization 2 *
        2 ^ (dyadicBound N - (orderOf a).factorization 2) = 2 ^ dyadicBound N by
        rw [← pow_add, Nat.add_sub_cancel' hval_lt.le],
      Nat.gcd_mul_left,
      (((Nat.coprime_ordCompl Nat.prime_two hord_pos.ne').symm).pow_right _).gcd_eq_one, mul_one]
  rw [hgcd]

/-- For every integer $N > 1$ and every unit $a \in (\mathbb{Z}/N\mathbb{Z})^\ast$, setting
$M = \mathrm{dyadicBound}(N)$ and $b = a^{2^M}$, $\mathrm{ord}_N(b)$ is odd. -/
theorem odd_orderOf_pow_two_dyadicBound {N : ℕ} (hN : 1 < N) (a : (ZMod N)ˣ) :
    Odd (orderOf (a ^ (2 ^ dyadicBound N))) := by
  have : NeZero N := ⟨by omega⟩
  rw [orderOf_pow_two_dyadicBound_eq_ordCompl hN a, ← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact Nat.not_dvd_ordCompl Nat.prime_two (orderOf_pos a).ne'

/-- For every integer $N > 1$ and every unit $a \in (\mathbb{Z}/N\mathbb{Z})^\ast$, letting
$M = \mathrm{dyadicBound}(N)$ and $r_b = \mathrm{ord}_N(a^{2^M})$, $r_b$ is odd and there exists a
unique $k \le M$ minimal with $a^{2^k r_b} = 1$, satisfying $\mathrm{ord}_N(a) = 2^k r_b$. -/
theorem orderOf_eq_two_pow_mul_oddified {N : ℕ} (hN : 1 < N) (a : (ZMod N)ˣ) :
    let M := dyadicBound N; let r_b := orderOf (a ^ (2 ^ M))
    Odd r_b ∧ ∃! k : ℕ, k ≤ M ∧ a ^ (2 ^ k * r_b) = 1 ∧ (∀ k' < k, a ^ (2 ^ k' * r_b) ≠ 1) ∧
      orderOf a = 2 ^ k * r_b := by
  have : NeZero N := ⟨by omega⟩
  have hval_lt : (orderOf a).factorization 2 < dyadicBound N :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (lt_trans (two_pow_factorization_orderOf_lt hN a) (lt_two_pow_dyadicBound N))
  have hprod : orderOf a = 2 ^ (orderOf a).factorization 2 * orderOf (a ^ (2 ^ dyadicBound N)) := by
    rw [orderOf_pow_two_dyadicBound_eq_ordCompl hN a]
    exact (Nat.ordProj_mul_ordCompl_eq_self (orderOf a) 2).symm
  have hle_of_eq : ∀ k, a ^ (2 ^ k * orderOf (a ^ (2 ^ dyadicBound N))) = 1 →
      (orderOf a).factorization 2 ≤ k := fun k hk_eq ↦
    (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      ((mul_dvd_mul_iff_right (orderOf_pos _).ne').mp (hprod ▸ orderOf_dvd_of_pow_eq_one hk_eq))
  refine ⟨odd_orderOf_pow_two_dyadicBound hN a, (orderOf a).factorization 2,
    ⟨hval_lt.le, by rw [← hprod, pow_orderOf_eq_one],
      fun k' hk' heq ↦ by have := hle_of_eq k' heq; omega, hprod⟩,
    fun k ⟨_, hk_eq, hk_min, _⟩ ↦ ?_⟩
  by_contra hne
  exact (lt_or_gt_of_ne hne).elim (fun hlt ↦ by have := hle_of_eq k hk_eq; omega)
    (fun hgt ↦ hk_min _ hgt (by rw [← hprod, pow_orderOf_eq_one]))

/-- Predicate stating that $a \in (\mathbb{Z}/N\mathbb{Z})^\ast$ has even multiplicative order
and that $x = a^{\mathrm{ord}_N(a) / 2}$ is a nontrivial square root of unity modulo $N$. -/
def HasEvenOrderNontrivialSqrt {N : ℕ} (a : (ZMod N)ˣ) : Prop :=
  Even (orderOf a) ∧ let x := a ^ (orderOf a / 2); x ^ 2 = 1 ∧ x ≠ 1 ∧ x ≠ -1

/-- Unfolding lemma for `HasEvenOrderNontrivialSqrt`. -/
theorem hasEvenOrderNontrivialSqrt_iff {N : ℕ} (a : (ZMod N)ˣ) :
    HasEvenOrderNontrivialSqrt a ↔ Even (orderOf a) ∧
      (a ^ (orderOf a / 2)) ^ 2 = 1 ∧ a ^ (orderOf a / 2) ≠ 1 ∧ a ^ (orderOf a / 2) ≠ -1 := by
  unfold HasEvenOrderNontrivialSqrt; rfl

/-- For an odd integer $N$ with $m = |N.\mathrm{primeFactors}| \ge 2$, choosing $a$ uniformly at
random from $(\mathbb{Z}/N\mathbb{Z})^\ast$, the probability that $\mathrm{ord}_N(a)$ is even and
$x = a^{\mathrm{ord}_N(a) / 2}$ satisfies $x^2 = 1$, $x \neq 1$, and $x \neq -1$ is at least
$p(m) = 1 - (m + 1) / 2^m$. -/
theorem prob_even_orderOf_nontrivial_sqrt_ge {N : ℕ} [NeZero N] (hN : Odd N)
    (hm : 2 ≤ N.primeFactors.card) :
    successProb N.primeFactors.card ≤
      ((@Finset.filter (ZMod N)ˣ HasEvenOrderNontrivialSqrt (Classical.decPred _)
        Finset.univ).card : ℝ) / (Fintype.card (ZMod N)ˣ : ℝ) := by
  have hN_gt : 1 < N := by
    by_contra hle; have := odd_ne_zero hN
    have hN1 : N = 1 := by omega
    subst hN1; simp at hm
  rw [← prob_isGoodParity_units hN]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  norm_cast
  refine Finset.card_le_card fun a ha ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  obtain ⟨hodd, k, ⟨_, hk_eq, hk_min, hord_eq⟩, _⟩ := orderOf_eq_two_pow_mul_oddified hN_gt a
  obtain ⟨hk_pos, hx2, hx1, hxneg⟩ := nontrivial_sqrt_of_isGoodParity hN ha hodd hk_eq hk_min
  have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hk_pos]
  have hdiv2 : orderOf a / 2 = 2 ^ (k - 1) * orderOf (a ^ (2 ^ dyadicBound N)) := by
    rw [hord_eq, h2, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [hasEvenOrderNontrivialSqrt_iff, hdiv2]
  exact ⟨by rw [hord_eq, even_iff_two_dvd]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 hk_pos.ne') _,
    hx2, hx1, hxneg⟩

/-! ### Concrete intended-domain witnesses and errata counterexamples ($N = 15$ and $N = 21$) -/

private lemma primeFactors_fifteen : Nat.primeFactors 15 = {3, 5} := by
  rw [show (15 : ℕ) = 3 * 5 from rfl, Nat.primeFactors_mul (by decide) (by decide),
    Nat.Prime.primeFactors (by decide : Nat.Prime 3),
    Nat.Prime.primeFactors (by decide : Nat.Prime 5)]; rfl

private lemma primeFactors_twentyOne : Nat.primeFactors 21 = {3, 7} := by
  rw [show (21 : ℕ) = 3 * 7 from rfl, Nat.primeFactors_mul (by decide) (by decide),
    Nat.Prime.primeFactors (by decide : Nat.Prime 3),
    Nat.Prime.primeFactors (by decide : Nat.Prime 7)]; rfl

/-- Witness at $N = 15 = 3 \cdot 5$: $15$ is odd with two distinct prime factors,
`dyadicBound 15 = 4`, and `successProb (Nat.primeFactors 15).card = 1 / 4`. -/
theorem witness_fifteen_params :
    Odd 15 ∧ (Nat.primeFactors 15).card = 2 ∧ dyadicBound 15 = 4 ∧
      successProb (Nat.primeFactors 15).card = 1 / 4 := by
  have hpf : (Nat.primeFactors 15).card = 2 := by rw [primeFactors_fifteen]; decide
  exact ⟨⟨7, rfl⟩, hpf, by decide, by rw [hpf, successProb_two]⟩

/-- Witness at $N = 15$: for $a = 2 \in (\mathbb{Z}/15\mathbb{Z})^\ast$, the order is $4$,
$x = 2^2 = 4$ is a nontrivial square root of $1$ modulo $15$, and $\gcd(4 - 1, 15) = 3$ is a
nontrivial divisor of $15$. -/
theorem witness_fifteen_nontrivial_sqrt :
    let a : (ZMod 15)ˣ := Units.mkOfMulEqOne 2 8 (by decide)
    let x := a ^ (orderOf a / 2)
    orderOf a = 4 ∧ x ^ 2 = 1 ∧ x ≠ 1 ∧ x ≠ -1 ∧ Nat.gcd ((x : ZMod 15).val - 1) 15 = 3 := by
  let a : (ZMod 15)ˣ := Units.mkOfMulEqOne 2 8 (by decide)
  have hord : orderOf a = 4 := by
    have hdvd : orderOf a ∣ 4 := orderOf_dvd_of_pow_eq_one (by decide : a ^ 4 = 1)
    have hpos : 0 < orderOf a := orderOf_pos a; have hle := Nat.le_of_dvd (by decide) hdvd
    interval_cases h : orderOf a <;>
      first | rfl | exact absurd hdvd (by decide) |
        exact absurd (by simpa [h] using pow_orderOf_eq_one a) (by decide)
  exact ⟨hord, by change (a ^ (orderOf a / 2)) ^ 2 = 1; rw [hord]; decide,
    by change a ^ (orderOf a / 2) ≠ 1; rw [hord]; decide,
    by change a ^ (orderOf a / 2) ≠ -1; rw [hord]; decide,
    by change Nat.gcd ((a ^ (orderOf a / 2) : (ZMod 15)ˣ).val.val - 1) 15 = 3; rw [hord]; decide⟩

/-- Sharpness witness at $N = 21 = 3 \cdot 7$: although $p(2) = 1/4$, the exact fraction of units
$a \in (\mathbb{Z}/21\mathbb{Z})^\ast$ for which $\mathrm{ord}_{21}(a)$ is even and
$x = a^{\mathrm{ord}_{21}(a)/2}$ is a nontrivial square root of $1$ modulo $21$ is $1 / 2$. -/
theorem prob_nontrivial_sqrt_twentyOne :
    ((@Finset.filter (ZMod 21)ˣ HasEvenOrderNontrivialSqrt (Classical.decPred _)
        Finset.univ).card : ℝ) / (Fintype.card (ZMod 21)ˣ : ℝ) = 1 / 2 ∧
      successProb (Nat.primeFactors 21).card < 1 / 2 := by
  have hpf : (Nat.primeFactors 21).card = 2 := by rw [primeFactors_twentyOne]; decide
  have hpred_iff : ∀ a : (ZMod 21)ˣ, HasEvenOrderNontrivialSqrt a ↔
      ((a ^ 2 = 1 ∧ a ≠ 1 ∧ a ≠ -1) ∨ (a ^ 2 ≠ 1 ∧ a ^ 3 ≠ 1 ∧ a ^ 3 ≠ -1)) := fun a ↦ by
    rw [hasEvenOrderNontrivialSqrt_iff]
    have ha6 : a ^ 6 = 1 := by revert a; decide
    have hdvd : orderOf a ∣ 6 := orderOf_dvd_of_pow_eq_one ha6
    have hpos : 0 < orderOf a := orderOf_pos a; have hle := Nat.le_of_dvd (by decide) hdvd
    have hord_cases : orderOf a = 1 ∨ orderOf a = 2 ∨ orderOf a = 3 ∨ orderOf a = 6 := by
      simpa using (show orderOf a ∈ ({1, 2, 3, 6} : Finset ℕ) by
        interval_cases h : orderOf a <;> first | decide | exact absurd hdvd (by decide))
    rcases hord_cases with h1 | h2 | h3 | h6
    · rw [orderOf_eq_one_iff.mp h1]; simp
    · simp [h2, show a ^ 2 = 1 by rw [← h2, pow_orderOf_eq_one],
        show a ≠ 1 from fun h ↦ by rw [h, orderOf_one] at h2; omega]
    · simp [h3, show a ^ 3 = 1 by rw [← h3, pow_orderOf_eq_one],
        show a ^ 2 ≠ 1 from fun h ↦ by have := h3 ▸ orderOf_dvd_of_pow_eq_one h; omega]
    · have heven6 : Even 6 := ⟨3, rfl⟩
      have ha2 : a ^ 2 ≠ 1 := fun h ↦ by have := h6 ▸ orderOf_dvd_of_pow_eq_one h; omega
      have ha3 : a ^ 3 ≠ 1 := fun h ↦ by have := h6 ▸ orderOf_dvd_of_pow_eq_one h; omega
      simp [h6, heven6, ha2, ha3, show (a ^ 3) ^ 2 = 1 by rw [← pow_mul]; exact ha6]
  have hcount : (@Finset.filter (ZMod 21)ˣ HasEvenOrderNontrivialSqrt (Classical.decPred _)
      Finset.univ).card = 6 := by
    rw [show @Finset.filter (ZMod 21)ˣ HasEvenOrderNontrivialSqrt (Classical.decPred _)
        Finset.univ = Finset.univ.filter (fun a : (ZMod 21)ˣ ↦
          (a ^ 2 = 1 ∧ a ≠ 1 ∧ a ≠ -1) ∨ (a ^ 2 ≠ 1 ∧ a ^ 3 ≠ 1 ∧ a ^ 3 ≠ -1)) by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpred_iff]]; decide
  exact ⟨by rw [hcount, (by decide : Fintype.card (ZMod 21)ˣ = 12)]; norm_num,
    by rw [hpf, successProb_two]; norm_num⟩

/-- Counterexample at $N = 15 = 3 \cdot 5$ and $a = 2 \in (\mathbb{Z}/15\mathbb{Z})^\ast$:
$15$ is odd with two distinct odd prime factors, $\mathrm{ord}_{15}(2) = 4 = 2^2$, and the
largest power of $2$ dividing $\mathrm{ord}_{15}(2)$ is $2^2 = 4 > \log_2 15$, whereas its
$2$-adic exponent satisfies $v_2(\mathrm{ord}_{15}(2)) = 2 < \log_2 15$. -/
theorem counterexample_oddify_two_pow_gt_logb :
    let a : (ZMod 15)ˣ := Units.mkOfMulEqOne 2 8 (by decide)
    Odd 15 ∧ (Nat.primeFactors 15).card = 2 ∧
      Real.logb 2 (15 : ℝ) < (2 ^ (orderOf a).factorization 2 : ℝ) ∧
      ((orderOf a).factorization 2 : ℝ) < Real.logb 2 (15 : ℝ) := by
  dsimp only
  have hval : (orderOf (Units.mkOfMulEqOne (2 : ZMod 15) 8 (by decide))).factorization 2 = 2 := by
    have hord : orderOf (Units.mkOfMulEqOne (2 : ZMod 15) 8 (by decide)) = 4 :=
      witness_fifteen_nontrivial_sqrt.1
    rw [hord, show (4 : ℕ) = 2 ^ 2 by rfl, Nat.Prime.factorization_pow Nat.prime_two]
    simp
  have hlog_lt : Real.logb 2 (15 : ℝ) < 4 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
    norm_num
  have hlt_log : (2 : ℝ) < Real.logb 2 (15 : ℝ) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
    norm_num
  refine ⟨witness_fifteen_params.1, witness_fifteen_params.2.1, ?_, ?_⟩
  · rw [hval]; norm_num; exact hlog_lt
  · rw [hval]; norm_num; exact hlt_log

end Papers.arxiv_2601_02518
