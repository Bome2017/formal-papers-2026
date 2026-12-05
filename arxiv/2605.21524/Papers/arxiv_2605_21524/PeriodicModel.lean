module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirali Fatehizadeh, "A generalization of
   the Erdős-Sierpiński conjecture", arXiv:2605.21524, https://arxiv.org/abs/2605.21524.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Amirali Fatehizadeh,
"A generalization of the Erdős-Sierpiński conjecture", arXiv:2605.21524,
https://arxiv.org/abs/2605.21524. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv_2605_21524/README.md.
-/

public import PaperLib.Probability.AntiConcentration.KolmogorovRogozin
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2605_21524.TruncatedDifference

import Mathlib.Probability.Independence.Basic

/-!
# Periodic CRT Model, Support-Cluster Concentration (`Lemma 3.2`), and Petrov Bound

This module formalizes the periodic Chinese Remainder Theorem reduction, three-cluster support
concentration lemma (`Lemma 3.2`), and Kolmogorov–Rogozin–Petrov small-ball inequality
(`\label{eq:2}` and `\label{eq:3}`) from Section 3 of `arXiv:2605.21524v1`, proved under standard
Lean axioms:

1. **Period modulus $M_{y,r} = \prod_{p \le y} p^r$ and exact periodicity**:
   `periodModulus`, `truncDiff_add_periodModulus` ($D_{y,r}(n + M_{y,r}) = D_{y,r}(n)$ for
   `1 ≤ n`), and the Chebyshev upper bound $M_{y,r} \le \exp(1.02 r y)$.
2. **Uniform probability space on $\mathbb{Z}/M_{y,r}\mathbb{Z}$, CRT independence, and
   `\label{eq:2}`**:
   `uniformZModMeasure`, `localPrimeJump`, `periodicModelSum`, CRT product measure equivalence
   via `ZMod.prodEquivPi`, mutual independence (`ProbabilityTheory.iIndepFun`) of the local
   prime variables, and the period-counting bound
   $\#S(x, y, r, \varepsilon) \le x \cdot \mathbb{P}(|W_{y,r} - \log k| \le 3\varepsilon) +
   \exp(1.02 r y)$.
3. **Three-cluster concentration lemma (`Lemma 3.2`)**:
   `levyConcInterval_localPrimeJump_of_five_le` proving $Q_L(Z_{p,r}) = 1 - 2 / p$ for every
   prime $p \ge 5$, $r \ge 1$, and $0 \le L < \ell(p)$.
4. **Effective primes $\mathcal{P}^*$ and Kolmogorov–Rogozin–Petrov bound**:
   `effectivePrimes` and `prob_abs_periodicModelSum_sub_log_le` proving
   $\mathbb{P}(|W_{y,r} - \log k| \le 3\varepsilon) \le A_{\mathrm{KR}}
   \bigl(\sum_{p \in \mathcal{P}^*} \frac{2}{p}\bigr)^{-1/2}$.

## Main declarations

- `periodModulus`, `periodModulus_pos`, `truncDiff_add_periodModulus`
- `uniformZModMeasure`, `localPrimeJump`, `periodicModelSum`,
  `periodicModelSum_natCast_eq_truncDiff`, `iIndepFun_localPrimeJump`,
  `card_mainSetS_le_mul_prob_add_periodModulus`, `card_mainSetS_le_mul_prob_add_exp`
- `levyConcInterval_localPrimeJump_of_five_le` (`Lemma 3.2`)
- `effectivePrimes`, `prob_abs_periodicModelSum_sub_log_le`

## Source correspondence

- `arXiv:2605.21524v1`, Section 3 ($M_{y,r}$, CRT isomorphism $\mathbb{Z}/M_{y,r}\mathbb{Z} \cong
  \prod_{p \le y} \mathbb{Z}/p^r\mathbb{Z}$, $W_{y,r} = \sum_{p \le y} Z_{p,r}$,
  `Lemma 3.2`, effective prime set $\mathcal{P}^*$, and `\label{eq:3}`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace Papers.arxiv_2605_21524

/-! ### 1. Period Modulus $M_{y,r}$ and Periodicity of $D_{y,r}(n)$ -/

section Periodicity

/-- Period modulus $M_{y,r} := \prod_{p \le y} p^r$ of the truncated difference $D_{y,r}(n)$. -/
noncomputable def periodModulus (y : ℝ) (r : ℕ) : ℕ :=
  ∏ p ∈ Nat.primesLE ⌊y⌋₊, p ^ r

/-- Defining equation for `periodModulus`. -/
theorem periodModulus_def (y : ℝ) (r : ℕ) :
    periodModulus y r = ∏ p ∈ Nat.primesLE ⌊y⌋₊, p ^ r := rfl

/-- `periodModulus y r` is strictly positive for all `y : ℝ` and `r : ℕ`. -/
theorem periodModulus_pos (y : ℝ) (r : ℕ) : 0 < periodModulus y r :=
  Finset.prod_pos fun _ hp ↦ pow_pos (Nat.prime_of_mem_primesLE hp).pos r

instance instNeZeroPeriodModulus (y : ℝ) (r : ℕ) : NeZero (periodModulus y r) :=
  ⟨(periodModulus_pos y r).ne'⟩

/-- Every prime power `p ^ r` with `p ∈ Nat.primesLE ⌊y⌋₊` divides `periodModulus y r`. -/
theorem pow_dvd_periodModulus {y : ℝ} {p : ℕ} (hp : p ∈ Nat.primesLE ⌊y⌋₊) (r : ℕ) :
    p ^ r ∣ periodModulus y r :=
  Finset.dvd_prod_of_mem _ hp

/-- Exponential Chebyshev identity `(periodModulus y r : ℝ) = Real.exp (r * Chebyshev.theta y)`. -/
theorem cast_periodModulus_eq_exp (y : ℝ) (r : ℕ) :
    (periodModulus y r : ℝ) = Real.exp ((r : ℝ) * Chebyshev.theta y) :=
  prod_primesLE_pow_eq_exp_mul_theta y r

/-- Chebyshev upper bound `(periodModulus y r : ℝ) ≤ Real.exp (1.02 * r * y)` whenever
`Chebyshev.theta y ≤ (102 / 100) * y`. -/
theorem cast_periodModulus_le_exp_of_theta {y : ℝ} (hy : Chebyshev.theta y ≤ (102 / 100 : ℝ) * y)
    (r : ℕ) : (periodModulus y r : ℝ) ≤ Real.exp ((102 / 100 : ℝ) * (r : ℝ) * y) := by
  rw [cast_periodModulus_eq_exp]
  refine Real.exp_le_exp.mpr ?_
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  nlinarith

/-- Truncated `p`-adic valuation `min (n.factorization p) r` is invariant under adding multiples of
`p ^ r` whenever `1 ≤ n`. -/
theorem min_factorization_add_mul_pow_eq {p r n m : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    min ((n + m * p ^ r).factorization p) r = min (n.factorization p) r := by
  have hn' : 1 ≤ n + m * p ^ r := by omega
  by_cases hle : r ≤ n.factorization p
  · have hdvd1 : p ^ r ∣ n := (hp.pow_dvd_iff_le_factorization (by omega)).mpr hle
    have hdvd2 : p ^ r ∣ n + m * p ^ r := dvd_add hdvd1 (dvd_mul_of_dvd_right dvd_rfl m)
    have hle2 : r ≤ (n + m * p ^ r).factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mp hdvd2
    rw [Nat.min_eq_right hle, Nat.min_eq_right hle2]
  · have hlt : n.factorization p < r := Nat.lt_of_not_ge hle
    set a := n.factorization p
    have hdvd_a : p ^ a ∣ n := (hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
    have hndvd_a1 : ¬ p ^ (a + 1) ∣ n := by
      rw [hp.pow_dvd_iff_le_factorization (by omega)]; omega
    have hpow_dvd : p ^ (a + 1) ∣ m * p ^ r :=
      dvd_mul_of_dvd_right (pow_dvd_pow p (by omega)) m
    have hdvd_a' : p ^ a ∣ n + m * p ^ r :=
      dvd_add hdvd_a (dvd_trans (pow_dvd_pow p (Nat.le_succ a)) hpow_dvd)
    have hndvd_a1' : ¬ p ^ (a + 1) ∣ n + m * p ^ r := fun hdvd ↦
      hndvd_a1 ((Nat.dvd_add_left hpow_dvd).mp hdvd)
    have hle_a : a ≤ (n + m * p ^ r).factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mp hdvd_a'
    have hlt_a1 : (n + m * p ^ r).factorization p < a + 1 := by
      by_contra hge
      exact hndvd_a1' ((hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega))
    have heq : (n + m * p ^ r).factorization p = a := by omega
    rw [heq]

/-- `truncLogAbundancy y r` is periodic with period `periodModulus y r` on positive integers
`1 ≤ n`. -/
theorem truncLogAbundancy_add_periodModulus (y : ℝ) (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    truncLogAbundancy y r (n + periodModulus y r) = truncLogAbundancy y r n := by
  rw [truncLogAbundancy_def, truncLogAbundancy_def]
  refine sum_congr rfl fun p hp ↦ ?_
  rcases pow_dvd_periodModulus hp r with ⟨m, hm⟩
  rw [hm, mul_comm (p ^ r) m,
    min_factorization_add_mul_pow_eq (Nat.prime_of_mem_primesLE hp) hn]

/-- `truncDiff y r` is periodic with period `periodModulus y r` on positive integers `1 ≤ n`. -/
theorem truncDiff_add_periodModulus (y : ℝ) (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    truncDiff y r (n + periodModulus y r) = truncDiff y r n := by
  rw [truncDiff_def, truncDiff_def,
    show n + periodModulus y r + 1 = (n + 1) + periodModulus y r by omega,
    truncLogAbundancy_add_periodModulus y r (by omega),
    truncLogAbundancy_add_periodModulus y r hn]

end Periodicity

/-! ### 2. Uniform Probability Space on `ZMod N`, Local Variables, and CRT Independence -/

section PeriodicProbModel

/-- Canonical uniform probability measure on `ZMod N` (`[NeZero N]`). -/
noncomputable def uniformZModMeasure (N : ℕ) [NeZero N] : Measure (ZMod N) :=
  Measure.uniformOfFinset Finset.univ

instance instIsProbabilityMeasureUniformZMod (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (uniformZModMeasure N) := by
  refine ⟨?_⟩
  simp only [uniformZModMeasure, Measure.uniformOfFinset_apply, Set.mem_univ, Finset.filter_true,
    Finset.card_univ, ZMod.card N]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr (NeZero.ne N)) (ENNReal.natCast_ne_top N)

/-- Real-valued probability of a finite subset `s : Finset (ZMod N)` under
`uniformZModMeasure N`. -/
theorem uniformZModMeasure_real_coe_finset (N : ℕ) [NeZero N] (s : Finset (ZMod N)) :
    (uniformZModMeasure N).real (s : Set (ZMod N)) = (s.card : ℝ) / (N : ℝ) := by
  rw [Measure.real, uniformZModMeasure, Measure.uniformOfFinset_apply, Finset.card_univ,
    ZMod.card N, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  congr 2
  refine Finset.card_bij (fun x _ ↦ x) ?_ ?_ ?_
  · intro x hx
    simpa using hx
  · intro _ _ _ _ h
    exact h
  · intro x hx
    exact ⟨x, by simpa using hx, rfl⟩

/-- Local prime-power jump random variable
$Z_{p,r}(u) := \ell(p^{\min(v_p(u + 1), r)}) - \ell(p^{\min(v_p(u), r)})$ on `ZMod (p ^ r)`. -/
noncomputable def localPrimeJump (p r : ℕ) (u : ZMod (p ^ r)) : ℝ :=
  logAbundancy (p ^ min ((u.val + 1).factorization p) r) -
    logAbundancy (p ^ min ((u.val + p ^ r).factorization p) r)

/-- Defining equation for `localPrimeJump`. -/
theorem localPrimeJump_def (p r : ℕ) (u : ZMod (p ^ r)) :
    localPrimeJump p r u =
      logAbundancy (p ^ min ((u.val + 1).factorization p) r) -
        logAbundancy (p ^ min ((u.val + p ^ r).factorization p) r) := rfl

/-- `localPrimeJump p r` is measurable on the discrete measurable space `ZMod (p ^ r)`. -/
theorem measurable_localPrimeJump (p r : ℕ) : Measurable (localPrimeJump p r) :=
  Measurable.of_discrete

/-- For any positive integer `1 ≤ n` and prime `p`, `localPrimeJump p r (n : ZMod (p ^ r))`
agrees with the `p`-th summand of `truncDiff y r n`. -/
theorem localPrimeJump_natCast_eq {p r n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    localPrimeJump p r (n : ZMod (p ^ r)) =
      logAbundancy (p ^ min ((n + 1).factorization p) r) -
        logAbundancy (p ^ min (n.factorization p) r) := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hpr_pos : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
  have hval : ((n : ZMod (p ^ r))).val = n % p ^ r := ZMod.val_natCast (n := p ^ r) n
  have hdiv : n = (n / p ^ r) * p ^ r + ((n : ZMod (p ^ r))).val := by
    rw [hval, mul_comm]; exact (Nat.div_add_mod n (p ^ r)).symm
  have h1 : min ((((n : ZMod (p ^ r))).val + 1).factorization p) r =
      min ((n + 1).factorization p) r := by
    have heq : n + 1 = (((n : ZMod (p ^ r))).val + 1) + (n / p ^ r) * p ^ r := by omega
    rw [heq, min_factorization_add_mul_pow_eq hp (by omega)]
  have h2 : min ((((n : ZMod (p ^ r))).val + p ^ r).factorization p) r =
      min (n.factorization p) r := by
    have heq : n + p ^ r = (((n : ZMod (p ^ r))).val + p ^ r) + (n / p ^ r) * p ^ r := by omega
    calc min ((((n : ZMod (p ^ r))).val + p ^ r).factorization p) r
        = min (((((n : ZMod (p ^ r))).val + p ^ r) + (n / p ^ r) * p ^ r).factorization p) r :=
          (min_factorization_add_mul_pow_eq hp (by omega)).symm
      _ = min ((n + p ^ r).factorization p) r := by rw [heq]
      _ = min ((n + 1 * p ^ r).factorization p) r := by ring_nf
      _ = min (n.factorization p) r := min_factorization_add_mul_pow_eq hp hn
  rw [localPrimeJump_def, h1, h2]

/-- Global periodic model sum $W_{y,r}(u) := \sum_{p \le y} Z_{p,r}(u \bmod p^r)$ on
`ZMod (periodModulus y r)`. -/
noncomputable def periodicModelSum (y : ℝ) (r : ℕ) (u : ZMod (periodModulus y r)) : ℝ :=
  ∑ p ∈ (Nat.primesLE ⌊y⌋₊).attach,
    localPrimeJump p.1 r (ZMod.castHom (pow_dvd_periodModulus p.2 r) (ZMod (p.1 ^ r)) u)

/-- Exact agreement between `periodicModelSum y r (n : ZMod (periodModulus y r))` and
`truncDiff y r n` for every positive integer `1 ≤ n`. -/
theorem periodicModelSum_natCast_eq_truncDiff (y : ℝ) (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    periodicModelSum y r (n : ZMod (periodModulus y r)) = truncDiff y r n := by
  rw [periodicModelSum, truncDiff_def, truncLogAbundancy_def, truncLogAbundancy_def,
    ← sum_sub_distrib, ← Finset.sum_attach (Nat.primesLE ⌊y⌋₊)]
  refine sum_congr rfl fun p _ ↦ ?_
  have hp_prime : p.1.Prime := Nat.prime_of_mem_primesLE p.2
  have : NeZero (p.1 ^ r) := ⟨pow_ne_zero r hp_prime.ne_zero⟩
  rw [map_natCast, localPrimeJump_natCast_eq hp_prime hn]

private lemma pairwise_coprime_primesLE_pow (y : ℝ) (r : ℕ) :
    Pairwise (Function.onFun Nat.Coprime fun p : Nat.primesLE ⌊y⌋₊ ↦ p.1 ^ r) := by
  intro p q hpq
  have hp : p.1.Prime := Nat.prime_of_mem_primesLE p.2
  have hq : q.1.Prime := Nat.prime_of_mem_primesLE q.2
  have hne : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
  exact ((Nat.coprime_primes hp hq).mpr hne).pow r r

private lemma prod_primesLE_subtype_eq (y : ℝ) (r : ℕ) :
    (∏ p : Nat.primesLE ⌊y⌋₊, p.1 ^ r) = periodModulus y r :=
  Finset.prod_coe_sort (Nat.primesLE ⌊y⌋₊) (fun p ↦ p ^ r)

private noncomputable def crtZModEquiv (y : ℝ) (r : ℕ) :
    ZMod (periodModulus y r) ≃ ∀ p : Nat.primesLE ⌊y⌋₊, ZMod (p.1 ^ r) :=
  (ZMod.ringEquivCongr (prod_primesLE_subtype_eq y r).symm).toEquiv.trans
    (ZMod.prodEquivPi (fun p : Nat.primesLE ⌊y⌋₊ ↦ p.1 ^ r)
      (pairwise_coprime_primesLE_pow y r)).toEquiv

private lemma crtZModEquiv_apply (y : ℝ) (r : ℕ) (u : ZMod (periodModulus y r))
    (p : Nat.primesLE ⌊y⌋₊) :
    crtZModEquiv y r u p =
      ZMod.castHom (pow_dvd_periodModulus p.2 r) (ZMod (p.1 ^ r)) u := by
  have : NeZero (p.1 ^ r) := ⟨pow_ne_zero r (Nat.prime_of_mem_primesLE p.2).ne_zero⟩
  set φ : ZMod (periodModulus y r) →+* ZMod (p.1 ^ r) :=
    (Pi.evalRingHom (fun q : Nat.primesLE ⌊y⌋₊ ↦ ZMod (q.1 ^ r)) p).comp
      ((ZMod.prodEquivPi (fun q : Nat.primesLE ⌊y⌋₊ ↦ q.1 ^ r)
        (pairwise_coprime_primesLE_pow y r)).toRingHom.comp
        (ZMod.ringEquivCongr (prod_primesLE_subtype_eq y r).symm).toRingHom)
  have h1 : crtZModEquiv y r u p = (u.val : ZMod (p.1 ^ r)) := by
    change φ u = _
    conv_lhs => rw [← ZMod.natCast_zmod_val u]
    exact map_natCast φ u.val
  have h2 : ZMod.castHom (pow_dvd_periodModulus p.2 r) (ZMod (p.1 ^ r)) u =
      (u.val : ZMod (p.1 ^ r)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val u]
    exact map_natCast _ u.val
  exact h1.trans h2.symm

private lemma map_crtZModEquiv_eq_pi (y : ℝ) (r : ℕ) :
    have : ∀ p : Nat.primesLE ⌊y⌋₊, NeZero (p.1 ^ r) := fun p ↦
      ⟨pow_ne_zero r (Nat.prime_of_mem_primesLE p.2).ne_zero⟩
    (uniformZModMeasure (periodModulus y r)).map (crtZModEquiv y r) =
      Measure.pi (fun p : Nat.primesLE ⌊y⌋₊ ↦ uniformZModMeasure (p.1 ^ r)) := by
  have : ∀ p : Nat.primesLE ⌊y⌋₊, NeZero (p.1 ^ r) := fun p ↦
    ⟨pow_ne_zero r (Nat.prime_of_mem_primesLE p.2).ne_zero⟩
  refine Measure.ext_of_singleton fun x ↦ ?_
  have hpre : ⇑(crtZModEquiv y r) ⁻¹' {x} = {(crtZModEquiv y r).symm x} := by
    ext u
    simp [Equiv.eq_symm_apply]
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton x), hpre]
  have hlhs : uniformZModMeasure (periodModulus y r) {(crtZModEquiv y r).symm x} =
      (periodModulus y r : ℝ≥0∞)⁻¹ := by
    rw [uniformZModMeasure, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  have hpi_eq : ({x} : Set (∀ p : Nat.primesLE ⌊y⌋₊, ZMod (p.1 ^ r))) =
      Set.univ.pi (fun p ↦ {x p}) := by
    ext z; simp [funext_iff]
  have hrhs : Measure.pi (fun p : Nat.primesLE ⌊y⌋₊ ↦ uniformZModMeasure (p.1 ^ r)) {x} =
      (periodModulus y r : ℝ≥0∞)⁻¹ := by
    rw [hpi_eq, Measure.pi_pi]
    have hterm : ∀ p : Nat.primesLE ⌊y⌋₊,
        uniformZModMeasure (p.1 ^ r) {x p} = ((p.1 ^ r : ℕ) : ℝ≥0∞)⁻¹ := fun p ↦ by
      rw [uniformZModMeasure, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card]
    simp_rw [hterm]
    rw [← ENNReal.prod_inv_distrib (fun _ _ _ _ _ ↦ Or.inr (ENNReal.natCast_ne_top _))]
    congr 1
    exact_mod_cast prod_primesLE_subtype_eq y r
  rw [hlhs, hrhs]

/-- Under the uniform probability measure on `ZMod (periodModulus y r)`, the local prime variables
`p ↦ localPrimeJump p.1 r (ZMod.castHom ... u)` are mutually independent (`iIndepFun`). -/
theorem iIndepFun_localPrimeJump (y : ℝ) (r : ℕ) :
    iIndepFun (fun (p : Nat.primesLE ⌊y⌋₊) (u : ZMod (periodModulus y r)) ↦
      localPrimeJump p.1 r (ZMod.castHom (pow_dvd_periodModulus p.2 r) (ZMod (p.1 ^ r)) u))
      (uniformZModMeasure (periodModulus y r)) := by
  have : ∀ p : Nat.primesLE ⌊y⌋₊, NeZero (p.1 ^ r) := fun p ↦
    ⟨pow_ne_zero r (Nat.prime_of_mem_primesLE p.2).ne_zero⟩
  have hmap := map_crtZModEquiv_eq_pi y r
  have hproj_law : ∀ p : Nat.primesLE ⌊y⌋₊,
      (uniformZModMeasure (periodModulus y r)).map
        (fun u ↦ ZMod.castHom (pow_dvd_periodModulus p.2 r) (ZMod (p.1 ^ r)) u) =
        uniformZModMeasure (p.1 ^ r) := by
    intro p
    have hcomp : (fun u ↦ ZMod.castHom (pow_dvd_periodModulus p.2 r) (ZMod (p.1 ^ r)) u) =
        (Function.eval p) ∘ (crtZModEquiv y r) := by
      ext u; exact (crtZModEquiv_apply y r u p).symm
    rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmap,
      (measurePreserving_eval (fun q : Nat.primesLE ⌊y⌋₊ ↦ uniformZModMeasure (q.1 ^ r)) p).map_eq]
  have hindep_coord : iIndepFun
      (fun (p : Nat.primesLE ⌊y⌋₊) (u : ZMod (periodModulus y r)) ↦
        ZMod.castHom (pow_dvd_periodModulus p.2 r) (ZMod (p.1 ^ r)) u)
      (uniformZModMeasure (periodModulus y r)) := by
    rw [iIndepFun_iff_map_fun_eq_pi_map
      (fun _ ↦ Measurable.aemeasurable Measurable.of_discrete)]
    have heq : (fun u (p : Nat.primesLE ⌊y⌋₊) ↦
        ZMod.castHom (pow_dvd_periodModulus p.2 r) (ZMod (p.1 ^ r)) u) = crtZModEquiv y r := by
      ext u p; exact (crtZModEquiv_apply y r u p).symm
    rw [heq, hmap]
    exact congrArg Measure.pi (funext fun p ↦ (hproj_law p).symm)
  exact hindep_coord.comp (fun p ↦ localPrimeJump p.1 r) (fun p ↦ measurable_localPrimeJump p.1 r)

/-- Identical distribution of the `p`-th component of `periodicModelSum y r` under
`uniformZModMeasure (periodModulus y r)` and `localPrimeJump p r` under
`uniformZModMeasure (p ^ r)`. -/
theorem identDistrib_localPrimeJump (y : ℝ) (r : ℕ) {p : ℕ} (hp : p ∈ Nat.primesLE ⌊y⌋₊) :
    have : NeZero (p ^ r) := ⟨pow_ne_zero r (Nat.prime_of_mem_primesLE hp).ne_zero⟩
    IdentDistrib
      (fun u : ZMod (periodModulus y r) ↦
        localPrimeJump p r (ZMod.castHom (pow_dvd_periodModulus hp r) (ZMod (p ^ r)) u))
      (localPrimeJump p r)
      (uniformZModMeasure (periodModulus y r))
      (uniformZModMeasure (p ^ r)) := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r (Nat.prime_of_mem_primesLE hp).ne_zero⟩
  have : ∀ q : Nat.primesLE ⌊y⌋₊, NeZero (q.1 ^ r) := fun q ↦
    ⟨pow_ne_zero r (Nat.prime_of_mem_primesLE q.2).ne_zero⟩
  have hmap := map_crtZModEquiv_eq_pi y r
  have hproj : (uniformZModMeasure (periodModulus y r)).map
      (fun u ↦ ZMod.castHom (pow_dvd_periodModulus hp r) (ZMod (p ^ r)) u) =
      uniformZModMeasure (p ^ r) := by
    let p' : Nat.primesLE ⌊y⌋₊ := ⟨p, hp⟩
    have hcomp : (fun u ↦ ZMod.castHom (pow_dvd_periodModulus hp r) (ZMod (p ^ r)) u) =
        (Function.eval p') ∘ (crtZModEquiv y r) := by
      ext u; exact (crtZModEquiv_apply y r u p').symm
    rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmap,
      (measurePreserving_eval
        (fun q : Nat.primesLE ⌊y⌋₊ ↦ uniformZModMeasure (q.1 ^ r)) p').map_eq]
  refine ⟨Measurable.aemeasurable Measurable.of_discrete,
    Measurable.aemeasurable (measurable_localPrimeJump p r), ?_⟩
  change Measure.map
      ((localPrimeJump p r) ∘
        fun u ↦ ZMod.castHom (pow_dvd_periodModulus hp r) (ZMod (p ^ r)) u)
      (uniformZModMeasure (periodModulus y r)) =
    Measure.map (localPrimeJump p r) (uniformZModMeasure (p ^ r))
  rw [← Measure.map_map (measurable_localPrimeJump p r) Measurable.of_discrete, hproj]

private lemma card_period_block_eq (k : ℕ) (y : ℝ) (r : ℕ) (ε : ℝ) (m : ℕ) :
    let M := periodModulus y r
    ((Finset.Icc (m * M + 1) ((m + 1) * M)).filter
        (fun n ↦ |truncDiff y r n - Real.log (k : ℝ)| ≤ 3 * ε)).card =
      (Finset.univ.filter (fun u : ZMod M ↦
        |periodicModelSum y r u - Real.log (k : ℝ)| ≤ 3 * ε)).card := by
  intro M
  refine Finset.card_bij (fun n _ ↦ (n : ZMod M)) ?_ ?_ ?_
  · intro n hn
    rw [mem_filter, Finset.mem_Icc] at hn
    rw [mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h2 := hn.2
    rwa [periodicModelSum_natCast_eq_truncDiff y r (by omega)]
  · intro a ha b hb hab
    rw [mem_filter, Finset.mem_Icc] at ha hb
    have hmod : a % M = b % M := by
      rw [← ZMod.val_natCast (n := M) a, ← ZMod.val_natCast (n := M) b, hab]
    have ha_mod : a % M = (a - (m * M + 1) + 1) % M := by
      have : a = (a - (m * M + 1) + 1) + m * M := by omega
      conv_lhs => rw [this, Nat.add_mul_mod_self_right]
    have hb_mod : b % M = (b - (m * M + 1) + 1) % M := by
      have : b = (b - (m * M + 1) + 1) + m * M := by omega
      conv_lhs => rw [this, Nat.add_mul_mod_self_right]
    have hstep : (m + 1) * M = m * M + M := by ring
    by_cases h1 : a - (m * M + 1) + 1 = M
    · have ha0 : a % M = 0 := by rw [ha_mod, h1, Nat.mod_self]
      have hb0 : (b - (m * M + 1) + 1) % M = 0 := by rw [← hb_mod, ← hmod, ha0]
      have hb_le : b - (m * M + 1) + 1 ≤ M := by omega
      have hb_pos : 0 < b - (m * M + 1) + 1 := by omega
      have h2 : b - (m * M + 1) + 1 = M := Nat.eq_of_dvd_of_lt_two_mul hb_pos.ne'
        (Nat.dvd_of_mod_eq_zero hb0) (by omega)
      omega
    · have ha_lt : a - (m * M + 1) + 1 < M := by omega
      rw [ha_mod, Nat.mod_eq_of_lt ha_lt] at hmod
      by_cases h2 : b - (m * M + 1) + 1 = M
      · have hb0 : b % M = 0 := by rw [hb_mod, h2, Nat.mod_self]
        rw [hb0] at hmod; omega
      · have hb_lt : b - (m * M + 1) + 1 < M := by omega
        rw [hb_mod, Nat.mod_eq_of_lt hb_lt] at hmod
        omega
  · intro u hu
    rw [mem_filter] at hu
    let v : ZMod M := u - 1
    let n := m * M + v.val + 1
    have hn_Icc : n ∈ Finset.Icc (m * M + 1) ((m + 1) * M) := by
      have hval_lt : v.val < M := ZMod.val_lt v
      rw [Finset.mem_Icc]
      dsimp only [n]
      constructor <;> nlinarith
    have hcast : (n : ZMod M) = u := by
      dsimp only [n]
      push_cast
      rw [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
      dsimp only [v]
      ring
    refine ⟨n, mem_filter.mpr ⟨hn_Icc, ?_⟩, hcast⟩
    have hp := hu.2
    rw [← hcast, periodicModelSum_natCast_eq_truncDiff y r (by omega)] at hp
    exact hp

/-- Period-counting upper bound:
$\#S(x, y, r, \varepsilon) \le x \cdot \mathbb{P}(|W_{y,r} - \log k| \le 3\varepsilon) +
M_{y,r}$. -/
theorem card_mainSetS_le_mul_prob_add_periodModulus (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (y : ℝ)
    (r : ℕ) (ε : ℝ) :
    ((mainSetS k x y r ε).card : ℝ) ≤
      x * (uniformZModMeasure (periodModulus y r)).real
        {u | |periodicModelSum y r u - Real.log (k : ℝ)| ≤ 3 * ε} +
        (periodModulus y r : ℝ) := by
  let M := periodModulus y r
  let N := ⌊x⌋₊
  let q := N / M
  have hM_pos : 0 < M := periodModulus_pos y r
  have hsub : mainSetS k x y r ε ⊆
      ((range q).biUnion (fun m ↦
        (Finset.Icc (m * M + 1) ((m + 1) * M)).filter
          (fun n ↦ |truncDiff y r n - Real.log (k : ℝ)| ≤ 3 * ε))) ∪
      ((Finset.Icc (q * M + 1) ((q + 1) * M)).filter
        (fun n ↦ |truncDiff y r n - Real.log (k : ℝ)| ≤ 3 * ε)) := by
    intro n hn
    rw [mem_mainSetS] at hn
    let m := (n - 1) / M
    have hm_le_q : m ≤ q := Nat.div_le_div_right (by omega)
    have hlo : m * M + 1 ≤ n := by
      have := Nat.div_mul_le_self (n - 1) M
      dsimp only [m]
      omega
    have hhi : n ≤ (m + 1) * M := by
      have := Nat.lt_mul_div_succ (n - 1) hM_pos
      have hstep : (m + 1) * M = M * ((n - 1) / M + 1) := by dsimp only [m]; ring
      omega
    rw [Finset.mem_union]
    rcases lt_or_eq_of_le hm_le_q with hlt | heq
    · exact Or.inl (mem_biUnion.mpr
        ⟨m, mem_range.mpr hlt, mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hn.2.2⟩⟩)
    · rw [heq] at hlo hhi
      exact Or.inr (mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hn.2.2⟩)
  let s_event : Finset (ZMod M) := Finset.univ.filter (fun u : ZMod M ↦
    |periodicModelSum y r u - Real.log (k : ℝ)| ≤ 3 * ε)
  let C := s_event.card
  have hnat_card : (mainSetS k x y r ε).card ≤ q * C + M := by
    calc (mainSetS k x y r ε).card
        ≤ (((range q).biUnion (fun m ↦
            (Finset.Icc (m * M + 1) ((m + 1) * M)).filter
              (fun n ↦ |truncDiff y r n - Real.log (k : ℝ)| ≤ 3 * ε))) ∪
          ((Finset.Icc (q * M + 1) ((q + 1) * M)).filter
            (fun n ↦ |truncDiff y r n - Real.log (k : ℝ)| ≤ 3 * ε))).card :=
          card_le_card hsub
      _ ≤ ((range q).biUnion (fun m ↦
            (Finset.Icc (m * M + 1) ((m + 1) * M)).filter
              (fun n ↦ |truncDiff y r n - Real.log (k : ℝ)| ≤ 3 * ε))).card +
          ((Finset.Icc (q * M + 1) ((q + 1) * M)).filter
            (fun n ↦ |truncDiff y r n - Real.log (k : ℝ)| ≤ 3 * ε)).card :=
          card_union_le _ _
      _ ≤ (∑ _m ∈ range q, C) + (Finset.Icc (q * M + 1) ((q + 1) * M)).card := by
          gcongr
          · refine card_biUnion_le.trans (sum_le_sum fun m _ ↦ ?_)
            exact (card_period_block_eq k y r ε m).le
          · exact filter_subset _ _
      _ = q * C + M := by
          rw [sum_const, card_range, smul_eq_mul, Nat.card_Icc]
          have hstep : (q + 1) * M = q * M + M := by ring
          congr 1
          omega
  have hevent_eq : ({u : ZMod M | |periodicModelSum y r u - Real.log (k : ℝ)| ≤ 3 * ε} :
      Set (ZMod M)) = (s_event : Set (ZMod M)) := by
    ext u
    simp [s_event]
  change ((mainSetS k x y r ε).card : ℝ) ≤
    x * (uniformZModMeasure M).real
      {u : ZMod M | |periodicModelSum y r u - Real.log (k : ℝ)| ≤ 3 * ε} + (M : ℝ)
  rw [hevent_eq, uniformZModMeasure_real_coe_finset]
  have hM_real_pos : 0 < (M : ℝ) := by exact_mod_cast hM_pos
  have hqM_le : (q : ℝ) * (M : ℝ) ≤ x := by
    have hnat : q * M ≤ N := Nat.div_mul_le_self N M
    exact (by exact_mod_cast hnat : (q : ℝ) * (M : ℝ) ≤ (N : ℝ)).trans (Nat.floor_le hx)
  have hcast : ((mainSetS k x y r ε).card : ℝ) ≤ (q : ℝ) * (C : ℝ) + (M : ℝ) := by
    exact_mod_cast hnat_card
  have hprob_eq : (q : ℝ) * (C : ℝ) = ((q : ℝ) * (M : ℝ)) * ((C : ℝ) / (M : ℝ)) := by
    field_simp [hM_real_pos.ne']
  have hmul_le : ((q : ℝ) * (M : ℝ)) * ((C : ℝ) / (M : ℝ)) ≤ x * ((C : ℝ) / (M : ℝ)) :=
    mul_le_mul_of_nonneg_right hqM_le (by positivity)
  linarith

/-- Chebyshev-exponential form of `\label{eq:2}`: whenever `0 ≤ x` and
`Chebyshev.theta y ≤ (102 / 100) * y`,
$\#S(x, y, r, \varepsilon) \le x \cdot \mathbb{P}(|W_{y,r} - \log k| \le 3\varepsilon) +
\exp(1.02 r y)$. -/
theorem card_mainSetS_le_mul_prob_add_exp (k : ℕ) {x y : ℝ} (hx : 0 ≤ x)
    (htheta : Chebyshev.theta y ≤ (102 / 100 : ℝ) * y) (r : ℕ) (ε : ℝ) :
    ((mainSetS k x y r ε).card : ℝ) ≤
      x * (uniformZModMeasure (periodModulus y r)).real
        {u | |periodicModelSum y r u - Real.log (k : ℝ)| ≤ 3 * ε} +
        Real.exp ((102 / 100 : ℝ) * (r : ℝ) * y) :=
  (card_mainSetS_le_mul_prob_add_periodModulus k hx y r ε).trans
    (add_le_add_right (cast_periodModulus_le_exp_of_theta htheta r) _)

end PeriodicProbModel

/-! ### 3. Three-Cluster Support Concentration (`Lemma 3.2`) -/

section LemmaThreeTwo

private def negCluster (p r : ℕ) [NeZero (p ^ r)] : Finset (ZMod (p ^ r)) :=
  Finset.univ.filter (fun u ↦ p ∣ u.val)

private def posCluster (p r : ℕ) [NeZero (p ^ r)] : Finset (ZMod (p ^ r)) :=
  Finset.univ.filter (fun u ↦ p ∣ u.val + 1)

private def zeroCluster (p r : ℕ) [NeZero (p ^ r)] : Finset (ZMod (p ^ r)) :=
  Finset.univ.filter (fun u ↦ ¬ p ∣ u.val ∧ ¬ p ∣ u.val + 1)

private lemma card_negCluster {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) [NeZero (p ^ r)] :
    (negCluster p r).card = p ^ (r - 1) := by
  have hpow : p * p ^ (r - 1) = p ^ r := by
    conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  rw [← Finset.card_range (p ^ (r - 1))]
  refine (Finset.card_bij (s := Finset.range (p ^ (r - 1))) (t := negCluster p r)
    (fun m _ ↦ ((p * m : ℕ) : ZMod (p ^ r))) ?_ ?_ ?_).symm
  · intro m hm
    rw [Finset.mem_range] at hm
    have hlt : p * m < p ^ r := by nlinarith [hp.pos]
    rw [negCluster, mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    exact dvd_mul_right p m
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    have ha_lt : p * a < p ^ r := by nlinarith [hp.pos]
    have hb_lt : p * b < p ^ r := by nlinarith [hp.pos]
    have hval := congrArg ZMod.val hab
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hval
    exact Nat.mul_left_cancel hp.pos hval
  · intro u hu
    rw [negCluster, mem_filter] at hu
    rcases hu.2 with ⟨m, hm⟩
    have hu_lt : u.val < p ^ r := ZMod.val_lt u
    have hm_lt : m < p ^ (r - 1) := by nlinarith [hp.pos]
    refine ⟨m, Finset.mem_range.mpr hm_lt, ?_⟩
    rw [← hm, ZMod.natCast_zmod_val]

private lemma card_posCluster {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) [NeZero (p ^ r)] :
    (posCluster p r).card = p ^ (r - 1) := by
  have hpow : p * p ^ (r - 1) = p ^ r := by
    conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hp2 : 2 ≤ p := hp.two_le
  rw [← Finset.card_range (p ^ (r - 1))]
  refine (Finset.card_bij (s := Finset.range (p ^ (r - 1))) (t := posCluster p r)
    (fun m _ ↦ ((p * m + p - 1 : ℕ) : ZMod (p ^ r))) ?_ ?_ ?_).symm
  · intro m hm
    rw [Finset.mem_range] at hm
    have hmul_le : p * (m + 1) ≤ p * p ^ (r - 1) := Nat.mul_le_mul_left p hm
    have hlt : p * m + p - 1 < p ^ r := by
      have : p * (m + 1) = p * m + p := by ring
      omega
    rw [posCluster, mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have heq1 : p * m + p - 1 + 1 = p * (m + 1) := by
      have : p * (m + 1) = p * m + p := by ring
      omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, heq1]
    exact dvd_mul_right p (m + 1)
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    have ha_mul : p * (a + 1) ≤ p * p ^ (r - 1) := Nat.mul_le_mul_left p ha
    have hb_mul : p * (b + 1) ≤ p * p ^ (r - 1) := Nat.mul_le_mul_left p hb
    have ha_lt : p * a + p - 1 < p ^ r := by
      have : p * (a + 1) = p * a + p := by ring
      omega
    have hb_lt : p * b + p - 1 < p ^ r := by
      have : p * (b + 1) = p * b + p := by ring
      omega
    have hval := congrArg ZMod.val hab
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hval
    have : p * a = p * b := by omega
    exact Nat.mul_left_cancel hp.pos this
  · intro u hu
    rw [posCluster, mem_filter] at hu
    rcases hu.2 with ⟨k, hk⟩
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this; omega
    let m := k - 1
    have hu_lt : u.val < p ^ r := ZMod.val_lt u
    have hm_lt : m < p ^ (r - 1) := by
      dsimp only [m]
      have hle : p * (k - 1 + 1) ≤ p * p ^ (r - 1) := by
        have : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
        rw [this]
        omega
      exact Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_left hle hp.pos)
    have heq : p * m + p - 1 = u.val := by
      have hmul : p * m + p = p * k := by
        dsimp only [m]
        calc p * (k - 1) + p = p * (k - 1 + 1) := by ring
          _ = p * k := by rw [Nat.sub_add_cancel hk_pos]
      omega
    refine ⟨m, Finset.mem_range.mpr hm_lt, ?_⟩
    rw [heq, ZMod.natCast_zmod_val]

private lemma card_zeroCluster {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) [NeZero (p ^ r)] :
    (zeroCluster p r).card = (p - 2) * p ^ (r - 1) := by
  have hpow : p * p ^ (r - 1) = p ^ r := by
    conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have huniv : (Finset.univ : Finset (ZMod (p ^ r))) =
      negCluster p r ∪ posCluster p r ∪ zeroCluster p r := by
    refine Finset.ext fun u ↦ ?_
    simp only [Finset.mem_univ, negCluster, posCluster, zeroCluster, Finset.mem_union,
      Finset.mem_filter, true_and, true_iff]
    tauto
  have hdisj1 : Disjoint (negCluster p r) (posCluster p r) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rw [negCluster, mem_filter] at h1
    rw [posCluster, mem_filter] at h2
    have hdvd1 : p ∣ 1 := (Nat.dvd_add_right h1.2).mp h2.2
    exact hp.not_dvd_one hdvd1
  have hdisj2 : Disjoint (negCluster p r ∪ posCluster p r) (zeroCluster p r) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rw [zeroCluster, mem_filter] at h2
    rw [Finset.mem_union, negCluster, posCluster, mem_filter, mem_filter] at h1
    rcases h1 with h1 | h1
    · exact h2.2.1 h1.2
    · exact h2.2.2 h1.2
  have hsum : p ^ r = p ^ (r - 1) + p ^ (r - 1) + (zeroCluster p r).card := by
    have hc := congrArg Finset.card huniv
    rw [Finset.card_univ, ZMod.card, card_union_of_disjoint hdisj2,
      card_union_of_disjoint hdisj1, card_negCluster hp hr, card_posCluster hp hr] at hc
    exact hc
  have hp2 : 2 ≤ p := hp.two_le
  have hmul : (p - 2) * p ^ (r - 1) = p * p ^ (r - 1) - 2 * p ^ (r - 1) :=
    Nat.sub_mul p 2 (p ^ (r - 1))
  omega

private lemma localPrimeJump_eq_zero_of_mem_zeroCluster {p r : ℕ}
    [NeZero (p ^ r)] {u : ZMod (p ^ r)} (hu : u ∈ zeroCluster p r) :
    localPrimeJump p r u = 0 := by
  rw [zeroCluster, mem_filter] at hu
  have h1 : (u.val + 1).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hu.2.2
  have h2 : (u.val + p ^ r).factorization p = 0 := by
    refine Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦ hu.2.1 ?_
    by_cases hr0 : r = 0
    · subst hr0
      have hlt1 : u.val < 1 := by simpa using ZMod.val_lt u
      have hu0 : u.val = 0 := by omega
      rw [hu0]
      exact dvd_zero p
    · exact (Nat.dvd_add_left (dvd_pow_self p hr0)).mp hdvd
  rw [localPrimeJump_def, h1, h2]
  simp

private lemma localPrimeJump_mem_pos_of_mem_posCluster {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    [NeZero (p ^ r)] {u : ZMod (p ^ r)} (hu : u ∈ posCluster p r) :
    localPrimeJump p r u ∈ Set.Icc (logAbundancy p) (logAbundancy (p ^ r)) := by
  rw [posCluster, mem_filter] at hu
  have hndvd_u : ¬ p ∣ u.val := fun hdvd ↦ hp.not_dvd_one ((Nat.dvd_add_right hdvd).mp hu.2)
  have hndvd_ur : ¬ p ∣ u.val + p ^ r := fun hdvd ↦
    hndvd_u ((Nat.dvd_add_left (dvd_pow_self p (by omega))).mp hdvd)
  have h2 : (u.val + p ^ r).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hndvd_ur
  have h1_pos : 1 ≤ (u.val + 1).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hu.2)
  have ha_ge : 1 ≤ min ((u.val + 1).factorization p) r := le_min h1_pos hr
  have ha_le : min ((u.val + 1).factorization p) r ≤ r := Nat.min_le_right _ _
  rw [localPrimeJump_def, h2, Nat.zero_min, pow_zero, logAbundancy_one, sub_zero]
  exact ⟨logAbundancy_prime_le_prime_pow hp ha_ge, logAbundancy_prime_pow_mono hp ha_le⟩

private lemma localPrimeJump_mem_neg_of_mem_negCluster {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    [NeZero (p ^ r)] {u : ZMod (p ^ r)} (hu : u ∈ negCluster p r) :
    localPrimeJump p r u ∈ Set.Icc (-logAbundancy (p ^ r)) (-logAbundancy p) := by
  rw [negCluster, mem_filter] at hu
  have hndvd_u1 : ¬ p ∣ u.val + 1 := fun hdvd ↦ hp.not_dvd_one ((Nat.dvd_add_right hu.2).mp hdvd)
  have h1 : (u.val + 1).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hndvd_u1
  have hpr_pos : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
  have hdvd_ur : p ∣ u.val + p ^ r := dvd_add hu.2 (dvd_pow_self p (by omega))
  have h2_pos : 1 ≤ (u.val + p ^ r).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hdvd_ur)
  have ha_ge : 1 ≤ min ((u.val + p ^ r).factorization p) r := le_min h2_pos hr
  have ha_le : min ((u.val + p ^ r).factorization p) r ≤ r := Nat.min_le_right _ _
  rw [localPrimeJump_def, h1, Nat.zero_min, pow_zero, logAbundancy_one, zero_sub, Set.mem_Icc]
  exact ⟨neg_le_neg (logAbundancy_prime_pow_mono hp ha_le),
    neg_le_neg (logAbundancy_prime_le_prime_pow hp ha_ge)⟩

/-- **Lemma 3.2 (`arXiv:2605.21524v1`)**: For every prime `p ≥ 5`, exponent `r ≥ 1`, and interval
length `0 ≤ L < logAbundancy p`, the interval Lévy concentration function of `localPrimeJump p r`
under `uniformZModMeasure (p ^ r)` equals `1 - 2 / p`. -/
theorem levyConcInterval_localPrimeJump_of_five_le {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) {L : ℝ} (hL0 : 0 ≤ L) (hL_lt : L < logAbundancy p) :
    have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    levyConcInterval (localPrimeJump p r) (uniformZModMeasure (p ^ r)) L =
      1 - 2 / (p : ℝ) := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hpr_pos : 0 < ((p ^ r : ℕ) : ℝ) := by positivity
  have hpr_eq : ((p ^ r : ℕ) : ℝ) = (p : ℝ) * ((p ^ (r - 1) : ℕ) : ℝ) := by
    have hnat : p ^ r = p * p ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    exact_mod_cast hnat
  have hpr1_pos : 0 < ((p ^ (r - 1) : ℕ) : ℝ) := by positivity
  have hzero_prob : (uniformZModMeasure (p ^ r)).real (zeroCluster p r : Set (ZMod (p ^ r))) =
      1 - 2 / (p : ℝ) := by
    rw [uniformZModMeasure_real_coe_finset, card_zeroCluster hp hr]
    have hsub : (((p - 2) * p ^ (r - 1) : ℕ) : ℝ) =
        ((p : ℝ) - 2) * ((p ^ (r - 1) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub (show 2 ≤ p by omega)]
      ring
    rw [hsub, hpr_eq]
    field_simp [hp_pos.ne', hpr1_pos.ne']
  have hpos_prob : (uniformZModMeasure (p ^ r)).real (posCluster p r : Set (ZMod (p ^ r))) =
      1 / (p : ℝ) := by
    rw [uniformZModMeasure_real_coe_finset, card_posCluster hp hr, hpr_eq]
    field_simp [hp_pos.ne', hpr1_pos.ne']
  have hneg_prob : (uniformZModMeasure (p ^ r)).real (negCluster p r : Set (ZMod (p ^ r))) =
      1 / (p : ℝ) := by
    rw [uniformZModMeasure_real_coe_finset, card_negCluster hp hr, hpr_eq]
    field_simp [hp_pos.ne', hpr1_pos.ne']
  apply le_antisymm
  · refine levyConcInterval_le_of_forall fun a ↦ ?_
    have hp5_real : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hthird : 1 / (p : ℝ) ≤ 1 - 2 / (p : ℝ) := by
      rw [div_le_iff₀ hp_pos, sub_mul, div_mul_cancel₀ _ hp_pos.ne']
      linarith
    have hgp_pos : 0 < logAbundancy p := logAbundancy_pos_iff.mpr hp.two_le
    by_cases h0 : (0 : ℝ) ∈ Set.Icc a (a + L)
    · have hsub : {u : ZMod (p ^ r) | localPrimeJump p r u ∈ Set.Icc a (a + L)} ⊆
          (zeroCluster p r : Set (ZMod (p ^ r))) := by
        intro u hu
        rw [Set.mem_ofPred_eq] at hu
        rw [Finset.mem_coe, zeroCluster, mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro hdvd
          have hneg := localPrimeJump_mem_neg_of_mem_negCluster hp hr
            (mem_filter.mpr ⟨Finset.mem_univ _, hdvd⟩)
          linarith [hu.1, hneg.2, h0.2]
        · intro hdvd
          have hpos := localPrimeJump_mem_pos_of_mem_posCluster hp hr
            (mem_filter.mpr ⟨Finset.mem_univ _, hdvd⟩)
          linarith [hu.2, hpos.1, h0.1]
      exact (measureReal_mono hsub).trans hzero_prob.le
    · by_cases hpos_hit : ∃ u : ZMod (p ^ r),
          u ∈ posCluster p r ∧ localPrimeJump p r u ∈ Set.Icc a (a + L)
      · rcases hpos_hit with ⟨u₀, hu₀_pos, hu₀_mem⟩
        have hsub : {u : ZMod (p ^ r) | localPrimeJump p r u ∈ Set.Icc a (a + L)} ⊆
            (posCluster p r : Set (ZMod (p ^ r))) := by
          intro u hu
          rw [Set.mem_ofPred_eq] at hu
          rw [Finset.mem_coe]
          by_cases h1 : p ∣ u.val
          · exfalso
            have hneg := localPrimeJump_mem_neg_of_mem_negCluster hp hr
              (mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
            have hpos := localPrimeJump_mem_pos_of_mem_posCluster hp hr hu₀_pos
            linarith [hu.1, hu₀_mem.2, hneg.2, hpos.1]
          · by_cases h2 : p ∣ u.val + 1
            · exact mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
            · exfalso
              have hz := localPrimeJump_eq_zero_of_mem_zeroCluster
                (mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
              rw [hz] at hu
              exact h0 hu
        exact ((measureReal_mono hsub).trans hpos_prob.le).trans hthird
      · push Not at hpos_hit
        have hsub : {u : ZMod (p ^ r) | localPrimeJump p r u ∈ Set.Icc a (a + L)} ⊆
            (negCluster p r : Set (ZMod (p ^ r))) := by
          intro u hu
          rw [Set.mem_ofPred_eq] at hu
          rw [Finset.mem_coe]
          by_cases h1 : p ∣ u.val
          · exact mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
          · by_cases h2 : p ∣ u.val + 1
            · exact absurd hu (hpos_hit u (mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
            · exfalso
              have hz := localPrimeJump_eq_zero_of_mem_zeroCluster
                (mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
              rw [hz] at hu
              exact h0 hu
        exact ((measureReal_mono hsub).trans hneg_prob.le).trans hthird
  · have hsub : (zeroCluster p r : Set (ZMod (p ^ r))) ⊆
        {u : ZMod (p ^ r) | localPrimeJump p r u ∈ Set.Icc 0 (0 + L)} := by
      intro u hu
      rw [Finset.mem_coe] at hu
      rw [Set.mem_ofPred_eq, localPrimeJump_eq_zero_of_mem_zeroCluster hu, Set.mem_Icc]
      exact ⟨le_rfl, by linarith⟩
    calc 1 - 2 / (p : ℝ)
        = (uniformZModMeasure (p ^ r)).real (zeroCluster p r : Set (ZMod (p ^ r))) :=
          hzero_prob.symm
      _ ≤ (uniformZModMeasure (p ^ r)).real
            {u | localPrimeJump p r u ∈ Set.Icc 0 (0 + L)} :=
          measureReal_mono hsub
      _ ≤ levyConcInterval (localPrimeJump p r) (uniformZModMeasure (p ^ r)) L :=
          measureReal_mem_Icc_le_levyConcInterval _ _ 0 L

end LemmaThreeTwo

/-! ### 4. Effective Primes $\mathcal{P}^*$ and Kolmogorov–Rogozin–Petrov Bound -/

section PetrovBound

/-- Effective prime set
$\mathcal{P}^* := \{p \le y \text{ prime} : 5 \le p \le \frac{1}{13 \varepsilon}\}$. -/
noncomputable def effectivePrimes (y ε : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊y⌋₊).filter (fun p : ℕ ↦ 5 ≤ p ∧ (p : ℝ) ≤ 1 / (13 * ε))

/-- Membership characterization for `effectivePrimes`. -/
@[simp]
theorem mem_effectivePrimes {y ε : ℝ} {p : ℕ} :
    p ∈ effectivePrimes y ε ↔ p ≤ ⌊y⌋₊ ∧ p.Prime ∧ 5 ≤ p ∧ (p : ℝ) ≤ 1 / (13 * ε) := by
  simp only [effectivePrimes, mem_filter, Nat.mem_primesLE, and_assoc]

/-- For every `p ∈ effectivePrimes y ε` with `0 < ε`, `6 * ε < logAbundancy p`. -/
theorem six_mul_lt_logAbundancy_of_mem_effectivePrimes {y ε : ℝ} (hε : 0 < ε) {p : ℕ}
    (hp : p ∈ effectivePrimes y ε) : 6 * ε < logAbundancy p := by
  rw [effectivePrimes, mem_filter] at hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp.1
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hp_le : (p : ℝ) ≤ 1 / (13 * ε) := hp.2.2
  rw [le_div_iff₀ (by positivity)] at hp_le
  have h1 : (13 : ℝ) / 2 * ε ≤ 1 / (2 * (p : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith [one_div_two_mul_le_logAbundancy_prime hp_prime]

/-- Kolmogorov–Rogozin–Petrov concentration bound:
$\mathbb{P}(|W_{y,r} - \log k| \le 3\varepsilon) \le A_{\mathrm{KR}}
\bigl(\sum_{p \in \mathcal{P}^*} \frac{2}{p}\bigr)^{-1/2}$. -/
theorem prob_abs_periodicModelSum_sub_log_le (k : ℕ) (y : ℝ) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ}
    (hε : 0 < ε) (hD : 0 < ∑ p ∈ effectivePrimes y ε, (2 / (p : ℝ))) :
    (uniformZModMeasure (periodModulus y r)).real
        {u | |periodicModelSum y r u - Real.log (k : ℝ)| ≤ 3 * ε} ≤
      kolmogorovRogozinConst *
        (∑ p ∈ effectivePrimes y ε, (2 / (p : ℝ))) ^ (-(1 / 2 : ℝ)) := by
  let S_all : Finset (Nat.primesLE ⌊y⌋₊) := Finset.univ
  let T_eff : Finset (Nat.primesLE ⌊y⌋₊) :=
    S_all.filter (fun p : Nat.primesLE ⌊y⌋₊ ↦ p.1 ∈ effectivePrimes y ε)
  let X : Nat.primesLE ⌊y⌋₊ → ZMod (periodModulus y r) → ℝ := fun p u ↦
    localPrimeJump p.1 r (ZMod.castHom (pow_dvd_periodModulus p.2 r) (ZMod (p.1 ^ r)) u)
  have hW_eq : periodicModelSum y r = fun u ↦ ∑ p ∈ S_all, X p u := by
    ext u
    rfl
  have hindep : iIndepFun X (uniformZModMeasure (periodModulus y r)) :=
    iIndepFun_localPrimeJump y r
  have hmeas : ∀ p ∈ S_all, Measurable (X p) := fun _ _ ↦ Measurable.of_discrete
  have hQ_sub : levyConcInterval (periodicModelSum y r)
      (uniformZModMeasure (periodModulus y r)) (6 * ε) ≤
      levyConcInterval (fun u ↦ ∑ p ∈ T_eff, X p u)
        (uniformZModMeasure (periodModulus y r)) (6 * ε) := by
    rw [hW_eq]
    exact hindep.levyConcInterval_sum_subset_le (filter_subset _ _) hmeas (6 * ε)
  have hQ_local : ∀ p ∈ T_eff,
      1 - levyConcInterval (X p) (uniformZModMeasure (periodModulus y r)) (6 * ε) =
        2 / (p.1 : ℝ) := by
    intro p hp
    have hp_eff : p.1 ∈ effectivePrimes y ε := (mem_filter.mp hp).2
    have hp_prime : p.1.Prime := Nat.prime_of_mem_primesLE p.2
    have hp5 : 5 ≤ p.1 := (mem_filter.mp hp_eff).2.1
    have : NeZero (p.1 ^ r) := ⟨pow_ne_zero r hp_prime.ne_zero⟩
    have hid := identDistrib_localPrimeJump y r p.2
    rw [hid.levyConcInterval_eq (6 * ε),
      levyConcInterval_localPrimeJump_of_five_le hp_prime hp5 hr (by positivity)
        (six_mul_lt_logAbundancy_of_mem_effectivePrimes hε hp_eff)]
    ring
  have hsum_eq :
      (∑ p ∈ T_eff,
        (1 - levyConcInterval (X p) (uniformZModMeasure (periodModulus y r)) (6 * ε))) =
        ∑ p ∈ effectivePrimes y ε, (2 / (p : ℝ)) := by
    calc (∑ p ∈ T_eff,
          (1 - levyConcInterval (X p) (uniformZModMeasure (periodModulus y r)) (6 * ε)))
        = ∑ p ∈ T_eff, (2 / (p.1 : ℝ)) := sum_congr rfl hQ_local
      _ = ∑ p ∈ T_eff.image Subtype.val, (2 / (p : ℝ)) :=
          (Finset.sum_image (s := T_eff) (f := fun p : ℕ ↦ 2 / (p : ℝ))
            (g := Subtype.val) (fun a _ b _ h ↦ Subtype.ext h)).symm
      _ = ∑ p ∈ effectivePrimes y ε, (2 / (p : ℝ)) := by
          congr 1
          ext p
          rw [Finset.mem_image]
          refine ⟨?_, fun hp_eff ↦ ?_⟩
          · rintro ⟨⟨p', hp'⟩, hmem, rfl⟩
            exact (mem_filter.mp hmem).2
          · exact ⟨⟨p, (mem_filter.mp hp_eff).1⟩, mem_filter.mpr ⟨mem_univ _, hp_eff⟩, rfl⟩
  have hKR := hindep.levyConcInterval_sum_le_one_sub_rpow_neg_half T_eff
    (fun p _ ↦ hmeas p (mem_univ p)) (by positivity : 0 < 6 * ε) (hsum_eq.symm ▸ hD)
  rw [hsum_eq] at hKR
  calc (uniformZModMeasure (periodModulus y r)).real
        {u | |periodicModelSum y r u - Real.log (k : ℝ)| ≤ 3 * ε}
      ≤ levyConcInterval (periodicModelSum y r)
          (uniformZModMeasure (periodModulus y r)) (2 * (3 * ε)) :=
        measureReal_abs_sub_le_levyConcInterval _ _ _ _
    _ = levyConcInterval (periodicModelSum y r)
          (uniformZModMeasure (periodModulus y r)) (6 * ε) := by ring_nf
    _ ≤ levyConcInterval (fun u ↦ ∑ p ∈ T_eff, X p u)
          (uniformZModMeasure (periodModulus y r)) (6 * ε) := hQ_sub
    _ ≤ kolmogorovRogozinConst *
          (∑ p ∈ effectivePrimes y ε, (2 / (p : ℝ))) ^ (-(1 / 2 : ℝ)) := hKR

end PetrovBound

end Papers.arxiv_2605_21524
