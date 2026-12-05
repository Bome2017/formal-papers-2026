module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Daniel Dobak, Vojtěch Rödl,
   Marcelo Sales, "On Ramsey numbers of Steiner systems", arXiv:2603.06799,
   https://arxiv.org/abs/2603.06799. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06799.Defs
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
import PaperLib.Probability.Concentration.Hypergeometric.Chernoff
import Mathlib.Tactic

/-!
# Hypergeometric Tail Bounds and the Auxiliary Partial Steiner Blow-Up

This module formalizes the first part of Section 3.1 of Ayush Basu, Daniel Dobak, Vojtěch Rödl,
and Marcelo Sales, *"On Ramsey numbers of Steiner systems"* (`arXiv:2603.06799`):

- Upper and lower Chernoff-type tail inequalities (`thm_chernoff_upper`, `thm_chernoff_lower`) for
  hypergeometric distributions `TauCeti.Probability.hypergeometricMeasure N K n`, together with a
  concrete counterexample (`counterexample_thm_chernoff_literal_upper`) to the un-doubled
  denominator $2\mu + s/3$ in the literal upper-tail formula.
- The auxiliary $(k, k-1)$-system blow-up $R$ (`auxHypergraph`) on vertex carrier `AuxVertex` of
  size $N = mn + m^{k-1}\bigl(\binom{n-1}{k-1} + 1\bigr)$ (`auxN`) with $m = n^{k+3}$ (`auxM`),
  its vertex partition $V(R) = \bigcup_{J \in \Omega_I} V_J \cup \bigcup_{i=1}^n V_i$, its exact
  edge count, the partial Steiner $(k, k-1)$-system property, and the unique transversal extension
  property $(\star)$ (`existsUnique_auxVertex_mem_edges`), alongside the exponent-comparison
  statement (`counterexample_aux_exponent_mismatch`).
- Induced vertex orderings `<_ψ` (`orderedAuxHypergraph`, `orderedAuxHypergraphEmb`), existential
  goodness predicates (`IsGoodBijection`, `IsRevGoodBijection`, `IsGoodInjection`,
  `IsRevGoodInjection`), and the counting disproof (`counterexample_forall_good_bijection`) of the
  universal-quantifier variant `IsForallGoodBijection` at $k = 3$, $n = 50$, $I = \{1, 2\}$.

## Main declarations

- `Papers.«arxiv-2603.06799».thm_chernoff_upper`, `thm_chernoff_lower`: hypergeometric upper and
  lower tail bounds.
- `Papers.«arxiv-2603.06799».counterexample_thm_chernoff_literal_upper`: concrete counterexample to
  $\mathbb{P}(X > \mu + s) \le \exp(-s^2 / (2\mu + s/3))$.
- `Papers.«arxiv-2603.06799».auxM`, `auxN`, `auxPaperN`, `AuxVertex`, `auxHypergraph`: parameters,
  vertex carrier, and auxiliary $(k, k-1)$-system $R$.
- `Papers.«arxiv-2603.06799».counterexample_aux_exponent_mismatch`: strict inequality
  `auxN k n < auxPaperN k n` for $k, n \ge 3$.
- `Papers.«arxiv-2603.06799».isPartialSteinerSystem_auxHypergraph`,
  `existsUnique_auxVertex_mem_edges`: $(k, k-1)$-system property and unique extension $(\star)$.
- `Papers.«arxiv-2603.06799».orderedAuxHypergraph`, `IsGoodBijection`, `IsForallGoodBijection`,
  `counterexample_forall_good_bijection`: induced orderings, goodness predicates, and refutation of
  universal goodness.

## Source correspondence

- `ramsey_steiner.tex`, lines 3040–3046 (`\label{thm:chernoff}`): `thm_chernoff_upper`,
  `thm_chernoff_lower`, `counterexample_thm_chernoff_literal_upper`.
- `ramsey_steiner.tex`, lines 3048–3068 (`\label{eq:m}`, `\label{eq:star}`): `auxM`, `auxN`,
  `auxPaperN`, `counterexample_aux_exponent_mismatch`, `AuxVertex`, `auxHypergraph`,
  `card_auxVertex`, `card_edges_auxHypergraph`, `isPartialSteinerSystem_auxHypergraph`,
  `existsUnique_auxVertex_mem_edges`.
- `ramsey_steiner.tex`, lines 3069–3072 and 3216: `orderedAuxHypergraph`, `IsGoodBijection`,
  `IsForallGoodBijection`, `counterexample_forall_good_bijection`.
-/

public section

namespace Papers.arxiv_2603_06799

open Finset MeasureTheory TauCeti TauCeti.Probability

universe u

/-! ### Hypergeometric Chernoff bounds and literal-exponent counterexample -/

private lemma hypergeometricMeasure_eq_dirac_zero_of_mul_eq_zero {N K n : ℕ}
    (hK : K ≤ N) (hn : n ≤ N) (h0 : K = 0 ∨ n = 0) :
    hypergeometricMeasure N K n = Measure.dirac 0 := by
  rcases h0 with rfl | rfl
  · exact hypergeometricMeasure_eq_dirac_of_support hK hn fun k hk ↦ Nat.le_zero.mp hk.1
  · exact hypergeometricMeasure_zero_sample hK

/-- Bernstein-type upper-tail inequality (weak inequality form) for a hypergeometric distribution
`hypergeometricMeasure N K n` with mean $\mu = nK / N$: for all $K \le N$, $n \le N$, and $s \ge 0$,
$\mathbb{P}(X \ge \mu + s) \le \exp\bigl(-s^2 / (2\mu + 2s/3)\bigr)$. -/
theorem thm_chernoff_upper_ge {N K n : ℕ} {s : ℝ} (hK : K ≤ N) (hn : n ≤ N) (hs : 0 ≤ s) :
    (hypergeometricMeasure N K n).real {j : ℕ | (n : ℝ) * K / N + s ≤ (j : ℝ)} ≤
      Real.exp (-s ^ 2 / (2 * ((n : ℝ) * K / N) + 2 * s / 3)) := by
  have _ := isProbabilityMeasure_hypergeometricMeasure hK hn
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  have hμ_nonneg : 0 ≤ (n : ℝ) * K / N := by positivity
  rcases eq_or_lt_of_le hμ_nonneg with hμ0 | hμ_pos
  · have hKN0 : K = 0 ∨ n = 0 := by
      by_contra! hpos
      have hKpos : 0 < K := Nat.pos_of_ne_zero hpos.1
      have hnpos : 0 < n := Nat.pos_of_ne_zero hpos.2
      have hNpos : 0 < N := lt_of_lt_of_le hKpos hK
      have : 0 < (n : ℝ) * K / N := by positivity
      linarith
    rw [hypergeometricMeasure_eq_dirac_zero_of_mul_eq_zero hK hn hKN0]
    have hnot : (0 : ℕ) ∉ {j : ℕ | (n : ℝ) * K / N + s ≤ (j : ℝ)} := by
      simp only [Set.mem_ofPred_eq, Nat.cast_zero, ← hμ0, zero_add]
      linarith
    rw [Measure.real, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · have hμ_eq : (n : ℝ) * K / N = (K : ℝ) * n / N := by ring
    let μ : ℝ := (K : ℝ) * n / N
    have hμ_pos' : 0 < μ := by dsimp [μ]; linarith
    have hμ_ne : μ ≠ 0 := hμ_pos'.ne'
    let δ : ℝ := s / μ
    have hδ : 0 ≤ δ := div_nonneg hs_pos.le hμ_pos'.le
    have hset : {j : ℕ | (n : ℝ) * K / N + s ≤ (j : ℝ)} =
        {j : ℕ | (1 + δ) * ((K : ℝ) * n / N) ≤ (j : ℝ)} := by
      ext j
      simp only [Set.mem_ofPred_eq, hμ_eq]
      change μ + s ≤ (j : ℝ) ↔ (1 + s / μ) * μ ≤ (j : ℝ)
      have h1 : (1 + s / μ) * μ = μ + s := by field_simp
      rw [h1]
    have hexp : -((K : ℝ) * n / N) * δ ^ 2 / (2 + 2 * δ / 3) =
        -s ^ 2 / (2 * ((n : ℝ) * K / N) + 2 * s / 3) := by
      rw [hμ_eq]
      change -μ * (s / μ) ^ 2 / (2 + 2 * (s / μ) / 3) = -s ^ 2 / (2 * μ + 2 * s / 3)
      field_simp
    rw [hset, ← hexp]
    exact hypergeometricMeasure_real_ge_one_add_mul_le_exp_bernstein hK hn hδ

/-- Repaired upper-tail Chernoff bound for `hypergeometricMeasure N K n` with mean $\mu = nK / N$:
for all $K \le N$, $n \le N$, and $s \ge 0$,
$\mathbb{P}(X > \mu + s) \le \exp\bigl(-s^2 / (2\mu + 2s/3)\bigr)$. -/
theorem thm_chernoff_upper {N K n : ℕ} {s : ℝ} (hK : K ≤ N) (hn : n ≤ N) (hs : 0 ≤ s) :
    (hypergeometricMeasure N K n).real {j : ℕ | (n : ℝ) * K / N + s < (j : ℝ)} ≤
      Real.exp (-s ^ 2 / (2 * ((n : ℝ) * K / N) + 2 * s / 3)) := by
  have _ := isProbabilityMeasure_hypergeometricMeasure hK hn
  have hsub : {j : ℕ | (n : ℝ) * K / N + s < (j : ℝ)} ⊆
      {j : ℕ | (n : ℝ) * K / N + s ≤ (j : ℝ)} := by
    intro _ hj
    rw [Set.mem_ofPred_eq] at hj ⊢
    exact le_of_lt hj
  exact (measureReal_mono hsub).trans (thm_chernoff_upper_ge hK hn hs)

/-- Lower-tail Chernoff bound (weak inequality form) for `hypergeometricMeasure N K n` with mean
$\mu = nK / N$: for all $K \le N$, $n \le N$, and $0 \le s \le \mu$,
$\mathbb{P}(X \le \mu - s) \le \exp\bigl(-s^2 / (2\mu)\bigr)$. -/
theorem thm_chernoff_lower_le {N K n : ℕ} {s : ℝ} (hK : K ≤ N) (hn : n ≤ N) (hs : 0 ≤ s)
    (hsμ : s ≤ (n : ℝ) * K / N) :
    (hypergeometricMeasure N K n).real {j : ℕ | (j : ℝ) ≤ (n : ℝ) * K / N - s} ≤
      Real.exp (-s ^ 2 / (2 * ((n : ℝ) * K / N))) := by
  have _ := isProbabilityMeasure_hypergeometricMeasure hK hn
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  have hμ_eq : (n : ℝ) * K / N = (K : ℝ) * n / N := by ring
  have hϑ : (K : ℝ) * n / N - s ≤ (K : ℝ) * n / N := by linarith
  have h := hypergeometricMeasure_real_le_le_exp hK hn hϑ
  have hexp : -((K : ℝ) * n / N - ((K : ℝ) * n / N - s)) ^ 2 / (2 * ((K : ℝ) * n / N)) =
      -s ^ 2 / (2 * ((n : ℝ) * K / N)) := by
    rw [hμ_eq]
    ring
  simpa [hμ_eq, hexp] using h

/-- Lower-tail Chernoff bound for `hypergeometricMeasure N K n` with mean $\mu = nK / N$: for all
$K \le N$, $n \le N$, and $0 \le s \le \mu$,
$\mathbb{P}(X < \mu - s) \le \exp\bigl(-s^2 / (2\mu)\bigr)$. -/
theorem thm_chernoff_lower {N K n : ℕ} {s : ℝ} (hK : K ≤ N) (hn : n ≤ N) (hs : 0 ≤ s)
    (hsμ : s ≤ (n : ℝ) * K / N) :
    (hypergeometricMeasure N K n).real {j : ℕ | (j : ℝ) < (n : ℝ) * K / N - s} ≤
      Real.exp (-s ^ 2 / (2 * ((n : ℝ) * K / N))) := by
  have _ := isProbabilityMeasure_hypergeometricMeasure hK hn
  have hsub : {j : ℕ | (j : ℝ) < (n : ℝ) * K / N - s} ⊆
      {j : ℕ | (j : ℝ) ≤ (n : ℝ) * K / N - s} := by
    intro _ hj
    rw [Set.mem_ofPred_eq] at hj ⊢
    exact le_of_lt hj
  exact (measureReal_mono hsub).trans (thm_chernoff_lower_le hK hn hs hsμ)

private lemma pow_sub_le_factorial_mul_choose {a j : ℕ} (hja : j ≤ a) :
    (a + 1 - j) ^ j ≤ j.factorial * a.choose j := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  induction j with
  | zero => simp
  | succ i ih =>
    have hia : i ≤ a := Nat.le_of_succ_le hja
    rw [Nat.descFactorial_succ, pow_succ']
    have h1 : a + 1 - (i + 1) ≤ a - i := by omega
    have h2 : (a + 1 - (i + 1)) ^ i ≤ (a + 1 - i) ^ i :=
      Nat.pow_le_pow_left (by omega) i
    exact Nat.mul_le_mul h1 (h2.trans (ih hia))

private lemma factorial_mul_choose_le_pow (a j : ℕ) :
    j.factorial * a.choose j ≤ a ^ j := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow a j

private lemma pow_div_le_choose_div_choose {a b m : ℕ} (hma : m ≤ a) (hab : a ≤ b) :
    ((a - m : ℝ) / (b - m : ℝ)) ^ m ≤ (a.choose m : ℝ) / (b.choose m : ℝ) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  rcases eq_or_lt_of_le hma with rfl | hm_lt
  · rw [sub_self, zero_div, zero_pow hm0]
    positivity
  have hbm_pos : 0 < (b - m : ℝ) := by
    have : m < b := lt_of_lt_of_le hm_lt hab
    exact sub_pos.mpr (by exact_mod_cast this)
  have ham_nonneg : 0 ≤ (a - m : ℝ) := sub_nonneg.mpr (by exact_mod_cast hma)
  suffices hprod : ((a - m : ℝ) ^ m) * (b.choose m : ℝ) ≤ (a.choose m : ℝ) * ((b - m : ℝ) ^ m) by
    rw [div_pow, div_le_div_iff₀ (pow_pos hbm_pos m)
      (by exact_mod_cast Nat.choose_pos (hma.trans hab))]
    exact hprod
  have hrec : ∀ k : ℕ, k ≤ m →
      ((a - m : ℝ) ^ k) * (b.choose k : ℝ) ≤ (a.choose k : ℝ) * ((b - m : ℝ) ^ k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ r ihr =>
      have hrm : r ≤ m := Nat.le_of_succ_le hk
      have hstep_nat1 := Nat.choose_succ_right_eq a r
      have hstep_nat2 := Nat.choose_succ_right_eq b r
      have hpos_r1 : (0 : ℝ) < r + 1 := by positivity
      suffices hmul : ((a - m : ℝ) ^ (r + 1)) * ((b.choose (r + 1) : ℝ) * (r + 1)) ≤
          ((a.choose (r + 1) : ℝ) * (r + 1)) * ((b - m : ℝ) ^ (r + 1)) by
        exact le_of_mul_le_mul_right (by simpa [mul_assoc, mul_left_comm, mul_comm] using hmul)
          hpos_r1
      have hc1 : (a.choose (r + 1) : ℝ) * (r + 1) = (a.choose r : ℝ) * (a - r : ℝ) := by
        have hra : r ≤ a := hrm.trans hma
        have : ((a.choose (r + 1) * (r + 1) : ℕ) : ℝ) = ((a.choose r * (a - r) : ℕ) : ℝ) :=
          congrArg Nat.cast hstep_nat1
        simpa [Nat.cast_sub hra] using this
      have hc2 : (b.choose (r + 1) : ℝ) * (r + 1) = (b.choose r : ℝ) * (b - r : ℝ) := by
        have hrb : r ≤ b := hrm.trans (hma.trans hab)
        have : ((b.choose (r + 1) * (r + 1) : ℕ) : ℝ) = ((b.choose r * (b - r) : ℕ) : ℝ) :=
          congrArg Nat.cast hstep_nat2
        simpa [Nat.cast_sub hrb] using this
      rw [hc1, hc2, pow_succ, pow_succ]
      have hcross : (a - m : ℝ) * (b - r : ℝ) ≤ (a - r : ℝ) * (b - m : ℝ) := by
        have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
        have hrmR : (r : ℝ) ≤ m := by exact_mod_cast hrm
        nlinarith
      have hbr_nonneg : 0 ≤ (b - r : ℝ) :=
        sub_nonneg.mpr (by exact_mod_cast hrm.trans (hma.trans hab))
      have h1 : ((a - m : ℝ) ^ r * (b.choose r : ℝ)) * ((a - m : ℝ) * (b - r : ℝ)) ≤
          ((a.choose r : ℝ) * (b - m : ℝ) ^ r) * ((a - r : ℝ) * (b - m : ℝ)) :=
        mul_le_mul (ihr hrm) hcross (mul_nonneg ham_nonneg hbr_nonneg)
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hbm_pos.le r))
      linarith
  exact hrec m le_rfl

private lemma exp_neg_div_le_one_sub {u : ℝ} (hu1 : u < 1) :
    Real.exp (-u / (1 - u)) ≤ 1 - u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hexp : 1 / (1 - u) ≤ Real.exp (u / (1 - u)) := by
    have hadd : u / (1 - u) + 1 = 1 / (1 - u) := by field_simp; ring
    rw [← hadd]
    exact Real.add_one_le_exp (u / (1 - u))
  rw [show -u / (1 - u) = -(u / (1 - u)) by ring, Real.exp_neg]
  exact inv_le_of_inv_le₀ h1u (by simpa using hexp)

private lemma eight_div_three_le_exp_one : (8 / 3 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 4
  have hsum : (∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / i.factorial) = 8 / 3 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

private lemma exp_le_choose_div_choose {a b m : ℕ} (hma : m < a) (hab : a ≤ b) :
    Real.exp (-((m : ℝ) * (((b - a : ℕ) : ℝ) / ((b - m : ℕ) : ℝ)) /
      (1 - ((b - a : ℕ) : ℝ) / ((b - m : ℕ) : ℝ)))) ≤
      (a.choose m : ℝ) / (b.choose m : ℝ) := by
  have hmb : m < b := lt_of_lt_of_le hma hab
  have hbm_pos : 0 < ((b - m : ℕ) : ℝ) := by
    have : 0 < b - m := Nat.sub_pos_of_lt hmb
    exact_mod_cast this
  have ham_pos : 0 < ((a - m : ℕ) : ℝ) := by
    have : 0 < a - m := Nat.sub_pos_of_lt hma
    exact_mod_cast this
  let u : ℝ := ((b - a : ℕ) : ℝ) / ((b - m : ℕ) : ℝ)
  have hsum_nat : (b - a) + (a - m) = b - m := by omega
  have hsum : ((b - a : ℕ) : ℝ) + ((a - m : ℕ) : ℝ) = ((b - m : ℕ) : ℝ) :=
    by exact_mod_cast hsum_nat
  have h1u : 1 - u = (a - m : ℝ) / (b - m : ℝ) := by
    have ha_sub : ((a - m : ℕ) : ℝ) = (a - m : ℝ) := Nat.cast_sub hma.le
    have hb_sub : ((b - m : ℕ) : ℝ) = (b - m : ℝ) := Nat.cast_sub hmb.le
    dsimp [u]
    rw [← hb_sub, ← ha_sub]
    field_simp
    linarith [hsum]
  have hu1 : u < 1 := by
    have : 0 < 1 - u := by
      rw [h1u, ← Nat.cast_sub hma.le, ← Nat.cast_sub hmb.le]
      exact div_pos ham_pos hbm_pos
    linarith
  have hexp1 : Real.exp (-u / (1 - u)) ≤ (a - m : ℝ) / (b - m : ℝ) :=
    h1u ▸ exp_neg_div_le_one_sub hu1
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hexp1 m
  rw [← Real.exp_nat_mul] at hpow
  have hexp_eq : (m : ℝ) * (-u / (1 - u)) = -((m : ℝ) * u / (1 - u)) := by ring
  rw [hexp_eq] at hpow
  exact hpow.trans (pow_div_le_choose_div_choose hma.le hab)

private lemma hypergeometric_singleton_lower_bound {N K n j : ℕ}
    (hN : 0 < N) (hK : K ≤ N) (hn : n ≤ N) (hjK : j ≤ K) (hjn : j ≤ n)
    (hnj : n - j < N - K) :
    (((K + 1 - j : ℕ) : ℝ) ^ j * ((n + 1 - j : ℕ) : ℝ) ^ j /
      ((j.factorial : ℝ) * (N : ℝ) ^ j)) *
    Real.exp (-(((n - j : ℕ) : ℝ) * (((N - j - (N - K) : ℕ) : ℝ) / ((N - j - (n - j) : ℕ) : ℝ)) /
      (1 - ((N - j - (N - K) : ℕ) : ℝ) / ((N - j - (n - j) : ℕ) : ℝ)))) ≤
    (hypergeometricMeasure N K n).real {j} := by
  rw [hypergeometricMeasure_real_singleton hK j]
  simp only [hjn, ↓reduceIte]
  have hident_nat : N.choose n * n.choose j = N.choose j * (N - j).choose (n - j) :=
    Nat.choose_mul hjn
  let cKj : ℝ := K.choose j
  let cnj : ℝ := n.choose j
  let cNj : ℝ := N.choose j
  let cNn : ℝ := N.choose n
  let cNK : ℝ := (N - K).choose (n - j)
  let cNsub : ℝ := (N - j).choose (n - j)
  have hident : cNn * cnj = cNj * cNsub := by
    dsimp [cNn, cnj, cNj, cNsub]
    exact_mod_cast hident_nat
  have hcNn_pos : 0 < cNn := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hcnj_pos : 0 < cnj := Nat.cast_pos.mpr (Nat.choose_pos hjn)
  have hcNj_pos : 0 < cNj := Nat.cast_pos.mpr (Nat.choose_pos (hjn.trans hn))
  have hcNsub_pos : 0 < cNsub :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hn j))
  have hsplit : cKj * cNK / cNn = (cKj * cnj / cNj) * (cNK / cNsub) := by
    field_simp
    calc
      cKj * cNK * cNj * cNsub = (cKj * cNK) * (cNj * cNsub) := by ring
      _ = (cKj * cNK) * (cNn * cnj) := by rw [hident]
      _ = cKj * cNK * cNn * cnj := by ring
  change _ ≤ cKj * cNK / cNn
  rw [hsplit]
  have hfacA : ((K + 1 - j : ℕ) : ℝ) ^ j * ((n + 1 - j : ℕ) : ℝ) ^ j /
      ((j.factorial : ℝ) * (N : ℝ) ^ j) ≤ cKj * cnj / cNj := by
    have hk_le : ((K + 1 - j : ℕ) : ℝ) ^ j ≤ (j.factorial : ℝ) * cKj := by
      dsimp [cKj]; exact_mod_cast pow_sub_le_factorial_mul_choose hjK
    have hn_le : ((n + 1 - j : ℕ) : ℝ) ^ j ≤ (j.factorial : ℝ) * cnj := by
      dsimp [cnj]; exact_mod_cast pow_sub_le_factorial_mul_choose hjn
    have hN_le : (j.factorial : ℝ) * cNj ≤ (N : ℝ) ^ j := by
      dsimp [cNj]; exact_mod_cast factorial_mul_choose_le_pow N j
    have hfac_pos : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_div_iff₀ (by positivity) hcNj_pos]
    have hmul1 : ((K + 1 - j : ℕ) : ℝ) ^ j * ((n + 1 - j : ℕ) : ℝ) ^ j ≤
        ((j.factorial : ℝ) * cKj) * ((j.factorial : ℝ) * cnj) :=
      mul_le_mul hk_le hn_le (by positivity) (by positivity)
    have hmul2 : (((K + 1 - j : ℕ) : ℝ) ^ j * ((n + 1 - j : ℕ) : ℝ) ^ j) *
        ((j.factorial : ℝ) * cNj) ≤
        (((j.factorial : ℝ) * cKj) * ((j.factorial : ℝ) * cnj)) * (N : ℝ) ^ j :=
      mul_le_mul hmul1 hN_le (by positivity) (by positivity)
    have hcancel : (((j.factorial : ℝ) * cKj) * ((j.factorial : ℝ) * cnj)) * (N : ℝ) ^ j =
        (j.factorial : ℝ) * ((cKj * cnj) * ((j.factorial : ℝ) * (N : ℝ) ^ j)) := by ring
    have hcancelL : (((K + 1 - j : ℕ) : ℝ) ^ j * ((n + 1 - j : ℕ) : ℝ) ^ j) *
        ((j.factorial : ℝ) * cNj) =
        (j.factorial : ℝ) *
          ((((K + 1 - j : ℕ) : ℝ) ^ j * ((n + 1 - j : ℕ) : ℝ) ^ j) * cNj) := by ring
    rw [hcancel, hcancelL] at hmul2
    exact le_of_mul_le_mul_left hmul2 hfac_pos
  have hfacB : Real.exp (-(((n - j : ℕ) : ℝ) *
      (((N - j - (N - K) : ℕ) : ℝ) / ((N - j - (n - j) : ℕ) : ℝ)) /
      (1 - ((N - j - (N - K) : ℕ) : ℝ) / ((N - j - (n - j) : ℕ) : ℝ)))) ≤
      cNK / cNsub :=
    exp_le_choose_div_choose hnj (Nat.sub_le_sub_left hjK N)
  exact mul_le_mul hfacA hfacB (Real.exp_pos _).le (by positivity)

/-- Concrete counterexample to the literal upper-tail inequality
$\mathbb{P}(X > \mu + s) \le \exp(-s^2 / (2\mu + s/3))$ on `hypergeometricMeasure`: at
$N = 10^8$, $K = 20000$, $n = 10000$, $\mu = 2$, and $s = 159/10$, the literal upper bound is
strictly smaller than the true upper-tail probability. -/
theorem counterexample_thm_chernoff_literal_upper_explicit {N K n : ℕ} {s : ℝ}
    (hN_eq : N = 100000000) (hK_eq : K = 20000) (hn_eq : n = 10000) (hs_eq : s = 159 / 10) :
    Real.exp (-s ^ 2 / (2 * ((n : ℝ) * K / N) + s / 3)) <
      (hypergeometricMeasure N K n).real {j : ℕ | (n : ℝ) * K / N + s < (j : ℝ)} := by
  subst hN_eq hK_eq hn_eq hs_eq
  have hK : 20000 ≤ 100000000 := by norm_num
  have hn : 10000 ≤ 100000000 := by norm_num
  have h18_mem : ({18} : Set ℕ) ⊆
      {j : ℕ | (10000 : ℝ) * 20000 / 100000000 + 159 / 10 < (j : ℝ)} := by
    intro j hj
    rw [Set.mem_singleton_iff.mp hj]
    norm_num
  have hsub : (hypergeometricMeasure 100000000 20000 10000).real {18} ≤
      (hypergeometricMeasure 100000000 20000 10000).real
        {j : ℕ | (10000 : ℝ) * 20000 / 100000000 + 159 / 10 < (j : ℝ)} := by
    have _ := isProbabilityMeasure_hypergeometricMeasure hK hn
    exact measureReal_mono h18_mem
  refine lt_of_lt_of_le (lt_of_lt_of_le ?_
    (hypergeometric_singleton_lower_bound (N := 100000000) (K := 20000) (n := 10000) (j := 18)
      (by norm_num) hK hn (by norm_num) (by norm_num) (by norm_num))) hsub
  suffices hnet : Real.exp (-25 : ℝ) <
      (((20000 + 1 - 18 : ℕ) : ℝ) ^ 18 * ((10000 + 1 - 18 : ℕ) : ℝ) ^ 18 /
        (((18 : ℕ).factorial : ℝ) * ((100000000 : ℕ) : ℝ) ^ 18)) by
    have hexp_le :
        Real.exp (-(159 / 10 : ℝ) ^ 2 /
          (2 * ((10000 : ℝ) * 20000 / 100000000) + (159 / 10 : ℝ) / 3)) ≤
        Real.exp (-25 : ℝ) *
          Real.exp (-(((10000 - 18 : ℕ) : ℝ) *
            (((100000000 - 18 - (100000000 - 20000) : ℕ) : ℝ) /
              ((100000000 - 18 - (10000 - 18) : ℕ) : ℝ)) /
            (1 - ((100000000 - 18 - (100000000 - 20000) : ℕ) : ℝ) /
              ((100000000 - 18 - (10000 - 18) : ℕ) : ℝ)))) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      norm_num
    exact lt_of_le_of_lt hexp_le (mul_lt_mul_of_pos_right hnet (Real.exp_pos _))
  have hexp25 : Real.exp (-25 : ℝ) ≤ (3 / 8 : ℝ) ^ 25 := by
    have hinv : (Real.exp 1)⁻¹ ≤ 3 / 8 := by
      rw [inv_eq_one_div]
      exact (div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)).mpr
        (by linarith [eight_div_three_le_exp_one])
    have hp := pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_pos 1).le) hinv 25
    rw [inv_pow, ← Real.exp_nat_mul] at hp
    simpa [Real.exp_neg] using hp
  refine lt_of_le_of_lt hexp25 ?_
  norm_num [Nat.factorial]

/-- Existential refutation of the literal hypergeometric upper-tail inequality with denominator
$2\mu + s/3$ on valid hypergeometric parameters $0 < N$, $K \le N$, $n \le N$, and $0 \le s$. -/
theorem counterexample_thm_chernoff_literal_upper :
    ∃ (N K n : ℕ) (s : ℝ), 0 < N ∧ K ≤ N ∧ n ≤ N ∧ 0 ≤ s ∧
      Real.exp (-s ^ 2 / (2 * ((n : ℝ) * K / N) + s / 3)) <
        (hypergeometricMeasure N K n).real {j : ℕ | (n : ℝ) * K / N + s < (j : ℝ)} :=
  ⟨100000000, 20000, 10000, 159 / 10, by decide, by decide, by decide, by norm_num,
    counterexample_thm_chernoff_literal_upper_explicit rfl rfl rfl rfl⟩

/-! ### Auxiliary $(k, k-1)$-system $R$ -/

/-- Part-size parameter $m = n^{k + 3}$ of the auxiliary $(k, k-1)$-system $R$. -/
def auxM (k n : ℕ) : ℕ := n ^ (k + 3)

lemma auxM_def (k n : ℕ) : auxM k n = n ^ (k + 3) := by rfl

lemma auxM_pos {k n : ℕ} (hn : 1 ≤ n) : 0 < auxM k n :=
  Nat.pow_pos (by omega)

/-- True vertex count $N = mn + m^{k-1}\bigl(\binom{n-1}{k-1} + 1\bigr)$ of the auxiliary
$(k, k-1)$-system $R$, matching $|V_i| = m$ for $1 \le i \le n$ and $|V_J| = m^{k-1}$ for
$J \in \Omega_I$. -/
def auxN (k n : ℕ) : ℕ :=
  auxM k n * n + auxM k n ^ (k - 1) * ((n - 1).choose (k - 1) + 1)

lemma auxN_def (k n : ℕ) :
    auxN k n = auxM k n * n + auxM k n ^ (k - 1) * ((n - 1).choose (k - 1) + 1) := by rfl

/-- Literally displayed vertex count $mn + m^k\bigl(\binom{n-1}{k-1} + 1\bigr)$ with exponent $k$
in place of $k - 1$. -/
def auxPaperN (k n : ℕ) : ℕ :=
  auxM k n * n + auxM k n ^ k * ((n - 1).choose (k - 1) + 1)

lemma auxPaperN_def (k n : ℕ) :
    auxPaperN k n = auxM k n * n + auxM k n ^ k * ((n - 1).choose (k - 1) + 1) := by rfl

/-- For all $k \ge 3$ and $n \ge 3$, the true vertex count `auxN k n` is strictly smaller than the
displayed formula `auxPaperN k n`. -/
theorem counterexample_aux_exponent_mismatch {k n : ℕ} (hk : 3 ≤ k) (hn : 3 ≤ n) :
    auxN k n < auxPaperN k n := by
  rw [auxN_def, auxPaperN_def]
  have hm1 : 1 < auxM k n := by
    rw [auxM_def]
    exact Nat.one_lt_pow (by omega) (by omega)
  have hpow : auxM k n ^ (k - 1) < auxM k n ^ k :=
    (Nat.pow_lt_pow_iff_right hm1).mpr (by omega)
  have hmul : auxM k n ^ (k - 1) * ((n - 1).choose (k - 1) + 1) <
      auxM k n ^ k * ((n - 1).choose (k - 1) + 1) :=
    Nat.mul_lt_mul_of_pos_right hpow (by omega)
  omega

/-- Vertex carrier $V(R) = \bigl(\bigsqcup_{J \in \Omega_I} \prod_{j \in J} [m]\bigr) \sqcup
\bigl(\{1, \ldots, n\} \times [m]\bigr)$ of the auxiliary $(k, k-1)$-system $R$. -/
abbrev AuxVertex (k n : ℕ) (I : Finset ℕ) : Type :=
  (Σ J : omegaSet k n I, (J.1 → Fin (auxM k n))) ⊕
    (↥(Finset.Icc 1 n) × Fin (auxM k n))

/-- Part $V_J \subseteq V(R)$ indexed by $J \in \Omega_I$, consisting of all vertices
`Sum.inl ⟨J, z⟩` for $z \in \prod_{j \in J} [m]$. -/
def auxVertPartJ {k n : ℕ} {I : Finset ℕ} (J : omegaSet k n I) : Finset (AuxVertex k n I) :=
  Finset.univ.map ⟨fun z : (J.1 → Fin (auxM k n)) ↦ Sum.inl ⟨J, z⟩,
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2⟩

/-- Part $V_i \subseteq V(R)$ indexed by $i \in \{1, \ldots, n\}$, consisting of all vertices
`Sum.inr (i, c)` for $c \in [m]$. -/
def auxVertPartBase {k n : ℕ} {I : Finset ℕ} (i : ↥(Finset.Icc 1 n)) :
    Finset (AuxVertex k n I) :=
  Finset.univ.map ⟨fun c : Fin (auxM k n) ↦ Sum.inr (i, c),
    fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩

@[simp]
lemma mem_auxVertPartJ_iff {k n : ℕ} {I : Finset ℕ} {J : omegaSet k n I}
    {v : AuxVertex k n I} :
    v ∈ auxVertPartJ J ↔ ∃ z : (J.1 → Fin (auxM k n)), v = Sum.inl ⟨J, z⟩ := by
  rw [auxVertPartJ, Finset.mem_map]
  exact ⟨fun ⟨z, _, h⟩ ↦ ⟨z, h.symm⟩, fun ⟨z, h⟩ ↦ ⟨z, Finset.mem_univ z, h.symm⟩⟩

@[simp]
lemma mem_auxVertPartBase_iff {k n : ℕ} {I : Finset ℕ} {i : ↥(Finset.Icc 1 n)}
    {v : AuxVertex k n I} :
    v ∈ auxVertPartBase (k := k) (I := I) i ↔ ∃ c : Fin (auxM k n), v = Sum.inr (i, c) := by
  rw [auxVertPartBase, Finset.mem_map]
  exact ⟨fun ⟨c, _, h⟩ ↦ ⟨c, h.symm⟩, fun ⟨c, h⟩ ↦ ⟨c, Finset.mem_univ c, h.symm⟩⟩

lemma card_auxVertPartJ {k n : ℕ} {I : Finset ℕ} (hIcard : #I = k - 1) (J : omegaSet k n I) :
    #(auxVertPartJ J) = auxM k n ^ (k - 1) := by
  rw [auxVertPartJ, Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, card_of_mem_omegaSet hIcard J.2]

@[simp]
lemma card_auxVertPartBase {k n : ℕ} {I : Finset ℕ} (i : ↥(Finset.Icc 1 n)) :
    #(auxVertPartBase (k := k) (I := I) i) = auxM k n := by
  rw [auxVertPartBase, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma disjoint_auxVertPartBase {k n : ℕ} {I : Finset ℕ}
    {i₁ i₂ : ↥(Finset.Icc 1 n)} (hne : i₁ ≠ i₂) :
    Disjoint (auxVertPartBase (k := k) (I := I) i₁) (auxVertPartBase (k := k) (I := I) i₂) := by
  rw [Finset.disjoint_left]
  rintro v hv₁ hv₂
  rcases mem_auxVertPartBase_iff.mp hv₁ with ⟨c₁, rfl⟩
  rcases mem_auxVertPartBase_iff.mp hv₂ with ⟨c₂, hEq⟩
  exact hne (Prod.mk.inj (Sum.inr.inj hEq)).1

lemma disjoint_auxVertPartJ {k n : ℕ} {I : Finset ℕ}
    {J₁ J₂ : omegaSet k n I} (hne : J₁ ≠ J₂) :
    Disjoint (auxVertPartJ J₁) (auxVertPartJ J₂) := by
  rw [Finset.disjoint_left]
  rintro v hv₁ hv₂
  rcases mem_auxVertPartJ_iff.mp hv₁ with ⟨z₁, rfl⟩
  rcases mem_auxVertPartJ_iff.mp hv₂ with ⟨z₂, hEq⟩
  exact hne (Sigma.mk.inj (Sum.inl.inj hEq)).1

lemma disjoint_auxVertPartJ_auxVertPartBase {k n : ℕ} {I : Finset ℕ}
    (J : omegaSet k n I) (i : ↥(Finset.Icc 1 n)) :
    Disjoint (auxVertPartJ J) (auxVertPartBase (k := k) (I := I) i) := by
  rw [Finset.disjoint_left]
  rintro v hv₁ hv₂
  rcases mem_auxVertPartJ_iff.mp hv₁ with ⟨z, rfl⟩
  rcases mem_auxVertPartBase_iff.mp hv₂ with ⟨c, hEq⟩
  cases hEq

/-- Exact vertex count `Fintype.card (AuxVertex k n I) = auxN k n` whenever $n \ge 1$,
$I \in [n]^{(k-1)}$, and $1 \in I$. -/
theorem card_auxVertex {k n : ℕ} {I : Finset ℕ} (hn : 1 ≤ n)
    (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)) (h1 : 1 ∈ I) :
    Fintype.card (AuxVertex k n I) = auxN k n := by
  obtain ⟨_, hIcard⟩ := Finset.mem_powersetCard.mp hI
  have hL : Fintype.card (Σ J : omegaSet k n I, (J.1 → Fin (auxM k n))) =
      auxM k n ^ (k - 1) * ((n - 1).choose (k - 1) + 1) := by
    rw [Fintype.card_sigma]
    have hfun : ∀ J : omegaSet k n I,
        Fintype.card (J.1 → Fin (auxM k n)) = auxM k n ^ (k - 1) := by
      intro J
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, card_of_mem_omegaSet hIcard J.2]
    simp_rw [hfun]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_omegaSet hn h1, smul_eq_mul,
      Nat.mul_comm]
  rw [Fintype.card_sum, hL, Fintype.card_prod, Fintype.card_coe, Nat.card_Icc,
    Nat.add_sub_cancel, Fintype.card_fin, auxN_def]
  ring

/-- The $(k - 1)$-element base transversal $\{v_j : j \in J\} \subseteq \bigcup_{j \in J} V_j$
associated to $J \in \Omega_I$ and $z \in \prod_{j \in J} [m]$. -/
def auxBaseTransversal {k n : ℕ} {I : Finset ℕ} (hI : I ⊆ Finset.Icc 1 n)
    (J : omegaSet k n I) (z : J.1 → Fin (auxM k n)) : Finset (AuxVertex k n I) :=
  J.1.attach.map ⟨fun j ↦ Sum.inr (⟨j.1, subset_Icc_one_of_mem_omegaSet hI J.2 j.2⟩, z j),
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj (Prod.mk.inj (Sum.inr.inj h)).1)⟩

@[simp]
lemma mem_auxBaseTransversal_iff {k n : ℕ} {I : Finset ℕ} {hI : I ⊆ Finset.Icc 1 n}
    {J : omegaSet k n I} {z : J.1 → Fin (auxM k n)} {v : AuxVertex k n I} :
    v ∈ auxBaseTransversal hI J z ↔
      ∃ (j : ℕ) (hj : j ∈ J.1),
        v = Sum.inr (⟨j, subset_Icc_one_of_mem_omegaSet hI J.2 hj⟩, z ⟨j, hj⟩) := by
  rw [auxBaseTransversal, Finset.mem_map]
  exact ⟨fun ⟨j, _, h⟩ ↦ ⟨j.1, j.2, h.symm⟩,
    fun ⟨j, hj, h⟩ ↦ ⟨⟨j, hj⟩, Finset.mem_attach _ ⟨j, hj⟩, h.symm⟩⟩

lemma card_auxBaseTransversal {k n : ℕ} {I : Finset ℕ}
    (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1))
    (J : omegaSet k n I) (z : J.1 → Fin (auxM k n)) :
    #(auxBaseTransversal (Finset.mem_powersetCard.mp hI).1 J z) = k - 1 := by
  rw [auxBaseTransversal, Finset.card_map, Finset.card_attach,
    card_of_mem_omegaSet (Finset.mem_powersetCard.mp hI).2 J.2]

/-- The $k$-element hyperedge $\{v_z\} \cup \{v_j : j \in J\}$ of $R$ indexed by $J \in \Omega_I$
and $z \in \prod_{j \in J} [m]$. -/
def auxEdge {k n : ℕ} {I : Finset ℕ} (hI : I ⊆ Finset.Icc 1 n)
    (J : omegaSet k n I) (z : J.1 → Fin (auxM k n)) : Finset (AuxVertex k n I) :=
  insert (Sum.inl ⟨J, z⟩ : AuxVertex k n I) (auxBaseTransversal hI J z)

lemma auxEdge_def {k n : ℕ} {I : Finset ℕ} (hI : I ⊆ Finset.Icc 1 n)
    (J : omegaSet k n I) (z : J.1 → Fin (auxM k n)) :
    auxEdge hI J z = insert (Sum.inl ⟨J, z⟩ : AuxVertex k n I) (auxBaseTransversal hI J z) := by rfl

lemma inl_notMem_auxBaseTransversal {k n : ℕ} {I : Finset ℕ} (hI : I ⊆ Finset.Icc 1 n)
    (J : omegaSet k n I) (z : J.1 → Fin (auxM k n))
    (p : Σ J' : omegaSet k n I, (J'.1 → Fin (auxM k n))) :
    (Sum.inl p : AuxVertex k n I) ∉ auxBaseTransversal hI J z := by
  rw [mem_auxBaseTransversal_iff]
  rintro ⟨_, _, hEq⟩
  cases hEq

lemma card_auxEdge {k n : ℕ} {I : Finset ℕ} (hk : 1 ≤ k)
    (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1))
    (J : omegaSet k n I) (z : J.1 → Fin (auxM k n)) :
    #(auxEdge (Finset.mem_powersetCard.mp hI).1 J z) = k := by
  rw [auxEdge_def, Finset.card_insert_of_notMem (inl_notMem_auxBaseTransversal _ J z _),
    card_auxBaseTransversal hI J z]
  omega

lemma auxEdge_injective {k n : ℕ} {I : Finset ℕ} (hI : I ⊆ Finset.Icc 1 n) :
    Function.Injective (fun p : (Σ J : omegaSet k n I, (J.1 → Fin (auxM k n))) ↦
      auxEdge hI p.1 p.2) := by
  intro p₁ p₂ hEq
  change auxEdge hI p₁.1 p₁.2 = auxEdge hI p₂.1 p₂.2 at hEq
  have hmem : (Sum.inl p₁ : AuxVertex k n I) ∈ auxEdge hI p₂.1 p₂.2 := by
    rw [← hEq, auxEdge_def]
    exact Finset.mem_insert_self _ _
  rw [auxEdge_def, Finset.mem_insert] at hmem
  rcases hmem with hinl | hbase
  · exact Sum.inl.inj hinl
  · exact absurd hbase (inl_notMem_auxBaseTransversal hI p₂.1 p₂.2 p₁)

/-- The auxiliary $k$-uniform hypergraph $R$ on `AuxVertex k n I` whose hyperedges are
$\{v_z\} \cup \{v_j : j \in J\}$ for all $J \in \Omega_I$ and $z \in \prod_{j \in J} [m]$. -/
def auxHypergraph {k n : ℕ} {I : Finset ℕ} (hk : 1 ≤ k)
    (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)) :
    UniformHypergraph k (AuxVertex k n I) where
  edges := Finset.univ.map ⟨fun p : (Σ J : omegaSet k n I, (J.1 → Fin (auxM k n))) ↦
    auxEdge (Finset.mem_powersetCard.mp hI).1 p.1 p.2,
    auxEdge_injective (Finset.mem_powersetCard.mp hI).1⟩
  edge_card e he := by
    rcases Finset.mem_map.mp he with ⟨p, _, rfl⟩
    exact card_auxEdge hk hI p.1 p.2

@[simp]
lemma mem_auxHypergraph_edges_iff {k n : ℕ} {I : Finset ℕ} {hk : 1 ≤ k}
    {hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)} {e : Finset (AuxVertex k n I)} :
    e ∈ (auxHypergraph hk hI).edges ↔
      ∃ (J : omegaSet k n I) (z : J.1 → Fin (auxM k n)),
        auxEdge (Finset.mem_powersetCard.mp hI).1 J z = e := by
  simp [auxHypergraph]

/-- Exact hyperedge count $e(R) = m^{k-1}\bigl(\binom{n-1}{k-1} + 1\bigr)$ of `auxHypergraph`. -/
theorem card_edges_auxHypergraph {k n : ℕ} {I : Finset ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)) (h1 : 1 ∈ I) :
    #(auxHypergraph hk hI).edges = auxM k n ^ (k - 1) * ((n - 1).choose (k - 1) + 1) := by
  obtain ⟨_, hIcard⟩ := Finset.mem_powersetCard.mp hI
  rw [auxHypergraph, Finset.card_map, Finset.card_univ, Fintype.card_sigma]
  have hfun : ∀ J : omegaSet k n I,
      Fintype.card (J.1 → Fin (auxM k n)) = auxM k n ^ (k - 1) := by
    intro J
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, card_of_mem_omegaSet hIcard J.2]
  simp_rw [hfun]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_omegaSet hn h1, smul_eq_mul,
    Nat.mul_comm]

/-- On the constructed auxiliary hypergraph `auxHypergraph` for $k, n \ge 3$, both the vertex
cardinality `Fintype.card (AuxVertex k n I)` and the edge cardinality `#(auxHypergraph ...).edges`
are strictly smaller than their literal exponent-$k$ counterparts. -/
theorem card_auxVertex_and_edges_lt_auxPaperN {k n : ℕ} {I : Finset ℕ}
    (hk : 3 ≤ k) (hn : 3 ≤ n) (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)) (h1 : 1 ∈ I) :
    Fintype.card (AuxVertex k n I) < auxPaperN k n ∧
    #(auxHypergraph (by omega) hI).edges < auxM k n ^ k * ((n - 1).choose (k - 1) + 1) := by
  rw [card_auxVertex (by omega) hI h1, card_edges_auxHypergraph (by omega) (by omega) hI h1]
  refine ⟨counterexample_aux_exponent_mismatch hk hn, ?_⟩
  have hm1 : 1 < auxM k n := by
    rw [auxM_def]
    exact Nat.one_lt_pow (by omega) (by omega)
  exact Nat.mul_lt_mul_of_pos_right ((Nat.pow_lt_pow_iff_right hm1).mpr (by omega)) (by omega)

/-- The auxiliary hypergraph $R$ (`auxHypergraph`) is a partial Steiner $(k, k-1)$-system. -/
theorem isPartialSteinerSystem_auxHypergraph {k n : ℕ} {I : Finset ℕ} (hk : 1 ≤ k)
    (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)) :
    IsPartialSteinerSystem (k - 1) (auxHypergraph hk hI) := by
  obtain ⟨hIsub, hIcard⟩ := Finset.mem_powersetCard.mp hI
  rw [isPartialSteinerSystem_iff_card_inter_lt]
  intro e₁ he₁ e₂ he₂ hne
  rcases mem_auxHypergraph_edges_iff.mp he₁ with ⟨J₁, z₁, rfl⟩
  rcases mem_auxHypergraph_edges_iff.mp he₂ with ⟨J₂, z₂, rfl⟩
  have hpne : (⟨J₁, z₁⟩ : Σ J : omegaSet k n I, (J.1 → Fin (auxM k n))) ≠ ⟨J₂, z₂⟩ :=
    fun hEq ↦ hne (congrArg (fun p ↦ auxEdge hIsub p.1 p.2) hEq)
  let proj : AuxVertex k n I → ℕ := fun
    | Sum.inl _ => 0
    | Sum.inr (i, _) => i.1
  have hsubJ : (auxEdge hIsub J₁ z₁ ∩ auxEdge hIsub J₂ z₂).image proj ⊆ J₁.1 ∩ J₂.1 := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨v, hv, rfl⟩
    rcases Finset.mem_inter.mp hv with ⟨hv₁, hv₂⟩
    rw [auxEdge_def, Finset.mem_insert] at hv₁ hv₂
    rcases hv₁ with rfl | hb₁
    · rcases hv₂ with hEq | hb₂
      · exact absurd (Sum.inl.inj hEq) hpne
      · exact absurd hb₂ (inl_notMem_auxBaseTransversal hIsub J₂ z₂ _)
    · rcases mem_auxBaseTransversal_iff.mp hb₁ with ⟨j₁, hj₁, rfl⟩
      rcases hv₂ with hEq | hb₂
      · cases hEq
      · rcases mem_auxBaseTransversal_iff.mp hb₂ with ⟨j₂, hj₂, hEq2⟩
        have hjEq : j₁ = j₂ := Subtype.mk.inj (Prod.mk.inj (Sum.inr.inj hEq2)).1
        exact Finset.mem_inter.mpr ⟨hj₁, hjEq ▸ hj₂⟩
  have hinj :
      Set.InjOn proj ((auxEdge hIsub J₁ z₁ ∩ auxEdge hIsub J₂ z₂ : Finset _) :
        Set (AuxVertex k n I)) := by
    intro v₁ hv₁ v₂ hv₂ hEq
    rw [Finset.mem_coe, Finset.mem_inter] at hv₁ hv₂
    rcases hv₁ with ⟨hv₁a, hv₁b⟩
    rcases hv₂ with ⟨hv₂a, _⟩
    rw [auxEdge_def, Finset.mem_insert] at hv₁a hv₁b hv₂a
    rcases hv₁a with rfl | hb₁
    · rcases hv₁b with h12 | hb₁b
      · exact absurd (Sum.inl.inj h12) hpne
      · exact absurd hb₁b (inl_notMem_auxBaseTransversal hIsub J₂ z₂ _)
    · rcases hv₂a with rfl | hb₂
      · rcases mem_auxBaseTransversal_iff.mp hb₁ with ⟨j₁, hj₁, rfl⟩
        have hj1ge : 1 ≤ j₁ :=
          (Finset.mem_Icc.mp (subset_Icc_one_of_mem_omegaSet hIsub J₁.2 hj₁)).1
        dsimp [proj] at hEq
        omega
      · rcases mem_auxBaseTransversal_iff.mp hb₁ with ⟨j₁, hj₁, rfl⟩
        rcases mem_auxBaseTransversal_iff.mp hb₂ with ⟨j₂, hj₂, rfl⟩
        dsimp [proj] at hEq
        subst hEq
        rfl
  by_contra! hge
  have hcard_img : k - 1 ≤ #((auxEdge hIsub J₁ z₁ ∩ auxEdge hIsub J₂ z₂).image proj) := by
    rwa [Finset.card_image_of_injOn hinj]
  have hJ₁card : #J₁.1 = k - 1 := card_of_mem_omegaSet hIcard J₁.2
  have hJ₂card : #J₂.1 = k - 1 := card_of_mem_omegaSet hIcard J₂.2
  have hJ₁₂_eq : J₁.1 ∩ J₂.1 = J₁.1 :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by linarith [Finset.card_le_card hsubJ])
  have hJ_eq : J₁ = J₂ := Subtype.ext <|
    Finset.eq_of_subset_of_card_le (hJ₁₂_eq ▸ Finset.inter_subset_right) (by omega)
  subst hJ_eq
  have himg_eq : (auxEdge hIsub J₁ z₁ ∩ auxEdge hIsub J₁ z₂).image proj = J₁.1 :=
    Finset.eq_of_subset_of_card_le (hsubJ.trans Finset.inter_subset_left) (by omega)
  apply hpne
  congr 1
  funext j
  have hj_mem : j.1 ∈ (auxEdge hIsub J₁ z₁ ∩ auxEdge hIsub J₁ z₂).image proj := by
    rw [himg_eq]
    exact j.2
  rcases Finset.mem_image.mp hj_mem with ⟨v, hv, hvproj⟩
  rcases Finset.mem_inter.mp hv with ⟨hv₁, hv₂⟩
  rw [auxEdge_def, Finset.mem_insert] at hv₁ hv₂
  rcases hv₁ with rfl | hb₁
  · have hj1ge : 1 ≤ j.1 :=
      (Finset.mem_Icc.mp (subset_Icc_one_of_mem_omegaSet hIsub J₁.2 j.2)).1
    dsimp [proj] at hvproj
    omega
  · rcases mem_auxBaseTransversal_iff.mp hb₁ with ⟨j₁, hj₁, rfl⟩
    dsimp [proj] at hvproj
    rcases hv₂ with hEq | hb₂
    · cases hEq
    · rcases mem_auxBaseTransversal_iff.mp hb₂ with ⟨j₂, hj₂, hEq2⟩
      have hprod := Prod.mk.inj (Sum.inr.inj hEq2)
      have hj12 : j₁ = j₂ := Subtype.mk.inj hprod.1
      subst hj12
      subst hvproj
      exact hprod.2

/-- Unique transversal extension property $(\star)$ of `auxHypergraph`: for every $J \in \Omega_I$
and every transversal $z \in \prod_{j \in J} [m]$, there exists a unique vertex $v \in V(R)$
(which moreover belongs to $V_J$) extending `auxBaseTransversal _ J z` to an edge of $R$. -/
theorem existsUnique_auxVertex_mem_edges {k n : ℕ} {I : Finset ℕ} (hk : 1 ≤ k)
    (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1))
    (J : omegaSet k n I) (z : J.1 → Fin (auxM k n)) :
    ∃! v : AuxVertex k n I,
      v ∈ auxVertPartJ J ∧
      insert v (auxBaseTransversal (Finset.mem_powersetCard.mp hI).1 J z) ∈
        (auxHypergraph hk hI).edges := by
  let hIsub := (Finset.mem_powersetCard.mp hI).1
  refine ⟨(Sum.inl ⟨J, z⟩ : AuxVertex k n I), ⟨mem_auxVertPartJ_iff.mpr ⟨z, rfl⟩,
    mem_auxHypergraph_edges_iff.mpr ⟨J, z, rfl⟩⟩, ?_⟩
  rintro v ⟨_, hvEdge⟩
  have hSteiner := isPartialSteinerSystem_iff.mp (isPartialSteinerSystem_auxHypergraph hk hI)
  have hEqEdge := hSteiner (card_auxBaseTransversal hI J z) hvEdge (Finset.subset_insert _ _)
    (mem_auxHypergraph_edges_iff.mpr ⟨J, z, rfl⟩) (Finset.subset_insert _ _)
  have hv_mem : v ∈ insert (Sum.inl ⟨J, z⟩ : AuxVertex k n I)
      (auxBaseTransversal hIsub J z) := by
    rw [← auxEdge_def, ← hEqEdge]
    exact Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hv_mem with rfl | hv_base
  · rfl
  · exfalso
    have hcard1 : #(insert v (auxBaseTransversal hIsub J z)) = k :=
      (auxHypergraph hk hI).edge_card _ hvEdge
    rw [Finset.insert_eq_of_mem hv_base, card_auxBaseTransversal hI J z] at hcard1
    omega

/-! ### Ordered auxiliary hypergraphs, goodness predicates, and universal-goodness disproof -/

/-- Order-reversal maps every member of $\mathcal{G}_I^{(k)}(n)$ into
$\mathrm{rev}\,\mathcal{G}_I^{(k)}(n)$. -/
theorem rev_mem_revGFamily_of_mem_GFamily {k n : ℕ} {I : Finset ℕ}
    {G : OrderedHypergraph.{u} k} (hG : G ∈ GFamily.{u} k n I) :
    G.rev ∈ revGFamily.{u} k n I := by
  classical
  rcases mem_GFamily_iff.mp hG with ⟨x, xAux, hmono, hinjAux, hxI1, hxAux, huniv, hedges⟩
  let toRev2 : G.V ≃ G.rev.rev.V := (G.rev.revEquiv.trans G.revEquiv).symm
  rw [mem_revGFamily_iff, mem_GFamily_iff]
  refine ⟨fun i ↦ toRev2 (x i), fun J ↦ toRev2 (xAux J), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi1 hij hjn
    exact hmono hi1 hij hjn
  · intro J₁ hJ₁ J₂ hJ₂ hEq
    exact hinjAux hJ₁ hJ₂ (toRev2.injective hEq)
  · exact hxI1
  · intro J hJ
    exact hxAux hJ
  · ext v
    simp only [Finset.mem_univ, true_iff, Finset.mem_union, Finset.mem_image]
    have hv : toRev2.symm v ∈ (Finset.Icc 1 n).image x ∪ (omegaSet k n I).image xAux := by
      rw [← huniv]
      exact Finset.mem_univ _
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · left
      rcases Finset.mem_image.mp hv1 with ⟨i, hi, hxi⟩
      exact ⟨i, hi, by simpa [hxi] using toRev2.apply_symm_apply v⟩
    · right
      rcases Finset.mem_image.mp hv2 with ⟨J, hJ, hxJ⟩
      exact ⟨J, hJ, by simpa [hxJ] using toRev2.apply_symm_apply v⟩
  · ext e
    rw [OrderedHypergraph.mem_rev_edges_iff, OrderedHypergraph.mem_rev_edges_iff,
      Finset.map_map, hedges]
    have hmapEq :
        e.map (G.rev.revEquiv.toEmbedding.trans G.revEquiv.toEmbedding) =
          e.map toRev2.symm.toEmbedding := rfl
    rw [hmapEq]
    have himg : ∀ J : Finset ℕ,
        insert (toRev2 (xAux J)) (J.image (fun i ↦ toRev2 (x i))) =
          (insert (xAux J) (J.image x)).map toRev2.toEmbedding := by
      intro J
      rw [Finset.map_insert, Finset.map_eq_image, Finset.image_image]
      rfl
    have hrefl1 : toRev2.symm.toEmbedding.trans toRev2.toEmbedding = .refl _ := by
      ext v; exact toRev2.apply_symm_apply v
    have hrefl2 : toRev2.toEmbedding.trans toRev2.symm.toEmbedding = .refl _ := by
      ext v; exact toRev2.symm_apply_apply v
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨J, hJ, hEq⟩
      exact ⟨J, hJ, by rw [himg J, hEq, Finset.map_map, hrefl1, Finset.map_refl]⟩
    · rintro ⟨J, hJ, rfl⟩
      exact ⟨J, hJ, by rw [himg J, Finset.map_map, hrefl2, Finset.map_refl]⟩

@[expose] public section

/-- The ordered hypergraph $(R, <_\varphi)$ obtained by pulling back the standard linear order on
`Fin M` along an injection $\varphi : V(R) \hookrightarrow \mathrm{Fin}\,M$. -/
def orderedAuxHypergraphEmb {k n M : ℕ} {I : Finset ℕ} (hk : 1 ≤ k)
    (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1))
    (φ : AuxVertex k n I ↪ Fin M) : OrderedHypergraph.{0} k :=
  @OrderedHypergraph.mk k (AuxVertex k n I) _ (LinearOrder.lift' φ φ.injective)
    (auxHypergraph hk hI)

/-- The ordered hypergraph $(R, <_\psi)$ obtained from a bijection
$\psi : V(R) \simeq \mathrm{Fin}\,N$ via $x <_\psi y \iff \psi(x) < \psi(y)$. -/
def orderedAuxHypergraph {k n : ℕ} {I : Finset ℕ} (hk : 1 ≤ k)
    (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1))
    (ψ : AuxVertex k n I ≃ Fin (auxN k n)) : OrderedHypergraph.{0} k :=
  orderedAuxHypergraphEmb hk hI ψ.toEmbedding

end

lemma orderedAuxHypergraph_def {k n : ℕ} {I : Finset ℕ} (hk : 1 ≤ k)
    (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1))
    (ψ : AuxVertex k n I ≃ Fin (auxN k n)) :
    orderedAuxHypergraph hk hI ψ = orderedAuxHypergraphEmb hk hI ψ.toEmbedding := by rfl

/-- A bijection $\psi : V(R) \simeq \mathrm{Fin}\,N$ is *good* if $(R, <_\psi)$ contains some
member of $\mathcal{G}_I^{(k)}(n)$ as an ordered subhypergraph. -/
def IsGoodBijection {k n : ℕ} {I : Finset ℕ} (hk : 1 ≤ k)
    (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1))
    (ψ : AuxVertex k n I ≃ Fin (auxN k n)) : Prop :=
  ∃ G ∈ GFamily.{0} k n I, OrdEmbeds G (orderedAuxHypergraph hk hI ψ)

@[simp]
lemma isGoodBijection_iff {k n : ℕ} {I : Finset ℕ} {hk : 1 ≤ k}
    {hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)}
    {ψ : AuxVertex k n I ≃ Fin (auxN k n)} :
    IsGoodBijection hk hI ψ ↔
      ∃ G ∈ GFamily.{0} k n I, OrdEmbeds G (orderedAuxHypergraph hk hI ψ) := Iff.rfl

/-- Reversed-family counterpart of `IsGoodBijection`: $(R, <_\psi)$ contains some member of
$\mathrm{rev}\,\mathcal{G}_I^{(k)}(n)$ as an ordered subhypergraph. -/
def IsRevGoodBijection {k n : ℕ} {I : Finset ℕ} (hk : 1 ≤ k)
    (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1))
    (ψ : AuxVertex k n I ≃ Fin (auxN k n)) : Prop :=
  ∃ G ∈ revGFamily.{0} k n I, OrdEmbeds G (orderedAuxHypergraph hk hI ψ)

@[simp]
lemma isRevGoodBijection_iff {k n : ℕ} {I : Finset ℕ} {hk : 1 ≤ k}
    {hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)}
    {ψ : AuxVertex k n I ≃ Fin (auxN k n)} :
    IsRevGoodBijection hk hI ψ ↔
      ∃ G ∈ revGFamily.{0} k n I, OrdEmbeds G (orderedAuxHypergraph hk hI ψ) := Iff.rfl

/-- An injection $\varphi : V(R) \hookrightarrow \mathrm{Fin}\,M$ is *good* if $(R, <_\varphi)$
contains some member of $\mathcal{G}_I^{(k)}(n)$ as an ordered subhypergraph. -/
def IsGoodInjection {k n M : ℕ} {I : Finset ℕ} (hk : 1 ≤ k)
    (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1))
    (φ : AuxVertex k n I ↪ Fin M) : Prop :=
  ∃ G ∈ GFamily.{0} k n I, OrdEmbeds G (orderedAuxHypergraphEmb hk hI φ)

@[simp]
lemma isGoodInjection_iff {k n M : ℕ} {I : Finset ℕ} {hk : 1 ≤ k}
    {hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)}
    {φ : AuxVertex k n I ↪ Fin M} :
    IsGoodInjection hk hI φ ↔
      ∃ G ∈ GFamily.{0} k n I, OrdEmbeds G (orderedAuxHypergraphEmb hk hI φ) := Iff.rfl

/-- Reversed-family counterpart of `IsGoodInjection`: $(R, <_\varphi)$ contains some member of
$\mathrm{rev}\,\mathcal{G}_I^{(k)}(n)$ as an ordered subhypergraph. -/
def IsRevGoodInjection {k n M : ℕ} {I : Finset ℕ} (hk : 1 ≤ k)
    (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1))
    (φ : AuxVertex k n I ↪ Fin M) : Prop :=
  ∃ G ∈ revGFamily.{0} k n I, OrdEmbeds G (orderedAuxHypergraphEmb hk hI φ)

@[simp]
lemma isRevGoodInjection_iff {k n M : ℕ} {I : Finset ℕ} {hk : 1 ≤ k}
    {hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)}
    {φ : AuxVertex k n I ↪ Fin M} :
    IsRevGoodInjection hk hI φ ↔
      ∃ G ∈ revGFamily.{0} k n I, OrdEmbeds G (orderedAuxHypergraphEmb hk hI φ) := Iff.rfl

/-- Literal universal-quantifier goodness predicate requiring $(R, <_\psi)$ to contain *every*
member of $\mathcal{G}_I^{(k)}(n)$ simultaneously. -/
def IsForallGoodBijection {k n : ℕ} {I : Finset ℕ} (hk : 1 ≤ k)
    (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1))
    (ψ : AuxVertex k n I ≃ Fin (auxN k n)) : Prop :=
  ∀ G ∈ GFamily.{0} k n I, OrdEmbeds G (orderedAuxHypergraph hk hI ψ)

@[simp]
lemma isForallGoodBijection_iff {k n : ℕ} {I : Finset ℕ} {hk : 1 ≤ k}
    {hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)}
    {ψ : AuxVertex k n I ≃ Fin (auxN k n)} :
    IsForallGoodBijection hk hI ψ ↔
      ∀ G ∈ GFamily.{0} k n I, OrdEmbeds G (orderedAuxHypergraph hk hI ψ) := Iff.rfl

private def permMemberBase (n q i : ℕ) : Fin (1 + q + n) :=
  if hi : 1 ≤ i ∧ i ≤ n then ⟨1 + q + (i - 1), by omega⟩ else ⟨0, by omega⟩

private lemma val_permMemberBase_of_mem {n q i : ℕ} (hi : 1 ≤ i ∧ i ≤ n) :
    (permMemberBase n q i).val = 1 + q + (i - 1) := by
  simp [permMemberBase, hi]

private def permMemberAux {n q : ℕ} (σ : ((Finset.Icc 2 n).powersetCard 2) ≃ Fin q)
    (J : Finset ℕ) : Fin (1 + q + n) :=
  if hJ : J ∈ (Finset.Icc 2 n).powersetCard 2 then
    ⟨1 + (σ ⟨J, hJ⟩).val, by have := (σ ⟨J, hJ⟩).isLt; omega⟩
  else ⟨0, by omega⟩

private lemma val_permMemberAux_of_mem {n q : ℕ} (σ : ((Finset.Icc 2 n).powersetCard 2) ≃ Fin q)
    {J : Finset ℕ} (hJ : J ∈ (Finset.Icc 2 n).powersetCard 2) :
    (permMemberAux (n := n) σ J).val = 1 + (σ ⟨J, hJ⟩).val := by
  simp [permMemberAux, hJ]

private lemma val_permMemberAux_of_notMem {n q : ℕ}
    (σ : ((Finset.Icc 2 n).powersetCard 2) ≃ Fin q)
    {J : Finset ℕ} (hJ : J ∉ (Finset.Icc 2 n).powersetCard 2) :
    (permMemberAux (n := n) σ J).val = 0 := by
  simp [permMemberAux, hJ]

private lemma val_permMemberAux_lt {n q : ℕ} (σ : ((Finset.Icc 2 n).powersetCard 2) ≃ Fin q)
    (J : Finset ℕ) : (permMemberAux (n := n) σ J).val < 1 + q := by
  by_cases hJ : J ∈ (Finset.Icc 2 n).powersetCard 2
  · rw [val_permMemberAux_of_mem σ hJ]
    have := (σ ⟨J, hJ⟩).isLt
    omega
  · rw [val_permMemberAux_of_notMem σ hJ]
    omega

lemma one_two_mem_powersetCard {n : ℕ} (hn : 2 ≤ n) :
    ({1, 2} : Finset ℕ) ∈ (Finset.Icc 1 n).powersetCard 2 := by
  rw [Finset.mem_powersetCard]
  refine ⟨?_, Finset.card_pair (by decide)⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma permMember_edge_card {n q : ℕ} (hn : 2 ≤ n)
    (σ : ((Finset.Icc 2 n).powersetCard 2) ≃ Fin q)
    (J : Finset ℕ) (hJ : J ∈ omegaSet 3 n ({1, 2} : Finset ℕ)) :
    #(insert (permMemberAux (n := n) σ J) (J.image (permMemberBase n q))) = 3 := by
  have hIsub := (Finset.mem_powersetCard.mp (one_two_mem_powersetCard hn)).1
  have hJsub := subset_Icc_one_of_mem_omegaSet hIsub hJ
  have hJcard : #J = 2 := card_of_mem_omegaSet (Finset.card_pair (by decide)) hJ
  have haux_lt := val_permMemberAux_lt (n := n) σ J
  have hnot : permMemberAux (n := n) σ J ∉ J.image (permMemberBase n q) := by
    rw [Finset.mem_image]
    rintro ⟨j, hj, hjEq⟩
    have hjIcc := Finset.mem_Icc.mp (hJsub hj)
    have hval := val_permMemberBase_of_mem (q := q) hjIcc
    have : (permMemberBase n q j).val = (permMemberAux (n := n) σ J).val := congrArg Fin.val hjEq
    omega
  have hinj : Set.InjOn (permMemberBase n q) (J : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ hEq
    have h1 := Finset.mem_Icc.mp (hJsub hj₁)
    have h2 := Finset.mem_Icc.mp (hJsub hj₂)
    have hv1 := val_permMemberBase_of_mem (q := q) h1
    have hv2 := val_permMemberBase_of_mem (q := q) h2
    have hveq : (permMemberBase n q j₁).val = (permMemberBase n q j₂).val := congrArg Fin.val hEq
    omega
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj, hJcard]

private abbrev permGFamilyMember {n q : ℕ} (hn : 2 ≤ n)
    (σ : ((Finset.Icc 2 n).powersetCard 2) ≃ Fin q) :
    OrderedHypergraph.{0} 3 where
  V := Fin (1 + q + n)
  toUniformHypergraph :=
    { edges := (omegaSet 3 n ({1, 2} : Finset ℕ)).image
        (fun J ↦ insert (permMemberAux (n := n) σ J) (J.image (permMemberBase n q)))
      edge_card := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨J, hJ, rfl⟩
        exact permMember_edge_card hn σ J hJ }

private lemma permGFamilyMember_mem_GFamily {n q : ℕ} (hn : 2 ≤ n)
    (σ : ((Finset.Icc 2 n).powersetCard 2) ≃ Fin q) :
    permGFamilyMember hn σ ∈ GFamily.{0} 3 n ({1, 2} : Finset ℕ) := by
  classical
  have h1mem : (1 : ℕ) ∈ ({1, 2} : Finset ℕ) := Finset.mem_insert_self 1 {2}
  have hInot : ({1, 2} : Finset ℕ) ∉ (Finset.Icc 2 n).powersetCard 2 :=
    notMem_powersetCard_Icc_two_of_one_mem (k := 3) h1mem
  rw [mem_GFamily_iff]
  refine ⟨permMemberBase n q, permMemberAux (n := n) σ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi1 hij hjn
    rw [Fin.lt_def, val_permMemberBase_of_mem ⟨hi1, by omega⟩,
      val_permMemberBase_of_mem ⟨by omega, hjn⟩]
    omega
  · intro J₁ hJ₁ J₂ hJ₂ hEq
    rw [Finset.mem_coe, mem_omegaSet_iff] at hJ₁ hJ₂
    rcases hJ₁ with rfl | hJ₁P
    · rcases hJ₂ with rfl | hJ₂P
      · rfl
      · exfalso
        have hv := congrArg Fin.val hEq
        rw [val_permMemberAux_of_notMem σ hInot, val_permMemberAux_of_mem σ hJ₂P] at hv
        omega
    · rcases hJ₂ with rfl | hJ₂P
      · exfalso
        have hv := congrArg Fin.val hEq
        rw [val_permMemberAux_of_mem σ hJ₁P, val_permMemberAux_of_notMem σ hInot] at hv
        omega
      · have hv := congrArg Fin.val hEq
        rw [val_permMemberAux_of_mem σ hJ₁P, val_permMemberAux_of_mem σ hJ₂P] at hv
        have hσ : σ ⟨J₁, hJ₁P⟩ = σ ⟨J₂, hJ₂P⟩ := Fin.ext (by omega)
        exact congrArg Subtype.val (σ.injective hσ)
  · rw [Fin.lt_def, val_permMemberAux_of_notMem σ hInot,
      val_permMemberBase_of_mem ⟨le_rfl, by omega⟩]
    omega
  · intro J hJ
    refine ⟨?_, ?_⟩
    · rw [Fin.lt_def, val_permMemberAux_of_notMem σ hInot, val_permMemberAux_of_mem σ hJ]
      omega
    · rw [Fin.lt_def, val_permMemberAux_of_mem σ hJ,
        val_permMemberBase_of_mem ⟨le_rfl, by omega⟩]
      have := (σ ⟨J, hJ⟩).isLt
      omega
  · ext v
    simp only [Finset.mem_univ, true_iff, Finset.mem_union, Finset.mem_image]
    by_cases hv0 : v.val = 0
    · right
      refine ⟨{1, 2}, self_mem_omegaSet 3 n {1, 2}, Fin.ext ?_⟩
      rw [val_permMemberAux_of_notMem σ hInot, hv0]
    · by_cases hv1 : v.val < 1 + q
      · right
        let r : Fin q := ⟨v.val - 1, by omega⟩
        let Jsub := σ.symm r
        refine ⟨Jsub.1, mem_omegaSet_iff.mpr (Or.inr Jsub.2), Fin.ext ?_⟩
        rw [val_permMemberAux_of_mem σ Jsub.2]
        have hsr : σ ⟨Jsub.1, Jsub.2⟩ = r := σ.apply_symm_apply r
        rw [hsr]
        dsimp [r]
        omega
      · left
        have hvlt := v.isLt
        let i : ℕ := v.val - (1 + q) + 1
        have hi : 1 ≤ i ∧ i ≤ n := by dsimp [i]; omega
        refine ⟨i, Finset.mem_Icc.mpr hi, Fin.ext ?_⟩
        rw [val_permMemberBase_of_mem hi]
        dsimp [i]
        omega
  · ext e
    change e ∈ (omegaSet 3 n {1, 2}).image _ ↔ _
    simp only [Finset.mem_image]

private lemma factorial_le_pow_auxN_of_isForallGoodBijection {n q : ℕ} (hn : 2 ≤ n)
    (hq : Fintype.card ((Finset.Icc 2 n).powersetCard 2) = q)
    {hI : ({1, 2} : Finset ℕ) ∈ (Finset.Icc 1 n).powersetCard 2}
    {ψ : AuxVertex 3 n {1, 2} ≃ Fin (auxN 3 n)}
    (hgood : IsForallGoodBijection (by omega : 1 ≤ 3) hI ψ) :
    Nat.factorial q ≤ auxN 3 n ^ n := by
  have h1mem : (1 : ℕ) ∈ ({1, 2} : Finset ℕ) := Finset.mem_insert_self 1 {2}
  let P := (Finset.Icc 2 n).powersetCard 2
  let Rord := orderedAuxHypergraph (by omega : 1 ≤ 3) hI ψ
  have hexists : ∀ σ : P ≃ Fin q, ∃ f : Fin (1 + q + n) ↪o Rord.V,
      IsOrdEmbed (permGFamilyMember hn σ) Rord f :=
    fun σ ↦ ordEmbeds_iff.mp
      (isForallGoodBijection_iff.mp hgood (permGFamilyMember hn σ)
        (permGFamilyMember_mem_GFamily hn σ))
  choose fEmb hfEmb using hexists
  let baseTuple : (P ≃ Fin q) → (Fin n → AuxVertex 3 n {1, 2}) :=
    fun σ i ↦ fEmb σ (permMemberBase n q (i.val + 1))
  have hInj : Function.Injective baseTuple := by
    intro σ₁ σ₂ hEq
    have hbaseEq : ∀ j ∈ Finset.Icc 1 n,
        fEmb σ₁ (permMemberBase n q j) = fEmb σ₂ (permMemberBase n q j) := by
      intro j hj
      obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
      have hidx := congrFun hEq ⟨j - 1, by omega⟩
      dsimp [baseTuple] at hidx
      rwa [Nat.sub_add_cancel hj1] at hidx
    have hSteiner :=
      isPartialSteinerSystem_iff.mp (isPartialSteinerSystem_auxHypergraph (by omega : 1 ≤ 3) hI)
    have hauxEq : ∀ J : P,
        fEmb σ₁ (permMemberAux (n := n) σ₁ J.1) = fEmb σ₂ (permMemberAux (n := n) σ₂ J.1) := by
      intro J
      have hJsub2 : J.1 ⊆ Finset.Icc 2 n := (Finset.mem_powersetCard.mp J.2).1
      have hJsub1 : J.1 ⊆ Finset.Icc 1 n :=
        hJsub2.trans (Finset.Icc_subset_Icc_left (by omega))
      have hJcard : #J.1 = 2 := (Finset.mem_powersetCard.mp J.2).2
      have hJom : J.1 ∈ omegaSet 3 n {1, 2} := mem_omegaSet_iff.mpr (Or.inr J.2)
      let T : Finset Rord.V :=
        (J.1.image (permMemberBase n q)).map (fEmb σ₁).toEmbedding
      have hT_eq : (J.1.image (permMemberBase n q)).map (fEmb σ₂).toEmbedding = T := by
        ext v
        simp only [T, Finset.mem_map, Finset.mem_image, RelEmbedding.coe_toEmbedding]
        constructor
        · rintro ⟨u, ⟨j, hj, rfl⟩, rfl⟩
          exact ⟨permMemberBase n q j, ⟨j, hj, rfl⟩, hbaseEq j (hJsub1 hj)⟩
        · rintro ⟨u, ⟨j, hj, rfl⟩, rfl⟩
          exact ⟨permMemberBase n q j, ⟨j, hj, rfl⟩, (hbaseEq j (hJsub1 hj)).symm⟩
      have hTcard : #T = 2 := by
        dsimp [T]
        rw [Finset.card_map, Finset.card_image_of_injOn, hJcard]
        intro j₁ hj₁ j₂ hj₂ hbEq
        have h1 := Finset.mem_Icc.mp (hJsub1 hj₁)
        have h2 := Finset.mem_Icc.mp (hJsub1 hj₂)
        have hv1 := val_permMemberBase_of_mem (q := q) h1
        have hv2 := val_permMemberBase_of_mem (q := q) h2
        have hveq := congrArg Fin.val hbEq
        omega
      have he₁_mem : insert (permMemberAux (n := n) σ₁ J.1) (J.1.image (permMemberBase n q)) ∈
          (permGFamilyMember hn σ₁).edges :=
        Finset.mem_image.mpr ⟨J.1, hJom, rfl⟩
      have he₂_mem : insert (permMemberAux (n := n) σ₂ J.1) (J.1.image (permMemberBase n q)) ∈
          (permGFamilyMember hn σ₂).edges :=
        Finset.mem_image.mpr ⟨J.1, hJom, rfl⟩
      have hm₁ : insert (fEmb σ₁ (permMemberAux (n := n) σ₁ J.1)) T ∈
          (auxHypergraph (by omega : 1 ≤ 3) hI).edges := by
        have h := isOrdEmbed_iff.mp (hfEmb σ₁) he₁_mem
        rwa [Finset.map_insert] at h
      have hm₂ : insert (fEmb σ₂ (permMemberAux (n := n) σ₂ J.1)) T ∈
          (auxHypergraph (by omega : 1 ≤ 3) hI).edges := by
        have h := isOrdEmbed_iff.mp (hfEmb σ₂) he₂_mem
        rwa [Finset.map_insert, hT_eq] at h
      have hEqEdge := hSteiner hTcard hm₁ (Finset.subset_insert _ _)
        hm₂ (Finset.subset_insert _ _)
      have hnotT₁ : fEmb σ₁ (permMemberAux (n := n) σ₁ J.1) ∉ T := by
        simp only [T, Finset.mem_map, Finset.mem_image, RelEmbedding.coe_toEmbedding]
        rintro ⟨u, ⟨j, hj, rfl⟩, hfu⟩
        have huEq := (fEmb σ₁).injective hfu
        have hjIcc := Finset.mem_Icc.mp (hJsub1 hj)
        have hv1 := val_permMemberBase_of_mem (q := q) hjIcc
        have hv2 := val_permMemberAux_lt (n := n) σ₁ J.1
        have := congrArg Fin.val huEq
        omega
      have hmem2 : fEmb σ₁ (permMemberAux (n := n) σ₁ J.1) ∈
          insert (fEmb σ₂ (permMemberAux (n := n) σ₂ J.1)) T := by
        rw [← hEqEdge]
        exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hmem2 with hEqV | hmemT
      · exact hEqV
      · exact absurd hmemT hnotT₁
    let iso : Fin q ≃o Fin q :=
      { toEquiv := σ₁.symm.trans σ₂
        map_rel_iff' := by
          intro a b
          let J_a := σ₁.symm a
          let J_b := σ₁.symm b
          have ha : σ₁ J_a = a := σ₁.apply_symm_apply a
          have hb : σ₁ J_b = b := σ₁.apply_symm_apply b
          have hlt1 :
              permMemberAux (n := n) σ₁ J_a.1 ≤ permMemberAux (n := n) σ₁ J_b.1 ↔ a ≤ b := by
            rw [Fin.le_def, Fin.le_def, val_permMemberAux_of_mem σ₁ J_a.2,
              val_permMemberAux_of_mem σ₁ J_b.2]
            simp only [Subtype.eta, ha, hb]
            omega
          have hlt2 : permMemberAux (n := n) σ₂ J_a.1 ≤ permMemberAux (n := n) σ₂ J_b.1 ↔
              σ₂ J_a ≤ σ₂ J_b := by
            rw [Fin.le_def, Fin.le_def, val_permMemberAux_of_mem σ₂ J_a.2,
              val_permMemberAux_of_mem σ₂ J_b.2]
            simp only [Subtype.eta]
            omega
          change σ₂ J_a ≤ σ₂ J_b ↔ a ≤ b
          rw [← hlt2, ← (fEmb σ₂).le_iff_le,
            ← hauxEq J_a, ← hauxEq J_b, (fEmb σ₁).le_iff_le, hlt1] }
    have hiso : iso = OrderIso.refl (Fin q) := Subsingleton.elim _ _
    ext J : 1
    have happ := congrArg (fun e : Fin q ≃o Fin q ↦ e (σ₁ J)) hiso
    simpa [iso] using happ.symm
  have hcard_le : Fintype.card (P ≃ Fin q) ≤
      Fintype.card (Fin n → AuxVertex 3 n {1, 2}) :=
    Fintype.card_le_of_injective baseTuple hInj
  have hdom : Fintype.card (P ≃ Fin q) = Nat.factorial q := by
    let eP : P ≃ Fin q := Fintype.equivFinOfCardEq hq
    rw [Fintype.card_congr (Equiv.equivCongr eP (Equiv.refl (Fin q))),
      Fintype.card_perm, Fintype.card_fin]
  have hcod : Fintype.card (Fin n → AuxVertex 3 n {1, 2}) = auxN 3 n ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, card_auxVertex (by omega) hI h1mem]
  rwa [hdom, hcod] at hcard_le

private lemma pow_sub_le_factorial {m d : ℕ} (hd : d ≤ m) :
    (m - d + 1) ^ d ≤ m.factorial := by
  have hrec : ∀ r : ℕ, r.factorial = ∏ i ∈ Finset.range r, (i + 1) := by
    intro r
    induction r with
    | zero => simp
    | succ s ih =>
      rw [Nat.factorial_succ, ih, Finset.prod_range_succ, Nat.mul_comm]
  rw [hrec m]
  have hsub : Finset.Ico (m - d) m ⊆ Finset.range m := fun i hi ↦
    Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  calc
    (m - d + 1) ^ d = ∏ _i ∈ Finset.Ico (m - d) m, (m - d + 1) := by
      rw [Finset.prod_const, Nat.card_Ico, Nat.sub_sub_self hd]
    _ ≤ ∏ i ∈ Finset.Ico (m - d) m, (i + 1) :=
      Finset.prod_le_prod fun i hi ↦ by
        have := (Finset.mem_Ico.mp hi).1; omega
    _ ≤ ∏ i ∈ Finset.range m, (i + 1) :=
      Finset.prod_le_prod_of_subset_of_one_le hsub fun _ _ _ ↦ by omega

private lemma pow_mul_le_factorial {b e c m : ℕ} (hbm : b ≤ m - e * c + 1) (hec : e * c ≤ m) :
    (b ^ e) ^ c ≤ m.factorial := by
  rw [← Nat.pow_mul]
  exact (Nat.pow_le_pow_left hbm (e * c)).trans (pow_sub_le_factorial hec)

/-- At $k = 3$, $n = 50$, and $I = \{1, 2\}$, *no* bijection
$\psi : V(R) \simeq \mathrm{Fin}\,N$ satisfies `IsForallGoodBijection`: a single vertex ordering of
$R$ cannot contain all $1176!$ relative auxiliary-vertex orderings in $\mathcal{G}_I^{(3)}(50)$
simultaneously. -/
theorem counterexample_forall_good_bijection :
    let hI : ({1, 2} : Finset ℕ) ∈ (Finset.Icc 1 50).powersetCard 2 :=
      one_two_mem_powersetCard (by omega)
    ∀ ψ : AuxVertex 3 50 {1, 2} ≃ Fin (auxN 3 50),
      ¬ IsForallGoodBijection (by omega : 1 ≤ 3) hI ψ := by
  intro hI ψ hgood
  have hch : (49 : ℕ).choose 2 = 1176 := by
    rw [Nat.choose_two_right]
  have hPcard : Fintype.card ((Finset.Icc 2 50).powersetCard 2) = 1176 := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Nat.card_Icc]
    exact hch
  have hcard_le := factorial_le_pow_auxN_of_isForallGoodBijection (n := 50) (q := 1176)
    (by omega) hPcard hgood
  have haux_lt : auxN 3 50 < 588 ^ 11 := by
    rw [auxN_def, auxM_def]
    norm_num [hch]
  have hpow_lt : auxN 3 50 ^ 50 < (588 ^ 11) ^ 50 :=
    Nat.pow_lt_pow_left haux_lt (by omega)
  have hfac : (588 ^ 11) ^ 50 ≤ Nat.factorial 1176 :=
    pow_mul_le_factorial (b := 588) (e := 11) (c := 50) (m := 1176) (by omega) (by omega)
  exact absurd (hcard_le.trans_lt (hpow_lt.trans_le hfac)) (lt_irrefl _)

end Papers.arxiv_2603_06799
