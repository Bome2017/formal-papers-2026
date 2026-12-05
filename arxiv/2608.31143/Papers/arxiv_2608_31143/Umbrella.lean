module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Hong,
   "On the problem of assigning multiple interceptors over multiple aerial threats",
   arXiv:2608.31143 (v1), https://arxiv.org/abs/2608.31143v1.
   Original paper copyright (c) 2026 Liang Hong, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2608_31143.DeficitRegime
public import Papers.arxiv_2608_31143.Model
public import Papers.arxiv_2608_31143.SurplusRegime

/-!
# On the Problem of Assigning Multiple Interceptors Over Multiple Aerial Threats

Complete Lean 4 formalization of **Liang Hong**, *"On the problem of assigning multiple interceptors
over multiple aerial threats"*, `arXiv:2608.31143v1`
(`DefenseMultipleTargets_v1.0.tex`).

Every formalizable definition, equation, lemma, theorem, worked numerical example, and proof-step
transfer identity in the compiled preprint is proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `megatheorem` axioms and zero
open-conjecture hypotheses:

- **`Papers.arxiv_2608_31143.Model`** — Discrete probabilistic model of a single-salvo engagement
  assigning $m$ identical interceptors (each with independent hit probability $p$) across $n$
  identical aerial threats without feedback: unit-interval hit probability clamping and Bernoulli
  single-shot / product salvo laws (`Papers.arxiv_2608_31143.bernoulliHitPMF`,
  `salvoHitsPMF`), per-threat interceptor counts (`shotCounts`),
  round-robin balanced Strategy A (`Papers.arxiv_2608_31143.evenAssignment`,
  `evenSalvoPMF`) identified with `balancedFinTuple`, uniform random Strategy B
  (`Papers.arxiv_2608_31143.randomSalvoPMF`) bridged via pushforward to
  `TauCeti.Probability.multinomialMeasure`
  (`Papers.arxiv_2608_31143.map_shotCounts_randomSalvoPMF_eq_multinomialMeasure`), single-threat
  penetration indicators and marginal Bernoulli laws (`Papers.arxiv_2608_31143.threatMissedInd`,
  `Papers.arxiv_2608_31143.toReal_map_threatMissedInd_one`), joint salvo outcome distributions and
  Bochner expectations (`salvoOutcomePMF`, `expectedMissed`,
  `expectedMissedA`, `expectedMissedB`), derivation of the
  closed-form mean equations $\mathsf{E}[X_A] = (n - r)(1 - p)^k + r(1 - p)^{k + 1}$ and
  $\mathsf{E}[X_B] = n(1 - p / n)^m$, and the normalized efficiency difference
  $D = \mathsf{E}[X_B] / n - \mathsf{E}[X_A] / n$ (`Papers.arxiv_2608_31143.efficiencyGain`).
- **`Papers.arxiv_2608_31143.SurplusRegime`** — Section 2 preamble and Section 2.1
  ($m \ge n \ge 2$, $0 < p < 1$): non-strict and strict real-base Bernoulli inequalities
  (`bernoulli_inequality`, `strict_bernoulli_inequality`),
  Strategy A vs. Strategy B dominance $\mathsf{E}[X_A] \le \mathsf{E}[X_B]$ and strict inequality
  $\mathsf{E}[X_A] < \mathsf{E}[X_B]$ (`expectedMissedA_le_expectedMissedB_of_ge`,
  `expectedMissedA_lt_expectedMissedB_of_ge`), unit-interval enclosures for $D$,
  exact rational values and certified numerical bounds for Example 1 ($p = 0.8$, $n = 10$, $k = 2$,
  $r = 1$, $m = 21$), pigeonhole and one-shot transfer identities, global optimality of Strategy A
  across all deterministic and randomized salvo strategies
  (`Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissed_of_ge`,
  `isLeast_expectedMissed_of_ge`), and strict equality characterization showing
  that a strategy attains $\mathsf{E}[X_A]$ if and only if its support consists solely of balanced
  allocations (`Papers.arxiv_2608_31143.expectedMissed_eq_expectedMissedA_iff_of_ge`).
- **`Papers.arxiv_2608_31143.DeficitRegime`** — Section 2.2 ($2 \le m < n$, $0 < p < 1$):
  closed-form mean formulas $\mathsf{E}[X_A] = n - mp$ and $\mathsf{E}[X_B] = n(1 - p / n)^m$
  (`Papers.arxiv_2608_31143.expectedMissedA_and_expectedMissedB_eq_of_lt`), non-strict and strict
  comparison $\mathsf{E}[X_A] \le \mathsf{E}[X_B]$ and $\mathsf{E}[X_A] < \mathsf{E}[X_B]$
  (`Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissedB_of_lt`,
  `expectedMissedA_lt_expectedMissedB_of_lt`), exact rational values and certified
  error bounds for Example 2 ($p = 0.9$, $m = 18$, $n = 20$), global optimality of Strategy A across
  all randomized and deterministic salvo strategies
  (`Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissed_of_lt`,
  `Papers.arxiv_2608_31143.isLeast_expectedMissed_of_lt`), injective-allocation uniqueness
  (`expectedMissed_eq_expectedMissedA_iff_of_lt`), and the repaired $m$-threat
  arithmetic–geometric mean proof step alongside a standing-assumption-compliant witness for the
  unscaled product display (`Papers.arxiv_2608_31143.repaired_amgm_deficit_bound`,
  `Papers.arxiv_2608_31143.unscaled_product_equality_counterexample`).

All regime comparisons and global optimality theorems also unify seamlessly across $m \ge n$ and
$m < n$ whenever $m \ge 2$, $n \ge 2$, and $0 < p < 1$, formalized below in
`Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissedB`,
`Papers.arxiv_2608_31143.expectedMissedA_lt_expectedMissedB`,
`Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissed`, and
`Papers.arxiv_2608_31143.isLeast_expectedMissed`.

## Main declarations

- **Salvo model & mean equations**: `Papers.arxiv_2608_31143.bernoulliHitPMF`,
  `Papers.arxiv_2608_31143.salvoHitsPMF`, `Papers.arxiv_2608_31143.shotCounts`,
  `Papers.arxiv_2608_31143.evenAssignment`, `Papers.arxiv_2608_31143.evenSalvoPMF`,
  `Papers.arxiv_2608_31143.randomSalvoPMF`,
  `Papers.arxiv_2608_31143.map_shotCounts_randomSalvoPMF_eq_multinomialMeasure`,
  `Papers.arxiv_2608_31143.salvoOutcomePMF`, `Papers.arxiv_2608_31143.expectedMissed`,
  `Papers.arxiv_2608_31143.expectedMissedA`, `Papers.arxiv_2608_31143.expectedMissedB`,
  `expectedMissedA_eq_of_div_mod`, `expectedMissedB_eq`,
  `Papers.arxiv_2608_31143.efficiencyGain`.
- **Surplus regime ($m \ge n$)**: `Papers.arxiv_2608_31143.bernoulli_inequality`,
  `Papers.arxiv_2608_31143.strict_bernoulli_inequality`,
  `Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissedB_of_ge`,
  `Papers.arxiv_2608_31143.expectedMissedA_lt_expectedMissedB_of_ge`,
  `efficiencyGain_mem_Icc_of_ge`, `example1_numerical_bounds`,
  `Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissed_of_ge`,
  `Papers.arxiv_2608_31143.isLeast_expectedMissed_of_ge`,
  `Papers.arxiv_2608_31143.expectedMissed_eq_expectedMissedA_iff_of_ge`.
- **Deficit regime ($m < n$)**: `expectedMissedA_and_expectedMissedB_eq_of_lt`,
  `Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissedB_of_lt`,
  `Papers.arxiv_2608_31143.expectedMissedA_lt_expectedMissedB_of_lt`,
  `efficiencyGain_mem_Icc_of_lt`, `example2_numerical_bounds`,
  `Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissed_of_lt`,
  `Papers.arxiv_2608_31143.isLeast_expectedMissed_of_lt`,
  `Papers.arxiv_2608_31143.expectedMissed_eq_expectedMissedA_iff_of_lt`,
  `Papers.arxiv_2608_31143.repaired_amgm_deficit_bound`.
- **Unified full-range salvo theorems ($m \ge 2$, $n \ge 2$)**:
  `Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissedB`,
  `Papers.arxiv_2608_31143.expectedMissedA_lt_expectedMissedB`,
  `Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissed`,
  `Papers.arxiv_2608_31143.isLeast_expectedMissed`,
  `Papers.arxiv_2608_31143.expectedMissed_eq_expectedMissedA_iff`.

## Source correspondence

Source file: `DefenseMultipleTargets_v1.0.tex` (`arXiv:2608.31143v1`)

- Section 1, Equation `(1)` (`eq:mean`) and summary bullets (lines 122–150):
  `Papers.arxiv_2608_31143.Model` (`Papers.arxiv_2608_31143.expectedMissedA_eq_of_div_mod`,
  `Papers.arxiv_2608_31143.expectedMissedB_eq`), plus unified theorems
  `Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissedB`,
  `Papers.arxiv_2608_31143.expectedMissedA_lt_expectedMissedB`,
  `Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissed`,
  `Papers.arxiv_2608_31143.isLeast_expectedMissed`, and
  `Papers.arxiv_2608_31143.expectedMissed_eq_expectedMissedA_iff` in this umbrella.
- Section 2 preamble, Lemma 1 (Bernoulli's inequality, lines 160–169):
  `Papers.arxiv_2608_31143.SurplusRegime` (`Papers.arxiv_2608_31143.bernoulli_inequality`,
  `Papers.arxiv_2608_31143.strict_bernoulli_inequality`).
- Section 2.1, Theorem 2.1 (`thm:comparison`, lines 176–194):
  `Papers.arxiv_2608_31143.SurplusRegime`
  (`Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissedB_of_ge`,
  `Papers.arxiv_2608_31143.expectedMissedA_lt_expectedMissedB_of_ge`,
  `Papers.arxiv_2608_31143.one_le_expectedMissedB_div_expectedMissedA_of_ge`).
- Section 2.1, efficiency difference $D$ and Example 1 (`ex1`, lines 196–214):
  `Papers.arxiv_2608_31143.SurplusRegime` (`Papers.arxiv_2608_31143.efficiencyGain_mem_Icc_of_ge`,
  `Papers.arxiv_2608_31143.efficiencyGain_mem_Ioo_of_ge`,
  `Papers.arxiv_2608_31143.example1_expectedMissedA_div`,
  `Papers.arxiv_2608_31143.example1_expectedMissedB_div`,
  `Papers.arxiv_2608_31143.example1_numerical_bounds`).
- Section 2.1, Theorem 2.2 (`thm:optimal`, lines 217–257):
  `Papers.arxiv_2608_31143.SurplusRegime`
  (`Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissed_of_ge`,
  `Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissed_pure_of_ge`,
  `Papers.arxiv_2608_31143.isLeast_expectedMissed_of_ge`,
  `Papers.arxiv_2608_31143.expectedMissed_eq_expectedMissedA_iff_of_ge`).
- Section 2.2, Theorem 2.3 (`thm:mean2`, Equation `(2)` `eq:mean2`, lines 266–287):
  `Papers.arxiv_2608_31143.DeficitRegime`
  (`Papers.arxiv_2608_31143.expectedMissedA_and_expectedMissedB_eq_of_lt`,
  `expectedMissedA_eq_of_lt`, `expectedMissedB_eq_of_lt`).
- Section 2.2, Theorem 2.4 (comparison when $m < n$, lines 289–298):
  `Papers.arxiv_2608_31143.DeficitRegime`
  (`Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissedB_of_lt`,
  `Papers.arxiv_2608_31143.expectedMissedA_lt_expectedMissedB_of_lt`,
  `Papers.arxiv_2608_31143.efficiencyGain_mem_Icc_of_lt`).
- Section 2.2, Example 2 (`fig:ex2`, lines 300–312):
  `Papers.arxiv_2608_31143.DeficitRegime`
  (`Papers.arxiv_2608_31143.example2_expectedMissedA_div`,
  `Papers.arxiv_2608_31143.example2_expectedMissedB_div`,
  `Papers.arxiv_2608_31143.example2_numerical_bounds`).
- Section 2.2, Theorem 2.5 (`thm:optimal2`, lines 315–341):
  `Papers.arxiv_2608_31143.DeficitRegime`
  (`Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissed_of_lt`,
  `Papers.arxiv_2608_31143.expectedMissedA_le_expectedMissed_pure_of_lt`,
  `Papers.arxiv_2608_31143.isLeast_expectedMissed_of_lt`,
  `Papers.arxiv_2608_31143.expectedMissed_eq_expectedMissedA_iff_of_lt`).
-/

@[expose] public section

namespace Papers.arxiv_2608_31143

section UnifiedRegimes

/-- Across both engagement regimes ($m \ge 2$, $n \ge 2$, and $0 < p < 1$), spreading interceptors
as evenly as possible (Strategy A) yields at most the mean number of missed threats of uniform
random assignment (Strategy B): $\mathsf{E}[X_A] \le \mathsf{E}[X_B]$. -/
theorem expectedMissedA_le_expectedMissedB {m n : ℕ} {p : ℝ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hp0 : 0 < p) (hp1 : p < 1) :
    expectedMissedA m n p ≤ expectedMissedB m n p := by
  rcases lt_or_ge m n with hlt | hge
  · exact expectedMissedA_le_expectedMissedB_of_lt hm hlt hp0 hp1
  · exact expectedMissedA_le_expectedMissedB_of_ge hn hge hp0 hp1

/-- Across both engagement regimes ($m \ge 2$, $n \ge 2$, and $0 < p < 1$), Strategy A achieves a
strictly smaller mean number of missed threats than Strategy B:
$\mathsf{E}[X_A] < \mathsf{E}[X_B]$. -/
theorem expectedMissedA_lt_expectedMissedB {m n : ℕ} {p : ℝ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hp0 : 0 < p) (hp1 : p < 1) :
    expectedMissedA m n p < expectedMissedB m n p := by
  rcases lt_or_ge m n with hlt | hge
  · exact expectedMissedA_lt_expectedMissedB_of_lt hm hlt hp0 hp1
  · exact expectedMissedA_lt_expectedMissedB_of_ge hn hge hp0 hp1

/-- Across both engagement regimes ($m \ge 2$, $n \ge 2$, and $0 < p < 1$), Strategy A minimizes the
mean number of missed threats over all deterministic and randomized salvo strategies $\sigma$:
$\mathsf{E}[X_A] \le \mathsf{E}[X_\sigma]$. -/
theorem expectedMissedA_le_expectedMissed {m n : ℕ} {p : ℝ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hp0 : 0 < p) (hp1 : p < 1)
    (σ : PMF (Fin m → Fin n)) :
    expectedMissedA m n p ≤ expectedMissed σ p := by
  rcases lt_or_ge m n with hlt | hge
  · exact expectedMissedA_le_expectedMissed_of_lt hm hlt hp0 hp1 σ
  · exact expectedMissedA_le_expectedMissed_of_ge hn hge hp0 hp1 σ

/-- Across both engagement regimes ($m \ge 2$, $n \ge 2$, and $0 < p < 1$), $\mathsf{E}[X_A]$ is the
least element of the range of expected missed threats over all salvo strategies
$\sigma : \mathrm{PMF}(\mathrm{Fin}\,m \to \mathrm{Fin}\,n)$. -/
theorem isLeast_expectedMissed {m n : ℕ} {p : ℝ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hp0 : 0 < p) (hp1 : p < 1) :
    IsLeast (Set.range fun σ : PMF (Fin m → Fin n) ↦ expectedMissed σ p)
      (expectedMissedA m n p) := by
  rcases lt_or_ge m n with hlt | hge
  · exact isLeast_expectedMissed_of_lt hm hlt hp0 hp1
  · exact isLeast_expectedMissed_of_ge hn hge hp0 hp1

/-- Across both engagement regimes ($m \ge 2$, $n \ge 2$, and $0 < p < 1$), a salvo strategy
$\sigma$ attains the optimal mean $\mathsf{E}[X_A]$ if and only if every deterministic assignment in
its support has balanced per-threat shot counts. -/
theorem expectedMissed_eq_expectedMissedA_iff {m n : ℕ} {p : ℝ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hp0 : 0 < p) (hp1 : p < 1)
    (σ : PMF (Fin m → Fin n)) :
    expectedMissed σ p = expectedMissedA m n p ↔
      ∀ α ∈ σ.support, IsBalancedFin (shotCounts α) := by
  rcases lt_or_ge m n with hlt | hge
  · rw [expectedMissed_eq_expectedMissedA_iff_of_lt hm hlt hp0 hp1 σ]
    exact forall₂_congr fun α _ ↦
      (isBalancedFin_shotCounts_iff_injective_of_lt hlt α).symm
  · exact expectedMissed_eq_expectedMissedA_iff_of_ge hn hge hp0 hp1 σ

end UnifiedRegimes

end Papers.arxiv_2608_31143
