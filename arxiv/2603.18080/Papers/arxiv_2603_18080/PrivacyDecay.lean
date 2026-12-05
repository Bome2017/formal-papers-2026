module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Growing Alphabets in
   Canonical Shuffle Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget
   Equivariant Design", arXiv:2603.18080 (v2), https://arxiv.org/abs/2603.18080v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18080.AsymptoticGDP
public import Papers.arxiv_2603_18080.Obstruction

/-!
# Privacy-Curve Decay for Diluting Families and Unified Sharp Dichotomy

This module formalizes Section 6, Theorem 6.2(v), Corollary 6.6,
the unified five-part sharp dichotomy theorem, and concrete intended-domain instantiations on
generalized randomized response (GRR) and the cyclic half-block obstruction family in Alex Shvets,
*"Growing Alphabets in Canonical Shuffle Experiments: Likelihood-Ratio Laws, Estimation Bounds,
and Low-Budget Equivariant Design"* (`arXiv:2603.18080v2`), under standard Lean axioms:

1. **Pointwise quadratic positive-part bounds**:
   - Forward positive-part bound `posPart_one_add_sub_exp_le`:
     $((1 + u) - e^\varepsilon)_+ \le u^2 / (e^\varepsilon - 1)$ for $\varepsilon > 0$.
   - Reverse positive-part bound `posPart_one_sub_exp_mul_one_add_le`:
     $(1 - e^\varepsilon (1 + u))_+ \le e^\varepsilon (u^2 / (1 - e^{-\varepsilon}))$ for
     $\varepsilon > 0$.
2. **Non-asymptotic forward, reverse, and two-sided privacy-curve bounds**:
   - Pairwise and worst-case forward bounds `oneSidedPrivacyCurve_null_alt_le`,
     `oneSidedPrivacyCurve_null_alt_le_maxPairwiseChiSq`, and `sSup` over distinct pairs
     `sSup_oneSidedPrivacyCurve_null_alt_le`.
   - Pairwise and worst-case reverse bounds `oneSidedPrivacyCurve_alt_null_le`,
     `oneSidedPrivacyCurve_alt_null_le_maxPairwiseChiSq`, and `sSup` over distinct pairs
     `sSup_oneSidedPrivacyCurve_alt_null_le`.
   - Two-sided uniform `sSup` bound `sSup_twoSidedPrivacyCurve_le` and finite-$n$ canonical
     privacy certificate `sSup_twoSidedPrivacyCurve_le_finite_n_cert` (Corollary 6.6).
3. **Asymptotically perfect fixed-$\varepsilon$ shuffle privacy for diluting families
   (Theorem 6.2(v) and Corollary 6.6)**:
   - Pairwise sequence convergence `tendsto_twoSidedPrivacyCurve_of_isDiluting`, uniform
     $\varepsilon$-$\eta$ decay `eventually_twoSidedPrivacyCurve_lt_of_isDiluting`, and uniform
     supremum convergence `tendsto_sSup_twoSidedPrivacyCurve_of_isDiluting`:
     $\sup_{a \neq b} \delta_{P_{n,d}^{ab}, Q_{n,d}^{ab}}(\varepsilon) \to 0$ as $d \to \infty$
     for every fixed $\varepsilon > 0$ and arbitrary $n(d) \ge 1$.
   - Prescribed dilution-profile family certificate `cor_finite_n_cert` (Corollary 6.6):
     $\sup_{a \neq b} \delta_{P_{n,d}^{ab}, Q_{n,d}^{ab}}(\varepsilon)
     \le (\eta_d / n) \cdot e^{2\varepsilon} / (e^\varepsilon - 1)$ and uniform convergence to $0$
     for any $\eta_d \to 0$ dominating $I_d^\star$.
4. **Unified Theorem 6.2 (`theorem_dichotomy`) and intended-domain
   instantiations**:
   - Five-part structured package `DichotomyConclusions` and `theorem_dichotomy` uniting Parts
     (i)–(v).
   - Instantiations on `grrChannel (d + 2) ε₀` (diluting pole) and `halfBlockChannel (k + 1) ε₀`
     (persistent obstruction pole) for $\varepsilon_0 > 0$.

## Main declarations

- `Papers.arxiv_2603_18080.posPart_one_add_sub_exp_le`,
  `Papers.arxiv_2603_18080.posPart_one_sub_exp_mul_one_add_le`
- `Papers.arxiv_2603_18080.oneSidedPrivacyCurve_null_alt_le`,
  `Papers.arxiv_2603_18080.sSup_oneSidedPrivacyCurve_null_alt_le`
- `Papers.arxiv_2603_18080.oneSidedPrivacyCurve_alt_null_le`,
  `Papers.arxiv_2603_18080.sSup_oneSidedPrivacyCurve_alt_null_le`
- `Papers.arxiv_2603_18080.sSup_twoSidedPrivacyCurve_le_finite_n_cert`,
  `Papers.arxiv_2603_18080.cor_finite_n_cert`
- `Papers.arxiv_2603_18080.tendsto_twoSidedPrivacyCurve_of_isDiluting`,
  `Papers.arxiv_2603_18080.eventually_twoSidedPrivacyCurve_lt_of_isDiluting`,
  `Papers.arxiv_2603_18080.tendsto_sSup_twoSidedPrivacyCurve_of_isDiluting`
- `Papers.arxiv_2603_18080.DichotomyConclusions`,
  `Papers.arxiv_2603_18080.theorem_dichotomy`
- `Papers.arxiv_2603_18080.dichotomy_grrChannel_diluting`,
  `Papers.arxiv_2603_18080.dichotomy_halfBlockChannel_persistent`

## Source correspondence

- `04__.tex` (`arXiv:2603.18080v2`):
  Section 6, Theorem 6.2, Corollary 6.6
  (`\label{cor:finite-n-cert}`, lines 1637–1657), and Section 7 (two poles).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2603_18080

/-! ### Pointwise Positive-Part Inequalities for Likelihood-Ratio Deviations -/

section PointwiseInequalities

/-- For $\varepsilon > 0$, $e^\varepsilon - 1 > 0$. -/
lemma exp_sub_one_pos {ε : ℝ} (hε : 0 < ε) : 0 < Real.exp ε - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)

/-- For $\varepsilon > 0$, $1 - e^{-\varepsilon} > 0$. -/
lemma one_sub_exp_neg_pos {ε : ℝ} (hε : 0 < ε) : 0 < 1 - Real.exp (-ε) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε))

/-- **Pointwise forward positive-part inequality** (Equation `\label{eq:fwd-pointwise}`): for
every $\varepsilon > 0$ and $u \in \mathbb{R}$,
$((1 + u) - e^\varepsilon)_+ \le u^2 / (e^\varepsilon - 1)$. -/
theorem posPart_one_add_sub_exp_le {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    max ((1 + u) - Real.exp ε) 0 ≤ u ^ 2 / (Real.exp ε - 1) := by
  set c : ℝ := Real.exp ε - 1
  have hc : 0 < c := exp_sub_one_pos hε
  refine max_le ?_ (div_nonneg (sq_nonneg u) hc.le)
  rw [show (1 + u) - Real.exp ε = u - c by dsimp [c]; ring, le_div_iff₀ hc]
  nlinarith [sq_nonneg (u - c)]

/-- **Pointwise reverse positive-part inequality** (Equation `\label{eq:rev-pointwise}`): for
every $\varepsilon > 0$ and $u \in \mathbb{R}$,
$(1 - e^\varepsilon (1 + u))_+ \le e^\varepsilon (u^2 / (1 - e^{-\varepsilon}))$. -/
theorem posPart_one_sub_exp_mul_one_add_le {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    max (1 - Real.exp ε * (1 + u)) 0 ≤ Real.exp ε * (u ^ 2 / (1 - Real.exp (-ε))) := by
  set c' : ℝ := 1 - Real.exp (-ε)
  have hc' : 0 < c' := one_sub_exp_neg_pos hε
  have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
  refine max_le ?_ (mul_nonneg hexp_pos.le (div_nonneg (sq_nonneg u) hc'.le))
  have hident : 1 - Real.exp ε * (1 + u) = Real.exp ε * (-u - c') := by
    dsimp [c']
    have hmul : Real.exp ε * Real.exp (-ε) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination -hmul
  rw [hident]
  refine mul_le_mul_of_nonneg_left ?_ hexp_pos.le
  rw [le_div_iff₀ hc']
  nlinarith [sq_nonneg (u + c')]

end PointwiseInequalities

/-! ### Forward, Reverse, and Two-Sided Shuffle Privacy-Curve Bounds -/

section PrivacyCurveBounds

variable {X Y : Type*}

/-- **Pairwise forward one-sided privacy-curve bound** (Equation `\label{eq:delta-fwd}`): for any
discrete Markov kernel $W$ with full support, inputs $a, b \in X$, sample size $n \ge 1$, user
index $i_0 \in \mathrm{Fin}\,n$, and $\varepsilon > 0$,
$$\delta_{Q_{n,d}^{ab} \| P_{n,d}^{ab}}(\varepsilon) \le
  \frac{I_0(W, a, b)}{n (e^\varepsilon - 1)}.$$ -/
theorem oneSidedPrivacyCurve_null_alt_le [Fintype Y] [DecidableEq Y]
    {W : X → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W)
    (a b : X) {n : ℕ} (i₀ : Fin n) {ε : ℝ} (hε : 0 < ε) :
    oneSidedPrivacyCurve (nullHistDist W a n) (altHistDist W a b i₀) ε ≤
      pairwiseChiSq W a b / ((n : ℝ) * (Real.exp ε - 1)) := by
  have hn : 1 ≤ n := Fin.pos i₀
  have hNull := isProbDist_nullHistDist hW a n
  rw [oneSidedPrivacyCurve_eq_sum_mul_posPart hNull.nonneg _
    (altHistDist_eq_canonicalLR_mul_nullHistDist hpos a b i₀) ε]
  have hpt : ∀ N : ValidHist (Y := Y) n,
      nullHistDist W a n N * max (canonicalLR W a b N - Real.exp ε) 0 ≤
        nullHistDist W a n N * ((canonicalCenteredLR W a b N) ^ 2 / (Real.exp ε - 1)) := by
    intro N
    have hLR : canonicalLR W a b N = 1 + canonicalCenteredLR W a b N := by
      rw [canonicalCenteredLR_def]; ring
    rw [hLR]
    exact mul_le_mul_of_nonneg_left (posPart_one_add_sub_exp_le hε _) (hNull.nonneg N)
  calc
    ∑ N : ValidHist (Y := Y) n,
        nullHistDist W a n N * max (canonicalLR W a b N - Real.exp ε) 0
        ≤ ∑ N : ValidHist (Y := Y) n,
            nullHistDist W a n N * ((canonicalCenteredLR W a b N) ^ 2 / (Real.exp ε - 1)) :=
          Finset.sum_le_sum fun N _ ↦ hpt N
    _ = (∑ N : ValidHist (Y := Y) n,
          nullHistDist W a n N * (canonicalCenteredLR W a b N) ^ 2) / (Real.exp ε - 1) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun N _ ↦ (mul_div_assoc _ _ _).symm
    _ = (pairwiseChiSq W a b / (n : ℝ)) / (Real.exp ε - 1) := by
          rw [sum_nullHistDist_mul_centered_sq hW hpos a b hn]
    _ = pairwiseChiSq W a b / ((n : ℝ) * (Real.exp ε - 1)) := div_div _ _ _

/-- **Uniform worst-case forward privacy-curve bound** (Equation `\label{eq:delta-fwd}`): for all
distinct inputs $a \neq b$,
$\delta_{Q_{n,d}^{ab} \| P_{n,d}^{ab}}(\varepsilon) \le I^\star(W) / (n (e^\varepsilon - 1))$. -/
theorem oneSidedPrivacyCurve_null_alt_le_maxPairwiseChiSq
    [Finite X] [Fintype Y] [DecidableEq Y]
    {W : X → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W)
    {a b : X} (hab : a ≠ b) {n : ℕ} (i₀ : Fin n) {ε : ℝ} (hε : 0 < ε) :
    oneSidedPrivacyCurve (nullHistDist W a n) (altHistDist W a b i₀) ε ≤
      maxPairwiseChiSq W / ((n : ℝ) * (Real.exp ε - 1)) := by
  have hden : 0 ≤ (n : ℝ) * (Real.exp ε - 1) :=
    mul_nonneg (Nat.cast_nonneg n) (exp_sub_one_pos hε).le
  exact (oneSidedPrivacyCurve_null_alt_le hW hpos a b i₀ hε).trans
    (div_le_div_of_nonneg_right (pairwiseChiSq_le_maxPairwiseChiSq W hab) hden)

/-- **Supremum forward one-sided privacy-curve bound** (Equation `\label{eq:delta-fwd}`):
$$\sup_{a \neq b} \delta_{Q_{n,d}^{ab} \| P_{n,d}^{ab}}(\varepsilon) \le
  \frac{I^\star(W)}{n (e^\varepsilon - 1)}.$$ -/
theorem sSup_oneSidedPrivacyCurve_null_alt_le
    [Finite X] [Nontrivial X] [Fintype Y] [DecidableEq Y]
    {W : X → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W)
    {n : ℕ} (i₀ : Fin n) {ε : ℝ} (hε : 0 < ε) :
    sSup (Set.range fun p : {p : X × X // p.1 ≠ p.2} ↦
        oneSidedPrivacyCurve (nullHistDist W p.1.1 n) (altHistDist W p.1.1 p.1.2 i₀) ε) ≤
      maxPairwiseChiSq W / ((n : ℝ) * (Real.exp ε - 1)) := by
  obtain ⟨a₀, b₀, hab₀⟩ := exists_pair_ne X
  let _ : Nonempty {p : X × X // p.1 ≠ p.2} := ⟨⟨(a₀, b₀), hab₀⟩⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩
  exact oneSidedPrivacyCurve_null_alt_le_maxPairwiseChiSq hW hpos p.2 i₀ hε

/-- **Pairwise reverse one-sided privacy-curve bound** (Equation `\label{eq:delta-rev}`): for any
discrete Markov kernel $W$ with full support, inputs $a, b \in X$, sample size $n \ge 1$, user
index $i_0 \in \mathrm{Fin}\,n$, and $\varepsilon > 0$,
$$\delta_{P_{n,d}^{ab} \| Q_{n,d}^{ab}}(\varepsilon) \le
  \frac{e^\varepsilon I_0(W, a, b)}{n (1 - e^{-\varepsilon})}.$$ -/
theorem oneSidedPrivacyCurve_alt_null_le [Fintype Y] [DecidableEq Y]
    {W : X → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W)
    (a b : X) {n : ℕ} (i₀ : Fin n) {ε : ℝ} (hε : 0 < ε) :
    oneSidedPrivacyCurve (altHistDist W a b i₀) (nullHistDist W a n) ε ≤
      Real.exp ε * pairwiseChiSq W a b / ((n : ℝ) * (1 - Real.exp (-ε))) := by
  have hn : 1 ≤ n := Fin.pos i₀
  have hNull := isProbDist_nullHistDist hW a n
  rw [revOneSidedPrivacyCurve_eq_sum_mul_posPart hNull.nonneg _
    (altHistDist_eq_canonicalLR_mul_nullHistDist hpos a b i₀) ε]
  have hpt : ∀ N : ValidHist (Y := Y) n,
      nullHistDist W a n N * max (1 - Real.exp ε * canonicalLR W a b N) 0 ≤
        nullHistDist W a n N *
          (Real.exp ε * ((canonicalCenteredLR W a b N) ^ 2 / (1 - Real.exp (-ε)))) := by
    intro N
    have hLR : canonicalLR W a b N = 1 + canonicalCenteredLR W a b N := by
      rw [canonicalCenteredLR_def]; ring
    rw [hLR]
    exact mul_le_mul_of_nonneg_left (posPart_one_sub_exp_mul_one_add_le hε _) (hNull.nonneg N)
  calc
    ∑ N : ValidHist (Y := Y) n,
        nullHistDist W a n N * max (1 - Real.exp ε * canonicalLR W a b N) 0
        ≤ ∑ N : ValidHist (Y := Y) n,
            nullHistDist W a n N *
              (Real.exp ε * ((canonicalCenteredLR W a b N) ^ 2 / (1 - Real.exp (-ε)))) :=
          Finset.sum_le_sum fun N _ ↦ hpt N
    _ = Real.exp ε * ((∑ N : ValidHist (Y := Y) n,
          nullHistDist W a n N * (canonicalCenteredLR W a b N) ^ 2) /
            (1 - Real.exp (-ε))) := by
          rw [Finset.sum_div, Finset.mul_sum]
          exact Finset.sum_congr rfl fun N _ ↦ by ring
    _ = Real.exp ε * ((pairwiseChiSq W a b / (n : ℝ)) / (1 - Real.exp (-ε))) := by
          rw [sum_nullHistDist_mul_centered_sq hW hpos a b hn]
    _ = Real.exp ε * pairwiseChiSq W a b / ((n : ℝ) * (1 - Real.exp (-ε))) := by
          rw [div_div, mul_div_assoc]

/-- **Uniform worst-case reverse privacy-curve bound** (Equation `\label{eq:delta-rev}`): for all
distinct inputs $a \neq b$,
$\delta_{P_{n,d}^{ab} \| Q_{n,d}^{ab}}(\varepsilon) \le
  e^\varepsilon I^\star(W) / (n (1 - e^{-\varepsilon}))$. -/
theorem oneSidedPrivacyCurve_alt_null_le_maxPairwiseChiSq
    [Finite X] [Fintype Y] [DecidableEq Y]
    {W : X → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W)
    {a b : X} (hab : a ≠ b) {n : ℕ} (i₀ : Fin n) {ε : ℝ} (hε : 0 < ε) :
    oneSidedPrivacyCurve (altHistDist W a b i₀) (nullHistDist W a n) ε ≤
      Real.exp ε * maxPairwiseChiSq W / ((n : ℝ) * (1 - Real.exp (-ε))) := by
  have hden : 0 ≤ (n : ℝ) * (1 - Real.exp (-ε)) :=
    mul_nonneg (Nat.cast_nonneg n) (one_sub_exp_neg_pos hε).le
  refine (oneSidedPrivacyCurve_alt_null_le hW hpos a b i₀ hε).trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pairwiseChiSq_le_maxPairwiseChiSq W hab) (Real.exp_pos ε).le)
    hden

/-- **Supremum reverse one-sided privacy-curve bound** (Equation `\label{eq:delta-rev}`):
$$\sup_{a \neq b} \delta_{P_{n,d}^{ab} \| Q_{n,d}^{ab}}(\varepsilon) \le
  \frac{e^\varepsilon I^\star(W)}{n (1 - e^{-\varepsilon})}.$$ -/
theorem sSup_oneSidedPrivacyCurve_alt_null_le
    [Finite X] [Nontrivial X] [Fintype Y] [DecidableEq Y]
    {W : X → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W)
    {n : ℕ} (i₀ : Fin n) {ε : ℝ} (hε : 0 < ε) :
    sSup (Set.range fun p : {p : X × X // p.1 ≠ p.2} ↦
        oneSidedPrivacyCurve (altHistDist W p.1.1 p.1.2 i₀) (nullHistDist W p.1.1 n) ε) ≤
      Real.exp ε * maxPairwiseChiSq W / ((n : ℝ) * (1 - Real.exp (-ε))) := by
  obtain ⟨a₀, b₀, hab₀⟩ := exists_pair_ne X
  let _ : Nonempty {p : X × X // p.1 ≠ p.2} := ⟨⟨(a₀, b₀), hab₀⟩⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩
  exact oneSidedPrivacyCurve_alt_null_le_maxPairwiseChiSq hW hpos p.2 i₀ hε

/-- Nonnegativity of `oneSidedPrivacyCurve`. -/
lemma oneSidedPrivacyCurve_nonneg {Ω : Type*} [Finite Ω] (P Q : Ω → ℝ) (ε : ℝ) :
    0 ≤ oneSidedPrivacyCurve P Q ε := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  rw [oneSidedPrivacyCurve_eq_sum_max_sub]
  exact Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

/-- Nonnegativity of `twoSidedPrivacyCurve`. -/
lemma twoSidedPrivacyCurve_nonneg {Ω : Type*} [Finite Ω] (P Q : Ω → ℝ) (ε : ℝ) :
    0 ≤ twoSidedPrivacyCurve P Q ε := by
  rw [twoSidedPrivacyCurve_def]
  exact le_max_of_le_left (oneSidedPrivacyCurve_nonneg P Q ε)

/-- Non-asymptotic two-sided privacy-curve upper bound for a pair $(a, b)$:
$$\delta_{P_{n,d}^{ab}, Q_{n,d}^{ab}}(\varepsilon) \le
  \max\!\left\{\frac{I_0(W, a, b)}{n (e^\varepsilon - 1)},\,
    \frac{e^\varepsilon I_0(W, a, b)}{n (1 - e^{-\varepsilon})}\right\}.$$ -/
theorem twoSidedPrivacyCurve_le_max [Fintype Y] [DecidableEq Y]
    {W : X → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W)
    (a b : X) {n : ℕ} (i₀ : Fin n) {ε : ℝ} (hε : 0 < ε) :
    twoSidedPrivacyCurve (nullHistDist W a n) (altHistDist W a b i₀) ε ≤
      max (pairwiseChiSq W a b / ((n : ℝ) * (Real.exp ε - 1)))
        (Real.exp ε * pairwiseChiSq W a b / ((n : ℝ) * (1 - Real.exp (-ε)))) := by
  rw [twoSidedPrivacyCurve_def]
  exact max_le_max (oneSidedPrivacyCurve_null_alt_le hW hpos a b i₀ hε)
    (oneSidedPrivacyCurve_alt_null_le hW hpos a b i₀ hε)

/-- Uniform two-sided privacy-curve upper bound in terms of `maxPairwiseChiSq W` (and independent
of $n \ge 1$ once $n$ is dropped via $n \ge 1$):
$$\delta_{P_{n,d}^{ab}, Q_{n,d}^{ab}}(\varepsilon) \le
  \max\!\left\{\frac{I^\star(W)}{n (e^\varepsilon - 1)},\,
    \frac{e^\varepsilon I^\star(W)}{n (1 - e^{-\varepsilon})}\right\}.$$ -/
theorem twoSidedPrivacyCurve_le_maxPairwiseChiSq
    [Finite X] [Fintype Y] [DecidableEq Y]
    {W : X → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W)
    {a b : X} (hab : a ≠ b) {n : ℕ} (i₀ : Fin n) {ε : ℝ} (hε : 0 < ε) :
    twoSidedPrivacyCurve (nullHistDist W a n) (altHistDist W a b i₀) ε ≤
      max (maxPairwiseChiSq W / ((n : ℝ) * (Real.exp ε - 1)))
        (Real.exp ε * maxPairwiseChiSq W / ((n : ℝ) * (1 - Real.exp (-ε)))) := by
  rw [twoSidedPrivacyCurve_def]
  exact max_le_max (oneSidedPrivacyCurve_null_alt_le_maxPairwiseChiSq hW hpos hab i₀ hε)
    (oneSidedPrivacyCurve_alt_null_le_maxPairwiseChiSq hW hpos hab i₀ hε)

/-- Supremum two-sided privacy-curve bound over all distinct pairs $a \neq b$:
$$\sup_{a \neq b} \delta_{P_{n,d}^{ab}, Q_{n,d}^{ab}}(\varepsilon) \le
  \max\!\left\{\frac{I^\star(W)}{n (e^\varepsilon - 1)},\,
    \frac{e^\varepsilon I^\star(W)}{n (1 - e^{-\varepsilon})}\right\}.$$ -/
theorem sSup_twoSidedPrivacyCurve_le
    [Finite X] [Nontrivial X] [Fintype Y] [DecidableEq Y]
    {W : X → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W)
    {n : ℕ} (i₀ : Fin n) {ε : ℝ} (hε : 0 < ε) :
    sSup (Set.range fun p : {p : X × X // p.1 ≠ p.2} ↦
        twoSidedPrivacyCurve (nullHistDist W p.1.1 n) (altHistDist W p.1.1 p.1.2 i₀) ε) ≤
      max (maxPairwiseChiSq W / ((n : ℝ) * (Real.exp ε - 1)))
        (Real.exp ε * maxPairwiseChiSq W / ((n : ℝ) * (1 - Real.exp (-ε)))) := by
  obtain ⟨a₀, b₀, hab₀⟩ := exists_pair_ne X
  let _ : Nonempty {p : X × X // p.1 ≠ p.2} := ⟨⟨(a₀, b₀), hab₀⟩⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩
  exact twoSidedPrivacyCurve_le_maxPairwiseChiSq hW hpos p.2 i₀ hε

/-- **Finite-$n$ canonical privacy certificate under a worst-case $\chi^2$-budget bound**
(Corollary 6.6): if $I^\star(W) \le \eta$, then for every $n \ge 1$,
user index $i_0 \in \mathrm{Fin}\,n$, and $\varepsilon > 0$,
$$\sup_{a \neq b} \delta_{P_{n,d}^{ab}, Q_{n,d}^{ab}}(\varepsilon) \le
  \frac{\eta}{n} \cdot \frac{e^{2\varepsilon}}{e^\varepsilon - 1}.$$ -/
theorem sSup_twoSidedPrivacyCurve_le_finite_n_cert
    [Finite X] [Nontrivial X] [Fintype Y] [DecidableEq Y]
    {W : X → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W)
    {η : ℝ} (hη : maxPairwiseChiSq W ≤ η)
    {n : ℕ} (i₀ : Fin n) {ε : ℝ} (hε : 0 < ε) :
    sSup (Set.range fun p : {p : X × X // p.1 ≠ p.2} ↦
        twoSidedPrivacyCurve (nullHistDist W p.1.1 n)
          (altHistDist W p.1.1 p.1.2 i₀) ε) ≤
      (η / (n : ℝ)) * (Real.exp (2 * ε) / (Real.exp ε - 1)) := by
  refine (sSup_twoSidedPrivacyCurve_le hW hpos i₀ hε).trans ?_
  have hη_nonneg : 0 ≤ η := (maxPairwiseChiSq_nonneg hW).trans hη
  have hc1 : 0 < Real.exp ε - 1 := exp_sub_one_pos hε
  have hc2 : 0 < 1 - Real.exp (-ε) := one_sub_exp_neg_pos hε
  have h1_le_exp2 : (1 : ℝ) ≤ Real.exp (2 * ε) := Real.one_le_exp (by linarith)
  have hexp_mul : (1 - Real.exp (-ε)) * Real.exp ε = Real.exp ε - 1 := by
    have h : Real.exp (-ε) * Real.exp ε = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination -h
  have hexp_sq : Real.exp ε * Real.exp ε = Real.exp (2 * ε) := by
    rw [← Real.exp_add, two_mul]
  have hratio : Real.exp ε / (1 - Real.exp (-ε)) = Real.exp (2 * ε) / (Real.exp ε - 1) := by
    rw [div_eq_div_iff hc2.ne' hc1.ne', ← hexp_mul, ← hexp_sq]
    ring
  refine max_le ?_ ?_
  · calc
      maxPairwiseChiSq W / ((n : ℝ) * (Real.exp ε - 1))
          = (maxPairwiseChiSq W / (n : ℝ)) * (1 / (Real.exp ε - 1)) := by
            rw [div_mul_div_comm, mul_one]
      _ ≤ (η / (n : ℝ)) * (Real.exp (2 * ε) / (Real.exp ε - 1)) :=
          mul_le_mul (div_le_div_of_nonneg_right hη (Nat.cast_nonneg n))
            (div_le_div_of_nonneg_right h1_le_exp2 hc1.le)
            (div_nonneg zero_le_one hc1.le) (div_nonneg hη_nonneg (Nat.cast_nonneg n))
  · calc
      Real.exp ε * maxPairwiseChiSq W / ((n : ℝ) * (1 - Real.exp (-ε)))
          = (maxPairwiseChiSq W / (n : ℝ)) * (Real.exp ε / (1 - Real.exp (-ε))) := by
            rw [div_mul_div_comm, mul_comm (maxPairwiseChiSq W)]
      _ = (maxPairwiseChiSq W / (n : ℝ)) * (Real.exp (2 * ε) / (Real.exp ε - 1)) := by
            rw [hratio]
      _ ≤ (η / (n : ℝ)) * (Real.exp (2 * ε) / (Real.exp ε - 1)) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hη (Nat.cast_nonneg n))
            (div_nonneg (Real.exp_pos _).le hc1.le)

end PrivacyCurveBounds

/-! ### Part (v): Two-Sided Privacy-Curve Decay for Diluting Families -/

section DilutingPrivacyDecay

private lemma twoSided_upper_factor_le {Istar : ℝ} (hI : 0 ≤ Istar)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    max (Istar / ((n : ℝ) * (Real.exp ε - 1)))
        (Real.exp ε * Istar / ((n : ℝ) * (1 - Real.exp (-ε)))) ≤
      max (1 / (Real.exp ε - 1)) (Real.exp ε / (1 - Real.exp (-ε))) * Istar := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hc1 : 0 < Real.exp ε - 1 := exp_sub_one_pos hε
  have hc2 : 0 < 1 - Real.exp (-ε) := one_sub_exp_neg_pos hε
  have hb1 : Istar / ((n : ℝ) * (Real.exp ε - 1)) ≤ (1 / (Real.exp ε - 1)) * Istar := by
    have hle : Istar / ((n : ℝ) * (Real.exp ε - 1)) ≤ Istar / (1 * (Real.exp ε - 1)) :=
      div_le_div_of_nonneg_left hI (by positivity)
        (mul_le_mul_of_nonneg_right hn1 hc1.le)
    exact hle.trans_eq (by ring)
  have hb2 : Real.exp ε * Istar / ((n : ℝ) * (1 - Real.exp (-ε))) ≤
      (Real.exp ε / (1 - Real.exp (-ε))) * Istar := by
    have hle : Real.exp ε * Istar / ((n : ℝ) * (1 - Real.exp (-ε))) ≤
        Real.exp ε * Istar / (1 * (1 - Real.exp (-ε))) :=
      div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos ε).le hI) (by positivity)
        (mul_le_mul_of_nonneg_right hn1 hc2.le)
    exact hle.trans_eq (by ring)
  rw [max_mul_of_nonneg _ _ hI]
  exact max_le_max hb1 hb2

/-- **Two-sided privacy-curve decay along arbitrary pair sequences for diluting families**
(Theorem 6.2(v)): if $\{W_d\}$ is a diluting $\varepsilon_0$-LDP family
with full support, then for every fixed $\varepsilon > 0$, every sample-size sequence $n(d) \ge 1$
with user indices $i_0(d) \in \mathrm{Fin}(n(d))$, and every sequence of distinct pairs
$a_d \neq b_d$,
$$\delta_{P_{n(d), d}^{a_d b_d}, Q_{n(d), d}^{a_d b_d}}(\varepsilon) \longrightarrow 0
\qquad (d \to \infty).$$ -/
theorem tendsto_twoSidedPrivacyCurve_of_isDiluting
    {X Y : ℕ → Type*} [∀ d, Finite (X d)] [∀ d, Nontrivial (X d)]
    [∀ d, Fintype (Y d)] [∀ d, DecidableEq (Y d)]
    {W : ∀ d, X d → Y d → ℝ} {ε₀ : ℝ}
    (hW : ∀ d, IsLDP (W d) ε₀) (hpos : ∀ d, HasFullSupport (W d))
    (hdil : IsDiluting W) {ε : ℝ} (hε : 0 < ε)
    (n : ℕ → ℕ) (i₀ : ∀ d, Fin (n d))
    (a b : ∀ d, X d) (hab : ∀ d, a d ≠ b d) :
    Tendsto (fun d ↦
        twoSidedPrivacyCurve
          (nullHistDist (W d) (a d) (n d))
          (altHistDist (W d) (a d) (b d) (i₀ d)) ε)
      atTop (𝓝 0) := by
  set Cε : ℝ := max (1 / (Real.exp ε - 1)) (Real.exp ε / (1 - Real.exp (-ε)))
  have hrhs : Tendsto (fun d ↦ Cε * maxPairwiseChiSq (W d)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (isDiluting_iff.mp hdil).const_mul Cε
  refine squeeze_zero
    (fun d ↦ twoSidedPrivacyCurve_nonneg _ _ _)
    (fun d ↦ (twoSidedPrivacyCurve_le_maxPairwiseChiSq
      (hW d).isDiscreteMarkovKernel (hpos d) (hab d) (i₀ d) hε).trans
        (twoSided_upper_factor_le
          (maxPairwiseChiSq_nonneg (hW d).isDiscreteMarkovKernel) (Fin.pos (i₀ d)) hε))
    hrhs

/-- **Uniform $\varepsilon$-$\eta$ two-sided privacy decay for diluting families**
(Theorem 6.2(v)): for every fixed $\varepsilon > 0$, arbitrary sequence
$n(d) \ge 1$, and threshold $\eta > 0$, eventually for all sufficiently large $d$, every pair
$a \neq b$ and user index $i_0 \in \mathrm{Fin}(n(d))$ satisfies
$\delta_{P_{n(d), d}^{ab}, Q_{n(d), d}^{ab}}(\varepsilon) < \eta$. -/
theorem eventually_twoSidedPrivacyCurve_lt_of_isDiluting
    {X Y : ℕ → Type*} [∀ d, Finite (X d)] [∀ d, Nontrivial (X d)]
    [∀ d, Fintype (Y d)] [∀ d, DecidableEq (Y d)]
    {W : ∀ d, X d → Y d → ℝ} {ε₀ : ℝ}
    (hW : ∀ d, IsLDP (W d) ε₀) (hpos : ∀ d, HasFullSupport (W d))
    (hdil : IsDiluting W) {ε : ℝ} (hε : 0 < ε)
    (n : ℕ → ℕ) (hn : ∀ d, 1 ≤ n d) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d in atTop, ∀ (a b : X d), a ≠ b → ∀ (i₀ : Fin (n d)),
      twoSidedPrivacyCurve
        (nullHistDist (W d) a (n d))
        (altHistDist (W d) a b i₀) ε < η := by
  set Cε : ℝ := max (1 / (Real.exp ε - 1)) (Real.exp ε / (1 - Real.exp (-ε)))
  have hrhs : Tendsto (fun d ↦ Cε * maxPairwiseChiSq (W d)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (isDiluting_iff.mp hdil).const_mul Cε
  filter_upwards [hrhs.eventually (gt_mem_nhds hη)] with d hd a b hab i₀
  exact ((twoSidedPrivacyCurve_le_maxPairwiseChiSq
    (hW d).isDiscreteMarkovKernel (hpos d) hab i₀ hε).trans
      (twoSided_upper_factor_le
        (maxPairwiseChiSq_nonneg (hW d).isDiscreteMarkovKernel) (hn d) hε)).trans_lt hd

/-- **Uniform supremum two-sided privacy-curve convergence for diluting families**
(Theorem 6.2(v)): for every fixed $\varepsilon > 0$ and arbitrary
sample-size sequence $n(d) \ge 1$ with user indices $i_0(d) \in \mathrm{Fin}(n(d))$,
$$\sup_{a \neq b} \delta_{P_{n(d), d}^{ab}, Q_{n(d), d}^{ab}}(\varepsilon) \longrightarrow 0
\qquad (d \to \infty).$$ -/
theorem tendsto_sSup_twoSidedPrivacyCurve_of_isDiluting
    {X Y : ℕ → Type*} [∀ d, Finite (X d)] [∀ d, Nontrivial (X d)]
    [∀ d, Fintype (Y d)] [∀ d, DecidableEq (Y d)]
    {W : ∀ d, X d → Y d → ℝ} {ε₀ : ℝ}
    (hW : ∀ d, IsLDP (W d) ε₀) (hpos : ∀ d, HasFullSupport (W d))
    (hdil : IsDiluting W) {ε : ℝ} (hε : 0 < ε)
    (n : ℕ → ℕ) (i₀ : ∀ d, Fin (n d)) :
    Tendsto (fun d ↦
        sSup (Set.range fun p : {p : X d × X d // p.1 ≠ p.2} ↦
          twoSidedPrivacyCurve
            (nullHistDist (W d) p.1.1 (n d))
            (altHistDist (W d) p.1.1 p.1.2 (i₀ d)) ε))
      atTop (𝓝 0) := by
  set Cε : ℝ := max (1 / (Real.exp ε - 1)) (Real.exp ε / (1 - Real.exp (-ε)))
  have hrhs : Tendsto (fun d ↦ Cε * maxPairwiseChiSq (W d)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (isDiluting_iff.mp hdil).const_mul Cε
  refine squeeze_zero (fun d ↦ ?_) (fun d ↦ ?_) hrhs
  · refine Real.sSup_nonneg ?_
    rintro _ ⟨p, rfl⟩
    exact twoSidedPrivacyCurve_nonneg _ _ _
  · exact (sSup_twoSidedPrivacyCurve_le
      (hW d).isDiscreteMarkovKernel (hpos d) (i₀ d) hε).trans
      (twoSided_upper_factor_le
        (maxPairwiseChiSq_nonneg (hW d).isDiscreteMarkovKernel) (Fin.pos (i₀ d)) hε)

/-- Variant of `tendsto_sSup_twoSidedPrivacyCurve_of_isDiluting` taking `hn : ∀ d, 1 ≤ n d`
directly via user index `⟨0, hn d⟩`. -/
theorem tendsto_sSup_twoSidedPrivacyCurve_of_isDiluting'
    {X Y : ℕ → Type*} [∀ d, Finite (X d)] [∀ d, Nontrivial (X d)]
    [∀ d, Fintype (Y d)] [∀ d, DecidableEq (Y d)]
    {W : ∀ d, X d → Y d → ℝ} {ε₀ : ℝ}
    (hW : ∀ d, IsLDP (W d) ε₀) (hpos : ∀ d, HasFullSupport (W d))
    (hdil : IsDiluting W) {ε : ℝ} (hε : 0 < ε)
    (n : ℕ → ℕ) (hn : ∀ d, 1 ≤ n d) :
    Tendsto (fun d ↦
        sSup (Set.range fun p : {p : X d × X d // p.1 ≠ p.2} ↦
          twoSidedPrivacyCurve
            (nullHistDist (W d) p.1.1 (n d))
            (altHistDist (W d) p.1.1 p.1.2 ⟨0, hn d⟩) ε))
      atTop (𝓝 0) :=
  tendsto_sSup_twoSidedPrivacyCurve_of_isDiluting hW hpos hdil hε n (fun d ↦ ⟨0, hn d⟩)

/-- **Finite-$n$ canonical privacy certificate under a prescribed dilution profile**
(Corollary 6.6): if $I_d^\star \le \eta_d$ with $\eta_d \to 0$,
then for every $\varepsilon > 0$ and every sample-size sequence $n(d) \ge 1$, the canonical
two-sided privacy profile satisfies both the explicit finite-$n$ bound
$\sup_{a \neq b} \delta_{P_{n(d), d}^{ab}, Q_{n(d), d}^{ab}}(\varepsilon) \le
  (\eta_d / n(d)) \cdot e^{2\varepsilon} / (e^\varepsilon - 1)$
and uniform convergence to $0$ as $d \to \infty$. -/
theorem cor_finite_n_cert
    {X Y : ℕ → Type*} [∀ d, Finite (X d)] [∀ d, Nontrivial (X d)]
    [∀ d, Fintype (Y d)] [∀ d, DecidableEq (Y d)]
    {W : ∀ d, X d → Y d → ℝ}
    (hW : ∀ d, IsDiscreteMarkovKernel (W d)) (hpos : ∀ d, HasFullSupport (W d))
    {η : ℕ → ℝ} (hη : ∀ d, maxPairwiseChiSq (W d) ≤ η d)
    (hη_tendsto : Tendsto η atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (n : ℕ → ℕ) (hn : ∀ d, 1 ≤ n d) :
    (∀ d, sSup (Set.range fun p : {p : X d × X d // p.1 ≠ p.2} ↦
        twoSidedPrivacyCurve (nullHistDist (W d) p.1.1 (n d))
          (altHistDist (W d) p.1.1 p.1.2 ⟨0, hn d⟩) ε) ≤
      (η d / (n d : ℝ)) * (Real.exp (2 * ε) / (Real.exp ε - 1))) ∧
    Tendsto (fun d ↦
      sSup (Set.range fun p : {p : X d × X d // p.1 ≠ p.2} ↦
        twoSidedPrivacyCurve (nullHistDist (W d) p.1.1 (n d))
          (altHistDist (W d) p.1.1 p.1.2 ⟨0, hn d⟩) ε))
      atTop (𝓝 0) := by
  have hbound : ∀ d, sSup (Set.range fun p : {p : X d × X d // p.1 ≠ p.2} ↦
      twoSidedPrivacyCurve (nullHistDist (W d) p.1.1 (n d))
        (altHistDist (W d) p.1.1 p.1.2 ⟨0, hn d⟩) ε) ≤
    (η d / (n d : ℝ)) * (Real.exp (2 * ε) / (Real.exp ε - 1)) :=
    fun d ↦ sSup_twoSidedPrivacyCurve_le_finite_n_cert (hW d) (hpos d) (hη d) ⟨0, hn d⟩ hε
  refine ⟨hbound, ?_⟩
  set C : ℝ := Real.exp (2 * ε) / (Real.exp ε - 1)
  have hC : 0 ≤ C := div_nonneg (Real.exp_pos _).le (exp_sub_one_pos hε).le
  have hrhs : Tendsto (fun d ↦ η d * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using hη_tendsto.mul_const C
  refine squeeze_zero (fun d ↦ ?_) (fun d ↦ ?_) hrhs
  · refine Real.sSup_nonneg ?_
    rintro _ ⟨p, rfl⟩
    exact twoSidedPrivacyCurve_nonneg _ _ _
  · have hη_nonneg : 0 ≤ η d := (maxPairwiseChiSq_nonneg (hW d)).trans (hη d)
    have hn1 : (1 : ℝ) ≤ (n d : ℝ) := Nat.one_le_cast.mpr (hn d)
    exact (hbound d).trans (mul_le_mul_of_nonneg_right
      (div_le_self hη_nonneg hn1) hC)

end DilutingPrivacyDecay

/-! ### Unified Sharp Dichotomy Theorem (Theorem 6.2, Parts (i)–(v)) -/

section UnifiedDichotomy

/-- Bundled conclusions of **Theorem 6.2 (Sharp dichotomy by LR-law collapse)** for an
$\varepsilon_0$-LDP channel family $\{W_d\}$ with full support:
- `part_i`: dilution holds iff $\nu_{a_d b_d, d} \Rightarrow \delta_1$ along every sequence of
  distinct pairs $a_d \neq b_d$.
- `part_ii`: persistence holds iff some subsequence $\nu_{a_m b_m, d_m}$ converges weakly to a
  probability measure $\nu \neq \delta_1$ supported on $[e^{-\varepsilon_0}, e^{\varepsilon_0}]$.
- `part_iii_variance`: exact null second moment $\mathbb{E}_{P_{n,d}}[U_{n,d}^2] = I_{0,d} / n$.
- `part_iii_berryEsseen`: non-asymptotic null Berry–Esseen inequality.
- `part_iii_nullCLT`: null score central limit theorem.
- `part_iii_altCLT`: shifted alternative score central limit theorem.
- `part_iii_nullLAN`: null quadratic log-likelihood-ratio LAN limit.
- `part_iii_altLAN`: alternative quadratic log-likelihood-ratio LAN limit.
- `part_iii_leCamGDP`: asymptotic GDP in binary Le Cam distance along $n_k I_{0, d_k} \to \infty$.
- `part_iii_privacyCurve`: pointwise convergence of the exact one-sided privacy curve to
  $\delta_{\mathrm{GDP}(\mu_{n_k, d_k})}(\varepsilon)$ for every $\varepsilon \ge 0$.
- `part_iv`: persistence implies a subsequence with $I_{0, d_m}(a_m, b_m) \ge c > 0$ and ordinary
  $n^{-1/2}$ shuffled scale $\mu_{n, d_m}(a_m, b_m) \ge \sqrt{c / n}$.
- `part_v_fwd`, `part_v_rev`, `part_v_decay`: non-asymptotic uniform forward/reverse bounds and
  uniform two-sided privacy decay
  $\sup_{a \neq b} \delta_{P_{n,d}^{ab}, Q_{n,d}^{ab}}(\varepsilon) \to 0$ under dilution. -/
structure DichotomyConclusions
    {X Y : ℕ → Type*} [∀ d, Finite (X d)] [∀ d, Nontrivial (X d)]
    [∀ d, Fintype (Y d)] [∀ d, DecidableEq (Y d)]
    {W : ∀ d, X d → Y d → ℝ} {ε₀ : ℝ}
    (hW : ∀ d, IsLDP (W d) ε₀) : Prop where
  /-- Part (i): dilution iff weak convergence of all pairwise LR laws to $\delta_1$. -/
  part_i :
    IsDiluting W ↔
      ∀ (a b : ∀ d, X d), (∀ d, a d ≠ b d) →
        Tendsto (fun d ↦
          toProbMeasure (lrPushforwardMeasure (W d) (hW d).isDiscreteMarkovKernel (a d) (b d)))
          atTop (𝓝 (diracProbMeasure 1))
  /-- Part (ii): persistence iff subsequential weak convergence to $\nu \neq \delta_1$ on
  $[e^{-\varepsilon_0}, e^{\varepsilon_0}]$. -/
  part_ii :
    IsPersistent W ↔
      ∃ (φ : ℕ → ℕ) (a b : ∀ m, X (φ m)) (ν : ProbabilityMeasure ℝ),
        StrictMono φ ∧ (∀ m, a m ≠ b m) ∧
        (ν : Measure ℝ) (Set.Icc (Real.exp (-ε₀)) (Real.exp ε₀))ᶜ = 0 ∧
        ν ≠ diracProbMeasure 1 ∧
        Tendsto (fun m ↦
          toProbMeasure (lrPushforwardMeasure (W (φ m))
            (hW (φ m)).isDiscreteMarkovKernel (a m) (b m)))
          atTop (𝓝 ν)
  /-- Part (iii), centered LR variance: $\mathbb{E}_{P_{n,d}}[U_{n,d}^2] = I_{0,d}(a, b) / n$. -/
  part_iii_variance :
    ∀ (d : ℕ) (a b : X d) {n : ℕ}, 1 ≤ n →
      ∑ N : ValidHist (Y := Y d) n,
        nullHistDist (W d) a n N * (canonicalCenteredLR (W d) a b N) ^ 2 =
        pairwiseChiSq (W d) a b / (n : ℝ)
  /-- Part (iii), null Berry–Esseen inequality. -/
  part_iii_berryEsseen :
    ∀ (d : ℕ) (a b : X d) (n : ℕ), 1 ≤ n → 0 < pairwiseChiSq (W d) a b →
      @kolmogorovDistToStdNormal (Finset.univ : Finset (ValidHist (Y := Y d) n)) ⊤
          (nullHistMeasure (hW d).isDiscreteMarkovKernel a n)
          (fun N ↦ canonicalStdScore (W d) a b n N.1) ≤
        berryEsseenConst * (Real.exp ε₀ - 1) / √((n : ℝ) * pairwiseChiSq (W d) a b)
  /-- Part (iii), null score CLT. -/
  part_iii_nullCLT :
    ∀ (a b : ∀ d, X d) (n d : ℕ → ℕ),
      Tendsto (fun k ↦ (n k : ℝ) * pairwiseChiSq (W (d k)) (a (d k)) (b (d k))) atTop atTop →
      @TendstoInDistribution ℕ ℝ ℝ
        (fun k ↦ (Finset.univ : Finset (ValidHist (Y := Y (d k)) (n k))))
        (fun _ ↦ ⊤) _ _ _ _
        (fun k N ↦ canonicalStdScore (W (d k)) (a (d k)) (b (d k)) (n k) N.1)
        atTop id
        (fun k ↦ nullHistMeasure (hW (d k)).isDiscreteMarkovKernel (a (d k)) (n k))
        (fun k ↦ isProbabilityMeasure_nullHistMeasure
          (hW (d k)).isDiscreteMarkovKernel (a (d k)) (n k))
        (gaussianReal 0 1) inferInstance
  /-- Part (iii), shifted alternative score CLT. -/
  part_iii_altCLT :
    ∀ (a b : ∀ d, X d) (n d : ℕ → ℕ) (i₀ : ∀ k, Fin (n k)),
      Tendsto (fun k ↦ (n k : ℝ) * pairwiseChiSq (W (d k)) (a (d k)) (b (d k))) atTop atTop →
      @TendstoInDistribution ℕ ℝ ℝ
        (fun k ↦ (Finset.univ : Finset (ValidHist (Y := Y (d k)) (n k))))
        (fun _ ↦ ⊤) _ _ _ _
        (fun k N ↦ canonicalStdScore (W (d k)) (a (d k)) (b (d k)) (n k) N.1 -
          canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k)))
        atTop id
        (fun k ↦ altHistMeasure (hW (d k)).isDiscreteMarkovKernel (a (d k)) (b (d k)) (i₀ k))
        (fun k ↦ isProbabilityMeasure_altHistMeasure
          (hW (d k)).isDiscreteMarkovKernel (a (d k)) (b (d k)) (i₀ k))
        (gaussianReal 0 1) inferInstance
  /-- Part (iii), null log-likelihood-ratio LAN. -/
  part_iii_nullLAN :
    ∀ (a b : ∀ d, X d) (n d : ℕ → ℕ),
      Tendsto (fun k ↦ (n k : ℝ) * pairwiseChiSq (W (d k)) (a (d k)) (b (d k))) atTop atTop →
      @TendstoInDistribution ℕ ℝ ℝ
        (fun k ↦ (Finset.univ : Finset (ValidHist (Y := Y (d k)) (n k))))
        (fun _ ↦ ⊤) _ _ _ _
        (fun k N ↦ (canonicalLogLR (W (d k)) (a (d k)) (b (d k)) N.1 +
          pairwiseChiSq (W (d k)) (a (d k)) (b (d k)) / (2 * (n k : ℝ))) /
          canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k)))
        atTop id
        (fun k ↦ nullHistMeasure (hW (d k)).isDiscreteMarkovKernel (a (d k)) (n k))
        (fun k ↦ isProbabilityMeasure_nullHistMeasure
          (hW (d k)).isDiscreteMarkovKernel (a (d k)) (n k))
        (gaussianReal 0 1) inferInstance
  /-- Part (iii), alternative log-likelihood-ratio LAN. -/
  part_iii_altLAN :
    ∀ (a b : ∀ d, X d) (n d : ℕ → ℕ) (i₀ : ∀ k, Fin (n k)),
      Tendsto (fun k ↦ (n k : ℝ) * pairwiseChiSq (W (d k)) (a (d k)) (b (d k))) atTop atTop →
      @TendstoInDistribution ℕ ℝ ℝ
        (fun k ↦ (Finset.univ : Finset (ValidHist (Y := Y (d k)) (n k))))
        (fun _ ↦ ⊤) _ _ _ _
        (fun k N ↦ (canonicalLogLR (W (d k)) (a (d k)) (b (d k)) N.1 -
          pairwiseChiSq (W (d k)) (a (d k)) (b (d k)) / (2 * (n k : ℝ))) /
          canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k)))
        atTop id
        (fun k ↦ altHistMeasure (hW (d k)).isDiscreteMarkovKernel (a (d k)) (b (d k)) (i₀ k))
        (fun k ↦ isProbabilityMeasure_altHistMeasure
          (hW (d k)).isDiscreteMarkovKernel (a (d k)) (b (d k)) (i₀ k))
        (gaussianReal 0 1) inferInstance
  /-- Part (iii), asymptotic GDP in binary Le Cam distance. -/
  part_iii_leCamGDP :
    ∀ (a b : ∀ d, X d) (n d : ℕ → ℕ) (i₀ : ∀ k, Fin (n k)),
      Tendsto (fun k ↦ (n k : ℝ) * pairwiseChiSq (W (d k)) (a (d k)) (b (d k))) atTop atTop →
      Tendsto (fun k ↦
        let μ := canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k))
        @binaryLeCamDist (Finset.univ : Finset (ValidHist (Y := Y (d k)) (n k))) ℝ ⊤ inferInstance
          (nullHistMeasure (hW (d k)).isDiscreteMarkovKernel (a (d k)) (n k))
          (altHistMeasure (hW (d k)).isDiscreteMarkovKernel (a (d k)) (b (d k)) (i₀ k))
          (gaussianReal (-μ ^ 2 / 2) ⟨μ ^ 2, sq_nonneg μ⟩)
          (gaussianReal (μ ^ 2 / 2) ⟨μ ^ 2, sq_nonneg μ⟩)) atTop (𝓝 0)
  /-- Part (iii), pointwise convergence of the exact one-sided privacy curve to GDP. -/
  part_iii_privacyCurve :
    ∀ (a b : ∀ d, X d) (n d : ℕ → ℕ) (i₀ : ∀ k, Fin (n k)),
      Tendsto (fun k ↦ (n k : ℝ) * pairwiseChiSq (W (d k)) (a (d k)) (b (d k))) atTop atTop →
      ∀ {ε : ℝ}, 0 ≤ ε →
      Tendsto (fun k ↦
        |oneSidedPrivacyCurve
            (nullHistDist (W (d k)) (a (d k)) (n k))
            (altHistDist (W (d k)) (a (d k)) (b (d k)) (i₀ k)) ε -
          gdpPrivacyCurve
            (canonicalGaussianScale (W (d k)) (n k) (a (d k)) (b (d k))) ε|)
        atTop (𝓝 0)
  /-- Part (iv): persistence yields a subsequence with $I_{0, d_m}(a_m, b_m) \ge c > 0$ and
  $\mu_{n, d_m}(a_m, b_m) \ge \sqrt{c / n}$. -/
  part_iv :
    IsPersistent W →
      ∃ c : ℝ, 0 < c ∧ ∃ (φ : ℕ → ℕ) (a b : ∀ m, X (φ m)),
        StrictMono φ ∧ (∀ m, a m ≠ b m) ∧
        (∀ m, c ≤ pairwiseChiSq (W (φ m)) (a m) (b m)) ∧
        (∀ n m : ℕ, √(c / (n : ℝ)) ≤ canonicalGaussianScale (W (φ m)) n (a m) (b m))
  /-- Part (v), uniform forward bound. -/
  part_v_fwd :
    ∀ (d : ℕ) {n : ℕ} (i₀ : Fin n) {ε : ℝ}, 0 < ε →
      sSup (Set.range fun p : {p : X d × X d // p.1 ≠ p.2} ↦
          oneSidedPrivacyCurve (nullHistDist (W d) p.1.1 n)
            (altHistDist (W d) p.1.1 p.1.2 i₀) ε) ≤
        maxPairwiseChiSq (W d) / ((n : ℝ) * (Real.exp ε - 1))
  /-- Part (v), uniform reverse bound. -/
  part_v_rev :
    ∀ (d : ℕ) {n : ℕ} (i₀ : Fin n) {ε : ℝ}, 0 < ε →
      sSup (Set.range fun p : {p : X d × X d // p.1 ≠ p.2} ↦
          oneSidedPrivacyCurve (altHistDist (W d) p.1.1 p.1.2 i₀)
            (nullHistDist (W d) p.1.1 n) ε) ≤
        Real.exp ε * maxPairwiseChiSq (W d) / ((n : ℝ) * (1 - Real.exp (-ε)))
  /-- Part (v), uniform two-sided privacy-curve decay to $0$ under dilution. -/
  part_v_decay :
    IsDiluting W →
      ∀ {ε : ℝ}, 0 < ε → ∀ (n : ℕ → ℕ) (hn : ∀ d, 1 ≤ n d),
        Tendsto (fun d ↦
          sSup (Set.range fun p : {p : X d × X d // p.1 ≠ p.2} ↦
            twoSidedPrivacyCurve
              (nullHistDist (W d) p.1.1 (n d))
              (altHistDist (W d) p.1.1 p.1.2 ⟨0, hn d⟩) ε))
          atTop (𝓝 0)

/-- **Sharp dichotomy by LR-law collapse** (Theorem 6.2): unified proof
of Parts (i), (ii), (iii), (iv), and (v) for any $\varepsilon_0$-LDP channel family with full
support. -/
theorem theorem_dichotomy
    {X Y : ℕ → Type*} [∀ d, Finite (X d)] [∀ d, Nontrivial (X d)]
    [∀ d, Fintype (Y d)] [∀ d, DecidableEq (Y d)]
    {W : ∀ d, X d → Y d → ℝ} {ε₀ : ℝ}
    (hW : ∀ d, IsLDP (W d) ε₀) (hpos : ∀ d, HasFullSupport (W d)) :
    DichotomyConclusions hW :=
  { part_i := isDiluting_iff_tendsto_lrPushforwardMeasure hW hpos
    part_ii := isPersistent_iff_exists_subseq_tendsto_ne_dirac hW hpos
    part_iii_variance := fun d a b {_} hn ↦
      sum_nullHistDist_mul_centered_sq (hW d).isDiscreteMarkovKernel (hpos d) a b hn
    part_iii_berryEsseen := fun d a b n hn hchi ↦
      kolmogorovDistToStdNormal_canonicalStdScore_null_le (hW d) (hpos d) a b n hn hchi
    part_iii_nullCLT := fun a b n d hnI ↦
      tendstoInDistribution_canonicalStdScore_null hW hpos a b n d hnI
    part_iii_altCLT := fun a b n d i₀ hnI ↦
      tendstoInDistribution_canonicalStdScore_sub_alt hW hpos a b n d i₀ hnI
    part_iii_nullLAN := fun a b n d hnI ↦
      tendstoInDistribution_canonicalLogLR_null hW hpos a b n d hnI
    part_iii_altLAN := fun a b n d i₀ hnI ↦
      tendstoInDistribution_canonicalLogLR_alt hW hpos a b n d i₀ hnI
    part_iii_leCamGDP := fun a b n d i₀ hnI ↦
      tendsto_binaryLeCamDist_gaussianShift hW hpos a b n d i₀ hnI
    part_iii_privacyCurve := fun a b n d i₀ hnI {_} hε ↦
      tendsto_abs_oneSidedPrivacyCurve_sub_gdpPrivacyCurve hW hpos a b n d i₀ hnI hε
    part_iv := exists_chiSq_ge_of_isPersistent hW hpos
    part_v_fwd := fun d {_} i₀ {_} hε ↦
      sSup_oneSidedPrivacyCurve_null_alt_le (hW d).isDiscreteMarkovKernel (hpos d) i₀ hε
    part_v_rev := fun d {_} i₀ {_} hε ↦
      sSup_oneSidedPrivacyCurve_alt_null_le (hW d).isDiscreteMarkovKernel (hpos d) i₀ hε
    part_v_decay := fun hdil {_} hε n hn ↦
      tendsto_sSup_twoSidedPrivacyCurve_of_isDiluting' hW hpos hdil hε n hn }

end UnifiedDichotomy

/-! ### Intended-Domain Instantiations: GRR (Diluting Pole) vs. Half-Block (Persistent Pole) -/

section IntendedDomainInstantiations

/-- The GRR channel family `fun d ↦ grrChannel (d + 2) ε₀` is diluting. -/
theorem isDiluting_grrChannel (ε₀ : ℝ) :
    IsDiluting (fun d : ℕ ↦ grrChannel (d + 2) ε₀) := by
  rw [isDiluting_iff]
  exact (tendsto_maxPairwiseChiSq_grrChannel ε₀).comp (tendsto_add_atTop_nat 2)

/-- **Intended-domain instantiation of Theorem 6.2 on Generalized Randomized Response (GRR)**:
for every $\varepsilon_0 > 0$, the growing-alphabet GRR family `fun d ↦ grrChannel (d + 2) ε₀` on
`Fin (d + 2)` satisfies `IsLDP`, `HasFullSupport`, `IsDiluting`, all five conclusions of
`theorem_dichotomy`, and uniform fixed-$\varepsilon$ two-sided shuffle privacy decay to $0$ along
any sample-size sequence $n(d) \ge 1$. -/
theorem dichotomy_grrChannel_diluting {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    let W : ∀ d : ℕ, Fin (d + 2) → Fin (d + 2) → ℝ := fun d ↦ grrChannel (d + 2) ε₀
    ∃ (hW : ∀ d, IsLDP (W d) ε₀),
      (∀ d, HasFullSupport (W d)) ∧
      IsDiluting W ∧
      DichotomyConclusions hW ∧
      (∀ {ε : ℝ}, 0 < ε → ∀ (n : ℕ → ℕ) (hn : ∀ d, 1 ≤ n d),
        Tendsto (fun d ↦
          sSup (Set.range fun p : {p : Fin (d + 2) × Fin (d + 2) // p.1 ≠ p.2} ↦
            twoSidedPrivacyCurve
              (nullHistDist (W d) p.1.1 (n d))
              (altHistDist (W d) p.1.1 p.1.2 ⟨0, hn d⟩) ε))
          atTop (𝓝 0)) := by
  let _ : ∀ d : ℕ, Nontrivial (Fin (d + 2)) :=
    fun d ↦ Fin.nontrivial_iff_two_le.mpr (by omega)
  let hW : ∀ d : ℕ, IsLDP (grrChannel (d + 2) ε₀) ε₀ :=
    fun d ↦ grrChannel_isLDP (d + 2) (by omega) hε₀.le
  have hpos : ∀ d : ℕ, HasFullSupport (grrChannel (d + 2) ε₀) :=
    fun d ↦ grrChannel_hasFullSupport (d + 2) ε₀ (by omega)
  have hdil : IsDiluting (fun d : ℕ ↦ grrChannel (d + 2) ε₀) :=
    isDiluting_grrChannel ε₀
  have hthm := theorem_dichotomy hW hpos
  exact ⟨hW, hpos, hdil, hthm, fun hε n hn ↦ hthm.part_v_decay hdil hε n hn⟩

/-- For $\varepsilon_0 > 0$, the cyclic half-block family `fun k ↦ halfBlockChannel (k + 1) ε₀`
is persistent. -/
theorem isPersistent_halfBlockChannel {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    IsPersistent (fun k : ℕ ↦ halfBlockChannel (k + 1) ε₀) := by
  rw [isPersistent_iff, limsup_maxPairwiseChiSq_halfBlockChannel hε₀.le]
  exact chiSq_bound_pos hε₀

local instance instFactOneLTZModTwoMulSucc (k : ℕ) : Fact (1 < 2 * (k + 1)) :=
  ⟨by omega⟩

/-- **Intended-domain instantiation of Theorem 6.2 on the Cyclic Half-Block Obstruction Family**:
for every $\varepsilon_0 > 0$, the growing-alphabet half-block family
`fun k ↦ halfBlockChannel (k + 1) ε₀` on `ZMod (2 * (k + 1))` satisfies `IsLDP`, `HasFullSupport`,
`IsPersistent`, all five conclusions of `theorem_dichotomy`, and possesses a positive constant
$c > 0$, a subsequence $\varphi$, and distinct pairs $a_m \neq b_m$ along which
$I_{0, 2(\varphi(m)+1)}(a_m, b_m) \ge c$ and $\mu_{n, 2(\varphi(m)+1)}(a_m, b_m) \ge \sqrt{c/n}$. -/
theorem dichotomy_halfBlockChannel_persistent {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    let W : ∀ k : ℕ, ZMod (2 * (k + 1)) → ZMod (2 * (k + 1)) → ℝ :=
      fun k ↦ halfBlockChannel (k + 1) ε₀
    ∃ (hW : ∀ k, IsLDP (W k) ε₀),
      (∀ k, HasFullSupport (W k)) ∧
      IsPersistent W ∧
      DichotomyConclusions hW ∧
      (∃ c : ℝ, 0 < c ∧ ∃ (φ : ℕ → ℕ) (a b : ∀ m, ZMod (2 * (φ m + 1))),
        StrictMono φ ∧ (∀ m, a m ≠ b m) ∧
        (∀ m, c ≤ pairwiseChiSq (W (φ m)) (a m) (b m)) ∧
        (∀ n m : ℕ, √(c / (n : ℝ)) ≤ canonicalGaussianScale (W (φ m)) n (a m) (b m))) := by
  let hW : ∀ k : ℕ, IsLDP (halfBlockChannel (k + 1) ε₀) ε₀ :=
    fun k ↦ halfBlockChannel_isLDP (k + 1) hε₀.le
  have hpos : ∀ k : ℕ, HasFullSupport (halfBlockChannel (k + 1) ε₀) :=
    fun k ↦ halfBlockChannel_hasFullSupport (k + 1) ε₀
  have hper : IsPersistent (fun k : ℕ ↦ halfBlockChannel (k + 1) ε₀) :=
    isPersistent_halfBlockChannel hε₀
  have hthm := theorem_dichotomy hW hpos
  exact ⟨hW, hpos, hper, hthm, hthm.part_iv hper⟩

end IntendedDomainInstantiations

end Papers.arxiv_2603_18080
