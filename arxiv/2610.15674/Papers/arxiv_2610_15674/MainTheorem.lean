module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Zhong Zhuang, "Coprime pairs
   with equal sum of divisors, assuming smooth shifted primes", arXiv:2610.15674,
   https://arxiv.org/abs/2610.15674. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15674.Defs
public import Papers.arxiv_2610_15674.GcdRemoval

/-!
# Main Conditional Reduction for Erdős Problem #824

This module formalizes under standard Lean axioms the asymptotic parameter analysis and main
conditional theorems of Shisheng Li and Zhong Zhuang, *Coprime pairs with equal sum of divisors,
assuming smooth shifted primes* (`arXiv:2610.15674v1`), proving that smooth shifted prime
hypotheses for prime successors $p + 1$ yield lower bounds on the counts $h^{\mathrm{sf}}(x)$ and
$h(x)$ of squarefree and unrestricted coprime pairs $1 \le a < b < x$ with equal sum of divisors
$\sigma_1(a) = \sigma_1(b)$:
* the step count `Papers.arxiv_2610_15674.reductionStepCount`
  ($k = \lfloor \log x / \log(5 (\log x)^B + 1) \rfloor_+$), its size bounds
  $(5 (\log x)^B + 1)^k \le x$ and $k \le \log x$, the asymptotic equivalence
  $k / (\log x / (B \log \log x)) \to 1$, the binomial logarithm lower bound
  $\log \binom{M}{k} \ge k \log \log x \cdot (B(1 - \eta) - 1)$, and the sublinear smooth-count
  bound $\log |\mathcal{S}(x, (\log x)^\beta)| / \log x \to 0$ for every $\beta < 1$;
* the explicit-parameter reduction under `HypothesisAPlus` for $0 < \varepsilon < 1$ and
  $B \ge 8 / \varepsilon$ ($\eta = \varepsilon / 16$, $\delta = 1 / (2 B)$), together with the full
  statement of the main conditional theorem (`main_theorem_of_hypothesisAPlus`) for all
  $\varepsilon > 0$ on both $h^{\mathrm{sf}}(x)$ and $h(x)$, the conditional resolution of
  `Nat.ErdosProblem824`, and the logarithmic exponent limits
  $\log h^{\mathrm{sf}}(x) / \log x \to 2$ and $\log h(x) / \log x \to 2$;
* corollaries under Erdős's smooth shifted primes conjectures
  (`Nat.SmoothShiftedPrimesUpToConjectureFor (-1)` and `Nat.SmoothShiftedPrimesConjecture`), the
  integer-cutoff theorem `Papers.arxiv_2610_15674.erdos824_of_smoothSuccessorWeak` under
  `SmoothSuccessorHypWeak` (and its squarefree counterpart), and the conditional
  consequences of the unverified smooth-successor claim `WeightedDilationSuccessorClaim`;
* Pollack and Pomerance's fixed-$\theta$ conditional reduction
  (`Papers.arxiv_2610_15674.pollack_pomerance_reduction` and
  `pollack_pomerance_reduction_of_div_log_rpow`): if $\theta > 1$ admits at least
  $y^{\theta - o(1)}$ (in particular $c y^\theta / (\log y)^C$) primes $p \le y^\theta$ with
  $P^+(p + 1) \le y$, then $h^{\mathrm{sf}}(x) > x^{(2 - \varepsilon)(1 - 1 / \theta)}$ for every
  fixed $\varepsilon > 0$, recovering `Nat.ErdosProblem824` if every $\theta > 1$ is admissible.

## Main declarations

- `Papers.arxiv_2610_15674.reductionStepCount`, `Papers.arxiv_2610_15674.pow_reductionStepCount_le`,
  `reductionStepCount_le_log`, `tendsto_reductionStepCount_div`,
  `Papers.arxiv_2610_15674.mul_log_log_le_log_choose_reductionStepCount`,
  `tendsto_log_card_smoothUpToReal_rpow_log_div_log`: step-count bounds and asymptotics,
  binomial logarithm lower bound, and sublinear smooth-integer logarithm growth
- `Papers.arxiv_2610_15674.exists_rpow_lt_squarefreeCountReal_of_hypothesisAPlus_of_ge`,
  `Papers.arxiv_2610_15674.exists_rpow_lt_squarefreeEqualSigmaCoprimeCountReal_of_hypothesisAPlus`,
  `Papers.arxiv_2610_15674.exists_rpow_lt_equalSigmaCoprimeCountReal_of_hypothesisAPlus`,
  `main_theorem_of_hypothesisAPlus`, `erdosProblem824_of_hypothesisAPlus`:
  conditional $x^{2 - \varepsilon}$ lower bounds for squarefree and unrestricted coprime
  equal-$\sigma_1$ pairs under Hypothesis $\mathrm{A}^+$
- `Papers.arxiv_2610_15674.erdosProblem824_of_smoothShiftedPrimesUpToConjectureFor`,
  `Papers.arxiv_2610_15674.erdosProblem824_of_smoothShiftedPrimesConjecture`,
  `Papers.arxiv_2610_15674.erdos824_of_smoothSuccessorWeak`,
  `exists_nat_rpow_lt_squarefreeEqualSigmaCoprimeCount_of_smoothSuccessorWeak`,
  `Papers.arxiv_2610_15674.erdosProblem824_of_weightedDilationSuccessorClaim`,
  `tendsto_log_equalSigmaCoprimeCountReal_div_log_of_weightedDilationSuccessorClaim`:
  conjecture corollaries, integer-cutoff formulations, and conditional consequences of
  `WeightedDilationSuccessorClaim`
- `Papers.arxiv_2610_15674.pollack_pomerance_reduction`,
  `Papers.arxiv_2610_15674.pollack_pomerance_reduction_equalSigmaCoprimeCountReal`,
  `Papers.arxiv_2610_15674.pollack_pomerance_reduction_of_div_log_rpow`,
  `erdosProblem824_of_forall_one_lt_smoothShiftedPrimes`: Pollack–Pomerance fixed-$\theta$
  reduction and unbounded-$\theta$ implication to `Nat.ErdosProblem824`

## Source correspondence

Corresponds to `erdos824.tex` (`arXiv:2610.15674v1`):
- Section 1, Pollack–Pomerance fixed-$\theta$ reduction and unbounded-$\theta$ remark
  (`erdos824.tex`, line 41):
  `Papers.arxiv_2610_15674.pollack_pomerance_reduction`,
  `Papers.arxiv_2610_15674.pollack_pomerance_reduction_equalSigmaCoprimeCountReal`,
  `Papers.arxiv_2610_15674.pollack_pomerance_reduction_of_div_log_rpow`,
  `Papers.arxiv_2610_15674.erdosProblem824_of_forall_one_lt_smoothShiftedPrimes`
- Section 1, Theorem 1.3 (`\label{thm:main}`, `erdos824.tex`, lines 59–61):
  `Papers.arxiv_2610_15674.exists_rpow_lt_squarefreeEqualSigmaCoprimeCountReal_of_hypothesisAPlus`,
  `Papers.arxiv_2610_15674.exists_rpow_lt_equalSigmaCoprimeCountReal_of_hypothesisAPlus`,
  `Papers.arxiv_2610_15674.main_theorem_of_hypothesisAPlus`,
  `Papers.arxiv_2610_15674.erdosProblem824_of_hypothesisAPlus`,
  `Papers.arxiv_2610_15674.tendsto_log_squarefreeCountReal_div_log_of_hypothesisAPlus`,
  `Papers.arxiv_2610_15674.tendsto_log_equalSigmaCoprimeCountReal_div_log_of_hypothesisAPlus`,
  `Papers.arxiv_2610_15674.erdosProblem824_of_smoothShiftedPrimesUpToConjectureFor`,
  `Papers.arxiv_2610_15674.erdosProblem824_of_smoothShiftedPrimesConjecture`
- Section 1, Corollary 1.5 (`erdos824.tex`, lines 69–71):
  `Papers.arxiv_2610_15674.erdosProblem824_of_weightedDilationSuccessorClaim`,
  `tendsto_log_equalSigmaCoprimeCountReal_div_log_of_weightedDilationSuccessorClaim`
- Section 3 (`\label{sec:reduction}`, `\label{eq:k}`, `\label{eq:N}`, `\label{eq:U}`,
  `erdos824.tex`, lines 83–125):
  `Papers.arxiv_2610_15674.reductionStepCount`, `Papers.arxiv_2610_15674.reductionStepCount_def`,
  `pow_reductionStepCount_le`, `reductionStepCount_le_log`,
  `Papers.arxiv_2610_15674.tendsto_reductionStepCount_div`,
  `Papers.arxiv_2610_15674.mul_log_log_le_log_choose_reductionStepCount`,
  `Papers.arxiv_2610_15674.tendsto_log_card_smoothUpToReal_rpow_log_div_log`,
  `Papers.arxiv_2610_15674.exists_rpow_lt_squarefreeCountReal_of_hypothesisAPlus_of_ge`
- Section 4 (`\label{sec:lean}`, `erdos824.tex`, lines 144–146):
  `Papers.arxiv_2610_15674.erdos824_of_smoothSuccessorWeak`,
  `exists_nat_rpow_lt_squarefreeEqualSigmaCoprimeCount_of_smoothSuccessorWeak`
-/

@[expose] public section

namespace Papers.arxiv_2610_15674

/-! ### Parameter Step Count and Asymptotic Estimates -/

section ParameterAsymptotics

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hprod : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hexp_half_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hhalf (Real.exp_pos (1 / 2 : ℝ)).le
    linarith
  have hexp1 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]
    norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma exp_one_le_and_one_le_log_log_of_ge {x : ℝ}
    (hx : Real.exp (Real.exp 1) ≤ x) :
    Real.exp 1 ≤ x ∧ 1 ≤ Real.log x ∧ 1 ≤ Real.log (Real.log x) := by
  have hL_ge : Real.exp 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
  have hexp1 : Real.exp 1 ≤ x :=
    (Real.exp_le_exp.mpr (Real.one_le_exp zero_le_one)).trans hx
  refine ⟨hexp1, (Real.one_le_exp zero_le_one).trans hL_ge, ?_⟩
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hL_ge

private lemma card_smoothUpToReal_ge_one {x : ℝ} (hx : 1 ≤ x) (z : ℝ) :
    (1 : ℝ) ≤ (Nat.smoothUpToReal x z).card := by
  have h1 : 1 ∈ Nat.smoothUpToReal x z :=
    Nat.mem_smoothUpToReal_iff_prime_dvd.mpr
      ⟨le_rfl, by exact_mod_cast hx, fun p hp hpd ↦ (hp.not_dvd_one hpd).elim⟩
  exact_mod_cast Finset.card_pos.mpr ⟨1, h1⟩

/-- The step count $k = \lfloor \log x / \log(5 (\log x)^B + 1) \rfloor_+$ in the prime-product
family construction at parameter $B$ and cutoff $x$. -/
noncomputable def reductionStepCount (B x : ℝ) : ℕ :=
  ⌊Real.log x / Real.log (5 * (Real.log x) ^ B + 1)⌋₊

/-- Explicit definition of `Papers.arxiv_2610_15674.reductionStepCount`. -/
theorem reductionStepCount_def (B x : ℝ) :
    reductionStepCount B x = ⌊Real.log x / Real.log (5 * (Real.log x) ^ B + 1)⌋₊ :=
  rfl

/-- For $B > 0$ and $x \ge e$, $(5 (\log x)^B + 1)^{\mathrm{reductionStepCount}(B, x)} \le x$. -/
theorem pow_reductionStepCount_le {B x : ℝ} (hB : 0 < B) (hx : Real.exp 1 ≤ x) :
    (5 * (Real.log x) ^ B + 1) ^ reductionStepCount B x ≤ x := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hL1 : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have hLB1 : 1 ≤ (Real.log x) ^ B := Real.one_le_rpow hL1 hB.le
  have hbase_gt1 : 1 < 5 * (Real.log x) ^ B + 1 := by linarith
  have hbase_pos : 0 < 5 * (Real.log x) ^ B + 1 := by linarith
  have hlog_pos : 0 < Real.log (5 * (Real.log x) ^ B + 1) := Real.log_pos hbase_gt1
  have hdiv_nonneg : 0 ≤ Real.log x / Real.log (5 * (Real.log x) ^ B + 1) :=
    div_nonneg (zero_le_one.trans hL1) hlog_pos.le
  have hk_mul_le :
      (reductionStepCount B x : ℝ) * Real.log (5 * (Real.log x) ^ B + 1) ≤ Real.log x := by
    rw [reductionStepCount_def, ← le_div_iff₀ hlog_pos]
    exact Nat.floor_le hdiv_nonneg
  calc
    (5 * (Real.log x) ^ B + 1) ^ reductionStepCount B x
      = Real.exp (Real.log ((5 * (Real.log x) ^ B + 1) ^ reductionStepCount B x)) :=
        (Real.exp_log (pow_pos hbase_pos _)).symm
    _ = Real.exp ((reductionStepCount B x : ℝ) * Real.log (5 * (Real.log x) ^ B + 1)) := by
        rw [Real.log_pow]
    _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr hk_mul_le
    _ = x := Real.exp_log hx_pos

/-- For $B > 0$ and $x \ge e$, `reductionStepCount B x` is at most $\log x$. -/
theorem reductionStepCount_le_log {B x : ℝ} (hB : 0 < B) (hx : Real.exp 1 ≤ x) :
    (reductionStepCount B x : ℝ) ≤ Real.log x := by
  have hL1 : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have hLB1 : 1 ≤ (Real.log x) ^ B := Real.one_le_rpow hL1 hB.le
  have hexp_le_base : Real.exp 1 ≤ 5 * (Real.log x) ^ B + 1 := by
    linarith [exp_one_le_four]
  have hlog_ge1 : 1 ≤ Real.log (5 * (Real.log x) ^ B + 1) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp_le_base
  have hdiv_nonneg : 0 ≤ Real.log x / Real.log (5 * (Real.log x) ^ B + 1) :=
    div_nonneg (zero_le_one.trans hL1) (zero_lt_one.trans_le hlog_ge1).le
  calc
    (reductionStepCount B x : ℝ)
      ≤ Real.log x / Real.log (5 * (Real.log x) ^ B + 1) := by
        rw [reductionStepCount_def]
        exact Nat.floor_le hdiv_nonneg
    _ ≤ Real.log x / 1 :=
        div_le_div_of_nonneg_left (zero_le_one.trans hL1) zero_lt_one hlog_ge1
    _ = Real.log x := div_one _

private lemma reductionStepCount_le_div_log_log {B x : ℝ} (hB : 0 < B)
    (hx : Real.exp (Real.exp 1) ≤ x) :
    (reductionStepCount B x : ℝ) ≤ Real.log x / (B * Real.log (Real.log x)) := by
  rcases exp_one_le_and_one_le_log_log_of_ge hx with ⟨_, hL1, hlogL1⟩
  set L : ℝ := Real.log x
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hA_pos : 0 < B * Real.log L := mul_pos hB (lt_of_lt_of_le zero_lt_one hlogL1)
  have hD_ge : B * Real.log L ≤ Real.log (5 * L ^ B + 1) := by
    have hLB1 : 1 ≤ L ^ B := Real.one_le_rpow hL1 hB.le
    have hle : L ^ B ≤ 5 * L ^ B + 1 := by linarith
    simpa only [Real.log_rpow hL_pos, mul_comm] using
      Real.log_le_log (Real.rpow_pos_of_pos hL_pos B) hle
  have hD_pos : 0 < Real.log (5 * L ^ B + 1) := lt_of_lt_of_le hA_pos hD_ge
  rw [reductionStepCount_def]
  exact (Nat.floor_le (div_nonneg hL_pos.le hD_pos.le)).trans
    (div_le_div_of_nonneg_left hL_pos.le hA_pos hD_ge)

/-- Asymptotic formula for `reductionStepCount`: for fixed $B > 0$,
`reductionStepCount B x / (log x / (B * log (log x))) → 1` as $x \to \infty$. -/
theorem tendsto_reductionStepCount_div {B : ℝ} (hB : 0 < B) :
    Filter.Tendsto
      (fun x : ℝ ↦
        (reductionStepCount B x : ℝ) / (Real.log x / (B * Real.log (Real.log x))))
      Filter.atTop (nhds 1) := by
  have hloglog : Filter.Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hterm1 :
      Filter.Tendsto (fun x : ℝ ↦ Real.log 6 / (B * Real.log (Real.log x)))
        Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop hB hloglog)
  have hterm2 :
      Filter.Tendsto (fun x : ℝ ↦ 2 * B * (Real.log x) ^ (-(1 / 2 : ℝ)))
        Filter.atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        Real.tendsto_log_atTop).const_mul (2 * B)
  have hlow :
      Filter.Tendsto
        (fun x : ℝ ↦
          1 - Real.log 6 / (B * Real.log (Real.log x)) -
            2 * B * (Real.log x) ^ (-(1 / 2 : ℝ)))
        Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hterm1).sub hterm2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (Real.exp (Real.exp 1))] with x hx
    rcases exp_one_le_and_one_le_log_log_of_ge hx with ⟨_, hL1, hlogL1⟩
    set L : ℝ := Real.log x
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
    have hA_pos : 0 < B * Real.log L := mul_pos hB (lt_of_lt_of_le zero_lt_one hlogL1)
    have hLB1 : 1 ≤ L ^ B := Real.one_le_rpow hL1 hB.le
    set D : ℝ := Real.log (5 * L ^ B + 1)
    have hD_ge : B * Real.log L ≤ D := by
      have hle : L ^ B ≤ 5 * L ^ B + 1 := by linarith
      simpa only [D, Real.log_rpow hL_pos, mul_comm] using
        Real.log_le_log (Real.rpow_pos_of_pos hL_pos B) hle
    have hD_pos : 0 < D := lt_of_lt_of_le hA_pos hD_ge
    have hD_le : D ≤ B * Real.log L + Real.log 6 := by
      have hle : 5 * L ^ B + 1 ≤ 6 * L ^ B := by linarith
      calc
        D ≤ Real.log (6 * L ^ B) := Real.log_le_log (by positivity) hle
        _ = Real.log 6 + Real.log (L ^ B) :=
          Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hL_pos B).ne'
        _ = B * Real.log L + Real.log 6 := by rw [Real.log_rpow hL_pos]; ring
    set q : ℝ := L / (B * Real.log L)
    have hq_pos : 0 < q := div_pos hL_pos hA_pos
    have hfloor_ge : L / D - 1 ≤ (reductionStepCount B x : ℝ) := by
      rw [reductionStepCount_def]
      exact (Nat.sub_one_lt_floor (L / D)).le
    have hdiv_ge : (B * Real.log L) / D - 1 / q ≤ (reductionStepCount B x : ℝ) / q := by
      have h1 : (L / D - 1) / q ≤ (reductionStepCount B x : ℝ) / q :=
        div_le_div_of_nonneg_right hfloor_ge hq_pos.le
      have h2 : (L / D) / q = (B * Real.log L) / D := by
        dsimp only [q]
        field_simp [hL_pos.ne', hA_pos.ne', hD_pos.ne']
      rwa [sub_div, h2] at h1
    have hratio_ge : 1 - Real.log 6 / (B * Real.log L) ≤ (B * Real.log L) / D := by
      rcases le_or_gt (B * Real.log L) (Real.log 6) with hle6 | hgt6
      · have hle0 : 1 - Real.log 6 / (B * Real.log L) ≤ 0 := by
          have h1 : 1 ≤ Real.log 6 / (B * Real.log L) := (one_le_div hA_pos).mpr hle6
          linarith
        exact hle0.trans (div_nonneg hA_pos.le hD_pos.le)
      · rw [le_div_iff₀ hD_pos]
        have hsub_pos : 0 < B * Real.log L - Real.log 6 := sub_pos.mpr hgt6
        have hrew :
            1 - Real.log 6 / (B * Real.log L) =
              (B * Real.log L - Real.log 6) / (B * Real.log L) := by
          field_simp [hA_pos.ne']
        rw [hrew, div_mul_eq_mul_div, div_le_iff₀ hA_pos]
        have hmul_D :
            (B * Real.log L - Real.log 6) * D ≤
              (B * Real.log L - Real.log 6) * (B * Real.log L + Real.log 6) :=
          mul_le_mul_of_nonneg_left hD_le hsub_pos.le
        nlinarith [sq_nonneg (Real.log 6)]
    have hinv_q_le : 1 / q ≤ 2 * B * L ^ (-(1 / 2 : ℝ)) := by
      have hlogL_le : Real.log L ≤ 2 * L ^ (1 / 2 : ℝ) := by
        linarith [Real.log_le_rpow_div hL_pos.le (by norm_num : (0 : ℝ) < 1 / 2)]
      have h1q : 1 / q = B * Real.log L / L := by
        dsimp only [q]
        field_simp [hL_pos.ne', hA_pos.ne']
      rw [h1q, div_le_iff₀ hL_pos]
      have hL_split : L ^ (-(1 / 2 : ℝ)) * L = L ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add_one hL_pos.ne']
        norm_num
      calc
        B * Real.log L ≤ B * (2 * L ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogL_le hB.le
        _ = 2 * B * (L ^ (-(1 / 2 : ℝ)) * L) := by rw [hL_split]; ring
        _ = 2 * B * L ^ (-(1 / 2 : ℝ)) * L := by ring
    linarith
  · filter_upwards [Filter.eventually_ge_atTop (Real.exp (Real.exp 1))] with x hx
    rcases exp_one_le_and_one_le_log_log_of_ge hx with ⟨_, hL1, hlogL1⟩
    have hL_pos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hL1
    have hA_pos : 0 < B * Real.log (Real.log x) := mul_pos hB (lt_of_lt_of_le zero_lt_one hlogL1)
    exact (div_le_one (div_pos hL_pos hA_pos)).mpr (reductionStepCount_le_div_log_log hB hx)

/-- Binomial logarithm lower bound: when $B > 0$, $B (1 - \eta) \ge 1$, $x \ge e$,
$1 \le k \le M$ for $k = \mathrm{reductionStepCount}(B, x)$, and $M \ge (\log x)^{B(1 - \eta)}$,
$\log \binom{M}{k} \ge k \log(\log x) \cdot (B(1 - \eta) - 1)$. -/
theorem mul_log_log_le_log_choose_reductionStepCount {B η x : ℝ} {M : ℕ} (hB : 0 < B)
    (hBη : 1 ≤ B * (1 - η)) (hx : Real.exp 1 ≤ x) (hk1 : 1 ≤ reductionStepCount B x)
    (hkM : reductionStepCount B x ≤ M)
    (hM : (Real.log x) ^ (B * (1 - η)) ≤ (M : ℝ)) :
    (reductionStepCount B x : ℝ) * Real.log (Real.log x) * (B * (1 - η) - 1) ≤
      Real.log (M.choose (reductionStepCount B x) : ℝ) := by
  set L : ℝ := Real.log x
  set k : ℕ := reductionStepCount B x
  have hL1 : 1 ≤ L := by
    simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk_le_L : (k : ℝ) ≤ L := reductionStepCount_le_log hB hx
  have hγ_nonneg : 0 ≤ B * (1 - η) - 1 := sub_nonneg.mpr hBη
  have hrpow_div : L ^ (B * (1 - η) - 1) ≤ (M : ℝ) / k := by
    rw [le_div_iff₀ hk_pos]
    calc
      L ^ (B * (1 - η) - 1) * (k : ℝ)
        ≤ L ^ (B * (1 - η) - 1) * L :=
          mul_le_mul_of_nonneg_left hk_le_L (Real.rpow_nonneg hL_pos.le _)
      _ = L ^ (B * (1 - η)) := by
          rw [← Real.rpow_add_one hL_pos.ne']
          ring_nf
      _ ≤ (M : ℝ) := hM
  have hpow_le : (L ^ (B * (1 - η) - 1)) ^ k ≤ (M.choose k : ℝ) :=
    (pow_le_pow_left₀ (zero_le_one.trans (Real.one_le_rpow hL1 hγ_nonneg)) hrpow_div k).trans
      (div_pow_le_choose hk1 hkM)
  have hpow_pos : 0 < (L ^ (B * (1 - η) - 1)) ^ k :=
    pow_pos (Real.rpow_pos_of_pos hL_pos _) k
  calc
    (k : ℝ) * Real.log L * (B * (1 - η) - 1)
      = Real.log ((L ^ (B * (1 - η) - 1)) ^ k) := by
          rw [Real.log_pow, Real.log_rpow hL_pos]
          ring
    _ ≤ Real.log (M.choose k : ℝ) := Real.log_le_log hpow_pos hpow_le

/-- For every fixed $\beta < 1$, the count $|\mathcal{S}(x, (\log x)^\beta)|$ of
$(\log x)^\beta$-smooth integers in $[1, x]$ satisfies
$\log |\mathcal{S}(x, (\log x)^\beta)| / \log x \to 0$ as $x \to \infty$. -/
theorem tendsto_log_card_smoothUpToReal_rpow_log_div_log {β : ℝ} (hβ : β < 1) :
    Filter.Tendsto
      (fun x : ℝ ↦
        Real.log ((Nat.smoothUpToReal x ((Real.log x) ^ β)).card : ℝ) / Real.log x)
      Filter.atTop (nhds 0) := by
  set γ : ℝ := (1 - β) / 2
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := 1 + 1 / Real.log 2
  have hC_pos : 0 < C := by positivity
  set K : ℝ := C ^ γ / γ
  have hupper :
      Filter.Tendsto (fun x : ℝ ↦ K * (Real.log x) ^ (-γ)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop hγ_pos).comp Real.tendsto_log_atTop).const_mul K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with x hx
    have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx
    have hL1 : 1 ≤ Real.log x := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
    exact div_nonneg (Real.log_nonneg (card_smoothUpToReal_ge_one hx1 _)) (zero_le_one.trans hL1)
  · filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with x hx
    set L : ℝ := Real.log x
    have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx
    have hL1 : 1 ≤ L := by
      simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
    have hz_nonneg : 0 ≤ L ^ β := Real.rpow_nonneg hL_pos.le β
    have hcard_pos : (0 : ℝ) < (Nat.smoothUpToReal x (L ^ β)).card :=
      lt_of_lt_of_le zero_lt_one (card_smoothUpToReal_ge_one hx1 (L ^ β))
    have hu_pos : 0 < 1 + L / Real.log 2 := by positivity
    have hu_le : 1 + L / Real.log 2 ≤ C * L := by
      calc
        1 + L / Real.log 2 ≤ L + L / Real.log 2 := by linarith
        _ = C * L := by dsimp only [C]; ring
    have hlog_u : Real.log (1 + L / Real.log 2) ≤ K * L ^ γ := by
      calc
        Real.log (1 + L / Real.log 2)
          ≤ (1 + L / Real.log 2) ^ γ / γ := Real.log_le_rpow_div hu_pos.le hγ_pos
        _ ≤ (C * L) ^ γ / γ :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow hu_pos.le hu_le hγ_pos.le) hγ_pos.le
        _ = K * L ^ γ := by
          rw [Real.mul_rpow hC_pos.le hL_pos.le]
          dsimp only [K]
          ring
    rw [div_le_iff₀ hL_pos]
    have hL_exp : L ^ β * L ^ γ = L ^ (-γ) * L := by
      rw [← Real.rpow_add hL_pos, ← Real.rpow_add_one hL_pos.ne']
      congr 1
      dsimp only [γ]
      ring
    calc
      Real.log ((Nat.smoothUpToReal x (L ^ β)).card : ℝ)
        ≤ Real.log ((1 + L / Real.log 2) ^ (L ^ β)) :=
          Real.log_le_log hcard_pos (card_smoothUpToReal_le_one_add_log_div_log_two_rpow hx1
            hz_nonneg)
      _ = L ^ β * Real.log (1 + L / Real.log 2) := Real.log_rpow hu_pos _
      _ ≤ L ^ β * (K * L ^ γ) := mul_le_mul_of_nonneg_left hlog_u hz_nonneg
      _ = K * (L ^ β * L ^ γ) := by ring
      _ = K * L ^ (-γ) * L := by rw [hL_exp]; ring

end ParameterAsymptotics

/-! ### Unified Parametric Asymptotic Core -/

section ParametricCore

private lemma eventually_log_add_log_smooth_div_log_lt {β : ℝ} (c₀ : ℝ) {r : ℝ} (hr : 0 < r)
    (hlogU :
      Filter.Tendsto
        (fun x : ℝ ↦
          Real.log ((Nat.smoothUpToReal x ((Real.log x) ^ β)).card : ℝ) / Real.log x)
        Filter.atTop (nhds 0)) :
    ∀ᶠ x : ℝ in Filter.atTop,
      c₀ / Real.log x +
          Real.log ((Nat.smoothUpToReal x ((Real.log x) ^ β)).card : ℝ) / Real.log x <
        r := by
  have hsum :
      Filter.Tendsto
        (fun x : ℝ ↦
          c₀ / Real.log x +
            Real.log ((Nat.smoothUpToReal x ((Real.log x) ^ β)).card : ℝ) / Real.log x)
        Filter.atTop (nhds 0) := by
    simpa only [add_zero] using (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add hlogU
  exact (tendsto_order.mp hsum).2 r hr

private lemma eventually_two_pow_mul_div_pow_mul_smooth_le_one {β B η₀ η₁ : ℝ}
    (hlogU :
      Filter.Tendsto
        (fun x : ℝ ↦
          Real.log ((Nat.smoothUpToReal x ((Real.log x) ^ β)).card : ℝ) / Real.log x)
        Filter.atTop (nhds 0))
    (hB : 0 < B) (hBη : 1 < B * (1 - η₀)) (hη₁ : 0 < η₁)
    (hcard :
      ∀ᶠ x : ℝ in Filter.atTop,
        (Real.log x) ^ (B * (1 - η₀)) ≤
          ((Nat.smoothShiftedPrimesUpTo (-1) (5 * (Real.log x) ^ B)
            ((Real.log x) ^ β)).card : ℝ)) :
    ∀ᶠ x : ℝ in Filter.atTop,
      let L := Real.log x
      let P := Nat.smoothShiftedPrimesUpTo (-1) (5 * L ^ B) (L ^ β)
      let k := reductionStepCount B x
      let t := ⌈η₁ * (k : ℝ)⌉₊
      2 * k ≤ P.card ∧
        (2 : ℝ) ^ k * (2 * (k : ℝ) / P.card) ^ t *
          (2 * ((Nat.smoothUpToReal x (L ^ β)).card : ℝ)) ≤ 1 := by
  set γ : ℝ := B * (1 - η₀) - 1
  have hγ_pos : 0 < γ := sub_pos.mpr hBη
  set c : ℝ := η₁ * γ / (4 * B)
  have hc_pos : 0 < c := by positivity
  have hk_ratio :=
    (tendsto_order.mp (tendsto_reductionStepCount_div hB)).1 (1 / 2) (by norm_num)
  have hloglog : Filter.Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hk_log2 :
      ∀ᶠ x : ℝ in Filter.atTop, Real.log 2 / (B * Real.log (Real.log x)) < c / 3 :=
    (tendsto_order.mp
      (tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop hB hloglog))).2
      (c / 3) (by positivity)
  have hU_term :=
    eventually_log_add_log_smooth_div_log_lt (Real.log 2) (show 0 < c / 3 by positivity) hlogU
  have hL_rpow : ∀ᶠ x : ℝ in Filter.atTop, 4 ≤ (Real.log x) ^ (γ / 2) :=
    ((tendsto_rpow_atTop (half_pos hγ_pos)).comp Real.tendsto_log_atTop).eventually_ge_atTop 4
  filter_upwards [Filter.eventually_ge_atTop (Real.exp (Real.exp 1)), hcard, hk_ratio, hk_log2,
    hU_term, hL_rpow] with x hx hMx hk_half hk_c hU_c hL4
  dsimp only
  rcases exp_one_le_and_one_le_log_log_of_ge hx with ⟨hx_exp1, hL1, hlogL1⟩
  set L : ℝ := Real.log x
  set P : Finset ℕ := Nat.smoothShiftedPrimesUpTo (-1) (5 * L ^ B) (L ^ β)
  set k : ℕ := reductionStepCount B x
  set t : ℕ := ⌈η₁ * (k : ℝ)⌉₊
  set U : ℝ := ((Nat.smoothUpToReal x (L ^ β)).card : ℝ)
  have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx_exp1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hlogL_pos : 0 < Real.log L := lt_of_lt_of_le zero_lt_one hlogL1
  have hk_le_L : (k : ℝ) ≤ L := reductionStepCount_le_log hB hx_exp1
  have hM_split : L * L ^ γ ≤ (P.card : ℝ) := by
    have heq : L * L ^ γ = L ^ (B * (1 - η₀)) := by
      calc
        L * L ^ γ = L ^ (1 : ℝ) * L ^ γ := by rw [Real.rpow_one]
        _ = L ^ (1 + γ) := (Real.rpow_add hL_pos 1 γ).symm
        _ = L ^ (B * (1 - η₀)) := by dsimp only [γ]; ring_nf
    exact heq.trans_le hMx
  have hγ_split : L ^ γ = L ^ (γ / 2) * L ^ (γ / 2) := by
    rw [← Real.rpow_add hL_pos]
    ring_nf
  have h2k_mul : 2 * (k : ℝ) * L ^ (γ / 2) ≤ (P.card : ℝ) := by
    have h2_le : 2 * L ^ (γ / 2) ≤ L ^ γ := by
      rw [hγ_split]
      nlinarith
    calc
      2 * (k : ℝ) * L ^ (γ / 2)
        = (k : ℝ) * (2 * L ^ (γ / 2)) := by ring
      _ ≤ L * (2 * L ^ (γ / 2)) := mul_le_mul_of_nonneg_right hk_le_L (by positivity)
      _ ≤ L * L ^ γ := mul_le_mul_of_nonneg_left h2_le hL_pos.le
      _ ≤ (P.card : ℝ) := hM_split
  have h2k_le_M : 2 * k ≤ P.card := by
    have hcast : ((2 * k : ℕ) : ℝ) ≤ (P.card : ℝ) := by
      push_cast
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact Nat.cast_le.mp hcast
  have hM_pos : (0 : ℝ) < P.card := by
    have h1_le_γ : 1 ≤ L ^ γ := Real.one_le_rpow hL1 hγ_pos.le
    linarith [mul_le_mul hL1 h1_le_γ zero_le_one hL_pos.le]
  have hratio_le : 2 * (k : ℝ) / P.card ≤ L ^ (-(γ / 2)) := by
    rw [div_le_iff₀ hM_pos, Real.rpow_neg hL_pos.le,
      le_inv_mul_iff₀ (Real.rpow_pos_of_pos hL_pos _), mul_comm]
    exact h2k_mul
  have hpow_t_le : (2 * (k : ℝ) / P.card) ^ t ≤ Real.exp (-c * L) := by
    have ht_ge : η₁ * (k : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
    have hk_lb : L / (2 * B * Real.log L) < (k : ℝ) := by
      have hq_pos : 0 < L / (B * Real.log L) := by positivity
      have h1 := (lt_div_iff₀ hq_pos).mp hk_half
      calc
        L / (2 * B * Real.log L) = (1 / 2) * (L / (B * Real.log L)) := by ring
        _ < (k : ℝ) := h1
    have hk_logL : L / (2 * B) < (k : ℝ) * Real.log L := by
      have h1 := mul_lt_mul_of_pos_right hk_lb hlogL_pos
      have h2 : L / (2 * B * Real.log L) * Real.log L = L / (2 * B) := by
        field_simp [hB.ne', hlogL_pos.ne']
      rwa [h2] at h1
    have hexp_le : Real.log L * (-(γ / 2) * (t : ℝ)) ≤ -c * L := by
      have h1 : η₁ * (γ / 2) * (k : ℝ) ≤ (γ / 2) * (t : ℝ) := by
        calc
          η₁ * (γ / 2) * (k : ℝ) = (γ / 2) * (η₁ * (k : ℝ)) := by ring
          _ ≤ (γ / 2) * (t : ℝ) := mul_le_mul_of_nonneg_left ht_ge (half_pos hγ_pos).le
      have h2 : c * L < (η₁ * (γ / 2)) * ((k : ℝ) * Real.log L) := by
        have hmul := mul_lt_mul_of_pos_left hk_logL (mul_pos hη₁ (half_pos hγ_pos))
        have heq : (η₁ * (γ / 2)) * (L / (2 * B)) = c * L := by
          dsimp only [c]
          ring
        rwa [heq] at hmul
      nlinarith
    calc
      (2 * (k : ℝ) / P.card) ^ t
        ≤ (L ^ (-(γ / 2))) ^ t := pow_le_pow_left₀ (by positivity) hratio_le t
      _ = (L ^ (-(γ / 2))) ^ (t : ℝ) := (Real.rpow_natCast _ _).symm
      _ = L ^ (-(γ / 2) * (t : ℝ)) := (Real.rpow_mul hL_pos.le _ _).symm
      _ = Real.exp (Real.log L * (-(γ / 2) * (t : ℝ))) := Real.rpow_def_of_pos hL_pos _
      _ ≤ Real.exp (-c * L) := Real.exp_le_exp.mpr hexp_le
  have hpow2_le : (2 : ℝ) ^ k ≤ Real.exp ((c / 3) * L) := by
    have hk_le_q : (k : ℝ) ≤ L / (B * Real.log L) := reductionStepCount_le_div_log_log hB hx
    have hk_log2_le : (k : ℝ) * Real.log 2 ≤ (c / 3) * L := by
      calc
        (k : ℝ) * Real.log 2
          ≤ (L / (B * Real.log L)) * Real.log 2 :=
            mul_le_mul_of_nonneg_right hk_le_q (Real.log_pos one_lt_two).le
        _ = (Real.log 2 / (B * Real.log L)) * L := by ring
        _ ≤ (c / 3) * L := mul_le_mul_of_nonneg_right hk_c.le hL_pos.le
    calc
      (2 : ℝ) ^ k = Real.exp (Real.log ((2 : ℝ) ^ k)) := (Real.exp_log (by positivity)).symm
      _ = Real.exp ((k : ℝ) * Real.log 2) := by rw [Real.log_pow]
      _ ≤ Real.exp ((c / 3) * L) := Real.exp_le_exp.mpr hk_log2_le
  have h2U_le : 2 * U ≤ Real.exp ((c / 3) * L) := by
    have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one (card_smoothUpToReal_ge_one hx1 (L ^ β))
    have hlog_le : Real.log (2 * U) ≤ (c / 3) * L := by
      rw [Real.log_mul two_ne_zero hU_pos.ne']
      have hmul := mul_lt_mul_of_pos_right hU_c hL_pos
      have hsplit : (Real.log 2 / L + Real.log U / L) * L = Real.log 2 + Real.log U := by
        field_simp [hL_pos.ne']
      linarith
    calc
      2 * U = Real.exp (Real.log (2 * U)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((c / 3) * L) := Real.exp_le_exp.mpr hlog_le
  refine ⟨h2k_le_M, ?_⟩
  calc
    (2 : ℝ) ^ k * (2 * (k : ℝ) / P.card) ^ t * (2 * U)
      ≤ Real.exp ((c / 3) * L) * Real.exp (-c * L) * Real.exp ((c / 3) * L) := by
        gcongr
    _ = Real.exp (-(c / 3) * L) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith)
    _ = 1 := Real.exp_zero

private lemma eventually_rpow_lt_squarefreeCountReal_of_smooth_family {β B η₀ η₁ α : ℝ}
    (hlogU :
      Filter.Tendsto
        (fun x : ℝ ↦
          Real.log ((Nat.smoothUpToReal x ((Real.log x) ^ β)).card : ℝ) / Real.log x)
        Filter.atTop (nhds 0))
    (hB : 0 < B) (hBη : 1 < B * (1 - η₀)) (hη₁₀ : 0 < η₁) (hη₁₁ : η₁ < 1)
    (hα : α < 2 * (1 - η₀ - 1 / B) - η₁)
    (hcard :
      ∀ᶠ x : ℝ in Filter.atTop,
        (Real.log x) ^ (B * (1 - η₀)) ≤
          ((Nat.smoothShiftedPrimesUpTo (-1) (5 * (Real.log x) ^ B)
            ((Real.log x) ^ β)).card : ℝ)) :
    ∀ᶠ x : ℝ in Filter.atTop,
      x ^ α < (Nat.squarefreeEqualSigmaCoprimeCountReal x : ℝ) := by
  set γ : ℝ := B * (1 - η₀) - 1
  have hγ_pos : 0 < γ := sub_pos.mpr hBη
  set m : ℝ := 1 - η₀ - 1 / B
  have hm_pos : 0 < m := by
    have heq : m = γ / B := by
      dsimp only [m, γ]
      field_simp [hB.ne']
    rw [heq]
    exact div_pos hγ_pos hB
  set gap : ℝ := 2 * m - η₁ - α
  have hgap_pos : 0 < gap := sub_pos.mpr hα
  set δk : ℝ := min (1 / 2) (gap / (4 * m))
  have hδk_pos : 0 < δk := lt_min (by norm_num) (by positivity)
  have hδk_half : δk ≤ 1 / 2 := min_le_left _ _
  have hk_lb_ev :=
    (tendsto_order.mp (tendsto_reductionStepCount_div hB)).1 (1 - δk) (by linarith)
  have hsmall_ev :=
    eventually_two_pow_mul_div_pow_mul_smooth_le_one hlogU hB hBη hη₁₀ hcard
  have hU_gap_ev :=
    eventually_log_add_log_smooth_div_log_lt (Real.log 4) (half_pos hgap_pos) hlogU
  filter_upwards [Filter.eventually_ge_atTop (Real.exp (Real.exp 1)), hcard, hk_lb_ev, hsmall_ev,
    hU_gap_ev] with x hx hMx hk_lb hsmall_pair hU_gap
  rcases hsmall_pair with ⟨h2k_le_M, hsmall⟩
  rcases exp_one_le_and_one_le_log_log_of_ge hx with ⟨hx_exp1, hL1, hlogL1⟩
  set L : ℝ := Real.log x
  set P : Finset ℕ := Nat.smoothShiftedPrimesUpTo (-1) (5 * L ^ B) (L ^ β)
  set k : ℕ := reductionStepCount B x
  set t : ℕ := ⌈η₁ * (k : ℝ)⌉₊
  set U : ℝ := ((Nat.smoothUpToReal x (L ^ β)).card : ℝ)
  have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx_exp1
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hlogL_pos : 0 < Real.log L := lt_of_lt_of_le zero_lt_one hlogL1
  have hq_pos : 0 < L / (B * Real.log L) := by positivity
  have hk_gt : (1 - δk) * (L / (B * Real.log L)) < (k : ℝ) := (lt_div_iff₀ hq_pos).mp hk_lb
  have hk_pos_real : 0 < (k : ℝ) := lt_trans (by nlinarith) hk_gt
  have hk1 : 1 ≤ k := by
    have hk0 : 0 < k := by exact_mod_cast hk_pos_real
    omega
  have hkM : k ≤ P.card := by omega
  have htk : t ≤ k := Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg k) hη₁₁.le)
  have hP_prime : ∀ p ∈ P, p.Prime :=
    fun _ hp ↦ (Nat.mem_smoothShiftedPrimesUpTo_neg_one.mp hp).1
  have hPy : ∀ q ∈ P, (q : ℝ) ≤ 5 * L ^ B :=
    fun _ hq ↦ (Nat.mem_smoothShiftedPrimesUpTo_neg_one.mp hq).2.1
  have hPz : ∀ p ∈ P, ∀ q ∈ (p + 1).primeFactors, (q : ℝ) ≤ L ^ β :=
    fun _ hp ↦ (Nat.mem_smoothShiftedPrimesUpTo_neg_one.mp hp).2.2
  have hmain_red :=
    choose_sq_div_four_mul_rpow_le_squarefreeEqualSigmaCoprimeCountReal hP_prime htk h2k_le_M
      (Real.rpow_nonneg hL_pos.le B) hη₁₀.le (sub_one_ceil_le_of_nonneg (by positivity))
      (pow_reductionStepCount_le hB hx_exp1) hPy hPz hsmall
  have hlog_choose :=
    mul_log_log_le_log_choose_reductionStepCount hB hBη.le hx_exp1 hk1 hkM hMx
  have hchoose_pos : (0 : ℝ) < P.card.choose k := by
    exact_mod_cast Nat.choose_pos hkM
  have h2δk_le : 2 * δk * m ≤ gap / 2 := by
    have hle : δk ≤ gap / (4 * m) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right hle hm_pos.le
    have hsimp : gap / (4 * m) * m = gap / 4 := by
      field_simp [hm_pos.ne']
    linarith
  have hlog_sq_gt : (α + η₁ + gap / 2) * L < Real.log ((P.card.choose k : ℝ) ^ 2) := by
    have h1 : (1 - δk) * (L / B) < (k : ℝ) * Real.log L := by
      have hmul := mul_lt_mul_of_pos_right hk_gt hlogL_pos
      have hsimp : (1 - δk) * (L / (B * Real.log L)) * Real.log L = (1 - δk) * (L / B) := by
        field_simp [hB.ne', hlogL_pos.ne']
      rwa [hsimp] at hmul
    have h2 : 2 * (1 - δk) * m * L < 2 * ((k : ℝ) * Real.log L * γ) := by
      have hmul := mul_lt_mul_of_pos_right h1 hγ_pos
      have heq : (1 - δk) * (L / B) * γ = (1 - δk) * m * L := by
        dsimp only [m, γ]
        field_simp [hB.ne']
      linarith
    have h3 : α + η₁ + gap / 2 ≤ 2 * (1 - δk) * m := by
      dsimp only [gap] at h2δk_le ⊢
      linarith
    have h4 : (α + η₁ + gap / 2) * L ≤ 2 * (1 - δk) * m * L :=
      mul_le_mul_of_nonneg_right h3 hL_pos.le
    rw [Real.log_pow, Nat.cast_ofNat]
    linarith
  have hexp_lt_sq : Real.exp ((α + η₁ + gap / 2) * L) < (P.card.choose k : ℝ) ^ 2 := by
    simpa only [Real.exp_log (pow_pos hchoose_pos 2)] using Real.exp_lt_exp.mpr hlog_sq_gt
  have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one (card_smoothUpToReal_ge_one hx1 (L ^ β))
  have hdenom_pos : 0 < 4 * U * x ^ η₁ := by positivity
  have hdenom_le : 4 * U * x ^ η₁ ≤ Real.exp ((η₁ + gap / 2) * L) := by
    have hlog4U : Real.log (4 * U) ≤ (gap / 2) * L := by
      rw [Real.log_mul (by norm_num) hU_pos.ne']
      have hmul := mul_lt_mul_of_pos_right hU_gap hL_pos
      have hsplit : (Real.log 4 / L + Real.log U / L) * L = Real.log 4 + Real.log U := by
        field_simp [hL_pos.ne']
      linarith
    calc
      4 * U * x ^ η₁
        = Real.exp (Real.log (4 * U)) * Real.exp (L * η₁) := by
          rw [Real.exp_log (by positivity), ← Real.rpow_def_of_pos hx_pos]
      _ = Real.exp (Real.log (4 * U) + L * η₁) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((η₁ + gap / 2) * L) := Real.exp_le_exp.mpr (by linarith)
  have hxα_lt : x ^ α < (P.card.choose k : ℝ) ^ 2 / (4 * U * x ^ η₁) := by
    rw [lt_div_iff₀ hdenom_pos]
    calc
      x ^ α * (4 * U * x ^ η₁)
        = Real.exp (L * α) * (4 * U * x ^ η₁) := by rw [Real.rpow_def_of_pos hx_pos]
      _ ≤ Real.exp (L * α) * Real.exp ((η₁ + gap / 2) * L) :=
          mul_le_mul_of_nonneg_left hdenom_le (Real.exp_pos _).le
      _ = Real.exp ((α + η₁ + gap / 2) * L) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ < (P.card.choose k : ℝ) ^ 2 := hexp_lt_sq
  exact hxα_lt.trans_le hmain_red

end ParametricCore

/-! ### Conditional Lower Bounds Under Hypothesis `A⁺` and Smooth Shifted Prime Conjectures -/

section MainTheorem

/-- Under `Papers.arxiv_2610_15674.HypothesisAPlus`, for every $0 < \varepsilon < 1$ and every
$B \ge 8 / \varepsilon$, there exists $X \ge 1$ such that $h^{\mathrm{sf}}(x) > x^{2 - \varepsilon}$
for all $x \ge X$. -/
theorem exists_rpow_lt_squarefreeCountReal_of_hypothesisAPlus_of_ge (hA : HypothesisAPlus)
    {ε B : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hB : 8 / ε ≤ B) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      x ^ (2 - ε) < (Nat.squarefreeEqualSigmaCoprimeCountReal x : ℝ) := by
  have h8_lt_B : 8 < B := by
    have h8_lt_div : 8 < 8 / ε := by
      rw [lt_div_iff₀ hε₀]
      linarith
    exact h8_lt_div.trans_le hB
  have hB_pos : 0 < B := by linarith
  set δ : ℝ := 1 / (2 * B)
  set η : ℝ := ε / 16
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 / 4 := by
    dsimp only [δ]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hη_pos : 0 < η := by positivity
  have hη_lt : η < 1 := by dsimp only [η]; linarith
  have hBη : 1 < B * (1 - η) := by
    have h1 : 15 / 16 < 1 - η := by dsimp only [η]; linarith
    nlinarith
  have hα : 2 - ε < 2 * (1 - η - 1 / B) - η := by
    have hinvB : 1 / B ≤ ε / 8 := by
      rw [div_le_div_iff₀ hB_pos (by norm_num : (0 : ℝ) < 8)]
      have hmul := mul_le_mul_of_nonneg_left hB hε₀.le
      have hsimp : ε * (8 / ε) = 8 := by field_simp [hε₀.ne']
      linarith
    dsimp only [η]
    linarith
  obtain ⟨y₀, hy₀1, hy₀⟩ := hypothesisAPlus_iff.mp hA δ hδ_pos hδ_lt η hη_pos
  have hcard :
      ∀ᶠ x : ℝ in Filter.atTop,
        (Real.log x) ^ (B * (1 - η)) ≤
          ((Nat.smoothShiftedPrimesUpTo (-1) (5 * (Real.log x) ^ B)
            ((Real.log x) ^ (1 / 2 : ℝ))).card : ℝ) := by
    have hy_ev : ∀ᶠ x : ℝ in Filter.atTop, max y₀ 1 ≤ (Real.log x) ^ B :=
      ((tendsto_rpow_atTop hB_pos).comp Real.tendsto_log_atTop).eventually_ge_atTop (max y₀ 1)
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1), hy_ev] with x hx hy_ge
    set L : ℝ := Real.log x
    have hL1 : 1 ≤ L := by
      simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
    have hy_ge_y₀ : y₀ ≤ L ^ B := (le_max_left y₀ 1).trans hy_ge
    have hz_eq : (L ^ B) ^ δ = L ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul hL_pos.le]
      congr 1
      dsimp only [δ]
      field_simp [hB_pos.ne']
    have hpow_eq : (L ^ B) ^ (1 - η) = L ^ (B * (1 - η)) :=
      (Real.rpow_mul hL_pos.le B (1 - η)).symm
    have hstep := hy₀ (L ^ B) hy_ge_y₀
    rwa [hz_eq, hpow_eq] at hstep
  have hev :=
    eventually_rpow_lt_squarefreeCountReal_of_smooth_family
      tendsto_log_card_smoothUpToReal_sqrt_log_div_log hB_pos hBη hη_pos hη_lt hα hcard
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev
  exact ⟨max 1 X₀, le_max_left 1 X₀, fun x hx ↦ hX₀ x ((le_max_right 1 X₀).trans hx)⟩

/-- Under `HypothesisAPlus`, for every $\varepsilon > 0$ there exists $X \ge 1$ such that
$h^{\mathrm{sf}}(x) > x^{2 - \varepsilon}$ for all $x \ge X$. -/
theorem exists_rpow_lt_squarefreeEqualSigmaCoprimeCountReal_of_hypothesisAPlus
    (hA : HypothesisAPlus) {ε : ℝ} (hε : 0 < ε) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      x ^ (2 - ε) < (Nat.squarefreeEqualSigmaCoprimeCountReal x : ℝ) := by
  set ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_lt : ε' < 1 := (min_le_right ε (1 / 2)).trans_lt (by norm_num)
  obtain ⟨X, hX1, hX⟩ :=
    exists_rpow_lt_squarefreeCountReal_of_hypothesisAPlus_of_ge hA hε'_pos hε'_lt
      (div_le_div_of_nonneg_right (by norm_num : (8 : ℝ) ≤ 16) hε'_pos.le)
  refine ⟨X, hX1, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := hX1.trans hx
  have hpow : x ^ (2 - ε) ≤ x ^ (2 - ε') :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by have : ε' ≤ ε := min_le_left _ _; linarith)
  exact hpow.trans_lt (hX x hx)

/-- Under `HypothesisAPlus`, for every $\varepsilon > 0$ there exists $X \ge 1$ such that
$h(x) > x^{2 - \varepsilon}$ for all $x \ge X$. -/
theorem exists_rpow_lt_equalSigmaCoprimeCountReal_of_hypothesisAPlus (hA : HypothesisAPlus)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      x ^ (2 - ε) < (Nat.equalSigmaCoprimeCountReal x : ℝ) := by
  obtain ⟨X, hX1, hX⟩ :=
    exists_rpow_lt_squarefreeEqualSigmaCoprimeCountReal_of_hypothesisAPlus hA hε
  refine ⟨X, hX1, fun x hx ↦ (hX x hx).trans_le ?_⟩
  exact_mod_cast Nat.squarefreeEqualSigmaCoprimeCountReal_le x

/-- Combined conditional lower bound under `HypothesisAPlus`: for every $\varepsilon > 0$,
all sufficiently large real $x \ge X \ge 1$ satisfy both
$h^{\mathrm{sf}}(x) > x^{2 - \varepsilon}$ and $h(x) > x^{2 - \varepsilon}$. -/
theorem main_theorem_of_hypothesisAPlus (hA : HypothesisAPlus) :
    ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      x ^ (2 - ε) < (Nat.squarefreeEqualSigmaCoprimeCountReal x : ℝ) ∧
        x ^ (2 - ε) < (Nat.equalSigmaCoprimeCountReal x : ℝ) := by
  intro ε hε
  obtain ⟨X, hX1, hX⟩ :=
    exists_rpow_lt_squarefreeEqualSigmaCoprimeCountReal_of_hypothesisAPlus hA hε
  refine ⟨X, hX1, fun x hx ↦ ⟨hX x hx, (hX x hx).trans_le ?_⟩⟩
  exact_mod_cast Nat.squarefreeEqualSigmaCoprimeCountReal_le x

/-- `Papers.arxiv_2610_15674.HypothesisAPlus` implies `Nat.ErdosProblem824`. -/
theorem erdosProblem824_of_hypothesisAPlus (hA : HypothesisAPlus) : Nat.ErdosProblem824 := by
  rw [Nat.erdosProblem824_iff]
  intro ε hε
  obtain ⟨X, _, hX⟩ := exists_rpow_lt_equalSigmaCoprimeCountReal_of_hypothesisAPlus hA hε
  exact ⟨X, hX⟩

/-- Under `HypothesisAPlus`, the squarefree coprime equal-$\sigma_1$ pair count satisfies
$\lim_{x \to \infty} (\log h^{\mathrm{sf}}(x) / \log x) = 2$. -/
theorem tendsto_log_squarefreeCountReal_div_log_of_hypothesisAPlus (hA : HypothesisAPlus) :
    Filter.Tendsto
      (fun x : ℝ ↦ Real.log (Nat.squarefreeEqualSigmaCoprimeCountReal x) / Real.log x)
      Filter.atTop (nhds 2) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ Filter.eventually_atTop.mpr ?_,
    fun b hb ↦ Filter.eventually_atTop.mpr ⟨12, fun x hx ↦ ?_⟩⟩
  · obtain ⟨X, _, hX⟩ :=
      exists_rpow_lt_squarefreeEqualSigmaCoprimeCountReal_of_hypothesisAPlus hA (sub_pos.mpr ha)
    refine ⟨max X 2, fun x hx ↦ ?_⟩
    have hx2 : (2 : ℝ) ≤ x := (le_max_right X 2).trans hx
    have hx_pos : 0 < x := by linarith
    have hlt := hX x ((le_max_left X 2).trans hx)
    rw [show 2 - (2 - a) = a by ring] at hlt
    rw [lt_div_iff₀ (Real.log_pos (by linarith))]
    simpa only [Real.log_rpow hx_pos, mul_comm] using
      Real.log_lt_log (Real.rpow_pos_of_pos hx_pos a) hlt
  · have hceil : 12 ≤ ⌈x⌉₊ := by
      have h12 : ((12 : ℕ) : ℝ) ≤ x := hx
      simpa only [Nat.ceil_natCast] using Nat.ceil_mono h12
    have hmem : (6, 11) ∈ Nat.squarefreeEqualSigmaCoprimePairs ⌈x⌉₊ :=
      Nat.mem_squarefreeEqualSigmaCoprimePairs_six_eleven hceil
    have hsf_pos_nat : 0 < Nat.squarefreeEqualSigmaCoprimeCountReal x := by
      rw [Nat.squarefreeEqualSigmaCoprimeCountReal_eq_ceil,
        Nat.squarefreeEqualSigmaCoprimeCount_def]
      exact Finset.card_pos.mpr ⟨(6, 11), hmem⟩
    have hsf_pos : (0 : ℝ) < Nat.squarefreeEqualSigmaCoprimeCountReal x :=
      Nat.cast_pos.mpr hsf_pos_nat
    have hsf_lt_sq : (Nat.squarefreeEqualSigmaCoprimeCountReal x : ℝ) < x ^ 2 :=
      (Nat.cast_le.mpr (Nat.squarefreeEqualSigmaCoprimeCountReal_le x)).trans_lt
        (Nat.cast_equalSigmaCoprimeCountReal_lt_sq (by linarith))
    have hlog_lt : Real.log (Nat.squarefreeEqualSigmaCoprimeCountReal x) < 2 * Real.log x := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_lt_log hsf_pos hsf_lt_sq
    exact ((div_lt_iff₀ (Real.log_pos (by linarith))).mpr hlog_lt).trans hb

/-- Under `HypothesisAPlus`, the coprime equal-$\sigma_1$ pair count satisfies
$\lim_{x \to \infty} (\log h(x) / \log x) = 2$. -/
theorem tendsto_log_equalSigmaCoprimeCountReal_div_log_of_hypothesisAPlus (hA : HypothesisAPlus) :
    Filter.Tendsto
      (fun x : ℝ ↦ Real.log (Nat.equalSigmaCoprimeCountReal x) / Real.log x)
      Filter.atTop (nhds 2) :=
  Nat.erdosProblem824_iff_tendsto_log_div_log.mp (erdosProblem824_of_hypothesisAPlus hA)

/-- Erdős's cumulative smooth shifted primes conjecture at shift $a = -1$ implies
`Nat.ErdosProblem824`. -/
theorem erdosProblem824_of_smoothShiftedPrimesUpToConjectureFor
    (h : Nat.SmoothShiftedPrimesUpToConjectureFor (-1)) : Nat.ErdosProblem824 :=
  erdosProblem824_of_hypothesisAPlus
    (hypothesisAPlus_iff_smoothShiftedPrimesUpToConjectureFor.mpr h)

/-- Erdős's global dyadic smooth shifted primes conjecture implies `Nat.ErdosProblem824`. -/
theorem erdosProblem824_of_smoothShiftedPrimesConjecture
    (h : Nat.SmoothShiftedPrimesConjecture) : Nat.ErdosProblem824 :=
  erdosProblem824_of_smoothShiftedPrimesUpToConjectureFor
    (Nat.smoothShiftedPrimesUpToConjecture_iff.mp h.smoothShiftedPrimesUpToConjecture (-1)
      (by decide))

/-- Integer-cutoff conditional lower bound under `SmoothSuccessorHypWeak`: for every
$\varepsilon > 0$, there exists $X \in \mathbb{R}$ such that $h(x) > x^{2 - \varepsilon}$ for every
natural number $x$ with $X \le x$. -/
theorem erdos824_of_smoothSuccessorWeak (H : SmoothSuccessorHypWeak) :
    ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℕ, X ≤ (x : ℝ) →
      (x : ℝ) ^ (2 - ε) < (Nat.equalSigmaCoprimeCount x : ℝ) :=
  Nat.erdosProblem824_iff_nat.mp
    (erdosProblem824_of_hypothesisAPlus (hypothesisAPlus_iff_smoothSuccessorHypWeak.mpr H))

/-- Squarefree integer-cutoff conditional lower bound under `SmoothSuccessorHypWeak`: for
every $\varepsilon > 0$, there exists $X \ge 1$ such that $h^{\mathrm{sf}}(x) > x^{2 - \varepsilon}$
for every natural number $x$ with $X \le x$. -/
theorem exists_nat_rpow_lt_squarefreeEqualSigmaCoprimeCount_of_smoothSuccessorWeak
    (H : SmoothSuccessorHypWeak) {ε : ℝ} (hε : 0 < ε) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℕ, X ≤ (x : ℝ) →
      (x : ℝ) ^ (2 - ε) < (Nat.squarefreeEqualSigmaCoprimeCount x : ℝ) := by
  obtain ⟨X, hX1, hX⟩ :=
    exists_rpow_lt_squarefreeEqualSigmaCoprimeCountReal_of_hypothesisAPlus
      (hypothesisAPlus_iff_smoothSuccessorHypWeak.mpr H) hε
  refine ⟨X, hX1, fun x hx ↦ ?_⟩
  simpa only [Nat.squarefreeEqualSigmaCoprimeCountReal_natCast] using hX x hx

/-- Conditional implication from the smooth-successor claim on $(2x - 2, 5x]$ to
`Nat.ErdosProblem824`. -/
theorem erdosProblem824_of_weightedDilationSuccessorClaim
    (h : WeightedDilationSuccessorClaim) : Nat.ErdosProblem824 :=
  erdosProblem824_of_hypothesisAPlus h.hypothesisAPlus

/-- Under `WeightedDilationSuccessorClaim`, $\lim_{x \to \infty} (\log h(x) / \log x) = 2$
($h(x) = x^{2 - o(1)}$). -/
theorem tendsto_log_equalSigmaCoprimeCountReal_div_log_of_weightedDilationSuccessorClaim
    (h : WeightedDilationSuccessorClaim) :
    Filter.Tendsto
      (fun x : ℝ ↦ Real.log (Nat.equalSigmaCoprimeCountReal x) / Real.log x)
      Filter.atTop (nhds 2) :=
  Nat.erdosProblem824_iff_tendsto_log_div_log.mp
    (erdosProblem824_of_weightedDilationSuccessorClaim h)

end MainTheorem

/-! ### Pollack–Pomerance Fixed-`θ` Conditional Reduction -/

section PollackPomeranceReduction

private lemma exists_rpow_two_mul_sub_lt_squarefreeCountReal_of_smooth_rpow {θ : ℝ} (hθ : 1 < θ)
    (hprimes : ∀ η : ℝ, 0 < η → ∃ y₀ : ℝ, 1 ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y →
      y ^ (θ - η) ≤ ((Nat.smoothShiftedPrimesUpTo (-1) (y ^ θ) y).card : ℝ))
    {ε' : ℝ} (hε' : 0 < ε') :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      x ^ (2 * (1 - 1 / θ) - ε') < (Nat.squarefreeEqualSigmaCoprimeCountReal x : ℝ) := by
  have hθ_pos : 0 < θ := lt_trans zero_lt_one hθ
  set δ : ℝ := min ((θ - 1) / 2) (θ * ε' / 8)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  set β : ℝ := 1 / (1 + δ)
  have hβ_pos : 0 < β := by positivity
  have hβ_lt1 : β < 1 := by
    dsimp only [β]
    exact (div_lt_one (by linarith)).mpr (by linarith)
  set B : ℝ := β * θ
  have hB_pos : 0 < B := mul_pos hβ_pos hθ_pos
  have hB_gt1 : 1 < B := by
    dsimp only [B, β]
    rw [one_div_mul_eq_div, one_lt_div (by linarith)]
    have hδ_le : δ ≤ (θ - 1) / 2 := min_le_left _ _
    linarith
  set η₀ : ℝ := min ((B - 1) / (2 * B)) (ε' / 8)
  have hη₀_pos : 0 < η₀ := lt_min (div_pos (sub_pos.mpr hB_gt1) (by positivity)) (by positivity)
  have hBη : 1 < B * (1 - η₀) := by
    have hη₀_le : η₀ ≤ (B - 1) / (2 * B) := min_le_left _ _
    have hmul : B * η₀ ≤ (B - 1) / 2 := by
      calc
        B * η₀ ≤ B * ((B - 1) / (2 * B)) := mul_le_mul_of_nonneg_left hη₀_le hB_pos.le
        _ = (B - 1) / 2 := by field_simp [hB_pos.ne']
    linarith
  set η₁ : ℝ := min (1 / 2) (ε' / 4)
  have hη₁_pos : 0 < η₁ := lt_min (by norm_num) (by positivity)
  have hη₁_lt1 : η₁ < 1 := (min_le_left (1 / 2) (ε' / 4)).trans_lt (by norm_num)
  have hα : 2 * (1 - 1 / θ) - ε' < 2 * (1 - η₀ - 1 / B) - η₁ := by
    have hinvB : 1 / B = 1 / θ + δ / θ := by
      dsimp only [B, β]
      field_simp [hθ_pos.ne', (show (0 : ℝ) < 1 + δ by linarith).ne']
    have hδ_div : δ / θ ≤ ε' / 8 := by
      rw [div_le_iff₀ hθ_pos]
      have hle : δ ≤ θ * ε' / 8 := min_le_right _ _
      linarith
    have hη₀_le : η₀ ≤ ε' / 8 := min_le_right _ _
    have hη₁_le : η₁ ≤ ε' / 4 := min_le_right _ _
    rw [hinvB]
    linarith
  obtain ⟨y₀, hy₀1, hy₀⟩ := hprimes (θ * η₀) (mul_pos hθ_pos hη₀_pos)
  have hcard :
      ∀ᶠ x : ℝ in Filter.atTop,
        (Real.log x) ^ (B * (1 - η₀)) ≤
          ((Nat.smoothShiftedPrimesUpTo (-1) (5 * (Real.log x) ^ B)
            ((Real.log x) ^ β)).card : ℝ) := by
    have hy_ev : ∀ᶠ x : ℝ in Filter.atTop, y₀ ≤ (Real.log x) ^ β :=
      ((tendsto_rpow_atTop hβ_pos).comp Real.tendsto_log_atTop).eventually_ge_atTop y₀
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1), hy_ev] with x hx hy_ge
    set L : ℝ := Real.log x
    have hL1 : 1 ≤ L := by
      simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
    have hy_step := hy₀ (L ^ β) hy_ge
    have hyθ_eq : (L ^ β) ^ θ = L ^ B := (Real.rpow_mul hL_pos.le β θ).symm
    have hpow_eq : (L ^ β) ^ (θ - θ * η₀) = L ^ (B * (1 - η₀)) := by
      rw [← Real.rpow_mul hL_pos.le]
      congr 1
      dsimp only [B]
      ring
    rw [hyθ_eq, hpow_eq] at hy_step
    have hLB_nonneg : 0 ≤ L ^ B := Real.rpow_nonneg hL_pos.le B
    have hsub := Nat.smoothShiftedPrimesUpTo_mono (a := -1)
      (by linarith : L ^ B ≤ 5 * L ^ B) (le_rfl : L ^ β ≤ L ^ β)
    exact hy_step.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
  have hev :=
    eventually_rpow_lt_squarefreeCountReal_of_smooth_family
      (tendsto_log_card_smoothUpToReal_rpow_log_div_log hβ_lt1) hB_pos hBη hη₁_pos hη₁_lt1 hα
      hcard
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev
  exact ⟨max 1 X₀, le_max_left 1 X₀, fun x hx ↦ hX₀ x ((le_max_right 1 X₀).trans hx)⟩

/-- Pollack–Pomerance fixed-$\theta$ reduction (squarefree form): if $\theta > 1$ is such that for
every $\eta > 0$ there are at least $y^{\theta - \eta}$ primes $p \le y^\theta$ with $p + 1$
$y$-smooth for all sufficiently large $y$, then for every $\varepsilon > 0$ all sufficiently large
$x \ge X \ge 1$ satisfy $h^{\mathrm{sf}}(x) > x^{(2 - \varepsilon)(1 - 1 / \theta)}$. -/
theorem pollack_pomerance_reduction {θ : ℝ} (hθ : 1 < θ)
    (hprimes : ∀ η : ℝ, 0 < η → ∃ y₀ : ℝ, 1 ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y →
      y ^ (θ - η) ≤ ((Nat.smoothShiftedPrimesUpTo (-1) (y ^ θ) y).card : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      x ^ ((2 - ε) * (1 - 1 / θ)) < (Nat.squarefreeEqualSigmaCoprimeCountReal x : ℝ) := by
  have h1_sub_pos : 0 < 1 - 1 / θ := by
    have hθ_pos : 0 < θ := lt_trans zero_lt_one hθ
    have hlt : 1 / θ < 1 := (div_lt_one hθ_pos).mpr hθ
    linarith
  obtain ⟨X, hX1, hX⟩ :=
    exists_rpow_two_mul_sub_lt_squarefreeCountReal_of_smooth_rpow hθ hprimes
      (mul_pos hε h1_sub_pos)
  refine ⟨X, hX1, fun x hx ↦ ?_⟩
  have heq : (2 - ε) * (1 - 1 / θ) = 2 * (1 - 1 / θ) - ε * (1 - 1 / θ) := by ring
  rw [heq]
  exact hX x hx

/-- Pollack–Pomerance fixed-$\theta$ reduction for `Nat.equalSigmaCoprimeCountReal`: under the
hypotheses of `pollack_pomerance_reduction`, all sufficiently large $x \ge X \ge 1$ satisfy
$h(x) > x^{(2 - \varepsilon)(1 - 1 / \theta)}$. -/
theorem pollack_pomerance_reduction_equalSigmaCoprimeCountReal {θ : ℝ} (hθ : 1 < θ)
    (hprimes : ∀ η : ℝ, 0 < η → ∃ y₀ : ℝ, 1 ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y →
      y ^ (θ - η) ≤ ((Nat.smoothShiftedPrimesUpTo (-1) (y ^ θ) y).card : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      x ^ ((2 - ε) * (1 - 1 / θ)) < (Nat.equalSigmaCoprimeCountReal x : ℝ) := by
  obtain ⟨X, hX1, hX⟩ := pollack_pomerance_reduction hθ hprimes hε
  refine ⟨X, hX1, fun x hx ↦ (hX x hx).trans_le ?_⟩
  exact_mod_cast Nat.squarefreeEqualSigmaCoprimeCountReal_le x

/-- Polylogarithmic-loss specialization of Pollack and Pomerance's fixed-$\theta$ reduction: if
$\theta > 1$, $c > 0$, $C \in \mathbb{R}$, and there are at least $c y^\theta / (\log y)^C$ primes
$p \le y^\theta$ with $p + 1$ $y$-smooth for all $y \ge y_0 \ge 2$, then for every $\varepsilon > 0$
all sufficiently large $x \ge X \ge 1$ satisfy both
$h^{\mathrm{sf}}(x) > x^{(2 - \varepsilon)(1 - 1 / \theta)}$ and
$h(x) > x^{(2 - \varepsilon)(1 - 1 / \theta)}$. -/
theorem pollack_pomerance_reduction_of_div_log_rpow {θ c C : ℝ} (hθ : 1 < θ) (hc : 0 < c)
    (hprimes : ∃ y₀ : ℝ, 2 ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y →
      c * y ^ θ / (Real.log y) ^ C ≤
        ((Nat.smoothShiftedPrimesUpTo (-1) (y ^ θ) y).card : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      x ^ ((2 - ε) * (1 - 1 / θ)) < (Nat.squarefreeEqualSigmaCoprimeCountReal x : ℝ) ∧
        x ^ ((2 - ε) * (1 - 1 / θ)) < (Nat.equalSigmaCoprimeCountReal x : ℝ) := by
  rcases hprimes with ⟨y₀, hy₀2, hy₀⟩
  have hsubexp : ∀ η : ℝ, 0 < η → ∃ y₁ : ℝ, 1 ≤ y₁ ∧ ∀ y : ℝ, y₁ ≤ y →
      y ^ (θ - η) ≤ ((Nat.smoothShiftedPrimesUpTo (-1) (y ^ θ) y).card : ℝ) := by
    intro η hη
    set C' : ℝ := max C 1
    have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    set K : ℝ := (2 * C' / η) ^ C'
    have hK_pos : 0 < K := by positivity
    set y_scale : ℝ := (max 1 (K / c)) ^ (2 / η)
    have hy_scale_ge1 : 1 ≤ y_scale := Real.one_le_rpow (le_max_left _ _) (by positivity)
    refine ⟨max (max y₀ (Real.exp 1)) y_scale,
      hy_scale_ge1.trans (le_max_right _ _), fun y hy ↦ ?_⟩
    have hy_y₀ : y₀ ≤ y := (le_max_left _ _).trans ((le_max_left _ _).trans hy)
    have hy_exp1 : Real.exp 1 ≤ y := (le_max_right _ _).trans ((le_max_left _ _).trans hy)
    have hy_sc : y_scale ≤ y := (le_max_right _ _).trans hy
    have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) (hy₀2.trans hy_y₀)
    have hlogy1 : 1 ≤ Real.log y := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hy_exp1
    have hlog_pos : 0 < Real.log y := lt_of_lt_of_le zero_lt_one hlogy1
    have hlogC_le : (Real.log y) ^ C ≤ (Real.log y) ^ C' :=
      Real.rpow_le_rpow_of_exponent_le hlogy1 (le_max_left C 1)
    have hlogy_le : Real.log y ≤ (2 * C' / η) * y ^ (η / (2 * C')) := by
      have h1 := Real.log_le_rpow_div hy_pos.le (show 0 < η / (2 * C') by positivity)
      have heq : y ^ (η / (2 * C')) / (η / (2 * C')) = (2 * C' / η) * y ^ (η / (2 * C')) := by
        field_simp [hη.ne', hC'_pos.ne']
      rwa [heq] at h1
    have hlogC'_le : (Real.log y) ^ C' ≤ K * y ^ (η / 2) := by
      calc
        (Real.log y) ^ C'
          ≤ ((2 * C' / η) * y ^ (η / (2 * C'))) ^ C' :=
            Real.rpow_le_rpow hlog_pos.le hlogy_le hC'_pos.le
        _ = K * (y ^ (η / (2 * C'))) ^ C' := Real.mul_rpow (by positivity) (by positivity)
        _ = K * y ^ (η / 2) := by
          rw [← Real.rpow_mul hy_pos.le]
          congr 2
          field_simp [hC'_pos.ne']
    have hKc_le : K / c ≤ y ^ (η / 2) := by
      have h1 : max 1 (K / c) = y_scale ^ (η / 2) := by
        dsimp only [y_scale]
        rw [← Real.rpow_mul (zero_le_one.trans (le_max_left _ _)),
          show (2 / η) * (η / 2) = 1 by field_simp [hη.ne'], Real.rpow_one]
      exact (le_max_right 1 (K / c)).trans
        (h1.trans_le (Real.rpow_le_rpow (zero_le_one.trans hy_scale_ge1) hy_sc (by positivity)))
    have hKy_le : K * y ^ (η / 2) ≤ c * y ^ η := by
      have hmul : K ≤ c * y ^ (η / 2) := by
        have h1 := (div_le_iff₀ hc).mp hKc_le
        linarith
      calc
        K * y ^ (η / 2) ≤ (c * y ^ (η / 2)) * y ^ (η / 2) :=
          mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hy_pos.le _)
        _ = c * (y ^ (η / 2) * y ^ (η / 2)) := by ring
        _ = c * y ^ η := by
          rw [← Real.rpow_add hy_pos]
          ring_nf
    have hpow_le_div : y ^ (θ - η) ≤ c * y ^ θ / (Real.log y) ^ C := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos C)]
      have hy_split : y ^ (θ - η) * y ^ η = y ^ θ := by
        rw [← Real.rpow_add hy_pos, sub_add_cancel]
      calc
        y ^ (θ - η) * (Real.log y) ^ C
          ≤ y ^ (θ - η) * (c * y ^ η) :=
            mul_le_mul_of_nonneg_left (hlogC_le.trans (hlogC'_le.trans hKy_le))
              (Real.rpow_nonneg hy_pos.le _)
        _ = c * (y ^ (θ - η) * y ^ η) := by ring
        _ = c * y ^ θ := by rw [hy_split]
    exact hpow_le_div.trans (hy₀ y hy_y₀)
  obtain ⟨X, hX1, hX⟩ := pollack_pomerance_reduction hθ hsubexp hε
  refine ⟨X, hX1, fun x hx ↦ ⟨hX x hx, (hX x hx).trans_le ?_⟩⟩
  exact_mod_cast Nat.squarefreeEqualSigmaCoprimeCountReal_le x

/-- Unbounded-$\theta$ consequence: if for every $\theta > 1$ and every $\eta > 0$ there are at
least $y^{\theta - \eta}$ primes $p \le y^\theta$ with $p + 1$ $y$-smooth for all sufficiently
large $y$, then `Nat.ErdosProblem824` holds. -/
theorem erdosProblem824_of_forall_one_lt_smoothShiftedPrimes
    (h : ∀ θ : ℝ, 1 < θ → ∀ η : ℝ, 0 < η → ∃ y₀ : ℝ, 1 ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y →
      y ^ (θ - η) ≤ ((Nat.smoothShiftedPrimesUpTo (-1) (y ^ θ) y).card : ℝ)) :
    Nat.ErdosProblem824 := by
  rw [Nat.erdosProblem824_iff]
  intro ε hε
  set ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  set θ : ℝ := 4 / ε' + 1
  have hθ : 1 < θ := by
    dsimp only [θ]
    linarith [div_pos (by norm_num : (0 : ℝ) < 4) hε'_pos]
  obtain ⟨X, hX1, hX⟩ :=
    pollack_pomerance_reduction_equalSigmaCoprimeCountReal hθ (h θ hθ) (half_pos hε'_pos)
  refine ⟨X, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := hX1.trans hx
  have hexp_le : 2 - ε ≤ (2 - ε' / 2) * (1 - 1 / θ) := by
    have hθ_pos : 0 < θ := lt_trans zero_lt_one hθ
    have hinvθ : 1 / θ ≤ ε' / 4 := by
      rw [div_le_div_iff₀ hθ_pos (by norm_num : (0 : ℝ) < 4)]
      dsimp only [θ]
      have hmul : ε' * (4 / ε' + 1) = 4 + ε' := by
        field_simp [hε'_pos.ne']
      linarith
    have hε'_le : ε' ≤ ε := min_le_left _ _
    have h2_sub_nonneg : 0 ≤ 2 - ε' / 2 := by
      have : ε' ≤ 1 := min_le_right _ _
      linarith
    have h1 : (2 - ε' / 2) * (1 - ε' / 4) ≤ (2 - ε' / 2) * (1 - 1 / θ) :=
      mul_le_mul_of_nonneg_left (by linarith) h2_sub_nonneg
    nlinarith
  exact (Real.rpow_le_rpow_of_exponent_le hx1 hexp_le).trans_lt (hX x hx)

end PollackPomeranceReduction

end Papers.arxiv_2610_15674
