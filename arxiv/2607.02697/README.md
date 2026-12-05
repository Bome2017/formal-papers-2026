# Elastically Safeguarded Augmented Lagrangian Methods (`arXiv:2607.02697`)

Formalization in Lean 4 of the mathematical theory (Sections 1–4) from *Elastically safeguarded augmented Lagrangian methods* by Ernesto G. Birgin, Alberto De Marchi, and Patrick Mehlitz.

## Formalization Notes

The notes below record statement discrepancies found while formalizing `main.tex` (*Elastically safeguarded augmented Lagrangian methods* by Ernesto G. Birgin, Alberto De Marchi, and Patrick Mehlitz, `arXiv:2607.02697`, submitted `2026-07-02`, updated `2026-07-07`, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)). Every note below identifies a discrepancy in the printed source paper (`main.tex`) and is accompanied by a verified counterexample on `EuclideanSpace ℝ (Fin 1)` in [`Errata.lean`](Papers/arxiv_2607_02697/Errata.lean) satisfying all standing and local assumptions of the paper, together with the amended theorem in [`ConstraintQualifications.lean`](Papers/arxiv_2607_02697/ConstraintQualifications.lean) or [`Complexity.lean`](Papers/arxiv_2607_02697/Complexity.lean).

---

### 1. Sign on `λ_min` in Equality Multiplier Projection (Example 3.14 & Remark 3.16)

- **Source location**: `main.tex`, Example 3.14 (Eq. (3.8), line 1004) and Remark 3.16 (line 1064) in `arXiv:2607.02697` (submitted `2026-07-02`, updated `2026-07-07`).
- **Printed formula**:
  - Line 1004 writes $\hat\lambda^k = \max\{-\bar\rho_k \lambda_{\min}, \min\{\lambda^{k-1}, \bar\rho_k \lambda_{\max}\}\}$.
  - Line 1064 writes $\hat\lambda^k = \max\{-\rho_k \lambda_{\min}, \min\{\lambda^{k-1}, \rho_k \lambda_{\max}\}\}$.
- **Mathematical note**: By Eq. (2.5) (line 295), $Y_{\mathrm{sg}}^h = [\lambda_{\min}, \lambda_{\max}]$ with $\lambda_{\min} < 0 < \lambda_{\max}$ componentwise (for example, $\lambda_{\min} = -2$, $\lambda_{\max} = 1$). Because $\lambda_{\min}$ is already negative, $-\bar\rho_k \lambda_{\min} > 0$; whenever $\lambda_{\max} < -\lambda_{\min}$, the interval $[-\bar\rho_k \lambda_{\min}, \bar\rho_k \lambda_{\max}]$ is empty and the projection puts $\hat\lambda^k = -\bar\rho_k \lambda_{\min} \notin \rho_k Y_{\mathrm{sg}}^h$ (and $\notin \bar\rho Y_{\mathrm{sg}}^h$), contrary to the safeguarding selection step of Algorithm 2 (line 351) and line 1008.
- **Counterexample**: `Papers.arxiv_2607_02697.projection_neg_lamMin_counterexample` in [`Errata.lean`](Papers/arxiv_2607_02697/Errata.lean) constructs an `ElasticALM 1 1 1` instance with $Y_{\mathrm{sg}}^g = [0, 1]$, $Y_{\mathrm{sg}}^h = [-2, 1]$, $\bar\rho = 1$, and $\varrho_0 = 1$, proving $[-\bar\rho_0 \lambda_{\min}, \bar\rho_0 \lambda_{\max}] = \emptyset$ and verifying that for every $\lambda^{-1} \in \mathbb{R}^1$ both formulas yield $2 \notin \varrho_0 Y_{\mathrm{sg}}^h$ and $2 \notin \bar\rho Y_{\mathrm{sg}}^h$.
- **Formalized statement**: Using the positive-signed lower bound $+\bar\rho_k \lambda_{\min}$, i.e. $\hat\lambda^k = \max\{\bar\rho_k \lambda_{\min}, \min\{\lambda^{k-1}, \bar\rho_k \lambda_{\max}\}\}$, keeps $\hat\lambda^k \in \bar\rho_k Y_{\mathrm{sg}}^h \subseteq \bar\rho Y_{\mathrm{sg}}^h$, and `Papers.arxiv_2607_02697.ElasticALM.IsElasticALM.multiplierDivergenceImpliesInfeasibility_of_projection` in [`ConstraintQualifications.lean`](Papers/arxiv_2607_02697/ConstraintQualifications.lean) establishes Assumption 3.11.

---

### 2. Combining `K` and the Penalty-Update Phase via `max` Instead of `+` (Theorem 4.1)

- **Source location**: `main.tex`, Theorem 4.1, Eq. (4.2) (line 1122) in `arXiv:2607.02697` (submitted `2026-07-02`, updated `2026-07-07`).
- **Printed formula**:
  $$N_{\mathrm{out}}(\epsilon,\delta,\delta_{\mathrm{low}}) := \left\lceil \max\left\{ K(\epsilon,\delta_{\mathrm{low}}), \frac{\log(\delta/c_{\mathrm{viol}})}{\log(\tau)} N_{\mathrm{upd}}(\delta,\delta_{\mathrm{low}}) \right\} \right\rceil.$$
- **Mathematical note**: The penalty-update counting phase in the proof (`main.tex` lines 1168, 1181) begins *after* the first $K(\epsilon, \delta_{\mathrm{low}})$ iterations so that $\varepsilon_k \le \min\{\epsilon, \delta_{\mathrm{low}}/4\}$ holds throughout the phase. When $K$ exceeds the second term, $\max\{K, \dots\} = K$ allows zero iterations after $k = K$ for penalty updates to occur, so an iterate with $\varepsilon_k = 10$ for $k < K$ and large infeasibility at $k = K$ satisfies neither (i) nor (ii) for any $k \le K$.
- **Counterexample**: `Papers.arxiv_2607_02697.complexity_outer_max_counterexample` in [`Errata.lean`](Papers/arxiv_2607_02697/Errata.lean) exhibits an `ElasticALM 1 1 1` instance (`f(x) = 10 x`, `g(x) = -1`, `h(x) = x`, $\epsilon = 1$, $\delta = 1$, $\delta_{\mathrm{low}} = 1/2$, $K = 100$, $\varepsilon_k = 10$ for $k < 100$ and $\varepsilon_k = 0$ for $k \ge 100$) with $N_{\mathrm{out,orig}} = 100$, for which neither (i) nor (ii) holds at any $k \le 100$.
- **Formalized statement**: `outerIterBound` in [`Complexity.lean`](Papers/arxiv_2607_02697/Complexity.lean) adds $\max\{K, 1\}$ and the penalty-update phase length (`complexity_outer`).

---

### 3. Placement of the Ceiling Function in `N_out` and Effect on `N_tot` (Theorems 4.1 & 4.2)

- **Source location**: `main.tex`, Theorem 4.1 (Eq. (4.2), line 1122, and proof line 1180) and Theorem 4.2 (lines 1354–1387) in `arXiv:2607.02697` (submitted `2026-07-02`, updated `2026-07-07`).
- **Printed formula**: Eq. (4.2) in Theorem 4.1 places $\lceil \cdot \rceil$ outside the product $\frac{\log(\delta/c_{\mathrm{viol}})}{\log(\tau)} N_{\mathrm{upd}}(\delta,\delta_{\mathrm{low}})$, and the subsequent Theorem 4.2 defines $N_{\mathrm{tot}}$ from this $N_{\mathrm{out}}$ expression. (Here Eq. (4.2) is the displayed outer-iteration bound inside Theorem 4.1, whereas Theorem 4.2 is the total inner-iteration complexity theorem.)
- **Mathematical note**: Between two consecutive penalty decreases, there can be up to $\lceil \log(\delta/c_{\mathrm{viol}})/\log(\tau) \rceil$ outer iterations (an integer at least $1$ when $\delta < c_{\mathrm{viol}}$). Over $N_{\mathrm{upd}}$ penalty-update intervals, the total number of outer iterations is bounded by $N_{\mathrm{upd}} \cdot \lceil \log(\delta/c_{\mathrm{viol}})/\log(\tau) \rceil$. Placing $\lceil \cdot \rceil$ outside the product underestimates the required iteration count whenever $0 < \log(\delta/c_{\mathrm{viol}})/\log(\tau) < 1/N_{\mathrm{upd}}$ (for example, $K = 0$, $N_{\mathrm{upd}} = 8$, and $\log(\delta/c_{\mathrm{viol}})/\log(\tau) \in (0, 1/8)$ gives $N_{\mathrm{out}} = 1$, whereas $8$ penalty updates are needed before stopping). Consequently, the cumulative inner iteration count up to actual termination can exceed the bound $N_{\mathrm{tot}}$ computed from $N_{\mathrm{out}} = 1$.
- **Counterexamples**:
  - `Papers.arxiv_2607_02697.complexity_outer_ceil_counterexample` in [`Errata.lean`](Papers/arxiv_2607_02697/Errata.lean) builds `ceilWitnessAlg : ElasticALM 1 1 1` with $K = 0$, $\varepsilon_k = 0$, $\delta = 2/5$, $c_{\mathrm{viol}} = 1$, $\tau = 10^{-4}$, giving $N_{\mathrm{upd,orig}} = 8$ and $N_{\mathrm{out,orig}} = 1$, while neither (i) nor (ii) holds for any $k \le 2$ (and in particular for any $k \le 1$).
  - `Papers.arxiv_2607_02697.total_count_iterations_ceil_counterexample` in [`Errata.lean`](Papers/arxiv_2607_02697/Errata.lean) pairs the same `ceilWitnessAlg` with $\varepsilon_k = \max\{\min\{\epsilon, \delta_{\mathrm{low}}/4\}, (1/2)^k (1/40)\}$ (`K = 0`), giving $N_{\mathrm{out,orig}} = 1$ and $N_{\mathrm{tot,orig}} = 27200$, while the earliest stopping index is $k \ge 3 > 1$ with $\sum_{j=0}^k \text{innerSteps}_j \ge 35200 > 27200$.
- **Amended statements**: `outerIterBound` and `totalIterBound` in [`Complexity.lean`](Papers/arxiv_2607_02697/Complexity.lean) take `Nat.ceil` of `Real.log (delta / cviol) / Real.log alg.tau` before multiplying by `penUpdatesBound`, establishing `complexity_outer` (Theorem 4.1) and `total_count_iterations` (Theorem 4.2).

---

### 4. Missing Initial Scaling Factor `υ_0 ϱ_0` in Term 1 of `N_upd` (Theorem 4.1)

- **Source location**: `main.tex`, Theorem 4.1, Term 1 of Eq. (4.3) (line 1130) and proof lines 1287–1298 in `arXiv:2607.02697` (submitted `2026-07-02`, updated `2026-07-07`).
- **Printed formula**: Term 1 inside $N_{\mathrm{upd}}$ prints $\frac{\log(\delta_{\mathrm{low}} / (2 c_{\mathrm{D}}))}{\log\eta}$, and lines 1287–1298 write $\|\upsilon_k \hat\mu^k\| \le \eta^{u(k)} \mathrm{ext}(Y_{\mathrm{sg}}^g)$ and $\|\upsilon_k \hat\lambda^k\| \le \eta^{u(k)} \mathrm{ext}(Y_{\mathrm{sg}}^h)$.
- **Mathematical note**: Line 1189 correctly derives $\upsilon_k \varrho_k = \eta^{u(k)} \upsilon_0 \varrho_0$. Thus the bounds at lines 1287–1289 carry the factor $\upsilon_0 \varrho_0$: $\|\upsilon_k \hat\mu^k\| \le \eta^{u(k)} \upsilon_0 \varrho_0 \mathrm{ext}(Y_{\mathrm{sg}}^g)$ and $\|\upsilon_k \hat\lambda^k\| \le \eta^{u(k)} \upsilon_0 \varrho_0 \mathrm{ext}(Y_{\mathrm{sg}}^h)$, giving $c_{\mathrm{D}} \eta^{u(k)} \upsilon_0 \varrho_0 \le \delta_{\mathrm{low}}/2$ when $u(k) \ge \log(\delta_{\mathrm{low}} / (2 c_{\mathrm{D}} \upsilon_0 \varrho_0)) / \log\eta$. When $\upsilon_0 \varrho_0$ is large, omitting $\upsilon_0 \varrho_0$ from the denominator of Term 1 underestimates $N_{\mathrm{upd}}$ even after replacing `max` with `+` and placing $\lceil \cdot \rceil$ inside the product.
- **Counterexample**: `Papers.arxiv_2607_02697.complexity_outer_term1_counterexample` in [`Errata.lean`](Papers/arxiv_2607_02697/Errata.lean) exhibits an `ElasticALM 1 1 1` trajectory with $\upsilon_0 = 10^4$, $\varrho_0 = 1$, $Y_{\mathrm{sg}}^g = [0, 10^{-5}]$, $Y_{\mathrm{sg}}^h = [-1, 1]$, $\delta = 4$, $\delta_{\mathrm{low}} = 3$, yielding $N_{\mathrm{upd,orig}} = 1$, $N_{\mathrm{out,orig}} = 1$, and partially amended bound $1 + 1 \cdot 1 = 2$, while neither (i) nor (ii) holds for any $k \le 2$ (specifically failing at $k = 2$ after one genuine penalty decrease).
- **Formalized statement**: `penUpdatesBound` in [`Complexity.lean`](Papers/arxiv_2607_02697/Complexity.lean) includes `alg.upsilon0 * alg.rho 0` in the denominator of Term 1 (`deltaLow / (2 * cD * alg.upsilon0 * alg.rho 0)`), and `complexity_outer` proves the corrected bound.

---

### 5. Iteration-0 Offset `max K 1` vs `K` When `K = 0` (Theorem 4.1)

- **Source location**: `main.tex`, Algorithm 2 (line 349) and Theorem 4.1 (Eq. (4.2), line 1122, proof lines 1181 and 1209) in `arXiv:2607.02697` (submitted `2026-07-02`, updated `2026-07-07`).
- **Printed indexing**: Iteration counting starts at $k = 0$ (`for k = 0, 1, 2, ...`, line 350) with $V_{-1} \leftarrow +\infty$ (line 349), while the complexity proof switches to $k \ge 1$ at line 1209.
- **Mathematical note**: Because $V_{-1} = +\infty$, the check $V_0 \le \tau V_{-1}$ always succeeds at $k = 0$, forcing $\upsilon_1 = \upsilon_0$ (zero penalty decreases after iteration $0$). Consequently, when $K(\epsilon, \delta_{\mathrm{low}}) = 0$, $N_{\mathrm{upd}}(\delta, \delta_{\mathrm{low}}) \ge 1$, and $\delta < c_{\mathrm{viol}}$, the first penalty decrease occurs only at the end of iteration $k = 1$ (producing $\upsilon_2 = \gamma \upsilon_1$), so bare $K + N_{\mathrm{upd}} \cdot \lceil \log(\delta/c_{\mathrm{viol}})/\log(\tau) \rceil$ can still fall short by $1$ iteration even after applying repairs 2–4 above.
- **Counterexample**: `Papers.arxiv_2607_02697.complexity_outer_zero_K_counterexample` in [`Errata.lean`](Papers/arxiv_2607_02697/Errata.lean) exhibits an `ElasticALM 1 1 1` trajectory (`f(x) = (1/4) x`, $\upsilon_0 = 8$, $\tau = 1/20$, $\gamma = 1/10$, $\eta = 1/5$, $\delta = \delta_{\mathrm{low}} = 1$, $c_{\mathrm{viol}} = 2$, $K = 0$) where `penUpdatesBound = 1` and `K + 1 * 1 = 1`, yet neither (i) nor (ii) holds for $k \in \{0, 1\}$.
- **Formalized statement**: `outerIterBound` in [`Complexity.lean`](Papers/arxiv_2607_02697/Complexity.lean) begins the penalty-update counting phase at $\max\{K, 1\}$ (`max K 1 + penUpdatesBound ... * Nat.ceil (...)`).

---

### Additional Formalization Conventions

- **Subsequential convergence in Theorem 3.12 (`main.tex` line 940)**: Line 940 prints $x^k \to \bar x$ whereas line 937 indexes the sequence along $K$ and the proof uses subsequential convergence along $K$. `Papers.arxiv_2607_02697.ElasticALM.IsElasticALM.isStationary_of_hasExtendedSQN` assumes `Tendsto alg.x (atTop ⊓ 𝓟 K) (𝓝 xBar)`, strictly generalizing the printed statement.
- **Nonnegative `Nat.ceil` in `K(ε, δ_low)` and `N_upd`**: When a ratio inside a logarithm is $\ge 1$ (e.g., $\min\{\epsilon, \delta_{\mathrm{low}}/4\} \ge \varepsilon_0$ in Theorem 4.2 or $\delta_{\mathrm{low}} \ge 2 c_{\mathrm{D}} \upsilon_0 \varrho_0$ in Theorem 4.1), the logarithmic ratio $\log(\cdot)/\log(\gamma)$ is $\le 0$, and `Nat.ceil` returns `0`, matching the exact condition that zero steps/decreases are already sufficient.

## Source & Attribution

- **Title**: Elastically safeguarded augmented Lagrangian methods
- **Authors**: Ernesto G. Birgin, Alberto De Marchi, Patrick Mehlitz
- **Copyright**: Copyright © 2026 Ernesto G. Birgin, Alberto De Marchi, and Patrick Mehlitz (retained by the authors under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2607.02697](https://arxiv.org/abs/2607.02697) (`arXiv:2607.02697`, submitted `2026-07-02`, updated `2026-07-07`; formalized from `main.tex`, whose local archive metadata records `2026-07-02` without a `vN` version suffix)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), the source work and this adapted formalization are provided "as-is" without warranties or representations of any kind.
- **Modifications / Adaptation Notice**: All Lean 4 modules under [`Papers/arxiv_2607_02697/`](.) (`Defs.lean`, `Basic.lean`, `GlobalConvergence.lean`, `ConstraintQualifications.lean`, `Complexity.lean`, `Errata.lean`), [`Papers/arxiv_2607_02697.lean`](Papers/arxiv_2607_02697/), and this `README.md` constitute an AI-generated Lean 4 formalization adapted from the source preprint, translating its mathematical definitions, theorem statements, and proofs into Lean 4 and recording repaired formulas where statement discrepancies occur.
- **Non-Endorsement Notice**: No endorsement by, or affiliation with, the original authors or copyright holders is expressed or implied.

## Mathematical Scope & Verification Status

- **Axioms and toolchain**: All six modules and the umbrella [`Papers/arxiv_2607_02697.lean`](Papers/arxiv_2607_02697/) compile with zero `sorry`s in Lean 4 (`v4.36.0`, `module` system) and depend exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or unproven conjectures.
- **Covered sections (Sections 1–4)**:
  - Nonlinear programming problem `(NLP)`, Lagrangian and augmented Lagrangian functions, feasibility measure, approximate global optimality and approximate stationarity criteria, and bridges to `Optimization.NonlinearProgram`.
  - Algorithm 2 (elastically safeguarded augmented Lagrangian method), closed-form update dynamics, and standard and enhanced safeguarding decay properties.
  - Global convergence under approximate global minimization and approximate subproblem stationarity, approximate KKT (`AKKT`) stationarity, extended MFCQ, extended strong quasinormality, and projection/reset multiplier selection rules.
  - Worst-case outer iteration complexity and total inner iteration complexity bounds, together with concrete `EuclideanSpace ℝ (Fin 2)` joint intended-domain witnesses.
- **Omitted sections (Sections 5–6)**: Section 5 (Fortran/ALGENCAN numerical benchmarks on the CUTEst collection) and Section 6 (concluding remarks) are empirical/narrative and are not formalized.
- **Hypothesis fidelity & repairs**:
  - Matching Theorem 4.2 (`main.tex` lines 1354–1360), `ElasticALM.IsElasticALM.total_count_iterations` accepts the inner-solver complexity bound `innerSteps k ≤ c_in / (υ_k ε_k)^2` explicitly as a hypothesis.
  - Several convergence lemmas in `GlobalConvergence.lean` weaken `ContDiff ℝ 1` to `Continuous` or `Differentiable` where smoothness is unused, and `ElasticALM.IsElasticALM.isStationary_of_hasExtendedSQN` generalizes `x^k → xBar` to `x^k →_K xBar` (matching the proof of Theorem 3.12).
  - Example 3.14, Theorem 4.1, and Theorem 4.2 are proved in amended form; the exact printed variants are shown not to hold as stated via counterexample on `EuclideanSpace ℝ (Fin 1)` in [`Errata.lean`](Papers/arxiv_2607_02697/Errata.lean) and documented in `## Formalization Notes`.

## Section-to-Module Mapping

All namespace declarations live in `Papers.arxiv_2607_02697`.

| Source item (`main.tex`) | Module | Lean declaration(s) | Status |
|:--- |:--- |:--- |:--- |
| `(NLP)` (L49); notation `ext`, `max`, `min`, `[u,v]` (L158–162) | `Defs.lean` | `NLP`, `NLP.toNonlinearProgram`, `coordMax`, `coordMin`, `boxSet`, `setExtent` | Faithful |
| Subsequential limit notation `x^k →_K x̄` (L163–165) | `Basic.lean` | `tendsto_atTop_principal_iff_nth`, `exists_subseq_tendsto_of_bounded`, `exists_subseq_tendsto_top_of_unbounded`, `mapClusterPt_iff_exists_infinite_tendsto` | Faithful |
| Sec. 2.1 Lagrangian, stationarity, MFCQ (L184–210) | `Defs.lean`, `Basic.lean` | `NLP.IsFeasible`, `NLP.lagrangian`, `NLP.IsMultiplierFor`, `NLP.IsStationary`, `NLP.HasMFCQ`, `NLP.gradient_lagrangian`, `NLP.isStationary_iff_exists_isKKTPoint`, `NLP.hasMFCQ_iff_primal` | Faithful |
| Sec. 2.1 Augmented Lagrangian & subproblem criteria Eqs. (2.1)–(2.2) (L216–250) | `Defs.lean`, `Basic.lean` | `NLP.augLag`, `NLP.IsApproxGlobalMin`, `NLP.IsApproxStationary`, `NLP.gradient_augLag` | Faithful |
| Eqs. (2.3)–(2.4), gradient identity, Remark 2.1 (L255–285) | `Defs.lean`, `Basic.lean` | `ElasticALM.z`, `ElasticALM.mu`, `ElasticALM.lam`, `ElasticALM.mu_eq_coordMax`, `ElasticALM.mu_nonneg`, `ElasticALM.gradient_lagrangian_eq_gradient_augLag` | Faithful |
| Sec. 2.2 Algorithm 2 (L345–377) | `Defs.lean`, `Basic.lean` | `ElasticALM`, `ElasticALM.residual`, `ElasticALM.IsElasticALM`, `ElasticALM.updateCount`, `ElasticALM.IsElasticALM.upsilon_mul_rho_eq` | Faithful |
| Safeguarding properties Eqs. (2.6)–(2.7) (L383, L408) | `Basic.lean` | `ElasticALM.IsElasticALM.tendsto_upsilon_smul_muHat_zero`, `ElasticALM.IsElasticALM.tendsto_upsilon_smul_lamHat_zero`, `ElasticALM.IsElasticALM.tendsto_upsilon_mul_sq_zero` | Faithful |
| Lemma 3.1 (L441) | `GlobalConvergence.lean` | `ElasticALM.IsElasticALM.isFeasible_of_clusterPt` | Generalizes (`Continuous` instead of `C^1`) |
| Lemma 3.2 (L487) | `GlobalConvergence.lean` | `ElasticALM.IsElasticALM.eventually_mu_eq_zero_of_lt_zero` | Generalizes (`Continuous` instead of `C^1`) |
| Feasibility measure Eq. (3.1) & Theorem 3.3 (L523–539) | `Defs.lean`, `GlobalConvergence.lean` | `NLP.feasMeas`, `NLP.feasMeas_nonneg`, `NLP.feasMeas_eq_zero_iff`, `ElasticALM.IsElasticALM.isMinOn_feasMeas_of_isApproxGlobalMin` | Generalizes (`Continuous` instead of `C^1`) |
| Lemma 3.4 (L589) | `GlobalConvergence.lean` | `NLP.augLag_le_of_isFeasible` | Faithful |
| Theorem 3.5 (L621) | `GlobalConvergence.lean` | `ElasticALM.IsElasticALM.isMinOn_of_isApproxGlobalMin` | Generalizes (`Continuous` instead of `C^1`) |
| Theorem 3.6 (L698) | `GlobalConvergence.lean` | `ElasticALM.IsElasticALM.gradient_feasMeas_eq_zero_of_isApproxStationary` | Faithful |
| Definition 3.7 (L751) | `Defs.lean` | `NLP.IsAKKT` | Faithful |
| Theorem 3.8 (L781) | `GlobalConvergence.lean` | `ElasticALM.IsElasticALM.isAKKT_of_isApproxStationary_of_isFeasible` | Generalizes (`Differentiable` instead of `C^1`) |
| Definition 3.9 (L826) | `Defs.lean`, `ConstraintQualifications.lean` | `NLP.IsSingularExtMultiplier`, `NLP.HasExtendedMFCQ`, `NLP.HasExtendedSQN`, `NLP.HasExtendedMFCQ.hasExtendedSQN`, `NLP.HasExtendedMFCQ.hasMFCQ` | Faithful |
| Theorem 3.10 (L855) | `ConstraintQualifications.lean` | `ElasticALM.IsElasticALM.isStationary_of_hasExtendedMFCQ` | Faithful |
| Assumption 3.11 (L920) | `Defs.lean` | `ElasticALM.MultiplierDivergenceImpliesInfeasibility` | Faithful |
| Theorem 3.12 (L936) | `ConstraintQualifications.lean` | `ElasticALM.IsElasticALM.isStationary_of_hasExtendedSQN` | Generalizes (`x^k →_K xBar` for `x^k → xBar`) |
| Example 3.14 (L997) & Remark 3.16 (L1061) | `ConstraintQualifications.lean`, `Errata.lean` | `ElasticALM.IsElasticALM.multiplierDivergenceImpliesInfeasibility_of_projection`, `isStationary_of_projection_hasExtendedSQN`, `projection_neg_lamMin_counterexample` | Repaired (Note 1) |
| Remark 3.15 (zero-reset rule, L1043) | `ConstraintQualifications.lean` | `ElasticALM.IsElasticALM.multiplierDivergenceImpliesInfeasibility_of_muHat_le`, `ElasticALM.IsElasticALM.multiplierDivergenceImpliesInfeasibility_of_reset` | Faithful |
| Sec. 4 stopping criteria Eqs. (4.4)–(4.5) & perturbed feasibility `P_k` (L1140–1208) | `Defs.lean`, `Complexity.lean` | `NLP.pertFeasMeas`, `NLP.IsApproxKKTTol`, `NLP.IsApproxFeasStatTol`, `NLP.not_isApproxKKTTol_and_isApproxFeasStatTol`, `ElasticALM.residual_le_imp_isApproxKKTTol` | Faithful |
| Theorem 4.1 (L1109–1166) | `Complexity.lean`, `Errata.lean` | `penUpdatesBound`, `outerIterBound`, `ElasticALM.IsElasticALM.complexity_outer`, `complexity_outer_{max,ceil,term1,zero_K}_counterexample` | Repaired (Notes 2–5) |
| Theorem 4.2 (L1354–1370) | `Complexity.lean`, `Errata.lean` | `innerTolIndex`, `innerIterBound`, `totalIterBound`, `ElasticALM.IsElasticALM.total_count_iterations`, `total_count_iterations_ceil_counterexample` | Repaired (Note 3) |
| Intended-domain `EuclideanSpace ℝ (Fin 2)` witnesses | `ConstraintQualifications.lean`, `Complexity.lean` | `exists_hasExtendedSQN_not_hasExtendedMFCQ_fin2`, `exists_elasticALM_stationary_fin2`, `exists_complexity_witness_fin2` | Concrete witnesses |
