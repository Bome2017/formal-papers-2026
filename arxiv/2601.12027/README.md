# Generalizing the Fano Inequality Further (`arXiv:2601.12027v1`)

Lean 4 (`v4.36.0`) formalization of Raghav Bongole, Tobias J. Oechtering, and Mikael Skoglund, *"Generalizing the Fano inequality further"* (`arXiv:2601.12027v1`, Sections 3–6).

## Formalization Notes

This note records mathematical statement discrepancies and proof-step subtleties encountered while formalizing `bare_jrnl.tex` (`arXiv:2601.12027v1`, *"Generalizing the Fano inequality further"* by Raghav Bongole, Tobias J. Oechtering, and Mikael Skoglund). All counterexamples below are formalized and machine-checked under standard Lean axioms in [`Papers/arxiv_2601_12027/Errata.lean`](Papers/arxiv_2601_12027/Errata.lean) inside `namespace Papers.arxiv_2601_12027` on concrete `Bool × Bool` models satisfying every standing assumption of the paper, alongside the amended statements in [`Papers/arxiv_2601_12027/CVaRLowerBounds.lean`](Papers/arxiv_2601_12027/CVaRLowerBounds.lean).

---

### 1. Threshold Domain `t ≥ 0` in Corollary  (`bare_jrnl.tex` lines 1363–1383, `arXiv:2601.12027v1`)

### Note
Corollary  assumes $0 \le L(M, X) \le L_{\max}$ (with $L_{\max} > 0$) and fixes an arbitrary $t \in \mathbb{R}$, defining
\[
  \phi_t(l):= \frac{(l - t)_+}{L_{\max}} \in [0, 1], \qquad
  b_t:= \frac{1}{L_{\max}} \mathbb{E}_{\mu, Q}\bigl[(L - t)_+\bigr],
\]
and claiming $\mathbb{E}_{\mu, P^{M,\mathrm{ALG}}}[(L - t)_+] \ge L_{\max} \, a_f^-(B; b_t)$.

When $t < 0$, two issues occur:
1. **Range violation**: For $l \in [0, L_{\max}]$ and $t < 0$, $(l - t)_+ = l - t$ can reach $L_{\max} - t > L_{\max}$, so $\phi_t(l)$ can exceed $1$ and Theorem  does not apply to $\phi_t$.
2. **Failure of the inequality even when $b_t \in [0, 1]$**: Even when the benchmark expectation $b_t = \mathbb{E}_{\mu, Q}[(L - t)_+] / L_{\max}$ lies in $[0, 1]$, the lower bound $\mathbb{E}_{\mu, P^{M,\mathrm{ALG}}}[(L - t)_+] \ge L_{\max} \, a_f^-(B; b_t)$ can fail strictly.

### Counterexamples
* **`erratum_cor_hinge_lower_out_of_range`**: Take $L_{\max} = 2$, $L(m, x) = 2 \cdot \mathbf{1}\{x = \mathrm{true}\} \in [0, 2]$, and $t = -1$. Then $\phi_{-1}(L(\mathrm{true}, \mathrm{true})) = 3/2 \notin [0, 1]$.
* **`erratum_cor_hinge_lower_ineq_false`**: On $\mathcal{M} = \mathcal{X} = \mathrm{Bool}$ with Pearson $\chi^2$ generator $f(u) = (u - 1)^2$, prior $\mu = \mathrm{Bern}(1/2)$, reference $Q = \mathrm{Bern}(1/2)$, Markov kernel $\kappa(\mathrm{false}) = \mathrm{Bern}(0)$, $\kappa(\mathrm{true}) = \mathrm{Bern}(1/2)$, $L_{\max} = 2$, $L(m, x) = \mathbf{1}\{x = \mathrm{true}\} \in [0, 2]$, and $t = -3/2$:
  - $B = \mathbb{E}_{M \sim \mu} D_f(\kappa(M) \Vert Q) = \frac{1}{2}(1 + 0) = \frac{1}{2}$,
  - $b_{-3/2} = \frac{1}{2}\mathbb{E}_{\mu \otimes Q}[(L + 3/2)_+] = \frac{1}{2}\bigl(\frac{1}{2}\cdot \frac{3}{2} + \frac{1}{2}\cdot \frac{5}{2}\bigr) = 1 \in [0, 1]$,
  - $a_f^-(1/2; 1) = 1$ (since $D_f(\mathrm{Bern}(a) \Vert \mathrm{Bern}(1)) = +\infty$ for all $a < 1$), so $L_{\max} \, a_f^-(B; b_{-3/2}) = 2$,
  - whereas $\mathbb{E}_{\mu \otimes \kappa}[(L + 3/2)_+] = \frac{1}{2}\cdot \frac{3}{2} + \frac{1}{2}\bigl(\frac{1}{2}\cdot \frac{3}{2} + \frac{1}{2}\cdot \frac{5}{2}\bigr) = \frac{7}{4} < 2$.

### Amended Statement
Restricting to $0 < L_{\max}$ and $t \ge 0$ guarantees $\phi_t(l) \in [0, 1]$ for all $l \in [0, L_{\max}]$ (`hingeTransform_mem_Icc`) and yields the valid lower bound (`hingeExcessExpectation_lower` and `hingeExcessExpectation_lower_kernel`).

---

### 2. Threshold Domain and Attainment Convention in Corollary  (`bare_jrnl.tex` lines 1386–1398, `arXiv:2601.12027v1`)

### Note
Corollary  applies Corollary  for each $t \in \mathbb{R}$ and writes
\[
  \mathrm{CVaR}_\alpha(L) \ge \min_{t \in \mathbb{R}} \Bigl\{\, t + \frac{L_{\max}}{1 - \alpha} \, a_f^-(B; b_t) \,\Bigr\}.
\]
This exhibits one domain discrepancy and one convention-dependent attainment subtlety:
1. **Negative thresholds $t < 0$**: For $t < \mathbb{E}_{\mu, Q}[L] - L_{\max} \le 0$, we have $b_t = (\mathbb{E}_{\mu, Q}[L] - t) / L_{\max} > 1$, so $\mathrm{Bern}(b_t)$ and $a_f^-(B; b_t)$ are not defined on all of $\mathbb{R}$; moreover, even at negative $t$ where $b_t \in [0, 1]$, the proof step *"Apply Cor. `\ref{cor:hinge-lower}` for each $t$"* fails because the pointwise comparison $t + \frac{L_{\max}}{1 - \alpha} a_f^-(B; b_t) \le t + \frac{1}{1 - \alpha}\mathbb{E}_{\mu \otimes \kappa}[(L - t)_+]$ can reverse strictly.
2. **Minimum attainment (`min` vs. `inf`) at $b_0 = 1$ and $B < \infty$ (convention-dependent)**: `bare_jrnl.tex` line 623 defines $D_f(P \Vert Q) := \int q \, f(p/q)\,d\lambda$ without explicitly specifying the $q = 0$ boundary convention ($0 \cdot f(p/0)$), while citing Polyanskiy–Wu `[polyanskiy2025information]` at line 848. Under the strict absolute-continuity convention used by `InformationTheory.fDiv` ($D_f(P \Vert Q) = +\infty$ whenever $P \not\ll Q$), $D_f(\mathrm{Bern}(a) \Vert \mathrm{Bern}(1)) = +\infty$ for every $a < 1$ regardless of the recession limit $f'(\infty) := \lim_{t \to \infty} f(t)/t$; consequently, for finite-recession generators such as $f(u) = (\max(1 - u, 0))^2$ (with $f'(\infty) = 0$), the map $q \mapsto a_f^-(B; q)$ jumps upward to $1$ at $q = 1$ when $B < \infty$, so if $b_0 = 1$ (e.g. $L \equiv L_{\max}$) the objective $g(t)$ jumps upward at $t = 0$ and $\inf_{t \ge 0} g(t) = \inf_{t \in [0, L_{\max}]} g(t)$ is not attained on $[0, L_{\max}]$ or $[0, \infty)$. By contrast, under the Polyanskiy–Wu recession convention $0 \cdot f(p/0) := p \, f'(\infty)$ (or under `InformationTheory.fDiv` whenever $f'(\infty) = +\infty$, such as KL divergence or Pearson $\chi^2$), $(a, q) \mapsto D_f(\mathrm{Bern}(a) \Vert \mathrm{Bern}(q))$ is jointly lower semicontinuous on $[0, 1]^2$, so $q \mapsto a_f^-(B; q)$ is lower semicontinuous at $q = 1$ and the minimum over $[0, L_{\max}]$ is attained (for instance, with $f(u) = (\max(1 - u, 0))^2$, Polyanskiy–Wu gives $D_f^{\mathrm{PW}}(\mathrm{Bern}(a) \Vert \mathrm{Bern}(1)) = (1 - a)^2$, $a_f^{-,\mathrm{PW}}(1/4; 1) = 1/2$, and attainment at $t = 0$ with value $2/3$).

### Counterexamples
* **`erratum_cor_cvar_lower_bt_neg_t`**: In the `Bool × Bool` model from `erratum_cor_hinge_lower_ineq_false` (using Pearson $\chi^2$ $f(u) = (u - 1)^2$, which satisfies $f'(\infty) = +\infty$ and is convention-independent) with $\alpha = 1/2$, we have $b_{-2} = 5/4 \notin [0, 1]$, while at $t = -3/2$ (where $b_{-3/2} = 1 \in [0, 1]$) the variational objective equals $-3/2 + \frac{2}{1 - 1/2} \cdot 1 = \frac{5}{2}$, strictly exceeding both the Rockafellar–Uryasev objective $-3/2 + 2 \cdot \frac{7}{4} = 2$ and $\mathrm{CVaR}_{1/2}(L) \le \frac{1}{2}$.
* **`erratum_cor_cvar_lower_bt_unattained_min`** *(strict-AC `InformationTheory.fDiv` convention)*: On $\mathcal{M} = \mathcal{X} = \mathrm{Bool}$ with $f(u) = (\max(1 - u, 0))^2$ (convex on $(0, \infty)$ with $f(1) = 0$ and finite recession $f'(\infty) = 0$), $\mu = Q = \mathrm{Bern}(1/2)$, $\kappa(\mathrm{false}) = \mathrm{Bern}(0)$, $\kappa(\mathrm{true}) = \mathrm{Bern}(1/2)$, $L_{\max} = 1$, constant loss $L \equiv 1$, and $\alpha = 1/4$:
  - $B = \frac{1}{4} < \infty$, $b_t = 1 - t > 1$ for every $t < 0$, and $b_t = (1 - t)_+ \in [0, 1]$ for all $t \ge 0$ with $b_0 = 1$.
  - Under the strict-AC convention of `InformationTheory.fDiv`, $b_0 = 1$ gives $a_f^-(1/4; 1) = 1$, so $g(0) = \frac{4}{3}$.
  - For $t \in (0, 3/4]$, $b_t = 1 - t \in (0, 1)$ gives $a_f^-(1/4; 1 - t) = 1 - t - \frac{1}{2}\sqrt{1 - t}$, hence $g(t) = \frac{2}{3} + \frac{1}{3}\bigl(1 - \sqrt{1 - t}\bigr)^2 > \frac{2}{3}$, with $\lim_{t \downarrow 0} g(t) = \frac{2}{3}$.
  - For $t > 3/4$, $g(t) \ge t > \frac{3}{4} > \frac{2}{3}$.
  - Consequently, under `InformationTheory.fDiv`, $g(t) > \frac{2}{3}$ for every $t \ge 0$ while $\inf_{t \ge 0} g(t) = \inf_{t \in [0, 1]} g(t) = \frac{2}{3}$, so no minimum exists on $[0, 1]$ or $[0, \infty)$ (whereas under the Polyanskiy–Wu recession convention $0 \cdot f(p/0) := p \, f'(\infty)$, $g^{\mathrm{PW}}(0) = \frac{2}{3}$ attains the minimum).

### Amended Statements
* **Unconditional infimum bounds**: `cvar_lower_bt_sInf`, `cvar_lower_bt_sInf_kernel`, `cvar_lower_bt_sInf_Ici`, and `cvar_lower_bt_sInf_Ici_kernel` establish the lower bound using the infimum over $[0, L_{\max}]$ or $[0, \infty)$ without extra hypotheses (noting that for $L \in [0, L_{\max}]$, the Rockafellar–Uryasev minimum for $\mathrm{CVaR}_\alpha(L)$ is attained inside $[0, L_{\max}]$).
* **Attained minimum bounds**: `cvar_lower_bt_isMinOn` and `cvar_lower_bt_isMinOn_kernel` establish existence of an attained minimum $t_{\min} \in [0, L_{\max}]$ (which is simultaneously a global minimum over $[0, \infty)$) under the sharp condition $(b_0 : \mathbb{R}) < 1 \vee B = \infty$ for arbitrary convex generators under `InformationTheory.fDiv`.

---

### 3. Pointwise Substitution vs. Global Minimum in Corollary  (`bare_jrnl.tex` lines 1400–1417, `arXiv:2601.12027v1`)

### Proof-Step Note
Corollary  deduces
\[
  \mathrm{CVaR}_\alpha(L) \ge \min_{t \in \mathbb{R}} \Bigl\{\, t + \frac{L_{\max}}{1 - \alpha} \, \bigl[\, b_t - \sqrt{I_{\mu, \mathrm{ALG}}(M; X) / 2} \,\bigr]_+ \,\Bigr\}
\]
by plugging $a_{\mathrm{KL}}^-(B; b) \ge [b - \sqrt{B/2}]_+$ into Corollary  over $t \in \mathbb{R}$.

Because Corollary  only holds on $t \ge 0$, pointwise substitution at $t < 0$ does not directly bound the Rockafellar–Uryasev objective or $\mathrm{CVaR}_\alpha(L)$ at negative $t$: for example, if $L \equiv 0$, $I = 0$, $L_{\max} = 1$, $\alpha = 1/2$, and $t = -1$, then $\mathrm{CVaR}_{1/2}(L) = 0$ whereas $-1 + 2 \cdot [1 - 0]_+ = 1 > 0$ (`erratum_cor_cvar_lower_kl_mixture_neg_t`). In addition, when $I_{\mu, \mathrm{ALG}}(M; X) = +\infty$, $[b_t - \sqrt{I/2}]_+ = 0$ reduces the objective to $t \mapsto t$, which has no minimum on $\mathbb{R}$.

Whenever $I_{\mu, \mathrm{ALG}}(M; X) < \infty$, however, the stated global minimum inequality over $t \in \mathbb{R}$ **holds** (`cvar_lower_kl_mixture`, `cvar_lower_kl_mixture_sInf`, `cvar_lower_kl_mixture_kernel`): since $0 \le L \le L_{\max}$ implies $b_t = b_0 - t / L_{\max}$ for all $t \le 0$, the objective $g(t) = t + \frac{L_{\max}}{1 - \alpha}[b_t - \sqrt{I/2}]_+$ has negative slope $-\frac{\alpha}{1 - \alpha} < 0$ on $(-\infty, \min(0, L_{\max}(b_0 - \sqrt{I/2}))]$ and equals $t$ on $[L_{\max}, \infty)$, so its global minimum over $\mathbb{R}$ is attained on $[\min(0, L_{\max}(b_0 - \sqrt{I/2})), L_{\max}]$ and is bounded above by the infimum over $[0, L_{\max}]$ (`cvar_lower_kl_mixture_Icc`).

---

### 4. Boundary Continuity Step in Proof of Theorem  (`bare_jrnl.tex` line 1159, `arXiv:2601.12027v1`)

### Proof-Step Note
In the *(Two–sided bound)* step of the proof of Theorem  (`bare_jrnl.tex` line 1159), the text states: *"For fixed $b \in [0, 1]$, the map $a \mapsto D_f(\mathrm{Bern}(a) \Vert \mathrm{Bern}(b))$ is continuous and convex on $[0, 1]$."*

At the boundary values $b = 0$ and $b = 1$, this map is lower semicontinuous rather than continuous on $[0, 1]$: for example, with $f(u) = (u - 1)^2$ and $b = 0$, we have $D_f(\mathrm{Bern}(0) \Vert \mathrm{Bern}(0)) = 0$ while $D_f(\mathrm{Bern}(a) \Vert \mathrm{Bern}(0)) = +\infty$ for every $a \in (0, 1]$ (`erratum_thm_bern_ball_endpoint_discontinuous`). Because lower semicontinuity and monotonicity away from $b$ on $[0, 1]$ (`InformationTheory.lowerSemicontinuous_binaryFDiv`) still imply that every sublevel set $\{a \in [0, 1] : D_f(\mathrm{Bern}(a) \Vert \mathrm{Bern}(b)) \le B\}$ is a closed subinterval $[a_f^-(B; b), a_f^+(B; b)]$, Theorem  holds in full generality without additional hypotheses (`generalized_interactive_fano` and `generalized_interactive_fano_kernel`).

## Source & Attribution

* **Title**: *Generalizing the Fano inequality further*
* **Authors**: Raghav Bongole, Tobias J. Oechtering, Mikael Skoglund
* **Copyright**: Copyright © 2026 Raghav Bongole, Tobias J. Oechtering, Mikael Skoglund (retained by the authors under the CC BY 4.0 license)
* **Source**: <https://arxiv.org/abs/2601.12027> (`arXiv:2601.12027v1`, submitted 2026-01-17, revised 2026-01-21)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
* **Disclaimer of Warranties**: Pursuant to Section 5 of the CC BY 4.0 license (<https://creativecommons.org/licenses/by/4.0/legalcode>), the source preprint and this adapted formalization are provided "as-is" without warranties of any kind, express or implied.
* **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2601_12027.lean` and `Papers/arxiv_2601_12027/*.lean`) and companion documentation (`Papers/arxiv_2601_12027/README.md`) constitute an AI-generated formalization adapted from `arXiv:2601.12027v1`, translating the mathematical definitions, theorem statements, and proofs into Lean 4 and adding formal counterexamples and domain/attainment refinements. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Compiled TeX Coverage**: Covers every compiled mathematical definition, lemma, theorem, corollary, and mathematical remark in `bare_jrnl.tex` (`arXiv:2601.12027v1`, Sections 3–6), omitting uncompiled `\iffalse ... \fi` draft blocks and narrative introductory/concluding discussion (Sections 1, 2, 7, 8). Joint prior-predictive divergence bounds hold on arbitrary measurable spaces, while fiberwise kernel-integral disintegration forms (`*_kernel`) use `MeasurableSpace.CountableOrCountablyGenerated`.
* **Domain & Attainment Refinements**: As detailed in `## Formalization Notes` and witnessed by explicit `Bool × Bool` counterexamples in `Papers/arxiv_2601_12027/Errata.lean`, the hinge and general $f$-divergence `CVaR` bounds require `0 < L_max` and `0 ≤ t`; moreover, under the strict absolute-continuity convention of `InformationTheory.fDiv` ($D_f(P \Vert Q) = \infty$ when $P \not\ll Q$, whereas the source leaves $0 \cdot f(p/0)$ unspecified), minimum attainment on `[0, L_max]` / `[0, ∞)` requires `(hingeBenchmarkProb ... 0 : ℝ) < 1 ∨ B = ⊤` for general generators (since finite-recession generators like $(\max(1 - u, 0))^2$ need not attain a minimum at `b_0 = 1, B < ∞`, unlike under the Polyanskiy–Wu recession convention $0 \cdot f(p/0) = p\,f'(\infty)$ or when $f'(\infty) = \infty$). Both unconditional infimum forms (`cvar_lower_bt_sInf`, `cvar_lower_bt_sInf_Ici`) and attained minimum forms (`cvar_lower_bt_isMinOn`), as well as the global minimum over `ℝ` for the KL-mixture `CVaR` bound (`cvar_lower_kl_mixture`, `cvar_lower_kl_mixture_sInf`, `cvar_lower_kl_mixture_kernel`), are formalized.

## Module Structure

* [`Papers/arxiv_2601_12027.lean`](Papers/arxiv_2601_12027/): Top-level umbrella re-exporting all five modules below.
* [`Papers/arxiv_2601_12027/Defs.lean`](Papers/arxiv_2601_12027/Defs.lean): Interactive statistical decision-making (ISDM) quantities (`quantileSuccessProb`, `transformExpectation`, `benchmarkTransformExpectation`, `transformProb`, `benchmarkTransformProb`), bounded normalized hinge transforms (`hingeTransform`, `hingeExcessExpectation`, `hingeBenchmarkProb`, `hingeBenchmarkProbFun`), variational `CVaR` objectives (`cvarSublevelObj`, `cvarKlMixtureObj`), and a non-vacuity witness (`exists_interactiveFano_witness_bool`).
* [`Papers/arxiv_2601_12027/InteractiveFano.lean`](Papers/arxiv_2601_12027/InteractiveFano.lean): Randomized $f$-divergence data processing (`randomized_kernel_fDiv_le`, `randomized_map_fDiv_le`), Bernoulli $f$-divergence monotonicity/antitonicity (`bernoulli_fDiv_monotoneOn`, `bernoulli_fDiv_antitoneOn`), interactive quantile Fano tail lower bounds (`interactive_quantile_fano_pointwise`, `interactive_quantile_fano_kernel_pointwise`, `interactive_quantile_fano`, `interactive_quantile_fano_kernel`), and Markov expected-risk lower bounds (`expected_risk_lower_of_interactive_quantile_fano`, `expected_risk_lower_of_interactive_quantile_fano_kernel`).
* [`Papers/arxiv_2601_12027/BoundedTransformFano.lean`](Papers/arxiv_2601_12027/BoundedTransformFano.lean): Generalized interactive Fano inequalities for `[0, 1]`-valued and `[a, b]`-valued transforms (`generalized_interactive_fano_binaryFDiv`, `generalized_interactive_fano_binaryFDiv_kernel`, `generalized_interactive_fano`, `generalized_interactive_fano_kernel`, `generalized_interactive_fano_Icc`), randomized indicator recovery (`randomized_indicator_ae_eq`), one-sided calibrated threshold infimum corollaries (`boundedTransform_fano_calibrated_pointwise`, `boundedTransform_fano_calibrated`, `boundedTransform_fano_calibrated_nonneg`, `boundedTransform_fano_calibrated_of_nonempty` and kernel counterparts), and recovery of the quantile Fano bound (`interactive_quantile_fano_of_boundedTransform`, `interactive_quantile_fano_sSup_of_boundedTransform`).
* [`Papers/arxiv_2601_12027/CVaRLowerBounds.lean`](Papers/arxiv_2601_12027/CVaRLowerBounds.lean): Hinge excess-loss lower bounds (`hingeExcessExpectation_eq_mul_transformExpectation`, `hingeExcessExpectation_lower`, `hingeExcessExpectation_lower_kernel`), general $f$-divergence `CVaR` lower bounds (`cvarSublevelObj_le_rockafellarUryasevObj`, `cvar_lower_bt_sInf`, `cvar_lower_bt_sInf_Ici`, `cvar_lower_bt_isMinOn` and kernel counterparts), and explicit KL + mixture mutual-information `CVaR` lower bounds (`cvar_lower_kl_mixture_Icc`, `cvar_lower_kl_mixture`, `cvar_lower_kl_mixture_sInf`, `cvar_lower_kl_mixture_kernel`).
* [`Papers/arxiv_2601_12027/Errata.lean`](Papers/arxiv_2601_12027/Errata.lean): Explicit `Bool × Bool` counterexamples for negative thresholds in the hinge and `CVaR` corollaries, unattained minimum at `b_0 = 1` under strict-AC `fDiv`, negative-threshold pointwise substitution in the KL-mixture corollary, and endpoint discontinuity at `b = 0` in the Bernoulli $f$-divergence proof step.
* Companion paper-independent foundations in `PaperLib/InformationTheory/FDivergence/Bernoulli.lean` and `PaperLib/InformationTheory/FDivergence/KernelExt.lean`.

## Source Correspondence (`arXiv:2601.12027v1`)

All paper declarations in `Papers/arxiv_2601_12027/*.lean` live inside `namespace Papers.arxiv_2601_12027` (built on canonical carriers from `ProbabilityTheory` and `InformationTheory`).

| Source (`bare_jrnl.tex` lines) | Source Statement / Concept | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 3 (581–628) | Randomized kernel $T$, $D_f$, $\mathrm{Bern}(p)$, $I_{\mu,\mathrm{ALG}}(M; X)$ | `ProbabilityTheory.Kernel.randomized`, `InformationTheory.fDiv`, `InformationTheory.binaryFDiv`, `InformationTheory.channelMutualInfo` |
| Section 4 (646–670) | ISDM prior-predictive law $\mu \otimes P^{M,\mathrm{ALG}}$ and benchmark $\mu \otimes Q$ | `quantileSuccessProb`, `transformExpectation`, `benchmarkTransformExpectation`, `transformProb`, `benchmarkTransformProb`, `exists_interactiveFano_witness_bool` |
| Lemma  (848–882) | Data processing inequality for randomized kernels and maps | `randomized_kernel_fDiv_le`, `randomized_map_fDiv_le` (`ProbabilityTheory.Kernel.randomized_compMeasure`, `InformationTheory.fDiv_randomized_comp_le`, `InformationTheory.fDiv_map_prod_le`) |
| Lemma  (887–891) | Monotonicity and antitonicity of $x \mapsto D_f(\mathrm{Bern}(x) \Vert \mathrm{Bern}(y))$ | `bernoulli_fDiv_monotoneOn`, `bernoulli_fDiv_antitoneOn` (`InformationTheory.monotoneOn_binaryFDiv_Ici`, `InformationTheory.antitoneOn_binaryFDiv_Iic`) |
| Theorem  (906–1021) | Interactive quantile Fano tail lower bound | `interactive_quantile_fano_pointwise`, `interactive_quantile_fano_kernel_pointwise`, `interactive_quantile_fano`, `interactive_quantile_fano_kernel` |
| Remark "From tail to expectation" (1032–1044) | Markov expected-risk lower bound from quantile Fano | `expected_risk_lower_of_interactive_quantile_fano`, `expected_risk_lower_of_interactive_quantile_fano_kernel` |
| Theorem  (1052–1166) | Generalized interactive Fano inequality (Bernoulli divergence, $[a_f^-, a_f^+]$ interval & affine rescaling) | `generalized_interactive_fano_binaryFDiv`, `generalized_interactive_fano_binaryFDiv_kernel`, `generalized_interactive_fano`, `generalized_interactive_fano_kernel`, `generalized_interactive_fano_Icc` |
| Remark (1174–1200) | Randomized bit $\mathbf{1}\{U \le \mathbf{1}\{L < \Delta\}\} = \mathbf{1}\{L < \Delta\}$ a.s. | `randomized_indicator_ae_eq` |
| Corollary  (1227–1283) | One-sided calibrated bounded-transform Fano infimum bound | `boundedTransform_fano_calibrated_pointwise`, `boundedTransform_fano_calibrated_kernel_pointwise`, `boundedTransform_fano_calibrated`, `boundedTransform_fano_calibrated_kernel`, `boundedTransform_fano_calibrated_nonneg`, `boundedTransform_fano_calibrated_nonneg_kernel`, `boundedTransform_fano_calibrated_of_nonempty`, `boundedTransform_fano_calibrated_kernel_of_nonempty` |
| Remark "Recovery of Chen--et al. Thm. 2" (1310–1314) | Recovery of quantile Fano from bounded-transform corollary | `interactive_quantile_fano_of_boundedTransform`, `interactive_quantile_fano_sSup_of_boundedTransform` |
| Corollary  (1363–1383) | Hinge excess-loss lower bound $\mathbb{E}[(L - t)_+] \ge L_{\max} a_f^-(B; b_t)$ (for $t \ge 0$, $L_{\max} > 0$) | `hingeTransform`, `hingeExcessExpectation`, `hingeBenchmarkProb`, `hingeExcessExpectation_eq_mul_transformExpectation`, `hingeExcessExpectation_lower`, `hingeExcessExpectation_lower_kernel` |
| Corollary  (1386–1398) | General $f$-divergence variational $\mathrm{CVaR}_\alpha(L)$ lower bound | `cvarSublevelObj`, `cvarSublevelObj_le_rockafellarUryasevObj`, `cvarSublevelObj_le_rockafellarUryasevObj_kernel`, `cvar_lower_bt_sInf`, `cvar_lower_bt_sInf_kernel`, `cvar_lower_bt_sInf_Ici`, `cvar_lower_bt_sInf_Ici_kernel`, `cvar_lower_bt_isMinOn`, `cvar_lower_bt_isMinOn_kernel` |
| Corollary  (1400–1417) | Explicit KL + mixture mutual-information $\mathrm{CVaR}_\alpha(L)$ lower bound | `cvarKlMixtureObj`, `cvar_lower_kl_mixture_Icc`, `cvar_lower_kl_mixture`, `cvar_lower_kl_mixture_sInf`, `cvar_lower_kl_mixture_kernel` |
| Section 6 discrepancies | Explicit `Bool × Bool` counterexamples for domain, attainment, and continuity notes | `erratum_cor_hinge_lower_out_of_range`, `erratum_cor_hinge_lower_ineq_false`, `erratum_cor_cvar_lower_bt_neg_t`, `erratum_cor_cvar_lower_bt_unattained_min`, `erratum_cor_cvar_lower_kl_mixture_neg_t`, `erratum_thm_bern_ball_endpoint_discontinuous` |
