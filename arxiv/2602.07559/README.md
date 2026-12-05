# VERIFY-RL: Verifiable Recursive Decomposition for Reinforcement Learning in Mathematical Reasoning

Lean 4 formalization of the mathematical framework, verification theory, recursive decomposition trees, topological curriculum construction, and GRPO reinforcement learning formulation in **arXiv:2602.07559v1** (`VerifyRL.tex`).

## Formalization Notes

The notes below record a mathematical discrepancy identified while formalizing `VerifyRL.tex` (`arXiv:2602.07559v1`, Kaleem Ullah Qasim, Jiashu Zhang, Hao Li, and Muhammad Kafeel Shaheen).

### 1. Strict Nesting-Depth Decrease in Product-Rule Decomposition

- **Source location**: `VerifyRL.tex` (`arXiv:2602.07559v1`), Section 3.2 (`sec:decomposition`), Definition 6 (`def:verifiable`, item **V1**, lines 385–386) and Theorem 2 (`thm:product`, lines 439–448).
- **Note**:
  - Definition 6 (**V1**) requires strict nesting-depth decrease $\delta(c_i) < \delta(p)$ for composition-based decomposition rules, explicitly listing both the chain rule and the product rule (`(chain rule, product rule)`), while permitting weak inequality $\delta(c_i) \leq \delta(p)$ only for the sum rule.
  - Theorem 2 (`thm:product`) states that for any product $p = u(x) \cdot v(x)$ with $\frac{\partial u}{\partial x} \neq 0$ and $\frac{\partial v}{\partial x} \neq 0$, each child $c \in \{u, v\}$ satisfies **V1–V3**. Its proof writes: *"$\delta(p) = \max(\delta(u), \delta(v))$, so $\delta(c) \leq \delta(p)$. Strict inequality holds when either factor contains compositions."*
  - Because $\delta(u \cdot v) = \max(\delta(u), \delta(v))$, at most one of the two factors $u, v$ can satisfy $\delta(c) < \delta(u \cdot v)$. Specifically:
    1. When $\delta(u) = \delta(v)$ (even when both factors contain compositions), neither factor satisfies $\delta(c) < \delta(u \cdot v)$.
    2. When $\delta(u) > \delta(v)$ (for instance, when $u$ contains a nested composition and $v$ is shallower), the shallower factor $v$ satisfies $\delta(v) < \delta(u \cdot v)$, whereas the deeper factor $u$ satisfies $\delta(u) = \delta(u \cdot v)$ and therefore violates strict **V1**.
  - Note that the pseudocode algorithm `Decompose(p)` in Figure 2 (`fig:algorithms`, lines 302–306) explicitly filters each product factor $c \in [u, v]$ through `Verify(p, c)` ($\delta(c) < \delta(p)$), so the recursive decomposition tree and curriculum construction algorithm remain valid and terminating.
- **Lean counterexamples & adjusted formulations** (`Papers/arxiv_2602_07559/CalculusRules.lean`):
  - `product_rule_not_both_strict`: proves $\neg(\mathrm{isVerifiableEdge}\ (u \cdot v)\ u\ \mathrm{product} \land \mathrm{isVerifiableEdge}\ (u \cdot v)\ v\ \mathrm{product})$ for all expressions $u, v$.
  - `product_rule_counterexample_equal_depth`: exhibits $p = \sin(x) \cdot e^x$ (`exprEqualDepthProduct`), which is everywhere regular on $\mathbb{R}$ with non-vanishing derivatives at $x = 0$ ($\cos(0) = 1 \neq 0$, $e^0 = 1 \neq 0$), yet neither factor satisfies strict `.product` verifiability.
  - `product_rule_counterexample_fig1`: exhibits $p = \sin(x^2) \cdot e^x$ (`exprFig1Product`, the benchmark expression in Figure 1), which is everywhere regular on $\mathbb{R}$ with non-vanishing derivatives at $x = 1$ ($2\cos(1) \neq 0$, $e^1 \neq 0$), yet only the shallower factor $e^x$ satisfies strict `.product` verifiability while the compositional factor $\sin(x^2)$ violates strict **V1**.
  - `product_rule_weak_verifiable_left`, `product_rule_weak_verifiable_right`, `product_rule_strict_v1_iff_left`, and `product_rule_strict_v1_iff_right`: establish the sharp amended statements—both product children satisfy weak **V1** ($\delta(c) \leq \delta(u \cdot v)$) together with **V2–V3** and strict syntactic size decrease ($c.\mathrm{size} < (u \cdot v).\mathrm{size}$), and a factor satisfies strict **V1** if and only if its nesting depth is strictly less than that of the sibling factor.

## Source & Attribution

- **Title**: *VERIFY-RL: Verifiable Recursive Decomposition for Reinforcement Learning in Mathematical Reasoning*
- **Author(s)**: Kaleem Ullah Qasim, Jiashu Zhang, Hao Li, Muhammad Kafeel Shaheen
- **Copyright**: Copyright © 2026 Kaleem Ullah Qasim, Jiashu Zhang, Hao Li, Muhammad Kafeel Shaheen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.07559 (`arXiv:2602.07559v1`); arXiv cs.AI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Formalizes all mathematical definitions, propositions, lemmas, theorems, algorithms, and evaluation metrics in Sections 3.1–3.5 and Section 4.1.3 of `arXiv:2602.07559v1` (`VerifyRL.tex`). Empirical LLM training runs and benchmark tables on Qwen3 and DeepSeek-R1 models in Sections 4–5 are outside the scope of deductive formalization.

## Module Structure

| Module | Source Correspondence | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2602_07559/Expression.lean` | Section 3.1 (`sec:problem`), Definitions 1–3 (`def:expr_tree`, `def:depth`, `def:difficulty`), Table 1–2 benchmarks | Symbolic expressions over `{\sin, \cos, \exp, \log, \tan, x^n}` and `{+, \times, \circ}`, rose expression trees, subtree relation, nesting depth `\delta`, open regularity domains with continuity, and difficulty classes `D_1`–`D_5`. |
| `Papers/arxiv_2602_07559/CalculusRules.lean` | Section 3.2 (`sec:decomposition`), Definitions 4–6 (`def:containment`, `def:solution_containment`, `def:verifiable`), Theorems 1–2 (`thm:chain`, `thm:product`), Lemma 1 (`lem:sum`) | Symbolic differentiation `\sigma`, analytical `HasDerivAt` soundness on open regularity domains, structural and solution containment, V1–V3 edge predicates, chain and sum rule verifiability, and product rule counterexamples and weak-V1 repairs (see `## Formalization Notes`). |
| `Papers/arxiv_2602_07559/DecompositionTree.lean` | Definition 7 (`def:decomp_tree`), Theorem 3 (`thm:tree_depth`), Definition 8 (`def:verify`), Figure 2 (`fig:algorithms`, left `Decompose`), Tables 1–2 | Automated V1–V3 verification predicates, depth-decreasing `verifiedDecompose` operator (`verifiedDecompose_sound`, `verifiedDecompose_iff`), recursive decomposition trees `T(p)`, the `k - 1` tree depth bound for `p \in D_k` with sharpness on nested compositions, and `D_3`–`D_5` tree witnesses. |
| `Papers/arxiv_2602_07559/Curriculum.lean` | Figure 2 (`fig:algorithms`, right `BuildCurriculum`), Section 3.4.1 (`sec:training`) | Parent-child and prerequisite directed graphs, directed acyclicity (`Digraph.IsAcyclic`) and topological orderings via `PaperLib.Combinatorics.Digraph.Acyclic`, and ascending-depth `buildCurriculum` with prerequisite-precedence guarantees. |
| `Papers/arxiv_2602_07559/RLTraining.lean` | Section 3.4.2 (`sec:training`), Section 3.5 (`sec:reward`), Section 4.1.3 (`sec:experiments`) | Base and extended rule-based rewards (`R_{\mathrm{base}} = r_{\mathrm{acc}} + r_{\mathrm{fmt}}`, syntactic and semantic accuracy), GRPO group-relative advantage normalization (zero-sum centering, shift invariance, order preservation), clipped surrogate objective with `PMF` policies and `InformationTheory.klDiv`, evaluation metrics `\mathrm{Acc}_k`, overall accuracy, and `\Delta_k`, and an end-to-end curriculum-to-GRPO witness. |
| `Papers/arxiv_2602_07559.lean` | Complete formalization | Root module re-exporting all five submodules. |
