# Hamiltonian Dynamics from Pure Dissipation (`arXiv:2604.18533`)

Lean 4 formalization of **Hamiltonian dynamics from pure dissipation** by Zhong-Xia Shang and
Daniel Stilck França (`arXiv:2604.18533`). All definitions, theorems, propositions, lemmas,
constructive variants, implications, counterexamples, and joint non-vacuity witnesses are proved
unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Hamiltonian dynamics from pure dissipation*
- **Author(s)**: Zhong-Xia Shang, Daniel Stilck França
- **Copyright**: Copyright © 2026 Zhong-Xia Shang, Daniel Stilck França (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.18533 (`arXiv:2604.18533`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2604_18533.lean`: root module exporting all submodules.
- `Papers/arxiv_2604_18533/Defs.lean`: finite-dimensional GKSL Lindbladian generators
  (`hamiltonianSuperop`, `dissipator`, `pureDissipativeLindbladian`, `gkslLindbladian`,
  `IsLindbladian`, `IsPurelyDissipativeLindbladian`), unitary channels (`unitaryChannel`),
  ancilla stabilization (`stabilize`), and the Watrous diamond norm (`diamondNorm`), built on
  canonical `Mathlib`, `TauCeti`, and `CslibFrontier` carriers (`Matrix.traceNorm`,
  `Cslib.Quantum.pureState`, `Matrix.Norms.L2Operator`).
- `Papers/arxiv_2604_18533/Contraction.lean`: Duhamel formula (`duhamel_exp_sub`), CPTP trace-norm
  contractivity of GKSL semigroups (`traceNorm_exp_gkslLindbladian_le`, via
  `Cslib.Quantum.traceNorm_kraus_le`), diamond-norm contractivity
  (`diamondNorm_exp_lindbladian_le_one`), and **Lemma 1** (`lemma_daml`).
- `Papers/arxiv_2604_18533/UpperBound.lean`: **Theorem 1** (`theorem_1`), general single-jump
  (`theorem_1_general_jump`), unitary-jump (`theorem_1_unitary_jump`), multi-jump
  (`theorem_1_multi_jump`), and general-Lindbladian (`corollary_general_lindbladian`)
  constructions, plus Zeno-adjacent freezing (`implication_zeno_freezing`,
  `implication_zeno_freezing_bound`) and Lindblad gauge invariance
  (`implication_gauge_invariance`).
- `Papers/arxiv_2604_18533/Rigidity.lean`: **Proposition 1** (`prop_rigidity_generator`),
  uniqueness up to $O(\delta^2)$ (`prop_rigidity_uniqueness`), exact impossibility
  (`no_exact_purely_dissipative_hamiltonian`), **Proposition 2** (`prop_rigidity_jumps`), and the
  compiling counterexample for literal equality in the first-order jump constraint
  (`prop_rigidity_jump_constraint_counterexample`).
- `Papers/arxiv_2604_18533/LowerBound.lean`: Bloch-sphere geometric lower bound **Theorem 3**
  (`theorem_uniform_qubit_lb`) and **Theorem 2** (`theorem_2`), built on `TauCeti.pauli`,
  `TauCeti.crossProductMatrix`, `Matrix.det_exp`, and `Mathlib` spectral singular-value bounds.
- `Papers/arxiv_2604_18533/Witnesses.lean`: compiling counterexample for literal `δ = ε / t`
  (`theorem_1_literal_delta_counterexample`) and joint non-vacuity witnesses
  (`theorem_1_nonvacuous`, `theorem_2_nonvacuous`, `prop_rigidity_nonvacuous`).

## Formalized Results

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2604_18533.*`) |
| :--- | :--- |
| Exact impossibility (Eq. `eqvi`, `main.tex:63-66`) | `no_exact_purely_dissipative_hamiltonian`, `pureDissipativeLindbladian_eq_zero_iff` |
| Theorem 1 (`the1`, `main.tex:86-91`) | `theorem_1`, `theorem_1_pointwise` |
| Unitary-jump variant (`main.tex:98`) | `theorem_1_unitary_jump` |
| Multi-jump local variant (`main.tex:100-103`, `290-302`) | `theorem_1_multi_jump` |
| Proposition 1 (`mainprop:rigidity`, `main.tex:107-132`) | `prop_rigidity_generator` |
| General Lindbladian via pure dissipation (`main.tex:136-140`, `304-317`) | `corollary_general_lindbladian` |
| Theorem 2 (`the2`, `main.tex:144-159`) | `theorem_2` |
| Implication 2: Zeno-adjacent freezing (`main.tex:191-195`) | `implication_zeno_freezing`, `implication_zeno_freezing_bound` |
| Implication 4: Lindblad gauge invariance (`main.tex:201-206`) | `implication_gauge_invariance` |
| Lemma 1 (`daml`, `main.tex:253-270`) | `lemma_daml` |
| Appendix A general single-jump construction (`gen1`, `main.tex:272-289`) | `theorem_1_general_jump`, `general_jump_error_le` |
| Theorem 3 (`thm:uniform_qubit_lb`, `main.tex:342-560`) | `theorem_uniform_qubit_lb` (Steps 1–5: `pureDissipativeLindbladian_pauli_eq`, `eucNorm_blochOmega_sq_le`, `l2OpNorm_exp_blochB_sub_rotZ_le`, `neg_trace_blochS_le_of_uniform`, `pathLength_ge_of_uniform`, `eucNorm_blochOmega_ge_of_uniform`) |
| Proposition 2 (`prop:rigidity`, `main.tex:564-788`) | `prop_rigidity_generator`, `prop_rigidity_uniqueness`, `prop_rigidity_jumps` |

## Formalization Notes

1. **First-order jump constraint holds up to an additive real scalar shift**
   (Proposition 2, Eq. `eq:rigidity_first_order_jump_constraint`, `main.tex:607-611`,
   `arXiv:2604.18533`): The source displays literal matrix equality
   $\sum_j (c_j G_j^\dagger - c_j^* G_j)/(2i) = H$ (and similarly for the gauge-reduced sum
   $\sum_{c_j \ne 0} \gamma_j (A_j - A_j^\dagger)/(2i) = H$). Because the first-order expansion of
   $\mathcal{L}_{D,\delta}$ fixes only the commutator superoperator
   $\mathcal{L}_H(\rho) = -i[H, \rho]$, the matrix equality holds up to an additive real scalar
   multiple of the identity, $H + \mu I$ ($\mu \in \mathbb{R}$). In Lean,
   `Papers.arxiv_2604_18533.prop_rigidity_jump_constraint_counterexample` proves that the
   traceless Hermitian qubit Hamiltonian $H = \sigma_z$ with the smooth single-jump family
   $F_\delta = I - i\delta(\sigma_z + I)$ ($c = 1$, $G = -i(\sigma_z + I)$) satisfies all
   hypotheses of Proposition 2 while yielding $(c G^\dagger - c^* G)/(2i) = \sigma_z + I \ne \sigma_z$.
   `Papers.arxiv_2604_18533.prop_rigidity_jumps` proves the sharp statement with `= H + (μ : ℂ) • 1`
   together with exact equality of Hamiltonian superoperators
   `hamiltonianSuperop (∑ j, ...) = hamiltonianSuperop H`.

2. **Step-size scaling in Theorem 1 prose and general-Lindbladian time bound**
   (Theorem 1, `main.tex:87`, and general-Lindbladian corollary, `main.tex:137`,
   `arXiv:2604.18533`): The main-text statement of Theorem 1 writes "setting $\delta = \epsilon / t$"
   alongside the evolution-time bound $T = O(\|H\|_\infty^2 t^2 \epsilon^{-1})$, whereas Appendix A
   (`main.tex:277`) explicitly selects $\delta \le \epsilon / (t \|\mathcal{D}_A\|_\diamond)$, which
   for $A = i H$ gives $\delta = \epsilon / (2 \|H\|_\infty^2 t)$ and
   $T = t / \delta = 2 \|H\|_\infty^2 t^2 / \epsilon$. For literal $\delta = \epsilon / t$ when
   $\|H\|_\infty$ is large ($H = 10 \sigma_z$, $t = 1$, $\epsilon = 1 / 100$), no evolution time
   $T \ge 0$ achieves uniform diamond-distance error $\le \epsilon$, as proved in
   `Papers.arxiv_2604_18533.theorem_1_literal_delta_counterexample`. The sharp norm-scaled
   construction is proved in `Papers.arxiv_2604_18533.theorem_1` (and its Appendix A variants).
   In the general-Lindbladian corollary (`main.tex:136-140`,
   `Papers.arxiv_2604_18533.corollary_general_lindbladian`), when $H = 0$ the target Lindbladian
   is already purely dissipative and runs for time $T = t$, so the uniform total-time bound is
   stated sharply as $T \le \max(t, 2 \|H\|_\infty^2 t^2 / \epsilon)$ (which simplifies to
   $2 \|H\|_\infty^2 t^2 / \epsilon$ whenever $2 \|H\|_\infty^2 t \ge \epsilon$).

## Joint Non-Vacuity Witnesses

- `Papers.arxiv_2604_18533.theorem_1_nonvacuous`: inhabits `theorem_1` on the non-scalar qubit
  Hamiltonian $H = \frac{1}{2}\sigma_z$ ($t = 1$, $\epsilon = 1 / 200$).
- `Papers.arxiv_2604_18533.theorem_2_nonvacuous`: simultaneously inhabits `theorem_1`,
  `theorem_uniform_qubit_lb`, and `theorem_2` on $H = \frac{1}{2}\sigma_z$ ($t = 1$,
  $\epsilon = 1 / 200$, $m = 1$, $C = 2$), certifying matching bounds $25 / 192 \le T \le 100$.
- `Papers.arxiv_2604_18533.prop_rigidity_nonvacuous`: inhabits `prop_rigidity_generator` and
  `prop_rigidity_jumps` on $H = \sigma_z$ with $F_\delta = I - i \delta \sigma_z$.
