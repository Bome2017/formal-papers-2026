# `arxiv-2609.16242` — Cascade Surviving Cores via Local Limits

Lean 4 (`v4.36.0`) formalization, proved under standard Lean axioms, of:

> Souvik Dhara, Manish Pandey, and Leonard J. Schulman, *Cascade Surviving Cores via Local Limits*, `arXiv:2609.16242` (2026).

All paper-specific declarations reside in `namespace Papers.arxiv_2609_16242` and build upon reusable marked local–weak convergence and Portmanteau convergence-in-probability infrastructure in `PaperLib.Combinatorics.NeighborhoodProfile.MarkedLocalWeak` and `PaperLib.Probability.FunctionalLimit.PortmanteauInProb`.

## Source & Attribution

- **Title**: *Cascade Surviving Cores via Local Limits*
- **Author(s)**: Souvik Dhara, Manish Pandey, Leonard J. Schulman
- **Copyright**: Copyright © 2026 Souvik Dhara, Manish Pandey, Leonard J. Schulman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.16242 (`arXiv:2609.16242`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every numbered lemma, theorem, assumption, condition, and remark in `cascades.tex` (Sections 1–3) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.
- Two non-vacuity theorems (`exists_assumptionMLWC_and_almostLocal_nontrivial` and `exists_positive_survivalProb_and_almostLocal_cycle` in `SurvivingCore.lean`) verify that the standing hypotheses (`AssumptionMLWC`, `ConditionCore`, `ConditionGiant`, and $\eta > 0$) hold jointly on nontrivial finite graphs (`cycleGraph 3`).

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2609_16242.lean` | Public re-export umbrella for all five paper modules. |
| `Papers/arxiv_2609_16242/Cascades.lean` | Vertex properties `VertexProperty`, rooted closed-ball isomorphism `ClosedBallIso`, `r`-locality `IsRLocal`, synchronous cascades `cascadeSet`, surviving core `survivingCoreSet` / `survivingCoreGraph`, Lemma 1.1 (`finite_round_locality`), monotone non-decreasing properties `IsMND`, maximum stable subgraph & sequential core order independence (`survivingCore_isMaxStableSubgraph`, `survivingCoreSet_eq_sequentialCoreSet`, Lemma 1.2), and Remark 1.1 counterexamples (`pathFive_mnd_counterexample`, `growingArmsSpider_locallyFinite_counterexample`). |
| `Papers/arxiv_2609_16242/Partitions.lean` | Finite surviving core finsets `survivingCoreFinset`, decreasing-size connected components `survivingComponent`, core and component block partitions (`BlockPartition`, `corePartition`, `componentPartition`), discrepancy counts `discrepancyCount`, cross-block pairs `crossBlockPairs`, quadratic decompositions, and Lemma 3.1 (`partition_estimate`, `corePartition_estimate`, `componentPartition_estimate`). |
| `Papers/arxiv_2609_16242/Events.lean` | Lifted local survival events `survivalEvent` ($E_R^P$) and `jointSurvivalEvent` ($E_R^{P,Q}$), limiting survival probabilities `survivalProb` ($\eta_R$), `limSurvivalProb` ($\eta$), `jointSurvivalProb` ($\eta_R^Q$), and `limJointSurvivalProb` ($\eta^Q$), empirical neighborhood evaluations, uniform random root probability `uniformRootProb`, Assumption 2.1 (`AssumptionMLWC`), Conditions 2.1–2.2 (`ConditionCore`, `ConditionGiant`), and small-$o$ in probability (`IsSmallOProb`). |
| `Papers/arxiv_2609_16242/LocalLimits.lean` | Theorem 2.1 (`universal_upper_bound`), Lemma 3.2 (`equivalent_almost_locality_core`, `equivalent_almost_locality_giant`), and Lemma 3.3 (`sum_squares_estimate_core`, `sum_squares_estimate_giant`). |
| `Papers/arxiv_2609_16242/SurvivingCore.lean` | Theorem 2.2 (`almost_local_surviving_core`), Theorem 2.3 (`surviving_local_statistics`), and joint satisfiability witnesses (`exists_assumptionMLWC_and_almostLocal_nontrivial`, `exists_positive_survivalProb_and_almostLocal_cycle`). |
| `PaperLib/Combinatorics/NeighborhoodProfile/MarkedLocalWeak.lean` | Polish metric space `SimpleGraph.MarkedRootedGraphClass M` of isomorphism classes of locally finite connected marked rooted graphs (`MarkedRootedGraph`, `MarkedRootedIso`, `ClosedBallIso` / `BallIso`, metric completeness & separability, Borel measurable space, and empirical rooted neighborhood measure `empiricalMarkedMeasure`). |
| `PaperLib/Probability/FunctionalLimit/PortmanteauInProb.lean` | Weak convergence in probability `MeasureTheory.TendstoWeakInProb` for random probability measures, continuity-set convergence in probability (`tendsto_measure_real_of_null_frontier`), bounded convergence in probability to $L^1$ / expectation convergence (`tendsto_real_integral_of_tendsto_in_prob_bounded`), and two-scale squeeze in probability (`tendsto_real_of_liminf_limsup_prob`). |

## Source Correspondence

| Source item (`cascades.tex`) | Lean declaration(s) (`Papers.arxiv_2609_16242.*`) | Notes |
|:--- |:--- |:--- |
| Section 1, Marked local–weak convergence (`lines 104–132`) | `SimpleGraph.MarkedRootedGraph`, `SimpleGraph.MarkedRootedGraphClass`, `SimpleGraph.MarkedRootedGraphClass.ofComponent`, `SimpleGraph.empiricalMarkedMeasure`, `MeasureTheory.TendstoWeakInProb` | Formalized in `MarkedLocalWeak.lean` and `PortmanteauInProb.lean`. |
| Section 1, Cascade and surviving core (`lines 133–147`) | `VertexProperty`, `cascadeSet`, `survivingCoreSet`, `survivingCoreGraph`, `cascadeSet_antitone`, `cascadeSet_stabilizes_of_finite` | Synchronous deletion sequence $(V_t)_{t \ge 0}$ and $G_\infty = G[\bigcap_{t \ge 0} V_t]$. |
| Section 1, Lemma 1.1 (`lem:finite-round-locality`, `lines 157–169`) | `IsRLocal`, `finite_round_locality` | Membership in $V_R(G, m; P)$ is $(r R)$-local when $P$ is $r$-local. |
| Section 1, Lemma 1.2 (`lem:maximal-core`, `lines 205–250`) | `IsMND`, `IsStableSubgraph`, `IsMaxStableSubgraph`, `sequentialCoreSet`, `VisitsInfinitelyOften`, `survivingCore_isMaxStableSubgraph`, `survivingCoreSet_eq_sequentialCoreSet` | $G_\infty$ is the unique maximum stable induced subgraph and equals $W_\infty$ for every fair deletion schedule $(x_k)_{k \ge 0}$. |
| Section 1, Remark 1.1 (`lines 252–268`) | `pathFive_mnd_counterexample`, `growingArmsSpider_locallyFinite_counterexample` | Necessity of MND (on $P_5$) and local finiteness (on the growing-arms spider). |
| Section 2, Assumption 2.1 (`assumption-MLWC`, `lines 296–303`) | `survivalEvent`, `survivalProb`, `limSurvivalProb`, `AssumptionMLWC` | Marked local–weak convergence in probability and $\mu(\partial E_R^P) = 0$ for all $R$. |
| Section 2, Theorem 2.1 (`thm:upper-bound`, `lines 308–313, 406–424`) | `universal_upper_bound` | $\lim_{n \to \infty} \mathbb{P}(\lvert \mathcal{CS}_{P,n} \rvert / n \ge \eta + \varepsilon) = 0$ for every $\varepsilon > 0$. |
| Section 2, Conditions 2.1 & 2.2 (`cond:core`, `cond:giant`, `lines 316–337`) | `ConditionCore`, `ConditionGiant`, `ConditionGiant.conditionCore` | Almost-locality conditions for $\mathcal{CS}_{P,n}$ and $\mathcal{C}_{P,n,(1)}$. |
| Section 2, Theorem 2.2 (`thm:almost-local`, `lines 339–359, 592–636`) | `almost_local_surviving_core` | Necessity and sufficiency of Conditions 2.1 and 2.2 for convergence in probability of $\lvert \mathcal{CS}_{P,n} \rvert / n$ and $\lvert \mathcal{C}_{P,n,(1)} \rvert / n$ to $\eta$, and $\lvert \mathcal{C}_{P,n,(i)} \rvert / n \xrightarrow{\mathbb{P}} 0$ for $i \ge 2$. |
| Section 2, Theorem 2.3 (`thm:surviving-types`, `lines 361–389, 639–665`) | `localCountFinset`, `jointSurvivalEvent`, `jointSurvivalProb`, `limJointSurvivalProb`, `surviving_local_statistics` | Convergence in probability of $\lvert \mathcal{N}_Q(\mathcal{CS}_{P,n}) \rvert / n$ and $\lvert \mathcal{N}_Q(\mathcal{C}_{P,n,(1)}) \rvert / n$ to $\eta^Q$. |
| Section 3, Lemma 3.1 (`lem:partition-estimate`, `lines 442–504`) | `BlockPartition`, `corePartition`, `componentPartition`, `discrepancyCount`, `crossBlockPairs`, `partition_estimate`, `corePartition_estimate`, `componentPartition_estimate` | Bounds $\lvert A_R \rvert D_{\mathcal{B}}(R) - n \le M_{\mathcal{B}}(R) \le 2 \lvert A_R \rvert D_{\mathcal{B}}(R)$ for both partitions. |
| Section 3, Lemma 3.2 (`lem:equivalence`, `lines 506–544`) | `equivalent_almost_locality_core`, `equivalent_almost_locality_giant` | Equivalence of $\lim_{R \to \infty} \limsup_{n \to \infty} \mathbb{E}[M_{\mathcal{B}}(R)] / n^2 = 0$ with Conditions 2.1 and 2.2 when $\eta > 0$. |
| Section 3, Lemma 3.3 (`lem:sum-squares`, `lines 554–587`) | `blockSqSum`, `IsSmallOProb`, `sum_squares_estimate_core`, `sum_squares_estimate_giant` | $n^{-2} \sum_{i \ge 1} \lvert B_i \rvert^2 \mathbf{1}_{\{B_i \subseteq A_R\}} = \eta^2 + o_{R,n,\mathbb{P}}(1)$ when $\eta > 0$. |
