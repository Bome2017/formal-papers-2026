# Construction of Step Scaling Functions in the Vilenkin Group

Lean 4 formalization of Sergei Lukomskii, *"Construction of step scaling functions in the Vilenkin group"* (`arXiv:2608.16516v1`).

## Formalization Notes

All items below concern the compiled LaTeX source `VilenkStepRefFunc.tex` (`arXiv:2608.16516v1`) of Sergei Lukomskii, *"Construction of step scaling functions in the Vilenkin group"*. Compiling counterexamples on genuine carriers (`VilenkinGroup 3`, `VilenkinDual 3`, `constructedTreeNode`, `example2TreeNode`, `vilenkinInvFourier`) and sharp amended statements are formalized in `Papers/arxiv_2608_16516/Errata.lean`.

### 1. Section 3, Proof of Theorem 3.1: Top-Level Zero Sibling at $\nu = M + N$

- **Source location (`arXiv:2608.16516v1`)**: `VilenkStepRefFunc.tex`, Section 3, line 438 (compare line 665).
- **Note**: In the proof outline of Theorem 3.1 (line 438), item 3) states that $\lambda_{(n\,\mathrm{div}\,p^\nu)\dot+j} = 0$ for all $j = 1, \dots, p-1$ and all $\nu = 1, \dots, M + N$. At the top level $\nu = M + N$, the quotient $n\,\mathrm{div}\,p^{M+N} = \tilde{\alpha}_M \in \{1, \dots, p-1\}$ is nonzero, so the unique sibling index with remainder $r = 0$ (namely $j = p - \tilde{\alpha}_M \in \{1, \dots, p-1\}$) gives $p \cdot ((n\,\mathrm{div}\,p^{M+N})\,\mathrm{div}\,p) + 0 = 0$, which is the root of the mask tree where $\lambda_0 = 1 \ne 0$ (as noted later in the proof on line 665).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2608_16516.erratum1_counterexample` ($p = 3$, $M = N = 2$, $\alpha = (1, 2, 1, 2, 2)$, $n = 232$, $\nu = 4$, $r = 0$, where $\lambda_0 = 1 \ne 0$).
  - Repair: `Papers.arxiv_2608_16516.erratum1_repair` restricts the vanishing conclusion at $\nu = N + M$ to siblings with remainder $r \ne 0$, while recording $\lambda_0 = 1$ at $r = 0$.

### 2. Section 4.2, Example 2: Omitted Intermediate Path Cosets and Terms

- **Source location (`arXiv:2608.16516v1`)**: `VilenkStepRefFunc.tex`, Section 4.2, lines 1193–1199 (formula for $\widehat{\varphi}(\chi)$) and line 1215 (formula for $\varphi(x)$).
- **Note**: For the three-path ternary mask tree $0 \to 2 \to 8 \to 25 \to \{75, 76, 77\}$ with leaf weights $\alpha_0, \alpha_1, \alpha_2$, every node along the path $m \in \{0, 2, 8, 25, 75, 76, 77\}$ has nonzero path product $\prod_{\nu=0}^4 \lambda_{m\,\mathrm{div}\,3^\nu} \ne 0$ (specifically, weight $1$ at $m \in \{0, 2, 8, 25\}$ and weights $\alpha_0, \alpha_1, \alpha_2$ at $m = 75, 76, 77$). The displayed formula for $\widehat{\varphi}(\chi)$ on lines 1193–1199 includes only the four cosets $m \in \{0, 75, 76, 77\}$ and omits the three intermediate cosets $G_{-2}^\bot r_{-2}^2$ ($m = 2$), $G_{-2}^\bot r_{-2}^2 r_{-1}^2$ ($m = 8$), and $G_{-2}^\bot r_{-2} r_{-1}^2 r_0^2$ ($m = 25$). Line 1215 correspondingly omits those three terms from $\varphi(x)$ (and specializes to $\alpha_0 = \alpha_1 = \alpha_2 = 1$).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2608_16516.erratum2_counterexample` evaluates at $\chi_2 = r_{-2}^2$ (where the tree product and true $\widehat{\varphi}(\chi_2)$ equal $1$, while the $4$-term formula gives $0$) and at $x = 0 \in G_{-2}$ with $\alpha_0 = \alpha_1 = \alpha_2 = 1$ (where $\varphi(0) = 7/9$, while the $4$-term formula gives $4/9$).
  - Repair: `Papers.arxiv_2608_16516.erratum2_repair` (and `example2PhiHat` / `example2_invFourier_formula` in `Papers/arxiv_2608_16516/Examples.lean`) includes all seven surviving cosets and terms for general $\alpha_0, \alpha_1, \alpha_2 \in \mathbb{C}$.

### 3. Section 4.3, Example 3: Fifth Coset and Physical-Space Term

- **Source location (`arXiv:2608.16516v1`)**: `VilenkStepRefFunc.tex`, Section 4.3, lines 1480–1484 (formula for $\widehat{\varphi}(\chi)$) and lines 1504–1510 (formula for $\varphi(x)$).
- **Note**: For $\alpha = (1, 1, 2, 1, 1)$ ($n = 130$) on `VilenkinGroup 3` with $N = M = 2$, the surviving nodes in $\{0, \dots, 80\}$ are $m \in \{0, 1, 4, 14, 43\}$. The fifth node $m = 43 = 1 + 2 \cdot 3 + 1 \cdot 3^2 + 1 \cdot 3^3$ corresponds to the single $G_{-2}^\bot$-coset $G_{-2}^\bot r_{-2} r_{-1}^2 r_0 r_1$. Lines 1483 and 1509 instead write the fifth term as $\mathbf{1}_{G_{-1}^\bot r_{-1}^2 r_0}$ (and $\frac{1}{9} r_{-1}^2(x) r_0(x) \mathbf{1}_{G_{-1}}(x)$ in $\varphi(x)$), which is the union of the three $G_{-2}^\bot$-cosets $m \in \{15, 16, 17\}$ rather than $m = 43$ alone.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2608_16516.erratum3_counterexample` evaluates at $\chi_{15} = r_{-1}^2 r_0$ (where the tree product at $m = 15$ and true $\widehat{\varphi}(\chi_{15})$ equal $0$, while $\mathbf{1}_{G_{-1}^\bot r_{-1}^2 r_0}(\chi_{15}) = 1$) and at $x = g_{-2} \in G_{-2} \setminus G_{-1}$ (where $\varphi(g_{-2}) = 2\omega_3 / 9$, while the printed formula gives $\omega_3 / 9$).
  - Repair: `Papers.arxiv_2608_16516.erratum3_repair` (and `example3PhiHat` / `example3_invFourier_formula` in `Papers/arxiv_2608_16516/Examples.lean`) uses the exact fifth coset $G_{-2}^\bot r_{-2} r_{-1}^2 r_0 r_1$ ($m = 43$) and corresponding term $\frac{1}{9} r_{-2}(x) r_{-1}^2(x) r_0(x) r_1(x) \mathbf{1}_{G_{-2}}(x)$.

## Source & Attribution

- **Title**: Construction of step scaling functions in the Vilenkin group
- **Author**: Sergei Lukomskii
- **Copyright**: Copyright © 2026 Sergei Lukomskii (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2608.16516 (`arXiv:2608.16516v1`, `math.NA`, 2026-08-17; compiled source `VilenkStepRefFunc.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2608_16516.lean`, `Papers/arxiv_2608_16516/*.lean`, and `Papers/arxiv_2608_16516/README.md`) is an AI-generated adaptation translating the mathematical definitions, lemmas, theorems, and worked examples from the LaTeX source into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Overview & Scope

All formalizable definitions, intermediate lemmas, main existence theorems, and worked examples in Sections 1–4 of `arXiv:2608.16516v1` are formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms:

- **Vilenkin Group, Filtration, Dilation, and Basic-Chain Classification (Sections 1–2)**: The $p$-adic Vilenkin group $G = V_p$ modeled as the restricted product $\prod'_{k \in \mathbb{Z}} (\mathbb{Z}/p\mathbb{Z}, \{0\})$, the decreasing chain of compact open subgroups $(G_n)_{n \in \mathbb{Z}}$, basic elements $(g_n)_{n \in \mathbb{Z}}$, the Monna map $\rho : G \to [0, \infty)$, the dilation automorphism $\mathcal{A} : G \simeqₜ+ G$, and the topological additive group isomorphism `vilenkinGroupEquivOfBasicChain` identifying any zero-dimensional locally compact Hausdorff abelian group equipped with a prime-index basic chain and basic system with `VilenkinGroup p`.
- **Pontryagin Dual, Haar Measures, and Step-Function Fourier Analysis (Section 2)**: The Pontryagin dual `VilenkinDual p`, annihilator subgroups $G_n^\bot$, Rademacher characters $r_n$, dual dilation $\mathcal{A}^*$, the Fine map $\gamma$, normalized Haar measures on $G$ and $\widehat{G}$ (`lemma2_1_dual` through `lemma2_4`), Fourier and inverse Fourier transforms on the finite-dimensional step spaces $\mathfrak{D}_{G_M}(G_{-N})$ and $\mathfrak{D}_{G_{-N}^\bot}(G_M^\bot)$, Plancherel identity, trigonometric masks $m_0$, and construction of step refinable functions from $p$-adic mask trees satisfying Conditions A1) and A2).
- **Main Existence Theorem (Section 3, Theorem 3.1)**: For any $p > 1$, $1 \le M \le N$, and digit vector $\alpha = (\alpha_{-N}, \dots, \alpha_M) \in \{1, \dots, p-1\}^{N+M+1}$ whose $M + 1$ length-$N$ sliding windows are pairwise distinct, `theorem3_1` (on `VilenkinGroup p`) and `theorem3_1_of_basicChain` (on any zero-dimensional LCA group with a basic chain) construct a trigonometric mask $m_0$, a Fourier-side refinable function $\widehat{\varphi} \in \mathfrak{D}_{G_{-N}^\bot}(G_M^\bot)$ non-vanishing on $G_M^\bot \setminus G_{M-1}^\bot$, and a physical-space step scaling function $\varphi \in \mathfrak{D}_{G_M}(G_{-N})$.
- **Worked Ternary Examples (Section 4, Examples 1–3)**: Explicit constructions on `VilenkinGroup 3` with $N = M = 2$ for Example 1 ($n = 232$), Example 2 (the three-path tree $0 \to 2 \to 8 \to 25 \to \{75, 76, 77\}$ with parameters $\alpha_0, \alpha_1, \alpha_2 \in \mathbb{C}$), and Example 3 ($n = 130$).
- **Formalization notes Counterexamples and Adjusted formulations**: Three statement discrepancies in `arXiv:2608.16516v1` (a boundary exception at the tree root in the proof of Theorem 3.1, three omitted intermediate path terms in Example 2, and the fifth coset/term in Example 3) are documented in `## Formalization Notes` with compiling counterexamples and adjusted formulations in `Papers/arxiv_2608_16516/Errata.lean`.

## Section-to-Module Map

| Paper Section (`VilenkStepRefFunc.tex`) | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 1–2 (lines 1–138) | `Papers/arxiv_2608_16516/VilenkinGroup.lean` | `VilenkinGroup p`, `filtrationSubgroup`, `basicElem`, topology, compactness, and group structure |
| Section 2 (lines 139–210) | `Papers/arxiv_2608_16516/MonnaDilation.lean` | Monna map `monnaMap` and dilation automorphism `dilateGroup` ($\mathcal{A}$) |
| Section 2 (lines 75–138) | `Papers/arxiv_2608_16516/BasicChainIso.lean` | Basic-chain isomorphism `vilenkinGroupEquivOfBasicChain` for zero-dimensional LCA groups |
| Section 2–3 (lines 211–412) | `Papers/arxiv_2608_16516/MaskTree.lean` | Mask-tree indexing, sliding windows `slidingWindow`, and path leaf integers `pathLeafNat` |
| Section 3 (lines 435–670) | `Papers/arxiv_2608_16516/ConstructedTree.lean` | Constructed tree `constructedTreeNode`, periodicity, branch vanishing, and surviving path |
| Section 4.2 (lines 1050–1192) | `Papers/arxiv_2608_16516/ExampleTrees.lean` | Three-path ternary tree `example2TreeNode` and exact surviving-node classification |
| Section 2 (lines 110–260) | `Papers/arxiv_2608_16516/DualHarmonic.lean` | `VilenkinDual p`, `charPair`, `dualAnnihilatorSubgroup`, `rademacherChar`, `dilateDual`, `fineMap` |
| Section 2 (lines 260–330) | `Papers/arxiv_2608_16516/DualDecomposition.lean` | Coset decompositions of $G_M^\bot$ and Rademacher block products |
| Section 2 (lines 260–360) | `Papers/arxiv_2608_16516/HaarMeasure.lean` | Normalized Haar measures and orthogonality Lemmas 2.1–2.4 |
| Section 2–3 (lines 330–412) | `Papers/arxiv_2608_16516/StepRefinable.lean` | Fourier/inverse Fourier transforms, Plancherel identity, trigonometric masks, and Conditions A1)–A2) |
| Section 3 (lines 413–434) | `Papers/arxiv_2608_16516/MainTheorem.lean` | `constructedTreeNode_satisfies_A1_A2`, `theorem3_1`, and `theorem3_1_of_basicChain` |
| Section 4 (lines 671–1510) | `Papers/arxiv_2608_16516/Examples.lean` | Worked ternary Examples 1–3 and closed-form inverse Fourier reconstructions |
| Sections 3–4 (formalization notes) | `Papers/arxiv_2608_16516/Errata.lean` | Compiling counterexamples and adjusted formulations for three discrepancies in `arXiv:2608.16516v1` |
| Barrel export | `Papers/arxiv_2608_16516.lean` | Public re-export of all modules in `Papers.arxiv_2608_16516` |

## Key Declarations

- `Papers.arxiv_2608_16516.VilenkinGroup`, `Papers.arxiv_2608_16516.filtrationSubgroup`, `Papers.arxiv_2608_16516.basicElem`
- `Papers.arxiv_2608_16516.vilenkinGroupEquivOfBasicChain`
- `Papers.arxiv_2608_16516.VilenkinDual`, `Papers.arxiv_2608_16516.dualAnnihilatorSubgroup`, `Papers.arxiv_2608_16516.rademacherChar`, `Papers.arxiv_2608_16516.dilateDual`
- `Papers.arxiv_2608_16516.vilenkinFourier`, `Papers.arxiv_2608_16516.vilenkinInvFourier`, `Papers.arxiv_2608_16516.InStepSpace`, `Papers.arxiv_2608_16516.InDualStepSpace`, `Papers.arxiv_2608_16516.vilenkinMask`
- `Papers.arxiv_2608_16516.TreeConditionA1`, `Papers.arxiv_2608_16516.TreeConditionA2`, `Papers.arxiv_2608_16516.exists_step_refinable_of_tree_conditions`
- `Papers.arxiv_2608_16516.constructedTreeNode`, `Papers.arxiv_2608_16516.constructedTreeNode_satisfies_A1_A2`
- `Papers.arxiv_2608_16516.theorem3_1`, `Papers.arxiv_2608_16516.theorem3_1_of_basicChain`
- `Papers.arxiv_2608_16516.example1_step_refinable`, `Papers.arxiv_2608_16516.example2_step_refinable`, `Papers.arxiv_2608_16516.example2_invFourier_formula`, `Papers.arxiv_2608_16516.example3_step_refinable`, `Papers.arxiv_2608_16516.example3_invFourier_formula`
