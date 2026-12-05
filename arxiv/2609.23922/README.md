# Formalization of `arxiv-2609.23922`

Complete Lean 4 formalization of Jae Oh Woo, *"Rényi stability of $B_h$ sets: a two-order phase diagram and sharp deletion principles"* (`arXiv:2609.23922`), covering all compiled definitions, constructions, examples, lemmas, propositions, theorems, corollaries, and quantitative remarks in `renyi-bh-phase-transitions.tex` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatic extensions (`megatheorem`s) or open-conjecture hypotheses.

## Source & Attribution

- **Title**: *Rényi stability of $B_h$ sets: a two-order phase diagram and sharp deletion principles*
- **Author(s)**: Jae Oh Woo
- **Copyright**: Copyright © 2026 Jae Oh Woo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.23922 (`arXiv:2609.23922`, submitted 2026-09-23); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Foundations

- Higher Sidon / $B_h[g]$ sets: `Set.IsAddSidonOfOrder` and its finite-set and cardinality API from `PaperLib.Combinatorics.Additive.HigherSidon`.
- Counting bounds for bounded $B_h[g]$ subsets, modular and integer Bose–Chowla $B_r$ constructions, and thick integer $B_{h-1}$ sequences with vanishing $B_h[g]$-density (`Int.boseChowlaSeq`) from `PaperLib.Combinatorics.Additive.ThickHigherSidon`.
- Discrete Rényi and Shannon entropy (`InformationTheory.pmfRenyiEntropy`, `InformationTheory.pmfShannonEntropy`) and data-processing foundations from `PaperLib.InformationTheory.Renyi.Entropy`.

## Module Architecture

| Module | Summary | Source Labels |
| :--- | :--- | :--- |
| `Papers/arxiv_2609_23922.lean` | Root paper export module | All compiled labels |
| `Papers/arxiv_2609_23922/Defs.lean` | Core probability/moment/entropy/deletion/stability definitions and discrete DPI | `sec:intro`, `sec:prelim` |
| `Papers/arxiv_2609_23922/Prelim.lean` | Universe invariance via countable subgroups, moment bounds, deficit monotonicity, zero-deficit characterization | `prop:MU`, `prop:basic`, `prop:listzero` |
| `Papers/arxiv_2609_23922/MajorizationFloor.lean` | Greedy extremal distribution $v_m$, majorization minimality, continuity, and $m_\beta(D)$ | `eq:mbeta`, `lem:mbeta` |
| `Papers/arxiv_2609_23922/CoarseningRank.lean` | Fibrewise order statistics, excess-fibre power sum $T_{\alpha,g}(\pi)$, tie-broken rank enumeration | `sec:coarse`, `eq:T` |
| `Papers/arxiv_2609_23922/CoarseningFibre.lean` | Sharp Rényi coarsening inequality with constant $d_\alpha = \|2 - 2^\alpha\|$, $g = 1$ equality characterization, optimality, $\mathcal{L}_{\alpha,g}(f)$ | `thm:coarse`, `eq:Lg` |
| `Papers/arxiv_2609_23922/DeletionAndMass.lean` | Deletion lemma, Rényi/Shannon tail estimates, Shannon and unified excess-fibre bounds $K_{\alpha,\beta,D,h}(C)$ | `lem:deletion`, `lem:tail`, `lem:mass`, `lem:shannonmass` |
| `Papers/arxiv_2609_23922/RemovalPrinciple.lean` | Entropy-free moment removal, weighted collision-removal principle (all 4 regimes), Sidon modulus $\widehat{f}(C, D)$ | `thm:rawmoment`, `thm:general`, `cor:lgk` |
| `Papers/arxiv_2609_23922/BlockTemplate.lean` | Separated-block set $A_{F,N}$, Bose–Chowla density vanishing, radix uniqueness, block template $Y^{(q)}_{F,N}$ | `lem:Fbound`, `lem:BC`, `ex:blocks`, `lem:blockconst` |
| `Papers/arxiv_2609_23922/BlockInvariants.lean` | Base-$B$ fibre structure, blockwise $B_h[g]$ invariance, deletion cost, exact entropy and power-sum formulas | `lem:blocks` (1–3) |
| `Papers/arxiv_2609_23922/BlockDeficits.lean` | Exact $\alpha$-power-sum loss, Rényi list deficit, and Shannon list deficit of $Y^{(q)}_{F,N}$ | `lem:blocks` (4–5) |
| `Papers/arxiv_2609_23922/BlockSubcriticalLight.lean` | Subcritical lower bound $\Omega(C^{1/(h\alpha)})$ for $h\alpha \le 1$ | `prop:lower1` |
| `Papers/arxiv_2609_23922/BlockSubcriticalSat.lean` | Limiting moment $\mathfrak{M}_{\alpha,\beta,D,h}$ and budget-saturating weight sequence $q_N$ | `prop:lower2` (Step 1) |
| `Papers/arxiv_2609_23922/BlockSubcriticalMoment.lean` | Convergence of unordered-multiset moment $M_\alpha(U_h(Y^{(q_N)}_{F,N})) \to \mathfrak{M}_{\alpha,\beta,D,h}$ | `prop:lower2` (Step 2) |
| `Papers/arxiv_2609_23922/BlockSubcritical.lean` | Subcritical deficit asymptotics, $C$-selection, and unified $\Omega(C^{\Theta_h(\alpha,\beta)})$ lower bound | `prop:lower2` (Steps 3–4) |
| `Papers/arxiv_2609_23922/BlockCritical.lean` | Critical Shannon budget-saturation sequence and exact constant $(h\alpha - 1)D$ over $\mathbb{Z}$ and $G$ | `sec:crit` |
| `Papers/arxiv_2609_23922/BlockCriticalSuper.lean` | Supercritical non-asymptotic floor and exact limit $1 - e^{-(\beta-1)D/\beta}$ over $\mathbb{Z}$ and $G$ | `sec:super` |
| `Papers/arxiv_2609_23922/DilutionConstruction.lean` | Universal ceiling $1 - m_\beta(D)$ and dusted-core template $X^{(q)}_{\rho,N}$ | `prop:ceiling`, `ex:dust`, `lem:dust` (1–3) |
| `Papers/arxiv_2609_23922/DilutionLimits.lean` | Dusted-core moment/deficit bounds, integer base-$B$ realization, dilution limits over $\mathbb{Z}$ and $(\mathbb{Z}/h\mathbb{Z})^r$ | `lem:dust` (4), `prop:dilute`, `cor:dilZ`, `cor:dilexact`, `rem:torsion` |
| `Papers/arxiv_2609_23922/FiniteMoments.lean` | Finite representation moments $E^{(\alpha)}_h(A)$, additive energy $E_h(A)$, split ambiguity $\mathcal{C}_{h,g}(A)$ | `prop:alphaenergy`, `prop:energy` |
| `Papers/arxiv_2609_23922/FiniteRemoval.lean` | Finite moment removal, critical-order sharpness on $A_{F,N}$, finite Shannon removal, second-moment energy bound | `cor:finitemoment`, `prop:momentsharp`, `cor:finiteshannon`, `cor:combin` |
| `Papers/arxiv_2609_23922/PhaseDiagram.lean` | Quadrant partition, two-order phase diagram ($g=1$ and general $g$), exact $\mathbb{Z}$ constants, classification, diagonal slice, $k$-fibre remarks | `thm:phase`, `thm:exactconst`, `cor:classify`, `cor:diagonal`, `thm:phaseg`, `rem:kfibre` |

## Verification Scope

- **Diagram and narrative scope**: `fig:diagram` depicts the four-regime quadrant partition, stability region $\{\beta \le 1, \alpha \ge \beta\}$, and interior/separation lines formalized in `PhaseDiagram.lean`. Section `\label{sec:open}` contains three open problems omitted as speculative open questions, while the quantitative $k$-element fibre optimality and equal-weight comparison in `\label{rem:kfibre}` are formalized in `PhaseDiagram.lean`.

## Formalization Notes

Source: Jae Oh Woo, *"Rényi stability of $B_h$ sets: a two-order phase diagram and sharp deletion principles"*, `arXiv:2609.23922` (`renyi-bh-phase-transitions.tex`).
