# Lean 4 Formalization of `arXiv:2601.06609v1`

Lean 4 formalization of Anup Kushwaha and Om Prakash, *Symplectic Hulls over a Non-Unital Ring*
(`arXiv:2601.06609v1`), developed in `namespace Papers.arxiv_2601_06609` on top of `Mathlib`,
`TauCeti`, and `PaperLib.InformationTheory.Coding.SymplecticHull`.

## Scope

- **Scope**: Every definition, construction, lemma, proposition, theorem, corollary, worked example,
  and the exhaustive classification of inequivalent optimal free `E`-linear codes for lengths up
  to `4` in `Symplectic_Hulls_over_a_Non-Unital_Ring.tex` is formalized faithfully in Lean 4,
  with two local repairs (right symplectic dual freeness at `C = ⊥` in Theorem 3.3, Section 3, and
  explicit `κ` scaling on `z_j` in Construction I(b) of Theorem 4.2, Section 4) and three formally
  refuted claims (`Theorem 3.16` / `Thm16` and `Corollary 3` at line 528 in Section 3, and
  Construction II(b) of `Theorem 4.3` in Section 4, each paired with standing-hypothesis
  non-vacuity witnesses and summarized below and in `## Formalization Notes`). No sound downstream
  results depend on the refuted claims; Section 6 (`Conclusion`) contains only prose future
  directions.

## Formalization Notes

Source: Anup Kushwaha and Om Prakash, *Symplectic Hulls over a Non-Unital Ring*,
`arXiv:2601.06609v1` (`Symplectic_Hulls_over_a_Non-Unital_Ring.tex`).

All counterexamples, repairs, and disproofs below are formalized in Lean 4 using only standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 3.3: Freeness of the Right Symplectic Dual (`Symplectic_Hulls_over_a_Non-Unital_Ring.tex:221–223`)

- **Compiled statement**: *"If $C$ is an $E$-linear code, then $C^{\perp_{S_L}}$ is always free but
  $C^{\perp_{S_R}}$ is never free."* (Citing Manseri & Solé, *Comput. Appl. Math.* 44(3), 2025,
  Theorem 3.)
- **Note**: For the zero code $C = \{0\}$ (`⊥ : ECode ι`), the torsion code is
  $C_{\mathrm{Tor}} = \{0\}$, so Theorem 3.2 (`Thm1b`(2)) gives
  $(C^{\perp_{S_R}})_{\mathrm{Res}} = (C_{\mathrm{Tor}})^{\perp_S} = \mathbb{F}_2^{2n} = (C^{\perp_{S_R}})_{\mathrm{Tor}}$.
  Hence $(\perp : \mathrm{ECode}\;\iota)^{\perp_{S_R}} = \top$ is free for every length $2n$.
- **Witness**: `Papers.arxiv_2601_06609.rightSympDual_isFree_bot_counterexample` and
  `Papers.arxiv_2601_06609.rightSympDual_isFree_fin1_counterexample`.
- **Formalization**: `C.rightSympDual` is free if and only if $C = \{0\}$
  (`Papers.arxiv_2601_06609.ECode.isFree_rightSympDual_iff`), and never free whenever $C \neq \{0\}$
  (`Papers.arxiv_2601_06609.ECode.not_isFree_rightSympDual_of_ne_bot`). All subsequent results
  in Section 3 hold without modification.

### 2. Theorem 3.16 (`Thm16`) and Corollary 3: Symplectic Hull-Rank of Sums and LCD Sum Closure (`Symplectic_Hulls_over_a_Non-Unital_Ring.tex:508–510, 528–530`)

- **Compiled statements**:
  - Theorem 3.16 (`Thm16`, `Symplectic_Hulls_over_a_Non-Unital_Ring.tex:508–510`): Let $C$ and $D$
    be free $E$-linear $[2n, k]$ and $[2n, k']$-codes with symplectic hull-ranks $l_1$ and $l_2$,
    $\mathrm{SHull}(C) \subseteq D^{\perp_S}$, $\mathrm{SHull}(D) \subseteq C^{\perp_S}$, and
    $\mathrm{rank}(\mathrm{SHull}(C) \cap \mathrm{SHull}(D)) = l$; then
    $\mathrm{rank}(\mathrm{SHull}(C + D)) = l_1 + l_2 - l$.
  - Corollary 3 (`Symplectic_Hulls_over_a_Non-Unital_Ring.tex:528–530`): The sum of two
    symplectic LCD $E$-codes is also a symplectic LCD $E$-code.
- **Note**: In the proof of Theorem 3.16 (`Thm16`, line 516), the equality
  $(C + D) \cap (C^{\perp_S} \cap D^{\perp_S}) = (C \cap C^{\perp_S} \cap D^{\perp_S}) + (D \cap C^{\perp_S} \cap D^{\perp_S})$
  applies distributivity of $+$ over $\cap$, which fails in general when neither $C$ nor $D$ is
  contained in $C^{\perp_S} \cap D^{\perp_S}$. Consequently, both Theorem 3.16 (`Thm16`) and
  Corollary 3 fail even for distinct nonzero free symplectic LCD codes.
- **Counterexample (`n = 2`, length `4`)**: Take the free $[4, 2]$ codes
  $C = \langle (\kappa, 0 \mid 0, 0),\, (0, 0 \mid \kappa, 0) \rangle$ and
  $D = \langle (\kappa, 0 \mid 0, 0),\, (0, \kappa \mid \kappa, 0) \rangle$ in `ECode (Fin 2)`.
  Both $C$ and $D$ are nonzero, distinct, free, and symplectic LCD ($l_1 = l_2 = l = 0$, with
  $\mathrm{SHull}(C) = \mathrm{SHull}(D) = \{0\}$ contained in the other's dual). However,
  $(C + D)_{\mathrm{Res}} = \mathrm{span}\{(1,0\mid 0,0),\, (0,1\mid 0,0),\, (0,0\mid 1,0)\}$
  contains $(0, 1 \mid 0, 0)$ in its symplectic dual, so
  $\mathrm{rank}(\mathrm{SHull}(C + D)) = 1 \neq 0 = l_1 + l_2 - l$, and $C + D$ is not
  symplectic LCD (`Papers.arxiv_2601_06609.thm16_counterexample`).
- **Disproofs & standing-hypothesis non-vacuity**:
  - `Papers.arxiv_2601_06609.not_thm16_sum_sympHull_rank`
  - `Papers.arxiv_2601_06609.not_cor_sum_isSympLCD`
  - `Papers.arxiv_2601_06609.not_cor_sum_isSympLCD_of_isFree_ne_bot`
  - `Papers.arxiv_2601_06609.thm16_hypotheses_nonvacuous`
  - `Papers.arxiv_2601_06609.cor_sum_isSympLCD_hypotheses_nonvacuous`
- **Omitted downstream results**: No subsequent theorems or sections depend on Theorem 3.16
  (`Thm16`) or Corollary 3 (Corollary 3 itself is directly refuted above).

### 3. Theorem 4.2 (Construction I(b)): Omitted `κ` Factor (`Symplectic_Hulls_over_a_Non-Unital_Ring.tex:567–584`)

- **Compiled statement**: In the parity-check matrix $H'$ for Construction I(b) of Theorem 4.2
  (lines 576–579), the $(n+1)$-th column of rows $2$ through $m+1$ displays the binary scalar
  $z_j = \langle x, s_j \rangle_s \in \mathbb{F}_2$ without the factor $\kappa$, whereas all
  other nonzero entries of $H'$ are $\kappa$-multiples and $E$ is non-unital.
- **Note**: When $z_j = 1$, embedding $z_j$ via $\tau$ or $\zeta$ instead of $\kappa$
  fails to produce a symplectic parity-check matrix of $D$ (witnessed at $n = 2, k = 1$ by
  `Papers.arxiv_2601_06609.constIMatH_tau_not_isSympParityCheckMatrix` and
  `Papers.arxiv_2601_06609.constIMatH_zeta_not_isSympParityCheckMatrix`).
- **Formalization**: Scaling each $z_j$ by `ERing.kappa` (`constIMatH`) matches the proof's
  projection $\pi(H') = H_1$ (line 649) and yields a valid symplectic parity-check matrix of $D$
  (`Papers.arxiv_2601_06609.constructionI_b_repaired`).

### 4. Theorem 4.3 (Construction II(b)): Parity-Check Matrix (`Symplectic_Hulls_over_a_Non-Unital_Ring.tex:726–742`)

- **Compiled statement**: Under the hypotheses of Theorem 4.3 Construction II(a)–(b) (free $[2n, k]$ code $C$,
  generator matrix $G$ of $C_{\mathrm{Res}}$, parity-check matrix $H$ of $C_{\mathrm{Res}}$,
  vector $x \in \mathbb{F}_2^{2n}$ orthogonal to the rows of $G$ and $H$, and nonzero vector
  $y = (u \mid v) \in (C_{\mathrm{Res}})^{\perp_S} \setminus \{0\}$ with $\langle x, y \rangle_s = 0$),
  the $(m + 3) \times (2n + 4)$ matrix $H'$ (`constIIMatH H y`) whose third row is
  $(0, 0, \kappa u \mid 0, 0, \kappa v)$ and whose remaining $m = 2n - k$ rows are
  $(0, 0, \kappa s_j \mid 0, 0, \kappa t_j)$ is claimed to be a parity-check matrix of $D$.
- **Discrepancy (universally false)**: Because $y \in (C_{\mathrm{Res}})^{\perp_S}$ and $H$ is a
  parity-check matrix of $C_{\mathrm{Res}}$, $y$ lies in the binary row space of $H$. Hence the
  third row of $\pi(H') = H_1$ is always a $\mathbb{F}_2$-linear combination of the bottom
  $m = 2n - k$ rows of $H_1$, so $\mathrm{rank}(H_1) \le 2 + (2n - k) < 3 + (2n - k) = (2n + 4) - (k + 1) = \dim((D_{\mathrm{Res}})^{\perp_S})$
  for every valid tuple $(n, k, l, C, G, x, H, y)$.
- **Disproofs & standing-hypothesis non-vacuity**:
  - `Papers.arxiv_2601_06609.constructionII_b_not_isSympParityCheckMatrix` (universal impossibility)
  - `Papers.arxiv_2601_06609.not_constructionII_b`
  - `Papers.arxiv_2601_06609.constructionII_b_hypotheses_nonvacuous` ($n = 1, k = 1, l = 1$
    joint witness)
- **Omitted downstream results**: None (the worked examples at lines 893 and 933 construct codes
  via Construction I(a) and Construction II(a) only, both proved in full).

## Source & Attribution

- **Title**: *Symplectic Hulls over a Non-Unital Ring*
- **Author(s)**: Anup Kushwaha, Om Prakash
- **Copyright**: Copyright © 2026 Anup Kushwaha, Om Prakash (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.06609 (`arXiv:2601.06609v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- Theorem 3.16 / Thm16 (Symplectic_Hulls_over_a_Non-Unital_Ring.tex:508): disproved by `Papers.arxiv_2601_06609.not_thm16_sum_sympHull_rank` and `Papers.arxiv_2601_06609.thm16_counterexample` (`arXiv:2601.06609v1`; non-vacuity: `Papers.arxiv_2601_06609.thm16_hypotheses_nonvacuous`; see `## Formalization Notes`). Downstream results not formalized (depend on refuted Theorem 3.16): None (the immediate Corollary 3 at line 528 is itself directly refuted below).
- Corollary 3 (Symplectic_Hulls_over_a_Non-Unital_Ring.tex:528): disproved by `Papers.arxiv_2601_06609.not_cor_sum_isSympLCD` and `Papers.arxiv_2601_06609.not_cor_sum_isSympLCD_of_isFree_ne_bot` (`arXiv:2601.06609v1`; non-vacuity: `Papers.arxiv_2601_06609.cor_sum_isSympLCD_hypotheses_nonvacuous`; see `## Formalization Notes`). Downstream results not formalized (depend on refuted Corollary 3): None.
- Theorem 4.3 Construction II(b) (Symplectic_Hulls_over_a_Non-Unital_Ring.tex:726): universally disproved by `Papers.arxiv_2601_06609.constructionII_b_not_isSympParityCheckMatrix` and `Papers.arxiv_2601_06609.not_constructionII_b` (`arXiv:2601.06609v1`; non-vacuity: `Papers.arxiv_2601_06609.constructionII_b_hypotheses_nonvacuous`; see `## Formalization Notes`). Downstream results not formalized (depend on refuted Theorem 4.3 Construction II(b)): None.

## Module Map

| Module / File | Coverage |
|:--- |:--- |
| [PaperLib/InformationTheory/Coding/SymplecticHull.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/SymplecticHull.lean) | Paper-independent binary/finite-field symplectic dual lattice/dimension API, Li–Zhu Gram-matrix hull-dimension theorem, symplectic minimum distance, and symplectic permutation invariance |
| [Defs.lean](Papers/arxiv_2601_06609/Defs.lean) | Section 2: `ERing`, `ECode` (`CompleteLattice`), residue/torsion codes, `ζ`-adic decomposition, spans, generator matrices, rank, symplectic weight/distance, duals, hulls, niceness, LCD, parity-check predicates |
| [SymplecticHulls.lean](Papers/arxiv_2601_06609/SymplecticHulls.lean) | Section 3: `Thm1c`, `Thm1b`, `Cor3`, freeness of duals (+ repair for `C = ⊥`), `Thm2`, `Cor1`, `Thm4e`, `Thm3b`, `Thm3c`, niceness theorems, `Thm3a`, Example L433, `thm1a`, `thm3`, `Thm15`, and disproofs of `Thm16` & Corollary L528 |
| [BuildUp.lean](Papers/arxiv_2601_06609/BuildUp.lean) | Section 4: `Thm4`, Construction I(a), repaired Construction I(b) (+ `τ`/`ζ` witnesses), Construction II(a), universal disproof of Construction II(b) (+ non-vacuity witness), Examples L893 & L933 |
| [HullVariation.lean](Papers/arxiv_2601_06609/HullVariation.lean) | Section 5 (part 1): coordinate permutation equivalence, Examples L970, L992, L1039, `Thm5` (Alahmadi–Melaibari–Solé), symplectic hull-rank invariance under `P * Ω * Pᵀ = Ω`, and `l_i`-optimality (`defn2`) |
| [OptimalCodes.lean](Papers/arxiv_2601_06609/OptimalCodes.lean) | Section 5 (part 2): all `18` optimal representative codes, verified parameters and `l_i`-optimality specs, pairwise permutation-inequivalence within `l₀`/`l₁`/`l₂`, and exhaustive completeness for lengths up to `4` |
| [../arxiv_2601_06609.lean](Papers/arxiv_2601_06609/) | Top-level umbrella importing all five paper modules |
