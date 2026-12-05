# Picture Fuzzy Multigroups (`arXiv:2607.06580v1`)

Lean 4 formalization of Taiwo O. Sangodapo, *Picture Fuzzy Multigroups* (`arXiv:2607.06580v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies were identified between the compiled LaTeX statements in
`PFMG.tex` (`arXiv:2607.06580v1`) and their sharp mathematical
formulations. Each discrepancy is accompanied by a compiling Lean 4 counterexample on genuine
carriers in `Papers/arxiv-2607.06580/Errata.lean`.

### 1. Theorem 2.2(ii), (v), and (vii) (`PFMG.tex:154, 157, 159`, cited from Dutta–Ganju)

- **Note**:
  1. In item (ii) (`PFMG.tex:154`), the second inclusion is printed as
     $C_{r, s, t}(Q) \subseteq C_{r, 1 - r - t, t}(Q)$. When $r + s + t < 1$, one has
     $s < 1 - r - t$, so tightening the neutral threshold from $s$ to $1 - r - t$ reverses the
     inclusion direction: $C_{r, 1 - r - t, t}(Q) \subseteq C_{r, s, t}(Q)$.
  2. In item (v) (`PFMG.tex:157`), $C_{r, s, t}(Q \cup R) \supseteq C_{r, s, t}(Q) \cup C_{r, s, t}(R)$
     does not hold in general when $s > 0$, because the Cuong–Kreinovich union (`PFMG.tex:116`)
     takes $\tau_{Q \cup R}(y) = \tau_Q(y) \wedge \tau_R(y)$, which can fall below $s$ when
     $\tau_Q(y) \ge s > \tau_R(y)$. It holds whenever $s \le 0$.
  3. In item (vii) (`PFMG.tex:159`), $C_{1, 0, 0}(Q) = Y$ is printed in place of
     $C_{0, 0, 1}(Q) = Y$; the $(1, 0, 0)$-cut consists only of elements with $\sigma_Q(y) = 1$.
- **Counterexample and formalization**:
  - `counterexample_thm2_2_ii`, `counterexample_thm2_2_v`, and `counterexample_thm2_2_vii` in
    `Papers/arxiv-2607.06580/Errata.lean`.
  - Amended statements: `PictureFuzzy.PFS.cutSet_slice_bounds`,
    `PictureFuzzy.PFS.cutSet_union_of_neu_nonpos`, and `PictureFuzzy.PFS.cutSet_zero_zero_one` in
    `PaperLib/Logic/ManyValued/PictureFuzzy/Basic.lean`.

### 2. Theorem 3.1(v) (`PFMG.tex:181, 284`)

- **Note**: Both the statement (`PFMG.tex:181`) and concluding line (`PFMG.tex:284`) print
  $(D \circ E) = E^{-1} \circ D^{-1}$ with the outer inverse omitted on the left-hand side,
  whereas the proof (`PFMG.tex:258–283`) evaluates $(D \circ E)^{-1}$ at every element. Without
  the outer inverse, the identity fails whenever $D \circ E \neq (D \circ E)^{-1}$.
- **Counterexample and formalization**:
  - `counterexample_thm3_1_v` in `Papers/arxiv-2607.06580/Errata.lean` (constructed on
    `Multiplicative (ZMod 3)` with $D = E$ concentrated at $1 \pmod 3$).
  - Amended statement: `PictureFuzzyMultiset.inv_comp` (`(D.comp E).inv = E.inv.comp D.inv`) in
    `Papers/arxiv-2607.06580/PictureFuzzyMultiset.lean`.

### 3. Theorem 3.4 (`PFMG.tex:394–396`)

- **Note**: In the subgroup-style characterization of $D \in \mathrm{PFMG}(C)$, the
  right-hand sides of conditions (i)–(iii) are printed with $g_2^{-1}$ instead of $g_2$:
  $PCM_D(g_1 g_2^{-1}) \ge PCM_D(g_1) \wedge PCM_D(g_2^{-1})$ (and analogously for $NeCM_D$ and
  $NCM_D$). As $g_2$ ranges over $C$, so does $g_2^{-1}$, so these conditions characterize closure
  under group multiplication alone and do not imply closure under inversion (cf. `PFMG.tex:418`,
  which uses $PCM_D(g_1^{-1}) \ge PCM_D(g_1)$).
- **Counterexample and formalization**:
  - `counterexample_thm3_4_printed` in `Papers/arxiv-2607.06580/Errata.lean` (constructed on
    `Multiplicative ℤ` by assigning grade `(1, 0, 0)` to $n \ge 0$ and `(0, 0, 1)` to $n < 0$).
  - Amended statement: `isPictureFuzzyMultigroup_iff_mul_inv` in
    `Papers/arxiv-2607.06580/PictureFuzzyMultigroup.lean`, replacing $g_2^{-1}$ by $g_2$ on the
    right-hand sides.

### 4. Theorem 3.5 (`PFMG.tex:454–456`) under Universal-Index Quantification in Definition 3.4 (`PFMG.tex:451`)

- **Note**: Definition 3.4 (`PFMG.tex:451`) writes
  $D[r, s, t, d] = \{ c \in C \mid \sigma_D^k(c) \ge r, \tau_D^k(c) \ge s, \eta_D^k(c) \le t;\ L(c) \ge k \ge d \}$.
  If the index condition $L(c) \ge k \ge d$ is quantified universally over all $k \in \{d, \dots, L(c)\}$,
  then for a picture fuzzy multigroup with variable count lengths $L(g_1) = L(g_2) < L(g_1 g_2^{-1})$,
  the extra tail entries of $g_1 g_2^{-1}$ are unconstrained below by the PFMG axioms and can drop
  below the cut thresholds $r, s$.
- **Counterexample and formalization**:
  - `counterexample_thm3_5_universal_reading` in `Papers/arxiv-2607.06580/Errata.lean`
    (constructed on `Multiplicative (ZMod 2)` with count length $1$ at $1 \pmod 2$ and count
    length $2$ at $0 \pmod 2$).
  - Amended statements: `PictureFuzzyMultiset.levelCutSubgroup` (requiring `IsPictureFuzzyMultigroup D`,
    existential over $k \in \{d, \dots, L(c)\}$ with $0 < r \vee 0 < s$,
    $1 \in D.\mathrm{levelCutSet}\ r\ s\ t\ d$, and count-sequence monotonicity `hmono`, i.e.,
    antitonicity in positive/neutral counts and monotonicity in negative counts with respect to $k$)
    and `PictureFuzzyMultiset.uniformCutSubgroup` (universal over $k \in \{d, \dots, L(c)\}$ when $D$
    has uniform count length $L_0$) in `Papers/arxiv-2607.06580/PictureFuzzyMultigroup.lean`.

### 5. Additional Convention Clarifications and Typographical Adjustments

- **Theorem 3.1(vi) (`PFMG.tex:194, 290`)**: The printed negative left-form identity writes
  $NCM_{D \circ E}(g_1) = \bigwedge_{g_2 \in C} \{ NCM_D(g_2) \vee NeCM_E(g_2^{-1} g_1) \}$ with
  $NeCM_E$ in place of $NCM_E$ (matching the proof at `PFMG.tex:290`).
  `PictureFuzzyMultiset.negCount_comp_left` in `Papers/arxiv-2607.06580/PictureFuzzyMultiset.lean`
  uses `E.negCount (g₂⁻¹ * g₁) k`.
- **Theorem 3.2 (`PFMG.tex:319–333`)**: In the arbitrary-list `PictureFuzzyMultiset` model,
  bidirectional inversion monotonicity yields zero-padded count-sequence equality
  (`countEq_inv_of_inv_mono`), whereas raw list-length equality `D.countLen g = D.countLen g⁻¹`
  requires an explicit length-preservation or trailing-entry convention:
  `countLen_inv_eq_of_inv_mono` (explicit length-preservation hypothesis `hlen`),
  `IsPictureFuzzyMultigroup.countLen_inv_eq_of_uniform` (uniform count length `hunif`), or
  `IsPictureFuzzyMultigroup.countLen_inv_eq_of_last_pos` (strictly positive trailing positive
  grade `hlast`).
- **Theorems 3.3, 3.5, and 3.6 (`PFMG.tex:335, 454, 466`)**: The source statements print
  $D \in \mathrm{PFMS}(C)$ while their proofs use the picture fuzzy multigroup axioms
  $D \in \mathrm{PFMG}(C)$. All three theorems are formalized in
  `Papers/arxiv-2607.06580/PictureFuzzyMultigroup.lean` under the hypothesis
  `IsPictureFuzzyMultigroup D`.

## Source & Attribution

- **Title**: *Picture Fuzzy Multigroups*
- **Author(s)**: Taiwo O. Sangodapo
- **Copyright**: Copyright © 2026 Taiwo O. Sangodapo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.06580 (`arXiv:2607.06580v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalizable definitions, propositions, remarks, and theorems in `PFMG.tex` (`arXiv:2607.06580v1`) are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), building on canonical `Mathlib` and `PaperLib` carriers (`PictureFuzzy.PFS`, `IntuitionisticFuzzy.AIFS`, `Subgroup`, and `unitInterval`):

- **Shared Foundation (`PaperLib.Logic.ManyValued.PictureFuzzy.Basic`)**: Cuong–Kreinovich picture fuzzy sets `PictureFuzzy.PFS U`, refusal degree `refusal`, pointwise inclusion partial order, union/intersection operations, Dogra–Pal `(r, s, t)`-cut sets `cutSet`, and order embeddings from `IntuitionisticFuzzy.AIFS` and `U → unitInterval`.
- **Paper Modules (`namespace Papers.arxiv_2607_06580`)**:
  - `Papers/arxiv-2607.06580/PictureFuzzySubgroup.lean`: picture fuzzy subgroups, left and right cosets, normal picture fuzzy subgroups and conjugation invariance, `(r, s, t)`-cut subgroup equivalence, and non-abelian witnesses on `Equiv.Perm (Fin 3)`.
  - `Papers/arxiv-2607.06580/PictureFuzzyMultiset.lean`: picture fuzzy multisets with finite count sequences (`PCM`, `NeCM`, `NCM`), group inverse, finite indexed unions and intersections, group composition, and algebraic identities.
  - `Papers/arxiv-2607.06580/PictureFuzzyMultigroup.lean`: picture fuzzy multigroups, length-inversion symmetry, identity and power monotonicity, `g₁ * g₂⁻¹` subgroup criterion, `(d, r, s, t)`-cut subgroups, core subgroups `D*`, and non-abelian witnesses on `Equiv.Perm (Fin 3)`.
  - `Papers/arxiv-2607.06580/Errata.lean`: compiling counterexamples on genuine carriers for statement discrepancies identified in `PFMG.tex` (`arXiv:2607.06580v1`); see `## Formalization Notes`.

## Section-to-Module Mapping

| Source Item (`PFMG.tex`) | Lean Module & Declarations (`Papers.arxiv_2607_06580`) |
|:--- |:--- |
| Definitions 2.1–2.5 (`PFMG.tex:93–119`) | `PictureFuzzy.PFS`, `refusal`, `instPartialOrder`, `union`, `inter`, `ofAIFS`, `ofFuzzy` (`PaperLib.Logic.ManyValued.PictureFuzzy.Basic`) |
| Definition 2.6 (`PFMG.tex:122–124`) | `IsPictureFuzzySubgroup`, `PictureFuzzySubgroup`, `isPictureFuzzySubgroup_iff_mul_inv` (`PictureFuzzySubgroup.lean`) |
| Definitions 2.7–2.9 & Remark 2.1 (`PFMG.tex:126–139`) | `leftCoset`, `rightCoset`, `IsNormalPictureFuzzySubgroup`, `NormalPictureFuzzySubgroup`, `isNormalPictureFuzzySubgroup_iff_conj` (`PictureFuzzySubgroup.lean`) |
| Definition 2.10 & Theorem 2.1 (`PFMG.tex:143–149`) | `PictureFuzzy.PFS.cutSet`, `PictureFuzzySubgroup.cutSubgroup`, `isPictureFuzzySubgroup_iff_cutSet_subgroup` (`PictureFuzzySubgroup.lean`) |
| Theorem 2.2 (`PFMG.tex:151–161`) | `pfs_cutSet_summary` (`PictureFuzzySubgroup.lean`), `counterexample_thm2_2_ii`, `counterexample_thm2_2_v`, `counterexample_thm2_2_vii` (`Errata.lean`) |
| Definitions 3.1–3.2 (`PFMG.tex:166–172`) | `PictureFuzzyMultiset`, `PictureFuzzyMultiset.inv`, `PictureFuzzyMultiset.comp` (`PictureFuzzyMultiset.lean`) |
| Theorem 3.1 (i)–(vi) (`PFMG.tex:174–305`) | `inv_inv`, `inv_mono`, `inv_iUnion`, `inv_iInter`, `inv_comp`, `posCount_comp_left`, `posCount_comp_right`, `neuCount_comp_left`, `neuCount_comp_right`, `negCount_comp_left`, `negCount_comp_right` (`PictureFuzzyMultiset.lean`), `counterexample_thm3_1_v` (`Errata.lean`) |
| Definition 3.3 (`PFMG.tex:307–317`) | `IsPictureFuzzyMultigroup`, `PictureFuzzyMultigroup` (`PictureFuzzyMultigroup.lean`) |
| Theorem 3.2 (`PFMG.tex:319–333`) | `countEq_inv_of_inv_mono`, `countLen_inv_eq_of_inv_mono`, `IsPictureFuzzyMultigroup.countLen_inv_eq_of_uniform`, `IsPictureFuzzyMultigroup.countLen_inv_eq_of_last_pos` (`PictureFuzzyMultigroup.lean`) |
| Theorem 3.3 (i)–(vii) (`PFMG.tex:335–392`) | `IsPictureFuzzyMultigroup.posCount_le_one`, `neuCount_le_one`, `one_le_negCount`, `posCount_le_pow`, `posCount_le_zpow`, `neuCount_le_pow`, `neuCount_le_zpow`, `negCount_pow_le`, `negCount_zpow_le`, `le_inv`, `countEq_inv` (`PictureFuzzyMultigroup.lean`) |
| Theorem 3.4 (`PFMG.tex:394–448`) | `isPictureFuzzyMultigroup_iff_mul_inv` (`PictureFuzzyMultigroup.lean`), `counterexample_thm3_4_printed` (`Errata.lean`) |
| Definition 3.4 & Theorem 3.5 (`PFMG.tex:450–460`) | `PictureFuzzyMultiset.levelCutSet`, `PictureFuzzyMultiset.uniformCutSet`, `PictureFuzzyMultiset.levelCutSubgroup`, `PictureFuzzyMultiset.uniformCutSubgroup` (`PictureFuzzyMultigroup.lean`), `counterexample_thm3_5_universal_reading` (`Errata.lean`) |
| Definition 3.5 & Theorem 3.6 (`PFMG.tex:462–497`) | `PictureFuzzyMultiset.coreSet`, `PictureFuzzyMultiset.coreSubgroup` (`PictureFuzzyMultigroup.lean`) |
