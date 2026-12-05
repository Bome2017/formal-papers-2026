# Formalization of *On Three-Valued Dependence-Like Logics* (`arXiv:2610.08293v1`)

Complete Lean 4 formalization of Yaroslav Petrukhin's paper *"On Three-Valued Dependence-Like Logics"* (`arXiv:2610.08293v1`, `Dependence.tex`). All definitions, propositions, theorems, and proof arguments are formalized inside `namespace Papers.arxiv_2610_08293` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *On Three-Valued Dependence-Like Logics*
- **Author(s)**: Yaroslav Petrukhin
- **Copyright**: Copyright © 2026 Yaroslav Petrukhin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.08293 (`arXiv:2610.08293v1`); DOI: https://doi.org/10.12775/LLP.2026.016; *Logic and Logical Philosophy*, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Axiom footprint**: Every theorem in this formalization is proved constructively or classically under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `FirstOrder.Language.Term` (`PaperLib.Logic.MatrixLogic.Consequence`), `KleeneThreeChain` (`PaperLib.Order.Lattice.InvolutionLattice`), and `Multiset` (`Mathlib.Data.Multiset.Basic`).
- **Bisequent axioms in Section 3**: In Section 3 of `Dependence.tex`, a bisequent $\Gamma \Rightarrow \Delta \mid \Pi \Rightarrow \Sigma$ is defined to be axiomatic when at least one of $\Gamma \cap \Sigma$, $\Gamma \cap \Delta$, or $\Pi \cap \Sigma$ is nonempty (`IsAxiomatic`). We formalize both:
  - `BSCDeriv` (using `IsAxiomatic` for arbitrary formulas, matching `Dependence.tex` verbatim), proving soundness, completeness (`k3d_sound_complete`, `lpd_sound_complete`), cut admissibility (`bsc_cut_left_admissible`, `bsc_cut_right_admissible`), height-preserving weakening (`bsc_weak_*`), and contraction admissibility (`bsc_contr_*`); and
  - `BSCAtomicDeriv` (restricting axioms to propositional variables via `IsAtomicAxiomatic`, following Indrzejczak and Petrukhin 2024), showing that height-0 invertibility fails for compound axioms (`not_height_preserving_invertible_at_zero`) while exact height-preserving invertibility (`bscAtomic_height_preserving_invertible`), height-preserving weakening (`bscAtomic_weak_*`), and height-preserving contraction (`bscAtomic_contr_*`) hold in full generality.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2610_08293.lean` | Public root umbrella importing all 10 leaf modules |
| `Papers/arxiv_2610_08293/Syntax.lean` | Propositional language $\mathscr{L}$, variable sets, and Epstein's subject-matter semantics (Definition 2.1) |
| `Papers/arxiv_2610_08293/Infectious.lean` | Logical matrices, infectious values (Definitions 2.2–2.5), and the Ciuni–Ferguson–Szmuc theorem |
| `Papers/arxiv_2610_08293/ThreeValued.lean` | $\mathbf{K_3^w}$, $\mathbf{PWK}$, $\mathbf{K_3}$, $\mathbf{LP}$, $\mathbf{K_3^d}$, $\mathbf{LP^d}$, uniqueness of infectious implication/negation, and Propositions 2.1–2.3 |
| `Papers/arxiv_2610_08293/BisequentCalculus.lean` | Bisequent calculus **BSC**, soundness and completeness (Theorem 3.1), and cut admissibility (Theorem 3.2) |
| `Papers/arxiv_2610_08293/Invertibility.lean` | Height-0 compound-axiom counterexample, `BSCAtomicDeriv`, and invertibility of the four negation rules (Theorem 3.4) |
| `Papers/arxiv_2610_08293/InvertibilityAnd.lean` | Height-preserving invertibility of the four conjunction rules (Theorem 3.4) |
| `Papers/arxiv_2610_08293/InvertibilityOr.lean` | Height-preserving invertibility of the four disjunction rules (Theorem 3.4) |
| `Papers/arxiv_2610_08293/InvertibilityImp.lean` | Height-preserving invertibility of the four implication rules (Theorem 3.4) |
| `Papers/arxiv_2610_08293/Weakening.lean` | Height-preserving admissibility of all four weakening rules (Theorem 3.3, Part I) |
| `Papers/arxiv_2610_08293/StructuralRules.lean` | Height-preserving contraction admissibility (Theorem 3.3, Part II) and combined Theorem 3.4 summary |

## Correspondence with Source Paper (`Dependence.tex`, `arXiv:2610.08293v1`)

| Source Item | Lean Declaration(s) in `Papers.arxiv_2610_08293` |
|:--- |:--- |
| Propositional language $\mathscr{L}$, $\mathrm{var}(A)$, $\mathrm{var}(\Gamma)$ | `propLang`, `PropFormula`, `PropFormula.var`, `PropFormula.neg`, `PropFormula.and`, `PropFormula.or`, `PropFormula.imp` (`Syntax.lean`) |
| Definition 2.1: subject-matter semantics & $s$-validity | `DepMode`, `subjectMatter`, `subjectMatterSet`, `evalDep`, `IsDepValid`, `evalDep_singleton_subLeft_imp_iff`, `evalDep_singleton_subRight_imp_iff` (`Syntax.lean`) |
| Definitions 2.2–2.5: logical matrices, entailment, and infectious values | `MatrixLogic.LogicalMatrix`, `LogicalMatrix.setSetRel`, `IsInfectiousValue`, `HasInfectiousValue`, `IsInfectiousLogic` (`Infectious.lean`) |
| Ciuni–Ferguson–Szmuc (2019) variable-inclusion theorem | `infectiousMatrixS`, `infectiousMatrixT`, `ciuni_ferguson_szmuc_S`, `ciuni_ferguson_szmuc_T` (`Infectious.lean`) |
| $\mathbf{K_3^w}$ and $\mathbf{PWK}$ variable-inclusion corollaries | `k3wMatrix`, `pwkMatrix`, `k3w_setSetRel_iff`, `pwk_setSetRel_iff`, `k3w_setSetRel_of_vars_subset`, `pwk_setSetRel_of_vars_subset` (`ThreeValued.lean`) |
| Rosser–Turquette standard conditions & uniqueness of infectious $\rightarrow, \neg$ | `IsRosserTurquetteClassical`, `wkImp_unique_infectious`, `wkNeg_unique_infectious` (`ThreeValued.lean`) |
| Semantics of $\mathbf{K_3^d}$ and $\mathbf{LP^d}$ | `dep3Struct`, `k3dMatrix`, `lpdMatrix`, `not_hasInfectiousValue_dep3Struct` (`ThreeValued.lean`) |
| Proposition 2.1: interdefinability of $\wedge, \vee, \rightarrow$ | `dep3_and_expressible`, `dep3_or_expressible`, `dep3_imp_expressible` (`ThreeValued.lean`) |
| Proposition 2.2: paracompleteness, paraconsistency, and tautologies | `IsParaconsistent`, `IsParacomplete`, `k3d_isParacomplete`, `k3d_no_tautologies`, `lpd_isParaconsistent`, `lpd_tautology_iff_classical` (`ThreeValued.lean`) |
| Proposition 2.3: separation of $\mathbf{K_3^d}$ from $\mathbf{K_3}$ and $\mathbf{LP^d}$ from $\mathbf{LP}$ | `k3_mp_like_valid`, `k3d_mp_like_not_valid`, `lp_neg_imp_valid`, `lpd_neg_imp_not_valid` (`ThreeValued.lean`) |
| Bisequent calculus **BSC** and provability in $\mathbf{K_3^d}$, $\mathbf{LP^d}$ | `Sequent`, `Bisequent`, `IsAxiomatic`, `BSCDeriv`, `BSCProvable`, `K3dProvable`, `LPdProvable` (`BisequentCalculus.lean`) |
| Theorem 3.1: Soundness and Completeness of **BSC** | `bsc_soundness`, `bsc_completeness`, `k3d_sound_complete`, `lpd_sound_complete` (`BisequentCalculus.lean`) |
| Theorem 3.2: Cut admissibility in **BSC** | `bsc_cut_left_admissible`, `bsc_cut_right_admissible` (`BisequentCalculus.lean`) |
| Theorem 3.3 (Part I): Height-preserving weakening admissibility | `bsc_weak_ll`, `bsc_weak_rl`, `bsc_weak_lr`, `bsc_weak_rr`, `bscAtomic_weak_ll`, `bscAtomic_weak_rl`, `bscAtomic_weak_lr`, `bscAtomic_weak_rr` (`Weakening.lean`) |
| Theorem 3.3 (Part II): Height-preserving contraction admissibility | `bscAtomic_contr_ll`, `bscAtomic_contr_rl`, `bscAtomic_contr_lr`, `bscAtomic_contr_rr`, `bsc_contr_ll`, `bsc_contr_rl`, `bsc_contr_lr`, `bsc_contr_rr` (`StructuralRules.lean`) |
| Theorem 3.4: Height-preserving invertibility | `not_height_preserving_invertible_at_zero`, `BSCAtomicDeriv`, `bscAtomic_inv_*`, `bscAtomic_height_preserving_invertible` (`Invertibility*.lean`, `StructuralRules.lean`) |
