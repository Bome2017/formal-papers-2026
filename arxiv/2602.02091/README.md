# Mechanized Undecidability of Higher-order $\beta$-Matching (Extended Version)

Lean 4 (`v4.36.0`) formalization of Andrej Dudenhefner, *"Mechanized Undecidability of
Higher-order beta-Matching (Extended Version)"* (`arXiv:2602.02091v1`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in namespace
`Papers.arxiv_2602_02091`.

## Source & Attribution

- **Title**: *Mechanized Undecidability of Higher-order beta-Matching (Extended Version)*
- **Author(s)**: Andrej Dudenhefner
- **Copyright**: Copyright © 2026 Andrej Dudenhefner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.02091v1 (`arXiv:2602.02091v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Foundations

All theorems are proved unconditionally from scratch over upstream `Mathlib`, `Cslib`, and
`CslibFrontier` carriers:

- **Untyped and simply typed $\lambda$-calculus**: `Cslib.Languages.LambdaCalculus.LocallyNameless`
  (`Term`, `FullBeta`, `FullBetaConfluence`, `Stlc.Ty`, `Stlc.Typing`, `Stlc.FullBeta`
  preservation and normalization).
- **Computability and undecidability**: `Mathlib.Computability.Primrec`,
  `Mathlib.Computability.Reduce` (`ManyOneReducible`), `Mathlib.Computability.Halting`, and
  `CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Universal` (universal single-tape
  Turing machine halting problem, reduced primitive-recursively to `SSTS01` to establish
  Theorem 2 (`thm:ssts_undec`) without external axioms).

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2602_02091.lean` | Public root export module for the package |
| `Papers/arxiv_2602_02091/SSTS.lean` | Simple semi-Thue systems (`SSTSRule`, `SSTS`, `SSTS01`), `Primcodable`, Examples `xmp:ssts`, `xmp:neg-ssts` |
| `Papers/arxiv_2602_02091/SSTSUndec.lean` | Primitive recursive reduction from universal `TM0` halting to `SSTS01` (`thm:ssts_undec`) |
| `Papers/arxiv_2602_02091/LambdaBase.lean` | Locally nameless STLC wrappers, Problem `prb:hom` (`HOMInstance`, `HOMbeta`), Examples `xmp:derive`, `xmp:hom` |
| `Papers/arxiv_2602_02091/TermCoding.lean` | Primitive recursive Gödel encoding of types, terms, raw instances, and typing checker |
| `Papers/arxiv_2602_02091/PrimcodableHOM.lean` | Decidability of closed STLC typability and genuine `Primcodable HOMInstance` |
| `Papers/arxiv_2602_02091/AlphabetGadgets.lean` | Projections `pi`, `caseTerm`, `delta` (`lem:delta`), `gammaCtx`, `sigmaType`, `InQ`, `InR` (`def:ring`) |
| `Papers/arxiv_2602_02091/SyntacticEnvs.lean` | Shape gadgets `termHStar`, `termH0`, `termHR` (`def:H`), substitutions `S_F`, `S_H` (`def:SF_SH`) |
| `Papers/arxiv_2602_02091/SyntacticConstraints.lean` | Lemmas `lem:ring2`, `lem:ring1`, and Theorem `thm:shape` (`shape_of_sf_sh`) |
| `Papers/arxiv_2602_02091/SemanticGadgets.lean` | Rule gadgets `termGStar`, `termG0`, `termGR`, `termGij` (`def:G`), `S_G` (`def:S_G`), Example `xmp:rule` |
| `Papers/arxiv_2602_02091/SemanticConstraints.lean` | Lemmas `lem:Q_ssts_sem`, `lem:R_ssts_sem`, and `lem:ssts_to_constr` (`ssts01_iff_constraints`) |
| `Papers/arxiv_2602_02091/HOMUndec.lean` | Matching instance `homInstance`, Theorems `thm:ssts_to_hom` and `thm:hom_undec`, non-vacuity witnesses |
| `Papers/arxiv_2602_02091/IntersectionBase.lean` | Bakel intersection types (`ITy`, `ITyping`, `ITyInhabited`), weak normalization (`ityping_exists_normal`) |
| `Papers/arxiv_2602_02091/IntersectionSound.lean` | Uniform intersection type `uniformITy` and soundness (`ityping_q_sound`, `ityping_r_sound`) |
| `Papers/arxiv_2602_02091/IntersectionTypes.lean` | Equivalence `ssts01_iff_ityInhabited` (`prop:uniform` (3)), Examples `xmp:inh_Q`, `xmp:inh_R`, `exists_ityped_betaStep_self` |
| `Papers/arxiv_2602_02091/FiniteModel.lean` | Full finite-type models (`FullModel`, `Denotes`, `PartialFiniteFun`, `PartialLambdaDefinable`, `uniformFiniteFun`, `semH_inR`) |
| `Papers/arxiv_2602_02091/Uniform.lean` | Equivalence `ssts01_iff_lambdaDefinable` (`prop:uniform` (4)), 4-way TFAE `uniform_tfae` (`prop:uniform`), witnesses |

## Correspondence with `main.tex`

All declarations live in `namespace Papers.arxiv_2602_02091`.

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| --- | --- | --- |
| Def. `def:terms`–`def:stlc` (L139–195) | `LTerm`, `BetaStep`, `BetaSteps`, `BetaEq`, `STy`, `iota`, `Ctx`, `HasType` | `LambdaBase.lean` |
| Ex. `xmp:derive` (L196) | `exampleDeriveTerm`, `exampleDerive_typing` | `LambdaBase.lean` |
| Problem `prb:hom` (L218) | `RawHOMInstance`, `HOMInstance`, `HOMbeta` | `LambdaBase.lean`, `PrimcodableHOM.lean` |
| Ex. `xmp:hom` (L235) | `exampleHOMInstance`, `exampleHOM_solvable` | `LambdaBase.lean` |
| Def. `def:ssts` (L338) | `SSTSRule`, `SSTS`, `SSTSStep`, `SSTSRewrites` | `SSTS.lean` |
| Problem `prb:ssts01` (L346) | `SSTS01` | `SSTS.lean` |
| Thm. 2 (`thm:ssts_undec`, L351) | `halting_manyOneReducible_ssts01`, `not_computablePred_ssts01` | `SSTSUndec.lean` |
| Ex. `xmp:ssts`, `xmp:neg-ssts` (L367–374) | `exampleSSTS`, `ssts01_exampleSSTS`, `exampleNegSSTS`, `not_ssts01_exampleNegSSTS` | `SSTS.lean` |
| Def. `def:case` (L408) & Lemma 1 (L416) | `caseTerm`, `caseTerm_pi_betaSteps`, `closed_typed_kappa_reduces_pi` | `AlphabetGadgets.lean` |
| Lem. 2 (`lem:delta`, L426) | `delta`, `delta_pi_top_betaSteps`, `delta_pi_ne_top_betaSteps` | `AlphabetGadgets.lean` |
| Def. `def:ring` (L443) | `InQ`, `InR` | `AlphabetGadgets.lean` |
| Def. `def:Gamma` (L460) | `gammaBase`, `gammaCtx`, `sigmaType`, `shapeVars`, `shapeTypes` | `AlphabetGadgets.lean` |
| Def. `def:H` (L474) | `termHStar`, `termH0`, `termHR` | `SyntacticEnvs.lean` |
| Def. `def:SF_SH` (L490) | `envSF`, `substSF`, `envSH`, `substSH`, `sfArgs`, `shArgs` | `SyntacticEnvs.lean` |
| Lem. 3 (`lem:ring2`, L504) | `inQ_of_sf_sh`, `inQ_sf_sh` | `SyntacticConstraints.lean` |
| Lem. 4 (`lem:ring1`, L516) | `inR_of_sf_sh`, `inR_sf_sh` | `SyntacticConstraints.lean` |
| Thm. 3 (`thm:shape`, L530) | `peel_sigmaType_normal`, `shape_of_sf_sh` | `SyntacticConstraints.lean` |
| Def. `def:G` (L585) | `termGStar`, `termG0`, `termGR`, `termGij`, `evalGStar`, `evalG0`, `evalGR` | `SemanticGadgets.lean` |
| Def. `def:S_G` (L613) | `envSG`, `substSG`, `sgArgs` | `SemanticGadgets.lean` |
| Ex. `xmp:rule` (L623) | `exampleRule_pos1`–`exampleRule_pos4`, `exampleRule_illegal` | `SemanticGadgets.lean` |
| Lem. 5 (`lem:Q_ssts_sem`, L638) | `q_ssts_sem` | `SemanticConstraints.lean` |
| Lem. 6 (`lem:R_ssts_sem`, L670) | `r_ssts_sem_gen`, `r_ssts_sem` | `SemanticConstraints.lean` |
| Lem. 7 (`lem:ssts_to_constr`, L718) | `ssts01_iff_constraints` | `SemanticConstraints.lean` |
| Thm. 4 (`thm:ssts_to_hom`, L746) | `homInstance`, `ssts01_iff_hombeta`, `primrec_homInstance`, `ssts01_manyOneReducible_hombeta` | `HOMUndec.lean` |
| Thm. 5 (`thm:hom_undec`, L769) | `halting_manyOneReducible_hombeta`, `not_computablePred_hombeta` | `HOMUndec.lean` |
| Rem. 5 (`rem:G`, L834) | `FullModel`, `Denotes`, `semDelta`, `semGR`, `semG0`, `semGStar`, `inputG`, `uniformFiniteFun` | `FiniteModel.lean` |
| Def. `def:itypes` (L869–897) | `ITy`, `ICtx`, `ITyping`, `ITyInhabited`, `ityping_exists_normal` | `IntersectionBase.lean` |
| Ex. `xmp:inh_Q`, `xmp:inh_R` (L908–928) | `exampleInhQ_judgments`, `exampleInhR_judgments` | `IntersectionTypes.lean` |
| Prop. 1 (`prop:uniform`, L968–976) | `ssts01_iff_hombeta`, `ssts01_iff_ityInhabited`, `ssts01_iff_lambdaDefinable`, `uniform_tfae` | `HOMUndec.lean`, `IntersectionTypes.lean`, `Uniform.lean` |
| Joint witnesses | `hombeta_exampleSSTS`, `not_hombeta_exampleNegSSTS`, `uniform_exampleSSTS`, `uniform_exampleNegSSTS` | `HOMUndec.lean`, `Uniform.lean` |

## Formalization Notes

- **Intersection type normalization with empty intersections (`main.tex:899`, `arXiv:2602.02091v1`)**:
  Definition `def:itypes` (`main.tex:869–897`) adopts van Bakel's presentation of intersection types
  with $n \ge 0$, which allows empty intersections (`[] → φ`). While the informal prose at
  `main.tex:899` mentions strong normalization for this system, allowing $n = 0$ permits
  unconstrained arguments to constant abstractions—for instance,
  $M = (\lambda\_. x)\,((\lambda y. y\,y)\,(\lambda y. y\,y))$ is typable under $x : a$ yet
  reduces to itself in one $\beta$-step. This is witnessed by
  `Papers.arxiv_2602_02091.exists_ityped_betaStep_self`. Weak normalization still holds
  unconditionally for the exact $n \ge 0$ system: we prove
  `Papers.arxiv_2602_02091.ityping_exists_normal` via normal approximants, Kripke-style
  reducibility, and confluence (`confluent_fullBeta`), which supplies the exact normal-form
  inhabitant needed to prove `ssts01_iff_ityInhabited` and `uniform_tfae` with zero changes to
  Definition `def:itypes`.

- **Partial finite-function $\lambda$-definability in Proposition 1 (4) (`prop:uniform`, Remark 5 / `rem:G`, `main.tex:982–983`)**:
  Proposition 1 (4) leaves the precise definition of $\lambda$-definability for $\mathcal{F}_\mathfrak{R}$
  informal while referring to the partial function tables in Remark 5 (`rem:G`) and noting
  (`main.tex:982–983`) that the realizer is essentially a member of $\mathcal{R}_1$. Accordingly,
  `Papers.arxiv_2602_02091.ssts01_iff_lambdaDefinable` and `Papers.arxiv_2602_02091.uniform_tfae`
  formalize Proposition 1 (4) as partial finite-function $\lambda$-definability
  (`PartialLambdaDefinable (uniformFiniteFun R)`) over `FullModel (Fin (maxSymbol R + 5))` rather
  than total $\lambda$-definability.
