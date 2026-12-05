# ZFLean: a framework for set-level mathematics in Lean (`arXiv:2604.24195`)

Lean 4 (`v4.36.0`) formalization of *ZFLean: a framework for set-level mathematics in Lean* by
Vincent Trélat and Matteo Pouillat (`arXiv:2604.24195`), built directly on Mathlib's ZFC model
(`Mathlib.SetTheory.ZFC.PSet` and `Mathlib.SetTheory.ZFC.Basic`) under standard Lean axioms.

## Source & Attribution

- **Title**: *ZFLean: a framework for set-level mathematics in Lean*
- **Author(s)**: Vincent Trélat, Matteo Pouillat
- **Copyright**: Copyright © 2026 Vincent Trélat (`\Copyright{Vincent Trélat}` in `main.tex`)
- **Source**: https://arxiv.org/abs/2604.24195 (`arXiv:2604.24195`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- [`Papers/arxiv_2604_24195.lean`](Papers/arxiv_2604_24195/): root export module.
- [`Papers/arxiv_2604_24195/Pairs.lean`](Papers/arxiv_2604_24195/Pairs.lean): Kuratowski pair projections (`fst`, `snd`) and
  pair/function lemmas (Section 2).
- [`Papers/arxiv_2604_24195/Relations.lean`](Papers/arxiv_2604_24195/Relations.lean): relational calculus (`relId`,
  `relConverse`, `relComp`, `relDom`, `relRange`, `relImage`), partial/total/injective/surjective/
  bijective predicates, `fapply`, set-level $\lambda$-abstraction (`zlambda`), Theorem `thm:lambda`
  (with sharpened extensionality and counterexample), and Example `ex:func-ext` (Section 3).
- [`Papers/arxiv_2604_24195/Booleans.lean`](Papers/arxiv_2604_24195/Booleans.lean): `zfBoolSet`, `ZFBool`, `ZFBool.casesOn`,
  Boolean operations and `BooleanAlgebra ZFBool`, bridge `zfBoolEquivBool : ZFBool ≃ Bool`, and
  transported distributivity `ZFBool.and_or_distrib_left` (Sections 4.1–4.2).
- [`Papers/arxiv_2604_24195/Naturals.lean`](Papers/arxiv_2604_24195/Naturals.lean): `IsInductive`, least inductive set
  `zfNatSet` (`def:nat`, independence of $S^\infty$, equality with `ZFSet.omega`), `ZFNat`,
  `LinearOrder ZFNat`, well-founded recursor `ZFNat.rec`, arithmetic, `CommSemiring ZFNat`,
  `ring`-proved binomial square (`ex:nat-ring`), and bridges `zfNatEquivNat`, `zfNatRingEquivNat`,
  `zfNatOrderIsoNat` (Sections 4.1–4.2).
- [`Papers/arxiv_2604_24195/IntegersRationals.lean`](Papers/arxiv_2604_24195/IntegersRationals.lean): quotient integers
  `ZFInt` (`CommRing`, `LinearOrder`, `IsStrictOrderedRing`), canonical representative set `zfIntSet`
  and equivalence `zfIntSetEquivZFInt`, nonnegative bridge `zfNatEquivNonnegZFInt`, bridges to `ℤ`,
  and quotient rationals `ZFRat` (`Field`, bridges to `ℚ`) (Sections 4.1–4.2).
- [`Papers/arxiv_2604_24195/SumsOptions.lean`](Papers/arxiv_2604_24195/SumsOptions.lean): coproducts `ZFSum` (`inl`, `inr`,
  `casesOn`, `zfSumEquivSum`) and options `ZFOption` (`none`, `some`, `casesOn`,
  `zfOptionEquivOption`) (Sections 4.1–4.2).
- [`Papers/arxiv_2604_24195/Isomorphisms.lean`](Papers/arxiv_2604_24195/Isomorphisms.lean): set-level embeddings
  `IsEmbeddable`, isomorphisms `IsIso`, equivalence relation `isIso_equivalence`,
  Cantor–Schröder–Bernstein theorem `isIso_of_biembedding`, two-sided inverse criterion
  `isIso_of_two_sided_inverse`, currying/uncurrying (`curry`, `uncurry`, `lem:curry-uncurry-inverse`),
  currying isomorphism `isIso_curry` (`thm:isIso_curry`), and non-degenerate witness
  `nondegenerate_csb_witness` (Sections 4.2 & 5.1).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Sec. 2.1–2.2 (`PSet`, `ZFSet`, `IsFunc`, `funs`, L490–599) | Upstream `Mathlib.SetTheory.ZFC.{PSet,Basic}` + `isFunc_iff` |
| Def. Projections $\pi_1, \pi_2$ & `lst:pair-proj` (L557–581) | `fst`, `snd`, `fst_pair`, `snd_pair`, `pair_eta`, upstream `ZFSet.pair_mem_prod` |
| `def:rel-basic` (L618–638) | `relId`, `relConverse`, `relComp`, `isFunc_relId`, `isBijective_relId`, `relComp_assoc`, `relComp_relId_left`, `relComp_relId_right`, `relConverse_relConverse`, `relConverse_relComp` |
| `def:dom-range-image` (L640–651) | `relDom`, `relRange`, `relImage`, `relImage_relComp` |
| Def. Partial functions & properties (L654–662) | `IsPFunc`, `IsInjective`, `IsSurjective`, `IsBijective` |
| Sec. 3.2 `fapply` & `zlambda` (L668–680) | `IsPFunc.exists_unique_of_mem_dom`, `fapply`, `fapply_relId`, `fapply_relComp`, `relImage_singleton_eq_singleton_fapply`, `zlambda`, `isFunc_zlambda`, `zlambda_mem_funs` |
| `thm:lambda` (L683–708) | `lambda_spec`, `lambda_ext_iff` (+ `lambda_ext_iff_counterexample`), `fapply_lambda`, `fapply_lambda_total`, `lambda_eta` |
| `ex:func-ext` (L713–733) | `isFunc_ext_iff` |
| `lst:automation-layer-thm` & `lst:simp-rules` (L780–804) | `subset_prod_inv`, `isPFunc_relId`, `isFunc_relComp`, `relImage_empty`, `relRange_relId`, `relImage_converse_self_of_bijective` |
| Sec. 4.1 Booleans & `lst:zfbool-casesOn`, `lst:bool-lemmas` (L874–917) | `zfBoolSet`, `ZFBool`, `ZFBool.casesOn`, `ZFBool.and`, `ZFBool.or`, `ZFBool.not`, `ZFBool.zfBoolSet_sdiff_not_mem`, `ZFBool.instBooleanAlgebra`, `ZFBool.and_comm`, `ZFBool.and_assoc`, `ZFBool.and_true`, `ZFBool.and_intro` |
| Sec. 4.1 Inductive set & `def:nat` (L964–996) | `IsInductive`, `sInf`, `zfNatSet`, `zfNatSet_eq_sInter_of_isInductive`, `zfNatSet_eq_omega`, `ZFNat`, `ZFNat.zero`, `ZFNat.succ`, `ZFNat.one`, `ZFNat.instLinearOrder` |
| `lst:nat-rec`, `lst:nat-lemmas`, `ex:nat-ring` (L997–1029) | `ZFNat.rec`, `ZFNat.induction`, `ZFNat.strong_induction`, `ZFNat.pred`, `ZFNat.add`, `ZFNat.sub`, `ZFNat.mul`, `ZFNat.sub_add_distrib`, `ZFNat.left_distrib`, `ZFNat.mul_lt_mono`, `ZFNat.instCommSemiring`, `ZFNat.binomial_sq` |
| Sec. 4.1 Integers & Remark (L1032–1079) | `zfIntRel`, `zfIntSetoid`, `ZFInt`, `ZFInt.instCommRing`, `ZFInt.instLinearOrder`, `ZFInt.instIsStrictOrderedRing`, `zfIntSet`, `zfIntSetEquivZFInt`, `zfNatEquivNonnegZFInt` |
| Sec. 4.1 Rationals (L1081–1086) | `ZFIntNZ`, `zfRatRel`, `zfRatSetoid`, `ZFRat`, `ZFRat.instField` |
| Sec. 4.1 Coproducts & Options (L1087–1109) | `zfSumSet`, `ZFSum`, `ZFSum.inl`, `ZFSum.inr`, `ZFSum.casesOn`, `ZFOption`, `ZFOption.none`, `ZFOption.some`, `ZFOption.casesOn` |
| Sec. 4.2 Embeddings, Isomorphisms & CSB (L1114–1138) | `IsEmbeddable`, `IsIso`, `isIso_equivalence`, `isIso_of_biembedding`, `nondegenerate_csb_witness` |
| Sec. 4.2 Bridges & Example (L1140–1153) | `zfBoolEquivBool`, `zfNatEquivNat`, `zfNatRingEquivNat`, `zfNatOrderIsoNat`, `zfIntEquivInt`, `zfIntRingEquivInt`, `zfIntOrderIsoInt`, `zfRatEquivRat`, `zfRatRingEquivRat`, `zfSumEquivSum`, `zfOptionEquivOption`, `ZFBool.and_or_distrib_left` |
| Sec. 5.1 Currying, `lem:curry-uncurry-inverse`, `thm:isIso_curry` (L1162–1269) | `curryFun`, `uncurryFun`, `curry`, `uncurry`, `isFunc_curry`, `isFunc_uncurry`, `curry_comp_uncurry`, `uncurry_comp_curry`, `isIso_of_two_sided_inverse`, `isIso_curry` |

## Scope & Tactic Automation

Section 3.3 (`main.tex:735-806`) also describes custom Lean tactic metaprograms (`zrel`, `zpfun`,
`zfun`) for discharging relational and functional side-conditions in proof scripts. In accordance
with repository policy excluding custom syntax/macro/elaborator declarations outside
`PaperLib/Meta/`, this formalization proves all mathematical closure and simplification theorems
from Section 3.3 (`subset_prod_inv`, `isPFunc_relId`, `isFunc_relComp`, `relImage_empty`,
`relRange_relId`, `relImage_converse_self_of_bijective`) directly and passes side-condition proofs
explicitly.

## Formalization Notes

1. **Codomain-closure hypothesis in Theorem `thm:lambda` (Extensionality, `main.tex:691-694`, `arXiv:2604.24195`)**:
   Theorem `thm:lambda` introduces $e, e'$ as arbitrary unary Lean-level endofunctions on sets and
   states extensionality as
   $(\lambda^{\mathsf{z}} : A \to B \mid x \mapsto e(x)) = (\lambda^{\mathsf{z}} : A \to B \mid x \mapsto e'(x)) \iff \forall x \in A,\, e(x) = e'(x)$.
   Without requiring values on $A$ to land in $B$, the forward direction does not hold:
   `Papers.arxiv_2604_24195.lambda_ext_iff_counterexample` proves under standard Lean axioms that
   for nonempty sets $A = B = \{\varnothing\}$ and constant functions $e(x) = \{\varnothing\}$,
   $e'(x) = \{\{\varnothing\}\}$, both $\lambda$-abstractions equal $\varnothing$ while
   $e(\varnothing) \neq e'(\varnothing)$. The sharp repaired equivalence
   `Papers.arxiv_2604_24195.lambda_ext_iff` requires the exact necessary and sufficient condition
   $\forall x \in A,\, e(x) \in B \lor e'(x) \in B$, and $\beta$-reduction
   (`Papers.arxiv_2604_24195.fapply_lambda`) likewise requires $e(x) \in B$ so that
   $x \in \mathsf{Dom}(\lambda^{\mathsf{z}} A\, B\, e)$. All downstream results (`isFunc_ext_iff`,
   `curry_comp_uncurry`, `uncurry_comp_curry`, `isIso_curry`) satisfy codomain closure and are proved
   in full.

2. **Set-theoretic complement for Boolean negation (`main.tex:876, 901`, `arXiv:2604.24195`)**:
   In Section 4.1 (`main.tex:876`), Boolean negation on
   $\mathbb{B} = \{\bot, \top\} = \{\varnothing, \{\varnothing\}\}$ is described in prose as
   "set-theoretic complement relative to $\mathbb{B}$" while preserving membership in $\mathbb{B}$
   (`main.tex:901`). Literally taking $\mathbb{B} \setminus p$ never lands in $\mathbb{B}$:
   `Papers.arxiv_2604_24195.ZFBool.zfBoolSet_sdiff_not_mem` proves under standard Lean axioms that
   $\mathbb{B} \setminus p \notin \mathbb{B}$ for every $p \in \mathbb{B}$ (since
   $\mathbb{B} \setminus \varnothing = \{\varnothing, \{\varnothing\}\}$ and
   $\mathbb{B} \setminus \{\varnothing\} = \{\{\varnothing\}\}$). Viewing
   $\mathbb{B} = \mathcal{P}(\{\varnothing\})$ as the powerset Boolean algebra of
   $\top = \{\varnothing\}$, Boolean negation is the complement relative to $\top$, namely
   $\top \setminus p$ (which also equals $\bigcup(\mathbb{B} \setminus \{p\})$, proved in
   `Papers.arxiv_2604_24195.ZFBool.val_not_eq_sUnion_sdiff_singleton`), yielding the full
   `BooleanAlgebra ZFBool` structure and `ZFBool ≃ Bool` bridge.
