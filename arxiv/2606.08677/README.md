# Formalization of arXiv:2606.08677 — *Locally finite sets of derivations*

- **Paper**: Michael Chitayat, Daniel Daigle, and Andriy Regeta, *Locally finite sets of derivations* (`arXiv:2606.08677`)
- **Source**: `LocallyFiniteV3.tex`
- **Root umbrella**: `Papers/arxiv_2606_08677.lean` (`Papers.arxiv_2606_08677`)
- **`PaperLib` prerequisites authored**:
  - `PaperLib.LinearAlgebra.End.{LocallyFinite,LocallyNilpotentSet}` (`PaperLib/LinearAlgebra/End/LocallyFinite`)
  - `PaperLib.RingTheory.Derivation.{LocallyFinite,PolynomialLift}` (`PaperLib/RingTheory/Derivation/LocallyFinite`)
  - `PaperLib.RingTheory.GolodShafarevich.{Inequality,KuroshCounterexample}` (`PaperLib/RingTheory/GolodShafarevich`)
- **Reused library foundations**:
  - `TauCeti.Algebra.Lie.Derivation.Basic` (`TauCeti.derivationLieAlgebra` on arbitrary non-unital, non-associative algebras), `TauCeti.RingTheory.Derivation.{Algebraic,Localization}`, `TauCeti.AlgebraicGeometry.{Modules.GlobalSections,Morphisms.FiniteType,Scheme.FunctionField}`, and `Mathlib.AlgebraicGeometry.QuasiAffine` (`Scheme.IsQuasiAffine`, `isLocalization_basicOpen_of_qcqs`).
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s.

## Formalization Notes

None (`## Formalization Notes`).

## Source & Attribution

- **Title**: *Locally finite sets of derivations*
- **Author(s)**: Michael Chitayat, Daniel Daigle, Andriy Regeta
- **Copyright**: Copyright © 2026 Michael Chitayat, Daniel Daigle, Andriy Regeta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.08677 (`arXiv:2606.08677`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

1. **Weakly Locally Finite Sets of Linear Endomorphisms (`PaperLib/LinearAlgebra/End/{LocallyFinite,LocallyNilpotentSet}.lean`)**:
   - Formalizes locally finite (`Module.End.IsLocallyFiniteSet`) and weakly locally finite (`Module.End.IsWeaklyLocallyFiniteSet`) subsets of $\mathrm{End}_R(V)$, closure under linear spans, associative subalgebras, Lie subalgebras, and directed/chain unions, the bracket insertion lemma (`Module.End.IsLocallyFiniteSet.insert_of_lie_mem`), and König's uniformity theorem showing finite locally nilpotent sets are uniformly locally nilpotent and locally finite (`Module.End.IsLocallyNilpotentSet.isLocallyFiniteSet_lieSpan_of_finite`).
2. **Core Theory, Main Theorem & Algebraic Corollaries (`Papers/arxiv_2606_08677/MainTheorem.lean`)**:
   - Models $\mathrm{Der}_k(B)$ on `TauCeti.derivationLieAlgebra k B` at the paper's full non-unital, non-associative generality (`[NonUnitalNonAssocRing B]`).
   - Formalizes `IsDerivationFinite`, finite-dimensionality of locally finite Lie subalgebras, local finiteness of finitely generated subalgebras of weakly locally finite Lie subalgebras, countable increasing locally finite filtrations when $\mathrm{rank}_k(B) \le \aleph_0$, preservation of (weak) local finiteness under $\mathrm{ad}$, the Zorn/insertion descent step on the iterated bracket sequence `bracketSeq`, `main_theorem`, and Corollaries 1–3 (`corollary_derivedSeries`, `corollary_solvable`, `corollary_solvable_generating_set`, `corollary_extension_by_lfd`).
3. **Derivation-Finite Algebras & Quasi-Affine Varieties (`Papers/arxiv_2606_08677/Examples.lean`)**:
   - Proves all six parts (a)–(f) of Section 3.2 on genuine algebraic and scheme-theoretic carriers: finitely generated non-associative, associative, commutative, and Lie algebras; localizations of finitely generated commutative algebras; domains of finite transcendence degree in characteristic zero; domains with finitely generated fraction field extensions (`Algebra.EssFiniteType`); global sections $\Gamma(X, \top)$ of integral schemes locally of finite type over $k$ (including a proof (under standard Lean axioms) that every intermediate field of a finitely generated field extension is finitely generated); and global sections of quasi-affine schemes locally of finite type over $\mathrm{Spec}(k)$ as well as arbitrary open subsets $U \subseteq \mathrm{Spec}(A)$.
   - Deduced Corollary 4 (`corollary_quasiAffine_solvable`) for solvable Lie subalgebras of $\mathrm{LFD}_k(\Gamma(X, \top))$ on any quasi-affine scheme $X$ locally of finite type over an arbitrary field $k$ (without irreducibility or reducedness restrictions). Note: Remark 3.4's literature comparison with Arzhantsev–Zaidenberg's terminology inside the ind-group Lie algebra $\mathrm{Lie}(\mathrm{Aut}\,X)$ ([FK18, Cor. 7.6.4]) is an informal terminological remark outside the formal theorem statements; the underlying countable filtration property on $\mathrm{Der}_k(\Gamma(X, \top))$ is proved unconditionally in `exists_monotone_locallyFinite_filtration` and `corollary_quasiAffine_solvable`.
4. **Golod–Shafarevich, Daigle's Polynomial Lift & Section 4 Counterexample (`Papers/arxiv_2606_08677/Counterexample.lean`)**:
   - Rather than axiomatizing Golod's counterexample to the Kurosh problem, we prove the graded Golod–Shafarevich inequality and construct `GolodAlgebra k m` under standard Lean axioms over **every** field $k$ (including uncountable fields and arbitrary characteristic) and every integer $m \ge 2$ (`PaperLib.RingTheory.GolodShafarevich`), together with Daigle's coordinate-free polynomial derivation lift (`PaperLib.RingTheory.Derivation.PolynomialLift`).
   - Combines these in `exists_counterexample_lieSubalgebra` on `MvPolynomial ℕ k` to produce an $m$-generated Lie subalgebra $\mathcal{L}_m \subseteq \mathrm{LND}(B) \subseteq \mathrm{LFD}_k(B)$ that is not weakly locally finite while every $(m - 1)$-generated Lie subalgebra is nilpotent, locally nilpotent, and locally finite, proving `not_isDerivationFinite_mvPolynomial_nat` and establishing concrete intended-domain joint non-vacuity benchmarks on $\mathbb{Q}[X_0, X_1]$ and $\mathbb{A}^2_{\mathbb{Q}}$.

## Source-to-Lean Correspondence

| Paper Item (`LocallyFiniteV3.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Unnumbered Main Theorem (lines 430–441) | `MainTheorem.lean` | `bracketSeq`, `bracketSeq_antitone`, `bracketSeq_closed_under_lie`, `main_theorem` |
| Sec. 1, Cor. 1 `\label{21AFB0A0-0700-4E7F-8AE2-D3557F9656CC}` (lines 449–459) | `MainTheorem.lean` | `corollary_derivedSeries`, `corollary_solvable` |
| Sec. 1, Cor. 2 `\label{CFBD926C-B48D-4238-8595-F09AED548518}` (lines 467–471) | `MainTheorem.lean` | `corollary_solvable_generating_set` |
| Sec. 1, Cor. 3 `\label{CA556DEE-FE7D-4364-A217-A983EBE59700}` (lines 475–481) | `MainTheorem.lean` | `corollary_extension_by_lfd` |
| Sec. 1, Cor. 4 `\label{8B9F8C8D-5E7E-44EA-8762-9426050B1F90}` (lines 485–489) | `Examples.lean` | `rank_globalSections_le_aleph0_of_isQuasiAffine`, `corollary_quasiAffine_solvable` |
| Sec. 2, Def. 2.1 `\label{582852DA-9D57-47AC-B351-A3A2CC446141}` (lines 514–524) | `PaperLib/LinearAlgebra/End/LocallyFinite.lean` | `Module.End.IsLocallyFiniteSet`, `Module.End.IsWeaklyLocallyFiniteSet`, `Module.End.IsLocallyFinite` |
| Sec. 2, Rem. 2.2 `\label{03442952-E213-4085-B07A-FABC7408E85A}` (lines 530–538) | `PaperLib/LinearAlgebra/End/LocallyFinite.lean`, `MainTheorem.lean` | `Module.End.IsLocallyFiniteSet.{span,nonUnitalAdjoin,lieSpan}`, `Module.End.IsWeaklyLocallyFiniteSet.{span,nonUnitalAdjoin,lieSpan}`, `IsLocallyFiniteDerSet.{span,lieSpan}`, `IsWeaklyLocallyFiniteDerSet.{span,lieSpan}` |
| Sec. 2, Lem. 2.3 `\label{BB8F3187-088A-4A77-9DA8-3CF3D585A95B}` (lines 544–569) | `PaperLib/LinearAlgebra/End/LocallyFinite.lean` | `Module.End.IsLocallyFiniteSet.insert_of_sub_comm_mem`, `Module.End.IsLocallyFiniteSet.insert_of_lie_mem` |
| Sec. 3, Def. 3.1 `\label{0bg93mm5k6gnndrtuiecj8}` (lines 579–604) | `MainTheorem.lean` | `IsLocallyFiniteDerSet`, `IsWeaklyLocallyFiniteDerSet`, `lfd`, `IsDerivationFinite` |
| Sec. 3, Examples 3.2(a)–(f) `\label{E846360A-FB67-4DC0-8E96-92430F4D1817}` (lines 608–673) | `Examples.lean` | `isDerivationFinite_of_finset_mul_submodule_eq_top`, `isDerivationFinite_of_nonUnitalAlgebra_adjoin_eq_top`, `isDerivationFinite_of_finiteType`, `isDerivationFinite_commutatorRing_of_lieSpan_eq_top`, `isDerivationFinite_of_isLocalization`, `isDerivationFinite_of_trdeg_lt_aleph0`, `isDerivationFinite_of_essFiniteType_isFractionRing`, `isDerivationFinite_of_essFiniteType_fractionRing`, `isDerivationFinite_globalSections_of_isIntegral`, `isDerivationFinite_globalSections_of_isQuasiAffine`, `isDerivationFinite_specOpens` |
| Sec. 3, Remarks 3.3(a)–(c) `\label{142CBB6B-6351-448D-8F1A-49C84484D46B}` (lines 678–708) | `MainTheorem.lean` | `finiteDimensional_of_isLocallyFiniteDerSet`, `isLocallyFiniteDerSet_lieSpan_of_finite`, `exists_monotone_locallyFinite_filtration` |
| Sec. 3, Lem. 3.5 `\label{4979E5BB-25FA-42A9-9B2E-47D08C07D92D}` & `\label{4A1796C5-40AF-4BA4-BFC0-392A69D677C7}` (lines 745–779) | `MainTheorem.lean` | `isLocallyFiniteSet_ad`, `isWeaklyLocallyFiniteSet_ad` |
| Sec. 3, Lem. 3.6 `\label{104779FE-B0E2-4AD0-BB60-6BC97D307EB9}` (lines 784–804) | `MainTheorem.lean` | `isWeaklyLocallyFiniteDerSet_insert` |
| Sec. 3, Lem. 3.7 `\label{DEA84E5E-79BC-4D4B-BF2D-C5735262EA6D}` (lines 809–812) | `MainTheorem.lean` | `isWeaklyLocallyFiniteDerSet_sUnion_of_isChain` |
| Sec. 4, Prop. 4.1 `\label{07BB2397-08C6-4943-A81A-2FC5730BAD29}` (lines 888–901, 977–1034) | `Counterexample.lean` | `lnd`, `lnd_subset_lfd`, `IsLocallyNilpotentDerSet`, `IsUniformlyLocallyNilpotentDerSet`, `exists_counterexample_lieSubalgebra`, `not_isDerivationFinite_mvPolynomial_nat` |
| Sec. 4, Rem. 4.2 `\label{3142A156-11E1-4BE7-BB0C-BA4E9224347D}` (lines 910–919) | `Counterexample.lean` | `isLocallyFiniteDerSet_of_fg_of_isLocallyNilpotentDerSet` |
| Sec. 4, Rem. 4.3 `\label{8707A8D6-41F8-4B7E-9EEC-460E290C67C5}` (lines 921–927) | `PaperLib/RingTheory/Derivation/LocallyFinite.lean`, `Counterexample.lean` | `TauCeti.derivationLieAlgebra.locfinNonUnitalSubalgebra`, `TauCeti.derivationLieAlgebra.locfinSubalgebra`, `locfinNonUnitalSubalgebra_eq_top_iff_isLocallyFiniteDerSet`, `locfinSubalgebra_eq_top_iff_isLocallyFiniteDerSet` |
| Sec. 4, Lem. 4.4 `\label{pcv0b9i349r09f}` (lines 929–973) | `PaperLib/RingTheory/Derivation/PolynomialLift.lean`, `Counterexample.lean` | `MvPolynomial.exists_endToDerivationLieAlgebra_of_trdeg_eq_rank`, `exists_mvPolynomial_derivation_lift`, `exists_polynomial_derivation_lift_of_algEquiv` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `PaperLib/LinearAlgebra/End/LocallyFinite.lean` | 990 |
| `PaperLib/LinearAlgebra/End/LocallyNilpotentSet.lean` | 893 |
| `PaperLib/RingTheory/Derivation/LocallyFinite.lean` | 1,038 |
| `PaperLib/RingTheory/Derivation/PolynomialLift.lean` | 913 |
| `PaperLib/RingTheory/GolodShafarevich.lean` | 39 |
| `PaperLib/RingTheory/GolodShafarevich/Inequality.lean` | 953 |
| `PaperLib/RingTheory/GolodShafarevich/KuroshCounterexample.lean` | 1,264 |
| `Papers/arxiv_2606_08677/MainTheorem.lean` | 991 |
| `Papers/arxiv_2606_08677/Examples.lean` | 776 |
| `Papers/arxiv_2606_08677/Counterexample.lean` | 1,000 |
| `Papers/arxiv_2606_08677.lean` | 109 |
| **Total (`Papers/arxiv-2606.08677*`)** | **2,876** |
| **Total including new Layer 3 `PaperLib` modules** | **8,966** |
