# On Factoring Quantum-Plane Skew Polynomials over $\mathbb{Q}(\omega)(t)$ (`arXiv:2607.02751`)

This package is a Lean 4 formalization of Mark Giesbrecht's paper *"On Factoring Quantum-Plane Skew Polynomials over $\mathbb{Q}(\omega)(t)$"* (`arXiv:2607.02751`). All 18 compiled definitions, facts, propositions, corollaries, algorithms, and theorems in `main.tex` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero megatheorem axioms, together with unconditional non-degenerate joint-hypothesis witnesses in `Witnesses.lean`.

## Source & Attribution

- **Title**: *On Factoring Quantum-Plane Skew Polynomials over $\mathbb{Q}(ω)(t)$*
- **Author(s)**: Mark Giesbrecht
- **Copyright**: Copyright © 2026 Mark Giesbrecht (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.02751 (`arXiv:2607.02751`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Coverage of Compiled Paper Claims

Every declaration lives in `namespace Papers.arxiv_2607_02751` and is exported through `Papers/arxiv_2607_02751.lean`.

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Fact 3.1 (`fact:degrees`, `main.tex:353–369`) | `fact_degrees` | `QuantumPlane.lean` |
| Corollary 1 (`cor:maxdeg`, `main.tex:377–382`) | `cor_maxdeg` | `QuantumPlane.lean` |
| Algorithm 4.1 (`alg:central`, `main.tex:392–425`) | `algCentral`, `effAlgCentral` | `QuantumPlane.lean`, `EffectiveCentralDecomp.lean` |
| Proposition 1 (`prop:centralcorrect`, `main.tex:434–439`) | `prop_centralcorrect`, `effAlgCentral_spec` | `QuantumPlane.lean`, `EffectiveCentralDecomp.lean` |
| Proposition 2 (`prop:normprefilter`, `main.tex:520–524`) | `prop_normprefilter`, `effNormPrefilter_sound` | `QuantumPlane.lean`, `EffectiveCentralDecomp.lean` |
| Definition 5.1 (`def:goodspec`, `main.tex:571–588`) | `IsGoodCentralSpec` | `Specialization.lean` |
| Proposition 3 (`prop:specialized`, `main.tex:643–657`) | `prop_specialized` | `Specialization.lean` |
| Definition 6.1 (`def:goodprime`, `main.tex:702–715`) | `IsGoodPrime` | `PrimeReduction.lean` |
| Proposition 4 (`prop:splitmod`, `main.tex:732–741`) | `prop_splitmod` | `PrimeReduction.lean` |
| Algorithm 6.3 (`alg:onespecialization`, `main.tex:788–831`) | `algOneSpecialization`, `algOneSpecialization_sound` | `ModularAlgorithm.lean` |
| Definition 7.1 (`def:Bcompat`, `main.tex:868–877`) | `IsBCompatible`, `isBCompatible_of_specSkewPoly` | `ModularAlgorithm.lean` |
| Algorithm 7.2 (`alg:lift`, `main.tex:890–945`) | `algLift`, `algLift_sound` | `ModularAlgorithm.lean` |
| Algorithm 8.1 (`alg:full`, `main.tex:973–1023`) | `algFull` | `ModularAlgorithm.lean` |
| Theorem 8.1 (`main.tex:1025–1051`) | `thm_algFull_correct` | `ModularAlgorithm.lean` |
| Proposition 5 (Section 11, `prop:algstatus`, `main.tex:1163–1190`) | `prop_algstatus` | `Computability.lean` |
| Proposition 6 (Section 11, `prop:conditionaldec`, `main.tex:1226–1240`) | `EigenringOracle`, `algFactorCond`, `prop_conditionaldec` | `Computability.lean` |
| Theorem 13.1 (Section 13, `thm:qbarsplit`, `main.tex:1389–1397`) | `thm_qbarsplit`, `thm_qbarsplit_general` | `TsenSplitting.lean` |
| Theorem 13.2 (Section 13, `thm:qbardec`, `main.tex:1415–1421`) | `algFactorQBar`, `thm_qbardec` | `QBarDecidability.lean` |

## Upstream Libraries Reused

This formalization builds directly on `Mathlib` and `TauCeti` canonical carriers rather than reimplementing standard algebra or number theory:

- **`TauCeti.RingTheory.OreExtension`**: Ore/skew polynomial rings (`OreExtension`), used as the canonical carrier for `SkewRing σ`, `QuantumPlaneRing`, `SpecSkewRing`, and `RedSkewRing`.
- **`TauCeti.Algebra.BrauerGroup` & central simple algebra API**: Brauer group, Wedderburn decomposition, degree `TauCeti.Algebra.deg`, Schur index `TauCeti.Algebra.index`, and splitting fields for cyclic quotient algebras `R / R π`.
- **`TauCeti.RingTheory.IsGaloisGroup.Dedekind`** and **`Mathlib.NumberTheory.RamificationInertia.Galois`**: Galois action on primes, ramification/inertia indices, and Dedekind-domain Chinese remaindering.
- **`TauCeti.RingTheory.Polynomial.Resultant.Discriminant`**: polynomial discriminants and separability equivalences.
- **`Mathlib.Computability.Primrec` & `Mathlib.Computability.Partrec`**: formal Turing computability (`Computable`, `Primcodable`) for the effective algebraic models in Sections 11 and 13.

## Module Architecture

- **`SkewPoly.lean`**: Ore/skew polynomial division (`rdiv`, `rrem`), Euclidean right gcd (`gcrd`), monic associates, right divisibility, and irreducible factorization existence.
- **`ReducedNorm.lean`**: Cyclic skew polynomial rings (`IsCyclicFixed`), center `Z(L[x; σ]) = F[χ]`, monic bounds, and multiplicative reduced norm `reducedNorm`.
- **`CyclicAlgebra.lean`**: Quotient cyclic algebras `CyclicQuot h π = L[x; σ] / L[x; σ] π`, simplicity, centrality, degree `m`, Schur index `cyclicIndex`, and Wedderburn structure.
- **`Eigenring.lean`**: Module eigenrings `CyclicEigenring`, `End_A(M_f) ≃ₐ M_ℓ(Dᵐᵒᵖ)`, idempotent splitting (`proper_rightDvd_of_nontrivial_idempotent`), general Fact 3.1, Corollary 1, and Algorithm 4.1 / Proposition 1.
- **`QuantumPlane.lean`**: Quantum-plane dilation automorphism `σ(t) = ω t` on `K(t)`, `QuantumPlaneRing`, `QPRing`, `exists_integral_normalization`, **Fact 3.1** (`fact_degrees`), **Corollary 1** (`cor_maxdeg`), **Algorithm 4.1** (`algCentral`), **Proposition 1** (`prop_centralcorrect`), and **Proposition 2** (`prop_normprefilter`).
- **`Specialization.lean`**: Localized base ring `LocalizedBase`, Kummer extensions `KummerField`, specialization maps `spACoeff` / `specSkewPoly`, **Definition 5.1** (`IsGoodCentralSpec`), and **Proposition 3** (`prop_specialized`).
- **`PrimeReduction.lean`**: `q`-integral localization `IntegralAtPrime`, reduction `redAtPrime` / `redSkewPoly`, **Definition 6.1** (`IsGoodPrime`), Galois descent `barSigmaA`, **Proposition 4** (`prop_splitmod`) via Wedderburn's theorem, and Dedekind CRT (`dedekindCRT`).
- **`ModularAlgorithm.lean`**: Search budgets (`OneSpecBudget`, `LiftBudget`, `GlobalBudget`), **Algorithm 6.3** (`algOneSpecialization`), **Definition 7.1** (`IsBCompatible`), **Algorithm 7.2** (`algLift`), **Algorithm 8.1** (`algFull`), and **Theorem 8.1** (`thm_algFull_correct`).
- **`TsenSplitting.lean`**: `IsC1Field`, Chevalley–Warning and Tsen's theorem for `k(t)` and finite extensions over algebraically closed `k`, triviality of `Br(F_π)`, and **Theorem 13.1** (`thm_qbarsplit`).
- **`SymbolicModel.lean`**, **`EffectiveAlgebra.lean`**, **`EffectiveSkew.lean`**, **`EffectiveFactoring.lean`**, **`EffectiveNumberFieldFactoring.lean`**, **`EffectiveCentral.lean`**, **`EffectiveBound.lean`**, **`EffectiveInterp.lean`**, **`EffectiveFiniteSkew.lean`**, **`EffectiveModular.lean`**, **`EffectiveCentralDecomp.lean`**: Formal Turing-computable (`Computable`) symbolic representations and verified algorithms for fields, rational function fields, skew polynomials, Kronecker/Trager/number-field factoring, central bounds, reduced norms, specialization, inert-prime reduction, Dedekind CRT, rational reconstruction, rational interpolation, and right-division certification.
- **`Computability.lean`**: **Proposition 5** (`prop_algstatus`, parts (a)–(d)) and **Proposition 6** (`EigenringOracle`, `algFactorCond`, `prop_conditionaldec`).
- **`RawAlgArith.lean`**, **`EffectiveQBarCert.lean`**, **`RawSkewArith.lean`**, **`QBarDecidability.lean`**: Zero-inversion exact algebraic model over `ℚ̄`, computable factorization certificate verifier, and **Theorem 13.2** (`algFactorQBar`, `thm_qbardec`).
- **`Witnesses.lean`**: Unconditional non-degenerate joint-hypothesis witnesses on the noncommutative quantum plane `ℚ(t)[x; σ]` (`m = 2`, `ω = -1`, `x * t = -t * x ≠ t * x`, `g = x - t`, `g^2 = x^2 + t^2`, `π = χ + T`, `a = 2`, `q = (5)`) and over `ℚ̄(t)[x; σ]`.
- **`Papers/arxiv_2607_02751.lean`**: Thin root umbrella exporting all 26 submodules.
