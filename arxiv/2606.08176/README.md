# Constructive Stone Representations for Separated Swap and Boolean Algebras (`arXiv:2606.08176`)

Lean 4 formalization of Daniel Misselbeck-Wessel and Iosif Petrakis, *Constructive Stone
representations for separated swap and Boolean algebras* (`arXiv:2606.08176`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor statement discrepancies identified while formalizing
`arXiv:2606.08176` (`Stone.tex`), together with the precise
adjustments made in Lean and compiling counterexamples in `namespace Papers.arxiv_2606_08176`.

### 1. Symmetry (`Ineq4`) of Inequality Relations (Definition 2.2, `Stone.tex:1490–1504`)

- **Source statement (`arXiv:2606.08176`)**: Definition 2.2 defines a *set with
  an inequality* `𝒳 = (X, =_X, ≠_X)` using only condition `(Ineq_1)` (`x =_X y ∧ x ≠_X y → ⊥`),
  introducing symmetry `(Ineq_4)` (`x ≠_X y → y ≠_X x`) only for apartness relations. Subsequent
  definitions and proofs over `SetIneq` and `SetExtIneq` — including the swap complement
  `-𝑨 := (A⁰, A¹)` in Definition 3.3 (`Stone.tex:1678`), strong extensionality of
  `χ_𝑨` in Remark 4.2(i) (`Stone.tex:1792`), and well-definedness of `δ(𝒇)` in
  Proposition 5.1 (`Stone.tex:1956`) — use symmetry of `≠_X` to pass from
  `A¹ )( A⁰` to `A⁰ )( A¹`.
- **Formalization adjustment & counterexample**: `SetIneq` (`ExtensionalSubsets.lean`) includes
  `Ineq4`, while `PreSetExtIneq` records `Ineq1` and `Ineq2` without symmetry. Theorem
  `erratum_asymmetric_ineq_compl_not_disj` (`BooleanStone.lean`) exhibits a `PreSetExtIneq` on
  `Bool` (`x ≠ y :↔ x = true ∧ y = false`) and subsets `A¹ = {true}`, `A⁰ = {false}` satisfying
  `A¹ )( A⁰` whose swapped pair `(A⁰, A¹)` fails strong disjointness.

### 2. Type-`(II)` Meet with `0_𝑿` and Join with `1_𝑿` (Proposition 3.5, `Stone.tex:1718–1725`)

- **Source statement (`arXiv:2606.08176`)**: Proposition 3.5 concerns the
  type-`(II)` operations `(∨, ∧)` on `ℰ^)( (X)` (`Stone.tex:1669, 1676–1677`) and states in
  parts `(v)` and `(vi)` that `0_𝑿 ∧ 𝑨 = 0_𝑿` and `1_𝑿 ∨ 𝑨 = 1_𝑿`. As noted later by the authors
  in Proposition 6.5(3)–(4) (`Stone.tex:2125–2126`), in type `(II)` one instead
  has `0_𝑿 ∧ 𝑨 = 0_𝑨` and `1_𝑿 ∨ 𝑨 = 1_𝑨` (whereas `0 ∧ a = 0` and `1 ∨ a = 1` are the type-`(I)`
  identities of Proposition 6.4(1)–(2)).
- **Formalization adjustment & counterexample**: Theorems `ComplSet.zeroX_and_zeroOf_inf` and
  `ComplSet.oneX_and_oneOf_sup` (`ExtensionalSubsets.lean`) establish `0_𝑿 ⊓ 𝑨 = 0_𝑨` and
  `1_𝑿 ⊔ 𝑨 = 1_𝑨`, prove that equality with `0_𝑿` (resp. `1_𝑿`) holds if and only if `𝑨` is total,
  and verify `0_𝑿 ∩ 𝑨 = 0_𝑿` and `1_𝑿 ∪ 𝑨 = 1_𝑿` for the type-`(I)` operations `inter1`/`union1`.
  Theorem `erratum_typeII_zeroX_inf_ne_zeroX` (`BooleanStone.lean`) shows on `X = ℕ` that
  `𝑨 = (⦰_ℕ, ⦰_ℕ)` satisfies `0_ℕ ⊓ 𝑨 ≠ 0_ℕ` and `1_ℕ ⊔ 𝑨 ≠ 1_ℕ`.

### 3. Global Zero Join Neutrality in Swap Algebras (Definition 6.1, `Stone.tex:2061`)

- **Source statement (`arXiv:2606.08176`)**: In Definition 6.1, condition
  `(swapa_{10})` prints only `a =_A 0_a ∨ a`, while `0 ∨ a =_A a` is stated later as Proposition
  6.3(9) (`Stone.tex:2101`, proved for complemented subsets in Proposition
  3.5(iv)). Without `0 ∨ a =_A a`, the global constants `0, 1` appear in
  Definition 6.1 only in `(swapa_5) : 0 ≠_A 1` and `(swapa_6) : -0 =_A 1`,
  which do not determine `(0, 1)` uniquely among complementary pairs `(c, -c)`.
- **Formalization adjustment & counterexample**: `SwapAlgebra` (`SwapAlgebras.lean`) includes
  `zero_sup : ∀ a, 0 ∨ a =_A a` alongside `zeroOf_sup`. Theorem
  `erratum_swap_without_zero_sup_counterexample` (`BooleanStone.lean`) shows on the divisor swap
  algebra `D_6 = {1, 2, 3, 6}` that reassigning `0 := 2` and `1 := 3` satisfies `(swapa_1)`–`(swapa_9)`,
  `0_a ∨ a =_A a`, and `(swapa_I)` while violating `0 ∨ 1 =_A 1` and `0_0 =_A 0`.

### 4. Character Domain in Footnote 15 on `D_{p^2}` (Definition 7.3, `Stone.tex:2240`)

- **Source statement (`arXiv:2606.08176`)**: Footnote 15 states that for a prime `p`, the type-`(I)`
  divisor swap algebra `D_{p^2} = {1, p, p^2}` has two fields of elements (`{1, p^2}` and `D_{p^2}`)
  and one partial character *"defined on `{1, p}`"*. Here `{1, p}` is a typographical slip for the
  field `{1, p^2}`, since `{1, p}` does not contain the top element `p^2` of `D_{p^2}` and is not
  closed under `-n = p^2 / n`.
- **Formalization adjustment & counterexample**: Theorem `erratum_footnote15_prime_square_fields`
  (`BooleanStone.lean`) verifies on `D_4 = {1, 2, 4}` (`p = 2`) that `{1, 2}` is not a type-`(I)`
  field of elements, `{1, 4}` is a type-`(I)` field of elements carrying the unique `SwapCharI D_4`,
  and `D_4` admits no total `SwapCharI` because `-2 = 2`.

### 5. Character Inhabitation and Canonical Booleans in Stone–Čech (Theorems 10.1 and 11.2, `Stone.tex:2590–2626, 2668, 2770–2805`)

- **Source statement (`arXiv:2606.08176`)**: Theorems 10.1 and 11.2 state
  for an arbitrary swap algebra `A` of type `(II)` (resp. Boolean algebra `A`) that `(σA, =_{σA}, ≠_{σA})`
  is a swap algebra of type `(II)` (resp. Boolean algebra), and part `(iv)` derives `(bool_1)` on
  `σA` (`0_{σA} ≠_{σA} 1_{σA}`) from `(bool_1)` on `A` (`0_A ≠_A 1_A`) by invoking
  `(*) : a =_A b → a =_{σA} b`. However, `(*)` preserves equality rather than inequality: if `Â` is
  empty (which can occur when `≠_A` is too coarse to admit strongly extensional maps into `𝔻2`),
  `=_{σA}` identifies `0` and `1` and `≠_{σA}` is empty, violating `(swapa_5) : 0 ≠_{σA} 1` and
  `(bool_1)`. Even when `Â` is inhabited, `(bool_1)` on `σA` requires the Boolean pair `(0_A, 1_A)`
  to be the algebra's canonical constants `(0, 1)` (as assumed in `Stone.tex:2671–2673`).
- **Formalization adjustment & counterexample**: `sigmaSetExtIneq` is defined unconditionally, while
  `sigmaSwapAlgebra` (`StoneCech.lean`) and `sigmaBooleanAlgebra` (`BooleanStone.lean`) assume
  `[Nonempty (SwapChar A)]` (resp. `[Nonempty (SetoidBoolChar A)]`, proved unconditionally for all
  separated algebras and for all nontrivial Mathlib `BooleanAlgebra`s with standard `≠`), and part
  `(iv)` uses `A.toBoolIneqSet` (`(A.zero, A.one)`). Theorems
  `erratum_empty_swapChar_sigma_degenerate` and `erratum_noncanonical_booleans_sigma_bool1_fails`
  (`BooleanStone.lean`) give finite `Bool × Bool` counterexamples for both points.

### 6. Extensionality of `≠_{σA}`, Domain Extensionality, and Strong Extensionality of `σh` (Theorem 10.1, `Stone.tex:2628–2651, 2679–2684`)

- **Source statement (`arXiv:2606.08176`)**:
  1. Lines `2646–2651` define `a ≠_{σA} b` using `b ∈ dom(𝒇)^{≠_A}` and cite Proposition
     4.4 for extensionality (`Ineq2`) with respect to `=_{σA}`. Because
     `dom(𝒇)^{≠_A}` is invariant under `=_A` rather than `=_{σA}`, the unclosed formula need not
     respect `=_{σA}` when elements outside all character domains exist.
  2. Parts `(v)`–`(vi)` factor any partial swap homomorphism `𝒉 : A ⇀ B` into a separated `B` as
     `σh : σA ⇀ B` on `{σ_A(a) | a ∈ dom(𝒉)}`. First, if `B` contains an element `e` outside all
     `𝒈 ∈ B̂` (such as `(∅, ∅) ∈ ℰ^)( (Unit)`), `h(a) = e` vacates all composites
     `𝒈 ∘ 𝒉 ∈ Â`, so `dom(𝒉)` need not be `=_{σA}`-extensional. Second, if `B` carries
     an inequality `≠_B` strictly finer than `≠_{σB}`, `σh` preserves `=_{σA}` and swap operations
     (`WeakPartSwapHom`) without necessarily being strongly extensional (`PartSwapHom`).
- **Formalization adjustment & counterexamples**:
  1. `sigmaWitnessesIneq` / `sigmaIneq` (`StoneCech.lean`) close the strong-complement disjuncts
     under `=_{σA}`, yielding an unconditional `sigmaSetExtIneq A : SetExtIneq` that coincides with
     the unclosed relation `rawSigmaIneq` on every separated `SwapAlgebraII` and every
     `SetoidBooleanAlgebra`; `exists_not_ineq2_rawSigmaIneq` (`StoneCech.lean`) proves a 9-element
     counterexample for `rawSigmaIneq`.
  2. `StoneCech.lean` proves `sigmaHomLiftWeak` for `=_{σA}`-domain-extensional maps (`IsSigmaDomExt`)
     into any separated `B` and `sigmaHomLift` (`PartSwapHom`) when `B` is also character-strong
     (`IsCharStrong`, proved unconditionally for `σA`, `ℰ^)( (X)`, and every separated
     `SetoidBooleanAlgebra`, so Section 11's `sigmaBoolHomLift` requires no extra hypotheses).
     Theorems `exists_partSwapHom_not_factors_through_sigma` (`StoneCech.lean`) and
     `erratum_sigmaHomLiftWeak_not_strExt` (`BooleanStone.lean`) provide finite counterexamples
     when `IsSigmaDomExt` or `IsCharStrong` is omitted.

### 7. Minimal-Logic Hypotheses and `(bool_2)` vs. `(bool_1)` Citations (Definition 8.1, Proposition 8.9, and Proposition 9.2)

- **Source statement (`arXiv:2606.08176`)**:
  1. In Definition 8.1, a set with a Boolean inequality omits `Ineq1` so that implications from
     `⊥_X` hold within minimal logic, whereas Proposition 8.9 invokes `ℰ^)( (X)` and `(X, ⦰_X)`
     from Sections 2–3 where `Ineq1` was used to establish strong disjointness `X )( ⦰_X`. Without
     `Ineq1`, completeness (`⊥_X → ∀ x, x ≠_X x`) does not imply `X )( ⦰_X`.
  2. In the minimal-logic proofs of Proposition 8.9(iv) and Proposition 9.2, deducing the local
     bottom `⊥` from a self-inequality (`x ≠_X x` together with `x =_X x`) uses axiom `(bool_2)`
     rather than `(bool_1)`.
- **Formalization adjustment & witness**: `BooleanInequality.lean` formalizes both the
  `SetExtIneq`-based `BoolIneqSet` (yielding `boolComplSwapAlgebraII`) and the `Ineq1`-free
  `MinBoolIneqSet` / `MinComplSet`, where `(X, ⦰_X)` as an extensional pair characterizes
  completeness and all minimal-logic parts of Proposition 8.9 hold without `False.elim` (while
  `eqIneqMinBoolIneqSet_complete_and_not_disj_oneX` witnesses that completeness alone does not
  imply `X )( ⦰_X` without `Ineq1`). Similarly, `StoneRepresentation.lean` verifies Proposition 9.2
  via `(bool_2)` without `False.elim` both over `SwapAlgebraII` (`strongEmpty_subset_stoneNeg_one_min`)
  and over `Ineq1`-free `MinSwapAlgebraII` (`MinSwapChar.one_mem_and_apply_one_eqv_zero_of_self_ineq`),
  non-vacuously witnessed on `unitMinSwapAlgebraII`.

## Source & Attribution

- **Title**: *Constructive Stone representations for separated swap and Boolean algebras*
- **Author(s)**: Daniel Misselbeck-Wessel, Iosif Petrakis
- **Copyright**: Copyright © 2026 Daniel Misselbeck-Wessel, Iosif Petrakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.08176 (`arXiv:2606.08176`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers Sections 2–11 of `arXiv:2606.08176` (`Stone.tex`)
under standard Lean axioms, with zero additional axioms or unproven hypotheses. Sections 1 and 12
consist of introductory motivation, summary tables, and open future directions (such as commutative
$C^*$-algebras and complemented topological spaces) without formal theorem statements.

Because Bishop Set Theory equips a single underlying carrier `A` simultaneously with multiple
setoid equalities and inequalities (notably `(A, =_A, ≠_A)` and its Stone–Čech reflection
`(σA, =_{σA}, ≠_{σA})` in Sections 10–11), Bishop sets (`BSet`), sets with inequality (`SetIneq`,
`SetExtIneq`), swap algebras (`SwapAlgebra`, `SwapAlgebraI`, `SwapAlgebraII`), setoid Boolean
algebras (`SetoidBooleanAlgebra`), and sets with a Boolean inequality (`MinBoolIneqSet`,
`BoolIneqSet`) are represented as bundled structures over Mathlib's `Setoid`, connected directly to
Mathlib's `Quotient`, `BooleanAlgebra`, `BoundedLatticeHom`, `Order.Ideal.IsPrime`, `ℕ`, `ℤ`, `ℚ`,
`ℝ`, `CategoryTheory.Category`, `CategoryTheory.Functor`, `CategoryTheory.Adjunction`, and
`CategoryTheory.Reflective`. Where the paper highlights proofs within minimal logic (`MIN`,
avoiding *ex falso quodlibet*), the corresponding minimal-logic arguments are additionally verified
without `False.elim` over `MinBoolIneqSet` and `MinSwapAlgebraII` (which admit non-degenerate
models with `0_X =_X 1_X` inhabited).

## Module Overview

All declarations live in `namespace Papers.arxiv_2606_08176` and are re-exported by
`Papers/arxiv_2606_08176.lean`:

| Module | Paper sections | Main contents |
|:--- |:--- |:--- |
| `ExtensionalSubsets.lean` | Sections 2–3 | `BSet`, `BMap`, `BSetEquiv`, `(Set, Fun)`, inequality/apartness conditions `Ineq1`–`Ineq6`, `SetIneq`, `SetExtIneq`, `StrExtMap`, `ExtSet`, strong/weak complements and empty subsets, `twoSet` (`𝔻2`), `ComplSet`, type-`(II)` (`⊔, ⊓, -`) and type-`(I)` (`union1, inter1`) operations, `zeroX`, `oneX`, `zeroOf`, `oneOf`, and Proposition 3.5 |
| `PartialGelfand.lean` | Sections 4–5 | `PartialMap`, `StrExtPartialMap`, Boolean partial duals `PartialBoolDual` (`𝑿^*`), `StrExtBoolDual` (`𝑿^⊛`), and `StrExtBoolBidual` (`𝑿^{⊛⊛}`), extensionality of `≠_{𝑿^*}`, `≠_{ℰ(X)}`, and `≠_{ℰ^)( (X)}`, inverse equivalence `complSetEquivStrExtBoolDual` (`ℰ^)( (X) =_{𝕍_0} 𝑿^⊛`), and `partialGelfandBMap_isEmbedding` (`X ↪ 𝑿^{⊛⊛}`) |
| `SwapAlgebras.lean` | Section 6 | `SwapAlgebra`, `SwapAlgebraI`, `SwapAlgebraII`, `complSetSwapAlgebraI`, `complSetSwapAlgebraII`, divisor swap algebra `divisorSwapAlgebraI` (`D_m`), equational laws of Propositions 6.3, 6.4, and 6.5, `SetoidBooleanAlgebra`, Mathlib `BooleanAlgebra` instance on `B.Quot`, and the Boolean algebra `T(A)` of total elements |
| `SwapCharacters.lean` | Section 7 | `IsFieldOfElems`, `WeakPartSwapHom`, `PartSwapHom`, `TotalSwapHom`, `SwapChar`, `pointedSwapChar` (Lemma 7.2), separation `SwapAlgebraII.IsSeparated`, separation of `ℰ^)( (X)` (`complSetSwapAlgebraII_isSeparated`), squarefree `D_m` separation, and the category `instCategorySwapAlgebraII` (`(SwapAlg_II, PartSwapHom)`) |
| `BooleanInequality.lean` | Section 8 | `MinBoolIneqSet` and `BoolIneqSet`, minimal-logic collapse on `ℕ` (Lemma 8.3) and semirings (Remark 8.4), completeness (`IsComplete`), subset/complemented-subset structures `extSetNatBoolIneq` and `complSetNatBoolIneq`, completeness and `⊥`/`⊤` equivalences across `ℕ`, `ℤ`, `ℚ`, `𝔽(ℕ, ℚ)`, and `ℝ`, and the swap algebra `boolComplSwapAlgebraII` of Boolean complemented subsets |
| `StoneRepresentation.lean` | Section 9 | Stone complemented-subset map `stoneComplSet` and `stoneHom`, main representation theorem `stone_representation` (`A ↪ ℰ^)( (Â)` for separated `SwapAlgebraII`), failure of type-`(I)` join preservation, and minimal-logic refinement (`strongEmpty_subset_stoneNeg_one_min`, `MinSwapChar.one_mem_and_apply_one_eqv_zero_of_self_ineq`) |
| `StoneCech.lean` | Section 10 | Character equality `sigmaEqv` (`=_{σA}`) and `=_{σA}`-extensionalized inequality `sigmaIneq` (`≠_{σA}`), Stone–Čech reflection `sigmaSwapAlgebra` (`σA`) and unit `sigmaUnitHom` (`σ_A`), universal properties `(i)`–`(vi)` for swap characters and partial swap homomorphisms, and the reflector adjunction `sigmaAdjunction : sigmaFunctor ⊣ embSwapFunctor` (`instReflectiveEmbSwapFunctor`) |
| `BooleanStone.lean` | Section 11 | Total Boolean homomorphisms `SetoidBoolHom` and characters `SetoidBoolChar`, equivalence with partial swap homomorphisms/characters on Boolean algebras, Boolean Stone representation `stone_representation_boolean` and quotient embedding `stoneQuotBoundedLatticeHom`, Boolean Stone–Čech theorem `sigmaBooleanAlgebra` and reflector `sigmaBoolAdjunction`, Mathlib `BooleanAlgebra` and `Order.Ideal.IsPrime` bridges (`ofBooleanAlgebra_isSeparated`), statement-discrepancy counterexamples, and non-vacuity benchmarks |
