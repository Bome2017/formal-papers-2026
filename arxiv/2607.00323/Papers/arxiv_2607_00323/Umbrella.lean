module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarou Jin, Yanyong Hong, "Solvability and
   nilpotency of transposed Novikov-Poisson algebras", arXiv:2607.00323,
   https://arxiv.org/abs/2607.00323. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_00323/README.md.
-/

public import Papers.arxiv_2607_00323.ChiefSeriesNilpotency
public import Papers.arxiv_2607_00323.Dialgebra
public import Papers.arxiv_2607_00323.DialgebraCharacterization
public import Papers.arxiv_2607_00323.ItoTheorem
public import Papers.arxiv_2607_00323.SolvabilityNilpotency
public import Papers.arxiv_2607_00323.TransposedNovikovPoisson

/-!
# Solvability and Nilpotency of Transposed Novikov–Poisson Algebras

Complete formalization under standard Lean axioms of Jiarou Jin and Yanyong Hong, *Solvability and
nilpotency of transposed Novikov-Poisson algebras* (`arXiv:2607.00323`,
`Jin-Hong-3-7-1-Final.tex`):

1. `Papers.arxiv_2607_00323.Dialgebra`: dialgebras `(P, ·, ∘)`, multiplication endomorphisms,
   underlying parts `AssocPart` and `NovikovPart`, subalgebras, ideals, quotients, morphisms,
   isomorphisms, chief series (`exists_chiefSeries`), and derived, lower central, right-power, and
   left-power series (Section 2 & Definition 3.14).
2. `Papers.arxiv_2607_00323.DialgebraCharacterization`: series transport along morphisms,
   reduction to underlying parts, and the four-way equivalence `dialgebra_nil_tfae` for
   finite-dimensional nilpotent dialgebras (Proposition 2.2).
3. `Papers.arxiv_2607_00323.TransposedNovikovPoisson`: transposed Novikov–Poisson algebras,
   underlying commutative associative and left Novikov algebra structures, subalgebra/quotient/
   isomorphism closure, commutator transposed Poisson bracket bridge, ideal closure of products and
   powers (Propositions 2.4–2.5), transposed right-commutativity `(x ∘ y) · z = (x ∘ z) · y`
   (Proposition 2.6), and the simplified lower central series recursion
   `A^{k+1} = A · A^k + A ∘ A^k + A^k ∘ A` (Proposition 2.7).
4. `Papers.arxiv_2607_00323.SolvabilityNilpotency`: equivalence of right nilpotency, nilpotency
   of `P²`, and solvability (Lemmas 3.1–3.2, Theorem 3.3), the 3-dimensional complex witness
   `Example34`, minimal-ideal annihilator inclusions (Lemmas 3.5 & 3.9), finite-dimensional
   nilpotency, right-nilpotency, and solvability via `P_A` and `P_N` (Theorems 3.6, 3.10, 3.12),
   and existence and coincidence of nilpotent radicals `Nil(P) = Nil_N(P)` (Corollary 3.7,
   Definition 3.8, Corollary 3.13).
5. `Papers.arxiv_2607_00323.ChiefSeriesNilpotency`: chief-factor annihilation under left or
   right nilpotency (Lemma 3.15), nilpotency of left- and right-nilpotent finite-dimensional
   transposed Novikov–Poisson algebras (Theorem 3.16), and nilpotency of finite-dimensional
   left-nilpotent transposed Novikov–Poisson algebras (Corollary 3.17).
6. `Papers.arxiv_2607_00323.ItoTheorem`: metatriviality and its three-way characterization
   (Definition 4.1, Proposition 4.2), Itô's theorem `ito_metatrivial` for sums `P = A + B` of two
   abelian subalgebras (Theorem 4.3), and the 2-dimensional non-nilpotent metatrivial witness
   `Example44`.

## Formalization Notes

See `README.md#formalization-notes` for minor index and cross-reference typos in the compiled
preprint (`Example 3.4` and `Theorem 3.10` proof citation), each resolved and verified in Lean.
-/

@[expose] public section

namespace Papers.arxiv_2607_00323

end Papers.arxiv_2607_00323
