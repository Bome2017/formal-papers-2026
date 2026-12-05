# On Epimorphisms of Hypergraphic Automata and Input Symbol Semigroups

Lean 4 (`v4.36.0`) formalization of Jasem Hamoud's *On Epimorphisms of Hypergraphic Automata and Input Symbol Semigroups* (`arXiv:2606.19394`).

## Source & Attribution

- **Title**: *On Epimorphisms of Hypergraphic Automata and Input Symbol Semigroups*
- **Author(s)**: Jasem Hamoud
- **Copyright**: Copyright © 2026 Jasem Hamoud (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.19394 (`arXiv:2606.19394`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This package formalizes all hypergraph and hypergraphic-automaton definitions from `arXiv:2606.19394` on Mathlib's `Hypergraph` and `Projectivization` infrastructure, proves the sound results and sharp repaired theorems, and provides unconditional disproofs of the literal claims in Sections 3–4 that do not hold as stated under all standing and local hypotheses:

- **Proved unconditionally as stated:** Lemma 2.1, the sound implications `(3) → (1)`, `(1) → (2)`, `(3) → (2)`, `(1) ↔ (3)` of Theorem 3.3, the `2`-hypergraph property of `PG(2, K)` and `AG(2, K)` (`2 < ENat.card K`), the Fundamental Theorems of Projective and Affine Geometry (`PΓL(3, K) ≃* Aut(PG(2, K))` and `AΓL(2, K) ≃* Aut(AG(2, K))` over any field `K`), and the state-component automorphism group theorem of Proposition 4.2.
- **Proved in repaired form:** sharp versions of Lemma 3.1 (adding surjectivity of `f × g`, or a section of `g`), Lemma 3.2 (adding edge-size dominance, or `|l₁| = p + 1`), Theorem 3.3 (exact corrected equivalence adding surjectivity of `f × g`, together with a non-circular proof of injectivity of `f` for all `p : ℕ`), Corollary 3.4 (forward direction), and Proposition 4.1 (state rigidity under the unbounded-image hypothesis `V`, together with `|E(H_Y₁)| ≤ |E(H_Y)|`).
- **Disproved unconditionally:** the literal statements of Lemma 3.1, Lemma 3.2, the `(2) → (1)` / `(2) → (3)` implications of Theorem 3.3, both directions of Corollary 3.4, Proposition 4.1 Parts 1–3, both directions of the equivalence in Proposition 4.2 and Corollary 4.3, and Proposition 4.4 (along with the intermediate claim at `main.tex:1030`).

All theorems, repaired variants, disproofs, and non-degenerate joint non-vacuity witnesses compile with zero `sorry` under standard Lean axioms.

## Refuted Key Results

Each refuted claim below is disproved directly under all standing and local hypotheses of `arXiv:2606.19394` using standard Lean axioms alone (zero conditional wrappers):

- **Lemma 3.1** (`main.tex:442-451`, `arXiv:2606.19394`): refuted by `Papers.arxiv_2606_19394.refute_lem01sufficient` (for every field `K`, taking `H_X = H_X₁ = H_Y₁ = PG(2, K)` and `H_Y` the disjoint union of its lines, where `g` is even a strong epimorphism yet `id` has no lift) and `Papers.arxiv_2606_19394.refute_lem01sufficient_all_p` (for every `p ≥ 1`).
- **Lemma 3.2** (`main.tex:618-624`, `arXiv:2606.19394`): refuted by `Papers.arxiv_2606_19394.refute_lem02weakimpliesstrong` and `Papers.arxiv_2606_19394.refute_lem02weakimpliesstrong_fields` (taking `H_X = H_X₁ = PG(2, 2)`, `H_Y₁ = PG(2, 3)`, and `H_Y = Hom(H_X, H_Y₁) × H_X`, where `f × g` is surjective yet every edge of `H_Y` has size 3 while every line of `PG(2, 3)` has size 4).
- **Theorem 3.3** (`main.tex:739-755`, `arXiv:2606.19394`, `(2) → (1)` and `(2) → (3)`): refuted under all hypotheses (including the unbounded-image set `V`) by `Papers.arxiv_2606_19394.refute_thm_main_general`.
- **Corollary 3.4** (`main.tex:855-868`, `arXiv:2606.19394`): both directions of the equivalence with strong epimorphism are refuted by `Papers.arxiv_2606_19394.refute_cor01planes_converse_pg2`, `Papers.arxiv_2606_19394.refute_cor2affine_converse`, `Papers.arxiv_2606_19394.refute_cor01planes_forward_pg2`, and `Papers.arxiv_2606_19394.refute_cor01planes_forward_ag2`.
- **Proposition 4.1** (`main.tex:895-910`, `arXiv:2606.19394`): Parts 1–2 (omitting Theorem 3.3's `V`-hypothesis) are refuted for every `p ≥ 1` by `Papers.arxiv_2606_19394.refute_prop0state0rigid_part1`; Part 3's quotient determination `H_Y₁ ≃ H_Y / g` (`main.tex:926`) is refuted even when `f = id` on `PG(2, 2)` by `Papers.arxiv_2606_19394.refute_prop0state0rigid_quotient`.
- **Proposition 4.2** (`main.tex:949-958`, `arXiv:2606.19394`, iff characterization): both directions are refuted for every finite field `K` by `Papers.arxiv_2606_19394.refute_prop1proj1planes_converse` and `Papers.arxiv_2606_19394.refute_prop1proj1planes_forward`.
- **Corollary 4.3** (`main.tex:978-985`, `arXiv:2606.19394`): both directions are refuted for every finite field `K` with `2 < Fintype.card K` by `Papers.arxiv_2606_19394.refute_cor2affine_converse` and `Papers.arxiv_2606_19394.refute_cor2affine_forward`.
- **Proposition 4.4** (`main.tex:1013-1026`, `arXiv:2606.19394`): refuted both for non-surjective state maps (`Papers.arxiv_2606_19394.refute_prop0epi1mono_non_surj_state`) and for constant output maps with `f = id` (`Papers.arxiv_2606_19394.refute_prop0epi1mono_constant_output`), together with the intermediate claim at `main.tex:1030` (`Papers.arxiv_2606_19394.refute_imageHypergraph_pDefinable`).

Downstream results not formalized (depend on refuted claims): the literal `(2) → (1)` and `(2) → (3)` implications of Theorem 3.3, the literal strong-epimorphism equivalence of Corollary 3.4, the unguarded state-rigidity and quotient-determination statements of Proposition 4.1, the literal strong-epimorphism equivalences of Proposition 4.2 and Corollary 4.3, and the universal epi-mono factorisation of Proposition 4.4 are not formalized as theorems; instead, their exact disproofs and sharp repaired statements are proved.

## Formalization Notes

During formalization of `arXiv:2606.19394`, several literal statements in Sections 3–4 were found not to hold under all standing and local hypotheses of the preprint. Each case is documented below with exact source locations, compiling disproofs, and sharp repairs where applicable.

1. **Lemma 3.1 (`main.tex:442-451`, `arXiv:2606.19394`)**:
   In the proof (`main.tex:482-485`), choosing a pointwise preimage under a weak epimorphism `g : H_Y → H_Y₁` does not in general produce a hypergraph homomorphism `ψ ∈ Hom(H_X, H_Y)` satisfying `g ∘ ψ = ψ₁ ∘ f`. Even when `g` is a *strong* epimorphism — for instance `H_X = H_X₁ = H_Y₁ = PG(2, K)` and `H_Y = edgeDisjointUnion PG(2, K)` with `g` the canonical projection — `id ∈ Hom(PG(2, K), PG(2, K))` admits no lift to `Hom(PG(2, K), H_Y)`, so neither `P_s` nor `γ = (f, P_s, g)` is surjective (`refute_lem01sufficient`, `refute_lem01sufficient_all_p`). Adding surjectivity of `f × g` (or a homomorphism section of `g`) restores both conclusions (`inducedAutomatonHom_isEpi_of_surjective_inducedHom`, `inducedAutomatonHom_isEpi_of_section`).

2. **Lemma 3.2 (`main.tex:618-624`, `arXiv:2606.19394`)**:
   At `main.tex:651-654`, the proof concludes `g(r) = l₁` from `g(r) ⊆ l₁` and `|g(r)| ≥ p + 1`, which only follows when `|l₁| = p + 1` (or when `g(r)` covers all of `l₁`). Taking `H_X = H_X₁ = PG(2, 2)` (lines of size 3), `H_Y₁ = PG(2, 3)` (a `2`-hypergraph with lines of size 4), and `H_Y = homProductHypergraph H_X H_Y₁` satisfies every hypothesis of Lemma 3.2, including surjectivity of `f × g`, while every edge of `H_Y` has size 3 so no edge maps onto any line of `PG(2, 3)` (`refute_lem02weakimpliesstrong`, `refute_lem02weakimpliesstrong_fields`). Adding edge-size dominance (`∃ e ∈ E(H_X₁), |l₁| ≤ |e|`) or `|l₁| = p + 1` makes the conclusion hold (`isStrongEpi_of_surjective_inducedHom_of_edge_dominance`, `isStrongEpi_of_surjective_inducedHom_of_card_eq_succ`).

3. **Theorem 3.3 (`main.tex:739-755`, `arXiv:2606.19394`)**:
   - The implications `(2) → (1)` and `(2) → (3)` invoke Lemma 3.1 (`main.tex:758-759`) and fail under all hypotheses of Theorem 3.3, including the unbounded-image hypothesis `V` (`refute_thm_main_general`). Adding `Function.Surjective (inducedHom f_iso g_hom)` to Condition (2) yields an exact equivalence (`main_general_corrected_tfae`).
   - In Case 3 (`main.tex:797-799`), the proof asserts that `P_s` is injective on right zeros without justification. The conclusion (`f` is injective) is nevertheless true under all hypotheses of Theorem 3.3 and is proved rigorously for every `p : ℕ` using the unbounded-image set `V` in `state_injective_of_compatible`.

4. **Corollary 3.4 (`main.tex:855-868`, `arXiv:2606.19394`)**:
   Both directions of the equivalence with strong epimorphism fail for projective and affine planes: the converse fails via `edgeDisjointUnion` (`refute_cor01planes_converse_pg2`, `refute_cor2affine_converse`), and the forward direction fails via `homProductHypergraph` on `PG(2, 2) → PG(2, 3)` and `AG(2, 3) → PG(2, 3)` (`refute_cor01planes_forward_pg2`, `refute_cor01planes_forward_ag2`). The sound forward implication (`γ.IsEpi → f` collineation and `g` weak epimorphism with `f × g` surjective) is proved in `cor01planes_sound_forward`.

5. **Proposition 4.1 (`main.tex:895-910`, `arXiv:2606.19394`)**:
   - Parts 1 and 2 omit Theorem 3.3's unbounded-image hypothesis `V`. Without `V`, for every `p ≥ 1`, projecting the disjoint-fiber hypergraph `fiberHypergraph (p + 1)` onto `singleEdgeHypergraph (p + 1)` extends to an automaton epimorphism with non-injective `f`, `|X| = (p + 1)² ≠ p + 1 = |X₁|`, and `|E(H_X)| = p + 1 ≠ 1 = |E(H_X₁)|` (`refute_prop0state0rigid_part1`). Restoring `V` yields state rigidity and `|E(H_Y₁)| ≤ |E(H_Y)|` (`state_rigidity_and_edge_card_le`, `card_edgeSet_output_le_of_surjective_inducedHom`).
   - Part 3 (`main.tex:906-909, 926`) asserts `H_Y₁ = H_Y / (ker_V(g), ker_E(g))`. Even with `f = id` on `PG(2, 2)`, the `PG(2, 2)` / `PG(2, 3)` `homProductHypergraph` epimorphism has all quotient edges of size `≤ 3` whereas every edge of `H_Y₁ = PG(2, 3)` has size 4, so `H_Y / g` is not isomorphic to `H_Y₁` (`refute_prop0state0rigid_quotient`).

6. **Proposition 4.2 (`main.tex:949-961`) & Corollary 4.3 (`main.tex:978-985`, `arXiv:2606.19394`)**:
   Both directions of the strong-epimorphism iff characterization fail for every finite field `K` (and every finite field with `|K| > 2` for `AG(2, K)`): the converse fails via `edgeDisjointUnion` (`refute_prop1proj1planes_converse`, `refute_cor2affine_converse`), and the forward direction fails via `homProductHypergraph` into `singleEdgeHypergraph (|K| + 2)` (resp. `singleEdgeHypergraph (|K| + 1)`) (`refute_prop1proj1planes_forward`, `refute_cor2affine_forward`). The concluding group-theoretic statement of Proposition 4.2 (`main.tex:959-960`) holds for every field `K`: `PΓL(3, K) ≃* Aut(PG(2, K))` (`pgammaL3EquivAut`, `stateAut_of_self_epi_pg2_iff`), and analogously `AΓL(2, K) ≃* Aut(AG(2, K))` (`agammaL2EquivAut`, `stateAut_of_self_epi_ag2_iff`).

7. **Proposition 4.4 (`main.tex:1013-1031`, `arXiv:2606.19394`)**:
   A general morphism `γ = (f, P_s, g)` in `HAtm` need not factor as `μ ∘ ε` with `ε = (f, P_s', g')` an epimorphism and `μ = (id, P_s'', h)` a monomorphism: (a) `f` need not be surjective (`refute_prop0epi1mono_non_surj_state`); and (b) even when `f = id`, taking `g = const 0` on `singleEdgeHypergraph 3` forces any intermediate vertex set `Y'` with surjective `g'` and injective `h` to be a subsingleton, whereas any effective `2`-definable hypergraph `H_Y'` has at least 3 vertices (`refute_prop0epi1mono_constant_output`). In the same example, the image hypergraph `g(H_Y)` has a singleton edge, refuting the claim at `main.tex:1030` that `g(H_Y)` has `p`-definable edges (`refute_imageHypergraph_pDefinable`).

## Statement Mapping

All declarations live in `namespace Papers.arxiv_2606_19394` and reuse Mathlib's `Hypergraph`, `Hypergraph.image`, `Projectivization`, `MulHom`, `QuotientGroup`, and `Cardinal`.

| Source item (`main.tex`) | Status | Lean declaration(s) |
| --- | --- | --- |
| Hypergraph (Definition 1, `L201-207`), Effective (Definition 2, `L209-212`) | Formalized | `Hypergraph` (Mathlib), `ofEdges`, `IsBounded`, `IsEffective` (`Defs.lean`) |
| `p`-definable edges (Definition 3, `L214-218`) | Formalized | `HasPDefinableEdges`, `hasPDefinableEdges_iff_inter_lt` (`Defs.lean`) |
| `p`-hypergraph (Definition 4, `L225-234`) | Formalized | `IsPHypergraph`, `IsPHypergraph.hasPDefinableEdges`, `IsPHypergraph.isEffective` (for `1 ≤ p`) (`Defs.lean`) |
| Weak / strong epimorphism (Definitions 5–6, `L259-272`) | Formalized | `HypergraphHom`, `HypergraphHom.IsWeakEpi`, `HypergraphHom.IsStrongEpi`, `HypergraphEnd`, `HypergraphIso`, `HypergraphAut` (`Defs.lean`) |
| Image hypergraph (Definition 7, `L276-285`) | Formalized | `imageHypergraph`, `isEffective_imageHypergraph` (`Defs.lean`) |
| Quotient hypergraph (Definition 8, `L287-308`) | Formalized | `vertexKernelSetoid`, `edgeKernelSetoid`, `quotientHypergraph` (using well-defined incidence `g y ∈ g '' l`), `quotientIsoImage`, `quotientIsoCodomain` (`Defs.lean`) |
| Plotkin / universal automaton & input semigroup (Definitions 9–10, `L311-372`) | Formalized | `PlotkinAutomaton`, `HypergraphicAutomaton`, `InputSemigroup`, `universalAutomaton`, `universalAutomaton_universal`, `AutomatonHom`, `AutomatonHom.IsEpi`, `AutomatonHom.IsStrongEpi`, `AutomatonHom.IsMono`, `inducedSemigroupMap`, `inducedAutomatonHom`, `recognisedLanguage` (`Automata.lean`) |
| Lemma 2.1 (`L398-409`) | Proved | `isRightZero_inputSemigroup_iff`, `isLeftIdentity_inputSemigroup_iff` (`Automata.lean`) |
| Lemma 3.1 (`L442-451`) | Refuted & repaired | `refute_lem01sufficient`, `refute_lem01sufficient_all_p` (`Refutations.lean`); `inducedAutomatonHom_isEpi_of_surjective_inducedHom`, `inducedAutomatonHom_isEpi_of_section` (`MainResults.lean`) |
| Lemma 3.2 (`L618-624`) | Refuted & repaired | `refute_lem02weakimpliesstrong`, `refute_lem02weakimpliesstrong_fields` (`Refutations.lean`); `isStrongEpi_of_surjective_inducedHom_of_edge_dominance`, `isStrongEpi_of_surjective_inducedHom_of_card_eq_succ` (`MainResults.lean`) |
| Theorem 3.3 (`L739-755`) | Sound directions proved; converse refuted & repaired | `state_iso_and_output_weakEpi_of_compatible_surj`, `automaton_epi_implies_iso_and_weakEpi`, `main_general_corrected_tfae` (`MainResults.lean`); `refute_thm_main_general` (`Refutations.lean`) |
| Corollary 3.4 (`L855-868`) | Forward weak-epi proved; literal strong-epi iff refuted | `cor01planes_sound_forward` (`AffinePlane.lean`); `refute_cor01planes_converse_pg2`, `refute_cor2affine_converse`, `refute_cor01planes_forward_pg2`, `refute_cor01planes_forward_ag2` (`Refutations.lean`) |
| Proposition 4.1 (`L895-910`) | Literal Parts 1–3 refuted; repaired state rigidity & edge bound proved | `refute_prop0state0rigid_part1`, `refute_prop0state0rigid_quotient` (`Refutations.lean`); `card_edgeSet_output_le_of_surjective_inducedHom`, `state_rigidity_and_edge_card_le` (`MainResults.lean`) |
| Proposition 4.2 (`L949-961`) | Group theorem proved; literal strong-epi iff refuted | `isPHypergraph_pg2Hypergraph`, `pgammaL3EquivAut`, `stateAut_of_self_epi_pg2_iff` (`ProjectivePlane.lean`); `refute_prop1proj1planes_converse`, `refute_prop1proj1planes_forward` (`Refutations.lean`) |
| Corollary 4.3 (`L978-985`) | Affine plane & `AΓL(2, K)` group theorem proved; literal strong-epi iff refuted | `isPHypergraph_ag2Hypergraph`, `agammaL2EquivAut`, `stateAut_of_self_epi_ag2_iff` (`AffinePlane.lean`); `refute_cor2affine_converse`, `refute_cor2affine_forward` (`Refutations.lean`) |
| Proposition 4.4 (`L1013-1031`) | Refuted | `refute_prop0epi1mono_non_surj_state`, `refute_prop0epi1mono_constant_output`, `refute_imageHypergraph_pDefinable` (`Refutations.lean`) |
| Joint non-vacuity witness | Proved | `nonvacuity_main_general_repaired` (`Refutations.lean`) |

## Building

```bash
lake build
```
