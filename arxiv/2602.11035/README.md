# Towards Term-based Verification of Diagrammatic Equivalence (`arXiv:2602.11035`)

This directory contains a complete Lean 4 formalization of *Towards Term-based Verification of Diagrammatic Equivalence* by Julie Cailler, Noé Delorme, Simon Perdrix, and Sophie Tourret (`arXiv:2602.11035v1`). Every compiled definition, lemma, proposition, theorem, and example in the source paper is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with two minor source adjustments documented in [Formalization Notes](#formalization-notes) alongside compiling counterexamples and repaired definitions.

## Source & Attribution

- **Title**: *Towards Term-based Verification of Diagrammatic Equivalence*
- **Author(s)**: Julie Cailler, Noé Delorme, Simon Perdrix, Sophie Tourret
- **Copyright**: Copyright © 2026 Julie Cailler, Noé Delorme, Simon Perdrix, Sophie Tourret (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.11035 (`arXiv:2602.11035v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2602_11035` and are re-exported by the umbrella module `Papers/arxiv_2602_11035.lean`.

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2602_11035/Syntax.lean` | Section 2 | Signatures, `StateEffectFree`, well-formed terms `⟨Σ⟩`, single-hole contexts `K[·]`, PRO equations `(1)–(6)`, symmetry signature `Σ₀`, and PROP equations `E₀` (`(7)–(10)`). |
| `Papers/arxiv_2602_11035/NormalForm.lean` | Section 3.1 | Normal forms `⟨Σ⟩^nf` (Def. 1), normalizing map `NF` (Def. 2), and idempotence `NF(t) = t` on normal forms (Lemma 1). |
| `Papers/arxiv_2602_11035/Preprocessing.lean` | Section 3.1 | Preprocessed fragment `⟨Σ⟩^pp`, preprocessing map `preprocess`, `⟨Σ⟩^nf ⊂ ⟨Σ⟩^pp`, and Example 1. |
| `Papers/arxiv_2602_11035/ProRewriting.lean` | Section 3.2 | Rewrite system `R` (`(R1)–(R11)`), soundness (Prop. 1), termination via `(β, δ_D)` (Prop. 2), invariance of `NF` (Lemma 2), normal-form characterization (Lemma 3), confluence (Prop. 3), and Theorem 1. |
| `Papers/arxiv_2602_11035/PermCanonical.lean` | Section 4.1 | Permutation interpretation `⟦·⟧` (Def. 3, repaired), toboggans `τ_d` and canonical forms `⟨Σ₀⟩^cf` (Def. 4), canonizing map `CF` (Def. 5), `CF(⟦t⟧) = t` on canonical forms (Lemma 4), Example 2, and counterexamples for the verbatim `⟦σ_{n,m}⟧` formula. |
| `Papers/arxiv_2602_11035/PermRules.lean` | Section 4.2 | Rewrite system `R₀` (`(R1)–(R9), (R12)–(R22)`, with repaired `(R22)`), soundness in `PRO_{Σ₀, E₀}` (Prop. 4), and non-termination counterexamples for verbatim `(R22)`. |
| `Papers/arxiv_2602_11035/PermRewriting.lean` | Section 4.2 | Termination of `R₀` via `(α, β, γ, δ_2)` (Prop. 5), invariance of `⟦·⟧` (Lemma 5), canonical-form characterization (Lemma 6), confluence (Prop. 6), Theorem 2, and full soundness/completeness of `PRO_{Σ₀, E₀}`. |

Upstream libraries reused directly include `Cslib.Foundations.Relation.{Defs,Termination,Confluence}` (`Relation.Terminating`, `Relation.Confluent`, `Relation.Normal`, `Relation.Join`, `Relation.Terminating.to_normalizing`), `Mathlib.Logic.Relation` (`Relation.ReflTransGen`, `Relation.EqvGen`), `Mathlib.GroupTheory.Perm.Fin` (`Equiv.Perm (Fin n)`), and `Mathlib.Order.Prod.Lex.Basic` (`Prod.Lex`).

## Formalized Results

| Paper item (`arXiv:2602.11035v1`) | Lean declaration (`Papers.arxiv_2602_11035.*`) |
| :--- | :--- |
| Section 2 (`main.tex:148-317`): PRO/PROP syntax, contexts, equations `(1)–(10)` | `Signature`, `Signature.StateEffectFree`, `Term`, `Context`, `ProEq`, `FreeProEq`, `symSignature`, `PropEq0`, `PermProEq`, `FreePropEq` |
| Definition 1 (`main.tex:339-341`): Normal forms `⟨Σ⟩^nf` | `Term.IsNormalForm`, `RawTerm.IsNormalForm`, `RawTerm.IsNFLayers` |
| Example 1 (`main.tex:343-349`): Six-layer normal form in `{A : 1 → 1, B : 2 → 2}` | `Example1Gen`, `example1Sig`, `example1Sig_stateEffectFree`, `example1_nf` |
| Definition 2 (`main.tex:351-379`): Normalizing map `NF` | `nf`, `nfSeq`, `nfPar`, `nf_isNormalForm` |
| Lemma 1 (`main.tex:381-385`): `t ∈ ⟨Σ⟩^nf → NF(t) = t` | `nf_of_isNormalForm` |
| Preprocessing `⟨Σ⟩^pp` (`main.tex:387-395`) | `Term.IsPreprocessed`, `PreprocessedTerm`, `preprocess`, `preprocess_isPreprocessed`, `freeProEq_preprocess` |
| Figure 2 (`main.tex:406-496`): Rewrite system `R` (`(R1)–(R11)`) | `CommonRootRule`, `ProRootRule`, `CtxStep`, `ProStep`, `ProStepPP` |
| Proposition 1 (`main.tex:399-404`): Soundness of `R` | `pro_soundness` |
| Proposition 2 (`main.tex:500-513`): Termination of `R` | `pro_terminating`, `pro_terminating_pp` |
| Lemma 2 (`main.tex:526-532`): `t₁ →*_R t₂ → NF(t₁) = NF(t₂)` | `nf_preserved` |
| Lemma 3 (`main.tex:589-598`): `R`-normal terms in `⟨Σ⟩^pp` lie in `⟨Σ⟩^nf` | `isNormalForm_of_proNormal` |
| Proposition 3 (`main.tex:600-607`): Confluence of `R` in `⟨Σ⟩^pp` | `pro_confluent`, `pro_confluent_of_isPreprocessed` |
| Theorem 1 (`main.tex:609-619`): `NF(t₁) = NF(t₂) → t₁ ↔*_R t₂` in `⟨Σ⟩^pp` | `pro_eqv_of_nf_eq`, `pro_join_of_nf_eq` |
| Definition 3 (`main.tex:638-646`): Permutation interpretation `⟦·⟧` (repaired) | `PermObj`, `interpPerm`, `interp`, `permDirectSum`, `permSwap` |
| Definition 4 (`main.tex:658-660`): Canonical forms `⟨Σ₀⟩^cf` | `toboggan`, `tobogganLayer`, `Term.IsCanonicalForm`, `RawTerm.IsCanonicalForm`, `RawTerm.IsCFLayers` |
| Example 2 (`main.tex:662-667`): 5-wire permutation equivalent to `C⃗^{[0,1,2,3]}_{[2,0,1,0]}([3,4,2,2])` | `example2_cf` |
| Definition 5 (`main.tex:669-683`): Canonizing map `CF` | `cf`, `cfRep`, `cf_isCanonicalForm` |
| Lemma 4 (`main.tex:685-699`): `t ∈ ⟨Σ₀⟩^cf → CF(⟦t⟧) = t` | `cf_interp_of_isCanonicalForm` |
| Figure 4 (`main.tex:711-825`): Rewrite system `R₀` (`(R1)–(R9), (R12)–(R22)`, repaired) | `PermRootRule`, `PermStep`, `PermStepPP` |
| Proposition 4 (`main.tex:704-709`): Soundness of `R₀` | `perm_soundness`, `perm_soundness_eqv` |
| Proposition 5 (`main.tex:841-846`): Termination of `R₀` | `perm_terminating`, `perm_terminating_pp` |
| Lemma 5 (`main.tex:848-853`): `t₁ →*_{R₀} t₂ → ⟦t₁⟧ = ⟦t₂⟧` | `interp_preserved` |
| Lemma 6 (`main.tex:855-860`): `R₀`-normal terms in `⟨Σ₀⟩^pp` lie in `⟨Σ₀⟩^cf` | `isCanonicalForm_of_permNormal` |
| Proposition 6 (`main.tex:862-867`): Confluence of `R₀` in `⟨Σ₀⟩^pp` | `perm_confluent`, `perm_confluent_of_isPreprocessed` |
| Theorem 2 (`main.tex:871-876`): `⟦t₁⟧ = ⟦t₂⟧ → t₁ ↔*_{R₀} t₂` in `⟨Σ₀⟩^pp` | `perm_eqv_of_interp_eq`, `perm_join_of_interp_eq` |
| Section 4 synthesis (`main.tex:623-626, 869-876`): Soundness & completeness of `PRO_{Σ₀, E₀}` | `interp_eq_of_permProEq`, `permProEq_of_interp_eq`, `permProEq_iff_interp_eq` |

## Formalization Notes

Two localized typographical discrepancies in `arXiv:2602.11035v1` (`main.tex`) were identified during formalization, verified with compiling counterexamples under standard Lean axioms, and repaired so that every downstream theorem holds unconditionally as intended:

1. **Generator interpretation `⟦σ_{n,m}⟧` in Definition 3 (`main.tex:642`, `arXiv:2602.11035v1`).**
   The source text writes `⟦σ_{n,m}⟧ := (n+1, …, n+m, 1, …, n)` alongside the composition convention `⟦u ; v⟧ = ⟦v⟧ ∘ ⟦u⟧` (`main.tex:643`), which sends input wire `i` of `u` to output wire `⟦u⟧(i)`. Under that convention, `σ_{n,m}` crosses the top `n` wires below the bottom `m` wires, so its permutation in one-line notation is `(m+1, …, m+n, 1, …, m)` (the inverse of `(n+1, …, n+m, 1, …, n)` when `n ≠ m`). Keeping the verbatim formula `literalInterp` (`Papers.arxiv_2602_11035.literalInterp`) violates four statements of the paper, each disproved under standard Lean axioms in `Papers/arxiv_2602_11035/PermCanonical.lean`:
   - Naturality (equation `(9)`, `main.tex:280`): `Papers.arxiv_2602_11035.literalInterp_not_naturality` (witnessed on `t = σ_{1,1}`, `k = 1`, and `σ_{2,1}`);
   - Toboggan action (`main.tex:648`, where `τ_3 = σ_{2,1}` is described as `(2, 3, 1)`): `Papers.arxiv_2602_11035.literalInterp_toboggan3_ne`;
   - Lemma 4 (`main.tex:685`): `Papers.arxiv_2602_11035.literalInterp_cf_counterexample` (witnessed on `L^0_0(τ_3) ∈ ⟨Σ₀⟩^cf`);
   - Lemma 5 (`main.tex:848`) on rule `(R14)`: `Papers.arxiv_2602_11035.literalInterp_r14_counterexample` (witnessed on `σ_{1,2}`).

   In `Papers.arxiv_2602_11035.interp` (`PermCanonical.lean`), `⟦σ_{n,m}⟧` is defined via `permSwap n m` as `(m+1, …, m+n, 1, …, m)`, restoring consistency with equation `(9)`, `τ_d`, Example 2, Lemma 4, Proposition 4, Lemma 5, and Theorem 2.

2. **Right-hand side of rule `(R22)` in Figure 4 (`main.tex:816`, `arXiv:2602.11035v1`).**
   The source text prints `(R22)` as
   `L^{k₁}_{ℓ₁}(τ_{d₁}) ; (L^{k₂}_{ℓ₂}(τ_{d₂}) ; t) → L^{k₁}_{ℓ₁}(τ_{d₁}) ; (L^{k₂}_{ℓ₂}(τ_{d₂}) ; t)`
   with identical left- and right-hand sides instead of swapping the two commuting layers as in `(R21)` (`main.tex:805`), the remark at `main.tex:830`, the termination table at `main.tex:582`, and the proof of Lemma 6 (`main.tex:859`). Keeping the verbatim rule creates an immediate self-loop on preprocessed terms satisfying all side conditions (`d₁ = d₂ = 2`, `k₁ = 2`, `k₂ = 0`), refuting termination (Proposition 5) both on `⟨Σ₀⟩` and on `⟨Σ₀⟩^pp`:
   - `Papers.arxiv_2602_11035.not_terminating_literalPermStep` (`PermRules.lean`);
   - `Papers.arxiv_2602_11035.not_terminating_literalPermStepPP` (`PermRules.lean`).

   In `Papers.arxiv_2602_11035.PermRootRule.layer_com_ctx` (`PermRules.lean`), the right-hand side swaps the two layers to `L^{k₂}_{ℓ₂}(τ_{d₂}) ; (L^{k₁}_{ℓ₁}(τ_{d₁}) ; t)`, restoring Proposition 4, Proposition 5, Lemma 5, Lemma 6, Proposition 6, and Theorem 2.
