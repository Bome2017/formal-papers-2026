# Position Auctions with a Capacity Constraint (`arXiv:2605.12040`)

Lean 4 formalization of *Position Auctions with a Capacity Constraint* by Eleni Batziou,
Georgios Birmpas, Georgios Chionas, and Piotr Krysta (`arXiv:2605.12040`).

## Scope & Status

All proofs are verified in Lean 4 under the **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and no megatheorem axioms.

Every compiled definition, algorithm, approximation theorem, structural lemma, and appendix result
in `main.tex` is formally addressed:

- **Proved as stated (or with standard standing/tie-breaking conventions):** Definition 1,
  Definition 2, Mechanism 2 (`alg:final_mech`), Lemma 1 (`lem:rearlemma`), Proposition 1
  (`prp:bad_instance_main_result_1`), Proposition 2 (`prop:nonmon`), Mechanism 3
  (`alg:augm_greedy_fix`), Corollary 1 (`cor: re-enter`), Observation 1 (`obs:pigeon`),
  Lemma 4 (`lem:not-unassigned`), Mechanism 4 (`alg:final_mech_fix`), all approximation bounds of
  Proposition 3 (`prop:ubfix`: 12-approximation upper bound and lower bounds of 4 and 8),
  Definition 3 (`MaxGreedy`), Proposition 4 (`prp:bad_instance`), and Proposition 5 (`prop:stop`).
- **Proved with documented formulation refinements (with compiling counterexamples to the literal
  wording):** Mechanism 1 (`alg:augm_greedy`), Lemma 2 (`lem:main_apprx`), Theorem 1
  (`thm:main_approx`), and Lemma 3 (`lem:structure`). See `## Formalization Notes`.
- **Refuted key claims (disproved under all standing hypotheses):** Lemma 5 (`lem:not-worse`),
  Theorem 2 (`thm:mon`), and the universal-truthfulness clause of Proposition 3 (`prop:ubfix`).
  See `## Refuted Key Results` and `## Formalization Notes`.

## Source & Attribution

- **Title**: *Position Auctions with a Capacity Constraint*
- **Author(s)**: Eleni Batziou, Georgios Birmpas, Georgios Chionas, Piotr Krysta
- **Copyright**: Copyright © 2026 Eleni Batziou, Georgios Birmpas, Georgios Chionas, Piotr Krysta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.12040 (`arXiv:2605.12040`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

All disproofs below are proved unconditionally under the standard Lean axioms on a concrete,
all-integer, tie-free strict position auction `ceAuction` (`n = 6` agents, `k = 3` positions,
click-through rates `a = (1000, 10, 1)`, sizes `s = (1, 1, 20, 35, 26, 26)`, capacity `W = 54`,
strictly positive bids `b₁ = (3001, 45, 60, 1, 72, 69)` vs. `b₂ = update b₁ 1 66`, with all 18
densities strictly distinct in both profiles; verified by `ceAuction_strict`, with general
standing-hypothesis witnesses in `strictMatchingInstance_nonvacuous` and
`strictPositionAuction_nonvacuous`):

- **Lemma 5 (`main.tex:543-546`, `arXiv:2605.12040`)**:
  Refuted by `Papers.arxiv_2605_12040.lemma_not_worse_refuted`. Under `b₁`, agent 1 occupies
  position 2 (`a₂ = 1`) in the final allocation; when agent 1 raises her bid from `45` to `66`,
  she occupies position 2 at step 10 (`ce_run2_step10`) and is then displaced from position 2 by
  agent 5 (`ce_run2_occ`), ending up unassigned.
- **Theorem 2 (`main.tex:556-558`, `arXiv:2605.12040`)**:
  Refuted by `Papers.arxiv_2605_12040.theorem_mech3_not_monotone` (under examined-pair
  re-insertion, Reading B) and `Papers.arxiv_2605_12040.theorem_mech3_readingA_not_monotone`
  (under previously-assigned-pair re-insertion, Reading A, matching the literal phrasing of
  `main.tex:481`). In both conventions, agent 1's effective allocation drops from `1` to `0` when
  raising her bid from `45` to `66`, so Mechanism 3 is not monotone.
- **Proposition 3 — universal truthfulness (`main.tex:576-578`, `arXiv:2605.12040`)**:
  Refuted by `Papers.arxiv_2605_12040.prop_final_mech_fix_not_universally_truthful`. Because
  Mechanism 4 selects Mechanism 3 with positive probability `1/4`, any payment rule coupled with
  Mechanism 3 inside Mechanism 4 fails DSIC by Myerson's necessary monotonicity condition
  (`Cslib.GameTheory.SingleParameter.Mechanism.IsDSIC.isMonotone`), so Mechanism 4 cannot be
  universally truthful.

Downstream results not formalized (depend on refuted Lemma 5 / Theorem 2): None beyond the refuted
universal-truthfulness clause of Proposition 3 (disproved in
`Papers.arxiv_2605_12040.prop_final_mech_fix_not_universally_truthful`). All approximation
guarantees of Proposition 3 (the 12-approximation upper bound and the lower bounds of 4 and 8) do
not depend on monotonicity and are proved unconditionally in `Approximation.lean` and
`LowerBounds.lean`.

## Formalization Notes

1. **Mechanism 1 Step 2 size condition (`main.tex:319`, `arXiv:2605.12040`)**:
   In `main.tex:319`, Step 2 of Mechanism 1 (`alg:augm_greedy`) requires both `v_{ij} > v_{i'j}`
   and `s_i ≥ s_{i'}` to replace the current occupant `i'` of position `j`. Retaining `s_i ≥ s_{i'}`
   prevents a higher-value, smaller-size agent from displacing a lower-value, larger-size blocker
   already occupying a position. This invalidates the value-dominance step used in Lemma 2
   (`lem:main_apprx`) and Theorem 1 (`thm:main_approx`): for the parameterized strictly positive
   family `literalMech1Gadget m`, we prove `literal_mech1_refutes_lemma2` (at `m = 5`),
   `literal_mech1_refutes_theorem1` (at `m = 8`), and `literal_mech1_unbounded_ratio` (showing the
   approximation ratio of Mechanism 2 with literal Mechanism 1 grows without bound). Removing the
   extraneous `s_i ≥ s_{i'}` clause (matching the paper's own analysis and Mechanism 3's
   replacement condition) restores Lemma 2 (`lemma_main_approx`) and the 6-approximation upper
   bound of Theorem 1 (`theorem_main_approx_upper`). The lower bounds in Proposition 1
   (`prop_bad_instance_mech1`), Theorem 1 (`theorem_main_approx_lower`), and Proposition 2
   (`prop_mech1_not_monotone`) are proved for *both* literal and repaired Mechanism 1.
2. **Lemma 3 threshold on empty-queue termination (`main.tex:506-511`, `arXiv:2605.12040`)**:
   The statement of Lemma 3 (`lem:structure`) characterizes the final allocation via the set of
   pairs with density at least `d_{xy}`, where `(x, y)` is described as "the last pair to be
   examined in the density list." When Mechanism 3 terminates due to capacity overflow, the
   stopping pair is indeed the minimum-density frontier threshold. When Mechanism 3 terminates
   because the active list becomes empty, however, a displacement cascade can cause the
   chronologically last popped pair to have strictly higher density than an earlier examined pair,
   so filtering by `d_{ij} ≥ d_{lastPopped}` omits eligible pairs. This is witnessed by
   `lemma_structure_literal_last_counterexample` (`n = 2`, `k = 2`, `a = (7, 5)`, `s = (1, 5)`,
   `W = 11`, `b = (6, 15)`). Using the examined-frontier characterization (`S = {p | pairLt p stop}`
   on capacity overflow and `S = Finset.univ` on empty-queue termination), Lemma 3 holds without
   exception and is proved in `lemma_structure` and `lemma_structure_argmax`.
3. **Mechanism 3 non-monotonicity and re-insertion conventions (`main.tex:481,543-558,576-578`,
   `arXiv:2605.12040`)**:
   In the proof of Lemma 5 (`main.tex:550`), the second case compares the weight of the partial
   allocation under `(v'_i, v_{-i})` against that under `(v_i, v_{-i})` at the density threshold
   `d_{xy}` where the run under `b` halts. However, raising `i`'s bid can move `(i, j')` earlier
   and allow `i` to occupy a higher position while a *lighter* set of remaining agents fills the
   other slots, giving the run under `b'` strictly more remaining capacity at `d_{xy}` so that it
   continues past `d_{xy}` and later lets a higher-bid agent displace `i` from position `j`. On
   `ceAuction` (`n = 6, k = 3`), raising agent 1's bid from `45` to `66` lets agent 1 enter
   position 1 early, delaying agent 2 and enabling agent 4 (weight `26`, lighter than agent 3's
   weight `35` in the original run) to fit; this gives extra remaining capacity so that the run
   proceeds past the original stopping pair and agent 5 ultimately displaces agent 1 from
   position 2. The counterexample is tie-free (all 18 densities are distinct in both profiles,
   verified in `ceAuction_strict`), refuting Lemma 5 (`lemma_not_worse_refuted`), Theorem 2 under
   both re-insertion interpretations of `main.tex:481` — excluding all previously examined pairs
   (`theorem_mech3_not_monotone`) and excluding only previously assigned pairs
   (`theorem_mech3_readingA_not_monotone`) — and the universal-truthfulness clause of Proposition 3
   (`prop_final_mech_fix_not_universally_truthful`).
4. **Proposition 4 asymptotic constant (`main.tex:687-705`, `arXiv:2605.12040`)**:
   In Appendix A (`prp:bad_instance`), the paper constructs a `k = 2ℓ` position-auction family
   with CTRs `(2ℓ, ..., ℓ+1)` on the first `ℓ` positions where `MaxGreedy` obtains welfare
   `(1 + ε) · 2ℓ` while `OPT = ∑_{j=0}^{ℓ-1} (2ℓ - j) = ℓ(3ℓ+1)/2`, giving ratio
   `(3ℓ+1)/(4(1+ε)) ≈ (3/8)k`, i.e., `Ω(k)` rather than `k - o(k)`. We formalize both the
   paper's exact `k = 2ℓ` construction (`prop_max_greedy_lower_paper`, proving ratio
   `(3ℓ + 1) / (4(1 + 1/(10ℓ²)))`) and a sharpened `k`-position family
   (`prop_max_greedy_lower_sharp`, proving ratio `> k - η` for every `k ≥ 2` and `η > 0`),
   matching the upper bound `prop_max_greedy_approx_upper` (factor `k`) up to `1 + o(1)`.
5. **Appendix B Proposition 5 prose slip (`main.tex:762`, `arXiv:2605.12040`)**:
   The proof sketch on `main.tex:762` writes "agent 4 will replace agent 3" where agent 4 is
   examined for position 1 (`v_4 = 18 > 16 = v_3`) with remaining capacity
   `w = 10 - s_3 - s_1 = 4 < 6 = s_4`, which actually shows that agent 4 does *not* fit and
   therefore does *not* replace agent 3. While `prop_no_stop_not_monotone` formally proves the
   Appendix B no-stop counterexample on the exact `main.tex:758` instance (`prop5Auction`), the
   general literal claim of Proposition 5 ("The stopping rule of Mechanism 3 prevents
   non-monotone instances") is refuted by `theorem_mech3_not_monotone`.

## Structure & Main Results

### Upstream `Cslib` Declarations Reused

In `Defs.lean` and `PositionAuctionsRefutation.lean`, mechanism-design notions reuse canonical
upstream definitions from `Cslib`:

- `Cslib.GameTheory.SingleParameter.Mechanism`
- `Cslib.GameTheory.SingleParameter.IsMonotone`
- `Cslib.GameTheory.SingleParameter.Mechanism.IsDSIC`
- `Cslib.GameTheory.SingleParameter.Mechanism.IsDSIC.isMonotone`
- `Cslib.GameTheory.SingleParameter.Mechanism.IsIR`
- `Cslib.GameTheory.SingleParameter.Mechanism.isDSIC_iff_isDSICOn_toMechanism`
- `Cslib.GameTheory.SingleParameter.myerson`, `Cslib.GameTheory.SingleParameter.myerson_isDSIC`,
  `Cslib.GameTheory.SingleParameter.myerson_isIR`
- `Cslib.GameTheory.RandomizedMechanism`, `Cslib.GameTheory.RandomizedMechanism.IsUniversallyDSICOn`

### Module & Item Map (`main.tex`)

| Paper Item (`main.tex`) | Module | Lean Declaration(s) | Status |
| :--- | :--- | :--- | :--- |
| Matching & Position Auction models (`main.tex:246-291`) | `Defs.lean` | `MatchingInstance`, `PositionAuction`, `Allocation`, `IsMatching`, `IsFeasible`, `IsTruthfulMechanism`, `IsMonotoneRule`, `IsUniversallyTruthfulMechanism`, `monotone_admits_truthful_ir_mechanism` | Faithful |
| Def. 1 & Def. 2 (`G(v_max)`, `main.tex:294-303`) | `Defs.lean` | `gVMax`, `gVMax_isFeasible`, `welfare_gVMax` | Faithful |
| Mechanism 1 (`alg:augm_greedy`, `main.tex:306-324`) | `AugmGreedy.lean`, `LiteralMech1Disproof.lean` | `augmGreedyLiteral`, `augmGreedy`, `literal_mech1_unbounded_ratio` | Repaired (see Note 1) |
| Mechanism 2 (`alg:final_mech`, `main.tex:346-350`) | `AugmGreedy.lean` | `expectedWelfareFinalMech`, `expectedWelfareFinalMechLiteral` | Faithful |
| Lemma 1 (`lem:rearlemma`, `main.tex:362-364`) | `Approximation.lean` | `rearrangement_inequality`, `rearrangement_inequality_le` | Faithful |
| Lemma 2 (`lem:main_apprx`, `main.tex:388-390`) | `Approximation.lean`, `LiteralMech1Disproof.lean` | `lemma_main_approx`, `unified_approx_of_usedCap_le`, `literal_mech1_refutes_lemma2` | Repaired (see Note 1) |
| Theorem 1 (`thm:main_approx`, `main.tex:412-414`) | `Approximation.lean`, `LowerBounds.lean`, `LiteralMech1Disproof.lean` | `theorem_main_approx_upper`, `theorem_main_approx_lower`, `literal_mech1_refutes_theorem1` | Repaired (see Note 1) |
| Proposition 1 (`prp:bad_instance_main_result_1`, `main.tex:428-430`) | `LowerBounds.lean` | `prop_bad_instance_mech1` | Faithful |
| Proposition 2 (`prop:nonmon`, `main.tex:454-456`) | `PositionAuctionsRefutation.lean` | `prop_mech1_not_monotone`, `prop_final_mech_not_universally_truthful` | Faithful |
| Mechanism 3 (`alg:augm_greedy_fix`, `main.tex:469-487`) | `AugmGreedy.lean` | `augmGreedyFix`, `augmGreedyFixReadingA` | Faithful |
| Corollary 1 (`cor: re-enter`, `main.tex:494-499`) | `PositionAuctions.lean` | `corollary_reenter` | Faithful |
| Lemma 3 (`lem:structure`, `main.tex:506-509`) | `PositionAuctions.lean`, `PositionAuctionsRefutation.lean` | `canonMatch`, `lemma_structure`, `lemma_structure_argmax`, `lemma_structure_literal_last_counterexample` | Repaired (see Note 2) |
| Lemma 4 (`lem:not-unassigned`, `main.tex:525-529`) | `PositionAuctionsLemma4.lean` | `lemma_not_unassigned` | Faithful |
| Observation 1 (`obs:pigeon`, `main.tex:534-536`) | `PositionAuctions.lean` | `canonMatch_pigeonhole`, `observation_pigeon` | Faithful |
| Lemma 5 (`lem:not-worse`, `main.tex:543-546`) | `PositionAuctionsRefutation.lean` | `lemma_not_worse_refuted` | Refuted |
| Theorem 2 (`thm:mon`, `main.tex:556-558`) | `PositionAuctionsRefutation.lean` | `theorem_mech3_not_monotone`, `theorem_mech3_readingA_not_monotone` | Refuted |
| Mechanism 4 (`alg:final_mech_fix`, `main.tex:562-566`) | `Defs.lean`, `AugmGreedy.lean` | `expectedWelfareFinalMechFix`, `twoBranchRandomized` | Faithful |
| Proposition 3 (`prop:ubfix`, `main.tex:576-578`) | `Approximation.lean`, `LowerBounds.lean`, `PositionAuctionsRefutation.lean` | `prop_ubfix_approx_upper`, `prop_ubfix_lower_position_auction`, `prop_ubfix_lower_general`, `prop_final_mech_fix_not_universally_truthful` | Approx. faithful; universal truthfulness refuted |
| Def. 3 (`MaxGreedy`, `main.tex:672-674`) | `Appendices.lean` | `greedyByDensity`, `greedyByValue`, `maxGreedy`, `maxGreedy_isFeasible` | Faithful |
| Proposition 4 (`prp:bad_instance`, `main.tex:682-705`) | `Appendices.lean` | `prop_max_greedy_approx_upper`, `prop_max_greedy_lower_paper`, `prop_max_greedy_lower_sharp` | Faithful |
| Proposition 5 (`prop:stop`, `main.tex:754-763`) | `Appendices.lean` | `augmGreedyFixNoStop`, `prop_no_stop_not_monotone` | Faithful |
