# On Computational Hardness of Mistake-Bounded Language Generation: A Random-Oracle Query Separation (`arXiv:2608.05029`)

Lean 4 (`v4.36.0`) formalization of Xiaoyu Li, Andi Han, Dai Shi, Jiaojiao Jiang, and Junbin Gao, *"On Computational Hardness of Mistake-Bounded Language Generation: A Random-Oracle Query Separation"* (`arXiv:2608.05029`). All definitions, intermediate reductions, and main theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On Computational Hardness of Mistake-Bounded Language Generation: A Random-Oracle Query Separation*
- **Author(s)**: Xiaoyu Li, Andi Han, Dai Shi, Jiaojiao Jiang, Junbin Gao
- **Copyright**: Copyright © 2026 Xiaoyu Li, Andi Han, Dai Shi, Jiaojiao Jiang, Junbin Gao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.05029 (`arXiv:2608.05029`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

The umbrella module [Papers/arxiv_2608_05029.lean](Papers/arxiv_2608_05029/) re-exports eight focused modules in `namespace Papers.arxiv_2608_05029`:

- [Basic.lean](Papers/arxiv_2608_05029/Basic.lean): Random-oracle domain `OracleQuery`, full infinite product measure `oracleMeasure` (`MeasureTheory.Measure.infinitePi`), self-delimiting binary encoding `encodeTaggedPoint` / `decodeTaggedPoint?`, language collection `collection` / `langOf`, feedback-free generation score `mistakesLT` / `mistakesTotal`, closure dimension `closureDim`, burn-in identities, and the worked `λ = 2` oracle window (`workedWindowOracle`).
- [Machines.lean](Papers/arxiv_2608_05029/Machines.lean): Fair coin tape `coinMeasure`, `Universal.Desc` probabilistic oracle Turing machine execution (`stepOne`, `HaltsOn`, `runHalting`), finite `ExecTree` query-bounded extraction to `Cslib.OracleComp`, interactive multi-round execution (`interactiveRunRev`, `UniformOracleGenerator`, `IsPolyQueryGenerator`), and compactness over partial oracle caches (`exists_uniform_haltTime_on_cache`).
- [InteractiveExec.lean](Papers/arxiv_2608_05029/InteractiveExec.lean): Multi-round execution tree conversion (`interactiveToOracleComp`), product-space measurability of outputs and mistake counts, and compilation (`descOfMachine` / `reindexFinPTM`) from `MultiTapePTM` into `Universal.Desc`.
- [Construction.lean](Papers/arxiv_2608_05029/Construction.lean): Property `(S1)` (unique index decoding `pointOf_unique_idx`, single-query uniform `IsOraclePPTOn` decider `s1MemberProg`, and single-query enumerator `s1EnumProg`) and Property `(S2)` (almost-sure infinite agreement event `agreementEvent` implying `closureDim (collection H) = 0`).
- [Unpredictability.lean](Papers/arxiv_2608_05029/Unpredictability.lean): Planted-oracle coupling and Property `(S3)` / Lemma `lem:s3-formal` (`s3_fresh_point_unpredictability`, `s3_fresh_point_unpredictability_plus2`, `negligible_s3_bound`).
- [Separation.lean](Papers/arxiv_2608_05029/Separation.lean): Unbounded zero-mistake strategy `zeroMistakeStrategy` (`lem:easy`), window-agnostic finite-horizon reduction and canonical polynomial hardness (`lem:hard`), exponential joint seed–oracle floor (`prop:perseed-exp`), almost-sure exponential hardness (`thm:as-exp`), and the simultaneous separation `main_separation` (`thm:main`).
- [ScheduleRobustness.lean](Papers/arxiv_2608_05029/ScheduleRobustness.lean): Precommitted index schedules `PrecommittedSchedule` and uniform schedulers `UniformScheduler` (with deterministic witness `idUniformScheduler`), random-stopping reduction (`lem:random-stopping`, `prop:precommitted-joint`), and simultaneous schedule-robust separation (`thm:schedule-robust`).
- [ExponentNecessity.lean](Papers/arxiv_2608_05029/ExponentNecessity.lean): Signature-collision Borel–Cantelli event `sigUniqueEvent`, explicit compiled deterministic polynomial-query generator `expNecGenerator`, and `no_universal_exponent` (`prop:no-universal-exponent`).

Built atop `Cslib` (`Cslib.Foundations.Data.BitString`, `Cslib.Probability.PMF`, `Cslib.Crypto.Negligible`, `Cslib.PolynomiallyBounded`), `CslibFrontier` (`CslibFrontier.Computability.Machines.Turing.MultiTape.*`, `CslibFrontier.Computability.Probabilistic.Oracle.*`), and `Mathlib` (`MeasureTheory.Measure.infinitePi`, Borel–Cantelli, Tonelli/Fubini, Markov's inequality).

## Source-to-Lean Correspondence

| Paper label | Description | Lean declaration(s) |
| :--- | :--- | :--- |
| `def:model` | Feedback-free generation game & mistake count | `CompleteDistinctEnum`, `history`, `IsValidHistory`, `revealedSet`, `mistakeIndicator`, `mistakesLT`, `mistakesTotal` (`Basic.lean`), `generatorOutputs`, `expectedMistakesLT` (`Machines.lean`) |
| `def:eff` | Uniform probabilistic oracle generator | `UniformOracleGenerator` (`Machines.lean`) |
| `def:query-cost` | Uniform polynomial per-output query bound | `IsPolyQueryGenerator`, `interactiveRoundRawQueries` (`Machines.lean`) |
| `ex:finite-burn-in` | Finite burn-in mistake identity | `finite_burn_in_mistakesLT`, `finite_burn_in_mistakesTotal` (`Basic.lean`) |
| `def:closure-dimension` | Version space, closure, closure dimension | `versionSpace`, `closure`, `HasFiniteNonemptyClosure`, `closureDim` (`Basic.lean`) |
| `def:object`, `app:oracle-space` | Tagged random-oracle space & graph collection | `OracleQuery`, `Oracle`, `oracleMeasure`, `encodeTaggedPoint`, `decodeTaggedPoint?`, `pointOf`, `langOf`, `langOf_infinite`, `collectionAt`, `collection` (`Basic.lean`) |
| `ex:oracle-window`, `app:worked-generation`, `tab:worked-generation` | Concrete `λ = 2` oracle window & transcript points | `workedWindowOracle`, `workedWindow_index3_universal`, `workedWindow_example_points` (`Basic.lean`) |
| `lem:construction` `(S1)` | Unique index, 1-query membership & enumerator | `pointOf_unique_idx`, `mem_langOf_iff_decodeTaggedPoint`, `s1MemberProg`, `isOraclePPTOn_s1MemberProg`, `s1MemberProg_spec`, `s1EnumProg`, `isOraclePPTOn_s1EnumProg`, `s1EnumProg_spec` (`Construction.lean`), `langOf_infinite` (`Basic.lean`) |
| `lem:construction` `(S2)` | Infinite closures & `Cdim = 0` almost surely | `agreementIndices`, `agreementEvent`, `oracleMeasure_agreementEvent_eq_one`, `closureDim_eq_zero_on_agreementEvent`, `oracleMeasure_closureDim_eq_zero` (`Construction.lean`) |
| `lem:construction` `(S3)`, `lem:s3-formal` | Fresh-point unpredictability under planted samples | `s3_fresh_point_unpredictability`, `s3_fresh_point_unpredictability_plus2`, `negligible_s3_bound` (`Unpredictability.lean`) |
| `lem:easy`, `alg:zero-mistake` | Almost-sure zero-mistake unbounded generator | `consistentSeeds`, `zeroMistakeStrategy`, `zero_mistakes_on_agreementEvent`, `zero_total_mistakes_on_agreementEvent`, `almost_sure_zero_mistake_unbounded` (`Separation.lean`) |
| `lem:hard` | Canonical finite-horizon computational hardness | `canonical_finite_horizon_joint_bound`, `canonical_doubled_window_joint_bound`, `hard_canonical_joint_bound` (`Separation.lean`) |
| `prop:perseed-exp` | Joint seed–oracle exponential floor | `perseed_exp_canonical_bound` (`Separation.lean`) |
| `thm:as-exp` | Almost-sure exponential hardness | `asExpEventFor`, `asExpEvent`, `oracleMeasure_asExpEventFor_eq_one`, `almost_sure_exponential_hardness` (`Separation.lean`) |
| `thm:main` | Simultaneous zero vs. exponential separation | `main_separation` (`Separation.lean`) |
| `def:precommitted-schedule` | Precommitted & uniform index schedules | `PrecommittedSchedule`, `UniformScheduler`, `idUniformScheduler`, `UniformScheduler.toPrecommittedSchedule` (`ScheduleRobustness.lean`) |
| `lem:random-stopping` | Random-stopping reduction for schedules | `random_stopping_scheduled` (`ScheduleRobustness.lean`) |
| `prop:precommitted-joint` | Finite-horizon bound for precommitted schedules | `precommitted_finite_horizon_joint_bound`, `precommitted_doubled_window_joint_bound` (`ScheduleRobustness.lean`) |
| `thm:schedule-robust` | Schedule-robust exponential separation | `schedule_robust_uniform_bound`, `schedule_robust_per_schedule_as`, `schedRobustEvent`, `oracleMeasure_schedRobustEvent_eq_one`, `simultaneous_schedule_robust_and_unbounded` (`ScheduleRobustness.lean`) |
| `prop:no-universal-exponent` | Necessity of generator-dependent exponent | `tauThreshold`, `sigUniqueEvent`, `oracleMeasure_sigUniqueEventually_eq_one`, `expNecGenerator`, `expNecGenerator_isPolyQuery`, `no_universal_exponent` (`ExponentNecessity.lean`) |

## Formalization Notes

- **Machine & oracle model.** Uniform oracle generators (`UniformOracleGenerator`) and uniform precommitted schedulers (`UniformScheduler`) are formalized over `Universal.Desc` from `CslibFrontier`'s multi-tape probabilistic Turing machine framework, with oracle queries represented by `TaggedOracleSpec` over `OracleQuery` using self-delimiting binary encoders (`encodeTaggedPoint` / `decodeTaggedPoint?`) and fair coin tapes (`coinMeasure`). The `(S1)` recognition/enumeration algorithms (`s1MemberProg`, `s1EnumProg`), the identity scheduler (`idUniformScheduler`), and the seed-recovering machine in `prop:no-universal-exponent` (`expNecGenerator`) are all explicitly compiled to `IsOraclePPTOn` / `Universal.Desc` rather than postulated abstractly.
- **Concrete non-vacuity witnesses.** The concrete `λ = 2` oracle window (`workedWindowOracle`), the identity uniform scheduler (`idUniformScheduler`), and the explicit `d > 1 / c₀` threshold generator (`expNecGenerator`) inhabit the oracle, scheduler, and deterministic polynomial-query generator types respectively.
- **Integer-valued budgets in `lem:hard`.** In `hard_canonical_joint_bound`, the polynomial mistake budget `p : ℕ → ℕ` satisfies `Cslib.PolynomiallyBounded p`, directly giving `m_p = p(λ)` and window `W_p = 2(p(λ) + 1)`, while `perseed_exp_canonical_bound` and the exponential-window theorems use `Nat.ceil (2 ^ (c * λ))` as in the source text.
- **Worked execution transcript (`app:worked-generation`).** `workedWindow_example_points` and `workedWindow_index3_universal` verify the oracle-window membership and common-point facts for the `λ = 2` window of `ex:oracle-window` (`e₁, e₂, e₃, e₄` and `⟨2, j⋆, y⋆⟩`), while `zero_mistakes_on_agreementEvent` proves zero mistakes for `zeroMistakeStrategy` at every round on `agreementEvent`.
