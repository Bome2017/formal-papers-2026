module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merve Karakas, Osama Hanna, Lin F. Yang,
   Christina Fragouli, "Best-Arm Identification with Noisy Actuation", arXiv:2604.02255 (v1),
   https://arxiv.org/abs/2604.02255. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02255.ChannelZeroError
public import Papers.arxiv_2604_02255.BanditChannel
public import Papers.arxiv_2604_02255.BaselineConditioning
public import Papers.arxiv_2604_02255.MeasurableTraces
public import Papers.arxiv_2604_02255.SingleShotMixing
public import Papers.arxiv_2604_02255.NonIdentifiability
public import Papers.arxiv_2604_02255.BlockUpdateWrapper
public import Papers.arxiv_2604_02255.ParityCalendarWrapper
public import Papers.arxiv_2604_02255.PacketizedSE
public import Papers.arxiv_2604_02255.PacketizedSECoupling
public import Papers.arxiv_2604_02255.PacketizedSEBounds
public import Papers.arxiv_2604_02255.PacketizedSEMain

/-!
# Best-Arm Identification with Noisy Actuation (`arXiv:2604.02255v1`)

Complete, `sorry`-free Lean 4 formalization of Merve Karakas, Osama Hanna, Lin F. Yang, and
Christina Fragouli, *"Best-Arm Identification with Noisy Actuation"* (`arXiv:2604.02255v1`,
`isit2026/isit_version.tex`), proved entirely under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module overview

- `Papers.arxiv_2604_02255.ChannelZeroError`: zero-error coding over discrete memoryless
  channels, confusability graphs, Shannon zero-error capacity, typewriter channels, $C_5$ slope
  code, $C_6$ parity schedule, overlapping independent sets, and base-$q$ packet digitization.
- `Papers.arxiv_2604_02255.BanditChannel`: clean stochastic bandit model, noisy-actuation
  channel model, `CleanBAIAlgorithm`, `ActuationProtocol`, `IsDeltaCorrectClean`, and
  `IsDeltaCorrectActuation`.
- `Papers.arxiv_2604_02255.BaselineConditioning`: linear unmixing baseline
  (`Theorem \ref{thm:unmixing}`) and singular-value conditioning of cyclic typewriter transition
  matrices (`Proposition \ref{prop:typewriter-cond}`).
- `Papers.arxiv_2604_02255.MeasurableTraces`: measurability predicates and trace/estimator
  measurability theorems for clean algorithms and noisy-actuation protocols.
- `Papers.arxiv_2604_02255.SingleShotMixing`: single-shot protocols inducing effective mixed
  reward distributions `W(a, ·) P` (`Equation \eqref{eq:mixed-reward-dist}`).
- `Papers.arxiv_2604_02255.NonIdentifiability`: non-identifiability impossibility for
  un-decoded single-shot protocols (`Lemma \ref{lem:baseline-nonident}`), boundary sharpness at
  `δ = 1/2`, and effective pure channels induced by zero-error block codes.
- `Papers.arxiv_2604_02255.BlockUpdateWrapper`: zero-error block update wrapper
  (`Proposition \ref{prop:update-wrapper}`).
- `Papers.arxiv_2604_02255.ParityCalendarWrapper`: parity calendar wrapper on $C_6$ at
  `ε = 1/2` (`Proposition \ref{prop:C6-wrapper}`).
- `Papers.arxiv_2604_02255.PacketizedSE`: Packetized Successive Elimination (`Algorithm 1`),
  elimination soundness, and anytime sub-Gaussian concentration (`Lemma \ref{lem:anytime-conc}`).
- `Papers.arxiv_2604_02255.PacketizedSECoupling`: counted-sample distribution coupling
  (`Lemma \ref{lem:counted-coupling}`) and pathwise replay coupling (`Appendix C`).
- `Papers.arxiv_2604_02255.PacketizedSEBounds`: adaptive predictable sub-Gaussian MGF bound
  and phase-level concentration (`Appendix C`, Step 2).
- `Papers.arxiv_2604_02255.PacketizedSEMain`: `δ`-correctness and sample-complexity
  guarantees for Packetized Successive Elimination (`Theorem \ref{thm:PSE}`) and explicit
  typewriter $C_5$/$C_6$ overheads (`Corollary \ref{cor:PSE-C5C6}`).
-/

@[expose] public section

namespace Papers.arxiv_2604_02255

end Papers.arxiv_2604_02255
