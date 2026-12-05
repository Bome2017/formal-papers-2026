module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Kazemi, Mert Ozates, "Exact Joint
   MAP Decoding for Unknown Load and Message Counts in Orthogonal Unsourced Random Access",
   arXiv:2610.20389 (v1), https://arxiv.org/abs/2610.20389v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Probability.CentralLimitTheorem.MultinomialLocal
public import PaperLib.Probability.Decision.GaussianThreshold
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Papers.arxiv_2610_20389.Model
public import TauCeti.Probability.Distributions.Multinomial.Marginal

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Multinomial.Moments

/-!
# Comparison Receivers, Evaluation Metrics, Held-Out Soft-Pilot, and Mismatch Bounds

This module formalizes Section V (*Numerical Evidence*, lines 137–289) of Mohammad Kazemi and
Mert Ozates, *Exact Joint MAP Decoding for Unknown Load and Message Counts in Orthogonal Unsourced
Random Access*, `arXiv:2610.20389v1`, under standard Lean axioms.

## Mathematical overview

1. **Section V.A — Marginal Bin Prior, Comparison Receivers, Metrics & Collision Expectations**:
   - `marginalBinPMF`: per-bin marginal prior PMF
     `Pr[N_m = r] = ∑_{q = r}^{Kmax} π_q * C(q, r) * p_m^r * (1 - p_m)^(q - r)`, proved equal to
     `(loadCountPrior π p).real {qn | qn.2 m = r}` via
     `TauCeti.Probability.map_eval_multinomialMeasure`.
   - Comparison receivers from Table I: per-bin `marginalBinMAP`, `rawCountEstimate`,
     prior-support snapping `supportCountEstimate` (breaking ties by larger `π_q` then smaller `q`),
     calibrated `bayesCountEstimate`, `knownLoadMAP` (prefix of `Optimization.greedyPrefixChain`,
     with fixed-load optimality `knownLoadMAP_optimal` under `σ ≠ 0` and `∀ m, 0 < p.weights m`),
     and the two-stage decoders `rawCountTwoStage`, `supportCountTwoStage`, `bayesCountTwoStage`,
     `oracleLoadMAP`, and `sumOnlyTwoStage`. (Note: at degenerate `σ = 0`, Gaussian densities vanish
     and `Exists.choose`-based `marginalBinMAP`/`sumOnlyLoadMAP` fall back on arbitrary witnesses.)
   - Error metrics: unnormalized half-$\ell_1$ error `halfL1Error` (`H`), normalized count error
     `normalizedCountError` (`C`), total-variation empirical-type error `typeTVError` (`D`, proved
     equal to `C` whenever `totalLoad n = totalLoad nhat`), collided-bin multiplicity error
     `collidedBinError` (`C_{≥ 2}`, conditioned on `∃ m, 2 ≤ n m`), and exact collided-bin recovery
     `IsExactCollidedRecovery`.
   - Expected colliding user pairs `expectedCollidingPairs K p = C(K, 2) * ∑ m, p_m^2`, proved
     equal to `∫ n, ∑ m, C(n m, 2) ∂multinomialMeasure K p` and evaluated explicitly at `K = 30`,
     `M = 1024` for `TauCeti.Probability.uniformSimplex (Fin 1024)` (`435 / 1024 ≈ 0.425`) and
     `hotspotSimplex1024` (`145 / 21 ≈ 6.90`).

2. **Section V.C — Held-Out Soft-Pilot Audit (`eq:pilot`)**:
   - `softPilotObservationKernel`, `softPilotJointMeasure`, and `softPilotUnnormPosterior`:
     joint data-pilot Gaussian channel `Y = a √(1 - η) N + Z`, `U = a √η K + Z_p` (`\ref{eq:pilot}`)
     and exact posterior proportionality to `exp (-softPilotObjective)`.
   - `softPilotObjective`: penalized negative log-posterior
     `negLogPosterior (a * √(1 - η)) σ π p y n + (u - a * √η * totalLoad n)^2 / (2 * σ^2)`.
   - Exact equivalence to joint MAP at `η = 0` (`softPilotObservationKernel_zero_marginals`,
     `softPilotObjective_zero_eq`, `softPilotObjective_zero_le_iff`), support-restricted greedy
     prefix-chain optimality for `0 ≤ η ≤ 1`, `σ ≠ 0`, and `∀ m, 0 < p.weights m`
     (`softPilotObjective_greedyPrefixChain_le`,
     `exists_softPilotObjective_greedyPrefixChain_global_min`, and
     `softPilotUnnormPosterior_greedyPrefixChain_max`), data SNR scaling
     `ebN0 (a * √(1 - η)) σ k = (1 - η) * ebN0 a σ k` (`ebN0_softPilot_data`), and adjacent-load
     pilot MAP error `ProbabilityTheory.gaussianQ (pilotDistance a σ η / 2)`
     (`pilot_adjacent_load_error_eq_standard_tail` for `0 ≤ a`, `0 < σ`, `0 ≤ η ≤ 1`).

3. **Section V.D — Load-Adaptive Empty-Bin Threshold & Support-Mismatch Bound**:
   - Exact threshold characterization (`empty_bin_accept_lt_iff` for `σ ≠ 0`) for accepting a
     `(q + 1)`-st pulse in an empty bin under uniform messages `TauCeti.Probability.uniformSimplex`:
     `(2 a y_m - a^2) / (2 σ^2) > log(M / (q + 1)) - log(π_{q+1} / π_q)`.
   - Universal support-mismatch lower bound
     `|totalLoad n - totalLoad nhat| / (2 * totalLoad n) ≤ normalizedCountError n nhat`,
     yielding `1 / 12 = 5 / (2 * 30) ≤ normalizedCountError n nhat` when `totalLoad n = 30` and
     `totalLoad nhat ∈ {25, 35}`.

## Source correspondence

* `main.tex` lines 137–289: Section V (*Numerical Evidence*,
  Table I).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_20389

open MeasureTheory ProbabilityTheory Convexity TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### 1. Marginal per-bin prior PMF and comparison receivers (Section V.A) -/

/-- Marginal per-bin prior probability mass `Pr[N_m = r]` obtained by marginalizing the
hierarchical prior `(K, N)` over `q ≥ r` (`main.tex` lines 140–142). -/
noncomputable def marginalBinPMF {Kmax M : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (m : Fin M) (r : ℕ) : ℝ :=
  ∑ q ∈ Finset.univ.filter (fun q : Fin (Kmax + 1) ↦ r ≤ (q : ℕ)),
    (π.weights q : ℝ) * (Nat.choose (q : ℕ) r : ℝ) *
      (p.weights m : ℝ) ^ r * (1 - (p.weights m : ℝ)) ^ ((q : ℕ) - r)

theorem marginalBinPMF_def {Kmax M : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (m : Fin M) (r : ℕ) :
    marginalBinPMF π p m r =
      ∑ q ∈ Finset.univ.filter (fun q : Fin (Kmax + 1) ↦ r ≤ (q : ℕ)),
        (π.weights q : ℝ) * (Nat.choose (q : ℕ) r : ℝ) *
          (p.weights m : ℝ) ^ r * (1 - (p.weights m : ℝ)) ^ ((q : ℕ) - r) := by
  rfl

@[simp, grind =]
theorem marginalBinPMF_apply {Kmax M : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (m : Fin M) (r : ℕ) :
    marginalBinPMF π p m r =
      ∑ q ∈ Finset.univ.filter (fun q : Fin (Kmax + 1) ↦ r ≤ (q : ℕ)),
        (π.weights q : ℝ) * (Nat.choose (q : ℕ) r : ℝ) *
          (p.weights m : ℝ) ^ r * (1 - (p.weights m : ℝ)) ^ ((q : ℕ) - r) := by
  rfl

/-- Exact bridge equating `marginalBinPMF π p m r` with the marginal probability
`(loadCountPrior π p).real {qn | qn.2 m = r}` via `map_eval_multinomialMeasure`. -/
theorem marginalBinPMF_eq_measureReal {Kmax M : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (m : Fin M) (r : ℕ) :
    marginalBinPMF π p m r = (loadCountPrior π p).real {qn | qn.2 m = r} := by
  have hmeas_evt : MeasurableSet ({qn : Fin (Kmax + 1) × (Fin M → ℕ) | qn.2 m = r}) :=
    DiscreteMeasurableSpace.forall_measurableSet _
  have hmeas_eval : Measurable (fun n : Fin M → ℕ ↦ n m) := measurable_pi_apply m
  have hterm_eq : ∀ q : Fin (Kmax + 1),
      ((π.weights q : ℝ≥0∞) *
          ((multinomialMeasure (q : ℕ) p).map (fun n ↦ (q, n)))
            {qn | qn.2 m = r}).toReal =
        (π.weights q : ℝ) * (Nat.choose (q : ℕ) r : ℝ) *
          (p.weights m : ℝ) ^ r * (1 - (p.weights m : ℝ)) ^ ((q : ℕ) - r) := by
    intro q
    have hmap1 :
        ((multinomialMeasure (q : ℕ) p).map (fun n ↦ (q, n))) {qn | qn.2 m = r} =
          ((multinomialMeasure (q : ℕ) p).map (fun n ↦ n m)) {r} := by
      rw [Measure.map_apply (measurable_of_countable _) hmeas_evt,
        Measure.map_apply hmeas_eval (MeasurableSet.singleton r)]
      rfl
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, hmap1, map_eval_multinomialMeasure,
      ← Measure.real, binomial_real_singleton, StdSimplex.coe_multinomialCellProbability]
    ring
  rw [Measure.real, loadCountPrior_def, _root_.sum_apply]
  have hfin : ∀ q ∈ (Finset.univ : Finset (Fin (Kmax + 1))),
      ((π.weights q : ℝ≥0∞) • (multinomialMeasure (q : ℕ) p).map (fun n ↦ (q, n)))
        {qn | qn.2 m = r} ≠ ⊤ := by
    intro q _
    have : IsProbabilityMeasure (multinomialMeasure (q : ℕ) p) :=
      isProbabilityMeasure_multinomialMeasure (q : ℕ) p
    rw [smul_apply, smul_eq_mul]
    exact (ENNReal.mul_lt_top (ENNReal.coe_lt_top) (measure_lt_top _ _)).ne
  rw [ENNReal.toReal_sum hfin]
  simp_rw [smul_apply, smul_eq_mul, hterm_eq]
  rw [marginalBinPMF_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs with hrq
  · rfl
  · have hch : Nat.choose (q : ℕ) r = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hrq)
    simp [hch]

/-- Unnormalized per-bin marginal posterior score `Pr[N_m = r] * N(y_m; a r, σ²)`
(vanishes identically at degenerate `σ = 0`). -/
noncomputable def marginalBinLikelihood {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (m : Fin M) (r : ℕ) : ℝ :=
  marginalBinPMF π p m r *
    gaussianPDFReal (a * (r : ℝ)) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (y m)

theorem marginalBinLikelihood_def {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (m : Fin M) (r : ℕ) :
    marginalBinLikelihood a σ π p y m r =
      marginalBinPMF π p m r *
        gaussianPDFReal (a * (r : ℝ)) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (y m) := by
  rfl

@[simp, grind =]
theorem marginalBinLikelihood_apply {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (m : Fin M) (r : ℕ) :
    marginalBinLikelihood a σ π p y m r =
      marginalBinPMF π p m r *
        gaussianPDFReal (a * (r : ℝ)) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (y m) := by
  rfl

/-- Per-bin marginal MAP decision
`\widehat N_m^{mar} = argmax_{r ≤ Kmax} Pr[N_m = r] N(y_m; a r, σ²)`
(`main.tex` line 143, Table I). At degenerate `σ = 0`, `gaussianPDFReal = 0` and `Exists.choose`
selects an arbitrary maximizer in `Fin (Kmax + 1)`. -/
noncomputable def marginalBinMAP {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (m : Fin M) : ℕ :=
  ((Finset.univ.exists_max_image
    (fun r : Fin (Kmax + 1) ↦ marginalBinLikelihood a σ π p y m (r : ℕ))
    Finset.univ_nonempty).choose : ℕ)

theorem marginalBinMAP_def {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (m : Fin M) :
    marginalBinMAP a σ π p y m =
      ((Finset.univ.exists_max_image
        (fun r : Fin (Kmax + 1) ↦ marginalBinLikelihood a σ π p y m (r : ℕ))
        Finset.univ_nonempty).choose : ℕ) := by
  rfl

theorem marginalBinMAP_le_Kmax {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (m : Fin M) :
    marginalBinMAP a σ π p y m ≤ Kmax :=
  Nat.lt_succ_iff.mp
    ((Finset.univ.exists_max_image
      (fun r : Fin (Kmax + 1) ↦ marginalBinLikelihood a σ π p y m (r : ℕ))
      Finset.univ_nonempty).choose.isLt)

theorem marginalBinLikelihood_le_marginalBinMAP {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (m : Fin M) (r : Fin (Kmax + 1)) :
    marginalBinLikelihood a σ π p y m (r : ℕ) ≤
      marginalBinLikelihood a σ π p y m (marginalBinMAP a σ π p y m) :=
  (Finset.univ.exists_max_image
    (fun s : Fin (Kmax + 1) ↦ marginalBinLikelihood a σ π p y m (s : ℕ))
    Finset.univ_nonempty).choose_spec.2 r (Finset.mem_univ r)

/-- Raw marginal pulse count `\widehat K_{raw} = ∑ m, \widehat N_m^{mar}` (`main.tex` line 143). -/
noncomputable def rawCountEstimate {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) : ℕ :=
  ∑ m, marginalBinMAP a σ π p y m

theorem rawCountEstimate_def {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) :
    rawCountEstimate a σ π p y = ∑ m, marginalBinMAP a σ π p y m := by
  rfl

@[simp, grind =]
theorem rawCountEstimate_apply {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) :
    rawCountEstimate a σ π p y = ∑ m, marginalBinMAP a σ π p y m := by
  rfl

/-- Finset of prior-supported loads `{q : Fin (Kmax + 1) | 0 < π.weights q}`. -/
noncomputable def supportedLoads {Kmax : ℕ} (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) :
    Finset (Fin (Kmax + 1)) :=
  Finset.univ.filter fun q ↦ 0 < π.weights q

theorem supportedLoads_nonempty {Kmax : ℕ} (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) :
    (supportedLoads π).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h0 : ∑ q : Fin (Kmax + 1), π.weights q = 0 := by
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hq : q ∉ supportedLoads π := by simp [h]
    simp only [supportedLoads, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hq
    exact le_antisymm hq bot_le
  have h1 := π.total_of_fintype
  rw [h0] at h1
  exact zero_ne_one h1

private noncomputable def supportSnapKey {Kmax : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (kRaw : ℕ) (q : Fin (Kmax + 1)) :
    Lex (ℤ × Lex (OrderDual ℝ≥0 × ℕ)) :=
  toLex (|(q : ℤ) - (kRaw : ℤ)|, toLex (OrderDual.toDual (π.weights q), (q : ℕ)))

/-- Deterministic snapping of an integer count `kRaw` to `supportedLoads π`, minimizing
`|q - kRaw|` and breaking ties by larger `π_q` and then smaller `q` (`main.tex` lines 144–146). -/
noncomputable def snapToPriorSupport {Kmax : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (kRaw : ℕ) : Fin (Kmax + 1) :=
  let keys := (supportedLoads π).image (supportSnapKey π kRaw)
  let hne : keys.Nonempty := (supportedLoads_nonempty π).image _
  let best := ofLex (keys.min' hne)
  let idx := (ofLex best.2).2
  if hlt : idx < Kmax + 1 then ⟨idx, hlt⟩ else ⟨0, Nat.succ_pos Kmax⟩

private lemma snapToPriorSupport_key_eq_min' {Kmax : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (kRaw : ℕ) :
    snapToPriorSupport π kRaw ∈ supportedLoads π ∧
      supportSnapKey π kRaw (snapToPriorSupport π kRaw) =
        ((supportedLoads π).image (supportSnapKey π kRaw)).min'
          ((supportedLoads_nonempty π).image _) := by
  set keys := (supportedLoads π).image (supportSnapKey π kRaw)
  set hne : keys.Nonempty := (supportedLoads_nonempty π).image _
  set best := ofLex (keys.min' hne)
  have hmem : keys.min' hne ∈ keys := Finset.min'_mem keys hne
  rcases Finset.mem_image.mp hmem with ⟨q₀, hq₀_mem, hq₀_eq⟩
  have hidx_eq : (ofLex best.2).2 = (q₀ : ℕ) := by
    have h1 : best = (|(q₀ : ℤ) - (kRaw : ℤ)|,
        toLex (OrderDual.toDual (π.weights q₀), (q₀ : ℕ))) := by
      dsimp only [best]
      rw [← hq₀_eq]
      rfl
    rw [h1]
    rfl
  have hlt : (ofLex best.2).2 < Kmax + 1 := by
    rw [hidx_eq]
    exact q₀.isLt
  have hsnap : snapToPriorSupport π kRaw = q₀ := by
    dsimp only [snapToPriorSupport]
    split_ifs with hlt'
    · ext
      exact hidx_eq
    · exact absurd hlt hlt'
  rw [hsnap]
  exact ⟨hq₀_mem, hq₀_eq⟩

theorem snapToPriorSupport_pos_prior {Kmax : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (kRaw : ℕ) :
    0 < π.weights (snapToPriorSupport π kRaw) :=
  (Finset.mem_filter.mp (snapToPriorSupport_key_eq_min' π kRaw).1).2

private lemma snapToPriorSupport_key_le {Kmax : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (kRaw : ℕ)
    {q : Fin (Kmax + 1)} (hq : 0 < π.weights q) :
    supportSnapKey π kRaw (snapToPriorSupport π kRaw) ≤ supportSnapKey π kRaw q := by
  have hmin := (snapToPriorSupport_key_eq_min' π kRaw).2
  have hq_mem : supportSnapKey π kRaw q ∈ (supportedLoads π).image (supportSnapKey π kRaw) :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩)
  rw [hmin]
  exact Finset.min'_le _ _ hq_mem

theorem snapToPriorSupport_dist_le {Kmax : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (kRaw : ℕ)
    {q : Fin (Kmax + 1)} (hq : 0 < π.weights q) :
    |(snapToPriorSupport π kRaw : ℤ) - (kRaw : ℤ)| ≤ |(q : ℤ) - (kRaw : ℤ)| := by
  have hle := snapToPriorSupport_key_le π kRaw hq
  simp only [supportSnapKey, Prod.Lex.le_iff, ofLex_toLex] at hle
  rcases hle with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

theorem snapToPriorSupport_tie_weight {Kmax : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (kRaw : ℕ)
    {q : Fin (Kmax + 1)} (hq : 0 < π.weights q)
    (hdist : |(q : ℤ) - (kRaw : ℤ)| = |(snapToPriorSupport π kRaw : ℤ) - (kRaw : ℤ)|) :
    π.weights q ≤ π.weights (snapToPriorSupport π kRaw) := by
  have hle := snapToPriorSupport_key_le π kRaw hq
  simp only [supportSnapKey, Prod.Lex.le_iff, ofLex_toLex] at hle
  rcases hle with hlt | ⟨_, hlt2 | ⟨heq2, _⟩⟩
  · exfalso
    linarith
  · exact OrderDual.ofDual_le_ofDual.mp (le_of_lt hlt2)
  · exact (OrderDual.toDual_inj.mp heq2).ge

theorem snapToPriorSupport_tie_val {Kmax : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (kRaw : ℕ)
    {q : Fin (Kmax + 1)} (hq : 0 < π.weights q)
    (hdist : |(q : ℤ) - (kRaw : ℤ)| = |(snapToPriorSupport π kRaw : ℤ) - (kRaw : ℤ)|)
    (hw : π.weights q = π.weights (snapToPriorSupport π kRaw)) :
    (snapToPriorSupport π kRaw : ℕ) ≤ (q : ℕ) := by
  have hle := snapToPriorSupport_key_le π kRaw hq
  simp only [supportSnapKey, Prod.Lex.le_iff, ofLex_toLex] at hle
  rcases hle with hlt | ⟨_, hlt2 | ⟨_, hnat⟩⟩
  · exfalso
    linarith
  · exfalso
    have hlt_w : π.weights q < π.weights (snapToPriorSupport π kRaw) :=
      OrderDual.ofDual_lt_ofDual.mp hlt2
    exact absurd hw (ne_of_lt hlt_w)
  · exact hnat

/-- Support-count load estimator `\widehat K_{sup}` snapping `\widehat K_{raw}` to
`supportedLoads π` (`main.tex` lines 144–146). -/
noncomputable def supportCountEstimate {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) : Fin (Kmax + 1) :=
  snapToPriorSupport π (rawCountEstimate a σ π p y)

theorem supportCountEstimate_def {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) :
    supportCountEstimate a σ π p y = snapToPriorSupport π (rawCountEstimate a σ π p y) := by
  rfl

theorem supportCountEstimate_pos_prior {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) :
    0 < π.weights (supportCountEstimate a σ π p y) :=
  snapToPriorSupport_pos_prior π _

theorem supportCountEstimate_dist_le {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) {q : Fin (Kmax + 1)} (hq : 0 < π.weights q) :
    |(supportCountEstimate a σ π p y : ℤ) - (rawCountEstimate a σ π p y : ℤ)| ≤
      |(q : ℤ) - (rawCountEstimate a σ π p y : ℤ)| :=
  snapToPriorSupport_dist_le π _ hq

/-- Calibrated Bayesian-count load estimator
`\widehat K_{Bayes} = argmax_{q : π_q > 0} π_q Phat(R | q)`
(`main.tex` lines 149–152). -/
noncomputable def bayesCountEstimate {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (Phat : ℕ → Fin (Kmax + 1) → ℝ)
    (y : EuclideanSpace ℝ (Fin M)) : Fin (Kmax + 1) :=
  ((supportedLoads π).exists_max_image
    (fun q : Fin (Kmax + 1) ↦ (π.weights q : ℝ) * Phat (rawCountEstimate a σ π p y) q)
    (supportedLoads_nonempty π)).choose

theorem bayesCountEstimate_pos_prior {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (Phat : ℕ → Fin (Kmax + 1) → ℝ) (y : EuclideanSpace ℝ (Fin M)) :
    0 < π.weights (bayesCountEstimate a σ π p Phat y) :=
  (Finset.mem_filter.mp
    ((supportedLoads π).exists_max_image
      (fun q : Fin (Kmax + 1) ↦ (π.weights q : ℝ) * Phat (rawCountEstimate a σ π p y) q)
      (supportedLoads_nonempty π)).choose_spec.1).2

theorem bayesCountEstimate_spec {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (Phat : ℕ → Fin (Kmax + 1) → ℝ) (y : EuclideanSpace ℝ (Fin M))
    {q : Fin (Kmax + 1)} (hq : 0 < π.weights q) :
    (π.weights q : ℝ) * Phat (rawCountEstimate a σ π p y) q ≤
      (π.weights (bayesCountEstimate a σ π p Phat y) : ℝ) *
        Phat (rawCountEstimate a σ π p y) (bayesCountEstimate a σ π p Phat y) :=
  ((supportedLoads π).exists_max_image
    (fun s : Fin (Kmax + 1) ↦ (π.weights s : ℝ) * Phat (rawCountEstimate a σ π p y) s)
    (supportedLoads_nonempty π)).choose_spec.2 q
    (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩)

/-- Known-load MAP decoder returning the `q`-th greedy prefix
`Optimization.greedyPrefixChain (binCost a σ p y) q` (Table I, `main.tex` line 157). -/
noncomputable def knownLoadMAP {M : ℕ} [NeZero M] (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) (q : ℕ) : Fin M → ℕ :=
  Optimization.greedyPrefixChain (binCost a σ p y) q

theorem knownLoadMAP_def {M : ℕ} [NeZero M] (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) (q : ℕ) :
    knownLoadMAP a σ p y q = Optimization.greedyPrefixChain (binCost a σ p y) q := by
  rfl

theorem totalLoad_knownLoadMAP {M : ℕ} [NeZero M] (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) (q : ℕ) :
    totalLoad (knownLoadMAP a σ p y q) = q := by
  rw [totalLoad_apply, knownLoadMAP_def, Optimization.sum_greedyPrefixChain]

theorem knownLoadMAP_optimal {M : ℕ} [NeZero M] (a : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {p : StdSimplex ℝ≥0 (Fin M)} (hp : ∀ m, 0 < p.weights m)
    (y : EuclideanSpace ℝ (Fin M)) {q : ℕ} {n : Fin M → ℕ} (hn : totalLoad n = q) :
    Optimization.separableCost (binCost a σ p y) (knownLoadMAP a σ p y q) ≤
        Optimization.separableCost (binCost a σ p y) n ∧
      multinomialWeightReal p.weights n *
          multivariateGaussianPDFReal (a • multinomialToEuclidean n)
            ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y ≤
        multinomialWeightReal p.weights (knownLoadMAP a σ p y q) *
          multivariateGaussianPDFReal (a • multinomialToEuclidean (knownLoadMAP a σ p y q))
            ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y := by
  have hsep :
      Optimization.separableCost (binCost a σ p y) (knownLoadMAP a σ p y q) ≤
        Optimization.separableCost (binCost a σ p y) n :=
    Optimization.separableCost_greedyPrefixChain_le
      (fun m ↦ (strictMono_marginalIncrement_binCost a hσ p y m).monotone)
      ((totalLoad_apply n).symm.trans hn)
  exact ⟨hsep, (fixedLoadLikelihood_le_iff_separableCost_le hσ hp y hn
    (totalLoad_knownLoadMAP a σ p y q)).mpr hsep⟩

/-- Raw-count two-stage receiver (`Table I`). -/
noncomputable def rawCountTwoStage {Kmax M : ℕ} [NeZero M] (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) : Fin M → ℕ :=
  knownLoadMAP a σ p y (rawCountEstimate a σ π p y)

/-- Support-count two-stage receiver (`Table I`). -/
noncomputable def supportCountTwoStage {Kmax M : ℕ} [NeZero M] (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) : Fin M → ℕ :=
  knownLoadMAP a σ p y (supportCountEstimate a σ π p y : ℕ)

/-- Bayesian-count two-stage receiver (`Table I`). -/
noncomputable def bayesCountTwoStage {Kmax M : ℕ} [NeZero M] (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (Phat : ℕ → Fin (Kmax + 1) → ℝ)
    (y : EuclideanSpace ℝ (Fin M)) : Fin M → ℕ :=
  knownLoadMAP a σ p y (bayesCountEstimate a σ π p Phat y : ℕ)

/-- Oracle-load MAP receiver supplied with true load `Ktrue` (`Table I`). -/
noncomputable def oracleLoadMAP {M : ℕ} [NeZero M] (a σ : ℝ)
    (p : StdSimplex ℝ≥0 (Fin M)) (y : EuclideanSpace ℝ (Fin M)) (Ktrue : ℕ) : Fin M → ℕ :=
  knownLoadMAP a σ p y Ktrue

/-- Scalar MAP load estimate from the sum-only statistic `t = ∑ m, y m ~ N(a K, M σ²)`.
At degenerate `σ = 0`, `gaussianPDFReal = 0` and `Exists.choose` falls back on an arbitrary
supported load in `supportedLoads π`. -/
noncomputable def sumOnlyLoadMAP {Kmax : ℕ} (M : ℕ) (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (t : ℝ) : Fin (Kmax + 1) :=
  ((supportedLoads π).exists_max_image
    (fun q : Fin (Kmax + 1) ↦
      (π.weights q : ℝ) *
        gaussianPDFReal (a * (q : ℝ)) (NNReal.mk ((M : ℝ) * σ ^ 2) (by positivity)) t)
    (supportedLoads_nonempty π)).choose

/-- Sum-only two-stage receiver applying `knownLoadMAP` at `sumOnlyLoadMAP M a σ π (∑ m, y m)`
(`Table I`; inherits the `Exists.choose` fallback at degenerate `σ = 0`). -/
noncomputable def sumOnlyTwoStage {Kmax M : ℕ} [NeZero M] (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) : Fin M → ℕ :=
  knownLoadMAP a σ p y (sumOnlyLoadMAP M a σ π (∑ m, y m) : ℕ)

/-! ### 2. Error metrics and colliding-pair expectations (Section V.A) -/

/-- Unnormalized half-$\ell_1$ count error `H = (1 / 2) ‖n - nhat‖₁` (`main.tex` line 177). -/
noncomputable def halfL1Error {M : ℕ} (n nhat : Fin M → ℕ) : ℝ :=
  (∑ m, |(n m : ℝ) - (nhat m : ℝ)|) / 2

theorem halfL1Error_def {M : ℕ} (n nhat : Fin M → ℕ) :
    halfL1Error n nhat = (∑ m, |(n m : ℝ) - (nhat m : ℝ)|) / 2 := by rfl

@[simp, grind =]
theorem halfL1Error_apply {M : ℕ} (n nhat : Fin M → ℕ) :
    halfL1Error n nhat = (∑ m, |(n m : ℝ) - (nhat m : ℝ)|) / 2 := by rfl

theorem halfL1Error_nonneg {M : ℕ} (n nhat : Fin M → ℕ) :
    0 ≤ halfL1Error n nhat := by
  rw [halfL1Error_apply]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)

theorem halfL1Error_self {M : ℕ} (n : Fin M → ℕ) :
    halfL1Error n n = 0 := by
  simp [halfL1Error_apply]

/-- Normalized count error `C` (`main.tex` line 177): `H / K` for `K > 0`, `0` at `K = Khat = 0`,
and `1` at `K = 0 < Khat`. -/
noncomputable def normalizedCountError {M : ℕ} (n nhat : Fin M → ℕ) : ℝ :=
  if totalLoad n = 0 then
    if totalLoad nhat = 0 then 0 else 1
  else
    halfL1Error n nhat / (totalLoad n : ℝ)

theorem normalizedCountError_def {M : ℕ} (n nhat : Fin M → ℕ) :
    normalizedCountError n nhat =
      if totalLoad n = 0 then (if totalLoad nhat = 0 then 0 else 1)
      else halfL1Error n nhat / (totalLoad n : ℝ) := by rfl

theorem normalizedCountError_nonneg {M : ℕ} (n nhat : Fin M → ℕ) :
    0 ≤ normalizedCountError n nhat := by
  rw [normalizedCountError_def]
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact div_nonneg (halfL1Error_nonneg n nhat) (Nat.cast_nonneg _)

@[simp]
theorem normalizedCountError_self {M : ℕ} (n : Fin M → ℕ) :
    normalizedCountError n n = 0 := by
  rw [normalizedCountError_def]
  split_ifs <;> simp

/-- Total-variation empirical-type error `D` (`main.tex` line 179). -/
noncomputable def typeTVError {M : ℕ} (n nhat : Fin M → ℕ) : ℝ :=
  if totalLoad n = 0 ∧ totalLoad nhat = 0 then 0
  else if totalLoad n = 0 ∨ totalLoad nhat = 0 then 1
  else (∑ m, |empiricalType n m - empiricalType nhat m|) / 2

theorem typeTVError_def {M : ℕ} (n nhat : Fin M → ℕ) :
    typeTVError n nhat =
      if totalLoad n = 0 ∧ totalLoad nhat = 0 then 0
      else if totalLoad n = 0 ∨ totalLoad nhat = 0 then 1
      else (∑ m, |empiricalType n m - empiricalType nhat m|) / 2 := by rfl

theorem typeTVError_nonneg {M : ℕ} (n nhat : Fin M → ℕ) :
    0 ≤ typeTVError n nhat := by
  rw [typeTVError_def]
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)

@[simp]
theorem typeTVError_self {M : ℕ} (n : Fin M → ℕ) :
    typeTVError n n = 0 := by
  rw [typeTVError_def]
  split_ifs with h1 h2
  · rfl
  · exfalso
    rcases h2 with h0 | h0
    · exact h1 ⟨h0, h0⟩
    · exact h1 ⟨h0, h0⟩
  · simp

/-- When the estimated load equals the true load (`totalLoad n = totalLoad nhat`), empirical-type
total-variation error `D` equals normalized count error `C`. -/
theorem typeTVError_eq_normalizedCountError_of_totalLoad_eq {M : ℕ}
    {n nhat : Fin M → ℕ} (hload : totalLoad n = totalLoad nhat) :
    typeTVError n nhat = normalizedCountError n nhat := by
  rw [typeTVError_def, normalizedCountError_def]
  by_cases h0 : totalLoad n = 0
  · have h0' : totalLoad nhat = 0 := hload.symm.trans h0
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h0, h0'⟩ h),
      ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd h0' h)]
  · have h0' : totalLoad nhat ≠ 0 := fun h ↦ h0 (hload.trans h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 h0),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (h.elim h0 h0')),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
    have hK_nonneg : (0 : ℝ) ≤ (totalLoad n : ℝ) := Nat.cast_nonneg _
    have hterm :
        ∑ m, |empiricalType n m - empiricalType nhat m| =
          (∑ m, |(n m : ℝ) - (nhat m : ℝ)|) / (totalLoad n : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [empiricalType_apply, empiricalType_apply, ← hload, ← sub_div, abs_div,
        abs_of_nonneg hK_nonneg]
    rw [hterm, halfL1Error_apply]
    ring

/-- Collided-bin multiplicity error `C_{≥ 2}` (`main.tex` line 183). -/
noncomputable def collidedBinError {M : ℕ} (n nhat : Fin M → ℕ) : ℝ :=
  (∑ m with 2 ≤ n m, |(n m : ℝ) - (nhat m : ℝ)|) /
    (∑ m with 2 ≤ n m, (n m : ℝ))

theorem collidedBinError_def {M : ℕ} (n nhat : Fin M → ℕ) :
    collidedBinError n nhat =
      (∑ m with 2 ≤ n m, |(n m : ℝ) - (nhat m : ℝ)|) /
        (∑ m with 2 ≤ n m, (n m : ℝ)) := by rfl

/-- Event `P_{ex}` that every collided bin (`2 ≤ n m`) is recovered with exact multiplicity
(`main.tex` line 185). -/
def IsExactCollidedRecovery {M : ℕ} (n nhat : Fin M → ℕ) : Prop :=
  ∀ m, 2 ≤ n m → nhat m = n m

theorem collidedBinError_eq_zero_of_isExactCollidedRecovery {M : ℕ}
    {n nhat : Fin M → ℕ} (hcoll : ∃ m, 2 ≤ n m) (hex : IsExactCollidedRecovery n nhat) :
    collidedBinError n nhat = 0 := by
  rw [collidedBinError_def]
  have hnum : (∑ m with 2 ≤ n m, |(n m : ℝ) - (nhat m : ℝ)|) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm2 : 2 ≤ n m := (Finset.mem_filter.mp hm).2
    rw [hex m hm2, sub_self, abs_zero]
  rcases hcoll with ⟨m₀, hm₀⟩
  have hm₀_mem : m₀ ∈ Finset.univ.filter (fun m ↦ 2 ≤ n m) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, hm₀⟩
  have hden_pos : (0 : ℝ) < ∑ m with 2 ≤ n m, (n m : ℝ) := by
    have hle : (2 : ℝ) ≤ (n m₀ : ℝ) := by exact_mod_cast hm₀
    have hsingle : (n m₀ : ℝ) ≤ ∑ m with 2 ≤ n m, (n m : ℝ) :=
      Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) hm₀_mem
    linarith
  exact (div_eq_iff hden_pos.ne').mpr (by rw [hnum, zero_mul])

/-- Expected number of colliding unordered user pairs `C(K, 2) * ∑ m, p_m^2` under `K` users
and message simplex `p` (`main.tex` line 187). -/
noncomputable def expectedCollidingPairs {M : ℕ} (K : ℕ) (p : StdSimplex ℝ≥0 (Fin M)) : ℝ :=
  (Nat.choose K 2 : ℝ) * ∑ m, (p.weights m : ℝ) ^ 2

theorem expectedCollidingPairs_def {M : ℕ} (K : ℕ) (p : StdSimplex ℝ≥0 (Fin M)) :
    expectedCollidingPairs K p = (Nat.choose K 2 : ℝ) * ∑ m, (p.weights m : ℝ) ^ 2 := by rfl

@[simp, grind =]
theorem expectedCollidingPairs_apply {M : ℕ} (K : ℕ) (p : StdSimplex ℝ≥0 (Fin M)) :
    expectedCollidingPairs K p = (Nat.choose K 2 : ℝ) * ∑ m, (p.weights m : ℝ) ^ 2 := by rfl

private lemma two_mul_choose_two_cast (r : ℕ) :
    2 * (Nat.choose r 2 : ℝ) = (r : ℝ) ^ 2 - (r : ℝ) := by
  cases r with
  | zero => simp
  | succ k =>
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have heven : Even ((k + 1) * k) := by
      rcases Nat.even_or_odd k with hk | hk
      · exact hk.mul_left _
      · exact (hk.add_odd odd_one).mul_right _
    rw [Nat.cast_div heven.two_dvd (by norm_num)]
    push_cast
    ring

private lemma integral_choose_two_apply_multinomialMeasure {M : ℕ} (K : ℕ)
    (p : StdSimplex ℝ≥0 (Fin M)) (m : Fin M) :
    ∫ n : Fin M → ℕ, (Nat.choose (n m) 2 : ℝ) ∂multinomialMeasure K p =
      (Nat.choose K 2 : ℝ) * (p.weights m : ℝ) ^ 2 := by
  let _ := isProbabilityMeasure_multinomialMeasure K p
  let μ := (multinomialMeasure K p).map multinomialToEuclidean
  let _ : IsProbabilityMeasure μ := inferInstance
  have hmem := memLp_id_map_multinomialToEuclidean_multinomialMeasure K p
  have hcoord : MemLp (fun z : EuclideanSpace ℝ (Fin M) ↦ z m) 2 μ := by
    simpa [μ] using hmem.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj m)
  have hvar := variance_eq_sub hcoord
  dsimp only [Pi.pow_apply] at hvar
  rw [variance_eval_map_multinomialToEuclidean_multinomialMeasure] at hvar
  have hm1 : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin M) ↦ z m) μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) m).continuous.aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin M) ↦ (z m) ^ 2) μ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) m).continuous.pow 2).aestronglyMeasurable
  have hmean_euc : ∫ z : EuclideanSpace ℝ (Fin M), z m ∂μ = (K : ℝ) * p.weights m := by
    rw [← integral_cast_apply_multinomialMeasure K p m]
    dsimp only [μ]
    rw [integral_map measurable_multinomialToEuclidean.aemeasurable hm1]
    simp [multinomialToEuclidean_apply]
  have hsq_euc :
      ∫ z : EuclideanSpace ℝ (Fin M), (z m) ^ 2 ∂μ =
        ∫ n : Fin M → ℕ, (n m : ℝ) ^ 2 ∂multinomialMeasure K p := by
    dsimp only [μ]
    rw [integral_map measurable_multinomialToEuclidean.aemeasurable hm2]
    simp [multinomialToEuclidean_apply]
  rw [hmean_euc, hsq_euc] at hvar
  have hsq :
      ∫ n : Fin M → ℕ, (n m : ℝ) ^ 2 ∂multinomialMeasure K p =
        (K : ℝ) * p.weights m * (1 - p.weights m) + ((K : ℝ) * p.weights m) ^ 2 := by
    linarith
  have hlin :
      ∫ n : Fin M → ℕ, (Nat.choose (n m) 2 : ℝ) ∂multinomialMeasure K p =
        ((∫ n : Fin M → ℕ, (n m : ℝ) ^ 2 ∂multinomialMeasure K p) -
          (∫ n : Fin M → ℕ, (n m : ℝ) ∂multinomialMeasure K p)) / 2 := by
    have hi1 := integrable_multinomialMeasure (fun n : Fin M → ℕ ↦ (n m : ℝ) ^ 2) K p
    have hi2 := integrable_multinomialMeasure (fun n : Fin M → ℕ ↦ (n m : ℝ)) K p
    rw [← integral_sub hi1 hi2, ← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun n ↦ ?_)
    have h2 := two_mul_choose_two_cast (n m)
    linarith
  have hK2 : (Nat.choose K 2 : ℝ) = ((K : ℝ) ^ 2 - (K : ℝ)) / 2 := by
    linarith [two_mul_choose_two_cast K]
  rw [hlin, hsq, integral_cast_apply_multinomialMeasure, hK2]
  ring

private lemma integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hint_s : Integrable (fun x ↦ ∑ j ∈ s, f j x) μ :=
      integrable_finset_sum_real s _ fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s)) hint_s,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Exact expectation identity: under `multinomialMeasure K p`, the expected number of colliding
unordered user pairs `∫ n, ∑ m, C(n m, 2)` equals `expectedCollidingPairs K p`. -/
theorem integral_sum_choose_two_multinomialMeasure {M : ℕ} (K : ℕ)
    (p : StdSimplex ℝ≥0 (Fin M)) :
    ∫ n, (∑ m, (Nat.choose (n m) 2 : ℝ)) ∂multinomialMeasure K p =
      expectedCollidingPairs K p := by
  rw [integral_finset_sum_real Finset.univ _
    (fun m _ ↦ integrable_multinomialMeasure (fun n : Fin M → ℕ ↦ (Nat.choose (n m) 2 : ℝ)) K p)]
  simp_rw [integral_choose_two_apply_multinomialMeasure]
  rw [← Finset.mul_sum, expectedCollidingPairs_apply]

private lemma sum_fin1024_lt16 {α : Type*} [AddCommMonoid α] (c₁ c₂ : α) :
    (∑ m : Fin 1024, if (m : ℕ) < 16 then c₁ else c₂) = 16 • c₁ + 1008 • c₂ := by
  let S₁ : Finset (Fin 1024) := Finset.univ.filter fun m ↦ (m : ℕ) < 16
  let S₂ : Finset (Fin 1024) := Finset.univ.filter fun m ↦ ¬(m : ℕ) < 16
  have heqv₁ : S₁ ≃ Fin 16 :=
    { toFun := fun m ↦ ⟨(m.1 : ℕ), (Finset.mem_filter.mp m.2).2⟩
      invFun := fun i ↦ ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Fin.ext rfl }
  have heqv₂ : S₂ ≃ Fin 1008 :=
    { toFun := fun m ↦ ⟨(m.1 : ℕ) - 16, by have := (Finset.mem_filter.mp m.2).2; omega⟩
      invFun := fun j ↦ ⟨⟨j.1 + 16, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩
      left_inv := fun m ↦ Subtype.ext (Fin.ext (by
        have := (Finset.mem_filter.mp m.2).2; dsimp only; omega))
      right_inv := fun j ↦ Fin.ext (by dsimp only; omega) }
  have hcard₁ : S₁.card = 16 := by simpa using Fintype.card_congr heqv₁
  have hcard₂ : S₂.card = 1008 := by simpa using Fintype.card_congr heqv₂
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard₁, hcard₂]

/-- Hotspot message simplex on `Fin 1024`: total mass `0.5` uniformly on the first `16` bins
(`p_m = 1 / 32`) and `0.5` uniformly on the remaining `1008` bins (`p_m = 1 / 2016`)
(`main.tex` line 187). -/
noncomputable def hotspotSimplex1024 : StdSimplex ℝ≥0 (Fin 1024) where
  weights := Finsupp.equivFunOnFinite.symm fun m : Fin 1024 ↦
    if (m : ℕ) < 16 then (1 : ℝ≥0) / 32 else (1 : ℝ≥0) / 2016
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [sum_fin1024_lt16, nsmul_eq_mul, nsmul_eq_mul]
    norm_num

@[simp, grind =]
theorem hotspotSimplex1024_weights_apply (m : Fin 1024) :
    (hotspotSimplex1024.weights m : ℝ) =
      if (m : ℕ) < 16 then 1 / 32 else 1 / 2016 := by
  simp only [hotspotSimplex1024, Finsupp.equivFunOnFinite_symm_apply_apply]
  split_ifs <;> norm_num

/-- Exact colliding-pair expectation for `K = 30` users and uniform messages over `M = 1024`
resources: `435 / 1024` (`≈ 0.425`, `main.tex` line 187). -/
theorem expectedCollidingPairs_thirty_uniform1024 :
    expectedCollidingPairs 30 (uniformSimplex (Fin 1024)) = 435 / 1024 ∧
      |expectedCollidingPairs 30 (uniformSimplex (Fin 1024)) - 0.425| < 0.001 := by
  have heq : expectedCollidingPairs 30 (uniformSimplex (Fin 1024)) = 435 / 1024 := by
    rw [expectedCollidingPairs_apply]
    simp only [uniformSimplex_weights_apply, Fintype.card_fin, NNReal.coe_inv, NNReal.coe_natCast,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hch : Nat.choose 30 2 = 435 := by decide
    rw [hch]
    norm_num
  refine ⟨heq, ?_⟩
  rw [heq]
  norm_num

/-- Exact colliding-pair expectation for `K = 30` users and hotspot messages over `M = 1024`
resources: `145 / 21` (`≈ 6.90`, `main.tex` line 187). -/
theorem expectedCollidingPairs_thirty_hotspot1024 :
    expectedCollidingPairs 30 hotspotSimplex1024 = 145 / 21 ∧
      |expectedCollidingPairs 30 hotspotSimplex1024 - 6.90| < 0.01 := by
  have heq : expectedCollidingPairs 30 hotspotSimplex1024 = 145 / 21 := by
    rw [expectedCollidingPairs_apply]
    simp only [hotspotSimplex1024_weights_apply]
    have hite : ∀ m : Fin 1024,
        (if (m : ℕ) < 16 then (1 : ℝ) / 32 else 1 / 2016) ^ 2 =
          if (m : ℕ) < 16 then ((1 : ℝ) / 32) ^ 2 else ((1 : ℝ) / 2016) ^ 2 := by
      intro m
      split_ifs <;> rfl
    simp_rw [hite]
    rw [sum_fin1024_lt16, nsmul_eq_mul, nsmul_eq_mul]
    have hch : Nat.choose 30 2 = 435 := by decide
    rw [hch]
    norm_num
  refine ⟨heq, ?_⟩
  rw [heq]
  norm_num

/-! ### 3. Held-out soft-pilot audit (`eq:pilot`, Section V.C) -/

/-- Held-out soft-pilot observation Markov kernel
`(q, n) ↦ N(a √(1 - η) n, σ² I_M) × N(a √η q, σ²)` on `EuclideanSpace ℝ (Fin M) × ℝ`
corresponding to `Y = a √(1 - η) N + Z, U = a √η K + Z_p`
(`\ref{eq:pilot}`, `main.tex` lines 249–252). -/
noncomputable def softPilotObservationKernel (Kmax M : ℕ) (a σ η : ℝ) :
    Kernel (Fin (Kmax + 1) × (Fin M → ℕ)) (EuclideanSpace ℝ (Fin M) × ℝ) :=
  Kernel.ofFunOfCountable fun qn ↦
    (multivariateGaussian ((a * Real.sqrt (1 - η)) • multinomialToEuclidean qn.2)
        ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))).prod
      (gaussianReal (a * Real.sqrt η * (qn.1 : ℝ)) (NNReal.mk (σ ^ 2) (sq_nonneg σ)))

theorem softPilotObservationKernel_apply (Kmax M : ℕ) (a σ η : ℝ)
    (qn : Fin (Kmax + 1) × (Fin M → ℕ)) :
    softPilotObservationKernel Kmax M a σ η qn =
      (multivariateGaussian ((a * Real.sqrt (1 - η)) • multinomialToEuclidean qn.2)
          ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))).prod
        (gaussianReal (a * Real.sqrt η * (qn.1 : ℝ)) (NNReal.mk (σ ^ 2) (sq_nonneg σ))) := by
  rfl

instance isMarkovKernel_softPilotObservationKernel (Kmax M : ℕ) (a σ η : ℝ) :
    IsMarkovKernel (softPilotObservationKernel Kmax M a σ η) := by
  refine ⟨fun qn ↦ ?_⟩
  rw [softPilotObservationKernel_apply]
  infer_instance

/-- Complete joint Bayesian measure on `((K, N), (Y, U))` for the held-out soft-pilot channel
(`\ref{eq:pilot}`). -/
noncomputable def softPilotJointMeasure {Kmax M : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M)) (a σ η : ℝ) :
    Measure ((Fin (Kmax + 1) × (Fin M → ℕ)) × (EuclideanSpace ℝ (Fin M) × ℝ)) :=
  loadCountPrior π p ⊗ₘ softPilotObservationKernel Kmax M a σ η

theorem softPilotJointMeasure_def {Kmax M : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M)) (a σ η : ℝ) :
    softPilotJointMeasure π p a σ η =
      loadCountPrior π p ⊗ₘ softPilotObservationKernel Kmax M a σ η := by rfl

instance isProbabilityMeasure_softPilotJointMeasure {Kmax M : ℕ}
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M)) (a σ η : ℝ) :
    IsProbabilityMeasure (softPilotJointMeasure π p a σ η) := by
  rw [softPilotJointMeasure_def]
  infer_instance

/-- Marginal law of the data vector `Y` under `softPilotObservationKernel`:
`Y | (K = q, N = n) ~ N(a √(1 - η) n, σ² I_M)`. -/
theorem softPilotObservationKernel_map_fst (Kmax M : ℕ) (a σ η : ℝ)
    (qn : Fin (Kmax + 1) × (Fin M → ℕ)) :
    (softPilotObservationKernel Kmax M a σ η qn).map Prod.fst =
      uraObservationKernel Kmax M (a * Real.sqrt (1 - η)) σ qn := by
  rw [softPilotObservationKernel_apply, Measure.map_fst_prod, measure_univ, one_smul,
    uraObservationKernel_apply]

/-- Marginal law of the held-out scalar pilot `U` under `softPilotObservationKernel`:
`U | (K = q, N = n) ~ N(a √η q, σ²)`. -/
theorem softPilotObservationKernel_map_snd (Kmax M : ℕ) (a σ η : ℝ)
    (qn : Fin (Kmax + 1) × (Fin M → ℕ)) :
    (softPilotObservationKernel Kmax M a σ η qn).map Prod.snd =
      gaussianReal (a * Real.sqrt η * (qn.1 : ℝ)) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := by
  rw [softPilotObservationKernel_apply, Measure.map_snd_prod, measure_univ, one_smul]

/-- At zero pilot energy `η = 0`, the data marginal of `softPilotObservationKernel` reduces
to `uraObservationKernel` and the scalar pilot marginal reduces to pure `N(0, σ²)` noise
independent of `(K, N)` (`main.tex` line 253). -/
theorem softPilotObservationKernel_zero_marginals (Kmax M : ℕ) (a σ : ℝ)
    (qn : Fin (Kmax + 1) × (Fin M → ℕ)) :
    (softPilotObservationKernel Kmax M a σ 0 qn).map Prod.fst =
        uraObservationKernel Kmax M a σ qn ∧
      (softPilotObservationKernel Kmax M a σ 0 qn).map Prod.snd =
        gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := by
  rw [softPilotObservationKernel_map_fst, softPilotObservationKernel_map_snd]
  simp

/-- Unnormalized joint posterior density at `(q, n)` given data-pilot pair `(y, u)` under
`softPilotObservationKernel`. -/
noncomputable def softPilotUnnormPosterior {Kmax M : ℕ} (a σ η : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (u : ℝ) (q : Fin (Kmax + 1)) (n : Fin M → ℕ) : ℝ :=
  (loadCountPrior π p).real {(q, n)} *
    (multivariateGaussianPDFReal ((a * Real.sqrt (1 - η)) • multinomialToEuclidean n)
        ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y *
      gaussianPDFReal (a * Real.sqrt η * (q : ℝ)) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) u)

theorem softPilotUnnormPosterior_def {Kmax M : ℕ} (a σ η : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (u : ℝ) (q : Fin (Kmax + 1)) (n : Fin M → ℕ) :
    softPilotUnnormPosterior a σ η π p y u q n =
      (loadCountPrior π p).real {(q, n)} *
        (multivariateGaussianPDFReal ((a * Real.sqrt (1 - η)) • multinomialToEuclidean n)
            ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ)) y *
          gaussianPDFReal (a * Real.sqrt η * (q : ℝ)) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) u) := by
  rfl

/-- Joint soft-pilot negative log-posterior score `J_η(n) + ℓ_p(totalLoad n)` under pilot energy
fraction `η` (`main.tex` lines 249–253). -/
noncomputable def softPilotObjective {Kmax M : ℕ} (a σ η : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (u : ℝ) (n : Fin M → ℕ) : ℝ :=
  negLogPosterior (a * Real.sqrt (1 - η)) σ π p y n +
    (u - a * Real.sqrt η * (totalLoad n : ℝ)) ^ 2 / (2 * σ ^ 2)

theorem softPilotObjective_def {Kmax M : ℕ} (a σ η : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (u : ℝ) (n : Fin M → ℕ) :
    softPilotObjective a σ η π p y u n =
      negLogPosterior (a * Real.sqrt (1 - η)) σ π p y n +
        (u - a * Real.sqrt η * (totalLoad n : ℝ)) ^ 2 / (2 * σ ^ 2) := by rfl

@[simp, grind =]
theorem softPilotObjective_apply {Kmax M : ℕ} (a σ η : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (u : ℝ) (n : Fin M → ℕ) :
    softPilotObjective a σ η π p y u n =
      negLogPosterior (a * Real.sqrt (1 - η)) σ π p y n +
        (u - a * Real.sqrt η * (totalLoad n : ℝ)) ^ 2 / (2 * σ ^ 2) := by rfl

/-- **Exact Soft-Pilot Posterior Equivalence (`\ref{eq:pilot}`)**: for `σ > 0`, `∀ m, 0 < p_m`,
`0 < π_q`, and `totalLoad n = q`, the joint soft-pilot unnormalized posterior density equals
`(2 π σ²)^(-(M + 1)/2) * exp(-softPilotObjective a σ η π p y u n)`. -/
theorem softPilotUnnormPosterior_eq_const_mul_exp_neg_softPilotObjective {Kmax M : ℕ}
    {a σ : ℝ} (hσ : 0 < σ) (η : ℝ)
    {π : StdSimplex ℝ≥0 (Fin (Kmax + 1))}
    {p : StdSimplex ℝ≥0 (Fin M)} (hp : ∀ m, 0 < p.weights m)
    (y : EuclideanSpace ℝ (Fin M)) (u : ℝ) {q : Fin (Kmax + 1)} (hπq : 0 < π.weights q)
    {n : Fin M → ℕ} (hn : totalLoad n = (q : ℕ)) :
    softPilotUnnormPosterior a σ η π p y u q n =
      (2 * Real.pi * σ ^ 2) ^ (-((M + 1 : ℕ) : ℝ) / 2) *
        Real.exp (-softPilotObjective a σ η π p y u n) := by
  have hdata := jointUnnormPosterior_eq_const_mul_exp_neg_negLogPosterior
    (a := a * Real.sqrt (1 - η)) hσ hp y hπq hn
  have hc : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  have hsqrt_inv :
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ = (2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hc.le, neg_div]
  have hpow :
      (2 * Real.pi * σ ^ 2) ^ (-(M : ℝ) / 2) * (2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 2) =
        (2 * Real.pi * σ ^ 2) ^ (-((M + 1 : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_add hc]; congr 1; push_cast; ring
  rw [softPilotUnnormPosterior_def, ← mul_assoc, ← jointUnnormPosterior_def, hdata,
    gaussianPDFReal_def]
  simp only [NNReal.coe_mk]
  rw [hsqrt_inv, softPilotObjective_apply, hn]
  have hexp :
      Real.exp (-negLogPosterior (a * Real.sqrt (1 - η)) σ π p y n) *
          Real.exp (-(u - a * Real.sqrt η * (q : ℝ)) ^ 2 / (2 * σ ^ 2)) =
        Real.exp (-(negLogPosterior (a * Real.sqrt (1 - η)) σ π p y n +
          (u - a * Real.sqrt η * (q : ℝ)) ^ 2 / (2 * σ ^ 2))) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    (2 * Real.pi * σ ^ 2) ^ (-(M : ℝ) / 2) *
          Real.exp (-negLogPosterior (a * Real.sqrt (1 - η)) σ π p y n) *
        ((2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 2) *
          Real.exp (-(u - a * Real.sqrt η * (q : ℝ)) ^ 2 / (2 * σ ^ 2)))
      = ((2 * Real.pi * σ ^ 2) ^ (-(M : ℝ) / 2) * (2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 2)) *
          (Real.exp (-negLogPosterior (a * Real.sqrt (1 - η)) σ π p y n) *
            Real.exp (-(u - a * Real.sqrt η * (q : ℝ)) ^ 2 / (2 * σ ^ 2))) := by ring
    _ = _ := by rw [hpow, hexp]

/-- Order-reversing equivalence between maximizing `softPilotUnnormPosterior` and minimizing
`softPilotObjective` (`\ref{eq:pilot}`) over supported loads `0 < π_q`. -/
theorem softPilotUnnormPosterior_le_iff_softPilotObjective_le {Kmax M : ℕ}
    {a σ : ℝ} (hσ : 0 < σ) (η : ℝ)
    {π : StdSimplex ℝ≥0 (Fin (Kmax + 1))}
    {p : StdSimplex ℝ≥0 (Fin M)} (hp : ∀ m, 0 < p.weights m)
    (y : EuclideanSpace ℝ (Fin M)) (u : ℝ)
    {q₁ q₂ : Fin (Kmax + 1)} (hπ₁ : 0 < π.weights q₁) (hπ₂ : 0 < π.weights q₂)
    {n₁ n₂ : Fin M → ℕ} (hn₁ : totalLoad n₁ = (q₁ : ℕ)) (hn₂ : totalLoad n₂ = (q₂ : ℕ)) :
    softPilotUnnormPosterior a σ η π p y u q₁ n₁ ≤
        softPilotUnnormPosterior a σ η π p y u q₂ n₂ ↔
      softPilotObjective a σ η π p y u n₂ ≤ softPilotObjective a σ η π p y u n₁ := by
  rw [softPilotUnnormPosterior_eq_const_mul_exp_neg_softPilotObjective hσ η hp y u hπ₁ hn₁,
    softPilotUnnormPosterior_eq_const_mul_exp_neg_softPilotObjective hσ η hp y u hπ₂ hn₂]
  have hC : (0 : ℝ) < (2 * Real.pi * σ ^ 2) ^ (-((M + 1 : ℕ) : ℝ) / 2) := by
    have hbase : 0 < 2 * Real.pi * σ ^ 2 := by positivity
    exact Real.rpow_pos_of_pos hbase _
  rw [mul_le_mul_iff_right₀ hC, Real.exp_le_exp, neg_le_neg_iff]

/-- Order-reversing equivalence between maximizing `softPilotUnnormPosterior` and minimizing
`softPilotObjective` (`\ref{eq:pilot}`) over supported loads `0 < π_q` for any `σ ≠ 0`. -/
theorem softPilotUnnormPosterior_le_iff_softPilotObjective_le_of_ne_zero {Kmax M : ℕ}
    {a σ : ℝ} (hσ : σ ≠ 0) (η : ℝ)
    {π : StdSimplex ℝ≥0 (Fin (Kmax + 1))}
    {p : StdSimplex ℝ≥0 (Fin M)} (hp : ∀ m, 0 < p.weights m)
    (y : EuclideanSpace ℝ (Fin M)) (u : ℝ)
    {q₁ q₂ : Fin (Kmax + 1)} (hπ₁ : 0 < π.weights q₁) (hπ₂ : 0 < π.weights q₂)
    {n₁ n₂ : Fin M → ℕ} (hn₁ : totalLoad n₁ = (q₁ : ℕ)) (hn₂ : totalLoad n₂ = (q₂ : ℕ)) :
    softPilotUnnormPosterior a σ η π p y u q₁ n₁ ≤
        softPilotUnnormPosterior a σ η π p y u q₂ n₂ ↔
      softPilotObjective a σ η π p y u n₂ ≤ softPilotObjective a σ η π p y u n₁ := by
  have h1 := softPilotUnnormPosterior_le_iff_softPilotObjective_le (a := a) (abs_pos.mpr hσ)
    η hp y u hπ₁ hπ₂ hn₁ hn₂
  simpa [softPilotUnnormPosterior_def, softPilotObjective_def, negLogPosterior_def, sq_abs]
    using h1

/-- At zero pilot energy `η = 0`, `softPilotObjective` differs from `negLogPosterior a σ π p y n`
only by the candidate-independent constant `u^2 / (2 σ^2)`. -/
theorem softPilotObjective_zero_eq {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (u : ℝ) (n : Fin M → ℕ) :
    softPilotObjective a σ 0 π p y u n =
      negLogPosterior a σ π p y n + u ^ 2 / (2 * σ ^ 2) := by
  simp [softPilotObjective_apply]

/-- Exact equivalence between minimizing `softPilotObjective` at `η = 0` and minimizing the
pilot-free joint MAP objective `negLogPosterior` (`main.tex` line 253). -/
theorem softPilotObjective_zero_le_iff {Kmax M : ℕ} (a σ : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (u : ℝ) (n₁ n₂ : Fin M → ℕ) :
    softPilotObjective a σ 0 π p y u n₁ ≤ softPilotObjective a σ 0 π p y u n₂ ↔
      negLogPosterior a σ π p y n₁ ≤ negLogPosterior a σ π p y n₂ := by
  rw [softPilotObjective_zero_eq, softPilotObjective_zero_eq, add_le_add_iff_right]

/-- Separable + load-only decomposition of `softPilotObjective`: adding the scalar pilot penalty
`ℓ_p(q)` preserves separable convex structure across all candidate loads `q`. -/
theorem softPilotObjective_eq_separableCost_add {Kmax M : ℕ} (a σ η : ℝ)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (p : StdSimplex ℝ≥0 (Fin M))
    (y : EuclideanSpace ℝ (Fin M)) (u : ℝ) (n : Fin M → ℕ) :
    softPilotObjective a σ η π p y u n =
      Optimization.separableCost (binCost (a * Real.sqrt (1 - η)) σ p y) n +
        (loadPenalty π (∑ m, n m) +
          (u - a * Real.sqrt η * ((∑ m, n m : ℕ) : ℝ)) ^ 2 / (2 * σ ^ 2)) := by
  rw [softPilotObjective_apply, negLogPosterior_eq_separableCost_add_loadPenalty, totalLoad_apply]
  ring

/-- **Joint Soft-Pilot Objective and Posterior Optimality (`\ref{eq:pilot}`)**: for `σ ≠ 0`,
`0 ≤ η ≤ 1`, and `∀ m, 0 < p.weights m`, if `g` is any greedy prefix chain for
`binCost (a * √(1 - η)) σ p y` and `qhat : Fin (Kmax + 1)` with `0 < π.weights qhat` minimizes
`softPilotObjective ... (g q)` over supported loads `{q | 0 < π.weights q}`, then `(qhat, g qhat)`
minimizes `softPilotObjective` and maximizes `softPilotUnnormPosterior` over all
`n : Fin M → ℕ` with `totalLoad n ≤ Kmax` and `0 < priorWeight π (totalLoad n)`. -/
theorem softPilotObjective_greedyPrefixChain_le {Kmax M : ℕ} (a : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) {p : StdSimplex ℝ≥0 (Fin M)}
    (hp : ∀ m, 0 < p.weights m) (y : EuclideanSpace ℝ (Fin M)) (u : ℝ)
    {g : ℕ → Fin M → ℕ}
    (hg : Optimization.IsGreedyPrefixChain (binCost (a * Real.sqrt (1 - η)) σ p y) g)
    {qhat : Fin (Kmax + 1)} (hqhat : 0 < π.weights qhat)
    (hmin : ∀ q : Fin (Kmax + 1), 0 < π.weights q →
      softPilotObjective a σ η π p y u (g (qhat : ℕ)) ≤
        softPilotObjective a σ η π p y u (g (q : ℕ)))
    {n : Fin M → ℕ} (hn_le : totalLoad n ≤ Kmax)
    (hsupp : 0 < priorWeight π (totalLoad n)) :
    totalLoad (g (qhat : ℕ)) = (qhat : ℕ) ∧
      0 < priorWeight π (totalLoad (g (qhat : ℕ))) ∧
      softPilotObjective a σ η π p y u (g (qhat : ℕ)) ≤ softPilotObjective a σ η π p y u n ∧
      softPilotUnnormPosterior a σ η π p y u ⟨totalLoad n, Nat.lt_succ_of_le hn_le⟩ n ≤
        softPilotUnnormPosterior a σ η π p y u qhat (g (qhat : ℕ)) ∧
      (a * Real.sqrt (1 - η)) ^ 2 + (a * Real.sqrt η) ^ 2 = a ^ 2 := by
  have hload_qhat : totalLoad (g (qhat : ℕ)) = (qhat : ℕ) := by
    rw [totalLoad_apply]
    exact hg.sum_eq (qhat : ℕ)
  have hsupp_qhat : 0 < priorWeight π (totalLoad (g (qhat : ℕ))) := by
    rw [hload_qhat, priorWeight_coe]
    exact NNReal.coe_pos.mpr hqhat
  let q : Fin (Kmax + 1) := ⟨totalLoad n, Nat.lt_succ_of_le hn_le⟩
  have hq_pos : 0 < π.weights q := by
    rw [← NNReal.coe_pos, ← priorWeight_coe π q]
    exact hsupp
  have hmono :
      ∀ m, Monotone (Optimization.marginalIncrement (binCost (a * Real.sqrt (1 - η)) σ p y) m) :=
    fun m ↦ (strictMono_marginalIncrement_binCost (a * Real.sqrt (1 - η)) hσ p y m).monotone
  have hsep :
      Optimization.separableCost (binCost (a * Real.sqrt (1 - η)) σ p y) (g (q : ℕ)) ≤
        Optimization.separableCost (binCost (a * Real.sqrt (1 - η)) σ p y) n :=
    Optimization.separableCost_le_of_isGreedyPrefixChain hmono hg (totalLoad_apply n).symm
  have hobj_qn :
      softPilotObjective a σ η π p y u (g (q : ℕ)) ≤ softPilotObjective a σ η π p y u n := by
    rw [softPilotObjective_eq_separableCost_add, softPilotObjective_eq_separableCost_add,
      hg.sum_eq (q : ℕ), ← totalLoad_apply]
    exact add_le_add hsep (by dsimp only [q]; exact le_rfl)
  have hobj :
      softPilotObjective a σ η π p y u (g (qhat : ℕ)) ≤ softPilotObjective a σ η π p y u n :=
    le_trans (hmin q hq_pos) hobj_qn
  have hpost := (softPilotUnnormPosterior_le_iff_softPilotObjective_le_of_ne_zero hσ η hp y u
    hq_pos hqhat rfl hload_qhat).mpr hobj
  have henergy : (a * Real.sqrt (1 - η)) ^ 2 + (a * Real.sqrt η) ^ 2 = a ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hη1), Real.sq_sqrt hη0]
    ring
  exact ⟨hload_qhat, hsupp_qhat, hobj, hpost, henergy⟩

/-- **Existence of Global Soft-Pilot Greedy Optimum (`\ref{eq:pilot}`)**: under `0 < M`, `σ ≠ 0`,
`0 ≤ η ≤ 1`, and `∀ m, 0 < p.weights m`, there exists a supported prefix `qhat : Fin (Kmax + 1)`
of `Optimization.greedyPrefixChain` that globally minimizes `softPilotObjective` and maximizes
`softPilotUnnormPosterior` over all `totalLoad n ≤ Kmax` with `0 < priorWeight π (totalLoad n)`. -/
theorem exists_softPilotObjective_greedyPrefixChain_global_min {Kmax M : ℕ} [NeZero M]
    (a : ℝ) {σ : ℝ} (hσ : σ ≠ 0) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) {p : StdSimplex ℝ≥0 (Fin M)}
    (hp : ∀ m, 0 < p.weights m) (y : EuclideanSpace ℝ (Fin M)) (u : ℝ) :
    let g := Optimization.greedyPrefixChain (binCost (a * Real.sqrt (1 - η)) σ p y)
    (∃ qhat : Fin (Kmax + 1), 0 < π.weights qhat ∧
      totalLoad (g (qhat : ℕ)) = (qhat : ℕ) ∧
      ∀ n : Fin M → ℕ, (hn : totalLoad n ≤ Kmax) → 0 < priorWeight π (totalLoad n) →
        softPilotObjective a σ η π p y u (g (qhat : ℕ)) ≤ softPilotObjective a σ η π p y u n ∧
        softPilotUnnormPosterior a σ η π p y u ⟨totalLoad n, Nat.lt_succ_of_le hn⟩ n ≤
          softPilotUnnormPosterior a σ η π p y u qhat (g (qhat : ℕ))) ∧
      (a * Real.sqrt (1 - η)) ^ 2 + (a * Real.sqrt η) ^ 2 = a ^ 2 := by
  let c := binCost (a * Real.sqrt (1 - η)) σ p y
  let g := Optimization.greedyPrefixChain c
  let φ : ℕ → ℝ := fun q ↦ loadPenalty π q + (u - a * Real.sqrt η * (q : ℝ)) ^ 2 / (2 * σ ^ 2)
  have hmono : ∀ m, Monotone (Optimization.marginalIncrement c m) :=
    fun m ↦ (strictMono_marginalIncrement_binCost (a * Real.sqrt (1 - η)) hσ p y m).monotone
  have hsupp_q : ∃ q ≤ Kmax, 0 < priorWeight π q := by
    obtain ⟨q₀, hq₀⟩ := supportedLoads_nonempty π
    refine ⟨(q₀ : ℕ), Nat.le_of_lt_succ q₀.isLt, ?_⟩
    rw [priorWeight_coe]
    exact NNReal.coe_pos.mpr (Finset.mem_filter.mp hq₀).2
  obtain ⟨qhat, hqK, hPq, hload_qhat, hmin⟩ :=
    Optimization.exists_mem_Iic_isGreedyPrefixChain_global_min
      hmono (Optimization.isGreedyPrefixChain_greedyPrefixChain c) φ Kmax hsupp_q
  let qf : Fin (Kmax + 1) := ⟨qhat, Nat.lt_succ_of_le hqK⟩
  have hqf_pos : 0 < π.weights qf := by
    rw [← NNReal.coe_pos, ← priorWeight_coe π qf]
    exact hPq
  have henergy : (a * Real.sqrt (1 - η)) ^ 2 + (a * Real.sqrt η) ^ 2 = a ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hη1), Real.sq_sqrt hη0]
    ring
  refine ⟨⟨qf, hqf_pos, by rw [totalLoad_apply]; exact hload_qhat, fun n hn hsupp ↦ ?_⟩, henergy⟩
  have hn' : ∑ m, n m ≤ Kmax := by rw [← totalLoad_apply]; exact hn
  have hPn : 0 < priorWeight π (∑ m, n m) := by rw [← totalLoad_apply]; exact hsupp
  have hle_sep := hmin n hn' hPn
  have hobj :
      softPilotObjective a σ η π p y u (g (qf : ℕ)) ≤ softPilotObjective a σ η π p y u n := by
    rw [softPilotObjective_eq_separableCost_add, softPilotObjective_eq_separableCost_add]
    exact hle_sep
  let qn : Fin (Kmax + 1) := ⟨totalLoad n, Nat.lt_succ_of_le hn⟩
  have hqn_pos : 0 < π.weights qn := by
    rw [← NNReal.coe_pos, ← priorWeight_coe π qn]
    exact hsupp
  have hpost := (softPilotUnnormPosterior_le_iff_softPilotObjective_le_of_ne_zero hσ η hp y u
    hqn_pos hqf_pos rfl ((totalLoad_apply _).trans hload_qhat)).mpr hobj
  exact ⟨hobj, hpost⟩

/-- **Global Joint Soft-Pilot Posterior Maximization (`\ref{eq:pilot}`)**: under `0 < σ`,
`0 ≤ η ≤ 1`, and `∀ m, 0 < p.weights m`, any greedy prefix chain `g` evaluated at a supported
minimizer `qhat` of `softPilotObjective` maximizes `softPilotUnnormPosterior` over ALL
`(q, n) : Fin (Kmax + 1) × (Fin M → ℕ)`, including unsupported or load-mismatched candidates,
with exact energy conservation `(a √(1 - η))² + (a √η)² = a²`. -/
theorem softPilotUnnormPosterior_greedyPrefixChain_max {Kmax M : ℕ}
    (a : ℝ) {σ : ℝ} (hσ : 0 < σ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) {p : StdSimplex ℝ≥0 (Fin M)}
    (hp : ∀ m, 0 < p.weights m) (y : EuclideanSpace ℝ (Fin M)) (u : ℝ)
    {g : ℕ → Fin M → ℕ}
    (hg : Optimization.IsGreedyPrefixChain (binCost (a * Real.sqrt (1 - η)) σ p y) g)
    {qhat : Fin (Kmax + 1)} (hqhat : 0 < π.weights qhat)
    (hmin : ∀ q : Fin (Kmax + 1), 0 < π.weights q →
      softPilotObjective a σ η π p y u (g (qhat : ℕ)) ≤
        softPilotObjective a σ η π p y u (g (q : ℕ)))
    (q : Fin (Kmax + 1)) (n : Fin M → ℕ) :
    softPilotUnnormPosterior a σ η π p y u q n ≤
        softPilotUnnormPosterior a σ η π p y u qhat (g (qhat : ℕ)) ∧
      (a * Real.sqrt (1 - η)) ^ 2 + (a * Real.sqrt η) ^ 2 = a ^ 2 := by
  have henergy : (a * Real.sqrt (1 - η)) ^ 2 + (a * Real.sqrt η) ^ 2 = a ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hη1), Real.sq_sqrt hη0]
    ring
  have hload_qhat : totalLoad (g (qhat : ℕ)) = (qhat : ℕ) := by
    rw [totalLoad_apply]
    exact hg.sum_eq (qhat : ℕ)
  have hnonneg : 0 ≤ softPilotUnnormPosterior a σ η π p y u qhat (g (qhat : ℕ)) := by
    rw [softPilotUnnormPosterior_eq_const_mul_exp_neg_softPilotObjective hσ η hp y u hqhat
      hload_qhat]
    positivity
  refine ⟨?_, henergy⟩
  by_cases hload_q : totalLoad n = (q : ℕ)
  · by_cases hπq : π.weights q = 0
    · rw [softPilotUnnormPosterior_def, loadCountPrior_real_singleton,
        show (if totalLoad n = (q : ℕ) then (π.weights q : ℝ) * multinomialWeightReal p.weights n
          else 0) = 0 by simp [hπq], zero_mul]
      exact hnonneg
    · have hπq_pos : 0 < π.weights q := pos_iff_ne_zero.mpr hπq
      have hsupp : 0 < priorWeight π (totalLoad n) := by
        rw [hload_q, priorWeight_coe]
        exact NNReal.coe_pos.mpr hπq_pos
      have hsub := softPilotObjective_greedyPrefixChain_le a hσ.ne' hη0 hη1 π hp y u hg hqhat
        hmin (Nat.le_of_lt_succ (hload_q ▸ q.isLt)) hsupp
      have hfin : (⟨totalLoad n, Nat.lt_succ_of_le (Nat.le_of_lt_succ (hload_q ▸ q.isLt))⟩ :
          Fin (Kmax + 1)) = q := Fin.ext hload_q
      have hpost := hsub.2.2.2.1
      rwa [hfin] at hpost
  · rw [softPilotUnnormPosterior_def, loadCountPrior_real_singleton,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hload_q), zero_mul]
    exact hnonneg

/-- Pairwise pilot separation distance `d_p = (a / σ) * √η` between adjacent loads
(`main.tex` line 273). -/
noncomputable def pilotDistance (a σ η : ℝ) : ℝ :=
  (a / σ) * Real.sqrt η

theorem pilotDistance_def (a σ η : ℝ) :
    pilotDistance a σ η = (a / σ) * Real.sqrt η := by rfl

@[simp, grind =]
theorem pilotDistance_apply (a σ η : ℝ) :
    pilotDistance a σ η = (a / σ) * Real.sqrt η := by rfl

/-- Data and pilot bit-energy-to-noise ratios under energy split `0 ≤ η ≤ 1` (`\ref{eq:pilot}`):
data `ebN0` scales by `1 - η`, pilot `ebN0` scales by `η`, their sum equals `ebN0 a σ k`, and
`0 < ebN0 a σ k` whenever `a ≠ 0` (`σ ≠ 0`, `0 < k`). -/
theorem ebN0_softPilot_data (a : ℝ) {σ : ℝ} (hσ : σ ≠ 0) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {k : ℕ} (hk : 0 < k) :
    ebN0 (a * Real.sqrt (1 - η)) σ k = (1 - η) * ebN0 a σ k ∧
      ebN0 (a * Real.sqrt η) σ k = η * ebN0 a σ k ∧
      ebN0 (a * Real.sqrt (1 - η)) σ k + ebN0 (a * Real.sqrt η) σ k = ebN0 a σ k ∧
      (a ≠ 0 → 0 < ebN0 a σ k) := by
  refine ⟨?_, ?_, ?_, fun ha ↦ ebN0_pos ha hσ hk⟩
  · rw [ebN0_apply, ebN0_apply, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hη1)]
    ring
  · rw [ebN0_apply, ebN0_apply, mul_pow, Real.sq_sqrt hη0]
    ring
  · rw [ebN0_apply, ebN0_apply, ebN0_apply, mul_pow, mul_pow,
      Real.sq_sqrt (sub_nonneg.mpr hη1), Real.sq_sqrt hη0]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hden : 2 * (k : ℝ) * σ ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hk_ne) (pow_ne_zero 2 hσ)
    rw [← add_div]
    exact (div_eq_div_iff hden hden).mpr (by ring)

/-- For adjacent loads `q` and `q + 1` under `0 ≤ a`, `0 < σ`, and `0 ≤ η ≤ 1`, the scalar pilot
channel `U = a √η K + Z_p` (`Z_p ~ N(0, σ²)`) has equiprobable MAP classification error
`ProbabilityTheory.gaussianQ (pilotDistance a σ η / 2)`, with `0 ≤ pilotDistance a σ η ≤ a / σ`
and exact energy conservation `(a √(1 - η))² + (a √η)² = a²` (`main.tex` line 273). -/
theorem pilot_adjacent_load_error_eq_standard_tail {a σ η : ℝ}
    (ha : 0 ≤ a) (hσ : 0 < σ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (q : ℕ) :
    let μ₁ := a * Real.sqrt η * (q : ℝ)
    let μ₂ := a * Real.sqrt η * ((q + 1 : ℕ) : ℝ)
    let thresh := gaussianScaleThreshold μ₁ σ μ₂ σ
    (gaussianReal μ₁ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Ioi thresh) =
        gaussianQ (pilotDistance a σ η / 2) ∧
      (gaussianReal μ₂ (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (Set.Iio thresh) =
        gaussianQ (pilotDistance a σ η / 2) ∧
      0 ≤ pilotDistance a σ η ∧
      pilotDistance a σ η ≤ a / σ ∧
      (a * Real.sqrt (1 - η)) ^ 2 + (a * Real.sqrt η) ^ 2 = a ^ 2 := by
  intro μ₁ μ₂ thresh
  have h1 := gaussianReal_Ioi_gaussianScaleThreshold μ₁ μ₂ hσ hσ
  have h2 := gaussianReal_Iio_gaussianScaleThreshold μ₁ μ₂ hσ hσ
  have harg : (μ₂ - μ₁) / (σ + σ) = pilotDistance a σ η / 2 := by
    dsimp only [μ₁, μ₂]
    rw [pilotDistance_apply, Nat.cast_add, Nat.cast_one]
    field_simp [hσ.ne']
    ring
  rw [harg] at h1 h2
  have hd_nonneg : 0 ≤ pilotDistance a σ η := by
    rw [pilotDistance_apply]
    positivity
  have hsqrt_le : Real.sqrt η ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hη1
  have hd_le : pilotDistance a σ η ≤ a / σ := by
    rw [pilotDistance_apply]
    calc
      a / σ * Real.sqrt η ≤ a / σ * 1 :=
        mul_le_mul_of_nonneg_left hsqrt_le (div_nonneg ha hσ.le)
      _ = a / σ := mul_one _
  have henergy : (a * Real.sqrt (1 - η)) ^ 2 + (a * Real.sqrt η) ^ 2 = a ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hη1), Real.sq_sqrt hη0]
    ring
  refine ⟨?_, ?_, hd_nonneg, hd_le, henergy⟩
  · rw [gaussianQ_eq_measureReal_Ioi]
    exact congrArg ENNReal.toReal h1
  · rw [gaussianQ_eq_measureReal_Ioi]
    exact congrArg ENNReal.toReal h2

/-! ### 4. Load-adaptive empty-bin threshold & support-mismatch bound (Section V.D) -/

/-- Exact load-adaptive threshold for accepting a `(q + 1)`-st pulse in an empty bin (`n m = 0`,
`totalLoad n = q`) under `σ ≠ 0` and uniform messages `p = uniformSimplex (Fin M)`
(`main.tex` lines 278–282). -/
theorem empty_bin_accept_lt_iff {Kmax M : ℕ} [NeZero M] (a : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (π : StdSimplex ℝ≥0 (Fin (Kmax + 1))) (y : EuclideanSpace ℝ (Fin M))
    {m : Fin M} {q : ℕ} (hπq : 0 < priorWeight π q) (hπq1 : 0 < priorWeight π (q + 1))
    {n : Fin M → ℕ} (hnm : n m = 0) (hnq : totalLoad n = q) :
    negLogPosterior a σ π (uniformSimplex (Fin M)) y (Function.update n m 1) <
        negLogPosterior a σ π (uniformSimplex (Fin M)) y n ↔
      Real.log ((M : ℝ) / ((q : ℝ) + 1)) -
          Real.log (priorWeight π (q + 1) / priorWeight π q) <
        (2 * a * y m - a ^ 2) / (2 * σ ^ 2) := by
  have hload_upd : totalLoad (Function.update n m 1) = q + 1 := by
    have herase := Finset.sum_erase_add Finset.univ n (Finset.mem_univ m)
    rw [← totalLoad_apply, hnm, hnq, add_zero] at herase
    rw [totalLoad_apply, Finset.sum_update_of_mem (Finset.mem_univ m),
      Finset.sdiff_singleton_eq_erase, herase]
    omega
  have hsum_diff :
      (∑ i, binCost a σ (uniformSimplex (Fin M)) y i (Function.update n m 1 i)) -
        (∑ i, binCost a σ (uniformSimplex (Fin M)) y i (n i)) =
          binIncrement a σ (uniformSimplex (Fin M)) y m 0 := by
    let f : Fin M → ℝ := fun i ↦ binCost a σ (uniformSimplex (Fin M)) y i (n i)
    have hfun :
        (fun i ↦ binCost a σ (uniformSimplex (Fin M)) y i (Function.update n m 1 i)) =
          Function.update f m (binCost a σ (uniformSimplex (Fin M)) y m 1) := by
      ext i
      by_cases hi : i = m <;> simp [f, hi]
    have herase := Finset.sum_erase_add Finset.univ f (Finset.mem_univ m)
    rw [hfun, Finset.sum_update_of_mem (Finset.mem_univ m), Finset.sdiff_singleton_eq_erase]
    have hinc :=
      marginalIncrement_binCost_eq_binIncrement a σ (uniformSimplex (Fin M)) y m 0
    rw [Optimization.marginalIncrement_apply] at hinc
    have hfm : f m = binCost a σ (uniformSimplex (Fin M)) y m 0 := by
      dsimp only [f]
      rw [hnm]
    change binCost a σ (uniformSimplex (Fin M)) y m 1 + ∑ x ∈ Finset.univ.erase m, f x -
      ∑ i, f i = binIncrement a σ (uniformSimplex (Fin M)) y m 0
    linarith [herase, hinc, hfm]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hqfac_pos : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
  have hfac : ((q + 1).factorial : ℝ) = ((q : ℝ) + 1) * (q.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hunif : ((uniformSimplex (Fin M)).weights m : ℝ) = (M : ℝ)⁻¹ := by
    rw [uniformSimplex_weights_apply, NNReal.coe_inv, Fintype.card_fin, NNReal.coe_natCast]
  have hbin :
      binIncrement a σ (uniformSimplex (Fin M)) y m 0 =
        -(2 * a * y m - a ^ 2) / (2 * σ ^ 2) + Real.log (M : ℝ) := by
    rw [binIncrement_apply, hunif, Real.log_inv]
    simp only [CharP.cast_eq_zero, mul_zero, zero_add, Real.log_one, sub_neg_eq_add]
    have h2σ2 : 2 * σ ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hσ)
    have hquad : (a ^ 2 * 1 - 2 * a * y m) / (2 * σ ^ 2) =
        -(2 * a * y m - a ^ 2) / (2 * σ ^ 2) :=
      (div_eq_div_iff h2σ2 h2σ2).mpr (by ring)
    rw [hquad]
    ring
  have hdiff :
      negLogPosterior a σ π (uniformSimplex (Fin M)) y (Function.update n m 1) -
        negLogPosterior a σ π (uniformSimplex (Fin M)) y n =
          Real.log ((M : ℝ) / ((q : ℝ) + 1)) -
            Real.log (priorWeight π (q + 1) / priorWeight π q) -
            (2 * a * y m - a ^ 2) / (2 * σ ^ 2) := by
    calc
      negLogPosterior a σ π (uniformSimplex (Fin M)) y (Function.update n m 1) -
          negLogPosterior a σ π (uniformSimplex (Fin M)) y n
        = ((∑ i, binCost a σ (uniformSimplex (Fin M)) y i (Function.update n m 1 i)) -
            (∑ i, binCost a σ (uniformSimplex (Fin M)) y i (n i))) -
            (Real.log (priorWeight π (q + 1)) - Real.log (priorWeight π q)) -
            (Real.log (((q + 1).factorial : ℝ)) - Real.log (q.factorial : ℝ)) := by
          rw [negLogPosterior_def]
          dsimp only
          rw [hload_upd, hnq]
          ring
      _ = Real.log ((M : ℝ) / ((q : ℝ) + 1)) -
            Real.log (priorWeight π (q + 1) / priorWeight π q) -
            (2 * a * y m - a ^ 2) / (2 * σ ^ 2) := by
          rw [hsum_diff, hbin, hfac, Real.log_mul hq1_pos.ne' hqfac_pos.ne',
            Real.log_div hπq1.ne' hπq.ne', Real.log_div hM_pos.ne' hq1_pos.ne']
          ring
  constructor
  · intro hlt
    linarith [sub_lt_zero.mpr hlt, hdiff]
  · intro hgt
    exact sub_lt_zero.mp (by linarith [hdiff, hgt])

/-- Universal load-difference lower bound on $\ell_1$ count discrepancy:
`|totalLoad n - totalLoad nhat| ≤ ∑ m, |n m - nhat m|`. -/
theorem abs_totalLoad_sub_le_sum_abs_sub {M : ℕ} (n nhat : Fin M → ℕ) :
    |(totalLoad n : ℝ) - (totalLoad nhat : ℝ)| ≤ ∑ m, |(n m : ℝ) - (nhat m : ℝ)| := by
  have heq : (totalLoad n : ℝ) - (totalLoad nhat : ℝ) = ∑ m, ((n m : ℝ) - (nhat m : ℝ)) := by
    simp only [totalLoad_apply, Nat.cast_sum, Finset.sum_sub_distrib]
  rw [heq]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Universal load-difference lower bound on `halfL1Error`:
`|totalLoad n - totalLoad nhat| / 2 ≤ halfL1Error n nhat`. -/
theorem abs_totalLoad_sub_div_two_le_halfL1Error {M : ℕ} (n nhat : Fin M → ℕ) :
    |(totalLoad n : ℝ) - (totalLoad nhat : ℝ)| / 2 ≤ halfL1Error n nhat := by
  rw [halfL1Error_apply]
  exact div_le_div_of_nonneg_right (abs_totalLoad_sub_le_sum_abs_sub n nhat) (by norm_num)

/-- Universal support-mismatch lower bound on `normalizedCountError` (`main.tex` line 285):
whenever `0 < totalLoad n`,
`|totalLoad n - totalLoad nhat| / (2 * totalLoad n) ≤ normalizedCountError n nhat`. -/
theorem abs_totalLoad_sub_div_two_mul_le_normalizedCountError {M : ℕ}
    {n nhat : Fin M → ℕ} (hpos : 0 < totalLoad n) :
    |(totalLoad n : ℝ) - (totalLoad nhat : ℝ)| / (2 * (totalLoad n : ℝ)) ≤
      normalizedCountError n nhat := by
  rw [normalizedCountError_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hpos.ne')]
  have h1 :
      |(totalLoad n : ℝ) - (totalLoad nhat : ℝ)| / (2 * (totalLoad n : ℝ)) =
        (|(totalLoad n : ℝ) - (totalLoad nhat : ℝ)| / 2) / (totalLoad n : ℝ) := by
    ring
  rw [h1]
  exact div_le_div_of_nonneg_right (abs_totalLoad_sub_div_two_le_halfL1Error n nhat)
    (Nat.cast_nonneg _)

/-- Specialization of the support-mismatch lower bound to true load `30` when the decoder
restricts to `{25, 35}`: `C ≥ 5 / (2 * 30) = 1 / 12` (`main.tex` line 285). -/
theorem normalizedCountError_ge_one_twelfth_of_support_mismatch_thirty {M : ℕ}
    {n nhat : Fin M → ℕ} (hn : totalLoad n = 30)
    (hnhat : totalLoad nhat = 25 ∨ totalLoad nhat = 35) :
    (5 : ℝ) / (2 * 30) ≤ normalizedCountError n nhat ∧
      (1 : ℝ) / 12 ≤ normalizedCountError n nhat := by
  have hpos : 0 < totalLoad n := by omega
  have hlb := abs_totalLoad_sub_div_two_mul_le_normalizedCountError (nhat := nhat) hpos
  rw [hn] at hlb
  have habs : |((30 : ℕ) : ℝ) - (totalLoad nhat : ℝ)| = 5 := by
    rcases hnhat with h25 | h35
    · rw [h25]
      norm_num
    · rw [h35]
      norm_num
  rw [habs] at hlb
  norm_num at hlb ⊢
  exact hlb

end Papers.arxiv_2610_20389
