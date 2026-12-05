module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sucheol Lee, Donghwan Kim, "Accelerated
   Algorithms for Stochastic Monotone Inclusions with Fixed Queries", arXiv:2609.35631,
   https://arxiv.org/abs/2609.35631. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2609_35631.NoisyBinarySearch
public import Papers.arxiv_2609_35631.VRAFStream

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 5 Impossibility Theorem and Fixed-Query Logarithmic Lower Bound

Formalization in Lean with standard axioms of Section 5 and Appendix C of
*Accelerated Algorithms for Stochastic Monotone Inclusions with Fixed Queries*
(`arXiv:2609.35631`):

1. **General adaptive repeated-query stochastic oracle model and fixed-query methods**:
   `AdaptiveOracleAlgo`, `runOracleTranscript`, `runOracleOutput`, `IsMeasurableOracleAlgo`,
   and `FixedQueryMethod`, together with a constructive instantiation `vrafFixedQueryMethod`
   (and `vrafExactOracleAlgo`) matching `vrafZ` query-for-query.
2. **1D hard family connection**: connecting `hardMeanOp`, `hardSampleOp`, `hardZero`, and
   `hardSampleLaw` to `IsMonotoneLipschitzInclusion`, `IsUnbiasedBoundedOracle`, and
   `IsMeanSquareLipschitzNoise`, and deriving the $\Omega(M^2 \log M)$ residual query lower bound
   `hard_family_query_lower_bound`.
3. **2D lifted hard family and simultaneous-optimality impossibility**: lifting to
   `EuclideanSpace ℝ (Fin 2)` via $(F_Z(x), 3u)$ ($L = L_\Delta = 3$, $D = 1$, $\sigma = 1/M$),
   reducing 2D adaptive queries to 1D adaptive queries, and proving
   `impossibility_simultaneous_optimality`.
4. **Fixed-query logarithmic barrier**: `no_sublogarithmic_fixed_query_rate` ruling out
   $O(L^2 D^2 / N^2 + \sigma^2 \log^p N / N)$ for every $0 \le p < 1$, and its universe-polymorphic
   Hilbert-space companion `no_sublogarithmic_universal_fixed_query_rate`.

## Main declarations

- `Papers.arxiv_2609_35631.AdaptiveOracleAlgo`, `runOracleTranscript`, `runOracleOutput`,
  `IsMeasurableOracleAlgo`, `FixedQueryMethod`
- `Papers.arxiv_2609_35631.vrafExactOracleAlgo`, `runOracleOutput_vrafExactOracleAlgo`,
  `vrafFixedQueryMethod`, `runOracleOutput_vrafFixedQueryMethod`
- `Papers.arxiv_2609_35631.hard_family_parameters`, `hard_family_query_lower_bound`
- `Papers.arxiv_2609_35631.liftedSampleOp`, `liftedMeanOp`, `liftedZero`,
  `lifted_family_isMonotoneLipschitzInclusion`, `lifted_family_lipschitz_sharp`,
  `lifted_family_isUnbiasedBoundedOracle`, `lifted_family_isMeanSquareLipschitzNoise`,
  `lifted_residual_query_lower_bound`
- `Papers.arxiv_2609_35631.impossibility_simultaneous_optimality`,
  `impossibility_simultaneous_optimality_bochner`,
  `no_sublogarithmic_fixed_query_rate`, `no_sublogarithmic_fixed_query_rate_bochner`,
  `no_sublogarithmic_universal_fixed_query_rate`

## Source correspondence

- `main.tex` (Section 2 lines 303–334; Section 5 lines 583–689):
  `FixedQueryMethod`, `\label{lb:thm:main}`, `\label{lb:cor:fixed-query}`.
- `appendices/acceleration_barrier_proof.tex` (lines 1–233):
  `\label{lb:lem:parameters}`, `\label{lb:lem:hard-lower-bound}`, 2D lifting, and proofs of
  `\label{lb:thm:main}` and `\label{lb:cor:fixed-query}`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace MeasureTheory NNReal ProbabilityTheory

namespace Papers.arxiv_2609_35631

/-! ### 1. Adaptive Repeated-Query Stochastic Oracle Algorithms and Fixed-Query Methods -/

section OracleAlgorithms

/-- An adaptive randomized `Q`-query stochastic oracle algorithm over state space `H` with internal
randomness space `R`. At step `t`, given randomness `r : R` and previous `t` oracle outputs, it
adaptively selects a sample index `s : ℕ` (allowing fresh or previously queried samples) and query
point `x : H`. After `Q` queries, it outputs a final point in `H`. -/
structure AdaptiveOracleAlgo (H : Type*) (Q : ℕ) (R : Type*) where
  /-- Adaptive sample-index and query-point selector at step `t` given randomness and transcript. -/
  query : ∀ t : Fin Q, R → (Fin t.1 → H) → ℕ × H
  /-- Final output estimator after all `Q` oracle queries. -/
  output : R → (Fin Q → H) → H

/-- Execute an `AdaptiveOracleAlgo` for `t ≤ Q` steps against stochastic oracle `Fξ` on sample
sequence `ξ : ℕ → Ξ` with internal randomness `r : R`. -/
def runOracleTranscript {Ξ H R : Type*} {Q : ℕ}
    (alg : AdaptiveOracleAlgo H Q R) (Fξ : Ξ → H → H) (r : R) (ξ : ℕ → Ξ) :
    ∀ t : ℕ, t ≤ Q → (Fin t → H)
  | 0, _ => Fin.elim0
  | t + 1, ht =>
    let hist := runOracleTranscript alg Fξ r ξ t (Nat.le_of_succ_le ht)
    let q := alg.query ⟨t, ht⟩ r hist
    Fin.snoc hist (Fξ (ξ q.1) q.2)

/-- Stepwise definitional equation for `runOracleTranscript`. -/
theorem runOracleTranscript_def {Ξ H R : Type*} {Q : ℕ}
    (alg : AdaptiveOracleAlgo H Q R) (Fξ : Ξ → H → H) (r : R) (ξ : ℕ → Ξ) :
    ∀ (t : ℕ) (ht : t ≤ Q),
      runOracleTranscript alg Fξ r ξ t ht =
        match t, ht with
        | 0, _ => Fin.elim0
        | m + 1, hm =>
          let hist := runOracleTranscript alg Fξ r ξ m (Nat.le_of_succ_le hm)
          let q := alg.query ⟨m, hm⟩ r hist
          Fin.snoc hist (Fξ (ξ q.1) q.2)
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- Initial empty transcript `runOracleTranscript alg Fξ r ξ 0 ht = Fin.elim0`. -/
@[simp, grind =] theorem runOracleTranscript_zero {Ξ H R : Type*} {Q : ℕ}
    (alg : AdaptiveOracleAlgo H Q R) (Fξ : Ξ → H → H) (r : R) (ξ : ℕ → Ξ) (ht : 0 ≤ Q) :
    runOracleTranscript alg Fξ r ξ 0 ht = Fin.elim0 := rfl

/-- One-step recurrence for `runOracleTranscript`. -/
@[simp, grind =] theorem runOracleTranscript_succ {Ξ H R : Type*} {Q : ℕ}
    (alg : AdaptiveOracleAlgo H Q R) (Fξ : Ξ → H → H) (r : R) (ξ : ℕ → Ξ)
    (t : ℕ) (ht : t + 1 ≤ Q) :
    runOracleTranscript alg Fξ r ξ (t + 1) ht =
      let hist := runOracleTranscript alg Fξ r ξ t (Nat.le_of_succ_le ht)
      let q := alg.query ⟨t, ht⟩ r hist
      Fin.snoc hist (Fξ (ξ q.1) q.2) := rfl

private lemma runOracleTranscript_cast {Ξ H R : Type*} {Q : ℕ}
    (alg : AdaptiveOracleAlgo H Q R) (Fξ : Ξ → H → H) (r : R) (ξ : ℕ → Ξ) :
    ∀ {s t : ℕ} (hst : s ≤ t) (ht : t ≤ Q) (i : Fin s),
      runOracleTranscript alg Fξ r ξ t ht ⟨i.1, lt_of_lt_of_le i.2 hst⟩ =
        runOracleTranscript alg Fξ r ξ s (hst.trans ht) i
  | _, 0, hst, _, i => False.elim (Nat.not_lt_zero i.1 (lt_of_lt_of_le i.2 hst))
  | s, t + 1, hst, ht, i => by
    rcases eq_or_lt_of_le hst with rfl | hlt
    · rfl
    · have hst' : s ≤ t := Nat.le_of_lt_succ hlt
      rw [runOracleTranscript_succ, show (⟨i.1, lt_of_lt_of_le i.2 hst⟩ : Fin (t + 1)) =
          (⟨i.1, lt_of_lt_of_le i.2 hst'⟩ : Fin t).castSucc from rfl, Fin.snoc_castSucc]
      exact runOracleTranscript_cast alg Fξ r ξ hst' (Nat.le_of_succ_le ht) i

/-- Final output of an `AdaptiveOracleAlgo` after `Q` queries against `Fξ`, `r`, and `ξ`. -/
def runOracleOutput {Ξ H R : Type*} {Q : ℕ}
    (alg : AdaptiveOracleAlgo H Q R) (Fξ : Ξ → H → H) (r : R) (ξ : ℕ → Ξ) : H :=
  alg.output r (runOracleTranscript alg Fξ r ξ Q le_rfl)

/-- Definitional unfolding of `runOracleOutput`. -/
theorem runOracleOutput_def {Ξ H R : Type*} {Q : ℕ}
    (alg : AdaptiveOracleAlgo H Q R) (Fξ : Ξ → H → H) (r : R) (ξ : ℕ → Ξ) :
    runOracleOutput alg Fξ r ξ = alg.output r (runOracleTranscript alg Fξ r ξ Q le_rfl) := rfl

/-- Joint measurability of an adaptive oracle algorithm's query maps and output map. -/
def IsMeasurableOracleAlgo {H : Type*} [MeasurableSpace H] {Q : ℕ} {R : Type*}
    [MeasurableSpace R] (alg : AdaptiveOracleAlgo H Q R) : Prop :=
  (∀ t : Fin Q, Measurable fun p : R × (Fin t.1 → H) ↦ alg.query t p.1 p.2) ∧
    Measurable fun p : R × (Fin Q → H) ↦ alg.output p.1 p.2

/-- Definitional unfolding of `IsMeasurableOracleAlgo`. -/
theorem isMeasurableOracleAlgo_def {H : Type*} [MeasurableSpace H] {Q : ℕ} {R : Type*}
    [MeasurableSpace R] (alg : AdaptiveOracleAlgo H Q R) :
    IsMeasurableOracleAlgo alg ↔
      (∀ t : Fin Q, Measurable fun p : R × (Fin t.1 → H) ↦ alg.query t p.1 p.2) ∧
        Measurable fun p : R × (Fin Q → H) ↦ alg.output p.1 p.2 := Iff.rfl

/-- Unfolding characterization of `IsMeasurableOracleAlgo`. -/
@[grind =] theorem isMeasurableOracleAlgo_iff {H : Type*} [MeasurableSpace H] {Q : ℕ} {R : Type*}
    [MeasurableSpace R] {alg : AdaptiveOracleAlgo H Q R} :
    IsMeasurableOracleAlgo alg ↔
      (∀ t : Fin Q, Measurable fun p : R × (Fin t.1 → H) ↦ alg.query t p.1 p.2) ∧
        Measurable fun p : R × (Fin Q → H) ↦ alg.output p.1 p.2 := Iff.rfl

private lemma measurable_uncurry_of_isSeparablyJointlyStronglyMeasurable
    {Ξ H : Type*} [mΞ : MeasurableSpace Ξ] [NormedAddCommGroup H]
    [mH : MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {Fξ : Ξ → H → H} (hFξ : IsSeparablyJointlyStronglyMeasurable Fξ) :
    Measurable (Function.uncurry Fξ) := by
  have hsm : @StronglyMeasurable (Ξ × (Set.univ : Set H)) H _
      (mΞ.prod (borel (Set.univ : Set H))) (fun p ↦ Fξ p.1 p.2.1) :=
    hFξ Set.univ (TopologicalSpace.isSeparable_univ_iff.2 inferInstance)
  have hmeas_sub : @Measurable (Ξ × (Set.univ : Set H)) H
      (mΞ.prod Subtype.instMeasurableSpace) mH (fun p ↦ Fξ p.1 p.2.1) := by
    rw [← (Subtype.borelSpace (· ∈ (Set.univ : Set H))).measurable_eq.symm]; exact hsm.measurable
  exact hmeas_sub.comp (measurable_fst.prodMk
    (measurable_snd.subtype_mk : Measurable fun p : Ξ × H ↦ (⟨p.2, Set.mem_univ p.2⟩ : Set.univ)))

/-- Measurability of `p ↦ runOracleTranscript alg Fξ p.1 p.2 t ht` on separable Borel Hilbert
spaces. -/
theorem measurable_runOracleTranscript {Ξ H R : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [MeasurableSpace R] {Fξ : Ξ → H → H} (hFξ : IsSeparablyJointlyStronglyMeasurable Fξ)
    {Q : ℕ} {alg : AdaptiveOracleAlgo H Q R} (halg : IsMeasurableOracleAlgo alg) :
    ∀ (t : ℕ) (ht : t ≤ Q),
      Measurable fun p : R × (ℕ → Ξ) ↦ runOracleTranscript alg Fξ p.1 p.2 t ht
  | 0, _ => measurable_const
  | t + 1, ht => by
    have ih := measurable_runOracleTranscript hFξ halg t (Nat.le_of_succ_le ht)
    let t' : Fin Q := ⟨t, ht⟩
    have hq := (halg.1 t').comp (measurable_fst.prodMk ih)
    have hsel : Measurable fun p : R × (ℕ → Ξ) ↦
        p.2 (alg.query t' p.1 (runOracleTranscript alg Fξ p.1 p.2 t
          (Nat.le_of_succ_le ht))).1 := by
      intro s hs
      have hpre : (fun p : R × (ℕ → Ξ) ↦ p.2 (alg.query t' p.1
            (runOracleTranscript alg Fξ p.1 p.2 t (Nat.le_of_succ_le ht))).1) ⁻¹' s =
          ⋃ k : ℕ, {p : R × (ℕ → Ξ) |
            (alg.query t' p.1 (runOracleTranscript alg Fξ p.1 p.2 t
              (Nat.le_of_succ_le ht))).1 = k} ∩
            ((Set.univ : Set R) ×ˢ {ξ : ℕ → Ξ | ξ k ∈ s}) := by
        ext ⟨r, ξ⟩; simp [Set.mem_iUnion]
      rw [hpre]
      exact MeasurableSet.iUnion fun k ↦ MeasurableSet.inter
        ((measurable_fst.comp hq) (measurableSet_singleton k))
        (MeasurableSet.univ.prod ((measurable_pi_apply k) hs))
    have hval : Measurable fun p : R × (ℕ → Ξ) ↦
        Fξ (p.2 (alg.query t' p.1 (runOracleTranscript alg Fξ p.1 p.2 t
          (Nat.le_of_succ_le ht))).1)
          (alg.query t' p.1 (runOracleTranscript alg Fξ p.1 p.2 t
            (Nat.le_of_succ_le ht))).2 :=
      (measurable_uncurry_of_isSeparablyJointlyStronglyMeasurable hFξ).comp
        (hsel.prodMk (measurable_snd.comp hq))
    refine measurable_pi_iff.2 fun i ↦ ?_
    cases i using Fin.lastCases with
    | last => simpa [runOracleTranscript_succ, t'] using hval
    | cast u =>
      simp only [runOracleTranscript_succ, Fin.snoc_castSucc]
      exact (measurable_pi_apply u).comp ih

/-- Measurability of `p ↦ runOracleOutput alg Fξ p.1 p.2` on separable Borel Hilbert spaces. -/
theorem measurable_runOracleOutput {Ξ H R : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [MeasurableSpace R] {Fξ : Ξ → H → H} (hFξ : IsSeparablyJointlyStronglyMeasurable Fξ)
    {Q : ℕ} {alg : AdaptiveOracleAlgo H Q R} (halg : IsMeasurableOracleAlgo alg) :
    Measurable fun p : R × (ℕ → Ξ) ↦ runOracleOutput alg Fξ p.1 p.2 :=
  halg.2.comp (measurable_fst.prodMk (measurable_runOracleTranscript hFξ halg Q le_rfl))

/-- A fixed-query stochastic iterative method over Hilbert space `H`: there is a constant
`queriesPerIter : ℕ` depending only on the method such that running for horizon `N` uses at most
`queriesPerIter * N` oracle queries, uniformly over all maximally monotone operators `A`, initial
points `z₀`, parameters `(L, D, σ, LΔ)`, and horizons `N`. -/
structure FixedQueryMethod (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] where
  /-- Constant number of stochastic oracle queries per iteration. -/
  queriesPerIter : ℕ
  /-- Internal randomness space of the method. -/
  R : Type*
  /-- Measurable space structure on the internal randomness space `R`. -/
  [measR : MeasurableSpace R]
  /-- Probability distribution on the internal randomness space `R`. -/
  μR : Measure R
  /-- Probability measure instance for `μR`. -/
  [probR : IsProbabilityMeasure μR]
  /-- Adaptive oracle algorithm executed for horizon `N` with at most `queriesPerIter * N`
  queries. -/
  stepAlgo : (A : H → Set H) → H → ℝ → ℝ → ℝ → ℝ → (N : ℕ) →
    AdaptiveOracleAlgo H (queriesPerIter * N) R
  measurable_stepAlgo : ∀ [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (A : H → Set H) (_hA : MonotoneOperator.IsMaximalMonotone A)
    (z₀ : H) (L D σ LΔ : ℝ) (_hL : 0 < L) (_hD : 0 < D) (_hσ : 0 ≤ σ) (_hLΔ : 0 ≤ LΔ)
    (N : ℕ), IsMeasurableOracleAlgo (stepAlgo A z₀ L D σ LΔ N)

scoped[Papers.arxiv_2609_35631] attribute [instance]
  FixedQueryMethod.measR FixedQueryMethod.probR

/-! ### 2. Constructive Instantiation of VRAF as a Fixed-Query Method -/

section VRAFOracleInstantiation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Replay the VRAF state `(z_k, v_k)` purely from the initial point `z₀`, resolvent access to
`A`, parameter schedules `(α, β, γ)`, and the first `2 * k + 1` oracle evaluations. -/
noncomputable def vrafReplay (A : H → Set H) (α β γ : ℕ → ℝ) (z₀ : H) :
    (k : ℕ) → (Fin (2 * k + 1) → H) → H × H
  | 0, obs => (z₀, obs 0)
  | k + 1, obs =>
    let obsPrev : Fin (2 * k + 1) → H := fun i ↦ obs ⟨i.1, by omega⟩
    let (zk, vk) := vrafReplay A α β γ z₀ k obsPrev
    let zk1 := MonotoneOperator.resolvent A (α k) ((1 - β k) • zk + β k • z₀ - α k • vk)
    let vk1 := obs ⟨2 * k + 2, by omega⟩ + (1 - γ (k + 1)) • (vk - obs ⟨2 * k + 1, by omega⟩)
    (zk1, vk1)

/-- Base case of `vrafReplay`. -/
@[simp, grind =] theorem vrafReplay_zero (A : H → Set H) (α β γ : ℕ → ℝ) (z₀ : H)
    (obs : Fin 1 → H) : vrafReplay A α β γ z₀ 0 obs = (z₀, obs 0) := rfl

/-- Step case of `vrafReplay`. -/
theorem vrafReplay_succ (A : H → Set H) (α β γ : ℕ → ℝ) (z₀ : H) (k : ℕ)
    (obs : Fin (2 * (k + 1) + 1) → H) :
    vrafReplay A α β γ z₀ (k + 1) obs =
      let obsPrev : Fin (2 * k + 1) → H := fun i ↦ obs ⟨i.1, by omega⟩
      let (zk, vk) := vrafReplay A α β γ z₀ k obsPrev
      let zk1 := MonotoneOperator.resolvent A (α k) ((1 - β k) • zk + β k • z₀ - α k • vk)
      let vk1 := obs ⟨2 * k + 2, by omega⟩ + (1 - γ (k + 1)) • (vk - obs ⟨2 * k + 1, by omega⟩)
      (zk1, vk1) := rfl

/-- Query index and query point issued by VRAF at oracle query step `t < Q`. -/
noncomputable def vrafQueryAt (A : H → Set H) (z₀ : H) (L LΔ : ℝ) (N Q : ℕ)
    (t : Fin Q) (obs : Fin t.1 → H) : ℕ × H :=
  let α := vrafAlpha (effectiveLip L LΔ)
  if ht0 : t.1 = 0 then (0, z₀)
  else if hbound : t.1 < 2 * N + 1 then
    let k := (t.1 - 1) / 2
    let obsK : Fin (2 * k + 1) → H := fun i ↦ obs ⟨i.1, by omega⟩
    let st := vrafReplay A α vrafBeta vrafGamma z₀ k obsK
    if t.1 % 2 = 1 then (k + 1, st.1)
    else
      (k + 1, MonotoneOperator.resolvent A (α k)
        ((1 - vrafBeta k) • st.1 + vrafBeta k • z₀ - α k • st.2))
  else (0, z₀)

private lemma vrafQueryAt_zero (A : H → Set H) (z₀ : H) (L LΔ : ℝ) (N Q : ℕ) (h0 : 0 < Q)
    (obs : Fin 0 → H) : vrafQueryAt A z₀ L LΔ N Q ⟨0, h0⟩ obs = (0, z₀) := by
  simp [vrafQueryAt]

private lemma vrafReplay_eq_of_eq {A : H → Set H} {α β γ : ℕ → ℝ} {z₀ : H} {m k t : ℕ}
    (hm : m = k) (hm1 : 2 * m + 1 ≤ t) (hk1 : 2 * k + 1 ≤ t) (obs : Fin t → H) :
    vrafReplay A α β γ z₀ m (fun i ↦ obs ⟨i.1, lt_of_lt_of_le i.2 hm1⟩) =
      vrafReplay A α β γ z₀ k (fun i ↦ obs ⟨i.1, lt_of_lt_of_le i.2 hk1⟩) := by
  subst hm; rfl

private lemma vrafQueryAt_odd (A : H → Set H) (z₀ : H) (L LΔ : ℝ) {N Q k : ℕ}
    (hk : k < N) (ht : 2 * k + 1 < Q) (obs : Fin (2 * k + 1) → H) :
    vrafQueryAt A z₀ L LΔ N Q ⟨2 * k + 1, ht⟩ obs =
      (k + 1, (vrafReplay A (vrafAlpha (effectiveLip L LΔ)) vrafBeta vrafGamma z₀ k obs).1) := by
  dsimp only [vrafQueryAt]
  rw [dite_eq_right (by omega), dite_eq_left (by omega), ite_eq_left (by omega)]
  have hm : (2 * k + 1 - 1) / 2 = k := by omega
  have hrep := vrafReplay_eq_of_eq (A := A) (α := vrafAlpha (effectiveLip L LΔ))
    (β := vrafBeta) (γ := vrafGamma) (z₀ := z₀) hm (by omega) le_rfl obs
  refine Prod.ext (by omega) ?_
  simpa using congrArg Prod.fst hrep

private lemma vrafQueryAt_even (A : H → Set H) (z₀ : H) (L LΔ : ℝ) {N Q k : ℕ}
    (hk : k < N) (ht : 2 * k + 2 < Q) (obs : Fin (2 * k + 2) → H) :
    vrafQueryAt A z₀ L LΔ N Q ⟨2 * k + 2, ht⟩ obs =
      let α := vrafAlpha (effectiveLip L LΔ)
      let st := vrafReplay A α vrafBeta vrafGamma z₀ k (fun i ↦ obs ⟨i.1, by omega⟩)
      (k + 1, MonotoneOperator.resolvent A (α k)
        ((1 - vrafBeta k) • st.1 + vrafBeta k • z₀ - α k • st.2)) := by
  dsimp only [vrafQueryAt]
  rw [dite_eq_right (by omega), dite_eq_left (by omega), ite_eq_right (by omega)]
  have hm : (2 * k + 2 - 1) / 2 = k := by omega
  have hrep := vrafReplay_eq_of_eq (A := A) (α := vrafAlpha (effectiveLip L LΔ))
    (β := vrafBeta) (γ := vrafGamma) (z₀ := z₀) hm (by omega) (by omega) obs
  refine Prod.ext (by omega) ?_
  change MonotoneOperator.resolvent A (vrafAlpha (effectiveLip L LΔ) ((2 * k + 2 - 1) / 2))
      ((1 - vrafBeta ((2 * k + 2 - 1) / 2)) • (vrafReplay A (vrafAlpha (effectiveLip L LΔ))
          vrafBeta vrafGamma z₀ ((2 * k + 2 - 1) / 2) _).1 +
        vrafBeta ((2 * k + 2 - 1) / 2) • z₀ -
      vrafAlpha (effectiveLip L LΔ) ((2 * k + 2 - 1) / 2) •
        (vrafReplay A (vrafAlpha (effectiveLip L LΔ)) vrafBeta vrafGamma z₀
          ((2 * k + 2 - 1) / 2) _).2) = _
  rw [hrep, hm]

omit [InnerProductSpace ℝ H] in
private lemma continuous_pi_restrict {m n : ℕ} (hmn : m ≤ n) :
    Continuous fun (obs : Fin n → H) (i : Fin m) ↦ obs ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ :=
  continuous_pi fun i ↦ @continuous_apply (Fin n) (fun _ ↦ H) _ ⟨i.1, lt_of_lt_of_le i.2 hmn⟩

variable [CompleteSpace H]

private lemma continuous_vrafReplay {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {α : ℕ → ℝ} (hα : ∀ k, 0 < α k) (β γ : ℕ → ℝ) (z₀ : H) :
    ∀ k : ℕ, Continuous (vrafReplay A α β γ z₀ k)
  | 0 => continuous_const.prodMk (@continuous_apply (Fin 1) (fun _ ↦ H) _ 0)
  | k + 1 => by
    have ih := continuous_vrafReplay hA hα β γ z₀ k
    have hprev := ih.comp (continuous_pi_restrict (H := H) (by omega : 2 * k + 1 ≤ 2 * (k + 1) + 1))
    have hres := (hA.isFirmlyNonexpansive_resolvent (hα k)).lipschitzWith_one.continuous
    have hconst : Continuous fun _ : Fin (2 * (k + 1) + 1) → H ↦ β k • z₀ := continuous_const
    have hzk1 := hres.comp
      (((hprev.fst.const_smul (1 - β k)).add hconst).sub (hprev.snd.const_smul (α k)))
    have hvk1 := (@continuous_apply (Fin (2 * (k + 1) + 1)) (fun _ ↦ H) _
        ⟨2 * k + 2, by omega⟩).add
      ((hprev.snd.sub (@continuous_apply (Fin (2 * (k + 1) + 1)) (fun _ ↦ H) _
        ⟨2 * k + 1, by omega⟩)).const_smul (1 - γ (k + 1)))
    exact hzk1.prodMk hvk1

private lemma measurable_vrafQueryAt [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (z₀ : H) {L LΔ : ℝ} (hL : 0 < L) (N Q : ℕ) (t : Fin Q) :
    Measurable fun obs : Fin t.1 → H ↦ vrafQueryAt A z₀ L LΔ N Q t obs := by
  have hα := vrafAlpha_pos (effectiveLip_pos_of_pos_left hL LΔ)
  dsimp only [vrafQueryAt]
  split_ifs with ht0 hbound hodd
  · exact measurable_const
  · set k := (t.1 - 1) / 2
    have hcont := (continuous_vrafReplay hA hα vrafBeta vrafGamma z₀ k).fst.comp
      (continuous_pi_restrict (H := H) (by omega : 2 * k + 1 ≤ t.1))
    exact measurable_const.prodMk hcont.measurable
  · set k := (t.1 - 1) / 2
    have hprev := (continuous_vrafReplay hA hα vrafBeta vrafGamma z₀ k).comp
      (continuous_pi_restrict (H := H) (by omega : 2 * k + 1 ≤ t.1))
    have hres := (hA.isFirmlyNonexpansive_resolvent (hα k)).lipschitzWith_one.continuous
    have hconst : Continuous fun _ : Fin t.1 → H ↦ vrafBeta k • z₀ := continuous_const
    have hcont := hres.comp (((hprev.fst.const_smul (1 - vrafBeta k)).add hconst).sub
      (hprev.snd.const_smul (vrafAlpha (effectiveLip L LΔ) k)))
    exact measurable_const.prodMk hcont.measurable
  · exact measurable_const

/-- Exact `(2 * N + 1)`-query black-box `AdaptiveOracleAlgo` implementing `N` iterations of VRAF. -/
noncomputable def vrafExactOracleAlgo (A : H → Set H) (z₀ : H) (L LΔ : ℝ) (N : ℕ) :
    AdaptiveOracleAlgo H (2 * N + 1) Unit where
  query t _ obs := vrafQueryAt A z₀ L LΔ N (2 * N + 1) t obs
  output _ obs :=
    (vrafReplay A (vrafAlpha (effectiveLip L LΔ)) vrafBeta vrafGamma z₀ N obs).1

/-- Padded `(3 * N)`-query black-box `AdaptiveOracleAlgo` implementing `N` iterations of VRAF
(returning `z₀` with `0` queries when `N = 0`). -/
noncomputable def vrafPaddedOracleAlgo (A : H → Set H) (z₀ : H) (L LΔ : ℝ) (N : ℕ) :
    AdaptiveOracleAlgo H (3 * N) Unit where
  query t _ obs := vrafQueryAt A z₀ L LΔ N (3 * N) t obs
  output _ obs :=
    if _ : N = 0 then z₀
    else (vrafReplay A (vrafAlpha (effectiveLip L LΔ)) vrafBeta vrafGamma z₀ N
      (fun i ↦ obs ⟨i.1, by omega⟩)).1

omit [CompleteSpace H] in
private lemma vrafReplay_runOracleTranscript {Ξ : Type*} (A : H → Set H)
    (Fξ : Ξ → H → H) (z₀ : H) (L LΔ : ℝ) (ξ : ℕ → Ξ) {N Q : ℕ} (hQ : 2 * N + 1 ≤ Q)
    (alg : AdaptiveOracleAlgo H Q Unit)
    (hquery : ∀ (t : Fin Q) (obs : Fin t.1 → H),
      alg.query t () obs = vrafQueryAt A z₀ L LΔ N Q t obs) :
    ∀ (k : ℕ) (hk : k ≤ N),
      vrafReplay A (vrafAlpha (effectiveLip L LΔ)) vrafBeta vrafGamma z₀ k
          (fun i ↦ runOracleTranscript alg Fξ () ξ (2 * k + 1) (by omega) ⟨i.1, i.2⟩) =
        vrafState A Fξ (vrafAlpha (effectiveLip L LΔ)) vrafBeta vrafGamma z₀ ξ k
  | 0, _ => by
    rw [vrafReplay_zero, vrafState_zero]; refine Prod.ext rfl ?_
    change runOracleTranscript alg Fξ () ξ (0 + 1) (by omega) (Fin.last 0) = Fξ (ξ 0) z₀
    rw [runOracleTranscript_succ, Fin.snoc_last, hquery, vrafQueryAt_zero]
  | k + 1, hk => by
    have ih := vrafReplay_runOracleTranscript A Fξ z₀ L LΔ ξ hQ alg hquery k (Nat.le_of_succ_le hk)
    let α := vrafAlpha (effectiveLip L LΔ)
    let obs : Fin (2 * (k + 1) + 1) → H :=
      fun i ↦ runOracleTranscript alg Fξ () ξ (2 * (k + 1) + 1) (by omega) ⟨i.1, i.2⟩
    have hprev : (fun i : Fin (2 * k + 1) ↦ obs ⟨i.1, by omega⟩) = fun i : Fin (2 * k + 1) ↦
        runOracleTranscript alg Fξ () ξ (2 * k + 1) (by omega) ⟨i.1, i.2⟩ := by
      ext i; exact runOracleTranscript_cast alg Fξ () ξ (by omega) (by omega) i
    have hst : vrafReplay A α vrafBeta vrafGamma z₀ k (fun i ↦ obs ⟨i.1, by omega⟩) =
        vrafState A Fξ α vrafBeta vrafGamma z₀ ξ k := by rw [hprev]; exact ih
    have hq1 : obs ⟨2 * k + 1, by omega⟩ =
        Fξ (ξ (k + 1)) (vrafZ A Fξ α vrafBeta vrafGamma z₀ ξ k) := by
      have hcast := runOracleTranscript_cast alg Fξ () ξ (s := 2 * k + 2)
        (t := 2 * (k + 1) + 1) (by omega) (by omega) ⟨2 * k + 1, by omega⟩
      dsimp only [obs]; rw [hcast]
      change runOracleTranscript alg Fξ () ξ ((2 * k + 1) + 1) (by omega) (Fin.last _) = _
      rw [runOracleTranscript_succ, Fin.snoc_last, hquery, vrafQueryAt_odd A z₀ L LΔ hk]
      exact congrArg (fun p ↦ Fξ (ξ (k + 1)) p.1) ih
    have hq2 : obs ⟨2 * k + 2, by omega⟩ =
        Fξ (ξ (k + 1)) (vrafZ A Fξ α vrafBeta vrafGamma z₀ ξ (k + 1)) := by
      dsimp only [obs]
      change runOracleTranscript alg Fξ () ξ ((2 * k + 2) + 1) (by omega) (Fin.last _) = _
      rw [runOracleTranscript_succ, Fin.snoc_last, hquery, vrafQueryAt_even A z₀ L LΔ hk]
      have hprev2 : (fun i : Fin (2 * k + 1) ↦
          runOracleTranscript alg Fξ () ξ (2 * k + 2) (by omega) ⟨i.1, by omega⟩) = fun i ↦
          runOracleTranscript alg Fξ () ξ (2 * k + 1) (by omega) ⟨i.1, i.2⟩ := by
        ext i; exact runOracleTranscript_cast alg Fξ () ξ (by omega) (by omega) i
      change Fξ (ξ (k + 1)) (MonotoneOperator.resolvent A (α k) _) = _
      rw [hprev2, ih, vrafZ_succ]; rfl
    rw [vrafReplay_succ, vrafState_succ]
    change (let st := vrafReplay A α vrafBeta vrafGamma z₀ k (fun i ↦ obs ⟨i.1, by omega⟩);
      let zk1 := MonotoneOperator.resolvent A (α k) ((1 - vrafBeta k) • st.1 + vrafBeta k • z₀ -
        α k • st.2);
      let vk1 := obs ⟨2 * k + 2, by omega⟩ + (1 - vrafGamma (k + 1)) •
        (st.2 - obs ⟨2 * k + 1, by omega⟩);
      (zk1, vk1)) = _
    rw [hst, hq1, hq2]; rfl

omit [CompleteSpace H] in
/-- Exact query-for-query agreement between `vrafExactOracleAlgo` (`2 * N + 1` oracle queries) and
`vrafZ` on any Hilbert space `H` and stochastic oracle `Fξ`. -/
theorem runOracleOutput_vrafExactOracleAlgo {Ξ : Type*} (A : H → Set H) (Fξ : Ξ → H → H)
    (z₀ : H) (L LΔ : ℝ) (ξ : ℕ → Ξ) (N : ℕ) :
    runOracleOutput (vrafExactOracleAlgo A z₀ L LΔ N) Fξ () ξ =
      vrafZ A Fξ (vrafAlpha (effectiveLip L LΔ)) vrafBeta vrafGamma z₀ ξ N := by
  rw [runOracleOutput_def]
  change (vrafReplay A (vrafAlpha (effectiveLip L LΔ)) vrafBeta vrafGamma z₀ N
    (runOracleTranscript (vrafExactOracleAlgo A z₀ L LΔ N) Fξ () ξ (2 * N + 1) le_rfl)).1 = _
  exact congrArg Prod.fst (vrafReplay_runOracleTranscript A Fξ z₀ L LΔ ξ le_rfl
    (vrafExactOracleAlgo A z₀ L LΔ N) (fun _ _ ↦ rfl) N le_rfl)

end VRAFOracleInstantiation

/-- Constructive instantiation of `FixedQueryMethod` by VRAF (with `queriesPerIter = 3`, covering
the `2 * N + 1 ≤ 3 * N` oracle queries for every horizon `N ≥ 1`). -/
noncomputable def vrafFixedQueryMethod (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : FixedQueryMethod H where
  queriesPerIter := 3; R := Unit; μR := Measure.dirac ()
  stepAlgo A z₀ L _D _σ LΔ N := vrafPaddedOracleAlgo A z₀ L LΔ N
  measurable_stepAlgo A hA z₀ L _D _σ LΔ hL _hD _hσ _hLΔ N := by
    refine ⟨fun t ↦ (measurable_vrafQueryAt hA z₀ hL N (3 * N) t).comp measurable_snd, ?_⟩
    dsimp only [vrafPaddedOracleAlgo]
    split_ifs with hN
    · exact measurable_const
    · have hcont := (continuous_vrafReplay hA (vrafAlpha_pos (effectiveLip_pos_of_pos_left hL LΔ))
          vrafBeta vrafGamma z₀ N).fst.comp
        (continuous_pi_restrict (H := H) (by omega : 2 * N + 1 ≤ 3 * N))
      exact hcont.measurable.comp measurable_snd

/-- Query-for-query agreement between `vrafFixedQueryMethod` and `vrafZ` for every horizon `N`. -/
theorem runOracleOutput_vrafFixedQueryMethod {H Ξ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H → Set H) (Fξ : Ξ → H → H)
    (z₀ : H) (L D σ LΔ : ℝ) (ξ : ℕ → Ξ) (N : ℕ) :
    runOracleOutput ((vrafFixedQueryMethod H).stepAlgo A z₀ L D σ LΔ N) Fξ () ξ =
      vrafZ A Fξ (vrafAlpha (effectiveLip L LΔ)) vrafBeta vrafGamma z₀ ξ N := by
  change runOracleOutput (vrafPaddedOracleAlgo A z₀ L LΔ N) Fξ () ξ = _; rw [runOracleOutput_def]
  change (if _ : N = 0 then z₀ else (vrafReplay A (vrafAlpha (effectiveLip L LΔ)) vrafBeta
    vrafGamma z₀ N (fun i ↦ runOracleTranscript (vrafPaddedOracleAlgo A z₀ L LΔ N) Fξ () ξ
      (3 * N) le_rfl ⟨i.1, by omega⟩)).1) = _
  split_ifs with hN
  · subst hN; rfl
  · have h3 : 2 * N + 1 ≤ 3 * N := by omega
    have hcast : (fun i : Fin (2 * N + 1) ↦ runOracleTranscript (vrafPaddedOracleAlgo A z₀ L LΔ N)
        Fξ () ξ (3 * N) le_rfl ⟨i.1, by omega⟩) = fun i : Fin (2 * N + 1) ↦
        runOracleTranscript (vrafPaddedOracleAlgo A z₀ L LΔ N) Fξ () ξ (2 * N + 1) h3 i := by
      ext i; exact runOracleTranscript_cast _ Fξ () ξ h3 le_rfl i
    rw [hcast]
    exact congrArg Prod.fst (vrafReplay_runOracleTranscript A Fξ z₀ L LΔ ξ h3
      (vrafPaddedOracleAlgo A z₀ L LΔ N) (fun _ _ ↦ rfl) N le_rfl)

end OracleAlgorithms

/-! ### 3. Connection of the 1D Hard Family to `ProblemSetting` -/

section HardFamily1D

/-- Monotonicity, Lipschitz continuity (`L = 1 / (2 * M)`), and initial distance bound (`D = 1`)
for the 1D hard mean operator `hardMeanOp M j` with `A = MonotoneOperator.ofFun 0` and `z₀ = 0`. -/
theorem hard_family_isMonotoneLipschitzInclusion (M : ℕ) (j : Fin M) :
    IsMonotoneLipschitzInclusion (hardMeanOp M j) (MonotoneOperator.ofFun (0 : ℝ → ℝ)) 0
      (hardZero M j) (1 / (2 * (M : ℝ))) 1 := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast j.pos
  refine ⟨by positivity, one_pos, inner_hardMeanOp_sub_nonneg M j,
    lipschitzWith_hardMeanOp M j, MonotoneOperator.isMaximalMonotone_zero, ?_, ?_⟩
  · rw [mem_zeroSet_inclusionOp_ofFun_zero_iff, hardMeanOp_eq_zero_iff]
  · simpa [Real.norm_eq_abs] using abs_zero_sub_hardZero_le_one M j

/-- Uniqueness of the zero of `hardMeanOp M j`:
`{x : ℝ | hardMeanOp M j x = 0} = {hardZero M j}`. -/
theorem hard_family_unique_zero (M : ℕ) (j : Fin M) :
    {x : ℝ | hardMeanOp M j x = 0} = {hardZero M j} := by ext x; exact hardMeanOp_eq_zero_iff M j x

/-- Unbiasedness and variance bound (`σ = 1 / M`) for `hardSampleOp M` under
`hardSampleLaw M j`. -/
theorem hard_family_isUnbiasedBoundedOracle (M : ℕ) (j : Fin M) :
    IsUnbiasedBoundedOracle (hardSampleLaw M j) (hardMeanOp M j) (hardSampleOp M)
      (1 / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast j.pos
  refine ⟨by positivity,
    stronglyMeasurable_uncurry_on_separable_of_secondCountable (measurable_uncurry_hardSampleOp M),
    fun x ↦ (memLp_two_iff_integrable_sq_norm
      (Measurable.of_discrete.aestronglyMeasurable)).mpr Integrable.of_finite,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · simp_rw [oracleNoise_apply]
    rw [integral_sub Integrable.of_finite (integrable_const _), integral_hardSampleOp,
      integral_const, probReal_univ, one_smul, sub_self]
  · simp_rw [oracleNoise_apply, Real.norm_eq_abs, sq_abs]
    rw [show (1 / (M : ℝ)) ^ 2 = 1 / (M : ℝ) ^ 2 by ring]
    exact integral_sq_sub_hardMeanOp_le M j x

/-- Mean-square Lipschitz stochastic noise bound (`L_Δ = 3`) for `hardSampleOp M` under
`hardSampleLaw M j`. -/
theorem hard_family_isMeanSquareLipschitzNoise (M : ℕ) (j : Fin M) :
    IsMeanSquareLipschitzNoise (hardSampleLaw M j) (hardMeanOp M j) (hardSampleOp M) 3 := by
  refine ⟨by norm_num, fun x y ↦ ?_⟩
  simp_rw [oracleNoise_apply, Real.norm_eq_abs, sq_abs]
  simpa [show (3 : ℝ) ^ 2 = 9 by norm_num] using integral_sq_hardNoise_sub_le M j x y

/-- Combined parameter summary for the 1D hard family (`L = 1 / (2 * M)`, `D = 1`, `σ = 1 / M`,
`L_Δ = 3`). -/
theorem hard_family_parameters (M : ℕ) (j : Fin M) :
    IsMonotoneLipschitzInclusion (hardMeanOp M j) (MonotoneOperator.ofFun (0 : ℝ → ℝ)) 0
        (hardZero M j) (1 / (2 * (M : ℝ))) 1 ∧
      {x : ℝ | hardMeanOp M j x = 0} = {hardZero M j} ∧
      IsUnbiasedBoundedOracle (hardSampleLaw M j) (hardMeanOp M j) (hardSampleOp M)
        (1 / (M : ℝ)) ∧
      IsMeanSquareLipschitzNoise (hardSampleLaw M j) (hardMeanOp M j) (hardSampleOp M) 3 :=
  ⟨hard_family_isMonotoneLipschitzInclusion M j, hard_family_unique_zero M j,
    hard_family_isUnbiasedBoundedOracle M j, hard_family_isMeanSquareLipschitzNoise M j⟩

/-- Embed a measurable `AdaptiveOracleAlgo ℝ Q R` directly into `AdaptiveRealOracleAlgo Q R ℝ`. -/
def toRealOracleAlgo {Q : ℕ} {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveOracleAlgo ℝ Q R) (halg : IsMeasurableOracleAlgo alg) :
    AdaptiveRealOracleAlgo Q R ℝ where
  query := alg.query; measurable_query := halg.1
  estimate := alg.output; measurable_estimate := halg.2

private lemma oracleTranscript_toRealOracleAlgo (M : ℕ) {Q : ℕ} {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveOracleAlgo ℝ Q R) (halg : IsMeasurableOracleAlgo alg)
    (r : R) (Z : MatrixSpace M) : ∀ (t : ℕ) (ht : t ≤ Q),
      oracleTranscript M (toRealOracleAlgo alg halg) r Z t ht =
        runOracleTranscript alg (hardSampleOp M) r Z t ht
  | 0, _ => Subsingleton.elim _ _
  | t + 1, ht => by
    have ih := oracleTranscript_toRealOracleAlgo M alg halg r Z t (Nat.le_of_succ_le ht)
    ext i
    cases i using Fin.lastCases with
    | last =>
      change (Fin.snoc (α := fun _ ↦ ℝ) (oracleTranscript M _ r Z t _) _) (Fin.last t) = _
      rw [Fin.snoc_last, runOracleTranscript_succ, Fin.snoc_last, ih]; rfl
    | cast u =>
      change (Fin.snoc (α := fun _ ↦ ℝ) (oracleTranscript M _ r Z t _) _) u.castSucc = _
      rw [Fin.snoc_castSucc, runOracleTranscript_succ, Fin.snoc_castSucc, ih]

private lemma oracleOutput_toRealOracleAlgo (M : ℕ) {Q : ℕ} {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveOracleAlgo ℝ Q R) (halg : IsMeasurableOracleAlgo alg)
    (r : R) (Z : MatrixSpace M) :
    oracleOutput M (toRealOracleAlgo alg halg) r Z = runOracleOutput alg (hardSampleOp M) r Z := by
  change (toRealOracleAlgo alg halg).estimate r (oracleTranscript M _ r Z Q le_rfl) = _
  rw [oracleTranscript_toRealOracleAlgo]; rfl

private lemma integrable_and_integral_le_of_lintegral_ofReal_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ ω, 0 ≤ f ω) {ε : ℝ} (hε : 0 ≤ ε)
    (hle : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal ε) :
    Integrable f μ ∧ ∫ ω, f ω ∂μ ≤ ε := by
  have hint : Integrable f μ := ⟨hf_meas.aestronglyMeasurable, by
    rw [HasFiniteIntegral]
    have heq : (fun ω ↦ ‖f ω‖ₑ) = fun ω ↦ ENNReal.ofReal (f ω) := funext fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn ω)]
    exact heq ▸ hle.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf_nn)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hε).1 hle

private lemma lintegral_edistResidual_ofFun_zero_le_of_bochner {Ω H : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup H]
    {F : H → H} {out : Ω → H} {b : ℝ}
    (hint : Integrable (fun ω ↦ residual F (MonotoneOperator.ofFun 0) (out ω) ^ 2) μ)
    (hboch : ∫ ω, residual F (MonotoneOperator.ofFun 0) (out ω) ^ 2 ∂μ ≤ b) :
    ∫⁻ ω, edistResidual F (MonotoneOperator.ofFun 0) (out ω) ^ 2 ∂μ ≤ ENNReal.ofReal b := by
  have heq : (fun ω ↦ edistResidual F (MonotoneOperator.ofFun 0) (out ω) ^ 2) =
      fun ω ↦ ENNReal.ofReal (residual F (MonotoneOperator.ofFun 0) (out ω) ^ 2) := funext fun ω ↦
    by rw [edistResidual_ofFun_zero, residual_ofFun_zero, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hboch

/-- 1D hard-family residual query lower bound (extended Lebesgue integral form): for `M ≥ 16`,
any measurable `Q`-query adaptive algorithm achieving expected squared residual
`≤ 1 / (256 * M ^ 4)` uniformly over `j : Fin M` requires `M ^ 2 * Real.log M ≤ Q` queries. -/
theorem hard_family_query_lower_bound {M Q : ℕ} (hM : 16 ≤ M)
    {R : Type*} [MeasurableSpace R] (μR : Measure R) [IsProbabilityMeasure μR]
    (alg : AdaptiveOracleAlgo ℝ Q R) (halg : IsMeasurableOracleAlgo alg)
    (hres : ∀ j : Fin M,
      ∫⁻ p : R × (ℕ → Fin (M + 1) → Bool),
        edistResidual (hardMeanOp M j) (MonotoneOperator.ofFun (0 : ℝ → ℝ))
          (runOracleOutput alg (hardSampleOp M) p.1 p.2) ^ 2
        ∂(μR.prod (Measure.infinitePi fun _ ↦ hardSampleLaw M j)) ≤
        ENNReal.ofReal (1 / (256 * (M : ℝ) ^ 4))) :
    (M : ℝ) ^ 2 * Real.log (M : ℝ) ≤ (Q : ℝ) := by
  refine hard_residual_query_lower_bound hM μR (toRealOracleAlgo alg halg) fun j ↦ ?_
  have hout := measurable_runOracleOutput
    (stronglyMeasurable_uncurry_on_separable_of_secondCountable (measurable_uncurry_hardSampleOp M))
    halg
  have hmeas : Measurable fun p : R × MatrixSpace M ↦
      (hardMeanOp M j (runOracleOutput alg (hardSampleOp M) p.1 p.2)) ^ 2 :=
    ((lipschitzWith_hardMeanOp M j).continuous.measurable.comp hout).pow_const 2
  have hle : ∫⁻ p : R × MatrixSpace M,
      ENNReal.ofReal ((hardMeanOp M j (runOracleOutput alg (hardSampleOp M) p.1 p.2)) ^ 2)
      ∂(μR.prod (matrixLaw M j)) ≤ ENNReal.ofReal (1 / (256 * (M : ℝ) ^ 4)) := by
    refine (lintegral_mono fun p ↦ ?_).trans (hres j)
    rw [edistResidual_ofFun_zero, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  simpa only [oracleOutput_toRealOracleAlgo] using
    (integrable_and_integral_le_of_lintegral_ofReal_le hmeas (fun _ ↦ sq_nonneg _)
      (by positivity) hle).2

/-- Bochner integral form of `hard_family_query_lower_bound`. -/
theorem hard_family_query_lower_bound_bochner {M Q : ℕ} (hM : 16 ≤ M)
    {R : Type*} [MeasurableSpace R] (μR : Measure R) [IsProbabilityMeasure μR]
    (alg : AdaptiveOracleAlgo ℝ Q R) (halg : IsMeasurableOracleAlgo alg)
    (hint : ∀ j : Fin M, Integrable (fun p : R × (ℕ → Fin (M + 1) → Bool) ↦
      residual (hardMeanOp M j) (MonotoneOperator.ofFun (0 : ℝ → ℝ))
        (runOracleOutput alg (hardSampleOp M) p.1 p.2) ^ 2)
      (μR.prod (Measure.infinitePi fun _ ↦ hardSampleLaw M j)))
    (hres : ∀ j : Fin M,
      ∫ p : R × (ℕ → Fin (M + 1) → Bool),
        residual (hardMeanOp M j) (MonotoneOperator.ofFun (0 : ℝ → ℝ))
          (runOracleOutput alg (hardSampleOp M) p.1 p.2) ^ 2
        ∂(μR.prod (Measure.infinitePi fun _ ↦ hardSampleLaw M j)) ≤
        1 / (256 * (M : ℝ) ^ 4)) :
    (M : ℝ) ^ 2 * Real.log (M : ℝ) ≤ (Q : ℝ) :=
  hard_family_query_lower_bound hM μR alg halg fun j ↦
    lintegral_edistResidual_ofFun_zero_le_of_bochner (hint j) (hres j)

end HardFamily1D

/-! ### 4. 2D Lifted Hard Family and Simultaneous-Optimality Impossibility -/

section Lifted2DFamily

/-- Lifted 2D stochastic sample operator $\widetilde{F}_Z(x, u) = (F_Z(x), 3u)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def liftedSampleOp (M : ℕ) (z : Fin (M + 1) → Bool)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![hardSampleOp M z (p 0), 3 * p 1]

/-- Definitional unfolding of `liftedSampleOp`. -/
theorem liftedSampleOp_def (M : ℕ) (z : Fin (M + 1) → Bool) (p : EuclideanSpace ℝ (Fin 2)) :
    liftedSampleOp M z p = WithLp.toLp 2 ![hardSampleOp M z (p 0), 3 * p 1] := rfl

/-- First coordinate of `liftedSampleOp`. -/
@[simp, grind =] theorem liftedSampleOp_apply_zero (M : ℕ) (z : Fin (M + 1) → Bool)
    (p : EuclideanSpace ℝ (Fin 2)) : liftedSampleOp M z p 0 = hardSampleOp M z (p 0) := rfl

/-- Second coordinate of `liftedSampleOp`. -/
@[simp, grind =] theorem liftedSampleOp_apply_one (M : ℕ) (z : Fin (M + 1) → Bool)
    (p : EuclideanSpace ℝ (Fin 2)) : liftedSampleOp M z p 1 = 3 * p 1 := rfl

/-- Lifted 2D mean monotone operator $\widetilde{F}_j(x, u) = (F_j(x), 3u)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def liftedMeanOp (M : ℕ) (j : Fin M)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![hardMeanOp M j (p 0), 3 * p 1]

/-- Definitional unfolding of `liftedMeanOp`. -/
theorem liftedMeanOp_def (M : ℕ) (j : Fin M) (p : EuclideanSpace ℝ (Fin 2)) :
    liftedMeanOp M j p = WithLp.toLp 2 ![hardMeanOp M j (p 0), 3 * p 1] := rfl

/-- First coordinate of `liftedMeanOp`. -/
@[simp, grind =] theorem liftedMeanOp_apply_zero (M : ℕ) (j : Fin M)
    (p : EuclideanSpace ℝ (Fin 2)) : liftedMeanOp M j p 0 = hardMeanOp M j (p 0) := rfl

/-- Second coordinate of `liftedMeanOp`. -/
@[simp, grind =] theorem liftedMeanOp_apply_one (M : ℕ) (j : Fin M)
    (p : EuclideanSpace ℝ (Fin 2)) : liftedMeanOp M j p 1 = 3 * p 1 := rfl

/-- Unique zero $\widetilde{x}_j^\star = (x_j^\star, 0)$ of `liftedMeanOp M j`. -/
noncomputable def liftedZero (M : ℕ) (j : Fin M) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![hardZero M j, 0]

/-- Definitional unfolding of `liftedZero`. -/
theorem liftedZero_def (M : ℕ) (j : Fin M) :
    liftedZero M j = WithLp.toLp 2 ![hardZero M j, 0] := rfl

/-- First coordinate of `liftedZero`. -/
@[simp, grind =]
theorem liftedZero_apply_zero (M : ℕ) (j : Fin M) : liftedZero M j 0 = hardZero M j := rfl

/-- Second coordinate of `liftedZero`. -/
@[simp, grind =]
theorem liftedZero_apply_one (M : ℕ) (j : Fin M) : liftedZero M j 1 = 0 := rfl

private lemma euclideanSpace_fin2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma euclideanSpace_fin2_inner (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma liftedMeanOp_eq_zero_iff (M : ℕ) (j : Fin M) (p : EuclideanSpace ℝ (Fin 2)) :
    liftedMeanOp M j p = 0 ↔ p = liftedZero M j := by
  rw [WithLp.ext_iff, funext_iff, Fin.forall_fin_two, WithLp.ext_iff, funext_iff,
    Fin.forall_fin_two]
  change (liftedMeanOp M j p 0 = 0 ∧ liftedMeanOp M j p 1 = 0) ↔
    (p 0 = liftedZero M j 0 ∧ p 1 = liftedZero M j 1)
  simp only [liftedMeanOp_apply_zero, liftedMeanOp_apply_one, liftedZero_apply_zero,
    liftedZero_apply_one, hardMeanOp_eq_zero_iff]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, by linarith⟩⟩

/-- Unique zero set `{p | liftedMeanOp M j p = 0} = {liftedZero M j}`. -/
theorem lifted_family_unique_zero (M : ℕ) (j : Fin M) :
    {p : EuclideanSpace ℝ (Fin 2) | liftedMeanOp M j p = 0} = {liftedZero M j} := by
  ext p; exact liftedMeanOp_eq_zero_iff M j p

/-- Monotonicity, `3`-Lipschitz continuity, and initial distance bound `D = 1` for the lifted 2D
hard family with `A = MonotoneOperator.ofFun 0` and `z₀ = 0`. -/
theorem lifted_family_isMonotoneLipschitzInclusion (M : ℕ) (j : Fin M) :
    IsMonotoneLipschitzInclusion (liftedMeanOp M j)
      (MonotoneOperator.ofFun (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
      0 (liftedZero M j) 3 1 := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast j.pos
  refine ⟨by norm_num, one_pos, ?_, ?_, MonotoneOperator.isMaximalMonotone_zero, ?_, ?_⟩
  · intro p q; rw [euclideanSpace_fin2_inner]
    change (liftedMeanOp M j p 0 - liftedMeanOp M j q 0) * (p 0 - q 0) +
        (liftedMeanOp M j p 1 - liftedMeanOp M j q 1) * (p 1 - q 1) ≥ 0
    simp only [liftedMeanOp_apply_zero, liftedMeanOp_apply_one]
    exact add_nonneg (hardMeanOp_sub_mul_sub_nonneg M j (p 0) (q 0))
      (by nlinarith [sq_nonneg (p 1 - q 1)])
  · rw [lipschitzWith_iff_dist_le_mul]; intro p q
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal 3 (by norm_num)]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [euclideanSpace_fin2_norm_sq, mul_pow, euclideanSpace_fin2_norm_sq]
    change (liftedMeanOp M j p 0 - liftedMeanOp M j q 0) ^ 2 +
        (liftedMeanOp M j p 1 - liftedMeanOp M j q 1) ^ 2 ≤
      3 ^ 2 * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)
    simp only [liftedMeanOp_apply_zero, liftedMeanOp_apply_one]
    have hcoeff : 1 / (2 * (M : ℝ)) ≤ 3 :=
      (div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)).trans (by norm_num)
    have habs := (abs_hardMeanOp_sub_le M j (p 0) (q 0)).trans
      (mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _))
    have hsq1 : (hardMeanOp M j (p 0) - hardMeanOp M j (q 0)) ^ 2 ≤ 9 * (p 0 - q 0) ^ 2 := by
      rw [← sq_abs (hardMeanOp M j (p 0) - hardMeanOp M j (q 0)), ← sq_abs (p 0 - q 0)]
      exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring)
    nlinarith [sq_nonneg (p 1 - q 1)]
  · rw [mem_zeroSet_inclusionOp_ofFun_zero_iff, liftedMeanOp_eq_zero_iff]
  · refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [euclideanSpace_fin2_norm_sq, one_pow]
    change (0 - liftedZero M j 0) ^ 2 + (0 - liftedZero M j 1) ^ 2 ≤ 1
    simp only [liftedZero_apply_zero, liftedZero_apply_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    rw [← sq_abs (0 - hardZero M j)]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_zero_sub_hardZero_le_one M j) 2).trans_eq
      (one_pow 2)

/-- Exact Lipschitz sharpness of `liftedMeanOp M j`: the Lipschitz constant `L = 3` is attained. -/
theorem lifted_family_lipschitz_sharp (M : ℕ) (j : Fin M) :
    ∃ p q : EuclideanSpace ℝ (Fin 2), p ≠ q ∧
      ‖liftedMeanOp M j p - liftedMeanOp M j q‖ = 3 * ‖p - q‖ := by
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  refine ⟨p, q, fun h ↦ by have h1 := congrArg (· 1) h; norm_num [p, q] at h1,
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_⟩
  rw [euclideanSpace_fin2_norm_sq, mul_pow, euclideanSpace_fin2_norm_sq]
  change (liftedMeanOp M j p 0 - liftedMeanOp M j q 0) ^ 2 +
      (liftedMeanOp M j p 1 - liftedMeanOp M j q 1) ^ 2 =
    3 ^ 2 * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)
  simp only [liftedMeanOp_apply_zero, liftedMeanOp_apply_one]
  change (hardMeanOp M j 0 - hardMeanOp M j 0) ^ 2 + (3 * 1 - 3 * 0) ^ 2 =
    3 ^ 2 * ((0 - 0) ^ 2 + (1 - 0) ^ 2)
  ring

private lemma continuous_liftedSampleOp (M : ℕ) (z : Fin (M + 1) → Bool) :
    Continuous (liftedSampleOp M z) := by
  have hpi : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦
      ![hardSampleOp M z (p 0), 3 * p 1] :=
    continuous_pi fun i ↦ by
      fin_cases i
      · exact (lipschitzWith_hardSampleOp M z).continuous.comp (PiLp.continuous_apply 2 _ 0)
      · exact continuous_const.mul (PiLp.continuous_apply 2 _ 1)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp hpi

private lemma oracleNoise_lifted (M : ℕ) (j : Fin M) (z : Fin (M + 1) → Bool)
    (p : EuclideanSpace ℝ (Fin 2)) :
    oracleNoise (liftedMeanOp M j) (liftedSampleOp M) z p =
      (oracleNoise (hardMeanOp M j) (hardSampleOp M) z (p 0)) •
        (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) := by
  ext i
  fin_cases i <;> simp [oracleNoise_apply, liftedSampleOp_apply_zero, liftedMeanOp_apply_zero,
    liftedSampleOp_apply_one, liftedMeanOp_apply_one]

/-- Unbiasedness and variance bound (`σ = 1 / M`) for `liftedSampleOp M` under
`hardSampleLaw M j`. -/
theorem lifted_family_isUnbiasedBoundedOracle (M : ℕ) (j : Fin M) :
    IsUnbiasedBoundedOracle (hardSampleLaw M j) (liftedMeanOp M j) (liftedSampleOp M)
      (1 / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast j.pos
  have hmeas : Measurable (Function.uncurry (liftedSampleOp M)) :=
    measurable_from_prod_countable_right fun z ↦ (continuous_liftedSampleOp M z).measurable
  refine ⟨by positivity,
    stronglyMeasurable_uncurry_on_separable_of_secondCountable hmeas,
    fun p ↦ (memLp_two_iff_integrable_sq_norm
      (Measurable.of_discrete.aestronglyMeasurable)).mpr Integrable.of_finite,
    fun p ↦ ?_, fun p ↦ ?_⟩
  · simp_rw [oracleNoise_lifted, integral_smul_const,
      (hard_family_isUnbiasedBoundedOracle M j).2.2.2.1 (p 0), zero_smul]
  · have hnorm_sq : ∀ z, ‖oracleNoise (liftedMeanOp M j) (liftedSampleOp M) z p‖ ^ 2 =
        ‖oracleNoise (hardMeanOp M j) (hardSampleOp M) z (p 0)‖ ^ 2 := fun z ↦ by
      rw [oracleNoise_lifted, norm_smul, mul_pow]
      have he1 : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
        rw [euclideanSpace_fin2_norm_sq]; norm_num
      rw [he1, mul_one]
    simp_rw [hnorm_sq]; exact (hard_family_isUnbiasedBoundedOracle M j).2.2.2.2 (p 0)

/-- Mean-square Lipschitz noise bound (`L_Δ = 3`) for `liftedSampleOp M` under
`hardSampleLaw M j`. -/
theorem lifted_family_isMeanSquareLipschitzNoise (M : ℕ) (j : Fin M) :
    IsMeanSquareLipschitzNoise (hardSampleLaw M j) (liftedMeanOp M j) (liftedSampleOp M) 3 := by
  refine ⟨by norm_num, fun p q ↦ ?_⟩
  have hnorm_sq : ∀ z, ‖oracleNoise (liftedMeanOp M j) (liftedSampleOp M) z p -
      oracleNoise (liftedMeanOp M j) (liftedSampleOp M) z q‖ ^ 2 =
      ((hardSampleOp M z (p 0) - hardMeanOp M j (p 0)) -
        (hardSampleOp M z (q 0) - hardMeanOp M j (q 0))) ^ 2 := fun z ↦ by
    rw [euclideanSpace_fin2_norm_sq]
    change (oracleNoise (liftedMeanOp M j) (liftedSampleOp M) z p 0 -
        oracleNoise (liftedMeanOp M j) (liftedSampleOp M) z q 0) ^ 2 +
      (oracleNoise (liftedMeanOp M j) (liftedSampleOp M) z p 1 -
        oracleNoise (liftedMeanOp M j) (liftedSampleOp M) z q 1) ^ 2 = _
    simp [oracleNoise_apply, liftedSampleOp_apply_zero, liftedMeanOp_apply_zero,
      liftedSampleOp_apply_one, liftedMeanOp_apply_one]
  simp_rw [hnorm_sq]
  refine (integral_sq_hardNoise_sub_le M j (p 0) (q 0)).trans ?_
  rw [euclideanSpace_fin2_norm_sq, show (3 : ℝ) ^ 2 = 9 by norm_num, sq_abs]
  change 9 * (p 0 - q 0) ^ 2 ≤ 9 * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)
  nlinarith [sq_nonneg (p 1 - q 1)]

/-- Squared residual formula for the 2D lifted problem:
$\mathcal{R}_j(x, u)^2 = |F_j(x)|^2 + 9 u^2$. -/
theorem residual_liftedMeanOp_sq (M : ℕ) (j : Fin M) (p : EuclideanSpace ℝ (Fin 2)) :
    residual (liftedMeanOp M j)
        (MonotoneOperator.ofFun (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) p ^ 2 =
      |hardMeanOp M j (p 0)| ^ 2 + 9 * (p 1) ^ 2 := by
  rw [residual_ofFun_zero, euclideanSpace_fin2_norm_sq, liftedMeanOp_apply_zero,
    liftedMeanOp_apply_one, sq_abs]; ring

/-- Extended squared residual formula for the 2D lifted problem. -/
theorem edistResidual_liftedMeanOp_sq (M : ℕ) (j : Fin M) (p : EuclideanSpace ℝ (Fin 2)) :
    edistResidual (liftedMeanOp M j)
        (MonotoneOperator.ofFun (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) p ^ 2 =
      ENNReal.ofReal (|hardMeanOp M j (p 0)| ^ 2 + 9 * (p 1) ^ 2) := by
  rw [edistResidual_ofFun_zero, ← ENNReal.ofReal_pow (norm_nonneg _), ← residual_ofFun_zero,
    residual_liftedMeanOp_sq]

/-- Reconstruct the full 2D transcript from internal randomness `r` and scalar 1D observations
`obs : Fin t → ℝ` by supplying the deterministic second coordinate `3 * u`. -/
noncomputable def liftTranscript (Q : ℕ) {R : Type*}
    (alg : AdaptiveOracleAlgo (EuclideanSpace ℝ (Fin 2)) Q R) (r : R) :
    ∀ (t : ℕ) (_ht : t ≤ Q), (Fin t → ℝ) → (Fin t → EuclideanSpace ℝ (Fin 2))
  | 0, _, _ => Fin.elim0
  | t + 1, ht, obs =>
    let hist2D := liftTranscript Q alg r t (Nat.le_of_succ_le ht) (Fin.init obs)
    let q := alg.query ⟨t, ht⟩ r hist2D
    Fin.snoc hist2D (WithLp.toLp 2 ![obs (Fin.last t), 3 * q.2 1])

/-- Measurability of `liftTranscript` for any measurable 2D adaptive algorithm. -/
theorem measurable_liftTranscript (Q : ℕ) {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveOracleAlgo (EuclideanSpace ℝ (Fin 2)) Q R) (halg : IsMeasurableOracleAlgo alg) :
    ∀ (t : ℕ) (ht : t ≤ Q),
      Measurable fun p : R × (Fin t → ℝ) ↦ liftTranscript Q alg p.1 t ht p.2
  | 0, _ => measurable_const
  | t + 1, ht => by
    have hinit : Measurable fun p : R × (Fin (t + 1) → ℝ) ↦ (p.1, Fin.init p.2) :=
      measurable_fst.prodMk (measurable_pi_iff.2 fun i ↦
        (measurable_pi_apply i.castSucc).comp measurable_snd)
    have hhist := (measurable_liftTranscript Q alg halg t (Nat.le_of_succ_le ht)).comp hinit
    have hq := (halg.1 ⟨t, ht⟩).comp (measurable_fst.prodMk hhist)
    have hq1 : Measurable fun p : R × (Fin (t + 1) → ℝ) ↦ (3 : ℝ) * (alg.query ⟨t, ht⟩ p.1
        (liftTranscript Q alg p.1 t (Nat.le_of_succ_le ht) (Fin.init p.2))).2 1 :=
      (measurable_const (a := (3 : ℝ))).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp (measurable_snd.comp hq))
    have hlast_val : Measurable fun p : R × (Fin (t + 1) → ℝ) ↦ p.2 (Fin.last t) :=
      (measurable_pi_apply (Fin.last t)).comp measurable_snd
    have hvec : Measurable fun p : R × (Fin (t + 1) → ℝ) ↦
        (WithLp.toLp 2 ![p.2 (Fin.last t), 3 * (alg.query ⟨t, ht⟩ p.1
          (liftTranscript Q alg p.1 t (Nat.le_of_succ_le ht) (Fin.init p.2))).2 1] :
          EuclideanSpace ℝ (Fin 2)) :=
      (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp
        (measurable_pi_iff.2 fun i ↦ by fin_cases i <;> [exact hlast_val; exact hq1])
    dsimp only [liftTranscript]; refine measurable_pi_iff.2 fun i ↦ ?_
    cases i using Fin.lastCases with
    | last => simpa using hvec
    | cast u =>
      simp only [Fin.snoc_castSucc]
      exact (@measurable_pi_apply (Fin t) (fun _ ↦ EuclideanSpace ℝ (Fin 2)) _ u).comp hhist

/-- Project any measurable `Q`-query 2D algorithm into a measurable `Q`-query 1D real oracle
algorithm by simulating the second coordinate `3 * u` deterministically. -/
noncomputable def proj1DAlgo {Q : ℕ} {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveOracleAlgo (EuclideanSpace ℝ (Fin 2)) Q R) (halg : IsMeasurableOracleAlgo alg) :
    AdaptiveRealOracleAlgo Q R ℝ where
  query t r obs := let q := alg.query t r (liftTranscript Q alg r t.1 t.2.le obs); (q.1, q.2 0)
  measurable_query t := by
    have hq := (halg.1 t).comp (measurable_fst.prodMk
      (measurable_liftTranscript Q alg halg t.1 t.2.le))
    exact (measurable_fst.comp hq).prodMk
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp (measurable_snd.comp hq))
  estimate r obs := (alg.output r (liftTranscript Q alg r Q le_rfl obs)) 0
  measurable_estimate := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp
    (halg.2.comp (measurable_fst.prodMk (measurable_liftTranscript Q alg halg Q le_rfl)))

private lemma liftTranscript_oracleTranscript (M : ℕ) {Q : ℕ} {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveOracleAlgo (EuclideanSpace ℝ (Fin 2)) Q R) (halg : IsMeasurableOracleAlgo alg)
    (r : R) (Z : MatrixSpace M) : ∀ (t : ℕ) (ht : t ≤ Q),
      liftTranscript Q alg r t ht (oracleTranscript M (proj1DAlgo alg halg) r Z t ht) =
        runOracleTranscript alg (liftedSampleOp M) r Z t ht
  | 0, _ => Subsingleton.elim _ _
  | t + 1, ht => by
    have ih := liftTranscript_oracleTranscript M alg halg r Z t (Nat.le_of_succ_le ht)
    have hinit : Fin.init (oracleTranscript M (proj1DAlgo alg halg) r Z (t + 1) ht) =
        oracleTranscript M (proj1DAlgo alg halg) r Z t (Nat.le_of_succ_le ht) := by
      ext u
      change (Fin.snoc (α := fun _ ↦ ℝ)
          (oracleTranscript M (proj1DAlgo alg halg) r Z t _) _) u.castSucc = _
      exact Fin.snoc_castSucc _ _ _
    have hlast : oracleTranscript M (proj1DAlgo alg halg) r Z (t + 1) ht (Fin.last t) =
        hardSampleOp M (Z ((proj1DAlgo alg halg).query ⟨t, ht⟩ r (oracleTranscript M
            (proj1DAlgo alg halg) r Z t (Nat.le_of_succ_le ht))).1)
          ((proj1DAlgo alg halg).query ⟨t, ht⟩ r (oracleTranscript M
            (proj1DAlgo alg halg) r Z t (Nat.le_of_succ_le ht))).2 := by
      change (Fin.snoc (α := fun _ ↦ ℝ)
          (oracleTranscript M (proj1DAlgo alg halg) r Z t _) _) (Fin.last t) = _
      exact Fin.snoc_last _ _
    ext i j
    cases i using Fin.lastCases with
    | last =>
      rw [liftTranscript, Fin.snoc_last, runOracleTranscript_succ, Fin.snoc_last, hinit, ih, hlast]
      fin_cases j
      · change hardSampleOp M (Z ((alg.query ⟨t, ht⟩ r (liftTranscript Q alg r t _ _)).1))
            ((alg.query ⟨t, ht⟩ r (liftTranscript Q alg r t _ _)).2 0) =
          hardSampleOp M (Z ((alg.query ⟨t, ht⟩ r (runOracleTranscript alg
            (liftedSampleOp M) r Z t _)).1)) ((alg.query ⟨t, ht⟩ r (runOracleTranscript alg
            (liftedSampleOp M) r Z t _)).2 0)
        rw [ih]
      · simp [liftedSampleOp_apply_one]
    | cast u =>
      rw [liftTranscript, Fin.snoc_castSucc, runOracleTranscript_succ, Fin.snoc_castSucc, hinit, ih]

private lemma oracleOutput_proj1DAlgo (M : ℕ) {Q : ℕ} {R : Type*} [MeasurableSpace R]
    (alg : AdaptiveOracleAlgo (EuclideanSpace ℝ (Fin 2)) Q R) (halg : IsMeasurableOracleAlgo alg)
    (r : R) (Z : MatrixSpace M) :
    oracleOutput M (proj1DAlgo alg halg) r Z = (runOracleOutput alg (liftedSampleOp M) r Z) 0 := by
  change (alg.output r (liftTranscript Q alg r Q le_rfl (oracleTranscript M _ r Z Q le_rfl))) 0 = _
  rw [liftTranscript_oracleTranscript]; rfl

/-- 2D lifted hard-family query lower bound (extended Lebesgue integral form): for every `16 ≤ M`,
any measurable `Q`-query adaptive algorithm achieving expected squared residual
`≤ 1 / (256 * M ^ 4)` uniformly over `j : Fin M` on
`(liftedMeanOp M j, ofFun 0, liftedSampleOp M, hardSampleLaw M j)`
requires at least `M ^ 2 * Real.log M` oracle queries. -/
theorem lifted_residual_query_lower_bound {M Q : ℕ} (hM : 16 ≤ M)
    {R : Type*} [MeasurableSpace R] (μR : Measure R) [IsProbabilityMeasure μR]
    (alg : AdaptiveOracleAlgo (EuclideanSpace ℝ (Fin 2)) Q R) (halg : IsMeasurableOracleAlgo alg)
    (hres : ∀ j : Fin M,
      ∫⁻ p : R × (ℕ → Fin (M + 1) → Bool),
        edistResidual (liftedMeanOp M j)
          (MonotoneOperator.ofFun (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
          (runOracleOutput alg (liftedSampleOp M) p.1 p.2) ^ 2
        ∂(μR.prod (Measure.infinitePi fun _ ↦ hardSampleLaw M j)) ≤
        ENNReal.ofReal (1 / (256 * (M : ℝ) ^ 4))) :
    (M : ℝ) ^ 2 * Real.log (M : ℝ) ≤ (Q : ℝ) := by
  refine hard_residual_query_lower_bound hM μR (proj1DAlgo alg halg) fun j ↦ ?_
  have hout := measurable_runOracleOutput (lifted_family_isUnbiasedBoundedOracle M j).2.1 halg
  have hmeas : Measurable fun p : R × MatrixSpace M ↦
      (hardMeanOp M j ((runOracleOutput alg (liftedSampleOp M) p.1 p.2) 0)) ^ 2 :=
    (((lipschitzWith_hardMeanOp M j).continuous.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).measurable.comp hout).pow_const 2
  have hle : ∫⁻ p : R × MatrixSpace M,
      ENNReal.ofReal ((hardMeanOp M j
        ((runOracleOutput alg (liftedSampleOp M) p.1 p.2) 0)) ^ 2)
      ∂(μR.prod (matrixLaw M j)) ≤ ENNReal.ofReal (1 / (256 * (M : ℝ) ^ 4)) := by
    refine (lintegral_mono fun p ↦ ?_).trans (hres j)
    rw [edistResidual_liftedMeanOp_sq]; apply ENNReal.ofReal_le_ofReal; rw [sq_abs]
    linarith [sq_nonneg ((runOracleOutput alg (liftedSampleOp M) p.1 p.2) 1)]
  simpa only [oracleOutput_proj1DAlgo] using
    (integrable_and_integral_le_of_lintegral_ofReal_le hmeas (fun _ ↦ sq_nonneg _)
      (by positivity) hle).2

/-- Exact complexity value on the lifted 2D hard family:
$3 \cdot 1 / \sqrt{1/(256 M^4)} + (1/M)^2 / (1/(256 M^4)) = 304 M^2$. -/
theorem lifted_oracle_complexity_eval {M : ℕ} (hM : 1 ≤ M) :
    (3 : ℝ) * 1 / Real.sqrt (1 / (256 * (M : ℝ) ^ 4)) +
      (1 / (M : ℝ)) ^ 2 / (1 / (256 * (M : ℝ) ^ 4)) = 304 * (M : ℝ) ^ 2 := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  rw [show (1 / (256 * (M : ℝ) ^ 4) : ℝ) = (1 / (16 * (M : ℝ) ^ 2)) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  field_simp [hMpos.ne']; ring

/-- **Impossibility of simultaneous optimality**: there is no constant `C : ℝ` such that, for
all admissible problem parameters (`0 < L`, `0 < D`, `0 ≤ σ`, `0 ≤ L_Δ ≤ L`), initial points
`z₀ : EuclideanSpace ℝ (Fin 2)`, and accuracies `ε > 0`, some measurable adaptive randomized
repeated-query algorithm uses at most `C * (L * D / √ε + σ² / ε)` stochastic oracle queries while
uniformly achieving expected squared residual `≤ ε` across all 2D monotone `L`-Lipschitz
equations (`A = MonotoneOperator.ofFun 0`). -/
theorem impossibility_simultaneous_optimality :
    ¬ ∃ C : ℝ,
      ∀ {L D σ LΔ : ℝ}, 0 < L → 0 < D → 0 ≤ σ → 0 ≤ LΔ → LΔ ≤ L →
        ∀ (z₀ : EuclideanSpace ℝ (Fin 2)) {ε : ℝ}, 0 < ε →
          ∃ (Q : ℕ) (R : Type*) (_ : MeasurableSpace R) (μR : Measure R)
            (_ : IsProbabilityMeasure μR) (alg : AdaptiveOracleAlgo (EuclideanSpace ℝ (Fin 2)) Q R),
            IsMeasurableOracleAlgo alg ∧
            (Q : ℝ) ≤ C * (L * D / Real.sqrt ε + σ ^ 2 / ε) ∧
            ∀ {Ξ : Type} [MeasurableSpace Ξ] (Pξ : Measure Ξ) [IsProbabilityMeasure Pξ]
              (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
              (Fξ : Ξ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
              (zStar : EuclideanSpace ℝ (Fin 2)),
              IsMonotoneLipschitzInclusion F (MonotoneOperator.ofFun 0) z₀ zStar L D →
              IsUnbiasedBoundedOracle Pξ F Fξ σ →
              IsMeanSquareLipschitzNoise Pξ F Fξ LΔ →
              ∫⁻ p : R × (ℕ → Ξ),
                edistResidual F (MonotoneOperator.ofFun 0)
                  (runOracleOutput alg Fξ p.1 p.2) ^ 2
                ∂(μR.prod (Measure.infinitePi fun _ ↦ Pξ)) ≤ ENNReal.ofReal ε := by
  rintro ⟨C, hC⟩
  let M : ℕ := max 16 (Nat.ceil (Real.exp (304 * max C 1)) + 1)
  have hM16 : 16 ≤ M := le_max_left _ _
  have hM1 : 1 ≤ M := by omega
  have hexp_lt : Real.exp (304 * max C 1) < (M : ℝ) := by
    have h2 : (Nat.ceil (Real.exp (304 * max C 1)) : ℝ) + 1 ≤ (M : ℝ) := by
      exact_mod_cast le_max_right 16 _
    linarith [Nat.le_ceil (Real.exp (304 * max C 1))]
  have hlog_gt : 304 * max C 1 < Real.log (M : ℝ) := by
    rw [← Real.log_exp (304 * max C 1)]; exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  obtain ⟨Q, R, _, μR, _, alg, halg, hQ_ub, halg_acc⟩ :=
    @hC 3 1 (1 / (M : ℝ)) 3 (by norm_num) one_pos (by positivity) (by norm_num) le_rfl 0
      (1 / (256 * (M : ℝ) ^ 4)) (by positivity)
  have hQ_lb : (M : ℝ) ^ 2 * Real.log (M : ℝ) ≤ (Q : ℝ) :=
    lifted_residual_query_lower_bound hM16 μR alg halg fun j ↦
      halg_acc (hardSampleLaw M j) (liftedMeanOp M j) (liftedSampleOp M) (liftedZero M j)
        (lifted_family_isMonotoneLipschitzInclusion M j)
        (lifted_family_isUnbiasedBoundedOracle M j)
        (lifted_family_isMeanSquareLipschitzNoise M j)
  rw [lifted_oracle_complexity_eval hM1] at hQ_ub
  have hM2_pos : 0 < (M : ℝ) ^ 2 := by positivity
  have hcomb : (M : ℝ) ^ 2 * Real.log (M : ℝ) ≤ (304 * C) * (M : ℝ) ^ 2 :=
    hQ_lb.trans (hQ_ub.trans_eq (by ring))
  have hdiv : Real.log (M : ℝ) ≤ 304 * C := by nlinarith
  linarith [le_max_left C 1]

/-- Bochner integral form of `impossibility_simultaneous_optimality`. -/
theorem impossibility_simultaneous_optimality_bochner :
    ¬ ∃ C : ℝ,
      ∀ {L D σ LΔ : ℝ}, 0 < L → 0 < D → 0 ≤ σ → 0 ≤ LΔ → LΔ ≤ L →
        ∀ (z₀ : EuclideanSpace ℝ (Fin 2)) {ε : ℝ}, 0 < ε →
          ∃ (Q : ℕ) (R : Type*) (_ : MeasurableSpace R) (μR : Measure R)
            (_ : IsProbabilityMeasure μR) (alg : AdaptiveOracleAlgo (EuclideanSpace ℝ (Fin 2)) Q R),
            IsMeasurableOracleAlgo alg ∧
            (Q : ℝ) ≤ C * (L * D / Real.sqrt ε + σ ^ 2 / ε) ∧
            ∀ {Ξ : Type} [MeasurableSpace Ξ] (Pξ : Measure Ξ) [IsProbabilityMeasure Pξ]
              (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
              (Fξ : Ξ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
              (zStar : EuclideanSpace ℝ (Fin 2)),
              IsMonotoneLipschitzInclusion F (MonotoneOperator.ofFun 0) z₀ zStar L D →
              IsUnbiasedBoundedOracle Pξ F Fξ σ →
              IsMeanSquareLipschitzNoise Pξ F Fξ LΔ →
              Integrable (fun p : R × (ℕ → Ξ) ↦ residual F (MonotoneOperator.ofFun 0)
                (runOracleOutput alg Fξ p.1 p.2) ^ 2)
                (μR.prod (Measure.infinitePi fun _ ↦ Pξ)) ∧
              ∫ p : R × (ℕ → Ξ),
                residual F (MonotoneOperator.ofFun 0)
                  (runOracleOutput alg Fξ p.1 p.2) ^ 2
                ∂(μR.prod (Measure.infinitePi fun _ ↦ Pξ)) ≤ ε := by
  rintro ⟨C, hC⟩
  refine impossibility_simultaneous_optimality ⟨C, fun {L D σ LΔ} hL hD hσ hLΔ hle z₀ {ε} hε ↦ ?_⟩
  obtain ⟨Q, R, mR, μR, hprobR, alg, halg, hQ_ub, hacc⟩ := hC hL hD hσ hLΔ hle z₀ hε
  refine ⟨Q, R, mR, μR, hprobR, alg, halg, hQ_ub, fun {Ξ} mΞ Pξ _ F Fξ zStar hp ho hl ↦ ?_⟩
  obtain ⟨hint, hboch⟩ := hacc Pξ F Fξ zStar hp ho hl
  exact lintegral_edistResidual_ofFun_zero_le_of_bochner hint hboch

end Lifted2DFamily

/-! ### 5. Corollary 5.2: Necessity of a Logarithmic Factor for Fixed-Query Methods -/

section FixedQueryBarrier

private lemma two_lt_real_log_sixteen : (2 : ℝ) < Real.log 16 := by
  have hexp1 : Real.exp 1 < 4 := (Real.exp_one_lt_d9).trans (by norm_num)
  have hexp2 : Real.exp 2 < 16 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  rw [← Real.log_exp 2]; exact Real.log_lt_log (Real.exp_pos 2) hexp2

private lemma no_sublogarithmic_rate_core {p C : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (r : ℕ) {R : Type*} [MeasurableSpace R] (μR : Measure R) [IsProbabilityMeasure μR]
    (algOf : ∀ (_M N : ℕ), AdaptiveOracleAlgo (EuclideanSpace ℝ (Fin 2)) (r * N) R)
    (halgOf : ∀ M N, 16 ≤ M → IsMeasurableOracleAlgo (algOf M N))
    (hbound : ∀ (M : ℕ) (j : Fin M) (N : ℕ), 16 ≤ M → 2 ≤ N →
      ∫⁻ q : R × (ℕ → Fin (M + 1) → Bool),
        edistResidual (liftedMeanOp M j)
          (MonotoneOperator.ofFun (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
          (runOracleOutput (algOf M N) (liftedSampleOp M) q.1 q.2) ^ 2
        ∂(μR.prod (Measure.infinitePi fun _ ↦ hardSampleLaw M j)) ≤
        ENNReal.ofReal (C * ((3 : ℝ) ^ 2 * 1 ^ 2 / (N : ℝ) ^ 2 +
          (1 / (M : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ p / (N : ℝ)))) :
    False := by
  let C' : ℝ := max C 1
  have hC'pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hCC' : C ≤ C' := le_max_left C 1
  let K : ℝ := 4608 * C'
  have hK_pos : 0 < K := by positivity
  have hK1 : 1 ≤ K := by dsimp [K]; linarith [le_max_right C 1]
  let qexp : ℝ := 1 - p
  have hqexp : 0 < qexp := sub_pos.mpr hp1
  let B : ℝ := (2 * (r : ℝ) * K + 1) ^ (1 / qexp)
  let M : ℕ := max 16 (max (Nat.ceil (2 * K) + 1) (Nat.ceil (Real.exp B) + 1))
  have hM16 : 16 ≤ M := le_max_left _ _
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 1 ≤ M)
  have hM_2K : 2 * K ≤ (M : ℝ) := by
    have h1 : (Nat.ceil (2 * K) : ℝ) + 1 ≤ (M : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) (le_max_right 16 _)
    linarith [Nat.le_ceil (2 * K)]
  have hexp_lt : Real.exp B < (M : ℝ) := by
    have h1 : (Nat.ceil (Real.exp B) : ℝ) + 1 ≤ (M : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) (le_max_right 16 _)
    linarith [Nat.le_ceil (Real.exp B)]
  have hlogM_gt1 : (1 : ℝ) < Real.log (M : ℝ) := by
    have hM16_r : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM16
    linarith [two_lt_real_log_sixteen.trans_le (Real.log_le_log (by norm_num) hM16_r)]
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith
  have hlogM_q : 2 * (r : ℝ) * K + 1 < (Real.log (M : ℝ)) ^ qexp := by
    have hrpow : B ^ qexp = 2 * (r : ℝ) * K + 1 := by
      dsimp only [B]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hqexp.ne', Real.rpow_one]
    exact hrpow ▸ Real.rpow_lt_rpow (by dsimp [B]; positivity)
      ((Real.log_exp B ▸ Real.log_lt_log (Real.exp_pos B) hexp_lt)) hqexp
  have hrpow_p_ge : 1 ≤ (Real.log (M : ℝ)) ^ p := Real.one_le_rpow hlogM_gt1.le hp0
  have hrpow_p_le : (Real.log (M : ℝ)) ^ p ≤ Real.log (M : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hlogM_gt1.le hp1.le).trans_eq (Real.rpow_one _)
  have hlogM_le_M : Real.log (M : ℝ) ≤ (M : ℝ) := by linarith [Real.log_le_sub_one_of_pos hMpos]
  let target : ℝ := K * (M : ℝ) ^ 2 * (Real.log (M : ℝ)) ^ p
  have htarget_ge : 256 ≤ target := by
    have hM2 : (256 : ℝ) ≤ (M : ℝ) ^ 2 := by
      have : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM16
      nlinarith
    have h1 := mul_le_mul_of_nonneg_left hrpow_p_ge (by positivity : 0 ≤ K * (M : ℝ) ^ 2)
    dsimp only [target, K] at h1 ⊢; nlinarith [le_max_right C 1]
  let N : ℕ := Nat.ceil target
  have hN_ge_target : target ≤ (N : ℝ) := Nat.le_ceil target
  have hN2 : 2 ≤ N := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (N : ℝ))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN_le_2t : (N : ℝ) ≤ 2 * target := by
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ target)]
  have hN_le_M4 : (N : ℝ) ≤ (M : ℝ) ^ 4 := by
    have ht1 : target ≤ K * (M : ℝ) ^ 3 :=
      (mul_le_mul_of_nonneg_left (hrpow_p_le.trans hlogM_le_M) (by positivity)).trans_eq (by ring)
    calc (N : ℝ) ≤ 2 * target := hN_le_2t
      _ ≤ (2 * K) * (M : ℝ) ^ 3 := by linarith
      _ ≤ (M : ℝ) * (M : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hM_2K (by positivity)
      _ = (M : ℝ) ^ 4 := by ring
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogNp_le : (Real.log (N : ℝ)) ^ p ≤ 4 * (Real.log (M : ℝ)) ^ p := by
    have hlogN_le : Real.log (N : ℝ) ≤ 4 * Real.log (M : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log hN_pos hN_le_M4
    calc (Real.log (N : ℝ)) ^ p
        ≤ (4 * Real.log (M : ℝ)) ^ p := Real.rpow_le_rpow hlogN_pos.le hlogN_le hp0
      _ = (4 : ℝ) ^ p * (Real.log (M : ℝ)) ^ p := Real.mul_rpow (by norm_num) hlogM_pos.le
      _ ≤ (4 : ℝ) ^ (1 : ℝ) * (Real.log (M : ℝ)) ^ p := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1.le) (by positivity)
      _ = 4 * (Real.log (M : ℝ)) ^ p := by rw [Real.rpow_one]
  have hrhs_le : C * ((3 : ℝ) ^ 2 * 1 ^ 2 / (N : ℝ) ^ 2 +
      (1 / (M : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ p / (N : ℝ)) ≤ 1 / (256 * (M : ℝ) ^ 4) := by
    have hKM2 : K * (M : ℝ) ^ 2 ≤ (N : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hrpow_p_ge (by positivity : 0 ≤ K * (M : ℝ) ^ 2)
      linarith
    have hterm1 : (3 : ℝ) ^ 2 * 1 ^ 2 / (N : ℝ) ^ 2 ≤ 9 / (K ^ 2 * (M : ℝ) ^ 4) := by
      have hsq : (K * (M : ℝ) ^ 2) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hKM2 2
      rw [mul_pow, show ((M : ℝ) ^ 2) ^ 2 = (M : ℝ) ^ 4 by ring] at hsq
      exact (by ring : (3 : ℝ) ^ 2 * 1 ^ 2 / (N : ℝ) ^ 2 = 9 / (N : ℝ) ^ 2) ▸
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
    have hterm2 : (1 / (M : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ p / (N : ℝ) ≤
        4 / (K * (M : ℝ) ^ 4) := by
      calc (1 / (M : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ p / (N : ℝ)
          ≤ (1 / (M : ℝ)) ^ 2 * (4 * (Real.log (M : ℝ)) ^ p) / target := by gcongr
        _ = 4 / (K * (M : ℝ) ^ 4) := by
            dsimp only [target]
            have hrp_ne : (Real.log (M : ℝ)) ^ p ≠ 0 := (by linarith : (0 : ℝ) < _).ne'
            field_simp [hMpos.ne', hK_pos.ne', hrp_ne]
    have hK_sq : K ≤ K ^ 2 := by nlinarith
    calc C * ((3 : ℝ) ^ 2 * 1 ^ 2 / (N : ℝ) ^ 2 +
          (1 / (M : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ p / (N : ℝ))
        ≤ C' * (9 / (K ^ 2 * (M : ℝ) ^ 4) + 4 / (K * (M : ℝ) ^ 4)) :=
          (mul_le_mul_of_nonneg_right hCC' (by positivity)).trans
            (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hC'pos.le)
      _ ≤ C' * (9 / (K * (M : ℝ) ^ 4) + 4 / (K * (M : ℝ) ^ 4)) := by gcongr
      _ = (13 / 4608 : ℝ) / (M : ℝ) ^ 4 := by dsimp only [K]; field_simp [hC'pos.ne']; ring
      _ ≤ 1 / (256 * (M : ℝ) ^ 4) := by
          rw [show (1 / (256 * (M : ℝ) ^ 4) : ℝ) = (1 / 256) / (M : ℝ) ^ 4 by ring]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hQ_lb : (M : ℝ) ^ 2 * Real.log (M : ℝ) ≤ ((r * N : ℕ) : ℝ) :=
    lifted_residual_query_lower_bound hM16 μR (algOf M N) (halgOf M N hM16) fun j ↦
      (hbound M j N hM16 hN2).trans (ENNReal.ofReal_le_ofReal hrhs_le)
  have hQ_ub : ((r * N : ℕ) : ℝ) ≤ (2 * (r : ℝ) * K) * (M : ℝ) ^ 2 * (Real.log (M : ℝ)) ^ p := by
    push_cast
    exact (mul_le_mul_of_nonneg_left hN_le_2t (Nat.cast_nonneg r)).trans_eq
      (by dsimp [target]; ring)
  have hM2rp : 0 < (M : ℝ) ^ 2 * (Real.log (M : ℝ)) ^ p := by positivity
  have hlog_split : Real.log (M : ℝ) = (Real.log (M : ℝ)) ^ qexp * (Real.log (M : ℝ)) ^ p := by
    rw [← Real.rpow_add hlogM_pos]; dsimp [qexp]; rw [sub_add_cancel, Real.rpow_one]
  have hcontra : ((Real.log (M : ℝ)) ^ qexp) * ((M : ℝ) ^ 2 * (Real.log (M : ℝ)) ^ p) ≤
      (2 * (r : ℝ) * K) * ((M : ℝ) ^ 2 * (Real.log (M : ℝ)) ^ p) := by
    calc ((Real.log (M : ℝ)) ^ qexp) * ((M : ℝ) ^ 2 * (Real.log (M : ℝ)) ^ p)
        = (M : ℝ) ^ 2 * Real.log (M : ℝ) := by rw [mul_left_comm, ← hlog_split]
      _ ≤ (2 * (r : ℝ) * K) * ((M : ℝ) ^ 2 * (Real.log (M : ℝ)) ^ p) := by
          linarith [hQ_lb.trans hQ_ub]
  linarith [le_of_mul_le_mul_right hcontra hM2rp]

/-- **Necessity of a logarithmic factor for fixed-query methods**: for every $0 \le p < 1$, no
`FixedQueryMethod` on `EuclideanSpace ℝ (Fin 2)` can uniformly guarantee, for all integers
$N \ge 2$ and all admissible 2D monotone $L$-Lipschitz equations ($A = 0$, $L_\Delta \le L$),
$\mathbb{E}[\mathcal{R}(\widehat{z}_N)^2] \le C\bigl(\frac{L^2 D^2}{N^2} +
\frac{\sigma^2 \log^p N}{N}\bigr)$. -/
theorem no_sublogarithmic_fixed_query_rate {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ¬ ∃ (method : FixedQueryMethod (EuclideanSpace ℝ (Fin 2))) (C : ℝ),
      ∀ {L D σ LΔ : ℝ}, 0 < L → 0 < D → 0 ≤ σ → 0 ≤ LΔ → LΔ ≤ L →
        ∀ (z₀ : EuclideanSpace ℝ (Fin 2)) {Ξ : Type} [MeasurableSpace Ξ] (Pξ : Measure Ξ)
          [IsProbabilityMeasure Pξ]
          (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (Fξ : Ξ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (zStar : EuclideanSpace ℝ (Fin 2)),
          IsMonotoneLipschitzInclusion F (MonotoneOperator.ofFun 0) z₀ zStar L D →
          IsUnbiasedBoundedOracle Pξ F Fξ σ →
          IsMeanSquareLipschitzNoise Pξ F Fξ LΔ →
          ∀ {N : ℕ}, 2 ≤ N →
            ∫⁻ q : method.R × (ℕ → Ξ),
              edistResidual F (MonotoneOperator.ofFun 0)
                (runOracleOutput (method.stepAlgo (MonotoneOperator.ofFun 0) z₀ L D σ LΔ N)
                  Fξ q.1 q.2) ^ 2
              ∂(method.μR.prod (Measure.infinitePi fun _ ↦ Pξ)) ≤
              ENNReal.ofReal (C * (L ^ 2 * D ^ 2 / (N : ℝ) ^ 2 +
                σ ^ 2 * (Real.log (N : ℝ)) ^ p / (N : ℝ))) := by
  rintro ⟨method, C, hC⟩
  exact no_sublogarithmic_rate_core (C := C) hp0 hp1 method.queriesPerIter method.μR
    (fun M N ↦ method.stepAlgo (MonotoneOperator.ofFun 0) 0 3 1 (1 / (M : ℝ)) 3 N)
    (fun M N _hM ↦ method.measurable_stepAlgo (MonotoneOperator.ofFun 0)
      MonotoneOperator.isMaximalMonotone_zero 0 3 1 (1 / (M : ℝ)) 3
      (by norm_num) one_pos (by positivity) (by norm_num) N)
    (fun M j N hM hN ↦
      hC (by norm_num) one_pos (by positivity) (by norm_num) le_rfl 0
        (hardSampleLaw M j) (liftedMeanOp M j) (liftedSampleOp M) (liftedZero M j)
        (lifted_family_isMonotoneLipschitzInclusion M j)
        (lifted_family_isUnbiasedBoundedOracle M j)
        (lifted_family_isMeanSquareLipschitzNoise M j) hN)

/-- Bochner integral form of `no_sublogarithmic_fixed_query_rate`. -/
theorem no_sublogarithmic_fixed_query_rate_bochner {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ¬ ∃ (method : FixedQueryMethod (EuclideanSpace ℝ (Fin 2))) (C : ℝ),
      ∀ {L D σ LΔ : ℝ}, 0 < L → 0 < D → 0 ≤ σ → 0 ≤ LΔ → LΔ ≤ L →
        ∀ (z₀ : EuclideanSpace ℝ (Fin 2)) {Ξ : Type} [MeasurableSpace Ξ] (Pξ : Measure Ξ)
          [IsProbabilityMeasure Pξ]
          (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (Fξ : Ξ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (zStar : EuclideanSpace ℝ (Fin 2)),
          IsMonotoneLipschitzInclusion F (MonotoneOperator.ofFun 0) z₀ zStar L D →
          IsUnbiasedBoundedOracle Pξ F Fξ σ →
          IsMeanSquareLipschitzNoise Pξ F Fξ LΔ →
          ∀ {N : ℕ}, 2 ≤ N →
            Integrable (fun q : method.R × (ℕ → Ξ) ↦ residual F (MonotoneOperator.ofFun 0)
              (runOracleOutput (method.stepAlgo (MonotoneOperator.ofFun 0) z₀ L D σ LΔ N)
                Fξ q.1 q.2) ^ 2)
              (method.μR.prod (Measure.infinitePi fun _ ↦ Pξ)) ∧
            ∫ q : method.R × (ℕ → Ξ),
              residual F (MonotoneOperator.ofFun 0)
                (runOracleOutput (method.stepAlgo (MonotoneOperator.ofFun 0) z₀ L D σ LΔ N)
                  Fξ q.1 q.2) ^ 2
              ∂(method.μR.prod (Measure.infinitePi fun _ ↦ Pξ)) ≤
              C * (L ^ 2 * D ^ 2 / (N : ℝ) ^ 2 +
                σ ^ 2 * (Real.log (N : ℝ)) ^ p / (N : ℝ)) := by
  rintro ⟨method, C, hC⟩
  refine no_sublogarithmic_fixed_query_rate hp0 hp1 ⟨method, C, fun {L D σ LΔ} hL hD hσ hLΔ hle
      z₀ {Ξ} mΞ Pξ _ F Fξ zStar hp ho hl {N} hN ↦ ?_⟩
  obtain ⟨hint, hboch⟩ := hC hL hD hσ hLΔ hle z₀ Pξ F Fξ zStar hp ho hl hN
  exact lintegral_edistResidual_ofFun_zero_le_of_bochner hint hboch

private noncomputable def lift2DEquiv.{u} :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ULift.{u} (Fin 2)) where
  toFun x := WithLp.toLp 2 (fun i : ULift.{u} (Fin 2) ↦ x i.down)
  invFun y := WithLp.toLp 2 (fun i : Fin 2 ↦ y (ULift.up i))
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simpa [Equiv.ulift] using (Equiv.sum_comp Equiv.ulift (fun i : Fin 2 ↦ x i ^ 2))

private noncomputable def pullBackAlgo {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] H') {Q : ℕ} {R : Type*} (alg : AdaptiveOracleAlgo H' Q R) :
    AdaptiveOracleAlgo (EuclideanSpace ℝ (Fin 2)) Q R where
  query t r obs := let q := alg.query t r (fun i ↦ e (obs i)); (q.1, e.symm q.2)
  output r obs := e.symm (alg.output r (fun i ↦ e (obs i)))

private lemma isMeasurableOracleAlgo_pullBackAlgo {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] [MeasurableSpace H'] [BorelSpace H']
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] H') {Q : ℕ} {R : Type*} [MeasurableSpace R]
    {alg : AdaptiveOracleAlgo H' Q R} (halg : IsMeasurableOracleAlgo alg) :
    IsMeasurableOracleAlgo (pullBackAlgo e alg) := by
  have hpi : ∀ m, Measurable fun p : R × (Fin m → EuclideanSpace ℝ (Fin 2)) ↦
      (p.1, fun i ↦ e (p.2 i)) := fun m ↦ measurable_fst.prodMk (measurable_pi_iff.2 fun i ↦
    e.continuous.measurable.comp ((measurable_pi_apply i).comp measurable_snd))
  refine ⟨fun t ↦ ?_, e.symm.continuous.measurable.comp (halg.2.comp (hpi Q))⟩
  have hq := (halg.1 t).comp (hpi t.1)
  exact (measurable_fst.comp hq).prodMk (e.symm.continuous.measurable.comp (measurable_snd.comp hq))

private lemma runOracleTranscript_pullBackAlgo {Ξ H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] H')
    (Fξ : Ξ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {Q : ℕ} {R : Type*} (alg : AdaptiveOracleAlgo H' Q R) (r : R) (ξ : ℕ → Ξ) :
    ∀ (t : ℕ) (ht : t ≤ Q),
      (fun i : Fin t ↦ e (runOracleTranscript (pullBackAlgo e alg) Fξ r ξ t ht i)) =
        runOracleTranscript alg (fun s y ↦ e (Fξ s (e.symm y))) r ξ t ht
  | 0, _ => Subsingleton.elim _ _
  | t + 1, ht => by
    have ih := runOracleTranscript_pullBackAlgo e Fξ alg r ξ t (Nat.le_of_succ_le ht)
    ext i
    cases i using Fin.lastCases with
    | last =>
      rw [runOracleTranscript_succ, Fin.snoc_last, runOracleTranscript_succ, Fin.snoc_last]
      have hq : (pullBackAlgo e alg).query ⟨t, ht⟩ r
          (runOracleTranscript (pullBackAlgo e alg) Fξ r ξ t (Nat.le_of_succ_le ht)) =
          let q := alg.query ⟨t, ht⟩ r (runOracleTranscript alg
            (fun s y ↦ e (Fξ s (e.symm y))) r ξ t (Nat.le_of_succ_le ht))
          (q.1, e.symm q.2) := by
        dsimp only [pullBackAlgo]; rw [← ih]; rfl
      rw [hq]
    | cast u =>
      simp only [runOracleTranscript_succ, Fin.snoc_castSucc]; exact congr_fun ih u

private lemma runOracleOutput_pullBackAlgo {Ξ H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] H')
    (Fξ : Ξ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {Q : ℕ} {R : Type*} (alg : AdaptiveOracleAlgo H' Q R) (r : R) (ξ : ℕ → Ξ) :
    e (runOracleOutput (pullBackAlgo e alg) Fξ r ξ) =
      runOracleOutput alg (fun s y ↦ e (Fξ s (e.symm y))) r ξ := by
  rw [runOracleOutput_def, runOracleOutput_def]
  change e (e.symm (alg.output r
      (fun i ↦ e (runOracleTranscript (pullBackAlgo e alg) Fξ r ξ Q le_rfl i)))) =
    alg.output r (runOracleTranscript alg (fun s y ↦ e (Fξ s (e.symm y))) r ξ Q le_rfl)
  rw [runOracleTranscript_pullBackAlgo, e.apply_symm_apply]

/-- Companion universe-polymorphic fixed-query lower bound: for any family of fixed-query
methods across all real Hilbert spaces `H : Type u` and any $0 \le p < 1$, no constant `C`
uniformly guarantees the rate $C\bigl(\frac{L^2 D^2}{N^2} + \frac{\sigma^2 \log^p N}{N}\bigr)$
even when restricted to equations ($A = 0$) with $L_\Delta \le L$. -/
theorem no_sublogarithmic_universal_fixed_query_rate.{u, v} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ¬ ∃ (method : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
        FixedQueryMethod.{u, v} H) (C : ℝ),
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        {L D σ LΔ : ℝ}, 0 < L → 0 < D → 0 ≤ σ → 0 ≤ LΔ → LΔ ≤ L →
        ∀ (z₀ : H) {Ξ : Type} [MeasurableSpace Ξ] (Pξ : Measure Ξ)
          [IsProbabilityMeasure Pξ] (F : H → H) (Fξ : Ξ → H → H) (zStar : H),
          IsMonotoneLipschitzInclusion F (MonotoneOperator.ofFun 0) z₀ zStar L D →
          IsUnbiasedBoundedOracle Pξ F Fξ σ →
          IsMeanSquareLipschitzNoise Pξ F Fξ LΔ →
          ∀ {N : ℕ}, 2 ≤ N →
            ∫⁻ q : (method H).R × (ℕ → Ξ),
              edistResidual F (MonotoneOperator.ofFun 0)
                (runOracleOutput ((method H).stepAlgo (MonotoneOperator.ofFun 0) z₀ L D σ LΔ N)
                  Fξ q.1 q.2) ^ 2
              ∂((method H).μR.prod (Measure.infinitePi fun _ ↦ Pξ)) ≤
              ENNReal.ofReal (C * (L ^ 2 * D ^ 2 / (N : ℝ) ^ 2 +
                σ ^ 2 * (Real.log (N : ℝ)) ^ p / (N : ℝ))) := by
  rintro ⟨method, C, hC⟩
  let H' : Type u := EuclideanSpace ℝ (ULift.{u} (Fin 2))
  let m := method H'
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] H' := lift2DEquiv.{u}
  have hsc : SecondCountableTopology H' := Homeomorph.secondCountableTopology
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ULift.{u} (Fin 2) ↦ ℝ)).toHomeomorph
  refine no_sublogarithmic_rate_core (C := C) hp0 hp1 m.queriesPerIter m.μR
    (fun M N ↦ pullBackAlgo e (m.stepAlgo (MonotoneOperator.ofFun 0) 0 3 1 (1 / (M : ℝ)) 3 N))
    (fun M N _hM ↦ isMeasurableOracleAlgo_pullBackAlgo e
      (m.measurable_stepAlgo (MonotoneOperator.ofFun 0)
        MonotoneOperator.isMaximalMonotone_zero 0 3 1 (1 / (M : ℝ)) 3
        (by norm_num) one_pos (by positivity) (by norm_num) N))
    (fun M j N hM hN ↦ ?_)
  let F' : H' → H' := fun y ↦ e (liftedMeanOp M j (e.symm y))
  let Fξ' : (Fin (M + 1) → Bool) → H' → H' := fun z y ↦ e (liftedSampleOp M z (e.symm y))
  let zStar' : H' := e (liftedZero M j)
  have hprob : IsMonotoneLipschitzInclusion F' (MonotoneOperator.ofFun 0) 0 zStar' 3 1 := by
    have hb := lifted_family_isMonotoneLipschitzInclusion M j
    refine ⟨by norm_num, one_pos, fun y₁ y₂ ↦ ?_, ?_, MonotoneOperator.isMaximalMonotone_zero,
      ?_, ?_⟩
    · rw [show F' y₁ - F' y₂ = e (liftedMeanOp M j (e.symm y₁) - liftedMeanOp M j (e.symm y₂))
          from (map_sub e _ _).symm,
        show y₁ - y₂ = e (e.symm y₁ - e.symm y₂) by rw [map_sub, e.apply_symm_apply,
          e.apply_symm_apply], e.inner_map_map]
      exact hb.2.2.1 (e.symm y₁) (e.symm y₂)
    · rw [lipschitzWith_iff_dist_le_mul]; intro y₁ y₂
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal 3 (by norm_num),
        show F' y₁ - F' y₂ = e (liftedMeanOp M j (e.symm y₁) - liftedMeanOp M j (e.symm y₂))
          from (map_sub e _ _).symm, e.norm_map]
      simpa [← map_sub, e.symm.norm_map] using hb.norm_sub_le (e.symm y₁) (e.symm y₂)
    · rw [mem_zeroSet_inclusionOp_ofFun_zero_iff]; dsimp only [F', zStar']
      rw [e.symm_apply_apply, (mem_zeroSet_inclusionOp_ofFun_zero_iff).mp hb.2.2.2.2.2.1, map_zero]
    · rw [show (0 : H') - zStar' = e (0 - liftedZero M j) by simp [zStar'], e.norm_map]
      exact hb.2.2.2.2.2.2
  have hor : IsUnbiasedBoundedOracle (hardSampleLaw M j) F' Fξ' (1 / (M : ℝ)) := by
    have hb := lifted_family_isUnbiasedBoundedOracle M j
    have hmeas : Measurable (Function.uncurry Fξ') := measurable_from_prod_countable_right fun z ↦
      (e.continuous.comp ((continuous_liftedSampleOp M z).comp e.symm.continuous)).measurable
    have hnoise : ∀ z y, oracleNoise F' Fξ' z y =
        e (oracleNoise (liftedMeanOp M j) (liftedSampleOp M) z (e.symm y)) := fun z y ↦ by
      simp [oracleNoise_apply, F', Fξ']
    refine ⟨hb.1, stronglyMeasurable_uncurry_on_separable_of_secondCountable hmeas,
      fun _ ↦ (memLp_two_iff_integrable_sq_norm
        (Measurable.of_discrete.aestronglyMeasurable)).mpr Integrable.of_finite,
      fun y ↦ ?_, fun y ↦ by simp_rw [hnoise, e.norm_map]; exact hb.2.2.2.2 (e.symm y)⟩
    simp_rw [hnoise]
    change ∫ z, e.toContinuousLinearEquiv.toContinuousLinearMap
        (oracleNoise (liftedMeanOp M j) (liftedSampleOp M) z (e.symm y)) ∂hardSampleLaw M j = 0
    rw [ContinuousLinearMap.integral_comp_comm e.toContinuousLinearEquiv.toContinuousLinearMap
      Integrable.of_finite]
    change e (∫ z, oracleNoise (liftedMeanOp M j) (liftedSampleOp M) z (e.symm y)
      ∂hardSampleLaw M j) = 0
    rw [hb.2.2.2.1 (e.symm y), map_zero]
  have hlip : IsMeanSquareLipschitzNoise (hardSampleLaw M j) F' Fξ' 3 := by
    have hb := lifted_family_isMeanSquareLipschitzNoise M j
    refine ⟨by norm_num, fun y₁ y₂ ↦ ?_⟩
    have hnoise : ∀ z, ‖oracleNoise F' Fξ' z y₁ - oracleNoise F' Fξ' z y₂‖ ^ 2 =
        ‖oracleNoise (liftedMeanOp M j) (liftedSampleOp M) z (e.symm y₁) -
          oracleNoise (liftedMeanOp M j) (liftedSampleOp M) z (e.symm y₂)‖ ^ 2 := fun z ↦ by
      rw [show oracleNoise F' Fξ' z y₁ - oracleNoise F' Fξ' z y₂ =
          e (oracleNoise (liftedMeanOp M j) (liftedSampleOp M) z (e.symm y₁) -
            oracleNoise (liftedMeanOp M j) (liftedSampleOp M) z (e.symm y₂)) by
        simp [oracleNoise_apply, F', Fξ'], e.norm_map]
    simp_rw [hnoise]; simpa [← map_sub, e.symm.norm_map] using hb.2 (e.symm y₁) (e.symm y₂)
  refine le_trans (le_of_eq ?_) (hC H' (by norm_num) one_pos (by positivity) (by norm_num) le_rfl 0
    (hardSampleLaw M j) F' Fξ' zStar' hprob hor hlip hN)
  refine lintegral_congr fun q ↦ ?_
  rw [edistResidual_ofFun_zero, edistResidual_ofFun_zero,
    ← runOracleOutput_pullBackAlgo e (liftedSampleOp M)]
  dsimp only [F']; rw [e.symm_apply_apply, e.norm_map]

end FixedQueryBarrier

end Papers.arxiv_2609_35631
