module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Fackeldey, Christof Schütte,
   "Closed-Loop Generative Selection: Convergence, Memory, and Noisy Oracles",
   arXiv:2607.22211v1, https://arxiv.org/abs/2607.22211. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22211.NonMonotoneAdaptive

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evaluation Budgets and Coupled EM-SGS

Formalization of Section 6 (`\label{sec:control}`: `\S 6.1`–`\S 6.2`, lines 1972–2158) of
Konstantin Fackeldey and Christof Schütte, *Closed-Loop Generative Selection: Convergence, Memory,
and Noisy Oracles* (`arXiv:2607.22211v1`), proved under standard Lean axioms. Closed-loop
noisy-oracle guarantees (`\S 7.1`–`\S 7.2`) live in `NoisyClosedLoop.lean`.

## Main declarations

- **Evaluation cost, minimal budget, and Pareto frontier**: `evalCount`, `expected_evalCount_eq`,
  `expected_evalCount_le_poolDependent`, `expected_evalCount_le_static`,
  `minbudget_evalCost_mono`, `minbudget_one_eq_difficulty`, `pareto_frontier_eval_round`.
- **Coupled EM-SGS**: `EmsgsState`,
  `emsgsCoupledStepPMF`, `emsgsCoupledStepKernel`, `emsgsCoupledPathLaw`, `emsgsRealizedProposal`,
  `emsgsCoupledCache`, `emsgsPathLaw`, `distinctScoredSet`, `distinctEvalCount`, `earlyStopRounds`,
  `earlyStopEvalCount`, `prop_emsgs`, `prop_emsgs_optimal_depth`,
  `prop_emsgs_strict`, `prop_emsgs_strict_optimal_depth`.
-/

public section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2607_22211

/-! ### 1. Evaluation cost, minimal budget, and evaluation–round Pareto frontier -/

section EvaluationBudget

variable {X : Type*} [Fintype X] [Nonempty X] {N M : ℕ} [NeZero N]

/-- Total oracle evaluations $\mathcal{E}_\varepsilon = N + M \tau_\varepsilon$ in Algorithm 1:
$N$ initial scorings of $P_0$ followed by $M$ proposals per round up to $\tau_\varepsilon$. -/
noncomputable def evalCount {Ω : Type*} (M : ℕ) (φ : X → ℝ) (ε : ℝ)
    (Pseq : ℕ → Ω → Population X N) (ω : Ω) : ℕ :=
  N + M * ENat.toNat (hittingTime φ ε Pseq ω)

lemma evalCount_def {Ω : Type*} (M : ℕ) (φ : X → ℝ) (ε : ℝ)
    (Pseq : ℕ → Ω → Population X N) (ω : Ω) :
    evalCount M φ ε Pseq ω = N + M * ENat.toNat (hittingTime φ ε Pseq ω) := (rfl)

@[simp] lemma evalCount_apply {Ω : Type*} (M : ℕ) (φ : X → ℝ) (ε : ℝ)
    (Pseq : ℕ → Ω → Population X N) (ω : Ω) :
    evalCount M φ ε Pseq ω = N + M * ENat.toNat (hittingTime φ ε Pseq ω) := (rfl)

/-- Linearity of expected evaluation count $\mathbb{E}[\mathcal{E}_\varepsilon] =
N + M \mathbb{E}[\tau_\varepsilon]$ under any probability measure where $\tau_\varepsilon$ is
integrable. -/
theorem expected_evalCount_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : ℕ) (φ : X → ℝ) (ε : ℝ) (Pseq : ℕ → Ω → Population X N)
    (hint : Integrable (fun ω ↦ (ENat.toNat (hittingTime φ ε Pseq ω) : ℝ)) μ) :
    ∫ ω, (evalCount M φ ε Pseq ω : ℝ) ∂μ =
      (N : ℝ) + (M : ℝ) * ∫ ω, (ENat.toNat (hittingTime φ ε Pseq ω) : ℝ) ∂μ := by
  have heq : (fun ω ↦ (evalCount M φ ε Pseq ω : ℝ)) =
      fun ω ↦ (N : ℝ) + (M : ℝ) * (ENat.toNat (hittingTime φ ε Pseq ω) : ℝ) := by
    ext ω; simp [evalCount_apply]
  rw [heq, integral_add (integrable_const _) (hint.const_mul (M : ℝ)),
    integral_const, probReal_univ, one_smul, integral_const_mul]

/-- Pool-dependent time-varying evaluation-cost bound: $\mathbb{E}[\mathcal{E}_\varepsilon \mid
P_0] \le
N + \sum_{k=k_0}^{K(\varepsilon)-1} E_k(M)$. -/
theorem expected_evalCount_le_poolDependent [DecidableEq X] (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε)
    (hM : 1 ≤ M) (P₀ : Population X N) (Gseq : ℕ → Population X N → PMF X)
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) (hpos : ∀ t P, HasUniformFloor α (Gseq t P)) :
    let μ := adaptivePathLaw (Measure.dirac P₀) (fun t _ ↦ Gseq t) M sel
    ∫ ω, (evalCount M φ ε (fun t ω ↦ ω t) ω : ℝ) ∂μ ≤
      (N : ℝ) + ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        evalCost (singleEscapeProb φ ε Gseq k) M := by
  dsimp only
  have hint := (base_conv_adaptive φ hε hM (Measure.dirac P₀) (fun t _ ↦ Gseq t) sel hsel
    fun t _ P ↦ hpos t P).2.2.2.2.1
  have hhtb := base_htb_pool_dependent φ hε hM P₀ Gseq sel hsel hpos
  rw [expected_evalCount_eq _ M φ ε _ hint]
  have hmul : (M : ℝ) * ∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ)
        ∂(adaptivePathLaw (Measure.dirac P₀) (fun t _ ↦ Gseq t) M sel) ≤
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        evalCost (singleEscapeProb φ ε Gseq k) M := by
    calc (M : ℝ) * ∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ)
            ∂(adaptivePathLaw (Measure.dirac P₀) (fun t _ ↦ Gseq t) M sel)
        ≤ (M : ℝ) * ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
            1 / batchEscapeProb (singleEscapeProb φ ε Gseq k) M :=
          mul_le_mul_of_nonneg_left hhtb (Nat.cast_nonneg M)
      _ = ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
            evalCost (singleEscapeProb φ ε Gseq k) M := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [evalCost_def, batchEscapeProb_def, mul_one_div]
  linarith

/-- Static homogeneous evaluation-cost bound:
$\mathbb{E}[\mathcal{E}_\varepsilon \mid P_0] \le N + \sum_{k=k_0}^{K(\varepsilon)-1}
M / (1 - (1 - q_k)^M)$. -/
theorem expected_evalCount_le_static [DecidableEq X] (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε)
    (hM : 1 ≤ M) (P₀ : Population X N) (G : Population X N → PMF X)
    (sel : Population X N → (Fin M → X) → Population X N)
    (hsel : ∀ P c, IsTopN φ P c (sel P c)) (hpos : ∀ P, HasUniformFloor α (G P)) :
    let μ := staticChainLaw (Measure.dirac P₀) G M sel
    ∫ ω, (evalCount M φ ε (fun t ω ↦ ω t) ω : ℝ) ∂μ ≤
      (N : ℝ) + ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        evalCost (staticSingleEscapeProb φ ε G k) M := by
  dsimp only
  have hint := (base_conv_static φ hε hM (Measure.dirac P₀) G sel hsel hpos).2.2.2.2.1
  have hhtb := base_htb_static φ hε hM P₀ G sel hsel hpos
  rw [expected_evalCount_eq _ M φ ε _ hint]
  have hmul : (M : ℝ) * ∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ)
        ∂(staticChainLaw (Measure.dirac P₀) G M sel) ≤
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        evalCost (staticSingleEscapeProb φ ε G k) M := by
    calc (M : ℝ) * ∫ ω, (ENat.toNat (hittingTime φ ε (fun t ω ↦ ω t) ω) : ℝ)
            ∂(staticChainLaw (Measure.dirac P₀) G M sel)
        ≤ (M : ℝ) * ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
            1 / batchEscapeProb (staticSingleEscapeProb φ ε G k) M :=
          mul_le_mul_of_nonneg_left hhtb (Nat.cast_nonneg M)
      _ = ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
            evalCost (staticSingleEscapeProb φ ε G k) M := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [evalCost_def, batchEscapeProb_def, mul_one_div]
  linarith

omit [Fintype X] [Nonempty X] [NeZero N] in
/-- Evaluation-minimal budget: the layered evaluation bound
$M \mapsto N + \sum_{k \in s} E_k(M)$ is non-decreasing on $M \ge 1$ and minimized at $M = 1$,
where it equals $N + \sum_{k \in s} 1 / q_k$. -/
theorem minbudget_evalCost_mono {ι : Type*} (N : ℕ) (s : Finset ι) (q : ι → ℝ)
    (hq : ∀ k ∈ s, 0 < q k ∧ q k ≤ 1) :
    MonotoneOn (fun M : ℕ ↦ (N : ℝ) + ∑ k ∈ s, evalCost (q k) M) (Set.Ici 1) ∧
    ∀ M : ℕ, 1 ≤ M →
      (N : ℝ) + ∑ k ∈ s, 1 / q k ≤ (N : ℝ) + ∑ k ∈ s, evalCost (q k) M := by
  refine ⟨fun M₁ hM₁ M₂ hM₂ hle ↦ ?_, fun M hM ↦ ?_⟩
  · have hsum := Finset.sum_le_sum fun k hk ↦ evalCost_mono (hq k hk).1 (hq k hk).2 hM₁ hM₂ hle
    dsimp only; linarith
  · have hsum := Finset.sum_le_sum fun k hk ↦ evalCost_one_le (hq k hk).1 (hq k hk).2 hM
    linarith

/-- At $M = 1$, the static evaluation-cost bound equals $N + D$, where $D = \sum_k 1 / q_k$ is the
landscape difficulty. -/
theorem minbudget_one_eq_difficulty (φ : X → ℝ) (ε : ℝ) (P₀ : Population X N)
    (G : Population X N → PMF X) :
    (N : ℝ) + (∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
      evalCost (staticSingleEscapeProb φ ε G k) 1) =
    (N : ℝ) + landscapeDifficulty φ ε P₀ (fun _ ↦ G) := by
  rw [landscapeDifficulty_def]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [evalCost_one, staticSingleEscapeProb_def]

omit [Fintype X] [Nonempty X] [NeZero N] in
/-- Evaluation–round Pareto frontier: as budget $M \ge 1$ grows,
(1) the evaluation bound $N + \sum_{k \in s} E_k(M)$ is non-decreasing, (2) the round bound
$\sum_{k \in s} 1 / (1 - (1 - q_k)^M)$ is non-increasing, and (3) as $M \to \infty$, the round
bound converges to $|s|$ (one round per transient level). -/
theorem pareto_frontier_eval_round {ι : Type*} (N : ℕ) (s : Finset ι) (q : ι → ℝ)
    (hq : ∀ k ∈ s, 0 < q k ∧ q k ≤ 1) :
    MonotoneOn (fun M : ℕ ↦ (N : ℝ) + ∑ k ∈ s, evalCost (q k) M) (Set.Ici 1) ∧
    AntitoneOn (fun M : ℕ ↦ ∑ k ∈ s, 1 / batchEscapeProb (q k) M) (Set.Ici 1) ∧
    Tendsto (fun M : ℕ ↦ ∑ k ∈ s, 1 / batchEscapeProb (q k) M) atTop (𝓝 (s.card : ℝ)) := by
  refine ⟨(minbudget_evalCost_mono N s q hq).1, fun M₁ (hM₁ : 1 ≤ M₁) M₂ _ hle ↦ ?_, ?_⟩
  · refine Finset.sum_le_sum fun k hk ↦ ?_
    have hp1 : 0 < batchEscapeProb (q k) M₁ := batchEscapeProb_pos (hq k hk).1 (hq k hk).2 hM₁
    have hp_le : batchEscapeProb (q k) M₁ ≤ batchEscapeProb (q k) M₂ := by
      rw [batchEscapeProb_def, batchEscapeProb_def]
      exact sub_le_sub_left (pow_le_pow_of_le_one (sub_nonneg.mpr (hq k hk).2)
        (by linarith [(hq k hk).1]) hle) 1
    exact one_div_le_one_div_of_le hp1 hp_le
  · have hlim_each : ∀ k ∈ s,
        Tendsto (fun M : ℕ ↦ 1 / batchEscapeProb (q k) M) atTop (𝓝 (1 : ℝ)) := fun k hk ↦ by
      have ha_lt : |1 - q k| < 1 :=
        abs_lt.mpr ⟨by linarith [(hq k hk).2], by linarith [(hq k hk).1]⟩
      have hpow : Tendsto (fun M : ℕ ↦ (1 - q k) ^ M) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_abs_lt_one ha_lt
      have hden : Tendsto (fun M : ℕ ↦ batchEscapeProb (q k) M) atTop (𝓝 1) := by
        simpa [batchEscapeProb_def] using tendsto_const_nhds.sub hpow
      simpa [one_div] using hden.inv₀ one_ne_zero
    have hsum := tendsto_finsetSum s hlim_each
    simpa using hsum

end EvaluationBudget

/-! ### 2. Coupled EM-SGS -/

section EMSGS

/-- Joint trajectory state `(pop, proposal)` tracked by Algorithm 2. -/
@[ext] structure EmsgsState (X : Type*) (N : ℕ) where
  /-- Current elite population $P_t \in \Omega_N$. -/
  pop : Population X N
  /-- Proposal sampled at round $t$ (`none` at initialization $t = 0$). -/
  proposal : Option X

instance instMeasurableSpaceEmsgsState (X : Type*) (N : ℕ) :
    MeasurableSpace (EmsgsState X N) := ⊤

instance instDiscreteMeasurableSpaceEmsgsState (X : Type*) (N : ℕ) :
    DiscreteMeasurableSpace (EmsgsState X N) := ⟨fun _ ↦ trivial⟩

noncomputable instance instFintypeEmsgsState (X : Type*) [Fintype X] (N : ℕ) :
    Fintype (EmsgsState X N) :=
  Fintype.ofEquiv (Population X N × Option X)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun s ↦ (s.pop, s.proposal), fun _ ↦ rfl, fun _ ↦ rfl⟩

variable {X : Type*} [Fintype X] [Nonempty X] {N : ℕ} [NeZero N]

/-- Sequential ($M = 1$) level-adaptive population path law underlying EM-SGS. -/
noncomputable def emsgsPathLaw (ν₀ : Measure (Population X N)) (φ : X → ℝ) (ε : ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (depth : Fin (numLevels φ) → ℕ)
    (sel : Population X N → (Fin 1 → X) → Population X N) : Measure (ℕ → Population X N) :=
  levelAdaptivePathLaw ν₀ φ ε Gfam depth 1 sel

lemma emsgsPathLaw_def (ν₀ : Measure (Population X N)) (φ : X → ℝ) (ε : ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (depth : Fin (numLevels φ) → ℕ)
    (sel : Population X N → (Fin 1 → X) → Population X N) :
    emsgsPathLaw ν₀ φ ε Gfam depth sel = levelAdaptivePathLaw ν₀ φ ε Gfam depth 1 sel := (rfl)

instance instIsProbabilityMeasureEmsgsPathLaw (ν₀ : Measure (Population X N))
    [IsProbabilityMeasure ν₀] (φ : X → ℝ) (ε : ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (depth : Fin (numLevels φ) → ℕ)
    (sel : Population X N → (Fin 1 → X) → Population X N) :
    IsProbabilityMeasure (emsgsPathLaw ν₀ φ ε Gfam depth sel) := by
  rw [emsgsPathLaw_def]; infer_instance

/-- Coupled one-step PMF for Algorithm 2: draws $y \sim p$ and emits
`EmsgsState.mk (sel P (fun _ ↦ y)) (some y)` so both population and proposal are tracked. -/
noncomputable def emsgsCoupledStepPMF (sel : Population X N → (Fin 1 → X) → Population X N)
    (p : PMF X) (P : Population X N) : PMF (EmsgsState X N) :=
  p.map fun y ↦ EmsgsState.mk (sel P (fun _ ↦ y)) (some y)

/-- Coupled step kernel on trajectories of `EmsgsState X N` for Algorithm 2. -/
noncomputable def emsgsCoupledStepKernel (φ : X → ℝ) (ε : ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (depth : Fin (numLevels φ) → ℕ)
    (sel : Population X N → (Fin 1 → X) → Population X N) (t : ℕ) :
    ProbabilityTheory.Kernel ((_ : Finset.Iic t) → EmsgsState X N) (EmsgsState X N) :=
  ProbabilityTheory.Kernel.ofPMF fun u ↦
    let hist : Fin (t + 1) → Population X N :=
      fun i ↦ (u ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩).pop
    emsgsCoupledStepPMF sel
      (levelAdaptiveKernel φ ε Gfam depth t hist (hist (Fin.last t))) (hist (Fin.last t))

instance instIsMarkovKernelEmsgsCoupledStepKernel (φ : X → ℝ) (ε : ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (depth : Fin (numLevels φ) → ℕ)
    (sel : Population X N → (Fin 1 → X) → Population X N) (t : ℕ) :
    ProbabilityTheory.IsMarkovKernel (emsgsCoupledStepKernel φ ε Gfam depth sel t) :=
  inferInstanceAs (ProbabilityTheory.IsMarkovKernel (ProbabilityTheory.Kernel.ofPMF _))

private instance instIsProbabilityMeasureEmsgsInitMap (ν₀ : Measure (Population X N))
    [IsProbabilityMeasure ν₀] :
    IsProbabilityMeasure (ν₀.map fun P ↦ EmsgsState.mk P (none : Option X)) := by
  refine ⟨?_⟩
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- Joint trajectory measure on `ℕ → EmsgsState X N` for EM-SGS. -/
noncomputable def emsgsCoupledPathLaw (ν₀ : Measure (Population X N)) (φ : X → ℝ) (ε : ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (depth : Fin (numLevels φ) → ℕ)
    (sel : Population X N → (Fin 1 → X) → Population X N) : Measure (ℕ → EmsgsState X N) :=
  ProbabilityTheory.Kernel.trajMeasure (ν₀.map fun P ↦ EmsgsState.mk P (none : Option X))
    (emsgsCoupledStepKernel φ ε Gfam depth sel)

instance instIsProbabilityMeasureEmsgsCoupledPathLaw (ν₀ : Measure (Population X N))
    [IsProbabilityMeasure ν₀] (φ : X → ℝ) (ε : ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (depth : Fin (numLevels φ) → ℕ)
    (sel : Population X N → (Fin 1 → X) → Population X N) :
    IsProbabilityMeasure (emsgsCoupledPathLaw ν₀ φ ε Gfam depth sel) :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.Kernel.trajMeasure _ _))

omit [Fintype X] [Nonempty X] in
private noncomputable def popHead (P : Population X N) : X :=
  P.1.toList.head (List.ne_nil_of_length_pos
    (by rw [Finset.length_toList]; exact (Population.val_nonempty P).card_pos))

omit [Fintype X] [Nonempty X] in
/-- Realized proposal $y_t$ drawn at round $t$ along a coupled EM-SGS path. -/
noncomputable def emsgsRealizedProposal (ω : ℕ → EmsgsState X N) (t : ℕ) : X :=
  (ω (t + 1)).proposal.getD (popHead (ω 0).pop)

omit [Fintype X] [Nonempty X] [NeZero N] in
/-- Set of distinct molecules scored by a memoized sequential run starting from pool $P_0$ and
proposing $y_0, \dots, y_{\tau - 1}$ over $\tau$ rounds (`\label{alg:emsgs}`, lines 2060–2067). -/
def distinctScoredSet [DecidableEq X] (P₀ : Population X N) (y : ℕ → X) (τ : ℕ) : Finset X :=
  P₀.1 ∪ (Finset.range τ).image y

omit [Fintype X] [Nonempty X] [NeZero N] in
/-- Running memoization cache in EM-SGS: initialized at $P_0$, inserts $y_t$
only on cache misses. -/
def emsgsCoupledCache [DecidableEq X] (P₀ : Population X N) (y : ℕ → X) : ℕ → Finset X
  | 0 => P₀.1
  | t + 1 =>
    let C := emsgsCoupledCache P₀ y t
    if y t ∈ C then C else insert (y t) C

omit [Fintype X] [Nonempty X] [NeZero N] in
lemma emsgsCoupledCache_eq_distinctScoredSet [DecidableEq X] (P₀ : Population X N) (y : ℕ → X)
    (τ : ℕ) : emsgsCoupledCache P₀ y τ = distinctScoredSet P₀ y τ := by
  induction τ with
  | zero => simp [emsgsCoupledCache, distinctScoredSet]
  | succ t ih =>
    simp only [emsgsCoupledCache, distinctScoredSet, Finset.range_add_one,
      Finset.image_insert] at *
    rw [ih]
    split_ifs with h
    · ext z; simp only [Finset.mem_union, Finset.mem_insert] at h ⊢
      constructor
      · exact fun hz ↦ hz.elim Or.inl fun hz' ↦ Or.inr (Or.inr hz')
      · rintro (hz | (rfl | hz))
        · exact Or.inl hz
        · exact h
        · exact Or.inr hz
    · ext z; simp only [Finset.mem_insert, Finset.mem_union]; tauto

omit [Fintype X] [Nonempty X] [NeZero N] in
/-- Realized distinct oracle-evaluation count under memoization. -/
def distinctEvalCount [DecidableEq X] (P₀ : Population X N) (y : ℕ → X) (τ : ℕ) : ℕ :=
  (distinctScoredSet P₀ y τ).card

/-- Early-stopping round count on proposal stream $y$: stops at the first round $t < \tau$ where
$y_t \in \mathcal{N}_\varepsilon$ if one occurs before $\tau$ (`\label{alg:emsgs}`,
lines 2068–2070). -/
noncomputable def earlyStopRounds (φ : X → ℝ) (ε : ℝ) (y : ℕ → X) (τ : ℕ) : ℕ := by
  classical
  exact if h : ∃ t < τ, y t ∈ targetSet φ ε then Nat.find h + 1 else τ

/-- Early-stopped sequential evaluation count $N + \mathrm{earlyStopRounds}$.
-/
noncomputable def earlyStopEvalCount (N : ℕ) (φ : X → ℝ) (ε : ℝ) (y : ℕ → X) (τ : ℕ) : ℕ :=
  N + earlyStopRounds φ ε y τ

omit [Fintype X] [Nonempty X] [NeZero N] in
/-- Memoization never increases oracle calls relative to plain sequential scoring:
`distinctEvalCount P₀ y τ ≤ N + τ` pointwise. -/
theorem distinctEvalCount_le_evalCount_one [DecidableEq X] (P₀ : Population X N) (y : ℕ → X)
    (τ : ℕ) : distinctEvalCount P₀ y τ ≤ N + τ := by
  calc (P₀.1 ∪ (Finset.range τ).image y).card
      ≤ P₀.1.card + ((Finset.range τ).image y).card := Finset.card_union_le _ _
    _ ≤ N + (Finset.range τ).card := by
        rw [P₀.2]; exact Nat.add_le_add_left Finset.card_image_le N
    _ = N + τ := by rw [Finset.card_range]

omit [NeZero N] in
/-- Early stopping never increases rounds beyond $\tau$: `earlyStopEvalCount N φ ε y τ ≤ N + τ`. -/
theorem earlyStopEvalCount_le_evalCount_one (N : ℕ) (φ : X → ℝ) (ε : ℝ) (y : ℕ → X) (τ : ℕ) :
    earlyStopEvalCount N φ ε y τ ≤ N + τ := by
  classical
  dsimp [earlyStopEvalCount, earlyStopRounds]
  split_ifs with h
  · have hlt := (Nat.find_spec h).1; omega
  · exact le_rfl

omit [NeZero N] in
/-- Combining memoization with early stopping satisfies
`distinctEvalCount P₀ y (earlyStopRounds φ ε y τ) ≤ earlyStopEvalCount N φ ε y τ ≤ N + τ`. -/
theorem distinctEvalCount_le_earlyStopEvalCount [DecidableEq X] (P₀ : Population X N) (φ : X → ℝ)
    (ε : ℝ) (y : ℕ → X) (τ : ℕ) :
    distinctEvalCount P₀ y (earlyStopRounds φ ε y τ) ≤ earlyStopEvalCount N φ ε y τ ∧
      earlyStopEvalCount N φ ε y τ ≤ N + τ :=
  ⟨distinctEvalCount_le_evalCount_one P₀ y _, earlyStopEvalCount_le_evalCount_one N φ ε y τ⟩

/-- At $M = 1$, $T_k(m) \le 1 / q_k^m$ since $p_k^m = q_k^m$. -/
theorem profileExitTime_one_le_inv_windowSingleEscapeProb {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ)
    {ε α : ℝ} (hε : 0 ≤ ε) (G : (Fin m → Population X N) → GenKernelSpace X N)
    (hpos : HasWindowUniformPositivity hm α G) {k : Fin (numLevels φ)}
    (hkt : k < targetLevel φ ε) (hk_inh : ∃ P : Population X N, level φ ε P = k) :
    profileExitTime (learningProfile hm φ ε G k) 1 m ≤ 1 / windowSingleEscapeProb hm φ ε G k := by
  refine (profileExitTime_learningProfile_le_inv_windowBatchEscapeProb hm φ hε le_rfl G hpos hkt
    hk_inh).trans_eq ?_
  rw [windowBatchEscapeProb_def, batchEscapeProb_one]

/-- At $M = 1$, the strict level sojourn target satisfies $T_k^{\mathrm{strict}}(m) \le 1 / q_k^m$
for every transient level $k \ge k_0$. -/
theorem levelSojournTarget_strictLearningProfile_one_le_inv_windowSingleEscapeProb
    {m : ℕ} (hm : 1 ≤ m) (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε) (P₀ : Population X N)
    (G : (Fin m → Population X N) → GenKernelSpace X N)
    (hpos : HasWindowUniformPositivity hm α G) {k : Fin (numLevels φ)}
    (hk0 : level φ ε P₀ ≤ k) (hkt : k < targetLevel φ ε) :
    levelSojournTarget (level φ ε P₀) (strictLearningProfile hm φ ε G) 1 m k ≤
      1 / windowSingleEscapeProb hm φ ε G k := by
  obtain ⟨P, hP⟩ := exists_population_at_level_of_le φ ε hk0 hkt.le
  have hq_pos : 0 < windowSingleEscapeProb hm φ ε G k :=
    windowSingleEscapeProb_pos hm φ hε G hpos hkt ⟨P, hP⟩
  have hq_le1 : windowSingleEscapeProb hm φ ε G k ≤ 1 :=
    windowSingleEscapeProb_le_one hm φ ε G k
  by_cases hk_eq : k = level φ ε P₀
  · subst hk_eq
    simp only [levelSojournTarget_apply, ↓reduceIte, profileLift_def, pow_one, sub_sub_cancel]
    exact one_div_le_one_div_of_le hq_pos
      (windowSingleEscapeProb_le_strictLearningProfile hm φ ε G hm
        ⟨fun _ ↦ P, const_mem_strictProfileWindowSet_self φ ε hP⟩)
  · simp only [levelSojournTarget_apply, hk_eq, ↓reduceIte]
    have hlt : ∃ P_lt : Population X N, level φ ε P_lt < k :=
      ⟨P₀, lt_of_le_of_ne hk0 (Ne.symm hk_eq)⟩
    have hsm_pos : 0 < profileLift 1 (strictLearningProfile hm φ ε G k) m := by
      rw [profileLift_def, pow_one, sub_sub_cancel]
      exact strictLearningProfile_pos hm φ hε G hpos hkt
        ⟨fun _ ↦ P, const_mem_strictProfileWindowSet_self φ ε hP⟩
    have hsm_le : profileLift 1 (strictLearningProfile hm φ ε G k) m ≤ 1 := by
      rw [profileLift_def, pow_one, sub_sub_cancel]
      exact strictLearningProfile_le_one hm φ ε G k m
    have hsum_L : Summable (fun s : ℕ ↦
        ∏ i ∈ Finset.range s,
          (1 - profileLift 1 (strictLearningProfile hm φ ε G k) (min (i + 1) m))) := by
      have heq : (fun s : ℕ ↦ ∏ i ∈ Finset.range s,
            (1 - profileLift 1 (strictLearningProfile hm φ ε G k) (min (i + 1) m))) =
          fun s ↦ ∏ i ∈ Finset.range s,
            (1 - profileLift 1 (strictLearningProfile hm φ ε G k) (min i (m - 1) + 1)) := by
        ext s; exact Finset.prod_congr rfl fun i _ ↦ by congr 2; omega
      rw [heq]
      exact summable_satSojournSeries
        (p := fun j ↦ profileLift 1 (strictLearningProfile hm φ ε G k) (j + 1))
        (m := m - 1) (by rwa [Nat.sub_add_cancel hm]) (by rwa [Nat.sub_add_cancel hm])
    have hsum_R : Summable (fun s : ℕ ↦ (1 - windowSingleEscapeProb hm φ ε G k) ^ s) :=
      summable_geometric_of_lt_one (sub_nonneg.mpr hq_le1) (sub_lt_self 1 hq_pos)
    rw [profileExitTime_eq_tsum hm hsm_pos hsm_le]
    have hgeom : (∑' s : ℕ, (1 - windowSingleEscapeProb hm φ ε G k) ^ s) =
        1 / windowSingleEscapeProb hm φ ε G k := by
      rw [tsum_geometric_of_lt_one (sub_nonneg.mpr hq_le1) (sub_lt_self 1 hq_pos),
        sub_sub_cancel, one_div]
    rw [← hgeom]
    refine hsum_L.tsum_le_tsum (fun s ↦ ?_) hsum_R
    rw [show (1 - windowSingleEscapeProb hm φ ε G k) ^ s =
        ∏ _i ∈ Finset.range s, (1 - windowSingleEscapeProb hm φ ε G k) by simp]
    refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ sub_le_sub_left ?_ 1
    · rw [profileLift_def, pow_one, sub_sub_cancel]
      exact sub_nonneg.mpr (strictLearningProfile_le_one hm φ ε G k _)
    · rw [profileLift_def, pow_one, sub_sub_cancel]
      exact windowSingleEscapeProb_le_strictLearningProfile hm φ ε G
        (le_min (Nat.succ_pos i) hm)
        (strictProfileWindowSet_nonempty_of_lt φ ε k _ hlt ⟨P, hP⟩)

omit [Nonempty X] [NeZero N] in
private lemma emsgsCoupledStepPMF_fst_eq (sel : Population X N → (Fin 1 → X) → Population X N)
    (p : PMF X) (P : Population X N) (C : Set (Population X N)) :
    (emsgsCoupledStepPMF sel p P).toMeasure (EmsgsState.pop ⁻¹' C) =
      (stepPMF 1 sel (fun _ ↦ p) P).toMeasure C := by
  let _ : MeasurableSpace X := ⊤
  let _ : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  have hiid : prodPMF (fun _ : Fin 1 ↦ p) = p.map (fun y (_ : Fin 1) ↦ y) := by
    ext c
    rw [prodPMF_apply, Fin.prod_univ_one, PMF.map_apply]
    symm
    have hconst : (fun _ : Fin 1 ↦ c 0) = c := funext fun i ↦ by fin_cases i; rfl
    rw [tsum_eq_single (c 0)]
    · simp [hconst]
    · intro y hy; split_ifs with heq
      · exact absurd (congrFun heq 0).symm hy
      · rfl
  dsimp [emsgsCoupledStepPMF]
  rw [stepPMF_def, hiid, PMF.map_comp,
    ← PMF.toMeasure_map (fun y ↦ EmsgsState.mk (sel P fun _ ↦ y) (some y)) p
      Measurable.of_discrete,
    ← PMF.toMeasure_map (sel P ∘ fun y (_ : Fin 1) ↦ y) p Measurable.of_discrete,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  rfl

private lemma emsgsCoupledPathLaw_inter_succ (ν₀ : Measure (Population X N)) [SFinite ν₀]
    (φ : X → ℝ) (ε : ℝ) (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (depth : Fin (numLevels φ) → ℕ)
    (sel : Population X N → (Fin 1 → X) → Population X N) (t : ℕ)
    {B : Set (ℕ → EmsgsState X N)} (hB : MeasurableSet[Filtration.piLE t] B)
    (C : Set (EmsgsState X N)) :
    emsgsCoupledPathLaw ν₀ φ ε Gfam depth sel
        (B ∩ (fun ω : ℕ → EmsgsState X N ↦ ω (t + 1)) ⁻¹' C) =
      ∫⁻ ω in B,
        (emsgsCoupledStepPMF sel
          (levelAdaptiveKernel φ ε Gfam depth t (fun i ↦ (ω i.1).pop) (ω t).pop)
          (ω t).pop).toMeasure C ∂emsgsCoupledPathLaw ν₀ φ ε Gfam depth sel := by
  rw [Filtration.piLE_eq_comap_frestrictLe] at hB; obtain ⟨A, hA, rfl⟩ := hB
  have hC : MeasurableSet C := MeasurableSet.of_discrete
  have hpre : Measurable (Preorder.frestrictLe (π := fun _ : ℕ ↦ EmsgsState X N) t) :=
    Preorder.measurable_frestrictLe t
  have hpair : Measurable (fun ω : ℕ → EmsgsState X N ↦
      (Preorder.frestrictLe t ω, ω (t + 1))) := hpre.prodMk (measurable_pi_apply (t + 1))
  have hfib : Preorder.frestrictLe t ⁻¹' A ∩
        (fun ω : ℕ → EmsgsState X N ↦ ω (t + 1)) ⁻¹' C =
      (fun ω : ℕ → EmsgsState X N ↦ (Preorder.frestrictLe t ω, ω (t + 1))) ⁻¹'
        (A ×ˢ C) := rfl
  rw [hfib, ← Measure.map_apply hpair (hA.prod hC), emsgsCoupledPathLaw,
    ← ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite,
    Measure.compProd_apply_prod hA hC, setLIntegral_map hA (Kernel.measurable_coe _ hC) hpre]
  refine setLIntegral_congr_fun (hA.preimage hpre) fun ω _ ↦ ?_
  rw [emsgsCoupledStepKernel, ProbabilityTheory.Kernel.ofPMF_apply]; rfl

private lemma emsgsCoupledPathLaw_inter_succ_fst_le_real (P₀ : Population X N) (φ : X → ℝ)
    (ε : ℝ) (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (depth : Fin (numLevels φ) → ℕ)
    (sel : Population X N → (Fin 1 → X) → Population X N) (t : ℕ)
    {B : Set (ℕ → EmsgsState X N)} (hB : MeasurableSet[Filtration.piLE t] B)
    (C : Set (Population X N)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ ω ∈ B, (stepPMF 1 sel
      (fun _ ↦ levelAdaptiveKernel φ ε Gfam depth t (fun i ↦ (ω i.1).pop) (ω t).pop)
      (ω t).pop).toMeasure C ≤ ENNReal.ofReal c) :
    (emsgsCoupledPathLaw (Measure.dirac P₀) φ ε Gfam depth sel).real
      (B ∩ (fun ω : ℕ → EmsgsState X N ↦ (ω (t + 1)).pop) ⁻¹' C) ≤
      c * (emsgsCoupledPathLaw (Measure.dirac P₀) φ ε Gfam depth sel).real B := by
  have hle : emsgsCoupledPathLaw (Measure.dirac P₀) φ ε Gfam depth sel
        (B ∩ (fun ω : ℕ → EmsgsState X N ↦ (ω (t + 1)).pop) ⁻¹' C) ≤
      ENNReal.ofReal c * emsgsCoupledPathLaw (Measure.dirac P₀) φ ε Gfam depth sel B := by
    change emsgsCoupledPathLaw (Measure.dirac P₀) φ ε Gfam depth sel
        (B ∩ (fun ω : ℕ → EmsgsState X N ↦ ω (t + 1)) ⁻¹' (EmsgsState.pop ⁻¹' C)) ≤ _
    rw [emsgsCoupledPathLaw_inter_succ (Measure.dirac P₀) φ ε Gfam depth sel t hB]
    calc ∫⁻ ω in B,
          (emsgsCoupledStepPMF sel
            (levelAdaptiveKernel φ ε Gfam depth t (fun i ↦ (ω i.1).pop) (ω t).pop)
            (ω t).pop).toMeasure (EmsgsState.pop ⁻¹' C)
            ∂emsgsCoupledPathLaw (Measure.dirac P₀) φ ε Gfam depth sel
        ≤ ∫⁻ _ in B, ENNReal.ofReal c
            ∂emsgsCoupledPathLaw (Measure.dirac P₀) φ ε Gfam depth sel :=
          setLIntegral_mono' (Filtration.piLE.le t _ hB) fun ω hω ↦ by
            rw [emsgsCoupledStepPMF_fst_eq]; exact hc ω hω
      _ = ENNReal.ofReal c * emsgsCoupledPathLaw (Measure.dirac P₀) φ ε Gfam depth sel B :=
          setLIntegral_const B (ENNReal.ofReal c)
  simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] using
    ENNReal.toReal_mono (by finiteness) hle

private lemma emsgsCoupledPathLaw_map_eval_zero (P₀ : Population X N) (φ : X → ℝ) (ε : ℝ)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (depth : Fin (numLevels φ) → ℕ)
    (sel : Population X N → (Fin 1 → X) → Population X N) :
    ∀ᵐ ω ∂(emsgsCoupledPathLaw (Measure.dirac P₀) φ ε Gfam depth sel),
      ω 0 = EmsgsState.mk P₀ (none : Option X) := by
  let μ := emsgsCoupledPathLaw (Measure.dirac P₀) φ ε Gfam depth sel
  have hmap : μ.map (fun ω ↦ ω 0) = Measure.dirac (EmsgsState.mk P₀ (none : Option X)) := by
    have hcomp : (fun ω : ℕ → EmsgsState X N ↦ ω 0) =
        (fun u : ((_ : Finset.Iic (0 : ℕ)) → EmsgsState X N) ↦
          u ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘ Preorder.frestrictLe 0 := rfl
    have hid : (fun u : ((_ : Finset.Iic (0 : ℕ)) → EmsgsState X N) ↦
          u ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
        (MeasurableEquiv.piUnique fun _ : Finset.Iic (0 : ℕ) ↦ EmsgsState X N).symm = id := by
      funext P; simp [MeasurableEquiv.piUnique, Equiv.piUnique, uniqueElim_const]
    dsimp only [μ, emsgsCoupledPathLaw]
    rw [hcomp,
      ← Measure.map_map (g := fun u : (_ : Finset.Iic (0 : ℕ)) → EmsgsState X N ↦
        u ⟨0, Finset.mem_Iic.2 le_rfl⟩) (by fun_prop) (Preorder.measurable_frestrictLe 0),
      ProbabilityTheory.Kernel.trajMeasure,
      Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
      ProbabilityTheory.Kernel.traj_map_frestrictLe, ProbabilityTheory.Kernel.partialTraj_self,
      Measure.id_comp, Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _), hid,
      Measure.map_id, Measure.map_dirac]
  rw [ae_iff]
  change μ ((fun ω ↦ ω 0) ⁻¹' {EmsgsState.mk P₀ (none : Option X)}ᶜ) = 0
  rw [← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete, hmap,
    Measure.dirac_apply' _ MeasurableSet.of_discrete]
  simp

private lemma ae_coupled_step_emsgsCoupledPathLaw (ν₀ : Measure (Population X N)) [SFinite ν₀]
    (φ : X → ℝ) (ε : ℝ) (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (depth : Fin (numLevels φ) → ℕ) (sel : Population X N → (Fin 1 → X) → Population X N) :
    ∀ᵐ ω ∂(emsgsCoupledPathLaw ν₀ φ ε Gfam depth sel), ∀ t : ℕ,
      (ω (t + 1)).proposal = some (emsgsRealizedProposal ω t) ∧
      (ω (t + 1)).pop = sel (ω t).pop (fun _ ↦ emsgsRealizedProposal ω t) := by
  rw [ae_all_iff]; intro t
  let bad : Set (((_ : Finset.Iic t) → EmsgsState X N) × EmsgsState X N) :=
    {p | ¬ (p.2.proposal = some (p.2.proposal.getD
        (popHead (p.1 ⟨0, Finset.mem_Iic.2 (Nat.zero_le t)⟩).pop)) ∧
      p.2.pop = sel (p.1 ⟨t, Finset.mem_Iic.2 le_rfl⟩).pop
        (fun _ ↦ p.2.proposal.getD
          (popHead (p.1 ⟨0, Finset.mem_Iic.2 (Nat.zero_le t)⟩).pop)))}
  have hbad : MeasurableSet bad := (Set.toFinite bad).measurableSet
  have hpair : Measurable (fun ω : ℕ → EmsgsState X N ↦
      (Preorder.frestrictLe t ω, ω (t + 1))) :=
    (Preorder.measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1))
  rw [ae_iff]
  change emsgsCoupledPathLaw ν₀ φ ε Gfam depth sel
      ((fun ω ↦ (Preorder.frestrictLe t ω, ω (t + 1))) ⁻¹' bad) = 0
  dsimp only [emsgsCoupledPathLaw]
  rw [← Measure.map_apply hpair hbad,
    ← ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite,
    Measure.compProd_apply hbad]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun u ↦ ?_)
  change (emsgsCoupledStepKernel φ ε Gfam depth sel t u) (Prod.mk u ⁻¹' bad) = 0
  dsimp only [emsgsCoupledStepKernel]
  rw [ProbabilityTheory.Kernel.ofPMF_apply,
    PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete]
  refine Set.disjoint_left.mpr fun z hz hnot ↦ ?_
  dsimp only [emsgsCoupledStepPMF] at hz
  rw [PMF.mem_support_map_iff] at hz
  obtain ⟨y, -, rfl⟩ := hz
  exact hnot ⟨rfl, rfl⟩

private lemma emsgs_prefix_mono_set_measurable (t : ℕ) (φ : X → ℝ) (ε : ℝ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ EmsgsState X N) t]
      {ω : ℕ → EmsgsState X N |
        ∀ j ≤ t, ∀ j' ≤ j, levelNat φ ε (ω j').pop ≤ levelNat φ ε (ω j).pop} := by
  have heq : {ω : ℕ → EmsgsState X N |
        ∀ j ≤ t, ∀ j' ≤ j, levelNat φ ε (ω j').pop ≤ levelNat φ ε (ω j).pop} =
      ⋂ j ∈ Finset.Iic t, ⋂ j' ∈ Finset.Iic j,
        {ω : ℕ → EmsgsState X N |
          levelNat φ ε (ω j').pop ≤ levelNat φ ε (ω j).pop} := by
    ext ω; simp [Finset.mem_Iic]
  rw [heq]
  refine MeasurableSet.biInter (Finset.Iic t).countable_toSet fun j hj ↦
    MeasurableSet.biInter (Finset.Iic j).countable_toSet fun j' hj' ↦ ?_
  have h1 : Measurable[Filtration.piLE t]
      (fun ω : ℕ → EmsgsState X N ↦ levelNat φ ε (ω j').pop) :=
    (measurable_of_countable (levelNat φ ε)).comp
      ((Measurable.of_discrete : Measurable (EmsgsState.pop : EmsgsState X N → Population X N)).comp
        ((Filtration.adapted_piLE j').mono
          (Filtration.piLE.mono ((Finset.mem_Iic.mp hj').trans (Finset.mem_Iic.mp hj))) le_rfl))
  have h2 : Measurable[Filtration.piLE t]
      (fun ω : ℕ → EmsgsState X N ↦ levelNat φ ε (ω j).pop) :=
    (measurable_of_countable (levelNat φ ε)).comp
      ((Measurable.of_discrete : Measurable (EmsgsState.pop : EmsgsState X N → Population X N)).comp
        ((Filtration.adapted_piLE j).mono
          (Filtration.piLE.mono (Finset.mem_Iic.mp hj)) le_rfl))
  exact measurableSet_le h1 h2

omit [Fintype X] [Nonempty X] [NeZero N] in
private lemma integral_finset_sum_real {Ω ι : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    ∫ ω, (∑ k ∈ s, f k ω) ∂μ = ∑ k ∈ s, ∫ ω, f k ω ∂μ := by
  have hboth : ∀ t : Finset ι, (∀ k ∈ t, Integrable (f k) μ) →
      Integrable (fun ω ↦ ∑ k ∈ t, f k ω) μ ∧
        ∫ ω, (∑ k ∈ t, f k ω) ∂μ = ∑ k ∈ t, ∫ ω, f k ω ∂μ := by
    intro t; induction t using Finset.cons_induction with
    | empty => intro _; simp
    | cons a t _ ih =>
      intro ht
      obtain ⟨hint_t, heq_t⟩ := ih fun k hk ↦ ht k (Finset.mem_cons_of_mem hk)
      have ha := ht a (Finset.mem_cons_self a t)
      simp_rw [Finset.sum_cons]
      exact ⟨ha.add hint_t, by rw [integral_add ha hint_t, heq_t]⟩
  exact (hboth s hf).2

/-- Guarantee for coupled EM-SGS: on
`emsgsCoupledPathLaw (Measure.dirac P₀) φ ε Gfam depth sel`, tracking both the population trajectory
`P_t = (ω t).pop` and realized proposal stream `y_t = emsgsRealizedProposal ω t`:
1. hits $\Omega^*$ almost surely ($\tau_\varepsilon < \infty$ a.s.);
2. satisfies $\mathbb{E}[N + \tau_\varepsilon \mid P_0] \le N + \sum_{k=k_0}^{K(\varepsilon)-1}
   T_k(m_k) \le N + \sum_{k=k_0}^{K(\varepsilon)-1} 1 / q_k^{m_k}$;
3. almost surely, the coupled memoization + early-stopping evaluation count satisfies
   `distinctEvalCount P₀ (y ω) (earlyStopRounds φ ε (y ω) τ) ≤ earlyStopEvalCount N φ ε (y ω) τ ≤
   evalCount 1 φ ε Pseq ω`;
4. and when $P_0 \notin \Omega^*$, early stopping stops at the exact first target proposal
   `earlyStopRounds φ ε (y ω) τ = τ` almost surely. -/
theorem prop_emsgs [DecidableEq X] (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε) (P₀ : Population X N)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (depth : Fin (numLevels φ) → ℕ) (hdepth : ∀ k : Fin (numLevels φ), 1 ≤ depth k)
    (sel : Population X N → (Fin 1 → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    (hpos : ∀ k : Fin (numLevels φ), HasWindowUniformPositivity (hdepth k) α (Gfam (depth k))) :
    let μ := emsgsCoupledPathLaw (Measure.dirac P₀) φ ε Gfam depth sel
    let Pseq : ℕ → (ℕ → EmsgsState X N) → Population X N := fun t ω ↦ (ω t).pop
    let y : (ℕ → EmsgsState X N) → ℕ → X := fun ω ↦ emsgsRealizedProposal ω
    let s := Finset.Ico (level φ ε P₀) (targetLevel φ ε)
    (∀ᵐ ω ∂μ, hittingTime φ ε Pseq ω < ⊤) ∧
    (∫ ω, (evalCount 1 φ ε Pseq ω : ℝ) ∂μ ≤
      (N : ℝ) + ∑ k ∈ s,
        profileExitTime (learningProfile (hdepth k) φ ε (Gfam (depth k)) k) 1 (depth k)) ∧
    ((N : ℝ) + ∑ k ∈ s,
        profileExitTime (learningProfile (hdepth k) φ ε (Gfam (depth k)) k) 1 (depth k) ≤
      (N : ℝ) + ∑ k ∈ s, 1 / windowSingleEscapeProb (hdepth k) φ ε (Gfam (depth k)) k) ∧
    (∀ᵐ ω ∂μ,
      distinctEvalCount P₀ (y ω)
        (earlyStopRounds φ ε (y ω) (ENat.toNat (hittingTime φ ε Pseq ω))) ≤
          earlyStopEvalCount N φ ε (y ω) (ENat.toNat (hittingTime φ ε Pseq ω)) ∧
      earlyStopEvalCount N φ ε (y ω) (ENat.toNat (hittingTime φ ε Pseq ω)) ≤
        evalCount 1 φ ε Pseq ω) ∧
    (P₀ ∉ OmegaStar φ ε N → ∀ᵐ ω ∂μ,
      earlyStopRounds φ ε (y ω) (ENat.toNat (hittingTime φ ε Pseq ω)) =
        ENat.toNat (hittingTime φ ε Pseq ω)) := by
  dsimp only
  let μ := emsgsCoupledPathLaw (Measure.dirac P₀) φ ε Gfam depth sel
  let Pseq : ℕ → (ℕ → EmsgsState X N) → Population X N := fun t ω ↦ (ω t).pop
  let y : (ℕ → EmsgsState X N) → ℕ → X := fun ω ↦ emsgsRealizedProposal ω
  have hPadapt : Adapted Filtration.piLE Pseq := fun t ↦
    (Measurable.of_discrete : Measurable (EmsgsState.pop : EmsgsState X N → Population X N)).comp
      (Filtration.adapted_piLE t)
  have hae_step := ae_coupled_step_emsgsCoupledPathLaw (Measure.dirac P₀) φ ε Gfam depth sel
  have hae_init := emsgsCoupledPathLaw_map_eval_zero P₀ φ ε Gfam depth sel
  have hae_mono : ∀ᵐ ω ∂μ, Monotone (fun t ↦ levelNat φ ε (Pseq t ω)) := by
    filter_upwards [hae_step] with ω hω
    exact (monotone_levelNat_of_eliteFitness_le_succ ε (fun t ↦ Pseq t ω) fun t ↦ by
      dsimp [Pseq]; rw [(hω t).2]; exact eliteFitness_le_of_isTopN (hsel _ _)).1
  have hα0 : 0 < α :=
    ((hasWindowUniformPositivity_iff (hdepth 0)).mp (hpos 0) (fun _ ↦ P₀)).pos
  have hα1 : α ≤ 1 :=
    ((hasWindowUniformPositivity_iff (hdepth 0)).mp (hpos 0) (fun _ ↦ P₀)).le_inv_card.trans
      (inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α := X)))
  have hstep_tail : ∀ (t : ℕ) (B : Set (ℕ → EmsgsState X N)),
      MeasurableSet[Filtration.piLE t] B → B ⊆ {ω | Pseq t ω ∈ OmegaTrans φ ε N} →
      μ.real (B ∩ {ω | Pseq (t + 1) ω ∈ OmegaTrans φ ε N}) ≤
        (1 - batchEscapeProb α 1) * μ.real B := fun t B hB _ ↦ by
    refine emsgsCoupledPathLaw_inter_succ_fst_le_real P₀ φ ε Gfam depth sel t hB
      (OmegaTrans φ ε N) (sub_nonneg.mpr (batchEscapeProb_le_one hα1 1)) fun ω _ ↦ ?_
    rw [show 1 - batchEscapeProb α 1 = (1 - α) ^ 1 by simp [batchEscapeProb_def]]
    have hfl := (hasWindowUniformPositivity_iff (hdepth (level φ ε (ω t).pop))).mp
      (hpos (level φ ε (ω t).pop)) (paddedWindow (depth (level φ ε (ω t).pop))
        (fun i : Fin (t + 1) ↦ (ω i.1).pop))
    rw [lastPool_paddedWindow (hdepth _) _] at hfl
    rw [levelAdaptiveKernel_def]
    exact stepPMF_toMeasure_omegaTrans_le φ hε 1 sel (ω t).pop (hsel _) (by
      simpa [Fin.last] using hfl)
  obtain ⟨_, hae_fin, _, hint_tau, _⟩ := geometric_tail_hittingTime μ Filtration.piLE φ ε Pseq
    hPadapt (batchEscapeProb_pos hα0 hα1 le_rfl) (batchEscapeProb_le_one hα1 1) hstep_tail
  have hper : ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
      Integrable (fun ω ↦ ((levelSojourn φ ε Pseq k.1 ω).toNat : ℝ)) μ ∧
      (∫ ω, ((levelSojourn φ ε Pseq k.1 ω).toNat : ℝ) ∂μ ≤
        profileExitTime (learningProfile (hdepth k) φ ε (Gfam (depth k)) k) 1 (depth k)) := by
    intro k hk; rw [Finset.mem_Ico] at hk
    have hk_inh := exists_population_at_level_of_le φ ε hk.1 hk.2.le
    let ρ := learningProfile (hdepth k) φ ε (Gfam (depth k)) k
    let m := depth k
    have hm : 1 ≤ m := hdepth k
    have hr_pos : ∀ j, 0 < profileLift 1 ρ (min (j + 1) m) := fun j ↦ by
      rw [profileLift_def, ← batchEscapeProb_def, batchEscapeProb_one]
      exact learningProfile_pos hm φ hε (Gfam m) (hpos k) hk.2 hk_inh _
    have hr_le1 : ∀ j, profileLift 1 ρ (min (j + 1) m) ≤ 1 := fun j ↦ by
      rw [profileLift_def, ← batchEscapeProb_def, batchEscapeProb_one]
      exact learningProfile_le_one hm φ ε (Gfam m) k _ hk_inh
    have hmin_eq : min ((m - 1) + 1) m = m := min_eq_right (by omega)
    have hr_pos_m : 0 < profileLift 1 ρ m := by simpa [hmin_eq] using hr_pos (m - 1)
    have hr_le1_m : profileLift 1 ρ m ≤ 1 := by simpa [hmin_eq] using hr_le1 (m - 1)
    have hsum : Summable (fun s : ℕ ↦
        ∏ j ∈ Finset.range s, (1 - profileLift 1 ρ (min (j + 1) m))) := by
      have hterm : ∀ k_s : ℕ, ∏ j ∈ Finset.range (m - 1 + k_s),
            (1 - profileLift 1 ρ (min (j + 1) m)) =
          (∏ j ∈ Finset.range (m - 1), (1 - profileLift 1 ρ (min (j + 1) m))) *
            (1 - profileLift 1 ρ m) ^ k_s := fun k_s ↦ by
        rw [Finset.prod_range_add]; congr 1
        symm
        calc (1 - profileLift 1 ρ m) ^ k_s
            = ∏ _j ∈ Finset.range k_s, (1 - profileLift 1 ρ m) := by
                rw [Finset.prod_const, Finset.card_range]
          _ = ∏ j ∈ Finset.range k_s, (1 - profileLift 1 ρ (min (m - 1 + j + 1) m)) :=
                Finset.prod_congr rfl fun j _ ↦ by rw [min_eq_right (by omega)]
      refine (summable_nat_add_iff (m - 1)).mp ?_
      simp_rw [Nat.add_comm _ (m - 1), hterm]
      exact (summable_geometric_of_lt_one (sub_nonneg.mpr hr_le1_m)
        (sub_lt_self 1 hr_pos_m)).mul_left _
    have hstep_soj : ∀ (t₀ s : ℕ) (B : Set (ℕ → EmsgsState X N)),
        MeasurableSet[Filtration.piLE (t₀ + s)] B →
        B ⊆ {ω | levelHittingTime φ ε Pseq k.1 ω = (t₀ : WithTop ℕ) ∧
          levelNat φ ε (Pseq (t₀ + s) ω) = k.1} →
        μ.real (B ∩ {ω | levelNat φ ε (Pseq (t₀ + s + 1) ω) ≤ k.1}) ≤
          (1 - profileLift 1 ρ (min (s + 1) m)) * μ.real B := fun t₀ s B hB hBsub ↦ by
      let Ppre : Set (ℕ → EmsgsState X N) :=
        {ω | ∀ j ≤ t₀ + s, ∀ j' ≤ j, levelNat φ ε (ω j').pop ≤ levelNat φ ε (ω j).pop}
      let B' := B ∩ Ppre
      have hB' : MeasurableSet[Filtration.piLE (t₀ + s)] B' :=
        hB.inter (emsgs_prefix_mono_set_measurable (t₀ + s) φ ε)
      have hae_pre : ∀ᵐ ω ∂μ, ω ∈ Ppre := by
        filter_upwards [hae_mono] with ω hω; exact fun j _ j' hj' ↦ hω hj'
      have hB_ae : B =ᵐ[μ] B' := by
        filter_upwards [hae_pre] with ω hω; exact ⟨fun h ↦ ⟨h, hω⟩, fun h ↦ h.1⟩
      have hB_inter_ae : (B ∩ {ω | levelNat φ ε (Pseq (t₀ + s + 1) ω) ≤ k.1}) =ᵐ[μ]
          (B' ∩ {ω | levelNat φ ε (Pseq (t₀ + s + 1) ω) ≤ k.1}) := by
        filter_upwards [hae_pre] with ω hω
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hω⟩, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩⟩
      rw [measureReal_congr hB_inter_ae, measureReal_congr hB_ae]
      refine emsgsCoupledPathLaw_inter_succ_fst_le_real P₀ φ ε Gfam depth sel (t₀ + s) hB'
        {P' : Population X N | levelNat φ ε P' ≤ k.1}
        (sub_nonneg.mpr (hr_le1 s)) fun ω hω ↦ ?_
      have hBω := hBsub hω.1
      have hlt₀ : k.1 ≤ levelNat φ ε (Pseq t₀ ω) := by
        have hle : levelHittingTime φ ε Pseq k.1 ω ≤ WithTop.some t₀ :=
          hBω.1 ▸ (WithTop.coe_natCast t₀).le
        rw [levelHittingTime_apply, MeasureTheory.hittingAfter_le_iff] at hle
        obtain ⟨j, ⟨_, hjt⟩, hj⟩ := hle
        exact (Set.mem_Ici.mp hj).trans (hω.2 t₀ (Nat.le_add_right t₀ s) j hjt)
      have hmemW := paddedWindow_mem_profileWindowSet (m := m) φ ε k
        (p := fun i ↦ (ω i).pop) hω.2 hlt₀ hBω.2
      have hρ_le := learningProfile_le_pmfSetProb hm φ ε (Gfam m) k hmemW
      have hlast : lastPool hm (paddedWindow m fun i : Fin (t₀ + s + 1) ↦ (ω i.1).pop) =
          (ω (t₀ + s)).pop := by
        simpa [Fin.last] using lastPool_paddedWindow hm (fun i : Fin (t₀ + s + 1) ↦ (ω i.1).pop)
      rw [hlast] at hρ_le
      have hlev_eq : level φ ε (ω (t₀ + s)).pop = k := Fin.ext hBω.2
      have hcompl_eq : (stepPMF 1 sel
            (fun _ ↦ levelAdaptiveKernel φ ε Gfam depth (t₀ + s) (fun i ↦ (ω i.1).pop)
              (ω (t₀ + s)).pop) (ω (t₀ + s)).pop).toMeasure
            {P' : Population X N | levelNat φ ε P' ≤ k.1} =
          1 - (stepPMF 1 sel
            (fun _ ↦ levelAdaptiveKernel φ ε Gfam depth (t₀ + s) (fun i ↦ (ω i.1).pop)
              (ω (t₀ + s)).pop) (ω (t₀ + s)).pop).toMeasure
            {P' : Population X N | k.1 + 1 ≤ levelNat φ ε P'} := by
        have hc : {P' : Population X N | levelNat φ ε P' ≤ k.1} =
            {P' : Population X N | k.1 + 1 ≤ levelNat φ ε P'}ᶜ := by ext P'; simp
        rw [hc, measure_compl MeasurableSet.of_discrete (measure_ne_top _ _), measure_univ]
      have hstep_ge := stepPMF_toMeasure_level_ge_succ φ ε 1 sel (ω (t₀ + s)).pop
        (hsel (ω (t₀ + s)).pop) (levelAdaptiveKernel φ ε Gfam depth (t₀ + s)
          (fun i ↦ (ω i.1).pop) (ω (t₀ + s)).pop) hk.2
      have hbatch_le : profileLift 1 ρ (min (s + 1) m) ≤
          batchEscapeProb (pmfSetProb (levelAdaptiveKernel φ ε Gfam depth (t₀ + s)
            (fun i ↦ (ω i.1).pop) (ω (t₀ + s)).pop) (escapeSet φ k)) 1 := by
        rw [profileLift_def, ← batchEscapeProb_def]
        refine batchEscapeProb_mono ?_ (pmfSetProb_le_one _ _) 1
        rw [levelAdaptiveKernel_def, show ((Fin.last (t₀ + s) : Fin (t₀ + s + 1)) : ℕ) =
          t₀ + s from rfl, hlev_eq]
        exact hρ_le
      have hle_enn : ENNReal.ofReal (profileLift 1 ρ (min (s + 1) m)) ≤
          (stepPMF 1 sel (fun _ ↦ levelAdaptiveKernel φ ε Gfam depth (t₀ + s)
            (fun i ↦ (ω i.1).pop) (ω (t₀ + s)).pop) (ω (t₀ + s)).pop).toMeasure
            {P' : Population X N | k.1 + 1 ≤ levelNat φ ε P'} :=
        (ENNReal.ofReal_le_ofReal hbatch_le).trans hstep_ge
      rw [hcompl_eq, ENNReal.ofReal_sub 1 (hr_pos s).le, ENNReal.ofReal_one]
      exact tsub_le_tsub_left hle_enn 1
    obtain ⟨_, _, hint_k, hle_k⟩ := inhomogeneous_sojourn_le μ Filtration.piLE φ ε Pseq hPadapt
      k.1 hae_mono (fun s ↦ profileLift 1 ρ (min (s + 1) m))
      (fun j ↦ ⟨(hr_pos j).le, hr_le1 j⟩) hsum hstep_soj
    rw [← profileExitTime_eq_tsum hm hr_pos_m hr_le1_m] at hle_k
    exact ⟨hint_k, hle_k⟩
  have htau_eq_sum : ∫ ω, (ENat.toNat (hittingTime φ ε Pseq ω) : ℝ) ∂μ =
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        ∫ ω, ((levelSojourn φ ε Pseq k.1 ω).toNat : ℝ) ∂μ := by
    have hae_sum : (fun ω ↦ (ENat.toNat (hittingTime φ ε Pseq ω) : ℝ)) =ᵐ[μ]
        fun ω ↦ ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
          ((levelSojourn φ ε Pseq k.1 ω).toNat : ℝ) := by
      filter_upwards [hae_init, hae_mono, hae_fin] with ω h0 hm_ω hf
      have heq := hittingTime_eq_sum_levelSojourn φ ε Pseq ω hm_ω hf
      rw [show Pseq 0 ω = P₀ from congrArg EmsgsState.pop h0] at heq; rw [heq]; symm
      rw [sum_Ico_fin_eq_sum_Ico_nat (level φ ε P₀) (targetLevel φ ε)]
      exact Finset.sum_congr rfl fun k hk ↦ by
        simp [Fin.ofNat, Nat.mod_eq_of_lt ((Finset.mem_Ico.mp hk).2.trans (targetLevel φ ε).isLt)]
    rw [integral_congr_ae hae_sum,
      integral_finset_sum_real μ (Finset.Ico (level φ ε P₀) (targetLevel φ ε))
        fun k hk ↦ (hper k hk).1]
  have hbound_exit : ∫ ω, (evalCount 1 φ ε Pseq ω : ℝ) ∂μ ≤
      (N : ℝ) + ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        profileExitTime (learningProfile (hdepth k) φ ε (Gfam (depth k)) k) 1 (depth k) := by
    rw [expected_evalCount_eq μ 1 φ ε Pseq hint_tau, Nat.cast_one, one_mul, htau_eq_sum]
    linarith [Finset.sum_le_sum fun k hk ↦ (hper k hk).2]
  have hbound_win : (N : ℝ) + ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        profileExitTime (learningProfile (hdepth k) φ ε (Gfam (depth k)) k) 1 (depth k) ≤
      (N : ℝ) + ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        1 / windowSingleEscapeProb (hdepth k) φ ε (Gfam (depth k)) k := by
    refine add_le_add_right (Finset.sum_le_sum fun k hk ↦ ?_) _
    rw [Finset.mem_Ico] at hk
    exact profileExitTime_one_le_inv_windowSingleEscapeProb (hdepth k) φ hε (Gfam (depth k))
      (hpos k) hk.2 (exists_population_at_level_of_le φ ε hk.1 hk.2.le)
  refine ⟨hae_fin, hbound_exit, hbound_win, ?_, fun hP0_not ↦ ?_⟩
  · exact Eventually.of_forall fun ω ↦ by
      simpa [evalCount_apply] using distinctEvalCount_le_earlyStopEvalCount P₀ φ ε (y ω)
        (ENat.toNat (hittingTime φ ε Pseq ω))
  · filter_upwards [hae_init, hae_step, hae_fin] with ω h0 hstep hfin
    have hne0 : hittingTime φ ε Pseq ω ≠ 0 := fun hz ↦ by
      have hmem0 : Pseq 0 ω ∈ OmegaStar φ ε N := by
        have hle : hittingTime φ ε Pseq ω ≤ (0 : WithTop ℕ) := hz.le
        rw [hittingTime_apply, ← WithTop.coe_zero, MeasureTheory.hittingAfter_le_iff] at hle
        obtain ⟨j, ⟨_, hj0⟩, hjmem⟩ := hle
        have : j = 0 := Nat.le_zero.mp hj0
        rwa [← this]
      have hP0_eq : Pseq 0 ω = P₀ := congrArg EmsgsState.pop h0
      exact hP0_not (hP0_eq ▸ hmem0)
    obtain ⟨n, hn_eq⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
    have hn_pos : 0 < n := by
      by_contra hn0
      have : n = 0 := Nat.eq_zero_of_not_pos hn0
      exact hne0 (by rw [← hn_eq, this]; rfl)
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    have hto : ENat.toNat (hittingTime φ ε Pseq ω) = t' + 1 := by
      rw [← hn_eq]; exact WithTop.untopD_coe 0 (t' + 1)
    rw [hto]
    have hmem_succ : Pseq (t' + 1) ω ∈ OmegaStar φ ε N := by
      have hle : hittingTime φ ε Pseq ω ≤ WithTop.some (t' + 1) := hn_eq.symm.le
      rw [hittingTime_apply, MeasureTheory.hittingAfter_le_iff] at hle
      obtain ⟨j, ⟨_, hj_le⟩, hjmem⟩ := hle
      rcases lt_or_eq_of_le hj_le with hj_lt | rfl
      · have hle_j : hittingTime φ ε Pseq ω ≤ WithTop.some j := by
          rw [hittingTime_apply]; exact MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le j) hjmem
        rw [← hn_eq, WithTop.coe_le_coe] at hle_j; omega
      · exact hjmem
    have hnot_prev : Pseq t' ω ∉ OmegaStar φ ε N := fun hp ↦ by
      have hle : hittingTime φ ε Pseq ω ≤ WithTop.some t' := by
        rw [hittingTime_apply]; exact MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le t') hp
      rw [← hn_eq, WithTop.coe_le_coe] at hle; omega
    have hy_mem : y ω t' ∈ targetSet φ ε := by
      rw [mem_targetSet_iff]
      rw [mem_OmegaStar_iff_eliteFitness hε (Pseq (t' + 1) ω)] at hmem_succ
      rw [mem_OmegaStar_iff_eliteFitness hε (Pseq t' ω)] at hnot_prev
      obtain ⟨z, hz_mem, hz_fit⟩ := exists_mem_eliteFitness φ (Pseq (t' + 1) ω)
      have hstep_t : Pseq (t' + 1) ω = sel (Pseq t' ω) (fun _ ↦ y ω t') := (hstep t').2
      have hsub := (hsel (Pseq t' ω) (fun _ ↦ y ω t')).1
      rw [← hstep_t] at hsub
      rcases Finset.mem_union.mp (hsub hz_mem) with hz_old | hz_new
      · exfalso
        exact hnot_prev ((hmem_succ.trans_eq hz_fit.symm).trans (le_eliteFitness φ hz_old))
      · rcases Finset.mem_image.mp hz_new with ⟨_, _, rfl⟩
        exact hmem_succ.trans_eq hz_fit.symm
    have hnone_before : ∀ j < t', y ω j ∉ targetSet φ ε := fun j hj hyj ↦ by
      have hfit_j : optimalFitness φ - ε ≤ eliteFitness φ (Pseq (j + 1) ω) := by
        have hstep_j : Pseq (j + 1) ω = sel (Pseq j ω) (fun _ ↦ y ω j) := (hstep j).2
        have hel := apply_le_eliteFitness_of_isTopN (hsel (Pseq j ω) (fun _ ↦ y ω j)) 0
        rw [← hstep_j] at hel; exact (mem_targetSet_iff.mp hyj).trans hel
      have hmem_j : Pseq (j + 1) ω ∈ OmegaStar φ ε N :=
        (mem_OmegaStar_iff_eliteFitness hε (Pseq (j + 1) ω)).mpr hfit_j
      have hle : hittingTime φ ε Pseq ω ≤ WithTop.some (j + 1) := by
        rw [hittingTime_apply]
        exact MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le (j + 1)) hmem_j
      rw [← hn_eq, WithTop.coe_le_coe] at hle; omega
    classical
    dsimp [earlyStopRounds]
    split_ifs with hex'
    · have hfind : Nat.find hex' = t' := by
        refine le_antisymm (Nat.find_min' hex' ⟨Nat.lt_succ_self t', hy_mem⟩) ?_
        by_contra hlt; push Not at hlt
        exact hnone_before (Nat.find hex') hlt (Nat.find_spec hex').2
      rw [hfind]
    · exact absurd ⟨t', Nat.lt_succ_self t', hy_mem⟩ hex'

/-- Optimal-depth corollary of `prop_emsgs` (`\label{prop:emsgs}`, lines 2081–2082): when `depth`
minimizes `m ↦ profileExitTime (learningProfile ... (Gfam m) k) 1 m` levelwise across `Gfam`
directly ($m_k^\star = \arg\min_m T_k(m)$), EM-SGS achieves the minimal expected evaluation bound
over all fixed depths $m \ge 1$. -/
theorem prop_emsgs_optimal_depth [DecidableEq X] (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε)
    (P₀ : Population X N) (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (depth : Fin (numLevels φ) → ℕ) (hdepth : ∀ k : Fin (numLevels φ), 1 ≤ depth k)
    (hopt : ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε), ∀ (m : ℕ) (hm : 1 ≤ m),
      profileExitTime (learningProfile (hdepth k) φ ε (Gfam (depth k)) k) 1 (depth k) ≤
        profileExitTime (learningProfile hm φ ε (Gfam m) k) 1 m)
    (sel : Population X N → (Fin 1 → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    (hpos : ∀ k : Fin (numLevels φ), HasWindowUniformPositivity (hdepth k) α (Gfam (depth k))) :
    let μ := emsgsCoupledPathLaw (Measure.dirac P₀) φ ε Gfam depth sel
    let Pseq : ℕ → (ℕ → EmsgsState X N) → Population X N := fun t ω ↦ (ω t).pop
    let y : (ℕ → EmsgsState X N) → ℕ → X := fun ω ↦ emsgsRealizedProposal ω
    let s := Finset.Ico (level φ ε P₀) (targetLevel φ ε)
    (∀ᵐ ω ∂μ, hittingTime φ ε Pseq ω < ⊤) ∧
    (∫ ω, (evalCount 1 φ ε Pseq ω : ℝ) ∂μ ≤
      (N : ℝ) + ∑ k ∈ s,
        profileExitTime (learningProfile (hdepth k) φ ε (Gfam (depth k)) k) 1 (depth k)) ∧
    (∀ (m : ℕ) (hm : 1 ≤ m),
      (N : ℝ) + ∑ k ∈ s,
          profileExitTime (learningProfile (hdepth k) φ ε (Gfam (depth k)) k) 1 (depth k) ≤
        (N : ℝ) + ∑ k ∈ s, profileExitTime (learningProfile hm φ ε (Gfam m) k) 1 m) ∧
    ((N : ℝ) + ∑ k ∈ s,
        profileExitTime (learningProfile (hdepth k) φ ε (Gfam (depth k)) k) 1 (depth k) ≤
      (N : ℝ) + ∑ k ∈ s, 1 / windowSingleEscapeProb (hdepth k) φ ε (Gfam (depth k)) k) ∧
    (∀ᵐ ω ∂μ,
      distinctEvalCount P₀ (y ω)
        (earlyStopRounds φ ε (y ω) (ENat.toNat (hittingTime φ ε Pseq ω))) ≤
          evalCount 1 φ ε Pseq ω) := by
  dsimp only
  have he := prop_emsgs φ hε P₀ Gfam depth hdepth sel hsel hpos
  refine ⟨he.1, he.2.1, fun m hm ↦ ?_, he.2.2.1, ?_⟩
  · exact add_le_add_right (Finset.sum_le_sum fun k hk ↦ hopt k hk m hm) _
  · filter_upwards [he.2.2.2.1] with ω hω; exact hω.1.trans hω.2

/-- Sharp strict-profile guarantee for coupled EM-SGS:
refines `prop_emsgs` using `strictLearningProfile` and `levelSojournTarget`, so the expected
evaluation bound holds on genuinely non-monotone (U-shaped or degrading) learning profiles without
the Formalization Note 8 window-nesting collapse. -/
theorem prop_emsgs_strict [DecidableEq X] (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε) (P₀ : Population X N)
    (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (depth : Fin (numLevels φ) → ℕ) (hdepth : ∀ k : Fin (numLevels φ), 1 ≤ depth k)
    (sel : Population X N → (Fin 1 → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    (hpos : ∀ k : Fin (numLevels φ), HasWindowUniformPositivity (hdepth k) α (Gfam (depth k))) :
    let μ_c := emsgsCoupledPathLaw (Measure.dirac P₀) φ ε Gfam depth sel
    let popSeq : ℕ → (ℕ → EmsgsState X N) → Population X N := fun t ω ↦ (ω t).pop
    let propSeq : (ℕ → EmsgsState X N) → ℕ → X := emsgsRealizedProposal
    let transLevels := Finset.Ico (level φ ε P₀) (targetLevel φ ε)
    (∀ᵐ ω ∂μ_c, hittingTime φ ε popSeq ω < ⊤) ∧
    (∫ ω, (evalCount 1 φ ε popSeq ω : ℝ) ∂μ_c ≤
      (N : ℝ) + ∑ k ∈ transLevels, levelSojournTarget (level φ ε P₀)
        (fun k ↦ strictLearningProfile (hdepth k) φ ε (Gfam (depth k)) k) 1 (depth k) k) ∧
    ((N : ℝ) + ∑ k ∈ transLevels, levelSojournTarget (level φ ε P₀)
        (fun k ↦ strictLearningProfile (hdepth k) φ ε (Gfam (depth k)) k) 1 (depth k) k ≤
      (N : ℝ) + ∑ k ∈ transLevels,
        1 / windowSingleEscapeProb (hdepth k) φ ε (Gfam (depth k)) k) ∧
    (∀ᵐ ω ∂μ_c,
      distinctEvalCount P₀ (propSeq ω)
        (earlyStopRounds φ ε (propSeq ω) (ENat.toNat (hittingTime φ ε popSeq ω))) ≤
          earlyStopEvalCount N φ ε (propSeq ω) (ENat.toNat (hittingTime φ ε popSeq ω)) ∧
      earlyStopEvalCount N φ ε (propSeq ω) (ENat.toNat (hittingTime φ ε popSeq ω)) ≤
        evalCount 1 φ ε popSeq ω) ∧
    (P₀ ∉ OmegaStar φ ε N → ∀ᵐ ω ∂μ_c,
      earlyStopRounds φ ε (propSeq ω) (ENat.toNat (hittingTime φ ε popSeq ω)) =
        ENat.toNat (hittingTime φ ε popSeq ω)) := by
  dsimp only
  let μ_c := emsgsCoupledPathLaw (Measure.dirac P₀) φ ε Gfam depth sel
  let popSeq : ℕ → (ℕ → EmsgsState X N) → Population X N := fun t ω ↦ (ω t).pop
  have he := prop_emsgs φ hε P₀ Gfam depth hdepth sel hsel hpos
  have hPadapt : Adapted Filtration.piLE popSeq := fun t ↦
    (Measurable.of_discrete : Measurable (EmsgsState.pop : EmsgsState X N → Population X N)).comp
      (Filtration.adapted_piLE t)
  have hae_step := ae_coupled_step_emsgsCoupledPathLaw (Measure.dirac P₀) φ ε Gfam depth sel
  have hae_init := emsgsCoupledPathLaw_map_eval_zero P₀ φ ε Gfam depth sel
  have hae_mono : ∀ᵐ ω ∂μ_c, Monotone (fun t ↦ levelNat φ ε (popSeq t ω)) := by
    filter_upwards [hae_step] with ω hω
    exact (monotone_levelNat_of_eliteFitness_le_succ ε (fun t ↦ popSeq t ω) fun t ↦ by
      dsimp [popSeq]; rw [(hω t).2]; exact eliteFitness_le_of_isTopN (hsel _ _)).1
  have hint_tau : Integrable (fun ω ↦ (ENat.toNat (hittingTime φ ε popSeq ω) : ℝ)) μ_c := by
    have hα0 : 0 < α :=
      ((hasWindowUniformPositivity_iff (hdepth 0)).mp (hpos 0) (fun _ ↦ P₀)).pos
    have hα1 : α ≤ 1 :=
      ((hasWindowUniformPositivity_iff (hdepth 0)).mp (hpos 0) (fun _ ↦ P₀)).le_inv_card.trans
        (inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α := X)))
    exact (geometric_tail_hittingTime μ_c Filtration.piLE φ ε popSeq hPadapt
      (batchEscapeProb_pos hα0 hα1 le_rfl) (batchEscapeProb_le_one hα1 1)
      fun t B hB _ ↦ emsgsCoupledPathLaw_inter_succ_fst_le_real P₀ φ ε Gfam depth sel t hB
        (OmegaTrans φ ε N) (sub_nonneg.mpr (batchEscapeProb_le_one hα1 1)) fun ω _ ↦ by
          rw [show 1 - batchEscapeProb α 1 = (1 - α) ^ 1 by simp [batchEscapeProb_def],
            levelAdaptiveKernel_def]
          have hfl := (hasWindowUniformPositivity_iff (hdepth (level φ ε (ω t).pop))).mp
            (hpos (level φ ε (ω t).pop)) (paddedWindow (depth (level φ ε (ω t).pop))
              (fun i : Fin (t + 1) ↦ (ω i.1).pop))
          rw [lastPool_paddedWindow (hdepth _) _] at hfl
          exact stepPMF_toMeasure_omegaTrans_le φ hε 1 sel (ω t).pop (hsel _)
            (by simpa [Fin.last] using hfl)).2.2.2.1
  have hper : ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
      Integrable (fun ω ↦ ((levelSojourn φ ε popSeq k.1 ω).toNat : ℝ)) μ_c ∧
      (∫ ω, ((levelSojourn φ ε popSeq k.1 ω).toNat : ℝ) ∂μ_c ≤ levelSojournTarget (level φ ε P₀)
        (fun k ↦ strictLearningProfile (hdepth k) φ ε (Gfam (depth k)) k) 1 (depth k) k) := by
    intro k hk; rw [Finset.mem_Ico] at hk
    obtain ⟨P_k, hP_k⟩ := exists_population_at_level_of_le φ ε hk.1 hk.2.le
    let m := depth k
    have hm : 1 ≤ m := hdepth k
    let ρ := effectiveLearningProfile hm φ ε P₀ (Gfam m) k
    have hk_pos : 0 < strictLearningProfile hm φ ε (Gfam m) k m :=
      strictLearningProfile_pos hm φ hε (Gfam m) (hpos k) hk.2
        ⟨fun _ ↦ P_k, const_mem_strictProfileWindowSet_self φ ε hP_k⟩
    have hρ_bnds : ∀ j, 0 ≤ ρ j ∧ ρ j ≤ 1 := fun j ↦ by
      dsimp only [ρ]; rw [effectiveLearningProfile_apply]; split_ifs <;>
        exact ⟨strictLearningProfile_nonneg .., strictLearningProfile_le_one ..⟩
    have hr_bnds : ∀ s, 0 ≤ profileLift 1 ρ (min (s + 1) m) ∧
        profileLift 1 ρ (min (s + 1) m) ≤ 1 := fun s ↦ by
      rw [profileLift_def, pow_one, sub_sub_cancel]; exact hρ_bnds (min (s + 1) m)
    have hrm_pos : 0 < profileLift 1 ρ m := by
      rw [profileLift_def, pow_one, sub_sub_cancel]
      dsimp only [ρ]; rw [effectiveLearningProfile_apply]; split_ifs <;> exact hk_pos
    have hrm_le : profileLift 1 ρ m ≤ 1 := by
      rw [profileLift_def, pow_one, sub_sub_cancel]; exact (hρ_bnds m).2
    have hsum : Summable (fun s : ℕ ↦
        ∏ i ∈ Finset.range s, (1 - profileLift 1 ρ (min (i + 1) m))) := by
      have heq : (fun s : ℕ ↦ ∏ i ∈ Finset.range s, (1 - profileLift 1 ρ (min (i + 1) m))) =
          fun s ↦ ∏ i ∈ Finset.range s, (1 - profileLift 1 ρ (min i (m - 1) + 1)) := by
        ext s; exact Finset.prod_congr rfl fun i _ ↦ by congr 2; omega
      rw [heq]; exact summable_satSojournSeries (p := fun j ↦ profileLift 1 ρ (j + 1))
        (m := m - 1) (by rwa [Nat.sub_add_cancel hm]) (by rwa [Nat.sub_add_cancel hm])
    have hstep_soj : ∀ (t₀ s : ℕ) (B : Set (ℕ → EmsgsState X N)),
        MeasurableSet[Filtration.piLE (t₀ + s)] B →
        B ⊆ {ω | levelHittingTime φ ε popSeq k.1 ω = (t₀ : WithTop ℕ) ∧
          levelNat φ ε (popSeq (t₀ + s) ω) = k.1} →
        μ_c.real (B ∩ {ω | levelNat φ ε (popSeq (t₀ + s + 1) ω) ≤ k.1}) ≤
          (1 - profileLift 1 ρ (min (s + 1) m)) * μ_c.real B := fun t₀ s B hB hBsub ↦ by
      let Pinit : Set (ℕ → EmsgsState X N) :=
        (fun ω : ℕ → EmsgsState X N ↦ ω 0) ⁻¹' {EmsgsState.mk P₀ none}
      have hBinit : MeasurableSet[Filtration.piLE (t₀ + s)] Pinit :=
        ((Filtration.adapted_piLE 0).mono (Filtration.piLE.mono (Nat.zero_le _)) le_rfl)
          (MeasurableSet.of_discrete (s := {EmsgsState.mk P₀ none}))
      let Pre := {ω : ℕ → EmsgsState X N |
        ∀ j ≤ t₀ + s, ∀ j' ≤ j, levelNat φ ε (ω j').pop ≤ levelNat φ ε (ω j).pop} ∩ Pinit
      let B' := B ∩ Pre
      have hB' : MeasurableSet[Filtration.piLE (t₀ + s)] B' :=
        hB.inter ((emsgs_prefix_mono_set_measurable (t₀ + s) φ ε).inter hBinit)
      have hae_pre : ∀ᵐ ω ∂μ_c, ω ∈ Pre := by
        filter_upwards [hae_mono, hae_init] with ω hmo h0
        exact ⟨fun j _ j' hj' ↦ hmo hj', h0⟩
      rw [measureReal_congr (hae_pre.mono fun ω hω ↦
          ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hω⟩, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩⟩ :
          (B ∩ {ω | levelNat φ ε (popSeq (t₀ + s + 1) ω) ≤ k.1}) =ᵐ[μ_c]
            (B' ∩ {ω | levelNat φ ε (popSeq (t₀ + s + 1) ω) ≤ k.1})),
        measureReal_congr (hae_pre.mono fun ω hω ↦
          ⟨fun h ↦ ⟨h, hω⟩, fun h ↦ h.1⟩ : B =ᵐ[μ_c] B')]
      refine emsgsCoupledPathLaw_inter_succ_fst_le_real P₀ φ ε Gfam depth sel (t₀ + s) hB'
        {P' : Population X N | levelNat φ ε P' ≤ k.1} (sub_nonneg.mpr (hr_bnds s).2) fun ω hω ↦ ?_
      have hBω := hBsub hω.1
      have hP0_ω : (ω 0).pop = P₀ := congrArg EmsgsState.pop hω.2.2
      have hlt₀ : k.1 ≤ levelNat φ ε (popSeq t₀ ω) := by
        have hle : levelHittingTime φ ε popSeq k.1 ω ≤ WithTop.some t₀ :=
          hBω.1 ▸ (WithTop.coe_natCast t₀).le
        rw [levelHittingTime_apply, MeasureTheory.hittingAfter_le_iff] at hle
        obtain ⟨j, ⟨_, hjt⟩, hj⟩ := hle
        exact (Set.mem_Ici.mp hj).trans (hω.2.1 t₀ (Nat.le_add_right t₀ s) j hjt)
      have hmemW : paddedWindow m (fun i : Fin (t₀ + s + 1) ↦ (ω i.1).pop) ∈
          strictProfileWindowSet φ ε k (if k = level φ ε P₀ then m else min (s + 1) m) := by
        by_cases hk_eq : k = level φ ε P₀
        · subst hk_eq; simp only [↓reduceIte]
          have h0_eq : levelNat φ ε (ω 0).pop = (level φ ε P₀).1 := by rw [hP0_ω, levelNat_def]
          have ht0_le : levelHittingTime φ ε popSeq (level φ ε P₀).1 ω ≤ (0 : WithTop ℕ) := by
            rw [levelHittingTime_apply]
            exact MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le 0)
              (Set.mem_Ici.mpr h0_eq.symm.le)
          rw [hBω.1] at ht0_le
          obtain rfl : t₀ = 0 := Nat.eq_zero_of_le_zero (WithTop.coe_le_coe.mp ht0_le)
          exact paddedWindow_mem_strictProfileWindowSet_init (m := m) φ ε (level φ ε P₀)
            (p := fun i ↦ (ω i).pop) (by simpa using hω.2.1) h0_eq (by simpa using hBω.2)
        · simp only [hk_eq, ↓reduceIte]
          have h0_lt : levelNat φ ε (ω 0).pop < k.1 := by
            rw [hP0_ω, levelNat_def]; exact Fin.lt_def.mp (lt_of_le_of_ne hk.1 (Ne.symm hk_eq))
          have hfirst : ∀ u < t₀, levelNat φ ε (ω u).pop < k.1 := fun u hu ↦ by
            have hlt_wt : (u : WithTop ℕ) < levelHittingTime φ ε popSeq k.1 ω := by
              rw [hBω.1, ← WithTop.coe_natCast u]; exact WithTop.coe_lt_coe.mpr hu
            simpa [Set.mem_Ici, not_le] using
              MeasureTheory.notMem_of_lt_hittingAfter hlt_wt (Nat.zero_le u)
          exact paddedWindow_mem_strictProfileWindowSet_of_lt (m := m) φ ε k
            (p := fun i ↦ (ω i).pop) hω.2.1 h0_lt hfirst hlt₀ hBω.2
      have hlast : lastPool hm (paddedWindow m fun i : Fin (t₀ + s + 1) ↦ (ω i.1).pop) =
          (ω (t₀ + s)).pop := by
        simpa [Fin.last] using lastPool_paddedWindow hm (fun i : Fin (t₀ + s + 1) ↦ (ω i.1).pop)
      have hρ_le : ρ (min (s + 1) m) ≤ pmfSetProb (genKernelToPMF
          (Gfam m (paddedWindow m fun i : Fin (t₀ + s + 1) ↦ (ω i.1).pop))
          (ω (t₀ + s)).pop) (escapeSet φ k) := by
        have hle := strictLearningProfile_le_pmfSetProb hm φ ε (Gfam m) k hmemW
        rw [hlast] at hle
        dsimp only [ρ]; rw [effectiveLearningProfile_apply]
        split_ifs with hk_eq <;> simpa [hk_eq] using hle
      have hc : {P' : Population X N | levelNat φ ε P' ≤ k.1} =
          {P' : Population X N | k.1 + 1 ≤ levelNat φ ε P'}ᶜ := by ext P'; simp
      have hstep_ge := stepPMF_toMeasure_level_ge_succ φ ε 1 sel (ω (t₀ + s)).pop
        (hsel (ω (t₀ + s)).pop) (levelAdaptiveKernel φ ε Gfam depth (t₀ + s)
          (fun i ↦ (ω i.1).pop) (ω (t₀ + s)).pop) hk.2
      have hbatch_le : profileLift 1 ρ (min (s + 1) m) ≤
          batchEscapeProb (pmfSetProb (levelAdaptiveKernel φ ε Gfam depth (t₀ + s)
            (fun i ↦ (ω i.1).pop) (ω (t₀ + s)).pop) (escapeSet φ k)) 1 := by
        rw [profileLift_def, ← batchEscapeProb_def]
        refine batchEscapeProb_mono ?_ (pmfSetProb_le_one _ _) 1
        rw [levelAdaptiveKernel_def, show ((Fin.last (t₀ + s) : Fin (t₀ + s + 1)) : ℕ) =
          t₀ + s from rfl, Fin.ext hBω.2]
        exact hρ_le
      rw [hc, measure_compl MeasurableSet.of_discrete (measure_ne_top _ _), measure_univ,
        ENNReal.ofReal_sub 1 (hr_bnds s).1, ENNReal.ofReal_one]
      exact tsub_le_tsub_left ((ENNReal.ofReal_le_ofReal hbatch_le).trans hstep_ge) 1
    obtain ⟨_, _, hint_k, hle_k⟩ := inhomogeneous_sojourn_le μ_c Filtration.piLE φ ε popSeq hPadapt
      k.1 hae_mono (fun s ↦ profileLift 1 ρ (min (s + 1) m)) hr_bnds hsum hstep_soj
    rw [← profileExitTime_eq_tsum hm hrm_pos hrm_le] at hle_k
    exact ⟨hint_k, hle_k.trans_eq (by
      simpa [levelSojournTarget_apply] using
        profileExitTime_effectiveLearningProfile_eq hm φ ε P₀ (Gfam m) le_rfl k hk_pos)⟩
  have htau_eq_sum : ∫ ω, (ENat.toNat (hittingTime φ ε popSeq ω) : ℝ) ∂μ_c =
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        ∫ ω, ((levelSojourn φ ε popSeq k.1 ω).toNat : ℝ) ∂μ_c := by
    have hae_sum : (fun ω ↦ (ENat.toNat (hittingTime φ ε popSeq ω) : ℝ)) =ᵐ[μ_c]
        fun ω ↦ ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
          ((levelSojourn φ ε popSeq k.1 ω).toNat : ℝ) := by
      filter_upwards [hae_init, hae_mono, he.1] with ω h0 hm_ω hf
      have heq := hittingTime_eq_sum_levelSojourn φ ε popSeq ω hm_ω hf
      rw [show popSeq 0 ω = P₀ from congrArg EmsgsState.pop h0] at heq; rw [heq]; symm
      rw [sum_Ico_fin_eq_sum_Ico_nat (level φ ε P₀) (targetLevel φ ε)]
      exact Finset.sum_congr rfl fun k hk ↦ by
        simp [Fin.ofNat, Nat.mod_eq_of_lt ((Finset.mem_Ico.mp hk).2.trans (targetLevel φ ε).isLt)]
    rw [integral_congr_ae hae_sum,
      integral_finset_sum_real μ_c (Finset.Ico (level φ ε P₀) (targetLevel φ ε))
        fun k hk ↦ (hper k hk).1]
  have hbound_win : (N : ℝ) + ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        levelSojournTarget (level φ ε P₀)
          (fun k ↦ strictLearningProfile (hdepth k) φ ε (Gfam (depth k)) k) 1 (depth k) k ≤
      (N : ℝ) + ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        1 / windowSingleEscapeProb (hdepth k) φ ε (Gfam (depth k)) k := by
    refine add_le_add_right (Finset.sum_le_sum fun k hk ↦ ?_) _
    rw [Finset.mem_Ico] at hk
    simpa [levelSojournTarget_apply] using
      levelSojournTarget_strictLearningProfile_one_le_inv_windowSingleEscapeProb (hdepth k) φ
        hε P₀ (Gfam (depth k)) (hpos k) hk.1 hk.2
  refine ⟨he.1, ?_, hbound_win, he.2.2.2.1, he.2.2.2.2⟩
  rw [expected_evalCount_eq μ_c 1 φ ε popSeq hint_tau, Nat.cast_one, one_mul, htau_eq_sum]
  linarith [Finset.sum_le_sum fun k hk ↦ (hper k hk).2]

/-- Repaired optimal-depth corollary of `prop_emsgs_strict` (`\label{prop:emsgs}`,
lines 2081–2082): when `Gfam` satisfies `HasStrictSharedProfile φ ε Gfam ρ` and `depth`
minimizes `levelSojournTarget (level φ ε P₀) ρ 1 · k` levelwise, coupled EM-SGS achieves the
minimal expected evaluation bound across all fixed depths `m ≥ 1` on genuine U-shaped profiles. -/
theorem prop_emsgs_strict_optimal_depth [DecidableEq X] (φ : X → ℝ) {ε α : ℝ} (hε : 0 ≤ ε)
    (P₀ : Population X N) (Gfam : (m : ℕ) → (Fin m → Population X N) → GenKernelSpace X N)
    (ρ : Fin (numLevels φ) → ℕ → ℝ) (hsh : HasStrictSharedProfile φ ε Gfam ρ)
    (depth : Fin (numLevels φ) → ℕ) (hdepth : ∀ k : Fin (numLevels φ), 1 ≤ depth k)
    (hopt : ∀ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε), ∀ m : ℕ, 1 ≤ m →
      levelSojournTarget (level φ ε P₀) ρ 1 (depth k) k ≤
        levelSojournTarget (level φ ε P₀) ρ 1 m k)
    (sel : Population X N → (Fin 1 → X) → Population X N) (hsel : ∀ P c, IsTopN φ P c (sel P c))
    (hpos : ∀ k : Fin (numLevels φ), HasWindowUniformPositivity (hdepth k) α (Gfam (depth k))) :
    let μ_s := emsgsCoupledPathLaw (Measure.dirac P₀) φ ε Gfam depth sel
    (∀ᵐ ω ∂μ_s, hittingTime φ ε (fun t ω ↦ (ω t).pop) ω < ⊤) ∧
    (∫ ω, (evalCount 1 φ ε (fun t ω ↦ (ω t).pop) ω : ℝ) ∂μ_s ≤
      (N : ℝ) + ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        levelSojournTarget (level φ ε P₀) ρ 1 (depth k) k) ∧
    (∀ m : ℕ, 1 ≤ m →
      (N : ℝ) + ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
          levelSojournTarget (level φ ε P₀) ρ 1 (depth k) k ≤
        (N : ℝ) + ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
          levelSojournTarget (level φ ε P₀) ρ 1 m k) ∧
    ((N : ℝ) + ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        levelSojournTarget (level φ ε P₀) ρ 1 (depth k) k ≤
      (N : ℝ) + ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        1 / windowSingleEscapeProb (hdepth k) φ ε (Gfam (depth k)) k) ∧
    (∀ᵐ ω ∂μ_s,
      distinctEvalCount P₀ (emsgsRealizedProposal ω)
        (earlyStopRounds φ ε (emsgsRealizedProposal ω)
          (ENat.toNat (hittingTime φ ε (fun t ω ↦ (ω t).pop) ω))) ≤
            evalCount 1 φ ε (fun t ω ↦ (ω t).pop) ω) := by
  dsimp only
  have he := prop_emsgs_strict φ hε P₀ Gfam depth hdepth sel hsel hpos
  have hsum_eq : ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
      levelSojournTarget (level φ ε P₀)
        (fun k ↦ strictLearningProfile (hdepth k) φ ε (Gfam (depth k)) k) 1 (depth k) k =
      ∑ k ∈ Finset.Ico (level φ ε P₀) (targetLevel φ ε),
        levelSojournTarget (level φ ε P₀) ρ 1 (depth k) k :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      simpa [levelSojournTarget_apply] using
        levelSojournTarget_strictLearningProfile_eq_of_hasStrictSharedProfile P₀ hsh (hdepth k)
          (M := 1) hk.1 hk.2
  refine ⟨he.1, he.2.1.trans_eq (by rw [hsum_eq]), fun m hm ↦ ?_, ?_, ?_⟩
  · exact add_le_add_right (Finset.sum_le_sum fun k hk ↦ hopt k hk m hm) _
  · rw [← hsum_eq]; exact he.2.2.1
  · filter_upwards [he.2.2.2.1] with ω hω; exact hω.1.trans hω.2

end EMSGS

end Papers.arxiv_2607_22211
