module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evagoras Makridis, Themistoklis
   Charalambous, "Cooperative Bandit Learning in Directed Networks with Arm-Access Constraints",
   arXiv:2603.22881 (v1), https://arxiv.org/abs/2603.22881. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Independence.InfinitePi
public import Papers.arxiv_2603_22881.TrackingAnalysis

/-!
# Concentration Analysis, Standing-Hypothesis Non-Vacuity, and Formal Refutation of Lemma 3

Formalizes Section 4.3 and documents
concrete counterexamples to broken proof steps in Section 4.4 of Evagoras Makridis and
Themistoklis Charalambous, *Cooperative Bandit Learning in Directed Networks with Arm-Access
Constraints* (`arXiv:2603.22881v1`):

1. **Hoeffding concentration for the network empirical mean (Section 3.4 Eq. (15) & Section 4.3)**:
   Proves the two-sided Hoeffding inequality
   `\mathbb{P}(|\mu_{\mathrm{emp}}^k(t) - \mu^k| \ge \epsilon) \le 2 \exp(-2 n^k(t) \epsilon^2)`
   for mutually independent `[0, 1]`-bounded rewards (`hoeffding_networkEmpiricalMean`) and the
   exact radius calibration identity `2 \exp(-2 n \epsilon^2) = 2 (t \hat{g})^{-\alpha}`
   (`two_mul_exp_neg_two_mul_sq`).
2. **Concrete 2-agent stochastic bandit model and standing-hypothesis non-vacuity**:
   Constructs a 2-agent strongly connected balanced communication digraph `twoAgentDigraph`
   (`0 ↔ 1`, `N = 2 \ge 2`), identity arm-access matrix `twoAgentAccessMatrix` (`K = 2`,
   `g^0 = g^1 = 1`), and canonical infinite product Bernoulli`(1/2)` reward space
   `(TwoAgentSampleSpace, twoAgentProbMeasure)` via `Measure.infinitePi`, proving in
   `standing_hypotheses_nonvacuous` that all standing hypotheses of `arXiv:2603.22881v1`
   (Assumptions 1–4, balanced Perron vector `\phi = (1/2, 1/2)`, and literal Algorithm 1
   `IsA2CUCBActionSeq` execution) hold jointly.
3. **Formal refutation of Lemma 3 (`\label{lem:ucb_bound}`, `main.tex:557-598`)**:
   Proves in `disproof_lemma3_ucb_bound` (and `disproof_lemma3_ucb_bound_literal` for `0 \le t \le
   T`) under standard Lean axioms alone that Lemma 3 is irreparably false under all standing and
   local hypotheses: for **every** `\alpha > 1`, **every** `c_P > 0`, and **every** burn-in
   `t_0 : \mathbb{N}`, there exists a horizon `T \ge \max(t_0, 1)` (with well-defined positive
   denominators `\bar{n}^0(t_1) - c_P > 0`, `\hat{\nu}_0^0(t_1) - c_P > 0`, and
   `\hat{n}_0^0(t_1) \ge 1` at the witness step `t_1 \in [t_0, T]`) such that the uniform
   confidence event over `t \in [t_0, T]` has probability strictly less than `1 - 2 T^{1-\alpha}`.
   This refutes both the literal `\bar{n}^k(t) - c_P` denominator (which coincides with the
   repaired `\phi_i n^k(t) - c_P` on this balanced network) and the `\hat{\nu}_i^k(t) - c_P`
   denominator.
4. **Supporting counterexamples to broken proof steps in downstream results**:
   Because Lemma 4 (`\label{lem:suboptimal_pulls_correct}`, `main.tex:611-650`) and Theorem 1
   (`\label{thm:expected_regret}`, `main.tex:655-693`) strictly depend on refuted Lemma 3, they are
   not formalized as conditional wrappers. We also record concrete counterexamples to three
   additional broken steps inside their proofs: `counterexample_lemma4_optimal_pull_dominance`
   (refuting `\hat{\nu}_i^{k_i^\star}(t) \ge \hat{\nu}_i^k(t)` under heterogeneous arm access,
   `main.tex:639`), `counterexample_lemma4_unshifted_threshold` (refuting `4 c_P / \Delta_i^k` vs.
   `8 c_P / \Delta_i^k + c_P`, `main.tex:647`), and `counterexample_theorem1_tail_exponent`
   (refuting `T \cdot 2 T^{1-\alpha} = 2 T^{1-\alpha}`, `main.tex:688`).

## Main declarations

* `Papers.arxiv_2603_22881.hoeffding_networkEmpiricalMean`,
  `Papers.arxiv_2603_22881.two_mul_exp_neg_two_mul_sq`
* `Papers.arxiv_2603_22881.twoAgentDigraph`,
  `Papers.arxiv_2603_22881.twoAgentAccessMatrix`,
  `Papers.arxiv_2603_22881.twoAgentActions`,
  `Papers.arxiv_2603_22881.bernoulliHalfMeasure`,
  `Papers.arxiv_2603_22881.TwoAgentSampleSpace`,
  `Papers.arxiv_2603_22881.twoAgentProbMeasure`,
  `Papers.arxiv_2603_22881.twoAgentRewards`,
  `Papers.arxiv_2603_22881.twoAgentObsRewards`,
  `Papers.arxiv_2603_22881.standing_hypotheses_nonvacuous`
* `Papers.arxiv_2603_22881.disproof_lemma3_ucb_bound`,
  `Papers.arxiv_2603_22881.disproof_lemma3_ucb_bound_literal`,
  `Papers.arxiv_2603_22881.counterexample_lemma3_t_zero`
* `Papers.arxiv_2603_22881.counterexample_lemma4_optimal_pull_dominance`,
  `Papers.arxiv_2603_22881.counterexample_lemma4_unshifted_threshold`,
  `Papers.arxiv_2603_22881.counterexample_theorem1_tail_exponent`

## Source correspondence & formalization notes

* Section 3.4 Eq. (15) & Section 4.3 (`main.tex`, lines 366,
  557–598): `hoeffding_networkEmpiricalMean`, `two_mul_exp_neg_two_mul_sq`,
  `disproof_lemma3_ucb_bound`, `disproof_lemma3_ucb_bound_literal`, `counterexample_lemma3_t_zero`.
* Section 4.4 (lines 611–693): Lemma 4 and Theorem 1 depend on refuted Lemma 3 and are not
  formalized; additional
  broken steps are witnessed by `counterexample_lemma4_optimal_pull_dominance`,
  `counterexample_lemma4_unshifted_threshold`, and `counterexample_theorem1_tail_exponent`.
* See `Papers/arxiv_2603_22881/README.md` (`## Formalization Notes` and
  `## Refuted Key Results`).
-/

@[expose] public section

namespace Papers.arxiv_2603_22881

open Filter Finset Function Matrix MeasureTheory ProbabilityTheory Real Relation
open scoped ENNReal NNReal Topology

/-! ### 1. Hoeffding Concentration for the Network Empirical Mean (Sections 3.4 & 4.3) -/

section HoeffdingConcentration

variable {V K Ω : Type*} [MeasurableSpace Ω]

private lemma pullIndicator_sq (a : ℕ → V → K) (τ : ℕ) (i : V) (k : K) :
    (pullIndicator a τ i k) ^ 2 = pullIndicator a τ i k := by
  classical
  rw [pullIndicator_def]
  split_ifs <;> norm_num

variable [Fintype V]

/-- **Hoeffding's inequality for the network-wide empirical mean** (Section 3.4 Eq. (15),
`main.tex:366`, and Section 4.3, `main.tex:572`):
For mutually independent reward random variables `X : ℕ × V → Ω → ℝ` bounded in `[0, 1]` almost
surely with common mean `\mu^k`, and any deterministic action profile `a : ℕ → V → K` with
positive network pull count `n^k(t) > 0`, for every `\epsilon \ge 0`:
`\mathbb{P}(|\mu_{\mathrm{emp}}^k(t) - \mu^k| \ge \epsilon) \le 2 \exp(-2 n^k(t) \epsilon^2)`. -/
theorem hoeffding_networkEmpiricalMean {μ_meas : Measure Ω} [IsProbabilityMeasure μ_meas]
    (a : ℕ → V → K) (k : K) (t : ℕ) (hn : 0 < networkPullCount a t k)
    {X : ℕ × V → Ω → ℝ} (hindep : iIndepFun X μ_meas)
    (hmeas : ∀ p : ℕ × V, AEMeasurable (X p) μ_meas)
    (hbnd : ∀ p : ℕ × V, ∀ᵐ ω ∂μ_meas, X p ω ∈ Set.Icc (0 : ℝ) 1)
    {μ_k : ℝ} (hmean : ∀ p : ℕ × V, ∫ ω, X p ω ∂μ_meas = μ_k)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ_meas.real {ω | ε ≤ |networkEmpiricalMean a (fun τ i ↦ X (τ, i) ω) k t - μ_k|} ≤
      2 * Real.exp (-2 * networkPullCount a t k * ε ^ 2) := by
  let S : Finset (ℕ × V) := Finset.range t ×ˢ Finset.univ
  let Y : ℕ × V → Ω → ℝ := fun p ω ↦ pullIndicator a p.1 p.2 k * (X p ω - μ_k)
  let c : ℕ × V → ℝ≥0 := fun p ↦
    ⟨pullIndicator a p.1 p.2 k / 4, div_nonneg (pullIndicator_nonneg a p.1 p.2 k) (by norm_num)⟩
  have hY_indep : iIndepFun Y μ_meas :=
    hindep.comp (fun p x ↦ pullIndicator a p.1 p.2 k * (x - μ_k)) (fun _ ↦ by fun_prop)
  have hY_subG : ∀ p ∈ S, HasSubgaussianMGF (Y p) (c p) μ_meas := fun p _ ↦ by
    have h0 := hasSubgaussianMGF_of_mem_Icc (hmeas p) (hbnd p)
    rw [hmean p] at h0
    have h1 := h0.const_mul (pullIndicator a p.1 p.2 k)
    convert h1 using 2
    ext
    change pullIndicator a p.1 p.2 k / 4 =
      pullIndicator a p.1 p.2 k ^ 2 * ((‖(1 : ℝ) - 0‖ / 2) ^ 2)
    rw [sub_zero, norm_one, pullIndicator_sq]
    ring
  have hsum_subG : HasSubgaussianMGF (fun ω ↦ ∑ p ∈ S, Y p ω) (∑ p ∈ S, c p) μ_meas :=
    HasSubgaussianMGF.sum_of_iIndepFun hY_indep hY_subG
  have hc_sum : ((∑ p ∈ S, c p : ℝ≥0) : ℝ) = networkPullCount a t k / 4 := by
    rw [NNReal.coe_sum]
    change (∑ p ∈ S, pullIndicator a p.1 p.2 k / 4) = networkPullCount a t k / 4
    simp only [S, Finset.sum_product, ← Finset.sum_div, networkPullCount_def,
      localPullCount_eq_sum]
    rw [Finset.sum_comm]
  have hS_eq : ∀ ω : Ω, ∑ p ∈ S, Y p ω =
      (networkEmpiricalMean a (fun τ i ↦ X (τ, i) ω) k t - μ_k) * networkPullCount a t k := by
    intro ω
    have hsum_rew : ∑ p ∈ S, pullIndicator a p.1 p.2 k * X p ω =
        networkCumReward a (fun τ i ↦ X (τ, i) ω) t k := by
      simp only [S, Finset.sum_product, networkCumReward_def, localCumReward_eq_sum]
      rw [Finset.sum_comm]
    have hsum_pull : ∑ p ∈ S, pullIndicator a p.1 p.2 k * μ_k =
        networkPullCount a t k * μ_k := by
      simp only [S, Finset.sum_product, ← Finset.sum_mul, networkPullCount_def,
        localPullCount_eq_sum]
      rw [Finset.sum_comm]
    calc ∑ p ∈ S, Y p ω
        = (∑ p ∈ S, pullIndicator a p.1 p.2 k * X p ω) -
            ∑ p ∈ S, pullIndicator a p.1 p.2 k * μ_k := by
          simp only [Y, mul_sub, Finset.sum_sub_distrib]
      _ = networkCumReward a (fun τ i ↦ X (τ, i) ω) t k - networkPullCount a t k * μ_k := by
          rw [hsum_rew, hsum_pull]
      _ = (networkEmpiricalMean a (fun τ i ↦ X (τ, i) ω) k t - μ_k) * networkPullCount a t k := by
          rw [networkEmpiricalMean_def, sub_mul, div_mul_cancel₀ _ hn.ne', mul_comm μ_k]
  have hthr_nn : 0 ≤ networkPullCount a t k * ε := mul_nonneg hn.le hε
  have hexp_eq : -(networkPullCount a t k * ε) ^ 2 / (2 * (∑ p ∈ S, c p : ℝ≥0)) =
      -2 * networkPullCount a t k * ε ^ 2 := by
    rw [hc_sum]; field_simp [hn.ne']; ring
  have hpos_tail : μ_meas.real {ω | networkPullCount a t k * ε ≤ ∑ p ∈ S, Y p ω} ≤
      Real.exp (-2 * networkPullCount a t k * ε ^ 2) := by
    rw [← hexp_eq]; exact hsum_subG.measure_ge_le hthr_nn
  have hneg_tail : μ_meas.real {ω | networkPullCount a t k * ε ≤ -(∑ p ∈ S, Y p ω)} ≤
      Real.exp (-2 * networkPullCount a t k * ε ^ 2) := by
    rw [← hexp_eq]; exact hsum_subG.neg.measure_ge_le hthr_nn
  have hsub : {ω | ε ≤ |networkEmpiricalMean a (fun τ i ↦ X (τ, i) ω) k t - μ_k|} ⊆
      {ω | networkPullCount a t k * ε ≤ ∑ p ∈ S, Y p ω} ∪
      {ω | networkPullCount a t k * ε ≤ -(∑ p ∈ S, Y p ω)} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union, hS_eq ω] at hω ⊢
    rcases le_abs.mp hω with h1 | h2
    · left; nlinarith
    · right; nlinarith
  calc μ_meas.real {ω | ε ≤ |networkEmpiricalMean a (fun τ i ↦ X (τ, i) ω) k t - μ_k|}
      ≤ μ_meas.real ({ω | networkPullCount a t k * ε ≤ ∑ p ∈ S, Y p ω} ∪
          {ω | networkPullCount a t k * ε ≤ -(∑ p ∈ S, Y p ω)}) := measureReal_mono hsub
    _ ≤ μ_meas.real {ω | networkPullCount a t k * ε ≤ ∑ p ∈ S, Y p ω} +
          μ_meas.real {ω | networkPullCount a t k * ε ≤ -(∑ p ∈ S, Y p ω)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-2 * networkPullCount a t k * ε ^ 2) +
          Real.exp (-2 * networkPullCount a t k * ε ^ 2) := add_le_add hpos_tail hneg_tail
    _ = 2 * Real.exp (-2 * networkPullCount a t k * ε ^ 2) := by ring

/-- Exact Hoeffding radius calibration from the proof of Lemma 3 (`\label{lem:ucb_bound}`,
`main.tex:575-581`): for `\epsilon = \sqrt{\frac{\alpha \log(t \hat{g}_i^k(t))}{2 n^k(t)}}` with
`n^k(t) > 0`, `t \hat{g}_i^k(t) \ge 1`, and `\alpha \ge 0`,
`2 \exp(-2 n^k(t) \epsilon^2) = 2 (t \hat{g}_i^k(t))^{-\alpha}`. -/
theorem two_mul_exp_neg_two_mul_sq {n tg α : ℝ} (hn : 0 < n) (htg : 1 ≤ tg) (hα : 0 ≤ α) :
    let ε := Real.sqrt (α * Real.log tg / (2 * n))
    2 * Real.exp (-2 * n * ε ^ 2) = 2 * tg ^ (-α) := by
  intro ε
  have hlog_nn : 0 ≤ Real.log tg := Real.log_nonneg htg
  have harg_nn : 0 ≤ α * Real.log tg / (2 * n) := by positivity
  have hsq : ε ^ 2 = α * Real.log tg / (2 * n) := Real.sq_sqrt harg_nn
  have hexp : -2 * n * ε ^ 2 = -α * Real.log tg := by
    rw [hsq]
    field_simp [hn.ne']
  rw [hexp, Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one htg), mul_comm (Real.log tg) (-α)]

end HoeffdingConcentration

/-! ### 2. Two-Agent Stochastic Bandit Model & Standing-Hypothesis Non-Vacuity -/

section TwoAgentModel

/-- Strongly connected balanced 2-agent communication digraph `0 ↔ 1` on `Fin 2` (`N = 2 \ge 2`). -/
def twoAgentDigraph : Digraph (Fin 2) where
  Adj u v := u ≠ v

instance instDecidableRelTwoAgentDigraph : DecidableRel twoAgentDigraph.Adj :=
  fun u v ↦ by unfold twoAgentDigraph; infer_instance

instance instDecidableRelLooplessTwoAgentDigraph :
    DecidableRel twoAgentDigraph.loopless.Adj :=
  fun u v ↦ decidable_of_iff (twoAgentDigraph.Adj u v ∧ u ≠ v)
    (Digraph.loopless_adj twoAgentDigraph u v).symm

/-- `twoAgentDigraph` is strongly connected. -/
theorem isStronglyConnected_twoAgentDigraph : twoAgentDigraph.IsStronglyConnected := by
  intro u v
  by_cases huv : u = v
  · subst huv; exact .refl
  · exact .single huv

/-- Identity `2 × 2` arm-access matrix `C = I_2` (`\mathcal{K}_0 = \{0\}`, `\mathcal{K}_1 = \{1\}`,
generation masses `g^0 = g^1 = 1`). -/
def twoAgentAccessMatrix : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Unique feasible action profile under `twoAgentAccessMatrix`: agent `i` selects arm `i`. -/
def twoAgentActions : ℕ → Fin 2 → Fin 2 := fun _ i ↦ i

/-- Fair Bernoulli`(1/2)` probability measure on `Bool`. -/
noncomputable def bernoulliHalfMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

instance instIsProbabilityMeasureBernoulliHalfMeasure :
    IsProbabilityMeasure bernoulliHalfMeasure := by
  constructor
  simp only [bernoulliHalfMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  exact ENNReal.add_halves 1

/-- Canonical infinite product sample space `\Omega = (\mathbb{N} \times \mathrm{Fin}\,2 \times
\mathrm{Fin}\,2) \to \mathrm{Bool}` carrying i.i.d. Bernoulli`(1/2)` rewards across time, agents,
and arms. -/
abbrev TwoAgentSampleSpace : Type := (ℕ × Fin 2 × Fin 2) → Bool

/-- Infinite product Bernoulli`(1/2)` probability measure on `TwoAgentSampleSpace`. -/
noncomputable def twoAgentProbMeasure : Measure TwoAgentSampleSpace :=
  Measure.infinitePi fun _ : ℕ × Fin 2 × Fin 2 ↦ bernoulliHalfMeasure

instance instIsProbabilityMeasureTwoAgentProbMeasure :
    IsProbabilityMeasure twoAgentProbMeasure := by
  unfold twoAgentProbMeasure
  infer_instance

/-- Reward random variables `X_i^k(t) \in \{0, 1\} \subseteq [0, 1]` indexed by `(t, i, k)`. -/
def twoAgentRewards (p : ℕ × Fin 2 × Fin 2) (ω : TwoAgentSampleSpace) : ℝ :=
  if ω p then 1 else 0

/-- Observed instantaneous reward `r_i(t) = X_i^{a_i(t)}(t)` on sample path `\omega`. -/
def twoAgentObsRewards (ω : TwoAgentSampleSpace) (t : ℕ) (i : Fin 2) : ℝ :=
  twoAgentRewards (t, i, twoAgentActions t i) ω

private lemma bernoulliHalfMeasure_singleton_true :
    bernoulliHalfMeasure ({true} : Set Bool) = (1 / 2 : ℝ≥0∞) := by
  simp [bernoulliHalfMeasure]

private lemma outDegreeWeightMatrix_twoAgentDigraph_apply (j i : Fin 2) :
    outDegreeWeightMatrix twoAgentDigraph j i = 1 / 2 := by
  have hd : strictOutDegree twoAgentDigraph i = 1 := by
    rw [strictOutDegree_def, Digraph.outDegree_eq_card_filter]
    fin_cases i <;> decide
  have hmem : j ∈ closedOutNeighbors twoAgentDigraph i := by
    rw [mem_closedOutNeighbors_iff]
    by_cases hji : j = i
    · exact .inl hji
    · exact .inr ⟨Ne.symm hji, Ne.symm hji⟩
  classical
  rw [outDegreeWeightMatrix_def]
  simp only [Matrix.of_apply, hmem, ↓reduceIte, hd]
  norm_num

private lemma perronVec_twoAgentDigraph_eq :
    perronVec (outDegreeWeightMatrix_mem_colStochastic twoAgentDigraph)
      (isPrimitive_outDegreeWeightMatrix isStronglyConnected_twoAgentDigraph).isIrreducible =
      fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
  set hP := outDegreeWeightMatrix_mem_colStochastic twoAgentDigraph
  set hprim := isPrimitive_outDegreeWeightMatrix isStronglyConnected_twoAgentDigraph
  refine (existsUnique_perronVec hP hprim.isIrreducible).unique
    ⟨perronVec_pos hP hprim.isIrreducible, sum_perronVec hP hprim.isIrreducible,
      mulVec_perronVec hP hprim.isIrreducible⟩ ⟨fun _ ↦ by norm_num, ?_, ?_⟩
  · simp
  · ext i
    simp [mulVec, dotProduct, outDegreeWeightMatrix_twoAgentDigraph_apply]

private lemma auxWeight_twoAgentDigraph (t : ℕ) (i : Fin 2) :
    auxWeight (outDegreeWeightMatrix twoAgentDigraph) t i = 1 := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp [auxWeight_succ, mulVec, dotProduct, outDegreeWeightMatrix_twoAgentDigraph_apply, ih]

private lemma accessEstimate_twoAgentDigraph (t : ℕ) (ht : 1 ≤ t) (i : Fin 2) :
    accessEstimate (outDegreeWeightMatrix twoAgentDigraph) twoAgentAccessMatrix 0 t i = 1 / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  clear ht
  induction m generalizing i with
  | zero =>
    simp [accessEstimate_succ, accessEstimate_zero, mulVec, dotProduct,
      outDegreeWeightMatrix_twoAgentDigraph_apply, twoAgentAccessMatrix]
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, accessEstimate_succ]
    simp [mulVec, dotProduct, outDegreeWeightMatrix_twoAgentDigraph_apply, ih]

private lemma generationMassEstimate_twoAgentDigraph (t : ℕ) (ht : 1 ≤ t) (i : Fin 2) :
    generationMassEstimate (outDegreeWeightMatrix twoAgentDigraph) twoAgentAccessMatrix 0 t i =
      1 := by
  rw [generationMassEstimate_def, accessEstimate_twoAgentDigraph t ht i,
    auxWeight_twoAgentDigraph t i]
  norm_num

private lemma pullEstimate_twoAgentDigraph (t : ℕ) (ht : 1 ≤ t) :
    pullEstimate (outDegreeWeightMatrix twoAgentDigraph) twoAgentActions 0 t 0 =
      ((t : ℝ) + 1) / 2 ∧
    pullEstimate (outDegreeWeightMatrix twoAgentDigraph) twoAgentActions 0 t 1 =
      ((t : ℝ) - 1) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  clear ht
  induction m with
  | zero =>
    constructor
    · simp [pullEstimate_succ, pullEstimate_zero, pullIndicator_def, twoAgentActions]
    · simp [pullEstimate_succ, pullEstimate_zero, pullIndicator_def, twoAgentActions]
  | succ m ih =>
    rcases ih with ⟨ih0, ih1⟩
    constructor
    · rw [pullEstimate_succ]
      simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two,
        outDegreeWeightMatrix_twoAgentDigraph_apply, ih0, ih1, pullIndicator_def, twoAgentActions]
      push_cast
      norm_num
      ring
    · rw [pullEstimate_succ]
      simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two,
        outDegreeWeightMatrix_twoAgentDigraph_apply, ih0, ih1, pullIndicator_def, twoAgentActions]
      push_cast
      norm_num
      ring

private lemma globalPullEstimate_twoAgentDigraph (t : ℕ) (ht : 1 ≤ t) :
    globalPullEstimate (outDegreeWeightMatrix twoAgentDigraph) twoAgentActions 0 t 0 =
      (t : ℝ) + 1 := by
  rw [globalPullEstimate_def, (pullEstimate_twoAgentDigraph t ht).1,
    auxWeight_twoAgentDigraph t 0]
  simp only [Fintype.card_fin, Nat.cast_ofNat, div_one]
  ring

private lemma weightedPullCount_twoAgentDigraph (t : ℕ) :
    weightedPullCount
      (perronVec (outDegreeWeightMatrix_mem_colStochastic twoAgentDigraph)
        (isPrimitive_outDegreeWeightMatrix isStronglyConnected_twoAgentDigraph).isIrreducible)
      twoAgentActions 0 t = (t : ℝ) / 2 := by
  rw [perronVec_twoAgentDigraph_eq, weightedPullCount_def, Fin.sum_univ_two]
  have h0 : localPullCount twoAgentActions t 0 0 = t := by
    simp [localPullCount_eq_sum, pullIndicator_def, twoAgentActions]
  have h1 : localPullCount twoAgentActions t 1 0 = 0 := by
    simp [localPullCount_eq_sum, pullIndicator_def, twoAgentActions]
  rw [h0, h1]
  ring

private lemma rewardEstimate_eq_pullEstimate_of_all_true (ω : TwoAgentSampleSpace) (t : ℕ)
    (hω : ∀ τ < t, ω (τ, 0, 0) = true) :
    rewardEstimate (outDegreeWeightMatrix twoAgentDigraph) twoAgentActions
      (twoAgentObsRewards ω) 0 t =
      pullEstimate (outDegreeWeightMatrix twoAgentDigraph) twoAgentActions 0 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hprev := ih fun τ hτ ↦ hω τ (Nat.lt_succ_of_lt hτ)
    rw [rewardEstimate_succ, pullEstimate_succ, hprev]
    congr 1
    ext i
    fin_cases i
    · simp [pullIndicator_def, twoAgentActions, twoAgentObsRewards, twoAgentRewards,
        hω t (Nat.lt_succ_self t)]
    · simp [pullIndicator_def, twoAgentActions]

private lemma twoAgentProbMeasure_allTrue_real (t₁ : ℕ) :
    twoAgentProbMeasure.real {ω : TwoAgentSampleSpace | ∀ τ < t₁, ω (τ, 0, 0) = true} =
      (1 / 2 : ℝ) ^ t₁ := by
  let S : Finset (ℕ × Fin 2 × Fin 2) := (Finset.range t₁).image fun τ ↦ (τ, (0 : Fin 2), 0)
  have hset : {ω : TwoAgentSampleSpace | ∀ τ < t₁, ω (τ, 0, 0) = true} =
      Set.pi (S : Set (ℕ × Fin 2 × Fin 2)) (fun _ ↦ ({true} : Set Bool)) := by
    ext ω
    simp [S, Set.mem_pi]
  have hcard : S.card = t₁ := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h), Finset.card_range]
  have hmeas : twoAgentProbMeasure
      (Set.pi (S : Set (ℕ × Fin 2 × Fin 2)) (fun _ ↦ ({true} : Set Bool))) =
      (1 / 2 : ℝ≥0∞) ^ t₁ := by
    rw [twoAgentProbMeasure, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton true)]
    simp only [bernoulliHalfMeasure_singleton_true, Finset.prod_const, hcard]
  rw [hset, measureReal_def, hmeas, ENNReal.toReal_pow]
  norm_num

private lemma measurableSet_allTrue (t₁ : ℕ) :
    MeasurableSet {ω : TwoAgentSampleSpace | ∀ τ < t₁, ω (τ, 0, 0) = true} := by
  let S : Finset (ℕ × Fin 2 × Fin 2) := (Finset.range t₁).image fun τ ↦ (τ, (0 : Fin 2), 0)
  have hset : {ω : TwoAgentSampleSpace | ∀ τ < t₁, ω (τ, 0, 0) = true} =
      Set.pi (S : Set (ℕ × Fin 2 × Fin 2)) (fun _ ↦ ({true} : Set Bool)) := by
    ext ω
    simp [S, Set.mem_pi]
  rw [hset]
  exact MeasurableSet.pi S.countable_toSet fun _ _ ↦ measurableSet_singleton true

/-- **Standing-hypothesis non-vacuity theorem**:
Verifies that every standing hypothesis of `arXiv:2603.22881v1` holds jointly on the concrete
2-agent, 2-arm stochastic bandit model `(twoAgentDigraph, twoAgentAccessMatrix,
twoAgentProbMeasure, twoAgentRewards, twoAgentActions)`:
1. `N = |\mathcal{V}| = 2 \ge 2` (Section 2.2, `main.tex:201`);
2. `twoAgentDigraph` is strongly connected (Assumption 3, `main.tex:278`);
3. `twoAgentAccessMatrix` is binary (`Eq. (5)`), gives every agent a nonempty accessible arm set
   (`main.tex:212-213`), and satisfies Assumption 1 (`HasCollectiveArmAccess`, `main.tex:267`);
4. the out-degree weight matrix `P = outDegreeWeightMatrix twoAgentDigraph` is column-stochastic,
   primitive, and balanced (`\phi_i = 1/2 = 1/N`, so `\bar{\mu}^k = \mu_{\mathrm{emp}}^k` and
   `\bar{n}^k = \phi_i n^k` identically);
5. the rewards `twoAgentRewards` are bounded in `[0, 1]`, mutually independent across time,
   agents, and arms (`iIndepFun`), identically distributed (`IdentDistrib`), and have common mean
   `1/2` (Assumption 4, `main.tex:215, 285`); and
6. `twoAgentActions` is a literal execution of Algorithm 1 (`IsA2CUCBActionSeq`, `main.tex:385-437`)
   for every `\alpha \in \mathbb{R}` and every sample path `\omega`. -/
theorem standing_hypotheses_nonvacuous :
    2 ≤ Fintype.card (Fin 2) ∧
      twoAgentDigraph.IsStronglyConnected ∧
      IsBinaryAccessMatrix twoAgentAccessMatrix ∧
      (∀ i : Fin 2, (accessibleArms twoAgentAccessMatrix i).Nonempty) ∧
      HasCollectiveArmAccess twoAgentAccessMatrix ∧
      (perronVec (outDegreeWeightMatrix_mem_colStochastic twoAgentDigraph)
        (isPrimitive_outDegreeWeightMatrix isStronglyConnected_twoAgentDigraph).isIrreducible =
        fun _ : Fin 2 ↦ (Fintype.card (Fin 2) : ℝ)⁻¹) ∧
      (∀ p ω, 0 ≤ twoAgentRewards p ω ∧ twoAgentRewards p ω ≤ 1) ∧
      iIndepFun twoAgentRewards twoAgentProbMeasure ∧
      (∀ p q, IdentDistrib (twoAgentRewards p) (twoAgentRewards q)
        twoAgentProbMeasure twoAgentProbMeasure) ∧
      (∀ p, ∫ ω, twoAgentRewards p ω ∂twoAgentProbMeasure = 1 / 2) ∧
      (∀ (α : ℝ) (ω : TwoAgentSampleSpace),
        IsA2CUCBActionSeq α (outDegreeWeightMatrix twoAgentDigraph) twoAgentAccessMatrix
          (twoAgentObsRewards ω) twoAgentActions) := by
  have hbin : IsBinaryAccessMatrix twoAgentAccessMatrix := fun i k ↦ by
    fin_cases i <;> fin_cases k <;> simp [twoAgentAccessMatrix]
  have hne : ∀ i : Fin 2, (accessibleArms twoAgentAccessMatrix i).Nonempty := fun i ↦
    ⟨i, by simp [mem_accessibleArms_iff, twoAgentAccessMatrix]⟩
  have hcoll : HasCollectiveArmAccess twoAgentAccessMatrix := fun k ↦ by
    rw [generationMass_def, Fin.sum_univ_two]
    fin_cases k <;> simp [twoAgentAccessMatrix, Matrix.one_apply]
  have hφ : perronVec (outDegreeWeightMatrix_mem_colStochastic twoAgentDigraph)
      (isPrimitive_outDegreeWeightMatrix isStronglyConnected_twoAgentDigraph).isIrreducible =
      fun _ : Fin 2 ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ := by
    rw [perronVec_twoAgentDigraph_eq]
    ext i
    norm_num
  have hbnd : ∀ p ω, 0 ≤ twoAgentRewards p ω ∧ twoAgentRewards p ω ≤ 1 := fun p ω ↦ by
    dsimp [twoAgentRewards]; split_ifs <;> norm_num
  have hbool_meas : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else 0) :=
    measurable_of_countable _
  have hindep : iIndepFun twoAgentRewards twoAgentProbMeasure := by
    have heval := TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ × Fin 2 × Fin 2 ↦ bernoulliHalfMeasure)
    exact heval.comp (fun _ b ↦ if b then (1 : ℝ) else 0) (fun _ ↦ hbool_meas)
  have hident : ∀ p q, IdentDistrib (twoAgentRewards p) (twoAgentRewards q)
      twoAgentProbMeasure twoAgentProbMeasure := fun p q ↦
    (Measure.identDistrib_eval_infinitePi bernoulliHalfMeasure p q).comp hbool_meas
  have hmean : ∀ p, ∫ ω, twoAgentRewards p ω ∂twoAgentProbMeasure = 1 / 2 := fun p ↦ by
    let E : Set TwoAgentSampleSpace :=
      Set.pi (({p} : Finset (ℕ × Fin 2 × Fin 2)) : Set (ℕ × Fin 2 × Fin 2))
        (fun _ ↦ ({true} : Set Bool))
    have hE_meas : MeasurableSet E :=
      MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ measurableSet_singleton true
    have hfun : twoAgentRewards p = E.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases h : ω p = true
      · have hmem : ω ∈ E := by simp [E, h]
        simp [twoAgentRewards, h, Set.indicator_of_mem hmem]
      · have hnot : ω ∉ E := by simp [E, h]
        simp [twoAgentRewards, h, Set.indicator_of_notMem hnot]
    have hE_prob : twoAgentProbMeasure E = (1 / 2 : ℝ≥0∞) := by
      rw [twoAgentProbMeasure, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton true)]
      simp [bernoulliHalfMeasure_singleton_true]
    rw [hfun, integral_indicator_const _ hE_meas, smul_eq_mul, mul_one, measureReal_def, hE_prob]
    norm_num
  have hucb : ∀ (α : ℝ) (ω : TwoAgentSampleSpace),
      IsA2CUCBActionSeq α (outDegreeWeightMatrix twoAgentDigraph) twoAgentAccessMatrix
        (twoAgentObsRewards ω) twoAgentActions := fun α ω t i ↦ by
    refine ⟨by simp [mem_accessibleArms_iff, twoAgentAccessMatrix, twoAgentActions], fun k hk ↦ ?_⟩
    rw [mem_accessibleArms_iff] at hk
    have hki : k = i := by
      fin_cases i <;> fin_cases k <;> simp [twoAgentAccessMatrix] at hk ⊢
    subst hki
    exact le_rfl
  exact ⟨by decide, isStronglyConnected_twoAgentDigraph, hbin, hne, hcoll, hφ, hbnd, hindep,
    hident, hmean, hucb⟩

end TwoAgentModel

/-! ### 3. Formal Refutation of Lemma 3 (`\label{lem:ucb_bound}`, `main.tex:557-598`) -/

section Lemma3Refutation

/-- **Formal disproof of Lemma 3 (`\label{lem:ucb_bound}`, `main.tex:557-598`) under all standing
and local hypotheses (arbitrary burn-in `t_0`)**:
On the concrete 2-agent, 2-arm balanced strongly connected stochastic bandit model satisfying all
standing hypotheses (`standing_hypotheses_nonvacuous`), for **every** `\alpha > 1`, **every**
constant `c_P > 0`, and **every** burn-in threshold `t_0 : \mathbb{N}`, there exist a horizon
`T \ge \max(t_0, 1)` and a witness time `t_1 \in [t_0, T]` with strictly positive denominators
`\bar{n}^0(t_1) - c_P > 0`, `\hat{\nu}_0^0(t_1) - c_P > 0`, unclipped ratio denominator
`\hat{n}_0^0(t_1) \ge 1`, and `t_1 \hat{g}_0^0(t_1) \ge 1`, such that the uniform confidence event
over `t \in [t_0, T]` has probability strictly less than `1 - 2 T^{1-\alpha}` — both for the
paper's `\bar{n}^k(t) - c_P` denominator (which equals the repaired `\phi_i n^k(t) - c_P` on this
balanced network) and for the `\hat{\nu}_i^k(t) - c_P` denominator used in Section 4.4. -/
theorem disproof_lemma3_ucb_bound {α c_P : ℝ} (hα : 1 < α) (hc_P : 0 < c_P) (t₀ : ℕ) :
    let P := outDegreeWeightMatrix twoAgentDigraph
    let C := twoAgentAccessMatrix
    let a := twoAgentActions
    let φ := perronVec (outDegreeWeightMatrix_mem_colStochastic twoAgentDigraph)
      (isPrimitive_outDegreeWeightMatrix isStronglyConnected_twoAgentDigraph).isIrreducible
    let μ₀ : ℝ := 1 / 2
    ∃ T : ℕ, max t₀ 1 ≤ T ∧
      (∃ t₁ ∈ Finset.Icc t₀ T,
        1 ≤ t₁ ∧
        c_P < weightedPullCount φ a 0 t₁ ∧
        c_P < globalPullEstimate P a 0 t₁ 0 ∧
        1 ≤ pullEstimate P a 0 t₁ 0 ∧
        1 ≤ (t₁ : ℝ) * generationMassEstimate P C 0 t₁ 0) ∧
      twoAgentProbMeasure.real
        {ω : TwoAgentSampleSpace | ∀ t ∈ Finset.Icc t₀ T,
          |empiricalMeanEstimate P a (twoAgentObsRewards ω) 0 t 0 - μ₀| ≤
            ucbBonus α P C a 0 t 0 + 2 * c_P / (weightedPullCount φ a 0 t - c_P)} <
        1 - 2 * (T : ℝ) ^ (1 - α) ∧
      twoAgentProbMeasure.real
        {ω : TwoAgentSampleSpace | ∀ t ∈ Finset.Icc t₀ T,
          |empiricalMeanEstimate P a (twoAgentObsRewards ω) 0 t 0 - μ₀| ≤
            ucbBonus α P C a 0 t 0 + 2 * c_P / (globalPullEstimate P a 0 t 0 - c_P)} <
        1 - 2 * (T : ℝ) ^ (1 - α) := by
  intro P C a φ μ₀
  have hlog_zero : Tendsto (fun t : ℕ ↦ α * Real.log (t : ℝ) / ((t : ℝ) + 1)) atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hnat : Tendsto (fun t : ℕ ↦ α * (Real.log (t : ℝ) / (t : ℝ))) atTop (𝓝 0) := by
      simpa using (hlog_div.comp tendsto_natCast_atTop_atTop).const_mul α
    refine squeeze_zero' ?_ ?_ hnat
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have ht_ge1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have hlog_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg ht_ge1
      positivity
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have ht_ge1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have ht_pos : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht_ge1
      have hlog_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg ht_ge1
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hlog_nn ht_pos (by linarith)) (by linarith)
  have hB_ev : ∀ᶠ t : ℕ in atTop, α * Real.log (t : ℝ) / ((t : ℝ) + 1) < (1 / 4 : ℝ) ^ 2 :=
    (tendsto_order.mp hlog_zero).2 ((1 / 4 : ℝ) ^ 2) (by norm_num)
  obtain ⟨N_B, hN_B⟩ := eventually_atTop.mp hB_ev
  obtain ⟨N_c, hN_c⟩ := exists_nat_gt (20 * c_P + 2)
  let t₁ : ℕ := max (max t₀ 1) (max N_B N_c)
  have ht₁_t0 : t₀ ≤ t₁ := (le_max_left t₀ 1).trans (le_max_left _ _)
  have ht₁_1 : 1 ≤ t₁ := (le_max_right t₀ 1).trans (le_max_left _ _)
  have ht₁_B : N_B ≤ t₁ := (le_max_left N_B N_c).trans (le_max_right _ _)
  have ht₁_c : 20 * c_P + 2 < (t₁ : ℝ) :=
    lt_of_lt_of_le hN_c (by exact_mod_cast (le_max_right N_B N_c).trans (le_max_right _ _))
  have hB_lt : ucbBonus α P C a 0 t₁ 0 < 1 / 4 := by
    rw [ucbBonus_def, generationMassEstimate_twoAgentDigraph t₁ ht₁_1 0, mul_one,
      globalPullEstimate_twoAgentDigraph t₁ ht₁_1]
    have hlt := hN_B t₁ ht₁_B
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    exact Real.sqrt_lt_sqrt (by
      have ht₁_ge1 : (1 : ℝ) ≤ t₁ := by exact_mod_cast ht₁_1
      have hlog_nn : 0 ≤ Real.log (t₁ : ℝ) := Real.log_nonneg ht₁_ge1
      positivity) hlt
  have hw_pull : weightedPullCount φ a 0 t₁ = (t₁ : ℝ) / 2 :=
    weightedPullCount_twoAgentDigraph t₁
  have hν_pull : globalPullEstimate P a 0 t₁ 0 = (t₁ : ℝ) + 1 :=
    globalPullEstimate_twoAgentDigraph t₁ ht₁_1
  have herr_w_lt : 2 * c_P / (weightedPullCount φ a 0 t₁ - c_P) < 1 / 4 := by
    rw [hw_pull, div_lt_iff₀ (by linarith)]
    linarith
  have herr_ν_lt : 2 * c_P / (globalPullEstimate P a 0 t₁ 0 - c_P) < 1 / 4 := by
    rw [hν_pull, div_lt_iff₀ (by linarith)]
    linarith
  have htail_zero : Tendsto (fun T : ℕ ↦ 2 * (T : ℝ) ^ (1 - α)) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun x : ℝ ↦ x ^ (-(α - 1))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (sub_pos.mpr hα)
    have heq : (fun T : ℕ ↦ 2 * (T : ℝ) ^ (1 - α)) =
        fun T : ℕ ↦ 2 * (T : ℝ) ^ (-(α - 1)) := by
      funext T
      congr 2
      ring
    rw [heq]
    simpa using (hrpow.comp tendsto_natCast_atTop_atTop).const_mul 2
  have htail_ev : ∀ᶠ T : ℕ in atTop, 2 * (T : ℝ) ^ (1 - α) < (1 / 2 : ℝ) ^ t₁ :=
    (tendsto_order.mp htail_zero).2 ((1 / 2 : ℝ) ^ t₁) (by positivity)
  obtain ⟨N_T, hN_T⟩ := eventually_atTop.mp htail_ev
  let T : ℕ := max t₁ N_T
  have hT_ge_t1 : t₁ ≤ T := le_max_left t₁ N_T
  have hT_ge : max t₀ 1 ≤ T := (le_max_left _ _).trans hT_ge_t1
  have hT_tail : 2 * (T : ℝ) ^ (1 - α) < (1 / 2 : ℝ) ^ t₁ := hN_T T (le_max_right t₁ N_T)
  have ht₁_mem : t₁ ∈ Finset.Icc t₀ T := Finset.mem_Icc.mpr ⟨ht₁_t0, hT_ge_t1⟩
  have hpull_ge1 : 1 ≤ pullEstimate P a 0 t₁ 0 := by
    rw [(pullEstimate_twoAgentDigraph t₁ ht₁_1).1]
    have ht₁_ge1 : (1 : ℝ) ≤ t₁ := by exact_mod_cast ht₁_1
    linarith
  have htg_ge1 : 1 ≤ (t₁ : ℝ) * generationMassEstimate P C 0 t₁ 0 := by
    rw [generationMassEstimate_twoAgentDigraph t₁ ht₁_1 0, mul_one]
    exact_mod_cast ht₁_1
  let A : Set TwoAgentSampleSpace := {ω | ∀ τ < t₁, ω (τ, 0, 0) = true}
  have hA_meas : MeasurableSet A := measurableSet_allTrue t₁
  have hA_prob : twoAgentProbMeasure.real A = (1 / 2 : ℝ) ^ t₁ :=
    twoAgentProbMeasure_allTrue_real t₁
  have hA_mean : ∀ ω ∈ A, empiricalMeanEstimate P a (twoAgentObsRewards ω) 0 t₁ 0 = 1 := by
    intro ω hω
    rw [empiricalMeanEstimate_of_one_le hpull_ge1,
      rewardEstimate_eq_pullEstimate_of_all_true ω t₁ hω]
    exact div_self (by linarith)
  have hsub_w :
      {ω : TwoAgentSampleSpace | ∀ t ∈ Finset.Icc t₀ T,
        |empiricalMeanEstimate P a (twoAgentObsRewards ω) 0 t 0 - μ₀| ≤
          ucbBonus α P C a 0 t 0 + 2 * c_P / (weightedPullCount φ a 0 t - c_P)} ⊆ Aᶜ := by
    intro ω hω hωA
    have hstep := hω t₁ ht₁_mem
    rw [hA_mean ω hωA] at hstep
    have habs : |(1 : ℝ) - μ₀| = 1 / 2 := by dsimp [μ₀]; norm_num
    linarith
  have hsub_ν :
      {ω : TwoAgentSampleSpace | ∀ t ∈ Finset.Icc t₀ T,
        |empiricalMeanEstimate P a (twoAgentObsRewards ω) 0 t 0 - μ₀| ≤
          ucbBonus α P C a 0 t 0 + 2 * c_P / (globalPullEstimate P a 0 t 0 - c_P)} ⊆ Aᶜ := by
    intro ω hω hωA
    have hstep := hω t₁ ht₁_mem
    rw [hA_mean ω hωA] at hstep
    have habs : |(1 : ℝ) - μ₀| = 1 / 2 := by dsimp [μ₀]; norm_num
    linarith
  have hcompl : twoAgentProbMeasure.real Aᶜ = 1 - (1 / 2 : ℝ) ^ t₁ := by
    rw [probReal_compl_eq_one_sub hA_meas, hA_prob]
  refine ⟨T, hT_ge,
    ⟨t₁, ht₁_mem, ht₁_1, by rw [hw_pull]; linarith, by rw [hν_pull]; linarith, hpull_ge1, htg_ge1⟩,
    ?_, ?_⟩
  · exact lt_of_le_of_lt ((measureReal_mono hsub_w).trans_eq hcompl) (by linarith)
  · exact lt_of_le_of_lt ((measureReal_mono hsub_ν).trans_eq hcompl) (by linarith)

/-- **Literal-range disproof of Lemma 3 (`\label{lem:ucb_bound}`, `main.tex:558`)**:
Specialization of `disproof_lemma3_ucb_bound` to the exact paper range `0 \le t \le T` (`t_0 = 0`).
-/
theorem disproof_lemma3_ucb_bound_literal {α c_P : ℝ} (hα : 1 < α) (hc_P : 0 < c_P) :
    let P := outDegreeWeightMatrix twoAgentDigraph
    let C := twoAgentAccessMatrix
    let a := twoAgentActions
    let φ := perronVec (outDegreeWeightMatrix_mem_colStochastic twoAgentDigraph)
      (isPrimitive_outDegreeWeightMatrix isStronglyConnected_twoAgentDigraph).isIrreducible
    let μ₀ : ℝ := 1 / 2
    ∃ T ≥ 1,
      twoAgentProbMeasure.real
        {ω : TwoAgentSampleSpace | ∀ t ≤ T,
          |empiricalMeanEstimate P a (twoAgentObsRewards ω) 0 t 0 - μ₀| ≤
            ucbBonus α P C a 0 t 0 + 2 * c_P / (weightedPullCount φ a 0 t - c_P)} <
        1 - 2 * (T : ℝ) ^ (1 - α) := by
  intro P C a φ μ₀
  obtain ⟨T, hT, _, hlt, _⟩ := disproof_lemma3_ucb_bound hα hc_P 0
  refine ⟨T, (le_max_right 0 1).trans hT, ?_⟩
  convert hlt using 2
  ext ω
  simp only [Set.mem_ofPred_eq, Finset.mem_Icc, zero_le, true_and]
  rfl

/-- **Boundary evaluation at `t = 0` for Lemma 3 (`\label{lem:ucb_bound}`, `main.tex:558`)**:
At `t = 0`, the consensus states are initialized to zero (`\hat{s}_i^k(0) = 0`,
`\hat{n}_i^k(0) = 0`, `\bar{n}^k(0) = 0`), so Eq. (28) is mathematically undefined/ill-posed at
`t = 0` (`\hat{\nu}_i^k(0) = 0`, `\log 0`, `\bar{n}^k(0) - c_P = -c_P < 0`). Under Lean's
totalized `Real.log 0 = 0` and `_ / 0 = 0`, `empiricalMeanEstimate = 0`, `ucbBonus = 0`, and the
totalized RHS of Eq. (28) evaluates to `-2 < 0 < |\hat{\mu}_i^k(0) - \mu^k|`. (The genuine
mathematical refutation of Lemma 3 at positive times `t_1 \ge 1` with strictly positive
denominators and logarithm arguments is `disproof_lemma3_ucb_bound`.) -/
theorem counterexample_lemma3_t_zero {V K : Type*} [Fintype V] (α : ℝ) (φ : V → ℝ)
    (P : Matrix V V ℝ) (C : Matrix V K ℝ) (a : ℕ → V → K) (r : ℕ → V → ℝ) (k : K) (i : V)
    {c_P μ_k : ℝ} (hc : 0 < c_P) (hμ : 0 < μ_k) :
    empiricalMeanEstimate P a r k 0 i = 0 ∧
      ucbBonus α P C a k 0 i = 0 ∧
      weightedPullCount φ a k 0 = 0 ∧
      ucbBonus α P C a k 0 i + 2 * c_P / (weightedPullCount φ a k 0 - c_P) <
        |empiricalMeanEstimate P a r k 0 i - μ_k| := by
  have h1 : empiricalMeanEstimate P a r k 0 i = 0 := by
    simp [empiricalMeanEstimate_def]
  have h2 : ucbBonus α P C a k 0 i = 0 := by
    simp [ucbBonus_def]
  have h3 : weightedPullCount φ a k 0 = 0 := by
    simp [weightedPullCount_def]
  refine ⟨h1, h2, h3, ?_⟩
  rw [h1, h2, h3, zero_add, zero_sub, zero_sub, abs_neg, abs_of_pos hμ, div_neg,
    mul_div_cancel_right₀ 2 hc.ne']
  linarith

end Lemma3Refutation

/-! ### 4. Supporting Counterexamples to Broken Steps in Lemma 4 & Theorem 1 -/

section DownstreamStepCounterexamples

/-- **Counterexample to the optimal-arm pull-count dominance claim in the proof of Lemma 4
(`\label{lem:suboptimal_pulls_correct}`, `main.tex:639`)**:
On the strongly connected 3-agent complete digraph `K_3` on `Fin 3` with heterogeneous binary
arm-access matrix `C = [[1, 1], [0, 1], [0, 1]]` (`\mathcal{K}_0 = \{0, 1\}`,
`\mathcal{K}_1 = \mathcal{K}_2 = \{1\}`, satisfying Assumption 1 with `g^0 = 1, g^1 = 3`), arm
means `\mu^0 = 9/10 > 1/2 = \mu^1` (so agent 0's locally optimal arm is `k_0^\star = 0` and arm `1`
is suboptimal), and the feasible action profile where agent 0 pulls its locally optimal arm `0` at
**every** step while agents 1 and 2 must pull arm `1`, for every `t \ge 5` agent 0's global
pull-count estimates satisfy `\hat{\nu}_0^{k_0^\star}(t) = t + 2 < 2 (t - 1) = \hat{\nu}_0^1(t)`,
persistently refuting the claim `\hat{\nu}_i^{k_i^\star}(t) \ge \hat{\nu}_i^k(t)` (`main.tex:639`).
-/
theorem counterexample_lemma4_optimal_pull_dominance :
    let G : Digraph (Fin 3) := { Adj := fun u v ↦ u ≠ v }
    let P := outDegreeWeightMatrix G
    let C : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1], ![0, 1]]
    let μ : Fin 2 → ℝ := ![9 / 10, 1 / 2]
    let a : ℕ → Fin 3 → Fin 2 := fun _ i ↦ if i = 0 then 0 else 1
    G.IsStronglyConnected ∧
      IsBinaryAccessMatrix C ∧
      HasCollectiveArmAccess C ∧
      (∀ t i, a t i ∈ accessibleArms C i) ∧
      μ 0 = localOptimalMean C μ 0 ∧
      0 < suboptimalityGap C μ 0 1 ∧
      ∀ t ≥ 5,
        globalPullEstimate P a 0 t 0 = (t : ℝ) + 2 ∧
        globalPullEstimate P a 1 t 0 = 2 * ((t : ℝ) - 1) ∧
        globalPullEstimate P a 0 t 0 < globalPullEstimate P a 1 t 0 := by
  intro G P C μ a
  have hG : G.IsStronglyConnected := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; exact .refl
    · exact .single huv
  have hP_apply : ∀ j i : Fin 3, P j i = 1 / 3 := fun j i ↦ by
    have hd : strictOutDegree G i = 2 := by
      rw [strictOutDegree_eq_ncard]
      have hset : outNeighbors G i = (Finset.univ.erase i : Set (Fin 3)) := by
        ext j; simp [mem_outNeighbors_iff, G, ne_comm]
      rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ i)]
      simp
    have hmem : j ∈ closedOutNeighbors G i := by
      rw [mem_closedOutNeighbors_iff]
      by_cases hji : j = i
      · exact .inl hji
      · exact .inr ⟨Ne.symm hji, Ne.symm hji⟩
    classical
    change outDegreeWeightMatrix G j i = 1 / 3
    rw [outDegreeWeightMatrix_def]
    simp only [Matrix.of_apply, hmem, ↓reduceIte, hd]
    norm_num
  have haux : ∀ (t : ℕ) (i : Fin 3), auxWeight P t i = 1 := fun t ↦ by
    induction t with
    | zero => intro i; rfl
    | succ t ih =>
      intro i
      rw [auxWeight_succ]
      simp [mulVec, dotProduct, hP_apply, ih]
  have hbin : IsBinaryAccessMatrix C := fun i k ↦ by
    fin_cases i <;> fin_cases k <;> simp [C]
  have hcoll : HasCollectiveArmAccess C := fun k ↦ by
    rw [generationMass_def, Fin.sum_univ_three]
    fin_cases k <;> simp [C]
  have hfeas : ∀ t i, a t i ∈ accessibleArms C i := fun t i ↦ by
    rw [mem_accessibleArms_iff]
    fin_cases i <;> simp [a, C]
  have hopt0 : localOptimalMean C μ 0 = 9 / 10 := by
    have hmem0 : (0 : Fin 2) ∈ accessibleArms C 0 := by
      rw [mem_accessibleArms_iff]; simp [C]
    apply le_antisymm
    · rw [localOptimalMean_eq_sup' μ ⟨0, hmem0⟩]
      refine Finset.sup'_le _ _ fun k _ ↦ ?_
      fin_cases k <;> simp [μ] ; norm_num
    · have hle := le_localOptimalMean_of_mem_accessibleArms μ hmem0
      simpa [μ] using hle
  have hgap : 0 < suboptimalityGap C μ 0 1 := by
    rw [suboptimalityGap_def, hopt0]; simp [μ]; norm_num
  have hpull0 : ∀ t ≥ 1,
      pullEstimate P a 0 t 0 = ((t : ℝ) + 2) / 3 ∧
      pullEstimate P a 0 t 1 = ((t : ℝ) - 1) / 3 ∧
      pullEstimate P a 0 t 2 = ((t : ℝ) - 1) / 3 := by
    intro t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
    clear ht
    induction m with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · simp [pullEstimate_succ, pullEstimate_zero, pullIndicator_def, a]; norm_num
      · simp [pullEstimate_succ, pullEstimate_zero, pullIndicator_def, a]
      · simp [pullEstimate_succ, pullEstimate_zero, pullIndicator_def, a]
    | succ m ih =>
      rcases ih with ⟨ih0, ih1, ih2⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [pullEstimate_succ]
        simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_three, hP_apply, ih0, ih1, ih2,
          pullIndicator_def, a]
        push_cast; norm_num; ring
      · rw [pullEstimate_succ]
        simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_three, hP_apply, ih0, ih1, ih2,
          pullIndicator_def, a]
        push_cast; norm_num; ring
      · rw [pullEstimate_succ]
        simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_three, hP_apply, ih0, ih1, ih2,
          pullIndicator_def, a]
        push_cast; norm_num; ring
  have hpull1 : ∀ t ≥ 1,
      pullEstimate P a 1 t 0 = 2 * ((t : ℝ) - 1) / 3 ∧
      pullEstimate P a 1 t 1 = (2 * (t : ℝ) + 1) / 3 ∧
      pullEstimate P a 1 t 2 = (2 * (t : ℝ) + 1) / 3 := by
    intro t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
    clear ht
    induction m with
    | zero =>
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [pullEstimate_succ, pullEstimate_zero, pullIndicator_def, a] <;> norm_num
    | succ m ih =>
      rcases ih with ⟨ih0, ih1, ih2⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [pullEstimate_succ]
        simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_three, hP_apply, ih0, ih1, ih2,
          pullIndicator_def, a]
        push_cast; norm_num; ring
      · rw [pullEstimate_succ]
        simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_three, hP_apply, ih0, ih1, ih2,
          pullIndicator_def, a]
        push_cast; norm_num; ring
      · rw [pullEstimate_succ]
        simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_three, hP_apply, ih0, ih1, ih2,
          pullIndicator_def, a]
        push_cast; norm_num; ring
  refine ⟨hG, hbin, hcoll, hfeas, by rw [hopt0]; rfl, hgap, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := by omega
  have hν0 : globalPullEstimate P a 0 t 0 = (t : ℝ) + 2 := by
    rw [globalPullEstimate_def, (hpull0 t ht1).1, haux t 0]
    simp only [Fintype.card_fin, Nat.cast_ofNat, div_one]
    ring
  have hν1 : globalPullEstimate P a 1 t 0 = 2 * ((t : ℝ) - 1) := by
    rw [globalPullEstimate_def, (hpull1 t ht1).1, haux t 0]
    simp only [Fintype.card_fin, Nat.cast_ofNat, div_one]
    ring
  have ht_real : (5 : ℝ) ≤ t := by exact_mod_cast ht
  exact ⟨hν0, hν1, by linarith⟩

/-- **Counterexample to the unshifted `4 c_P / \Delta_i^k` consensus threshold in the proof of
Lemma 4 (`\label{lem:suboptimal_pulls_correct}`, `main.tex:641-649`)**:
For any `c_P > 0` and `\Delta > 0`, at `\hat{\nu} = 4 c_P / \Delta + c_P`, the consensus error
term `4 c_P / (\hat{\nu} - c_P)` equals `\Delta > \Delta / 2`; achieving
`4 c_P / (\hat{\nu} - c_P) \le \Delta / 2` with `\hat{\nu} > c_P` holds if and only if
`\hat{\nu} \ge 8 c_P / \Delta + c_P`. -/
theorem counterexample_lemma4_unshifted_threshold {c_P Δ : ℝ} (hc : 0 < c_P) (hΔ : 0 < Δ) :
    4 * c_P / ((4 * c_P / Δ + c_P) - c_P) = Δ ∧
      Δ / 2 < 4 * c_P / ((4 * c_P / Δ + c_P) - c_P) ∧
      (∀ ν > c_P, 4 * c_P / (ν - c_P) ≤ Δ / 2 ↔ 8 * c_P / Δ + c_P ≤ ν) := by
  have h1 : 4 * c_P / ((4 * c_P / Δ + c_P) - c_P) = Δ := by
    rw [add_sub_cancel_right]
    field_simp [hc.ne', hΔ.ne']
  refine ⟨h1, by rw [h1]; linarith, fun ν hν ↦ ?_⟩
  have hsub_pos : 0 < ν - c_P := sub_pos.mpr hν
  rw [div_le_iff₀ hsub_pos, ← div_le_iff₀' (by linarith : 0 < Δ / 2)]
  have hdiv : 4 * c_P / (Δ / 2) = 8 * c_P / Δ := by
    field_simp [hΔ.ne']
    ring
  rw [hdiv, le_sub_iff_add_le]

/-- **Counterexample to the tail-exponent reduction in the proof of Theorem 1
(`\label{thm:expected_regret}`, `main.tex:672, 688`)**:
For every `T \ge 2` and `\alpha \in \mathbb{R}`, multiplying `2 T^{1-\alpha}` by `T` yields
`2 T^{2-\alpha}`, which is strictly greater than `2 T^{1-\alpha}`. -/
theorem counterexample_theorem1_tail_exponent {T : ℕ} (hT : 2 ≤ T) (α : ℝ) :
    (T : ℝ) * (2 * (T : ℝ) ^ (1 - α)) = 2 * (T : ℝ) ^ (2 - α) ∧
      2 * (T : ℝ) ^ (1 - α) < (T : ℝ) * (2 * (T : ℝ) ^ (1 - α)) := by
  have hT_gt1 : (1 : ℝ) < T := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hT)
  have hT_pos : (0 : ℝ) < T := lt_trans zero_lt_one hT_gt1
  have hpow_pos : 0 < 2 * (T : ℝ) ^ (1 - α) :=
    mul_pos zero_lt_two (Real.rpow_pos_of_pos hT_pos _)
  refine ⟨?_, ?_⟩
  · calc (T : ℝ) * (2 * (T : ℝ) ^ (1 - α))
        = 2 * ((T : ℝ) ^ (1 : ℝ) * (T : ℝ) ^ (1 - α)) := by rw [Real.rpow_one]; ring
      _ = 2 * (T : ℝ) ^ (2 - α) := by
          rw [← Real.rpow_add hT_pos]
          congr 2
          ring
  · calc 2 * (T : ℝ) ^ (1 - α)
        = 1 * (2 * (T : ℝ) ^ (1 - α)) := (one_mul _).symm
      _ < (T : ℝ) * (2 * (T : ℝ) ^ (1 - α)) := mul_lt_mul_of_pos_right hT_gt1 hpow_pos

end DownstreamStepCounterexamples

end Papers.arxiv_2603_22881
