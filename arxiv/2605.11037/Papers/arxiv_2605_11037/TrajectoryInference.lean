module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Xing, Mengru Wu, Yi Zhang, Guanghui
   Zhang, Jun Gao, Weibing Zhao, Xuhui Zhang, Jinke Ren, Shuguang Cui, "Annotation-Free Indoor
   Radio Mapping via Physics-Informed Trajectory Inference", arXiv:2605.11037 (v1),
   https://arxiv.org/abs/2605.11037. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11037.ParameterEstimation
public import PaperLib.Statistics.Nonparametric.Regression

/-!
# Viterbi Trajectory Decoding, Kernel Radio Map Construction, and Evaluation Metrics

This module formalizes Sections III-D.3, III-E, and IV-B of `arXiv:2605.11037v1`:
- **Section III-D.3 (Trajectory Optimization)**: the candidate-pruned walkable-graph Viterbi
  dynamic programming recursion (`viterbiValueWithBot`, Equation (18)) with `-∞` (`⊥ : WithBot ℝ`)
  guards for candidate pruning and infeasible edges, its equivalence with
  `regularizedObjectiveWithBot` (Equation (12)), Bellman upper-bound and backtracking
  achievability theorems, and specialization to the nonempty real-valued recursion `viterbiValue`.
- **Section III-E (Radio Map Construction)**: the Gaussian spatial smoothing kernel `ω_t(p)`, exact
  bridges to `PaperLib`'s `ProbabilityTheory.nadarayaWatsonDenom` and
  `ProbabilityTheory.nadarayaWatsonEstimator`, the Nadaraya-Watson kernel estimators for the RSS
  map `r̂_q(p)`, PADP map `P̂_q(p)`, and phase-aligned local channel map `Ĥ_q(p)`, the predicted
  beam-codebook gain map `ê_{q,b}(p)` (Equation (19)), and optimal beam selection `b̂_q^*(p)`.
- **Section IV-B (Evaluation Metrics)**: the average localization error `E_loc`, relative beam
  estimation error `E_Beam`, Frobenius-norm channel reconstruction error `E_RMSE`, PADP-domain
  channel-distance deviation `E_CD`, and the Lipschitz bound `E_CD ≤ C · E_RMSE`.

## Main declarations

- `Papers.«arxiv-2605.11037».viterbiTransitionScore` / `feasiblePredecessors` /
  `IsCandidateFeasiblePrefix`: pairwise Viterbi transition score, candidate-pruned feasible
  predecessor finsets `C_t ∩ {x' | (x', x) ∈ ℰ}`, and prefix trajectory feasibility.
- `Papers.«arxiv-2605.11037».viterbiValueWithBot` / `prefixTrajectoryScoreWithBot`: candidate-pruned
  `WithBot ℝ` Viterbi recursion (`eq:viterbi_recursion_revised`) and guarded prefix score, with
  `prefixTrajectoryScoreWithBot_eq_regularizedObjectiveWithBot`,
  `prefixTrajectoryScoreWithBot_le_viterbiValueWithBot`, and
  `exists_trajectory_eq_viterbiValueWithBot`.
- `Papers.«arxiv-2605.11037».viterbiValue` / `viterbiValueWithBot_eq_coe_viterbiValue`:
  real-valued Viterbi recursion specialization for universally nonempty predecessor finsets.
- `Papers.«arxiv-2605.11037».spatialKernelWeight` / `spatialKernelDenom` / `estimatedRSSMap` /
  `estimatedPADPMap` / `estimatedChannelMap`: kernel radio maps bridged to
  `ProbabilityTheory.nadarayaWatsonEstimator`.
- `Papers.«arxiv-2605.11037».predictedBeamGain` / `bestBeamIndex`: beam-gain map
  (`eq:beam_gain_map`) and optimal beam index `b̂_q^*(p)`.
- `Papers.«arxiv-2605.11037».localizationError` / `relativeBeamError` /
  `channelReconstructionError` / `padpChannelDistanceDeviation`: evaluation metrics from
  Section IV-B and `padpChannelDistanceDeviation_le_channelReconstructionError`.

## Source correspondence

- Section III-D.3 (`main.tex:687-709`):
  - Equation (18) (`eq:viterbi_recursion_revised`, lines 689-708) -> `viterbiTransitionScore`,
    `feasiblePredecessors`, `IsCandidateFeasiblePrefix`, `viterbiValueWithBot`,
    `prefixTrajectoryScore`, `prefixTrajectoryScoreWithBot`,
    `prefixTrajectoryScore_eq_regularizedObjective`,
    `prefixTrajectoryScoreWithBot_eq_regularizedObjectiveWithBot`,
    `prefixTrajectoryScoreWithBot_le_viterbiValueWithBot`,
    `exists_trajectory_eq_viterbiValueWithBot`, `viterbiValue`,
    `viterbiValueWithBot_eq_coe_viterbiValue`, `prefixTrajectoryScore_le_viterbiValue`,
    `exists_feasible_trajectory_eq_viterbiValue`.
- Section III-E (`main.tex:710-729`):
  - Kernel radio maps (lines 714-716) -> `gaussianSpatialKernel`, `spatialKernelWeight`,
    `spatialKernelDenom`, `spatialKernelDenom_zero_eq_nadarayaWatsonDenom`, `estimatedRSSMap`,
    `estimatedRSSMap_zero_eq_nadarayaWatsonEstimator`, `estimatedPADPMap`, `estimatedChannelMap`.
  - Equation (19) (`eq:beam_gain_map`, lines 718-728) -> `predictedBeamGain`,
    `predictedBeamGain_eq_sampleSpatialCovariance_quadForm`, `bestBeamIndex`,
    `predictedBeamGain_le_bestBeamIndex`.
- Section IV-B (`subsec:methods`, `main.tex:751-755`):
  - Evaluation metrics (line 754) -> `localizationError`, `relativeBeamError`,
    `channelReconstructionError`, `padpChannelDistanceDeviation`,
    `padpChannelDistanceDeviation_le_channelReconstructionError`.
-/

public section

namespace Papers.arxiv_2605_11037

open Complex Matrix
open scoped Real InnerProductSpace ComplexOrder Matrix Matrix.Norms.Frobenius

/-! ### Section III-D.3: Candidate-Pruned Viterbi DP and Bellman Optimality -/

/-- First-order pairwise transition score
`log ℙ(x | x') - η ∑_{q=1}^Q ψ_{t,q}(x', x)` between predecessor node `i` (`x'`) and current node
`j` (`x`) in the Viterbi recursion of Equation (18) (`eq:viterbi_recursion_revised`,
`main.tex:691-705`). -/
@[expose] noncomputable def viterbiTransitionScore {N Q : ℕ}
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2)))
    (Dm σm η : ℝ) (σ0Sq : Fin Q → ℝ)
    (Θ : PropagationParams Q) (gt : Fin Q → ℝ)
    (i j : Fin N) : ℝ :=
  Real.log (transitionProb p walkableRegion Dm σm i j) -
    η * ∑ q : Fin Q,
      padpPairwiseEnergy (gt q) (Θ.γ1 q) (Θ.γ2 q) (σ0Sq q) (p i) (p j)

lemma viterbiTransitionScore_def {N Q : ℕ}
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2)))
    (Dm σm η : ℝ) (σ0Sq : Fin Q → ℝ)
    (Θ : PropagationParams Q) (gt : Fin Q → ℝ)
    (i j : Fin N) :
    viterbiTransitionScore p walkableRegion Dm σm η σ0Sq Θ gt i j =
      Real.log (transitionProb p walkableRegion Dm σm i j) -
        η * ∑ q : Fin Q,
          padpPairwiseEnergy (gt q) (Θ.γ1 q) (Θ.γ2 q) (σ0Sq q) (p i) (p j) :=
  rfl

/-- Candidate-pruned feasible predecessors `{i ∈ C_t | (p_i, p_j) ∈ ℰ}` of node `j` at transition
step `t → t + 1` (`main.tex:695, 708`). -/
@[expose] noncomputable def feasiblePredecessors {N : ℕ}
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2)))
    (Dm : ℝ) (C : ℕ → Finset (Fin N)) (t : ℕ) (j : Fin N) : Finset (Fin N) :=
  by
    classical
    exact (C t).filter fun i ↦ IsFeasibleEdge p walkableRegion Dm i j

lemma mem_feasiblePredecessors_iff {N : ℕ}
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2)))
    (Dm : ℝ) (C : ℕ → Finset (Fin N)) (t : ℕ) (i j : Fin N) :
    i ∈ feasiblePredecessors p walkableRegion Dm C t j ↔
      i ∈ C t ∧ IsFeasibleEdge p walkableRegion Dm i j := by
  classical
  simp [feasiblePredecessors]

/-- Feasibility predicate for a trajectory prefix `x : ℕ → Fin N` over steps `0, ..., K` with
respect to both the time-indexed candidate sets `C_t ⊆ 𝒱` (`main.tex:708`) and the walkable-graph
edges `ℰ`. -/
@[expose] def IsCandidateFeasiblePrefix {N : ℕ}
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2)))
    (Dm : ℝ) (C : ℕ → Finset (Fin N)) (K : ℕ) (x : ℕ → Fin N) : Prop :=
  (∀ t ≤ K, x t ∈ C t) ∧ ∀ t < K, IsFeasibleEdge p walkableRegion Dm (x t) (x (t + 1))

lemma isCandidateFeasiblePrefix_iff {N : ℕ}
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2)))
    (Dm : ℝ) (C : ℕ → Finset (Fin N)) (K : ℕ) (x : ℕ → Fin N) :
    IsCandidateFeasiblePrefix p walkableRegion Dm C K x ↔
      (∀ t ≤ K, x t ∈ C t) ∧ ∀ t < K, IsFeasibleEdge p walkableRegion Dm (x t) (x (t + 1)) :=
  Iff.rfl

/-- When the candidate sets cover all vertices (`C_t = Finset.univ`), candidate-pruned prefix
feasibility on `m` steps coincides with `IsFeasibleTrajectory`. -/
theorem isCandidateFeasiblePrefix_univ_iff {N m : ℕ}
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2)))
    (Dm : ℝ) (x : Fin (m + 1) → Fin N) (fallback : Fin N) :
    IsCandidateFeasiblePrefix p walkableRegion Dm (fun _ ↦ Finset.univ) m
        (fun t ↦ if h : t < m + 1 then x ⟨t, h⟩ else fallback) ↔
      IsFeasibleTrajectory p walkableRegion Dm x := by
  rw [isCandidateFeasiblePrefix_iff, isFeasibleTrajectory_iff]
  constructor
  · rintro ⟨_, hfeas⟩ t
    have ht1 : (t : ℕ) < m + 1 := Nat.lt_succ_of_lt t.isLt
    have ht2 : (t : ℕ) + 1 < m + 1 := Nat.succ_lt_succ t.isLt
    have hstep := hfeas t.1 t.isLt
    simp only [ht1, ht2, ↓reduceDIte] at hstep
    exact hstep
  · intro hfeas
    refine ⟨fun _ _ ↦ Finset.mem_univ _, fun t ht ↦ ?_⟩
    have ht1 : t < m + 1 := Nat.lt_succ_of_lt ht
    have ht2 : t + 1 < m + 1 := Nat.succ_lt_succ ht
    simp only [ht1, ht2, ↓reduceDIte]
    exact hfeas ⟨t, ht⟩

/-- Candidate-pruned `WithBot ℝ` Viterbi DP value `Ω_t(j)` (Equation (18),
`eq:viterbi_recursion_revised`, `main.tex:689-708`), returning `⊥` (`-∞`) whenever `j ∉ C_t` or no
feasible candidate-pruned path reaches `(t, j)`. -/
@[expose] noncomputable def viterbiValueWithBot {N : ℕ}
    (ℓ : ℕ → Fin N → ℝ) (step : ℕ → Fin N → Fin N → ℝ)
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2)))
    (Dm : ℝ) (C : ℕ → Finset (Fin N)) : ℕ → Fin N → WithBot ℝ
  | 0, j => by
      classical
      exact if j ∈ C 0 then (ℓ 0 j : ℝ) else ⊥
  | t + 1, j => by
      classical
      exact if j ∈ C (t + 1) then
        (ℓ (t + 1) j : WithBot ℝ) +
          (feasiblePredecessors p walkableRegion Dm C t j).sup fun i ↦
            viterbiValueWithBot ℓ step p walkableRegion Dm C t i + (step t i j : ℝ)
      else ⊥

@[simp]
theorem viterbiValueWithBot_zero {N : ℕ}
    (ℓ : ℕ → Fin N → ℝ) (step : ℕ → Fin N → Fin N → ℝ)
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2)))
    (Dm : ℝ) (C : ℕ → Finset (Fin N)) (j : Fin N) :
    viterbiValueWithBot ℓ step p walkableRegion Dm C 0 j =
      by
        classical
        exact if j ∈ C 0 then (ℓ 0 j : ℝ) else ⊥ :=
  rfl

theorem viterbiValueWithBot_succ {N : ℕ}
    (ℓ : ℕ → Fin N → ℝ) (step : ℕ → Fin N → Fin N → ℝ)
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2)))
    (Dm : ℝ) (C : ℕ → Finset (Fin N)) (t : ℕ) (j : Fin N) :
    viterbiValueWithBot ℓ step p walkableRegion Dm C (t + 1) j =
      by
        classical
        exact if j ∈ C (t + 1) then
          (ℓ (t + 1) j : WithBot ℝ) +
            (feasiblePredecessors p walkableRegion Dm C t j).sup fun i ↦
              viterbiValueWithBot ℓ step p walkableRegion Dm C t i + (step t i j : ℝ)
        else ⊥ :=
  rfl

/-- Accumulated regularized score of a trajectory `x : ℕ → Fin N` over steps `0, ..., K`, summing
the unary emission scores `ℓ_t(x_t)` and pairwise transition scores `step_t(x_t, x_{t+1})`. -/
@[expose] def prefixTrajectoryScore {N : ℕ}
    (ℓ : ℕ → Fin N → ℝ) (step : ℕ → Fin N → Fin N → ℝ) :
    ℕ → (ℕ → Fin N) → ℝ
  | 0, x => ℓ 0 (x 0)
  | t + 1, x =>
      prefixTrajectoryScore ℓ step t x + step t (x t) (x (t + 1)) + ℓ (t + 1) (x (t + 1))

@[simp]
lemma prefixTrajectoryScore_zero {N : ℕ}
    (ℓ : ℕ → Fin N → ℝ) (step : ℕ → Fin N → Fin N → ℝ) (x : ℕ → Fin N) :
    prefixTrajectoryScore ℓ step 0 x = ℓ 0 (x 0) :=
  rfl

lemma prefixTrajectoryScore_succ {N : ℕ}
    (ℓ : ℕ → Fin N → ℝ) (step : ℕ → Fin N → Fin N → ℝ) (t : ℕ) (x : ℕ → Fin N) :
    prefixTrajectoryScore ℓ step (t + 1) x =
      prefixTrajectoryScore ℓ step t x + step t (x t) (x (t + 1)) + ℓ (t + 1) (x (t + 1)) :=
  rfl

/-- Feasibility-guarded `WithBot ℝ` prefix score returning `⊥` whenever `x` violates candidate
membership `x_t ∈ C_t` or edge feasibility `(x_t, x_{t+1}) ∈ ℰ`. -/
@[expose] noncomputable def prefixTrajectoryScoreWithBot {N : ℕ}
    (ℓ : ℕ → Fin N → ℝ) (step : ℕ → Fin N → Fin N → ℝ)
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2)))
    (Dm : ℝ) (C : ℕ → Finset (Fin N)) (K : ℕ) (x : ℕ → Fin N) : WithBot ℝ :=
  by
    classical
    exact if IsCandidateFeasiblePrefix p walkableRegion Dm C K x then
      (prefixTrajectoryScore ℓ step K x : ℝ)
    else ⊥

lemma prefixTrajectoryScoreWithBot_def {N : ℕ}
    (ℓ : ℕ → Fin N → ℝ) (step : ℕ → Fin N → Fin N → ℝ)
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2)))
    (Dm : ℝ) (C : ℕ → Finset (Fin N)) (K : ℕ) (x : ℕ → Fin N) :
    prefixTrajectoryScoreWithBot ℓ step p walkableRegion Dm C K x =
      (by
        classical
        exact if IsCandidateFeasiblePrefix p walkableRegion Dm C K x then
          (prefixTrajectoryScore ℓ step K x : ℝ)
        else ⊥) :=
  rfl

theorem prefixTrajectoryScoreWithBot_of_feasible {N : ℕ}
    (ℓ : ℕ → Fin N → ℝ) (step : ℕ → Fin N → Fin N → ℝ)
    {p : Fin N → EuclideanSpace ℝ (Fin 2)}
    {walkableRegion : Set (EuclideanSpace ℝ (Fin 2))}
    {Dm : ℝ} {C : ℕ → Finset (Fin N)} {K : ℕ} {x : ℕ → Fin N}
    (hx : IsCandidateFeasiblePrefix p walkableRegion Dm C K x) :
    prefixTrajectoryScoreWithBot ℓ step p walkableRegion Dm C K x =
      (prefixTrajectoryScore ℓ step K x : ℝ) := by
  classical
  rw [prefixTrajectoryScoreWithBot_def]
  simp only [hx, ↓reduceIte]

theorem prefixTrajectoryScoreWithBot_of_not_feasible {N : ℕ}
    (ℓ : ℕ → Fin N → ℝ) (step : ℕ → Fin N → Fin N → ℝ)
    {p : Fin N → EuclideanSpace ℝ (Fin 2)}
    {walkableRegion : Set (EuclideanSpace ℝ (Fin 2))}
    {Dm : ℝ} {C : ℕ → Finset (Fin N)} {K : ℕ} {x : ℕ → Fin N}
    (hx : ¬ IsCandidateFeasiblePrefix p walkableRegion Dm C K x) :
    prefixTrajectoryScoreWithBot ℓ step p walkableRegion Dm C K x = ⊥ := by
  classical
  rw [prefixTrajectoryScoreWithBot_def]
  simp only [hx, ↓reduceIte]

/-- The accumulated score `prefixTrajectoryScore` over `m` transitions (`T = m + 1` time steps)
coincides with the spatially regularized Bayesian objective `regularizedObjective` from
Equation (12) (`eq:P0_revised`, `main.tex:551-571`). -/
theorem prefixTrajectoryScore_eq_regularizedObjective {N Q : ℕ} :
    ∀ (m : ℕ)
      (p : Fin N → EuclideanSpace ℝ (Fin 2))
      (o : Fin Q → EuclideanSpace ℝ (Fin 2))
      (walkableRegion : Set (EuclideanSpace ℝ (Fin 2)))
      (Dm σm d0 η : ℝ) (σ0Sq : Fin Q → ℝ)
      (Θ : PropagationParams Q)
      (r : Fin (m + 1) → Fin Q → ℝ)
      (θhat : Fin (m + 1) → Fin Q → ℝ)
      (g : Fin m → Fin Q → ℝ)
      (x : Fin (m + 1) → Fin N),
      let ℓ : ℕ → Fin N → ℝ := fun t j ↦
        if h : t < m + 1 then emissionScore o d0 Θ (r ⟨t, h⟩) (θhat ⟨t, h⟩) (p j) else 0
      let step : ℕ → Fin N → Fin N → ℝ := fun t i j ↦
        if h : t < m then
          viterbiTransitionScore p walkableRegion Dm σm η σ0Sq Θ (g ⟨t, h⟩) i j
        else 0
      let xNat : ℕ → Fin N := fun t ↦ if h : t < m + 1 then x ⟨t, h⟩ else x 0
      prefixTrajectoryScore ℓ step m xNat =
        regularizedObjective p o walkableRegion Dm σm d0 η σ0Sq Θ r θhat g x := by
  intro m
  induction m with
  | zero =>
    intro p o walkableRegion Dm σm d0 η σ0Sq Θ r θhat g x
    simp [prefixTrajectoryScore_zero, regularizedObjective_def]
  | succ m ih =>
    intro p o walkableRegion Dm σm d0 η σ0Sq Θ r θhat g x ℓ step xNat
    have hprev := ih p o walkableRegion Dm σm d0 η σ0Sq Θ
      (fun t ↦ r t.castSucc) (fun t ↦ θhat t.castSucc) (fun t ↦ g t.castSucc)
      (fun t ↦ x t.castSucc)
    have hprefix_agree :
        ∀ k ≤ m,
          prefixTrajectoryScore ℓ step k xNat =
            prefixTrajectoryScore
              (fun t j ↦ if h : t < m + 1 then
                emissionScore o d0 Θ (r (Fin.castSucc ⟨t, h⟩))
                  (θhat (Fin.castSucc ⟨t, h⟩)) (p j) else 0)
              (fun t i j ↦ if h : t < m then
                viterbiTransitionScore p walkableRegion Dm σm η σ0Sq Θ
                  (g (Fin.castSucc ⟨t, h⟩)) i j else 0)
              k
              (fun t ↦ if h : t < m + 1 then x (Fin.castSucc ⟨t, h⟩) else x (Fin.castSucc 0)) := by
      intro k hk
      induction k with
      | zero =>
        have h0 : 0 < m + 1 := Nat.succ_pos m
        have h0' : 0 < m + 1 + 1 := Nat.succ_pos (m + 1)
        simp only [prefixTrajectoryScore_zero, ℓ, xNat, h0, h0', ↓reduceDIte]
        rfl
      | succ k ihk =>
        have hk_le : k ≤ m := Nat.le_of_succ_le hk
        have hk_lt : k < m := Nat.lt_of_succ_le hk
        have hk1 : k < m + 1 := Nat.lt_succ_of_le hk_le
        have hk2 : k < m + 1 + 1 := Nat.lt_succ_of_lt hk1
        have hks1 : k + 1 < m + 1 := Nat.succ_lt_succ hk_lt
        have hks2 : k + 1 < m + 1 + 1 := Nat.lt_succ_of_lt hks1
        simp only [prefixTrajectoryScore_succ, ihk hk_le, ℓ, step, xNat,
          hk_lt, hk1, hk2, hks1, hks2, ↓reduceDIte]
        rfl
    change prefixTrajectoryScore ℓ step m xNat + step m (xNat m) (xNat (m + 1)) +
        ℓ (m + 1) (xNat (m + 1)) =
      regularizedObjective p o walkableRegion Dm σm d0 η σ0Sq Θ r θhat g x
    rw [hprefix_agree m le_rfl, hprev]
    have hm1 : m < m + 1 := Nat.lt_succ_self m
    have hm2 : m < m + 1 + 1 := Nat.lt_succ_of_lt hm1
    have hms2 : m + 1 < m + 1 + 1 := Nat.lt_succ_self (m + 1)
    simp only [ℓ, step, xNat, hm1, hm2, hms2, ↓reduceDIte, viterbiTransitionScore_def,
      regularizedObjective_def, Fin.sum_univ_castSucc]
    have hcast_m : (⟨m, hm2⟩ : Fin (m + 1 + 1)) = (Fin.last m).castSucc := rfl
    have hlast : (⟨m + 1, hms2⟩ : Fin (m + 1 + 1)) = Fin.last (m + 1) := rfl
    have hsucc : (Fin.last m).succ = Fin.last (m + 1) := rfl
    have hglast : (⟨m, hm1⟩ : Fin (m + 1)) = Fin.last m := rfl
    have hcomm : ∀ i : Fin m, i.succ.castSucc = i.castSucc.succ := fun _ ↦ rfl
    rw [hcast_m, hlast, hglast, hsucc]
    simp only [hcomm]
    ring

/-- With full vertex candidates `C_t = Finset.univ`, the `WithBot ℝ` prefix score coincides with
`regularizedObjectiveWithBot` from Equation (12). -/
theorem prefixTrajectoryScoreWithBot_eq_regularizedObjectiveWithBot {N Q : ℕ} (m : ℕ)
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (o : Fin Q → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2)))
    (Dm σm d0 η : ℝ) (σ0Sq : Fin Q → ℝ)
    (Θ : PropagationParams Q)
    (r : Fin (m + 1) → Fin Q → ℝ)
    (θhat : Fin (m + 1) → Fin Q → ℝ)
    (g : Fin m → Fin Q → ℝ)
    (x : Fin (m + 1) → Fin N) :
    let ℓ : ℕ → Fin N → ℝ := fun t j ↦
      if h : t < m + 1 then emissionScore o d0 Θ (r ⟨t, h⟩) (θhat ⟨t, h⟩) (p j) else 0
    let step : ℕ → Fin N → Fin N → ℝ := fun t i j ↦
      if h : t < m then
        viterbiTransitionScore p walkableRegion Dm σm η σ0Sq Θ (g ⟨t, h⟩) i j
      else 0
    let xNat : ℕ → Fin N := fun t ↦ if h : t < m + 1 then x ⟨t, h⟩ else x 0
    prefixTrajectoryScoreWithBot ℓ step p walkableRegion Dm (fun _ ↦ Finset.univ) m xNat =
      regularizedObjectiveWithBot p o walkableRegion Dm σm d0 η σ0Sq Θ r θhat g x := by
  classical
  dsimp only
  have hiff := isCandidateFeasiblePrefix_univ_iff p walkableRegion Dm x (x 0)
  by_cases hx : IsFeasibleTrajectory p walkableRegion Dm x
  · rw [prefixTrajectoryScoreWithBot_of_feasible _ _ (hiff.mpr hx),
      regularizedObjectiveWithBot_of_feasible o σm d0 η σ0Sq Θ r θhat g hx,
      prefixTrajectoryScore_eq_regularizedObjective]
  · rw [prefixTrajectoryScoreWithBot_of_not_feasible _ _ (mt hiff.mp hx),
      regularizedObjectiveWithBot_of_not_feasible o σm d0 η σ0Sq Θ r θhat g hx]

/-- **Bellman Upper Bound for the Candidate-Pruned Viterbi Recursion**
(`eq:viterbi_recursion_revised`, `main.tex:689-708`):
For every horizon `K` and every trajectory `x : ℕ → Fin N`, its feasibility-guarded score
`prefixTrajectoryScoreWithBot` is bounded above in `WithBot ℝ` by `viterbiValueWithBot K (x K)`
(returning `⊥` whenever `x` violates candidate pruning `x_t ∈ C_t` or edge feasibility `ℰ`). -/
theorem prefixTrajectoryScoreWithBot_le_viterbiValueWithBot {N : ℕ}
    (ℓ : ℕ → Fin N → ℝ) (step : ℕ → Fin N → Fin N → ℝ)
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2)))
    (Dm : ℝ) (C : ℕ → Finset (Fin N)) :
    ∀ (K : ℕ) (x : ℕ → Fin N),
      prefixTrajectoryScoreWithBot ℓ step p walkableRegion Dm C K x ≤
        viterbiValueWithBot ℓ step p walkableRegion Dm C K (x K) := by
  intro K
  induction K with
  | zero =>
    intro x
    by_cases hfeas : IsCandidateFeasiblePrefix p walkableRegion Dm C 0 x
    · have hx0 : x 0 ∈ C 0 := hfeas.1 0 le_rfl
      rw [prefixTrajectoryScoreWithBot_of_feasible _ _ hfeas, viterbiValueWithBot_zero]
      classical
      simp [hx0, prefixTrajectoryScore_zero]
    · rw [prefixTrajectoryScoreWithBot_of_not_feasible _ _ hfeas]
      exact bot_le
  | succ K ih =>
    intro x
    by_cases hfeas : IsCandidateFeasiblePrefix p walkableRegion Dm C (K + 1) x
    · have hxK1 : x (K + 1) ∈ C (K + 1) := hfeas.1 (K + 1) le_rfl
      have hfeasPrev : IsCandidateFeasiblePrefix p walkableRegion Dm C K x :=
        ⟨fun t ht ↦ hfeas.1 t (Nat.le_succ_of_le ht),
          fun t ht ↦ hfeas.2 t (Nat.lt_succ_of_lt ht)⟩
      have hprev := ih x
      rw [prefixTrajectoryScoreWithBot_of_feasible _ _ hfeasPrev] at hprev
      have hxPred : x K ∈ feasiblePredecessors p walkableRegion Dm C K (x (K + 1)) :=
        (mem_feasiblePredecessors_iff p walkableRegion Dm C K (x K) (x (K + 1))).mpr
          ⟨hfeas.1 K (Nat.le_succ K), hfeas.2 K (Nat.lt_succ_self K)⟩
      have hsup :
          viterbiValueWithBot ℓ step p walkableRegion Dm C K (x K) +
              (step K (x K) (x (K + 1)) : WithBot ℝ) ≤
            (feasiblePredecessors p walkableRegion Dm C K (x (K + 1))).sup fun i ↦
              viterbiValueWithBot ℓ step p walkableRegion Dm C K i +
                (step K i (x (K + 1)) : WithBot ℝ) :=
        Finset.le_sup (f := fun i ↦
          viterbiValueWithBot ℓ step p walkableRegion Dm C K i +
            (step K i (x (K + 1)) : WithBot ℝ)) hxPred
      have hcomb :
          (prefixTrajectoryScore ℓ step K x : WithBot ℝ) +
              (step K (x K) (x (K + 1)) : WithBot ℝ) ≤
            (feasiblePredecessors p walkableRegion Dm C K (x (K + 1))).sup fun i ↦
              viterbiValueWithBot ℓ step p walkableRegion Dm C K i +
                (step K i (x (K + 1)) : WithBot ℝ) :=
        (add_le_add hprev le_rfl).trans hsup
      rw [prefixTrajectoryScoreWithBot_of_feasible _ _ hfeas, viterbiValueWithBot_succ]
      classical
      simp only [hxK1, ↓reduceIte, prefixTrajectoryScore_succ]
      have hreord :
          ((prefixTrajectoryScore ℓ step K x + step K (x K) (x (K + 1)) +
              ℓ (K + 1) (x (K + 1)) : ℝ) : WithBot ℝ) =
            (ℓ (K + 1) (x (K + 1)) : WithBot ℝ) +
              ((prefixTrajectoryScore ℓ step K x : WithBot ℝ) +
                (step K (x K) (x (K + 1)) : WithBot ℝ)) := by
        rw [show prefixTrajectoryScore ℓ step K x + step K (x K) (x (K + 1)) +
            ℓ (K + 1) (x (K + 1)) =
            ℓ (K + 1) (x (K + 1)) + (prefixTrajectoryScore ℓ step K x +
              step K (x K) (x (K + 1))) by ring, WithBot.coe_add, WithBot.coe_add]
      rw [hreord]
      exact add_le_add le_rfl hcomb
    · rw [prefixTrajectoryScoreWithBot_of_not_feasible _ _ hfeas]
      exact bot_le

/-- **Bellman Achievability / Backtracking Theorem for Candidate-Pruned Viterbi DP
(`eq:viterbi_recursion_revised`, `main.tex:689-708`)**:
Whenever the Viterbi value `viterbiValueWithBot K j` is finite (`≠ ⊥`), standard backtracking
recovers a candidate-feasible walkable trajectory `x : ℕ → Fin N` ending at `x K = j` whose
guarded accumulated score attains `viterbiValueWithBot K j`. -/
theorem exists_trajectory_eq_viterbiValueWithBot {N : ℕ}
    (ℓ : ℕ → Fin N → ℝ) (step : ℕ → Fin N → Fin N → ℝ)
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2)))
    (Dm : ℝ) (C : ℕ → Finset (Fin N)) :
    ∀ (K : ℕ) (j : Fin N),
      viterbiValueWithBot ℓ step p walkableRegion Dm C K j ≠ ⊥ →
      ∃ x : ℕ → Fin N,
        x K = j ∧
        IsCandidateFeasiblePrefix p walkableRegion Dm C K x ∧
        prefixTrajectoryScoreWithBot ℓ step p walkableRegion Dm C K x =
          viterbiValueWithBot ℓ step p walkableRegion Dm C K j := by
  intro K
  induction K with
  | zero =>
    intro j hne
    rw [viterbiValueWithBot_zero] at hne ⊢
    classical
    have hj : j ∈ C 0 := by
      by_contra hnot
      simp [hnot] at hne
    have hfeas : IsCandidateFeasiblePrefix p walkableRegion Dm C 0 (fun _ ↦ j) :=
      ⟨fun t ht ↦ by rw [Nat.le_zero.mp ht]; exact hj,
        fun _ ht ↦ (Nat.not_lt_zero _ ht).elim⟩
    refine ⟨fun _ ↦ j, rfl, hfeas, ?_⟩
    rw [prefixTrajectoryScoreWithBot_of_feasible _ _ hfeas]
    simp [hj, prefixTrajectoryScore_zero]
  | succ K ih =>
    intro j hne
    rw [viterbiValueWithBot_succ] at hne ⊢
    classical
    have hj : j ∈ C (K + 1) := by
      by_contra hnot
      simp [hnot] at hne
    simp only [hj, ↓reduceIte] at hne ⊢
    let S := feasiblePredecessors p walkableRegion Dm C K j
    let f : Fin N → WithBot ℝ := fun i ↦
      viterbiValueWithBot ℓ step p walkableRegion Dm C K i + (step K i j : WithBot ℝ)
    have hS_sup_ne : S.sup f ≠ ⊥ := fun hbot ↦ by
      apply hne
      simp [S, f, hbot]
    have hS_ne : S.Nonempty := by
      by_contra hEmpty
      rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty, Finset.sup_empty] at hS_sup_ne
      exact hS_sup_ne rfl
    obtain ⟨iStar, hiStar_mem, hiStar_eq⟩ := S.exists_mem_eq_sup hS_ne f
    have hiStar_f_ne : f iStar ≠ ⊥ := by
      rw [← hiStar_eq]
      exact hS_sup_ne
    have hiStar_ne : viterbiValueWithBot ℓ step p walkableRegion Dm C K iStar ≠ ⊥ := fun hbot ↦ by
      apply hiStar_f_ne
      simp [f, hbot]
    obtain ⟨xPrev, hxPrev_end, hxPrev_feas, hxPrev_val⟩ := ih iStar hiStar_ne
    rw [prefixTrajectoryScoreWithBot_of_feasible _ _ hxPrev_feas] at hxPrev_val
    let x : ℕ → Fin N := fun t ↦ if t = K + 1 then j else xPrev t
    have hx_agree :
        prefixTrajectoryScore ℓ step K x = prefixTrajectoryScore ℓ step K xPrev := by
      have haux : ∀ m ≤ K,
          prefixTrajectoryScore ℓ step m x = prefixTrajectoryScore ℓ step m xPrev := by
        intro m hm
        induction m with
        | zero =>
          simp [prefixTrajectoryScore_zero, x]
        | succ m ihm =>
          have hm_le : m ≤ K := Nat.le_of_succ_le hm
          have hm_ne : m ≠ K + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hm_le)
          have hm_ne_K : m ≠ K := Nat.ne_of_lt hm
          simp [prefixTrajectoryScore_succ, ihm hm_le, x, hm_ne, hm_ne_K]
      exact haux K le_rfl
    have hiStar_spec :=
      (mem_feasiblePredecessors_iff p walkableRegion Dm C K iStar j).mp hiStar_mem
    have hfeas : IsCandidateFeasiblePrefix p walkableRegion Dm C (K + 1) x := by
      refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · rcases Nat.eq_or_lt_of_le ht with rfl | hlt
        · simp [x, hj]
        · have ht_ne : t ≠ K + 1 := Nat.ne_of_lt hlt
          simp only [x, ht_ne, ↓reduceIte]
          exact hxPrev_feas.1 t (Nat.lt_succ_iff.mp hlt)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq
        · have ht_ne : t ≠ K + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt hlt)
          have ht_ne_K : t ≠ K := Nat.ne_of_lt hlt
          simp only [x, ht_ne, Nat.add_right_cancel_iff, ht_ne_K, ↓reduceIte]
          exact hxPrev_feas.2 t hlt
        · subst heq
          have ht_ne : t ≠ t + 1 := Nat.ne_of_lt (Nat.lt_succ_self t)
          simp only [x, ht_ne, ↓reduceIte, hxPrev_end]
          exact hiStar_spec.2
    refine ⟨x, by simp [x], hfeas, ?_⟩
    rw [prefixTrajectoryScoreWithBot_of_feasible _ _ hfeas]
    have hK_ne : K ≠ K + 1 := Nat.ne_of_lt (Nat.lt_succ_self K)
    have hscore :
        prefixTrajectoryScore ℓ step (K + 1) x =
          ℓ (K + 1) j + (prefixTrajectoryScore ℓ step K xPrev + step K iStar j) := by
      simp only [prefixTrajectoryScore_succ, hx_agree, x, hK_ne, ↓reduceIte, hxPrev_end]
      ring
    rw [hscore, WithBot.coe_add, WithBot.coe_add, hxPrev_val]
    exact congrArg ((ℓ (K + 1) j : WithBot ℝ) + ·) hiStar_eq.symm

/-- Real-valued Viterbi maximum accumulated score `Ω_t(x)` (Equation (18),
`eq:viterbi_recursion_revised`, `main.tex:689-705`) when every state has a nonempty predecessor set
`pred t j`. -/
@[expose] noncomputable def viterbiValue {N : ℕ}
    (ℓ : ℕ → Fin N → ℝ) (step : ℕ → Fin N → Fin N → ℝ)
    (pred : ℕ → Fin N → Finset (Fin N)) (hpred : ∀ t j, (pred t j).Nonempty) :
    ℕ → Fin N → ℝ
  | 0, j => ℓ 0 j
  | t + 1, j =>
      ℓ (t + 1) j +
        (pred t j).sup' (hpred t j) fun i ↦
          viterbiValue ℓ step pred hpred t i + step t i j

@[simp]
theorem viterbiValue_zero {N : ℕ}
    (ℓ : ℕ → Fin N → ℝ) (step : ℕ → Fin N → Fin N → ℝ)
    (pred : ℕ → Fin N → Finset (Fin N)) (hpred : ∀ t j, (pred t j).Nonempty)
    (j : Fin N) :
    viterbiValue ℓ step pred hpred 0 j = ℓ 0 j :=
  rfl

theorem viterbiValue_succ {N : ℕ}
    (ℓ : ℕ → Fin N → ℝ) (step : ℕ → Fin N → Fin N → ℝ)
    (pred : ℕ → Fin N → Finset (Fin N)) (hpred : ∀ t j, (pred t j).Nonempty)
    (t : ℕ) (j : Fin N) :
    viterbiValue ℓ step pred hpred (t + 1) j =
      ℓ (t + 1) j +
        (pred t j).sup' (hpred t j) fun i ↦
          viterbiValue ℓ step pred hpred t i + step t i j :=
  rfl

private lemma finset_sup_coe_eq_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → ℝ) :
    s.sup (fun i ↦ (g i : WithBot ℝ)) = ((s.sup' hs g : ℝ) : WithBot ℝ) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i₁, hi₁, h1⟩ := s.exists_mem_eq_sup hs (fun i ↦ (g i : WithBot ℝ))
    rw [h1]
    exact WithBot.coe_le_coe.mpr (Finset.le_sup' g hi₁)
  · obtain ⟨i₂, hi₂, h2⟩ := s.exists_mem_eq_sup' hs g
    rw [h2]
    exact Finset.le_sup (f := fun i ↦ (g i : WithBot ℝ)) hi₂

/-- When `C_t` contains every vertex and every `(t, j)` has a nonempty feasible predecessor set,
`viterbiValueWithBot` reduces to the finite real-valued Viterbi DP `viterbiValue`. -/
theorem viterbiValueWithBot_eq_coe_viterbiValue {N : ℕ}
    (ℓ : ℕ → Fin N → ℝ) (step : ℕ → Fin N → Fin N → ℝ)
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2)))
    (Dm : ℝ) (C : ℕ → Finset (Fin N)) (hC : ∀ t j, j ∈ C t)
    (hpred : ∀ t j, (feasiblePredecessors p walkableRegion Dm C t j).Nonempty) :
    ∀ t j,
      viterbiValueWithBot ℓ step p walkableRegion Dm C t j =
        (viterbiValue ℓ step (feasiblePredecessors p walkableRegion Dm C) hpred t j : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro j
    rw [viterbiValueWithBot_zero, viterbiValue_zero]
    classical
    simp [hC 0 j]
  | succ t ih =>
    intro j
    rw [viterbiValueWithBot_succ, viterbiValue_succ]
    classical
    simp only [hC (t + 1) j, ↓reduceIte]
    have hfun :
        (fun i ↦ viterbiValueWithBot ℓ step p walkableRegion Dm C t i +
            (step t i j : WithBot ℝ)) =
          fun i ↦ ((viterbiValue ℓ step (feasiblePredecessors p walkableRegion Dm C) hpred t i +
            step t i j : ℝ) : WithBot ℝ) := by
      ext i
      rw [ih i, WithBot.coe_add]
    rw [hfun, finset_sup_coe_eq_sup' _ (hpred t j), ← WithBot.coe_add]

/-- **Bellman Upper Bound for Nonempty-Predecessor Viterbi DP**:
For any horizon `K` and any trajectory `x : ℕ → Fin N` with `∀ t < K, x t ∈ pred t (x (t + 1))`,
its accumulated score is bounded above by `viterbiValue ℓ step pred hpred K (x K)`. -/
theorem prefixTrajectoryScore_le_viterbiValue {N : ℕ}
    (ℓ : ℕ → Fin N → ℝ) (step : ℕ → Fin N → Fin N → ℝ)
    (pred : ℕ → Fin N → Finset (Fin N)) (hpred : ∀ t j, (pred t j).Nonempty) :
    ∀ (K : ℕ) (x : ℕ → Fin N),
      (∀ t < K, x t ∈ pred t (x (t + 1))) →
      prefixTrajectoryScore ℓ step K x ≤ viterbiValue ℓ step pred hpred K (x K)
  | 0, _, _ => le_rfl
  | K + 1, x, hfeas => by
      rw [prefixTrajectoryScore_succ, viterbiValue_succ]
      have hprev := prefixTrajectoryScore_le_viterbiValue ℓ step pred hpred K x
        (fun t ht ↦ hfeas t (Nat.lt_succ_of_lt ht))
      have hmem : x K ∈ pred K (x (K + 1)) := hfeas K (Nat.lt_succ_self K)
      have hsup :
          viterbiValue ℓ step pred hpred K (x K) + step K (x K) (x (K + 1)) ≤
            (pred K (x (K + 1))).sup' (hpred K (x (K + 1))) fun i ↦
              viterbiValue ℓ step pred hpred K i + step K i (x (K + 1)) :=
        Finset.le_sup' (fun i ↦ viterbiValue ℓ step pred hpred K i + step K i (x (K + 1))) hmem
      linarith

/-- **Bellman Achievability / Backtracking Theorem for Nonempty-Predecessor Viterbi DP**:
For every horizon `K` and terminal node `j ∈ 𝒱`, standard backtracking recovers a feasible
trajectory `x : ℕ → Fin N` ending at `x K = j` attaining `viterbiValue ℓ step pred hpred K j`. -/
theorem exists_feasible_trajectory_eq_viterbiValue {N : ℕ}
    (ℓ : ℕ → Fin N → ℝ) (step : ℕ → Fin N → Fin N → ℝ)
    (pred : ℕ → Fin N → Finset (Fin N)) (hpred : ∀ t j, (pred t j).Nonempty) :
    ∀ (K : ℕ) (j : Fin N),
      ∃ x : ℕ → Fin N,
        x K = j ∧
        (∀ t < K, x t ∈ pred t (x (t + 1))) ∧
        prefixTrajectoryScore ℓ step K x = viterbiValue ℓ step pred hpred K j
  | 0, j => ⟨fun _ ↦ j, rfl, fun _ ht ↦ (Nat.not_lt_zero _ ht).elim, rfl⟩
  | K + 1, j => by
      obtain ⟨iStar, hiStar_mem, hiStar_eq⟩ :=
        Finset.exists_mem_eq_sup' (hpred K j)
          (fun i ↦ viterbiValue ℓ step pred hpred K i + step K i j)
      obtain ⟨xPrev, hxPrev_end, hxPrev_feas, hxPrev_val⟩ :=
        exists_feasible_trajectory_eq_viterbiValue ℓ step pred hpred K iStar
      let x : ℕ → Fin N := fun t ↦ if t = K + 1 then j else xPrev t
      have hx_agree :
          prefixTrajectoryScore ℓ step K x = prefixTrajectoryScore ℓ step K xPrev := by
        have haux : ∀ m ≤ K,
            prefixTrajectoryScore ℓ step m x = prefixTrajectoryScore ℓ step m xPrev := by
          intro m hm
          induction m with
          | zero =>
            simp [prefixTrajectoryScore_zero, x]
          | succ m ihm =>
            have hm_le : m ≤ K := Nat.le_of_succ_le hm
            have hm_ne : m ≠ K + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hm_le)
            have hm_ne_K : m ≠ K := Nat.ne_of_lt hm
            simp [prefixTrajectoryScore_succ, ihm hm_le, x, hm_ne, hm_ne_K]
        exact haux K le_rfl
      refine ⟨x, by simp [x], ?_, ?_⟩
      · intro t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq
        · have ht_ne : t ≠ K + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt hlt)
          have ht_ne_K : t ≠ K := Nat.ne_of_lt hlt
          simp only [x, ht_ne, Nat.add_right_cancel_iff, ht_ne_K, ↓reduceIte]
          exact hxPrev_feas t hlt
        · subst heq
          have ht_ne : t ≠ t + 1 := Nat.ne_of_lt (Nat.lt_succ_self t)
          simp only [x, ht_ne, ↓reduceIte, hxPrev_end]
          exact hiStar_mem
      · have hK_ne : K ≠ K + 1 := Nat.ne_of_lt (Nat.lt_succ_self K)
        simp only [prefixTrajectoryScore_succ, viterbiValue_succ, hx_agree, hxPrev_val,
          x, hK_ne, ↓reduceIte, hxPrev_end, hiStar_eq]
        ring

/-! ### Section III-E: Kernel Radio Map Construction and Beam-Domain Gain Map -/

/-- Normalized univariate Gaussian smoothing kernel `K(u) = exp(-u^2 / 2)` for Nadaraya-Watson
kernel regression (`main.tex:714`). -/
@[expose] noncomputable def gaussianSpatialKernel (u : ℝ) : ℝ :=
  Real.exp (-u ^ 2 / 2)

lemma gaussianSpatialKernel_def (u : ℝ) :
    gaussianSpatialKernel u = Real.exp (-u ^ 2 / 2) :=
  rfl

theorem gaussianSpatialKernel_nonneg (u : ℝ) : 0 ≤ gaussianSpatialKernel u :=
  (Real.exp_pos _).le

/-- Gaussian spatial smoothing kernel `ω_t(p) = exp(-‖p - x̂_t‖_2^2 / (2 h^2))` with smoothing
bandwidth `h > 0` from Section III-E (`main.tex:714`). -/
@[expose] noncomputable def spatialKernelWeight (h : ℝ)
    (p xhat_t : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-‖p - xhat_t‖ ^ 2 / (2 * h ^ 2))

lemma spatialKernelWeight_def (h : ℝ) (p xhat_t : EuclideanSpace ℝ (Fin 2)) :
    spatialKernelWeight h p xhat_t = Real.exp (-‖p - xhat_t‖ ^ 2 / (2 * h ^ 2)) :=
  rfl

theorem spatialKernelWeight_pos (h : ℝ) (p xhat_t : EuclideanSpace ℝ (Fin 2)) :
    0 < spatialKernelWeight h p xhat_t :=
  Real.exp_pos _

theorem spatialKernelWeight_le_one (h : ℝ) (p xhat_t : EuclideanSpace ℝ (Fin 2)) :
    spatialKernelWeight h p xhat_t ≤ 1 := by
  rw [spatialKernelWeight_def, Real.exp_le_one_iff, neg_div]
  exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))

@[simp]
theorem spatialKernelWeight_self (h : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    spatialKernelWeight h p p = 1 := by
  simp [spatialKernelWeight_def]

/-- Exact equality `ω_t(p) = K(dist(p, x̂_t) / h)` identifying `spatialKernelWeight` with the
metric-space Gaussian kernel `gaussianSpatialKernel`. -/
theorem spatialKernelWeight_eq_gaussianSpatialKernel (h : ℝ)
    (p xhat_t : EuclideanSpace ℝ (Fin 2)) :
    spatialKernelWeight h p xhat_t = gaussianSpatialKernel (dist p xhat_t / h) := by
  rw [spatialKernelWeight_def, gaussianSpatialKernel_def, dist_eq_norm]
  congr 1
  ring

/-- Stabilized denominator `∑_{t=1}^T ω_t(p) + ε_w` of the Nadaraya-Watson kernel radio map
estimators (`main.tex:714-716`). -/
@[expose] noncomputable def spatialKernelDenom {T : ℕ} (h εw : ℝ)
    (xhat : Fin T → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∑ t : Fin T, spatialKernelWeight h p (xhat t)) + εw

lemma spatialKernelDenom_def {T : ℕ} (h εw : ℝ)
    (xhat : Fin T → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) :
    spatialKernelDenom h εw xhat p = (∑ t : Fin T, spatialKernelWeight h p (xhat t)) + εw :=
  rfl

theorem spatialKernelDenom_pos {T : ℕ} (h : ℝ) {εw : ℝ} (hε : 0 < εw)
    (xhat : Fin T → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) :
    0 < spatialKernelDenom h εw xhat p :=
  add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ le_of_lt (spatialKernelWeight_pos h p _)) hε

/-- When `ε_w = 0`, `spatialKernelDenom` coincides with `PaperLib`'s
`ProbabilityTheory.nadarayaWatsonDenom gaussianSpatialKernel h xhat p`. -/
theorem spatialKernelDenom_zero_eq_nadarayaWatsonDenom {T : ℕ} (h : ℝ)
    (xhat : Fin T → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) :
    spatialKernelDenom h 0 xhat p =
      ProbabilityTheory.nadarayaWatsonDenom gaussianSpatialKernel h xhat p := by
  rw [spatialKernelDenom_def, add_zero, ProbabilityTheory.nadarayaWatsonDenom_apply]
  exact Finset.sum_congr rfl fun t _ ↦ spatialKernelWeight_eq_gaussianSpatialKernel h p (xhat t)

/-- Kernel-estimated RSS radio map
`r̂_q(p) = (∑_{t=1}^T ω_t(p) r_{t,q}) / (∑_{t=1}^T ω_t(p) + ε_w)`
from Section III-E (`main.tex:714`). -/
@[expose] noncomputable def estimatedRSSMap {T : ℕ} (h εw : ℝ)
    (xhat : Fin T → EuclideanSpace ℝ (Fin 2)) (rq : Fin T → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∑ t : Fin T, spatialKernelWeight h p (xhat t) * rq t) /
    spatialKernelDenom h εw xhat p

lemma estimatedRSSMap_def {T : ℕ} (h εw : ℝ)
    (xhat : Fin T → EuclideanSpace ℝ (Fin 2)) (rq : Fin T → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    estimatedRSSMap h εw xhat rq p =
      (∑ t : Fin T, spatialKernelWeight h p (xhat t) * rq t) /
        spatialKernelDenom h εw xhat p :=
  rfl

/-- Exact bridge identifying the unstabilized (`ε_w = 0`) kernel RSS estimator `estimatedRSSMap`
with `PaperLib`'s metric-space Nadaraya-Watson estimator
`ProbabilityTheory.nadarayaWatsonEstimator gaussianSpatialKernel h xhat rq p`. -/
theorem estimatedRSSMap_zero_eq_nadarayaWatsonEstimator {T : ℕ} (h : ℝ)
    (xhat : Fin T → EuclideanSpace ℝ (Fin 2)) (rq : Fin T → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    estimatedRSSMap h 0 xhat rq p =
      ProbabilityTheory.nadarayaWatsonEstimator gaussianSpatialKernel h xhat rq p := by
  rw [estimatedRSSMap_def, spatialKernelDenom_zero_eq_nadarayaWatsonDenom]
  by_cases h0 : ProbabilityTheory.nadarayaWatsonDenom gaussianSpatialKernel h xhat p = 0
  · rw [ProbabilityTheory.nadarayaWatsonEstimator_of_denom_eq_zero rq h0, h0, div_zero]
  · rw [ProbabilityTheory.nadarayaWatsonEstimator_of_denom_ne_zero rq h0]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [spatialKernelWeight_eq_gaussianSpatialKernel]

/-- If all RSS samples `r_{t,q}` are bounded above by `M ≥ 0` and `ε_w > 0`, the kernel-estimated
RSS map `r̂_q(p)` is bounded above by `M` at every spatial node `p`. -/
theorem estimatedRSSMap_le_of_upper {T : ℕ} (h : ℝ) {εw : ℝ} (hε : 0 < εw)
    (xhat : Fin T → EuclideanSpace ℝ (Fin 2)) (rq : Fin T → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hr : ∀ t, rq t ≤ M)
    (p : EuclideanSpace ℝ (Fin 2)) :
    estimatedRSSMap h εw xhat rq p ≤ M := by
  rw [estimatedRSSMap_def, div_le_iff₀ (spatialKernelDenom_pos h hε xhat p), spatialKernelDenom_def]
  calc
    (∑ t : Fin T, spatialKernelWeight h p (xhat t) * rq t) ≤
        ∑ t : Fin T, spatialKernelWeight h p (xhat t) * M :=
      Finset.sum_le_sum fun t _ ↦
        mul_le_mul_of_nonneg_left (hr t) (le_of_lt (spatialKernelWeight_pos h p (xhat t)))
    _ = (∑ t : Fin T, spatialKernelWeight h p (xhat t)) * M := by
      rw [← Finset.sum_mul]
    _ ≤ M * ((∑ t : Fin T, spatialKernelWeight h p (xhat t)) + εw) := by
      nlinarith

/-- Lower range bound of the kernel-estimated RSS map `r̂_q(p)` when `m ≤ r_{t,q}` for `m ≤ 0`
and `ε_w > 0`. -/
theorem le_estimatedRSSMap_of_lower {T : ℕ} (h : ℝ) {εw : ℝ} (hε : 0 < εw)
    (xhat : Fin T → EuclideanSpace ℝ (Fin 2)) (rq : Fin T → ℝ)
    {m : ℝ} (hm : m ≤ 0) (hr : ∀ t, m ≤ rq t)
    (p : EuclideanSpace ℝ (Fin 2)) :
    m ≤ estimatedRSSMap h εw xhat rq p := by
  rw [estimatedRSSMap_def, le_div_iff₀ (spatialKernelDenom_pos h hε xhat p), spatialKernelDenom_def]
  calc
    m * ((∑ t : Fin T, spatialKernelWeight h p (xhat t)) + εw) ≤
        (∑ t : Fin T, spatialKernelWeight h p (xhat t)) * m := by
      nlinarith
    _ = ∑ t : Fin T, spatialKernelWeight h p (xhat t) * m := by
      rw [Finset.sum_mul]
    _ ≤ ∑ t : Fin T, spatialKernelWeight h p (xhat t) * rq t :=
      Finset.sum_le_sum fun t _ ↦
        mul_le_mul_of_nonneg_left (hr t) (le_of_lt (spatialKernelWeight_pos h p (xhat t)))

/-- Kernel-estimated PADP-domain radio map
`P̂_q(p) = (∑_{t=1}^T ω_t(p) P_{t,q}) / (∑_{t=1}^T ω_t(p) + ε_w)`
in `ℝ^{N_a × N_sub}` from Section III-E (`main.tex:714`). -/
@[expose] noncomputable def estimatedPADPMap {T N_a N_sub : ℕ} (h εw : ℝ)
    (xhat : Fin T → EuclideanSpace ℝ (Fin 2))
    (Pq : Fin T → Matrix (Fin N_a) (Fin N_sub) ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin N_a) (Fin N_sub) ℝ :=
  Matrix.of fun a k ↦
    (∑ t : Fin T, spatialKernelWeight h p (xhat t) * Pq t a k) /
      spatialKernelDenom h εw xhat p

@[simp]
lemma estimatedPADPMap_apply {T N_a N_sub : ℕ} (h εw : ℝ)
    (xhat : Fin T → EuclideanSpace ℝ (Fin 2))
    (Pq : Fin T → Matrix (Fin N_a) (Fin N_sub) ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (a : Fin N_a) (k : Fin N_sub) :
    estimatedPADPMap h εw xhat Pq p a k =
      (∑ t : Fin T, spatialKernelWeight h p (xhat t) * Pq t a k) /
        spatialKernelDenom h εw xhat p :=
  rfl

/-- The kernel-estimated PADP radio map `P̂_q(p)` preserves entrywise non-negativity for
`ε_w > 0`. -/
theorem estimatedPADPMap_apply_nonneg {T N_a N_sub : ℕ} (h : ℝ) {εw : ℝ} (hε : 0 < εw)
    (xhat : Fin T → EuclideanSpace ℝ (Fin 2))
    (Pq : Fin T → Matrix (Fin N_a) (Fin N_sub) ℝ)
    (hP : ∀ t a k, 0 ≤ Pq t a k)
    (p : EuclideanSpace ℝ (Fin 2)) (a : Fin N_a) (k : Fin N_sub) :
    0 ≤ estimatedPADPMap h εw xhat Pq p a k := by
  rw [estimatedPADPMap_apply]
  exact div_nonneg
    (Finset.sum_nonneg fun t _ ↦
      mul_nonneg (le_of_lt (spatialKernelWeight_pos h p (xhat t))) (hP t a k))
    (le_of_lt (spatialKernelDenom_pos h hε xhat p))

/-- Kernel-estimated local channel radio map
`Ĥ_q(p) = (∑_{t=1}^T ω_t(p) H̃_{t,q}) / (∑_{t=1}^T ω_t(p) + ε_w)`
in `ℂ^{N_ant × N_sub}` constructed from phase-normalized CSI observations `H̃_{t,q}`
(`main.tex:716`). -/
@[expose] noncomputable def estimatedChannelMap {T N_ant N_sub : ℕ} (h εw : ℝ)
    (xhat : Fin T → EuclideanSpace ℝ (Fin 2))
    (Htilde : Fin T → Matrix (Fin N_ant) (Fin N_sub) ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin N_ant) (Fin N_sub) ℂ :=
  Matrix.of fun n m ↦
    ((spatialKernelDenom h εw xhat p)⁻¹ : ℝ) •
      ∑ t : Fin T, (spatialKernelWeight h p (xhat t)) • Htilde t n m

@[simp]
lemma estimatedChannelMap_apply {T N_ant N_sub : ℕ} (h εw : ℝ)
    (xhat : Fin T → EuclideanSpace ℝ (Fin 2))
    (Htilde : Fin T → Matrix (Fin N_ant) (Fin N_sub) ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) (n : Fin N_ant) (m : Fin N_sub) :
    estimatedChannelMap h εw xhat Htilde p n m =
      ((spatialKernelDenom h εw xhat p)⁻¹ : ℝ) •
        ∑ t : Fin T, (spatialKernelWeight h p (xhat t)) • Htilde t n m :=
  rfl

/-- Predicted beam-codebook gain map
`ê_{q,b}(p) = (1 / N_sub) ∑_{m=0}^{N_sub - 1} |w_{q,b}^H ĥ_q^{(m)}(p)|^2`
for beam vector `w_{q,b} ∈ ℂ^{N_ant}` and estimated local channel map
`Ĥ_q(p) ∈ ℂ^{N_ant × N_sub}` from Equation (19) (`eq:beam_gain_map`, `main.tex:718-728`). -/
@[expose] noncomputable def predictedBeamGain {N_ant N_sub : ℕ}
    (w : Fin N_ant → ℂ) (Hhat : Matrix (Fin N_ant) (Fin N_sub) ℂ) : ℝ :=
  (1 / (N_sub : ℝ)) *
    ∑ m : Fin N_sub, ‖∑ n : Fin N_ant, star (w n) * Hhat n m‖ ^ 2

lemma predictedBeamGain_def {N_ant N_sub : ℕ}
    (w : Fin N_ant → ℂ) (Hhat : Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    predictedBeamGain w Hhat =
      (1 / (N_sub : ℝ)) *
        ∑ m : Fin N_sub, ‖∑ n : Fin N_ant, star (w n) * Hhat n m‖ ^ 2 :=
  rfl

/-- The predicted beam gain `ê_{q,b}(p)` from Equation (19) is always non-negative. -/
theorem predictedBeamGain_nonneg {N_ant N_sub : ℕ}
    (w : Fin N_ant → ℂ) (Hhat : Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    0 ≤ predictedBeamGain w Hhat :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The predicted beam gain `ê_{q,b}(p)` from Equation (19) coincides with the Hermitian quadratic
form `w_{q,b}^H V̂_q(p) w_{q,b}` of the sample spatial covariance matrix `V̂_q(p)` of the estimated
local channel map `Ĥ_q(p)`. -/
theorem predictedBeamGain_eq_sampleSpatialCovariance_quadForm {N_ant N_sub : ℕ}
    (w : Fin N_ant → ℂ) (Hhat : Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    predictedBeamGain w Hhat =
      (∑ i : Fin N_ant, ∑ j : Fin N_ant,
        star (w i) * sampleSpatialCovariance Hhat i j * w j).re :=
  (sampleSpatialCovariance_quadForm_eq Hhat w).symm

/-- Best beam index `b̂_q^*(p) = argmax_{b ∈ {1, ..., B_c}} ê_{q,b}(p)` selected from a beam
codebook `w : Fin B_c → ℂ^{N_ant}` (`main.tex:728`). -/
@[expose] noncomputable def bestBeamIndex {Bc N_ant N_sub : ℕ} [NeZero Bc]
    (w : Fin Bc → Fin N_ant → ℂ) (Hhat : Matrix (Fin N_ant) (Fin N_sub) ℂ) : Fin Bc :=
  (Finset.univ.exists_max_image (fun b ↦ predictedBeamGain (w b) Hhat)
    Finset.univ_nonempty).choose

/-- Global codebook optimality of `bestBeamIndex`: every beam `b` has predicted gain at most that
of `bestBeamIndex w Hhat` (`main.tex:728`). -/
theorem predictedBeamGain_le_bestBeamIndex {Bc N_ant N_sub : ℕ} [NeZero Bc]
    (w : Fin Bc → Fin N_ant → ℂ) (Hhat : Matrix (Fin N_ant) (Fin N_sub) ℂ) (b : Fin Bc) :
    predictedBeamGain (w b) Hhat ≤ predictedBeamGain (w (bestBeamIndex w Hhat)) Hhat :=
  (Finset.univ.exists_max_image (fun b ↦ predictedBeamGain (w b) Hhat)
    Finset.univ_nonempty).choose_spec.2 b (Finset.mem_univ b)

/-! ### Section IV-B: Trajectory Recovery and Radio Map Evaluation Metrics -/

/-- Average localization error `E_loc = (1 / T) ∑_{t=1}^T ‖x̂_t - x_t‖_2` from Section IV-B
(`main.tex:754`). -/
@[expose] noncomputable def localizationError {T : ℕ}
    (xhat x : Fin T → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T, ‖xhat t - x t‖

lemma localizationError_def {T : ℕ}
    (xhat x : Fin T → EuclideanSpace ℝ (Fin 2)) :
    localizationError xhat x = (1 / (T : ℝ)) * ∑ t : Fin T, ‖xhat t - x t‖ :=
  rfl

theorem localizationError_nonneg {T : ℕ}
    (xhat x : Fin T → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ localizationError xhat x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

@[simp]
theorem localizationError_self {T : ℕ}
    (x : Fin T → EuclideanSpace ℝ (Fin 2)) :
    localizationError x x = 0 := by
  simp [localizationError_def]

theorem localizationError_comm {T : ℕ}
    (xhat x : Fin T → EuclideanSpace ℝ (Fin 2)) :
    localizationError xhat x = localizationError x xhat := by
  rw [localizationError_def, localizationError_def]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ norm_sub_rev (xhat t) (x t)

/-- Relative beam estimation error (in percent)
`E_Beam = (1 / (T Q)) ∑_{t=1}^T ∑_{q=1}^Q |(e_{t,q} - ê_{t,q}) / (e_{t,q} + ε_e)| × 100`
from Section IV-B (`main.tex:754`). -/
@[expose] noncomputable def relativeBeamError {T Q : ℕ} (εe : ℝ)
    (e ehat : Fin T → Fin Q → ℝ) : ℝ :=
  (1 / ((T : ℝ) * (Q : ℝ))) *
    (∑ t : Fin T, ∑ q : Fin Q, |(e t q - ehat t q) / (e t q + εe)|) * 100

lemma relativeBeamError_def {T Q : ℕ} (εe : ℝ)
    (e ehat : Fin T → Fin Q → ℝ) :
    relativeBeamError εe e ehat =
      (1 / ((T : ℝ) * (Q : ℝ))) *
        (∑ t : Fin T, ∑ q : Fin Q, |(e t q - ehat t q) / (e t q + εe)|) * 100 :=
  rfl

theorem relativeBeamError_nonneg {T Q : ℕ} (εe : ℝ)
    (e ehat : Fin T → Fin Q → ℝ) :
    0 ≤ relativeBeamError εe e ehat :=
  mul_nonneg
    (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    (by norm_num)

@[simp]
theorem relativeBeamError_self {T Q : ℕ} (εe : ℝ)
    (e : Fin T → Fin Q → ℝ) :
    relativeBeamError εe e e = 0 := by
  simp [relativeBeamError_def]

/-- Channel reconstruction error (in percent)
`E_RMSE = (1 / (T Q)) ∑_{t=1}^T ∑_{q=1}^Q (‖H_{t,q} - Ĥ_{t,q}‖ / √(N_ant N_sub)) × 100`
from Section IV-B (`main.tex:754`), using Mathlib's matrix Frobenius norm `‖·‖`. -/
@[expose] noncomputable def channelReconstructionError {T Q N_ant N_sub : ℕ}
    (H Hhat : Fin T → Fin Q → Matrix (Fin N_ant) (Fin N_sub) ℂ) : ℝ :=
  (1 / ((T : ℝ) * (Q : ℝ))) *
    (∑ t : Fin T, ∑ q : Fin Q,
      ‖H t q - Hhat t q‖ / Real.sqrt ((N_ant : ℝ) * (N_sub : ℝ))) * 100

lemma channelReconstructionError_def {T Q N_ant N_sub : ℕ}
    (H Hhat : Fin T → Fin Q → Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    channelReconstructionError H Hhat =
      (1 / ((T : ℝ) * (Q : ℝ))) *
        (∑ t : Fin T, ∑ q : Fin Q,
          ‖H t q - Hhat t q‖ / Real.sqrt ((N_ant : ℝ) * (N_sub : ℝ))) * 100 :=
  rfl

theorem channelReconstructionError_nonneg {T Q N_ant N_sub : ℕ}
    (H Hhat : Fin T → Fin Q → Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    0 ≤ channelReconstructionError H Hhat :=
  mul_nonneg
    (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        div_nonneg (norm_nonneg _) (by positivity)))
    (by norm_num)

@[simp]
theorem channelReconstructionError_self {T Q N_ant N_sub : ℕ}
    (H : Fin T → Fin Q → Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    channelReconstructionError H H = 0 := by
  simp [channelReconstructionError_def]

/-- PADP-domain channel-distance deviation
`E_CD = (1 / (T Q)) ∑_{t=1}^T ∑_{q=1}^Q D(H_{t,q}, Ĥ_{t,q})`
from Section IV-B (`main.tex:754`). -/
@[expose] noncomputable def padpChannelDistanceDeviation {T Q N_ant N_a N_sub : ℕ}
    (Aq : Fin Q → Matrix (Fin N_ant) (Fin N_a) ℂ)
    (F : Matrix (Fin N_sub) (Fin N_sub) ℂ) (εH : ℝ)
    (H Hhat : Fin T → Fin Q → Matrix (Fin N_ant) (Fin N_sub) ℂ) : ℝ :=
  (1 / ((T : ℝ) * (Q : ℝ))) *
    ∑ t : Fin T, ∑ q : Fin Q,
      padpDistance (Aq q) F εH (H t q) (Hhat t q)

lemma padpChannelDistanceDeviation_def {T Q N_ant N_a N_sub : ℕ}
    (Aq : Fin Q → Matrix (Fin N_ant) (Fin N_a) ℂ)
    (F : Matrix (Fin N_sub) (Fin N_sub) ℂ) (εH : ℝ)
    (H Hhat : Fin T → Fin Q → Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    padpChannelDistanceDeviation Aq F εH H Hhat =
      (1 / ((T : ℝ) * (Q : ℝ))) *
        ∑ t : Fin T, ∑ q : Fin Q,
          padpDistance (Aq q) F εH (H t q) (Hhat t q) :=
  rfl

theorem padpChannelDistanceDeviation_nonneg {T Q N_ant N_a N_sub : ℕ}
    (Aq : Fin Q → Matrix (Fin N_ant) (Fin N_a) ℂ)
    (F : Matrix (Fin N_sub) (Fin N_sub) ℂ) (εH : ℝ)
    (H Hhat : Fin T → Fin Q → Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    0 ≤ padpChannelDistanceDeviation Aq F εH H Hhat :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      padpDistance_nonneg _ _ _ _ _)

@[simp]
theorem padpChannelDistanceDeviation_self {T Q N_ant N_a N_sub : ℕ}
    (Aq : Fin Q → Matrix (Fin N_ant) (Fin N_a) ℂ)
    (F : Matrix (Fin N_sub) (Fin N_sub) ℂ) (εH : ℝ)
    (H : Fin T → Fin Q → Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    padpChannelDistanceDeviation Aq F εH H H = 0 := by
  simp [padpChannelDistanceDeviation_def]

/-- Lipschitz comparison between the PADP-domain channel-distance deviation `E_CD` and the
normalized channel reconstruction error `E_RMSE` (Section IV-B, `main.tex:754`): when `ε_H > 0`,
`N_ant, N_sub ≠ 0`, and every AP dictionary satisfies `padpLipschitzConst (A_q) F ε_H ≤ L_max`,
`E_CD ≤ (L_max √(N_ant N_sub) / 100) E_RMSE`. -/
theorem padpChannelDistanceDeviation_le_channelReconstructionError
    {T Q N_ant N_a N_sub : ℕ} [NeZero N_ant] [NeZero N_sub]
    (Aq : Fin Q → Matrix (Fin N_ant) (Fin N_a) ℂ)
    (F : Matrix (Fin N_sub) (Fin N_sub) ℂ) {εH Lmax : ℝ} (hε : 0 < εH)
    (hL : ∀ q, padpLipschitzConst (Aq q) F εH ≤ Lmax)
    (H Hhat : Fin T → Fin Q → Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    padpChannelDistanceDeviation Aq F εH H Hhat ≤
      (Lmax * Real.sqrt ((N_ant : ℝ) * (N_sub : ℝ)) / 100) *
        channelReconstructionError H Hhat := by
  rw [padpChannelDistanceDeviation_def, channelReconstructionError_def]
  have hsqrt_pos : 0 < Real.sqrt ((N_ant : ℝ) * (N_sub : ℝ)) := by
    have hNa : (0 : ℝ) < (N_ant : ℝ) := Nat.cast_pos.mpr (NeZero.pos N_ant)
    have hNs : (0 : ℝ) < (N_sub : ℝ) := Nat.cast_pos.mpr (NeZero.pos N_sub)
    exact Real.sqrt_pos.mpr (mul_pos hNa hNs)
  have hsum :
      (∑ t : Fin T, ∑ q : Fin Q, padpDistance (Aq q) F εH (H t q) (Hhat t q)) ≤
        (Lmax * Real.sqrt ((N_ant : ℝ) * (N_sub : ℝ))) *
          ∑ t : Fin T, ∑ q : Fin Q,
            ‖H t q - Hhat t q‖ / Real.sqrt ((N_ant : ℝ) * (N_sub : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have h1 := padpDistance_le_lipschitz (Aq q) F hε (H t q) (Hhat t q)
    have h2 : padpLipschitzConst (Aq q) F εH * ‖H t q - Hhat t q‖ ≤
        Lmax * ‖H t q - Hhat t q‖ :=
      mul_le_mul_of_nonneg_right (hL q) (norm_nonneg _)
    have heq :
        Lmax * ‖H t q - Hhat t q‖ =
          (Lmax * Real.sqrt ((N_ant : ℝ) * (N_sub : ℝ))) *
            (‖H t q - Hhat t q‖ / Real.sqrt ((N_ant : ℝ) * (N_sub : ℝ))) := by
      field_simp [hsqrt_pos.ne']
    linarith [h1, h2]
  have hscale :
      (1 / ((T : ℝ) * (Q : ℝ))) *
          (∑ t : Fin T, ∑ q : Fin Q, padpDistance (Aq q) F εH (H t q) (Hhat t q)) ≤
        (1 / ((T : ℝ) * (Q : ℝ))) *
          ((Lmax * Real.sqrt ((N_ant : ℝ) * (N_sub : ℝ))) *
            ∑ t : Fin T, ∑ q : Fin Q,
              ‖H t q - Hhat t q‖ / Real.sqrt ((N_ant : ℝ) * (N_sub : ℝ))) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  have hrhs_eq :
      (1 / ((T : ℝ) * (Q : ℝ))) *
          ((Lmax * Real.sqrt ((N_ant : ℝ) * (N_sub : ℝ))) *
            ∑ t : Fin T, ∑ q : Fin Q,
              ‖H t q - Hhat t q‖ / Real.sqrt ((N_ant : ℝ) * (N_sub : ℝ))) =
        (Lmax * Real.sqrt ((N_ant : ℝ) * (N_sub : ℝ)) / 100) *
          ((1 / ((T : ℝ) * (Q : ℝ))) *
            (∑ t : Fin T, ∑ q : Fin Q,
              ‖H t q - Hhat t q‖ / Real.sqrt ((N_ant : ℝ) * (N_sub : ℝ))) * 100) := by
    ring
  linarith [hscale]

end Papers.arxiv_2605_11037
