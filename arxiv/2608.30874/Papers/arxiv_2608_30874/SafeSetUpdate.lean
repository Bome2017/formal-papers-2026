module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Studt, Georg Schildbach, "Provably Safe
   Decentralized Contingency MPC under State-Only Information and Limited Sensing for Nonlinear
   Multi-agent Systems", arXiv:2608.30874, https://arxiv.org/abs/2608.30874. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30874.Geometry
public import Papers.arxiv_2608_30874.Model

import Mathlib.Data.Fin.VecNotation

/-!
# Memory-Free Safe-Set Construction and Safe-Set Separation

This module formalizes the decentralized memory-free active safe-set update mechanism, finite-range
sensing completeness, safe-set containment and separation, and the step-containment bridge for
nonlinear multi-agent contingency model predictive control under standard Lean axioms.

At each discrete time step, each agent `i` evaluates its state-induced generated safe set
`𝒢_i(t) = Γ_i(x_i(t))` and reconstructs `𝒢_j(t)` for sensed neighbors `j ∈ 𝒩_i(t)`. Pairwise
disjoint generated safe sets induce canonical antisymmetric open halfspace separators
`ℋ_{ij}^{\mathrm{new}}(t)`, while newly sensed overlapping neighbors initialize local bootstrap
restrictions `ℬ_{ij} = 𝒢_i(t)` from the pre-overlap step. Intersecting `𝒢_i(t^+)` with active
separators and bootstrap restrictions over currently overlapping sensed neighbors yields active safe
sets `𝒮_i(t^+)` that remain contained in `𝒢_i(t^+)`, stay mutually disjoint across distinct agents,
and preserve containment of any subset of `𝒮_i(t)` that also lies in `𝒢_i(t^+)`.

## Main declarations

- **Multi-agent ensemble and sensing completeness**:
  - `Papers.arxiv_2608_30874.MultiAgentEnsemble`: heterogeneous multi-agent ensemble bundling
    per-agent state/input dimensions, `DiscreteAgent` models, `SafeSetGenerator` maps, `AgentCosts`,
    and positive nominal/contingency horizons.
  - `Papers.arxiv_2608_30874.generatedSafeSet`,
    `Papers.arxiv_2608_30874.overlappingNeighbors`,
    `Papers.arxiv_2608_30874.rangeSensingGraph`.
  - `Papers.arxiv_2608_30874.HasStepSensingCompleteness`,
    `Papers.arxiv_2608_30874.HasSensingCompleteness`,
    `Papers.arxiv_2608_30874.hasSensingCompleteness_rangeSensingGraph`.
- **Causal one-step and trajectory safe-set update**:
  - `Papers.arxiv_2608_30874.PairMemory`,
    `Papers.arxiv_2608_30874.PairMemory.region`,
    `Papers.arxiv_2608_30874.stepPairMemory`,
    `Papers.arxiv_2608_30874.sepNeighbors`,
    `Papers.arxiv_2608_30874.bootNeighbors`,
    `Papers.arxiv_2608_30874.stepActiveSafeSet`.
  - `Papers.arxiv_2608_30874.initPairMemory`,
    `Papers.arxiv_2608_30874.pairMemory`,
    `Papers.arxiv_2608_30874.activeSafeSet`.
  - `Papers.arxiv_2608_30874.literalInitPairMemory`,
    `Papers.arxiv_2608_30874.literalStepPairMemory`,
    `Papers.arxiv_2608_30874.literalPairMemory`,
    `Papers.arxiv_2608_30874.literalActiveSafeSet`,
    `Papers.arxiv_2608_30874.activeSafeSet_eq_literalActiveSafeSet_of_initial_gen_disjoint`.
- **Safe-set containment, separation, and step-containment bridge**:
  - `Papers.arxiv_2608_30874.HasInitialSeparation`,
    `Papers.arxiv_2608_30874.HasInitialFeasibilityAndSeparation`.
  - `Papers.arxiv_2608_30874.stepActiveSafeSet_invariant`,
    `Papers.arxiv_2608_30874.subset_stepActiveSafeSet`.
  - `Papers.arxiv_2608_30874.safe_set_containment_and_separation_of_initial_separation`,
    `Papers.arxiv_2608_30874.safe_set_containment_and_separation`,
    `Papers.arxiv_2608_30874.literal_safe_set_containment_and_separation_of_initial_gen_disjoint`,
    `Papers.arxiv_2608_30874.subset_activeSafeSet_succ`.
- **Initial generated-set overlap boundary witness**:
  - `Papers.arxiv_2608_30874.literal_initial_overlap_discrepancy`.

## Source correspondence

In `root.tex`:
- Section IV: `generatedSafeSet`,
  `overlappingNeighbors`, `rangeSensingGraph`, `hasSensingCompleteness_rangeSensingGraph`,
  `PairMemory`, `stepPairMemory`, `sepNeighbors`, `bootNeighbors`, `stepActiveSafeSet`,
  `initPairMemory`, `pairMemory`, `activeSafeSet`, `literalPairMemory`, `literalActiveSafeSet`.
- Section V.A:
  `HasInitialSeparation`, `HasInitialFeasibilityAndSeparation`, `HasStepSensingCompleteness`,
  `HasSensingCompleteness`.
- Section V.B, Lemma 1 and
  the safe-set update step of Theorem 1:
  `safe_set_containment_and_separation`, `subset_stepActiveSafeSet`, `subset_activeSafeSet_succ`.

## Formalization Notes

In `arXiv:2608.30874`, Assumption 5 requires `𝒮_i(0) ⊆ 𝒢_i(0)` and `𝒮_i(0) ∩ 𝒮_j(0) = ∅` for
`i ≠ j` without requiring `𝒢_i(0) ∩ 𝒢_j(0) = ∅`, whereas the Section IV update rules initialize
stored separators only when `𝒢_i(t) ∩ 𝒢_j(t) = ∅` and initialize bootstrap sets `ℬ_{ij} = 𝒢_i(t)`
only when an overlapping neighbor was unsensed at the preceding step (`j ∉ 𝒩_i(t)`). If a sensed
pair already has overlapping generated safe sets `𝒢_i(0) ∩ 𝒢_j(0) ≠ ∅` at `t = 0` while satisfying
Assumption 5 via disjoint subsets `𝒮_i(0) ∩ 𝒮_j(0) = ∅`, no pre-`0` separator or bootstrap set is
specified by the literal wording (`literalActiveSafeSet`), allowing `𝒮_i(1) = 𝒢_i(1)` and
`𝒮_j(1) = 𝒢_j(1)` to overlap at `t = 1` and physical body balls to intersect at `t = 2`
(`literal_initial_overlap_discrepancy`). Recording each agent's own initial active safe set `𝒮_i(0)`
as the local `t = 0` bootstrap restriction for initially overlapping sensed neighbors
(`initPairMemory`, `activeSafeSet`) requires no neighbor safe-set information, coincides identically
with `literalActiveSafeSet` whenever initial generated safe sets are disjoint
(`activeSafeSet_eq_literalActiveSafeSet_of_initial_gen_disjoint`), and yields unconditional safe-set
containment and separation for all `t ∈ ℕ` (`safe_set_containment_and_separation`).
-/

public section

namespace Papers.arxiv_2608_30874

/-! ### Multi-Agent Ensemble and Finite-Range Sensing Completeness -/

/-- Heterogeneous multi-agent ensemble over index type `I` in ambient position space `ℝ^{n_p}`,
bundling per-agent state and input dimensions, discrete-time agent models, state-dependent safe-set
generators, cost specifications, and positive nominal and contingency prediction horizons. -/
@[ext]
structure MultiAgentEnsemble (I : Type*) (n_p : ℕ) where
  /-- State dimension `n_i` of agent `i`. -/
  stateDim : I → ℕ
  /-- Input dimension `m_i` of agent `i`. -/
  inputDim : I → ℕ
  /-- Nonlinear dynamics, position map, constraints, body radius, and reference of agent `i`. -/
  agent : ∀ i, DiscreteAgent n_p (stateDim i) (inputDim i)
  /-- Deterministic state-dependent safe-set generator `Γ_i` of agent `i`. -/
  safeGen : ∀ i, SafeSetGenerator n_p (stateDim i)
  /-- Local nominal and contingency MPC cost functions of agent `i`. -/
  costs : ∀ i, AgentCosts (stateDim i) (inputDim i)
  /-- Nominal prediction horizon `N_n`. -/
  nomHorizon : ℕ
  /-- Contingency prediction horizon `N_c`. -/
  contHorizon : ℕ
  /-- Strict positivity `0 < N_n` of the nominal horizon. -/
  nomHorizon_pos : 0 < nomHorizon
  /-- Strict positivity `0 < N_c` of the contingency horizon. -/
  contHorizon_pos : 0 < contHorizon

section EnsembleSensing

variable {I : Type*} {n_p : ℕ}

/-- State-induced generated safe set `𝒢_i = Γ_i(x_i)` of agent `i` at state snapshot `xSnap`. -/
def generatedSafeSet (E : MultiAgentEnsemble I n_p)
    (xSnap : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (i : I) :
    Set (EuclideanSpace ℝ (Fin n_p)) :=
  (E.safeGen i).gen (xSnap i)

/-- Function-level definitional identity for `generatedSafeSet`. -/
theorem generatedSafeSet_def (E : MultiAgentEnsemble I n_p)
    (xSnap : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) :
    generatedSafeSet E xSnap = fun i ↦ (E.safeGen i).gen (xSnap i) := by rfl

@[simp, grind =]
lemma generatedSafeSet_apply (E : MultiAgentEnsemble I n_p)
    (xSnap : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (i : I) :
    generatedSafeSet E xSnap i = (E.safeGen i).gen (xSnap i) := by rfl

/-- Currently overlapping sensed neighbors `𝒩_i^{\mathrm{ov}}` of agent `i` in `N_i` at `xSnap`. -/
def overlappingNeighbors (E : MultiAgentEnsemble I n_p) (N_i : Set I)
    (xSnap : ∀ k, EuclideanSpace ℝ (Fin (E.stateDim k))) (i : I) : Set I :=
  {j ∈ N_i | (generatedSafeSet E xSnap i ∩ generatedSafeSet E xSnap j).Nonempty}

/-- Definitional identity for `overlappingNeighbors`. -/
theorem overlappingNeighbors_def (E : MultiAgentEnsemble I n_p) (N_i : Set I)
    (xSnap : ∀ k, EuclideanSpace ℝ (Fin (E.stateDim k))) (i : I) :
    overlappingNeighbors E N_i xSnap i =
      {j ∈ N_i | (generatedSafeSet E xSnap i ∩ generatedSafeSet E xSnap j).Nonempty} := by rfl

@[simp, grind =]
lemma mem_overlappingNeighbors_iff (E : MultiAgentEnsemble I n_p) {N_i : Set I}
    {xSnap : ∀ k, EuclideanSpace ℝ (Fin (E.stateDim k))} {i j : I} :
    j ∈ overlappingNeighbors E N_i xSnap i ↔
      j ∈ N_i ∧ (generatedSafeSet E xSnap i ∩ generatedSafeSet E xSnap j).Nonempty := by rfl

/-- Every overlapping sensed neighbor belongs to the underlying sensing set `N_i`. -/
theorem overlappingNeighbors_subset (E : MultiAgentEnsemble I n_p) (N_i : Set I)
    (xSnap : ∀ k, EuclideanSpace ℝ (Fin (E.stateDim k))) (i : I) :
    overlappingNeighbors E N_i xSnap i ⊆ N_i := fun _ hj ↦ hj.1

/-- Time-varying finite-range sensing graph `𝒩_i(t) = {j ≠ i | dist(p_i(t), p_j(t)) ≤ Rsense}`. -/
def rangeSensingGraph (E : MultiAgentEnsemble I n_p)
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (Rsense : ℝ) : SensingGraph I where
  neighbors t i :=
    {j | j ≠ i ∧ dist ((E.agent i).posMap (x t i)) ((E.agent j).posMap (x t j)) ≤ Rsense}
  not_mem_self _ _ h := h.1 rfl

/-- Definitional identity for the neighborhood relation of `rangeSensingGraph`. -/
theorem rangeSensingGraph_neighbors_def (E : MultiAgentEnsemble I n_p)
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (Rsense : ℝ) (t : ℕ) (i : I) :
    (rangeSensingGraph E x Rsense).neighbors t i =
      {j | j ≠ i ∧ dist ((E.agent i).posMap (x t i)) ((E.agent j).posMap (x t j)) ≤ Rsense} := by
  rfl

@[simp, grind =]
lemma mem_rangeSensingGraph_neighbors_iff (E : MultiAgentEnsemble I n_p)
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (Rsense : ℝ) {t : ℕ} {i j : I} :
    j ∈ (rangeSensingGraph E x Rsense).neighbors t i ↔
      j ≠ i ∧ dist ((E.agent i).posMap (x t i)) ((E.agent j).posMap (x t j)) ≤ Rsense := by rfl

/-- Single-step sensing completeness at `xSnap`: every distinct pair of agents with overlapping
generated safe sets mutually detects each other in `neigh`. -/
def HasStepSensingCompleteness (E : MultiAgentEnsemble I n_p) (neigh : I → Set I)
    (xSnap : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) : Prop :=
  ∀ i j, i ≠ j → (generatedSafeSet E xSnap i ∩ generatedSafeSet E xSnap j).Nonempty →
    j ∈ neigh i ∧ i ∈ neigh j

/-- Definitional identity for `HasStepSensingCompleteness`. -/
theorem hasStepSensingCompleteness_def (E : MultiAgentEnsemble I n_p) (neigh : I → Set I)
    (xSnap : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) :
    HasStepSensingCompleteness E neigh xSnap =
      ∀ i j, i ≠ j → (generatedSafeSet E xSnap i ∩ generatedSafeSet E xSnap j).Nonempty →
        j ∈ neigh i ∧ i ∈ neigh j := by rfl

@[simp, grind =]
lemma hasStepSensingCompleteness_iff (E : MultiAgentEnsemble I n_p) (neigh : I → Set I)
    (xSnap : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) :
    HasStepSensingCompleteness E neigh xSnap ↔
      ∀ i j, i ≠ j → (generatedSafeSet E xSnap i ∩ generatedSafeSet E xSnap j).Nonempty →
        j ∈ neigh i ∧ i ∈ neigh j := by rfl

/-- Trajectory-wide sensing completeness over all discrete times `t : ℕ`: every distinct pair with
overlapping generated safe sets `𝒢_i(t) ∩ 𝒢_j(t) ≠ ∅` is mutually detected in `G.neighbors t`. -/
def HasSensingCompleteness (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) : Prop :=
  ∀ t i j, i ≠ j → (generatedSafeSet E (x t) i ∩ generatedSafeSet E (x t) j).Nonempty →
    j ∈ G.neighbors t i ∧ i ∈ G.neighbors t j

/-- Definitional identity for `HasSensingCompleteness`. -/
theorem hasSensingCompleteness_def (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) :
    HasSensingCompleteness E G x =
      ∀ t i j, i ≠ j → (generatedSafeSet E (x t) i ∩ generatedSafeSet E (x t) j).Nonempty →
        j ∈ G.neighbors t i ∧ i ∈ G.neighbors t j := by rfl

@[simp, grind =]
lemma hasSensingCompleteness_iff (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) :
    HasSensingCompleteness E G x ↔
      ∀ t i j, i ≠ j → (generatedSafeSet E (x t) i ∩ generatedSafeSet E (x t) j).Nonempty →
        j ∈ G.neighbors t i ∧ i ∈ G.neighbors t j := by rfl

/-- Trajectory sensing completeness is equivalent to `HasStepSensingCompleteness` at every `t`. -/
theorem hasSensingCompleteness_iff_forall_step (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) :
    HasSensingCompleteness E G x ↔ ∀ t, HasStepSensingCompleteness E (G.neighbors t) (x t) := by rfl

/-- Finite-range sensing sufficiency: if `Rmax` uniformly bounds the spatial radius of every
agent's safe-set generator and `2 * Rmax ≤ Rsense`, then `rangeSensingGraph E x Rsense` satisfies
`HasSensingCompleteness`. -/
theorem hasSensingCompleteness_rangeSensingGraph (E : MultiAgentEnsemble I n_p)
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) {Rmax Rsense : ℝ}
    (hRad : ∀ i, (E.safeGen i).HasRadiusBound (E.agent i).posMap Rmax)
    (hRsense : 2 * Rmax ≤ Rsense) :
    HasSensingCompleteness E (rangeSensingGraph E x Rsense) x := by
  intro t i j hij hOv
  have hdist : dist ((E.agent i).posMap (x t i)) ((E.agent j).posMap (x t j)) ≤ Rsense :=
    (SafeSetGenerator.dist_le_two_mul_of_inter_nonempty (hRad i) (hRad j) hOv).trans hRsense
  exact ⟨⟨hij.symm, hdist⟩, ⟨hij, by rwa [dist_comm]⟩⟩

end EnsembleSensing

/-! ### Causal One-Step and Trajectory Safe-Set Update -/

/-- Local pairwise interaction memory maintained by agent `i` for agent `j`: either no stored
constraint (`none`), a stored open halfspace separator (`sep H`), or an active bootstrap
restriction (`boot B`). -/
inductive PairMemory (n_p : ℕ) : Type
  | none : PairMemory n_p
  | sep (H : Set (EuclideanSpace ℝ (Fin n_p))) : PairMemory n_p
  | boot (B : Set (EuclideanSpace ℝ (Fin n_p))) : PairMemory n_p

section SafeSetUpdateRules

variable {I : Type*} {n_p : ℕ}

/-- Set extracted from an active separator or bootstrap entry in `PairMemory`, defaulting to
`Set.univ` on `PairMemory.none`. -/
def PairMemory.storedSet : PairMemory n_p → Set (EuclideanSpace ℝ (Fin n_p))
  | .none => Set.univ
  | .sep H => H
  | .boot B => B

@[simp, grind =] lemma PairMemory.storedSet_none :
    (PairMemory.none : PairMemory n_p).storedSet = Set.univ := by rfl
@[simp, grind =] lemma PairMemory.storedSet_sep (H : Set (EuclideanSpace ℝ (Fin n_p))) :
    (PairMemory.sep H).storedSet = H := by rfl
@[simp, grind =] lemma PairMemory.storedSet_boot (B : Set (EuclideanSpace ℝ (Fin n_p))) :
    (PairMemory.boot B).storedSet = B := by rfl

/-- Effective pairwise region associated with `PairMemory` at snapshot `xSnap`: `H` on `sep H`,
`B` on `boot B`, and `𝒢_i` on `none`. -/
def PairMemory.region (E : MultiAgentEnsemble I n_p)
    (xSnap : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (i : I) :
    PairMemory n_p → Set (EuclideanSpace ℝ (Fin n_p))
  | .none => generatedSafeSet E xSnap i
  | .sep H => H
  | .boot B => B

@[simp, grind =] lemma PairMemory.region_none (E : MultiAgentEnsemble I n_p)
    (xSnap : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (i : I) :
    PairMemory.region E xSnap i .none = generatedSafeSet E xSnap i := by rfl
@[simp, grind =] lemma PairMemory.region_sep (E : MultiAgentEnsemble I n_p)
    (xSnap : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (i : I)
    (H : Set (EuclideanSpace ℝ (Fin n_p))) :
    PairMemory.region E xSnap i (.sep H) = H := by rfl
@[simp, grind =] lemma PairMemory.region_boot (E : MultiAgentEnsemble I n_p)
    (xSnap : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (i : I)
    (B : Set (EuclideanSpace ℝ (Fin n_p))) :
    PairMemory.region E xSnap i (.boot B) = B := by rfl

/-- Causal one-step transition of agent `i`'s pairwise memory for neighbor `j` from `xPrev` to
`xNext` under successor sensing neighborhoods `neighNext`. -/
noncomputable def stepPairMemory (E : MultiAgentEnsemble I n_p) (memPrev : I → I → PairMemory n_p)
    (xPrev xNext : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)))
    (neighNext : I → Set I) (i j : I) : PairMemory n_p := by
  classical
  exact if j ∈ neighNext i then
    if Disjoint (generatedSafeSet E xNext i) (generatedSafeSet E xNext j) then
      .sep (newSeparator (generatedSafeSet E xNext i) (generatedSafeSet E xNext j))
    else
      match memPrev i j with
      | .none => .boot (generatedSafeSet E xPrev i)
      | .sep H => .sep H
      | .boot B => .boot B
  else .none

/-- Definitional unfolding of `stepPairMemory`. -/
theorem stepPairMemory_def (E : MultiAgentEnsemble I n_p) (memPrev : I → I → PairMemory n_p)
    (xPrev xNext : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)))
    (neighNext : I → Set I) (i j : I) :
    stepPairMemory E memPrev xPrev xNext neighNext i j = by
      classical
      exact if j ∈ neighNext i then
        if Disjoint (generatedSafeSet E xNext i) (generatedSafeSet E xNext j) then
          .sep (newSeparator (generatedSafeSet E xNext i) (generatedSafeSet E xNext j))
        else
          match memPrev i j with
          | .none => .boot (generatedSafeSet E xPrev i)
          | .sep H => .sep H
          | .boot B => .boot B
      else .none := by rfl

/-- Currently overlapping sensed neighbors `𝒩_i^{\mathrm{sep}}` with a stored regular separator. -/
def sepNeighbors (E : MultiAgentEnsemble I n_p) (mem : I → I → PairMemory n_p)
    (xSnap : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (neigh : I → Set I) (i : I) : Set I :=
  {j ∈ overlappingNeighbors E (neigh i) xSnap i | ∃ H, mem i j = .sep H}

/-- Definitional identity for `sepNeighbors`. -/
theorem sepNeighbors_def (E : MultiAgentEnsemble I n_p) (mem : I → I → PairMemory n_p)
    (xSnap : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (neigh : I → Set I) (i : I) :
    sepNeighbors E mem xSnap neigh i =
      {j ∈ overlappingNeighbors E (neigh i) xSnap i | ∃ H, mem i j = .sep H} := by rfl

@[simp, grind =]
lemma mem_sepNeighbors_iff (E : MultiAgentEnsemble I n_p) {mem : I → I → PairMemory n_p}
    {xSnap : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))} {neigh : I → Set I} {i j : I} :
    j ∈ sepNeighbors E mem xSnap neigh i ↔
      j ∈ overlappingNeighbors E (neigh i) xSnap i ∧ ∃ H, mem i j = .sep H := by rfl

/-- Currently overlapping sensed neighbors `𝒩_i^{\mathrm{boot}}` with an active bootstrap set. -/
def bootNeighbors (E : MultiAgentEnsemble I n_p) (mem : I → I → PairMemory n_p)
    (xSnap : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (neigh : I → Set I) (i : I) : Set I :=
  {j ∈ overlappingNeighbors E (neigh i) xSnap i | ∃ B, mem i j = .boot B}

/-- Definitional identity for `bootNeighbors`. -/
theorem bootNeighbors_def (E : MultiAgentEnsemble I n_p) (mem : I → I → PairMemory n_p)
    (xSnap : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (neigh : I → Set I) (i : I) :
    bootNeighbors E mem xSnap neigh i =
      {j ∈ overlappingNeighbors E (neigh i) xSnap i | ∃ B, mem i j = .boot B} := by rfl

@[simp, grind =]
lemma mem_bootNeighbors_iff (E : MultiAgentEnsemble I n_p) {mem : I → I → PairMemory n_p}
    {xSnap : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))} {neigh : I → Set I} {i j : I} :
    j ∈ bootNeighbors E mem xSnap neigh i ↔
      j ∈ overlappingNeighbors E (neigh i) xSnap i ∧ ∃ B, mem i j = .boot B := by rfl

/-- Local active safe-set reconstruction `𝒮_i(t^+)` intersecting `𝒢_i(t^+)` with stored separators
over `sepNeighbors` and bootstrap sets over `bootNeighbors`. -/
def stepActiveSafeSet (E : MultiAgentEnsemble I n_p) (memNext : I → I → PairMemory n_p)
    (xNext : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (neighNext : I → Set I) (i : I) :
    Set (EuclideanSpace ℝ (Fin n_p)) :=
  generatedSafeSet E xNext i ∩
    (⋂ j ∈ sepNeighbors E memNext xNext neighNext i, (memNext i j).storedSet) ∩
    (⋂ j ∈ bootNeighbors E memNext xNext neighNext i, (memNext i j).storedSet)

/-- Definitional identity for `stepActiveSafeSet`. -/
theorem stepActiveSafeSet_def (E : MultiAgentEnsemble I n_p) (memNext : I → I → PairMemory n_p)
    (xNext : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (neighNext : I → Set I) (i : I) :
    stepActiveSafeSet E memNext xNext neighNext i =
      generatedSafeSet E xNext i ∩
        (⋂ j ∈ sepNeighbors E memNext xNext neighNext i, (memNext i j).storedSet) ∩
        (⋂ j ∈ bootNeighbors E memNext xNext neighNext i, (memNext i j).storedSet) := by rfl

@[simp, grind =]
lemma mem_stepActiveSafeSet_iff (E : MultiAgentEnsemble I n_p) {memNext : I → I → PairMemory n_p}
    {xNext : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))} {neighNext : I → Set I} {i : I}
    {p : EuclideanSpace ℝ (Fin n_p)} :
    p ∈ stepActiveSafeSet E memNext xNext neighNext i ↔
      p ∈ generatedSafeSet E xNext i ∧
        (∀ j ∈ sepNeighbors E memNext xNext neighNext i, p ∈ (memNext i j).storedSet) ∧
        (∀ j ∈ bootNeighbors E memNext xNext neighNext i, p ∈ (memNext i j).storedSet) := by
  simp only [stepActiveSafeSet, Set.mem_inter_iff, Set.mem_iInter, and_assoc]

/-- Every reconstructed active safe set `stepActiveSafeSet` is contained in `𝒢_i(t^+)`. -/
theorem stepActiveSafeSet_subset_generatedSafeSet (E : MultiAgentEnsemble I n_p)
    (memNext : I → I → PairMemory n_p) (xNext : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)))
    (neighNext : I → Set I) (i : I) :
    stepActiveSafeSet E memNext xNext neighNext i ⊆ generatedSafeSet E xNext i := fun _ hp ↦ hp.1.1

/-- Local `t = 0` pairwise memory initialization recording `S₀ i` as a local bootstrap restriction
when `𝒢_i(0)` and `𝒢_j(0)` already overlap for `j ∈ neigh₀ i`. -/
noncomputable def initPairMemory (E : MultiAgentEnsemble I n_p)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p))) (x₀ : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)))
    (neigh₀ : I → Set I) (i j : I) : PairMemory n_p := by
  classical
  exact if j ∈ neigh₀ i then
    if Disjoint (generatedSafeSet E x₀ i) (generatedSafeSet E x₀ j) then
      .sep (newSeparator (generatedSafeSet E x₀ i) (generatedSafeSet E x₀ j))
    else .boot (S₀ i)
  else .none

/-- Definitional unfolding of `initPairMemory`. -/
theorem initPairMemory_def (E : MultiAgentEnsemble I n_p)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p))) (x₀ : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)))
    (neigh₀ : I → Set I) (i j : I) :
    initPairMemory E S₀ x₀ neigh₀ i j = by
      classical
      exact if j ∈ neigh₀ i then
        if Disjoint (generatedSafeSet E x₀ i) (generatedSafeSet E x₀ j) then
          .sep (newSeparator (generatedSafeSet E x₀ i) (generatedSafeSet E x₀ j))
        else .boot (S₀ i)
      else .none := by rfl

/-- Trajectory pairwise memory evolution folded causally from `initPairMemory` via
`stepPairMemory`. -/
noncomputable def pairMemory (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) : ℕ → I → I → PairMemory n_p
  | 0 => initPairMemory E S₀ (x 0) (G.neighbors 0)
  | t + 1 => stepPairMemory E (pairMemory E G S₀ x t) (x t) (x (t + 1)) (G.neighbors (t + 1))

@[simp, grind =] lemma pairMemory_zero (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) :
    pairMemory E G S₀ x 0 = initPairMemory E S₀ (x 0) (G.neighbors 0) := by rfl

@[simp, grind =] lemma pairMemory_succ (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (t : ℕ) :
    pairMemory E G S₀ x (t + 1) =
      stepPairMemory E (pairMemory E G S₀ x t) (x t) (x (t + 1)) (G.neighbors (t + 1)) := by rfl

/-- Trajectory active safe sets `𝒮_i(t)` starting at `S₀` and updated via `stepActiveSafeSet`. -/
noncomputable def activeSafeSet (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) :
    ℕ → I → Set (EuclideanSpace ℝ (Fin n_p))
  | 0 => S₀
  | t + 1 => stepActiveSafeSet E (pairMemory E G S₀ x (t + 1)) (x (t + 1)) (G.neighbors (t + 1))

@[simp, grind =] lemma activeSafeSet_zero (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) :
    activeSafeSet E G S₀ x 0 = S₀ := by rfl

@[simp, grind =] lemma activeSafeSet_succ (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (t : ℕ) :
    activeSafeSet E G S₀ x (t + 1) =
      stepActiveSafeSet E (pairMemory E G S₀ x (t + 1)) (x (t + 1)) (G.neighbors (t + 1)) := by rfl

/-- Uninitialized `t = 0` pairwise memory rule initializing separators only when `𝒢_i(0)` and
`𝒢_j(0)` are disjoint. -/
noncomputable def literalInitPairMemory (E : MultiAgentEnsemble I n_p)
    (x₀ : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (neigh₀ : I → Set I) (i j : I) :
    PairMemory n_p := by
  classical
  exact if j ∈ neigh₀ i ∧ Disjoint (generatedSafeSet E x₀ i) (generatedSafeSet E x₀ j) then
    .sep (newSeparator (generatedSafeSet E x₀ i) (generatedSafeSet E x₀ j))
  else .none

/-- Definitional unfolding of `literalInitPairMemory`. -/
theorem literalInitPairMemory_def (E : MultiAgentEnsemble I n_p)
    (x₀ : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (neigh₀ : I → Set I) (i j : I) :
    literalInitPairMemory E x₀ neigh₀ i j = by
      classical
      exact if j ∈ neigh₀ i ∧ Disjoint (generatedSafeSet E x₀ i) (generatedSafeSet E x₀ j) then
        .sep (newSeparator (generatedSafeSet E x₀ i) (generatedSafeSet E x₀ j))
      else .none := by rfl

/-- Literal one-step pairwise memory transition gating bootstrap initialization on
`j ∉ neighPrev i`. -/
noncomputable def literalStepPairMemory (E : MultiAgentEnsemble I n_p)
    (memPrev : I → I → PairMemory n_p)
    (xPrev xNext : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)))
    (neighPrev neighNext : I → Set I) (i j : I) : PairMemory n_p := by
  classical
  exact if j ∈ neighNext i then
    if Disjoint (generatedSafeSet E xNext i) (generatedSafeSet E xNext j) then
      .sep (newSeparator (generatedSafeSet E xNext i) (generatedSafeSet E xNext j))
    else
      match memPrev i j with
      | .none => if j ∉ neighPrev i then .boot (generatedSafeSet E xPrev i) else .none
      | .sep H => .sep H
      | .boot B => .boot B
  else .none

/-- Definitional unfolding of `literalStepPairMemory`. -/
theorem literalStepPairMemory_def (E : MultiAgentEnsemble I n_p)
    (memPrev : I → I → PairMemory n_p)
    (xPrev xNext : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)))
    (neighPrev neighNext : I → Set I) (i j : I) :
    literalStepPairMemory E memPrev xPrev xNext neighPrev neighNext i j = by
      classical
      exact if j ∈ neighNext i then
        if Disjoint (generatedSafeSet E xNext i) (generatedSafeSet E xNext j) then
          .sep (newSeparator (generatedSafeSet E xNext i) (generatedSafeSet E xNext j))
        else
          match memPrev i j with
          | .none => if j ∉ neighPrev i then .boot (generatedSafeSet E xPrev i) else .none
          | .sep H => .sep H
          | .boot B => .boot B
      else .none := by rfl

/-- Trajectory pairwise memory evolution under the literal uninitialized `t = 0` rule. -/
noncomputable def literalPairMemory (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) : ℕ → I → I → PairMemory n_p
  | 0 => literalInitPairMemory E (x 0) (G.neighbors 0)
  | t + 1 =>
    literalStepPairMemory E (literalPairMemory E G x t) (x t) (x (t + 1))
      (G.neighbors t) (G.neighbors (t + 1))

@[simp, grind =] lemma literalPairMemory_zero (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) :
    literalPairMemory E G x 0 = literalInitPairMemory E (x 0) (G.neighbors 0) := by rfl

@[simp, grind =] lemma literalPairMemory_succ (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (t : ℕ) :
    literalPairMemory E G x (t + 1) =
      literalStepPairMemory E (literalPairMemory E G x t) (x t) (x (t + 1))
        (G.neighbors t) (G.neighbors (t + 1)) := by rfl

/-- Trajectory active safe sets under `literalPairMemory`, starting at `S₀` at `t = 0`. -/
noncomputable def literalActiveSafeSet (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) :
    ℕ → I → Set (EuclideanSpace ℝ (Fin n_p))
  | 0 => S₀
  | t + 1 =>
    stepActiveSafeSet E (literalPairMemory E G x (t + 1)) (x (t + 1)) (G.neighbors (t + 1))

@[simp, grind =] lemma literalActiveSafeSet_zero (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) :
    literalActiveSafeSet E G S₀ x 0 = S₀ := by rfl

@[simp, grind =] lemma literalActiveSafeSet_succ (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (t : ℕ) :
    literalActiveSafeSet E G S₀ x (t + 1) =
      stepActiveSafeSet E (literalPairMemory E G x (t + 1)) (x (t + 1)) (G.neighbors (t + 1)) := by
  rfl

/-- At every step `t`, `pairMemory E G S₀ x t i j` equals `.none` if and only if `j` is not in
`G.neighbors t i`. -/
theorem pairMemory_eq_none_iff (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (t : ℕ) (i j : I) :
    pairMemory E G S₀ x t i j = .none ↔ j ∉ G.neighbors t i := by
  cases t with
  | zero =>
    rw [pairMemory_zero, initPairMemory_def]
    by_cases h₁ : j ∈ G.neighbors 0 i
    · by_cases h₂ : Disjoint (generatedSafeSet E (x 0) i) (generatedSafeSet E (x 0) j) <;>
        simp only [h₁, h₂, ↓reduceIte, not_true_eq_false, reduceCtorEq]
    · simp only [h₁, ↓reduceIte, not_false_eq_true]
  | succ t =>
    rw [pairMemory_succ, stepPairMemory_def]
    by_cases h₁ : j ∈ G.neighbors (t + 1) i
    · by_cases h₂ :
          Disjoint (generatedSafeSet E (x (t + 1)) i) (generatedSafeSet E (x (t + 1)) j)
      · simp only [h₁, h₂, ↓reduceIte, not_true_eq_false, reduceCtorEq]
      · cases pairMemory E G S₀ x t i j <;>
          simp only [h₁, h₂, ↓reduceIte, not_true_eq_false, reduceCtorEq]
    · simp only [h₁, ↓reduceIte, not_false_eq_true]

/-- Whenever all distinct pairs of initial generated safe sets `𝒢_i(0)` and `𝒢_j(0)` are disjoint,
`pairMemory` and `literalPairMemory` agree at every step `t : ℕ`. -/
theorem pairMemory_eq_literalPairMemory_of_initial_gen_disjoint
    (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)))
    (hDisj₀ : ∀ i j, i ≠ j → Disjoint (generatedSafeSet E (x 0) i) (generatedSafeSet E (x 0) j)) :
    ∀ t i j, pairMemory E G S₀ x t i j = literalPairMemory E G x t i j := by
  intro t
  induction t with
  | zero =>
    intro i j
    rw [pairMemory_zero, literalPairMemory_zero, initPairMemory_def, literalInitPairMemory_def]
    by_cases hj : j ∈ G.neighbors 0 i
    · have hd : Disjoint (generatedSafeSet E (x 0) i) (generatedSafeSet E (x 0) j) :=
        hDisj₀ i j (G.ne_of_mem hj).symm
      simp only [hj, hd, and_self, ↓reduceIte]
    · simp only [hj, false_and, ↓reduceIte]
  | succ t ih =>
    intro i j
    have hnone : pairMemory E G S₀ x t i j = .none ↔ j ∉ G.neighbors t i :=
      pairMemory_eq_none_iff E G S₀ x t i j
    rw [pairMemory_succ, literalPairMemory_succ, stepPairMemory_def, literalStepPairMemory_def,
      ← ih i j]
    by_cases h₁ : j ∈ G.neighbors (t + 1) i
    · by_cases h₂ :
          Disjoint (generatedSafeSet E (x (t + 1)) i) (generatedSafeSet E (x (t + 1)) j)
      · simp only [h₁, h₂, ↓reduceIte]
      · simp only [h₁, h₂, ↓reduceIte]
        cases hmem : pairMemory E G S₀ x t i j with
        | none =>
          have hj_not : j ∉ G.neighbors t i := hnone.mp hmem
          simp only [hj_not, not_false_eq_true, ↓reduceIte]
        | sep H => rfl
        | boot B => rfl
    · simp only [h₁, ↓reduceIte]

/-- Whenever all distinct pairs of initial generated safe sets `𝒢_i(0)` and `𝒢_j(0)` are disjoint,
`activeSafeSet` and `literalActiveSafeSet` coincide identically for all `t : ℕ` and all agents `i`.
-/
theorem activeSafeSet_eq_literalActiveSafeSet_of_initial_gen_disjoint
    (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)))
    (hDisj₀ : ∀ i j, i ≠ j → Disjoint (generatedSafeSet E (x 0) i) (generatedSafeSet E (x 0) j))
    (t : ℕ) (i : I) :
    activeSafeSet E G S₀ x t i = literalActiveSafeSet E G S₀ x t i := by
  cases t with
  | zero => rfl
  | succ t =>
    have hmem : pairMemory E G S₀ x (t + 1) = literalPairMemory E G x (t + 1) := by
      ext a b
      exact pairMemory_eq_literalPairMemory_of_initial_gen_disjoint E G S₀ x hDisj₀ (t + 1) a b
    rw [activeSafeSet_succ, literalActiveSafeSet_succ, hmem]

end SafeSetUpdateRules

/-! ### Safe-Set Containment, Pairwise Separation, and Step-Containment Bridge -/

section SafeSetSeparation

variable {I : Type*} {n_p : ℕ}

/-- Initial safe-set containment and separation condition at `t = 0`: every `S₀ i` is contained in
`𝒢_i(0)` and distinct agents have mutually disjoint initial active safe sets `S₀ i` and `S₀ j`. -/
def HasInitialSeparation (E : MultiAgentEnsemble I n_p)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x₀ : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) : Prop :=
  (∀ i, S₀ i ⊆ generatedSafeSet E x₀ i) ∧ ∀ i j, i ≠ j → Disjoint (S₀ i) (S₀ j)

/-- Definitional identity for `HasInitialSeparation`. -/
theorem hasInitialSeparation_def (E : MultiAgentEnsemble I n_p)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x₀ : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) :
    HasInitialSeparation E S₀ x₀ =
      ((∀ i, S₀ i ⊆ generatedSafeSet E x₀ i) ∧ ∀ i j, i ≠ j → Disjoint (S₀ i) (S₀ j)) := by rfl

@[simp, grind =]
lemma hasInitialSeparation_iff (E : MultiAgentEnsemble I n_p)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x₀ : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) :
    HasInitialSeparation E S₀ x₀ ↔
      (∀ i, S₀ i ⊆ generatedSafeSet E x₀ i) ∧ ∀ i j, i ≠ j → Disjoint (S₀ i) (S₀ j) := by rfl

/-- Initial local MPC feasibility and safe-set separation condition at `t = 0`: every agent `i`
admits a feasible local contingency MPC plan from `x₀ i` with active safe set `S₀ i` and Lyapunov
bound `jHat₀ i`, and `HasInitialSeparation E S₀ x₀` holds. -/
def HasInitialFeasibilityAndSeparation (E : MultiAgentEnsemble I n_p)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x₀ : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (jHat₀ : I → ℝ) : Prop :=
  (∀ i, ∃ plan : ContingencyMPCPlan (E.stateDim i) (E.inputDim i) E.nomHorizon E.contHorizon,
      IsFeasibleLocalMPC (E.agent i) (E.safeGen i) (E.costs i) (x₀ i) (S₀ i) (jHat₀ i) plan) ∧
    HasInitialSeparation E S₀ x₀

/-- Definitional identity for `HasInitialFeasibilityAndSeparation`. -/
theorem hasInitialFeasibilityAndSeparation_def (E : MultiAgentEnsemble I n_p)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x₀ : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (jHat₀ : I → ℝ) :
    HasInitialFeasibilityAndSeparation E S₀ x₀ jHat₀ =
      ((∀ i, ∃ plan : ContingencyMPCPlan (E.stateDim i) (E.inputDim i) E.nomHorizon E.contHorizon,
          IsFeasibleLocalMPC (E.agent i) (E.safeGen i) (E.costs i) (x₀ i) (S₀ i) (jHat₀ i) plan) ∧
        HasInitialSeparation E S₀ x₀) := by rfl

@[simp, grind =]
lemma hasInitialFeasibilityAndSeparation_iff (E : MultiAgentEnsemble I n_p)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x₀ : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (jHat₀ : I → ℝ) :
    HasInitialFeasibilityAndSeparation E S₀ x₀ jHat₀ ↔
      (∀ i, ∃ plan : ContingencyMPCPlan (E.stateDim i) (E.inputDim i) E.nomHorizon E.contHorizon,
          IsFeasibleLocalMPC (E.agent i) (E.safeGen i) (E.costs i) (x₀ i) (S₀ i) (jHat₀ i) plan) ∧
        HasInitialSeparation E S₀ x₀ := by rfl

private lemma subset_newSeparator_generatedSafeSet_left (E : MultiAgentEnsemble I n_p)
    (xSnap : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) {i j : I}
    (hDisj : Disjoint (generatedSafeSet E xSnap i) (generatedSafeSet E xSnap j)) :
    generatedSafeSet E xSnap i ⊆
      newSeparator (generatedSafeSet E xSnap i) (generatedSafeSet E xSnap j) :=
  subset_newSeparator_left
    ((E.safeGen i).nonempty_gen (xSnap i)) ((E.safeGen i).isCompact_gen (xSnap i))
    ((E.safeGen i).convex_gen (xSnap i)) ((E.safeGen j).nonempty_gen (xSnap j))
    ((E.safeGen j).isCompact_gen (xSnap j)) ((E.safeGen j).convex_gen (xSnap j)) hDisj

private lemma disjoint_newSeparator_generatedSafeSet (E : MultiAgentEnsemble I n_p)
    (xSnap : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (i j : I) :
    Disjoint (newSeparator (generatedSafeSet E xSnap i) (generatedSafeSet E xSnap j))
      (newSeparator (generatedSafeSet E xSnap j) (generatedSafeSet E xSnap i)) :=
  disjoint_newSeparator
    ((E.safeGen i).nonempty_gen (xSnap i)) ((E.safeGen i).isCompact_gen (xSnap i))
    ((E.safeGen i).convex_gen (xSnap i)) ((E.safeGen j).nonempty_gen (xSnap j))
    ((E.safeGen j).isCompact_gen (xSnap j)) ((E.safeGen j).convex_gen (xSnap j))

/-- When `𝒢_i(t^+)` and `𝒢_j(t^+)` are disjoint, `PairMemory.region` of `stepPairMemory` is
contained in the canonical separating halfspace `newSeparator 𝒢_i(t^+) 𝒢_j(t^+)`. -/
private lemma region_stepPairMemory_subset_newSeparator (E : MultiAgentEnsemble I n_p)
    (memCur : I → I → PairMemory n_p)
    (xCur xNext : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)))
    (neighNext : I → Set I) {i j : I}
    (hDisj : Disjoint (generatedSafeSet E xNext i) (generatedSafeSet E xNext j)) :
    PairMemory.region E xNext i (stepPairMemory E memCur xCur xNext neighNext i j) ⊆
      newSeparator (generatedSafeSet E xNext i) (generatedSafeSet E xNext j) := by
  rw [stepPairMemory_def]
  by_cases hj : j ∈ neighNext i
  · simp only [hj, hDisj, ↓reduceIte, PairMemory.region_sep]
    exact Set.Subset.rfl
  · simp only [hj, ↓reduceIte, PairMemory.region_none]
    exact subset_newSeparator_generatedSafeSet_left E xNext hDisj

/-- When `j ∈ neighNext i` and `𝒢_i(t^+)` overlaps `𝒢_j(t^+)`, `stepPairMemory` preserves the
effective pairwise region `PairMemory.region` from `xCur` to `xNext` and coincides with
`PairMemory.storedSet`. -/
private lemma storedSet_and_region_stepPairMemory_of_not_disjoint (E : MultiAgentEnsemble I n_p)
    (memCur : I → I → PairMemory n_p)
    (xCur xNext : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)))
    (neighNext : I → Set I) {i j : I} (hj : j ∈ neighNext i)
    (hNotDisj : ¬ Disjoint (generatedSafeSet E xNext i) (generatedSafeSet E xNext j)) :
    (stepPairMemory E memCur xCur xNext neighNext i j).storedSet =
        PairMemory.region E xCur i (memCur i j) ∧
      PairMemory.region E xNext i (stepPairMemory E memCur xCur xNext neighNext i j) =
        PairMemory.region E xCur i (memCur i j) := by
  rw [stepPairMemory_def]
  simp only [hj, hNotDisj, ↓reduceIte]
  cases memCur i j <;>
    simp only [PairMemory.storedSet_boot, PairMemory.storedSet_sep, PairMemory.region_none,
      PairMemory.region_sep, PairMemory.region_boot, and_self]

/-- Base-case invariant at `t = 0`: under `HasInitialSeparation` and `HasStepSensingCompleteness` at
`t = 0`, `initPairMemory` satisfies active safe-set region containment and mutual region
disjointness across all distinct agent pairs. -/
theorem initPairMemory_invariant (E : MultiAgentEnsemble I n_p)
    {S₀ : I → Set (EuclideanSpace ℝ (Fin n_p))}
    {x₀ : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))} {neigh₀ : I → Set I}
    (hInit : HasInitialSeparation E S₀ x₀)
    (hSense₀ : HasStepSensingCompleteness E neigh₀ x₀) :
    (∀ i, S₀ i ⊆ generatedSafeSet E x₀ i) ∧
      (∀ i j, i ≠ j → S₀ i ⊆ PairMemory.region E x₀ i (initPairMemory E S₀ x₀ neigh₀ i j)) ∧
      (∀ i j, i ≠ j →
        Disjoint (PairMemory.region E x₀ i (initPairMemory E S₀ x₀ neigh₀ i j))
          (PairMemory.region E x₀ j (initPairMemory E S₀ x₀ neigh₀ j i))) := by
  refine ⟨hInit.1, ?_, ?_⟩
  · intro i j _
    rw [initPairMemory_def]
    by_cases hj : j ∈ neigh₀ i
    · by_cases hDisj : Disjoint (generatedSafeSet E x₀ i) (generatedSafeSet E x₀ j)
      · simp only [hj, hDisj, ↓reduceIte, PairMemory.region_sep]
        exact (hInit.1 i).trans (subset_newSeparator_generatedSafeSet_left E x₀ hDisj)
      · simp only [hj, hDisj, ↓reduceIte, PairMemory.region_boot]
        exact Set.Subset.rfl
    · simp only [hj, ↓reduceIte, PairMemory.region_none]
      exact hInit.1 i
  · intro i j hij
    by_cases hDisj : Disjoint (generatedSafeSet E x₀ i) (generatedSafeSet E x₀ j)
    · have hsub_i :
          PairMemory.region E x₀ i (initPairMemory E S₀ x₀ neigh₀ i j) ⊆
            newSeparator (generatedSafeSet E x₀ i) (generatedSafeSet E x₀ j) := by
        rw [initPairMemory_def]
        by_cases hj : j ∈ neigh₀ i
        · simp only [hj, hDisj, ↓reduceIte, PairMemory.region_sep]
          exact Set.Subset.rfl
        · simp only [hj, ↓reduceIte, PairMemory.region_none]
          exact subset_newSeparator_generatedSafeSet_left E x₀ hDisj
      have hsub_j :
          PairMemory.region E x₀ j (initPairMemory E S₀ x₀ neigh₀ j i) ⊆
            newSeparator (generatedSafeSet E x₀ j) (generatedSafeSet E x₀ i) := by
        rw [initPairMemory_def]
        by_cases hi : i ∈ neigh₀ j
        · simp only [hi, hDisj.symm, ↓reduceIte, PairMemory.region_sep]
          exact Set.Subset.rfl
        · simp only [hi, ↓reduceIte, PairMemory.region_none]
          exact subset_newSeparator_generatedSafeSet_left E x₀ hDisj.symm
      exact Disjoint.mono hsub_i hsub_j (disjoint_newSeparator_generatedSafeSet E x₀ i j)
    · have hOv : (generatedSafeSet E x₀ i ∩ generatedSafeSet E x₀ j).Nonempty :=
        Set.not_disjoint_iff_nonempty_inter.mp hDisj
      obtain ⟨hj_in, hi_in⟩ := hSense₀ i j hij hOv
      have hDisj_symm : ¬ Disjoint (generatedSafeSet E x₀ j) (generatedSafeSet E x₀ i) :=
        fun h ↦ hDisj h.symm
      rw [initPairMemory_def, initPairMemory_def]
      simp only [hj_in, hi_in, hDisj, hDisj_symm, ↓reduceIte, PairMemory.region_boot]
      exact hInit.2 i j hij

/-- Causal one-step invariant for `stepPairMemory` and `stepActiveSafeSet`: preserves generated
safe-set containment, pairwise region containment, mutual pairwise region disjointness, and mutual
active safe-set disjointness under single-step sensing completeness. -/
theorem stepActiveSafeSet_invariant (E : MultiAgentEnsemble I n_p)
    {memCur : I → I → PairMemory n_p}
    {xCur xNext : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))} {neighNext : I → Set I}
    (hDisjReg : ∀ i j, i ≠ j →
      Disjoint (PairMemory.region E xCur i (memCur i j))
        (PairMemory.region E xCur j (memCur j i)))
    (hSense : HasStepSensingCompleteness E neighNext xNext) :
    let memNext := stepPairMemory E memCur xCur xNext neighNext
    let SNext := stepActiveSafeSet E memNext xNext neighNext
    (∀ i, SNext i ⊆ generatedSafeSet E xNext i) ∧
      (∀ i j, i ≠ j → SNext i ⊆ PairMemory.region E xNext i (memNext i j)) ∧
      (∀ i j, i ≠ j →
        Disjoint (PairMemory.region E xNext i (memNext i j))
          (PairMemory.region E xNext j (memNext j i))) ∧
      (∀ i j, i ≠ j → Disjoint (SNext i) (SNext j)) := by
  let memNext := stepPairMemory E memCur xCur xNext neighNext
  let SNext := stepActiveSafeSet E memNext xNext neighNext
  have hGen : ∀ i, SNext i ⊆ generatedSafeSet E xNext i :=
    fun i ↦ stepActiveSafeSet_subset_generatedSafeSet E memNext xNext neighNext i
  have hRegSub : ∀ i j, i ≠ j → SNext i ⊆ PairMemory.region E xNext i (memNext i j) := by
    intro i j _
    by_cases hj : j ∈ neighNext i
    · by_cases hDisj : Disjoint (generatedSafeSet E xNext i) (generatedSafeSet E xNext j)
      · have hmem_eq :
            memNext i j =
              .sep (newSeparator (generatedSafeSet E xNext i) (generatedSafeSet E xNext j)) := by
          dsimp only [memNext]
          rw [stepPairMemory_def]
          simp only [hj, hDisj, ↓reduceIte]
        rw [hmem_eq, PairMemory.region_sep]
        exact (hGen i).trans (subset_newSeparator_generatedSafeSet_left E xNext hDisj)
      · have hOv : (generatedSafeSet E xNext i ∩ generatedSafeSet E xNext j).Nonempty :=
          Set.not_disjoint_iff_nonempty_inter.mp hDisj
        have hj_ov : j ∈ overlappingNeighbors E (neighNext i) xNext i := ⟨hj, hOv⟩
        intro p hp
        rw [mem_stepActiveSafeSet_iff] at hp
        have hcases :
            (∃ H, memNext i j = .sep H) ∨ (∃ B, memNext i j = .boot B) := by
          dsimp only [memNext]
          rw [stepPairMemory_def]
          simp only [hj, hDisj, ↓reduceIte]
          cases memCur i j with
          | none => exact Or.inr ⟨_, rfl⟩
          | sep H => exact Or.inl ⟨H, rfl⟩
          | boot B => exact Or.inr ⟨B, rfl⟩
        rcases hcases with ⟨H, hH⟩ | ⟨B, hB⟩
        · have hpH := hp.2.1 j ⟨hj_ov, ⟨H, hH⟩⟩
          simpa only [hH, PairMemory.storedSet_sep, PairMemory.region_sep] using hpH
        · have hpB := hp.2.2 j ⟨hj_ov, ⟨B, hB⟩⟩
          simpa only [hB, PairMemory.storedSet_boot, PairMemory.region_boot] using hpB
    · have hmem_eq : memNext i j = .none := by
        dsimp only [memNext]
        rw [stepPairMemory_def]
        simp only [hj, ↓reduceIte]
      rw [hmem_eq, PairMemory.region_none]
      exact hGen i
  have hRegDisj :
      ∀ i j, i ≠ j →
        Disjoint (PairMemory.region E xNext i (memNext i j))
          (PairMemory.region E xNext j (memNext j i)) := by
    intro i j hij
    by_cases hDisj : Disjoint (generatedSafeSet E xNext i) (generatedSafeSet E xNext j)
    · exact Disjoint.mono
        (region_stepPairMemory_subset_newSeparator E memCur xCur xNext neighNext hDisj)
        (region_stepPairMemory_subset_newSeparator E memCur xCur xNext neighNext hDisj.symm)
        (disjoint_newSeparator_generatedSafeSet E xNext i j)
    · have hOv : (generatedSafeSet E xNext i ∩ generatedSafeSet E xNext j).Nonempty :=
        Set.not_disjoint_iff_nonempty_inter.mp hDisj
      obtain ⟨hj_in, hi_in⟩ := hSense i j hij hOv
      have hDisj_symm : ¬ Disjoint (generatedSafeSet E xNext j) (generatedSafeSet E xNext i) :=
        fun h ↦ hDisj h.symm
      have hreg_i :=
        (storedSet_and_region_stepPairMemory_of_not_disjoint E memCur xCur xNext neighNext
          hj_in hDisj).2
      have hreg_j :=
        (storedSet_and_region_stepPairMemory_of_not_disjoint E memCur xCur xNext neighNext
          hi_in hDisj_symm).2
      dsimp only [memNext]
      rw [hreg_i, hreg_j]
      exact hDisjReg i j hij
  refine ⟨hGen, hRegSub, hRegDisj, ?_⟩
  intro i j hij
  exact Disjoint.mono (hRegSub i j hij) (hRegSub j i hij.symm) (hRegDisj i j hij)

/-- One-step containment bridge for recursive feasibility: if every pairwise region at `xCur`
contains `SCur i` and sensing neighborhoods are irreflexive, then any set
`B ⊆ generatedSafeSet E xNext i` satisfying `B ⊆ SCur i` remains contained in the updated active
safe set `stepActiveSafeSet`. -/
theorem subset_stepActiveSafeSet (E : MultiAgentEnsemble I n_p)
    {SCur : I → Set (EuclideanSpace ℝ (Fin n_p))} {memCur : I → I → PairMemory n_p}
    {xCur xNext : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))} {neighNext : I → Set I}
    (hSubReg : ∀ i j, i ≠ j → SCur i ⊆ PairMemory.region E xCur i (memCur i j))
    (hNoSelf : ∀ i, i ∉ neighNext i) {i : I} {B : Set (EuclideanSpace ℝ (Fin n_p))}
    (hBGen : B ⊆ generatedSafeSet E xNext i) (hBSCur : B ⊆ SCur i) :
    B ⊆ stepActiveSafeSet E (stepPairMemory E memCur xCur xNext neighNext) xNext neighNext i := by
  have hmem_stored :
      ∀ {j : I}, j ∈ overlappingNeighbors E (neighNext i) xNext i →
        B ⊆ (stepPairMemory E memCur xCur xNext neighNext i j).storedSet := by
    intro j ⟨hj_in, hOv⟩
    have hij : i ≠ j := fun h ↦ hNoSelf i (h ▸ hj_in)
    have hNotDisj : ¬ Disjoint (generatedSafeSet E xNext i) (generatedSafeSet E xNext j) :=
      Set.not_disjoint_iff_nonempty_inter.mpr hOv
    rw [(storedSet_and_region_stepPairMemory_of_not_disjoint E memCur xCur xNext neighNext
      hj_in hNotDisj).1]
    exact hBSCur.trans (hSubReg i j hij)
  intro p hp
  rw [mem_stepActiveSafeSet_iff]
  exact ⟨hBGen hp, fun j hj ↦ hmem_stored hj.1 hp, fun j hj ↦ hmem_stored hj.1 hp⟩

/-- Full trajectory invariant for `pairMemory` and `activeSafeSet` across all discrete steps
`t : ℕ` under `HasInitialSeparation` and `HasSensingCompleteness`. -/
theorem activeSafeSet_region_invariant (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)))
    (hInit : HasInitialSeparation E S₀ (x 0))
    (hSense : HasSensingCompleteness E G x) (t : ℕ) :
    (∀ i, activeSafeSet E G S₀ x t i ⊆ generatedSafeSet E (x t) i) ∧
      (∀ i j, i ≠ j →
        activeSafeSet E G S₀ x t i ⊆
          PairMemory.region E (x t) i (pairMemory E G S₀ x t i j)) ∧
      (∀ i j, i ≠ j →
        Disjoint (PairMemory.region E (x t) i (pairMemory E G S₀ x t i j))
          (PairMemory.region E (x t) j (pairMemory E G S₀ x t j i))) ∧
      (∀ i j, i ≠ j →
        Disjoint (activeSafeSet E G S₀ x t i) (activeSafeSet E G S₀ x t j)) := by
  induction t with
  | zero =>
    obtain ⟨hGen₀, hSubReg₀, hDisjReg₀⟩ :=
      initPairMemory_invariant E hInit ((hasSensingCompleteness_iff_forall_step E G x).mp hSense 0)
    exact ⟨hGen₀, hSubReg₀, hDisjReg₀, hInit.2⟩
  | succ t ih =>
    simpa only [activeSafeSet_succ, pairMemory_succ] using
      stepActiveSafeSet_invariant E ih.2.2.1
        ((hasSensingCompleteness_iff_forall_step E G x).mp hSense (t + 1))

/-- Safe-set containment and pairwise separation across all discrete steps `t : ℕ` assuming initial
safe-set containment and separation (`HasInitialSeparation`) and sensing completeness. -/
theorem safe_set_containment_and_separation_of_initial_separation
    (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)))
    (hInit : HasInitialSeparation E S₀ (x 0))
    (hSense : HasSensingCompleteness E G x) (t : ℕ) :
    (∀ i, activeSafeSet E G S₀ x t i ⊆ generatedSafeSet E (x t) i) ∧
      ∀ i j, i ≠ j → Disjoint (activeSafeSet E G S₀ x t i) (activeSafeSet E G S₀ x t j) := by
  have hInv := activeSafeSet_region_invariant E G S₀ x hInit hSense t
  exact ⟨hInv.1, hInv.2.2.2⟩

/-- Safe-set containment and pairwise separation across all discrete steps `t : ℕ` under initial
feasibility and separation (`HasInitialFeasibilityAndSeparation`) and sensing completeness
(`HasSensingCompleteness`). -/
theorem safe_set_containment_and_separation
    (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i))) (jHat₀ : I → ℝ)
    (hInit : HasInitialFeasibilityAndSeparation E S₀ (x 0) jHat₀)
    (hSense : HasSensingCompleteness E G x) (t : ℕ) :
    (∀ i, activeSafeSet E G S₀ x t i ⊆ generatedSafeSet E (x t) i) ∧
      ∀ i j, i ≠ j → Disjoint (activeSafeSet E G S₀ x t i) (activeSafeSet E G S₀ x t j) :=
  safe_set_containment_and_separation_of_initial_separation E G S₀ x hInit.2 hSense t

/-- Safe-set containment and pairwise separation for `literalActiveSafeSet` across all `t : ℕ`
whenever initial generated safe sets `𝒢_i(0)` and `𝒢_j(0)` are pairwise disjoint for `i ≠ j`. -/
theorem literal_safe_set_containment_and_separation_of_initial_gen_disjoint
    (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)))
    (hInit : HasInitialSeparation E S₀ (x 0))
    (hDisj₀ : ∀ i j, i ≠ j → Disjoint (generatedSafeSet E (x 0) i) (generatedSafeSet E (x 0) j))
    (hSense : HasSensingCompleteness E G x) (t : ℕ) :
    (∀ i, literalActiveSafeSet E G S₀ x t i ⊆ generatedSafeSet E (x t) i) ∧
      ∀ i j, i ≠ j →
        Disjoint (literalActiveSafeSet E G S₀ x t i) (literalActiveSafeSet E G S₀ x t j) := by
  have heq : ∀ i, activeSafeSet E G S₀ x t i = literalActiveSafeSet E G S₀ x t i :=
    activeSafeSet_eq_literalActiveSafeSet_of_initial_gen_disjoint E G S₀ x hDisj₀ t
  obtain ⟨hSub, hDisj⟩ :=
    safe_set_containment_and_separation_of_initial_separation E G S₀ x hInit hSense t
  exact ⟨fun i ↦ heq i ▸ hSub i, fun i j hij ↦ heq i ▸ heq j ▸ hDisj i j hij⟩

/-- Trajectory step-containment bridge at time `t → t + 1`: under `HasInitialSeparation` and
`HasSensingCompleteness`, any subset `B ⊆ generatedSafeSet E (x (t + 1)) i` that is also contained
in `activeSafeSet E G S₀ x t i` remains contained in `activeSafeSet E G S₀ x (t + 1) i`. -/
theorem subset_activeSafeSet_succ (E : MultiAgentEnsemble I n_p) (G : SensingGraph I)
    (S₀ : I → Set (EuclideanSpace ℝ (Fin n_p)))
    (x : ℕ → ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)))
    (hInit : HasInitialSeparation E S₀ (x 0))
    (hSense : HasSensingCompleteness E G x)
    {t : ℕ} {i : I} {B : Set (EuclideanSpace ℝ (Fin n_p))}
    (hBGen : B ⊆ generatedSafeSet E (x (t + 1)) i)
    (hBS : B ⊆ activeSafeSet E G S₀ x t i) :
    B ⊆ activeSafeSet E G S₀ x (t + 1) i := by
  have hInv := activeSafeSet_region_invariant E G S₀ x hInit hSense t
  rw [activeSafeSet_succ, pairMemory_succ]
  exact subset_stepActiveSafeSet E hInv.2.1 (G.not_mem_self (t + 1)) hBGen hBS

end SafeSetSeparation

/-! ### Boundary Witness for Uninitialized Initial Generated-Set Overlap -/

section InitialOverlapCounterexample

private noncomputable def axisVec (a : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, 0]

@[simp] private lemma axisVec_zero_coord (a : ℝ) : axisVec a 0 = a := by rfl
@[simp] private lemma axisVec_one_coord (a : ℝ) : axisVec a 1 = 0 := by rfl

private lemma axisVec_zero : axisVec 0 = 0 := by ext j; fin_cases j <;> simp [axisVec]
private lemma axisVec_add (a b : ℝ) : axisVec a + axisVec b = axisVec (a + b) := by
  ext j; fin_cases j <;> simp [axisVec]
private lemma axisVec_sub (a b : ℝ) : axisVec a - axisVec b = axisVec (a - b) := by
  ext j; fin_cases j <;> simp [axisVec]

private lemma norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

@[simp] private lemma norm_axisVec (a : ℝ) : ‖axisVec a‖ = |a| :=
  (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (by rw [norm_sq_fin2, sq_abs]; simp)

private lemma dist_axisVec (a b : ℝ) : dist (axisVec a) (axisVec b) = |a - b| := by
  rw [dist_eq_norm, axisVec_sub, norm_axisVec]

private lemma abs_coord_zero_le_norm (v : EuclideanSpace ℝ (Fin 2)) : |v 0| ≤ ‖v‖ :=
  (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
    (by rw [sq_abs, norm_sq_fin2]; linarith [sq_nonneg (v 1)])

private def agentSign (i : Fin 2) : ℝ := if i = 0 then -1 else 1
@[simp] private lemma agentSign_zero : agentSign 0 = -1 := rfl
@[simp] private lemma agentSign_one : agentSign 1 = 1 := rfl

private lemma ball_axisVec_subset_halfspace (i : Fin 2) {c : ℝ} (hc : 1 / 2 ≤ c) :
    ∀ p ∈ Metric.closedBall (axisVec (c * agentSign i)) (2 / 5),
      1 / 10 ≤ agentSign i * p 0 := by
  intro p hp
  have hnorm : ‖p - axisVec (c * agentSign i)‖ ≤ 2 / 5 := by
    rwa [Metric.mem_closedBall, dist_eq_norm] at hp
  have hcoord : |p 0 - c * agentSign i| ≤ 2 / 5 := (abs_coord_zero_le_norm _).trans hnorm
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · simp only [agentSign_zero] at hcoord ⊢
    linarith [(abs_le.mp hcoord).2]
  · simp only [agentSign_one] at hcoord ⊢
    linarith [(abs_le.mp hcoord).1]

private noncomputable abbrev ceAgent : DiscreteAgent 2 2 2 :=
  { dynamics := fun z v ↦ z + v, posMap := LinearMap.id, stateSet := Set.univ,
    inputSet := Metric.closedBall 0 1, bodyRadius := 2 / 5, bodyRadius_pos := by norm_num,
    refState := 0 }

private noncomputable def ceGen : SafeSetGenerator 2 2 :=
  closedBallSafeSetGenerator LinearMap.id (fun _ ↦ 2) (fun _ ↦ by norm_num)

private noncomputable abbrev ceCosts : AgentCosts 2 2 :=
  { nomStageCost := fun _ _ ↦ 0, nomTermCost := fun z zRef ↦ ‖z - zRef‖ ^ 2,
    contStageCost := fun dx du ↦ ‖dx‖ ^ 2 + ‖du‖ ^ 2,
    contOffsetCost := fun xBar xRef ↦ 4 * ‖xBar - xRef‖ ^ 2, offsetWeight := 1 }

private noncomputable abbrev ceEnsemble : MultiAgentEnsemble (Fin 2) 2 :=
  { stateDim := fun _ ↦ 2, inputDim := fun _ ↦ 2, agent := fun _ ↦ ceAgent,
    safeGen := fun _ ↦ ceGen, costs := fun _ ↦ ceCosts, nomHorizon := 1, contHorizon := 1,
    nomHorizon_pos := Nat.one_pos, contHorizon_pos := Nat.one_pos }

private noncomputable def ceInitSafeSet (i : Fin 2) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (axisVec (agentSign i)) 2 ∩ {p | 1 / 10 ≤ agentSign i * p 0}

private noncomputable abbrev ceTraj :
    ℕ → ∀ i : Fin 2, EuclideanSpace ℝ (Fin (ceEnsemble.stateDim i))
  | 0, i => axisVec (agentSign i)
  | 1, i => axisVec (agentSign i / 2)
  | _ + 2, _ => 0

private noncomputable abbrev ceInput (i : Fin 2) :
    ℕ → EuclideanSpace ℝ (Fin (ceEnsemble.inputDim i))
  | 0 => axisVec (-(agentSign i / 2))
  | 1 => axisVec (-(agentSign i / 2))
  | _ + 2 => 0

private noncomputable abbrev ceCPlan₀ (i : Fin 2) : ContingencyPlan 2 2 1 :=
  { contState := ![axisVec (agentSign i), axisVec (agentSign i / 2)],
    contInput := fun _ ↦ axisVec (-(agentSign i / 2)),
    termState := axisVec (agentSign i / 2), termInput := 0 }

private noncomputable abbrev ceCPlan₁ (i : Fin 2) : ContingencyPlan 2 2 1 :=
  { contState := ![axisVec (agentSign i / 2), 0],
    contInput := fun _ ↦ axisVec (-(agentSign i / 2)), termState := 0, termInput := 0 }

private noncomputable abbrev cePlan₀ (i : Fin 2) :
    ContingencyMPCPlan (ceEnsemble.stateDim i) (ceEnsemble.inputDim i) 1 1 :=
  nominalCompletion 1 (ceCPlan₀ i)

private noncomputable abbrev cePlan₁ (i : Fin 2) :
    ContingencyMPCPlan (ceEnsemble.stateDim i) (ceEnsemble.inputDim i) 1 1 :=
  nominalCompletion 1 (ceCPlan₁ i)

private noncomputable abbrev ceGraph : SensingGraph (Fin 2) :=
  rangeSensingGraph ceEnsemble ceTraj 4

private lemma ce_generatedSafeSet (t : ℕ) (i : Fin 2) :
    generatedSafeSet ceEnsemble (ceTraj t) i = Metric.closedBall (ceTraj t i) 2 := by
  rw [generatedSafeSet_apply]
  change ceGen.gen (ceTraj t i) = Metric.closedBall (ceTraj t i) 2
  rw [ceGen, closedBallSafeSetGenerator_gen]; rfl

private lemma ce_input_half_mem (i : Fin 2) :
    axisVec (-(agentSign i / 2)) ∈ ceAgent.inputSet := by
  change dist (axisVec (-(agentSign i / 2))) 0 ≤ 1
  rw [← axisVec_zero, dist_axisVec]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> norm_num

private lemma ce_input_zero_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ceAgent.inputSet :=
  Metric.mem_closedBall_self (by norm_num)

private lemma ce_cFeas₀ (i : Fin 2) :
    IsFeasibleContingencyPlan ceAgent ceGen ceCosts (axisVec (agentSign i))
      (ceInitSafeSet i) 10 (ceCPlan₀ i) := by
  have hBall_start : Metric.closedBall (axisVec (agentSign i)) (2 / 5) ⊆ ceInitSafeSet i :=
    fun p hp ↦ ⟨Metric.closedBall_subset_closedBall (by norm_num) hp,
      ball_axisVec_subset_halfspace i (c := 1) (by norm_num) p (by simpa using hp)⟩
  have hBall_half : Metric.closedBall (axisVec (agentSign i / 2)) (2 / 5) ⊆ ceInitSafeSet i := by
    intro p hp
    have hsub : Metric.closedBall (axisVec (agentSign i / 2)) (2 / 5) ⊆
        Metric.closedBall (axisVec (agentSign i)) 2 := by
      apply closedBall_subset_closedBall; rw [dist_axisVec]
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> norm_num
    refine ⟨hsub hp, ball_axisVec_subset_halfspace i (c := 1 / 2) le_rfl p ?_⟩
    simpa [div_eq_inv_mul, mul_comm] using hp
  rw [isFeasibleContingencyPlan_def]
  refine ⟨rfl, ?_, fun _ ↦ ⟨trivial, ce_input_half_mem i⟩, ?_, rfl, ?_, ?_, ?_⟩
  · intro k; fin_cases k
    change axisVec (agentSign i / 2) = axisVec (agentSign i) + axisVec (-(agentSign i / 2))
    rw [axisVec_add]; congr 1; ring
  · intro k; fin_cases k
    · exact hBall_start
    · exact hBall_half
  · rw [DiscreteAgent.isAdmissibleSafeEquilibrium_iff]
    exact ⟨trivial, ce_input_zero_mem, add_zero _, hBall_half⟩
  · intro k ℓ hkℓ
    rw [ceGen, closedBallSafeSetGenerator_gen]
    fin_cases k <;> fin_cases ℓ
    · exact Metric.closedBall_subset_closedBall (by norm_num)
    · apply closedBall_subset_closedBall
      change dist (axisVec (agentSign i / 2)) (axisVec (agentSign i)) + 2 / 5 ≤ 2
      rw [dist_axisVec]
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> norm_num
    · exact absurd hkℓ (by decide)
    · exact Metric.closedBall_subset_closedBall (by norm_num)
  · rw [contingencyCost_apply, Fin.sum_univ_one]
    change (‖axisVec (agentSign i) - axisVec (agentSign i / 2)‖ ^ 2 +
        ‖axisVec (-(agentSign i / 2)) - 0‖ ^ 2) +
      4 * ‖axisVec (agentSign i / 2) - 0‖ ^ 2 ≤ 10
    rw [sub_zero, sub_zero, axisVec_sub]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> norm_num

private lemma ce_opt₀ (i : Fin 2) :
    IsOptimalLocalMPC (ceEnsemble.agent i) (ceEnsemble.safeGen i) (ceEnsemble.costs i)
      (ceTraj 0 i) (literalActiveSafeSet ceEnsemble ceGraph ceInitSafeSet ceTraj 0 i) 10
      (cePlan₀ i) ∧
      ceInput i 0 = (cePlan₀ i).nomInput ⟨0, ceEnsemble.nomHorizon_pos⟩ := by
  rw [isOptimalLocalMPC_iff, literalActiveSafeSet_zero]
  refine ⟨⟨isFeasibleLocalMPC_nominalCompletion 1 (ce_cFeas₀ i), fun z hz ↦ ?_⟩,
    by simp [nominalCompletion_nomInput]⟩
  change localObjective ceAgent ceCosts (cePlan₀ i) ≤ localObjective ceAgent ceCosts z
  rw [Set.mem_ofPred_eq] at hz
  have hz_step := dynamics_first_input_eq_contState_one hz Nat.one_pos Nat.one_pos
  rw [isFeasibleLocalMPC_def] at hz
  have hzc := hz.2.2.2.2
  rw [isFeasibleContingencyPlan_def] at hzc
  have hzeq := hzc.2.2.2.2.2.1
  rw [DiscreteAgent.isAdmissibleSafeEquilibrium_iff, ContingencyMPCPlan.toContingencyPlan_termState]
    at hzeq
  have hplan_val : localObjective ceAgent ceCosts (cePlan₀ i) = 5 / 4 := by
    have hnc_term : (cePlan₀ i).termState = (ceCPlan₀ i).termState := by
      rw [← ContingencyMPCPlan.toContingencyPlan_termState, nominalCompletion_toContingencyPlan]
    have hnc_last : (cePlan₀ i).nomState (Fin.last 1) = axisVec (agentSign i / 2) := by
      rw [nominalCompletion_nomState]; simp [Fin.last]
    rw [localObjective_apply, Fin.sum_univ_one, hnc_last, hnc_term]
    change 0 + ‖axisVec (agentSign i / 2) - 0‖ ^ 2 +
      1 * (4 * ‖axisVec (agentSign i / 2) - 0‖ ^ 2) = 5 / 4
    rw [sub_zero]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> norm_num
  have hnom_eq_term : z.nomState (Fin.last 1) = z.termState := by
    have hterm := hzc.2.2.2.2.1
    rw [ContingencyMPCPlan.toContingencyPlan_contState,
      ContingencyMPCPlan.toContingencyPlan_termState] at hterm
    change z.nomState (0 : Fin 1).succ = z.termState
    rw [hz.2.2.1 0]
    change ceAgent.dynamics (z.nomState 0) (z.nomInput ⟨0, Nat.one_pos⟩) = z.termState
    rw [hz.1]; exact hz_step.trans hterm
  let q : EuclideanSpace ℝ (Fin 2) := z.termState - axisVec ((2 / 5) * agentSign i)
  have hq_ball : q ∈ Metric.closedBall z.termState (2 / 5) := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_axisVec]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> norm_num
  have hq_half : 1 / 10 ≤ agentSign i * (z.termState 0 - (2 / 5) * agentSign i) :=
    (hzeq.2.2.2 hq_ball).2
  have hterm_sq : 1 / 4 ≤ ‖z.termState‖ ^ 2 := by
    rw [norm_sq_fin2]
    have h0_sq : 1 / 4 ≤ z.termState 0 ^ 2 := by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simp only [agentSign_zero] at hq_half; nlinarith
      · simp only [agentSign_one] at hq_half; nlinarith
    linarith [sq_nonneg (z.termState 1)]
  rw [hplan_val, localObjective_apply, Fin.sum_univ_one, hnom_eq_term]
  change 5 / 4 ≤ 0 + ‖z.termState - 0‖ ^ 2 + 1 * (4 * ‖z.termState - 0‖ ^ 2)
  rw [sub_zero]; linarith

private lemma ce_zero_mem_gen (t : ℕ) (i : Fin 2) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ generatedSafeSet ceEnsemble (ceTraj t) i := by
  rw [ce_generatedSafeSet t i, Metric.mem_closedBall]
  match t with
  | 0 =>
    change dist (0 : EuclideanSpace ℝ (Fin 2)) (axisVec (agentSign i)) ≤ 2
    rw [← axisVec_zero, dist_axisVec]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> norm_num
  | 1 =>
    change dist (0 : EuclideanSpace ℝ (Fin 2)) (axisVec (agentSign i / 2)) ≤ 2
    rw [← axisVec_zero, dist_axisVec]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> norm_num
  | _ + 2 =>
    change dist (0 : EuclideanSpace ℝ (Fin 2)) 0 ≤ 2; norm_num

private lemma ce_not_disjoint_gen (t : ℕ) (i j : Fin 2) :
    ¬ Disjoint (generatedSafeSet ceEnsemble (ceTraj t) i)
      (generatedSafeSet ceEnsemble (ceTraj t) j) :=
  Set.not_disjoint_iff_nonempty_inter.mpr ⟨0, ce_zero_mem_gen t i, ce_zero_mem_gen t j⟩

private lemma ce_litSet₁ (i : Fin 2) :
    literalActiveSafeSet ceEnsemble ceGraph ceInitSafeSet ceTraj 1 i =
      Metric.closedBall (axisVec (agentSign i / 2)) 2 := by
  have hNeigh₀ : ∀ {a b : Fin 2}, a ≠ b → b ∈ ceGraph.neighbors 0 a := by
    intro a b hab; refine ⟨hab.symm, ?_⟩
    change dist (axisVec (agentSign a)) (axisVec (agentSign b)) ≤ 4
    rw [dist_axisVec]
    rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;> norm_num
  have hLitMem₀ : ∀ a b : Fin 2, literalPairMemory ceEnsemble ceGraph ceTraj 0 a b = .none := by
    intro a b; rw [literalPairMemory_zero, literalInitPairMemory_def]
    simp only [ce_not_disjoint_gen 0 a b, and_false, ↓reduceIte]
  have hLitMem₁ : ∀ a b : Fin 2, literalPairMemory ceEnsemble ceGraph ceTraj 1 a b = .none := by
    intro a b; rw [literalPairMemory_succ, literalStepPairMemory_def, hLitMem₀ a b]
    by_cases hab : a = b
    · subst hab
      have hnot : a ∉ ceGraph.neighbors 1 a := ceGraph.not_mem_self 1 a
      simp only [hnot, ↓reduceIte]
    · by_cases hb1 : b ∈ ceGraph.neighbors 1 a
      · have hb0 : b ∈ ceGraph.neighbors 0 a := hNeigh₀ hab
        simp only [hb1, ce_not_disjoint_gen 1 a b, hb0, not_true_eq_false, ↓reduceIte]
      · simp only [hb1, ↓reduceIte]
  ext p
  rw [literalActiveSafeSet_succ, mem_stepActiveSafeSet_iff, ce_generatedSafeSet 1 i]
  refine ⟨fun hp ↦ hp.1, fun hp ↦ ⟨hp, ?_, ?_⟩⟩
  · intro j hj; rcases hj.2 with ⟨H, hH⟩; rw [hLitMem₁ i j] at hH; cases hH
  · intro j hj; rcases hj.2 with ⟨B, hB⟩; rw [hLitMem₁ i j] at hB; cases hB

private lemma ce_opt₁ (i : Fin 2) :
    IsOptimalLocalMPC (ceEnsemble.agent i) (ceEnsemble.safeGen i) (ceEnsemble.costs i)
      (ceTraj 1 i) (literalActiveSafeSet ceEnsemble ceGraph ceInitSafeSet ceTraj 1 i)
      (nextLyapunovBound (ceEnsemble.agent i) (ceEnsemble.costs i)
        (ceTraj 0 i) (ceInput i 0) (cePlan₀ i).toContingencyPlan)
      (cePlan₁ i) ∧
      ceInput i 1 = (cePlan₁ i).nomInput ⟨0, ceEnsemble.nomHorizon_pos⟩ := by
  have hjHat₁ : nextLyapunovBound (ceEnsemble.agent i) (ceEnsemble.costs i)
      (ceTraj 0 i) (ceInput i 0) (cePlan₀ i).toContingencyPlan = 1 := by
    rw [nextLyapunovBound_def, nominalCompletion_toContingencyPlan, contingencyCost_apply,
      Fin.sum_univ_one]
    change ((‖axisVec (agentSign i) - axisVec (agentSign i / 2)‖ ^ 2 +
        ‖axisVec (-(agentSign i / 2)) - 0‖ ^ 2) +
      4 * ‖axisVec (agentSign i / 2) - 0‖ ^ 2) -
      (‖axisVec (agentSign i) - axisVec (agentSign i / 2)‖ ^ 2 +
        ‖axisVec (-(agentSign i / 2)) - 0‖ ^ 2) = 1
    rw [add_sub_cancel_left, sub_zero]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> norm_num
  have hZeroBall₁ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 / 5) ⊆
      Metric.closedBall (axisVec (agentSign i / 2)) 2 := by
    apply closedBall_subset_closedBall; rw [← axisVec_zero, dist_axisVec]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> norm_num
  have hcFeas₁ : IsFeasibleContingencyPlan ceAgent ceGen ceCosts (axisVec (agentSign i / 2))
      (literalActiveSafeSet ceEnsemble ceGraph ceInitSafeSet ceTraj 1 i)
      (nextLyapunovBound (ceEnsemble.agent i) (ceEnsemble.costs i)
        (ceTraj 0 i) (ceInput i 0) (cePlan₀ i).toContingencyPlan)
      (ceCPlan₁ i) := by
    rw [ce_litSet₁ i, hjHat₁, isFeasibleContingencyPlan_def]
    refine ⟨rfl, ?_, fun _ ↦ ⟨trivial, ce_input_half_mem i⟩, ?_, rfl, ?_, ?_, ?_⟩
    · intro k; fin_cases k
      change (0 : EuclideanSpace ℝ (Fin 2)) =
        axisVec (agentSign i / 2) + axisVec (-(agentSign i / 2))
      rw [axisVec_add, add_neg_cancel, axisVec_zero]
    · intro k; fin_cases k
      · exact Metric.closedBall_subset_closedBall (by norm_num)
      · exact hZeroBall₁
    · rw [DiscreteAgent.isAdmissibleSafeEquilibrium_iff]
      exact ⟨trivial, ce_input_zero_mem, add_zero _, hZeroBall₁⟩
    · intro k ℓ hkℓ
      rw [ceGen, closedBallSafeSetGenerator_gen]
      fin_cases k <;> fin_cases ℓ
      · exact Metric.closedBall_subset_closedBall (by norm_num)
      · exact hZeroBall₁
      · exact absurd hkℓ (by decide)
      · exact Metric.closedBall_subset_closedBall (by norm_num)
    · rw [contingencyCost_apply, Fin.sum_univ_one]
      change (‖axisVec (agentSign i / 2) - 0‖ ^ 2 + ‖axisVec (-(agentSign i / 2)) - 0‖ ^ 2) +
        4 * ‖(0 : EuclideanSpace ℝ (Fin 2)) - 0‖ ^ 2 ≤ 1
      rw [sub_zero, sub_self, norm_zero]
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> norm_num
  rw [isOptimalLocalMPC_iff]
  refine ⟨⟨isFeasibleLocalMPC_nominalCompletion 1 hcFeas₁, fun z _ ↦ ?_⟩,
    by simp [nominalCompletion_nomInput]⟩
  change localObjective ceAgent ceCosts (cePlan₁ i) ≤ localObjective ceAgent ceCosts z
  have hzero_obj : localObjective ceAgent ceCosts (cePlan₁ i) = 0 := by
    have hnc_term : (cePlan₁ i).termState = (ceCPlan₁ i).termState := by
      rw [← ContingencyMPCPlan.toContingencyPlan_termState, nominalCompletion_toContingencyPlan]
    rw [localObjective_apply, Fin.sum_univ_one, hnc_term, nominalCompletion_nomState]
    simp [Fin.last]
  rw [hzero_obj, localObjective_apply, Fin.sum_univ_one]
  change 0 ≤ 0 + ‖z.nomState (Fin.last 1) - 0‖ ^ 2 + 1 * (4 * ‖z.termState - 0‖ ^ 2)
  linarith [sq_nonneg ‖z.nomState (Fin.last 1) - 0‖, sq_nonneg ‖z.termState - 0‖]

/-- Concrete two-agent planar ensemble satisfying all standing and local assumptions — exact
translation-invariant dynamics, admissible equilibrium references, uniform safe-set generator
radius bound `Rmax = 2` with finite sensing range `Rsense = 4 = 2 * Rmax`, zero-origin nonnegative
quadratic contingency costs, initial local MPC feasibility and initial safe-set separation
(`HasInitialFeasibilityAndSeparation`), sensing completeness (`HasSensingCompleteness`), and
globally optimal closed-loop MPC execution (`IsOptimalLocalMPC`) at `t = 0` and `t = 1` — for which
initial generated safe sets overlap (`𝒢_0(0) ∩ 𝒢_1(0) ≠ ∅`) while `𝒮_0(0) ∩ 𝒮_1(0) = ∅`: under the
uninitialized `t = 0` rule (`literalActiveSafeSet`), active safe-set separation fails at `t = 1`
and physical agent body balls collide at `t = 2`. -/
theorem literal_initial_overlap_discrepancy :
    ∃ (E : MultiAgentEnsemble (Fin 2) 2)
      (S₀ : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))) (jHat₀ : Fin 2 → ℝ)
      (x : ℕ → ∀ i : Fin 2, EuclideanSpace ℝ (Fin (E.stateDim i)))
      (u : ∀ i : Fin 2, ℕ → EuclideanSpace ℝ (Fin (E.inputDim i))) (Rsense : ℝ)
      (plan₀ plan₁ : ∀ i : Fin 2,
        ContingencyMPCPlan (E.stateDim i) (E.inputDim i) E.nomHorizon E.contHorizon),
      let G := rangeSensingGraph E x Rsense
      (∀ i, (E.agent i).IsExactTrajectory (fun t ↦ x t i) (u i)) ∧
      (∀ i t, x t i ∈ (E.agent i).stateSet ∧ u i t ∈ (E.agent i).inputSet) ∧
      (∀ i, (E.agent i).HasAdmissibleRef ∧ (E.agent i).HasPositionInvariance) ∧
      (∀ i, (E.safeGen i).HasRadiusBound (E.agent i).posMap 2) ∧
      2 * 2 ≤ Rsense ∧
      (∀ i, (E.costs i).HasZeroOriginStageCost ∧ (E.costs i).HasNonnegContingencyCosts) ∧
      HasInitialFeasibilityAndSeparation E S₀ (x 0) jHat₀ ∧
      HasSensingCompleteness E G x ∧
      (∀ i, IsOptimalLocalMPC (E.agent i) (E.safeGen i) (E.costs i) (x 0 i)
        (literalActiveSafeSet E G S₀ x 0 i) (jHat₀ i) (plan₀ i) ∧
        u i 0 = (plan₀ i).nomInput ⟨0, E.nomHorizon_pos⟩) ∧
      (∀ i, IsOptimalLocalMPC (E.agent i) (E.safeGen i) (E.costs i) (x 1 i)
        (literalActiveSafeSet E G S₀ x 1 i)
        (nextLyapunovBound (E.agent i) (E.costs i) (x 0 i) (u i 0) (plan₀ i).toContingencyPlan)
        (plan₁ i) ∧
        u i 1 = (plan₁ i).nomInput ⟨0, E.nomHorizon_pos⟩) ∧
      ¬ Disjoint (literalActiveSafeSet E G S₀ x 1 0) (literalActiveSafeSet E G S₀ x 1 1) ∧
      ¬ Disjoint ((E.agent 0).bodyBall (x 2 0)) ((E.agent 1).bodyBall (x 2 1)) := by
  have hRad : ∀ i : Fin 2, (ceEnsemble.safeGen i).HasRadiusBound (ceEnsemble.agent i).posMap 2 :=
    fun _ ↦ hasRadiusBound_closedBallSafeSetGenerator LinearMap.id (fun _ ↦ 2)
      (fun _ ↦ by norm_num) (fun _ ↦ le_rfl)
  refine ⟨ceEnsemble, ceInitSafeSet, fun _ ↦ 10, ceTraj, ceInput, 4, cePlan₀, cePlan₁,
    ?_, ?_, ?_, hRad, by norm_num, ?_, ?_,
    hasSensingCompleteness_rangeSensingGraph ceEnsemble ceTraj hRad (by norm_num),
    ce_opt₀, ce_opt₁, ?_, ?_⟩
  · intro i; rw [DiscreteAgent.isExactTrajectory_iff]; intro t
    match t with
    | 0 =>
      change axisVec (agentSign i / 2) = axisVec (agentSign i) + axisVec (-(agentSign i / 2))
      rw [axisVec_add]; congr 1; ring
    | 1 =>
      change (0 : EuclideanSpace ℝ (Fin 2)) =
        axisVec (agentSign i / 2) + axisVec (-(agentSign i / 2))
      rw [axisVec_add, add_neg_cancel, axisVec_zero]
    | _ + 2 => change (0 : EuclideanSpace ℝ (Fin 2)) = 0 + 0; simp
  · intro i t; refine ⟨trivial, ?_⟩
    match t with
    | 0 => exact ce_input_half_mem i
    | 1 => exact ce_input_half_mem i
    | _ + 2 => exact ce_input_zero_mem
  · intro i
    rw [DiscreteAgent.hasAdmissibleRef_iff, DiscreteAgent.hasPositionInvariance_iff]
    exact ⟨⟨0, trivial, ce_input_zero_mem, add_zero 0⟩,
      ⟨id, fun _ ↦ rfl, fun z _ v _ δ ↦ add_right_comm z δ v⟩⟩
  · intro i
    rw [AgentCosts.hasZeroOriginStageCost_iff, AgentCosts.hasNonnegContingencyCosts_iff]
    exact ⟨by norm_num, ⟨fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _),
      fun _ _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)⟩⟩
  · refine ⟨fun i ↦ ⟨cePlan₀ i, (isOptimalLocalMPC_iff _ _ _ _ _ _ _).mp (ce_opt₀ i).1 |>.1⟩,
      fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [ce_generatedSafeSet 0 i]; exact Set.inter_subset_left
    · rw [Set.disjoint_left]; intro p hp_i hp_j
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · exact absurd rfl hij
      · linarith [show 1 / 10 ≤ -1 * p 0 from hp_i.2, show 1 / 10 ≤ 1 * p 0 from hp_j.2]
      · linarith [show 1 / 10 ≤ 1 * p 0 from hp_i.2, show 1 / 10 ≤ -1 * p 0 from hp_j.2]
      · exact absurd rfl hij
  · have h₁ := ce_not_disjoint_gen 1 0 1
    rw [ce_generatedSafeSet 1 0, ce_generatedSafeSet 1 1] at h₁
    rwa [ce_litSet₁ 0, ce_litSet₁ 1]
  · rw [Set.not_disjoint_iff_nonempty_inter]
    exact ⟨0, (ceEnsemble.agent 0).pos_mem_bodyBall 0, (ceEnsemble.agent 1).pos_mem_bodyBall 0⟩

end InitialOverlapCounterexample

end Papers.arxiv_2608_30874
