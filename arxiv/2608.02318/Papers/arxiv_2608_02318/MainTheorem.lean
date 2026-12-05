module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poojan Shah, "Noisy k-means++ is Not too
   Noisy", arXiv:2608.02318, https://arxiv.org/abs/2608.02318. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02318.PotentialAnalysis
public import Papers.arxiv_2608_02318.ThresholdAnalysis

/-!
# Sampling-Game Reduction and Main Upper Bound (Section 4.7–4.8 & Theorem 1.1)

Formalization of Lemmas 4.7–4.8 and Theorem 1.1 (`thm:main`) of Poojan Shah,
*"Noisy $k$-means++ is Not too Noisy"* (`arXiv:2608.02318`).

## Main definitions

- `uncoveredSamplingGame`: reduction of the uncovered-cluster evolution of a `NoisyKMeansProcess`
  to a `BetaSamplingGame` with $\beta = r = (1+\varepsilon)/(1-\varepsilon)$.

## Main results

- `future_uncovered_bound`: Lemma `lem:future-uncovered` (`main.tex:842-1012`).
- `uncovered_upper_bound`: Lemma `lem:uncovered-upper-bound` (`main.tex:1019-1024`).
- `noisy_kmeanspp_expected_cost_bound`, `noisy_kmeanspp_expected_cost_bound_small_eps`,
  `noisy_kmeanspp_adaptive_adversary_bound`, `noisy_kmeanspp_adaptive_adversary_bound_small_eps`:
  **Theorem 1.1 (`thm:main`, `main.tex:125-134, 1026-1051`)**.
- `noisy_kmeanspp_nonvacuity_witness`: unconditional non-degenerate joint-hypothesis witness.
-/

public section

namespace Papers.arxiv_2608_02318

open MeasureTheory Filter
open scoped BigOperators ENNReal

section SamplingGameReduction

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {d : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))} {k : ℕ} {ε : ℝ}

/-- Prefix-indexed state `(S, w)` of the frozen uncovered-cluster game at step `τ` (corresponding
to algorithm round `τ + 1` while active, and frozen once `τ + 1 ≥ k` or total weight hits `0`). -/
private noncomputable def gameStateAux (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) :
    ℕ → Ω → Finset (Fin k) × (Fin k → ℝ)
  | 0, ω => (uncoveredClusters P A 1 ω, fun ν ↦ kmeansCost (A ν) (P.centers 1 ω))
  | τ + 1, ω => by
    classical
    let prev := gameStateAux P A τ ω
    exact if h : τ + 1 < k ∧ 0 < totalWeight prev.1 prev.2 then
      let Snext :=
        if hex : ∃ ν ∈ prev.1, P.Y ⟨τ + 1, h.1⟩ ω ∈ A ν then prev.1.erase hex.choose
        else prev.1
      (Snext, fun ν ↦ kmeansCost (A ν) (P.centers (τ + 2) ω))
    else prev

private theorem gameStateAux_w_nonneg (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (τ : ℕ) (ω : Ω) (ν : Fin k) :
    0 ≤ (gameStateAux P A τ ω).2 ν := by
  induction τ with
  | zero => exact kmeansCost_nonneg _ _
  | succ m ihm =>
    by_cases hcond : m + 1 < k ∧ 0 < totalWeight (gameStateAux P A m ω).1 (gameStateAux P A m ω).2
    · simp only [gameStateAux, hcond]
      exact kmeansCost_nonneg _ _
    · simp only [gameStateAux, hcond, ↓reduceDIte]
      exact ihm

private theorem gameStateAux_invariant (P : NoisyKMeansProcess μ X k ε)
    {A : Fin k → Finset (EuclideanSpace ℝ (Fin d))} (hA : IsOptimalPartition X k A) :
    ∀ τ : ℕ, τ < k → ∀ ω : Ω,
      ((gameStateAux P A τ ω).1 = uncoveredClusters P A (τ + 1) ω ∧
        ∀ ν, (gameStateAux P A τ ω).2 ν = kmeansCost (A ν) (P.centers (τ + 1) ω)) ∨
      (totalWeight (gameStateAux P A τ ω).1 (gameStateAux P A τ ω).2 = 0 ∧
        kmeansCost (uncoveredPoints P A (τ + 1) ω) (P.centers (τ + 1) ω) = 0) := by
  classical
  intro τ
  induction τ with
  | zero =>
    intro _ ω
    exact Or.inl ⟨rfl, fun _ ↦ rfl⟩
  | succ τ ih =>
    intro hτk ω
    have hprev := ih (Nat.lt_of_succ_lt hτk) ω
    have hw_nn : ∀ ν, 0 ≤ (gameStateAux P A τ ω).2 ν := fun ν ↦ gameStateAux_w_nonneg P A τ ω ν
    by_cases hpos : 0 < totalWeight (gameStateAux P A τ ω).1 (gameStateAux P A τ ω).2
    · rcases hprev with ⟨hS, hw⟩ | ⟨h0, _⟩
      · left
        have hcond :
            τ + 1 < k ∧ 0 < totalWeight (gameStateAux P A τ ω).1 (gameStateAux P A τ ω).2 :=
          ⟨hτk, hpos⟩
        have hstep : gameStateAux P A (τ + 1) ω =
            (if hex : ∃ ν ∈ (gameStateAux P A τ ω).1, P.Y ⟨τ + 1, hτk⟩ ω ∈ A ν
              then (gameStateAux P A τ ω).1.erase hex.choose
              else (gameStateAux P A τ ω).1,
            fun ν ↦ kmeansCost (A ν) (P.centers (τ + 2) ω)) := by
          simp only [gameStateAux, hcond, and_self, ↓reduceDIte]
        rw [hstep]
        refine ⟨?_, fun _ ↦ rfl⟩
        dsimp only
        rw [hS]
        by_cases hex : ∃ ν ∈ uncoveredClusters P A (τ + 1) ω, P.Y ⟨τ + 1, hτk⟩ ω ∈ A ν
        · simp only [hex, ↓reduceDIte]
          exact (uncoveredClusters_succ_of_mem_uncovered P hA hτk ω hex.choose_spec.2).symm
        · simp only [hex, ↓reduceDIte]
          have hmem_cov : P.Y ⟨τ + 1, hτk⟩ ω ∈ coveredPoints P A (τ + 1) ω := by
            obtain ⟨ν, hYν, _⟩ := exists_unique_cluster_of_mem hA (P.hY_mem ⟨τ + 1, hτk⟩ ω)
            have hnotU : ν ∉ uncoveredClusters P A (τ + 1) ω := fun hU ↦ hex ⟨ν, hU, hYν⟩
            have hcov : ν ∈ coveredClusters P A (τ + 1) ω := by
              have hu := coveredClusters_union_uncovered P A (τ + 1) ω
              have hmem : ν ∈ coveredClusters P A (τ + 1) ω ∪ uncoveredClusters P A (τ + 1) ω := by
                rw [hu]; exact Finset.mem_univ ν
              exact (Finset.mem_union.mp hmem).resolve_right hnotU
            rw [coveredPoints_eq_biUnion]
            exact Finset.mem_biUnion.mpr ⟨ν, hcov, hYν⟩
          exact (uncoveredClusters_succ_of_mem_covered P hA hτk ω hmem_cov).symm
      · linarith
    · right
      have htw0 : totalWeight (gameStateAux P A τ ω).1 (gameStateAux P A τ ω).2 = 0 :=
        le_antisymm (not_lt.mp hpos)
          (by rw [totalWeight_eq_sum]; exact Finset.sum_nonneg fun ν _ ↦ hw_nn ν)
      have hcond :
          ¬(τ + 1 < k ∧ 0 < totalWeight (gameStateAux P A τ ω).1 (gameStateAux P A τ ω).2) :=
        fun h ↦ hpos h.2
      have hstep : gameStateAux P A (τ + 1) ω = gameStateAux P A τ ω := by
        simp only [gameStateAux, hcond, ↓reduceDIte]
      rw [hstep]
      refine ⟨htw0, ?_⟩
      have hprev_cost0 : kmeansCost (uncoveredPoints P A (τ + 1) ω) (P.centers (τ + 1) ω) = 0 := by
        rcases hprev with ⟨hS, hw⟩ | ⟨_, hc0⟩
        · rw [uncoveredPoints_eq_biUnion,
            kmeansCost_biUnion _ A (fun i _ j _ hij ↦ hA.pairwise_disjoint hij), ← hS]
          simpa only [totalWeight_eq_sum, hw] using htw0
        · exact hc0
      have hmono : kmeansCost (uncoveredPoints P A (τ + 2) ω) (P.centers (τ + 2) ω) ≤
          kmeansCost (uncoveredPoints P A (τ + 1) ω) (P.centers (τ + 1) ω) := by
        calc
          kmeansCost (uncoveredPoints P A (τ + 2) ω) (P.centers (τ + 2) ω)
              ≤ kmeansCost (uncoveredPoints P A (τ + 2) ω) (P.centers (τ + 1) ω) :=
                kmeansCost_anti _ (P.centers_nonempty (Nat.succ_pos τ) ω)
                  (P.centers_mono (Nat.le_succ _) ω)
          _ ≤ kmeansCost (uncoveredPoints P A (τ + 1) ω) (P.centers (τ + 1) ω) := by
                simp only [kmeansCost_eq_sum]
                exact Finset.sum_le_sum_of_subset_of_nonneg
                  (uncoveredPoints_anti P A (Nat.le_succ _) ω)
                  (fun _ _ _ ↦ pointCost_nonneg _ _)
      exact le_antisymm (hprev_cost0 ▸ hmono) (kmeansCost_nonneg _ _)

private theorem gameStateAux_w_le_bound (P : NoisyKMeansProcess μ X k ε)
    {A : Fin k → Finset (EuclideanSpace ℝ (Fin d))} (hA : IsOptimalPartition X k A)
    (τ : ℕ) (ω : Ω) (ν : Fin k) :
    (gameStateAux P A τ ω).2 ν ≤ ∑ x ∈ X, ∑ y ∈ X, ‖x - y‖ ^ 2 := by
  have hbound_center : ∀ j : ℕ, 1 ≤ j →
      kmeansCost (A ν) (P.centers j ω) ≤ ∑ x ∈ X, ∑ y ∈ X, ‖x - y‖ ^ 2 := fun j hj ↦ by
    have hAν_sub : A ν ⊆ X := by
      rw [← hA.biUnion_eq]; exact Finset.subset_biUnion_of_mem A (Finset.mem_univ ν)
    have hCne : (P.centers j ω).Nonempty := P.centers_nonempty hj ω
    obtain ⟨c, hcC⟩ := hCne
    have hcX : c ∈ X := P.centers_subset j ω hcC
    rw [kmeansCost_eq_sum]
    calc
      ∑ x ∈ A ν, pointCost x (P.centers j ω)
          ≤ ∑ x ∈ A ν, ∑ y ∈ X, ‖x - y‖ ^ 2 := Finset.sum_le_sum fun x _ ↦
            le_trans (pointCost_le x hcC)
              (Finset.single_le_sum (fun y _ ↦ sq_nonneg ‖x - y‖) hcX)
      _ ≤ ∑ x ∈ X, ∑ y ∈ X, ‖x - y‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hAν_sub
              (fun x _ _ ↦ Finset.sum_nonneg fun y _ ↦ sq_nonneg ‖x - y‖)
  induction τ with
  | zero => exact hbound_center 1 le_rfl
  | succ m ihm =>
    by_cases hcond : m + 1 < k ∧ 0 < totalWeight (gameStateAux P A m ω).1 (gameStateAux P A m ω).2
    · simp only [gameStateAux, hcond]
      exact hbound_center (m + 2) (by omega)
    · simp only [gameStateAux, hcond, ↓reduceDIte]
      exact ihm

private theorem gameStateAux_depends_prefix (P : NoisyKMeansProcess μ X k ε)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) :
    ∀ τ : ℕ, ∃ g : (Fin (min (τ + 1) k) → X) → Finset (Fin k) × (Fin k → ℝ),
      ∀ ω, gameStateAux P A τ ω =
        g fun i : Fin (min (τ + 1) k) ↦
          ⟨P.Y ⟨i.1, lt_of_lt_of_le i.2 (min_le_right _ _)⟩ ω, P.hY_mem _ ω⟩ := by
  classical
  intro τ
  induction τ with
  | zero =>
    have hmin : min 1 k = 1 := min_eq_left P.hk1
    refine ⟨fun seq ↦
      let C : Finset (EuclideanSpace ℝ (Fin d)) := { (seq ⟨0, by omega⟩).1 }
      (Finset.univ.filter fun ν : Fin k ↦ ¬ (C ∩ A ν).Nonempty,
       fun ν ↦ kmeansCost (A ν) C), fun ω ↦ ?_⟩
    simp only [gameStateAux, uncoveredClusters_eq_filter, P.centers_one ω]
  | succ m ih =>
    obtain ⟨g, hg⟩ := ih
    by_cases hmk : m + 1 < k
    · refine ⟨fun seq ↦
        let prev := g fun i : Fin (min (m + 1) k) ↦ seq ⟨i.1, by omega⟩
        if h : m + 1 < k ∧ 0 < totalWeight prev.1 prev.2 then
          let y := (seq ⟨m + 1, by omega⟩).1
          let Snext :=
            if hex : ∃ ν ∈ prev.1, y ∈ A ν then prev.1.erase hex.choose else prev.1
          let C := Finset.univ.image fun i : Fin (min (m + 2) k) ↦ (seq i).1
          (Snext, fun ν ↦ kmeansCost (A ν) C)
        else prev, fun ω ↦ ?_⟩
      have hC : P.centers (m + 2) ω =
          Finset.univ.image fun i : Fin (min (m + 2) k) ↦
            P.Y ⟨i.1, lt_of_lt_of_le i.2 (min_le_right _ _)⟩ ω := by
        have hmin2 : min (m + 2) k = m + 2 := min_eq_left (Nat.succ_le_of_lt hmk)
        ext x
        simp only [P.centers_eq_prefix_image (Nat.succ_le_of_lt hmk) ω, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨⟨i.1, by omega⟩, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨⟨i.1, by omega⟩, rfl⟩
      simp only [gameStateAux, hg ω, hC]
    · refine ⟨fun seq ↦ g fun i : Fin (min (m + 1) k) ↦ seq ⟨i.1, by omega⟩, fun ω ↦ ?_⟩
      simp only [gameStateAux, hmk, false_and, ↓reduceDIte, hg ω]

/-- **Reduction of uncovered clusters to the $\beta$-sampling game (`main.tex:853-1011`)**:
With $\beta = r = (1+\varepsilon)/(1-\varepsilon)$, the evolution of the uncovered optimal clusters
of a `NoisyKMeansProcess` (frozen once `τ + 1 ≥ k` or total uncovered cost reaches `0`) forms a
valid `BetaSamplingGame μ (Fin k) (noiseRatio ε)`. -/
noncomputable def uncoveredSamplingGame [IsFiniteMeasure μ] (P : NoisyKMeansProcess μ X k ε)
    {A : Fin k → Finset (EuclideanSpace ℝ (Fin d))} (hA : IsOptimalPartition X k A) :
    BetaSamplingGame μ (Fin k) (noiseRatio ε) := by
  classical
  let ℰ' : Filtration ℕ m0 :=
    { seq := fun τ ↦ P.ℱ (τ + 1)
      mono' := fun _ _ h ↦ P.ℱ.mono (Nat.add_le_add_right h 1)
      le' := fun τ ↦ P.ℱ.le (τ + 1) }
  let Sfun : ℕ → Ω → Finset (Fin k) := fun τ ω ↦ (gameStateAux P A τ ω).1
  let wfun : ℕ → Ω → Fin k → ℝ := fun τ ω ↦ (gameStateAux P A τ ω).2
  let act : ℕ → Ω → Prop := fun τ ω ↦ τ + 1 < k ∧ 0 < totalWeight (Sfun τ ω) (wfun τ ω)
  let delBitFun : ℕ → Ω → Bool := fun τ ω ↦
    if h : act τ ω then decide (∃ ν ∈ Sfun τ ω, P.Y ⟨τ + 1, h.1⟩ ω ∈ A ν) else false
  let delElemFun : ℕ → Ω → Option (Fin k) := fun τ ω ↦
    if h : act τ ω then
      if hex : ∃ ν ∈ Sfun τ ω, P.Y ⟨τ + 1, h.1⟩ ω ∈ A ν then some hex.choose else none
    else none
  let delProbFun : ℕ → Ω → ℝ := fun τ ω ↦
    if h : act τ ω then ∑ y ∈ (Sfun τ ω).biUnion A, P.q ⟨τ + 1, h.1⟩ ω y else 0
  let πFun : ℕ → Ω → Fin k → ℝ := fun τ ω ν ↦
    if h : act τ ω then
      if ν ∈ Sfun τ ω then
        (∑ y ∈ A ν, P.q ⟨τ + 1, h.1⟩ ω y) / (∑ y ∈ (Sfun τ ω).biUnion A, P.q ⟨τ + 1, h.1⟩ ω y)
      else 0
    else if ν ∈ Sfun τ ω then wfun τ ω ν / totalWeight (Sfun τ ω) (wfun τ ω) else 0
  have hS_meas : ∀ τ ν, MeasurableSet[ℰ' τ] {ω | ν ∈ Sfun τ ω} := fun τ ν ↦ by
    obtain ⟨g, hg⟩ := gameStateAux_depends_prefix P A τ
    let Q : (Fin (min (τ + 1) k) → X) → Prop := fun seq ↦ ν ∈ (g seq).1
    have heq : {ω | ν ∈ Sfun τ ω} =
        {ω | Q fun i : Fin (min (τ + 1) k) ↦
          ⟨P.Y ⟨i.1, lt_of_lt_of_le i.2 (min_le_right _ _)⟩ ω, P.hY_mem _ ω⟩} := by
      ext ω; simp only [Set.mem_ofPred_eq, Q, Sfun, hg ω]
    rw [heq]
    exact P.ℱ.mono (min_le_left _ _) _ (P.measurableSet_of_prefix (min_le_right _ _) Q)
  have hw_meas : ∀ τ ν, Measurable[ℰ' τ] (fun ω ↦ wfun τ ω ν) := fun τ ν ↦ by
    obtain ⟨g, hg⟩ := gameStateAux_depends_prefix P A τ
    let gw : (Fin (min (τ + 1) k) → X) → ℝ := fun seq ↦ (g seq).2 ν
    have heq : (fun ω ↦ wfun τ ω ν) = fun ω ↦
        gw fun i : Fin (min (τ + 1) k) ↦
          ⟨P.Y ⟨i.1, lt_of_lt_of_le i.2 (min_le_right _ _)⟩ ω, P.hY_mem _ ω⟩ := by
      ext ω; simp only [gw, wfun, hg ω]
    rw [heq]
    exact (P.measurable_of_prefix (min_le_right _ _) gw).mono (P.ℱ.mono (min_le_left _ _)) le_rfl
  have htw_meas : ∀ τ, Measurable[ℰ' τ] (fun ω ↦ totalWeight (Sfun τ ω) (wfun τ ω)) := fun τ ↦ by
    have heq : (fun ω ↦ totalWeight (Sfun τ ω) (wfun τ ω)) =
        fun ω ↦ ∑ ν : Fin k, if ν ∈ Sfun τ ω then wfun τ ω ν else 0 := by
      ext ω
      rw [totalWeight_eq_sum, ← Finset.sum_subset (Finset.subset_univ (Sfun τ ω))]
      · exact Finset.sum_congr rfl fun ν hν ↦ by simp [hν]
      · intro ν _ hnot; simp [hnot]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun ν _ ↦
      Measurable.ite (hS_meas τ ν) (hw_meas τ ν) measurable_const
  have hact_meas : ∀ τ, MeasurableSet[ℰ' τ] {ω | act τ ω} := fun τ ↦ by
    obtain ⟨g, hg⟩ := gameStateAux_depends_prefix P A τ
    let Qa : (Fin (min (τ + 1) k) → X) → Prop := fun seq ↦
      τ + 1 < k ∧ 0 < totalWeight (g seq).1 (g seq).2
    have heq : {ω | act τ ω} =
        {ω | Qa fun i : Fin (min (τ + 1) k) ↦
          ⟨P.Y ⟨i.1, lt_of_lt_of_le i.2 (min_le_right _ _)⟩ ω, P.hY_mem _ ω⟩} := by
      ext ω; simp only [Set.mem_ofPred_eq, Qa, act, Sfun, wfun, hg ω]
    rw [heq]
    exact P.ℱ.mono (min_le_left _ _) _ (P.measurableSet_of_prefix (min_le_right _ _) Qa)
  have hactive_inv : ∀ τ ω, act τ ω →
      Sfun τ ω = uncoveredClusters P A (τ + 1) ω ∧
        ∀ ν, wfun τ ω ν = kmeansCost (A ν) (P.centers (τ + 1) ω) := fun τ ω hact ↦ by
    rcases gameStateAux_invariant P hA τ (Nat.lt_of_succ_lt hact.1) ω with hgood | ⟨h0, _⟩
    · exact hgood
    · exact absurd h0 (ne_of_gt hact.2)
  have hqU_bounds : ∀ τ ω (hact : act τ ω),
      (1 - ε) * (totalWeight (Sfun τ ω) (wfun τ ω) / kmeansCost X (P.centers (τ + 1) ω)) ≤
        ∑ y ∈ (Sfun τ ω).biUnion A, P.q ⟨τ + 1, hact.1⟩ ω y ∧
      ∑ y ∈ (Sfun τ ω).biUnion A, P.q ⟨τ + 1, hact.1⟩ ω y ≤
        (1 + ε) * (totalWeight (Sfun τ ω) (wfun τ ω) / kmeansCost X (P.centers (τ + 1) ω)) := by
    intro τ ω hact
    obtain ⟨hS, hw⟩ := hactive_inv τ ω hact
    have hsub : (Sfun τ ω).biUnion A ⊆ X := by
      rw [← hA.biUnion_eq]
      exact Finset.biUnion_subset_biUnion_of_subset_left A (Finset.subset_univ _)
    have hcost_eq : kmeansCost ((Sfun τ ω).biUnion A) (P.centers (τ + 1) ω) =
        totalWeight (Sfun τ ω) (wfun τ ω) := by
      rw [kmeansCost_biUnion _ A (fun i _ j _ hij ↦ hA.pairwise_disjoint hij), totalWeight_eq_sum]
      exact Finset.sum_congr rfl fun ν _ ↦ (hw ν).symm
    have hhq := P.hq_step_centers ⟨τ + 1, hact.1⟩ (Nat.succ_pos τ) ω
    have hsum_d2 : ∑ y ∈ (Sfun τ ω).biUnion A, d2Prob X (P.centers (τ + 1) ω) y =
        totalWeight (Sfun τ ω) (wfun τ ω) / kmeansCost X (P.centers (τ + 1) ω) := by
      rw [← hcost_eq, kmeansCost_eq_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun y hy ↦ d2Prob_of_mem (hsub hy)
    constructor
    · rw [← hsum_d2, Finset.mul_sum]
      exact Finset.sum_le_sum fun y hy ↦ hhq.lower y (hsub hy)
    · rw [← hsum_d2, Finset.mul_sum]
      exact Finset.sum_le_sum fun y hy ↦ hhq.upper y (hsub hy)
  have hqA_bounds : ∀ τ ω (hact : act τ ω) (ν : Fin k),
      (1 - ε) * (wfun τ ω ν / kmeansCost X (P.centers (τ + 1) ω)) ≤
        ∑ y ∈ A ν, P.q ⟨τ + 1, hact.1⟩ ω y ∧
      ∑ y ∈ A ν, P.q ⟨τ + 1, hact.1⟩ ω y ≤
        (1 + ε) * (wfun τ ω ν / kmeansCost X (P.centers (τ + 1) ω)) := by
    intro τ ω hact ν
    obtain ⟨_, hw⟩ := hactive_inv τ ω hact
    have hsub : A ν ⊆ X := by
      rw [← hA.biUnion_eq]; exact Finset.subset_biUnion_of_mem A (Finset.mem_univ ν)
    have hhq := P.hq_step_centers ⟨τ + 1, hact.1⟩ (Nat.succ_pos τ) ω
    have hsum_d2 : ∑ y ∈ A ν, d2Prob X (P.centers (τ + 1) ω) y =
        wfun τ ω ν / kmeansCost X (P.centers (τ + 1) ω) := by
      rw [hw ν, kmeansCost_eq_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun y hy ↦ d2Prob_of_mem (hsub hy)
    constructor
    · rw [← hsum_d2, Finset.mul_sum]
      exact Finset.sum_le_sum fun y hy ↦ hhq.lower y (hsub hy)
    · rw [← hsum_d2, Finset.mul_sum]
      exact Finset.sum_le_sum fun y hy ↦ hhq.upper y (hsub hy)
  have hdelProb_meas : ∀ τ, Measurable[ℰ' τ] (delProbFun τ) := fun τ ↦ by
    by_cases hτk : τ + 1 < k
    · have heq : delProbFun τ = fun ω ↦
          if act τ ω then ∑ ν : Fin k,
            if ν ∈ Sfun τ ω then ∑ y ∈ A ν, P.q ⟨τ + 1, hτk⟩ ω y else 0
          else 0 := by
        ext ω
        dsimp only [delProbFun]
        by_cases ha : act τ ω
        · simp only [ha, ↓reduceDIte, ↓reduceIte]
          rw [Finset.sum_biUnion (fun i _ j _ hij ↦ hA.pairwise_disjoint hij),
            ← Finset.sum_subset (Finset.subset_univ (Sfun τ ω))]
          · exact Finset.sum_congr rfl fun ν hν ↦ by simp [hν]
          · intro ν _ hnot; simp [hnot]
        · simp [ha]
      rw [heq]
      refine Measurable.ite (hact_meas τ) ?_ measurable_const
      refine Finset.measurable_sum Finset.univ fun ν _ ↦ ?_
      refine Measurable.ite (hS_meas τ ν) ?_ measurable_const
      exact Finset.measurable_sum (A ν) fun y _ ↦ P.hq_meas ⟨τ + 1, hτk⟩ y
    · have h0 : delProbFun τ = fun _ ↦ 0 := by
        ext ω; simp [delProbFun, act, hτk]
      rw [h0]; exact measurable_const
  have hπ_meas : ∀ τ ν, Measurable[ℰ' τ] (fun ω ↦ πFun τ ω ν) := fun τ ν ↦ by
    by_cases hτk : τ + 1 < k
    · have heq : (fun ω ↦ πFun τ ω ν) = fun ω ↦
          if act τ ω then
            if ν ∈ Sfun τ ω then (∑ y ∈ A ν, P.q ⟨τ + 1, hτk⟩ ω y) / delProbFun τ ω else 0
          else if ν ∈ Sfun τ ω then wfun τ ω ν / totalWeight (Sfun τ ω) (wfun τ ω) else 0 := by
        ext ω
        dsimp only [πFun, delProbFun]
        by_cases ha : act τ ω <;> simp [ha]
      rw [heq]
      refine Measurable.ite (hact_meas τ) ?_ ?_
      · refine Measurable.ite (hS_meas τ ν) ?_ measurable_const
        exact (Finset.measurable_sum (A ν) fun y _ ↦ P.hq_meas ⟨τ + 1, hτk⟩ y).div (hdelProb_meas τ)
      · exact Measurable.ite (hS_meas τ ν) ((hw_meas τ ν).div (htw_meas τ)) measurable_const
    · have heq : (fun ω ↦ πFun τ ω ν) = fun ω ↦
          if ν ∈ Sfun τ ω then wfun τ ω ν / totalWeight (Sfun τ ω) (wfun τ ω) else 0 := by
        ext ω; simp [πFun, act, hτk]
      rw [heq]
      exact Measurable.ite (hS_meas τ ν) ((hw_meas τ ν).div (htw_meas τ)) measurable_const
  have hqU_pos : ∀ τ ω (ha : act τ ω), 0 < ∑ y ∈ (Sfun τ ω).biUnion A, P.q ⟨τ + 1, ha.1⟩ ω y :=
    fun τ ω ha ↦ by
      have hlb := (hqU_bounds τ ω ha).1
      have h1m : 0 < 1 - ε := sub_pos.mpr P.hε1
      have htw_pos : 0 < totalWeight (Sfun τ ω) (wfun τ ω) := ha.2
      have hXpos : 0 < kmeansCost X (P.centers (τ + 1) ω) :=
        P.kmeansCost_centers_pos (Nat.succ_pos τ) ha.1 ω
      have hpos_lb : 0 < (1 - ε) * (totalWeight (Sfun τ ω) (wfun τ ω) /
          kmeansCost X (P.centers (τ + 1) ω)) := by positivity
      linarith
  refine
    { hβ := one_le_noiseRatio P.hε0 P.hε1
      ℰ := ℰ'
      S := Sfun
      w := wfun
      bound := ∑ x ∈ X, ∑ y ∈ X, ‖x - y‖ ^ 2
      hbound_nonneg := Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ sq_nonneg _
      delBit := delBitFun
      delProb := delProbFun
      π := πFun
      delElem := delElemFun
      hS_meas := hS_meas
      hw_meas := hw_meas
      hw_nonneg := fun τ ω ν ↦ gameStateAux_w_nonneg P A τ ω ν
      hw_le_bound := fun τ ω ν _ ↦ gameStateAux_w_le_bound P hA τ ω ν
      hdelProb_meas := hdelProb_meas
      hdelProb_mem := fun τ ω ↦ ?_
      hdelProb_zero_of_stopped := fun τ ω hstop ↦ ?_
      hπ_meas := hπ_meas
      hπ_nonneg := fun τ ω ν ↦ ?_
      hπ_zero_of_not_mem := fun τ ω ν hnot ↦ ?_
      hπ_sum := fun τ ω hne hpos ↦ ?_
      hπ_bounds := fun τ ω hne hpos ν hν ↦ ?_
      hdelBit_meas := fun τ ↦ ?_
      hdelElem_meas := fun τ ν ↦ ?_
      hstep_no_del := fun τ ω hbit ↦ ?_
      hstep_del := fun τ ω hbit ↦ ?_
      hcond_no_del := fun τ ↦ ?_
      hcond_del_elem := fun τ ν ↦ ?_ }
  · -- `hdelProb_mem`
    dsimp only [delProbFun]
    split_ifs with ha
    · have hsub : (Sfun τ ω).biUnion A ⊆ X := by
        rw [← hA.biUnion_eq]
        exact Finset.biUnion_subset_biUnion_of_subset_left A (Finset.subset_univ _)
      refine ⟨Finset.sum_nonneg fun y _ ↦ P.q_nonneg _ ω y, ?_⟩
      calc
        ∑ y ∈ (Sfun τ ω).biUnion A, P.q ⟨τ + 1, ha.1⟩ ω y
            ≤ ∑ y ∈ X, P.q ⟨τ + 1, ha.1⟩ ω y :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ ↦ P.q_nonneg _ ω y
        _ = 1 := P.q_sum_eq_one _ ω
    · exact ⟨le_rfl, zero_le_one⟩
  · -- `hdelProb_zero_of_stopped`
    dsimp only [delProbFun]
    split_ifs with ha
    · rcases hstop with hemp | h0
      · exfalso
        have htw0 : totalWeight (Sfun τ ω) (wfun τ ω) = 0 := by
          rw [totalWeight_eq_sum, hemp, Finset.sum_empty]
        linarith [ha.2]
      · exfalso; linarith [ha.2]
    · rfl
  · -- `hπ_nonneg`
    dsimp only [πFun]
    split_ifs
    · exact div_nonneg (Finset.sum_nonneg fun y _ ↦ P.q_nonneg _ ω y)
        (Finset.sum_nonneg fun y _ ↦ P.q_nonneg _ ω y)
    · exact le_rfl
    · rw [totalWeight_eq_sum]
      exact div_nonneg (gameStateAux_w_nonneg P A τ ω ν)
        (Finset.sum_nonneg fun μ' _ ↦ gameStateAux_w_nonneg P A τ ω μ')
    · exact le_rfl
  · -- `hπ_zero_of_not_mem`
    dsimp only [πFun]
    by_cases ha : act τ ω <;> simp [ha, hnot]
  · -- `hπ_sum`
    by_cases hτk : τ + 1 < k
    · have ha : act τ ω := ⟨hτk, hpos⟩
      have hden_pos := hqU_pos τ ω ha
      have hsum : ∑ ν ∈ Sfun τ ω, πFun τ ω ν =
          (∑ ν ∈ Sfun τ ω, ∑ y ∈ A ν, P.q ⟨τ + 1, ha.1⟩ ω y) /
            (∑ y ∈ (Sfun τ ω).biUnion A, P.q ⟨τ + 1, ha.1⟩ ω y) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun ν hν ↦ ?_
        simp only [πFun, ha, hν, ↓reduceDIte, ↓reduceIte]
      rw [hsum, ← Finset.sum_biUnion (fun i _ j _ hij ↦ hA.pairwise_disjoint hij),
        div_self (ne_of_gt hden_pos)]
    · have hnotact : ¬ act τ ω := fun h ↦ hτk h.1
      have hsum : ∑ ν ∈ Sfun τ ω, πFun τ ω ν =
          (∑ ν ∈ Sfun τ ω, wfun τ ω ν) / totalWeight (Sfun τ ω) (wfun τ ω) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun ν hν ↦ ?_
        simp only [πFun, hnotact, hν, ↓reduceDIte, ↓reduceIte]
      rw [hsum, ← totalWeight_eq_sum, div_self (ne_of_gt hpos)]
  · -- `hπ_bounds`
    have hr1 : 1 ≤ noiseRatio ε := one_le_noiseRatio P.hε0 P.hε1
    have hr_pos : 0 < noiseRatio ε := lt_of_lt_of_le zero_lt_one hr1
    by_cases hτk : τ + 1 < k
    · have ha : act τ ω := ⟨hτk, hpos⟩
      simp only [πFun, ha, hν, ↓reduceDIte, ↓reduceIte]
      set qA : ℝ := ∑ y ∈ A ν, P.q ⟨τ + 1, ha.1⟩ ω y
      set qU : ℝ := ∑ y ∈ (Sfun τ ω).biUnion A, P.q ⟨τ + 1, ha.1⟩ ω y
      set W : ℝ := totalWeight (Sfun τ ω) (wfun τ ω)
      set Ctot : ℝ := kmeansCost X (P.centers (τ + 1) ω)
      have hCtot : 0 < Ctot := P.kmeansCost_centers_pos (Nat.succ_pos τ) ha.1 ω
      have hqU_p : 0 < qU := hqU_pos τ ω ha
      have h1m : 0 < 1 - ε := sub_pos.mpr P.hε1
      have h1p : 0 < 1 + ε := by linarith [P.hε0]
      have hqA_b := hqA_bounds τ ω ha ν
      have hqU_b := hqU_bounds τ ω ha
      have hw_nn : 0 ≤ wfun τ ω ν := gameStateAux_w_nonneg P A τ ω ν
      constructor
      · have hinv : (noiseRatio ε)⁻¹ = (1 - ε) / (1 + ε) := by rw [noiseRatio_eq, inv_div]
        rw [hinv, div_mul_div_comm, div_le_div_iff₀ (mul_pos h1p hpos) hqU_p]
        have h1 : (1 - ε) * wfun τ ω ν * qU ≤ (1 - ε) * wfun τ ω ν * ((1 + ε) * (W / Ctot)) :=
          mul_le_mul_of_nonneg_left hqU_b.2 (mul_nonneg (le_of_lt h1m) hw_nn)
        have h2 : (1 - ε) * (wfun τ ω ν / Ctot) * ((1 + ε) * W) ≤ qA * ((1 + ε) * W) :=
          mul_le_mul_of_nonneg_right hqA_b.1 (mul_nonneg (le_of_lt h1p) (le_of_lt hpos))
        have heq : (1 - ε) * wfun τ ω ν * ((1 + ε) * (W / Ctot)) =
            (1 - ε) * (wfun τ ω ν / Ctot) * ((1 + ε) * W) := by ring
        linarith
      · rw [noiseRatio_eq, div_mul_div_comm, div_le_div_iff₀ hqU_p (mul_pos h1m hpos)]
        have h1 : qA * ((1 - ε) * W) ≤ ((1 + ε) * (wfun τ ω ν / Ctot)) * ((1 - ε) * W) :=
          mul_le_mul_of_nonneg_right hqA_b.2 (mul_nonneg (le_of_lt h1m) (le_of_lt hpos))
        have h2 : (1 + ε) * wfun τ ω ν * ((1 - ε) * (W / Ctot)) ≤ (1 + ε) * wfun τ ω ν * qU :=
          mul_le_mul_of_nonneg_left hqU_b.1 (mul_nonneg (le_of_lt h1p) hw_nn)
        have heq : ((1 + ε) * (wfun τ ω ν / Ctot)) * ((1 - ε) * W) =
            (1 + ε) * wfun τ ω ν * ((1 - ε) * (W / Ctot)) := by ring
        linarith
    · have hnotact : ¬ act τ ω := fun h ↦ hτk h.1
      simp only [πFun, hnotact, hν, ↓reduceDIte, ↓reduceIte]
      have hfrac_nn : 0 ≤ wfun τ ω ν / totalWeight (Sfun τ ω) (wfun τ ω) :=
        div_nonneg (gameStateAux_w_nonneg P A τ ω ν) (le_of_lt hpos)
      have hinv_le : (noiseRatio ε)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
      constructor
      · calc
          (noiseRatio ε)⁻¹ * (wfun τ ω ν / totalWeight (Sfun τ ω) (wfun τ ω))
              ≤ 1 * (wfun τ ω ν / totalWeight (Sfun τ ω) (wfun τ ω)) :=
                mul_le_mul_of_nonneg_right hinv_le hfrac_nn
          _ = wfun τ ω ν / totalWeight (Sfun τ ω) (wfun τ ω) := one_mul _
      · calc
          wfun τ ω ν / totalWeight (Sfun τ ω) (wfun τ ω)
              = 1 * (wfun τ ω ν / totalWeight (Sfun τ ω) (wfun τ ω)) := (one_mul _).symm
          _ ≤ noiseRatio ε * (wfun τ ω ν / totalWeight (Sfun τ ω) (wfun τ ω)) :=
                mul_le_mul_of_nonneg_right hr1 hfrac_nn
  · -- `hdelBit_meas`
    by_cases hτk : τ + 1 < k
    · have heq : {ω | delBitFun τ ω = true} =
          {ω | act τ ω} ∩ ⋃ ν : Fin k, ({ω | ν ∈ Sfun τ ω} ∩
            ⋃ y ∈ A ν, {ω | P.Y ⟨τ + 1, hτk⟩ ω = y}) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, delBitFun]
        by_cases ha : act τ ω
        · simp only [ha, ↓reduceDIte, decide_eq_true_eq, true_and]
          constructor
          · rintro ⟨ν, hν, hY⟩; exact ⟨ν, hν, P.Y ⟨τ + 1, hτk⟩ ω, hY, rfl⟩
          · rintro ⟨ν, hν, y, hy, hY⟩; exact ⟨ν, hν, hY ▸ hy⟩
        · simp [ha]
      rw [heq]
      refine (ℰ'.mono (Nat.le_succ τ) _ (hact_meas τ)).inter ?_
      refine MeasurableSet.iUnion fun ν ↦ (ℰ'.mono (Nat.le_succ τ) _ (hS_meas τ ν)).inter ?_
      exact MeasurableSet.biUnion (A ν).countable_toSet fun y _ ↦ P.hY_meas ⟨τ + 1, hτk⟩ y
    · have hemp : {ω | delBitFun τ ω = true} = ∅ := by
        ext ω; simp [delBitFun, act, hτk]
      rw [hemp]; exact @MeasurableSet.empty _ (ℰ' (τ + 1))
  · -- `hdelElem_meas`
    by_cases hτk : τ + 1 < k
    · have heq : {ω | delElemFun τ ω = some ν} =
          {ω | act τ ω} ∩ {ω | ν ∈ Sfun τ ω} ∩ ⋃ y ∈ A ν, {ω | P.Y ⟨τ + 1, hτk⟩ ω = y} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, delElemFun]
        by_cases ha : act τ ω
        · simp only [ha, ↓reduceDIte, true_and]
          constructor
          · intro hsome
            by_cases hex : ∃ ν' ∈ Sfun τ ω, P.Y ⟨τ + 1, hτk⟩ ω ∈ A ν'
            · simp only [hex, ↓reduceDIte, Option.some.injEq] at hsome
              have hspec := hex.choose_spec
              rw [hsome] at hspec
              exact ⟨hspec.1, P.Y ⟨τ + 1, hτk⟩ ω, hspec.2, rfl⟩
            · simp [hex] at hsome
          · rintro ⟨hν, y, hy, hY⟩
            have hY' : P.Y ⟨τ + 1, hτk⟩ ω ∈ A ν := hY ▸ hy
            have hex : ∃ ν' ∈ Sfun τ ω, P.Y ⟨τ + 1, hτk⟩ ω ∈ A ν' := ⟨ν, hν, hY'⟩
            simp only [hex, ↓reduceDIte, Option.some.injEq]
            by_contra hne
            exact Finset.disjoint_left.mp (hA.pairwise_disjoint hne) hex.choose_spec.2 hY'
        · simp [ha]
      rw [heq]
      refine ((ℰ'.mono (Nat.le_succ τ) _ (hact_meas τ)).inter
        (ℰ'.mono (Nat.le_succ τ) _ (hS_meas τ ν))).inter ?_
      exact MeasurableSet.biUnion (A ν).countable_toSet fun y _ ↦ P.hY_meas ⟨τ + 1, hτk⟩ y
    · have hemp : {ω | delElemFun τ ω = some ν} = ∅ := by
        ext ω; simp [delElemFun, act, hτk]
      rw [hemp]; exact @MeasurableSet.empty _ (ℰ' (τ + 1))
  · -- `hstep_no_del`
    by_cases ha : act τ ω
    · have hno : ¬ ∃ ν ∈ Sfun τ ω, P.Y ⟨τ + 1, ha.1⟩ ω ∈ A ν := by
        simpa [delBitFun, ha] using hbit
      have ha' : τ + 1 < k ∧
          0 < totalWeight (gameStateAux P A τ ω).1 (gameStateAux P A τ ω).2 := ha
      have hstate : gameStateAux P A (τ + 1) ω =
          (Sfun τ ω, fun ν ↦ kmeansCost (A ν) (P.centers (τ + 2) ω)) := by
        simp only [gameStateAux, Sfun] at hno ⊢
        simp only [ha', and_self, hno, ↓reduceDIte]
      obtain ⟨_, hw⟩ := hactive_inv τ ω ha
      refine ⟨by simp [Sfun, hstate], fun ν _ ↦ ?_⟩
      simp only [wfun, hstate, hw ν]
      exact kmeansCost_anti _ (P.centers_nonempty (Nat.succ_pos τ) ω)
        (P.centers_mono (Nat.le_succ _) ω)
    · have ha' : ¬(τ + 1 < k ∧
          0 < totalWeight (gameStateAux P A τ ω).1 (gameStateAux P A τ ω).2) := ha
      have hstate : gameStateAux P A (τ + 1) ω = gameStateAux P A τ ω := by
        simp only [gameStateAux, ha', ↓reduceDIte]
      exact ⟨by simp [Sfun, hstate], fun ν _ ↦ by simp [wfun, hstate]⟩
  · -- `hstep_del`
    by_cases ha : act τ ω
    · have hex : ∃ ν ∈ Sfun τ ω, P.Y ⟨τ + 1, ha.1⟩ ω ∈ A ν := by
        simpa [delBitFun, ha] using hbit
      have hne : (Sfun τ ω).Nonempty := ⟨hex.choose, hex.choose_spec.1⟩
      have ha' : τ + 1 < k ∧
          0 < totalWeight (gameStateAux P A τ ω).1 (gameStateAux P A τ ω).2 := ha
      have hstate : gameStateAux P A (τ + 1) ω =
          ((Sfun τ ω).erase hex.choose, fun ν ↦ kmeansCost (A ν) (P.centers (τ + 2) ω)) := by
        simp only [gameStateAux, Sfun] at hex ⊢
        simp only [ha', and_self, hex, ↓reduceDIte]
      obtain ⟨_, hw⟩ := hactive_inv τ ω ha
      refine ⟨hne, ha.2, hex.choose, hex.choose_spec.1, by simp [delElemFun, ha, hex],
        by simp [Sfun, hstate], fun ν _ ↦ ?_⟩
      simp only [wfun, hstate, hw ν]
      exact kmeansCost_anti _ (P.centers_nonempty (Nat.succ_pos τ) ω)
        (P.centers_mono (Nat.le_succ _) ω)
    · simp [delBitFun, ha] at hbit
  · -- `hcond_no_del`
    symm
    have hmeas_rhs : Measurable[ℰ' τ] (fun ω ↦ 1 - delProbFun τ ω) :=
      measurable_const.sub (hdelProb_meas τ)
    have hint_lhs : Integrable (fun ω ↦ if delBitFun τ ω = false then (1 : ℝ) else 0) μ := by
      have hm : Measurable (fun ω ↦ if delBitFun τ ω = false then (1 : ℝ) else 0) := by
        have hnot : MeasurableSet {ω | delBitFun τ ω = false} := by
          have heq : {ω | delBitFun τ ω = false} = {ω | delBitFun τ ω = true}ᶜ := by
            ext ω; simp
          rw [heq]
          by_cases hτk : τ + 1 < k
          · have hbit_m : MeasurableSet[ℰ' (τ + 1)] {ω | delBitFun τ ω = true} := by
              have heq2 : {ω | delBitFun τ ω = true} =
                  {ω | act τ ω} ∩ ⋃ ν : Fin k, ({ω | ν ∈ Sfun τ ω} ∩
                    ⋃ y ∈ A ν, {ω | P.Y ⟨τ + 1, hτk⟩ ω = y}) := by
                ext ω
                simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, delBitFun]
                by_cases ha : act τ ω
                · simp only [ha, ↓reduceDIte, decide_eq_true_eq, true_and]
                  constructor
                  · rintro ⟨ν, hν, hY⟩; exact ⟨ν, hν, P.Y ⟨τ + 1, hτk⟩ ω, hY, rfl⟩
                  · rintro ⟨ν, hν, y, hy, hY⟩; exact ⟨ν, hν, hY ▸ hy⟩
                · simp [ha]
              rw [heq2]
              refine (ℰ'.mono (Nat.le_succ τ) _ (hact_meas τ)).inter ?_
              refine MeasurableSet.iUnion fun ν ↦ (ℰ'.mono (Nat.le_succ τ) _ (hS_meas τ ν)).inter ?_
              exact MeasurableSet.biUnion (A ν).countable_toSet fun y _ ↦ P.hY_meas ⟨τ + 1, hτk⟩ y
            exact (ℰ'.le (τ + 1) _ hbit_m).compl
          · have hemp : {ω | delBitFun τ ω = true} = ∅ := by ext ω; simp [delBitFun, act, hτk]
            rw [hemp]; exact MeasurableSet.empty.compl
        exact measurable_const.ite hnot measurable_const
      exact Integrable.of_bound hm.aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
    have hint_rhs : Integrable (fun ω ↦ 1 - delProbFun τ ω) μ := by
      refine Integrable.of_bound (hmeas_rhs.mono (ℰ'.le τ) le_rfl).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ ?_)
      have h0 : 0 ≤ delProbFun τ ω := by
        dsimp only [delProbFun]; split_ifs
        · exact Finset.sum_nonneg fun y _ ↦ P.q_nonneg _ ω y
        · exact le_rfl
      have h1 : delProbFun τ ω ≤ 1 := by
        dsimp only [delProbFun]; split_ifs with ha
        · have hsub : (Sfun τ ω).biUnion A ⊆ X := by
            rw [← hA.biUnion_eq]
            exact Finset.biUnion_subset_biUnion_of_subset_left A (Finset.subset_univ _)
          calc
            ∑ y ∈ (Sfun τ ω).biUnion A, P.q ⟨τ + 1, ha.1⟩ ω y
                ≤ ∑ y ∈ X, P.q ⟨τ + 1, ha.1⟩ ω y :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ ↦ P.q_nonneg _ ω y
            _ = 1 := P.q_sum_eq_one _ ω
        · exact zero_le_one
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    refine ae_eq_condExp_of_forall_setIntegral_eq (ℰ'.le τ) hint_lhs
      (fun _ _ _ ↦ hint_rhs.integrableOn) (fun E hE _ ↦ ?_)
      hmeas_rhs.stronglyMeasurable.aestronglyMeasurable
    by_cases hτk : τ + 1 < k
    · let f : Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun ω y ↦
        if act τ ω then (if y ∈ (Sfun τ ω).biUnion A then 0 else 1) else 1
      have hf_meas : ∀ y ∈ X, Measurable[P.ℱ (τ + 1)] (fun ω ↦ f ω y) := fun y _ ↦ by
        have hmem_m : MeasurableSet[ℰ' τ] {ω | y ∈ (Sfun τ ω).biUnion A} := by
          let S_y : Finset (Fin k) := Finset.univ.filter fun ν : Fin k ↦ y ∈ A ν
          have heq : {ω | y ∈ (Sfun τ ω).biUnion A} =
              ⋃ ν ∈ S_y, {ω | ν ∈ Sfun τ ω} := by
            ext ω
            simp only [Set.mem_ofPred_eq, Finset.mem_biUnion, Set.mem_iUnion, S_y,
              Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨ν, h1, h2⟩ ↦ ⟨ν, h2, h1⟩, fun ⟨ν, h1, h2⟩ ↦ ⟨ν, h2, h1⟩⟩
          rw [heq]
          exact MeasurableSet.biUnion S_y.countable_toSet fun ν _ ↦ hS_meas τ ν
        exact Measurable.ite (hact_meas τ)
          (Measurable.ite hmem_m measurable_const measurable_const) measurable_const
      have hf_bdd : ∀ y ∈ X, ∃ M : ℝ, ∀ ω, |f ω y| ≤ M := fun y _ ↦
        ⟨1, fun ω ↦ by dsimp only [f]; split_ifs <;> norm_num⟩
      have hcongr_L : ∀ ω, (if delBitFun τ ω = false then (1 : ℝ) else 0) =
          f ω (P.Y ⟨τ + 1, hτk⟩ ω) := fun ω ↦ by
        dsimp only [delBitFun, f]
        by_cases ha : act τ ω
        · simp only [ha, ↓reduceDIte, ↓reduceIte, decide_eq_false_iff_not, Finset.mem_biUnion]
          split_ifs <;> rfl
        · simp [ha]
      have hcongr_R : ∀ ω, 1 - delProbFun τ ω =
          ∑ y ∈ X, P.q ⟨τ + 1, hτk⟩ ω y * f ω y := fun ω ↦ by
        dsimp only [delProbFun, f]
        by_cases ha : act τ ω
        · simp only [ha, ↓reduceDIte, ↓reduceIte]
          have hsub : (Sfun τ ω).biUnion A ⊆ X := by
            rw [← hA.biUnion_eq]
            exact Finset.biUnion_subset_biUnion_of_subset_left A (Finset.subset_univ _)
          have hsplit : ∑ y ∈ X, P.q ⟨τ + 1, ha.1⟩ ω y =
              (∑ y ∈ (Sfun τ ω).biUnion A, P.q ⟨τ + 1, ha.1⟩ ω y) +
                ∑ y ∈ X \ (Sfun τ ω).biUnion A, P.q ⟨τ + 1, ha.1⟩ ω y :=
            (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
          have hsum_f : ∑ y ∈ X, P.q ⟨τ + 1, ha.1⟩ ω y *
              (if y ∈ (Sfun τ ω).biUnion A then (0 : ℝ) else 1) =
              ∑ y ∈ X \ (Sfun τ ω).biUnion A, P.q ⟨τ + 1, ha.1⟩ ω y := by
            rw [← Finset.sum_subset Finset.sdiff_subset]
            · refine Finset.sum_congr rfl fun y hy ↦ ?_
              have hnot := (Finset.mem_sdiff.mp hy).2
              simp [hnot]
            · intro y hyX hnot
              have hmem : y ∈ (Sfun τ ω).biUnion A := by
                by_contra h1; exact hnot (Finset.mem_sdiff.mpr ⟨hyX, h1⟩)
              simp [hmem]
          rw [hsum_f]
          linarith [P.q_sum_eq_one ⟨τ + 1, ha.1⟩ ω]
        · simp only [ha, ↓reduceDIte, ↓reduceIte, sub_zero, mul_one, P.q_sum_eq_one]
      simp_rw [hcongr_L, hcongr_R]
      exact (P.setIntegral_eval_Y_eq ⟨τ + 1, hτk⟩ hE f hf_meas hf_bdd).symm
    · refine setIntegral_congr_fun (ℰ'.le τ _ hE) fun ω _ ↦ ?_
      simp [delBitFun, delProbFun, act, hτk]
  · -- `hcond_del_elem`
    symm
    have hmeas_rhs : Measurable[ℰ' τ] (fun ω ↦ delProbFun τ ω * πFun τ ω ν) :=
      (hdelProb_meas τ).mul (hπ_meas τ ν)
    have hint_lhs : Integrable
        (fun ω ↦ if delBitFun τ ω = true ∧ delElemFun τ ω = some ν then (1 : ℝ) else 0) μ := by
      have hm : Measurable
          (fun ω ↦ if delBitFun τ ω = true ∧ delElemFun τ ω = some ν then (1 : ℝ) else 0) := by
        by_cases hτk : τ + 1 < k
        · have heq : {ω | delBitFun τ ω = true ∧ delElemFun τ ω = some ν} =
              {ω | act τ ω} ∩ {ω | ν ∈ Sfun τ ω} ∩ ⋃ y ∈ A ν, {ω | P.Y ⟨τ + 1, hτk⟩ ω = y} := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, delBitFun, delElemFun]
            by_cases ha : act τ ω
            · simp only [ha, ↓reduceDIte, decide_eq_true_eq, true_and]
              constructor
              · rintro ⟨hex, hsome⟩
                simp only [hex, ↓reduceDIte, Option.some.injEq] at hsome
                have hspec := hex.choose_spec
                rw [hsome] at hspec
                exact ⟨hspec.1, P.Y ⟨τ + 1, hτk⟩ ω, hspec.2, rfl⟩
              · rintro ⟨hν, y, hy, hY⟩
                have hY' : P.Y ⟨τ + 1, hτk⟩ ω ∈ A ν := hY ▸ hy
                have hex : ∃ ν' ∈ Sfun τ ω, P.Y ⟨τ + 1, hτk⟩ ω ∈ A ν' := ⟨ν, hν, hY'⟩
                refine ⟨hex, ?_⟩
                simp only [hex, ↓reduceDIte, Option.some.injEq]
                by_contra hne
                exact Finset.disjoint_left.mp (hA.pairwise_disjoint hne) hex.choose_spec.2 hY'
            · simp [ha]
          have hset : MeasurableSet {ω | delBitFun τ ω = true ∧ delElemFun τ ω = some ν} := by
            rw [heq]
            refine ((ℰ'.le τ _ (hact_meas τ)).inter (ℰ'.le τ _ (hS_meas τ ν))).inter ?_
            exact MeasurableSet.biUnion (A ν).countable_toSet fun y _ ↦
              P.ℱ.le (τ + 2) _ (P.hY_meas ⟨τ + 1, hτk⟩ y)
          exact measurable_const.ite hset measurable_const
        · have h0 : (fun ω ↦ if delBitFun τ ω = true ∧ delElemFun τ ω = some ν
              then (1 : ℝ) else 0) = fun _ ↦ 0 := by
            ext ω; simp [delBitFun, act, hτk]
          rw [h0]; exact measurable_const
      exact Integrable.of_bound hm.aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
    have hprod_eq : ∀ ω, delProbFun τ ω * πFun τ ω ν =
        if h : act τ ω then if ν ∈ Sfun τ ω then ∑ y ∈ A ν, P.q ⟨τ + 1, h.1⟩ ω y else 0 else 0 :=
      fun ω ↦ by
        dsimp only [delProbFun, πFun]
        by_cases ha : act τ ω
        · simp only [ha, ↓reduceDIte]
          by_cases hν : ν ∈ Sfun τ ω
          · simp only [hν, ↓reduceIte]
            have hden := ne_of_gt (hqU_pos τ ω ha)
            field_simp [hden]
          · simp [hν]
        · simp [ha]
    have hint_rhs : Integrable (fun ω ↦ delProbFun τ ω * πFun τ ω ν) μ := by
      refine Integrable.of_bound (hmeas_rhs.mono (ℰ'.le τ) le_rfl).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ ?_)
      rw [hprod_eq ω, Real.norm_eq_abs]
      split_ifs with ha hν
      · have hsub : A ν ⊆ X := by
          rw [← hA.biUnion_eq]; exact Finset.subset_biUnion_of_mem A (Finset.mem_univ ν)
        have hnn : 0 ≤ ∑ y ∈ A ν, P.q ⟨τ + 1, ha.1⟩ ω y :=
          Finset.sum_nonneg fun y _ ↦ P.q_nonneg _ ω y
        rw [abs_of_nonneg hnn]
        calc
          ∑ y ∈ A ν, P.q ⟨τ + 1, ha.1⟩ ω y ≤ ∑ y ∈ X, P.q ⟨τ + 1, ha.1⟩ ω y :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ ↦ P.q_nonneg _ ω y
          _ = 1 := P.q_sum_eq_one _ ω
      · norm_num
      · norm_num
    refine ae_eq_condExp_of_forall_setIntegral_eq (ℰ'.le τ) hint_lhs
      (fun _ _ _ ↦ hint_rhs.integrableOn) (fun E hE _ ↦ ?_)
      hmeas_rhs.stronglyMeasurable.aestronglyMeasurable
    by_cases hτk : τ + 1 < k
    · let f : Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun ω y ↦
        if act τ ω ∧ ν ∈ Sfun τ ω ∧ y ∈ A ν then 1 else 0
      have hf_meas : ∀ y ∈ X, Measurable[P.ℱ (τ + 1)] (fun ω ↦ f ω y) := fun y _ ↦ by
        have hset : MeasurableSet[ℰ' τ] {ω | act τ ω ∧ ν ∈ Sfun τ ω ∧ y ∈ A ν} := by
          by_cases hy : y ∈ A ν
          · have heq : {ω | act τ ω ∧ ν ∈ Sfun τ ω ∧ y ∈ A ν} =
                {ω | act τ ω} ∩ {ω | ν ∈ Sfun τ ω} := by ext ω; simp [hy]
            rw [heq]; exact (hact_meas τ).inter (hS_meas τ ν)
          · have hemp : {ω | act τ ω ∧ ν ∈ Sfun τ ω ∧ y ∈ A ν} = ∅ := by ext ω; simp [hy]
            rw [hemp]; exact @MeasurableSet.empty _ (ℰ' τ)
        exact Measurable.ite hset measurable_const measurable_const
      have hf_bdd : ∀ y ∈ X, ∃ M : ℝ, ∀ ω, |f ω y| ≤ M := fun y _ ↦
        ⟨1, fun ω ↦ by dsimp only [f]; split_ifs <;> norm_num⟩
      have hcongr_L : ∀ ω,
          (if delBitFun τ ω = true ∧ delElemFun τ ω = some ν then (1 : ℝ) else 0) =
          f ω (P.Y ⟨τ + 1, hτk⟩ ω) := fun ω ↦ by
        dsimp only [delBitFun, delElemFun, f]
        by_cases ha : act τ ω
        · simp only [ha, ↓reduceDIte, decide_eq_true_eq, true_and]
          by_cases hcond : ν ∈ Sfun τ ω ∧ P.Y ⟨τ + 1, hτk⟩ ω ∈ A ν
          · have hex : ∃ ν' ∈ Sfun τ ω, P.Y ⟨τ + 1, hτk⟩ ω ∈ A ν' := ⟨ν, hcond.1, hcond.2⟩
            have hchoose : hex.choose = ν := by
              by_contra hne
              exact Finset.disjoint_left.mp (hA.pairwise_disjoint hne) hex.choose_spec.2 hcond.2
            simp [hcond, hex, hchoose]
          · simp only [hcond, ↓reduceIte]
            by_cases hex : ∃ ν' ∈ Sfun τ ω, P.Y ⟨τ + 1, hτk⟩ ω ∈ A ν'
            · have hne : hex.choose ≠ ν := fun heq ↦ by
                have hspec := hex.choose_spec
                rw [heq] at hspec
                exact hcond hspec
              simp [hex, hne]
            · simp [hex]
        · simp [ha]
      have hcongr_R : ∀ ω, delProbFun τ ω * πFun τ ω ν =
          ∑ y ∈ X, P.q ⟨τ + 1, hτk⟩ ω y * f ω y := fun ω ↦ by
        rw [hprod_eq ω]
        have hsub : A ν ⊆ X := by
          rw [← hA.biUnion_eq]; exact Finset.subset_biUnion_of_mem A (Finset.mem_univ ν)
        dsimp only [f]
        by_cases ha : act τ ω
        · by_cases hν : ν ∈ Sfun τ ω
          · simp only [ha, hν, ↓reduceDIte, ↓reduceIte, true_and]
            rw [← Finset.sum_subset hsub]
            · exact Finset.sum_congr rfl fun y hy ↦ by simp [hy]
            · intro y _ hnot; simp [hnot]
          · simp [ha, hν]
        · simp [ha]
      simp_rw [hcongr_L, hcongr_R]
      exact (P.setIntegral_eval_Y_eq ⟨τ + 1, hτk⟩ hE f hf_meas hf_bdd).symm
    · refine setIntegral_congr_fun (ℰ'.le τ _ hE) fun ω _ ↦ ?_
      rw [hprod_eq ω]
      simp [delBitFun, act, hτk]

private theorem uncoveredSamplingGame_avgWeight_eq [IsFiniteMeasure μ]
    (P : NoisyKMeansProcess μ X k ε)
    {A : Fin k → Finset (EuclideanSpace ℝ (Fin d))} (hA : IsOptimalPartition X k A)
    {τ : ℕ} (hτk : τ < k) (ω : Ω) :
    (uncoveredSamplingGame P hA).avgWeight τ ω = uncoveredAvgCost P A (τ + 1) ω := by
  rcases gameStateAux_invariant P hA τ hτk ω with ⟨hS, hw⟩ | ⟨htw0, hcost0⟩
  · rw [BetaSamplingGame.avgWeight_eq, uncoveredAvgCost_eq_ite, uncoveredCount_eq_card,
      uncoveredPoints_eq_biUnion]
    change totalWeight (gameStateAux P A τ ω).1 (gameStateAux P A τ ω).2 /
        (((gameStateAux P A τ ω).1).card : ℝ) =
      if (uncoveredClusters P A (τ + 1) ω).card = 0 then 0
      else kmeansCost ((uncoveredClusters P A (τ + 1) ω).biUnion A) (P.centers (τ + 1) ω) /
        ((uncoveredClusters P A (τ + 1) ω).card : ℝ)
    rw [hS, kmeansCost_biUnion _ A (fun i _ j _ hij ↦ hA.pairwise_disjoint hij), totalWeight_eq_sum]
    have hsum : ∑ ν ∈ uncoveredClusters P A (τ + 1) ω, (gameStateAux P A τ ω).2 ν =
        ∑ ν ∈ uncoveredClusters P A (τ + 1) ω, kmeansCost (A ν) (P.centers (τ + 1) ω) :=
      Finset.sum_congr rfl fun ν _ ↦ hw ν
    rw [hsum]
    by_cases hc : (uncoveredClusters P A (τ + 1) ω).card = 0
    · simp [hc]
    · simp [hc]
  · rw [BetaSamplingGame.avgWeight_eq, uncoveredAvgCost_eq_ite]
    change totalWeight (gameStateAux P A τ ω).1 (gameStateAux P A τ ω).2 /
        (((gameStateAux P A τ ω).1).card : ℝ) =
      if uncoveredCount P A (τ + 1) ω = 0 then 0
      else kmeansCost (uncoveredPoints P A (τ + 1) ω) (P.centers (τ + 1) ω) /
        (uncoveredCount P A (τ + 1) ω : ℝ)
    rw [htw0, hcost0, zero_div]
    simp

/-- **Lemma 4.7 (`lem:future-uncovered`, `main.tex:842-1012`)**:
For every round $1 \le s \le k$,
$\mathbf{E}[\rho_k \mid \mathcal{F}_s] \le r^2 \rho_s$ almost surely. -/
theorem future_uncovered_bound [IsFiniteMeasure μ] (P : NoisyKMeansProcess μ X k ε)
    {A : Fin k → Finset (EuclideanSpace ℝ (Fin d))} (hA : IsOptimalPartition X k A)
    {s : ℕ} (hs1 : 1 ≤ s) (hsk : s ≤ k) :
    μ[uncoveredAvgCost P A k | P.ℱ s] ≤ᵐ[μ]
      fun ω ↦ (noiseRatio ε) ^ 2 * uncoveredAvgCost P A s ω := by
  classical
  by_cases hlt : s < k
  · let G := uncoveredSamplingGame P hA
    have hbound := G.improved_sampling_bound (s := s - 1) (k := k - 1) (by omega)
    have hℱeq : G.ℰ (s - 1) = P.ℱ s := by
      change P.ℱ ((s - 1) + 1) = P.ℱ s
      rw [Nat.sub_add_cancel hs1]
    have havg_k : G.avgWeight (k - 1) = uncoveredAvgCost P A k := by
      ext ω
      have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel P.hk1
      have := uncoveredSamplingGame_avgWeight_eq P hA (τ := k - 1) (by omega) ω
      simpa only [hk_sub] using this
    have havg_s : G.avgWeight (s - 1) = uncoveredAvgCost P A s := by
      ext ω
      have hs_sub : s - 1 + 1 = s := Nat.sub_add_cancel hs1
      have := uncoveredSamplingGame_avgWeight_eq P hA (τ := s - 1) (by omega) ω
      simpa only [hs_sub] using this
    rw [hℱeq, havg_k, havg_s] at hbound
    exact hbound
  · have hsk_eq : s = k := by omega
    subst hsk_eq
    let gρ : (Fin s → X) → ℝ := fun seq ↦
      let C := Finset.univ.image fun i : Fin s ↦ (seq i).1
      let U := Finset.univ.filter fun ν : Fin s ↦ ¬ (C ∩ A ν).Nonempty
      if U.card = 0 then 0 else kmeansCost (U.biUnion A) C / U.card
    have hprefix : uncoveredAvgCost P A s =
        fun ω ↦ gρ (fun i : Fin s ↦ ⟨P.Y ⟨i.1, i.2⟩ ω, P.hY_mem _ ω⟩) := by
      ext ω
      simp only [gρ, uncoveredAvgCost_eq_ite, uncoveredCount_eq_card, uncoveredPoints_eq_biUnion,
        uncoveredClusters_eq_filter, P.centers_eq_prefix_image le_rfl ω]
    have hmeas : Measurable[P.ℱ s] (uncoveredAvgCost P A s) := by
      rw [hprefix]; exact P.measurable_of_prefix le_rfl gρ
    have hint : Integrable (uncoveredAvgCost P A s) μ := by
      rw [hprefix]; exact P.integrable_of_prefix le_rfl gρ
    have hce : μ[uncoveredAvgCost P A s | P.ℱ s] =ᵐ[μ] uncoveredAvgCost P A s :=
      Filter.EventuallyEq.of_eq
        (condExp_of_stronglyMeasurable (P.ℱ.le s) hmeas.stronglyMeasurable hint)
    filter_upwards [hce] with ω hω
    rw [hω]
    have hr1 : 1 ≤ noiseRatio ε := one_le_noiseRatio P.hε0 P.hε1
    have hr2 : 1 ≤ (noiseRatio ε) ^ 2 := by nlinarith
    have hnn := uncoveredAvgCost_nonneg P A s ω
    nlinarith

end SamplingGameReduction

section MainTheorem

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {d : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))} {k : ℕ} {ε : ℝ}

/-- **Lemma 4.8 (`lem:uncovered-upper-bound`, `main.tex:1019-1024`)**:
$\mathbf{E}[\varphi(U_k, C_k)] \le r^2 \mathbf{E}[\Psi_k]$. -/
theorem uncovered_upper_bound [IsFiniteMeasure μ] (P : NoisyKMeansProcess μ X k ε)
    {A : Fin k → Finset (EuclideanSpace ℝ (Fin d))} (hA : IsOptimalPartition X k A) :
    ∫ ω, kmeansCost (uncoveredPoints P A k ω) (P.centers k ω) ∂μ ≤
      (noiseRatio ε) ^ 2 * ∫ ω, potential P A ω ∂μ := by
  classical
  have hpoint : ∀ ω, kmeansCost (uncoveredPoints P A k ω) (P.centers k ω) =
      ∑ s ∈ Finset.Icc 2 k, wastedInd P A s ω * uncoveredAvgCost P A k ω := fun ω ↦ by
    rw [kmeansCost_uncoveredPoints_eq_mul, uncoveredCount_final_eq_sum_wasted P hA ω,
      Finset.sum_mul]
  have hint_rhok : Integrable (uncoveredAvgCost P A k) μ := by
    let gρ : (Fin k → X) → ℝ := fun seq ↦
      let C := Finset.univ.image fun i : Fin k ↦ (seq i).1
      let U := Finset.univ.filter fun ν : Fin k ↦ ¬ (C ∩ A ν).Nonempty
      if U.card = 0 then 0 else kmeansCost (U.biUnion A) C / U.card
    have hprefix : uncoveredAvgCost P A k =
        fun ω ↦ gρ (fun i : Fin k ↦ ⟨P.Y i ω, P.hY_mem _ ω⟩) := by
      ext ω
      simp only [gρ, uncoveredAvgCost_eq_ite, uncoveredCount_eq_card, uncoveredPoints_eq_biUnion,
        uncoveredClusters_eq_filter, P.centers_eq_prefix_image le_rfl ω]
    rw [hprefix]
    exact P.integrable_of_prefix le_rfl gρ
  have hint_lhs : ∀ s ∈ Finset.Icc 2 k,
      Integrable (fun ω ↦ wastedInd P A s ω * uncoveredAvgCost P A k ω) μ := fun s hs ↦ by
    have hs1 : 1 ≤ s := by simp only [Finset.mem_Icc] at hs; omega
    have hsk : s ≤ k := (Finset.mem_Icc.mp hs).2
    let glhs : (Fin k → X) → ℝ := fun seq ↦
      let Cprev := Finset.univ.image fun i : Fin (s - 1) ↦ (seq ⟨i.1, by omega⟩).1
      let Hprev := (Finset.univ.filter fun ν : Fin k ↦ (Cprev ∩ A ν).Nonempty).biUnion A
      let Ival : ℝ := if (seq ⟨s - 1, by omega⟩).1 ∈ Hprev then 1 else 0
      let Ck := Finset.univ.image fun i : Fin k ↦ (seq i).1
      let Uk := Finset.univ.filter fun ν : Fin k ↦ ¬ (Ck ∩ A ν).Nonempty
      let rhok : ℝ := if Uk.card = 0 then 0 else kmeansCost (Uk.biUnion A) Ck / Uk.card
      Ival * rhok
    have hprefix : (fun ω ↦ wastedInd P A s ω * uncoveredAvgCost P A k ω) =
        fun ω ↦ glhs (fun i : Fin k ↦ ⟨P.Y i ω, P.hY_mem _ ω⟩) := by
      ext ω
      simp only [glhs, wastedInd_of_mem P A hs1 hsk, coveredPoints_eq_biUnion,
        coveredClusters_eq_filter, uncoveredAvgCost_eq_ite, uncoveredCount_eq_card,
        uncoveredPoints_eq_biUnion, uncoveredClusters_eq_filter,
        P.centers_eq_prefix_image (by omega : s - 1 ≤ k) ω, P.centers_eq_prefix_image le_rfl ω]
    rw [hprefix]
    exact P.integrable_of_prefix le_rfl glhs
  have hint_rhs : ∀ s ∈ Finset.Icc 2 k,
      Integrable (fun ω ↦ wastedInd P A s ω * uncoveredAvgCost P A s ω) μ := fun s hs ↦ by
    have hs1 : 1 ≤ s := by simp only [Finset.mem_Icc] at hs; omega
    have hsk : s ≤ k := (Finset.mem_Icc.mp hs).2
    let grhs : (Fin s → X) → ℝ := fun seq ↦
      let Cprev := Finset.univ.image fun i : Fin (s - 1) ↦ (seq ⟨i.1, by omega⟩).1
      let Hprev := (Finset.univ.filter fun ν : Fin k ↦ (Cprev ∩ A ν).Nonempty).biUnion A
      let Ival : ℝ := if (seq ⟨s - 1, by omega⟩).1 ∈ Hprev then 1 else 0
      let Cs := Finset.univ.image fun i : Fin s ↦ (seq i).1
      let Us := Finset.univ.filter fun ν : Fin k ↦ ¬ (Cs ∩ A ν).Nonempty
      let rhos : ℝ := if Us.card = 0 then 0 else kmeansCost (Us.biUnion A) Cs / Us.card
      Ival * rhos
    have hprefix : (fun ω ↦ wastedInd P A s ω * uncoveredAvgCost P A s ω) =
        fun ω ↦ grhs (fun i : Fin s ↦ ⟨P.Y ⟨i.1, lt_of_lt_of_le i.2 hsk⟩ ω, P.hY_mem _ ω⟩) := by
      ext ω
      simp only [grhs, wastedInd_of_mem P A hs1 hsk, coveredPoints_eq_biUnion,
        coveredClusters_eq_filter, uncoveredAvgCost_eq_ite, uncoveredCount_eq_card,
        uncoveredPoints_eq_biUnion, uncoveredClusters_eq_filter,
        P.centers_eq_prefix_image (by omega : s - 1 ≤ k) ω, P.centers_eq_prefix_image hsk ω]
    rw [hprefix]
    exact P.integrable_of_prefix hsk grhs
  have hstep : ∀ s ∈ Finset.Icc 2 k,
      ∫ ω, wastedInd P A s ω * uncoveredAvgCost P A k ω ∂μ ≤
        (noiseRatio ε) ^ 2 * ∫ ω, wastedInd P A s ω * uncoveredAvgCost P A s ω ∂μ := by
    intro s hs
    have hs1 : 1 ≤ s := by simp only [Finset.mem_Icc] at hs; omega
    have hsk : s ≤ k := (Finset.mem_Icc.mp hs).2
    let E : Set Ω := {ω | P.Y ⟨s - 1, by omega⟩ ω ∈ coveredPoints P A (s - 1) ω}
    have hE_meas : MeasurableSet[P.ℱ s] E := by
      let QE : (Fin s → X) → Prop := fun seq ↦
        (seq ⟨s - 1, by omega⟩).1 ∈
          (Finset.univ.filter fun ν : Fin k ↦
            ((Finset.univ.image fun i : Fin (s - 1) ↦ (seq ⟨i.1, by omega⟩).1) ∩
              A ν).Nonempty).biUnion A
      have heq : E = {ω | QE fun i : Fin s ↦
          ⟨P.Y ⟨i.1, lt_of_lt_of_le i.2 hsk⟩ ω, P.hY_mem _ ω⟩} := by
        ext ω
        simp only [Set.mem_ofPred_eq, QE, E, coveredPoints_eq_biUnion, coveredClusters_eq_filter,
          P.centers_eq_prefix_image (by omega : s - 1 ≤ k) ω]
      rw [heq]
      exact P.measurableSet_of_prefix hsk QE
    have hE_m0 : MeasurableSet E := P.ℱ.le s _ hE_meas
    have hind_k : (fun ω ↦ wastedInd P A s ω * uncoveredAvgCost P A k ω) =
        E.indicator (uncoveredAvgCost P A k) := by
      ext ω
      rw [wastedInd_of_mem P A hs1 hsk]
      by_cases hmem : P.Y ⟨s - 1, by omega⟩ ω ∈ coveredPoints P A (s - 1) ω
      · have hE' : ω ∈ E := hmem
        simp [hmem, Set.indicator_of_mem hE']
      · have hE' : ω ∉ E := hmem
        simp [hmem, Set.indicator_of_notMem hE']
    have hind_s : (fun ω ↦ wastedInd P A s ω * uncoveredAvgCost P A s ω) =
        E.indicator (uncoveredAvgCost P A s) := by
      ext ω
      rw [wastedInd_of_mem P A hs1 hsk]
      by_cases hmem : P.Y ⟨s - 1, by omega⟩ ω ∈ coveredPoints P A (s - 1) ω
      · have hE' : ω ∈ E := hmem
        simp [hmem, Set.indicator_of_mem hE']
      · have hE' : ω ∉ E := hmem
        simp [hmem, Set.indicator_of_notMem hE']
    have hint_rhos : Integrable (uncoveredAvgCost P A s) μ := by
      let gρs : (Fin s → X) → ℝ := fun seq ↦
        let C := Finset.univ.image fun i : Fin s ↦ (seq i).1
        let U := Finset.univ.filter fun ν : Fin k ↦ ¬ (C ∩ A ν).Nonempty
        if U.card = 0 then 0 else kmeansCost (U.biUnion A) C / U.card
      have hprefix : uncoveredAvgCost P A s =
          fun ω ↦ gρs (fun i : Fin s ↦ ⟨P.Y ⟨i.1, lt_of_lt_of_le i.2 hsk⟩ ω, P.hY_mem _ ω⟩) := by
        ext ω
        simp only [gρs, uncoveredAvgCost_eq_ite, uncoveredCount_eq_card, uncoveredPoints_eq_biUnion,
          uncoveredClusters_eq_filter, P.centers_eq_prefix_image hsk ω]
      rw [hprefix]
      exact P.integrable_of_prefix hsk gρs
    rw [hind_k, hind_s, integral_indicator hE_m0, integral_indicator hE_m0,
      ← setIntegral_condExp (P.ℱ.le s) hint_rhok hE_meas, ← integral_const_mul]
    refine setIntegral_mono_ae_restrict integrable_condExp.integrableOn
      (hint_rhos.const_mul _).integrableOn ?_
    exact ae_restrict_of_ae (future_uncovered_bound P hA hs1 hsk)
  simp_rw [hpoint, potential_eq_sum]
  rw [MeasureTheory.integral_finsetSum (Finset.Icc 2 k) hint_lhs,
    MeasureTheory.integral_finsetSum (Finset.Icc 2 k) hint_rhs, Finset.mul_sum]
  exact Finset.sum_le_sum hstep

/-- **Theorem 1.1 (`thm:main`, `main.tex:125-134, 1026-1051`)**:
For every dataset $X \subset \mathbb{R}^d$, $1 \le k \le |X|$, $0 \le \varepsilon < 1$, and
adaptive $\varepsilon$-noisy $k$-means++ execution `P`,
$$\mathbf{E}[\varphi(X, C)] \le 8 (\ln k + 2)
\left(\frac{1 + \varepsilon}{1 - \varepsilon}\right)^4 \mathrm{OPT}_k(X).$$ -/
theorem noisy_kmeanspp_expected_cost_bound [IsProbabilityMeasure μ]
    (P : NoisyKMeansProcess μ X k ε) :
    ∫ ω, kmeansCost X (P.finalCenters ω) ∂μ ≤
      8 * (Real.log k + 2) * (noiseRatio ε) ^ 4 * optCost X k := by
  classical
  obtain ⟨A, hA⟩ := exists_optimal_partition P.hk1 P.hkk
  have hsplit : ∀ ω, kmeansCost X (P.finalCenters ω) =
      kmeansCost (coveredPoints P A k ω) (P.centers k ω) +
        kmeansCost (uncoveredPoints P A k ω) (P.centers k ω) := fun ω ↦ by
    rw [P.finalCenters_eq]
    exact kmeansCost_eq_covered_add_uncovered P hA k ω (P.centers k ω)
  have hint_cov :
      Integrable (fun ω ↦ kmeansCost (coveredPoints P A k ω) (P.centers k ω)) μ := by
    let gcov : (Fin k → X) → ℝ := fun seq ↦
      let C := Finset.univ.image fun i : Fin k ↦ (seq i).1
      kmeansCost ((Finset.univ.filter fun ν : Fin k ↦ (C ∩ A ν).Nonempty).biUnion A) C
    have hprefix : (fun ω ↦ kmeansCost (coveredPoints P A k ω) (P.centers k ω)) =
        fun ω ↦ gcov (fun i : Fin k ↦ ⟨P.Y i ω, P.hY_mem _ ω⟩) := by
      ext ω
      simp only [gcov, coveredPoints_eq_biUnion, coveredClusters_eq_filter,
        P.centers_eq_prefix_image le_rfl ω]
    rw [hprefix]
    exact P.integrable_of_prefix le_rfl gcov
  have hint_uncov :
      Integrable (fun ω ↦ kmeansCost (uncoveredPoints P A k ω) (P.centers k ω)) μ := by
    let gunc : (Fin k → X) → ℝ := fun seq ↦
      let C := Finset.univ.image fun i : Fin k ↦ (seq i).1
      kmeansCost ((Finset.univ.filter fun ν : Fin k ↦ ¬ (C ∩ A ν).Nonempty).biUnion A) C
    have hprefix : (fun ω ↦ kmeansCost (uncoveredPoints P A k ω) (P.centers k ω)) =
        fun ω ↦ gunc (fun i : Fin k ↦ ⟨P.Y i ω, P.hY_mem _ ω⟩) := by
      ext ω
      simp only [gunc, uncoveredPoints_eq_biUnion, uncoveredClusters_eq_filter,
        P.centers_eq_prefix_image le_rfl ω]
    rw [hprefix]
    exact P.integrable_of_prefix le_rfl gunc
  simp_rw [hsplit]
  rw [integral_add hint_cov hint_uncov]
  have hcov := covered_clusters_bound P hA le_rfl
  have huncov := uncovered_upper_bound P hA
  have hpot := potential_upper_bound P hA
  have hr1 : 1 ≤ noiseRatio ε := one_le_noiseRatio P.hε0 P.hε1
  have hr_le_r4 : noiseRatio ε ≤ (noiseRatio ε) ^ 4 := by
    have hr2 : 1 ≤ (noiseRatio ε) ^ 2 := by nlinarith
    have hr3 : 1 ≤ (noiseRatio ε) ^ 3 := by nlinarith
    nlinarith
  have hopt_nn : 0 ≤ optCost X k := optCost_nonneg X k
  have hstep2 : (noiseRatio ε) ^ 2 * ∫ ω, potential P A ω ∂μ ≤
      8 * (noiseRatio ε) ^ 4 * (Real.log k + 1) * optCost X k := by
    have := mul_le_mul_of_nonneg_left hpot (sq_nonneg (noiseRatio ε))
    linarith
  have hstep1 : 8 * noiseRatio ε * optCost X k ≤ 8 * (noiseRatio ε) ^ 4 * optCost X k := by
    nlinarith
  linarith

/-- **Theorem 1.1 (`thm:main`, `main.tex:125-134, 1045-1051`)**, small-noise bound:
for $0 \le \varepsilon \le 1/2$,
$$\mathbf{E}[\varphi(X, C)] \le 8 (\ln k + 2) (1 + 160 \varepsilon) \mathrm{OPT}_k(X).$$ -/
theorem noisy_kmeanspp_expected_cost_bound_small_eps [IsProbabilityMeasure μ]
    (P : NoisyKMeansProcess μ X k ε) (hε_half : ε ≤ 1 / 2) :
    ∫ ω, kmeansCost X (P.finalCenters ω) ∂μ ≤
      8 * (Real.log k + 2) * (1 + 160 * ε) * optCost X k := by
  have hmain := noisy_kmeanspp_expected_cost_bound P
  have hr4 := noiseRatio_pow_four_le P.hε0 hε_half
  have hlog : 0 ≤ Real.log k + 2 := by
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast P.hk1
    linarith [Real.log_nonneg hk_ge]
  have hopt_nn : 0 ≤ optCost X k := optCost_nonneg X k
  have hmul : 8 * (Real.log k + 2) * (noiseRatio ε) ^ 4 * optCost X k ≤
      8 * (Real.log k + 2) * (1 + 160 * ε) * optCost X k := by
    have hfac : 0 ≤ 8 * (Real.log k + 2) * optCost X k := by positivity
    have := mul_le_mul_of_nonneg_left hr4 hfac
    linarith
  exact le_trans hmain hmul

/-- **Theorem 1.1 (`thm:main`)** for any concrete discrete `AdaptiveAdversary`. -/
theorem noisy_kmeanspp_adaptive_adversary_bound (adv : AdaptiveAdversary X k ε) :
    adv.expectedCost ≤ 8 * (Real.log k + 2) * (noiseRatio ε) ^ 4 * optCost X k := by
  let _ : MeasurableSpace (Fin k → X) := ⊤
  have _ : IsProbabilityMeasure (@PMF.toMeasure _ ⊤ adv.runPMF) :=
    PMF.toMeasure.isProbabilityMeasure _
  rw [adv.expectedCost_eq_integral]
  exact noisy_kmeanspp_expected_cost_bound adv.toProcess

/-- **Theorem 1.1 (`thm:main`)**, small-noise bound ($0 \le \varepsilon \le 1/2$) for any concrete
discrete `AdaptiveAdversary`. -/
theorem noisy_kmeanspp_adaptive_adversary_bound_small_eps (adv : AdaptiveAdversary X k ε)
    (hε_half : ε ≤ 1 / 2) :
    adv.expectedCost ≤ 8 * (Real.log k + 2) * (1 + 160 * ε) * optCost X k := by
  let _ : MeasurableSpace (Fin k → X) := ⊤
  have _ : IsProbabilityMeasure (@PMF.toMeasure _ ⊤ adv.runPMF) :=
    PMF.toMeasure.isProbabilityMeasure _
  rw [adv.expectedCost_eq_integral]
  exact noisy_kmeanspp_expected_cost_bound_small_eps adv.toProcess hε_half

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness for Theorem 1.1,
`AdaptiveAdversary`, `NoisyKMeansProcess`, `IsOptimalPartition`, and `BetaSamplingGame`:
a 4-point dataset in $\mathbb{R}^2$ with $k = 2$, $\varepsilon = 1/4$, and
$\mathrm{OPT}_2(X) > 0$. -/
theorem noisy_kmeanspp_nonvacuity_witness :
    ∃ (X : Finset (EuclideanSpace ℝ (Fin 2)))
      (adv : AdaptiveAdversary X 2 (1 / 4 : ℝ))
      (A : Fin 2 → Finset (EuclideanSpace ℝ (Fin 2))),
      X.card = 4 ∧
      0 < optCost X 2 ∧
      IsOptimalPartition X 2 A ∧
      adv.expectedCost ≤ 8 * (Real.log 2 + 2) * (1 + 160 * (1 / 4 : ℝ)) * optCost X 2 := by
  classical
  let p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let p2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 4]
  let p3 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 4]
  let X : Finset (EuclideanSpace ℝ (Fin 2)) := {p0, p1, p2, p3}
  have hne01 : p0 ≠ p1 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 0; simp [p0, p1] at this
  have hne02 : p0 ≠ p2 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 1; simp [p0, p2] at this
  have hne03 : p0 ≠ p3 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 0; simp [p0, p3] at this
  have hne12 : p1 ≠ p2 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 0; simp [p1, p2] at this
  have hne13 : p1 ≠ p3 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 1; simp [p1, p3] at this
  have hne23 : p2 ≠ p3 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 0; simp [p2, p3] at this
  have hcard : X.card = 4 := by
    simp [X, hne01, hne02, hne03, hne12, hne13, hne23]
  have hXne : X.Nonempty := ⟨p0, by simp [X]⟩
  have hk1 : 1 ≤ 2 := by omega
  have hkk : 2 ≤ X.card := by omega
  let adv := exactD2Adversary X 2 (1 / 4 : ℝ) hXne hk1 hkk (by norm_num) (by norm_num)
  obtain ⟨A, hA⟩ := exists_optimal_partition hk1 hkk
  have hopt_pos : 0 < optCost X 2 := by
    -- Any 2 centers leave at least 2 of the 4 distinct points outside `C`, hence positive cost.
    have hne_pair : ∃ δ : ℝ, 0 < δ ∧ ∀ C : Finset (EuclideanSpace ℝ (Fin 2)),
        C.card = 2 → δ ≤ kmeansCost X C := by
      refine ⟨(1 / 2 : ℝ), by norm_num, fun C hC ↦ ?_⟩
      obtain ⟨c₁, c₂, _, rfl⟩ := Finset.card_eq_two.mp hC
      have hCne : ({c₁, c₂} : Finset (EuclideanSpace ℝ (Fin 2))).Nonempty :=
        Finset.insert_nonempty c₁ {c₂}
      have htri : ∀ x y c : EuclideanSpace ℝ (Fin 2),
          ‖x - y‖ ^ 2 / 2 ≤ ‖x - c‖ ^ 2 + ‖y - c‖ ^ 2 := fun x y c ↦ by
        have h1 : ‖x - y‖ ≤ ‖x - c‖ + ‖y - c‖ := by
          have : x - y = (x - c) - (y - c) := by abel
          rw [this]; exact norm_sub_le (x - c) (y - c)
        have h2 : ‖x - y‖ ^ 2 ≤ (‖x - c‖ + ‖y - c‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖x - c‖ - ‖y - c‖)]
      obtain ⟨f0, hf0m, hf0e⟩ := exists_mem_pointCost_eq p0 hCne
      obtain ⟨f1, hf1m, hf1e⟩ := exists_mem_pointCost_eq p1 hCne
      obtain ⟨f2, hf2m, hf2e⟩ := exists_mem_pointCost_eq p2 hCne
      have hsum_ge : ‖p0 - f0‖ ^ 2 + ‖p1 - f1‖ ^ 2 + ‖p2 - f2‖ ^ 2 ≤ kmeansCost X {c₁, c₂} := by
        rw [kmeansCost_eq_sum]
        simp only [X, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hne01, hne02,
          hne03, hne12, hne13, hne23, or_self, not_false_eq_true, Finset.sum_singleton]
        rw [hf0e, hf1e, hf2e]
        linarith [pointCost_nonneg p3 {c₁, c₂}]
      have hd01 : ‖p0 - p1‖ ^ 2 = 1 := by
        simp [p0, p1, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hd02 : ‖p0 - p2‖ ^ 2 = 16 := by
        simp [p0, p2, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
      have hd12 : ‖p1 - p2‖ ^ 2 = 17 := by
        simp [p1, p2, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
      have hpair : f0 = f1 ∨ f0 = f2 ∨ f1 = f2 := by
        rw [Finset.mem_insert, Finset.mem_singleton] at hf0m hf1m hf2m
        rcases hf0m with rfl | rfl <;> rcases hf1m with h1 | h1 <;> rcases hf2m with h2 | h2 <;>
          simp_all
      rcases hpair with h | h | h
      · have h01 := htri p0 p1 f0
        rw [hd01] at h01
        rw [← h] at hsum_ge
        nlinarith [sq_nonneg ‖p2 - f2‖]
      · have h02 := htri p0 p2 f0
        rw [hd02] at h02
        rw [← h] at hsum_ge
        nlinarith [sq_nonneg ‖p1 - f1‖]
      · have h12 := htri p1 p2 f1
        rw [hd12] at h12
        rw [← h] at hsum_ge
        nlinarith [sq_nonneg ‖p0 - f0‖]
    obtain ⟨δ, hδ, hlb⟩ := hne_pair
    exact lt_of_lt_of_le hδ (le_optCost_of_forall_card_eq hkk hlb)
  have hbound := noisy_kmeanspp_adaptive_adversary_bound_small_eps adv (by norm_num)
  exact ⟨X, adv, A, hcard, hopt_pos, hA, by simpa using hbound⟩

end MainTheorem

end Papers.arxiv_2608_02318

end
