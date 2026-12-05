module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Safi, Rizwana Ahmad, Iman
   Tavakkolnia, Harald Haas, "Q-Learning for 3D Coverage in VCSEL-based Optical Wireless
   Systems", arXiv:2602.03526, https://arxiv.org/abs/2602.03526. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2602_03526.Benchmarks
public import Papers.arxiv_2602_03526.SampleBenchmark

/-!
# Computational and Memory Complexity Analysis (Table III)

Formalization in Lean with standard axioms of the offline, online, and memory complexity
comparison between exhaustive search (ES) and Q-learning (RL) from Section V and Table III of
Safi, Ahmad, Tavakkolnia, and Haas, *Q-Learning for 3D Coverage in VCSEL-based Optical Wireless
Systems* (`arXiv:2602.03526`).

## Main declarations

- `Papers.arxiv_2602_03526.esPowerGrid`, `Papers.arxiv_2602_03526.esEvalCoverage`,
  `Papers.arxiv_2602_03526.esOptimalPolicy`, `Papers.arxiv_2602_03526.esOfflineOps`,
  `Papers.arxiv_2602_03526.esCoverageEvalOps`,
  `Papers.arxiv_2602_03526.esCoverageEvalOps_isBigO_prod`: exhaustive-search power-table
  precomputation, grounded coverage evaluator (`coverageFrac` + exact operation trace sum), ES
  optimal policy lookup table, and joint asymptotic `O(|A| · N_grid · N_TX)` offline bound over
  `atTop ×ˢ atTop ×ˢ atTop`.
- `Papers.arxiv_2602_03526.rlOfflineOps`, `Papers.arxiv_2602_03526.rlOfflineOps_isBigO_prod`,
  `Papers.arxiv_2602_03526.rlOfflineOps_isLittleO_esOfflineOps`: Q-learning offline training
  operation count defined as `alg1TrainSteps`, joint `O(N_ep · |S|)` bound over `atTop ×ˢ atTop`,
  and `o(esOfflineOps)` scaling in `(N_grid, N_TX)`.
- `Papers.arxiv_2602_03526.onlineLookupTrace`, `Papers.arxiv_2602_03526.onlineLookupOps`,
  `Papers.arxiv_2602_03526.rlOnlineLookupOps_isBigO_one`,
  `Papers.arxiv_2602_03526.esOnlineLookupOps_isBigO_one`: `O(1)` online inference complexity
  via explicit single-entry lookup trace `[(s, π s)]` applied uniformly to both `alg1Policy` and
  `esOptimalPolicy`.
- `Papers.arxiv_2602_03526.qTableMemory`, `Papers.arxiv_2602_03526.esTableMemory`,
  `Papers.arxiv_2602_03526.qAndPolicyMemory`,
  `Papers.arxiv_2602_03526.esTableMemory_isBigO_prod`,
  `Papers.arxiv_2602_03526.qAndPolicyMemory_isBigO_prod`: shared `O(|S| · |A|)` tabular memory
  complexity across both ES and Q-learning.
- `Papers.arxiv_2602_03526.table1_rlOfflineOps_eq`,
  `Papers.arxiv_2602_03526.sample_esOfflineOps_eq`,
  `Papers.arxiv_2602_03526.sample_rlOfflineOps_lt_esOfflineOps`: concrete `225`-VCSEL
  comparison showing `8000 < 3782250`.

## Source correspondence

Corresponds to `Div_Angle_VCSEL_Final.tex`, Section V.B and
Table III (, lines 459 and 485–504):
- Exhaustive-search offline precomputation & evaluation: `esPowerGrid`, `esEvalCoverage`,
  `esOfflineOps`, `esCoverageEvalOps`, `esCoverageEvalOps_isBigO_prod`.
- Q-learning offline training: `rlOfflineOps`, `rlOfflineOps_isBigO_prod`,
  `rlOfflineOps_isBigO_one_wrt_grid_tx`, `rlOfflineOps_isLittleO_esOfflineOps`.
- Online `O(1)` policy lookup (both RL and ES): `onlineLookupTrace`, `onlineLookupOps`,
  `rlOnlineLookupOps_isBigO_one`, `esOnlineLookupOps_isBigO_one`.
- Shared `O(|S| · |A|)` memory footprint: `qTableMemory`, `esTableMemory`,
  `qAndPolicyMemory`, `esTableMemory_isBigO_prod`, `qAndPolicyMemory_isBigO_prod`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter

namespace Papers.arxiv_2602_03526

/-! ### 1. Exhaustive-Search Precomputation, Evaluator, and Policy Lookup -/

section ExhaustiveSearch

/-- Exhaustive-search precomputation table of received optical powers `receivedPowerFarField`
evaluated across all `(action, gridPoint, transmitter)` triples in `A × Fin nGrid × Fin nTx`. -/
noncomputable def esPowerGrid {A : Type*} {nGrid nTx : ℕ}
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ) :
    A × Fin nGrid × Fin nTx → ℝ :=
  fun ⟨a, g, k⟩ => receivedPowerFarField arr rxOpt (grid g) (actions a) k

/-- Definitional unfolding of `esPowerGrid`. -/
theorem esPowerGrid_def {A : Type*} {nGrid nTx : ℕ}
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ) :
    esPowerGrid arr rxOpt grid actions =
      fun ⟨a, g, k⟩ => receivedPowerFarField arr rxOpt (grid g) (actions a) k :=
  rfl

/-- Evaluation formula for `esPowerGrid`. -/
@[simp, grind =]
theorem esPowerGrid_apply {A : Type*} {nGrid nTx : ℕ}
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ)
    (a : A) (g : Fin nGrid) (k : Fin nTx) :
    esPowerGrid arr rxOpt grid actions (a, g, k) =
      receivedPowerFarField arr rxOpt (grid g) (actions a) k :=
  rfl

/-- Grounded single-action exhaustive-search evaluator computed directly from the `esPowerGrid`
table: returns both the achieved spatial coverage fraction and the exact scalar operation count
`nGrid * (nTx + 1)` (`nTx` emitter lookups plus `1` threshold comparison per grid point). -/
noncomputable def esEvalCoverage {A : Type*} {nGrid nTx : ℕ} [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ) (a : A) : ℝ × ℕ :=
  let table := esPowerGrid arr rxOpt grid actions
  let frac :=
    (∑ g : Fin nGrid,
      if Γth ≤ sinr (fun k => table (a, g, k)) N0 then (1 : ℝ) else 0) / nGrid
  let ops := ∑ _g : Fin nGrid, ((Finset.univ (α := Fin nTx)).card + 1)
  (frac, ops)

/-- First projection of `esEvalCoverage` agrees identically with `coverageFrac` at `actions a`. -/
@[simp, grind =]
theorem esEvalCoverage_fst {A : Type*} {nGrid nTx : ℕ} [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ) (a : A) :
    (esEvalCoverage arr rxOpt N0 Γth grid actions a).1 =
      coverageFrac arr rxOpt N0 Γth grid (actions a) :=
  rfl

/-- Exact operation count returned by the second projection of `esEvalCoverage`. -/
@[simp, grind =]
theorem esEvalCoverage_snd {A : Type*} {nGrid nTx : ℕ} [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ) (a : A) :
    (esEvalCoverage arr rxOpt N0 Γth grid actions a).2 = nGrid * (nTx + 1) := by
  simp [esEvalCoverage]

/-- Precomputed exhaustive-search lookup table mapping each state `s : S` to a coverage-maximizing
candidate action `a ∈ A` computed via `esEvalCoverage`. -/
noncomputable def esOptimalPolicy {S A : Type*} [Fintype A] [Nonempty A] {nGrid nTx : ℕ}
    [NeZero nTx] (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grids : S → Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ) (s : S) : A :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a : A => (esEvalCoverage arr rxOpt N0 Γth (grids s) actions a).1)).choose

/-- At every state `s`, the precomputed exhaustive-search lookup table `esOptimalPolicy` achieves
`IsOptimalDivergence` over `Set.range actions`. -/
theorem isOptimalDivergence_esOptimalPolicy {S A : Type*} [Fintype A] [Nonempty A]
    {nGrid nTx : ℕ} [NeZero nTx] (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grids : S → Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ) (s : S) :
    IsOptimalDivergence (Set.range actions) (coverageFrac arr rxOpt N0 Γth (grids s))
      (actions (esOptimalPolicy arr rxOpt N0 Γth grids actions s)) := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro θ ⟨a, rfl⟩
  have hspec := (Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a' : A => (esEvalCoverage arr rxOpt N0 Γth (grids s) actions a').1)).choose_spec.2
  rw [esOptimalPolicy, ← esEvalCoverage_fst (arr := arr) (rxOpt := rxOpt) (N0 := N0)
      (Γth := Γth) (grid := grids s) (actions := actions),
    ← esEvalCoverage_fst (arr := arr) (rxOpt := rxOpt) (N0 := N0) (Γth := Γth)
      (grid := grids s) (actions := actions), ← hspec]
  exact Finset.le_sup'
    (fun a' : A => (esEvalCoverage arr rxOpt N0 Γth (grids s) actions a').1)
    (Finset.mem_univ a)

/-- Number of optical power evaluations `|A × Fin nGrid × Fin nTx| = |A| · N_grid · N_TX` stored
or scanned by exhaustive search per state. -/
def esOfflineOps (A : Type*) [Fintype A] (nGrid nTx : ℕ) : ℕ :=
  Fintype.card (A × Fin nGrid × Fin nTx)

/-- Definitional unfolding of `esOfflineOps`. -/
theorem esOfflineOps_def (A : Type*) [Fintype A] (nGrid nTx : ℕ) :
    esOfflineOps A nGrid nTx = Fintype.card (A × Fin nGrid × Fin nTx) :=
  rfl

/-- Product formula `esOfflineOps A nGrid nTx = Fintype.card A * nGrid * nTx`. -/
@[simp, grind =]
theorem esOfflineOps_eq_prod (A : Type*) [Fintype A] (nGrid nTx : ℕ) :
    esOfflineOps A nGrid nTx = Fintype.card A * nGrid * nTx := by
  simp [esOfflineOps, Fintype.card_prod, mul_assoc]

/-- Total arithmetic/comparison operations `|A × Fin nGrid| · (N_TX + 1)` executed by exhaustive
search when evaluating `esEvalCoverage` across all candidate actions `a : A`. -/
def esCoverageEvalOps (A : Type*) [Fintype A] (nGrid nTx : ℕ) : ℕ :=
  Fintype.card (A × Fin nGrid) * (nTx + 1)

/-- Definitional unfolding of `esCoverageEvalOps`. -/
theorem esCoverageEvalOps_def (A : Type*) [Fintype A] (nGrid nTx : ℕ) :
    esCoverageEvalOps A nGrid nTx = Fintype.card (A × Fin nGrid) * (nTx + 1) :=
  rfl

/-- Exact equality between `esCoverageEvalOps` and the summed step cost of `esEvalCoverage`
over all actions `a : A`. -/
theorem sum_esEvalCoverage_snd_eq {A : Type*} [Fintype A] {nGrid nTx : ℕ} [NeZero nTx]
    (arr : VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grid : Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ) :
    ∑ a : A, (esEvalCoverage arr rxOpt N0 Γth grid actions a).2 =
      esCoverageEvalOps A nGrid nTx := by
  simp [esCoverageEvalOps, Fintype.card_prod, mul_assoc]

/-- `esCoverageEvalOps` bounds `esOfflineOps` from above and stays within `2 * esOfflineOps` for
nonempty transmitter arrays (`1 ≤ nTx`). -/
theorem esCoverageEvalOps_le_two_mul {A : Type*} [Fintype A] {nGrid nTx : ℕ} (hTx : 1 ≤ nTx) :
    esOfflineOps A nGrid nTx ≤ esCoverageEvalOps A nGrid nTx ∧
      esCoverageEvalOps A nGrid nTx ≤ 2 * (Fintype.card A * nGrid * nTx) := by
  rw [esOfflineOps_eq_prod, esCoverageEvalOps_def, Fintype.card_prod, Fintype.card_fin]
  refine ⟨Nat.mul_le_mul_left _ (Nat.le_succ nTx), ?_⟩
  have h2 : nTx + 1 ≤ 2 * nTx := by omega
  calc
    Fintype.card A * nGrid * (nTx + 1)
      ≤ Fintype.card A * nGrid * (2 * nTx) := Nat.mul_le_mul_left _ h2
    _ = 2 * (Fintype.card A * nGrid * nTx) := by ring

/-- Exhaustive-search coverage evaluation complexity is jointly `O(|A| · N_grid · N_TX)` as
`(|A|, N_grid, N_TX) → (∞, ∞, ∞)`. -/
theorem esCoverageEvalOps_isBigO_prod :
    (fun p : ℕ × ℕ × ℕ => (esCoverageEvalOps (Fin p.1) p.2.1 p.2.2 : ℝ))
      =O[atTop ×ˢ atTop ×ˢ atTop]
      (fun p : ℕ × ℕ × ℕ => (p.1 : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (2 : ℝ) ?_
  have hprod : ∀ᶠ p : ℕ × ℕ × ℕ in atTop ×ˢ atTop ×ˢ atTop, 1 ≤ p.2.2 :=
    ((Filter.eventually_ge_atTop (0 : ℕ)).prod_mk
      ((Filter.eventually_ge_atTop (0 : ℕ)).prod_mk (Filter.eventually_ge_atTop 1))).mono
      fun _ h => h.2.2
  refine hprod.mono fun p hp => ?_
  have hle : (esCoverageEvalOps (Fin p.1) p.2.1 p.2.2 : ℝ) ≤
      2 * ((Fintype.card (Fin p.1) : ℝ) * (p.2.1 : ℝ) * (p.2.2 : ℝ)) := by
    exact_mod_cast (esCoverageEvalOps_le_two_mul (A := Fin p.1) hp).2
  simp only [Fintype.card_fin] at hle
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (by positivity)]
  exact hle

end ExhaustiveSearch

/-! ### 2. Q-Learning Offline Complexity, Online Lookup, and Memory -/

section ComplexityComparison

/-- Offline training operation count of tabular Q-learning, defined directly as the cumulative
step count `alg1TrainSteps` executed over `nEp` training episodes. -/
noncomputable def rlOfflineOps {S A : Type*} [Fintype A] [Nonempty A] [DecidableEq S]
    [DecidableEq A] (env : DetEpisodeEnv S A) (α γ εMin εMax lam : ℝ)
    (act : ℕ → ℝ → ℕ → S → (S × A → ℝ) → A) (maxSteps nEp : ℕ) : ℕ :=
  alg1TrainSteps env α γ εMin εMax lam act maxSteps nEp

/-- Definitional unfolding of `rlOfflineOps`. -/
theorem rlOfflineOps_def {S A : Type*} [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (env : DetEpisodeEnv S A) (α γ εMin εMax lam : ℝ)
    (act : ℕ → ℝ → ℕ → S → (S × A → ℝ) → A) (maxSteps nEp : ℕ) :
    rlOfflineOps env α γ εMin εMax lam act maxSteps nEp =
      alg1TrainSteps env α γ εMin εMax lam act maxSteps nEp :=
  rfl

/-- When each episode step budget `maxSteps` is at most `|S|`, `rlOfflineOps` is bounded above by
`nEp · |S|`, independent of `N_grid` and `N_TX`. -/
theorem rlOfflineOps_le_mul_card {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [DecidableEq S] [DecidableEq A] (env : DetEpisodeEnv S A) (α γ εMin εMax lam : ℝ)
    (act : ℕ → ℝ → ℕ → S → (S × A → ℝ) → A) {maxSteps : ℕ} (hmax : maxSteps ≤ Fintype.card S)
    (nEp : ℕ) :
    rlOfflineOps env α γ εMin εMax lam act maxSteps nEp ≤ nEp * Fintype.card S :=
  alg1TrainSteps_le_mul_card env α γ εMin εMax lam act hmax nEp

/-- Q-learning offline training step count is jointly `O(N_ep · |S|)` over `(N_ep, |S|)` for any
family of nonempty-state environments (`Fin (nS + 1)`) whose per-episode step budget satisfies
`maxSteps nS ≤ nS + 1`. -/
theorem rlOfflineOps_isBigO_prod {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (env : ∀ nS : ℕ, DetEpisodeEnv (Fin (nS + 1)) A) (α γ εMin εMax lam : ℝ)
    (act : ∀ nS : ℕ, ℕ → ℝ → ℕ → Fin (nS + 1) → (Fin (nS + 1) × A → ℝ) → A)
    (maxSteps : ℕ → ℕ) (hmax : ∀ nS : ℕ, maxSteps nS ≤ nS + 1) :
    (fun p : ℕ × ℕ =>
        (rlOfflineOps (env p.2) α γ εMin εMax lam (act p.2) (maxSteps p.2) p.1 : ℝ))
      =O[atTop ×ˢ atTop]
      (fun p : ℕ × ℕ => (p.1 : ℝ) * (p.2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (2 : ℝ) ?_
  have hprod : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, 1 ≤ p.2 :=
    ((Filter.eventually_ge_atTop (0 : ℕ)).prod_mk (Filter.eventually_ge_atTop 1)).mono
      fun _ h => h.2
  refine hprod.mono fun p hp => ?_
  have hle :
      (rlOfflineOps (env p.2) α γ εMin εMax lam (act p.2) (maxSteps p.2) p.1 : ℝ) ≤
        2 * ((p.1 : ℝ) * (p.2 : ℝ)) := by
    have hcard : maxSteps p.2 ≤ Fintype.card (Fin (p.2 + 1)) := by
      simpa [Fintype.card_fin] using hmax p.2
    have hn := rlOfflineOps_le_mul_card (env p.2) α γ εMin εMax lam (act p.2) hcard p.1
    have hnat : p.1 * (p.2 + 1) ≤ 2 * (p.1 * p.2) := by
      have h2 : p.2 + 1 ≤ 2 * p.2 := by omega
      calc
        p.1 * (p.2 + 1) ≤ p.1 * (2 * p.2) := Nat.mul_le_mul_left p.1 h2
        _ = 2 * (p.1 * p.2) := by ring
    have htotal : rlOfflineOps (env p.2) α γ εMin εMax lam (act p.2) (maxSteps p.2) p.1 ≤
        2 * (p.1 * p.2) := by
      calc
        rlOfflineOps (env p.2) α γ εMin εMax lam (act p.2) (maxSteps p.2) p.1
          ≤ p.1 * Fintype.card (Fin (p.2 + 1)) := hn
        _ = p.1 * (p.2 + 1) := by rw [Fintype.card_fin]
        _ ≤ 2 * (p.1 * p.2) := hnat
    exact_mod_cast htotal
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (by positivity)]
  exact hle

/-- Inhabitation sanity check for `rlOfflineOps_isBigO_prod`: cyclic deterministic height-sweep
environments on `Fin (nS + 1)` with `maxSteps nS = nS + 1` satisfy the `O(N_ep · |S|)` bound. -/
theorem rlOfflineOps_isBigO_prod_nonvacuous {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (R : ∀ nS : ℕ, Fin (nS + 1) → A → ℝ) (α γ εMin εMax lam : ℝ)
    (act : ∀ nS : ℕ, ℕ → ℝ → ℕ → Fin (nS + 1) → (Fin (nS + 1) × A → ℝ) → A) :
    let env : ∀ nS : ℕ, DetEpisodeEnv (Fin (nS + 1)) A := fun nS =>
      { initState := 0
        step := fun s a => (s + 1, R nS s a, decide (s.val = nS)) }
    (fun p : ℕ × ℕ =>
        (rlOfflineOps (env p.2) α γ εMin εMax lam (act p.2) (p.2 + 1) p.1 : ℝ))
      =O[atTop ×ˢ atTop]
      (fun p : ℕ × ℕ => (p.1 : ℝ) * (p.2 : ℝ)) := by
  intro env
  exact rlOfflineOps_isBigO_prod env α γ εMin εMax lam act (fun nS => nS + 1) (fun _ => le_rfl)

/-- Single-step online inference lookup trace `[(s, π s)]` querying policy table `π : S → A` at
observed state `s`. -/
def onlineLookupTrace {S A : Type*} (π : S → A) (s : S) : List (S × A) :=
  [(s, π s)]

/-- Definitional unfolding of `onlineLookupTrace`. -/
theorem onlineLookupTrace_def {S A : Type*} (π : S → A) (s : S) :
    onlineLookupTrace π s = [(s, π s)] :=
  rfl

/-- Online inference operation count for a policy table `π : S → A` at state `s`, defined as the
length of its lookup trace `onlineLookupTrace π s`. -/
def onlineLookupOps {S A : Type*} (π : S → A) (s : S) : ℕ :=
  (onlineLookupTrace π s).length

/-- Definitional unfolding of `onlineLookupOps`. -/
theorem onlineLookupOps_def {S A : Type*} (π : S → A) (s : S) :
    onlineLookupOps π s = (onlineLookupTrace π s).length :=
  rfl

/-- Evaluating any policy table `π : S → A` at state `s` takes exactly `1` lookup. -/
@[simp, grind =]
theorem onlineLookupOps_eq_one {S A : Type*} (π : S → A) (s : S) :
    onlineLookupOps π s = 1 :=
  rfl

/-- Online lookup complexity of the RL learned policy `alg1Policy` is `O(1)` across episodes
`nEp → ∞`. -/
theorem rlOnlineLookupOps_isBigO_one {S A : Type*} [Fintype A] [Nonempty A] [DecidableEq S]
    [DecidableEq A] (env : DetEpisodeEnv S A) (α γ εMin εMax lam : ℝ)
    (act : ℕ → ℝ → ℕ → S → (S × A → ℝ) → A) (maxSteps : ℕ) (s : S) :
    (fun nEp : ℕ =>
        (onlineLookupOps (alg1Policy env α γ εMin εMax lam act maxSteps nEp) s : ℝ)) =O[atTop]
      (fun _ : ℕ => (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound' (Eventually.of_forall fun _ => ?_)
  simp

/-- Online lookup complexity of the precomputed exhaustive-search lookup table `esOptimalPolicy` is
`O(1)` as spatial sampling `(N_grid, N_TX) → (∞, ∞)`. -/
theorem esOnlineLookupOps_isBigO_one {S A : Type*} [Fintype A] [Nonempty A]
    (arr : ∀ nTx : ℕ, VCSELArray nTx) (rxOpt : ReceiverOptics) (N0 Γth : ℝ)
    (grids : ∀ nGrid : ℕ, S → Fin nGrid → EuclideanSpace ℝ (Fin 3)) (actions : A → ℝ) (s : S) :
    (fun p : ℕ × ℕ =>
        let _ : NeZero (p.2 + 1) := ⟨Nat.succ_ne_zero p.2⟩
        (onlineLookupOps
          (esOptimalPolicy (arr (p.2 + 1)) rxOpt N0 Γth (grids p.1) actions) s : ℝ))
      =O[atTop ×ˢ atTop]
      (fun _ : ℕ × ℕ => (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound' (Eventually.of_forall fun _ => ?_)
  simp

/-- Tabular state-action memory footprint `Fintype.card (S × A)` of a Q-table `Q : S × A → ℝ`. -/
def qTableMemory (S A : Type*) [Fintype S] [Fintype A] : ℕ :=
  Fintype.card (S × A)

/-- Definitional unfolding of `qTableMemory`. -/
theorem qTableMemory_def (S A : Type*) [Fintype S] [Fintype A] :
    qTableMemory S A = Fintype.card (S × A) :=
  rfl

/-- Product formula `qTableMemory S A = Fintype.card S * Fintype.card A`. -/
@[simp, grind =]
theorem qTableMemory_eq_prod (S A : Type*) [Fintype S] [Fintype A] :
    qTableMemory S A = Fintype.card S * Fintype.card A :=
  Fintype.card_prod S A

/-- Exhaustive-search offline state-action lookup table memory footprint `Fintype.card (S × A)`
(e.g., storing coverage values `S × A → ℝ` across all height-angle pairs). -/
def esTableMemory (S A : Type*) [Fintype S] [Fintype A] : ℕ :=
  Fintype.card (S × A)

/-- Definitional unfolding of `esTableMemory`. -/
theorem esTableMemory_def (S A : Type*) [Fintype S] [Fintype A] :
    esTableMemory S A = Fintype.card (S × A) :=
  rfl

/-- Product formula `esTableMemory S A = Fintype.card S * Fintype.card A`. -/
@[simp, grind =]
theorem esTableMemory_eq_prod (S A : Type*) [Fintype S] [Fintype A] :
    esTableMemory S A = Fintype.card S * Fintype.card A :=
  Fintype.card_prod S A

/-- Both tabular Q-learning and exhaustive-search lookup tables have identical `|S × A|` entry
count. -/
theorem esTableMemory_eq_qTableMemory (S A : Type*) [Fintype S] [Fintype A] :
    esTableMemory S A = qTableMemory S A :=
  rfl

/-- Exhaustive-search state-action lookup memory is `O(|S| · |A|)`. -/
theorem esTableMemory_isBigO_prod :
    (fun p : ℕ × ℕ => (esTableMemory (Fin p.1) (Fin p.2) : ℝ)) =O[atTop ×ˢ atTop]
      (fun p : ℕ × ℕ => (p.1 : ℝ) * (p.2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound' (Eventually.of_forall fun p => ?_)
  rw [esTableMemory_eq_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]

/-- Combined memory footprint `|S × A| + |S|` for storing both the Q-table `Q : S × A → ℝ` and
the extracted greedy policy table `π : S → A`. -/
def qAndPolicyMemory (S A : Type*) [Fintype S] [Fintype A] : ℕ :=
  Fintype.card (S × A) + Fintype.card S

/-- Definitional unfolding of `qAndPolicyMemory`. -/
theorem qAndPolicyMemory_def (S A : Type*) [Fintype S] [Fintype A] :
    qAndPolicyMemory S A = Fintype.card (S × A) + Fintype.card S :=
  rfl

/-- Whenever `1 ≤ Fintype.card A`, `qAndPolicyMemory S A ≤ 2 * (|S| · |A|)`. -/
theorem qAndPolicyMemory_le_two_mul {S A : Type*} [Fintype S] [Fintype A]
    (hA : 1 ≤ Fintype.card A) :
    qAndPolicyMemory S A ≤ 2 * (Fintype.card S * Fintype.card A) := by
  rw [qAndPolicyMemory_def, Fintype.card_prod]
  have hS : Fintype.card S ≤ Fintype.card S * Fintype.card A := Nat.le_mul_of_pos_right _ hA
  omega

/-- Combined Q-table and policy-table memory footprint is `O(|S| · |A|)` over nonempty finite
action spaces. -/
theorem qAndPolicyMemory_isBigO_prod :
    (fun p : ℕ × ℕ => (qAndPolicyMemory (Fin p.1) (Fin p.2) : ℝ)) =O[atTop ×ˢ atTop]
      (fun p : ℕ × ℕ => (p.1 : ℝ) * (p.2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (2 : ℝ) ?_
  have hprod : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, 1 ≤ p.2 :=
    ((Filter.eventually_ge_atTop (0 : ℕ)).prod_mk (Filter.eventually_ge_atTop 1)).mono
      fun _ h => h.2
  refine hprod.mono fun p hp => ?_
  have hle : (qAndPolicyMemory (Fin p.1) (Fin p.2) : ℝ) ≤
      2 * ((Fintype.card (Fin p.1) : ℝ) * (Fintype.card (Fin p.2) : ℝ)) := by
    exact_mod_cast qAndPolicyMemory_le_two_mul (S := Fin p.1) (A := Fin p.2)
      (by simpa [Fintype.card_fin] using hp)
  simp only [Fintype.card_fin] at hle
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (by positivity)]
  exact hle

/-- As a function of spatial sampling `(nGrid, nTx)`, `rlOfflineOps` is independent of `nGrid` and
`nTx` and hence `O(1)`. -/
theorem rlOfflineOps_isBigO_one_wrt_grid_tx {S A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq S] [DecidableEq A] (env : DetEpisodeEnv S A) (α γ εMin εMax lam : ℝ)
    (act : ℕ → ℝ → ℕ → S → (S × A → ℝ) → A) (maxSteps nEp : ℕ) :
    (fun _ : ℕ × ℕ => (rlOfflineOps env α γ εMin εMax lam act maxSteps nEp : ℝ)) =O[⊤]
      (fun _ : ℕ × ℕ => (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound
    (rlOfflineOps env α γ εMin εMax lam act maxSteps nEp : ℝ)
    (Eventually.of_forall fun _ => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg zero_le_one, mul_one]

/-- For any finite nonempty action space `A`, episode budget `nEp`, and environment `env`,
`rlOfflineOps` is asymptotically `o(esOfflineOps A nGrid nTx)` as `(nGrid, nTx) → (∞, ∞)`. -/
theorem rlOfflineOps_isLittleO_esOfflineOps {S A : Type*} [Fintype A] [Nonempty A]
    [DecidableEq S] [DecidableEq A] (env : DetEpisodeEnv S A) (α γ εMin εMax lam : ℝ)
    (act : ℕ → ℝ → ℕ → S → (S × A → ℝ) → A) (maxSteps nEp : ℕ) :
    (fun _ : ℕ × ℕ => (rlOfflineOps env α γ εMin εMax lam act maxSteps nEp : ℝ)) =o[atTop ×ˢ atTop]
      (fun p : ℕ × ℕ => (esOfflineOps A p.1 p.2 : ℝ)) := by
  refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
  have hnA_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨N, hN⟩ :=
    exists_nat_gt ((rlOfflineOps env α γ εMin εMax lam act maxSteps nEp : ℝ) /
      (c * (Fintype.card A : ℝ)))
  have hprod : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, N ≤ p.1 ∧ 1 ≤ p.2 :=
    (Filter.eventually_ge_atTop N).prod_mk (Filter.eventually_ge_atTop 1)
  refine hprod.mono fun p ⟨hp1, hp2⟩ => ?_
  have hN_le : (rlOfflineOps env α γ εMin εMax lam act maxSteps nEp : ℝ) ≤
      c * (Fintype.card A : ℝ) * (N : ℝ) := by
    have hdiv := hN.le
    rw [div_le_iff₀ (mul_pos hc hnA_pos)] at hdiv
    linarith
  have hp_le : (N : ℝ) ≤ (p.1 : ℝ) * (p.2 : ℝ) := by
    have h1 : (N : ℝ) ≤ p.1 := Nat.cast_le.mpr hp1
    have h2 : (1 : ℝ) ≤ p.2 := by exact_mod_cast hp2
    have hp0 : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg p.1
    nlinarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg _), esOfflineOps_eq_prod]
  push_cast
  calc
    (rlOfflineOps env α γ εMin εMax lam act maxSteps nEp : ℝ)
      ≤ c * (Fintype.card A : ℝ) * (N : ℝ) := hN_le
    _ ≤ c * (Fintype.card A : ℝ) * ((p.1 : ℝ) * (p.2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hp_le (mul_nonneg hc.le hnA_pos.le)
    _ = c * ((Fintype.card A : ℝ) * (p.1 : ℝ) * (p.2 : ℝ)) := by ring

/-- Whenever `maxSteps ≤ |S|` and `nEp * |S| < nGrid * nTx`, Q-learning requires strictly fewer
offline operations than exhaustive search over any nonempty finite action space `A`. -/
theorem rlOfflineOps_lt_esOfflineOps_of_large_grid {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] [DecidableEq S] [DecidableEq A] (env : DetEpisodeEnv S A)
    (α γ εMin εMax lam : ℝ) (act : ℕ → ℝ → ℕ → S → (S × A → ℝ) → A)
    {maxSteps : ℕ} (hmax : maxSteps ≤ Fintype.card S) {nEp nGrid nTx : ℕ}
    (hlt : nEp * Fintype.card S < nGrid * nTx) :
    rlOfflineOps env α γ εMin εMax lam act maxSteps nEp < esOfflineOps A nGrid nTx := by
  have h1 := rlOfflineOps_le_mul_card env α γ εMin εMax lam act hmax nEp
  have hA : 1 ≤ Fintype.card A := Fintype.card_pos
  rw [esOfflineOps_eq_prod]
  calc
    rlOfflineOps env α γ εMin εMax lam act maxSteps nEp
      ≤ nEp * Fintype.card S := h1
    _ < nGrid * nTx := hlt
    _ = 1 * (nGrid * nTx) := (one_mul _).symm
    _ ≤ Fintype.card A * (nGrid * nTx) := Nat.mul_le_mul_right _ hA
    _ = Fintype.card A * nGrid * nTx := (mul_assoc _ _ _).symm

/-- Exact offline Q-learning operation count on `table1VCSELEnv` (`2000 * 4 = 8000`). -/
theorem table1_rlOfflineOps_eq {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (N0 : ℝ) (actions : A → ℝ) (act : ℕ → ℝ → ℕ → Fin 4 → (Fin 4 × A → ℝ) → A) :
    rlOfflineOps (table1VCSELEnv N0 actions) table1Alpha table1Gamma table1EpsMin
      table1EpsMax table1Lam act 4 table1Episodes = 8000 := by
  rw [rlOfflineOps_def, table1VCSELEnv_trainSteps_eq, table1Episodes_def]

/-- Exact offline exhaustive-search operation count on a `10`-action, `1681`-grid-point,
`225`-emitter configuration (`10 * 1681 * 225 = 3782250`). -/
theorem sample_esOfflineOps_eq : esOfflineOps (Fin 10) 1681 225 = 3782250 := by
  rw [esOfflineOps_eq_prod, Fintype.card_fin]

/-- On the `225`-VCSEL, `1681`-grid-point, `4`-height, `10`-action sample benchmark, offline
Q-learning (`8000` operations) with `sampleVCSELEpsGreedyAct` is strictly cheaper than exhaustive
search (`3782250` operations), while both policies require `1` online lookup and `40` table
entries. -/
theorem sample_rlOfflineOps_lt_esOfflineOps (s : Fin 4) :
    rlOfflineOps (table1VCSELEnv sampleNoisePower sampleActions) table1Alpha table1Gamma
        table1EpsMin table1EpsMax table1Lam sampleVCSELEpsGreedyAct 4 table1Episodes <
      esOfflineOps (Fin 10) 1681 225 ∧
    onlineLookupOps (alg1Policy (table1VCSELEnv sampleNoisePower sampleActions) table1Alpha
        table1Gamma table1EpsMin table1EpsMax table1Lam sampleVCSELEpsGreedyAct 4
        table1Episodes) s = 1 ∧
    onlineLookupOps (esOptimalPolicy table1VCSELArray table1RxOpt sampleNoisePower table1SinrThresh
        table1Grids sampleActions) s = 1 ∧
    qTableMemory (Fin 4) (Fin 10) = 40 ∧
    esTableMemory (Fin 4) (Fin 10) = 40 := by
  refine ⟨?_, rfl, rfl, ?_, ?_⟩
  · rw [table1_rlOfflineOps_eq, sample_esOfflineOps_eq]; norm_num
  · rw [qTableMemory_eq_prod, Fintype.card_fin, Fintype.card_fin]
  · rw [esTableMemory_eq_prod, Fintype.card_fin, Fintype.card_fin]

end ComplexityComparison

end Papers.arxiv_2602_03526
