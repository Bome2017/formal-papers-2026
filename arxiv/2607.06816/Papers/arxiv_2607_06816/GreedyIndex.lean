module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pedro Cesar Lopes Gerum, Jiong Liu, Ellen Bernal Cavalheiro, Luiz Felipe Martins, and Matteo
Giaretti, "Dynamic Driver Allocation Under Latent Demand Regimes: Indexability of a Partially
Observed Markov Decision Process", arXiv:2607.06816 (arXiv:2607.06816v1),
https://arxiv.org/abs/2607.06816. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2607_06816.Indexability
public import Papers.arxiv_2607_06816.LagrangianDuality

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Priority-Index Staircase Correspondence, Greedy Allocation, and Online Index Policy

Formalization of the priority-index staircase correspondence, clearing-price optimality of greedy
multi-store slot allocation for the decoupled Lagrangian relaxation, deterministic top-down slot
ranking, and the resulting online Whittle-index network policy with its duality-gap suboptimality
bound from Pedro Cesar Lopes Gerum, Jiong Liu, Ellen Bernal Cavalheiro, Luiz Felipe Martins, and
Matteo Giaretti, *Dynamic Driver Allocation Under Latent Demand Regimes: Indexability of a
Partially Observed Markov Decision Process* (`main.tex`,
`arXiv:2607.06816v1`, Section 6.1 Remark 1 and Sections 6.2–6.3).

All POMDP optimality theorems are stated directly on `StaffingModel`, `priorityIndex`, `qFunPrice`,
`optimalActionPrice`, and `CausalNetworkPolicy` without smuggled callback hypotheses. All
declarations reside in `namespace Papers.arxiv_2607_06816`.

## Main declarations

- **Priority indices and cutoff allocation**:
  - `Papers.arxiv_2607_06816.indexOfAction`,
    `Papers.arxiv_2607_06816.priorityIndex_eq_indexOfAction`,
    `Papers.arxiv_2607_06816.indexOfAction_nonneg`,
    `Papers.arxiv_2607_06816.indexOfAction_antitone`,
    `Papers.arxiv_2607_06816.card_filter_gt_eq_of_threshold`.
  - `Papers.arxiv_2607_06816.cutoffAlloc`, `Papers.arxiv_2607_06816.totalCutoffAlloc`,
    `Papers.arxiv_2607_06816.pomdp_cutoffAlloc_eq_optimalActionPrice`,
    `Papers.arxiv_2607_06816.pomdp_greedy_cutoff_maximizes_stage_lagrangian`.
- **Pooled driver-slots and deterministic greedy ranking**:
  - `Papers.arxiv_2607_06816.slotPool`, `Papers.arxiv_2607_06816.marginalSlotPool`,
    `Papers.arxiv_2607_06816.slotPool_filter_eq_of_greedy`,
    `Papers.arxiv_2607_06816.greedy_top_slots_eq_cutoffAlloc`,
    `Papers.arxiv_2607_06816.greedy_ranked_prefix_eq_cutoffAlloc`.
  - `Papers.arxiv_2607_06816.slotRanking`, `Papers.arxiv_2607_06816.slotRanking_antitone`,
    `Papers.arxiv_2607_06816.greedyTopSlots`, `Papers.arxiv_2607_06816.greedyAlloc`,
    `Papers.arxiv_2607_06816.greedyAlloc_eq_cutoffAlloc`,
    `Papers.arxiv_2607_06816.pomdp_greedy_top_slots_eq_optimalActionPrice`,
    `Papers.arxiv_2607_06816.pomdp_greedy_top_slots_maximizes_stage_lagrangian`.
- **Online greedy index network policy and Remark 1 duality bound**:
  - `Papers.arxiv_2607_06816.onlineGreedyPolicy`,
    `Papers.arxiv_2607_06816.isFeasible_onlineGreedyPolicy`,
    `Papers.arxiv_2607_06816.onlineGreedyStepAct_eq_optimalActionPrice`,
    `Papers.arxiv_2607_06816.onlineGreedyPolicy_suboptimalityGap_le`,
    `Papers.arxiv_2607_06816.onlineGreedyPolicy_superGlovo_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2607.06816v1`):

- Section 6.2 (`\label{sec:indexability}`, lines 785–787):
  `pomdp_cutoffAlloc_eq_optimalActionPrice`,
  `pomdp_greedy_cutoff_maximizes_stage_lagrangian`,
  `pomdp_greedy_top_slots_maximizes_stage_lagrangian`.
- Section 6.1 Remark 1 (`\label{eq:dual}`, lines 801–808):
  `onlineGreedyPolicy_suboptimalityGap_le`.
- Section 6.3 (`\label{eq:index}`, lines 812–818, 864–869): `indexOfAction`, `cutoffAlloc`,
  `totalCutoffAlloc`, `slotPool`, `slotRanking`, `greedyTopSlots`, `greedyAlloc`,
  `greedy_top_slots_eq_cutoffAlloc`, `greedy_ranked_prefix_eq_cutoffAlloc`, `onlineGreedyPolicy`,
  `isFeasible_onlineGreedyPolicy`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06816

/-! ### Priority indices extracted from shadow-price response staircases -/

section PriorityIndices

/-- Priority index `Λ^(j) = inf {lam ≥ 0 : aStar lam < j}` of the `j`-th marginal driver slot
extracted from a shadow-price response function `aStar : ℝ → ℕ`. -/
noncomputable def indexOfAction (aStar : ℝ → ℕ) (j : ℕ) : ℝ :=
  sInf {lam : ℝ | 0 ≤ lam ∧ aStar lam < j}

/-- Definitional equality for `indexOfAction`. -/
theorem indexOfAction_def (aStar : ℝ → ℕ) (j : ℕ) :
    indexOfAction aStar j = sInf {lam : ℝ | 0 ≤ lam ∧ aStar lam < j} := rfl

/-- `priorityIndex` on a `StaffingModel` specializes `indexOfAction` to `optimalActionPrice`. -/
theorem priorityIndex_eq_indexOfAction {K : ℕ} (m : StaffingModel K) (t s : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) (j : ℕ) :
    priorityIndex m t s b j =
      indexOfAction (fun lam ↦ optimalActionPrice m lam t s b) j := rfl

/-- Every priority index `indexOfAction aStar j` is nonnegative (including when the threshold set
is empty, since `sInf ∅ = 0`). -/
theorem indexOfAction_nonneg (aStar : ℝ → ℕ) (j : ℕ) :
    0 ≤ indexOfAction aStar j := by
  exact Real.sInf_nonneg fun _ h ↦ h.1

/-- At rank `j = 0`, the threshold set `{lam ≥ 0 | aStar lam < 0}` is empty, so
`indexOfAction aStar 0 = 0`. -/
@[simp, grind =]
theorem indexOfAction_zero (aStar : ℝ → ℕ) : indexOfAction aStar 0 = 0 := by
  have hempty : {lam : ℝ | 0 ≤ lam ∧ aStar lam < 0} = ∅ := by
    ext lam
    simp
  rw [indexOfAction_def, hempty, Real.sInf_empty]

/-- If `aStar lam < j` at a nonnegative price `lam`, then `indexOfAction aStar j ≤ lam`. -/
theorem indexOfAction_le_of_lt {aStar : ℝ → ℕ} {j : ℕ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hlt : aStar lam < j) :
    indexOfAction aStar j ≤ lam := by
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hlam, hlt⟩

/-- For `0 ≤ lam`, strictly beating the `j`-th priority index implies `j ≤ aStar lam`. -/
theorem le_of_lt_indexOfAction {aStar : ℝ → ℕ} {j : ℕ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hlt : lam < indexOfAction aStar j) :
    j ≤ aStar lam := by
  by_contra h
  push Not at h
  exact not_le_of_gt hlt (indexOfAction_le_of_lt hlam h)

/-- If the zero-price action satisfies `aStar 0 < j`, then the `j`-th priority index is `0`. -/
theorem indexOfAction_eq_zero_of_lt_at_zero {aStar : ℝ → ℕ} {j : ℕ} (hlt : aStar 0 < j) :
    indexOfAction aStar j = 0 :=
  le_antisymm (indexOfAction_le_of_lt le_rfl hlt) (indexOfAction_nonneg aStar j)

/-- Priority indices are non-increasing in driver rank whenever the smaller rank's threshold set is
nonempty. -/
theorem indexOfAction_le_of_le {aStar : ℝ → ℕ} {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂)
    (hne : {lam : ℝ | 0 ≤ lam ∧ aStar lam < j₁}.Nonempty) :
    indexOfAction aStar j₂ ≤ indexOfAction aStar j₁ := by
  exact csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ hne fun _ h ↦ ⟨h.1, h.2.trans_le hj⟩

/-- **Antitonicity of marginal driver indices**: when `aStar` drops to `0` at some nonnegative
price, the priority indices `j ↦ indexOfAction aStar j` are antitone on `Set.Ici 1`
(`Λ^(1) ≥ Λ^(2) ≥ ⋯`). -/
theorem indexOfAction_antitone {aStar : ℝ → ℕ} (hzero : ∃ M : ℝ, 0 ≤ M ∧ aStar M = 0) :
    AntitoneOn (indexOfAction aStar) (Set.Ici 1) := by
  intro j₁ hj₁ j₂ _ hj
  obtain ⟨M, hM0, hMzero⟩ := hzero
  have hj₁' : 1 ≤ j₁ := Set.mem_Ici.mp hj₁
  have hMlt : aStar M < j₁ := by omega
  exact indexOfAction_le_of_le hj ⟨M, hM0, hMlt⟩

end PriorityIndices

/-! ### Cutoff allocation and direct `StaffingModel` Lagrangian optimality -/

section CutoffAndLagrangian

/-- If `a ≤ a₀` and the threshold equivalence `j ≤ a ↔ lam < Λ j` holds on `Finset.Icc 1 a₀`,
then the number of slots in `{1, ..., a₀}` whose priority index strictly exceeds `lam` equals `a`.
-/
theorem card_filter_gt_eq_of_threshold {a₀ a : ℕ} {Λ : ℕ → ℝ} {lam : ℝ}
    (ha : a ≤ a₀) (hthresh : ∀ j ∈ Finset.Icc 1 a₀, j ≤ a ↔ lam < Λ j) :
    ((Finset.Icc 1 a₀).filter fun j ↦ lam < Λ j).card = a := by
  have hfilt : (Finset.Icc 1 a₀).filter (fun j ↦ lam < Λ j) = Finset.Icc 1 a := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hj, hlt⟩
      exact ⟨hj.1, (hthresh j (Finset.mem_Icc.mpr hj)).mpr hlt⟩
    · rintro ⟨hj1, hja⟩
      have hj : j ∈ Finset.Icc 1 a₀ := Finset.mem_Icc.mpr ⟨hj1, hja.trans ha⟩
      exact ⟨⟨hj1, hja.trans ha⟩, (hthresh j hj).mp hja⟩
  rw [hfilt, Nat.card_Icc]
  omega

/-- Per-store driver count assigned by the priority-index cutoff rule at clearing price `lam`:
the number of marginal slots `j ∈ {1, ..., a0 ℓ}` with priority index strictly above `lam`. -/
noncomputable def cutoffAlloc {L : ℕ} (a0 : Fin L → ℕ) (Λ : Fin L → ℕ → ℝ) (lam : ℝ)
    (ℓ : Fin L) : ℕ :=
  ((Finset.Icc 1 (a0 ℓ)).filter fun j ↦ lam < Λ ℓ j).card

/-- Definitional equality for `cutoffAlloc`. -/
theorem cutoffAlloc_def {L : ℕ} (a0 : Fin L → ℕ) (Λ : Fin L → ℕ → ℝ) (lam : ℝ) (ℓ : Fin L) :
    cutoffAlloc a0 Λ lam ℓ = ((Finset.Icc 1 (a0 ℓ)).filter fun j ↦ lam < Λ ℓ j).card := rfl

/-- The cutoff allocation for store `ℓ` never exceeds its zero-price slot count `a0 ℓ`. -/
theorem cutoffAlloc_le {L : ℕ} (a0 : Fin L → ℕ) (Λ : Fin L → ℕ → ℝ) (lam : ℝ) (ℓ : Fin L) :
    cutoffAlloc a0 Λ lam ℓ ≤ a0 ℓ := by
  rw [cutoffAlloc_def]
  exact (Finset.card_filter_le _ _).trans_eq (by rw [Nat.card_Icc]; omega)

/-- The cutoff allocation for each store `ℓ` is antitone (non-increasing) in the clearing price
`lam`. -/
theorem cutoffAlloc_antitone {L : ℕ} (a0 : Fin L → ℕ) (Λ : Fin L → ℕ → ℝ) (ℓ : Fin L) :
    Antitone fun lam ↦ cutoffAlloc a0 Λ lam ℓ := by
  intro lam₁ lam₂ hlam
  dsimp only
  rw [cutoffAlloc_def, cutoffAlloc_def]
  refine Finset.card_le_card fun j hj ↦ ?_
  simp only [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, lt_of_le_of_lt hlam hj.2⟩

/-- Total number of drivers allocated across all `L` stores by `cutoffAlloc` at clearing price
`lam`. -/
noncomputable def totalCutoffAlloc {L : ℕ} (a0 : Fin L → ℕ) (Λ : Fin L → ℕ → ℝ) (lam : ℝ) : ℕ :=
  ∑ ℓ : Fin L, cutoffAlloc a0 Λ lam ℓ

/-- Definitional equality for `totalCutoffAlloc`. -/
theorem totalCutoffAlloc_def {L : ℕ} (a0 : Fin L → ℕ) (Λ : Fin L → ℕ → ℝ) (lam : ℝ) :
    totalCutoffAlloc a0 Λ lam = ∑ ℓ : Fin L, cutoffAlloc a0 Λ lam ℓ := rfl

/-- Total cutoff allocation across all stores is antitone (non-increasing) in the clearing price
`lam`. -/
theorem totalCutoffAlloc_antitone {L : ℕ} (a0 : Fin L → ℕ) (Λ : Fin L → ℕ → ℝ) :
    Antitone (totalCutoffAlloc a0 Λ) := fun _ _ hlam ↦
  Finset.sum_le_sum fun ℓ _ ↦ cutoffAlloc_antitone a0 Λ ℓ hlam

/-- **POMDP staircase correspondence**: for `L` stores on `StaffingModel` with `(m ℓ).aMin = 0` at
an active period `t < (m ℓ).T`, the priority-index cutoff allocation built from
`a0 ℓ = optimalAction (m ℓ) t (s ℓ) (b ℓ)` and `Λ ℓ j = priorityIndex (m ℓ) t (s ℓ) (b ℓ) j`
reproduces `optimalActionPrice (m ℓ) lam t (s ℓ) (b ℓ)` at every shadow price `0 ≤ lam`. -/
theorem pomdp_cutoffAlloc_eq_optimalActionPrice {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (haMin : ∀ ℓ, (m ℓ).aMin = 0)
    {t : ℕ} (ht : ∀ ℓ, t < (m ℓ).T) (s : Fin L → ℕ)
    (b : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) {lam : ℝ} (hlam : 0 ≤ lam) (ℓ : Fin L) :
    cutoffAlloc (fun i ↦ optimalAction (m i) t (s i) (b i))
        (fun i j ↦ priorityIndex (m i) t (s i) (b i) j) lam ℓ =
      optimalActionPrice (m ℓ) lam t (s ℓ) (b ℓ) :=
  (optimalActionPrice_eq_card_priorityIndex_gt (m ℓ) (haMin ℓ) (ht ℓ) (s ℓ) (b ℓ) hlam).symm

/-- **Stage-wise Lagrangian optimality of cutoff allocation on `StaffingModel`** (Section 6.2):
at any active period `t` and nonnegative shadow price `0 ≤ lam`, the priority-index cutoff
allocation maximizes the decoupled single-period Bellman Q-objective
`∑ ℓ, qFunPrice (m ℓ) lam t (s ℓ) (b ℓ) (a ℓ)` over all feasible profiles
`∀ ℓ, a ℓ ∈ (m ℓ).actionSet`, attaining `∑ ℓ, valueFunPrice (m ℓ) lam t (s ℓ) (b ℓ)`. -/
theorem pomdp_greedy_cutoff_maximizes_stage_lagrangian {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (haMin : ∀ ℓ, (m ℓ).aMin = 0)
    {t : ℕ} (ht : ∀ ℓ, t < (m ℓ).T) (s : Fin L → ℕ)
    (b : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) {lam : ℝ} (hlam : 0 ≤ lam)
    (a : Fin L → ℕ) (ha : ∀ ℓ, a ℓ ∈ (m ℓ).actionSet) :
    ∑ ℓ : Fin L, qFunPrice (m ℓ) lam t (s ℓ) (b ℓ) (a ℓ) ≤
      ∑ ℓ : Fin L,
        qFunPrice (m ℓ) lam t (s ℓ) (b ℓ)
          (cutoffAlloc (fun i ↦ optimalAction (m i) t (s i) (b i))
            (fun i j ↦ priorityIndex (m i) t (s i) (b i) j) lam ℓ) := by
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  rw [pomdp_cutoffAlloc_eq_optimalActionPrice m haMin ht s b hlam ℓ]
  exact le_qFunPrice_optimalActionPrice (m ℓ) lam t (s ℓ) (b ℓ) (ha ℓ)

end CutoffAndLagrangian

/-! ### Pooled driver-slots, deterministic slot ranking, and greedy top-slot equivalence -/

section SlotPoolAndGreedy

/-- Finite pool of all marginal driver-slots `⟨ℓ, j⟩` (`ℓ : Fin L`, `1 ≤ j ≤ a0 ℓ`) across the
`L`-store network (Section 6.3). -/
def slotPool {L : ℕ} (a0 : Fin L → ℕ) : Finset (Σ _ : Fin L, ℕ) :=
  Finset.univ.sigma fun ℓ ↦ Finset.Icc 1 (a0 ℓ)

/-- Definitional equality for `slotPool`. -/
theorem slotPool_def {L : ℕ} (a0 : Fin L → ℕ) :
    slotPool a0 = Finset.univ.sigma fun ℓ ↦ Finset.Icc 1 (a0 ℓ) := rfl

/-- Membership characterization for `slotPool`. -/
@[simp, grind =]
theorem mem_slotPool {L : ℕ} {a0 : Fin L → ℕ} {slot : Σ _ : Fin L, ℕ} :
    slot ∈ slotPool a0 ↔ 1 ≤ slot.2 ∧ slot.2 ≤ a0 slot.1 := by
  simp [slotPool_def]

/-- Total cardinality of the pooled driver-slots equals `∑ ℓ, a0 ℓ`. -/
@[simp, grind =]
theorem card_slotPool {L : ℕ} (a0 : Fin L → ℕ) :
    (slotPool a0).card = ∑ ℓ : Fin L, a0 ℓ := by
  rw [slotPool_def, Finset.card_sigma]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Nat.card_Icc]
  omega

/-- Discretionary marginal driver-slots `⟨ℓ, j⟩` (`aMin ℓ + 1 ≤ j ≤ a0 ℓ`) above each store's
baseline staffing floor `aMin ℓ`. -/
def marginalSlotPool {L : ℕ} (aMin a0 : Fin L → ℕ) : Finset (Σ _ : Fin L, ℕ) :=
  Finset.univ.sigma fun ℓ ↦ Finset.Icc (aMin ℓ + 1) (a0 ℓ)

/-- Membership characterization for `marginalSlotPool`. -/
@[simp, grind =]
theorem mem_marginalSlotPool {L : ℕ} {aMin a0 : Fin L → ℕ} {slot : Σ _ : Fin L, ℕ} :
    slot ∈ marginalSlotPool aMin a0 ↔ aMin slot.1 + 1 ≤ slot.2 ∧ slot.2 ≤ a0 slot.1 := by
  simp [marginalSlotPool]

/-- When `aMin = 0`, `marginalSlotPool` coincides identically with `slotPool`. -/
theorem marginalSlotPool_zero_eq_slotPool {L : ℕ} (a0 : Fin L → ℕ) :
    marginalSlotPool (fun _ ↦ 0) a0 = slotPool a0 := by
  ext ⟨ℓ, j⟩
  simp [marginalSlotPool, slotPool_def]

/-- Any subset `P ⊆ marginalSlotPool aMin a0` assigns at most `a0 ℓ - aMin ℓ` discretionary
slots to store `ℓ`. -/
theorem card_filter_le_of_subset_marginalSlotPool {L : ℕ} {aMin a0 : Fin L → ℕ}
    {P : Finset (Σ _ : Fin L, ℕ)} (hP : P ⊆ marginalSlotPool aMin a0) (ℓ : Fin L) :
    (P.filter fun p ↦ p.1 = ℓ).card ≤ a0 ℓ - aMin ℓ := by
  calc
    (P.filter fun p ↦ p.1 = ℓ).card
      ≤ ((Finset.Icc (aMin ℓ + 1) (a0 ℓ)).image fun j ↦ (⟨ℓ, j⟩ : Σ _ : Fin L, ℕ)).card := by
        refine Finset.card_le_card fun p hp ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc] at hp ⊢
        rcases p with ⟨i, j⟩
        dsimp only at hp
        have hi_eq : i = ℓ := hp.2
        subst hi_eq
        have hmem := mem_marginalSlotPool.mp (hP hp.1)
        exact ⟨j, hmem, rfl⟩
    _ ≤ (Finset.Icc (aMin ℓ + 1) (a0 ℓ)).card := Finset.card_image_le
    _ = a0 ℓ - aMin ℓ := by rw [Nat.card_Icc]; omega

/-- The number of pooled driver-slots across all stores with priority index strictly above `lam`
equals `totalCutoffAlloc a0 Λ lam`. -/
theorem slotPool_filter_card_eq_totalCutoffAlloc {L : ℕ} (a0 : Fin L → ℕ)
    (Λ : Fin L → ℕ → ℝ) (lam : ℝ) :
    ((slotPool a0).filter fun p ↦ lam < Λ p.1 p.2).card = totalCutoffAlloc a0 Λ lam := by
  have hfilt : (slotPool a0).filter (fun p ↦ lam < Λ p.1 p.2) =
      Finset.univ.sigma fun ℓ ↦ (Finset.Icc 1 (a0 ℓ)).filter fun j ↦ lam < Λ ℓ j := by
    ext ⟨ℓ, j⟩
    simp [slotPool_def]
  rw [hfilt, Finset.card_sigma, totalCutoffAlloc_def]
  rfl

/-- Restricting the clearing-price filtered slot pool to store `ℓ` yields `cutoffAlloc a0 Λ lam ℓ`
slots. -/
theorem slotPool_filter_store_card {L : ℕ} (a0 : Fin L → ℕ) (Λ : Fin L → ℕ → ℝ)
    (lam : ℝ) (ℓ : Fin L) :
    (((slotPool a0).filter fun p ↦ lam < Λ p.1 p.2).filter fun p ↦ p.1 = ℓ).card =
      cutoffAlloc a0 Λ lam ℓ := by
  rw [cutoffAlloc_def]
  refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
  · intro ⟨i, j⟩ hp
    simp only [Finset.mem_filter, mem_slotPool] at hp
    rcases hp with ⟨⟨⟨hj1, hja⟩, hlt⟩, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hja⟩, hlt⟩
  · intro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ hj
    simp only [Finset.mem_filter] at hp₁ hp₂
    dsimp only at hj
    subst hj
    have hi₁ : i₁ = ℓ := hp₁.2
    have hi₂ : i₂ = ℓ := hp₂.2
    subst hi₁
    subst hi₂
    rfl
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    exact ⟨⟨ℓ, j⟩, by simp [mem_slotPool, hj.1.1, hj.1.2, hj.2], rfl⟩

/-- **Exact set identification of greedy top slots**: any subset `top ⊆ slotPool a0` whose
cardinality equals `totalCutoffAlloc a0 Λ lam` and whose chosen indices dominate all unchosen
indices (`∀ p ∈ top, ∀ q ∈ slotPool a0 \ top, Λ q.1 q.2 ≤ Λ p.1 p.2`) coincides identically with
the clearing-price slice `(slotPool a0).filter (fun p ↦ lam < Λ p.1 p.2)`. -/
theorem slotPool_filter_eq_of_greedy {L : ℕ} {a0 : Fin L → ℕ} {Λ : Fin L → ℕ → ℝ} {lam : ℝ}
    {top : Finset (Σ _ : Fin L, ℕ)} (htop_sub : top ⊆ slotPool a0)
    (htop_card : top.card = totalCutoffAlloc a0 Λ lam)
    (hgreedy : ∀ p ∈ top, ∀ q ∈ slotPool a0 \ top, Λ q.1 q.2 ≤ Λ p.1 p.2) :
    top = (slotPool a0).filter fun p ↦ lam < Λ p.1 p.2 := by
  set S : Finset (Σ _ : Fin L, ℕ) := (slotPool a0).filter fun p ↦ lam < Λ p.1 p.2
  have hScard : S.card = top.card := by
    rw [slotPool_filter_card_eq_totalCutoffAlloc, htop_card]
  by_contra hne
  have hnot_sub1 : ¬ S ⊆ top := fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub hScard.ge).symm
  have hnot_sub2 : ¬ top ⊆ S := fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub hScard.le)
  obtain ⟨q, hqS, hq_nottop⟩ := Finset.not_subset.mp hnot_sub1
  obtain ⟨p, hp_top, hp_notS⟩ := Finset.not_subset.mp hnot_sub2
  have hq_mem : q ∈ slotPool a0 \ top :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hqS).1, hq_nottop⟩
  have hq_gt : lam < Λ q.1 q.2 := (Finset.mem_filter.mp hqS).2
  have hp_le : Λ p.1 p.2 ≤ lam := by
    by_contra hgt
    push Not at hgt
    exact hp_notS (Finset.mem_filter.mpr ⟨htop_sub hp_top, hgt⟩)
  exact not_lt_of_ge (hgreedy p hp_top q hq_mem) (lt_of_le_of_lt hp_le hq_gt)

/-- **Greedy top-slot allocation equals per-store cutoff allocation**: for any greedy top-ranked
subset `top ⊆ slotPool a0` matching the clearing-price fleet size `totalCutoffAlloc a0 Λ lam`,
the number of slots assigned to each store `ℓ` equals `cutoffAlloc a0 Λ lam ℓ` (Section 6.3). -/
theorem greedy_top_slots_eq_cutoffAlloc {L : ℕ} {a0 : Fin L → ℕ} {Λ : Fin L → ℕ → ℝ} {lam : ℝ}
    {top : Finset (Σ _ : Fin L, ℕ)} (htop_sub : top ⊆ slotPool a0)
    (htop_card : top.card = totalCutoffAlloc a0 Λ lam)
    (hgreedy : ∀ p ∈ top, ∀ q ∈ slotPool a0 \ top, Λ q.1 q.2 ≤ Λ p.1 p.2) (ℓ : Fin L) :
    (top.filter fun p ↦ p.1 = ℓ).card = cutoffAlloc a0 Λ lam ℓ := by
  rw [slotPool_filter_eq_of_greedy htop_sub htop_card hgreedy, slotPool_filter_store_card]

/-- **Descending-rank prefix formulation of greedy allocation**: given any descending ranking
`σ : Fin (slotPool a0).card ≃ {p // p ∈ slotPool a0}` (`Antitone fun i ↦ Λ (σ i).1.1 (σ i).1.2`)
and a fleet size `N = totalCutoffAlloc a0 Λ lam`, taking the first `N` ranked slots allocates
exactly `cutoffAlloc a0 Λ lam ℓ` drivers to every store `ℓ`. -/
theorem greedy_ranked_prefix_eq_cutoffAlloc {L : ℕ} {a0 : Fin L → ℕ} {Λ : Fin L → ℕ → ℝ}
    {lam : ℝ} (σ : Fin (slotPool a0).card ≃ {p // p ∈ slotPool a0})
    (hsort : Antitone fun i ↦ Λ (σ i).1.1 (σ i).1.2) {N : ℕ}
    (hN : N = totalCutoffAlloc a0 Λ lam) (ℓ : Fin L) :
    let top : Finset (Σ _ : Fin L, ℕ) :=
      (Finset.univ.filter fun i : Fin (slotPool a0).card ↦ i.val < N).image fun i ↦ (σ i).1
    (top.filter fun p ↦ p.1 = ℓ).card = cutoffAlloc a0 Λ lam ℓ := by
  intro top
  have hN_le : N ≤ (slotPool a0).card := by
    rw [hN, ← slotPool_filter_card_eq_totalCutoffAlloc]
    exact Finset.card_filter_le _ _
  have htop_sub : top ⊆ slotPool a0 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    exact (σ i).2
  have hinj : Function.Injective fun i : Fin (slotPool a0).card ↦ (σ i).1 :=
    Subtype.val_injective.comp σ.injective
  have htop_card : top.card = totalCutoffAlloc a0 Λ lam := by
    rw [Finset.card_image_of_injective _ hinj, ← hN]
    refine (Finset.card_bij (t := Finset.range N) (fun i _ ↦ i.val) ?_ ?_ ?_).trans
      (Finset.card_range N)
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro k hk
      have hkN : k < N := Finset.mem_range.mp hk
      exact ⟨⟨k, lt_of_lt_of_le hkN hN_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkN⟩, rfl⟩
  have hgreedy : ∀ p ∈ top, ∀ q ∈ slotPool a0 \ top, Λ q.1 q.2 ≤ Λ p.1 p.2 := by
    intro p hp q hq
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    have hq_mem : q ∈ slotPool a0 := (Finset.mem_sdiff.mp hq).1
    have hq_nottop : q ∉ top := (Finset.mem_sdiff.mp hq).2
    let k : Fin (slotPool a0).card := σ.symm ⟨q, hq_mem⟩
    have hσk : (σ k).1 = q := by
      simp [k]
    have hk_ge : N ≤ k.val := by
      by_contra hlt
      push Not at hlt
      apply hq_nottop
      exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hσk⟩
    have hi_lt : i.val < N := (Finset.mem_filter.mp hi).2
    have hik : i ≤ k := Fin.le_iff_val_le_val.mpr (le_trans hi_lt.le hk_ge)
    simpa only [hσk] using hsort hik
  exact greedy_top_slots_eq_cutoffAlloc htop_sub htop_card hgreedy ℓ

/-- Lexicographic sort key ranking driver slots in descending order of `Λ p.1 p.2`, breaking ties
deterministically by `(p.1, p.2)`. -/
def slotKey {L : ℕ} (Λ : Fin L → ℕ → ℝ) (p : Σ _ : Fin L, ℕ) : ℝᵒᵈ ×ₗ (Fin L ×ₗ ℕ) :=
  toLex (OrderDual.toDual (Λ p.1 p.2), toLex (p.1, p.2))

/-- Inverse projection recovering a driver slot `⟨ℓ, j⟩` from a `slotKey`. -/
def slotOfKey {L : ℕ} (k : ℝᵒᵈ ×ₗ (Fin L ×ₗ ℕ)) : Σ _ : Fin L, ℕ :=
  ⟨(ofLex (ofLex k).2).1, (ofLex (ofLex k).2).2⟩

/-- Retrieving a driver slot after packing it with `slotKey` returns the original slot. -/
@[simp]
theorem slotOfKey_slotKey {L : ℕ} (Λ : Fin L → ℕ → ℝ) (p : Σ _ : Fin L, ℕ) :
    slotOfKey (slotKey Λ p) = p := rfl

/-- Injectivity of the lexicographic sort key `slotKey Λ`. -/
theorem slotKey_injective {L : ℕ} (Λ : Fin L → ℕ → ℝ) :
    Function.Injective (slotKey Λ) := fun p q h ↦ by
  simpa only [slotOfKey_slotKey] using congrArg slotOfKey h

/-- Recovering a driver slot via `slotOfKey` from the `slotKey Λ`-image of `P` belongs to `P`. -/
theorem mem_of_mem_image_slotKey {L : ℕ} {Λ : Fin L → ℕ → ℝ}
    {P : Finset (Σ _ : Fin L, ℕ)} {k : ℝᵒᵈ ×ₗ (Fin L ×ₗ ℕ)}
    (hk : k ∈ P.image (slotKey Λ)) : slotOfKey k ∈ P := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
  exact hp

/-- `slotKey Λ` is a right inverse to `slotOfKey` on `P.image (slotKey Λ)`. -/
theorem slotKey_slotOfKey_of_mem_image {L : ℕ} {Λ : Fin L → ℕ → ℝ}
    {P : Finset (Σ _ : Fin L, ℕ)} {k : ℝᵒᵈ ×ₗ (Fin L ×ₗ ℕ)}
    (hk : k ∈ P.image (slotKey Λ)) : slotKey Λ (slotOfKey k) = k := by
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hk
  rfl

/-- Canonical deterministic ranking of any finite pool `P` of driver slots in descending order of
`Λ` via `Finset.orderIsoOfFin` on `(P.image (slotKey Λ))`. -/
noncomputable def slotRanking {L : ℕ} (Λ : Fin L → ℕ → ℝ) (P : Finset (Σ _ : Fin L, ℕ)) :
    Fin P.card ≃ {p // p ∈ P} where
  toFun i :=
    let iso := (P.image (slotKey Λ)).orderIsoOfFin
      (Finset.card_image_of_injective P (slotKey_injective Λ))
    ⟨slotOfKey (iso i).1, mem_of_mem_image_slotKey (iso i).2⟩
  invFun p :=
    let iso := (P.image (slotKey Λ)).orderIsoOfFin
      (Finset.card_image_of_injective P (slotKey_injective Λ))
    iso.symm ⟨slotKey Λ p.1, Finset.mem_image_of_mem _ p.2⟩
  left_inv i := by
    let iso := (P.image (slotKey Λ)).orderIsoOfFin
      (Finset.card_image_of_injective P (slotKey_injective Λ))
    have hsub :
        (⟨slotKey Λ (slotOfKey (iso i).1),
          Finset.mem_image_of_mem _ (mem_of_mem_image_slotKey (iso i).2)⟩ :
          {k // k ∈ P.image (slotKey Λ)}) = iso i :=
      Subtype.ext (slotKey_slotOfKey_of_mem_image (iso i).2)
    change iso.symm ⟨slotKey Λ (slotOfKey (iso i).1), _⟩ = i
    rw [hsub, iso.symm_apply_apply]
  right_inv p := by
    let iso := (P.image (slotKey Λ)).orderIsoOfFin
      (Finset.card_image_of_injective P (slotKey_injective Λ))
    apply Subtype.ext
    change slotOfKey (iso (iso.symm ⟨slotKey Λ p.1, _⟩)).1 = p.1
    rw [iso.apply_symm_apply, slotOfKey_slotKey]

/-- Priority indices are non-increasing (`Antitone`) along the canonical deterministic ranking
`slotRanking Λ P`. -/
theorem slotRanking_antitone {L : ℕ} (Λ : Fin L → ℕ → ℝ) (P : Finset (Σ _ : Fin L, ℕ)) :
    Antitone fun i ↦ Λ (slotRanking Λ P i).1.1 (slotRanking Λ P i).1.2 := by
  intro i j hij
  let iso := (P.image (slotKey Λ)).orderIsoOfFin
    (Finset.card_image_of_injective P (slotKey_injective Λ))
  have hiso : (iso i).1 ≤ (iso j).1 := iso.monotone hij
  have hfst : (ofLex (iso i).1).1 ≤ (ofLex (iso j).1).1 := Prod.Lex.monotone_fst _ _ hiso
  have hi_eq : (iso i).1 = slotKey Λ (slotRanking Λ P i).1 :=
    (slotKey_slotOfKey_of_mem_image (iso i).2).symm
  have hj_eq : (iso j).1 = slotKey Λ (slotRanking Λ P j).1 :=
    (slotKey_slotOfKey_of_mem_image (iso j).2).symm
  rw [hi_eq, hj_eq] at hfst
  simpa only [slotKey, ofLex_toLex, OrderDual.toDual_le_toDual] using hfst

/-- Top `N` driver slots selected greedily from `P` according to the descending deterministic
ranking `slotRanking Λ P` (Section 6.3 steps 2–3). -/
noncomputable def greedyTopSlots {L : ℕ} (Λ : Fin L → ℕ → ℝ) (P : Finset (Σ _ : Fin L, ℕ))
    (N : ℕ) : Finset (Σ _ : Fin L, ℕ) :=
  (Finset.univ.filter fun i : Fin P.card ↦ i.val < N).image fun i ↦ (slotRanking Λ P i).1

/-- Per-store driver count assigned to store `ℓ` by `greedyTopSlots Λ P N`. -/
noncomputable def greedyAlloc {L : ℕ} (Λ : Fin L → ℕ → ℝ) (P : Finset (Σ _ : Fin L, ℕ))
    (N : ℕ) (ℓ : Fin L) : ℕ :=
  ((greedyTopSlots Λ P N).filter fun p ↦ p.1 = ℓ).card

/-- Every slot chosen by `greedyTopSlots Λ P N` belongs to `P`. -/
theorem greedyTopSlots_subset {L : ℕ} (Λ : Fin L → ℕ → ℝ) (P : Finset (Σ _ : Fin L, ℕ))
    (N : ℕ) : greedyTopSlots Λ P N ⊆ P := by
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
  exact (slotRanking Λ P i).2

/-- The total number of slots selected by `greedyTopSlots Λ P N` equals `min N P.card`. -/
theorem card_greedyTopSlots {L : ℕ} (Λ : Fin L → ℕ → ℝ) (P : Finset (Σ _ : Fin L, ℕ))
    (N : ℕ) : (greedyTopSlots Λ P N).card = min N P.card := by
  have hinj : Function.Injective fun i : Fin P.card ↦ (slotRanking Λ P i).1 :=
    Subtype.val_injective.comp (slotRanking Λ P).injective
  rw [greedyTopSlots, Finset.card_image_of_injective _ hinj]
  refine (Finset.card_bij (t := Finset.range (min N P.card)) (fun i _ ↦ i.val) ?_ ?_ ?_).trans
    (Finset.card_range (min N P.card))
  · intro i hi
    exact Finset.mem_range.mpr (lt_min (Finset.mem_filter.mp hi).2 i.isLt)
  · intro _ _ _ _ h
    exact Fin.ext h
  · intro k hk
    have hk_lt : k < min N P.card := Finset.mem_range.mp hk
    exact ⟨⟨k, lt_of_lt_of_le hk_lt (min_le_right _ _)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hk_lt (min_le_left _ _)⟩, rfl⟩

/-- The total number of drivers allocated across all `L` stores by `greedyAlloc Λ P N` equals
`min N P.card`. -/
theorem sum_greedyAlloc_eq {L : ℕ} (Λ : Fin L → ℕ → ℝ) (P : Finset (Σ _ : Fin L, ℕ))
    (N : ℕ) : ∑ ℓ : Fin L, greedyAlloc Λ P N ℓ = min N P.card := by
  rw [← card_greedyTopSlots Λ P N]
  simp only [greedyAlloc]
  symm
  exact Finset.card_eq_sum_card_fiberwise fun p _ ↦ Finset.mem_univ p.1

/-- Deterministic `greedyAlloc` recovers `cutoffAlloc` identically at every clearing-price fleet
size `N = totalCutoffAlloc a0 Λ lam`. -/
theorem greedyAlloc_eq_cutoffAlloc {L : ℕ} (a0 : Fin L → ℕ) (Λ : Fin L → ℕ → ℝ) {lam : ℝ}
    {N : ℕ} (hN : N = totalCutoffAlloc a0 Λ lam) (ℓ : Fin L) :
    greedyAlloc Λ (slotPool a0) N ℓ = cutoffAlloc a0 Λ lam ℓ :=
  greedy_ranked_prefix_eq_cutoffAlloc (slotRanking Λ (slotPool a0))
    (slotRanking_antitone Λ (slotPool a0)) hN ℓ

/-- On `StaffingModel` with `(m ℓ).aMin = 0`, deterministic greedy slot allocation with fleet size
`totalCutoffAlloc a0 Λ lam` reproduces `optimalActionPrice (m ℓ) lam t (s ℓ) (b ℓ)` at every
store `ℓ`. -/
theorem pomdp_greedy_top_slots_eq_optimalActionPrice {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (haMin : ∀ ℓ, (m ℓ).aMin = 0)
    {t : ℕ} (ht : ∀ ℓ, t < (m ℓ).T) (s : Fin L → ℕ)
    (b : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) {lam : ℝ} (hlam : 0 ≤ lam)
    {N : ℕ} (hN : N = totalCutoffAlloc (fun i ↦ optimalAction (m i) t (s i) (b i))
      (fun i j ↦ priorityIndex (m i) t (s i) (b i) j) lam) (ℓ : Fin L) :
    greedyAlloc (fun i j ↦ priorityIndex (m i) t (s i) (b i) j)
        (slotPool fun i ↦ optimalAction (m i) t (s i) (b i)) N ℓ =
      optimalActionPrice (m ℓ) lam t (s ℓ) (b ℓ) := by
  rw [greedyAlloc_eq_cutoffAlloc _ _ hN ℓ]
  exact pomdp_cutoffAlloc_eq_optimalActionPrice m haMin ht s b hlam ℓ

/-- **Lagrangian optimality of greedy top-slot allocation on `StaffingModel`** (Sections 6.2–6.3):
any top-ranked subset `top ⊆ slotPool a0` matching `totalCutoffAlloc a0 Λ lam` (such as
`greedyTopSlots`) maximizes `∑ ℓ, qFunPrice (m ℓ) lam t (s ℓ) (b ℓ) (a ℓ)` over all feasible
action profiles `∀ ℓ, a ℓ ∈ (m ℓ).actionSet`. -/
theorem pomdp_greedy_top_slots_maximizes_stage_lagrangian {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (haMin : ∀ ℓ, (m ℓ).aMin = 0)
    {t : ℕ} (ht : ∀ ℓ, t < (m ℓ).T) (s : Fin L → ℕ)
    (b : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) {lam : ℝ} (hlam : 0 ≤ lam)
    {top : Finset (Σ _ : Fin L, ℕ)}
    (htop_sub : top ⊆ slotPool fun i ↦ optimalAction (m i) t (s i) (b i))
    (htop_card : top.card = totalCutoffAlloc (fun i ↦ optimalAction (m i) t (s i) (b i))
      (fun i j ↦ priorityIndex (m i) t (s i) (b i) j) lam)
    (hgreedy : ∀ p ∈ top, ∀ q ∈ (slotPool fun i ↦ optimalAction (m i) t (s i) (b i)) \ top,
      priorityIndex (m q.1) t (s q.1) (b q.1) q.2 ≤
        priorityIndex (m p.1) t (s p.1) (b p.1) p.2)
    (a : Fin L → ℕ) (ha : ∀ ℓ, a ℓ ∈ (m ℓ).actionSet) :
    ∑ ℓ : Fin L, qFunPrice (m ℓ) lam t (s ℓ) (b ℓ) (a ℓ) ≤
      ∑ ℓ : Fin L, qFunPrice (m ℓ) lam t (s ℓ) (b ℓ) (top.filter fun p ↦ p.1 = ℓ).card := by
  have hcut : ∀ ℓ : Fin L, (top.filter fun p ↦ p.1 = ℓ).card =
      cutoffAlloc (fun i ↦ optimalAction (m i) t (s i) (b i))
        (fun i j ↦ priorityIndex (m i) t (s i) (b i) j) lam ℓ :=
    fun ℓ ↦ greedy_top_slots_eq_cutoffAlloc htop_sub htop_card hgreedy ℓ
  simpa only [hcut] using
    pomdp_greedy_cutoff_maximizes_stage_lagrangian m haMin ht s b hlam a ha

end SlotPoolAndGreedy

/-! ### Online greedy Whittle-index network policy (`sec:multistore`, Section 6.3) -/

section OnlineGreedyPolicy

/-- Action selected for store `ℓ` at a single decision step of the online greedy priority-index
policy: start from `(m ℓ).aMin` and allocate the top `N t - ∑ i, (m i).aMin` discretionary slots
from `marginalSlotPool` ranked in descending order of `priorityIndex`. -/
noncomputable def onlineGreedyStepAct {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (N_t t : ℕ) (s : Fin L → ℕ)
    (b : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) (ℓ : Fin L) : ℕ :=
  let aMin : Fin L → ℕ := fun i ↦ (m i).aMin
  let a0 : Fin L → ℕ := fun i ↦ optimalAction (m i) t (s i) (b i)
  let Λ : Fin L → ℕ → ℝ := fun i j ↦ priorityIndex (m i) t (s i) (b i) j
  let top := greedyTopSlots Λ (marginalSlotPool aMin a0) (N_t - ∑ i : Fin L, aMin i)
  aMin ℓ + (top.filter fun p ↦ p.1 = ℓ).card

/-- Feasibility of `onlineGreedyStepAct m N_t t s b ℓ ∈ (m ℓ).actionSet`. -/
theorem onlineGreedyStepAct_mem {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (N_t t : ℕ) (s : Fin L → ℕ)
    (b : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) (ℓ : Fin L) :
    onlineGreedyStepAct m N_t t s b ℓ ∈ (m ℓ).actionSet := by
  dsimp only [onlineGreedyStepAct]
  let aMin : Fin L → ℕ := fun i ↦ (m i).aMin
  let a0 : Fin L → ℕ := fun i ↦ optimalAction (m i) t (s i) (b i)
  let Λ : Fin L → ℕ → ℝ := fun i j ↦ priorityIndex (m i) t (s i) (b i) j
  let top := greedyTopSlots Λ (marginalSlotPool aMin a0) (N_t - ∑ i : Fin L, aMin i)
  have hsub : top ⊆ marginalSlotPool aMin a0 := greedyTopSlots_subset Λ _ _
  have hcard_le : (top.filter fun p ↦ p.1 = ℓ).card ≤ a0 ℓ - (m ℓ).aMin :=
    card_filter_le_of_subset_marginalSlotPool hsub ℓ
  have ha0_mem : a0 ℓ ∈ (m ℓ).actionSet := optimalAction_mem (m ℓ) t (s ℓ) (b ℓ)
  obtain ⟨ha0_min, ha0_max⟩ := (StaffingModel.mem_actionSet_iff (m ℓ)).mp ha0_mem
  refine (StaffingModel.mem_actionSet_iff (m ℓ)).mpr ⟨Nat.le_add_right _ _, ?_⟩
  change (m ℓ).aMin + (top.filter fun p ↦ p.1 = ℓ).card ≤ (m ℓ).aMax
  omega

/-- Full-horizon non-anticipative **online greedy priority-index network policy**
(Section 6.3, lines 864–869): at each period `t = T - (rem + 1)`, given per-store states
`(s ℓ, b ℓ)`, greedily allocates drivers down the descending list of `priorityIndex` slots until
capacity `N t` is exhausted, and updates each store's backlog and Bayesian belief on demand
realization. -/
noncomputable def onlineGreedyPolicy {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (N : ℕ → ℕ) :
    ∀ (rem : ℕ), (Fin L → ℕ) → (∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) →
      CausalNetworkPolicy m rem
  | 0, _, _ => .terminal
  | rem + 1, s, b =>
    let t := T - (rem + 1)
    let act := onlineGreedyStepAct m (N t) t s b
    .step rem act (fun ℓ ↦ onlineGreedyStepAct_mem m (N t) t s b ℓ) fun x hx ↦
      onlineGreedyPolicy m T N rem
        (fun ℓ ↦ nextBacklog (m ℓ).v (s ℓ) (x ℓ) (act ℓ))
        (fun ℓ ↦
          if ht : t < (m ℓ).T then bayesUpdate (m ℓ) t ht (b ℓ) (x ℓ) (hx ℓ) else b ℓ)

/-- **Hard capacity feasibility of `onlineGreedyPolicy`**: under baseline feasibility
`∀ t < T, ∑ ℓ, (m ℓ).aMin ≤ N t`, every realization branch of `onlineGreedyPolicy` satisfies the
shared pool constraint `∑ ℓ, a_{ℓ,t} ≤ N t`. -/
theorem isFeasible_onlineGreedyPolicy {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (N : ℕ → ℕ)
    (hN : ∀ t < T, ∑ ℓ : Fin L, (m ℓ).aMin ≤ N t) :
    ∀ (rem : ℕ), rem ≤ T → ∀ (s : Fin L → ℕ) (b : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))),
      IsFeasibleNetworkPolicy m T N rem (onlineGreedyPolicy m T N rem s b)
  | 0, _, _, _ => trivial
  | rem + 1, hrem, s, b => by
    rw [onlineGreedyPolicy, IsFeasibleNetworkPolicy]
    refine ⟨?_, fun x hx ↦ isFeasible_onlineGreedyPolicy m T N hN rem (by omega) _ _⟩
    dsimp only [onlineGreedyStepAct]
    let t := T - (rem + 1)
    let aMin : Fin L → ℕ := fun i ↦ (m i).aMin
    let a0 : Fin L → ℕ := fun i ↦ optimalAction (m i) t (s i) (b i)
    let Λ : Fin L → ℕ → ℝ := fun i j ↦ priorityIndex (m i) t (s i) (b i) j
    let top := greedyTopSlots Λ (marginalSlotPool aMin a0) (N t - ∑ i : Fin L, aMin i)
    have hsum_top :
        ∑ ℓ : Fin L, (top.filter fun p ↦ p.1 = ℓ).card = top.card :=
      (Finset.card_eq_sum_card_fiberwise fun p _ ↦ Finset.mem_univ p.1).symm
    have hcard_le : top.card ≤ N t - ∑ i : Fin L, (m i).aMin :=
      (card_greedyTopSlots Λ _ _).trans_le (min_le_left _ _)
    have hN_t : ∑ i : Fin L, (m i).aMin ≤ N t := hN t (Nat.sub_lt (by omega) (Nat.succ_pos rem))
    change (∑ ℓ : Fin L, ((m ℓ).aMin + (top.filter fun p ↦ p.1 = ℓ).card)) ≤ N t
    rw [Finset.sum_add_distrib, hsum_top]
    omega

/-- When `(m ℓ).aMin = 0` for all stores and `N_t = totalCutoffAlloc ... lam` at clearing price
`0 ≤ lam`, `onlineGreedyStepAct` reproduces `optimalActionPrice (m ℓ) lam t (s ℓ) (b ℓ)`. -/
theorem onlineGreedyStepAct_eq_optimalActionPrice {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (haMin : ∀ ℓ, (m ℓ).aMin = 0)
    {t : ℕ} (ht : ∀ ℓ, t < (m ℓ).T) (s : Fin L → ℕ)
    (b : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) {lam : ℝ} (hlam : 0 ≤ lam) {N_t : ℕ}
    (hN : N_t = totalCutoffAlloc (fun i ↦ optimalAction (m i) t (s i) (b i))
      (fun i j ↦ priorityIndex (m i) t (s i) (b i) j) lam) (ℓ : Fin L) :
    onlineGreedyStepAct m N_t t s b ℓ = optimalActionPrice (m ℓ) lam t (s ℓ) (b ℓ) := by
  have haMin_fn : (fun i : Fin L ↦ (m i).aMin) = fun _ ↦ 0 := funext haMin
  dsimp only [onlineGreedyStepAct]
  rw [haMin ℓ, zero_add, haMin_fn, marginalSlotPool_zero_eq_slotPool]
  simp only [Finset.sum_const_zero, Nat.sub_zero]
  exact pomdp_greedy_top_slots_eq_optimalActionPrice m haMin ht s b hlam hN ℓ

/-- **Duality-gap suboptimality bound for `onlineGreedyPolicy`**:
under baseline feasibility `∀ t < T, ∑ ℓ, (m ℓ).aMin ≤ N t`, the suboptimality gap between the
intractable coupled network optimum and `onlineGreedyPolicy` is bounded above by
`networkDual m T N s₀ b₀ lam - coupledNetworkValue m T hT_pos hT s₀ b₀ (onlineGreedyPolicy ...)`
at every nonnegative shadow price `0 ≤ lam` (in particular at a dual minimizer `λ*`). -/
theorem onlineGreedyPolicy_suboptimalityGap_le {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (hT_pos : 0 < T)
    (hT : ∀ ℓ, (m ℓ).T = T) (N : ℕ → ℕ)
    (hN : ∀ t < T, ∑ ℓ : Fin L, (m ℓ).aMin ≤ N t) (s₀ : Fin L → ℕ)
    (b₀ : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) {lam : ℝ} (hlam : 0 ≤ lam) :
    let πG := onlineGreedyPolicy m T N T s₀ b₀
    networkOptimalValue m T hT_pos hT N s₀ b₀ -
        coupledNetworkValue m T hT_pos hT s₀ b₀ πG ≤
      networkDual m T N s₀ b₀ lam -
        coupledNetworkValue m T hT_pos hT s₀ b₀ πG :=
  suboptimalityGap_le_networkDual m T hT_pos hT N s₀ b₀
    (isFeasible_onlineGreedyPolicy m T N hN T le_rfl s₀ b₀) hlam

/-- Concrete two-store SuperGlovo intended-domain witness verifying feasibility and the
duality-gap bound of `onlineGreedyPolicy` at a dual minimizer `lamStar ≥ 0`. -/
theorem onlineGreedyPolicy_superGlovo_witness :
    let m : Fin 2 → StaffingModel 3 := fun _ ↦ superGlovoBaseModel
    let hT_pos : 0 < 2 := by omega
    let hT : ∀ ℓ : Fin 2, (m ℓ).T = 2 := fun _ ↦ rfl
    let N : ℕ → ℕ := fun _ ↦ 3
    let s₀ : Fin 2 → ℕ := ![1, 0]
    let b₀ : Fin 2 → Convexity.StdSimplex ℝ (Fin 3) := fun _ ↦ superGlovoPrior
    let πG := onlineGreedyPolicy m 2 N 2 s₀ b₀
    IsFeasibleNetworkPolicy m 2 N 2 πG ∧
      ∃ lamStar ∈ Set.Ici (0 : ℝ),
        IsMinOn (networkDual m 2 N s₀ b₀) (Set.Ici (0 : ℝ)) lamStar ∧
        networkOptimalValue m 2 hT_pos hT N s₀ b₀ -
            coupledNetworkValue m 2 hT_pos hT s₀ b₀ πG ≤
          networkDual m 2 N s₀ b₀ lamStar -
            coupledNetworkValue m 2 hT_pos hT s₀ b₀ πG := by
  intro m hT_pos hT N s₀ b₀ πG
  have hN : ∀ t < 2, ∑ ℓ : Fin 2, (m ℓ).aMin ≤ N t := fun _ _ ↦ by
    simp [m, superGlovoBaseModel_aMin, N]
  have hfeas := isFeasible_onlineGreedyPolicy m 2 N hN 2 le_rfl s₀ b₀
  obtain ⟨lamStar, hlam, hmin⟩ := exists_isMinOn_networkDual m 2 hT_pos hT N hN s₀ b₀
  exact ⟨hfeas, lamStar, hlam, hmin,
    onlineGreedyPolicy_suboptimalityGap_le m 2 hT_pos hT N hN s₀ b₀ hlam⟩

end OnlineGreedyPolicy

end Papers.arxiv_2607_06816
