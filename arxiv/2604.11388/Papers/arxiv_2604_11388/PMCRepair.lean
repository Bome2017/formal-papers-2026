module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Min-Sum Set Cover on
   Parallel Machines", arXiv:2604.11388, https://arxiv.org/abs/2604.11388. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11388.PMC
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 Repair & Proposition 4.2: Heavy-Light Hybrid LP, Truncated Rounding, and Counterexamples

Formalizes Proposition 4.2 (`prop:pmc-approx`, `main.tex:256-258`) of Michał Szyfelbein,
*Min-Sum Set Cover on Parallel Machines* (`arXiv:2604.11388`), together with compiling
counterexamples documenting the Section 5 subtleties:

* **Counterexamples** (`counterexample_unpreprocessed_chernoff`,
  `counterexample_lemma55_intermediate`, `counterexample_naive_lp_rounding_fpt`):
  prove why lossless ILP preprocessing `c(s, j) ≤ B_j`, non-independent coverage concentration,
  and heavy-light decoupling are necessary for the `(1 + μ)` bicriteria guarantee.
* **Decoupled Heavy-Light Hybrid LP + Truncated Rounding** (`HeavyLightLPSol`,
  `exists_opt_heavyLightLP`, `hybridOutcomePMF`, `hybridAssign_feasible`,
  `hybridOutcomePMF_expected_coverage`): partitions sets per machine into heavy
  (`c(s, j) > η B_j`) and light (`c(s, j) ≤ η B_j`) for a guessed heavy-budget profile
  `b : Fin m → Fin (M + 1)` (`(M + 1)^m = e^{O(log(1/μ) m)}` profiles), samples a feasible heavy
  bundle and independent light sets truncated at `B_j^(L) + (μ / 2) B_j`, guaranteeing
  deterministic `(1 + μ)`-feasibility and expected coverage `≥ (1 - ε)(1 - 1/e) * sol.obj`.
* **Proposition 4.2(b)** (`proposition_pmc_approx_fpt`, `main.tex:256-258`):
  `((1 - 1/e)(1 - ε), 1 + μ)`-approximation for `PMC` for every `ε ∈ (0, 1)` and `μ > 0`.
* **Proposition 4.2(a)** (`proposition_pmc_approx_poly`, `main.tex:256-258`):
  `((1 - 1/e)(1 - ε), pmcPolySlack m)`-approximation for `PMC`
  (`pmcPolySlack m = O(log m / log log m)`), using Section 5.2's independent LP rounding
  (`pmc_independent_rounding_poly`) for large `m` and `proposition_pmc_approx_fpt` (with `μ = 1`)
  for small `m`.
-/

public section

namespace Papers.arxiv_2604_11388

open Finset

/-! ## Elementary Analytic Helpers for Heavy-Light Truncated Rounding -/

section AnalyticHelpers

/-- For `t ∈ [0, 1]`, `exp t ≤ 1 + t + t ^ 2`. -/
private theorem exp_le_one_add_add_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t ≤ 1 + t + t ^ 2 := by
  have habs : |t| ≤ 1 := by rw [abs_of_nonneg ht0]; exact ht1
  have hb := Real.exp_bound habs (show 0 < (2 : ℕ) by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, abs_of_nonneg ht0,
    Nat.factorial_two, Nat.cast_ofNat] at hb
  have hle := (abs_le.mp hb).2
  have hsq : 0 ≤ t ^ 2 := sq_nonneg t
  linarith

/-- Concavity scaling for products of complement probabilities: for `θ ∈ [0, 1]` and
`a : ι → ℝ` with `a i ∈ [0, 1]`, `θ * (1 - ∏ i ∈ s, (1 - a i)) ≤ 1 - ∏ i ∈ s, (1 - θ * a i)`. -/
private theorem mul_one_sub_prod_le {ι : Type*} (s : Finset ι) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {a : ι → ℝ} (ha : ∀ i ∈ s, a i ∈ Set.Icc (0 : ℝ) 1) :
    θ * (1 - ∏ i ∈ s, (1 - a i)) ≤ 1 - ∏ i ∈ s, (1 - θ * a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    have hax := ha x (Finset.mem_insert_self x t)
    have hat : ∀ i ∈ t, a i ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hih := ih hat
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    set P := ∏ i ∈ t, (1 - a i)
    set Q := ∏ i ∈ t, (1 - θ * a i)
    have hP0 : 0 ≤ P := Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hat i hi).2
    have hP1 : P ≤ 1 := by
      simpa using Finset.prod_le_prod₀ (fun i hi ↦ sub_nonneg.mpr (hat i hi).2)
        (fun i hi ↦ show 1 - a i ≤ (1 : ℝ) by linarith [(hat i hi).1])
    have hQle : Q ≤ 1 - θ * (1 - P) := by linarith
    have h1 : 0 ≤ 1 - θ * a x := by nlinarith [hax.1, hax.2]
    have hmul : (1 - θ * a x) * Q ≤ (1 - θ * a x) * (1 - θ * (1 - P)) :=
      mul_le_mul_of_nonneg_left hQle h1
    have h3 : 0 ≤ θ * (1 - θ) * (a x * (1 - P)) :=
      mul_nonneg (mul_nonneg hθ0 (sub_nonneg.mpr hθ1)) (mul_nonneg hax.1 (sub_nonneg.mpr hP1))
    nlinarith

/-- Budget-discretization grid size `M = max 1 ⌈2 / μ⌉` for the heavy-light hybrid LP. -/
noncomputable def hlGrid (μ : ℝ) : ℕ := max 1 ⌈2 / μ⌉₊

/-- Chernoff tilt parameter `t₀ = min 1 (μ / (8 (1 + μ / 2)))` for light-set tail bounds. -/
noncomputable def hlParamT (μ : ℝ) : ℝ := min 1 (μ / (8 * (1 + μ / 2)))

/-- Exponential decay rate `c_μ = t₀ · μ / 8` controlling the light-set truncation probability. -/
noncomputable def hlConst (μ : ℝ) : ℝ := hlParamT μ * μ / 8

/-- Heavy/light cost threshold `η = min (μ / 4) (c_μ / (1 + max 0 (log (1 / ε))))`. -/
noncomputable def hlThreshold (μ ε : ℝ) : ℝ :=
  min (μ / 4) (hlConst μ / (1 + max 0 (Real.log (1 / ε))))

private theorem hlGrid_pos (μ : ℝ) : 0 < hlGrid μ :=
  Nat.lt_of_lt_of_le Nat.one_pos (le_max_left 1 _)

private theorem one_div_hlGrid_le {μ : ℝ} (hμ : 0 < μ) :
    (1 : ℝ) / (hlGrid μ : ℝ) ≤ μ / 2 := by
  have hMpos : (0 : ℝ) < (hlGrid μ : ℝ) := Nat.cast_pos.mpr (hlGrid_pos μ)
  have hge : 2 / μ ≤ (hlGrid μ : ℝ) :=
    (Nat.le_ceil (2 / μ)).trans (by exact_mod_cast le_max_right 1 ⌈2 / μ⌉₊)
  rw [div_le_iff₀ hMpos]
  have h1 : 2 ≤ (hlGrid μ : ℝ) * μ := (div_le_iff₀ hμ).mp hge
  linarith

private theorem hlParamT_pos {μ : ℝ} (hμ : 0 < μ) : 0 < hlParamT μ :=
  lt_min one_pos (by positivity)

private theorem hlParamT_le_one (μ : ℝ) : hlParamT μ ≤ 1 := min_le_left _ _

private theorem hlParamT_mul_le {μ : ℝ} (hμ : 0 < μ) :
    (1 + μ / 2) * hlParamT μ ≤ μ / 8 := by
  have hle : hlParamT μ ≤ μ / (8 * (1 + μ / 2)) := min_le_right _ _
  have hpos : 0 < 1 + μ / 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hle hpos.le
  refine hmul.trans_eq ?_
  field_simp [hpos.ne']

private theorem hlConst_pos {μ : ℝ} (hμ : 0 < μ) : 0 < hlConst μ :=
  div_pos (mul_pos (hlParamT_pos hμ) hμ) (by norm_num)

private theorem hlThreshold_pos {μ ε : ℝ} (hμ : 0 < μ) : 0 < hlThreshold μ ε := by
  unfold hlThreshold
  refine lt_min (by linarith) (div_pos (hlConst_pos hμ) ?_)
  have : 0 ≤ max 0 (Real.log (1 / ε)) := le_max_left _ _
  linarith

private theorem hlThreshold_le_quarter (μ ε : ℝ) : hlThreshold μ ε ≤ μ / 4 :=
  min_le_left _ _

private theorem exp_neg_hlConst_div_le {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) :
    Real.exp (-(hlConst μ / hlThreshold μ ε)) ≤ ε := by
  have hηpos : 0 < hlThreshold μ ε := hlThreshold_pos hμ
  have hden_pos : 0 < 1 + max 0 (Real.log (1 / ε)) := by
    have : 0 ≤ max 0 (Real.log (1 / ε)) := le_max_left _ _
    linarith
  have hηle : hlThreshold μ ε ≤ hlConst μ / (1 + max 0 (Real.log (1 / ε))) := min_le_right _ _
  have hdiv : 1 + max 0 (Real.log (1 / ε)) ≤ hlConst μ / hlThreshold μ ε := by
    rw [le_div_iff₀ hηpos]
    have hmul := mul_le_mul_of_nonneg_right hηle hden_pos.le
    rw [div_mul_cancel₀ _ hden_pos.ne'] at hmul
    linarith
  have hlog : Real.log (1 / ε) ≤ hlConst μ / hlThreshold μ ε :=
    (le_max_right 0 _).trans (by linarith)
  calc Real.exp (-(hlConst μ / hlThreshold μ ε))
      ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.mpr (by linarith)
    _ = ε := by
        rw [Real.exp_neg, Real.exp_log (div_pos one_pos hε), one_div, inv_inv]

end AnalyticHelpers

/-! ## Decoupled Heavy-Light Hybrid LP and Truncated Rounding -/

section HeavyLightHybrid

variable {U S : Type*} [DecidableEq U] {m : ℕ}

/-- Heavy budget `B_j^(H) = (b_j / M) * B_j` allocated to machine `j` by profile `b`. -/
noncomputable def heavyBudget (inst : PMCInstance U S m) (M : ℕ) (b : Fin m → Fin (M + 1))
    (j : Fin m) : ℝ :=
  ((b j).val : ℝ) / (M : ℝ) * inst.budget j

/-- Light budget `B_j^(L) = B_j - B_j^(H) + (1 / M) * B_j` allocated to machine `j`. -/
noncomputable def lightBudget (inst : PMCInstance U S m) (M : ℕ) (b : Fin m → Fin (M + 1))
    (j : Fin m) : ℝ :=
  inst.budget j - heavyBudget inst M b j + (1 / (M : ℝ)) * inst.budget j

/-- Heavy sets on machine `j`: `η * B_j < c(s, j) ≤ B_j`. -/
noncomputable def heavySets (inst : PMCInstance U S m) (η : ℝ) (j : Fin m) : Finset S := by
  classical
  exact inst.family.filter fun s ↦ η * inst.budget j < inst.cost s j ∧ inst.cost s j ≤ inst.budget j

/-- Light sets on machine `j`: `c(s, j) ≤ η * B_j`. -/
noncomputable def lightSets (inst : PMCInstance U S m) (η : ℝ) (j : Fin m) : Finset S := by
  classical
  exact inst.family.filter fun s ↦ inst.cost s j ≤ η * inst.budget j

/-- Feasible heavy bundles on machine `j` fitting within `heavyBudget inst M b j`. -/
noncomputable def heavyBundles (inst : PMCInstance U S m) (η : ℝ) (M : ℕ)
    (b : Fin m → Fin (M + 1)) (j : Fin m) : Finset (Finset S) := by
  classical
  exact (heavySets inst η j).powerset.filter fun H ↦
    ∑ s ∈ H, inst.cost s j ≤ heavyBudget inst M b j

omit [DecidableEq U] in
private theorem empty_mem_heavyBundles (inst : PMCInstance U S m) (η : ℝ) (M : ℕ)
    (b : Fin m → Fin (M + 1)) (j : Fin m) :
    (∅ : Finset S) ∈ heavyBundles inst η M b j := by
  classical
  simp only [heavyBundles, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and,
    Finset.sum_empty]
  unfold heavyBudget
  have h1 : 0 ≤ ((b j).val : ℝ) / (M : ℝ) := by positivity
  exact mul_nonneg h1 (inst.budget_pos j).le

omit [DecidableEq U] in
private theorem lightSets_subset_family (inst : PMCInstance U S m) (η : ℝ) (j : Fin m) :
    lightSets inst η j ⊆ inst.family := by
  classical
  exact Finset.filter_subset _ _

omit [DecidableEq U] in
private theorem heavyBundles_subset_family {inst : PMCInstance U S m} {η : ℝ} {M : ℕ}
    {b : Fin m → Fin (M + 1)} {j : Fin m} {H : Finset S}
    (hH : H ∈ heavyBundles inst η M b j) :
    H ⊆ inst.family := by
  classical
  have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hH).1
  exact hsub.trans (Finset.filter_subset _ _)

omit [DecidableEq U] in
private theorem heavyBundles_cost_le {inst : PMCInstance U S m} {η : ℝ} {M : ℕ}
    {b : Fin m → Fin (M + 1)} {j : Fin m} {H : Finset S}
    (hH : H ∈ heavyBundles inst η M b j) :
    ∑ s ∈ H, inst.cost s j ≤ heavyBudget inst M b j := by
  classical
  exact (Finset.mem_filter.mp hH).2

/-- A feasible solution to the decoupled heavy-light hybrid LP for budget profile `b`. -/
structure HeavyLightLPSol (inst : PMCInstance U S m) (η : ℝ) (M : ℕ)
    (b : Fin m → Fin (M + 1)) where
  /-- Per-machine distribution over feasible heavy bundles. -/
  z : ∀ j : Fin m, PMF { H // H ∈ heavyBundles inst η M b j }
  /-- Fractional probabilities `x_{s, j} ∈ [0, 1]` on light sets. -/
  x : S → Fin m → ℝ
  /-- Fractional coverage variables `y_u ∈ [0, 1]`. -/
  y : U → ℝ
  /-- `0 ≤ x_{s, j}`. -/
  x_nonneg : ∀ s j, 0 ≤ x s j
  /-- `x_{s, j} ≤ 1`. -/
  x_le_one : ∀ s j, x s j ≤ 1
  /-- `x_{s, j} = 0` outside `lightSets inst η j`. -/
  x_zero_outside : ∀ s j, s ∉ lightSets inst η j → x s j = 0
  /-- `0 ≤ y_u`. -/
  y_nonneg : ∀ u, 0 ≤ y u
  /-- `y_u ≤ 1`. -/
  y_le_one : ∀ u, y u ≤ 1
  /-- Light budget constraint on machine `j`. -/
  light_budget_le : ∀ j : Fin m,
    ∑ s ∈ lightSets inst η j, inst.cost s j * x s j ≤ lightBudget inst M b j
  /-- Hybrid coverage constraint for each element `u ∈ inst.elems`. -/
  cov_le : ∀ u ∈ inst.elems,
    y u ≤ ∑ j : Fin m,
      (((z j).toOuterMeasure {H | u ∈ familyCoverage inst.sets H.1 inst.elems}).toReal +
        ∑ s ∈ (lightSets inst η j).filter (fun s ↦ u ∈ inst.sets s), x s j)

/-- Objective value `∑_{u ∈ U} y_u` of a `HeavyLightLPSol`. -/
def HeavyLightLPSol.obj {inst : PMCInstance U S m} {η : ℝ} {M : ℕ}
    {b : Fin m → Fin (M + 1)} (sol : HeavyLightLPSol inst η M b) : ℝ :=
  ∑ u ∈ inst.elems, sol.y u

/-- Embed any exact feasible assignment `F` (`IsFeasiblePMC inst 1 F`) into a `HeavyLightLPSol`
at its rounded heavy-budget profile `b`, preserving the exact coverage objective. -/
private theorem exists_heavyLightLP_of_feasible (inst : PMCInstance U S m) {η : ℝ} {M : ℕ}
    (hM : 0 < M) {F : Assignment S m} (hF : IsFeasiblePMC inst 1 F) :
    ∃ (b : Fin m → Fin (M + 1)) (sol : HeavyLightLPSol inst η M b),
      sol.obj = ((assignmentCoverage inst.sets F inst.elems).card : ℝ) := by
  classical
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let Hj : Fin m → Finset S := fun j ↦ (F j).filter fun s ↦ η * inst.budget j < inst.cost s j
  let Lj : Fin m → Finset S := fun j ↦ (F j).filter fun s ↦ inst.cost s j ≤ η * inst.budget j
  have hF_split : ∀ j, F j = Hj j ∪ Lj j := fun j ↦ by
    ext s; simp only [Hj, Lj, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hs; rcases lt_or_ge (η * inst.budget j) (inst.cost s j) with h | h
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr ⟨hs, h⟩
    · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
  have hF_disj : ∀ j, Disjoint (Hj j) (Lj j) := fun j ↦ by
    rw [Finset.disjoint_left]
    intro s h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    linarith
  have hH_le_B : ∀ j, ∑ s ∈ Hj j, inst.cost s j ≤ inst.budget j := by
    intro j
    have hbud := (isFeasiblePMC_iff.mp hF).2 j
    rw [one_mul, machineCost_eq_sum] at hbud
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s hs _ ↦
      inst.cost_nonneg s ((isFeasiblePMC_iff.mp hF).1 j hs) j).trans hbud
  let bVal : Fin m → ℕ := fun j ↦
    min M ⌈(M : ℝ) * (∑ s ∈ Hj j, inst.cost s j) / inst.budget j⌉₊
  let b : Fin m → Fin (M + 1) := fun j ↦ ⟨bVal j, Nat.lt_succ_of_le (min_le_left _ _)⟩
  have hb_ceil : ∀ j, bVal j = ⌈(M : ℝ) * (∑ s ∈ Hj j, inst.cost s j) / inst.budget j⌉₊ := by
    intro j
    refine min_eq_right (Nat.ceil_le.mpr ?_)
    rw [div_le_iff₀ (inst.budget_pos j)]
    exact mul_le_mul_of_nonneg_left (hH_le_B j) hMpos.le
  have hH_mem : ∀ j, Hj j ∈ heavyBundles inst η M b j := by
    intro j
    simp only [heavyBundles, heavySets, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · have hsF := (Finset.mem_filter.mp hs).1
      have hsgt := (Finset.mem_filter.mp hs).2
      have hsfam := (isFeasiblePMC_iff.mp hF).1 j hsF
      have hbud := (isFeasiblePMC_iff.mp hF).2 j
      rw [one_mul, machineCost_eq_sum] at hbud
      have hsle : inst.cost s j ≤ inst.budget j :=
        (Finset.single_le_sum (fun s' hs' ↦
          inst.cost_nonneg s' ((isFeasiblePMC_iff.mp hF).1 j hs') j) hsF).trans hbud
      exact Finset.mem_filter.mpr ⟨hsfam, hsgt, hsle⟩
    · unfold heavyBudget
      change ∑ s ∈ Hj j, inst.cost s j ≤ (bVal j : ℝ) / (M : ℝ) * inst.budget j
      rw [hb_ceil j]
      have hle := Nat.le_ceil ((M : ℝ) * (∑ s ∈ Hj j, inst.cost s j) / inst.budget j)
      have hmul := mul_le_mul_of_nonneg_right hle (div_nonneg (inst.budget_pos j).le hMpos.le)
      have hsimp : ((M : ℝ) * (∑ s ∈ Hj j, inst.cost s j) / inst.budget j) *
          (inst.budget j / (M : ℝ)) = ∑ s ∈ Hj j, inst.cost s j := by
        field_simp [hMpos.ne', (inst.budget_pos j).ne']
      rw [hsimp] at hmul
      linarith [show ((⌈(M : ℝ) * (∑ s ∈ Hj j, inst.cost s j) / inst.budget j⌉₊ : ℝ) / (M : ℝ)) *
          inst.budget j = (⌈(M : ℝ) * (∑ s ∈ Hj j, inst.cost s j) / inst.budget j⌉₊ : ℝ) *
          (inst.budget j / (M : ℝ)) by ring]
  have hL_sub : ∀ j, Lj j ⊆ lightSets inst η j := fun j s hs ↦ by
    have hsF := (Finset.mem_filter.mp hs).1
    have hsle := (Finset.mem_filter.mp hs).2
    exact Finset.mem_filter.mpr ⟨(isFeasiblePMC_iff.mp hF).1 j hsF, hsle⟩
  have hL_bud : ∀ j, ∑ s ∈ Lj j, inst.cost s j ≤ lightBudget inst M b j := by
    intro j
    have hbud := (isFeasiblePMC_iff.mp hF).2 j
    rw [one_mul, machineCost_eq_sum, hF_split j, Finset.sum_union (hF_disj j)] at hbud
    unfold lightBudget heavyBudget
    change ∑ s ∈ Lj j, inst.cost s j ≤
      inst.budget j - (bVal j : ℝ) / (M : ℝ) * inst.budget j + (1 / (M : ℝ)) * inst.budget j
    rw [hb_ceil j]
    have hlt_ceil : ((⌈(M : ℝ) * (∑ s ∈ Hj j, inst.cost s j) / inst.budget j⌉₊ : ℝ) - 1) ≤
        (M : ℝ) * (∑ s ∈ Hj j, inst.cost s j) / inst.budget j := by
      have hnn : 0 ≤ (M : ℝ) * (∑ s ∈ Hj j, inst.cost s j) / inst.budget j :=
        div_nonneg (mul_nonneg hMpos.le (Finset.sum_nonneg fun s hs ↦
          inst.cost_nonneg s ((isFeasiblePMC_iff.mp hF).1 j (Finset.mem_filter.mp hs).1) j))
          (inst.budget_pos j).le
      linarith [Nat.ceil_lt_add_one hnn]
    have hmul := mul_le_mul_of_nonneg_right hlt_ceil (div_nonneg (inst.budget_pos j).le hMpos.le)
    have hsimp : ((M : ℝ) * (∑ s ∈ Hj j, inst.cost s j) / inst.budget j) *
        (inst.budget j / (M : ℝ)) = ∑ s ∈ Hj j, inst.cost s j := by
      field_simp [hMpos.ne', (inst.budget_pos j).ne']
    rw [hsimp] at hmul
    have halg : (((⌈(M : ℝ) * (∑ s ∈ Hj j, inst.cost s j) / inst.budget j⌉₊ : ℝ) - 1) *
        (inst.budget j / (M : ℝ))) =
        (⌈(M : ℝ) * (∑ s ∈ Hj j, inst.cost s j) / inst.budget j⌉₊ : ℝ) / (M : ℝ) * inst.budget j -
          (1 / (M : ℝ)) * inst.budget j := by ring
    linarith
  let sol : HeavyLightLPSol inst η M b :=
    { z := fun j ↦ PMF.pure ⟨Hj j, hH_mem j⟩
      x := fun s j ↦ if s ∈ Lj j then 1 else 0
      y := fun u ↦ if u ∈ assignmentCoverage inst.sets F inst.elems then 1 else 0
      x_nonneg := fun s j ↦ by split_ifs <;> norm_num
      x_le_one := fun s j ↦ by split_ifs <;> norm_num
      x_zero_outside := fun s j hnot ↦ by
        have hnotL : s ∉ Lj j := fun hs ↦ hnot (hL_sub j hs)
        simp [hnotL]
      y_nonneg := fun u ↦ by split_ifs <;> norm_num
      y_le_one := fun u ↦ by split_ifs <;> norm_num
      light_budget_le := fun j ↦ by
        have hrew : ∑ s ∈ lightSets inst η j,
            inst.cost s j * (if s ∈ Lj j then (1 : ℝ) else 0) =
            ∑ s ∈ Lj j, inst.cost s j := by
          have h1 : ∀ s ∈ lightSets inst η j,
              inst.cost s j * (if s ∈ Lj j then (1 : ℝ) else 0) =
                if s ∈ Lj j then inst.cost s j else 0 := fun s _ ↦ by split_ifs <;> ring
          rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
          have hfilt : (lightSets inst η j).filter (fun s ↦ s ∈ Lj j) = Lj j := by
            ext s; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hs ↦ hL_sub j hs
          rw [hfilt]
        rw [hrew]
        exact hL_bud j
      cov_le := fun u hu ↦ by
        split_ifs with hucov
        · rw [mem_assignmentCoverage] at hucov
          obtain ⟨⟨j₀, s₀, hs₀, hus₀⟩, -⟩ := hucov
          have hterm_nn : ∀ j : Fin m, 0 ≤
              (((PMF.pure
                (⟨Hj j, hH_mem j⟩ : { H // H ∈ heavyBundles inst η M b j })).toOuterMeasure
                {H | u ∈ familyCoverage inst.sets H.1 inst.elems}).toReal +
                ∑ s ∈ (lightSets inst η j).filter (fun s ↦ u ∈ inst.sets s),
                  if s ∈ Lj j then (1 : ℝ) else 0) := fun j ↦
            add_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun s _ ↦ by split_ifs <;> norm_num)
          refine le_trans ?_ (Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_univ j₀))
          rw [hF_split j₀, Finset.mem_union] at hs₀
          rcases hs₀ with hsH | hsL
          · have hmem : (⟨Hj j₀, hH_mem j₀⟩ : { H // H ∈ heavyBundles inst η M b j₀ }) ∈
                {H : { H // H ∈ heavyBundles inst η M b j₀ } |
                  u ∈ familyCoverage inst.sets H.1 inst.elems} :=
              mem_familyCoverage.mpr ⟨⟨s₀, hsH, hus₀⟩, hu⟩
            have hprob : ((PMF.pure
                (⟨Hj j₀, hH_mem j₀⟩ : { H // H ∈ heavyBundles inst η M b j₀ })).toOuterMeasure
                {H | u ∈ familyCoverage inst.sets H.1 inst.elems}).toReal = 1 := by
              rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
              rw [Finset.sum_eq_single
                (⟨Hj j₀, hH_mem j₀⟩ : { H // H ∈ heavyBundles inst η M b j₀ })]
              · simp [hmem]
              · intro H _ hne; simp [PMF.pure_apply, hne]
              · intro h; exact (h (Finset.mem_univ _)).elim
            have hnn : 0 ≤ ∑ s ∈ (lightSets inst η j₀).filter (fun s ↦ u ∈ inst.sets s),
                if s ∈ Lj j₀ then (1 : ℝ) else 0 :=
              Finset.sum_nonneg fun s _ ↦ by split_ifs <;> norm_num
            linarith
          · have hs_filt : s₀ ∈ (lightSets inst η j₀).filter (fun s ↦ u ∈ inst.sets s) :=
              Finset.mem_filter.mpr ⟨hL_sub j₀ hsL, hus₀⟩
            have hsum_ge : (1 : ℝ) ≤ ∑ s ∈ (lightSets inst η j₀).filter (fun s ↦ u ∈ inst.sets s),
                if s ∈ Lj j₀ then (1 : ℝ) else 0 := by
              calc (1 : ℝ) = (if s₀ ∈ Lj j₀ then (1 : ℝ) else 0) := by simp [hsL]
                _ ≤ _ := Finset.single_le_sum
                    (f := fun s ↦ if s ∈ Lj j₀ then (1 : ℝ) else 0)
                    (fun s _ ↦ by split_ifs <;> norm_num) hs_filt
            have hnn : 0 ≤ ((PMF.pure
                (⟨Hj j₀, hH_mem j₀⟩ : { H // H ∈ heavyBundles inst η M b j₀ })).toOuterMeasure
                {H | u ∈ familyCoverage inst.sets H.1 inst.elems}).toReal :=
              ENNReal.toReal_nonneg
            linarith
        · exact Finset.sum_nonneg fun j _ ↦
            add_nonneg ENNReal.toReal_nonneg
              (Finset.sum_nonneg fun s _ ↦ by split_ifs <;> norm_num) }
  refine ⟨b, sol, ?_⟩
  unfold HeavyLightLPSol.obj
  change ∑ u ∈ inst.elems,
    (if u ∈ assignmentCoverage inst.sets F inst.elems then (1 : ℝ) else 0) = _
  rw [← Finset.sum_filter]
  have hfilt : inst.elems.filter (fun u ↦ u ∈ assignmentCoverage inst.sets F inst.elems) =
      assignmentCoverage inst.sets F inst.elems := by
    ext u
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hu ↦ assignmentCoverage_subset _ _ _ hu
  rw [hfilt]; simp

/-- Existence of a heavy-budget profile `b` and an optimal `HeavyLightLPSol` attaining objective at
least `pmcOpt inst`. -/
theorem exists_opt_heavyLightLP (inst : PMCInstance U S m) {η : ℝ} {M : ℕ} (hM : 0 < M) :
    ∃ (b : Fin m → Fin (M + 1)) (sol : HeavyLightLPSol inst η M b),
      (pmcOpt inst : ℝ) ≤ sol.obj := by
  obtain ⟨F, hF, hFcard⟩ := exists_pmcOpt_assignment inst
  obtain ⟨b, sol, hobj⟩ := exists_heavyLightLP_of_feasible inst (η := η) hM hF
  exact ⟨b, sol, by rw [hobj, hFcard]⟩

/-- Light set collection selected by boolean sample `τ` on machine `j`. -/
noncomputable def lightRawSet (inst : PMCInstance U S m) (η : ℝ) (j : Fin m)
    (τ : { s // s ∈ lightSets inst η j } → Bool) : Finset S :=
  (lightSets inst η j).attach.filter (fun s ↦ τ s = true) |>.map
    ⟨Subtype.val, Subtype.val_injective⟩

/-- Truncated light set collection on machine `j`: keeps `lightRawSet` if its total cost is at most
`lightBudget inst M b j + (μ / 2) * inst.budget j`, and drops to `∅` otherwise. -/
noncomputable def lightTruncSet (inst : PMCInstance U S m) (η : ℝ) (M : ℕ)
    (b : Fin m → Fin (M + 1)) (μ : ℝ) (j : Fin m)
    (τ : { s // s ∈ lightSets inst η j } → Bool) : Finset S := by
  classical
  exact if ∑ s ∈ lightRawSet inst η j τ, inst.cost s j ≤
      lightBudget inst M b j + (μ / 2) * inst.budget j then
    lightRawSet inst η j τ
  else ∅

omit [DecidableEq U] in
private theorem mem_lightRawSet {inst : PMCInstance U S m} {η : ℝ} {j : Fin m}
    {τ : { s // s ∈ lightSets inst η j } → Bool} {s : S} :
    s ∈ lightRawSet inst η j τ ↔ ∃ hs : s ∈ lightSets inst η j, τ ⟨s, hs⟩ = true := by
  simp [lightRawSet]

omit [DecidableEq U] in
private theorem lightRawSet_subset (inst : PMCInstance U S m) (η : ℝ) (j : Fin m)
    (τ : { s // s ∈ lightSets inst η j } → Bool) :
    lightRawSet inst η j τ ⊆ lightSets inst η j := fun _ hs ↦ (mem_lightRawSet.mp hs).1

omit [DecidableEq U] in
private theorem sum_cost_lightRawSet (inst : PMCInstance U S m) (η : ℝ) (j : Fin m)
    (τ : { s // s ∈ lightSets inst η j } → Bool) :
    ∑ s ∈ lightRawSet inst η j τ, inst.cost s j =
      ∑ s : { s // s ∈ lightSets inst η j }, if τ s = true then inst.cost s.1 j else 0 := by
  unfold lightRawSet
  rw [Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Finset.sum_filter]
  rfl

/-- Sample space of decoupled heavy-light rounding: per machine `j`, a heavy bundle `H_j` and a
boolean light-set vector `τ_j`. -/
abbrev HybridOutcome (inst : PMCInstance U S m) (η : ℝ) (M : ℕ) (b : Fin m → Fin (M + 1)) :=
  ∀ j : Fin m, { H // H ∈ heavyBundles inst η M b j } × ({ s // s ∈ lightSets inst η j } → Bool)

/-- Independent Bernoulli sampling distribution over light sets on machine `j`. -/
noncomputable def lightSamplePMF {inst : PMCInstance U S m} {η : ℝ} {M : ℕ}
    {b : Fin m → Fin (M + 1)} (sol : HeavyLightLPSol inst η M b) (j : Fin m) :
    PMF ({ s // s ∈ lightSets inst η j } → Bool) :=
  Cslib.Probability.PMF.pi fun s ↦
    bernoulliReal (sol.x s.1 j) (sol.x_nonneg s.1 j) (sol.x_le_one s.1 j)

/-- Per-machine independent product of heavy bundle distribution `sol.z j` and light sampling
`lightSamplePMF sol j`. -/
noncomputable def machinePairPMF {inst : PMCInstance U S m} {η : ℝ} {M : ℕ}
    {b : Fin m → Fin (M + 1)} (sol : HeavyLightLPSol inst η M b) (j : Fin m) :
    PMF ({ H // H ∈ heavyBundles inst η M b j } × ({ s // s ∈ lightSets inst η j } → Bool)) :=
  (sol.z j).bind fun H ↦ (lightSamplePMF sol j).map fun τ ↦ (H, τ)

/-- Full decoupled heavy-light rounding distribution across all `m` independent machines. -/
noncomputable def hybridOutcomePMF {inst : PMCInstance U S m} {η : ℝ} {M : ℕ}
    {b : Fin m → Fin (M + 1)} (sol : HeavyLightLPSol inst η M b) :
    PMF (HybridOutcome inst η M b) :=
  Cslib.Probability.PMF.pi fun j ↦ machinePairPMF sol j

/-- Truncated hybrid assignment extracted from an outcome `ω : HybridOutcome inst η M b`. -/
noncomputable def hybridAssign (inst : PMCInstance U S m) (η : ℝ) (M : ℕ)
    (b : Fin m → Fin (M + 1)) (μ : ℝ) (ω : HybridOutcome inst η M b) : Assignment S m := by
  classical
  exact fun j ↦ (ω j).1.1 ∪ lightTruncSet inst η M b μ j (ω j).2

omit [DecidableEq U] in
/-- **Deterministic `(1 + μ)`-feasibility of truncated hybrid rounding**:
EVERY outcome `ω` produces an assignment `hybridAssign` satisfying `IsFeasiblePMC inst (1 + μ)`. -/
theorem hybridAssign_feasible (inst : PMCInstance U S m) {μ ε : ℝ} (hμ : 0 < μ)
    (b : Fin m → Fin (hlGrid μ + 1)) (ω : HybridOutcome inst (hlThreshold μ ε) (hlGrid μ) b) :
    IsFeasiblePMC inst (1 + μ) (hybridAssign inst (hlThreshold μ ε) (hlGrid μ) b μ ω) := by
  classical
  rw [isFeasiblePMC_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · change (ω j).1.1 ∪ lightTruncSet inst (hlThreshold μ ε) (hlGrid μ) b μ j (ω j).2 ⊆ inst.family
    refine Finset.union_subset (heavyBundles_subset_family (ω j).1.2) ?_
    unfold lightTruncSet
    split_ifs
    · exact (lightRawSet_subset _ _ _ _).trans (lightSets_subset_family _ _ _)
    · exact Finset.empty_subset _
  · rw [machineCost_eq_sum]
    change ∑ s ∈ (ω j).1.1 ∪ lightTruncSet inst (hlThreshold μ ε) (hlGrid μ) b μ j (ω j).2,
        inst.cost s j ≤ (1 + μ) * inst.budget j
    have hH_nn : ∀ s ∈ (ω j).1.1, 0 ≤ inst.cost s j := fun s hs ↦
      inst.cost_nonneg s (heavyBundles_subset_family (ω j).1.2 hs) j
    have hL_nn : ∀ s ∈ lightTruncSet inst (hlThreshold μ ε) (hlGrid μ) b μ j (ω j).2,
        0 ≤ inst.cost s j := fun s hs ↦ by
      unfold lightTruncSet at hs
      split_ifs at hs
      · exact inst.cost_nonneg s (lightSets_subset_family _ _ _ (lightRawSet_subset _ _ _ _ hs)) j
      · exact (Finset.notMem_empty s hs).elim
    have hunion : ∑ s ∈ (ω j).1.1 ∪ lightTruncSet inst (hlThreshold μ ε) (hlGrid μ) b μ j (ω j).2,
        inst.cost s j ≤
        (∑ s ∈ (ω j).1.1, inst.cost s j) +
          ∑ s ∈ lightTruncSet inst (hlThreshold μ ε) (hlGrid μ) b μ j (ω j).2, inst.cost s j := by
      have hEq := Finset.sum_union_inter (s₁ := (ω j).1.1)
        (s₂ := lightTruncSet inst (hlThreshold μ ε) (hlGrid μ) b μ j (ω j).2)
        (f := fun s ↦ inst.cost s j)
      have hinter : 0 ≤ ∑ s ∈ (ω j).1.1 ∩
          lightTruncSet inst (hlThreshold μ ε) (hlGrid μ) b μ j (ω j).2, inst.cost s j :=
        Finset.sum_nonneg fun s hs ↦ hH_nn s (Finset.mem_inter.mp hs).1
      linarith
    have hH_le : ∑ s ∈ (ω j).1.1, inst.cost s j ≤ heavyBudget inst (hlGrid μ) b j :=
      heavyBundles_cost_le (ω j).1.2
    have hL_le : ∑ s ∈ lightTruncSet inst (hlThreshold μ ε) (hlGrid μ) b μ j (ω j).2,
        inst.cost s j ≤ lightBudget inst (hlGrid μ) b j + (μ / 2) * inst.budget j := by
      unfold lightTruncSet
      split_ifs with hle
      · exact hle
      · rw [Finset.sum_empty]
        unfold lightBudget heavyBudget
        have hbj_le : ((b j).val : ℝ) ≤ (hlGrid μ : ℝ) := by
          exact_mod_cast Nat.le_of_lt_succ (b j).2
        have hMpos : (0 : ℝ) < (hlGrid μ : ℝ) := Nat.cast_pos.mpr (hlGrid_pos μ)
        have hdiv_le : ((b j).val : ℝ) / (hlGrid μ : ℝ) ≤ 1 := (div_le_one hMpos).mpr hbj_le
        have h1 : 0 ≤ inst.budget j - ((b j).val : ℝ) / (hlGrid μ : ℝ) * inst.budget j := by
          nlinarith [inst.budget_pos j]
        have h2 : 0 ≤ (1 / (hlGrid μ : ℝ)) * inst.budget j := by
          exact mul_nonneg (by positivity) (inst.budget_pos j).le
        have h3 : 0 ≤ (μ / 2) * inst.budget j := by
          exact mul_nonneg (by linarith) (inst.budget_pos j).le
        linarith
    have hsum_bud : heavyBudget inst (hlGrid μ) b j +
        (lightBudget inst (hlGrid μ) b j + (μ / 2) * inst.budget j) ≤ (1 + μ) * inst.budget j := by
      unfold lightBudget
      have hMle := one_div_hlGrid_le hμ
      nlinarith [inst.budget_pos j]
    linarith

/-- Conditional truncation tail bound on machine `j`: fixing a subset `D` of light sets to `false`
and one light set `s₀ ∉ D` to `true`, the probability that the remaining independent light sets
push the total light cost above `lightBudget + (μ / 2) * B_j` is at most `ε`. -/
private theorem light_trunc_tail_cond [DecidableEq S] {inst : PMCInstance U S m} {μ ε : ℝ}
    (hμ : 0 < μ) (hε0 : 0 < ε) {b : Fin m → Fin (hlGrid μ + 1)}
    (sol : HeavyLightLPSol inst (hlThreshold μ ε) (hlGrid μ) b) (j : Fin m)
    (D : Finset { s // s ∈ lightSets inst (hlThreshold μ ε) j })
    (s₀ : { s // s ∈ lightSets inst (hlThreshold μ ε) j }) :
    let η := hlThreshold μ ε
    let L := { s // s ∈ lightSets inst η j }
    let Rset : Finset L := Finset.univ \ insert s₀ D
    let pRest : { s // s ∈ Rset } → PMF Bool :=
      fun s ↦ bernoulliReal (sol.x s.1.1 j) (sol.x_nonneg _ _) (sol.x_le_one _ _)
    ((Cslib.Probability.PMF.pi pRest).toOuterMeasure
      {σ | lightBudget inst (hlGrid μ) b j + (μ / 2) * inst.budget j <
        inst.cost s₀.1 j +
          ∑ s : { s // s ∈ Rset }, if σ s = true then inst.cost s.1.1 j else 0}).toReal ≤ ε := by
  classical
  let η := hlThreshold μ ε
  have hηpos : 0 < η := hlThreshold_pos hμ
  have hηq : η ≤ μ / 4 := hlThreshold_le_quarter μ ε
  have hBj : 0 < inst.budget j := inst.budget_pos j
  have hηB : 0 < η * inst.budget j := mul_pos hηpos hBj
  let L := { s // s ∈ lightSets inst η j }
  let Rset : Finset L := Finset.univ \ insert s₀ D
  let pRest : { s // s ∈ Rset } → PMF Bool :=
    fun s ↦ bernoulliReal (sol.x s.1.1 j) (sol.x_nonneg _ _) (sol.x_le_one _ _)
  let score : ∀ s : { s // s ∈ Rset }, Bool → ℝ := fun s a ↦
    if a = true then inst.cost s.1.1 j / (η * inst.budget j) else 0
  have hscore_mem : ∀ s a, a ∈ (pRest s).support → score s a ∈ Set.Icc (0 : ℝ) 1 := by
    intro s a _
    dsimp only [score]
    split_ifs
    · have hsL := s.1.2
      have hle : inst.cost s.1.1 j ≤ η * inst.budget j := (Finset.mem_filter.mp hsL).2
      have hnn : 0 ≤ inst.cost s.1.1 j :=
        inst.cost_nonneg s.1.1 (lightSets_subset_family _ _ _ hsL) j
      exact ⟨div_nonneg hnn hηB.le, (div_le_one hηB).mpr hle⟩
    · exact ⟨le_rfl, zero_le_one⟩
  set t0 := hlParamT μ
  have ht0_pos : 0 < t0 := hlParamT_pos hμ
  have ht0_le1 : t0 ≤ 1 := hlParamT_le_one μ
  let thresh : ℝ :=
    (lightBudget inst (hlGrid μ) b j + (μ / 4) * inst.budget j) / (η * inst.budget j)
  have hch := Cslib.Probability.PMF.pi_sum_ge_le_exp pRest score hscore_mem ht0_pos.le thresh
  set meanR := ∑ s : { s // s ∈ Rset }, ∑ a : Bool, (pRest s a).toReal * score s a
  have hmean_le : meanR ≤ lightBudget inst (hlGrid μ) b j / (η * inst.budget j) := by
    have hterm : ∀ s : { s // s ∈ Rset },
        ∑ a : Bool, (pRest s a).toReal * score s a =
          (inst.cost s.1.1 j * sol.x s.1.1 j) / (η * inst.budget j) := by
      intro s
      rw [Fintype.sum_bool]
      simp only [score, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero, pRest,
        bernoulliReal_true_toReal]
      ring
    dsimp only [meanR]
    simp_rw [hterm, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hηB.le
    calc ∑ s : { s // s ∈ Rset }, inst.cost s.1.1 j * sol.x s.1.1 j
        = ∑ s ∈ Rset, inst.cost s.1 j * sol.x s.1 j :=
          Finset.sum_coe_sort Rset (fun s : L ↦ inst.cost s.1 j * sol.x s.1 j)
      _ ≤ ∑ s : L, inst.cost s.1 j * sol.x s.1 j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Rset) fun s _ _ ↦
            mul_nonneg (inst.cost_nonneg s.1 (lightSets_subset_family _ _ _ s.2) j)
              (sol.x_nonneg s.1 j)
      _ = ∑ s ∈ lightSets inst η j, inst.cost s j * sol.x s j := by
          rw [← Finset.sum_attach (s := lightSets inst η j)]; rfl
      _ ≤ lightBudget inst (hlGrid μ) b j := sol.light_budget_le j
  have hLB_le : lightBudget inst (hlGrid μ) b j ≤ (1 + μ / 2) * inst.budget j := by
    unfold lightBudget heavyBudget
    have hHnn : 0 ≤ ((b j).val : ℝ) / (hlGrid μ : ℝ) * inst.budget j :=
      mul_nonneg (by positivity) hBj.le
    have hMle := one_div_hlGrid_le hμ
    nlinarith
  have hmean_ub : meanR ≤ (1 + μ / 2) / η := by
    refine hmean_le.trans ?_
    have : lightBudget inst (hlGrid μ) b j / (η * inst.budget j) ≤
        ((1 + μ / 2) * inst.budget j) / (η * inst.budget j) :=
      div_le_div_of_nonneg_right hLB_le hηB.le
    refine this.trans_eq ?_
    field_simp [hηpos.ne', hBj.ne']
  have hsub : {σ : { s // s ∈ Rset } → Bool |
      lightBudget inst (hlGrid μ) b j + (μ / 2) * inst.budget j <
        inst.cost s₀.1 j +
          ∑ s : { s // s ∈ Rset }, if σ s = true then inst.cost s.1.1 j else 0} ⊆
      {σ | thresh ≤ ∑ s : { s // s ∈ Rset }, score s (σ s)} := by
    intro σ hσ
    rw [Set.mem_ofPred_eq] at hσ ⊢
    have hs₀_le : inst.cost s₀.1 j ≤ (μ / 4) * inst.budget j :=
      ((Finset.mem_filter.mp s₀.2).2).trans (mul_le_mul_of_nonneg_right hηq hBj.le)
    have hsum_eq : ∑ s : { s // s ∈ Rset }, score s (σ s) =
        (∑ s : { s // s ∈ Rset }, if σ s = true then inst.cost s.1.1 j else 0) /
          (η * inst.budget j) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ ↦ by dsimp only [score]; split_ifs <;> simp
    rw [hsum_eq]
    exact div_le_div_of_nonneg_right (by linarith) hηB.le
  have hprob_le := (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans hch
  have hexp_bound : -t0 * thresh + meanR * (Real.exp t0 - 1) ≤ -(hlConst μ / η) := by
    have hexp_t0 : Real.exp t0 - 1 ≤ t0 + t0 ^ 2 := by
      linarith [exp_le_one_add_add_sq ht0_pos.le ht0_le1]
    have hmean_nn : 0 ≤ meanR := Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦
      mul_nonneg ENNReal.toReal_nonneg (by
        dsimp only [score]; split_ifs
        · exact div_nonneg (inst.cost_nonneg s.1.1 (lightSets_subset_family _ _ _ s.1.2) j) hηB.le
        · exact le_rfl)
    have h1 : -t0 * thresh + meanR * (Real.exp t0 - 1) ≤
        -t0 * thresh + meanR * (t0 + t0 ^ 2) := by nlinarith
    have hthresh_eq : thresh =
        lightBudget inst (hlGrid μ) b j / (η * inst.budget j) + (μ / 4) / η := by
      dsimp only [thresh]
      field_simp [hηpos.ne', hBj.ne']
    have h2 : -t0 * thresh + meanR * (t0 + t0 ^ 2) ≤
        -t0 * ((μ / 4) / η) + ((1 + μ / 2) / η) * t0 ^ 2 := by
      rw [hthresh_eq]
      have hsq_nn : 0 ≤ t0 ^ 2 := sq_nonneg t0
      nlinarith
    have h3 : (1 + μ / 2) * t0 ≤ μ / 8 := hlParamT_mul_le hμ
    have h4 : -t0 * ((μ / 4) / η) + ((1 + μ / 2) / η) * t0 ^ 2 =
        (t0 / η) * (-(μ / 4) + (1 + μ / 2) * t0) := by ring
    have h5 : (t0 / η) * (-(μ / 4) + (1 + μ / 2) * t0) ≤ (t0 / η) * (-(μ / 8)) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg ht0_pos.le hηpos.le)
    have h6 : (t0 / η) * (-(μ / 8)) = -(hlConst μ / η) := by
      unfold hlConst; ring
    linarith
  exact hprob_le.trans ((Real.exp_le_exp.mpr hexp_bound).trans (exp_neg_hlConst_div_le hμ hε0))

/-- Per-machine light truncation coverage retention: for every element `u ∈ inst.elems` and machine
`j`, `Pr[u ∈ cov(lightTruncSet τ)] ≥ (1 - ε) * Pr[u ∈ cov(lightRawSet τ)]`. -/
private theorem light_trunc_prob_ge {inst : PMCInstance U S m} {μ ε : ℝ}
    (hμ : 0 < μ) (hε0 : 0 < ε) {b : Fin m → Fin (hlGrid μ + 1)}
    (sol : HeavyLightLPSol inst (hlThreshold μ ε) (hlGrid μ) b) (j : Fin m)
    {u : U} (hu : u ∈ inst.elems) :
    let η := hlThreshold μ ε
    (1 - ε) * ((lightSamplePMF sol j).toOuterMeasure
      {τ | u ∈ familyCoverage inst.sets (lightRawSet inst η j τ) inst.elems}).toReal ≤
    ((lightSamplePMF sol j).toOuterMeasure
      {τ | u ∈ familyCoverage inst.sets
        (lightTruncSet inst η (hlGrid μ) b μ j τ) inst.elems}).toReal := by
  classical
  let η := hlThreshold μ ε
  let L := { s // s ∈ lightSets inst η j }
  let Lu : Finset L := Finset.univ.filter fun s : L ↦ u ∈ inst.sets s.1
  let xs : List L := Lu.toList
  have hxs_nodup : xs.Nodup := Finset.nodup_toList Lu
  have hxs_mem : ∀ s : L, s ∈ xs ↔ s ∈ Lu := fun s ↦ Finset.mem_toList
  let Eraw : Set (L → Bool) :=
    {τ | u ∈ familyCoverage inst.sets (lightRawSet inst η j τ) inst.elems}
  let Egood : Set (L → Bool) :=
    {τ | ∑ s ∈ lightRawSet inst η j τ, inst.cost s j ≤
      lightBudget inst (hlGrid μ) b j + (μ / 2) * inst.budget j}
  let prefFin : Fin xs.length → Finset L := fun k ↦
    (Finset.univ.filter fun i : Fin xs.length ↦ i.val < k.val).image fun i ↦ xs[i]
  let Ek : Fin xs.length → Set (L → Bool) := fun k ↦
    {τ | (∀ s ∈ prefFin k, τ s = false) ∧ τ xs[k] = true}
  have hxs_not_pref : ∀ k : Fin xs.length, xs[k] ∉ prefFin k := by
    intro k hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨i, hi, heq⟩ := hmem
    have hlt : i.val < k.val := (Finset.mem_filter.mp hi).2
    have hidx : i.val = k.val := (List.Nodup.getElem_inj_iff hxs_nodup).mp heq
    omega
  have hEraw_eq : Eraw = ⋃ k : Fin xs.length, Ek k := by
    ext τ
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Eraw, Ek, mem_familyCoverage, hu, and_true,
      mem_lightRawSet]
    constructor
    · rintro ⟨s, ⟨hsL, hτs⟩, hus⟩
      have hsLu : (⟨s, hsL⟩ : L) ∈ Lu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hus⟩
      have hex : ∃ n : ℕ, ∃ h : n < xs.length, τ (xs[n]'h) = true := by
        obtain ⟨n, hn, heq⟩ := List.mem_iff_getElem.mp ((hxs_mem ⟨s, hsL⟩).mpr hsLu)
        exact ⟨n, hn, by rwa [heq]⟩
      let k0 := Nat.find hex
      have hk0_spec : ∃ h : k0 < xs.length, τ (xs[k0]'h) = true := Nat.find_spec hex
      obtain ⟨hk0_lt, hk0_true⟩ := hk0_spec
      refine ⟨⟨k0, hk0_lt⟩, fun s' hs' ↦ ?_, hk0_true⟩
      rw [Finset.mem_image] at hs'
      obtain ⟨i, hi, rfl⟩ := hs'
      have hilt : i.val < k0 := (Finset.mem_filter.mp hi).2
      have hnot := Nat.find_min hex hilt
      cases hval : τ xs[i] with
      | false => rfl
      | true => exact (hnot ⟨i.2, hval⟩).elim
    · rintro ⟨k, -, htrue⟩
      have hmemLu : xs[k] ∈ Lu := (hxs_mem xs[k]).mp (List.getElem_mem k.2)
      exact ⟨xs[k].1, ⟨xs[k].2, htrue⟩, (Finset.mem_filter.mp hmemLu).2⟩
  have hEk_disj : ∀ k₁ k₂ : Fin xs.length, k₁ ≠ k₂ → Disjoint (Ek k₁) (Ek k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro τ h1 h2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hmem : xs[k₁] ∈ prefFin k₂ := Finset.mem_image.mpr
        ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      have hf := h2.1 xs[k₁] hmem
      rw [h1.2] at hf; exact Bool.noConfusion hf
    · have hmem : xs[k₂] ∈ prefFin k₁ := Finset.mem_image.mpr
        ⟨k₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, rfl⟩
      have hf := h1.1 xs[k₂] hmem
      rw [h2.2] at hf; exact Bool.noConfusion hf
  have hprob_disjUnion : ∀ (F : Fin xs.length → Set (L → Bool)),
      (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (F k₁) (F k₂)) →
      ((lightSamplePMF sol j).toOuterMeasure (⋃ k, F k)).toReal =
        ∑ k : Fin xs.length, ((lightSamplePMF sol j).toOuterMeasure (F k)).toReal := by
    intro F hFdisj
    simp only [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases hτ : τ ∈ ⋃ k, F k
    · obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hτ
      rw [ite_eq_left hτ, Finset.sum_eq_single k₀]
      · simp [hk₀]
      · intro k _ hne
        have hnot : τ ∉ F k := fun hk ↦ Set.disjoint_left.mp (hFdisj k₀ k hne.symm) hk₀ hk
        simp [hnot]
      · intro h; exact (h (Finset.mem_univ k₀)).elim
    · rw [ite_eq_right hτ]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hnot : τ ∉ F k := fun hk ↦ hτ (Set.mem_iUnion.mpr ⟨k, hk⟩)
      simp [hnot]
  have hEk_trunc : ∀ k : Fin xs.length,
      (1 - ε) * ((lightSamplePMF sol j).toOuterMeasure (Ek k)).toReal ≤
        ((lightSamplePMF sol j).toOuterMeasure (Ek k ∩ Egood)).toReal := by
    intro k
    let D := prefFin k
    let s₀ := xs[k]
    have hs₀ : s₀ ∉ D := hxs_not_pref k
    let Rset : Finset L := Finset.univ \ insert s₀ D
    let pCoin : L → PMF Bool := fun s ↦
      bernoulliReal (sol.x s.1 j) (sol.x_nonneg _ _) (sol.x_le_one _ _)
    let pRest : { s // s ∈ Rset } → PMF Bool := fun s ↦ pCoin s.1
    let cPre : ℝ := (pCoin s₀ true).toReal * ∏ s ∈ D, (pCoin s false).toReal
    have hcPre_nn : 0 ≤ cPre := mul_nonneg ENNReal.toReal_nonneg
      (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    let extOf : ({ s // s ∈ Rset } → Bool) → (L → Bool) := fun σ s ↦
      if h : s ∈ Rset then σ ⟨s, h⟩ else if s = s₀ then true else false
    have hext_mem : ∀ σ, extOf σ ∈ Ek k := by
      intro σ
      refine ⟨fun s hs ↦ ?_, ?_⟩
      · have hsD : s ∈ D := hs
        have hnotR : s ∉ Rset := by simp [Rset, hsD]
        have hne : s ≠ s₀ := fun heq ↦ hs₀ (heq ▸ hsD)
        simp [extOf, hnotR, hne]
      · have hnotR : s₀ ∉ Rset := by simp [Rset]
        change extOf σ s₀ = true
        simp [extOf, hnotR]
    have hext_inj : Function.Injective extOf := by
      intro σ₁ σ₂ heq
      funext ⟨s, hs⟩
      have := congrFun heq s
      simpa [extOf, hs] using this
    have hext_surj : ∀ τ ∈ Ek k, ∃ σ, extOf σ = τ := by
      intro τ hτ
      refine ⟨fun s ↦ τ s.1, ?_⟩
      funext s
      by_cases hsR : s ∈ Rset
      · simp [extOf, hsR]
      · simp only [extOf, hsR, ↓reduceDIte]
        have hmem : s ∈ insert s₀ D := by
          simp only [Rset, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hsR
          exact hsR
        rcases Finset.mem_insert.mp hmem with rfl | hsD
        · simp only [↓reduceIte]; exact hτ.2.symm
        · have hne : s ≠ s₀ := fun h ↦ hs₀ (h ▸ hsD)
          simp only [hne, ↓reduceIte]; exact (hτ.1 s hsD).symm
    have hext_pmf : ∀ σ, (lightSamplePMF sol j (extOf σ)).toReal =
        cPre * (Cslib.Probability.PMF.pi pRest σ).toReal := by
      intro σ
      simp only [lightSamplePMF, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
      have hpart : (Finset.univ : Finset L) = insert s₀ D ∪ Rset := by
        ext s; simp only [Rset, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
      have hdisj_part : Disjoint (insert s₀ D) Rset := Finset.disjoint_sdiff
      conv_lhs => rw [hpart, Finset.prod_union hdisj_part, Finset.prod_insert hs₀]
      have h1 : (pCoin s₀ (extOf σ s₀)).toReal = (pCoin s₀ true).toReal := by
        have hnotR : s₀ ∉ Rset := by simp [Rset]
        simp [extOf, hnotR]
      have h2 : ∏ s ∈ D, (pCoin s (extOf σ s)).toReal = ∏ s ∈ D, (pCoin s false).toReal := by
        refine Finset.prod_congr rfl fun s hs ↦ ?_
        have hnotR : s ∉ Rset := by simp [Rset, hs]
        have hne : s ≠ s₀ := fun h ↦ hs₀ (h ▸ hs)
        simp [extOf, hnotR, hne]
      have h3 : ∏ s ∈ Rset, (pCoin s (extOf σ s)).toReal =
          ∏ s : { s // s ∈ Rset }, (pRest s (σ s)).toReal := by
        rw [← Finset.prod_attach (s := Rset)]
        refine Finset.prod_congr rfl fun s _ ↦ by simp [extOf, s.2, pRest]
      change (pCoin s₀ (extOf σ s₀)).toReal * (∏ s ∈ D, (pCoin s (extOf σ s)).toReal) *
          (∏ s ∈ Rset, (pCoin s (extOf σ s)).toReal) = _
      rw [h1, h2, h3]
    have hprob_Ek : ((lightSamplePMF sol j).toOuterMeasure (Ek k)).toReal = cPre := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      have hsum : (∑ τ : L → Bool, if τ ∈ Ek k then (lightSamplePMF sol j τ).toReal else 0) =
          ∑ σ : { s // s ∈ Rset } → Bool, (lightSamplePMF sol j (extOf σ)).toReal := by
        rw [← Finset.sum_filter]
        symm
        refine Finset.sum_bij (fun σ _ ↦ extOf σ) ?_ ?_ ?_ ?_
        · intro σ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hext_mem σ⟩
        · intro a _ b _ hab; exact hext_inj hab
        · intro τ hτ
          obtain ⟨σ, rfl⟩ := hext_surj τ (Finset.mem_filter.mp hτ).2
          exact ⟨σ, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      trans (∑ σ : { s // s ∈ Rset } → Bool, (lightSamplePMF sol j (extOf σ)).toReal)
      · convert hsum
      simp_rw [hext_pmf, ← Finset.mul_sum]
      have hts := (Cslib.Probability.PMF.pi pRest).tsum_coe
      rw [tsum_fintype] at hts
      have h1 :
          (∑ σ : { s // s ∈ Rset } → Bool, (Cslib.Probability.PMF.pi pRest σ).toReal) = 1 := by
        rw [← ENNReal.toReal_sum (fun _ _ ↦ (Cslib.Probability.PMF.pi pRest).apply_ne_top _), hts,
          ENNReal.toReal_one]
      rw [h1, mul_one]
    have hprob_bad : ((lightSamplePMF sol j).toOuterMeasure (Ek k ∩ Egoodᶜ)).toReal ≤ cPre * ε := by
      let EbadRest : Set ({ s // s ∈ Rset } → Bool) :=
        {σ | lightBudget inst (hlGrid μ) b j + (μ / 2) * inst.budget j <
          inst.cost s₀.1 j + ∑ s : { s // s ∈ Rset }, if σ s = true then inst.cost s.1.1 j else 0}
      have hcost_ext : ∀ σ,
          ∑ s ∈ lightRawSet inst η j (extOf σ), inst.cost s j =
            inst.cost s₀.1 j +
              ∑ s : { s // s ∈ Rset }, if σ s = true then inst.cost s.1.1 j else 0 := by
        intro σ
        rw [sum_cost_lightRawSet]
        have hpart : (Finset.univ : Finset L) = insert s₀ D ∪ Rset := by
          ext s; simp only [Rset, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
          tauto
        rw [hpart, Finset.sum_union Finset.disjoint_sdiff, Finset.sum_insert hs₀]
        have h1 : (if extOf σ s₀ = true then inst.cost s₀.1 j else 0) = inst.cost s₀.1 j := by
          have hnotR : s₀ ∉ Rset := by simp [Rset]
          simp [extOf, hnotR]
        have h2 : ∑ s ∈ D, (if extOf σ s = true then inst.cost s.1 j else 0) = 0 := by
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          have hnotR : s ∉ Rset := by simp [Rset, hs]
          have hne : s ≠ s₀ := fun h ↦ hs₀ (h ▸ hs)
          simp [extOf, hnotR, hne]
        have h3 : ∑ s ∈ Rset, (if extOf σ s = true then inst.cost s.1 j else 0) =
            ∑ s : { s // s ∈ Rset }, if σ s = true then inst.cost s.1.1 j else 0 := by
          rw [← Finset.sum_attach (s := Rset)]
          refine Finset.sum_congr rfl fun s _ ↦ by simp [extOf, s.2]
        rw [h1, h2, h3, add_zero]
      have hmem_iff : ∀ σ, extOf σ ∈ Egoodᶜ ↔ σ ∈ EbadRest := fun σ ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Egood, EbadRest, not_le, hcost_ext σ]
      have hsum_eq : ((lightSamplePMF sol j).toOuterMeasure (Ek k ∩ Egoodᶜ)).toReal =
          cPre * ((Cslib.Probability.PMF.pi pRest).toOuterMeasure EbadRest).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
          Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        have hL : (∑ a : L → Bool,
              if a ∈ Ek k ∩ Egoodᶜ then (lightSamplePMF sol j a).toReal else 0) =
            ∑ a ∈ Finset.univ.filter (fun a : L → Bool ↦ a ∈ Ek k ∩ Egoodᶜ),
              (lightSamplePMF sol j a).toReal := (Finset.sum_filter _ _).symm
        have hR : (∑ σ : { s // s ∈ Rset } → Bool,
              if σ ∈ EbadRest then (Cslib.Probability.PMF.pi pRest σ).toReal else 0) =
            ∑ σ ∈ Finset.univ.filter (fun σ : { s // s ∈ Rset } → Bool ↦ σ ∈ EbadRest),
              (Cslib.Probability.PMF.pi pRest σ).toReal := (Finset.sum_filter _ _).symm
        trans (∑ a ∈ Finset.univ.filter (fun a : L → Bool ↦ a ∈ Ek k ∩ Egoodᶜ),
            (lightSamplePMF sol j a).toReal)
        · convert hL
        trans (cPre * ∑ σ ∈ Finset.univ.filter (fun σ : { s // s ∈ Rset } → Bool ↦ σ ∈ EbadRest),
            (Cslib.Probability.PMF.pi pRest σ).toReal)
        · rw [Finset.mul_sum]
          symm
          refine Finset.sum_bij (fun σ _ ↦ extOf σ) ?_ ?_ ?_ ?_
          · intro σ hσ
            have hσ' := (Finset.mem_filter.mp hσ).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hext_mem σ, (hmem_iff σ).mpr hσ'⟩
          · intro a _ b _ hab; exact hext_inj hab
          · intro τ hτ
            have hτ' := (Finset.mem_filter.mp hτ).2
            obtain ⟨σ, rfl⟩ := hext_surj τ hτ'.1
            exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_iff σ).mp hτ'.2⟩, rfl⟩
          · intro σ _; exact (hext_pmf σ).symm
        · congr 1
          convert hR.symm
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_left (light_trunc_tail_cond hμ hε0 sol j D s₀) hcPre_nn
    have hsplit_prob : ((lightSamplePMF sol j).toOuterMeasure (Ek k)).toReal =
        ((lightSamplePMF sol j).toOuterMeasure (Ek k ∩ Egood)).toReal +
          ((lightSamplePMF sol j).toOuterMeasure (Ek k ∩ Egoodᶜ)).toReal := by
      simp only [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      by_cases h1 : τ ∈ Ek k <;> by_cases h2 : τ ∈ Egood <;> simp [h1, h2]
    rw [hprob_Ek] at hsplit_prob ⊢
    linarith
  have hsub_trunc : Eraw ∩ Egood ⊆
      {τ | u ∈ familyCoverage inst.sets
        (lightTruncSet inst η (hlGrid μ) b μ j τ) inst.elems} := by
    intro τ ⟨hraw, hgood⟩
    rw [Set.mem_ofPred_eq] at hraw hgood ⊢
    unfold lightTruncSet
    rwa [ite_eq_left hgood]
  have h1 : (1 - ε) * ((lightSamplePMF sol j).toOuterMeasure Eraw).toReal ≤
      ((lightSamplePMF sol j).toOuterMeasure (Eraw ∩ Egood)).toReal := by
    have hEqInt : Eraw ∩ Egood = ⋃ k : Fin xs.length, (Ek k ∩ Egood) := by
      rw [hEraw_eq, Set.iUnion_inter]
    rw [hEqInt, hEraw_eq, hprob_disjUnion Ek hEk_disj,
      hprob_disjUnion (fun k ↦ Ek k ∩ Egood) (fun k₁ k₂ hne ↦
        (hEk_disj k₁ k₂ hne).mono Set.inter_subset_left Set.inter_subset_left),
      Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ hEk_trunc k
  exact h1.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub_trunc)

/-- **Expected coverage of decoupled heavy-light truncated rounding**:
For EVERY `sol : HeavyLightLPSol inst (hlThreshold μ ε) (hlGrid μ) b`, the expected coverage of
`hybridAssign` under `hybridOutcomePMF sol` is at least `(1 - ε) * (1 - 1/e) * sol.obj`. -/
theorem hybridOutcomePMF_expected_coverage [DecidableEq S] {inst : PMCInstance U S m} {μ ε : ℝ}
    (hμ : 0 < μ) (hε0 : 0 < ε) (hε1 : ε < 1) {b : Fin m → Fin (hlGrid μ + 1)}
    (sol : HeavyLightLPSol inst (hlThreshold μ ε) (hlGrid μ) b) :
    let η := hlThreshold μ ε
    (1 - ε) * (1 - Real.exp (-1)) * sol.obj ≤
      ∑ ω : HybridOutcome inst η (hlGrid μ) b,
        (hybridOutcomePMF sol ω).toReal *
          ((assignmentCoverage inst.sets
            (hybridAssign inst η (hlGrid μ) b μ ω) inst.elems).card : ℝ) := by
  classical
  let η := hlThreshold μ ε
  -- Step 1: Express expected coverage as sum of element coverage probabilities.
  have hexp_sum : (∑ ω : HybridOutcome inst η (hlGrid μ) b,
        (hybridOutcomePMF sol ω).toReal *
          ((assignmentCoverage inst.sets
            (hybridAssign inst η (hlGrid μ) b μ ω) inst.elems).card : ℝ)) =
      ∑ u ∈ inst.elems, ((hybridOutcomePMF sol).toOuterMeasure
        {ω | u ∈ assignmentCoverage inst.sets
          (hybridAssign inst η (hlGrid μ) b μ ω) inst.elems}).toReal := by
    have hcard : ∀ ω : HybridOutcome inst η (hlGrid μ) b,
        ((assignmentCoverage inst.sets
          (hybridAssign inst η (hlGrid μ) b μ ω) inst.elems).card : ℝ) =
        ∑ u ∈ inst.elems,
          if u ∈ assignmentCoverage inst.sets
            (hybridAssign inst η (hlGrid μ) b μ ω) inst.elems then (1 : ℝ) else 0 := by
      intro ω
      rw [← Finset.sum_filter]
      have hfilt : inst.elems.filter
          (fun u ↦ u ∈ assignmentCoverage inst.sets
            (hybridAssign inst η (hlGrid μ) b μ ω) inst.elems) =
          assignmentCoverage inst.sets (hybridAssign inst η (hlGrid μ) b μ ω) inst.elems := by
        ext u
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hu ↦ assignmentCoverage_subset _ _ _ hu
      rw [hfilt]; simp
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    rfl
  dsimp only
  rw [hexp_sum]
  unfold HeavyLightLPSol.obj
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu ↦ ?_
  -- Step 2: Factor `Pr[u ∉ cov(hybridAssign ω)]` across machines `j` and `(H_j, τ_j)`.
  let Ecov : Set (HybridOutcome inst η (hlGrid μ) b) :=
    {ω | u ∈ assignmentCoverage inst.sets (hybridAssign inst η (hlGrid μ) b μ ω) inst.elems}
  let pH : Fin m → ℝ := fun j ↦
    ((sol.z j).toOuterMeasure {H | u ∈ familyCoverage inst.sets H.1 inst.elems}).toReal
  let pLraw : Fin m → ℝ := fun j ↦
    ((lightSamplePMF sol j).toOuterMeasure
      {τ | u ∈ familyCoverage inst.sets (lightRawSet inst η j τ) inst.elems}).toReal
  let pLtrunc : Fin m → ℝ := fun j ↦
    ((lightSamplePMF sol j).toOuterMeasure
      {τ | u ∈ familyCoverage inst.sets
        (lightTruncSet inst η (hlGrid μ) b μ j τ) inst.elems}).toReal
  have hmiss_prod : ((hybridOutcomePMF sol).toOuterMeasure Ecovᶜ).toReal =
      ∏ j : Fin m, (1 - pH j) * (1 - pLtrunc j) := by
    let Am : ∀ j : Fin m, Set ({ H // H ∈ heavyBundles inst η (hlGrid μ) b j } ×
        ({ s // s ∈ lightSets inst η j } → Bool)) := fun j ↦
      {pr | u ∉ familyCoverage inst.sets pr.1.1 inst.elems ∧
        u ∉ familyCoverage inst.sets (lightTruncSet inst η (hlGrid μ) b μ j pr.2) inst.elems}
    have hcompl : Ecovᶜ = {ω : HybridOutcome inst η (hlGrid μ) b | ∀ j, ω j ∈ Am j} := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Ecov, Am, mem_assignmentCoverage, hu,
        and_true, mem_familyCoverage, not_exists, not_and]
      have hmem_hyb : ∀ (j : Fin m) (s : S),
          s ∈ hybridAssign inst η (hlGrid μ) b μ ω j ↔
            s ∈ (ω j).1.1 ∨ s ∈ lightTruncSet inst η (hlGrid μ) b μ j (ω j).2 := fun j s ↦ by
        unfold hybridAssign
        simp only [Finset.mem_union]
      constructor
      · intro h j
        refine ⟨fun s hs hus ↦ h j s ((hmem_hyb j s).mpr (Or.inl hs)) hus,
          fun s hs hus ↦ h j s ((hmem_hyb j s).mpr (Or.inr hs)) hus⟩
      · intro h j s hs hus
        rcases (hmem_hyb j s).mp hs with h1 | h2
        · exact (h j).1 s h1 hus
        · exact (h j).2 s h2 hus
    have hpi_prod : ((hybridOutcomePMF sol).toOuterMeasure Ecovᶜ).toReal =
        ∏ j : Fin m, ((machinePairPMF sol j).toOuterMeasure (Am j)).toReal := by
      rw [hcompl, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      let g : ∀ j : Fin m, ({ H // H ∈ heavyBundles inst η (hlGrid μ) b j } ×
          ({ s // s ∈ lightSets inst η j } → Bool)) → ℝ :=
        fun j pr ↦ if pr ∈ Am j then (machinePairPMF sol j pr).toReal else 0
      have hterm : ∀ ω : HybridOutcome inst η (hlGrid μ) b,
          (if ω ∈ {ω | ∀ j, ω j ∈ Am j} then (hybridOutcomePMF sol ω).toReal else 0) =
          ∏ j : Fin m, g j (ω j) := by
        intro ω
        rw [hybridOutcomePMF, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
        by_cases hω : ∀ j, ω j ∈ Am j
        · have hm : ω ∈ {ω | ∀ j, ω j ∈ Am j} := hω
          rw [ite_eq_left hm]
          exact Finset.prod_congr rfl fun j _ ↦ (ite_eq_left (hω j)).symm
        · have hn : ω ∉ {ω | ∀ j, ω j ∈ Am j} := hω
          rw [ite_eq_right hn]
          push Not at hω
          obtain ⟨j₀, hj₀⟩ := hω
          exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)).symm
      trans (∑ ω : HybridOutcome inst η (hlGrid μ) b, ∏ j : Fin m, g j (ω j))
      · refine Finset.sum_congr rfl fun ω _ ↦ ?_
        convert hterm ω
      rw [← Fintype.prod_sum]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_congr rfl fun pr _ ↦ ?_
      by_cases hpr : pr ∈ Am j <;> simp [g, hpr]
    rw [hpi_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hpair_apply : ∀ H τ, (machinePairPMF sol j (H, τ)).toReal =
        (sol.z j H).toReal * (lightSamplePMF sol j τ).toReal := by
      intro H τ
      have hval : machinePairPMF sol j (H, τ) = sol.z j H * lightSamplePMF sol j τ := by
        simp only [machinePairPMF, PMF.bind_apply, PMF.map_apply]
        rw [tsum_eq_single H]
        · congr 1
          rw [tsum_eq_single τ]
          · simp
          · intro τ' hτ'; simp [hτ'.symm]
        · intro H' hH'
          refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun τ' ↦ ?_)
          have hne : (H, τ) ≠ (H', τ') := fun h ↦ hH' (congrArg Prod.fst h).symm
          exact ite_eq_right hne
      rw [hval, ENNReal.toReal_mul]
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
    have hfact : (∑ H, ∑ τ, if (H, τ) ∈ Am j then (machinePairPMF sol j (H, τ)).toReal else 0) =
        (∑ H, if H ∈ {H | u ∈ familyCoverage inst.sets H.1 inst.elems}ᶜ then
            (sol.z j H).toReal else 0) *
        (∑ τ, if τ ∈ {τ | u ∈ familyCoverage inst.sets
            (lightTruncSet inst η (hlGrid μ) b μ j τ) inst.elems}ᶜ
            then (lightSamplePMF sol j τ).toReal else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [hpair_apply H τ]
      by_cases hH : u ∉ familyCoverage inst.sets H.1 inst.elems <;>
        by_cases hτ : u ∉ familyCoverage inst.sets
          (lightTruncSet inst η (hlGrid μ) b μ j τ) inst.elems <;>
        simp [Am, hH, hτ]
    trans ((∑ H, if H ∈ {H | u ∈ familyCoverage inst.sets H.1 inst.elems}ᶜ then
            (sol.z j H).toReal else 0) *
        (∑ τ, if τ ∈ {τ | u ∈ familyCoverage inst.sets
            (lightTruncSet inst η (hlGrid μ) b μ j τ) inst.elems}ᶜ
            then (lightSamplePMF sol j τ).toReal else 0))
    · convert hfact
    have hH_compl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (sol.z j)
      {H | u ∈ familyCoverage inst.sets H.1 inst.elems}
    have hL_compl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (lightSamplePMF sol j)
      {τ | u ∈ familyCoverage inst.sets (lightTruncSet inst η (hlGrid μ) b μ j τ) inst.elems}
    have h1 : (∑ H, if H ∈ {H | u ∈ familyCoverage inst.sets H.1 inst.elems}ᶜ then
          (sol.z j H).toReal else 0) = 1 - pH j := by
      have hconv : (∑ H, if H ∈ {H | u ∈ familyCoverage inst.sets H.1 inst.elems}ᶜ then
            (sol.z j H).toReal else 0) =
          ((sol.z j).toOuterMeasure {H | u ∈ familyCoverage inst.sets H.1 inst.elems}ᶜ).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        refine Finset.sum_congr rfl fun H _ ↦ ?_
        by_cases hH : H ∈ {H | u ∈ familyCoverage inst.sets H.1 inst.elems}ᶜ <;> simp [hH]
      rw [hconv]; dsimp only [pH]; linarith
    have h2 : (∑ τ, if τ ∈ {τ | u ∈ familyCoverage inst.sets
          (lightTruncSet inst η (hlGrid μ) b μ j τ) inst.elems}ᶜ then
          (lightSamplePMF sol j τ).toReal else 0) = 1 - pLtrunc j := by
      have hconv : (∑ τ, if τ ∈ {τ | u ∈ familyCoverage inst.sets
            (lightTruncSet inst η (hlGrid μ) b μ j τ) inst.elems}ᶜ then
            (lightSamplePMF sol j τ).toReal else 0) =
          ((lightSamplePMF sol j).toOuterMeasure
            {τ | u ∈ familyCoverage inst.sets
              (lightTruncSet inst η (hlGrid μ) b μ j τ) inst.elems}ᶜ).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        by_cases hτ : u ∈ familyCoverage inst.sets
            (lightTruncSet inst η (hlGrid μ) b μ j τ) inst.elems <;> simp [hτ]
      rw [hconv]; dsimp only [pLtrunc]; linarith
    rw [h1, h2]
  -- Step 3: Apply per-machine retention `pLtrunc j ≥ (1 - ε) * pLraw j` and product concavity.
  have hpH_mem : ∀ j, pH j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ⟨ENNReal.toReal_nonneg, Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _⟩
  have hpLraw_mem : ∀ j, pLraw j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ⟨ENNReal.toReal_nonneg, Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _⟩
  have hpLtrunc_mem : ∀ j, pLtrunc j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ⟨ENNReal.toReal_nonneg, Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _⟩
  have hmiss_le1 : ∏ j : Fin m, (1 - pH j) * (1 - pLtrunc j) ≤
      ∏ j : Fin m, (1 - (1 - ε) * pH j) * (1 - (1 - ε) * pLraw j) := by
    refine Finset.prod_le_prod₀ (fun j _ ↦
      mul_nonneg (sub_nonneg.mpr (hpH_mem j).2) (sub_nonneg.mpr (hpLtrunc_mem j).2)) fun j _ ↦ ?_
    have hH_le : 1 - pH j ≤ 1 - (1 - ε) * pH j := by nlinarith [(hpH_mem j).1]
    have hL_le : 1 - pLtrunc j ≤ 1 - (1 - ε) * pLraw j := by
      have := light_trunc_prob_ge hμ hε0 sol j hu
      dsimp only [pLtrunc, pLraw]; linarith
    exact mul_le_mul hH_le hL_le (sub_nonneg.mpr (hpLtrunc_mem j).2)
      (by nlinarith [(hpH_mem j).1, (hpH_mem j).2])
  -- Combine `2 * m` factors (`Fin m × Bool`) to apply `mul_one_sub_prod_le` with `θ = 1 - ε`.
  let a : Fin m × Bool → ℝ := fun q ↦ if q.2 then pH q.1 else pLraw q.1
  have ha_mem : ∀ q ∈ (Finset.univ : Finset (Fin m × Bool)), a q ∈ Set.Icc (0 : ℝ) 1 := fun q _ ↦ by
    dsimp only [a]; split_ifs
    · exact hpH_mem q.1
    · exact hpLraw_mem q.1
  have hprod_theta : ∏ j : Fin m, (1 - (1 - ε) * pH j) * (1 - (1 - ε) * pLraw j) =
      ∏ q : Fin m × Bool, (1 - (1 - ε) * a q) := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun j _ ↦ by rw [Fintype.prod_bool]; simp [a]
  have hprod_raw : ∏ j : Fin m, (1 - pH j) * (1 - pLraw j) =
      ∏ q : Fin m × Bool, (1 - a q) := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun j _ ↦ by rw [Fintype.prod_bool]; simp [a]
  have hconc := mul_one_sub_prod_le (Finset.univ : Finset (Fin m × Bool))
    (θ := 1 - ε) (by linarith) (by linarith) ha_mem
  rw [← hprod_theta, ← hprod_raw] at hconc
  -- Step 4: Bound `∏ j, (1 - pH j) * (1 - pLraw j) ≤ exp (- sol.y u)`.
  have hraw_exp : ∏ j : Fin m, (1 - pH j) * (1 - pLraw j) ≤ Real.exp (-sol.y u) := by
    have h1 : ∀ j : Fin m, 1 - pLraw j ≤
        Real.exp (- ∑ s ∈ (lightSets inst η j).filter (fun s ↦ u ∈ inst.sets s), sol.x s j) := by
      intro j
      let Lu : Finset { s // s ∈ lightSets inst η j } :=
        Finset.univ.filter fun s ↦ u ∈ inst.sets s.1
      have hcomplL : {τ | u ∈ familyCoverage inst.sets (lightRawSet inst η j τ) inst.elems}ᶜ =
          {τ | ∀ s ∈ Lu, τ s = false} := by
        ext τ
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, mem_familyCoverage, hu, and_true,
          mem_lightRawSet, Lu, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h s hs
          cases hval : τ s with
          | false => rfl
          | true => exact (h ⟨s.1, ⟨s.2, hval⟩, hs⟩).elim
        · rintro h ⟨s, ⟨hsL, htrue⟩, hus⟩
          have := h ⟨s, hsL⟩ hus
          rw [htrue] at this; exact Bool.noConfusion this
      have haddL := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (lightSamplePMF sol j)
        {τ | u ∈ familyCoverage inst.sets (lightRawSet inst η j τ) inst.elems}
      have hmissL : 1 - pLraw j =
          ((lightSamplePMF sol j).toOuterMeasure {τ | ∀ s ∈ Lu, τ s = false}).toReal := by
        rw [← hcomplL]; dsimp only [pLraw]; linarith
      rw [hmissL, lightSamplePMF, pi_bool_prob_forall_false]
      simp_rw [bernoulliReal_false_toReal]
      have hsumLu : ∑ s ∈ Lu, sol.x s.1 j =
          ∑ s ∈ (lightSets inst η j).filter (fun s ↦ u ∈ inst.sets s), sol.x s j := by
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_attach (s := lightSets inst η j)]
        rfl
      rw [← hsumLu, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun s _ ↦ sub_nonneg.mpr (sol.x_le_one _ _)) fun s _ ↦ ?_
      linarith [Real.add_one_le_exp (-sol.x s.1 j)]
    have hprod_exp : ∏ j : Fin m, (1 - pH j) * (1 - pLraw j) ≤
        Real.exp (- ∑ j : Fin m,
          (pH j + ∑ s ∈ (lightSets inst η j).filter (fun s ↦ u ∈ inst.sets s), sol.x s j)) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_le_prod₀
        (fun j _ ↦ mul_nonneg (sub_nonneg.mpr (hpH_mem j).2) (sub_nonneg.mpr (hpLraw_mem j).2))
        fun j _ ↦ ?_
      rw [neg_add, Real.exp_add]
      exact mul_le_mul (by linarith [Real.add_one_le_exp (-pH j)]) (h1 j)
        (sub_nonneg.mpr (hpLraw_mem j).2) (Real.exp_pos _).le
    exact hprod_exp.trans (Real.exp_le_exp.mpr (neg_le_neg (sol.cov_le u hu)))
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (hybridOutcomePMF sol) Ecov
  have hprob_cov : (1 - ε) * (1 - Real.exp (-sol.y u)) ≤
      ((hybridOutcomePMF sol).toOuterMeasure Ecov).toReal := by
    have hstep1 : (1 - ε) * (1 - ∏ j : Fin m, (1 - pH j) * (1 - pLraw j)) ≤
        ((hybridOutcomePMF sol).toOuterMeasure Ecov).toReal := by
      linarith
    have hstep2 : (1 - ε) * (1 - Real.exp (-sol.y u)) ≤
        (1 - ε) * (1 - ∏ j : Fin m, (1 - pH j) * (1 - pLraw j)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    exact hstep2.trans hstep1
  have hstep3 := mul_le_mul_of_nonneg_left
    (one_sub_exp_neg_one_mul_le (sol.y_nonneg u) (sol.y_le_one u)) (show 0 ≤ 1 - ε by linarith)
  linarith

end HeavyLightHybrid

/-! ## Proposition 4.2 (`prop:pmc-approx`, `main.tex:256-258`) -/

section Proposition42

variable {U S : Type*} [DecidableEq U] {m : ℕ}

/-- **Proposition 4.2(b) (`prop:pmc-approx`, `main.tex:256-258`)**:
For every `PMCInstance`, every `ε ∈ (0, 1)`, and every `μ > 0`, the decoupled heavy-light hybrid
LP and truncated rounding algorithm produces an assignment `F` satisfying
`IsFeasiblePMC inst (1 + μ) F` and `|cov(F)| ≥ (1 - ε) * (1 - 1/e) * pmcOpt inst`. -/
theorem proposition_pmc_approx_fpt (inst : PMCInstance U S m) {ε μ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hμ : 0 < μ) :
    ∃ F : Assignment S m, IsFeasiblePMC inst (1 + μ) F ∧
      (1 - ε) * (1 - Real.exp (-1)) * (pmcOpt inst : ℝ) ≤
        ((assignmentCoverage inst.sets F inst.elems).card : ℝ) := by
  classical
  let η := hlThreshold μ ε
  obtain ⟨b, sol, hopt_le⟩ := exists_opt_heavyLightLP inst (η := η) (hlGrid_pos μ)
  have hexp := hybridOutcomePMF_expected_coverage hμ hε0 hε1 sol
  have htarget : (1 - ε) * (1 - Real.exp (-1)) * (pmcOpt inst : ℝ) ≤
      ∑ ω : HybridOutcome inst η (hlGrid μ) b,
        (hybridOutcomePMF sol ω).toReal *
          ((assignmentCoverage inst.sets
            (hybridAssign inst η (hlGrid μ) b μ ω) inst.elems).card : ℝ) := by
    have hcoeff : 0 ≤ (1 - ε) * (1 - Real.exp (-1)) := by
      have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      exact mul_nonneg (by linarith) (by linarith)
    exact (mul_le_mul_of_nonneg_left hopt_le hcoeff).trans hexp
  by_contra hnone
  push Not at hnone
  have hlt_all : ∀ ω : HybridOutcome inst η (hlGrid μ) b,
      ((assignmentCoverage inst.sets
        (hybridAssign inst η (hlGrid μ) b μ ω) inst.elems).card : ℝ) <
        (1 - ε) * (1 - Real.exp (-1)) * (pmcOpt inst : ℝ) := fun ω ↦
    hnone (hybridAssign inst η (hlGrid μ) b μ ω) (hybridAssign_feasible inst hμ b ω)
  have hts := (hybridOutcomePMF sol).tsum_coe
  rw [tsum_fintype] at hts
  have hsum_prob :
      ∑ ω : HybridOutcome inst η (hlGrid μ) b, (hybridOutcomePMF sol ω).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun _ _ ↦ (hybridOutcomePMF sol).apply_ne_top _), hts,
      ENNReal.toReal_one]
  obtain ⟨ω₀, hω₀_supp⟩ := (hybridOutcomePMF sol).support_nonempty
  have hω₀_pos : 0 < (hybridOutcomePMF sol ω₀).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hω₀_supp)
      ((hybridOutcomePMF sol).apply_ne_top ω₀)
  have hstrict : (∑ ω : HybridOutcome inst η (hlGrid μ) b,
        (hybridOutcomePMF sol ω).toReal *
          ((assignmentCoverage inst.sets
            (hybridAssign inst η (hlGrid μ) b μ ω) inst.elems).card : ℝ)) <
      ∑ ω : HybridOutcome inst η (hlGrid μ) b,
        (hybridOutcomePMF sol ω).toReal * ((1 - ε) * (1 - Real.exp (-1)) * (pmcOpt inst : ℝ)) :=
    Finset.sum_lt_sum
      (fun ω _ ↦ mul_le_mul_of_nonneg_left (hlt_all ω).le ENNReal.toReal_nonneg)
      ⟨ω₀, Finset.mem_univ ω₀, mul_lt_mul_of_pos_left (hlt_all ω₀) hω₀_pos⟩
  rw [← Finset.sum_mul, hsum_prob, one_mul] at hstrict
  linarith

/-- Polynomial-time budget slack factor `O(log m / log log m)` for Proposition 4.2(a):
equals `1 + 4 * log m / log (log m)` for `m ≥ 3` and `2` for `m ≤ 2`. -/
noncomputable def pmcPolySlack (m : ℕ) : ℝ :=
  if m ≤ 2 then 2 else 1 + 4 * Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))

theorem two_le_pmcPolySlack (m : ℕ) : 2 ≤ pmcPolySlack m := by
  unfold pmcPolySlack
  split_ifs with hm
  · exact le_rfl
  · have hm3 : 3 ≤ m := by omega
    have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    set x := Real.log (m : ℝ)
    have hx_gt1 : 1 < x := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))
    have hu_pos : 0 < Real.log x := Real.log_pos hx_gt1
    have hu_lt : Real.log x < x :=
      lt_of_le_of_lt (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
    have hdiv_gt : 1 < x / Real.log x := (one_lt_div hu_pos).mpr hu_lt
    rw [mul_div_assoc]
    linarith

theorem pmcPolySlack_pos (m : ℕ) : 0 < pmcPolySlack m :=
  lt_of_lt_of_le (by norm_num) (two_le_pmcPolySlack m)

theorem pmcPolySlack_of_ge_three {m : ℕ} (hm : 3 ≤ m) :
    pmcPolySlack m = 1 + 4 * Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)) := by
  unfold pmcPolySlack
  exact ite_eq_right (by omega)

/-- **Proposition 4.2(a) (`prop:pmc-approx`, `main.tex:256-258`)**:
For every `PMCInstance` and every `ε ∈ (0, 1)`, there exists an assignment `F` satisfying
`IsFeasiblePMC inst (pmcPolySlack m) F` and
`|cov(F)| ≥ (1 - ε) * (1 - 1/e) * pmcOpt inst`.

For `m ≥ 3` with `1 / m < 1 - exp(-(ε^2 * (1 - 1/e) / 2))` and `pmcOpt inst > 0`, `F` is extracted
from the support of Section 5.2's independent LP rounding (`pmc_independent_rounding_poly`); for
small `m`, `F` is produced by `proposition_pmc_approx_fpt` at `μ = 1`. -/
theorem proposition_pmc_approx_poly (inst : PMCInstance U S m) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ F : Assignment S m, IsFeasiblePMC inst (pmcPolySlack m) F ∧
      (1 - ε) * (1 - Real.exp (-1)) * (pmcOpt inst : ℝ) ≤
        ((assignmentCoverage inst.sets F inst.elems).card : ℝ) := by
  by_cases hcase : 3 ≤ m ∧ 0 < pmcOpt inst ∧
      1 / (m : ℝ) < 1 - Real.exp (-(ε ^ 2 * (1 - Real.exp (-1)) / 2))
  · rcases hcase with ⟨hm3, hopt_pos, hm_large⟩
    obtain ⟨sol, hprep, -, hopt_le⟩ := exists_opt_pmcLP inst
    have hpos := pmc_independent_rounding_poly hm3 hprep hopt_le hopt_pos hε0 hε1 hm_large
    obtain ⟨ω, hω_mem, -⟩ := (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp hpos
    have hslack : pmcPolySlack m = 1 + 4 * Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)) := by
      unfold pmcPolySlack
      exact ite_eq_right (by omega)
    rw [hslack]
    exact ⟨roundedAssign inst ω, hω_mem.1, hω_mem.2⟩
  · obtain ⟨F, hF_feas, hF_cov⟩ := proposition_pmc_approx_fpt inst hε0 hε1 one_pos
    refine ⟨F, ?_, hF_cov⟩
    rw [isFeasiblePMC_iff] at hF_feas ⊢
    refine ⟨hF_feas.1, fun j ↦ (hF_feas.2 j).trans ?_⟩
    have h2 : (1 + 1 : ℝ) ≤ pmcPolySlack m := by linarith [two_le_pmcPolySlack m]
    exact mul_le_mul_of_nonneg_right h2 (inst.budget_pos j).le

end Proposition42

end Papers.arxiv_2604_11388
