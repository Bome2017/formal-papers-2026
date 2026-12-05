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

public import Papers.arxiv_2604_11388.Chernoff
public import Papers.arxiv_2604_11388.Defs
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: Parallel Maximum Coverage LP Relaxation and Independent Rounding

Formalizes Section 5.1–5.2 (`main.tex:303-388`) of Michał Szyfelbein, *Min-Sum Set Cover on
Parallel Machines* (`arXiv:2604.11388`), including:

* Existence of an optimal preprocessed LP relaxation solution (`exists_opt_pmcLP`).
* Independent LP rounding distribution `pmcRoundPMF` built on `Cslib.Probability.PMF.pi`.
* **Lemma 5.1** (`lemma_pmc_budget_log`, `main.tex:332-344`): per-machine and union-bound budget
  concentration for `δ = 4 * log m / log (log m)` for every `m ≥ 3` (under lossless ILP
  preprocessing `c(s, j) > B_j → x_{s, j} = 0`).
* **Lemma 5.2** (`lemma_pmc_budget_mu`, `main.tex:345-350`): per-machine and `R`-round repetition
  budget bound for `δ = μ > 0`.
* **Lemma 5.3** (`lemma_pmc_fpt_rounds`, `main.tex:351-356`): `e^{g(μ) m} log m` upper bound on the
  repetition count.
* **Lemma 5.4** (`lemma_pmc_expected_coverage`, `main.tex:357-370`):
  `𝔼[|cov(C)|] ≥ (1 - 1/e) * sol.obj`.
* **Lemma 5.5** (`lemma_pmc_coverage_concentration`, `main.tex:371-387`): lower-tail coverage
  concentration proved rigorously via `(1, 0)`-self-bounding concentration
  (`IsSelfBounding.pi_le_one_sub_mul`), without assuming independence of element coverage
  indicators.
* `pmc_independent_rounding_poly`: single-round joint budget + coverage success of Section 5.2's
  independent rounding when `1 / m < 1 - exp(-(ε^2 / 2)(1 - e⁻¹))`.
-/

public section

namespace Papers.arxiv_2604_11388

open Finset

/-! ## Section 5.1: LP Relaxation and Existence of an Optimal Preprocessed Solution -/

section LPRelaxation

variable {U S : Type*} [DecidableEq U] {m : ℕ}

/-- Every exact (`β = 1`) feasible `PMC` assignment embeds into a preprocessed `PMCLPSol` with
LP objective equal to its coverage cardinality. -/
noncomputable def pmcLP_of_feasible (inst : PMCInstance U S m) {F : Assignment S m}
    (hF : IsFeasiblePMC inst 1 F) [DecidableEq S] : PMCLPSol inst where
  x s j := if s ∈ F j then 1 else 0
  y u := if u ∈ assignmentCoverage inst.sets F inst.elems then 1 else 0
  x_nonneg s j := by split_ifs <;> norm_num
  x_le_one s j := by split_ifs <;> norm_num
  x_zero_outside s hs j := by
    have hnot : s ∉ F j := fun hmem ↦ hs ((isFeasiblePMC_iff.mp hF).1 j hmem)
    simp [hnot]
  y_nonneg u := by split_ifs <;> norm_num
  y_le_one u := by split_ifs <;> norm_num
  cov_le u _ := by
    split_ifs with hu
    · rw [mem_assignmentCoverage] at hu
      obtain ⟨⟨j₀, s₀, hs₀, hus₀⟩, -⟩ := hu
      have hs₀_fam : s₀ ∈ inst.family := (isFeasiblePMC_iff.mp hF).1 j₀ hs₀
      have hs₀_filt : s₀ ∈ inst.family.filter (fun s ↦ u ∈ inst.sets s) :=
        Finset.mem_filter.mpr ⟨hs₀_fam, hus₀⟩
      have hterm : (1 : ℝ) ≤ ∑ j : Fin m, (if s₀ ∈ F j then (1 : ℝ) else 0) := by
        calc (1 : ℝ) = (if s₀ ∈ F j₀ then (1 : ℝ) else 0) := by simp [hs₀]
          _ ≤ ∑ j : Fin m, (if s₀ ∈ F j then (1 : ℝ) else 0) :=
              Finset.single_le_sum (f := fun j : Fin m ↦ if s₀ ∈ F j then (1 : ℝ) else 0)
                (fun j _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ j₀)
      have houter : (∑ j : Fin m, (if s₀ ∈ F j then (1 : ℝ) else 0)) ≤
          ∑ s ∈ inst.family.filter (fun s ↦ u ∈ inst.sets s),
            ∑ j : Fin m, (if s ∈ F j then (1 : ℝ) else 0) :=
        Finset.single_le_sum
          (f := fun s : S ↦ ∑ j : Fin m, (if s ∈ F j then (1 : ℝ) else 0))
          (fun s _ ↦ Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num) hs₀_filt
      exact hterm.trans houter
    · exact Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num
  budget_le j := by
    have hsub : F j ⊆ inst.family := (isFeasiblePMC_iff.mp hF).1 j
    have hbud := (isFeasiblePMC_iff.mp hF).2 j
    rw [one_mul, machineCost_eq_sum] at hbud
    have hsum : ∑ s ∈ inst.family, inst.cost s j * (if s ∈ F j then (1 : ℝ) else 0) =
        ∑ s ∈ F j, inst.cost s j := by
      have hrew : ∀ s ∈ inst.family,
          inst.cost s j * (if s ∈ F j then (1 : ℝ) else 0) =
            if s ∈ F j then inst.cost s j else 0 := fun s _ ↦ by split_ifs <;> ring
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
      have hfilt : inst.family.filter (fun s ↦ s ∈ F j) = F j := by
        ext s
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hs ↦ hsub hs
      rw [hfilt]
    rw [hsum]
    exact hbud

theorem pmcLP_of_feasible_isPreprocessed [DecidableEq S] (inst : PMCInstance U S m)
    {F : Assignment S m} (hF : IsFeasiblePMC inst 1 F) :
    (pmcLP_of_feasible inst hF).IsPreprocessed := by
  rw [isPreprocessed_iff]
  intro s _ j hgt
  change (if s ∈ F j then (1 : ℝ) else 0) = 0
  have hnot : s ∉ F j := by
    intro hmem
    have hsub := (isFeasiblePMC_iff.mp hF).1 j
    have hbud := (isFeasiblePMC_iff.mp hF).2 j
    rw [one_mul, machineCost_eq_sum] at hbud
    have hle : inst.cost s j ≤ ∑ s' ∈ F j, inst.cost s' j :=
      Finset.single_le_sum (fun s' hs' ↦ inst.cost_nonneg s' (hsub hs') j) hmem
    linarith
  simp [hnot]

theorem pmcLP_of_feasible_obj [DecidableEq S] (inst : PMCInstance U S m)
    {F : Assignment S m} (hF : IsFeasiblePMC inst 1 F) :
    (pmcLP_of_feasible inst hF).obj = ((assignmentCoverage inst.sets F inst.elems).card : ℝ) := by
  rw [lpObj_eq_sum]
  change ∑ u ∈ inst.elems,
    (if u ∈ assignmentCoverage inst.sets F inst.elems then (1 : ℝ) else 0) = _
  rw [← Finset.sum_filter]
  have hfilt : inst.elems.filter (fun u ↦ u ∈ assignmentCoverage inst.sets F inst.elems) =
      assignmentCoverage inst.sets F inst.elems := by
    ext u
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hu ↦ assignmentCoverage_subset inst.sets F inst.elems hu
  rw [hfilt]
  simp

omit [DecidableEq U] in
/-- Relates a filtered sum over `inst.family` to an `if`-sum over `{s // s ∈ inst.family}`. -/
private theorem sum_filter_family_eq_subtype {inst : PMCInstance U S m} (p : S → Prop)
    [DecidablePred p] (f : S → ℝ) :
    (∑ s ∈ inst.family.filter p, f s) =
      ∑ s : { s // s ∈ inst.family }, if p s.1 then f s.1 else 0 := by
  rw [Finset.sum_filter, ← Finset.sum_attach (s := inst.family)]
  rfl

/-- Existence of an optimal preprocessed LP relaxation solution for any `PMCInstance`, attaining
objective at least `pmcOpt inst`. -/
theorem exists_opt_pmcLP (inst : PMCInstance U S m) :
    ∃ sol : PMCLPSol inst, sol.IsPreprocessed ∧
      (∀ sol' : PMCLPSol inst, sol'.IsPreprocessed → sol'.obj ≤ sol.obj) ∧
      (pmcOpt inst : ℝ) ≤ sol.obj := by
  classical
  let Fam := { s // s ∈ inst.family }
  let El := { u // u ∈ inst.elems }
  let V := (Fam × Fin m → ℝ) × (El → ℝ)
  let box : Set V :=
    (Set.univ.pi fun _ : Fam × Fin m ↦ Set.Icc (0 : ℝ) 1) ×ˢ
      (Set.univ.pi fun _ : El ↦ Set.Icc (0 : ℝ) 1)
  have hbox_compact : IsCompact box :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  let covSet : Set V :=
    ⋂ u : El, { p : V | p.2 u ≤
      ∑ s : Fam, if u.1 ∈ inst.sets s.1 then ∑ j : Fin m, p.1 (s, j) else 0 }
  let budSet : Set V :=
    ⋂ j : Fin m, { p : V | ∑ s : Fam, inst.cost s.1 j * p.1 (s, j) ≤ inst.budget j }
  let prepSet : Set V :=
    ⋂ q : Fam × Fin m,
      { p : V | inst.budget q.2 < inst.cost q.1.1 q.2 → p.1 q = 0 }
  let feas : Set V := box ∩ covSet ∩ budSet ∩ prepSet
  have hcov_closed : IsClosed covSet := by
    refine isClosed_iInter fun u ↦ isClosed_le ?_ ?_
    · exact (continuous_apply u).comp continuous_snd
    · refine continuous_finsetSum _ fun s _ ↦ ?_
      split_ifs
      · exact continuous_finsetSum _ fun j _ ↦ (continuous_apply (s, j)).comp continuous_fst
      · exact continuous_const
  have hbud_closed : IsClosed budSet := by
    refine isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const
    exact continuous_finsetSum _ fun s _ ↦
      continuous_const.mul ((continuous_apply (s, j)).comp continuous_fst)
  have hprep_closed : IsClosed prepSet := by
    refine isClosed_iInter fun q ↦ ?_
    by_cases hgt : inst.budget q.2 < inst.cost q.1.1 q.2
    · have : { p : V | inst.budget q.2 < inst.cost q.1.1 q.2 → p.1 q = 0 } =
          { p : V | p.1 q = 0 } := by ext p; simp [hgt]
      rw [this]
      exact isClosed_eq ((continuous_apply q).comp continuous_fst) continuous_const
    · have : { p : V | inst.budget q.2 < inst.cost q.1.1 q.2 → p.1 q = 0 } = Set.univ := by
        ext p; simp [hgt]
      rw [this]
      exact isClosed_univ
  have hfeas_compact : IsCompact feas :=
    hbox_compact.of_isClosed_subset
      (((hbox_compact.isClosed.inter hcov_closed).inter hbud_closed).inter hprep_closed)
      (fun p hp ↦ hp.1.1.1)
  have hzero_mem : ((fun _ ↦ (0 : ℝ)), (fun _ ↦ (0 : ℝ))) ∈ feas := by
    refine ⟨⟨⟨⟨fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩, ?_⟩, ?_⟩, ?_⟩
    · refine Set.mem_iInter.mpr fun u ↦ ?_
      change (0 : ℝ) ≤ _
      exact Finset.sum_nonneg fun s _ ↦ by split_ifs <;> simp
    · refine Set.mem_iInter.mpr fun j ↦ ?_
      change ∑ s : Fam, inst.cost s.1 j * 0 ≤ inst.budget j
      simp [(inst.budget_pos j).le]
    · refine Set.mem_iInter.mpr fun q _ ↦ rfl
  let objFn : V → ℝ := fun p ↦ ∑ u : El, p.2 u
  have hobj_cont : Continuous objFn :=
    continuous_finsetSum _ fun u _ ↦ (continuous_apply u).comp continuous_snd
  obtain ⟨p, hp_feas, hp_max⟩ := hfeas_compact.exists_isMaxOn ⟨_, hzero_mem⟩ hobj_cont.continuousOn
  have hp_box := hp_feas.1.1.1
  have hp_cov := hp_feas.1.1.2
  have hp_bud := hp_feas.1.2
  have hp_prep := hp_feas.2
  let sol : PMCLPSol inst :=
    { x := fun s j ↦ if hs : s ∈ inst.family then p.1 (⟨s, hs⟩, j) else 0
      y := fun u ↦ if hu : u ∈ inst.elems then p.2 ⟨u, hu⟩ else 0
      x_nonneg := fun s j ↦ by
        split_ifs with hs
        · exact (hp_box.1 (⟨s, hs⟩, j) (Set.mem_univ _)).1
        · exact le_rfl
      x_le_one := fun s j ↦ by
        split_ifs with hs
        · exact (hp_box.1 (⟨s, hs⟩, j) (Set.mem_univ _)).2
        · exact zero_le_one
      x_zero_outside := fun s hs j ↦ by simp [hs]
      y_nonneg := fun u ↦ by
        split_ifs with hu
        · exact (hp_box.2 ⟨u, hu⟩ (Set.mem_univ _)).1
        · exact le_rfl
      y_le_one := fun u ↦ by
        split_ifs with hu
        · exact (hp_box.2 ⟨u, hu⟩ (Set.mem_univ _)).2
        · exact zero_le_one
      cov_le := fun u hu ↦ by
        simp only [dite_eq_left hu]
        rw [sum_filter_family_eq_subtype (inst := inst)]
        have hc := Set.mem_iInter.mp hp_cov ⟨u, hu⟩
        refine hc.trans_eq (Finset.sum_congr rfl fun s _ ↦ ?_)
        by_cases hu' : u ∈ inst.sets s.1
        · simp [hu', s.2]
        · simp [hu']
      budget_le := fun j ↦ by
        have hb := Set.mem_iInter.mp hp_bud j
        refine le_trans ?_ hb
        rw [← Finset.sum_attach (s := inst.family)]
        refine le_of_eq (Finset.sum_congr rfl fun s _ ↦ ?_)
        simp [s.2] }
  have hsol_prep : sol.IsPreprocessed := by
    rw [isPreprocessed_iff]
    intro s hs j hgt
    have hpq := Set.mem_iInter.mp hp_prep (⟨s, hs⟩, j) hgt
    change (if hs' : s ∈ inst.family then p.1 (⟨s, hs'⟩, j) else 0) = 0
    simp [hs, hpq]
  have hsol_obj : sol.obj = objFn p := by
    rw [lpObj_eq_sum, ← Finset.sum_attach (s := inst.elems)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    change (if hu : u.1 ∈ inst.elems then p.2 ⟨u.1, hu⟩ else 0) = p.2 u
    simp [u.2]
  have hmax : ∀ sol' : PMCLPSol inst, sol'.IsPreprocessed → sol'.obj ≤ sol.obj := by
    intro sol' hprep'
    let p' : V := (fun q ↦ sol'.x q.1.1 q.2, fun u ↦ sol'.y u.1)
    have hp'_mem : p' ∈ feas := by
      refine ⟨⟨⟨⟨fun q _ ↦ ⟨sol'.x_nonneg _ _, sol'.x_le_one _ _⟩,
          fun u _ ↦ ⟨sol'.y_nonneg _, sol'.y_le_one _⟩⟩, ?_⟩, ?_⟩, ?_⟩
      · refine Set.mem_iInter.mpr fun u ↦ ?_
        have hc := sol'.cov_le u.1 u.2
        rw [sum_filter_family_eq_subtype (inst := inst)] at hc
        exact hc
      · refine Set.mem_iInter.mpr fun j ↦ ?_
        have hb := sol'.budget_le j
        refine le_trans (le_of_eq ?_) hb
        rw [← Finset.sum_attach (s := inst.family)]; rfl
      · refine Set.mem_iInter.mpr fun q hgt ↦
          isPreprocessed_iff.mp hprep' q.1.1 q.1.2 q.2 hgt
    have hobj' : sol'.obj = objFn p' := by
      rw [lpObj_eq_sum, ← Finset.sum_attach (s := inst.elems)]; rfl
    rw [hobj', hsol_obj]
    exact hp_max hp'_mem
  refine ⟨sol, hsol_prep, hmax, ?_⟩
  obtain ⟨F, hF, hFcard⟩ := exists_pmcOpt_assignment inst
  rw [← hFcard, ← pmcLP_of_feasible_obj inst hF]
  exact hmax _ (pmcLP_of_feasible_isPreprocessed inst hF)

end LPRelaxation

/-! ## Section 5.2: Independent LP Rounding Distribution and Support Helpers -/

section RoundingSetup

variable {U S : Type*} {m : ℕ}

/-- Slot index `(s, j)` consisting of a set in `inst.family` and a machine `j : Fin m`. -/
abbrev PMCSlot (inst : PMCInstance U S m) := { s // s ∈ inst.family } × Fin m

/-- Bernoulli distribution on `Bool` with success probability `p ∈ [0, 1]`. -/
noncomputable def bernoulliReal (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : PMF Bool :=
  ⟨fun b ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p), by
    have hsum : (∑ b : Bool, if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) = 1 := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1)]
      simp
    rw [← hsum]
    exact hasSum_fintype _⟩

theorem bernoulliReal_true_toReal {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (bernoulliReal p h0 h1 true).toReal = p := by
  change (ENNReal.ofReal p).toReal = p
  exact ENNReal.toReal_ofReal h0

theorem bernoulliReal_false_toReal {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (bernoulliReal p h0 h1 false).toReal = 1 - p := by
  change (ENNReal.ofReal (1 - p)).toReal = 1 - p
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr h1)

theorem mem_support_bernoulliReal_true_iff {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    true ∈ (bernoulliReal p h0 h1).support ↔ p ≠ 0 := by
  rw [PMF.mem_support_iff]
  change ENNReal.ofReal p ≠ 0 ↔ p ≠ 0
  rw [ne_eq, ENNReal.ofReal_eq_zero]
  constructor
  · intro h h0'; exact h (by linarith)
  · intro h hle; exact h (le_antisymm hle h0)

/-- Sets assigned to a single machine from a boolean indicator vector `τ`. -/
def machineRoundedSet (inst : PMCInstance U S m)
    (τ : { s // s ∈ inst.family } → Bool) : Finset S :=
  (inst.family.attach.filter fun s ↦ τ s = true).map ⟨Subtype.val, Subtype.val_injective⟩

/-- Full parallel assignment extracted from a boolean sample `ω : PMCSlot inst → Bool`. -/
def roundedAssign (inst : PMCInstance U S m) (ω : PMCSlot inst → Bool) : Assignment S m :=
  fun j ↦ machineRoundedSet inst fun s ↦ ω (s, j)

theorem mem_machineRoundedSet {inst : PMCInstance U S m}
    {τ : { s // s ∈ inst.family } → Bool} {s : S} :
    s ∈ machineRoundedSet inst τ ↔ ∃ hs : s ∈ inst.family, τ ⟨s, hs⟩ = true := by
  simp [machineRoundedSet]

theorem machineRoundedSet_subset (inst : PMCInstance U S m)
    (τ : { s // s ∈ inst.family } → Bool) :
    machineRoundedSet inst τ ⊆ inst.family := by
  intro s hs
  exact (mem_machineRoundedSet.mp hs).1

theorem mem_roundedAssign {inst : PMCInstance U S m} {ω : PMCSlot inst → Bool}
    {j : Fin m} {s : S} :
    s ∈ roundedAssign inst ω j ↔ ∃ hs : s ∈ inst.family, ω (⟨s, hs⟩, j) = true :=
  mem_machineRoundedSet

theorem roundedAssign_subset (inst : PMCInstance U S m) (ω : PMCSlot inst → Bool) (j : Fin m) :
    roundedAssign inst ω j ⊆ inst.family :=
  machineRoundedSet_subset inst _

theorem sum_cost_machineRoundedSet (inst : PMCInstance U S m)
    (τ : { s // s ∈ inst.family } → Bool) (j : Fin m) :
    ∑ s ∈ machineRoundedSet inst τ, inst.cost s j =
      ∑ s : { s // s ∈ inst.family }, if τ s = true then inst.cost s.1 j else 0 := by
  unfold machineRoundedSet
  rw [Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Finset.sum_filter]
  rfl

theorem machineCost_roundedAssign (inst : PMCInstance U S m)
    (ω : PMCSlot inst → Bool) (j : Fin m) :
    machineCost inst.cost (roundedAssign inst ω) j =
      ∑ s : { s // s ∈ inst.family }, if ω (s, j) = true then inst.cost s.1 j else 0 := by
  rw [machineCost_eq_sum]
  exact sum_cost_machineRoundedSet inst _ j

/-- Support-aware monotonicity of `toOuterMeasure` probabilities on finite types. -/
theorem toOuterMeasure_toReal_mono_support {α : Type*} [Finite α] (p : PMF α)
    {E₁ E₂ : Set α} (h : ∀ a ∈ p.support, a ∈ E₁ → a ∈ E₂) :
    (p.toOuterMeasure E₁).toReal ≤ (p.toOuterMeasure E₂).toReal := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases ha : a ∈ E₁
  · by_cases hsupp : a ∈ p.support
    · simp [ha, h a hsupp ha]
    · have hzero : p a = 0 := by simpa [PMF.mem_support_iff] using hsupp
      simp [ha, hzero]
  · simp only [ha, ↓reduceIte]
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl

/-- Finite union bound for `PMF.toOuterMeasure`. -/
theorem toOuterMeasure_toReal_iUnion_le {α ι : Type*} [Finite α] [Fintype ι] (p : PMF α)
    (E : ι → Set α) :
    (p.toOuterMeasure (⋃ i, E i)).toReal ≤ ∑ i, (p.toOuterMeasure (E i)).toReal := by
  classical
  have : Fintype α := Fintype.ofFinite α
  simp only [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases ha : a ∈ ⋃ i, E i
  · rw [ite_eq_left ha]
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp ha
    calc (p a).toReal = (if a ∈ E i₀ then (p a).toReal else 0) := by simp [hi₀]
      _ ≤ ∑ i, (if a ∈ E i then (p a).toReal else 0) :=
          Finset.single_le_sum (f := fun i ↦ if a ∈ E i then (p a).toReal else 0)
            (fun i _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
            (Finset.mem_univ i₀)
  · rw [ite_eq_right ha]
    exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Under a finite product of `PMF Bool`, the probability that every coordinate in `A` is `false`
equals `∏ i ∈ A, (p i false).toReal`. -/
theorem pi_bool_prob_forall_false {ι : Type*} [Fintype ι]
    (p : ι → PMF Bool) (A : Finset ι) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure {ω | ∀ i ∈ A, ω i = false}).toReal =
      ∏ i ∈ A, (p i false).toReal := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hsum_eq : (∑ ω : ι → Bool,
        if ω ∈ {ω | ∀ i ∈ A, ω i = false} then (Cslib.Probability.PMF.pi p ω).toReal else 0) =
      ∑ ω : ι → Bool,
        ∏ i : ι, (if i ∈ A then (if ω i = false then (p i false).toReal else 0)
          else (p i (ω i)).toReal) := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    by_cases hω : ∀ i ∈ A, ω i = false
    · have hmem : ω ∈ {ω | ∀ i ∈ A, ω i = false} := hω
      rw [ite_eq_left hmem]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ A
      · simp [hi, hω i hi]
      · simp [hi]
    · have hnot : ω ∉ {ω | ∀ i ∈ A, ω i = false} := hω
      rw [ite_eq_right hnot]
      push Not at hω
      obtain ⟨i₀, hi₀A, hi₀⟩ := hω
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀A, hi₀])).symm
  let f : ι → Bool → ℝ := fun i b ↦
    if i ∈ A then (if b = false then (p i false).toReal else 0) else (p i b).toReal
  trans (∑ ω : ι → Bool, ∏ i : ι, f i (ω i))
  · convert hsum_eq
  rw [← Fintype.prod_sum]
  have hcol : ∀ i : ι, (∑ b : Bool, f i b) = if i ∈ A then (p i false).toReal else 1 := by
    intro i
    dsimp only [f]
    by_cases hi : i ∈ A
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      have htsum := (p i).tsum_coe
      rw [tsum_fintype] at htsum
      have h1 : (∑ b : Bool, (p i b).toReal) = (∑ b : Bool, p i b).toReal :=
        (ENNReal.toReal_sum fun b _ ↦ (p i).apply_ne_top b).symm
      rw [h1, htsum, ENNReal.toReal_one]
  simp_rw [hcol]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext i; simp

end RoundingSetup

section RoundingPMF

variable {U S : Type*} [DecidableEq U] {m : ℕ}

/-- Per-machine independent Bernoulli rounding distribution for machine `j`. -/
noncomputable def pmcMachinePMF {inst : PMCInstance U S m} (sol : PMCLPSol inst) (j : Fin m) :
    PMF ({ s // s ∈ inst.family } → Bool) :=
  Cslib.Probability.PMF.pi fun s ↦
    bernoulliReal (sol.x s.1 j) (sol.x_nonneg s.1 j) (sol.x_le_one s.1 j)

/-- Joint independent LP rounding distribution over all slots `(s, j) ∈ inst.family × Fin m`. -/
noncomputable def pmcRoundPMF {inst : PMCInstance U S m} (sol : PMCLPSol inst) :
    PMF (PMCSlot inst → Bool) :=
  Cslib.Probability.PMF.pi fun q ↦
    bernoulliReal (sol.x q.1.1 q.2) (sol.x_nonneg q.1.1 q.2) (sol.x_le_one q.1.1 q.2)

theorem pmcRoundPMF_apply_toReal {inst : PMCInstance U S m} (sol : PMCLPSol inst)
    (ω : PMCSlot inst → Bool) :
    (pmcRoundPMF sol ω).toReal =
      ∏ q : PMCSlot inst,
        (bernoulliReal (sol.x q.1.1 q.2) (sol.x_nonneg q.1.1 q.2) (sol.x_le_one q.1.1 q.2)
          (ω q)).toReal := by
  rw [pmcRoundPMF, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]

theorem mem_support_pmcRoundPMF_iff {inst : PMCInstance U S m} {sol : PMCLPSol inst}
    {ω : PMCSlot inst → Bool} :
    ω ∈ (pmcRoundPMF sol).support ↔
      ∀ q : PMCSlot inst,
        ω q ∈ (bernoulliReal (sol.x q.1.1 q.2) (sol.x_nonneg q.1.1 q.2)
          (sol.x_le_one q.1.1 q.2)).support := by
  rw [pmcRoundPMF, Cslib.Probability.PMF.mem_support_pi_iff]

/-- Equiv re-indexing `(PMCSlot inst → Bool)` as per-machine tuples
`Fin m → ({ s // s ∈ inst.family } → Bool)`. -/
private def slotCurryEquiv (inst : PMCInstance U S m) :
    (PMCSlot inst → Bool) ≃ (Fin m → ({ s // s ∈ inst.family } → Bool)) where
  toFun ω j s := ω (s, j)
  invFun τ q := τ q.2 q.1
  left_inv _ := rfl
  right_inv _ := rfl

private theorem pmcRoundPMF_eq_pi_machines {inst : PMCInstance U S m} (sol : PMCLPSol inst)
    (ω : PMCSlot inst → Bool) :
    pmcRoundPMF sol ω = Cslib.Probability.PMF.pi (pmcMachinePMF sol) (slotCurryEquiv inst ω) := by
  simp only [pmcRoundPMF, pmcMachinePMF, Cslib.Probability.PMF.pi_apply, slotCurryEquiv,
    Equiv.coe_fn_mk]
  rw [Fintype.prod_prod_type, Finset.prod_comm]

/-- Product-of-events probability formula across machines for `pmcRoundPMF`. -/
theorem pmcRoundPMF_prob_forall_machines {inst : PMCInstance U S m} (sol : PMCLPSol inst)
    (E : Fin m → Set ({ s // s ∈ inst.family } → Bool)) :
    ((pmcRoundPMF sol).toOuterMeasure {ω | ∀ j, (fun s ↦ ω (s, j)) ∈ E j}).toReal =
      ∏ j : Fin m, ((pmcMachinePMF sol j).toOuterMeasure (E j)).toReal := by
  classical
  simp only [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hrew : (∑ ω : PMCSlot inst → Bool,
        if ω ∈ {ω | ∀ j, (fun s ↦ ω (s, j)) ∈ E j} then (pmcRoundPMF sol ω).toReal else 0) =
      ∑ τ : Fin m → ({ s // s ∈ inst.family } → Bool),
        ∏ j : Fin m, (if τ j ∈ E j then (pmcMachinePMF sol j (τ j)).toReal else 0) := by
    rw [← Equiv.sum_comp (slotCurryEquiv inst).symm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hpmf : (pmcRoundPMF sol ((slotCurryEquiv inst).symm τ)).toReal =
        ∏ j : Fin m, (pmcMachinePMF sol j (τ j)).toReal := by
      rw [pmcRoundPMF_eq_pi_machines, Equiv.apply_symm_apply, Cslib.Probability.PMF.pi_apply,
        ENNReal.toReal_prod]
    by_cases hτ : ∀ j, τ j ∈ E j
    · have hmem : (slotCurryEquiv inst).symm τ ∈ {ω | ∀ j, (fun s ↦ ω (s, j)) ∈ E j} := hτ
      rw [ite_eq_left hmem, hpmf]
      refine Finset.prod_congr rfl fun j _ ↦ (ite_eq_left (hτ j)).symm
    · have hnot : (slotCurryEquiv inst).symm τ ∉ {ω | ∀ j, (fun s ↦ ω (s, j)) ∈ E j} := hτ
      rw [ite_eq_right hnot]
      push Not at hτ
      obtain ⟨j₀, hj₀⟩ := hτ
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)).symm
  rw [Fintype.prod_sum]
  convert hrew using 1
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ {ω | ∀ j, (fun s ↦ ω (s, j)) ∈ E j} <;> simp [hω]

/-- Marginal event probability on a single machine `j` under `pmcRoundPMF`. -/
theorem pmcRoundPMF_prob_machine {inst : PMCInstance U S m} (sol : PMCLPSol inst) (j : Fin m)
    (E : Set ({ s // s ∈ inst.family } → Bool)) :
    ((pmcRoundPMF sol).toOuterMeasure {ω | (fun s ↦ ω (s, j)) ∈ E}).toReal =
      ((pmcMachinePMF sol j).toOuterMeasure E).toReal := by
  classical
  let Eall : Fin m → Set ({ s // s ∈ inst.family } → Bool) :=
    fun j' ↦ if j' = j then E else Set.univ
  have heq : {ω : PMCSlot inst → Bool | (fun s ↦ ω (s, j)) ∈ E} =
      {ω | ∀ j', (fun s ↦ ω (s, j')) ∈ Eall j'} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Eall]
    constructor
    · intro h j'; split_ifs with hjj
      · subst hjj; exact h
      · trivial
    · intro h; simpa using h j
  rw [heq, pmcRoundPMF_prob_forall_machines]
  rw [Finset.prod_eq_single j]
  · simp [Eall]
  · intro j' _ hj'
    have huniv : ((pmcMachinePMF sol j').toOuterMeasure Set.univ).toReal = 1 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      simp only [Set.mem_univ, ↓reduceIte]
      have hts := (pmcMachinePMF sol j').tsum_coe
      rw [tsum_fintype] at hts
      rw [← ENNReal.toReal_sum (fun _ _ ↦ (pmcMachinePMF sol j').apply_ne_top _), hts,
        ENNReal.toReal_one]
    simpa [Eall, hj'] using huniv
  · intro hj; exact (hj (Finset.mem_univ j)).elim

end RoundingPMF

/-! ## Lemmas 5.1, 5.2, and 5.3: Machine Budget Concentration and Repetitions -/

section BudgetConcentration

variable {U S : Type*} [DecidableEq U] {m : ℕ}

/-- Single-machine weighted Chernoff tail bound for any preprocessed `PMCLPSol`:
`Pr[C_j ≥ (1 + δ) * B_j] ≤ chernoffF δ`. -/
theorem pmc_machine_chernoff {inst : PMCInstance U S m} {sol : PMCLPSol inst}
    (hprep : sol.IsPreprocessed) (j : Fin m) {δ : ℝ} (hδ : 0 < δ) :
    ((pmcMachinePMF sol j).toOuterMeasure
      {τ | (1 + δ) * inst.budget j ≤ ∑ s ∈ machineRoundedSet inst τ, inst.cost s j}).toReal ≤
      chernoffF δ := by
  classical
  let w : { s // s ∈ inst.family } → ℝ := fun s ↦
    if inst.cost s.1 j ≤ inst.budget j then inst.cost s.1 j / inst.budget j else 0
  let score : { s // s ∈ inst.family } → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  have hw : ∀ s, w s ∈ Set.Icc (0 : ℝ) 1 := fun s ↦ by
    dsimp only [w]
    split_ifs with hle
    · exact ⟨div_nonneg (inst.cost_nonneg s.1 s.2 j) (inst.budget_pos j).le,
        (div_le_one (inst.budget_pos j)).mpr hle⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hscore : ∀ s b, b ∈ (bernoulliReal (sol.x s.1 j) (sol.x_nonneg s.1 j)
      (sol.x_le_one s.1 j)).support → score s b ∈ Set.Icc (0 : ℝ) 1 := fun _ b _ ↦ by
    dsimp only [score]; split_ifs <;> norm_num
  have hmean : ∑ s : { s // s ∈ inst.family },
      ∑ b : Bool, (bernoulliReal (sol.x s.1 j) (sol.x_nonneg s.1 j) (sol.x_le_one s.1 j) b).toReal *
        (w s * score s b) ≤ 1 := by
    have hterm : ∀ s : { s // s ∈ inst.family },
        ∑ b : Bool, (bernoulliReal (sol.x s.1 j) (sol.x_nonneg s.1 j)
          (sol.x_le_one s.1 j) b).toReal * (w s * score s b) =
          (inst.cost s.1 j * sol.x s.1 j) / inst.budget j := by
      intro s
      rw [Fintype.sum_bool]
      simp only [score, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero,
        bernoulliReal_true_toReal]
      dsimp only [w]
      split_ifs with hle
      · ring
      · have hx0 : sol.x s.1 j = 0 := isPreprocessed_iff.mp hprep s.1 s.2 j (not_le.mp hle)
        simp [hx0]
    simp_rw [hterm, ← Finset.sum_div]
    rw [div_le_one (inst.budget_pos j)]
    have hbud := sol.budget_le j
    rw [← Finset.sum_attach (s := inst.family)] at hbud
    exact hbud
  have hch := pmf_weighted_chernoff_upper_of_le
    (fun s : { s // s ∈ inst.family } ↦
      bernoulliReal (sol.x s.1 j) (sol.x_nonneg s.1 j) (sol.x_le_one s.1 j))
    score w hscore hw hmean hδ
  rw [Real.rpow_one] at hch
  refine (toOuterMeasure_toReal_mono_support (pmcMachinePMF sol j) ?_).trans hch
  intro τ hτ hge
  rw [Set.mem_ofPred_eq, sum_cost_machineRoundedSet] at hge
  rw [Set.mem_ofPred_eq, mul_one]
  have hsum_eq : ∑ s : { s // s ∈ inst.family }, w s * score s (τ s) =
      (∑ s : { s // s ∈ inst.family }, if τ s = true then inst.cost s.1 j else 0) /
        inst.budget j := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    cases hτs : τ s with
    | false => simp [score]
    | true =>
      have hs_supp : true ∈ (bernoulliReal (sol.x s.1 j) (sol.x_nonneg s.1 j)
          (sol.x_le_one s.1 j)).support := by
        have := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hτ s
        rwa [hτs] at this
      have hx_ne : sol.x s.1 j ≠ 0 := (mem_support_bernoulliReal_true_iff _ _).mp hs_supp
      have hle : inst.cost s.1 j ≤ inst.budget j := by
        by_contra hgt
        exact hx_ne (isPreprocessed_iff.mp hprep s.1 s.2 j (not_le.mp hgt))
      simp [w, score, hle]
  rw [hsum_eq, le_div_iff₀ (inst.budget_pos j)]
  exact hge

/-- Key analytic inequality for Lemma 5.1 (`main.tex:338-341`), holding for ALL `m ≥ 3`:
`chernoffF (4 * log m / log (log m)) ≤ 1 / m ^ 2`. -/
theorem chernoffF_log_bound {m : ℕ} (hm : 3 ≤ m) :
    chernoffF (4 * Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))) ≤ 1 / (m : ℝ) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set x := Real.log (m : ℝ)
  have hx_gt1 : 1 < x := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))
  set u := Real.log x
  have hu_pos : 0 < u := Real.log_pos hx_gt1
  set δ := 4 * x / u
  have hδ_pos : 0 < δ := by positivity
  have hlog_u : Real.log u ≤ u / 2 - 1 + Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < u / 2 by linarith)
    rw [Real.log_div hu_pos.ne' (by norm_num)] at h1
    linarith
  have hlog_δ : Real.log δ = u + 2 * Real.log 2 - Real.log u := by
    dsimp only [δ]
    rw [Real.log_div (by positivity) hu_pos.ne', Real.log_mul (by norm_num) (by linarith)]
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      ring
    rw [h4]
    ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_δ_sub : u / 2 ≤ Real.log δ - 1 := by linarith
  have hlog1_ge : Real.log δ ≤ Real.log (1 + δ) := Real.log_le_log hδ_pos (by linarith)
  have hlog1_nonneg : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
  have hexp_le : δ - (1 + δ) * Real.log (1 + δ) ≤ -2 * x := by
    have h1 : δ * Real.log δ ≤ (1 + δ) * Real.log (1 + δ) := by nlinarith
    have h2 : δ * (Real.log δ - 1) ≥ δ * (u / 2) :=
      mul_le_mul_of_nonneg_left hlog_δ_sub hδ_pos.le
    have h3 : δ * (u / 2) = 2 * x := by
      dsimp only [δ]
      field_simp [hu_pos.ne']
      ring
    linarith
  rw [chernoffF_eq_exp hδ_pos]
  calc Real.exp (δ - (1 + δ) * Real.log (1 + δ))
      ≤ Real.exp (-2 * x) := Real.exp_le_exp.mpr hexp_le
    _ = 1 / (m : ℝ) ^ 2 := by
        rw [show (-2 * x : ℝ) = -(2 * Real.log (m : ℝ)) by ring, Real.exp_neg,
          show (2 * Real.log (m : ℝ)) = Real.log ((m : ℝ) ^ (2 : ℕ)) by
            rw [Real.log_pow]; ring,
          Real.exp_log (pow_pos hm_pos 2), one_div]

/-- **Lemma 5.1 (`main.tex:332-344`)**: For any preprocessed `PMCLPSol` and `m ≥ 3`, with
`δ = 4 * log m / log (log m)`, the probability that some machine exceeds `(1 + δ) * B_j` is at
most `1 / m` (and at most `1 / m^2` per machine). -/
theorem lemma_pmc_budget_log {inst : PMCInstance U S m} (hm : 3 ≤ m)
    {sol : PMCLPSol inst} (hprep : sol.IsPreprocessed) :
    let δ := 4 * Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))
    (∀ j : Fin m,
      ((pmcRoundPMF sol).toOuterMeasure
        {ω | (1 + δ) * inst.budget j ≤ machineCost inst.cost (roundedAssign inst ω) j}).toReal ≤
        1 / (m : ℝ) ^ 2) ∧
    ((pmcRoundPMF sol).toOuterMeasure
      {ω | ∃ j : Fin m,
        (1 + δ) * inst.budget j ≤ machineCost inst.cost (roundedAssign inst ω) j}).toReal ≤
      1 / (m : ℝ) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hx_gt1 : 1 < Real.log (m : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))
  set δ := 4 * Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))
  have hδ_pos : 0 < δ := div_pos (by linarith) (Real.log_pos hx_gt1)
  have hper : ∀ j : Fin m,
      ((pmcRoundPMF sol).toOuterMeasure
        {ω | (1 + δ) * inst.budget j ≤ machineCost inst.cost (roundedAssign inst ω) j}).toReal ≤
        1 / (m : ℝ) ^ 2 := by
    intro j
    have heq : {ω : PMCSlot inst → Bool |
        (1 + δ) * inst.budget j ≤ machineCost inst.cost (roundedAssign inst ω) j} =
        {ω | (fun s ↦ ω (s, j)) ∈
          {τ | (1 + δ) * inst.budget j ≤ ∑ s ∈ machineRoundedSet inst τ, inst.cost s j}} := by
      ext ω
      simp only [Set.mem_ofPred_eq, machineCost_eq_sum]
      rfl
    rw [heq, pmcRoundPMF_prob_machine]
    exact (pmc_machine_chernoff hprep j hδ_pos).trans (chernoffF_log_bound hm)
  refine ⟨hper, ?_⟩
  have hunion : {ω : PMCSlot inst → Bool | ∃ j : Fin m,
      (1 + δ) * inst.budget j ≤ machineCost inst.cost (roundedAssign inst ω) j} =
      ⋃ j : Fin m, {ω | (1 + δ) * inst.budget j ≤
        machineCost inst.cost (roundedAssign inst ω) j} := by
    ext ω; simp
  rw [hunion]
  calc ((pmcRoundPMF sol).toOuterMeasure _).toReal
      ≤ ∑ j : Fin m, ((pmcRoundPMF sol).toOuterMeasure
          {ω | (1 + δ) * inst.budget j ≤
            machineCost inst.cost (roundedAssign inst ω) j}).toReal :=
        toOuterMeasure_toReal_iUnion_le _ _
    _ ≤ ∑ _j : Fin m, (1 / (m : ℝ) ^ 2) := Finset.sum_le_sum fun j _ ↦ hper j
    _ = 1 / (m : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hm_pos.ne']

/-- **Lemma 5.2 (`main.tex:345-350`)**: For any preprocessed `PMCLPSol` and `μ > 0`, a single round
of `pmcRoundPMF sol` satisfies `C_j < (1 + μ) * B_j` simultaneously for all `m` machines with
probability at least `(1 - chernoffF μ) ^ m` (failure probability `≤ 1 - (1 - chernoffF μ) ^ m`),
and over `R` independent repetitions with
`R ≥ log m / (-log (1 - (1 - chernoffF μ) ^ m))` (for `m ≥ 1`), the probability that all `R`
rounds fail is at most `1 / m`. -/
theorem lemma_pmc_budget_mu {inst : PMCInstance U S m} {sol : PMCLPSol inst}
    (hprep : sol.IsPreprocessed) {μ : ℝ} (hμ : 0 < μ) :
    ((pmcRoundPMF sol).toOuterMeasure
      {ω | ∃ j : Fin m,
        (1 + μ) * inst.budget j ≤ machineCost inst.cost (roundedAssign inst ω) j}).toReal ≤
      1 - (1 - chernoffF μ) ^ m ∧
    (∀ R : ℕ, 1 ≤ m →
      Real.log (m : ℝ) / (-Real.log (1 - (1 - chernoffF μ) ^ m)) ≤ (R : ℝ) →
      (1 - (1 - chernoffF μ) ^ m) ^ R ≤ 1 / (m : ℝ)) := by
  have hf_pos : 0 < chernoffF μ := chernoffF_pos hμ
  have hf_lt1 : chernoffF μ < 1 := chernoffF_lt_one hμ
  have hsingle : ((pmcRoundPMF sol).toOuterMeasure
      {ω | ∃ j : Fin m,
        (1 + μ) * inst.budget j ≤ machineCost inst.cost (roundedAssign inst ω) j}).toReal ≤
      1 - (1 - chernoffF μ) ^ m := by
    let bad : Set (PMCSlot inst → Bool) :=
      {ω | ∃ j : Fin m,
        (1 + μ) * inst.budget j ≤ machineCost inst.cost (roundedAssign inst ω) j}
    have hcompl : badᶜ = {ω | ∀ j : Fin m, (fun s ↦ ω (s, j)) ∈
        {τ | ∑ s ∈ machineRoundedSet inst τ, inst.cost s j < (1 + μ) * inst.budget j}} := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, bad, not_exists, not_le,
        machineCost_eq_sum]
      rfl
    have hgood : (1 - chernoffF μ) ^ m ≤ ((pmcRoundPMF sol).toOuterMeasure badᶜ).toReal := by
      rw [hcompl, pmcRoundPMF_prob_forall_machines]
      have hterm : ∀ j : Fin m, 1 - chernoffF μ ≤
          ((pmcMachinePMF sol j).toOuterMeasure
            {τ | ∑ s ∈ machineRoundedSet inst τ, inst.cost s j <
              (1 + μ) * inst.budget j}).toReal := by
        intro j
        let Ebad : Set ({ s // s ∈ inst.family } → Bool) :=
          {τ | (1 + μ) * inst.budget j ≤ ∑ s ∈ machineRoundedSet inst τ, inst.cost s j}
        have hE : {τ | ∑ s ∈ machineRoundedSet inst τ, inst.cost s j < (1 + μ) * inst.budget j} =
            Ebadᶜ := by
          ext τ; simp [Ebad]
        rw [hE]
        have hadd :=
          Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (pmcMachinePMF sol j) Ebad
        have hle := pmc_machine_chernoff hprep j hμ
        linarith
      calc (1 - chernoffF μ) ^ m
          = ∏ _j : Fin m, (1 - chernoffF μ) := by simp
        _ ≤ ∏ j : Fin m, ((pmcMachinePMF sol j).toOuterMeasure
              {τ | ∑ s ∈ machineRoundedSet inst τ, inst.cost s j <
                (1 + μ) * inst.budget j}).toReal :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) (fun j _ ↦ hterm j)
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (pmcRoundPMF sol) bad
    linarith
  refine ⟨hsingle, fun R hm hR ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set p := (1 - chernoffF μ) ^ m
  have hp_pos : 0 < p := pow_pos (by linarith) m
  have hp_lt1 : p < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hq_pos : 0 < 1 - p := by linarith
  have hneglog_pos : 0 < -Real.log (1 - p) := by
    have : Real.log (1 - p) < 0 := Real.log_neg hq_pos (by linarith)
    linarith
  have hmul : Real.log (m : ℝ) ≤ (R : ℝ) * (-Real.log (1 - p)) := (div_le_iff₀ hneglog_pos).mp hR
  calc (1 - p) ^ R
      = Real.exp ((R : ℝ) * Real.log (1 - p)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos, mul_comm]
    _ ≤ Real.exp (-Real.log (m : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / (m : ℝ) := by rw [Real.exp_neg, Real.exp_log hm_pos, one_div]

/-- **Lemma 5.3 (`main.tex:351-356`)**: With `g(μ) = -log (1 - chernoffF μ) > 0`, for EVERY
`m ≥ 1` and `μ > 0`, the FPT repetition threshold satisfies
`log m / (-log (1 - (1 - chernoffF μ) ^ m)) ≤ log m * exp (g(μ) * m)`. -/
theorem lemma_pmc_fpt_rounds {m : ℕ} (hm : 1 ≤ m) {μ : ℝ} (hμ : 0 < μ) :
    let g := -Real.log (1 - chernoffF μ)
    0 < g ∧
      Real.log (m : ℝ) / (-Real.log (1 - (1 - chernoffF μ) ^ m)) ≤
        Real.log (m : ℝ) * Real.exp (g * (m : ℝ)) := by
  have hf_pos : 0 < chernoffF μ := chernoffF_pos hμ
  have hf_lt1 : chernoffF μ < 1 := chernoffF_lt_one hμ
  set g := -Real.log (1 - chernoffF μ)
  have hg_pos : 0 < g := by
    have : Real.log (1 - chernoffF μ) < 0 := Real.log_neg (by linarith) (by linarith)
    linarith
  refine ⟨hg_pos, ?_⟩
  set p := (1 - chernoffF μ) ^ m
  have hp_pos : 0 < p := pow_pos (by linarith) m
  have hp_lt1 : p < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hlog_ge : p ≤ -Real.log (1 - p) := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 - p by linarith)
    linarith
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_ge1
  have hp_eq : p = Real.exp (-(g * (m : ℝ))) := by
    dsimp only [p, g]
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
    congr 1; ring
  calc Real.log (m : ℝ) / (-Real.log (1 - p))
      ≤ Real.log (m : ℝ) / p :=
        div_le_div_of_nonneg_left hlogm_nonneg hp_pos hlog_ge
    _ = Real.log (m : ℝ) * Real.exp (g * (m : ℝ)) := by
        rw [hp_eq, Real.exp_neg, div_inv_eq_mul]

end BudgetConcentration

/-! ## Lemmas 5.4 and 5.5: Expected Coverage and Self-Bounding Concentration -/

section CoverageAnalysis

variable {U S : Type*} [DecidableEq U] [DecidableEq S] {m : ℕ}

/-- Elementary convexity bound on `[0, 1]`: `(1 - exp (-1)) * y ≤ 1 - exp (-y)`. -/
theorem one_sub_exp_neg_one_mul_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (1 - Real.exp (-1)) * y ≤ 1 - Real.exp (-y) := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (sub_nonneg.mpr hy1) hy0 (sub_add_cancel 1 y)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_neg] at h
  linarith

/-- **Lemma 5.4 (`main.tex:357-370`)**: For any `sol : PMCLPSol inst`, the expected coverage of
independent LP rounding `pmcRoundPMF sol` is at least `(1 - 1/e) * sol.obj`. -/
theorem lemma_pmc_expected_coverage {inst : PMCInstance U S m} (sol : PMCLPSol inst) :
    (1 - Real.exp (-1)) * sol.obj ≤
      ∑ ω : PMCSlot inst → Bool,
        (pmcRoundPMF sol ω).toReal *
          ((assignmentCoverage inst.sets (roundedAssign inst ω) inst.elems).card : ℝ) := by
  classical
  have hexp_sum : (∑ ω : PMCSlot inst → Bool,
        (pmcRoundPMF sol ω).toReal *
          ((assignmentCoverage inst.sets (roundedAssign inst ω) inst.elems).card : ℝ)) =
      ∑ u ∈ inst.elems, ((pmcRoundPMF sol).toOuterMeasure
        {ω | u ∈ assignmentCoverage inst.sets (roundedAssign inst ω) inst.elems}).toReal := by
    have hcard : ∀ ω : PMCSlot inst → Bool,
        ((assignmentCoverage inst.sets (roundedAssign inst ω) inst.elems).card : ℝ) =
        ∑ u ∈ inst.elems,
          if u ∈ assignmentCoverage inst.sets (roundedAssign inst ω) inst.elems then
            (1 : ℝ) else 0 := by
      intro ω
      rw [← Finset.sum_filter]
      have hfilt : inst.elems.filter
          (fun u ↦ u ∈ assignmentCoverage inst.sets (roundedAssign inst ω) inst.elems) =
          assignmentCoverage inst.sets (roundedAssign inst ω) inst.elems := by
        ext u
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hu ↦ assignmentCoverage_subset _ _ _ hu
      rw [hfilt]; simp
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    rfl
  rw [hexp_sum, lpObj_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu ↦ ?_
  let Ecov : Set (PMCSlot inst → Bool) :=
    {ω | u ∈ assignmentCoverage inst.sets (roundedAssign inst ω) inst.elems}
  let Qu : Finset (PMCSlot inst) := Finset.univ.filter fun q : PMCSlot inst ↦ u ∈ inst.sets q.1.1
  have hcompl : Ecovᶜ = {ω : PMCSlot inst → Bool | ∀ q ∈ Qu, ω q = false} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Ecov, mem_assignmentCoverage, hu, and_true,
      mem_roundedAssign, Qu, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h q hqu
      cases hωq : ω q with
      | false => rfl
      | true =>
        exfalso
        exact h ⟨q.2, q.1.1, ⟨q.1.2, hωq⟩, hqu⟩
    · rintro h ⟨j, s, ⟨hs, hω⟩, hus⟩
      have := h (⟨s, hs⟩, j) hus
      rw [hω] at this
      exact Bool.noConfusion this
  have hmiss : ((pmcRoundPMF sol).toOuterMeasure Ecovᶜ).toReal ≤ Real.exp (-sol.y u) := by
    rw [hcompl, pmcRoundPMF, pi_bool_prob_forall_false]
    have hprod_le : (∏ q ∈ Qu, (bernoulliReal (sol.x q.1.1 q.2) (sol.x_nonneg _ _)
          (sol.x_le_one _ _) false).toReal) ≤
        Real.exp (- ∑ q ∈ Qu, sol.x q.1.1 q.2) := by
      simp_rw [bernoulliReal_false_toReal]
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun q _ ↦ sub_nonneg.mpr (sol.x_le_one _ _)) fun q _ ↦ ?_
      linarith [Real.add_one_le_exp (-sol.x q.1.1 q.2)]
    refine hprod_le.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    have hcov_le := sol.cov_le u hu
    rw [sum_filter_family_eq_subtype (inst := inst)] at hcov_le
    refine hcov_le.trans_eq ?_
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> simp
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (pmcRoundPMF sol) Ecov
  have hprob_ge : 1 - Real.exp (-sol.y u) ≤ ((pmcRoundPMF sol).toOuterMeasure Ecov).toReal := by
    linarith
  exact (one_sub_exp_neg_one_mul_le (sol.y_nonneg u) (sol.y_le_one u)).trans hprob_ge

/-- Budget-filtered rounded assignment keeping only slots with `c(s, j) ≤ B_j`.
Identical to `roundedAssign` on the support of `pmcRoundPMF sol` whenever `sol.IsPreprocessed`. -/
private noncomputable def activeAssign (inst : PMCInstance U S m) (ω : PMCSlot inst → Bool) :
    Assignment S m :=
  fun j ↦ (inst.family.attach.filter fun s ↦ inst.cost s.1 j ≤ inst.budget j ∧ ω (s, j) = true).map
    ⟨Subtype.val, Subtype.val_injective⟩

omit [DecidableEq U] [DecidableEq S] in
private theorem mem_activeAssign {inst : PMCInstance U S m} {ω : PMCSlot inst → Bool}
    {j : Fin m} {s : S} :
    s ∈ activeAssign inst ω j ↔
      ∃ hs : s ∈ inst.family, inst.cost s j ≤ inst.budget j ∧ ω (⟨s, hs⟩, j) = true := by
  simp [activeAssign]

omit [DecidableEq S] in
private theorem activeAssign_eq_roundedAssign_of_support {inst : PMCInstance U S m}
    {sol : PMCLPSol inst} (hprep : sol.IsPreprocessed) {ω : PMCSlot inst → Bool}
    (hω : ω ∈ (pmcRoundPMF sol).support) :
    activeAssign inst ω = roundedAssign inst ω := by
  funext j
  ext s
  rw [mem_activeAssign, mem_roundedAssign]
  constructor
  · rintro ⟨hs, -, htrue⟩; exact ⟨hs, htrue⟩
  · rintro ⟨hs, htrue⟩
    refine ⟨hs, ?_, htrue⟩
    have hq_supp : true ∈ (bernoulliReal (sol.x s j) (sol.x_nonneg s j)
        (sol.x_le_one s j)).support := by
      have := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hω (⟨s, hs⟩, j)
      rwa [htrue] at this
    by_contra hgt
    have hx0 : sol.x s j = 0 := isPreprocessed_iff.mp hprep s hs j (not_le.mp hgt)
    exact ((mem_support_bernoulliReal_true_iff _ _).mp hq_supp) hx0

omit [DecidableEq S] in
/-- Normalized active coverage `|cov(activeAssign ω)| / OPT` is `(1, 0)`-self-bounding whenever
`0 < pmcOpt inst`. -/
private theorem isSelfBounding_activeCoverage {inst : PMCInstance U S m} (hopt : 0 < pmcOpt inst) :
    IsSelfBounding (fun ω : PMCSlot inst → Bool ↦
      ((assignmentCoverage inst.sets (activeAssign inst ω) inst.elems).card : ℝ) /
        (pmcOpt inst : ℝ)) := by
  classical
  have hopt_pos : (0 : ℝ) < (pmcOpt inst : ℝ) := Nat.cast_pos.mpr hopt
  let f : (PMCSlot inst → Bool) → ℝ := fun ω ↦
    ((assignmentCoverage inst.sets (activeAssign inst ω) inst.elems).card : ℝ) / (pmcOpt inst : ℝ)
  let g : PMCSlot inst → (PMCSlot inst → Bool) → ℝ := fun q ω ↦ f (Function.update ω q false)
  rw [isSelfBounding_iff]
  refine ⟨fun ω ↦ div_nonneg (Nat.cast_nonneg _) hopt_pos.le, g, ?_, ?_, ?_⟩
  · intro q ω₁ ω₂ heq
    dsimp only [g]
    congr 1
    funext q'
    by_cases hq : q' = q
    · subst hq; simp
    · simp [hq, heq q' hq]
  · intro q ω
    let C := assignmentCoverage inst.sets (activeAssign inst ω) inst.elems
    let Cq := assignmentCoverage inst.sets
      (activeAssign inst (Function.update ω q false)) inst.elems
    have hsub : Cq ⊆ C := by
      intro u hu
      rw [mem_assignmentCoverage] at hu ⊢
      refine ⟨?_, hu.2⟩
      obtain ⟨j, s, hs, hus⟩ := hu.1
      obtain ⟨hsfam, hcost, hupd⟩ := mem_activeAssign.mp hs
      refine ⟨j, s, mem_activeAssign.mpr ⟨hsfam, hcost, ?_⟩, hus⟩
      by_cases hq' : (⟨s, hsfam⟩, j) = q
      · rw [hq', Function.update_self] at hupd; exact Bool.noConfusion hupd
      · rwa [Function.update_of_ne hq'] at hupd
    have hdiff_eq : f ω - g q ω = ((C \ Cq).card : ℝ) / (pmcOpt inst : ℝ) := by
      dsimp only [f, g]
      rw [← sub_div, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    rw [hdiff_eq]
    refine ⟨div_nonneg (Nat.cast_nonneg _) hopt_pos.le, (div_le_one hopt_pos).mpr ?_⟩
    by_cases hne : (C \ Cq).Nonempty
    · obtain ⟨u₀, hu₀⟩ := hne
      have hu₀C := (Finset.mem_sdiff.mp hu₀).1
      have hu₀Cq := (Finset.mem_sdiff.mp hu₀).2
      have hq_feas : inst.cost q.1.1 q.2 ≤ inst.budget q.2 := by
        obtain ⟨⟨j, s, hs, hus⟩, hu₀el⟩ := mem_assignmentCoverage.mp hu₀C
        obtain ⟨hsfam, hcost, htrue⟩ := mem_activeAssign.mp hs
        by_cases hqj : (⟨s, hsfam⟩, j) = q
        · rcases Prod.ext_iff.mp hqj with ⟨hs_eq, hj_eq⟩
          have hs_val : s = q.1.1 := congrArg Subtype.val hs_eq
          subst hs_val; subst hj_eq; exact hcost
        · exfalso
          exact hu₀Cq (mem_assignmentCoverage.mpr
            ⟨⟨j, s, mem_activeAssign.mpr
              ⟨hsfam, hcost, by rwa [Function.update_of_ne hqj]⟩, hus⟩, hu₀el⟩)
      have hsdiff_sub : C \ Cq ⊆ inst.sets q.1.1 := by
        intro u hu
        have huC := (Finset.mem_sdiff.mp hu).1
        have huCq := (Finset.mem_sdiff.mp hu).2
        obtain ⟨⟨j, s, hs, hus⟩, huel⟩ := mem_assignmentCoverage.mp huC
        obtain ⟨hsfam, hcost, htrue⟩ := mem_activeAssign.mp hs
        by_cases hqj : (⟨s, hsfam⟩, j) = q
        · rcases Prod.ext_iff.mp hqj with ⟨hs_eq, _⟩
          have hs_val : s = q.1.1 := congrArg Subtype.val hs_eq
          rwa [← hs_val]
        · exfalso
          exact huCq (mem_assignmentCoverage.mpr
            ⟨⟨j, s, mem_activeAssign.mpr
              ⟨hsfam, hcost, by rwa [Function.update_of_ne hqj]⟩, hus⟩, huel⟩)
      let Fq : Assignment S m := fun j ↦ if j = q.2 then {q.1.1} else ∅
      have hFq_feas : IsFeasiblePMC inst 1 Fq := by
        rw [isFeasiblePMC_iff]
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
        · dsimp only [Fq]; split_ifs
          · exact Finset.singleton_subset_iff.mpr q.1.2
          · exact Finset.empty_subset _
        · rw [one_mul, machineCost_eq_sum]
          dsimp only [Fq]; split_ifs with hjj
          · subst hjj; simpa using hq_feas
          · simp [(inst.budget_pos j).le]
      have hcov_Fq : assignmentCoverage inst.sets Fq inst.elems = inst.sets q.1.1 := by
        ext u
        rw [mem_assignmentCoverage]
        constructor
        · rintro ⟨⟨j, s, hs, hus⟩, -⟩
          dsimp only [Fq] at hs
          split_ifs at hs with hjj
          · rw [Finset.mem_singleton.mp hs] at hus; exact hus
          · exact (Finset.notMem_empty s hs).elim
        · intro hu
          exact ⟨⟨q.2, q.1.1, by simp [Fq], hu⟩, inst.sets_subset q.1.1 q.1.2 hu⟩
      have hle_opt : (inst.sets q.1.1).card ≤ pmcOpt inst := by
        rw [← hcov_Fq]; exact le_pmcOpt hFq_feas
      exact_mod_cast (Finset.card_le_card hsdiff_sub).trans hle_opt
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.card_empty, Nat.cast_zero]
      exact hopt_pos.le
  · intro ω
    let C := assignmentCoverage inst.sets (activeAssign inst ω) inst.elems
    let uniq : PMCSlot inst → Finset U := fun q ↦
      C \ assignmentCoverage inst.sets (activeAssign inst (Function.update ω q false)) inst.elems
    have hsub : ∀ q,
        assignmentCoverage inst.sets (activeAssign inst (Function.update ω q false)) inst.elems ⊆
          C := by
      intro q u hu
      rw [mem_assignmentCoverage] at hu ⊢
      refine ⟨?_, hu.2⟩
      obtain ⟨j, s, hs, hus⟩ := hu.1
      obtain ⟨hsfam, hcost, hupd⟩ := mem_activeAssign.mp hs
      refine ⟨j, s, mem_activeAssign.mpr ⟨hsfam, hcost, ?_⟩, hus⟩
      by_cases hq' : (⟨s, hsfam⟩, j) = q
      · rw [hq', Function.update_self] at hupd; exact Bool.noConfusion hupd
      · rwa [Function.update_of_ne hq'] at hupd
    have hterm : ∀ q, f ω - g q ω = ((uniq q).card : ℝ) / (pmcOpt inst : ℝ) := by
      intro q
      dsimp only [f, g, uniq]
      rw [← sub_div, Finset.card_sdiff_of_subset (hsub q),
        Nat.cast_sub (Finset.card_le_card (hsub q))]
    change ∑ q : PMCSlot inst, (f ω - g q ω) ≤ f ω
    simp_rw [hterm, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hopt_pos.le
    have hdisj : ∀ q₁ q₂ : PMCSlot inst, q₁ ≠ q₂ → Disjoint (uniq q₁) (uniq q₂) := by
      intro q₁ q₂ hne
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      have huC := (Finset.mem_sdiff.mp hu₁).1
      have huNot₁ := (Finset.mem_sdiff.mp hu₁).2
      have huNot₂ := (Finset.mem_sdiff.mp hu₂).2
      obtain ⟨⟨j, s, hs, hus⟩, huel⟩ := mem_assignmentCoverage.mp huC
      obtain ⟨hsfam, hcost, htrue⟩ := mem_activeAssign.mp hs
      by_cases h1 : (⟨s, hsfam⟩, j) = q₁
      · have h2 : (⟨s, hsfam⟩, j) ≠ q₂ := by rwa [h1]
        exact huNot₂ (mem_assignmentCoverage.mpr
          ⟨⟨j, s, mem_activeAssign.mpr
            ⟨hsfam, hcost, by rwa [Function.update_of_ne h2]⟩, hus⟩, huel⟩)
      · exact huNot₁ (mem_assignmentCoverage.mpr
          ⟨⟨j, s, mem_activeAssign.mpr
            ⟨hsfam, hcost, by rwa [Function.update_of_ne h1]⟩, hus⟩, huel⟩)
    have hcard_sum : ∑ q : PMCSlot inst, (uniq q).card ≤ C.card := by
      rw [← Finset.card_biUnion (fun q₁ _ q₂ _ hne ↦ hdisj q₁ q₂ hne)]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun q _ ↦ Finset.sdiff_subset)
    exact_mod_cast hcard_sum

/-- **Lemma 5.5 (`main.tex:371-387`)**: For any preprocessed `sol : PMCLPSol inst` with
`pmcOpt inst ≤ sol.obj`, `1 ≤ pmcOpt inst`, and `ε > 0`, independent LP rounding satisfies
`|cov(C)| > (1 - ε) * 𝔼[|cov(C)|]` with probability at least `1 - exp (-(ε^2 * (1 - 1/e) / 2))`.
Furthermore, over `R` independent repetitions with `R ≥ (2 / (ε^2 * (1 - 1/e))) * log n`, the
failure probability is at most `1 / n`. -/
theorem lemma_pmc_coverage_concentration {inst : PMCInstance U S m} {sol : PMCLPSol inst}
    (hprep : sol.IsPreprocessed) (hopt_le : (pmcOpt inst : ℝ) ≤ sol.obj)
    (hopt_pos : 0 < pmcOpt inst) {ε : ℝ} (hε0 : 0 < ε) :
    let expCov := ∑ ω : PMCSlot inst → Bool,
      (pmcRoundPMF sol ω).toReal *
        ((assignmentCoverage inst.sets (roundedAssign inst ω) inst.elems).card : ℝ)
    ((pmcRoundPMF sol).toOuterMeasure
      {ω | ((assignmentCoverage inst.sets (roundedAssign inst ω) inst.elems).card : ℝ) ≤
        (1 - ε) * expCov}).toReal ≤
      Real.exp (-(ε ^ 2 * (1 - Real.exp (-1)) / 2)) ∧
    (∀ (R n : ℕ), 1 ≤ n →
      (2 / (ε ^ 2 * (1 - Real.exp (-1)))) * Real.log (n : ℝ) ≤ (R : ℝ) →
      (Real.exp (-(ε ^ 2 * (1 - Real.exp (-1)) / 2))) ^ R ≤ 1 / (n : ℝ)) := by
  have hopt_rpos : (0 : ℝ) < (pmcOpt inst : ℝ) := Nat.cast_pos.mpr hopt_pos
  set expCov := ∑ ω : PMCSlot inst → Bool,
    (pmcRoundPMF sol ω).toReal *
      ((assignmentCoverage inst.sets (roundedAssign inst ω) inst.elems).card : ℝ)
  let f : (PMCSlot inst → Bool) → ℝ := fun ω ↦
    ((assignmentCoverage inst.sets (activeAssign inst ω) inst.elems).card : ℝ) / (pmcOpt inst : ℝ)
  have hf_exp : ∑ ω, (pmcRoundPMF sol ω).toReal * f ω = expCov / (pmcOpt inst : ℝ) := by
    dsimp only [f, expCov]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : ω ∈ (pmcRoundPMF sol).support
    · rw [activeAssign_eq_roundedAssign_of_support hprep hω, mul_div_assoc]
    · have h0 : pmcRoundPMF sol ω = 0 := by simpa [PMF.mem_support_iff] using hω
      simp [h0]
  have hμ₀ : 1 - Real.exp (-1) ≤ ∑ ω, (pmcRoundPMF sol ω).toReal * f ω := by
    rw [hf_exp, le_div_iff₀ hopt_rpos]
    have h54 := lemma_pmc_expected_coverage sol
    have h1 : 0 ≤ 1 - Real.exp (-1) := by
      have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    exact (mul_le_mul_of_nonneg_left hopt_le h1).trans h54
  have hsb := (isSelfBounding_activeCoverage hopt_pos).pi_le_one_sub_mul
    (fun q : PMCSlot inst ↦ bernoulliReal (sol.x q.1.1 q.2) (sol.x_nonneg _ _) (sol.x_le_one _ _))
    hμ₀ hε0.le
  have hmain : ((pmcRoundPMF sol).toOuterMeasure
      {ω | ((assignmentCoverage inst.sets (roundedAssign inst ω) inst.elems).card : ℝ) ≤
        (1 - ε) * expCov}).toReal ≤
      Real.exp (-(ε ^ 2 * (1 - Real.exp (-1)) / 2)) := by
    refine (toOuterMeasure_toReal_mono_support (pmcRoundPMF sol) ?_).trans hsb
    intro ω hω hle
    rw [Set.mem_ofPred_eq] at hle ⊢
    change f ω ≤ (1 - ε) * ∑ y, (pmcRoundPMF sol y).toReal * f y
    rw [hf_exp]
    dsimp only [f]
    rw [activeAssign_eq_roundedAssign_of_support hprep hω, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hle hopt_rpos.le
  refine ⟨hmain, fun R n hn hR ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1e_pos : 0 < 1 - Real.exp (-1) := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hc_pos : 0 < ε ^ 2 * (1 - Real.exp (-1)) := mul_pos (sq_pos_of_pos hε0) h1e_pos
  rw [← Real.exp_nat_mul]
  calc Real.exp ((R : ℝ) * -(ε ^ 2 * (1 - Real.exp (-1)) / 2))
      ≤ Real.exp (-Real.log (n : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hmul : (2 / (ε ^ 2 * (1 - Real.exp (-1)))) * Real.log (n : ℝ) *
            (ε ^ 2 * (1 - Real.exp (-1)) / 2) ≤ (R : ℝ) * (ε ^ 2 * (1 - Real.exp (-1)) / 2) :=
          mul_le_mul_of_nonneg_right hR (by positivity)
        have hcancel : (2 / (ε ^ 2 * (1 - Real.exp (-1)))) * Real.log (n : ℝ) *
            (ε ^ 2 * (1 - Real.exp (-1)) / 2) = Real.log (n : ℝ) := by
          field_simp [hε0.ne', h1e_pos.ne']
        linarith
    _ = 1 / (n : ℝ) := by rw [Real.exp_neg, Real.exp_log hn_pos, one_div]

omit [DecidableEq S] in
/-- **Section 5.2 Independent LP Rounding (Large-`m` Regime)**:
For any preprocessed `sol : PMCLPSol inst` with `pmcOpt inst ≤ sol.obj`, `0 < pmcOpt inst`,
`ε ∈ (0, 1)`, and `m ≥ 3` large enough that `1 / m < 1 - exp(-(ε^2 * (1 - e⁻¹) / 2))`, a single
sample from `pmcRoundPMF sol` simultaneously satisfies the `(1 + 4 log m / log log m)` budget bound
on all `m` machines and coverage `≥ (1 - ε)(1 - 1/e) * pmcOpt inst` with strictly positive
probability (and hence such a rounded assignment exists in the support of `pmcRoundPMF sol`). -/
theorem pmc_independent_rounding_poly {inst : PMCInstance U S m} (hm : 3 ≤ m)
    {sol : PMCLPSol inst} (hprep : sol.IsPreprocessed) (hopt_le : (pmcOpt inst : ℝ) ≤ sol.obj)
    (hopt_pos : 0 < pmcOpt inst) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hm_large : 1 / (m : ℝ) < 1 - Real.exp (-(ε ^ 2 * (1 - Real.exp (-1)) / 2))) :
    let δ := 4 * Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))
    0 < ((pmcRoundPMF sol).toOuterMeasure
      {ω | IsFeasiblePMC inst (1 + δ) (roundedAssign inst ω) ∧
        (1 - ε) * (1 - Real.exp (-1)) * (pmcOpt inst : ℝ) ≤
          ((assignmentCoverage inst.sets (roundedAssign inst ω) inst.elems).card : ℝ)}).toReal := by
  classical
  set δ := 4 * Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))
  set expCov := ∑ ω : PMCSlot inst → Bool,
    (pmcRoundPMF sol ω).toReal *
      ((assignmentCoverage inst.sets (roundedAssign inst ω) inst.elems).card : ℝ)
  let Egood : Set (PMCSlot inst → Bool) :=
    {ω | IsFeasiblePMC inst (1 + δ) (roundedAssign inst ω) ∧
      (1 - ε) * (1 - Real.exp (-1)) * (pmcOpt inst : ℝ) ≤
        ((assignmentCoverage inst.sets (roundedAssign inst ω) inst.elems).card : ℝ)}
  let EbudBad : Set (PMCSlot inst → Bool) :=
    {ω | ∃ j : Fin m, (1 + δ) * inst.budget j ≤ machineCost inst.cost (roundedAssign inst ω) j}
  let EcovBad : Set (PMCSlot inst → Bool) :=
    {ω | ((assignmentCoverage inst.sets (roundedAssign inst ω) inst.elems).card : ℝ) ≤
      (1 - ε) * expCov}
  have hcompl_sub : Egoodᶜ ⊆ EbudBad ∪ EcovBad := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    apply hω
    refine ⟨?_, ?_⟩
    · rw [isFeasiblePMC_iff]
      refine ⟨roundedAssign_subset inst ω, fun j ↦ ?_⟩
      have hlt : machineCost inst.cost (roundedAssign inst ω) j < (1 + δ) * inst.budget j :=
        not_le.mp fun hge ↦ hnot.1 ⟨j, hge⟩
      exact hlt.le
    · have hgt : (1 - ε) * expCov <
          ((assignmentCoverage inst.sets (roundedAssign inst ω) inst.elems).card : ℝ) :=
        not_le.mp hnot.2
      have h54 : (1 - Real.exp (-1)) * (pmcOpt inst : ℝ) ≤ expCov := by
        have h1 : 0 ≤ 1 - Real.exp (-1) := by
          have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith
        exact (mul_le_mul_of_nonneg_left hopt_le h1).trans (lemma_pmc_expected_coverage sol)
      have hmul : (1 - ε) * ((1 - Real.exp (-1)) * (pmcOpt inst : ℝ)) ≤ (1 - ε) * expCov :=
        mul_le_mul_of_nonneg_left h54 (by linarith)
      linarith
  have hbad_le : ((pmcRoundPMF sol).toOuterMeasure Egoodᶜ).toReal ≤
      ((pmcRoundPMF sol).toOuterMeasure EbudBad).toReal +
        ((pmcRoundPMF sol).toOuterMeasure EcovBad).toReal := by
    have h1 := Cslib.Probability.PMF.toOuterMeasure_toReal_mono (pmcRoundPMF sol) hcompl_sub
    have h2 : EbudBad ∪ EcovBad = ⋃ b : Bool, (if b then EbudBad else EcovBad) := by
      ext ω; simp [or_comm]
    rw [h2] at h1
    have h3 := (toOuterMeasure_toReal_iUnion_le (pmcRoundPMF sol)
      fun b : Bool ↦ if b then EbudBad else EcovBad)
    rw [Fintype.sum_bool] at h3
    simp only [↓reduceIte, Bool.false_eq_true] at h3
    exact h1.trans h3
  have h51 := (lemma_pmc_budget_log hm hprep).2
  have h55 := (lemma_pmc_coverage_concentration hprep hopt_le hopt_pos hε0).1
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (pmcRoundPMF sol) Egood
  linarith

end CoverageAnalysis

end Papers.arxiv_2604_11388
