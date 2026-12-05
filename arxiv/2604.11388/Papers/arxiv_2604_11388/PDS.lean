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

public import Papers.arxiv_2604_11388.Defs
import CslibFrontier.Algorithms.Lean.Scheduling.IdenticalMachines
import CslibFrontier.Algorithms.Lean.Submodular.Basic
import CslibFrontier.Algorithms.Lean.Submodular.Greedy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1: Budgeted Maximum Coverage, Load Balancing, and Identical/Unit-Cost `PDS`

Formalizes Section 4.1 (`main.tex:239-252`) of Michał Szyfelbein, *Min-Sum Set Cover on Parallel
Machines* (`arXiv:2604.11388`), together with the two shared subroutines used across Section 4:

* Khuller–Moss–Naor (1999) `(1 - 1/e)`-approximation for Budgeted Maximum Coverage
  (`budgetedMaxCoverage_approx`), built on `Cslib.Algorithms.Lean.Submodular.weightedCoverage`,
* Identical-machine load balancing (`distribute_identical_le_two_budget`), built on
  `Cslib.Algorithms.Lean.Scheduling.listSchedule`, and unit-cost balancing (`distribute_unit_cost`),
* Unit-cost `PDS` (`pds_unit_cost_approx`), built on
  `Cslib.Algorithms.Lean.Submodular.submodularGreedy`, and
* **Theorem 4.1** (`theorem_pds_identical_approx`, `main.tex:244-246`), the
  `(e - 1) / (2e + ε * (e - 1))`-approximation FPTAS for `PDS` on identical machines.

Sections 4.2–4.3, Proposition 3.3, and Corollary 3.4 live in `PDSRelated.lean`.
-/

public section

namespace Papers.arxiv_2604_11388

open Finset Cslib.Algorithms.Lean.Submodular Cslib.Algorithms.Lean.Scheduling

/-! ## Helper 1: Coverage Submodularity Bridge and Khuller–Moss–Naor `(1 - 1/e)` Approximation -/

section BudgetedMaxCoverage

variable {U S : Type*} [DecidableEq U]

/-- Bridge between `familyCoverage` and `Cslib.Algorithms.Lean.Submodular.weightedCoverage`. -/
private theorem familyCoverage_card_eq_weightedCoverage (sets : S → Finset U) (U' : Finset U)
    (C : Finset S) :
    ((familyCoverage sets C U').card : ℝ) =
      weightedCoverage (fun s ↦ sets s ∩ U') (fun _ ↦ (1 : ℝ)) C := by
  have hEq : familyCoverage sets C U' = C.biUnion (fun s ↦ sets s ∩ U') := by
    ext u
    simp only [mem_familyCoverage, Finset.mem_biUnion, Finset.mem_inter]
    tauto
  rw [hEq]
  simp [weightedCoverage]

/-- Recursive cost-density greedy procedure used in Khuller–Moss–Naor (1999): starting from `G`,
repeatedly adds the set `x ∈ rem` maximizing marginal gain per unit cost until either `rem = ∅`
or the chosen `x` would exceed budget `B`. -/
private noncomputable def kmnGreedy [DecidableEq S] (sets : S → Finset U) (U' : Finset U)
    (c : S → ℝ) (B : ℝ) (G rem : Finset S) : Finset S :=
  if hne : rem.Nonempty then
    let f := weightedCoverage (fun s ↦ sets s ∩ U') (fun _ ↦ (1 : ℝ))
    let hmax := Finset.exists_max_image rem (fun x ↦ marginalGain f G x / c x) hne
    let x := Classical.choose hmax
    @ite _ (∑ s ∈ insert x G, c s ≤ B) (Classical.propDecidable _)
      (kmnGreedy sets U' c B (insert x G) (rem.erase x))
      G
  else G
termination_by rem.card
decreasing_by exact Finset.card_erase_lt_of_mem (Classical.choose_spec hmax).1

/-- Structural invariant for `kmnGreedy` against a target feasible set `T*` with seed `G₀ ⊆ G`. -/
private theorem kmnGreedy_spec [DecidableEq S] (sets : S → Finset U) (U' : Finset U)
    (avail : Finset S) (c : S → ℝ) (hc : ∀ s ∈ avail, 0 < c s) {B : ℝ}
    {Tstar G₀ : Finset S} (hT_sub : Tstar ⊆ avail) (hT_bud : ∑ s ∈ Tstar, c s ≤ B)
    (hG₀_sub : G₀ ⊆ Tstar)
    (G rem : Finset S) (hG_avail : G ⊆ avail) (hG₀_G : G₀ ⊆ G) (hG_bud : ∑ s ∈ G, c s ≤ B)
    (hrem_avail : rem ⊆ avail) (hdisj : Disjoint G rem) (hT_rem : Tstar \ G ⊆ rem)
    (hsmall : ∀ s ∈ rem,
      3 * marginalGain (weightedCoverage (fun s ↦ sets s ∩ U') (fun _ ↦ (1 : ℝ))) G₀ s ≤
        weightedCoverage (fun s ↦ sets s ∩ U') (fun _ ↦ (1 : ℝ)) G₀) :
    let f := weightedCoverage (fun s ↦ sets s ∩ U') (fun _ ↦ (1 : ℝ))
    let C := kmnGreedy sets U' c B G rem
    let Bres := B - ∑ s ∈ G₀, c s
    C ⊆ avail ∧ G ⊆ C ∧ (∑ s ∈ C, c s ≤ B) ∧
      (f Tstar ≤ f C ∨
        ∃ y ∈ avail, y ∉ C ∧ B < ∑ s ∈ insert y C, c s ∧
          3 * marginalGain f C y ≤ f G₀ ∧
          0 < Bres ∧
          f Tstar - f (insert y C) ≤
            Real.exp (-(∑ s ∈ (insert y C) \ G, c s) / Bres) * (f Tstar - f G)) := by
  classical
  let f : Finset S → ℝ := weightedCoverage (fun s ↦ sets s ∩ U') (fun _ ↦ (1 : ℝ))
  have hf_sub : IsSubmodular f := isSubmodular_weightedCoverage _ (fun _ ↦ zero_le_one)
  have hf_mono : Monotone f := monotone_weightedCoverage _ (fun _ ↦ zero_le_one)
  set Bres := B - ∑ s ∈ G₀, c s
  induction hn : rem.card using Nat.strong_induction_on generalizing G rem with
  | ind k ih =>
    suffices hP : ∀ C : Finset S, C = kmnGreedy sets U' c B G rem →
        C ⊆ avail ∧ G ⊆ C ∧ (∑ s ∈ C, c s ≤ B) ∧
        (f Tstar ≤ f C ∨
          ∃ y ∈ avail, y ∉ C ∧ B < ∑ s ∈ insert y C, c s ∧
            3 * marginalGain f C y ≤ f G₀ ∧
            0 < Bres ∧
            f Tstar - f (insert y C) ≤
              Real.exp (-(∑ s ∈ (insert y C) \ G, c s) / Bres) * (f Tstar - f G)) from hP _ rfl
    intro C hC
    rw [kmnGreedy] at hC
    by_cases hne : rem.Nonempty
    · rw [dite_eq_left hne] at hC
      dsimp only at hC
      set hmax := Finset.exists_max_image rem (fun x ↦ marginalGain f G x / c x) hne
      set x := Classical.choose hmax
      have hx_mem : x ∈ rem := (Classical.choose_spec hmax).1
      have hx_max : ∀ s ∈ rem, marginalGain f G s / c s ≤ marginalGain f G x / c x :=
        (Classical.choose_spec hmax).2
      have hx_avail : x ∈ avail := hrem_avail hx_mem
      have hx_notG : x ∉ G := Finset.disjoint_left.mp hdisj.symm hx_mem
      have hx_cpos : 0 < c x := hc x hx_avail
      by_cases hfit : ∑ s ∈ insert x G, c s ≤ B
      · -- Recursive step: `x` fits inside `B`.
        rw [ite_eq_left hfit] at hC
        have hG'_avail : insert x G ⊆ avail := Finset.insert_subset hx_avail hG_avail
        have hG₀_G' : G₀ ⊆ insert x G := hG₀_G.trans (Finset.subset_insert x G)
        have hrem'_avail : rem.erase x ⊆ avail := (Finset.erase_subset x rem).trans hrem_avail
        have hdisj' : Disjoint (insert x G) (rem.erase x) := by
          rw [Finset.disjoint_insert_left]
          exact ⟨Finset.notMem_erase x rem, hdisj.mono_right (Finset.erase_subset x rem)⟩
        have hT_rem' : Tstar \ insert x G ⊆ rem.erase x := by
          intro s hs
          rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hs
          exact Finset.mem_erase.mpr ⟨hs.2.1, hT_rem (Finset.mem_sdiff.mpr ⟨hs.1, hs.2.2⟩)⟩
        have hsmall' : ∀ s ∈ rem.erase x, 3 * marginalGain f G₀ s ≤ f G₀ :=
          fun s hs ↦ hsmall s (Finset.mem_of_mem_erase hs)
        have hlt : (rem.erase x).card < k := by
          rw [← hn]; exact Finset.card_erase_lt_of_mem hx_mem
        obtain ⟨hC_av, hG'_C, hC_bud, hbranch⟩ :=
          ih (rem.erase x).card hlt (insert x G) (rem.erase x)
            hG'_avail hG₀_G' hfit hrem'_avail hdisj' hT_rem' hsmall' rfl
        rw [← hC] at hC_av hG'_C hC_bud hbranch
        refine ⟨hC_av, (Finset.subset_insert x G).trans hG'_C, hC_bud, ?_⟩
        rcases hbranch with hdone | ⟨y, hy_av, hy_notC, hy_bud, hy_small, hBres_pos, hy_gap⟩
        · exact Or.inl hdone
        · by_cases hfg : f Tstar ≤ f G
          · exact Or.inl (hfg.trans (hf_mono ((Finset.subset_insert x G).trans hG'_C)))
          · push Not at hfg
            right
            refine ⟨y, hy_av, hy_notC, hy_bud, hy_small, hBres_pos, ?_⟩
            have hstep : f Tstar - f (insert x G) ≤ Real.exp (-(c x / Bres)) * (f Tstar - f G) := by
              have hsub := hf_sub.sub_le_sum_marginalGain_of_monotone hf_mono G Tstar
              have hsum_mg : ∑ s ∈ Tstar \ G, marginalGain f G s ≤
                  (marginalGain f G x / c x) * Bres := by
                have hle1 : ∑ s ∈ Tstar \ G, marginalGain f G s ≤
                    ∑ s ∈ Tstar \ G, (marginalGain f G x / c x) * c s := by
                  refine Finset.sum_le_sum fun s hs ↦ ?_
                  have hs_rem : s ∈ rem := hT_rem hs
                  have hcs : 0 < c s := hc s (hrem_avail hs_rem)
                  exact (div_le_iff₀ hcs).mp (hx_max s hs_rem)
                rw [← Finset.mul_sum] at hle1
                have hcost_le : ∑ s ∈ Tstar \ G, c s ≤ Bres := by
                  have hsub_sdiff : Tstar \ G ⊆ Tstar \ G₀ :=
                    Finset.sdiff_subset_sdiff Subset.rfl hG₀_G
                  have h1 : ∑ s ∈ Tstar \ G, c s ≤ ∑ s ∈ Tstar \ G₀, c s :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub_sdiff fun s hs _ ↦
                      (hc s (hT_sub (Finset.mem_sdiff.mp hs).1)).le
                  have h2 : ∑ s ∈ Tstar \ G₀, c s + ∑ s ∈ G₀, c s = ∑ s ∈ Tstar, c s :=
                    Finset.sum_sdiff hG₀_sub
                  dsimp only [Bres]
                  linarith
                have hmg_nn : 0 ≤ marginalGain f G x / c x :=
                  div_nonneg (marginalGain_nonneg_of_monotone hf_mono G x) hx_cpos.le
                exact hle1.trans (mul_le_mul_of_nonneg_left hcost_le hmg_nn)
              have hgain_ge : (c x / Bres) * (f Tstar - f G) ≤ marginalGain f G x := by
                have h1 : f Tstar - f G ≤ (marginalGain f G x / c x) * Bres := hsub.trans hsum_mg
                have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg hx_cpos.le hBres_pos.le)
                have hcancel : (c x / Bres) * ((marginalGain f G x / c x) * Bres) =
                    marginalGain f G x := by
                  field_simp [hx_cpos.ne', hBres_pos.ne']
                linarith
              have h1sub : 1 - c x / Bres ≤ Real.exp (-(c x / Bres)) := by
                linarith [Real.add_one_le_exp (-(c x / Bres))]
              have hmg_def : marginalGain f G x = f (insert x G) - f G := rfl
              have h2 : f Tstar - f (insert x G) ≤ (1 - c x / Bres) * (f Tstar - f G) := by
                linarith
              exact h2.trans (mul_le_mul_of_nonneg_right h1sub (by linarith))
            have hsdiff_eq : (insert y C) \ G = insert x ((insert y C) \ insert x G) := by
              have hx_in : x ∈ insert y C :=
                Finset.mem_insert_of_mem (hG'_C (Finset.mem_insert_self x G))
              ext s
              simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
              constructor
              · rintro ⟨hs1, hs2⟩
                by_cases hsx : s = x
                · exact Or.inl hsx
                · exact Or.inr ⟨hs1, hsx, hs2⟩
              · rintro (rfl | ⟨hs1, _, hs2⟩)
                · exact ⟨Finset.mem_insert.mp hx_in, hx_notG⟩
                · exact ⟨hs1, hs2⟩
            have hx_not_sdiff : x ∉ (insert y C) \ insert x G := by simp
            have hsum_split : ∑ s ∈ (insert y C) \ G, c s =
                c x + ∑ s ∈ (insert y C) \ insert x G, c s := by
              rw [hsdiff_eq, Finset.sum_insert hx_not_sdiff]
            calc f Tstar - f (insert y C)
                ≤ Real.exp (-(∑ s ∈ (insert y C) \ insert x G, c s) / Bres) *
                    (f Tstar - f (insert x G)) := hy_gap
              _ ≤ Real.exp (-(∑ s ∈ (insert y C) \ insert x G, c s) / Bres) *
                    (Real.exp (-(c x / Bres)) * (f Tstar - f G)) :=
                  mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le
              _ = Real.exp (-(∑ s ∈ (insert y C) \ G, c s) / Bres) * (f Tstar - f G) := by
                  rw [← mul_assoc, ← Real.exp_add, hsum_split]
                  congr 2; ring
      · -- Stopping step: `x` exceeds budget `B`, so `kmnGreedy` returns `G`.
        rw [ite_eq_right hfit] at hC
        rw [hC]
        refine ⟨hG_avail, Subset.rfl, hG_bud, ?_⟩
        by_cases hfg : f Tstar ≤ f G
        · exact Or.inl hfg
        · push Not at hfg
          right
          have hTG_ne : (Tstar \ G).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
            exact (not_le.mpr hfg) (hf_mono hemp)
          have hBres_pos : 0 < Bres := by
            obtain ⟨s₁, hs₁⟩ := hTG_ne
            have hs₁_T : s₁ ∈ Tstar := (Finset.mem_sdiff.mp hs₁).1
            have hs₁_notG₀ : s₁ ∉ G₀ := fun h ↦ (Finset.mem_sdiff.mp hs₁).2 (hG₀_G h)
            have hpos1 : 0 < ∑ s ∈ Tstar \ G₀, c s :=
              Finset.sum_pos' (fun s hs ↦ (hc s (hT_sub (Finset.mem_sdiff.mp hs).1)).le)
                ⟨s₁, Finset.mem_sdiff.mpr ⟨hs₁_T, hs₁_notG₀⟩, hc s₁ (hT_sub hs₁_T)⟩
            have hsum_eq : ∑ s ∈ Tstar \ G₀, c s + ∑ s ∈ G₀, c s = ∑ s ∈ Tstar, c s :=
              Finset.sum_sdiff hG₀_sub
            dsimp only [Bres]
            linarith
          have hsmall_x : 3 * marginalGain f G x ≤ f G₀ := by
            have hle := hf_sub.marginalGain_le_of_monotone hf_mono x hG₀_G
            have hsm := hsmall x hx_mem
            linarith
          have hsdiff_sing : (insert x G) \ G = {x} := by
            ext s; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | h1, h2⟩
              · rfl
              · exact (h2 h1).elim
            · rintro rfl; exact ⟨Or.inl rfl, hx_notG⟩
          refine ⟨x, hx_avail, hx_notG, not_le.mp hfit, hsmall_x, hBres_pos, ?_⟩
          rw [hsdiff_sing, Finset.sum_singleton]
          have hsub := hf_sub.sub_le_sum_marginalGain_of_monotone hf_mono G Tstar
          have hsum_mg : ∑ s ∈ Tstar \ G, marginalGain f G s ≤
              (marginalGain f G x / c x) * Bres := by
            have hle1 : ∑ s ∈ Tstar \ G, marginalGain f G s ≤
                ∑ s ∈ Tstar \ G, (marginalGain f G x / c x) * c s := by
              refine Finset.sum_le_sum fun s hs ↦ ?_
              have hs_rem : s ∈ rem := hT_rem hs
              have hcs : 0 < c s := hc s (hrem_avail hs_rem)
              exact (div_le_iff₀ hcs).mp (hx_max s hs_rem)
            rw [← Finset.mul_sum] at hle1
            have hcost_le : ∑ s ∈ Tstar \ G, c s ≤ Bres := by
              have hsub_sdiff : Tstar \ G ⊆ Tstar \ G₀ :=
                Finset.sdiff_subset_sdiff Subset.rfl hG₀_G
              have h1 : ∑ s ∈ Tstar \ G, c s ≤ ∑ s ∈ Tstar \ G₀, c s :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_sdiff fun s hs _ ↦
                  (hc s (hT_sub (Finset.mem_sdiff.mp hs).1)).le
              have h2 : ∑ s ∈ Tstar \ G₀, c s + ∑ s ∈ G₀, c s = ∑ s ∈ Tstar, c s :=
                Finset.sum_sdiff hG₀_sub
              dsimp only [Bres]; linarith
            have hmg_nn : 0 ≤ marginalGain f G x / c x :=
              div_nonneg (marginalGain_nonneg_of_monotone hf_mono G x) hx_cpos.le
            exact hle1.trans (mul_le_mul_of_nonneg_left hcost_le hmg_nn)
          have hgain_ge : (c x / Bres) * (f Tstar - f G) ≤ marginalGain f G x := by
            have h1 : f Tstar - f G ≤ (marginalGain f G x / c x) * Bres := hsub.trans hsum_mg
            have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg hx_cpos.le hBres_pos.le)
            have hcancel : (c x / Bres) * ((marginalGain f G x / c x) * Bres) =
                marginalGain f G x := by field_simp [hx_cpos.ne', hBres_pos.ne']
            linarith
          have h1sub : 1 - c x / Bres ≤ Real.exp (-(c x / Bres)) := by
            linarith [Real.add_one_le_exp (-(c x / Bres))]
          have hmg_def : marginalGain f G x = f (insert x G) - f G := rfl
          have h2 : f Tstar - f (insert x G) ≤ (1 - c x / Bres) * (f Tstar - f G) := by linarith
          have h3 := h2.trans (mul_le_mul_of_nonneg_right h1sub (by linarith))
          simpa [neg_div] using h3
    · -- Base case: `rem = ∅`, so `Tstar ⊆ G` and `f Tstar ≤ f G`.
      rw [dite_eq_right hne] at hC
      subst hC
      refine ⟨hG_avail, Subset.rfl, hG_bud, Or.inl ?_⟩
      have hrem_emp : rem = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hrem_emp, Finset.subset_empty, Finset.sdiff_eq_empty_iff_subset] at hT_rem
      exact hf_mono hT_rem

/-- **Khuller–Moss–Naor (1999) `(1 - 1/e)`-Approximation for Budgeted Maximum Coverage**:
Given positive set costs `c` on `avail` and budget `B ≥ 0`, enumerating subsets of size `≤ 3` and
running cost-density greedy from each feasible 3-set seed produces a feasible `C ⊆ avail` with
`|cov(C, U')| ≥ (1 - 1/e) * |cov(T, U')|` for every feasible `T ⊆ avail`. -/
theorem budgetedMaxCoverage_approx (sets : S → Finset U) (U' : Finset U) (avail : Finset S)
    (c : S → ℝ) (hc : ∀ s ∈ avail, 0 < c s) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ⊆ avail, (∑ s ∈ C, c s ≤ B) ∧
      ∀ T ⊆ avail, ∑ s ∈ T, c s ≤ B →
        (1 - Real.exp (-1)) * ((familyCoverage sets T U').card : ℝ) ≤
          ((familyCoverage sets C U').card : ℝ) := by
  classical
  let f : Finset S → ℝ := weightedCoverage (fun s ↦ sets s ∩ U') (fun _ ↦ (1 : ℝ))
  have hf_sub : IsSubmodular f := isSubmodular_weightedCoverage _ (fun _ ↦ zero_le_one)
  have hf_mono : Monotone f := monotone_weightedCoverage _ (fun _ ↦ zero_le_one)
  have hf_empty : f ∅ = 0 := weightedCoverage_empty _ _
  -- Pick an optimal feasible collection `Tstar ⊆ avail`.
  let feasSet : Finset (Finset S) := avail.powerset.filter fun T ↦ ∑ s ∈ T, c s ≤ B
  have hfeas_ne : feasSet.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [hB]⟩⟩
  obtain ⟨Tstar, hT_mem, hT_max⟩ := Finset.exists_max_image feasSet f hfeas_ne
  have hT_sub : Tstar ⊆ avail := Finset.mem_powerset.mp (Finset.mem_filter.mp hT_mem).1
  have hT_bud : ∑ s ∈ Tstar, c s ≤ B := (Finset.mem_filter.mp hT_mem).2
  suffices hC : ∃ C ⊆ avail, (∑ s ∈ C, c s ≤ B) ∧ (1 - Real.exp (-1)) * f Tstar ≤ f C by
    obtain ⟨C, hC_sub, hC_bud, hC_cov⟩ := hC
    refine ⟨C, hC_sub, hC_bud, fun T hT_av hT_b ↦ ?_⟩
    rw [familyCoverage_card_eq_weightedCoverage, familyCoverage_card_eq_weightedCoverage]
    have hT_in : T ∈ feasSet := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT_av, hT_b⟩
    have h1e_nn : 0 ≤ 1 - Real.exp (-1) := by
      have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith
    exact (mul_le_mul_of_nonneg_left (hT_max T hT_in) h1e_nn).trans hC_cov
  by_cases hcard : Tstar.card ≤ 3
  · refine ⟨Tstar, hT_sub, hT_bud, ?_⟩
    have hf_nn : 0 ≤ f Tstar := by
      dsimp only [f]; rw [← familyCoverage_card_eq_weightedCoverage]; exact Nat.cast_nonneg _
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    nlinarith
  · -- `Tstar.card ≥ 4`: greedily choose 3 elements `g₁, g₂, g₃ ∈ Tstar`.
    push Not at hcard
    have hne1 : Tstar.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨g₁, hg₁_mem, hg₁_max⟩ := Finset.exists_max_image Tstar (fun s ↦ marginalGain f ∅ s) hne1
    have hne2 : (Tstar.erase g₁).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hg₁_mem]; omega)
    obtain ⟨g₂, hg₂_mem, hg₂_max⟩ :=
      Finset.exists_max_image (Tstar.erase g₁) (fun s ↦ marginalGain f {g₁} s) hne2
    have hne3 : ((Tstar.erase g₁).erase g₂).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hg₂_mem, Finset.card_erase_of_mem hg₁_mem]; omega)
    obtain ⟨g₃, hg₃_mem, hg₃_max⟩ :=
      Finset.exists_max_image ((Tstar.erase g₁).erase g₂)
        (fun s ↦ marginalGain f {g₂, g₁} s) hne3
    let G₁ : Finset S := {g₁}
    let G₂ : Finset S := insert g₂ G₁
    let G₀ : Finset S := insert g₃ G₂
    have hG₀_sub : G₀ ⊆ Tstar := by
      intro s hs
      simp only [G₀, G₂, G₁, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg₃_mem)
      · exact Finset.mem_of_mem_erase hg₂_mem
      · exact hg₁_mem
    have hG₀_bud : ∑ s ∈ G₀, c s ≤ B :=
      (Finset.sum_le_sum_of_subset_of_nonneg hG₀_sub fun s hs _ ↦
        (hc s (hT_sub hs)).le).trans hT_bud
    have hsmall_T : ∀ s ∈ Tstar \ G₀, 3 * marginalGain f G₀ s ≤ f G₀ := by
      intro s hs
      have hs_T : s ∈ Tstar := (Finset.mem_sdiff.mp hs).1
      have hs_notG₀ : s ∉ G₀ := (Finset.mem_sdiff.mp hs).2
      have hne_g₁ : s ≠ g₁ := fun h ↦ hs_notG₀ (by simp [G₀, G₂, G₁, h])
      have hne_g₂ : s ≠ g₂ := fun h ↦ hs_notG₀ (by simp [G₀, G₂, h])
      have hs_e1 : s ∈ Tstar.erase g₁ := Finset.mem_erase.mpr ⟨hne_g₁, hs_T⟩
      have hs_e2 : s ∈ (Tstar.erase g₁).erase g₂ := Finset.mem_erase.mpr ⟨hne_g₂, hs_e1⟩
      have h1 : marginalGain f G₀ s ≤ marginalGain f ∅ g₁ :=
        (hf_sub.marginalGain_le_of_monotone hf_mono s (Finset.empty_subset G₀)).trans
          (hg₁_max s hs_T)
      have h2 : marginalGain f G₀ s ≤ marginalGain f G₁ g₂ :=
        (hf_sub.marginalGain_le_of_monotone hf_mono s (by
          intro x hx; simp only [G₀, G₂, Finset.mem_insert]; exact Or.inr (Or.inr hx))).trans
          (hg₂_max s hs_e1)
      have h3 : marginalGain f G₀ s ≤ marginalGain f G₂ g₃ :=
        (hf_sub.marginalGain_le_of_monotone hf_mono s (Finset.subset_insert g₃ G₂)).trans
          (hg₃_max s hs_e2)
      have htel : marginalGain f ∅ g₁ + marginalGain f G₁ g₂ + marginalGain f G₂ g₃ = f G₀ := by
        have h1eq : insert g₁ (∅ : Finset S) = G₁ := rfl
        dsimp only [marginalGain, G₀, G₂]
        rw [h1eq, hf_empty]
        ring
      linarith
    let cand : Finset S := (avail \ G₀).filter fun s ↦ 3 * marginalGain f G₀ s ≤ f G₀
    have hcand_avail : cand ⊆ avail := (Finset.filter_subset _ _).trans Finset.sdiff_subset
    have hdisj : Disjoint G₀ cand :=
      Finset.disjoint_sdiff.mono_right (Finset.filter_subset _ _)
    have hT_cand : Tstar \ G₀ ⊆ cand := fun s hs ↦
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hT_sub (Finset.mem_sdiff.mp hs).1,
        (Finset.mem_sdiff.mp hs).2⟩, hsmall_T s hs⟩
    have hspec := kmnGreedy_spec sets U' avail c hc hT_sub hT_bud hG₀_sub G₀ cand
      (hG₀_sub.trans hT_sub) Subset.rfl hG₀_bud hcand_avail hdisj hT_cand
      (fun s hs ↦ (Finset.mem_filter.mp hs).2)
    obtain ⟨hC_av, hG₀_C, hC_bud, hbranch⟩ := hspec
    refine ⟨kmnGreedy sets U' c B G₀ cand, hC_av, hC_bud, ?_⟩
    rcases hbranch with hdone | ⟨y, _, hy_notC, hy_bud, hy_small, hBres_pos, hy_gap⟩
    · have hf_nn : 0 ≤ f Tstar := by
        dsimp only [f]; rw [← familyCoverage_card_eq_weightedCoverage]; exact Nat.cast_nonneg _
      have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
      nlinarith
    · -- Combine `∑_{s ∈ (insert y C) \ G₀} c s > B - c(G₀) = Bres` with `1 / e > 1 / 3`.
      set C := kmnGreedy sets U' c B G₀ cand
      set Bres := B - ∑ s ∈ G₀, c s
      have hsum_gt : Bres < ∑ s ∈ (insert y C) \ G₀, c s := by
        have hG₀_in : G₀ ⊆ insert y C := hG₀_C.trans (Finset.subset_insert y C)
        have hEq : ∑ s ∈ (insert y C) \ G₀, c s + ∑ s ∈ G₀, c s = ∑ s ∈ insert y C, c s :=
          Finset.sum_sdiff hG₀_in
        dsimp only [Bres]; linarith
      have hexp_le : Real.exp (-(∑ s ∈ (insert y C) \ G₀, c s) / Bres) ≤ Real.exp (-1) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_div, neg_le_neg_iff, one_le_div hBres_pos]
        exact hsum_gt.le
      have hT_ge_G₀ : f G₀ ≤ f Tstar := hf_mono hG₀_sub
      have hgap_e : f Tstar - f (insert y C) ≤ Real.exp (-1) * (f Tstar - f G₀) :=
        hy_gap.trans (mul_le_mul_of_nonneg_right hexp_le (by linarith))
      have h13_le_e : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
        have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]
        exact he3.le
      have hfG₀_nn : 0 ≤ f G₀ := by
        dsimp only [f]; rw [← familyCoverage_card_eq_weightedCoverage]; exact Nat.cast_nonneg _
      have hmg_def : marginalGain f C y = f (insert y C) - f C := rfl
      nlinarith

end BudgetedMaxCoverage

/-! ## Helper 2: Identical-Machine List Scheduling (`CslibFrontier`) & Unit-Cost Balancing -/

section MachineDistribution

variable {S : Type*} [DecidableEq S] {m : ℕ}

/-- **Identical-machine load balancing via `Cslib.Algorithms.Lean.Scheduling.listSchedule`**:
Given `m > 0` machines, a set collection `C` with costs `0 ≤ baseCost s ≤ B` and total cost
`∑ s ∈ C, baseCost s ≤ m * B`, Graham list scheduling assigns every set in `C` to some machine
with maximum machine load at most `2 * B`. -/
theorem distribute_identical_le_two_budget (hm : 0 < m) (C : Finset S) (baseCost : S → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hpos : ∀ s ∈ C, 0 ≤ baseCost s) (hle : ∀ s ∈ C, baseCost s ≤ B)
    (hsum : ∑ s ∈ C, baseCost s ≤ (m : ℝ) * B) :
    ∃ F : Assignment S m,
      (∀ j, F j ⊆ C) ∧
      (Finset.univ.biUnion F = C) ∧
      (∀ j, ∑ s ∈ F j, baseCost s ≤ 2 * B) := by
  classical
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let eC : Fin C.card ≃ { s // s ∈ C } := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  let p : Fin C.card → ℝ := fun i ↦ baseCost (eC i).1
  let σ : Fin C.card → Fin m := listSchedule (m := m) p
  have hσ : IsListSchedule p σ := isListSchedule_listSchedule p
  have hp_nn : ∀ i : Fin C.card, 0 ≤ p i := fun i ↦ hpos (eC i).1 (eC i).2
  have hp_sum : ∑ i : Fin C.card, p i = ∑ s ∈ C, baseCost s := by
    rw [Equiv.sum_comp eC (fun s : { s // s ∈ C } ↦ baseCost s.1), Finset.sum_coe_sort]
  have hcomp : ∀ i : Fin C.card, prefixLoad p σ i (σ i) + p i ≤ 2 * B := by
    intro i
    have h1 := hσ.completion_le hp_nn i
    have hp_i : p i ≤ B := hle (eC i).1 (eC i).2
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h2 : (m : ℝ) * (prefixLoad p σ i (σ i) + p i) ≤ (m : ℝ) * (2 * B) := by
      rw [hp_sum] at h1
      nlinarith
    exact le_of_mul_le_mul_left h2 hm_rpos
  have hload : ∀ j : Fin m, load p σ j ≤ 2 * B :=
    load_le_of_forall_completion_le p σ (by linarith) hcomp
  let F : Assignment S m := fun j ↦ (Finset.univ.filter fun i : Fin C.card ↦ σ i = j).image
    fun i ↦ (eC i).1
  refine ⟨F, ?_, ?_, ?_⟩
  · intro j s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
    exact (eC i).2
  · ext s
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, F, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · rintro ⟨j, i, -, rfl⟩; exact (eC i).2
    · intro hs
      refine ⟨σ (eC.symm ⟨s, hs⟩), eC.symm ⟨s, hs⟩, rfl, ?_⟩
      simp
  · intro j
    have hsumF : ∑ s ∈ F j, baseCost s = load p σ j := by
      rw [load_def]
      dsimp only [F, p]
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact eC.injective (Subtype.ext hab)
    rw [hsumF]
    exact hload j

/-- **Unit-cost machine balancing**: any collection `C` of at most `m * B` sets (`m > 0`) can be
partitioned across `m` machines with at most `B` sets per machine. -/
theorem distribute_unit_cost (hm : 0 < m) (C : Finset S) (B : ℕ) (hcard : C.card ≤ m * B) :
    ∃ F : Assignment S m,
      (∀ j, F j ⊆ C) ∧
      (Finset.univ.biUnion F = C) ∧
      (∀ j, (F j).card ≤ B) := by
  classical
  let eC : Fin C.card ≃ { s // s ∈ C } := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  let F : Assignment S m := fun j ↦
    (Finset.univ.filter fun i : Fin C.card ↦ i.val % m = j.val).image fun i ↦ (eC i).1
  refine ⟨F, ?_, ?_, ?_⟩
  · intro j s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
    exact (eC i).2
  · ext s
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, F, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · rintro ⟨_, i, -, rfl⟩; exact (eC i).2
    · intro hs
      let i := eC.symm ⟨s, hs⟩
      exact ⟨⟨i.val % m, Nat.mod_lt _ hm⟩, i, rfl, by simp [i]⟩
  · intro j
    dsimp only [F]
    calc ((Finset.univ.filter fun i : Fin C.card ↦ i.val % m = j.val).image
            fun i ↦ (eC i).1).card
        ≤ (Finset.univ.filter fun i : Fin C.card ↦ i.val % m = j.val).card := Finset.card_image_le
      _ ≤ (Finset.range B).card := by
          refine Finset.card_le_card_of_injOn (fun i : Fin C.card ↦ i.val / m) ?_ ?_
          · intro i hi
            rw [Finset.mem_coe, Finset.mem_range]
            have hilt : i.val < m * B := lt_of_lt_of_le i.2 hcard
            exact Nat.div_lt_of_lt_mul hilt
          · intro a ha b hb hab
            dsimp only at hab
            have ham : a.val % m = j.val := (Finset.mem_filter.mp ha).2
            have hbm : b.val % m = j.val := (Finset.mem_filter.mp hb).2
            ext
            have ha_eq : m * (a.val / m) + a.val % m = a.val := Nat.div_add_mod a.val m
            have hb_eq : m * (b.val / m) + b.val % m = b.val := Nat.div_add_mod b.val m
            rw [← ha_eq, ← hb_eq, hab, ham, hbm]
      _ = B := Finset.card_range B

end MachineDistribution

/-! ## Section 4.1: Unit-Cost and Identical-Machines `PDS` FPTAS (`main.tex:239-252`) -/

section IdenticalAndUnitPDS

variable {U S : Type*} [DecidableEq U] {m : ℕ}

/-- Helper: existence of an optimal nonempty `PDS` assignment on `(R, avail)`. -/
theorem exists_opt_pds_assignment (inst : PMSSCInstance U S m) (hm : 0 < m)
    {R : Finset U} (hRne : R.Nonempty) {avail : Finset S} (havail : avail ⊆ inst.family)
    (hcov : ∀ u ∈ R, ∃ s ∈ avail, u ∈ inst.sets s) :
    ∃ Fstar : Assignment S m, (∀ j, Fstar j ⊆ avail) ∧ Fstar.Nonempty ∧
      ∀ G : Assignment S m, (∀ j, G j ⊆ avail) → G.Nonempty →
        density inst.sets inst.cost G R ≤ density inst.sets inst.cost Fstar R := by
  classical
  let _ := havail
  -- Map each assignment `F` with `∀ j, F j ⊆ avail` into the finite type `Fin m → avail.powerset`.
  let space := Fin m → { C // C ∈ avail.powerset }
  let toA : space → Assignment S m := fun g j ↦ (g j).1
  let validNe : Finset space := Finset.univ.filter fun g ↦ (toA g).Nonempty
  obtain ⟨u₀, hu₀⟩ := hRne
  obtain ⟨s₀, hs₀, -⟩ := hcov u₀ hu₀
  let g0 : space := fun j ↦
    if j = ⟨0, hm⟩ then ⟨{s₀}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hs₀)⟩
    else ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hg0_ne : g0 ∈ validNe := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, assignment_nonempty_iff.mpr ⟨⟨0, hm⟩, ⟨s₀, by simp [toA, g0]⟩⟩⟩
  obtain ⟨gstar, hgstar_mem, hgstar_max⟩ :=
    Finset.exists_max_image validNe (fun g ↦ density inst.sets inst.cost (toA g) R) ⟨g0, hg0_ne⟩
  refine ⟨toA gstar, fun j ↦ Finset.mem_powerset.mp (gstar j).2,
    (Finset.mem_filter.mp hgstar_mem).2, fun G hGsub hGne ↦ ?_⟩
  let gG : space := fun j ↦ ⟨G j, Finset.mem_powerset.mpr (hGsub j)⟩
  have hgG_mem : gG ∈ validNe := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGne⟩
  exact hgstar_max gG hgG_mem

/-- **Section 4.1 (`main.tex:251`, Proposition 3.3(1))**:
Unit-cost `PDS` via `Cslib.Algorithms.Lean.Submodular.submodularGreedy` achieves approximation
ratio `1 - 1/e` (and hence `(e - 1) / (e + ε * (e - 1))` for every `ε > 0`). -/
theorem pds_unit_cost_approx (inst : PMSSCInstance U S m) (hm : 0 < m)
    (hunit : inst.IsUnitCost) {ε : ℝ} (hε : 0 < ε)
    {R : Finset U} (hRne : R.Nonempty) {avail : Finset S} (havail : avail ⊆ inst.family)
    (hcov : ∀ u ∈ R, ∃ s ∈ avail, u ∈ inst.sets s) :
    ∃ F : Assignment S m, (∀ j, F j ⊆ avail) ∧ F.Nonempty ∧
      ∀ G : Assignment S m, (∀ j, G j ⊆ avail) → G.Nonempty →
        ((Real.exp 1 - 1) / (Real.exp 1 + ε * (Real.exp 1 - 1))) *
          density inst.sets inst.cost G R ≤ density inst.sets inst.cost F R := by
  classical
  rw [isUnitCost_iff] at hunit
  obtain ⟨Fstar, hFstar_sub, hFstar_ne, hFstar_opt⟩ :=
    exists_opt_pds_assignment inst hm hRne havail hcov
  -- Under unit costs, `assignmentCost inst.cost Fstar` is a positive integer `Bstar`.
  obtain ⟨j₀, hj₀_eq⟩ := exists_machineCost_eq_assignmentCost inst.cost Fstar hm
  set Bstar : ℕ := (Fstar j₀).card
  have hcost_Fstar : assignmentCost inst.cost Fstar = (Bstar : ℝ) := by
    rw [← hj₀_eq, machineCost_eq_sum]
    have h1 : ∀ s ∈ Fstar j₀, inst.cost s j₀ = 1 :=
      fun s hs ↦ hunit s (havail (hFstar_sub j₀ hs)) j₀
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hBstar_pos : 0 < Bstar := by
    have hpos := assignmentCost_pos
      (fun j s hs ↦ inst.cost_pos s (havail (hFstar_sub j hs)) j) hFstar_ne
    rw [hcost_Fstar] at hpos
    exact_mod_cast hpos
  let Tstar : Finset S := Finset.univ.biUnion Fstar
  have hTstar_sub : Tstar ⊆ avail := Finset.biUnion_subset.mpr fun j _ ↦ hFstar_sub j
  have hTstar_card : Tstar.card ≤ m * Bstar := by
    calc Tstar.card ≤ ∑ j : Fin m, (Fstar j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin m, Bstar := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hle := machineCost_le_assignmentCost inst.cost Fstar j
          rw [hcost_Fstar, machineCost_eq_sum] at hle
          have h1 : ∀ s ∈ Fstar j, inst.cost s j = 1 :=
            fun s hs ↦ hunit s (havail (hFstar_sub j hs)) j
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one] at hle
          exact_mod_cast hle
      _ = m * Bstar := by simp
  -- Run `Cslib.Algorithms.Lean.Submodular.submodularGreedy` with cardinality budget `m * Bstar`.
  let f : Finset S → ℝ := weightedCoverage (fun s ↦ inst.sets s ∩ R) (fun _ ↦ (1 : ℝ))
  let C : Finset S := submodularGreedy f avail.toList (m * Bstar)
  have htf : avail.toList.toFinset = avail := by ext s; simp
  have hC_sub : C ⊆ avail := by
    have h := submodularGreedy_subset_toFinset f avail.toList (m * Bstar)
    rwa [htf] at h
  have hC_card : C.card ≤ m * Bstar := card_submodularGreedy_le f avail.toList (m * Bstar)
  have hC_ne : C.Nonempty := by
    have hcard_eq := card_submodularGreedy_eq_min f avail.toList (m * Bstar)
    rw [htf] at hcard_eq
    have hav_pos : 0 < avail.card := by
      obtain ⟨u₀, hu₀⟩ := hRne
      obtain ⟨s₀, hs₀, -⟩ := hcov u₀ hu₀
      exact Finset.card_pos.mpr ⟨s₀, hs₀⟩
    exact Finset.card_pos.mp (by rw [hcard_eq]; exact lt_min (Nat.mul_pos hm hBstar_pos) hav_pos)
  have hgreedy := one_sub_exp_neg_one_mul_le_submodularGreedy
    (isSubmodular_weightedCoverage (fun s ↦ inst.sets s ∩ R) (fun _ ↦ zero_le_one))
    (monotone_weightedCoverage (fun s ↦ inst.sets s ∩ R) (fun _ ↦ zero_le_one))
    (weightedCoverage_empty (fun s ↦ inst.sets s ∩ R) (fun _ ↦ (1 : ℝ))).ge
    avail.toList (m * Bstar) (OPT := Tstar) (by rwa [htf])
    hTstar_card
  obtain ⟨F, hF_subC, hF_union, hF_card⟩ := distribute_unit_cost hm C Bstar hC_card
  have hF_avail : ∀ j, F j ⊆ avail := fun j ↦ (hF_subC j).trans hC_sub
  have hF_ne : F.Nonempty := by
    obtain ⟨s₀, hs₀⟩ := hC_ne
    rw [← hF_union, Finset.mem_biUnion] at hs₀
    obtain ⟨j, -, hs₀j⟩ := hs₀
    exact assignment_nonempty_iff.mpr ⟨j, ⟨s₀, hs₀j⟩⟩
  have hF_cost : assignmentCost inst.cost F ≤ (Bstar : ℝ) := by
    rw [assignmentCost_le_iff hm]
    intro j
    rw [machineCost_eq_sum]
    have h1 : ∀ s ∈ F j, inst.cost s j = 1 := fun s hs ↦ hunit s (havail (hF_avail j hs)) j
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hF_card j
  have hF_cost_pos : 0 < assignmentCost inst.cost F :=
    assignmentCost_pos (fun j s hs ↦ inst.cost_pos s (havail (hF_avail j hs)) j) hF_ne
  have hcov_F : assignmentCoverage inst.sets F R = familyCoverage inst.sets C R := by
    ext u
    simp only [mem_assignmentCoverage, mem_familyCoverage, ← hF_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    tauto
  have hcov_T : assignmentCoverage inst.sets Fstar R = familyCoverage inst.sets Tstar R := by
    ext u
    simp only [mem_assignmentCoverage, mem_familyCoverage, Tstar, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    tauto
  have hratio_le : (Real.exp 1 - 1) / (Real.exp 1 + ε * (Real.exp 1 - 1)) ≤ 1 - Real.exp (-1) := by
    have he1 : 1 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hepos : 0 < Real.exp 1 := Real.exp_pos 1
    have hden_pos : 0 < Real.exp 1 + ε * (Real.exp 1 - 1) := by nlinarith
    have h1e : 1 - Real.exp (-1) = (Real.exp 1 - 1) / Real.exp 1 := by
      rw [Real.exp_neg]; field_simp [hepos.ne']
    rw [h1e]
    exact div_le_div_of_nonneg_left (by linarith) hepos (by nlinarith)
  refine ⟨F, hF_avail, hF_ne, fun G hGsub hGne ↦ ?_⟩
  have hoptG := hFstar_opt G hGsub hGne
  have hratio_nn : 0 ≤ (Real.exp 1 - 1) / (Real.exp 1 + ε * (Real.exp 1 - 1)) := by
    have he1 : 1 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    positivity
  refine (mul_le_mul_of_nonneg_left hoptG hratio_nn).trans ?_
  have hdens_nn : 0 ≤ density inst.sets inst.cost Fstar R :=
    density_nonneg fun j s hs ↦ (inst.cost_pos s (havail (hFstar_sub j hs)) j).le
  refine (mul_le_mul_of_nonneg_right hratio_le hdens_nn).trans ?_
  rw [density_eq_div, density_eq_div, hcost_Fstar, hcov_F, hcov_T]
  rw [familyCoverage_card_eq_weightedCoverage, familyCoverage_card_eq_weightedCoverage]
  have hBstar_rpos : (0 : ℝ) < (Bstar : ℝ) := Nat.cast_pos.mpr hBstar_pos
  calc (1 - Real.exp (-1)) * (f Tstar / (Bstar : ℝ))
      = ((1 - Real.exp (-1)) * f Tstar) / (Bstar : ℝ) := by ring
    _ ≤ f C / (Bstar : ℝ) := div_le_div_of_nonneg_right hgreedy hBstar_rpos.le
    _ ≤ f C / assignmentCost inst.cost F := by
        have hfC_nn : 0 ≤ f C := by
          dsimp only [f]; rw [← familyCoverage_card_eq_weightedCoverage]; exact Nat.cast_nonneg _
        exact div_le_div_of_nonneg_left hfC_nn hF_cost_pos hF_cost

/-- **Theorem 4.1 (`main.tex:244-246`, Proposition 3.3(2))**:
For `PDS` on identical machines (`c(s, j) = baseCost s`), guessing `B ∈ [B*, (1 + δ) B*]` with
`δ = ε * (e - 1) / (2 * e)`, filtering sets with `baseCost s ≤ B`, running Khuller–Moss–Naor
(`budgetedMaxCoverage_approx`) with budget `m * B`, and load balancing via
`distribute_identical_le_two_budget` achieves approximation ratio `(e - 1) / (2e + ε * (e - 1))`. -/
theorem theorem_pds_identical_approx (inst : PMSSCInstance U S m) (hm : 0 < m)
    {baseCost : S → ℝ} (hid : inst.IsIdenticalMachines baseCost) {ε : ℝ} (hε : 0 < ε)
    {R : Finset U} (hRne : R.Nonempty) {avail : Finset S} (havail : avail ⊆ inst.family)
    (hcov : ∀ u ∈ R, ∃ s ∈ avail, u ∈ inst.sets s) :
    ∃ F : Assignment S m, (∀ j, F j ⊆ avail) ∧ F.Nonempty ∧
      ∀ G : Assignment S m, (∀ j, G j ⊆ avail) → G.Nonempty →
        ((Real.exp 1 - 1) / (2 * Real.exp 1 + ε * (Real.exp 1 - 1))) *
          density inst.sets inst.cost G R ≤ density inst.sets inst.cost F R := by
  classical
  rw [isIdenticalMachines_iff] at hid
  obtain ⟨Fstar, hFstar_sub, hFstar_ne, hFstar_opt⟩ :=
    exists_opt_pds_assignment inst hm hRne havail hcov
  have he1 : 1 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  set δ := ε * (Real.exp 1 - 1) / (2 * Real.exp 1)
  have hδ : 0 < δ := by positivity
  set Bstar := assignmentCost inst.cost Fstar
  have hBstar_pos : 0 < Bstar :=
    assignmentCost_pos (fun j s hs ↦ inst.cost_pos s (havail (hFstar_sub j hs)) j) hFstar_ne
  set B := (1 + δ) * Bstar
  have hB_pos : 0 < B := mul_pos (by linarith) hBstar_pos
  have hB_ge : Bstar ≤ B := by nlinarith
  let availB : Finset S := avail.filter fun s ↦ baseCost s ≤ B
  have hc_pos : ∀ s ∈ availB, 0 < baseCost s := fun s hs ↦ by
    have hs_av : s ∈ avail := (Finset.mem_filter.mp hs).1
    rw [← hid s (havail hs_av) ⟨0, hm⟩]
    exact inst.cost_pos s (havail hs_av) ⟨0, hm⟩
  -- Run Khuller–Moss–Naor on `availB` with budget `m * B`.
  obtain ⟨C, hC_sub, hC_bud, hC_approx⟩ :=
    budgetedMaxCoverage_approx inst.sets R availB baseCost hc_pos (B := (m : ℝ) * B)
      (by positivity)
  let Tstar : Finset S := Finset.univ.biUnion Fstar
  have hT_subB : Tstar ⊆ availB := by
    intro s hs
    obtain ⟨j, -, hsj⟩ := Finset.mem_biUnion.mp hs
    refine Finset.mem_filter.mpr ⟨hFstar_sub j hsj, ?_⟩
    have h1 : baseCost s = inst.cost s j := (hid s (havail (hFstar_sub j hsj)) j).symm
    have h2 : inst.cost s j ≤ machineCost inst.cost Fstar j := by
      rw [machineCost_eq_sum]
      exact Finset.single_le_sum (fun s' hs' ↦ (inst.cost_pos s' (havail (hFstar_sub j hs')) j).le)
        hsj
    exact (h1 ▸ h2).trans ((machineCost_le_assignmentCost inst.cost Fstar j).trans hB_ge)
  have hT_bud : ∑ s ∈ Tstar, baseCost s ≤ (m : ℝ) * B := by
    have h1 : ∑ s ∈ Tstar, baseCost s ≤ ∑ j : Fin m, ∑ s ∈ Fstar j, baseCost s :=
      sum_biUnion_le_sum_of_nonneg fun j _ s hs ↦ (hc_pos s (hT_subB
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hs⟩))).le
    have h2 : ∀ j : Fin m, ∑ s ∈ Fstar j, baseCost s ≤ B := fun j ↦ by
      have heq : ∑ s ∈ Fstar j, baseCost s = machineCost inst.cost Fstar j := by
        rw [machineCost_eq_sum]
        exact Finset.sum_congr rfl fun s hs ↦ (hid s (havail (hFstar_sub j hs)) j).symm
      rw [heq]
      exact (machineCost_le_assignmentCost inst.cost Fstar j).trans hB_ge
    exact h1.trans ((Finset.sum_le_sum fun j _ ↦ h2 j).trans (by simp))
  have hC_cov := hC_approx Tstar hT_subB hT_bud
  by_cases hCne : C.Nonempty
  · obtain ⟨F, hF_subC, hF_union, hF_load⟩ :=
      distribute_identical_le_two_budget hm C baseCost hB_pos.le
        (fun s hs ↦ (hc_pos s (hC_sub hs)).le)
        (fun s hs ↦ (Finset.mem_filter.mp (hC_sub hs)).2) hC_bud
    have hF_avail : ∀ j, F j ⊆ avail := fun j ↦
      (hF_subC j).trans (hC_sub.trans (Finset.filter_subset _ _))
    have hF_ne : F.Nonempty := by
      obtain ⟨s₀, hs₀⟩ := hCne
      rw [← hF_union, Finset.mem_biUnion] at hs₀
      obtain ⟨j, -, hs₀j⟩ := hs₀
      exact assignment_nonempty_iff.mpr ⟨j, ⟨s₀, hs₀j⟩⟩
    have hF_cost : assignmentCost inst.cost F ≤ 2 * B := by
      rw [assignmentCost_le_iff hm]
      intro j
      rw [machineCost_eq_sum]
      have heq : ∑ s ∈ F j, inst.cost s j = ∑ s ∈ F j, baseCost s :=
        Finset.sum_congr rfl fun s hs ↦ hid s (havail (hF_avail j hs)) j
      rw [heq]; exact hF_load j
    have hF_cost_pos : 0 < assignmentCost inst.cost F :=
      assignmentCost_pos (fun j s hs ↦ inst.cost_pos s (havail (hF_avail j hs)) j) hF_ne
    have hcov_F : assignmentCoverage inst.sets F R = familyCoverage inst.sets C R := by
      ext u
      simp only [mem_assignmentCoverage, mem_familyCoverage, ← hF_union, Finset.mem_biUnion,
        Finset.mem_univ, true_and]
      tauto
    have hcov_T : assignmentCoverage inst.sets Fstar R = familyCoverage inst.sets Tstar R := by
      ext u
      simp only [mem_assignmentCoverage, mem_familyCoverage, Tstar, Finset.mem_biUnion,
        Finset.mem_univ, true_and]
      tauto
    have halg : (Real.exp 1 - 1) / (2 * Real.exp 1 + ε * (Real.exp 1 - 1)) =
        (1 - Real.exp (-1)) / (2 * (1 + δ)) := by
      dsimp only [δ]
      rw [Real.exp_neg]
      have hden1 : 2 * Real.exp 1 + ε * (Real.exp 1 - 1) ≠ 0 := by positivity
      field_simp [hepos.ne', hden1]
    refine ⟨F, hF_avail, hF_ne, fun G hGsub hGne ↦ ?_⟩
    have hoptG := hFstar_opt G hGsub hGne
    have hratio_nn : 0 ≤ (Real.exp 1 - 1) / (2 * Real.exp 1 + ε * (Real.exp 1 - 1)) := by positivity
    refine (mul_le_mul_of_nonneg_left hoptG hratio_nn).trans ?_
    rw [halg, density_eq_div, density_eq_div, hcov_F, hcov_T]
    calc ((1 - Real.exp (-1)) / (2 * (1 + δ))) *
            (((familyCoverage inst.sets Tstar R).card : ℝ) / Bstar)
        = ((1 - Real.exp (-1)) * ((familyCoverage inst.sets Tstar R).card : ℝ)) / (2 * B) := by
          dsimp only [B]; field_simp [hBstar_pos.ne']
      _ ≤ ((familyCoverage inst.sets C R).card : ℝ) / (2 * B) :=
          div_le_div_of_nonneg_right hC_cov (by positivity)
      _ ≤ ((familyCoverage inst.sets C R).card : ℝ) / assignmentCost inst.cost F :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hF_cost_pos hF_cost
  · have hCemp : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hCne
    rw [hCemp, familyCoverage_empty] at hC_cov
    have hcov0 : (familyCoverage inst.sets Tstar R).card = 0 := by
      have h1e : 0 < 1 - Real.exp (-1) := by
        have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith
      have hle : (1 - Real.exp (-1)) * ((familyCoverage inst.sets Tstar R).card : ℝ) ≤ 0 := by
        simpa using hC_cov
      have : ((familyCoverage inst.sets Tstar R).card : ℝ) ≤ 0 :=
        nonpos_of_mul_nonpos_right hle h1e
      have h0 : ((familyCoverage inst.sets Tstar R).card : ℝ) = 0 :=
        le_antisymm this (Nat.cast_nonneg _)
      exact_mod_cast h0
    have hcov_T : assignmentCoverage inst.sets Fstar R = familyCoverage inst.sets Tstar R := by
      ext u
      simp only [mem_assignmentCoverage, mem_familyCoverage, Tstar, Finset.mem_biUnion,
        Finset.mem_univ, true_and]
      tauto
    refine ⟨Fstar, hFstar_sub, hFstar_ne, fun G hGsub hGne ↦ ?_⟩
    have hoptG := hFstar_opt G hGsub hGne
    have hdens0 : density inst.sets inst.cost Fstar R = 0 := by
      rw [density_eq_div, hcov_T, hcov0]; simp
    have hratio_nn : 0 ≤ (Real.exp 1 - 1) / (2 * Real.exp 1 + ε * (Real.exp 1 - 1)) := by positivity
    have hG_le0 : density inst.sets inst.cost G R ≤ 0 := hdens0 ▸ hoptG
    rw [hdens0]
    exact mul_nonpos_of_nonneg_of_nonpos hratio_nn hG_le0

end IdenticalAndUnitPDS

end Papers.arxiv_2604_11388
