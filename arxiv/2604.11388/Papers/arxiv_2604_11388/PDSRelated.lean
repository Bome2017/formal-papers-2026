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
public import Papers.arxiv_2604_11388.PDS
public import Papers.arxiv_2604_11388.PMCRepair
public import Papers.arxiv_2604_11388.PMSSCScheme
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 4.2–4.3, Proposition 3.3, and Corollary 3.4: Related/Unrelated `PDS` & `PMSSC` Bounds

Formalizes Sections 4.2–4.3 (`main.tex:253-301`), Proposition 3.3 (`prop:pds-approx`,
`main.tex:216-224`), and Corollary 3.4 (`main.tex:227-235`) of Michał Szyfelbein,
*Min-Sum Set Cover on Parallel Machines* (`arXiv:2604.11388`).

## Main results

* `kappa_approx_ratio`: algebraic inequality `(1 + κ)^4 / (1 - κ) ≤ 1 + δ` for `κ = δ / (δ + 16)`.
* `lemma_discard_slow_machines`: **Lemma 4.4** (`lemma:discard_slow_machines`, `main.tex:270-275`).
* `lemma_round_speeds`: **Lemma 4.5** (`lemma:round_speeds`, `main.tex:278-283`).
* `lemma_pds_related_approx`: **Lemma 4.3** (`main.tex:265-288`),
  `(e - 1) / (2e + ε * (e - 1))`-approximation PTAS for `PDS` on related machines.
* `pdsUnrelatedRatio`, `pdsUnrelatedRatio_omega`, `theorem_pds_unrelated_approx`:
  **Theorem 4.6** (`main.tex:296-301`), `Ω(log log m / log m)`-approximation for `PDS` on unrelated
  machines.
* `pdsOracle_unit_cost`, `pdsOracle_identical`, `pdsOracle_related`, `pdsOracle_unrelated`,
  `proposition_pds_approx`: **Proposition 3.3** (`prop:pds-approx`, `main.tex:216-224`).
* `four_mul_exp_div_lt`, `eight_mul_exp_div_lt`, `corollary_pmssc_unit_cost`,
  `corollary_pmssc_identical`, `corollary_pmssc_related`, `corollary_pmssc_unrelated`,
  `corollary_pmssc_approx`: **Corollary 3.4** (`main.tex:227-235`).
-/

public section

namespace Papers.arxiv_2604_11388

open Finset

/-! ## Section 4.2: Related Machines `PDS` PTAS (`main.tex:253-288`) -/

section RelatedMachinesPDS

variable {U S : Type*} {m : ℕ}

/-- **Algebraic identity (`main.tex:261`)**:
For every `δ > 0` and `κ = δ / (δ + 16)`, we have `0 < κ < 1` and
`(1 + κ) ^ 4 / (1 - κ) ≤ 1 + δ`. -/
theorem kappa_approx_ratio {δ : ℝ} (hδ : 0 < δ) :
    let κ := δ / (δ + 16)
    0 < κ ∧ κ < 1 ∧ (1 + κ) ^ 4 / (1 - κ) ≤ 1 + δ := by
  set κ := δ / (δ + 16)
  have hden : 0 < δ + 16 := by linarith
  have hκ0 : 0 < κ := div_pos hδ hden
  have hκ1 : κ < 1 := (div_lt_one hden).mpr (by linarith)
  refine ⟨hκ0, hκ1, ?_⟩
  rw [div_le_iff₀ (sub_pos.mpr hκ1)]
  have h1 : 1 + κ = (2 * δ + 16) / (δ + 16) := by dsimp only [κ]; field_simp [hden.ne']; ring
  have h2 : 1 - κ = 16 / (δ + 16) := by dsimp only [κ]; field_simp [hden.ne']; ring
  rw [h1, h2]
  have hpow : ((2 * δ + 16) / (δ + 16)) ^ 4 = (2 * δ + 16) ^ 4 / (δ + 16) ^ 4 := div_pow _ _ _
  rw [hpow, div_le_iff₀ (pow_pos hden 4)]
  have hrhs : (1 + δ) * (16 / (δ + 16)) * (δ + 16) ^ 4 = 16 * (1 + δ) * (δ + 16) ^ 3 := by
    field_simp [hden.ne']
  rw [hrhs]
  have hdiff : 16 * (1 + δ) * (δ + 16) ^ 3 - (2 * δ + 16) ^ 4 =
      16 * (17 * δ ^ 3 + 432 * δ ^ 2 + 2816 * δ) := by ring
  have hpos : 0 < 16 * (17 * δ ^ 3 + 432 * δ ^ 2 + 2816 * δ) := by positivity
  linarith

/-- **Lemma 4.4 (`lemma:discard_slow_machines`, `main.tex:270-275`)**:
On related machines with fastest machine `j'` normalized to `speed j' = 1`, for any `0 < κ < m`
(so the fastest machine `j'` is not itself slow), moving all sets from slow machines
(`speed j ≤ κ / m`) onto `j'` leaves all slow machines empty, preserves coverage, and decreases
density by a factor of at most `1 / (1 + κ)`. -/
theorem lemma_discard_slow_machines [DecidableEq U] (inst : PMSSCInstance U S m) (hm : 0 < m)
    {baseCost : S → ℝ} {speed : Fin m → ℝ} (hrel : inst.IsRelatedMachines baseCost speed)
    {j' : Fin m} (hfast : speed j' = 1) {κ : ℝ} (hκ : 0 < κ) (hκm : κ < (m : ℝ))
    {R : Finset U} {avail : Finset S} (havail : avail ⊆ inst.family)
    {F : Assignment S m} (hFsub : ∀ j, F j ⊆ avail) (hFne : F.Nonempty) :
    ∃ F' : Assignment S m,
      (∀ j, F' j ⊆ avail) ∧ F'.Nonempty ∧
      (∀ j : Fin m, speed j ≤ κ / (m : ℝ) → F' j = ∅) ∧
      assignmentCoverage inst.sets F' R = assignmentCoverage inst.sets F R ∧
      assignmentCost inst.cost F' ≤ (1 + κ) * assignmentCost inst.cost F ∧
      (1 / (1 + κ)) * density inst.sets inst.cost F R ≤ density inst.sets inst.cost F' R := by
  classical
  rw [isRelatedMachines_iff] at hrel
  rcases hrel with ⟨hsp_pos, _, hcost_eq⟩
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let slow : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ speed j ≤ κ / (m : ℝ)
  have hj'_not_slow : j' ∉ slow := by
    simp only [slow, Finset.mem_filter, Finset.mem_univ, true_and, not_le, hfast]
    exact (div_lt_one hm_rpos).mpr hκm
  let F' : Assignment S m := fun j ↦
    if j = j' then F j' ∪ slow.biUnion F
    else if j ∈ slow then ∅
    else F j
  have hF'_sub : ∀ j, F' j ⊆ avail := by
    intro j
    dsimp only [F']
    split_ifs
    · exact Finset.union_subset (hFsub j') (Finset.biUnion_subset.mpr fun k _ ↦ hFsub k)
    · exact Finset.empty_subset _
    · exact hFsub j
  have hF'_ne : F'.Nonempty := by
    obtain ⟨j, s, hs⟩ := assignment_nonempty_iff.mp hFne
    by_cases hjj' : j = j'
    · subst hjj'
      exact assignment_nonempty_iff.mpr ⟨j, ⟨s, by simp [F', hs]⟩⟩
    · by_cases hjs : j ∈ slow
      · refine assignment_nonempty_iff.mpr ⟨j', ⟨s, ?_⟩⟩
        simp only [F', ite_true, Finset.mem_union, Finset.mem_biUnion]
        exact Or.inr ⟨j, hjs, hs⟩
      · exact assignment_nonempty_iff.mpr ⟨j, ⟨s, by simp [F', hjj', hjs, hs]⟩⟩
  have hF'_slow : ∀ j : Fin m, speed j ≤ κ / (m : ℝ) → F' j = ∅ := by
    intro j hj
    have hjs : j ∈ slow := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    have hjj' : j ≠ j' := fun h ↦ hj'_not_slow (h ▸ hjs)
    simp [F', hjj', hjs]
  have hcov_eq : assignmentCoverage inst.sets F' R = assignmentCoverage inst.sets F R := by
    ext u
    simp only [mem_assignmentCoverage]
    refine and_congr_left fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨j, s, hs, hus⟩
      dsimp only [F'] at hs
      split_ifs at hs with hjj' hjs
      · rcases Finset.mem_union.mp hs with hs1 | hs2
        · exact ⟨j', s, hs1, hus⟩
        · obtain ⟨k, -, hsk⟩ := Finset.mem_biUnion.mp hs2
          exact ⟨k, s, hsk, hus⟩
      · exact (Finset.notMem_empty s hs).elim
      · exact ⟨j, s, hs, hus⟩
    · rintro ⟨j, s, hs, hus⟩
      by_cases hjj' : j = j'
      · subst hjj'
        exact ⟨j, s, by simp [F', hs], hus⟩
      · by_cases hjs : j ∈ slow
        · refine ⟨j', s, ?_, hus⟩
          simp only [F', ite_true, Finset.mem_union, Finset.mem_biUnion]
          exact Or.inr ⟨j, hjs, hs⟩
        · exact ⟨j, s, by simp [F', hjj', hjs, hs], hus⟩
  have hB_pos : 0 < assignmentCost inst.cost F :=
    assignmentCost_pos (fun j s hs ↦ inst.cost_pos s (havail (hFsub j hs)) j) hFne
  have hcost_le : assignmentCost inst.cost F' ≤ (1 + κ) * assignmentCost inst.cost F := by
    rw [assignmentCost_le_iff hm]
    intro j
    by_cases hjj' : j = j'
    · subst hjj'
      rw [machineCost_eq_sum]
      simp only [F', ite_true]
      have hunion_le : ∑ s ∈ F j ∪ slow.biUnion F, inst.cost s j ≤
          ∑ s ∈ F j, inst.cost s j + ∑ s ∈ slow.biUnion F, inst.cost s j := by
        have h := Finset.sum_union_inter (s₁ := F j) (s₂ := slow.biUnion F)
          (f := fun s ↦ inst.cost s j)
        have hinter_nn : 0 ≤ ∑ s ∈ F j ∩ slow.biUnion F, inst.cost s j :=
          Finset.sum_nonneg fun s hs ↦
            (inst.cost_pos s (havail (hFsub j (Finset.mem_inter.mp hs).1)) j).le
        linarith
      have hbi_le : ∑ s ∈ slow.biUnion F, inst.cost s j ≤
          ∑ k ∈ slow, ∑ s ∈ F k, inst.cost s j :=
        sum_biUnion_le_sum_of_nonneg fun k _ s hs ↦
          (inst.cost_pos s (havail (hFsub k hs)) j).le
      have hterm_le : ∀ k ∈ slow, ∑ s ∈ F k, inst.cost s j ≤
          (κ / (m : ℝ)) * assignmentCost inst.cost F := by
        intro k hk
        have hk_sp : speed k ≤ κ / (m : ℝ) := (Finset.mem_filter.mp hk).2
        have hstep1 : ∑ s ∈ F k, inst.cost s j ≤ (κ / (m : ℝ)) * machineCost inst.cost F k := by
          rw [machineCost_eq_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun s hs ↦ ?_
          have hs_fam : s ∈ inst.family := havail (hFsub k hs)
          rw [hcost_eq s hs_fam j, hfast, div_one, hcost_eq s hs_fam k]
          have hsp_k : 0 < speed k := hsp_pos k
          have hbc_nn : 0 ≤ baseCost s := by
            have := inst.cost_pos s hs_fam k
            rw [hcost_eq s hs_fam k] at this
            exact (div_pos_iff_of_pos_right hsp_k).mp this |>.le
          calc baseCost s = speed k * (baseCost s / speed k) := by
                field_simp [hsp_k.ne']
            _ ≤ (κ / (m : ℝ)) * (baseCost s / speed k) :=
                mul_le_mul_of_nonneg_right hk_sp (div_nonneg hbc_nn hsp_k.le)
        exact hstep1.trans
          (mul_le_mul_of_nonneg_left (machineCost_le_assignmentCost inst.cost F k) (by positivity))
      have hslow_sum : ∑ k ∈ slow, ∑ s ∈ F k, inst.cost s j ≤ κ * assignmentCost inst.cost F := by
        calc ∑ k ∈ slow, ∑ s ∈ F k, inst.cost s j
            ≤ ∑ _k ∈ slow, (κ / (m : ℝ)) * assignmentCost inst.cost F :=
              Finset.sum_le_sum hterm_le
          _ = (slow.card : ℝ) * ((κ / (m : ℝ)) * assignmentCost inst.cost F) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (m : ℝ) * ((κ / (m : ℝ)) * assignmentCost inst.cost F) := by
              have hcard_le : (slow.card : ℝ) ≤ (m : ℝ) := by
                have h1 : slow.card ≤ (Finset.univ : Finset (Fin m)).card :=
                  Finset.card_le_univ slow
                simpa using (show (slow.card : ℝ) ≤ ((Finset.univ : Finset (Fin m)).card : ℝ)
                  from Nat.cast_le.mpr h1)
              exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = κ * assignmentCost inst.cost F := by field_simp [hm_rpos.ne']
      have hFj_le : ∑ s ∈ F j, inst.cost s j ≤ assignmentCost inst.cost F := by
        rw [← machineCost_eq_sum]; exact machineCost_le_assignmentCost inst.cost F j
      linarith
    · by_cases hjs : j ∈ slow
      · rw [machineCost_eq_sum]
        simp only [F', hjj', hjs, ite_false, ite_true, Finset.sum_empty]
        positivity
      · rw [machineCost_eq_sum]
        simp only [F', hjj', hjs, ite_false, ← machineCost_eq_sum]
        exact (machineCost_le_assignmentCost inst.cost F j).trans (by nlinarith)
  have hF'_cost_pos : 0 < assignmentCost inst.cost F' :=
    assignmentCost_pos (fun j s hs ↦ inst.cost_pos s (havail (hF'_sub j hs)) j) hF'_ne
  refine ⟨F', hF'_sub, hF'_ne, hF'_slow, hcov_eq, hcost_le, ?_⟩
  rw [density_eq_div, density_eq_div, hcov_eq]
  calc (1 / (1 + κ)) * (((assignmentCoverage inst.sets F R).card : ℝ) /
          assignmentCost inst.cost F)
      = ((assignmentCoverage inst.sets F R).card : ℝ) / ((1 + κ) * assignmentCost inst.cost F) := by
        rw [div_mul_div_comm, one_mul]
    _ ≤ ((assignmentCoverage inst.sets F R).card : ℝ) / assignmentCost inst.cost F' :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hF'_cost_pos hcost_le

/-- **Lemma 4.5 (`lemma:round_speeds`, `main.tex:278-283`)**:
Rounding every machine's normalized speed `speed j ∈ (κ / m, 1]` down to the nearest inverse power
`(1 + κ) ^ (-r_j)` yields a positive speed function `speedR` with
`speed j / (1 + κ) ≤ speedR j ≤ speed j`, at most `⌈log(m / κ) / log(1 + κ)⌉ + 1` distinct speed
values on `active`, and cost increase at most `1 + κ` on every assignment supported on `active`. -/
theorem lemma_round_speeds (inst : PMSSCInstance U S m) (hm : 0 < m)
    {baseCost : S → ℝ} {speed : Fin m → ℝ} (hrel : inst.IsRelatedMachines baseCost speed)
    {κ : ℝ} (hκ : 0 < κ) {active : Finset (Fin m)}
    (hact : ∀ j ∈ active, κ / (m : ℝ) < speed j ∧ speed j ≤ 1) :
    ∃ speedR : Fin m → ℝ,
      (∀ j : Fin m, 0 < speedR j) ∧
      (∀ j ∈ active, speedR j ≤ speed j ∧ speed j ≤ (1 + κ) * speedR j) ∧
      (active.image speedR).card ≤
        Nat.ceil (Real.log ((m : ℝ) / κ) / Real.log (1 + κ)) + 1 ∧
      ∀ (avail : Finset S) (_havail : avail ⊆ inst.family) (F : Assignment S m),
        (∀ j, F j ⊆ avail) → (∀ j, j ∉ active → F j = ∅) →
        assignmentCost inst.cost F ≤ assignmentCost (fun s j ↦ baseCost s / speedR j) F ∧
        assignmentCost (fun s j ↦ baseCost s / speedR j) F ≤
          (1 + κ) * assignmentCost inst.cost F := by
  classical
  rw [isRelatedMachines_iff] at hrel
  rcases hrel with ⟨hsp_pos, hbc_pos, hcost_eq⟩
  have h1κ_gt1 : 1 < 1 + κ := by linarith
  have hlog1κ_pos : 0 < Real.log (1 + κ) := Real.log_pos h1κ_gt1
  let expIdx : Fin m → ℕ := fun j ↦ Nat.ceil (Real.log (1 / speed j) / Real.log (1 + κ))
  let speedR : Fin m → ℝ := fun j ↦ ((1 + κ) ^ expIdx j)⁻¹
  have hspR_pos : ∀ j : Fin m, 0 < speedR j := fun j ↦ by
    dsimp only [speedR]; positivity
  have hspR_bounds : ∀ j ∈ active, speedR j ≤ speed j ∧ speed j ≤ (1 + κ) * speedR j := by
    intro j hj
    have hj_pos : 0 < speed j := hsp_pos j
    have hj_le1 : speed j ≤ 1 := (hact j hj).2
    have hinv_ge1 : 1 ≤ 1 / speed j := (one_le_div hj_pos).mpr hj_le1
    have hlog_nn : 0 ≤ Real.log (1 / speed j) := Real.log_nonneg hinv_ge1
    have hx_nn : 0 ≤ Real.log (1 / speed j) / Real.log (1 + κ) :=
      div_nonneg hlog_nn hlog1κ_pos.le
    constructor
    · have hle : Real.log (1 / speed j) / Real.log (1 + κ) ≤ (expIdx j : ℝ) := Nat.le_ceil _
      have hlog_le : Real.log (1 / speed j) ≤ Real.log ((1 + κ) ^ expIdx j) := by
        rw [Real.log_pow]
        exact (div_le_iff₀ hlog1κ_pos).mp hle
      have hpow_ge : 1 / speed j ≤ (1 + κ) ^ expIdx j :=
        (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
      dsimp only [speedR]
      rw [inv_le_comm₀ (by positivity) hj_pos]
      simpa [one_div] using hpow_ge
    · have hlt : (expIdx j : ℝ) < Real.log (1 / speed j) / Real.log (1 + κ) + 1 :=
        Nat.ceil_lt_add_one hx_nn
      have hlog_lt : Real.log ((1 + κ) ^ expIdx j) < Real.log ((1 + κ) / speed j) := by
        rw [Real.log_pow]
        have h1 : (expIdx j : ℝ) * Real.log (1 + κ) <
            Real.log (1 / speed j) + Real.log (1 + κ) := by
          have := (mul_lt_mul_iff_left₀ hlog1κ_pos).mpr hlt
          rw [add_mul, one_mul, div_mul_cancel₀ _ hlog1κ_pos.ne'] at this
          exact this
        have h2 : Real.log ((1 + κ) / speed j) = Real.log (1 / speed j) + Real.log (1 + κ) := by
          rw [show (1 + κ) / speed j = (1 / speed j) * (1 + κ) by ring,
            Real.log_mul (by positivity) (by positivity)]
        linarith
      have hpow_lt : (1 + κ) ^ expIdx j < (1 + κ) / speed j :=
        (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_lt
      dsimp only [speedR]
      have hpow_pos : 0 < (1 + κ) ^ expIdx j := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ hpow_pos]
      exact (mul_comm _ _).trans_le ((lt_div_iff₀ hj_pos).mp hpow_lt).le
  have hcard : (active.image speedR).card ≤
      Nat.ceil (Real.log ((m : ℝ) / κ) / Real.log (1 + κ)) + 1 := by
    let N := Nat.ceil (Real.log ((m : ℝ) / κ) / Real.log (1 + κ)) + 1
    have hsub : active.image speedR ⊆
        (Finset.range N).image (fun r : ℕ ↦ ((1 + κ) ^ r)⁻¹) := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      refine Finset.mem_image.mpr ⟨expIdx j, Finset.mem_range.mpr ?_, rfl⟩
      have hgt : κ / (m : ℝ) < speed j := (hact j hj).1
      have hinv_lt : 1 / speed j < (m : ℝ) / κ := by
        rw [div_lt_div_iff₀ (hsp_pos j) hκ]
        have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have := (div_lt_iff₀ hm_rpos).mp hgt
        linarith
      have hlog_lt : Real.log (1 / speed j) < Real.log ((m : ℝ) / κ) :=
        Real.log_lt_log (div_pos one_pos (hsp_pos j)) hinv_lt
      have hceil_le : expIdx j ≤ Nat.ceil (Real.log ((m : ℝ) / κ) / Real.log (1 + κ)) :=
        Nat.ceil_mono (div_le_div_of_nonneg_right hlog_lt.le hlog1κ_pos.le)
      omega
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [N]))
  refine ⟨speedR, hspR_pos, hspR_bounds, hcard, fun avail havail F hFsub hFzero ↦ ?_⟩
  have hmach_le1 : ∀ j : Fin m, machineCost inst.cost F j ≤
      machineCost (fun s j ↦ baseCost s / speedR j) F j := by
    intro j
    by_cases hj : j ∈ active
    · rw [machineCost_eq_sum, machineCost_eq_sum]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hs_fam : s ∈ inst.family := havail (hFsub j hs)
      rw [hcost_eq s hs_fam j]
      exact div_le_div_of_nonneg_left (hbc_pos s hs_fam).le (hspR_pos j) (hspR_bounds j hj).1
    · rw [machineCost_eq_sum, machineCost_eq_sum, hFzero j hj]
      simp
  have hmach_le2 : ∀ j : Fin m, machineCost (fun s j ↦ baseCost s / speedR j) F j ≤
      (1 + κ) * machineCost inst.cost F j := by
    intro j
    by_cases hj : j ∈ active
    · rw [machineCost_eq_sum, machineCost_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hs_fam : s ∈ inst.family := havail (hFsub j hs)
      rw [hcost_eq s hs_fam j]
      have hbc_nn : 0 ≤ baseCost s := (hbc_pos s hs_fam).le
      have hsp_j : 0 < speed j := hsp_pos j
      have hspR_j : 0 < speedR j := hspR_pos j
      have hle := (hspR_bounds j hj).2
      calc baseCost s / speedR j
          = baseCost s * (1 / speedR j) := by ring
        _ ≤ baseCost s * ((1 + κ) / speed j) := by
            refine mul_le_mul_of_nonneg_left ?_ hbc_nn
            rw [div_le_div_iff₀ hspR_j hsp_j]
            linarith
        _ = (1 + κ) * (baseCost s / speed j) := by ring
    · rw [machineCost_eq_sum, machineCost_eq_sum, hFzero j hj]
      simp
  constructor
  · rw [assignmentCost_le_iff hm]
    intro j
    exact (hmach_le1 j).trans (machineCost_le_assignmentCost _ F j)
  · rw [assignmentCost_le_iff hm]
    intro j
    exact (hmach_le2 j).trans
      (mul_le_mul_of_nonneg_left (machineCost_le_assignmentCost _ F j) (by linarith))

/-- **Lemma 4.3 (`main.tex:265-288`, Proposition 3.3(3))**:
For `PDS` on related machines (`c(s, j) = baseCost s / speed j`), normalizing speeds, discarding
slow machines (`lemma_discard_slow_machines`), rounding speeds to powers of `1 + κ`
(`lemma_round_speeds`), solving the grouped `t`-machine `PMC` instance via
`proposition_pmc_approx_fpt`, and load-balancing each speed class via
`distribute_identical_le_two_budget` achieves approximation ratio `(e - 1) / (2e + ε * (e - 1))`. -/
theorem lemma_pds_related_approx [DecidableEq U] (inst : PMSSCInstance U S m) (hm : 0 < m)
    {baseCost : S → ℝ} {speed : Fin m → ℝ} (hrel : inst.IsRelatedMachines baseCost speed)
    {ε : ℝ} (hε : 0 < ε) {R : Finset U} (hRne : R.Nonempty)
    {avail : Finset S} (havail : avail ⊆ inst.family)
    (hcov : ∀ u ∈ R, ∃ s ∈ avail, u ∈ inst.sets s) :
    ∃ F : Assignment S m, (∀ j, F j ⊆ avail) ∧ F.Nonempty ∧
      ∀ G : Assignment S m, (∀ j, G j ⊆ avail) → G.Nonempty →
        ((Real.exp 1 - 1) / (2 * Real.exp 1 + ε * (Real.exp 1 - 1))) *
          density inst.sets inst.cost G R ≤ density inst.sets inst.cost F R := by
  classical
  have he1 : 1 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  set δ := ε * (Real.exp 1 - 1) / (2 * Real.exp 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨hκ0, hκ1, hκ4⟩ := kappa_approx_ratio hδ
  set κ := δ / (δ + 16)
  have hκm : κ < (m : ℝ) := lt_of_lt_of_le hκ1 (by exact_mod_cast hm)
  -- Step 1: Normalize speeds so the fastest machine `j'` has speed `1`.
  rw [isRelatedMachines_iff] at hrel
  rcases hrel with ⟨hsp_pos, hbc_pos, hcost_eq⟩
  obtain ⟨j', -, hj'_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m)) speed
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  set sMax := speed j'
  have hsMax_pos : 0 < sMax := hsp_pos j'
  let baseCostN : S → ℝ := fun s ↦ baseCost s / sMax
  let speedN : Fin m → ℝ := fun j ↦ speed j / sMax
  have hrelN_raw : (∀ j : Fin m, 0 < speedN j) ∧ (∀ s ∈ inst.family, 0 < baseCostN s) ∧
      (∀ s ∈ inst.family, ∀ j : Fin m, inst.cost s j = baseCostN s / speedN j) := by
    refine ⟨fun j ↦ div_pos (hsp_pos j) hsMax_pos,
      fun s hs ↦ div_pos (hbc_pos s hs) hsMax_pos, fun s hs j ↦ ?_⟩
    rw [hcost_eq s hs j]
    dsimp only [baseCostN, speedN]
    field_simp [hsMax_pos.ne', (hsp_pos j).ne']
  have hrelN : inst.IsRelatedMachines baseCostN speedN := isRelatedMachines_iff.mpr hrelN_raw
  have hfast : speedN j' = 1 := div_self hsMax_pos.ne'
  have hspeedN_le1 : ∀ j : Fin m, speedN j ≤ 1 := fun j ↦
    (div_le_one hsMax_pos).mpr (hj'_max j (Finset.mem_univ j))
  -- Step 2: Take an optimal `PDS` assignment `Fopt` and discard slow machines (`Lemma 4.4`).
  obtain ⟨Fopt, hFopt_sub, hFopt_ne, hFopt_opt⟩ :=
    exists_opt_pds_assignment inst hm hRne havail hcov
  obtain ⟨F1, hF1_sub, hF1_ne, hF1_slow, hF1_cov, hF1_cost, _⟩ :=
    lemma_discard_slow_machines inst hm hrelN hfast hκ0 hκm havail hFopt_sub hFopt_ne
  -- Step 3: Round speeds of non-slow (`active`) machines down to powers of `1 + κ` (`Lemma 4.5`).
  let active : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ κ / (m : ℝ) < speedN j
  have hact_spec : ∀ j ∈ active, κ / (m : ℝ) < speedN j ∧ speedN j ≤ 1 := fun j hj ↦
    ⟨(Finset.mem_filter.mp hj).2, hspeedN_le1 j⟩
  have hF1_zero_out : ∀ j, j ∉ active → F1 j = ∅ := by
    intro j hj
    have hle : speedN j ≤ κ / (m : ℝ) := by
      simpa [active, not_lt] using hj
    exact hF1_slow j hle
  obtain ⟨speedR, hspR_pos, hspR_bounds, _, hround_cost⟩ :=
    lemma_round_speeds inst hm hrelN hκ0 hact_spec
  let costR : S → Fin m → ℝ := fun s j ↦ baseCostN s / speedR j
  have hF1_costR := hround_cost avail havail F1 hF1_sub hF1_zero_out
  -- Step 4: Group `active` machines by distinct rounded speeds `vals = active.image speedR`.
  let vals : Finset ℝ := active.image speedR
  set t : ℕ := vals.card
  let eV : Fin t ≃ { v // v ∈ vals } := (Fintype.equivFinOfCardEq (Fintype.card_coe vals)).symm
  let v : Fin t → ℝ := fun p ↦ (eV p).1
  let grp : Fin t → Finset (Fin m) := fun p ↦ active.filter fun j ↦ speedR j = v p
  have hgrp_ne : ∀ p : Fin t, (grp p).Nonempty := by
    intro p
    obtain ⟨j, hj, hjv⟩ := Finset.mem_image.mp (eV p).2
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjv⟩⟩
  have hv_pos : ∀ p : Fin t, 0 < v p := by
    intro p
    obtain ⟨j, hj⟩ := hgrp_ne p
    have hsp := (Finset.mem_filter.mp hj).2
    rw [← hsp]; exact hspR_pos j
  have hgrp_sub : ∀ p : Fin t, grp p ⊆ active := fun _ ↦ Finset.filter_subset _ _
  -- Step 5: Construct the `t`-machine auxiliary `PMCInstance` with budget `B_p = |grp p| * B`.
  set Bstar : ℝ := assignmentCost costR F1
  have hF1_cost_pos : 0 < assignmentCost inst.cost F1 :=
    assignmentCost_pos (fun j s hs ↦ inst.cost_pos s (havail (hF1_sub j hs)) j) hF1_ne
  have hBstar_pos : 0 < Bstar := lt_of_lt_of_le hF1_cost_pos hF1_costR.1
  set B : ℝ := (1 + κ) * Bstar
  have hB_pos : 0 < B := mul_pos (by linarith) hBstar_pos
  have hB_ge : Bstar ≤ B := by nlinarith
  let pmcCost : S → Fin t → ℝ := fun s p ↦
    if baseCostN s / v p ≤ B then baseCostN s / v p
    else (1 + κ) * (((grp p).card : ℝ) * B) + 1
  let pmcInst : PMCInstance U S t := {
    elems := R
    family := avail
    sets := fun s ↦ inst.sets s ∩ R
    cost := pmcCost
    budget := fun p ↦ ((grp p).card : ℝ) * B
    sets_subset := fun _ _ ↦ Finset.inter_subset_right
    cost_nonneg := fun s hs p ↦ by
      dsimp only [pmcCost]
      split_ifs
      · exact div_nonneg (hrelN_raw.2.1 s (havail hs)).le (hv_pos p).le
      · positivity
    budget_pos := fun p ↦ mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr (hgrp_ne p))) hB_pos
  }
  -- Lift `F1` to a feasible `PMC` assignment `F1grp` for `pmcInst`.
  let F1grp : Assignment S t := fun p ↦ (grp p).biUnion F1
  have hF1grp_feas : IsFeasiblePMC pmcInst 1 F1grp := by
    rw [isFeasiblePMC_iff]
    refine ⟨fun p ↦ Finset.biUnion_subset.mpr fun j _ ↦ hF1_sub j, fun p ↦ ?_⟩
    rw [one_mul, machineCost_eq_sum]
    have hcheap : ∀ s ∈ F1grp p, pmcInst.cost s p = baseCostN s / v p := by
      intro s hs
      obtain ⟨j, hj, hsj⟩ := Finset.mem_biUnion.mp hs
      have hjv : speedR j = v p := (Finset.mem_filter.mp hj).2
      have hcost_leB : baseCostN s / v p ≤ B := by
        rw [← hjv]
        have h1 : costR s j ≤ machineCost costR F1 j := by
          rw [machineCost_eq_sum]
          exact Finset.single_le_sum
            (fun s' hs' ↦
              div_nonneg (hrelN_raw.2.1 s' (havail (hF1_sub j hs'))).le (hspR_pos j).le)
            hsj
        exact h1.trans ((machineCost_le_assignmentCost costR F1 j).trans hB_ge)
      dsimp only [pmcInst, pmcCost]
      exact ite_eq_left hcost_leB
    rw [Finset.sum_congr rfl hcheap]
    have hbi : ∑ s ∈ F1grp p, baseCostN s / v p ≤ ∑ j ∈ grp p, ∑ s ∈ F1 j, baseCostN s / v p :=
      sum_biUnion_le_sum_of_nonneg fun j _ s hs ↦
        div_nonneg (hrelN_raw.2.1 s (havail (hF1_sub j hs))).le (hv_pos p).le
    refine hbi.trans ?_
    have hj_le : ∀ j ∈ grp p, ∑ s ∈ F1 j, baseCostN s / v p ≤ B := fun j hj ↦ by
      have hjv : speedR j = v p := (Finset.mem_filter.mp hj).2
      have heq : ∑ s ∈ F1 j, baseCostN s / v p = machineCost costR F1 j := by
        rw [machineCost_eq_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by dsimp only [costR]; rw [hjv]
      rw [heq]
      exact (machineCost_le_assignmentCost costR F1 j).trans hB_ge
    exact (Finset.sum_le_sum hj_le).trans (by rw [Finset.sum_const, nsmul_eq_mul])
  have hF1grp_cov : assignmentCoverage pmcInst.sets F1grp R =
      assignmentCoverage inst.sets F1 R := by
    ext u
    simp only [mem_assignmentCoverage, pmcInst, Finset.mem_inter]
    refine and_congr_left fun huR ↦ ⟨?_, ?_⟩
    · rintro ⟨p, s, hs, hus, -⟩
      obtain ⟨j, -, hsj⟩ := Finset.mem_biUnion.mp hs
      exact ⟨j, s, hsj, hus⟩
    · rintro ⟨j, s, hsj, hus⟩
      by_cases hjact : j ∈ active
      · let p : Fin t := eV.symm ⟨speedR j, Finset.mem_image_of_mem speedR hjact⟩
        have hjp : j ∈ grp p := Finset.mem_filter.mpr ⟨hjact, by simp [v, p]⟩
        exact ⟨p, s, Finset.mem_biUnion.mpr ⟨j, hjp, hsj⟩, hus, huR⟩
      · rw [hF1_zero_out j hjact] at hsj
        exact (Finset.notMem_empty s hsj).elim
  have hopt_ge : (assignmentCoverage inst.sets Fopt R).card ≤ pmcOpt pmcInst := by
    rw [← hF1_cov, ← hF1grp_cov]
    exact le_pmcOpt hF1grp_feas
  -- Step 6: Run `proposition_pmc_approx_fpt` with `ε = κ` and `μ = κ`.
  obtain ⟨C, hC_feas, hC_cov⟩ := proposition_pmc_approx_fpt pmcInst hκ0 hκ1 hκ0
  rw [isFeasiblePMC_iff] at hC_feas
  have hC_cheap : ∀ p : Fin t, ∀ s ∈ C p, baseCostN s / v p ≤ B := by
    intro p s hs
    by_contra hgt
    push Not at hgt
    have hcost_s : pmcInst.cost s p = (1 + κ) * pmcInst.budget p + 1 := by
      dsimp only [pmcInst, pmcCost]
      exact ite_eq_right (not_le.mpr hgt)
    have hle_bud := hC_feas.2 p
    have hsingle : pmcInst.cost s p ≤ machineCost pmcInst.cost C p := by
      rw [machineCost_eq_sum]
      exact Finset.single_le_sum (fun s' hs' ↦ pmcInst.cost_nonneg s' (hC_feas.1 p hs') p) hs
    linarith
  have hC_sum : ∀ p : Fin t, ∑ s ∈ C p, baseCostN s / v p ≤
      ((grp p).card : ℝ) * ((1 + κ) * B) := by
    intro p
    have heq : ∑ s ∈ C p, baseCostN s / v p = machineCost pmcInst.cost C p := by
      rw [machineCost_eq_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      dsimp only [pmcInst, pmcCost]
      exact (ite_eq_left (hC_cheap p s hs)).symm
    rw [heq]
    have hle := hC_feas.2 p
    dsimp only [pmcInst] at hle
    linarith
  -- Step 7: Handle empty `C` vs nonempty `C` (distribute each `C p` across `grp p`).
  by_cases hCne : C.Nonempty
  · have hdist : ∀ p : Fin t, ∃ Fp : Assignment S (grp p).card,
        (∀ q, Fp q ⊆ C p) ∧
        (Finset.univ.biUnion Fp = C p) ∧
        (∀ q, ∑ s ∈ Fp q, baseCostN s / v p ≤ 2 * ((1 + κ) * B)) := fun p ↦
      distribute_identical_le_two_budget (Finset.card_pos.mpr (hgrp_ne p)) (C p)
        (fun s ↦ baseCostN s / v p) (by positivity)
        (fun s hs ↦ div_nonneg (hrelN_raw.2.1 s (havail (hC_feas.1 p hs))).le (hv_pos p).le)
        (fun s hs ↦ (hC_cheap p s hs).trans (by nlinarith))
        (hC_sum p)
    choose Fp hFp_sub hFp_union hFp_load using hdist
    let eG : ∀ p : Fin t, Fin (grp p).card ≃ { j // j ∈ grp p } := fun p ↦
      (Fintype.equivFinOfCardEq (Fintype.card_coe (grp p))).symm
    let Fout : Assignment S m := fun j ↦
      if hj : j ∈ active then
        let p : Fin t := eV.symm ⟨speedR j, Finset.mem_image_of_mem speedR hj⟩
        have hjp : j ∈ grp p := Finset.mem_filter.mpr ⟨hj, by simp [v, p]⟩
        Fp p ((eG p).symm ⟨j, hjp⟩)
      else ∅
    have hFout_at : ∀ (p : Fin t) (j : Fin m) (hj : j ∈ grp p),
        Fout j = Fp p ((eG p).symm ⟨j, hj⟩) := by
      intro p j hj
      have hjact : j ∈ active := hgrp_sub p hj
      have hjv : speedR j = v p := (Finset.mem_filter.mp hj).2
      have hp_eq : eV.symm ⟨speedR j, Finset.mem_image_of_mem speedR hjact⟩ = p := by
        apply eV.injective
        apply Subtype.ext
        simpa [v] using hjv
      dsimp only [Fout]
      rw [dite_eq_left hjact]
      generalize_proofs hmem hjp
      revert hjp
      rw [hp_eq]
      intro _
      rfl
    have hFout_sub : ∀ j, Fout j ⊆ avail := by
      intro j
      dsimp only [Fout]
      split_ifs with hj
      · exact (hFp_sub _ _).trans (hC_feas.1 _)
      · exact Finset.empty_subset _
    have hFout_ne : Fout.Nonempty := by
      obtain ⟨p, s, hs⟩ := assignment_nonempty_iff.mp hCne
      rw [← hFp_union p, Finset.mem_biUnion] at hs
      obtain ⟨q, -, hsq⟩ := hs
      let j := (eG p q).1
      have hj : j ∈ grp p := (eG p q).2
      refine assignment_nonempty_iff.mpr ⟨j, ⟨s, ?_⟩⟩
      rw [hFout_at p j hj]
      simpa [j] using hsq
    have hFout_cov : assignmentCoverage inst.sets Fout R =
        assignmentCoverage pmcInst.sets C R := by
      ext u
      simp only [mem_assignmentCoverage, pmcInst, Finset.mem_inter]
      refine and_congr_left fun huR ↦ ⟨?_, ?_⟩
      · rintro ⟨j, s, hs, hus⟩
        by_cases hj : j ∈ active
        · let p : Fin t := eV.symm ⟨speedR j, Finset.mem_image_of_mem speedR hj⟩
          have hjp : j ∈ grp p := Finset.mem_filter.mpr ⟨hj, by simp [v, p]⟩
          rw [hFout_at p j hjp] at hs
          exact ⟨p, s, hFp_sub p _ hs, hus, huR⟩
        · dsimp only [Fout] at hs
          rw [dite_eq_right hj] at hs
          exact (Finset.notMem_empty s hs).elim
      · rintro ⟨p, s, hs, hus, -⟩
        rw [← hFp_union p, Finset.mem_biUnion] at hs
        obtain ⟨q, -, hsq⟩ := hs
        let j := (eG p q).1
        have hj : j ∈ grp p := (eG p q).2
        refine ⟨j, s, ?_, hus⟩
        rw [hFout_at p j hj]
        simpa [j] using hsq
    have hFout_cost : assignmentCost inst.cost Fout ≤
        2 * (1 + κ) ^ 4 * assignmentCost inst.cost Fopt := by
      rw [assignmentCost_le_iff hm]
      intro j
      by_cases hj : j ∈ active
      · let p : Fin t := eV.symm ⟨speedR j, Finset.mem_image_of_mem speedR hj⟩
        have hjp : j ∈ grp p := Finset.mem_filter.mpr ⟨hj, by simp [v, p]⟩
        have hjv : speedR j = v p := (Finset.mem_filter.mp hjp).2
        have hsp_le : v p ≤ speedN j := hjv ▸ (hspR_bounds j hj).1
        rw [machineCost_eq_sum, hFout_at p j hjp]
        have hle1 : ∑ s ∈ Fp p ((eG p).symm ⟨j, hjp⟩), inst.cost s j ≤
            ∑ s ∈ Fp p ((eG p).symm ⟨j, hjp⟩), baseCostN s / v p := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          have hs_fam : s ∈ inst.family := havail (hC_feas.1 p (hFp_sub p _ hs))
          rw [hrelN_raw.2.2 s hs_fam j]
          exact div_le_div_of_nonneg_left (hrelN_raw.2.1 s hs_fam).le (hv_pos p) hsp_le
        have hle2 : ∑ s ∈ Fp p ((eG p).symm ⟨j, hjp⟩), baseCostN s / v p ≤
            2 * ((1 + κ) * B) := hFp_load p _
        have hB_bound : B ≤ (1 + κ) ^ 3 * assignmentCost inst.cost Fopt := by
          calc B = (1 + κ) * Bstar := rfl
            _ ≤ (1 + κ) * ((1 + κ) * assignmentCost inst.cost F1) :=
                mul_le_mul_of_nonneg_left hF1_costR.2 (by linarith)
            _ ≤ (1 + κ) * ((1 + κ) * ((1 + κ) * assignmentCost inst.cost Fopt)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hF1_cost (by linarith)) (by linarith)
            _ = (1 + κ) ^ 3 * assignmentCost inst.cost Fopt := by ring
        calc ∑ s ∈ Fp p ((eG p).symm ⟨j, hjp⟩), inst.cost s j
            ≤ 2 * ((1 + κ) * B) := hle1.trans hle2
          _ ≤ 2 * ((1 + κ) * ((1 + κ) ^ 3 * assignmentCost inst.cost Fopt)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB_bound (by linarith))
                (by norm_num)
          _ = 2 * (1 + κ) ^ 4 * assignmentCost inst.cost Fopt := by ring
      · rw [machineCost_eq_sum]
        dsimp only [Fout]
        rw [dite_eq_right hj, Finset.sum_empty]
        have hopt_nn : 0 ≤ assignmentCost inst.cost Fopt :=
          assignmentCost_nonneg fun k s hs ↦ (inst.cost_pos s (havail (hFopt_sub k hs)) k).le
        positivity
    have hFout_cost_pos : 0 < assignmentCost inst.cost Fout :=
      assignmentCost_pos (fun j s hs ↦ inst.cost_pos s (havail (hFout_sub j hs)) j) hFout_ne
    have hFopt_cost_pos : 0 < assignmentCost inst.cost Fopt :=
      assignmentCost_pos (fun j s hs ↦ inst.cost_pos s (havail (hFopt_sub j hs)) j) hFopt_ne
    have halg : (Real.exp 1 - 1) / (2 * Real.exp 1 + ε * (Real.exp 1 - 1)) ≤
        ((1 - κ) * (1 - Real.exp (-1))) / (2 * (1 + κ) ^ 4) := by
      have h1 : (Real.exp 1 - 1) / (2 * Real.exp 1 + ε * (Real.exp 1 - 1)) =
          (1 - Real.exp (-1)) / (2 * (1 + δ)) := by
        dsimp only [δ]
        rw [Real.exp_neg]
        have hden : 2 * Real.exp 1 + ε * (Real.exp 1 - 1) ≠ 0 := by positivity
        field_simp [hepos.ne', hden]
      rw [h1]
      have h1e_nn : 0 ≤ 1 - Real.exp (-1) := by
        have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith
      have h2 : ((1 - κ) * (1 - Real.exp (-1))) / (2 * (1 + κ) ^ 4) =
          (1 - Real.exp (-1)) / (2 * ((1 + κ) ^ 4 / (1 - κ))) := by
        field_simp [(sub_pos.mpr hκ1).ne']
      rw [h2]
      exact div_le_div_of_nonneg_left h1e_nn (by positivity)
        (mul_le_mul_of_nonneg_left hκ4 (by norm_num))
    refine ⟨Fout, hFout_sub, hFout_ne, fun G hGsub hGne ↦ ?_⟩
    have hratio_nn : 0 ≤ (Real.exp 1 - 1) / (2 * Real.exp 1 + ε * (Real.exp 1 - 1)) := by
      positivity
    refine (mul_le_mul_of_nonneg_left (hFopt_opt G hGsub hGne) hratio_nn).trans ?_
    have hdens_nn : 0 ≤ density inst.sets inst.cost Fopt R :=
      density_nonneg fun j s hs ↦ (inst.cost_pos s (havail (hFopt_sub j hs)) j).le
    refine (mul_le_mul_of_nonneg_right halg hdens_nn).trans ?_
    rw [density_eq_div, density_eq_div, hFout_cov]
    have hcov_chain : (1 - κ) * (1 - Real.exp (-1)) *
        ((assignmentCoverage inst.sets Fopt R).card : ℝ) ≤
        ((assignmentCoverage pmcInst.sets C R).card : ℝ) := by
      have hcoeff : 0 ≤ (1 - κ) * (1 - Real.exp (-1)) := by
        have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
        exact mul_nonneg (by linarith) (by linarith)
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hopt_ge) hcoeff).trans hC_cov
    calc (((1 - κ) * (1 - Real.exp (-1))) / (2 * (1 + κ) ^ 4)) *
            (((assignmentCoverage inst.sets Fopt R).card : ℝ) / assignmentCost inst.cost Fopt)
        = ((1 - κ) * (1 - Real.exp (-1)) *
            ((assignmentCoverage inst.sets Fopt R).card : ℝ)) /
            (2 * (1 + κ) ^ 4 * assignmentCost inst.cost Fopt) := by
          rw [div_mul_div_comm]
      _ ≤ ((assignmentCoverage pmcInst.sets C R).card : ℝ) /
            (2 * (1 + κ) ^ 4 * assignmentCost inst.cost Fopt) :=
          div_le_div_of_nonneg_right hcov_chain (by positivity)
      _ ≤ ((assignmentCoverage pmcInst.sets C R).card : ℝ) / assignmentCost inst.cost Fout :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hFout_cost_pos hFout_cost
  · have hC_emp : ∀ p : Fin t, C p = ∅ := fun p ↦
      Finset.not_nonempty_iff_eq_empty.mp fun h ↦ hCne (assignment_nonempty_iff.mpr ⟨p, h⟩)
    have hC_cov0 : (assignmentCoverage pmcInst.sets C R).card = 0 := by
      have hEq : assignmentCoverage pmcInst.sets C R = ∅ := by
        ext u; simp [mem_assignmentCoverage, hC_emp]
      simp [hEq]
    rw [hC_cov0, Nat.cast_zero] at hC_cov
    have hcoeff_pos : 0 < (1 - κ) * (1 - Real.exp (-1)) := by
      have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      exact mul_pos (by linarith) (by linarith)
    have hopt0_r : (pmcOpt pmcInst : ℝ) ≤ 0 := nonpos_of_mul_nonpos_right hC_cov hcoeff_pos
    have hopt0 : pmcOpt pmcInst = 0 := by
      have : (pmcOpt pmcInst : ℝ) = 0 := le_antisymm hopt0_r (Nat.cast_nonneg _)
      exact_mod_cast this
    have hFopt_cov0 : (assignmentCoverage inst.sets Fopt R).card = 0 :=
      Nat.eq_zero_of_le_zero (hopt0 ▸ hopt_ge)
    refine ⟨Fopt, hFopt_sub, hFopt_ne, fun G hGsub hGne ↦ ?_⟩
    have hdens0 : density inst.sets inst.cost Fopt R = 0 := by
      rw [density_eq_div, hFopt_cov0]; simp
    have hratio_nn : 0 ≤ (Real.exp 1 - 1) / (2 * Real.exp 1 + ε * (Real.exp 1 - 1)) := by
      positivity
    have hG_le0 : density inst.sets inst.cost G R ≤ 0 := hdens0 ▸ hFopt_opt G hGsub hGne
    rw [hdens0]
    exact mul_nonpos_of_nonneg_of_nonpos hratio_nn hG_le0

end RelatedMachinesPDS

/-! ## Section 4.3: Unrelated Machines `PDS` (`main.tex:292-301`) -/

section UnrelatedMachinesPDS

variable {U S : Type*} [DecidableEq U] {m : ℕ}

/-- Explicit `Ω(log log m / log m)` approximation ratio achieved by Theorem 4.6 for `PDS` on `m`
unrelated machines: `(1 - 1/e) / (4 * pmcPolySlack m)`. -/
noncomputable def pdsUnrelatedRatio (m : ℕ) : ℝ :=
  (1 - Real.exp (-1)) / (4 * pmcPolySlack m)

theorem pdsUnrelatedRatio_pos (m : ℕ) : 0 < pdsUnrelatedRatio m := by
  unfold pdsUnrelatedRatio
  have h1 : 0 < 1 - Real.exp (-1) := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith
  have h2 : 0 < pmcPolySlack m := pmcPolySlack_pos m
  positivity

/-- Asymptotic lower bound `pdsUnrelatedRatio m = Ω(log log m / log m)` for all `m ≥ 3`. -/
theorem pdsUnrelatedRatio_omega :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 3 ≤ m →
      c * (Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ)) ≤ pdsUnrelatedRatio m := by
  have h1e : 0 < 1 - Real.exp (-1) := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith
  refine ⟨(1 - Real.exp (-1)) / 20, by positivity, fun m hm ↦ ?_⟩
  unfold pdsUnrelatedRatio
  rw [pmcPolySlack_of_ge_three hm]
  have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set x := Real.log (m : ℝ)
  have hx_gt1 : 1 < x := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))
  have hu_pos : 0 < Real.log x := Real.log_pos hx_gt1
  have hu_lt : Real.log x < x :=
    lt_of_le_of_lt (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
  have hdiv_gt : 1 < x / Real.log x := (one_lt_div hu_pos).mpr hu_lt
  have hslack_le : 1 + 4 * x / Real.log x ≤ 5 * (x / Real.log x) := by
    rw [mul_div_assoc]; linarith
  have hden_pos : 0 < 4 * (1 + 4 * x / Real.log x) := by positivity
  calc ((1 - Real.exp (-1)) / 20) * (Real.log x / x)
      = (1 - Real.exp (-1)) / (20 * (x / Real.log x)) := by
        field_simp [hu_pos.ne', (by linarith : x ≠ 0)]
    _ ≤ (1 - Real.exp (-1)) / (4 * (1 + 4 * x / Real.log x)) :=
        div_le_div_of_nonneg_left h1e.le hden_pos (by linarith)

/-- **Theorem 4.6 (`main.tex:296-301`, Proposition 3.3(4))**:
For `PDS` on unrelated machines, guessing `B = 2 * B*` and invoking `proposition_pmc_approx_poly`
at `ε = 1 / 2` yields an assignment achieving approximation ratio `pdsUnrelatedRatio m`
(`= Ω(log log m / log m)` by `pdsUnrelatedRatio_omega`). -/
theorem theorem_pds_unrelated_approx (inst : PMSSCInstance U S m) (hm : 0 < m)
    {R : Finset U} (hRne : R.Nonempty) {avail : Finset S} (havail : avail ⊆ inst.family)
    (hcov : ∀ u ∈ R, ∃ s ∈ avail, u ∈ inst.sets s) :
    ∃ F : Assignment S m, (∀ j, F j ⊆ avail) ∧ F.Nonempty ∧
      ∀ G : Assignment S m, (∀ j, G j ⊆ avail) → G.Nonempty →
        pdsUnrelatedRatio m * density inst.sets inst.cost G R ≤
          density inst.sets inst.cost F R := by
  classical
  obtain ⟨Fopt, hFopt_sub, hFopt_ne, hFopt_opt⟩ :=
    exists_opt_pds_assignment inst hm hRne havail hcov
  set Bstar : ℝ := assignmentCost inst.cost Fopt
  have hBstar_pos : 0 < Bstar :=
    assignmentCost_pos (fun j s hs ↦ inst.cost_pos s (havail (hFopt_sub j hs)) j) hFopt_ne
  set B : ℝ := 2 * Bstar
  have hB_pos : 0 < B := by positivity
  let pmcInst : PMCInstance U S m := {
    elems := R
    family := avail
    sets := fun s ↦ inst.sets s ∩ R
    cost := inst.cost
    budget := fun _ ↦ B
    sets_subset := fun _ _ ↦ Finset.inter_subset_right
    cost_nonneg := fun s hs j ↦ (inst.cost_pos s (havail hs) j).le
    budget_pos := fun _ ↦ hB_pos
  }
  have hFopt_feas : IsFeasiblePMC pmcInst 1 Fopt := by
    rw [isFeasiblePMC_iff]
    refine ⟨hFopt_sub, fun j ↦ ?_⟩
    dsimp only [pmcInst]
    rw [one_mul]
    exact (machineCost_le_assignmentCost inst.cost Fopt j).trans (by dsimp only [B]; linarith)
  have hFopt_cov_eq : assignmentCoverage pmcInst.sets Fopt R =
      assignmentCoverage inst.sets Fopt R := by
    ext u
    simp only [mem_assignmentCoverage, pmcInst, Finset.mem_inter]
    tauto
  have hopt_ge : (assignmentCoverage inst.sets Fopt R).card ≤ pmcOpt pmcInst := by
    rw [← hFopt_cov_eq]
    exact le_pmcOpt hFopt_feas
  obtain ⟨F, hF_feas, hF_cov⟩ := proposition_pmc_approx_poly pmcInst (ε := 1 / 2)
    (by norm_num) (by norm_num)
  rw [isFeasiblePMC_iff] at hF_feas
  have hF_cov_eq : assignmentCoverage pmcInst.sets F R = assignmentCoverage inst.sets F R := by
    ext u
    simp only [mem_assignmentCoverage, pmcInst, Finset.mem_inter]
    tauto
  rw [hF_cov_eq] at hF_cov
  by_cases hFne : F.Nonempty
  · have hF_cost : assignmentCost inst.cost F ≤ pmcPolySlack m * B := by
      rw [assignmentCost_le_iff hm]
      exact fun j ↦ hF_feas.2 j
    have hF_cost_pos : 0 < assignmentCost inst.cost F :=
      assignmentCost_pos (fun j s hs ↦ inst.cost_pos s (havail (hF_feas.1 j hs)) j) hFne
    refine ⟨F, hF_feas.1, hFne, fun G hGsub hGne ↦ ?_⟩
    refine (mul_le_mul_of_nonneg_left (hFopt_opt G hGsub hGne)
      (pdsUnrelatedRatio_pos m).le).trans ?_
    rw [density_eq_div, density_eq_div]
    have h1e_nn : 0 ≤ 1 - Real.exp (-1) := by
      have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith
    have hcov_chain : (1 - 1 / 2 : ℝ) * (1 - Real.exp (-1)) *
        ((assignmentCoverage inst.sets Fopt R).card : ℝ) ≤
        ((assignmentCoverage inst.sets F R).card : ℝ) :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hopt_ge) (by positivity)).trans hF_cov
    have hslack_pos : 0 < pmcPolySlack m := pmcPolySlack_pos m
    calc pdsUnrelatedRatio m *
            (((assignmentCoverage inst.sets Fopt R).card : ℝ) / Bstar)
        = ((1 - 1 / 2 : ℝ) * (1 - Real.exp (-1)) *
            ((assignmentCoverage inst.sets Fopt R).card : ℝ)) / (pmcPolySlack m * B) := by
          unfold pdsUnrelatedRatio
          dsimp only [B]
          field_simp [hBstar_pos.ne', hslack_pos.ne']
          ring
      _ ≤ ((assignmentCoverage inst.sets F R).card : ℝ) / (pmcPolySlack m * B) :=
          div_le_div_of_nonneg_right hcov_chain (by positivity)
      _ ≤ ((assignmentCoverage inst.sets F R).card : ℝ) / assignmentCost inst.cost F :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hF_cost_pos hF_cost
  · have hF_emp : ∀ j : Fin m, F j = ∅ := fun j ↦
      Finset.not_nonempty_iff_eq_empty.mp fun h ↦ hFne (assignment_nonempty_iff.mpr ⟨j, h⟩)
    have hF_cov0 : (assignmentCoverage inst.sets F R).card = 0 := by
      rw [assignmentCoverage_eq_empty_of_empty inst.sets F R hF_emp]; simp
    rw [hF_cov0, Nat.cast_zero] at hF_cov
    have hcoeff_pos : 0 < (1 - 1 / 2 : ℝ) * (1 - Real.exp (-1)) := by
      have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); positivity
    have hopt0_r : (pmcOpt pmcInst : ℝ) ≤ 0 := nonpos_of_mul_nonpos_right hF_cov hcoeff_pos
    have hopt0 : pmcOpt pmcInst = 0 := by
      have : (pmcOpt pmcInst : ℝ) = 0 := le_antisymm hopt0_r (Nat.cast_nonneg _)
      exact_mod_cast this
    have hFopt_cov0 : (assignmentCoverage inst.sets Fopt R).card = 0 :=
      Nat.eq_zero_of_le_zero (hopt0 ▸ hopt_ge)
    refine ⟨Fopt, hFopt_sub, hFopt_ne, fun G hGsub hGne ↦ ?_⟩
    have hdens0 : density inst.sets inst.cost Fopt R = 0 := by
      rw [density_eq_div, hFopt_cov0]; simp
    have hG_le0 : density inst.sets inst.cost G R ≤ 0 := hdens0 ▸ hFopt_opt G hGsub hGne
    rw [hdens0]
    exact mul_nonpos_of_nonneg_of_nonpos (pdsUnrelatedRatio_pos m).le hG_le0

end UnrelatedMachinesPDS

/-! ## Proposition 3.3 (`prop:pds-approx`) and Corollary 3.4 (`main.tex:216-235`) -/

section Proposition33AndCorollary34

variable {U S : Type*} [DecidableEq U] {m : ℕ}

/-- `PDSApproxOracle` for unit-cost instances (`Proposition 3.3(1)`). -/
noncomputable def pdsOracle_unit_cost (inst : PMSSCInstance U S m) (hm : 0 < m)
    (hunit : inst.IsUnitCost) {ε : ℝ} (hε : 0 < ε) :
    PDSApproxOracle inst ((Real.exp 1 - 1) / (Real.exp 1 + ε * (Real.exp 1 - 1))) where
  alpha_pos := by
    have he1 : 1 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    positivity
  choose R avail _ hRne havail hcov :=
    Classical.choose (pds_unit_cost_approx inst hm hunit hε hRne havail hcov)
  choose_subset R avail _ hRne havail hcov :=
    (Classical.choose_spec (pds_unit_cost_approx inst hm hunit hε hRne havail hcov)).1
  choose_nonempty R avail _ hRne havail hcov :=
    (Classical.choose_spec (pds_unit_cost_approx inst hm hunit hε hRne havail hcov)).2.1
  choose_approx R avail _ hRne havail hcov :=
    (Classical.choose_spec (pds_unit_cost_approx inst hm hunit hε hRne havail hcov)).2.2

/-- `PDSApproxOracle` for identical-machine instances (`Proposition 3.3(2)`). -/
noncomputable def pdsOracle_identical (inst : PMSSCInstance U S m) (hm : 0 < m)
    {baseCost : S → ℝ} (hid : inst.IsIdenticalMachines baseCost) {ε : ℝ} (hε : 0 < ε) :
    PDSApproxOracle inst ((Real.exp 1 - 1) / (2 * Real.exp 1 + ε * (Real.exp 1 - 1))) where
  alpha_pos := by
    have he1 : 1 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    positivity
  choose R avail _ hRne havail hcov :=
    Classical.choose (theorem_pds_identical_approx inst hm hid hε hRne havail hcov)
  choose_subset R avail _ hRne havail hcov :=
    (Classical.choose_spec (theorem_pds_identical_approx inst hm hid hε hRne havail hcov)).1
  choose_nonempty R avail _ hRne havail hcov :=
    (Classical.choose_spec (theorem_pds_identical_approx inst hm hid hε hRne havail hcov)).2.1
  choose_approx R avail _ hRne havail hcov :=
    (Classical.choose_spec (theorem_pds_identical_approx inst hm hid hε hRne havail hcov)).2.2

/-- `PDSApproxOracle` for related-machine instances (`Proposition 3.3(3)`). -/
noncomputable def pdsOracle_related (inst : PMSSCInstance U S m) (hm : 0 < m)
    {baseCost : S → ℝ} {speed : Fin m → ℝ} (hrel : inst.IsRelatedMachines baseCost speed)
    {ε : ℝ} (hε : 0 < ε) :
    PDSApproxOracle inst ((Real.exp 1 - 1) / (2 * Real.exp 1 + ε * (Real.exp 1 - 1))) where
  alpha_pos := by
    have he1 : 1 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    positivity
  choose R avail _ hRne havail hcov :=
    Classical.choose (lemma_pds_related_approx inst hm hrel hε hRne havail hcov)
  choose_subset R avail _ hRne havail hcov :=
    (Classical.choose_spec (lemma_pds_related_approx inst hm hrel hε hRne havail hcov)).1
  choose_nonempty R avail _ hRne havail hcov :=
    (Classical.choose_spec (lemma_pds_related_approx inst hm hrel hε hRne havail hcov)).2.1
  choose_approx R avail _ hRne havail hcov :=
    (Classical.choose_spec (lemma_pds_related_approx inst hm hrel hε hRne havail hcov)).2.2

/-- `PDSApproxOracle` for unrelated-machine instances (`Proposition 3.3(4)`). -/
noncomputable def pdsOracle_unrelated (inst : PMSSCInstance U S m) (hm : 0 < m) :
    PDSApproxOracle inst (pdsUnrelatedRatio m) where
  alpha_pos := pdsUnrelatedRatio_pos m
  choose _ _ _ hRne havail hcov :=
    Classical.choose (theorem_pds_unrelated_approx inst hm hRne havail hcov)
  choose_subset _ _ _ hRne havail hcov :=
    (Classical.choose_spec (theorem_pds_unrelated_approx inst hm hRne havail hcov)).1
  choose_nonempty _ _ _ hRne havail hcov :=
    (Classical.choose_spec (theorem_pds_unrelated_approx inst hm hRne havail hcov)).2.1
  choose_approx _ _ _ hRne havail hcov :=
    (Classical.choose_spec (theorem_pds_unrelated_approx inst hm hRne havail hcov)).2.2

/-- **Proposition 3.3 (`prop:pds-approx`, `main.tex:216-224`)**:
Existence of `PDSApproxOracle`s across all four machine regimes (unit cost, identical, related, and
unrelated with ratio `Ω(log log m / log m)`). -/
theorem proposition_pds_approx (inst : PMSSCInstance U S m) (hm : 0 < m) :
    (inst.IsUnitCost → ∀ ε > 0,
      Nonempty (PDSApproxOracle inst ((Real.exp 1 - 1) / (Real.exp 1 + ε * (Real.exp 1 - 1))))) ∧
    (∀ baseCost, inst.IsIdenticalMachines baseCost → ∀ ε > 0,
      Nonempty (PDSApproxOracle inst
        ((Real.exp 1 - 1) / (2 * Real.exp 1 + ε * (Real.exp 1 - 1))))) ∧
    (∀ baseCost speed, inst.IsRelatedMachines baseCost speed → ∀ ε > 0,
      Nonempty (PDSApproxOracle inst
        ((Real.exp 1 - 1) / (2 * Real.exp 1 + ε * (Real.exp 1 - 1))))) ∧
    Nonempty (PDSApproxOracle inst (pdsUnrelatedRatio m)) :=
  ⟨fun hunit _ hε ↦ ⟨pdsOracle_unit_cost inst hm hunit hε⟩,
   fun _ hid _ hε ↦ ⟨pdsOracle_identical inst hm hid hε⟩,
   fun _ _ hrel _ hε ↦ ⟨pdsOracle_related inst hm hrel hε⟩,
   ⟨pdsOracle_unrelated inst hm⟩⟩

/-- Numerical bound `4e / (e - 1) < 6.33` (`main.tex:230`). -/
theorem four_mul_exp_div_lt : 4 * Real.exp 1 / (Real.exp 1 - 1) < 6.33 := by
  have he := Real.exp_one_gt_d9
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- Numerical bound `8e / (e - 1) < 12.66` (`main.tex:231-232`). -/
theorem eight_mul_exp_div_lt : 8 * Real.exp 1 / (Real.exp 1 - 1) < 12.66 := by
  have h := four_mul_exp_div_lt
  rw [show 8 * Real.exp 1 / (Real.exp 1 - 1) = 2 * (4 * Real.exp 1 / (Real.exp 1 - 1)) by ring]
  linarith

/-- **Corollary 3.4(1) (`main.tex:230`)**: `(4e / (e - 1) + ε)`-approximation for unit-cost `PMSSC`
for every `ε > 0` (and in particular `< 6.33` for small `ε`). -/
theorem corollary_pmssc_unit_cost (inst : PMSSCInstance U S m) (hm : 0 < m)
    (hunit : inst.IsUnitCost) (hcov : ∀ u ∈ inst.elems, ∃ s ∈ inst.family, u ∈ inst.sets s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ π : Schedule S m, IsFeasibleSchedule inst π ∧
      ∀ σ : Schedule S m, IsFeasibleSchedule inst σ →
        scheduleCost inst π ≤ (4 * Real.exp 1 / (Real.exp 1 - 1) + ε) * scheduleCost inst σ := by
  classical
  have hε4 : 0 < ε / 4 := by linarith
  have hres := theorem_pmssc_approx inst hm (pdsOracle_unit_cost inst hm hunit hε4) hcov
  refine ⟨_, hres.1, fun σ hσ ↦ ?_⟩
  have hbound := hres.2 σ hσ
  have he1 : 1 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hrat : 4 / ((Real.exp 1 - 1) / (Real.exp 1 + (ε / 4) * (Real.exp 1 - 1))) =
      4 * Real.exp 1 / (Real.exp 1 - 1) + ε := by
    field_simp [(sub_pos.mpr he1).ne']
  rwa [hrat] at hbound

/-- **Corollary 3.4(2) (`main.tex:231`)**: `(8e / (e - 1) + ε)`-approximation for identical-machine
`PMSSC` for every `ε > 0` (and in particular `< 12.66` for small `ε`). -/
theorem corollary_pmssc_identical (inst : PMSSCInstance U S m) (hm : 0 < m)
    {baseCost : S → ℝ} (hid : inst.IsIdenticalMachines baseCost)
    (hcov : ∀ u ∈ inst.elems, ∃ s ∈ inst.family, u ∈ inst.sets s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ π : Schedule S m, IsFeasibleSchedule inst π ∧
      ∀ σ : Schedule S m, IsFeasibleSchedule inst σ →
        scheduleCost inst π ≤ (8 * Real.exp 1 / (Real.exp 1 - 1) + ε) * scheduleCost inst σ := by
  classical
  have hε4 : 0 < ε / 4 := by linarith
  have hres := theorem_pmssc_approx inst hm (pdsOracle_identical inst hm hid hε4) hcov
  refine ⟨_, hres.1, fun σ hσ ↦ ?_⟩
  have hbound := hres.2 σ hσ
  have he1 : 1 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hrat : 4 / ((Real.exp 1 - 1) / (2 * Real.exp 1 + (ε / 4) * (Real.exp 1 - 1))) =
      8 * Real.exp 1 / (Real.exp 1 - 1) + ε := by
    field_simp [(sub_pos.mpr he1).ne']
    ring
  rwa [hrat] at hbound

/-- **Corollary 3.4(3) (`main.tex:232`)**: `(8e / (e - 1) + ε)`-approximation for related-machine
`PMSSC` for every `ε > 0` (and in particular `< 12.66` for small `ε`). -/
theorem corollary_pmssc_related (inst : PMSSCInstance U S m) (hm : 0 < m)
    {baseCost : S → ℝ} {speed : Fin m → ℝ} (hrel : inst.IsRelatedMachines baseCost speed)
    (hcov : ∀ u ∈ inst.elems, ∃ s ∈ inst.family, u ∈ inst.sets s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ π : Schedule S m, IsFeasibleSchedule inst π ∧
      ∀ σ : Schedule S m, IsFeasibleSchedule inst σ →
        scheduleCost inst π ≤ (8 * Real.exp 1 / (Real.exp 1 - 1) + ε) * scheduleCost inst σ := by
  classical
  have hε4 : 0 < ε / 4 := by linarith
  have hres := theorem_pmssc_approx inst hm (pdsOracle_related inst hm hrel hε4) hcov
  refine ⟨_, hres.1, fun σ hσ ↦ ?_⟩
  have hbound := hres.2 σ hσ
  have he1 : 1 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hrat : 4 / ((Real.exp 1 - 1) / (2 * Real.exp 1 + (ε / 4) * (Real.exp 1 - 1))) =
      8 * Real.exp 1 / (Real.exp 1 - 1) + ε := by
    field_simp [(sub_pos.mpr he1).ne']
    ring
  rwa [hrat] at hbound

/-- **Corollary 3.4(4) (`main.tex:233`)**: `O(log m / log log m)`-approximation for unrelated
machines (`4 / pdsUnrelatedRatio m`, with explicit asymptotic upper bound
`C * (log m / log log m)` for all `m ≥ 3`). -/
theorem corollary_pmssc_unrelated (inst : PMSSCInstance U S m) (hm : 0 < m)
    (hcov : ∀ u ∈ inst.elems, ∃ s ∈ inst.family, u ∈ inst.sets s) :
    ∃ π : Schedule S m, IsFeasibleSchedule inst π ∧
      ∀ σ : Schedule S m, IsFeasibleSchedule inst σ →
        scheduleCost inst π ≤ (4 / pdsUnrelatedRatio m) * scheduleCost inst σ := by
  classical
  have hres := theorem_pmssc_approx inst hm (pdsOracle_unrelated inst hm) hcov
  exact ⟨_, hres.1, hres.2⟩

/-- Explicit `O(log m / log log m)` asymptotic upper bound for Corollary 3.4(4). -/
theorem pmssc_unrelated_ratio_bigO :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 3 ≤ m →
      4 / pdsUnrelatedRatio m ≤ C * (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))) := by
  obtain ⟨c, hc, hω⟩ := pdsUnrelatedRatio_omega
  refine ⟨4 / c, by positivity, fun m hm ↦ ?_⟩
  have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set x := Real.log (m : ℝ)
  have hx_gt1 : 1 < x := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))
  have hu_pos : 0 < Real.log x := Real.log_pos hx_gt1
  have hlow := hω m hm
  have hlow_pos : 0 < c * (Real.log x / x) := by positivity
  calc 4 / pdsUnrelatedRatio m
      ≤ 4 / (c * (Real.log x / x)) := div_le_div_of_nonneg_left (by norm_num) hlow_pos hlow
    _ = (4 / c) * (x / Real.log x) := by
        field_simp [hc.ne', hu_pos.ne', (by linarith : x ≠ 0)]

/-- **Corollary 3.4 (`main.tex:227-235`)**:
Combined `PMSSC` approximation bounds across all four machine regimes, together with the numerical
inequalities `4e / (e - 1) < 6.33`, `8e / (e - 1) < 12.66`, and the `O(log m / log log m)`
asymptotic bound on unrelated machines. -/
theorem corollary_pmssc_approx (inst : PMSSCInstance U S m) (hm : 0 < m)
    (hcov : ∀ u ∈ inst.elems, ∃ s ∈ inst.family, u ∈ inst.sets s) :
    (inst.IsUnitCost → ∀ ε > 0,
      ∃ π : Schedule S m, IsFeasibleSchedule inst π ∧
        ∀ σ : Schedule S m, IsFeasibleSchedule inst σ →
          scheduleCost inst π ≤ (4 * Real.exp 1 / (Real.exp 1 - 1) + ε) * scheduleCost inst σ) ∧
    (∀ baseCost, inst.IsIdenticalMachines baseCost → ∀ ε > 0,
      ∃ π : Schedule S m, IsFeasibleSchedule inst π ∧
        ∀ σ : Schedule S m, IsFeasibleSchedule inst σ →
          scheduleCost inst π ≤ (8 * Real.exp 1 / (Real.exp 1 - 1) + ε) * scheduleCost inst σ) ∧
    (∀ baseCost speed, inst.IsRelatedMachines baseCost speed → ∀ ε > 0,
      ∃ π : Schedule S m, IsFeasibleSchedule inst π ∧
        ∀ σ : Schedule S m, IsFeasibleSchedule inst σ →
          scheduleCost inst π ≤ (8 * Real.exp 1 / (Real.exp 1 - 1) + ε) * scheduleCost inst σ) ∧
    (∃ π : Schedule S m, IsFeasibleSchedule inst π ∧
      ∀ σ : Schedule S m, IsFeasibleSchedule inst σ →
        scheduleCost inst π ≤ (4 / pdsUnrelatedRatio m) * scheduleCost inst σ) ∧
    4 * Real.exp 1 / (Real.exp 1 - 1) < 6.33 ∧
    8 * Real.exp 1 / (Real.exp 1 - 1) < 12.66 :=
  ⟨fun hunit _ hε ↦ corollary_pmssc_unit_cost inst hm hunit hcov hε,
   fun _ hid _ hε ↦ corollary_pmssc_identical inst hm hid hcov hε,
   fun _ _ hrel _ hε ↦ corollary_pmssc_related inst hm hrel hcov hε,
   corollary_pmssc_unrelated inst hm hcov,
   four_mul_exp_div_lt,
   eight_mul_exp_div_lt⟩

end Proposition33AndCorollary34

end Papers.arxiv_2604_11388
