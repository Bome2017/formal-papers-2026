module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keramat Hasani, Frank Werner, "Parallel
   Machine Scheduling with a Singler Server and Loading-Unloading Operations", arXiv:2608.12087,
   https://arxiv.org/abs/2608.12087. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Topology.Order.LiminfLimsup
public import Papers.arxiv_2608_12087.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Performance of List Scheduling and Longest Processing Time (LPT)

This module formalizes the general-$m$ list scheduling (LS) performance analysis and the longest
processing time (LPT) performance analysis for $P, S1 \mid s_j = t_j = 1, p_j \ge 1 \mid C_{\max}$
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_12087.machinePrefixJobs`, `machinePrefixCount`, `machinePrefixLoad`,
  `candLoadTime`, `machineIdleSlots`, `machineGapStart`: per-machine prefix counts $r_i$,
  machine loads $L_i$, candidate loading times $T_i = F_\ell(c_i)$, and machine idle-slot sets
  $\mathcal{W}_i$ together with $T_i = L_i + |\mathcal{W}_i|$ and inter-job gap decomposition.
- `Papers.arxiv_2608_12087.ls_chain_waiting_le`: per-machine waiting-slot bound
  $|\mathcal{W}_i| \le 4(h - r_i)$.
- `Papers.arxiv_2608_12087.IsCriticalJob`, `ls_critical_loadTime_le`,
  `ls_makespan_le_of_critical`: start-time and makespan bounds at a critical job $J_\ell$.
- `Papers.arxiv_2608_12087.ls_general_bound`, `ls_asymptotic_limsup_le`:
  the general LS bound $C_{\max}^{\mathrm{LS}} \le (4 - 3/m - 2(m-1)/(mn)) C^*$ and its
  asymptotic limit $4 - 3/m$.
- `Papers.arxiv_2608_12087.IsLPTOrder`, `IsLPTSchedule`, `IsGeneralLPTSchedule`,
  `lptSchedule`: LPT ordering, indexed and permutation-invariant LPT schedule predicates, and
  canonical deterministic LPT algorithm.
- `Papers.arxiv_2608_12087.lpt_general_bound`, `lpt_general_bound_unindexed`: the general LPT
  bound $C_{\max}^{\mathrm{LPT}} \le (3 - 2/m + (m-1)(m-2)/(mn)) C^*$ for $n \ge m \ge 3$.
- `Papers.arxiv_2608_12087.lpt_asymptotic_limsup_le`: asymptotic $\limsup$ bound $3 - 2/m$.
- `Papers.arxiv_2608_12087.lpt_three_bound`, `lpt_three_coeff_le_five_halves_iff`,
  `lpt_three_combined_bound`: three-machine specialization and comparison with $5/2$.

## Source correspondence

- , :
  `machinePrefixJobs`, `machinePrefixCount`, `machinePrefixLoad`, `candLoadTime`,
  `machineIdleSlots`, `machineGapStart`, `machineIdleSlots_eq_gap_biUnion`,
  `machineIdleSlots_gap_pairwiseDisjoint`,
  `candLoadTime_eq_machinePrefixLoad_add_card_machineIdleSlots`.
- : `ls_chain_waiting_le`.
- : `IsCriticalJob`, `ls_critical_loadTime_le`,
  `ls_makespan_le_of_critical`.
- : `ls_general_bound`, `ls_asymptotic_limsup_le`.
- : `IsLPTOrder`, `isLPTOrder_iff_antitone_execLen`, `IsLPTSchedule`,
  `IsGeneralLPTSchedule`, `lptSchedule`.
- : `lpt_general_bound`, `lpt_general_bound_unindexed`.
- : `lpt_bound_coeff_tendsto`, `lpt_asymptotic_limsup_le`.
- Remark on $m = 3$ (Section 7): `lpt_three_bound`, `lpt_three_coeff_le_five_halves_iff`,
  `five_halves_lt_lpt_three_coeff_at_three`, `lpt_three_combined_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12087

/-! ### 1. Machine-Sequence Estimates and Idle-Slot Waiting Bound -/

/-- Prefix jobs $j < h$ assigned to machine $i$ in schedule $\sigma$. -/
def machinePrefixJobs {m n : ℕ} (σ : Schedule m n) (h : ℕ) (i : Fin m) : Finset (Fin n) :=
  (prefixJobs n h).filter (fun j ↦ σ.machine j = i)

theorem machinePrefixJobs_def {m n : ℕ} (σ : Schedule m n) (h : ℕ) (i : Fin m) :
    machinePrefixJobs σ h i = (prefixJobs n h).filter (fun j ↦ σ.machine j = i) := by rfl

@[simp, grind =]
theorem mem_machinePrefixJobs {m n : ℕ} {σ : Schedule m n} {h : ℕ} {i : Fin m} {j : Fin n} :
    j ∈ machinePrefixJobs σ h i ↔ j.1 < h ∧ σ.machine j = i := by
  simp [machinePrefixJobs_def, mem_prefixJobs]

@[simp]
theorem machinePrefixJobs_zero {m n : ℕ} (σ : Schedule m n) (i : Fin m) :
    machinePrefixJobs σ 0 i = ∅ := by ext j; simp

theorem machinePrefixJobs_subset_prefixJobs {m n : ℕ} (σ : Schedule m n) (h : ℕ) (i : Fin m) :
    machinePrefixJobs σ h i ⊆ prefixJobs n h := Finset.filter_subset _ _

theorem machinePrefixJobs_mono {m n : ℕ} (σ : Schedule m n) {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂)
    (i : Fin m) : machinePrefixJobs σ h₁ i ⊆ machinePrefixJobs σ h₂ i :=
  Finset.filter_subset_filter _ (prefixJobs_mono hh)

/-- Number $r_i$ of prefix jobs $j < h$ assigned to machine $i$. -/
def machinePrefixCount {m n : ℕ} (σ : Schedule m n) (h : ℕ) (i : Fin m) : ℕ :=
  (machinePrefixJobs σ h i).card

theorem machinePrefixCount_def {m n : ℕ} (σ : Schedule m n) (h : ℕ) (i : Fin m) :
    machinePrefixCount σ h i = (machinePrefixJobs σ h i).card := by rfl

@[simp]
theorem machinePrefixCount_zero {m n : ℕ} (σ : Schedule m n) (i : Fin m) :
    machinePrefixCount σ 0 i = 0 := by simp [machinePrefixCount_def]

theorem machinePrefixCount_le_card_prefixJobs {m n : ℕ} (σ : Schedule m n) (h : ℕ)
    (i : Fin m) : machinePrefixCount σ h i ≤ (prefixJobs n h).card :=
  Finset.card_le_card (machinePrefixJobs_subset_prefixJobs σ h i)

theorem machinePrefixCount_le {m n : ℕ} (σ : Schedule m n) {h : ℕ} (hh : h ≤ n) (i : Fin m) :
    machinePrefixCount σ h i ≤ h := by
  simpa [card_prefixJobs_of_le hh] using machinePrefixCount_le_card_prefixJobs σ h i

theorem sum_machinePrefixCount {m n : ℕ} (σ : Schedule m n) (h : ℕ) :
    ∑ i : Fin m, machinePrefixCount σ h i = (prefixJobs n h).card := by
  simp only [machinePrefixCount_def, machinePrefixJobs_def]
  exact (Finset.card_eq_sum_card_fiberwise
    (fun j _ ↦ Finset.mem_univ (σ.machine j))).symm

theorem sum_machinePrefixCount_of_le {m n : ℕ} (σ : Schedule m n) {h : ℕ} (hh : h ≤ n) :
    ∑ i : Fin m, machinePrefixCount σ h i = h := by
  rw [sum_machinePrefixCount, card_prefixJobs_of_le hh]

/-- Total execution length $L_i = \sum_{j < h,\, M_j = i} e_j$ on machine $i$ in prefix $h$. -/
def machinePrefixLoad {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (h : ℕ) (i : Fin m) : ℕ :=
  ∑ j ∈ machinePrefixJobs σ h i, execLen p j

theorem machinePrefixLoad_def {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (h : ℕ) (i : Fin m) :
    machinePrefixLoad p σ h i = ∑ j ∈ machinePrefixJobs σ h i, execLen p j := by rfl

@[simp]
theorem machinePrefixLoad_zero {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (i : Fin m) :
    machinePrefixLoad p σ 0 i = 0 := by simp [machinePrefixLoad_def]

theorem sum_machinePrefixLoad {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (h : ℕ) :
    ∑ i : Fin m, machinePrefixLoad p σ h i = ∑ j ∈ prefixJobs n h, execLen p j := by
  simp only [machinePrefixLoad_def, machinePrefixJobs_def]
  exact Finset.sum_fiberwise_of_maps_to (fun j _ ↦ Finset.mem_univ (σ.machine j)) (execLen p)

/-- Candidate loading time $T_i = F_\ell(c_i)$ if job $\ell$ were assigned to machine $i$
immediately after the prefix of the first $\ell$ jobs. -/
def candLoadTime {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (ℓ : Fin n) (i : Fin m) : ℕ :=
  earliestFeasible (prefixBusySlots p σ ℓ.1) (offset p ℓ) (prefixMachineComp p σ ℓ.1 i)

theorem candLoadTime_def {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (ℓ : Fin n) (i : Fin m) :
    candLoadTime p σ ℓ i =
      earliestFeasible (prefixBusySlots p σ ℓ.1) (offset p ℓ) (prefixMachineComp p σ ℓ.1 i) := by
  rfl

theorem prefixMachineComp_le_candLoadTime {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n)
    (ℓ : Fin n) (i : Fin m) : prefixMachineComp p σ ℓ.1 i ≤ candLoadTime p σ ℓ i :=
  le_earliestFeasible _ _ _

theorem loadTime_le_candLoadTime {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n} {ℓ : Fin n}
    (hσ : IsLSPrefix p σ (ℓ.1 + 1)) (i : Fin m) : σ.loadTime ℓ ≤ candLoadTime p σ ℓ i := by
  rw [hσ.loadTime_eq (Nat.lt_succ_self _), candLoadTime_def]
  exact earliestFeasible_mono (hσ.prefixMachineComp_le (Nat.lt_succ_self _) i)

/-- Idle slots $\mathcal{W}_i \subseteq [0, T_i)_{\mathbb{Z}}$ on machine $i$ prior to the
hypothetical loading of job $\ell$. -/
def machineIdleSlots {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (ℓ : Fin n) (i : Fin m) :
    Finset ℕ :=
  (Finset.range (candLoadTime p σ ℓ i)).filter
    (fun t ↦ ∀ j ∈ machinePrefixJobs σ ℓ.1 i, t ∉ Finset.Ico (σ.loadTime j) (compTime p σ j))

theorem machineIdleSlots_def {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (ℓ : Fin n) (i : Fin m) :
    machineIdleSlots p σ ℓ i =
      (Finset.range (candLoadTime p σ ℓ i)).filter
        (fun t ↦ ∀ j ∈ machinePrefixJobs σ ℓ.1 i,
          t ∉ Finset.Ico (σ.loadTime j) (compTime p σ j)) := by
  rfl

@[simp, grind =]
theorem mem_machineIdleSlots {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n} {ℓ : Fin n}
    {i : Fin m} {t : ℕ} :
    t ∈ machineIdleSlots p σ ℓ i ↔
      t < candLoadTime p σ ℓ i ∧
        ∀ j ∈ machinePrefixJobs σ ℓ.1 i, t ∉ Finset.Ico (σ.loadTime j) (compTime p σ j) := by
  simp [machineIdleSlots_def]

/-- In an LS prefix, $T_i = L_i + |\mathcal{W}_i|$ on every machine $i$. -/
theorem candLoadTime_eq_machinePrefixLoad_add_card_machineIdleSlots {m n : ℕ} {p : Fin n → ℕ}
    {σ : Schedule m n} {ℓ : Fin n} (hσ : IsLSPrefix p σ ℓ.1) (i : Fin m) :
    candLoadTime p σ ℓ i = machinePrefixLoad p σ ℓ.1 i + (machineIdleSlots p σ ℓ i).card := by
  classical
  let S := machinePrefixJobs σ ℓ.1 i
  let act : Finset ℕ := S.biUnion (fun j ↦ Finset.Ico (σ.loadTime j) (compTime p σ j))
  have hsub : act ⊆ Finset.range (candLoadTime p σ ℓ i) := by
    intro t ht
    obtain ⟨j, hj, hjt⟩ := Finset.mem_biUnion.mp ht
    rw [mem_machinePrefixJobs] at hj
    rw [Finset.mem_range]
    exact (Finset.mem_Ico.mp hjt).2.trans_le
      ((compTime_le_prefixMachineComp p σ hj.1 hj.2).trans
        (prefixMachineComp_le_candLoadTime p σ ℓ i))
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin n))
      (fun j ↦ Finset.Ico (σ.loadTime j) (compTime p σ j)) := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Finset.mem_coe, mem_machinePrefixJobs] at hj₁ hj₂
    exact hσ.disjoint_Ico hj₁.1 hj₂.1 hne (hj₁.2.trans hj₂.2.symm)
  have hcard_act : act.card = machinePrefixLoad p σ ℓ.1 i := by
    rw [Finset.card_biUnion hdisj, machinePrefixLoad_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.card_Ico, compTime_def]; omega
  have hidle_eq : machineIdleSlots p σ ℓ i = (Finset.range (candLoadTime p σ ℓ i)) \ act := by
    ext t
    simp only [mem_machineIdleSlots, Finset.mem_sdiff, Finset.mem_range, act, Finset.mem_biUnion,
      not_exists, not_and, S]
  rw [hidle_eq, Finset.card_sdiff_of_subset hsub, hcard_act, Finset.card_range]
  have hle := Finset.card_le_card hsub
  rw [hcard_act, Finset.card_range] at hle
  omega

/-- Inter-job gap start time $C_{i, a - 1}$ (with $C_{i, 0} = 0$) along the ordered chain of
prefix jobs assigned to machine $i$. -/
def machineGapStart {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (ℓ : Fin n) (i : Fin m)
    (a : Fin (machinePrefixCount σ ℓ.1 i)) : ℕ :=
  let seq := (machinePrefixJobs σ ℓ.1 i).orderEmbOfFin (machinePrefixCount_def σ ℓ.1 i).symm
  if _ha : 0 < a.1 then
    compTime p σ (seq ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.2⟩)
  else 0

theorem machineGapStart_def {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (ℓ : Fin n) (i : Fin m)
    (a : Fin (machinePrefixCount σ ℓ.1 i)) :
    machineGapStart p σ ℓ i a =
      let seq := (machinePrefixJobs σ ℓ.1 i).orderEmbOfFin (machinePrefixCount_def σ ℓ.1 i).symm
      if _ha : 0 < a.1 then
        compTime p σ (seq ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.2⟩)
      else 0 := by
  rfl

/-- Decomposition of $\mathcal{W}_i$ into the union of inter-job gaps $[C_{i, a - 1}, S_{i, a})$
and the final waiting interval $[c_i, T_i)$. -/
theorem machineIdleSlots_eq_gap_biUnion {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n} {ℓ : Fin n}
    (hσ : IsLSPrefix p σ ℓ.1) (i : Fin m) :
    let seq := (machinePrefixJobs σ ℓ.1 i).orderEmbOfFin (machinePrefixCount_def σ ℓ.1 i).symm
    machineIdleSlots p σ ℓ i =
      (Finset.univ.biUnion fun a : Fin (machinePrefixCount σ ℓ.1 i) ↦
          Finset.Ico (machineGapStart p σ ℓ i a) (σ.loadTime (seq a))) ∪
        Finset.Ico (prefixMachineComp p σ ℓ.1 i) (candLoadTime p σ ℓ i) := by
  intro seq
  let S := machinePrefixJobs σ ℓ.1 i
  have hmem_seq : ∀ a : Fin (machinePrefixCount σ ℓ.1 i), seq a ∈ S := fun a ↦
    Finset.orderEmbOfFin_mem S (machinePrefixCount_def σ ℓ.1 i).symm a
  have hsurj : ∀ j ∈ S, ∃ a, seq a = j := by
    intro j hj
    have hmem : j ∈ Set.range seq := by
      rw [Finset.range_orderEmbOfFin]
      exact hj
    exact Set.mem_range.mp hmem
  ext t
  simp only [mem_machineIdleSlots, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_Ico]
  constructor
  · rintro ⟨ht_lt, hnot⟩
    by_cases hex : ∃ a : Fin (machinePrefixCount σ ℓ.1 i), t < σ.loadTime (seq a)
    · left
      classical
      let P := Finset.univ.filter
        (fun a : Fin (machinePrefixCount σ ℓ.1 i) ↦ t < σ.loadTime (seq a))
      have hP : P.Nonempty := by obtain ⟨a, ha⟩ := hex; exact ⟨a, by simp [P, ha]⟩
      let a₀ := P.min' hP
      have ha₀_mem : a₀ ∈ P := Finset.min'_mem P hP
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at ha₀_mem
      refine ⟨a₀, ?_, ha₀_mem⟩
      dsimp only [machineGapStart]
      split_ifs with hpos
      · let a_prev : Fin (machinePrefixCount σ ℓ.1 i) :=
          ⟨a₀.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a₀.2⟩
        have hnot_prev : ¬ (t < σ.loadTime (seq a_prev)) := by
          intro hlt
          have hle := Finset.min'_le P a_prev (by simp [P, hlt])
          change a₀.1 ≤ a₀.1 - 1 at hle
          omega
        have hnot_ico := hnot (seq a_prev) (hmem_seq a_prev)
        change compTime p σ (seq a_prev) ≤ t
        omega
      · exact Nat.zero_le _
    · right
      push Not at hex
      refine ⟨?_, ht_lt⟩
      rw [prefixMachineComp_le_iff]
      intro j hj hmach
      obtain ⟨a, rfl⟩ := hsurj j (mem_machinePrefixJobs.mpr ⟨hj, hmach⟩)
      have hle := hex a
      have hnot_ico := hnot (seq a) (hmem_seq a)
      omega
  · rintro (⟨a, hgap_lo, hgap_hi⟩ | ⟨hcomp_lo, hcomp_hi⟩)
    · have ha_mem := mem_machinePrefixJobs.mp (hmem_seq a)
      refine ⟨hgap_hi.trans_le ((loadTime_lt_compTime p σ (seq a)).le.trans
        ((compTime_le_prefixMachineComp p σ ha_mem.1 ha_mem.2).trans
          (prefixMachineComp_le_candLoadTime p σ ℓ i))), fun j hj hjt ↦ ?_⟩
      obtain ⟨b, rfl⟩ := hsurj j hj
      rcases lt_trichotomy b a with hba | rfl | hab
      · have hpos : 0 < a.1 := lt_of_le_of_lt (Nat.zero_le _) hba
        let a_prev : Fin (machinePrefixCount σ ℓ.1 i) :=
          ⟨a.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.2⟩
        have hb_le : b ≤ a_prev := by change b.1 ≤ a.1 - 1; exact Nat.le_pred_of_lt hba
        have hcomp_prev : compTime p σ (seq b) ≤ machineGapStart p σ ℓ i a := by
          dsimp only [machineGapStart]
          split_ifs
          rcases eq_or_lt_of_le hb_le with rfl | hlt
          · exact le_rfl
          · have hlt_fin : seq b < seq a_prev := seq.strictMono hlt
            have hap_mem := mem_machinePrefixJobs.mp (hmem_seq a_prev)
            have hbm_mem := mem_machinePrefixJobs.mp (hmem_seq b)
            exact (hσ.compTime_le_loadTime_of_lt hlt_fin hap_mem.1
              (hbm_mem.2.trans hap_mem.2.symm)).trans (loadTime_lt_compTime p σ (seq a_prev)).le
        omega
      · omega
      · have hlt_fin : seq a < seq b := seq.strictMono hab
        have hbm_mem := mem_machinePrefixJobs.mp (hmem_seq b)
        have ham_mem := mem_machinePrefixJobs.mp (hmem_seq a)
        have := hσ.compTime_le_loadTime_of_lt hlt_fin hbm_mem.1 (ham_mem.2.trans hbm_mem.2.symm)
        have := loadTime_lt_compTime p σ (seq a)
        omega
    · refine ⟨hcomp_hi, fun j hj hjt ↦ ?_⟩
      rw [mem_machinePrefixJobs] at hj
      have := compTime_le_prefixMachineComp p σ hj.1 hj.2
      omega

/-- The inter-job gaps $[C_{i, a - 1}, S_{i, a})$ and the final interval $[c_i, T_i)$ forming
$\mathcal{W}_i$ are pairwise disjoint. -/
theorem machineIdleSlots_gap_pairwiseDisjoint {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    {ℓ : Fin n} (hσ : IsLSPrefix p σ ℓ.1) (i : Fin m) :
    let seq := (machinePrefixJobs σ ℓ.1 i).orderEmbOfFin (machinePrefixCount_def σ ℓ.1 i).symm
    (Set.PairwiseDisjoint (Set.univ : Set (Fin (machinePrefixCount σ ℓ.1 i)))
      fun a ↦ Finset.Ico (machineGapStart p σ ℓ i a) (σ.loadTime (seq a))) ∧
      ∀ a : Fin (machinePrefixCount σ ℓ.1 i),
        Disjoint (Finset.Ico (machineGapStart p σ ℓ i a) (σ.loadTime (seq a)))
          (Finset.Ico (prefixMachineComp p σ ℓ.1 i) (candLoadTime p σ ℓ i)) := by
  intro seq
  let S := machinePrefixJobs σ ℓ.1 i
  have hmem_seq : ∀ a : Fin (machinePrefixCount σ ℓ.1 i), seq a ∈ S := fun a ↦
    Finset.orderEmbOfFin_mem S (machinePrefixCount_def σ ℓ.1 i).symm a
  have hordered : ∀ {a b : Fin (machinePrefixCount σ ℓ.1 i)}, a < b →
      σ.loadTime (seq a) ≤ machineGapStart p σ ℓ i b := by
    intro a b hab
    have hpos : 0 < b.1 := lt_of_le_of_lt (Nat.zero_le _) hab
    let b_prev : Fin (machinePrefixCount σ ℓ.1 i) :=
      ⟨b.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.2⟩
    have ha_le : a ≤ b_prev := by change a.1 ≤ b.1 - 1; exact Nat.le_pred_of_lt hab
    dsimp only [machineGapStart]
    split_ifs
    change compTime p σ (seq b_prev) ≥ _
    rcases eq_or_lt_of_le ha_le with rfl | hlt
    · exact (loadTime_lt_compTime p σ (seq b_prev)).le
    · have hlt_fin : seq a < seq b_prev := seq.strictMono hlt
      have hbp_mem := mem_machinePrefixJobs.mp (hmem_seq b_prev)
      have ham_mem := mem_machinePrefixJobs.mp (hmem_seq a)
      exact (loadTime_lt_compTime p σ (seq a)).le.trans
        ((hσ.compTime_le_loadTime_of_lt hlt_fin hbp_mem.1
          (ham_mem.2.trans hbp_mem.2.symm)).trans (loadTime_lt_compTime p σ (seq b_prev)).le)
  refine ⟨fun a _ b _ hne ↦ Finset.disjoint_left.mpr fun t hta htb ↦ ?_, fun a ↦ ?_⟩
  · simp only [Finset.mem_Ico] at hta htb
    rcases lt_trichotomy a b with hab | rfl | hba
    · have := hordered hab; omega
    · exact hne rfl
    · have := hordered hba; omega
  · refine Finset.disjoint_left.mpr fun t hta htc ↦ ?_
    simp only [Finset.mem_Ico] at hta htc
    have ham_mem := mem_machinePrefixJobs.mp (hmem_seq a)
    have := compTime_le_prefixMachineComp p σ ham_mem.1 ham_mem.2
    have := loadTime_lt_compTime p σ (seq a)
    omega

private theorem mem_or_add_mem_of_machineIdle {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    {ℓ : Fin n} (hσ : IsLSPrefix p σ ℓ.1) {i : Fin m} {t : ℕ}
    (ht : t ∈ machineIdleSlots p σ ℓ i) :
    let after := (machinePrefixJobs σ ℓ.1 i).filter (fun j ↦ t < σ.loadTime j)
    let J : Fin n := if hne : after.Nonempty then after.min' hne else ℓ
    (if hne : after.Nonempty then t < σ.loadTime (after.min' hne) else True) ∧
      ∃ j' ∈ prefixJobs n ℓ.1 \ machinePrefixJobs σ ℓ.1 i, ∃ b isShifted : Bool,
        (if b then unloadTime p σ j' else σ.loadTime j') =
          if isShifted then t + offset p J else t := by
  classical
  rw [mem_machineIdleSlots] at ht
  obtain ⟨ht_lt, ht_not⟩ := ht
  let after := (machinePrefixJobs σ ℓ.1 i).filter (fun j ↦ t < σ.loadTime j)
  by_cases hne : after.Nonempty
  · let J := after.min' hne
    have hJ_mem : J ∈ after := Finset.min'_mem after hne
    simp only [after, Finset.mem_filter, mem_machinePrefixJobs] at hJ_mem
    have hJ_pref : J.1 < ℓ.1 := hJ_mem.1.1
    have hJ_mach : σ.machine J = i := hJ_mem.1.2
    have ht_lt_J : t < σ.loadTime J := hJ_mem.2
    have hcomp_le : prefixMachineComp p σ J.1 i ≤ t := by
      rw [prefixMachineComp_le_iff]
      intro j hj hmach
      have hj_mem : j ∈ machinePrefixJobs σ ℓ.1 i :=
        mem_machinePrefixJobs.mpr ⟨hj.trans hJ_pref, hmach⟩
      have hnot_mem : j ∉ after := by
        intro hj_after
        have hle := Finset.min'_le after j hj_after
        rw [Fin.le_def] at hle
        exact absurd hj (by omega)
      simp only [after, Finset.mem_filter, hj_mem, true_and] at hnot_mem
      have hnot_ico := ht_not j hj_mem
      rw [Finset.mem_Ico] at hnot_ico
      omega
    have hload_J := hσ.loadTime_eq hJ_pref
    rw [hJ_mach] at hload_J
    have hnot_feas : ¬ IsServerFeasible (prefixBusySlots p σ J.1) (offset p J) t :=
      not_isServerFeasible_of_lt_earliestFeasible hcomp_le (hload_J ▸ ht_lt_J)
    rw [isServerFeasible_iff] at hnot_feas
    have hbusy : t ∈ prefixBusySlots p σ J.1 ∨ t + offset p J ∈ prefixBusySlots p σ J.1 := by
      by_contra hcon; push Not at hcon; exact hnot_feas hcon
    have hslot_lt : ∀ j' : Fin n, j'.1 < J.1 → σ.machine j' = i →
        compTime p σ j' ≤ t := fun j' hj' hm' ↦
      (compTime_le_prefixMachineComp p σ hj' hm').trans hcomp_le
    have hres : ∃ j' ∈ prefixJobs n ℓ.1 \ machinePrefixJobs σ ℓ.1 i, ∃ b isShifted : Bool,
        (if b then unloadTime p σ j' else σ.loadTime j') =
          if isShifted then t + offset p J else t := by
      rcases hbusy with hdir | hsh
      · rw [mem_prefixBusySlots] at hdir
        obtain ⟨j', hj', hLU⟩ := hdir
        have hmach_ne : σ.machine j' ≠ i := by
          intro hm'
          have hle := hslot_lt j' hj' hm'
          have h1 := loadTime_lt_compTime p σ j'
          have h2 := unloadTime_lt_compTime p σ j'
          rcases hLU with rfl | rfl <;> omega
        refine ⟨j', Finset.mem_sdiff.mpr ⟨mem_prefixJobs.mpr (hj'.trans hJ_pref),
          fun hmem ↦ hmach_ne (mem_machinePrefixJobs.mp hmem).2⟩, ?_⟩
        rcases hLU with hL | hU
        · exact ⟨false, false, by simpa using hL⟩
        · exact ⟨true, false, by simpa using hU⟩
      · rw [mem_prefixBusySlots] at hsh
        obtain ⟨j', hj', hLU⟩ := hsh
        have hmach_ne : σ.machine j' ≠ i := by
          intro hm'
          have hle := hslot_lt j' hj' hm'
          have h1 := loadTime_lt_compTime p σ j'
          have h2 := unloadTime_lt_compTime p σ j'
          rcases hLU with hL | hU <;> omega
        refine ⟨j', Finset.mem_sdiff.mpr ⟨mem_prefixJobs.mpr (hj'.trans hJ_pref),
          fun hmem ↦ hmach_ne (mem_machinePrefixJobs.mp hmem).2⟩, ?_⟩
        rcases hLU with hL | hU
        · exact ⟨false, true, by simpa using hL⟩
        · exact ⟨true, true, by simpa using hU⟩
    refine ⟨?_, ?_⟩
    · split_ifs with h'
      · exact ht_lt_J
      · exact absurd hne h'
    · split_ifs with h'
      · exact hres
      · exact absurd hne h'
  · have hcomp_le : prefixMachineComp p σ ℓ.1 i ≤ t := by
      rw [prefixMachineComp_le_iff]
      intro j hj hmach
      have hj_mem : j ∈ machinePrefixJobs σ ℓ.1 i := mem_machinePrefixJobs.mpr ⟨hj, hmach⟩
      have hnot_mem : ¬ (t < σ.loadTime j) := fun hlt ↦ hne ⟨j, by simp [after, hj_mem, hlt]⟩
      have hnot_ico := ht_not j hj_mem
      rw [Finset.mem_Ico] at hnot_ico
      omega
    have hnot_feas : ¬ IsServerFeasible (prefixBusySlots p σ ℓ.1) (offset p ℓ) t :=
      not_isServerFeasible_of_lt_earliestFeasible hcomp_le ht_lt
    rw [isServerFeasible_iff] at hnot_feas
    have hbusy : t ∈ prefixBusySlots p σ ℓ.1 ∨ t + offset p ℓ ∈ prefixBusySlots p σ ℓ.1 := by
      by_contra hcon; push Not at hcon; exact hnot_feas hcon
    have hslot_lt : ∀ j' : Fin n, j'.1 < ℓ.1 → σ.machine j' = i →
        compTime p σ j' ≤ t := fun j' hj' hm' ↦
      (compTime_le_prefixMachineComp p σ hj' hm').trans hcomp_le
    have hres : ∃ j' ∈ prefixJobs n ℓ.1 \ machinePrefixJobs σ ℓ.1 i, ∃ b isShifted : Bool,
        (if b then unloadTime p σ j' else σ.loadTime j') =
          if isShifted then t + offset p ℓ else t := by
      rcases hbusy with hdir | hsh
      · rw [mem_prefixBusySlots] at hdir
        obtain ⟨j', hj', hLU⟩ := hdir
        have hmach_ne : σ.machine j' ≠ i := by
          intro hm'
          have hle := hslot_lt j' hj' hm'
          have h1 := loadTime_lt_compTime p σ j'
          have h2 := unloadTime_lt_compTime p σ j'
          rcases hLU with rfl | rfl <;> omega
        refine ⟨j', Finset.mem_sdiff.mpr ⟨mem_prefixJobs.mpr hj',
          fun hmem ↦ hmach_ne (mem_machinePrefixJobs.mp hmem).2⟩, ?_⟩
        rcases hLU with hL | hU
        · exact ⟨false, false, by simpa using hL⟩
        · exact ⟨true, false, by simpa using hU⟩
      · rw [mem_prefixBusySlots] at hsh
        obtain ⟨j', hj', hLU⟩ := hsh
        have hmach_ne : σ.machine j' ≠ i := by
          intro hm'
          have hle := hslot_lt j' hj' hm'
          have h1 := loadTime_lt_compTime p σ j'
          have h2 := unloadTime_lt_compTime p σ j'
          rcases hLU with hL | hU <;> omega
        refine ⟨j', Finset.mem_sdiff.mpr ⟨mem_prefixJobs.mpr hj',
          fun hmem ↦ hmach_ne (mem_machinePrefixJobs.mp hmem).2⟩, ?_⟩
        rcases hLU with hL | hU
        · exact ⟨false, true, by simpa using hL⟩
        · exact ⟨true, true, by simpa using hU⟩
    refine ⟨?_, ?_⟩
    · split_ifs; trivial
    · split_ifs with h'
      · exact absurd h' hne
      · exact hres

private noncomputable def idleTargetJob {m n : ℕ} (σ : Schedule m n) (ℓ : Fin n) (i : Fin m)
    (t : ℕ) : Fin n :=
  let after := (machinePrefixJobs σ ℓ.1 i).filter (fun j ↦ t < σ.loadTime j)
  if hne : after.Nonempty then after.min' hne else ℓ

private theorem same_target_of_lt_same_slot {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    {ℓ : Fin n} {i : Fin m} {t₁ t₂ s : ℕ}
    (ht₁ : t₁ ∈ machineIdleSlots p σ ℓ i) (ht₂ : t₂ ∈ machineIdleSlots p σ ℓ i)
    (hlt : t₁ < t₂)
    (hs₁ : s = t₁ ∨ s = t₁ + offset p (idleTargetJob σ ℓ i t₁))
    (hs₂ : s = t₂ ∨ s = t₂ + offset p (idleTargetJob σ ℓ i t₂)) :
    idleTargetJob σ ℓ i t₁ = idleTargetJob σ ℓ i t₂ := by
  classical
  by_contra hne_job
  let after₁ := (machinePrefixJobs σ ℓ.1 i).filter (fun j ↦ t₁ < σ.loadTime j)
  let after₂ := (machinePrefixJobs σ ℓ.1 i).filter (fun j ↦ t₂ < σ.loadTime j)
  by_cases hne₁ : after₁.Nonempty
  · let J₁ := after₁.min' hne₁
    have hJ₁_mem : J₁ ∈ after₁ := Finset.min'_mem after₁ hne₁
    simp only [after₁, Finset.mem_filter] at hJ₁_mem
    have ht₁_J₁ : t₁ < σ.loadTime J₁ := hJ₁_mem.2
    have hcomp_le : compTime p σ J₁ ≤ t₂ := by
      have hnot_ico := (mem_machineIdleSlots.mp ht₂).2 J₁ hJ₁_mem.1
      rw [Finset.mem_Ico] at hnot_ico
      have hnot_lt : ¬ (t₂ < σ.loadTime J₁) := by
        intro hJ₁_lt
        have hJ₁_after₂ : J₁ ∈ after₂ := by
          simp only [after₂, Finset.mem_filter]; exact ⟨hJ₁_mem.1, hJ₁_lt⟩
        have hne₂ : after₂.Nonempty := ⟨J₁, hJ₁_after₂⟩
        let J₂ := after₂.min' hne₂
        have hJ₂_mem : J₂ ∈ after₂ := Finset.min'_mem after₂ hne₂
        simp only [after₂, Finset.mem_filter] at hJ₂_mem
        have hJ₂_after₁ : J₂ ∈ after₁ := by
          simp only [after₁, Finset.mem_filter]; exact ⟨hJ₂_mem.1, hlt.trans hJ₂_mem.2⟩
        have hle₁₂ := Finset.min'_le after₁ J₂ hJ₂_after₁
        have hle₂₁ := Finset.min'_le after₂ J₁ hJ₁_after₂
        have heq : J₁ = J₂ := le_antisymm hle₁₂ hle₂₁
        apply hne_job
        dsimp only [idleTargetJob]
        change (if h : after₁.Nonempty then after₁.min' h else ℓ) =
          (if h : after₂.Nonempty then after₂.min' h else ℓ)
        split_ifs
        exact heq
      omega
    have hJ₁_eq : idleTargetJob σ ℓ i t₁ = J₁ := by
      dsimp only [idleTargetJob]
      change (if h : after₁.Nonempty then after₁.min' h else ℓ) = J₁
      split_ifs
      rfl
    rw [hJ₁_eq] at hs₁
    have hs_lt_comp : s < compTime p σ J₁ := by
      rcases hs₁ with rfl | rfl
      · exact ht₁_J₁.trans (loadTime_lt_compTime p σ J₁)
      · rw [compTime_def, execLen_eq_offset_add_one]
        omega
    have hs_lt_t₂ : s < t₂ := hs_lt_comp.trans_le hcomp_le
    rcases hs₂ with rfl | rfl <;> omega
  · have hne₂ : ¬ after₂.Nonempty := by
      rintro ⟨j, hj⟩
      simp only [after₂, Finset.mem_filter] at hj
      exact hne₁ ⟨j, by simp only [after₁, Finset.mem_filter]; exact ⟨hj.1, hlt.trans hj.2⟩⟩
    apply hne_job
    dsimp only [idleTargetJob]
    change (if h : after₁.Nonempty then after₁.min' h else ℓ) =
      (if h : after₂.Nonempty then after₂.min' h else ℓ)
    split_ifs
    rfl

/-- Per-machine waiting-slot bound for an LS prefix: $|\mathcal{W}_i| \le 4(h - r_i)$. -/
theorem ls_chain_waiting_le {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n} {ℓ : Fin n}
    (hσ : IsLSPrefix p σ ℓ.1) (i : Fin m) :
    (machineIdleSlots p σ ℓ i).card ≤ 4 * (ℓ.1 - machinePrefixCount σ ℓ.1 i) := by
  classical
  let others : Finset (Fin n) := prefixJobs n ℓ.1 \ machinePrefixJobs σ ℓ.1 i
  have hothers_card : others.card = ℓ.1 - machinePrefixCount σ ℓ.1 i := by
    rw [Finset.card_sdiff_of_subset (machinePrefixJobs_subset_prefixJobs σ ℓ.1 i),
      card_prefixJobs_of_le ℓ.2.le, machinePrefixCount_def]
  let targetSet : Finset ((Fin n × Bool) × Bool) :=
    (others ×ˢ Finset.univ) ×ˢ Finset.univ
  have htarget_card : targetSet.card = 4 * (ℓ.1 - machinePrefixCount σ ℓ.1 i) := by
    simp only [targetSet, Finset.card_product, Finset.card_univ, Fintype.card_bool, hothers_card]
    ring
  let witness : ℕ → (Fin n × Bool) × Bool := fun t ↦
    if ht : t ∈ machineIdleSlots p σ ℓ i then
      let hex := (mem_or_add_mem_of_machineIdle hσ ht).2
      let j' := Classical.choose hex
      let hex1 := (Classical.choose_spec hex).2
      let b := Classical.choose hex1
      let isShifted := Classical.choose (Classical.choose_spec hex1)
      ((j', b), isShifted)
    else ((ℓ, false), false)
  have hwitness_spec : ∀ t ∈ machineIdleSlots p σ ℓ i,
      (witness t).1.1 ∈ others ∧
        (if (witness t).1.2 then unloadTime p σ (witness t).1.1
          else σ.loadTime (witness t).1.1) =
          if (witness t).2 then t + offset p (idleTargetJob σ ℓ i t) else t := by
    intro t ht
    let hex := (mem_or_add_mem_of_machineIdle hσ ht).2
    let hspec := Classical.choose_spec hex
    let hspec1 := Classical.choose_spec hspec.2
    let hspec2 := Classical.choose_spec hspec1
    have hw : witness t =
        ((Classical.choose hex, Classical.choose hspec.2), Classical.choose hspec1) := by
      simp only [witness, ht, ↓reduceDIte]
    rw [hw]
    exact ⟨hspec.1, hspec2⟩
  have hmaps : ∀ t ∈ machineIdleSlots p σ ℓ i, witness t ∈ targetSet := by
    intro t ht
    simp only [targetSet, Finset.mem_product, Finset.mem_univ, and_true]
    exact (hwitness_spec t ht).1
  have hinj : Set.InjOn witness (machineIdleSlots p σ ℓ i) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe] at ht₁ ht₂
    obtain ⟨_, hslot₁⟩ := hwitness_spec t₁ ht₁
    obtain ⟨_, hslot₂⟩ := hwitness_spec t₂ ht₂
    let s := if (witness t₁).1.2 then unloadTime p σ (witness t₁).1.1
      else σ.loadTime (witness t₁).1.1
    have hs₁ : s = if (witness t₁).2 then t₁ + offset p (idleTargetJob σ ℓ i t₁) else t₁ :=
      hslot₁
    have hs₂ : s = if (witness t₂).2 then t₂ + offset p (idleTargetJob σ ℓ i t₂) else t₂ := by
      dsimp only [s]; rw [heq]; exact hslot₂
    have hsh : (witness t₁).2 = (witness t₂).2 := congrArg Prod.snd heq
    cases hb : (witness t₁).2
    · have hb₂ : (witness t₂).2 = false := hsh.symm.trans hb
      simp only [hb, hb₂, Bool.false_eq_true, ↓reduceIte] at hs₁ hs₂
      exact hs₁.symm.trans hs₂
    · have hb₂ : (witness t₂).2 = true := hsh.symm.trans hb
      simp only [hb, hb₂, ↓reduceIte] at hs₁ hs₂
      rcases lt_trichotomy t₁ t₂ with hlt | heqt | hgt
      · have hjob := same_target_of_lt_same_slot ht₁ ht₂ hlt (Or.inr hs₁) (Or.inr hs₂)
        rw [hjob] at hs₁
        omega
      · exact heqt
      · have hjob := same_target_of_lt_same_slot ht₂ ht₁ hgt (Or.inr hs₂) (Or.inr hs₁)
        rw [hjob] at hs₂
        omega
  calc (machineIdleSlots p σ ℓ i).card
      ≤ targetSet.card := Finset.card_le_card_of_injOn witness hmaps hinj
    _ = 4 * (ℓ.1 - machinePrefixCount σ ℓ.1 i) := htarget_card

/-! ### 2. Critical-Job Estimates and General LS Bound -/

/-- Job $\ell$ is critical in $\sigma$ when its completion time attains the makespan $C_{\max}$. -/
def IsCriticalJob {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (ℓ : Fin n) : Prop :=
  compTime p σ ℓ = makespan p σ

theorem isCriticalJob_def {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (ℓ : Fin n) :
    IsCriticalJob p σ ℓ = (compTime p σ ℓ = makespan p σ) := by rfl

@[simp, grind =]
theorem isCriticalJob_iff {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n} {ℓ : Fin n} :
    IsCriticalJob p σ ℓ ↔ compTime p σ ℓ = makespan p σ := by rfl

theorem exists_isCriticalJob {m n : ℕ} (hn : 1 ≤ n) (p : Fin n → ℕ) (σ : Schedule m n) :
    ∃ ℓ : Fin n, IsCriticalJob p σ ℓ := exists_compTime_eq_makespan hn p σ

/-- Critical-job loading-time bound in any LS schedule ($m \ge 1$):
$S_\ell \le \frac{1}{m} \sum_{j < \ell} e_j + 4\left(1 - \frac{1}{m}\right)\ell$. -/
theorem ls_critical_loadTime_le_nat {m n : ℕ} (hm : 1 ≤ m) {p : Fin n → ℕ} {σ : Schedule m n}
    (hσ : IsLSSchedule p σ) (ℓ : Fin n) :
    m * σ.loadTime ℓ ≤ (∑ j ∈ prefixJobs n ℓ.1, execLen p j) + 4 * (m - 1) * ℓ.1 := by
  have hprefix : IsLSPrefix p σ (ℓ.1 + 1) := hσ.isLSPrefix (ℓ.1 + 1)
  have hprefix_strict : IsLSPrefix p σ ℓ.1 := hσ.isLSPrefix ℓ.1
  have hper_i : ∀ i : Fin m,
      σ.loadTime ℓ ≤ machinePrefixLoad p σ ℓ.1 i + 4 * (ℓ.1 - machinePrefixCount σ ℓ.1 i) :=
    fun i ↦ (loadTime_le_candLoadTime hprefix i).trans <| by
      rw [candLoadTime_eq_machinePrefixLoad_add_card_machineIdleSlots hprefix_strict i]
      exact Nat.add_le_add_left (ls_chain_waiting_le hprefix_strict i) _
  have hsum_le : ∑ _i : Fin m, σ.loadTime ℓ ≤
      ∑ i : Fin m, (machinePrefixLoad p σ ℓ.1 i + 4 * (ℓ.1 - machinePrefixCount σ ℓ.1 i)) :=
    Finset.sum_le_sum fun i _ ↦ hper_i i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_add_distrib,
    sum_machinePrefixLoad, ← Finset.mul_sum] at hsum_le
  have hcount_le : ∀ i : Fin m, machinePrefixCount σ ℓ.1 i ≤ ℓ.1 :=
    fun i ↦ machinePrefixCount_le σ ℓ.2.le i
  have hsum_sub :
      (∑ i : Fin m, (ℓ.1 - machinePrefixCount σ ℓ.1 i)) + ∑ i : Fin m, machinePrefixCount σ ℓ.1 i =
        ∑ _i : Fin m, ℓ.1 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hcount_le i)
  rw [sum_machinePrefixCount_of_le σ ℓ.2.le, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum_sub
  have hsub_eq : ∑ i : Fin m, (ℓ.1 - machinePrefixCount σ ℓ.1 i) = (m - 1) * ℓ.1 := by
    have hm1 : m * ℓ.1 = (m - 1) * ℓ.1 + ℓ.1 := by
      calc m * ℓ.1 = (m - 1 + 1) * ℓ.1 := by rw [Nat.sub_add_cancel hm]
        _ = (m - 1) * ℓ.1 + ℓ.1 := by ring
    omega
  rw [hsub_eq, ← mul_assoc] at hsum_le
  exact hsum_le

/-- Real-valued critical-job loading-time bound in any LS schedule ($m \ge 1$):
$S_\ell \le \frac{1}{m} \sum_{j < \ell} e_j + 4\left(1 - \frac{1}{m}\right)\ell$. -/
theorem ls_critical_loadTime_le {m n : ℕ} (hm : 1 ≤ m) {p : Fin n → ℕ} {σ : Schedule m n}
    (hσ : IsLSSchedule p σ) (ℓ : Fin n) :
    (σ.loadTime ℓ : ℝ) ≤
      (∑ j ∈ prefixJobs n ℓ.1, (execLen p j : ℝ)) / m +
        4 * (1 - 1 / (m : ℝ)) * (ℓ.1 : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hnat := ls_critical_loadTime_le_nat hm hσ ℓ
  have hR : (m : ℝ) * (σ.loadTime ℓ : ℝ) ≤
      (∑ j ∈ prefixJobs n ℓ.1, (execLen p j : ℝ)) + 4 * ((m : ℝ) - 1) * (ℓ.1 : ℝ) := by
    have hcast : ((m * σ.loadTime ℓ : ℕ) : ℝ) ≤
        (((∑ j ∈ prefixJobs n ℓ.1, execLen p j) + 4 * (m - 1) * ℓ.1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub hm] at hcast
    exact hcast
  have hdiv : ((∑ j ∈ prefixJobs n ℓ.1, (execLen p j : ℝ)) + 4 * ((m : ℝ) - 1) * (ℓ.1 : ℝ)) / m =
      (∑ j ∈ prefixJobs n ℓ.1, (execLen p j : ℝ)) / m + 4 * (1 - 1 / (m : ℝ)) * (ℓ.1 : ℝ) := by
    field_simp
  calc (σ.loadTime ℓ : ℝ)
      = ((m : ℝ) * (σ.loadTime ℓ : ℝ)) / m := by field_simp
    _ ≤ ((∑ j ∈ prefixJobs n ℓ.1, (execLen p j : ℝ)) +
          4 * ((m : ℝ) - 1) * (ℓ.1 : ℝ)) / m := by gcongr
    _ = (∑ j ∈ prefixJobs n ℓ.1, (execLen p j : ℝ)) / m +
          4 * (1 - 1 / (m : ℝ)) * (ℓ.1 : ℝ) := hdiv

/-- Critical-job makespan bound in any LS schedule ($m \ge 1$):
$C_{\max}^{\mathrm{LS}} \le \frac{E}{m} + 4\left(1 - \frac{1}{m}\right)\ell +
\left(1 - \frac{1}{m}\right)e_\ell$. -/
theorem ls_makespan_le_of_critical {m n : ℕ} (hm : 1 ≤ m) {p : Fin n → ℕ} {σ : Schedule m n}
    (hσ : IsLSSchedule p σ) {ℓ : Fin n} (hcrit : IsCriticalJob p σ ℓ) :
    (makespan p σ : ℝ) ≤
      (totalExecLen p : ℝ) / m + 4 * (1 - 1 / (m : ℝ)) * (ℓ.1 : ℝ) +
        (1 - 1 / (m : ℝ)) * (execLen p ℓ : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hload := ls_critical_loadTime_le hm hσ ℓ
  have hsum_le : (∑ j ∈ prefixJobs n ℓ.1, (execLen p j : ℝ)) + (execLen p ℓ : ℝ) ≤
      (totalExecLen p : ℝ) := by
    have hsub : insert ℓ (prefixJobs n ℓ.1) ⊆ Finset.univ := Finset.subset_univ _
    have hnat : (∑ j ∈ prefixJobs n ℓ.1, execLen p j) + execLen p ℓ ≤ totalExecLen p := by
      rw [add_comm, ← Finset.sum_insert (notMem_prefixJobs_self ℓ), totalExecLen_def]
      exact Finset.sum_le_sum_of_subset hsub
    exact_mod_cast hnat
  have hcm : (makespan p σ : ℝ) = (σ.loadTime ℓ : ℝ) + (execLen p ℓ : ℝ) := by
    rw [← hcrit, compTime_def]; push_cast; rfl
  calc (makespan p σ : ℝ)
      = (σ.loadTime ℓ : ℝ) + (execLen p ℓ : ℝ) := hcm
    _ ≤ ((∑ j ∈ prefixJobs n ℓ.1, (execLen p j : ℝ)) / m +
          4 * (1 - 1 / (m : ℝ)) * (ℓ.1 : ℝ)) + (execLen p ℓ : ℝ) := by linarith
    _ = ((∑ j ∈ prefixJobs n ℓ.1, (execLen p j : ℝ)) + (execLen p ℓ : ℝ)) / m +
          4 * (1 - 1 / (m : ℝ)) * (ℓ.1 : ℝ) + (1 - 1 / (m : ℝ)) * (execLen p ℓ : ℝ) := by
        field_simp; ring
    _ ≤ (totalExecLen p : ℝ) / m + 4 * (1 - 1 / (m : ℝ)) * (ℓ.1 : ℝ) +
          (1 - 1 / (m : ℝ)) * (execLen p ℓ : ℝ) := by
        gcongr

/-- General list scheduling worst-case performance guarantee for $m \ge 3$, $n \ge 1$, and
$p_j \ge 1$:
$C_{\max}^{\mathrm{LS}} \le \left(4 - \frac{3}{m} - \frac{2(m - 1)}{mn}\right) C^*$. -/
theorem ls_general_bound {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) {p : Fin n → ℕ}
    (hp : IsPosProc p) {σ : Schedule m n} (hσ : IsLSSchedule p σ) :
    (makespan p σ : ℝ) ≤
      (4 - 3 / (m : ℝ) - (2 * ((m : ℝ) - 1)) / ((m : ℝ) * (n : ℝ))) * (optMakespan m p : ℝ) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  obtain ⟨ℓ, hcrit⟩ := exists_isCriticalJob hn p σ
  have hmk := ls_makespan_le_of_critical hm1 hσ hcrit
  obtain ⟨hE, h2n, hemax, _⟩ := optMakespan_lower_bounds hm1 hn hp
  have h2nR : (2 : ℝ) * (n : ℝ) ≤ (optMakespan m p : ℝ) := by exact_mod_cast h2n
  have heℓ : (execLen p ℓ : ℝ) ≤ (optMakespan m p : ℝ) := by
    have h1 : execLen p ℓ ≤ maxExecLen p := execLen_le_maxExecLen p ℓ
    exact_mod_cast h1.trans hemax
  have hℓ_le : (ℓ.1 : ℝ) ≤ (n : ℝ) - 1 := by
    have hnat : ℓ.1 + 1 ≤ n := ℓ.2
    have hR : ((ℓ.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
    push_cast at hR; linarith
  have hα_nn : (0 : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    rw [sub_nonneg, div_le_one hm_pos]; exact_mod_cast hm1
  have hn1_nn : (0 : ℝ) ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast hn
  have hwait : 4 * (1 - 1 / (m : ℝ)) * (ℓ.1 : ℝ) ≤
      2 * (1 - 1 / (m : ℝ)) * (1 - 1 / (n : ℝ)) * (optMakespan m p : ℝ) := by
    calc 4 * (1 - 1 / (m : ℝ)) * (ℓ.1 : ℝ)
        ≤ 4 * (1 - 1 / (m : ℝ)) * ((n : ℝ) - 1) := by gcongr
      _ = 2 * (1 - 1 / (m : ℝ)) * (1 - 1 / (n : ℝ)) * (2 * (n : ℝ)) := by
          field_simp; ring
      _ ≤ 2 * (1 - 1 / (m : ℝ)) * (1 - 1 / (n : ℝ)) * (optMakespan m p : ℝ) := by gcongr
  have hlast : (1 - 1 / (m : ℝ)) * (execLen p ℓ : ℝ) ≤
      (1 - 1 / (m : ℝ)) * (optMakespan m p : ℝ) := by gcongr
  calc (makespan p σ : ℝ)
      ≤ (totalExecLen p : ℝ) / m + 4 * (1 - 1 / (m : ℝ)) * (ℓ.1 : ℝ) +
          (1 - 1 / (m : ℝ)) * (execLen p ℓ : ℝ) := hmk
    _ ≤ (optMakespan m p : ℝ) +
          2 * (1 - 1 / (m : ℝ)) * (1 - 1 / (n : ℝ)) * (optMakespan m p : ℝ) +
          (1 - 1 / (m : ℝ)) * (optMakespan m p : ℝ) := by linarith
    _ = (4 - 3 / (m : ℝ) - (2 * ((m : ℝ) - 1)) / ((m : ℝ) * (n : ℝ))) *
          (optMakespan m p : ℝ) := by
        field_simp; ring

/-- Convergence of the finite-instance LS ratio bound to $4 - 3/m$ as $n \to \infty$. -/
theorem ls_bound_coeff_tendsto (m : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ 4 - 3 / (m : ℝ) - (2 * ((m : ℝ) - 1)) / ((m : ℝ) * (n : ℝ)))
      Filter.atTop (nhds (4 - 3 / (m : ℝ))) := by
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ ((2 * ((m : ℝ) - 1)) / (m : ℝ)) / (n : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hsub := Filter.Tendsto.const_sub (4 - 3 / (m : ℝ)) hdiv
  simpa only [sub_zero, div_div] using hsub

/-- Asymptotic LS worst-case ratio bound for fixed $m \ge 3$:
$\limsup_{k \to \infty} C_{\max}^{\mathrm{LS}}(k) / C^*(k) \le 4 - 3/m$. -/
theorem ls_asymptotic_limsup_le {m : ℕ} (hm : 3 ≤ m) {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    {p : ∀ k, Fin (n k) → ℕ} (hp : ∀ k, IsPosProc (p k))
    {σ : ∀ k, Schedule m (n k)} (hσ : ∀ k, IsLSSchedule (p k) (σ k)) :
    let u : ℕ → ℝ := fun k ↦ (makespan (p k) (σ k) : ℝ) / (optMakespan m (p k) : ℝ)
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u ∧
      Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u ∧
      BddAbove (Set.range u) ∧
      1 ≤ Filter.limsup u Filter.atTop ∧
      Filter.limsup u Filter.atTop ≤ 4 - 3 / (m : ℝ) := by
  intro u
  have hm_pos : 0 < m := by omega
  have hmR_pos : (0 : ℝ) < m := by positivity
  have hu_nonneg : ∀ k, 0 ≤ u k := fun k ↦ by positivity
  have hu_le_four : ∀ k, u k ≤ 4 := by
    intro k
    rcases Nat.eq_zero_or_pos (n k) with hn0 | hnpos
    · have hc0 : optMakespan m (p k) = 0 := by
        have hle := optMakespan_le_makespan (isFeasible_seqSchedule hm_pos (p k))
        have hmk : makespan (p k) (seqSchedule hm_pos (p k)) = 0 :=
          Nat.eq_zero_of_le_zero (makespan_le_iff.mpr fun j ↦ False.elim (by have := j.2; omega))
        omega
      simp only [u, hc0, Nat.cast_zero, div_zero]; norm_num
    · have hopt_pos : (0 : ℝ) < (optMakespan m (p k) : ℝ) := by
        exact_mod_cast optMakespan_pos hm_pos hnpos (p k)
      have hbd := ls_general_bound hm hnpos (hp k) (hσ k)
      have hdiv : u k ≤ 4 - 3 / (m : ℝ) - (2 * ((m : ℝ) - 1)) / ((m : ℝ) * (n k : ℝ)) :=
        (div_le_iff₀ hopt_pos).mpr hbd
      have hnonneg₁ : (0 : ℝ) ≤ 3 / (m : ℝ) := by positivity
      have hnonneg₂ : (0 : ℝ) ≤ (2 * ((m : ℝ) - 1)) / ((m : ℝ) * (n k : ℝ)) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        positivity
      linarith
  have hbdd_above : BddAbove (Set.range u) := ⟨4, by rintro _ ⟨k, rfl⟩; exact hu_le_four k⟩
  have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u :=
    ⟨4, Filter.eventually_map.mpr (Filter.Eventually.of_forall hu_le_four)⟩
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall hu_nonneg)⟩
  have hcobdd_le : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u :=
    hbdd_ge.isCoboundedUnder_le
  have hev_ge_one : ∀ᶠ k in Filter.atTop, 1 ≤ u k := by
    filter_upwards [hn.eventually_ge_atTop 1] with k hk
    have hopt_pos : (0 : ℝ) < (optMakespan m (p k) : ℝ) := by
      exact_mod_cast optMakespan_pos hm_pos hk (p k)
    have hle : (optMakespan m (p k) : ℝ) ≤ (makespan (p k) (σ k) : ℝ) := by
      exact_mod_cast optMakespan_le_makespan (hσ k).isFeasible
    exact (one_le_div hopt_pos).mpr hle
  have h1_le_lim : 1 ≤ Filter.limsup u Filter.atTop :=
    Filter.le_limsup_of_frequently_le hev_ge_one.frequently hbdd_le
  let g : ℕ → ℝ := fun k ↦ 4 - 3 / (m : ℝ) - (2 * ((m : ℝ) - 1)) / ((m : ℝ) * (n k : ℝ))
  have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds (4 - 3 / (m : ℝ))) :=
    (ls_bound_coeff_tendsto m).comp hn
  have hev_le_g : ∀ᶠ k in Filter.atTop, u k ≤ g k := by
    filter_upwards [hn.eventually_ge_atTop 1] with k hk
    have hopt_pos : (0 : ℝ) < (optMakespan m (p k) : ℝ) := by
      exact_mod_cast optMakespan_pos hm_pos hk (p k)
    exact (div_le_iff₀ hopt_pos).mpr (ls_general_bound hm hk (hp k) (hσ k))
  have hlimsup_le : Filter.limsup u Filter.atTop ≤ 4 - 3 / (m : ℝ) := by
    calc Filter.limsup u Filter.atTop
        ≤ Filter.limsup g Filter.atTop :=
          Filter.limsup_le_limsup hev_le_g hcobdd_le hg_tendsto.isBoundedUnder_le
      _ = 4 - 3 / (m : ℝ) := hg_tendsto.limsup_eq
  exact ⟨hbdd_le, hcobdd_le, hbdd_above, h1_le_lim, hlimsup_le⟩

/-! ### 3. Performance of the LPT Rule for Multiple Machines -/

/-- Longest Processing Time (LPT) job order: processing times are non-increasing
($p_0 \ge p_1 \ge \cdots \ge p_{n-1}$). -/
def IsLPTOrder {n : ℕ} (p : Fin n → ℕ) : Prop := Antitone p

theorem isLPTOrder_def {n : ℕ} (p : Fin n → ℕ) : IsLPTOrder p = Antitone p := by rfl

@[simp, grind =]
theorem isLPTOrder_iff {n : ℕ} {p : Fin n → ℕ} : IsLPTOrder p ↔ Antitone p := by rfl

/-- Since $e_j = p_j + 2$, non-increasing processing times are equivalent to non-increasing
execution lengths. -/
theorem isLPTOrder_iff_antitone_execLen {n : ℕ} {p : Fin n → ℕ} :
    IsLPTOrder p ↔ Antitone (execLen p) := by
  simp only [isLPTOrder_iff, Antitone, execLen_def]
  exact ⟨fun h j₁ j₂ hle ↦ by have := h hle; omega,
    fun h j₁ j₂ hle ↦ by have := h hle; omega⟩

theorem IsLPTOrder.execLen_antitone {n : ℕ} {p : Fin n → ℕ} (h : IsLPTOrder p) :
    Antitone (execLen p) := isLPTOrder_iff_antitone_execLen.mp h

/-- Indexed LPT schedule: the job list is ordered by non-increasing processing time and scheduled
by list scheduling. -/
def IsLPTSchedule {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) : Prop :=
  IsLPTOrder p ∧ IsLSSchedule p σ

theorem isLPTSchedule_def {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) :
    IsLPTSchedule p σ = (IsLPTOrder p ∧ IsLSSchedule p σ) := by rfl

@[simp, grind =]
theorem isLPTSchedule_iff {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n} :
    IsLPTSchedule p σ ↔ IsLPTOrder p ∧ IsLSSchedule p σ := by rfl

theorem IsLPTSchedule.isLPTOrder {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    (h : IsLPTSchedule p σ) : IsLPTOrder p := h.1

theorem IsLPTSchedule.isLSSchedule {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    (h : IsLPTSchedule p σ) : IsLSSchedule p σ := h.2

theorem IsLPTSchedule.isFeasible {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    (h : IsLPTSchedule p σ) : IsFeasible p σ := h.2.isFeasible

/-- General (permutation-invariant) LPT schedule on arbitrarily ordered jobs: there exists a
reindexing permutation sorting the jobs in non-increasing processing-time order such that $\sigma$
is obtained by applying LS in that order. -/
def IsGeneralLPTSchedule {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) : Prop :=
  ∃ e : Equiv.Perm (Fin n), IsLPTOrder (p ∘ e) ∧
    ∃ σ' : Schedule m n, IsLSSchedule (p ∘ e) σ' ∧ σ = σ'.compEquiv e.symm

theorem isGeneralLPTSchedule_def {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) :
    IsGeneralLPTSchedule p σ =
      (∃ e : Equiv.Perm (Fin n), IsLPTOrder (p ∘ e) ∧
        ∃ σ' : Schedule m n, IsLSSchedule (p ∘ e) σ' ∧ σ = σ'.compEquiv e.symm) := by rfl

theorem IsLPTSchedule.isGeneralLPTSchedule {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    (h : IsLPTSchedule p σ) : IsGeneralLPTSchedule p σ := by
  refine ⟨Equiv.refl (Fin n), h.1, σ, h.2, ?_⟩
  ext j <;> simp

theorem IsGeneralLPTSchedule.isFeasible {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    (h : IsGeneralLPTSchedule p σ) : IsFeasible p σ := by
  obtain ⟨e, _, σ', hσ', rfl⟩ := h
  have hp : (p ∘ e) ∘ e.symm = p := by ext j; simp
  simpa [hp] using hσ'.isFeasible.compEquiv e.symm

/-- Canonical deterministic LPT algorithm sorting jobs stably in non-increasing order of $p_j$
and running the deterministic LS rule. -/
def lptSchedule {m n : ℕ} (hm : 0 < m) (p : Fin n → ℕ) : Schedule m n :=
  (lsSchedule hm (p ∘ Tuple.sortDesc p)).compEquiv (Tuple.sortDesc p).symm

theorem lptSchedule_def {m n : ℕ} (hm : 0 < m) (p : Fin n → ℕ) :
    lptSchedule hm p =
      (lsSchedule hm (p ∘ Tuple.sortDesc p)).compEquiv (Tuple.sortDesc p).symm := by
  rfl

theorem isGeneralLPTSchedule_lptSchedule {m n : ℕ} (hm : 0 < m) (p : Fin n → ℕ) :
    IsGeneralLPTSchedule p (lptSchedule hm p) :=
  ⟨Tuple.sortDesc p, Tuple.antitone_sortDesc p, lsSchedule hm (p ∘ Tuple.sortDesc p),
    isLSSchedule_lsSchedule hm _, rfl⟩

theorem isFeasible_lptSchedule {m n : ℕ} (hm : 0 < m) (p : Fin n → ℕ) :
    IsFeasible p (lptSchedule hm p) :=
  (isGeneralLPTSchedule_lptSchedule hm p).isFeasible

theorem lptSchedule_eq_lsSchedule_of_isLPTOrder {m n : ℕ} (hm : 0 < m) {p : Fin n → ℕ}
    (hord : IsLPTOrder p) : lptSchedule hm p = lsSchedule hm p := by
  have hsort : Tuple.sortDesc p = Equiv.refl (Fin n) := by
    symm
    rw [Tuple.eq_sortDesc_iff]
    exact ⟨hord, fun _ _ hij _ ↦ hij⟩
  rw [lptSchedule_def, hsort]
  ext j <;> simp

theorem isLPTSchedule_lptSchedule_of_isLPTOrder {m n : ℕ} (hm : 0 < m) {p : Fin n → ℕ}
    (hord : IsLPTOrder p) : IsLPTSchedule p (lptSchedule hm p) := by
  rw [lptSchedule_eq_lsSchedule_of_isLPTOrder hm hord]
  exact ⟨hord, isLSSchedule_lsSchedule hm p⟩

/-- General LPT worst-case performance guarantee for $n \ge m \ge 3$ and $p_j \ge 1$ (in LPT
index order):
$C_{\max}^{\mathrm{LPT}} \le \left(3 - \frac{2}{m} + \frac{(m - 1)(m - 2)}{mn}\right) C^*$. -/
theorem lpt_general_bound {m n : ℕ} (hm : 3 ≤ m) (hnm : m ≤ n) {p : Fin n → ℕ}
    (hp : IsPosProc p) {σ : Schedule m n} (hord : IsLPTOrder p) (hσ : IsLSSchedule p σ) :
    (makespan p σ : ℝ) ≤
      (3 - 2 / (m : ℝ) + (((m : ℝ) - 1) * ((m : ℝ) - 2)) / ((m : ℝ) * (n : ℝ))) *
        (optMakespan m p : ℝ) := by
  have hm1 : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnm
  obtain ⟨ℓ, hcrit⟩ := exists_isCriticalJob hn1 p σ
  have hmk := ls_makespan_le_of_critical hm1 hσ hcrit
  obtain ⟨hE, h2n, hemax, _⟩ := optMakespan_lower_bounds hm1 hn1 hp
  have h2nR : (2 : ℝ) * (n : ℝ) ≤ (optMakespan m p : ℝ) := by exact_mod_cast h2n
  have hopt_nn : (0 : ℝ) ≤ (optMakespan m p : ℝ) := by positivity
  let α : ℝ := 1 - 1 / (m : ℝ)
  have hα_pos : 0 < α := by dsimp [α]; rw [sub_pos, div_lt_one hm_pos]; linarith
  have hwait : 4 * α * (ℓ.1 : ℝ) ≤ (2 * α * (ℓ.1 : ℝ) / (n : ℝ)) * (optMakespan m p : ℝ) := by
    have hcoeff_nn : 0 ≤ 2 * α * (ℓ.1 : ℝ) / (n : ℝ) := by positivity
    calc 4 * α * (ℓ.1 : ℝ)
        = (2 * α * (ℓ.1 : ℝ) / (n : ℝ)) * (2 * (n : ℝ)) := by field_simp; ring
      _ ≤ (2 * α * (ℓ.1 : ℝ) / (n : ℝ)) * (optMakespan m p : ℝ) := by gcongr
  by_cases hcase : ℓ.1 + 1 < m
  · have hℓ_le : (ℓ.1 : ℝ) ≤ (m : ℝ) - 2 := by
      have hnat : ℓ.1 + 2 ≤ m := by omega
      have hR : ((ℓ.1 + 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
      push_cast at hR; linarith
    have heℓ : (execLen p ℓ : ℝ) ≤ (optMakespan m p : ℝ) := by
      exact_mod_cast (execLen_le_maxExecLen p ℓ).trans hemax
    have hcoeff_le : 1 + α + 2 * α * (ℓ.1 : ℝ) / (n : ℝ) ≤
        3 - 2 / (m : ℝ) + (((m : ℝ) - 1) * ((m : ℝ) - 2)) / ((m : ℝ) * (n : ℝ)) := by
      have hnum : 2 * (ℓ.1 : ℝ) ≤ (n : ℝ) + (m : ℝ) - 2 := by linarith
      have hstep : 2 * α * (ℓ.1 : ℝ) / (n : ℝ) ≤ α * ((n : ℝ) + (m : ℝ) - 2) / (n : ℝ) := by
        calc 2 * α * (ℓ.1 : ℝ) / (n : ℝ)
            = (α / (n : ℝ)) * (2 * (ℓ.1 : ℝ)) := by ring
          _ ≤ (α / (n : ℝ)) * ((n : ℝ) + (m : ℝ) - 2) := by gcongr
          _ = α * ((n : ℝ) + (m : ℝ) - 2) / (n : ℝ) := by ring
      have hid : 1 + α + α * ((n : ℝ) + (m : ℝ) - 2) / (n : ℝ) =
          3 - 2 / (m : ℝ) + (((m : ℝ) - 1) * ((m : ℝ) - 2)) / ((m : ℝ) * (n : ℝ)) := by
        dsimp [α]; field_simp; ring
      linarith
    calc (makespan p σ : ℝ)
        ≤ (totalExecLen p : ℝ) / m + 4 * α * (ℓ.1 : ℝ) + α * (execLen p ℓ : ℝ) := hmk
      _ ≤ (optMakespan m p : ℝ) + (2 * α * (ℓ.1 : ℝ) / (n : ℝ)) * (optMakespan m p : ℝ) +
            α * (optMakespan m p : ℝ) := by
          gcongr
      _ = (1 + α + 2 * α * (ℓ.1 : ℝ) / (n : ℝ)) * (optMakespan m p : ℝ) := by ring
      _ ≤ (3 - 2 / (m : ℝ) + (((m : ℝ) - 1) * ((m : ℝ) - 2)) / ((m : ℝ) * (n : ℝ))) *
            (optMakespan m p : ℝ) := by gcongr
  · have hm_le_L : m ≤ ℓ.1 + 1 := by omega
    let L : ℕ := ℓ.1 + 1
    have hL_le_n : L ≤ n := ℓ.2
    have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
    have hLR : (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast hm_le_L
    have hLnR : (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast hL_le_n
    have hsum_nat : L * execLen p ℓ ≤ totalExecLen p := by
      have hcard : (prefixJobs n (ℓ.1 + 1)).card = L := card_prefixJobs_of_le ℓ.2
      calc L * execLen p ℓ
          = ∑ _j ∈ prefixJobs n (ℓ.1 + 1), execLen p ℓ := by
            rw [Finset.sum_const, smul_eq_mul, hcard]
        _ ≤ ∑ j ∈ prefixJobs n (ℓ.1 + 1), execLen p j := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [mem_prefixJobs] at hj
            exact hord.execLen_antitone (show j ≤ ℓ from by change j.1 ≤ ℓ.1; omega)
        _ ≤ totalExecLen p := by
            rw [totalExecLen_def]
            exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have heℓ_le : (execLen p ℓ : ℝ) ≤ ((m : ℝ) / (L : ℝ)) * (optMakespan m p : ℝ) := by
      have hE_mul : (totalExecLen p : ℝ) ≤ (m : ℝ) * (optMakespan m p : ℝ) := by
        exact_mod_cast totalExecLen_le_mul_optMakespan hm1 p
      have hsumR : (L : ℝ) * (execLen p ℓ : ℝ) ≤ (totalExecLen p : ℝ) := by
        exact_mod_cast hsum_nat
      calc (execLen p ℓ : ℝ)
          = ((L : ℝ) * (execLen p ℓ : ℝ)) / (L : ℝ) := by field_simp
        _ ≤ ((m : ℝ) * (optMakespan m p : ℝ)) / (L : ℝ) :=
            div_le_div_of_nonneg_right (hsumR.trans hE_mul) hL_pos.le
        _ = ((m : ℝ) / (L : ℝ)) * (optMakespan m p : ℝ) := by ring
    have hα_eℓ : α * (execLen p ℓ : ℝ) ≤ (((m : ℝ) - 1) / (L : ℝ)) * (optMakespan m p : ℝ) := by
      calc α * (execLen p ℓ : ℝ)
          ≤ α * (((m : ℝ) / (L : ℝ)) * (optMakespan m p : ℝ)) := by gcongr
        _ = (((m : ℝ) - 1) / (L : ℝ)) * (optMakespan m p : ℝ) := by
            dsimp [α]; field_simp
    have hℓ_cast : (ℓ.1 : ℝ) = (L : ℝ) - 1 := by
      have : (L : ℝ) = (ℓ.1 : ℝ) + 1 := by exact_mod_cast rfl
      linarith
    have hcoeff_le : 1 + 2 * α * ((L : ℝ) - 1) / (n : ℝ) + ((m : ℝ) - 1) / (L : ℝ) ≤
        3 - 2 / (m : ℝ) + (((m : ℝ) - 1) * ((m : ℝ) - 2)) / ((m : ℝ) * (n : ℝ)) := by
      have hid :
          (3 - 2 / (m : ℝ) + (((m : ℝ) - 1) * ((m : ℝ) - 2)) / ((m : ℝ) * (n : ℝ))) -
            (1 + 2 * α * ((L : ℝ) - 1) / (n : ℝ) + ((m : ℝ) - 1) / (L : ℝ)) =
            (((m : ℝ) - 1) * ((n : ℝ) - (L : ℝ)) * (2 * (L : ℝ) - (m : ℝ))) /
              ((m : ℝ) * (n : ℝ) * (L : ℝ)) := by
        dsimp [α]; field_simp; ring
      have hdiff_nn : 0 ≤
          (((m : ℝ) - 1) * ((n : ℝ) - (L : ℝ)) * (2 * (L : ℝ) - (m : ℝ))) /
            ((m : ℝ) * (n : ℝ) * (L : ℝ)) := by
        have h1 : 0 ≤ (m : ℝ) - 1 := by linarith
        have h2 : 0 ≤ (n : ℝ) - (L : ℝ) := by linarith
        have h3 : 0 ≤ 2 * (L : ℝ) - (m : ℝ) := by linarith
        positivity
      linarith
    calc (makespan p σ : ℝ)
        ≤ (totalExecLen p : ℝ) / m + 4 * α * (ℓ.1 : ℝ) + α * (execLen p ℓ : ℝ) := hmk
      _ ≤ (optMakespan m p : ℝ) + (2 * α * (ℓ.1 : ℝ) / (n : ℝ)) * (optMakespan m p : ℝ) +
            (((m : ℝ) - 1) / (L : ℝ)) * (optMakespan m p : ℝ) := by linarith
      _ = (1 + 2 * α * ((L : ℝ) - 1) / (n : ℝ) + ((m : ℝ) - 1) / (L : ℝ)) *
            (optMakespan m p : ℝ) := by rw [hℓ_cast]; ring
      _ ≤ (3 - 2 / (m : ℝ) + (((m : ℝ) - 1) * ((m : ℝ) - 2)) / ((m : ℝ) * (n : ℝ))) *
            (optMakespan m p : ℝ) := by gcongr

/-- General LPT worst-case performance guarantee in bundled `IsLPTSchedule` form. -/
theorem IsLPTSchedule.general_bound {m n : ℕ} (hm : 3 ≤ m) (hnm : m ≤ n) {p : Fin n → ℕ}
    (hp : IsPosProc p) {σ : Schedule m n} (hσ : IsLPTSchedule p σ) :
    (makespan p σ : ℝ) ≤
      (3 - 2 / (m : ℝ) + (((m : ℝ) - 1) * ((m : ℝ) - 2)) / ((m : ℝ) * (n : ℝ))) *
        (optMakespan m p : ℝ) :=
  lpt_general_bound hm hnm hp hσ.1 hσ.2

/-- Permutation-invariant general LPT worst-case performance guarantee on arbitrarily ordered jobs
for $n \ge m \ge 3$ and $p_j \ge 1$. -/
theorem lpt_general_bound_unindexed {m n : ℕ} (hm : 3 ≤ m) (hnm : m ≤ n) {p : Fin n → ℕ}
    (hp : IsPosProc p) {σ : Schedule m n} (hσ : IsGeneralLPTSchedule p σ) :
    (makespan p σ : ℝ) ≤
      (3 - 2 / (m : ℝ) + (((m : ℝ) - 1) * ((m : ℝ) - 2)) / ((m : ℝ) * (n : ℝ))) *
        (optMakespan m p : ℝ) := by
  obtain ⟨e, hord, σ', hσ', rfl⟩ := hσ
  have hp' : IsPosProc (p ∘ e) := (isPosProc_comp_equiv e).mpr hp
  have hmk : makespan p (σ'.compEquiv e.symm) = makespan (p ∘ e) σ' := by
    have hp_symm : (p ∘ e) ∘ e.symm = p := by ext j; simp
    simpa [hp_symm] using makespan_compEquiv (p ∘ e) σ' e.symm
  have hopt : optMakespan m (p ∘ e) = optMakespan m p := optMakespan_comp_equiv m p e
  rw [hmk, ← hopt]
  exact lpt_general_bound hm hnm hp' hord hσ'

/-- Worst-case performance guarantee for the canonical deterministic LPT schedule `lptSchedule`. -/
theorem makespan_lptSchedule_le {m n : ℕ} (hm : 3 ≤ m) (hnm : m ≤ n) {p : Fin n → ℕ}
    (hp : IsPosProc p) :
    (makespan p (lptSchedule (Nat.zero_lt_of_lt hm) p) : ℝ) ≤
      (3 - 2 / (m : ℝ) + (((m : ℝ) - 1) * ((m : ℝ) - 2)) / ((m : ℝ) * (n : ℝ))) *
        (optMakespan m p : ℝ) :=
  lpt_general_bound_unindexed hm hnm hp (isGeneralLPTSchedule_lptSchedule _ p)

/-- Convergence of the finite-instance LPT ratio bound to $3 - 2/m$ as $n \to \infty$. -/
theorem lpt_bound_coeff_tendsto (m : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ 3 - 2 / (m : ℝ) + (((m : ℝ) - 1) * ((m : ℝ) - 2)) / ((m : ℝ) * (n : ℝ)))
      Filter.atTop (nhds (3 - 2 / (m : ℝ))) := by
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ ((((m : ℝ) - 1) * ((m : ℝ) - 2)) / (m : ℝ)) / (n : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hadd := Filter.Tendsto.const_add (3 - 2 / (m : ℝ)) hdiv
  simpa only [add_zero, div_div] using hadd

/-- Asymptotic LPT worst-case ratio bound for fixed $m \ge 3$:
$\limsup_{k \to \infty} C_{\max}^{\mathrm{LPT}}(k) / C^*(k) \le 3 - 2/m$. -/
theorem lpt_asymptotic_limsup_le {m : ℕ} (hm : 3 ≤ m) {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    {p : ∀ k, Fin (n k) → ℕ} (hp : ∀ k, IsPosProc (p k))
    {σ : ∀ k, Schedule m (n k)} (hσ : ∀ k, IsGeneralLPTSchedule (p k) (σ k)) :
    let u : ℕ → ℝ := fun k ↦ (makespan (p k) (σ k) : ℝ) / (optMakespan m (p k) : ℝ)
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u ∧
      Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u ∧
      BddAbove (Set.range u) ∧
      1 ≤ Filter.limsup u Filter.atTop ∧
      Filter.limsup u Filter.atTop ≤ 3 - 2 / (m : ℝ) := by
  intro u
  have hm_pos : 0 < m := by omega
  have hmR_pos : (0 : ℝ) < m := by positivity
  have hu_le_four : ∀ k, u k ≤ 4 := by
    intro k
    rcases Nat.eq_zero_or_pos (n k) with hn0 | hnpos
    · have hc0 : optMakespan m (p k) = 0 := by
        have hle := optMakespan_le_makespan (isFeasible_seqSchedule hm_pos (p k))
        have hmk : makespan (p k) (seqSchedule hm_pos (p k)) = 0 :=
          Nat.eq_zero_of_le_zero (makespan_le_iff.mpr fun j ↦ False.elim (by have := j.2; omega))
        omega
      simp only [u, hc0, Nat.cast_zero, div_zero]; norm_num
    · obtain ⟨e, _, σ', hσ', hσ_eq⟩ := hσ k
      have hp' : IsPosProc (p k ∘ e) := (isPosProc_comp_equiv e).mpr (hp k)
      have hmk : makespan (p k) (σ k) = makespan (p k ∘ e) σ' := by
        have hp_symm : (p k ∘ e) ∘ e.symm = p k := by ext j; simp
        rw [hσ_eq]
        simpa [hp_symm] using makespan_compEquiv (p k ∘ e) σ' e.symm
      have hopt : optMakespan m (p k ∘ e) = optMakespan m (p k) := optMakespan_comp_equiv m (p k) e
      have hopt_pos : (0 : ℝ) < (optMakespan m (p k) : ℝ) := by
        exact_mod_cast optMakespan_pos hm_pos hnpos (p k)
      have hbd : (makespan (p k) (σ k) : ℝ) ≤
          (4 - 3 / (m : ℝ) - (2 * ((m : ℝ) - 1)) / ((m : ℝ) * (n k : ℝ))) *
            (optMakespan m (p k) : ℝ) := by
        rw [hmk, ← hopt]
        exact ls_general_bound hm hnpos hp' hσ'
      have hdiv : u k ≤ 4 - 3 / (m : ℝ) - (2 * ((m : ℝ) - 1)) / ((m : ℝ) * (n k : ℝ)) :=
        (div_le_iff₀ hopt_pos).mpr hbd
      have hnonneg₁ : (0 : ℝ) ≤ 3 / (m : ℝ) := by positivity
      have hnonneg₂ : (0 : ℝ) ≤ (2 * ((m : ℝ) - 1)) / ((m : ℝ) * (n k : ℝ)) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        positivity
      linarith
  have hbdd_above : BddAbove (Set.range u) := ⟨4, by rintro _ ⟨k, rfl⟩; exact hu_le_four k⟩
  let g : ℕ → ℝ := fun k ↦
    3 - 2 / (m : ℝ) + (((m : ℝ) - 1) * ((m : ℝ) - 2)) / ((m : ℝ) * (n k : ℝ))
  have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds (3 - 2 / (m : ℝ))) :=
    (lpt_bound_coeff_tendsto m).comp hn
  have hev_le_g : ∀ᶠ k in Filter.atTop, u k ≤ g k := by
    filter_upwards [hn.eventually_ge_atTop m] with k hk
    have hnpos : 1 ≤ n k := by omega
    have hopt_pos : (0 : ℝ) < (optMakespan m (p k) : ℝ) := by
      exact_mod_cast optMakespan_pos hm_pos hnpos (p k)
    exact (div_le_iff₀ hopt_pos).mpr (lpt_general_bound_unindexed hm hk (hp k) (hσ k))
  have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u :=
    ⟨4, Filter.eventually_map.mpr (Filter.Eventually.of_forall hu_le_four)⟩
  have hu_nonneg : ∀ k, 0 ≤ u k := fun k ↦ by positivity
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall hu_nonneg)⟩
  have hcobdd_le : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u := hbdd_ge.isCoboundedUnder_le
  have hev_ge_one : ∀ᶠ k in Filter.atTop, 1 ≤ u k := by
    filter_upwards [hn.eventually_ge_atTop 1] with k hk
    have hopt_pos : (0 : ℝ) < (optMakespan m (p k) : ℝ) := by
      exact_mod_cast optMakespan_pos hm_pos hk (p k)
    have hle : (optMakespan m (p k) : ℝ) ≤ (makespan (p k) (σ k) : ℝ) := by
      exact_mod_cast optMakespan_le_makespan (hσ k).isFeasible
    exact (one_le_div hopt_pos).mpr hle
  have h1_le_lim : 1 ≤ Filter.limsup u Filter.atTop :=
    Filter.le_limsup_of_frequently_le hev_ge_one.frequently hbdd_le
  have hlimsup_le : Filter.limsup u Filter.atTop ≤ 3 - 2 / (m : ℝ) := by
    calc Filter.limsup u Filter.atTop
        ≤ Filter.limsup g Filter.atTop :=
          Filter.limsup_le_limsup hev_le_g hcobdd_le hg_tendsto.isBoundedUnder_le
      _ = 3 - 2 / (m : ℝ) := hg_tendsto.limsup_eq
  exact ⟨hbdd_le, hcobdd_le, hbdd_above, h1_le_lim, hlimsup_le⟩

/-- Indexed-order specialization of the asymptotic LPT worst-case ratio bound. -/
theorem lpt_asymptotic_limsup_le_indexed {m : ℕ} (hm : 3 ≤ m) {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    {p : ∀ k, Fin (n k) → ℕ} (hp : ∀ k, IsPosProc (p k))
    {σ : ∀ k, Schedule m (n k)} (hσ : ∀ k, IsLPTSchedule (p k) (σ k)) :
    Filter.limsup (fun k ↦ (makespan (p k) (σ k) : ℝ) / (optMakespan m (p k) : ℝ))
      Filter.atTop ≤ 3 - 2 / (m : ℝ) :=
  (lpt_asymptotic_limsup_le hm hn hp fun k ↦ (hσ k).isGeneralLPTSchedule).2.2.2.2

/-! ### 4. Three-Machine Specialization and Comparison with $5/2$ -/

/-- Three-machine LPT bound ($n \ge 3$, $p_j \ge 1$):
$C_{\max}^{\mathrm{LPT}} \le \left(\frac{7}{3} + \frac{2}{3n}\right) C^*$. -/
theorem lpt_three_bound {n : ℕ} (hn : 3 ≤ n) {p : Fin n → ℕ} (hp : IsPosProc p)
    {σ : Schedule 3 n} (hσ : IsGeneralLPTSchedule p σ) :
    (makespan p σ : ℝ) ≤ (7 / 3 + 2 / (3 * (n : ℝ))) * (optMakespan 3 p : ℝ) := by
  have h := lpt_general_bound_unindexed (m := 3) le_rfl hn hp hσ
  have hcoeff : (3 : ℝ) - 2 / ((3 : ℕ) : ℝ) +
      ((((3 : ℕ) : ℝ) - 1) * (((3 : ℕ) : ℝ) - 2)) / (((3 : ℕ) : ℝ) * (n : ℝ)) =
      7 / 3 + 2 / (3 * (n : ℝ)) := by
    push_cast; field_simp; ring
  rwa [hcoeff] at h

/-- On three machines ($n \ge 1$), the general LPT coefficient $\frac{7}{3} + \frac{2}{3n}$ is
at most $\frac{5}{2}$ if and only if $n \ge 4$. -/
theorem lpt_three_coeff_le_five_halves_iff {n : ℕ} (hn : 1 ≤ n) :
    (7 : ℝ) / 3 + 2 / (3 * (n : ℝ)) ≤ 5 / 2 ↔ 4 ≤ n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  constructor
  · intro h
    have h12 : (12 : ℝ) ≤ 3 * (n : ℝ) := by
      have hsub : 2 / (3 * (n : ℝ)) ≤ 1 / 6 := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at hsub
      linarith
    have hR : (4 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast hR
  · intro h4
    have h4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4
    have hsub : 2 / (3 * (n : ℝ)) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith

/-- At $n = 3$ on three machines, $\frac{5}{2} < \frac{7}{3} + \frac{2}{3 \cdot 3}$. -/
theorem five_halves_lt_lpt_three_coeff_at_three :
    (5 : ℝ) / 2 < 7 / 3 + 2 / (3 * (3 : ℝ)) := by norm_num

private theorem ls_three_at_three_le_five_halves {p : Fin 3 → ℕ} (hp : IsPosProc p)
    {σ : Schedule 3 3} (hσ : IsLSSchedule p σ) :
    (makespan p σ : ℝ) ≤ (5 / 2 : ℝ) * (optMakespan 3 p : ℝ) := by
  have hpref := isLSSchedule_iff_isLSPrefix.mp hσ
  have hC6 : 6 ≤ optMakespan 3 p := two_mul_le_optMakespan (m := 3) (by decide) p
  have hemax : maxExecLen p ≤ optMakespan 3 p := maxExecLen_le_optMakespan (m := 3) (by decide) p
  have h0_le : σ.loadTime 0 = 0 := by
    have hls0 := hpref.loadTime_eq (j := (0 : Fin 3)) (by decide)
    rw [show ((0 : Fin 3) : ℕ) = 0 from rfl] at hls0
    have hp0 : prefixBusySlots p σ 0 = ∅ := prefixBusySlots_zero p σ
    have hc0 : prefixMachineComp p σ 0 (σ.machine 0) = 0 := prefixMachineComp_zero p σ _
    rw [hls0, hp0, hc0]
    exact le_antisymm (earliestFeasible_le_of_isServerFeasible le_rfl (by simp))
      (le_earliestFeasible _ _ _)
  have h1_le : σ.loadTime 1 ≤ 2 := by
    have hls1 := hpref.loadTime_eq_of_prefixMinComp (j := (1 : Fin 3)) (by decide)
    rw [show ((1 : Fin 3) : ℕ) = 1 from rfl] at hls1
    have hmin1 : prefixMinComp p σ 1 = 0 := by
      let S : Finset (Fin 3) := {σ.machine 0}
      have hcard : S.card < (Finset.univ : Finset (Fin 3)).card := by simp [S]
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      have hi₀_ne : i₀ ≠ σ.machine 0 := by simpa [S] using hi₀
      have hci₀ : prefixMachineComp p σ 1 i₀ = 0 := by
        rw [← Nat.le_zero, prefixMachineComp_le_iff]
        intro j hj hmach
        have hj0 : j = 0 := Fin.ext (by change j.1 = 0; omega)
        subst hj0
        exact False.elim (hi₀_ne hmach.symm)
      exact le_antisymm ((prefixMinComp_le_prefixMachineComp p σ 1 i₀).trans hci₀.le)
        (Nat.zero_le _)
    rw [hls1, hmin1]
    have h1_feas : IsServerFeasible (prefixBusySlots p σ 1) (offset p 1) 1 ∨
        IsServerFeasible (prefixBusySlots p σ 1) (offset p 1) 2 := by
      have hd0 : 1 ≤ offset p 0 := one_le_offset p 0
      have hd1 : 2 ≤ offset p 1 := two_le_offset hp 1
      have hsub : ∀ t, t ∈ prefixBusySlots p σ 1 → t = 0 ∨ t = offset p 0 := by
        intro t ht
        rw [mem_prefixBusySlots] at ht
        obtain ⟨j, hj, hLU⟩ := ht
        have hj0 : j = 0 := Fin.ext (by change j.1 = 0; omega)
        subst hj0
        rcases hLU with rfl | rfl
        · exact Or.inl h0_le
        · exact Or.inr (by rw [unloadTime_def, h0_le, zero_add])
      by_cases h1 : IsServerFeasible (prefixBusySlots p σ 1) (offset p 1) 1
      · exact Or.inl h1
      · right
        rw [isServerFeasible_iff, not_and_or, not_not, not_not] at h1
        rw [isServerFeasible_iff]
        have h_eq : offset p 0 = 1 ∨ offset p 0 = 1 + offset p 1 := by
          rcases h1 with hmem | hmem <;> rcases hsub _ hmem with h0 | h0 <;> omega
        constructor <;> intro hmem <;> rcases hsub _ hmem with h0 | h0 <;> omega
    rcases h1_feas with h1 | h2
    · exact (earliestFeasible_le_of_isServerFeasible (Nat.zero_le _) h1).trans (by decide)
    · exact earliestFeasible_le_of_isServerFeasible (Nat.zero_le _) h2
  have h2_le : σ.loadTime 2 ≤ 2 + maxExecLen p := by
    have hls2 := hpref.loadTime_eq_of_prefixMinComp (j := (2 : Fin 3)) (by decide)
    rw [show ((2 : Fin 3) : ℕ) = 2 from rfl] at hls2
    have hmin2 : prefixMinComp p σ 2 = 0 := by
      let S : Finset (Fin 3) := {σ.machine 0, σ.machine 1}
      have hcard_S : S.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      have hcard : S.card < (Finset.univ : Finset (Fin 3)).card := by simp; omega
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      have hi₀_0 : i₀ ≠ σ.machine 0 := by intro h; apply hi₀; simp [S, h]
      have hi₀_1 : i₀ ≠ σ.machine 1 := by intro h; apply hi₀; simp [S, h]
      have hci₀ : prefixMachineComp p σ 2 i₀ = 0 := by
        rw [← Nat.le_zero, prefixMachineComp_le_iff]
        intro j hj hmach
        have hcases : j = 0 ∨ j = 1 := by
          rcases (by omega : j.1 = 0 ∨ j.1 = 1) with h | h <;> [left; right] <;> exact Fin.ext h
        rcases hcases with rfl | rfl
        · exact False.elim (hi₀_0 hmach.symm)
        · exact False.elim (hi₀_1 hmach.symm)
      exact le_antisymm ((prefixMinComp_le_prefixMachineComp p σ 2 i₀).trans hci₀.le)
        (Nat.zero_le _)
    rw [hls2, hmin2]
    let M : ℕ := 2 + maxExecLen p
    have hM_feas : IsServerFeasible (prefixBusySlots p σ 2) (offset p 2) M := by
      have hlt_M : ∀ t ∈ prefixBusySlots p σ 2, t < M := by
        intro t ht
        rw [mem_prefixBusySlots] at ht
        obtain ⟨j, hj, hLU⟩ := ht
        have hlt_comp : t < compTime p σ j := by
          rcases hLU with rfl | rfl
          · exact loadTime_lt_compTime p σ j
          · exact unloadTime_lt_compTime p σ j
        have hcomp_le : compTime p σ j ≤ M := by
          have hj_le : σ.loadTime j ≤ 2 := by
            rcases (by omega : j.1 = 0 ∨ j.1 = 1) with h | h
            · have : j = 0 := Fin.ext h; subst this; omega
            · have : j = 1 := Fin.ext h; subst this; omega
          have hej : execLen p j ≤ maxExecLen p := execLen_le_maxExecLen p j
          rw [compTime_def]; omega
        exact hlt_comp.trans_le hcomp_le
      rw [isServerFeasible_iff]
      exact ⟨fun h ↦ absurd (hlt_M _ h) (by omega), fun h ↦ absurd (hlt_M _ h) (by omega)⟩
    exact earliestFeasible_le_of_isServerFeasible (Nat.zero_le _) hM_feas
  have hmk_nat : makespan p σ ≤ 2 + 2 * optMakespan 3 p := by
    rw [makespan_le_iff]
    intro j
    fin_cases j <;> simp only [compTime_def]
    · change σ.loadTime 0 + execLen p 0 ≤ 2 + 2 * optMakespan 3 p
      have := (execLen_le_maxExecLen p 0).trans hemax; omega
    · change σ.loadTime 1 + execLen p 1 ≤ 2 + 2 * optMakespan 3 p
      have := (execLen_le_maxExecLen p 1).trans hemax; omega
    · change σ.loadTime 2 + execLen p 2 ≤ 2 + 2 * optMakespan 3 p
      have := (execLen_le_maxExecLen p 2).trans hemax; omega
  have hmkR : (makespan p σ : ℝ) ≤ 2 + 2 * (optMakespan 3 p : ℝ) := by exact_mod_cast hmk_nat
  have hC6R : (6 : ℝ) ≤ (optMakespan 3 p : ℝ) := by exact_mod_cast hC6
  linarith

/-- Combined three-machine LPT bound ($n \ge 3$, $p_j \ge 1$):
$C_{\max}^{\mathrm{LPT}} \le \min\!\left(\frac{5}{2}, \frac{7}{3} + \frac{2}{3n}\right) C^*$. -/
theorem lpt_three_combined_bound {n : ℕ} (hn : 3 ≤ n) {p : Fin n → ℕ} (hp : IsPosProc p)
    {σ : Schedule 3 n} (hσ : IsGeneralLPTSchedule p σ) :
    (makespan p σ : ℝ) ≤
      min (5 / 2 : ℝ) (7 / 3 + 2 / (3 * (n : ℝ))) * (optMakespan 3 p : ℝ) := by
  by_cases hn4 : 4 ≤ n
  · have hle : (7 : ℝ) / 3 + 2 / (3 * (n : ℝ)) ≤ 5 / 2 :=
      (lpt_three_coeff_le_five_halves_iff (by omega)).mpr hn4
    rw [min_eq_right hle]
    exact lpt_three_bound hn hp hσ
  · have hn3 : n = 3 := by omega
    subst hn3
    have hlt := five_halves_lt_lpt_three_coeff_at_three
    rw [min_eq_left (by push_cast; exact hlt.le)]
    obtain ⟨e, _, σ', hσ', rfl⟩ := hσ
    have hp' : IsPosProc (p ∘ e) := (isPosProc_comp_equiv e).mpr hp
    have hmk : makespan p (σ'.compEquiv e.symm) = makespan (p ∘ e) σ' := by
      have hp_symm : (p ∘ e) ∘ e.symm = p := by ext j; simp
      simpa [hp_symm] using makespan_compEquiv (p ∘ e) σ' e.symm
    have hopt : optMakespan 3 (p ∘ e) = optMakespan 3 p := optMakespan_comp_equiv 3 p e
    rw [hmk, ← hopt]
    exact ls_three_at_three_le_five_halves hp' hσ'

/-! ### 5. Non-Degenerate Intended-Domain Witness ($m = 3, n = 4$) -/

/-- Non-degenerate 3-machine, 4-job instance $p = (4, 3, 2, 1)$ verifying joint satisfiability of
the LPT and LS hypotheses (`3 ≤ m`, `m ≤ n`, `IsPosProc`, `IsLPTOrder`, `IsLPTSchedule`). -/
theorem exists_nontrivial_lpt_witness :
    ∃ (p : Fin 4 → ℕ) (σ : Schedule 3 4),
      IsPosProc p ∧ IsLPTOrder p ∧ IsLPTSchedule p σ ∧ 0 < makespan p σ := by
  let p : Fin 4 → ℕ := ![4, 3, 2, 1]
  let σ : Schedule 3 4 := lsSchedule (by decide) p
  refine ⟨p, σ, ?_, ?_, ⟨?_, isLSSchedule_lsSchedule (by decide) p⟩, ?_⟩
  · rw [isPosProc_iff]; intro j; fin_cases j <;> simp [p]
  · intro j₁ j₂ hle; fin_cases j₁ <;> fin_cases j₂ <;> simp_all [p]
  · intro j₁ j₂ hle; fin_cases j₁ <;> fin_cases j₂ <;> simp_all [p]
  · exact (Nat.zero_le _).trans_lt
      ((loadTime_lt_compTime p σ 0).trans_le (compTime_le_makespan p σ 0))

end Papers.arxiv_2608_12087
