module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Corentin Juvigny, Antonín Novák, Jan Mandík, Zdeněk Hanzálek, "Resource-constrained Project
Scheduling with Time-of-Use Energy Tariffs and Machine States: A Logic-based Benders Decomposition
Approach", arXiv:2601.06542, https://arxiv.org/abs/2601.06542. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2601_06542.ConstraintModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4 Monolithic CP Completeness and Figure 5 Witness

Completeness direction and concrete 8-task Figure 5 witness for the Section 4 Monolithic
Constraint Programming model of Corentin Juvigny, Antonín Novák, Jan Mandík, and Zdeněk Hanzálek
(*Resource-constrained Project Scheduling with Time-of-Use Energy Tariffs and Machine States: A
Logic-based Benders Decomposition Approach*, `arXiv:2601.06542v2`):

1. **Completeness & equivalence**:
   `Papers.arxiv_2601_06542.isMonolithicCPFeasible_of_isFullFeasible`,
   `Papers.arxiv_2601_06542.monolithicCPObj_le_of_isFullFeasible`,
   `Papers.arxiv_2601_06542.isFullFeasible_iff_monolithicCP`,
   `Papers.arxiv_2601_06542.exists_isFullFeasible_iff_monolithicCP`, and
   `Papers.arxiv_2601_06542.isFullFeasible_obj_le_iff_monolithicCP`,
   proving that every fully feasible schedule-and-trajectory pair `(σ, p)` admits a
   symmetry-broken, contiguous optional transition interval assignment `ζ` with
   `IsMonolithicCPFeasible I σ ζ` and `monolithicCPTEC I σ ζ ≤ p.energyCost I.energyCost`,
   and establishing two-way feasibility and normalized bi-objective equivalence with
   `IsFullFeasible`.
2. **Figure 5 witness**: `Papers.arxiv_2601_06542.exampleCPIntervals` and
   `Papers.arxiv_2601_06542.example_monolithic_cp_witness` verifying the 8-task illustration
   `\zeta_{3,1} = [0, 3]`, `\zeta_{2,1} = [6, 8]`, `\zeta_{6,1} = [10, 16]` with
   `cpMaxTransLen = 11`, `monolithicCPTEC ≤ 172`, and `makespan = 12`.

## Main declarations

- **Completeness & equivalence**:
  `Papers.arxiv_2601_06542.isMonolithicCPFeasible_of_isFullFeasible`,
  `Papers.arxiv_2601_06542.monolithicCPObj_le_of_isFullFeasible`,
  `Papers.arxiv_2601_06542.isFullFeasible_iff_monolithicCP`,
  `Papers.arxiv_2601_06542.exists_isFullFeasible_iff_monolithicCP`,
  `Papers.arxiv_2601_06542.isFullFeasible_obj_le_iff_monolithicCP`.
- **Figure 5 witness**: `Papers.arxiv_2601_06542.exampleCPIntervals`,
  `Papers.arxiv_2601_06542.example_monolithic_cp_witness`.

## Source correspondence

Corresponds to `main_arxiv.tex`, Section 4
(`\label{sec:constraint_programming}`, lines 580–690) and Figure 5 (`\label{fig:spaces_variables}`,
lines 594–637).

## Source formalization notes

None. In `arXiv:2601.06542v2`, Figure 5 (`\label{fig:spaces_variables}`, `main_arxiv.tex:627`)
labels `[0, 3]` as `\zeta_{3,1}`, matching `exampleCPIntervals` (`fig4_and_fig5_v2_verified`).
-/

@[expose] public section

namespace Papers.arxiv_2601_06542

/-! ### 1. Completeness of the Section 4 Monolithic CP model -/

section Completeness

variable {Task Res : Type*} [Fintype Task]

private lemma cp_transTime_off_proc_ne_top {D : TransitionDiagram}
    (h_out : ∀ s', D.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    {s₁ : MachineState} {t₁ : ℕ} {s₂ : MachineState} {t₂ : ℕ}
    (p : StatePath D s₁ t₁ s₂ t₂) :
    s₁ = .off → s₂ ≠ .off → D.transTime .off .proc ≠ ⊤ := by
  induction p with
  | nil => intro hs₁ hs₂; exact absurd hs₁ hs₂
  | @cons s' t' s'' p' d hd ih =>
    intro hs₁ hs₂
    by_cases hs' : s' = .off
    · subst hs'
      have hne : D.transTime .off s'' ≠ ⊤ := by rw [hd]; exact WithTop.coe_ne_top
      rcases h_out s'' hne with rfl | rfl
      · exact absurd rfl hs₂
      · exact hne
    · exact ih hs₁ hs'

private lemma cp_warmUp_shutDown_ne_top {D : TransitionDiagram}
    (h_out : ∀ s', D.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, D.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    {s₁ : MachineState} {t₁ : ℕ} {s₂ : MachineState} {t₂ : ℕ}
    (p : StatePath D s₁ t₁ s₂ t₂) :
    s₁ = .off → s₂ = .off → ∀ {i : ℕ}, p.isProcInterval i →
      D.transTime .off .proc ≠ ⊤ ∧ D.transTime .proc .off ≠ ⊤ := by
  induction p with
  | nil =>
    intro _ _ i hi
    simp only [StatePath.isProcInterval_iff] at hi; omega
  | @cons s' t' s'' p' d hd ih =>
    intro hs₁ hs₂ i hi
    subst hs₂
    simp only [StatePath.isProcInterval_iff] at hi
    by_cases hit' : i ≤ t'
    · have htr : p'.transAt i = (.proc, .proc) := by
        simpa [StatePath.transAt_cons_of_le p' hd hit'] using hi.2.2
      have hpi : p'.isProcInterval i := ⟨hi.1, hit', htr⟩
      by_cases hs' : s' = .off
      · exact ih hs₁ hs' hpi
      · refine ⟨cp_transTime_off_proc_ne_top h_out p' hs₁ hs', ?_⟩
        have hne : D.transTime s' .off ≠ ⊤ := by rw [hd]; exact WithTop.coe_ne_top
        rcases h_in s' hne with rfl | rfl
        · exact absurd rfl hs'
        · exact hne
    · have htr := StatePath.transAt_cons_of_mem p' hd (by omega) hi.2.1
      rw [hi.2.2] at htr
      have hcontra : MachineState.off = MachineState.proc := (Prod.ext_iff.mp htr).2.symm
      cases hcontra

private lemma gaps_nodup_of_pairwise {gaps : List (ℕ × ℕ)}
    (hpair : gaps.Pairwise (fun a b ↦ a.2 < b.1))
    (hlt : ∀ ab ∈ gaps, ab.1 < ab.2) : gaps.Nodup := by
  induction gaps with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.pairwise_cons] at hpair
    refine List.nodup_cons.mpr ⟨fun ha ↦ ?_,
      ih hpair.2 fun ab hab ↦ hlt ab (List.mem_cons_of_mem _ hab)⟩
    have h1 := hpair.1 a ha
    have h2 := hlt a List.mem_cons_self
    omega

private lemma gaps_disjoint_distinct {gaps : List (ℕ × ℕ)}
    (hpair : gaps.Pairwise (fun a b ↦ a.2 < b.1))
    {ab₁ ab₂ : ℕ × ℕ} (h1 : ab₁ ∈ gaps) (h2 : ab₂ ∈ gaps) (hne : ab₁ ≠ ab₂) :
    ab₁.2 < ab₂.1 ∨ ab₂.2 < ab₁.1 := by
  induction gaps with
  | nil => cases h1
  | cons a rest ih =>
    rw [List.pairwise_cons] at hpair
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact absurd rfl hne
      · exact Or.inl (hpair.1 ab₂ h2')
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact Or.inr (hpair.1 ab₁ h1')
      · exact ih hpair.2 h1' h2'

private lemma gaps_sum_partition {I : RCPSPTOUInstance Task Res} {σ : Task → ℕ}
    (hrcpsp : IsRCPSPFeasible I σ) {gaps : List (ℕ × ℕ)} (hgap : IsGapDecomposition I σ gaps)
    (hbounds : ∀ j ∈ energyTasksFinset I, 1 ≤ σ j ∧ σ j + I.procTime j < I.horizon) :
    (∑ j ∈ energyTasksFinset I, I.procTime j) +
        (gaps.map fun ab ↦ ab.2 - ab.1).sum = I.horizon := by
  classical
  have hnodup : gaps.Nodup := gaps_nodup_of_pairwise hgap.1 fun ab hab ↦ (hgap.2.1 ab hab).1
  let segWin : Task ⊕ (ℕ × ℕ) → Finset ℕ
    | .inl j => Finset.Icc (σ j + 1) (σ j + I.procTime j)
    | .inr ab => Finset.Icc (ab.1 + 1) ab.2
  let allSegs : Finset (Task ⊕ (ℕ × ℕ)) := (energyTasksFinset I).disjSum gaps.toFinset
  have hdisj : Set.PairwiseDisjoint (allSegs : Set (Task ⊕ (ℕ × ℕ))) segWin := by
    intro a ha b hb hne
    rw [Finset.mem_coe, Finset.mem_disjSum] at ha hb
    rw [Function.onFun, Finset.disjoint_left]
    intro i hia hib
    rcases a with j₁ | ab₁ <;> rcases b with j₂ | ab₂
    · rcases ha with ⟨j₁', hj₁, ha⟩ | ⟨_, _, ha⟩ <;> cases ha
      rcases hb with ⟨j₂', hj₂, hb⟩ | ⟨_, _, hb⟩ <;> cases hb
      have hb₁ := hbounds j₁ hj₁
      simp only [segWin, Finset.mem_Icc] at hia hib
      have hiH : i ∈ horizonSet I.horizon := (mem_horizonSet).mpr ⟨by omega, by omega⟩
      exact hne (congrArg Sum.inl (hrcpsp.eq_of_mem_activeTasksAt hiH
        ((mem_energyTasksFinset I).mp hj₁) ((mem_energyTasksFinset I).mp hj₂)
        ((mem_activeTasksAt I σ).mpr hia) ((mem_activeTasksAt I σ).mpr hib)))
    · rcases ha with ⟨j₁', hj₁, ha⟩ | ⟨_, _, ha⟩ <;> cases ha
      rcases hb with ⟨_, _, hb⟩ | ⟨ab₂', hab₂, hb⟩ <;> cases hb
      have hb₁ := hbounds j₁ hj₁
      have hab₂' := List.mem_toFinset.mp hab₂
      simp only [segWin, Finset.mem_Icc] at hia hib
      have hiH : i ∈ Finset.Icc 1 I.horizon := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact (hgap.2.2 i hiH).mp ⟨j₁, hj₁, hia⟩ ab₂ hab₂' hib
    · rcases ha with ⟨_, _, ha⟩ | ⟨ab₁', hab₁, ha⟩ <;> cases ha
      rcases hb with ⟨j₂', hj₂, hb⟩ | ⟨_, _, hb⟩ <;> cases hb
      have hb₂ := hbounds j₂ hj₂
      have hab₁' := List.mem_toFinset.mp hab₁
      simp only [segWin, Finset.mem_Icc] at hia hib
      have hiH : i ∈ Finset.Icc 1 I.horizon := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact (hgap.2.2 i hiH).mp ⟨j₂, hj₂, hib⟩ ab₁ hab₁' hia
    · rcases ha with ⟨_, _, ha⟩ | ⟨ab₁', hab₁, ha⟩ <;> cases ha
      rcases hb with ⟨_, _, hb⟩ | ⟨ab₂', hab₂, hb⟩ <;> cases hb
      have hab₁' := List.mem_toFinset.mp hab₁
      have hab₂' := List.mem_toFinset.mp hab₂
      have hdis := gaps_disjoint_distinct hgap.1 hab₁' hab₂' fun h ↦ hne (congrArg Sum.inr h)
      simp only [segWin, Finset.mem_Icc] at hia hib
      omega
  have heq : allSegs.biUnion segWin = Finset.Icc 1 I.horizon := by
    ext i
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨seg, hseg, hi_win⟩
      rw [Finset.mem_disjSum] at hseg
      rcases hseg with ⟨j, hj, rfl⟩ | ⟨ab, hab, rfl⟩
      · have hb := hbounds j hj
        simp only [segWin, Finset.mem_Icc] at hi_win ⊢; omega
      · have hab' := hgap.2.1 ab (List.mem_toFinset.mp hab)
        simp only [segWin, Finset.mem_Icc] at hi_win ⊢; omega
    · intro hi
      by_cases hex : ∃ j ∈ energyTasksFinset I, σ j + 1 ≤ i ∧ i ≤ σ j + I.procTime j
      · obtain ⟨j, hj, h1, h2⟩ := hex
        exact ⟨.inl j, Finset.mem_disjSum.mpr (Or.inl ⟨j, hj, rfl⟩), Finset.mem_Icc.mpr ⟨h1, h2⟩⟩
      · have hex_gap : ∃ ab ∈ gaps, ab.1 + 1 ≤ i ∧ i ≤ ab.2 := by
          by_contra hnone; push Not at hnone
          exact hex ((hgap.2.2 i hi).mpr fun ab hab ⟨h1, h2⟩ ↦
            Nat.not_le_of_lt (hnone ab hab h1) h2)
        obtain ⟨ab, hab, h1, h2⟩ := hex_gap
        exact ⟨.inr ab, Finset.mem_disjSum.mpr (Or.inr ⟨ab, List.mem_toFinset.mpr hab, rfl⟩),
          Finset.mem_Icc.mpr ⟨h1, h2⟩⟩
  have hcard := congrArg Finset.card heq
  rw [Finset.card_biUnion hdisj] at hcard
  simp only [allSegs, Finset.sum_disjSum, Nat.card_Icc] at hcard
  have hcj : ∑ j ∈ energyTasksFinset I, (segWin (.inl j)).card =
      ∑ j ∈ energyTasksFinset I, I.procTime j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [segWin, Nat.card_Icc]; omega
  have hca : ∑ ab ∈ gaps.toFinset, (segWin (.inr ab)).card =
      (gaps.map fun ab ↦ ab.2 - ab.1).sum := by
    rw [List.sum_toFinset _ hnodup]
    congr 1
    refine List.map_congr_left fun ab hab ↦ ?_
    have := (hgap.2.1 ab hab).1
    simp only [segWin, Nat.card_Icc]; omega
  rw [hcj, hca] at hcard
  omega

private lemma nat_le_list_sum {x : ℕ} {l : List ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp
    · simp only [List.sum_cons]; have := ih hx'; omega

private lemma list_sum_filter_nat_le (f : ℕ × ℕ → ℕ) (P : ℕ × ℕ → Bool) (l : List (ℕ × ℕ)) :
    ((l.filter P).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases h : P a <;> simp [h] <;> omega

private lemma list_sum_filter_nat_Icc_eq {α : Type*} (f g : α → ℕ)
    (l : List α) {B : ℕ} (hg : ∀ a ∈ l, g a ∈ Finset.Icc 1 B) :
    ∑ len ∈ Finset.Icc 1 B, ((l.filter fun a ↦ g a = len).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha := hg a List.mem_cons_self
    have ih' := ih fun x hx ↦ hg x (List.mem_cons_of_mem _ hx)
    have hsplit : ∑ len ∈ Finset.Icc 1 B,
        ((List.filter (fun x ↦ g x = len) (a :: rest)).map f).sum =
        ∑ len ∈ Finset.Icc 1 B,
          ((if g a = len then f a else 0) +
            ((List.filter (fun x ↦ g x = len) rest).map f).sum) := by
      refine Finset.sum_congr rfl fun len _ ↦ ?_
      by_cases h : g a = len <;> simp [h]
    rw [hsplit, Finset.sum_add_distrib, ih']
    simp [ha]

private lemma list_sum_filter_real_Icc_eq {α : Type*} (f : α → ℝ) (g : α → ℕ)
    (l : List α) {B : ℕ} (hg : ∀ a ∈ l, g a ∈ Finset.Icc 1 B) :
    ∑ len ∈ Finset.Icc 1 B, ((l.filter fun a ↦ g a = len).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha := hg a List.mem_cons_self
    have ih' := ih fun x hx ↦ hg x (List.mem_cons_of_mem _ hx)
    have hsplit : ∑ len ∈ Finset.Icc 1 B,
        ((List.filter (fun x ↦ g x = len) (a :: rest)).map f).sum =
        ∑ len ∈ Finset.Icc 1 B,
          ((if g a = len then f a else 0) +
            ((List.filter (fun x ↦ g x = len) rest).map f).sum) := by
      refine Finset.sum_congr rfl fun len _ ↦ ?_
      by_cases h : g a = len <;> simp [h]
    rw [hsplit, Finset.sum_add_distrib, ih']
    simp [ha]

/-- **Monolithic CP completeness**: every fully feasible schedule-and-trajectory pair `(σ, p)`
satisfying `T(proc, proc) = 1` and single-entry/exit `.off ↔ .proc` diagram conditions admits a
Section 4 Monolithic CP optional-interval assignment `ζ : ℕ → ℕ → OptTransInterval` with
`IsMonolithicCPFeasible I σ ζ` and `monolithicCPTEC I σ ζ ≤ p.energyCost I.energyCost`. -/
theorem isMonolithicCPFeasible_of_isFullFeasible (I : RCPSPTOUInstance Task Res)
    (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    {σ : Task → ℕ} {p : StatePath I.diagram .off 0 .off I.horizon}
    (hfeas : IsFullFeasible I σ p) :
    ∃ ζ : ℕ → ℕ → OptTransInterval,
      IsMonolithicCPFeasible I σ ζ ∧ monolithicCPTEC I σ ζ ≤ p.energyCost I.energyCost := by
  classical
  obtain ⟨hbounds, gaps, hgap, hcost⟩ :=
    exists_gapDecomposition_of_isFullFeasible I hproc hfeas
  have hpart := gaps_sum_partition hfeas.1 hgap hbounds
  have hlmax_eq : (gaps.map fun ab ↦ ab.2 - ab.1).sum = cpMaxTransLen I := by
    rw [cpMaxTransLen_def]; omega
  let gapsLen (l : ℕ) : List (ℕ × ℕ) := gaps.filter fun ab ↦ ab.2 - ab.1 = l
  have hgapsLen_nodup : ∀ l : ℕ, (gapsLen l).Nodup := fun l ↦
    (gaps_nodup_of_pairwise hgap.1 fun ab hab ↦ (hgap.2.1 ab hab).1).filter _
  have hgapsLen_pair : ∀ l : ℕ, (gapsLen l).Pairwise (fun a b ↦ a.2 < b.1) := fun l ↦
    hgap.1.filter _
  have hgaps_in_Icc : ∀ ab ∈ gaps, ab.2 - ab.1 ∈ Finset.Icc 1 (cpMaxTransLen I) := by
    intro ab hab
    have hlt := (hgap.2.1 ab hab).1
    have hsingle : ab.2 - ab.1 ≤ (gaps.map fun x ↦ x.2 - x.1).sum :=
      nat_le_list_sum (List.mem_map.mpr ⟨ab, hab, rfl⟩)
    rw [hlmax_eq] at hsingle
    exact Finset.mem_Icc.mpr ⟨by omega, hsingle⟩
  have hgapsLen_len : ∀ l ∈ Finset.Icc 1 (cpMaxTransLen I),
      (gapsLen l).length ≤ cpTransCount (cpMaxTransLen I) l := by
    intro l hl
    have hl1 := (Finset.mem_Icc.mp hl).1
    have hsum_part : (gapsLen l).length * l ≤ (gaps.map fun ab ↦ ab.2 - ab.1).sum := by
      have h1 : (gapsLen l).length * l = ((gapsLen l).map fun ab ↦ ab.2 - ab.1).sum := by
        have hconst : (gapsLen l).map (fun ab ↦ ab.2 - ab.1) =
            List.replicate (gapsLen l).length l := by
          refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
          rw [List.length_map] at hi1
          have hmem : (gapsLen l)[i] ∈ gapsLen l := List.getElem_mem hi1
          simp only [List.getElem_map, List.getElem_replicate]
          exact of_decide_eq_true (List.mem_filter.mp hmem).2
        rw [hconst, List.sum_replicate, smul_eq_mul]
      rw [h1]
      exact list_sum_filter_nat_le (fun ab ↦ ab.2 - ab.1) (fun ab ↦ decide (ab.2 - ab.1 = l)) gaps
    rw [cpTransCount_def, ← hlmax_eq]
    exact (Nat.le_div_iff_mul_le hl1).mpr hsum_part
  let ζ : ℕ → ℕ → OptTransInterval := fun l k ↦
    if hk : 1 ≤ k ∧ k ≤ (gapsLen l).length then
      .present ((gapsLen l)[k - 1]'(by omega)).1
    else .absent
  have hζ_present_iff : ∀ {l k s : ℕ}, ζ l k = .present s ↔
      ∃ hk : 1 ≤ k ∧ k ≤ (gapsLen l).length, ((gapsLen l)[k - 1]'(by omega)).1 = s := by
    intro l k s
    dsimp only [ζ]
    split_ifs with hk
    · exact ⟨fun h ↦ ⟨hk, OptTransInterval.present.inj h⟩, fun ⟨_, hs⟩ ↦ congrArg _ hs⟩
    · exact ⟨False.elim, fun ⟨hk', _⟩ ↦ absurd hk' hk⟩
  refine ⟨ζ, ⟨?_, ?_, ?_, hfeas.1.within_horizon, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro l _ k _ s hs
    obtain ⟨hk, heq⟩ := hζ_present_iff.mp hs
    have hmem : (gapsLen l)[k - 1] ∈ gapsLen l := List.getElem_mem (by omega)
    have hgap_mem := (List.mem_filter.mp hmem).1
    have hlen_eq : (gapsLen l)[k - 1].2 - (gapsLen l)[k - 1].1 = l :=
      of_decide_eq_true (List.mem_filter.mp hmem).2
    have hbnd := hgap.2.1 _ hgap_mem
    rw [heq] at hbnd
    have hsum_eq : s + l = (gapsLen l)[k - 1].2 := by omega
    rw [hsum_eq]
    exact ⟨hbnd.2.1, hbnd.2.2⟩
  · intro l _ k hk
    have hk_icc := Finset.mem_Icc.mp hk
    refine ⟨?_, fun s₁ s₂ h1 h2 ↦ ?_⟩
    · dsimp only [ζ]
      split_ifs with hkp1 hk'
      · simp only [OptTransInterval.presenceVal_present, le_refl]
      · simp only [OptTransInterval.presenceVal_present, OptTransInterval.presenceVal_absent]; omega
      · simp only [OptTransInterval.presenceVal_absent, OptTransInterval.presenceVal_present]; omega
      · simp only [OptTransInterval.presenceVal_absent, le_refl]
    · obtain ⟨hk1, hs1⟩ := hζ_present_iff.mp h1
      obtain ⟨hk2, hs2⟩ := hζ_present_iff.mp h2
      have hmem1 : (gapsLen l)[k - 1] ∈ gapsLen l := List.getElem_mem (by omega)
      have hlen1 : (gapsLen l)[k - 1].2 - (gapsLen l)[k - 1].1 = l :=
        of_decide_eq_true (List.mem_filter.mp hmem1).2
      have hlt1 := (hgap.2.1 _ (List.mem_filter.mp hmem1).1).1
      have hlt : (gapsLen l)[k - 1].2 < (gapsLen l)[k].1 := by
        have hpw := hgapsLen_pair l
        rw [List.pairwise_iff_getElem] at hpw
        exact hpw (k - 1) k (by omega) (by omega) (by omega)
      have hs2' : (gapsLen l)[k].1 = s₂ := hs2
      omega
  · intro j hj
    have hj_set := (mem_energyTasksFinset I).mp hj
    have hp := I.procTime_pos j
    have hproc_i := hfeas.2.2.2 j hj_set (σ j + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    obtain ⟨hne_up, hne_down⟩ := cp_warmUp_shutDown_ne_top h_out h_in p rfl rfl hproc_i
    obtain ⟨T_up, h_up⟩ := Option.ne_none_iff_exists'.mp hne_up
    obtain ⟨T_down, h_down⟩ := Option.ne_none_iff_exists'.mp hne_down
    have hwu : I.diagram.warmUpTime = (T_up : WithTop ℕ) := h_up
    have hsd : I.diagram.shutDownTime = (T_down : WithTop ℕ) := h_down
    refine ⟨?_, ?_⟩
    · rw [hwu]; exact start_ge_warmup_of_isFullFeasible hfeas h_out h_up hj_set
    · rw [hsd]; exact completion_add_shutdown_le_horizon_of_isFullFeasible hfeas h_in h_down hj_set
  · intro j₁ hj₁ j₂ hj₂ hne
    by_contra hnot; push Not at hnot
    have hb₁ := hbounds j₁ hj₁
    have hp₁ := I.procTime_pos j₁
    have hp₂ := I.procTime_pos j₂
    let i := max (σ j₁) (σ j₂) + 1
    have hiH : i ∈ horizonSet I.horizon := (mem_horizonSet).mpr ⟨by omega, by omega⟩
    exact hne (hfeas.1.eq_of_mem_activeTasksAt hiH ((mem_energyTasksFinset I).mp hj₁)
      ((mem_energyTasksFinset I).mp hj₂) ((mem_activeTasksAt I σ).mpr ⟨by omega, by omega⟩)
      ((mem_activeTasksAt I σ).mpr ⟨by omega, by omega⟩))
  · intro j hj l _ k _ s hs
    obtain ⟨hk, heq⟩ := hζ_present_iff.mp hs
    have hmem : (gapsLen l)[k - 1] ∈ gapsLen l := List.getElem_mem (by omega)
    have hgap_mem := (List.mem_filter.mp hmem).1
    have hlen_eq : (gapsLen l)[k - 1].2 - (gapsLen l)[k - 1].1 = l :=
      of_decide_eq_true (List.mem_filter.mp hmem).2
    have hbnd := hgap.2.1 _ hgap_mem
    have hb_j := hbounds j hj
    have hpj := I.procTime_pos j
    have hs_eq : s + l = (gapsLen l)[k - 1].2 := by omega
    by_contra hnot; push Not at hnot
    let i := max (σ j + 1) (s + 1)
    have hiH : i ∈ Finset.Icc 1 I.horizon :=
      Finset.mem_Icc.mpr ⟨by dsimp [i]; omega, by dsimp [i]; omega⟩
    exact (hgap.2.2 i hiH).mp ⟨j, hj, by dsimp [i]; omega, by dsimp [i]; omega⟩ _ hgap_mem
      ⟨by dsimp [i]; omega, by dsimp [i]; omega⟩
  · intro l₁ _ k₁ _ s₁ l₂ _ k₂ _ s₂ hne hs₁ hs₂
    obtain ⟨hk₁, heq₁⟩ := hζ_present_iff.mp hs₁
    obtain ⟨hk₂, heq₂⟩ := hζ_present_iff.mp hs₂
    have hmem₁ : (gapsLen l₁)[k₁ - 1] ∈ gapsLen l₁ := List.getElem_mem (by omega)
    have hmem₂ : (gapsLen l₂)[k₂ - 1] ∈ gapsLen l₂ := List.getElem_mem (by omega)
    have hg₁ := (List.mem_filter.mp hmem₁).1
    have hg₂ := (List.mem_filter.mp hmem₂).1
    have hl₁_eq : (gapsLen l₁)[k₁ - 1].2 - (gapsLen l₁)[k₁ - 1].1 = l₁ :=
      of_decide_eq_true (List.mem_filter.mp hmem₁).2
    have hl₂_eq : (gapsLen l₂)[k₂ - 1].2 - (gapsLen l₂)[k₂ - 1].1 = l₂ :=
      of_decide_eq_true (List.mem_filter.mp hmem₂).2
    have hne_ab : (gapsLen l₁)[k₁ - 1] ≠ (gapsLen l₂)[k₂ - 1] := by
      intro heq
      by_cases hl_eq : l₁ = l₂
      · subst hl_eq
        have hinj : Function.Injective (fun i : Fin (gapsLen l₁).length ↦ (gapsLen l₁)[i]) :=
          List.nodup_iff_injective_getElem.mp (hgapsLen_nodup l₁)
        have hfeq : (⟨k₁ - 1, by omega⟩ : Fin (gapsLen l₁).length) = ⟨k₂ - 1, by omega⟩ :=
          hinj heq
        have hk_eq : k₁ - 1 = k₂ - 1 := Fin.ext_iff.mp hfeq
        exact hne (Prod.ext rfl (by omega))
      · have hdiff := congrArg (fun ab : ℕ × ℕ ↦ ab.2 - ab.1) heq
        rw [hl₁_eq, hl₂_eq] at hdiff
        exact hl_eq hdiff
    have ht₁ := (hgap.2.1 _ hg₁).1
    have ht₂ := (hgap.2.1 _ hg₂).1
    rcases gaps_disjoint_distinct hgap.1 hg₁ hg₂ hne_ab with h12 | h21
    · left; omega
    · right; omega
  · have hsum_len : ∑ l ∈ Finset.Icc 1 (cpMaxTransLen I),
        ∑ k ∈ Finset.Icc 1 (cpTransCount (cpMaxTransLen I) l), (ζ l k).len l =
        ∑ l ∈ Finset.Icc 1 (cpMaxTransLen I), ((gapsLen l).map fun ab ↦ ab.2 - ab.1).sum := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlen := hgapsLen_len l hl
      have hrow : ∑ k ∈ Finset.Icc 1 (cpTransCount (cpMaxTransLen I) l), (ζ l k).len l =
          (gapsLen l).length * l := by
        have hsub : Finset.Icc 1 (gapsLen l).length ⊆
            Finset.Icc 1 (cpTransCount (cpMaxTransLen I) l) :=
          Finset.Icc_subset_Icc_right hlen
        rw [← Finset.sum_subset hsub]
        · have hconst : ∀ k ∈ Finset.Icc 1 (gapsLen l).length, (ζ l k).len l = l := fun k hk ↦ by
            have hm := Finset.mem_Icc.mp hk
            simp only [ζ, hm.1, hm.2, and_self, ↓reduceDIte, OptTransInterval.len_present]
          have hcard : (Finset.Icc 1 (gapsLen l).length).card = (gapsLen l).length := by simp
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, smul_eq_mul]
        · intro k hk hnot
          have hm := Finset.mem_Icc.mp hk
          have hgt : ¬ (1 ≤ k ∧ k ≤ (gapsLen l).length) := fun h ↦ hnot (Finset.mem_Icc.mpr h)
          simp only [ζ, hgt, ↓reduceDIte, OptTransInterval.len_absent]
      rw [hrow]
      have hconst : (gapsLen l).map (fun ab ↦ ab.2 - ab.1) =
          List.replicate (gapsLen l).length l := by
        refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
        rw [List.length_map] at hi1
        have hmem : (gapsLen l)[i] ∈ gapsLen l := List.getElem_mem hi1
        simp only [List.getElem_map, List.getElem_replicate]
        exact of_decide_eq_true (List.mem_filter.mp hmem).2
      rw [hconst, List.sum_replicate, smul_eq_mul]
    rw [hsum_len]
    exact (list_sum_filter_nat_Icc_eq (fun ab ↦ ab.2 - ab.1) (fun ab ↦ ab.2 - ab.1) gaps
      hgaps_in_Icc).trans hlmax_eq
  · exact hfeas.1.2.2
  · exact hfeas.1.2.1
  · rw [monolithicCPTEC_def]
    have hsum_z : (∑ l ∈ Finset.Icc 1 (cpMaxTransLen I),
        ∑ k ∈ Finset.Icc 1 (cpTransCount (cpMaxTransLen I) l),
          match ζ l k with
          | .absent => (0 : ℝ)
          | .present s => spacesSegCostReal I s (s + l)) =
        (gaps.map fun ab ↦ spacesSegCostReal I ab.1 ab.2).sum := by
      have hinner : ∀ l ∈ Finset.Icc 1 (cpMaxTransLen I),
          (∑ k ∈ Finset.Icc 1 (cpTransCount (cpMaxTransLen I) l),
            match ζ l k with
            | .absent => (0 : ℝ) | .present s => spacesSegCostReal I s (s + l)) =
          ((gapsLen l).map fun ab ↦ spacesSegCostReal I ab.1 ab.2).sum := fun l hl ↦ by
        have hlen := hgapsLen_len l hl
        have hsub : Finset.Icc 1 (gapsLen l).length ⊆
            Finset.Icc 1 (cpTransCount (cpMaxTransLen I) l) :=
          Finset.Icc_subset_Icc_right hlen
        rw [← Finset.sum_subset hsub]
        · have hbij : ∑ k ∈ Finset.Icc 1 (gapsLen l).length,
              (match ζ l k with
                | .absent => (0 : ℝ) | .present s => spacesSegCostReal I s (s + l)) =
              ∑ i : Fin (gapsLen l).length,
                spacesSegCostReal I (gapsLen l)[i.1].1 (gapsLen l)[i.1].2 := by
            refine Finset.sum_bij (fun k hk ↦ ⟨k - 1, by
              have hm := Finset.mem_Icc.mp hk; omega⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro k₁ hk₁ k₂ hk₂ h
              have h1 := Finset.mem_Icc.mp hk₁
              have h2 := Finset.mem_Icc.mp hk₂
              have hv := congrArg Fin.val h; dsimp only at hv; omega
            · intro j _
              exact ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt j.2⟩, by simp⟩
            · intro k hk
              have hm := Finset.mem_Icc.mp hk
              simp only [ζ, hm.1, hm.2, and_self, ↓reduceDIte]
              have hmem : (gapsLen l)[k - 1] ∈ gapsLen l := List.getElem_mem (by omega)
              have hlen_eq : (gapsLen l)[k - 1].2 - (gapsLen l)[k - 1].1 = l :=
                of_decide_eq_true (List.mem_filter.mp hmem).2
              have hlt := (hgap.2.1 _ (List.mem_filter.mp hmem).1).1
              have hadd : (gapsLen l)[k - 1].1 + l = (gapsLen l)[k - 1].2 := by omega
              simp [hadd]
          rw [hbij]
          have hof : (gapsLen l).map (fun ab ↦ spacesSegCostReal I ab.1 ab.2) =
              List.ofFn (fun i : Fin (gapsLen l).length ↦
                spacesSegCostReal I (gapsLen l)[i.1].1 (gapsLen l)[i.1].2) :=
            List.ext_getElem (by simp) fun i hi _ ↦ by simp
          rw [hof, List.sum_ofFn]
        · intro k hk hnot
          have hm := Finset.mem_Icc.mp hk
          have hgt : ¬ (1 ≤ k ∧ k ≤ (gapsLen l).length) := fun h ↦ hnot (Finset.mem_Icc.mpr h)
          simp only [ζ, hgt, ↓reduceDIte]
      rw [Finset.sum_congr rfl hinner]
      exact list_sum_filter_real_Icc_eq (fun ab ↦ spacesSegCostReal I ab.1 ab.2)
        (fun ab ↦ ab.2 - ab.1) gaps hgaps_in_Icc
    exact (add_le_add (le_of_eq hsum_z) le_rfl).trans (by rw [add_comm]; exact hcost)

/-- Monotone bi-objective correspondence: the Section 4 Monolithic CP solution produced by
`isMonolithicCPFeasible_of_isFullFeasible` has normalized objective at most `combinedObj`. -/
theorem monolithicCPObj_le_of_isFullFeasible (I : RCPSPTOUInstance Task Res)
    {α lbTEC lbRCPSP : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (htec_pos : 0 < lbTEC) (hrcpsp_pos : 0 < lbRCPSP)
    (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    {σ : Task → ℕ} {p : StatePath I.diagram .off 0 .off I.horizon}
    (hfeas : IsFullFeasible I σ p) :
    ∃ ζ : ℕ → ℕ → OptTransInterval,
      IsMonolithicCPFeasible I σ ζ ∧
        monolithicCPObj I α lbTEC lbRCPSP σ ζ ≤
          combinedObj α lbTEC lbRCPSP (p.energyCost I.energyCost) (makespan I σ) := by
  obtain ⟨ζ, hcp, htec⟩ := isMonolithicCPFeasible_of_isFullFeasible I hproc h_out h_in hfeas
  exact ⟨ζ, hcp, combinedObj_mono hα0 hα1 htec_pos hrcpsp_pos htec le_rfl⟩

/-- Fixed-schedule two-way feasibility equivalence between full schedule-trajectory feasibility
`IsFullFeasible I σ p` and Section 4 Monolithic CP feasibility `IsMonolithicCPFeasible I σ ζ`. -/
theorem isFullFeasible_iff_monolithicCP (I : RCPSPTOUInstance Task Res)
    (hpos : 0 < I.horizon) (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    (σ : Task → ℕ) :
    (∃ p : StatePath I.diagram .off 0 .off I.horizon, IsFullFeasible I σ p) ↔
      (∃ ζ : ℕ → ℕ → OptTransInterval, IsMonolithicCPFeasible I σ ζ) := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨ζ, hcp, _⟩ := isMonolithicCPFeasible_of_isFullFeasible I hproc h_out h_in hp
    exact ⟨ζ, hcp⟩
  · rintro ⟨ζ, hcp⟩
    obtain ⟨p, hp, _⟩ := isFullFeasible_of_isMonolithicCPFeasible I hpos hproc hcp
    exact ⟨p, hp⟩

/-- Existential two-way feasibility equivalence between full schedule-trajectory feasibility and
the Section 4 Monolithic CP model. -/
theorem exists_isFullFeasible_iff_monolithicCP (I : RCPSPTOUInstance Task Res)
    (hpos : 0 < I.horizon) (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc) :
    (∃ (σ : Task → ℕ) (p : StatePath I.diagram .off 0 .off I.horizon), IsFullFeasible I σ p) ↔
      (∃ (σ : Task → ℕ) (ζ : ℕ → ℕ → OptTransInterval), IsMonolithicCPFeasible I σ ζ) :=
  exists_congr fun σ ↦ isFullFeasible_iff_monolithicCP I hpos hproc h_out h_in σ

/-- Normalized bi-objective epigraph equivalence between the full SPACES-coupled RCPSP-TOU model
and the Section 4 Monolithic CP model. -/
theorem isFullFeasible_obj_le_iff_monolithicCP (I : RCPSPTOUInstance Task Res)
    (hpos : 0 < I.horizon) (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    (h_out : ∀ s', I.diagram.transTime .off s' ≠ ⊤ → s' = .off ∨ s' = .proc)
    (h_in : ∀ s, I.diagram.transTime s .off ≠ ⊤ → s = .off ∨ s = .proc)
    {α lbTEC lbRCPSP : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (htec_pos : 0 < lbTEC) (hrcpsp_pos : 0 < lbRCPSP) (v : ℝ) :
    (∃ (σ : Task → ℕ) (p : StatePath I.diagram .off 0 .off I.horizon),
      IsFullFeasible I σ p ∧
        combinedObj α lbTEC lbRCPSP (p.energyCost I.energyCost) (makespan I σ) ≤ v) ↔
      (∃ (σ : Task → ℕ) (ζ : ℕ → ℕ → OptTransInterval),
        IsMonolithicCPFeasible I σ ζ ∧ monolithicCPObj I α lbTEC lbRCPSP σ ζ ≤ v) := by
  constructor
  · rintro ⟨σ, p, hfeas, hle⟩
    obtain ⟨ζ, hcp, hobj⟩ :=
      monolithicCPObj_le_of_isFullFeasible I hα0 hα1 htec_pos hrcpsp_pos hproc h_out h_in hfeas
    exact ⟨σ, ζ, hcp, hobj.trans hle⟩
  · rintro ⟨σ, ζ, hcp, hle⟩
    obtain ⟨p, hfeas, _, hobj⟩ :=
      isFullFeasible_and_combinedObj_of_isMonolithicCPFeasible I α lbTEC lbRCPSP hpos hproc hcp
    exact ⟨σ, p, hfeas, hobj.trans_le hle⟩

end Completeness

/-! ### 2. Concrete Figure 5 (`fig:spaces_variables`) witness on `exampleInstance` -/

section Witness

/-- Concrete Figure 5 optional transition intervals (`\zeta_{3,1} = [0, 3]`, `\zeta_{2,1} = [6, 8]`,
`\zeta_{6,1} = [10, 16]`) on `exampleInstance`. -/
def exampleCPIntervals : ℕ → ℕ → OptTransInterval
  | 3, 1 => .present 0
  | 2, 1 => .present 6
  | 6, 1 => .present 10
  | _, _ => .absent

private lemma exampleCPIntervals_present_iff (l k s : ℕ) :
    exampleCPIntervals l k = .present s ↔
      (l = 2 ∧ k = 1 ∧ s = 6) ∨ (l = 3 ∧ k = 1 ∧ s = 0) ∨ (l = 6 ∧ k = 1 ∧ s = 10) := by
  constructor
  · intro h
    rcases l with _ | _ | _ | _ | _ | _ | _ | l' <;>
      rcases k with _ | _ | k' <;>
      simp [exampleCPIntervals] at h
    all_goals first
      | exact Or.inl ⟨rfl, rfl, h.symm⟩
      | exact Or.inr (Or.inl ⟨rfl, rfl, h.symm⟩)
      | exact Or.inr (Or.inr ⟨rfl, rfl, h.symm⟩)
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> rfl

private lemma exampleCPIntervals_absent_of_ne_one (l : ℕ) {k : ℕ} (hk : k ≠ 1) :
    exampleCPIntervals l k = .absent := by
  rcases k with _ | _ | k'
  · rcases l with _ | _ | _ | _ | _ | _ | _ | l' <;> rfl
  · exact absurd rfl hk
  · rcases l with _ | _ | _ | _ | _ | _ | _ | l' <;> rfl

private lemma exampleCPIntervals_absent_of_ne {l : ℕ} (h2 : l ≠ 2) (h3 : l ≠ 3) (h6 : l ≠ 6) :
    exampleCPIntervals l 1 = .absent := by
  rcases l with _ | _ | _ | _ | _ | _ | _ | l' <;> first
    | exact absurd rfl h2
    | exact absurd rfl h3
    | exact absurd rfl h6
    | rfl

private def seg03 : StatePath exampleDiagram .off 0 .proc 3 :=
  let p1 := (StatePath.nil (D := exampleDiagram) .off 0).cons (s₃ := .off) 1
    exampleDiagram_transTime.1
  p1.cons (s₃ := .proc) 2 exampleDiagram_transTime.2.1

private def seg68 : StatePath exampleDiagram .proc 6 .proc 8 :=
  let p1 := (StatePath.nil (D := exampleDiagram) .proc 6).cons (s₃ := .idle) 1
    exampleDiagram_transTime.2.2.2.1
  p1.cons (s₃ := .proc) 1 exampleDiagram_transTime.2.2.2.2.1

private def seg1016 : StatePath exampleDiagram .proc 10 .off 16 :=
  let p1 := (StatePath.nil (D := exampleDiagram) .proc 10).cons (s₃ := .off) 1
    exampleDiagram_transTime.2.2.2.2.2
  let p2 := p1.cons (s₃ := .off) 1 exampleDiagram_transTime.1
  let p3 := p2.cons (s₃ := .off) 1 exampleDiagram_transTime.1
  let p4 := p3.cons (s₃ := .off) 1 exampleDiagram_transTime.1
  let p5 := p4.cons (s₃ := .off) 1 exampleDiagram_transTime.1
  p5.cons (s₃ := .off) 1 exampleDiagram_transTime.1

private lemma seg03_adm :
    SpacesSegAdmissible exampleDiagram 16 0 3
      (statePathCast (spacesStateAt_zero 16).symm
        (spacesStateAt_interior (by omega) (by omega)).symm seg03) := by
  refine ⟨fun _ ↦ ?_, fun h ↦ by omega⟩
  rw [statePathCast_startsOff, StatePath.startsOff_iff]
  exact ⟨by decide, by decide⟩

private lemma seg68_adm :
    SpacesSegAdmissible exampleDiagram 16 6 8
      (statePathCast (spacesStateAt_interior (by omega) (by omega)).symm
        (spacesStateAt_interior (by omega) (by omega)).symm seg68) :=
  ⟨fun h ↦ by omega, fun h ↦ by omega⟩

private lemma seg1016_adm :
    SpacesSegAdmissible exampleDiagram 16 10 16
      (statePathCast (spacesStateAt_interior (by omega) (by omega)).symm
        (spacesStateAt_horizon 16).symm seg1016) := by
  refine ⟨fun h ↦ by omega, fun _ ↦ ?_⟩
  rw [statePathCast_endsOff, StatePath.endsOff_iff]
  exact ⟨by decide, by decide⟩

private lemma jobCost_ex_one : jobEnergyCost exampleInstance 1 (exampleSchedule 1) = 4 := by
  rw [jobEnergyCost_def, TransitionDiagram.procPower_def]
  have hσ : exampleSchedule 1 = 3 := rfl
  have hp : exampleInstance.procTime 1 = 1 := rfl
  have hpp : exampleInstance.diagram.transPowerNat .proc .proc = 4 := rfl
  have hc4 : exampleInstance.energyCost 4 = 1 := rfl
  rw [hσ, hp, hpp, Finset.Icc_self, Finset.sum_singleton, hc4]
  norm_num

private lemma jobCost_ex_five : jobEnergyCost exampleInstance 5 (exampleSchedule 5) = 28 := by
  rw [jobEnergyCost_def, TransitionDiagram.procPower_def]
  have hσ : exampleSchedule 5 = 8 := rfl
  have hp : exampleInstance.procTime 5 = 2 := rfl
  have hpp : exampleInstance.diagram.transPowerNat .proc .proc = 4 := rfl
  have hc9 : exampleInstance.energyCost 9 = 2 := rfl
  have hc10 : exampleInstance.energyCost 10 = 5 := rfl
  rw [hσ, hp, hpp, Finset.sum_Icc_succ_top (by decide : 9 ≤ 10), Finset.Icc_self,
    Finset.sum_singleton, hc9, hc10]
  norm_num

private lemma jobCost_ex_six : jobEnergyCost exampleInstance 6 (exampleSchedule 6) = 88 := by
  rw [jobEnergyCost_def, TransitionDiagram.procPower_def]
  have hσ : exampleSchedule 6 = 4 := rfl
  have hp : exampleInstance.procTime 6 = 2 := rfl
  have hpp : exampleInstance.diagram.transPowerNat .proc .proc = 4 := rfl
  have hc5 : exampleInstance.energyCost 5 = 6 := rfl
  have hc6 : exampleInstance.energyCost 6 = 16 := rfl
  rw [hσ, hp, hpp, Finset.sum_Icc_succ_top (by decide : 5 ≤ 6), Finset.Icc_self,
    Finset.sum_singleton, hc5, hc6]
  norm_num

/-- Concrete Figure 5 (`fig:spaces_variables`) witness on `exampleInstance`: `exampleSchedule` and
`exampleCPIntervals` (`\zeta_{3,1} = [0, 3]`, `\zeta_{2,1} = [6, 8]`, `\zeta_{6,1} = [10, 16]`)
satisfy `IsMonolithicCPFeasible` with `cpMaxTransLen exampleInstance = 11`,
`monolithicCPTEC ≤ 172`, and `makespan = 12`. -/
theorem example_monolithic_cp_witness :
    cpMaxTransLen exampleInstance = 11 ∧
      IsMonolithicCPFeasible exampleInstance exampleSchedule exampleCPIntervals ∧
      monolithicCPTEC exampleInstance exampleSchedule exampleCPIntervals ≤ 172 ∧
      makespan exampleInstance exampleSchedule = 12 := by
  have hlmax : cpMaxTransLen exampleInstance = 11 := by decide
  have hE : energyTasksFinset exampleInstance = ({1, 5, 6} : Finset (Fin 8)) := by decide
  have hseg03_ne : spacesSegCost exampleInstance 0 3 ≠ ⊤ :=
    (spacesSegCost_ne_top_iff exampleInstance).mpr ⟨_, seg03_adm⟩
  have hseg68_ne : spacesSegCost exampleInstance 6 8 ≠ ⊤ :=
    (spacesSegCost_ne_top_iff exampleInstance).mpr ⟨_, seg68_adm⟩
  have hseg1016_ne : spacesSegCost exampleInstance 10 16 ≠ ⊤ :=
    (spacesSegCost_ne_top_iff exampleInstance).mpr ⟨_, seg1016_adm⟩
  have hcp : IsMonolithicCPFeasible exampleInstance exampleSchedule exampleCPIntervals := by
    rw [isMonolithicCPFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l _ k _ s hs
      rw [exampleCPIntervals_present_iff] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨by decide, hseg68_ne⟩
      · exact ⟨by decide, hseg03_ne⟩
      · exact ⟨by decide, hseg1016_ne⟩
    · rw [hlmax]
      intro l hl k hk
      refine ⟨by revert l k hl hk; decide, fun s₁ s₂ h1 h2 ↦ ?_⟩
      rw [exampleCPIntervals_present_iff] at h1 h2
      rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases h2 with ⟨h2l, h2k, _⟩ | ⟨h2l, h2k, _⟩ | ⟨h2l, h2k, _⟩ <;> omega
    · rw [hE]
      intro j hj
      have hwu : exampleInstance.diagram.warmUpTime = (2 : WithTop ℕ) := rfl
      have hsd : exampleInstance.diagram.shutDownTime = (1 : WithTop ℕ) := rfl
      rw [hwu, hsd]
      rcases Finset.mem_insert.mp hj with rfl | hj1
      · decide
      · rcases Finset.mem_insert.mp hj1 with rfl | hj2
        · decide
        · rw [Finset.mem_singleton.mp hj2]; decide
    · exact isFullFeasible_example.1.within_horizon
    · refine ⟨?_, ?_, ?_⟩
      · rw [hE]; decide
      · intro j hj l _ k _ s hs
        rw [hE] at hj
        rw [exampleCPIntervals_present_iff] at hs
        rcases Finset.mem_insert.mp hj with rfl | hj1
        · rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
        · rcases Finset.mem_insert.mp hj1 with rfl | hj2
          · rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
          · rw [Finset.mem_singleton.mp hj2]
            rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
      · intro l₁ _ k₁ _ s₁ l₂ _ k₂ _ s₂ hne hs₁ hs₂
        rw [exampleCPIntervals_present_iff] at hs₁ hs₂
        rcases hs₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          rcases hs₂ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        all_goals first
          | exact absurd rfl hne
          | decide
    · rw [hlmax]; decide
    · exact isFullFeasible_example.1.cap_le
    · exact fun _ _ huv ↦ isFullFeasible_example.1.prec_le huv
  refine ⟨hlmax, hcp, ?_, makespan_example⟩
  have hle03 : spacesSegCostReal exampleInstance 0 3 ≤ 15 := by
    have h : spacesSegCostReal exampleInstance 0 3 ≤ seg03.energyCost exampleInstance.energyCost :=
      (spacesSegCostReal_le_energyCost exampleInstance _ seg03_adm).trans_eq
        (statePathCast_energyCost _ _ _ _)
    have hcost03 : seg03.energyCost exampleInstance.energyCost = 15 := by
      have hc : exampleInstance.energyCost = exampleCosts := rfl
      have htp_oo : exampleDiagram.transPowerNat .off .off = 0 := rfl
      have htp_op : exampleDiagram.transPowerNat .off .proc = 5 := rfl
      have hc2 : exampleCosts 2 = 1 := rfl
      have hc3 : exampleCosts 3 = 2 := rfl
      have hI1 : Finset.Icc (0 + 1) (0 + 1) = {1} := by decide
      have hI2 : Finset.Icc (0 + 1 + 1) (0 + 1 + 2) = {2, 3} := by decide
      rw [hc]
      dsimp only [seg03]
      repeat rw [StatePath.energyCost_cons]
      rw [StatePath.energyCost_nil, htp_oo, htp_op, hI1, hI2,
        Finset.sum_singleton, Finset.sum_pair (by decide), hc2, hc3]
      norm_num
    linarith
  have hle68 : spacesSegCostReal exampleInstance 6 8 ≤ 34 := by
    have h : spacesSegCostReal exampleInstance 6 8 ≤ seg68.energyCost exampleInstance.energyCost :=
      (spacesSegCostReal_le_energyCost exampleInstance _ seg68_adm).trans_eq
        (statePathCast_energyCost _ _ _ _)
    have hcost68 : seg68.energyCost exampleInstance.energyCost = 34 := by
      have hc : exampleInstance.energyCost = exampleCosts := rfl
      have htp_pi : exampleDiagram.transPowerNat .proc .idle = 2 := rfl
      have htp_ip : exampleDiagram.transPowerNat .idle .proc = 2 := rfl
      have hc7 : exampleCosts 7 = 14 := rfl
      have hc8 : exampleCosts 8 = 3 := rfl
      have hI1 : Finset.Icc (6 + 1) (6 + 1) = {7} := by decide
      have hI2 : Finset.Icc (6 + 1 + 1) (6 + 1 + 1) = {8} := by decide
      rw [hc]
      dsimp only [seg68]
      repeat rw [StatePath.energyCost_cons]
      rw [StatePath.energyCost_nil, htp_pi, htp_ip, hI1, hI2,
        Finset.sum_singleton, Finset.sum_singleton, hc7, hc8]
      norm_num
    linarith
  have hle1016 : spacesSegCostReal exampleInstance 10 16 ≤ 3 := by
    have h : spacesSegCostReal exampleInstance 10 16 ≤
        seg1016.energyCost exampleInstance.energyCost :=
      (spacesSegCostReal_le_energyCost exampleInstance _ seg1016_adm).trans_eq
        (statePathCast_energyCost _ _ _ _)
    have hcost1016 : seg1016.energyCost exampleInstance.energyCost = 3 := by
      have hc : exampleInstance.energyCost = exampleCosts := rfl
      have htp_po : exampleDiagram.transPowerNat .proc .off = 1 := rfl
      have htp_oo : exampleDiagram.transPowerNat .off .off = 0 := rfl
      have hc11 : exampleCosts 11 = 3 := rfl
      have hI1 : Finset.Icc (10 + 1) (10 + 1) = {11} := by decide
      rw [hc]
      dsimp only [seg1016]
      repeat rw [StatePath.energyCost_cons]
      rw [StatePath.energyCost_nil, htp_po, htp_oo, hI1, Finset.sum_singleton, hc11]
      norm_num
    linarith
  rw [monolithicCPTEC_def, hlmax]
  have hrow_eq : ∀ l ∈ Finset.Icc 1 11,
      (∑ k ∈ Finset.Icc 1 (cpTransCount 11 l),
        match exampleCPIntervals l k with
        | .absent => (0 : ℝ) | .present s => spacesSegCostReal exampleInstance s (s + l)) =
      match exampleCPIntervals l 1 with
      | .absent => (0 : ℝ) | .present s => spacesSegCostReal exampleInstance s (s + l) := by
    intro l hl
    have hl' := Finset.mem_Icc.mp hl
    have h1mem : 1 ∈ Finset.Icc 1 (cpTransCount 11 l) := by
      rw [cpTransCount_def, Finset.mem_Icc]
      exact ⟨le_rfl, Nat.div_pos hl'.2 hl'.1⟩
    refine Finset.sum_eq_single 1 (fun k _ hne ↦ ?_) (fun hnot ↦ absurd h1mem hnot)
    rw [exampleCPIntervals_absent_of_ne_one l hne]
  have hseg_sum : (∑ l ∈ Finset.Icc 1 11, ∑ k ∈ Finset.Icc 1 (cpTransCount 11 l),
      match exampleCPIntervals l k with
      | .absent => (0 : ℝ) | .present s => spacesSegCostReal exampleInstance s (s + l)) =
      spacesSegCostReal exampleInstance 6 8 + spacesSegCostReal exampleInstance 0 3 +
        spacesSegCostReal exampleInstance 10 16 := by
    rw [Finset.sum_congr rfl hrow_eq,
      ← Finset.sum_subset (by decide : ({2, 3, 6} : Finset ℕ) ⊆ Finset.Icc 1 11) ?_]
    · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [exampleCPIntervals]
      ring
    · intro l _ hl_not
      have hne2 : l ≠ 2 := fun h ↦ hl_not (by simp [h])
      have hne3 : l ≠ 3 := fun h ↦ hl_not (by simp [h])
      have hne6 : l ≠ 6 := fun h ↦ hl_not (by simp [h])
      rw [exampleCPIntervals_absent_of_ne hne2 hne3 hne6]
  have hjob_sum : (∑ j ∈ energyTasksFinset exampleInstance,
      jobEnergyCost exampleInstance j (exampleSchedule j)) = 120 := by
    rw [hE, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      jobCost_ex_one, jobCost_ex_five, jobCost_ex_six]
    norm_num
  exact (add_le_add (le_of_eq hseg_sum) (le_of_eq hjob_sum)).trans (by linarith)

end Witness

end Papers.arxiv_2601_06542
