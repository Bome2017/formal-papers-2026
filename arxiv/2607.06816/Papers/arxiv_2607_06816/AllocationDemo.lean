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

public import Papers.arxiv_2607_06816.GreedyIndex

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 6.3 Three-Store Six-Driver Table and Section 5.1 (A2) Sharpness Counterexample

Formalization of the separable marginal-sum Lagrangian realization, the concrete three-store
six-driver priority-index allocation illustration from Section 6.3, and the sharpness
counterexample to standing condition (A2) (`c_b > p - cₚ`) from Section 5.1 of Pedro Cesar Lopes
Gerum, Jiong Liu, Ellen Bernal Cavalheiro, Luiz Felipe Martins, and Matteo Giaretti, *Dynamic
Driver Allocation Under Latent Demand Regimes: Indexability of a Partially Observed Markov Decision
Process* (`main.tex`, `arXiv:2607.06816v1`).

All declarations reside in `namespace Papers.arxiv_2607_06816`.

## Main declarations

- **Separable marginal-sum staircase realization**:
  `Papers.arxiv_2607_06816.marginalSumObjective`,
  `Papers.arxiv_2607_06816.continuousOn_marginalSumObjective`,
  `Papers.arxiv_2607_06816.smallestArgmax_marginalSumObjective_eq_cutoffAlloc`,
  `Papers.arxiv_2607_06816.indexOfAction_marginalSumObjective_eq`.
- **Concrete three-store, six-driver allocation illustration (Section 6.3)**:
  `Papers.arxiv_2607_06816.demoSlots`, `Papers.arxiv_2607_06816.demoIndex`,
  `Papers.arxiv_2607_06816.demoIndex_antitone`, `Papers.arxiv_2607_06816.demoIndex_pos`,
  `Papers.arxiv_2607_06816.demo_cutoffAlloc_eq`,
  `Papers.arxiv_2607_06816.demo_indexOfAction_eq`,
  `Papers.arxiv_2607_06816.demoTopSix`,
  `Papers.arxiv_2607_06816.demo_topSix_eq_cutoffAlloc`,
  `Papers.arxiv_2607_06816.demo_greedyAlloc_eq`,
  `Papers.arxiv_2607_06816.demo_greedy_maximizes_lagrangian`.
- **Sharpness counterexample to standing condition (A2) (Section 5.1)**:
  `Papers.arxiv_2607_06816.counterexampleA2Value`,
  `Papers.arxiv_2607_06816.counterexampleA2Value_zero`,
  `Papers.arxiv_2607_06816.counterexampleA2Value_one`,
  `Papers.arxiv_2607_06816.not_strictAnti_without_A2`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2607.06816v1`):

- Section 6.3 (lines 874–890): `marginalSumObjective`, `demoSlots`, `demoIndex`,
  `demo_cutoffAlloc_eq`, `demo_indexOfAction_eq`, `demoTopSix`, `demo_topSix_eq_cutoffAlloc`,
  `demo_greedyAlloc_eq`, `demo_greedy_maximizes_lagrangian`.
- Section 5.1 (line 522): `counterexampleA2Value`, `counterexampleA2Value_zero`,
  `counterexampleA2Value_one`, `not_strictAnti_without_A2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06816

/-! ### Marginal-sum realization and concrete three-store, six-driver illustration -/

section MarginalSumAndDemo

/-- Separable concave-sum Lagrangian objective `Q(ℓ, lam, a) = (∑ j ∈ Icc 1 a, Λ ℓ j) - lam * a`
realizing a given marginal priority-index table `Λ`. -/
def marginalSumObjective {L : ℕ} (Λ : Fin L → ℕ → ℝ) (ℓ : Fin L) (lam : ℝ) (a : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 a, Λ ℓ j) - lam * (a : ℝ)

/-- Definitional equality for `marginalSumObjective`. -/
theorem marginalSumObjective_def {L : ℕ} (Λ : Fin L → ℕ → ℝ) (ℓ : Fin L) (lam : ℝ) (a : ℕ) :
    marginalSumObjective Λ ℓ lam a = (∑ j ∈ Finset.Icc 1 a, Λ ℓ j) - lam * (a : ℝ) := rfl

/-- Each action curve `lam ↦ marginalSumObjective Λ ℓ lam a` is affine and hence continuous on
`Set.Ici 0`. -/
theorem continuousOn_marginalSumObjective {L : ℕ} (Λ : Fin L → ℕ → ℝ) (ℓ : Fin L) (a : ℕ) :
    ContinuousOn (fun lam ↦ marginalSumObjective Λ ℓ lam a) (Set.Ici 0) := by
  exact (continuous_const.sub (continuous_id.mul continuous_const)).continuousOn

private lemma marginalSumObjective_sub {L : ℕ} (Λ : Fin L → ℕ → ℝ) (ℓ : Fin L) (lam : ℝ)
    {a b : ℕ} (hab : a ≤ b) :
    marginalSumObjective Λ ℓ lam b - marginalSumObjective Λ ℓ lam a =
      ∑ j ∈ Finset.Icc (a + 1) b, (Λ ℓ j - lam) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    have hstep : marginalSumObjective Λ ℓ lam (k + 1) - marginalSumObjective Λ ℓ lam k =
        Λ ℓ (k + 1) - lam := by
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [marginalSumObjective_def, marginalSumObjective_def, hIcc, Finset.sum_insert hnotmem]
      push_cast
      ring
    have hIcc' : Finset.Icc (a + 1) (k + 1) = insert (k + 1) (Finset.Icc (a + 1) k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem' : k + 1 ∉ Finset.Icc (a + 1) k := by simp
    rw [hIcc', Finset.sum_insert hnotmem']
    linarith

private lemma filter_gt_eq_Icc_cutoffAlloc_of_antitoneOn {L : ℕ} {a0 : Fin L → ℕ}
    {Λ : Fin L → ℕ → ℝ} (hanti : ∀ ℓ, AntitoneOn (Λ ℓ) (Finset.Icc 1 (a0 ℓ)))
    (lam : ℝ) (ℓ : Fin L) :
    (Finset.Icc 1 (a0 ℓ)).filter (fun j ↦ lam < Λ ℓ j) =
      Finset.Icc 1 (cutoffAlloc a0 Λ lam ℓ) := by
  set S : Finset ℕ := (Finset.Icc 1 (a0 ℓ)).filter fun j ↦ lam < Λ ℓ j
  change S = Finset.Icc 1 S.card
  rcases S.eq_empty_or_nonempty with hS | hSne
  · simp [hS]
  · set m : ℕ := S.max' hSne
    have hm_mem : m ∈ S := Finset.max'_mem S hSne
    have hm_Icc : m ∈ Finset.Icc 1 (a0 ℓ) := (Finset.mem_filter.mp hm_mem).1
    have hm_gt : lam < Λ ℓ m := (Finset.mem_filter.mp hm_mem).2
    have hSeq : S = Finset.Icc 1 m := by
      ext j
      constructor
      · intro hj
        exact Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1, Finset.le_max' S j hj⟩
      · intro hj
        have hj_Icc : j ∈ Finset.Icc 1 (a0 ℓ) :=
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
            le_trans (Finset.mem_Icc.mp hj).2 (Finset.mem_Icc.mp hm_Icc).2⟩
        have hle : Λ ℓ m ≤ Λ ℓ j := hanti ℓ hj_Icc hm_Icc (Finset.mem_Icc.mp hj).2
        exact Finset.mem_filter.mpr ⟨hj_Icc, lt_of_lt_of_le hm_gt hle⟩
    have hcard : S.card = m := by
      rw [hSeq, Nat.card_Icc]
      omega
    rw [hcard]
    exact hSeq

private lemma le_cutoffAlloc_iff_of_antitoneOn {L : ℕ} {a0 : Fin L → ℕ} {Λ : Fin L → ℕ → ℝ}
    (hanti : ∀ ℓ, AntitoneOn (Λ ℓ) (Finset.Icc 1 (a0 ℓ))) (lam : ℝ) (ℓ : Fin L) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 (a0 ℓ)) :
    j ≤ cutoffAlloc a0 Λ lam ℓ ↔ lam < Λ ℓ j := by
  have hfilt := filter_gt_eq_Icc_cutoffAlloc_of_antitoneOn hanti lam ℓ
  have hmem : j ∈ (Finset.Icc 1 (a0 ℓ)).filter (fun i ↦ lam < Λ ℓ i) ↔
      j ∈ Finset.Icc 1 (cutoffAlloc a0 Λ lam ℓ) := by
    rw [hfilt]
  simp only [Finset.mem_filter, Finset.mem_Icc] at hmem
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hja : j ≤ a0 ℓ := (Finset.mem_Icc.mp hj).2
  tauto

/-- For any antitone marginal index table `Λ` on `{1, ..., a0 ℓ}`, the smallest maximizer of
`marginalSumObjective Λ ℓ lam` over `Finset.Icc 0 (a0 ℓ)` equals `cutoffAlloc a0 Λ lam ℓ`. -/
theorem smallestArgmax_marginalSumObjective_eq_cutoffAlloc {L : ℕ} {a0 : Fin L → ℕ}
    {Λ : Fin L → ℕ → ℝ} (hanti : ∀ ℓ, AntitoneOn (Λ ℓ) (Finset.Icc 1 (a0 ℓ)))
    (lam : ℝ) (ℓ : Fin L) :
    Optimization.ComparativeStatics.smallestArgmax (Finset.Icc 0 (a0 ℓ))
        (Finset.nonempty_Icc.mpr (Nat.zero_le (a0 ℓ))) (marginalSumObjective Λ ℓ lam) =
      cutoffAlloc a0 Λ lam ℓ := by
  set k : ℕ := cutoffAlloc a0 Λ lam ℓ
  have hthresh : ∀ j ∈ Finset.Icc 1 (a0 ℓ), j ≤ k ↔ lam < Λ ℓ j :=
    fun j hj ↦ le_cutoffAlloc_iff_of_antitoneOn hanti lam ℓ hj
  rw [Optimization.ComparativeStatics.smallestArgmax_eq_iff]
  refine ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le k, cutoffAlloc_le a0 Λ lam ℓ⟩, ?_, ?_⟩
  · intro b hb
    rcases le_total b k with hbk | hkb
    · have hsub := marginalSumObjective_sub Λ ℓ lam hbk
      have hnonneg : 0 ≤ ∑ j ∈ Finset.Icc (b + 1) k, (Λ ℓ j - lam) := by
        refine Finset.sum_nonneg fun j hj ↦ ?_
        have hj_mem : j ∈ Finset.Icc 1 (a0 ℓ) :=
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
            le_trans (Finset.mem_Icc.mp hj).2 (cutoffAlloc_le a0 Λ lam ℓ)⟩
        have hlt : lam < Λ ℓ j := (hthresh j hj_mem).mp (Finset.mem_Icc.mp hj).2
        linarith
      linarith
    · have hsub := marginalSumObjective_sub Λ ℓ lam hkb
      have hnonpos : ∑ j ∈ Finset.Icc (k + 1) b, (Λ ℓ j - lam) ≤ 0 := by
        refine Finset.sum_nonpos fun j hj ↦ ?_
        have hj_mem : j ∈ Finset.Icc 1 (a0 ℓ) :=
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
            le_trans (Finset.mem_Icc.mp hj).2 (Finset.mem_Icc.mp hb).2⟩
        have hnotgt : ¬ lam < Λ ℓ j := by
          intro hlt
          have hle := (hthresh j hj_mem).mpr hlt
          have := (Finset.mem_Icc.mp hj).1
          omega
        linarith
      linarith
  · intro b _ hbk
    have hsub := marginalSumObjective_sub Λ ℓ lam hbk.le
    have hne : (Finset.Icc (b + 1) k).Nonempty := Finset.nonempty_Icc.mpr (by omega)
    have hpos : 0 < ∑ j ∈ Finset.Icc (b + 1) k, (Λ ℓ j - lam) := by
      refine Finset.sum_pos (fun j hj ↦ ?_) hne
      have hj_mem : j ∈ Finset.Icc 1 (a0 ℓ) :=
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
          le_trans (Finset.mem_Icc.mp hj).2 (cutoffAlloc_le a0 Λ lam ℓ)⟩
      have hlt : lam < Λ ℓ j := (hthresh j hj_mem).mp (Finset.mem_Icc.mp hj).2
      linarith
    linarith

/-- For any positive antitone index table `Λ`, the priority indices extracted via `indexOfAction`
from the optimal action staircase of `marginalSumObjective Λ` recover `Λ ℓ j` identically on
`Finset.Icc 1 (a0 ℓ)`. -/
theorem indexOfAction_marginalSumObjective_eq {L : ℕ} {a0 : Fin L → ℕ} {Λ : Fin L → ℕ → ℝ}
    (hpos : ∀ ℓ, ∀ j ∈ Finset.Icc 1 (a0 ℓ), 0 < Λ ℓ j)
    (hanti : ∀ ℓ, AntitoneOn (Λ ℓ) (Finset.Icc 1 (a0 ℓ)))
    (ℓ : Fin L) {j : ℕ} (hj : j ∈ Finset.Icc 1 (a0 ℓ)) :
    indexOfAction
      (fun μ ↦ Optimization.ComparativeStatics.smallestArgmax (Finset.Icc 0 (a0 ℓ))
        (Finset.nonempty_Icc.mpr (Nat.zero_le (a0 ℓ))) (marginalSumObjective Λ ℓ μ)) j =
      Λ ℓ j := by
  have hset :
      {μ : ℝ | 0 ≤ μ ∧ Optimization.ComparativeStatics.smallestArgmax (Finset.Icc 0 (a0 ℓ))
        (Finset.nonempty_Icc.mpr (Nat.zero_le (a0 ℓ))) (marginalSumObjective Λ ℓ μ) < j} =
      Set.Ici (Λ ℓ j) := by
    ext μ
    simp only [Set.mem_ofPred_eq, Set.mem_Ici,
      smallestArgmax_marginalSumObjective_eq_cutoffAlloc hanti μ ℓ]
    have hlt_iff : cutoffAlloc a0 Λ μ ℓ < j ↔ Λ ℓ j ≤ μ := by
      rw [← not_le, le_cutoffAlloc_iff_of_antitoneOn hanti μ ℓ hj, not_lt]
    rw [hlt_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_trans (hpos ℓ j hj).le h, h⟩⟩
  rw [indexOfAction_def, hset, csInf_Ici]

/-- Unconstrained (`lam = 0`) driver slot counts `(4, 3, 2)` for Stores A, B, and C in the
Section 6.3 three-store illustration (`main.tex`, lines 874–890). -/
def demoSlots : Fin 3 → ℕ
  | 0 => 4
  | 1 => 3
  | 2 => 2

/-- Store A (`0 : Fin 3`) requests `4` unconstrained slots. -/
@[simp, grind =]
theorem demoSlots_zero : demoSlots 0 = 4 := rfl

/-- Store B (`1 : Fin 3`) requests `3` unconstrained slots. -/
@[simp, grind =]
theorem demoSlots_one : demoSlots 1 = 3 := rfl

/-- Store C (`2 : Fin 3`) requests `2` unconstrained slots. -/
@[simp, grind =]
theorem demoSlots_two : demoSlots 2 = 2 := rfl

/-- Priority-index table for Stores A (`[80, 50, 20, 5]`), B (`[70, 35, 10]`), and C (`[60, 15]`)
from Section 6.3 (`main.tex`, lines 874–890). -/
def demoIndex (ℓ : Fin 3) (j : ℕ) : ℝ :=
  match ℓ.val, j with
  | 0, 1 => 80
  | 0, 2 => 50
  | 0, 3 => 20
  | 0, 4 => 5
  | 1, 1 => 70
  | 1, 2 => 35
  | 1, 3 => 10
  | 2, 1 => 60
  | 2, 2 => 15
  | _, _ => 0

/-- Definitional equality for `demoIndex`. -/
theorem demoIndex_def (ℓ : Fin 3) (j : ℕ) :
    demoIndex ℓ j =
      match ℓ.val, j with
      | 0, 1 => 80
      | 0, 2 => 50
      | 0, 3 => 20
      | 0, 4 => 5
      | 1, 1 => 70
      | 1, 2 => 35
      | 1, 3 => 10
      | 2, 1 => 60
      | 2, 2 => 15
      | _, _ => 0 := rfl

/-- Within each store in the Section 6.3 three-store table, priority indices are non-increasing in
slot rank. -/
theorem demoIndex_antitone (ℓ : Fin 3) :
    AntitoneOn (demoIndex ℓ) (Finset.Icc 1 (demoSlots ℓ)) := by
  intro j₁ hj₁ j₂ hj₂ hj
  simp only [Finset.coe_Icc, Set.mem_Icc] at hj₁ hj₂
  induction j₂, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine le_trans ?_ (ih ⟨by omega, by omega⟩)
    fin_cases ℓ
    · simp only [Fin.zero_eta, demoSlots_zero] at hj₂
      obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      all_goals simp only [Fin.zero_eta, demoIndex_def, Fin.val_zero]; norm_num
    · simp only [Fin.mk_one, demoSlots_one] at hj₂
      obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
      all_goals simp only [Fin.mk_one, demoIndex_def, Fin.val_one]; norm_num
    · simp only [Fin.reduceFinMk, demoSlots_two] at hj₂
      obtain rfl : k = 1 := by omega
      simp only [Fin.reduceFinMk, demoIndex_def, Fin.val_two]; norm_num

/-- Every active slot in the Section 6.3 three-store table has strictly positive priority index. -/
theorem demoIndex_pos (ℓ : Fin 3) {j : ℕ} (hj : j ∈ Finset.Icc 1 (demoSlots ℓ)) :
    0 < demoIndex ℓ j := by
  have hj_le := demoIndex_antitone ℓ hj
    (Finset.mem_Icc.mpr ⟨by fin_cases ℓ <;> simp, le_rfl⟩) (Finset.mem_Icc.mp hj).2
  have hlast : 0 < demoIndex ℓ (demoSlots ℓ) := by
    fin_cases ℓ <;> (simp only [demoSlots, demoIndex_def]; norm_num)
  exact lt_of_lt_of_le hlast hj_le

/-- **Concrete three-store, six-driver allocation table**: for every clearing price
`lam ∈ Set.Ico (15 : ℝ) 20`, `totalCutoffAlloc demoSlots demoIndex lam = 6` and `cutoffAlloc`
assigns `(3, 2, 1)` drivers to Stores `(A, B, C)` (`main.tex`,
Section 6.3, lines 874–890). -/
theorem demo_cutoffAlloc_eq {lam : ℝ} (hlam : lam ∈ Set.Ico (15 : ℝ) 20) :
    totalCutoffAlloc demoSlots demoIndex lam = 6 ∧
    cutoffAlloc demoSlots demoIndex lam 0 = 3 ∧
    cutoffAlloc demoSlots demoIndex lam 1 = 2 ∧
    cutoffAlloc demoSlots demoIndex lam 2 = 1 := by
  rcases hlam with ⟨hge, hlt⟩
  have hA : cutoffAlloc demoSlots demoIndex lam 0 = 3 := by
    rw [cutoffAlloc_def, demoSlots_zero]
    refine card_filter_gt_eq_of_threshold (by omega) fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    obtain rfl | rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    all_goals
      simp only [demoIndex_def, Fin.val_zero]
      constructor <;> intro <;> first | omega | linarith
  have hB : cutoffAlloc demoSlots demoIndex lam 1 = 2 := by
    rw [cutoffAlloc_def, demoSlots_one]
    refine card_filter_gt_eq_of_threshold (by omega) fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals
      simp only [demoIndex_def, Fin.val_one]
      constructor <;> intro <;> first | omega | linarith
  have hC : cutoffAlloc demoSlots demoIndex lam 2 = 1 := by
    rw [cutoffAlloc_def, demoSlots_two]
    refine card_filter_gt_eq_of_threshold (by omega) fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
    all_goals
      simp only [demoIndex_def, Fin.val_two]
      constructor <;> intro <;> first | omega | linarith
  have htot : totalCutoffAlloc demoSlots demoIndex lam = 6 := by
    rw [totalCutoffAlloc_def, Fin.sum_univ_three, hA, hB, hC]
  exact ⟨htot, hA, hB, hC⟩

/-- The `marginalSumObjective demoIndex` staircase recovers every entry of the Section 6.3
three-store table via `indexOfAction`. -/
theorem demo_indexOfAction_eq (ℓ : Fin 3) {j : ℕ} (hj : j ∈ Finset.Icc 1 (demoSlots ℓ)) :
    indexOfAction
      (fun μ ↦ Optimization.ComparativeStatics.smallestArgmax (Finset.Icc 0 (demoSlots ℓ))
        (Finset.nonempty_Icc.mpr (Nat.zero_le (demoSlots ℓ)))
        (marginalSumObjective demoIndex ℓ μ)) j =
      demoIndex ℓ j :=
  indexOfAction_marginalSumObjective_eq (fun i _ hi ↦ demoIndex_pos i hi) demoIndex_antitone ℓ hj

/-- The six highest-ranked driver-slots across Stores A, B, and C in the Section 6.3 table:
`A`'s 1st–3rd (`80, 50, 20`), `B`'s 1st–2nd (`70, 35`), and `C`'s 1st (`60`). -/
def demoTopSix : Finset (Σ _ : Fin 3, ℕ) :=
  {⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨2, 1⟩}

/-- Definitional equality for `demoTopSix`. -/
theorem demoTopSix_def :
    demoTopSix = {⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨2, 1⟩} := rfl

private lemma demoTopSix_subset : demoTopSix ⊆ slotPool demoSlots := by
  intro p hp
  rw [demoTopSix_def] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mem_slotPool]

private lemma demoTopSix_greedy :
    ∀ p ∈ demoTopSix, ∀ q ∈ slotPool demoSlots \ demoTopSix,
      demoIndex q.1 q.2 ≤ demoIndex p.1 p.2 := by
  intro p hp q hq
  have hq_mem : q ∈ slotPool demoSlots := (Finset.mem_sdiff.mp hq).1
  have hq_not : q ∉ demoTopSix := (Finset.mem_sdiff.mp hq).2
  have hq_le : demoIndex q.1 q.2 ≤ 15 := by
    rcases q with ⟨ℓ, j⟩
    rw [mem_slotPool] at hq_mem
    fin_cases ℓ
    · simp only [Fin.zero_eta, demoSlots_zero] at hq_mem
      obtain rfl | rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      all_goals first
        | (exfalso; apply hq_not; simp [demoTopSix_def]; done)
        | (simp only [Fin.zero_eta, demoIndex_def, Fin.val_zero]; norm_num)
    · simp only [Fin.mk_one, demoSlots_one] at hq_mem
      obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      all_goals first
        | (exfalso; apply hq_not; simp [demoTopSix_def]; done)
        | (simp only [Fin.mk_one, demoIndex_def, Fin.val_one]; norm_num)
    · simp only [Fin.reduceFinMk, demoSlots_two] at hq_mem
      obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
      all_goals first
        | (exfalso; apply hq_not; simp [demoTopSix_def]; done)
        | (simp only [Fin.reduceFinMk, demoIndex_def, Fin.val_two]; norm_num)
  have hp_ge : 20 ≤ demoIndex p.1 p.2 := by
    rw [demoTopSix_def] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [demoIndex_def, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num)
  linarith

/-- The explicit six-slot greedy selection `demoTopSix` matches `cutoffAlloc demoSlots demoIndex`
at every clearing price `lam ∈ Set.Ico (15 : ℝ) 20`, assigning `(3, 2, 1)` to Stores `(A, B, C)`.
-/
theorem demo_topSix_eq_cutoffAlloc {lam : ℝ} (hlam : lam ∈ Set.Ico (15 : ℝ) 20) :
    (∀ ℓ : Fin 3, (demoTopSix.filter fun p ↦ p.1 = ℓ).card =
      cutoffAlloc demoSlots demoIndex lam ℓ) ∧
    (demoTopSix.filter fun p ↦ p.1 = 0).card = 3 ∧
    (demoTopSix.filter fun p ↦ p.1 = 1).card = 2 ∧
    (demoTopSix.filter fun p ↦ p.1 = 2).card = 1 := by
  have hcard : demoTopSix.card = totalCutoffAlloc demoSlots demoIndex lam := by
    rw [(demo_cutoffAlloc_eq hlam).1, demoTopSix_def]
    decide
  have hall : ∀ ℓ : Fin 3, (demoTopSix.filter fun p ↦ p.1 = ℓ).card =
      cutoffAlloc demoSlots demoIndex lam ℓ :=
    fun ℓ ↦ greedy_top_slots_eq_cutoffAlloc demoTopSix_subset hcard demoTopSix_greedy ℓ
  rcases demo_cutoffAlloc_eq hlam with ⟨_, hA, hB, hC⟩
  exact ⟨hall, by rw [hall 0, hA], by rw [hall 1, hB], by rw [hall 2, hC]⟩

/-- Deterministic `greedyTopSlots` and `greedyAlloc` with pool budget `N = 6` match `demoTopSix`
and assign `(3, 2, 1)` drivers to Stores `(A, B, C)` in the Section 6.3 illustration. -/
theorem demo_greedyAlloc_eq :
    greedyTopSlots demoIndex (slotPool demoSlots) 6 = demoTopSix ∧
      greedyAlloc demoIndex (slotPool demoSlots) 6 0 = 3 ∧
      greedyAlloc demoIndex (slotPool demoSlots) 6 1 = 2 ∧
      greedyAlloc demoIndex (slotPool demoSlots) 6 2 = 1 := by
  have hlam : (17 : ℝ) ∈ Set.Ico (15 : ℝ) 20 := by constructor <;> norm_num
  have h6 : 6 = totalCutoffAlloc demoSlots demoIndex (17 : ℝ) :=
    (demo_cutoffAlloc_eq hlam).1.symm
  have hcard : demoTopSix.card = totalCutoffAlloc demoSlots demoIndex (17 : ℝ) := by
    rw [(demo_cutoffAlloc_eq hlam).1, demoTopSix_def]
    decide
  have htop_eq : demoTopSix = (slotPool demoSlots).filter fun p ↦ (17 : ℝ) < demoIndex p.1 p.2 :=
    slotPool_filter_eq_of_greedy demoTopSix_subset hcard demoTopSix_greedy
  have htop_alloc : ∀ ℓ : Fin 3, greedyAlloc demoIndex (slotPool demoSlots) 6 ℓ =
      cutoffAlloc demoSlots demoIndex (17 : ℝ) ℓ :=
    fun ℓ ↦ greedyAlloc_eq_cutoffAlloc demoSlots demoIndex h6 ℓ
  have hgtop_sub : greedyTopSlots demoIndex (slotPool demoSlots) 6 ⊆ slotPool demoSlots :=
    greedyTopSlots_subset demoIndex (slotPool demoSlots) 6
  have hgtop_card :
      (greedyTopSlots demoIndex (slotPool demoSlots) 6).card =
        totalCutoffAlloc demoSlots demoIndex (17 : ℝ) := by
    rw [card_greedyTopSlots, card_slotPool, show ∑ ℓ : Fin 3, demoSlots ℓ = 9 by decide,
      ← h6]
    decide
  have hgtop_greedy :
      ∀ p ∈ greedyTopSlots demoIndex (slotPool demoSlots) 6,
        ∀ q ∈ slotPool demoSlots \ greedyTopSlots demoIndex (slotPool demoSlots) 6,
          demoIndex q.1 q.2 ≤ demoIndex p.1 p.2 := by
    intro p hp q hq
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    have hq_mem : q ∈ slotPool demoSlots := (Finset.mem_sdiff.mp hq).1
    have hq_not : q ∉ greedyTopSlots demoIndex (slotPool demoSlots) 6 :=
      (Finset.mem_sdiff.mp hq).2
    let k := (slotRanking demoIndex (slotPool demoSlots)).symm ⟨q, hq_mem⟩
    have hσk : (slotRanking demoIndex (slotPool demoSlots) k).1 = q := by simp [k]
    have hk_ge : 6 ≤ k.val := by
      by_contra hlt
      push Not at hlt
      apply hq_not
      exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hσk⟩
    have hi_lt : i.val < 6 := (Finset.mem_filter.mp hi).2
    rw [← hσk]
    exact slotRanking_antitone demoIndex (slotPool demoSlots)
      (Fin.le_iff_val_le_val.mpr (le_trans hi_lt.le hk_ge))
  have hgtop_eq : greedyTopSlots demoIndex (slotPool demoSlots) 6 = demoTopSix := by
    rw [slotPool_filter_eq_of_greedy hgtop_sub hgtop_card hgtop_greedy, ← htop_eq]
  rcases demo_cutoffAlloc_eq hlam with ⟨_, hA, hB, hC⟩
  exact ⟨hgtop_eq, by rw [htop_alloc 0, hA], by rw [htop_alloc 1, hB], by rw [htop_alloc 2, hC]⟩

/-- **Joint intended-domain Lagrangian optimality witness for Section 6.3**: for
`marginalSumObjective demoIndex` at any clearing price `lam ∈ Set.Ico (15 : ℝ) 20`, the allocation
`(3, 2, 1)` maximizes the decoupled Lagrangian objective over all `a ℓ ≤ demoSlots ℓ`. -/
theorem demo_greedy_maximizes_lagrangian {lam : ℝ} (hlam : lam ∈ Set.Ico (15 : ℝ) 20)
    (a : Fin 3 → ℕ) (ha : ∀ ℓ : Fin 3, a ℓ ≤ demoSlots ℓ) :
    ∑ ℓ : Fin 3, marginalSumObjective demoIndex ℓ lam (a ℓ) ≤
      ∑ ℓ : Fin 3, marginalSumObjective demoIndex ℓ lam (![3, 2, 1] ℓ) := by
  rcases demo_cutoffAlloc_eq hlam with ⟨_, hA, hB, hC⟩
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  have hcut : ![3, 2, 1] ℓ = cutoffAlloc demoSlots demoIndex lam ℓ := by
    fin_cases ℓ
    · simpa using hA.symm
    · simpa using hB.symm
    · simpa using hC.symm
  rw [hcut, ← smallestArgmax_marginalSumObjective_eq_cutoffAlloc demoIndex_antitone lam ℓ]
  exact Optimization.ComparativeStatics.le_apply_smallestArgmax (Finset.Icc 0 (demoSlots ℓ))
    (Finset.nonempty_Icc.mpr (Nat.zero_le (demoSlots ℓ))) (marginalSumObjective demoIndex ℓ lam)
    (Finset.mem_Icc.mpr ⟨Nat.zero_le (a ℓ), ha ℓ⟩)

end MarginalSumAndDemo

/-! ### Sharpness counterexample for standing assumption (A2) (`c_b > p - cₚ`) -/

section CounterexampleA2

/-- One-period Bellman value function `V_0(s)` for the sharpness counterexample to standing
assumption (A2) (`c_b > p - cₚ`), with `p = 20`, `cₐ = 5`, `cₚ = 5`, `c_b = 1 < 15 = p - cₚ`,
`c_lost = 25`, `v = 1`, `a ∈ {0, 1}`, and deterministic demand `x = 0`
(`main.tex`, Section 5.1, line 522). -/
noncomputable def counterexampleA2Value (s : ℕ) : ℝ :=
  (Finset.Icc 0 1).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le 1)) fun a ↦
    periodRewardRaw 20 5 5 1 1 s a 0 - 25 * (nextBacklog 1 s 0 a : ℝ)

/-- Definitional equality for `counterexampleA2Value`. -/
theorem counterexampleA2Value_def (s : ℕ) :
    counterexampleA2Value s =
      (Finset.Icc 0 1).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le 1)) fun a ↦
        periodRewardRaw 20 5 5 1 1 s a 0 - 25 * (nextBacklog 1 s 0 a : ℝ) := rfl

/-- At zero backlog (`s = 0`), the counterexample value is `0` (attained by `a = 0`). -/
theorem counterexampleA2Value_zero : counterexampleA2Value 0 = 0 := by
  rw [counterexampleA2Value_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun a ha ↦ ?_
    rw [Finset.mem_Icc] at ha
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    all_goals simp only [periodRewardRaw_def, nextBacklog_def]; norm_num
  · refine le_trans ?_ (Finset.le_sup' (fun a : ℕ ↦
      periodRewardRaw 20 5 5 1 1 0 a 0 - 25 * (nextBacklog 1 0 0 a : ℝ))
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
    simp only [periodRewardRaw_def, nextBacklog_def]
    norm_num

/-- At unit backlog (`s = 1`), the counterexample value is `9` (attained by dispatching `a = 1`
driver to fulfill the carried-over order for net margin `15`, wage `5`, and backlog penalty `1`). -/
theorem counterexampleA2Value_one : counterexampleA2Value 1 = 9 := by
  rw [counterexampleA2Value_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun a ha ↦ ?_
    rw [Finset.mem_Icc] at ha
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    all_goals simp only [periodRewardRaw_def, nextBacklog_def]; norm_num
  · refine le_trans ?_ (Finset.le_sup' (fun a : ℕ ↦
      periodRewardRaw 20 5 5 1 1 1 a 0 - 25 * (nextBacklog 1 1 0 a : ℝ))
      (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
    simp only [periodRewardRaw_def, nextBacklog_def]
    norm_num

/-- **Sharpness of standing assumption (A2)**: when `c_b = 1 < 15 = p - cₚ` violates (A2) while
all other economic inequalities hold, the one-period value function strictly increases from
`counterexampleA2Value 0 = 0` to `counterexampleA2Value 1 = 9`, violating both `StrictAnti` and
`Antitone` (`main.tex`, Section 5.1, line 522). -/
theorem not_strictAnti_without_A2 :
    counterexampleA2Value 0 < counterexampleA2Value 1 ∧
    ¬ StrictAnti counterexampleA2Value ∧
    ¬ Antitone counterexampleA2Value := by
  have hlt : counterexampleA2Value 0 < counterexampleA2Value 1 := by
    rw [counterexampleA2Value_zero, counterexampleA2Value_one]
    norm_num
  refine ⟨hlt, ?_, ?_⟩
  · intro hstrict
    exact not_lt_of_gt (hstrict (show (0 : ℕ) < 1 by omega)) hlt
  · intro hanti
    exact not_le_of_gt hlt (hanti (show (0 : ℕ) ≤ 1 by omega))

end CounterexampleA2

end Papers.arxiv_2607_06816
