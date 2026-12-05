module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Tino Brethouwer, Anne Buijsrogge,
   Robbert Fokkink, "Finite Stick Breaking Sequences", arXiv:2610.05067,
   https://arxiv.org/abs/2610.05067. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.ModEq
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Generalized `k`-Shattering Processes and the Generalized BET Construction

This module formalizes Section 6 ("Beyond stick-breaking") of Brethouwer, Buijsrogge, and Fokkink,
"Finite Stick Breaking Sequences" (`arXiv:2610.05067`), under standard Lean axioms.

Starting with a probability measure space `(X, μ)`, a `k`-shattering process (`k ≥ 2`) begins with
the trivial partition `{Set.univ}` and at each stage replaces one measurable piece of positive
measure by `k` pairwise disjoint measurable subpieces of positive measure whose union equals the
replaced piece. After `s` splits, the partition has `N = 1 + s * (k - 1)` pieces (`N ≥ 1` and
`N ≡ 1 [MOD (k - 1)]`).

## Main declarations

* `Papers.arxiv_2610_05067.IsAdmissibleCount`: admissible piece counts
  `1 ≤ n ∧ n ≡ 1 [MOD (k - 1)]`.
* `Papers.arxiv_2610_05067.KShatteringProcess`: probability-space `k`-shattering process
  generating finite measurable partitions of `X` into positive-measure pieces, with observables
  `pieceMeasures`, `maxMeasure` (`M_N`), `minMeasure` (`m_N`), `measureRatio` (`ρ_N = M_N / m_N`),
  `scaledSup` (`Λ_n`), and `scaledInf` (`λ_n`).
* `Papers.arxiv_2610_05067.KShatteringProcess.inv_sum_le_scaledSup`,
  `Papers.arxiv_2610_05067.KShatteringProcess.scaledInf_le_one_div_mul_inv_sum`,
  `Papers.arxiv_2610_05067.KShatteringProcess.limsup_admissible_mul_maxMeasure_ge`,
  `Papers.arxiv_2610_05067.KShatteringProcess.liminf_admissible_mul_minMeasure_le`:
  generalized de Bruijn–Erdős finite and asymptotic bounds for `k`-shattering.
* `Papers.arxiv_2610_05067.KShatteringProcess.mul_minMeasure_step_le_maxMeasure`,
  `Papers.arxiv_2610_05067.KShatteringProcess.exists_admissible_measureRatio_gt`,
  `Papers.arxiv_2610_05067.KShatteringProcess.limsup_admissible_measureRatio_ge`:
  generalized lower bound on the largest-to-smallest measure ratio `ρ_n`.
* `Papers.arxiv_2610_05067.generalizedBETProcess`,
  `Papers.arxiv_2610_05067.generalizedBETProcess_allThreeBounds`,
  `Papers.arxiv_2610_05067.exists_kShatteringProcess_allThreeBounds`: logarithmic `k`-shattering
  process on `unitInterval` achieving all three optimal strict bounds at every admissible stage.

## Source correspondence

* `\label{lem:generalized}`: `KShatteringProcess.inv_sum_le_scaledSup`,
  `KShatteringProcess.scaledInf_le_one_div_mul_inv_sum`, `tendsto_sum_one_div_add_mul`,
  `tendsto_sum_one_div_mul_sub_mul`, `KShatteringProcess.frequently_admissible_mul_maxMeasure_gt`,
  `KShatteringProcess.limsup_admissible_mul_maxMeasure_ge`,
  `KShatteringProcess.frequently_admissible_mul_minMeasure_lt`,
  `KShatteringProcess.liminf_admissible_mul_minMeasure_le`,
  `KShatteringProcess.liminf_ennreal_admissible_mul_minMeasure_le`.
* `\label{lem:ratio-generalized}`: `KShatteringProcess.mul_minMeasure_step_le_maxMeasure`,
  `KShatteringProcess.exists_admissible_measureRatio_gt`,
  `KShatteringProcess.limsup_admissible_measureRatio_ge`.
* `\label{lem:generalized-BET}` and `\label{ineq:kall3}`: `generalizedBETProcess`,
  `generalizedBETProcess_maxMeasure`, `generalizedBETProcess_minMeasure`,
  `generalizedBETProcess_measureRatio_lt`, `generalizedBETProcess_mul_maxMeasure_lt`,
  `generalizedBETProcess_mul_minMeasure_gt`, `generalizedBETProcess_allThreeBounds`,
  `exists_kShatteringProcess_allThreeBounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_05067

open MeasureTheory Set Filter
open scoped Topology

/-! ### Admissible piece counts and windows -/

/-- An integer `n` is an admissible piece count for `k`-shattering when `1 ≤ n` and
`n ≡ 1 [MOD (k - 1)]`, i.e., `n = 1 + s * (k - 1)` after `s` splits. -/
def IsAdmissibleCount (k n : ℕ) : Prop := 1 ≤ n ∧ n ≡ 1 [MOD (k - 1)]

/-- Unfolding characterization of `IsAdmissibleCount`. -/
theorem isAdmissibleCount_def (k n : ℕ) :
    IsAdmissibleCount k n ↔ 1 ≤ n ∧ n ≡ 1 [MOD (k - 1)] := by rfl

@[simp, grind =]
theorem isAdmissibleCount_iff_exists {k n : ℕ} :
    IsAdmissibleCount k n ↔ ∃ s : ℕ, n = 1 + s * (k - 1) := by
  rw [isAdmissibleCount_def]
  refine ⟨fun ⟨hn1, hmod⟩ ↦ ?_, fun ⟨s, hs⟩ ↦
    ⟨by omega, hs ▸ by simp [Nat.ModEq, Nat.add_mul_mod_self_right]⟩⟩
  obtain ⟨s, hs⟩ := (Nat.modEq_iff_dvd' hn1).mp hmod.symm
  rw [Nat.mul_comm] at hs; exact ⟨s, by omega⟩

/-- The initial piece count `1` is admissible for every branching factor `k`. -/
theorem isAdmissibleCount_one (k : ℕ) : IsAdmissibleCount k 1 :=
  isAdmissibleCount_iff_exists.mpr ⟨0, by simp⟩

/-- Explicitly indexed piece counts `1 + s * (k - 1)` are admissible. -/
theorem isAdmissibleCount_add_mul (k s : ℕ) : IsAdmissibleCount k (1 + s * (k - 1)) :=
  isAdmissibleCount_iff_exists.mpr ⟨s, rfl⟩

/-- Performing one `k`-shattering split increments an admissible count `n` to `n + (k - 1)`. -/
theorem isAdmissibleCount_step {k n : ℕ} (hn : IsAdmissibleCount k n) :
    IsAdmissibleCount k (n + (k - 1)) := by
  obtain ⟨s, rfl⟩ := isAdmissibleCount_iff_exists.mp hn
  exact isAdmissibleCount_iff_exists.mpr ⟨s + 1, by ring⟩
private lemma add_pred_mul_eq_mul_sub {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    n + (k - 1) * (n - 1) = k * n - (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 + m - 1 = 1 + m by omega, show 1 + r - 1 = r by omega,
    show (2 + m) * (1 + r) = (1 + r + (1 + m) * r) + (1 + m) by ring, Nat.add_sub_cancel]
private lemma pred_mul_le_mul {k n j : ℕ} (hj : j ≤ n) : (k - 1) * j ≤ k * n :=
  Nat.mul_le_mul (Nat.sub_le k 1) hj
private lemma sub_one_le_mul {k n : ℕ} (hn : 1 ≤ n) : k - 1 ≤ k * n := by
  simpa using pred_mul_le_mul (k := k) hn
private lemma one_add_stop_mul_eq {k s₀ : ℕ} (hk : 2 ≤ k) :
    1 + (1 + k * s₀) * (k - 1) = k * (1 + s₀ * (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2 + m - 1 = 1 + m by omega]; ring
private lemma mul_sub_mul_eq_stage {k s₀ j : ℕ} (hk : 2 ≤ k) (hj : j ≤ 1 + k * s₀) :
    k * (1 + s₀ * (k - 1)) - (k - 1) * j = 1 + (1 + k * s₀ - j) * (k - 1) := by
  rw [← one_add_stop_mul_eq hk]
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hj
  rw [ht, Nat.add_sub_cancel_left,
    show 1 + (j + t) * (k - 1) = (1 + t * (k - 1)) + (k - 1) * j by ring, Nat.add_sub_cancel]

/-- If `n` is admissible for `k ≥ 2`, then `k * n - (k - 1)` is also admissible. -/
theorem isAdmissibleCount_mul_sub {k n : ℕ} (hk : 2 ≤ k) (hn : IsAdmissibleCount k n) :
    IsAdmissibleCount k (k * n - (k - 1)) := by
  obtain ⟨s, rfl⟩ := isAdmissibleCount_iff_exists.mp hn
  refine isAdmissibleCount_iff_exists.mpr ⟨k * s, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2 + m - 1 = 1 + m by omega,
    show (2 + m) * (1 + s * (1 + m)) = (1 + (2 + m) * s * (1 + m)) + (1 + m) by ring,
    Nat.add_sub_cancel]

/-- If `n` is admissible for `k ≥ 2`, then `k * n` is also admissible. -/
theorem isAdmissibleCount_mul {k n : ℕ} (hk : 2 ≤ k) (hn : IsAdmissibleCount k n) :
    IsAdmissibleCount k (k * n) := by
  obtain ⟨s, rfl⟩ := isAdmissibleCount_iff_exists.mp hn
  exact isAdmissibleCount_iff_exists.mpr ⟨1 + k * s, (one_add_stop_mul_eq hk).symm⟩
private lemma stage_mul_eq_of_admissible {k n : ℕ} (hn : IsAdmissibleCount k n) :
    1 + (n - 1) / (k - 1) * (k - 1) = n := by
  obtain ⟨s, rfl⟩ := isAdmissibleCount_iff_exists.mp hn
  rcases le_or_gt k 1 with hk1 | hk1
  · simp [show k - 1 = 0 by omega]
  · simp [Nat.mul_div_cancel _ (show 0 < k - 1 by omega)]
private lemma stage_of_add_mul {k : ℕ} (hk : 2 ≤ k) (s : ℕ) :
    (1 + s * (k - 1) - 1) / (k - 1) = s := by
  simpa using Nat.mul_div_cancel s (show 0 < k - 1 by omega)

/-- The finite window of admissible counts `i` satisfying `n / k < i ≤ n`. -/
def admissibleWindow (k n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun i ↦ n < k * i ∧ i ≡ 1 [MOD (k - 1)])

/-- Unfolding identity for `admissibleWindow`. -/
theorem admissibleWindow_def (k n : ℕ) : admissibleWindow k n =
      (Finset.Icc 1 n).filter (fun i ↦ n < k * i ∧ i ≡ 1 [MOD (k - 1)]) := by rfl

@[simp, grind =]
theorem mem_admissibleWindow_iff {k n i : ℕ} :
    i ∈ admissibleWindow k n ↔ n < k * i ∧ i ≤ n ∧ IsAdmissibleCount k i := by
  rw [admissibleWindow_def, isAdmissibleCount_def]
  simp only [Finset.mem_filter, Finset.mem_Icc]; tauto

/-- Real-inequality characterization `(n : ℝ) / k < i` of membership in `admissibleWindow k n`
for positive `k`. -/
theorem mem_admissibleWindow_iff_div_lt {k n i : ℕ} (hk : 0 < k) :
    i ∈ admissibleWindow k n ↔ (n : ℝ) / (k : ℝ) < (i : ℝ) ∧ i ≤ n ∧ IsAdmissibleCount k i := by
  rw [mem_admissibleWindow_iff, div_lt_iff₀ (Nat.cast_pos.mpr hk)]; norm_cast; simp [Nat.mul_comm]

/-- For `2 ≤ k` and `1 ≤ n`, the window `admissibleWindow k n` is nonempty. -/
theorem admissibleWindow_nonempty {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (admissibleWindow k n).Nonempty := by
  let s := (n - 1) / (k - 1)
  have hdiv : s * (k - 1) + (n - 1) % (k - 1) = n - 1 := by
    simpa [Nat.mul_comm] using Nat.div_add_mod (n - 1) (k - 1)
  have hmod : (n - 1) % (k - 1) < k - 1 := Nat.mod_lt _ (by omega)
  have hmul : s * (k - 1) ≤ k * (s * (k - 1)) := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨1 + s * (k - 1),
    mem_admissibleWindow_iff.mpr ⟨?_, by omega, isAdmissibleCount_add_mul k s⟩⟩
  calc
    n ≤ (k - 1) + s * (k - 1) := by omega
    _ < k + k * (s * (k - 1)) := by omega
    _ = k * (1 + s * (k - 1)) := by ring

/-! ### Probability-space `k`-shattering processes -/

/-- A `k`-shattering process on a measure space `(X, μ)`: starting from `{Set.univ}`, each step
replaces one piece `A` by `k` pairwise disjoint measurable subpieces of positive measure whose
union is `A`. -/
@[ext]
structure KShatteringProcess (X : Type*) [MeasurableSpace X] (μ : Measure X) (k : ℕ) where
  /-- The finite measurable partition after `s` splits (`1 + s * (k - 1)` pieces). -/
  pieces : ℕ → Finset (Set X)
  /-- The process starts at stage `0` with the single piece `Set.univ`. -/
  pieces_zero : pieces 0 = {Set.univ}
  /-- Every piece at every stage is measurable. -/
  measurableSet_mem : ∀ (s : ℕ) {A : Set X}, A ∈ pieces s → MeasurableSet A
  /-- Pieces at each stage are pairwise disjoint. -/
  pairwiseDisjoint : ∀ s : ℕ, (pieces s : Set (Set X)).PairwiseDisjoint id
  /-- Every piece at every stage has strictly positive measure. -/
  measure_pos : ∀ (s : ℕ) {A : Set X}, A ∈ pieces s → 0 < μ A
  /-- Each step replaces one existing piece `A` by `k` subpieces whose union is `A`. -/
  step_spec : ∀ s : ℕ, ∃ A ∈ pieces s, ∃ C : Finset (Set X),
    C.card = k ∧ ⋃₀ (C : Set (Set X)) = A ∧ pieces (s + 1) = (pieces s).erase A ∪ C

namespace KShatteringProcess

section Measure
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {k : ℕ}

/-- Every `k`-shattering process satisfies `1 ≤ k` because positive-measure pieces are nonempty. -/
theorem one_le_k (P : KShatteringProcess X μ k) : 1 ≤ k := by
  obtain ⟨A, hA, C, hcard, hU, -⟩ := P.step_spec 0
  have hpos : 0 < μ A := P.measure_pos 0 hA
  have hAne : A.Nonempty := nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hpos
  obtain ⟨x, hx⟩ := hAne
  rw [← hU, mem_sUnion] at hx
  obtain ⟨B, hB, -⟩ := hx
  have hCpos : 0 < C.card := Finset.card_pos.mpr ⟨B, hB⟩; omega
private lemma disjoint_erase_step (P : KShatteringProcess X μ k) (s : ℕ) {A : Set X}
    (hA : A ∈ P.pieces s) {C : Finset (Set X)} (hU : ⋃₀ (C : Set (Set X)) = A)
    (hstep : P.pieces (s + 1) = (P.pieces s).erase A ∪ C) :
    Disjoint ((P.pieces s).erase A) C := by
  classical
  rw [Finset.disjoint_left]
  intro Q hQerase hQC
  have hdisj : Disjoint Q A :=
    P.pairwiseDisjoint s (Finset.mem_erase.mp hQerase).2 hA (Finset.mem_erase.mp hQerase).1
  have hQempty : Q = ∅ := disjoint_self.mp (hdisj.mono_right (hU ▸ subset_sUnion_of_mem hQC))
  have hpos : 0 < μ Q := P.measure_pos (s + 1) (hstep ▸ Finset.mem_union_right _ hQC)
  simp [hQempty] at hpos

/-- After `s` splits, a `k`-shattering process has `1 + s * (k - 1)` pieces. -/
@[simp]
theorem card_pieces (P : KShatteringProcess X μ k) (s : ℕ) :
    (P.pieces s).card = 1 + s * (k - 1) := by
  classical
  have hk1 : 1 ≤ k := P.one_le_k
  induction s with
  | zero => simp [P.pieces_zero]
  | succ s ih =>
    obtain ⟨A, hA, C, hcard, hU, hstep⟩ := P.step_spec s
    rw [hstep, Finset.card_union_of_disjoint (P.disjoint_erase_step s hA hU hstep), hcard,
      Nat.succ_mul]
    have := Finset.card_erase_add_one hA; omega

/-- At every stage `s`, the partition `P.pieces s` is nonempty. -/
theorem pieces_nonempty (P : KShatteringProcess X μ k) (s : ℕ) : (P.pieces s).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h; have hcard := P.card_pieces s; rw [h, Finset.card_empty] at hcard; omega

/-- At every stage `s`, the union of `P.pieces s` equals `Set.univ`. -/
@[simp]
theorem sUnion_pieces (P : KShatteringProcess X μ k) (s : ℕ) :
    ⋃₀ (P.pieces s : Set (Set X)) = Set.univ := by
  classical
  induction s with
  | zero => simp [P.pieces_zero]
  | succ s ih =>
    obtain ⟨A, hA, C, -, hU, hstep⟩ := P.step_spec s
    rw [hstep, Finset.coe_union, sUnion_union, hU, union_comm, ← Set.sUnion_insert,
      ← Finset.coe_insert, Finset.insert_erase hA, ih]
private lemma card_inter_pieces_add_ge (P : KShatteringProcess X μ k) (s₀ j : ℕ) :
    (P.pieces s₀).card ≤ (P.pieces s₀ ∩ P.pieces (s₀ + j)).card + j := by
  classical
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨A, -, C, -, -, hstep⟩ := P.step_spec (s₀ + j)
    have hsub : (P.pieces s₀ ∩ P.pieces (s₀ + j)).erase A ⊆
        P.pieces s₀ ∩ P.pieces (s₀ + (j + 1)) := fun B hB ↦ by
      obtain ⟨hBA, hBmem⟩ := Finset.mem_erase.mp hB
      obtain ⟨hBs₀, hBsj⟩ := Finset.mem_inter.mp hBmem
      refine Finset.mem_inter.mpr ⟨hBs₀, ?_⟩
      rw [← Nat.add_assoc, hstep]; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hBA, hBsj⟩)
    have herase : (P.pieces s₀ ∩ P.pieces (s₀ + j)).card ≤
        ((P.pieces s₀ ∩ P.pieces (s₀ + j)).erase A).card + 1 := by
      by_cases hA : A ∈ P.pieces s₀ ∩ P.pieces (s₀ + j)
      · rw [Finset.card_erase_add_one hA]
      · rw [Finset.erase_eq_of_notMem hA]; omega
    have := Finset.card_le_card hsub; omega
private lemma card_sdiff_pieces_add_le (P : KShatteringProcess X μ k) (s j : ℕ) :
    (P.pieces (s + j) \ P.pieces s).card ≤ k * j := by
  classical
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨A, -, C, hcard, -, hstep⟩ := P.step_spec (s + j)
    have hsub : P.pieces (s + (j + 1)) \ P.pieces s ⊆
        (P.pieces (s + j) \ P.pieces s) ∪ C := fun B hB ↦ by
      rw [Finset.mem_sdiff, ← Nat.add_assoc, hstep, Finset.mem_union] at hB
      rcases hB with ⟨hBerase | hBC, hBns⟩
      · exact Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hBerase, hBns⟩)
      · exact Finset.mem_union_right _ hBC
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); nlinarith
end Measure

section Observables
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {k : ℕ}

/-- Multiset of real piece measures `(μ A).toReal` at piece count `N` (stage
`(N - 1) / (k - 1)`). -/
noncomputable def pieceMeasures (P : KShatteringProcess X μ k) (N : ℕ) : Multiset ℝ :=
  (P.pieces ((N - 1) / (k - 1))).val.map (fun A ↦ (μ A).toReal)

/-- Unfolding identity for `pieceMeasures`. -/
theorem pieceMeasures_def (P : KShatteringProcess X μ k) (N : ℕ) :
    P.pieceMeasures N = (P.pieces ((N - 1) / (k - 1))).val.map (fun A ↦ (μ A).toReal) := by rfl

/-- Largest piece measure `M_N` when the partition has `N` pieces. -/
noncomputable def maxMeasure (P : KShatteringProcess X μ k) (N : ℕ) : ℝ :=
  (P.pieces ((N - 1) / (k - 1))).sup' (P.pieces_nonempty _) (fun A ↦ (μ A).toReal)

/-- Unfolding identity for `maxMeasure`. -/
theorem maxMeasure_def (P : KShatteringProcess X μ k) (N : ℕ) : P.maxMeasure N =
      (P.pieces ((N - 1) / (k - 1))).sup' (P.pieces_nonempty _) (fun A ↦ (μ A).toReal) := by rfl

/-- Smallest piece measure `m_N` when the partition has `N` pieces. -/
noncomputable def minMeasure (P : KShatteringProcess X μ k) (N : ℕ) : ℝ :=
  (P.pieces ((N - 1) / (k - 1))).inf' (P.pieces_nonempty _) (fun A ↦ (μ A).toReal)

/-- Unfolding identity for `minMeasure`. -/
theorem minMeasure_def (P : KShatteringProcess X μ k) (N : ℕ) : P.minMeasure N =
      (P.pieces ((N - 1) / (k - 1))).inf' (P.pieces_nonempty _) (fun A ↦ (μ A).toReal) := by rfl

/-- Ratio `ρ_N = M_N / m_N` of the largest to the smallest piece measure at piece count `N`. -/
noncomputable def measureRatio (P : KShatteringProcess X μ k) (N : ℕ) : ℝ :=
  P.maxMeasure N / P.minMeasure N

/-- Unfolding identity for `measureRatio`. -/
theorem measureRatio_def (P : KShatteringProcess X μ k) (N : ℕ) :
    P.measureRatio N = P.maxMeasure N / P.minMeasure N := by rfl

/-- Windowed supremum `Λ_n = sup {i * M_i | n / k < i ≤ n, i ≡ 1 [MOD k - 1]}`. -/
noncomputable def scaledSup (P : KShatteringProcess X μ k) (n : ℕ) : ℝ :=
  sSup ((fun i : ℕ ↦ (i : ℝ) * P.maxMeasure i) '' (admissibleWindow k n : Set ℕ))

/-- Unfolding identity for `scaledSup`. -/
theorem scaledSup_def (P : KShatteringProcess X μ k) (n : ℕ) : P.scaledSup n =
      sSup ((fun i : ℕ ↦ (i : ℝ) * P.maxMeasure i) '' (admissibleWindow k n : Set ℕ)) := by rfl

/-- Windowed infimum `λ_n = inf {i * m_i | n / k < i ≤ n, i ≡ 1 [MOD k - 1]}`. -/
noncomputable def scaledInf (P : KShatteringProcess X μ k) (n : ℕ) : ℝ :=
  sInf ((fun i : ℕ ↦ (i : ℝ) * P.minMeasure i) '' (admissibleWindow k n : Set ℕ))

/-- Unfolding identity for `scaledInf`. -/
theorem scaledInf_def (P : KShatteringProcess X μ k) (n : ℕ) : P.scaledInf n =
      sInf ((fun i : ℕ ↦ (i : ℝ) * P.minMeasure i) '' (admissibleWindow k n : Set ℕ)) := by rfl
private lemma le_maxMeasure_of_mem (P : KShatteringProcess X μ k) {N : ℕ} {A : Set X}
    (hA : A ∈ P.pieces ((N - 1) / (k - 1))) : (μ A).toReal ≤ P.maxMeasure N :=
  Finset.le_sup' (fun B ↦ (μ B).toReal) hA
private lemma minMeasure_le_of_mem (P : KShatteringProcess X μ k) {N : ℕ} {A : Set X}
    (hA : A ∈ P.pieces ((N - 1) / (k - 1))) : P.minMeasure N ≤ (μ A).toReal :=
  Finset.inf'_le (fun B ↦ (μ B).toReal) hA
private lemma exists_mem_eq_maxMeasure (P : KShatteringProcess X μ k) (N : ℕ) :
    ∃ A ∈ P.pieces ((N - 1) / (k - 1)), (μ A).toReal = P.maxMeasure N := by
  obtain ⟨A, hA, hEq⟩ :=
    Finset.exists_mem_eq_sup' (P.pieces_nonempty ((N - 1) / (k - 1))) (fun B ↦ (μ B).toReal)
  exact ⟨A, hA, hEq.symm⟩
private lemma exists_mem_eq_minMeasure (P : KShatteringProcess X μ k) (N : ℕ) :
    ∃ A ∈ P.pieces ((N - 1) / (k - 1)), (μ A).toReal = P.minMeasure N := by
  obtain ⟨A, hA, hEq⟩ :=
    Finset.exists_mem_eq_inf' (P.pieces_nonempty ((N - 1) / (k - 1))) (fun B ↦ (μ B).toReal)
  exact ⟨A, hA, hEq.symm⟩

/-- `P.minMeasure N` does not exceed `P.maxMeasure N`. -/
theorem minMeasure_le_maxMeasure (P : KShatteringProcess X μ k) (N : ℕ) :
    P.minMeasure N ≤ P.maxMeasure N := by
  obtain ⟨A, hA, hEq⟩ := P.exists_mem_eq_minMeasure N; exact hEq ▸ P.le_maxMeasure_of_mem hA
private lemma le_scaledSup_of_mem (P : KShatteringProcess X μ k) {n i : ℕ}
    (hi : i ∈ admissibleWindow k n) : (i : ℝ) * P.maxMeasure i ≤ P.scaledSup n :=
  le_csSup ((admissibleWindow k n).finite_toSet.image _).bddAbove ⟨i, hi, rfl⟩
private lemma scaledInf_le_of_mem (P : KShatteringProcess X μ k) {n i : ℕ}
    (hi : i ∈ admissibleWindow k n) : P.scaledInf n ≤ (i : ℝ) * P.minMeasure i :=
  csInf_le ((admissibleWindow k n).finite_toSet.image _).bddBelow ⟨i, hi, rfl⟩
private lemma exists_mem_admissibleWindow_eq_scaledSup (P : KShatteringProcess X μ k) {n : ℕ}
    (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ∃ i ∈ admissibleWindow k n, (i : ℝ) * P.maxMeasure i = P.scaledSup n := by
  have hne := admissibleWindow_nonempty hk hn
  obtain ⟨i, hi, hiEq⟩ := Finset.exists_mem_eq_sup' hne (fun i : ℕ ↦ (i : ℝ) * P.maxMeasure i)
  exact ⟨i, hi, hiEq.symm.trans (by rw [scaledSup_def, ← Finset.sup'_eq_csSup_image])⟩
private lemma exists_mem_admissibleWindow_eq_scaledInf (P : KShatteringProcess X μ k) {n : ℕ}
    (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ∃ i ∈ admissibleWindow k n, (i : ℝ) * P.minMeasure i = P.scaledInf n := by
  have hne := admissibleWindow_nonempty hk hn
  obtain ⟨i, hi, hiEq⟩ := Finset.exists_mem_eq_inf' hne (fun i : ℕ ↦ (i : ℝ) * P.minMeasure i)
  exact ⟨i, hi, hiEq.symm.trans (by rw [scaledInf_def, ← Finset.inf'_eq_csInf_image])⟩
end Observables

section ProbabilityMeasure
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {k : ℕ}

/-- In a probability space, every piece at every stage has strictly positive real measure. -/
theorem toReal_pos_of_mem (P : KShatteringProcess X μ k) (s : ℕ) {A : Set X}
    (hA : A ∈ P.pieces s) : 0 < (μ A).toReal :=
  ENNReal.toReal_pos (ne_of_gt (P.measure_pos s hA)) (measure_ne_top μ A)

/-- In a probability space, the real measures of the pieces at stage `s` sum to `1`. -/
@[simp]
theorem sum_toReal_pieces (P : KShatteringProcess X μ k) (s : ℕ) :
    ∑ A ∈ P.pieces s, (μ A).toReal = 1 := by
  have hsum : μ (⋃ A ∈ P.pieces s, A) = ∑ A ∈ P.pieces s, μ A :=
    measure_biUnion_finset (μ := μ) (P.pairwiseDisjoint s) (fun A hA ↦ P.measurableSet_mem s hA)
  have hU : (⋃ A ∈ P.pieces s, A) = Set.univ := by simpa [sUnion_eq_biUnion] using P.sUnion_pieces s
  rw [← ENNReal.toReal_sum (fun A _ ↦ measure_ne_top μ A), ← hsum, hU, measure_univ,
    ENNReal.toReal_one]

/-- `P.minMeasure N` is strictly positive in a probability space. -/
theorem minMeasure_pos (P : KShatteringProcess X μ k) (N : ℕ) : 0 < P.minMeasure N := by
  obtain ⟨A, hA, hEq⟩ := P.exists_mem_eq_minMeasure N; exact hEq ▸ P.toReal_pos_of_mem _ hA

/-- `P.maxMeasure N` is strictly positive in a probability space. -/
theorem maxMeasure_pos (P : KShatteringProcess X μ k) (N : ℕ) : 0 < P.maxMeasure N :=
  (P.minMeasure_pos N).trans_le (P.minMeasure_le_maxMeasure N)

/-- At an admissible piece count `n`, `1 ≤ n * M_n`. -/
theorem one_le_mul_maxMeasure (P : KShatteringProcess X μ k) {n : ℕ} (hn : IsAdmissibleCount k n) :
    1 ≤ (n : ℝ) * P.maxMeasure n := by
  have hcard : (P.pieces ((n - 1) / (k - 1))).card = n := by
    rw [P.card_pieces, stage_mul_eq_of_admissible hn]
  exact (P.sum_toReal_pieces _).symm.trans_le
    ((Finset.sum_le_sum fun A hA ↦ P.le_maxMeasure_of_mem (N := n) hA).trans_eq (by simp [hcard]))

/-- At an admissible piece count `n`, `n * m_n ≤ 1`. -/
theorem mul_minMeasure_le_one (P : KShatteringProcess X μ k) {n : ℕ} (hn : IsAdmissibleCount k n) :
    (n : ℝ) * P.minMeasure n ≤ 1 := by
  have hcard : (P.pieces ((n - 1) / (k - 1))).card = n := by
    rw [P.card_pieces, stage_mul_eq_of_admissible hn]
  exact (by simp [hcard] : (n : ℝ) * P.minMeasure n =
      ∑ _A ∈ P.pieces ((n - 1) / (k - 1)), P.minMeasure n).trans_le
    ((Finset.sum_le_sum fun A hA ↦ P.minMeasure_le_of_mem hA).trans_eq (P.sum_toReal_pieces _))
private lemma one_le_measureRatio (P : KShatteringProcess X μ k) (N : ℕ) : 1 ≤ P.measureRatio N :=
  (one_le_div (P.minMeasure_pos N)).mpr (P.minMeasure_le_maxMeasure N)
private lemma measureRatio_mul_minMeasure (P : KShatteringProcess X μ k) (N : ℕ) :
    P.measureRatio N * P.minMeasure N = P.maxMeasure N :=
  div_mul_cancel₀ _ (ne_of_gt (P.minMeasure_pos N))
end ProbabilityMeasure
end KShatteringProcess

/-! ### Generalized de Bruijn–Erdős bounds -/

section GeneralizedBounds
private lemma log_div_le_inv_and_inv_le {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    1 / (a + d) ≤ (Real.log (a + d) - Real.log a) / d ∧
      (Real.log (a + d) - Real.log a) / d ≤ 1 / a := by
  have had : 0 < a + d := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos had ha)
  have h2 := Real.log_le_sub_one_of_pos (div_pos ha had)
  rw [Real.log_div (ne_of_gt had) (ne_of_gt ha)] at h1
  rw [Real.log_div (ne_of_gt ha) (ne_of_gt had)] at h2
  have h1' : Real.log (a + d) - Real.log a ≤ d / a := by
    linarith [show (a + d) / a - 1 = d / a by field_simp; ring]
  have h2' : d / (a + d) ≤ Real.log (a + d) - Real.log a := by
    linarith [show a / (a + d) - 1 = -(d / (a + d)) by field_simp; ring]
  exact ⟨(le_div_iff₀ hd).mpr (by linarith [show 1 / (a + d) * d = d / (a + d) by ring]),
    (div_le_iff₀ hd).mpr (by linarith [show 1 / a * d = d / a by ring])⟩
private lemma sum_one_div_succ_sub {k n : ℕ} :
    (∑ j ∈ Finset.range n, (1 : ℝ) / ((n : ℝ) + ((k : ℝ) - 1) * ((j + 1 : ℕ) : ℝ))) -
      (∑ j ∈ Finset.range n, (1 : ℝ) / ((n : ℝ) + ((k : ℝ) - 1) * (j : ℝ))) =
        1 / ((k : ℝ) * (n : ℝ)) - 1 / (n : ℝ) := by
  rw [← Finset.sum_sub_distrib,
    Finset.sum_range_sub (fun j : ℕ ↦ (1 : ℝ) / ((n : ℝ) + ((k : ℝ) - 1) * (j : ℝ))) n]
  simp [show (n : ℝ) + ((k : ℝ) - 1) * (n : ℝ) = (k : ℝ) * (n : ℝ) by ring]

/-- As `n → ∞`, the reciprocal sum `∑_{j=0}^{n-1} 1 / (n + (k - 1) * j)` converges to
`log k / (k - 1)` for every `k ≥ 2`. -/
theorem tendsto_sum_one_div_add_mul {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, (1 : ℝ) / ((n : ℝ) + ((k : ℝ) - 1) * (j : ℝ)))
      atTop (𝓝 (Real.log k / ((k : ℝ) - 1))) := by
  let d : ℝ := (k : ℝ) - 1
  have hkR : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hd : 0 < d := by dsimp [d]; linarith
  let S₁ : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, (1 : ℝ) / ((n : ℝ) + d * (j : ℝ))
  let S₂ : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, (1 : ℝ) / ((n : ℝ) + d * ((j + 1 : ℕ) : ℝ))
  have hbounds : ∀ n : ℕ, 1 ≤ n →
      Real.log k / d ≤ S₁ n ∧ S₁ n ≤ Real.log k / d + 1 / (n : ℝ) := fun n hn ↦ by
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have htel : ∑ j ∈ Finset.range n,
        (Real.log ((n : ℝ) + d * ((j + 1 : ℕ) : ℝ)) - Real.log ((n : ℝ) + d * (j : ℝ))) / d =
          Real.log k / d := by
      rw [← Finset.sum_div, Finset.sum_range_sub (fun j : ℕ ↦ Real.log ((n : ℝ) + d * (j : ℝ))) n]
      simp only [Nat.cast_zero, mul_zero, add_zero, show (n : ℝ) + d * (n : ℝ) = k * n by
        dsimp [d]; ring]
      rw [Real.log_mul (by linarith) (ne_of_gt hnR)]; ring
    have hstep_eq : ∀ j : ℕ, (n : ℝ) + d * (j : ℝ) + d = (n : ℝ) + d * ((j + 1 : ℕ) : ℝ) :=
      fun j ↦ by push_cast; ring
    have hlow : Real.log k / d ≤ S₁ n := htel ▸ Finset.sum_le_sum fun j _ ↦ by
      rw [← hstep_eq j]; exact (log_div_le_inv_and_inv_le (by positivity) hd).2
    have hS₂_le : S₂ n ≤ Real.log k / d := htel ▸ Finset.sum_le_sum fun j _ ↦ by
      rw [← hstep_eq j]; exact (log_div_le_inv_and_inv_le (by positivity) hd).1
    have hdiff : S₂ n - S₁ n = 1 / ((k : ℝ) * (n : ℝ)) - 1 / (n : ℝ) := sum_one_div_succ_sub
    exact ⟨hlow, by linarith [show 0 ≤ 1 / ((k : ℝ) * (n : ℝ)) by positivity]⟩
  have hup := (tendsto_const_nhds (x := Real.log k / d)).add tendsto_one_div_atTop_nhds_zero_nat
  rw [add_zero] at hup; exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (eventually_atTop.mpr ⟨1, fun n hn ↦ (hbounds n hn).1⟩)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ (hbounds n hn).2⟩)

/-- As `n → ∞`, the reciprocal sum `∑_{j=0}^{n-1} 1 / (k * n - (k - 1) * j)` converges to
`log k / (k - 1)` for every `k ≥ 2`. -/
theorem tendsto_sum_one_div_mul_sub_mul {k : ℕ} (hk : 2 ≤ k) : Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) * (n : ℝ) - ((k : ℝ) - 1) * (j : ℝ)))
      atTop (𝓝 (Real.log k / ((k : ℝ) - 1))) := by
  let d : ℝ := (k : ℝ) - 1
  let S₁ : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, (1 : ℝ) / ((n : ℝ) + d * (j : ℝ))
  let S₂ : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) * (n : ℝ) - d * (j : ℝ))
  have hEq : ∀ᶠ n : ℕ in atTop, S₂ n = S₁ n - (1 / (n : ℝ) - (1 / (k : ℝ)) * (1 / (n : ℝ))) := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hreflect : S₂ n = ∑ j ∈ Finset.range n, (1 : ℝ) / ((n : ℝ) + d * ((j + 1 : ℕ) : ℝ)) := by
      dsimp [S₂]; rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < n := Finset.mem_range.mp hj
      congr 1; rw [Nat.cast_sub (by omega : j ≤ n - 1), Nat.cast_sub hn]; push_cast; dsimp [d]; ring
    have hdiff : S₂ n - S₁ n = 1 / ((k : ℝ) * (n : ℝ)) - 1 / (n : ℝ) :=
      hreflect ▸ sum_one_div_succ_sub
    linarith [show 1 / ((k : ℝ) * (n : ℝ)) = (1 / (k : ℝ)) * (1 / (n : ℝ)) by ring]
  refine Tendsto.congr' (hEq.mono fun n hn ↦ hn.symm) ?_
  have h0 : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) - (1 / (k : ℝ)) * (1 / (n : ℝ))) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = 0 - (1 / (k : ℝ)) * 0 by ring]
    exact tendsto_one_div_atTop_nhds_zero_nat.sub
      ((tendsto_const_nhds (x := 1 / (k : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat)
  have hsub := (tendsto_sum_one_div_add_mul hk).sub h0; rwa [sub_zero] at hsub
end GeneralizedBounds

namespace KShatteringProcess

section DeBruijnErdos
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {k : ℕ}
private lemma exists_monotone_equiv_pieces (P : KShatteringProcess X μ k) {s m : ℕ}
    (hm : (P.pieces s).card = m) :
    ∃ e : Fin m ≃ P.pieces s,
      Monotone (fun i : Fin m ↦ (μ (e i).1).toReal) ∧ ∑ i : Fin m, (μ (e i).1).toReal = 1 := by
  classical
  let e₀ : Fin m ≃ P.pieces s := ((P.pieces s).equivFinOfCardEq hm).symm
  let w₀ : Fin m → ℝ := fun i ↦ (μ (e₀ i).1).toReal
  let e : Fin m ≃ P.pieces s := (Tuple.sort w₀).trans e₀
  exact ⟨e, Tuple.monotone_sort w₀, (Fintype.sum_equiv e _ (fun x ↦ (μ x.1).toReal)
    (fun _ ↦ rfl)).trans ((Finset.sum_coe_sort (P.pieces s) (fun A ↦ (μ A).toReal)).trans
    (P.sum_toReal_pieces s))⟩
private lemma one_le_sum_maxMeasure_steps (P : KShatteringProcess X μ k) (hk : 2 ≤ k) {n : ℕ}
    (hn : IsAdmissibleCount k n) :
    1 ≤ ∑ j ∈ Finset.range n, P.maxMeasure (n + (k - 1) * j) := by
  classical
  let s₀ := (n - 1) / (k - 1)
  have hs₀ : 1 + s₀ * (k - 1) = n := stage_mul_eq_of_admissible hn
  have hstep_stage : ∀ m : ℕ, (n + (k - 1) * m - 1) / (k - 1) = s₀ + m := fun m ↦ by
    rw [show n + (k - 1) * m = 1 + (s₀ + m) * (k - 1) by rw [← hs₀]; ring, stage_of_add_mul hk]
  obtain ⟨e, hmono, hsum_ℓ⟩ :=
    P.exists_monotone_equiv_pieces (s := s₀) (m := n) (by rw [P.card_pieces, hs₀])
  let ℓ : Fin n → ℝ := fun i ↦ (μ (e i).1).toReal
  let rev : Fin n ≃ Fin n :=
    { toFun := fun j ↦ ⟨n - 1 - j.1, by omega⟩, invFun := fun j ↦ ⟨n - 1 - j.1, by omega⟩,
      left_inv := fun j ↦ Fin.ext (by dsimp; omega),
      right_inv := fun j ↦ Fin.ext (by dsimp; omega) }
  rw [← Fin.sum_univ_eq_sum_range, ← hsum_ℓ,
    ← Fintype.sum_equiv rev (fun j ↦ ℓ (rev j)) ℓ (fun _ ↦ rfl)]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let Tj : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (e i).1 ∈ P.pieces (s₀ + j.1))
  have hTj_card : n - j.1 ≤ Tj.card := by
    have heq : Tj.card = (P.pieces s₀ ∩ P.pieces (s₀ + j.1)).card :=
      Finset.card_bij (fun i _ ↦ (e i).1)
        (fun i hi ↦ Finset.mem_inter.mpr ⟨(e i).2, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ hEq ↦ e.injective (Subtype.ext hEq)) fun A hA ↦
          ⟨e.symm ⟨A, (Finset.mem_inter.mp hA).1⟩,
            by simp [Tj, (Finset.mem_inter.mp hA).2], by simp⟩
    have hinter := P.card_inter_pieces_add_ge s₀ j.1; rw [P.card_pieces, hs₀] at hinter; omega
  let Uj : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 < (rev j).1)
  have hUj_card : Uj.card ≤ (rev j).1 := (Finset.card_le_card_of_injOn Fin.val
      (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ ↦ Fin.ext)).trans_eq (Finset.card_range _)
  have hnot_sub : ¬ Tj ⊆ Uj := fun hsub ↦ by
    have := Finset.card_le_card hsub; dsimp [rev] at hUj_card; omega
  obtain ⟨i, hiT, hiU⟩ := Finset.not_subset.mp hnot_sub
  exact (hmono (by simpa [Uj] using hiU)).trans
    (P.le_maxMeasure_of_mem (hstep_stage j.1 ▸ (Finset.mem_filter.mp hiT).2))

/-- Finite generalized de Bruijn–Erdős upper-piece inequality: for every admissible `n`,
`(∑_{j=0}^{n-1} 1 / (n + (k - 1) * j))⁻¹ ≤ Λ_{k n - (k - 1)}`. -/
theorem inv_sum_le_scaledSup (P : KShatteringProcess X μ k) (hk : 2 ≤ k) {n : ℕ}
    (hn : IsAdmissibleCount k n) :
    (∑ j ∈ Finset.range n, (1 : ℝ) / ((n : ℝ) + ((k : ℝ) - 1) * (j : ℝ)))⁻¹ ≤
      P.scaledSup (k * n - (k - 1)) := by
  have hn1 : 1 ≤ n := hn.1
  let S := ∑ j ∈ Finset.range n, (1 : ℝ) / ((n : ℝ) + ((k : ℝ) - 1) * (j : ℝ))
  have hS_pos : 0 < S := Finset.sum_pos (fun j _ ↦ by
      have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith [Nat.ofNat_le_cast (α := ℝ).mpr hk]
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      exact one_div_pos.mpr (by linarith [mul_nonneg hk1 (Nat.cast_nonneg j)]))
    (Finset.nonempty_range_iff.mpr (by omega))
  have hone_le : 1 ≤ P.scaledSup (k * n - (k - 1)) * S := by
    refine (P.one_le_sum_maxMeasure_steps hk hn).trans ((Finset.sum_le_sum fun j hj ↦ ?_).trans_eq
      (Finset.mul_sum _ _ _).symm)
    have hjlt : j < n := Finset.mem_range.mp hj
    let ij := n + (k - 1) * j
    have hij_adm : IsAdmissibleCount k ij := by
      obtain ⟨s₀, rfl⟩ := isAdmissibleCount_iff_exists.mp hn
      exact isAdmissibleCount_iff_exists.mpr ⟨s₀ + j, by ring⟩
    have hij_win : ij ∈ admissibleWindow k (k * n - (k - 1)) := by
      refine mem_admissibleWindow_iff.mpr ⟨?_, ?_, hij_adm⟩
      · have hkn_pos := sub_one_le_mul (k := k) hn1
        have hk_le : k * n ≤ k * ij := Nat.mul_le_mul_left k (Nat.le_add_right _ _); omega
      · exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _).trans_eq
          (add_pred_mul_eq_mul_sub hk hn1)
    have hle := P.le_scaledSup_of_mem hij_win
    have hij_pos : (0 : ℝ) < ij := Nat.cast_pos.mpr (by omega)
    have hij_cast : (ij : ℝ) = (n : ℝ) + ((k : ℝ) - 1) * (j : ℝ) := by
      dsimp [ij]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)]; simp
    rw [← hij_cast, mul_one_div]; exact (le_div_iff₀ hij_pos).mpr (by linarith)
  exact (inv_le_iff_one_le_mul₀' hS_pos).mpr (by simpa [mul_comm] using hone_le)
private lemma sum_minMeasure_steps_le_one_div (P : KShatteringProcess X μ k) (hk : 2 ≤ k) {n : ℕ}
    (hn : IsAdmissibleCount k n) :
    ∑ j ∈ Finset.range n, P.minMeasure (k * n - (k - 1) * j) ≤ 1 / (k : ℝ) := by
  classical
  obtain ⟨s₀, hs₀⟩ := isAdmissibleCount_iff_exists.mp hn
  let stop := 1 + k * s₀
  have hstop_pieces : 1 + stop * (k - 1) = k * n := by
    dsimp [stop]; rw [hs₀]; exact one_add_stop_mul_eq hk
  have hstep_stage : ∀ m : ℕ, m ≤ stop →
      (k * n - (k - 1) * m - 1) / (k - 1) = stop - m := fun m hm ↦ by
    rw [show k * n - (k - 1) * m = 1 + (stop - m) * (k - 1) by
      dsimp [stop]; rw [hs₀]; exact mul_sub_mul_eq_stage hk hm, stage_of_add_mul hk]
  obtain ⟨e, hmono, hsum_ℓ⟩ :=
    P.exists_monotone_equiv_pieces (s := stop) (m := k * n) (by rw [P.card_pieces, hstop_pieces])
  let ℓ : Fin (k * n) → ℝ := fun i ↦ (μ (e i).1).toReal
  have hterm : ∀ j : Fin n,
      P.minMeasure (k * n - (k - 1) * j.1) ≤ ℓ ⟨k * j.1, by nlinarith [j.2]⟩ := fun j ↦ by
    have hj_le_stop : j.1 ≤ stop := by
      have : j.1 ≤ s₀ * (k - 1) := by have := j.2; omega
      have : s₀ * (k - 1) ≤ k * s₀ := Nat.mul_comm s₀ (k - 1) ▸ pred_mul_le_mul le_rfl; omega
    let Ij : Finset (Fin (k * n)) := Finset.univ.filter (fun i : Fin (k * n) ↦ i.1 ≤ k * j.1)
    have hIj_card : Ij.card = k * j.1 + 1 := (Finset.card_bij (fun i _ ↦ i.1)
        (fun i hi ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega))
        (fun _ _ _ _ ↦ Fin.ext) fun m hm ↦ ⟨⟨m, by have := Finset.mem_range.mp hm; nlinarith [j.2]⟩,
          by simp [Ij, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)], rfl⟩).trans
        (Finset.card_range _)
    let Dj := P.pieces stop \ P.pieces (stop - j.1)
    have hDj_card : Dj.card ≤ k * j.1 := by
      simpa [Dj, Nat.sub_add_cancel hj_le_stop] using P.card_sdiff_pieces_add_le (stop - j.1) j.1
    have hexists : ∃ i ∈ Ij, (e i).1 ∈ P.pieces (stop - j.1) := by
      by_contra! hnone
      have := Finset.card_le_card_of_injOn (fun i : Fin (k * n) ↦ (e i).1) (t := Dj)
        (fun i hi ↦ Finset.mem_sdiff.mpr ⟨(e i).2, hnone i hi⟩)
        (fun _ _ _ _ hEq ↦ e.injective (Subtype.ext hEq))
      omega
    obtain ⟨i, hiI, hi_mem⟩ := hexists
    exact (P.minMeasure_le_of_mem (hstep_stage j.1 hj_le_stop ▸ hi_mem)).trans
      (hmono (Finset.mem_filter.mp hiI).2)
  let prodEquiv : Fin n × Fin k ≃ Fin (k * n) :=
    { toFun := fun p ↦ ⟨k * p.1.1 + p.2.1, by nlinarith [p.1.2, p.2.2]⟩
      invFun := fun i ↦ (⟨i.1 / k, Nat.div_lt_of_lt_mul i.2⟩, ⟨i.1 % k, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun p ↦ by
        ext <;> dsimp
        · rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt p.2.2, zero_add]
        · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.2]
      right_inv := fun i ↦ Fin.ext (Nat.div_add_mod i.1 k) }
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [← Fin.sum_univ_eq_sum_range, le_div_iff₀' hkR, Finset.mul_sum]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
    ((Fintype.sum_prod_type (fun p : Fin n × Fin k ↦ ℓ (prodEquiv p))).symm.trans
      ((Fintype.sum_equiv prodEquiv _ ℓ (fun _ ↦ rfl)).trans hsum_ℓ)).le
  exact (mul_le_mul_of_nonneg_left (hterm j) hkR.le).trans
    ((by simp : (k : ℝ) * ℓ ⟨k * j.1, by nlinarith [j.2]⟩ =
      ∑ _r : Fin k, ℓ ⟨k * j.1, by nlinarith [j.2]⟩).trans_le
      (Finset.sum_le_sum fun r _ ↦ hmono (Nat.le_add_right _ _)))

/-- Finite generalized de Bruijn–Erdős lower-piece inequality: for every admissible `n`,
`λ_{k n} ≤ (1 / k) * (∑_{j=0}^{n-1} 1 / (k * n - (k - 1) * j))⁻¹`. -/
theorem scaledInf_le_one_div_mul_inv_sum (P : KShatteringProcess X μ k) (hk : 2 ≤ k) {n : ℕ}
    (hn : IsAdmissibleCount k n) :
    P.scaledInf (k * n) ≤ (1 / (k : ℝ)) *
        (∑ j ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) * (n : ℝ) - ((k : ℝ) - 1) * (j : ℝ)))⁻¹ := by
  have hn1 : 1 ≤ n := hn.1
  let S := ∑ j ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) * (n : ℝ) - ((k : ℝ) - 1) * (j : ℝ))
  have hS_pos : 0 < S := Finset.sum_pos (fun j hj ↦ one_div_pos.mpr (by
      have hjlt := Finset.mem_range.mp hj
      have hcast : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at hcast
      nlinarith [Nat.ofNat_le_cast (α := ℝ).mpr hk, (Nat.one_le_cast (α := ℝ)).mpr hn1]))
    (Finset.nonempty_range_iff.mpr (by omega))
  have hmul_le : P.scaledInf (k * n) * S ≤ 1 / (k : ℝ) := by
    refine (Finset.mul_sum _ _ _).trans_le ((Finset.sum_le_sum fun j hj ↦ ?_).trans
      (P.sum_minMeasure_steps_le_one_div hk hn))
    have hjlt : j < n := Finset.mem_range.mp hj
    let ij := k * n - (k - 1) * j
    have hij_ge : n + (k - 1) ≤ ij := by
      dsimp [ij]
      have hmul : (k - 1) * j ≤ (k - 1) * (n - 1) := Nat.mul_le_mul_left _ (by omega)
      have hEq := add_pred_mul_eq_mul_sub hk hn1
      have hkn := sub_one_le_mul (k := k) hn1; omega
    have hij_adm : IsAdmissibleCount k ij := by
      obtain ⟨s₀, hs₀⟩ := isAdmissibleCount_iff_exists.mp hn
      have hj_le : j ≤ 1 + k * s₀ := by
        have : j ≤ s₀ * (k - 1) := by omega
        have : s₀ * (k - 1) ≤ k * s₀ := Nat.mul_comm s₀ (k - 1) ▸ pred_mul_le_mul le_rfl; omega
      refine isAdmissibleCount_iff_exists.mpr ⟨1 + k * s₀ - j, ?_⟩
      dsimp [ij]; rw [hs₀]; exact mul_sub_mul_eq_stage hk hj_le
    have hij_win : ij ∈ admissibleWindow k (k * n) := mem_admissibleWindow_iff.mpr
        ⟨(Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self n) (by omega)).trans_le
          (Nat.mul_le_mul_left k (by omega)), Nat.sub_le _ _, hij_adm⟩
    have hle := P.scaledInf_le_of_mem hij_win
    have hij_pos : (0 : ℝ) < ij := Nat.cast_pos.mpr (by omega)
    have hij_cast : (ij : ℝ) = (k : ℝ) * (n : ℝ) - ((k : ℝ) - 1) * (j : ℝ) := by
      dsimp [ij]
      rw [Nat.cast_sub (pred_mul_le_mul hjlt.le), Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ k)]; simp
    rw [← hij_cast, mul_one_div]; exact (div_le_iff₀ hij_pos).mpr (by linarith)
  exact (by rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hS_pos), mul_one] :
    P.scaledInf (k * n) = (P.scaledInf (k * n) * S) * S⁻¹).trans_le
    (mul_le_mul_of_nonneg_right hmul_le (inv_nonneg.mpr hS_pos.le))
private lemma ennreal_le_limsup_of_forall_lt {u : ℕ → ℝ} {L : ℝ}
    (hfreq : ∀ c : ℝ, c < L → ∃ᶠ s in atTop, c < u s) :
    ENNReal.ofReal L ≤ limsup (fun s : ℕ ↦ ENNReal.ofReal (u s)) atTop := by
  rcases le_or_gt L 0 with hL | hL
  · simp [ENNReal.ofReal_eq_zero.mpr hL]
  · refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
    have hx_top : x ≠ ⊤ := ne_top_of_lt hx
    have hxL : x.toReal < L := by
      simpa [ENNReal.toReal_ofReal hL.le] using
        (ENNReal.toReal_lt_toReal hx_top ENNReal.ofReal_ne_top).mpr hx
    refine le_limsup_of_frequently_le' ((hfreq x.toReal hxL).mono fun _ hs ↦ ?_)
    rw [← ENNReal.ofReal_toReal hx_top]; exact ENNReal.ofReal_le_ofReal hs.le

/-- Along the admissible sequence `N_s = 1 + s * (k - 1)`, `N_s * M_{N_s}` exceeds every constant
`c < (k - 1) / log k` infinitely often. -/
theorem frequently_admissible_mul_maxMeasure_gt (P : KShatteringProcess X μ k) (hk : 2 ≤ k)
    {c : ℝ} (hc : c < ((k - 1 : ℕ) : ℝ) / Real.log k) :
    ∃ᶠ s : ℕ in atTop, c < ((1 + s * (k - 1) : ℕ) : ℝ) * P.maxMeasure (1 + s * (k - 1)) := by
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
  have hlog : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk)
  have hd : 0 < (k : ℝ) - 1 := by linarith [Nat.ofNat_le_cast (α := ℝ).mpr hk]
  have hlim_inv : Tendsto
      (fun n : ℕ ↦ (∑ j ∈ Finset.range n, (1 : ℝ) / ((n : ℝ) + ((k : ℝ) - 1) * (j : ℝ)))⁻¹)
      atTop (𝓝 (((k - 1 : ℕ) : ℝ) / Real.log k)) := by
    have h := (tendsto_sum_one_div_add_mul hk).inv₀ (div_ne_zero (ne_of_gt hlog) (ne_of_gt hd))
    rwa [show (Real.log k / ((k : ℝ) - 1))⁻¹ = ((k - 1 : ℕ) : ℝ) / Real.log k by rw [inv_div, hk1]]
      at h
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp hlim_inv).1 c hc)
  refine frequently_atTop.mpr fun S ↦ ?_
  let m := max N₀ (1 + S * (k - 1))
  let n := 1 + m * (k - 1)
  have hn_adm : IsAdmissibleCount k n := isAdmissibleCount_add_mul k m
  have hm_le : m ≤ m * (k - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hc_lt : c < P.scaledSup (k * n - (k - 1)) :=
    (hN₀ n (by omega)).trans_le (P.inv_sum_le_scaledSup hk hn_adm)
  obtain ⟨i, hi_win, hi_eq⟩ :=
    P.exists_mem_admissibleWindow_eq_scaledSup hk (isAdmissibleCount_mul_sub hk hn_adm).1
  obtain ⟨hi_gt, -, hi_adm⟩ := mem_admissibleWindow_iff.mp hi_win
  obtain ⟨s, rfl⟩ := isAdmissibleCount_iff_exists.mp hi_adm
  have hn_le_i : n ≤ 1 + s * (k - 1) := by
    by_contra! hlt
    have hk_le : k * (1 + s * (k - 1)) + k ≤ k * n := by
      simpa [Nat.mul_add] using Nat.mul_le_mul_left k hlt
    have := sub_one_le_mul (k := k) hn_adm.1; omega
  have hmS : 1 + S * (k - 1) ≤ m := le_max_right _ _
  exact ⟨s, Nat.le_of_mul_le_mul_right (show S * (k - 1) ≤ s * (k - 1) by omega) (by omega),
    hi_eq.symm ▸ hc_lt⟩

/-- Generalized de Bruijn–Erdős asymptotic upper-piece bound:
`(k - 1) / log k ≤ limsup_{s → ∞} N_s * M_{N_s}` along `N_s = 1 + s * (k - 1)`. -/
theorem limsup_admissible_mul_maxMeasure_ge (P : KShatteringProcess X μ k) (hk : 2 ≤ k) :
    ENNReal.ofReal (((k - 1 : ℕ) : ℝ) / Real.log k) ≤ limsup
        (fun s : ℕ ↦ ENNReal.ofReal (((1 + s * (k - 1) : ℕ) : ℝ) * P.maxMeasure (1 + s * (k - 1))))
        atTop :=
  ennreal_le_limsup_of_forall_lt fun _ hc ↦ P.frequently_admissible_mul_maxMeasure_gt hk hc

/-- Along the admissible sequence `N_s = 1 + s * (k - 1)`, `N_s * m_{N_s}` is strictly below every
constant `c > (k - 1) / (k * log k)` infinitely often. -/
theorem frequently_admissible_mul_minMeasure_lt (P : KShatteringProcess X μ k) (hk : 2 ≤ k)
    {c : ℝ} (hc : ((k - 1 : ℕ) : ℝ) / ((k : ℝ) * Real.log k) < c) :
    ∃ᶠ s : ℕ in atTop, ((1 + s * (k - 1) : ℕ) : ℝ) * P.minMeasure (1 + s * (k - 1)) < c := by
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
  have hlog : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk)
  have hd : 0 < (k : ℝ) - 1 := by linarith [Nat.ofNat_le_cast (α := ℝ).mpr hk]
  have hlim : Tendsto
      (fun n : ℕ ↦ (1 / (k : ℝ)) *
          (∑ j ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) * (n : ℝ) - ((k : ℝ) - 1) * (j : ℝ)))⁻¹)
      atTop (𝓝 (((k - 1 : ℕ) : ℝ) / ((k : ℝ) * Real.log k))) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ) / k)).mul
      ((tendsto_sum_one_div_mul_sub_mul hk).inv₀ (div_ne_zero (ne_of_gt hlog) (ne_of_gt hd)))
    rwa [show ((1 : ℝ) / k) * (Real.log k / ((k : ℝ) - 1))⁻¹ =
      ((k - 1 : ℕ) : ℝ) / ((k : ℝ) * Real.log k) by rw [hk1]; field_simp] at h
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 c hc)
  refine frequently_atTop.mpr fun S ↦ ?_
  let m := max N₀ (1 + S * (k - 1))
  let n := 1 + m * (k - 1)
  have hn_adm : IsAdmissibleCount k n := isAdmissibleCount_add_mul k m
  have hm_le : m ≤ m * (k - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hlt_c : P.scaledInf (k * n) < c :=
    (P.scaledInf_le_one_div_mul_inv_sum hk hn_adm).trans_lt (hN₀ n (by omega))
  obtain ⟨i, hi_win, hi_eq⟩ :=
    P.exists_mem_admissibleWindow_eq_scaledInf hk (isAdmissibleCount_mul hk hn_adm).1
  obtain ⟨hi_gt, -, hi_adm⟩ := mem_admissibleWindow_iff.mp hi_win
  obtain ⟨s, rfl⟩ := isAdmissibleCount_iff_exists.mp hi_adm
  have hn_lt_i : n < 1 + s * (k - 1) := Nat.lt_of_mul_lt_mul_left hi_gt
  have hmS : 1 + S * (k - 1) ≤ m := le_max_right _ _
  exact ⟨s, Nat.le_of_mul_le_mul_right (show S * (k - 1) ≤ s * (k - 1) by omega) (by omega),
    hi_eq.symm ▸ hlt_c⟩

/-- The sequence `s ↦ N_s * m_{N_s}` (`N_s = 1 + s * (k - 1)`) takes values in `[0, 1]`, hence is
bounded both below and above along `atTop`. -/
theorem admissible_mul_minMeasure_mem_Icc (P : KShatteringProcess X μ k) (s : ℕ) :
    ((1 + s * (k - 1) : ℕ) : ℝ) * P.minMeasure (1 + s * (k - 1)) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Nat.cast_nonneg _) (P.minMeasure_pos _).le,
    P.mul_minMeasure_le_one (isAdmissibleCount_add_mul k s)⟩

/-- Generalized de Bruijn–Erdős asymptotic lower-piece bound in `ℝ`:
`liminf_{s → ∞} N_s * m_{N_s} ≤ (k - 1) / (k * log k)` along `N_s = 1 + s * (k - 1)`. -/
theorem liminf_admissible_mul_minMeasure_le (P : KShatteringProcess X μ k) (hk : 2 ≤ k) :
    liminf (fun s : ℕ ↦ ((1 + s * (k - 1) : ℕ) : ℝ) * P.minMeasure (1 + s * (k - 1))) atTop ≤
      ((k - 1 : ℕ) : ℝ) / ((k : ℝ) * Real.log k) := by
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop
      (fun s : ℕ ↦ ((1 + s * (k - 1) : ℕ) : ℝ) * P.minMeasure (1 + s * (k - 1))) :=
    ⟨0, eventually_atTop.mpr ⟨0, fun s _ ↦ (P.admissible_mul_minMeasure_mem_Icc s).1⟩⟩
  exact le_of_forall_gt_imp_ge_of_dense fun _ hc ↦ liminf_le_of_frequently_le
      ((P.frequently_admissible_mul_minMeasure_lt hk hc).mono fun _ hs ↦ hs.le) hbdd_below

/-- Generalized de Bruijn–Erdős asymptotic lower-piece bound in `ENNReal`:
`liminf_{s → ∞} ofReal (N_s * m_{N_s}) ≤ ofReal ((k - 1) / (k * log k))`. -/
theorem liminf_ennreal_admissible_mul_minMeasure_le (P : KShatteringProcess X μ k) (hk : 2 ≤ k) :
    liminf
      (fun s : ℕ ↦ ENNReal.ofReal (((1 + s * (k - 1) : ℕ) : ℝ) * P.minMeasure (1 + s * (k - 1))))
      atTop ≤ ENNReal.ofReal (((k - 1 : ℕ) : ℝ) / ((k : ℝ) * Real.log k)) := by
  refine le_of_forall_gt_imp_ge_of_dense fun x hx ↦ ?_
  rcases eq_or_ne x ⊤ with rfl | hx_top
  · exact le_top
  · have hpos : 0 ≤ ((k - 1 : ℕ) : ℝ) / ((k : ℝ) * Real.log k) := by
      have hlog : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk); positivity
    have hx_gt : ((k - 1 : ℕ) : ℝ) / ((k : ℝ) * Real.log k) < x.toReal := by
      simpa [ENNReal.toReal_ofReal hpos] using
        (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hx_top).mpr hx
    refine liminf_le_of_frequently_le'
      ((P.frequently_admissible_mul_minMeasure_lt hk hx_gt).mono fun _ hs ↦ ?_)
    rw [← ENNReal.ofReal_toReal hx_top]; exact ENNReal.ofReal_le_ofReal hs.le
end DeBruijnErdos

/-! ### Generalized ratio lower bound -/

section RatioBound
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {k : ℕ}
private lemma one_add_quadratic_le_pow {δ : ℝ} (hδ : 0 ≤ δ) (j : ℕ) :
    1 + (j : ℝ) * δ + (j : ℝ) * ((j : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + δ)
    have hnonneg : 0 ≤ (j : ℝ) * ((j : ℝ) - 1) / 2 * δ ^ 3 := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      · have : (0 : ℝ) ≤ (j : ℝ) - 1 := by linarith [(Nat.one_le_cast (α := ℝ)).mpr hj]
        positivity
    have hstep : 1 + ((j + 1 : ℕ) : ℝ) * δ +
        ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) - 1) / 2 * δ ^ 2 ≤
        (1 + (j : ℝ) * δ + (j : ℝ) * ((j : ℝ) - 1) / 2 * δ ^ 2) * (1 + δ) := by
      push_cast; linarith
    exact hstep.trans (by simpa [pow_succ] using hmul)

/-- Single-step ratio relation: splitting one piece into `k` subpieces implies
`k * m_{n + (k - 1)} ≤ M_n` for every admissible count `n`. -/
theorem mul_minMeasure_step_le_maxMeasure (P : KShatteringProcess X μ k) (hk : 2 ≤ k) {n : ℕ}
    (hn : IsAdmissibleCount k n) :
    (k : ℝ) * P.minMeasure (n + (k - 1)) ≤ P.maxMeasure n := by
  obtain ⟨s, rfl⟩ := isAdmissibleCount_iff_exists.mp hn
  have hs0 : (1 + s * (k - 1) - 1) / (k - 1) = s := stage_of_add_mul hk s
  have hs1 : (1 + s * (k - 1) + (k - 1) - 1) / (k - 1) = s + 1 := by
    rw [show 1 + s * (k - 1) + (k - 1) = 1 + (s + 1) * (k - 1) by ring, stage_of_add_mul hk]
  obtain ⟨A, hA, C, hcard, hU, hstep⟩ := P.step_spec s
  have hC_sub : (C : Set (Set X)) ⊆ (P.pieces (s + 1) : Set (Set X)) :=
    fun B hB ↦ hstep ▸ Finset.mem_union_right _ hB
  have hμ : μ A = ∑ B ∈ C, μ B := by
    rw [← (by simpa [sUnion_eq_biUnion] using hU : (⋃ B ∈ C, B) = A)]
    exact measure_biUnion_finset ((P.pairwiseDisjoint (s + 1)).subset hC_sub)
      (fun B hB ↦ P.measurableSet_mem (s + 1) (hC_sub hB))
  have hA_sum : (μ A).toReal = ∑ B ∈ C, (μ B).toReal := by
    rw [hμ, ENNReal.toReal_sum (fun B _ ↦ measure_ne_top μ B)]
  exact (by simp [hcard] : (k : ℝ) * P.minMeasure (1 + s * (k - 1) + (k - 1)) =
      ∑ _B ∈ C, P.minMeasure (1 + s * (k - 1) + (k - 1))).trans_le
    ((Finset.sum_le_sum fun B hB ↦ P.minMeasure_le_of_mem (hs1.symm ▸ hC_sub hB)).trans
      (hA_sum.symm.trans_le (P.le_maxMeasure_of_mem (hs0.symm ▸ hA))))

/-- For every `c < k` and every threshold `N`, there exists an admissible piece count `n ≥ N`
such that `c < ρ_n`. -/
theorem exists_admissible_measureRatio_gt (P : KShatteringProcess X μ k) (hk : 2 ≤ k) {c : ℝ}
    (hc : c < (k : ℝ)) (N : ℕ) :
    ∃ n ≥ N, IsAdmissibleCount k n ∧ c < P.measureRatio n := by
  let N₀ := 1 + N * (k - 1)
  have hN₀_ge : N ≤ N₀ := by have := Nat.le_mul_of_pos_right N (show 0 < k - 1 by omega); omega
  have hN₀_adm : IsAdmissibleCount k N₀ := isAdmissibleCount_add_mul k N
  rcases lt_or_ge c 1 with hc1 | hc1
  · exact ⟨N₀, hN₀_ge, hN₀_adm, hc1.trans_le (P.one_le_measureRatio N₀)⟩
  · by_contra! hle
    have hc_pos : 0 < c := by linarith
    let nj : ℕ → ℕ := fun j ↦ N₀ + j * (k - 1)
    have hnj_adm : ∀ j : ℕ, IsAdmissibleCount k (nj j) := fun j ↦
      isAdmissibleCount_iff_exists.mpr ⟨N + j, by dsimp [nj, N₀]; ring⟩
    have hnj_ge : ∀ j : ℕ, N ≤ nj j := fun j ↦ hN₀_ge.trans (Nat.le_add_right _ _)
    have hrat : ∀ j : ℕ, P.maxMeasure (nj j) ≤ c * P.minMeasure (nj j) := fun j ↦ by
      rw [← P.measureRatio_mul_minMeasure (nj j)]
      exact mul_le_mul_of_nonneg_right (hle (nj j) (hnj_ge j) (hnj_adm j)) (P.minMeasure_pos _).le
    have hpow_min : ∀ j : ℕ, ((k : ℝ) / c) ^ j * P.minMeasure (nj j) ≤ P.minMeasure N₀ := by
      intro j; induction j with
      | zero => simp [nj]
      | succ j ih =>
        have hrec : ((k : ℝ) / c) * P.minMeasure (nj (j + 1)) ≤ P.minMeasure (nj j) := by
          rw [show nj (j + 1) = nj j + (k - 1) by dsimp [nj]; ring,
            div_mul_eq_mul_div, div_le_iff₀' hc_pos]
          exact (P.mul_minMeasure_step_le_maxMeasure hk (hnj_adm j)).trans (hrat j)
        exact (by ring_nf : ((k : ℝ) / c) ^ (j + 1) * P.minMeasure (nj (j + 1)) =
          ((k : ℝ) / c) ^ j * (((k : ℝ) / c) * P.minMeasure (nj (j + 1)))).trans_le
          ((mul_le_mul_of_nonneg_left hrec (by positivity)).trans ih)
    have hmN₀_le : P.minMeasure N₀ ≤ 1 := by
      nlinarith [P.mul_minMeasure_le_one hN₀_adm, (Nat.one_le_cast (α := ℝ)).mpr hN₀_adm.1,
        P.minMeasure_pos N₀]
    have hbound : ∀ j : ℕ, ((k : ℝ) / c) ^ j ≤ c * (nj j : ℝ) := fun j ↦ by
      have h1 : 1 ≤ c * (nj j : ℝ) * P.minMeasure (nj j) := by
        nlinarith [P.one_le_mul_maxMeasure (hnj_adm j), hrat j, Nat.cast_nonneg (α := ℝ) (nj j)]
      exact (le_mul_of_one_le_right (by positivity) h1).trans
        ((by ring : ((k : ℝ) / c) ^ j * (c * (nj j : ℝ) * P.minMeasure (nj j)) =
          c * (nj j : ℝ) * (((k : ℝ) / c) ^ j * P.minMeasure (nj j))).trans_le
          ((mul_le_mul_of_nonneg_left ((hpow_min j).trans hmN₀_le) (by positivity)).trans_eq
            (mul_one _)))
    let δ : ℝ := (k : ℝ) / c - 1
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith [(one_lt_div hc_pos).mpr hc]
    obtain ⟨J, hJ⟩ := exists_nat_gt (2 + (4 * c * ((N₀ : ℝ) + (k : ℝ))) / δ ^ 2)
    have hJ2 : (2 : ℝ) < J := by
      linarith [show 0 ≤ (4 * c * ((N₀ : ℝ) + (k : ℝ))) / δ ^ 2 by positivity]
    have hquad := one_add_quadratic_le_pow hδ_pos.le J
    have hpow_eq : (1 + δ) ^ J = ((k : ℝ) / c) ^ J := by dsimp [δ]; ring_nf
    have hnj_le : (nj J : ℝ) ≤ (J : ℝ) * ((N₀ : ℝ) + (k : ℝ)) := by
      rw [show (nj J : ℝ) = (N₀ : ℝ) + (J : ℝ) * ((k - 1 : ℕ) : ℝ) by dsimp [nj]; push_cast; rfl]
      nlinarith [show ((k - 1 : ℕ) : ℝ) ≤ k from Nat.cast_le.mpr (Nat.sub_le _ _),
        Nat.cast_nonneg (α := ℝ) N₀]
    have hmul_J : 4 * c * ((N₀ : ℝ) + (k : ℝ)) < (J : ℝ) * δ ^ 2 :=
      (div_lt_iff₀ (sq_pos_of_pos hδ_pos)).mp (by linarith)
    have hsq_le : (J : ℝ) ^ 2 / 4 * δ ^ 2 ≤ (J : ℝ) * ((J : ℝ) - 1) / 2 * δ ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg δ)
    have hstep1 : c * ((J : ℝ) * ((N₀ : ℝ) + (k : ℝ))) < (J : ℝ) ^ 2 / 4 * δ ^ 2 := by nlinarith
    have hstep2 := mul_le_mul_of_nonneg_left hnj_le hc_pos.le
    exact not_le_of_gt (by rw [← hpow_eq]; nlinarith [hδ_pos]) (hbound J)

/-- Generalized ratio asymptotic bound:
`k ≤ limsup_{s → ∞} ofReal (ρ_{1 + s * (k - 1)})` for every `k ≥ 2`. -/
theorem limsup_admissible_measureRatio_ge (P : KShatteringProcess X μ k) (hk : 2 ≤ k) :
    (k : ENNReal) ≤
      limsup (fun s : ℕ ↦ ENNReal.ofReal (P.measureRatio (1 + s * (k - 1)))) atTop := by
  rw [← ENNReal.ofReal_natCast k]
  refine ennreal_le_limsup_of_forall_lt fun c hc ↦ frequently_atTop.mpr fun S ↦ ?_
  obtain ⟨n, hn_ge, hn_adm, hc_lt⟩ := P.exists_admissible_measureRatio_gt hk hc (1 + S * (k - 1))
  obtain ⟨s, rfl⟩ := isAdmissibleCount_iff_exists.mp hn_adm
  exact ⟨s, Nat.le_of_mul_le_mul_right (show S * (k - 1) ≤ s * (k - 1) by omega) (by omega), hc_lt⟩
end RatioBound
end KShatteringProcess

/-! ### Generalized BET construction on `unitInterval` and optimality -/

section GeneralizedBET
private noncomputable def betLength (k a : ℕ) : ℝ :=
  Real.logb k (((a + (k - 1) : ℕ) : ℝ) / (a : ℝ))
private lemma betLength_pos {k a : ℕ} (hk : 2 ≤ k) (ha : 1 ≤ a) : 0 < betLength k a := by
  unfold betLength Real.logb
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega); exact div_pos
    (Real.log_pos ((one_lt_div haR).mpr (by exact_mod_cast (by omega : a < a + (k - 1)))))
    (Real.log_pos (by exact_mod_cast hk))
private lemma betLength_one {k : ℕ} (hk : 2 ≤ k) : betLength k 1 = 1 := by
  unfold betLength
  have h1 : ((1 + (k - 1) : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = (k : ℝ) := by
    simp [show 1 + (k - 1) = k by omega]
  rw [h1]; exact Real.logb_self_eq_one (by exact_mod_cast hk)
private lemma betLength_strictAnti {k a b : ℕ} (hk : 2 ≤ k) (ha : 1 ≤ a) (hab : a < b) :
    betLength k b < betLength k a := by
  unfold betLength Real.logb
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hdR : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfrac_lt : ((b + (k - 1) : ℕ) : ℝ) / (b : ℝ) < ((a + (k - 1) : ℕ) : ℝ) / (a : ℝ) := by
    rw [Nat.cast_add, add_div, div_self (ne_of_gt hbR),
      Nat.cast_add, add_div, div_self (ne_of_gt haR)]
    linarith [div_lt_div_of_pos_left hdR haR (Nat.cast_lt.mpr hab)]
  exact div_lt_div_of_pos_right
    (Real.log_lt_log (div_pos (Nat.cast_pos.mpr (by omega)) hbR) hfrac_lt)
    (Real.log_pos (by exact_mod_cast hk))
private lemma sum_betLength_split {k a : ℕ} (hk : 2 ≤ k) (ha : 1 ≤ a) :
    ∑ j ∈ Finset.range k, betLength k (k * a + j * (k - 1)) = betLength k a := by
  have hpos_mul : 1 ≤ k * a := by simpa using Nat.mul_le_mul (show 1 ≤ k by omega) ha
  have hterm : ∀ j : ℕ, betLength k (k * a + j * (k - 1)) =
      Real.logb k ((k * a + (j + 1) * (k - 1) : ℕ) : ℝ) -
        Real.logb k ((k * a + j * (k - 1) : ℕ) : ℝ) := fun j ↦ by
    unfold betLength
    rw [show k * a + j * (k - 1) + (k - 1) = k * a + (j + 1) * (k - 1) by ring,
      Real.logb_div (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
  simp_rw [hterm]
  rw [Finset.sum_range_sub (fun j ↦ Real.logb k ((k * a + j * (k - 1) : ℕ) : ℝ)) k,
    show k * a + k * (k - 1) = k * (a + (k - 1)) by ring, Nat.zero_mul, Nat.add_zero,
    ← Real.logb_div (Nat.cast_ne_zero.mpr (by nlinarith)) (Nat.cast_ne_zero.mpr (by omega))]
  unfold betLength; congr 1; push_cast
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (by omega))
private def clamp01 (t : ℝ) : unitInterval :=
  ⟨max 0 (min t 1), ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩⟩
private lemma coe_clamp01 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (clamp01 t : ℝ) = t := by
  simp [clamp01, min_eq_left h1, max_eq_right h0]
private noncomputable def betSet (a b : ℝ) : Set unitInterval :=
  if b = 1 then Set.Icc (clamp01 a) 1 else Set.Ico (clamp01 a) (clamp01 b)
private lemma measurableSet_betSet (a b : ℝ) : MeasurableSet (betSet a b) := by
  unfold betSet; split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ico]
private lemma volume_betSet {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (volume : Measure unitInterval) (betSet a b) = ENNReal.ofReal (b - a) := by
  unfold betSet; split_ifs with hb1
  · subst hb1; simp [coe_clamp01 ha hab.le]
  · simp [coe_clamp01 ha (hab.le.trans hb), coe_clamp01 (ha.trans hab.le) hb]
private lemma toReal_volume_betSet {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ((volume : Measure unitInterval) (betSet a b)).toReal = b - a := by
  rw [volume_betSet ha hab hb, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
private lemma mem_betSet_iff {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {x : unitInterval} :
    x ∈ betSet a b ↔ a ≤ (x : ℝ) ∧ ((x : ℝ) < b ∨ b = 1) := by
  unfold betSet; split_ifs with hb1
  · subst hb1
    change (clamp01 a : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1 ↔ a ≤ (x : ℝ) ∧ ((x : ℝ) < 1 ∨ 1 = 1)
    rw [coe_clamp01 ha hab.le]; exact ⟨fun h ↦ ⟨h.1, Or.inr rfl⟩, fun h ↦ ⟨h.1, x.2.2⟩⟩
  · change (clamp01 a : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) < (clamp01 b : ℝ) ↔ _
    rw [coe_clamp01 ha (hab.le.trans hb), coe_clamp01 (ha.trans hab.le) hb]; simp [hb1]
private lemma betSet_nonempty {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (betSet a b).Nonempty :=
  ⟨⟨a, ⟨ha, hab.le.trans hb⟩⟩, (mem_betSet_iff ha hab hb).mpr ⟨le_rfl, Or.inl hab⟩⟩
private lemma betSet_zero_one : betSet 0 1 = Set.univ := by
  ext x; rw [mem_betSet_iff le_rfl zero_lt_one le_rfl]
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x.2.1, Or.inr rfl⟩⟩
private noncomputable def cutPt (a : ℝ) (w : ℕ → ℝ) (m : ℕ) : ℝ := a + ∑ i ∈ Finset.range m, w i
private lemma cutPt_mono (a : ℝ) {w : ℕ → ℝ} {k : ℕ} (hw : ∀ i < k, 0 < w i)
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (hm₂ : m₂ ≤ k) : cutPt a w m₁ ≤ cutPt a w m₂ := by
  unfold cutPt; linarith [Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
    fun i hi _ ↦ (hw i (lt_of_lt_of_le (Finset.mem_range.mp hi) hm₂)).le]
private lemma cutPt_bounds {a b : ℝ} {k : ℕ} {w : ℕ → ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hw_pos : ∀ i < k, 0 < w i)
    (hw_sum : ∑ i ∈ Finset.range k, w i = b - a) {j : ℕ} (hj : j < k) :
    0 ≤ cutPt a w j ∧ cutPt a w j < cutPt a w (j + 1) ∧ cutPt a w (j + 1) ≤ 1 := by
  have hcut0 : cutPt a w 0 = a := by simp [cutPt]
  have hcutk : cutPt a w k = b := by unfold cutPt; linarith
  exact ⟨by linarith [cutPt_mono a hw_pos (Nat.zero_le j) hj.le],
    by simp only [cutPt, Finset.sum_range_succ]; linarith [hw_pos j hj],
    by linarith [cutPt_mono a hw_pos (Nat.succ_le_of_lt hj) le_rfl]⟩
private lemma subdivide_betSet_disjoint {a b : ℝ} {k : ℕ} {w : ℕ → ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hw_pos : ∀ i < k, 0 < w i)
    (hw_sum : ∑ i ∈ Finset.range k, w i = b - a) {j₁ j₂ : ℕ}
    (hj₁ : j₁ < k) (hj₂ : j₂ < k) (hne : j₁ ≠ j₂) :
    Disjoint (betSet (cutPt a w j₁) (cutPt a w (j₁ + 1)))
      (betSet (cutPt a w j₂) (cutPt a w (j₂ + 1))) := by
  have hlt : ∀ {i₁ i₂ : ℕ}, i₁ < i₂ → i₂ < k →
      Disjoint (betSet (cutPt a w i₁) (cutPt a w (i₁ + 1)))
        (betSet (cutPt a w i₂) (cutPt a w (i₂ + 1))) := fun {i₁ i₂} h₁₂ hi₂ ↦ by
    have hb₁ := cutPt_bounds ha hb hw_pos hw_sum (lt_trans h₁₂ hi₂)
    have hb₂ := cutPt_bounds ha hb hw_pos hw_sum hi₂
    rw [Set.disjoint_left]; intro x hx₁ hx₂
    rw [mem_betSet_iff hb₁.1 hb₁.2.1 hb₁.2.2] at hx₁
    rw [mem_betSet_iff hb₂.1 hb₂.2.1 hb₂.2.2] at hx₂
    have hle_mid : cutPt a w (i₁ + 1) ≤ cutPt a w i₂ := cutPt_mono a hw_pos h₁₂ hi₂.le
    rcases hx₁.2 with hlt_x | hEq1 <;> linarith
  exact (lt_or_gt_of_ne hne).elim (fun h ↦ hlt h hj₂) fun h ↦ (hlt h hj₁).symm
private lemma subdivide_betSet_injOn {a b : ℝ} {k : ℕ} {w : ℕ → ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hw_pos : ∀ i < k, 0 < w i)
    (hw_sum : ∑ i ∈ Finset.range k, w i = b - a) :
    Set.InjOn (fun j ↦ betSet (cutPt a w j) (cutPt a w (j + 1))) (Finset.range k : Set ℕ) := by
  intro j₁ hj₁ j₂ hj₂ hEq; by_contra hne; dsimp only at hEq
  have hb₁ := cutPt_bounds ha hb hw_pos hw_sum (Finset.mem_range.mp hj₁)
  obtain ⟨x, hx⟩ := betSet_nonempty hb₁.1 hb₁.2.1 hb₁.2.2
  have hx₂ : x ∈ betSet (cutPt a w j₂) (cutPt a w (j₂ + 1)) := by rwa [← hEq]
  exact Set.disjoint_left.mp (subdivide_betSet_disjoint ha hb hw_pos hw_sum
    (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂) hne) hx hx₂
private lemma biUnion_subdivide_betSet {a b : ℝ} {k : ℕ} (hk : 2 ≤ k) {w : ℕ → ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hw_pos : ∀ i < k, 0 < w i)
    (hw_sum : ∑ i ∈ Finset.range k, w i = b - a) :
    (⋃ j ∈ Finset.range k, betSet (cutPt a w j) (cutPt a w (j + 1))) = betSet a b := by
  classical
  have hcut0 : cutPt a w 0 = a := by simp [cutPt]
  have hcutk : cutPt a w k = b := by unfold cutPt; linarith
  ext x; simp only [mem_iUnion, exists_prop]; rw [mem_betSet_iff ha hab hb]
  constructor
  · rintro ⟨j, hjk, hx⟩
    have hj := Finset.mem_range.mp hjk
    have hb_j := cutPt_bounds ha hb hw_pos hw_sum hj
    rw [mem_betSet_iff hb_j.1 hb_j.2.1 hb_j.2.2] at hx
    have hle_l : a ≤ cutPt a w j := by linarith [cutPt_mono a hw_pos (Nat.zero_le j) hj.le]
    have hle_r : cutPt a w (j + 1) ≤ b := by
      linarith [cutPt_mono a hw_pos (Nat.succ_le_of_lt hj) le_rfl]
    refine ⟨hle_l.trans hx.1, ?_⟩
    rcases hx.2 with hlt_x | hEq1
    · exact Or.inl (lt_of_lt_of_le hlt_x hle_r)
    · exact Or.inr (le_antisymm hb (hEq1 ▸ hle_r))
  · rintro ⟨hx_l, hx_r⟩
    by_cases hlt_b : (x : ℝ) < b
    · let S := (Finset.range k).filter (fun m : ℕ ↦ cutPt a w m ≤ (x : ℝ))
      have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hcut0.symm ▸ hx_l⟩⟩
      let m := S.max' hS_ne
      have hm_mem := Finset.max'_mem S hS_ne
      have hm_lt : m < k := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
      have hm_le : cutPt a w m ≤ (x : ℝ) := (Finset.mem_filter.mp hm_mem).2
      have hx_lt_succ : (x : ℝ) < cutPt a w (m + 1) := by
        rcases eq_or_lt_of_le (show m + 1 ≤ k by omega) with hmk | hmk
        · rw [hmk, hcutk]; exact hlt_b
        · by_contra! hle
          have := Finset.le_max' S (m + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmk, hle⟩)
          omega
      have hb_m := cutPt_bounds ha hb hw_pos hw_sum hm_lt; exact ⟨m, Finset.mem_range.mpr hm_lt,
        (mem_betSet_iff hb_m.1 hb_m.2.1 hb_m.2.2).mpr ⟨hm_le, Or.inl hx_lt_succ⟩⟩
    · rcases hx_r with hlt_x | rfl
      · exact False.elim (hlt_b hlt_x)
      · have hx1 : (x : ℝ) = 1 := le_antisymm x.2.2 (not_lt.mp hlt_b)
        have hlast_lt : k - 1 < k := by omega
        have hb_l := cutPt_bounds ha hb hw_pos hw_sum hlast_lt
        have hlast_r : cutPt a w (k - 1 + 1) = 1 := by rw [show k - 1 + 1 = k by omega, hcutk]
        exact ⟨k - 1, Finset.mem_range.mpr hlast_lt,
          (mem_betSet_iff hb_l.1 hb_l.2.1 hb_l.2.2).mpr ⟨by linarith [hb_l.2.1], Or.inr hlast_r⟩⟩
private noncomputable def stageWeights (k s j : ℕ) : ℝ :=
  betLength k (k * (1 + s * (k - 1)) + j * (k - 1))
private lemma stageWeights_pos {k : ℕ} (hk : 2 ≤ k) (s j : ℕ) : 0 < stageWeights k s j := by
  have hk_le : k ≤ k * (1 + s * (k - 1)) := Nat.le_mul_of_pos_right k (by omega)
  exact betLength_pos hk (by omega)
private structure BETStage (k : ℕ) (s : ℕ) where
  leftEnd : ℕ → ℝ
  rightEnd : ℕ → ℝ
  bounds : ∀ r < 1 + s * (k - 1), 0 ≤ leftEnd r ∧ leftEnd r < rightEnd r ∧ rightEnd r ≤ 1
  length_eq : ∀ r < 1 + s * (k - 1),
    rightEnd r - leftEnd r = betLength k ((1 + s * (k - 1)) + r * (k - 1))
  pairwiseDisjoint : ∀ r₁ < 1 + s * (k - 1), ∀ r₂ < 1 + s * (k - 1), r₁ ≠ r₂ →
    Disjoint (betSet (leftEnd r₁) (rightEnd r₁)) (betSet (leftEnd r₂) (rightEnd r₂))
private lemma stageWeights_sum {k : ℕ} (hk : 2 ≤ k) (s : ℕ) (st : BETStage k s) :
    ∑ j ∈ Finset.range k, stageWeights k s j = st.rightEnd 0 - st.leftEnd 0 := by
  rw [st.length_eq 0 (by omega), Nat.zero_mul, Nat.add_zero]
  exact sum_betLength_split hk (by omega)
private noncomputable def betStageNext {k : ℕ} (hk : 2 ≤ k) (s : ℕ)
    (st : BETStage k s) : BETStage k (s + 1) := by
  have hb0 := st.bounds 0 (by omega)
  have hw_pos : ∀ j < k, 0 < stageWeights k s j := fun j _ ↦ stageWeights_pos hk s j
  have hw_sum := stageWeights_sum hk s st
  refine
    { leftEnd := fun r ↦ if r < s * (k - 1) then st.leftEnd (r + 1)
        else cutPt (st.leftEnd 0) (stageWeights k s) (r - s * (k - 1))
      rightEnd := fun r ↦ if r < s * (k - 1) then st.rightEnd (r + 1)
        else cutPt (st.leftEnd 0) (stageWeights k s) (r - s * (k - 1) + 1)
      bounds := fun r hr ↦ ?_
      length_eq := fun r hr ↦ ?_
      pairwiseDisjoint := fun r₁ hr₁ r₂ hr₂ hne ↦ ?_ }
  · split_ifs with hlt
    · exact st.bounds (r + 1) (by omega)
    · exact cutPt_bounds hb0.1 hb0.2.2 hw_pos hw_sum (by rw [Nat.succ_mul] at hr; omega)
  · split_ifs with hlt
    · rw [st.length_eq (r + 1) (by omega)]; congr 1; ring
    · simp only [cutPt, Finset.sum_range_succ]
      rw [show st.leftEnd 0 + (∑ x ∈ Finset.range (r - s * (k - 1)), stageWeights k s x +
          stageWeights k s (r - s * (k - 1))) -
          (st.leftEnd 0 + ∑ x ∈ Finset.range (r - s * (k - 1)), stageWeights k s x) =
          stageWeights k s (r - s * (k - 1)) by ring]
      dsimp [stageWeights]; congr 1
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (not_lt.mp hlt)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [ht, Nat.add_sub_cancel_left, show 2 + m - 1 = 1 + m by omega]; ring
  · have hsub0 : ∀ j < k, betSet (cutPt (st.leftEnd 0) (stageWeights k s) j)
            (cutPt (st.leftEnd 0) (stageWeights k s) (j + 1)) ⊆
          betSet (st.leftEnd 0) (st.rightEnd 0) := fun j hj x hx ↦ by
      rw [← biUnion_subdivide_betSet hk hb0.1 hb0.2.1 hb0.2.2 hw_pos hw_sum]
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, hx⟩
    split_ifs with h₁ h₂ h₂
    · exact st.pairwiseDisjoint (r₁ + 1) (by omega) (r₂ + 1) (by omega) (by omega)
    · exact (st.pairwiseDisjoint (r₁ + 1) (by omega) 0 (by omega) (by omega)).mono_right
        (hsub0 _ (by rw [Nat.succ_mul] at hr₂; omega))
    · exact (st.pairwiseDisjoint 0 (by omega) (r₂ + 1) (by omega) (by omega)).mono_left
        (hsub0 _ (by rw [Nat.succ_mul] at hr₁; omega))
    · exact subdivide_betSet_disjoint hb0.1 hb0.2.2 hw_pos hw_sum
        (by rw [Nat.succ_mul] at hr₁; omega) (by rw [Nat.succ_mul] at hr₂; omega) (by omega)
private noncomputable def betStage (k : ℕ) (hk : 2 ≤ k) : ∀ s : ℕ, BETStage k s
  | 0 =>
    { leftEnd := fun _ ↦ 0
      rightEnd := fun _ ↦ 1
      bounds := fun _ _ ↦ ⟨le_rfl, zero_lt_one, le_rfl⟩
      length_eq := fun r hr ↦ by simp [show r = 0 by omega, betLength_one hk]
      pairwiseDisjoint := fun _ hr₁ _ hr₂ hne ↦ False.elim (by omega) }
  | s + 1 => betStageNext hk s (betStage k hk s)
private lemma betStage_injOn {k : ℕ} (hk : 2 ≤ k) (s : ℕ) : Set.InjOn
      (fun r : ℕ ↦ betSet ((betStage k hk s).leftEnd r) ((betStage k hk s).rightEnd r))
      (Finset.range (1 + s * (k - 1)) : Set ℕ) := by
  intro r₁ hr₁ r₂ hr₂ hEq; by_contra hne; dsimp only at hEq
  have hb₁ := (betStage k hk s).bounds r₁ (Finset.mem_range.mp hr₁)
  obtain ⟨x, hx⟩ := betSet_nonempty hb₁.1 hb₁.2.1 hb₁.2.2
  have hx₂ : x ∈ betSet ((betStage k hk s).leftEnd r₂) ((betStage k hk s).rightEnd r₂) := by
    rwa [← hEq]
  exact Set.disjoint_left.mp
    ((betStage k hk s).pairwiseDisjoint r₁ (Finset.mem_range.mp hr₁)
      r₂ (Finset.mem_range.mp hr₂) hne) hx hx₂
private noncomputable def betPieces (k : ℕ) (hk : 2 ≤ k) (s : ℕ) : Finset (Set unitInterval) :=
  (Finset.range (1 + s * (k - 1))).image
    (fun r ↦ betSet ((betStage k hk s).leftEnd r) ((betStage k hk s).rightEnd r))

/-- Concrete generalized BET `k`-shattering process on `unitInterval` (`k ≥ 2`), partitioning
`[0, 1]` at stage `s` (`n = 1 + s * (k - 1)`) into `n` intervals of measures
`log_k ((n + r * (k - 1) + (k - 1)) / (n + r * (k - 1)))` (`0 ≤ r < n`) and splitting the largest
piece in place at every step. -/
noncomputable def generalizedBETProcess (k : ℕ) (hk : 2 ≤ k) :
    KShatteringProcess unitInterval volume k where
  pieces := betPieces k hk
  pieces_zero := by classical ext A; simp [betPieces, betStage, betSet_zero_one]
  measurableSet_mem s A hA := by
    rcases Finset.mem_image.mp hA with ⟨r, -, rfl⟩; exact measurableSet_betSet _ _
  pairwiseDisjoint s A₁ hA₁ A₂ hA₂ hne := by
    rcases Finset.mem_image.mp hA₁ with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_image.mp hA₂ with ⟨r₂, hr₂, rfl⟩
    exact (betStage k hk s).pairwiseDisjoint r₁ (Finset.mem_range.mp hr₁)
      r₂ (Finset.mem_range.mp hr₂) fun hr ↦ hne (hr ▸ rfl)
  measure_pos s A hA := by
    rcases Finset.mem_image.mp hA with ⟨r, hr, rfl⟩
    have hb := (betStage k hk s).bounds r (Finset.mem_range.mp hr)
    rw [volume_betSet hb.1 hb.2.1 hb.2.2]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hb.2.1)
  step_spec s := by
    classical
    let st := betStage k hk s
    have hb0 := st.bounds 0 (by omega)
    have hw_pos : ∀ j < k, 0 < stageWeights k s j := fun j _ ↦ stageWeights_pos hk s j
    have hw_sum := stageWeights_sum hk s st
    let subSet : ℕ → Set unitInterval := fun j ↦ betSet (cutPt (st.leftEnd 0) (stageWeights k s) j)
        (cutPt (st.leftEnd 0) (stageWeights k s) (j + 1))
    let C : Finset (Set unitInterval) := (Finset.range k).image subSet
    refine ⟨betSet (st.leftEnd 0) (st.rightEnd 0),
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩, C, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn (subdivide_betSet_injOn hb0.1 hb0.2.2 hw_pos hw_sum),
        Finset.card_range]
    · simp only [C, Finset.coe_image, Finset.coe_range, sUnion_image, mem_Iio]
      simpa [Finset.mem_range] using biUnion_subdivide_betSet hk hb0.1 hb0.2.1 hb0.2.2 hw_pos hw_sum
    · ext A
      simp only [betPieces, betStage, betStageNext, Finset.mem_union, Finset.mem_erase,
        Finset.mem_image, Finset.mem_range, C, subSet]
      constructor
      · rintro ⟨r, hr, rfl⟩
        by_cases hlt : r < s * (k - 1)
        · left
          refine ⟨fun hEq ↦ ?_, r + 1, by omega, by simp [hlt]⟩
          simp only [hlt, ↓reduceIte] at hEq
          have := betStage_injOn hk s
            (Finset.mem_range.mpr (by omega : r + 1 < 1 + s * (k - 1)))
            (Finset.mem_range.mpr (by omega : 0 < 1 + s * (k - 1))) hEq
          omega
        · right; exact ⟨r - s * (k - 1), by rw [Nat.succ_mul] at hr; omega, by simp [hlt, st]⟩
      · rintro (⟨hne0, r, hr, rfl⟩ | ⟨j, hj, rfl⟩)
        · have hr0 : r ≠ 0 := fun h0 ↦ hne0 (h0 ▸ rfl)
          have hlt : r - 1 < s * (k - 1) := by omega
          exact ⟨r - 1, by rw [Nat.succ_mul]; omega, by simp [hlt, show r - 1 + 1 = r by omega]⟩
        · have hnot : ¬ (s * (k - 1) + j < s * (k - 1)) := by omega
          exact ⟨s * (k - 1) + j, by rw [Nat.succ_mul]; omega, by simp [hnot, st]⟩

/-- Closed form of the largest piece measure `M_n = log_k ((n + (k - 1)) / n)` in
`generalizedBETProcess` at every admissible piece count `n`. -/
theorem generalizedBETProcess_maxMeasure {k n : ℕ} (hk : 2 ≤ k) (hn : IsAdmissibleCount k n) :
    (generalizedBETProcess k hk).maxMeasure n =
      Real.logb k (((n + (k - 1) : ℕ) : ℝ) / (n : ℝ)) := by
  let s := (n - 1) / (k - 1)
  have hs : 1 + s * (k - 1) = n := stage_mul_eq_of_admissible hn
  change (generalizedBETProcess k hk).maxMeasure n = betLength k n
  apply le_antisymm
  · obtain ⟨A, hA, hEq⟩ := (generalizedBETProcess k hk).exists_mem_eq_maxMeasure n
    rw [← hEq]; rcases Finset.mem_image.mp hA with ⟨r, hr, rfl⟩
    have hr' := Finset.mem_range.mp hr; change r < 1 + s * (k - 1) at hr'
    have hb := (betStage k hk s).bounds r hr'
    rw [toReal_volume_betSet hb.1 hb.2.1 hb.2.2, (betStage k hk s).length_eq r hr', hs]
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp
    · have := Nat.mul_pos hrpos (show 0 < k - 1 by omega)
      exact (betLength_strictAnti hk hn.1 (by omega)).le
  · have hr0 : 0 < 1 + s * (k - 1) := by omega
    have hb0 := (betStage k hk s).bounds 0 hr0
    have hle := (generalizedBETProcess k hk).le_maxMeasure_of_mem (N := n)
      (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hr0, rfl⟩)
    rwa [toReal_volume_betSet hb0.1 hb0.2.1 hb0.2.2, (betStage k hk s).length_eq 0 hr0, hs,
      Nat.zero_mul, Nat.add_zero] at hle

/-- Closed form of the smallest piece measure `m_n = log_k (k * n / (k * n - (k - 1)))` in
`generalizedBETProcess` at every admissible piece count `n`. -/
theorem generalizedBETProcess_minMeasure {k n : ℕ} (hk : 2 ≤ k) (hn : IsAdmissibleCount k n) :
    (generalizedBETProcess k hk).minMeasure n =
      Real.logb k ((k * n : ℝ) / ((k * n - (k - 1) : ℕ) : ℝ)) := by
  let s := (n - 1) / (k - 1)
  have hs : 1 + s * (k - 1) = n := stage_mul_eq_of_admissible hn
  have hlast_idx : n + (n - 1) * (k - 1) = k * n - (k - 1) := by
    simpa [Nat.mul_comm] using add_pred_mul_eq_mul_sub hk hn.1
  rw [← (by unfold betLength; rw [Nat.sub_add_cancel (sub_one_le_mul hn.1), Nat.cast_mul] :
    betLength k (k * n - (k - 1)) = Real.logb k ((k * n : ℝ) / ((k * n - (k - 1) : ℕ) : ℝ)))]
  apply le_antisymm
  · have hrlast : n - 1 < 1 + s * (k - 1) := by have := hn.1; omega
    have hbl := (betStage k hk s).bounds (n - 1) hrlast
    have hle := (generalizedBETProcess k hk).minMeasure_le_of_mem (N := n)
      (Finset.mem_image.mpr ⟨n - 1, Finset.mem_range.mpr hrlast, rfl⟩)
    rwa [toReal_volume_betSet hbl.1 hbl.2.1 hbl.2.2,
      (betStage k hk s).length_eq (n - 1) hrlast, hs, hlast_idx] at hle
  · obtain ⟨A, hA, hEq⟩ := (generalizedBETProcess k hk).exists_mem_eq_minMeasure n
    rw [← hEq]; rcases Finset.mem_image.mp hA with ⟨r, hr, rfl⟩
    have hr' := Finset.mem_range.mp hr; change r < 1 + s * (k - 1) at hr'
    have hb := (betStage k hk s).bounds r hr'
    rw [toReal_volume_betSet hb.1 hb.2.1 hb.2.2, (betStage k hk s).length_eq r hr', hs]
    rcases eq_or_lt_of_le (show r ≤ n - 1 by omega) with rfl | hr_lt
    · rw [hlast_idx]
    · have := hn.1
      exact (betLength_strictAnti hk (by omega)
        (hlast_idx ▸ Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hr_lt (by omega)) n)).le

/-- Strict upper bound `n * M_n < (k - 1) / log k` for `generalizedBETProcess` at every admissible
piece count `n`. -/
theorem generalizedBETProcess_mul_maxMeasure_lt {k n : ℕ} (hk : 2 ≤ k)
    (hn : IsAdmissibleCount k n) :
    (n : ℝ) * (generalizedBETProcess k hk).maxMeasure n < ((k - 1 : ℕ) : ℝ) / Real.log k := by
  rw [generalizedBETProcess_maxMeasure hk hn, Real.logb]
  have hn1 : 1 ≤ n := hn.1
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hdR : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let u := ((n + (k - 1) : ℕ) : ℝ) / (n : ℝ)
  have hu_eq : u = 1 + ((k - 1 : ℕ) : ℝ) / (n : ℝ) := by
    dsimp [u]; rw [Nat.cast_add, add_div, div_self (ne_of_gt hnR)]
  have hu_pos : 0 < u := div_pos (Nat.cast_pos.mpr (by omega)) hnR
  have hlog_lt : Real.log u < ((k - 1 : ℕ) : ℝ) / (n : ℝ) := by
    linarith [Real.log_lt_sub_one_of_pos hu_pos (by linarith [hu_eq, div_pos hdR hnR]), hu_eq]
  have hmul : (n : ℝ) * Real.log u < ((k - 1 : ℕ) : ℝ) :=
    (mul_lt_mul_of_pos_left hlog_lt hnR).trans_eq (mul_div_cancel₀ _ (ne_of_gt hnR))
  have hlogk : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk)
  calc
    (n : ℝ) * (Real.log u / Real.log k) = ((n : ℝ) * Real.log u) / Real.log k := by ring
    _ < ((k - 1 : ℕ) : ℝ) / Real.log k := div_lt_div_of_pos_right hmul hlogk

/-- Strict lower bound `(k - 1) / (k * log k) < n * m_n` for `generalizedBETProcess` at every
admissible piece count `n`. -/
theorem generalizedBETProcess_mul_minMeasure_gt {k n : ℕ} (hk : 2 ≤ k)
    (hn : IsAdmissibleCount k n) :
    ((k - 1 : ℕ) : ℝ) / ((k : ℝ) * Real.log k) <
      (n : ℝ) * (generalizedBETProcess k hk).minMeasure n := by
  rw [generalizedBETProcess_minMeasure hk hn, Real.logb]
  have hn1 : 1 ≤ n := hn.1
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hdR : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogk : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk)
  have hsub_pos : (0 : ℝ) < ((k * n - (k - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by have := (isAdmissibleCount_mul_sub hk hn).1; omega)
  let u := ((k * n - (k - 1) : ℕ) : ℝ) / ((k : ℝ) * (n : ℝ))
  have hu_eq : u = 1 - ((k - 1 : ℕ) : ℝ) / ((k : ℝ) * (n : ℝ)) := by
    dsimp [u]
    rw [Nat.cast_sub (sub_one_le_mul hn1), Nat.cast_mul, sub_div,
      div_self (ne_of_gt (mul_pos hkR hnR))]
  have hlog_u : Real.log u < -(((k - 1 : ℕ) : ℝ) / ((k : ℝ) * (n : ℝ))) := by
    linarith [Real.log_lt_sub_one_of_pos (div_pos hsub_pos (mul_pos hkR hnR))
      (by linarith [hu_eq, div_pos hdR (mul_pos hkR hnR)]), hu_eq]
  have hinv : Real.log (((k : ℝ) * (n : ℝ)) / ((k * n - (k - 1) : ℕ) : ℝ)) = -Real.log u := by
    dsimp [u]
    rw [Real.log_div (ne_of_gt (mul_pos hkR hnR)) (ne_of_gt hsub_pos),
      Real.log_div (ne_of_gt hsub_pos) (ne_of_gt (mul_pos hkR hnR))]; ring
  let L := Real.log (((k : ℝ) * (n : ℝ)) / ((k * n - (k - 1) : ℕ) : ℝ))
  have hmul : ((k - 1 : ℕ) : ℝ) / (k : ℝ) < (n : ℝ) * L :=
    (by field_simp [ne_of_gt hnR, ne_of_gt hkR] :
      ((k - 1 : ℕ) : ℝ) / (k : ℝ) = (n : ℝ) * (((k - 1 : ℕ) : ℝ) / ((k : ℝ) * (n : ℝ)))).trans_lt
      (mul_lt_mul_of_pos_left (by dsimp [L]; linarith) hnR)
  calc
    ((k - 1 : ℕ) : ℝ) / ((k : ℝ) * Real.log k)
        = (((k - 1 : ℕ) : ℝ) / (k : ℝ)) / Real.log k := by rw [div_div]
    _ < ((n : ℝ) * L) / Real.log k := div_lt_div_of_pos_right hmul hlogk
    _ = (n : ℝ) * (L / Real.log k) := by ring

/-- Strict ratio bound `ρ_n < k` for `generalizedBETProcess` at every admissible piece count
`n`. -/
theorem generalizedBETProcess_measureRatio_lt {k n : ℕ} (hk : 2 ≤ k)
    (hn : IsAdmissibleCount k n) :
    (generalizedBETProcess k hk).measureRatio n < (k : ℝ) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := hn.1; omega)
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hm_pos := (generalizedBETProcess k hk).minMeasure_pos n
  have hmax := generalizedBETProcess_mul_maxMeasure_lt hk hn
  have hmin := mul_lt_mul_of_pos_left (generalizedBETProcess_mul_minMeasure_gt hk hn) hkR
  have hEq : (k : ℝ) * (((k - 1 : ℕ) : ℝ) / ((k : ℝ) * Real.log k)) =
      ((k - 1 : ℕ) : ℝ) / Real.log k := by field_simp [ne_of_gt hkR]
  rw [KShatteringProcess.measureRatio_def, div_lt_iff₀ hm_pos]; nlinarith

/-- At every admissible piece count `n`, `generalizedBETProcess k hk` simultaneously satisfies all
three strict inequalities `ρ_n < k`, `n * M_n < (k - 1) / log k`, and
`(k - 1) / (k * log k) < n * m_n`. -/
theorem generalizedBETProcess_allThreeBounds {k n : ℕ} (hk : 2 ≤ k)
    (hn : IsAdmissibleCount k n) :
    (generalizedBETProcess k hk).measureRatio n < (k : ℝ) ∧
      (n : ℝ) * (generalizedBETProcess k hk).maxMeasure n < ((k - 1 : ℕ) : ℝ) / Real.log k ∧
      ((k - 1 : ℕ) : ℝ) / ((k : ℝ) * Real.log k) <
        (n : ℝ) * (generalizedBETProcess k hk).minMeasure n :=
  ⟨generalizedBETProcess_measureRatio_lt hk hn, generalizedBETProcess_mul_maxMeasure_lt hk hn,
    generalizedBETProcess_mul_minMeasure_gt hk hn⟩

/-- Existence of an optimal `k`-shattering process on `unitInterval` satisfying all three strict
bounds simultaneously at every admissible stage `n` for every integer `k ≥ 2`. -/
theorem exists_kShatteringProcess_allThreeBounds {k : ℕ} (hk : 2 ≤ k) :
    ∃ P : KShatteringProcess unitInterval volume k, ∀ n : ℕ, IsAdmissibleCount k n →
      P.measureRatio n < (k : ℝ) ∧ (n : ℝ) * P.maxMeasure n < ((k - 1 : ℕ) : ℝ) / Real.log k ∧
        ((k - 1 : ℕ) : ℝ) / ((k : ℝ) * Real.log k) < (n : ℝ) * P.minMeasure n :=
  ⟨generalizedBETProcess k hk, fun _ hn ↦ generalizedBETProcess_allThreeBounds hk hn⟩
end GeneralizedBET
end Papers.arxiv_2610_05067
