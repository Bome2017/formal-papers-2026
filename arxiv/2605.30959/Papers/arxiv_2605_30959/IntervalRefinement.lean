module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "An Improved Lower Bound for
   the de Bruijn–Erdős Consecutive Gap Problem", arXiv:2605.30959 (v1),
   https://arxiv.org/abs/2605.30959v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30959.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Anchored `[0, 1)` Interval Refinement and Block-Sum Monotonicity

This module develops the anchored `[0, 1)` interval-refinement representation of an injective
sequence `x : ℕ → UnitAddCircle` and proves the foundational monotonicity and average bounds from
Section 2 of Samuel Korsky, *An Improved Lower Bound for the de Bruijn–Erdős Consecutive Gap
Problem* (`arXiv:2605.30959v1`).

Translating the sequence by `-x 0` fixes `0` in `[0, 1)` as a partition endpoint at every step
`n ≥ 1`, partitioning `[0, 1)` into `n` half-open intervals `shiftedInterval x hx n i` whose
splitting dynamics at step `n → n + 1` (splitting `splitIdx x hx n hn`) and multi-step ancestor
preservation (`ancestorIdx`) are analyzed here. Using these dynamics, we prove that
`M_n^{(r)}` is nonincreasing in `n`, establish the merged `(r + 1)`-window upper bound needed in
Section 3, and derive the average upper and lower bounds `m_n^{(r)} ≤ r / n ≤ M_n^{(r)}` and
the convergence `M_n^{(r)} → 0` when `R_n^{(r)} ≤ ρ` eventually.

## Main declarations

* `Papers.arxiv_2605_30959.shiftedPt`, `Papers.arxiv_2605_30959.shiftedEndpoint`,
  `Papers.arxiv_2605_30959.shiftedInterval`, `Papers.arxiv_2605_30959.shiftedGap`,
  `Papers.arxiv_2605_30959.shiftedBlockSum`: anchored `[0, 1)` partition data.
* `Papers.arxiv_2605_30959.splitIdx`: unique interval index at step `n ≥ 1` split by `x n`.
* `Papers.arxiv_2605_30959.ancestorIdx`,
  `Papers.arxiv_2605_30959.existsUnique_intact_shiftedInterval_of_disjoint`: multi-step
  containment and survival of untouched intervals.
* `Papers.arxiv_2605_30959.maxBlockSum_succ_le`,
  `Papers.arxiv_2605_30959.maxBlockSum_antitoneOn`: monotonicity of `M_n^{(r)}`.
* `Papers.arxiv_2605_30959.merged_window_sum_le_maxBlockSum`: merged `(r + 1)`-window bound
  around the split gap at step `n + 1`.
* `Papers.arxiv_2605_30959.minBlockSum_le_div`,
  `Papers.arxiv_2605_30959.div_le_maxBlockSum`,
  `Papers.arxiv_2605_30959.maxBlockSum_le_of_blockRatio_le`,
  `Papers.arxiv_2605_30959.tendsto_maxBlockSum_zero_of_eventually_blockRatio_le`: average and
  eventual ratio bounds.

## Source correspondence

* Section 2 (`Stick_Breaking.tex`, lines 119–152): Lemma 2.1 (`maxBlockSum_succ_le`), average
  bounds (`minBlockSum_le_div`, `div_le_maxBlockSum`), and equation (2.1)
  (`maxBlockSum_le_of_blockRatio_le`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_30959

/-! ### Anchored `[0, 1)` Interval-Refinement Representation -/

/-- The `m`-th point of `x` shifted by `-x 0` and represented in `[0, 1)`. -/
def shiftedPt (x : ℕ → UnitAddCircle) (m : ℕ) : ℝ := icoRep (x m - x 0)

theorem shiftedPt_def (x : ℕ → UnitAddCircle) (m : ℕ) : shiftedPt x m = icoRep (x m - x 0) := by rfl

@[simp, grind =]
theorem shiftedPt_zero (x : ℕ → UnitAddCircle) : shiftedPt x 0 = 0 := by
  rw [shiftedPt_def, sub_self, icoRep_zero]

/-- Every shifted point `shiftedPt x m` lies in `[0, 1)`. -/
theorem shiftedPt_mem_Ico (x : ℕ → UnitAddCircle) (m : ℕ) :
    shiftedPt x m ∈ Set.Ico (0 : ℝ) 1 := icoRep_mem_Ico _

/-- Every shifted point `shiftedPt x m` is nonnegative. -/
theorem shiftedPt_nonneg (x : ℕ → UnitAddCircle) (m : ℕ) : 0 ≤ shiftedPt x m :=
  (shiftedPt_mem_Ico x m).1

/-- Every shifted point `shiftedPt x m` is strictly less than `1`. -/
theorem shiftedPt_lt_one (x : ℕ → UnitAddCircle) (m : ℕ) : shiftedPt x m < 1 :=
  (shiftedPt_mem_Ico x m).2

/-- When `x` is injective on `UnitAddCircle`, `shiftedPt x` is injective on `ℕ`. -/
theorem injective_shiftedPt {x : ℕ → UnitAddCircle} (hx : Function.Injective x) :
    Function.Injective (shiftedPt x) := fun _ _ h ↦ hx (sub_left_injective (injective_icoRep h))

/-- When `x` is injective, the shifted sequence `m ↦ x m - x 0` is injective. -/
theorem injective_sub_zero {x : ℕ → UnitAddCircle} (hx : Function.Injective x) :
    Function.Injective (fun m ↦ x m - x 0) := fun _ _ h ↦ hx (sub_left_injective h)

private theorem icoFinset_prefixFinset_sub_zero (x : ℕ → UnitAddCircle) (n : ℕ) :
    icoFinset (prefixFinset (fun m ↦ x m - x 0) n) = (Finset.range n).image (shiftedPt x) := by
  rw [icoFinset_def, prefixFinset_def, Finset.image_image]; rfl

/-- The `n + 1` sorted endpoints `0 = t_0 < t_1 < ⋯ < t_{n-1} < t_n = 1` of the anchored
partition of `[0, 1)` determined by the first `n` points of `x`. -/
def shiftedEndpoint (x : ℕ → UnitAddCircle) (hx : Function.Injective x) (n : ℕ)
    (j : Fin (n + 1)) : ℝ :=
  if hj : j.val < n then
    sortedFinsetPt (prefixFinset (fun m ↦ x m - x 0) n)
      ((finCongr (card_prefixFinset (injective_sub_zero hx) n)).symm ⟨j.val, hj⟩)
  else 1

theorem shiftedEndpoint_of_lt {x : ℕ → UnitAddCircle} (hx : Function.Injective x) {n : ℕ}
    {j : Fin (n + 1)} (hj : j.val < n) :
    shiftedEndpoint x hx n j =
      sortedFinsetPt (prefixFinset (fun m ↦ x m - x 0) n)
        ((finCongr (card_prefixFinset (injective_sub_zero hx) n)).symm ⟨j.val, hj⟩) := by
  rw [shiftedEndpoint, dite_eq_left_of_eq_true (eq_true hj)]

theorem shiftedEndpoint_castSucc {x : ℕ → UnitAddCircle} (hx : Function.Injective x) {n : ℕ}
    (i : Fin n) :
    shiftedEndpoint x hx n i.castSucc =
      sortedFinsetPt (prefixFinset (fun m ↦ x m - x 0) n)
        ((finCongr (card_prefixFinset (injective_sub_zero hx) n)).symm i) :=
  shiftedEndpoint_of_lt hx i.isLt

@[simp, grind =]
theorem shiftedEndpoint_last (x : ℕ → UnitAddCircle) (hx : Function.Injective x) (n : ℕ) :
    shiftedEndpoint x hx n (Fin.last n) = 1 := by
  have hnot : ¬ (Fin.last n).val < n := Nat.lt_irrefl n
  rw [shiftedEndpoint, dite_eq_right_of_eq_false (eq_false hnot)]

/-- For `1 ≤ n`, the initial anchored endpoint `t_0` equals `0`. -/
theorem shiftedEndpoint_zero {x : ℕ → UnitAddCircle} (hx : Function.Injective x) {n : ℕ}
    (hn : 1 ≤ n) :
    shiftedEndpoint x hx n 0 = 0 := by
  have h0lt : (0 : Fin (n + 1)).val < n := hn
  rw [shiftedEndpoint_of_lt hx h0lt]
  have h0mem := zero_mem_prefixFinset_sub x hn
  have hidx :
      (finCongr (card_prefixFinset (injective_sub_zero hx) n)).symm ⟨(0 : Fin (n + 1)).val, h0lt⟩ =
        ⟨0, Finset.card_pos.mpr ⟨0, h0mem⟩⟩ := by ext; rfl
  rw [hidx]; exact sortedFinsetPt_zero_eq_zero_of_zero_mem h0mem

/-- The anchored endpoints `t_0 < t_1 < ⋯ < t_n = 1` are strictly increasing on `Fin (n + 1)`. -/
theorem strictMono_shiftedEndpoint {x : ℕ → UnitAddCircle} (hx : Function.Injective x) (n : ℕ) :
    StrictMono (shiftedEndpoint x hx n) := fun a b hab ↦ by
  by_cases hb : b.val < n
  · have ha : a.val < n := lt_trans hab hb
    rw [shiftedEndpoint_of_lt hx ha, shiftedEndpoint_of_lt hx hb]
    exact strictMono_sortedFinsetPt _ (by change a.val < b.val; exact hab)
  · have ha : a.val < n := Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)
    have hb_eq : b = Fin.last n := by ext; dsimp; omega
    rw [shiftedEndpoint_of_lt hx ha, hb_eq, shiftedEndpoint_last]
    exact sortedFinsetPt_lt_one _ _

theorem shiftedEndpoint_castSucc_mem_image {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {n : ℕ} (i : Fin n) :
    shiftedEndpoint x hx n i.castSucc ∈ (Finset.range n).image (shiftedPt x) := by
  rw [shiftedEndpoint_castSucc, ← icoFinset_prefixFinset_sub_zero]
  exact sortedFinsetPt_mem_icoFinset _ _

theorem mem_range_shiftedEndpoint_castSucc_of_lt {x : ℕ → UnitAddCircle}
    (hx : Function.Injective x) {m n : ℕ} (hm : m < n) :
    ∃ i : Fin n, shiftedEndpoint x hx n i.castSucc = shiftedPt x m := by
  let S := prefixFinset (fun t ↦ x t - x 0) n
  have hmem : shiftedPt x m ∈ Set.range ((icoFinset S).orderEmbOfFin (card_icoFinset S)) := by
    rw [Finset.range_orderEmbOfFin, icoFinset_prefixFinset_sub_zero]
    exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩
  rcases hmem with ⟨j, hj⟩
  refine ⟨finCongr (card_prefixFinset (injective_sub_zero hx) n) j, ?_⟩
  rw [shiftedEndpoint_castSucc, Equiv.symm_apply_apply, sortedFinsetPt_eq_orderEmb, hj]

/-- The `i`-th half-open interval `[t_i, t_{i+1})` of the anchored partition of `[0, 1)`. -/
def shiftedInterval (x : ℕ → UnitAddCircle) (hx : Function.Injective x) (n : ℕ)
    (i : Fin n) : Set ℝ :=
  Set.Ico (shiftedEndpoint x hx n i.castSucc) (shiftedEndpoint x hx n i.succ)

theorem shiftedInterval_def (x : ℕ → UnitAddCircle) (hx : Function.Injective x) (n : ℕ)
    (i : Fin n) :
    shiftedInterval x hx n i =
      Set.Ico (shiftedEndpoint x hx n i.castSucc) (shiftedEndpoint x hx n i.succ) := by rfl

/-- The length `t_{i+1} - t_i` of the `i`-th anchored interval. -/
def shiftedGap (x : ℕ → UnitAddCircle) (hx : Function.Injective x) (n : ℕ) (i : Fin n) : ℝ :=
  shiftedEndpoint x hx n i.succ - shiftedEndpoint x hx n i.castSucc

theorem shiftedGap_def (x : ℕ → UnitAddCircle) (hx : Function.Injective x) (n : ℕ) (i : Fin n) :
    shiftedGap x hx n i =
      shiftedEndpoint x hx n i.succ - shiftedEndpoint x hx n i.castSucc := by rfl

/-- The sum of `r` consecutive cyclic anchored gap lengths starting at `i : Fin n`. -/
def shiftedBlockSum (x : ℕ → UnitAddCircle) (hx : Function.Injective x) (r n : ℕ)
    (i : Fin n) : ℝ :=
  ∑ k ∈ Finset.range r,
    shiftedGap x hx n ⟨(i.val + k) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem shiftedBlockSum_def (x : ℕ → UnitAddCircle) (hx : Function.Injective x) (r n : ℕ)
    (i : Fin n) :
    shiftedBlockSum x hx r n i =
      ∑ k ∈ Finset.range r,
        shiftedGap x hx n ⟨(i.val + k) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by rfl

/-- Every anchored gap length `shiftedGap x hx n i` is strictly positive. -/
theorem shiftedGap_pos {x : ℕ → UnitAddCircle} (hx : Function.Injective x) {n : ℕ} (i : Fin n) :
    0 < shiftedGap x hx n i :=
  sub_pos.mpr (strictMono_shiftedEndpoint hx n Fin.castSucc_lt_succ)

/-- For `1 ≤ n`, `shiftedGap x hx n i` coincides with `circleGap` of `m ↦ x m - x 0`. -/
theorem shiftedGap_eq_circleGap_sub_zero {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    shiftedGap x hx n i = circleGap (fun m ↦ x m - x 0) (injective_sub_zero hx) n i := by
  let S := prefixFinset (fun m ↦ x m - x 0) n
  have hcard : S.card = n := card_prefixFinset (injective_sub_zero hx) n
  let e := (finCongr hcard).symm
  rw [shiftedGap_def, shiftedEndpoint_castSucc, circleGap_def]
  by_cases hi1 : i.val + 1 < n
  · have hi1' : (e i).val + 1 < S.card := by simpa [e, hcard] using hi1
    rw [shiftedEndpoint_of_lt hx hi1, finsetCircleGap_of_succ_lt hi1']; rfl
  · have hi_last : i.succ = Fin.last n := by ext; dsimp; omega
    have hi1' : ¬ (e i).val + 1 < S.card := by simpa [e, hcard] using hi1
    have h0mem := zero_mem_prefixFinset_sub x hn
    have hzero : (⟨0, Nat.zero_lt_of_lt (e i).isLt⟩ : Fin S.card) =
        ⟨0, Finset.card_pos.mpr ⟨0, h0mem⟩⟩ := rfl
    rw [hi_last, shiftedEndpoint_last, finsetCircleGap_of_not_succ_lt hi1', hzero,
      sortedFinsetPt_zero_eq_zero_of_zero_mem h0mem]; ring

theorem shiftedBlockSum_eq_blockSum_sub_zero {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    (r : ℕ) {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    shiftedBlockSum x hx r n i =
      blockSum (fun m ↦ x m - x 0) (injective_sub_zero hx) r n i := by
  rw [shiftedBlockSum_def, blockSum_eq_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ shiftedGap_eq_circleGap_sub_zero hx hn _

/-- `maxBlockSum x r n` equals the supremum of `shiftedBlockSum x hx r n` for `1 ≤ n`. -/
theorem maxBlockSum_eq_sSup_shiftedBlockSum {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    maxBlockSum x r n = sSup (Set.range (shiftedBlockSum x hx r n)) := by
  rw [funext (shiftedBlockSum_eq_blockSum_sub_zero hx r hn),
    range_blockSum_eq (injective_sub_zero hx), ← maxBlockSum_def, maxBlockSum_sub_const]

/-- `minBlockSum x r n` equals the infimum of `shiftedBlockSum x hx r n` for `1 ≤ n`. -/
theorem minBlockSum_eq_sInf_shiftedBlockSum {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    minBlockSum x r n = sInf (Set.range (shiftedBlockSum x hx r n)) := by
  rw [funext (shiftedBlockSum_eq_blockSum_sub_zero hx r hn),
    range_blockSum_eq (injective_sub_zero hx), ← minBlockSum_def, minBlockSum_sub_const]

/-- Every `shiftedBlockSum` is at most `maxBlockSum x r n` for `1 ≤ n`. -/
theorem shiftedBlockSum_le_maxBlockSum {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    (r : ℕ) {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    shiftedBlockSum x hx r n i ≤ maxBlockSum x r n := by
  rw [shiftedBlockSum_eq_blockSum_sub_zero hx r hn, ← maxBlockSum_sub_const x (x 0) r n]
  exact blockSum_le_maxBlockSum (injective_sub_zero hx) r n i

/-- `minBlockSum x r n` is at most every `shiftedBlockSum` for `1 ≤ n`. -/
theorem minBlockSum_le_shiftedBlockSum {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    (r : ℕ) {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    minBlockSum x r n ≤ shiftedBlockSum x hx r n i := by
  rw [shiftedBlockSum_eq_blockSum_sub_zero hx r hn, ← minBlockSum_sub_const x (x 0) r n]
  exact minBlockSum_le_blockSum (injective_sub_zero hx) r n i

/-- For `1 ≤ n`, some index attains `maxBlockSum x r n` via `shiftedBlockSum`. -/
theorem exists_shiftedBlockSum_eq_maxBlockSum {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ i : Fin n, shiftedBlockSum x hx r n i = maxBlockSum x r n := by
  obtain ⟨i, hi⟩ := exists_blockSum_eq_maxBlockSum (injective_sub_zero hx) r hn
  exact ⟨i, by rw [shiftedBlockSum_eq_blockSum_sub_zero hx r hn, hi, maxBlockSum_sub_const]⟩

/-- For `1 ≤ n`, some index attains `minBlockSum x r n` via `shiftedBlockSum`. -/
theorem exists_shiftedBlockSum_eq_minBlockSum {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ i : Fin n, shiftedBlockSum x hx r n i = minBlockSum x r n := by
  obtain ⟨i, hi⟩ := exists_blockSum_eq_minBlockSum (injective_sub_zero hx) r hn
  exact ⟨i, by rw [shiftedBlockSum_eq_blockSum_sub_zero hx r hn, hi, minBlockSum_sub_const]⟩

/-- Every anchored interval `shiftedInterval x hx n i` is nonempty. -/
theorem shiftedInterval_nonempty {x : ℕ → UnitAddCircle} (hx : Function.Injective x) {n : ℕ}
    (i : Fin n) : (shiftedInterval x hx n i).Nonempty :=
  Set.nonempty_Ico.mpr (strictMono_shiftedEndpoint hx n Fin.castSucc_lt_succ)

/-- Distinct anchored intervals at time `n` are pairwise disjoint. -/
theorem pairwise_disjoint_shiftedInterval {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    (n : ℕ) :
    Pairwise (fun i j : Fin n ↦
      Disjoint (shiftedInterval x hx n i) (shiftedInterval x hx n j)) := by
  intro i j hij
  rw [Set.disjoint_left]; intro y hyi hyj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · linarith [hyi.2, hyj.1,
      (strictMono_shiftedEndpoint hx n).monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
  · linarith [hyj.2, hyi.1,
      (strictMono_shiftedEndpoint hx n).monotone (Fin.succ_le_castSucc_iff.mpr hgt)]

private theorem iUnion_Ico_fin_eq {m : ℕ} (f : Fin (m + 1) → ℝ) (hf : Monotone f) :
    (⋃ i : Fin m, Set.Ico (f i.castSucc) (f i.succ)) = Set.Ico (f 0) (f (Fin.last m)) := by
  induction m with
  | zero => ext y; simp
  | succ m ih =>
    have hsplit : (⋃ i : Fin (m + 1), Set.Ico (f i.castSucc) (f i.succ)) =
        (⋃ i : Fin m, Set.Ico (f i.castSucc.castSucc) (f i.succ.castSucc)) ∪
          Set.Ico (f (Fin.last m).castSucc) (f (Fin.last m).succ) := by
      ext y; simp only [Set.mem_iUnion, Set.mem_union]
      refine ⟨?_, fun h ↦ h.elim
        (fun ⟨j, hj⟩ ↦ ⟨j.castSucc, by simpa [Fin.castSucc_succ] using hj⟩)
        (fun hlast ↦ ⟨Fin.last m, hlast⟩)⟩
      rintro ⟨i, hi⟩
      by_cases hlt : i.val < m
      · refine Or.inl ⟨⟨i.val, hlt⟩, ?_⟩
        have h1 : (⟨i.val, hlt⟩ : Fin m).castSucc = i := by ext; rfl
        have h2 : (⟨i.val, hlt⟩ : Fin m).succ.castSucc = i.succ := by ext; rfl
        rwa [h1, h2]
      · have hi_last : i = Fin.last m := by ext; dsimp; omega
        exact Or.inr (hi_last ▸ hi)
    rw [hsplit, ih (fun j ↦ f j.castSucc) (fun a b hab ↦ hf (Fin.castSucc_le_castSucc_iff.mpr hab)),
      Fin.castSucc_zero, Fin.succ_last]
    exact Set.Ico_union_Ico_eq_Ico (hf (Fin.zero_le _)) (hf (Fin.le_last _))

/-- For `1 ≤ n`, the anchored intervals `shiftedInterval x hx n i` partition `[0, 1)`. -/
theorem iUnion_shiftedInterval_eq_Ico {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {n : ℕ} (hn : 1 ≤ n) :
    (⋃ i : Fin n, shiftedInterval x hx n i) = Set.Ico (0 : ℝ) 1 := by
  simp_rw [shiftedInterval_def]
  rw [iUnion_Ico_fin_eq _ (strictMono_shiftedEndpoint hx n).monotone,
    shiftedEndpoint_zero hx hn, shiftedEndpoint_last]

/-- For `1 ≤ n`, every `y ∈ [0, 1)` belongs to a unique `shiftedInterval x hx n i`. -/
theorem existsUnique_mem_shiftedInterval {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    ∃! i : Fin n, y ∈ shiftedInterval x hx n i := by
  have hmem : y ∈ ⋃ i : Fin n, shiftedInterval x hx n i := by
    rwa [iUnion_shiftedInterval_eq_Ico hx hn]
  rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
  exact ⟨i, hi, fun j hj ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (pairwise_disjoint_shiftedInterval hx n hne) hj hi⟩

/-- The unique index `s : Fin n` at time `n ≥ 1` whose interval contains `shiftedPt x n`. -/
def splitIdx (x : ℕ → UnitAddCircle) (hx : Function.Injective x) (n : ℕ) (hn : 1 ≤ n) : Fin n :=
  Classical.choose (existsUnique_mem_shiftedInterval hx hn (shiftedPt_mem_Ico x n))

/-- The newly inserted point `shiftedPt x n` belongs to `shiftedInterval x hx n (splitIdx ...)`. -/
theorem shiftedPt_mem_shiftedInterval_splitIdx {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {n : ℕ} (hn : 1 ≤ n) :
    shiftedPt x n ∈ shiftedInterval x hx n (splitIdx x hx n hn) :=
  (Classical.choose_spec (existsUnique_mem_shiftedInterval hx hn (shiftedPt_mem_Ico x n))).1

/-- Characterization of `splitIdx` by membership of `shiftedPt x n`. -/
theorem eq_splitIdx_of_mem {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {n : ℕ} (hn : 1 ≤ n) {i : Fin n} (hi : shiftedPt x n ∈ shiftedInterval x hx n i) :
    i = splitIdx x hx n hn :=
  (Classical.choose_spec (existsUnique_mem_shiftedInterval hx hn (shiftedPt_mem_Ico x n))).2 i hi

/-- `shiftedPt x n` lies strictly inside `shiftedInterval x hx n (splitIdx x hx n hn)`. -/
theorem shiftedEndpoint_lt_shiftedPt_and_lt {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {n : ℕ} (hn : 1 ≤ n) :
    shiftedEndpoint x hx n (splitIdx x hx n hn).castSucc < shiftedPt x n ∧
      shiftedPt x n < shiftedEndpoint x hx n (splitIdx x hx n hn).succ := by
  have hmem := shiftedPt_mem_shiftedInterval_splitIdx hx hn
  refine ⟨lt_of_le_of_ne hmem.1 fun heq ↦ ?_, hmem.2⟩
  rcases Finset.mem_image.mp (heq ▸ shiftedEndpoint_castSucc_mem_image hx (splitIdx x hx n hn)) with
    ⟨m, hm, hm_eq⟩
  exact (Nat.ne_of_lt (Finset.mem_range.mp hm)) (injective_shiftedPt hx hm_eq)

/-- Explicit formula for all endpoints at step `n + 1` in terms of step `n` and `splitIdx`. -/
theorem shiftedEndpoint_succ_step {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 2)) :
    shiftedEndpoint x hx (n + 1) j =
      if hlt : j.val ≤ (splitIdx x hx n hn).val then
        shiftedEndpoint x hx n
          ⟨j.val, Nat.lt_succ_of_lt (lt_of_le_of_lt hlt (splitIdx x hx n hn).isLt)⟩
      else if j.val = (splitIdx x hx n hn).val + 1 then shiftedPt x n
      else shiftedEndpoint x hx n ⟨j.val - 1, Nat.sub_lt_right_of_lt_add (by omega) j.isLt⟩ := by
  let s := splitIdx x hx n hn
  have hbounds := shiftedEndpoint_lt_shiftedPt_and_lt hx hn
  let g : Fin (n + 1) → ℝ := fun k ↦
    if hlt : k.val ≤ s.val then
      shiftedEndpoint x hx n ⟨k.val, Nat.lt_succ_of_lt (lt_of_le_of_lt hlt s.isLt)⟩
    else if k.val = s.val + 1 then shiftedPt x n
    else shiftedEndpoint x hx n ⟨k.val - 1, by omega⟩
  have hg_mem : ∀ k : Fin (n + 1),
      g k ∈ icoFinset (prefixFinset (fun m ↦ x m - x 0) (n + 1)) := fun k ↦ by
    rw [icoFinset_prefixFinset_sub_zero, Finset.range_add_one, Finset.image_insert]
    dsimp [g]; split_ifs with h1 h2
    · exact Finset.mem_insert_of_mem
        (shiftedEndpoint_castSucc_mem_image hx ⟨k.val, lt_of_le_of_lt h1 s.isLt⟩)
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (shiftedEndpoint_castSucc_mem_image hx ⟨k.val - 1, by omega⟩)
  have hg_mono : StrictMono g := fun a b hab ↦ by
    dsimp [g]; split_ifs with ha1 ha2 hb1 hb2 hb2' hb1' hb2''
    · exact strictMono_shiftedEndpoint hx n (by change a.val < b.val; exact hab)
    · have hale : (⟨a.val, Nat.lt_succ_of_lt (lt_of_le_of_lt ha1 s.isLt)⟩ : Fin (n + 1)) ≤
          s.castSucc := ha1
      exact ((strictMono_shiftedEndpoint hx n).monotone hale).trans_lt hbounds.1
    · exact strictMono_shiftedEndpoint hx n (by change a.val < b.val - 1; omega)
    · omega
    · omega
    · have hsle : s.succ ≤ (⟨b.val - 1, by omega⟩ : Fin (n + 1)) := by
        change s.val + 1 ≤ b.val - 1; omega
      exact hbounds.2.trans_le ((strictMono_shiftedEndpoint hx n).monotone hsle)
    · omega
    · omega
    · exact strictMono_shiftedEndpoint hx n (by change a.val - 1 < b.val - 1; omega)
  have hcard_p : (prefixFinset (fun m ↦ x m - x 0) (n + 1)).card = n + 1 :=
    card_prefixFinset (injective_sub_zero hx) (n + 1)
  have hcard_s : (icoFinset (prefixFinset (fun m ↦ x m - x 0) (n + 1))).card = n + 1 :=
    (card_icoFinset _).trans hcard_p
  have hg_eq := Finset.orderEmbOfFin_unique hcard_s hg_mem hg_mono
  by_cases hj : j.val < n + 1
  · rw [shiftedEndpoint_of_lt hx hj, sortedFinsetPt_eq_orderEmb]
    have hcongr :
        (icoFinset (prefixFinset (fun m ↦ x m - x 0) (n + 1))).orderEmbOfFin
          (card_icoFinset _) ((finCongr hcard_p).symm ⟨j.val, hj⟩) =
        (icoFinset (prefixFinset (fun m ↦ x m - x 0) (n + 1))).orderEmbOfFin
          hcard_s ⟨j.val, hj⟩ := by simp [Finset.orderEmbOfFin_apply]
    rw [hcongr, ← hg_eq]
  · have hj_eq : j = Fin.last (n + 1) := by ext; dsimp; omega
    have := s.isLt
    have hnot1 : ¬ j.val ≤ s.val := by omega
    have hnot2 : j.val ≠ s.val + 1 := by omega
    rw [hj_eq, shiftedEndpoint_last]
    split_ifs with h1 h2
    · exact (hnot1 (hj_eq ▸ h1)).elim
    · exact (hnot2 (hj_eq ▸ h2)).elim
    · have hlast : (⟨(Fin.last (n + 1)).val - 1,
          Nat.sub_lt_right_of_lt_add (by omega) (Fin.last (n + 1)).isLt⟩ : Fin (n + 1)) =
          Fin.last n := by ext; simp
      rw [hlast, shiftedEndpoint_last]

private theorem shiftedEndpoint_succ_castSucc_le {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {n : ℕ} (hn : 1 ≤ n) {u : Fin (n + 1)} (hu : u.val ≤ (splitIdx x hx n hn).val) :
    shiftedEndpoint x hx (n + 1) u.castSucc = shiftedEndpoint x hx n u := by
  have hu' : u.castSucc.val ≤ (splitIdx x hx n hn).val := hu
  rw [shiftedEndpoint_succ_step hx hn, dite_eq_left_of_eq_true (eq_true hu')]; rfl

private theorem shiftedEndpoint_succ_eq_split {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {n : ℕ} (hn : 1 ≤ n) :
    shiftedEndpoint x hx (n + 1) (splitIdx x hx n hn).succ.castSucc = shiftedPt x n := by
  let s := splitIdx x hx n hn
  have hnot : ¬ s.succ.castSucc.val ≤ s.val := by simp [s]
  have heq : s.succ.castSucc.val = s.val + 1 := rfl
  rw [shiftedEndpoint_succ_step hx hn, dite_eq_right_of_eq_false (eq_false hnot), ite_eq_left heq]

private theorem shiftedEndpoint_succ_succ_ge {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {n : ℕ} (hn : 1 ≤ n) {u : Fin (n + 1)} (hu : (splitIdx x hx n hn).val + 1 ≤ u.val) :
    shiftedEndpoint x hx (n + 1) u.succ = shiftedEndpoint x hx n u := by
  let s := splitIdx x hx n hn
  have h1 : ¬ u.succ.val ≤ s.val := by change ¬ u.val + 1 ≤ s.val; omega
  have h2 : ¬ u.succ.val = s.val + 1 := by change ¬ u.val + 1 = s.val + 1; omega
  rw [shiftedEndpoint_succ_step hx hn, dite_eq_right_of_eq_false (eq_false h1), ite_eq_right h2]
  congr 1

/-- Left sub-interval created at `s.castSucc` when splitting `s = splitIdx x hx n hn`. -/
theorem shiftedInterval_succ_castSucc_splitIdx {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {n : ℕ} (hn : 1 ≤ n) :
    shiftedInterval x hx (n + 1) (splitIdx x hx n hn).castSucc =
      Set.Ico (shiftedEndpoint x hx n (splitIdx x hx n hn).castSucc) (shiftedPt x n) := by
  rw [shiftedInterval_def,
    shiftedEndpoint_succ_castSucc_le hx hn (u := (splitIdx x hx n hn).castSucc) le_rfl]
  have heq : (splitIdx x hx n hn).castSucc.succ = (splitIdx x hx n hn).succ.castSucc := by ext; rfl
  rw [heq, shiftedEndpoint_succ_eq_split hx hn]

/-- Right sub-interval created at `s.succ` when splitting `s = splitIdx x hx n hn`. -/
theorem shiftedInterval_succ_succ_splitIdx {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {n : ℕ} (hn : 1 ≤ n) :
    shiftedInterval x hx (n + 1) (splitIdx x hx n hn).succ =
      Set.Ico (shiftedPt x n) (shiftedEndpoint x hx n (splitIdx x hx n hn).succ) := by
  rw [shiftedInterval_def, shiftedEndpoint_succ_eq_split hx hn,
    shiftedEndpoint_succ_succ_ge hx hn (u := (splitIdx x hx n hn).succ) le_rfl]

/-- The split interval at step `n` is the union of its two children at step `n + 1`. -/
theorem shiftedInterval_splitIdx_eq_union {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {n : ℕ} (hn : 1 ≤ n) :
    shiftedInterval x hx n (splitIdx x hx n hn) =
      shiftedInterval x hx (n + 1) (splitIdx x hx n hn).castSucc ∪
        shiftedInterval x hx (n + 1) (splitIdx x hx n hn).succ := by
  have hbounds := shiftedEndpoint_lt_shiftedPt_and_lt hx hn
  rw [shiftedInterval_succ_castSucc_splitIdx hx hn, shiftedInterval_succ_succ_splitIdx hx hn,
    shiftedInterval_def, Set.Ico_union_Ico_eq_Ico hbounds.1.le hbounds.2.le]

/-- The gap length of the split interval equals the sum of its two child gap lengths. -/
theorem shiftedGap_splitIdx_eq_add {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {n : ℕ} (hn : 1 ≤ n) :
    shiftedGap x hx n (splitIdx x hx n hn) =
      shiftedGap x hx (n + 1) (splitIdx x hx n hn).castSucc +
        shiftedGap x hx (n + 1) (splitIdx x hx n hn).succ := by
  have heq : (splitIdx x hx n hn).castSucc.succ = (splitIdx x hx n hn).succ.castSucc := by ext; rfl
  rw [shiftedGap_def, shiftedGap_def, shiftedGap_def, heq,
    shiftedEndpoint_succ_castSucc_le hx hn (u := (splitIdx x hx n hn).castSucc) le_rfl,
    shiftedEndpoint_succ_eq_split hx hn,
    shiftedEndpoint_succ_succ_ge hx hn (u := (splitIdx x hx n hn).succ) le_rfl]
  ring

/-- Any interval strictly to the left of `splitIdx` is preserved unchanged at `i.castSucc`. -/
theorem shiftedInterval_succ_castSucc_of_lt {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {n : ℕ} (hn : 1 ≤ n) {i : Fin n} (hi : i < splitIdx x hx n hn) :
    shiftedInterval x hx (n + 1) i.castSucc = shiftedInterval x hx n i := by
  have heq : i.castSucc.succ = i.succ.castSucc := by ext; rfl
  have h1 : i.castSucc.val ≤ (splitIdx x hx n hn).val := le_of_lt hi
  have h2 : i.succ.val ≤ (splitIdx x hx n hn).val := hi
  rw [shiftedInterval_def, shiftedInterval_def, heq,
    shiftedEndpoint_succ_castSucc_le hx hn h1, shiftedEndpoint_succ_castSucc_le hx hn h2]

/-- Any gap strictly to the left of `splitIdx` is preserved unchanged at `i.castSucc`. -/
theorem shiftedGap_succ_castSucc_of_lt {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {n : ℕ} (hn : 1 ≤ n) {i : Fin n} (hi : i < splitIdx x hx n hn) :
    shiftedGap x hx (n + 1) i.castSucc = shiftedGap x hx n i := by
  have heq : i.castSucc.succ = i.succ.castSucc := by ext; rfl
  have h1 : i.castSucc.val ≤ (splitIdx x hx n hn).val := le_of_lt hi
  have h2 : i.succ.val ≤ (splitIdx x hx n hn).val := hi
  rw [shiftedGap_def, shiftedGap_def, heq,
    shiftedEndpoint_succ_castSucc_le hx hn h2, shiftedEndpoint_succ_castSucc_le hx hn h1]

/-- Any interval strictly to the right of `splitIdx` is preserved unchanged at `i.succ`. -/
theorem shiftedInterval_succ_succ_of_gt {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {n : ℕ} (hn : 1 ≤ n) {i : Fin n} (hi : splitIdx x hx n hn < i) :
    shiftedInterval x hx (n + 1) i.succ = shiftedInterval x hx n i := by
  have heq : i.succ.castSucc = i.castSucc.succ := by ext; rfl
  have h1 : (splitIdx x hx n hn).val + 1 ≤ i.castSucc.val := hi
  have h2 : (splitIdx x hx n hn).val + 1 ≤ i.succ.val := le_trans h1 (Nat.le_succ _)
  rw [shiftedInterval_def, shiftedInterval_def, heq,
    shiftedEndpoint_succ_succ_ge hx hn h1, shiftedEndpoint_succ_succ_ge hx hn h2]

/-- Any gap strictly to the right of `splitIdx` is preserved unchanged at `i.succ`. -/
theorem shiftedGap_succ_succ_of_gt {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {n : ℕ} (hn : 1 ≤ n) {i : Fin n} (hi : splitIdx x hx n hn < i) :
    shiftedGap x hx (n + 1) i.succ = shiftedGap x hx n i := by
  have heq : i.succ.castSucc = i.castSucc.succ := by ext; rfl
  have h1 : (splitIdx x hx n hn).val + 1 ≤ i.castSucc.val := hi
  have h2 : (splitIdx x hx n hn).val + 1 ≤ i.succ.val := le_trans h1 (Nat.le_succ _)
  rw [shiftedGap_def, shiftedGap_def, heq,
    shiftedEndpoint_succ_succ_ge hx hn h2, shiftedEndpoint_succ_succ_ge hx hn h1]

/-! #### Multi-Step Interval Refinement and Ancestor Tracking -/

private theorem shiftedEndpoint_mem_endpoints_of_le {x : ℕ → UnitAddCircle}
    (hx : Function.Injective x) {N k : ℕ} (hNk : N ≤ k) (i : Fin (N + 1)) :
    ∃ j : Fin (k + 1), shiftedEndpoint x hx k j = shiftedEndpoint x hx N i := by
  by_cases hi : i.val < N
  · have hi_eq : (⟨i.val, hi⟩ : Fin N).castSucc = i := by ext; rfl
    rcases Finset.mem_image.mp (shiftedEndpoint_castSucc_mem_image hx ⟨i.val, hi⟩) with
      ⟨m, hm, hm_eq⟩
    obtain ⟨j, hj⟩ := mem_range_shiftedEndpoint_castSucc_of_lt hx
      ((Finset.mem_range.mp hm).trans_le hNk)
    exact ⟨j.castSucc, by rw [hj, hm_eq, hi_eq]⟩
  · have hi_eq : i = Fin.last N := by ext; dsimp; omega
    exact ⟨Fin.last k, by rw [hi_eq, shiftedEndpoint_last, shiftedEndpoint_last]⟩

/-- For `1 ≤ N ≤ k`, every interval at time `k` is contained in a unique interval at time `N`. -/
theorem existsUnique_shiftedInterval_subset {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {N k : ℕ} (hN : 1 ≤ N) (hNk : N ≤ k) (j : Fin k) :
    ∃! I : Fin N, shiftedInterval x hx k j ⊆ shiftedInterval x hx N I := by
  have hk1 : 1 ≤ k := hN.trans hNk
  have ha_mem : shiftedEndpoint x hx k j.castSucc ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by rw [← shiftedEndpoint_zero hx hk1]
        exact (strictMono_shiftedEndpoint hx k).monotone (Fin.zero_le _),
     by rw [← shiftedEndpoint_last x hx k]
        exact strictMono_shiftedEndpoint hx k (Fin.castSucc_lt_last j)⟩
  obtain ⟨I, hI_mem, hI_uniq⟩ := existsUnique_mem_shiftedInterval hx hN ha_mem
  refine ⟨I, ?_, fun I' hI' ↦ hI_uniq I' (hI' ⟨le_rfl,
    strictMono_shiftedEndpoint hx k Fin.castSucc_lt_succ⟩)⟩
  obtain ⟨u, hu⟩ := shiftedEndpoint_mem_endpoints_of_le hx hNk I.succ
  have hj_lt_u : j.castSucc < u := not_le.mp fun hnot ↦ by
    have hle := (strictMono_shiftedEndpoint hx k).monotone hnot
    rw [hu] at hle; linarith [hI_mem.2]
  have hend_le : shiftedEndpoint x hx k j.succ ≤ shiftedEndpoint x hx N I.succ := by
    rw [← hu]; exact (strictMono_shiftedEndpoint hx k).monotone hj_lt_u
  exact fun y hy ↦ ⟨hI_mem.1.trans hy.1, hy.2.trans_le hend_le⟩

/-- The unique ancestor index `I : Fin N` whose interval at time `N` contains
`shiftedInterval x hx k j`. -/
def ancestorIdx (x : ℕ → UnitAddCircle) (hx : Function.Injective x) {N k : ℕ}
    (hN : 1 ≤ N) (hNk : N ≤ k) (j : Fin k) : Fin N :=
  Classical.choose (existsUnique_shiftedInterval_subset hx hN hNk j)

/-- `shiftedInterval x hx k j` is contained in its ancestor interval at time `N`. -/
theorem shiftedInterval_subset_ancestorIdx {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {N k : ℕ} (hN : 1 ≤ N) (hNk : N ≤ k) (j : Fin k) :
    shiftedInterval x hx k j ⊆ shiftedInterval x hx N (ancestorIdx x hx hN hNk j) :=
  (Classical.choose_spec (existsUnique_shiftedInterval_subset hx hN hNk j)).1

/-- Uniqueness characterization of `ancestorIdx`. -/
theorem eq_ancestorIdx_of_subset {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {N k : ℕ} (hN : 1 ≤ N) (hNk : N ≤ k) {j : Fin k} {I : Fin N}
    (hsub : shiftedInterval x hx k j ⊆ shiftedInterval x hx N I) :
    I = ancestorIdx x hx hN hNk j :=
  (Classical.choose_spec (existsUnique_shiftedInterval_subset hx hN hNk j)).2 I hsub

/-- Transitivity of `ancestorIdx` across `N ≤ m ≤ k`. -/
theorem ancestorIdx_trans {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {N m k : ℕ} (hN : 1 ≤ N) (hNm : N ≤ m) (hmk : m ≤ k) (j : Fin k) :
    ancestorIdx x hx hN (hNm.trans hmk) j =
      ancestorIdx x hx hN hNm (ancestorIdx x hx (hN.trans hNm) hmk j) :=
  (eq_ancestorIdx_of_subset hx hN (hNm.trans hmk)
    ((shiftedInterval_subset_ancestorIdx hx (hN.trans hNm) hmk j).trans
      (shiftedInterval_subset_ancestorIdx hx hN hNm _))).symm

/-- Any interval at time `N` untouched by points inserted during `[N, k)` survives intact as a
unique interval at time `k`, with the same interval and gap length. -/
theorem existsUnique_intact_shiftedInterval_of_disjoint {x : ℕ → UnitAddCircle}
    (hx : Function.Injective x) {N k : ℕ} (hNk : N ≤ k) (I : Fin N)
    (huntouched : ∀ t ∈ Finset.Ico N k, shiftedPt x t ∉ shiftedInterval x hx N I) :
    ∃! j : Fin k, shiftedInterval x hx k j = shiftedInterval x hx N I := by
  obtain ⟨u, hu⟩ := shiftedEndpoint_mem_endpoints_of_le hx hNk I.castSucc
  have hu_lt_one : shiftedEndpoint x hx k u < 1 := by
    rw [hu, ← shiftedEndpoint_last x hx N]
    exact strictMono_shiftedEndpoint hx N (Fin.castSucc_lt_last I)
  have hu_lt_k : u.val < k := by
    by_contra hge
    have hu_last : u = Fin.last k := by ext; dsimp; omega
    rw [hu_last, shiftedEndpoint_last] at hu_lt_one
    exact lt_irrefl 1 hu_lt_one
  let j : Fin k := ⟨u.val, hu_lt_k⟩
  have hucast : j.castSucc = u := rfl
  obtain ⟨v, hv⟩ := shiftedEndpoint_mem_endpoints_of_le hx hNk I.succ
  have hu_lt_v : u < v := not_le.mp fun hnot ↦ by
    have hle := (strictMono_shiftedEndpoint hx k).monotone hnot
    rw [hu, hv] at hle
    exact (not_le_of_gt (strictMono_shiftedEndpoint hx N Fin.castSucc_lt_succ)) hle
  have hjsucc_eq_v : j.succ = v := by
    by_contra hne
    have hlt : j.succ < v := lt_of_le_of_ne hu_lt_v hne
    have hsucc_lt_k : j.succ.val < k := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ v.isLt)
    rcases Finset.mem_image.mp (shiftedEndpoint_castSucc_mem_image hx ⟨j.succ.val, hsucc_lt_k⟩) with
      ⟨t, ht_range, ht_eq⟩
    have ht_lt_k : t < k := Finset.mem_range.mp ht_range
    have hjsucc_eq : (⟨j.succ.val, hsucc_lt_k⟩ : Fin k).castSucc = j.succ := by ext; rfl
    have ht_in_I : shiftedPt x t ∈ shiftedInterval x hx N I := by
      rw [ht_eq, hjsucc_eq, shiftedInterval_def, ← hu, ← hv, ← hucast]
      exact ⟨(strictMono_shiftedEndpoint hx k Fin.castSucc_lt_succ).le,
        strictMono_shiftedEndpoint hx k hlt⟩
    by_cases htN : t < N
    · obtain ⟨w, hw⟩ := mem_range_shiftedEndpoint_castSucc_of_lt hx htN
      rcases lt_or_ge I w with hIw | hwI
      · have hend := (strictMono_shiftedEndpoint hx N).monotone (Fin.succ_le_castSucc_iff.mpr hIw)
        rw [hw] at hend; linarith [ht_in_I.2]
      · have hend := (strictMono_shiftedEndpoint hx N).monotone
          (Fin.castSucc_le_castSucc_iff.mpr hwI)
        have hstrict : shiftedEndpoint x hx N I.castSucc < shiftedPt x t := by
          rw [ht_eq, hjsucc_eq, ← hu, ← hucast]
          exact strictMono_shiftedEndpoint hx k Fin.castSucc_lt_succ
        rw [hw] at hend; linarith
    · exact huntouched t (Finset.mem_Ico.mpr ⟨not_lt.mp htN, ht_lt_k⟩) ht_in_I
  have hj_eq : shiftedInterval x hx k j = shiftedInterval x hx N I := by
    rw [shiftedInterval_def, shiftedInterval_def, hucast, hu, hjsucc_eq_v, hv]
  refine ⟨j, hj_eq, fun j' hj' ↦ by_contra fun hne ↦ ?_⟩
  obtain ⟨y, hy⟩ := shiftedInterval_nonempty hx I
  exact Set.disjoint_left.mp (pairwise_disjoint_shiftedInterval hx k hne) (hj' ▸ hy) (hj_eq ▸ hy)

/-- When `shiftedInterval x hx k j = shiftedInterval x hx N I`, their gap lengths are equal. -/
theorem shiftedGap_eq_of_shiftedInterval_eq {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {N k : ℕ} {j : Fin k} {I : Fin N}
    (heq : shiftedInterval x hx k j = shiftedInterval x hx N I) :
    shiftedGap x hx k j = shiftedGap x hx N I := by
  rw [shiftedInterval_def, shiftedInterval_def] at heq
  have h1 := congrArg sInf heq
  have h2 := congrArg sSup heq
  rw [csInf_Ico (strictMono_shiftedEndpoint hx k Fin.castSucc_lt_succ),
    csInf_Ico (strictMono_shiftedEndpoint hx N Fin.castSucc_lt_succ)] at h1
  rw [csSup_Ico (strictMono_shiftedEndpoint hx k Fin.castSucc_lt_succ),
    csSup_Ico (strictMono_shiftedEndpoint hx N Fin.castSucc_lt_succ)] at h2
  rw [shiftedGap_def, shiftedGap_def, h1, h2]

/-- If two cyclically adjacent intervals `I` and `(I + 1) mod N` at time `N` both survive intact
at indices `j₁, j₂ : Fin k` at time `k ≥ N`, then `j₂.val = (j₁.val + 1) % k`. -/
theorem intact_cyclic_succ_of_shiftedInterval_eq {x : ℕ → UnitAddCircle}
    (hx : Function.Injective x) {N k : ℕ} (hN : 1 ≤ N) (hNk : N ≤ k)
    {I : Fin N} {j₁ j₂ : Fin k}
    (hj₁ : shiftedInterval x hx k j₁ = shiftedInterval x hx N I)
    (hj₂ : shiftedInterval x hx k j₂ =
      shiftedInterval x hx N ⟨(I.val + 1) % N, Nat.mod_lt _ hN⟩) :
    j₂.val = (j₁.val + 1) % k := by
  have hk1 : 1 ≤ k := hN.trans hNk
  have rend_eq : ∀ {m : ℕ} (u : Fin m),
      sSup (shiftedInterval x hx m u) = shiftedEndpoint x hx m u.succ := fun u ↦
    csSup_Ico (strictMono_shiftedEndpoint hx _ Fin.castSucc_lt_succ)
  have lend_eq : ∀ {m : ℕ} (u : Fin m),
      sInf (shiftedInterval x hx m u) = shiftedEndpoint x hx m u.castSucc := fun u ↦
    csInf_Ico (strictMono_shiftedEndpoint hx _ Fin.castSucc_lt_succ)
  have h1_sup : shiftedEndpoint x hx k j₁.succ = shiftedEndpoint x hx N I.succ := by
    rw [← rend_eq, ← rend_eq, hj₁]
  have h2_inf : shiftedEndpoint x hx k j₂.castSucc =
      shiftedEndpoint x hx N (⟨(I.val + 1) % N, Nat.mod_lt _ hN⟩ : Fin N).castSucc := by
    rw [← lend_eq, ← lend_eq, hj₂]
  by_cases hI1 : I.val + 1 < N
  · have hI_eq : (⟨(I.val + 1) % N, Nat.mod_lt _ hN⟩ : Fin N).castSucc = I.succ := by
      ext; exact Nat.mod_eq_of_lt hI1
    have hfin : j₂.castSucc = j₁.succ :=
      (strictMono_shiftedEndpoint hx k).injective (by rw [h2_inf, hI_eq, ← h1_sup])
    have hval : j₂.val = j₁.val + 1 := congrArg Fin.val hfin
    rw [hval, Nat.mod_eq_of_lt (hval ▸ j₂.isLt)]
  · have hI_last : I.val + 1 = N := by omega
    have hI_succ : I.succ = Fin.last N := by ext; exact hI_last
    have hI_next0 : (⟨(I.val + 1) % N, Nat.mod_lt _ hN⟩ : Fin N).castSucc = 0 := by
      ext; dsimp; rw [hI_last, Nat.mod_self]
    have hj1_last : j₁.succ = Fin.last k := (strictMono_shiftedEndpoint hx k).injective
      (by rw [h1_sup, hI_succ, shiftedEndpoint_last, shiftedEndpoint_last])
    have hj2_zero : j₂.castSucc = 0 := (strictMono_shiftedEndpoint hx k).injective
      (by rw [h2_inf, hI_next0, shiftedEndpoint_zero hx hN, shiftedEndpoint_zero hx hk1])
    have hj1_val : j₁.val + 1 = k := congrArg Fin.val hj1_last
    have hj2_val : j₂.val = 0 := congrArg Fin.val hj2_zero
    rw [hj2_val, hj1_val, Nat.mod_self]

/-! ### Section 2 Results: Block-Sum Monotonicity, Merged Window Bound, and Average Estimates -/

/-- Periodic fiber-merge map defined recursively by `0 ↦ 0` and jumping by `0` when
`m % (n + 1) = 0` (merging the two sub-intervals `0` and `1` mod `n + 1` of the split gap)
and by `1` otherwise. -/
private def periodicMerge (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => periodicMerge n m + if m % (n + 1) = 0 then 0 else 1

private theorem periodicMerge_add_le (n a d : ℕ) :
    periodicMerge n (a + d) ≤ periodicMerge n a + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : a + (d + 1) = (a + d) + 1 := by omega
    rw [h1, periodicMerge]; split_ifs <;> omega

private theorem periodicMerge_add_period (n m : ℕ) :
    periodicMerge n (m + (n + 1)) = periodicMerge n m + n := by
  induction m with
  | zero =>
    have haux : ∀ k ≤ n, periodicMerge n (k + 1) = k := fun k hk ↦ by
      induction k with
      | zero => simp [periodicMerge]
      | succ k ihk =>
        have hmod : (k + 1) % (n + 1) ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        change periodicMerge n (k + 1) + (if (k + 1) % (n + 1) = 0 then 0 else 1) = k + 1
        rw [ihk (le_of_lt hk), ite_eq_right hmod]
    rw [Nat.zero_add, haux n le_rfl]; simp [periodicMerge]
  | succ m ih =>
    have h1 : m + 1 + (n + 1) = (m + (n + 1)) + 1 := by omega
    have hmod : (m + (n + 1)) % (n + 1) = m % (n + 1) := Nat.add_mod_right m (n + 1)
    rw [h1]
    change periodicMerge n (m + (n + 1)) + (if (m + (n + 1)) % (n + 1) = 0 then 0 else 1) =
      (periodicMerge n m + if m % (n + 1) = 0 then 0 else 1) + n
    rw [ih, hmod]; split_ifs <;> omega

private theorem periodicMerge_mul_period (n r : ℕ) :
    periodicMerge n (r * (n + 1)) = r * n := by
  induction r with
  | zero => simp [periodicMerge]
  | succ r ih =>
    have h1 : (r + 1) * (n + 1) = r * (n + 1) + (n + 1) := by ring
    rw [h1, periodicMerge_add_period, ih]; ring

private theorem periodicMerge_mod_eq {n m : ℕ} (hn : 1 ≤ n) :
    periodicMerge n m % n = m % (n + 1) - 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [periodicMerge]
    have hm_lt : m % (n + 1) < n + 1 := Nat.mod_lt m (Nat.succ_pos n)
    by_cases hm0 : m % (n + 1) = 0
    · have hm1 : (m + 1) % (n + 1) = 1 := by
        rw [← Nat.mod_add_mod, hm0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      simp [hm0, hm1, ih]
    · by_cases hlast : m % (n + 1) = n
      · have hm1 : (m + 1) % (n + 1) = 0 := by
          rw [← Nat.mod_add_mod, hlast, Nat.mod_self]
        have hih : periodicMerge n m % n = n - 1 := by rw [ih, hlast]
        rw [ite_eq_right hm0, hm1, ← Nat.mod_add_mod, hih]
        have : n - 1 + 1 = n := by omega
        rw [this, Nat.mod_self]
      · have hlt' : m % (n + 1) + 1 < n + 1 := by omega
        have hm1 : (m + 1) % (n + 1) = m % (n + 1) + 1 := by
          rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hlt']
        rw [ite_eq_right hm0, hm1, ← Nat.mod_add_mod, ih]
        have hsub : m % (n + 1) - 1 + 1 = m % (n + 1) := by omega
        rw [hsub, Nat.mod_eq_of_lt (by omega)]; omega

private theorem shiftedGap_rot_splitIdx {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {n : ℕ} (hn : 1 ≤ n) (u : ℕ) (hu : u < n) :
    let s := splitIdx x hx n hn
    (u = 0 →
      shiftedGap x hx (n + 1) ⟨(s.val + 0) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ +
        shiftedGap x hx (n + 1) ⟨(s.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ =
      shiftedGap x hx n ⟨(s.val + 0) % n, Nat.mod_lt _ hn⟩) ∧
    (u ≠ 0 →
      shiftedGap x hx (n + 1) ⟨(s.val + (u + 1)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ =
      shiftedGap x hx n ⟨(s.val + u) % n, Nat.mod_lt _ hn⟩) := by
  intro s
  have hs_lt : s.val < n := s.isLt
  refine ⟨fun _ ↦ ?_, fun hune ↦ ?_⟩
  · have h0 : (⟨(s.val + 0) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) =
        s.castSucc := by ext; dsimp; exact Nat.mod_eq_of_lt (Nat.lt_succ_of_lt hs_lt)
    have h1 : (⟨(s.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) =
        s.succ := by ext; dsimp; exact Nat.mod_eq_of_lt (Nat.add_lt_add_right hs_lt 1)
    have hold0 : (⟨(s.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = s := by
      ext; dsimp; exact Nat.mod_eq_of_lt hs_lt
    rw [h0, h1, hold0, shiftedGap_splitIdx_eq_add hx hn]
  · by_cases hsum : s.val + u < n
    · have hnew_idx : (⟨(s.val + (u + 1)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ :
          Fin (n + 1)) = (⟨s.val + u, hsum⟩ : Fin n).succ := by
        ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hold_idx : (⟨(s.val + u) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨s.val + u, hsum⟩ := by
        ext; dsimp; exact Nat.mod_eq_of_lt hsum
      have hgt : s < ⟨s.val + u, hsum⟩ := by change s.val < s.val + u; omega
      rw [hnew_idx, hold_idx, shiftedGap_succ_succ_of_gt hx hn hgt]
    · have hsub_lt : s.val + u - n < s.val := by omega
      have hsub_n : s.val + u - n < n := hsub_lt.trans hs_lt
      have hnew_idx : (⟨(s.val + (u + 1)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ :
          Fin (n + 1)) = (⟨s.val + u - n, hsub_n⟩ : Fin n).castSucc := by
        ext; dsimp
        rw [mod_eq_sub_of_ge_of_lt_two (a := s.val + (u + 1)) (n := n + 1) (by omega) (by omega)]
        omega
      have hold_idx : (⟨(s.val + u) % n, Nat.mod_lt _ hn⟩ : Fin n) =
          ⟨s.val + u - n, hsub_n⟩ := by
        ext; dsimp; exact mod_eq_sub_of_ge_of_lt_two (by omega) (by omega)
      have hlt : (⟨s.val + u - n, hsub_n⟩ : Fin n) < s := hsub_lt
      rw [hnew_idx, hold_idx, shiftedGap_succ_castSucc_of_lt hx hn hlt]

private theorem periodicMerge_mono (n : ℕ) : Monotone (periodicMerge n) :=
  monotone_nat_of_le_succ fun m ↦ by dsimp [periodicMerge]; split_ifs <;> omega

private theorem shiftedGap_rot_pair {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {n : ℕ} (hn : 1 ≤ n) {a : ℕ} (ha0 : a % (n + 1) = 0) :
    let s := splitIdx x hx n hn
    shiftedGap x hx (n + 1) ⟨(s.val + a) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ +
      shiftedGap x hx (n + 1) ⟨(s.val + (a + 1)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ =
    shiftedGap x hx n ⟨(s.val + periodicMerge n a) % n, Nat.mod_lt _ hn⟩ := by
  intro s
  have hrel := (shiftedGap_rot_splitIdx hx hn 0 hn).1 rfl
  have hpm_mod : periodicMerge n a % n = 0 := by rw [periodicMerge_mod_eq hn, ha0]
  have ha1 : (a + 1) % (n + 1) = 1 := by
    rw [← Nat.mod_add_mod, ha0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  have h0 : shiftedGap x hx (n + 1) ⟨(s.val + a) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ =
      shiftedGap x hx (n + 1) ⟨(s.val + 0) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
    congr 1; ext; dsimp; rw [← Nat.add_mod_mod, ha0]; rfl
  have h1 : shiftedGap x hx (n + 1) ⟨(s.val + (a + 1)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ =
      shiftedGap x hx (n + 1) ⟨(s.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
    congr 1; ext; dsimp; rw [← Nat.add_mod_mod, ha1]
  have hold : shiftedGap x hx n ⟨(s.val + periodicMerge n a) % n, Nat.mod_lt _ hn⟩ =
      shiftedGap x hx n ⟨(s.val + 0) % n, Nat.mod_lt _ hn⟩ := by
    congr 1; ext; dsimp; rw [← Nat.add_mod_mod, hpm_mod]; rfl
  linarith

private theorem shiftedGap_rot_single_le {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    let s := splitIdx x hx n hn
    shiftedGap x hx (n + 1) ⟨(s.val + a) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ ≤
    shiftedGap x hx n ⟨(s.val + periodicMerge n a) % n, Nat.mod_lt _ hn⟩ := by
  intro s
  have ha_lt : a % (n + 1) < n + 1 := Nat.mod_lt a (Nat.succ_pos n)
  have hmod_pm := periodicMerge_mod_eq (m := a) hn
  rcases (by omega : a % (n + 1) = 0 ∨ a % (n + 1) = 1 ∨ 2 ≤ a % (n + 1)) with h0 | h1 | hge2
  · have hpair := shiftedGap_rot_pair hx hn h0
    have hpos1 := shiftedGap_pos hx ⟨(s.val + (a + 1)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
    linarith
  · have hrel := (shiftedGap_rot_splitIdx hx hn 0 hn).1 rfl
    have hpos0 := shiftedGap_pos hx ⟨(s.val + 0) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
    have hlhs : shiftedGap x hx (n + 1) ⟨(s.val + a) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ =
        shiftedGap x hx (n + 1) ⟨(s.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
      congr 1; ext; dsimp; rw [← Nat.add_mod_mod, h1]
    have hrhs : shiftedGap x hx n ⟨(s.val + periodicMerge n a) % n, Nat.mod_lt _ hn⟩ =
        shiftedGap x hx n ⟨(s.val + 0) % n, Nat.mod_lt _ hn⟩ := by
      congr 1; ext; dsimp; rw [← Nat.add_mod_mod, hmod_pm, h1]; rfl
    linarith
  · let u := a % (n + 1) - 1
    have hrel := (shiftedGap_rot_splitIdx hx hn u (by omega)).2 (by omega)
    have hu1 : u + 1 = a % (n + 1) := by omega
    have hlhs : shiftedGap x hx (n + 1) ⟨(s.val + a) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ =
        shiftedGap x hx (n + 1) ⟨(s.val + (u + 1)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
      congr 1; ext; dsimp; rw [← Nat.add_mod_mod, ← hu1]
    have hrhs : shiftedGap x hx n ⟨(s.val + periodicMerge n a) % n, Nat.mod_lt _ hn⟩ =
        shiftedGap x hx n ⟨(s.val + u) % n, Nat.mod_lt _ hn⟩ := by
      congr 1; ext; dsimp; rw [← Nat.add_mod_mod, hmod_pm]
    linarith

private theorem sum_range_add_one_left (f : ℕ → ℝ) (R : ℕ) :
    (∑ j ∈ Finset.range (1 + R), f j) = f 0 + ∑ j ∈ Finset.range R, f (1 + j) := by
  induction R with
  | zero => simp
  | succ R ih =>
    have h1 : 1 + (R + 1) = (1 + R) + 1 := by omega
    rw [h1, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

private theorem sum_range_shiftedGap_le_merged {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {n : ℕ} (hn : 1 ≤ n) :
    ∀ L a : ℕ, 1 ≤ L →
      let s := splitIdx x hx n hn
      let R := periodicMerge n (a + (L - 1)) + 1 - periodicMerge n a
      (∑ k ∈ Finset.range L,
        shiftedGap x hx (n + 1) ⟨(s.val + (a + k)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩) ≤
      ∑ j ∈ Finset.range R,
        shiftedGap x hx n ⟨(s.val + (periodicMerge n a + j)) % n, Nat.mod_lt _ hn⟩ := by
  let s := splitIdx x hx n hn
  let g_new : ℕ → ℝ := fun m ↦
    shiftedGap x hx (n + 1) ⟨(s.val + m) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  let g_old : ℕ → ℝ := fun v ↦ shiftedGap x hx n ⟨(s.val + v) % n, Nat.mod_lt _ hn⟩
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro a hL
    let R := periodicMerge n (a + (L - 1)) + 1 - periodicMerge n a
    change (∑ k ∈ Finset.range L, g_new (a + k)) ≤
      ∑ j ∈ Finset.range R, g_old (periodicMerge n a + j)
    rcases (by omega : L = 1 ∨ L = 2 ∨ 3 ≤ L) with rfl | rfl | hL3
    · have hR : R = 1 := by dsimp [R]; omega
      rw [hR, Finset.sum_range_one, Finset.sum_range_one, Nat.add_zero, Nat.add_zero]
      exact shiftedGap_rot_single_le hx hn a
    · by_cases ha0 : a % (n + 1) = 0
      · have hpm1 : periodicMerge n (a + 1) = periodicMerge n a := by simp [periodicMerge, ha0]
        have hR : R = 1 := by dsimp [R]; omega
        rw [hR, Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_one,
          Nat.add_zero, Nat.add_zero]
        exact (shiftedGap_rot_pair hx hn ha0).le
      · have hpm1 : periodicMerge n (a + 1) = periodicMerge n a + 1 := by
          simp [periodicMerge, ha0]
        have hR : R = 2 := by dsimp [R]; omega
        rw [hR, Finset.sum_range_succ, Finset.sum_range_one,
          Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.add_zero]
        have h_first : g_new a ≤ g_old (periodicMerge n a) := shiftedGap_rot_single_le hx hn a
        have h_second : g_new (a + 1) ≤ g_old (periodicMerge n (a + 1)) :=
          shiftedGap_rot_single_le hx hn (a + 1)
        rw [hpm1] at h_second
        linarith
    · by_cases ha0 : a % (n + 1) = 0
      · have ha1_ne : (a + 1) % (n + 1) ≠ 0 := by
          rw [← Nat.mod_add_mod, ha0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        have hpm1 : periodicMerge n (a + 1) = periodicMerge n a := by simp [periodicMerge, ha0]
        have hpm2 : periodicMerge n (a + 2) = periodicMerge n a + 1 := by
          change periodicMerge n ((a + 1) + 1) = periodicMerge n a + 1
          rw [periodicMerge, hpm1, ite_eq_right ha1_ne]
        let L' := L - 2
        have hL_eq : L = 1 + (1 + L') := by omega
        have hle_end : periodicMerge n (a + 2) ≤ periodicMerge n ((a + 2) + (L' - 1)) :=
          periodicMerge_mono n (Nat.le_add_right _ _)
        let R' := periodicMerge n ((a + 2) + (L' - 1)) + 1 - periodicMerge n (a + 2)
        have hR_eq : R = 1 + R' := by
          dsimp [R, R']
          have heq_end : a + (L - 1) = (a + 2) + (L' - 1) := by omega
          rw [heq_end]; omega
        have hlhs_split : (∑ k ∈ Finset.range L, g_new (a + k)) =
            g_new a + g_new (a + 1) + ∑ k ∈ Finset.range L', g_new ((a + 2) + k) := by
          rw [hL_eq, sum_range_add_one_left (fun k ↦ g_new (a + k)),
            sum_range_add_one_left (fun k ↦ g_new (a + (1 + k)))]
          simp only [Nat.add_zero, add_assoc]
          congr 2; refine Finset.sum_congr rfl fun k _ ↦ congrArg g_new (by omega)
        have hrhs_split : (∑ j ∈ Finset.range R, g_old (periodicMerge n a + j)) =
            g_old (periodicMerge n a) +
              ∑ j ∈ Finset.range R', g_old (periodicMerge n (a + 2) + j) := by
          rw [hR_eq, sum_range_add_one_left (fun j ↦ g_old (periodicMerge n a + j)),
            Nat.add_zero, hpm2]
          simp only [add_assoc]
        have htail : (∑ k ∈ Finset.range L', g_new ((a + 2) + k)) ≤
            ∑ j ∈ Finset.range R', g_old (periodicMerge n (a + 2) + j) :=
          ih L' (by omega) (a + 2) (by omega)
        have hpair : g_new a + g_new (a + 1) = g_old (periodicMerge n a) :=
          shiftedGap_rot_pair hx hn ha0
        rw [hlhs_split, hrhs_split]; linarith
      · have hpm1 : periodicMerge n (a + 1) = periodicMerge n a + 1 := by
          simp [periodicMerge, ha0]
        let L' := L - 1
        have hL_eq : L = 1 + L' := by omega
        have hle_end : periodicMerge n (a + 1) ≤ periodicMerge n ((a + 1) + (L' - 1)) :=
          periodicMerge_mono n (Nat.le_add_right _ _)
        let R' := periodicMerge n ((a + 1) + (L' - 1)) + 1 - periodicMerge n (a + 1)
        have hR_eq : R = 1 + R' := by
          dsimp [R, R']
          have heq_end : a + (L - 1) = (a + 1) + (L' - 1) := by omega
          rw [heq_end]; omega
        have hlhs_split : (∑ k ∈ Finset.range L, g_new (a + k)) =
            g_new a + ∑ k ∈ Finset.range L', g_new ((a + 1) + k) := by
          rw [hL_eq, sum_range_add_one_left (fun k ↦ g_new (a + k)), Nat.add_zero]
          simp only [add_assoc]
        have hrhs_split : (∑ j ∈ Finset.range R, g_old (periodicMerge n a + j)) =
            g_old (periodicMerge n a) +
              ∑ j ∈ Finset.range R', g_old (periodicMerge n (a + 1) + j) := by
          rw [hR_eq, sum_range_add_one_left (fun j ↦ g_old (periodicMerge n a + j)),
            Nat.add_zero, hpm1]
          simp only [add_assoc]
        have hhead : g_new a ≤ g_old (periodicMerge n a) := shiftedGap_rot_single_le hx hn a
        have htail : (∑ k ∈ Finset.range L', g_new ((a + 1) + k)) ≤
            ∑ j ∈ Finset.range R', g_old (periodicMerge n (a + 1) + j) :=
          ih L' (by omega) (a + 1) (by omega)
        rw [hlhs_split, hrhs_split]; linarith

private theorem sum_range_shiftedGap_mono_len {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {n : ℕ} (hn : 1 ≤ n) (v : ℕ) {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) :
    (∑ j ∈ Finset.range R₁, shiftedGap x hx n ⟨(v + j) % n, Nat.mod_lt _ hn⟩) ≤
    ∑ j ∈ Finset.range R₂, shiftedGap x hx n ⟨(v + j) % n, Nat.mod_lt _ hn⟩ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hR) fun _ _ _ ↦ (shiftedGap_pos hx _).le

/-- Monotonicity of the maximum `r`-block sum: inserting an additional distinct point on
`UnitAddCircle` cannot increase `M_n^{(r)}`. -/
theorem maxBlockSum_succ_le {x : ℕ → UnitAddCircle} (hx : Function.Injective x) (r : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    maxBlockSum x r (n + 1) ≤ maxBlockSum x r n := by
  rcases r.eq_zero_or_pos with rfl | hr
  · obtain ⟨i₁, hi₁⟩ := exists_shiftedBlockSum_eq_maxBlockSum hx 0 (Nat.le_succ_of_le hn)
    obtain ⟨i₂, hi₂⟩ := exists_shiftedBlockSum_eq_maxBlockSum hx 0 hn
    rw [← hi₁, ← hi₂, shiftedBlockSum_def, shiftedBlockSum_def]; simp
  · rw [maxBlockSum_eq_sSup_shiftedBlockSum hx r (Nat.le_succ_of_le hn)]
    refine csSup_le
      ⟨shiftedBlockSum x hx r (n + 1) ⟨0, Nat.succ_pos n⟩, ⟨0, Nat.succ_pos n⟩, rfl⟩ ?_
    rintro _ ⟨i, rfl⟩
    let s := splitIdx x hx n hn
    let b : ℕ := i.val + (n + 1 - s.val)
    let a : ℕ := b % (n + 1)
    have hsum_eq : shiftedBlockSum x hx r (n + 1) i =
        ∑ k ∈ Finset.range r,
          shiftedGap x hx (n + 1) ⟨(s.val + (a + k)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
      rw [shiftedBlockSum_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; ext; dsimp [a]
      have hs_le : s.val ≤ n + 1 := le_of_lt (Nat.lt_succ_of_lt s.isLt)
      have h1 : (s.val + (b % (n + 1) + k)) % (n + 1) = (s.val + (b + k)) % (n + 1) := by
        rw [← Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]
      have h3 : s.val + (b + k) = (i.val + k) + 1 * (n + 1) := by dsimp [b]; omega
      rw [h1, h3, Nat.add_mul_mod_self_right]
    let R := periodicMerge n (a + (r - 1)) + 1 - periodicMerge n a
    have hR_le : R ≤ r := by
      dsimp [R]; have := periodicMerge_add_le n a (r - 1); omega
    have h1 := sum_range_shiftedGap_le_merged hx hn r a hr
    have h2 := sum_range_shiftedGap_mono_len hx hn (s.val + periodicMerge n a) hR_le
    have h2' : (∑ j ∈ Finset.range R,
          shiftedGap x hx n ⟨(s.val + (periodicMerge n a + j)) % n, Nat.mod_lt _ hn⟩) =
        ∑ j ∈ Finset.range R,
          shiftedGap x hx n ⟨((s.val + periodicMerge n a) + j) % n, Nat.mod_lt _ hn⟩ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1; ext; dsimp; rw [Nat.add_assoc]
    have hrhs_eq : (∑ j ∈ Finset.range r,
          shiftedGap x hx n ⟨((s.val + periodicMerge n a) + j) % n, Nat.mod_lt _ hn⟩) =
        shiftedBlockSum x hx r n ⟨(s.val + periodicMerge n a) % n, Nat.mod_lt _ hn⟩ := by
      rw [shiftedBlockSum_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; ext; dsimp; rw [Nat.mod_add_mod]
    rw [hsum_eq]
    exact (h1.trans_eq h2').trans
      ((h2.trans_eq hrhs_eq).trans (shiftedBlockSum_le_maxBlockSum hx r hn _))

/-- For `1 ≤ m ≤ n`, `maxBlockSum x r n ≤ maxBlockSum x r m`. -/
theorem maxBlockSum_le_of_le {x : ℕ → UnitAddCircle} (hx : Function.Injective x) (r : ℕ)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    maxBlockSum x r n ≤ maxBlockSum x r m := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih => exact (maxBlockSum_succ_le hx r (hm.trans hmk)).trans ih

/-- `maxBlockSum x r` is antitone on `Set.Ici 1`. -/
theorem maxBlockSum_antitoneOn {x : ℕ → UnitAddCircle} (hx : Function.Injective x) (r : ℕ) :
    AntitoneOn (maxBlockSum x r) (Set.Ici 1) := fun _ hm _ _ hmn ↦
  maxBlockSum_le_of_le hx r hm hmn

/-- Merged `(r + 1)`-window upper bound: at step `n + 1`, any window of `r + 1` consecutive cyclic
gaps starting `d` steps to the left of `s.castSucc` (`0 ≤ d < r`, so both sub-intervals
`s.castSucc` and `s.succ` of the split gap lie inside the window at positions `d` and `d + 1`)
has total length at most `maxBlockSum x r n`. -/
theorem merged_window_sum_le_maxBlockSum {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {r n : ℕ} (hn : 1 ≤ n) (d : Fin r) :
    let s := splitIdx x hx n hn
    let start : Fin (n + 1) :=
      ⟨(s.val + (r * (n + 1) - d.val)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
    shiftedBlockSum x hx (r + 1) (n + 1) start ≤ maxBlockSum x r n := by
  intro s start
  let a : ℕ := r * (n + 1) - d.val
  have hd_lt : d.val < r := d.isLt
  have hd_le_mul : d.val ≤ r * (n + 1) :=
    le_of_lt (lt_of_lt_of_le hd_lt (Nat.le_mul_of_pos_right r (Nat.succ_pos n)))
  have hsum_eq : shiftedBlockSum x hx (r + 1) (n + 1) start =
      ∑ k ∈ Finset.range (r + 1),
        shiftedGap x hx (n + 1) ⟨(s.val + (a + k)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
    rw [shiftedBlockSum_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; ext; dsimp [start, a]; rw [Nat.mod_add_mod, Nat.add_assoc]
  let R := periodicMerge n (a + ((r + 1) - 1)) + 1 - periodicMerge n a
  have hR_le : R ≤ r := by
    change periodicMerge n (a + r) + 1 - periodicMerge n a ≤ r
    have hp0 := periodicMerge_mul_period n r
    have hp1 : periodicMerge n (r * (n + 1) + 1) = r * n := by
      rw [periodicMerge, hp0, Nat.mul_mod_left]; simp
    have h2 : periodicMerge n (a + r) ≤ r * n + (r - d.val - 1) := by
      have heq2 : a + r = (r * (n + 1) + 1) + (r - d.val - 1) := by omega
      rw [heq2, ← hp1]; exact periodicMerge_add_le n (r * (n + 1) + 1) (r - d.val - 1)
    have h3 : r * n ≤ periodicMerge n a + d.val := by
      have heq3 : a + d.val = r * (n + 1) := by omega
      have := periodicMerge_add_le n a d.val
      rwa [heq3, hp0] at this
    omega
  have h1 := sum_range_shiftedGap_le_merged hx hn (r + 1) a (Nat.le_add_left 1 r)
  have h2 := sum_range_shiftedGap_mono_len hx hn (s.val + periodicMerge n a) hR_le
  have h2' : (∑ j ∈ Finset.range R,
        shiftedGap x hx n ⟨(s.val + (periodicMerge n a + j)) % n, Nat.mod_lt _ hn⟩) =
      ∑ j ∈ Finset.range R,
        shiftedGap x hx n ⟨((s.val + periodicMerge n a) + j) % n, Nat.mod_lt _ hn⟩ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1; ext; dsimp; rw [Nat.add_assoc]
  have hrhs_eq : (∑ j ∈ Finset.range r,
        shiftedGap x hx n ⟨((s.val + periodicMerge n a) + j) % n, Nat.mod_lt _ hn⟩) =
      shiftedBlockSum x hx r n ⟨(s.val + periodicMerge n a) % n, Nat.mod_lt _ hn⟩ := by
    rw [shiftedBlockSum_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; ext; dsimp; rw [Nat.mod_add_mod]
  rw [hsum_eq]
  exact (h1.trans_eq h2').trans
    ((h2.trans_eq hrhs_eq).trans (shiftedBlockSum_le_maxBlockSum hx r hn _))

/-- For `1 ≤ n`, the sum of all `n` consecutive `r`-block sums equals `r`. -/
theorem sum_blockSum_eq_mul {x : ℕ → UnitAddCircle} (hx : Function.Injective x) (r : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ i : Fin n, blockSum x hx r n i = r := by
  simp_rw [blockSum_def]
  rw [Equiv.sum_comp (finCongr (card_prefixFinset hx n)).symm]
  exact sum_finsetBlockSum_eq (prefixFinset_nonempty hn) r

/-- Average upper bound on the minimum `r`-block sum: `m_n^{(r)} ≤ r / n` for `1 ≤ n`. -/
theorem minBlockSum_le_div {x : ℕ → UnitAddCircle} (hx : Function.Injective x) (r : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    minBlockSum x r n ≤ (r : ℝ) / (n : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm]
  calc (n : ℝ) * minBlockSum x r n
      = ∑ _ : Fin n, minBlockSum x r n := by simp
    _ ≤ ∑ i : Fin n, blockSum x hx r n i :=
        Finset.sum_le_sum fun i _ ↦ minBlockSum_le_blockSum hx r n i
    _ = r := sum_blockSum_eq_mul hx r hn

/-- Average lower bound on the maximum `r`-block sum: `r / n ≤ M_n^{(r)}` for `1 ≤ n`. -/
theorem div_le_maxBlockSum {x : ℕ → UnitAddCircle} (hx : Function.Injective x) (r : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    (r : ℝ) / (n : ℝ) ≤ maxBlockSum x r n := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm]
  calc (r : ℝ)
      = ∑ i : Fin n, blockSum x hx r n i := (sum_blockSum_eq_mul hx r hn).symm
    _ ≤ ∑ _ : Fin n, maxBlockSum x r n :=
        Finset.sum_le_sum fun i _ ↦ blockSum_le_maxBlockSum hx r n i
    _ = (n : ℝ) * maxBlockSum x r n := by simp

/-- Upper bound `M_n^{(r)} ≤ ρ * (r / n)` whenever `R_n^{(r)} ≤ ρ` (`1 ≤ r`, `1 ≤ n`). -/
theorem maxBlockSum_le_of_blockRatio_le {x : ℕ → UnitAddCircle} (hx : Function.Injective x)
    {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) {ρ : ℝ} (hρ : blockRatio x r n ≤ ρ) :
    maxBlockSum x r n ≤ ρ * ((r : ℝ) / (n : ℝ)) := by
  have hρ_nonneg : 0 ≤ ρ := le_trans (by linarith [one_le_blockRatio hx hr hn]) hρ
  exact ((blockRatio_le_iff hx hr hn).mp hρ).trans
    (mul_le_mul_of_nonneg_left (minBlockSum_le_div hx r hn) hρ_nonneg)

/-- If `R_n^{(r)} ≤ ρ` eventually as `n → ∞`, then `M_n^{(r)} → 0` as `n → ∞`. -/
theorem tendsto_maxBlockSum_zero_of_eventually_blockRatio_le {x : ℕ → UnitAddCircle}
    (hx : Function.Injective x) {r : ℕ} (hr : 1 ≤ r) {ρ : ℝ}
    (hρ : ∀ᶠ n in Filter.atTop, blockRatio x r n ≤ ρ) :
    Filter.Tendsto (maxBlockSum x r) Filter.atTop (nhds 0) := by
  have h_upper : Filter.Tendsto (fun n : ℕ ↦ ρ * ((r : ℝ) / (n : ℝ))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := ρ)).mul (tendsto_const_div_atTop_nhds_zero_nat (r : ℝ))
  refine squeeze_zero' ?_ ?_ h_upper
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (maxBlockSum_pos hx hr hn).le
  · filter_upwards [Filter.eventually_ge_atTop 1, hρ] with n hn hρn
    exact maxBlockSum_le_of_blockRatio_le hx hr hn hρn

end Papers.arxiv_2605_30959
