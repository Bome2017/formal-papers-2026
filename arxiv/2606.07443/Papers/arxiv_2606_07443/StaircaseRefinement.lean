module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Ghazi, Jawad Nasser, Flavio Calmon,
   and Ibrahim Issa, "Sort, Partition, Randomize: Optimal Binary Hypothesis Testing under Local
   Differential Privacy", arXiv:2606.07443 (v1), https://arxiv.org/abs/2606.07443v1. Original
   paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2606_07443.Defs
public import Papers.arxiv_2606_07443.Reduction

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nested Staircase Refinement of $\varepsilon$-LDP Channels

This module proves that every $\varepsilon$-locally differentially private ($\varepsilon$-LDP)
channel $Q : \mathrm{Fin}\,k \to Y \to \mathbb{R}$ ($\varepsilon > 0$) admits a refinement into
a staircase $\varepsilon$-LDP channel $Q' : \mathrm{Fin}\,k \to \mathrm{Fin}\,m \to \mathbb{R}$
together with a deterministic post-processing map $\tau : \mathrm{Fin}\,m \to Y$ such that
$\tau \circ Q' = Q$ and the high sets of all active fine columns mapped to the same original
output $y \in Y$ are pairwise nested:

1. **Nested staircase refinement**:
   `Papers.arxiv_2606_07443.exists_nested_staircase_refinement` and its pushforward-marginal
   form `Papers.arxiv_2606_07443.exists_nested_staircase_refinement_pushforward`.
2. **Concrete $5 \times 2$ staircase refinement example at $\varepsilon = 1$**:
   `Papers.arxiv_2606_07443.exampleStaircaseRefinementRefined`,
   `Papers.arxiv_2606_07443.exampleStaircaseRefinementMap`,
   `Papers.arxiv_2606_07443.exampleStaircaseRefinementChannel`, and verification of staircase
   structure, nested high sets, non-staircase coarse channel, and agreement within $10^{-3}$
   with the rounded $5 \times 2$ matrix.

## Main declarations

- `Papers.arxiv_2606_07443.exists_nested_staircase_refinement`: existence of a nested staircase
  refinement $(Q', \tau)$ recovering any $\varepsilon$-LDP channel $Q$ under deterministic
  post-processing.
- `Papers.arxiv_2606_07443.exists_nested_staircase_refinement_pushforward`: companion refinement
  theorem recording preservation of induced output marginals $Q^\top p$ and $Q^\top q$.
- `Papers.arxiv_2606_07443.exampleStaircaseRefinementNorm`,
  `Papers.arxiv_2606_07443.exampleStaircaseRefinementHighFinset`,
  `Papers.arxiv_2606_07443.exampleStaircaseRefinementHighSet`,
  `Papers.arxiv_2606_07443.exampleStaircaseRefinementScale`,
  `Papers.arxiv_2606_07443.exampleStaircaseRefinementRefined`,
  `Papers.arxiv_2606_07443.exampleStaircaseRefinementMap`,
  `Papers.arxiv_2606_07443.exampleStaircaseRefinementNum`,
  `Papers.arxiv_2606_07443.exampleStaircaseRefinementChannel`,
  `Papers.arxiv_2606_07443.exampleStaircaseRefinementApprox`: explicit $5 \times 10$ staircase
  refinement and $5 \times 2$ post-processed channel at $\varepsilon = 1$.
- `Papers.arxiv_2606_07443.exampleStaircaseRefinementRefined_isStaircase`,
  `Papers.arxiv_2606_07443.exampleStaircaseRefinementRefined_mem_ldpChannelSet`,
  `Papers.arxiv_2606_07443.exampleStaircaseRefinementChannel_mem_ldpChannelSet`,
  `Papers.arxiv_2606_07443.exampleStaircaseRefinement_nested_highSets`,
  `Papers.arxiv_2606_07443.exampleStaircaseRefinementChannel_approx`,
  `Papers.arxiv_2606_07443.exampleStaircaseRefinementChannel_not_isStaircase`: verification
  theorems for the $5 \times 2$ staircase refinement example.

## Source correspondence

From `arXiv:2606.07443v1`
(`appendix/A_extreme_refinements/A0_overview.tex`), proved under
standard Lean axioms:
- Appendix A, Staircase refinement:
  `exists_nested_staircase_refinement`, `exists_nested_staircase_refinement_pushforward`.
- Appendix A, Staircase refinement:
  `exampleStaircaseRefinementNorm`, `exampleStaircaseRefinementHighFinset`,
  `exampleStaircaseRefinementHighSet`, `exampleStaircaseRefinementScale`,
  `exampleStaircaseRefinementRefined`, `exampleStaircaseRefinementMap`,
  `exampleStaircaseRefinementNum`, `exampleStaircaseRefinementChannel`,
  `exampleStaircaseRefinementApprox`,
  `exampleStaircaseRefinementRefined_isStaircase`,
  `exampleStaircaseRefinementRefined_mem_ldpChannelSet`,
  `exampleStaircaseRefinementChannel_mem_ldpChannelSet`,
  `exampleStaircaseRefinement_nested_highSets`,
  `exampleStaircaseRefinementChannel_approx`,
  `exampleStaircaseRefinementChannel_not_isStaircase`.

## Implementation notes

1. Following the remark after `\label{lem:nested-staircase-refinement}`, active constant columns
   have canonical `highSet` equal to `Set.univ` (`[k]`), and nestedness of high sets is stated for
   active fine columns (`IsActiveCol`).
2. In `\label{ex:staircase-refinement}`, normalizing the printed four-decimal staircase weights by
   their exact row sum $0.7763 + 0.0823\,e$ yields an exact row-stochastic staircase channel in
   `ldpChannelSet (Fin 5) (Fin 10) 1` whose post-processing agrees entrywise within $10^{-3}$ with
   the rounded $5 \times 2$ matrix displayed in the text.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_07443

open scoped BigOperators
open InformationTheory Set

section NestedStaircaseRefinement

private lemma sum_filter_lt_succ_sub {k : ℕ} (g : Fin (k + 1) → ℝ) :
    ∀ (n : ℕ) (hn : n ≤ k),
      ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 < n),
        (g r.succ - g r.castSucc) = g ⟨n, Nat.lt_succ_of_le hn⟩ - g 0
  | 0, _ => by
    have hempty : Finset.univ.filter (fun r : Fin k ↦ r.1 < 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun r _ ↦ Nat.not_lt_zero r.1
    rw [hempty, Finset.sum_empty]
    change 0 = g 0 - g 0
    ring
  | n + 1, hn => by
    let r₀ : Fin k := ⟨n, Nat.lt_of_succ_le hn⟩
    let S₀ := Finset.univ.filter (fun r : Fin k ↦ r.1 < n)
    have hnot : r₀ ∉ S₀ := by simp [S₀, r₀]
    have hins : Finset.univ.filter (fun r : Fin k ↦ r.1 < n + 1) = insert r₀ S₀ := by
      ext r
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, r₀]
      omega
    have hcast : r₀.castSucc = ⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩ := rfl
    have hsucc : r₀.succ = ⟨n + 1, Nat.lt_succ_of_le hn⟩ := rfl
    rw [hins, Finset.sum_insert hnot, sum_filter_lt_succ_sub g n (Nat.le_of_succ_le hn),
      ← hcast, ← hsucc]
    ring

private noncomputable def colMin {k : ℕ} (hk : 0 < k) (q : Fin k → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ q

private noncomputable def colNorm {k : ℕ} (hk : 0 < k) (ε : ℝ) (q : Fin k → ℝ) (i : Fin k) : ℝ :=
  (q i - colMin hk q) / ((Real.exp ε - 1) * colMin hk q)

private noncomputable def colPerm {k : ℕ} (hk : 0 < k) (ε : ℝ) (q : Fin k → ℝ) : Fin k ≃ Fin k :=
  Tuple.sort (colNorm hk ε q)

private noncomputable def colPrev {k : ℕ} (hk : 0 < k) (ε : ℝ) (q : Fin k → ℝ) (r : Fin k) : ℝ :=
  if h : r.1 = 0 then 0
  else colNorm hk ε q (colPerm hk ε q ⟨r.1 - 1, by omega⟩)

private noncomputable def colWeightZero {k : ℕ} (hk : 0 < k) (ε : ℝ) (q : Fin k → ℝ) : ℝ :=
  colMin hk q * (1 - colNorm hk ε q (colPerm hk ε q ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩))

private noncomputable def colWeightSucc {k : ℕ} (hk : 0 < k) (ε : ℝ) (q : Fin k → ℝ) (r : Fin k) :
    ℝ :=
  colMin hk q * (colNorm hk ε q (colPerm hk ε q r) - colPrev hk ε q r)

private def colHighSetSucc {k : ℕ} (hk : 0 < k) (ε : ℝ) (q : Fin k → ℝ) (r : Fin k) :
    Set (Fin k) :=
  {i : Fin k | r ≤ (colPerm hk ε q).symm i}

private noncomputable def colFine {k : ℕ} (hk : 0 < k) (ε : ℝ) (q : Fin k → ℝ) (i : Fin k)
    (t : Fin (k + 1)) : ℝ :=
  Fin.cases (colWeightZero hk ε q)
    (fun r ↦ colWeightSucc hk ε q r *
      (1 + (Real.exp ε - 1) * (colHighSetSucc hk ε q r).indicator 1 i))
    t

private lemma colMin_pos {k : ℕ} (hk : 0 < k) {q : Fin k → ℝ} (hpos : ∀ i, 0 < q i) :
    0 < colMin hk q :=
  (Finset.lt_inf'_iff _).mpr fun i _ ↦ hpos i

private lemma colNorm_mem_Icc {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) {q : Fin k → ℝ}
    (hpos : ∀ i, 0 < q i) (hldp : ∀ i i', q i ≤ Real.exp ε * q i') (i : Fin k) :
    0 ≤ colNorm hk ε q i ∧ colNorm hk ε q i ≤ 1 := by
  have hmin_pos : 0 < colMin hk q := colMin_pos hk hpos
  have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hden_pos : 0 < (Real.exp ε - 1) * colMin hk q := mul_pos (sub_pos.mpr hexp_gt) hmin_pos
  have hle_qi : colMin hk q ≤ q i := Finset.inf'_le q (Finset.mem_univ i)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ q
  have hmin_eq : colMin hk q = q i₀ := hi₀
  have hqi_le : q i ≤ Real.exp ε * colMin hk q := by
    rw [hmin_eq]
    exact hldp i i₀
  refine ⟨div_nonneg (sub_nonneg.mpr hle_qi) hden_pos.le, ?_⟩
  dsimp [colNorm]
  rw [div_le_one hden_pos]
  linarith

private lemma colWeightZero_nonneg {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) {q : Fin k → ℝ}
    (hpos : ∀ i, 0 < q i) (hldp : ∀ i i', q i ≤ Real.exp ε * q i') :
    0 ≤ colWeightZero hk ε q := by
  have hmin_pos : 0 < colMin hk q := colMin_pos hk hpos
  have hle1 : colNorm hk ε q (colPerm hk ε q ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) ≤ 1 :=
    (colNorm_mem_Icc hk hε hpos hldp _).2
  exact mul_nonneg hmin_pos.le (sub_nonneg.mpr hle1)

private lemma colWeightSucc_nonneg {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) {q : Fin k → ℝ}
    (hpos : ∀ i, 0 < q i) (hldp : ∀ i i', q i ≤ Real.exp ε * q i') (r : Fin k) :
    0 ≤ colWeightSucc hk ε q r := by
  have hmin_pos : 0 < colMin hk q := colMin_pos hk hpos
  have hdiff : 0 ≤ colNorm hk ε q (colPerm hk ε q r) - colPrev hk ε q r := by
    dsimp [colPrev]
    split_ifs with h
    · rw [sub_zero]
      exact (colNorm_mem_Icc hk hε hpos hldp _).1
    · have hle : (⟨r.1 - 1, by omega⟩ : Fin k) ≤ r :=
        Fin.mk_le_mk.mpr (Nat.sub_le r.1 1)
      exact sub_nonneg.mpr (Tuple.monotone_sort (colNorm hk ε q) hle)
  exact mul_nonneg hmin_pos.le hdiff

private lemma colFine_nonneg {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) {q : Fin k → ℝ}
    (hpos : ∀ i, 0 < q i) (hldp : ∀ i i', q i ≤ Real.exp ε * q i') (i : Fin k)
    (t : Fin (k + 1)) : 0 ≤ colFine hk ε q i t := by
  classical
  refine Fin.cases ?_ (fun r ↦ ?_) t
  · exact colWeightZero_nonneg hk hε hpos hldp
  · have hexp_nonneg : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε.le)
    have hind_nonneg : 0 ≤ (colHighSetSucc hk ε q r).indicator (1 : Fin k → ℝ) i :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) i
    exact mul_nonneg (colWeightSucc_nonneg hk hε hpos hldp r) (by positivity)

private lemma colFine_staircase_form {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) {q : Fin k → ℝ}
    (hpos : ∀ i, 0 < q i) (hldp : ∀ i i', q i ≤ Real.exp ε * q i') (t : Fin (k + 1)) :
    (∀ i : Fin k, colFine hk ε q i t = 0) ∨
      ∃ (θ : ℝ) (H : Set (Fin k)), 0 < θ ∧ H.Nonempty ∧
        (∀ i : Fin k, colFine hk ε q i t = θ * (1 + (Real.exp ε - 1) * H.indicator 1 i)) ∧
        (t = 0 → H = Set.univ) ∧
        (∀ r : Fin k, t = r.succ → H = colHighSetSucc hk ε q r) := by
  classical
  refine Fin.cases ?_ (fun r ↦ ?_) t
  · rcases eq_or_lt_of_le (colWeightZero_nonneg hk hε hpos hldp) with hw0 | hw_pos
    · exact Or.inl fun i ↦ hw0.symm
    · refine Or.inr ⟨colWeightZero hk ε q * Real.exp (-ε), Set.univ,
        mul_pos hw_pos (Real.exp_pos (-ε)), ⟨⟨0, hk⟩, Set.mem_univ _⟩, fun i ↦ ?_,
        fun _ ↦ rfl, fun r hr ↦ absurd hr (Fin.succ_ne_zero r).symm⟩
      simp only [colFine, Fin.cases_zero, Set.indicator_univ, Pi.one_apply, mul_one,
        add_sub_cancel, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  · rcases eq_or_lt_of_le (colWeightSucc_nonneg hk hε hpos hldp r) with hw0 | hw_pos
    · refine Or.inl fun i ↦ ?_
      simp [colFine, ← hw0]
    · refine Or.inr ⟨colWeightSucc hk ε q r, colHighSetSucc hk ε q r, hw_pos,
        ⟨colPerm hk ε q r, by simp [colHighSetSucc]⟩, fun _ ↦ rfl,
        fun h0 ↦ absurd h0 (Fin.succ_ne_zero r), fun r' hr ↦ ?_⟩
      rw [Fin.succ_inj.mp hr]

private lemma sum_colFine_eq {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) {q : Fin k → ℝ}
    (hpos : ∀ i, 0 < q i) (i : Fin k) :
    ∑ t : Fin (k + 1), colFine hk ε q i t = q i := by
  classical
  let g : Fin (k + 1) → ℝ := Fin.cases 0 (fun r ↦ colNorm hk ε q (colPerm hk ε q r))
  have hg_step : ∀ r : Fin k,
      colNorm hk ε q (colPerm hk ε q r) - colPrev hk ε q r = g r.succ - g r.castSucc := by
    intro r
    have hg_succ : g r.succ = colNorm hk ε q (colPerm hk ε q r) := rfl
    rw [hg_succ]
    congr 1
    dsimp [colPrev]
    split_ifs with h
    · have hcast0 : r.castSucc = 0 := Fin.ext h
      rw [hcast0]
      rfl
    · let r' : Fin k := ⟨r.1 - 1, by omega⟩
      have hcast_succ : r.castSucc = r'.succ := Fin.ext (by simp [r']; omega)
      rw [hcast_succ]
      rfl
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  have hsum_weights :
      colWeightZero hk ε q + ∑ r : Fin k, colWeightSucc hk ε q r = colMin hk q := by
    have huniv : (Finset.univ : Finset (Fin k)) =
        Finset.univ.filter (fun r : Fin k ↦ r.1 < k) := by
      ext r
      simp
    have htel : ∑ r : Fin k, (g r.succ - g r.castSucc) =
        colNorm hk ε q (colPerm hk ε q last) := by
      rw [huniv, sum_filter_lt_succ_sub g k le_rfl]
      have hlast_succ : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = last.succ :=
        Fin.ext (by simp [last]; omega)
      rw [hlast_succ]
      change colNorm hk ε q (colPerm hk ε q last) - 0 = _
      ring
    have hsum_succ : ∑ r : Fin k, colWeightSucc hk ε q r =
        colMin hk q * colNorm hk ε q (colPerm hk ε q last) := by
      simp only [colWeightSucc, hg_step, ← Finset.mul_sum, htel]
    rw [hsum_succ]
    dsimp [colWeightZero]
    ring
  let ri : Fin k := (colPerm hk ε q).symm i
  have hsum_ind :
      ∑ r : Fin k, colWeightSucc hk ε q r * (colHighSetSucc hk ε q r).indicator 1 i =
        colMin hk q * colNorm hk ε q i := by
    have hterm : ∀ r : Fin k,
        colWeightSucc hk ε q r * (colHighSetSucc hk ε q r).indicator 1 i =
          if r.1 < ri.1 + 1 then colWeightSucc hk ε q r else 0 := by
      intro r
      by_cases hr : r ≤ ri
      · have hmem : i ∈ colHighSetSucc hk ε q r := hr
        have hlt : r.1 < ri.1 + 1 := Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp hr)
        rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, ite_eq_left hlt]
      · have hnmem : i ∉ colHighSetSucc hk ε q r := hr
        have hnlt : ¬ r.1 < ri.1 + 1 := by
          rw [Nat.lt_succ_iff, ← Fin.le_iff_val_le_val]
          exact hr
        rw [Set.indicator_of_notMem hnmem, mul_zero, ite_eq_right hnlt]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    have htel_i : ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 < ri.1 + 1),
        (g r.succ - g r.castSucc) = colNorm hk ε q i := by
      rw [sum_filter_lt_succ_sub g (ri.1 + 1) ri.2]
      have hri_succ : (⟨ri.1 + 1, Nat.succ_lt_succ ri.2⟩ : Fin (k + 1)) = ri.succ :=
        Fin.ext rfl
      rw [hri_succ]
      change colNorm hk ε q (colPerm hk ε q ri) - 0 = _
      rw [sub_zero, Equiv.apply_symm_apply]
    simp only [colWeightSucc, hg_step, ← Finset.mul_sum, htel_i]
  rw [Fin.sum_univ_succ]
  have hsplit : ∑ r : Fin k, colFine hk ε q i r.succ =
      (∑ r : Fin k, colWeightSucc hk ε q r) +
        (Real.exp ε - 1) *
          ∑ r : Fin k, colWeightSucc hk ε q r * (colHighSetSucc hk ε q r).indicator 1 i := by
    simp only [colFine, Fin.cases_succ, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  change colWeightZero hk ε q + ∑ r : Fin k, colFine hk ε q i r.succ = q i
  rw [hsplit, ← add_assoc, hsum_weights, hsum_ind]
  have hmin_pos : 0 < colMin hk q := colMin_pos hk hpos
  have hexp_ne : Real.exp ε - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)).ne'
  dsimp [colNorm]
  field_simp [hmin_pos.ne', hexp_ne]
  ring

private lemma fin_eq_zero_or_succ {k : ℕ} (t : Fin (k + 1)) :
    t = 0 ∨ ∃ r : Fin k, t = r.succ :=
  Fin.cases (Or.inl rfl) (fun r ↦ Or.inr ⟨r, rfl⟩) t

/-- **Nested staircase refinement**: given $k > 0$, $\varepsilon > 0$, and an $\varepsilon$-LDP
channel $Q : \mathrm{Fin}\,k \to Y \to \mathbb{R}$, there exist $m > 0$, a staircase
$\varepsilon$-LDP channel $Q' : \mathrm{Fin}\,k \to \mathrm{Fin}\,m \to \mathbb{R}$, and a
deterministic post-processing map $\tau : \mathrm{Fin}\,m \to Y$ such that $\tau \circ Q' = Q$
and for every pair of active fine columns $y_1, y_2 \in \mathrm{Fin}\,m$ with
$\tau(y_1) = \tau(y_2)$, their high sets are nested ($H_{y_1} \subseteq H_{y_2}$ or
$H_{y_2} \subseteq H_{y_1}$). -/
theorem exists_nested_staircase_refinement {k : ℕ} (hk : 0 < k) {Y : Type*} [Fintype Y]
    [DecidableEq Y] {ε : ℝ} (hε : 0 < ε) {Q : Fin k → Y → ℝ}
    (hQ : Q ∈ ldpChannelSet (Fin k) Y ε) :
    ∃ (m : ℕ) (_ : 0 < m) (Q' : Fin k → Fin m → ℝ) (τ : Fin m → Y),
      Q' ∈ ldpChannelSet (Fin k) (Fin m) ε ∧
      IsStaircase ε Q' ∧
      postProcess τ Q' = Q ∧
      ∀ y₁ y₂ : Fin m, IsActiveCol Q' y₁ → IsActiveCol Q' y₂ → τ y₁ = τ y₂ →
        @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q' y₁ ⊆
          @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q' y₂ ∨
        @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q' y₂ ⊆
          @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q' y₁ := by
  classical
  rw [mem_ldpChannelSet_iff] at hQ
  have hLDP : ∀ i₁ i₂ y, Q i₁ y ≤ Real.exp ε * Q i₂ y := isLDPChannel_iff.mp hQ.2
  obtain ⟨y₀, _⟩ := @exists_isActiveCol (Fin k) Y ⟨⟨0, hk⟩⟩ _ Q hQ.1
  have hY_nonempty : Nonempty Y := ⟨y₀⟩
  let m : ℕ := Fintype.card Y * (k + 1)
  have hm : 0 < m := Nat.mul_pos (@Fintype.card_pos Y _ hY_nonempty) (Nat.succ_pos k)
  let e : Y × Fin (k + 1) ≃ Fin m :=
    ((Fintype.equivFin Y).prodCongr (Equiv.refl (Fin (k + 1)))).trans finProdFinEquiv
  let τ : Fin m → Y := fun z ↦ (e.symm z).1
  let Q_pair : Fin k → Y × Fin (k + 1) → ℝ := fun i p ↦
    if hy : IsActiveCol Q p.1 then colFine hk ε (fun i' ↦ Q i' p.1) i p.2 else 0
  let Q' : Fin k → Fin m → ℝ := fun i z ↦ Q_pair i (e.symm z)
  have hpost : postProcess τ Q' = Q := by
    ext i y
    rw [postProcess_apply, Finset.sum_filter]
    have hsum_e : ∑ z : Fin m, (if τ z = y then Q' i z else 0) =
        ∑ p : Y × Fin (k + 1), (if p.1 = y then Q_pair i p else 0) := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [τ, Q']
    rw [hsum_e, Fintype.sum_prod_type]
    have houter : ∑ y' : Y, ∑ t : Fin (k + 1), (if y' = y then Q_pair i (y', t) else 0) =
        ∑ t : Fin (k + 1), Q_pair i (y, t) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp
    rw [houter]
    by_cases hy : IsActiveCol Q y
    · have hcol_eq : ∀ t : Fin (k + 1),
          Q_pair i (y, t) = colFine hk ε (fun i' ↦ Q i' y) i t := fun t ↦ by
        dsimp [Q_pair]
        exact ite_eq_left hy
      simp_rw [hcol_eq]
      exact sum_colFine_eq hk hε (hy.pos_of_ldp hQ.1 hQ.2) i
    · have hcol_zero : ∀ t : Fin (k + 1), Q_pair i (y, t) = 0 := fun t ↦ by
        dsimp [Q_pair]
        exact ite_eq_right hy
      simp_rw [hcol_zero, Finset.sum_const_zero]
      exact (eq_zero_of_not_isActiveCol hy i).symm
  have hStair : IsStaircase ε Q' := by
    refine isStaircase_of_staircase_form hε fun z ↦ ?_
    by_cases hy : IsActiveCol Q (e.symm z).1
    · rcases colFine_staircase_form hk hε (hy.pos_of_ldp hQ.1 hQ.2)
          (fun i₁ i₂ ↦ hLDP i₁ i₂ (e.symm z).1) (e.symm z).2 with
          hzero | ⟨θ, H, hθ, _, hcol, _, _⟩
      · refine Or.inl fun i ↦ ?_
        dsimp [Q', Q_pair]
        rw [ite_eq_left hy]
        exact hzero i
      · refine Or.inr ⟨θ, H, hθ, fun i ↦ ?_⟩
        dsimp [Q', Q_pair]
        rw [ite_eq_left hy]
        exact hcol i
    · refine Or.inl fun i ↦ ?_
      dsimp [Q', Q_pair]
      exact ite_eq_right hy
  have hQ'_mem : Q' ∈ ldpChannelSet (Fin k) (Fin m) ε := by
    rw [mem_ldpChannelSet_iff]
    refine ⟨?_, (isStaircase_iff.mp hStair).1⟩
    rw [InformationTheory.isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun i z ↦ ?_, fun i ↦ ?_⟩
    · dsimp [Q', Q_pair]
      split_ifs with hy
      · exact colFine_nonneg hk hε (hy.pos_of_ldp hQ.1 hQ.2)
          (fun i₁ i₂ ↦ hLDP i₁ i₂ (e.symm z).1) i (e.symm z).2
      · exact le_rfl
    · have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Fin m)) τ (fun z ↦ Q' i z)
      rw [← hfib]
      have hpost_i : ∀ y : Y,
          ∑ z ∈ Finset.univ.filter (fun z : Fin m ↦ τ z = y), Q' i z = Q i y := fun y ↦ by
        rw [← postProcess_apply, hpost]
      simp_rw [hpost_i]
      exact hQ.1.sum_eq_one i
  have hhigh_col : ∀ (z : Fin m), IsActiveCol Q' z →
      ∃ (hy : IsActiveCol Q (τ z)),
        ((e.symm z).2 = 0 → @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q' z = Set.univ) ∧
        (∀ r : Fin k, (e.symm z).2 = r.succ →
          @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q' z =
            colHighSetSucc hk ε (fun i' ↦ Q i' (τ z)) r) := by
    intro z hz
    rw [isActiveCol_iff] at hz
    have hy : IsActiveCol Q (τ z) := by
      by_contra hnot
      obtain ⟨i₀, hi₀⟩ := hz
      apply hi₀
      dsimp [Q', Q_pair]
      exact ite_eq_right hnot
    refine ⟨hy, ?_⟩
    rcases colFine_staircase_form hk hε (hy.pos_of_ldp hQ.1 hQ.2)
        (fun i₁ i₂ ↦ hLDP i₁ i₂ (τ z)) (e.symm z).2 with hzero | ⟨θ, H, hθ, hH, hcol, h0, hs⟩
    · exfalso
      obtain ⟨i₀, hi₀⟩ := hz
      apply hi₀
      dsimp [Q', Q_pair]
      rw [ite_eq_left hy]
      exact hzero i₀
    · have hcol' : ∀ i : Fin k, Q' i z = θ * (1 + (Real.exp ε - 1) * H.indicator 1 i) := by
        intro i
        dsimp [Q', Q_pair]
        rw [ite_eq_left hy]
        exact hcol i
      have hhigh := (@active_highSet_colScale_of_staircase_form (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩
        ε θ hε hθ H hH Q' z hcol').2.1
      exact ⟨fun hz0 ↦ hhigh.trans (h0 hz0), fun r hzr ↦ hhigh.trans (hs r hzr)⟩
  refine ⟨m, hm, Q', τ, hQ'_mem, hStair, hpost, fun y₁ y₂ hact₁ hact₂ hτ ↦ ?_⟩
  obtain ⟨hy₁, h0₁, hs₁⟩ := hhigh_col y₁ hact₁
  obtain ⟨_, h0₂, hs₂⟩ := hhigh_col y₂ hact₂
  rcases fin_eq_zero_or_succ (e.symm y₁).2 with ht₁ | ⟨r₁, ht₁⟩
  · rw [h0₁ ht₁]
    exact Or.inr (Set.subset_univ _)
  · rcases fin_eq_zero_or_succ (e.symm y₂).2 with ht₂ | ⟨r₂, ht₂⟩
    · rw [h0₂ ht₂]
      exact Or.inl (Set.subset_univ _)
    · rw [hs₁ r₁ ht₁, hs₂ r₂ ht₂, ← hτ]
      rcases le_total r₁ r₂ with hle | hle
      · exact Or.inr fun i hi ↦ le_trans hle hi
      · exact Or.inl fun i hi ↦ le_trans hle hi

/-- Companion to `exists_nested_staircase_refinement` recording preservation of induced output
marginals $Q^\top p$ and $Q^\top q$ under deterministic post-processing. -/
theorem exists_nested_staircase_refinement_pushforward {k : ℕ} (hk : 0 < k) {Y : Type*}
    [Fintype Y] [DecidableEq Y] {ε : ℝ} (hε : 0 < ε) {Q : Fin k → Y → ℝ}
    (hQ : Q ∈ ldpChannelSet (Fin k) Y ε) (p q : Fin k → ℝ) :
    ∃ (m : ℕ) (_ : 0 < m) (Q' : Fin k → Fin m → ℝ) (τ : Fin m → Y),
      Q' ∈ ldpChannelSet (Fin k) (Fin m) ε ∧
      IsStaircase ε Q' ∧
      postProcess τ Q' = Q ∧
      pushforwardDist (postProcess τ Q') p = pushforwardDist Q p ∧
      pushforwardDist (postProcess τ Q') q = pushforwardDist Q q ∧
      ∀ y₁ y₂ : Fin m, IsActiveCol Q' y₁ → IsActiveCol Q' y₂ → τ y₁ = τ y₂ →
        @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q' y₁ ⊆
          @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q' y₂ ∨
        @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q' y₂ ⊆
          @highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q' y₁ := by
  obtain ⟨m, hm, Q', τ, hQ', hStair, hpost, hnest⟩ :=
    exists_nested_staircase_refinement hk hε hQ
  exact ⟨m, hm, Q', τ, hQ', hStair, hpost, by rw [hpost], by rw [hpost], hnest⟩

end NestedStaircaseRefinement

section ExampleStaircaseRefinement

/-- Exact constant row sum $S = 0.7763 + 0.0823\,e$ of the unnormalized $5 \times 10$ staircase
matrix in the $5 \times 2$ staircase refinement example at $\varepsilon = 1$. -/
noncomputable def exampleStaircaseRefinementNorm : ℝ :=
  0.7763 + 0.0823 * Real.exp 1

/-- Unfolding formula for `Papers.arxiv_2606_07443.exampleStaircaseRefinementNorm`. -/
lemma exampleStaircaseRefinementNorm_def :
    exampleStaircaseRefinementNorm = 0.7763 + 0.0823 * Real.exp 1 := by rfl

/-- Positivity of `Papers.arxiv_2606_07443.exampleStaircaseRefinementNorm`. -/
lemma exampleStaircaseRefinementNorm_pos : 0 < exampleStaircaseRefinementNorm := by
  rw [exampleStaircaseRefinementNorm_def]
  linarith [Real.exp_pos 1]

/-- Finite high sets $H_j \subseteq \mathrm{Fin}\,5$ ($j \in \mathrm{Fin}\,10$) for the ten
staircase columns in the $5 \times 2$ refinement example. -/
def exampleStaircaseRefinementHighFinset : Fin 10 → Finset (Fin 5)
  | 0 => Finset.univ
  | 1 => {0, 1, 3, 4}
  | 2 => {1, 3, 4}
  | 3 => {1, 4}
  | 4 => {4}
  | 5 => Finset.univ
  | 6 => {0, 1, 2, 3}
  | 7 => {0, 2, 3}
  | 8 => {0, 2}
  | 9 => {2}

/-- Unfolding formula for `Papers.arxiv_2606_07443.exampleStaircaseRefinementHighFinset`. -/
lemma exampleStaircaseRefinementHighFinset_def (j : Fin 10) :
    exampleStaircaseRefinementHighFinset j =
      match j with
      | 0 => Finset.univ
      | 1 => {0, 1, 3, 4}
      | 2 => {1, 3, 4}
      | 3 => {1, 4}
      | 4 => {4}
      | 5 => Finset.univ
      | 6 => {0, 1, 2, 3}
      | 7 => {0, 2, 3}
      | 8 => {0, 2}
      | 9 => {2} := by
  fin_cases j <;> rfl

/-- High sets $H_j \subseteq \mathrm{Fin}\,5$ ($j \in \mathrm{Fin}\,10$) as sets for the ten
staircase columns in the $5 \times 2$ refinement example. -/
def exampleStaircaseRefinementHighSet (j : Fin 10) : Set (Fin 5) :=
  (exampleStaircaseRefinementHighFinset j : Set (Fin 5))

/-- Unfolding formula for `Papers.arxiv_2606_07443.exampleStaircaseRefinementHighSet`. -/
lemma exampleStaircaseRefinementHighSet_def (j : Fin 10) :
    exampleStaircaseRefinementHighSet j =
      (exampleStaircaseRefinementHighFinset j : Set (Fin 5)) := by rfl

/-- Membership characterization for
`Papers.arxiv_2606_07443.exampleStaircaseRefinementHighSet`. -/
@[simp, grind =]
lemma mem_exampleStaircaseRefinementHighSet_iff {i : Fin 5} {j : Fin 10} :
    i ∈ exampleStaircaseRefinementHighSet j ↔ i ∈ exampleStaircaseRefinementHighFinset j := by
  rfl

/-- Normalized column scales $\theta_j > 0$ ($j \in \mathrm{Fin}\,10$) for the ten staircase
columns in the $5 \times 2$ refinement example at $\varepsilon = 1$. -/
noncomputable def exampleStaircaseRefinementScale : Fin 10 → ℝ
  | 0 => (0.2042 * Real.exp (-1)) / exampleStaircaseRefinementNorm
  | 1 => 0.0151 / exampleStaircaseRefinementNorm
  | 2 => 0.0270 / exampleStaircaseRefinementNorm
  | 3 => 0.0250 / exampleStaircaseRefinementNorm
  | 4 => 0.0152 / exampleStaircaseRefinementNorm
  | 5 => (0.4898 * Real.exp (-1)) / exampleStaircaseRefinementNorm
  | 6 => 0.0152 / exampleStaircaseRefinementNorm
  | 7 => 0.0250 / exampleStaircaseRefinementNorm
  | 8 => 0.0270 / exampleStaircaseRefinementNorm
  | 9 => 0.0151 / exampleStaircaseRefinementNorm

/-- Unfolding formula for `Papers.arxiv_2606_07443.exampleStaircaseRefinementScale`. -/
lemma exampleStaircaseRefinementScale_def (j : Fin 10) :
    exampleStaircaseRefinementScale j =
      match j with
      | 0 => (0.2042 * Real.exp (-1)) / exampleStaircaseRefinementNorm
      | 1 => 0.0151 / exampleStaircaseRefinementNorm
      | 2 => 0.0270 / exampleStaircaseRefinementNorm
      | 3 => 0.0250 / exampleStaircaseRefinementNorm
      | 4 => 0.0152 / exampleStaircaseRefinementNorm
      | 5 => (0.4898 * Real.exp (-1)) / exampleStaircaseRefinementNorm
      | 6 => 0.0152 / exampleStaircaseRefinementNorm
      | 7 => 0.0250 / exampleStaircaseRefinementNorm
      | 8 => 0.0270 / exampleStaircaseRefinementNorm
      | 9 => 0.0151 / exampleStaircaseRefinementNorm := by
  fin_cases j <;> rfl

/-- Positivity of every column scale in `exampleStaircaseRefinementScale`. -/
lemma exampleStaircaseRefinementScale_pos (j : Fin 10) :
    0 < exampleStaircaseRefinementScale j := by
  have hS : 0 < exampleStaircaseRefinementNorm := exampleStaircaseRefinementNorm_pos
  fin_cases j <;> dsimp [exampleStaircaseRefinementScale] <;> positivity

/-- Normalized $5 \times 10$ refined staircase channel $\widetilde{Q} : \mathrm{Fin}\,5 \to
\mathrm{Fin}\,10 \to \mathbb{R}$ at $\varepsilon = 1$. -/
noncomputable def exampleStaircaseRefinementRefined (i : Fin 5) (j : Fin 10) : ℝ :=
  exampleStaircaseRefinementScale j *
    (1 + (Real.exp 1 - 1) * (exampleStaircaseRefinementHighSet j).indicator 1 i)

/-- Unfolding formula for `Papers.arxiv_2606_07443.exampleStaircaseRefinementRefined`. -/
lemma exampleStaircaseRefinementRefined_def :
    exampleStaircaseRefinementRefined = fun i j ↦
      exampleStaircaseRefinementScale j *
        (1 + (Real.exp 1 - 1) * (exampleStaircaseRefinementHighSet j).indicator 1 i) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_07443.exampleStaircaseRefinementRefined`. -/
@[simp, grind =]
lemma exampleStaircaseRefinementRefined_apply (i : Fin 5) (j : Fin 10) :
    exampleStaircaseRefinementRefined i j =
      exampleStaircaseRefinementScale j *
        (1 + (Real.exp 1 - 1) * (exampleStaircaseRefinementHighSet j).indicator 1 i) := by rfl

/-- Deterministic post-processing map $\tau : \mathrm{Fin}\,10 \to \mathrm{Fin}\,2$ merging the
first five columns ($A$) into output $0$ and the last five columns ($B$) into output $1$. -/
def exampleStaircaseRefinementMap (j : Fin 10) : Fin 2 :=
  if j.1 < 5 then 0 else 1

/-- Unfolding formula for `Papers.arxiv_2606_07443.exampleStaircaseRefinementMap`. -/
lemma exampleStaircaseRefinementMap_def :
    exampleStaircaseRefinementMap = fun j : Fin 10 ↦ if j.1 < 5 then (0 : Fin 2) else 1 := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_07443.exampleStaircaseRefinementMap`. -/
@[simp, grind =]
lemma exampleStaircaseRefinementMap_apply (j : Fin 10) :
    exampleStaircaseRefinementMap j = if j.1 < 5 then (0 : Fin 2) else 1 := by rfl

/-- Exact unnormalized numerator matrix $M \in \mathbb{R}^{5 \times 2}$ obtained by summing the
first five columns and last five columns of the unnormalized $5 \times 10$ staircase matrix. -/
noncomputable def exampleStaircaseRefinementNum : Fin 5 → Fin 2 → ℝ
  | 0, 0 => 0.2714 + 0.0151 * Real.exp 1
  | 0, 1 => 0.5049 + 0.0672 * Real.exp 1
  | 1, 0 => 0.2194 + 0.0671 * Real.exp 1
  | 1, 1 => 0.5569 + 0.0152 * Real.exp 1
  | 2, 0 => 0.2865
  | 2, 1 => 0.4898 + 0.0823 * Real.exp 1
  | 3, 0 => 0.2444 + 0.0421 * Real.exp 1
  | 3, 1 => 0.5319 + 0.0402 * Real.exp 1
  | 4, 0 => 0.2042 + 0.0823 * Real.exp 1
  | 4, 1 => 0.5721

/-- Unfolding formula for `Papers.arxiv_2606_07443.exampleStaircaseRefinementNum`. -/
lemma exampleStaircaseRefinementNum_def (i : Fin 5) (y : Fin 2) :
    exampleStaircaseRefinementNum i y =
      match i, y with
      | 0, 0 => 0.2714 + 0.0151 * Real.exp 1
      | 0, 1 => 0.5049 + 0.0672 * Real.exp 1
      | 1, 0 => 0.2194 + 0.0671 * Real.exp 1
      | 1, 1 => 0.5569 + 0.0152 * Real.exp 1
      | 2, 0 => 0.2865
      | 2, 1 => 0.4898 + 0.0823 * Real.exp 1
      | 3, 0 => 0.2444 + 0.0421 * Real.exp 1
      | 3, 1 => 0.5319 + 0.0402 * Real.exp 1
      | 4, 0 => 0.2042 + 0.0823 * Real.exp 1
      | 4, 1 => 0.5721 := by
  fin_cases i <;> fin_cases y <;> rfl

/-- Coarse $5 \times 2$ channel $Q = \tau \circ \widetilde{Q}$ obtained by deterministic
post-processing of `exampleStaircaseRefinementRefined`. -/
noncomputable def exampleStaircaseRefinementChannel : Fin 5 → Fin 2 → ℝ :=
  postProcess exampleStaircaseRefinementMap exampleStaircaseRefinementRefined

/-- Unfolding formula for `Papers.arxiv_2606_07443.exampleStaircaseRefinementChannel`. -/
lemma exampleStaircaseRefinementChannel_def :
    exampleStaircaseRefinementChannel =
      postProcess exampleStaircaseRefinementMap exampleStaircaseRefinementRefined := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_07443.exampleStaircaseRefinementChannel`. -/
@[simp, grind =]
lemma exampleStaircaseRefinementChannel_apply (i : Fin 5) (y : Fin 2) :
    exampleStaircaseRefinementChannel i y =
      postProcess exampleStaircaseRefinementMap exampleStaircaseRefinementRefined i y := by rfl

/-- Four-decimal-place rounded $5 \times 2$ channel matrix displayed in the source example. -/
def exampleStaircaseRefinementApprox : Fin 5 → Fin 2 → ℝ
  | 0, 0 => 0.3124
  | 0, 1 => 0.6876
  | 1, 0 => 0.4017
  | 1, 1 => 0.5983
  | 2, 0 => 0.2865
  | 2, 1 => 0.7135
  | 3, 0 => 0.3588
  | 3, 1 => 0.6412
  | 4, 0 => 0.4279
  | 4, 1 => 0.5721

/-- Unfolding formula for `Papers.arxiv_2606_07443.exampleStaircaseRefinementApprox`. -/
lemma exampleStaircaseRefinementApprox_def (i : Fin 5) (y : Fin 2) :
    exampleStaircaseRefinementApprox i y =
      match i, y with
      | 0, 0 => 0.3124
      | 0, 1 => 0.6876
      | 1, 0 => 0.4017
      | 1, 1 => 0.5983
      | 2, 0 => 0.2865
      | 2, 1 => 0.7135
      | 3, 0 => 0.3588
      | 3, 1 => 0.6412
      | 4, 0 => 0.4279
      | 4, 1 => 0.5721 := by
  fin_cases i <;> fin_cases y <;> rfl

private lemma sum_fin10 (f : Fin 10 → ℝ) :
    ∑ j : Fin 10, f j =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private lemma postProcess_example_zero (Q : Fin 5 → Fin 10 → ℝ) (i : Fin 5) :
    postProcess exampleStaircaseRefinementMap Q i 0 =
      Q i 0 + (Q i 1 + (Q i 2 + (Q i 3 + Q i 4))) := by
  rw [postProcess_apply, Finset.sum_filter, sum_fin10]
  simp only [exampleStaircaseRefinementMap_apply]
  norm_num

private lemma postProcess_example_one (Q : Fin 5 → Fin 10 → ℝ) (i : Fin 5) :
    postProcess exampleStaircaseRefinementMap Q i 1 =
      Q i 5 + (Q i 6 + (Q i 7 + (Q i 8 + Q i 9))) := by
  rw [postProcess_apply, Finset.sum_filter, sum_fin10]
  simp only [exampleStaircaseRefinementMap_apply]
  norm_num

private lemma indicator_coe_finset {α : Type*} [DecidableEq α] (s : Finset α) (x : α) :
    (s : Set α).indicator (1 : α → ℝ) x = if x ∈ s then 1 else 0 := by
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem (Finset.mem_coe.mpr hx), Pi.one_apply, ite_eq_left hx]
  · rw [Set.indicator_of_notMem (Finset.mem_coe.not.mpr hx), ite_eq_right hx]

private lemma refined_col0_eq (i : Fin 5) :
    exampleStaircaseRefinementRefined i 0 = 0.2042 / exampleStaircaseRefinementNorm := by
  rw [exampleStaircaseRefinementRefined_apply, exampleStaircaseRefinementScale_def]
  simp only [exampleStaircaseRefinementHighSet_def, exampleStaircaseRefinementHighFinset_def,
    Finset.coe_univ, Set.indicator_univ, Pi.one_apply, mul_one, add_sub_cancel]
  rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private lemma refined_col5_eq (i : Fin 5) :
    exampleStaircaseRefinementRefined i 5 = 0.4898 / exampleStaircaseRefinementNorm := by
  rw [exampleStaircaseRefinementRefined_apply, exampleStaircaseRefinementScale_def]
  simp only [exampleStaircaseRefinementHighSet_def, exampleStaircaseRefinementHighFinset_def,
    Finset.coe_univ, Set.indicator_univ, Pi.one_apply, mul_one, add_sub_cancel]
  rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private lemma refined_eq_ite (i : Fin 5) (j : Fin 10) :
    exampleStaircaseRefinementRefined i j =
      exampleStaircaseRefinementScale j *
        (if i ∈ exampleStaircaseRefinementHighFinset j then Real.exp 1 else 1) := by
  rw [exampleStaircaseRefinementRefined_apply, exampleStaircaseRefinementHighSet_def,
    indicator_coe_finset]
  by_cases hi : i ∈ exampleStaircaseRefinementHighFinset j
  · rw [ite_eq_left hi, ite_eq_left hi]
    ring
  · rw [ite_eq_right hi, ite_eq_right hi]
    ring

private lemma channel_eq_div_zero (i : Fin 5) :
    exampleStaircaseRefinementChannel i 0 =
      exampleStaircaseRefinementNum i 0 / exampleStaircaseRefinementNorm := by
  rw [exampleStaircaseRefinementChannel_apply]
  fin_cases i <;>
    dsimp only <;>
    rw [postProcess_example_zero, refined_col0_eq] <;>
    simp only [refined_eq_ite, exampleStaircaseRefinementScale_def,
      exampleStaircaseRefinementHighFinset_def, exampleStaircaseRefinementNum_def,
      Finset.mem_insert, Finset.mem_singleton] <;>
    norm_num <;>
    ring

private lemma channel_eq_div_one (i : Fin 5) :
    exampleStaircaseRefinementChannel i 1 =
      exampleStaircaseRefinementNum i 1 / exampleStaircaseRefinementNorm := by
  rw [exampleStaircaseRefinementChannel_apply]
  fin_cases i <;>
    dsimp only <;>
    rw [postProcess_example_one, refined_col5_eq] <;>
    simp only [refined_eq_ite, exampleStaircaseRefinementScale_def,
      exampleStaircaseRefinementHighFinset_def, exampleStaircaseRefinementNum_def,
      Finset.mem_insert, Finset.mem_singleton] <;>
    norm_num <;>
    ring

/-- Exact rational-linear evaluation of `exampleStaircaseRefinementChannel i y` normalized by
`exampleStaircaseRefinementNorm`. -/
theorem exampleStaircaseRefinementChannel_eq_div (i : Fin 5) (y : Fin 2) :
    exampleStaircaseRefinementChannel i y =
      exampleStaircaseRefinementNum i y / exampleStaircaseRefinementNorm := by
  fin_cases y
  · exact channel_eq_div_zero i
  · exact channel_eq_div_one i

/-- The refined $5 \times 10$ channel `exampleStaircaseRefinementRefined` is a staircase
channel at $\varepsilon = 1$, and every column $j \in \mathrm{Fin}\,10$ is active with high set
`exampleStaircaseRefinementHighSet j` and scale `exampleStaircaseRefinementScale j`. -/
theorem exampleStaircaseRefinementRefined_isStaircase :
    IsStaircase 1 exampleStaircaseRefinementRefined ∧
      ∀ j : Fin 10,
        IsActiveCol exampleStaircaseRefinementRefined j ∧
        @highSet (Fin 5) (Fin 10) _ ⟨⟨0, by decide⟩⟩ exampleStaircaseRefinementRefined j =
          exampleStaircaseRefinementHighSet j ∧
        @colScale (Fin 5) (Fin 10) _ ⟨⟨0, by decide⟩⟩ 1 exampleStaircaseRefinementRefined j =
          exampleStaircaseRefinementScale j := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  refine ⟨isStaircase_of_staircase_form h1 fun j ↦
      Or.inr ⟨exampleStaircaseRefinementScale j, exampleStaircaseRefinementHighSet j,
        exampleStaircaseRefinementScale_pos j, fun _ ↦ rfl⟩, fun j ↦ ?_⟩
  have hne : (exampleStaircaseRefinementHighSet j).Nonempty := by
    rw [exampleStaircaseRefinementHighSet_def, Finset.coe_nonempty]
    fin_cases j <;> simp only [exampleStaircaseRefinementHighFinset_def] <;> decide
  exact @active_highSet_colScale_of_staircase_form (Fin 5) (Fin 10) _ ⟨⟨0, by decide⟩⟩
    1 (exampleStaircaseRefinementScale j) h1 (exampleStaircaseRefinementScale_pos j)
    (exampleStaircaseRefinementHighSet j) hne exampleStaircaseRefinementRefined j (fun _ ↦ rfl)

/-- The refined $5 \times 10$ channel `exampleStaircaseRefinementRefined` belongs to
`ldpChannelSet (Fin 5) (Fin 10) 1`. -/
theorem exampleStaircaseRefinementRefined_mem_ldpChannelSet :
    exampleStaircaseRefinementRefined ∈ ldpChannelSet (Fin 5) (Fin 10) 1 := by
  rw [mem_ldpChannelSet_iff]
  refine ⟨?_, (isStaircase_iff.mp exampleStaircaseRefinementRefined_isStaircase.1).1⟩
  rw [InformationTheory.isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [exampleStaircaseRefinementRefined_apply]
    have hθ : 0 ≤ exampleStaircaseRefinementScale j := (exampleStaircaseRefinementScale_pos j).le
    have hexp : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
    have hind : 0 ≤ (exampleStaircaseRefinementHighSet j).indicator (1 : Fin 5 → ℝ) i :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) i
    positivity
  · have hsum_two : ∑ j : Fin 10, exampleStaircaseRefinementRefined i j =
        exampleStaircaseRefinementChannel i 0 + exampleStaircaseRefinementChannel i 1 := by
      rw [sum_fin10, exampleStaircaseRefinementChannel_apply,
        exampleStaircaseRefinementChannel_apply, postProcess_example_zero, postProcess_example_one]
      ring
    rw [hsum_two, exampleStaircaseRefinementChannel_eq_div,
      exampleStaircaseRefinementChannel_eq_div, ← add_div]
    have hnum_sum :
        exampleStaircaseRefinementNum i 0 + exampleStaircaseRefinementNum i 1 =
          exampleStaircaseRefinementNorm := by
      fin_cases i <;>
        simp only [exampleStaircaseRefinementNum_def, exampleStaircaseRefinementNorm_def] <;>
        ring
    rw [hnum_sum, div_self exampleStaircaseRefinementNorm_pos.ne']

/-- The post-processed $5 \times 2$ channel `exampleStaircaseRefinementChannel` belongs to
`ldpChannelSet (Fin 5) (Fin 2) 1`. -/
theorem exampleStaircaseRefinementChannel_mem_ldpChannelSet :
    exampleStaircaseRefinementChannel ∈ ldpChannelSet (Fin 5) (Fin 2) 1 :=
  postProcess_mem_ldpChannelSet exampleStaircaseRefinementMap
    exampleStaircaseRefinementRefined_mem_ldpChannelSet

/-- Nestedness of the high sets in `exampleStaircaseRefinementRefined` both along the explicit
chains for outputs $0$ and $1$ and for all pairs of columns merged by
`exampleStaircaseRefinementMap`. -/
theorem exampleStaircaseRefinement_nested_highSets :
    (exampleStaircaseRefinementHighSet 4 ⊆ exampleStaircaseRefinementHighSet 3 ∧
      exampleStaircaseRefinementHighSet 3 ⊆ exampleStaircaseRefinementHighSet 2 ∧
      exampleStaircaseRefinementHighSet 2 ⊆ exampleStaircaseRefinementHighSet 1 ∧
      exampleStaircaseRefinementHighSet 1 ⊆ exampleStaircaseRefinementHighSet 0) ∧
    (exampleStaircaseRefinementHighSet 9 ⊆ exampleStaircaseRefinementHighSet 8 ∧
      exampleStaircaseRefinementHighSet 8 ⊆ exampleStaircaseRefinementHighSet 7 ∧
      exampleStaircaseRefinementHighSet 7 ⊆ exampleStaircaseRefinementHighSet 6 ∧
      exampleStaircaseRefinementHighSet 6 ⊆ exampleStaircaseRefinementHighSet 5) ∧
    (∀ y₁ y₂ : Fin 10,
      exampleStaircaseRefinementMap y₁ = exampleStaircaseRefinementMap y₂ →
        @highSet (Fin 5) (Fin 10) _ ⟨⟨0, by decide⟩⟩ exampleStaircaseRefinementRefined y₁ ⊆
          @highSet (Fin 5) (Fin 10) _ ⟨⟨0, by decide⟩⟩ exampleStaircaseRefinementRefined y₂ ∨
        @highSet (Fin 5) (Fin 10) _ ⟨⟨0, by decide⟩⟩ exampleStaircaseRefinementRefined y₂ ⊆
          @highSet (Fin 5) (Fin 10) _ ⟨⟨0, by decide⟩⟩ exampleStaircaseRefinementRefined y₁) := by
  have hsub : ∀ j₁ j₂ : Fin 10,
      exampleStaircaseRefinementHighFinset j₁ ⊆ exampleStaircaseRefinementHighFinset j₂ →
        exampleStaircaseRefinementHighSet j₁ ⊆ exampleStaircaseRefinementHighSet j₂ :=
    fun j₁ j₂ h ↦ Finset.coe_subset.mpr h
  refine ⟨⟨hsub 4 3 (by decide), hsub 3 2 (by decide), hsub 2 1 (by decide),
    hsub 1 0 (by decide)⟩, ⟨hsub 9 8 (by decide), hsub 8 7 (by decide), hsub 7 6 (by decide),
    hsub 6 5 (by decide)⟩, fun y₁ y₂ hmap ↦ ?_⟩
  rw [(exampleStaircaseRefinementRefined_isStaircase.2 y₁).2.1,
    (exampleStaircaseRefinementRefined_isStaircase.2 y₂).2.1]
  fin_cases y₁ <;> fin_cases y₂
  all_goals
    simp only [exampleStaircaseRefinementMap_apply] at hmap
    try contradiction
  all_goals
    first
    | exact Or.inl (hsub _ _ (by decide))
    | exact Or.inr (hsub _ _ (by decide))

/-- Every entry of `exampleStaircaseRefinementChannel` agrees within $10^{-3}$ with the
rounded $5 \times 2$ matrix `exampleStaircaseRefinementApprox` displayed in the source. -/
theorem exampleStaircaseRefinementChannel_approx (i : Fin 5) (y : Fin 2) :
    |exampleStaircaseRefinementChannel i y - exampleStaircaseRefinementApprox i y| <
      1 / 1000 := by
  have hS : 0 < exampleStaircaseRefinementNorm := exampleStaircaseRefinementNorm_pos
  have he_gt := Real.exp_one_gt_d9
  have he_lt := Real.exp_one_lt_d9
  rw [exampleStaircaseRefinementChannel_eq_div, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
    div_lt_iff₀ hS, lt_div_iff₀ hS]
  fin_cases i <;> fin_cases y <;>
    simp only [exampleStaircaseRefinementNum_def, exampleStaircaseRefinementApprox_def,
      exampleStaircaseRefinementNorm_def] <;>
    constructor <;> linarith

/-- The post-processed $5 \times 2$ channel `exampleStaircaseRefinementChannel` is not itself a
staircase channel at $\varepsilon = 1$. -/
theorem exampleStaircaseRefinementChannel_not_isStaircase :
    ¬ IsStaircase 1 exampleStaircaseRefinementChannel := by
  intro hS
  have hact : IsActiveCol exampleStaircaseRefinementChannel 0 := by
    rw [isActiveCol_iff]
    refine ⟨2, ?_⟩
    rw [exampleStaircaseRefinementChannel_eq_div, exampleStaircaseRefinementNum_def]
    exact (div_pos (by norm_num) exampleStaircaseRefinementNorm_pos).ne'
  have hratio := (isStaircase_iff.mp hS).2 0 hact 0 2
  have hS_ne : exampleStaircaseRefinementNorm ≠ 0 := exampleStaircaseRefinementNorm_pos.ne'
  have hdiv : exampleStaircaseRefinementChannel 0 0 / exampleStaircaseRefinementChannel 2 0 =
      (0.2714 + 0.0151 * Real.exp 1) / 0.2865 := by
    rw [exampleStaircaseRefinementChannel_eq_div, exampleStaircaseRefinementChannel_eq_div,
      exampleStaircaseRefinementNum_def, exampleStaircaseRefinementNum_def]
    field_simp [hS_ne]
  rw [hdiv] at hratio
  have he_gt := Real.exp_one_gt_d9
  have he_lt := Real.exp_one_lt_d9
  have hexp_neg_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  rcases hratio with heq | heq | heq
  · rw [div_eq_iff (by norm_num : (0.2865 : ℝ) ≠ 0)] at heq
    linarith
  · rw [div_eq_one_iff_eq (by norm_num : (0.2865 : ℝ) ≠ 0)] at heq
    linarith
  · rw [div_eq_iff (by norm_num : (0.2865 : ℝ) ≠ 0)] at heq
    linarith

end ExampleStaircaseRefinement

end Papers.arxiv_2606_07443
