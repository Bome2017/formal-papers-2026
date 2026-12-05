module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takumi Jimbo, Tomomi Matsui, "Approximating
   the Shapley Value of Minimum Cost Spanning Tree Games: An FPRAS for Saving Games",
   arXiv:2603.22843, https://arxiv.org/abs/2603.22843. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22843.NullPlayer
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 0–1 Threshold Decomposition of MCST and MCST-Saving Games

This module formalizes the threshold decomposition of Section 4.2 (`main.tex:1216-1326`) of
Jimbo–Matsui (`arXiv:2603.22843`), including an unconditional proof of the Norde–Moretti–Tijs
decomposition theorem (`Theorem:0-1Decomp`) under standard Lean axioms via `isMST_of_monotone_comp`.

## Main definitions

* `Papers.arxiv_2603_22843.nonDiagEdges`: the edge set of `K[N_r]`.
* `Papers.arxiv_2603_22843.posEdgeWeights`: the set `{γ₁, …, γ_H}` of distinct positive edge
  weights of `⟨K[N_r], w⟩`.
* `Papers.arxiv_2603_22843.numPosWeights`: the count `H = |posEdgeWeights w|`.
* `Papers.arxiv_2603_22843.sortedPosWeight`, `weightLevel`, `weightDiff`: sorted positive
  weights `0 = γ₀ < γ₁ < ⋯ < γ_H` and consecutive gaps `γ_h - γ_{h-1} > 0`.
* `Papers.arxiv_2603_22843.thresholdWeight`: the 0–1 threshold weight `w^[h]`.

## Main results

* `Papers.arxiv_2603_22843.numPosWeights_le`: `H ≤ n * (n + 1) / 2` (`main.tex:1233`).
* `Papers.arxiv_2603_22843.weight_eq_sum_thresholdWeight`: telescoping identity
  `w(e) = ∑_h (γ_h - γ_{h-1}) w^[h](e)` (`main.tex:1248-1250`).
* `Papers.arxiv_2603_22843.theorem_zeroOne_decomp_cost` and
  `Papers.arxiv_2603_22843.theorem_zeroOne_decomp_shapley`: **Theorem 4.5**
  (`Theorem:0-1Decomp`, `main.tex:1258-1272`; Norde–Moretti–Tijs 2004).
* `Papers.arxiv_2603_22843.cor_decomp_saving` and
  `Papers.arxiv_2603_22843.cor_decomp_shapley`: **Corollary 4.6**
  (`Cor:decomp`, `main.tex:1290-1303`).
-/

public section

namespace Papers.arxiv_2603_22843

open Cslib.GameTheory SimpleGraph

/-! ### Distinct positive edge weights and 0–1 threshold layers -/

/-- The finite set of all undirected edges of `K[N_r]` (non-diagonal pairs in `Sym2 (Option N)`). -/
def nonDiagEdges {N : Type*} [Fintype N] [DecidableEq N] : Finset (Sym2 (Option N)) :=
  Finset.univ.filter (fun e => ¬ e.IsDiag)

/-- The complete graph `K[N_r]` has `n * (n + 1) / 2` edges (`main.tex:1233`). -/
theorem card_nonDiagEdges {N : Type*} [Fintype N] [DecidableEq N] :
    (nonDiagEdges (N := N)).card = Fintype.card N * (Fintype.card N + 1) / 2 := by
  classical
  have hdiag : Finset.univ.filter (fun e : Sym2 (Option N) => e.IsDiag) =
      Finset.univ.image Sym2.diag := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Sym2.mk_isDiag_iff]
      constructor
      · rintro rfl; exact ⟨u, rfl⟩
      · rintro ⟨a, ha⟩
        rcases Sym2.eq_iff.mp ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hcard_diag : (Finset.univ.filter (fun e : Sym2 (Option N) => e.IsDiag)).card =
      Fintype.card N + 1 := by
    rw [hdiag, Finset.card_image_of_injective _ Sym2.diag_injective, Finset.card_univ,
      Fintype.card_option]
  have hpart : (nonDiagEdges (N := N)).card +
      (Finset.univ.filter (fun e : Sym2 (Option N) => e.IsDiag)).card =
      Fintype.card (Sym2 (Option N)) := by
    have hdisj : Disjoint (nonDiagEdges (N := N))
        (Finset.univ.filter (fun e : Sym2 (Option N) => e.IsDiag)) := by
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      exact (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
    have hunion : nonDiagEdges (N := N) ∪
        Finset.univ.filter (fun e : Sym2 (Option N) => e.IsDiag) = Finset.univ := by
      ext e
      simp only [nonDiagEdges, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact em' e.IsDiag
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hsym2 : Fintype.card (Sym2 (Option N)) =
      (Fintype.card N + 1) * (Fintype.card N + 2) / 2 := by
    rw [Sym2.card, Fintype.card_option, Nat.choose_two_right]
    congr 1
    have hsub : Fintype.card N + 1 + 1 - 1 = Fintype.card N + 1 := by omega
    rw [hsub]
    ring
  have hmul : (Fintype.card N + 1) * (Fintype.card N + 2) =
      Fintype.card N * (Fintype.card N + 1) + 2 * (Fintype.card N + 1) := by ring
  rw [hcard_diag, hsym2, hmul, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)] at hpart
  omega

/-- The set `{γ₁, …, γ_H}` of distinct positive edge weights of `⟨K[N_r], w⟩`
(`main.tex:1226-1231`). -/
noncomputable def posEdgeWeights {N : Type*} [Fintype N] [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) : Finset ℝ :=
  (nonDiagEdges.image w).filter (0 < ·)

/-- Membership characterization for `posEdgeWeights w`. -/
theorem mem_posEdgeWeights_iff {N : Type*} [Fintype N] [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) (γ : ℝ) :
    γ ∈ posEdgeWeights w ↔ ∃ e : Sym2 (Option N), ¬ e.IsDiag ∧ w e = γ ∧ 0 < γ := by
  classical
  simp only [posEdgeWeights, nonDiagEdges, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨e, he, rfl⟩, hpos⟩
    exact ⟨e, he, rfl, hpos⟩
  · rintro ⟨e, he, rfl, hpos⟩
    exact ⟨⟨e, he, rfl⟩, hpos⟩

/-- The number `H` of distinct positive edge weights of `⟨K[N_r], w⟩` (`main.tex:1228-1233`). -/
noncomputable def numPosWeights {N : Type*} [Fintype N] [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) : ℕ :=
  (posEdgeWeights w).card

/-- Any subset of `posEdgeWeights w` has cardinality at most `numPosWeights w`. -/
theorem card_le_numPosWeights {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} {s : Finset ℝ} (hs : s ⊆ posEdgeWeights w) :
    s.card ≤ numPosWeights w :=
  Finset.card_le_card hs

/-- `H ≤ n * (n + 1) / 2` (`main.tex:1233`). -/
theorem numPosWeights_le {N : Type*} [Fintype N] [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) :
    numPosWeights w ≤ Fintype.card N * (Fintype.card N + 1) / 2 := by
  classical
  calc numPosWeights w
      ≤ (nonDiagEdges.image w).card := Finset.card_filter_le _ _
    _ ≤ (nonDiagEdges (N := N)).card := Finset.card_image_le
    _ = Fintype.card N * (Fintype.card N + 1) / 2 := card_nonDiagEdges

/-- Sorted distinct positive edge weights `γ₁ < γ₂ < ⋯ < γ_H` indexed by `Fin H`
(`main.tex:1232`). -/
noncomputable def sortedPosWeight {N : Type*} [Fintype N] [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) : Fin (numPosWeights w) ↪o ℝ :=
  (posEdgeWeights w).orderEmbOfFin rfl

/-- `sortedPosWeight w h` belongs to `posEdgeWeights w`. -/
theorem sortedPosWeight_mem {N : Type*} [Fintype N] [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) (h : Fin (numPosWeights w)) :
    sortedPosWeight w h ∈ posEdgeWeights w :=
  Finset.orderEmbOfFin_mem (posEdgeWeights w)
    (show (posEdgeWeights w).card = numPosWeights w from rfl) h

/-- Every sorted positive edge weight is strictly positive (`0 < γ_h`). -/
theorem sortedPosWeight_pos {N : Type*} [Fintype N] [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) (h : Fin (numPosWeights w)) :
    0 < sortedPosWeight w h := by
  obtain ⟨_, _, _, hpos⟩ := (mem_posEdgeWeights_iff w _).mp (sortedPosWeight_mem w h)
  exact hpos

/-- Every element of `posEdgeWeights w` is realized as `sortedPosWeight w h` for some `h`. -/
theorem exists_sortedPosWeight_eq {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} {γ : ℝ} (hγ : γ ∈ posEdgeWeights w) :
    ∃ h : Fin (numPosWeights w), sortedPosWeight w h = γ := by
  have hrange : Set.range (sortedPosWeight w) = (posEdgeWeights w : Set ℝ) :=
    Finset.range_orderEmbOfFin (posEdgeWeights w)
      (show (posEdgeWeights w).card = numPosWeights w from rfl)
  have hmem : γ ∈ Set.range (sortedPosWeight w) := by
    rw [hrange]
    exact hγ
  exact hmem

/-- Extended level sequence `γ₀ = 0 < γ₁ < ⋯ < γ_H` indexed by `Fin (H + 1)`
(`main.tex:1232-1234`). -/
noncomputable def weightLevel {N : Type*} [Fintype N] [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) : Fin (numPosWeights w + 1) → ℝ :=
  Fin.cases 0 (fun h => sortedPosWeight w h)

@[simp]
theorem weightLevel_zero {N : Type*} [Fintype N] [DecidableEq N] (w : Sym2 (Option N) → ℝ) :
    weightLevel w 0 = 0 := by
  simp [weightLevel]

@[simp]
theorem weightLevel_succ {N : Type*} [Fintype N] [DecidableEq N] (w : Sym2 (Option N) → ℝ)
    (h : Fin (numPosWeights w)) :
    weightLevel w h.succ = sortedPosWeight w h := by
  simp [weightLevel]

/-- `weightLevel w` is strictly increasing: `0 = γ₀ < γ₁ < ⋯ < γ_H`. -/
theorem weightLevel_strictMono {N : Type*} [Fintype N] [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) :
    StrictMono (weightLevel w) := by
  intro a b hab
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => exact absurd hab (lt_irrefl _)
    | succ b' =>
      rw [weightLevel_zero, weightLevel_succ]
      exact sortedPosWeight_pos w b'
  | succ a' =>
    cases b using Fin.cases with
    | zero => exact absurd hab (not_lt_of_ge (Fin.zero_le _))
    | succ b' =>
      rw [weightLevel_succ, weightLevel_succ]
      exact (sortedPosWeight w).strictMono (Fin.succ_lt_succ_iff.mp hab)

/-- Consecutive level gap `γ_h - γ_{h-1}` (`main.tex:1248`). -/
noncomputable def weightDiff {N : Type*} [Fintype N] [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) (h : Fin (numPosWeights w)) : ℝ :=
  weightLevel w h.succ - weightLevel w h.castSucc

/-- Every consecutive level gap `γ_h - γ_{h-1}` is strictly positive. -/
theorem weightDiff_pos {N : Type*} [Fintype N] [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) (h : Fin (numPosWeights w)) :
    0 < weightDiff w h := by
  rw [weightDiff]
  have hlt : weightLevel w h.castSucc < weightLevel w h.succ :=
    weightLevel_strictMono w Fin.castSucc_lt_succ
  linarith

/-- The 0–1 threshold edge-weight function `w^[h]` (`main.tex:1236-1246`):
`w^[h](e) = 1` if `γ_h ≤ w(e)` and `0` otherwise. -/
noncomputable def thresholdWeight {N : Type*} [Fintype N] [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) (h : Fin (numPosWeights w)) (e : Sym2 (Option N)) : ℝ :=
  if sortedPosWeight w h ≤ w e then 1 else 0

/-- Evaluation lemma for `thresholdWeight`. -/
theorem thresholdWeight_apply {N : Type*} [Fintype N] [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) (h : Fin (numPosWeights w)) (e : Sym2 (Option N)) :
    thresholdWeight w h e = if sortedPosWeight w h ≤ w e then 1 else 0 := by
  classical
  rfl

/-- Each threshold weight `w^[h]` is a 0–1 edge weight function. -/
theorem thresholdWeight_isZeroOne {N : Type*} [Fintype N] [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) (h : Fin (numPosWeights w)) :
    IsZeroOneWeight (thresholdWeight w h) := by
  rw [isZeroOneWeight_iff]
  intro e _
  rw [thresholdWeight_apply]
  split_ifs <;> simp

/-- **Telescoping weight decomposition** (`main.tex:1248-1250`): for every non-diagonal edge `e`
of a non-negatively weighted complete graph `⟨K[N_r], w⟩`,
`w(e) = ∑_{h=1}^H (γ_h - γ_{h-1}) w^[h](e)`. -/
theorem weight_eq_sum_thresholdWeight {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} (hw : IsNonnegWeight w)
    {e : Sym2 (Option N)} (he : ¬ e.IsDiag) :
    w e = ∑ h : Fin (numPosWeights w), weightDiff w h * thresholdWeight w h e := by
  classical
  have hnonneg : 0 ≤ w e := isNonnegWeight_iff.mp hw e he
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · rw [← hzero]
    symm
    refine Finset.sum_eq_zero fun h _ => ?_
    have hlt : ¬ sortedPosWeight w h ≤ w e := by linarith [sortedPosWeight_pos w h]
    rw [thresholdWeight_apply]
    simp [hlt]
  · have hmem : w e ∈ posEdgeWeights w := (mem_posEdgeWeights_iff w (w e)).mpr ⟨e, he, rfl, hpos⟩
    obtain ⟨k, hk⟩ := exists_sortedPosWeight_eq hmem
    have hterm : ∀ h : Fin (numPosWeights w),
        weightDiff w h * thresholdWeight w h e = if h ≤ k then weightDiff w h else 0 := by
      intro h
      rw [thresholdWeight_apply, ← hk]
      have hiff : sortedPosWeight w h ≤ sortedPosWeight w k ↔ h ≤ k :=
        (sortedPosWeight w).le_iff_le
      by_cases hle : h ≤ k
      · simp [hiff.mpr hle, hle]
      · simp [mt hiff.mp hle, hle]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    have htele :
        ∑ h ∈ Finset.univ.filter (fun h : Fin (numPosWeights w) => h ≤ k), weightDiff w h =
        ∑ m ∈ Finset.range (k.1 + 1),
          (if hm : m < numPosWeights w then
            weightLevel w ⟨m + 1, Nat.succ_lt_succ hm⟩ - weightLevel w ⟨m, Nat.lt_succ_of_lt hm⟩
          else 0) := by
      refine Finset.sum_bij (fun h _ => h.1) ?_ ?_ ?_ ?_
      · intro h hh
        rw [Finset.mem_filter] at hh
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le hh.2
      · intro h₁ _ h₂ _ heq
        exact Fin.ext heq
      · intro m hm
        rw [Finset.mem_range] at hm
        have hlt : m < numPosWeights w := lt_of_le_of_lt (Nat.le_of_lt_succ hm) k.2
        refine ⟨⟨m, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ hm⟩, rfl⟩
      · intro h _
        rw [dite_eq_left h.2, weightDiff]
        rfl
    rw [htele]
    let g : ℕ → ℝ := fun m =>
      if hm : m < numPosWeights w + 1 then weightLevel w ⟨m, hm⟩ else 0
    have hcongr : ∀ m ∈ Finset.range (k.1 + 1),
        (if hm : m < numPosWeights w then
          weightLevel w ⟨m + 1, Nat.succ_lt_succ hm⟩ - weightLevel w ⟨m, Nat.lt_succ_of_lt hm⟩
        else 0) = g (m + 1) - g m := by
      intro m hm
      rw [Finset.mem_range] at hm
      have hlt : m < numPosWeights w := lt_of_le_of_lt (Nat.le_of_lt_succ hm) k.2
      have hlt1 : m + 1 < numPosWeights w + 1 := Nat.succ_lt_succ hlt
      have hlt0 : m < numPosWeights w + 1 := Nat.lt_succ_of_lt hlt
      simp only [g, hlt, hlt1, hlt0, ↓reduceDIte]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_range_sub]
    have hk1 : k.1 + 1 < numPosWeights w + 1 := Nat.succ_lt_succ k.2
    have h0 : 0 < numPosWeights w + 1 := Nat.succ_pos _
    simp only [g, hk1, h0, ↓reduceDIte]
    have hsucc : (⟨k.1 + 1, hk1⟩ : Fin (numPosWeights w + 1)) = k.succ := rfl
    have hzero' : (⟨0, h0⟩ : Fin (numPosWeights w + 1)) = 0 := rfl
    rw [hsucc, hzero', weightLevel_succ, weightLevel_zero, sub_zero, hk]

/-! ### Theorem 4.5 (`Theorem:0-1Decomp`) and Corollary 4.6 (`Cor:decomp`) -/

/-- Pointwise 0–1 threshold decomposition of MCST coalition cost `c(S)`. -/
theorem mcstCost_eq_sum_thresholdCost {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} (hw : IsNonnegWeight w) (S : Finset N) :
    mcstCost w S =
      ∑ h : Fin (numPosWeights w), weightDiff w h * mcstCost (thresholdWeight w h) S := by
  classical
  obtain ⟨T, hMST, hEq⟩ := exists_isMST_coalition w S
  have hMST_h : ∀ h : Fin (numPosWeights w),
      IsMST (⊤ : SimpleGraph (CoalitionVert S))
        (coalitionWeight (thresholdWeight w h) S) T := by
    intro h
    let f : ℝ → ℝ := fun x => if sortedPosWeight w h ≤ x then 1 else 0
    have hf : Monotone f := by
      intro a b hab
      dsimp only [f]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (h1.trans hab) h2
      · norm_num
      · exact le_rfl
    have hcomp : coalitionWeight (thresholdWeight w h) S = f ∘ coalitionWeight w S := by
      funext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [coalitionWeight_mk, Function.comp_apply, f, thresholdWeight_apply]
    rw [hcomp]
    exact isMST_of_monotone_comp hMST hf
  rw [← hEq, edgeWeightSum_eq_sum_edgeFinset]
  have hsum_h : ∀ h : Fin (numPosWeights w),
      mcstCost (thresholdWeight w h) S =
        ∑ e ∈ T.edgeFinset, coalitionWeight (thresholdWeight w h) S e := by
    intro h
    rw [mcstCost_eq_of_isMST (hMST_h h), edgeWeightSum_eq_sum_edgeFinset]
  simp_rw [hsum_h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ u v =>
    have hne : u ≠ v := (T.mem_edgeSet.mp (mem_edgeFinset.mp he)).ne
    have hne' : coalitionEmb S u ≠ coalitionEmb S v := (coalitionEmb S).injective.ne hne
    have hnd : ¬ (s(coalitionEmb S u, coalitionEmb S v) : Sym2 (Option N)).IsDiag := by
      simpa [Sym2.mk_isDiag_iff] using hne'
    simpa [coalitionWeight_mk] using weight_eq_sum_thresholdWeight hw hnd

/-- **Theorem 4.5 (1)** (`Theorem:0-1Decomp`, `main.tex:1258-1265`; Norde–Moretti–Tijs 2004):
the MCST game `(N, c)` defined by a non-negatively weighted complete graph admits the exact
0–1 threshold decomposition `c = ∑_{h=1}^H (γ_h - γ_{h-1}) c^[h]`. -/
theorem theorem_zeroOne_decomp_cost {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} (hw : IsNonnegWeight w) :
    mcstGame w =
      ∑ h : Fin (numPosWeights w), weightDiff w h • mcstGame (thresholdWeight w h) := by
  ext S
  simp [mcstCost_eq_sum_thresholdCost hw S]

/-- **Theorem 4.5 (2)** (`Theorem:0-1Decomp`, `main.tex:1267-1271`):
the Shapley value `φ` of the MCST game `(N, c)` decomposes as
`φ = ∑_{h=1}^H (γ_h - γ_{h-1}) φ^[h]`. -/
theorem theorem_zeroOne_decomp_shapley {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} (hw : IsNonnegWeight w) (i : N) :
    shapleyValue (mcstGame w) i =
      ∑ h : Fin (numPosWeights w),
        weightDiff w h * shapleyValue (mcstGame (thresholdWeight w h)) i := by
  rw [theorem_zeroOne_decomp_cost hw, shapleyValue_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  exact shapleyValue_smul (weightDiff w h) (mcstGame (thresholdWeight w h)) i

/-- **Corollary 4.6 (1)** (`Cor:decomp`, `main.tex:1290-1295`):
the MCST-saving game `(N, v)` decomposes as `v = ∑_{h=1}^H (γ_h - γ_{h-1}) v^[h]`. -/
theorem cor_decomp_saving {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} (hw : IsNonnegWeight w) (S : Finset N) :
    (mcstSavingGame w).val S =
      ∑ h : Fin (numPosWeights w),
        weightDiff w h * (mcstSavingGame (thresholdWeight w h)).val S := by
  simp_rw [mcstSavingGame_val_eq, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm, mcstCost_eq_sum_thresholdCost hw S]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact weight_eq_sum_thresholdWeight hw (by simp [Sym2.mk_isDiag_iff])

/-- **Corollary 4.6 (2)** (`Cor:decomp`, `main.tex:1296-1302`):
the Shapley value `ϕ` of the MCST-saving game `(N, v)` decomposes as
`ϕ = ∑_{h=1}^H (γ_h - γ_{h-1}) ϕ^[h]`. -/
theorem cor_decomp_shapley {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} (hw : IsNonnegWeight w) (i : N) :
    coopShapleyValue (mcstSavingGame w) i =
      ∑ h : Fin (numPosWeights w),
        weightDiff w h * coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i :=
  coopShapleyValue_eq_sum_smul (mcstSavingGame w) Finset.univ (weightDiff w)
    (fun h => mcstSavingGame (thresholdWeight w h)) (cor_decomp_saving hw) i

/-- Pointwise marginal-contribution decomposition (`main.tex:1458-1479`):
`Merg(π, i) = ∑_{h=1}^H (γ_h - γ_{h-1}) Merg^[h](π, i)`. -/
theorem marginalContribution_eq_sum_threshold {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} (hw : IsNonnegWeight w)
    (π : Fin (Fintype.card N) ≃ N) (i : N) :
    marginalContribution (mcstSavingGame w) π i =
      ∑ h : Fin (numPosWeights w),
        weightDiff w h * marginalContribution (mcstSavingGame (thresholdWeight w h)) π i := by
  simp only [marginalContribution_eq, cor_decomp_saving hw, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  ring

/-- The set `ℋ_i = {h | ϕ^[h]_i ≠ 0}` of active threshold layers for player `i`
(`main.tex:1438-1441`). -/
noncomputable def activeLayers {N : Type*} [Fintype N] [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) (i : N) : Finset (Fin (numPosWeights w)) :=
  Finset.univ.filter (fun h => coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i ≠ 0)

/-- Membership characterization for `activeLayers w i`. -/
theorem mem_activeLayers_iff {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} {i : N} {h : Fin (numPosWeights w)} :
    h ∈ activeLayers w i ↔ coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i ≠ 0 := by
  classical
  simp [activeLayers]

/-- If player `i` is non-null in a non-negatively weighted MCST-saving game, then `ℋ_i` is
nonempty (`main.tex:1442-1443`) and in particular `1 ≤ H`. -/
theorem activeLayers_nonempty_of_not_isNullPlayer {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} (hw : IsNonnegWeight w) {i : N}
    (hnonnull : ¬ IsNullPlayer (mcstSavingGame w) i) :
    (activeLayers w i).Nonempty := by
  classical
  have hne : coopShapleyValue (mcstSavingGame w) i ≠ 0 :=
    mt (lemma_null_iff_shapley_eq_zero w i).mpr hnonnull
  rw [cor_decomp_shapley hw i] at hne
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  apply hne
  refine Finset.sum_eq_zero fun h _ => ?_
  have hzero : coopShapleyValue (mcstSavingGame (thresholdWeight w h)) i = 0 := by
    by_contra hne'
    have hmem : h ∈ activeLayers w i := by
      simp [activeLayers, hne']
    rw [hemp] at hmem
    exact Finset.notMem_empty h hmem
  rw [hzero, mul_zero]

/-- If `i` is non-null in a non-negatively weighted MCST-saving game, then `1 ≤ H`. -/
theorem one_le_numPosWeights_of_not_isNullPlayer {N : Type*} [Fintype N] [DecidableEq N]
    {w : Sym2 (Option N) → ℝ} (hw : IsNonnegWeight w) {i : N}
    (hnonnull : ¬ IsNullPlayer (mcstSavingGame w) i) :
    1 ≤ numPosWeights w := by
  obtain ⟨h, _⟩ := activeLayers_nonempty_of_not_isNullPlayer hw hnonnull
  exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Fin.pos h).ne')

end Papers.arxiv_2603_22843
