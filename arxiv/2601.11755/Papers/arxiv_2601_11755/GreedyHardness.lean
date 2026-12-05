module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjing Chen, Yixin Chen, Victoria G.
   Crawford, "Bicriteria Algorithms for Submodular Cover with Partition and Fairness
   Constraints", arXiv:2601.11755, https://arxiv.org/abs/2601.11755. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.MatroidGreedy
public import Papers.arxiv_2601_11755.Defs
import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hardness of Standard Greedy on Partition Matroids (`appdx:hardness`, `thm:hardness`)

This module formalizes Appendix E.4 (`appdx:hardness`, **Theorem `thm:hardness`**,
`main.tex:1144-1185`) of *Bicriteria Algorithms for Submodular Cover with Partition and Fairness
Constraints*: for any `N ≥ 2`, partition capacities `0 < k_0 ≤ k_i`, and `ε ∈ (0, 1 / 2)`, there
is a monotone submodular weighted-coverage instance over a partition matroid with `f(OPT) = k_0`
on which the standard greedy algorithm (`submodularMatroidGreedy`) returns a solution of value
`(1 / 2 + ε) * k_0` regardless of ground-set tie-breaking order.

## Main definitions

* `Papers.arxiv_2601_11755.HardElem`, `Papers.arxiv_2601_11755.HardUniv`: ground set and
  coverage universe of the hardness instance.
* `Papers.arxiv_2601_11755.hardPartition`, `Papers.arxiv_2601_11755.hardObj`,
  `Papers.arxiv_2601_11755.hardIndepBool`: partition matroid, weighted-coverage objective
  (reusing `Cslib.Algorithms.Lean.Submodular.weightedCoverage`), and independence oracle.

## Main results

* `Papers.arxiv_2601_11755.standard_greedy_partition_hardness`: **Theorem `thm:hardness`**
  (`main.tex:1144-1185`).
-/

public section

namespace Papers.arxiv_2601_11755

open Cslib.Algorithms.Lean.Matroid
open Cslib.Algorithms.Lean.Submodular

section GreedyHardness

/-- Ground-set elements `s_j^(i)` (`i : Fin N`, `j : Fin (2 * k i)`) of the `thm:hardness`
partition-matroid construction (`main.tex:1149-1168`). -/
abbrev HardElem {N : ℕ} (k : Fin N → ℕ) := Σ i : Fin N, Fin (2 * k i)

/-- Underlying weighted-coverage universe `M = Fin 3 × Fin k_1` (`a_j`, `b_j`, `d_j` for
`j < k_1`). -/
abbrev HardUniv (k₁ : ℕ) := Fin 3 × Fin k₁

/-- Partition `U_i = {⟨i, j⟩ | j < 2 k_i}` of `HardElem k` (`main.tex:1149`). -/
def hardPartition {N : ℕ} (k : Fin N → ℕ) : DisjointPartition (HardElem k) (Fin N) where
  ground := Finset.univ
  part i := Finset.univ.image fun j : Fin (2 * k i) => (⟨i, j⟩ : HardElem k)
  biUnion_part := by
    ext ⟨i, j⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, iff_true]
    exact ⟨i, j, rfl⟩
  pairwise_disjoint := fun i₁ i₂ hne => by
    refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨j₁, rfl⟩ := h1
    obtain ⟨j₂, h2eq⟩ := h2
    exact hne (congrArg Sigma.fst h2eq).symm

/-- Weight function `c : HardUniv k₁ → ℝ` (`c(a_j) = 1/2`, `c(b_j) = ε`, `c(d_j) = 1/2`,
`main.tex:1158-1166`). -/
noncomputable def hardWeight (k₁ : ℕ) (ε : ℝ) : HardUniv k₁ → ℝ
  | (0, _) => 1 / 2
  | (1, _) => ε
  | (2, _) => 1 / 2

/-- Set-assignment map `t : HardElem k → Finset (HardUniv k₁)` (`main.tex:1156-1167`). -/
def hardCover {N : ℕ} (hN : 2 ≤ N) (k : Fin N → ℕ) (hk1 : 0 < k ⟨0, by omega⟩) :
    HardElem k → Finset (HardUniv (k ⟨0, by omega⟩)) := fun ⟨i, j⟩ =>
  if hi : i.val = 0 then
    if hlt : j.val < k ⟨0, by omega⟩ then
      {(0, ⟨j.val, hlt⟩), (1, ⟨j.val, hlt⟩)}
    else
      {(2, ⟨j.val - k ⟨0, by omega⟩, by
        have hj := j.isLt
        have hkeq : k i = k ⟨0, by omega⟩ := congrArg k (Fin.ext hi)
        omega⟩)}
  else
    if hlt : j.val < k ⟨0, by omega⟩ then
      {(0, ⟨j.val, hlt⟩)}
    else
      {(0, ⟨0, hk1⟩)}

/-- Monotone submodular weighted-coverage objective `f(S) = c(⋃_{s ∈ S} t(s))`
(`main.tex:1150-1152`) reusing `Cslib.Algorithms.Lean.Submodular.weightedCoverage`. -/
noncomputable def hardObj {N : ℕ} (hN : 2 ≤ N) (k : Fin N → ℕ) (hk1 : 0 < k ⟨0, by omega⟩)
    (ε : ℝ) : Finset (HardElem k) → ℝ :=
  weightedCoverage (hardCover hN k hk1) (hardWeight (k ⟨0, by omega⟩) ε)

/-- Boolean independence oracle for the partition matroid `ℳ(k)` on `hardPartition k`. -/
def hardIndepBool {N : ℕ} (k : Fin N → ℕ) (S : Finset (HardElem k)) : Bool :=
  decide (∀ i : Fin N, (S ∩ (hardPartition k).part i).card ≤ k i)

private theorem hardIndepBool_eq_true_iff {N : ℕ} (k : Fin N → ℕ) (S : Finset (HardElem k)) :
    hardIndepBool k S = true ↔ IsPartitionCapFeasible (hardPartition k) k S := by
  simp only [hardIndepBool, decide_eq_true_eq]
  exact ⟨fun h => ⟨Finset.subset_univ S, h⟩, fun h => h.cap⟩

/-- **Theorem `thm:hardness`** (`appdx:hardness`, `main.tex:1144-1185`):
For any `N ≥ 2`, partition capacities `0 < k_0 ≤ k_i` (`∀ i : Fin N`), and `ε ∈ (0, 1 / 2)`:
1. `hardObj` is monotone, submodular, nonnegative, with `hardObj ∅ = 0`;
2. Every feasible set `O` satisfies `hardObj O ≤ k_0`, and there exists a feasible `OPT` with
   `hardObj OPT = k_0` (so `f(OPT) = k_0`);
3. For **every** ground-set ordering `xs` covering `HardElem k`, standard greedy
   (`submodularMatroidGreedy`) returns a feasible set `G` with
   `hardObj G = (1 / 2 + ε) * k_0 = (1 / 2 + ε) * hardObj OPT`. -/
theorem standard_greedy_partition_hardness {N : ℕ} (hN : 2 ≤ N)
    {k : Fin N → ℕ} (hk1 : 0 < k ⟨0, by omega⟩)
    (hk_min : ∀ i : Fin N, k ⟨0, by omega⟩ ≤ k i)
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    let P := hardPartition k
    let f := hardObj hN k hk1 ε
    let k₁ := k ⟨0, by omega⟩
    IsSubmodular f ∧
    Monotone f ∧
    f ∅ = 0 ∧
    (∀ O : Finset (HardElem k), IsPartitionCapFeasible P k O → f O ≤ (k₁ : ℝ)) ∧
    (∃ OPT : Finset (HardElem k), IsPartitionCapFeasible P k OPT ∧ f OPT = (k₁ : ℝ)) ∧
    ∀ xs : List (HardElem k), xs.toFinset = P.ground →
      let G := submodularMatroidGreedy f (hardIndepBool k) xs
      IsPartitionCapFeasible P k G ∧ f G = (1 / 2 + ε) * (k₁ : ℝ) := by
  classical
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  let k₁ : ℕ := k i₀
  have hk₁_pos : 0 < k₁ := hk1
  have hk₁_min : ∀ i : Fin N, k₁ ≤ k i := hk_min
  let P := hardPartition k
  let t := hardCover hN k hk1
  let w := hardWeight k₁ ε
  let f := hardObj hN k hk1 ε
  have hw_nn : ∀ u : HardUniv k₁, 0 ≤ w u := by
    rintro ⟨a, b⟩
    fin_cases a <;> dsimp only [w, hardWeight] <;> linarith
  have hf_sub : IsSubmodular f := isSubmodular_weightedCoverage t hw_nn
  have hf_mono : Monotone f := monotone_weightedCoverage t hw_nn
  have hf_empty : f ∅ = 0 := by simp [f, hardObj]
  -- `A₁ := {⟨i₀, j⟩ | j < k₁}`
  let A₁ : Finset (HardElem k) :=
    Finset.univ.filter fun e : HardElem k => e.1 = i₀ ∧ e.2.val < k₁
  have hA₁_card : A₁.card = k₁ := by
    have hbij : Finset.card A₁ = Finset.card (Finset.univ : Finset (Fin k₁)) := by
      refine Finset.card_bij
        (fun e he => ⟨e.2.val, (Finset.mem_filter.mp he).2.2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun e₁ he₁ e₂ he₂ heq => ?_)
        (fun j _ => ?_)
      · have h1 := (Finset.mem_filter.mp he₁).2.1
        have h2 := (Finset.mem_filter.mp he₂).2.1
        cases e₁ with | mk a₁ b₁ =>
        cases e₂ with | mk a₂ b₂ =>
        dsimp only at h1 h2 heq
        subst h1; subst h2
        have hbv : b₁.val = b₂.val := congrArg (Fin.val : Fin k₁ → ℕ) heq
        exact congrArg (Sigma.mk i₀) (Fin.ext hbv)
      · refine ⟨⟨i₀, ⟨j.val, by omega⟩⟩, ?_, rfl⟩
        simp [A₁, j.isLt]
    simpa using hbij
  -- Optimal witness `OPT = {⟨i₀, k₁ + j⟩ | j < k₁} ∪ {⟨i₁, j⟩ | j < k₁}`
  let mk0 : Fin k₁ → HardElem k := fun j => ⟨i₀, ⟨k₁ + j.val, by omega⟩⟩
  let mk1 : Fin k₁ → HardElem k := fun j => ⟨i₁, ⟨j.val, by have := hk₁_min i₁; omega⟩⟩
  let OPT_0 : Finset (HardElem k) := Finset.univ.image mk0
  let OPT_1 : Finset (HardElem k) := Finset.univ.image mk1
  let OPT : Finset (HardElem k) := OPT_0 ∪ OPT_1
  have hOPT_feas : IsPartitionCapFeasible P k OPT := by
    refine ⟨Finset.subset_univ OPT, fun i => ?_⟩
    by_cases hi0 : i = i₀
    · subst hi0
      have hinter : OPT ∩ P.part i₀ = OPT_0 := by
        ext ⟨a, b⟩
        simp only [OPT, OPT_0, OPT_1, P, hardPartition, Finset.mem_inter, Finset.mem_union,
          Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨j, h⟩ | ⟨j, h⟩, ⟨b', hb'⟩⟩
          · exact ⟨j, h⟩
          · exfalso
            have ha1 : i₁ = a := congrArg Sigma.fst h
            have ha2 : i₀ = a := congrArg Sigma.fst hb'
            have : i₁.val = i₀.val := congrArg Fin.val (ha1.trans ha2.symm)
            simp [i₀, i₁] at this
        · rintro ⟨j, h⟩
          exact ⟨Or.inl ⟨j, h⟩, ⟨⟨k₁ + j.val, by omega⟩, h⟩⟩
      rw [hinter]
      exact Finset.card_image_le.trans (by simp [k₁])
    · by_cases hi1 : i = i₁
      · subst hi1
        have hinter : OPT ∩ P.part i₁ = OPT_1 := by
          ext ⟨a, b⟩
          simp only [OPT, OPT_0, OPT_1, P, hardPartition, Finset.mem_inter, Finset.mem_union,
            Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨j, h⟩ | ⟨j, h⟩, ⟨b', hb'⟩⟩
            · exfalso
              have ha1 : i₀ = a := congrArg Sigma.fst h
              have ha2 : i₁ = a := congrArg Sigma.fst hb'
              have : i₀.val = i₁.val := congrArg Fin.val (ha1.trans ha2.symm)
              simp [i₀, i₁] at this
            · exact ⟨j, h⟩
          · rintro ⟨j, h⟩
            exact ⟨Or.inr ⟨j, h⟩, ⟨⟨j.val, by have := hk₁_min i₁; omega⟩, h⟩⟩
        rw [hinter]
        exact Finset.card_image_le.trans (by simpa using hk₁_min i₁)
      · have hinter : OPT ∩ P.part i = ∅ := by
          ext ⟨a, b⟩
          simp only [OPT, OPT_0, OPT_1, P, hardPartition, Finset.mem_inter, Finset.mem_union,
            Finset.mem_image, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨⟨j, h⟩ | ⟨j, h⟩, ⟨b', hb'⟩⟩
          · exact hi0 ((congrArg Sigma.fst hb').trans (congrArg Sigma.fst h).symm)
          · exact hi1 ((congrArg Sigma.fst hb').trans (congrArg Sigma.fst h).symm)
        rw [hinter]
        simp
  have hOPT_cov : OPT.biUnion t =
      Finset.univ.filter (fun u : HardUniv k₁ => u.1 = 0 ∨ u.1 = 2) := by
    ext ⟨a, j⟩
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, he, hu⟩
      rcases Finset.mem_union.mp he with he0 | he1
      · simp only [OPT_0, Finset.mem_image, Finset.mem_univ, true_and] at he0
        obtain ⟨j', rfl⟩ := he0
        have hi0' : i₀.val = 0 := rfl
        have hnot : ¬ (k₁ + j'.val < k₁) := by omega
        dsimp only [t, hardCover, mk0] at hu
        rw [dite_eq_left_of_eq_true (eq_true hi0'), dite_eq_right_of_eq_false (eq_false hnot)] at hu
        exact Or.inr (congrArg Prod.fst (Finset.mem_singleton.mp hu))
      · simp only [OPT_1, Finset.mem_image, Finset.mem_univ, true_and] at he1
        obtain ⟨j', rfl⟩ := he1
        have hne0 : ¬ (i₁.val = 0) := by simp [i₁]
        have hlt : j'.val < k₁ := j'.isLt
        dsimp only [t, hardCover, mk1] at hu
        rw [dite_eq_right_of_eq_false (eq_false hne0), dite_eq_left_of_eq_true (eq_true hlt)] at hu
        exact Or.inl (congrArg Prod.fst (Finset.mem_singleton.mp hu))
    · rintro (rfl | rfl)
      · refine ⟨mk1 j, Finset.mem_union_right _ (Finset.mem_image_of_mem mk1 (Finset.mem_univ j)),
          ?_⟩
        have hne0 : ¬ (i₁.val = 0) := by simp [i₁]
        have hlt : j.val < k₁ := j.isLt
        dsimp only [t, hardCover, mk1]
        rw [dite_eq_right_of_eq_false (eq_false hne0), dite_eq_left_of_eq_true (eq_true hlt)]
        exact Finset.mem_singleton_self _
      · refine ⟨mk0 j, Finset.mem_union_left _ (Finset.mem_image_of_mem mk0 (Finset.mem_univ j)),
          ?_⟩
        have hi0' : i₀.val = 0 := rfl
        have hnot : ¬ (k₁ + j.val < k₁) := by omega
        dsimp only [t, hardCover, mk0]
        rw [dite_eq_left_of_eq_true (eq_true hi0'), dite_eq_right_of_eq_false (eq_false hnot)]
        rw [Finset.mem_singleton]
        congr 1
        exact Fin.ext (by change j.val = k₁ + j.val - k₁; omega)
  have hOPT_val : f OPT = (k₁ : ℝ) := by
    dsimp only [f, hardObj, weightedCoverage]
    rw [hOPT_cov]
    have hsplit : (Finset.univ.filter fun u : HardUniv k₁ => u.1 = 0 ∨ u.1 = 2) =
        (Finset.univ.image fun j : Fin k₁ => ((0 : Fin 3), j)) ∪
        (Finset.univ.image fun j : Fin k₁ => ((2 : Fin 3), j)) := by
      ext ⟨a, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl ⟨j, rfl⟩
        · exact Or.inr ⟨j, rfl⟩
      · rintro (⟨j', h⟩ | ⟨j', h⟩)
        · exact Or.inl (Prod.mk.inj h).1.symm
        · exact Or.inr (Prod.mk.inj h).1.symm
    have hdisj : Disjoint
        (Finset.univ.image fun j : Fin k₁ => ((0 : Fin 3), j))
        (Finset.univ.image fun j : Fin k₁ => ((2 : Fin 3), j)) := by
      refine Finset.disjoint_left.mpr fun u h1 h2 => ?_
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨_, rfl⟩ := h1
      obtain ⟨_, heq⟩ := h2
      have h02 := (Prod.mk.inj heq).1
      norm_num at h02
    rw [hsplit, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2),
      Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    simp only [hardWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- Upper bound `f O ≤ k₁` for every feasible `O` (`main.tex:1172-1183`)
  have hO_upper : ∀ O : Finset (HardElem k), IsPartitionCapFeasible P k O → f O ≤ (k₁ : ℝ) := by
    intro O hO
    let O_cov := O.biUnion t
    let E0 : Finset (Fin k₁) := Finset.univ.filter fun j : Fin k₁ => ((0 : Fin 3), j) ∈ O_cov
    let E1 : Finset (Fin k₁) := Finset.univ.filter fun j : Fin k₁ => ((1 : Fin 3), j) ∈ O_cov
    let E2 : Finset (Fin k₁) := Finset.univ.filter fun j : Fin k₁ => ((2 : Fin 3), j) ∈ O_cov
    have hsum_eq : f O = (E0.card : ℝ) * (1 / 2) + (E1.card : ℝ) * ε + (E2.card : ℝ) * (1 / 2) := by
      dsimp only [f, hardObj, weightedCoverage]
      have hsplit : O_cov =
          (E0.image fun j => ((0 : Fin 3), j)) ∪
          ((E1.image fun j => ((1 : Fin 3), j)) ∪
           (E2.image fun j => ((2 : Fin 3), j))) := by
        ext ⟨a, j⟩
        fin_cases a <;> simp [E0, E1, E2, O_cov]
      have hd1 : Disjoint (E0.image fun j => ((0 : Fin 3), j))
          ((E1.image fun j => ((1 : Fin 3), j)) ∪ (E2.image fun j => ((2 : Fin 3), j))) := by
        refine Finset.disjoint_left.mpr fun u h1 h2 => ?_
        simp only [Finset.mem_image, Finset.mem_union] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1
        rcases h2 with ⟨_, _, heq⟩ | ⟨_, _, heq⟩
        · have h := (Prod.mk.inj heq).1; norm_num at h
        · have h := (Prod.mk.inj heq).1; norm_num at h
      have hd2 : Disjoint (E1.image fun j => ((1 : Fin 3), j))
          (E2.image fun j => ((2 : Fin 3), j)) := by
        refine Finset.disjoint_left.mpr fun u h1 h2 => ?_
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1
        obtain ⟨_, _, heq⟩ := h2
        have h := (Prod.mk.inj heq).1; norm_num at h
      change ∑ u ∈ O_cov, w u = _
      rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2,
        Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2),
        Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2),
        Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
      simp only [w, hardWeight, Finset.sum_const, nsmul_eq_mul]
      ring
    -- Every `j ∈ E1` requires `⟨i₀, j⟩ ∈ O ∩ U_0`, and every `j ∈ E2` requires
    -- `⟨i₀, k₁+j⟩ ∈ O ∩ U_0`.
    have hE12_card : E1.card + E2.card ≤ k₁ := by
      let f1 : Fin k₁ → HardElem k := fun j => ⟨i₀, ⟨j.val, by omega⟩⟩
      let f2 : Fin k₁ → HardElem k := fun j => ⟨i₀, ⟨k₁ + j.val, by omega⟩⟩
      let S1 : Finset (HardElem k) := E1.image f1
      let S2 : Finset (HardElem k) := E2.image f2
      have hcard1 : S1.card = E1.card :=
        Finset.card_image_of_injective E1 fun a b h =>
          Fin.ext (congrArg (fun e : HardElem k => e.2.val) h)
      have hcard2 : S2.card = E2.card :=
        Finset.card_image_of_injective E2 fun a b h => by
          have hv : k₁ + a.val = k₁ + b.val := congrArg (fun e : HardElem k => e.2.val) h
          exact Fin.ext (by omega)
      have hdisj12 : Disjoint S1 S2 := by
        refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
        simp only [S1, S2, Finset.mem_image] at h1 h2
        obtain ⟨j₁, _, rfl⟩ := h1
        obtain ⟨j₂, _, heq⟩ := h2
        have hv : k₁ + j₂.val = j₁.val := congrArg (fun e : HardElem k => e.2.val) heq
        omega
      have hsub1 : S1 ⊆ O ∩ P.part i₀ := by
        intro e he
        simp only [S1, Finset.mem_image] at he
        obtain ⟨j, hj, rfl⟩ := he
        have hjmem : ((1 : Fin 3), j) ∈ O_cov := (Finset.mem_filter.mp hj).2
        obtain ⟨e', he'O, he'cov⟩ := Finset.mem_biUnion.mp hjmem
        have he'_eq : e' = f1 j := by
          cases e' with | mk a b =>
          dsimp only [t, hardCover] at he'cov
          split_ifs at he'cov with ha hb
          · rcases Finset.mem_insert.mp he'cov with h0 | h1
            · have := (Prod.mk.inj h0).1; norm_num at this
            · have h1' := Finset.mem_singleton.mp h1
              have ha_eq : a = i₀ := Fin.ext ha
              subst ha_eq
              have hv : j.val = b.val := congrArg Fin.val (Prod.mk.inj h1').2
              exact congrArg (Sigma.mk i₀) (Fin.ext hv.symm)
          · have := (Prod.mk.inj (Finset.mem_singleton.mp he'cov)).1; norm_num at this
          · have := (Prod.mk.inj (Finset.mem_singleton.mp he'cov)).1; norm_num at this
          · have := (Prod.mk.inj (Finset.mem_singleton.mp he'cov)).1; norm_num at this
        rw [he'_eq] at he'O
        exact Finset.mem_inter.mpr
          ⟨he'O, Finset.mem_image.mpr ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩⟩
      have hsub2 : S2 ⊆ O ∩ P.part i₀ := by
        intro e he
        simp only [S2, Finset.mem_image] at he
        obtain ⟨j, hj, rfl⟩ := he
        have hjmem : ((2 : Fin 3), j) ∈ O_cov := (Finset.mem_filter.mp hj).2
        obtain ⟨e', he'O, he'cov⟩ := Finset.mem_biUnion.mp hjmem
        have he'_eq : e' = f2 j := by
          cases e' with | mk a b =>
          dsimp only [t, hardCover] at he'cov
          split_ifs at he'cov with ha hb
          · rcases Finset.mem_insert.mp he'cov with h0 | h1
            · have := (Prod.mk.inj h0).1; norm_num at this
            · have := (Prod.mk.inj (Finset.mem_singleton.mp h1)).1; norm_num at this
          · have h2' := Finset.mem_singleton.mp he'cov
            have ha_eq : a = i₀ := Fin.ext ha
            subst ha_eq
            have hv : j.val = b.val - k₁ := congrArg Fin.val (Prod.mk.inj h2').2
            have hge : k₁ ≤ b.val := Nat.le_of_not_lt hb
            exact congrArg (Sigma.mk i₀) (Fin.ext (by dsimp only; omega))
          · have := (Prod.mk.inj (Finset.mem_singleton.mp he'cov)).1; norm_num at this
          · have := (Prod.mk.inj (Finset.mem_singleton.mp he'cov)).1; norm_num at this
        rw [he'_eq] at he'O
        exact Finset.mem_inter.mpr
          ⟨he'O, Finset.mem_image.mpr ⟨⟨k₁ + j.val, by omega⟩, Finset.mem_univ _, rfl⟩⟩
      calc E1.card + E2.card
          = S1.card + S2.card := by rw [hcard1, hcard2]
        _ = (S1 ∪ S2).card := (Finset.card_union_of_disjoint hdisj12).symm
        _ ≤ (O ∩ P.part i₀).card := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
        _ ≤ k₁ := hO.cap i₀
    have hE0_card : E0.card ≤ k₁ := by
      simpa using Finset.card_le_card (Finset.filter_subset _ (Finset.univ : Finset (Fin k₁)))
    have hE12_r : (E1.card : ℝ) + (E2.card : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hE12_card
    have hE0_r : (E0.card : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hE0_card
    have hE1_nn : (0 : ℝ) ≤ E1.card := Nat.cast_nonneg _
    rw [hsum_eq]
    nlinarith
  -- Standard greedy analysis for ANY ordering `xs` with `xs.toFinset = P.ground`
  have hgreedy : ∀ xs : List (HardElem k), xs.toFinset = P.ground →
      let G := submodularMatroidGreedy f (hardIndepBool k) xs
      IsPartitionCapFeasible P k G ∧ f G = (1 / 2 + ε) * (k₁ : ℝ) := by
    intro xs hxs
    have hsys : IsPSystem (fun S : Finset (HardElem k) => hardIndepBool k S = true) 1 :=
      (isPSystem_matroid (P.toPartitionMatroid k)).of_iff fun S => by
        rw [hardIndepBool_eq_true_iff, isPartitionCapFeasible_iff_indep]
    set u := xs.eraseDups
    have hu_fin : u.toFinset = Finset.univ := by
      simpa [u, P, hardPartition] using hxs
    have hn : u.length = u.toFinset.card := by
      simp only [u, List.length_eraseDups, List.toFinset_eraseDups]
    have hG_feas : IsPartitionCapFeasible P k (submodularMatroidGreedy f (hardIndepBool k) xs) :=
      (hardIndepBool_eq_true_iff k _).mp (indep_submodularMatroidGreedy hsys.indep_empty xs)
    refine ⟨hG_feas, ?_⟩
    rw [submodularMatroidGreedy_eq_chain, hn]
    set S := submodularMatroidGreedyChain f (hardIndepBool k) u
    -- Marginal gain of any `x ∈ A₁ \ T` (for `T ⊆ A₁`) is `1 / 2 + ε`
    have hgain_A1 : ∀ {T : Finset (HardElem k)}, T ⊆ A₁ → ∀ {x : HardElem k}, x ∈ A₁ → x ∉ T →
        f (insert x T) = f T + (1 / 2 + ε) := by
      intro T hTA₁ x hxA₁ hxT
      have hx' := (Finset.mem_filter.mp hxA₁).2
      have hdisj : Disjoint (t x) (T.biUnion t) := by
        refine Finset.disjoint_left.mpr fun y hyx hyT => ?_
        obtain ⟨z, hzT, hyz⟩ := Finset.mem_biUnion.mp hyT
        have hz' := (Finset.mem_filter.mp (hTA₁ hzT)).2
        cases x with | mk a₁ b₁ =>
        cases z with | mk a₂ b₂ =>
        dsimp only at hx' hz'
        have ha1 : a₁ = i₀ := hx'.1
        have ha2 : a₂ = i₀ := hz'.1
        subst ha1; subst ha2
        have hi0' : i₀.val = 0 := rfl
        have hb1lt : b₁.val < k₁ := hx'.2
        have hb2lt : b₂.val < k₁ := hz'.2
        dsimp only [t, hardCover] at hyx hyz
        rw [dite_eq_left_of_eq_true (eq_true hi0'), dite_eq_left_of_eq_true (eq_true hb1lt)] at hyx
        rw [dite_eq_left_of_eq_true (eq_true hi0'), dite_eq_left_of_eq_true (eq_true hb2lt)] at hyz
        rw [Finset.mem_insert, Finset.mem_singleton] at hyx hyz
        have hbeq : b₁ = b₂ := by
          rcases hyx with rfl | rfl <;> rcases hyz with h | h
          · exact Fin.ext (congrArg (Fin.val : Fin k₁ → ℕ) (Prod.mk.inj h).2)
          · have := (Prod.mk.inj h).1; norm_num at this
          · have := (Prod.mk.inj h).1; norm_num at this
          · exact Fin.ext (congrArg (Fin.val : Fin k₁ → ℕ) (Prod.mk.inj h).2)
        exact hxT (hbeq ▸ hzT)
      dsimp only [f, hardObj, weightedCoverage]
      rw [Finset.biUnion_insert, Finset.sum_union hdisj]
      have htx_val : ∑ y ∈ t x, w y = 1 / 2 + ε := by
        cases x with | mk a b =>
        dsimp only at hx'
        have ha : a = i₀ := hx'.1
        subst ha
        have hi0' : i₀.val = 0 := rfl
        have hblt : b.val < k₁ := hx'.2
        dsimp only [t, hardCover]
        rw [dite_eq_left_of_eq_true (eq_true hi0'), dite_eq_left_of_eq_true (eq_true hblt)]
        have hne_pair : ((0 : Fin 3), (⟨b.val, hblt⟩ : Fin k₁)) ≠
            ((1 : Fin 3), (⟨b.val, hblt⟩ : Fin k₁)) := fun h => by
          have := (Prod.mk.inj h).1; norm_num at this
        rw [Finset.sum_pair hne_pair]
        simp [w, hardWeight]
      linarith
    -- Marginal gain of any `y ∉ A₁` is at most `1 / 2`
    have hgain_nonA1 : ∀ (T : Finset (HardElem k)) {y : HardElem k}, y ∉ A₁ →
        f (insert y T) ≤ f T + 1 / 2 := by
      intro T y hyA₁
      have hcov_y : ∑ z ∈ t y, w z = 1 / 2 := by
        cases y with | mk a b =>
        simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hyA₁
        by_cases ha : a.val = 0
        · have ha_eq : a = i₀ := Fin.ext ha
          subst ha_eq
          have hnot : ¬ (b.val < k₁) := hyA₁ rfl
          have hi0' : i₀.val = 0 := rfl
          dsimp only [t, hardCover]
          rw [dite_eq_left_of_eq_true (eq_true hi0'), dite_eq_right_of_eq_false (eq_false hnot)]
          simp [w, hardWeight]
        · dsimp only [t, hardCover]
          rw [dite_eq_right_of_eq_false (eq_false ha)]
          split_ifs <;> simp [w, hardWeight]
      dsimp only [f, hardObj, weightedCoverage]
      rw [Finset.biUnion_insert]
      have hsub_sum : ∑ z ∈ t y ∪ T.biUnion t, w z ≤
          (∑ z ∈ t y, w z) + ∑ z ∈ T.biUnion t, w z := by
        have h1 : t y ∪ T.biUnion t = (t y \ T.biUnion t) ∪ T.biUnion t :=
          (Finset.sdiff_union_self_eq_union).symm
        rw [h1, Finset.sum_union Finset.sdiff_disjoint]
        exact add_le_add
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun z _ _ => hw_nn z) le_rfl
      linarith
    -- Phase 1: for all `m ≤ k₁`, `S m ⊆ A₁` and `(S m).card = m`
    have hphase1 : ∀ m ≤ k₁, S m ⊆ A₁ ∧ (S m).card = m := by
      intro m
      induction m with
      | zero => intro _; simp [S]
      | succ m ih =>
        intro hm
        obtain ⟨hSm_sub, hSm_card⟩ := ih (by omega)
        have hrem_ne : (A₁ \ S m).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hge : A₁.card ≤ (S m).card :=
            Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          omega
        obtain ⟨x₀, hx₀_mem⟩ := hrem_ne
        have hx₀A₁ : x₀ ∈ A₁ := (Finset.mem_sdiff.mp hx₀_mem).1
        have hx₀Sm : x₀ ∉ S m := (Finset.mem_sdiff.mp hx₀_mem).2
        have hx₀_ind : hardIndepBool k (insert x₀ (S m)) = true := by
          rw [hardIndepBool_eq_true_iff]
          refine ⟨Finset.subset_univ _, fun i => ?_⟩
          have hsub : insert x₀ (S m) ∩ P.part i ⊆ insert x₀ (S m) := Finset.inter_subset_left
          calc (insert x₀ (S m) ∩ P.part i).card
              ≤ (insert x₀ (S m)).card := Finset.card_le_card hsub
            _ = m + 1 := by rw [Finset.card_insert_of_notMem hx₀Sm, hSm_card]
            _ ≤ k₁ := hm
            _ ≤ k i := hk₁_min i
        have hx₀_u : x₀ ∈ u := List.mem_toFinset.mp (hu_fin ▸ Finset.mem_univ x₀)
        have hx₀_cand : x₀ ∈ feasibleCandidates (hardIndepBool k) u (S m) :=
          mem_feasibleCandidates.mpr ⟨hx₀_u, hx₀Sm, hx₀_ind⟩
        rcases hstep : submodularMatroidGreedyStep f (hardIndepBool k) u (S m) with _ | S'
        · simp [submodularMatroidGreedyStep_eq_none_iff.mp hstep] at hx₀_cand
        · obtain ⟨c, hc_cand, hS'_eq, hc_max⟩ := exists_of_submodularMatroidGreedyStep_eq_some hstep
          have hS_succ : S (m + 1) = insert c (S m) := by
            dsimp only [S]
            rw [submodularMatroidGreedyChain_succ, hstep, Option.getD_some, hS'_eq]
          have hc_not : c ∉ S m := (mem_feasibleCandidates.mp hc_cand).2.1
          have hc_A₁ : c ∈ A₁ := by
            by_contra hnot
            have hle := hgain_nonA1 (S m) hnot
            have hge := hc_max x₀ hx₀_cand
            rw [hS'_eq] at hge
            have hx₀_eq := hgain_A1 hSm_sub hx₀A₁ hx₀Sm
            linarith
          rw [hS_succ, Finset.card_insert_of_notMem hc_not, hSm_card]
          exact ⟨Finset.insert_subset hc_A₁ hSm_sub, rfl⟩
    have hSk₁_eq : S k₁ = A₁ := by
      obtain ⟨hsub, hcard⟩ := hphase1 k₁ le_rfl
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    -- Value of `A₁`: `f A₁ = (1 / 2 + ε) * k₁`
    have hA₁_val : f A₁ = (1 / 2 + ε) * (k₁ : ℝ) := by
      have hcov_A₁ : A₁.biUnion t =
          (Finset.univ.image fun j : Fin k₁ => ((0 : Fin 3), j)) ∪
          (Finset.univ.image fun j : Fin k₁ => ((1 : Fin 3), j)) := by
        ext ⟨a, j⟩
        simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨⟨a', b'⟩, he, hu⟩
          have he' := (Finset.mem_filter.mp he).2
          have ha' : a' = i₀ := he'.1
          subst ha'
          have hi0' : i₀.val = 0 := rfl
          have hblt : b'.val < k₁ := he'.2
          dsimp only [t, hardCover] at hu
          rw [dite_eq_left_of_eq_true (eq_true hi0'), dite_eq_left_of_eq_true (eq_true hblt)] at hu
          rcases Finset.mem_insert.mp hu with hu0 | hu1
          · exact Or.inl ⟨⟨b'.val, hblt⟩, hu0.symm⟩
          · exact Or.inr ⟨⟨b'.val, hblt⟩, (Finset.mem_singleton.mp hu1).symm⟩
        · rintro (⟨j', heq⟩ | ⟨j', heq⟩)
          · refine ⟨⟨i₀, ⟨j'.val, by omega⟩⟩, by simp [A₁, j'.isLt], ?_⟩
            rw [← heq]
            have hi0' : i₀.val = 0 := rfl
            have hjlt : j'.val < k₁ := j'.isLt
            dsimp only [t, hardCover]
            rw [dite_eq_left_of_eq_true (eq_true hi0'), dite_eq_left_of_eq_true (eq_true hjlt)]
            exact Finset.mem_insert_self _ _
          · refine ⟨⟨i₀, ⟨j'.val, by omega⟩⟩, by simp [A₁, j'.isLt], ?_⟩
            rw [← heq]
            have hi0' : i₀.val = 0 := rfl
            have hjlt : j'.val < k₁ := j'.isLt
            dsimp only [t, hardCover]
            rw [dite_eq_left_of_eq_true (eq_true hi0'), dite_eq_left_of_eq_true (eq_true hjlt)]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hdisj01 : Disjoint
          (Finset.univ.image fun j : Fin k₁ => ((0 : Fin 3), j))
          (Finset.univ.image fun j : Fin k₁ => ((1 : Fin 3), j)) := by
        refine Finset.disjoint_left.mpr fun y h1 h2 => ?_
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
        obtain ⟨_, rfl⟩ := h1
        obtain ⟨_, heq⟩ := h2
        have h := (Prod.mk.inj heq).1; norm_num at h
      dsimp only [f, hardObj, weightedCoverage]
      rw [hcov_A₁, Finset.sum_union hdisj01,
        Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2),
        Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
      simp only [hardWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    -- Phase 2: for every `m ≥ k₁`, `(S m).biUnion t = A₁.biUnion t`
    have hphase2 : ∀ d : ℕ, (S (k₁ + d)).biUnion t = A₁.biUnion t := by
      intro d
      induction d with
      | zero => simp [hSk₁_eq]
      | succ d ih =>
        have hS_ge : A₁ ⊆ S (k₁ + d) := hSk₁_eq ▸
          monotone_submodularMatroidGreedyChain f (hardIndepBool k) u (Nat.le_add_right k₁ d)
        rcases hstep : submodularMatroidGreedyStep f (hardIndepBool k) u (S (k₁ + d)) with _ | S'
        · have heq : S (k₁ + (d + 1)) = S (k₁ + d) := by
            dsimp only [S]
            rw [show k₁ + (d + 1) = (k₁ + d) + 1 by omega, submodularMatroidGreedyChain_succ,
              hstep, Option.getD_none]
          rw [heq, ih]
        · obtain ⟨c, hc_cand, hS'_eq, _⟩ := exists_of_submodularMatroidGreedyStep_eq_some hstep
          have hsucc : S (k₁ + (d + 1)) = insert c (S (k₁ + d)) := by
            dsimp only [S]
            rw [show k₁ + (d + 1) = (k₁ + d) + 1 by omega, submodularMatroidGreedyChain_succ,
              hstep, Option.getD_some, hS'_eq]
          have hc_not : c ∉ S (k₁ + d) := (mem_feasibleCandidates.mp hc_cand).2.1
          have hc_ind : IsPartitionCapFeasible P k (insert c (S (k₁ + d))) :=
            (hardIndepBool_eq_true_iff k _).mp (mem_feasibleCandidates.mp hc_cand).2.2
          have hc_not_i0 : c.1.val ≠ 0 := by
            intro h0
            have hc_i0 : c.1 = i₀ := Fin.ext h0
            have hA₁_in : A₁ ⊆ S (k₁ + d) ∩ P.part i₀ := by
              intro e he
              have he' := (Finset.mem_filter.mp he).2.1
              refine Finset.mem_inter.mpr ⟨hS_ge he, ?_⟩
              cases e with | mk a b =>
              dsimp only at he'
              subst he'
              exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
            have hc_in_part : c ∈ P.part i₀ := by
              cases c with | mk a b =>
              dsimp only at hc_i0
              subst hc_i0
              exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
            have hsub_ins : insert c A₁ ⊆ insert c (S (k₁ + d)) ∩ P.part i₀ := by
              intro e he
              rcases Finset.mem_insert.mp he with rfl | heA₁
              · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hc_in_part⟩
              · have := hA₁_in heA₁
                exact Finset.mem_inter.mpr
                  ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp this).1,
                   (Finset.mem_inter.mp this).2⟩
            have hcard_gt : k₁ + 1 ≤ (insert c (S (k₁ + d)) ∩ P.part i₀).card := by
              calc k₁ + 1 = A₁.card + 1 := by rw [hA₁_card]
                _ = (insert c A₁).card :=
                    (Finset.card_insert_of_notMem fun h => hc_not (hS_ge h)).symm
                _ ≤ (insert c (S (k₁ + d)) ∩ P.part i₀).card := Finset.card_le_card hsub_ins
            have hcap0 := hc_ind.cap i₀
            omega
          have htc_sub : t c ⊆ A₁.biUnion t := by
            intro y hy
            cases c with | mk a b =>
            dsimp only [t, hardCover] at hy
            rw [dite_eq_right_of_eq_false (eq_false hc_not_i0)] at hy
            split_ifs at hy with hb
            · have hy_eq := Finset.mem_singleton.mp hy
              subst hy_eq
              have hb' : b.val < k₁ := hb
              refine Finset.mem_biUnion.mpr ⟨⟨i₀, ⟨b.val, by omega⟩⟩, by simp [A₁, hb'], ?_⟩
              have hi0' : i₀.val = 0 := rfl
              dsimp only [t, hardCover]
              rw [dite_eq_left_of_eq_true (eq_true hi0'), dite_eq_left_of_eq_true (eq_true hb')]
              exact Finset.mem_insert_self _ _
            · have hy_eq := Finset.mem_singleton.mp hy
              subst hy_eq
              refine Finset.mem_biUnion.mpr ⟨⟨i₀, ⟨0, by omega⟩⟩, by simp [A₁, hk₁_pos], ?_⟩
              have hi0' : i₀.val = 0 := rfl
              dsimp only [t, hardCover]
              rw [dite_eq_left_of_eq_true (eq_true hi0'), dite_eq_left_of_eq_true (eq_true hk₁_pos)]
              exact Finset.mem_insert_self _ _
          rw [hsucc, Finset.biUnion_insert, ih, Finset.union_eq_right.mpr htc_sub]
    have hk₁_le_card : k₁ ≤ u.toFinset.card := by
      rw [hu_fin, Finset.card_univ]
      calc k₁ = A₁.card := hA₁_card.symm
        _ ≤ Fintype.card (HardElem k) := Finset.card_le_univ A₁
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk₁_le_card
    dsimp only [f, hardObj, weightedCoverage]
    rw [hd, hphase2 d]
    exact hA₁_val
  exact ⟨hf_sub, hf_mono, hf_empty, hO_upper, ⟨OPT, hOPT_feas, hOPT_val⟩, hgreedy⟩

end GreedyHardness

end Papers.arxiv_2601_11755
