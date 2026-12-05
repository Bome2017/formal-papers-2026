module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Huixi Li, Junfeng Li, Wei Niu,
   Xiamiao Zhao, "Adjacent comparison bounds and extremal sets for Ruzsa numbers",
   arXiv:2606.11069, https://arxiv.org/abs/2606.11069. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2606_11069.Comparison
public import Papers.arxiv_2606_11069.ExtremalSize
public import Papers.arxiv_2606_11069.LevSarkozy

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Cyclic Gaps, Parity Equidistribution, and Arithmetic Progressions in Extremal Ruzsa Bases

This module formalizes, under standard Lean axioms, the structural bounds and open problems for
extremal modular Ruzsa bases $\mathcal{A} \in \mathscr{A}_m$ concerning distinct extremal sizes,
largest cyclic gaps, even-residue density on even moduli, and longest distinct arithmetic
progressions.

1. **Distinct extremal basis cardinalities**: `DistinctExtremalSizesProblem` asking whether for all
   sufficiently large $m$ there exist $\mathcal{A}_1, \mathcal{A}_2 \in \mathscr{A}_m$ with
   $|\mathcal{A}_1| \neq |\mathcal{A}_2|$.
2. **Largest cyclic gap $G(\mathcal{A})$ and asymptotic upper bound**: `maxCyclicGap A` from the
   sorted canonical representatives in $[0, m - 1]$ with wrap-around endpoint $a_1 + m$, positivity
   on nonempty sets, `maxCyclicGap A ≤ m`, the gap-attaining translation lemma, the sharp bound
   `2 * maxCyclicGap A ≤ m + 1` for $m \ge 2$ and $A \in \mathscr{A}_m$, `supCyclicGapRatio m`,
   `VanishingMaxCyclicGapProblem`, and `limsup_supCyclicGapRatio_le_half` ($\limsup \le 1 / 2$).
3. **Parity split $E_{\mathcal{A}}, O_{\mathcal{A}}$ and even-residue density**: `evenPart A`,
   `oddPart A`, `evenDensity A = |E_A| / |A|`, off-diagonal odd-residue counting proving
   `m / 2 ≤ |E_A| * |O_A| ≤ (⌊R_m / 2⌋ / 2) * m` when $2 \mid m$, asymptotic density bounds via
   `ruzsaStar m`, `supEvenDensityDev m`, `EvenDensityEquidistributionProblem`, and the conditional
   $\limsup \le \sqrt{1 / 8}$ corollary when $R_m = 6$ eventually.
4. **Arithmetic progression length $L_{\mathcal{A}}, L_m$**: `HasDistinctProgression A ℓ`,
   `maxProgressionLength A`, `maxExtremalProgressionLength m`, antipodal pair representations
   bounding $L_{\mathcal{A}} \le R_m$ and $L_m \le R_m$ (hence $L_m \le 6$ for $m \ge 40$ under
   `RuzsaSixFromFortyConjecture`), and `ProgressionAttainsRuzsaInfinitelyOftenProblem`.

## Main declarations

* `DistinctExtremalSizesProblem`
* `maxCyclicGap`, `exists_vadd_zero_mem_and_maxCyclicGap_le_val`,
  `two_mul_maxCyclicGap_le_add_one`, `supCyclicGapRatio`, `VanishingMaxCyclicGapProblem`,
  `limsup_supCyclicGapRatio_le_half`
* `evenPart`, `oddPart`, `evenDensity`, `evenPart_mul_oddPart_nat_bounds`,
  `evenPart_mul_oddPart_bounds`, `evenDensity_bounds`, `supEvenDensityDev`,
  `EvenDensityEquidistributionProblem`, `limsup_supEvenDensityDev_le_sqrt_inv_eight`,
  `limsup_supEvenDensityDev_le_sqrt_inv_eight_of_conjecture`
* `HasDistinctProgression`, `maxProgressionLength`, `maxExtremalProgressionLength`,
  `maxProgressionLength_le_ruzsaNumber`, `maxExtremalProgressionLength_le_ruzsaNumber`,
  `maxExtremalProgressionLength_le_six_of_conjecture`,
  `ProgressionAttainsRuzsaInfinitelyOftenProblem`

## Source correspondence

From Section 5 of `Version-2-revisited.tex` (`arXiv:2606.11069`,
lines 945–1124):
* `\label{probl:1}` (Problem 5.1, lines 952–957): `DistinctExtremalSizesProblem`,
  `distinctExtremalSizesProblem_def`, `distinctExtremalSizesProblem_iff`.
* Cyclic gap $G(\mathcal{A})$ and `\label{probl:2}` (Problem 5.2, lines 959–969): `maxCyclicGap`,
  `supCyclicGapRatio`, `VanishingMaxCyclicGapProblem`.
* `\label{pro-prob-2}` (Proposition 5.1, lines 972–1004):
  `exists_vadd_zero_mem_and_maxCyclicGap_le_val`, `two_mul_maxCyclicGap_le_add_one`,
  `supCyclicGapRatio_le_add_one_div_two_mul`, `limsup_supCyclicGapRatio_le_half`.
* Parity density $p_m(\mathcal{A})$ and `\label{probl:3}` (Problem 5.3, lines 1006–1016):
  `evenPart`, `oddPart`, `evenDensity`, `supEvenDensityDev`, `EvenDensityEquidistributionProblem`.
* `\label{pro-prob-3}` (Proposition 5.2, lines 1020–1080): `evenPart_mul_oddPart_nat_bounds`,
  `evenPart_mul_oddPart_bounds`, `evenDensityRadicand_pos_of_gt_45`, `evenDensity_bounds`.
* `\label{cor-prob-3}` (Corollary 5.1, lines 1082–1095):
  `limsup_supEvenDensityDev_le_sqrt_inv_eight`,
  `limsup_supEvenDensityDev_le_sqrt_inv_eight_of_conjecture`.
* Progression lengths $L_{\mathcal{A}}, L_m$ and `\label{probl:4}` (Problem 5.4, lines 1097–1124):
  `HasDistinctProgression`, `maxProgressionLength`, `maxExtremalProgressionLength`,
  `maxProgressionLength_le_ruzsaNumber`, `maxExtremalProgressionLength_le_ruzsaNumber`,
  `maxExtremalProgressionLength_le_six_of_conjecture`,
  `ProgressionAttainsRuzsaInfinitelyOftenProblem`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2606_11069

/-! ### 1. Distinct Extremal Basis Sizes -/

/-- Open problem asking whether for every sufficiently large modulus `m` there exist two extremal
Ruzsa bases `A₁, A₂ ∈ extremalBases m` of distinct cardinalities `#A₁ ≠ #A₂`. -/
def DistinctExtremalSizesProblem : Prop :=
  ∀ᶠ m : ℕ in Filter.atTop, ∀ [NeZero m],
    ∃ A₁ ∈ extremalBases m, ∃ A₂ ∈ extremalBases m, #A₁ ≠ #A₂

/-- Definitional unfolding of `DistinctExtremalSizesProblem`. -/
theorem distinctExtremalSizesProblem_def :
    DistinctExtremalSizesProblem = (∀ᶠ m : ℕ in Filter.atTop, ∀ [NeZero m],
      ∃ A₁ ∈ extremalBases m, ∃ A₂ ∈ extremalBases m, #A₁ ≠ #A₂) := rfl

/-- Logical characterization of `DistinctExtremalSizesProblem`. -/
@[grind =] theorem distinctExtremalSizesProblem_iff :
    DistinctExtremalSizesProblem ↔ ∀ᶠ m : ℕ in Filter.atTop, ∀ [NeZero m],
      ∃ A₁ ∈ extremalBases m, ∃ A₂ ∈ extremalBases m, #A₁ ≠ #A₂ := Iff.rfl

/-- Explicit threshold characterization of `DistinctExtremalSizesProblem`. -/
theorem distinctExtremalSizesProblem_iff_exists_ge :
    DistinctExtremalSizesProblem ↔ ∃ M : ℕ, ∀ m ≥ M, ∀ [NeZero m],
      ∃ A₁ ∈ extremalBases m, ∃ A₂ ∈ extremalBases m, #A₁ ≠ #A₂ := Filter.eventually_atTop

/-! ### 2. Largest Cyclic Gap and Asymptotic Gap-Ratio Upper Bound -/

private lemma le_foldr_max_zero {x : ℕ} {l : List ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons hd tl ih =>
    rcases List.mem_cons.mp hx with rfl | htl
    · exact le_max_left x (tl.foldr max 0)
    · exact (ih htl).trans (le_max_right hd (tl.foldr max 0))

private lemma foldr_max_zero_le {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => exact Nat.zero_le B
  | cons hd tl ih =>
    exact max_le (h hd List.mem_cons_self) (ih fun x hx ↦ h x (List.mem_cons_of_mem hd hx))

private lemma foldr_max_zero_mem_of_ne_nil : ∀ {l : List ℕ}, l ≠ [] → l.foldr max 0 ∈ l
  | [], h => (h rfl).elim
  | [_], _ => by simp
  | x :: y :: tl, _ => by
    change max x ((y :: tl).foldr max 0) ∈ x :: y :: tl
    rcases le_total x ((y :: tl).foldr max 0) with hle | hge
    · rw [max_eq_right hle]
      exact List.mem_cons_of_mem x (foldr_max_zero_mem_of_ne_nil (List.cons_ne_nil y tl))
    · rw [max_eq_left hge]; exact List.mem_cons_self

private lemma sup'_eq_sSup_image {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    s.sup' hs f = sSup (f '' (s : Set α)) := by
  have hbdd : BddAbove (f '' (s : Set α)) := (s.finite_toSet.image f).bddAbove
  obtain ⟨a₀, ha₀⟩ := hs
  refine le_antisymm (Finset.sup'_le _ _ fun a ha ↦ le_csSup hbdd ⟨a, ha, rfl⟩) ?_
  refine csSup_le ⟨f a₀, a₀, ha₀, rfl⟩ ?_; rintro _ ⟨a, ha, rfl⟩; exact Finset.le_sup' f ha

/-- The largest cyclic gap `G(A)` of a finite subset `A ⊆ ZMod m`: sorting the canonical
representatives `a₁ < a₂ < ⋯ < a_t` of `A` in `{0, ..., m - 1}` and setting `a_{t + 1} = a₁ + m`,
`maxCyclicGap A` is `max_{1 ≤ i ≤ t} (a_{i + 1} - a_i)`, and `0` when `A = ∅`. -/
def maxCyclicGap {m : ℕ} [NeZero m] (A : Finset (ZMod m)) : ℕ :=
  match (finsetZModEquivSubsetRange m A).1.sort (· ≤ ·) with
  | [] => 0
  | a₁ :: rest => (List.zipWith (fun x y ↦ y - x) (a₁ :: rest) (rest ++ [a₁ + m])).foldr max 0

/-- Definitional unfolding of `maxCyclicGap` in terms of `(A.image ZMod.val).sort (· ≤ ·)`. -/
theorem maxCyclicGap_def {m : ℕ} [NeZero m] (A : Finset (ZMod m)) :
    maxCyclicGap A = match (A.image ZMod.val).sort (· ≤ ·) with
      | [] => 0
      | a₁ :: rest =>
        (List.zipWith (fun x y ↦ y - x) (a₁ :: rest) (rest ++ [a₁ + m])).foldr max 0 := rfl

/-- The largest cyclic gap of the empty set is `0`. -/
@[simp, grind =] theorem maxCyclicGap_empty (m : ℕ) [NeZero m] :
    maxCyclicGap (∅ : Finset (ZMod m)) = 0 := by simp [maxCyclicGap_def]

private lemma extList_strictMono {m a₁ : ℕ} {rest : List ℕ}
    (hsort : (a₁ :: rest).SortedLT) (hlt_m : ∀ x ∈ a₁ :: rest, x < m)
    {p q : ℕ} (hp : p < ((a₁ :: rest) ++ [a₁ + m]).length)
    (hq : q < ((a₁ :: rest) ++ [a₁ + m]).length) (hpq : p < q) :
    ((a₁ :: rest) ++ [a₁ + m])[p]'hp < ((a₁ :: rest) ++ [a₁ + m])[q]'hq := by
  have hlen : ((a₁ :: rest) ++ [a₁ + m]).length = (a₁ :: rest).length + 1 := by simp
  have hp_lt : p < (a₁ :: rest).length := by omega
  have hp_eq : ((a₁ :: rest) ++ [a₁ + m])[p]'hp = (a₁ :: rest)[p]'hp_lt :=
    List.getElem_append_left hp_lt
  rcases lt_or_eq_of_le (show q ≤ (a₁ :: rest).length by omega) with hq_lt | rfl
  · rw [hp_eq, List.getElem_append_left hq_lt]
    exact List.pairwise_iff_getElem.mp hsort.pairwise p q hp_lt hq_lt hpq
  · have hq_eq : ((a₁ :: rest) ++ [a₁ + m])[(a₁ :: rest).length]'hq = a₁ + m := by
      simp [List.getElem_append_right]
    rw [hp_eq, hq_eq]; have := hlt_m _ (List.getElem_mem hp_lt); omega

private lemma extList_mono {m a₁ : ℕ} {rest : List ℕ}
    (hsort : (a₁ :: rest).SortedLT) (hlt_m : ∀ x ∈ a₁ :: rest, x < m)
    {p q : ℕ} (hp : p < ((a₁ :: rest) ++ [a₁ + m]).length)
    (hq : q < ((a₁ :: rest) ++ [a₁ + m]).length) (hpq : p ≤ q) :
    ((a₁ :: rest) ++ [a₁ + m])[p]'hp ≤ ((a₁ :: rest) ++ [a₁ + m])[q]'hq := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact le_rfl
  · exact (extList_strictMono hsort hlt_m hp hq hlt).le

private lemma zipWith_gap_eq_extList (m a₁ : ℕ) (rest : List ℕ) {i : ℕ}
    (hi : i < (List.zipWith (fun x y ↦ y - x) (a₁ :: rest) (rest ++ [a₁ + m])).length)
    (hi0 : i < ((a₁ :: rest) ++ [a₁ + m]).length)
    (hi1 : i + 1 < ((a₁ :: rest) ++ [a₁ + m]).length) :
    (List.zipWith (fun x y ↦ y - x) (a₁ :: rest) (rest ++ [a₁ + m]))[i]'hi =
      ((a₁ :: rest) ++ [a₁ + m])[i + 1]'hi1 - ((a₁ :: rest) ++ [a₁ + m])[i]'hi0 := by
  have hi_l : i < (a₁ :: rest).length := by simp at hi ⊢; omega
  rw [List.getElem_zipWith, List.getElem_append_left hi_l]; rfl

/-- Every nonempty subset `A ⊆ ZMod m` has strictly positive largest cyclic gap. -/
theorem maxCyclicGap_pos_of_nonempty {m : ℕ} [NeZero m] {A : Finset (ZMod m)} (hA : A.Nonempty) :
    0 < maxCyclicGap A := by
  rw [maxCyclicGap_def]
  have hlen_pos : 0 < ((A.image ZMod.val).sort (· ≤ ·)).length := by
    rw [Finset.length_sort]; exact Finset.card_pos.mpr (hA.image ZMod.val)
  have hsort_all := Finset.sortedLT_sort (A.image ZMod.val)
  have hlt_all : ∀ x ∈ (A.image ZMod.val).sort (· ≤ ·), x < m := fun x hx ↦ by
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hx); exact ZMod.val_lt z
  rcases hls : (A.image ZMod.val).sort (· ≤ ·) with _ | ⟨a₁, rest⟩
  · simp [hls] at hlen_pos
  · rw [hls] at hsort_all hlt_all
    have h0 : 0 < (List.zipWith (fun x y ↦ y - x) (a₁ :: rest) (rest ++ [a₁ + m])).length := by simp
    have hgap0 := zipWith_gap_eq_extList m a₁ rest h0 (by simp) (by simp)
    have hlt01 := extList_strictMono hsort_all hlt_all
      (p := 0) (q := 0 + 1) (by simp) (by simp) (by decide)
    exact (by omega : 0 < (List.zipWith (fun x y ↦ y - x) (a₁ :: rest) (rest ++ [a₁ + m]))[0]'h0
      ).trans_le (le_foldr_max_zero (List.getElem_mem h0))

/-- For every subset `A ⊆ ZMod m`, its largest cyclic gap satisfies `maxCyclicGap A ≤ m`. -/
theorem maxCyclicGap_le {m : ℕ} [NeZero m] (A : Finset (ZMod m)) : maxCyclicGap A ≤ m := by
  rw [maxCyclicGap_def]
  have hsort_all := Finset.sortedLT_sort (A.image ZMod.val)
  have hlt_all : ∀ x ∈ (A.image ZMod.val).sort (· ≤ ·), x < m := fun x hx ↦ by
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hx); exact ZMod.val_lt z
  rcases hls : (A.image ZMod.val).sort (· ≤ ·) with _ | ⟨a₁, rest⟩
  · exact Nat.zero_le m
  · rw [hls] at hsort_all hlt_all
    refine foldr_max_zero_le fun g hg ↦ ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    have hi_len : i < (a₁ :: rest).length := by simp at hi ⊢; omega
    have hi0 : i < ((a₁ :: rest) ++ [a₁ + m]).length := by simp at hi ⊢; omega
    have hi1 : i + 1 < ((a₁ :: rest) ++ [a₁ + m]).length := by simp at hi ⊢; omega
    have ht : (a₁ :: rest).length < ((a₁ :: rest) ++ [a₁ + m]).length := by simp
    rw [zipWith_gap_eq_extList m a₁ rest hi hi0 hi1]
    have h0_le := extList_mono hsort_all hlt_all (by simp) hi0 (Nat.zero_le i)
    have hi1_le := extList_mono hsort_all hlt_all hi1 ht (by omega)
    have h0_val : ((a₁ :: rest) ++ [a₁ + m])[0]'(by simp) = a₁ := rfl
    have ht_val : ((a₁ :: rest) ++ [a₁ + m])[(a₁ :: rest).length]'ht = a₁ + m := by
      simp [List.getElem_append_right]
    omega

/-- **Cyclic-gap translation lemma**: for any nonempty subset `A ⊆ ZMod m`, translating by `-a` at
an element `a ∈ A` initiating a maximal cyclic gap places `0 ∈ (-a) +ᵥ A` and ensures every
nonzero `x ∈ (-a) +ᵥ A` satisfies `maxCyclicGap A ≤ x.val`. -/
theorem exists_vadd_zero_mem_and_maxCyclicGap_le_val {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hA : A.Nonempty) : ∃ a ∈ A, (0 : ZMod m) ∈ (-a) +ᵥ A ∧
      ∀ x ∈ (-a) +ᵥ A, x ≠ 0 → maxCyclicGap A ≤ x.val := by
  have hlen_pos : 0 < ((A.image ZMod.val).sort (· ≤ ·)).length := by
    rw [Finset.length_sort]; exact Finset.card_pos.mpr (hA.image ZMod.val)
  have hsort_all := Finset.sortedLT_sort (A.image ZMod.val)
  have hlt_all : ∀ u ∈ (A.image ZMod.val).sort (· ≤ ·), u < m := fun u hu ↦ by
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hu); exact ZMod.val_lt z
  rcases hls : (A.image ZMod.val).sort (· ≤ ·) with _ | ⟨a₁, rest⟩
  · simp [hls] at hlen_pos
  · have hsort : (a₁ :: rest).SortedLT := hls ▸ hsort_all
    have hlt_m : ∀ u ∈ a₁ :: rest, u < m := hls ▸ hlt_all
    have hG_eq : maxCyclicGap A =
        (List.zipWith (fun x y ↦ y - x) (a₁ :: rest) (rest ++ [a₁ + m])).foldr max 0 := by
      rw [maxCyclicGap_def, hls]
    have hgaps_ne : List.zipWith (fun x y ↦ y - x) (a₁ :: rest) (rest ++ [a₁ + m]) ≠ [] :=
      fun hnil ↦ by
        have : (List.zipWith (fun x y ↦ y - x) (a₁ :: rest) (rest ++ [a₁ + m])).length = 0 := by
          simp [hnil]
        simp at this
    obtain ⟨j, hj_gaps, hj_eq⟩ :=
      List.mem_iff_getElem.mp (hG_eq ▸ foldr_max_zero_mem_of_ne_nil hgaps_ne)
    have hj : j < (a₁ :: rest).length := by simp at hj_gaps ⊢; omega
    have hj0 : j < ((a₁ :: rest) ++ [a₁ + m]).length := by simp at hj_gaps ⊢; omega
    have hj1 : j + 1 < ((a₁ :: rest) ++ [a₁ + m]).length := by simp at hj_gaps ⊢; omega
    have ht : (a₁ :: rest).length < ((a₁ :: rest) ++ [a₁ + m]).length := by simp
    have hj_gap : ((a₁ :: rest) ++ [a₁ + m])[j + 1]'hj1 -
        ((a₁ :: rest) ++ [a₁ + m])[j]'hj0 = maxCyclicGap A := by
      rw [← hj_eq, zipWith_gap_eq_extList m a₁ rest hj_gaps hj0 hj1]
    have hlj_mem_sort : (a₁ :: rest)[j]'hj ∈ (A.image ZMod.val).sort (· ≤ ·) := by
      rw [hls]; exact List.getElem_mem hj
    obtain ⟨a, haA, haval⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hlj_mem_sort)
    refine ⟨a, haA, Finset.mem_vadd_finset.mpr ⟨a, haA, neg_add_cancel a⟩, fun x hx hx0 ↦ ?_⟩
    obtain ⟨b, hbA, rfl⟩ := Finset.mem_vadd_finset.mp hx
    change maxCyclicGap A ≤ (-a + b).val
    have hba_ne : b ≠ a := fun hba ↦ hx0 (hba ▸ neg_add_cancel a)
    have hb_mem_sort : b.val ∈ a₁ :: rest := by
      rw [← hls, Finset.mem_sort]; exact Finset.mem_image_of_mem ZMod.val hbA
    obtain ⟨i, hi, hival⟩ := List.mem_iff_getElem.mp hb_mem_sort
    have hij : i ≠ j := fun heq ↦ by
      subst heq; exact hba_ne (ZMod.val_injective m (haval.trans hival).symm)
    have hi0 : i < ((a₁ :: rest) ++ [a₁ + m]).length := by simp at hi ⊢; omega
    have hlj_ext : (a₁ :: rest)[j]'hj = ((a₁ :: rest) ++ [a₁ + m])[j]'hj0 :=
      (List.getElem_append_left hj).symm
    have hli_ext : (a₁ :: rest)[i]'hi = ((a₁ :: rest) ++ [a₁ + m])[i]'hi0 :=
      (List.getElem_append_left hi).symm
    have hb_lt := ZMod.val_lt b; have ha_lt := ZMod.val_lt a
    rcases lt_or_gt_of_ne hij with hij_lt | hij_gt
    · have h_i_lt_j := extList_strictMono hsort hlt_m hi0 hj0 hij_lt
      have h0_le_i := extList_mono hsort hlt_m (by simp) hi0 (Nat.zero_le i)
      have hj1_le_t := extList_mono hsort hlt_m hj1 ht (by omega)
      have h0_val : ((a₁ :: rest) ++ [a₁ + m])[0]'(by simp) = a₁ := rfl
      have ht_val : ((a₁ :: rest) ++ [a₁ + m])[(a₁ :: rest).length]'ht = a₁ + m := by
        simp [List.getElem_append_right]
      have hcast : ((b.val + m - a.val : ℕ) : ZMod m) = -a + b := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; abel
      rw [← hcast, ZMod.val_natCast_of_lt (by omega)]; omega
    · have hj1_le_i := extList_mono hsort hlt_m hj1 hi0 (by omega)
      have hj_lt_j1 := extList_strictMono hsort hlt_m hj0 hj1 (by omega)
      have hcast : ((b.val - a.val : ℕ) : ZMod m) = -a + b := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; abel
      rw [← hcast, ZMod.val_natCast_of_lt (by omega)]; omega

/-- **Sharp finite cyclic-gap bound**: for every modulus `m ≥ 2` and every extremal Ruzsa basis
`A ∈ extremalBases m`, twice the largest cyclic gap is at most `m + 1`. -/
theorem two_mul_maxCyclicGap_le_add_one {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {A : Finset (ZMod m)} (hA : A ∈ extremalBases m) : 2 * maxCyclicGap A ≤ m + 1 := by
  by_contra hgt
  obtain ⟨a, _, _, hgap⟩ :=
    exists_vadd_zero_mem_and_maxCyclicGap_le_val (nonempty_of_mem_extremalBases hA)
  let B : Finset (ZMod m) := (-a) +ᵥ A
  have hcov1 : 1 ≤ B.addConvolution B (1 : ZMod m) :=
    (mem_extremalBases_iff_addConvolution.mp (vadd_mem_extremalBases hA (-a)) (1 : ZMod m)).1
  obtain ⟨x, hxB, y, hyB, hxy⟩ :=
    Finset.mem_add.mp (Finset.addConvolution_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcov1))
  have hone_val : (1 : ZMod m).val = 1 := by
    simpa using ZMod.val_natCast_of_lt (a := 1) (n := m) (by omega)
  have hone_ne : (1 : ZMod m) ≠ 0 := fun h0 ↦ by rw [h0, ZMod.val_zero] at hone_val; omega
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [zero_add] at hxy; subst hxy; have := hgap 1 hyB hone_ne; omega
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [add_zero] at hxy; subst hxy; have := hgap 1 hxB hone_ne; omega
  have hx_ge := hgap x hxB hx0; have hy_ge := hgap y hyB hy0
  have hx_lt := ZMod.val_lt x; have hy_lt := ZMod.val_lt y
  have hcast : ((x.val + y.val - m : ℕ) : ZMod m) = x + y := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, sub_zero,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hval_sum : (x + y).val = x.val + y.val - m := by
    rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
  rw [hxy, hone_val] at hval_sum; omega

/-- Sharpness witness for `two_mul_maxCyclicGap_le_add_one` on `ZMod 3`: `{0, 1}` is an extremal
Ruzsa basis of `ZMod 3` with `2 * maxCyclicGap {0, 1} = 4 = 3 + 1`. -/
theorem exists_two_mul_maxCyclicGap_eq_add_one_three :
    ∃ A ∈ extremalBases 3, 2 * maxCyclicGap A = 3 + 1 := by
  refine ⟨({0, 1} : Finset (ZMod 3)), ?_, ?_⟩
  · rw [mem_extremalBases_iff_addConvolution, ZMod.ruzsaNumber_three]; decide
  · have himg : (({0, 1} : Finset (ZMod 3)).image ZMod.val) = [0, 1].toFinset := by decide
    have hsort : ([0, 1].toFinset.sort (· ≤ ·)) = [0, 1] :=
      (List.toFinset_sort (r := (· ≤ ·)) (by decide)).mpr (by decide)
    rw [maxCyclicGap_def, himg, hsort]; decide

/-- Normalized supremum cyclic gap ratio `sup_{A ∈ extremalBases m} G(A) / m`, `0` at `m = 0`. -/
noncomputable def supCyclicGapRatio (m : ℕ) : ℝ :=
  if hm : m = 0 then 0 else let _ : NeZero m := ⟨hm⟩
    (extremalBases m).sup' (extremalBases_nonempty m) fun A ↦ (maxCyclicGap A : ℝ) / (m : ℝ)

/-- Definitional unfolding of `supCyclicGapRatio`. -/
theorem supCyclicGapRatio_def (m : ℕ) : supCyclicGapRatio m = if hm : m = 0 then 0 else
    let _ : NeZero m := ⟨hm⟩
    (extremalBases m).sup' (extremalBases_nonempty m) fun A ↦ (maxCyclicGap A : ℝ) / (m : ℝ) := rfl

/-- At `m = 0`, `supCyclicGapRatio 0 = 0`. -/
@[simp, grind =] theorem supCyclicGapRatio_zero : supCyclicGapRatio 0 = 0 := by
  simp [supCyclicGapRatio_def]

/-- For positive `m`, `supCyclicGapRatio m` equals the `Finset.sup'` over `extremalBases m`. -/
theorem supCyclicGapRatio_eq_sup' (m : ℕ) [inst : NeZero m] : supCyclicGapRatio m =
    (extremalBases m).sup' (extremalBases_nonempty m) fun A ↦ (maxCyclicGap A : ℝ) / (m : ℝ) := by
  rw [supCyclicGapRatio_def]; split_ifs with hm
  · exact (inst.out hm).elim
  · cases (Subsingleton.elim (⟨hm⟩ : NeZero m) inst); rfl

/-- Equivalence of `supCyclicGapRatio m` with the real `sSup` over `(extremalBases m : Set _)`. -/
theorem supCyclicGapRatio_eq_sSup (m : ℕ) [NeZero m] : supCyclicGapRatio m =
    sSup ((fun A : Finset (ZMod m) ↦ (maxCyclicGap A : ℝ) / (m : ℝ)) ''
      (extremalBases m : Set (Finset (ZMod m)))) := by
  rw [supCyclicGapRatio_eq_sup', sup'_eq_sSup_image]

/-- `supCyclicGapRatio m` is nonnegative for every `m : ℕ`. -/
theorem supCyclicGapRatio_nonneg (m : ℕ) : 0 ≤ supCyclicGapRatio m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · let _ : NeZero m := ⟨hm⟩; rw [supCyclicGapRatio_eq_sup']
    obtain ⟨A₀, hA₀⟩ := extremalBases_nonempty m
    exact (by positivity : 0 ≤ (maxCyclicGap A₀ : ℝ) / (m : ℝ)).trans
      (Finset.le_sup' (fun A ↦ (maxCyclicGap A : ℝ) / (m : ℝ)) hA₀)

/-- `supCyclicGapRatio m` is bounded above by `1` for every `m : ℕ`. -/
theorem supCyclicGapRatio_le_one (m : ℕ) : supCyclicGapRatio m ≤ 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · norm_num
  · let _ : NeZero m := ⟨hm⟩; rw [supCyclicGapRatio_eq_sup']
    refine Finset.sup'_le _ _ fun A _ ↦ ?_
    rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))]; exact_mod_cast maxCyclicGap_le A

/-- Combined bounds `0 ≤ supCyclicGapRatio m ≤ 1` for every `m : ℕ`. -/
theorem supCyclicGapRatio_bounds (m : ℕ) : 0 ≤ supCyclicGapRatio m ∧ supCyclicGapRatio m ≤ 1 :=
  ⟨supCyclicGapRatio_nonneg m, supCyclicGapRatio_le_one m⟩

/-- For every modulus `m ≥ 2`, `supCyclicGapRatio m ≤ (m + 1) / (2 * m)`. -/
theorem supCyclicGapRatio_le_add_one_div_two_mul {m : ℕ} (hm : 2 ≤ m) :
    supCyclicGapRatio m ≤ ((m : ℝ) + 1) / (2 * (m : ℝ)) := by
  let _ : NeZero m := ⟨by omega⟩; rw [supCyclicGapRatio_eq_sup']
  refine Finset.sup'_le _ _ fun A hA ↦ ?_
  have hgap : (2 : ℝ) * (maxCyclicGap A : ℝ) ≤ (m : ℝ) + 1 := by
    exact_mod_cast two_mul_maxCyclicGap_le_add_one hm hA
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- Eventual upper boundedness of `supCyclicGapRatio` along `Filter.atTop`, guarding `limsup`. -/
theorem isBoundedUnder_supCyclicGapRatio :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop supCyclicGapRatio :=
  Filter.isBoundedUnder_of ⟨1, supCyclicGapRatio_le_one⟩

/-- Frequent lower boundedness (`IsCoboundedUnder`) of `supCyclicGapRatio` along `Filter.atTop`. -/
theorem isCoboundedUnder_supCyclicGapRatio :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop supCyclicGapRatio :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop supCyclicGapRatio_nonneg

/-- Open problem asking whether `sup_{A ∈ extremalBases m} G(A) / m` tends to `0` as `m → ∞`. -/
def VanishingMaxCyclicGapProblem : Prop := Filter.Tendsto supCyclicGapRatio Filter.atTop (nhds 0)

/-- Definitional unfolding of `VanishingMaxCyclicGapProblem`. -/
theorem vanishingMaxCyclicGapProblem_def :
    VanishingMaxCyclicGapProblem = Filter.Tendsto supCyclicGapRatio Filter.atTop (nhds 0) := rfl

/-- Logical characterization of `VanishingMaxCyclicGapProblem`. -/
@[grind =] theorem vanishingMaxCyclicGapProblem_iff :
    VanishingMaxCyclicGapProblem ↔ Filter.Tendsto supCyclicGapRatio Filter.atTop (nhds 0) := Iff.rfl

/-- Unconditional asymptotic upper bound `limsup_{m → ∞} sup_{A ∈ extremalBases m} G(A) / m ≤ 1 / 2`
for the normalized maximum cyclic gap of extremal Ruzsa bases. -/
theorem limsup_supCyclicGapRatio_le_half :
    Filter.limsup supCyclicGapRatio Filter.atTop ≤ 1 / 2 := by
  have h_eps : ∀ ε : ℝ, 0 < ε → Filter.limsup supCyclicGapRatio Filter.atTop ≤ 1 / 2 + ε := by
    intro ε hε
    refine Filter.limsup_le_of_le isCoboundedUnder_supCyclicGapRatio
      (Filter.eventually_atTop.mpr ⟨max 2 ⌈1 / (2 * ε)⌉₊, fun m hm ↦ ?_⟩)
    have hm2 : 2 ≤ m := (le_max_left _ _).trans hm
    have hm_ceil : (1 / (2 * ε) : ℝ) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hm)
    have hm_ne : (m : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < m).ne'
    have h1_le : 1 ≤ 2 * ε * (m : ℝ) := by
      linarith [(div_le_iff₀ (by positivity : 0 < 2 * ε)).mp hm_ceil]
    have hinv_le : 1 / (2 * (m : ℝ)) ≤ ε := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * (m : ℝ))]; linarith
    calc
      supCyclicGapRatio m ≤ ((m : ℝ) + 1) / (2 * (m : ℝ)) :=
        supCyclicGapRatio_le_add_one_div_two_mul hm2
      _ = 1 / 2 + 1 / (2 * (m : ℝ)) := by field_simp
      _ ≤ 1 / 2 + ε := by linarith
  by_contra hlt; push Not at hlt
  linarith [h_eps ((Filter.limsup supCyclicGapRatio Filter.atTop - 1 / 2) / 2) (by linarith)]

/-! ### 3. Parity Split, Even-Residue Density, and Conditional Equidistribution Bounds -/

/-- Subset `E_A = {a ∈ A | 2 ∣ a.val}` of even-representative elements of `A ⊆ ZMod m`. -/
def evenPart {m : ℕ} (A : Finset (ZMod m)) : Finset (ZMod m) := A.filter fun a ↦ 2 ∣ a.val

/-- Definitional unfolding of `evenPart`. -/
theorem evenPart_def {m : ℕ} (A : Finset (ZMod m)) : evenPart A = A.filter fun a ↦ 2 ∣ a.val := rfl

/-- Membership characterization for `evenPart`. -/
@[simp, grind =] theorem mem_evenPart {m : ℕ} {A : Finset (ZMod m)} {a : ZMod m} :
    a ∈ evenPart A ↔ a ∈ A ∧ 2 ∣ a.val := Finset.mem_filter

/-- Subset `O_A = {a ∈ A | ¬ 2 ∣ a.val}` of odd-representative elements of `A ⊆ ZMod m`. -/
def oddPart {m : ℕ} (A : Finset (ZMod m)) : Finset (ZMod m) := A.filter fun a ↦ ¬ 2 ∣ a.val

/-- Definitional unfolding of `oddPart`. -/
theorem oddPart_def {m : ℕ} (A : Finset (ZMod m)) : oddPart A = A.filter fun a ↦ ¬ 2 ∣ a.val := rfl

/-- Membership characterization for `oddPart`. -/
@[simp, grind =] theorem mem_oddPart {m : ℕ} {A : Finset (ZMod m)} {a : ZMod m} :
    a ∈ oddPart A ↔ a ∈ A ∧ ¬ 2 ∣ a.val := Finset.mem_filter

/-- `evenPart A` and `oddPart A` are disjoint. -/
theorem disjoint_evenPart_oddPart {m : ℕ} (A : Finset (ZMod m)) :
    Disjoint (evenPart A) (oddPart A) := Finset.disjoint_filter_filter_not A A _

/-- `evenPart A` and `oddPart A` partition `A`. -/
theorem evenPart_union_oddPart {m : ℕ} (A : Finset (ZMod m)) : evenPart A ∪ oddPart A = A :=
  Finset.filter_union_filter_not_eq _ A

/-- Cardinality partition `#(evenPart A) + #(oddPart A) = #A`. -/
theorem card_evenPart_add_card_oddPart {m : ℕ} (A : Finset (ZMod m)) :
    #(evenPart A) + #(oddPart A) = #A := Finset.card_filter_add_card_filter_not _

/-- Even-residue density `p_m(A) = #(evenPart A) / #A` of a finite subset `A ⊆ ZMod m`. -/
noncomputable def evenDensity {m : ℕ} (A : Finset (ZMod m)) : ℝ := (#(evenPart A) : ℝ) / (#A : ℝ)

/-- Definitional unfolding of `evenDensity`. -/
theorem evenDensity_def {m : ℕ} (A : Finset (ZMod m)) :
    evenDensity A = (#(evenPart A) : ℝ) / (#A : ℝ) := rfl

/-- `evenDensity A` is nonnegative for every `A : Finset (ZMod m)`. -/
theorem evenDensity_nonneg {m : ℕ} (A : Finset (ZMod m)) : 0 ≤ evenDensity A := by
  rw [evenDensity_def]; positivity

/-- `evenDensity A` is bounded above by `1` for every `A : Finset (ZMod m)`. -/
theorem evenDensity_le_one {m : ℕ} (A : Finset (ZMod m)) : evenDensity A ≤ 1 := by
  rw [evenDensity_def]; rcases A.eq_empty_or_nonempty with rfl | hne
  · norm_num [evenPart_def]
  · rw [div_le_one (Nat.cast_pos.mpr (Finset.card_pos.mpr hne))]
    exact_mod_cast Finset.card_filter_le A _

/-- Complementary odd-residue density identity `1 - evenDensity A = #(oddPart A) / #A`. -/
theorem one_sub_evenDensity {m : ℕ} {A : Finset (ZMod m)} (hA : A.Nonempty) :
    1 - evenDensity A = (#(oddPart A) : ℝ) / (#A : ℝ) := by
  have hne : (#A : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr hA)).ne'
  have hpart : (#(evenPart A) : ℝ) + (#(oddPart A) : ℝ) = (#A : ℝ) := by
    exact_mod_cast card_evenPart_add_card_oddPart A
  rw [evenDensity_def]; field_simp; linarith

private lemma val_add_mod_two_of_even {m : ℕ} [NeZero m] (heven : 2 ∣ m) (a b : ZMod m) :
    (a + b).val % 2 = (a.val + b.val) % 2 := by
  have hcast : ((a.val + b.val : ℕ) : ZMod m) = a + b := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ heven]

private lemma card_odd_residues_eq_div_two {m : ℕ} [NeZero m] (heven : 2 ∣ m) :
    #{n : ZMod m | ¬ 2 ∣ n.val} = m / 2 := by
  have hm_eq : 2 * (m / 2) = m := Nat.mul_div_cancel' heven
  rw [← Finset.card_range (m / 2)]
  refine (Finset.card_nbij' (fun j ↦ ((2 * j + 1 : ℕ) : ZMod m))
    (fun n ↦ n.val / 2) ?_ ?_ ?_ ?_).symm
  · intro j hj; dsimp only; rw [Finset.mem_coe, Finset.mem_range] at hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      ZMod.val_natCast_of_lt (by omega : 2 * j + 1 < m)]; omega
  · intro n hn; dsimp only
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hn
    have := ZMod.val_lt n; rw [Finset.mem_coe, Finset.mem_range]; omega
  · intro j hj; dsimp only; rw [Finset.mem_coe, Finset.mem_range] at hj
    rw [ZMod.val_natCast_of_lt (by omega : 2 * j + 1 < m)]; omega
  · intro n hn; dsimp only
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hn
    rw [show 2 * (n.val / 2) + 1 = n.val by omega, ZMod.natCast_zmod_val]

private lemma sum_odd_addConvolution_eq_two_mul_evenPart_mul_oddPart {m : ℕ} [NeZero m]
    (heven : 2 ∣ m) (A : Finset (ZMod m)) :
    ∑ n ∈ Finset.univ.filter (fun n : ZMod m ↦ ¬ 2 ∣ n.val), A.addConvolution A n =
      2 * #(evenPart A) * #(oddPart A) := by
  let OddRes : Finset (ZMod m) := Finset.univ.filter fun n : ZMod m ↦ ¬ 2 ∣ n.val
  have hfib : ∑ n ∈ OddRes, A.addConvolution A n = #{p ∈ A ×ˢ A | ¬ 2 ∣ (p.1 + p.2).val} := by
    simp_rw [← Finset.card_add_eq]
    rw [Finset.sum_card_fiberwise_eq_card_filter]; congr 1; ext p; simp [OddRes]
  have hset_eq : ({p ∈ A ×ˢ A | ¬ 2 ∣ (p.1 + p.2).val} : Finset (ZMod m × ZMod m)) =
      evenPart A ×ˢ oddPart A ∪ oddPart A ×ˢ evenPart A := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, mem_evenPart, mem_oddPart]
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
      val_add_mod_two_of_even heven a b]
    refine ⟨fun ⟨⟨ha, hb⟩, _⟩ ↦ ?_, ?_⟩
    · rcases (by omega : a.val % 2 = 0 ∨ a.val % 2 = 1) with ha0 | ha1
      · exact Or.inl ⟨⟨ha, ha0⟩, ⟨hb, by omega⟩⟩
      · exact Or.inr ⟨⟨ha, by omega⟩, ⟨hb, by omega⟩⟩
    · rintro (⟨⟨ha, _⟩, ⟨hb, _⟩⟩ | ⟨⟨ha, _⟩, ⟨hb, _⟩⟩) <;> exact ⟨⟨ha, hb⟩, by omega⟩
  have hdisj : Disjoint (evenPart A ×ˢ oddPart A) (oddPart A ×ˢ evenPart A) :=
    Finset.disjoint_left.mpr fun p hp1 hp2 ↦ Finset.disjoint_left.mp (disjoint_evenPart_oddPart A)
      (Finset.mem_product.mp hp1).1 (Finset.mem_product.mp hp2).1
  rw [hfib, hset_eq, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]
  ring

/-- Natural-number form of the product bounds on `#(evenPart A) * #(oddPart A)` for even moduli
`m` and extremal bases `A ∈ extremalBases m`. -/
theorem evenPart_mul_oddPart_nat_bounds {m : ℕ} [NeZero m] (heven : 2 ∣ m)
    {A : Finset (ZMod m)} (hA : A ∈ extremalBases m) :
    m ≤ 2 * #(evenPart A) * #(oddPart A) ∧
      2 * #(evenPart A) * #(oddPart A) ≤ (ZMod.ruzsaNumber m / 2) * m := by
  let OddRes : Finset (ZMod m) := Finset.univ.filter fun n : ZMod m ↦ ¬ 2 ∣ n.val
  have hcard_odd : #OddRes = m / 2 := card_odd_residues_eq_div_two heven
  have hsum_eq := sum_odd_addConvolution_eq_two_mul_evenPart_mul_oddPart heven A
  have hm_eq : 2 * (m / 2) = m := Nat.mul_div_cancel' heven
  have hpt : ∀ n ∈ OddRes,
      2 ≤ A.addConvolution A n ∧ A.addConvolution A n ≤ 2 * (ZMod.ruzsaNumber m / 2) := by
    intro n hn; have hn_odd : ¬ 2 ∣ n.val := (Finset.mem_filter.mp hn).2
    have hdiag_empty : ({a ∈ A | a + a = n} : Finset (ZMod m)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun a _ hsum ↦ hn_odd (Nat.dvd_iff_mod_eq_zero.mpr (by
        have hmod := val_add_mod_two_of_even heven a a; rw [hsum] at hmod; omega))
    have hnot_odd : ¬ Odd (A.addConvolution A n) := by
      rw [odd_addConvolution_iff, hdiag_empty, Finset.card_empty]; decide
    have hbounds := mem_extremalBases_iff_addConvolution.mp hA n
    rw [Nat.odd_iff] at hnot_odd; exact ⟨by omega, by omega⟩
  refine ⟨?_, ?_⟩
  · calc
      m = (m / 2) * 2 := by omega
      _ = ∑ _n ∈ OddRes, 2 := by rw [Finset.sum_const, hcard_odd, smul_eq_mul]
      _ ≤ ∑ n ∈ OddRes, A.addConvolution A n := Finset.sum_le_sum fun n hn ↦ (hpt n hn).1
      _ = 2 * #(evenPart A) * #(oddPart A) := hsum_eq
  · calc
      2 * #(evenPart A) * #(oddPart A) = ∑ n ∈ OddRes, A.addConvolution A n := hsum_eq.symm
      _ ≤ ∑ _n ∈ OddRes, 2 * (ZMod.ruzsaNumber m / 2) := Finset.sum_le_sum fun n hn ↦ (hpt n hn).2
      _ = (ZMod.ruzsaNumber m / 2) * (2 * (m / 2)) := by
        rw [Finset.sum_const, hcard_odd, smul_eq_mul]; ring
      _ = (ZMod.ruzsaNumber m / 2) * m := by rw [hm_eq]

/-- Product bounds on `#(evenPart A) * #(oddPart A)` for even moduli `m` and extremal bases
`A ∈ extremalBases m`: `m / 2 ≤ |E_A| * |O_A| ≤ (⌊R_m / 2⌋ / 2) * m`. -/
theorem evenPart_mul_oddPart_bounds {m : ℕ} [NeZero m] (heven : 2 ∣ m)
    {A : Finset (ZMod m)} (hA : A ∈ extremalBases m) :
    (m : ℝ) / 2 ≤ (#(evenPart A) : ℝ) * (#(oddPart A) : ℝ) ∧
      (#(evenPart A) : ℝ) * (#(oddPart A) : ℝ) ≤
        (⌊(ZMod.ruzsaNumber m : ℝ) / 2⌋ : ℝ) / 2 * (m : ℝ) := by
  obtain ⟨hlo, hhi⟩ := evenPart_mul_oddPart_nat_bounds heven hA
  have hlo_real : (m : ℝ) ≤ 2 * (#(evenPart A) : ℝ) * (#(oddPart A) : ℝ) := by exact_mod_cast hlo
  have hhi_real : 2 * (#(evenPart A) : ℝ) * (#(oddPart A) : ℝ) ≤
      ((ZMod.ruzsaNumber m / 2 : ℕ) : ℝ) * (m : ℝ) := by exact_mod_cast hhi
  rw [floor_ruzsaNumber_div_two_eq]; exact ⟨by linarith, by linarith⟩

/-- Strict positivity of `1 / 4 - 1 / (2 * (ruzsaStar m + ε))` for `m > 45` and `ε > 0`. -/
theorem evenDensityRadicand_pos_of_gt_45 {m : ℕ} [NeZero m] (hm : 45 < m) {ε : ℝ} (hε : 0 < ε) :
    0 < 1 / 4 - 1 / (2 * (ruzsaStar m + ε)) := by
  have h4 := four_le_ruzsaStar_of_gt_45 hm
  have hlt : 1 / (2 * (ruzsaStar m + ε)) < 1 / 8 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  linarith

/-- Asymptotic deviation bound `|evenDensity A - 1 / 2| ≤ √(1 / 4 - 1 / (2 * (ruzsaStar m + ε)))`
for even moduli `m` and extremal Ruzsa bases `A ∈ extremalBases m`. -/
theorem abs_evenDensity_sub_half_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ [NeZero m], 2 ∣ m → ∀ {A : Finset (ZMod m)},
      A ∈ extremalBases m →
        |evenDensity A - 1 / 2| ≤ Real.sqrt (1 / 4 - 1 / (2 * (ruzsaStar m + ε))) := by
  filter_upwards [card_sq_bounds_ruzsaStar hε, Filter.eventually_gt_atTop 45]
    with m hm hm45 _ heven A hA
  have hne : A.Nonempty := nonempty_of_mem_extremalBases hA
  have hk_ne : (#A : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr hne)).ne'
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let p : ℝ := evenDensity A
  have hp0 := evenDensity_nonneg A; have hp1 := evenDensity_le_one A
  have heven_card : (#(evenPart A) : ℝ) = p * (#A : ℝ) := by
    dsimp [p]; rw [evenDensity_def, div_mul_cancel₀ _ hk_ne]
  have hodd_card : (#(oddPart A) : ℝ) = (1 - p) * (#A : ℝ) := by
    have hsub := one_sub_evenDensity hne
    change 1 - p = (#(oddPart A) : ℝ) / (#A : ℝ) at hsub
    rw [← div_mul_cancel₀ (#(oddPart A) : ℝ) hk_ne, ← hsub]
  have hprod_lo : (m : ℝ) / 2 ≤ p * (1 - p) * (#A : ℝ) ^ 2 := by
    have hlo := (evenPart_mul_oddPart_bounds heven hA).1
    rw [heven_card, hodd_card] at hlo; nlinarith
  have hcomb : (m : ℝ) / 2 ≤ p * (1 - p) * ((ruzsaStar m + ε) * (m : ℝ)) :=
    hprod_lo.trans (mul_le_mul_of_nonneg_left (hm hA).2 (mul_nonneg hp0 (by linarith)))
  have h4 := four_le_ruzsaStar_of_gt_45 hm45
  have hp_prod_ge : 1 / (2 * (ruzsaStar m + ε)) ≤ p * (1 - p) := by
    rw [div_le_iff₀ (by linarith : 0 < 2 * (ruzsaStar m + ε))]
    have := le_of_mul_le_mul_left (a := (m : ℝ)) (by linarith) hm_pos; nlinarith
  exact (Real.sqrt_sq_eq_abs (p - 1 / 2)).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))

/-- Asymptotic two-sided bounds on the even-residue density `evenDensity A` for sufficiently large
even moduli `m` and extremal Ruzsa bases `A ∈ extremalBases m`. -/
theorem evenDensity_bounds {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ [NeZero m], 2 ∣ m → ∀ {A : Finset (ZMod m)},
      A ∈ extremalBases m →
        1 / 2 - Real.sqrt (1 / 4 - 1 / (2 * (ruzsaStar m + ε))) ≤ evenDensity A ∧
          evenDensity A ≤ 1 / 2 + Real.sqrt (1 / 4 - 1 / (2 * (ruzsaStar m + ε))) := by
  filter_upwards [abs_evenDensity_sub_half_le hε] with m hm _ heven A hA
  have ⟨hlo, hhi⟩ := abs_le.mp (hm heven hA); exact ⟨by linarith, by linarith⟩

/-- Supremum parity-density deviation `sup_{A ∈ extremalBases m} |p_m(A) - 1 / 2|`, `0` at `m = 0`.
-/
noncomputable def supEvenDensityDev (m : ℕ) : ℝ :=
  if hm : m = 0 then 0 else let _ : NeZero m := ⟨hm⟩
    (extremalBases m).sup' (extremalBases_nonempty m) fun A ↦ |evenDensity A - 1 / 2|

/-- Definitional unfolding of `supEvenDensityDev`. -/
theorem supEvenDensityDev_def (m : ℕ) : supEvenDensityDev m = if hm : m = 0 then 0 else
    let _ : NeZero m := ⟨hm⟩
    (extremalBases m).sup' (extremalBases_nonempty m) fun A ↦ |evenDensity A - 1 / 2| := rfl

/-- At `m = 0`, `supEvenDensityDev 0 = 0`. -/
@[simp, grind =] theorem supEvenDensityDev_zero : supEvenDensityDev 0 = 0 := by
  simp [supEvenDensityDev_def]

/-- For positive `m`, `supEvenDensityDev m` equals the `Finset.sup'` over `extremalBases m`. -/
theorem supEvenDensityDev_eq_sup' (m : ℕ) [inst : NeZero m] : supEvenDensityDev m =
    (extremalBases m).sup' (extremalBases_nonempty m) fun A ↦ |evenDensity A - 1 / 2| := by
  rw [supEvenDensityDev_def]; split_ifs with hm
  · exact (inst.out hm).elim
  · cases (Subsingleton.elim (⟨hm⟩ : NeZero m) inst); rfl

/-- Equivalence of `supEvenDensityDev m` with the real `sSup` over `(extremalBases m : Set _)`. -/
theorem supEvenDensityDev_eq_sSup (m : ℕ) [NeZero m] : supEvenDensityDev m =
    sSup ((fun A : Finset (ZMod m) ↦ |evenDensity A - 1 / 2|) ''
      (extremalBases m : Set (Finset (ZMod m)))) := by
  rw [supEvenDensityDev_eq_sup', sup'_eq_sSup_image]

/-- `supEvenDensityDev m` is nonnegative for every `m : ℕ`. -/
theorem supEvenDensityDev_nonneg (m : ℕ) : 0 ≤ supEvenDensityDev m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · let _ : NeZero m := ⟨hm⟩; rw [supEvenDensityDev_eq_sup']
    obtain ⟨A₀, hA₀⟩ := extremalBases_nonempty m
    exact (abs_nonneg _).trans (Finset.le_sup' (fun A ↦ |evenDensity A - 1 / 2|) hA₀)

/-- `supEvenDensityDev m ≤ 1 / 2` for every `m : ℕ`. -/
theorem supEvenDensityDev_le_half (m : ℕ) : supEvenDensityDev m ≤ 1 / 2 := by
  rcases eq_or_ne m 0 with rfl | hm
  · norm_num
  · let _ : NeZero m := ⟨hm⟩; rw [supEvenDensityDev_eq_sup']
    refine Finset.sup'_le _ _ fun A _ ↦ ?_
    have h0 := evenDensity_nonneg A; have h1 := evenDensity_le_one A
    rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- Non-triviality (`Filter.NeBot`) of `Filter.atTop ⊓ Filter.principal {m : ℕ | 2 ∣ m}`. -/
theorem neBot_atTop_inf_even : Filter.NeBot (Filter.atTop ⊓ Filter.principal {m : ℕ | 2 ∣ m}) := by
  rw [Filter.inf_principal_neBot_iff]; intro s hs
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hs
  exact ⟨2 * N, hN (2 * N) (by omega), ⟨N, rfl⟩⟩

/-- Eventual upper boundedness of `supEvenDensityDev` along the even-modulus filter. -/
theorem isBoundedUnder_supEvenDensityDev :
    Filter.IsBoundedUnder (· ≤ ·) (Filter.atTop ⊓ Filter.principal {m : ℕ | 2 ∣ m})
      supEvenDensityDev := Filter.isBoundedUnder_of ⟨1 / 2, supEvenDensityDev_le_half⟩

/-- Frequent lower boundedness (`IsCoboundedUnder`) of `supEvenDensityDev` along even moduli. -/
theorem isCoboundedUnder_supEvenDensityDev :
    Filter.IsCoboundedUnder (· ≤ ·) (Filter.atTop ⊓ Filter.principal {m : ℕ | 2 ∣ m})
      supEvenDensityDev := by
  have _ := neBot_atTop_inf_even; exact Filter.isCoboundedUnder_le_of_le _ supEvenDensityDev_nonneg

/-- Open problem asking whether `sup_{A ∈ extremalBases m} |p_m(A) - 1 / 2| → 0` along `2 ∣ m`. -/
def EvenDensityEquidistributionProblem : Prop :=
  Filter.Tendsto supEvenDensityDev (Filter.atTop ⊓ Filter.principal {m : ℕ | 2 ∣ m}) (nhds 0)

/-- Definitional unfolding of `EvenDensityEquidistributionProblem`. -/
theorem evenDensityEquidistributionProblem_def : EvenDensityEquidistributionProblem =
    Filter.Tendsto supEvenDensityDev (Filter.atTop ⊓ Filter.principal {m : ℕ | 2 ∣ m})
      (nhds 0) := rfl

/-- Logical characterization of `EvenDensityEquidistributionProblem`. -/
@[grind =] theorem evenDensityEquidistributionProblem_iff : EvenDensityEquidistributionProblem ↔
    Filter.Tendsto supEvenDensityDev (Filter.atTop ⊓ Filter.principal {m : ℕ | 2 ∣ m})
      (nhds 0) := Iff.rfl

/-- Assuming `ZMod.ruzsaNumber m = 6` for all sufficiently large `m`, the supremum parity-density
deviation along even moduli satisfies `limsup ≤ √(1 / 8)`. -/
theorem limsup_supEvenDensityDev_le_sqrt_inv_eight
    (hR : ∀ᶠ m : ℕ in Filter.atTop, ∀ [NeZero m], ZMod.ruzsaNumber m = 6) :
    Filter.limsup supEvenDensityDev (Filter.atTop ⊓ Filter.principal {m : ℕ | 2 ∣ m}) ≤
      Real.sqrt (1 / 8) := by
  let F := Filter.atTop ⊓ Filter.principal {m : ℕ | 2 ∣ m}
  have h_delta : ∀ δ : ℝ, 0 < δ → Filter.limsup supEvenDensityDev F ≤ Real.sqrt (1 / 8) + δ := by
    intro δ hδ; let ε : ℝ := 8 * δ ^ 2; have hε : 0 < ε := by positivity
    have hrad_le : Real.sqrt (1 / 4 - 1 / (2 * (4 + ε))) ≤ Real.sqrt (1 / 8) + δ := by
      have hden_ne : (8 * (1 + 2 * δ ^ 2) : ℝ) ≠ 0 := (by positivity : 0 < 8 * (1 + 2 * δ ^ 2)).ne'
      have halg : 1 / 4 - 1 / (2 * (4 + ε)) ≤ 1 / 8 + δ ^ 2 := by
        have hdiff : (1 / 8 + δ ^ 2) - (1 / 4 - 1 / (2 * (4 + ε))) =
            (6 * δ ^ 2 + 16 * δ ^ 4) / (8 * (1 + 2 * δ ^ 2)) := by dsimp [ε]; field_simp; ring
        linarith [show 0 ≤ (6 * δ ^ 2 + 16 * δ ^ 4) / (8 * (1 + 2 * δ ^ 2)) by positivity]
      have hsq_rhs : 1 / 8 + δ ^ 2 ≤ (Real.sqrt (1 / 8) + δ) ^ 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 8),
          show 0 ≤ 2 * Real.sqrt (1 / 8) * δ by positivity]
      exact (Real.sqrt_le_sqrt (halg.trans hsq_rhs)).trans_eq (Real.sqrt_sq (by positivity))
    refine Filter.limsup_le_of_le isCoboundedUnder_supEvenDensityDev
      (Filter.eventually_inf_principal.mpr ?_)
    filter_upwards [abs_evenDensity_sub_half_le hε, hR, Filter.eventually_gt_atTop 0]
      with m hm_dev hm_R hm_pos heven
    let _ : NeZero m := ⟨hm_pos.ne'⟩; rw [supEvenDensityDev_eq_sup']
    refine Finset.sup'_le _ _ fun A hA ↦ ?_
    have hA_bound := hm_dev heven hA
    rw [ruzsaStar_eq_four_of_ruzsaNumber_eq_six hm_R] at hA_bound
    exact hA_bound.trans hrad_le
  by_contra hlt; push Not at hlt
  linarith [h_delta ((Filter.limsup supEvenDensityDev F - Real.sqrt (1 / 8)) / 2) (by linarith)]

/-- Conditional on `RuzsaSixFromFortyConjecture`, the supremum parity-density deviation along even
moduli satisfies `limsup ≤ √(1 / 8)`. -/
theorem limsup_supEvenDensityDev_le_sqrt_inv_eight_of_conjecture
    (hconj : RuzsaSixFromFortyConjecture) :
    Filter.limsup supEvenDensityDev (Filter.atTop ⊓ Filter.principal {m : ℕ | 2 ∣ m}) ≤
      Real.sqrt (1 / 8) := by
  refine limsup_supEvenDensityDev_le_sqrt_inv_eight ?_
  filter_upwards [Filter.eventually_ge_atTop 40] with m hm _
  exact hconj m hm

/-! ### 4. Arithmetic Progression Lengths in Extremal Ruzsa Bases -/

/-- Predicate asserting that `A ⊆ ZMod m` contains `ℓ` pairwise distinct elements in arithmetic
progression `x, x + d, ..., x + (ℓ - 1) d` for some `x, d : ZMod m`. -/
def HasDistinctProgression {m : ℕ} (A : Finset (ZMod m)) (ℓ : ℕ) : Prop :=
  ∃ x d : ZMod m, Function.Injective (fun i : Fin ℓ ↦ x + (i.val : ZMod m) * d) ∧
    ∀ i : Fin ℓ, x + (i.val : ZMod m) * d ∈ A

/-- Definitional unfolding of `HasDistinctProgression`. -/
theorem hasDistinctProgression_def {m : ℕ} (A : Finset (ZMod m)) (ℓ : ℕ) :
    HasDistinctProgression A ℓ =
      (∃ x d : ZMod m, Function.Injective (fun i : Fin ℓ ↦ x + (i.val : ZMod m) * d) ∧
        ∀ i : Fin ℓ, x + (i.val : ZMod m) * d ∈ A) := rfl

/-- Logical characterization of `HasDistinctProgression`. -/
@[grind =] theorem hasDistinctProgression_iff {m : ℕ} (A : Finset (ZMod m)) (ℓ : ℕ) :
    HasDistinctProgression A ℓ ↔
      ∃ x d : ZMod m, Function.Injective (fun i : Fin ℓ ↦ x + (i.val : ZMod m) * d) ∧
        ∀ i : Fin ℓ, x + (i.val : ZMod m) * d ∈ A := Iff.rfl

/-- Every finite subset `A ⊆ ZMod m` trivially contains a distinct progression of length `0`. -/
theorem hasDistinctProgression_zero {m : ℕ} (A : Finset (ZMod m)) : HasDistinctProgression A 0 :=
  ⟨0, 0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- Every nonempty subset `A ⊆ ZMod m` contains a distinct progression of length `1`. -/
theorem hasDistinctProgression_one_of_nonempty {m : ℕ} {A : Finset (ZMod m)} (hA : A.Nonempty) :
    HasDistinctProgression A 1 := by
  obtain ⟨a, ha⟩ := hA; refine ⟨a, 0, fun i j _ ↦ Subsingleton.elim i j, fun i ↦ ?_⟩
  cases Subsingleton.elim i 0; simpa using ha

/-- Any distinct arithmetic progression in `A` has length at most `#A`. -/
theorem le_card_of_hasDistinctProgression {m : ℕ} {A : Finset (ZMod m)} {ℓ : ℕ}
    (h : HasDistinctProgression A ℓ) : ℓ ≤ #A := by
  obtain ⟨x, d, hinj, hmem⟩ := h
  let f : Fin ℓ → ZMod m := fun i ↦ x + (i.val : ZMod m) * d
  have hsub : Finset.univ.image f ⊆ A := fun _ hz ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact hmem i
  calc
    ℓ = #(Finset.univ : Finset (Fin ℓ)) := (Finset.card_fin ℓ).symm
    _ = #(Finset.univ.image f) := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ #A := Finset.card_le_card hsub

/-- Downward monotonicity of `HasDistinctProgression` in the length parameter. -/
theorem HasDistinctProgression.mono_le {m : ℕ} {A : Finset (ZMod m)} {ℓ₁ ℓ₂ : ℕ}
    (h : HasDistinctProgression A ℓ₂) (hle : ℓ₁ ≤ ℓ₂) : HasDistinctProgression A ℓ₁ := by
  obtain ⟨x, d, hinj, hmem⟩ := h
  refine ⟨x, d, fun _ _ hij ↦ (Fin.castLE_injective hle) (hinj (by simpa using hij)),
    fun i ↦ by simpa using hmem (Fin.castLE hle i)⟩

/-- `{ℓ : ℕ | HasDistinctProgression A ℓ}` is bounded above (by `#A`). -/
theorem bddAbove_hasDistinctProgression {m : ℕ} (A : Finset (ZMod m)) :
    BddAbove {ℓ : ℕ | HasDistinctProgression A ℓ} :=
  ⟨#A, fun _ hℓ ↦ le_card_of_hasDistinctProgression hℓ⟩

/-- Largest length `L_A` of a progression of pairwise distinct elements contained in `A`. -/
noncomputable def maxProgressionLength {m : ℕ} (A : Finset (ZMod m)) : ℕ :=
  sSup {ℓ : ℕ | HasDistinctProgression A ℓ}

/-- Definitional unfolding of `maxProgressionLength`. -/
theorem maxProgressionLength_def {m : ℕ} (A : Finset (ZMod m)) :
    maxProgressionLength A = sSup {ℓ : ℕ | HasDistinctProgression A ℓ} := rfl

/-- `maxProgressionLength A ≤ #A` for every `A : Finset (ZMod m)`. -/
theorem maxProgressionLength_le_card {m : ℕ} (A : Finset (ZMod m)) : maxProgressionLength A ≤ #A :=
  csSup_le ⟨0, hasDistinctProgression_zero A⟩ fun _ hℓ ↦ le_card_of_hasDistinctProgression hℓ

/-- Attainment of `maxProgressionLength A` by a distinct progression in `A`. -/
theorem hasDistinctProgression_maxProgressionLength {m : ℕ} (A : Finset (ZMod m)) :
    HasDistinctProgression A (maxProgressionLength A) :=
  Nat.sSup_mem ⟨0, hasDistinctProgression_zero A⟩ (bddAbove_hasDistinctProgression A)

/-- Upper-bound characterization: `HasDistinctProgression A ℓ → ℓ ≤ maxProgressionLength A`. -/
theorem le_maxProgressionLength {m : ℕ} {A : Finset (ZMod m)} {ℓ : ℕ}
    (h : HasDistinctProgression A ℓ) : ℓ ≤ maxProgressionLength A :=
  le_csSup (bddAbove_hasDistinctProgression A) h

/-- The empty set has `maxProgressionLength ∅ = 0`. -/
@[simp, grind =] theorem maxProgressionLength_empty (m : ℕ) :
    maxProgressionLength (∅ : Finset (ZMod m)) = 0 := by
  simpa using maxProgressionLength_le_card (∅ : Finset (ZMod m))

/-- Every nonempty subset `A ⊆ ZMod m` satisfies `0 < maxProgressionLength A`. -/
theorem maxProgressionLength_pos_of_nonempty {m : ℕ} {A : Finset (ZMod m)} (hA : A.Nonempty) :
    0 < maxProgressionLength A :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one
    (le_maxProgressionLength (hasDistinctProgression_one_of_nonempty hA))

/-- **Antipodal representation lower bound**: if `A ⊆ ZMod m` contains a distinct progression of
length `ℓ`, then some `n : ZMod m` has at least `ℓ` ordered representations in `A + A`. -/
theorem exists_le_addConvolution_of_hasDistinctProgression {m : ℕ} {A : Finset (ZMod m)} {ℓ : ℕ}
    (h : HasDistinctProgression A ℓ) : ∃ n : ZMod m, ℓ ≤ A.addConvolution A n := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact ⟨0, Nat.zero_le _⟩
  · obtain ⟨x, d, hinj, hmem⟩ := h
    let n : ZMod m := 2 * x + ((ℓ - 1 : ℕ) : ZMod m) * d
    let f : Fin ℓ → ZMod m := fun i ↦ x + (i.val : ZMod m) * d
    let g : Fin ℓ → ZMod m × ZMod m := fun i ↦ (f i, f ⟨ℓ - 1 - i.val, by omega⟩)
    have hg_inj : Function.Injective g := fun _ _ hij ↦ hinj (congrArg Prod.fst hij)
    have hg_sub : Finset.univ.image g ⊆ {p ∈ A ×ˢ A | p.1 + p.2 = n} := by
      intro p hp; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      rw [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hmem i, hmem ⟨ℓ - 1 - i.val, by omega⟩⟩, ?_⟩
      have hidx : (i.val : ZMod m) + ((ℓ - 1 - i.val : ℕ) : ZMod m) = ((ℓ - 1 : ℕ) : ZMod m) := by
        rw [← Nat.cast_add, show i.val + (ℓ - 1 - i.val) = ℓ - 1 by omega]
      dsimp [g, f, n]
      calc
        x + (i.val : ZMod m) * d + (x + ((ℓ - 1 - i.val : ℕ) : ZMod m) * d)
          = 2 * x + ((i.val : ZMod m) + ((ℓ - 1 - i.val : ℕ) : ZMod m)) * d := by ring
        _ = 2 * x + ((ℓ - 1 : ℕ) : ZMod m) * d := by rw [hidx]
    refine ⟨n, ?_⟩; rw [← Finset.card_add_eq]
    calc
      ℓ = #(Finset.univ : Finset (Fin ℓ)) := (Finset.card_fin ℓ).symm
      _ = #(Finset.univ.image g) := (Finset.card_image_of_injective _ hg_inj).symm
      _ ≤ #{p ∈ A ×ˢ A | p.1 + p.2 = n} := Finset.card_le_card hg_sub

/-- For every `A ∈ extremalBases m`, `maxProgressionLength A ≤ ZMod.ruzsaNumber m`. -/
theorem maxProgressionLength_le_ruzsaNumber {m : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hA : A ∈ extremalBases m) : maxProgressionLength A ≤ ZMod.ruzsaNumber m := by
  obtain ⟨n, hn⟩ := exists_le_addConvolution_of_hasDistinctProgression
    (hasDistinctProgression_maxProgressionLength A)
  exact hn.trans (mem_extremalBases_iff_addConvolution.mp hA n).2

/-- Maximum progression length `L_m = max_{A ∈ extremalBases m} L_A` across `extremalBases m`. -/
noncomputable def maxExtremalProgressionLength (m : ℕ) [NeZero m] : ℕ :=
  (extremalBases m).sup maxProgressionLength

/-- Definitional unfolding of `maxExtremalProgressionLength`. -/
theorem maxExtremalProgressionLength_def (m : ℕ) [NeZero m] :
    maxExtremalProgressionLength m = (extremalBases m).sup maxProgressionLength := rfl

/-- Equivalence of `maxExtremalProgressionLength m` with `sSup` over `(extremalBases m : Set _)`. -/
theorem maxExtremalProgressionLength_eq_sSup (m : ℕ) [NeZero m] : maxExtremalProgressionLength m =
    sSup (maxProgressionLength '' (extremalBases m : Set (Finset (ZMod m)))) := by
  rw [maxExtremalProgressionLength_def]
  have hbdd : BddAbove (maxProgressionLength '' (extremalBases m : Set (Finset (ZMod m)))) :=
    ((extremalBases m).finite_toSet.image maxProgressionLength).bddAbove
  obtain ⟨A₀, hA₀⟩ := extremalBases_nonempty m
  refine le_antisymm (Finset.sup_le fun A hA ↦ le_csSup hbdd ⟨A, hA, rfl⟩) ?_
  refine csSup_le ⟨maxProgressionLength A₀, A₀, hA₀, rfl⟩ ?_
  rintro _ ⟨A, hA, rfl⟩; exact Finset.le_sup (f := maxProgressionLength) hA

/-- Attainment of `maxExtremalProgressionLength m` by some `A ∈ extremalBases m`. -/
theorem exists_mem_extremalBases_maxProgressionLength_eq (m : ℕ) [NeZero m] :
    ∃ A ∈ extremalBases m, maxProgressionLength A = maxExtremalProgressionLength m := by
  rw [maxExtremalProgressionLength_def]
  obtain ⟨A, hA, heq⟩ :=
    Finset.exists_mem_eq_sup (extremalBases m) (extremalBases_nonempty m) maxProgressionLength
  exact ⟨A, hA, heq.symm⟩

/-- Strict positivity `0 < maxExtremalProgressionLength m` for every positive modulus `m`. -/
theorem maxExtremalProgressionLength_pos (m : ℕ) [NeZero m] : 0 < maxExtremalProgressionLength m :=
  let ⟨_, hA, h_eq⟩ := exists_mem_extremalBases_maxProgressionLength_eq m
  h_eq ▸ maxProgressionLength_pos_of_nonempty (nonempty_of_mem_extremalBases hA)

/-- Universal upper bound `L_m ≤ R_m` for every positive modulus `m`. -/
theorem maxExtremalProgressionLength_le_ruzsaNumber (m : ℕ) [NeZero m] :
    maxExtremalProgressionLength m ≤ ZMod.ruzsaNumber m :=
  Finset.sup_le fun _ hA ↦ maxProgressionLength_le_ruzsaNumber hA

/-- Under `RuzsaSixFromFortyConjecture`, every `m ≥ 40` has `maxExtremalProgressionLength m ≤ 6`. -/
theorem maxExtremalProgressionLength_le_six_of_conjecture
    (hconj : RuzsaSixFromFortyConjecture) {m : ℕ} [NeZero m] (hm : 40 ≤ m) :
    maxExtremalProgressionLength m ≤ 6 :=
  (maxExtremalProgressionLength_le_ruzsaNumber m).trans (hconj m hm).le

/-- Concrete benchmark witness at `m = 2`: `maxExtremalProgressionLength 2 = ZMod.ruzsaNumber 2`. -/
theorem maxExtremalProgressionLength_two_eq_ruzsaNumber :
    maxExtremalProgressionLength 2 = ZMod.ruzsaNumber 2 := by
  refine le_antisymm (maxExtremalProgressionLength_le_ruzsaNumber 2) ?_
  rw [ZMod.ruzsaNumber_two, maxExtremalProgressionLength_def]
  have huniv_mem : (Finset.univ : Finset (ZMod 2)) ∈ extremalBases 2 := by
    rw [mem_extremalBases_iff_addConvolution, ZMod.ruzsaNumber_two]; decide
  have hprog : HasDistinctProgression (Finset.univ : Finset (ZMod 2)) 2 := by
    refine ⟨0, 1, fun i j hij ↦ ?_, fun _ ↦ Finset.mem_univ _⟩
    simp only [zero_add, mul_one] at hij
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt i.2, ZMod.val_natCast_of_lt j.2] at hval; exact Fin.ext hval
  exact (le_maxProgressionLength hprog).trans
    (Finset.le_sup (f := maxProgressionLength) huniv_mem)

/-- Open problem asking whether `maxExtremalProgressionLength m = ZMod.ruzsaNumber m` holds for
infinitely many positive integers `m`. -/
def ProgressionAttainsRuzsaInfinitelyOftenProblem : Prop :=
  ∃ᶠ m : ℕ in Filter.atTop, ∃ (hm : NeZero m),
    @maxExtremalProgressionLength m hm = @ZMod.ruzsaNumber m hm

/-- Definitional unfolding of `ProgressionAttainsRuzsaInfinitelyOftenProblem`. -/
theorem progressionAttainsRuzsaInfinitelyOftenProblem_def :
    ProgressionAttainsRuzsaInfinitelyOftenProblem = (∃ᶠ m : ℕ in Filter.atTop, ∃ (hm : NeZero m),
      @maxExtremalProgressionLength m hm = @ZMod.ruzsaNumber m hm) := rfl

/-- Logical characterization of `ProgressionAttainsRuzsaInfinitelyOftenProblem`. -/
@[grind =] theorem progressionAttainsRuzsaInfinitelyOftenProblem_iff :
    ProgressionAttainsRuzsaInfinitelyOftenProblem ↔ ∃ᶠ m : ℕ in Filter.atTop, ∃ (hm : NeZero m),
      @maxExtremalProgressionLength m hm = @ZMod.ruzsaNumber m hm := Iff.rfl

/-- Unbounded-witness characterization of `ProgressionAttainsRuzsaInfinitelyOftenProblem`. -/
theorem progressionAttainsRuzsaInfinitelyOftenProblem_iff_forall_ge :
    ProgressionAttainsRuzsaInfinitelyOftenProblem ↔ ∀ M : ℕ, ∃ m ≥ M, ∃ (hm : NeZero m),
      @maxExtremalProgressionLength m hm = @ZMod.ruzsaNumber m hm := Filter.frequently_atTop

end Papers.arxiv_2606_11069
