module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassie Archer, Robert Laudone, "Pattern
   restricted parking functions with limited preferences", arXiv:2610.02489,
   https://arxiv.org/abs/2610.02489. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02489.DyckMotzkin
public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.LaurentSeries

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.AlgebraTower
import Mathlib.Tactic.LinearCombination

/-!
# Generating Series and Lagrange Inversion for Limited-Preference Parking Functions

Formalizes the generating-series, Lagrange-inversion, radical, and Motzkin-specialization results
of Section 3 (`\label{sec: limited-pref}`) of Archer and Laudone (`arXiv:2610.02489`):

- `dyckRunGF`, `dyckRunGF_eq` (Theorem `\ref{thm: 1-ell-avoidance}`): the multivariate generating
  series $A(x, y_2, \dots, y_\ell)$ for Dyck paths avoiding $U^{\ell+1}$ and its functional
  equation $A = 1 + x A + \sum_{i=2}^\ell y_i (x A)^i$.
- `egf_avoidingCount_patOnes_eq_map_dyckRunGF` (Theorem `\ref{thm:Pell}`): the exponential
  generating function $P_\ell(x) = A(x, 1/2!, \dots, 1/\ell!)$ of $p_n(1^{\ell+1})$.
- `X_mul_egf_avoidingCount_patOnes_eq_lagrangeSeries`, `avoidingCount_patOnes_eq_lagrange_sum`
  (Remark after Theorem `\ref{thm:Pell}`): explicit Lagrange inversion formula for
  $p_n(1^{\ell+1})$.
- `dyckDoubleGF`, `two_mul_C_X_mul_X_sq_mul_dyckDoubleGF_eq` and Corollary `\ref{thm: 111}`
  (`X_sq_mul_egf_avoidingCount_pat111_eq`, `egf_avoidingCount_pat111_laurent_eq`): closed radical
  formulas for $A(x, y)$ and $P_2(x)$.
- `map_eval_one_dyckDoubleGF`, `map_eval_one_dyckRunGF_eq_ogf_dyck`,
  `map_eval_one_dyckRunGF_eq_ogf_orderedTree` (Remark `\ref{rem: motzkin}`): Motzkin and
  bounded-degree ordered-tree specializations of $A$.

## Source correspondence

* `Pattern-restricted-parking-functions.tex`:
  Section 3, lines 150–208.
-/

public section

namespace Papers.arxiv_2610_02489

open Combinatorics DyckStep
open scoped PowerSeries LaurentSeries

/-! ### Multivariate generating series for `U^{l+1}`-avoiding Dyck paths -/

section DyckRunGF

private def runVars (l : ℕ) : Finset (Fin (l + 1)) :=
  Finset.univ.filter fun i : Fin (l + 1) ↦ 2 ≤ (i : ℕ)

private theorem mem_runVars {l : ℕ} {i : Fin (l + 1)} : i ∈ runVars l ↔ 2 ≤ (i : ℕ) := by
  simp [runVars]

/-- The multivariate generating series $A(x, y_2, \dots, y_\ell)$ enumerating Dyck paths with no
$U^{\ell+1}$ by semilength ($x$) and maximal $U^i$-run counts ($y_i$, `2 ≤ i ≤ l`). -/
noncomputable def dyckRunGF (R : Type*) [CommRing R] (l : ℕ) :
    (MvPolynomial (Fin (l + 1)) R)⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ k ∈ dyckRunTuples l n,
      (dyckRunCount l n k : R) •
        ∏ i ∈ Finset.univ.filter (fun i : Fin (l + 1) ↦ 2 ≤ (i : ℕ)),
          MvPolynomial.X i ^ k (i : ℕ)

theorem dyckRunGF_def (R : Type*) [CommRing R] (l : ℕ) :
    dyckRunGF R l = PowerSeries.mk fun n ↦
      ∑ k ∈ dyckRunTuples l n,
        (dyckRunCount l n k : R) •
          ∏ i ∈ Finset.univ.filter (fun i : Fin (l + 1) ↦ 2 ≤ (i : ℕ)),
            MvPolynomial.X i ^ k (i : ℕ) := by
  rfl

@[simp]
theorem coeff_dyckRunGF (R : Type*) [CommRing R] (l n : ℕ) :
    PowerSeries.coeff n (dyckRunGF R l) =
      ∑ k ∈ dyckRunTuples l n,
        (dyckRunCount l n k : R) •
          ∏ i ∈ Finset.univ.filter (fun i : Fin (l + 1) ↦ 2 ≤ (i : ℕ)),
            MvPolynomial.X i ^ k (i : ℕ) := by
  rw [dyckRunGF_def, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_dyckRunGF (R : Type*) [CommRing R] (l : ℕ) :
    PowerSeries.constantCoeff (dyckRunGF R l) = 1 := by
  classical
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_dyckRunGF]
  have hmem0 : (0 : ℕ → ℕ) ∈ dyckRunTuples l 0 := by
    rw [mem_dyckRunTuples]; simp
  have huniq : dyckRunTuples l 0 = {0} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem0, fun k hk ↦ ?_⟩
    rw [mem_dyckRunTuples] at hk
    ext i
    by_cases hi : i ∈ Finset.Icc 2 l
    · have hle : i * k i ≤ ∑ j ∈ Finset.Icc 2 l, j * k j :=
        Finset.single_le_sum (f := fun j ↦ j * k j) (fun _ _ ↦ Nat.zero_le _) hi
      have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
      have h0 : i * k i = 0 := by omega
      exact (mul_eq_zero.mp h0).resolve_left (by omega)
    · exact hk.1 i hi
  have hcnt : dyckRunCount l 0 0 = 1 := by
    rw [dyckRunCount_eq_card_filter, Finset.card_eq_one]
    refine ⟨⟨0, DyckWord.semilength_zero⟩,
      Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun p _ ↦ ?_⟩⟩
    · simp [DyckWord.toList_eq_nil.mpr rfl]
    · refine Subtype.ext (DyckWord.ext ?_)
      have hlen : p.1.toList.length = 0 := by
        rw [← DyckWord.two_mul_semilength_eq_length, p.2, mul_zero]
      exact List.length_eq_zero_iff.mp hlen
  rw [huniq, Finset.sum_singleton, hcnt, Nat.cast_one, one_smul]
  exact Finset.prod_eq_one fun i _ ↦ by simp

private def runCountTuple (l : ℕ) (p : DyckWord) (i : ℕ) : ℕ :=
  if i ∈ Finset.Icc 2 l then (uRuns p.toList).count i else 0

private theorem sum_range_mul_count (xs : List ℕ) (M : ℕ) (hM : ∀ r ∈ xs, r < M) :
    ∑ i ∈ Finset.range M, i * xs.count i = xs.sum := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    have ha : a ∈ Finset.range M := Finset.mem_range.mpr (hM a List.mem_cons_self)
    rw [List.sum_cons, ← ih fun r hr ↦ hM r (List.mem_cons_of_mem a hr)]
    have hcons : ∀ i ∈ Finset.range M,
        i * (a :: t).count i = (if i = a then a else 0) + i * t.count i := fun i _ ↦ by
      rw [List.count_cons]
      by_cases h : a = i
      · subst h; simp [mul_add, add_comm]
      · simp [beq_false_of_ne h, Ne.symm h]
    rw [Finset.sum_congr rfl hcons, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp [ha]

private theorem runCountTuple_mem_dyckRunTuples (l n : ℕ) (p : DyckWord)
    (hp : p.semilength = n) :
    runCountTuple l p ∈ dyckRunTuples l n := by
  rw [mem_dyckRunTuples]
  refine ⟨fun i hi ↦ by simp [runCountTuple, hi], ?_⟩
  have hsum : (uRuns p.toList).sum = n := by
    rw [sum_uRuns, p.count_U_eq_count_D, ← p.semilength_eq_count_D, hp]
  have hmem : ∀ r ∈ uRuns p.toList, r < n + 1 := fun r hr ↦
    Nat.lt_succ_of_le (hsum ▸ List.le_sum_of_mem hr)
  have h1 : ∑ i ∈ Finset.Icc 2 l, i * runCountTuple l p i =
      ∑ i ∈ Finset.Icc 2 l, i * (uRuns p.toList).count i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [runCountTuple, hi]
  have hsub : ∑ i ∈ Finset.Icc 2 l, i * (uRuns p.toList).count i =
      ∑ i ∈ Finset.Icc 2 l ∩ Finset.range (n + 1), i * (uRuns p.toList).count i := by
    refine (Finset.sum_subset Finset.inter_subset_left fun i hi hnot ↦ ?_).symm
    have hnotin : i ∉ uRuns p.toList := fun hm ↦
      hnot (Finset.mem_inter.mpr ⟨hi, Finset.mem_range.mpr (hmem i hm)⟩)
    simp [List.count_eq_zero.mpr hnotin]
  rw [h1, hsub]
  exact ((Finset.sum_le_sum_of_subset Finset.inter_subset_right).trans
    (sum_range_mul_count _ _ hmem).le).trans hsum.le

private theorem dyckRunCount_eq_card_fiber [DecidableEq (ℕ → ℕ)] (l n : ℕ) {k : ℕ → ℕ}
    (hk : ∀ i ∉ Finset.Icc 2 l, k i = 0) :
    dyckRunCount l n k =
      ((Finset.univ.filter fun p : { p : DyckWord // p.semilength = n } ↦
          ∀ r ∈ uRuns p.1.toList, r ≤ l).filter
        fun p : { p : DyckWord // p.semilength = n } ↦ runCountTuple l p.1 = k).card := by
  classical
  rw [dyckRunCount_eq_card_filter]
  refine congrArg Finset.card (Finset.ext fun p ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨hp1, hp2⟩ ↦ ⟨hp1, funext fun i ↦ ?_⟩,
    fun ⟨hp1, hp2⟩ ↦ ⟨hp1, fun i hi ↦ by simpa [runCountTuple, hi] using congrFun hp2 i⟩⟩
  by_cases hi : i ∈ Finset.Icc 2 l <;> simp [runCountTuple, hi, hp2, hk]

private theorem count_filter_pos_of_pos {l : List ℕ} {i : ℕ} (hi : 1 ≤ i) :
    (l.filter fun r ↦ decide (0 < r)).count i = l.count i := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases ha : 0 < a
    · simp only [List.filter_cons, ha, decide_true, ↓reduceIte, List.count_cons, ih]
    · simp only [List.filter_cons, ha, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.count_cons_of_ne (show a ≠ i by omega), ih]

private theorem count_flatten_map {α β : Type*} [DecidableEq β]
    (l : List α) (f : α → List β) (b : β) :
    (l.map f).flatten.count b = (l.map fun a ↦ (f a).count b).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.count_append, ih]

private noncomputable def boundedTrees (l n : ℕ) : Finset (OrderedTree Unit) := by
  classical
  exact (Finset.univ.filter fun p : { p : DyckWord // p.semilength = n } ↦
      ∀ r ∈ uRuns p.1.toList, r ≤ l).map
    ⟨fun p ↦ ((orderedTreeEquivDyckWord n).symm p).1, fun p₁ p₂ h ↦
      (orderedTreeEquivDyckWord n).symm.injective (Subtype.ext h)⟩

private theorem mem_boundedTrees {l n : ℕ} {t : OrderedTree Unit} :
    t ∈ boundedTrees l n ↔ t.nodeCount = n + 1 ∧ HasBoundedChildren l t := by
  classical
  simp only [boundedTrees, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, hpt⟩
    change ((orderedTreeEquivDyckWord n).symm p).1 = t at hpt
    subst hpt
    let tree := (orderedTreeEquivDyckWord n).symm p
    have hpeq : (orderedTreeEquivDyckWord n tree).1 = p.1 :=
      congrArg Subtype.val ((orderedTreeEquivDyckWord n).apply_symm_apply p)
    refine ⟨tree.2, ?_⟩
    change HasBoundedChildren l tree.1
    rw [hasBoundedChildren_iff_not_infix_replicate_U l n tree, hpeq]
    exact (forall_mem_uRuns_le_iff_not_infix_replicate p.1.toList l).mp hp
  · rintro ⟨ht, hb⟩
    let p := orderedTreeEquivDyckWord n ⟨t, ht⟩
    refine ⟨p, ?_, ?_⟩
    · rw [forall_mem_uRuns_le_iff_not_infix_replicate]
      exact (hasBoundedChildren_iff_not_infix_replicate_U l n ⟨t, ht⟩).mp hb
    · exact congrArg Subtype.val ((orderedTreeEquivDyckWord n).symm_apply_apply ⟨t, ht⟩)

private noncomputable def treeWeight (R : Type*) [CommRing R] (l : ℕ)
    (t : OrderedTree Unit) : MvPolynomial (Fin (l + 1)) R :=
  ∏ i ∈ runVars l, MvPolynomial.X i ^ (treeChildCounts t).count (i : ℕ)

private theorem coeff_dyckRunGF_eq_sum_boundedTrees (R : Type*) [CommRing R] (l n : ℕ) :
    PowerSeries.coeff n (dyckRunGF R l) =
      ∑ t ∈ boundedTrees l n, treeWeight R l t := by
  classical
  let D : Finset { p : DyckWord // p.semilength = n } :=
    Finset.univ.filter fun p ↦ ∀ r ∈ uRuns p.1.toList, r ≤ l
  have hD : PowerSeries.coeff n (dyckRunGF R l) =
      ∑ p ∈ D, ∏ i ∈ runVars l, MvPolynomial.X i ^ (uRuns p.1.toList).count (i : ℕ) := by
    rw [coeff_dyckRunGF, ← Finset.sum_fiberwise_of_maps_to (s := D) (t := dyckRunTuples l n)
      (g := fun p ↦ runCountTuple l p.1) fun p _ ↦ runCountTuple_mem_dyckRunTuples l n p.1 p.2]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hconst : ∀ p ∈ D.filter (fun p ↦ runCountTuple l p.1 = k),
        ∏ i ∈ runVars l, (MvPolynomial.X i : MvPolynomial (Fin (l + 1)) R) ^
            (uRuns p.1.toList).count (i : ℕ) =
          ∏ i ∈ runVars l, (MvPolynomial.X i : MvPolynomial (Fin (l + 1)) R) ^ k (i : ℕ) :=
      fun p hp ↦ by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hiIcc : (i : ℕ) ∈ Finset.Icc 2 l :=
        Finset.mem_Icc.mpr ⟨(mem_runVars.mp hi), Nat.le_of_lt_succ i.isLt⟩
      have hcnt : (uRuns p.1.toList).count (i : ℕ) = k (i : ℕ) := by
        simpa [runCountTuple, hiIcc] using congrFun (Finset.mem_filter.mp hp).2 (i : ℕ)
      rw [hcnt]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      ← dyckRunCount_eq_card_fiber l n (mem_dyckRunTuples.mp hk).1,
      ← Nat.cast_smul_eq_nsmul R]
    rfl
  rw [hD, boundedTrees, Finset.sum_map]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  let tree := (orderedTreeEquivDyckWord n).symm p
  have hpeq : (orderedTreeEquivDyckWord n tree).1 = p.1 :=
    congrArg Subtype.val ((orderedTreeEquivDyckWord n).apply_symm_apply p)
  change _ = treeWeight R l tree.1
  rw [treeWeight]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hur := uRuns_orderedTreeEquivDyckWord n tree
  rw [hpeq] at hur
  rw [hur, count_filter_pos_of_pos (le_trans (by omega) (mem_runVars.mp hi))]

private theorem treeWeight_node (R : Type*) [CommRing R] (l : ℕ)
    (cs : List (OrderedTree Unit)) (hcs : cs.length ≤ l) :
    treeWeight R l (.node () cs) =
      (if 2 ≤ cs.length then MvPolynomial.X ⟨cs.length, Nat.lt_succ_of_le hcs⟩ else 1) *
        (cs.map (treeWeight R l)).prod := by
  have hprod_head :
      (∏ i ∈ runVars l,
          (MvPolynomial.X i : MvPolynomial (Fin (l + 1)) R) ^
            (if cs.length = (i : ℕ) then 1 else 0)) =
        if 2 ≤ cs.length then MvPolynomial.X ⟨cs.length, Nat.lt_succ_of_le hcs⟩ else 1 := by
    by_cases h2 : 2 ≤ cs.length
    · simp only [h2, ↓reduceIte]
      let j : Fin (l + 1) := ⟨cs.length, Nat.lt_succ_of_le hcs⟩
      have hj : j ∈ runVars l := mem_runVars.mpr h2
      rw [Finset.prod_eq_single j]
      · simp [j]
      · intro i _ hij
        have hne : cs.length ≠ (i : ℕ) := fun h ↦ hij (Fin.ext h.symm)
        simp [hne]
      · intro hnot; exact absurd hj hnot
    · simp only [h2, ↓reduceIte]
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hi2 : 2 ≤ (i : ℕ) := mem_runVars.mp hi
      have hne : cs.length ≠ (i : ℕ) := by omega
      simp [hne]
  have hprod_tail : ∀ ds : List (OrderedTree Unit),
      ∏ i ∈ runVars l,
          (MvPolynomial.X i : MvPolynomial (Fin (l + 1)) R) ^
            (ds.map fun c ↦ (treeChildCounts c).count (i : ℕ)).sum =
        (ds.map (treeWeight R l)).prod := by
    intro ds
    induction ds with
    | nil => simp
    | cons c ds ih =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add, Finset.prod_mul_distrib,
        ih, treeWeight]
  rw [treeWeight, treeChildCounts_node]
  have hcount : ∀ i ∈ runVars l,
      (cs.length :: (cs.map treeChildCounts).flatten).count (i : ℕ) =
        (if cs.length = (i : ℕ) then 1 else 0) +
          (cs.map fun c ↦ (treeChildCounts c).count (i : ℕ)).sum := fun i _ ↦ by
    rw [List.count_cons, count_flatten_map]
    by_cases h : cs.length = (i : ℕ)
    · simp [h, add_comm]
    · simp [h]
  calc
    ∏ i ∈ runVars l,
        (MvPolynomial.X i : MvPolynomial (Fin (l + 1)) R) ^
          (cs.length :: (cs.map treeChildCounts).flatten).count (i : ℕ)
      = ∏ i ∈ runVars l,
          (MvPolynomial.X i : MvPolynomial (Fin (l + 1)) R) ^
            ((if cs.length = (i : ℕ) then 1 else 0) +
              (cs.map fun c ↦ (treeChildCounts c).count (i : ℕ)).sum) :=
        Finset.prod_congr rfl fun i hi ↦ by rw [hcount i hi]
    _ = (∏ i ∈ runVars l,
            (MvPolynomial.X i : MvPolynomial (Fin (l + 1)) R) ^
              (if cs.length = (i : ℕ) then 1 else 0)) *
          (∏ i ∈ runVars l,
            (MvPolynomial.X i : MvPolynomial (Fin (l + 1)) R) ^
              (cs.map fun c ↦ (treeChildCounts c).count (i : ℕ)).sum) := by
        simp only [pow_add, Finset.prod_mul_distrib]
    _ = _ := by rw [hprod_head, hprod_tail]

private noncomputable def boundedForests (l : ℕ) : ℕ → ℕ → Finset (List (OrderedTree Unit))
  | 0, d => by classical exact if d = 0 then {[]} else ∅
  | i + 1, d => by
    classical
    exact (Finset.HasAntidiagonal.antidiagonal d).biUnion fun ij ↦
      (boundedTrees l ij.1 ×ˢ boundedForests l i ij.2).image fun p ↦ p.1 :: p.2

private theorem mem_boundedForests {l i d : ℕ} {cs : List (OrderedTree Unit)} :
    cs ∈ boundedForests l i d ↔
      cs.length = i ∧ (∀ c ∈ cs, HasBoundedChildren l c) ∧
        (cs.map OrderedTree.nodeCount).sum = d + i := by
  classical
  induction i generalizing d cs with
  | zero =>
    dsimp only [boundedForests]
    split_ifs with hd
    · subst hd
      simp only [Finset.mem_singleton, List.length_eq_zero_iff]
      refine ⟨fun h ↦ by subst h; simp, fun ⟨h, _⟩ ↦ h⟩
    · simp only [Finset.notMem_empty, List.length_eq_zero_iff, false_iff, not_and]
      intro h _ hsum; subst h; simp at hsum; exact hd hsum.symm
  | succ i ih =>
    dsimp only [boundedForests]
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨d₁, d₂⟩, hd, hmem⟩
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hd
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨⟨c, cs'⟩, hprod, rfl⟩
      rw [Finset.mem_product, mem_boundedTrees, ih] at hprod
      rcases hprod with ⟨⟨hc_cnt, hc_bnd⟩, ⟨hcs_len, hcs_bnd, hcs_sum⟩⟩
      refine ⟨by simp [hcs_len], fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact hc_bnd
        · exact hcs_bnd x hx'
      · simp only [List.map_cons, List.sum_cons, hc_cnt, hcs_sum]; omega
    · rintro ⟨hlen, hbnd, hsum⟩
      rcases cs with _ | ⟨c, cs'⟩
      · simp at hlen
      · have hlen' : cs'.length = i := by simp at hlen; omega
        have hc1 : 1 ≤ c.nodeCount := OrderedTree.one_le_nodeCount c
        have hcs1 : i ≤ (cs'.map OrderedTree.nodeCount).sum := by
          have : ∀ ds : List (OrderedTree Unit),
              ds.length ≤ (ds.map OrderedTree.nodeCount).sum := fun ds ↦ by
            induction ds with
            | nil => simp
            | cons x xs ixs =>
              simp only [List.length_cons, List.map_cons, List.sum_cons]
              have hx := OrderedTree.one_le_nodeCount x
              omega
          simpa [hlen'] using this cs'
        simp only [List.map_cons, List.sum_cons] at hsum
        let d₁ : ℕ := c.nodeCount - 1
        let d₂ : ℕ := (cs'.map OrderedTree.nodeCount).sum - i
        refine ⟨(d₁, d₂), Finset.HasAntidiagonal.mem_antidiagonal.mpr (by
          dsimp [d₁, d₂]; omega), ?_⟩
        rw [Finset.mem_image]
        refine ⟨(c, cs'),
          Finset.mem_product.mpr ⟨mem_boundedTrees.mpr ⟨?_, ?_⟩, ih.mpr ?_⟩, rfl⟩
        · dsimp [d₁]; omega
        · exact hbnd c List.mem_cons_self
        · exact ⟨hlen', fun x hx ↦ hbnd x (List.mem_cons_of_mem c hx), by dsimp [d₂]; omega⟩

private theorem sum_boundedForests_eq_coeff_pow (R : Type*) [CommRing R] (l i d : ℕ) :
    ∑ cs ∈ boundedForests l i d, (cs.map (treeWeight R l)).prod =
      PowerSeries.coeff d ((dyckRunGF R l) ^ i) := by
  classical
  induction i generalizing d with
  | zero =>
    dsimp only [boundedForests]
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs <;> simp
  | succ i ih =>
    dsimp only [boundedForests]
    rw [pow_succ', PowerSeries.coeff_mul]
    have hdisj :
        Set.PairwiseDisjoint (Finset.HasAntidiagonal.antidiagonal d : Set (ℕ × ℕ)) fun ij ↦
          (boundedTrees l ij.1 ×ˢ boundedForests l i ij.2).image fun p ↦ p.1 :: p.2 := by
      intro ij₁ _ ij₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro cs h1 h2
      rw [Finset.mem_image] at h1 h2
      rcases h1 with ⟨⟨c₁, cs₁⟩, hp1, rfl⟩
      rcases h2 with ⟨⟨c₂, cs₂⟩, hp2, hcs⟩
      cases hcs
      rw [Finset.mem_product, mem_boundedTrees, mem_boundedForests] at hp1 hp2
      have hfst : ij₁.1 = ij₂.1 := by omega
      have hsnd : ij₁.2 = ij₂.2 := by omega
      exact hne (Prod.ext hfst hsnd)
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    have hinj : Set.InjOn (fun p : OrderedTree Unit × List (OrderedTree Unit) ↦ p.1 :: p.2)
        ↑(boundedTrees l ij.1 ×ˢ boundedForests l i ij.2) := by
      rintro ⟨c₁, cs₁⟩ _ ⟨c₂, cs₂⟩ _ h
      cases h; rfl
    rw [Finset.sum_image hinj, Finset.sum_product]
    dsimp only
    simp only [List.map_cons, List.prod_cons]
    have hfact : ∑ x ∈ boundedTrees l ij.1, ∑ y ∈ boundedForests l i ij.2,
          treeWeight R l x * (y.map (treeWeight R l)).prod =
        (∑ x ∈ boundedTrees l ij.1, treeWeight R l x) *
          (∑ y ∈ boundedForests l i ij.2, (y.map (treeWeight R l)).prod) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hfact, coeff_dyckRunGF_eq_sum_boundedTrees, ih]

/-- **Theorem `\ref{thm: 1-ell-avoidance}`**: For $\ell \ge 2$, the multivariate Dyck-run
generating series $A(x, y_2, \dots, y_\ell)$ satisfies
$A = 1 + x A + \sum_{i=2}^\ell y_i (x A)^i$. -/
theorem dyckRunGF_eq (R : Type*) [CommRing R] {l : ℕ} (hl : 2 ≤ l) :
    dyckRunGF R l =
      1 + PowerSeries.X * dyckRunGF R l +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (l + 1) ↦ 2 ≤ (i : ℕ)),
          PowerSeries.C (MvPolynomial.X i) * (PowerSeries.X * dyckRunGF R l) ^ (i : ℕ) := by
  classical
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | m
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_dyckRunGF]
    simp only [map_add, map_one, map_mul, PowerSeries.constantCoeff_X, zero_mul, add_zero,
      map_sum, map_pow, PowerSeries.constantCoeff_C]
    have hsum0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (l + 1) ↦ 2 ≤ (i : ℕ)),
        MvPolynomial.X i * (0 : MvPolynomial (Fin (l + 1)) R) ^ (i : ℕ) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi2 : (i : ℕ) ≠ 0 := by
        have h2 := (Finset.mem_filter.mp hi).2
        omega
      simp [zero_pow hi2]
    rw [hsum0, add_zero]
  · rw [coeff_dyckRunGF_eq_sum_boundedTrees]
    let branch : ℕ → Finset (OrderedTree Unit) := fun i ↦
      if i ≤ m + 1 then (boundedForests l i (m + 1 - i)).image (OrderedTree.node ()) else ∅
    have hsplit : boundedTrees l (m + 1) = (Finset.Icc 1 l).biUnion branch := by
      ext t
      rw [mem_boundedTrees, Finset.mem_biUnion]
      constructor
      · rintro ⟨ht, hb⟩
        rcases t with ⟨u, cs⟩
        cases u
        rw [OrderedTree.nodeCount_node] at ht
        rw [hasBoundedChildren_node_iff] at hb
        have hlen_pos : 1 ≤ cs.length := by
          cases cs with
          | nil => simp at ht
          | cons _ _ => simp
        have hcs1 : cs.length ≤ (cs.map OrderedTree.nodeCount).sum := by
          clear ht hb hlen_pos
          induction cs with
          | nil => simp
          | cons c cs' ih =>
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            have hc := OrderedTree.one_le_nodeCount c
            omega
        have hlen_le : cs.length ≤ m + 1 := by omega
        refine ⟨cs.length, Finset.mem_Icc.mpr ⟨hlen_pos, hb.1⟩, ?_⟩
        simp only [branch, hlen_le, ↓reduceIte, Finset.mem_image]
        exact ⟨cs, mem_boundedForests.mpr ⟨rfl, hb.2, by omega⟩, rfl⟩
      · rintro ⟨i, hi, ht⟩
        rw [Finset.mem_Icc] at hi
        by_cases hin : i ≤ m + 1
        · simp only [branch, hin, ↓reduceIte, Finset.mem_image] at ht
          rcases ht with ⟨cs, hcs, rfl⟩
          rw [mem_boundedForests] at hcs
          rw [OrderedTree.nodeCount_node, hasBoundedChildren_node_iff]
          exact ⟨by omega, ⟨by omega, hcs.2.1⟩⟩
        · simp [branch, hin] at ht
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 l : Set ℕ) branch := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro t ht1 ht2
      by_cases hi : i ≤ m + 1
      · by_cases hj : j ≤ m + 1
        · simp only [branch, hi, hj, ↓reduceIte, Finset.mem_image] at ht1 ht2
          rcases ht1 with ⟨cs₁, hcs₁, rfl⟩
          rcases ht2 with ⟨cs₂, hcs₂, heq⟩
          cases heq
          rw [mem_boundedForests] at hcs₁ hcs₂
          exact hij (hcs₁.1.symm.trans hcs₂.1)
        · simp [branch, hj] at ht2
      · simp [branch, hi] at ht1
    rw [hsplit, Finset.sum_biUnion hdisj]
    let term : ℕ → PowerSeries (MvPolynomial (Fin (l + 1)) R) := fun i ↦
      if hi : 2 ≤ i ∧ i ≤ l then
        PowerSeries.C (MvPolynomial.X ⟨i, Nat.lt_succ_of_le hi.2⟩) *
          (PowerSeries.X * dyckRunGF R l) ^ i
      else (PowerSeries.X * dyckRunGF R l) ^ i
    have hsum_eq : ∑ i ∈ Finset.Icc 1 l, ∑ t ∈ branch i, treeWeight R l t =
        ∑ i ∈ Finset.Icc 1 l, PowerSeries.coeff (m + 1) (term i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiIcc := Finset.mem_Icc.mp hi
      have hpow : (PowerSeries.X * dyckRunGF R l) ^ i =
          PowerSeries.X ^ i * (dyckRunGF R l) ^ i := by ring
      by_cases hin : i ≤ m + 1
      · simp only [branch, hin, ↓reduceIte]
        have hinj : Set.InjOn (OrderedTree.node ()) (boundedForests l i (m + 1 - i) : Set _) :=
          fun cs₁ _ cs₂ _ h ↦ by cases h; rfl
        rw [Finset.sum_image hinj]
        have hconst : ∀ cs ∈ boundedForests l i (m + 1 - i),
            treeWeight R l (.node () cs) =
              (if 2 ≤ i then
                  MvPolynomial.X ⟨i, Nat.lt_succ_of_le hiIcc.2⟩
                else 1) * (cs.map (treeWeight R l)).prod := fun cs hcs ↦ by
          have hlen : cs.length = i := (mem_boundedForests.mp hcs).1
          rw [treeWeight_node R l cs (by omega)]
          congr 1; simp [hlen]
        rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, sum_boundedForests_eq_coeff_pow]
        by_cases h2 : 2 ≤ i
        · simp only [h2, ↓reduceIte]
          dsimp only [term]
          split_ifs with h2l
          · rw [hpow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
              ite_eq_left_iff.mpr (fun hn ↦ absurd hin hn)]
          · exact absurd ⟨h2, hiIcc.2⟩ h2l
        · simp only [h2, ↓reduceIte, one_mul]
          dsimp only [term]
          split_ifs with h2l
          · exact absurd h2l.1 h2
          · rw [hpow, PowerSeries.coeff_X_pow_mul',
              ite_eq_left_iff.mpr (fun hn ↦ absurd hin hn)]
      · simp only [branch, hin, ↓reduceIte, Finset.sum_empty]
        dsimp only [term]
        split_ifs
        · rw [hpow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
            ite_eq_right_iff.mpr (fun hn ↦ absurd hn hin), mul_zero]
        · rw [hpow, PowerSeries.coeff_X_pow_mul',
            ite_eq_right_iff.mpr (fun hn ↦ absurd hn hin)]
    rw [hsum_eq]
    have hIcc : Finset.Icc 1 l = insert 1 (Finset.Icc 2 l) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1_not : 1 ∉ Finset.Icc 2 l := by simp
    rw [hIcc, Finset.sum_insert h1_not]
    have h1_term : PowerSeries.coeff (m + 1) (term 1) =
        PowerSeries.coeff (m + 1) (PowerSeries.X * dyckRunGF R l) := by
      simp [term]
    have htail_eq : ∑ i ∈ Finset.Icc 2 l, PowerSeries.coeff (m + 1) (term i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (l + 1) ↦ 2 ≤ (i : ℕ)),
          PowerSeries.coeff (m + 1)
            (PowerSeries.C (MvPolynomial.X i) * (PowerSeries.X * dyckRunGF R l) ^ (i : ℕ)) := by
      refine Finset.sum_bij (fun i hi ↦ ⟨i, Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2⟩)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Icc.mp hi).1⟩)
        (fun _ _ _ _ h ↦ congrArg Fin.val h)
        (fun j hj ↦ ⟨j.1, Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hj).2,
          Nat.le_of_lt_succ j.isLt⟩, Fin.eta j _⟩)
        (fun i hi ↦ by
          have hiIcc := Finset.mem_Icc.mp hi
          simp [term, hiIcc.1, hiIcc.2])
    rw [h1_term, htail_eq, map_add, map_add, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), zero_add, map_sum]

end DyckRunGF

/-! ### Exponential generating function `P_l` and Lagrange inversion -/

section PellAndLagrange

/-- **Theorem `\ref{thm:Pell}`**: For all `l : ℕ`, the exponential generating function of
$p_n(1^{\ell+1})$ is obtained from `dyckRunGF ℚ l` by setting $y_i = 1 / i!$. -/
theorem egf_avoidingCount_patOnes_eq_map_dyckRunGF (l : ℕ) :
    PowerSeries.egf (fun n ↦ (avoidingCount n {patOnes l} : ℚ)) =
      (dyckRunGF ℚ l).map
        (MvPolynomial.eval fun i : Fin (l + 1) ↦ (1 : ℚ) / ((i : ℕ).factorial : ℚ)) := by
  ext n
  rw [PowerSeries.coeff_egf, PowerSeries.coeff_map, coeff_dyckRunGF, MvPolynomial.eval_sum]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, one_div_mul_eq_div]
  rw [avoidingCount_patOnes_div_factorial_eq_sum (R := ℚ) l n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MvPolynomial.smul_eval, MvPolynomial.eval_prod]
  have hprod : ∏ i ∈ Finset.univ.filter (fun i : Fin (l + 1) ↦ 2 ≤ (i : ℕ)),
        MvPolynomial.eval (fun i : Fin (l + 1) ↦ (1 : ℚ) / ((i : ℕ).factorial : ℚ))
          (MvPolynomial.X i ^ k (i : ℕ)) =
      1 / ∏ i ∈ Finset.Icc 2 l, ((i.factorial : ℚ) ^ k i) := by
    have hsub : ∏ i ∈ Finset.univ.filter (fun i : Fin (l + 1) ↦ 2 ≤ (i : ℕ)),
          ((1 : ℚ) / ((i : ℕ).factorial : ℚ)) ^ k (i : ℕ) =
        ∏ i ∈ Finset.Icc 2 l, ((1 : ℚ) / (i.factorial : ℚ)) ^ k i := by
      refine Finset.prod_bij (fun i _ ↦ (i : ℕ))
        (fun i hi ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hi).2, Nat.le_of_lt_succ i.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Icc.mp hj).1⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    simp only [MvPolynomial.eval_pow, MvPolynomial.eval_X]
    rw [hsub]
    simp only [one_div, inv_pow, Finset.prod_inv_distrib]
  rw [hprod, mul_one_div]

/-- Functional equation satisfied by $P_\ell(x)$ for $\ell \ge 2$. -/
theorem egf_avoidingCount_patOnes_eq {l : ℕ} (hl : 2 ≤ l) :
    let P := PowerSeries.egf (fun n ↦ (avoidingCount n {patOnes l} : ℚ))
    P = 1 + PowerSeries.X * P +
      ∑ i ∈ Finset.Icc 2 l,
        PowerSeries.C ((1 : ℚ) / (i.factorial : ℚ)) * (PowerSeries.X * P) ^ i := by
  intro P
  let φ := MvPolynomial.eval (fun i : Fin (l + 1) ↦ (1 : ℚ) / ((i : ℕ).factorial : ℚ))
  have hP : P = (dyckRunGF ℚ l).map φ := egf_avoidingCount_patOnes_eq_map_dyckRunGF l
  have h := congrArg (PowerSeries.map φ) (dyckRunGF_eq ℚ hl)
  simp only [map_add, map_one, map_mul, PowerSeries.map_X, map_sum, map_pow,
    PowerSeries.map_C] at h
  rw [← hP] at h
  refine h.trans (congrArg (1 + PowerSeries.X * P + ·) ?_)
  refine Finset.sum_bij (M := ℚ⟦X⟧) (fun (i : Fin (l + 1)) _ ↦ (i : ℕ))
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hi).2, Nat.le_of_lt_succ i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Icc.mp hj).1⟩, rfl⟩)
    (fun i _ ↦ ?_)
  simp [φ, MvPolynomial.eval_X]

private noncomputable def truncExpSeries (l : ℕ) : ℚ⟦X⟧ :=
  ∑ j : Fin (l + 1),
    PowerSeries.C ((1 : ℚ) / ((j : ℕ).factorial : ℚ)) * PowerSeries.X ^ (j : ℕ)

private theorem isUnit_constantCoeff_truncExpSeries (l : ℕ) :
    IsUnit (PowerSeries.constantCoeff (truncExpSeries l)) := by
  rw [truncExpSeries]
  simp only [map_sum, map_mul, PowerSeries.constantCoeff_C, map_pow, PowerSeries.constantCoeff_X]
  have h0 : ∑ j : Fin (l + 1),
      ((1 : ℚ) / ((j : ℕ).factorial : ℚ)) * (0 : ℚ) ^ (j : ℕ) = 1 := by
    rw [Finset.sum_eq_single (0 : Fin (l + 1))]
    · simp
    · intro j _ hj; have hne : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h); simp [zero_pow hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h0]
  exact isUnit_one

private theorem sum_fin_split {M : Type*} [AddCommMonoid M] {l : ℕ} (hl : 2 ≤ l)
    (f : Fin (l + 1) → M) :
    ∑ j : Fin (l + 1), f j =
      f 0 + f ⟨1, by omega⟩ +
        ∑ i ∈ Finset.Icc 2 l,
          if hi : i ≤ l then f ⟨i, Nat.lt_succ_of_le hi⟩ else 0 := by
  have huniv : (Finset.univ : Finset (Fin (l + 1))) =
      insert 0 (insert ⟨1, by omega⟩
        (Finset.univ.filter fun j : Fin (l + 1) ↦ 2 ≤ (j : ℕ))) := by
    ext j
    rcases j with ⟨j, _⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
      Fin.ext_iff, Fin.val_zero]
    omega
  have h0_not : (0 : Fin (l + 1)) ∉
      insert ⟨1, by omega⟩ (Finset.univ.filter fun j : Fin (l + 1) ↦ 2 ≤ (j : ℕ)) := by
    simp [Fin.ext_iff]
  have h1_not : (⟨1, by omega⟩ : Fin (l + 1)) ∉
      Finset.univ.filter fun j : Fin (l + 1) ↦ 2 ≤ (j : ℕ) := by
    simp
  rw [huniv, Finset.sum_insert h0_not, Finset.sum_insert h1_not, ← add_assoc]
  congr 1
  refine Finset.sum_bij (fun (j : Fin (l + 1)) _ ↦ (j : ℕ))
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hj).2, Nat.le_of_lt_succ j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun i hi ↦ ⟨⟨i, Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Icc.mp hi).1⟩, rfl⟩)
    (fun j _ ↦ ?_)
  have hjle : (j : ℕ) ≤ l := Nat.le_of_lt_succ j.isLt
  simp [hjle]

private theorem prod_fin_split {M : Type*} [CommMonoid M] {l : ℕ} (hl : 2 ≤ l)
    (f : Fin (l + 1) → M) :
    ∏ j : Fin (l + 1), f j =
      f 0 * f ⟨1, by omega⟩ *
        ∏ i ∈ Finset.Icc 2 l,
          if hi : i ≤ l then f ⟨i, Nat.lt_succ_of_le hi⟩ else 1 := by
  have huniv : (Finset.univ : Finset (Fin (l + 1))) =
      insert 0 (insert ⟨1, by omega⟩
        (Finset.univ.filter fun j : Fin (l + 1) ↦ 2 ≤ (j : ℕ))) := by
    ext j
    rcases j with ⟨j, _⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
      Fin.ext_iff, Fin.val_zero]
    omega
  have h0_not : (0 : Fin (l + 1)) ∉
      insert ⟨1, by omega⟩ (Finset.univ.filter fun j : Fin (l + 1) ↦ 2 ≤ (j : ℕ)) := by
    simp [Fin.ext_iff]
  have h1_not : (⟨1, by omega⟩ : Fin (l + 1)) ∉
      Finset.univ.filter fun j : Fin (l + 1) ↦ 2 ≤ (j : ℕ) := by
    simp
  rw [huniv, Finset.prod_insert h0_not, Finset.prod_insert h1_not, ← mul_assoc]
  congr 1
  refine Finset.prod_bij (fun (j : Fin (l + 1)) _ ↦ (j : ℕ))
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hj).2, Nat.le_of_lt_succ j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun i hi ↦ ⟨⟨i, Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Icc.mp hi).1⟩, rfl⟩)
    (fun j _ ↦ ?_)
  have hjle : (j : ℕ) ≤ l := Nat.le_of_lt_succ j.isLt
  simp [hjle]

/-- Lagrange inversion characterization: $X P_\ell(X)$ is `PowerSeries.lagrangeSeries` of the
truncated exponential polynomial $\sum_{j=0}^\ell X^j / j!$. -/
theorem X_mul_egf_avoidingCount_patOnes_eq_lagrangeSeries {l : ℕ} (hl : 2 ≤ l) :
    PowerSeries.X * PowerSeries.egf (fun n ↦ (avoidingCount n {patOnes l} : ℚ)) =
      PowerSeries.lagrangeSeries
        (∑ j : Fin (l + 1),
          PowerSeries.C ((1 : ℚ) / ((j : ℕ).factorial : ℚ)) * PowerSeries.X ^ (j : ℕ))
        (by
          simp only [map_sum, map_mul, PowerSeries.constantCoeff_C, map_pow,
            PowerSeries.constantCoeff_X]
          have h0 : ∑ j : Fin (l + 1),
              ((1 : ℚ) / ((j : ℕ).factorial : ℚ)) * (0 : ℚ) ^ (j : ℕ) = 1 := by
            rw [Finset.sum_eq_single (0 : Fin (l + 1))]
            · simp
            · intro j _ hj
              have hne : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
              simp [zero_pow hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h0]
          exact isUnit_one) := by
  let P := PowerSeries.egf (fun n ↦ (avoidingCount n {patOnes l} : ℚ))
  let T : ℚ⟦X⟧ := PowerSeries.X * P
  have hT0 : PowerSeries.constantCoeff T = 0 := by simp [T]
  have hTs : PowerSeries.HasSubst T := PowerSeries.HasSubst.of_constantCoeff_zero' hT0
  have hΦ_subst : (truncExpSeries l).subst T = 1 + T +
      ∑ i ∈ Finset.Icc 2 l, PowerSeries.C ((1 : ℚ) / (i.factorial : ℚ)) * T ^ i := by
    have hsum : (truncExpSeries l).subst T =
        ∑ j : Fin (l + 1),
          PowerSeries.C ((1 : ℚ) / ((j : ℕ).factorial : ℚ)) * T ^ (j : ℕ) := by
      rw [truncExpSeries, ← PowerSeries.coe_substAlgHom hTs, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, map_pow, PowerSeries.coe_substAlgHom, PowerSeries.subst_C,
        PowerSeries.subst_X hTs]
      rfl
    rw [hsum, sum_fin_split hl]
    have h0_val : PowerSeries.C ((1 : ℚ) / (((0 : Fin (l + 1)) : ℕ).factorial : ℚ)) *
        T ^ ((0 : Fin (l + 1)) : ℕ) = 1 := by
      simp
    have h1_val : PowerSeries.C ((1 : ℚ) / (((⟨1, by omega⟩ : Fin (l + 1)) : ℕ).factorial : ℚ)) *
        T ^ (((⟨1, by omega⟩ : Fin (l + 1)) : ℕ)) = T := by
      simp
    rw [h0_val, h1_val]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiIcc := Finset.mem_Icc.mp hi
    simp [hiIcc.2]
  change T = PowerSeries.lagrangeSeries (truncExpSeries l) _
  refine (PowerSeries.eq_lagrangeSeries_iff (truncExpSeries l) _).mpr ⟨hT0, ?_⟩
  rw [hΦ_subst]
  exact congrArg (PowerSeries.X * ·) (egf_avoidingCount_patOnes_eq hl)

/-- **Remark after Theorem `\ref{thm:Pell}`**: Lagrange inversion yields the closed-form
multinomial sum for $p_n(1^{\ell+1})$ over
$\mathcal{J}_n = \{(k_2,\dots,k_\ell) : \sum j k_j \le n\}$. -/
theorem avoidingCount_patOnes_eq_lagrange_sum (l n : ℕ) (hl : 2 ≤ l) :
    (avoidingCount n {patOnes l} : ℚ) =
      ((n.factorial : ℚ) ^ 2) *
        ∑ k ∈ dyckRunTuples l n,
          1 /
            (((1 + ∑ j ∈ Finset.Icc 2 l, (j - 1) * k j).factorial : ℚ) *
              ((n - ∑ j ∈ Finset.Icc 2 l, j * k j).factorial : ℚ) *
              ∏ j ∈ Finset.Icc 2 l, ((k j).factorial : ℚ) * ((j.factorial : ℚ) ^ (k j))) := by
  classical
  let P := PowerSeries.egf (fun m ↦ (avoidingCount m {patOnes l} : ℚ))
  have hT := X_mul_egf_avoidingCount_patOnes_eq_lagrangeSeries hl
  have hlag := PowerSeries.coeff_succ_lagrangeSeries (truncExpSeries l)
    (isUnit_constantCoeff_truncExpSeries l) n
  change PowerSeries.X * P =
    PowerSeries.lagrangeSeries (truncExpSeries l) (isUnit_constantCoeff_truncExpSeries l) at hT
  rw [← hT, PowerSeries.coeff_succ_X_mul n P] at hlag
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hlag
  have hP_coeff : PowerSeries.coeff n P =
      (avoidingCount n {patOnes l} : ℚ) / (n.factorial : ℚ) := by
    simp only [PowerSeries.coeff_egf, Algebra.algebraMap_self, RingHom.id_apply,
      one_div_mul_eq_div, P]
  have hpow : (truncExpSeries l) ^ (n + 1) =
      ∑ m ∈ Finset.univ.piAntidiag (n + 1),
        PowerSeries.C ((Nat.multinomial Finset.univ m : ℚ) *
          ∏ j : Fin (l + 1), ((1 : ℚ) / ((j : ℕ).factorial : ℚ)) ^ (m j)) *
          PowerSeries.X ^ (∑ j : Fin (l + 1), (j : ℕ) * m j) := by
    rw [truncExpSeries, Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hmul_pow : ∏ j : Fin (l + 1),
          (PowerSeries.C ((1 : ℚ) / ((j : ℕ).factorial : ℚ)) * PowerSeries.X ^ (j : ℕ)) ^ (m j) =
        PowerSeries.C (∏ j : Fin (l + 1), ((1 : ℚ) / ((j : ℕ).factorial : ℚ)) ^ (m j)) *
          PowerSeries.X ^ (∑ j : Fin (l + 1), (j : ℕ) * m j) := by
      simp only [mul_pow, ← map_pow PowerSeries.C, ← pow_mul, Finset.prod_mul_distrib, map_prod,
        Finset.prod_pow_eq_pow_sum]
    rw [hmul_pow, ← mul_assoc, ← map_natCast PowerSeries.C, ← map_mul]
  have hcoeff_pow : PowerSeries.coeff n ((truncExpSeries l) ^ (n + 1)) =
      ∑ m ∈ (Finset.univ.piAntidiag (n + 1)).filter
          (fun m ↦ ∑ j : Fin (l + 1), (j : ℕ) * m j = n),
        (Nat.multinomial Finset.univ m : ℚ) *
          ∏ j : Fin (l + 1), ((1 : ℚ) / ((j : ℕ).factorial : ℚ)) ^ (m j) := by
    rw [hpow, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [PowerSeries.coeff_C_mul_X_pow]
    by_cases h : ∑ j : Fin (l + 1), (j : ℕ) * m j = n
    · simp [h]
    · simp [h, Ne.symm h]
  let toM : (ℕ → ℕ) → Fin (l + 1) → ℕ := fun k j ↦
    if (j : ℕ) = 0 then 1 + ∑ i ∈ Finset.Icc 2 l, (i - 1) * k i
    else if (j : ℕ) = 1 then n - ∑ i ∈ Finset.Icc 2 l, i * k i
    else k (j : ℕ)
  let ofM : (Fin (l + 1) → ℕ) → ℕ → ℕ := fun m i ↦
    if h : i ∈ Finset.Icc 2 l then m ⟨i, Nat.lt_succ_of_le (Finset.mem_Icc.mp h).2⟩ else 0
  have h12 : ∀ (k : ℕ → ℕ),
      ∑ i ∈ Finset.Icc 2 l, (i - 1) * k i + ∑ i ∈ Finset.Icc 2 l, k i =
        ∑ i ∈ Finset.Icc 2 l, i * k i := fun k ↦ by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := (Finset.mem_Icc.mp hi).1
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
  have hbij : PowerSeries.coeff n ((truncExpSeries l) ^ (n + 1)) =
      ∑ k ∈ dyckRunTuples l n,
        (Nat.multinomial Finset.univ (toM k) : ℚ) *
          ∏ j : Fin (l + 1), ((1 : ℚ) / ((j : ℕ).factorial : ℚ)) ^ (toM k j) := by
    rw [hcoeff_pow]
    symm
    refine Finset.sum_bij (fun k _ ↦ toM k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
      (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
    · rw [mem_dyckRunTuples] at hk
      rw [Finset.mem_filter, Finset.mem_piAntidiag]
      have hsum_le : ∑ i ∈ Finset.Icc 2 l, k i ≤ ∑ i ∈ Finset.Icc 2 l, i * k i :=
        Finset.sum_le_sum fun i hi ↦
          Nat.le_mul_of_pos_left _ (by have := (Finset.mem_Icc.mp hi).1; omega)
      have hsum12 := h12 k
      refine ⟨⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩
      · rw [sum_fin_split hl (toM k)]
        have htail : ∑ i ∈ Finset.Icc 2 l,
              (if hi : i ≤ l then toM k ⟨i, Nat.lt_succ_of_le hi⟩ else 0) =
            ∑ i ∈ Finset.Icc 2 l, k i :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hiIcc := Finset.mem_Icc.mp hi
            simp [toM, hiIcc.2, show i ≠ 0 by omega, show i ≠ 1 by omega]
        simp only [toM, Fin.val_zero, ↓reduceIte, one_ne_zero] at htail ⊢
        rw [htail]; omega
      · rw [sum_fin_split hl (fun j : Fin (l + 1) ↦ (j : ℕ) * toM k j)]
        have htail : ∑ i ∈ Finset.Icc 2 l,
              (if hi : i ≤ l then i * toM k ⟨i, Nat.lt_succ_of_le hi⟩ else 0) =
            ∑ i ∈ Finset.Icc 2 l, i * k i :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hiIcc := Finset.mem_Icc.mp hi
            simp [toM, hiIcc.2, show i ≠ 0 by omega, show i ≠ 1 by omega]
        simp only [Fin.val_zero, zero_mul, one_mul, zero_add, toM, one_ne_zero,
          ↓reduceIte] at htail ⊢
        rw [htail]; omega
    · rw [mem_dyckRunTuples] at hk₁ hk₂
      ext i
      by_cases hi : i ∈ Finset.Icc 2 l
      · have hi2 := (Finset.mem_Icc.mp hi).1
        have hfi := congrFun h ⟨i, Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2⟩
        simpa [toM, show i ≠ 0 by omega, show i ≠ 1 by omega] using hfi
      · rw [hk₁.1 i hi, hk₂.1 i hi]
    · rw [Finset.mem_filter, Finset.mem_piAntidiag] at hm
      have htot := (sum_fin_split hl m).symm.trans hm.1.1
      have hwt := (sum_fin_split hl fun j : Fin (l + 1) ↦ (j : ℕ) * m j).symm.trans hm.2
      simp only [Fin.val_zero, zero_mul, one_mul, zero_add] at hwt
      have hofM_eq : ∀ (i : ℕ) (hi : i ∈ Finset.Icc 2 l),
          ofM m i = m ⟨i, Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2⟩ := fun i hi ↦ by
        dsimp only [ofM]; split_ifs; rfl
      have hk_mem : ofM m ∈ dyckRunTuples l n := by
        rw [mem_dyckRunTuples]
        refine ⟨fun i hi ↦ by dsimp only [ofM]; split_ifs; rfl, ?_⟩
        have hsum : ∑ i ∈ Finset.Icc 2 l, i * ofM m i =
            ∑ i ∈ Finset.Icc 2 l,
              if hi : i ≤ l then i * m ⟨i, Nat.lt_succ_of_le hi⟩ else 0 :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hiIcc := Finset.mem_Icc.mp hi
            rw [hofM_eq i hi]
            split_ifs with hle
            · rfl
            · exact absurd hiIcc.2 hle
        rw [hsum]; omega
      refine ⟨ofM m, hk_mem, funext fun j ↦ ?_⟩
      have hsum_ofM : ∑ i ∈ Finset.Icc 2 l, ofM m i =
          ∑ i ∈ Finset.Icc 2 l,
            if hi : i ≤ l then m ⟨i, Nat.lt_succ_of_le hi⟩ else 0 :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hiIcc := Finset.mem_Icc.mp hi
          rw [hofM_eq i hi]
          split_ifs with hle
          · rfl
          · exact absurd hiIcc.2 hle
      have hsum_i_ofM : ∑ i ∈ Finset.Icc 2 l, i * ofM m i =
          ∑ i ∈ Finset.Icc 2 l,
            if hi : i ≤ l then i * m ⟨i, Nat.lt_succ_of_le hi⟩ else 0 :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hiIcc := Finset.mem_Icc.mp hi
          rw [hofM_eq i hi]
          split_ifs with hle
          · rfl
          · exact absurd hiIcc.2 hle
      have hsum12 := h12 (ofM m)
      by_cases hj0 : (j : ℕ) = 0
      · have hj0' : j = 0 := Fin.ext hj0
        rw [hj0']
        simp only [toM, Fin.val_zero, ↓reduceIte]; omega
      · by_cases hj1 : (j : ℕ) = 1
        · have hj1' : j = ⟨1, by omega⟩ := Fin.ext hj1
          rw [hj1']
          simp only [toM, one_ne_zero, ↓reduceIte]; omega
        · have hjIcc : (j : ℕ) ∈ Finset.Icc 2 l :=
            Finset.mem_Icc.mpr ⟨by omega, Nat.le_of_lt_succ j.isLt⟩
          dsimp only [toM]
          split_ifs
          exact hofM_eq (j : ℕ) hjIcc
  rw [hP_coeff, hbij] at hlag
  have hterm_eq : ∀ k ∈ dyckRunTuples l n,
      (Nat.multinomial Finset.univ (toM k) : ℚ) *
          ∏ j : Fin (l + 1), ((1 : ℚ) / ((j : ℕ).factorial : ℚ)) ^ (toM k j) =
        ((n + 1).factorial : ℚ) /
          (((1 + ∑ j ∈ Finset.Icc 2 l, (j - 1) * k j).factorial : ℚ) *
            ((n - ∑ j ∈ Finset.Icc 2 l, j * k j).factorial : ℚ) *
            ∏ j ∈ Finset.Icc 2 l, ((k j).factorial : ℚ) * ((j.factorial : ℚ) ^ (k j))) := by
    intro k hk
    rw [mem_dyckRunTuples] at hk
    have hsum12 := h12 k
    have hsum_toM : ∑ j : Fin (l + 1), toM k j = n + 1 := by
      rw [sum_fin_split hl (toM k)]
      have htail : ∑ i ∈ Finset.Icc 2 l,
            (if hi : i ≤ l then toM k ⟨i, Nat.lt_succ_of_le hi⟩ else 0) =
          ∑ i ∈ Finset.Icc 2 l, k i :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hiIcc := Finset.mem_Icc.mp hi
          simp [toM, hiIcc.2, show i ≠ 0 by omega, show i ≠ 1 by omega]
      simp only [toM, Fin.val_zero, ↓reduceIte, one_ne_zero] at htail ⊢
      rw [htail]; omega
    have hspec : (∏ j : Fin (l + 1), (toM k j).factorial) *
        Nat.multinomial Finset.univ (toM k) = (n + 1).factorial := by
      rw [← hsum_toM]; exact Nat.multinomial_spec Finset.univ (toM k)
    have hprod_fac : ∏ j : Fin (l + 1), ((toM k j).factorial : ℚ) =
        ((1 + ∑ j ∈ Finset.Icc 2 l, (j - 1) * k j).factorial : ℚ) *
          ((n - ∑ j ∈ Finset.Icc 2 l, j * k j).factorial : ℚ) *
          ∏ j ∈ Finset.Icc 2 l, ((k j).factorial : ℚ) := by
      rw [prod_fin_split hl (fun j ↦ ((toM k j).factorial : ℚ))]
      have h0fac : ((toM k 0).factorial : ℚ) =
          ((1 + ∑ j ∈ Finset.Icc 2 l, (j - 1) * k j).factorial : ℚ) := by
        simp [toM]
      have h1fac : ((toM k ⟨1, by omega⟩).factorial : ℚ) =
          ((n - ∑ j ∈ Finset.Icc 2 l, j * k j).factorial : ℚ) := by
        simp [toM]
      rw [h0fac, h1fac]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hiIcc := Finset.mem_Icc.mp hi
      simp [toM, hiIcc.2, show i ≠ 0 by omega, show i ≠ 1 by omega]
    have hprod_inv : ∏ j : Fin (l + 1), ((1 : ℚ) / ((j : ℕ).factorial : ℚ)) ^ (toM k j) =
        1 / ∏ j ∈ Finset.Icc 2 l, ((j.factorial : ℚ) ^ (k j)) := by
      rw [prod_fin_split hl (fun j ↦ ((1 : ℚ) / ((j : ℕ).factorial : ℚ)) ^ (toM k j))]
      have h0 : ((1 : ℚ) / (((0 : Fin (l + 1)) : ℕ).factorial : ℚ)) ^ (toM k 0) = 1 := by simp
      have h1 : ((1 : ℚ) / (((⟨1, by omega⟩ : Fin (l + 1)) : ℕ).factorial : ℚ)) ^
          (toM k ⟨1, by omega⟩) = 1 := by simp
      rw [h0, h1, one_mul, one_mul]
      have htail : ∏ i ∈ Finset.Icc 2 l,
            (if hi : i ≤ l then
              ((1 : ℚ) / (i.factorial : ℚ)) ^ (toM k ⟨i, Nat.lt_succ_of_le hi⟩) else 1) =
          ∏ i ∈ Finset.Icc 2 l, ((1 : ℚ) / (i.factorial : ℚ)) ^ k i :=
        Finset.prod_congr rfl fun i hi ↦ by
          have hiIcc := Finset.mem_Icc.mp hi
          simp [toM, hiIcc.2, show i ≠ 0 by omega, show i ≠ 1 by omega]
      rw [htail]
      simp only [one_div, inv_pow, Finset.prod_inv_distrib]
    have hmult_cast : (Nat.multinomial Finset.univ (toM k) : ℚ) =
        ((n + 1).factorial : ℚ) /
          (((1 + ∑ j ∈ Finset.Icc 2 l, (j - 1) * k j).factorial : ℚ) *
            ((n - ∑ j ∈ Finset.Icc 2 l, j * k j).factorial : ℚ) *
            ∏ j ∈ Finset.Icc 2 l, ((k j).factorial : ℚ)) := by
      have hspecQ : (∏ j : Fin (l + 1), ((toM k j).factorial : ℚ)) *
          (Nat.multinomial Finset.univ (toM k) : ℚ) = ((n + 1).factorial : ℚ) := by
        exact_mod_cast hspec
      rw [hprod_fac] at hspecQ
      have hden_pos : 0 <
          ((1 + ∑ j ∈ Finset.Icc 2 l, (j - 1) * k j).factorial : ℚ) *
            ((n - ∑ j ∈ Finset.Icc 2 l, j * k j).factorial : ℚ) *
            ∏ j ∈ Finset.Icc 2 l, ((k j).factorial : ℚ) := by
        refine mul_pos (mul_pos ?_ ?_) (Finset.prod_pos fun j _ ↦ ?_) <;>
          exact Nat.cast_pos.mpr (Nat.factorial_pos _)
      exact eq_div_of_mul_eq (ne_of_gt hden_pos) (by linarith)
    rw [hmult_cast, hprod_inv, div_mul_div_comm, mul_one]
    congr 1
    rw [mul_assoc, ← Finset.prod_mul_distrib]
  have hlag2 : (avoidingCount n {patOnes l} : ℚ) / (n.factorial : ℚ) =
      (n.factorial : ℚ) *
        ∑ k ∈ dyckRunTuples l n,
          1 /
            (((1 + ∑ j ∈ Finset.Icc 2 l, (j - 1) * k j).factorial : ℚ) *
              ((n - ∑ j ∈ Finset.Icc 2 l, j * k j).factorial : ℚ) *
              ∏ j ∈ Finset.Icc 2 l, ((k j).factorial : ℚ) * ((j.factorial : ℚ) ^ (k j))) := by
    rw [hlag, Finset.sum_congr rfl hterm_eq]
    have hfac_n1 : ((n + 1).factorial : ℚ) = ((n + 1 : ℚ)) * (n.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hterm2 : ∀ k ∈ dyckRunTuples l n,
        ((n + 1).factorial : ℚ) /
            (((1 + ∑ j ∈ Finset.Icc 2 l, (j - 1) * k j).factorial : ℚ) *
              ((n - ∑ j ∈ Finset.Icc 2 l, j * k j).factorial : ℚ) *
              ∏ j ∈ Finset.Icc 2 l, ((k j).factorial : ℚ) * ((j.factorial : ℚ) ^ (k j))) =
          ((n + 1).factorial : ℚ) *
            (1 / (((1 + ∑ j ∈ Finset.Icc 2 l, (j - 1) * k j).factorial : ℚ) *
              ((n - ∑ j ∈ Finset.Icc 2 l, j * k j).factorial : ℚ) *
              ∏ j ∈ Finset.Icc 2 l, ((k j).factorial : ℚ) * ((j.factorial : ℚ) ^ (k j)))) :=
      fun _ _ ↦ div_eq_mul_one_div _ _
    rw [Finset.sum_congr rfl hterm2, ← Finset.mul_sum, ← mul_assoc, hfac_n1]
    have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
    rw [← mul_assoc, one_div_mul_cancel hn1, one_mul]
  have hnf_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc
    (avoidingCount n {patOnes l} : ℚ)
      = ((avoidingCount n {patOnes l} : ℚ) / (n.factorial : ℚ)) * (n.factorial : ℚ) := by
        rw [div_mul_cancel₀ _ hnf_ne]
    _ = _ := by rw [hlag2]; ring

end PellAndLagrange

/-! ### Bivariate series `A(x, y)`, radical formula for `P_2`, and Motzkin specialization -/

section DoubleGFAndMotzkin

/-- The bivariate generating series $A(x, y) = \sum_{n, k} a_{n,k} x^n y^k$ for Dyck paths
avoiding $UUU$, valued in `(Polynomial R)⟦X⟧` where `Polynomial.X` represents $y$. -/
noncomputable def dyckDoubleGF (R : Type*) [CommRing R] : (Polynomial R)⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ k ∈ Finset.range (n / 2 + 1), (dyckDoubleCount n k : R) • Polynomial.X ^ k

theorem dyckDoubleGF_def (R : Type*) [CommRing R] :
    dyckDoubleGF R = PowerSeries.mk fun n ↦
      ∑ k ∈ Finset.range (n / 2 + 1), (dyckDoubleCount n k : R) • Polynomial.X ^ k := by
  rfl

@[simp]
theorem coeff_dyckDoubleGF (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (dyckDoubleGF R) =
      ∑ k ∈ Finset.range (n / 2 + 1), (dyckDoubleCount n k : R) • Polynomial.X ^ k := by
  rw [dyckDoubleGF_def, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_dyckDoubleGF (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (dyckDoubleGF R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_dyckDoubleGF]
  have h00 : dyckDoubleCount 0 0 = 1 := by
    rw [dyckDoubleCount_eq_choose_mul_catalan]; simp
  simp [h00]

/-- `dyckDoubleGF R` is the specialization $y_2 \mapsto y$ of `dyckRunGF R 2`. -/
theorem dyckDoubleGF_eq_map_dyckRunGF (R : Type*) [CommRing R] :
    dyckDoubleGF R =
      (dyckRunGF R 2).map (MvPolynomial.eval₂Hom Polynomial.C fun _ ↦ Polynomial.X) := by
  classical
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_dyckDoubleGF, PowerSeries.coeff_map, coeff_dyckRunGF, map_sum]
  symm
  refine Finset.sum_bij (fun k _ ↦ k 2) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
    (fun m hm ↦ ?_) (fun k _ ↦ ?_)
  · rw [mem_dyckRunTuples] at hk
    have hIcc : Finset.Icc 2 2 = {2} := rfl
    rw [hIcc, Finset.sum_singleton] at hk
    rw [Finset.mem_range]; omega
  · rw [mem_dyckRunTuples] at hk₁ hk₂
    ext i
    by_cases hi : i = 2
    · subst hi; exact h
    · have hnotin : i ∉ Finset.Icc 2 2 := by simp [hi]
      rw [hk₁.1 i hnotin, hk₂.1 i hnotin]
  · rw [Finset.mem_range] at hm
    refine ⟨fun i ↦ if i = 2 then m else 0, ?_, by simp⟩
    rw [mem_dyckRunTuples]
    refine ⟨fun i hi ↦ ?_, by simp; omega⟩
    have hne : i ≠ 2 := fun h ↦ hi (by simp [h])
    simp [hne]
  · have hrun : (Finset.univ.filter fun i : Fin 3 ↦ 2 ≤ (i : ℕ)) = {2} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    have hcnt : dyckRunCount 2 n k = dyckDoubleCount n (k 2) := by
      rw [dyckDoubleCount_eq_dyckRunCount, dyckRunCount_eq_card_filter, dyckRunCount_eq_card_filter]
      exact congrArg Finset.card (Finset.ext fun p ↦ by simp)
    rw [hrun, Finset.prod_singleton, MvPolynomial.eval₂Hom_smul, map_pow,
      MvPolynomial.eval₂Hom_X', hcnt]
    have h2 : ((2 : Fin 3) : ℕ) = 2 := rfl
    rw [h2, Algebra.smul_def, Algebra.smul_def]
    simp

/-- Quadratic functional equation satisfied by `dyckDoubleGF R`:
$y x^2 A(x, y)^2 + x A(x, y) + 1 = A(x, y)$. -/
theorem dyckDoubleGF_quad_eq (R : Type*) [CommRing R] :
    PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 * dyckDoubleGF R ^ 2 +
        PowerSeries.X * dyckDoubleGF R + 1 =
      dyckDoubleGF R := by
  let φ : MvPolynomial (Fin 3) R →+* Polynomial R :=
    MvPolynomial.eval₂Hom Polynomial.C fun _ ↦ Polynomial.X
  have h := congrArg (PowerSeries.map φ) (dyckRunGF_eq R (l := 2) le_rfl)
  have hrun : (Finset.univ.filter fun i : Fin 3 ↦ 2 ≤ (i : ℕ)) = {2} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]; omega
  rw [hrun, Finset.sum_singleton] at h
  simp only [map_add, map_one, map_mul, PowerSeries.map_X, map_pow, PowerSeries.map_C] at h
  dsimp only [φ] at h
  rw [← dyckDoubleGF_eq_map_dyckRunGF] at h
  have hX2 : MvPolynomial.eval₂Hom (Polynomial.C : R →+* Polynomial R)
      (fun (_ : Fin 3) ↦ Polynomial.X) (MvPolynomial.X 2) = Polynomial.X :=
    MvPolynomial.eval₂Hom_X' _ _ _
  have hval2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  rw [hX2, hval2] at h
  linear_combination -h

/-- Invertibility of `2` in `Polynomial R` whenever `2` is invertible in `R`. -/
noncomputable scoped instance instInvertibleTwoPolynomial (R : Type*) [CommRing R]
    [Invertible (2 : R)] : Invertible (2 : Polynomial R) where
  invOf := Polynomial.C (⅟(2 : R))
  invOf_mul_self := by
    change Polynomial.C (⅟(2 : R)) * Polynomial.C (2 : R) = 1
    rw [← map_mul, invOf_mul_self, map_one]
  mul_invOf_self := by
    change Polynomial.C (2 : R) * Polynomial.C (⅟(2 : R)) = 1
    rw [← map_mul, mul_invOf_self, map_one]

/-- Cleared-denominator radical formula (equation after Remark in Section 3):
$2 y x^2 A(x, y) = 1 - x - \sqrt{1 - 2x + x^2 - 4x^2 y}$. -/
theorem two_mul_C_X_mul_X_sq_mul_dyckDoubleGF_eq (R : Type*) [CommRing R] [Invertible (2 : R)] :
    2 * PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 * dyckDoubleGF R =
      1 - PowerSeries.X -
        PowerSeries.posSqrt
          (1 - 2 * PowerSeries.X + PowerSeries.X ^ 2 -
            4 * PowerSeries.C Polynomial.X * PowerSeries.X ^ 2) := by
  have hquad := dyckDoubleGF_quad_eq R
  have hsq :
      ((2 * PowerSeries.C Polynomial.X * PowerSeries.X ^ 2) * dyckDoubleGF R -
          (1 - PowerSeries.X)) ^ 2 =
        1 - 2 * PowerSeries.X + PowerSeries.X ^ 2 -
          4 * PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 := by
    linear_combination (4 * PowerSeries.C Polynomial.X * PowerSeries.X ^ 2) * hquad
  have hsqrt := PowerSeries.sub_eq_posSqrt_of_constantCoeff_eq_one
    (A := 2 * PowerSeries.C Polynomial.X * PowerSeries.X ^ 2)
    (B := 1 - PowerSeries.X) (H := dyckDoubleGF R) (by simp) (by simp) hsq
  linear_combination -hsqrt

/-- Specialization of `dyckDoubleGF ℚ` at $y = 1/2$ equals the exponential generating function
$P_2(x)$ of $111$-avoiding parking functions. -/
theorem egf_avoidingCount_pat111_eq_map_dyckDoubleGF :
    PowerSeries.egf (fun n ↦ (avoidingCount n {pat111} : ℚ)) =
      (dyckDoubleGF ℚ).map (Polynomial.evalRingHom (1 / 2 : ℚ)) := by
  classical
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_map, coeff_dyckDoubleGF, map_sum]
  simp only [PowerSeries.coeff_egf, Algebra.algebraMap_self, RingHom.id_apply,
    one_div_mul_eq_div]
  have hpat : pat111 = patOnes 2 := patOnes_two.symm
  rw [hpat, avoidingCount_patOnes_div_factorial_eq_sum (R := ℚ) 2 n]
  refine Finset.sum_bij (fun k _ ↦ k 2) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
    (fun m hm ↦ ?_) (fun k _ ↦ ?_)
  · rw [mem_dyckRunTuples] at hk
    have hIcc : Finset.Icc 2 2 = {2} := rfl
    rw [hIcc, Finset.sum_singleton] at hk
    rw [Finset.mem_range]; omega
  · rw [mem_dyckRunTuples] at hk₁ hk₂
    ext i
    by_cases hi : i = 2
    · subst hi; exact h
    · have hnotin : i ∉ Finset.Icc 2 2 := by simp [hi]
      rw [hk₁.1 i hnotin, hk₂.1 i hnotin]
  · rw [Finset.mem_range] at hm
    refine ⟨fun i ↦ if i = 2 then m else 0, ?_, by simp⟩
    rw [mem_dyckRunTuples]
    refine ⟨fun i hi ↦ ?_, by simp; omega⟩
    have hne : i ≠ 2 := fun h ↦ hi (by simp [h])
    simp [hne]
  · have hIcc : Finset.Icc 2 2 = {2} := rfl
    have hcnt : dyckRunCount 2 n k = dyckDoubleCount n (k 2) := by
      rw [dyckDoubleCount_eq_dyckRunCount, dyckRunCount_eq_card_filter, dyckRunCount_eq_card_filter]
      exact congrArg Finset.card (Finset.ext fun p ↦ by simp)
    rw [hIcc, Finset.prod_singleton, hcnt]
    simp [Polynomial.evalRingHom, inv_pow, div_eq_mul_inv, Algebra.smul_def]

/-- **Corollary `\ref{thm: 111}` (power series form)**:
$x^2 P_2(x) = 1 - x - \sqrt{1 - 2x - x^2}$. -/
theorem X_sq_mul_egf_avoidingCount_pat111_eq :
    PowerSeries.X ^ 2 * PowerSeries.egf (fun n ↦ (avoidingCount n {pat111} : ℚ)) =
      1 - PowerSeries.X - PowerSeries.posSqrt (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2) := by
  let φ : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom (1 / 2 : ℚ)
  have h := congrArg (PowerSeries.map φ) (two_mul_C_X_mul_X_sq_mul_dyckDoubleGF_eq ℚ)
  simp only [map_mul, map_sub, map_add, map_one, map_pow, map_ofNat, PowerSeries.map_C,
    PowerSeries.map_X, PowerSeries.map_posSqrt] at h
  dsimp only [φ] at h
  rw [← egf_avoidingCount_pat111_eq_map_dyckDoubleGF] at h
  have hφX : Polynomial.evalRingHom (1 / 2 : ℚ) Polynomial.X = (1 / 2 : ℚ) := by simp
  rw [hφX] at h
  have hL : (2 : ℚ⟦X⟧) * PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X ^ 2 = PowerSeries.X ^ 2 := by
    have hC : (2 : ℚ⟦X⟧) * PowerSeries.C (1 / 2 : ℚ) = 1 := by
      rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
    rw [hC, one_mul]
  have hR : 1 - 2 * PowerSeries.X + PowerSeries.X ^ 2 -
      4 * PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X ^ 2 =
      1 - 2 * PowerSeries.X - PowerSeries.X ^ 2 := by
    have hC : (4 : ℚ⟦X⟧) * PowerSeries.C (1 / 2 : ℚ) = 2 := by
      rw [← map_ofNat PowerSeries.C 4, ← map_mul, show (4 : ℚ) * (1 / 2 : ℚ) = 2 by norm_num,
        map_ofNat]
    rw [hC]; ring
  rw [hL, hR] at h
  exact h

/-- **Corollary `\ref{thm: 111}` (Laurent series division form)**:
$P_2(x) = \frac{1 - x - \sqrt{1 - 2x - x^2}}{x^2}$ in
$\mathbb{Q}\llparenthesis x \rrparenthesis$. -/
theorem egf_avoidingCount_pat111_laurent_eq :
    ((PowerSeries.egf (fun n ↦ (avoidingCount n {pat111} : ℚ)) : ℚ⟦X⟧) : ℚ⸨X⸩) =
      ((1 - PowerSeries.X - PowerSeries.posSqrt (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2) :
          ℚ⟦X⟧) : ℚ⸨X⸩) /
        ((PowerSeries.X ^ 2 : ℚ⟦X⟧) : ℚ⸨X⸩) := by
  have h := congrArg (fun p : ℚ⟦X⟧ ↦ (p : ℚ⸨X⸩)) X_sq_mul_egf_avoidingCount_pat111_eq
  have hX2_ne : ((PowerSeries.X ^ 2 : ℚ⟦X⟧) : ℚ⸨X⸩) ≠ 0 := by
    rw [PowerSeries.coe_pow, pow_ne_zero_iff (by omega), PowerSeries.coe_X]
    exact HahnSeries.single_ne_zero one_ne_zero
  rw [PowerSeries.coe_mul, mul_comm] at h
  exact eq_div_of_mul_eq hX2_ne h

/-- **Remark `\ref{rem: motzkin}` (`l = 2` specialization)**: Evaluating `dyckDoubleGF R` at
$y = 1$ recovers `PowerSeries.motzkinSeries R`. -/
theorem map_eval_one_dyckDoubleGF (R : Type*) [CommRing R] :
    (dyckDoubleGF R).map (Polynomial.evalRingHom 1) = PowerSeries.motzkinSeries R := by
  ext n
  rw [PowerSeries.coeff_map, coeff_dyckDoubleGF, PowerSeries.coeff_motzkinSeries, map_sum,
    motzkin_eq_sum_dyckDoubleCount, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Algebra.smul_def]
  simp [Polynomial.evalRingHom]

/-- **Remark `\ref{rem: motzkin}` (general `l` specialization, Dyck paths)**: Evaluating
`dyckRunGF R l` at $y_2 = \dots = y_\ell = 1$ yields the ordinary generating function of
$U^{\ell+1}$-avoiding Dyck paths graded by semilength. -/
theorem map_eval_one_dyckRunGF_eq_ogf_dyck (R : Type*) [CommRing R] (l : ℕ) :
    (dyckRunGF R l).map (MvPolynomial.eval fun _ ↦ (1 : R)) =
      Combinatorics.ogf R
        (fun p : { p : DyckWord // ¬ List.replicate (l + 1) U <:+: p.toList } ↦
          p.1.semilength) := by
  ext n
  rw [PowerSeries.coeff_map, coeff_dyckRunGF, Combinatorics.coeff_ogf, map_sum]
  have hleft :
      ∑ k ∈ dyckRunTuples l n,
          MvPolynomial.eval (fun _ ↦ (1 : R))
            ((dyckRunCount l n k : R) •
              ∏ i ∈ Finset.univ.filter (fun i : Fin (l + 1) ↦ 2 ≤ (i : ℕ)),
                MvPolynomial.X i ^ k (i : ℕ)) =
        ((∑ k ∈ dyckRunTuples l n, dyckRunCount l n k : ℕ) : R) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [MvPolynomial.smul_eval]
  let w : { p : DyckWord // ¬ List.replicate (l + 1) U <:+: p.toList } → ℕ :=
    fun p ↦ p.1.semilength
  let S : Set { p : DyckWord // ¬ List.replicate (l + 1) U <:+: p.toList } :=
    Combinatorics.sizeFiber w n
  let T := { p : DyckWord // p.semilength = n ∧ ¬ List.replicate (l + 1) U <:+: p.toList }
  let e : S ≃ T :=
    { toFun := fun p ↦ ⟨p.1.1, (Combinatorics.mem_sizeFiber_iff (w := w)).mp p.2, p.1.2⟩
      invFun := fun p ↦ ⟨⟨p.1, p.2.2⟩, Combinatorics.mem_sizeFiber_iff.mpr p.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hncard : Combinatorics.countingSeq w n =
      ∑ k ∈ dyckRunTuples l n, dyckRunCount l n k := by
    rw [Combinatorics.countingSeq_def, ← Nat.card_coe_set_eq]
    change Nat.card S = _
    rw [Nat.card_congr e, ← Nat.card_congr (boundedOrderedTreeEquivDyckWord l n),
      natCard_boundedOrderedTrees_eq_sum_dyckRunCount]
  rw [hleft, hncard]

private theorem orderedTreeEquivDyckWord_apply_congr {a b : ℕ} (hab : a = b)
    (x : { t : OrderedTree Unit // t.nodeCount = a + 1 })
    (y : { t : OrderedTree Unit // t.nodeCount = b + 1 }) (hxy : x.1 = y.1) :
    (orderedTreeEquivDyckWord a x).1 = (orderedTreeEquivDyckWord b y).1 := by
  subst hab
  exact congrArg Subtype.val (congrArg (orderedTreeEquivDyckWord _) (Subtype.ext hxy))

private theorem orderedTreeEquivDyckWord_symm_congr {a b : ℕ} (hab : a = b)
    (x : { p : DyckWord // p.semilength = a })
    (y : { p : DyckWord // p.semilength = b }) (hxy : x.1 = y.1) :
    ((orderedTreeEquivDyckWord a).symm x).1 = ((orderedTreeEquivDyckWord b).symm y).1 := by
  subst hab
  exact congrArg Subtype.val (congrArg (orderedTreeEquivDyckWord _).symm (Subtype.ext hxy))

/-- **Remark `\ref{rem: motzkin}` (general `l` specialization, ordered trees)**: Evaluating
`dyckRunGF R l` at $y_2 = \dots = y_\ell = 1$ yields the ordinary generating function of
ordered trees with out-degree $\le \ell$ graded by edge count (`nodeCount - 1`). -/
theorem map_eval_one_dyckRunGF_eq_ogf_orderedTree (R : Type*) [CommRing R] (l : ℕ) :
    (dyckRunGF R l).map (MvPolynomial.eval fun _ ↦ (1 : R)) =
      Combinatorics.ogf R
        (fun t : { t : OrderedTree Unit // HasBoundedChildren l t } ↦ t.1.nodeCount - 1) := by
  rw [map_eval_one_dyckRunGF_eq_ogf_dyck]
  refine Combinatorics.ogf_congr_equiv
    { toFun := fun p ↦ ⟨((orderedTreeEquivDyckWord p.1.semilength).symm ⟨p.1, rfl⟩).1, by
        let tree := (orderedTreeEquivDyckWord p.1.semilength).symm ⟨p.1, rfl⟩
        have hpeq : (orderedTreeEquivDyckWord p.1.semilength tree).1 = p.1 :=
          congrArg Subtype.val
            ((orderedTreeEquivDyckWord p.1.semilength).apply_symm_apply ⟨p.1, rfl⟩)
        rw [hasBoundedChildren_iff_not_infix_replicate_U l p.1.semilength tree, hpeq]
        exact p.2⟩
      invFun := fun t ↦ ⟨(orderedTreeEquivDyckWord (t.1.nodeCount - 1) ⟨t.1, by
        have := OrderedTree.one_le_nodeCount t.1; omega⟩).1, by
        exact (hasBoundedChildren_iff_not_infix_replicate_U l (t.1.nodeCount - 1)
          ⟨t.1, by have := OrderedTree.one_le_nodeCount t.1; omega⟩).mp t.2⟩
      left_inv := fun p ↦ by
        ext1; dsimp only
        let tree := (orderedTreeEquivDyckWord p.1.semilength).symm ⟨p.1, rfl⟩
        have hcnt : tree.1.nodeCount - 1 = p.1.semilength := by have := tree.2; omega
        rw [orderedTreeEquivDyckWord_apply_congr hcnt _ tree rfl]
        exact congrArg Subtype.val
          ((orderedTreeEquivDyckWord p.1.semilength).apply_symm_apply ⟨p.1, rfl⟩)
      right_inv := fun t ↦ by
        ext1; dsimp only
        let p := orderedTreeEquivDyckWord (t.1.nodeCount - 1) ⟨t.1, by
          have := OrderedTree.one_le_nodeCount t.1; omega⟩
        rw [orderedTreeEquivDyckWord_symm_congr p.2 ⟨p.1, rfl⟩ p rfl]
        exact congrArg Subtype.val
          ((orderedTreeEquivDyckWord (t.1.nodeCount - 1)).symm_apply_apply _) }
    fun p ↦ by
      change ((orderedTreeEquivDyckWord p.1.semilength).symm ⟨p.1, rfl⟩).1.nodeCount - 1 =
        p.1.semilength
      have := ((orderedTreeEquivDyckWord p.1.semilength).symm ⟨p.1, rfl⟩).2
      omega

end DoubleGFAndMotzkin

end Papers.arxiv_2610_02489
