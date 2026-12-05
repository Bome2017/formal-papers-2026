module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaqiao Li, Ali Mohammad Lavasani, Denis
   Pankratov, "Online Interval Selection on a Simple Chain", arXiv:2608.10376,
   https://arxiv.org/abs/2608.10376, DOI: https://doi.org/10.1016/j.tcs.2026.116195. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2608_10376.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2608_10376.ChainEquiv

/-!
# One-Step Reduction and Involution Counts for Revoke-to-the-Left (`arXiv:2608.10376`)

Core combinatorial counts, double-counting bridges, list-invariance and last-element insertion
lemmas, the one-step reduction (`lem:one_step_reduction`), and the OEIS A000085 involution count
verification (`involutionPerm_card`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `dEntry`, `dLastCount`, `DTotal`, `involutionSeq`: exact counts `d_{n,i}`, `d_n`, total sum
  `D_n`, and the involution sequence `a_n` (OEIS A000085).
- `DTotal_eq_sum_dEntry`, `expectedChainCard_revToLeft`, `expectedRandomOrderCard_revToLeft`:
  double-counting and random-order expected size bridges.
- `pathRevToLeftList_drop_last`, `pathRevToLeftList_map_castLE`, `filter_ofFn_insertNth`,
  `insertLastFun`, `insertLastEquiv`: list-invariance and last-element insertion equivalence.
- `one_step_reduction`, `one_step_reduction_descFactorial`, `DTotal_succ`: one-step combinatorial
  reductions for `d_{n,i}` and `D_n`.
- `involutionPerm_card`: exact verification that `involutionSeq n` counts self-inverse
  permutations of `Fin n`.

## Source correspondence

- `arxivmain.tex:166-168`: `dEntry`, `dLastCount`, `DTotal`, `DTotal_eq_sum_dEntry`.
- `arxivmain.tex:188-197` (`lem:one_step_reduction`): `one_step_reduction`,
  `one_step_reduction_descFactorial`.
- `arxivmain.tex:294`: `involutionSeq`, `involutionPerm_card`.
-/

public section

namespace Papers.arxiv_2608_10376

/-! ### Core Combinatorial Definitions and API -/

/-- Number of permutations `σ : Equiv.Perm (Fin n)` for which the `i`-th interval (`1 ≤ i ≤ n`,
represented by `⟨i - 1, _⟩`) is selected by `RevtoL`, and `0` otherwise (`d_{n,i}`). -/
noncomputable def dEntry (n i : ℕ) : ℕ :=
  if h : 1 ≤ i ∧ i ≤ n then
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      (⟨i - 1, by omega⟩ : Fin n) ∈ pathRevToLeftFinset σ).card
  else 0

/-- Unapplied definitional equation for `dEntry`. -/
theorem dEntry_def :
    dEntry = fun n i ↦
      if h : 1 ≤ i ∧ i ≤ n then
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          (⟨i - 1, by omega⟩ : Fin n) ∈ pathRevToLeftFinset σ).card
      else 0 :=
  (rfl)

/-- Applied definitional equation for `dEntry`. -/
theorem dEntry_apply (n i : ℕ) :
    dEntry n i =
      if h : 1 ≤ i ∧ i ≤ n then
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          (⟨i - 1, by omega⟩ : Fin n) ∈ pathRevToLeftFinset σ).card
      else 0 :=
  (rfl)

/-- `dEntry` vanishes at `i = 0`. -/
@[simp]
theorem dEntry_zero_right (n : ℕ) : dEntry n 0 = 0 := by simp [dEntry_apply]

/-- `dEntry` vanishes at `n = 0`. -/
@[simp]
theorem dEntry_zero_left (i : ℕ) : dEntry 0 i = 0 := by
  rw [dEntry_apply]; split_ifs with h <;> [omega; rfl]

/-- `dEntry n i` vanishes whenever `n < i`. -/
theorem dEntry_of_gt {n i : ℕ} (hi : n < i) : dEntry n i = 0 := by
  rw [dEntry_apply]; split_ifs with h <;> [omega; rfl]

/-- Cardinality formula for `dEntry n i` when `1 ≤ i ≤ n`. -/
theorem dEntry_eq_card {n i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) :
    dEntry n i =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        (⟨i - 1, by omega⟩ : Fin n) ∈ pathRevToLeftFinset σ).card := by
  simp [dEntry_apply, h1, h2]

/-- Number of permutations of `Fin n` for which the rightmost interval `n` is selected
(`d_n`). -/
noncomputable def dLastCount (n : ℕ) : ℕ := dEntry n n

/-- Unapplied definitional equation for `dLastCount`. -/
theorem dLastCount_def : dLastCount = fun n ↦ dEntry n n := (rfl)

/-- Applied definitional equation for `dLastCount`. -/
theorem dLastCount_apply (n : ℕ) : dLastCount n = dEntry n n := (rfl)

/-- `dLastCount 0 = 0`. -/
@[simp]
theorem dLastCount_zero : dLastCount 0 = 0 := by simp [dLastCount_apply]

/-- `dEntry n i ≤ n !` for all `n` and `i`. -/
theorem dEntry_le_factorial (n i : ℕ) : dEntry n i ≤ Nat.factorial n := by
  rw [dEntry_apply]
  split_ifs with h
  · exact (Finset.card_filter_le _ _).trans (by simp [Fintype.card_perm])
  · exact Nat.zero_le _

/-- `dLastCount n ≤ n !` for all `n`. -/
theorem dLastCount_le_factorial (n : ℕ) : dLastCount n ≤ Nat.factorial n :=
  dEntry_le_factorial n n

/-- Total number of intervals selected by `RevtoL` across all permutations of `Fin n`
(`D_n`). -/
noncomputable def DTotal (n : ℕ) : ℕ :=
  ∑ σ : Equiv.Perm (Fin n), (pathRevToLeftFinset σ).card

/-- Unapplied definitional equation for `DTotal`. -/
theorem DTotal_def :
    DTotal = fun n ↦ ∑ σ : Equiv.Perm (Fin n), (pathRevToLeftFinset σ).card := (rfl)

/-- Applied definitional equation for `DTotal`. -/
theorem DTotal_apply (n : ℕ) :
    DTotal n = ∑ σ : Equiv.Perm (Fin n), (pathRevToLeftFinset σ).card := (rfl)

/-- `DTotal 0 = 0`. -/
@[simp]
theorem DTotal_zero : DTotal 0 = 0 := by
  rw [DTotal_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [pathRevToLeftFinset_def, List.ofFn_zero, pathRevToLeftList_nil, Finset.card_empty]

/-- Number of involutions on `n` elements (`a_n`, OEIS A000085): `a_0 = a_1 = 1` and
`a_{n + 2} = a_{n + 1} + (n + 1) * a_n`. -/
def involutionSeq : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => involutionSeq (n + 1) + (n + 1) * involutionSeq n

/-- Unapplied definitional equation for `involutionSeq`. -/
theorem involutionSeq_def :
    involutionSeq = fun n ↦
      match n with
      | 0 => 1
      | 1 => 1
      | k + 2 => involutionSeq (k + 1) + (k + 1) * involutionSeq k := by
  funext n; cases n with | zero => rfl | succ k => cases k <;> rfl

/-- `involutionSeq 0 = 1`. -/
@[simp]
theorem involutionSeq_zero : involutionSeq 0 = 1 := (rfl)

/-- `involutionSeq 1 = 1`. -/
@[simp]
theorem involutionSeq_one : involutionSeq 1 = 1 := (rfl)

/-- Recurrence equation
`involutionSeq (n + 2) = involutionSeq (n + 1) + (n + 1) * involutionSeq n`. -/
@[simp]
theorem involutionSeq_add_two (n : ℕ) :
    involutionSeq (n + 2) = involutionSeq (n + 1) + (n + 1) * involutionSeq n := (rfl)

/-! ### Double Counting and Random-Order Bridges -/

/-- Double counting identity `D_n = ∑_{i=1}^n d_{n,i}`. -/
theorem DTotal_eq_sum_dEntry (n : ℕ) : DTotal n = ∑ i ∈ Finset.Icc 1 n, dEntry n i := by
  rw [DTotal_apply]
  have hcard : ∀ σ : Equiv.Perm (Fin n),
      (pathRevToLeftFinset σ).card =
        ∑ j : Fin n, if j ∈ pathRevToLeftFinset σ then 1 else 0 := fun _ ↦ by simp
  simp_rw [hcard]
  rw [Finset.sum_comm]
  refine Finset.sum_bij (fun j _ ↦ j.val + 1) (fun j _ ↦ ?_) (fun a _ b _ hab ↦ ?_)
    (fun i hi ↦ ?_) (fun j _ ↦ ?_)
  · simp only [Finset.mem_Icc]; have := j.isLt; omega
  · exact Fin.ext (by omega)
  · simp only [Finset.mem_Icc] at hi
    exact ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, by simp; omega⟩
  · rw [dEntry_eq_card (by omega) j.isLt, Finset.card_filter]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hj : (⟨j.val + 1 - 1, by omega⟩ : Fin n) = j := Fin.ext (by simp)
    rw [hj]

/-- On any simple chain `l : Fin n → ℝ`, the random-order expected number of intervals selected
by `RevtoL` equals `DTotal n / n !`. -/
theorem expectedChainCard_revToLeft {n : ℕ} {l : Fin n → ℝ} (hl : IsSimpleChain l) :
    expectedChainCard revToLeftFinset l = (DTotal n : ℝ) / (Nat.factorial n : ℝ) := by
  rw [expectedChainCard_def, DTotal_apply]
  congr 1; norm_cast
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [hl.revToLeftFinset_eq_pathRevToLeft σ]

/-- The canonical random-order expected size of `RevtoL` equals `DTotal n / n !`. -/
theorem expectedRandomOrderCard_revToLeft (n : ℕ) :
    expectedRandomOrderCard revToLeftFinset n = (DTotal n : ℝ) / (Nat.factorial n : ℝ) := by
  rw [expectedRandomOrderCard_def, DTotal_apply]
  congr 1; norm_cast
  exact Finset.sum_congr rfl fun σ _ ↦ by
    rw [(isSimpleChain_canonicalSimpleChain n).revToLeftFinset_eq_pathRevToLeft σ]

/-! ### List Invariance and One-Step Reduction (`lem:one_step_reduction`) -/

private def SameExceptLast {m : ℕ} (S₁ S₂ : Finset (Fin (m + 1))) : Prop :=
  ∀ j : Fin m, j.castSucc ∈ S₁ ↔ j.castSucc ∈ S₂

private lemma sameExceptLast_step_last {m : ℕ} (S : Finset (Fin (m + 1))) :
    SameExceptLast (pathRevToLeftStep (m + 1) S (Fin.last m)) S := by
  intro j
  rw [pathRevToLeftStep_def]
  split_ifs
  · rfl
  · have hne : j.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last j).ne
    have hlt : ¬ m + 1 = j.val := by have := j.isLt; omega
    simp [Finset.mem_insert, Finset.mem_filter, hne, hlt]

private lemma sameExceptLast_step_of_ne_last {m : ℕ} {S₁ S₂ : Finset (Fin (m + 1))}
    (hS : SameExceptLast S₁ S₂) {x : Fin (m + 1)} (hx : x ≠ Fin.last m) :
    SameExceptLast (pathRevToLeftStep (m + 1) S₁ x) (pathRevToLeftStep (m + 1) S₂ x) := by
  intro j
  have hxval : x.val < m := lt_of_le_of_ne (Fin.is_le x) (fun heq ↦ hx (Fin.ext heq))
  have hcond : (∃ y ∈ S₁, y.val + 1 = x.val) ↔ (∃ y ∈ S₂, y.val + 1 = x.val) := by
    constructor <;> rintro ⟨y, hy, hyx⟩ <;> have hyval : y.val < m := by omega
    · exact ⟨(⟨y.val, hyval⟩ : Fin m).castSucc, (hS ⟨y.val, hyval⟩).mp (by simpa using hy),
        by simpa using hyx⟩
    · exact ⟨(⟨y.val, hyval⟩ : Fin m).castSucc, (hS ⟨y.val, hyval⟩).mpr (by simpa using hy),
        by simpa using hyx⟩
  rw [pathRevToLeftStep_def, pathRevToLeftStep_def]
  by_cases h1 : ∃ y ∈ S₁, y.val + 1 = x.val
  · simp only [h1, hcond.mp h1, ↓reduceIte, hS j]
  · have h2 : ¬ ∃ y ∈ S₂, y.val + 1 = x.val := fun hc ↦ h1 (hcond.mpr hc)
    simp only [h1, h2, ↓reduceIte, Finset.mem_insert, Finset.mem_filter, hS j]

private lemma foldl_filter_ne_last {m : ℕ} (π : List (Fin (m + 1))) :
    ∀ S₁ S₂ : Finset (Fin (m + 1)), SameExceptLast S₁ S₂ →
      SameExceptLast (π.foldl (pathRevToLeftStep (m + 1)) S₁)
        ((π.filter fun x ↦ decide (x ≠ Fin.last m)).foldl
          (pathRevToLeftStep (m + 1)) S₂) := by
  induction π with
  | nil => intro S₁ S₂ hS; simpa using hS
  | cons x xs ih =>
    intro S₁ S₂ hS
    simp only [List.foldl_cons, List.filter_cons]
    by_cases hx : x = Fin.last m
    · simp only [hx, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih _ _ (fun j ↦ (sameExceptLast_step_last S₁ j).trans (hS j))
    · simp only [decide_eq_true hx, ↓reduceIte, List.foldl_cons]
      exact ih _ _ (sameExceptLast_step_of_ne_last hS hx)

/-- Dropping all arrivals of `Fin.last m` from `π` does not affect membership of any earlier
index `j.castSucc` in `pathRevToLeftList (m + 1) π`. -/
theorem pathRevToLeftList_drop_last {m : ℕ} (π : List (Fin (m + 1))) (j : Fin m) :
    j.castSucc ∈ pathRevToLeftList (m + 1) π ↔
      j.castSucc ∈ pathRevToLeftList (m + 1) (π.filter fun x ↦ decide (x ≠ Fin.last m)) := by
  rw [pathRevToLeftList_def, pathRevToLeftList_def]
  exact foldl_filter_ne_last π ∅ ∅ (fun _ ↦ Iff.rfl) j

/-- Lifting an arrival list `π : List (Fin m)` along `Fin.castLE hmn` commutes with
`pathRevToLeftList`. -/
theorem pathRevToLeftList_map_castLE {m n : ℕ} (hmn : m ≤ n) (π : List (Fin m)) :
    pathRevToLeftList n (π.map (Fin.castLE hmn)) =
      (pathRevToLeftList m π).map (Fin.castLEEmb hmn) := by
  rw [pathRevToLeftList_def, pathRevToLeftList_def]
  suffices h : ∀ S : Finset (Fin m),
      (π.map (Fin.castLE hmn)).foldl (pathRevToLeftStep n) (S.map (Fin.castLEEmb hmn)) =
      (π.foldl (pathRevToLeftStep m) S).map (Fin.castLEEmb hmn) by simpa using h ∅
  induction π with
  | nil => intro S; rfl
  | cons x xs ih =>
    intro S
    simp only [List.map_cons, List.foldl_cons]
    have hstep : pathRevToLeftStep n (S.map (Fin.castLEEmb hmn)) (Fin.castLE hmn x) =
        (pathRevToLeftStep m S x).map (Fin.castLEEmb hmn) := by
      rw [pathRevToLeftStep_def, pathRevToLeftStep_def]
      have hcond : (∃ j ∈ S.map (Fin.castLEEmb hmn), j.val + 1 = (Fin.castLE hmn x).val) ↔
          (∃ j ∈ S, j.val + 1 = x.val) := by
        simp only [Finset.mem_map, Fin.castLEEmb_apply, Fin.val_castLE]
        exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hyx⟩ ↦ ⟨y, hy, hyx⟩,
          fun ⟨y, hy, hyx⟩ ↦ ⟨Fin.castLE hmn y, ⟨y, hy, rfl⟩, hyx⟩⟩
      by_cases h1 : ∃ j ∈ S.map (Fin.castLEEmb hmn), j.val + 1 = (Fin.castLE hmn x).val
      · simp only [h1, hcond.mp h1, ↓reduceIte]
      · have h2 : ¬ ∃ j ∈ S, j.val + 1 = x.val := fun hc ↦ h1 (hcond.mpr hc)
        simp only [h1, h2, ↓reduceIte]
        ext y
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_map, Fin.castLEEmb_apply]
        constructor
        · rintro (rfl | ⟨⟨z, hz, rfl⟩, hzne, hzsucc⟩)
          · exact ⟨x, Or.inl rfl, rfl⟩
          · exact ⟨z, Or.inr ⟨hz, fun h ↦ hzne (by simp [h]), by simpa using hzsucc⟩, rfl⟩
        · rintro ⟨z, rfl | ⟨hz, hzx, hxz⟩, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨z, hz, rfl⟩, fun h ↦ hzx (Fin.castLE_injective hmn h),
              by simpa using hxz⟩
    rw [hstep, ih]

/-- Filtering `a` out of `List.ofFn (p.insertNth a f)` recovers `List.ofFn f` whenever `f`
avoids `a`. -/
theorem filter_ofFn_insertNth {α : Type*} [DecidableEq α] :
    ∀ {m : ℕ} (p : Fin (m + 1)) (a : α) (f : Fin m → α), (∀ j, f j ≠ a) →
      (List.ofFn (p.insertNth a f)).filter (fun x ↦ decide (x ≠ a)) = List.ofFn f
  | 0, p, a, f, _ => by rw [Fin.eq_zero p]; simp
  | m + 1, p, a, f, hf => by
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨q, rfl⟩
    · rw [Fin.insertNth_zero', List.ofFn_succ, Fin.cons_zero]
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      refine List.filter_eq_self.mpr fun x hx ↦ ?_
      rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩
      exact decide_eq_true (hf j)
    · have hcons : f = Fin.cons (f 0) (f ∘ Fin.succ) := (Fin.cons_self_tail f).symm
      conv_lhs =>
        rw [hcons, Fin.insertNth_succ_cons, List.ofFn_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
      rw [List.filter_cons]
      simp only [hf 0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      conv_rhs => rw [List.ofFn_succ]
      exact congrArg (f 0 :: ·) (filter_ofFn_insertNth q a (f ∘ Fin.succ) fun j ↦ hf j.succ)

/-- Permutation on `Fin (m + 1)` obtained by inserting `Fin.last m` at arrival position `p`
into `Fin.castSucc ∘ τ`. -/
noncomputable def insertLastFun (m : ℕ) (p : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (p.insertNth (Fin.last m) (Fin.castSucc ∘ τ)) <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun x y hxy ↦ ?_, rfl⟩
    by_cases hx : x = p <;> by_cases hy : y = p
    · exact hx.trans hy.symm
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hy
      simp only [hx, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
        Function.comp_apply] at hxy
      exact False.elim ((Fin.castSucc_lt_last (τ j)).ne hxy.symm)
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
      simp only [hy, Fin.insertNth_apply_succAbove, Function.comp_apply,
        Fin.insertNth_apply_same] at hxy
      exact False.elim ((Fin.castSucc_lt_last (τ i)).ne hxy)
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hy
      simp only [Fin.insertNth_apply_succAbove, Function.comp_apply] at hxy
      rw [τ.injective (Fin.castSucc_injective m hxy)]

/-- Pointwise evaluation of `insertLastFun`. -/
theorem insertLastFun_apply (m : ℕ) (p : Fin (m + 1)) (τ : Equiv.Perm (Fin m))
    (t : Fin (m + 1)) :
    insertLastFun m p τ t =
      @Fin.insertNth m (fun _ ↦ Fin (m + 1)) p (Fin.last m) (Fin.castSucc ∘ τ) t :=
  Equiv.ofBijective_apply _ _ t

/-- `insertLastFun m p τ` sends `p` to `Fin.last m`. -/
@[simp]
theorem insertLastFun_apply_same (m : ℕ) (p : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    insertLastFun m p τ p = Fin.last m := by
  rw [insertLastFun_apply, Fin.insertNth_apply_same]

/-- `insertLastFun m p τ` sends `p.succAbove s` to `(τ s).castSucc`. -/
@[simp]
theorem insertLastFun_apply_succAbove (m : ℕ) (p : Fin (m + 1)) (τ : Equiv.Perm (Fin m))
    (s : Fin m) :
    insertLastFun m p τ (p.succAbove s) = (τ s).castSucc := by
  rw [insertLastFun_apply, Fin.insertNth_apply_succAbove, Function.comp_apply]

/-- Bijection between `Fin (m + 1) × Equiv.Perm (Fin m)` and `Equiv.Perm (Fin (m + 1))`
inserting the arrival position `p` of `Fin.last m`. -/
noncomputable def insertLastEquiv (m : ℕ) :
    Fin (m + 1) × Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (fun ⟨p, τ⟩ ↦ insertLastFun m p τ) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [Fintype.card_perm, Nat.factorial_succ]⟩
    rintro ⟨p₁, τ₁⟩ ⟨p₂, τ₂⟩ h
    have hp12 : (insertLastFun m p₁ τ₁) p₁ = (insertLastFun m p₂ τ₂) p₁ := congrArg (· p₁) h
    have hp1 : (insertLastFun m p₁ τ₁) p₁ = Fin.last m := insertLastFun_apply_same m p₁ τ₁
    have hp : p₁ = p₂ := by
      by_contra hne
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
      have h2 : (insertLastFun m p₂ τ₂) (p₂.succAbove j) = (τ₂ j).castSucc :=
        insertLastFun_apply_succAbove m p₂ τ₂ j
      rw [hp1, h2] at hp12
      exact (Fin.castSucc_lt_last (τ₂ j)).ne hp12.symm
    subst hp
    have hτ : τ₁ = τ₂ := by
      ext j
      have h' : (insertLastFun m p₁ τ₁) (p₁.succAbove j) =
          (insertLastFun m p₁ τ₂) (p₁.succAbove j) := congrArg (· (p₁.succAbove j)) h
      simp only [insertLastFun_apply_succAbove] at h'
      exact congrArg Fin.val (Fin.castSucc_injective m h')
    simp [hτ]

/-- Application formula for `insertLastEquiv` in terms of `insertLastFun`. -/
theorem insertLastEquiv_apply (m : ℕ) (p : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    insertLastEquiv m (p, τ) = insertLastFun m p τ :=
  Equiv.ofBijective_apply _ _ (p, τ)

/-- Pointwise evaluation of `insertLastEquiv m (p, τ)` via `Fin.insertNth`. -/
theorem insertLastEquiv_apply_insertNth (m : ℕ) (p : Fin (m + 1)) (τ : Equiv.Perm (Fin m))
    (t : Fin (m + 1)) :
    insertLastEquiv m (p, τ) t =
      @Fin.insertNth m (fun _ ↦ Fin (m + 1)) p (Fin.last m) (Fin.castSucc ∘ τ) t := by
  rw [insertLastEquiv_apply, insertLastFun_apply]

/-- `insertLastEquiv m (p, τ)` sends `p` to `Fin.last m`. -/
@[simp]
theorem insertLastEquiv_apply_same (m : ℕ) (p : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    insertLastEquiv m (p, τ) p = Fin.last m := by
  rw [insertLastEquiv_apply, insertLastFun_apply_same]

/-- `insertLastEquiv m (p, τ)` sends `p.succAbove s` to `(τ s).castSucc`. -/
@[simp]
theorem insertLastEquiv_apply_succAbove (m : ℕ) (p : Fin (m + 1)) (τ : Equiv.Perm (Fin m))
    (s : Fin m) :
    insertLastEquiv m (p, τ) (p.succAbove s) = (τ s).castSucc := by
  rw [insertLastEquiv_apply, insertLastFun_apply_succAbove]

private lemma mem_pathRevToLeftFinset_insertLastEquiv {m : ℕ}
    (p : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) (j : Fin m) :
    j.castSucc ∈ pathRevToLeftFinset (insertLastEquiv m (p, τ)) ↔
      j ∈ pathRevToLeftFinset τ := by
  rw [pathRevToLeftFinset_def, pathRevToLeftFinset_def]
  have hof : List.ofFn (insertLastEquiv m (p, τ)) =
      List.ofFn (@Fin.insertNth m (fun _ ↦ Fin (m + 1)) p (Fin.last m) (Fin.castSucc ∘ τ)) :=
    congrArg List.ofFn (funext (insertLastEquiv_apply_insertNth m p τ))
  rw [hof, pathRevToLeftList_drop_last,
    filter_ofFn_insertNth p (Fin.last m) (Fin.castSucc ∘ τ)
      (fun k ↦ (Fin.castSucc_lt_last (τ k)).ne)]
  have hmap : List.ofFn (Fin.castSucc ∘ τ) = (List.ofFn τ).map (Fin.castLE (Nat.le_succ m)) := by
    rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]; rfl
  rw [hmap, pathRevToLeftList_map_castLE]
  simp only [Finset.mem_map, Fin.castLEEmb_apply]
  exact ⟨fun ⟨a, ha, hae⟩ ↦ Fin.ext (by simpa using congrArg Fin.val hae) ▸ ha,
    fun hj ↦ ⟨j, hj, rfl⟩⟩

/-- One-step reduction (`lem:one_step_reduction`): for `1 ≤ i ≤ n - 1`,
`dEntry n i = n * dEntry (n - 1) i`. -/
theorem one_step_reduction {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1) :
    dEntry n i = n * dEntry (n - 1) i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hi2 ⊢
  rw [dEntry_eq_card hi1 (by omega), dEntry_eq_card hi1 hi2]
  let S : Finset (Fin (m + 1) × Equiv.Perm (Fin m)) :=
    Finset.univ.filter fun x ↦ (⟨i - 1, by omega⟩ : Fin m) ∈ pathRevToLeftFinset x.2
  have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) ↦
      (⟨i - 1, by omega⟩ : Fin (m + 1)) ∈ pathRevToLeftFinset σ).card = S.card := by
    refine Finset.card_bij (fun σ _ ↦ (insertLastEquiv m).symm σ) (fun σ hσ ↦ ?_)
      (fun _ _ _ _ h ↦ (insertLastEquiv m).symm.injective h) (fun x hx ↦ ?_)
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      have heq := (insertLastEquiv m).apply_symm_apply σ
      have hcast :
          (⟨i - 1, by omega⟩ : Fin (m + 1)) = (⟨i - 1, by omega⟩ : Fin m).castSucc := rfl
      rwa [← heq, hcast, mem_pathRevToLeftFinset_insertLastEquiv] at hσ
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨insertLastEquiv m x, ?_, (insertLastEquiv m).symm_apply_apply x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hcast :
          (⟨i - 1, by omega⟩ : Fin (m + 1)) = (⟨i - 1, by omega⟩ : Fin m).castSucc := rfl
      rwa [hcast, mem_pathRevToLeftFinset_insertLastEquiv]
  rw [hcard]
  have hS : S = Finset.univ ×ˢ (Finset.univ.filter fun τ : Equiv.Perm (Fin m) ↦
      (⟨i - 1, by omega⟩ : Fin m) ∈ pathRevToLeftFinset τ) := by ext ⟨p, τ⟩; simp [S]
  rw [hS, Finset.card_product, Finset.card_fin]

/-- Iterated one-step reduction (`lem:one_step_reduction`): for `1 ≤ i ≤ n`,
`dEntry n i = Nat.descFactorial n (n - i) * dLastCount i`. -/
theorem one_step_reduction_descFactorial {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n) :
    dEntry n i = Nat.descFactorial n (n - i) * dLastCount i := by
  have hgen : ∀ k : ℕ, dEntry (i + k) i = Nat.descFactorial (i + k) k * dLastCount i := by
    intro k
    induction k with
    | zero => simp [dLastCount_apply]
    | succ k ih =>
      rw [show i + (k + 1) = (i + k) + 1 by omega, one_step_reduction hi1 (by omega)]
      simp only [Nat.add_sub_cancel]
      rw [ih, Nat.succ_descFactorial_succ, Nat.mul_assoc]
  simpa [Nat.add_sub_of_le hi2] using hgen (n - i)

/-- One-step recursion for `DTotal`: `DTotal (n + 1) = (n + 1) * DTotal n + dLastCount (n + 1)`. -/
theorem DTotal_succ (n : ℕ) : DTotal (n + 1) = (n + 1) * DTotal n + dLastCount (n + 1) := by
  rw [DTotal_eq_sum_dEntry, DTotal_eq_sum_dEntry, Finset.sum_Icc_succ_top (by omega),
    dLastCount_apply]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact one_step_reduction (Finset.mem_Icc.mp hi).1 (by have := (Finset.mem_Icc.mp hi).2; omega)

/-! ### Involution Permutations Count (OEIS A000085) -/

private noncomputable def involutions (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ * σ = 1

private def swapPairEmb {m : ℕ} (k : Fin (m + 1)) : Fin m ↪ Fin (m + 2) :=
  ⟨fun z ↦ (k.succAbove z).castSucc, fun _ _ h ↦
    Fin.succAbove_right_injective (Fin.castSucc_injective (m + 1) h)⟩

private lemma swapPairEmb_ne_last {m : ℕ} (k : Fin (m + 1)) (z : Fin m) :
    swapPairEmb k z ≠ Fin.last (m + 1) :=
  (Fin.castSucc_lt_last (k.succAbove z)).ne

private lemma swapPairEmb_ne_castSucc {m : ℕ} (k : Fin (m + 1)) (z : Fin m) :
    swapPairEmb k z ≠ k.castSucc := fun h ↦
  Fin.succAbove_ne k z (Fin.castSucc_injective (m + 1) h)

private lemma notMem_range_swapPairEmb_last {m : ℕ} (k : Fin (m + 1)) :
    Fin.last (m + 1) ∉ Set.range (swapPairEmb k) := by
  rintro ⟨z, hz⟩
  exact swapPairEmb_ne_last k z hz

private lemma notMem_range_swapPairEmb_castSucc {m : ℕ} (k : Fin (m + 1)) :
    k.castSucc ∉ Set.range (swapPairEmb k) := by
  rintro ⟨z, hz⟩
  exact swapPairEmb_ne_castSucc k z hz

private lemma mem_range_swapPairEmb {m : ℕ} {k : Fin (m + 1)} {y : Fin (m + 2)}
    (hy1 : y ≠ Fin.last (m + 1)) (hy2 : y ≠ k.castSucc) :
    y ∈ Set.range (swapPairEmb k) := by
  let y' : Fin (m + 1) := Fin.castLT y (Fin.val_lt_last hy1)
  have hy'ne : y' ≠ k := fun h ↦ hy2 (Fin.ext (by simpa [y'] using congrArg Fin.val h))
  obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hy'ne
  exact ⟨z, Fin.ext (by change (k.succAbove z).val = y.val; rw [hz]; rfl)⟩

private noncomputable def swapPairPerm {m : ℕ} (k : Fin (m + 1)) (ρ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 2)) :=
  Equiv.Perm.viaEmbeddingHom (swapPairEmb k) ρ * Equiv.swap (Fin.last (m + 1)) k.castSucc

private lemma swapPairPerm_last {m : ℕ} (k : Fin (m + 1)) (ρ : Equiv.Perm (Fin m)) :
    swapPairPerm k ρ (Fin.last (m + 1)) = k.castSucc := by
  rw [swapPairPerm, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.Perm.viaEmbeddingHom_apply]
  exact Equiv.Perm.viaEmbedding_apply_of_notMem ρ (swapPairEmb k) k.castSucc
    (notMem_range_swapPairEmb_castSucc k)

private lemma swapPairPerm_castSucc {m : ℕ} (k : Fin (m + 1)) (ρ : Equiv.Perm (Fin m)) :
    swapPairPerm k ρ k.castSucc = Fin.last (m + 1) := by
  rw [swapPairPerm, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
    Equiv.Perm.viaEmbeddingHom_apply]
  exact Equiv.Perm.viaEmbedding_apply_of_notMem ρ (swapPairEmb k) (Fin.last (m + 1))
    (notMem_range_swapPairEmb_last k)

private lemma swapPairPerm_emb {m : ℕ} (k : Fin (m + 1)) (ρ : Equiv.Perm (Fin m)) (z : Fin m) :
    swapPairPerm k ρ (swapPairEmb k z) = swapPairEmb k (ρ z) := by
  rw [swapPairPerm, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (swapPairEmb_ne_last k z) (swapPairEmb_ne_castSucc k z),
    Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply]

private lemma swapPairPerm_injective {m : ℕ} :
    Function.Injective (fun x : Fin (m + 1) × Equiv.Perm (Fin m) ↦ swapPairPerm x.1 x.2) := by
  rintro ⟨k₁, ρ₁⟩ ⟨k₂, ρ₂⟩ h
  have hlast : swapPairPerm k₁ ρ₁ (Fin.last (m + 1)) = swapPairPerm k₂ ρ₂ (Fin.last (m + 1)) :=
    congrArg (· (Fin.last (m + 1))) h
  rw [swapPairPerm_last, swapPairPerm_last] at hlast
  have hk : k₁ = k₂ := Fin.castSucc_injective (m + 1) hlast
  subst hk
  have hρ : ρ₁ = ρ₂ := by
    ext z
    have hz := congrArg (· (swapPairEmb k₁ z)) h
    rw [swapPairPerm_emb, swapPairPerm_emb] at hz
    exact congrArg Fin.val ((swapPairEmb k₁).injective hz)
  exact Prod.ext rfl hρ

private lemma swapPairPerm_isInvolution {m : ℕ} (k : Fin (m + 1)) {ρ : Equiv.Perm (Fin m)}
    (hρ : ρ * ρ = 1) : swapPairPerm k ρ * swapPairPerm k ρ = 1 := by
  ext y
  rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  by_cases hy1 : y = Fin.last (m + 1)
  · subst hy1; rw [swapPairPerm_last, swapPairPerm_castSucc]
  · by_cases hy2 : y = k.castSucc
    · subst hy2; rw [swapPairPerm_castSucc, swapPairPerm_last]
    · obtain ⟨z, rfl⟩ := mem_range_swapPairEmb hy1 hy2
      rw [swapPairPerm_emb, swapPairPerm_emb]
      have hρz : ρ (ρ z) = z := by
        simpa [Equiv.Perm.mul_apply] using congrArg (· z) hρ
      rw [hρz]

private noncomputable def restrictFixedPerm {m : ℕ} (σ : Equiv.Perm (Fin (m + 2)))
    (hlast : σ (Fin.last (m + 1)) = Fin.last (m + 1)) : Equiv.Perm (Fin (m + 1)) :=
  let hlt : ∀ x : Fin (m + 1), (σ (Fin.castSuccEmb x)).val < m + 1 := fun x ↦ by
    have hne : σ (Fin.castSuccEmb x) ≠ Fin.last (m + 1) := by
      intro heq
      exact (Fin.castSucc_lt_last x).ne (σ.injective (heq.trans hlast.symm))
    exact Fin.val_lt_last hne
  let τFun : Fin (m + 1) → Fin (m + 1) := fun x ↦ Fin.castLT (σ (Fin.castSuccEmb x)) (hlt x)
  have hτ_inj : Function.Injective τFun := fun x y hxy ↦
    Fin.castSuccEmb.injective (σ.injective (Fin.ext (by simpa [τFun] using congrArg Fin.val hxy)))
  Equiv.ofBijective τFun ((Nat.bijective_iff_injective_and_card τFun).mpr ⟨hτ_inj, rfl⟩)

private lemma viaEmbedding_restrictFixedPerm {m : ℕ} (σ : Equiv.Perm (Fin (m + 2)))
    (hlast : σ (Fin.last (m + 1)) = Fin.last (m + 1)) :
    Equiv.Perm.viaEmbeddingHom Fin.castSuccEmb (restrictFixedPerm σ hlast) = σ := by
  have hnot : Fin.last (m + 1) ∉ Set.range (Fin.castSuccEmb : Fin (m + 1) ↪ Fin (m + 2)) := by
    rintro ⟨x, hx⟩
    exact (Fin.castSucc_lt_last x).ne hx
  ext y
  rw [Equiv.Perm.viaEmbeddingHom_apply]
  by_cases hy : y = Fin.last (m + 1)
  · subst hy
    rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hnot, hlast]
  · let x : Fin (m + 1) := Fin.castLT y (Fin.val_lt_last hy)
    have hxy : Fin.castSuccEmb x = y := Fin.ext rfl
    rw [← hxy, Equiv.Perm.viaEmbedding_apply]
    apply congrArg Fin.val
    apply Fin.ext
    change (restrictFixedPerm σ hlast x).val = (σ (Fin.castSuccEmb x)).val
    dsimp only [restrictFixedPerm]
    rw [Equiv.ofBijective_apply]
    rfl

private lemma involutions_card_fixed (m : ℕ) :
    ((involutions (m + 2)).filter fun σ ↦ σ (Fin.last (m + 1)) = Fin.last (m + 1)).card =
      (involutions (m + 1)).card := by
  symm
  let emb : Fin (m + 1) ↪ Fin (m + 2) := Fin.castSuccEmb
  have hnot : Fin.last (m + 1) ∉ Set.range emb := by
    rintro ⟨x, hx⟩
    exact (Fin.castSucc_lt_last x).ne hx
  refine Finset.card_bij (fun τ _ ↦ Equiv.Perm.viaEmbeddingHom emb τ) (fun τ hτ ↦ ?_)
    (fun _ _ _ _ h ↦ Equiv.Perm.viaEmbeddingHom_injective emb h) (fun σ hσ ↦ ?_)
  · simp only [involutions, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    refine ⟨?_, ?_⟩
    · rw [← map_mul, hτ, map_one]
    · rw [Equiv.Perm.viaEmbeddingHom_apply]
      exact Equiv.Perm.viaEmbedding_apply_of_notMem τ emb (Fin.last (m + 1)) hnot
  · simp only [involutions, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rcases hσ with ⟨hinv, hlast⟩
    refine ⟨restrictFixedPerm σ hlast, ?_, viaEmbedding_restrictFixedPerm σ hlast⟩
    simp only [involutions, Finset.mem_filter, Finset.mem_univ, true_and]
    apply Equiv.Perm.viaEmbeddingHom_injective emb
    rw [map_mul, map_one, viaEmbedding_restrictFixedPerm σ hlast, hinv]

private lemma moved_partner_image_lt {m : ℕ} (σ : Equiv.Perm (Fin (m + 2)))
    (hinv : σ * σ = 1) (hlast : σ (Fin.last (m + 1)) ≠ Fin.last (m + 1)) (z : Fin m) :
    let k : Fin (m + 1) := Fin.castLT (σ (Fin.last (m + 1))) (Fin.val_lt_last hlast)
    (σ (swapPairEmb k z)).val < m + 1 := by
  intro k
  have hk_eq : k.castSucc = σ (Fin.last (m + 1)) := Fin.ext rfl
  have hσk : σ k.castSucc = Fin.last (m + 1) := by
    rw [hk_eq]
    simpa [Equiv.Perm.mul_apply] using congrArg (· (Fin.last (m + 1))) hinv
  have hne : σ (swapPairEmb k z) ≠ Fin.last (m + 1) := fun heq ↦
    swapPairEmb_ne_castSucc k z (σ.injective (heq.trans hσk.symm))
  exact Fin.val_lt_last hne

private lemma moved_partner_image_ne {m : ℕ} (σ : Equiv.Perm (Fin (m + 2)))
    (hinv : σ * σ = 1) (hlast : σ (Fin.last (m + 1)) ≠ Fin.last (m + 1)) (z : Fin m) :
    let k : Fin (m + 1) := Fin.castLT (σ (Fin.last (m + 1))) (Fin.val_lt_last hlast)
    Fin.castLT (σ (swapPairEmb k z)) (moved_partner_image_lt σ hinv hlast z) ≠ k := by
  intro k heq
  have hk_eq : k.castSucc = σ (Fin.last (m + 1)) := Fin.ext rfl
  have heq' : σ (swapPairEmb k z) = σ (Fin.last (m + 1)) := by
    rw [← hk_eq]
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  exact swapPairEmb_ne_last k z (σ.injective heq')

private noncomputable def movedInnerFun {m : ℕ} (σ : Equiv.Perm (Fin (m + 2)))
    (hinv : σ * σ = 1) (hlast : σ (Fin.last (m + 1)) ≠ Fin.last (m + 1)) (z : Fin m) :
    Fin m :=
  let k : Fin (m + 1) := Fin.castLT (σ (Fin.last (m + 1))) (Fin.val_lt_last hlast)
  (finSuccAboveEquiv k).symm
    ⟨Fin.castLT (σ (swapPairEmb k z)) (moved_partner_image_lt σ hinv hlast z),
      moved_partner_image_ne σ hinv hlast z⟩

private lemma swapPairEmb_movedInnerFun {m : ℕ} (σ : Equiv.Perm (Fin (m + 2)))
    (hinv : σ * σ = 1) (hlast : σ (Fin.last (m + 1)) ≠ Fin.last (m + 1)) (z : Fin m) :
    let k : Fin (m + 1) := Fin.castLT (σ (Fin.last (m + 1))) (Fin.val_lt_last hlast)
    swapPairEmb k (movedInnerFun σ hinv hlast z) = σ (swapPairEmb k z) := by
  intro k
  let target : {x : Fin (m + 1) // x ≠ k} :=
    ⟨Fin.castLT (σ (swapPairEmb k z)) (moved_partner_image_lt σ hinv hlast z),
      moved_partner_image_ne σ hinv hlast z⟩
  have hsucc : (finSuccAboveEquiv k) (movedInnerFun σ hinv hlast z) = target :=
    (finSuccAboveEquiv k).apply_symm_apply target
  rw [finSuccAboveEquiv_apply] at hsucc
  have hval := congrArg (fun u : {x : Fin (m + 1) // x ≠ k} ↦ u.1.val) hsucc
  exact Fin.ext hval

private noncomputable def movedInnerPerm {m : ℕ} (σ : Equiv.Perm (Fin (m + 2)))
    (hinv : σ * σ = 1) (hlast : σ (Fin.last (m + 1)) ≠ Fin.last (m + 1)) :
    Equiv.Perm (Fin m) :=
  let k : Fin (m + 1) := Fin.castLT (σ (Fin.last (m + 1))) (Fin.val_lt_last hlast)
  have hρ_inj : Function.Injective (movedInnerFun σ hinv hlast) := fun z₁ z₂ hz ↦
    (swapPairEmb k).injective (σ.injective (by
      rw [← swapPairEmb_movedInnerFun σ hinv hlast z₁,
        ← swapPairEmb_movedInnerFun σ hinv hlast z₂, hz]))
  Equiv.ofBijective (movedInnerFun σ hinv hlast)
    ((Nat.bijective_iff_injective_and_card (movedInnerFun σ hinv hlast)).mpr ⟨hρ_inj, rfl⟩)

private lemma swapPairPerm_movedInnerPerm {m : ℕ} (σ : Equiv.Perm (Fin (m + 2)))
    (hinv : σ * σ = 1) (hlast : σ (Fin.last (m + 1)) ≠ Fin.last (m + 1)) :
    let k : Fin (m + 1) := Fin.castLT (σ (Fin.last (m + 1))) (Fin.val_lt_last hlast)
    swapPairPerm k (movedInnerPerm σ hinv hlast) = σ := by
  intro k
  have hk_eq : k.castSucc = σ (Fin.last (m + 1)) := Fin.ext rfl
  have hσk : σ k.castSucc = Fin.last (m + 1) := by
    rw [hk_eq]
    simpa [Equiv.Perm.mul_apply] using congrArg (· (Fin.last (m + 1))) hinv
  ext y
  by_cases hy1 : y = Fin.last (m + 1)
  · subst hy1; rw [swapPairPerm_last, hk_eq]
  · by_cases hy2 : y = k.castSucc
    · subst hy2; rw [swapPairPerm_castSucc, hσk]
    · obtain ⟨z, rfl⟩ := mem_range_swapPairEmb hy1 hy2
      rw [swapPairPerm_emb]
      apply congrArg Fin.val
      rw [movedInnerPerm, Equiv.ofBijective_apply]
      exact swapPairEmb_movedInnerFun σ hinv hlast z

private lemma involutions_card_moved (m : ℕ) :
    ((involutions (m + 2)).filter fun σ ↦ ¬ (σ (Fin.last (m + 1)) = Fin.last (m + 1))).card =
      (m + 1) * (involutions m).card := by
  have hbij :
      ((Finset.univ : Finset (Fin (m + 1))) ×ˢ involutions m).card =
        ((involutions (m + 2)).filter
          fun σ ↦ ¬ (σ (Fin.last (m + 1)) = Fin.last (m + 1))).card := by
    refine Finset.card_bij (fun x _ ↦ swapPairPerm x.1 x.2) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ swapPairPerm_injective h) (fun σ hσ ↦ ?_)
    · rcases x with ⟨k, ρ⟩
      simp only [Finset.mem_product, Finset.mem_univ, involutions, Finset.mem_filter,
        true_and] at hx ⊢
      refine ⟨swapPairPerm_isInvolution k hx, ?_⟩
      rw [swapPairPerm_last]
      exact (Fin.castSucc_lt_last k).ne
    · simp only [involutions, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rcases hσ with ⟨hinv, hlast⟩
      let k : Fin (m + 1) := Fin.castLT (σ (Fin.last (m + 1))) (Fin.val_lt_last hlast)
      let ρ : Equiv.Perm (Fin m) := movedInnerPerm σ hinv hlast
      have hperm : swapPairPerm k ρ = σ := swapPairPerm_movedInnerPerm σ hinv hlast
      have hρ_inv : ρ * ρ = 1 := by
        ext z
        apply congrArg Fin.val
        apply (swapPairEmb k).injective
        rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, ← swapPairPerm_emb, ← swapPairPerm_emb,
          hperm]
        simpa [Equiv.Perm.mul_apply] using congrArg (· (swapPairEmb k z)) hinv
      exact ⟨(k, ρ), Finset.mem_product.mpr ⟨Finset.mem_univ k,
        Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, hρ_inv⟩⟩, hperm⟩
  rw [← hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- Combinatorial verification of `involutionSeq` (`arxivmain.tex:294`): for every `n : ℕ`,
`involutionSeq n` equals the number of self-inverse permutations of `Fin n`. -/
theorem involutionPerm_card (n : ℕ) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ * σ = 1).card = involutionSeq n := by
  change (involutions n).card = involutionSeq n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | m
    · have huniv : involutions 0 = Finset.univ := by
        ext σ
        rw [Subsingleton.elim σ 1]
        simp [involutions]
      rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_zero,
        involutionSeq_zero]
    · have huniv : involutions 1 = Finset.univ := by
        ext σ
        rw [Subsingleton.elim σ 1]
        simp [involutions]
      rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_one,
        involutionSeq_one]
    · have hpart := Finset.card_filter_add_card_filter_not
        (s := involutions (m + 2)) (p := fun σ ↦ σ (Fin.last (m + 1)) = Fin.last (m + 1))
      rw [← hpart, involutions_card_fixed, involutions_card_moved, ih (m + 1) (by omega),
        ih m (by omega), involutionSeq_add_two]

end Papers.arxiv_2608_10376
