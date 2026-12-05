module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirban Banerjee, Abisek Dewan, Rajiv
   Mishra, "Even-Intersecting Families of Permutations", arXiv:2609.21645,
   https://arxiv.org/abs/2609.21645. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2609_21645.Defs

import PaperLib.Combinatorics.BlockDesign.SingerDifferenceSet
import Mathlib.Data.Finset.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Explicit Lower-Bound Constructions for Odd n

Formalization of the two explicit constructions and lower bounds on `M(n)` for odd `n` from
*Even-Intersecting Families of Permutations* (`arXiv:2609.21645`), using canonical `List.formPerm`,
`ZMod`, and `PaperLib` Singer difference-set API (`Finset.exists_singer_shift_inter_eq_one` and
`Finset.IsDifferenceSet.card_inter_image_add_right`).

## Main declarations

* `Papers.arxiv_2609_21645.oddCycleOverlapCycleLeft`,
  `Papers.arxiv_2609_21645.oddCycleOverlapCycleRight`,
  `Papers.arxiv_2609_21645.oddCycleOverlapFamily`,
  `Papers.arxiv_2609_21645.card_oddCycleOverlapFamily`,
  `Papers.arxiv_2609_21645.isEvenIntersecting_oddCycleOverlapFamily`.
* `Papers.arxiv_2609_21645.loose_lower_bound`,
  `Papers.arxiv_2609_21645.loose_lower_bound_mod_four_eq_one`,
  `Papers.arxiv_2609_21645.loose_lower_bound_mod_four_eq_three`,
  `Papers.arxiv_2609_21645.loose_lower_bound_real`.
* `Papers.arxiv_2609_21645.diffSetEquiv`,
  `Papers.arxiv_2609_21645.diffSetCycleLeft`,
  `Papers.arxiv_2609_21645.diffSetCycleRight`,
  `Papers.arxiv_2609_21645.diffSetCycleFamily`,
  `Papers.arxiv_2609_21645.card_diffSetCycleFamily`,
  `Papers.arxiv_2609_21645.isEvenIntersecting_diffSetCycleFamily`.
* `Papers.arxiv_2609_21645.example_singerThirteen_evenIntersecting`,
  `Papers.arxiv_2609_21645.le_maxEvenIntersecting_seventeen`,
  `Papers.arxiv_2609_21645.comparison_oddCycleOverlap_seventeen`.
* `Papers.arxiv_2609_21645.singerSet_exists`.
* `Papers.arxiv_2609_21645.tight_lower_bound_nat`,
  `Papers.arxiv_2609_21645.tight_lower_bound`,
  `Papers.arxiv_2609_21645.tight_lower_bound_error_le`,
  `Papers.arxiv_2609_21645.tight_lower_bound_sub_sq`.

## Source correspondence

Corresponds to `main.tex`:
- Construction 1 (`L1328-L1351`): `oddCycleOverlapCycleLeft`, `oddCycleOverlapCycleRight`,
  `oddCycleOverlapFamily`, `card_oddCycleOverlapFamily`,
  `isEvenIntersecting_oddCycleOverlapFamily`.
- `\label{Thm:loose lower bound}` (`L246-L257`, `L1353-L1355`): `loose_lower_bound`,
  `loose_lower_bound_mod_four_eq_one`, `loose_lower_bound_mod_four_eq_three`,
  `loose_lower_bound_real`.
- Construction 2 (`L1361-L1376`): `diffSetEquiv`, `diffSetCycleLeft`, `diffSetCycleRight`,
  `diffSetCycleFamily`, `card_diffSetCycleFamily`, `isEvenIntersecting_diffSetCycleFamily`.
- Example (`L1378-L1382`): `example_singerThirteen_evenIntersecting`,
  `le_maxEvenIntersecting_seventeen`, `comparison_oddCycleOverlap_seventeen`.
- `\label{lem:SingerSet}` (`L1386-L1389`): `singerSet_exists`.
- `\label{Thm:tight lower bound}` (`L259-L264`, `L1390-L1396`): `tight_lower_bound_nat`,
  `tight_lower_bound`, `tight_lower_bound_error_le`, `tight_lower_bound_sub_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21645

open Finset Equiv

/-! ### General Cycle and Conjugation Helpers -/

section Helpers

private lemma formPerm_pow_apply_of_notMem {α : Type*} [DecidableEq α] {l : List α} {x : α}
    (hx : x ∉ l) : ∀ k : ℕ, (l.formPerm ^ k) x = x
  | 0 => rfl
  | k + 1 => by
    rw [pow_succ', Perm.mul_apply, formPerm_pow_apply_of_notMem hx k,
      List.formPerm_apply_of_notMem hx]

private lemma formPerm_pow_apply_mem {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    {x : α} (hx : x ∈ l) (k : ℕ) : (l.formPerm ^ k) x ∈ l := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [List.formPerm_pow_apply_getElem l hl k i hi]
  exact List.getElem_mem _

private lemma add_mod_eq_add_mod_imp_eq {m i a b : ℕ} (ha : a < m) (hb : b < m)
    (h : (i + a) % m = (i + b) % m) : a = b := by
  wlog hab : a ≤ b
  · exact (this hb ha h.symm (le_of_not_ge hab)).symm
  have hmod : i + a ≡ i + b [MOD m] := h
  have hsub : m ∣ (i + b) - (i + a) := (Nat.modEq_iff_dvd' (by omega)).mp hmod
  rw [show i + b - (i + a) = b - a by omega] at hsub
  rcases hsub with ⟨q, hq⟩
  rcases q with _ | q
  · omega
  · have : m * (q + 1) ≥ m := Nat.le_mul_of_pos_right m (Nat.succ_pos q)
    omega

private lemma formPerm_pow_injOn_mem {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    {x : α} (hx : x ∈ l) {a b : ℕ} (ha : a < l.length) (hb : b < l.length)
    (hab : (l.formPerm ^ a) x = (l.formPerm ^ b) x) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [List.formPerm_pow_apply_getElem l hl a i hi,
    List.formPerm_pow_apply_getElem l hl b i hi, hl.getElem_inj_iff] at hab
  exact add_mod_eq_add_mod_imp_eq ha hb hab

private lemma formPerm_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (l : List α) (e : α ≃ β) : (l.map e).formPerm = Equiv.permCongr e l.formPerm := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Equiv.permCongr_apply, e.symm_apply_apply]
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b t =>
      simp only [List.map_cons, List.formPerm_cons_cons, Perm.mul_apply]
      rw [← List.map_cons (f := e), ih x]
      simp only [Equiv.swap_apply_def]
      split_ifs <;> simp_all [e.injective.eq_iff]

private lemma permCongr_mul {α β : Type*} (e : α ≃ β) (σ τ : Perm α) :
    Equiv.permCongr e (σ * τ) = Equiv.permCongr e σ * Equiv.permCongr e τ := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp [Equiv.permCongr_apply]

private lemma permCongr_inv {α β : Type*} (e : α ≃ β) (σ : Perm α) :
    Equiv.permCongr e σ⁻¹ = (Equiv.permCongr e σ)⁻¹ := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  apply (Equiv.permCongr e σ).injective
  simp [Equiv.permCongr_apply]

private lemma permCongr_pow {α β : Type*} (e : α ≃ β) (σ : Perm α) (n : ℕ) :
    Equiv.permCongr e (σ ^ n) = Equiv.permCongr e σ ^ n := by
  induction n with
  | zero =>
    ext y
    simp [Equiv.permCongr_apply]
  | succ n ih => rw [pow_succ, pow_succ, permCongr_mul, ih]

private lemma card_permInter_permCongr {m n : ℕ} (e : Fin m ≃ Fin n)
    (σ π : Perm (Fin m)) :
    #(permInter (Equiv.permCongr e σ) (Equiv.permCongr e π)) = #(permInter σ π) := by
  refine Finset.card_bij (fun y _ ↦ e.symm y) ?_ ?_ ?_
  · intro y hy
    rw [mem_permInter_iff, Equiv.permCongr_apply, Equiv.permCongr_apply,
      e.apply_eq_iff_eq] at hy
    exact mem_permInter_iff.mpr hy
  · intro y₁ _ y₂ _ h
    exact e.symm.injective h
  · intro x hx
    rw [mem_permInter_iff] at hx
    refine ⟨e x, mem_permInter_iff.mpr ?_, e.symm_apply_apply x⟩
    simp [Equiv.permCongr_apply, hx]

private lemma isEvenIntersecting_image_permCongr {m n : ℕ} (e : Fin m ≃ Fin n)
    {F : Finset (Perm (Fin m))} (hF : IsEvenIntersecting F) :
    IsEvenIntersecting (F.image (Equiv.permCongr e)) := by
  rw [isEvenIntersecting_iff]
  rintro _ hσ _ hτ hne
  rcases Finset.mem_image.mp hσ with ⟨σ, hσF, rfl⟩
  rcases Finset.mem_image.mp hτ with ⟨τ, hτF, rfl⟩
  have hne' : σ ≠ τ := fun h ↦ hne (congrArg (Equiv.permCongr e) h)
  rw [card_permInter_permCongr]
  exact (isEvenIntersecting_iff.mp hF) σ hσF τ hτF hne'

private lemma card_fixedPoints_permCongr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (σ : Perm α) :
    Fintype.card (Function.fixedPoints (Equiv.permCongr e σ)) =
      Fintype.card (Function.fixedPoints σ) := by
  refine Fintype.card_congr
    { toFun := fun y ↦ ⟨e.symm y.1, by
        have hy := y.2
        rw [Function.mem_fixedPoints_iff, Equiv.permCongr_apply] at hy
        rw [Function.mem_fixedPoints_iff]
        exact e.injective (hy.trans (e.apply_symm_apply y.1).symm)⟩
      invFun := fun x ↦ ⟨e x.1, by
        have hx := x.2
        rw [Function.mem_fixedPoints_iff] at hx ⊢
        simp [Equiv.permCongr_apply, hx]⟩
      left_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      right_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1) }

end Helpers

/-! ### Construction 1: Two Overlapping Odd Cycles and Loose Lower Bound -/

section OddCycleOverlap

private def leftCycleList {n : ℕ} (r s : ℕ) (hs : 0 < s) (h : n = r + s - 1) : List (Fin n) :=
  List.ofFn fun i : Fin r ↦ ⟨i.1, by omega⟩

private def rightCycleList {n : ℕ} (r s : ℕ) (hr : 0 < r) (h : n = r + s - 1) : List (Fin n) :=
  List.ofFn fun j : Fin s ↦ ⟨r - 1 + j.1, by omega⟩

private lemma nodup_leftCycleList {n : ℕ} (r s : ℕ) (hs : 0 < s) (h : n = r + s - 1) :
    (leftCycleList r s hs h).Nodup := by
  rw [leftCycleList, List.nodup_ofFn]
  intro a b hab
  exact Fin.ext (Fin.mk.inj hab)

private lemma nodup_rightCycleList {n : ℕ} (r s : ℕ) (hr : 0 < r) (h : n = r + s - 1) :
    (rightCycleList r s hr h).Nodup := by
  rw [rightCycleList, List.nodup_ofFn]
  intro a b hab
  have hval := Fin.mk.inj hab
  exact Fin.ext (by omega)

private lemma mem_leftCycleList_iff {n : ℕ} (r s : ℕ) (hs : 0 < s) (h : n = r + s - 1)
    (x : Fin n) : x ∈ leftCycleList r s hs h ↔ x.1 < r := by
  rw [leftCycleList, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact i.2
  · intro hx
    exact ⟨⟨x.1, hx⟩, Fin.ext rfl⟩

private lemma mem_rightCycleList_iff {n : ℕ} (r s : ℕ) (hr : 0 < r) (h : n = r + s - 1)
    (x : Fin n) : x ∈ rightCycleList r s hr h ↔ r - 1 ≤ x.1 := by
  rw [rightCycleList, List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩
    exact Nat.le_add_right _ _
  · intro hx
    refine ⟨⟨x.1 - (r - 1), by omega⟩, Fin.ext ?_⟩
    dsimp
    omega

/-- The `r`-cycle `(0, 1, ..., r - 1)` in `Perm (Fin n)` where `n = r + s - 1` and `0 < s`. -/
def oddCycleOverlapCycleLeft {n : ℕ} (r s : ℕ) (hs : 0 < s) (h : n = r + s - 1) :
    Perm (Fin n) :=
  (List.ofFn fun i : Fin r ↦ (⟨i.1, by omega⟩ : Fin n)).formPerm

/-- Definitional unfolding of `oddCycleOverlapCycleLeft`. -/
theorem oddCycleOverlapCycleLeft_def {n : ℕ} (r s : ℕ) (hs : 0 < s) (h : n = r + s - 1) :
    oddCycleOverlapCycleLeft r s hs h =
      (List.ofFn fun i : Fin r ↦ (⟨i.1, by omega⟩ : Fin n)).formPerm := (rfl)

private lemma oddCycleOverlapCycleLeft_eq_formPerm {n : ℕ} (r s : ℕ) (hs : 0 < s)
    (h : n = r + s - 1) :
    oddCycleOverlapCycleLeft r s hs h = (leftCycleList r s hs h).formPerm := (rfl)

/-- The `s`-cycle `(r - 1, r, ..., n - 1)` in `Perm (Fin n)` where `n = r + s - 1` and
`0 < r`. -/
def oddCycleOverlapCycleRight {n : ℕ} (r s : ℕ) (hr : 0 < r) (h : n = r + s - 1) :
    Perm (Fin n) :=
  (List.ofFn fun j : Fin s ↦ (⟨r - 1 + j.1, by omega⟩ : Fin n)).formPerm

/-- Definitional unfolding of `oddCycleOverlapCycleRight`. -/
theorem oddCycleOverlapCycleRight_def {n : ℕ} (r s : ℕ) (hr : 0 < r) (h : n = r + s - 1) :
    oddCycleOverlapCycleRight r s hr h =
      (List.ofFn fun j : Fin s ↦ (⟨r - 1 + j.1, by omega⟩ : Fin n)).formPerm := (rfl)

private lemma oddCycleOverlapCycleRight_eq_formPerm {n : ℕ} (r s : ℕ) (hr : 0 < r)
    (h : n = r + s - 1) :
    oddCycleOverlapCycleRight r s hr h = (rightCycleList r s hr h).formPerm := (rfl)

/-- The family `{β ^ j * α ^ i : 0 ≤ i < r, 0 ≤ j < s}` in `Perm (Fin (r + s - 1))`
generated by two cycles overlapping at the single point `r - 1`. -/
def oddCycleOverlapFamily (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    Finset (Perm (Fin (r + s - 1))) :=
  (Finset.range r ×ˢ Finset.range s).image fun p ↦
    oddCycleOverlapCycleRight r s hr rfl ^ p.2 * oddCycleOverlapCycleLeft r s hs rfl ^ p.1

/-- Definitional unfolding of `oddCycleOverlapFamily`. -/
theorem oddCycleOverlapFamily_def (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    oddCycleOverlapFamily r s hr hs =
      (Finset.range r ×ˢ Finset.range s).image fun p ↦
        oddCycleOverlapCycleRight r s hr rfl ^ p.2 *
          oddCycleOverlapCycleLeft r s hs rfl ^ p.1 := (rfl)

/-- Case 1 of the two-cycle overlap intersection: for `i = i'` and `0 ≤ j, j' < s` with
`j ≠ j'`, `β ^ j * α ^ i` and `β ^ j' * α ^ i` agree at `r - 1` positions. -/
theorem card_permInter_oddCycleOverlap_eq_left_sub_one {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (i : ℕ) {j j' : ℕ} (hj : j < s) (hj' : j' < s) (hne : j ≠ j') :
    #(permInter
      (oddCycleOverlapCycleRight r s hr rfl ^ j * oddCycleOverlapCycleLeft r s hs rfl ^ i)
      (oddCycleOverlapCycleRight r s hr rfl ^ j' * oddCycleOverlapCycleLeft r s hs rfl ^ i)) =
      r - 1 := by
  set α := oddCycleOverlapCycleLeft r s hs rfl
  set β := oddCycleOverlapCycleRight r s hr rfl
  have hβ : β = (rightCycleList r s hr rfl).formPerm := rfl
  have hnodupR := nodup_rightCycleList r s hr rfl
  have hlenR : (rightCycleList r s hr rfl).length = s := by simp [rightCycleList]
  have hmem : ∀ x : Fin (r + s - 1),
      x ∈ permInter (β ^ j * α ^ i) (β ^ j' * α ^ i) ↔ ((α ^ i) x).1 < r - 1 := by
    intro x
    rw [mem_permInter_iff, Perm.mul_apply, Perm.mul_apply]
    by_cases hy : ((α ^ i) x).1 < r - 1
    · have hyR : (α ^ i) x ∉ rightCycleList r s hr rfl := by
        rw [mem_rightCycleList_iff]
        omega
      simp only [hy, iff_true]
      rw [hβ, formPerm_pow_apply_of_notMem hyR j, formPerm_pow_apply_of_notMem hyR j']
    · have hyR : (α ^ i) x ∈ rightCycleList r s hr rfl := by
        rw [mem_rightCycleList_iff]
        omega
      simp only [hy, iff_false]
      intro heq
      rw [hβ] at heq
      rw [← hlenR] at hj hj'
      exact hne (formPerm_pow_injOn_mem hnodupR hyR hj hj' heq)
  have hcard1 :
      #(permInter (β ^ j * α ^ i) (β ^ j' * α ^ i)) =
        #(Finset.univ.filter fun y : Fin (r + s - 1) ↦ y.1 < r - 1) := by
    refine Finset.card_bij (fun x _ ↦ (α ^ i) x) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem x).mp hx⟩
    · intro x₁ _ x₂ _ h
      exact (α ^ i).injective h
    · intro y hy
      refine ⟨(α ^ i)⁻¹ y, (hmem _).mpr ?_, by simp⟩
      simpa using (Finset.mem_filter.mp hy).2
  rw [hcard1]
  conv_rhs => rw [← Fintype.card_fin (r - 1), ← Finset.card_univ]
  refine Finset.card_bij (fun (y : Fin (r + s - 1)) hy ↦
    (⟨y.1, (Finset.mem_filter.mp hy).2⟩ : Fin (r - 1))) ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro y₁ _ y₂ _ h
    exact Fin.ext (Fin.mk.inj h)
  · intro k _
    refine ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Fin.ext rfl⟩

/-- Case 2 of the two-cycle overlap intersection: for `0 ≤ i, i' < r` with `i ≠ i'` and
`j = j'`, `β ^ j * α ^ i` and `β ^ j * α ^ i'` agree at `s - 1` positions. -/
theorem card_permInter_oddCycleOverlap_eq_right_sub_one {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    {i i' : ℕ} (hi : i < r) (hi' : i' < r) (hne : i ≠ i') (j : ℕ) :
    #(permInter
      (oddCycleOverlapCycleRight r s hr rfl ^ j * oddCycleOverlapCycleLeft r s hs rfl ^ i)
      (oddCycleOverlapCycleRight r s hr rfl ^ j * oddCycleOverlapCycleLeft r s hs rfl ^ i')) =
      s - 1 := by
  set α := oddCycleOverlapCycleLeft r s hs rfl
  set β := oddCycleOverlapCycleRight r s hr rfl
  have hα : α = (leftCycleList r s hs rfl).formPerm := rfl
  have hnodupL := nodup_leftCycleList r s hs rfl
  have hlenL : (leftCycleList r s hs rfl).length = r := by simp [leftCycleList]
  have heq_filter :
      permInter (β ^ j * α ^ i) (β ^ j * α ^ i') =
        Finset.univ.filter fun x : Fin (r + s - 1) ↦ r ≤ x.1 := by
    ext x
    simp only [mem_permInter_iff, Finset.mem_filter, Finset.mem_univ, true_and, Perm.mul_apply,
      (β ^ j).injective.eq_iff]
    by_cases hx : r ≤ x.1
    · have hxL : x ∉ leftCycleList r s hs rfl := by
        rw [mem_leftCycleList_iff]
        omega
      simp only [hx, iff_true]
      rw [hα, formPerm_pow_apply_of_notMem hxL i, formPerm_pow_apply_of_notMem hxL i']
    · have hxL : x ∈ leftCycleList r s hs rfl := by
        rw [mem_leftCycleList_iff]
        omega
      simp only [hx, iff_false]
      intro heq
      rw [hα] at heq
      rw [← hlenL] at hi hi'
      exact hne (formPerm_pow_injOn_mem hnodupL hxL hi hi' heq)
  rw [heq_filter]
  conv_rhs => rw [← Fintype.card_fin (s - 1), ← Finset.card_univ]
  refine Finset.card_bij (fun (x : Fin (r + s - 1)) hx ↦ (⟨x.1 - r, by
    have := x.2
    have := (Finset.mem_filter.mp hx).2
    omega⟩ : Fin (s - 1))) ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro x₁ hx₁ x₂ hx₂ h
    have h1 := (Finset.mem_filter.mp hx₁).2
    have h2 := (Finset.mem_filter.mp hx₂).2
    have hv := Fin.mk.inj h
    exact Fin.ext (by omega)
  · intro k _
    refine ⟨⟨r + k.1, by have := k.2; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right r k.1⟩,
      Fin.ext (by dsimp; omega)⟩

/-- Case 3 of the two-cycle overlap intersection: for `0 ≤ i, i' < r` with `i ≠ i'` and
`0 ≤ j, j' < s` with `j ≠ j'`, `β ^ j * α ^ i` and `β ^ j' * α ^ i'` have empty intersection. -/
theorem card_permInter_oddCycleOverlap_eq_zero {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    {i i' j j' : ℕ} (hi : i < r) (hi' : i' < r) (hj : j < s) (hj' : j' < s)
    (hneI : i ≠ i') (hneJ : j ≠ j') :
    #(permInter
      (oddCycleOverlapCycleRight r s hr rfl ^ j * oddCycleOverlapCycleLeft r s hs rfl ^ i)
      (oddCycleOverlapCycleRight r s hr rfl ^ j' * oddCycleOverlapCycleLeft r s hs rfl ^ i')) =
      0 := by
  set α := oddCycleOverlapCycleLeft r s hs rfl
  set β := oddCycleOverlapCycleRight r s hr rfl
  have hα : α = (leftCycleList r s hs rfl).formPerm := rfl
  have hβ : β = (rightCycleList r s hr rfl).formPerm := rfl
  have hnodupL := nodup_leftCycleList r s hs rfl
  have hlenL : (leftCycleList r s hs rfl).length = r := by simp [leftCycleList]
  have hnodupR := nodup_rightCycleList r s hr rfl
  have hlenR : (rightCycleList r s hr rfl).length = s := by simp [rightCycleList]
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_permInter_iff, Perm.mul_apply, Perm.mul_apply] at hx
  by_cases hxr : r ≤ x.1
  · have hxL : x ∉ leftCycleList r s hs rfl := by
      rw [mem_leftCycleList_iff]
      omega
    have hxR : x ∈ rightCycleList r s hr rfl := by
      rw [mem_rightCycleList_iff]
      omega
    rw [hα, formPerm_pow_apply_of_notMem hxL i, formPerm_pow_apply_of_notMem hxL i', hβ] at hx
    rw [← hlenR] at hj hj'
    exact hneJ (formPerm_pow_injOn_mem hnodupR hxR hj hj' hx)
  · have hxL : x ∈ leftCycleList r s hs rfl := by
      rw [mem_leftCycleList_iff]
      omega
    have hαne : (α ^ i) x ≠ (α ^ i') x := by
      intro heq
      rw [hα] at heq
      rw [← hlenL] at hi hi'
      exact hneI (formPerm_pow_injOn_mem hnodupL hxL hi hi' heq)
    have hαi_lt : ((α ^ i) x).1 < r := (mem_leftCycleList_iff r s hs rfl _).mp
      (by rw [hα]; exact formPerm_pow_apply_mem hnodupL hxL i)
    have hαi'_lt : ((α ^ i') x).1 < r := (mem_leftCycleList_iff r s hs rfl _).mp
      (by rw [hα]; exact formPerm_pow_apply_mem hnodupL hxL i')
    by_cases h1 : ((α ^ i) x).1 < r - 1 <;> by_cases h2 : ((α ^ i') x).1 < r - 1
    · have hR1 : (α ^ i) x ∉ rightCycleList r s hr rfl := by
        rw [mem_rightCycleList_iff]; omega
      have hR2 : (α ^ i') x ∉ rightCycleList r s hr rfl := by
        rw [mem_rightCycleList_iff]; omega
      rw [hβ, formPerm_pow_apply_of_notMem hR1 j, formPerm_pow_apply_of_notMem hR2 j'] at hx
      exact hαne hx
    · have hR1 : (α ^ i) x ∉ rightCycleList r s hr rfl := by
        rw [mem_rightCycleList_iff]; omega
      have hR2 : (α ^ i') x ∈ rightCycleList r s hr rfl := by
        rw [mem_rightCycleList_iff]; omega
      rw [hβ, formPerm_pow_apply_of_notMem hR1 j] at hx
      have hmem2 : (β ^ j') ((α ^ i') x) ∈ rightCycleList r s hr rfl := by
        rw [hβ]
        exact formPerm_pow_apply_mem hnodupR hR2 j'
      rw [hβ, ← hx, mem_rightCycleList_iff] at hmem2
      omega
    · have hR1 : (α ^ i) x ∈ rightCycleList r s hr rfl := by
        rw [mem_rightCycleList_iff]; omega
      have hR2 : (α ^ i') x ∉ rightCycleList r s hr rfl := by
        rw [mem_rightCycleList_iff]; omega
      rw [hβ, formPerm_pow_apply_of_notMem hR2 j'] at hx
      have hmem1 : (β ^ j) ((α ^ i) x) ∈ rightCycleList r s hr rfl := by
        rw [hβ]
        exact formPerm_pow_apply_mem hnodupR hR1 j
      rw [hβ, hx, mem_rightCycleList_iff] at hmem1
      omega
    · exact hαne (Fin.ext (by omega))

/-- For `0 < r` and `0 < s`, `oddCycleOverlapFamily r s hr hs` has cardinality `r * s`. -/
theorem card_oddCycleOverlapFamily (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    #(oddCycleOverlapFamily r s hr hs) = r * s := by
  rw [oddCycleOverlapFamily_def, Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_range, Finset.card_range]
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hij hij'
    dsimp only at heq
    have hfull :
        #(permInter
          (oddCycleOverlapCycleRight r s hr rfl ^ j * oddCycleOverlapCycleLeft r s hs rfl ^ i)
          (oddCycleOverlapCycleRight r s hr rfl ^ j' *
            oddCycleOverlapCycleLeft r s hs rfl ^ i')) =
          r + s - 1 := by
      rw [heq]
      have hsub : permInter
          (oddCycleOverlapCycleRight r s hr rfl ^ j' * oddCycleOverlapCycleLeft r s hs rfl ^ i')
          (oddCycleOverlapCycleRight r s hr rfl ^ j' *
            oddCycleOverlapCycleLeft r s hs rfl ^ i') = Finset.univ := by
        ext x; simp [mem_permInter_iff]
      rw [hsub, Finset.card_univ, Fintype.card_fin]
    by_cases hi_eq : i = i' <;> by_cases hj_eq : j = j'
    · exact Prod.ext hi_eq hj_eq
    · rw [hi_eq, card_permInter_oddCycleOverlap_eq_left_sub_one hr hs i' hij.2 hij'.2 hj_eq]
        at hfull
      omega
    · rw [hj_eq, card_permInter_oddCycleOverlap_eq_right_sub_one hr hs hij.1 hij'.1 hi_eq j']
        at hfull
      omega
    · rw [card_permInter_oddCycleOverlap_eq_zero hr hs hij.1 hij'.1 hij.2 hij'.2 hi_eq hj_eq]
        at hfull
      omega

/-- When `r` and `s` are both odd, `oddCycleOverlapFamily r s hr hs` is even-intersecting. -/
theorem isEvenIntersecting_oddCycleOverlapFamily {r s : ℕ} (hr : Odd r) (hs : Odd s) :
    IsEvenIntersecting (oddCycleOverlapFamily r s hr.pos hs.pos) := by
  rw [isEvenIntersecting_iff]
  intro σ hσ τ hτ hne
  rw [oddCycleOverlapFamily_def] at hσ hτ
  rcases Finset.mem_image.mp hσ with ⟨⟨i, j⟩, hij, rfl⟩
  rcases Finset.mem_image.mp hτ with ⟨⟨i', j'⟩, hij', rfl⟩
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij hij'
  by_cases hi_eq : i = i'
  · have hj_ne : j ≠ j' := by
      intro hj_eq
      apply hne
      rw [hi_eq, hj_eq]
    rw [hi_eq, card_permInter_oddCycleOverlap_eq_left_sub_one hr.pos hs.pos i' hij.2 hij'.2 hj_ne]
    exact hr.tsub_odd odd_one
  · by_cases hj_eq : j = j'
    · rw [hj_eq,
        card_permInter_oddCycleOverlap_eq_right_sub_one hr.pos hs.pos hij.1 hij'.1 hi_eq j']
      exact hs.tsub_odd odd_one
    · rw [card_permInter_oddCycleOverlap_eq_zero hr.pos hs.pos hij.1 hij'.1 hij.2 hij'.2 hi_eq
        hj_eq]
      exact Even.zero

private theorem card_le_maxEvenIntersecting_of_odd_add {n r s : ℕ} (hr : Odd r) (hs : Odd s)
    (hn : r + s - 1 = n) : r * s ≤ maxEvenIntersecting n := by
  let F := (oddCycleOverlapFamily r s hr.pos hs.pos).image
    (Equiv.permCongr (finCongr hn))
  have hF : IsEvenIntersecting F :=
    isEvenIntersecting_image_permCongr (finCongr hn)
      (isEvenIntersecting_oddCycleOverlapFamily hr hs)
  have hcard : #F = r * s := by
    rw [Finset.card_image_of_injective _ (Equiv.permCongr (finCongr hn)).injective,
      card_oddCycleOverlapFamily r s hr.pos hs.pos]
  rw [← hcard]
  exact card_le_maxEvenIntersecting_of_isEvenIntersecting hF

/-- Lower bound for `M(n)` when `n ≡ 1 [MOD 4]`: `M(n) ≥ (n + 1) ^ 2 / 4`. -/
theorem loose_lower_bound_mod_four_eq_one {n : ℕ} (hmod : n % 4 = 1) :
    (n + 1) ^ 2 / 4 ≤ maxEvenIntersecting n := by
  set k := n / 4
  have hk : n = 4 * k + 1 := by omega
  have hodd : Odd (2 * k + 1) := ⟨k, by omega⟩
  have hle : (2 * k + 1) * (2 * k + 1) ≤ maxEvenIntersecting n :=
    card_le_maxEvenIntersecting_of_odd_add hodd hodd (by omega)
  have hdiv : (n + 1) ^ 2 / 4 = (2 * k + 1) * (2 * k + 1) := by
    rw [hk, show 4 * k + 1 + 1 = 2 * (2 * k + 1) by omega,
      show (2 * (2 * k + 1)) ^ 2 = 4 * ((2 * k + 1) * (2 * k + 1)) by ring,
      Nat.mul_div_right _ (by omega)]
  rwa [hdiv]

/-- Lower bound for `M(n)` when `n ≡ 3 [MOD 4]`: `M(n) ≥ (n + 1) ^ 2 / 4 - 1`. -/
theorem loose_lower_bound_mod_four_eq_three {n : ℕ} (hmod : n % 4 = 3) :
    (n + 1) ^ 2 / 4 - 1 ≤ maxEvenIntersecting n := by
  set k := n / 4
  have hk : n = 4 * k + 3 := by omega
  have hr : Odd (2 * k + 1) := ⟨k, by omega⟩
  have hs : Odd (2 * k + 3) := ⟨k + 1, by omega⟩
  have hle : (2 * k + 1) * (2 * k + 3) ≤ maxEvenIntersecting n :=
    card_le_maxEvenIntersecting_of_odd_add hr hs (by omega)
  have hdiv : (n + 1) ^ 2 / 4 - 1 = (2 * k + 1) * (2 * k + 3) := by
    rw [hk, show 4 * k + 3 + 1 = 2 * (2 * k + 2) by omega,
      show (2 * (2 * k + 2)) ^ 2 = 4 * ((2 * k + 2) ^ 2) by ring,
      Nat.mul_div_right _ (by omega)]
    have : (2 * k + 2) ^ 2 = (2 * k + 1) * (2 * k + 3) + 1 := by ring
    omega
  rwa [hdiv]

/-- Loose lower bound for `M(n)` for every odd `n`:
`(n + 1) ^ 2 / 4` when `n ≡ 1 [MOD 4]`, and `(n + 1) ^ 2 / 4 - 1` when `n ≡ 3 [MOD 4]`. -/
theorem loose_lower_bound {n : ℕ} (hn : Odd n) :
    (if n % 4 = 1 then (n + 1) ^ 2 / 4 else (n + 1) ^ 2 / 4 - 1) ≤ maxEvenIntersecting n := by
  rcases Nat.odd_iff.mp hn with hmod2
  have hmod4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases hmod4 with h1 | h3
  · simp [h1, loose_lower_bound_mod_four_eq_one h1]
  · simp [h3, loose_lower_bound_mod_four_eq_three h3]

/-- Real-valued lower bound `M(n) ≥ n ^ 2 / 4` for every odd `n`. -/
theorem loose_lower_bound_real {n : ℕ} (hn : Odd n) :
    (n : ℝ) ^ 2 / 4 ≤ (maxEvenIntersecting n : ℝ) := by
  have hnat := loose_lower_bound hn
  rcases Nat.odd_iff.mp hn with hmod2
  have hmod4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases hmod4 with h1 | h3
  · have hle : (n + 1) ^ 2 / 4 ≤ maxEvenIntersecting n := by simpa [h1] using hnat
    have hdvd : 4 ∣ (n + 1) ^ 2 := by
      obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
      exact ⟨(2 * k + 1) ^ 2, by ring⟩
    have hreal : (((n + 1) ^ 2 / 4 : ℕ) : ℝ) ≤ (maxEvenIntersecting n : ℝ) := by exact_mod_cast hle
    have hcast : (((n + 1) ^ 2 / 4 : ℕ) : ℝ) = ((n : ℝ) + 1) ^ 2 / 4 := by
      rw [Nat.cast_div hdvd (by norm_num)]
      push_cast
      ring
    rw [hcast] at hreal
    have hsq : (n : ℝ) ^ 2 / 4 ≤ ((n : ℝ) + 1) ^ 2 / 4 := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    exact hsq.trans hreal
  · have hle : (n + 1) ^ 2 / 4 - 1 ≤ maxEvenIntersecting n := by simpa [h3] using hnat
    have hdvd : 4 ∣ (n + 1) ^ 2 := by
      obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
      exact ⟨(2 * k + 2) ^ 2, by ring⟩
    have h1le : 1 ≤ (n + 1) ^ 2 / 4 := by
      obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
      have hsq : (4 * k + 3 + 1) ^ 2 = 4 * (2 * k + 2) ^ 2 := by ring
      rw [hsq, Nat.mul_div_right _ (by omega)]
      have hpos : 0 < (2 * k + 2) ^ 2 := by positivity
      omega
    have hreal : (((n + 1) ^ 2 / 4 - 1 : ℕ) : ℝ) ≤ (maxEvenIntersecting n : ℝ) := by
      exact_mod_cast hle
    have hcast : (((n + 1) ^ 2 / 4 - 1 : ℕ) : ℝ) = ((n : ℝ) + 1) ^ 2 / 4 - 1 := by
      rw [Nat.cast_sub h1le, Nat.cast_div hdvd (by norm_num)]
      push_cast
      ring
    rw [hcast] at hreal
    have hn3 : (3 : ℝ) ≤ n := by
      have : 3 ≤ n := by omega
      exact_mod_cast this
    have hsq : (n : ℝ) ^ 2 / 4 ≤ ((n : ℝ) + 1) ^ 2 / 4 - 1 := by nlinarith
    exact hsq.trans hreal

end OddCycleOverlap

/-! ### Construction 2: Difference-Set Cycle Family -/

section DiffSetConstruction

private def zmodEquivFin (v : ℕ) [NeZero v] : ZMod v ≃ Fin v where
  toFun x := ⟨x.val, ZMod.val_lt x⟩
  invFun i := (i.1 : ZMod v)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.2)

private def diffSetOrderEquiv {v : ℕ} [NeZero v] (D : Finset (ZMod v)) : D ≃ Fin #D :=
  let Dval := D.image ZMod.val
  let iso : Fin #D ≃o Dval :=
    Dval.orderIsoOfFin (Finset.card_image_of_injective D (ZMod.val_injective v))
  { toFun := fun d ↦ iso.symm ⟨d.1.val, Finset.mem_image_of_mem _ d.2⟩
    invFun := fun j ↦ ⟨((iso j).1 : ZMod v), by
      have hj := (iso j).2
      rcases Finset.mem_image.mp hj with ⟨d, hd, hval⟩
      rwa [← hval, ZMod.natCast_zmod_val]⟩
    left_inv := fun d ↦ Subtype.ext (by
      have h : iso (iso.symm ⟨d.1.val, Finset.mem_image_of_mem _ d.2⟩) =
          ⟨d.1.val, Finset.mem_image_of_mem _ d.2⟩ := iso.apply_symm_apply _
      simp only [h, ZMod.natCast_zmod_val])
    right_inv := fun j ↦ by
      have hlt : (iso j).1 < v := by
        rcases Finset.mem_image.mp (iso j).2 with ⟨d, _, hval⟩
        exact hval ▸ ZMod.val_lt d
      apply iso.injective
      ext
      simp [ZMod.val_natCast_of_lt hlt] }

private def diffSetSumAlpha (v k : ℕ) : Perm (ZMod v ⊕ Fin k) :=
  Equiv.sumCongr (Equiv.addRight (1 : ZMod v)) (Equiv.refl (Fin k))

private def diffSetSwapTau {v : ℕ} [NeZero v] (D : Finset (ZMod v)) :
    Perm (ZMod v ⊕ Fin #D) :=
  let φ := diffSetOrderEquiv D
  { toFun := Sum.elim (fun t ↦ if ht : t ∈ D then Sum.inr (φ ⟨t, ht⟩) else Sum.inl t)
      (fun j ↦ Sum.inl (φ.symm j).1)
    invFun := Sum.elim (fun t ↦ if ht : t ∈ D then Sum.inr (φ ⟨t, ht⟩) else Sum.inl t)
      (fun j ↦ Sum.inl (φ.symm j).1)
    left_inv := by
      rintro (t | j)
      · by_cases ht : t ∈ D <;> simp [ht]
      · simp
    right_inv := by
      rintro (t | j)
      · by_cases ht : t ∈ D <;> simp [ht]
      · simp }

private lemma diffSetSwapTau_symm {v : ℕ} [NeZero v] (D : Finset (ZMod v)) :
    (diffSetSwapTau D)⁻¹ = diffSetSwapTau D := rfl

private lemma diffSetSwapTau_mul_self {v : ℕ} [NeZero v] (D : Finset (ZMod v)) :
    diffSetSwapTau D * diffSetSwapTau D = 1 := by
  conv_lhs => arg 1; rw [← diffSetSwapTau_symm D]
  exact inv_mul_cancel _

private lemma diffSetSumAlpha_pow_inl {v k : ℕ} (t : ZMod v) (n : ℕ) :
    (diffSetSumAlpha v k ^ n) (Sum.inl t) = Sum.inl (t + (n : ZMod v)) := by
  induction n with
  | zero => simp [diffSetSumAlpha]
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih]
    simp [diffSetSumAlpha, add_assoc]

private lemma diffSetSumAlpha_pow_inr {v k : ℕ} (j : Fin k) (n : ℕ) :
    (diffSetSumAlpha v k ^ n) (Sum.inr j) = Sum.inr j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih]
    rfl

private lemma diffSetSumAlpha_zpow_inl {v k : ℕ} (t : ZMod v) (z : ℤ) :
    (diffSetSumAlpha v k ^ z) (Sum.inl t) = Sum.inl (t + (z : ZMod v)) := by
  cases z with
  | ofNat n =>
    simp [diffSetSumAlpha_pow_inl]
  | negSucc n =>
    rw [zpow_negSucc]
    apply (diffSetSumAlpha v k ^ (n + 1)).injective
    rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, diffSetSumAlpha_pow_inl]
    congr 1
    push_cast
    ring

private lemma diffSetSumAlpha_zpow_inr {v k : ℕ} (j : Fin k) (z : ℤ) :
    (diffSetSumAlpha v k ^ z) (Sum.inr j) = Sum.inr j := by
  cases z with
  | ofNat n =>
    simp [diffSetSumAlpha_pow_inr]
  | negSucc n =>
    rw [zpow_negSucc]
    apply (diffSetSumAlpha v k ^ (n + 1)).injective
    rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, diffSetSumAlpha_pow_inr]

private lemma diffSetBeta_zpow {v : ℕ} [NeZero v] (D : Finset (ZMod v)) (z : ℤ) :
    (diffSetSwapTau D * diffSetSumAlpha v #D * diffSetSwapTau D) ^ z =
      diffSetSwapTau D * (diffSetSumAlpha v #D ^ z) * diffSetSwapTau D := by
  have hconj : diffSetSwapTau D * diffSetSumAlpha v #D * diffSetSwapTau D =
      diffSetSwapTau D * diffSetSumAlpha v #D * (diffSetSwapTau D)⁻¹ := by
    rw [diffSetSwapTau_symm]
  rw [hconj, conj_zpow, diffSetSwapTau_symm]

/-- Explicit equivalence `ZMod v ⊕ Fin #D ≃ Fin (v + #D)` identifying `[v]` with `ZMod v`
and the `#D` extra elements with `Fin #D`. -/
def diffSetEquiv {v : ℕ} (hv : 0 < v) (D : Finset (ZMod v)) :
    ZMod v ⊕ Fin #D ≃ Fin (v + #D) :=
  have : NeZero v := ⟨by omega⟩
  Equiv.trans
    (Equiv.sumCongr
      { toFun := fun x ↦ ⟨x.val, ZMod.val_lt x⟩
        invFun := fun i ↦ (i.1 : ZMod v)
        left_inv := fun x ↦ ZMod.natCast_zmod_val x
        right_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.2) }
      (Equiv.refl (Fin #D)))
    finSumFinEquiv

/-- The `v`-cycle `α = (0, 1, ..., v - 1)` on `Fin (v + #D)` fixing the `k = #D` extra
points `v, ..., v + #D - 1`. -/
def diffSetCycleLeft {v : ℕ} (hv : 3 ≤ v) (D : Finset (ZMod v)) :
    Perm (Fin (v + #D)) :=
  (List.ofFn fun i : Fin v ↦ diffSetEquiv (by omega) D (Sum.inl (i.1 : ZMod v))).formPerm

/-- Definitional unfolding of `diffSetCycleLeft`. -/
theorem diffSetCycleLeft_def {v : ℕ} (hv : 3 ≤ v) (D : Finset (ZMod v)) :
    diffSetCycleLeft hv D =
      (List.ofFn fun i : Fin v ↦ diffSetEquiv (by omega) D (Sum.inl (i.1 : ZMod v))).formPerm :=
  (rfl)

/-- The `v`-cycle `β = (b_0, ..., b_{v - 1})` on `Fin (v + #D)`, where `b_t = t` if `t ∉ D`
and `b_t = v + j` if `t = d_j` in the ascending enumeration of `D`. -/
def diffSetCycleRight {v : ℕ} (hv : 3 ≤ v) (D : Finset (ZMod v)) :
    Perm (Fin (v + #D)) :=
  let Dval := D.image ZMod.val
  have hNe : NeZero v := ⟨by omega⟩
  let iso : Fin #D ≃o Dval :=
    Dval.orderIsoOfFin (Finset.card_image_of_injective D (ZMod.val_injective v))
  (List.ofFn fun i : Fin v ↦
    if h : (i.1 : ZMod v).val ∈ Dval then
      diffSetEquiv (by omega) D (Sum.inr (iso.symm ⟨(i.1 : ZMod v).val, h⟩))
    else
      diffSetEquiv (by omega) D (Sum.inl (i.1 : ZMod v))).formPerm

/-- Definitional unfolding of `diffSetCycleRight`. -/
theorem diffSetCycleRight_def {v : ℕ} (hv : 3 ≤ v) (D : Finset (ZMod v)) :
    diffSetCycleRight hv D =
      let Dval := D.image ZMod.val
      have hNe : NeZero v := ⟨by omega⟩
      let iso : Fin #D ≃o Dval :=
        Dval.orderIsoOfFin (Finset.card_image_of_injective D (ZMod.val_injective v))
      (List.ofFn fun i : Fin v ↦
        if h : (i.1 : ZMod v).val ∈ Dval then
          diffSetEquiv (by omega) D (Sum.inr (iso.symm ⟨(i.1 : ZMod v).val, h⟩))
        else
          diffSetEquiv (by omega) D (Sum.inl (i.1 : ZMod v))).formPerm :=
  (rfl)

/-- The family `F_D = {β ^ j * α ^ i : 0 ≤ i, j < v}` inside `Perm (Fin (v + #D))`. -/
def diffSetCycleFamily {v : ℕ} (hv : 3 ≤ v) (D : Finset (ZMod v)) :
    Finset (Perm (Fin (v + #D))) :=
  (Finset.range v ×ˢ Finset.range v).image fun p ↦
    diffSetCycleRight hv D ^ p.2 * diffSetCycleLeft hv D ^ p.1

/-- Definitional unfolding of `diffSetCycleFamily`. -/
theorem diffSetCycleFamily_def {v : ℕ} (hv : 3 ≤ v) (D : Finset (ZMod v)) :
    diffSetCycleFamily hv D =
      (Finset.range v ×ˢ Finset.range v).image fun p ↦
        diffSetCycleRight hv D ^ p.2 * diffSetCycleLeft hv D ^ p.1 := (rfl)

private lemma diffSetCycleLeft_eq_permCongr {v : ℕ} (hv : 3 ≤ v) (D : Finset (ZMod v)) :
    diffSetCycleLeft hv D =
      Equiv.permCongr (diffSetEquiv (by omega) D) (diffSetSumAlpha v #D) := by
  let hNe : NeZero v := ⟨by omega⟩
  rw [diffSetCycleLeft_def]
  let E := diffSetEquiv (by omega) D
  let L := List.ofFn fun i : Fin v ↦ E (Sum.inl (i.1 : ZMod v))
  have hnodup : L.Nodup := by
    rw [List.nodup_ofFn]
    intro a b hab
    have hinj := Sum.inl.inj (E.injective hab)
    have hval := congrArg ZMod.val hinj
    rw [ZMod.val_natCast_of_lt a.2, ZMod.val_natCast_of_lt b.2] at hval
    exact Fin.ext hval
  ext y
  obtain ⟨x, rfl⟩ := E.surjective y
  rw [Equiv.permCongr_apply, E.symm_apply_apply]
  rcases x with t | j
  · let i : Fin v := ⟨t.val, ZMod.val_lt t⟩
    have hiL : L[i.1]'(by simp [L]) = E (Sum.inl t) := by
      simp [L, i]
    rw [← hiL, List.formPerm_apply_getElem L hnodup i.1 (by simp [L])]
    have hlen : L.length = v := by simp [L]
    simp only [L, hlen, List.getElem_ofFn, diffSetSumAlpha, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.coe_addRight, i]
    congr 2
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  · have hnot : E (Sum.inr j) ∉ L := by
      rw [List.mem_ofFn]
      rintro ⟨i, hi⟩
      have hinj := E.injective hi
      cases hinj
    rw [List.formPerm_apply_of_notMem hnot]
    rfl

private lemma diffSetSwapTau_inl {v : ℕ} [NeZero v] (D : Finset (ZMod v)) (t : ZMod v) :
    diffSetSwapTau D (Sum.inl t) =
      if ht : t ∈ D then Sum.inr (diffSetOrderEquiv D ⟨t, ht⟩) else Sum.inl t := rfl

private lemma diffSetOrderEquiv_apply {v : ℕ} [NeZero v] (D : Finset (ZMod v))
    (d : ZMod v) (hd : d ∈ D) :
    diffSetOrderEquiv D ⟨d, hd⟩ =
      ((D.image ZMod.val).orderIsoOfFin
        (Finset.card_image_of_injective D (ZMod.val_injective v))).symm
          ⟨d.val, Finset.mem_image_of_mem _ hd⟩ := rfl

private lemma diffSetCycleRight_eq_permCongr {v : ℕ} (hv : 3 ≤ v) (D : Finset (ZMod v)) :
    let : NeZero v := ⟨by omega⟩
    diffSetCycleRight hv D =
      Equiv.permCongr (diffSetEquiv (by omega) D)
        (diffSetSwapTau D * diffSetSumAlpha v #D * diffSetSwapTau D) := by
  let hNe : NeZero v := ⟨by omega⟩
  rw [diffSetCycleRight_def]
  dsimp only
  let E := diffSetEquiv (by omega) D
  let L := List.ofFn fun i : Fin v ↦ E (Sum.inl (i.1 : ZMod v))
  let τE : Perm (Fin (v + #D)) := Equiv.permCongr E (diffSetSwapTau D)
  have hmem_Dval : ∀ t : ZMod v, t.val ∈ D.image ZMod.val ↔ t ∈ D := by
    intro t
    rw [Finset.mem_image]
    exact ⟨fun ⟨d, hd, hval⟩ ↦ ZMod.val_injective v hval ▸ hd, fun ht ↦ ⟨t, ht, rfl⟩⟩
  have hmap :
      (List.ofFn fun i : Fin v ↦
        if h : (i.1 : ZMod v).val ∈ D.image ZMod.val then
          E (Sum.inr ((D.image ZMod.val).orderIsoOfFin
            (Finset.card_image_of_injective D (ZMod.val_injective v)) |>.symm
              ⟨(i.1 : ZMod v).val, h⟩))
        else
          E (Sum.inl (i.1 : ZMod v))) = L.map τE := by
    rw [List.map_ofFn]
    congr 1
    funext i
    simp only [τE, Function.comp_apply, Equiv.permCongr_apply, E.symm_apply_apply,
      diffSetSwapTau_inl]
    split_ifs with h1 h2 h2
    · rw [diffSetOrderEquiv_apply]
    · exact absurd ((hmem_Dval _).mp h1) h2
    · exact absurd ((hmem_Dval _).mpr h2) h1
    · rfl
  rw [hmap, formPerm_map L τE]
  have hL_eq : L.formPerm = diffSetCycleLeft hv D := (diffSetCycleLeft_def hv D).symm
  rw [hL_eq, diffSetCycleLeft_eq_permCongr hv D]
  have hτE_eq : Equiv.permCongr τE (Equiv.permCongr E (diffSetSumAlpha v #D)) =
      τE * Equiv.permCongr E (diffSetSumAlpha v #D) * τE⁻¹ := rfl
  rw [hτE_eq]
  dsimp only [τE]
  rw [← permCongr_inv, diffSetSwapTau_symm, ← permCongr_mul, ← permCongr_mul]

private lemma card_fixedPoints_sumAlpha_zpow {v : ℕ} [NeZero v] (D : Finset (ZMod v))
    {z : ℤ} (hz : (z : ZMod v) ≠ 0) :
    Fintype.card (Function.fixedPoints (diffSetSumAlpha v #D ^ z)) = #D := by
  have hchar : ∀ x : ZMod v ⊕ Fin #D,
      x ∈ Function.fixedPoints (diffSetSumAlpha v #D ^ z) ↔ ∃ j : Fin #D, x = Sum.inr j := by
    intro x
    rw [Function.mem_fixedPoints_iff]
    rcases x with t | j
    · rw [diffSetSumAlpha_zpow_inl]
      refine ⟨fun h ↦ ?_, fun ⟨j, hj⟩ ↦ by cases hj⟩
      have htz : t + (z : ZMod v) = t := Sum.inl.inj h
      exact absurd (add_left_cancel (a := t) (by simpa using htz)) hz
    · rw [diffSetSumAlpha_zpow_inr]
      exact ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ rfl⟩
  trans Fintype.card (Fin #D)
  · refine Fintype.card_congr
      { toFun := fun p ↦ match hp : p.1 with
          | Sum.inl t => False.elim <| by
            obtain ⟨j, hj⟩ := (hchar p.1).mp p.2
            rw [hp] at hj
            cases hj
          | Sum.inr j => j
        invFun := fun j ↦ ⟨Sum.inr j, (hchar _).mpr ⟨j, rfl⟩⟩
        left_inv := fun p ↦ Subtype.ext <| by
          obtain ⟨x, hx⟩ := p
          rcases x with t | j
          · exfalso
            obtain ⟨j, hj⟩ := (hchar (Sum.inl t)).mp hx
            cases hj
          · rfl
        right_inv := fun j ↦ rfl }
  · exact Fintype.card_fin #D

private lemma card_fixedPoints_diffSet_zero_left {v : ℕ} [NeZero v] (D : Finset (ZMod v))
    {z₁ z₂ : ℤ} (hz₁ : (z₁ : ZMod v) = 0) (hz₂ : (z₂ : ZMod v) ≠ 0) :
    Fintype.card (Function.fixedPoints
      ((diffSetSwapTau D * diffSetSumAlpha v #D * diffSetSwapTau D) ^ z₂ *
        diffSetSumAlpha v #D ^ z₁)) = #D := by
  have hα₁ : diffSetSumAlpha v #D ^ z₁ = 1 := by
    ext x
    rcases x with t | j
    · simp [diffSetSumAlpha_zpow_inl, hz₁]
    · simp [diffSetSumAlpha_zpow_inr]
  rw [hα₁, mul_one, diffSetBeta_zpow]
  have hconj : diffSetSwapTau D * diffSetSumAlpha v #D ^ z₂ * diffSetSwapTau D =
      diffSetSwapTau D * diffSetSumAlpha v #D ^ z₂ * (diffSetSwapTau D)⁻¹ := by
    rw [diffSetSwapTau_symm]
  rw [hconj, card_fixedPoints_conj, card_fixedPoints_sumAlpha_zpow D hz₂]

private lemma card_fixedPoints_diffSet_zero_right {v : ℕ} [NeZero v] (D : Finset (ZMod v))
    {z₁ z₂ : ℤ} (hz₁ : (z₁ : ZMod v) ≠ 0) (hz₂ : (z₂ : ZMod v) = 0) :
    Fintype.card (Function.fixedPoints
      ((diffSetSwapTau D * diffSetSumAlpha v #D * diffSetSwapTau D) ^ z₂ *
        diffSetSumAlpha v #D ^ z₁)) = #D := by
  have hα₂ : diffSetSumAlpha v #D ^ z₂ = 1 := by
    ext x
    rcases x with t | j
    · simp [diffSetSumAlpha_zpow_inl, hz₂]
    · simp [diffSetSumAlpha_zpow_inr]
  rw [diffSetBeta_zpow, hα₂, mul_one, diffSetSwapTau_mul_self, one_mul,
    card_fixedPoints_sumAlpha_zpow D hz₁]

private lemma mem_fixedPoints_diffSet_both_nonzero {v : ℕ} [NeZero v] (D : Finset (ZMod v))
    {z₁ z₂ : ℤ} (ha : (z₁ : ZMod v) ≠ 0) (hb : (z₂ : ZMod v) ≠ 0)
    (x : ZMod v ⊕ Fin #D) :
    x ∈ Function.fixedPoints
      ((diffSetSwapTau D * diffSetSumAlpha v #D * diffSetSwapTau D) ^ z₂ *
        diffSetSumAlpha v #D ^ z₁) ↔
      ∃ c : ZMod v, x = Sum.inl c ∧ c ∉ D ∧ c + (z₁ : ZMod v) ∉ D ∧
        (z₁ : ZMod v) + (z₂ : ZMod v) = 0 := by
  rw [Function.mem_fixedPoints_iff, diffSetBeta_zpow, Perm.mul_apply, Perm.mul_apply,
    Perm.mul_apply]
  have hτ_inl : ∀ t : ZMod v,
      diffSetSwapTau D (Sum.inl t) =
        if ht : t ∈ D then Sum.inr (diffSetOrderEquiv D ⟨t, ht⟩) else Sum.inl t :=
    fun _ ↦ rfl
  have hτ_inr : ∀ j : Fin #D,
      diffSetSwapTau D (Sum.inr j) = Sum.inl ((diffSetOrderEquiv D).symm j).1 :=
    fun _ ↦ rfl
  rcases x with t | j
  · rw [diffSetSumAlpha_zpow_inl, hτ_inl (t + (z₁ : ZMod v))]
    by_cases ht : t ∈ D
    · refine ⟨fun hfix ↦ False.elim ?_, fun ⟨c, hc, hcD, _⟩ ↦ absurd (Sum.inl.inj hc ▸ ht) hcD⟩
      by_cases hta : t + (z₁ : ZMod v) ∈ D
      · simp only [hta, ↓reduceDIte, diffSetSumAlpha_zpow_inr, hτ_inr,
          Equiv.symm_apply_apply] at hfix
        have htz : t + (z₁ : ZMod v) = t := Sum.inl.inj hfix
        exact ha (add_left_cancel (a := t) (by simpa using htz))
      · simp only [hta, ↓reduceDIte, diffSetSumAlpha_zpow_inl, hτ_inl] at hfix
        by_cases htab : t + (z₁ : ZMod v) + (z₂ : ZMod v) ∈ D
        · simp only [htab, ↓reduceDIte] at hfix
          cases hfix
        · simp only [htab, ↓reduceDIte] at hfix
          have htz : t + (z₁ : ZMod v) + (z₂ : ZMod v) = t := Sum.inl.inj hfix
          have hab0 : (z₁ : ZMod v) + (z₂ : ZMod v) = 0 :=
            add_left_cancel (a := t) (by simpa [add_assoc] using htz)
          have ht' : t + (z₁ : ZMod v) + (z₂ : ZMod v) = t := by rw [add_assoc, hab0, add_zero]
          rw [ht'] at htab
          exact htab ht
    · constructor
      · intro hfix
        by_cases hta : t + (z₁ : ZMod v) ∈ D
        · simp only [hta, ↓reduceDIte, diffSetSumAlpha_zpow_inr, hτ_inr,
            Equiv.symm_apply_apply] at hfix
          have htz : t + (z₁ : ZMod v) = t := Sum.inl.inj hfix
          exact absurd (add_left_cancel (a := t) (by simpa using htz)) ha
        · simp only [hta, ↓reduceDIte, diffSetSumAlpha_zpow_inl, hτ_inl] at hfix
          by_cases htab : t + (z₁ : ZMod v) + (z₂ : ZMod v) ∈ D
          · simp only [htab, ↓reduceDIte] at hfix
            cases hfix
          · simp only [htab, ↓reduceDIte] at hfix
            have htz : t + (z₁ : ZMod v) + (z₂ : ZMod v) = t := Sum.inl.inj hfix
            have hab0 : (z₁ : ZMod v) + (z₂ : ZMod v) = 0 :=
              add_left_cancel (a := t) (by simpa [add_assoc] using htz)
            exact ⟨t, rfl, ht, hta, hab0⟩
      · rintro ⟨c, hc, _, hca, hab0⟩
        cases Sum.inl.inj hc
        have hcab : t + (z₁ : ZMod v) + (z₂ : ZMod v) = t := by rw [add_assoc, hab0, add_zero]
        simp only [hca, ↓reduceDIte, diffSetSumAlpha_zpow_inl, hτ_inl, hcab, ht]
  · rw [diffSetSumAlpha_zpow_inr, hτ_inr, diffSetSumAlpha_zpow_inl, hτ_inl]
    refine ⟨fun hfix ↦ False.elim ?_, fun ⟨c, hc, _⟩ ↦ by cases hc⟩
    set d := ((diffSetOrderEquiv D).symm j).1
    by_cases hdb : d + (z₂ : ZMod v) ∈ D
    · simp only [hdb, ↓reduceDIte] at hfix
      have hEq : (⟨d + (z₂ : ZMod v), hdb⟩ : D) = (diffSetOrderEquiv D).symm j := by
        apply (diffSetOrderEquiv D).injective
        rw [Equiv.apply_symm_apply]
        exact Sum.inr.inj hfix
      have hd_eq : d + (z₂ : ZMod v) = d := congrArg Subtype.val hEq
      exact hb (add_left_cancel (a := d) (by simpa using hd_eq))
    · simp only [hdb, ↓reduceDIte] at hfix
      cases hfix

private lemma card_fixedPoints_diffSet_both_nonzero_ne {v : ℕ} [NeZero v] (D : Finset (ZMod v))
    {z₁ z₂ : ℤ} (ha : (z₁ : ZMod v) ≠ 0) (hb : (z₂ : ZMod v) ≠ 0)
    (hab : (z₁ : ZMod v) + (z₂ : ZMod v) ≠ 0) :
    Fintype.card (Function.fixedPoints
      ((diffSetSwapTau D * diffSetSumAlpha v #D * diffSetSwapTau D) ^ z₂ *
        diffSetSumAlpha v #D ^ z₁)) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun p ↦ ?_⟩
  obtain ⟨_, _, _, _, h0⟩ := (mem_fixedPoints_diffSet_both_nonzero D ha hb p.1).mp p.2
  exact hab h0

private lemma card_fixedPoints_diffSet_both_nonzero_eq {v : ℕ} [NeZero v] (D : Finset (ZMod v))
    {z₁ z₂ : ℤ} (ha : (z₁ : ZMod v) ≠ 0) (hb : (z₂ : ZMod v) ≠ 0)
    (hab : (z₁ : ZMod v) + (z₂ : ZMod v) = 0) :
    Fintype.card (Function.fixedPoints
      ((diffSetSwapTau D * diffSetSumAlpha v #D * diffSetSwapTau D) ^ z₂ *
        diffSetSumAlpha v #D ^ z₁)) + 2 * #D =
      v + #(D ∩ D.image (· + (-(z₁ : ZMod v)))) := by
  let a : ZMod v := (z₁ : ZMod v)
  let D' : Finset (ZMod v) := D.image (· + (-a))
  let S : Finset (ZMod v) := Finset.univ \ (D ∪ D')
  have hS : Fintype.card (Function.fixedPoints
      ((diffSetSwapTau D * diffSetSumAlpha v #D * diffSetSwapTau D) ^ z₂ *
        diffSetSumAlpha v #D ^ z₁)) = #S := by
    rw [← Fintype.card_coe S]
    refine Fintype.card_congr
      { toFun := fun p ↦ match hp : p.1 with
          | Sum.inl c => ⟨c, by
              obtain ⟨c', hc', hcD, hca, _⟩ :=
                (mem_fixedPoints_diffSet_both_nonzero D ha hb p.1).mp p.2
              rw [hp] at hc'
              cases Sum.inl.inj hc'
              rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
              refine ⟨Finset.mem_univ _, ?_⟩
              rintro (h | ⟨d, hd, hda⟩)
              · exact hcD h
              · apply hca
                have : c + a = d := by rw [← hda]; ring
                rwa [this]⟩
          | Sum.inr j => False.elim <| by
              obtain ⟨c, hc, _⟩ := (mem_fixedPoints_diffSet_both_nonzero D ha hb p.1).mp p.2
              rw [hp] at hc
              cases hc
        invFun := fun c ↦ ⟨Sum.inl c.1,
          (mem_fixedPoints_diffSet_both_nonzero D ha hb (Sum.inl c.1)).mpr ?_⟩
        left_inv := fun p ↦ Subtype.ext <| by
          obtain ⟨x, hx⟩ := p
          rcases x with c | j
          · rfl
          · exfalso
            obtain ⟨c, hc, _⟩ := (mem_fixedPoints_diffSet_both_nonzero D ha hb (Sum.inr j)).mp hx
            cases hc
        right_inv := fun c ↦ Subtype.ext rfl }
    have hc := Finset.mem_sdiff.mp c.2
    rw [Finset.mem_union, not_or] at hc
    refine ⟨c.1, rfl, hc.2.1, fun hca ↦ hc.2.2 ?_, hab⟩
    exact Finset.mem_image.mpr ⟨c.1 + a, hca, by ring⟩
  rw [hS]
  have hsdiff : #S + #(D ∪ D') = #(Finset.univ : Finset (ZMod v)) :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  rw [Finset.card_univ, ZMod.card v] at hsdiff
  have hunion : #(D ∪ D') + #(D ∩ D') = #D + #D' := Finset.card_union_add_card_inter D D'
  have hD' : #D' = #D := Finset.card_image_of_injective D (add_left_injective (-a))
  dsimp only [D', a] at hsdiff hunion hD'
  omega

private lemma card_permInter_diffSetCycleFamily_eq_card_fixedPoints {v : ℕ} (hv : 3 ≤ v)
    (D : Finset (ZMod v)) (i j i' j' : ℕ) :
    let : NeZero v := ⟨by omega⟩
    #(permInter
      (diffSetCycleRight hv D ^ j * diffSetCycleLeft hv D ^ i)
      (diffSetCycleRight hv D ^ j' * diffSetCycleLeft hv D ^ i')) =
      Fintype.card (Function.fixedPoints
        ((diffSetSwapTau D * diffSetSumAlpha v #D * diffSetSwapTau D) ^ ((j' : ℤ) - j) *
          diffSetSumAlpha v #D ^ ((i' : ℤ) - i))) := by
  let hNe : NeZero v := ⟨by omega⟩
  rw [card_permInter_eq_card_fixedPoints_inv_mul]
  let α₀ := diffSetSumAlpha v #D
  let β₀ := diffSetSwapTau D * α₀ * diffSetSwapTau D
  let E := diffSetEquiv (by omega) D
  have hα : diffSetCycleLeft hv D = Equiv.permCongr E α₀ := diffSetCycleLeft_eq_permCongr hv D
  have hβ : diffSetCycleRight hv D = Equiv.permCongr E β₀ := diffSetCycleRight_eq_permCongr hv D
  rw [hα, hβ]
  have hconj_eq :
      (Equiv.permCongr E β₀ ^ j * Equiv.permCongr E α₀ ^ i)⁻¹ *
        (Equiv.permCongr E β₀ ^ j' * Equiv.permCongr E α₀ ^ i') =
      Equiv.permCongr E ((β₀ ^ j * α₀ ^ i)⁻¹ * (β₀ ^ j' * α₀ ^ i')) := by
    simp only [permCongr_mul, permCongr_inv, permCongr_pow]
  rw [hconj_eq, card_fixedPoints_permCongr, ← card_fixedPoints_conj _ (α₀ ^ i)]
  have hgrp : α₀ ^ i * ((β₀ ^ j * α₀ ^ i)⁻¹ * (β₀ ^ j' * α₀ ^ i')) * (α₀ ^ i)⁻¹ =
      β₀ ^ ((j' : ℤ) - j) * α₀ ^ ((i' : ℤ) - i) := by
    rw [zpow_sub, zpow_sub, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
    group
  rw [hgrp]

/-- For `3 ≤ v` and nonempty `D : Finset (ZMod v)`, `diffSetCycleFamily hv D` has cardinality
`v ^ 2`. -/
theorem card_diffSetCycleFamily {v : ℕ} (hv : 3 ≤ v) {D : Finset (ZMod v)} (hD : D.Nonempty) :
    #(diffSetCycleFamily hv D) = v ^ 2 := by
  let hNe : NeZero v := ⟨by omega⟩
  rw [diffSetCycleFamily_def, Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_range, ← sq]
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hij hij'
    dsimp only at heq
    have hfull :
        #(permInter
          (diffSetCycleRight hv D ^ j * diffSetCycleLeft hv D ^ i)
          (diffSetCycleRight hv D ^ j' * diffSetCycleLeft hv D ^ i')) = v + #D := by
      rw [heq]
      have huniv : permInter
          (diffSetCycleRight hv D ^ j' * diffSetCycleLeft hv D ^ i')
          (diffSetCycleRight hv D ^ j' * diffSetCycleLeft hv D ^ i') = Finset.univ := by
        ext x; simp [mem_permInter_iff]
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    rw [card_permInter_diffSetCycleFamily_eq_card_fixedPoints] at hfull
    have hD_pos : 0 < #D := Finset.card_pos.mpr hD
    have hDv : #D ≤ v := by
      have := Finset.card_le_univ D
      rwa [ZMod.card v] at this
    by_cases ha : (((i' : ℤ) - i : ℤ) : ZMod v) = 0 <;>
      by_cases hb : (((j' : ℤ) - j : ℤ) : ZMod v) = 0
    · have hi_eq : (i : ZMod v) = (i' : ZMod v) := by
        push_cast at ha
        exact (sub_eq_zero.mp ha).symm
      have hj_eq : (j : ZMod v) = (j' : ZMod v) := by
        push_cast at hb
        exact (sub_eq_zero.mp hb).symm
      have hi_val := congrArg ZMod.val hi_eq
      have hj_val := congrArg ZMod.val hj_eq
      rw [ZMod.val_natCast_of_lt hij.1, ZMod.val_natCast_of_lt hij'.1] at hi_val
      rw [ZMod.val_natCast_of_lt hij.2, ZMod.val_natCast_of_lt hij'.2] at hj_val
      exact Prod.ext hi_val hj_val
    · rw [card_fixedPoints_diffSet_zero_left D ha hb] at hfull
      omega
    · rw [card_fixedPoints_diffSet_zero_right D ha hb] at hfull
      omega
    · by_cases hab : (((i' : ℤ) - i : ℤ) : ZMod v) + (((j' : ℤ) - j : ℤ) : ZMod v) = 0
      · have hle := card_fixedPoints_diffSet_both_nonzero_eq D ha hb hab
        have hinter_le : #(D ∩ D.image (· + -(((i' : ℤ) - i : ℤ) : ZMod v))) ≤ #D :=
          Finset.card_le_card Finset.inter_subset_left
        omega
      · rw [card_fixedPoints_diffSet_both_nonzero_ne D ha hb hab] at hfull
        omega

/-- If `v ≥ 3` is odd, `#D` is even, and every nonzero translate `D + h` meets `D` in an odd
number of elements, then `diffSetCycleFamily hv D` is even-intersecting. -/
theorem isEvenIntersecting_diffSetCycleFamily {v : ℕ} (hv : 3 ≤ v) (hv_odd : Odd v)
    {D : Finset (ZMod v)} (hD_even : Even #D)
    (hD_inter : ∀ h : ZMod v, h ≠ 0 → Odd #(D ∩ D.image (· + h))) :
    IsEvenIntersecting (diffSetCycleFamily hv D) := by
  let hNe : NeZero v := ⟨by omega⟩
  rw [isEvenIntersecting_iff]
  intro σ hσ τ hτ hne
  rw [diffSetCycleFamily_def] at hσ hτ
  rcases Finset.mem_image.mp hσ with ⟨⟨i, j⟩, hij, rfl⟩
  rcases Finset.mem_image.mp hτ with ⟨⟨i', j'⟩, hij', rfl⟩
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij hij'
  rw [card_permInter_diffSetCycleFamily_eq_card_fixedPoints]
  by_cases ha : (((i' : ℤ) - i : ℤ) : ZMod v) = 0
  · have hb : (((j' : ℤ) - j : ℤ) : ZMod v) ≠ 0 := by
      intro hb0
      apply hne
      have hi_val := congrArg ZMod.val (sub_eq_zero.mp (by simpa using ha)).symm
      have hj_val := congrArg ZMod.val (sub_eq_zero.mp (by simpa using hb0)).symm
      rw [ZMod.val_natCast_of_lt hij.1, ZMod.val_natCast_of_lt hij'.1] at hi_val
      rw [ZMod.val_natCast_of_lt hij.2, ZMod.val_natCast_of_lt hij'.2] at hj_val
      rw [hi_val, hj_val]
    rw [card_fixedPoints_diffSet_zero_left D ha hb]
    exact hD_even
  · by_cases hb : (((j' : ℤ) - j : ℤ) : ZMod v) = 0
    · rw [card_fixedPoints_diffSet_zero_right D ha hb]
      exact hD_even
    · by_cases hab : (((i' : ℤ) - i : ℤ) : ZMod v) + (((j' : ℤ) - j : ℤ) : ZMod v) = 0
      · have hsum := card_fixedPoints_diffSet_both_nonzero_eq D ha hb hab
        have hneg : -(((i' : ℤ) - i : ℤ) : ZMod v) ≠ 0 := neg_ne_zero.mpr ha
        have heven_rhs : Even (v + #(D ∩ D.image (· + -(((i' : ℤ) - i : ℤ) : ZMod v)))) :=
          hv_odd.add_odd (hD_inter _ hneg)
        rw [← hsum, Nat.even_add] at heven_rhs
        exact heven_rhs.mpr (even_two_mul #D)
      · rw [card_fixedPoints_diffSet_both_nonzero_ne D ha hb hab]
        exact Even.zero

end DiffSetConstruction

/-! ### Singer Difference Set Example (`v = 13`, `n = 17`), Singer Lemma, and Tight Lower Bound -/

section TightLowerBound

/-- Concrete Singer `(13, 4, 1)` difference-set construction in `S_{17}` producing an
even-intersecting family of size `169`. -/
theorem example_singerThirteen_evenIntersecting :
    ∃ F : Finset (Perm (Fin 17)), IsEvenIntersecting F ∧ #F = 169 := by
  let D : Finset (ZMod 13) := {1, 2, 4, 10}
  have hD_ds : D.IsDifferenceSet 13 4 1 := by
    rw [Finset.isDifferenceSet_iff, ZMod.card 13]; decide
  have hD_card : #D = 4 := hD_ds.card
  have hD_even : Even #D := by rw [hD_card]; exact ⟨2, rfl⟩
  have hD_ne : D.Nonempty := Finset.card_pos.mp (by rw [hD_card]; omega)
  have hD_inter : ∀ h : ZMod 13, h ≠ 0 → Odd #(D ∩ D.image (· + h)) := by
    intro h hh
    rw [hD_ds.card_inter_image_add_right hh]
    exact odd_one
  have hF0 : IsEvenIntersecting (diffSetCycleFamily (by decide : 3 ≤ 13) D) :=
    isEvenIntersecting_diffSetCycleFamily (by decide) (by decide) hD_even hD_inter
  have hcard0 : #(diffSetCycleFamily (by decide : 3 ≤ 13) D) = 169 := by
    rw [card_diffSetCycleFamily (by decide) hD_ne]
    norm_num
  let e : Fin (13 + #D) ≃ Fin 17 := finCongr (by rw [hD_card])
  refine ⟨(diffSetCycleFamily (by decide : 3 ≤ 13) D).image (Equiv.permCongr e),
    isEvenIntersecting_image_permCongr e hF0, ?_⟩
  rw [Finset.card_image_of_injective _ (Equiv.permCongr e).injective, hcard0]

/-- Therefore `M(17) ≥ 169`. -/
theorem le_maxEvenIntersecting_seventeen : 169 ≤ maxEvenIntersecting 17 := by
  obtain ⟨F, hF, hcard⟩ := example_singerThirteen_evenIntersecting
  rw [← hcard]
  exact card_le_maxEvenIntersecting_of_isEvenIntersecting hF

/-- For comparison at `n = 17`, the two-cycle overlap construction with `r = s = 9` gives an
even-intersecting family of size `81`. -/
theorem comparison_oddCycleOverlap_seventeen :
    #(oddCycleOverlapFamily 9 9 (by omega) (by omega)) = 81 ∧
      IsEvenIntersecting (oddCycleOverlapFamily 9 9 (by omega) (by omega)) :=
  ⟨card_oddCycleOverlapFamily 9 9 (by omega) (by omega),
    isEvenIntersecting_oddCycleOverlapFamily ⟨4, rfl⟩ ⟨4, rfl⟩⟩

private lemma finRange_formPerm_eq_finRotate (v : ℕ) :
    (List.finRange v).formPerm = finRotate v := by
  match v with
  | 0 => exact Subsingleton.elim _ _
  | 1 => exact Subsingleton.elim _ _
  | v + 2 =>
    ext ⟨i, hi⟩
    have hnodup : (List.finRange (v + 2)).Nodup := List.nodup_finRange (v + 2)
    have hi' : i < (List.finRange (v + 2)).length := by simpa using hi
    have hget : (List.finRange (v + 2))[i]'hi' = ⟨i, hi⟩ := by simp
    conv_lhs => rw [← hget]
    rw [List.formPerm_apply_getElem _ hnodup i hi']
    simp only [List.length_finRange, List.getElem_finRange, finRotate_apply]
    simp [Fin.val_add]

private lemma zmodEquivFin_add (v : ℕ) [NeZero v] (x y : ZMod v) :
    zmodEquivFin v (x + y) = zmodEquivFin v x + zmodEquivFin v y := by
  ext
  simp [zmodEquivFin, ZMod.val_add, Fin.val_add]

private lemma zmodEquivFin_one : ∀ (v : ℕ) [NeZero v],
    zmodEquivFin v (1 : ZMod v) = (1 : Fin v)
  | 0, h => absurd rfl h.ne
  | 1, _ => Subsingleton.elim _ _
  | v + 2, _ => by
    have : Fact (1 < v + 2) := ⟨by omega⟩
    ext
    simp [zmodEquivFin, ZMod.val_one, Nat.mod_eq_of_lt (by omega : 1 < v + 2)]

private lemma finRotate_pow_apply (v : ℕ) [NeZero v] (h : ℕ) (x : Fin v) :
    (finRotate v ^ h) x = x + zmodEquivFin v (h : ZMod v) := by
  induction h with
  | zero =>
    have h0 : zmodEquivFin v (0 : ZMod v) = 0 := by ext; simp [zmodEquivFin]
    simp [h0]
  | succ h ih =>
    rw [pow_succ', Perm.mul_apply, ih, finRotate_apply, add_assoc, ← zmodEquivFin_one,
      ← zmodEquivFin_add, Nat.cast_add, Nat.cast_one]

/-- Existence of a Singer `(q^2 + q + 1, q + 1, 1)` difference set on `Fin (q^2 + q + 1)`
with respect to iterates of the full cycle `(0, 1, ..., q^2 + q)`. -/
theorem singerSet_exists {q : ℕ} (hq : IsPrimePow q) :
    let v := q ^ 2 + q + 1
    let α : Perm (Fin v) := (List.finRange v).formPerm
    ∃ D : Finset (Fin v), #D = q + 1 ∧
      ∀ h : ℕ, 1 ≤ h → h ≤ v - 1 → #(D ∩ D.image (α ^ h)) = 1 := by
  dsimp only
  set v := q ^ 2 + q + 1
  have : NeZero v := ⟨by positivity⟩
  obtain ⟨D₀, hD₀_card, hD₀_inter⟩ := Finset.exists_singer_shift_inter_eq_one hq
  let e : ZMod v ≃ Fin v := zmodEquivFin v
  refine ⟨D₀.map e.toEmbedding, by rw [Finset.card_map, hD₀_card], fun h hh1 hhv ↦ ?_⟩
  have hh_lt : h < v := by omega
  have hne : (h : ZMod v) ≠ 0 := by
    intro h0
    have := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hh_lt, ZMod.val_zero] at this
    omega
  have hinter :
      D₀.map e.toEmbedding ∩ (D₀.map e.toEmbedding).image ((List.finRange v).formPerm ^ h) =
        (D₀ ∩ D₀.image (· + (h : ZMod v))).map e.toEmbedding := by
    ext y
    obtain ⟨t, rfl⟩ := e.surjective y
    simp only [Finset.mem_inter, Finset.mem_map, Equiv.toEmbedding_apply, e.apply_eq_iff_eq,
      exists_eq_right, Finset.mem_image, finRange_formPerm_eq_finRotate, finRotate_pow_apply]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, hst⟩
      refine ⟨s, hs, e.injective ?_⟩
      simpa [e, zmodEquivFin_add] using hst
    · rintro ⟨s, hs, hst⟩
      refine ⟨e s, ⟨s, hs, rfl⟩, ?_⟩
      rw [← hst]
      exact (zmodEquivFin_add v s (h : ZMod v)).symm
  rw [hinter, Finset.card_map]
  exact hD₀_inter (h : ZMod v) hne

/-- Tight lower bound `M((q + 1)^2 + 1) ≥ (q^2 + q + 1)^2` for every odd prime power `q`. -/
theorem tight_lower_bound_nat {q : ℕ} (hq : IsPrimePow q) (hq_odd : Odd q) :
    (q ^ 2 + q + 1) ^ 2 ≤ maxEvenIntersecting ((q + 1) ^ 2 + 1) := by
  set v := q ^ 2 + q + 1
  have : NeZero v := ⟨by positivity⟩
  have hq2 : 2 ≤ q := hq.two_le
  have hv3 : 3 ≤ v := by dsimp [v]; nlinarith
  have hv_odd : Odd v := by
    obtain ⟨k, rfl⟩ := hq_odd
    exact ⟨2 * k ^ 2 + 3 * k + 1, by ring⟩
  obtain ⟨Dfin, hDfin_card, hDfin_inter⟩ := singerSet_exists hq
  let e : ZMod v ≃ Fin v := zmodEquivFin v
  let D : Finset (ZMod v) := Dfin.map e.symm.toEmbedding
  have hD_card : #D = q + 1 := by rw [Finset.card_map, hDfin_card]
  have hD_even : Even #D := by
    rw [hD_card]
    exact hq_odd.add_odd odd_one
  have hD_ne : D.Nonempty := Finset.card_pos.mp (by rw [hD_card]; omega)
  have hD_inter : ∀ d : ZMod v, d ≠ 0 → Odd #(D ∩ D.image (· + d)) := by
    intro d hd
    have hd_pos : 1 ≤ d.val := Nat.pos_of_ne_zero fun h0 ↦ hd ((ZMod.val_eq_zero d).mp h0)
    have hd_le : d.val ≤ v - 1 := Nat.le_sub_one_of_lt (ZMod.val_lt d)
    have hinter : D ∩ D.image (· + d) =
        (Dfin ∩ Dfin.image ((List.finRange v).formPerm ^ d.val)).map e.symm.toEmbedding := by
      ext t
      obtain ⟨y, rfl⟩ := e.symm.surjective t
      simp only [D, Finset.mem_inter, Finset.mem_map, Equiv.toEmbedding_apply,
        e.symm.apply_eq_iff_eq, exists_eq_right, Finset.mem_image, finRange_formPerm_eq_finRotate,
        finRotate_pow_apply]
      refine and_congr_right fun _ ↦ ?_
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, hst⟩
        refine ⟨s, hs, ?_⟩
        rw [← e.apply_symm_apply y, ← hst]
        dsimp only [e]
        rw [zmodEquivFin_add, Equiv.apply_symm_apply, ZMod.natCast_zmod_val]
      · rintro ⟨s, hs, hst⟩
        refine ⟨e.symm s, ⟨s, hs, rfl⟩, ?_⟩
        apply e.injective
        dsimp only [e]
        rw [Equiv.apply_symm_apply, zmodEquivFin_add, Equiv.apply_symm_apply]
        simpa [ZMod.natCast_zmod_val] using hst
    rw [hinter, Finset.card_map, hDfin_inter d.val hd_pos hd_le]
    exact odd_one
  have hF0 := isEvenIntersecting_diffSetCycleFamily hv3 hv_odd hD_even hD_inter
  have hcard0 := card_diffSetCycleFamily hv3 hD_ne
  have hn_eq : v + #D = (q + 1) ^ 2 + 1 := by
    rw [hD_card]
    dsimp [v]
    ring
  let F := (diffSetCycleFamily hv3 D).image (Equiv.permCongr (finCongr hn_eq))
  have hF : IsEvenIntersecting F := isEvenIntersecting_image_permCongr (finCongr hn_eq) hF0
  have hcardF : #F = v ^ 2 := by
    rw [Finset.card_image_of_injective _ (Equiv.permCongr (finCongr hn_eq)).injective, hcard0]
  rw [← hcardF]
  exact card_le_maxEvenIntersecting_of_isEvenIntersecting hF

/-- Tight lower bound in real form: for every odd prime power `q` and `n = (q + 1)^2 + 1`,
`M(n) ≥ (n - √(n - 1))^2`. -/
theorem tight_lower_bound {q : ℕ} (hq : IsPrimePow q) (hq_odd : Odd q) :
    let n : ℕ := (q + 1) ^ 2 + 1
    ((n : ℝ) - Real.sqrt ((n : ℝ) - 1)) ^ 2 ≤ (maxEvenIntersecting n : ℝ) := by
  dsimp only
  set n : ℕ := (q + 1) ^ 2 + 1
  have hn1 : (n : ℝ) - 1 = ((q : ℝ) + 1) ^ 2 := by
    dsimp [n]
    push_cast
    ring
  have hsqrt : Real.sqrt ((n : ℝ) - 1) = (q : ℝ) + 1 := by
    rw [hn1, Real.sqrt_sq (by positivity)]
  have hdiff : ((n : ℝ) - Real.sqrt ((n : ℝ) - 1)) ^ 2 = ((q ^ 2 + q + 1 : ℕ) : ℝ) ^ 2 := by
    rw [hsqrt]
    dsimp [n]
    push_cast
    ring
  rw [hdiff]
  have hnat : ((q ^ 2 + q + 1) ^ 2 : ℝ) ≤ (maxEvenIntersecting n : ℝ) := by
    exact_mod_cast tight_lower_bound_nat hq hq_odd
  simpa [n] using hnat

/-- Quantitative error estimate for `1 ≤ x`:
`x ^ 2 - (x - √(x - 1)) ^ 2 ≤ 2 * x ^ (3 / 2 : ℝ)`. -/
theorem tight_lower_bound_error_le {x : ℝ} (hx : 1 ≤ x) :
    x ^ 2 - (x - Real.sqrt (x - 1)) ^ 2 ≤ 2 * x ^ (3 / 2 : ℝ) := by
  have hx1 : 0 ≤ x - 1 := by linarith
  have hsq : Real.sqrt (x - 1) ^ 2 = x - 1 := Real.sq_sqrt hx1
  have hdiff : x ^ 2 - (x - Real.sqrt (x - 1)) ^ 2 =
      2 * x * Real.sqrt (x - 1) - (x - 1) := by
    linarith [show x ^ 2 - (x - Real.sqrt (x - 1)) ^ 2 =
      2 * x * Real.sqrt (x - 1) - Real.sqrt (x - 1) ^ 2 by ring]
  have hle1 : 2 * x * Real.sqrt (x - 1) - (x - 1) ≤ 2 * x * Real.sqrt x := by
    have hsqrt_le : Real.sqrt (x - 1) ≤ Real.sqrt x := Real.sqrt_le_sqrt (by linarith)
    nlinarith
  have hrpow : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by linarith), Real.rpow_one]
  linarith

/-- Explicit asymptotic form of the tight lower bound: for every odd prime power `q` and
`n = (q + 1)^2 + 1`, `M(n) ≥ n^2 - 2 * n^(3/2)`. -/
theorem tight_lower_bound_sub_sq {q : ℕ} (hq : IsPrimePow q) (hq_odd : Odd q) :
    let n : ℕ := (q + 1) ^ 2 + 1
    (n : ℝ) ^ 2 - 2 * (n : ℝ) ^ (3 / 2 : ℝ) ≤ (maxEvenIntersecting n : ℝ) := by
  dsimp only
  set n : ℕ := (q + 1) ^ 2 + 1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    dsimp [n]
    exact_mod_cast (by omega : 1 ≤ (q + 1) ^ 2 + 1)
  have h1 := tight_lower_bound hq hq_odd
  have h2 := tight_lower_bound_error_le hn1
  linarith

end TightLowerBound

end Papers.arxiv_2609_21645
