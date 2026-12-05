module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Dementiev, Fedor Pribytkov, Danil
   Sagunov, "Subexponential Algorithm for High Multiplicity Fair Division of Mixed Instances via
   Stereometry", arXiv:2607.09327, https://arxiv.org/abs/2607.09327. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2607_09327.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exhaustive Search for Three-Type Envy-Free Allocations (Algorithm 2)

This module formalizes the `ExhaustiveSearch` procedure (Algorithm 2, `main.tex:547-568`) and the
`IsEF` check (`main.tex:573-574`) from Section 3.1 of `arXiv:2607.09327`, using
`Cslib.Algorithms.Lean.TimeM` to record the exact number of candidate allocations tested.

## Main definitions

- `Papers.arxiv_2607_09327.itemSpaceSize`: `K = (k 0 + 1) * (k 1 + 1) * (k 2 + 1)`.
- `Papers.arxiv_2607_09327.boundedBundles`: finite list of all bundles `x ≤ k` componentwise.
- `Papers.arxiv_2607_09327.allAssignments`: enumerates all extensions of a fixed base allocation
  on a list of free agents with componentwise bound `k`.
- `Papers.arxiv_2607_09327.exhaustiveSearch`: Algorithm 2 in `TimeM ℕ (Option (α → Bundle))`.

## Main results

- `Papers.arxiv_2607_09327.exhaustiveSearch_sound`: any returned allocation is feasible for `k`,
  envy-free on `A`, and agrees with `X_F` on `F`.
- `Papers.arxiv_2607_09327.exhaustiveSearch_complete`: returns `some` whenever a feasible
  envy-free extension of `X_F` exists.
- `Papers.arxiv_2607_09327.exhaustiveSearch_time_le`: the number of tested candidates is at most
  `((k 0 + 1) * (k 1 + 1) * (k 2 + 1)) ^ (A \ F).card`.
- `Papers.arxiv_2607_09327.exhaustiveSearch_witness`: concrete non-vacuity witness.
-/

public section

namespace Papers.arxiv_2607_09327

open Cslib.Algorithms.Lean

/-- Number of bundles bounded componentwise by `k`: `K = (k 0 + 1) * (k 1 + 1) * (k 2 + 1)`. -/
@[expose] public def itemSpaceSize (k : Bundle) : ℕ :=
  (k 0 + 1) * (k 1 + 1) * (k 2 + 1)

public theorem itemSpaceSize_pos (k : Bundle) : 0 < itemSpaceSize k := by
  unfold itemSpaceSize
  positivity

/-- All bundles `x : Fin 3 → ℕ` satisfying `x t ≤ k t` for every `t : Fin 3`. -/
public def boundedBundles (k : Bundle) : List Bundle :=
  (List.range (k 0 + 1)).flatMap fun a ↦
    (List.range (k 1 + 1)).flatMap fun b ↦
      (List.range (k 2 + 1)).map fun c ↦ ![a, b, c]

public theorem length_boundedBundles (k : Bundle) :
    (boundedBundles k).length = itemSpaceSize k := by
  simp only [boundedBundles, itemSpaceSize, List.length_flatMap, List.length_map,
    List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
  ring

public theorem mem_boundedBundles_iff {k x : Bundle} :
    x ∈ boundedBundles k ↔ ∀ t : Fin 3, x t ≤ k t := by
  simp only [boundedBundles, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩ t
    fin_cases t <;> simp <;> omega
  · intro h
    refine ⟨x 0, Nat.lt_succ_of_le (h 0), x 1, Nat.lt_succ_of_le (h 1),
      x 2, Nat.lt_succ_of_le (h 2), ?_⟩
    funext t
    fin_cases t <;> rfl

/-- All assignments extending `base` outside `free` with bundles in `boundedBundles k` on `free`. -/
public def allAssignments {α : Type*} [DecidableEq α] :
    List α → Bundle → (α → Bundle) → List (α → Bundle)
  | [], _, base => [base]
  | a :: rest, k, base =>
      (boundedBundles k).flatMap fun b ↦
        (allAssignments rest k base).map fun f ↦ Function.update f a b

public theorem length_allAssignments {α : Type*} [DecidableEq α]
    (free : List α) (k : Bundle) (base : α → Bundle) :
    (allAssignments free k base).length = itemSpaceSize k ^ free.length := by
  induction free with
  | nil => simp [allAssignments]
  | cons a rest ih =>
      simp only [allAssignments, List.length_flatMap, List.length_map, ih,
        List.map_const', List.sum_replicate, smul_eq_mul, length_boundedBundles,
        List.length_cons, pow_succ']

public theorem allAssignments_agrees_outside {α : Type*} [DecidableEq α]
    {free : List α} {k : Bundle} {base X : α → Bundle}
    (hX : X ∈ allAssignments free k base) {i : α} (hi : i ∉ free) :
    X i = base i := by
  induction free generalizing X with
  | nil =>
      simp only [allAssignments, List.mem_singleton] at hX
      rw [hX]
  | cons a rest ih =>
      simp only [List.mem_cons, not_or] at hi
      simp only [allAssignments, List.mem_flatMap, List.mem_map] at hX
      rcases hX with ⟨b, _, f, hf, rfl⟩
      rw [Function.update_of_ne hi.1]
      exact ih hf hi.2

public theorem mem_allAssignments_of_bounds {α : Type*} [DecidableEq α]
    {free : List α} (hnodup : free.Nodup) {k : Bundle} {base X : α → Bundle}
    (hout : ∀ i, i ∉ free → X i = base i)
    (hbnd : ∀ i ∈ free, ∀ t : Fin 3, X i t ≤ k t) :
    X ∈ allAssignments free k base := by
  induction free generalizing X with
  | nil =>
      simp only [allAssignments, List.mem_singleton]
      funext i
      exact hout i List.not_mem_nil
  | cons a rest ih =>
      rw [List.nodup_cons] at hnodup
      simp only [allAssignments, List.mem_flatMap, List.mem_map]
      let f : α → Bundle := Function.update X a (base a)
      refine ⟨X a, mem_boundedBundles_iff.mpr (hbnd a List.mem_cons_self), f, ?_, ?_⟩
      · apply ih hnodup.2
        · intro i hi
          by_cases hia : i = a
          · subst hia; simp [f]
          · simp only [f, Function.update_of_ne hia]
            exact hout i (by simp [hia, hi])
        · intro i hi t
          have hia : i ≠ a := fun h ↦ hnodup.1 (h ▸ hi)
          simp only [f, Function.update_of_ne hia]
          exact hbnd i (List.mem_cons_of_mem a hi) t
      · funext i
        by_cases hia : i = a
        · subst hia; simp
        · simp [f, hia]

/-- Scan a finite list of candidate allocations inside `TimeM ℕ`, charging one unit of time per
tested candidate until one satisfies `P`. -/
public def searchList {β : Type*} (P : β → Prop) [DecidablePred P] :
    List β → TimeM ℕ (Option β)
  | [] => pure none
  | x :: xs => do
      TimeM.tick 1
      if P x then pure (some x) else searchList P xs

public theorem searchList_sound {β : Type*} {P : β → Prop} [DecidablePred P]
    {xs : List β} {x : β} (h : (searchList P xs).ret = some x) :
    x ∈ xs ∧ P x := by
  induction xs with
  | nil => simp [searchList] at h
  | cons y ys ih =>
      simp only [searchList, TimeM.ret_bind] at h
      split_ifs at h with hy
      · simp only [TimeM.ret_pure, Option.some.injEq] at h
        subst h
        exact ⟨List.mem_cons_self, hy⟩
      · obtain ⟨hmem, hP⟩ := ih h
        exact ⟨List.mem_cons_of_mem y hmem, hP⟩

public theorem searchList_complete {β : Type*} {P : β → Prop} [DecidablePred P]
    {xs : List β} {x : β} (hx : x ∈ xs) (hP : P x) :
    (searchList P xs).ret.isSome := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      simp only [searchList, TimeM.ret_bind]
      split_ifs with hy
      · simp
      · rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd hP hy
        · exact ih hmem

public theorem searchList_time_le {β : Type*} (P : β → Prop) [DecidablePred P] (xs : List β) :
    (searchList P xs).time ≤ xs.length := by
  induction xs with
  | nil => simp [searchList]
  | cons y ys ih =>
      simp only [searchList, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      split_ifs
      · simp
      · omega

/-- Algorithm 2 (`ExhaustiveSearch`, `main.tex:547-568`): tests all bounded extensions of `X_F`
on `A \ F` for feasibility and envy-freeness on `A`. -/
public noncomputable def exhaustiveSearch {α : Type*} [DecidableEq α]
    (v : α → Vec3) (A F : Finset α) (X_F : α → Bundle) (k : Bundle) :
    TimeM ℕ (Option (α → Bundle)) :=
  @searchList _ (fun X ↦ IsFeasible A k X ∧ IsEnvyFree v A X) (Classical.decPred _)
    (allAssignments (A \ F).toList k X_F)

/-- Soundness of Algorithm 2 (`ExhaustiveSearch`): if it returns `some X`, then `X` is feasible
for `k`, envy-free on `A`, and agrees with `X_F` on `F`. -/
public theorem exhaustiveSearch_sound {α : Type*} [DecidableEq α]
    {v : α → Vec3} {A F : Finset α} {X_F : α → Bundle} {k : Bundle} {X : α → Bundle}
    (h : (exhaustiveSearch v A F X_F k).ret = some X) :
    IsFeasible A k X ∧ IsEnvyFree v A X ∧ AgreesOn F X X_F := by
  unfold exhaustiveSearch at h
  obtain ⟨hmem, hfeas, hef⟩ := @searchList_sound _ _ (Classical.decPred _) _ _ h
  refine ⟨hfeas, hef, agreesOn_iff.mpr fun i hi ↦ ?_⟩
  refine allAssignments_agrees_outside hmem ?_
  simp [Finset.mem_toList, hi]

/-- Completeness of Algorithm 2 (`ExhaustiveSearch`): if there exists a feasible envy-free
allocation on `A` extending `X_F` on `F`, then `exhaustiveSearch` returns `some`. -/
public theorem exhaustiveSearch_complete {α : Type*} [DecidableEq α]
    {v : α → Vec3} {A F : Finset α} {X_F : α → Bundle} {k : Bundle}
    (hex : ∃ X : α → Bundle, IsFeasible A k X ∧ IsEnvyFree v A X ∧ AgreesOn F X X_F) :
    (exhaustiveSearch v A F X_F k).ret.isSome := by
  obtain ⟨X, hfeas, hef, hagree⟩ := hex
  let X' : α → Bundle := fun i ↦ if i ∈ A \ F then X i else X_F i
  have hX'_on_A : ∀ i ∈ A, X' i = X i := by
    intro i hi
    by_cases hiF : i ∈ F
    · have hnot : i ∉ A \ F := by simp [hiF]
      simp only [X', hnot, ↓reduceIte]
      exact (agreesOn_iff.mp hagree i hiF).symm
    · have hmem : i ∈ A \ F := Finset.mem_sdiff.mpr ⟨hi, hiF⟩
      simp only [X', hmem, ↓reduceIte]
  have hfeas' : IsFeasible A k X' := by
    rw [isFeasible_iff]
    intro t
    calc ∑ i ∈ A, X' i t = ∑ i ∈ A, X i t :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hX'_on_A i hi]
      _ = k t := isFeasible_iff.mp hfeas t
  have hef' : IsEnvyFree v A X' := by
    rw [isEnvyFree_iff]
    intro i hi j hj
    rw [hX'_on_A i hi, hX'_on_A j hj]
    exact isEnvyFree_iff.mp hef i hi j hj
  have hmem : X' ∈ allAssignments (A \ F).toList k X_F := by
    refine mem_allAssignments_of_bounds (Finset.nodup_toList _) ?_ ?_
    · intro i hi
      have hnot : i ∉ A \ F := by simpa [Finset.mem_toList] using hi
      simp only [X', hnot, ↓reduceIte]
    · intro i hi t
      have hmem' : i ∈ A \ F := by simpa [Finset.mem_toList] using hi
      have hiA : i ∈ A := (Finset.mem_sdiff.mp hmem').1
      rw [hX'_on_A i hiA]
      exact hfeas.isFeasibleLe.coord_le hiA t
  unfold exhaustiveSearch
  exact @searchList_complete _ _ (Classical.decPred _) _ _ hmem ⟨hfeas', hef'⟩

/-- Equivalence characterization of Algorithm 2 (`ExhaustiveSearch`). -/
public theorem exhaustiveSearch_isSome_iff {α : Type*} [DecidableEq α]
    {v : α → Vec3} {A F : Finset α} {X_F : α → Bundle} {k : Bundle} :
    (exhaustiveSearch v A F X_F k).ret.isSome ↔
      ∃ X : α → Bundle, IsFeasible A k X ∧ IsEnvyFree v A X ∧ AgreesOn F X X_F := by
  constructor
  · intro h
    obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp h
    exact ⟨X, exhaustiveSearch_sound hX⟩
  · exact exhaustiveSearch_complete

/-- Candidate-evaluation bound for Algorithm 2 (`ExhaustiveSearch`, `main.tex:571`):
at most `((k 0 + 1) * (k 1 + 1) * (k 2 + 1)) ^ |A \ F|` candidates are tested. -/
public theorem exhaustiveSearch_time_le {α : Type*} [DecidableEq α]
    (v : α → Vec3) (A F : Finset α) (X_F : α → Bundle) (k : Bundle) :
    (exhaustiveSearch v A F X_F k).time ≤ itemSpaceSize k ^ (A \ F).card := by
  unfold exhaustiveSearch
  refine (@searchList_time_le _ _ (Classical.decPred _) _).trans ?_
  rw [length_allAssignments, Finset.length_toList]

/-- Concrete non-vacuity witness for `exhaustiveSearch` with one fixed agent and one free agent. -/
public theorem exhaustiveSearch_witness :
    ∃ (v : Fin 2 → Vec3) (F : Finset (Fin 2)) (X_F : Fin 2 → Bundle) (k : Bundle),
      IsPosValuation v Finset.univ ∧
      F ⊆ Finset.univ ∧
      (exhaustiveSearch v Finset.univ F X_F k).ret.isSome ∧
      (exhaustiveSearch v Finset.univ F X_F k).time ≤ itemSpaceSize k := by
  let v : Fin 2 → Vec3 := ![WithLp.toLp 2 ![3, 1, 1], WithLp.toLp 2 ![1, 3, 1]]
  let X : Fin 2 → Bundle := ![![2, 1, 1], ![1, 2, 1]]
  let k : Bundle := ![3, 3, 2]
  let F : Finset (Fin 2) := {0}
  have hv : IsPosValuation v Finset.univ := by
    rw [isPosValuation_iff]
    intro i _ t; fin_cases i <;> fin_cases t <;> simp [v]
  have hfeas : IsFeasible Finset.univ k X := by
    rw [isFeasible_iff]
    intro t; fin_cases t <;> simp [X, k, Fin.sum_univ_two]
  have hef : IsEnvyFree v Finset.univ X := by
    rw [isEnvyFree_iff]
    intro i _ j _
    fin_cases i <;> fin_cases j <;> simp [utility_eq_sum, Fin.sum_univ_three, v, X] <;> norm_num
  have hcard : (Finset.univ \ F : Finset (Fin 2)).card = 1 := by decide
  refine ⟨v, F, X, k, hv, Finset.subset_univ F,
    exhaustiveSearch_complete ⟨X, hfeas, hef, AgreesOn.refl F X⟩, ?_⟩
  simpa [hcard] using exhaustiveSearch_time_le v Finset.univ F X k

end Papers.arxiv_2607_09327
