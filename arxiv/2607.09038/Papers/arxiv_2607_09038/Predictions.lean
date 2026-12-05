module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jabari Hastings, Marena Richter, "Optimal
   Metric Distortion for Learning-Augmented Matching on the Line", arXiv:2607.09038,
   https://arxiv.org/abs/2607.09038. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09038.Cleanup
public import Papers.arxiv_2607_09038.LowerBounds

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# OrderMatch with Predictions and Best-of-Both-Worlds Distortion

Formalization of Algorithm 2 (`alg:prediction-order-match`), Theorem `thm:prediction-best-of-both`,
and Corollary `cor:prediction-best-of-both` from Section 4 (`sec:predictions`, lines 552–702) of
Hastings and Richter, *Optimal Metric Distortion for Learning-Augmented Matching on the Line*
(`arXiv:2607.09038`), together with a concrete non-degenerate joint non-vacuity witness (`n = 3`).

## Main definitions

* `predictionOrderMatch`: Algorithm 2 (`alg:prediction-order-match`, *OrderMatch with Predictions*).
* `predictionMechanism`: `predictionOrderMatch` packaged as a learning-augmented mechanism
  `Profile n → Matching n → Matching n` for `n ≥ 2`.

## Main results

* `predictionOrderMatch_isOrderMatchWithReservedOutliers`: Algorithm 2 always outputs a matching in
  the family of Algorithm 1.
* `predictionOrderMatch_topKCost_le_pred`: adjacent-swap sorting shows
  `cost_k(M, d) ≤ cost_k(M̂, d)` for every consistent line metric `d` and every `k ≤ n`.
* `prediction_order_match_distortion_le`: `distortion_k(M, σ) ≤ min {distortion_k(M̂, σ), 3}`
  (`thm:prediction-best-of-both`).
* `prediction_order_match_best_of_both`: `consistency_k(F) = 1` and `robustness_k(F) = 3` for
  every `k ∈ {1, ..., n}` (`cor:prediction-best-of-both`).
* `nondegenerate_three_agent_witness`: concrete `n = 3` instance with an outlier item and shared
  top-choice block witnessing joint non-vacuity of all main definitions and theorems.
-/

public section

namespace Papers.arxiv_2607_09038

open scoped ENNReal
open Cslib.GameTheory.RandomAssignment (Profile)
open Cslib.Algorithms.Lean.StableMatching (Matching)

variable {n : ℕ}

/-! ### Algorithm 2 (`alg:prediction-order-match`) -/

section PredictionAlgorithm

private theorem idxOf_getElem_of_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) (i : ℕ) (hi : i < l.length) : l.idxOf (l[i]'hi) = i := by
  have hlt : l.idxOf (l[i]'hi) < l.length := List.idxOf_lt_length_of_mem (List.getElem_mem hi)
  exact (List.Nodup.getElem_inj_iff hnd).mp (List.getElem_idxOf hlt)

/-- Build a bijection from two duplicate-free lists `as`, `bs` of equal length paired with a base
matching `Mhat` that maps the complement of `as` bijectively to the complement of `bs` (namely
`as` is a permutation of `bs.map Mhat.symm`). -/
private def matchingFromLists (Mhat : Matching n) (bs as : List (Fin n))
    (hperm : as.Perm (bs.map Mhat.symm)) (hnd : bs.Nodup) : Matching n :=
  have hlen : as.length = bs.length := by simpa using hperm.length_eq
  have hnd_as : as.Nodup := hperm.nodup_iff.mpr (hnd.map Mhat.symm.injective)
  have hmem_iff : ∀ a : Fin n, a ∈ as ↔ Mhat a ∈ bs := fun a ↦ by
    rw [hperm.mem_iff, List.mem_map]
    constructor
    · rintro ⟨b, hb, hba⟩
      have : Mhat a = b := by rw [← hba]; simp
      exact this ▸ hb
    · intro h
      exact ⟨Mhat a, h, by simp⟩
  let f : Fin n → Fin n := fun a ↦
    if h : a ∈ as then bs[as.idxOf a]'(by rw [← hlen]; exact List.idxOf_lt_length_of_mem h)
    else Mhat a
  let g : Fin n → Fin n := fun b ↦
    if h : b ∈ bs then as[bs.idxOf b]'(by rw [hlen]; exact List.idxOf_lt_length_of_mem h)
    else Mhat.symm b
  { toFun := f
    invFun := g
    left_inv := fun a ↦ by
      dsimp only [f, g]
      by_cases ha : a ∈ as
      · have hidx_as : as.idxOf a < as.length := List.idxOf_lt_length_of_mem ha
        have hidx : as.idxOf a < bs.length := by omega
        have hb : bs[as.idxOf a]'hidx ∈ bs := List.getElem_mem hidx
        simp only [ha, ↓reduceDIte, hb, idxOf_getElem_of_nodup hnd _ hidx,
          List.getElem_idxOf hidx_as]
      · have hb : Mhat a ∉ bs := fun h ↦ ha ((hmem_iff a).mpr h)
        simp only [ha, hb, ↓reduceDIte, Equiv.symm_apply_apply]
    right_inv := fun b ↦ by
      dsimp only [f, g]
      by_cases hb : b ∈ bs
      · have hidx_bs : bs.idxOf b < bs.length := List.idxOf_lt_length_of_mem hb
        have hidx : bs.idxOf b < as.length := by omega
        have ha : as[bs.idxOf b]'hidx ∈ as := List.getElem_mem hidx
        simp only [hb, ↓reduceDIte, ha, idxOf_getElem_of_nodup hnd_as _ hidx,
          List.getElem_idxOf hidx_bs]
      · have ha : Mhat.symm b ∉ as := fun h ↦ hb (by simpa using (hmem_iff (Mhat.symm b)).mp h)
        simp only [hb, ha, ↓reduceDIte, Equiv.apply_symm_apply] }

private theorem matchingFromLists_congr_as (Mhat : Matching n) (bs : List (Fin n)) (hnd : bs.Nodup)
    {as₁ as₂ : List (Fin n)} (heq : as₁ = as₂)
    (hperm₁ : as₁.Perm (bs.map Mhat.symm)) (hperm₂ : as₂.Perm (bs.map Mhat.symm)) :
    matchingFromLists Mhat bs as₁ hperm₁ hnd = matchingFromLists Mhat bs as₂ hperm₂ hnd := by
  subst heq; rfl

private theorem matchingFromLists_apply_getElem (Mhat : Matching n) (bs as : List (Fin n))
    (hperm : as.Perm (bs.map Mhat.symm)) (hnd : bs.Nodup) (i : ℕ) (hi : i < as.length) :
    matchingFromLists Mhat bs as hperm hnd (as[i]'hi) =
      bs[i]'(by have := hperm.length_eq; simp at this; omega) := by
  have hnd_as : as.Nodup := hperm.nodup_iff.mpr (hnd.map Mhat.symm.injective)
  have hmem : as[i]'hi ∈ as := List.getElem_mem hi
  simp only [matchingFromLists, Equiv.coe_fn_mk, hmem, ↓reduceDIte,
    idxOf_getElem_of_nodup hnd_as i hi]

private theorem matchingFromLists_apply_of_notMem (Mhat : Matching n) (bs as : List (Fin n))
    (hperm : as.Perm (bs.map Mhat.symm)) (hnd : bs.Nodup) {a : Fin n} (ha : a ∉ as) :
    matchingFromLists Mhat bs as hperm hnd a = Mhat a := by
  simp only [matchingFromLists, Equiv.coe_fn_mk, ha, ↓reduceDIte]

private theorem matchingFromLists_init (Mhat : Matching n) (bs : List (Fin n)) (hnd : bs.Nodup) :
    matchingFromLists Mhat bs (bs.map Mhat.symm) List.Perm.rfl hnd = Mhat := by
  apply Equiv.ext
  intro a
  by_cases ha : a ∈ bs.map Mhat.symm
  · have hidx := List.idxOf_lt_length_of_mem ha
    have hget := matchingFromLists_apply_getElem Mhat bs (bs.map Mhat.symm) List.Perm.rfl hnd
      ((bs.map Mhat.symm).idxOf a) hidx
    rw [List.getElem_idxOf hidx] at hget
    rw [hget]
    have h2 : (bs.map Mhat.symm)[(bs.map Mhat.symm).idxOf a]'hidx = a := List.getElem_idxOf hidx
    rw [List.getElem_map] at h2
    have := congrArg Mhat h2
    simpa using this
  · exact matchingFromLists_apply_of_notMem Mhat bs (bs.map Mhat.symm) List.Perm.rfl hnd ha

private theorem matchingFromLists_swap_adjacent (Mhat : Matching n) (bs : List (Fin n))
    (hnd : bs.Nodup) (l₁ l₂ : List (Fin n)) (x y : Fin n)
    (hperm : (l₁ ++ x :: y :: l₂).Perm (bs.map Mhat.symm)) :
    let hperm' : (l₁ ++ y :: x :: l₂).Perm (bs.map Mhat.symm) :=
      ((List.Perm.swap x y l₂).append_left l₁).trans hperm
    matchingFromLists Mhat bs (l₁ ++ y :: x :: l₂) hperm' hnd =
      swapMatching (matchingFromLists Mhat bs (l₁ ++ x :: y :: l₂) hperm hnd) x y := by
  intro hperm'
  let as₁ := l₁ ++ x :: y :: l₂
  let as₂ := l₁ ++ y :: x :: l₂
  have hlen₁ : as₁.length = bs.length := by rw [hperm.length_eq, List.length_map]
  have hlen₂ : as₂.length = bs.length := by rw [hperm'.length_eq, List.length_map]
  have hi₁ : l₁.length < as₁.length := by simp [as₁]
  have hi₂ : l₁.length + 1 < as₁.length := by simp [as₁]
  have hj₁ : l₁.length < as₂.length := by simp [as₂]
  have hj₂ : l₁.length + 1 < as₂.length := by simp [as₂]
  have hx_get₁ : as₁[l₁.length]'hi₁ = x := by simp [as₁]
  have hy_get₁ : as₁[l₁.length + 1]'hi₂ = y := by simp [as₁]
  have hy_get₂ : as₂[l₁.length]'hj₁ = y := by simp [as₂]
  have hx_get₂ : as₂[l₁.length + 1]'hj₂ = x := by simp [as₂]
  have hMx : matchingFromLists Mhat bs as₁ hperm hnd x = bs[l₁.length]'(by omega) := by
    have h := matchingFromLists_apply_getElem Mhat bs as₁ hperm hnd l₁.length hi₁
    rwa [hx_get₁] at h
  have hMy : matchingFromLists Mhat bs as₁ hperm hnd y = bs[l₁.length + 1]'(by omega) := by
    have h := matchingFromLists_apply_getElem Mhat bs as₁ hperm hnd (l₁.length + 1) hi₂
    rwa [hy_get₁] at h
  have hM'y : matchingFromLists Mhat bs as₂ hperm' hnd y = bs[l₁.length]'(by omega) := by
    have h := matchingFromLists_apply_getElem Mhat bs as₂ hperm' hnd l₁.length hj₁
    rwa [hy_get₂] at h
  have hM'x : matchingFromLists Mhat bs as₂ hperm' hnd x = bs[l₁.length + 1]'(by omega) := by
    have h := matchingFromLists_apply_getElem Mhat bs as₂ hperm' hnd (l₁.length + 1) hj₂
    rwa [hx_get₂] at h
  apply Equiv.ext
  intro a
  by_cases hax : a = x
  · subst hax; rw [hM'x, swapMatching_apply_left, hMy]
  · by_cases hay : a = y
    · subst hay; rw [hM'y, swapMatching_apply_right, hMx]
    · rw [swapMatching_apply_of_ne _ hax hay]
      by_cases ha : a ∈ as₁
      · have hidx := List.idxOf_lt_length_of_mem ha
        have hget : as₁[as₁.idxOf a]'hidx = a := List.getElem_idxOf hidx
        have hne1 : as₁.idxOf a ≠ l₁.length := fun h ↦ by
          have : as₁[l₁.length]'hi₁ = a := by simpa [h] using hget
          rw [hx_get₁] at this; exact hax this.symm
        have hne2 : as₁.idxOf a ≠ l₁.length + 1 := fun h ↦ by
          have : as₁[l₁.length + 1]'hi₂ = a := by simpa [h] using hget
          rw [hy_get₁] at this; exact hay this.symm
        have hidx₂ : as₁.idxOf a < as₂.length := by omega
        have hget₂ : as₂[as₁.idxOf a]'hidx₂ = a := by
          rcases lt_or_gt_of_ne hne1 with hlt | hgt
          · have h1 : as₁[as₁.idxOf a]'hidx = l₁[as₁.idxOf a]'hlt := by
              simp [as₁, List.getElem_append_left hlt]
            have h2 : as₂[as₁.idxOf a]'hidx₂ = l₁[as₁.idxOf a]'hlt := by
              simp [as₂, List.getElem_append_left hlt]
            rw [h2, ← h1, hget]
          · have hgt2 : l₁.length + 1 < as₁.idxOf a := by omega
            have hlen_as₁ : as₁.length = l₁.length + l₂.length + 2 := by simp [as₁]; omega
            have hl₂ : as₁.idxOf a - l₁.length - 2 < l₂.length := by omega
            have hcons2 : ∀ (u v : Fin n) (m : ℕ) (_ : 2 ≤ m) (hml : m < (u :: v :: l₂).length),
                (u :: v :: l₂)[m]'hml = l₂[m - 2]'(by simp at hml; omega) := by
              intro u v m hm hml
              rcases m with _ | _ | k <;> [omega; omega; simp]
            have hge2 : 2 ≤ as₁.idxOf a - l₁.length := by omega
            have h1 : as₁[as₁.idxOf a]'hidx = l₂[as₁.idxOf a - l₁.length - 2]'hl₂ := by
              rw [show as₁[as₁.idxOf a]'hidx = (l₁ ++ x :: y :: l₂)[as₁.idxOf a]'hidx from rfl]
              rw [List.getElem_append_right (le_of_lt hgt)]
              exact hcons2 x y _ hge2 _
            have h2 : as₂[as₁.idxOf a]'hidx₂ = l₂[as₁.idxOf a - l₁.length - 2]'hl₂ := by
              rw [show as₂[as₁.idxOf a]'hidx₂ = (l₁ ++ y :: x :: l₂)[as₁.idxOf a]'hidx₂ from rfl]
              rw [List.getElem_append_right (le_of_lt hgt)]
              exact hcons2 y x _ hge2 _
            rw [h2, ← h1, hget]
        have hres₁ := matchingFromLists_apply_getElem Mhat bs as₁ hperm hnd (as₁.idxOf a) hidx
        have hres₂ := matchingFromLists_apply_getElem Mhat bs as₂ hperm' hnd (as₁.idxOf a) hidx₂
        rw [hget] at hres₁
        rw [hget₂] at hres₂
        rw [hres₁, hres₂]
      · have ha₂ : a ∉ as₂ := fun h ↦ ha (((List.Perm.swap x y l₂).append_left l₁).mem_iff.mp h)
        rw [matchingFromLists_apply_of_notMem Mhat bs as₁ hperm hnd ha,
          matchingFromLists_apply_of_notMem Mhat bs as₂ hperm' hnd ha₂]

/-- **Algorithm 2 (`alg:prediction-order-match`, OrderMatch with Predictions)**:
Reserves outlier items `B_out` for the agents predicted by `M̂`, refines the weak agent order `π_A`
on `A \ A_res` stably by the order of predicted items `M̂(a)` in `π_B` (via stable insertion sort
starting from `π_B.map M̂⁻¹`), and matches `A \ A_res` assortatively to `π_B`. -/
def predictionOrderMatch (σ : Profile n) (hn : 0 < n) (Mhat : Matching n) : Matching n :=
  let πB := recoverItemOrder σ hn
  if hnd : πB.Nodup then
    let leKey : Fin n → Fin n → Bool := fun a₁ a₂ ↦
      decide (πB.idxOf (topChoice σ a₁) ≤ πB.idxOf (topChoice σ a₂))
    let sortedAgents := (πB.map Mhat.symm).insertionSort (fun a₁ a₂ ↦ leKey a₁ a₂ = true)
    matchingFromLists Mhat πB sortedAgents (List.perm_insertionSort _ _) hnd
  else Mhat

/-- Algorithm 2 packaged as a learning-augmented mechanism `Profile n → Matching n → Matching n`
for `n ≥ 2`. -/
def predictionMechanism (hn : 2 ≤ n) : Profile n → Matching n → Matching n :=
  fun σ Mhat ↦ predictionOrderMatch σ (by omega) Mhat

/-- Every matching output by Algorithm 2 agrees with `M̂` on `A_res = {a | M̂(a) ∈ B_out}` and
belongs to the Algorithm 1 family (`IsOrderMatchWithReservedOutliers`). -/
theorem predictionOrderMatch_isOrderMatchWithReservedOutliers {d : LineMetric n} {σ : Profile n}
    (hd : d.Consistent σ) (hn : 0 < n) (Mhat : Matching n) :
    let A_res := Finset.univ.filter fun a : Fin n ↦ Mhat a ∈ outlierSet σ
    (∀ a ∈ A_res, predictionOrderMatch σ hn Mhat a = Mhat a) ∧
    IsOrderMatchWithReservedOutliers σ hn A_res (predictionOrderMatch σ hn Mhat) := by
  intro A_res
  let πB := recoverItemOrder σ hn
  have hspec := recoverItemOrder_spec hd hn
  have hnd : πB.Nodup := hspec.1
  have hmem : ∀ b, b ∈ πB ↔ b ∈ inlierSet σ := hspec.2.1
  let leKey : Fin n → Fin n → Prop := fun a₁ a₂ ↦
    πB.idxOf (topChoice σ a₁) ≤ πB.idxOf (topChoice σ a₂)
  let sortedAgents := (πB.map Mhat.symm).insertionSort (fun a₁ a₂ ↦ decide (leKey a₁ a₂) = true)
  have hM_eq : predictionOrderMatch σ hn Mhat =
      matchingFromLists Mhat πB sortedAgents (List.perm_insertionSort _ _) hnd := by
    simp [predictionOrderMatch, πB, hnd, sortedAgents, leKey]
  have hperm : sortedAgents.Perm (πB.map Mhat.symm) := List.perm_insertionSort _ _
  have hmem_sorted : ∀ a : Fin n, a ∈ sortedAgents ↔ a ∉ A_res := fun a ↦ by
    rw [hperm.mem_iff, List.mem_map]
    simp only [A_res, Finset.mem_filter, Finset.mem_univ, true_and, mem_outlierSet_iff, not_not]
    constructor
    · rintro ⟨b, hb, hba⟩
      have : Mhat a = b := by rw [← hba]; simp
      exact this ▸ (hmem b).mp hb
    · intro hin
      exact ⟨Mhat a, (hmem (Mhat a)).mpr hin, by simp⟩
  have hres_agree : ∀ a ∈ A_res, predictionOrderMatch σ hn Mhat a = Mhat a := by
    intro a ha
    rw [hM_eq]
    exact matchingFromLists_apply_of_notMem Mhat πB sortedAgents hperm hnd
      (by simpa [hmem_sorted] using ha)
  refine ⟨hres_agree, ?_, ?_⟩
  · intro a
    by_cases ha : a ∈ A_res
    · rw [hres_agree a ha]
      simp only [A_res, Finset.mem_filter, Finset.mem_univ, true_and]
    · have ha_mem : a ∈ sortedAgents := (hmem_sorted a).mpr ha
      have hidx := List.idxOf_lt_length_of_mem ha_mem
      have hget := matchingFromLists_apply_getElem Mhat πB sortedAgents hperm hnd
        (sortedAgents.idxOf a) hidx
      rw [List.getElem_idxOf hidx] at hget
      have hM_in : predictionOrderMatch σ hn Mhat a ∈ inlierSet σ := by
        rw [hM_eq, hget]
        exact (hmem _).mp (List.getElem_mem _)
      simp [ha, mem_outlierSet_iff, hM_in]
  · intro a₁ a₂ ha₁ ha₂ hpref
    rw [recoverWeakAgentOrder_prefers_iff] at hpref
    have hm1 : a₁ ∈ sortedAgents := (hmem_sorted a₁).mpr ha₁
    have hm2 : a₂ ∈ sortedAgents := (hmem_sorted a₂).mpr ha₂
    have hidx1 := List.idxOf_lt_length_of_mem hm1
    have hidx2 := List.idxOf_lt_length_of_mem hm2
    have hlen : sortedAgents.length = πB.length := by simpa using hperm.length_eq
    have hM1 : predictionOrderMatch σ hn Mhat a₁ = πB[sortedAgents.idxOf a₁]'(by omega) := by
      rw [hM_eq]
      have h := matchingFromLists_apply_getElem Mhat πB sortedAgents hperm hnd
        (sortedAgents.idxOf a₁) hidx1
      simpa [List.getElem_idxOf hidx1] using h
    have hM2 : predictionOrderMatch σ hn Mhat a₂ = πB[sortedAgents.idxOf a₂]'(by omega) := by
      rw [hM_eq]
      have h := matchingFromLists_apply_getElem Mhat πB sortedAgents hperm hnd
        (sortedAgents.idxOf a₂) hidx2
      simpa [List.getElem_idxOf hidx2] using h
    rw [hM1, hM2, idxOf_getElem_of_nodup hnd _ (by omega), idxOf_getElem_of_nodup hnd _ (by omega)]
    have hsorted : sortedAgents.Pairwise (fun x y ↦ decide (leKey x y) = true) :=
      List.pairwise_insertionSort (fun x y ↦ decide (leKey x y) = true) (πB.map Mhat.symm)
    by_contra hnot
    rcases eq_or_lt_of_le (not_lt.mp hnot) with hEq | hgt
    · have hget : sortedAgents[sortedAgents.idxOf a₂]'hidx2 =
          sortedAgents[sortedAgents.idxOf a₁]'hidx1 := by simp [hEq]
      have : a₂ = a₁ := by simpa [List.getElem_idxOf hidx1, List.getElem_idxOf hidx2] using hget
      subst this; exact lt_irrefl _ hpref
    · have hrel := List.pairwise_iff_getElem.mp hsorted _ _ hidx2 hidx1 hgt
      simp only [List.getElem_idxOf hidx1, List.getElem_idxOf hidx2, decide_eq_true_eq, leKey,
        πB] at hrel
      omega

/-- Adjacent-swap uncrossing invariant (`eq:prediction-swap-invariant`) for bubbling one element `a`
into its `orderedInsert` position within a suffix of `as`. -/
private theorem orderedInsert_topKCost_le {d : LineMetric n} {σ : Profile n} (hd : d.Consistent σ)
    (hn : 0 < n) (Mhat : Matching n) {k : ℕ} (hk : k ≤ n)
    (hsorted : (recoverItemOrder σ hn).Pairwise (fun x y ↦ d.itemPos x < d.itemPos y))
    (l₁ : List (Fin n)) (a : Fin n) (xs : List (Fin n))
    (hperm : (l₁ ++ a :: xs).Perm ((recoverItemOrder σ hn).map Mhat.symm)) :
    topKCost (matchingFromLists Mhat (recoverItemOrder σ hn)
        (l₁ ++ List.orderedInsert
          (fun x y ↦ decide ((recoverItemOrder σ hn).idxOf (topChoice σ x) ≤
            (recoverItemOrder σ hn).idxOf (topChoice σ y)) = true) a xs)
        (((List.perm_orderedInsert _ a xs).append_left l₁).trans hperm)
        (recoverItemOrder_spec hd hn).1) d k ≤
      topKCost (matchingFromLists Mhat (recoverItemOrder σ hn) (l₁ ++ a :: xs) hperm
        (recoverItemOrder_spec hd hn).1) d k := by
  let πB := recoverItemOrder σ hn
  let rel : Fin n → Fin n → Prop := fun x y ↦
    decide (πB.idxOf (topChoice σ x) ≤ πB.idxOf (topChoice σ y)) = true
  have hnd : πB.Nodup := (recoverItemOrder_spec hd hn).1
  have hmem : ∀ b, b ∈ πB ↔ b ∈ inlierSet σ := (recoverItemOrder_spec hd hn).2.1
  have hsorted' : πB.Pairwise (fun x y ↦ d.itemPos x < d.itemPos y) := hsorted
  have hagent := (recoverWeakAgentOrder_spec hd hmem hsorted').2
  induction xs generalizing l₁ with
  | nil =>
    exact le_of_eq (congrArg (fun M ↦ topKCost M d k)
      (matchingFromLists_congr_as Mhat πB hnd (by simp) _ _))
  | cons b ys ih =>
    by_cases hle : πB.idxOf (topChoice σ a) ≤ πB.idxOf (topChoice σ b)
    · have hins : List.orderedInsert rel a (b :: ys) = a :: b :: ys := by
        rw [List.orderedInsert_cons]; simp [rel, hle]
      exact le_of_eq (congrArg (fun M ↦ topKCost M d k)
        (matchingFromLists_congr_as Mhat πB hnd (by rw [hins]) _ _))
    · have hlt_idx : πB.idxOf (topChoice σ b) < πB.idxOf (topChoice σ a) := not_le.mp hle
      have hins : List.orderedInsert rel a (b :: ys) = b :: List.orderedInsert rel a ys := by
        rw [List.orderedInsert_cons]; simp [rel, hle]
      have hba : d.agentPos b < d.agentPos a :=
        hagent b a ((recoverWeakAgentOrder_prefers_iff σ πB b a).mpr hlt_idx)
      have hperm_mid : (l₁ ++ b :: a :: ys).Perm (πB.map Mhat.symm) :=
        ((List.Perm.swap a b ys).append_left l₁).trans hperm
      have hlen : (l₁ ++ a :: b :: ys).length = πB.length := by
        rw [hperm.length_eq, List.length_map]
      have hi1 : l₁.length < (l₁ ++ a :: b :: ys).length := by simp
      have hi2 : l₁.length + 1 < (l₁ ++ a :: b :: ys).length := by simp
      let Mcurr := matchingFromLists Mhat πB (l₁ ++ a :: b :: ys) hperm hnd
      let Mnext := matchingFromLists Mhat πB (l₁ ++ b :: a :: ys) hperm_mid hnd
      have hMa : Mcurr a = πB[l₁.length]'(by omega) := by
        have h := matchingFromLists_apply_getElem Mhat πB (l₁ ++ a :: b :: ys) hperm hnd
          l₁.length hi1
        simpa [Mcurr] using h
      have hMb : Mcurr b = πB[l₁.length + 1]'(by omega) := by
        have h := matchingFromLists_apply_getElem Mhat πB (l₁ ++ a :: b :: ys) hperm hnd
          (l₁.length + 1) hi2
        simpa [Mcurr] using h
      have hitem_lt : d.itemPos (Mcurr a) < d.itemPos (Mcurr b) := by
        rw [hMa, hMb]
        exact List.pairwise_iff_getElem.mp hsorted' l₁.length (l₁.length + 1)
          (by omega) (by omega) (by omega)
      have hswap_eq : Mnext = swapMatching Mcurr b a := by
        have h := matchingFromLists_swap_adjacent Mhat πB hnd l₁ ys a b hperm
        simpa [Mnext, Mcurr, swapMatching_symm] using h
      have hstep : topKCost Mnext d k ≤ topKCost Mcurr d k := by
        rw [hswap_eq]
        exact uncrossing_topKCost_le Mcurr d hba hitem_lt hk
      have hperm_assoc : ((l₁ ++ [b]) ++ a :: ys).Perm (πB.map Mhat.symm) := by
        simpa [List.append_assoc] using hperm_mid
      have hrec := ih (l₁ ++ [b]) hperm_assoc
      have hrec_eq : matchingFromLists Mhat πB
          ((l₁ ++ [b]) ++ List.orderedInsert rel a ys)
          (((List.perm_orderedInsert rel a ys).append_left (l₁ ++ [b])).trans hperm_assoc) hnd =
        matchingFromLists Mhat πB (l₁ ++ List.orderedInsert rel a (b :: ys))
          (((List.perm_orderedInsert rel a (b :: ys)).append_left l₁).trans hperm) hnd :=
        matchingFromLists_congr_as Mhat πB hnd (by rw [hins]; simp [List.append_assoc]) _ _
      have hmid_eq : matchingFromLists Mhat πB ((l₁ ++ [b]) ++ a :: ys) hperm_assoc hnd = Mnext :=
        matchingFromLists_congr_as Mhat πB hnd (by simp [List.append_assoc]) _ _
      rw [hrec_eq, hmid_eq] at hrec
      exact hrec.trans hstep

private theorem insertionSort_topKCost_le {d : LineMetric n} {σ : Profile n} (hd : d.Consistent σ)
    (hn : 0 < n) (Mhat : Matching n) {k : ℕ} (hk : k ≤ n)
    (hsorted : (recoverItemOrder σ hn).Pairwise (fun x y ↦ d.itemPos x < d.itemPos y))
    (l₁ xs : List (Fin n))
    (hperm : (l₁ ++ xs).Perm ((recoverItemOrder σ hn).map Mhat.symm)) :
    topKCost (matchingFromLists Mhat (recoverItemOrder σ hn)
        (l₁ ++ xs.insertionSort
          (fun x y ↦ decide ((recoverItemOrder σ hn).idxOf (topChoice σ x) ≤
            (recoverItemOrder σ hn).idxOf (topChoice σ y)) = true))
        (((List.perm_insertionSort _ xs).append_left l₁).trans hperm)
        (recoverItemOrder_spec hd hn).1) d k ≤
      topKCost (matchingFromLists Mhat (recoverItemOrder σ hn) (l₁ ++ xs) hperm
        (recoverItemOrder_spec hd hn).1) d k := by
  let πB := recoverItemOrder σ hn
  let rel : Fin n → Fin n → Prop := fun x y ↦
    decide (πB.idxOf (topChoice σ x) ≤ πB.idxOf (topChoice σ y)) = true
  have hnd : πB.Nodup := (recoverItemOrder_spec hd hn).1
  induction xs generalizing l₁ with
  | nil =>
    exact le_of_eq (congrArg (fun M ↦ topKCost M d k)
      (matchingFromLists_congr_as Mhat πB hnd (by simp) _ _))
  | cons a ys ih =>
    have hperm_assoc : ((l₁ ++ [a]) ++ ys).Perm (πB.map Mhat.symm) := by
      simpa [List.append_assoc] using hperm
    have hstep1 := ih (l₁ ++ [a]) hperm_assoc
    have hperm_mid : (l₁ ++ a :: ys.insertionSort rel).Perm (πB.map Mhat.symm) := by
      simpa [List.append_assoc] using
        ((List.perm_insertionSort rel ys).append_left (l₁ ++ [a])).trans hperm_assoc
    have hstep2 := orderedInsert_topKCost_le hd hn Mhat hk hsorted l₁ a (ys.insertionSort rel)
      hperm_mid
    have h1 : matchingFromLists Mhat πB ((l₁ ++ [a]) ++ ys.insertionSort rel)
        (((List.perm_insertionSort rel ys).append_left (l₁ ++ [a])).trans hperm_assoc) hnd =
      matchingFromLists Mhat πB (l₁ ++ a :: ys.insertionSort rel) hperm_mid hnd :=
      matchingFromLists_congr_as Mhat πB hnd (by simp [List.append_assoc]) _ _
    have h2 : matchingFromLists Mhat πB ((l₁ ++ [a]) ++ ys) hperm_assoc hnd =
      matchingFromLists Mhat πB (l₁ ++ a :: ys) hperm hnd :=
      matchingFromLists_congr_as Mhat πB hnd (by simp [List.append_assoc]) _ _
    have h3 : matchingFromLists Mhat πB
        (l₁ ++ List.orderedInsert rel a (ys.insertionSort rel))
        (((List.perm_orderedInsert rel a (ys.insertionSort rel)).append_left l₁).trans hperm_mid)
        hnd =
      matchingFromLists Mhat πB (l₁ ++ (a :: ys).insertionSort rel)
        (((List.perm_insertionSort rel (a :: ys)).append_left l₁).trans hperm) hnd :=
      matchingFromLists_congr_as Mhat πB hnd (by rw [List.insertionSort_cons]) _ _
    rw [h1, h2] at hstep1
    rw [h3] at hstep2
    exact hstep2.trans hstep1

/-- For every consistent line metric `d`, every predicted matching `M̂`, and every `k ≤ n`,
Algorithm 2 satisfies `cost_k(M, d) ≤ cost_k(M̂, d)`. -/
theorem predictionOrderMatch_topKCost_le_pred {d : LineMetric n} {σ : Profile n}
    (hd : d.Consistent σ) (hn : 0 < n) (Mhat : Matching n) {k : ℕ} (hk : k ≤ n) :
    topKCost (predictionOrderMatch σ hn Mhat) d k ≤ topKCost Mhat d k := by
  wlog hsorted : (recoverItemOrder σ hn).Pairwise
      (fun x y ↦ d.itemPos x < d.itemPos y) generalizing d
  · have hrev : (recoverItemOrder σ hn).Pairwise (fun x y ↦ d.itemPos y < d.itemPos x) :=
      (recoverItemOrder_spec hd hn).2.2.resolve_left hsorted
    have hsorted' : (recoverItemOrder σ hn).Pairwise
        (fun x y ↦ d.reflect.itemPos x < d.reflect.itemPos y) :=
      hrev.imp fun h ↦ by simpa [LineMetric.reflect_itemPos] using h
    simpa using this (LineMetric.consistent_reflect_iff.mpr hd) hsorted'
  let πB := recoverItemOrder σ hn
  let rel : Fin n → Fin n → Prop := fun x y ↦
    decide (πB.idxOf (topChoice σ x) ≤ πB.idxOf (topChoice σ y)) = true
  have hnd : (recoverItemOrder σ hn).Nodup := (recoverItemOrder_spec hd hn).1
  have hstep := insertionSort_topKCost_le hd hn Mhat hk hsorted [] (πB.map Mhat.symm) List.Perm.rfl
  have hlhs : matchingFromLists Mhat πB
      ([] ++ (πB.map Mhat.symm).insertionSort rel)
      (((List.perm_insertionSort rel _).append_left []).trans List.Perm.rfl) hnd =
    predictionOrderMatch σ hn Mhat := by
    simp only [predictionOrderMatch, hnd, ↓reduceDIte]
    exact matchingFromLists_congr_as Mhat πB hnd (List.nil_append _) _ _
  have hrhs : matchingFromLists Mhat πB ([] ++ πB.map Mhat.symm) List.Perm.rfl hnd = Mhat := by
    simpa using matchingFromLists_init Mhat πB hnd
  rw [hlhs, hrhs] at hstep
  exact hstep

/-- Per-metric distortion bound for Algorithm 2:
`distortion_k(M, d) ≤ min {distortion_k(M̂, d), 3}` for every `d ∈ ρ(σ)`. -/
theorem prediction_order_match_metric_distortion_le {d : LineMetric n} {σ : Profile n}
    (hd : d.Consistent σ) (hn : 0 < n) (Mhat : Matching n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    distortion (predictionOrderMatch σ hn Mhat) d k ≤ min (distortion Mhat d k) 3 := by
  refine le_min ?_ ?_
  · exact distortion_le_distortion hk1 hkn
      (predictionOrderMatch_topKCost_le_pred hd hn Mhat hkn)
  · have hAlg1 := (predictionOrderMatch_isOrderMatchWithReservedOutliers hd hn Mhat).2
    have hle := distortion_le_of_mul hk1 hkn (reserved_outliers_topKCost_le hd hn hAlg1 hkn)
    simpa using hle

/-- **Theorem (`thm:prediction-best-of-both`)**:
For every instance `σ` and predicted perfect matching `M̂`, letting `M` be the matching returned by
Algorithm 2 (`alg:prediction-order-match`) on `(σ, M̂)` and `η_k = distortion_k(M̂, σ)`,
`distortion_k(M, σ) ≤ min {η_k, 3}` for every `k ∈ {1, ..., n}`. -/
theorem prediction_order_match_distortion_le (σ : Profile n) (hn : 0 < n) (Mhat : Matching n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    instanceDistortion (predictionOrderMatch σ hn Mhat) σ k ≤
      min (instanceDistortion Mhat σ k) 3 := by
  rw [instanceDistortion_le_iff]
  intro d hd
  have hmet := prediction_order_match_metric_distortion_le hd hn Mhat hk1 hkn
  exact hmet.trans (min_le_min_right 3 (distortion_le_instanceDistortion hd k))

/-- **Corollary (`cor:prediction-best-of-both`, Best of both worlds)**:
For every `n ≥ 2` and every `k ∈ {1, ..., n}`, the mechanism `F = predictionMechanism hn` defined
in Algorithm 2 satisfies `consistency_k(F) = 1` and `robustness_k(F) = 3`. -/
theorem prediction_order_match_best_of_both (hn : 2 ≤ n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    consistency (predictionMechanism hn) k = 1 ∧ robustness (predictionMechanism hn) k = 3 := by
  have hn0 : 0 < n := by omega
  constructor
  · apply le_antisymm
    · rw [consistency_le_iff]
      intro σ Mhat d hd hopt
      have hmet := prediction_order_match_metric_distortion_le hd hn0 Mhat hk1 hkn
      have h1 : distortion Mhat d k = 1 := distortion_eq_one_of_isOptimal hk1 hkn hopt
      exact hmet.trans (by rw [h1]; exact min_le_left 1 3)
    · -- Witness a consistent instance and optimal prediction `M^*` to prove `1 ≤ consistency`.
      let d₀ : LineMetric n :=
        { agentPos := fun i ↦ (2 * i.val : ℝ)
          itemPos := fun j ↦ (2 * j.val + 1 : ℝ)
          injective := by
            intro u v huv
            cases u with
            | inl i =>
              cases v with
              | inl i' =>
                congr 1; apply Fin.ext
                simp only [Sum.elim_inl] at huv
                have : (i.val : ℝ) = (i'.val : ℝ) := by linarith
                exact_mod_cast this
              | inr j =>
                exfalso; simp only [Sum.elim_inl, Sum.elim_inr] at huv
                have h2 : (2 * i.val : ℕ) = 2 * j.val + 1 := by exact_mod_cast huv
                omega
            | inr j =>
              cases v with
              | inl i =>
                exfalso; simp only [Sum.elim_inl, Sum.elim_inr] at huv
                have h2 : (2 * j.val + 1 : ℕ) = 2 * i.val := by exact_mod_cast huv
                omega
              | inr j' =>
                congr 1; apply Fin.ext
                simp only [Sum.elim_inr] at huv
                have : (j.val : ℝ) = (j'.val : ℝ) := by linarith
                exact_mod_cast this }
      let σ₀ : Profile n := fun a ↦ Tuple.sort (fun b : Fin n ↦ d₀.dist a b)
      have hd₀ : d₀.Consistent σ₀ := by
        intro a b c hpref
        have hle : (Tuple.sort (d₀.dist a)).symm b ≤ (Tuple.sort (d₀.dist a)).symm c :=
          le_of_lt hpref
        simpa using Tuple.monotone_sort (d₀.dist a) hle
      have hopt₀ : IsOptimalFor d₀ k (assortativeMatching d₀) :=
        isOptimalFor_assortativeMatching d₀ hkn
      refine (one_le_distortion (predictionMechanism hn σ₀ (assortativeMatching d₀))
        d₀ hk1 hkn).trans ?_
      exact distortion_le_consistency hd₀ hopt₀
  · apply le_antisymm
    · rw [robustness_le_iff]
      intro σ Mhat d hd
      exact (prediction_order_match_metric_distortion_le hd hn0 Mhat hk1 hkn).trans
        (min_le_right _ 3)
    · exact robustness_ge_three hn hk1 hkn (predictionMechanism hn)

end PredictionAlgorithm

/-! ### Non-degenerate joint non-vacuity witness (`n = 3`) -/

section NonVacuityWitness

/-- Concrete non-degenerate `n = 3` instance (`b₀ = -10` outlier, `b₁ = 0`, `b₂ = 1`, agents
`a₀ = -0.2`, `a₁ = -0.1`, `a₂ = 0.9`) witnessing joint non-vacuity of `LineMetric.Consistent`,
nonempty `outlierSet`, multi-agent top-choice blocks, `IsOrderMatchWithReservedOutliers`,
and `prediction_order_match_distortion_le`. -/
theorem nondegenerate_three_agent_witness :
    ∃ (d : LineMetric 3) (σ : Profile 3) (Mhat : Matching 3),
      d.Consistent σ ∧
      (outlierSet σ).Nonempty ∧
      (∃ a₁ a₂ : Fin 3, a₁ ≠ a₂ ∧ topChoice σ a₁ = topChoice σ a₂) ∧
      (∃ a₁ a₂ : Fin 3, topChoice σ a₁ ≠ topChoice σ a₂) ∧
      instanceDistortion (predictionOrderMatch σ (by omega) Mhat) σ 2 ≤
        min (instanceDistortion Mhat σ 2) 3 := by
  let aPos : Fin 3 → ℝ := ![-0.2, -0.1, 0.9]
  let bPos : Fin 3 → ℝ := ![-10, 0, 1]
  have hinj : Function.Injective (Sum.elim aPos bPos) := by
    intro u v huv
    cases u with
    | inl i =>
      cases v with
      | inl i' =>
        fin_cases i <;> fin_cases i' <;> simp_all [aPos] <;> norm_num at huv
      | inr j =>
        exfalso; fin_cases i <;> fin_cases j <;> simp_all [aPos, bPos] <;> norm_num at huv
    | inr j =>
      cases v with
      | inl i =>
        exfalso; fin_cases j <;> fin_cases i <;> simp_all [aPos, bPos] <;> norm_num at huv
      | inr j' =>
        fin_cases j <;> fin_cases j' <;> simp_all [bPos] <;> norm_num at huv
  let d : LineMetric 3 := ⟨aPos, bPos, hinj⟩
  let p1 : Equiv.Perm (Fin 3) := (Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)
  let p2 : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 2
  let σ : Profile 3 := ![p1, p1, p2]
  have hd : d.Consistent σ := by
    intro a b c hpref
    revert hpref
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      · intro hpref
        first
        | (exfalso; revert hpref; decide)
        | (simp only [LineMetric.dist_eq_abs_sub, d, aPos, bPos, Fin.zero_eta, Fin.mk_one,
            Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]; norm_num)
  have htop0 : topChoice σ 0 = 1 := by
    apply (σ 0).symm.injective; rw [topChoice_rank]; decide
  have htop1 : topChoice σ 1 = 1 := by
    apply (σ 1).symm.injective; rw [topChoice_rank]; decide
  have htop2 : topChoice σ 2 = 2 := by
    apply (σ 2).symm.injective; rw [topChoice_rank]; decide
  have hout : (0 : Fin 3) ∈ outlierSet σ := by
    rw [mem_outlierSet_iff_extremes hd (by omega)]
    have hbL : leftExtreme d σ (by omega) = 1 := by
      have hmem := leftExtreme_mem d σ (by omega)
      have hle := leftExtreme_le d σ (by omega) (htop0 ▸ topChoice_mem_topChoiceSet σ 0)
      rcases mem_topChoiceSet_iff.mp hmem with ⟨a, ha⟩
      fin_cases a
      · change topChoice σ 0 = _ at ha; rw [← ha, htop0]
      · change topChoice σ 1 = _ at ha; rw [← ha, htop1]
      · exfalso
        change topChoice σ 2 = _ at ha
        rw [← ha, htop2] at hle
        simp [d, bPos] at hle
        norm_num at hle
    have hbR : rightExtreme d σ (by omega) = 2 := by
      have hmem := rightExtreme_mem d σ (by omega)
      have hle := le_rightExtreme d σ (by omega) (htop2 ▸ topChoice_mem_topChoiceSet σ 2)
      rcases mem_topChoiceSet_iff.mp hmem with ⟨a, ha⟩
      fin_cases a
      · exfalso
        change topChoice σ 0 = _ at ha
        rw [← ha, htop0] at hle
        simp [d, bPos] at hle
        norm_num at hle
      · exfalso
        change topChoice σ 1 = _ at ha
        rw [← ha, htop1] at hle
        simp [d, bPos] at hle
        norm_num at hle
      · change topChoice σ 2 = _ at ha; rw [← ha, htop2]
    intro a
    rw [hbL, hbR]
    fin_cases a <;> decide
  exact ⟨d, σ, p1, hd, ⟨0, hout⟩, ⟨0, 1, by decide, by rw [htop0, htop1]⟩,
    ⟨0, 2, by rw [htop0, htop2]; decide⟩,
    prediction_order_match_distortion_le σ (by omega) p1 (by omega) (by omega)⟩

end NonVacuityWitness

end Papers.arxiv_2607_09038
