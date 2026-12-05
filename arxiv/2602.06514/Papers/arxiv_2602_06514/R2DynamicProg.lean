module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danny Hermelin, Dvir Shabtay, "Fast
   Makespan Minimization via Short ILPs", arXiv:2602.06514, https://arxiv.org/abs/2602.06514.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_06514/README.md.
-/

public import Papers.arxiv_2602_06514.R2Proximity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proximity-Restricted Dynamic Programming Decision Procedure for `R2 || C_max`

This module builds the second half of our unconditional `R2 || C_max` solver
(Corollary 1, `main.tex:510-512`) on top of `R2Proximity`:

* Prefix-cap majorization (`exists_capForward_ge_value`, `exists_capForward_le_value`): among all
  items of a fixed weight `a`, retaining only the top `2 P` highest-value available items to add
  (and the bottom `2 P` lowest-value greedy items to remove) suffices to realize any
  proximity-bounded perturbation `‖x* - g‖₁ ≤ 2 P - 1`.
* Exact 1D knapsack DP tables (`dpAdd`, `dpRemInf`) using an unsigned sentinel `INF = 2 P³ + 1`
  so that the Word-RAM implementation executes branch-free `min` / `max` inner loops.
* Exact decision equivalence (`dpDecide_iff_exists_schedule`) and binary-search bounds
  (`optMakespanR2_le_iff`, `optMakespanR2_le_min_sums`, `optMakespanR2_eq_zero_of_pMax_zero`),
  plus permutation invariance (`validTypeList_of_perm`, `rawTypeList_spec`) for Word-RAM sorting.
-/

public section

namespace Papers.arxiv_2602_06514

open Finset

/-! ## General List Helpers -/

private lemma list_filter_map_comm {α β : Type*} (l : List α) (f : α → β) (p : β → Bool) :
    (l.map f).filter p = (l.filter (fun x => p (f x))).map f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons]
    split_ifs <;> simp [ih]

private lemma sublist_sum_le {l₁ l₂ : List ℕ} (h : List.Sublist l₁ l₂) : l₁.sum ≤ l₂.sum := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih => simp only [List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.sum_cons]; omega

private lemma list_sum_map_eq_fin_sum {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i.val] := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Fin.sum_univ_succ]
    simp

private lemma sum_toFinset_eq_sum_fin {α : Type*} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (f : α → ℕ) :
    ∑ x ∈ l.toFinset, f x = ∑ i : Fin l.length, f l[i.val] := by
  rw [← list_sum_map_eq_fin_sum]
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hnot : x ∉ xs.toFinset := by simpa using hnd.1
    rw [List.toFinset_cons, Finset.sum_insert hnot, List.map_cons, List.sum_cons, ih hnd.2]

/-- Any `target ≤ ∑ f` can be realized by a coordinatewise smaller vector `e ≤ f`. -/
private lemma exists_le_sum_eq {m : ℕ} (f : Fin m → ℕ) (target : ℕ)
    (ht : target ≤ ∑ i : Fin m, f i) :
    ∃ e : Fin m → ℕ, (∀ i, e i ≤ f i) ∧ (∑ i : Fin m, e i) = target := by
  induction m generalizing target with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.le_zero] at ht
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [ht]⟩
  | succ m ih =>
    rw [Fin.sum_univ_succ] at ht
    let e0 := min (f 0) target
    have hrem : target - e0 ≤ ∑ i : Fin m, f i.succ := by omega
    obtain ⟨eTail, hle, hsum⟩ := ih (fun i => f i.succ) (target - e0) hrem
    refine ⟨Fin.cases e0 eTail, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simp [e0]
      | succ i' => simpa using hle i'
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, hsum]
      omega

/-! ## Prefix-Cap Majorization for Fixed-Weight Items -/

/-- Greedily cap a list of available item counts `avail` so their prefix sum is at most `cap`. -/
def prefixCap : List ℕ → ℕ → List ℕ
  | [], _ => []
  | av :: rest, cap => min av cap :: prefixCap rest (cap - min av cap)

@[simp]
theorem length_prefixCap (avail : List ℕ) (cap : ℕ) :
    (prefixCap avail cap).length = avail.length := by
  induction avail generalizing cap with
  | nil => simp [prefixCap]
  | cons _ _ ih => simp [prefixCap, ih]

/-- Majorization for descending values: any selection `d ≤ avail` of total size `≤ cap` can be
replaced by `d' ≤ prefixCap avail cap` of the exact same total size and at least as large total
value. -/
private lemma exists_prefix_ge_value (vals avail : List ℕ) (hlen : vals.length = avail.length)
    (hdesc : vals.Pairwise (· ≥ ·)) (cap : ℕ) (d : Fin avail.length → ℕ)
    (hd_le : ∀ i, d i ≤ avail[i.val]) (hd_sum : (∑ i, d i) ≤ cap) :
    ∃ d' : Fin avail.length → ℕ,
      (∀ i, d' i ≤ (prefixCap avail cap)[i.val]'(by rw [length_prefixCap]; exact i.isLt)) ∧
      (∑ i, d' i) = (∑ i, d i) ∧
      (∑ i, vals[i.val]'(by omega) * d i) ≤ (∑ i, vals[i.val]'(by omega) * d' i) := by
  induction avail generalizing vals cap with
  | nil => exact ⟨d, fun i => Fin.elim0 i, rfl, le_rfl⟩
  | cons av rest ih =>
    cases vals with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.pairwise_cons] at hdesc
      let dTail : Fin rest.length → ℕ := fun i => d i.succ
      have hsum_split : (∑ i : Fin (av :: rest).length, d i) = d 0 + ∑ i, dTail i := by
        simp only [List.length_cons]
        rw [Fin.sum_univ_succ]
      let take0 := min av (∑ i, d i)
      let rem := (∑ i, d i) - take0
      have hd0_le : d 0 ≤ av := hd_le 0
      have hrem_le_tail : rem ≤ ∑ i, dTail i := by omega
      have hrem_le_cap : rem ≤ cap - min av cap := by omega
      obtain ⟨eTail, he_le_d, he_sum⟩ := exists_le_sum_eq dTail rem hrem_le_tail
      obtain ⟨dTail', hdTail'_le, hdTail'_sum, hdTail'_val⟩ :=
        ih vs hlen hdesc.2 (cap - min av cap) eTail
          (fun i => (he_le_d i).trans (hd_le i.succ)) (by omega)
      let d' : Fin (av :: rest).length → ℕ := Fin.cases take0 dTail'
      refine ⟨d', ?_, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero =>
          simp only [d', Fin.cases_zero, Fin.val_zero, prefixCap, List.getElem_cons_zero]
          omega
        | succ i' =>
          simpa only [d', Fin.cases_succ, Fin.val_succ, prefixCap, List.getElem_cons_succ] using
            hdTail'_le i'
      · simp only [List.length_cons]
        rw [Fin.sum_univ_succ]
        simp only [d', Fin.cases_zero, Fin.cases_succ, hdTail'_sum, he_sum]
        dsimp only [take0, rem]
        simp only [List.length_cons]
        omega
      · simp only [List.length_cons]
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [d', Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_succ,
          List.getElem_cons_zero, List.getElem_cons_succ]
        have hdiff_sum : (∑ i : Fin rest.length, (dTail i - eTail i)) = take0 - d 0 := by
          have hadd : (∑ i : Fin rest.length, (dTail i - eTail i)) + ∑ i, eTail i =
              ∑ i, dTail i := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (he_le_d i)
          omega
        have hshift : ∑ i : Fin rest.length, vs[i.val]'(by omega) * dTail i ≤
            v * (take0 - d 0) + ∑ i : Fin rest.length, vs[i.val]'(by omega) * eTail i := by
          have h1 : ∑ i : Fin rest.length, vs[i.val]'(by omega) * dTail i =
              (∑ i : Fin rest.length, vs[i.val]'(by omega) * (dTail i - eTail i)) +
              ∑ i : Fin rest.length, vs[i.val]'(by omega) * eTail i := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Nat.mul_add, Nat.sub_add_cancel (he_le_d i)]
          have h2 : ∑ i : Fin rest.length, vs[i.val]'(by omega) * (dTail i - eTail i) ≤
              v * (take0 - d 0) := by
            calc ∑ i : Fin rest.length, vs[i.val]'(by omega) * (dTail i - eTail i)
                ≤ ∑ i : Fin rest.length, v * (dTail i - eTail i) :=
                  Finset.sum_le_sum fun i _ =>
                    Nat.mul_le_mul_right _ (hdesc.1 _ (List.getElem_mem (by omega)))
              _ = v * ∑ i, (dTail i - eTail i) := (Finset.mul_sum _ _ _).symm
              _ = v * (take0 - d 0) := by rw [hdiff_sum]
          omega
        have hv_split : v * take0 = v * d 0 + v * (take0 - d 0) := by
          rw [← Nat.mul_add, Nat.add_sub_of_le (by omega : d 0 ≤ take0)]
        have htail_val' : ∑ i : Fin rest.length, vs[i.val]'(by omega) * eTail i ≤
            ∑ i : Fin rest.length, vs[i.val]'(by omega) * dTail' i := hdTail'_val
        change v * d 0 + ∑ i : Fin rest.length, vs[i.val]'(by omega) * dTail i ≤
          v * take0 + ∑ i : Fin rest.length, vs[i.val]'(by omega) * dTail' i
        omega

/-- Majorization for ascending values: any selection `d ≤ avail` of total size `≤ cap` can be
replaced by `d' ≤ prefixCap avail cap` of the exact same total size and at most as large total
value. -/
private lemma exists_prefix_le_value (vals avail : List ℕ) (hlen : vals.length = avail.length)
    (hasc : vals.Pairwise (· ≤ ·)) (cap : ℕ) (d : Fin avail.length → ℕ)
    (hd_le : ∀ i, d i ≤ avail[i.val]) (hd_sum : (∑ i, d i) ≤ cap) :
    ∃ d' : Fin avail.length → ℕ,
      (∀ i, d' i ≤ (prefixCap avail cap)[i.val]'(by rw [length_prefixCap]; exact i.isLt)) ∧
      (∑ i, d' i) = (∑ i, d i) ∧
      (∑ i, vals[i.val]'(by omega) * d' i) ≤ (∑ i, vals[i.val]'(by omega) * d i) := by
  induction avail generalizing vals cap with
  | nil => exact ⟨d, fun i => Fin.elim0 i, rfl, le_rfl⟩
  | cons av rest ih =>
    cases vals with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.pairwise_cons] at hasc
      let dTail : Fin rest.length → ℕ := fun i => d i.succ
      have hsum_split : (∑ i : Fin (av :: rest).length, d i) = d 0 + ∑ i, dTail i := by
        simp only [List.length_cons]
        rw [Fin.sum_univ_succ]
      let take0 := min av (∑ i, d i)
      let rem := (∑ i, d i) - take0
      have hd0_le : d 0 ≤ av := hd_le 0
      have hrem_le_tail : rem ≤ ∑ i, dTail i := by omega
      have hrem_le_cap : rem ≤ cap - min av cap := by omega
      obtain ⟨eTail, he_le_d, he_sum⟩ := exists_le_sum_eq dTail rem hrem_le_tail
      obtain ⟨dTail', hdTail'_le, hdTail'_sum, hdTail'_val⟩ :=
        ih vs hlen hasc.2 (cap - min av cap) eTail
          (fun i => (he_le_d i).trans (hd_le i.succ)) (by omega)
      let d' : Fin (av :: rest).length → ℕ := Fin.cases take0 dTail'
      refine ⟨d', ?_, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero =>
          simp only [d', Fin.cases_zero, Fin.val_zero, prefixCap, List.getElem_cons_zero]
          omega
        | succ i' =>
          simpa only [d', Fin.cases_succ, Fin.val_succ, prefixCap, List.getElem_cons_succ] using
            hdTail'_le i'
      · simp only [List.length_cons]
        rw [Fin.sum_univ_succ]
        simp only [d', Fin.cases_zero, Fin.cases_succ, hdTail'_sum, he_sum]
        dsimp only [take0, rem]
        simp only [List.length_cons]
        omega
      · simp only [List.length_cons]
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [d', Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_succ,
          List.getElem_cons_zero, List.getElem_cons_succ]
        have hdiff_sum : (∑ i : Fin rest.length, (dTail i - eTail i)) = take0 - d 0 := by
          have hadd : (∑ i : Fin rest.length, (dTail i - eTail i)) + ∑ i, eTail i =
              ∑ i, dTail i := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (he_le_d i)
          omega
        have hshift : v * (take0 - d 0) +
            ∑ i : Fin rest.length, vs[i.val]'(by omega) * eTail i ≤
            ∑ i : Fin rest.length, vs[i.val]'(by omega) * dTail i := by
          have h1 : ∑ i : Fin rest.length, vs[i.val]'(by omega) * dTail i =
              (∑ i : Fin rest.length, vs[i.val]'(by omega) * (dTail i - eTail i)) +
              ∑ i : Fin rest.length, vs[i.val]'(by omega) * eTail i := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Nat.mul_add, Nat.sub_add_cancel (he_le_d i)]
          have h2 : v * (take0 - d 0) ≤
              ∑ i : Fin rest.length, vs[i.val]'(by omega) * (dTail i - eTail i) := by
            calc v * (take0 - d 0)
                = v * ∑ i, (dTail i - eTail i) := by rw [hdiff_sum]
              _ = ∑ i : Fin rest.length, v * (dTail i - eTail i) := Finset.mul_sum _ _ _
              _ ≤ ∑ i : Fin rest.length, vs[i.val]'(by omega) * (dTail i - eTail i) :=
                  Finset.sum_le_sum fun i _ =>
                    Nat.mul_le_mul_right _ (hasc.1 _ (List.getElem_mem (by omega)))
          omega
        have hv_split : v * take0 = v * d 0 + v * (take0 - d 0) := by
          rw [← Nat.mul_add, Nat.add_sub_of_le (by omega : d 0 ≤ take0)]
        have htail_val' : ∑ i : Fin rest.length, vs[i.val]'(by omega) * dTail' i ≤
            ∑ i : Fin rest.length, vs[i.val]'(by omega) * eTail i := hdTail'_val
        change v * take0 + ∑ i : Fin rest.length, vs[i.val]'(by omega) * dTail' i ≤
          v * d 0 + ∑ i : Fin rest.length, vs[i.val]'(by omega) * dTail i
        omega

/-! ## Forward Weight-Capped Item Selection -/

/-- Forward pass capping available counts `avail` by `limit` per weight class `t.a`, updating the
per-weight usage map `used : ℕ → ℕ`. -/
def capForwardAux : List JobType → List ℕ → ℕ → (ℕ → ℕ) → List ℕ
  | [], _, _, _ => []
  | _, [], _, _ => []
  | t :: rest, av :: avs, limit, used =>
    let take := min av (limit - used t.a)
    take :: capForwardAux rest avs limit (Function.update used t.a (used t.a + take))

theorem capForwardAux_nil_left (avail : List ℕ) (limit : ℕ) (used : ℕ → ℕ) :
    capForwardAux [] avail limit used = [] := by rfl

theorem capForwardAux_cons (t : JobType) (rest : List JobType) (av : ℕ) (avs : List ℕ)
    (limit : ℕ) (used : ℕ → ℕ) :
    capForwardAux (t :: rest) (av :: avs) limit used =
      min av (limit - used t.a) ::
        capForwardAux rest avs limit
          (Function.update used t.a (used t.a + min av (limit - used t.a))) := by rfl

@[simp]
theorem length_capForwardAux (ts : List JobType) (avail : List ℕ) (limit : ℕ) (used : ℕ → ℕ)
    (hlen : avail.length = ts.length) :
    (capForwardAux ts avail limit used).length = ts.length := by
  induction ts generalizing avail used with
  | nil => cases avail <;> simp_all [capForwardAux]
  | cons t rest ih =>
    cases avail with
    | nil => simp at hlen
    | cons av avs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp [capForwardAux, ih avs _ hlen]

theorem capForwardAux_le (ts : List JobType) (avail : List ℕ) (limit : ℕ) (used : ℕ → ℕ)
    (hlen : avail.length = ts.length) :
    ∀ i : Fin ts.length,
      (capForwardAux ts avail limit used)[i.val]'(by
        rw [length_capForwardAux _ _ _ _ hlen]; exact i.isLt) ≤
        avail[i.val]'(by omega) := by
  induction ts generalizing avail used with
  | nil => intro i; exact Fin.elim0 i
  | cons t rest ih =>
    cases avail with
    | nil => simp at hlen
    | cons av avs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      intro i
      cases i using Fin.cases with
      | zero => simp [capForwardAux]
      | succ i' => simpa [capForwardAux] using ih avs _ hlen i'

private lemma sum_capForwardAux_add_used_le (P : ℕ) (ts : List JobType) (avail : List ℕ)
    (limit : ℕ) (used : ℕ → ℕ)
    (ha : ∀ t ∈ ts, 1 ≤ t.a ∧ t.a ≤ P) (hused : ∀ a ∈ Finset.Icc 1 P, used a ≤ limit) :
    (capForwardAux ts avail limit used).sum + ∑ a ∈ Finset.Icc 1 P, used a ≤ P * limit := by
  induction ts generalizing avail used with
  | nil =>
    simp only [capForwardAux, List.sum_nil, zero_add]
    calc ∑ a ∈ Finset.Icc 1 P, used a
        ≤ ∑ _a ∈ Finset.Icc 1 P, limit := Finset.sum_le_sum hused
      _ = (Finset.Icc 1 P).card * limit := by rw [Finset.sum_const, smul_eq_mul]
      _ = P * limit := by simp
  | cons t rest ih =>
    cases avail with
    | nil =>
      simp only [capForwardAux, List.sum_nil, zero_add]
      calc ∑ a ∈ Finset.Icc 1 P, used a
          ≤ ∑ _a ∈ Finset.Icc 1 P, limit := Finset.sum_le_sum hused
        _ = (Finset.Icc 1 P).card * limit := by rw [Finset.sum_const, smul_eq_mul]
        _ = P * limit := by simp
    | cons av avs =>
      have ht := ha t List.mem_cons_self
      have hrest : ∀ u ∈ rest, 1 ≤ u.a ∧ u.a ≤ P := fun u hu => ha u (List.mem_cons_of_mem _ hu)
      have hmem : t.a ∈ Finset.Icc 1 P := Finset.mem_Icc.mpr ht
      let take := min av (limit - used t.a)
      let used' := Function.update used t.a (used t.a + take)
      have hused' : ∀ a ∈ Finset.Icc 1 P, used' a ≤ limit := by
        intro a ha_mem
        by_cases hEq : a = t.a
        · subst hEq
          simp only [used', Function.update_self, take]
          have := hused t.a ha_mem
          omega
        · simp only [used', Function.update_of_ne hEq]
          exact hused a ha_mem
      have hsum_upd : ∑ a ∈ Finset.Icc 1 P, used' a = (∑ a ∈ Finset.Icc 1 P, used a) + take := by
        rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ used hmem]
        have her : ∑ a ∈ (Finset.Icc 1 P).erase t.a, used' a =
            ∑ a ∈ (Finset.Icc 1 P).erase t.a, used a :=
          Finset.sum_congr rfl fun a ha_e =>
            Function.update_of_ne (Finset.mem_erase.mp ha_e).1 _ _
        rw [her]
        simp only [used', Function.update_self]
        omega
      have hih := ih avs used' hrest hused'
      simp only [capForwardAux, List.sum_cons]
      change take + (capForwardAux rest avs limit used').sum + ∑ a ∈ Finset.Icc 1 P, used a ≤
        P * limit
      rw [hsum_upd] at hih
      omega

/-- Total number of items selected by `capForwardAux` with per-weight cap `limit` is at most
`P * limit` when all weights lie in `[1, P]`. -/
theorem sum_capForwardAux_le {P : ℕ} (ts : List JobType) (avail : List ℕ) (limit : ℕ)
    (ha : ∀ t ∈ ts, 1 ≤ t.a ∧ t.a ≤ P) :
    (capForwardAux ts avail limit (fun _ => 0)).sum ≤ P * limit := by
  have h := sum_capForwardAux_add_used_le P ts avail limit (fun _ => 0) ha
    (fun _ _ => Nat.zero_le _)
  simp only [Finset.sum_const_zero, add_zero] at h
  exact h

/-- Expand a list of types and per-type counts into a flat list of `(a, b)` item pairs. -/
def expandCap : List JobType → List ℕ → List (ℕ × ℕ)
  | [], _ => []
  | _, [] => []
  | t :: rest, k :: ks => List.replicate k (t.a, t.b) ++ expandCap rest ks

theorem expandCap_nil_left (ks : List ℕ) : expandCap [] ks = [] := by rfl

theorem expandCap_cons (t : JobType) (rest : List JobType) (k : ℕ) (ks : List ℕ) :
    expandCap (t :: rest) (k :: ks) = List.replicate k (t.a, t.b) ++ expandCap rest ks := by rfl

theorem length_expandCap (ts : List JobType) (ks : List ℕ) (hlen : ks.length = ts.length) :
    (expandCap ts ks).length = ks.sum := by
  induction ts generalizing ks with
  | nil => cases ks <;> simp_all [expandCap]
  | cons t rest ih =>
    cases ks with
    | nil => simp at hlen
    | cons k ks' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp [expandCap, ih ks' hlen]

theorem expandCap_val_le {P : ℕ} (ts : List JobType) (ks : List ℕ)
    (hb : ∀ t ∈ ts, t.b ≤ P) :
    ((expandCap ts ks).map Prod.snd).sum ≤ ks.sum * P := by
  induction ts generalizing ks with
  | nil => simp [expandCap]
  | cons t rest ih =>
    cases ks with
    | nil => simp [expandCap]
    | cons k ks' =>
      have ht := hb t List.mem_cons_self
      have hrest := ih ks' (fun u hu => hb u (List.mem_cons_of_mem _ hu))
      simp only [expandCap, List.map_append, List.sum_append, List.map_replicate,
        List.sum_replicate, smul_eq_mul, List.sum_cons]
      nlinarith

private lemma capForwardAux_filter_eq (ts : List JobType) (avail : List ℕ) (limit : ℕ)
    (used : ℕ → ℕ) (a : ℕ) (hlen : avail.length = ts.length) :
    ((ts.zip (capForwardAux ts avail limit used)).filter fun p => p.1.a = a).map Prod.snd =
      prefixCap (((ts.zip avail).filter fun p => p.1.a = a).map Prod.snd) (limit - used a) := by
  induction ts generalizing avail used with
  | nil => cases avail <;> simp [capForwardAux, prefixCap]
  | cons t rest ih =>
    cases avail with
    | nil => simp at hlen
    | cons av avs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      by_cases ha : t.a = a
      · subst ha
        simp only [capForwardAux, List.zip_cons_cons, List.filter_cons, decide_true,
          ↓reduceIte, List.map_cons, prefixCap]
        congr 1
        have hih := ih avs (Function.update used t.a (used t.a + min av (limit - used t.a))) hlen
        rw [hih]
        congr 1
        simp only [Function.update_self]
        omega
      · have hfa : decide (t.a = a) = false := decide_eq_false ha
        simp only [capForwardAux, List.zip_cons_cons, List.filter_cons, hfa,
          Bool.false_eq_true, ↓reduceIte]
        have hih := ih avs (Function.update used t.a (used t.a + min av (limit - used t.a))) hlen
        rw [hih, Function.update_of_ne (Ne.symm ha)]

/-- Every sublist of `expandCap ts ks` corresponds to a count vector `d ≤ ks` preserving total
weight and total value. -/
theorem sublist_expandCap_to_vec (ts : List JobType) (ks : List ℕ) (hlen : ks.length = ts.length)
    {sub : List (ℕ × ℕ)} (hsub : List.Sublist sub (expandCap ts ks)) :
    ∃ d : Fin ts.length → ℕ,
      (∀ i, d i ≤ ks[i.val]'(by omega)) ∧
      typeWeight ts d = (sub.map Prod.fst).sum ∧
      typeValue ts d = (sub.map Prod.snd).sum := by
  induction ts generalizing ks sub with
  | nil =>
    cases ks with
    | nil =>
      simp only [expandCap, List.sublist_nil] at hsub
      subst hsub
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        by rw [typeWeight_eq]; simp, by rw [typeValue_eq]; simp⟩
    | cons _ _ => simp at hlen
  | cons t rest ih =>
    cases ks with
    | nil => simp at hlen
    | cons k ks' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [expandCap] at hsub
      obtain ⟨s₁, s₂, rfl, h1, h2⟩ := List.sublist_append_iff.mp hsub
      obtain ⟨dTail, hle', hw', hv'⟩ := ih ks' hlen h2
      have h1_len : s₁.length ≤ k := by simpa using h1.length_le
      have h1_eq : s₁ = List.replicate s₁.length (t.a, t.b) :=
        List.eq_replicate_iff.mpr ⟨rfl, fun x hx => List.eq_of_mem_replicate (h1.subset hx)⟩
      have h1_w : (s₁.map Prod.fst).sum = t.a * s₁.length := by
        conv_lhs => rw [h1_eq]
        simp [mul_comm]
      have h1_v : (s₁.map Prod.snd).sum = t.b * s₁.length := by
        conv_lhs => rw [h1_eq]
        simp [mul_comm]
      let d : Fin (t :: rest).length → ℕ := Fin.cases s₁.length dTail
      refine ⟨d, ?_, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa [d] using h1_len
        | succ i' => simpa [d] using hle' i'
      · rw [typeWeight_eq]
        simp only [List.length_cons]
        rw [Fin.sum_univ_succ, List.map_append, List.sum_append, h1_w, ← hw', typeWeight_eq]
        rfl
      · rw [typeValue_eq]
        simp only [List.length_cons]
        rw [Fin.sum_univ_succ, List.map_append, List.sum_append, h1_v, ← hv', typeValue_eq]
        rfl

/-- Every count vector `d ≤ ks` is realized as a sublist of `expandCap ts ks` with identical
weight and value. -/
theorem vec_to_sublist_expandCap (ts : List JobType) (ks : List ℕ) (hlen : ks.length = ts.length)
    (d : Fin ts.length → ℕ) (hd : ∀ i, d i ≤ ks[i.val]'(by omega)) :
    ∃ sub : List (ℕ × ℕ), List.Sublist sub (expandCap ts ks) ∧
      (sub.map Prod.fst).sum = typeWeight ts d ∧
      (sub.map Prod.snd).sum = typeValue ts d := by
  induction ts generalizing ks with
  | nil =>
    cases ks with
    | nil =>
      exact ⟨[], List.Sublist.slnil, by rw [typeWeight_eq]; simp, by rw [typeValue_eq]; simp⟩
    | cons _ _ => simp at hlen
  | cons t rest ih =>
    cases ks with
    | nil => simp at hlen
    | cons k ks' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      obtain ⟨s₂, h2, hw₂, hv₂⟩ := ih ks' hlen (fun i => d i.succ) (fun i => hd i.succ)
      have h1 : List.Sublist (List.replicate (d 0) (t.a, t.b)) (List.replicate k (t.a, t.b)) :=
        (List.replicate_sublist_replicate _).mpr (hd 0)
      refine ⟨List.replicate (d 0) (t.a, t.b) ++ s₂, h1.append h2, ?_, ?_⟩
      · rw [typeWeight_eq]
        simp only [List.length_cons]
        rw [Fin.sum_univ_succ, List.map_append, List.sum_append, hw₂, typeWeight_eq]
        simp [mul_comm]
      · rw [typeValue_eq]
        simp only [List.length_cons]
        rw [Fin.sum_univ_succ, List.map_append, List.sum_append, hv₂, typeValue_eq]
        simp [mul_comm]

private lemma capForward_filter_count_eq (ts : List JobType) (avail : List ℕ) (limit : ℕ)
    (a : ℕ) (hlen : avail.length = ts.length) :
    let cap := capForwardAux ts avail limit (fun _ => 0)
    let idxs := (List.finRange ts.length).filter fun i => ts[i.val].a = a
    idxs.map (fun i => cap[i.val]'(by rw [length_capForwardAux _ _ _ _ hlen]; exact i.isLt)) =
      prefixCap (idxs.map fun i => avail[i.val]'(by omega)) limit := by
  dsimp only
  have hcap_len : (capForwardAux ts avail limit (fun _ => 0)).length = ts.length :=
    length_capForwardAux ts avail limit (fun _ => 0) hlen
  have hzip_cap : ts.zip (capForwardAux ts avail limit (fun _ => 0)) =
      (List.finRange ts.length).map fun i =>
        (ts[i.val], (capForwardAux ts avail limit (fun _ => 0))[i.val]'(by
          rw [hcap_len]; exact i.isLt)) := by
    apply List.ext_getElem
    · simp [hcap_len]
    · intro k hk₁ hk₂
      simp
  have hzip_av : ts.zip avail =
      (List.finRange ts.length).map fun i => (ts[i.val], avail[i.val]'(by omega)) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro k hk₁ hk₂
      simp
  have hkey := capForwardAux_filter_eq ts avail limit (fun _ => 0) a hlen
  simp only [Nat.sub_zero] at hkey
  rw [hzip_cap, hzip_av, list_filter_map_comm, list_filter_map_comm, List.map_map,
    List.map_map] at hkey
  simpa [Function.comp_def] using hkey

/-- Unified weight-class fiberwise lifting: given a per-weight replacement preserving count sum
and improving value under `rel`, combine across all weight classes `a` to get a global count
vector `d' ≤ capForwardAux ts avail limit 0`. -/
private lemma capForward_combine (ts : List JobType) (avail : List ℕ) (limit : ℕ)
    (hlen : avail.length = ts.length) (d : Fin ts.length → ℕ)
    (rel : ℕ → ℕ → Prop) (hsum_rel : ∀ {S : Finset ℕ} {f g : ℕ → ℕ},
      (∀ a ∈ S, rel (f a) (g a)) → rel (∑ a ∈ S, f a) (∑ a ∈ S, g a))
    (hper_a : ∀ a : ℕ, ∃ dA : Fin ts.length → ℕ,
      (∀ i, ts[i.val].a = a → dA i ≤ (capForwardAux ts avail limit (fun _ => 0))[i.val]'(by
        rw [length_capForwardAux _ _ _ _ hlen]; exact i.isLt)) ∧
      (∑ i : Fin ts.length with ts[i.val].a = a, dA i) =
        (∑ i : Fin ts.length with ts[i.val].a = a, d i) ∧
      rel (∑ i : Fin ts.length with ts[i.val].a = a, ts[i.val].b * dA i)
          (∑ i : Fin ts.length with ts[i.val].a = a, ts[i.val].b * d i)) :
    ∃ d' : Fin ts.length → ℕ,
      (∀ i, d' i ≤ (capForwardAux ts avail limit (fun _ => 0))[i.val]'(by
        rw [length_capForwardAux _ _ _ _ hlen]; exact i.isLt)) ∧
      typeWeight ts d' = typeWeight ts d ∧
      rel (typeValue ts d') (typeValue ts d) := by
  choose dFam hdFam_le hdFam_sum hdFam_val using hper_a
  let d' : Fin ts.length → ℕ := fun i => dFam ts[i.val].a i
  let Aset : Finset ℕ := univ.image fun i : Fin ts.length => ts[i.val].a
  have hpart : ∀ f : Fin ts.length → ℕ,
      ∑ i : Fin ts.length, f i =
        ∑ a ∈ Aset, ∑ i : Fin ts.length with ts[i.val].a = a, f i := fun f =>
    (Finset.sum_fiberwise_of_maps_to (s := univ) (t := Aset)
      (g := fun i : Fin ts.length => ts[i.val].a)
      (fun i _ => mem_image_of_mem _ (mem_univ i)) f).symm
  refine ⟨d', fun i => hdFam_le ts[i.val].a i rfl, ?_, ?_⟩
  · rw [typeWeight_eq, typeWeight_eq,
      hpart (fun i => ts[i].a * d' i), hpart (fun i => ts[i].a * d i)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : ∑ i : Fin ts.length with ts[i.val].a = a, ts[i].a * d' i =
        a * ∑ i : Fin ts.length with ts[i.val].a = a, dFam a i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by simp [d', (mem_filter.mp hi).2]
    have h2 : ∑ i : Fin ts.length with ts[i.val].a = a, ts[i].a * d i =
        a * ∑ i : Fin ts.length with ts[i.val].a = a, d i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by simp [(mem_filter.mp hi).2]
    rw [h1, h2, hdFam_sum a]
  · rw [typeValue_eq, typeValue_eq,
      hpart (fun i => ts[i].b * d' i), hpart (fun i => ts[i].b * d i)]
    refine hsum_rel fun a _ => ?_
    have h1 : ∑ i : Fin ts.length with ts[i.val].a = a, ts[i].b * d' i =
        ∑ i : Fin ts.length with ts[i.val].a = a, ts[i].b * dFam a i :=
      Finset.sum_congr rfl fun i hi => by simp [d', (mem_filter.mp hi).2]
    rw [h1]
    exact hdFam_val a

/-- Lift a local `prefixCap`-bounded vector on weight class `a` back to `Fin ts.length → ℕ`. -/
private lemma lift_weight_class_vec (ts : List JobType) (avail : List ℕ) (limit a : ℕ)
    (hlen : avail.length = ts.length) (d : Fin ts.length → ℕ) :
    let idxs := (List.finRange ts.length).filter fun i => ts[i.val].a = a
    let vals : List ℕ := idxs.map fun i => ts[i.val].b
    let avs : List ℕ := idxs.map fun i => avail[i.val]'(by omega)
    let dLoc : Fin avs.length → ℕ := fun k => d (idxs[k.val]'(by simpa [avs] using k.isLt))
    ∀ dLoc' : Fin avs.length → ℕ,
      (∀ k, dLoc' k ≤ (prefixCap avs limit)[k.val]'(by rw [length_prefixCap]; exact k.isLt)) →
      (∑ k, dLoc' k) = (∑ k, dLoc k) →
      ∃ dA : Fin ts.length → ℕ,
        (∀ i, ts[i.val].a = a → dA i ≤ (capForwardAux ts avail limit (fun _ => 0))[i.val]'(by
          rw [length_capForwardAux _ _ _ _ hlen]; exact i.isLt)) ∧
        (∑ i : Fin ts.length with ts[i.val].a = a, dA i) =
          (∑ i : Fin ts.length with ts[i.val].a = a, d i) ∧
        (∑ i : Fin ts.length with ts[i.val].a = a, ts[i.val].b * dA i) =
          (∑ k : Fin avs.length, vals[k.val]'(by simpa [vals, avs] using k.isLt) * dLoc' k) ∧
        (∑ i : Fin ts.length with ts[i.val].a = a, ts[i.val].b * d i) =
          (∑ k : Fin avs.length, vals[k.val]'(by simpa [vals, avs] using k.isLt) * dLoc k) := by
  dsimp only
  intro dLoc' hdLoc'_le hdLoc'_sum
  let cap := capForwardAux ts avail limit (fun _ => 0)
  have hcap_len : cap.length = ts.length := length_capForwardAux ts avail limit (fun _ => 0) hlen
  let idxs := (List.finRange ts.length).filter fun i => ts[i.val].a = a
  let vals : List ℕ := idxs.map fun i => ts[i.val].b
  let avs : List ℕ := idxs.map fun i => avail[i.val]'(by omega)
  let dLoc : Fin avs.length → ℕ := fun k => d (idxs[k.val]'(by simpa [avs] using k.isLt))
  have hnd : idxs.Nodup := (List.nodup_finRange ts.length).sublist List.filter_sublist
  have htoFin : idxs.toFinset = univ.filter fun i : Fin ts.length => ts[i.val].a = a := by
    ext i; simp [idxs]
  have havs_len : avs.length = idxs.length := List.length_map _
  have hcap_f : idxs.map (fun i => cap[i.val]'(by rw [hcap_len]; exact i.isLt)) =
      prefixCap avs limit := capForward_filter_count_eq ts avail limit a hlen
  let dA : Fin ts.length → ℕ := fun i =>
    if h : ∃ k : Fin avs.length, idxs[k.val]'(by simpa [avs] using k.isLt) = i then
      dLoc' (Classical.choose h)
    else 0
  have hdA_at : ∀ k : Fin avs.length,
      dA (idxs[k.val]'(by simpa [avs] using k.isLt)) = dLoc' k := by
    intro k
    have hex : ∃ k' : Fin avs.length,
        idxs[k'.val]'(by simpa [avs] using k'.isLt) = idxs[k.val]'(by simpa [avs] using k.isLt) :=
      ⟨k, rfl⟩
    simp only [dA, hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hkeq : (⟨(Classical.choose hex).val, by simpa [avs] using (Classical.choose hex).isLt⟩ :
        Fin idxs.length) = ⟨k.val, by simpa [avs] using k.isLt⟩ := hinj hspec
    exact congrArg dLoc' (Fin.ext (by simpa using congrArg Fin.val hkeq))
  refine ⟨dA, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hmem : i ∈ idxs := by simp [idxs, hi]
    obtain ⟨k, hk, hki⟩ := List.getElem_of_mem hmem
    let kf : Fin avs.length := ⟨k, havs_len.symm ▸ hk⟩
    have h1 : dA i = dLoc' kf := by rw [← hki]; exact hdA_at kf
    rw [h1]
    have hle := hdLoc'_le kf
    have hget : (prefixCap avs limit)[kf.val]'(by rw [length_prefixCap]; exact kf.isLt) =
        cap[i.val]'(by rw [hcap_len]; exact i.isLt) := by
      have hlen_p : (prefixCap avs limit).length = idxs.length := by
        rw [length_prefixCap, havs_len]
      have hget_map := congrArg (fun l => l[k]?) hcap_f
      rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hk),
        List.getElem?_eq_getElem (by rw [hlen_p]; exact hk)] at hget_map
      have hget' := Option.some.inj hget_map
      simpa [kf, hki] using hget'.symm
    exact hle.trans (le_of_eq hget)
  · rw [← htoFin, sum_toFinset_eq_sum_fin idxs hnd dA, sum_toFinset_eq_sum_fin idxs hnd d]
    have hsum1 : ∑ k : Fin idxs.length, dA idxs[k.val] = ∑ k : Fin avs.length, dLoc' k := by
      refine Finset.sum_bij (fun k _ => ⟨k.val, havs_len.symm ▸ k.isLt⟩)
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using h))
        (fun k _ => ⟨⟨k.val, havs_len ▸ k.isLt⟩, mem_univ _, by simp⟩)
        (fun k _ => hdA_at ⟨k.val, havs_len.symm ▸ k.isLt⟩)
    have hsum2 : ∑ k : Fin idxs.length, d idxs[k.val] = ∑ k : Fin avs.length, dLoc k := by
      refine Finset.sum_bij (fun k _ => ⟨k.val, havs_len.symm ▸ k.isLt⟩)
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using h))
        (fun k _ => ⟨⟨k.val, havs_len ▸ k.isLt⟩, mem_univ _, by simp⟩)
        (fun _ _ => rfl)
    rw [hsum1, hsum2, hdLoc'_sum]
  · rw [← htoFin, sum_toFinset_eq_sum_fin idxs hnd (fun i => ts[i.val].b * dA i)]
    refine Finset.sum_bij (fun k _ => ⟨k.val, havs_len.symm ▸ k.isLt⟩)
      (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using h))
      (fun k _ => ⟨⟨k.val, havs_len ▸ k.isLt⟩, mem_univ _, by simp⟩)
      (fun k _ => by
        simp only [List.getElem_map]
        exact congrArg (ts[idxs[k.val].val].b * ·) (hdA_at ⟨k.val, havs_len.symm ▸ k.isLt⟩))
  · rw [← htoFin, sum_toFinset_eq_sum_fin idxs hnd (fun i => ts[i.val].b * d i)]
    refine Finset.sum_bij (fun k _ => ⟨k.val, havs_len.symm ▸ k.isLt⟩)
      (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using h))
      (fun k _ => ⟨⟨k.val, havs_len ▸ k.isLt⟩, mem_univ _, by simp⟩)
      (fun k _ => by simp only [List.getElem_map]; rfl)

/-- **Weight-Class Majorization (Addition)**: for a ratio-sorted list `ts` of positive-weight job
types, any vector `d ≤ avail` with `∑ d ≤ limit` can be replaced by `d' ≤ capForwardAux ts avail
limit 0` with identical total weight and at least as large total value. -/
theorem exists_capForward_ge_value (ts : List JobType) (avail : List ℕ) (limit : ℕ)
    (hlen : avail.length = ts.length) (hpos : ∀ t ∈ ts, 1 ≤ t.a)
    (hsorted : ts.Pairwise fun u v => v.b * u.a ≤ u.b * v.a)
    (d : Fin ts.length → ℕ)
    (hd_le : ∀ i, d i ≤ avail[i.val]'(by omega))
    (hd_sum : (∑ i, d i) ≤ limit) :
    ∃ d' : Fin ts.length → ℕ,
      (∀ i, d' i ≤ (capForwardAux ts avail limit (fun _ => 0))[i.val]'(by
        rw [length_capForwardAux _ _ _ _ hlen]; exact i.isLt)) ∧
      typeWeight ts d' = typeWeight ts d ∧
      typeValue ts d ≤ typeValue ts d' := by
  have hpair := List.pairwise_iff_getElem.mp hsorted
  refine capForward_combine ts avail limit hlen d (fun x y => y ≤ x)
    (fun h => Finset.sum_le_sum h) fun a => ?_
  let idxs := (List.finRange ts.length).filter fun i => ts[i.val].a = a
  have hnd : idxs.Nodup := (List.nodup_finRange ts.length).sublist List.filter_sublist
  have hmem_a : ∀ i ∈ idxs, ts[i.val].a = a := fun i hi => by simpa [idxs] using hi
  have htoFin : idxs.toFinset = univ.filter fun i : Fin ts.length => ts[i.val].a = a := by
    ext i; simp [idxs]
  have hidxs_lt : idxs.Pairwise (· < ·) := by
    have hfr : (List.finRange ts.length).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]; intro i j hi hj hlt; simpa [Fin.lt_def] using hlt
    exact hfr.sublist List.filter_sublist
  let vals : List ℕ := idxs.map fun i => ts[i.val].b
  let avs : List ℕ := idxs.map fun i => avail[i.val]'(by omega)
  have hdesc : vals.Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hlt
    have hi' : i < idxs.length := by simpa [vals] using hi
    have hj' : j < idxs.length := by simpa [vals] using hj
    have hlt_idx : idxs[i] < idxs[j] := (List.pairwise_iff_getElem.mp hidxs_lt) i j hi' hj' hlt
    have hrat := hpair idxs[i].val idxs[j].val idxs[i].isLt idxs[j].isLt hlt_idx
    have hai : ts[idxs[i].val].a = a := hmem_a idxs[i] (List.getElem_mem hi')
    have haj : ts[idxs[j].val].a = a := hmem_a idxs[j] (List.getElem_mem hj')
    have hapos : 0 < a := hai ▸ hpos ts[idxs[i].val] (List.getElem_mem idxs[i].isLt)
    simp only [vals, List.getElem_map]
    rw [hai, haj] at hrat
    exact Nat.le_of_mul_le_mul_right hrat hapos
  have hlen_va : vals.length = avs.length := by simp [vals, avs]
  let dLoc : Fin avs.length → ℕ := fun k => d (idxs[k.val]'(by simpa [avs] using k.isLt))
  have hdLoc_le : ∀ k : Fin avs.length, dLoc k ≤ avs[k.val] := fun k => by
    simpa [dLoc, avs] using hd_le (idxs[k.val]'(by simpa [avs] using k.isLt))
  have hdLoc_sum : (∑ k : Fin avs.length, dLoc k) ≤ limit := by
    have hsum_eq : (∑ k : Fin avs.length, dLoc k) =
        ∑ i ∈ univ.filter (fun i : Fin ts.length => ts[i.val].a = a), d i := by
      rw [← htoFin, sum_toFinset_eq_sum_fin idxs hnd d]
      have havs_len : avs.length = idxs.length := List.length_map _
      refine Finset.sum_bij (fun k _ => ⟨k.val, havs_len ▸ k.isLt⟩)
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using h))
        (fun k _ => ⟨⟨k.val, havs_len.symm ▸ k.isLt⟩, mem_univ _, by simp⟩)
        (fun _ _ => rfl)
    rw [hsum_eq]
    exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hd_sum
  obtain ⟨dLoc', hdLoc'_le, hdLoc'_sum, hdLoc'_val⟩ :=
    exists_prefix_ge_value vals avs hlen_va hdesc limit dLoc hdLoc_le hdLoc_sum
  obtain ⟨dA, hdA_le, hdA_sum, hdA_v1, hdA_v2⟩ :=
    lift_weight_class_vec ts avail limit a hlen d dLoc' hdLoc'_le hdLoc'_sum
  exact ⟨dA, hdA_le, hdA_sum, by rw [hdA_v1, hdA_v2]; exact hdLoc'_val⟩

/-- **Weight-Class Majorization (Removal)**: for an ascending-ratio list `ts` (such as the reverse
of a ratio-sorted list), any vector `d ≤ avail` with `∑ d ≤ limit` can be replaced by
`d' ≤ capForwardAux ts avail limit 0` with identical total weight and at most as large total
value. -/
theorem exists_capForward_le_value (ts : List JobType) (avail : List ℕ) (limit : ℕ)
    (hlen : avail.length = ts.length) (hpos : ∀ t ∈ ts, 1 ≤ t.a)
    (hasc : ts.Pairwise fun u v => u.b * v.a ≤ v.b * u.a)
    (d : Fin ts.length → ℕ)
    (hd_le : ∀ i, d i ≤ avail[i.val]'(by omega))
    (hd_sum : (∑ i, d i) ≤ limit) :
    ∃ d' : Fin ts.length → ℕ,
      (∀ i, d' i ≤ (capForwardAux ts avail limit (fun _ => 0))[i.val]'(by
        rw [length_capForwardAux _ _ _ _ hlen]; exact i.isLt)) ∧
      typeWeight ts d' = typeWeight ts d ∧
      typeValue ts d' ≤ typeValue ts d := by
  have hpair := List.pairwise_iff_getElem.mp hasc
  refine capForward_combine ts avail limit hlen d (fun x y => x ≤ y)
    (fun h => Finset.sum_le_sum h) fun a => ?_
  let idxs := (List.finRange ts.length).filter fun i => ts[i.val].a = a
  have hnd : idxs.Nodup := (List.nodup_finRange ts.length).sublist List.filter_sublist
  have hmem_a : ∀ i ∈ idxs, ts[i.val].a = a := fun i hi => by simpa [idxs] using hi
  have htoFin : idxs.toFinset = univ.filter fun i : Fin ts.length => ts[i.val].a = a := by
    ext i; simp [idxs]
  have hidxs_lt : idxs.Pairwise (· < ·) := by
    have hfr : (List.finRange ts.length).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]; intro i j hi hj hlt; simpa [Fin.lt_def] using hlt
    exact hfr.sublist List.filter_sublist
  let vals : List ℕ := idxs.map fun i => ts[i.val].b
  let avs : List ℕ := idxs.map fun i => avail[i.val]'(by omega)
  have hasc_v : vals.Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hlt
    have hi' : i < idxs.length := by simpa [vals] using hi
    have hj' : j < idxs.length := by simpa [vals] using hj
    have hlt_idx : idxs[i] < idxs[j] := (List.pairwise_iff_getElem.mp hidxs_lt) i j hi' hj' hlt
    have hrat := hpair idxs[i].val idxs[j].val idxs[i].isLt idxs[j].isLt hlt_idx
    have hai : ts[idxs[i].val].a = a := hmem_a idxs[i] (List.getElem_mem hi')
    have haj : ts[idxs[j].val].a = a := hmem_a idxs[j] (List.getElem_mem hj')
    have hapos : 0 < a := hai ▸ hpos ts[idxs[i].val] (List.getElem_mem idxs[i].isLt)
    simp only [vals, List.getElem_map]
    rw [hai, haj] at hrat
    exact Nat.le_of_mul_le_mul_right hrat hapos
  have hlen_va : vals.length = avs.length := by simp [vals, avs]
  let dLoc : Fin avs.length → ℕ := fun k => d (idxs[k.val]'(by simpa [avs] using k.isLt))
  have hdLoc_le : ∀ k : Fin avs.length, dLoc k ≤ avs[k.val] := fun k => by
    simpa [dLoc, avs] using hd_le (idxs[k.val]'(by simpa [avs] using k.isLt))
  have hdLoc_sum : (∑ k : Fin avs.length, dLoc k) ≤ limit := by
    have hsum_eq : (∑ k : Fin avs.length, dLoc k) =
        ∑ i ∈ univ.filter (fun i : Fin ts.length => ts[i.val].a = a), d i := by
      rw [← htoFin, sum_toFinset_eq_sum_fin idxs hnd d]
      have havs_len : avs.length = idxs.length := List.length_map _
      refine Finset.sum_bij (fun k _ => ⟨k.val, havs_len ▸ k.isLt⟩)
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using h))
        (fun k _ => ⟨⟨k.val, havs_len.symm ▸ k.isLt⟩, mem_univ _, by simp⟩)
        (fun _ _ => rfl)
    rw [hsum_eq]
    exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hd_sum
  obtain ⟨dLoc', hdLoc'_le, hdLoc'_sum, hdLoc'_val⟩ :=
    exists_prefix_le_value vals avs hlen_va hasc_v limit dLoc hdLoc_le hdLoc_sum
  obtain ⟨dA, hdA_le, hdA_sum, hdA_v1, hdA_v2⟩ :=
    lift_weight_class_vec ts avail limit a hlen d dLoc' hdLoc'_le hdLoc'_sum
  exact ⟨dA, hdA_le, hdA_sum, by rw [hdA_v1, hdA_v2]; exact hdLoc'_val⟩

/-! ## Exact 1D Knapsack DP Tables (`dpAdd` and Sentinel `dpRemInf`) -/

/-- Single 0-1 max-value knapsack DP transition step for item `(a, b)`. -/
def dpAddStep (a b : ℕ) (f : ℕ → ℕ) (w : ℕ) : ℕ :=
  if a ≤ w then max (f w) (f (w - a) + b) else f w

/-- Maximum-value 0-1 knapsack table over `items` (foldl order matching in-place scans). -/
def dpAdd (items : List (ℕ × ℕ)) : ℕ → ℕ :=
  items.foldl (fun f p => dpAddStep p.1 p.2 f) (fun _ => 0)

theorem dpAddStep_eq (a b : ℕ) (f : ℕ → ℕ) (w : ℕ) :
    dpAddStep a b f w = if a ≤ w then max (f w) (f (w - a) + b) else f w := by rfl

theorem dpAdd_nil (w : ℕ) : dpAdd [] w = 0 := by rfl

theorem dpAdd_append_singleton (items : List (ℕ × ℕ)) (a b w : ℕ) :
    dpAdd (items ++ [(a, b)]) w = dpAddStep a b (dpAdd items) w := by
  simp [dpAdd, List.foldl_append]

theorem dpAdd_spec (items : List (ℕ × ℕ)) :
    (∀ w, ∃ sub : List (ℕ × ℕ), List.Sublist sub items ∧
      (sub.map Prod.fst).sum ≤ w ∧ (sub.map Prod.snd).sum = dpAdd items w) ∧
    (∀ (w : ℕ) (sub : List (ℕ × ℕ)), List.Sublist sub items →
      (sub.map Prod.fst).sum ≤ w → (sub.map Prod.snd).sum ≤ dpAdd items w) := by
  induction items using List.reverseRecOn with
  | nil =>
    refine ⟨fun w => ⟨[], List.Sublist.slnil, by simp, rfl⟩, fun w sub hsub _ => ?_⟩
    rw [List.sublist_nil] at hsub
    subst hsub
    simp [dpAdd]
  | append_singleton rest p ih =>
    rcases p with ⟨a, b⟩
    obtain ⟨hsound, hopt⟩ := ih
    constructor
    · intro w
      rw [dpAdd_append_singleton, dpAddStep_eq]
      by_cases haw : a ≤ w
      · simp only [haw, ↓reduceIte]
        by_cases hle : dpAdd rest (w - a) + b ≤ dpAdd rest w
        · rw [max_eq_left hle]
          obtain ⟨sub, hsub, hwt, hval⟩ := hsound w
          exact ⟨sub, hsub.trans (List.sublist_append_left rest [(a, b)]), hwt, hval⟩
        · rw [max_eq_right (le_of_not_ge hle)]
          obtain ⟨sub, hsub, hwt, hval⟩ := hsound (w - a)
          exact ⟨sub ++ [(a, b)], hsub.append (List.Sublist.refl _),
            by simp; omega, by simp [hval]⟩
      · simp only [haw, ↓reduceIte]
        obtain ⟨sub, hsub, hwt, hval⟩ := hsound w
        exact ⟨sub, hsub.trans (List.sublist_append_left rest [(a, b)]), hwt, hval⟩
    · intro w sub hsub hwt
      rw [dpAdd_append_singleton, dpAddStep_eq]
      obtain ⟨s₁, s₂, rfl, h1, h2⟩ := List.sublist_append_iff.mp hsub
      rcases List.sublist_singleton.mp h2 with rfl | rfl
      · simp only [List.append_nil] at hwt ⊢
        have h1' := hopt w s₁ h1 hwt
        split_ifs
        · exact h1'.trans (le_max_left _ _)
        · exact h1'
      · simp only [List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton] at hwt ⊢
        have haw : a ≤ w := by omega
        simp only [haw, ↓reduceIte]
        have h1' := hopt (w - a) s₁ h1 (by omega)
        exact (Nat.add_le_add_right h1' b).trans (le_max_right _ _)

theorem dpAdd_mono (items : List (ℕ × ℕ)) {w₁ w₂ : ℕ} (h : w₁ ≤ w₂) :
    dpAdd items w₁ ≤ dpAdd items w₂ := by
  obtain ⟨hsound, hopt⟩ := dpAdd_spec items
  obtain ⟨sub, hsub, hwt, hval⟩ := hsound w₁
  rw [← hval]
  exact hopt w₂ sub hsub (hwt.trans h)

theorem dpAdd_le_sum_snd (items : List (ℕ × ℕ)) (w : ℕ) :
    dpAdd items w ≤ (items.map Prod.snd).sum := by
  obtain ⟨sub, hsub, _, hval⟩ := (dpAdd_spec items).1 w
  rw [← hval]
  exact sublist_sum_le (hsub.map Prod.snd)

/-- Single 0-1 min-value exact-weight DP transition step for item `(a, b)` using unsigned
sentinel arithmetic. -/
def dpRemInfStep (a b : ℕ) (f : ℕ → ℕ) (w : ℕ) : ℕ :=
  if a ≤ w then min (f w) (f (w - a) + b) else f w

/-- Minimum-value exact-weight 0-1 knapsack table over `items` with unreachable sentinel `INF`. -/
def dpRemInf (INF : ℕ) (items : List (ℕ × ℕ)) : ℕ → ℕ :=
  items.foldl (fun f p => dpRemInfStep p.1 p.2 f) (fun w => if w = 0 then 0 else INF)

theorem dpRemInfStep_eq (a b : ℕ) (f : ℕ → ℕ) (w : ℕ) :
    dpRemInfStep a b f w = if a ≤ w then min (f w) (f (w - a) + b) else f w := by rfl

theorem dpRemInf_nil (INF w : ℕ) : dpRemInf INF [] w = if w = 0 then 0 else INF := by rfl

theorem dpRemInf_append_singleton (INF : ℕ) (items : List (ℕ × ℕ)) (a b w : ℕ) :
    dpRemInf INF (items ++ [(a, b)]) w = dpRemInfStep a b (dpRemInf INF items) w := by
  simp [dpRemInf, List.foldl_append]

theorem dpRemInf_spec (INF : ℕ) (items : List (ℕ × ℕ))
    (hinf : (items.map Prod.snd).sum < INF) :
    (∀ w, dpRemInf INF items w ≤ INF) ∧
    (∀ w, dpRemInf INF items w < INF →
      ∃ sub : List (ℕ × ℕ), List.Sublist sub items ∧
        (sub.map Prod.fst).sum = w ∧ (sub.map Prod.snd).sum = dpRemInf INF items w) ∧
    (∀ (w : ℕ) (sub : List (ℕ × ℕ)), List.Sublist sub items →
      (sub.map Prod.fst).sum = w → dpRemInf INF items w ≤ (sub.map Prod.snd).sum) := by
  induction items using List.reverseRecOn with
  | nil =>
    refine ⟨fun w => by simp only [dpRemInf_nil]; split_ifs <;> omega,
      fun w hw => ?_, fun w sub hsub hwt => ?_⟩
    · simp only [dpRemInf_nil] at hw ⊢
      split_ifs at hw with h0
      · subst h0; exact ⟨[], List.Sublist.slnil, rfl, by simp⟩
      · omega
    · rw [List.sublist_nil] at hsub
      subst hsub
      simp only [List.map_nil, List.sum_nil] at hwt ⊢
      subst hwt
      simp [dpRemInf_nil]
  | append_singleton rest p ih =>
    rcases p with ⟨a, b⟩
    have hinf_rest : (rest.map Prod.snd).sum < INF := by
      simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] at hinf
      omega
    obtain ⟨hle_inf, hsound, hopt⟩ := ih hinf_rest
    refine ⟨fun w => ?_, fun w hw => ?_, fun w sub hsub hwt => ?_⟩
    · rw [dpRemInf_append_singleton, dpRemInfStep_eq]
      split_ifs
      · exact (min_le_left _ _).trans (hle_inf w)
      · exact hle_inf w
    · rw [dpRemInf_append_singleton, dpRemInfStep_eq] at hw ⊢
      by_cases haw : a ≤ w
      · simp only [haw, ↓reduceIte] at hw ⊢
        by_cases hle : dpRemInf INF rest w ≤ dpRemInf INF rest (w - a) + b
        · rw [min_eq_left hle] at hw ⊢
          obtain ⟨sub, hsub, hwt, hval⟩ := hsound w hw
          exact ⟨sub, hsub.trans (List.sublist_append_left rest [(a, b)]), hwt, hval⟩
        · rw [min_eq_right (le_of_not_ge hle)] at hw ⊢
          have hlt : dpRemInf INF rest (w - a) < INF := by omega
          obtain ⟨sub, hsub, hwt, hval⟩ := hsound (w - a) hlt
          exact ⟨sub ++ [(a, b)], hsub.append (List.Sublist.refl _),
            by simp; omega, by simp [hval]⟩
      · simp only [haw, ↓reduceIte] at hw ⊢
        obtain ⟨sub, hsub, hwt, hval⟩ := hsound w hw
        exact ⟨sub, hsub.trans (List.sublist_append_left rest [(a, b)]), hwt, hval⟩
    · rw [dpRemInf_append_singleton, dpRemInfStep_eq]
      obtain ⟨s₁, s₂, rfl, h1, h2⟩ := List.sublist_append_iff.mp hsub
      rcases List.sublist_singleton.mp h2 with rfl | rfl
      · simp only [List.append_nil] at hwt ⊢
        have h1' := hopt w s₁ h1 hwt
        split_ifs
        · exact (min_le_left _ _).trans h1'
        · exact h1'
      · simp only [List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton] at hwt ⊢
        have haw : a ≤ w := by omega
        simp only [haw, ↓reduceIte]
        have h1' := hopt (w - a) s₁ h1 (by omega)
        exact (min_le_right _ _).trans (Nat.add_le_add_right h1' b)

/-! ## Exact Proximity-DP Decision Procedure for `R2 || C_max` -/

/-- Available non-greedy counts `c_i - g_i` for adding items. -/
def greedyRemList (ts : List JobType) (C : ℕ) : List ℕ :=
  List.ofFn fun i : Fin ts.length => ts[i.val].c - greedyVec ts C i

/-- Greedy counts `g_i` available for removing items. -/
def greedyList (ts : List JobType) (C : ℕ) : List ℕ :=
  List.ofFn fun i : Fin ts.length => greedyVec ts C i

@[simp]
theorem length_greedyRemList (ts : List JobType) (C : ℕ) :
    (greedyRemList ts C).length = ts.length := by
  simp [greedyRemList]

@[simp]
theorem length_greedyList (ts : List JobType) (C : ℕ) :
    (greedyList ts C).length = ts.length := by
  simp [greedyList]

theorem greedyRemList_getElem (ts : List JobType) (C i : ℕ)
    (hi : i < (greedyRemList ts C).length) :
    (greedyRemList ts C)[i] =
      (ts[i]'(by simpa using hi)).c - greedyVec ts C ⟨i, by simpa using hi⟩ := by
  simp [greedyRemList]

theorem greedyList_getElem (ts : List JobType) (C i : ℕ)
    (hi : i < (greedyList ts C).length) :
    (greedyList ts C)[i] = greedyVec ts C ⟨i, by simpa using hi⟩ := by
  simp [greedyList]

/-- Capped list of addable items (at most `2 P` per weight class in descending ratio order). -/
def addItems (P : ℕ) (ts : List JobType) (C : ℕ) : List (ℕ × ℕ) :=
  expandCap ts (capForwardAux ts (greedyRemList ts C) (2 * P) (fun _ => 0))

/-- Capped list of removable items (at most `2 P` per weight class in ascending ratio order). -/
def remItems (P : ℕ) (ts : List JobType) (C : ℕ) : List (ℕ × ℕ) :=
  expandCap ts.reverse
    (capForwardAux ts.reverse (greedyList ts C).reverse (2 * P) (fun _ => 0))

theorem addItems_eq (P : ℕ) (ts : List JobType) (C : ℕ) :
    addItems P ts C =
      expandCap ts (capForwardAux ts (greedyRemList ts C) (2 * P) (fun _ => 0)) := by rfl

theorem remItems_eq (P : ℕ) (ts : List JobType) (C : ℕ) :
    remItems P ts C =
      expandCap ts.reverse
        (capForwardAux ts.reverse (greedyList ts C).reverse (2 * P) (fun _ => 0)) := by rfl

theorem addItems_length_le {P : ℕ} (ts : List JobType) (C : ℕ)
    (ha : ∀ t ∈ ts, 1 ≤ t.a ∧ t.a ≤ P) :
    (addItems P ts C).length ≤ 2 * P * P := by
  unfold addItems
  rw [length_expandCap _ _ (length_capForwardAux _ _ _ _ (length_greedyRemList ts C))]
  have h := sum_capForwardAux_le ts (greedyRemList ts C) (2 * P) ha
  nlinarith

theorem remItems_length_le {P : ℕ} (ts : List JobType) (C : ℕ)
    (ha : ∀ t ∈ ts, 1 ≤ t.a ∧ t.a ≤ P) :
    (remItems P ts C).length ≤ 2 * P * P := by
  unfold remItems
  have hlen : (greedyList ts C).reverse.length = ts.reverse.length := by simp
  rw [length_expandCap _ _ (length_capForwardAux _ _ _ _ hlen)]
  have h := sum_capForwardAux_le ts.reverse (greedyList ts C).reverse (2 * P)
    (fun t ht => ha t (List.mem_reverse.mp ht))
  nlinarith

theorem addItems_val_sum_le {P : ℕ} (ts : List JobType) (C : ℕ)
    (hbounds : ∀ t ∈ ts, 1 ≤ t.a ∧ t.a ≤ P ∧ t.b ≤ P) :
    ((addItems P ts C).map Prod.snd).sum ≤ 2 * P * P * P := by
  unfold addItems
  have h1 := expandCap_val_le ts
    (capForwardAux ts (greedyRemList ts C) (2 * P) (fun _ => 0))
    (fun t ht => (hbounds t ht).2.2)
  have h2 := sum_capForwardAux_le ts (greedyRemList ts C) (2 * P)
    (fun t ht => ⟨(hbounds t ht).1, (hbounds t ht).2.1⟩)
  nlinarith

theorem remItems_val_sum_lt {P : ℕ} (ts : List JobType) (C : ℕ)
    (hbounds : ∀ t ∈ ts, 1 ≤ t.a ∧ t.a ≤ P ∧ t.b ≤ P) :
    ((remItems P ts C).map Prod.snd).sum < 2 * P * P * P + 1 := by
  unfold remItems
  have h1 := expandCap_val_le ts.reverse
    (capForwardAux ts.reverse (greedyList ts C).reverse (2 * P) (fun _ => 0))
    (fun t ht => (hbounds t (List.mem_reverse.mp ht)).2.2)
  have h2 := sum_capForwardAux_le ts.reverse (greedyList ts C).reverse (2 * P)
    (fun t ht => ⟨(hbounds t (List.mem_reverse.mp ht)).1,
      (hbounds t (List.mem_reverse.mp ht)).2.1⟩)
  nlinarith

/-- Proximity-restricted DP decision predicate matching the Word-RAM `decideC` subroutine. -/
def dpDecide (P : ℕ) (ts : List JobType) (sumP2 zeroVal C : ℕ) : Prop :=
  let B := 2 * P * P
  let INF := 2 * P * P * P + 1
  let g := greedyVec ts C
  let Wg := typeWeight ts g
  let Vg := typeValue ts g
  let tblAdd := dpAdd (addItems P ts C)
  let tblRem := dpRemInf INF (remItems P ts C)
  ∃ w ≤ B, tblRem w < INF ∧
    sumP2 + tblRem w ≤ C + zeroVal + Vg + tblAdd (min (w + (C - Wg)) B)

theorem dpDecide_iff (P : ℕ) (ts : List JobType) (sumP2 zeroVal C : ℕ) :
    dpDecide P ts sumP2 zeroVal C ↔
      ∃ w ≤ 2 * P * P,
        dpRemInf (2 * P * P * P + 1) (remItems P ts C) w < 2 * P * P * P + 1 ∧
        sumP2 + dpRemInf (2 * P * P * P + 1) (remItems P ts C) w ≤
          C + zeroVal + typeValue ts (greedyVec ts C) +
            dpAdd (addItems P ts C) (min (w + (C - typeWeight ts (greedyVec ts C))) (2 * P * P)) :=
  Iff.rfl

private lemma reverse_vec_weight_value (ts : List JobType) (d : Fin ts.reverse.length → ℕ) :
    let dOrig : Fin ts.length → ℕ :=
      fun i => d ⟨ts.length - 1 - i.val, by rw [List.length_reverse]; omega⟩
    typeWeight ts.reverse d = typeWeight ts dOrig ∧
      typeValue ts.reverse d = typeValue ts dOrig := by
  dsimp only
  have hbij : ∀ f : JobType → ℕ,
      (∑ i : Fin ts.reverse.length, f ts.reverse[i.val] * d i) =
        ∑ i : Fin ts.length, f ts[i.val] *
          d ⟨ts.length - 1 - i.val, by rw [List.length_reverse]; omega⟩ := by
    intro f
    refine Finset.sum_bij
      (fun i _ => ⟨ts.length - 1 - i.val, by
        have hi : i.val < ts.length := by simpa only [List.length_reverse] using i.isLt
        omega⟩)
      (fun _ _ => mem_univ _)
      (fun i₁ _ i₂ _ h => by
        have h1 : ts.length - 1 - i₁.val = ts.length - 1 - i₂.val := congrArg Fin.val h
        have hi₁ : i₁.val < ts.length := by simpa only [List.length_reverse] using i₁.isLt
        have hi₂ : i₂.val < ts.length := by simpa only [List.length_reverse] using i₂.isLt
        exact Fin.ext (by omega))
      (fun j _ => ⟨⟨ts.length - 1 - j.val, by rw [List.length_reverse]; omega⟩, mem_univ _,
        Fin.ext (by dsimp; omega)⟩)
      (fun i _ => by
        have hi : i.val < ts.length := by simpa only [List.length_reverse] using i.isLt
        have hget : ts.reverse[i.val] = ts[ts.length - 1 - i.val]'(by omega) :=
          List.getElem_reverse i.isLt
        have hfin : (⟨ts.length - 1 - (ts.length - 1 - i.val),
            by simpa only [List.length_reverse] using (by omega :
              ts.length - 1 - (ts.length - 1 - i.val) < ts.length)⟩ :
            Fin ts.reverse.length) = i :=
          Fin.ext (by dsimp; omega)
        dsimp only
        rw [hget, hfin])
  rw [typeWeight_eq, typeWeight_eq, typeValue_eq, typeValue_eq]
  exact ⟨hbij JobType.a, hbij JobType.b⟩

/-- **Exactness of the Proximity-DP Decision Procedure**: for `1 ≤ P` and any valid ratio-sorted
type list `ts` of `(p₁, p₂)`, `dpDecide` holds if and only if there exists a two-machine
schedule of makespan at most `C`. -/
theorem dpDecide_iff_exists_schedule {n P C : ℕ} {p₁ p₂ : Fin n → ℕ} {ts : List JobType}
    (hP : 1 ≤ P) (hts : ValidTypeList p₁ p₂ P ts) :
    dpDecide P ts (∑ j : Fin n, p₂ j) (zeroWeightVal p₁ p₂) C ↔
      ∃ σ : Fin n → Fin 2, makespanR2 p₁ p₂ σ ≤ C := by
  rw [r2_exists_schedule_iff_knapsack hts, dpDecide_iff]
  set B := 2 * P * P
  set INF := 2 * P * P * P + 1
  set g := greedyVec ts C
  have hpos : ∀ t ∈ ts, 1 ≤ t.a := fun t ht => (hts.type_bounds t ht).1
  have hab : ∀ t ∈ ts, 1 ≤ t.a ∧ t.a ≤ P := fun t ht =>
    ⟨(hts.type_bounds t ht).1, (hts.type_bounds t ht).2.1⟩
  have hinf_rem : ((remItems P ts C).map Prod.snd).sum < INF :=
    remItems_val_sum_lt ts C hts.type_bounds
  obtain ⟨hgB, hgW, _⟩ := greedyVec_spec ts C hpos
  change BoundedCount ts g at hgB
  change typeWeight ts g ≤ C at hgW
  constructor
  · rintro ⟨w, hwB, hrem_lt, hval_ineq⟩
    obtain ⟨sRem, hsRem_sub, hsRem_w, hsRem_v⟩ :=
      (dpRemInf_spec INF (remItems P ts C) hinf_rem).2.1 w hrem_lt
    obtain ⟨sAdd, hsAdd_sub, hsAdd_w, hsAdd_v⟩ :=
      (dpAdd_spec (addItems P ts C)).1 (min (w + (C - typeWeight ts g)) B)
    have hcapAdd_len : (capForwardAux ts (greedyRemList ts C) (2 * P) (fun _ => 0)).length =
        ts.length := length_capForwardAux _ _ _ _ (length_greedyRemList ts C)
    obtain ⟨u, hu_le_cap, hu_w, hu_v⟩ := sublist_expandCap_to_vec ts _ hcapAdd_len hsAdd_sub
    have hu_le : ∀ i : Fin ts.length, u i ≤ ts[i.val].c - g i := fun i => by
      have h1 := hu_le_cap i
      have h2 := capForwardAux_le ts (greedyRemList ts C) (2 * P) (fun _ => 0)
        (length_greedyRemList ts C) i
      have h3 : (greedyRemList ts C)[i.val]'(by simp) = ts[i.val].c - g i := by
        simp [greedyRemList, g]
      exact h1.trans (h2.trans (le_of_eq h3))
    have hrem_rev_len : (greedyList ts C).reverse.length = ts.reverse.length := by simp
    have hcapRem_len : (capForwardAux ts.reverse (greedyList ts C).reverse (2 * P)
        (fun _ => 0)).length = ts.reverse.length :=
      length_capForwardAux _ _ _ _ hrem_rev_len
    obtain ⟨vRev, hvRev_le_cap, hvRev_w, hvRev_v⟩ :=
      sublist_expandCap_to_vec ts.reverse _ hcapRem_len hsRem_sub
    let v : Fin ts.length → ℕ :=
      fun i => vRev ⟨ts.length - 1 - i.val, by rw [List.length_reverse]; omega⟩
    have hv_le : ∀ i : Fin ts.length, v i ≤ g i := fun i => by
      let j : Fin ts.reverse.length := ⟨ts.length - 1 - i.val, by rw [List.length_reverse]; omega⟩
      have h1 := hvRev_le_cap j
      have h2 := capForwardAux_le ts.reverse (greedyList ts C).reverse (2 * P) (fun _ => 0)
        hrem_rev_len j
      have h3 : (greedyList ts C).reverse[j.val]'(by simpa [j] using j.isLt) = g i := by
        rw [List.getElem_reverse]
        have hidx : (greedyList ts C).length - 1 - j.val = i.val := by
          simp only [length_greedyList, j]; omega
        simp only [greedyList, List.getElem_ofFn, g]
        exact congrArg (greedyVec ts C) (Fin.ext hidx)
      exact h1.trans (h2.trans (le_of_eq h3))
    obtain ⟨hv_w_eq, hv_v_eq⟩ := reverse_vec_weight_value ts vRev
    change typeWeight ts.reverse vRev = typeWeight ts v at hv_w_eq
    change typeValue ts.reverse vRev = typeValue ts v at hv_v_eq
    let x : Fin ts.length → ℕ := fun i => g i - v i + u i
    have hxB : BoundedCount ts x := (boundedCount_iff ts x).2 fun i => by
      have h1 : u i ≤ ts[i.val].c - g i := hu_le i
      have h2 : v i ≤ g i := hv_le i
      have h3 : g i ≤ ts[i.val].c := (boundedCount_iff ts g).1 hgB i
      change g i - v i + u i ≤ ts[i.val].c
      omega
    have hxW : typeWeight ts x ≤ C := by
      have hcast : ((typeWeight ts x : ℕ) : ℤ) =
          ((typeWeight ts g : ℕ) : ℤ) - ((typeWeight ts v : ℕ) : ℤ) +
            ((typeWeight ts u : ℕ) : ℤ) := by
        rw [typeWeight_eq, typeWeight_eq, typeWeight_eq, typeWeight_eq]
        simp only [Nat.cast_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hvi : v i ≤ g i := hv_le i
        dsimp only [x]
        push_cast [Nat.cast_sub hvi]
        ring
      have hvw : typeWeight ts v = w := hv_w_eq.symm.trans (hvRev_w.trans hsRem_w)
      have huw : typeWeight ts u ≤ w + (C - typeWeight ts g) :=
        (le_of_eq hu_w).trans (hsAdd_w.trans (min_le_left _ _))
      have hleZ : ((typeWeight ts x : ℕ) : ℤ) ≤ (C : ℤ) := by omega
      exact_mod_cast hleZ
    have hxV : (∑ j : Fin n, p₂ j) ≤ C + zeroWeightVal p₁ p₂ + typeValue ts x := by
      have hcast : ((typeValue ts x : ℕ) : ℤ) =
          ((typeValue ts g : ℕ) : ℤ) - ((typeValue ts v : ℕ) : ℤ) +
            ((typeValue ts u : ℕ) : ℤ) := by
        rw [typeValue_eq, typeValue_eq, typeValue_eq, typeValue_eq]
        simp only [Nat.cast_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hvi : v i ≤ g i := hv_le i
        dsimp only [x]
        push_cast [Nat.cast_sub hvi]
        ring
      have hvv : typeValue ts v = dpRemInf INF (remItems P ts C) w :=
        hv_v_eq.symm.trans (hvRev_v.trans hsRem_v)
      have huv : typeValue ts u = dpAdd (addItems P ts C) (min (w + (C - typeWeight ts g)) B) :=
        hu_v.trans hsAdd_v
      have hleZ : ((∑ j : Fin n, p₂ j : ℕ) : ℤ) ≤
          ((C + zeroWeightVal p₁ p₂ + typeValue ts x : ℕ) : ℤ) := by
        have hviZ : ((∑ j : Fin n, p₂ j : ℕ) : ℤ) + ((typeValue ts v : ℕ) : ℤ) ≤
            (C : ℤ) + ((zeroWeightVal p₁ p₂ : ℕ) : ℤ) + ((typeValue ts g : ℕ) : ℤ) +
              ((typeValue ts u : ℕ) : ℤ) := by
          rw [hvv, huv]
          exact_mod_cast hval_ineq
        push_cast
        linarith
      exact_mod_cast hleZ
    exact ⟨x, hxB, hxW, hxV⟩
  · rintro ⟨y, hyB, hyW, hyV⟩
    obtain ⟨x, hxB, hxW, hxOpt, hxDist⟩ := knapsack_proximity hP ts hab hts.ratio_sorted
    change l1Dist x g ≤ 2 * P - 1 at hxDist
    have hxyV : typeValue ts y ≤ typeValue ts x := hxOpt y hyB hyW
    let u : Fin ts.length → ℕ := fun i => x i - g i
    let v : Fin ts.length → ℕ := fun i => g i - x i
    have hdist_eq : l1Dist x g = (∑ i, u i) + (∑ i, v i) := by
      rw [l1Dist_eq]; exact Finset.sum_add_distrib
    have hu_sum_le : (∑ i, u i) ≤ 2 * P := by omega
    have hv_sum_le : (∑ i, v i) ≤ 2 * P := by omega
    have hu_le_av : ∀ i : Fin ts.length,
        u i ≤ (greedyRemList ts C)[i.val]'(by simp) := fun i => by
      simp only [greedyRemList, List.getElem_ofFn, Fin.eta, u, g]
      have hxb : x i ≤ ts[i.val].c := (boundedCount_iff ts x).1 hxB i
      omega
    obtain ⟨u', hu'_le, hu'_w, hu'_v⟩ :=
      exists_capForward_ge_value ts (greedyRemList ts C) (2 * P)
        (length_greedyRemList ts C) hpos hts.ratio_sorted u hu_le_av hu_sum_le
    let vRev : Fin ts.reverse.length → ℕ :=
      fun i => v ⟨ts.length - 1 - i.val, by
        have hi : i.val < ts.length := by simpa only [List.length_reverse] using i.isLt
        omega⟩
    have hvRev_le_av : ∀ i : Fin ts.reverse.length,
        vRev i ≤ (greedyList ts C).reverse[i.val]'(by
          simp only [List.length_reverse, length_greedyList]
          simpa only [List.length_reverse] using i.isLt) := fun i => by
      have hi : i.val < ts.length := by simpa only [List.length_reverse] using i.isLt
      rw [List.getElem_reverse]
      simp only [greedyList, List.getElem_ofFn, vRev, v, g]
      have hfin : (⟨(List.ofFn fun i : Fin ts.length => greedyVec ts C i).length - 1 - i.val, by
          simp only [List.length_ofFn]; omega⟩ : Fin ts.length) =
          ⟨ts.length - 1 - i.val, by omega⟩ := Fin.ext (by simp)
      rw [hfin]
      omega
    have hvRev_sum : (∑ i : Fin ts.reverse.length, vRev i) ≤ 2 * P := by
      have hsum_eq : (∑ i : Fin ts.reverse.length, vRev i) = ∑ j : Fin ts.length, v j := by
        refine Finset.sum_bij
          (fun i _ => ⟨ts.length - 1 - i.val, by
            have hi : i.val < ts.length := by simpa only [List.length_reverse] using i.isLt
            omega⟩)
          (fun _ _ => mem_univ _)
          (fun i₁ _ i₂ _ h => by
            have h1 : ts.length - 1 - i₁.val = ts.length - 1 - i₂.val := congrArg Fin.val h
            have hi₁ : i₁.val < ts.length := by simpa only [List.length_reverse] using i₁.isLt
            have hi₂ : i₂.val < ts.length := by simpa only [List.length_reverse] using i₂.isLt
            exact Fin.ext (by omega))
          (fun j _ => ⟨⟨ts.length - 1 - j.val, by rw [List.length_reverse]; omega⟩, mem_univ _,
            Fin.ext (by dsimp; omega)⟩)
          (fun _ _ => rfl)
      omega
    have hasc_rev : ts.reverse.Pairwise fun a b => a.b * b.a ≤ b.b * a.a :=
      List.pairwise_reverse.mpr hts.ratio_sorted
    have hrem_rev_len : (greedyList ts C).reverse.length = ts.reverse.length := by simp
    obtain ⟨vRev', hvRev'_le, hvRev'_w, hvRev'_v⟩ :=
      exists_capForward_le_value ts.reverse (greedyList ts C).reverse (2 * P) hrem_rev_len
        (fun t ht => hpos t (List.mem_reverse.mp ht)) hasc_rev vRev hvRev_le_av hvRev_sum
    have hcapAdd_len : (capForwardAux ts (greedyRemList ts C) (2 * P) (fun _ => 0)).length =
        ts.length := length_capForwardAux _ _ _ _ (length_greedyRemList ts C)
    have hcapRem_len : (capForwardAux ts.reverse (greedyList ts C).reverse (2 * P)
        (fun _ => 0)).length = ts.reverse.length :=
      length_capForwardAux _ _ _ _ hrem_rev_len
    obtain ⟨sAdd, hsAdd_sub, hsAdd_w, hsAdd_v⟩ :=
      vec_to_sublist_expandCap ts _ hcapAdd_len u' hu'_le
    obtain ⟨sRem, hsRem_sub, hsRem_w, hsRem_v⟩ :=
      vec_to_sublist_expandCap ts.reverse _ hcapRem_len vRev' hvRev'_le
    have hvRev_eq : typeWeight ts.reverse vRev = typeWeight ts v ∧
        typeValue ts.reverse vRev = typeValue ts v := by
      have h := reverse_vec_weight_value ts vRev
      have hfun : (fun i : Fin ts.length =>
          vRev ⟨ts.length - 1 - i.val, by rw [List.length_reverse]; omega⟩) = v := by
        funext i
        dsimp only [vRev]
        congr 1
        exact Fin.ext (by dsimp; omega)
      simpa only [hfun] using h
    have hu_w_le_B : typeWeight ts u ≤ B := by
      rw [typeWeight_eq]
      calc ∑ i : Fin ts.length, ts[i.val].a * u i
          ≤ ∑ i : Fin ts.length, P * u i :=
            Finset.sum_le_sum fun i _ =>
              Nat.mul_le_mul_right _ (hab ts[i.val] (List.getElem_mem i.isLt)).2
        _ = P * ∑ i, u i := (Finset.mul_sum _ _ _).symm
        _ ≤ P * (2 * P) := Nat.mul_le_mul_left _ hu_sum_le
        _ = B := by ring
    have hv_w_le_B : typeWeight ts v ≤ B := by
      rw [typeWeight_eq]
      calc ∑ i : Fin ts.length, ts[i.val].a * v i
          ≤ ∑ i : Fin ts.length, P * v i :=
            Finset.sum_le_sum fun i _ =>
              Nat.mul_le_mul_right _ (hab ts[i.val] (List.getElem_mem i.isLt)).2
        _ = P * ∑ i, v i := (Finset.mul_sum _ _ _).symm
        _ ≤ P * (2 * P) := Nat.mul_le_mul_left _ hv_sum_le
        _ = B := by ring
    have hdiff_w : ((typeWeight ts x : ℕ) : ℤ) - ((typeWeight ts g : ℕ) : ℤ) =
        ((typeWeight ts u : ℕ) : ℤ) - ((typeWeight ts v : ℕ) : ℤ) := by
      rw [typeWeight_eq, typeWeight_eq, typeWeight_eq, typeWeight_eq]
      simp only [Nat.cast_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [u, v]
      push_cast
      by_cases h : x i ≤ g i
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, Nat.cast_sub h]; ring
      · have h' := le_of_not_ge h
        rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero, Nat.cast_sub h']; ring
    have hdiff_v : ((typeValue ts x : ℕ) : ℤ) - ((typeValue ts g : ℕ) : ℤ) =
        ((typeValue ts u : ℕ) : ℤ) - ((typeValue ts v : ℕ) : ℤ) := by
      rw [typeValue_eq, typeValue_eq, typeValue_eq, typeValue_eq]
      simp only [Nat.cast_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [u, v]
      push_cast
      by_cases h : x i ≤ g i
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, Nat.cast_sub h]; ring
      · have h' := le_of_not_ge h
        rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero, Nat.cast_sub h']; ring
    let w := typeWeight ts v
    have hsRem_w_eq : (sRem.map Prod.fst).sum = w :=
      hsRem_w.trans (hvRev'_w.trans hvRev_eq.1)
    have hrem_opt : dpRemInf INF (remItems P ts C) w ≤ (sRem.map Prod.snd).sum :=
      (dpRemInf_spec INF (remItems P ts C) hinf_rem).2.2 w sRem hsRem_sub hsRem_w_eq
    have hrem_lt : dpRemInf INF (remItems P ts C) w < INF :=
      lt_of_le_of_lt hrem_opt
        (lt_of_le_of_lt (sublist_sum_le (hsRem_sub.map Prod.snd)) hinf_rem)
    have hsAdd_w_le : (sAdd.map Prod.fst).sum ≤ min (w + (C - typeWeight ts g)) B := by
      rw [hsAdd_w, hu'_w]
      exact le_min (by omega) hu_w_le_B
    have hadd_opt : (sAdd.map Prod.snd).sum ≤
        dpAdd (addItems P ts C) (min (w + (C - typeWeight ts g)) B) :=
      (dpAdd_spec (addItems P ts C)).2 _ sAdd hsAdd_sub hsAdd_w_le
    refine ⟨w, hv_w_le_B, hrem_lt, ?_⟩
    have hv_bound : dpRemInf INF (remItems P ts C) w ≤ typeValue ts v :=
      hrem_opt.trans ((le_of_eq hsRem_v).trans (hvRev'_v.trans (le_of_eq hvRev_eq.2)))
    have hu_bound : typeValue ts u ≤
        dpAdd (addItems P ts C) (min (w + (C - typeWeight ts g)) B) :=
      hu'_v.trans ((le_of_eq hsAdd_v.symm).trans hadd_opt)
    have hxV_le : (∑ j : Fin n, p₂ j) ≤ C + zeroWeightVal p₁ p₂ + typeValue ts x := by omega
    have hleZ : ((∑ j : Fin n, p₂ j : ℕ) : ℤ) +
        ((dpRemInf INF (remItems P ts C) w : ℕ) : ℤ) ≤
        (C : ℤ) + ((zeroWeightVal p₁ p₂ : ℕ) : ℤ) + ((typeValue ts g : ℕ) : ℤ) +
          ((dpAdd (addItems P ts C) (min (w + (C - typeWeight ts g)) B) : ℕ) : ℤ) := by
      have hxZ : ((∑ j : Fin n, p₂ j : ℕ) : ℤ) ≤
          (C : ℤ) + ((zeroWeightVal p₁ p₂ : ℕ) : ℤ) + ((typeValue ts x : ℕ) : ℤ) := by
        exact_mod_cast hxV_le
      have hvZ : ((dpRemInf INF (remItems P ts C) w : ℕ) : ℤ) ≤ ((typeValue ts v : ℕ) : ℤ) := by
        exact_mod_cast hv_bound
      have huZ : ((typeValue ts u : ℕ) : ℤ) ≤
          ((dpAdd (addItems P ts C) (min (w + (C - typeWeight ts g)) B) : ℕ) : ℤ) := by
        exact_mod_cast hu_bound
      linarith
    exact_mod_cast hleZ

/-! ## Binary Search Characterization and Type-List Permutations -/

theorem optMakespanR2_le_iff {n : ℕ} (p₁ p₂ : Fin n → ℕ) (C : ℕ) :
    optMakespanR2 p₁ p₂ ≤ C ↔ ∃ σ : Fin n → Fin 2, makespanR2 p₁ p₂ σ ≤ C := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := exists_makespanR2_eq_optMakespanR2 p₁ p₂
    exact ⟨σ, hσ.le.trans h⟩
  · rintro ⟨σ, hσ⟩
    exact (optMakespanR2_le p₁ p₂ σ).trans hσ

theorem optMakespanR2_le_min_sums {n : ℕ} (p₁ p₂ : Fin n → ℕ) :
    optMakespanR2 p₁ p₂ ≤ min (∑ j : Fin n, p₁ j) (∑ j : Fin n, p₂ j) := by
  refine le_min ?_ ?_
  · rw [optMakespanR2_le_iff]
    refine ⟨fun _ => 0, (makespanR2_le_iff p₁ p₂ _).2 ⟨?_, ?_⟩⟩
    · simp
    · simp
  · rw [optMakespanR2_le_iff]
    refine ⟨fun _ => 1, (makespanR2_le_iff p₁ p₂ _).2 ⟨?_, ?_⟩⟩
    · simp
    · simp

theorem optMakespanR2_eq_zero_of_pMax_zero {n : ℕ} (p₁ p₂ : Fin n → ℕ)
    (h0 : pMaxR2 p₁ p₂ = 0) :
    optMakespanR2 p₁ p₂ = 0 := by
  have hle : optMakespanR2 p₁ p₂ ≤ 0 := by
    refine (optMakespanR2_le_min_sums p₁ p₂).trans ((min_le_left _ _).trans ?_)
    have hsum0 : ∑ j : Fin n, p₁ j = 0 :=
      Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (h0 ▸ le_pMaxR2_left p₁ p₂ j)
    omega
  omega

end Papers.arxiv_2602_06514
