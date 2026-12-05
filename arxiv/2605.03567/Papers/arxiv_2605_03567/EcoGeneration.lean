module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Bernini, Stefano Bilotta, Elisa
   Pergola, "An Identity for Catalan Numbers via Restricted Dyck Paths", arXiv:2605.03567,
   https://arxiv.org/abs/2605.03567. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03567.RestrictedDyck

import Mathlib.Tactic.Linarith

/-!
# ECO Operator `θ` on Restricted Dyck Paths

This module formalizes the first part of Section 3 of `arXiv:2605.03567`:
- insertion of the factor `UD` at a site (`insertUD`) and its left inverse `removeFirstPeak`;
- the ECO operator `θ : 𝒟_n^{(h,k)} → 𝒫(𝒟_{n+1}^{(h,k)})` (`ecoChildren`), proved disjoint
  (Property 1, `main.tex:136`) and exhaustive (Property 2, `main.tex:138`).

## Main definitions

- `Papers.arxiv_2605_03567.insertUD`: inserts `UD` before step index `r` of a `DyckWord`.
- `Papers.arxiv_2605_03567.removeFirstPeak`: deletes the leftmost peak `UD` of a nonempty
  `DyckWord`.
- `Papers.arxiv_2605_03567.activeSiteBound`: number `F(P)` of active sites of `P ∈ 𝒟^{(h,k)}`.
- `Papers.arxiv_2605_03567.ecoChildren`: the finite set `θ(P)` of children produced by `θ`.

## Main results

- `Papers.arxiv_2605_03567.ecoChildren_disjoint`: Property 1 (`θ(P) ∩ θ(Q) = ∅` for `P ≠ Q`).
- `Papers.arxiv_2605_03567.existsUnique_ecoParent`: Properties 1 & 2 combined (every
  `Q' ∈ 𝒟_{n+1}^{(h,k)}` lies in `θ(Q)` for a unique `Q ∈ 𝒟_n^{(h,k)}`).
-/

public section

namespace Papers.arxiv_2605_03567

open List DyckStep Finset

/-! ### Inserting `UD` at a site and removing the leftmost peak -/

/-- Insert the factor `UD` into `p` at site `r` (immediately before step `r`). -/
def insertUD (p : DyckWord) (r : ℕ) : DyckWord where
  toList := p.toList.take r ++ [DyckStep.U, DyckStep.D] ++ p.toList.drop r
  count_U_eq_count_D := by
    have hsplit : p.toList.take r ++ p.toList.drop r = p.toList := take_append_drop r p.toList
    have hcu : ([DyckStep.U, DyckStep.D]).count DyckStep.U = 1 := rfl
    have hcd : ([DyckStep.U, DyckStep.D]).count DyckStep.D = 1 := rfl
    have hbal := p.count_U_eq_count_D
    rw [← hsplit, count_append, count_append] at hbal
    simp only [count_append, hcu, hcd]
    omega
  count_D_le_count_U i := by
    set L := p.toList.take r
    set R := p.toList.drop r
    have hL : L.length = min r p.toList.length := length_take
    have hcu1 : ([DyckStep.U]).count DyckStep.U = 1 := rfl
    have hcd1 : ([DyckStep.U]).count DyckStep.D = 0 := rfl
    have hcu2 : ([DyckStep.U, DyckStep.D]).count DyckStep.U = 1 := rfl
    have hcd2 : ([DyckStep.U, DyckStep.D]).count DyckStep.D = 1 := rfl
    by_cases hi1 : i ≤ L.length
    · have htake : (L ++ [DyckStep.U, DyckStep.D] ++ R).take i = p.toList.take i := by
        rw [append_assoc, take_append_of_le_length hi1, take_take, Nat.min_eq_left (by omega)]
      rw [htake]
      exact p.count_D_le_count_U i
    · by_cases hi2 : i = L.length + 1
      · have htake : (L ++ [DyckStep.U, DyckStep.D] ++ R).take i = L ++ [DyckStep.U] := by
          rw [hi2, append_assoc, take_append, take_of_length_le (by omega)]
          have hsub : L.length + 1 - L.length = 1 := by omega
          rw [hsub]
          rfl
        rw [htake, count_append, count_append, hcu1, hcd1]
        have hle := p.count_D_le_count_U r
        change L.count DyckStep.D ≤ L.count DyckStep.U at hle
        omega
      · have hi3 : L.length + 2 ≤ i := by omega
        have hlen : (L ++ [DyckStep.U, DyckStep.D]).length = L.length + 2 := by simp
        have htake : (L ++ [DyckStep.U, DyckStep.D] ++ R).take i =
            L ++ [DyckStep.U, DyckStep.D] ++ R.take (i - L.length - 2) := by
          rw [take_append, take_of_length_le (by omega), hlen,
            show i - (L.length + 2) = i - L.length - 2 by omega]
        have htake_p : p.toList.take (i - 2) = L ++ R.take (i - L.length - 2) := by
          conv_lhs => rw [← take_append_drop r p.toList]
          rw [take_append, take_of_length_le (by change L.length ≤ i - 2; omega),
            show i - 2 - L.length = i - L.length - 2 by omega]
        rw [htake, count_append, count_append, count_append, count_append, hcu2, hcd2]
        have hle := p.count_D_le_count_U (i - 2)
        rw [htake_p, count_append, count_append] at hle
        omega

theorem toList_insertUD (p : DyckWord) (r : ℕ) :
    (insertUD p r).toList = p.toList.take r ++ [DyckStep.U, DyckStep.D] ++ p.toList.drop r := by
  rfl

@[simp]
theorem semilength_insertUD (p : DyckWord) (r : ℕ) :
    (insertUD p r).semilength = p.semilength + 1 := by
  have hsplit : p.toList.take r ++ p.toList.drop r = p.toList := take_append_drop r p.toList
  have hcu : ([DyckStep.U, DyckStep.D]).count DyckStep.U = 1 := rfl
  change (p.toList.take r ++ [DyckStep.U, DyckStep.D] ++ p.toList.drop r).count DyckStep.U =
    p.toList.count DyckStep.U + 1
  rw [count_append, count_append, hcu]
  conv_rhs => rw [← hsplit, count_append]
  omega

@[simp]
theorem insertUD_ne_zero (p : DyckWord) (r : ℕ) : insertUD p r ≠ 0 := by
  intro h
  have := congrArg DyckWord.semilength h
  simp at this

theorem length_toList_insertUD (p : DyckWord) (r : ℕ) :
    (insertUD p r).toList.length = p.toList.length + 2 := by
  rw [← DyckWord.two_mul_semilength_eq_length, ← DyckWord.two_mul_semilength_eq_length,
    semilength_insertUD]
  omega

theorem getElem?_insertUD_lt {p : DyckWord} {r i : ℕ} (hr : r ≤ p.toList.length) (hi : i < r) :
    (insertUD p r).toList[i]? = p.toList[i]? := by
  rw [toList_insertUD, append_assoc, getElem?_append_left (by simp; omega),
    getElem?_take_of_lt hi]

theorem getElem?_insertUD_self {p : DyckWord} {r : ℕ} (hr : r ≤ p.toList.length) :
    (insertUD p r).toList[r]? = some .U := by
  have hlen : (p.toList.take r).length = r := length_take_of_le hr
  rw [toList_insertUD, append_assoc, getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self]
  rfl

theorem getElem?_insertUD_succ {p : DyckWord} {r : ℕ} (hr : r ≤ p.toList.length) :
    (insertUD p r).toList[r + 1]? = some .D := by
  have hlen : (p.toList.take r).length = r := length_take_of_le hr
  rw [toList_insertUD, append_assoc, getElem?_append_right (by rw [hlen]; omega), hlen,
    show r + 1 - r = 1 by omega]
  rfl

theorem getElem?_insertUD_add_two {p : DyckWord} {r j : ℕ} (hr : r ≤ p.toList.length)
    (hj : r ≤ j) : (insertUD p r).toList[j + 2]? = p.toList[j]? := by
  rw [toList_insertUD, getElem?_append_right (by simp; omega)]
  have hlen : (p.toList.take r ++ [DyckStep.U, DyckStep.D]).length = r + 2 := by
    simp [length_take_of_le hr]
  rw [hlen, show j + 2 - (r + 2) = j - r by omega, getElem?_drop,
    show r + (j - r) = j by omega]

theorem heightAt_insertUD_le {p : DyckWord} {r i : ℕ} (hr : r ≤ p.toList.length) (hi : i ≤ r) :
    heightAt (insertUD p r) i = heightAt p i := by
  rw [heightAt_eq_count_sub, heightAt_eq_count_sub, toList_insertUD, append_assoc,
    take_append_of_le_length (by simp; omega), take_take, Nat.min_eq_left hi]

theorem heightAt_insertUD_succ {p : DyckWord} {r : ℕ} (hr : r ≤ p.toList.length) :
    heightAt (insertUD p r) (r + 1) = heightAt p r + 1 := by
  rw [heightAt_succ_of_getElem?_eq_U (getElem?_insertUD_self hr),
    heightAt_insertUD_le hr le_rfl]

theorem heightAt_insertUD_add_two {p : DyckWord} {r j : ℕ} (hr : r ≤ p.toList.length)
    (hj : r ≤ j) : heightAt (insertUD p r) (j + 2) = heightAt p j := by
  rw [heightAt_eq_count_sub, heightAt_eq_count_sub]
  have hlen : (p.toList.take r ++ [DyckStep.U, DyckStep.D]).length = r + 2 := by
    simp [length_take_of_le hr]
  have htake : (insertUD p r).toList.take (j + 2) =
      p.toList.take r ++ [DyckStep.U, DyckStep.D] ++ (p.toList.drop r).take (j - r) := by
    rw [toList_insertUD, take_append, take_of_length_le (by omega), hlen,
      show j + 2 - (r + 2) = j - r by omega]
  have htake_p : p.toList.take j = p.toList.take r ++ (p.toList.drop r).take (j - r) := by
    conv_lhs => rw [← take_append_drop r p.toList]
    rw [take_append, take_of_length_le (by simp; omega), length_take_of_le hr]
  have hcu2 : ([DyckStep.U, DyckStep.D]).count DyckStep.U = 1 := rfl
  have hcd2 : ([DyckStep.U, DyckStep.D]).count DyckStep.D = 1 := rfl
  rw [htake, htake_p, count_append, count_append, count_append, count_append,
    count_append, count_append, hcu2, hcd2]
  omega

theorem height_insertUD {p : DyckWord} {r : ℕ} (hr : r ≤ p.toList.length) :
    height (insertUD p r) = max (height p) (heightAt p r + 1) := by
  apply le_antisymm
  · rw [height_le_iff_forall]
    intro i
    by_cases hi1 : i ≤ r
    · rw [heightAt_insertUD_le hr hi1]
      exact (heightAt_le_height p i).trans (le_max_left _ _)
    · by_cases hi2 : i = r + 1
      · rw [hi2, heightAt_insertUD_succ hr]
        exact le_max_right _ _
      · have hi3 : r + 2 ≤ i := by omega
        have heq : i = (i - 2) + 2 := by omega
        rw [heq, heightAt_insertUD_add_two hr (by omega)]
        exact (heightAt_le_height p (i - 2)).trans (le_max_left _ _)
  · refine max_le ?_ ?_
    · rw [height_le_iff_forall]
      intro j
      by_cases hj : j ≤ r
      · rw [← heightAt_insertUD_le hr hj]
        exact heightAt_le_height _ _
      · rw [← heightAt_insertUD_add_two hr (by omega)]
        exact heightAt_le_height _ _
    · rw [← heightAt_insertUD_succ hr]
      exact heightAt_le_height _ _

private theorem takeWhile_replicate_append_D (m : ℕ) (rest : List DyckStep) :
    (replicate m DyckStep.U ++ DyckStep.D :: rest).takeWhile (· == DyckStep.U) =
      replicate m DyckStep.U := by
  induction m with
  | zero =>
    have hne : (DyckStep.D == DyckStep.U) = false := rfl
    simp [hne]
  | succ m ih =>
    simp [replicate_succ, ih]

theorem initUpRun_insertUD {p : DyckWord} {r : ℕ} (hr : r ≤ initUpRun p) :
    initUpRun (insertUD p r) = r + 1 := by
  have htake : p.toList.take r = replicate r .U := by
    have := congrArg (List.take r) (take_initUpRun p)
    rw [take_take, Nat.min_eq_left hr, take_replicate, Nat.min_eq_left hr] at this
    exact this
  have hlist : (insertUD p r).toList =
      replicate (r + 1) DyckStep.U ++ DyckStep.D :: p.toList.drop r := by
    rw [toList_insertUD, htake]
    calc
      replicate r DyckStep.U ++ [DyckStep.U, DyckStep.D] ++ p.toList.drop r
          = (replicate r DyckStep.U ++ [DyckStep.U]) ++ DyckStep.D :: p.toList.drop r := by
            simp [append_assoc]
      _ = replicate (r + 1) DyckStep.U ++ DyckStep.D :: p.toList.drop r := by rw [replicate_succ']
  rw [initUpRun_eq_length_takeWhile, hlist, takeWhile_replicate_append_D, length_replicate]

theorem drop_initUpRun_insertUD {p : DyckWord} {r : ℕ} (hr : r ≤ initUpRun p) :
    (insertUD p r).toList.drop (r + 1) = DyckStep.D :: p.toList.drop r := by
  have htake : p.toList.take r = replicate r .U := by
    have := congrArg (List.take r) (take_initUpRun p)
    rw [take_take, Nat.min_eq_left hr, take_replicate, Nat.min_eq_left hr] at this
    exact this
  have hlist : (insertUD p r).toList =
      replicate (r + 1) DyckStep.U ++ DyckStep.D :: p.toList.drop r := by
    rw [toList_insertUD, htake]
    calc
      replicate r DyckStep.U ++ [DyckStep.U, DyckStep.D] ++ p.toList.drop r
          = (replicate r DyckStep.U ++ [DyckStep.U]) ++ DyckStep.D :: p.toList.drop r := by
            simp [append_assoc]
      _ = replicate (r + 1) DyckStep.U ++ DyckStep.D :: p.toList.drop r := by rw [replicate_succ']
  rw [hlist, drop_left' (length_replicate)]

theorem initHighValleys_insertUD_self {p : DyckWord} (hp : p ≠ 0) :
    initHighValleys (insertUD p (initUpRun p)) = 0 := by
  rw [initHighValleys_eq_countLeadingDU, initUpRun_insertUD le_rfl, drop_initUpRun_insertUD le_rfl]
  have hD := getElem?_initUpRun_eq_D hp
  have hlt := initUpRun_lt_length hp
  cases hdrop : p.toList.drop (initUpRun p) with
  | nil =>
    have := congrArg List.length hdrop
    simp at this
    omega
  | cons x xs =>
    have hx : x = .D := by
      have h1 : (p.toList.drop (initUpRun p))[0]? = p.toList[initUpRun p]? := by
        simp [getElem?_drop]
      rw [hdrop, hD] at h1
      simpa using h1
    subst hx
    simp

theorem initHighValleys_insertUD_pred {p : DyckWord} (hp : p ≠ 0) :
    initHighValleys (insertUD p (initUpRun p - 1)) = initHighValleys p + 1 := by
  have ht1 : 1 ≤ initUpRun p := one_le_initUpRun hp
  have hr : initUpRun p - 1 ≤ initUpRun p := by omega
  have hdrop_ins : (insertUD p (initUpRun p - 1)).toList.drop (initUpRun p) =
      DyckStep.D :: p.toList.drop (initUpRun p - 1) := by
    have h := drop_initUpRun_insertUD (p := p) (r := initUpRun p - 1) hr
    rwa [show initUpRun p - 1 + 1 = initUpRun p by omega] at h
  rw [initHighValleys_eq_countLeadingDU, initHighValleys_eq_countLeadingDU,
    initUpRun_insertUD hr, show initUpRun p - 1 + 1 = initUpRun p by omega, hdrop_ins]
  have hdrop : p.toList.drop (initUpRun p - 1) = DyckStep.U :: p.toList.drop (initUpRun p) := by
    have hU := getElem?_eq_U_of_lt_initUpRun (p := p) (i := initUpRun p - 1) (by omega)
    have hlt : initUpRun p - 1 < p.toList.length :=
      lt_of_lt_of_le (by omega) (initUpRun_lt_length hp).le
    rw [drop_eq_getElem_cons hlt]
    have hget : p.toList[initUpRun p - 1] = .U := by
      rw [getElem?_eq_getElem hlt, Option.some.injEq] at hU
      exact hU
    rw [hget, show initUpRun p - 1 + 1 = initUpRun p by omega]
  rw [hdrop, countLeadingDU_D_U]

private theorem toList_eq_split_firstPeak {p : DyckWord} (hp : p ≠ 0) :
    p.toList = p.toList.take (initUpRun p - 1) ++ [DyckStep.U, DyckStep.D] ++
      p.toList.drop (initUpRun p + 1) := by
  have ht1 : 1 ≤ initUpRun p := one_le_initUpRun hp
  have hlt : initUpRun p < p.toList.length := initUpRun_lt_length hp
  have hU := getElem?_eq_U_of_lt_initUpRun (p := p) (i := initUpRun p - 1) (by omega)
  have hD := getElem?_initUpRun_eq_D hp
  have hd1 : p.toList.drop (initUpRun p - 1) = DyckStep.U :: p.toList.drop (initUpRun p) := by
    rw [drop_eq_getElem_cons (by omega)]
    have hget : p.toList[initUpRun p - 1]'(by omega) = .U := by
      rw [getElem?_eq_getElem (by omega), Option.some.injEq] at hU; exact hU
    rw [hget, show initUpRun p - 1 + 1 = initUpRun p by omega]
  have hd2 : p.toList.drop (initUpRun p) = DyckStep.D :: p.toList.drop (initUpRun p + 1) := by
    rw [drop_eq_getElem_cons hlt]
    have hget : p.toList[initUpRun p]'hlt = .D := by
      rw [getElem?_eq_getElem hlt, Option.some.injEq] at hD; exact hD
    rw [hget]
  calc
    p.toList = p.toList.take (initUpRun p - 1) ++ p.toList.drop (initUpRun p - 1) :=
      (take_append_drop (initUpRun p - 1) p.toList).symm
    _ = p.toList.take (initUpRun p - 1) ++ [DyckStep.U, DyckStep.D] ++
          p.toList.drop (initUpRun p + 1) := by
      rw [hd1, hd2]
      simp [append_assoc]

/-- Remove the leftmost peak `UD` of a nonempty `DyckWord` (returning `0` on `0`). -/
def removeFirstPeak (p : DyckWord) : DyckWord :=
  if hp : p = 0 then 0
  else
    { toList := p.toList.take (initUpRun p - 1) ++ p.toList.drop (initUpRun p + 1)
      count_U_eq_count_D := by
        have hsplit := toList_eq_split_firstPeak hp
        have hbal := p.count_U_eq_count_D
        have hcu2 : ([DyckStep.U, DyckStep.D]).count DyckStep.U = 1 := rfl
        have hcd2 : ([DyckStep.U, DyckStep.D]).count DyckStep.D = 1 := rfl
        conv_lhs at hbal => rw [hsplit]
        conv_rhs at hbal => rw [hsplit]
        simp only [count_append, hcu2, hcd2] at hbal ⊢
        omega
      count_D_le_count_U := fun i ↦ by
        have ht1 : 1 ≤ initUpRun p := one_le_initUpRun hp
        have hlt : initUpRun p < p.toList.length := initUpRun_lt_length hp
        have htake_rep :
            p.toList.take (initUpRun p - 1) = replicate (initUpRun p - 1) DyckStep.U := by
          have := congrArg (List.take (initUpRun p - 1)) (take_initUpRun p)
          rw [take_take, Nat.min_eq_left (by omega), take_replicate, Nat.min_eq_left (by omega)]
            at this
          exact this
        by_cases hi : i ≤ initUpRun p - 1
        · have ht_eq :
              (p.toList.take (initUpRun p - 1) ++ p.toList.drop (initUpRun p + 1)).take i =
                replicate i DyckStep.U := by
            rw [take_append_of_le_length (by rw [htake_rep, length_replicate]; exact hi),
              htake_rep, take_replicate, Nat.min_eq_left hi]
          rw [ht_eq, count_replicate, ite_eq_right (by decide)]
          exact Nat.zero_le _
        · have hsplit := toList_eq_split_firstPeak hp
          have hlen1 : (p.toList.take (initUpRun p - 1)).length = initUpRun p - 1 := by
            rw [htake_rep, length_replicate]
          have hlen2 :
              (p.toList.take (initUpRun p - 1) ++ [DyckStep.U, DyckStep.D]).length =
                initUpRun p + 1 := by
            simp [hlen1]; omega
          have htp : p.toList.take (i + 2) =
              p.toList.take (initUpRun p - 1) ++ [DyckStep.U, DyckStep.D] ++
                (p.toList.drop (initUpRun p + 1)).take (i - (initUpRun p - 1)) := by
            conv_lhs => rw [hsplit]
            rw [take_append, take_of_length_le (by omega), hlen2,
              show i + 2 - (initUpRun p + 1) = i - (initUpRun p - 1) by omega]
          have htq :
              (p.toList.take (initUpRun p - 1) ++ p.toList.drop (initUpRun p + 1)).take i =
                p.toList.take (initUpRun p - 1) ++
                  (p.toList.drop (initUpRun p + 1)).take (i - (initUpRun p - 1)) := by
            rw [take_append, take_of_length_le (by omega), hlen1]
          have hcu2 : ([DyckStep.U, DyckStep.D]).count DyckStep.U = 1 := rfl
          have hcd2 : ([DyckStep.U, DyckStep.D]).count DyckStep.D = 1 := rfl
          have hle := p.count_D_le_count_U (i + 2)
          rw [htp, count_append, count_append, count_append, count_append, hcu2, hcd2] at hle
          rw [htq, count_append, count_append]
          omega }

/-- Removing the leftmost peak is inverse to inserting `UD` at site `initUpRun p - 1`. -/
theorem insertUD_removeFirstPeak {p : DyckWord} (hp : p ≠ 0) :
    insertUD (removeFirstPeak p) (initUpRun p - 1) = p := by
  ext1
  have ht1 : 1 ≤ initUpRun p := one_le_initUpRun hp
  have hlt : initUpRun p < p.toList.length := initUpRun_lt_length hp
  have hlen1 : (p.toList.take (initUpRun p - 1)).length = initUpRun p - 1 :=
    length_take_of_le (by omega)
  have hrem : (removeFirstPeak p).toList =
      p.toList.take (initUpRun p - 1) ++ p.toList.drop (initUpRun p + 1) := by
    simp [removeFirstPeak, hp]
  rw [toList_insertUD, hrem, take_left' hlen1, drop_left' hlen1]
  exact (toList_eq_split_firstPeak hp).symm

/-- Removing the leftmost peak recovers `p` from `insertUD p r` for every `r ≤ initUpRun p`. -/
theorem removeFirstPeak_insertUD {p : DyckWord} {r : ℕ} (hr : r ≤ initUpRun p) :
    removeFirstPeak (insertUD p r) = p := by
  ext1
  have hr_len : r ≤ p.toList.length := hr.trans (initUpRun_le_length p)
  have hlen1 : (p.toList.take r).length = r := length_take_of_le hr_len
  have hne : insertUD p r ≠ 0 := insertUD_ne_zero p r
  have hinit : initUpRun (insertUD p r) = r + 1 := initUpRun_insertUD hr
  have hrem : (removeFirstPeak (insertUD p r)).toList =
      (insertUD p r).toList.take (initUpRun (insertUD p r) - 1) ++
        (insertUD p r).toList.drop (initUpRun (insertUD p r) + 1) := by
    simp [removeFirstPeak, hne]
  rw [hrem, hinit, show r + 1 - 1 = r by omega, toList_insertUD]
  have ht : (p.toList.take r ++ [DyckStep.U, DyckStep.D] ++ p.toList.drop r).take r =
      p.toList.take r := by
    rw [append_assoc, take_left' hlen1]
  have hd : (p.toList.take r ++ [DyckStep.U, DyckStep.D] ++ p.toList.drop r).drop (r + 1 + 1) =
      p.toList.drop r := by
    have hlen2 : (p.toList.take r ++ [DyckStep.U, DyckStep.D]).length = r + 1 + 1 := by
      simp [hlen1]
    rw [drop_left' hlen2]
  rw [ht, hd, take_append_drop]

theorem semilength_removeFirstPeak {p : DyckWord} (hp : p ≠ 0) :
    (removeFirstPeak p).semilength + 1 = p.semilength := by
  have h := congrArg DyckWord.semilength (insertUD_removeFirstPeak hp)
  rwa [semilength_insertUD] at h

/-- Removing the leftmost peak preserves `IsRestrictedDyck h k` for every `h, k` with `k ≥ 2`. -/
theorem isRestrictedDyck_removeFirstPeak {h k : ℕ} (hk : 2 ≤ k) {p : DyckWord} (hp : p ≠ 0)
    (hres : IsRestrictedDyck h k p) : IsRestrictedDyck h k (removeFirstPeak p) := by
  set q := removeFirstPeak p
  set r := initUpRun p - 1
  have ht1 : 1 ≤ initUpRun p := one_le_initUpRun hp
  have heq : insertUD q r = p := insertUD_removeFirstPeak hp
  have hr_len : r ≤ q.toList.length := by
    have hq_len : q.toList.length + 2 = p.toList.length := by
      have := congrArg (fun w : DyckWord ↦ w.toList.length) heq
      rwa [length_toList_insertUD] at this
    have hlt := initUpRun_lt_length hp
    omega
  rw [isRestrictedDyck_iff] at hres ⊢
  refine ⟨?_, ?_⟩
  · have hht : height p = max (height q) (heightAt q r + 1) := by
      rw [← heq, height_insertUD hr_len]
    omega
  · intro hv
    apply hres.2
    rcases (hasConsecValleysAt_iff q (k - 1) (h - 1)).mp hv with ⟨i, hi_len, hall⟩
    have hi_ge : r ≤ i := by
      by_contra hlt_r
      push Not at hlt_r
      rcases hall 0 (by omega) with ⟨hv0, _⟩
      have hD := ((isValleyAt_iff q _).mp hv0).1
      simp only [mul_zero, add_zero] at hD
      have hU : p.toList[i]? = some .U := getElem?_eq_U_of_lt_initUpRun (by omega)
      have hqU : q.toList[i]? = some .U := by
        rw [← heq, getElem?_insertUD_lt hr_len hlt_r] at hU
        exact hU
      rw [hqU] at hD
      exact absurd hD (by decide)
    rw [hasConsecValleysAt_iff]
    refine ⟨i + 2, ?_, fun s hs ↦ ?_⟩
    · have := congrArg (fun w : DyckWord ↦ w.toList.length) heq
      rw [length_toList_insertUD] at this
      omega
    · rcases hall s hs with ⟨hvs, hys⟩
      rw [isValleyAt_iff] at hvs ⊢
      have h1 : i + 2 + 2 * s = (i + 2 * s) + 2 := by omega
      have h2 : i + 2 + 2 * s + 1 = (i + 2 * s + 1) + 2 := by omega
      rw [← heq]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [h1, getElem?_insertUD_add_two hr_len (by omega)]; exact hvs.1
      · rw [h2, getElem?_insertUD_add_two hr_len (by omega)]; exact hvs.2
      · rw [h2, heightAt_insertUD_add_two hr_len (by omega)]; exact hys

/-! ### Active sites, ECO operator `θ`, and preservation of `𝒟^{(h,k)}` -/

/-- Number of active sites `F(P)` of a restricted path `P ∈ 𝒟^{(h,k)}` (`main.tex:143–202`). -/
def activeSiteBound (h k : ℕ) (p : DyckWord) : ℕ :=
  if p = 0 then 1
  else if initUpRun p < h then initUpRun p + 1
  else if initHighValleys p + 2 < k then h
  else h - 1

theorem activeSiteBound_eq (h k : ℕ) (p : DyckWord) :
    activeSiteBound h k p =
      if p = 0 then 1
      else if initUpRun p < h then initUpRun p + 1
      else if initHighValleys p + 2 < k then h
      else h - 1 := by
  rfl

theorem activeSiteBound_zero (h k : ℕ) : activeSiteBound h k 0 = 1 := by
  simp [activeSiteBound]

theorem activeSiteBound_le_succ_initUpRun {h k : ℕ} {p : DyckWord} (hp : height p ≤ h) :
    activeSiteBound h k p ≤ initUpRun p + 1 := by
  unfold activeSiteBound
  have hle : initUpRun p ≤ h := (initUpRun_le_height p).trans hp
  split_ifs <;> omega

/-- Every active site `r < activeSiteBound h k p` satisfies `r ≤ initUpRun p`. -/
theorem le_initUpRun_of_lt_activeSiteBound {h k : ℕ} {p : DyckWord} (hp : height p ≤ h)
    {r : ℕ} (hr : r < activeSiteBound h k p) : r ≤ initUpRun p := by
  have := activeSiteBound_le_succ_initUpRun (k := k) hp
  omega

/-- Inserting `UD` at any active site preserves `IsRestrictedDyck h k` (`main.tex:155–202`). -/
theorem isRestrictedDyck_insertUD_active {h k : ℕ} (hh : 2 ≤ h) (hk : 2 ≤ k) {p : DyckWord}
    (hp : IsRestrictedDyck h k p) {r : ℕ} (hr : r < activeSiteBound h k p) :
    IsRestrictedDyck h k (insertUD p r) := by
  have hp_ht : height p ≤ h := ((isRestrictedDyck_iff h k p).mp hp).1
  have hp_no := ((isRestrictedDyck_iff h k p).mp hp).2
  have hr_up : r ≤ initUpRun p := le_initUpRun_of_lt_activeSiteBound hp_ht hr
  have hr_len : r ≤ p.toList.length := hr_up.trans (initUpRun_le_length p)
  have hht_r : heightAt p r = r := heightAt_of_le_initUpRun hr_up
  have hr_lt_h : r < h := by
    unfold activeSiteBound at hr
    split_ifs at hr <;> omega
  rw [isRestrictedDyck_iff]
  refine ⟨?_, ?_⟩
  · rw [height_insertUD hr_len, hht_r]
    exact max_le hp_ht (by omega)
  · intro hv
    rcases (hasConsecValleysAt_iff (insertUD p r) (k - 1) (h - 1)).mp hv with ⟨i, hi_len, hall⟩
    have hv0 := hall 0 (by omega)
    simp only [mul_zero, add_zero] at hv0
    have hD0 : (insertUD p r).toList[i]? = some .D := ((isValleyAt_iff _ _).mp hv0.1).1
    have hi_gt : r < i := by
      by_contra hle
      push Not at hle
      have hU : (insertUD p r).toList[i]? = some .U := by
        have hlt_up : i < initUpRun (insertUD p r) := by
          rw [initUpRun_insertUD hr_up]; omega
        exact getElem?_eq_U_of_lt_initUpRun hlt_up
      rw [hU] at hD0
      exact absurd hD0 (by decide)
    by_cases hi_eq : i = r + 1
    · have hy0 : heightAt (insertUD p r) (r + 2) = h - 1 := by
        simpa [hi_eq] using hv0.2
      have hy0' : heightAt (insertUD p r) (r + 2) = r := by
        rw [heightAt_insertUD_add_two hr_len le_rfl, hht_r]
      have hr_eq : r = h - 1 := by omega
      have hp0 : p ≠ 0 := by
        intro h0
        rw [h0, initUpRun_zero] at hr_up
        omega
      have hup_le : initUpRun p ≤ h := (initUpRun_le_height p).trans hp_ht
      by_cases hup_eq : initUpRun p = h
      · have hlt_k : initHighValleys p + 2 < k := by
          unfold activeSiteBound at hr
          rw [ite_eq_right hp0, ite_eq_right (by omega)] at hr
          by_contra hge
          rw [ite_eq_right hge] at hr
          omega
        have hval_q : initHighValleys (insertUD p r) = initHighValleys p + 1 := by
          have hr' : r = initUpRun p - 1 := by omega
          rw [hr']
          exact initHighValleys_insertUD_pred hp0
        have hcnt : ∀ m ≤ k - 1, m ≤ initHighValleys (insertUD p r) := by
          intro m hm
          have hdec : ∀ d : ℕ, d ≤ m →
              d ≤ countLeadingDU ((insertUD p r).toList.drop (r + 1 + 2 * (m - d))) := by
            intro d
            induction d with
            | zero => intro _; exact Nat.zero_le _
            | succ d ih =>
              intro hdm
              set j := m - (d + 1)
              have hj : j < k - 1 := by omega
              have hvj := (isValleyAt_iff _ _).mp (hall j hj).1
              have hDj : (insertUD p r).toList[r + 1 + 2 * j]? = some .D := by
                simpa [hi_eq] using hvj.1
              have hUj : (insertUD p r).toList[r + 1 + 2 * j + 1]? = some .U := by
                simpa [hi_eq] using hvj.2
              have hlt1 : r + 1 + 2 * j + 1 < (insertUD p r).toList.length := by
                by_contra hge
                simp [getElem?_eq_none (Nat.le_of_not_lt hge)] at hUj
              have hdrop_eq : (insertUD p r).toList.drop (r + 1 + 2 * j) =
                  DyckStep.D :: DyckStep.U ::
                    (insertUD p r).toList.drop (r + 1 + 2 * (m - d)) := by
                rw [drop_eq_getElem_cons (by omega), drop_eq_getElem_cons hlt1]
                have hg1 : (insertUD p r).toList[r + 1 + 2 * j]'(by omega) = .D := by
                  rw [getElem?_eq_getElem (by omega), Option.some.injEq] at hDj; exact hDj
                have hg2 : (insertUD p r).toList[r + 1 + 2 * j + 1]'hlt1 = .U := by
                  rw [getElem?_eq_getElem hlt1, Option.some.injEq] at hUj; exact hUj
                rw [hg1, hg2, show r + 1 + 2 * j + 1 + 1 = r + 1 + 2 * (m - d) by omega]
              rw [hdrop_eq, countLeadingDU_D_U]
              have hih := ih (by omega)
              omega
          have h0 := hdec m le_rfl
          rw [Nat.sub_self, mul_zero, add_zero] at h0
          rw [initHighValleys_eq_countLeadingDU, initUpRun_insertUD hr_up]
          exact h0
        have := hcnt (k - 1) le_rfl
        omega
      · have hup_eq' : initUpRun p = r := by omega
        have hU0 : (insertUD p r).toList[r + 2]? = some .U := by
          have := ((isValleyAt_iff _ _).mp hv0.1).2
          simpa [hi_eq] using this
        have hD_p : p.toList[r]? = some .D := hup_eq' ▸ getElem?_initUpRun_eq_D hp0
        rw [getElem?_insertUD_add_two hr_len le_rfl, hD_p] at hU0
        exact absurd hU0 (by decide)
    · have hi2 : r + 2 ≤ i := by omega
      apply hp_no
      rw [hasConsecValleysAt_iff]
      refine ⟨i - 2, ?_, fun s hs ↦ ?_⟩
      · rw [length_toList_insertUD] at hi_len; omega
      · rcases hall s hs with ⟨hvs, hys⟩
        rw [isValleyAt_iff] at hvs ⊢
        have h1 : i + 2 * s = (i - 2 + 2 * s) + 2 := by omega
        have h2 : i + 2 * s + 1 = (i - 2 + 2 * s + 1) + 2 := by omega
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · have hv1 := hvs.1
          rwa [h1, getElem?_insertUD_add_two hr_len (by omega)] at hv1
        · have hv2 := hvs.2
          rwa [h2, getElem?_insertUD_add_two hr_len (by omega)] at hv2
        · rwa [h2, heightAt_insertUD_add_two hr_len (by omega)] at hys

/-- The ECO operator `θ(P)` (`main.tex:133–202`): the finite set of Dyck paths obtained by
inserting `UD` at every active site `r < activeSiteBound h k p`. -/
def ecoChildren (h k : ℕ) (p : DyckWord) : Finset DyckWord :=
  (Finset.range (activeSiteBound h k p)).image (insertUD p)

theorem ecoChildren_eq_image (h k : ℕ) (p : DyckWord) :
    ecoChildren h k p = (Finset.range (activeSiteBound h k p)).image (insertUD p) := by
  rfl

theorem mem_ecoChildren_iff {h k : ℕ} {p q : DyckWord} :
    q ∈ ecoChildren h k p ↔ ∃ r < activeSiteBound h k p, insertUD p r = q := by
  simp [ecoChildren]

theorem card_ecoChildren {h k : ℕ} {p : DyckWord} (hp : height p ≤ h) :
    (ecoChildren h k p).card = activeSiteBound h k p := by
  unfold ecoChildren
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range _
  · intro r₁ hr₁ r₂ hr₂ heq
    have h1 := le_initUpRun_of_lt_activeSiteBound hp (Finset.mem_range.mp hr₁)
    have h2 := le_initUpRun_of_lt_activeSiteBound hp (Finset.mem_range.mp hr₂)
    have hinit := congrArg initUpRun heq
    rw [initUpRun_insertUD h1, initUpRun_insertUD h2] at hinit
    omega

/-- **ECO Property 1 (`main.tex:136`)**: For distinct `p, q ∈ 𝒟^{(h,k)}`, `θ(p) ∩ θ(q) = ∅`. -/
theorem ecoChildren_disjoint {h k : ℕ} {p q : DyckWord}
    (hp : height p ≤ h) (hq : height q ≤ h) (hne : p ≠ q) :
    Disjoint (ecoChildren h k p) (ecoChildren h k q) := by
  rw [Finset.disjoint_left]
  intro w hwp hwq
  rcases mem_ecoChildren_iff.mp hwp with ⟨r₁, hr₁, rfl⟩
  rcases mem_ecoChildren_iff.mp hwq with ⟨r₂, hr₂, heq⟩
  have h1 := le_initUpRun_of_lt_activeSiteBound hp hr₁
  have h2 := le_initUpRun_of_lt_activeSiteBound hq hr₂
  have hrem := congrArg removeFirstPeak heq
  rw [removeFirstPeak_insertUD h1, removeFirstPeak_insertUD h2] at hrem
  exact hne hrem.symm

/-- **ECO Property 2 (`main.tex:138,206`)**: Every `q' ∈ 𝒟_{n+1}^{(h,k)}` belongs to `θ(q)` for
`q = removeFirstPeak q' ∈ 𝒟_n^{(h,k)}` (when `h ≥ 2, k ≥ 2`). -/
theorem mem_ecoChildren_removeFirstPeak {h k : ℕ} (hh : 2 ≤ h) (hk : 2 ≤ k) {q' : DyckWord}
    (hq'0 : q' ≠ 0) (hq' : IsRestrictedDyck h k q') :
    q' ∈ ecoChildren h k (removeFirstPeak q') := by
  set q := removeFirstPeak q'
  set r := initUpRun q' - 1
  have ht1 : 1 ≤ initUpRun q' := one_le_initUpRun hq'0
  have heq : insertUD q r = q' := insertUD_removeFirstPeak hq'0
  have hq_res : IsRestrictedDyck h k q := isRestrictedDyck_removeFirstPeak hk hq'0 hq'
  have hq'_ht : height q' ≤ h := ((isRestrictedDyck_iff h k q').mp hq').1
  have hr_lt_h : r < h := by
    have := (initUpRun_le_height q').trans hq'_ht
    omega
  rw [mem_ecoChildren_iff]
  refine ⟨r, ?_, heq⟩
  unfold activeSiteBound
  by_cases hq0 : q = 0
  · rw [ite_eq_left hq0]
    have hsemi : q.semilength + 1 = q'.semilength := semilength_removeFirstPeak hq'0
    rw [hq0, DyckWord.semilength_zero, zero_add] at hsemi
    have hup_le : initUpRun q' ≤ 1 := by
      have := (initUpRun_le_height q').trans (height_le_semilength q')
      omega
    omega
  · rw [ite_eq_right hq0]
    have hr_le_q : r ≤ initUpRun q := by
      have hlen_r : r ≤ q.toList.length := by
        have hlen := congrArg (fun w : DyckWord ↦ w.toList.length) heq
        rw [length_toList_insertUD] at hlen
        have hlt := initUpRun_lt_length hq'0
        omega
      have htake_q : q.toList.take r = replicate r DyckStep.U := by
        apply List.ext_getElem?
        intro j
        by_cases hj : j < r
        · rw [getElem?_take_of_lt hj, getElem?_replicate, ite_eq_left hj]
          have h1 := getElem?_insertUD_lt hlen_r hj
          rw [heq] at h1
          rw [← h1]
          exact getElem?_eq_U_of_lt_initUpRun (by omega)
        · rw [getElem?_eq_none (by simp; omega), getElem?_replicate, ite_eq_right hj]
      have hsplit := take_append_drop r q.toList
      rw [htake_q] at hsplit
      have hsub : ∀ (m : ℕ) (tail : List DyckStep),
          m ≤ ((replicate m DyckStep.U ++ tail).takeWhile (· == DyckStep.U)).length := by
        intro m tail
        induction m with
        | zero => exact Nat.zero_le _
        | succ m ih =>
          simp only [replicate_succ, cons_append, takeWhile_cons, beq_self_eq_true, ite_true,
            length_cons]
          omega
      rw [initUpRun_eq_length_takeWhile, ← hsplit]
      exact hsub r (q.toList.drop r)
    by_cases hlt_h : initUpRun q < h
    · rw [ite_eq_left hlt_h]
      omega
    · rw [ite_eq_right hlt_h]
      have hq_up : initUpRun q = h := by
        have hq_ht := ((isRestrictedDyck_iff h k q).mp hq_res).1
        have := (initUpRun_le_height q).trans hq_ht
        omega
      by_cases hr_top : r = h - 1
      · have hr' : r = initUpRun q - 1 := by omega
        have hval_q' : initHighValleys q' = initHighValleys q + 1 := by
          rw [← heq, hr']
          exact initHighValleys_insertUD_pred hq0
        have hup_q' : initUpRun q' = h := by omega
        have hval_lt : initHighValleys q' < k - 1 :=
          initHighValleys_lt_of_isRestricted hq' hup_q'
        have hcond : initHighValleys q + 2 < k := by omega
        rw [ite_eq_left hcond]
        omega
      · split_ifs <;> omega

/-- Combined ECO bijection characterization (Properties 1 & 2, `main.tex:135–139`):
every `q' ∈ 𝒟_{n+1}^{(h,k)}` has a unique parent `q ∈ 𝒟_n^{(h,k)}` with `q' ∈ θ(q)`. -/
theorem existsUnique_ecoParent {h k n : ℕ} (hh : 2 ≤ h) (hk : 2 ≤ k)
    (q' : RestrictedDyck h k (n + 1)) :
    ∃! q : RestrictedDyck h k n, q'.val ∈ ecoChildren h k q.val := by
  have hq'0 : q'.val ≠ 0 := by
    intro h0
    have := q'.semilength_eq
    rw [h0, DyckWord.semilength_zero] at this
    omega
  have hq_semi : (removeFirstPeak q'.val).semilength = n := by
    have := semilength_removeFirstPeak hq'0
    have := q'.semilength_eq
    omega
  let q0 : RestrictedDyck h k n :=
    ⟨removeFirstPeak q'.val, hq_semi, isRestrictedDyck_removeFirstPeak hk hq'0 q'.isRestricted⟩
  refine ⟨q0, mem_ecoChildren_removeFirstPeak hh hk hq'0 q'.isRestricted, ?_⟩
  intro q hmem
  by_contra hne
  have hval_ne : q.val ≠ q0.val := fun e ↦ hne (RestrictedDyck.ext e)
  have hdisj := ecoChildren_disjoint (k := k)
    ((isRestrictedDyck_iff h k q.val).mp q.isRestricted).1
    ((isRestrictedDyck_iff h k q0.val).mp q0.isRestricted).1 hval_ne
  exact Finset.disjoint_left.mp hdisj hmem
    (mem_ecoChildren_removeFirstPeak hh hk hq'0 q'.isRestricted)

end Papers.arxiv_2605_03567
