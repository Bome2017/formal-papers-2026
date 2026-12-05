module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Dallot, Darya Melnyk, Maciej Pacut,
   Stefan Schmid, "Online Graph Embedding in Star Graphs", arXiv:2605.17051,
   https://arxiv.org/abs/2605.17051. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Lex
public import Papers.arxiv_2605_17051.Model
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Prod.Lex.Basic

/-!
# Optimal Offline Reference `OPT*`, Phases, and the Tracking Lemma

This module formalizes Definitions 1 and 2 (`def:phase_and_pivot`, `def:OPTstar`),
Lemma 1 (`lem:phaseStartsWithX`), and Lemma 2 (`lem:tracking`, Appendix A `apx:tracking`) of
Julien Dallot, Darya Melnyk, Maciej Pacut, and Stefan Schmid,
*Online Graph Embedding in Star Graphs* (`arXiv:2605.17051`).

## Main definitions

* `Papers.arxiv_2605_17051.phaseLengths`: run lengths of consecutive maximal phases of a
  center-node trajectory (`def:phase_and_pivot`).
* `Papers.arxiv_2605_17051.IsPhase`: predicate characterizing a maximal phase `[i, j]` with
  pivot `x`.
* `Papers.arxiv_2605_17051.IsOptStar`: the optimal offline center trajectory minimizing the
  lexicographic order on the reversed sequence of phase lengths (`def:OPTstar`).
* `Papers.arxiv_2605_17051.candBefore`: the candidate set just before serving request `i`.

## Main results

* `Papers.arxiv_2605_17051.exists_isOptStar`: existence of an `OPT*` trajectory on any finite
  guest node set and finite request sequence.
* `Papers.arxiv_2605_17051.optStar_center_mem_of_ne_prev`,
  `Papers.arxiv_2605_17051.optStar_phase_starts_with_pivot`: Lemma 1 (`lem:phaseStartsWithX`).
* `Papers.arxiv_2605_17051.optStar_stepCost_eq_one_or_two`: every step of `OPT*` costs `1` or
  `2`.
* `Papers.arxiv_2605_17051.tracking_lemma`: Lemma 2 (`lem:tracking`, Appendix A `apx:tracking`),
  characterizing PivotTracking's intersection vs. union behavior by `OPT*`'s per-step cost.
-/

public section

namespace Papers.arxiv_2605_17051

private theorem getElem_cons_pred {α : Type*} (x₀ : α) (cs : List α) {t : ℕ}
    (ht0 : 0 < t) (ht : t < (x₀ :: cs).length) :
    (x₀ :: cs)[t] = cs[t - 1]'(by simp at ht; omega) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0.ne'
  rfl

private theorem getElem_cons_zero {α : Type*} (x₀ : α) (cs : List α) {t : ℕ}
    (ht0 : t = 0) (ht : t < (x₀ :: cs).length) :
    (x₀ :: cs)[t] = x₀ := by
  subst ht0
  rfl

/-! ### Phase lengths and lexicographic comparison -/

section Phases

variable {X : Type*} [DecidableEq X]

private def phaseLengthsAux (cur : X) (cnt : ℕ) : List X → List ℕ
  | [] => [cnt]
  | y :: ys =>
    if y = cur then phaseLengthsAux cur (cnt + 1) ys
    else cnt :: phaseLengthsAux y 1 ys

/-- Run lengths of the maximal consecutive constant phases of a center trajectory
(Definition 1, `def:phase_and_pivot`). -/
def phaseLengths : List X → List ℕ
  | [] => []
  | x :: xs => phaseLengthsAux x 1 xs

@[simp]
theorem phaseLengths_nil : phaseLengths ([] : List X) = [] := by
  rfl

private theorem phaseLengthsAux_replicate (x : X) (cnt k : ℕ) :
    phaseLengthsAux x cnt (List.replicate k x) = [cnt + k] := by
  induction k generalizing cnt with
  | zero => simp [phaseLengthsAux]
  | succ k ih =>
    simp only [List.replicate_succ, phaseLengthsAux, ↓reduceIte, ih]
    congr 1
    omega

theorem phaseLengths_replicate (x : X) {L : ℕ} (hL : 0 < L) :
    phaseLengths (List.replicate L x) = [L] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  change phaseLengthsAux x 1 (List.replicate k x) = [k + 1]
  rw [phaseLengthsAux_replicate]
  congr 1
  omega

private theorem phaseLengthsAux_append_of_ne (cur : X) (cnt : ℕ) (xs : List X) (b : X)
    (ys : List X) (hne : xs.getLastD cur ≠ b) :
    phaseLengthsAux cur cnt (xs ++ b :: ys) =
      phaseLengthsAux cur cnt xs ++ phaseLengthsAux b 1 ys := by
  induction xs generalizing cur cnt with
  | nil =>
    simp only [List.getLastD_nil] at hne
    simp [phaseLengthsAux, hne.symm]
  | cons a as ih =>
    have hlast : as.getLastD a ≠ b := by
      cases as with
      | nil => simpa using hne
      | cons a' as' =>
        have h1 : (a :: a' :: as').getLastD cur = (a' :: as').getLast (List.cons_ne_nil _ _) := by
          simp [List.getLastD]
        have h2 : (a' :: as').getLastD a = (a' :: as').getLast (List.cons_ne_nil _ _) := by
          simp [List.getLastD]
        rw [h2, ← h1]
        exact hne
    simp only [List.cons_append, phaseLengthsAux]
    split_ifs with h
    · subst h
      exact ih a (cnt + 1) hlast
    · simp only [List.cons_append]
      congr 1
      exact ih a 1 hlast

theorem phaseLengths_append_of_ne {xs ys : List X}
    (hne : ∀ a, xs.getLast? = some a → ∀ b, ys.head? = some b → a ≠ b) :
    phaseLengths (xs ++ ys) = phaseLengths xs ++ phaseLengths ys := by
  cases xs with
  | nil => simp [phaseLengths]
  | cons a as =>
    cases ys with
    | nil => simp [phaseLengths]
    | cons b bs =>
      have hlast : as.getLastD a ≠ b := by
        have hga : (a :: as).getLast? = some (as.getLastD a) := by
          cases as with
          | nil => simp
          | cons c cs => simp [List.getLast?_eq_some_getLast, List.getLastD]
        exact hne (as.getLastD a) hga b rfl
      change phaseLengthsAux a 1 (as ++ b :: bs) =
        phaseLengthsAux a 1 as ++ phaseLengthsAux b 1 bs
      exact phaseLengthsAux_append_of_ne a 1 as b bs hlast

/-- Shortening a maximal constant run of `x` while keeping the suffix after it unchanged strictly
decreases `(phaseLengths cs).reverse` in the lexicographic order. -/
theorem phaseLengths_rev_lex_of_shorter_run
    {pref pref' suf : List X} {x : X} {L L' : ℕ}
    (hL' : 0 < L') (hLt : L' < L)
    (hpref : ∀ a, pref.getLast? = some a → a ≠ x)
    (hpref' : ∀ a, pref'.getLast? = some a → a ≠ x)
    (hsuf : ∀ b, suf.head? = some b → b ≠ x) :
    List.Lex (· < ·)
      (phaseLengths (pref' ++ List.replicate L' x ++ suf)).reverse
      (phaseLengths (pref ++ List.replicate L x ++ suf)).reverse := by
  have hL : 0 < L := lt_trans hL' hLt
  have hrep_head : ∀ {k : ℕ}, 0 < k → ∀ b, (List.replicate k x).head? = some b → b = x := by
    intro k hk b hb
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp only [List.replicate_succ, List.head?_cons, Option.some.injEq] at hb
    exact hb.symm
  have hrep_last : ∀ {k : ℕ}, 0 < k → ∀ a, (List.replicate k x).getLast? = some a → a = x := by
    intro k hk a ha
    rw [List.getLast?_eq_some_getLast (by simp [hk.ne']), Option.some.injEq] at ha
    rw [← ha, List.getLast_replicate]
  have h1 : phaseLengths (pref ++ List.replicate L x ++ suf) =
      phaseLengths pref ++ [L] ++ phaseLengths suf := by
    rw [phaseLengths_append_of_ne, phaseLengths_append_of_ne, phaseLengths_replicate x hL]
    · intro a ha b hb
      rw [hrep_head hL b hb]
      exact hpref a ha
    · intro a ha b hb
      rw [List.getLast?_append_of_ne_nil _ (by simp [hL.ne'])] at ha
      rw [hrep_last hL a ha]
      exact (hsuf b hb).symm
  have h2 : phaseLengths (pref' ++ List.replicate L' x ++ suf) =
      phaseLengths pref' ++ [L'] ++ phaseLengths suf := by
    rw [phaseLengths_append_of_ne, phaseLengths_append_of_ne, phaseLengths_replicate x hL']
    · intro a ha b hb
      rw [hrep_head hL' b hb]
      exact hpref' a ha
    · intro a ha b hb
      rw [List.getLast?_append_of_ne_nil _ (by simp [hL'.ne'])] at ha
      rw [hrep_last hL' a ha]
      exact (hsuf b hb).symm
  rw [h1, h2]
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
  exact List.Lex.append_left _ (List.Lex.rel hLt) _

/-- A maximal phase `[i, j]` of a center trajectory `cs` with pivot `x`
(Definition 1, `def:phase_and_pivot`). -/
structure IsPhase (cs : List X) (i j : ℕ) (x : X) : Prop where
  /-- Phase start precedes or equals phase end. -/
  le_end : i ≤ j
  /-- Phase end lies within `cs`. -/
  end_lt : j < cs.length
  /-- Every index in `[i, j]` has pivot `x`. -/
  eq_pivot : ∀ (t : ℕ) (ht : t < cs.length), i ≤ t → t ≤ j → cs[t] = x
  /-- Maximality on the left. -/
  left_max : ∀ (hi : 0 < i), cs[i - 1]'(by omega) ≠ x
  /-- Maximality on the right. -/
  right_max : ∀ (hj : j + 1 < cs.length), cs[j + 1] ≠ x

end Phases

/-! ### Sum form of `centerScheduleCost` and `OPT*` -/

section OptStarDef

variable {X : Type} [DecidableEq X]

/-- Express `centerScheduleCost` as a finite sum over request indices `Fin reqs.length`, using
`(x₀ :: cs)[i]` as the center before step `i` and `cs[i]` as the center at step `i`. -/
theorem centerScheduleCost_eq_sum (x₀ : X) (reqs : List (Request X)) (cs : List X)
    (hlen : cs.length = reqs.length) :
    centerScheduleCost x₀ reqs cs =
      ∑ i : Fin reqs.length,
        centerStepCost ((x₀ :: cs)[i.1]'(by simp [hlen])) reqs[i.1] (cs[i.1]'(by omega)) := by
  induction reqs generalizing x₀ cs with
  | nil =>
    cases cs with
    | nil => simp
    | cons _ _ => cases hlen
  | cons r rs ih =>
    cases cs with
    | nil => cases hlen
    | cons c cs' =>
      rw [centerScheduleCost_cons, ih c cs' (Nat.succ.inj hlen)]
      symm
      exact Fin.sum_univ_succ (n := rs.length)
        (fun i : Fin (rs.length + 1) ↦
          centerStepCost
            ((x₀ :: c :: cs')[i.1]'(by rw [List.length_cons, hlen]; exact Nat.lt_succ_of_lt i.2))
            ((r :: rs)[i.1]'i.2) ((c :: cs')[i.1]'(by rw [hlen]; exact i.2)))

/-- `OPT*` (Definition 2, `def:OPTstar`): an optimal offline center trajectory that minimizes the
lexicographic order on the reversed list of phase lengths. -/
structure IsOptStar (x₀ : X) (reqs : List (Request X)) (cs : List X) : Prop where
  /-- Length matches the request sequence. -/
  length_eq : cs.length = reqs.length
  /-- Minimality of total cost over all valid center schedules. -/
  cost_le : ∀ cs' : List X, cs'.length = reqs.length →
    centerScheduleCost x₀ reqs cs ≤ centerScheduleCost x₀ reqs cs'
  /-- Minimality of the reversed phase-length list among optimal schedules. -/
  lex_le : ∀ cs' : List X, cs'.length = reqs.length →
    centerScheduleCost x₀ reqs cs' = centerScheduleCost x₀ reqs cs →
    ¬ List.Lex (· < ·) (phaseLengths cs').reverse (phaseLengths cs).reverse

/-- Existence of an `OPT*` trajectory for any finite guest node set `X` and request list `reqs`. -/
theorem exists_isOptStar [Finite X] (x₀ : X) (reqs : List (Request X)) :
    ∃ cs : List X, IsOptStar x₀ reqs cs := by
  have _ : Fintype X := Fintype.ofFinite X
  let score : (Fin reqs.length → X) → ℕ ×ₗ List ℕ := fun f ↦
    toLex (centerScheduleCost x₀ reqs (List.ofFn f), (phaseLengths (List.ofFn f)).reverse)
  have hne : (Finset.univ : Finset (Fin reqs.length → X)).Nonempty :=
    ⟨fun _ ↦ x₀, Finset.mem_univ _⟩
  obtain ⟨f, -, hf⟩ := Finset.exists_min_image Finset.univ score hne
  refine ⟨List.ofFn f, List.length_ofFn, ?_, ?_⟩
  · intro cs' hlen
    let g : Fin reqs.length → X := fun i ↦ cs'[i.1]'(by omega)
    have hof : List.ofFn g = cs' := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i h1 h2; simp [g]
    have hle := hf g (Finset.mem_univ g)
    rw [Prod.Lex.le_iff] at hle
    rcases hle with hlt | ⟨heq, -⟩
    · rw [← hof]; exact le_of_lt hlt
    · rw [← hof]; exact le_of_eq heq
  · intro cs' hlen hcost hlex
    let g : Fin reqs.length → X := fun i ↦ cs'[i.1]'(by omega)
    have hof : List.ofFn g = cs' := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i h1 h2; simp [g]
    have hle := hf g (Finset.mem_univ g)
    have hlt : score g < score f := by
      rw [Prod.Lex.lt_iff]
      right
      refine ⟨?_, ?_⟩
      · simp only [score, ofLex_toLex, hof, hcost]
      · simp only [score, ofLex_toLex, hof]
        exact (List.lt_iff_lex_lt _ _).mpr hlex
    exact not_lt_of_ge hle hlt

end OptStarDef

/-! ### Phase endpoint helpers and Lemma 1 (`lem:phaseStartsWithX`) -/

section Lemma1

private theorem exists_run_end {X : Type*} (cs : List X) (i : ℕ) (hi : i < cs.length) :
    ∃ j, i ≤ j ∧ j < cs.length ∧
      (∀ (t : ℕ) (ht : t < cs.length), i ≤ t → t ≤ j → cs[t] = cs[i]) ∧
      (∀ (hj : j + 1 < cs.length), cs[j + 1] ≠ cs[i]) := by
  classical
  let S : Finset ℕ := (Finset.range cs.length).filter fun j ↦
    i ≤ j ∧ ∀ (t : ℕ) (ht : t < cs.length), i ≤ t → t ≤ j → cs[t] = cs[i]
  have hiS : i ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    refine ⟨hi, le_rfl, fun t _ h1 h2 ↦ ?_⟩
    have : t = i := by omega
    subst this; rfl
  refine ⟨S.max' ⟨i, hiS⟩, ?_, ?_, ?_, ?_⟩
  · exact (Finset.mem_filter.mp (S.max'_mem ⟨i, hiS⟩)).2.1
  · exact Finset.mem_range.mp (Finset.mem_filter.mp (S.max'_mem ⟨i, hiS⟩)).1
  · exact (Finset.mem_filter.mp (S.max'_mem ⟨i, hiS⟩)).2.2
  · intro hj heq
    set j := S.max' ⟨i, hiS⟩
    have hj_mem : j + 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨hj, by have := (Finset.mem_filter.mp (S.max'_mem ⟨i, hiS⟩)).2.1; omega,
        fun t ht h1 h2 ↦ ?_⟩
      by_cases htj : t ≤ j
      · exact (Finset.mem_filter.mp (S.max'_mem ⟨i, hiS⟩)).2.2 t ht h1 htj
      · have : t = j + 1 := by omega
        subst this; exact heq
    have hle : j + 1 ≤ j := S.le_max' (j + 1) hj_mem
    omega

private theorem exists_run_start {X : Type*} (cs : List X) (i : ℕ) (hi : i < cs.length) :
    ∃ (s : ℕ) (hsi : s ≤ i),
      (∀ (t : ℕ) (ht : t < cs.length), s ≤ t → t ≤ i → cs[t] = cs[i]) ∧
      (∀ (hs : 0 < s), cs[s - 1]'(by omega) ≠ cs[i]) := by
  classical
  let S : Finset ℕ := (Finset.range (i + 1)).filter fun s ↦
    ∀ (t : ℕ) (ht : t < cs.length), s ≤ t → t ≤ i → cs[t] = cs[i]
  have hiS : i ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, fun t _ h1 h2 ↦ ?_⟩
    have : t = i := by omega
    subst this; rfl
  set s := S.min' ⟨i, hiS⟩
  have hs_le : s ≤ i := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp (S.min'_mem ⟨i, hiS⟩)).1
    omega
  refine ⟨s, hs_le, (Finset.mem_filter.mp (S.min'_mem ⟨i, hiS⟩)).2, ?_⟩
  intro hs heq
  have hs_mem : s - 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, fun t ht h1 h2 ↦ ?_⟩
    by_cases hts : s ≤ t
    · exact (Finset.mem_filter.mp (S.min'_mem ⟨i, hiS⟩)).2 t ht hts h2
    · have ht_eq : t = s - 1 := by omega
      simp only [ht_eq]
      exact heq
  have hge : s ≤ s - 1 := S.min'_le (s - 1) hs_mem
  omega

private theorem list_decomp_run {X : Type*} {cs : List X} {s j : ℕ} {x : X}
    (hsj : s ≤ j) (hj : j < cs.length)
    (hrun : ∀ (t : ℕ) (ht : t < cs.length), s ≤ t → t ≤ j → cs[t] = x) :
    cs = cs.take s ++ List.replicate (j - s + 1) x ++ cs.drop (j + 1) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left (by omega : s ≤ cs.length)]
    omega
  · intro t ht1 ht2
    by_cases h1 : t < s
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_take]
    · by_cases h2 : t ≤ j
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp [List.getElem_replicate, hrun t ht1 (by omega) h2]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
        have hlen1 : (cs.take s ++ List.replicate (j - s + 1) x).length = j + 1 := by
          simp [Nat.min_eq_left (by omega : s ≤ cs.length)]
          omega
        congr 1
        omega

variable {X : Type} [DecidableEq X]

/-- Lemma 1 (`lem:phaseStartsWithX`), general migration form: whenever `OPT*` changes its central
node before serving request `i`, the new central node must belong to request `i`. -/
theorem optStar_center_mem_of_ne_prev {x₀ : X} {reqs : List (Request X)} {cs : List X}
    (hopt : IsOptStar x₀ reqs cs) {i : ℕ} (hi : i < reqs.length)
    (hne : (x₀ :: cs)[i]'(by simp [hopt.length_eq]; omega) ≠
      cs[i]'(by rw [hopt.length_eq]; exact hi)) :
    cs[i]'(by rw [hopt.length_eq]; exact hi) ∈ reqs[i] := by
  by_contra hnotmem
  have hlen : cs.length = reqs.length := hopt.length_eq
  have hi_cs : i < cs.length := by omega
  set x := cs[i]'hi_cs
  set p := (x₀ :: cs)[i]'(by simp [hlen]; omega)
  obtain ⟨j, hij, hj, hrun, hjmax⟩ := exists_run_end cs i hi_cs
  let cs' : List X := cs.set i p
  have hlen' : cs'.length = reqs.length := by simp [cs', hlen]
  have hcur_eq : ∀ t (ht : t < reqs.length), t ≠ i →
      cs'[t]'(by omega) = cs[t]'(by omega) := by
    intro t ht htne
    exact List.getElem_set_ne htne.symm _
  have hprev_eq : ∀ t (ht : t < reqs.length), t ≠ i + 1 →
      (x₀ :: cs')[t]'(by simp [hlen']; omega) = (x₀ :: cs)[t]'(by simp [hlen]; omega) := by
    intro t ht htne
    cases t with
    | zero => rfl
    | succ t' => exact hcur_eq t' (by omega) (by omega)
  have hstep_i_cs : centerStepCost p reqs[i] x = 3 :=
    centerStepCost_ne_not_mem hne hnotmem
  have hstep_i_cs' : centerStepCost p reqs[i] p ≤ 2 :=
    centerStepCost_same_le_two p reqs[i]
  have hcs'_i : cs'[i]'(by omega) = p := by
    simp only [cs', List.getElem_set_self]
  have hprev_i_cs' : (x₀ :: cs')[i]'(by simp [hlen']; omega) = p :=
    hprev_eq i hi (by omega)
  by_cases hij_eq : j = i
  · -- Phase has length 1: removing it strictly reduces total cost
    have hlt : centerScheduleCost x₀ reqs cs' < centerScheduleCost x₀ reqs cs := by
      rw [centerScheduleCost_eq_sum x₀ reqs cs' hlen', centerScheduleCost_eq_sum x₀ reqs cs hlen]
      apply Finset.sum_lt_sum
      · intro k _
        by_cases hki : k.1 = i
        · have h1 : (x₀ :: cs')[k.1]'(by rw [List.length_cons, hlen']; omega) = p := by
            simpa only [hki] using hprev_i_cs'
          have h2 : cs'[k.1]'(by omega) = p := by simpa only [hki] using hcs'_i
          have h3 : (x₀ :: cs)[k.1]'(by rw [List.length_cons, hlen]; omega) = p := by
            simp only [hki]; rfl
          have h4 : cs[k.1]'(by omega) = x := by simp only [hki]; rfl
          rw [h1, h2, h3, h4]
          have hs1 : centerStepCost p reqs[k.1] p ≤ 2 := centerStepCost_same_le_two p reqs[k.1]
          have hs2 : centerStepCost p reqs[k.1] x = 3 := by simpa only [hki] using hstep_i_cs
          omega
        · by_cases hk1 : k.1 = i + 1
          · have hnext_ne : x ≠ cs[k.1]'(by omega) := by
              have hne_j := hjmax (by omega : j + 1 < cs.length)
              have hkj : k.1 = j + 1 := by omega
              simp only [hkj]
              exact hne_j.symm
            have hprev_k_cs : (x₀ :: cs)[k.1]'(by rw [List.length_cons, hlen]; omega) = x := by
              rw [getElem_cons_pred x₀ cs (by omega)]
              simp only [hk1, Nat.add_sub_cancel]; rfl
            rw [hprev_k_cs, hcur_eq k.1 k.2 hki]
            exact centerStepCost_le_of_ne _ _ hnext_ne
          · rw [hprev_eq k.1 k.2 hk1, hcur_eq k.1 k.2 hki]
      · refine ⟨⟨i, hi⟩, Finset.mem_univ _, ?_⟩
        simp only [hprev_i_cs', hcs'_i]
        change centerStepCost p reqs[i] p < centerStepCost p reqs[i] x
        omega
    exact absurd (hopt.cost_le cs' hlen') (not_le_of_gt hlt)
  · -- Phase has length ≥ 2: shifting its start right by 1 gives ≤ cost and shorter phase
    have hij_lt : i < j := lt_of_le_of_ne hij (Ne.symm hij_eq)
    have hi1 : i + 1 < reqs.length := by omega
    have hcs_i1 : cs[i + 1]'(by omega) = x := hrun (i + 1) (by omega) (by omega) (by omega)
    have hcost_le : centerScheduleCost x₀ reqs cs' ≤ centerScheduleCost x₀ reqs cs := by
      rw [centerScheduleCost_eq_sum x₀ reqs cs' hlen', centerScheduleCost_eq_sum x₀ reqs cs hlen]
      let f' : Fin reqs.length → ℕ := fun k ↦
        centerStepCost ((x₀ :: cs')[k.1]'(by rw [List.length_cons, hlen']; omega)) reqs[k.1]
          (cs'[k.1]'(by omega))
      let f : Fin reqs.length → ℕ := fun k ↦
        centerStepCost ((x₀ :: cs)[k.1]'(by rw [List.length_cons, hlen]; omega)) reqs[k.1]
          (cs[k.1]'(by omega))
      change ∑ k, f' k ≤ ∑ k, f k
      have hpair : f' ⟨i, hi⟩ + f' ⟨i + 1, hi1⟩ ≤ f ⟨i, hi⟩ + f ⟨i + 1, hi1⟩ := by
        have hfi : f ⟨i, hi⟩ = 3 := hstep_i_cs
        have hfi' : f' ⟨i, hi⟩ ≤ 2 := by
          simpa only [f', hprev_i_cs', hcs'_i] using hstep_i_cs'
        have hfi1 : f ⟨i + 1, hi1⟩ = centerStepCost x reqs[i + 1] x := by
          simp only [f, hcs_i1]
          rfl
        have hfi1' : f' ⟨i + 1, hi1⟩ = 1 + centerStepCost x reqs[i + 1] x := by
          simp only [f']
          have hp1' : (x₀ :: cs')[i + 1]'(by simp [hlen']; omega) = p := hcs'_i
          have hc1' : cs'[i + 1]'(by omega) = x := by
            rw [hcur_eq (i + 1) hi1 (by omega), hcs_i1]
          rw [hp1', hc1']
          exact centerStepCost_eq_add_same reqs[i + 1] hne
        omega
      let pair : Finset (Fin reqs.length) := {⟨i, hi⟩, ⟨i + 1, hi1⟩}
      have hne_idx : (⟨i, hi⟩ : Fin reqs.length) ≠ ⟨i + 1, hi1⟩ := by simp
      have hsum' : ∑ k, f' k = (∑ k ∈ pair, f' k) + ∑ k ∈ pairᶜ, f' k :=
        (Finset.sum_add_sum_compl pair f').symm
      have hsum : ∑ k, f k = (∑ k ∈ pair, f k) + ∑ k ∈ pairᶜ, f k :=
        (Finset.sum_add_sum_compl pair f).symm
      rw [hsum', hsum, Finset.sum_pair hne_idx, Finset.sum_pair hne_idx]
      have hcompl : ∑ k ∈ pairᶜ, f' k = ∑ k ∈ pairᶜ, f k := by
        apply Finset.sum_congr rfl
        intro k hk
        simp only [pair, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have hki : k.1 ≠ i := fun h ↦ hk.1 (Fin.ext h)
        have hk1 : k.1 ≠ i + 1 := fun h ↦ hk.2 (Fin.ext h)
        simp only [f', f, hprev_eq k.1 k.2 hk1, hcur_eq k.1 k.2 hki]
      omega
    have hcost_eq : centerScheduleCost x₀ reqs cs' = centerScheduleCost x₀ reqs cs :=
      le_antisymm hcost_le (hopt.cost_le cs' hlen')
    have hcs_decomp :
        cs = cs.take i ++ List.replicate (j - i + 1) x ++ cs.drop (j + 1) :=
      list_decomp_run hij hj hrun
    have hcs'_decomp :
        cs' = (cs.take i ++ [p]) ++ List.replicate (j - i) x ++ cs.drop (j + 1) := by
      apply List.ext_getElem
      · simp [cs', Nat.min_eq_left (by omega : i ≤ cs.length)]
        omega
      · intro t ht1 ht2
        have ht_cs : t < cs.length := by simpa [cs'] using ht1
        by_cases h1 : t < i
        · rw [hcur_eq t (by omega) (by omega)]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_take]
        · by_cases h2 : t = i
          · subst h2
            rw [hcs'_i, List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega),
              List.getElem_append_right (List.length_take_le _ _)]
            simp [Nat.min_eq_left (by omega : t ≤ cs.length)]
          · by_cases h3 : t ≤ j
            · rw [hcur_eq t (by omega) h2, hrun t ht_cs (by omega) h3]
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp only [List.getElem_replicate]; rfl
            · rw [hcur_eq t (by omega) h2]
              rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
              have hlen1 :
                  ((cs.take i ++ [p]) ++ List.replicate (j - i) x).length = j + 1 := by
                simp only [List.length_append, List.length_take, List.length_singleton,
                  List.length_replicate, Nat.min_eq_left (by omega : i ≤ cs.length)]
                omega
              congr 1
              omega
    have hlex : List.Lex (· < ·) (phaseLengths cs').reverse (phaseLengths cs).reverse := by
      have hlhs : (phaseLengths cs').reverse =
          (phaseLengths
            ((cs.take i ++ [p]) ++ List.replicate (j - i) x ++ cs.drop (j + 1))).reverse :=
        congrArg (fun l ↦ (phaseLengths l).reverse) hcs'_decomp
      have hrhs : (phaseLengths cs).reverse =
          (phaseLengths
            (cs.take i ++ List.replicate (j - i + 1) x ++ cs.drop (j + 1))).reverse :=
        congrArg (fun l ↦ (phaseLengths l).reverse) hcs_decomp
      rw [hlhs, hrhs]
      apply phaseLengths_rev_lex_of_shorter_run
        (by omega : 0 < j - i) (by omega : j - i < j - i + 1)
      · intro a ha
        by_cases hi0 : i = 0
        · simp [hi0] at ha
        · have hne_take : cs.take i ≠ [] :=
            List.ne_nil_of_length_pos (by rw [List.length_take_of_le (by omega)]; omega)
          rw [List.getLast?_eq_some_getLast hne_take, Option.some.injEq] at ha
          have hlast : (cs.take i).getLast hne_take = p := by
            rw [List.getLast_eq_getElem]
            have hlen_t : (cs.take i).length = i := List.length_take_of_le (by omega)
            simp only [List.getElem_take, hlen_t]
            exact (getElem_cons_pred x₀ cs (by omega) (by rw [List.length_cons, hlen]; omega)).symm
          rw [← ha, hlast]
          exact hne
      · intro a ha
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil p []),
          List.getLast?_singleton, Option.some.injEq] at ha
        rw [← ha]
        exact hne
      · intro b hb
        by_cases hj1 : j + 1 < cs.length
        · have hne_drop : cs.drop (j + 1) ≠ [] := by simp; omega
          rw [List.head?_eq_some_head hne_drop, Option.some.injEq] at hb
          rw [← hb, List.head_eq_getElem_zero, List.getElem_drop]
          simpa only [Nat.add_zero] using hjmax hj1
        · have : cs.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
          simp [this] at hb
    exact hopt.lex_le cs' hlen' hcost_eq hlex

/-- Lemma 1 (`lem:phaseStartsWithX`): in `OPT*`, the pivot of any phase other than the first phase
of `σ` belongs to the first request of that phase. -/
theorem optStar_phase_starts_with_pivot {x₀ : X} {reqs : List (Request X)} {cs : List X}
    (hopt : IsOptStar x₀ reqs cs) {i j : ℕ} {x : X}
    (hphase : IsPhase cs i j x) (hnotfirst : 0 < i) :
    x ∈ reqs[i]'(by rw [← hopt.length_eq]; exact lt_of_le_of_lt hphase.le_end hphase.end_lt) := by
  have hi_cs : i < cs.length := lt_of_le_of_lt hphase.le_end hphase.end_lt
  have hi : i < reqs.length := by rw [← hopt.length_eq]; exact hi_cs
  have hcs_i : cs[i]'hi_cs = x := hphase.eq_pivot i hi_cs le_rfl hphase.le_end
  have hprev : (x₀ :: cs)[i]'(by simp [hopt.length_eq]; omega) ≠ cs[i]'hi_cs := by
    rw [getElem_cons_pred x₀ cs hnotfirst, hcs_i]
    exact hphase.left_max hnotfirst
  simpa [hcs_i] using optStar_center_mem_of_ne_prev hopt hi hprev

/-- Every step of `OPT*` has cost either `1` or `2` (never `3`). -/
theorem optStar_stepCost_eq_one_or_two {x₀ : X} {reqs : List (Request X)} {cs : List X}
    (hopt : IsOptStar x₀ reqs cs) {i : ℕ} (hi : i < reqs.length) :
    centerStepCost ((x₀ :: cs)[i]'(by simp [hopt.length_eq]; omega)) reqs[i]
      (cs[i]'(by rw [hopt.length_eq]; exact hi)) = 1 ∨
    centerStepCost ((x₀ :: cs)[i]'(by simp [hopt.length_eq]; omega)) reqs[i]
      (cs[i]'(by rw [hopt.length_eq]; exact hi)) = 2 := by
  by_cases hsame :
      (x₀ :: cs)[i]'(by simp [hopt.length_eq]; omega) = cs[i]'(by rw [hopt.length_eq]; exact hi)
  · rw [hsame]
    by_cases hm : cs[i]'(by rw [hopt.length_eq]; exact hi) ∈ reqs[i]
    · left; exact centerStepCost_same_mem _ hm
    · right; exact centerStepCost_same_not_mem _ hm
  · have hmem := optStar_center_mem_of_ne_prev hopt hi hsame
    right
    exact centerStepCost_ne_mem hsame hmem

end Lemma1

/-! ### Lemma 2 (`lem:tracking`, Appendix A `apx:tracking`) -/

section TrackingLemma

variable {X : Type} [DecidableEq X]

/-- Candidate set of PivotTracking immediately before serving request `i` of `reqs`. -/
def candBefore (x₀ : X) (reqs : List (Request X)) (i : ℕ) : Finset X :=
  candSet x₀ (reqs.take i)

@[simp]
theorem candBefore_zero (x₀ : X) (reqs : List (Request X)) :
    candBefore x₀ reqs 0 = {x₀} := by
  unfold candBefore
  simp only [List.take_zero, candSet_nil]

theorem candBefore_succ (x₀ : X) (reqs : List (Request X)) {i : ℕ} (hi : i < reqs.length) :
    candBefore x₀ reqs (i + 1) = candStep (candBefore x₀ reqs i) reqs[i] := by
  unfold candBefore
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, candSet_append,
    candSetFrom_cons, candSetFrom_nil]

private theorem tracking_aux {x₀ : X} {reqs : List (Request X)} {cs : List X}
    (hopt : IsOptStar x₀ reqs cs) (i : ℕ) (hi : i < reqs.length) :
    isIntersection (candBefore x₀ reqs i) reqs[i] ↔
      centerStepCost ((x₀ :: cs)[i]'(by simp [hopt.length_eq]; omega)) reqs[i]
        (cs[i]'(by rw [hopt.length_eq]; exact hi)) = 1 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hlen : cs.length = reqs.length := hopt.length_eq
    have hi_cs : i < cs.length := by omega
    constructor
    · -- Direction 2 (contrapositive): if OPT* pays 2 on reqs[i], then ALG uses union
      intro hinter
      rcases optStar_stepCost_eq_one_or_two hopt hi with h1 | h2
      · exact h1
      · exfalso
        rw [isIntersection_iff_exists_mem] at hinter
        obtain ⟨y, hy_cand, hy_req⟩ := hinter
        -- Find earliest k ≤ i such that y ∈ candBefore t for all t ∈ [k, i]
        let K : Finset ℕ := (Finset.range (i + 1)).filter fun k ↦
          ∀ t, k ≤ t → t ≤ i → y ∈ candBefore x₀ reqs t
        have hiK : i ∈ K := by
          simp only [K, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, fun t h1 h2 ↦ ?_⟩
          have : t = i := by omega
          subst this; exact hy_cand
        set k := K.min' ⟨i, hiK⟩
        have hk_le : k ≤ i := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp (K.min'_mem ⟨i, hiK⟩)).1
          omega
        have hk_mem : ∀ t, k ≤ t → t ≤ i → y ∈ candBefore x₀ reqs t :=
          (Finset.mem_filter.mp (K.min'_mem ⟨i, hiK⟩)).2
        have hk_min : ∀ (hk0 : 0 < k), y ∉ candBefore x₀ reqs (k - 1) := by
          intro hk0 hmem
          have hk1_mem : k - 1 ∈ K := by
            simp only [K, Finset.mem_filter, Finset.mem_range]
            refine ⟨by omega, fun t h1 h2 ↦ ?_⟩
            by_cases htk : k ≤ t
            · exact hk_mem t htk h2
            · have : t = k - 1 := by omega
              subst this; exact hmem
          have := K.min'_le (k - 1) hk1_mem
          omega
        -- Property at k: either k = 0 and y = x₀, or k ≥ 1 and y ∈ reqs[k-1] with OPT* cost 2
        have hk_prop : (k = 0 ∧ y = x₀) ∨
            (0 < k ∧ y ∈ reqs[k - 1]'(by omega) ∧
              centerStepCost ((x₀ :: cs)[k - 1]'(by simp [hlen]; omega))
                (reqs[k - 1]'(by omega)) (cs[k - 1]'(by omega)) = 2) := by
          by_cases hk0 : k = 0
          · left
            have hy0 := hk_mem 0 (by omega) (by omega)
            rw [candBefore_zero, Finset.mem_singleton] at hy0
            exact ⟨hk0, hy0⟩
          · right
            have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
            have hnot := hk_min hkpos
            have hyk := hk_mem k le_rfl hk_le
            have hstep_k : candBefore x₀ reqs k =
                candStep (candBefore x₀ reqs (k - 1)) (reqs[k - 1]'(by omega)) := by
              simpa only [show k - 1 + 1 = k by omega] using
                candBefore_succ x₀ reqs (by omega : k - 1 < reqs.length)
            rw [hstep_k] at hyk
            have hnotinter : ¬ isIntersection (candBefore x₀ reqs (k - 1))
                (reqs[k - 1]'(by omega)) := by
              intro hi_k
              rw [candStep_of_isIntersection hi_k, Finset.mem_inter] at hyk
              exact hnot hyk.1
            rw [candStep_of_not_isIntersection hnotinter, Finset.mem_union] at hyk
            have hy_req_k : y ∈ reqs[k - 1]'(by omega) := by
              rcases hyk with h | h
              · exact (hnot h).elim
              · exact Request.mem_toFinset.mp h
            have hcost_k : centerStepCost ((x₀ :: cs)[k - 1]'(by simp [hlen]; omega))
                (reqs[k - 1]'(by omega)) (cs[k - 1]'(by omega)) = 2 := by
              rcases optStar_stepCost_eq_one_or_two hopt (by omega : k - 1 < reqs.length) with
                hc1 | hc2
              · exact (hnotinter ((ih (k - 1) (by omega) (by omega)).mpr hc1)).elim
              · exact hc2
            exact ⟨hkpos, hy_req_k, hcost_k⟩
        -- For every t ∈ [k, i-1], if OPT* paid 1 on reqs[t], then y ∈ reqs[t]
        have hcheap_mem : ∀ t (ht : t < i), k ≤ t →
            centerStepCost ((x₀ :: cs)[t]'(by simp [hlen]; omega))
              (reqs[t]'(by omega)) (cs[t]'(by omega)) = 1 →
            y ∈ reqs[t]'(by omega) := by
          intro t ht hkt hc1
          have hi_t := (ih t ht (by omega)).mpr hc1
          have hy_next := hk_mem (t + 1) (by omega) (by omega)
          rw [candBefore_succ x₀ reqs (by omega), candStep_of_isIntersection hi_t,
            Finset.mem_inter, Request.mem_toFinset] at hy_next
          exact hy_next.2
        set k₀ := k - 1
        set x := cs[i]'hi_cs
        obtain ⟨j, hij, hj, hrun, hjmax⟩ := exists_run_end cs i hi_cs
        -- Helper: switching to y on [k₀, i] saves at least 1 on steps [0, i]
        have hcost_prefix_save : ∀ (cs' : List X) (hlen' : cs'.length = reqs.length),
            (∀ t (ht : t < k₀), cs'[t]'(by omega) = cs[t]'(by omega)) →
            (∀ t (ht : t ≤ i), k₀ ≤ t → cs'[t]'(by omega) = y) →
            (∑ t ∈ (Finset.univ : Finset (Fin reqs.length)).filter (fun t ↦ t.1 ≤ i),
                centerStepCost ((x₀ :: cs')[t.1]'(by rw [List.length_cons, hlen']; omega)) reqs[t.1]
                  (cs'[t.1]'(by omega))) <
            (∑ t ∈ (Finset.univ : Finset (Fin reqs.length)).filter (fun t ↦ t.1 ≤ i),
                centerStepCost ((x₀ :: cs)[t.1]'(by rw [List.length_cons, hlen]; omega)) reqs[t.1]
                  (cs[t.1]'(by omega))) := by
          intro cs' hlen' hbefore hmid
          apply Finset.sum_lt_sum
          · intro t ht
            have hti : t.1 ≤ i := (Finset.mem_filter.mp ht).2
            by_cases hlt : t.1 < k₀
            · have hcur : cs'[t.1]'(by omega) = cs[t.1]'(by omega) := hbefore t.1 hlt
              have hprev : (x₀ :: cs')[t.1]'(by rw [List.length_cons, hlen']; omega) =
                  (x₀ :: cs)[t.1]'(by rw [List.length_cons, hlen]; omega) := by
                by_cases ht0 : t.1 = 0
                · rw [getElem_cons_zero x₀ cs' ht0, getElem_cons_zero x₀ cs ht0]
                · rw [getElem_cons_pred x₀ cs' (by omega), getElem_cons_pred x₀ cs (by omega)]
                  exact hbefore (t.1 - 1) (by omega)
              rw [hcur, hprev]
            · by_cases heqk : t.1 = k₀ ∧ 0 < k
              · rcases hk_prop with ⟨hk0, -⟩ | ⟨-, hy_k, hcost_k⟩
                · omega
                · have htk : t.1 = k - 1 := heqk.1
                  have hcs'_t : cs'[t.1]'(by omega) = y := hmid t.1 hti (by omega)
                  rw [hcs'_t]
                  have hy_t : y ∈ reqs[t.1] := by simpa [htk] using hy_k
                  have hle2 := centerStepCost_le_two_of_mem
                    ((x₀ :: cs')[t.1]'(by rw [List.length_cons, hlen']; omega)) hy_t
                  have hcs_2 :
                      centerStepCost ((x₀ :: cs)[t.1]'(by rw [List.length_cons, hlen]; omega))
                        reqs[t.1] (cs[t.1]'(by omega)) = 2 := by
                    simpa [htk] using hcost_k
                  omega
              · have hkt : k ≤ t.1 := by omega
                have hprev_y : (x₀ :: cs')[t.1]'(by rw [List.length_cons, hlen']; omega) = y := by
                  by_cases ht0 : t.1 = 0
                  · rw [getElem_cons_zero x₀ cs' ht0]
                    have hk0 : k = 0 := by omega
                    rcases hk_prop with ⟨-, hyx0⟩ | ⟨hkpos, -⟩
                    · exact hyx0.symm
                    · omega
                  · rw [getElem_cons_pred x₀ cs' (by omega)]
                    exact hmid (t.1 - 1) (by omega) (by omega)
                have hcur_y : cs'[t.1]'(by omega) = y := hmid t.1 hti (by omega)
                rw [hprev_y, hcur_y]
                rcases optStar_stepCost_eq_one_or_two hopt t.2 with hc1 | hc2
                · by_cases hti_eq : t.1 = i
                  · have hc1_i :
                        centerStepCost ((x₀ :: cs)[i]'(by rw [List.length_cons, hlen]; omega))
                          reqs[i] x = 1 := by
                      simpa only [hti_eq] using hc1
                    omega
                  · have hy_t := hcheap_mem t.1 (by omega) hkt hc1
                    rw [hc1, centerStepCost_same_mem y hy_t]
                · rw [hc2]
                  exact centerStepCost_same_le_two y reqs[t.1]
          · refine ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, ?_⟩
            have hprev_y : (x₀ :: cs')[i]'(by rw [List.length_cons, hlen']; omega) = y := by
              by_cases hi0 : i = 0
              · rw [getElem_cons_zero x₀ cs' hi0]
                have hk0 : k = 0 := by omega
                rcases hk_prop with ⟨-, hyx0⟩ | ⟨hkpos, -⟩
                · exact hyx0.symm
                · omega
              · rw [getElem_cons_pred x₀ cs' (by omega)]
                exact hmid (i - 1) (by omega) (by omega)
            have hcur_y : cs'[i]'(by omega) = y := hmid i le_rfl (by omega)
            rw [hprev_y, hcur_y, h2, centerStepCost_same_mem y hy_req]
            omega
        -- Split on y = x, or y ≠ x with x reappearing in (i, j], or y ≠ x with no x in (i, j]
        by_cases hyx : y = x
        · -- Subcase A: y = x
          let cs' : List X := List.ofFn fun t : Fin reqs.length ↦
            if k₀ ≤ t.1 ∧ t.1 ≤ i then y else cs[t.1]'(by omega)
          have hlen' : cs'.length = reqs.length := List.length_ofFn
          have hlt : centerScheduleCost x₀ reqs cs' < centerScheduleCost x₀ reqs cs := by
            rw [centerScheduleCost_eq_sum x₀ reqs cs' hlen',
              centerScheduleCost_eq_sum x₀ reqs cs hlen]
            let P : Finset (Fin reqs.length) := Finset.univ.filter fun t ↦ t.1 ≤ i
            rw [← Finset.sum_add_sum_compl P, ← Finset.sum_add_sum_compl P]
            have h1 :
                (∑ t ∈ P, centerStepCost ((x₀ :: cs')[t.1]'(by rw [List.length_cons, hlen']; omega))
                  reqs[t.1] (cs'[t.1]'(by omega))) <
                (∑ t ∈ P, centerStepCost ((x₀ :: cs)[t.1]'(by rw [List.length_cons, hlen]; omega))
                  reqs[t.1] (cs[t.1]'(by omega))) :=
              hcost_prefix_save cs' hlen'
                (fun t ht ↦ by simp only [cs', List.getElem_ofFn]; rw [ite_eq_right (by omega)])
                (fun t ht hkt ↦ by simp only [cs', List.getElem_ofFn]; rw [ite_eq_left ⟨hkt, ht⟩])
            have h2_eq :
                (∑ t ∈ Pᶜ,
                  centerStepCost ((x₀ :: cs')[t.1]'(by rw [List.length_cons, hlen']; omega))
                    reqs[t.1] (cs'[t.1]'(by omega))) =
                (∑ t ∈ Pᶜ,
                  centerStepCost ((x₀ :: cs)[t.1]'(by rw [List.length_cons, hlen]; omega))
                    reqs[t.1] (cs[t.1]'(by omega))) := by
              apply Finset.sum_congr rfl
              intro t ht
              have hti : i < t.1 := by
                simp only [P, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
                  true_and, not_le] at ht
                exact ht
              have hcur : cs'[t.1]'(by omega) = cs[t.1]'(by omega) := by
                simp only [cs', List.getElem_ofFn]
                rw [ite_eq_right (by omega)]
              have hprev : (x₀ :: cs')[t.1]'(by rw [List.length_cons, hlen']; omega) =
                  (x₀ :: cs)[t.1]'(by rw [List.length_cons, hlen]; omega) := by
                rw [getElem_cons_pred x₀ cs' (by omega), getElem_cons_pred x₀ cs (by omega)]
                simp only [cs', List.getElem_ofFn]
                by_cases hmi : t.1 - 1 = i
                · rw [ite_eq_left (by omega)]
                  simp only [hmi, hyx]; rfl
                · rw [ite_eq_right (by omega)]
              rw [hcur, hprev]
            omega
          exact absurd (hopt.cost_le cs' hlen') (not_le_of_gt hlt)
        · -- Here y ≠ x
          let R : Finset ℕ := (Finset.range (j + 1)).filter fun t ↦
            if ht : t < reqs.length then i < t ∧ x ∈ reqs[t] else False
          by_cases hR : R.Nonempty
          · -- Subcase C: x reappears at r = min(R) ∈ (i, j]
            set r := R.min' hR
            have hr_mem := Finset.mem_filter.mp (R.min'_mem hR)
            have hr_le_j : r ≤ j := by
              have := Finset.mem_range.mp hr_mem.1; omega
            have hr_lt : r < reqs.length := by omega
            have hr_mem2 : if ht : r < reqs.length then i < r ∧ x ∈ reqs[r] else False := hr_mem.2
            have hr_pair : i < r ∧ x ∈ reqs[r] := by
              simpa only [hr_lt, ↓reduceDIte] using hr_mem2
            have hir : i < r := hr_pair.1
            have hx_r : x ∈ reqs[r] := hr_pair.2
            have hnot_x : ∀ t (ht : t < reqs.length), i < t → t < r → x ∉ reqs[t] := by
              intro t ht h1 h2 hmem
              have htR : t ∈ R := by
                simp only [R, Finset.mem_filter, Finset.mem_range, ht, ↓reduceDIte]
                exact ⟨by omega, h1, hmem⟩
              have := R.min'_le t htR
              omega
            let cs' : List X := List.ofFn fun t : Fin reqs.length ↦
              if k₀ ≤ t.1 ∧ t.1 < r then y else cs[t.1]'(by omega)
            have hlen' : cs'.length = reqs.length := List.length_ofFn
            have hcost_le : centerScheduleCost x₀ reqs cs' ≤ centerScheduleCost x₀ reqs cs := by
              rw [centerScheduleCost_eq_sum x₀ reqs cs' hlen',
                centerScheduleCost_eq_sum x₀ reqs cs hlen]
              let f' : Fin reqs.length → ℕ := fun t ↦
                centerStepCost ((x₀ :: cs')[t.1]'(by rw [List.length_cons, hlen']; omega)) reqs[t.1]
                  (cs'[t.1]'(by omega))
              let f : Fin reqs.length → ℕ := fun t ↦
                centerStepCost ((x₀ :: cs)[t.1]'(by rw [List.length_cons, hlen]; omega)) reqs[t.1]
                  (cs[t.1]'(by omega))
              change ∑ t, f' t ≤ ∑ t, f t
              let P : Finset (Fin reqs.length) := Finset.univ.filter fun t ↦ t.1 ≤ i
              let rIdx : Fin reqs.length := ⟨r, hr_lt⟩
              have hr_notP : rIdx ∉ P := by simp [P, rIdx]; omega
              have hpref_lt : (∑ t ∈ P, f' t) < (∑ t ∈ P, f t) :=
                hcost_prefix_save cs' hlen'
                  (fun t ht ↦ by simp only [cs', List.getElem_ofFn]; rw [ite_eq_right (by omega)])
                  (fun t ht hkt ↦ by
                    simp only [cs', List.getElem_ofFn]
                    rw [ite_eq_left ⟨hkt, by omega⟩])
              have hstep_r : f' rIdx ≤ f rIdx + 1 := by
                have hcur_cs_r : cs[r]'(by omega) = x := hrun r (by omega) (by omega) hr_le_j
                have hcur_r : cs'[r]'(by omega) = x := by
                  simp only [cs', List.getElem_ofFn, ite_eq_right (by omega : ¬ (k₀ ≤ r ∧ r < r))]
                  exact hcur_cs_r
                have hprev_cs_r : (x₀ :: cs)[r]'(by rw [List.length_cons, hlen]; omega) = x := by
                  rw [getElem_cons_pred x₀ cs (by omega)]
                  exact hrun (r - 1) (by omega) (by omega) (by omega)
                have hf_r : f rIdx = 1 := by
                  simp only [f, rIdx, hprev_cs_r, hcur_cs_r]
                  exact centerStepCost_same_mem x hx_r
                have hf'_r : f' rIdx ≤ 2 := by
                  simp only [f', rIdx, hcur_r]
                  exact centerStepCost_le_two_of_mem _ hx_r
                omega
              have hother : ∑ t ∈ (insert rIdx P)ᶜ, f' t ≤ ∑ t ∈ (insert rIdx P)ᶜ, f t := by
                apply Finset.sum_le_sum
                intro t ht
                simp only [Finset.mem_compl, Finset.mem_insert, P, Finset.mem_filter,
                  Finset.mem_univ, true_and, not_or, not_le] at ht
                have htr : t.1 ≠ r := fun h ↦ ht.1 (Fin.ext h)
                have hti : i < t.1 := ht.2
                by_cases hlt : t.1 < r
                · have hprev_cs : (x₀ :: cs)[t.1]'(by rw [List.length_cons, hlen]; omega) = x := by
                    rw [getElem_cons_pred x₀ cs (by omega)]
                    exact hrun (t.1 - 1) (by omega) (by omega) (by omega)
                  have hcur_cs : cs[t.1]'(by omega) = x :=
                    hrun t.1 (by omega) (by omega) (by omega)
                  have hprev_cs' :
                      (x₀ :: cs')[t.1]'(by rw [List.length_cons, hlen']; omega) = y := by
                    rw [getElem_cons_pred x₀ cs' (by omega)]
                    simp only [cs', List.getElem_ofFn]
                    rw [ite_eq_left (by omega)]
                  have hcur_cs' : cs'[t.1]'(by omega) = y := by
                    simp only [cs', List.getElem_ofFn]
                    rw [ite_eq_left (by omega)]
                  have hnx := hnot_x t.1 t.2 hti hlt
                  simp only [f', f, hprev_cs', hcur_cs', hprev_cs, hcur_cs]
                  rw [centerStepCost_same_not_mem x hnx]
                  exact centerStepCost_same_le_two y reqs[t.1]
                · have hprev : (x₀ :: cs')[t.1]'(by rw [List.length_cons, hlen']; omega) =
                      (x₀ :: cs)[t.1]'(by rw [List.length_cons, hlen]; omega) := by
                    rw [getElem_cons_pred x₀ cs' (by omega), getElem_cons_pred x₀ cs (by omega)]
                    simp only [cs', List.getElem_ofFn]
                    rw [ite_eq_right (by omega)]
                  have hcur : cs'[t.1]'(by omega) = cs[t.1]'(by omega) := by
                    simp only [cs', List.getElem_ofFn]
                    rw [ite_eq_right (by omega)]
                  simp only [f', f, hprev, hcur]
                  exact le_rfl
              rw [← Finset.sum_add_sum_compl (insert rIdx P) f',
                ← Finset.sum_add_sum_compl (insert rIdx P) f,
                Finset.sum_insert hr_notP, Finset.sum_insert hr_notP]
              omega
            have hcost_eq : centerScheduleCost x₀ reqs cs' = centerScheduleCost x₀ reqs cs :=
              le_antisymm hcost_le (hopt.cost_le cs' hlen')
            obtain ⟨s, hsi, hsrun, hsmin⟩ := exists_run_start cs i hi_cs
            have hrun_full : ∀ (t : ℕ) (ht : t < cs.length), s ≤ t → t ≤ j → cs[t] = x := by
              intro t ht h1 h2
              by_cases hti : t ≤ i
              · exact hsrun t ht h1 hti
              · exact hrun t ht (by omega) h2
            have hcs_decomp :
                cs = cs.take s ++ List.replicate (j - s + 1) x ++ cs.drop (j + 1) :=
              list_decomp_run (le_trans hsi hij) hj hrun_full
            have hrun'_full : ∀ (t : ℕ) (ht : t < cs'.length), r ≤ t → t ≤ j → cs'[t] = x := by
              intro t ht h1 h2
              have hcur : cs'[t]'(by omega) = cs[t]'(by omega) := by
                simp only [cs', List.getElem_ofFn]
                rw [ite_eq_right (by omega)]
              rw [hcur]
              exact hrun t (by omega) (by omega) h2
            have hcs'_decomp :
                cs' = cs'.take r ++ List.replicate (j - r + 1) x ++ cs.drop (j + 1) := by
              have hdrop : cs'.drop (j + 1) = cs.drop (j + 1) := by
                apply List.ext_getElem
                · simp [hlen', hlen]
                · intro t ht1 ht2
                  simp only [List.getElem_drop, cs', List.getElem_ofFn]
                  rw [ite_eq_right (by omega)]
              rw [← hdrop]
              exact list_decomp_run hr_le_j (by omega) hrun'_full
            have hlex :
                List.Lex (· < ·) (phaseLengths cs').reverse (phaseLengths cs).reverse := by
              have hlhs : (phaseLengths cs').reverse =
                  (phaseLengths
                    (cs'.take r ++ List.replicate (j - r + 1) x ++ cs.drop (j + 1))).reverse :=
                congrArg (fun l ↦ (phaseLengths l).reverse) hcs'_decomp
              have hrhs : (phaseLengths cs).reverse =
                  (phaseLengths
                    (cs.take s ++ List.replicate (j - s + 1) x ++ cs.drop (j + 1))).reverse :=
                congrArg (fun l ↦ (phaseLengths l).reverse) hcs_decomp
              rw [hlhs, hrhs]
              apply phaseLengths_rev_lex_of_shorter_run
                (by omega : 0 < j - r + 1) (by omega : j - r + 1 < j - s + 1)
              · intro a ha
                by_cases hs0 : s = 0
                · simp [hs0] at ha
                · have hne_t : cs.take s ≠ [] :=
                    List.ne_nil_of_length_pos (by rw [List.length_take_of_le (by omega)]; omega)
                  rw [List.getLast?_eq_some_getLast hne_t, Option.some.injEq] at ha
                  have hlast : (cs.take s).getLast hne_t = cs[s - 1]'(by omega) := by
                    rw [List.getLast_eq_getElem]
                    have hlt_t : (cs.take s).length = s := List.length_take_of_le (by omega)
                    simp only [List.getElem_take, hlt_t]
                  rw [← ha, hlast]
                  exact hsmin (by omega)
              · intro a ha
                have hne_t : cs'.take r ≠ [] :=
                  List.ne_nil_of_length_pos (by rw [List.length_take_of_le (by omega)]; omega)
                rw [List.getLast?_eq_some_getLast hne_t, Option.some.injEq] at ha
                have hlast : (cs'.take r).getLast hne_t = y := by
                  rw [List.getLast_eq_getElem]
                  have hlt_t : (cs'.take r).length = r := List.length_take_of_le (by omega)
                  simp only [List.getElem_take, hlt_t, cs', List.getElem_ofFn]
                  rw [ite_eq_left (by omega)]
                rw [← ha, hlast]
                exact hyx
              · intro b hb
                by_cases hj1 : j + 1 < cs.length
                · have hne_d : cs.drop (j + 1) ≠ [] := by simp; omega
                  rw [List.head?_eq_some_head hne_d, Option.some.injEq] at hb
                  rw [← hb, List.head_eq_getElem_zero, List.getElem_drop]
                  simpa only [Nat.add_zero] using hjmax hj1
                · have : cs.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
                  simp [this] at hb
            exact hopt.lex_le cs' hlen' hcost_eq hlex
          · -- Subcase B: x does not appear in (i, j]
            have hnot_x : ∀ t (ht : t < reqs.length), i < t → t ≤ j → x ∉ reqs[t] := by
              intro t ht h1 h2 hmem
              refine hR ⟨t, ?_⟩
              simp only [R, Finset.mem_filter, Finset.mem_range, ht, ↓reduceDIte]
              exact ⟨by omega, h1, hmem⟩
            let cs' : List X := List.ofFn fun t : Fin reqs.length ↦
              if k₀ ≤ t.1 ∧ t.1 ≤ j then y else cs[t.1]'(by omega)
            have hlen' : cs'.length = reqs.length := List.length_ofFn
            have hlt : centerScheduleCost x₀ reqs cs' < centerScheduleCost x₀ reqs cs := by
              rw [centerScheduleCost_eq_sum x₀ reqs cs' hlen',
                centerScheduleCost_eq_sum x₀ reqs cs hlen]
              let P : Finset (Fin reqs.length) := Finset.univ.filter fun t ↦ t.1 ≤ i
              rw [← Finset.sum_add_sum_compl P, ← Finset.sum_add_sum_compl P]
              have h1 :
                  (∑ t ∈ P,
                    centerStepCost ((x₀ :: cs')[t.1]'(by rw [List.length_cons, hlen']; omega))
                      reqs[t.1] (cs'[t.1]'(by omega))) <
                  (∑ t ∈ P,
                    centerStepCost ((x₀ :: cs)[t.1]'(by rw [List.length_cons, hlen]; omega))
                      reqs[t.1] (cs[t.1]'(by omega))) :=
                hcost_prefix_save cs' hlen'
                  (fun t ht ↦ by simp only [cs', List.getElem_ofFn]; rw [ite_eq_right (by omega)])
                  (fun t ht hkt ↦ by
                    simp only [cs', List.getElem_ofFn]
                    rw [ite_eq_left ⟨hkt, by omega⟩])
              have h2_le :
                  (∑ t ∈ Pᶜ,
                    centerStepCost ((x₀ :: cs')[t.1]'(by rw [List.length_cons, hlen']; omega))
                      reqs[t.1] (cs'[t.1]'(by omega))) ≤
                  (∑ t ∈ Pᶜ,
                    centerStepCost ((x₀ :: cs)[t.1]'(by rw [List.length_cons, hlen]; omega))
                      reqs[t.1] (cs[t.1]'(by omega))) := by
                apply Finset.sum_le_sum
                intro t ht
                have hti : i < t.1 := by
                  simp only [P, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
                    true_and, not_le] at ht
                  exact ht
                by_cases htj : t.1 ≤ j
                · have hprev_cs : (x₀ :: cs)[t.1]'(by rw [List.length_cons, hlen]; omega) = x := by
                    rw [getElem_cons_pred x₀ cs (by omega)]
                    exact hrun (t.1 - 1) (by omega) (by omega) (by omega)
                  have hcur_cs : cs[t.1]'(by omega) = x := hrun t.1 (by omega) (by omega) htj
                  have hprev_cs' :
                      (x₀ :: cs')[t.1]'(by rw [List.length_cons, hlen']; omega) = y := by
                    rw [getElem_cons_pred x₀ cs' (by omega)]
                    simp only [cs', List.getElem_ofFn]
                    rw [ite_eq_left (by omega)]
                  have hcur_cs' : cs'[t.1]'(by omega) = y := by
                    simp only [cs', List.getElem_ofFn]
                    rw [ite_eq_left (by omega)]
                  have hnx := hnot_x t.1 t.2 hti htj
                  rw [hprev_cs', hcur_cs', hprev_cs, hcur_cs, centerStepCost_same_not_mem x hnx]
                  exact centerStepCost_same_le_two y reqs[t.1]
                · by_cases htj1 : t.1 = j + 1
                  · have hcur : cs'[t.1]'(by omega) = cs[t.1]'(by omega) := by
                      simp only [cs', List.getElem_ofFn]
                      rw [ite_eq_right (by omega)]
                    have hprev_cs :
                        (x₀ :: cs)[t.1]'(by rw [List.length_cons, hlen]; omega) = x := by
                      rw [getElem_cons_pred x₀ cs (by omega)]
                      have : t.1 - 1 = j := by omega
                      simp only [this]
                      exact hrun j (by omega) hij le_rfl
                    have hne_next : x ≠ cs[t.1]'(by omega) := by
                      have hne_j := hjmax (by omega : j + 1 < cs.length)
                      simp only [htj1]
                      exact hne_j.symm
                    rw [hcur, hprev_cs]
                    exact centerStepCost_le_of_ne _ _ hne_next
                  · have hprev : (x₀ :: cs')[t.1]'(by rw [List.length_cons, hlen']; omega) =
                        (x₀ :: cs)[t.1]'(by rw [List.length_cons, hlen]; omega) := by
                      rw [getElem_cons_pred x₀ cs' (by omega), getElem_cons_pred x₀ cs (by omega)]
                      simp only [cs', List.getElem_ofFn]
                      rw [ite_eq_right (by omega)]
                    have hcur : cs'[t.1]'(by omega) = cs[t.1]'(by omega) := by
                      simp only [cs', List.getElem_ofFn]
                      rw [ite_eq_right (by omega)]
                    rw [hprev, hcur]
              omega
            exact absurd (hopt.cost_le cs' hlen') (not_le_of_gt hlt)
    · -- Direction 1: if OPT* pays 1 on reqs[i], then ALG applies intersection
      intro hc1
      rw [centerStepCost_eq_one_iff] at hc1
      rcases hc1 with ⟨hsame, hx_req⟩
      set x := cs[i]'hi_cs
      let S : Finset ℕ := (Finset.range (i + 1)).filter fun s ↦
        ∀ t (ht : t ≤ i), s ≤ t → (x₀ :: cs)[t]'(by simp [hlen]; omega) = x
      have hiS : i ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, fun t h1 h2 ↦ ?_⟩
        have : t = i := by omega
        subst this; exact hsame
      set s := S.min' ⟨i, hiS⟩
      have hs_le : s ≤ i := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp (S.min'_mem ⟨i, hiS⟩)).1
        omega
      have hs_eq : ∀ t (ht : t ≤ i), s ≤ t → (x₀ :: cs)[t]'(by simp [hlen]; omega) = x :=
        (Finset.mem_filter.mp (S.min'_mem ⟨i, hiS⟩)).2
      have hx_s : x ∈ candBefore x₀ reqs s := by
        by_cases hs0 : s = 0
        · have hx0 : x₀ = x := hs_eq 0 (Nat.zero_le i) (by omega)
          rw [hs0, candBefore_zero, Finset.mem_singleton, hx0]
        · have hspos : 0 < s := Nat.pos_of_ne_zero hs0
          have hne_prev : (x₀ :: cs)[s - 1]'(by simp [hlen]; omega) ≠ x := by
            intro heq
            have hs1_mem : s - 1 ∈ S := by
              simp only [S, Finset.mem_filter, Finset.mem_range]
              refine ⟨by omega, fun t h1 h2 ↦ ?_⟩
              by_cases hts : s ≤ t
              · exact hs_eq t h1 hts
              · have : t = s - 1 := by omega
                subst this; exact heq
            have := S.min'_le (s - 1) hs1_mem
            omega
          have hcs_s1 : cs[s - 1]'(by omega) = x := by
            have := hs_eq s hs_le le_rfl
            rw [getElem_cons_pred x₀ cs hspos] at this
            exact this
          have hx_in : x ∈ reqs[s - 1]'(by omega) := by
            have hne' : (x₀ :: cs)[s - 1]'(by simp [hlen]; omega) ≠ cs[s - 1]'(by omega) := by
              rwa [hcs_s1]
            have hm := optStar_center_mem_of_ne_prev hopt (by omega : s - 1 < reqs.length) hne'
            rwa [hcs_s1] at hm
          have hcost_s1 : centerStepCost ((x₀ :: cs)[s - 1]'(by simp [hlen]; omega))
              (reqs[s - 1]'(by omega)) (cs[s - 1]'(by omega)) = 2 := by
            have hne' : (x₀ :: cs)[s - 1]'(by simp [hlen]; omega) ≠ cs[s - 1]'(by omega) := by
              rwa [hcs_s1]
            rw [hcs_s1] at hne' ⊢
            exact centerStepCost_ne_mem hne' hx_in
          have hnotinter : ¬ isIntersection (candBefore x₀ reqs (s - 1))
              (reqs[s - 1]'(by omega)) := by
            intro hi_s
            have := (ih (s - 1) (by omega) (by omega)).mp hi_s
            omega
          have hstep_s : candBefore x₀ reqs s =
              candStep (candBefore x₀ reqs (s - 1)) (reqs[s - 1]'(by omega)) := by
            simpa only [show s - 1 + 1 = s by omega] using
              candBefore_succ x₀ reqs (by omega : s - 1 < reqs.length)
          rw [hstep_s, candStep_of_not_isIntersection hnotinter, Finset.mem_union,
            Request.mem_toFinset]
          exact Or.inr hx_in
      have hx_stay : ∀ d, s + d ≤ i → x ∈ candBefore x₀ reqs (s + d) := by
        intro d
        induction d with
        | zero => intro _; simpa using hx_s
        | succ d ihd =>
          intro hle
          have hx_prev := ihd (by omega)
          rw [show s + (d + 1) = (s + d) + 1 by omega, candBefore_succ x₀ reqs (by omega)]
          by_cases hint : isIntersection (candBefore x₀ reqs (s + d)) (reqs[s + d]'(by omega))
          · rw [candStep_of_isIntersection hint, Finset.mem_inter, Request.mem_toFinset]
            refine ⟨hx_prev, ?_⟩
            have hc1_t := (ih (s + d) (by omega) (by omega)).mp hint
            rw [centerStepCost_eq_one_iff] at hc1_t
            have hcs_t : cs[s + d]'(by omega) = x := by
              have := hs_eq (s + d + 1) (by omega) (by omega)
              rw [getElem_cons_pred x₀ cs (by omega)] at this
              simpa using this
            have hmem_t := hc1_t.2
            rwa [hcs_t] at hmem_t
          · rw [candStep_of_not_isIntersection hint, Finset.mem_union]
            exact Or.inl hx_prev
      have hx_i : x ∈ candBefore x₀ reqs i := by
        have := hx_stay (i - s) (by omega)
        rwa [Nat.add_sub_cancel' hs_le] at this
      rw [isIntersection_iff_exists_mem]
      exact ⟨x, hx_i, hx_req⟩

/-- Lemma 2 (`lem:tracking`, Appendix A `apx:tracking`): PivotTracking applies intersection
behavior on `reqs[i]` iff `OPT*` pays `1` for `reqs[i]`, and applies union behavior iff `OPT*`
pays `2` for `reqs[i]`. -/
theorem tracking_lemma {x₀ : X} {reqs : List (Request X)} {cs : List X}
    (hopt : IsOptStar x₀ reqs cs) {i : ℕ} (hi : i < reqs.length) :
    (isIntersection (candBefore x₀ reqs i) reqs[i] ↔
      centerStepCost ((x₀ :: cs)[i]'(by simp [hopt.length_eq]; omega)) reqs[i]
        (cs[i]'(by rw [hopt.length_eq]; exact hi)) = 1) ∧
    (¬ isIntersection (candBefore x₀ reqs i) reqs[i] ↔
      centerStepCost ((x₀ :: cs)[i]'(by simp [hopt.length_eq]; omega)) reqs[i]
        (cs[i]'(by rw [hopt.length_eq]; exact hi)) = 2) := by
  have h1 := tracking_aux hopt i hi
  refine ⟨h1, ?_⟩
  rcases optStar_stepCost_eq_one_or_two hopt hi with hc1 | hc2
  · simp [h1, hc1]
  · simp [h1, hc2]

end TrackingLemma

end Papers.arxiv_2605_17051
