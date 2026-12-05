module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, "Very sharp distance and
   range transitions for random walk bridges on Ramanujan graphs", arXiv:2609.35213,
   https://arxiv.org/abs/2609.35213. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.35213/README.md.
-/

public import Papers.arxiv_2609_35213.TreeBridgeDyck

import PaperLib.Probability.RandomWalk.ReflectionPrinciple.Ballot
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Dyck Excursion Ballot Counting and Hölder Comparison for Tree Bridges

This file formalizes the exact ballot enumeration of `DyckWord`s of semilength $n$ with $k$
excursions, the exponential upper bound $2k \cdot 2^{-k}$ on the excursion-count probability, the
uniform $L^{3/2}$ moment bound on $(D / (D - 1))^K$ for $D \ge 3$, and the resulting
$L^{3/2}$--$L^3$ Hölder comparison (`\label{eq:dyckholder}`) between the tree-bridge law and the
uniform Dyck law.

## Main declarations

* `Papers.«arxiv-2609.35213».mul_card_dyckWord_excursionCount`: exact ballot formula
  $(2n - k) \cdot \#\{p : \mathrm{semilength}(p) = n \wedge K(p) = k\} = k \binom{2n - k}{n}$.
* `Papers.«arxiv-2609.35213».dyckProb_excursionCount_le`: uniform Dyck excursion-count upper bound
  $\mathsf{D}_n(K = k) \le 2k \cdot 2^{-k}$.
* `Papers.«arxiv-2609.35213».dyckExpected_rpow_excursionCount_le`: uniform $3/2$-moment bound
  $\mathsf{E}_{\mathsf{D}_n}[v^{3K/2}] \le 480$ for $D \ge 3$.
* `Papers.«arxiv-2609.35213».treeBridgeProb_le_dyckProb_holder`: Hölder comparison
  $\mathsf{T}_n(E) \le 64 \, \mathsf{D}_n(E)^{1/3}$ (`\label{eq:dyckholder}`).

## Source correspondence

Corresponds to `R-bridges.tex` (`arXiv:2609.35213`), Section 4,
`\label{eq:dyckholder}` (`treeBridgeProb_le_dyckProb_holder`), proved under standard Lean axioms.

-/

@[expose] public section

open SimpleGraph

namespace Papers.arxiv_2609_35213

section ExcursionHolder

open TauCeti.Probability

private lemma catalan_pos'' (n : ℕ) : 0 < catalan n := by
  have h := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have hpos : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
  nlinarith

private def dyckExcursionFlatten (p : DyckWord) : List DyckStep :=
  if _ : p = 0 then []
  else p.insidePart.toList ++ [DyckStep.D] ++ dyckExcursionFlatten p.outsidePart
termination_by p.semilength
decreasing_by exact DyckWord.semilength_outsidePart_lt ‹_›

private lemma dyckExcursionFlatten_zero : dyckExcursionFlatten 0 = [] := by
  rw [dyckExcursionFlatten, dite_eq_left_iff.mpr fun h ↦ absurd rfl h]

private lemma dyckExcursionFlatten_counts (p : DyckWord) :
    (dyckExcursionFlatten p).count DyckStep.D = p.semilength ∧
      (dyckExcursionFlatten p).count DyckStep.U = p.semilength - dyckExcursionCount p := by
  by_cases hp : p = 0
  · subst hp; simp [dyckExcursionFlatten_zero]
  · rw [dyckExcursionFlatten, dite_eq_right_iff.mpr fun h ↦ absurd h hp,
      dyckExcursionCount_of_ne_zero hp]
    have ih := dyckExcursionFlatten_counts p.outsidePart
    have h1 := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp
    have h2 := dyckExcursionCount_le_semilength p.outsidePart
    have hinD : p.insidePart.toList.count DyckStep.D = p.insidePart.semilength :=
      p.insidePart.semilength_eq_count_D.symm
    have hinU : p.insidePart.toList.count DyckStep.U = p.insidePart.semilength := rfl
    simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true,
      beq_iff_eq, reduceCtorEq, ite_true, ite_false]
    rw [hinD, hinU, ih.1, ih.2]; omega
termination_by p.semilength
decreasing_by exact DyckWord.semilength_outsidePart_lt hp

private lemma list_length_eq_count_U_add_D (l : List DyckStep) :
    l.length = l.count DyckStep.U + l.count DyckStep.D := by
  induction l with
  | nil => rfl
  | cons s l ih => cases s <;> simp [ih] <;> omega

private lemma dyckExcursionFlatten_length (p : DyckWord) :
    (dyckExcursionFlatten p).length = 2 * p.semilength - dyckExcursionCount p := by
  have hc := dyckExcursionFlatten_counts p
  have hle := dyckExcursionCount_le_semilength p
  rw [list_length_eq_count_U_add_D, hc.1, hc.2]; omega

private lemma dyckExcursionFlatten_strict_prefix (p : DyckWord) (hp : p ≠ 0) :
    ∀ j < (dyckExcursionFlatten p).length,
      ((dyckExcursionFlatten p).take j).count DyckStep.D <
        ((dyckExcursionFlatten p).take j).count DyckStep.U + dyckExcursionCount p := by
  intro j hj
  rw [dyckExcursionFlatten, dite_eq_right_iff.mpr fun h ↦ absurd h hp] at hj ⊢
  rw [dyckExcursionCount_of_ne_zero hp]
  set x := p.insidePart; set y := p.outsidePart
  have hx_len : (x.toList ++ [DyckStep.D]).length = x.toList.length + 1 := by simp
  by_cases hj1 : j ≤ x.toList.length
  · rw [List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length hj1]
    have hpre := x.count_D_le_count_U j; omega
  · have hy_ne : y ≠ 0 := fun hy0 ↦ by
      rw [hy0, dyckExcursionFlatten_zero, List.append_nil, List.length_append,
        List.length_singleton] at hj; omega
    by_cases hj2 : j = x.toList.length + 1
    · have hy_pos := dyckExcursionCount_pos hy_ne
      rw [hj2, List.take_append_of_le_length (by rw [hx_len]),
        List.take_of_length_le (by rw [hx_len]), List.count_append, List.count_append]
      simp [x.count_U_eq_count_D]; omega
    · rw [List.take_append]
      have ih := dyckExcursionFlatten_strict_prefix y hy_ne
        (j - (x.toList ++ [DyckStep.D]).length) (by
          rw [List.length_append, List.length_append, List.length_singleton] at hj
          rw [hx_len]; omega)
      rw [List.take_of_length_le (by rw [hx_len]; omega), List.count_append, List.count_append,
        List.count_append, List.count_append]
      simp only [List.count_cons, List.count_nil, beq_self_eq_true, beq_iff_eq, reduceCtorEq,
        ite_true, ite_false]
      rw [x.count_U_eq_count_D]; omega
termination_by p.semilength
decreasing_by exact DyckWord.semilength_outsidePart_lt hp

private lemma dyckWord_inside_not_lt (x₁ x₂ : DyckWord) (r₁ r₂ : List DyckStep)
    (heq : x₁.toList ++ [DyckStep.D] ++ r₁ = x₂.toList ++ [DyckStep.D] ++ r₂) :
    ¬ x₁.toList.length < x₂.toList.length := by
  intro hlt
  have htake := congrArg (fun l : List DyckStep ↦ l.take (x₁.toList.length + 1)) heq
  have hlhs_len : (x₁.toList ++ [DyckStep.D]).length = x₁.toList.length + 1 := by simp
  have hrhs_len : x₁.toList.length + 1 ≤ x₂.toList.length := Nat.succ_le_of_lt hlt
  rw [List.take_append_of_le_length hlhs_len.ge, List.take_of_length_le hlhs_len.le,
    List.append_assoc, List.take_append_of_le_length hrhs_len] at htake
  have hD := congrArg (List.count DyckStep.D) htake
  have hU := congrArg (List.count DyckStep.U) htake
  simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true,
    beq_iff_eq, reduceCtorEq, ite_true, ite_false] at hD hU
  have hb1 := x₁.count_U_eq_count_D
  have hb2 := x₂.count_D_le_count_U (x₁.toList.length + 1)
  omega

private lemma dyckExcursionFlatten_injective_aux (m : ℕ) :
    ∀ p₁ p₂ : DyckWord, p₁.semilength = m →
      dyckExcursionFlatten p₁ = dyckExcursionFlatten p₂ → p₁ = p₂ := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p₁ p₂ hp₁m hflat
    by_cases h1 : p₁ = 0
    · subst h1; rw [dyckExcursionFlatten_zero] at hflat
      by_contra h2
      have hne : p₂ ≠ 0 := fun h ↦ h2 h.symm
      have hl := congrArg List.length hflat
      have hlen := dyckExcursionFlatten_length p₂
      have hle := dyckExcursionCount_le_semilength p₂
      have hpos := dyckExcursionCount_pos hne
      simp only [List.length_nil] at hl; omega
    · have h2 : p₂ ≠ 0 := fun hp2 ↦ by
        rw [hp2, dyckExcursionFlatten_zero] at hflat
        have hl := congrArg List.length hflat
        have hlen := dyckExcursionFlatten_length p₁
        have hle := dyckExcursionCount_le_semilength p₁
        have hpos := dyckExcursionCount_pos h1
        simp only [List.length_nil] at hl; omega
      have hflat1 : dyckExcursionFlatten p₁ =
          p₁.insidePart.toList ++ [DyckStep.D] ++ dyckExcursionFlatten p₁.outsidePart := by
        rw [dyckExcursionFlatten, dite_eq_right_iff.mpr fun h ↦ absurd h h1]
      have hflat2 : dyckExcursionFlatten p₂ =
          p₂.insidePart.toList ++ [DyckStep.D] ++ dyckExcursionFlatten p₂.outsidePart := by
        rw [dyckExcursionFlatten, dite_eq_right_iff.mpr fun h ↦ absurd h h2]
      rw [hflat1, hflat2] at hflat
      set x₁ := p₁.insidePart; set y₁ := p₁.outsidePart
      set x₂ := p₂.insidePart; set y₂ := p₂.outsidePart
      have hlen_eq : x₁.toList.length = x₂.toList.length := by
        have h12 := dyckWord_inside_not_lt x₁ x₂ _ _ hflat
        have h21 := dyckWord_inside_not_lt x₂ x₁ _ _ hflat.symm
        omega
      have hsplit1 : x₁.toList = x₂.toList ∧
          [DyckStep.D] ++ dyckExcursionFlatten y₁ = [DyckStep.D] ++ dyckExcursionFlatten y₂ := by
        rw [List.append_assoc, List.append_assoc] at hflat; exact List.append_inj hflat hlen_eq
      have hx : x₁ = x₂ := DyckWord.ext hsplit1.1
      have hy : y₁ = y₂ := ih y₁.semilength (hp₁m ▸ DyckWord.semilength_outsidePart_lt h1)
        y₁ y₂ rfl (by simpa using hsplit1.2)
      calc
        p₁ = x₁.nest + y₁ := (DyckWord.nest_insidePart_add_outsidePart h1).symm
        _ = x₂.nest + y₂ := by rw [hx, hy]
        _ = p₂ := DyckWord.nest_insidePart_add_outsidePart h2

private lemma binaryWalkPos_eq_take_count_diff {m : ℕ} (w : List DyckStep) (hw : w.length = m)
    (ε : Fin m → Bool)
    (hε : ∀ i : Fin m, ε i = decide (w.reverse[i.1]'(by simp [hw]) == DyckStep.D))
    {t : ℕ} (ht : t ≤ m) :
    binaryWalkPos 0 ε t =
      ((w.reverse.take t).count DyckStep.D : ℤ) - ((w.reverse.take t).count DyckStep.U : ℤ) := by
  induction t with
  | zero => simp [binaryWalkPos_zero]
  | succ t ih =>
    have ih' := ih (Nat.le_of_lt ht)
    rw [binaryWalkPos_succ_of_lt (0 : ℤ) ε ht, ih']
    have hlt : t < w.reverse.length := by simpa [hw] using ht
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
      List.count_append, List.count_append, hε ⟨t, ht⟩]
    cases w.reverse[t]'hlt <;> simp [binaryStep_true, binaryStep_false] <;> ring

private lemma card_filter_eq_list_count {m : ℕ} (l : List DyckStep) (hl : l.length = m)
    (s : DyckStep) :
    (Finset.univ.filter fun j : Fin m ↦ decide (l[j.1]'(hl ▸ j.2) == s) = true).card =
      l.count s := by
  subst hl
  induction l with
  | nil => simp
  | cons a rest ih =>
    dsimp only [List.length_cons]
    rw [Fin.card_filter_univ_succ', List.count_cons]
    simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, ih]
    by_cases has : a == s <;> simp [has, add_comm]

private lemma card_dyckWord_excursionCount_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (Finset.univ.filter fun p : {p : DyckWord // p.semilength = n} ↦
      dyckExcursionCount p.1 = k).card ≤ (strictBallotWords n (n - k)).card := by
  let m := n + (n - k)
  let fwd : {p : DyckWord // p.semilength = n} → (Fin m → Bool) := fun p i ↦
    let w := dyckExcursionFlatten p.1
    if h : i.1 < w.reverse.length then decide (w.reverse[i.1]'h == DyckStep.D) else false
  refine Finset.card_le_card_of_injOn fwd ?_ ?_
  · intro p hp
    have hexc : dyckExcursionCount p.1 = k := (Finset.mem_filter.mp hp).2
    have hp_ne : p.1 ≠ 0 := fun h0 ↦ by rw [h0, dyckExcursionCount_zero] at hexc; omega
    set w := dyckExcursionFlatten p.1
    have hlen : w.length = m := by rw [dyckExcursionFlatten_length, p.2, hexc]; omega
    have hε : ∀ i : Fin m, fwd p i = decide (w.reverse[i.1]'(by simp [hlen]) == DyckStep.D) := by
      intro i
      have hi : i.1 < (dyckExcursionFlatten p.1).reverse.length := by
        rw [List.length_reverse]; exact i.2.trans_eq hlen.symm
      dsimp only [fwd]
      simp only [hi, ↓reduceDIte]; rfl
    have hcnt := dyckExcursionFlatten_counts p.1
    have hD : w.count DyckStep.D = n := by rw [← p.2]; exact hcnt.1
    have hU : w.count DyckStep.U = n - k := by rw [← p.2, ← hexc]; exact hcnt.2
    have hcard_true : (Finset.univ.filter fun j : Fin m ↦ fwd p j = true).card = n := by
      have hcongr : (Finset.univ.filter fun j : Fin m ↦ fwd p j = true) =
          (Finset.univ.filter fun j : Fin m ↦
            decide (w.reverse[j.1]'(by simp [hlen]) == DyckStep.D) = true) := by
        ext j; simp [hε j]
      rw [hcongr, card_filter_eq_list_count w.reverse (by simp [hlen]), List.count_reverse, hD]
    rw [Finset.mem_coe, mem_strictBallotWords]
    refine ⟨hcard_true, fun t ht1 htm ↦ ?_⟩
    rw [binaryWalkPos_eq_take_count_diff w hlen (fwd p) hε htm]
    have htake : w.reverse.take t = (w.drop (m - t)).reverse := by
      rw [← hlen, List.take_reverse, hlen]
    rw [htake, List.count_reverse, List.count_reverse]
    have hdropD : (w.take (m - t)).count DyckStep.D + (w.drop (m - t)).count DyckStep.D = n := by
      rw [← List.count_append, List.take_append_drop, hD]
    have hdropU :
        (w.take (m - t)).count DyckStep.U + (w.drop (m - t)).count DyckStep.U = n - k := by
      rw [← List.count_append, List.take_append_drop, hU]
    have hpre := dyckExcursionFlatten_strict_prefix p.1 hp_ne (m - t) (by rw [hlen]; omega)
    change (w.take (m - t)).count DyckStep.D <
      (w.take (m - t)).count DyckStep.U + dyckExcursionCount p.1 at hpre
    rw [hexc] at hpre; omega
  · intro p₁ hp₁ p₂ hp₂ heq
    have hexc₁ : dyckExcursionCount p₁.1 = k := (Finset.mem_filter.mp hp₁).2
    have hexc₂ : dyckExcursionCount p₂.1 = k := (Finset.mem_filter.mp hp₂).2
    have hlen₁ : (dyckExcursionFlatten p₁.1).length = m := by
      rw [dyckExcursionFlatten_length, p₁.2, hexc₁]; omega
    have hlen₂ : (dyckExcursionFlatten p₂.1).length = m := by
      rw [dyckExcursionFlatten_length, p₂.2, hexc₂]; omega
    have hrev : (dyckExcursionFlatten p₁.1).reverse = (dyckExcursionFlatten p₂.1).reverse := by
      apply List.ext_getElem (by simp [hlen₁, hlen₂])
      intro i hi1 hi2
      have hfi := congrArg (fun f ↦ f ⟨i, by simpa [hlen₁] using hi1⟩) heq
      dsimp only [fwd] at hfi
      simp only [hi1, hi2, ↓reduceDIte] at hfi
      cases h1 : (dyckExcursionFlatten p₁.1).reverse[i]'hi1 <;>
        cases h2 : (dyckExcursionFlatten p₂.1).reverse[i]'hi2 <;> simp_all
    exact Subtype.ext (dyckExcursionFlatten_injective_aux p₁.1.semilength p₁.1 p₂.1 rfl
      (List.reverse_injective hrev))

private lemma sum_range_choose (M r : ℕ) :
    ∑ i ∈ Finset.range M, i.choose r = M.choose (r + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ', add_comm]

private lemma sum_card_strictBallotWords_eq_catalan {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (strictBallotWords n (n - k)).card = catalan n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hb := mul_card_strictBallotWords (u := 1) (d := 0) (by omega)
    simpa [catalan_one] using hb
  · have hterm : ∀ k ∈ Finset.Icc 1 n, ((strictBallotWords n (n - k)).card : ℤ) =
        (((2 * n - k - 1).choose (n - 1) : ℤ) - ((2 * n - k - 1).choose n : ℤ)) := by
      intro k hk; rw [Finset.mem_Icc] at hk
      have hsub := card_strictBallotWords_eq_sub (u := n) (d := n - k) (by omega)
      have hle : (2 * n - k - 1).choose n ≤ (2 * n - k - 1).choose (n - 1) := by
        have ha := Nat.choose_succ_right_eq (2 * n - k - 1) (n - 1)
        rw [show n - 1 + 1 = n by omega] at ha
        have hbd : 2 * n - k - 1 - (n - 1) ≤ n := by omega
        nlinarith
      rw [hsub, show n + (n - k) - 1 = 2 * n - k - 1 by omega, Nat.cast_sub hle]
    have hsum_int :
        ∑ k ∈ Finset.Icc 1 n, ((strictBallotWords n (n - k)).card : ℤ) = (catalan n : ℤ) := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      have hbij : ∀ r : ℕ, (∀ m < n - 1, m.choose r = 0) →
          ∑ k ∈ Finset.Icc 1 n, ((2 * n - k - 1).choose r : ℤ) =
            ∑ m ∈ Finset.range (2 * n - 1), (m.choose r : ℤ) := by
        intro r hr0
        have hIcc : ∑ k ∈ Finset.Icc 1 n, ((2 * n - k - 1).choose r : ℤ) =
            ∑ m ∈ Finset.Icc (n - 1) (2 * n - 2), (m.choose r : ℤ) :=
          Finset.sum_bij (fun k _ ↦ 2 * n - k - 1)
            (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
            (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
            (fun m hm ↦ ⟨2 * n - 1 - m, by rw [Finset.mem_Icc] at hm ⊢; omega, by
              rw [Finset.mem_Icc] at hm; omega⟩)
            (fun _ _ ↦ rfl)
        rw [hIcc]
        refine Finset.sum_subset (fun m hm ↦ by
            rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega)
          fun m hm hnot ↦ ?_
        rw [Finset.mem_range] at hm; rw [Finset.mem_Icc] at hnot
        simp [hr0 m (by omega)]
      rw [hbij (n - 1) (fun m hm ↦ Nat.choose_eq_zero_of_lt hm),
        hbij n (fun m hm ↦ Nat.choose_eq_zero_of_lt (by omega))]
      rw [← Nat.cast_sum, ← Nat.cast_sum, sum_range_choose, sum_range_choose,
        show n - 1 + 1 = n by omega]
      have hnext : (2 * n - 1).choose (n + 1) * (n + 1) = (n - 1) * (2 * n - 1).choose n := by
        have ha := Nat.choose_succ_right_eq (2 * n - 1) n
        rw [show 2 * n - 1 - n = n - 1 by omega] at ha; linarith
      have h2n : (2 * n).choose n = 2 * (2 * n - 1).choose n := by
        have hp := Nat.choose_succ_succ (2 * n - 1) (n - 1)
        rw [show Nat.succ (2 * n - 1) = 2 * n by omega, show Nat.succ (n - 1) = n by omega] at hp
        have hsym : (2 * n - 1).choose (n - 1) = (2 * n - 1).choose n := by
          rw [← Nat.choose_symm (by omega : n - 1 ≤ 2 * n - 1)]; congr 1; omega
        omega
      have hcat : (n + 1) * catalan n = (2 * n).choose n := by
        simpa [Nat.centralBinom_eq_two_mul_choose] using succ_mul_catalan_eq_centralBinom n
      have hresZ : ((n + 1 : ℤ) * (((2 * n - 1).choose n : ℤ) -
          ((2 * n - 1).choose (n + 1) : ℤ))) = (n + 1 : ℤ) * (catalan n : ℤ) := by
        have hnextZ : ((2 * n - 1).choose (n + 1) : ℤ) * (n + 1) =
            ((n : ℤ) - 1) * ((2 * n - 1).choose n : ℤ) := by
          have := congrArg (Nat.cast (R := ℤ)) hnext
          push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at this
          exact this
        have h2nZ : ((2 * n).choose n : ℤ) = 2 * ((2 * n - 1).choose n : ℤ) := by
          exact_mod_cast h2n
        have hcatZ : ((n + 1 : ℤ) * (catalan n : ℤ)) = ((2 * n).choose n : ℤ) := by
          exact_mod_cast hcat
        linarith
      exact mul_left_cancel₀ (by positivity : ((n : ℤ) + 1) ≠ 0) hresZ
    exact_mod_cast hsum_int

/-- Exact ballot formula for the number of `DyckWord`s of semilength `n` with `k` excursions:
`(2 * n - k) * #{p : DyckWord | p.semilength = n ∧ dyckExcursionCount p = k}`
`= k * (2 * n - k).choose n` for `1 ≤ k ≤ n`. -/
theorem mul_card_dyckWord_excursionCount {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (2 * n - k) * (Finset.univ.filter fun p : {p : DyckWord // p.semilength = n} ↦
      dyckExcursionCount p.1 = k).card = k * (2 * n - k).choose n := by
  have hn : 1 ≤ n := hk1.trans hkn
  have hsum_dyck : ∑ j ∈ Finset.Icc 1 n, (Finset.univ.filter fun p :
      {p : DyckWord // p.semilength = n} ↦ dyckExcursionCount p.1 = j).card = catalan n := by
    have hpart := Finset.card_biUnion (s := Finset.Icc 1 n)
      (t := fun j ↦ Finset.univ.filter fun p : {p : DyckWord // p.semilength = n} ↦
        dyckExcursionCount p.1 = j)
      (fun a _ b _ hab ↦ by
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        exact hab ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2))
    have hunion : (Finset.Icc 1 n).biUnion (fun j ↦ Finset.univ.filter fun p :
        {p : DyckWord // p.semilength = n} ↦ dyckExcursionCount p.1 = j) = Finset.univ := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      have hp2 := p.2
      have hle := dyckExcursionCount_le_semilength p.1
      exact ⟨dyckExcursionCount p.1,
        ⟨one_le_dyckExcursionCount (by omega), by omega⟩, rfl⟩
    rw [hunion, Finset.card_univ, DyckWord.card_dyckWord_semilength_eq_catalan] at hpart
    exact hpart.symm
  have hcard : (Finset.univ.filter fun p : {p : DyckWord // p.semilength = n} ↦
      dyckExcursionCount p.1 = k).card = (strictBallotWords n (n - k)).card :=
    (Finset.sum_eq_sum_iff_of_le fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; exact card_dyckWord_excursionCount_le hj.1 hj.2).mp
      (hsum_dyck.trans (sum_card_strictBallotWords_eq_catalan hn).symm) k
      (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)
  rw [hcard]
  have hballot := mul_card_strictBallotWords (u := n) (d := n - k) (by omega)
  have h1 : n + (n - k) = 2 * n - k := by omega
  have h2 : n - (n - k) = k := by omega
  calc
    (2 * n - k) * (strictBallotWords n (n - k)).card =
        (n + (n - k)) * (strictBallotWords n (n - k)).card := congrArg (· * _) h1.symm
    _ = (n - (n - k)) * (n + (n - k)).choose n := hballot
    _ = k * (2 * n - k).choose n := by rw [h1, h2]

private lemma choose_ratio_prod_eq (n k : ℕ) (hkn : k ≤ n) :
    ((2 * n).choose n : ℝ) * ∏ j ∈ Finset.range k, ((n - j : ℕ) : ℝ) =
      ((2 * n - k).choose n : ℝ) * ∏ j ∈ Finset.range k, ((2 * n - j : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hstep : (2 * n - k).choose n * (n - k) = (2 * n - k) * (2 * n - (k + 1)).choose n := by
      have hm := Nat.choose_mul_succ_eq (2 * n - (k + 1)) n
      rw [show 2 * n - (k + 1) + 1 = 2 * n - k by omega,
        show 2 * n - k - n = n - k by omega] at hm
      rw [mul_comm (2 * n - k), hm]
    have hstep_real : ((2 * n - k).choose n : ℝ) * ((n - k : ℕ) : ℝ) =
        ((2 * n - k : ℕ) : ℝ) * ((2 * n - (k + 1)).choose n : ℝ) := by exact_mod_cast hstep
    calc
      ((2 * n).choose n : ℝ) *
          ((∏ j ∈ Finset.range k, ((n - j : ℕ) : ℝ)) * ((n - k : ℕ) : ℝ))
        = (((2 * n).choose n : ℝ) * ∏ j ∈ Finset.range k, ((n - j : ℕ) : ℝ)) *
            ((n - k : ℕ) : ℝ) := by ring
      _ = ((2 * n - k).choose n : ℝ) * (∏ j ∈ Finset.range k, ((2 * n - j : ℕ) : ℝ)) *
            ((n - k : ℕ) : ℝ) := by rw [ih (Nat.le_of_lt hkn)]
      _ = (((2 * n - k).choose n : ℝ) * ((n - k : ℕ) : ℝ)) *
            ∏ j ∈ Finset.range k, ((2 * n - j : ℕ) : ℝ) := by ring
      _ = ((2 * n - (k + 1)).choose n : ℝ) *
            ((∏ j ∈ Finset.range k, ((2 * n - j : ℕ) : ℝ)) * ((2 * n - k : ℕ) : ℝ)) := by
          rw [hstep_real]; ring

/-- Uniform Dyck excursion-count probability bound: for `1 ≤ k ≤ n`,
`dyckProb n (fun p ↦ dyckExcursionCount p.1 = k) ≤ 2 * k * (1 / 2) ^ k`. -/
theorem dyckProb_excursionCount_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    dyckProb n (fun p ↦ dyckExcursionCount p.1 = k) ≤ 2 * (k : ℝ) * (1 / 2 : ℝ) ^ k := by
  classical
  rw [dyckProb_eq_card_filter_div]
  have hmul : ((2 * n - k : ℕ) : ℝ) *
      ((Finset.univ.filter fun p : {p : DyckWord // p.semilength = n} ↦
        dyckExcursionCount p.1 = k).card : ℝ) =
      (k : ℝ) * ((2 * n - k).choose n : ℝ) := by
    exact_mod_cast mul_card_dyckWord_excursionCount hk1 hkn
  have hden_pos : (0 : ℝ) < ((2 * n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcat_eq : (catalan n : ℝ) * ((n + 1 : ℕ) : ℝ) = ((2 * n).choose n : ℝ) := by
    have hcb := succ_mul_catalan_eq_centralBinom n
    rw [Nat.centralBinom_eq_two_mul_choose] at hcb
    exact_mod_cast (mul_comm (catalan n) (n + 1)).trans hcb
  have hprod := choose_ratio_prod_eq n k hkn
  have hprod_pos : (0 : ℝ) < ∏ j ∈ Finset.range k, ((2 * n - j : ℕ) : ℝ) :=
    Finset.prod_pos fun j hj ↦ Nat.cast_pos.mpr (by rw [Finset.mem_range] at hj; omega)
  have hcat_pos : (0 : ℝ) < catalan n := Nat.cast_pos.mpr (catalan_pos'' n)
  have hprob_eq :
      ((Finset.univ.filter fun p : {p : DyckWord // p.semilength = n} ↦
          dyckExcursionCount p.1 = k).card : ℝ) / (catalan n : ℝ) =
        ((k : ℝ) * ((n + 1 : ℕ) : ℝ) / ((2 * n - k : ℕ) : ℝ)) *
          ∏ j ∈ Finset.range k, (((n - j : ℕ) : ℝ) / ((2 * n - j : ℕ) : ℝ)) := by
    rw [Finset.prod_div_distrib, div_mul_div_comm, div_eq_div_iff hcat_pos.ne'
      (mul_ne_zero hden_pos.ne' hprod_pos.ne')]
    calc
      ((Finset.univ.filter fun p : {p : DyckWord // p.semilength = n} ↦
            dyckExcursionCount p.1 = k).card : ℝ) *
          (((2 * n - k : ℕ) : ℝ) * ∏ j ∈ Finset.range k, ((2 * n - j : ℕ) : ℝ))
        = (((2 * n - k : ℕ) : ℝ) *
            ((Finset.univ.filter fun p : {p : DyckWord // p.semilength = n} ↦
              dyckExcursionCount p.1 = k).card : ℝ)) *
            ∏ j ∈ Finset.range k, ((2 * n - j : ℕ) : ℝ) := by ring
      _ = (k : ℝ) * (((2 * n - k).choose n : ℝ) *
            ∏ j ∈ Finset.range k, ((2 * n - j : ℕ) : ℝ)) := by rw [hmul]; ring
      _ = (k : ℝ) * (((2 * n).choose n : ℝ) *
            ∏ j ∈ Finset.range k, ((n - j : ℕ) : ℝ)) := by rw [← hprod]
      _ = (k : ℝ) * ((n + 1 : ℕ) : ℝ) *
            (∏ j ∈ Finset.range k, ((n - j : ℕ) : ℝ)) * (catalan n : ℝ) := by
          rw [← hcat_eq]; ring
  have hfront : (k : ℝ) * ((n + 1 : ℕ) : ℝ) / ((2 * n - k : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
    rw [div_le_iff₀ hden_pos]
    have hreal : ((n + 1 : ℕ) : ℝ) ≤ 2 * ((2 * n - k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + 1 ≤ 2 * (2 * n - k))
    nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  have hfactors :
      ∏ j ∈ Finset.range k, (((n - j : ℕ) : ℝ) / ((2 * n - j : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) ^ k := by
    have hstep_le : ∀ j < n, (((n - j : ℕ) : ℝ) / ((2 * n - j : ℕ) : ℝ)) ≤ 1 / 2 := fun j hj ↦ by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by norm_num : (0 : ℝ) < 2)]
      exact_mod_cast (by omega : (n - j) * 2 ≤ 1 * (2 * n - j))
    suffices ∀ m ≤ n,
        ∏ j ∈ Finset.range m, (((n - j : ℕ) : ℝ) / ((2 * n - j : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) ^ m from
      this k hkn
    intro m hm
    induction m with
    | zero => simp
    | succ m' ih =>
      rw [Finset.prod_range_succ, pow_succ]
      exact mul_le_mul (ih (by omega)) (hstep_le m' (by omega)) (by positivity) (by positivity)
  rw [hprob_eq]
  exact mul_le_mul hfront hfactors (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)

private lemma sum_nat_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * q ^ k ≤ q / (1 - q) ^ 2 := by
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  have hsum1 : (1 - q) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * q ^ k =
      (∑ k ∈ Finset.range n, q ^ (k + 1)) - (n : ℝ) * q ^ (n + 1) := by
    have hshift :
        (1 - q) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * q ^ k =
          ∑ k ∈ Finset.range (n + 1), (k : ℝ) * q ^ k -
            ∑ k ∈ Finset.range (n + 1), (k : ℝ) * q ^ (k + 1) := by
      rw [sub_mul, one_mul, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
    rw [hshift, Finset.sum_range_succ' (fun k ↦ (k : ℝ) * q ^ k) n,
      Finset.sum_range_succ (fun k ↦ (k : ℝ) * q ^ (k + 1)) n]
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
    have hdiff :
        ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * q ^ (k + 1) -
          ∑ k ∈ Finset.range n, (k : ℝ) * q ^ (k + 1) =
          ∑ k ∈ Finset.range n, q ^ (k + 1) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have hgeom : (1 - q) * ∑ k ∈ Finset.range n, q ^ (k + 1) = q - q ^ (n + 1) := by
    rw [Finset.mul_sum]
    simp_rw [show ∀ k : ℕ, (1 - q) * q ^ (k + 1) = q ^ (k + 1) - q ^ (k + 2) from
      fun k ↦ by rw [pow_succ]; ring]
    rw [Finset.sum_range_sub' (fun k ↦ q ^ (k + 1)) n]; simp [pow_one]
  have hle_geom : (1 - q) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * q ^ k ≤
      ∑ k ∈ Finset.range n, q ^ (k + 1) := by
    rw [hsum1]
    have hnonneg : 0 ≤ (n : ℝ) * q ^ (n + 1) := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hq0 _)
    linarith
  have hle2 : (1 - q) ^ 2 * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * q ^ k ≤ q := by
    have h := mul_le_mul_of_nonneg_left hle_geom h1mq.le
    rw [← mul_assoc, ← sq, hgeom] at h
    have : 0 ≤ q ^ (n + 1) := pow_nonneg hq0 _; linarith
  exact (le_div_iff₀ (sq_pos_of_pos h1mq)).mpr (by linarith)

/-- Uniform $3/2$-moment bound for `v ^ dyckExcursionCount` under `dyckProb n` when `D ≥ 3`. -/
theorem dyckExpected_rpow_excursionCount_le {D : ℕ} (hD : 3 ≤ D) (n : ℕ) :
    let v : ℝ := (D : ℝ) / ((D : ℝ) - 1)
    (∑ p : {p : DyckWord // p.semilength = n}, v ^ ((3 / 2 : ℝ) * dyckExcursionCount p.1)) /
        (catalan n : ℝ) ≤ 480 := by
  classical
  intro v
  have hD3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hv_pos : 0 < v := div_pos (by linarith) (by linarith)
  have hv_le : v ≤ 3 / 2 := by
    change (D : ℝ) / ((D : ℝ) - 1) ≤ 3 / 2
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hrpow_le : v ^ (3 / 2 : ℝ) ≤ 15 / 8 := by
    have h1 : v ^ (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hv_pos.le hv_le (by norm_num)
    have hsq : ((3 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) ≤ (15 / 8 : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast ((3 / 2 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact h1.trans (abs_le_of_sq_le_sq' hsq (by norm_num)).2
  have hterm_le : ∀ p : {p : DyckWord // p.semilength = n},
      v ^ ((3 / 2 : ℝ) * dyckExcursionCount p.1) ≤ (15 / 8 : ℝ) ^ dyckExcursionCount p.1 := by
    intro p; rw [Real.rpow_mul hv_pos.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hv_pos.le _) hrpow_le _
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ ↦ hterm_le p)
    (Nat.cast_nonneg _)).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsum0 : ∑ p : {p : DyckWord // p.semilength = 0},
        (15 / 8 : ℝ) ^ dyckExcursionCount p.1 = 1 := by
      have hcard : Fintype.card {p : DyckWord // p.semilength = 0} = 1 := by
        rw [DyckWord.card_dyckWord_semilength_eq_catalan, catalan_zero]
      have hconst : ∀ p : {p : DyckWord // p.semilength = 0},
          (15 / 8 : ℝ) ^ dyckExcursionCount p.1 = 1 := fun p ↦ by
        have hp0 : p.1 = 0 := by
          rw [← DyckWord.toList_eq_nil, ← List.length_eq_zero_iff,
            ← DyckWord.two_mul_semilength_eq_length, p.2]
        simp [hp0]
      rw [Finset.sum_congr rfl fun p _ ↦ hconst p, Finset.sum_const, Finset.card_univ, hcard]
      norm_num
    rw [hsum0, catalan_zero]; norm_num
  · have hpart :
        ∑ p : {p : DyckWord // p.semilength = n}, (15 / 8 : ℝ) ^ dyckExcursionCount p.1 =
          ∑ k ∈ Finset.Icc 1 n,
            ((Finset.univ.filter fun p : {p : DyckWord // p.semilength = n} ↦
              dyckExcursionCount p.1 = k).card : ℝ) * (15 / 8 : ℝ) ^ k := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset {p : DyckWord // p.semilength = n}))
        (t := Finset.Icc 1 n) (g := fun p ↦ dyckExcursionCount p.1)
        (f := fun p ↦ (15 / 8 : ℝ) ^ dyckExcursionCount p.1)
        (fun p _ ↦ by
          have hp2 := p.2; have hle := dyckExcursionCount_le_semilength p.1
          exact Finset.mem_Icc.mpr ⟨one_le_dyckExcursionCount (by omega), by omega⟩)
      rw [← hfib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hs : ∑ p ∈ Finset.univ.filter (fun p : {p : DyckWord // p.semilength = n} ↦
            dyckExcursionCount p.1 = k), (15 / 8 : ℝ) ^ dyckExcursionCount p.1 =
          ∑ _p ∈ Finset.univ.filter (fun p : {p : DyckWord // p.semilength = n} ↦
            dyckExcursionCount p.1 = k), (15 / 8 : ℝ) ^ k :=
        Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
      rw [hs, Finset.sum_const, nsmul_eq_mul]
    rw [hpart, Finset.sum_div]
    calc
      ∑ k ∈ Finset.Icc 1 n,
          ((Finset.univ.filter fun p : {p : DyckWord // p.semilength = n} ↦
              dyckExcursionCount p.1 = k).card : ℝ) * (15 / 8 : ℝ) ^ k / (catalan n : ℝ)
        = ∑ k ∈ Finset.Icc 1 n,
            dyckProb n (fun p ↦ dyckExcursionCount p.1 = k) * (15 / 8 : ℝ) ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [dyckProb_eq_card_filter_div, mul_div_right_comm]
      _ ≤ ∑ k ∈ Finset.Icc 1 n, (2 * (k : ℝ) * (1 / 2 : ℝ) ^ k) * (15 / 8 : ℝ) ^ k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          exact mul_le_mul_of_nonneg_right (dyckProb_excursionCount_le hk.1 hk.2) (by positivity)
      _ = 2 * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (15 / 16 : ℝ) ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_assoc, mul_assoc, ← mul_pow]; norm_num
      _ ≤ 2 * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * (15 / 16 : ℝ) ^ k := by
          gcongr
          intro k hk
          rw [Finset.mem_Icc] at hk
          exact Finset.mem_range.mpr (by omega)
      _ ≤ 2 * ((15 / 16 : ℝ) / (1 - 15 / 16 : ℝ) ^ 2) := by
          gcongr; exact sum_nat_mul_pow_le (by norm_num) (by norm_num) n
      _ = 480 := by norm_num

/-- Hölder comparison between the tree-bridge law and the uniform Dyck law: for every `D ≥ 3`,
`n : ℕ`, and event `E` on `DyckWord`s of semilength `n`,
`treeBridgeProb D n (fun w ↦ E (walkToDyckWord w)) ≤ 64 * (dyckProb n E) ^ (1 / 3 : ℝ)`. -/
theorem treeBridgeProb_le_dyckProb_holder {D : ℕ} (hD : 3 ≤ D) (n : ℕ)
    (E : {p : DyckWord // p.semilength = n} → Prop) :
    treeBridgeProb D n (fun w ↦ E (walkToDyckWord w)) ≤
      64 * (dyckProb n E) ^ (1 / 3 : ℝ) := by
  classical
  rw [treeBridgeProb_preimage_eq_dyckRatio (by omega : 2 ≤ D) n E]
  dsimp only
  set v : ℝ := (D : ℝ) / ((D : ℝ) - 1)
  have hD3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hv_pos : 0 < v := div_pos (by linarith) (by linarith)
  have hv_ge : 1 ≤ v := by
    change 1 ≤ (D : ℝ) / ((D : ℝ) - 1); rw [le_div_iff₀ (by linarith)]; linarith
  have hcat_pos : (0 : ℝ) < catalan n := Nat.cast_pos.mpr (catalan_pos'' n)
  have hden_ge : (catalan n : ℝ) ≤
      ∑ p : {p : DyckWord // p.semilength = n}, v ^ dyckExcursionCount p.1 := by
    calc
      (catalan n : ℝ) = ∑ _p : {p : DyckWord // p.semilength = n}, (1 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, DyckWord.card_dyckWord_semilength_eq_catalan]; simp
      _ ≤ ∑ p : {p : DyckWord // p.semilength = n}, v ^ dyckExcursionCount p.1 :=
        Finset.sum_le_sum fun p _ ↦ one_le_pow₀ hv_ge
  have hfilt_eq :
      (let _ := Classical.propDecidable; ∑ p ∈ Finset.univ.filter E, v ^ dyckExcursionCount p.1) =
        ∑ p ∈ Finset.univ.filter E, v ^ dyckExcursionCount p.1 := rfl
  rw [hfilt_eq]
  have hratio_le :
      (∑ p ∈ Finset.univ.filter E, v ^ dyckExcursionCount p.1) /
          (∑ p : {p : DyckWord // p.semilength = n}, v ^ dyckExcursionCount p.1) ≤
        (∑ p ∈ Finset.univ.filter E, v ^ dyckExcursionCount p.1) / (catalan n : ℝ) :=
    div_le_div_of_nonneg_left
      (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hv_pos.le _) hcat_pos hden_ge
  refine hratio_le.trans ?_
  have hpq : Real.HolderConjugate (3 / 2 : ℝ) 3 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  let f : {p : DyckWord // p.semilength = n} → ℝ := fun p ↦ v ^ dyckExcursionCount p.1
  let g : {p : DyckWord // p.semilength = n} → ℝ := fun p ↦ if E p then 1 else 0
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) (f := f) (g := g) hpq
    (fun p _ ↦ pow_nonneg hv_pos.le _)
    (fun p _ ↦ by dsimp [g]; split_ifs <;> norm_num)
  have hsum_fg :
      ∑ p ∈ Finset.univ.filter E, v ^ dyckExcursionCount p.1 = ∑ p, f p * g p := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp [f, g]; split_ifs <;> simp
  have hsum_f : ∑ p, f p ^ (3 / 2 : ℝ) =
      ∑ p : {p : DyckWord // p.semilength = n}, v ^ ((3 / 2 : ℝ) * dyckExcursionCount p.1) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp [f]
    rw [← Real.rpow_natCast v (dyckExcursionCount p.1), ← Real.rpow_mul hv_pos.le, mul_comm]
  have hsum_g : ∑ p, g p ^ (3 : ℝ) = ((Finset.univ.filter E).card : ℝ) := by
    have hg3 : ∀ p, g p ^ (3 : ℝ) = if E p then 1 else 0 := fun p ↦ by
      dsimp [g]; split_ifs <;> simp
    simp_rw [hg3, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_fg]
  rw [hsum_f, hsum_g] at hholder
  rw [show (1 / (3 / 2 : ℝ)) = 2 / 3 by norm_num, show (1 / (3 : ℝ)) = 1 / 3 by norm_num]
    at hholder
  have hcat_split :
      (catalan n : ℝ) = (catalan n : ℝ) ^ (2 / 3 : ℝ) * (catalan n : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hcat_pos]; norm_num
  have hdiv_le :
      (∑ p, f p * g p) / (catalan n : ℝ) ≤
        ((∑ p : {p : DyckWord // p.semilength = n}, v ^ ((3 / 2 : ℝ) * dyckExcursionCount p.1)) /
            (catalan n : ℝ)) ^ (2 / 3 : ℝ) * (dyckProb n E) ^ (1 / 3 : ℝ) := by
    rw [dyckProb_eq_card_filter_div, Real.div_rpow (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg hv_pos.le _) hcat_pos.le, Real.div_rpow (Nat.cast_nonneg _) hcat_pos.le,
      div_mul_div_comm, ← hcat_split]
    exact div_le_div_of_nonneg_right hholder hcat_pos.le
  refine hdiv_le.trans ?_
  have h480 : (480 : ℝ) ^ (2 / 3 : ℝ) ≤ 64 := by
    have h1 : (480 : ℝ) ^ (2 / 3 : ℝ) ≤ (512 : ℝ) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have h2 : (512 : ℝ) ^ (2 / 3 : ℝ) = 64 := by
      rw [show (512 : ℝ) = (8 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (8 : ℝ) 3,
        ← Real.rpow_mul (by norm_num)]; norm_num
    exact h1.trans_eq h2
  have hmom_pow :
      ((∑ p : {p : DyckWord // p.semilength = n}, v ^ ((3 / 2 : ℝ) * dyckExcursionCount p.1)) /
          (catalan n : ℝ)) ^ (2 / 3 : ℝ) ≤ 64 :=
    (Real.rpow_le_rpow (div_nonneg (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg hv_pos.le _) hcat_pos.le)
      (dyckExpected_rpow_excursionCount_le hD n) (by norm_num)).trans h480
  exact mul_le_mul_of_nonneg_right hmom_pow (Real.rpow_nonneg (dyckProb_nonneg n E) _)

end ExcursionHolder

end Papers.arxiv_2609_35213
