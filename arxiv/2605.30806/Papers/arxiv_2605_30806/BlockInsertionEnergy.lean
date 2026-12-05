module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sota Miyazawa, Taichiro Takagi, "Novel
   energy preserving bijections between affine crystals for $U_q(\widehat{\mathfrak{sl}}_2)$ and
   integer partitions", arXiv:2605.30806 (v1), https://arxiv.org/abs/2605.30806. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30806.BlockInsertion

/-!
# Energy Shift under Block Insertion into Spots

Formalizes the splice energy identities for `insertSpots`: single-spot insertion
`insertSpots_add_one` (with exact boundary predicates for downstream block removal), the
per-step shift `leftEnergyWord_insertSpots_add_one` adding `idx + 1`, and the cumulative shift
`leftEnergyWord_insertSpots` / `leftEnergy_ofWord_insertSpots` adding $\sum_i i m_i$. All results
are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_30806

open YoungDiagram Finset TauCeti NormalCrystal
open scoped BigOperators

/-! ### 1. Splice Energy Shift and Single-Block Insertion -/

private lemma bitAt_eq_getElem! (a : Fin 2) (w : List Bool) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ w.length) : bitAt a w j = w[w.length - j]! := by
  rw [bitAt_of_mem a w hj1 hj2, getElem!_pos w (w.length - j) (by omega)]

private lemma getElem!_append_left' {l₁ l₂ : List Bool} {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂)[i]! = l₁[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getElem!_append_right' {l₁ l₂ : List Bool} {i : ℕ} (hi : l₁.length ≤ i) :
    (l₁ ++ l₂)[i]! = l₂[i - l₁.length]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma getLast?_append_eq_of_ne_nil {u v : List Bool} (hv : v ≠ []) :
    (u ++ v).getLast? = v.getLast? := by
  cases v with
  | nil => exact absurd rfl hv
  | cons _ _ => exact List.getLast?_append_of_ne_nil u (by simp)

private lemma head?_insertDownTo_of_bitAt {a : Fin 2} {w : List Bool} (mult : List ℕ)
    {j : ℕ} (hj : 1 ≤ j) : (insertDownTo a w mult j).head? = some (bitAt a w (2 * j)) := by
  cases j with | zero => omega | succ _ => simp

private lemma not_triple_010 {a : Fin 2} {w : List Bool} (hz : ZeroZeroOneOneProp w)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ w.length / 2) :
    ¬ (bitAt a w (2 * k) = false ∧ bitAt a w (2 * k - 1) = true ∧
      bitAt a w (2 * k - 2) = false) := by
  intro ⟨hb2, hb1, hb0⟩; let i := w.length - 2 * k
  have h := (zeroZeroOneOneProp_def w).mp hz i (by omega)
    (by rwa [← bitAt_eq_getElem! a w (by omega) (by omega)])
    (by rw [show i + 1 = w.length - (2 * k - 1) by omega,
      ← bitAt_eq_getElem! a w (by omega) (by omega)]; exact hb1)
  have hn := h.2.2.2
  rw [show i + 2 = w.length - (2 * k - 2) by omega,
    ← bitAt_eq_getElem! a w (by omega) (by omega), hb0] at hn; simp at hn

private lemma not_triple_101 {a : Fin 2} {w : List Bool} (hz : ZeroZeroOneOneProp w)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ w.length / 2) :
    ¬ (bitAt a w (2 * k) = true ∧ bitAt a w (2 * k - 1) = false ∧
      bitAt a w (2 * k - 2) = true) := by
  intro ⟨hb2, hb1, hb0⟩
  have hk2' : 2 ≤ k := by
    by_contra hlt
    have hk1' : k = 1 := (by omega)
    rw [hk1'] at hb0; simp at hb0
  let i := w.length - (2 * k - 1)
  have h := (zeroZeroOneOneProp_def w).mp hz i (by omega)
    (by rwa [← bitAt_eq_getElem! a w (by omega) (by omega)])
    (by rw [show i + 1 = w.length - (2 * k - 2) by omega,
      ← bitAt_eq_getElem! a w (by omega) (by omega)]; exact hb0)
  have hp := h.2.2.1
  rw [show i - 1 = w.length - 2 * k by omega,
    ← bitAt_eq_getElem! a w (by omega) (by omega), hb2] at hp; simp at hp

private def boundary01 (u v : List Bool) : ℕ :=
  if u.getLast? = some false ∧ v.head? = some true then 1 else 0

private lemma getLast?_cons_cons (x y : Bool) (u : List Bool) :
    (x :: y :: u).getLast? = (y :: u).getLast? := (rfl)

private lemma numZeroOne_append (u v : List Bool) :
    numZeroOne (u ++ v) = numZeroOne u + boundary01 u v + numZeroOne v := by
  induction u with | nil => simp [boundary01] | cons x u ih => cases u with
    | nil => cases v with
      | nil => simp [boundary01]
      | cons y v =>
        simp only [List.singleton_append, numZeroOne_cons_cons, numZeroOne_singleton,
          boundary01, List.getLast?_singleton, List.head?_cons, Option.some.injEq, zero_add]
        cases x <;> cases y <;> simp
    | cons y u' =>
      change numZeroOne (x :: y :: (u' ++ v)) = _
      rw [numZeroOne_cons_cons, numZeroOne_cons_cons x y u',
        show y :: (u' ++ v) = (y :: u') ++ v from rfl, ih]
      simp only [boundary01, getLast?_cons_cons]; omega

private lemma rightEnergy_append (u v : List Bool) :
    rightEnergy (u ++ v) =
      rightEnergy u + u.length * boundary01 u v + u.length * numZeroOne v + rightEnergy v := by
  induction u with | nil => simp [boundary01] | cons x u ih => cases u with
    | nil => cases v with
      | nil => simp [boundary01]
      | cons y v =>
        simp only [List.singleton_append, rightEnergy_cons_cons, rightEnergy_singleton,
          boundary01, List.getLast?_singleton, List.head?_cons, Option.some.injEq,
          List.length_singleton, one_mul, zero_add]
        cases x <;> cases y <;> simp <;> omega
    | cons y u' =>
      change rightEnergy (x :: y :: (u' ++ v)) = _
      rw [rightEnergy_cons_cons, rightEnergy_cons_cons x y u',
        show y :: (u' ++ v) = (y :: u') ++ v from rfl, ih, numZeroOne_append (y :: u') v]
      simp only [boundary01, getLast?_cons_cons, List.length_cons]; ring

private def phi0 (u : List Bool) : ℤ := (u.length : ℤ) - 2 * (numZeroOne u : ℤ)
private lemma phi0_eq (u : List Bool) : (u.length : ℤ) - 2 * (numZeroOne u : ℤ) = phi0 u := (rfl)

private lemma phi0_append (u v : List Bool) :
    phi0 (u ++ v) = phi0 u + phi0 v - 2 * (boundary01 u v : ℤ) := by
  simp only [phi0, List.length_append, numZeroOne_append]; push_cast; ring

private lemma phi0_append_repeatPair_false_true (u : List Bool) (n : ℕ) :
    phi0 (u ++ repeatPair false true n) = phi0 u := by
  rw [phi0_append, show phi0 (repeatPair false true n) = 0 by simp [phi0]]
  cases n <;> simp [boundary01]

private lemma phi0_append_repeatPair_true_false (u : List Bool) (n : ℕ) :
    phi0 (u ++ repeatPair true false n) =
      phi0 u + if n = 0 ∨ u.getLast? = some false then 0 else 2 := by
  cases n with | zero => simp | succ n =>
    rw [phi0_append, show phi0 (repeatPair true false (n + 1)) = 2 by
      rw [phi0, repeatPair_length, numZeroOne_repeatPair_true_false]; omega]
    simp only [boundary01, head?_repeatPair (Nat.succ_pos n), and_true, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, false_or]; split_ifs <;> omega

private lemma leftEnergyWord_splice_01 (a : Fin 2) (u v : List Bool)
    (hmod : (u ++ v).length % 2 = a.val) :
    leftEnergyWord a (u ++ [false, true] ++ v) - leftEnergyWord a (u ++ v) =
      phi0 u + (v.length : ℤ) * (boundary01 u v : ℤ) := by
  set k := (u ++ v).length / 2
  have hk1 : (u ++ v).length = 2 * k + a.val := by omega
  have hlen : u.length + v.length = 2 * k + a.val := by simpa [List.length_append] using hk1
  have hk2 : (u ++ [false, true] ++ v).length = 2 * (k + 1) + a.val := by
    simp only [List.append_assoc, List.length_append, List.length_cons, List.length_nil]; omega
  have hk1z : (u.length : ℤ) + (v.length : ℤ) = 2 * (k : ℤ) + (a.val : ℤ) := by
    exact_mod_cast hlen
  rw [leftEnergyWord_eq_rightEnergy_sub hk2, leftEnergyWord_eq_rightEnergy_sub hk1,
    List.append_assoc u [false, true] v, rightEnergy_append u ([false, true] ++ v),
    numZeroOne_append u ([false, true] ++ v), rightEnergy_append u v, numZeroOne_append u v,
    numZeroOne_false_true_append v, rightEnergy_false_true_append v,
    show boundary01 u ([false, true] ++ v) = 0 by simp [boundary01]]
  simp only [List.length_append, List.length_cons, List.length_nil, phi0]
  push_cast; linear_combination -hk1z

private lemma leftEnergyWord_splice_10 (a : Fin 2) (u v : List Bool)
    (hmod : (u ++ v).length % 2 = a.val) :
    leftEnergyWord a (u ++ [true, false] ++ v) - leftEnergyWord a (u ++ v) =
      phi0 u + (if u.getLast? = some false then -1 else 1) +
        (v.length : ℤ) * (if u.getLast? = some false then 0 else 1) *
          (if v.head? = some true then 0 else 1) := by
  set k := (u ++ v).length / 2
  have hk1 : (u ++ v).length = 2 * k + a.val := by omega
  have hlen : u.length + v.length = 2 * k + a.val := by simpa [List.length_append] using hk1
  have hk2 : (u ++ [true, false] ++ v).length = 2 * (k + 1) + a.val := by
    simp only [List.append_assoc, List.length_append, List.length_cons, List.length_nil]; omega
  have hk1z : (u.length : ℤ) + (v.length : ℤ) = 2 * (k : ℤ) + (a.val : ℤ) := by
    exact_mod_cast hlen
  have hn1 : numZeroOne ([true, false] ++ v) = boundary01 [false] v + numZeroOne v := by
    rw [List.cons_append, List.singleton_append, numZeroOne_cons_true,
      show false :: v = [false] ++ v from rfl, numZeroOne_append]; simp
  have hr1 : rightEnergy ([true, false] ++ v) =
      boundary01 [false] v + numZeroOne v + rightEnergy v +
        (boundary01 [false] v + numZeroOne v) := by
    rw [List.cons_append, List.singleton_append, rightEnergy_cons_true,
      show false :: v = [false] ++ v from rfl, rightEnergy_append, numZeroOne_append]; simp
  rw [leftEnergyWord_eq_rightEnergy_sub hk2, leftEnergyWord_eq_rightEnergy_sub hk1,
    List.append_assoc u [true, false] v, rightEnergy_append u ([true, false] ++ v),
    numZeroOne_append u ([true, false] ++ v), rightEnergy_append u v, numZeroOne_append u v,
    hn1, hr1]
  simp only [boundary01, List.getLast?_singleton, List.length_append, List.length_cons,
    List.length_nil, phi0]
  by_cases hu : u.getLast? = some false <;> by_cases hv : v.head? = some true <;>
    simp [hu, hv] <;> linear_combination -hk1z

private lemma phi0_cons_gap_snoc (y z : Bool) (c d : ℕ)
    (hc0 : y = true → z = false → c = 0) (hd0 : y = false → z = true → d = 0) :
    phi0 ([y] ++ (if y = false then repeatPair true false c ++ repeatPair false true d
      else repeatPair false true d ++ repeatPair true false c) ++ [z]) =
      if y = false ∧ z = true then 0 else 2 := by
  cases y
  · have h1 := repeatPair_false_cons_true_false c
    have hphi : phi0 (repeatPair false true c ++ [false] ++ repeatPair false true d) = 1 := by
      rw [phi0_append_repeatPair_false_true, phi0_append,
        show phi0 (repeatPair false true c) = 0 by simp [phi0],
        show phi0 [false] = 1 by simp [phi0]]
      simp [boundary01]
    have hcat : [false] ++ (if false = false then repeatPair true false c ++ repeatPair false true d
        else repeatPair false true d ++ repeatPair true false c) ++ [z] =
        (repeatPair false true c ++ [false] ++ repeatPair false true d) ++ [z] := by
      rw [ite_eq_left rfl, ← List.append_assoc [false] (repeatPair true false c),
        show [false] ++ repeatPair true false c = false :: repeatPair true false c from rfl, h1,
        List.append_assoc, List.append_assoc]
    rw [hcat, phi0_append, hphi, show phi0 [z] = 1 by simp [phi0]]
    cases z
    · simp [boundary01]
    · obtain rfl := hd0 rfl rfl
      simp [boundary01]
  · set M := [true] ++ repeatPair false true d
    have hM : phi0 M = 1 := by rw [show M = [true] ++ repeatPair false true d from rfl,
      phi0_append_repeatPair_false_true]; simp [phi0]
    have hMl : M.getLast? = some true := by
      cases d with | zero => simp [M] | succ d' =>
        exact (getLast?_append_eq_of_ne_nil (by simp)).trans (getLast?_repeatPair (Nat.succ_pos d'))
    have hcat : [true] ++ (if true = false then repeatPair true false c ++ repeatPair false true d
        else repeatPair false true d ++ repeatPair true false c) ++ [z] =
        (M ++ repeatPair true false c) ++ [z] := by
      rw [ite_eq_right (by decide)]; simp [M, List.append_assoc]
    rw [hcat, phi0_append, phi0_append_repeatPair_true_false, hM, hMl,
      show phi0 [z] = 1 by simp [phi0]]
    cases z
    · obtain rfl := hc0 rfl rfl; simp [boundary01, hMl]
    · cases c with
      | zero => simp [boundary01, hMl]
      | succ c' =>
        have hgl : (M ++ repeatPair true false (c' + 1)).getLast? = some false :=
          (getLast?_append_eq_of_ne_nil (by simp)).trans (getLast?_repeatPair (Nat.succ_pos c'))
        rw [boundary01, hgl]; simp

private lemma prefBelow_invariant {a : Fin 2} {w : List Bool}
    (hcanon : IsCanonWord a w) (hz : ZeroZeroOneOneProp w) (mult : List ℕ) :
    ∀ k ≤ w.length / 2,
      phi0 (prefBelow a w mult k ++ [bitAt a w (2 * k)]) =
        ((spotsAbove a w k (w.length / 2 + 1)).length : ℤ) +
          (if bitAt a w (2 * k) then 0 else 1) := by
  have hwmod := ((isCanonWord_iff a w).mp hcanon).1; set m := w.length / 2
  intro k hk; refine Nat.decreasingInduction (m := k) (n := m) (fun k hk ih ↦ ?_) ?_ hk
  · rw [prefBelow_succ_step a w mult hk, spotsAbove_succ_step a w (by omega), List.length_append]
    set P := prefBelow a w mult (k + 1)
    set x := bitAt a w (2 * (k + 1))
    set y := bitAt a w (2 * (k + 1) - 1); set z := bitAt a w (2 * k)
    have hspot := spotsAtGap_eq_table hcanon hz (by omega : 1 ≤ k + 1) (by omega)
    rw [ite_eq_left (by omega : k + 1 ≤ m), show 2 * (k + 1) - 2 = 2 * k by omega] at hspot
    have hc0 : y = true → z = false → multAtSpot a w mult (k + 1, false) = 0 := fun hy hz' ↦
      multAtSpot_eq_zero_of_not_mem fun hm' ↦ by
        have hs := (isBlockSpot10_def a w (k + 1)).mp
          (by simpa using (mem_spotsOfWord_iff.mp hm').2.2)
        rw [show 2 * (k + 1) - 2 = 2 * k by omega] at hs
        rcases hs.2.2 with h | h <;> simp_all [y, z]
    have hd0 : y = false → z = true → multAtSpot a w mult (k + 1, true) = 0 := fun hy hz' ↦
      multAtSpot_eq_zero_of_not_mem fun hm' ↦ by
        have hs := (isBlockSpot01_def a w (k + 1)).mp
          (by simpa using (mem_spotsOfWord_iff.mp hm').2.2)
        rw [show 2 * (k + 1) - 2 = 2 * k by omega] at hs
        rcases hs.2.2 with h | h <;> simp_all [y, z]
    have hcat : (P ++ [x, y] ++ gapPairs a w mult (k + 1)) ++ [z] =
        (P ++ [x]) ++ ([y] ++ (if y = false then
          repeatPair true false (multAtSpot a w mult (k + 1, false)) ++
            repeatPair false true (multAtSpot a w mult (k + 1, true))
          else repeatPair false true (multAtSpot a w mult (k + 1, true)) ++
            repeatPair true false (multAtSpot a w mult (k + 1, false))) ++ [z]) := by
      rw [gapPairs_def]; dsimp only [y]; simp [List.append_assoc]
    rw [hcat, phi0_append, phi0_cons_gap_snoc y z _ _ hc0 hd0, ih, hspot]
    have hbd : boundary01 (P ++ [x]) ([y] ++ (if y = false then
          repeatPair true false (multAtSpot a w mult (k + 1, false)) ++
            repeatPair false true (multAtSpot a w mult (k + 1, true))
          else repeatPair false true (multAtSpot a w mult (k + 1, true)) ++
            repeatPair true false (multAtSpot a w mult (k + 1, false))) ++ [z]) =
        if x = false ∧ y = true then 1 else 0 := by
      rw [boundary01, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton]; simp
    rw [hbd]
    have h010 := not_triple_010 (a := a) hz (by omega : 1 ≤ k + 1) (by omega)
    have h101 := not_triple_101 (a := a) hz (by omega : 1 ≤ k + 1) (by omega)
    rw [show 2 * (k + 1) - 2 = 2 * k by omega] at h010 h101
    cases hx : x <;> cases hy : y <;> cases hz' : z <;> simp_all [x, y, z] <;> omega
  · rw [prefBelow_def, insertAbove_of_le _ _ _ le_rfl, List.append_nil,
      spotsAbove_succ_step a w (Nat.lt_succ_self m), spotsAbove_of_le _ _ le_rfl, List.nil_append,
      spotsAtGap_eq_table hcanon hz (by omega) le_rfl, ite_eq_right (by omega : ¬ m + 1 ≤ m)]
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
    · have hnd : multAtSpot 0 w mult (m + 1, true) = 0 := multAtSpot_eq_zero_of_not_mem fun hm ↦
        not_isBlockSpot01_zero_top hwmod (by simpa using (mem_spotsOfWord_iff.mp hm).2.2)
      have hb1 : bitAt 0 w (2 * (m + 1) - 1) = true := by
        rw [bitAt_of_gt 0 w (by simp [m]; omega), groundBit_pos 0 (by omega)]
        simp; omega
      have hnc : bitAt 0 w (2 * m) = false → multAtSpot 0 w mult (m + 1, false) = 0 := fun hb ↦
        multAtSpot_eq_zero_of_not_mem fun hm ↦ by
          have hs := (isBlockSpot10_def 0 w (m + 1)).mp
            (by simpa using (mem_spotsOfWord_iff.mp hm).2.2)
          rw [hb1, show 2 * (m + 1) - 2 = 2 * m by omega, hb] at hs; simp at hs
      rw [show l0Prefix 0 w = [] from by simp [l0Prefix_def], List.nil_append, gapPairs_def,
        hnd, hb1]
      dsimp only
      rw [ite_eq_right (by decide), repeatPair_zero, List.nil_append, ite_eq_left rfl, phi0_append,
        show phi0 [bitAt 0 w (2 * m)] = 1 by simp [phi0]]
      cases hz' : bitAt 0 w (2 * m)
      · rw [hnc hz']; simp [boundary01, phi0]
      · cases hc : multAtSpot 0 w mult (m + 1, false) with
        | zero => simp [boundary01, phi0]
        | succ c =>
          rw [boundary01, getLast?_repeatPair (Nat.succ_pos c), phi0,
            repeatPair_length, numZeroOne_repeatPair_true_false]; simp; omega
    · have hpos : 0 < w.length := by simp at hwmod; omega
      have hL0 : l0Prefix 1 w = [w[0]!] := by simp [l0Prefix_def, hpos]
      have hb1 : bitAt 1 w (2 * (m + 1) - 1) = w[0]! := by
        rw [bitAt_eq_getElem! 1 w (by omega) (by simp [m] at hwmod ⊢; omega),
          show w.length - (2 * (m + 1) - 1) = 0 by simp [m] at hwmod ⊢; omega]
      have hnc : w[0]! = true → bitAt 1 w (2 * m) = false →
          multAtSpot 1 w mult (m + 1, false) = 0 := fun _ hb ↦
        multAtSpot_eq_zero_of_not_mem fun hm' ↦ by
          have htop := (isBlockSpot10_one_top_iff hwmod).mp
            (by simpa using (mem_spotsOfWord_iff.mp hm').2.2)
          obtain hm0 | hm1 := Nat.eq_zero_or_pos m
          · simp [m] at hwmod hm0; omega
          · have hw1 : w[1]! = bitAt 1 w (2 * m) := by
              rw [bitAt_eq_getElem! 1 w (by omega) (by simp [m] at hwmod ⊢; omega),
                show w.length - 2 * m = 1 by simp [m] at hwmod ⊢; omega]
            rw [hw1, hb] at htop; simp at htop
      have hne01 : ¬ (w[0]! = false ∧ bitAt 1 w (2 * m) = true) := fun ⟨hw0, hz'⟩ ↦ by
        obtain hm0 | hm1 := Nat.eq_zero_or_pos m; · simp [hm0] at hz'
        · rcases w with _ | ⟨x, _ | ⟨y, u⟩⟩; · simp at hpos
          · simp [m] at hwmod hm1
          · simp only [List.getElem!_cons_zero] at hw0
            have hy : y = true := by
              rw [bitAt_eq_getElem! 1 _ (by omega) (by simp [m] at hwmod ⊢; omega),
                show (x :: y :: u).length - 2 * m = 1 by simp [m] at hwmod ⊢; omega] at hz'
              exact hz'
            exact ((isCanonWord_iff 1 _).mp hcanon).2 ⟨u, hw0 ▸ hy ▸ rfl⟩
      have hnd : w[0]! = false → bitAt 1 w (2 * m) = true →
          multAtSpot 1 w mult (m + 1, true) = 0 := fun hw0 hz' ↦ absurd ⟨hw0, hz'⟩ hne01
      rw [ite_eq_right (by decide), hL0, gapPairs_def, hb1]; dsimp only
      rw [phi0_cons_gap_snoc w[0]! (bitAt 1 w (2 * m)) _ _ hnc hnd]
      cases hbz : bitAt 1 w (2 * m)
      · simp
      · have hw0t : w[0]! = true := by by_contra h; exact hne01 ⟨Bool.eq_false_iff.mpr h, hbz⟩
        simp [hw0t]

private lemma blockAt_u_blk_v {a : Fin 2} {u blk v : List Bool}
    (hv : v.length % 2 = 0) (hb : blk.length = 2) :
    blockAt a (u ++ blk ++ v) (v.length / 2 + 2) =
      match u.reverse with
      | [] => (groundBit a (v.length + 4), groundBit a (v.length + 3))
      | [x] => (groundBit a (v.length + 4), x)
      | y :: x :: _ => (x, y) := by
  have hlen : (u ++ blk ++ v).length = u.length + v.length + 2 := by
    simp only [List.length_append, hb]; omega
  rw [blockAt_def, show 2 * (v.length / 2 + 2) = v.length + 4 by omega,
    show v.length + 4 - 1 = v.length + 3 by omega]
  rcases hrev : u.reverse with _ | ⟨y, _ | ⟨x, r⟩⟩
  · obtain rfl : u = [] := by simpa using congrArg List.reverse hrev
    rw [bitAt_of_gt a _ (by simp [hb]; omega), bitAt_of_gt a _ (by simp [hb]; omega)]
  · obtain rfl : u = [y] := by simpa using congrArg List.reverse hrev
    have hlen' : ([y] ++ blk ++ v).length = v.length + 3 := by
      simp only [List.length_append, List.length_singleton, hb]; omega
    rw [bitAt_of_gt a _ (by omega), bitAt_eq_getElem! a _ (by omega) (by omega),
      show ([y] ++ blk ++ v).length - (v.length + 3) = 0 by omega]; rfl
  · have hu : u = r.reverse ++ [x, y] := by
      simpa [List.reverse_cons, List.append_assoc] using congrArg List.reverse hrev
    have hulen : u.length = r.reverse.length + 2 := by rw [hu]; simp
    have hget0 : (u ++ blk ++ v)[r.reverse.length]! = x := by
      rw [hu]; simp only [List.append_assoc, getElem!_append_right' le_rfl, Nat.sub_self]; rfl
    have hget1 : (u ++ blk ++ v)[r.reverse.length + 1]! = y := by
      rw [hu]; simp only [List.append_assoc, getElem!_append_right' (Nat.le_succ _),
        show r.reverse.length + 1 - r.reverse.length = 1 by omega]; rfl
    rw [bitAt_eq_getElem! a _ (by omega) (by omega),
      bitAt_eq_getElem! a _ (by omega) (by omega),
      show (u ++ blk ++ v).length - (v.length + 4) = r.reverse.length by omega,
      show (u ++ blk ++ v).length - (v.length + 3) = r.reverse.length + 1 by omega, hget0, hget1]

private lemma mem_spotsAtGap_fst_eq {a : Fin 2} {w : List Bool} {k : ℕ} {p : ℕ × Bool}
    (hp : p ∈ spotsAtGap a w k) : p.1 = k := by
  rw [spotsAtGap_def] at hp; dsimp only at hp
  split_ifs at hp <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    false_or] at hp <;> rcases hp with rfl | rfl <;> rfl

private lemma mem_spotsDownTo_fst_le {a : Fin 2} {w : List Bool} {n : ℕ} {p : ℕ × Bool}
    (hp : p ∈ spotsDownTo a w n) : p.1 ≤ n := by
  induction n with | zero => simp at hp | succ n ih =>
    rw [spotsDownTo_succ, List.mem_append] at hp
    rcases hp with h | h
    · exact le_of_eq (mem_spotsAtGap_fst_eq h)
    · exact (ih h).trans (Nat.le_succ n)

private lemma mem_spotsAbove_fst_gt {a : Fin 2} {w : List Bool} {k n : ℕ} {p : ℕ × Bool}
    (hp : p ∈ spotsAbove a w k n) : k < p.1 := by
  induction n with | zero => simp at hp | succ n ih =>
    rw [spotsAbove_succ] at hp; split_ifs at hp; · simp at hp
    · rw [List.mem_append] at hp
      rcases hp with h | h
      · rw [mem_spotsAtGap_fst_eq h]; omega
      · exact ih h

private lemma spotsOfWord_split_at (a : Fin 2) (w : List Bool) {idx : ℕ}
    (hidx : idx < (spotsOfWord a w).length) :
    let (k, b) := (spotsOfWord a w)[idx]
    1 ≤ k ∧ k ≤ w.length / 2 + 1 ∧
      ((spotsAtGap a w k = [(k, b)] ∧
          idx = (spotsAbove a w k (w.length / 2 + 1)).length) ∨
       (∃ b', spotsAtGap a w k = [(k, b), (k, b')] ∧
         idx = (spotsAbove a w k (w.length / 2 + 1)).length) ∨
       (∃ b', spotsAtGap a w k = [(k, b'), (k, b)] ∧
         idx = (spotsAbove a w k (w.length / 2 + 1)).length + 1)) := by
  rcases hp : (spotsOfWord a w)[idx] with ⟨k, b⟩
  have hmem : (k, b) ∈ spotsOfWord a w := hp ▸ List.getElem_mem hidx
  obtain ⟨hk1, hk2, _⟩ := mem_spotsOfWord_iff.mp hmem
  have hsp : spotsOfWord a w = spotsAbove a w k (w.length / 2 + 1) ++
      spotsAtGap a w k ++ spotsDownTo a w (k - 1) := by
    rw [spotsOfWord_def, ← spotsAbove_add_downTo a w (k := k) hk2]
    conv_lhs => rw [show k = (k - 1) + 1 by omega, spotsDownTo_succ]
    simp only [Nat.sub_add_cancel hk1, List.append_assoc]
  have hgap_mem : (k, b) ∈ spotsAtGap a w k := by
    have hmem' := hmem; rw [hsp, List.mem_append, List.mem_append] at hmem'
    rcases hmem' with (h | h) | h
    · exact absurd (mem_spotsAbove_fst_gt h) (Nat.lt_irrefl k)
    · exact h
    · have := mem_spotsDownTo_fst_le h; dsimp at this; omega
  have hid (l : List (ℕ × Bool)) (hs : spotsAtGap a w k = l) (t : ℕ) (ht : t < l.length)
      (heq : l[t] = (k, b)) : idx = (spotsAbove a w k (w.length / 2 + 1)).length + t := by
    subst l
    have hlt : (spotsAbove a w k (w.length / 2 + 1)).length + t < (spotsOfWord a w).length := by
      rw [hsp, List.length_append, List.length_append]; omega
    have hget : (spotsOfWord a w)[(spotsAbove a w k (w.length / 2 + 1)).length + t]'hlt =
        (k, b) := by
      simp only [hsp, List.append_assoc, List.getElem_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      rw [List.getElem_append_left ht]; exact heq
    exact (spotsOfWord_nodup a w).getElem_inj_iff.mp (hp.trans hget.symm)
  have hgap_cases : spotsAtGap a w k = [] ∨
      (∃ b₀, spotsAtGap a w k = [(k, b₀)]) ∨
      (∃ b₀ b₁, spotsAtGap a w k = [(k, b₀), (k, b₁)] ∧ b₀ ≠ b₁) := by
    rw [spotsAtGap_def]; dsimp only
    by_cases h10 : isBlockSpot10 a w k <;> by_cases h01 : isBlockSpot01 a w k <;>
      cases hb1 : bitAt a w (2 * k - 1) <;> simp [h10, h01]
  refine ⟨hk1, hk2, ?_⟩
  rcases hgap_cases with hs | ⟨b₀, hs⟩ | ⟨b₀, b₁, hs, _⟩ <;> rw [hs] at hgap_mem
  · simp at hgap_mem
  · simp only [List.mem_singleton, Prod.mk.injEq] at hgap_mem
    obtain ⟨_, rfl⟩ := hgap_mem
    exact Or.inl ⟨hs, by simpa using hid _ hs 0 (by simp) rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hgap_mem
    rcases hgap_mem with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inr (Or.inl ⟨b₁, hs, by simpa using hid _ hs 0 (by simp) rfl⟩)
    · exact Or.inr (Or.inr ⟨b₀, hs, hid _ hs 1 (by simp) rfl⟩)

private lemma insertAbove_set_eq {a : Fin 2} {w : List Bool} {mult : List ℕ}
    {idx : ℕ} (hidx : idx < (spotsOfWord a w).length)
    (hm : mult.length = (spotsOfWord a w).length)
    (val k j : ℕ) (hk : k = (spotsOfWord a w)[idx].1) :
    insertAbove a w (mult.set idx val) k j = insertAbove a w mult k j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [insertAbove_succ, insertAbove_succ]; split_ifs
    · rfl
    · have h1 : (j + 1, false) ≠ (spotsOfWord a w)[idx] := fun h ↦ by rw [← h] at hk; omega
      have h2 : (j + 1, true) ≠ (spotsOfWord a w)[idx] := fun h ↦ by rw [← h] at hk; omega
      simp [gapPairs_def, multAtSpot_set hidx hm, h1, h2, ih]

private lemma insertDownTo_set_eq {a : Fin 2} {w : List Bool} {mult : List ℕ}
    {idx : ℕ} (hidx : idx < (spotsOfWord a w).length)
    (hm : mult.length = (spotsOfWord a w).length)
    (val j : ℕ) (hj : j < (spotsOfWord a w)[idx].1) :
    insertDownTo a w (mult.set idx val) j = insertDownTo a w mult j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : (j + 1, false) ≠ (spotsOfWord a w)[idx] := fun h ↦ by rw [← h] at hj; omega
    have h2 : (j + 1, true) ≠ (spotsOfWord a w)[idx] := fun h ↦ by rw [← h] at hj; omega
    simp [insertDownTo_succ, gapPairs_def, multAtSpot_set hidx hm, h1, h2, ih (by omega)]

private lemma multAtSpot_set_fst_snd {a : Fin 2} {w : List Bool} {mult : List ℕ}
    {idx : ℕ} (hidx : idx < (spotsOfWord a w).length)
    (hm : mult.length = (spotsOfWord a w).length)
    {k : ℕ} {is01 : Bool} (hspot : (spotsOfWord a w)[idx] = (k, is01)) :
    multAtSpot a w (mult.set idx (mult[idx]'(hm ▸ hidx) + 1)) (k, false) =
      (if is01 then multAtSpot a w mult (k, false)
        else multAtSpot a w mult (k, false) + 1) ∧
    multAtSpot a w (mult.set idx (mult[idx]'(hm ▸ hidx) + 1)) (k, true) =
      (if is01 then multAtSpot a w mult (k, true) + 1
        else multAtSpot a w mult (k, true)) := by
  have hval : mult[idx]'(hm ▸ hidx) = multAtSpot a w mult (k, is01) :=
    (multAtSpot_getElem hm hidx).symm.trans (by rw [hspot])
  rw [multAtSpot_set hidx hm, multAtSpot_set hidx hm, hspot]; cases is01 <;> simp [hval]

private lemma splice_gapPairs_core (P₀ R₀ : List Bool) (a : Fin 2) (y is01 : Bool)
    (c d idx : ℕ) (hR₀ : R₀.length % 2 = 0)
    (hlast : P₀.getLast? = some y ∨ (P₀ = [] ∧ y = true ∧ is01 = false))
    (hRt : y = true → is01 = false → c = 0 → R₀.head? = some true)
    (hRf : y = false → is01 = true → d = 0 → R₀ = [] ∨ R₀.head? = some false)
    (hblk : ∀ l : ℕ, l % 2 = 0 →
      (if is01 then c = 0 ∨ y = true else d = 0 ∨ y = false) →
      (match P₀.reverse with
       | [] => (groundBit a (l + 4), groundBit a (l + 3))
       | [b] => (groundBit a (l + 4), b)
       | b₂ :: b₁ :: _ => (b₁, b₂)) ≠ (if is01 then (false, true) else (true, false)))
    (hphi : phi0 P₀ + (if !is01 then (if y = false then -1 else 1) else 0) = (idx : ℤ) + 1) :
    let blk := if is01 then [false, true] else [true, false]
    ∃ u v : List Bool,
      P₀ ++ (if y = false then repeatPair true false c ++ repeatPair false true d
        else repeatPair false true d ++ repeatPair true false c) ++ R₀ = u ++ v ∧
      P₀ ++ (if y = false then
        repeatPair true false (if is01 then c else c + 1) ++
          repeatPair false true (if is01 then d + 1 else d)
        else repeatPair false true (if is01 then d + 1 else d) ++
          repeatPair true false (if is01 then c else c + 1)) ++ R₀ = u ++ blk ++ v ∧
      v.length % 2 = 0 ∧
      (is01 = true → (u.getLast? = some true ∨ v = [] ∨ v.head? = some false) ∧
        ¬ (u.getLast? = some false ∧ v.head? = some true)) ∧
      (is01 = false → u.getLast? = some false ∨ v.head? = some true) ∧
      blockAt a (u ++ blk ++ v) (v.length / 2 + 2) ≠
        (if is01 then (false, true) else (true, false)) ∧
      (u.length : ℤ) - 2 * (numZeroOne u : ℤ) +
        (if !is01 then (if u.getLast? = some false then -1 else 1) else 0) =
        (idx : ℤ) + 1 := by
  dsimp only; cases y <;> cases is01
  · have hPgl : P₀.getLast? = some false := by
      rcases hlast with h | ⟨_, h, _⟩
      · exact h
      · simp at h
    refine ⟨P₀, repeatPair true false c ++ repeatPair false true d ++ R₀,
      by simp only [↓reduceIte, List.append_assoc],
      by simp only [↓reduceIte, Bool.false_eq_true, repeatPair_succ, List.cons_append,
        List.nil_append, List.append_assoc],
      by simp [hR₀], fun h ↦ by simp at h, fun _ ↦ Or.inl hPgl, ?_,
      by rw [phi0_eq]; simpa [hPgl] using hphi⟩
    rw [blockAt_u_blk_v (by simp [hR₀]) rfl]; exact hblk _ (by simp [hR₀]) (Or.inr rfl)
  · have hPgl : P₀.getLast? = some false := by
      rcases hlast with h | ⟨_, h, _⟩
      · exact h
      · simp at h
    have hv_opt : repeatPair false true d ++ R₀ = [] ∨
        (repeatPair false true d ++ R₀).head? = some false := by
      cases d with
      | succ _ => right; simp
      | zero => rw [repeatPair_zero, List.nil_append]; exact hRf rfl rfl rfl
    refine ⟨P₀ ++ repeatPair true false c, repeatPair false true d ++ R₀,
      by simp only [↓reduceIte, List.append_assoc],
      by simp only [↓reduceIte, repeatPair_succ, List.cons_append, List.nil_append,
        List.append_assoc],
      by simp [hR₀],
      fun _ ↦ ⟨Or.inr hv_opt, fun ⟨_, h⟩ ↦ by rcases hv_opt with hv | hv <;> simp [hv] at h⟩,
      fun h ↦ by simp at h, ?_, ?_⟩
    · rw [blockAt_u_blk_v (by simp [hR₀]) rfl]
      cases c with
      | zero => simpa using hblk _ (by simp [hR₀]) (by simp)
      | succ _ =>
        rw [repeatPair_succ_right, ← List.append_assoc, List.reverse_append]; simp
    · rw [phi0_eq]; simpa [phi0_append_repeatPair_true_false, hPgl] using hphi
  · have hPne : P₀.getLast? ≠ some false := by
      rcases hlast with h | ⟨rfl, _, _⟩
      · rw [h]; decide
      · simp
    have hgl_u : (P₀ ++ repeatPair false true d).getLast? ≠ some false := by
      cases d with
      | zero => simpa using hPne
      | succ d' =>
        rw [getLast?_append_eq_of_ne_nil (by simp), getLast?_repeatPair (Nat.succ_pos d')]
        decide
    refine ⟨P₀ ++ repeatPair false true d, repeatPair true false c ++ R₀,
      by simp only [Bool.true_eq_false, ↓reduceIte, List.append_assoc],
      by simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, repeatPair_succ,
        List.cons_append, List.nil_append, List.append_assoc],
      by simp [hR₀], fun h ↦ by simp at h, fun _ ↦ Or.inr (by
        cases c with
        | succ _ => simp
        | zero => rw [repeatPair_zero, List.nil_append]; exact hRt rfl rfl rfl), ?_, ?_⟩
    · rw [blockAt_u_blk_v (by simp [hR₀]) rfl]
      cases d with
      | zero => simpa using hblk _ (by simp [hR₀]) (by simp)
      | succ _ =>
        rw [repeatPair_succ_right, ← List.append_assoc, List.reverse_append]; simp
    · rw [phi0_eq]
      simp only [Bool.not_false, ↓reduceIte, phi0_append_repeatPair_false_true,
        ite_eq_right hgl_u]
      simpa using hphi
  · have hPgl : P₀.getLast? = some true := by
      rcases hlast with h | ⟨_, _, h⟩
      · exact h
      · simp at h
    refine ⟨P₀, repeatPair false true d ++ repeatPair true false c ++ R₀,
      by simp only [Bool.true_eq_false, ↓reduceIte, List.append_assoc],
      by simp only [Bool.true_eq_false, ↓reduceIte, repeatPair_succ, List.cons_append,
        List.nil_append, List.append_assoc],
      by simp [hR₀], fun _ ↦ ⟨Or.inl hPgl, fun ⟨h, _⟩ ↦ by simp [hPgl] at h⟩,
      fun h ↦ by simp at h, ?_, by rw [phi0_eq]; simpa using hphi⟩
    rw [blockAt_u_blk_v (by simp [hR₀]) rfl]; exact hblk _ (by simp [hR₀]) (Or.inr rfl)

theorem insertSpots_add_one {a : Fin 2} {w : List Bool}
    (hcanon : IsCanonWord a w) (hz : ZeroZeroOneOneProp w)
    {mult : List ℕ} (hm : mult.length = (spotsOfWord a w).length)
    {idx : ℕ} (hidx : idx < (spotsOfWord a w).length) :
    let blk := if (spotsOfWord a w)[idx].2 then [false, true] else [true, false]
    ∃ u v : List Bool,
      insertSpots a w mult = u ++ v ∧
      insertSpots a w (mult.set idx (mult[idx]'(hm ▸ hidx) + 1)) = u ++ blk ++ v ∧
      v.length % 2 = 0 ∧
      ((spotsOfWord a w)[idx].2 = true →
        (u.getLast? = some true ∨ v = [] ∨ v.head? = some false) ∧
          ¬ (u.getLast? = some false ∧ v.head? = some true)) ∧
      ((spotsOfWord a w)[idx].2 = false →
        u.getLast? = some false ∨ v.head? = some true) ∧
      blockAt a (u ++ blk ++ v) (v.length / 2 + 2) ≠
        (if (spotsOfWord a w)[idx].2 then (false, true) else (true, false)) ∧
      (u.length : ℤ) - 2 * (numZeroOne u : ℤ) +
        (if !(spotsOfWord a w)[idx].2 then
          (if u.getLast? = some false then -1 else 1) else 0) = (idx : ℤ) + 1 := by
  dsimp only; have hwmod := ((isCanonWord_iff a w).mp hcanon).1
  have hsp := spotsOfWord_split_at a w hidx
  rcases hspot : (spotsOfWord a w)[idx] with ⟨k, is01⟩
  rw [hspot] at hsp; dsimp only at hsp; obtain ⟨hk1, hk2, hidx_cases⟩ := hsp
  let mult' := mult.set idx (mult[idx]'(hm ▸ hidx) + 1)
  have ⟨hc_set, hd_set⟩ := multAtSpot_set_fst_snd hidx hm hspot
  have his_spot : if is01 then isBlockSpot01 a w k else isBlockSpot10 a w k :=
    (mem_spotsOfWord_iff.mp (hspot ▸ List.getElem_mem hidx)).2.2
  have hdown_eq := insertDownTo_set_eq hidx hm (mult[idx]'(hm ▸ hidx) + 1) (k - 1)
    (by rw [hspot]; omega)
  have htbl := spotsAtGap_eq_table hcanon hz hk1 hk2
  rcases eq_or_lt_of_le hk2 with rfl | hlt
  · have hdown_top : insertDownTo a w mult' (w.length / 2) =
        insertDownTo a w mult (w.length / 2) := by
      simpa only [Nat.add_sub_cancel] using hdown_eq
    rw [spotsAbove_of_le _ _ le_rfl, List.length_nil] at hidx_cases
    rw [ite_eq_right (by omega : ¬ w.length / 2 + 1 ≤ w.length / 2)] at htbl
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
    · have htop_01 := not_isBlockSpot01_zero_top hwmod
      obtain rfl : is01 = false := by cases is01 <;> [rfl; exact absurd his_spot htop_01]
      have hidx0 : idx = 0 := by
        rw [ite_eq_left rfl] at htbl
        split_ifs at htbl with hbit
        · rcases hidx_cases with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
          · exact h
          · rw [htbl] at h; simp at h
          · rw [htbl] at h; simp at h
        · rcases hidx_cases with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> rw [htbl] at h <;> simp at h
      have hb1 : bitAt 0 w (2 * (w.length / 2 + 1) - 1) = true := by
        rw [bitAt_of_gt 0 w (by simp at hwmod ⊢; omega), groundBit_pos 0 (by omega), Fin.val_zero]
        simp; omega
      have hw_hd : w.head? = some true :=
        (isBlockSpot10_zero_top_iff hwmod).mp (by simpa using his_spot)
      have hm_pos : 1 ≤ w.length / 2 := by
        cases w with | nil => simp at hw_hd | cons _ _ => simp at hwmod ⊢; omega
      have hRt : (insertDownTo 0 w mult (w.length / 2)).head? = some true := by
        rw [head?_insertDownTo_of_bitAt _ hm_pos]
        rcases w with _ | ⟨x, xs⟩; · simp at hw_hd
        · simp only [List.head?_cons, Option.some.injEq] at hw_hd; subst hw_hd
          rw [bitAt_eq_getElem! 0 _ (by omega) (by simp at hwmod ⊢; omega),
            show (true :: xs).length - 2 * ((true :: xs).length / 2) = 0 by
              simp only [List.length_cons] at hwmod ⊢; omega]
          rfl
      have hL0' : insertSpots 0 w mult =
          [] ++ gapPairs 0 w mult (w.length / 2 + 1) ++ insertDownTo 0 w mult (w.length / 2) := by
        rw [insertSpots_def]; simp
      have hL0'' : insertSpots 0 w mult' =
          [] ++ gapPairs 0 w mult' (w.length / 2 + 1) ++
            insertDownTo 0 w mult (w.length / 2) := by
        rw [insertSpots_def, hdown_top]; simp
      change ∃ u v, insertSpots 0 w mult = u ++ v ∧ insertSpots 0 w mult' = _ ∧ _
      rw [hL0', hL0'', gapPairs_def, gapPairs_def, hb1, hc_set, hd_set]; dsimp only
      refine splice_gapPairs_core [] (insertDownTo 0 w mult (w.length / 2)) 0 true false _ _ idx
        (insertDownTo_length_mod_two _ _ _ _) (Or.inr ⟨rfl, rfl, rfl⟩) (fun _ _ _ ↦ hRt)
        (fun h ↦ by simp at h) (fun l _ _ ↦ by
          rw [groundBit_pos 0 (by omega), groundBit_pos 0 (by omega)]
          simp [show (l + 4 + 0) % 2 = 0 by omega, show (l + 3 + 0) % 2 = 1 by omega])
        (by simp [phi0, hidx0])
    · have hpos : 0 < w.length := by simp at hwmod; omega
      rw [ite_eq_right (by decide)] at htbl
      have hb1 : bitAt 1 w (2 * (w.length / 2 + 1) - 1) = w[0]! := by
        rw [bitAt_eq_getElem! 1 w (by omega) (by simp at hwmod ⊢; omega),
          show w.length - (2 * (w.length / 2 + 1) - 1) = 0 by simp at hwmod ⊢; omega]
      have hL0' : insertSpots 1 w mult =
          [w[0]!] ++ gapPairs 1 w mult (w.length / 2 + 1) ++
            insertDownTo 1 w mult (w.length / 2) := by
        rw [insertSpots_def]; simp [hpos]
      have hL0'' : insertSpots 1 w mult' =
          [w[0]!] ++ gapPairs 1 w mult' (w.length / 2 + 1) ++
            insertDownTo 1 w mult (w.length / 2) := by
        rw [insertSpots_def, hdown_top]; simp [hpos]
      have hb2_idx : phi0 [w[0]!] + (if !is01 then (if w[0]! = false then -1 else 1) else 0) =
          (idx : ℤ) + 1 := by
        cases h01 : is01 <;> simp only [h01] at his_spot hidx_cases
        · have htop := (isBlockSpot10_one_top_iff hwmod).mp (by simpa using his_spot)
          have hb2 : bitAt 1 w (2 * (w.length / 2)) = true := by
            rw [bitAt_eq_getElem! 1 w (by omega) (by omega)]
            simp [show w.length - 2 * (w.length / 2) = 1 by omega, htop.2.2]
          rw [hb2] at htbl; simp only [↓reduceIte] at htbl
          have hidx1 : idx = 1 := by
            rcases hidx_cases with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, hidx⟩
            · rw [htbl] at h; simp at h
            · rw [htbl] at h; simp at h
            · exact hidx
          simp [phi0, htop.2.1, hidx1]
        · have hidx0 : idx = 0 := by
            split_ifs at htbl <;> rcases hidx_cases with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩
            · exact h
            · exact h
            · rw [htbl] at h; simp at h
            · exact h
            · exact h
            · rw [htbl] at h; simp at h
          simp [phi0, hidx0]
      change ∃ u v, insertSpots 1 w mult = u ++ v ∧ insertSpots 1 w mult' = _ ∧ _
      rw [hL0', hL0'', gapPairs_def, gapPairs_def, hb1, hc_set, hd_set]; dsimp only
      refine splice_gapPairs_core [w[0]!] (insertDownTo 1 w mult (w.length / 2)) 1 w[0]! is01
        _ _ idx (insertDownTo_length_mod_two _ _ _ _) (Or.inl (by simp)) ?_ ?_ ?_ hb2_idx
      · intro _ h01 _
        have htop := (isBlockSpot10_one_top_iff hwmod).mp (by simpa [h01] using his_spot)
        have hm1 : 1 ≤ w.length / 2 := by omega
        rw [head?_insertDownTo_of_bitAt _ hm1, bitAt_eq_getElem! 1 w (by omega) (by omega),
          show w.length - 2 * (w.length / 2) = 1 by omega, htop.2.2]
      · intro hw0 _ _
        rcases Nat.eq_zero_or_pos (w.length / 2) with hm0 | hm1
        · exact Or.inl (by rw [hm0, insertDownTo_zero])
        · right; rcases w with _ | ⟨x, _ | ⟨y, u⟩⟩; · simp at hpos
          · simp at hm1
          · simp only [List.getElem!_cons_zero] at hw0
            have hy : y = false := by
              cases y <;> [rfl; exact absurd ⟨u, hw0 ▸ rfl⟩ ((isCanonWord_iff 1 _).mp hcanon).2]
            rw [head?_insertDownTo_of_bitAt _ hm1,
              bitAt_eq_getElem! 1 _ (by omega) (by simp at hwmod ⊢; omega),
              show (x :: y :: u).length - 2 * ((x :: y :: u).length / 2) = 1 by
                simp at hwmod ⊢; omega, hy]
            rfl
      · intro l _ _
        rw [List.reverse_singleton, groundBit_pos 1 (by omega), Fin.val_one,
          show (l + 4 + 1) % 2 = 1 by omega]; dsimp only
        cases h01 : is01
        · have htop := (isBlockSpot10_one_top_iff hwmod).mp (by simpa [h01] using his_spot)
          simp [htop.2.1]
        · simp
  · have hkm : k ≤ w.length / 2 := Nat.lt_succ_iff.mp hlt
    rw [ite_eq_left hkm] at htbl
    let P := prefBelow a w mult k; let x := bitAt a w (2 * k); let y := bitAt a w (2 * k - 1)
    let z := bitAt a w (2 * k - 2)
    have hP_eq : prefBelow a w mult' k = P := by
      dsimp only [mult']; simp only [P, prefBelow_def]
      have hgap_top : gapPairs a w (mult.set idx (mult[idx]'(hm ▸ hidx) + 1)) (w.length / 2 + 1) =
          gapPairs a w mult (w.length / 2 + 1) := by
        have h1 : (w.length / 2 + 1, false) ≠ (spotsOfWord a w)[idx] := by
          rw [hspot]; intro h; simp at h; omega
        have h2 : (w.length / 2 + 1, true) ≠ (spotsOfWord a w)[idx] := by
          rw [hspot]; intro h; simp at h; omega
        simp [gapPairs_def, multAtSpot_set hidx hm, h1, h2]
      rw [hgap_top, insertAbove_set_eq hidx hm _ k (w.length / 2) (by rw [hspot])]
    have hk_eq (ms : List ℕ) : insertDownTo a w ms k =
        [x, y] ++ gapPairs a w ms k ++ insertDownTo a w ms (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, insertDownTo_succ]
      simp [show k - 1 + 1 = k by omega, x, y]
    have hs1 : insertSpots a w mult =
        (P ++ [x, y]) ++ gapPairs a w mult k ++ insertDownTo a w mult (k - 1) := by
      rw [insertSpots_split a w mult hkm, hk_eq]; simp only [P, List.append_assoc]
    have hs2 : insertSpots a w mult' =
        (P ++ [x, y]) ++ gapPairs a w mult' k ++ insertDownTo a w mult (k - 1) := by
      rw [insertSpots_split a w mult' hkm, hP_eq, hk_eq, hdown_eq]; simp only [P, List.append_assoc]
    have hinv := prefBelow_invariant hcanon hz mult k hkm
    have hz_head : (insertDownTo a w mult (k - 1) = [] ∧ k = 1) ∨
        ((insertDownTo a w mult (k - 1)).head? = some z ∧ 2 ≤ k) := by
      rcases eq_or_lt_of_le hk1 with rfl | hk2'
      · exact Or.inl ⟨by simp, rfl⟩
      · exact Or.inr ⟨by rw [head?_insertDownTo_of_bitAt _ (by omega),
          show 2 * (k - 1) = 2 * k - 2 by omega], hk2'⟩
    have hphi : phi0 (P ++ [x, y]) + (if !is01 then (if y = false then -1 else 1) else 0) =
        (idx : ℤ) + 1 := by
      rw [show P ++ [x, y] = (P ++ [x]) ++ [y] by simp [List.append_assoc], phi0_append, hinv,
        show phi0 [y] = 1 by simp [phi0], boundary01,
        List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton, List.head?_singleton]
      simp only [Option.some.injEq]
      cases hy : bitAt a w (2 * k - 1) <;> cases h01 : is01
      · simp only [h01] at hidx_cases
        have h10 := (isBlockSpot10_def a w k).mp (by simpa [h01] using his_spot)
        have hx : bitAt a w (2 * k) = false := by
          rw [blockAt_def] at h10
          cases hx' : bitAt a w (2 * k) <;> [rfl; exact absurd (Prod.ext hx' hy) h10.2.1]
        dsimp only [x, y, z] at htbl ⊢; simp only [hx, hy] at htbl ⊢
        cases hz' : bitAt a w (2 * k - 2) <;> simp only [hz'] at htbl <;>
          (rcases hidx_cases with ⟨h, hidx_eq⟩ | ⟨_, h, hidx_eq⟩ | ⟨_, h, hidx_eq⟩ <;>
            rw [htbl] at h <;> simp at h) <;> simp <;> omega
      · simp only [h01] at hidx_cases
        have h01_sp := (isBlockSpot01_def a w k).mp (by simpa [h01] using his_spot)
        have hz' : bitAt a w (2 * k - 2) = false := by
          rcases h01_sp.2.2 with h | h <;> [exact absurd h (by rw [hy]; decide); exact h]
        dsimp only [x, y, z] at htbl ⊢; simp only [hz'] at htbl; simp only [hy]
        cases hx : bitAt a w (2 * k) <;> simp only [hx] at htbl ⊢ <;>
          (rcases hidx_cases with ⟨h, hidx_eq⟩ | ⟨_, h, hidx_eq⟩ | ⟨_, h, hidx_eq⟩ <;>
            rw [htbl] at h <;> simp at h) <;> simp <;> omega
      · simp only [h01] at hidx_cases
        have h10 := (isBlockSpot10_def a w k).mp (by simpa [h01] using his_spot)
        have hz' : bitAt a w (2 * k - 2) = true := by
          rcases h10.2.2 with h | h <;> [exact absurd h (by rw [hy]; decide); exact h]
        dsimp only [x, y, z] at htbl ⊢; simp only [hz'] at htbl; simp only [hy]
        cases hx : bitAt a w (2 * k) <;> simp only [hx] at htbl ⊢ <;>
          (rcases hidx_cases with ⟨h, hidx_eq⟩ | ⟨_, h, hidx_eq⟩ | ⟨_, h, hidx_eq⟩ <;>
            rw [htbl] at h <;> simp at h) <;> simp <;> omega
      · simp only [h01] at hidx_cases
        have h01_sp := (isBlockSpot01_def a w k).mp (by simpa [h01] using his_spot)
        have hx : bitAt a w (2 * k) = true := by
          rw [blockAt_def] at h01_sp
          cases hx' : bitAt a w (2 * k) <;> [exact absurd (Prod.ext hx' hy) h01_sp.2.1; rfl]
        dsimp only [x, y, z] at htbl ⊢; simp only [hx, hy] at htbl ⊢
        cases hz' : bitAt a w (2 * k - 2) <;> simp only [hz'] at htbl <;>
          (rcases hidx_cases with ⟨h, hidx_eq⟩ | ⟨_, h, hidx_eq⟩ | ⟨_, h, hidx_eq⟩ <;>
            rw [htbl] at h <;> simp at h) <;> simp <;> omega
    change ∃ u v, insertSpots a w mult = u ++ v ∧ insertSpots a w mult' = _ ∧ _
    rw [hs1, hs2, gapPairs_def, gapPairs_def, hc_set, hd_set]; dsimp only
    refine splice_gapPairs_core (P ++ [x, y]) (insertDownTo a w mult (k - 1)) a y is01
      _ _ idx (insertDownTo_length_mod_two _ _ _ _) (Or.inl (by simp)) ?_ ?_ ?_ hphi
    · intro hy h01 _
      have h10 := (isBlockSpot10_def a w k).mp (by simpa [h01] using his_spot)
      have hz' : z = true := by
        dsimp only [y] at hy
        rcases h10.2.2 with h | h <;> [exact absurd h (by rw [hy]; decide); exact h]
      rcases hz_head with ⟨_, rfl⟩ | ⟨hhd, _⟩
      · simp [z] at hz'
      · exact hz' ▸ hhd
    · intro hy h01 _
      have h01_sp := (isBlockSpot01_def a w k).mp (by simpa [h01] using his_spot)
      have hz' : z = false := by
        dsimp only [y] at hy
        rcases h01_sp.2.2 with h | h <;> [exact absurd h (by rw [hy]; decide); exact h]
      rcases hz_head with ⟨hnil, _⟩ | ⟨hhd, _⟩
      · exact Or.inl hnil
      · exact Or.inr (hz' ▸ hhd)
    · intro l _ _
      rw [List.reverse_append]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      cases h01 : is01 <;> simp only [h01] at his_spot ⊢
      · change (x, y) ≠ (true, false); dsimp only [x, y]; rw [← blockAt_def]
        exact ((isBlockSpot10_def a w k).mp (by simpa using his_spot)).2.1
      · change (x, y) ≠ (false, true); dsimp only [x, y]; rw [← blockAt_def]
        exact ((isBlockSpot01_def a w k).mp (by simpa using his_spot)).2.1

theorem leftEnergyWord_insertSpots_add_one {a : Fin 2} {w : List Bool}
    (hcanon : IsCanonWord a w) (hz : ZeroZeroOneOneProp w)
    {mult : List ℕ} (hm : mult.length = (spotsOfWord a w).length)
    {idx : ℕ} (hidx : idx < (spotsOfWord a w).length) :
    leftEnergyWord a (insertSpots a w (mult.set idx (mult[idx]'(hm ▸ hidx) + 1))) =
      leftEnergyWord a (insertSpots a w mult) + ((idx : ℤ) + 1) := by
  obtain ⟨u, v, huv, huv', _, h01, h10, _, he⟩ := insertSpots_add_one hcanon hz hm hidx
  have hmod : (u ++ v).length % 2 = a.val := by
    rw [← huv]; exact insertSpots_length_mod_two ((isCanonWord_iff a w).mp hcanon).1 mult
  rw [huv', huv]; cases his01 : (spotsOfWord a w)[idx].2 <;> simp only [his01] at huv' he
  · have hsp := leftEnergyWord_splice_10 a u v hmod
    have hzero : (v.length : ℤ) * (if u.getLast? = some false then 0 else 1) *
        (if v.head? = some true then 0 else 1) = 0 := by rcases h10 his01 with h | h <;> simp [h]
    change leftEnergyWord a (u ++ [true, false] ++ v) = _; rw [hzero, add_zero] at hsp
    simp only [Bool.not_false, ↓reduceIte] at he; rw [phi0_eq] at he; omega
  · have hsp := leftEnergyWord_splice_01 a u v hmod
    have hb0 : boundary01 u v = 0 := by simp [boundary01, (h01 his01).2]
    change leftEnergyWord a (u ++ [false, true] ++ v) = _
    rw [hb0, Nat.cast_zero, mul_zero, add_zero] at hsp
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero] at he
    rw [phi0_eq] at he; omega

private lemma sum_weighted_set_add_one (l : List ℕ) {i : ℕ} (hi : i < l.length) (hpos : 0 < l[i]) :
    (∑ j : Fin l.length, ((j.1 + 1 : ℕ) : ℤ) * (l[j.1] : ℤ)) =
      (∑ j : Fin (l.set i (l[i] - 1)).length,
        ((j.1 + 1 : ℕ) : ℤ) * ((l.set i (l[i] - 1))[j.1] : ℤ)) + ((i : ℤ) + 1) := by
  have hconv : (∑ j : Fin (l.set i (l[i] - 1)).length,
      ((j.1 + 1 : ℕ) : ℤ) * ((l.set i (l[i] - 1))[j.1] : ℤ)) =
      ∑ j : Fin l.length, ((j.1 + 1 : ℕ) : ℤ) * ((l.set i (l[i] - 1))[j.1]! : ℤ) :=
    Fintype.sum_equiv (finCongr List.length_set)
      (fun j ↦ ((j.1 + 1 : ℕ) : ℤ) * ((l.set i (l[i] - 1))[j.1] : ℤ))
      (fun j ↦ ((j.1 + 1 : ℕ) : ℤ) * ((l.set i (l[i] - 1))[j.1]! : ℤ))
      fun j ↦ by simp [getElem!_pos (l.set i (l[i] - 1)) j.1 (by simpa using j.isLt)]
  rw [hconv]
  let f₀ : Fin l.length → ℤ :=
    fun j ↦ ((j.1 + 1 : ℕ) : ℤ) * ((l.set i (l[i] - 1))[j.1]! : ℤ)
  let f₁ : Fin l.length → ℤ := fun j ↦ ((j.1 + 1 : ℕ) : ℤ) * (l[j.1] : ℤ)
  change ∑ j : Fin l.length, f₁ j = (∑ j : Fin l.length, f₀ j) + ((i : ℤ) + 1)
  rw [← Finset.add_sum_erase _ f₁ (Finset.mem_univ ⟨i, hi⟩),
    ← Finset.add_sum_erase _ f₀ (Finset.mem_univ ⟨i, hi⟩)]
  have hrest : ∑ j ∈ Finset.univ.erase ⟨i, hi⟩, f₁ j =
      ∑ j ∈ Finset.univ.erase ⟨i, hi⟩, f₀ j := Finset.sum_congr rfl fun j hj ↦ by
    have hne : i ≠ j.1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h.symm)
    simp [f₀, f₁, List.getElem_set_ne hne]
  rw [hrest]
  simp [f₀, f₁, Int.ofNat_sub hpos]
  ring

private lemma sum_set_sub_one : ∀ (l : List ℕ) {i : ℕ} (hi : i < l.length) (_ : 0 < l[i]),
    (l.set i (l[i] - 1)).sum + 1 = l.sum
  | [], _, hi, _ => by simp at hi
  | x :: xs, 0, _, hp => by simp at hp ⊢; omega
  | x :: xs, i + 1, hi, hp => by
    simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ] at hp ⊢
    have := sum_set_sub_one xs (by simp at hi; omega) hp; omega

theorem leftEnergyWord_insertSpots {a : Fin 2} {w : List Bool}
    (hcanon : IsCanonWord a w) (hz : ZeroZeroOneOneProp w)
    {mult : List ℕ} (hm : mult.length = (spotsOfWord a w).length) :
    leftEnergyWord a (insertSpots a w mult) =
      leftEnergyWord a w + ∑ i : Fin mult.length, ((i.1 + 1 : ℕ) : ℤ) * (mult[i.1] : ℤ) := by
  induction hs : mult.sum using Nat.strong_induction_on generalizing mult with
  | ind S ih =>
    rcases Nat.eq_zero_or_pos S with rfl | hS
    · have hzero : ∀ i (hi : i < mult.length), mult[i] = 0 := fun i hi ↦ by
        by_contra hne; have := List.le_sum_of_mem (List.getElem_mem hi); omega
      have hrep : mult = List.replicate (spotsOfWord a w).length 0 :=
        List.ext_getElem (by simp [hm]) fun i hi _ ↦ by simp [hzero i (by simpa [hm] using hi)]
      have hins : insertSpots a w mult = w := by
        rw [hrep]; exact insertSpots_zero ((isCanonWord_iff a w).mp hcanon).1
      rw [hins, Finset.sum_eq_zero (fun i _ ↦ by simp [hzero i.1 i.2]), add_zero]
    · have hex : ∃ idx : Fin mult.length, 0 < mult[idx.1] := by
        by_contra! hall
        have h0 : mult.sum = 0 := List.sum_eq_zero fun x hx ↦ by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact Nat.le_zero.mp (hall ⟨i, hi⟩)
        omega
      obtain ⟨idx, hidx_pos⟩ := hex
      let mult₀ := mult.set idx.1 (mult[idx.1] - 1)
      have hm₀ : mult₀.length = (spotsOfWord a w).length := by simp [mult₀, hm]
      have hsum_lt : mult₀.sum < S := by
        have := sum_set_sub_one mult idx.2 hidx_pos
        change mult₀.sum + 1 = mult.sum at this; omega
      have hmult_eq : mult = mult₀.set idx.1 (mult₀[idx.1]'(by simp [mult₀, idx.2]) + 1) := by
        refine List.ext_getElem (by simp [mult₀]) fun j hj _ ↦ ?_
        by_cases hij : idx.1 = j
        · subst hij; simp [mult₀]; omega
        · simp [mult₀, List.getElem_set_ne hij]
      have hstep := leftEnergyWord_insertSpots_add_one hcanon hz hm₀
        (show idx.1 < (spotsOfWord a w).length from hm ▸ idx.2)
      rw [← hmult_eq] at hstep
      rw [hstep, ih mult₀.sum hsum_lt hm₀ rfl, sum_weighted_set_add_one mult idx.2 hidx_pos]
      dsimp only [mult₀]; omega

theorem leftEnergy_ofWord_insertSpots {a : Fin 2} {w : List Bool}
    (hcanon : IsCanonWord a w) (hz : ZeroZeroOneOneProp w)
    {mult : List ℕ} (hm : mult.length = (spotsOfWord a w).length) :
    (leftEnergy (ofWord a (insertSpots a w mult)
      (insertSpots_length_mod_two ((isCanonWord_iff a w).mp hcanon).1 mult)) : ℤ) =
      leftEnergyWord a w + ∑ i : Fin mult.length, ((i.1 + 1 : ℕ) : ℤ) * (mult[i.1] : ℤ) := by
  rw [coe_leftEnergy, leftEnergyInt_ofWord, leftEnergyWord_insertSpots hcanon hz hm]

end Papers.arxiv_2605_30806
