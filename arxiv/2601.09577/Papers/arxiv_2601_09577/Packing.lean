module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MD Nazmul Alam Shanto, Md. Tanzeem Rahat,
   Md. Manzurul Hasan, "Permutation Matching Under Parikh Budgets: Linear-Time Detection,
   Packing, and Disjoint Selection", arXiv:2601.09577, https://arxiv.org/abs/2601.09577.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09577.PermMatch

import Mathlib.Data.Finset.Max

/-!
# Non-overlapping Permutation Occurrences as Interval Packing

This module formalizes Section 5 (`sec:packing`, `main.tex:567-692`) of Shanto, Rahat, and Hasan,
*Permutation Matching Under Parikh Budgets: Linear-Time Detection, Packing, and Disjoint Selection*
(`arXiv:2601.09577`).

## Main definitions

* `Papers.arxiv_2601_09577.greedyScanAux`: the left-to-right greedy interval-packing loop of
  Algorithm 3 (`alg:packing`, `main.tex:602-609`), advancing by `m` when a match is selected and by
  `1` otherwise.
* `Papers.arxiv_2601_09577.greedyPackingList` and `greedyPacking`: Algorithm 3 computing a
  maximum-cardinality set of pairwise disjoint permutation match intervals.
* `Papers.arxiv_2601_09577.greedyStreamAux`: online streaming formulation tracking the next
  allowed start index `nextAllowed` over a strictly increasing list of match positions.

## Main results

* `greedyScanAux_card_ge`: the exchange-argument optimality lemma for equal-length interval
  packing (`main.tex:619-639`).
* `greedyPacking_subset_matchSet`, `greedyPacking_nonOverlapping`, and `greedyPacking_optimal`
  (Theorem 5, `thm:packing-opt`, `main.tex:614-617`): Algorithm 3 outputs a maximum-cardinality
  non-overlapping subset of `matchSet T P`.
* `greedyPacking_isGreatest`: `IsGreatest` formulation of Theorem 5.
* `greedyStream_eq_greedyScanAux`: proves that online streaming greedy selection produces the exact
  same output list as Algorithm 3's index scan (used by `WordRAM.Packing` for Theorem 6).
-/

public section

namespace Papers.arxiv_2601_09577

section GreedyScan

/-- Left-to-right greedy scan (`main.tex:602-609`): given interval length `m`, upper bound `bound`,
match set `M`, and current start index `i`, selects `i` and jumps to `i + m` when `i ∈ M`, and
otherwise advances to `i + 1`. -/
def greedyScanAux (m bound : ℕ) (M : Finset ℕ) (i : ℕ) : List ℕ :=
  if h : i ≤ bound ∧ 0 < m then
    if i ∈ M then
      i :: greedyScanAux m bound M (i + m)
    else
      greedyScanAux m bound M (i + 1)
  else
    []
termination_by bound + 1 - i
decreasing_by all_goals omega

theorem greedyScanAux_eq_nil_of_gt {m bound : ℕ} {M : Finset ℕ} {i : ℕ} (hi : bound < i) :
    greedyScanAux m bound M i = [] := by
  rw [greedyScanAux, dite_eq_right (by omega)]

theorem greedyScanAux_step_mem {m bound : ℕ} {M : Finset ℕ} {i : ℕ}
    (hi : i ≤ bound) (hm : 0 < m) (hM : i ∈ M) :
    greedyScanAux m bound M i = i :: greedyScanAux m bound M (i + m) := by
  rw [greedyScanAux, dite_eq_left ⟨hi, hm⟩, ite_eq_left hM]

theorem greedyScanAux_step_notMem {m bound : ℕ} {M : Finset ℕ} {i : ℕ}
    (hi : i ≤ bound) (hm : 0 < m) (hM : i ∉ M) :
    greedyScanAux m bound M i = greedyScanAux m bound M (i + 1) := by
  rw [greedyScanAux, dite_eq_left ⟨hi, hm⟩, ite_eq_right hM]

/-- Every index selected by `greedyScanAux m bound M i` lies in `M ∩ [i, bound]`. -/
theorem mem_greedyScanAux_bounds {m bound : ℕ} {M : Finset ℕ} {i x : ℕ}
    (hx : x ∈ greedyScanAux m bound M i) :
    x ∈ M ∧ i ≤ x ∧ x ≤ bound := by
  suffices ∀ d i, bound + 1 - i = d → x ∈ greedyScanAux m bound M i →
      x ∈ M ∧ i ≤ x ∧ x ≤ bound from
    this (bound + 1 - i) i rfl hx
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i hd hxi
    rw [greedyScanAux] at hxi
    split_ifs at hxi with hcond hiM
    · simp only [List.mem_cons] at hxi
      rcases hxi with rfl | htail
      · exact ⟨hiM, le_rfl, hcond.1⟩
      · obtain ⟨hxM, hxi', hxb⟩ := ih (bound + 1 - (i + m)) (by omega) (i + m) rfl htail
        exact ⟨hxM, by omega, hxb⟩
    · obtain ⟨hxM, hxi', hxb⟩ := ih (bound + 1 - (i + 1)) (by omega) (i + 1) rfl hxi
      exact ⟨hxM, by omega, hxb⟩
    · simp at hxi

/-- The indices emitted by `greedyScanAux` are pairwise separated by at least `m`. -/
theorem pairwise_sep_greedyScanAux (m bound : ℕ) (M : Finset ℕ) (i : ℕ) :
    (greedyScanAux m bound M i).Pairwise (fun a b ↦ a + m ≤ b) := by
  suffices ∀ d i, bound + 1 - i = d →
      (greedyScanAux m bound M i).Pairwise (fun a b ↦ a + m ≤ b) from
    this (bound + 1 - i) i rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i hd
    rw [greedyScanAux]
    split_ifs with hcond hiM
    · rw [List.pairwise_cons]
      refine ⟨fun b hb ↦ (mem_greedyScanAux_bounds hb).2.1,
        ih (bound + 1 - (i + m)) (by omega) (i + m) rfl⟩
    · exact ih (bound + 1 - (i + 1)) (by omega) (i + 1) rfl
    · simp

/-- For `m > 0`, the indices emitted by `greedyScanAux` are strictly increasing. -/
theorem pairwise_lt_greedyScanAux {m : ℕ} (hm : 0 < m) (bound : ℕ) (M : Finset ℕ) (i : ℕ) :
    (greedyScanAux m bound M i).Pairwise (· < ·) :=
  (pairwise_sep_greedyScanAux m bound M i).imp fun hab ↦ by omega

theorem nodup_greedyScanAux {m : ℕ} (hm : 0 < m) (bound : ℕ) (M : Finset ℕ) (i : ℕ) :
    (greedyScanAux m bound M i).Nodup :=
  (pairwise_lt_greedyScanAux hm bound M i).imp ne_of_lt

private theorem sep_of_pairwise_sep {m : ℕ} (hm : 0 < m) :
    ∀ {L : List ℕ}, L.Pairwise (fun a b ↦ a + m ≤ b) →
      ∀ a ∈ L, ∀ b ∈ L, a < b → a + m ≤ b
  | [], _, _, ha, _, _, _ => absurd ha (List.not_mem_nil)
  | x :: xs, hpair, a, ha, b, hb, hab => by
    rw [List.pairwise_cons] at hpair
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · omega
      · exact hpair.1 b hb'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · have := hpair.1 a ha'
        omega
      · exact sep_of_pairwise_sep hm hpair.2 a ha' b hb' hab

/-- The greedy scan output is non-overlapping (pairwise disjoint length-`m` intervals). -/
theorem isNonOverlapping_greedyScanAux {m : ℕ} (hm : 0 < m) (bound : ℕ) (M : Finset ℕ) (i : ℕ) :
    IsNonOverlapping m (greedyScanAux m bound M i).toFinset := by
  rw [isNonOverlapping_iff hm]
  intro a ha b hb hab
  rw [List.mem_toFinset] at ha hb
  exact sep_of_pairwise_sep hm (pairwise_sep_greedyScanAux m bound M i) a ha b hb hab

/-- Helper: if `j ∈ M` with `i ≤ j ≤ bound`, then `greedyScanAux m bound M i` selects some
leftmost index `i₁ ∈ M` with `i ≤ i₁ ≤ j` and continues from `i₁ + m`. -/
private theorem greedyScanAux_first_choice {m bound : ℕ} (hm : 0 < m) (M : Finset ℕ) :
    ∀ {i j : ℕ}, i ≤ j → j ≤ bound → j ∈ M →
      ∃ i₁, i ≤ i₁ ∧ i₁ ≤ j ∧ i₁ ∈ M ∧
        greedyScanAux m bound M i = i₁ :: greedyScanAux m bound M (i₁ + m) := by
  intro i j hij hjb hjM
  induction hgap : j - i generalizing i with
  | zero =>
    have heq : i = j := by omega
    subst heq
    refine ⟨i, le_rfl, le_rfl, hjM, ?_⟩
    rw [greedyScanAux, dite_eq_left (⟨hjb, hm⟩ : i ≤ bound ∧ 0 < m), ite_eq_left hjM]
  | succ d ih =>
    have hcond : i ≤ bound ∧ 0 < m := ⟨by omega, hm⟩
    by_cases hiM : i ∈ M
    · refine ⟨i, le_rfl, hij, hiM, ?_⟩
      rw [greedyScanAux, dite_eq_left hcond, ite_eq_left hiM]
    · obtain ⟨i₁, hi1, hi1j, hi1M, heq⟩ := ih (i := i + 1) (by omega) (by omega)
      refine ⟨i₁, by omega, hi1j, hi1M, ?_⟩
      rw [greedyScanAux, dite_eq_left hcond, ite_eq_right hiM, heq]

/-- **Exchange-argument optimality lemma** (`main.tex:619-639`): for any equal-length interval
length `m > 0`, any match set `M`, and any non-overlapping subset `S ⊆ M ∩ [i, bound]`, the greedy
scan from `i` selects at least `|S|` intervals. -/
theorem greedyScanAux_card_ge {m bound : ℕ} (hm : 0 < m) (M : Finset ℕ) :
    ∀ (i : ℕ) (S : Finset ℕ),
      S ⊆ M →
      (∀ x ∈ S, i ≤ x ∧ x ≤ bound) →
      IsNonOverlapping m S →
      S.card ≤ (greedyScanAux m bound M i).length := by
  intro i S
  induction hcard : S.card generalizing i S with
  | zero =>
    intro _ _ _
    exact Nat.zero_le _
  | succ k ih =>
    intro hSM hSbounds hSno
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let j₁ := S.min' hSne
    have hj₁_mem : j₁ ∈ S := Finset.min'_mem S hSne
    have hj₁_bounds := hSbounds j₁ hj₁_mem
    obtain ⟨i₁, hi₁_ge, hi₁_le, _, hgreedy⟩ :=
      greedyScanAux_first_choice hm M hj₁_bounds.1 hj₁_bounds.2 (hSM hj₁_mem)
    let S' := S.erase j₁
    have hS'_card : S'.card = k := by
      rw [Finset.card_erase_of_mem hj₁_mem, hcard]
      omega
    have hS'_sub : S' ⊆ M := (Finset.erase_subset j₁ S).trans hSM
    have hS'_bounds : ∀ x ∈ S', i₁ + m ≤ x ∧ x ≤ bound := by
      intro x hx
      have hxS : x ∈ S := Finset.mem_of_mem_erase hx
      have hne : x ≠ j₁ := Finset.ne_of_mem_erase hx
      have hj₁_le_x : j₁ ≤ x := Finset.min'_le S x hxS
      have hj₁_lt_x : j₁ < x := lt_of_le_of_ne hj₁_le_x hne.symm
      have hsep : j₁ + m ≤ x := (isNonOverlapping_iff hm S).mp hSno j₁ hj₁_mem x hxS hj₁_lt_x
      exact ⟨by omega, (hSbounds x hxS).2⟩
    have hS'_no : IsNonOverlapping m S' := by
      rw [isNonOverlapping_iff hm]
      intro a ha b hb hab
      exact (isNonOverlapping_iff hm S).mp hSno a (Finset.mem_of_mem_erase ha)
        b (Finset.mem_of_mem_erase hb) hab
    have hih := ih (i₁ + m) S' hS'_card hS'_sub hS'_bounds hS'_no
    rw [hgreedy, List.length_cons]
    omega

/-- Online streaming greedy selection over a sorted list of match indices, tracking the next
allowed start index `nextAllowed`. -/
def greedyStreamAux (m : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | nextAllowed, x :: xs =>
    if nextAllowed ≤ x then
      x :: greedyStreamAux m (x + m) xs
    else
      greedyStreamAux m nextAllowed xs

@[simp]
theorem greedyStreamAux_nil (m nextAllowed : ℕ) :
    greedyStreamAux m nextAllowed [] = [] := by rfl

theorem greedyStreamAux_cons (m nextAllowed x : ℕ) (xs : List ℕ) :
    greedyStreamAux m nextAllowed (x :: xs) =
      if nextAllowed ≤ x then x :: greedyStreamAux m (x + m) xs
      else greedyStreamAux m nextAllowed xs := by rfl

/-- Streaming greedy selection over any strictly increasing list `L` enumerating `M ∩ [0, bound]`
produces the exact same list as `greedyScanAux m bound M i`. -/
theorem greedyStreamAux_eq_greedyScanAux {m bound : ℕ} (hm : 0 < m) (M : Finset ℕ) :
    ∀ (L : List ℕ) (i : ℕ),
      L.Pairwise (· < ·) →
      (∀ x, x ∈ L ↔ x ∈ M ∧ i ≤ x ∧ x ≤ bound) →
      greedyStreamAux m i L = greedyScanAux m bound M i := by
  intro L
  induction L with
  | nil =>
    intro i _ hmem
    have hEmpty : ∀ x ∈ M, ¬(i ≤ x ∧ x ≤ bound) := by
      intro x hxM hxb
      exact List.not_mem_nil ((hmem x).mpr ⟨hxM, hxb⟩)
    -- Show `greedyScanAux m bound M i = []` since no element of `M` lies in `[i, bound]`.
    cases h : greedyScanAux m bound M i with
    | nil => rfl
    | cons a as =>
      have ha : a ∈ greedyScanAux m bound M i := by simp [h]
      obtain ⟨haM, hai, hab⟩ := mem_greedyScanAux_bounds ha
      exact absurd ⟨hai, hab⟩ (hEmpty a haM)
  | cons x xs ih =>
    intro i hpair hmem
    rw [List.pairwise_cons] at hpair
    obtain ⟨hx_lt, hxs_pair⟩ := hpair
    have hx_props := (hmem x).mp (List.mem_cons_self ..)
    have hfirst : greedyScanAux m bound M i = x :: greedyScanAux m bound M (x + m) := by
      obtain ⟨i₁, hi1, hi1x, hi1M, heq⟩ :=
        greedyScanAux_first_choice hm M hx_props.2.1 hx_props.2.2 hx_props.1
      have hi1_in_L : i₁ ∈ x :: xs := (hmem i₁).mpr ⟨hi1M, hi1, by omega⟩
      have hi1_eq : i₁ = x := by
        rcases List.mem_cons.mp hi1_in_L with h1 | h2
        · exact h1
        · have := hx_lt i₁ h2
          omega
      subst hi1_eq
      exact heq
    rw [greedyStreamAux, ite_eq_left hx_props.2.1, hfirst]
    congr 1
    -- Drop elements of `xs` that are `< x + m` inside `greedyStreamAux m (x + m) xs`.
    have hdrop : ∀ (ys : List ℕ) (t : ℕ),
        ys.Pairwise (· < ·) →
        (∀ y ∈ ys, y ∈ M ∧ y ≤ bound) →
        (∀ z, z ∈ M → t ≤ z → z ≤ bound → z ∈ ys) →
        greedyStreamAux m t ys = greedyScanAux m bound M t := by
      intro ys
      induction ys with
      | nil =>
        intro t _ _ hcov
        cases h : greedyScanAux m bound M t with
        | nil => rfl
        | cons a as =>
          have ha : a ∈ greedyScanAux m bound M t := by simp [h]
          obtain ⟨haM, hat, hab⟩ := mem_greedyScanAux_bounds ha
          exact absurd (hcov a haM hat hab) List.not_mem_nil
      | cons y ys' ihys =>
        intro t hpy hsub hcov
        rw [List.pairwise_cons] at hpy
        by_cases hty : t ≤ y
        · have hmem' : ∀ z, z ∈ y :: ys' ↔ z ∈ M ∧ t ≤ z ∧ z ≤ bound := by
            intro z
            constructor
            · intro hz
              have hzb := hsub z hz
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact ⟨hzb.1, hty, hzb.2⟩
              · have := hpy.1 z hz'
                exact ⟨hzb.1, by omega, hzb.2⟩
            · rintro ⟨hzM, hzt, hzb⟩
              exact hcov z hzM hzt hzb
          -- Here we need `ih` or direct step; repeat the exact cons step!
          have hy_props := (hmem' y).mp (List.mem_cons_self ..)
          have hfirst' : greedyScanAux m bound M t = y :: greedyScanAux m bound M (y + m) := by
            obtain ⟨i₁, hi1, hi1y, hi1M, heq⟩ :=
              greedyScanAux_first_choice hm M hy_props.2.1 hy_props.2.2 hy_props.1
            have hi1_in : i₁ ∈ y :: ys' := (hmem' i₁).mpr ⟨hi1M, hi1, by omega⟩
            have hi1_eq : i₁ = y := by
              rcases List.mem_cons.mp hi1_in with h1 | h2
              · exact h1
              · have := hpy.1 i₁ h2
                omega
            subst hi1_eq
            exact heq
          rw [greedyStreamAux, ite_eq_left hty, hfirst']
          congr 1
          refine ihys (y + m) hpy.2 (fun z hz ↦ hsub z (List.mem_cons_of_mem y hz)) ?_
          intro z hzM hzt hzb
          have hz_in := hcov z hzM (by omega) hzb
          rcases List.mem_cons.mp hz_in with rfl | hz'
          · omega
          · exact hz'
        · rw [greedyStreamAux, ite_eq_right hty]
          exact ihys t hpy.2 (fun z hz ↦ hsub z (List.mem_cons_of_mem y hz)) fun z hzM hzt hzb ↦ by
            have hz_in := hcov z hzM hzt hzb
            rcases List.mem_cons.mp hz_in with rfl | hz'
            · omega
            · exact hz'
    exact hdrop xs (x + m) hxs_pair
      (fun y hy ↦ let hy' := (hmem y).mp (List.mem_cons_of_mem x hy); ⟨hy'.1, hy'.2.2⟩)
      (fun z hzM hzt hzb ↦ by
        have hz_in := (hmem z).mpr ⟨hzM, by omega, hzb⟩
        rcases List.mem_cons.mp hz_in with rfl | hz'
        · omega
        · exact hz')

end GreedyScan

section Algorithm3

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Algorithm 3 (`alg:packing`, `main.tex:593-611`), returning the selected non-overlapping
permutation match start positions as a strictly increasing list. -/
def greedyPackingList (T P : List α) : List ℕ :=
  if 0 < P.length ∧ P.length ≤ T.length then
    greedyScanAux P.length (T.length - P.length) (permMatchAll T P).toFinset 0
  else
    []

/-- Algorithm 3 (`alg:packing`, `main.tex:593-611`), returning the selected non-overlapping
permutation match start positions as a `Finset ℕ`. -/
def greedyPacking (T P : List α) : Finset ℕ :=
  (greedyPackingList T P).toFinset

theorem greedyPackingList_eq_greedyStream (T P : List α) (hm : 0 < P.length)
    (hmn : P.length ≤ T.length) :
    greedyPackingList T P = greedyStreamAux P.length 0 (permMatchAll T P) := by
  simp only [greedyPackingList, hm, hmn, and_self, ↓reduceIte]
  symm
  refine greedyStreamAux_eq_greedyScanAux hm (permMatchAll T P).toFinset (permMatchAll T P) 0
    (pairwise_lt_permMatchAll T P) fun x ↦ ?_
  rw [List.mem_toFinset, mem_permMatchAll_iff]
  constructor
  · intro hx
    exact ⟨hx, Nat.zero_le _, by omega⟩
  · rintro ⟨hx, _, _⟩
    exact hx

theorem greedyPacking_subset_matchSet (T P : List α) :
    greedyPacking T P ⊆ matchSet T P := by
  intro x hx
  simp only [greedyPacking, greedyPackingList, List.mem_toFinset] at hx
  split_ifs at hx with h
  · have hxM := (mem_greedyScanAux_bounds hx).1
    rwa [permMatchAll_toFinset] at hxM
  · simp at hx

theorem greedyPacking_nonOverlapping (T P : List α) (hm : 0 < P.length) :
    IsNonOverlapping P.length (greedyPacking T P) := by
  unfold greedyPacking greedyPackingList
  split_ifs with h
  · exact isNonOverlapping_greedyScanAux hm (T.length - P.length) (permMatchAll T P).toFinset 0
  · rw [isNonOverlapping_iff hm]
    simp

/-- **Theorem 5** (`thm:packing-opt`, `main.tex:614-617`): for any nonempty pattern `P` (`0 < |P|`)
with `|P| ≤ |T|`, Algorithm 3 outputs a non-overlapping subset of `matchSet T P` of maximum
cardinality among all pairwise disjoint subsets of match intervals. -/
theorem greedyPacking_optimal (T P : List α) (hm : 0 < P.length) (hmn : P.length ≤ T.length) :
    greedyPacking T P ⊆ matchSet T P ∧
    IsNonOverlapping P.length (greedyPacking T P) ∧
    ∀ S : Finset ℕ, S ⊆ matchSet T P → IsNonOverlapping P.length S →
      S.card ≤ (greedyPacking T P).card := by
  refine ⟨greedyPacking_subset_matchSet T P, greedyPacking_nonOverlapping T P hm, ?_⟩
  intro S hSM hSno
  have hcard_eq : (greedyPacking T P).card = (greedyPackingList T P).length := by
    unfold greedyPacking greedyPackingList
    simp only [hm, hmn, and_self, ↓reduceIte]
    exact List.toFinset_card_of_nodup
      (nodup_greedyScanAux hm (T.length - P.length) (permMatchAll T P).toFinset 0)
  rw [hcard_eq]
  unfold greedyPackingList
  simp only [hm, hmn, and_self, ↓reduceIte]
  rw [permMatchAll_toFinset]
  refine greedyScanAux_card_ge hm (matchSet T P) 0 S hSM (fun x hx ↦ ?_) hSno
  have hx' := mem_matchSet_iff.mp (hSM hx)
  exact ⟨Nat.zero_le _, by omega⟩

/-- `IsGreatest` formulation of Theorem 5 (`thm:packing-opt`). -/
theorem greedyPacking_isGreatest (T P : List α) (hm : 0 < P.length) (hmn : P.length ≤ T.length) :
    IsGreatest
      ((fun S : Finset ℕ ↦ S.card) ''
        {S : Finset ℕ | S ⊆ matchSet T P ∧ IsNonOverlapping P.length S})
      (greedyPacking T P).card := by
  obtain ⟨hsub, hno, hmax⟩ := greedyPacking_optimal T P hm hmn
  refine ⟨⟨greedyPacking T P, ⟨hsub, hno⟩, rfl⟩, ?_⟩
  rintro _ ⟨S, ⟨hSM, hSno⟩, rfl⟩
  exact hmax S hSM hSno

end Algorithm3

end Papers.arxiv_2601_09577
