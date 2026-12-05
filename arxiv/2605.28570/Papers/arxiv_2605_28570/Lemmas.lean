module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Jeffrey Shallit, "Ten Squares Force an Overlap",
arXiv:2605.28570v2 (v2), https://arxiv.org/abs/2605.28570.
Original paper copyright (c) 2026 Jeffrey Shallit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.Words.OverlapFree

/-!
# Shifted Square Roots, Overlap-Free Extendability, and Base-Square Products

This module formalizes the binary word lemmas from Section 2 of Jeffrey Shallit,
*Ten Squares Force an Overlap* (`arXiv:2605.28570v2`), building on the Restivo–Salemi
factorization and Shelton–Soni binary square classification in
`PaperLib.Combinatorics.Words.OverlapFree`:

1. **Shifted square roots under the Thue–Morse morphism**: if `[a] ++ (x ++ x) ++ [b]` equals
   `TauCeti.thueMorseMorphism.expandWord y` for nonempty words `x, y` with `y` overlap-free, then
   `x` belongs to `List.shortOddSquareRoots = {[false], [true], [false, true, false],
   [true, false, true]}`.
2. **One-letter overlap-free extendability indicators**: `List.leftOverlapFreeExt` and
   `List.rightOverlapFreeExt`, taking value `1` when a binary word admits an overlap-free
   single-letter extension on the left (respectively right) and `0` otherwise.
3. **Vanishing extendability at doubled Restivo–Salemi boundaries**: an overlap-free word `w` of
   length at least `16` with Restivo–Salemi factorization `[a, a] ++ μ(y) ++ v` satisfies
   `leftOverlapFreeExt w = 0`, and symmetrically `u ++ μ(y) ++ [a, a]` satisfies
   `rightOverlapFreeExt w = 0`.
4. **Breadth-first search over the four base overlap-free squares**: every concatenation of `9` or
   more blocks from `List.baseOverlapFreeSquares` contains an overlap, whereas `8`-block
   overlap-free products exist (`List.eightBaseOverlapFreeSquaresWitness`) and admit no one-letter
   overlap-free extension on either side.

## Main declarations

- `List.shortOddSquareRoots`, `List.shortOddSquareRoots_def`, `List.mem_shortOddSquareRoots`,
  `List.mem_shortOddSquareRoots_of_cons_sq_snoc_eq_expandWord`.
- `List.leftOverlapFreeExt`, `List.rightOverlapFreeExt`, `List.leftOverlapFreeExt_def`,
  `List.rightOverlapFreeExt_def`, `List.leftOverlapFreeExt_le_one`,
  `List.rightOverlapFreeExt_le_one`, `List.leftOverlapFreeExt_eq_zero_or_one`,
  `List.rightOverlapFreeExt_eq_zero_or_one`, `List.leftOverlapFreeExt_eq_one_iff`,
  `List.leftOverlapFreeExt_eq_zero_iff`, `List.rightOverlapFreeExt_eq_one_iff`,
  `List.rightOverlapFreeExt_eq_zero_iff`, `List.leftOverlapFreeExt_reverse`,
  `List.rightOverlapFreeExt_reverse`.
- `List.leftOverlapFreeExt_eq_zero_of_restivoSalemi_double`,
  `List.rightOverlapFreeExt_eq_zero_of_restivoSalemi_double`.
- `List.not_isOverlapFreeWord_flatten_of_nine_le_baseOverlapFreeSquares`,
  `List.not_extendable_flatten_of_eight_baseOverlapFreeSquares`,
  `List.leftOverlapFreeExt_and_rightOverlapFreeExt_eq_zero_of_eight_baseOverlapFreeSquares`,
  `List.eightBaseOverlapFreeSquaresWitness`,
  `List.isOverlapFreeWord_flatten_eightBaseOverlapFreeSquaresWitness`,
  `List.exists_eight_baseOverlapFreeSquares_isOverlapFreeWord`.

## Source correspondence

Corresponds to `arxiv3.tex` (`arXiv:2605.28570v2`, Section 2):
- Lemma 5 (shifted square roots under $\mu$) — `shortOddSquareRoots`,
  `mem_shortOddSquareRoots_of_cons_sq_snoc_eq_expandWord`.
- Definitions of $L(w)$ and $R(w)$ — `leftOverlapFreeExt`, `rightOverlapFreeExt`,
  `leftOverlapFreeExt_le_one`, `rightOverlapFreeExt_le_one`,
  `leftOverlapFreeExt_eq_zero_or_one`, `rightOverlapFreeExt_eq_zero_or_one`,
  `leftOverlapFreeExt_eq_one_iff`, `leftOverlapFreeExt_eq_zero_iff`,
  `rightOverlapFreeExt_eq_one_iff`, `rightOverlapFreeExt_eq_zero_iff`.
- Lemma 6 (vanishing extendability at doubled boundaries) —
  `leftOverlapFreeExt_eq_zero_of_restivoSalemi_double`,
  `rightOverlapFreeExt_eq_zero_of_restivoSalemi_double`.
- Lemma 7 and Table 1 (BFS over base squares) —
  `not_isOverlapFreeWord_flatten_of_nine_le_baseOverlapFreeSquares`,
  `not_extendable_flatten_of_eight_baseOverlapFreeSquares`,
  `leftOverlapFreeExt_and_rightOverlapFreeExt_eq_zero_of_eight_baseOverlapFreeSquares`,
  `eightBaseOverlapFreeSquaresWitness`,
  `exists_eight_baseOverlapFreeSquares_isOverlapFreeWord`.
-/

@[expose] public section

namespace Papers.arxiv_2605_28570

open List

local notation "μ_TM" => TauCeti.thueMorseMorphism.expandWord

/-! ### Private Thue–Morse block helpers -/

section ThueMorseHelpers

private lemma wordBlock_thueMorseMorphism (b : Bool) :
    TauCeti.thueMorseMorphism.wordBlock b = [b, !b] := by
  rw [TauCeti.UniformMorphism.wordBlock_def]
  have hfr : finRange 2 = [0, 1] := rfl
  rw [hfr, map_cons, map_cons, map_nil,
    TauCeti.thueMorseMorphism_block_zero, TauCeti.thueMorseMorphism_block_one]

private lemma expandWord_thueMorse_cons (b : Bool) (x : List Bool) :
    μ_TM (b :: x) = b :: (!b) :: μ_TM x := by
  rw [TauCeti.UniformMorphism.expandWord_cons, wordBlock_thueMorseMorphism]; rfl

private lemma getElem_expandWord_thueMorse_even (x : List Bool) {j : ℕ} (hj : j < x.length) :
    (μ_TM x)[2 * j]'(by rw [TauCeti.UniformMorphism.length_expandWord]; omega) = x[j] := by
  induction x generalizing j with
  | nil => simp at hj
  | cons b x ih => cases j with
    | zero => simp
    | succ j =>
      simpa [expandWord_thueMorse_cons, Nat.mul_succ] using ih (Nat.lt_of_succ_lt_succ hj)

private lemma getElem_expandWord_thueMorse_odd (x : List Bool) {j : ℕ} (hj : j < x.length) :
    (μ_TM x)[2 * j + 1]'(by rw [TauCeti.UniformMorphism.length_expandWord]; omega) = !x[j] := by
  induction x generalizing j with
  | nil => simp at hj
  | cons b x ih => cases j with
    | zero => simp
    | succ j =>
      simpa [expandWord_thueMorse_cons, show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega] using
        ih (Nat.lt_of_succ_lt_succ hj)

private lemma reverse_expandWord_thueMorse (z : List Bool) :
    (μ_TM z).reverse = μ_TM (bitCompl z.reverse) := by
  induction z with
  | nil => simp
  | cons c z ih =>
    simp only [reverse_cons, ih, bitCompl_def, map_append, map_cons, map_nil,
      TauCeti.UniformMorphism.expandWord_append, expandWord_thueMorse_cons,
      TauCeti.UniformMorphism.expandWord_nil, Bool.not_not, append_assoc, cons_append, nil_append]

end ThueMorseHelpers

/-! ### 1. Shifted square roots inside Thue–Morse images -/

section ShiftedSquareRoots

/-- The `4`-element set `{[false], [true], [false, true, false], [true, false, true]}` of
odd-length binary square roots `x` whose bordered square `[a] ++ (x ++ x) ++ [b]` can occur as the
Thue–Morse image of an overlap-free word. -/
def shortOddSquareRoots : Finset (List Bool) :=
  {[false], [true], [false, true, false], [true, false, true]}

lemma shortOddSquareRoots_def :
    shortOddSquareRoots = {[false], [true], [false, true, false], [true, false, true]} := rfl

@[simp, grind =] lemma mem_shortOddSquareRoots {x : List Bool} :
    x ∈ shortOddSquareRoots ↔
      x = [false] ∨ x = [true] ∨ x = [false, true, false] ∨ x = [true, false, true] := by
  simp only [shortOddSquareRoots_def, Finset.mem_insert, Finset.mem_singleton]

private lemma getElem_cons_sq_snoc_shift (a b : Bool) (x : List Bool) {k : ℕ} (hk : k < x.length) :
    ([a] ++ (x ++ x) ++ [b])[1 + k]'(by simp only [length_append, length_singleton]; omega) =
      ([a] ++ (x ++ x) ++ [b])[1 + x.length + k]'(by
        simp only [length_append, length_singleton]; omega) := by
  have h1 : ([a] ++ (x ++ x) ++ [b])[1 + k]'(by
      simp only [length_append, length_singleton]; omega) = x[k] := by
    rw [getElem_append_left (by simp only [length_append, length_singleton]; omega)]
    have hidx : 1 + k = k + 1 := by omega
    simp only [singleton_append, hidx, getElem_cons_succ]
    exact getElem_append_left hk
  have h2 : ([a] ++ (x ++ x) ++ [b])[1 + x.length + k]'(by
      simp only [length_append, length_singleton]; omega) = x[k] := by
    rw [getElem_append_left (by simp only [length_append, length_singleton]; omega)]
    have hidx : 1 + x.length + k = (x.length + k) + 1 := by omega
    simp only [singleton_append, hidx, getElem_cons_succ]
    rw [getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
  exact h1.trans h2.symm

/-- If `x` and `y` are nonempty binary words with `y` overlap-free and
`[a] ++ (x ++ x) ++ [b] = TauCeti.thueMorseMorphism.expandWord y`, then
`x ∈ shortOddSquareRoots`. -/
theorem mem_shortOddSquareRoots_of_cons_sq_snoc_eq_expandWord {x y : List Bool} {a b : Bool}
    (hx : x ≠ []) (hy : y ≠ []) (hovf : IsOverlapFreeWord y)
    (heq : [a] ++ (x ++ x) ++ [b] = TauCeti.thueMorseMorphism.expandWord y) :
    x ∈ shortOddSquareRoots := by
  obtain ⟨c₀, y', rfl⟩ := exists_cons_of_ne_nil hy
  have hcons : a :: ((x ++ x) ++ [b]) = c₀ :: (!c₀) :: μ_TM y' := by
    simpa only [cons_append, nil_append, expandWord_thueMorse_cons] using heq
  obtain ⟨rfl, htail⟩ := cons.inj hcons
  rcases Nat.even_or_odd x.length with ⟨m, hm⟩ | hodd
  · exfalso
    have hx_pos : 0 < x.length := length_pos_of_ne_nil hx
    have hm1 : 1 ≤ m := by omega
    have hy'_len : y'.length = 2 * m := by
      have hl := congrArg length htail
      simp only [length_append, length_cons, length_nil,
        TauCeti.UniformMorphism.length_expandWord] at hl
      omega
    let z := a :: y'
    have hz_len : z.length = 2 * m + 1 := by simp only [z, length_cons, hy'_len]
    have heq_z : [a] ++ (x ++ x) ++ [b] = μ_TM z := by
      simpa only [z, cons_append, nil_append, expandWord_thueMorse_cons] using
        congrArg (a :: ·) htail
    have hshift : ∀ (k : ℕ) (_ : k < x.length),
        (μ_TM z)[1 + k]'(by rw [TauCeti.UniformMorphism.length_expandWord, hz_len]; omega) =
          (μ_TM z)[1 + x.length + k]'(by
            rw [TauCeti.UniformMorphism.length_expandWord, hz_len]; omega) := fun k hk ↦ by
      simpa only [heq_z] using getElem_cons_sq_snoc_shift a b x hk
    have hper : ∀ (i : ℕ) (hi : i ≤ m),
        z[i]'(by omega) = z[m + i]'(by omega) := fun i hi ↦ by
      rcases eq_or_lt_of_le hi with him | hilt
      · subst him
        have hs := hshift (2 * i - 1) (by omega)
        have e1 : (μ_TM z)[1 + (2 * i - 1)]'(by
            rw [TauCeti.UniformMorphism.length_expandWord, hz_len]; omega) = z[i]'(by omega) := by
          simpa only [show 1 + (2 * i - 1) = 2 * i by omega] using
            getElem_expandWord_thueMorse_even z (j := i) (by omega)
        have e2 : (μ_TM z)[1 + x.length + (2 * i - 1)]'(by
            rw [TauCeti.UniformMorphism.length_expandWord, hz_len]; omega) =
              z[i + i]'(by omega) := by
          simpa only [show 1 + x.length + (2 * i - 1) = 2 * (i + i) by omega] using
            getElem_expandWord_thueMorse_even z (j := i + i) (by omega)
        exact e1.symm.trans (hs.trans e2)
      · have hs := hshift (2 * i) (by omega)
        have o1 : (μ_TM z)[1 + 2 * i]'(by
            rw [TauCeti.UniformMorphism.length_expandWord, hz_len]; omega) =
              !z[i]'(by omega) := by
          simpa only [Nat.add_comm 1 (2 * i)] using
            getElem_expandWord_thueMorse_odd z (j := i) (by omega)
        have o2 : (μ_TM z)[1 + x.length + 2 * i]'(by
            rw [TauCeti.UniformMorphism.length_expandWord, hz_len]; omega) =
              !z[m + i]'(by omega) := by
          simpa only [show 1 + x.length + 2 * i = 2 * (m + i) + 1 by omega] using
            getElem_expandWord_thueMorse_odd z (j := m + i) (by omega)
        exact Bool.not_inj (o1.symm.trans (hs.trans o2))
    have hov_z : IsWordOverlap z := by
      refine isWordOverlap_iff_take_eq_drop.mpr ⟨by omega, by omega, ?_⟩
      rw [show (z.length + 1) / 2 = m + 1 by omega, show z.length / 2 = m by omega]
      refine ext_getElem (by simp only [length_take, length_drop, hz_len]; omega) fun i hi1 _ ↦ ?_
      simp only [getElem_take, getElem_drop]
      exact hper i (by simp only [length_take, hz_len] at hi1; omega)
    exact hovf z (infix_refl z) hov_z
  · have hμ_ovf : IsOverlapFreeWord (μ_TM (a :: y')) :=
      isOverlapFreeWord_expandWord_thueMorseMorphism_iff.mpr hovf
    have hinf_xx : x ++ x <:+: μ_TM (a :: y') :=
      ⟨[a], [b], by
        simpa only [cons_append, nil_append, expandWord_thueMorse_cons] using
          congrArg (a :: ·) htail⟩
    have hxx_ovf : IsOverlapFreeWord (x ++ x) := hμ_ovf.of_infix hinf_xx
    have hxx_sq : IsWordSquare (x ++ x) := isWordSquare_iff.mpr ⟨x, hx, rfl⟩
    obtain ⟨i, hi1, hpow⟩ := exists_length_of_isOverlapFreeWord_isWordSquare hxx_ovf hxx_sq
    rcases hodd with ⟨k, hk⟩
    have hi_eq_one : i = 1 := by
      by_contra hne
      have hi2 : 2 ≤ i := by omega
      have hdiv : 2 ^ i = 4 * 2 ^ (i - 2) := by
        conv_lhs => rw [show i = (i - 2) + 2 by omega, pow_add]
        ring
      rw [length_append, hk, hdiv] at hpow
      omega
    subst hi_eq_one
    rw [length_append] at hpow
    have hx_len : x.length = 1 ∨ x.length = 3 := by omega
    rcases hx_len with hx1 | hx3
    · rcases x with _ | ⟨x₀, _ | _⟩
      · simp at hx1
      · cases x₀ <;> simp
      · simp at hx1
    · have hy'_len : y'.length = 3 := by
        have hl := congrArg length htail
        simp only [length_append, length_cons, length_nil,
          TauCeti.UniformMorphism.length_expandWord] at hl
        omega
      rcases x with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩⟩
      · simp at hx3
      · simp at hx3
      · simp at hx3
      · rcases y' with _ | ⟨c₁, _ | ⟨c₂, _ | ⟨c₃, _ | _⟩⟩⟩
        · simp at hy'_len
        · simp at hy'_len
        · simp at hy'_len
        · simp only [expandWord_thueMorse_cons, TauCeti.UniformMorphism.expandWord_nil,
            cons_append, nil_append, cons.injEq] at htail
          rcases htail with ⟨_, hx₁, hx₂, hx₀, hx₁', _, _⟩
          subst hx₀; subst hx₁; subst hx₂; subst hx₁'
          cases x₀ <;> simp
        · simp at hy'_len
      · simp at hx3

end ShiftedSquareRoots

/-! ### 2. Left and right overlap-free extendability -/

section OverlapFreeExtendability

/-- Indicator `L(w) ∈ {0, 1}` equal to `1` if `a :: w` is overlap-free for some `a : Bool`, and `0`
otherwise. -/
def leftOverlapFreeExt (w : List Bool) : ℕ :=
  if ∃ a : Bool, IsOverlapFreeWord (a :: w) then 1 else 0

/-- Indicator `R(w) ∈ {0, 1}` equal to `1` if `w ++ [a]` is overlap-free for some `a : Bool`, and
`0` otherwise. -/
def rightOverlapFreeExt (w : List Bool) : ℕ :=
  if ∃ a : Bool, IsOverlapFreeWord (w ++ [a]) then 1 else 0

lemma leftOverlapFreeExt_def (w : List Bool) :
    leftOverlapFreeExt w = if ∃ a : Bool, IsOverlapFreeWord (a :: w) then 1 else 0 := rfl

lemma rightOverlapFreeExt_def (w : List Bool) :
    rightOverlapFreeExt w = if ∃ a : Bool, IsOverlapFreeWord (w ++ [a]) then 1 else 0 := rfl

/-- `leftOverlapFreeExt w` is at most `1`. -/
lemma leftOverlapFreeExt_le_one (w : List Bool) : leftOverlapFreeExt w ≤ 1 := by
  rw [leftOverlapFreeExt_def]; split_ifs <;> omega

/-- `rightOverlapFreeExt w` is at most `1`. -/
lemma rightOverlapFreeExt_le_one (w : List Bool) : rightOverlapFreeExt w ≤ 1 := by
  rw [rightOverlapFreeExt_def]; split_ifs <;> omega

/-- `leftOverlapFreeExt w` equals either `0` or `1`. -/
lemma leftOverlapFreeExt_eq_zero_or_one (w : List Bool) :
    leftOverlapFreeExt w = 0 ∨ leftOverlapFreeExt w = 1 := by
  rw [leftOverlapFreeExt_def]; split_ifs <;> simp

/-- `rightOverlapFreeExt w` equals either `0` or `1`. -/
lemma rightOverlapFreeExt_eq_zero_or_one (w : List Bool) :
    rightOverlapFreeExt w = 0 ∨ rightOverlapFreeExt w = 1 := by
  rw [rightOverlapFreeExt_def]; split_ifs <;> simp

@[simp, grind =] lemma leftOverlapFreeExt_eq_one_iff {w : List Bool} :
    leftOverlapFreeExt w = 1 ↔ ∃ a : Bool, IsOverlapFreeWord (a :: w) := by
  rw [leftOverlapFreeExt_def]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 (by decide), fun h' ↦ absurd h' h⟩

@[simp, grind =] lemma leftOverlapFreeExt_eq_zero_iff {w : List Bool} :
    leftOverlapFreeExt w = 0 ↔ ∀ a : Bool, ¬ IsOverlapFreeWord (a :: w) := by
  rw [leftOverlapFreeExt_def]; split_ifs with h
  · refine ⟨fun h0 ↦ absurd h0 (by decide), fun hall ↦ ?_⟩
    rcases h with ⟨a, ha⟩; exact absurd ha (hall a)
  · exact ⟨fun _ a ha ↦ h ⟨a, ha⟩, fun _ ↦ rfl⟩

@[simp, grind =] lemma rightOverlapFreeExt_eq_one_iff {w : List Bool} :
    rightOverlapFreeExt w = 1 ↔ ∃ a : Bool, IsOverlapFreeWord (w ++ [a]) := by
  rw [rightOverlapFreeExt_def]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 (by decide), fun h' ↦ absurd h' h⟩

@[simp, grind =] lemma rightOverlapFreeExt_eq_zero_iff {w : List Bool} :
    rightOverlapFreeExt w = 0 ↔ ∀ a : Bool, ¬ IsOverlapFreeWord (w ++ [a]) := by
  rw [rightOverlapFreeExt_def]; split_ifs with h
  · refine ⟨fun h0 ↦ absurd h0 (by decide), fun hall ↦ ?_⟩
    rcases h with ⟨a, ha⟩; exact absurd ha (hall a)
  · exact ⟨fun _ a ha ↦ h ⟨a, ha⟩, fun _ ↦ rfl⟩

/-- Reversing a binary word swaps left and right overlap-free extendability. -/
lemma leftOverlapFreeExt_reverse (w : List Bool) :
    leftOverlapFreeExt w.reverse = rightOverlapFreeExt w := by
  have hext : (∃ a : Bool, IsOverlapFreeWord (a :: w.reverse)) ↔
      (∃ a : Bool, IsOverlapFreeWord (w ++ [a])) :=
    exists_congr fun a ↦ by
      rw [← isOverlapFreeWord_reverse_iff (w := w ++ [a]), reverse_append, reverse_singleton,
        singleton_append]
  simp only [leftOverlapFreeExt_def, rightOverlapFreeExt_def, hext]

/-- Reversing a binary word swaps right and left overlap-free extendability. -/
lemma rightOverlapFreeExt_reverse (w : List Bool) :
    rightOverlapFreeExt w.reverse = leftOverlapFreeExt w := by
  simpa only [reverse_reverse] using (leftOverlapFreeExt_reverse w.reverse).symm

end OverlapFreeExtendability

/-! ### 3. Vanishing extendability at doubled Restivo–Salemi boundaries -/

section DoubledBoundaryExtendability

private lemma length_le_two_of_mem_restivoSalemiBoundary {v : List Bool}
    (hv : v ∈ restivoSalemiBoundary) : v.length ≤ 2 := by
  rcases mem_restivoSalemiBoundary.mp hv with rfl | rfl | rfl | rfl | rfl <;> decide

private lemma reverse_mem_restivoSalemiBoundary {u : List Bool}
    (hu : u ∈ restivoSalemiBoundary) : u.reverse ∈ restivoSalemiBoundary := by
  rcases mem_restivoSalemiBoundary.mp hu with rfl | rfl | rfl | rfl | rfl <;> simp

private lemma double_prefix_three_forced :
    ∀ a c₀ c₁ c₂ : Bool,
      ¬ (c₀ = !a ∧ c₁ = !a ∧ c₂ = !a) →
      IsOverlapFreeWord [a, a, c₀, !c₀, c₁, !c₁, c₂, !c₂] →
      c₀ = !a ∧ c₁ = a ∧ c₂ = !a := by decide

private lemma not_isOverlapFreeWord_cons_double_alt :
    ∀ b a : Bool, ¬ IsOverlapFreeWord [b, a, a, !a, a, a, !a, !a, a] := by decide

/-- If `w` is an overlap-free binary word of length at least `16` with Restivo–Salemi factorization
`w = [a, a] ++ TauCeti.thueMorseMorphism.expandWord y ++ v` for an overlap-free word `y` and
`v ∈ restivoSalemiBoundary`, then `leftOverlapFreeExt w = 0`. -/
theorem leftOverlapFreeExt_eq_zero_of_restivoSalemi_double {w y v : List Bool} {a : Bool}
    (hw : IsOverlapFreeWord w) (hlen : 16 ≤ w.length) (hy : IsOverlapFreeWord y)
    (hv : v ∈ restivoSalemiBoundary)
    (hfac : w = [a, a] ++ TauCeti.thueMorseMorphism.expandWord y ++ v) :
    leftOverlapFreeExt w = 0 := by
  have hv_len : v.length ≤ 2 := length_le_two_of_mem_restivoSalemiBoundary hv
  have hy_len : 6 ≤ y.length := by
    have hl := congrArg length hfac
    simp only [length_append, length_cons, length_nil,
      TauCeti.UniformMorphism.length_expandWord] at hl
    omega
  rcases y with _ | ⟨c₀, _ | ⟨c₁, _ | ⟨c₂, y'⟩⟩⟩
  · simp at hy_len
  · simp at hy_len
  · simp at hy_len
  · by_cases htriple : c₀ = !a ∧ c₁ = !a ∧ c₂ = !a
    · rcases htriple with ⟨rfl, rfl, rfl⟩
      have hpref_y : [!a, !a, !a] <+: (!a) :: (!a) :: (!a) :: y' := ⟨y', rfl⟩
      have hnot : ¬ IsOverlapFreeWord [!a, !a, !a] :=
        fun h ↦ h [!a, !a, !a] (infix_refl _) (isWordOverlap_iff.mpr ⟨!a, [], rfl⟩)
      exact False.elim (hnot (hy.of_prefix hpref_y))
    · have hpref_w : [a, a, c₀, !c₀, c₁, !c₁, c₂, !c₂] <+: w := by
        rw [hfac, expandWord_thueMorse_cons, expandWord_thueMorse_cons, expandWord_thueMorse_cons]
        exact ⟨μ_TM y' ++ v, by simp only [cons_append, nil_append]⟩
      obtain ⟨hc₀, hc₁, hc₂⟩ :=
        double_prefix_three_forced a c₀ c₁ c₂ htriple (hw.of_prefix hpref_w)
      rw [hc₀, hc₁, hc₂] at hpref_w
      simp only [Bool.not_not] at hpref_w
      refine leftOverlapFreeExt_eq_zero_iff.mpr fun b hb ↦ ?_
      have hpref_bw : [b, a, a, !a, a, a, !a, !a, a] <+: b :: w :=
        cons_prefix_cons.mpr ⟨rfl, hpref_w⟩
      exact not_isOverlapFreeWord_cons_double_alt b a (hb.of_prefix hpref_bw)

/-- If `w` is an overlap-free binary word of length at least `16` with Restivo–Salemi factorization
`w = u ++ TauCeti.thueMorseMorphism.expandWord y ++ [a, a]` for an overlap-free word `y` and
`u ∈ restivoSalemiBoundary`, then `rightOverlapFreeExt w = 0`. -/
theorem rightOverlapFreeExt_eq_zero_of_restivoSalemi_double {w u y : List Bool} {a : Bool}
    (hw : IsOverlapFreeWord w) (hlen : 16 ≤ w.length) (hy : IsOverlapFreeWord y)
    (hu : u ∈ restivoSalemiBoundary)
    (hfac : w = u ++ TauCeti.thueMorseMorphism.expandWord y ++ [a, a]) :
    rightOverlapFreeExt w = 0 := by
  rw [← leftOverlapFreeExt_reverse]
  have hw_rev : IsOverlapFreeWord w.reverse := isOverlapFreeWord_reverse_iff.mpr hw
  have hlen_rev : 16 ≤ w.reverse.length := by rw [length_reverse]; exact hlen
  have hy_rev : IsOverlapFreeWord (bitCompl y.reverse) :=
    isOverlapFreeWord_bitCompl_iff.mpr (isOverlapFreeWord_reverse_iff.mpr hy)
  have hu_rev : u.reverse ∈ restivoSalemiBoundary := reverse_mem_restivoSalemiBoundary hu
  have hfac_rev : w.reverse = [a, a] ++ μ_TM (bitCompl y.reverse) ++ u.reverse := by
    rw [← reverse_expandWord_thueMorse]
    simpa only [reverse_append, reverse_cons, reverse_nil, nil_append, cons_append,
      append_assoc] using congrArg reverse hfac
  exact leftOverlapFreeExt_eq_zero_of_restivoSalemi_double hw_rev hlen_rev hy_rev hu_rev hfac_rev

end DoubledBoundaryExtendability

/-! ### 4. Breadth-first search on products of the four base overlap-free squares -/

section BaseSquareConcatenations

/-- Fast Boolean detector testing whether a tail `t` begins with a word overlap of half-period
`L = k + 1 ≥ 1`. -/
private def hasOverlapPrefix (t : List Bool) : Bool :=
  (range (t.length / 2)).any fun k ↦
    let L := k + 1
    !(t.drop (2 * L)).isEmpty && (t.take (L + 1)).isPrefixOf (t.drop L)

/-- Fast Boolean detector testing whether `w` contains an overlap factor. -/
private def hasOverlapBool (w : List Bool) : Bool :=
  w.tails.any hasOverlapPrefix

private lemma not_isOverlapFreeWord_of_hasOverlapBool {w : List Bool}
    (h : hasOverlapBool w = true) : ¬ IsOverlapFreeWord w := by
  simp only [hasOverlapBool, any_eq_true, mem_tails] at h
  rcases h with ⟨t, ht_suff, hp⟩
  simp only [hasOverlapPrefix, any_eq_true, mem_range, Bool.and_eq_true,
    Bool.not_eq_true'] at hp
  rcases hp with ⟨k, _, hne_empty, hpref_bool⟩
  set L := k + 1
  have hdrop_ne : t.drop (2 * L) ≠ [] := by
    intro hnil; rw [hnil, isEmpty_nil] at hne_empty; cases hne_empty
  have hlen_t : 2 * L < t.length := by
    by_contra hge; exact hdrop_ne (drop_eq_nil_of_le (Nat.le_of_not_lt hge))
  have hpref : t.take (L + 1) <+: t.drop L := isPrefixOf_iff_prefix.mp hpref_bool
  let u := t.take (2 * L + 1)
  have hu_len : u.length = 2 * L + 1 := length_take_of_le (by omega)
  have hu_inf : u <:+: w := (take_prefix _ t).isInfix.trans ht_suff.isInfix
  have hu_ov : IsWordOverlap u := by
    refine isWordOverlap_iff_take_eq_drop.mpr ⟨by omega, by omega, ?_⟩
    rw [show (u.length + 1) / 2 = L + 1 by omega, show u.length / 2 = L by omega]
    have htake_u : u.take (L + 1) = t.take (L + 1) := by
      simp only [u, take_take, show min (L + 1) (2 * L + 1) = L + 1 by omega]
    have hdrop_u : u.drop L = (t.drop L).take (L + 1) := by
      simp only [u, drop_take, show 2 * L + 1 - L = L + 1 by omega]
    rcases hpref with ⟨r, hr⟩
    have htake_len : (t.take (L + 1)).length = L + 1 := length_take_of_le (by omega)
    have htr : (t.take (L + 1) ++ r).take (L + 1) = t.take (L + 1) := by
      simpa only [take_take, min_self] using take_append_of_le_length (l₁ := t.take (L + 1))
        (l₂ := r) htake_len.ge
    rw [htake_u, hdrop_u, ← hr, htr]
  exact fun hw ↦ hw u hu_inf hu_ov

private lemma isOverlapFreeWord_of_hasOverlapBool_eq_false {w : List Bool}
    (h : hasOverlapBool w = false) : IsOverlapFreeWord w := by
  by_contra hnot
  rw [isOverlapFreeWord_iff] at hnot; push Not at hnot
  rcases hnot with ⟨u, ⟨p, q, hpq⟩, hov⟩
  rcases isWordOverlap_iff_take_eq_drop.mp hov with ⟨h3, hmod, htd⟩
  set L := u.length / 2
  have hu_len : u.length = 2 * L + 1 := by omega
  have hL1 : 1 ≤ L := by omega
  let t := u ++ q
  have ht_mem : t ∈ w.tails := (mem_tails _ _).mpr ⟨p, by rw [← hpq, append_assoc]⟩
  have ht_len : t.length = 2 * L + 1 + q.length := by simp only [t, length_append, hu_len]
  have hpref_t : hasOverlapPrefix t = true := by
    simp only [hasOverlapPrefix, any_eq_true, mem_range, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨L - 1, by omega, ?_, ?_⟩
    · rw [show L - 1 + 1 = L by omega]
      exact Bool.eq_false_iff.mpr
        (mt isEmpty_iff.mp (ne_nil_of_length_pos (by rw [length_drop]; omega)))
    · rw [show L - 1 + 1 = L by omega, isPrefixOf_iff_prefix]
      have h1 : t.take (L + 1) = u.take (L + 1) :=
        take_append_of_le_length (by omega)
      have h2 : t.drop L = u.drop L ++ q :=
        drop_append_of_le_length (by omega)
      rw [show (u.length + 1) / 2 = L + 1 by omega] at htd
      rw [h1, h2, htd]
      exact prefix_append _ _
  have hall : hasOverlapBool w = true := by
    simp only [hasOverlapBool, any_eq_true]
    exact ⟨t, ht_mem, hpref_t⟩
  rw [h] at hall; cases hall

private def baseSquareOf : Fin 4 → List Bool
  | 0 => [false, false]
  | 1 => [true, true]
  | 2 => [false, true, false, false, true, false]
  | 3 => [true, false, true, true, false, true]

private def codeOfBaseSquare (s : List Bool) : Fin 4 :=
  if s = [false, false] then 0
  else if s = [true, true] then 1
  else if s = [false, true, false, false, true, false] then 2
  else 3

private lemma baseSquareOf_codeOfBaseSquare {s : List Bool} (hs : s ∈ baseOverlapFreeSquares) :
    baseSquareOf (codeOfBaseSquare s) = s := by
  rcases mem_baseOverlapFreeSquares.mp hs with rfl | rfl | rfl | rfl <;> rfl

private lemma map_baseSquareOf_map_codeOfBaseSquare {blocks : List (List Bool)}
    (hmem : ∀ s ∈ blocks, s ∈ baseOverlapFreeSquares) :
    (blocks.map codeOfBaseSquare).map baseSquareOf = blocks := by
  induction blocks with
  | nil => rfl
  | cons s bs ih =>
    simp only [map_cons, cons.injEq]
    exact ⟨baseSquareOf_codeOfBaseSquare (hmem s mem_cons_self),
      ih fun t ht ↦ hmem t (mem_cons_of_mem s ht)⟩

private def decodeBlocks (cs : List (Fin 4)) : List Bool :=
  (cs.map baseSquareOf).flatten

private lemma flatten_prefix_of_prefix {α : Type*} {l₁ l₂ : List (List α)} (h : l₁ <+: l₂) :
    l₁.flatten <+: l₂.flatten := by
  rcases h with ⟨r, rfl⟩; rw [flatten_append]; exact prefix_append _ _

private def bfsLevel1 : List (List (Fin 4)) :=
  [[0], [1], [2], [3]]

private def bfsLevel2 : List (List (Fin 4)) :=
  [[0, 1], [0, 3], [1, 0], [1, 2], [2, 1], [3, 0]]

private def bfsLevel3 : List (List (Fin 4)) :=
  [[0, 1, 0], [0, 1, 2], [0, 3, 0], [1, 0, 1], [1, 0, 3],
   [1, 2, 1], [2, 1, 0], [2, 1, 2], [3, 0, 1], [3, 0, 3]]

private def bfsLevel4 : List (List (Fin 4)) :=
  [[0, 1, 0, 1], [0, 1, 0, 3], [0, 1, 2, 1], [0, 3, 0, 1], [0, 3, 0, 3],
   [1, 0, 1, 0], [1, 0, 1, 2], [1, 0, 3, 0], [1, 2, 1, 0], [1, 2, 1, 2],
   [2, 1, 0, 1], [2, 1, 2, 1], [3, 0, 1, 0], [3, 0, 3, 0]]

private def bfsLevel5 : List (List (Fin 4)) :=
  [[0, 1, 0, 3, 0], [0, 1, 2, 1, 0], [0, 3, 0, 1, 0], [1, 0, 1, 2, 1],
   [1, 0, 3, 0, 1], [1, 2, 1, 0, 1], [2, 1, 0, 1, 2], [3, 0, 1, 0, 3]]

private def bfsLevel6 : List (List (Fin 4)) :=
  [[0, 1, 0, 3, 0, 1], [0, 1, 2, 1, 0, 1], [0, 3, 0, 1, 0, 3], [1, 0, 1, 2, 1, 0],
   [1, 0, 3, 0, 1, 0], [1, 2, 1, 0, 1, 2], [2, 1, 0, 1, 2, 1], [3, 0, 1, 0, 3, 0]]

private def bfsLevel7 : List (List (Fin 4)) :=
  [[0, 1, 0, 3, 0, 1, 0], [0, 1, 2, 1, 0, 1, 2], [0, 3, 0, 1, 0, 3, 0],
   [1, 0, 1, 2, 1, 0, 1], [1, 0, 3, 0, 1, 0, 3], [1, 2, 1, 0, 1, 2, 1],
   [2, 1, 0, 1, 2, 1, 0], [3, 0, 1, 0, 3, 0, 1]]

private def bfsLevel8 : List (List (Fin 4)) :=
  [[0, 1, 0, 3, 0, 1, 0, 3], [0, 1, 2, 1, 0, 1, 2, 1],
   [0, 3, 0, 1, 0, 3, 0, 1], [1, 0, 1, 2, 1, 0, 1, 2],
   [1, 0, 3, 0, 1, 0, 3, 0], [1, 2, 1, 0, 1, 2, 1, 0],
   [2, 1, 0, 1, 2, 1, 0, 1], [3, 0, 1, 0, 3, 0, 1, 0]]

private lemma singleton_mem_bfsLevel1 : ∀ c : Fin 4, [c] ∈ bfsLevel1 := by decide

private lemma bfs_step12 :
    ∀ t ∈ bfsLevel1, ∀ c : Fin 4,
      t ++ [c] ∈ bfsLevel2 ∨ hasOverlapBool (decodeBlocks (t ++ [c])) = true := by decide

private lemma bfs_step23 :
    ∀ t ∈ bfsLevel2, ∀ c : Fin 4,
      t ++ [c] ∈ bfsLevel3 ∨ hasOverlapBool (decodeBlocks (t ++ [c])) = true := by decide

private lemma bfs_step34 :
    ∀ t ∈ bfsLevel3, ∀ c : Fin 4,
      t ++ [c] ∈ bfsLevel4 ∨ hasOverlapBool (decodeBlocks (t ++ [c])) = true := by decide

private lemma bfs_step45 :
    ∀ t ∈ bfsLevel4, ∀ c : Fin 4,
      t ++ [c] ∈ bfsLevel5 ∨ hasOverlapBool (decodeBlocks (t ++ [c])) = true := by decide

private lemma bfs_step56 :
    ∀ t ∈ bfsLevel5, ∀ c : Fin 4,
      t ++ [c] ∈ bfsLevel6 ∨ hasOverlapBool (decodeBlocks (t ++ [c])) = true := by decide

private lemma bfs_step67 :
    ∀ t ∈ bfsLevel6, ∀ c : Fin 4,
      t ++ [c] ∈ bfsLevel7 ∨ hasOverlapBool (decodeBlocks (t ++ [c])) = true := by decide

private lemma bfs_step78 :
    ∀ t ∈ bfsLevel7, ∀ c : Fin 4,
      t ++ [c] ∈ bfsLevel8 ∨ hasOverlapBool (decodeBlocks (t ++ [c])) = true := by decide

private lemma bfs_step89 :
    ∀ t ∈ bfsLevel8, ∀ c : Fin 4,
      hasOverlapBool (decodeBlocks (t ++ [c])) = true := by decide

private lemma bfs_step8_no_ext :
    ∀ t ∈ bfsLevel8, ∀ a : Bool,
      hasOverlapBool (a :: decodeBlocks t) = true ∧
        hasOverlapBool (decodeBlocks t ++ [a]) = true := by decide

private lemma mem_next_level_of_step {prev next : List (List (Fin 4))}
    (hstep : ∀ t ∈ prev, ∀ c : Fin 4,
      t ++ [c] ∈ next ∨ hasOverlapBool (decodeBlocks (t ++ [c])) = true)
    {cs : List (Fin 4)} {k : ℕ} (htake : cs.take k ∈ prev) (hk : k < cs.length)
    (hovf : IsOverlapFreeWord (decodeBlocks cs)) :
    cs.take (k + 1) ∈ next := by
  have htake_succ : cs.take (k + 1) = cs.take k ++ [cs[k]] := take_succ_eq_append_getElem hk
  have hpref : decodeBlocks (cs.take (k + 1)) <+: decodeBlocks cs :=
    flatten_prefix_of_prefix ((take_prefix (k + 1) cs).map baseSquareOf)
  have hovf_sub : IsOverlapFreeWord (decodeBlocks (cs.take (k + 1))) := hovf.of_prefix hpref
  rw [htake_succ] at hovf_sub ⊢
  rcases hstep (cs.take k) htake cs[k] with hmem | hov
  · exact hmem
  · exact False.elim (not_isOverlapFreeWord_of_hasOverlapBool hov hovf_sub)

private lemma take_eight_mem_bfsLevel8 {cs : List (Fin 4)} (hlen : 8 ≤ cs.length)
    (hovf : IsOverlapFreeWord (decodeBlocks cs)) :
    cs.take 8 ∈ bfsLevel8 := by
  have h1 : cs.take 1 ∈ bfsLevel1 := by
    have ht1 : cs.take 1 = [cs[0]'(by omega)] := by
      simpa using take_succ_eq_append_getElem (i := 0) (l := cs) (by omega)
    rw [ht1]; exact singleton_mem_bfsLevel1 _
  have h2 := mem_next_level_of_step bfs_step12 h1 (by omega) hovf
  have h3 := mem_next_level_of_step bfs_step23 h2 (by omega) hovf
  have h4 := mem_next_level_of_step bfs_step34 h3 (by omega) hovf
  have h5 := mem_next_level_of_step bfs_step45 h4 (by omega) hovf
  have h6 := mem_next_level_of_step bfs_step56 h5 (by omega) hovf
  have h7 := mem_next_level_of_step bfs_step67 h6 (by omega) hovf
  exact mem_next_level_of_step bfs_step78 h7 (by omega) hovf

/-- Every concatenation of `9` or more binary squares chosen from `baseOverlapFreeSquares` contains
an overlap. -/
theorem not_isOverlapFreeWord_flatten_of_nine_le_baseOverlapFreeSquares
    {blocks : List (List Bool)} (hlen : 9 ≤ blocks.length)
    (hmem : ∀ s ∈ blocks, s ∈ baseOverlapFreeSquares) :
    ¬ IsOverlapFreeWord blocks.flatten := by
  intro hovf
  let cs := blocks.map codeOfBaseSquare
  have hcs_len : 9 ≤ cs.length := by simpa only [cs, length_map] using hlen
  have hdec : decodeBlocks cs = blocks.flatten := by
    simp only [decodeBlocks, cs, map_baseSquareOf_map_codeOfBaseSquare hmem]
  rw [← hdec] at hovf
  have h8 : cs.take 8 ∈ bfsLevel8 := take_eight_mem_bfsLevel8 (by omega) hovf
  have ht9 : cs.take 9 = cs.take 8 ++ [cs[8]'(by omega)] :=
    take_succ_eq_append_getElem (by omega)
  have hpref9 : decodeBlocks (cs.take 9) <+: decodeBlocks cs :=
    flatten_prefix_of_prefix ((take_prefix 9 cs).map baseSquareOf)
  have hovf9 : IsOverlapFreeWord (decodeBlocks (cs.take 9)) := hovf.of_prefix hpref9
  rw [ht9] at hovf9
  exact not_isOverlapFreeWord_of_hasOverlapBool (bfs_step89 (cs.take 8) h8 cs[8]) hovf9

/-- No concatenation of `8` binary squares chosen from `baseOverlapFreeSquares` admits an
overlap-free single-letter extension on either the left or the right. -/
theorem not_extendable_flatten_of_eight_baseOverlapFreeSquares
    {blocks : List (List Bool)} (hlen : blocks.length = 8)
    (hmem : ∀ s ∈ blocks, s ∈ baseOverlapFreeSquares) :
    (∀ a : Bool, ¬ IsOverlapFreeWord (a :: blocks.flatten)) ∧
      (∀ a : Bool, ¬ IsOverlapFreeWord (blocks.flatten ++ [a])) := by
  let cs := blocks.map codeOfBaseSquare
  have hcs_len : cs.length = 8 := by simpa only [cs, length_map] using hlen
  have hdec : decodeBlocks cs = blocks.flatten := by
    simp only [decodeBlocks, cs, map_baseSquareOf_map_codeOfBaseSquare hmem]
  have hcs_mem : IsOverlapFreeWord blocks.flatten → cs ∈ bfsLevel8 := fun hovf ↦ by
    rw [← hdec] at hovf
    simpa only [take_of_length_le hcs_len.le] using take_eight_mem_bfsLevel8 hcs_len.ge hovf
  refine ⟨fun a hovf_l ↦ ?_, fun a hovf_r ↦ ?_⟩
  · have hmem8 := hcs_mem (hovf_l.of_suffix (suffix_cons a _))
    rw [← hdec] at hovf_l
    exact not_isOverlapFreeWord_of_hasOverlapBool (bfs_step8_no_ext cs hmem8 a).1 hovf_l
  · have hmem8 := hcs_mem (hovf_r.of_prefix (prefix_append _ [a]))
    rw [← hdec] at hovf_r
    exact not_isOverlapFreeWord_of_hasOverlapBool (bfs_step8_no_ext cs hmem8 a).2 hovf_r

/-- Every concatenation of `8` binary squares chosen from `baseOverlapFreeSquares` has both left and
right overlap-free extendability equal to `0`. -/
theorem leftOverlapFreeExt_and_rightOverlapFreeExt_eq_zero_of_eight_baseOverlapFreeSquares
    {blocks : List (List Bool)} (hlen : blocks.length = 8)
    (hmem : ∀ s ∈ blocks, s ∈ baseOverlapFreeSquares) :
    leftOverlapFreeExt blocks.flatten = 0 ∧ rightOverlapFreeExt blocks.flatten = 0 := by
  obtain ⟨hl, hr⟩ := not_extendable_flatten_of_eight_baseOverlapFreeSquares hlen hmem
  exact ⟨leftOverlapFreeExt_eq_zero_iff.mpr hl, rightOverlapFreeExt_eq_zero_iff.mpr hr⟩

/-- Explicit `8`-block sequence `ABADABAD` of base overlap-free squares whose concatenation is
overlap-free, witnessing sharpness of the threshold `9`. -/
def eightBaseOverlapFreeSquaresWitness : List (List Bool) :=
  [[false, false], [true, true], [false, false], [true, false, true, true, false, true],
   [false, false], [true, true], [false, false], [true, false, true, true, false, true]]

lemma eightBaseOverlapFreeSquaresWitness_def :
    eightBaseOverlapFreeSquaresWitness =
      [[false, false], [true, true], [false, false], [true, false, true, true, false, true],
       [false, false], [true, true], [false, false], [true, false, true, true, false, true]] := rfl

@[simp, grind =] lemma length_eightBaseOverlapFreeSquaresWitness :
    eightBaseOverlapFreeSquaresWitness.length = 8 := rfl

/-- Every entry of `eightBaseOverlapFreeSquaresWitness` belongs to `baseOverlapFreeSquares`. -/
lemma mem_baseOverlapFreeSquares_of_mem_eightBaseOverlapFreeSquaresWitness
    {s : List Bool} (hs : s ∈ eightBaseOverlapFreeSquaresWitness) :
    s ∈ baseOverlapFreeSquares := by
  simp only [eightBaseOverlapFreeSquaresWitness_def, mem_cons, not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The concatenation of the `8` squares in `eightBaseOverlapFreeSquaresWitness` (`ABADABAD`) is
overlap-free. -/
theorem isOverlapFreeWord_flatten_eightBaseOverlapFreeSquaresWitness :
    IsOverlapFreeWord eightBaseOverlapFreeSquaresWitness.flatten :=
  isOverlapFreeWord_of_hasOverlapBool_eq_false (by decide)

/-- Explicit existence of an `8`-element list of squares in `baseOverlapFreeSquares` whose
concatenation is overlap-free. -/
theorem exists_eight_baseOverlapFreeSquares_isOverlapFreeWord :
    ∃ blocks : List (List Bool),
      blocks.length = 8 ∧
        (∀ s ∈ blocks, s ∈ baseOverlapFreeSquares) ∧
        IsOverlapFreeWord blocks.flatten :=
  ⟨eightBaseOverlapFreeSquaresWitness, length_eightBaseOverlapFreeSquaresWitness,
    fun _ hs ↦ mem_baseOverlapFreeSquares_of_mem_eightBaseOverlapFreeSquaresWitness hs,
    isOverlapFreeWord_flatten_eightBaseOverlapFreeSquaresWitness⟩

end BaseSquareConcatenations

end Papers.arxiv_2605_28570
