module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Azenhas, "The inverse reduction map in
   the quantum Littlewood-Richardson bijection", arXiv:2606.24840,
   https://arxiv.org/abs/2606.24840v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24840.ExpandingGeneral
public import Papers.arxiv_2606_24840.SymplecticColumns

/-!
# Explicit Inverse Reduction for Non-Consecutive Odd-Even Symplectic Columns

Formalizes Theorem `thm:noconsecutive` (Section 3.2, `\eqref{redu:nofactors}`–`\eqref{snail}`)
and worked examples (1)–(3) of Olga Azenhas, *The inverse reduction map in the quantum
Littlewood-Richardson bijection* (`arXiv:2606.24840v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). In example (3), `W_{12}` is repaired to the 12-element prefix
stopping at `24`.
-/

@[expose] public section

namespace Papers.arxiv_2606_24840

open TauCeti Young

/-! ### 1. Gap-width definitions (`\eqref{l:nofactors}`, `\eqref{ells}`) -/

/-- Starting index of the free gap immediately after a column entry `x` (`1` at `x = 0`). -/
def noConsecStart (x : ℕ) : ℕ := if Even x then x + 1 else x + 2

/-- Definitional formula for `noConsecStart`. -/
theorem noConsecStart_def (x : ℕ) : noConsecStart x = if Even x then x + 1 else x + 2 := rfl

/-- Ending threshold `min y (Nat.paritySwap y)` of the free gap strictly before `y`. -/
def noConsecEnd (y : ℕ) : ℕ := if Even y then y - 1 else y

/-- Definitional formula for `noConsecEnd`. -/
theorem noConsecEnd_def (y : ℕ) : noConsecEnd y = if Even y then y - 1 else y := rfl

/-- Maximum available free gap width between consecutive entries `x` and `y`. -/
def noConsecGap (x y : ℕ) : ℕ :=
  if ¬ Even x ∧ Even y then y - x - 3 else if Even x ∧ ¬ Even y then y - x - 1 else y - x - 2

/-- Definitional formula for `noConsecGap`. -/
theorem noConsecGap_def (x y : ℕ) :
    noConsecGap x y = if ¬ Even x ∧ Even y then y - x - 3
      else if Even x ∧ ¬ Even y then y - x - 1 else y - x - 2 := rfl

private theorem noConsecEnd_sub_start (x y : ℕ) :
    noConsecEnd y - noConsecStart x = noConsecGap x y := by
  by_cases hx : Even x <;> by_cases hy : Even y <;>
    simp [noConsecEnd, noConsecStart, noConsecGap, hx, hy] <;> omega

private theorem noConsecGap_zero (y : ℕ) :
    noConsecGap 0 y = if Even y then y - 2 else y - 1 := by
  by_cases hy : Even y <;> simp [noConsecGap, hy]

/-- Auxiliary recursion computing `[l_{i+1}, ..., l_{t+1}]` given remaining capacity `rem`. -/
def noConsecWidthsAux (rem prev : ℕ) : List ℕ → List ℕ
  | [] => [rem]
  | y :: ys => let w := min (noConsecGap prev y) rem; w :: noConsecWidthsAux (rem - w) y ys

/-- Base evaluation of `noConsecWidthsAux`. -/
@[simp] theorem noConsecWidthsAux_nil (rem prev : ℕ) :
    noConsecWidthsAux rem prev [] = [rem] := rfl

/-- Step equation for `noConsecWidthsAux`. -/
theorem noConsecWidthsAux_cons (rem prev y : ℕ) (ys : List ℕ) :
    noConsecWidthsAux rem prev (y :: ys) =
      let w := min (noConsecGap prev y) rem; w :: noConsecWidthsAux (rem - w) y ys := rfl

/-- Gap widths `[l₁, ..., l_{t+1}]` for expanding a non-consecutive column `a` to length `l`
returning `[l]` when `a = []`. -/
def noConsecWidths (l : ℕ) (a : List ℕ) : List ℕ := noConsecWidthsAux (l - a.length) 0 a

/-- Empty-column base case (`t = 0`): `noConsecWidths l [] = [l]`. -/
@[simp] theorem noConsecWidths_nil (l : ℕ) : noConsecWidths l [] = [l] := rfl

/-- Step formula for `noConsecWidths` on a nonempty column `a₁ :: as`. -/
theorem noConsecWidths_cons (l a₁ : ℕ) (as : List ℕ) :
    noConsecWidths l (a₁ :: as) =
      let rem₀ := l - (as.length + 1)
      let w₁ := min (if Even a₁ then a₁ - 2 else a₁ - 1) rem₀
      w₁ :: noConsecWidthsAux (rem₀ - w₁) a₁ as := by
  simp [noConsecWidths, noConsecWidthsAux_cons, noConsecGap_zero]

/-- Definitional formula for `noConsecWidths`. -/
theorem noConsecWidths_def (l : ℕ) (a : List ℕ) :
    noConsecWidths l a = match a with
      | [] => [l]
      | a₁ :: as => let rem₀ := l - (as.length + 1)
        let w₁ := min (if Even a₁ then a₁ - 2 else a₁ - 1) rem₀
        w₁ :: noConsecWidthsAux (rem₀ - w₁) a₁ as := by
  cases a with | nil => rfl | cons a₁ as => exact noConsecWidths_cons l a₁ as

private theorem length_noConsecWidthsAux (rem prev : ℕ) (ys : List ℕ) :
    (noConsecWidthsAux rem prev ys).length = ys.length + 1 := by
  induction ys generalizing rem prev <;> simp [noConsecWidthsAux, *]

/-- `noConsecWidths l a` always has length `a.length + 1`. -/
@[simp] theorem length_noConsecWidths (l : ℕ) (a : List ℕ) :
    (noConsecWidths l a).length = a.length + 1 := length_noConsecWidthsAux _ 0 a

private theorem sum_noConsecWidthsAux (rem prev : ℕ) (ys : List ℕ) :
    (noConsecWidthsAux rem prev ys).sum = rem := by
  induction ys generalizing rem prev with
  | nil => simp
  | cons y ys ih =>
    rw [noConsecWidthsAux_cons, List.sum_cons, ih]; exact Nat.add_sub_cancel' (min_le_right _ _)

/-- The gap widths `noConsecWidths l a` always sum to `l - a.length`. -/
@[simp] theorem sum_noConsecWidths (l : ℕ) (a : List ℕ) :
    (noConsecWidths l a).sum = l - a.length := sum_noConsecWidthsAux _ 0 a

private theorem noConsecGap_spec_of_lt {x y : ℕ} (hxy : x < y) (hx1 : 1 ≤ x)
    (hstep : ¬ Even x → Even y → y - x ≥ 3) :
    noConsecStart x ≤ noConsecEnd y ∧ Even (noConsecGap x y) := by
  rcases Nat.even_or_odd x with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;>
    rcases Nat.even_or_odd y with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · exact ⟨by simp [noConsecStart, noConsecEnd]; omega, ⟨s - r - 1, by simp [noConsecGap]; omega⟩⟩
  · exact ⟨by simp [noConsecStart, noConsecEnd]; omega, ⟨s - r, by simp [noConsecGap]; omega⟩⟩
  · have := hstep (fun ⟨k, hk⟩ ↦ by omega) ⟨s, rfl⟩
    exact ⟨by simp [noConsecStart, noConsecEnd]; omega, ⟨s - r - 2, by simp [noConsecGap]; omega⟩⟩
  · exact ⟨by simp [noConsecStart, noConsecEnd]; omega, ⟨s - r - 1, by simp [noConsecGap]; omega⟩⟩

/-- Exact gap lower bounds on a non-consecutive strict bounded column via `lem_swapping_tfae`. -/
theorem noConsecWidths_gap_bounds {n t : ℕ} {a : List ℕ} (ha : IsStrictBoundedColumn n t a)
    (hno : NoOddEvenPair a) :
    (∀ hne : a ≠ [],
      (Even (a.head hne) → 2 ≤ a.head hne) ∧ (¬ Even (a.head hne) → 1 ≤ a.head hne)) ∧
    ∀ i (hi : i + 1 < a.length),
      (¬ Even a[i] → Even a[i + 1] → a[i + 1] - a[i] ≥ 3) ∧
      ((¬ Even a[i] ∧ ¬ Even a[i + 1] ∨ Even a[i] ∧ Even a[i + 1]) → a[i + 1] - a[i] ≥ 2) ∧
      (Even a[i] → ¬ Even a[i + 1] → a[i + 1] - a[i] ≥ 1) ∧
      noConsecStart a[i] ≤ noConsecEnd a[i + 1] := by
  have hpos : ∀ x ∈ a, 1 ≤ x := fun x hx ↦ (ha.2.2 x hx).1
  have h5 :=
    ((lem_swapping_tfae ha.2.1 hpos).out 1 5).mp (noOddEvenPair_iff_forall_getElem.mp hno)
  refine ⟨fun hne ↦ ⟨fun ⟨r, hr⟩ ↦ by have := hpos _ (List.head_mem hne); omega,
      fun _ ↦ hpos _ (List.head_mem hne)⟩, fun i hi ↦ ?_⟩
  obtain ⟨h3, h2, h1⟩ := h5 i hi
  have hlt := (List.pairwise_iff_getElem.mp ha.2.1) i (i + 1) (by omega) hi (Nat.lt_succ_self i)
  exact ⟨h3, h2, h1, (noConsecGap_spec_of_lt hlt (hpos _ (List.getElem_mem (by omega))) h3).1⟩

private theorem even_mem_noConsecWidthsAux {rem prev : ℕ} (hrem : Even rem) {ys : List ℕ}
    (hp : ys.Pairwise (· < ·)) (hpos : ∀ x ∈ ys, 1 ≤ x) (hno : NoOddEvenPair ys)
    (hprev : prev = 0 ∨ 1 ≤ prev ∧ (prev :: ys).Pairwise (· < ·) ∧ NoOddEvenPair (prev :: ys)) :
    ∀ w ∈ noConsecWidthsAux rem prev ys, Even w := by
  induction ys generalizing rem prev with
  | nil => intro w hw; simp_all
  | cons y ys ih =>
    intro w hw; rw [noConsecWidthsAux_cons, List.mem_cons] at hw; have hy1 := hpos y (by simp)
    have hgap : Even (noConsecGap prev y) := by
      rcases hprev with rfl | ⟨hp1, hpp, hpno⟩
      · rw [noConsecGap_zero]; rcases Nat.even_or_odd y with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨r, rfl⟩ hn]; exact ⟨r - 1, by omega⟩
        · rw [ite_eq_right_iff.mpr fun he ↦ absurd he fun ⟨k, hk⟩ ↦ by omega]; exact ⟨r, by omega⟩
      · have hpc := (noOddEvenPair_iff_parity_cases hpp
          (fun z hz ↦ (List.mem_cons.mp hz).elim (fun e ↦ e ▸ hp1) (hpos z))).mp hpno 0 (by simp)
        exact (noConsecGap_spec_of_lt ((List.pairwise_cons.mp hpp).1 y (by simp)) hp1 hpc.1).2
    have hmin : Even (min (noConsecGap prev y) rem) := by
      rcases min_cases (noConsecGap prev y) rem with ⟨h, _⟩ | ⟨h, _⟩ <;> rwa [h]
    rcases hw with rfl | hw_tail
    · exact hmin
    · rcases hrem with ⟨r, rfl⟩; rcases hmin with ⟨s, hs⟩
      exact ih ⟨r - s, by omega⟩ (List.pairwise_cons.mp hp).2 (fun z hz ↦ hpos z (by simp [hz]))
        (hno.sublist (List.sublist_cons_self y _)) (Or.inr ⟨hy1, hp, hno⟩) w hw_tail

/-- Under `Even (l - t)` and `NoOddEvenPair a`, every entry of `noConsecWidths l a` is even. -/
theorem even_mem_noConsecWidths {n l t : ℕ} {a : List ℕ}
    (ha : IsStrictBoundedColumn n t a) (heven : Even (l - t)) (hno : NoOddEvenPair a) :
    ∀ w ∈ noConsecWidths l a, Even w :=
  even_mem_noConsecWidthsAux (ha.1.symm ▸ heven) ha.2.1 (fun x hx ↦ (ha.2.2 x hx).1) hno
    (Or.inl rfl)

private theorem noConsecWidthsAux_getElem_lt {rem prev : ℕ} {ys : List ℕ} {i : ℕ}
    (hi : i < ys.length) :
    (noConsecWidthsAux rem prev ys)[i]'(by rw [length_noConsecWidthsAux]; omega) =
      min (noConsecGap ((prev :: ys)[i]'(by simp; omega)) ys[i])
        (rem - ((noConsecWidthsAux rem prev ys).take i).sum) := by
  induction i generalizing rem prev ys with
  | zero => cases ys with | nil => simp at hi | cons _ _ => simp [noConsecWidthsAux]
  | succ i ih => cases ys with | nil => simp at hi | cons _ _ =>
    simp only [noConsecWidthsAux_cons, List.getElem_cons_succ, List.take_succ_cons, List.sum_cons]
    rw [ih (by simpa using hi), Nat.sub_sub]

/-- First width `l₁ = (noConsecWidths l a)[0]`. -/
theorem getElem_noConsecWidths_zero {l : ℕ} {a : List ℕ} :
    (noConsecWidths l a)[0]'(by rw [length_noConsecWidths]; omega) = match a with
      | [] => l | a₁ :: _ => min (if Even a₁ then a₁ - 2 else a₁ - 1) (l - a.length) := by
  cases a <;> simp [noConsecWidths_cons]

/-- Intermediate widths `l_{i+1} = (noConsecWidths l a)[i]` (`1 ≤ i < a.length`). -/
theorem getElem_noConsecWidths_succ {l : ℕ} {a : List ℕ} {i : ℕ} (hi0 : 1 ≤ i)
    (hi : i < a.length) :
    (noConsecWidths l a)[i]'(by rw [length_noConsecWidths]; omega) =
      min (noConsecGap (a[i - 1]'(by omega)) a[i])
        (l - a.length - ((noConsecWidths l a).take i).sum) := by
  cases a with | nil => simp at hi | cons a₁ as =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    simp only [noConsecWidths_cons, List.getElem_cons_succ, List.length_cons,
      List.take_succ_cons, List.sum_cons]
    rw [noConsecWidthsAux_getElem_lt (by simpa using hi), Nat.sub_sub]; cases j <;> rfl

/-- Trailing width `l_{t+1} = (noConsecWidths l a)[a.length] = l - t - ∑_{i=1}^t l_i`. -/
theorem getElem_noConsecWidths_last {l : ℕ} {a : List ℕ} :
    (noConsecWidths l a)[a.length]'(by rw [length_noConsecWidths]; omega) =
      l - a.length - ((noConsecWidths l a).take a.length).sum := by
  have hlen := length_noConsecWidths l a
  have hsum := congrArg List.sum (List.take_append_drop a.length (noConsecWidths l a))
  rw [sum_noConsecWidths, List.sum_append, List.drop_eq_getElem_cons (by omega),
    List.drop_of_length_le (by omega), List.sum_singleton] at hsum; omega

/-- Upper bound `noConsecWidths[i] ≤ noConsecGap a[i-1] a[i]` for `1 ≤ i < a.length`. -/
theorem getElem_noConsecWidths_le_gap {l : ℕ} {a : List ℕ} {i : ℕ} (hi0 : 1 ≤ i)
    (hi : i < a.length) :
    (noConsecWidths l a)[i]'(by rw [length_noConsecWidths]; omega) ≤
      noConsecGap (a[i - 1]'(by omega)) a[i] :=
  (getElem_noConsecWidths_succ hi0 hi).symm ▸ min_le_left _ _

/-! ### 2. Segment construction `T₀ T₁ ⋯ Tₜ` (`\eqref{inverseredu:nofactors}`) -/

/-- Expanded segment `T_i`: `[x]` followed by `width` consecutive entries starting at
`noConsecStart x`. -/
def noConsecSegment (x width : ℕ) : List ℕ := [x] ++ List.range' (noConsecStart x) width

/-- Definitional formula for `noConsecSegment`. -/
theorem noConsecSegment_def (x width : ℕ) :
    noConsecSegment x width = [x] ++ List.range' (if Even x then x + 1 else x + 2) width := rfl

/-- Evaluation of `noConsecSegment` at even `x`. -/
theorem noConsecSegment_even {x width : ℕ} (hx : Even x) :
    noConsecSegment x width = [x] ++ List.range' (x + 1) width := by
  rw [noConsecSegment_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Evaluation of `noConsecSegment` at odd `x`. -/
theorem noConsecSegment_odd {x width : ℕ} (hx : ¬ Even x) :
    noConsecSegment x width = [x] ++ List.range' (x + 2) width := by
  rw [noConsecSegment_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx]

/-- Evaluation of `noConsecSegment` at zero width. -/
@[simp] theorem noConsecSegment_zero (x : ℕ) : noConsecSegment x 0 = [x] := by
  simp [noConsecSegment]

/-- Length of `noConsecSegment x width` is `width + 1`. -/
@[simp] theorem length_noConsecSegment (x width : ℕ) :
    (noConsecSegment x width).length = width + 1 := by simp [noConsecSegment]

/-- Explicit segment-concatenation expansion column `T₀ T₁ ⋯ Tₜ`. -/
def noConsecExpandCol (l : ℕ) (a : List ℕ) : List ℕ :=
  let ws := noConsecWidths l a
  List.range' 1 ws.head! ++ (List.zipWith noConsecSegment a ws.tail).flatten

/-- Definitional formula for `noConsecExpandCol`. -/
theorem noConsecExpandCol_def (l : ℕ) (a : List ℕ) :
    noConsecExpandCol l a = let ws := noConsecWidths l a
      List.range' 1 ws.head! ++ (List.zipWith noConsecSegment a ws.tail).flatten := rfl

/-- Empty-column reduction (`t = 0`): `noConsecExpandCol l [] = List.range' 1 l`. -/
@[simp] theorem noConsecExpandCol_nil (l : ℕ) :
    noConsecExpandCol l [] = List.range' 1 l := by simp [noConsecExpandCol]

private theorem length_flatten_zipWith_noConsecSegment (xs ws : List ℕ)
    (hlen : ws.length = xs.length) :
    (List.zipWith noConsecSegment xs ws).flatten.length = ws.sum + xs.length := by
  induction xs generalizing ws with
  | nil => simp [List.eq_nil_of_length_eq_zero hlen]
  | cons x xs ih => cases ws with | nil => simp at hlen | cons w ws =>
    simp only [List.length_cons, List.zipWith_cons_cons, List.flatten_cons, List.length_append,
      length_noConsecSegment, List.sum_cons] at hlen ⊢
    rw [ih ws (by omega)]; omega

/-- Length identity `\ell(T₀ T₁ ⋯ Tₜ) = l` whenever `a.length ≤ l`. -/
theorem length_noConsecExpandCol {l : ℕ} {a : List ℕ} (htl : a.length ≤ l) :
    (noConsecExpandCol l a).length = l := by
  rw [noConsecExpandCol_def, List.length_append, List.length_range']
  cases hws : noConsecWidths l a with
  | nil => have := length_noConsecWidths l a; simp [hws] at this
  | cons w₀ ws' =>
    have hlen_ws := hws ▸ length_noConsecWidths l a
    have hsum_ws := hws ▸ sum_noConsecWidths l a
    simp only [List.length_cons] at hlen_ws
    simp only [List.head!_cons, List.tail_cons, List.sum_cons] at hsum_ws ⊢
    rw [length_flatten_zipWith_noConsecSegment a ws' (by omega)]; omega

/-! ### 3. Block-free pool identification and segment equivalence -/

private theorem pairwise_lt_range' (u len : ℕ) : (List.range' u len).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.mpr fun _ _ _ _ hij ↦ by simp; omega

private theorem eq_of_pairwise_lt_of_mem_iff_local {a b : List ℕ} (ha : a.Pairwise (· < ·))
    (hb : b.Pairwise (· < ·)) (hmem : ∀ x : ℕ, x ∈ a ↔ x ∈ b) : a = b :=
  ((List.perm_ext_iff_of_nodup ha.nodup hb.nodup).mpr hmem).eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ absurd (lt_trans h1 h2) (lt_irrefl _)) ha hb

/-- Under `NoOddEvenPair a`, `decomposeCol a` has no paired consecutive blocks. -/
theorem blocks_decomposeCol_eq_nil_of_noOddEvenPair {a : List ℕ} (hno : NoOddEvenPair a) :
    (decomposeCol a).blocks = [] := by
  have hpos : ∀ (p : ℕ → Bool) (f : ℕ) (xs : List ℕ) {blk : PairedBlock},
      blk ∈ decomposeBlocksFuel p f xs → 1 ≤ blk.len := by
    intro p f xs; induction f generalizing xs with
    | zero => intro _ h; simp at h
    | succ f ih => intro blk h; cases xs with | nil => simp at h | cons _ _ =>
      rw [decomposeBlocksFuel_succ_cons] at h; split_ifs at h
      · rcases List.mem_cons.mp h with rfl | hr <;> [exact Nat.le_add_left 1 _; exact ih _ hr]
      · exact ih _ h
  by_contra hne; obtain ⟨blk, bs, hcons⟩ := List.exists_cons_of_ne_nil hne
  have hmem : blk ∈ (decomposeCol a).blocks := hcons ▸ by simp
  have hmem_p : blk.start ∈ pairedSet a := by
    rw [pairedSet_eq_blocks_flatten, hcons, List.map_cons, List.flatten_cons, List.mem_append]
    exact Or.inl (List.mem_range'.mpr ⟨0, hpos _ _ _ (decomposeCol_def a ▸ hmem), by simp⟩)
  exact (mem_pairedSet_iff.mp hmem_p).elim (hno blk.start)

/-- Under `NoOddEvenPair a`, `capAt a l u = l - a.length` everywhere. -/
theorem capAt_eq_sub_of_noOddEvenPair (l : ℕ) {a : List ℕ} (hno : NoOddEvenPair a) (u : ℕ) :
    capAt a l u = l - a.length :=
  capAt_eq_sub_of_ge_all a l u fun j ↦ False.elim (by
    have hlen := congrArg List.length (blocks_decomposeCol_eq_nil_of_noOddEvenPair hno)
    have hlt := j.isLt; simp only [List.length_nil] at hlen; omega)

private theorem greedyPickPairs_const_cap {cap : ℕ → ℕ} {C : ℕ} (h : ∀ x, cap x = C)
    (hC : Even C) (ps : List (ℕ × ℕ)) (acc : ℕ) (hacc : Even acc) :
    greedyPickPairs cap ps acc = ps.take ((C - acc) / 2) := by
  rcases hC with ⟨r, rfl⟩; rcases hacc with ⟨s, rfl⟩
  induction ps generalizing s with
  | nil => simp
  | cons p ps ih =>
    rw [greedyPickPairs_cons, h p.1]; split_ifs
    · rw [show (r + r - (s + s)) / 2 = (r + r - (s + 1 + (s + 1))) / 2 + 1 by omega,
        List.take_succ_cons, show s + s + 2 = s + 1 + (s + 1) by omega, ih (s + 1)]
    · simp [ih s, show (r + r - (s + s)) / 2 = 0 by omega]

/-- Under `Even (l - a.length)` and `NoOddEvenPair a`, `expPool n l a` is the prefix `(freePool
n a).take (l - a.length)`. -/
theorem expPool_eq_take_freePool_of_noOddEvenPair {n l : ℕ} {a : List ℕ}
    (heven : Even (l - a.length)) (hno : NoOddEvenPair a) :
    expPool n l a = (freePool n a).take (l - a.length) := by
  rcases heven with ⟨r, hr⟩; have h2 : l - a.length = 2 * r := by omega
  have hcap : ∀ u, capAt a l u = 2 * r := fun u ↦ (capAt_eq_sub_of_noOddEvenPair l hno u).trans h2
  rw [expPool_def, expPoolPairs_def,
    greedyPickPairs_const_cap hcap ⟨r, by omega⟩ _ 0 Even.zero, Nat.sub_zero,
    show 2 * r / 2 = r by omega, ← take_two_mul_freePool_eq_flatMap, ← h2]

private theorem lt_paritySwap_of_start_le {x z : ℕ} (h : noConsecStart x ≤ z) :
    x < z ∧ x < Nat.paritySwap z := by
  by_cases hx : Even x <;> by_cases hz : Even z <;> simp only [noConsecStart, hx, ↓reduceIte] at h
  · rw [Nat.paritySwap_apply_even hz]
    have : z ≠ x + 1 := fun e ↦ (Nat.even_add_one.mp (e ▸ hz)) hx; omega
  · rw [Nat.paritySwap_apply_odd hz]; omega
  · rw [Nat.paritySwap_apply_even hz]; omega
  · rw [Nat.paritySwap_apply_odd hz]; omega

private theorem lt_end_imp_lt_paritySwap {y z : ℕ} (hy : 1 ≤ y) (h : z < noConsecEnd y) :
    z < y ∧ Nat.paritySwap z < y := by
  by_cases hy_e : Even y <;> by_cases hz_e : Even z <;>
    simp only [noConsecEnd, hy_e, ↓reduceIte] at h
  · rw [Nat.paritySwap_apply_even hz_e]; omega
  · rw [Nat.paritySwap_apply_odd hz_e]; omega
  · rw [Nat.paritySwap_apply_even hz_e]; omega
  · rw [Nat.paritySwap_apply_odd hz_e]
    have : z + 1 ≠ y := fun e ↦ hy_e (e ▸ Nat.even_add_one.mpr hz_e); omega

private theorem freePool_filter_ge_nil {n prev : ℕ} {a : List ℕ}
    (hprev : noConsecStart prev ≤ 2 * n + 1) (ha_le : ∀ x ∈ a, x ≤ prev) :
    (freePool n a).filter (fun z ↦ decide (noConsecStart prev ≤ z)) =
      List.range' (noConsecStart prev) (2 * n + 1 - noConsecStart prev) := by
  refine eq_of_pairwise_lt_of_mem_iff_local ((pairwise_lt_freePool n a).filter _)
    (pairwise_lt_range' _ _) fun z ↦ ?_
  simp only [List.mem_filter, decide_eq_true_eq, mem_freePool_iff, List.mem_range']
  have hs1 : 1 ≤ noConsecStart prev := by by_cases he : Even prev <;> simp [noConsecStart, he]
  refine ⟨fun ⟨⟨_, hz2, _, _⟩, hz⟩ ↦ ⟨z - noConsecStart prev, by omega, by omega⟩,
    fun ⟨k, _, _⟩ ↦ ?_⟩
  have hlt := lt_paritySwap_of_start_le (x := prev) (z := z) (by omega)
  exact ⟨⟨by omega, by omega, fun hm ↦ by have := ha_le _ hm; omega,
    fun hm ↦ by have := ha_le _ hm; omega⟩, by omega⟩

private theorem freePool_filter_ge_cons {n prev y : ℕ} {a : List ℕ} (hy_mem : y ∈ a)
    (hy1 : 1 ≤ y) (hy2 : y ≤ 2 * n) (hle : noConsecStart prev ≤ noConsecEnd y)
    (hsplit : ∀ x ∈ a, x ≤ prev ∨ y ≤ x) :
    (freePool n a).filter (fun z ↦ decide (noConsecStart prev ≤ z)) =
      List.range' (noConsecStart prev) (noConsecGap prev y) ++
        (freePool n a).filter (fun z ↦ decide (noConsecStart y ≤ z)) := by
  have hes : noConsecEnd y < noConsecStart y := by
    by_cases he : Even y <;> simp [noConsecEnd, noConsecStart, he]
  have hgap := noConsecEnd_sub_start prev y
  refine eq_of_pairwise_lt_of_mem_iff_local ((pairwise_lt_freePool n a).filter _)
    (List.pairwise_append.mpr ⟨pairwise_lt_range' _ _, (pairwise_lt_freePool n a).filter _,
      fun u hu v hv ↦ by
        rw [List.mem_range'] at hu; rw [List.mem_filter, decide_eq_true_eq] at hv; omega⟩)
    fun z ↦ ?_
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, List.mem_range',
    mem_freePool_iff]
  refine ⟨fun ⟨hzf, hzp⟩ ↦ ?_, ?_⟩
  · have hcond : z < noConsecEnd y ∨ noConsecStart y ≤ z := by
      have hne1 : z ≠ y := fun e ↦ hzf.2.2.1 (e.symm ▸ hy_mem)
      have hne2 : Nat.paritySwap z ≠ y := fun e ↦ hzf.2.2.2 (e.symm ▸ hy_mem)
      have hsw : Nat.paritySwap z = y ↔ z = Nat.paritySwap y :=
        ⟨fun h ↦ h ▸ (paritySwap_involutive_nat z).symm, fun h ↦ h ▸ paritySwap_involutive_nat y⟩
      by_cases hye : Even y <;>
        simp [noConsecEnd, noConsecStart, hye, hsw] at hne1 hne2 ⊢ <;> omega
    exact hcond.elim (fun hlt ↦ Or.inl ⟨z - noConsecStart prev, by omega, by omega⟩)
      fun hge ↦ Or.inr ⟨hzf, hge⟩
  · rintro (⟨k, hk, hzk⟩ | ⟨hzf, hzy⟩)
    · have hs1 : 1 ≤ noConsecStart prev := by by_cases he : Even prev <;> simp [noConsecStart, he]
      have h1 := lt_paritySwap_of_start_le (x := prev) (z := z) (by omega)
      have h2 := lt_end_imp_lt_paritySwap hy1 (z := z) (by omega)
      have hend_le : noConsecEnd y ≤ y := by by_cases he : Even y <;> simp [noConsecEnd, he]
      refine ⟨⟨by omega, by omega, fun hm ↦ ?_, fun hm ↦ ?_⟩, by omega⟩ <;>
        rcases hsplit _ hm with h | h <;> omega
    · exact ⟨hzf, by omega⟩

private theorem take_range'_eq_range'_min (u len k : ℕ) :
    (List.range' u len).take k = List.range' u (min len k) := by
  induction len generalizing u k with
  | zero => simp
  | succ len ih => cases k with | zero => simp | succ k =>
    rw [show min (len + 1) (k + 1) = min len k + 1 by omega, List.range'_succ, List.range'_succ,
      List.take_succ_cons, ih]

private theorem take_freePool_filter_eq_zip {n t rem prev : ℕ} {a ys : List ℕ}
    (ha : IsStrictBoundedColumn n t a) (hno : NoOddEvenPair a)
    (hcut : a.filter (fun x ↦ decide (prev < x)) = ys)
    (hprev_le : noConsecStart prev ≤ 2 * n + 1)
    (hprev_lt : ys = [] ∨ ∃ y ys', ys = y :: ys' ∧ noConsecStart prev ≤ noConsecEnd y)
    (hrem : rem ≤ ((freePool n a).filter (fun z ↦ decide (noConsecStart prev ≤ z))).length) :
    ((freePool n a).filter (fun z ↦ decide (noConsecStart prev ≤ z))).take rem =
      (List.zipWith (fun x w ↦ List.range' (noConsecStart x) w) (prev :: ys)
        (noConsecWidthsAux rem prev ys)).flatten := by
  induction ys generalizing rem prev with
  | nil =>
    have ha_le : ∀ x ∈ a, x ≤ prev := fun x hx ↦ by
      by_contra! h; have : x ∈ ([] : List ℕ) := hcut ▸ List.mem_filter.mpr ⟨hx, decide_eq_true h⟩
      simp at this
    rw [freePool_filter_ge_nil hprev_le ha_le, List.length_range'] at hrem
    rw [freePool_filter_ge_nil hprev_le ha_le]
    simp [take_range'_eq_range'_min, min_eq_right hrem]
  | cons y ys ih =>
    have hy_filt := List.mem_filter.mp (hcut.symm ▸ (by simp : y ∈ y :: ys))
    have hy_mem : y ∈ a := hy_filt.1; have hpy : prev < y := decide_eq_true_eq.mp hy_filt.2
    have hyb := ha.2.2 y hy_mem
    have hy_pair : (y :: ys).Pairwise (· < ·) := hcut ▸ ha.2.1.filter _
    have hle : noConsecStart prev ≤ noConsecEnd y :=
      hprev_lt.elim (fun h ↦ by cases h) fun ⟨_, _, heq, hle'⟩ ↦ by cases heq; exact hle'
    have hsp : ∀ x ∈ a, x ≤ prev ∨ y ≤ x := fun x hx ↦ by
      by_cases hpx : prev < x
      · have hm : x ∈ y :: ys := hcut ▸ List.mem_filter.mpr ⟨hx, decide_eq_true hpx⟩
        exact Or.inr ((List.mem_cons.mp hm).elim (fun e ↦ e ▸ le_rfl)
          fun hx' ↦ ((List.pairwise_cons.mp hy_pair).1 x hx').le)
      · exact Or.inl (by omega)
    have hfg := freePool_filter_ge_cons hy_mem hyb.1 hyb.2 hle hsp
    rw [hfg, List.length_append, List.length_range'] at hrem
    rw [hfg, List.take_append, take_range'_eq_range'_min, List.length_range',
      noConsecWidthsAux_cons, List.zipWith_cons_cons, List.flatten_cons]
    have hcut' : a.filter (fun x ↦ decide (y < x)) = ys := by
      have hf : (y :: ys).filter (fun x ↦ decide (y < x)) = ys := by
        simp [List.filter_eq_self.mpr fun x hx ↦
          decide_eq_true ((List.pairwise_cons.mp hy_pair).1 x hx)]
      rw [← hf, ← hcut, List.filter_filter]
      exact List.filter_congr fun x _ ↦ Bool.eq_iff_iff.mpr <| by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨fun h ↦ ⟨h, by omega⟩, And.left⟩
    have hnext : ys = [] ∨ ∃ y₂ ys₂, ys = y₂ :: ys₂ ∧ noConsecStart y ≤ noConsecEnd y₂ := by
      cases ys with | nil => exact Or.inl rfl | cons y₂ ys₂ =>
        have hy_lt : y < y₂ := (List.pairwise_cons.mp hy_pair).1 y₂ (by simp)
        refine Or.inr ⟨y₂, ys₂, rfl, (noConsecGap_spec_of_lt hy_lt hyb.1 fun hodd ⟨s, hs⟩ ↦ ?_).1⟩
        have hy₂_mem : y₂ ∈ a := (List.mem_filter.mp (hcut'.symm ▸ (by simp : y₂ ∈ y₂ :: ys₂))).1
        have hne : y₂ ≠ y + 1 := fun heq ↦
          hno y hy_mem (by rw [Nat.paritySwap_apply_odd hodd, ← heq]; exact hy₂_mem)
        obtain ⟨r, hr⟩ := (Nat.even_or_odd y).resolve_left hodd; omega
    have hy_start : noConsecStart y ≤ 2 * n + 1 := by
      by_cases he : Even y <;> [simp [noConsecStart, he];
        (have := lt_of_le_of_ne hyb.2 fun h ↦ he (h ▸ even_two_mul n); simp [noConsecStart, he])]
      all_goals omega
    have ih' := ih hcut' hy_start hnext (by omega : rem - noConsecGap prev y ≤ _)
    rw [show rem - noConsecGap prev y = rem - min (noConsecGap prev y) rem by omega] at ih' ⊢
    rw [ih']

private theorem take_freePool_eq_zip_noConsecWidths {n l t : ℕ} {a : List ℕ}
    (ha : IsStrictBoundedColumn n t a) (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (hno : NoOddEvenPair a) :
    (freePool n a).take (l - t) = List.range' 1 ((noConsecWidths l a).head!) ++
      (List.zipWith (fun x w ↦ List.range' (noConsecStart x) w)
        a (noConsecWidths l a).tail).flatten := by
  have hfilt : (freePool n a).filter (fun z ↦ decide (noConsecStart 0 ≤ z)) = freePool n a :=
    List.filter_eq_self.mpr fun z hz ↦ by
      simpa [show noConsecStart 0 = 1 from rfl] using (mem_freePool_bounds hz).1
  have hpool_len := length_freePool_eq_of_noOddEvenPair ha hno
  have := (le_min_iff.mp ht).1; have := (le_min_iff.mp ht).2
  have hlt0 : a = [] ∨ ∃ y ys', a = y :: ys' ∧ noConsecStart 0 ≤ noConsecEnd y := by
    cases a with | nil => exact Or.inl rfl | cons a₁ as =>
      refine Or.inr ⟨a₁, as, rfl, ?_⟩; have ha₁ := (ha.2.2 a₁ (by simp)).1
      by_cases he : Even a₁ <;> [rcases he with ⟨r, rfl⟩; skip]
      · simp [noConsecStart, noConsecEnd, show Even (r + r) from ⟨r, rfl⟩]; omega
      · simpa [noConsecStart, noConsecEnd, he] using ha₁
  have hzip := take_freePool_filter_eq_zip (n := n) (rem := l - t) (prev := 0) ha hno
    (List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (ha.2.2 x hx).1)
    (by simp [noConsecStart]) hlt0 (by rw [hfilt]; omega)
  rw [hfilt] at hzip; conv_rhs at hzip => rw [← ha.1]
  cases hws : noConsecWidths l a with
  | nil => have := length_noConsecWidths l a; simp [hws] at this
  | cons w₀ ws' =>
    have hws' : noConsecWidthsAux (l - a.length) 0 a = w₀ :: ws' := hws
    rw [hws', List.zipWith_cons_cons, List.flatten_cons] at hzip
    simpa [hws, show noConsecStart 0 = 1 from rfl] using hzip

private theorem pairwise_lt_flatten_noConsecWidthsAux (rem prev : ℕ) (ys : List ℕ)
    (hp : (prev :: ys).Pairwise (· < ·)) :
    let L := (List.zipWith noConsecSegment (prev :: ys) (noConsecWidthsAux rem prev ys)).flatten
    L.Pairwise (· < ·) ∧ ∀ z ∈ L, prev ≤ z := by
  induction ys generalizing rem prev with
  | nil =>
    have hst : prev < noConsecStart prev := by
      by_cases he : Even prev <;> simp [noConsecStart, he]
    simp only [noConsecWidthsAux_nil, List.zipWith_cons_cons, List.zipWith_nil_left,
      List.flatten_cons, List.flatten_nil, List.append_nil, noConsecSegment,
      List.singleton_append]
    exact ⟨List.pairwise_cons.mpr ⟨fun u hu ↦ by rw [List.mem_range'] at hu; omega,
      pairwise_lt_range' _ _⟩, fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ h.symm.le)
      (fun h ↦ by rw [List.mem_range'] at h; omega)⟩
  | cons y ys ih =>
    have hpy : prev < y := (List.pairwise_cons.mp hp).1 y (by simp)
    obtain ⟨ih_pair, ih_ge⟩ :=
      ih (rem - min (noConsecGap prev y) rem) y (List.pairwise_cons.mp hp).2
    have hsub := noConsecEnd_sub_start prev y
    have hend : noConsecEnd y ≤ y := by by_cases he : Even y <;> simp [noConsecEnd, he]
    have hst : prev < noConsecStart prev := by
      by_cases he : Even prev <;> simp [noConsecStart, he]
    have hseg_p : (noConsecSegment prev (min (noConsecGap prev y) rem)).Pairwise (· < ·) := by
      rw [noConsecSegment, List.singleton_append, List.pairwise_cons]
      exact ⟨fun u hu ↦ by rw [List.mem_range'] at hu; omega, pairwise_lt_range' _ _⟩
    have hseg_b : ∀ z ∈ noConsecSegment prev (min (noConsecGap prev y) rem),
        prev ≤ z ∧ z < y := by
      intro z hz; simp only [noConsecSegment, List.singleton_append, List.mem_cons,
        List.mem_range'] at hz
      rcases hz with rfl | ⟨k, hk, rfl⟩
      · exact ⟨le_rfl, hpy⟩
      · have := min_le_left (noConsecGap prev y) rem; omega
    rw [noConsecWidthsAux_cons, List.zipWith_cons_cons, List.flatten_cons]
    refine ⟨List.pairwise_append.mpr ⟨hseg_p, ih_pair, fun u hu v hv ↦
      lt_of_lt_of_le (hseg_b u hu).2 (ih_ge v hv)⟩, fun z hz ↦
      (List.mem_append.mp hz).elim (fun h ↦ (hseg_b z h).1) fun h ↦ le_trans hpy.le (ih_ge z h)⟩

private theorem mem_flatten_zipWith_noConsecSegment_iff (a ws : List ℕ)
    (hlen : ws.length = a.length) (z : ℕ) :
    z ∈ (List.zipWith noConsecSegment a ws).flatten ↔
      z ∈ a ∨ z ∈ (List.zipWith (fun x w ↦ List.range' (noConsecStart x) w) a ws).flatten := by
  induction a generalizing ws with
  | nil => simp
  | cons x xs ih => cases ws with | nil => simp at hlen | cons w ws =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.zipWith_cons_cons, List.flatten_cons, List.mem_append, noConsecSegment,
      List.mem_cons, List.not_mem_nil, or_false, ih ws hlen]; tauto

private theorem pairwise_lt_noConsecExpandCol {n l t : ℕ} {a : List ℕ}
    (ha : IsStrictBoundedColumn n t a) : (noConsecExpandCol l a).Pairwise (· < ·) := by
  have hp0 : (0 :: a).Pairwise (· < ·) :=
    List.pairwise_cons.mpr ⟨fun x hx ↦ (ha.2.2 x hx).1, ha.2.1⟩
  have hflat := (pairwise_lt_flatten_noConsecWidthsAux (l - a.length) 0 a hp0).1
  cases hws : noConsecWidths l a with
  | nil => have := length_noConsecWidths l a; simp [hws] at this
  | cons w₀ ws' =>
    have hws' : noConsecWidthsAux (l - a.length) 0 a = w₀ :: ws' := hws
    rw [hws', List.zipWith_cons_cons, List.flatten_cons, noConsecSegment,
      show noConsecStart 0 = 1 from rfl, List.singleton_append, List.cons_append] at hflat
    simpa [noConsecExpandCol_def, hws] using (List.pairwise_cons.mp hflat).2

/-- **Segment-concatenation expansion equals `expCol`**: under `NoOddEvenPair a`,
`noConsecExpandCol l a = expCol n l a`. -/
theorem noConsecExpandCol_eq_expCol {n l t : ℕ} {a : List ℕ}
    (ha : IsStrictBoundedColumn n t a) (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (heven : Even (l - t)) (hno : NoOddEvenPair a) : noConsecExpandCol l a = expCol n l a := by
  have htake := take_freePool_eq_zip_noConsecWidths ha hl ht hno
  have hexp := expPool_eq_take_freePool_of_noOddEvenPair (n := n) (l := l) (ha.1.symm ▸ heven) hno
  rw [ha.1] at hexp
  have hlen_ws : (noConsecWidths l a).tail.length = a.length := by
    have := length_noConsecWidths l a
    cases hws : noConsecWidths l a <;> simp [hws] at this ⊢; omega
  refine eq_of_pairwise_lt_of_mem_iff_local (pairwise_lt_noConsecExpandCol ha)
    (pairwise_lt_expCol n l a) fun z ↦ ?_
  rw [noConsecExpandCol_def, List.mem_append, mem_flatten_zipWith_noConsecSegment_iff a _ hlen_ws,
    mem_expCol_iff ha, hexp, htake, List.mem_append]; tauto

/-- `noConsecExpandCol l a` is a strict bounded column of length `l` in `{1, …, 2n}`. -/
theorem isStrictBoundedColumn_noConsecExpandCol {n l t : ℕ} {a : List ℕ}
    (ha : IsStrictBoundedColumn n t a) (hsym : IsSymplecticCol a) (hl : l ≤ 2 * n)
    (ht : t ≤ min l (2 * n - l)) (heven : Even (l - t)) (hno : NoOddEvenPair a) :
    IsStrictBoundedColumn n l (noConsecExpandCol l a) :=
  noConsecExpandCol_eq_expCol ha hl ht heven hno ▸
    isStrictBoundedColumn_expCol ha hsym hl ht heven

/-- Under `NoOddEvenPair a`, `remCol (noConsecExpandCol l a) = (freePool n a).take (l - t)`. -/
theorem remCol_noConsecExpandCol {n l t : ℕ} {a : List ℕ}
    (ha : IsStrictBoundedColumn n t a) (hsym : IsSymplecticCol a) (hl : l ≤ 2 * n)
    (ht : t ≤ min l (2 * n - l)) (heven : Even (l - t)) (hno : NoOddEvenPair a) :
    remCol (noConsecExpandCol l a) = (freePool n a).take (l - t) := by
  rw [noConsecExpandCol_eq_expCol ha hl ht heven hno, remCol_expCol ha hsym hl ht heven,
    expPool_eq_take_freePool_of_noOddEvenPair (ha.1.symm ▸ heven) hno, ha.1]

/-- Under `NoOddEvenPair a`, `redCol (noConsecExpandCol l a) = a`. -/
theorem redCol_noConsecExpandCol {n l t : ℕ} {a : List ℕ}
    (ha : IsStrictBoundedColumn n t a) (hsym : IsSymplecticCol a) (hl : l ≤ 2 * n)
    (ht : t ≤ min l (2 * n - l)) (heven : Even (l - t)) (hno : NoOddEvenPair a) :
    redCol (noConsecExpandCol l a) = a :=
  noConsecExpandCol_eq_expCol ha hl ht heven hno ▸ redCol_expCol ha hsym hl ht heven

/-! ### 4. Theorem `thm:noconsecutive` and `1 ≤ t` `dropLast` transition -/

/-- Explicit single-column tableau `BoundedSSYT (2 * n) (YoungDiagram.vertical l)` realized by
`noConsecExpandCol l G.1.colList` when `NoOddEvenPair G.1.colList`. -/
def noConsecExpandTableau {n l t : ℕ} (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (heven : Even (l - t)) (G : SymplecticTableau n (YoungDiagram.vertical t))
    (hno : NoOddEvenPair G.1.colList) : BoundedSSYT (2 * n) (YoungDiagram.vertical l) :=
  ofColList (isStrictBoundedColumn_noConsecExpandCol G.1.isStrictBoundedColumn_colList
    (BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp G.2) hl ht heven hno)

/-- The 1-based column entries of `noConsecExpandTableau` equal `noConsecExpandCol`. -/
@[simp] theorem colList_noConsecExpandTableau {n l t : ℕ} (hl : l ≤ 2 * n)
    (ht : t ≤ min l (2 * n - l)) (heven : Even (l - t))
    (G : SymplecticTableau n (YoungDiagram.vertical t)) (hno : NoOddEvenPair G.1.colList) :
    (noConsecExpandTableau hl ht heven G hno).colList = noConsecExpandCol l G.1.colList := by
  simp [noConsecExpandTableau]

/-- Equality of `noConsecExpandTableau` with `exp hl ⟨⟨t, ht, heven⟩, G⟩`. -/
theorem noConsecExpandTableau_eq_exp {n l t : ℕ} (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (heven : Even (l - t)) (G : SymplecticTableau n (YoungDiagram.vertical t))
    (hno : NoOddEvenPair G.1.colList) :
    noConsecExpandTableau hl ht heven G hno = exp hl ⟨⟨t, ht, heven⟩, G⟩ := by
  refine (boundedSSYTColEquiv n l).injective (Subtype.ext ?_)
  simp only [boundedSSYTColEquiv_apply, colList_noConsecExpandTableau, exp_def,
    colList_expColTableau]
  exact noConsecExpandCol_eq_expCol G.1.isStrictBoundedColumn_colList hl ht heven hno

/-- **Non-consecutive inverse reduction theorem**: segment concatenation `noConsecExpandCol`,
`remCol`, `redCol`, and `exp` equality under `NoOddEvenPair G.1.colList`. -/
theorem thm_noconsecutive {n l t : ℕ} (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (heven : Even (l - t)) (G : SymplecticTableau n (YoungDiagram.vertical t))
    (hno : NoOddEvenPair G.1.colList) :
    (decomposeCol G.1.colList).blocks = [] ∧
      expPool n l G.1.colList = (freePool n G.1.colList).take (l - t) ∧
      noConsecExpandCol l G.1.colList = expCol n l G.1.colList ∧
      IsStrictBoundedColumn n l (noConsecExpandCol l G.1.colList) ∧
      remCol (noConsecExpandCol l G.1.colList) = (freePool n G.1.colList).take (l - t) ∧
      redCol (noConsecExpandCol l G.1.colList) = G.1.colList ∧
      (noConsecExpandTableau hl ht heven G hno).redSigma = ⟨⟨t, ht, heven⟩, G⟩ ∧
      noConsecExpandTableau hl ht heven G hno = exp hl ⟨⟨t, ht, heven⟩, G⟩ := by
  have ha := G.1.isStrictBoundedColumn_colList
  have hsym := BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp G.2
  have hexp_eq := noConsecExpandTableau_eq_exp hl ht heven G hno
  refine ⟨blocks_decomposeCol_eq_nil_of_noOddEvenPair hno,
    by rw [expPool_eq_take_freePool_of_noOddEvenPair (ha.1.symm ▸ heven) hno, ha.1],
    noConsecExpandCol_eq_expCol ha hl ht heven hno,
    isStrictBoundedColumn_noConsecExpandCol ha hsym hl ht heven hno,
    remCol_noConsecExpandCol ha hsym hl ht heven hno,
    redCol_noConsecExpandCol ha hsym hl ht heven hno,
    by rw [hexp_eq, redSigma_exp], hexp_eq⟩

/-- Indexed hypothesis variant of `thm_noconsecutive` taking `∀ i (hi : i < G.1.colList.length),
Nat.paritySwap G.1.colList[i] ∉ G.1.colList`. -/
theorem thm_noconsecutive_of_forall_getElem {n l t : ℕ} (hl : l ≤ 2 * n)
    (ht : t ≤ min l (2 * n - l)) (heven : Even (l - t))
    (G : SymplecticTableau n (YoungDiagram.vertical t))
    (hno : ∀ i (hi : i < G.1.colList.length), Nat.paritySwap G.1.colList[i] ∉ G.1.colList) :
    (decomposeCol G.1.colList).blocks = [] ∧
      expPool n l G.1.colList = (freePool n G.1.colList).take (l - t) ∧
      noConsecExpandCol l G.1.colList = expCol n l G.1.colList ∧
      IsStrictBoundedColumn n l (noConsecExpandCol l G.1.colList) ∧
      remCol (noConsecExpandCol l G.1.colList) = (freePool n G.1.colList).take (l - t) ∧
      redCol (noConsecExpandCol l G.1.colList) = G.1.colList ∧
      (noConsecExpandTableau hl ht heven G
        (noOddEvenPair_iff_forall_getElem.mpr hno)).redSigma = ⟨⟨t, ht, heven⟩, G⟩ ∧
      noConsecExpandTableau hl ht heven G (noOddEvenPair_iff_forall_getElem.mpr hno) =
        exp hl ⟨⟨t, ht, heven⟩, G⟩ :=
  thm_noconsecutive hl ht heven G (noOddEvenPair_iff_forall_getElem.mpr hno)

private theorem min_lt_max_and_succ {x : ℕ} (hx : 1 ≤ x) :
    min x (Nat.paritySwap x) < max x (Nat.paritySwap x) ∧
      max x (Nat.paritySwap x) = min x (Nat.paritySwap x) + 1 := by
  by_cases he : Even x
  · rw [Nat.paritySwap_apply_even he, min_eq_right (by omega), max_eq_left (by omega)]; omega
  · rw [Nat.paritySwap_apply_odd he, min_eq_left (by omega), max_eq_right (by omega)]; omega

private theorem mem_pair_min_max_paritySwap (x w : ℕ) :
    w ∈ [min x (Nat.paritySwap x), max x (Nat.paritySwap x)] ↔ w = x ∨ w = Nat.paritySwap x := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rcases le_total x (Nat.paritySwap x) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]; exact or_comm

/-- **Pool transition for `dropLast`** (`1 ≤ t`): removing `a_t` from `a` adjoins `[min a_t (s
a_t), max a_t (s a_t)]` in sorted position into `freePool n a`. -/
theorem freePool_dropLast_eq {n t : ℕ} {a : List ℕ} (ha : IsStrictBoundedColumn n t a)
    (hno : NoOddEvenPair a) (ht1 : 1 ≤ t) :
    let aₜ := a[t - 1]'(by rw [ha.1]; omega)
    let mₜ := min aₜ (Nat.paritySwap aₜ); let Mₜ := max aₜ (Nat.paritySwap aₜ)
    freePool n a.dropLast = (freePool n a).filter (fun z ↦ decide (z < mₜ)) ++ [mₜ, Mₜ] ++
      (freePool n a).filter (fun z ↦ decide (Mₜ < z)) := by
  intro aₜ mₜ Mₜ
  have hne : a ≠ [] := fun h0 ↦ by have := ha.1; rw [h0, List.length_nil] at this; omega
  have ha_split : a = a.dropLast ++ [aₜ] := by
    simpa [List.getLast_eq_getElem, ha.1] using (List.dropLast_append_getLast hne).symm
  have hmem_at : aₜ ∈ a := List.getElem_mem (by rw [ha.1]; omega)
  have hb := ha.2.2 aₜ hmem_at; obtain ⟨hmM, _⟩ := min_lt_max_and_succ hb.1
  have hm1 : 1 ≤ mₜ := le_min hb.1 (Nat.paritySwap_pos hb.1)
  have hM2 : Mₜ ≤ 2 * n := max_le hb.2 (Nat.paritySwap_le_two_mul hb.2)
  have hpair_rhs : ((freePool n a).filter (fun z ↦ decide (z < mₜ)) ++ [mₜ, Mₜ] ++
      (freePool n a).filter (fun z ↦ decide (Mₜ < z))).Pairwise (· < ·) := by
    rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨(pairwise_lt_freePool n a).filter _, List.pairwise_pair.mpr hmM, fun x hx y hy ↦ ?_⟩,
      (pairwise_lt_freePool n a).filter _, fun x hx y hy ↦ ?_⟩
    · rw [List.mem_filter, decide_eq_true_eq] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> omega
    · rw [List.mem_filter, decide_eq_true_eq] at hy
      simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, List.mem_cons,
        List.not_mem_nil, or_false] at hx; rcases hx with ⟨_, _⟩ | (rfl | rfl) <;> omega
  refine eq_of_pairwise_lt_of_mem_iff_local (pairwise_lt_freePool n a.dropLast) hpair_rhs
    fun z ↦ ?_
  have hnot_at : aₜ ∉ a.dropLast := fun hm ↦
    lt_irrefl aₜ ((List.pairwise_append.mp (ha_split ▸ ha.2.1)).2.2 aₜ hm aₜ (by simp))
  have hnot_sw : Nat.paritySwap aₜ ∉ a.dropLast :=
    fun hm ↦ hno aₜ hmem_at (ha_split ▸ List.mem_append_left [aₜ] hm)
  rw [mem_freePool_iff, List.mem_append, List.mem_append, List.mem_filter, List.mem_filter,
    decide_eq_true_eq, decide_eq_true_eq, mem_freePool_iff]
  by_cases hzm : z = mₜ ∨ z = Mₜ
  · have hzw := (mem_pair_min_max_paritySwap aₜ z).mp (by simpa using hzm)
    have hsw : Nat.paritySwap z = aₜ ∨ Nat.paritySwap z = Nat.paritySwap aₜ :=
      hzw.elim (fun h ↦ Or.inr (congrArg Nat.paritySwap h))
        (fun h ↦ Or.inl (h ▸ paritySwap_involutive_nat aₜ))
    exact ⟨fun _ ↦ Or.inl (Or.inr (by simpa using hzm)), fun _ ↦
      ⟨by rcases hzm with rfl | rfl <;> omega, by rcases hzm with rfl | rfl <;> omega,
        fun h ↦ hzw.elim (fun e ↦ hnot_at (e ▸ h)) (fun e ↦ hnot_sw (e ▸ h)),
        fun h ↦ hsw.elim (fun e ↦ hnot_at (e ▸ h)) (fun e ↦ hnot_sw (e ▸ h))⟩⟩
  · have hz_ne : z ≠ aₜ ∧ z ≠ Nat.paritySwap aₜ := by
      have := (mem_pair_min_max_paritySwap aₜ z).not.mp (by simpa using hzm); tauto
    have hiff : ∀ {u}, u ≠ aₜ → (u ∉ a.dropLast ↔ u ∉ a) := fun hu ↦
      ⟨fun h ha' ↦ (List.mem_append.mp (ha_split ▸ ha')).elim h fun hs ↦
        hu (List.mem_singleton.mp hs), fun h hd ↦ h (ha_split ▸ List.mem_append_left [aₜ] hd)⟩
    rw [hiff hz_ne.1, hiff (fun e ↦ hz_ne.2 (by rw [← e, paritySwap_involutive_nat]))]
    push Not at hzm; refine ⟨fun ⟨h1, h2, ha', hs'⟩ ↦ ?_, ?_⟩
    · exact (lt_or_gt_of_ne hzm.1).elim (fun hlt ↦ Or.inl (Or.inl ⟨⟨h1, h2, ha', hs'⟩, hlt⟩))
        fun hgt ↦ Or.inr ⟨⟨h1, h2, ha', hs'⟩, by omega⟩
    · rintro ((⟨h, _⟩ | h) | ⟨h, _⟩) <;> [exact h; (exfalso; simp [hzm.1, hzm.2] at h); exact h]

private theorem filter_split_eq {l₁ l₂ : List ℕ} {p q : ℕ → Bool}
    (hp1 : ∀ z ∈ l₁, p z = true) (hp2 : ∀ z ∈ l₂, p z ≠ true)
    (hq1 : ∀ z ∈ l₁, q z ≠ true) (hq2 : ∀ z ∈ l₂, q z = true) :
    (l₁ ++ l₂).filter p = l₁ ∧ (l₁ ++ l₂).filter q = l₂ :=
  ⟨by rw [List.filter_append, List.filter_eq_self.mpr hp1, List.filter_eq_nil_iff.mpr hp2,
      List.append_nil],
   by rw [List.filter_append, List.filter_eq_nil_iff.mpr hq1, List.filter_eq_self.mpr hq2,
      List.nil_append]⟩

/-- **Inductive `dropLast` transition (`W'^{l-1}_{t-1}`)**: for `1 ≤ t ≤ min l (2n - l)` with `l
≤ 2n`, `Even (l - t)`, and `NoOddEvenPair G.1.colList`, `(freePool n
G.1.colList.dropLast).take (l - t)` equals `expPool n (l - 1) G.1.colList.dropLast` and
relates to `W = (freePool n G.1.colList).take (l - t)` via adjoining `{a_t, s(a_t)}`. -/
theorem noconsecutive_dropLast_transition {n l t : ℕ} (hl : l ≤ 2 * n) (ht1 : 1 ≤ t)
    (ht : t ≤ min l (2 * n - l)) (heven : Even (l - t))
    (G : SymplecticTableau n (YoungDiagram.vertical t)) (hno : NoOddEvenPair G.1.colList) :
    let a := G.1.colList; let aₜ := a[t - 1]'(by rw [G.1.length_colList]; omega)
    let mₜ := min aₜ (Nat.paritySwap aₜ); let Mₜ := max aₜ (Nat.paritySwap aₜ)
    let W := (freePool n a).take (l - t)
    let Wlt := W.filter (fun z ↦ decide (z < mₜ))
    let Wt := W.filter (fun z ↦ decide (Mₜ < z))
    W = Wlt ++ Wt ∧ expPool n (l - 1) a.dropLast = (freePool n a.dropLast).take (l - t) ∧
      (Wt = [] → (freePool n a.dropLast).take (l - t) = W) ∧ (Wt ≠ [] →
        (freePool n a.dropLast).take (l - t) = Wlt ++ [mₜ, Mₜ] ++ Wt.dropLast.dropLast) := by
  intro a aₜ mₜ Mₜ W Wlt Wt
  have ha := G.1.isStrictBoundedColumn_colList
  rcases le_min_iff.mp ht with ⟨htl, htn⟩
  have hb := ha.2.2 aₜ (List.getElem_mem (by rw [ha.1]; omega))
  obtain ⟨hmM, hM_succ⟩ := min_lt_max_and_succ hb.1
  let Plt := (freePool n a).filter (fun z ↦ decide (z < mₜ))
  let Pgt := (freePool n a).filter (fun z ↦ decide (Mₜ < z))
  have hsplit_free : freePool n a = Plt ++ Pgt := by
    refine eq_of_pairwise_lt_of_mem_iff_local (pairwise_lt_freePool n a)
      (List.pairwise_append.mpr ⟨(pairwise_lt_freePool n a).filter _,
        (pairwise_lt_freePool n a).filter _, fun x hx y hy ↦ by
          rw [List.mem_filter, decide_eq_true_eq] at hx hy; omega⟩) fun z ↦ ?_
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, Plt, Pgt]
    refine ⟨fun hz ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have hmem_at : aₜ ∈ a := List.getElem_mem (by rw [ha.1]; omega)
    have hzm := (mem_pair_min_max_paritySwap aₜ z).not.mpr (not_or.mpr
      ⟨fun e ↦ (mem_freePool_iff.mp hz).2.2.1 (e ▸ hmem_at), fun e ↦
        (mem_freePool_iff.mp hz).2.2.2 (by rw [e, paritySwap_involutive_nat]; exact hmem_at)⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hzm
    exact (lt_or_gt_of_ne hzm.1).elim (fun hlt ↦ Or.inl ⟨hz, hlt⟩) fun hgt ↦ Or.inr ⟨hz, by omega⟩
  have hW_split : W = Plt.take (l - t) ++ Pgt.take (l - t - Plt.length) := by
    dsimp only [W]; rw [hsplit_free, List.take_append]
  obtain ⟨hsp1, hsp2⟩ := filter_split_eq (l₁ := Plt.take (l - t))
    (l₂ := Pgt.take (l - t - Plt.length)) (p := fun z ↦ decide (z < mₜ))
    (q := fun z ↦ decide (Mₜ < z))
    (fun z hz ↦ (List.mem_filter.mp (List.mem_of_mem_take hz)).2)
    (fun z hz h ↦ by
      have := decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_of_mem_take hz)).2
      simp only [decide_eq_true_eq] at h; omega)
    (fun z hz h ↦ by
      have := decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_of_mem_take hz)).2
      simp only [decide_eq_true_eq] at h; omega)
    (fun z hz ↦ (List.mem_filter.mp (List.mem_of_mem_take hz)).2)
  have hWlt_eq : Wlt = Plt.take (l - t) := by dsimp only [Wlt]; rw [hW_split]; exact hsp1
  have hWt_eq : Wt = Pgt.take (l - t - Plt.length) := by
    dsimp only [Wt]; rw [hW_split]; exact hsp2
  have hlen_free : l - t ≤ Plt.length + Pgt.length := by
    have hsp := congrArg List.length hsplit_free
    rw [length_freePool_eq_of_noOddEvenPair ha hno, List.length_append] at hsp; omega
  have hexp_drop : expPool n (l - 1) a.dropLast = (freePool n a.dropLast).take (l - t) := by
    have hlen_d : a.dropLast.length = t - 1 := by rw [List.length_dropLast, ha.1]
    rw [expPool_eq_take_freePool_of_noOddEvenPair
      (by rwa [hlen_d, show l - 1 - (t - 1) = l - t by omega])
      (hno.sublist (List.dropLast_sublist a)), hlen_d, show l - 1 - (t - 1) = l - t by omega]
  have hdrop := freePool_dropLast_eq ha hno ht1; dsimp only at hdrop
  refine ⟨by rw [hWlt_eq, hWt_eq, hW_split], hexp_drop, fun hnil ↦ ?_, fun hne ↦ ?_⟩
  · have hle : l - t ≤ Plt.length := by
      by_contra! hlt
      have hpos : 0 < (Pgt.take (l - t - Plt.length)).length := by rw [List.length_take]; omega
      rw [← hWt_eq, hnil, List.length_nil] at hpos; omega
    rw [hdrop, List.append_assoc, List.take_append_of_le_length hle, hW_split,
      show l - t - Plt.length = 0 by omega, List.take_zero, List.append_nil]
  · have hlt : Plt.length < l - t := by
      by_contra! hle; rw [hWt_eq, show l - t - Plt.length = 0 by omega, List.take_zero] at hne
      exact hne rfl
    have heven_Plt : Even Plt.length := by
      rw [show Plt = (freePool n a).filter (fun z ↦ decide (z < mₜ)) from rfl,
        length_freePool_filter_lt_of_odd n a (Nat.not_even_min_paritySwap hb.1)]
      exact ⟨_, by ring⟩
    have hstep2 : Plt.length + 2 ≤ l - t := by
      rcases heven with ⟨r, hr⟩; rcases heven_Plt with ⟨s, hs⟩; omega
    have hdl : (Pgt.take (l - t - Plt.length)).dropLast.dropLast =
        Pgt.take (l - t - Plt.length - 2) := by
      simp only [List.dropLast_eq_take, List.length_take, List.take_take]
      rw [min_eq_left (by omega), min_eq_left (by omega), min_eq_left (by omega)]
      congr 1; omega
    rw [hdrop, List.take_append, List.take_append, List.length_append, List.length_cons,
      List.length_singleton, List.take_of_length_le hlt.le,
      List.take_of_length_le (by simp; omega : [mₜ, Mₜ].length ≤ l - t - Plt.length),
      hWlt_eq, List.take_of_length_le hlt.le, hWt_eq, hdl,
      show l - t - (Plt.length + 2) = l - t - Plt.length - 2 by omega]

/-! ### 5. Concrete Examples (Section 3.2 worked examples (1)–(3), with repaired (3)) -/

private theorem noConsec_example_aux (n l t : ℕ) {a T : List ℕ} (ha : IsStrictBoundedColumn n t a)
    (hs : IsSymplecticCol a) (hn : NoOddEvenPair a) (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (hev : Even (l - t)) (he : noConsecExpandCol l a = T) : T = expCol n l a ∧ redCol T = a :=
  ⟨he.symm.trans (noConsecExpandCol_eq_expCol ha hl ht hev hn),
    he ▸ redCol_noConsecExpandCol ha hs hl ht hev hn⟩

/-- **Worked non-consecutive expansion example (1)**: `n = 15`, `l = 18`, `a = [2, 6, 7, 9, 14,
16, 22, 23]`. -/
theorem example_L717_1 :
    let a : List ℕ := [2, 6, 7, 9, 14, 16, 22, 23]
    let T : List ℕ := [2, 3, 4, 6, 7, 9, 11, 12, 14, 16, 17, 18, 19, 20, 22, 23, 25, 26]
    IsStrictBoundedColumn 15 8 a ∧ IsSymplecticCol a ∧ NoOddEvenPair a ∧
      (freePool 15 a).take 10 = [3, 4, 11, 12, 17, 18, 19, 20, 25, 26] ∧
      noConsecExpandCol 18 a = T ∧ T = expCol 15 18 a ∧ redCol T = a := by
  intro a T; have hr := noConsec_example_aux 15 18 8 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide : noConsecExpandCol 18 a = T)
  exact ⟨by decide, by decide, by decide, by decide, by decide, hr.1, hr.2⟩

/-- **Worked non-consecutive expansion example (2)**: `n = 15`, `l' = 17`, `a' = [2, 6, 7, 9,
14, 16, 22]`. -/
theorem example_L717_2 :
    let a' : List ℕ := [2, 6, 7, 9, 14, 16, 22]
    let T' : List ℕ := [2, 3, 4, 6, 7, 9, 11, 12, 14, 16, 17, 18, 19, 20, 22, 23, 24]
    a' = [2, 6, 7, 9, 14, 16, 22, 23].dropLast ∧
      IsStrictBoundedColumn 15 7 a' ∧ IsSymplecticCol a' ∧ NoOddEvenPair a' ∧
      (freePool 15 a').take 10 = [3, 4, 11, 12, 17, 18, 19, 20, 23, 24] ∧
      noConsecExpandCol 17 a' = T' ∧ T' = expCol 15 17 a' ∧ redCol T' = a' := by
  intro a' T'; have hr := noConsec_example_aux 15 17 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide : noConsecExpandCol 17 a' = T')
  exact ⟨rfl, by decide, by decide, by decide, by decide, by decide, hr.1, hr.2⟩

/-- **Worked non-consecutive expansion example (3), repaired**: `n = 15`, `l = 18`, `a' = [2, 6,
7, 9, 14, 16]`; `W₁₂` stops at `24` and `T` has length `18`. -/
theorem example_L717_3 :
    let a' : List ℕ := [2, 6, 7, 9, 14, 16]
    let W₁₂ : List ℕ := [3, 4, 11, 12, 17, 18, 19, 20, 21, 22, 23, 24]
    let T : List ℕ := [2, 3, 4, 6, 7, 9, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24]
    IsStrictBoundedColumn 15 6 a' ∧ IsSymplecticCol a' ∧ NoOddEvenPair a' ∧
      (freePool 15 a').take 12 = W₁₂ ∧ W₁₂.length = 12 ∧ T.length = 18 ∧
      noConsecExpandCol 18 a' = T ∧ T = expCol 15 18 a' ∧ redCol T = a' := by
  intro a' W₁₂ T; have hr := noConsec_example_aux 15 18 6 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide : noConsecExpandCol 18 a' = T)
  exact ⟨by decide, by decide, by decide, by decide, rfl, rfl, by decide, hr.1, hr.2⟩

end Papers.arxiv_2606_24840
