module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "The Thue-Morse Transform",
   arXiv:2604.06243, https://arxiv.org/abs/2604.06243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# The Thue-Morse Transform: Domain, Orbit, and Binary Digit Formula

This module formalizes the Introduction and Section 2 of Benoit Cloitre's *The Thue-Morse
Transform* (`arXiv:2604.06243`), establishing the domain and well-definedness of the Thue-Morse
transform `tmTransform`, its orbit `orbit m` starting from the alternating word `a₀(n) = n mod 2`,
and both the combinatorial and algebraic proofs of the binary digit formula.

## Main declarations

- `InDomain`, `zeroPos`, `onePos`: words starting with `01` with infinitely many zeros and ones,
  and the strictly increasing enumerations `v_w` and `u_w` of their zero and one positions.
- `rankIn`, `tmTransform`, `tmTransform_unique`, `inDomain_tmTransform`: well-founded definition
  of the Thue-Morse transform `\mathcal{T}`, uniqueness from its defining relations, and
  preservation of `InDomain`.
- `orbit`, `inDomain_orbit`, `orbit_one_eq_thueMorse`: the orbit `a_m = \mathcal{T}^m(a_0)`,
  identifying `a_1` with `TauCeti.thueMorse`.
- `IsPairBalanced`, `isPairBalanced_tmTransform`, `isPairBalanced_orbit`,
  `zeroPos_pairBalanced`, `onePos_pairBalanced`, `tmTransform_pairBalanced_rec`: the pair-balance
  invariant and its induced binary recurrence.
- `choose_mod_two_eq_one_iff_land_eq_zero`, `choose_add_sub_one_odd_iff`: Lucas's theorem mod `2`.
- `xorFinset`, `binXorMask`, `orbit_eq_binXorMask`: the binary digit formula via the
  combinatorial proof (including the binomial mod `2` representation).
- `sigmaWord`, `InCalS`, `partialXor`, `diffXor`, `seriesOf`, `tmTransform_sigmaWord`,
  `one_sub_X_mul_seriesOf_partialXor`, `seriesOf_partialXor`, `bijOn_partialXor`,
  `bijOn_diffXor`, `bijOn_tmTransform_inCalS`, `orbit_eq_binXorMask_alg`: the algebraic proof
  via generating series in `\mathbb{F}_2[[x]]` and bijection on `\mathcal{S}`.
- `orbit_vertical_const_zero_one`, `orbit_vertical_periodic`: vertical constancy on `{0, 1}`
  and vertical periodicity for `n ≥ 2`.

## Source correspondence

- Notations, definitions, and Section 1 (`Introduction`, lines 77–285): `InDomain`, `zeroPos`,
  `onePos`, `rankIn`, `tmTransform`, `tmTransform_unique`, `inDomain_tmTransform`.
- Section 2 (`\label{sec:orbit}`, lines 287–364): `orbit`, `inDomain_orbit`,
  `orbit_one_eq_thueMorse`, `orbit_vertical_const_zero_one`, `orbit_vertical_periodic`.
- `\label{lem:lucas}`: `choose_mod_two_eq_one_iff_land_eq_zero`, `choose_add_sub_one_odd_iff`.
- `\label{thm:masque-binaire}`: `xorFinset`, `binXorMask`, `orbit_eq_binXorMask`,
  `orbit_eq_binXorMask_alg`.
- `\label{lem:pair-balance}`: `IsPairBalanced`, `isPairBalanced_tmTransform`,
  `isPairBalanced_orbit`, `zeroPos_pairBalanced`, `onePos_pairBalanced`,
  `tmTransform_pairBalanced_rec`.
- Section 2.1 (`Combinatorial proof`, including `\eqref{eq:formule-binomiale-binaire}`):
  `orbit_succ_rec`, `tmTransform_eq_xor_shift_sum`, `orbit_eq_choose_xor_sum`,
  `orbit_eq_binXorMask`.
- Section 2.2 (`Algebraic proof`): `sigmaWord`, `InCalS`,
  `partialXor`, `diffXor`, `seriesOf`, `tmTransform_sigmaWord`,
  `one_sub_X_mul_seriesOf_partialXor`, `seriesOf_partialXor`, `bijOn_partialXor`,
  `bijOn_diffXor`, `bijOn_tmTransform_inCalS`, `orbit_eq_sigmaWord_choose`,
  `orbit_eq_binXorMask_alg`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_06243

/-! ### Domain of the Thue-Morse transform and letter-position sequences -/

/-- A binary word `w : ℕ → Bool` lies in the domain of the Thue-Morse transform if it starts
with `false, true` (`01`) and contains infinitely many `false` and `true` values. -/
def InDomain (w : ℕ → Bool) : Prop :=
  w 0 = false ∧ w 1 = true ∧ Set.Infinite {k | w k = false} ∧ Set.Infinite {k | w k = true}

/-- Definitional unfolding of `InDomain`. -/
theorem inDomain_def (w : ℕ → Bool) :
    InDomain w ↔
      w 0 = false ∧ w 1 = true ∧ Set.Infinite {k | w k = false} ∧ Set.Infinite {k | w k = true} :=
  Iff.rfl

/-- Characterization of `InDomain w`. -/
theorem inDomain_iff (w : ℕ → Bool) :
    InDomain w ↔
      w 0 = false ∧ w 1 = true ∧ Set.Infinite {k | w k = false} ∧ Set.Infinite {k | w k = true} :=
  Iff.rfl

/-- Position `v_w(n)` of the `n`-th `false` (`0`) in the binary word `w`. -/
noncomputable def zeroPos (w : ℕ → Bool) (n : ℕ) : ℕ :=
  Nat.nth (fun k ↦ w k = false) n

/-- Position `u_w(n)` of the `n`-th `true` (`1`) in the binary word `w`. -/
noncomputable def onePos (w : ℕ → Bool) (n : ℕ) : ℕ :=
  Nat.nth (fun k ↦ w k = true) n

/-- Definitional equation for `zeroPos`. -/
theorem zeroPos_def (w : ℕ → Bool) (n : ℕ) :
    zeroPos w n = Nat.nth (fun k ↦ w k = false) n := rfl

/-- Definitional equation for `onePos`. -/
theorem onePos_def (w : ℕ → Bool) (n : ℕ) :
    onePos w n = Nat.nth (fun k ↦ w k = true) n := rfl

/-- For `w` in the domain, `zeroPos w` is strictly monotone. -/
theorem zeroPos_strictMono {w : ℕ → Bool} (hw : InDomain w) : StrictMono (zeroPos w) :=
  Nat.nth_strictMono hw.2.2.1

/-- For `w` in the domain, `onePos w` is strictly monotone. -/
theorem onePos_strictMono {w : ℕ → Bool} (hw : InDomain w) : StrictMono (onePos w) :=
  Nat.nth_strictMono hw.2.2.2

/-- For `w` in the domain, `zeroPos w` is injective. -/
theorem zeroPos_injective {w : ℕ → Bool} (hw : InDomain w) : Function.Injective (zeroPos w) :=
  (zeroPos_strictMono hw).injective

/-- For `w` in the domain, `onePos w` is injective. -/
theorem onePos_injective {w : ℕ → Bool} (hw : InDomain w) : Function.Injective (onePos w) :=
  (onePos_strictMono hw).injective

/-- For `w` in the domain, `w (zeroPos w n) = false`. -/
theorem apply_zeroPos {w : ℕ → Bool} (hw : InDomain w) (n : ℕ) : w (zeroPos w n) = false :=
  Nat.nth_mem_of_infinite hw.2.2.1 n

/-- For `w` in the domain, `w (onePos w n) = true`. -/
theorem apply_onePos {w : ℕ → Bool} (hw : InDomain w) (n : ℕ) : w (onePos w n) = true :=
  Nat.nth_mem_of_infinite hw.2.2.2 n

/-- For `w` in the domain, the first zero occurs at index `0`. -/
theorem zeroPos_zero {w : ℕ → Bool} (hw : InDomain w) : zeroPos w 0 = 0 :=
  Nat.nth_zero_of_zero hw.1

/-- For `w` in the domain, the first one occurs at index `1`. -/
theorem onePos_zero {w : ℕ → Bool} (hw : InDomain w) : onePos w 0 = 1 := by
  rw [onePos_def, Nat.nth_zero]
  refine le_antisymm (Nat.sInf_le hw.2.1) (le_csInf (Set.Infinite.nonempty hw.2.2.2) ?_)
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exact absurd (hw.1.symm.trans hk) (by decide)
  · exact hpos

/-- For `w` in the domain and `n ≥ 1`, `zeroPos w n > n`. -/
theorem zeroPos_gt_of_pos {w : ℕ → Bool} (hw : InDomain w) {n : ℕ} (hn : 0 < n) :
    n < zeroPos w n := by
  have h1 : 2 ≤ zeroPos w 1 := by
    have hgt : zeroPos w 0 < zeroPos w 1 := zeroPos_strictMono hw Nat.zero_lt_one
    rw [zeroPos_zero hw] at hgt
    have hne : zeroPos w 1 ≠ 1 := fun h ↦ by
      have := apply_zeroPos hw 1
      rw [h, hw.2.1] at this
      exact absurd this (by decide)
    omega
  have hmono : ∀ m, zeroPos w 1 + m ≤ zeroPos w (1 + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := zeroPos_strictMono hw (Nat.lt_succ_self (1 + m))
      change zeroPos w (1 + m) < zeroPos w (1 + (m + 1)) at hstep
      omega
  have := hmono (n - 1)
  rw [Nat.add_sub_of_le hn] at this
  omega

/-- For `w` in the domain and `n ≥ 1`, `onePos w n > n`. -/
theorem onePos_gt_of_pos {w : ℕ → Bool} (hw : InDomain w) {n : ℕ} (hn : 0 < n) :
    n < onePos w n := by
  have h1 : 2 ≤ onePos w 1 := by
    have hgt : onePos w 0 < onePos w 1 := onePos_strictMono hw Nat.zero_lt_one
    rw [onePos_zero hw] at hgt
    exact hgt
  have hmono : ∀ m, onePos w 1 + m ≤ onePos w (1 + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := onePos_strictMono hw (Nat.lt_succ_self (1 + m))
      change onePos w (1 + m) < onePos w (1 + (m + 1)) at hstep
      omega
  have := hmono (n - 1)
  rw [Nat.add_sub_of_le hn] at this
  omega

/-- For `w` in the domain, `onePos w n > n` for all `n` (with `onePos w 0 = 1 > 0`). -/
theorem lt_onePos {w : ℕ → Bool} (hw : InDomain w) (n : ℕ) : n < onePos w n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [onePos_zero hw]
    exact Nat.zero_lt_one
  · exact onePos_gt_of_pos hw hn

/-- Zero positions and one positions of `w` in the domain are disjoint. -/
theorem zeroPos_ne_onePos {w : ℕ → Bool} (hw : InDomain w) (m n : ℕ) :
    zeroPos w m ≠ onePos w n := by
  intro h
  have h0 := apply_zeroPos hw m
  have h1 := apply_onePos hw n
  rw [h, h1] at h0
  exact absurd h0 (by decide)

/-- Every index `k : ℕ` is either a `zeroPos` or a `onePos` of `w` in the domain. -/
theorem exists_zeroPos_or_onePos {w : ℕ → Bool} (hw : InDomain w) (k : ℕ) :
    (∃ n, zeroPos w n = k) ∨ (∃ n, onePos w n = k) := by
  cases h : w k
  · left
    change k ∈ Set.range (Nat.nth fun j ↦ w j = false)
    rw [Nat.range_nth_of_infinite hw.2.2.1]
    exact h
  · right
    change k ∈ Set.range (Nat.nth fun j ↦ w j = true)
    rw [Nat.range_nth_of_infinite hw.2.2.2]
    exact h

/-! ### The Thue-Morse transform -/

/-- Number of positions strictly before `k` at which `w` takes the same value as `w k`. -/
def rankIn (w : ℕ → Bool) (k : ℕ) : ℕ :=
  ((Finset.range k).filter fun j ↦ w j = w k).card

/-- Definitional equation for `rankIn`. -/
theorem rankIn_def (w : ℕ → Bool) (k : ℕ) :
    rankIn w k = ((Finset.range k).filter fun j ↦ w j = w k).card := rfl

private lemma rankIn_zeroPos {w : ℕ → Bool} (hw : InDomain w) (n : ℕ) :
    rankIn w (zeroPos w n) = n := by
  rw [rankIn_def]
  simp only [apply_zeroPos hw n]
  classical
  rw [← Nat.count_eq_card_filter_range]
  exact Nat.count_nth_of_infinite hw.2.2.1 n

private lemma rankIn_onePos {w : ℕ → Bool} (hw : InDomain w) (n : ℕ) :
    rankIn w (onePos w n) = n := by
  rw [rankIn_def]
  simp only [apply_onePos hw n]
  classical
  rw [← Nat.count_eq_card_filter_range]
  exact Nat.count_nth_of_infinite hw.2.2.2 n

/-- The **Thue-Morse transform** `\mathcal{T}(w)`, defined by well-founded recursion on `k`
via `w'(0) = 0`, `w'(v_w(n)) = w'(n)`, and `w'(u_w(n)) = 1 - w'(n)`. -/
def tmTransform (w : ℕ → Bool) (k : ℕ) : Bool :=
  if k = 0 then false
  else
    let r := rankIn w k
    if r < k then
      if w k then !(tmTransform w r) else tmTransform w r
    else false
termination_by k

/-- At `0`, `tmTransform w 0 = false`. -/
@[simp, grind =]
theorem tmTransform_zero (w : ℕ → Bool) : tmTransform w 0 = false := by
  rw [tmTransform]
  simp

/-- Recurrence on zero positions: `tmTransform w (zeroPos w n) = tmTransform w n`. -/
theorem tmTransform_zeroPos {w : ℕ → Bool} (hw : InDomain w) (n : ℕ) :
    tmTransform w (zeroPos w n) = tmTransform w n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [zeroPos_zero hw]
  · have hpos : zeroPos w n ≠ 0 := (hn.trans (zeroPos_gt_of_pos hw hn)).ne'
    rw [tmTransform, ite_eq_right hpos]
    dsimp only
    rw [rankIn_zeroPos hw n, ite_eq_left (zeroPos_gt_of_pos hw hn), apply_zeroPos hw n]
    simp

/-- Recurrence on one positions: `tmTransform w (onePos w n) = !(tmTransform w n)`. -/
theorem tmTransform_onePos {w : ℕ → Bool} (hw : InDomain w) (n : ℕ) :
    tmTransform w (onePos w n) = !(tmTransform w n) := by
  have hgt : n < onePos w n := lt_onePos hw n
  have hpos : onePos w n ≠ 0 := (Nat.zero_le n |>.trans_lt hgt).ne'
  rw [tmTransform, ite_eq_right hpos]
  dsimp only
  rw [rankIn_onePos hw n, ite_eq_left hgt, apply_onePos hw n]
  simp

/-- At `1`, `tmTransform w 1 = true` for any `w` in the domain. -/
theorem tmTransform_one {w : ℕ → Bool} (hw : InDomain w) : tmTransform w 1 = true := by
  have h := tmTransform_onePos hw 0
  rw [onePos_zero hw, tmTransform_zero] at h
  exact h

/-- Uniqueness of the Thue-Morse transform: any word `w'` satisfying `w' 0 = false` and the two
defining recurrences on `zeroPos w` and `onePos w` equals `tmTransform w`. -/
theorem tmTransform_unique {w : ℕ → Bool} (hw : InDomain w) (w' : ℕ → Bool)
    (h0 : w' 0 = false) (hz : ∀ n, w' (zeroPos w n) = w' n)
    (ho : ∀ n, w' (onePos w n) = !(w' n)) : w' = tmTransform w := by
  funext k
  induction k using Nat.strong_induction_on with | ind k ih =>
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact h0.trans (tmTransform_zero w).symm
  · rcases exists_zeroPos_or_onePos hw k with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [zeroPos_zero hw] at hk
          exact absurd hk (lt_irrefl 0)
        · exact hn
      have hlt : n < zeroPos w n := zeroPos_gt_of_pos hw hn
      rw [hz n, ih n hlt, tmTransform_zeroPos hw n]
    · have hlt : n < onePos w n := lt_onePos hw n
      rw [ho n, ih n hlt, tmTransform_onePos hw n]

/-- The Thue-Morse transform preserves `InDomain`. -/
theorem inDomain_tmTransform {w : ℕ → Bool} (hw : InDomain w) : InDomain (tmTransform w) := by
  refine ⟨tmTransform_zero w, tmTransform_one hw, ?_, ?_⟩
  · rw [Set.infinite_iff_exists_gt]
    intro N
    let n := N + 1
    have hgt1 : N < zeroPos w n :=
      (Nat.lt_succ_self N).trans (zeroPos_gt_of_pos hw (Nat.succ_pos N))
    have hgt2 : N < onePos w n := (Nat.lt_succ_self N).trans (lt_onePos hw n)
    cases h : tmTransform w n
    · refine ⟨zeroPos w n, ?_, hgt1⟩
      change tmTransform w (zeroPos w n) = false
      rw [tmTransform_zeroPos hw n, h]
    · refine ⟨onePos w n, ?_, hgt2⟩
      change tmTransform w (onePos w n) = false
      rw [tmTransform_onePos hw n, h]
      rfl
  · rw [Set.infinite_iff_exists_gt]
    intro N
    let n := N + 1
    have hgt1 : N < zeroPos w n :=
      (Nat.lt_succ_self N).trans (zeroPos_gt_of_pos hw (Nat.succ_pos N))
    have hgt2 : N < onePos w n := (Nat.lt_succ_self N).trans (lt_onePos hw n)
    cases h : tmTransform w n
    · refine ⟨onePos w n, ?_, hgt2⟩
      change tmTransform w (onePos w n) = true
      rw [tmTransform_onePos hw n, h]
      rfl
    · refine ⟨zeroPos w n, ?_, hgt1⟩
      change tmTransform w (zeroPos w n) = true
      rw [tmTransform_zeroPos hw n, h]

/-! ### The Thue-Morse orbit -/

/-- The `m`-th iterate `a_m = \mathcal{T}^m(a_0)` starting from the alternating word
`a_0(n) = n mod 2`. -/
def orbit : ℕ → ℕ → Bool
  | 0, n => decide (n % 2 = 1)
  | m + 1, n => tmTransform (orbit m) n

/-- Evaluation of `orbit 0` at `n`. -/
@[simp, grind =]
theorem orbit_zero (n : ℕ) : orbit 0 n = decide (n % 2 = 1) := rfl

/-- Inductive step of `orbit`: `orbit (m + 1) = tmTransform (orbit m)`. -/
@[simp, grind =]
theorem orbit_succ (m : ℕ) : orbit (m + 1) = tmTransform (orbit m) := rfl

/-- Every word `orbit m` lies in the domain of `tmTransform`. -/
theorem inDomain_orbit (m : ℕ) : InDomain (orbit m) := by
  induction m with
  | zero =>
    refine ⟨rfl, rfl, ?_, ?_⟩
    · rw [Set.infinite_iff_exists_gt]
      intro N
      refine ⟨2 * (N + 1), ?_, by omega⟩
      simp [orbit_zero]
    · rw [Set.infinite_iff_exists_gt]
      intro N
      refine ⟨2 * (N + 1) + 1, ?_, by omega⟩
      simp [orbit_zero]
  | succ m ih =>
    rw [orbit_succ]
    exact inDomain_tmTransform ih

/-- For `orbit 0`, the zero positions are the even numbers `2 * n`. -/
theorem zeroPos_orbit_zero (n : ℕ) : zeroPos (orbit 0) n = 2 * n := by
  have hmaps : Set.MapsTo (fun k ↦ 2 * k)
      {n : ℕ | ∀ hf : Set.Finite (Set.ofPred fun k ↦ orbit 0 k = false), n < hf.toFinset.card}
      (Set.ofPred fun k ↦ orbit 0 k = false) := by
    intro k _
    change orbit 0 (2 * k) = false
    simp [orbit_zero]
  have hsurj : Set.SurjOn (fun k ↦ 2 * k)
      {n : ℕ | ∀ hf : Set.Finite (Set.ofPred fun k ↦ orbit 0 k = false), n < hf.toFinset.card}
      (Set.ofPred fun k ↦ orbit 0 k = false) := by
    intro x hx
    change orbit 0 x = false at hx
    simp only [orbit_zero, decide_eq_false_iff_not] at hx
    refine ⟨x / 2, fun hf ↦ absurd hf (inDomain_orbit 0).2.2.1, ?_⟩
    dsimp; omega
  have hmono : StrictMonoOn (fun k ↦ 2 * k)
      {n : ℕ | ∀ hf : Set.Finite (Set.ofPred fun k ↦ orbit 0 k = false), n < hf.toFinset.card} :=
    fun a _ b _ hab ↦ by dsimp; omega
  have heq := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (fun k ↦ 2 * k) hsurj hmaps hmono
  exact (heq (fun hf ↦ absurd hf (inDomain_orbit 0).2.2.1)).symm

/-- For `orbit 0`, the one positions are the odd numbers `2 * n + 1`. -/
theorem onePos_orbit_zero (n : ℕ) : onePos (orbit 0) n = 2 * n + 1 := by
  have hmaps : Set.MapsTo (fun k ↦ 2 * k + 1)
      {n : ℕ | ∀ hf : Set.Finite (Set.ofPred fun k ↦ orbit 0 k = true), n < hf.toFinset.card}
      (Set.ofPred fun k ↦ orbit 0 k = true) := by
    intro k _
    change orbit 0 (2 * k + 1) = true
    simp [orbit_zero]
  have hsurj : Set.SurjOn (fun k ↦ 2 * k + 1)
      {n : ℕ | ∀ hf : Set.Finite (Set.ofPred fun k ↦ orbit 0 k = true), n < hf.toFinset.card}
      (Set.ofPred fun k ↦ orbit 0 k = true) := by
    intro x hx
    change orbit 0 x = true at hx
    simp only [orbit_zero, decide_eq_true_eq] at hx
    refine ⟨x / 2, fun hf ↦ absurd hf (inDomain_orbit 0).2.2.2, ?_⟩
    dsimp; omega
  have hmono : StrictMonoOn (fun k ↦ 2 * k + 1)
      {n : ℕ | ∀ hf : Set.Finite (Set.ofPred fun k ↦ orbit 0 k = true), n < hf.toFinset.card} :=
    fun a _ b _ hab ↦ by dsimp; omega
  have heq := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (fun k ↦ 2 * k + 1) hsurj hmaps hmono
  exact (heq (fun hf ↦ absurd hf (inDomain_orbit 0).2.2.2)).symm

/-- The first iterate `orbit 1` equals the classical Thue-Morse sequence `TauCeti.thueMorse`. -/
theorem orbit_one_eq_thueMorse : orbit 1 = TauCeti.thueMorse := by
  rw [orbit_succ]
  symm
  refine tmTransform_unique (inDomain_orbit 0) TauCeti.thueMorse TauCeti.thueMorse_zero ?_ ?_
  · intro n
    rw [zeroPos_orbit_zero, TauCeti.thueMorse_two_mul]
  · intro n
    rw [onePos_orbit_zero, TauCeti.thueMorse_two_mul_add_one]

/-! ### Pair-balance invariant -/

/-- A binary word `w` is pair-balanced if every pair `{2 * k, 2 * k + 1}` contains one `false`
and one `true`. -/
def IsPairBalanced (w : ℕ → Bool) : Prop :=
  ∀ k : ℕ, w (2 * k + 1) = !(w (2 * k))

/-- Definitional unfolding of `IsPairBalanced`. -/
theorem isPairBalanced_def (w : ℕ → Bool) :
    IsPairBalanced w ↔ ∀ k : ℕ, w (2 * k + 1) = !(w (2 * k)) := Iff.rfl

/-- Characterization of `IsPairBalanced`. -/
theorem isPairBalanced_iff (w : ℕ → Bool) :
    IsPairBalanced w ↔ ∀ k : ℕ, w (2 * k + 1) = !(w (2 * k)) := Iff.rfl

private lemma infinite_false_of_isPairBalanced {w : ℕ → Bool} (hw : IsPairBalanced w) :
    Set.Infinite {k | w k = false} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  cases h : w (2 * (N + 1))
  · exact ⟨2 * (N + 1), h, by omega⟩
  · refine ⟨2 * (N + 1) + 1, ?_, by omega⟩
    change w (2 * (N + 1) + 1) = false
    rw [hw (N + 1), h]
    rfl

private lemma infinite_true_of_isPairBalanced {w : ℕ → Bool} (hw : IsPairBalanced w) :
    Set.Infinite {k | w k = true} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  cases h : w (2 * (N + 1))
  · refine ⟨2 * (N + 1) + 1, ?_, by omega⟩
    change w (2 * (N + 1) + 1) = true
    rw [hw (N + 1), h]
    rfl
  · exact ⟨2 * (N + 1), h, by omega⟩

/-- For a pair-balanced word `w`, the `k`-th zero position is `2 * k` if `w (2 * k) = false` and
`2 * k + 1` if `w (2 * k) = true`. -/
theorem zeroPos_pairBalanced {w : ℕ → Bool} (hw : IsPairBalanced w) (k : ℕ) :
    zeroPos w k = if w (2 * k) then 2 * k + 1 else 2 * k := by
  let f : ℕ → ℕ := fun m ↦ if w (2 * m) then 2 * m + 1 else 2 * m
  have hinf := infinite_false_of_isPairBalanced hw
  have hmaps : Set.MapsTo f
      {n : ℕ | ∀ hf : Set.Finite (Set.ofPred fun j ↦ w j = false), n < hf.toFinset.card}
      (Set.ofPred fun j ↦ w j = false) := by
    intro m _
    change w (f m) = false
    dsimp [f]
    split_ifs with hm
    · rw [hw m, hm]; rfl
    · simpa using hm
  have hsurj : Set.SurjOn f
      {n : ℕ | ∀ hf : Set.Finite (Set.ofPred fun j ↦ w j = false), n < hf.toFinset.card}
      (Set.ofPred fun j ↦ w j = false) := by
    intro x hx
    change w x = false at hx
    refine ⟨x / 2, fun hf ↦ absurd hf hinf, ?_⟩
    dsimp [f]
    rcases Nat.even_or_odd' x with ⟨q, rfl | rfl⟩
    · have hq : 2 * q / 2 = q := by omega
      rw [hq]
      simp [hx]
    · have hq : (2 * q + 1) / 2 = q := by omega
      rw [hq]
      have hnot : w (2 * q) = true := by
        have hq := hw q
        rw [hx] at hq
        cases h2q : w (2 * q)
        · rw [h2q] at hq; exact absurd hq (by decide)
        · rfl
      simp [hnot]
  have hmono : StrictMonoOn f
      {n : ℕ | ∀ hf : Set.Finite (Set.ofPred fun j ↦ w j = false), n < hf.toFinset.card} := by
    intro a _ b _ hab
    dsimp [f]
    split_ifs <;> omega
  exact (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn f hsurj hmaps hmono
    (fun hf ↦ absurd hf hinf)).symm

/-- For a pair-balanced word `w`, the `k`-th one position is `2 * k` if `w (2 * k) = true` and
`2 * k + 1` if `w (2 * k) = false`. -/
theorem onePos_pairBalanced {w : ℕ → Bool} (hw : IsPairBalanced w) (k : ℕ) :
    onePos w k = if w (2 * k) then 2 * k else 2 * k + 1 := by
  let f : ℕ → ℕ := fun m ↦ if w (2 * m) then 2 * m else 2 * m + 1
  have hinf := infinite_true_of_isPairBalanced hw
  have hmaps : Set.MapsTo f
      {n : ℕ | ∀ hf : Set.Finite (Set.ofPred fun j ↦ w j = true), n < hf.toFinset.card}
      (Set.ofPred fun j ↦ w j = true) := by
    intro m _
    change w (f m) = true
    dsimp [f]
    split_ifs with hm
    · exact hm
    · rw [hw m]; simp [hm]
  have hsurj : Set.SurjOn f
      {n : ℕ | ∀ hf : Set.Finite (Set.ofPred fun j ↦ w j = true), n < hf.toFinset.card}
      (Set.ofPred fun j ↦ w j = true) := by
    intro x hx
    change w x = true at hx
    refine ⟨x / 2, fun hf ↦ absurd hf hinf, ?_⟩
    dsimp [f]
    rcases Nat.even_or_odd' x with ⟨q, rfl | rfl⟩
    · have hq : 2 * q / 2 = q := by omega
      rw [hq]
      simp [hx]
    · have hq : (2 * q + 1) / 2 = q := by omega
      rw [hq]
      have hnot : w (2 * q) = false := by
        have hq := hw q
        rw [hx] at hq
        cases h2q : w (2 * q)
        · rfl
        · rw [h2q] at hq; exact absurd hq (by decide)
      simp [hnot]
  have hmono : StrictMonoOn f
      {n : ℕ | ∀ hf : Set.Finite (Set.ofPred fun j ↦ w j = true), n < hf.toFinset.card} := by
    intro a _ b _ hab
    dsimp [f]
    split_ifs <;> omega
  exact (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn f hsurj hmaps hmono
    (fun hf ↦ absurd hf hinf)).symm

/-- The Thue-Morse transform preserves the pair-balance property. -/
theorem isPairBalanced_tmTransform {w : ℕ → Bool} (hw_dom : InDomain w) (hw : IsPairBalanced w) :
    IsPairBalanced (tmTransform w) := by
  intro k
  have hz := tmTransform_zeroPos hw_dom k
  have ho := tmTransform_onePos hw_dom k
  rw [zeroPos_pairBalanced hw k] at hz
  rw [onePos_pairBalanced hw k] at ho
  cases h2k : w (2 * k)
  · rw [h2k] at hz ho
    simp only [Bool.false_eq_true, ↓reduceIte] at hz ho
    rw [ho, hz]
  · rw [h2k] at hz ho
    simp only [↓reduceIte] at hz ho
    rw [hz, ho, Bool.not_not]

/-- Every iterate `orbit m` is pair-balanced. -/
theorem isPairBalanced_orbit (m : ℕ) : IsPairBalanced (orbit m) := by
  induction m with
  | zero =>
    intro k
    simp [orbit_zero]
  | succ m ih =>
    rw [orbit_succ]
    exact isPairBalanced_tmTransform (inDomain_orbit m) ih

/-- Binary recurrence of `tmTransform w` for any pair-balanced word `w` in the domain:
`tmTransform w n = xor (tmTransform w (n / 2)) (w n)`. -/
theorem tmTransform_pairBalanced_rec {w : ℕ → Bool} (hw_dom : InDomain w)
    (hw : IsPairBalanced w) (n : ℕ) :
    tmTransform w n = xor (tmTransform w (n / 2)) (w n) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk : 2 * k / 2 = k := by omega
    rw [hk]
    have hz := tmTransform_zeroPos hw_dom k
    have ho := tmTransform_onePos hw_dom k
    rw [zeroPos_pairBalanced hw k] at hz
    rw [onePos_pairBalanced hw k] at ho
    cases h2k : w (2 * k)
    · rw [h2k] at hz
      simp only [Bool.false_eq_true, ↓reduceIte] at hz
      rw [hz, Bool.xor_false]
    · rw [h2k] at ho
      simp only [↓reduceIte] at ho
      rw [ho, Bool.xor_true]
  · have hk : (2 * k + 1) / 2 = k := by omega
    rw [hk, hw k]
    have hz := tmTransform_zeroPos hw_dom k
    have ho := tmTransform_onePos hw_dom k
    rw [zeroPos_pairBalanced hw k] at hz
    rw [onePos_pairBalanced hw k] at ho
    cases h2k : w (2 * k)
    · rw [h2k] at ho
      simp only [Bool.false_eq_true, ↓reduceIte] at ho
      rw [ho, Bool.not_false, Bool.xor_true]
    · rw [h2k] at hz
      simp only [↓reduceIte] at hz
      rw [hz, Bool.not_true, Bool.xor_false]

/-- Binary recurrence between consecutive iterates of the orbit:
`orbit (m + 1) n = xor (orbit (m + 1) (n / 2)) (orbit m n)`. -/
theorem orbit_succ_rec (m n : ℕ) :
    orbit (m + 1) n = xor (orbit (m + 1) (n / 2)) (orbit m n) := by
  rw [orbit_succ]
  exact tmTransform_pairBalanced_rec (inDomain_orbit m) (isPairBalanced_orbit m) n

/-! ### Lucas's theorem modulo 2 -/

private lemma forall_testBit_imp_testBit_add_iff_land_eq_zero (b c : ℕ) :
    (∀ i, b.testBit i = true → (b + c).testBit i = true) ↔ b &&& c = 0 := by
  induction b using Nat.binaryRec generalizing c with
  | zero => simp
  | bit b0 b' ih =>
    induction c using Nat.binaryRec with
    | zero => simp
    | bit c0 c' _ =>
      rw [Nat.land_bit]
      cases b0 <;> cases c0
      · have hadd : Nat.bit false b' + Nat.bit false c' = Nat.bit false (b' + c') := by
          simp [Nat.bit]; ring
        rw [hadd, Bool.and_self, Nat.bit_false]
        change (∀ i, (Nat.bit false b').testBit i = true →
            (Nat.bit false (b' + c')).testBit i = true) ↔ 2 * (b' &&& c') = 0
        rw [Nat.mul_eq_zero, or_iff_right (by decide), ← ih c']
        constructor
        · intro h i hi
          have h' := h (i + 1)
          rw [Nat.testBit_bit_succ, Nat.testBit_bit_succ] at h'
          exact h' hi
        · intro h i hi
          rcases i with _ | i
          · simp at hi
          · rw [Nat.testBit_bit_succ] at hi ⊢
            exact h i hi
      · have hadd : Nat.bit false b' + Nat.bit true c' = Nat.bit true (b' + c') := by
          simp [Nat.bit]; ring
        rw [hadd, Bool.false_and, Nat.bit_false]
        change (∀ i, (Nat.bit false b').testBit i = true →
            (Nat.bit true (b' + c')).testBit i = true) ↔ 2 * (b' &&& c') = 0
        rw [Nat.mul_eq_zero, or_iff_right (by decide), ← ih c']
        constructor
        · intro h i hi
          have h' := h (i + 1)
          rw [Nat.testBit_bit_succ, Nat.testBit_bit_succ] at h'
          exact h' hi
        · intro h i hi
          rcases i with _ | i
          · simp at hi
          · rw [Nat.testBit_bit_succ] at hi ⊢
            exact h i hi
      · have hadd : Nat.bit true b' + Nat.bit false c' = Nat.bit true (b' + c') := by
          simp [Nat.bit]; ring
        rw [hadd, Bool.and_false, Nat.bit_false]
        change (∀ i, (Nat.bit true b').testBit i = true →
            (Nat.bit true (b' + c')).testBit i = true) ↔ 2 * (b' &&& c') = 0
        rw [Nat.mul_eq_zero, or_iff_right (by decide), ← ih c']
        constructor
        · intro h i hi
          have h' := h (i + 1)
          rw [Nat.testBit_bit_succ, Nat.testBit_bit_succ] at h'
          exact h' hi
        · intro h i hi
          rcases i with _ | i
          · simp
          · rw [Nat.testBit_bit_succ] at hi ⊢
            exact h i hi
      · have hadd : Nat.bit true b' + Nat.bit true c' = Nat.bit false (b' + c' + 1) := by
          simp [Nat.bit]; ring
        rw [hadd, Bool.and_self, Nat.bit_true]
        constructor
        · intro h
          have h0 := h 0 (by simp)
          simp at h0
        · intro h
          have h0 := congrArg (· % 2) h
          simp at h0

private lemma div_pow_mod_two_eq_toNat_testBit (x i : ℕ) :
    x / 2 ^ i % 2 = (x.testBit i).toNat := by
  have htb : x.testBit i = decide (x / 2 ^ i % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
  rw [htb]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> simp [h]

/-- **Lucas's theorem modulo 2**: for `b ≤ a`, the binomial coefficient `a.choose b` is odd
if and only if `b &&& (a - b) = 0` (the binary addition `b + (a - b)` has no carries). -/
theorem choose_mod_two_eq_one_iff_land_eq_zero {a b : ℕ} (hba : b ≤ a) :
    a.choose b % 2 = 1 ↔ b &&& (a - b) = 0 := by
  have ha : a < 2 ^ (a + 1) := Nat.lt_trans (Nat.lt_succ_self a) Nat.lt_two_pow_self
  have hb : b < 2 ^ (a + 1) := hba.trans_lt ha
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hluc := Choose.lucas_theorem_nat (p := 2) ha hb
  rw [Nat.ModEq] at hluc
  have hprod : (∏ i ∈ Finset.range (a + 1), (a / 2 ^ i % 2).choose (b / 2 ^ i % 2)) % 2 = 1 ↔
      ∀ i ∈ Finset.range (a + 1), (a / 2 ^ i % 2).choose (b / 2 ^ i % 2) % 2 = 1 := by
    rw [Finset.prod_nat_mod]
    induction (Finset.range (a + 1)) using Finset.induction_on with
    | empty => simp
    | insert x s hxs ih =>
      rw [Finset.prod_insert hxs, Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one ((a / 2 ^ x % 2).choose (b / 2 ^ x % 2)) with hx | hx
      · simp [hx]
      · simp [hx, ih]
  have hbits : (∀ i ∈ Finset.range (a + 1), (a / 2 ^ i % 2).choose (b / 2 ^ i % 2) % 2 = 1) ↔
      (∀ i, b.testBit i = true → a.testBit i = true) := by
    constructor
    · intro h i hbi
      by_cases hi : i < a + 1
      · have hci := h i (Finset.mem_range.mpr hi)
        rw [div_pow_mod_two_eq_toNat_testBit, div_pow_mod_two_eq_toNat_testBit, hbi] at hci
        cases hai : a.testBit i <;> simp [hai] at hci ⊢
      · have hlt : b < 2 ^ i := hb.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
        rw [Nat.testBit_eq_false_of_lt hlt] at hbi
        exact absurd hbi (by decide)
    · intro h i _
      rw [div_pow_mod_two_eq_toNat_testBit, div_pow_mod_two_eq_toNat_testBit]
      cases hbi : b.testBit i
      · simp
      · simp [h i hbi]
  rw [hluc, hprod, hbits, ← forall_testBit_imp_testBit_add_iff_land_eq_zero b (a - b),
    Nat.add_sub_of_le hba]

/-- Corollary of Lucas's theorem modulo `2`: for `1 ≤ m`,
`Nat.choose (p + m - 1) (m - 1)` is odd if and only if `p &&& (m - 1) = 0`. -/
theorem choose_add_sub_one_odd_iff {p m : ℕ} (hm : 1 ≤ m) :
    (p + m - 1).choose (m - 1) % 2 = 1 ↔ p &&& (m - 1) = 0 := by
  have hle : m - 1 ≤ p + m - 1 := by omega
  have hsub : p + m - 1 - (m - 1) = p := by omega
  rw [choose_mod_two_eq_one_iff_land_eq_zero hle, hsub, Nat.land_comm]

/-! ### Binary XOR over finite and masked bit positions -/

/-- XOR of the binary bits `b_p(n)` over all bit positions `p ∈ S`. -/
def xorFinset (S : Finset ℕ) (n : ℕ) : Bool :=
  decide ((S.filter fun p ↦ n.testBit p).card % 2 = 1)

/-- Definitional equation for `xorFinset`. -/
theorem xorFinset_def (S : Finset ℕ) (n : ℕ) :
    xorFinset S n = decide ((S.filter fun p ↦ n.testBit p).card % 2 = 1) := rfl

/-- Binary XOR of the bits `b_p(n)` satisfying `p &&& mask = 0`. -/
def binXorMask (mask n : ℕ) : Bool :=
  xorFinset ((Finset.range (n + 1)).filter fun p ↦ p &&& mask = 0) n

/-- Definitional equation for `binXorMask`. -/
theorem binXorMask_def (mask n : ℕ) :
    binXorMask mask n = xorFinset ((Finset.range (n + 1)).filter fun p ↦ p &&& mask = 0) n := rfl

private lemma bool_eq_iff_zmod {a b : Bool} :
    a = b ↔ (if a then (1 : ZMod 2) else 0) = (if b then 1 else 0) := by
  cases a <;> cases b <;> decide

private lemma xor_to_zmod (a b : Bool) :
    (if xor a b then (1 : ZMod 2) else 0) =
      (if a then (1 : ZMod 2) else 0) + (if b then 1 else 0) := by
  cases a <;> cases b <;> decide

private lemma decide_mod_two_to_zmod (k : ℕ) :
    (if decide (k % 2 = 1) then (1 : ZMod 2) else 0) = (k : ZMod 2) := by
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have h : (k : ZMod 2) = 0 := by
      rw [← Nat.div_add_mod k 2, hk, add_zero]
      push_cast
      have : (2 : ZMod 2) = 0 := rfl
      simp [this]
    simp [hk, h]
  · have h : (k : ZMod 2) = 1 := by
      rw [← Nat.div_add_mod k 2, hk]
      push_cast
      have : (2 : ZMod 2) = 0 := rfl
      simp [this]
    simp [hk, h]

private lemma xorFinset_to_zmod (S : Finset ℕ) (n : ℕ) :
    (if xorFinset S n then (1 : ZMod 2) else 0) =
      ∑ p ∈ S, if n.testBit p then (1 : ZMod 2) else 0 := by
  rw [xorFinset_def, decide_mod_two_to_zmod, Finset.card_eq_sum_ones, Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  cases n.testBit p <;> simp

/-- Invariance of `binXorMask` when the range bound is any `N` satisfying `n < 2 ^ N`. -/
theorem binXorMask_eq_xorFinset_of_lt_two_pow {mask n N : ℕ} (hN : n < 2 ^ N) :
    binXorMask mask n = xorFinset ((Finset.range N).filter fun p ↦ p &&& mask = 0) n := by
  have hset : ((Finset.range (n + 1)).filter fun p ↦ p &&& mask = 0).filter (fun p ↦ n.testBit p) =
      ((Finset.range N).filter fun p ↦ p &&& mask = 0).filter (fun p ↦ n.testBit p) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hp2⟩, hbit⟩
      refine ⟨⟨?_, hp2⟩, hbit⟩
      by_contra! hle
      have hlt : n < 2 ^ p := hN.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two hle)
      rw [Nat.testBit_eq_false_of_lt hlt] at hbit
      exact absurd hbit (by decide)
    · rintro ⟨⟨_, hp2⟩, hbit⟩
      refine ⟨⟨?_, hp2⟩, hbit⟩
      by_contra! hle
      have hn : n < 2 ^ (n + 1) := Nat.lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self
      have hlt : n < 2 ^ p := hn.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two hle)
      rw [Nat.testBit_eq_false_of_lt hlt] at hbit
      exact absurd hbit (by decide)
  rw [binXorMask_def, xorFinset_def, xorFinset_def, hset]

/-- Invariance of `binXorMask` using `Nat.log 2 n + 1`. -/
theorem binXorMask_eq_xorFinset_log (mask n : ℕ) :
    binXorMask mask n =
      xorFinset ((Finset.range (Nat.log 2 n + 1)).filter fun p ↦ p &&& mask = 0) n :=
  binXorMask_eq_xorFinset_of_lt_two_pow (Nat.lt_pow_succ_log_self Nat.one_lt_two n)

/-- Invariance of `binXorMask` for any range bound `N > Nat.log 2 n`. -/
theorem binXorMask_eq_xorFinset_of_log_lt {mask n N : ℕ} (hN : Nat.log 2 n < N) :
    binXorMask mask n = xorFinset ((Finset.range N).filter fun p ↦ p &&& mask = 0) n :=
  binXorMask_eq_xorFinset_of_lt_two_pow
    ((Nat.lt_pow_succ_log_self Nat.one_lt_two n).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two hN))

/-! ### Combinatorial proof of the binary digit formula -/

/-- Iterated binary shift formula for `tmTransform w` when `w` is in the domain and
pair-balanced: for `n < 2 ^ K`, `tmTransform w n` is the XOR of `w (n / 2 ^ j)` over `j < K`. -/
theorem tmTransform_eq_xor_shift_sum {w : ℕ → Bool} (hw_dom : InDomain w)
    (hw : IsPairBalanced w) {n K : ℕ} (hK : n < 2 ^ K) :
    tmTransform w n =
      decide ((∑ j ∈ Finset.range K, if w (n / 2 ^ j) then 1 else 0) % 2 = 1) := by
  rw [bool_eq_iff_zmod, decide_mod_two_to_zmod]
  push_cast
  induction K generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hK
    subst hn0
    simp
  | succ K ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hw_dom.1]
    · have hhalf : n / 2 < 2 ^ K := by
        rw [pow_succ'] at hK
        omega
      rw [tmTransform_pairBalanced_rec hw_dom hw n, xor_to_zmod, ih hhalf,
        Finset.sum_range_succ', Nat.pow_zero, Nat.div_one]
      refine congrArg (· + if w n then (1 : ZMod 2) else 0)
        (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [Nat.div_div_eq_div_mul, ← pow_succ']

private lemma testBit_div_two_pow (n j r : ℕ) :
    (n / 2 ^ j).testBit r = n.testBit (r + j) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  simp [Nat.div_div_eq_div_mul, pow_add, mul_comm (2 ^ j) (2 ^ r)]

private lemma sum_shift_realign {N : ℕ} (f g : ℕ → ZMod 2) (hg : ∀ p, N ≤ p → g p = 0) :
    ∑ j ∈ Finset.range N, ∑ r ∈ Finset.range N, f r * g (r + j) =
      ∑ p ∈ Finset.range N, (∑ j ∈ Finset.range (p + 1), f (p - j)) * g p := by
  have hrow : ∀ j ∈ Finset.range N,
      (∑ r ∈ Finset.range N, f r * g (r + j)) =
        ∑ p ∈ Finset.range N, if j ≤ p then f (p - j) * g p else 0 := by
    intro j hj
    have hj' : j < N := Finset.mem_range.mp hj
    have hzero : ∀ r ∈ Finset.range N,
        (if r + j < N then f r * g (r + j) else 0) = f r * g (r + j) := by
      intro r _
      split_ifs with hrj
      · rfl
      · rw [hg (r + j) (by omega), mul_zero]
    rw [← Finset.sum_congr rfl hzero, ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun r _ ↦ r + j) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      exact ⟨hr.2, by omega⟩
    · intro r₁ _ r₂ _ h
      omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      refine ⟨p - j, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · intro r _
      simp
  rw [Finset.sum_congr rfl hrow, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' : p < N := Finset.mem_range.mp hp
  rw [Finset.sum_mul, ← Finset.sum_filter]
  have hrange : (Finset.range N).filter (· ≤ p) = Finset.range (p + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hrange]

private lemma sum_range_add_choose (p m : ℕ) :
    ∑ r ∈ Finset.range (p + 1), (r + m).choose m = (p + m + 1).choose (m + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, ih, show p + 1 + m + 1 = (p + m + 1) + 1 by omega,
      Nat.choose_succ_succ (p + m + 1) m, show p + 1 + m = p + m + 1 by omega, add_comm]

private lemma sum_range_sub_add_choose (p m : ℕ) :
    ∑ j ∈ Finset.range (p + 1), (p - j + m).choose m = (p + m + 1).choose (m + 1) := by
  rw [← sum_range_add_choose p m,
    ← Finset.sum_range_reflect (fun r ↦ (r + m).choose m) (p + 1)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Binomial modulo 2 formula for the iterates `orbit m` (`1 ≤ m`): for `n < 2 ^ N`,
`orbit m n` equals the parity of `∑ p < N, choose (p + m - 1) (m - 1) * b_p(n)`. -/
theorem orbit_eq_choose_xor_sum {m n N : ℕ} (hm : 1 ≤ m) (hN : n < 2 ^ N) :
    orbit m n =
      decide ((∑ p ∈ Finset.range N,
        if (p + m - 1).choose (m - 1) % 2 = 1 ∧ n.testBit p then 1 else 0) % 2 = 1) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  rw [bool_eq_iff_zmod, decide_mod_two_to_zmod]
  push_cast
  have hmain : ∀ (k n : ℕ), n < 2 ^ N →
      (if orbit (k + 1) n then (1 : ZMod 2) else 0) =
        ∑ p ∈ Finset.range N, ((p + k).choose k : ZMod 2) * (if n.testBit p then 1 else 0) := by
    intro k
    induction k with
    | zero =>
      intro n hn
      rw [orbit_succ]
      have hshift := tmTransform_eq_xor_shift_sum (inDomain_orbit 0) (isPairBalanced_orbit 0) hn
      rw [bool_eq_iff_zmod, decide_mod_two_to_zmod] at hshift
      push_cast at hshift
      rw [hshift]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Nat.add_zero, orbit_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
      have htb : decide ((n / 2 ^ j) % 2 = 1) = n.testBit j := by
        have := testBit_div_two_pow n j 0
        rw [zero_add] at this
        rw [← this, Nat.testBit_zero]
      by_cases h1 : decide ((n / 2 ^ j) % 2 = 1) = true
      · have h2 : n.testBit j = true := htb ▸ h1
        simp [h1, h2]
      · have h2 : n.testBit j = false := by
          have := htb ▸ h1
          simpa using this
        simp [h1, h2]
    | succ k ih =>
      intro n hn
      rw [orbit_succ]
      have hshift :=
        tmTransform_eq_xor_shift_sum (inDomain_orbit (k + 1)) (isPairBalanced_orbit (k + 1)) hn
      rw [bool_eq_iff_zmod, decide_mod_two_to_zmod] at hshift
      push_cast at hshift
      rw [hshift]
      have ih_j : ∀ j ∈ Finset.range N,
          (if orbit (k + 1) (n / 2 ^ j) then (1 : ZMod 2) else 0) =
            ∑ r ∈ Finset.range N, ((r + k).choose k : ZMod 2) *
              (if n.testBit (r + j) then 1 else 0) := by
        intro j _
        have hnj : n / 2 ^ j < 2 ^ N := (Nat.div_le_self n (2 ^ j)).trans_lt hn
        rw [ih (n / 2 ^ j) hnj]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [testBit_div_two_pow]
      rw [Finset.sum_congr rfl ih_j]
      rw [sum_shift_realign (fun r ↦ ((r + k).choose k : ZMod 2))
        (fun p ↦ if n.testBit p then (1 : ZMod 2) else 0) (fun p hp ↦ by
          have hlt : n < 2 ^ p := hn.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two hp)
          simp [Nat.testBit_eq_false_of_lt hlt])]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      congr 1
      norm_cast
      rw [sum_range_sub_add_choose p k, add_right_comm, add_assoc p 1 k, add_comm 1 k]
  rw [hmain m' n hN]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hmod : ((p + m').choose m' : ZMod 2) =
      if (p + m').choose m' % 2 = 1 then 1 else 0 := by
    rw [← decide_mod_two_to_zmod ((p + m').choose m')]
    rcases Nat.mod_two_eq_zero_or_one ((p + m').choose m') with h | h <;> simp [h]
  rw [hmod]
  cases htb : n.testBit p <;> by_cases hc : (p + m').choose m' % 2 = 1 <;> simp [hc]

/-- **Binary digit formula** (combinatorial proof): for every `m ≥ 1` and `n : ℕ`,
`orbit m n = binXorMask (m - 1) n`. -/
theorem orbit_eq_binXorMask {m n : ℕ} (hm : 1 ≤ m) :
    orbit m n = binXorMask (m - 1) n := by
  have hn : n < 2 ^ (n + 1) := Nat.lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self
  rw [orbit_eq_choose_xor_sum hm hn, binXorMask_def, bool_eq_iff_zmod, decide_mod_two_to_zmod,
    xorFinset_to_zmod]
  push_cast
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h1 : (p + m - 1).choose (m - 1) % 2 = 1
  · have h2 : p &&& (m - 1) = 0 := (choose_add_sub_one_odd_iff hm).mp h1
    cases htb : n.testBit p <;> simp [h1, h2]
  · have h2 : ¬ (p &&& (m - 1) = 0) := by
      rwa [← choose_add_sub_one_odd_iff hm]
    cases htb : n.testBit p <;> simp [h1, h2]

/-! ### Algebraic proof via formal power series in `\mathbb{F}_2[[x]]` -/

/-- The word `\sigma_c(n) = \bigoplus_{p \ge 0} c(p) b_p(n)` associated to a coefficient
sequence `c : ℕ → Bool`. -/
def sigmaWord (c : ℕ → Bool) (n : ℕ) : Bool :=
  xorFinset ((Finset.range (n + 1)).filter fun p ↦ c p) n

/-- Definitional equation for `sigmaWord`. -/
theorem sigmaWord_def (c : ℕ → Bool) (n : ℕ) :
    sigmaWord c n = xorFinset ((Finset.range (n + 1)).filter fun p ↦ c p) n := rfl

/-- At `n = 0`, `sigmaWord c 0 = false`. -/
@[simp, grind =]
theorem sigmaWord_zero (c : ℕ → Bool) : sigmaWord c 0 = false := by
  simp [sigmaWord_def, xorFinset_def]

private lemma sigmaWord_eq_xorFinset_of_lt_two_pow (c : ℕ → Bool) {n N : ℕ} (hN : n < 2 ^ N) :
    sigmaWord c n = xorFinset ((Finset.range N).filter fun p ↦ c p) n := by
  have hset : ((Finset.range (n + 1)).filter fun p ↦ c p).filter (fun p ↦ n.testBit p) =
      ((Finset.range N).filter fun p ↦ c p).filter (fun p ↦ n.testBit p) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hc⟩, hbit⟩
      refine ⟨⟨?_, hc⟩, hbit⟩
      by_contra! hle
      have hlt : n < 2 ^ p := hN.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two hle)
      rw [Nat.testBit_eq_false_of_lt hlt] at hbit
      exact absurd hbit (by decide)
    · rintro ⟨⟨_, hc⟩, hbit⟩
      refine ⟨⟨?_, hc⟩, hbit⟩
      by_contra! hle
      have hn : n < 2 ^ (n + 1) := Nat.lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self
      have hlt : n < 2 ^ p := hn.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two hle)
      rw [Nat.testBit_eq_false_of_lt hlt] at hbit
      exact absurd hbit (by decide)
  rw [sigmaWord_def, xorFinset_def, xorFinset_def, hset]

private lemma sigmaWord_to_zmod (c : ℕ → Bool) {n N : ℕ} (hN : n < 2 ^ N) :
    (if sigmaWord c n then (1 : ZMod 2) else 0) =
      ∑ p ∈ Finset.range N, (if c p then (1 : ZMod 2) else 0) *
        (if n.testBit p then 1 else 0) := by
  rw [sigmaWord_eq_xorFinset_of_lt_two_pow c hN, xorFinset_to_zmod, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  cases c p <;> cases n.testBit p <;> simp

/-- Evaluating `sigmaWord c` at `2 ^ p` recovers `c p`. -/
@[simp, grind =]
theorem sigmaWord_two_pow (c : ℕ → Bool) (p : ℕ) : sigmaWord c (2 ^ p) = c p := by
  have hlt : 2 ^ p < 2 ^ (p + 1) := Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self p)
  rw [bool_eq_iff_zmod, sigmaWord_to_zmod c hlt, Finset.sum_eq_single p]
  · simp
  · intro q _ hqp
    simp [Nat.testBit_two_pow_of_ne hqp.symm]
  · intro hp
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self p)) hp

/-- `sigmaWord` is injective on `ℕ → Bool`. -/
theorem sigmaWord_injective : Function.Injective sigmaWord := by
  intro c₁ c₂ h
  funext p
  have := congrFun h (2 ^ p)
  simpa [sigmaWord_two_pow] using this

/-- If `c 0 = true`, then `sigmaWord c` is pair-balanced. -/
theorem isPairBalanced_sigmaWord {c : ℕ → Bool} (hc : c 0 = true) :
    IsPairBalanced (sigmaWord c) := by
  intro k
  have hlt : 2 * k + 1 < 2 ^ (2 * k + 2) :=
    (Nat.lt_succ_self (2 * k + 1)).trans Nat.lt_two_pow_self
  have hlt0 : 2 * k < 2 ^ (2 * k + 2) := (Nat.lt_succ_self (2 * k)).trans hlt
  rw [bool_eq_iff_zmod, sigmaWord_to_zmod c hlt]
  have hnot : (if !(sigmaWord c (2 * k)) then (1 : ZMod 2) else 0) =
      1 + (if sigmaWord c (2 * k) then (1 : ZMod 2) else 0) := by
    cases sigmaWord c (2 * k) <;> decide
  rw [hnot, sigmaWord_to_zmod c hlt0, Finset.sum_range_succ' (n := 2 * k + 1)]
  conv_rhs => rw [Finset.sum_range_succ' (n := 2 * k + 1)]
  rw [hc]
  have h0 : (2 * k + 1).testBit 0 = true := by simp [Nat.testBit_zero]
  have h1 : (2 * k).testBit 0 = false := by simp [Nat.testBit_zero]
  have htail :
      (∑ p ∈ Finset.range (2 * k + 1),
        (if c (p + 1) then (1 : ZMod 2) else 0) *
          (if (2 * k + 1).testBit (p + 1) then 1 else 0)) =
        ∑ p ∈ Finset.range (2 * k + 1),
          (if c (p + 1) then (1 : ZMod 2) else 0) *
            (if (2 * k).testBit (p + 1) then 1 else 0) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have heq : (2 * k + 1).testBit (p + 1) = (2 * k).testBit (p + 1) := by
      have hL := testBit_div_two_pow (2 * k + 1) 1 p
      have hR := testBit_div_two_pow (2 * k) 1 p
      rw [pow_one] at hL hR
      have hdiv : (2 * k + 1) / 2 = 2 * k / 2 := by omega
      rw [hdiv] at hL
      rw [← hL, ← hR]
    rw [heq]
  rw [h0, h1, htail]
  simp [add_comm]

/-- If `c 0 = true`, then `sigmaWord c` lies in the domain of `tmTransform`. -/
theorem inDomain_sigmaWord {c : ℕ → Bool} (hc : c 0 = true) :
    InDomain (sigmaWord c) := by
  refine ⟨sigmaWord_zero c, ?_, ?_, ?_⟩
  · have := sigmaWord_two_pow c 0
    simpa [hc] using this
  · exact infinite_false_of_isPairBalanced (isPairBalanced_sigmaWord hc)
  · exact infinite_true_of_isPairBalanced (isPairBalanced_sigmaWord hc)

/-- The invariant subspace `\mathcal{S} = \{ \sigma_c : c(0) = 1 \}`. -/
def InCalS (w : ℕ → Bool) : Prop :=
  ∃ c : ℕ → Bool, c 0 = true ∧ w = sigmaWord c

/-- Definitional unfolding of `InCalS`. -/
theorem inCalS_def (w : ℕ → Bool) :
    InCalS w ↔ ∃ c : ℕ → Bool, c 0 = true ∧ w = sigmaWord c := Iff.rfl

/-- Characterization of `InCalS`. -/
theorem inCalS_iff (w : ℕ → Bool) :
    InCalS w ↔ ∃ c : ℕ → Bool, c 0 = true ∧ w = sigmaWord c := Iff.rfl

/-- Partial XOR operator `c'(r) = \bigoplus_{p=0}^r c(p)`. -/
def partialXor (c : ℕ → Bool) (r : ℕ) : Bool :=
  decide (((Finset.range (r + 1)).filter fun p ↦ c p).card % 2 = 1)

/-- Definitional equation for `partialXor`. -/
theorem partialXor_def (c : ℕ → Bool) (r : ℕ) :
    partialXor c r = decide (((Finset.range (r + 1)).filter fun p ↦ c p).card % 2 = 1) := rfl

private lemma partialXor_to_zmod (c : ℕ → Bool) (r : ℕ) :
    (if partialXor c r then (1 : ZMod 2) else 0) =
      ∑ p ∈ Finset.range (r + 1), if c p then (1 : ZMod 2) else 0 := by
  rw [partialXor_def, decide_mod_two_to_zmod, Finset.card_eq_sum_ones, Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  cases c p <;> simp

/-- At `0`, `partialXor c 0 = c 0`. -/
@[simp, grind =]
theorem partialXor_zero (c : ℕ → Bool) : partialXor c 0 = c 0 := by
  rw [bool_eq_iff_zmod, partialXor_to_zmod, Finset.sum_range_one]

/-- Step relation for `partialXor`: `partialXor c (r + 1) = xor (partialXor c r) (c (r + 1))`. -/
theorem partialXor_succ (c : ℕ → Bool) (r : ℕ) :
    partialXor c (r + 1) = xor (partialXor c r) (c (r + 1)) := by
  rw [bool_eq_iff_zmod, xor_to_zmod, partialXor_to_zmod, partialXor_to_zmod, Finset.sum_range_succ]

/-- Finite-difference inverse operator on `ℕ → Bool`: `c''(0) = c'(0)` and
`c''(r + 1) = xor (c'(r + 1)) (c' r)`. -/
def diffXor (c : ℕ → Bool) : ℕ → Bool
  | 0 => c 0
  | r + 1 => xor (c (r + 1)) (c r)

/-- At `0`, `diffXor c 0 = c 0`. -/
@[simp, grind =]
theorem diffXor_zero (c : ℕ → Bool) : diffXor c 0 = c 0 := rfl

/-- At `r + 1`, `diffXor c (r + 1) = xor (c (r + 1)) (c r)`. -/
@[simp, grind =]
theorem diffXor_succ (c : ℕ → Bool) (r : ℕ) :
    diffXor c (r + 1) = xor (c (r + 1)) (c r) := rfl

/-- `diffXor` is left inverse to `partialXor`. -/
theorem diffXor_partialXor (c : ℕ → Bool) : diffXor (partialXor c) = c := by
  funext r
  cases r with
  | zero => simp
  | succ r =>
    rw [diffXor_succ, partialXor_succ]
    cases partialXor c r <;> cases c (r + 1) <;> rfl

/-- `partialXor` is left inverse to `diffXor`. -/
theorem partialXor_diffXor (c : ℕ → Bool) : partialXor (diffXor c) = c := by
  funext r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [partialXor_succ, ih, diffXor_succ]
    cases c r <;> cases c (r + 1) <;> rfl

/-- `partialXor` is a bijection on `{c : ℕ → Bool | c 0 = true}`. -/
theorem bijOn_partialXor :
    Set.BijOn partialXor {c : ℕ → Bool | c 0 = true} {c : ℕ → Bool | c 0 = true} := by
  refine ⟨fun c hc ↦ by simpa using hc, fun c₁ _ c₂ _ h ↦ ?_, fun c hc ↦ ?_⟩
  · have := congrArg diffXor h
    simpa [diffXor_partialXor] using this
  · exact ⟨diffXor c, by simpa using hc, partialXor_diffXor c⟩

/-- `diffXor` is a bijection on `{c : ℕ → Bool | c 0 = true}`. -/
theorem bijOn_diffXor :
    Set.BijOn diffXor {c : ℕ → Bool | c 0 = true} {c : ℕ → Bool | c 0 = true} := by
  refine ⟨fun c hc ↦ by simpa using hc, fun c₁ _ c₂ _ h ↦ ?_, fun c hc ↦ ?_⟩
  · have := congrArg partialXor h
    simpa [partialXor_diffXor] using this
  · exact ⟨partialXor c, by simpa using hc, diffXor_partialXor c⟩

/-- Generating series `\widehat{c}(x) = \sum_{p \ge 0} c(p) x^p \in \mathbb{F}_2[[x]]`. -/
noncomputable def seriesOf (c : ℕ → Bool) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun p ↦ if c p then 1 else 0

/-- Definitional equation for `seriesOf`. -/
theorem seriesOf_def (c : ℕ → Bool) :
    seriesOf c = PowerSeries.mk fun p ↦ if c p then 1 else 0 := rfl

/-- Coefficient evaluation for `seriesOf`. -/
@[simp, grind =]
theorem coeff_seriesOf (c : ℕ → Bool) (p : ℕ) :
    PowerSeries.coeff p (seriesOf c) = if c p then 1 else 0 :=
  PowerSeries.coeff_mk p fun p ↦ if c p then 1 else 0

/-- Action of `tmTransform` on `sigmaWord c` (`c 0 = true`):
`tmTransform (sigmaWord c) = sigmaWord (partialXor c)`. -/
theorem tmTransform_sigmaWord {c : ℕ → Bool} (hc : c 0 = true) :
    tmTransform (sigmaWord c) = sigmaWord (partialXor c) := by
  funext n
  have hn : n < 2 ^ (n + 1) := Nat.lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self
  have hshift :=
    tmTransform_eq_xor_shift_sum (inDomain_sigmaWord hc) (isPairBalanced_sigmaWord hc) hn
  rw [bool_eq_iff_zmod, hshift, decide_mod_two_to_zmod]
  push_cast
  have hj_eq : ∀ j ∈ Finset.range (n + 1),
      (if sigmaWord c (n / 2 ^ j) then (1 : ZMod 2) else 0) =
        ∑ p ∈ Finset.range (n + 1),
          (if c p then (1 : ZMod 2) else 0) * (if n.testBit (p + j) then 1 else 0) := by
    intro j _
    have hnj : n / 2 ^ j < 2 ^ (n + 1) := (Nat.div_le_self n (2 ^ j)).trans_lt hn
    rw [sigmaWord_to_zmod c hnj]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [testBit_div_two_pow]
  rw [Finset.sum_congr rfl hj_eq, sum_shift_realign (fun p ↦ if c p then (1 : ZMod 2) else 0)
    (fun p ↦ if n.testBit p then (1 : ZMod 2) else 0) (fun p hp ↦ by
      have hlt : n < 2 ^ p := hn.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two hp)
      simp [Nat.testBit_eq_false_of_lt hlt]),
    sigmaWord_to_zmod (partialXor c) hn]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  rw [partialXor_to_zmod, ← Finset.sum_range_reflect (fun p ↦ if c p then (1 : ZMod 2) else 0)
    (r + 1)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Generating-series equation `(1 - X) * seriesOf (partialXor c) = seriesOf c` in
`(ZMod 2)⟦X⟧`. -/
theorem one_sub_X_mul_seriesOf_partialXor (c : ℕ → Bool) :
    (1 - PowerSeries.X) * seriesOf (partialXor c) = seriesOf c := by
  ext r
  rw [sub_mul, one_mul, map_sub, coeff_seriesOf, coeff_seriesOf]
  cases r with
  | zero =>
    simp [partialXor_zero]
  | succ r =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_seriesOf, partialXor_succ, xor_to_zmod]
    have htwo : ∀ a b : ZMod 2, a + b - a = b := fun a b ↦ by ring
    exact htwo _ _

/-- Generating-series equation `seriesOf (partialXor c) = (1 - X)⁻¹ * seriesOf c` in
`(ZMod 2)⟦X⟧`. -/
theorem seriesOf_partialXor (c : ℕ → Bool) :
    seriesOf (partialXor c) = (1 - PowerSeries.X : PowerSeries (ZMod 2))⁻¹ * seriesOf c := by
  have hunit : PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries (ZMod 2)) ≠ 0 := by
    simp
  rw [mul_comm, PowerSeries.eq_mul_inv_iff_mul_eq hunit, mul_comm]
  exact one_sub_X_mul_seriesOf_partialXor c

/-- `tmTransform` acts as a bijection on `\mathcal{S}`. -/
theorem bijOn_tmTransform_inCalS :
    Set.BijOn tmTransform {w : ℕ → Bool | InCalS w} {w : ℕ → Bool | InCalS w} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro w ⟨c, hc, rfl⟩
    exact ⟨partialXor c, by simpa using hc, tmTransform_sigmaWord hc⟩
  · rintro w₁ ⟨c₁, hc₁, rfl⟩ w₂ ⟨c₂, hc₂, rfl⟩ h
    rw [tmTransform_sigmaWord hc₁, tmTransform_sigmaWord hc₂] at h
    have hinj := sigmaWord_injective h
    have hc_eq : c₁ = c₂ := bijOn_partialXor.injOn hc₁ hc₂ hinj
    rw [hc_eq]
  · rintro w ⟨c, hc, rfl⟩
    refine ⟨sigmaWord (diffXor c), ⟨diffXor c, by simpa using hc, rfl⟩, ?_⟩
    rw [tmTransform_sigmaWord (by simpa using hc), partialXor_diffXor]

private def kappa : ℕ → ℕ → Bool
  | 0, p => decide (p = 0)
  | m + 1, p => partialXor (kappa m) p

private lemma kappa_zero_val (m : ℕ) : kappa m 0 = true := by
  induction m with
  | zero => rfl
  | succ m ih => simpa [kappa] using ih

private lemma orbit_eq_sigmaWord_kappa (m : ℕ) : orbit m = sigmaWord (kappa m) := by
  induction m with
  | zero =>
    funext n
    rw [orbit_zero, bool_eq_iff_zmod, sigmaWord_to_zmod (kappa 0)
      (Nat.lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self), Finset.sum_range_succ']
    have hrest : (∑ p ∈ Finset.range n,
        (if kappa 0 (p + 1) then (1 : ZMod 2) else 0) *
          (if n.testBit (p + 1) then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      simp [kappa]
    rw [hrest, zero_add]
    have h0 : kappa 0 0 = true := rfl
    rw [h0]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.testBit_zero, h]
  | succ m ih =>
    rw [orbit_succ, ih, tmTransform_sigmaWord (kappa_zero_val m)]
    rfl

private lemma seriesOf_kappa (m : ℕ) :
    seriesOf (kappa m) = ((1 - PowerSeries.X : PowerSeries (ZMod 2))⁻¹) ^ m := by
  induction m with
  | zero =>
    ext p
    rw [pow_zero, PowerSeries.coeff_one, coeff_seriesOf]
    cases p <;> simp [kappa]
  | succ m ih =>
    change seriesOf (partialXor (kappa m)) = _
    rw [seriesOf_partialXor, ih, pow_succ']

/-- Algebraic characterization of `orbit m` (`1 ≤ m`) via the coefficients of `(1 - X)⁻¹ ^ m`
in `\mathbb{F}_2[[x]]`. -/
theorem orbit_eq_sigmaWord_choose {m : ℕ} (hm : 1 ≤ m) :
    orbit m = sigmaWord (fun p ↦ decide ((p + m - 1).choose (m - 1) % 2 = 1)) := by
  rw [orbit_eq_sigmaWord_kappa m]
  congr 1
  funext p
  have hpow : ((1 - PowerSeries.X : PowerSeries (ZMod 2))⁻¹) ^ m =
      (PowerSeries.invOneSubPow (ZMod 2) m).val := by
    have h1 : (1 - PowerSeries.X : PowerSeries (ZMod 2))⁻¹ =
        (PowerSeries.invOneSubPow (ZMod 2) 1).val := by
      have hcc : PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries (ZMod 2)) ≠ 0 := by
        simp
      rw [PowerSeries.inv_eq_iff_mul_eq_one hcc]
      have hvi := (PowerSeries.invOneSubPow (ZMod 2) 1).val_inv
      rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at hvi
      exact hvi
    rw [h1, ← Units.val_pow_eq_pow_val]
    congr 1
    rw [PowerSeries.invOneSubPow_eq_inv_one_sub_pow, PowerSeries.invOneSubPow_eq_inv_one_sub_pow,
      pow_one]
  have hcoeff := congrArg (PowerSeries.coeff p) ((seriesOf_kappa m).trans hpow)
  rw [coeff_seriesOf, PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos (ZMod 2) m hm,
    PowerSeries.coeff_mk] at hcoeff
  rw [bool_eq_iff_zmod, hcoeff, decide_mod_two_to_zmod,
    show m - 1 + p = p + m - 1 by omega]

/-- **Binary digit formula** (algebraic proof via `\mathbb{F}_2[[x]]` and Lucas's theorem):
for every `m ≥ 1` and `n : ℕ`, `orbit m n = binXorMask (m - 1) n`. -/
theorem orbit_eq_binXorMask_alg {m n : ℕ} (hm : 1 ≤ m) :
    orbit m n = binXorMask (m - 1) n := by
  rw [orbit_eq_sigmaWord_choose hm, sigmaWord_def, binXorMask_def]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff, decide_eq_true_eq]
  intro _
  exact choose_add_sub_one_odd_iff hm

/-! ### Vertical constancy on `{0, 1}` and vertical periodicity -/

/-- For `n ∈ {0, 1}`, the vertical sequence `m ↦ orbit m n` is constant. -/
theorem orbit_vertical_const_zero_one (m : ℕ) {n : ℕ} (hn : n = 0 ∨ n = 1) :
    orbit m n = orbit 0 n := by
  rcases hn with rfl | rfl
  · exact (inDomain_orbit m).1
  · exact (inDomain_orbit m).2.1

private lemma testBit_mod_two_pow {x K i : ℕ} (hi : i < K) :
    (x % 2 ^ K).testBit i = x.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  congr 2
  obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 hi
  have hx : x = x % 2 ^ K + 2 ^ i * (2 * q * (x / 2 ^ K)) := by
    calc
      x = x % 2 ^ K + 2 ^ K * (x / 2 ^ K) := (Nat.mod_add_div x (2 ^ K)).symm
      _ = x % 2 ^ K + 2 ^ (i + 1) * q * (x / 2 ^ K) := by rw [hq]
      _ = x % 2 ^ K + 2 ^ i * (2 * q * (x / 2 ^ K)) := by rw [pow_succ]; ring
  conv_rhs => rw [hx, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), mul_assoc,
    Nat.add_mul_mod_self_left]

private lemma land_add_two_pow_eq_of_lt {p x K : ℕ} (hp : p < 2 ^ K) :
    p &&& (x + 2 ^ K) = p &&& x := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.testBit_and, Nat.testBit_and]
  by_cases hi : i < K
  · rw [← testBit_mod_two_pow (x := x + 2 ^ K) hi, Nat.add_mod_right, testBit_mod_two_pow hi]
  · have hlt : p < 2 ^ i := hp.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    simp [Nat.testBit_eq_false_of_lt hlt]

private lemma land_two_pow_sub_one_eq_self {p K : ℕ} (hp : p < 2 ^ K) :
    p &&& (2 ^ K - 1) = p := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.testBit_and]
  by_cases hi : i < K
  · have hbit : (2 ^ K - 1).testBit i = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 (show i + 1 ≤ K by omega)
      have hqpos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with rfl | hqpos
        · simp at hq
        · exact hqpos
      have hsub : 2 ^ K - 1 = (2 ^ i - 1) + 2 ^ i * (2 * q - 1) := by
        rw [hq, pow_succ]
        have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
        zify [show 1 ≤ 2 ^ i * 2 * q by nlinarith, show 1 ≤ 2 * q by omega,
          show 1 ≤ 2 ^ i by omega]
        ring
      rw [hsub, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i),
        Nat.div_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos i) Nat.zero_lt_one), zero_add]
      have hodd : (2 * q - 1) % 2 = 1 := by omega
      simp [hodd]
    rw [hbit, Bool.and_true]
  · have hlt : p < 2 ^ i := hp.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    simp [Nat.testBit_eq_false_of_lt hlt]

/-- Vertical periodicity of the orbit: for fixed `n ≥ 2`, the sequence `m ↦ orbit m n` is
periodic in `m` with period dividing `2 ^ Nat.clog 2 (Nat.log 2 n + 1)`. -/
theorem orbit_vertical_periodic (m : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    orbit (m + 2 ^ Nat.clog 2 (Nat.log 2 n + 1)) n = orbit m n := by
  let K := Nat.clog 2 (Nat.log 2 n + 1)
  have hlog : Nat.log 2 n + 1 ≤ 2 ^ K := Nat.le_pow_clog Nat.one_lt_two (Nat.log 2 n + 1)
  have hpos : 0 < Nat.log 2 n := Nat.log_pos Nat.one_lt_two hn
  have h2 : 2 ≤ 2 ^ K := (Nat.succ_le_succ hpos).trans hlog
  have hm1 : 1 ≤ m + 2 ^ K := by omega
  rw [orbit_eq_binXorMask hm1, binXorMask_eq_xorFinset_log]
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · rw [zero_add, orbit_zero, bool_eq_iff_zmod, xorFinset_to_zmod, Finset.sum_filter,
      Finset.sum_eq_single 0]
    · have hland : 0 &&& (2 ^ K - 1) = 0 := by simp
      simp only [hland, ↓reduceIte, Nat.testBit_zero]
    · intro p hp hp0
      have hp' : p < 2 ^ K := (Finset.mem_range.mp hp).trans_le hlog
      rw [land_two_pow_sub_one_eq_self hp']
      simp [hp0]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  · rw [orbit_eq_binXorMask hmpos, binXorMask_eq_xorFinset_log]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun hp ↦ ?_
    have hp' : p < 2 ^ K := hp.trans_le hlog
    have heq : m + 2 ^ K - 1 = (m - 1) + 2 ^ K := by omega
    rw [heq, land_add_two_pow_eq_of_lt hp']

end Papers.arxiv_2604_06243
