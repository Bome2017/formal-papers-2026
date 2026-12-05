module

public import Papers.arxiv_2610_03837.Basic

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Complexity Formula Along Powers of Four (`arXiv:2610.03837v1`)

This module formalizes Section 3 of Allouche, Rampersad, Rigo, Shallit, and Stipulanti,
*"An example of an automatic sequence with non-regular abelian complexity"* (`arXiv:2610.03837v1`):
- additive letter weights `Papers.arxiv_2610_03837.wordWeight`, iterated morphism weights
  `Papers.arxiv_2610_03837.iterWeight`, and extremal length-$4^m$ factor weights
  `Papers.arxiv_2610_03837.maxFactorWeight`,
- the recurrence `Papers.arxiv_2610_03837.maxFactorWeight_succ`:
  $$H_{m+1} = H_m + 3 \max_{a \in \mathbb{Z}/3\mathbb{Z}} \mathrm{wt}_m(a),$$
- the exact formula for $\rho_{\mathbf{b}}^{\mathrm{ab}}(4^m)$:
  - `Papers.arxiv_2610_03837.abelianComplexityPowFour_sub`: $a(m + 1) - a(m) = 3 g(m)$,
  - `Papers.arxiv_2610_03837.abelianComplexityPowFour_eq`: $a(m) = 2 + 3 \sum_{j=0}^{m-1} g(j)$,
  - `Papers.arxiv_2610_03837.abelianComplexityPowFour_modEq`: $a(m) \equiv 2 \pmod{3}$.

## Main declarations

- `Papers.arxiv_2610_03837.wordWeight`, `Papers.arxiv_2610_03837.iterWeight`,
  `Papers.arxiv_2610_03837.iterWeight_succ`: additive word weights and iterated morphism weight
  recurrence $\mathrm{wt}_{m+1}(a) = 3\mathrm{wt}_m(a) + \mathrm{wt}_m(a+1)$.
- `Papers.arxiv_2610_03837.maxFactorWeight`,
  `Papers.arxiv_2610_03837.isGreatest_maxFactorWeight`,
  `Papers.arxiv_2610_03837.maxFactorWeight_succ`: maximum weight $H_m$ of length-$4^m$ factors of
  $\mathbf{s}$ and recurrence $H_{m+1} = H_m + 3\max_a \mathrm{wt}_m(a)$.
- `Papers.arxiv_2610_03837.abelianComplexityPowFour_succ`,
  `Papers.arxiv_2610_03837.abelianComplexityPowFour_sub`,
  `Papers.arxiv_2610_03837.abelianComplexityPowFour_sub_int`,
  `Papers.arxiv_2610_03837.abelianComplexityPowFour_eq`,
  `Papers.arxiv_2610_03837.abelianComplexityPowFour_modEq`: exact recurrence, closed sum formula,
  and modulo-$3$ congruence for $\rho_{\mathbf{b}}^{\mathrm{ab}}(4^m)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.03837v1`), Section 3:
- : `wordWeight`, `iterWeight`, `iterWeight_succ`, `maxFactorWeight`,
  `isGreatest_maxFactorWeight`, `maxFactorWeight_succ`.
- : `abelianComplexityPowFour_succ`,
  `abelianComplexityPowFour_sub`, `abelianComplexityPowFour_sub_int`,
  `abelianComplexityPowFour_eq`, `abelianComplexityPowFour_modEq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_03837

open InfiniteWord TauCeti

private lemma eq_zero_or_one_or_two (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  have ha : a.val < 3 := ZMod.val_lt a
  have hval : (a.val : ZMod 3) = a := ZMod.natCast_zmod_val a
  rcases (show a.val = 0 ∨ a.val = 1 ∨ a.val = 2 by omega) with h | h | h
  · left; rw [← hval, h, Nat.cast_zero]
  · right; left; rw [← hval, h, Nat.cast_one]
  · right; right; rw [← hval, h]; rfl

/-! ### 1. Word Weights, Iterated Block Weights, and Extremal Factor Weights -/

section Extrema

/-- Additive weight of a finite word `w : List (ZMod 3)` under a letter-weight assignment
`wt : ZMod 3 → ℝ`. -/
def wordWeight (wt : ZMod 3 → ℝ) (w : List (ZMod 3)) : ℝ :=
  (w.map wt).sum

/-- Definitional unfolding of `wordWeight`. -/
theorem wordWeight_def (wt : ZMod 3 → ℝ) (w : List (ZMod 3)) :
    wordWeight wt w = (w.map wt).sum :=
  rfl

/-- Weight of the empty word is `0`. -/
@[simp, grind =]
theorem wordWeight_nil (wt : ZMod 3 → ℝ) : wordWeight wt [] = 0 :=
  rfl

/-- Weight of a cons word `a :: w` is `wt a + wordWeight wt w`. -/
@[simp, grind =]
theorem wordWeight_cons (wt : ZMod 3 → ℝ) (a : ZMod 3) (w : List (ZMod 3)) :
    wordWeight wt (a :: w) = wt a + wordWeight wt w :=
  rfl

/-- Weight is additive under word concatenation. -/
@[simp, grind =]
theorem wordWeight_append (wt : ZMod 3 → ℝ) (u v : List (ZMod 3)) :
    wordWeight wt (u ++ v) = wordWeight wt u + wordWeight wt v := by
  rw [wordWeight_def, wordWeight_def, wordWeight_def, List.map_append, List.sum_append]

/-- Weight `wt_m(a) = wt(σ^m(a))` of the `m`-fold morphism iterate of letter `a : ZMod 3`. -/
def iterWeight (wt : ZMod 3 → ℝ) (m : ℕ) (a : ZMod 3) : ℝ :=
  wordWeight wt (sigmaMorphism.iterWord a m)

/-- Definitional unfolding of `iterWeight`. -/
theorem iterWeight_def (wt : ZMod 3 → ℝ) (m : ℕ) (a : ZMod 3) :
    iterWeight wt m a = wordWeight wt (sigmaMorphism.iterWord a m) :=
  rfl

/-- At `m = 0`, `iterWeight wt 0 a = wt a`. -/
@[simp, grind =]
theorem iterWeight_zero (wt : ZMod 3 → ℝ) (a : ZMod 3) : iterWeight wt 0 a = wt a := by
  rw [iterWeight_def, UniformMorphism.iterWord_zero, wordWeight_cons, wordWeight_nil, add_zero]

private lemma expandWord_iterate_append (m : ℕ) (u v : List (ZMod 3)) :
    sigmaMorphism.expandWord^[m] (u ++ v) =
      sigmaMorphism.expandWord^[m] u ++ sigmaMorphism.expandWord^[m] v := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, UniformMorphism.expandWord_append]

private lemma iterWord_sigmaMorphism_succ (a : ZMod 3) (m : ℕ) :
    sigmaMorphism.iterWord a (m + 1) =
      sigmaMorphism.iterWord a m ++ sigmaMorphism.iterWord a m ++
        sigmaMorphism.iterWord a m ++ sigmaMorphism.iterWord (a + 1) m := by
  rw [UniformMorphism.iterWord_succ', wordBlock_sigmaMorphism,
    show ([a, a, a, a + 1] : List (ZMod 3)) = (([a] ++ [a]) ++ [a]) ++ [a + 1] by rfl,
    expandWord_iterate_append, expandWord_iterate_append, expandWord_iterate_append]
  simp only [UniformMorphism.iterWord_def]

/-- Recurrence `wt_{m+1}(a) = 3 * wt_m(a) + wt_m(a + 1)` for iterated block weights. -/
theorem iterWeight_succ (wt : ZMod 3 → ℝ) (m : ℕ) (a : ZMod 3) :
    iterWeight wt (m + 1) a = 3 * iterWeight wt m a + iterWeight wt m (a + 1) := by
  rw [iterWeight_def, iterWord_sigmaMorphism_succ, wordWeight_append, wordWeight_append,
    wordWeight_append]
  simp only [iterWeight_def]
  ring

/-- Greatest weight `H_m` among all length-`4^m` factors of `seqS`. -/
noncomputable def maxFactorWeight (wt : ZMod 3 → ℝ) (m : ℕ) : ℝ :=
  sSup (wordWeight wt '' oneSidedLanguageOfLength seqS (4 ^ m))

/-- Definitional unfolding of `maxFactorWeight`. -/
theorem maxFactorWeight_def (wt : ZMod 3 → ℝ) (m : ℕ) :
    maxFactorWeight wt m = sSup (wordWeight wt '' oneSidedLanguageOfLength seqS (4 ^ m)) :=
  rfl

/-- `maxFactorWeight wt m` is the greatest element of the set of weights of length-`4^m`
factors of `seqS`. -/
theorem isGreatest_maxFactorWeight (wt : ZMod 3 → ℝ) (m : ℕ) :
    IsGreatest (wordWeight wt '' oneSidedLanguageOfLength seqS (4 ^ m))
      (maxFactorWeight wt m) := by
  classical
  have hne : (wordWeight wt '' oneSidedLanguageOfLength seqS (4 ^ m)).Nonempty :=
    ⟨wordWeight wt (infSlice seqS 0 (4 ^ m)), infSlice seqS 0 (4 ^ m),
      mem_oneSidedLanguageOfLength_iff.mpr ⟨0, rfl⟩, rfl⟩
  have hfin : (wordWeight wt '' oneSidedLanguageOfLength seqS (4 ^ m)).Finite :=
    (oneSidedLanguageOfLength_finite seqS (4 ^ m)).image (wordWeight wt)
  obtain ⟨x, hxF, hx_max⟩ := hfin.toFinset.exists_max_image id (hfin.toFinset_nonempty.mpr hne)
  have hx_mem : x ∈ wordWeight wt '' oneSidedLanguageOfLength seqS (4 ^ m) :=
    hfin.mem_toFinset.mp hxF
  have hgr : IsGreatest (wordWeight wt '' oneSidedLanguageOfLength seqS (4 ^ m)) x :=
    ⟨hx_mem, fun y hy ↦ hx_max y (hfin.mem_toFinset.mpr hy)⟩
  have hsup : maxFactorWeight wt m = x := hgr.csSup_eq
  exact hsup ▸ hgr

private lemma wordWeight_le_maxFactorWeight (wt : ZMod 3 → ℝ) {m : ℕ} {u : List (ZMod 3)}
    (hu : u ∈ oneSidedLanguageOfLength seqS (4 ^ m)) :
    wordWeight wt u ≤ maxFactorWeight wt m :=
  (isGreatest_maxFactorWeight wt m).2 ⟨u, hu, rfl⟩

private def bridgeFactor (m : ℕ) (b : ZMod 3) (t : ℕ) : List (ZMod 3) :=
  (sigmaMorphism.iterWord b m).drop t ++ (sigmaMorphism.iterWord (b + 1) m).take t

private lemma seqS_pair_of_infSlice_two {p : ℕ} {a b : ZMod 3}
    (hp : infSlice seqS p 2 = [a, b]) :
    seqS p = a ∧ seqS (p + 1) = b := by
  have h0 := congrArg (·[0]?) hp
  have h1 := congrArg (·[1]?) hp
  rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
    getElem_infSlice] at h0
  rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
    getElem_infSlice] at h1
  exact ⟨Option.some.inj h0, Option.some.inj h1⟩

private lemma drop_append_take_mem_language (m : ℕ) (a b : ZMod 3) {t : ℕ} (ht : t ≤ 4 ^ m) :
    (sigmaMorphism.iterWord a m).drop t ++ (sigmaMorphism.iterWord b m).take t ∈
      oneSidedLanguageOfLength seqS (4 ^ m) := by
  obtain ⟨p, hp⟩ := mem_oneSidedLanguageOfLength_iff.mp
    (mem_oneSidedLanguageOfLength_seqS_two a b)
  obtain ⟨hp0, hp1⟩ := seqS_pair_of_infSlice_two hp
  have h2m : infSlice seqS (4 ^ m * p) (2 * 4 ^ m) =
      sigmaMorphism.iterWord a m ++ sigmaMorphism.iterWord b m := by
    have h := infSlice_seqS_pow_four_mul_two m p
    rwa [hp0, hp1] at h
  have hdrop : (infSlice seqS (4 ^ m * p) (2 * 4 ^ m)).drop t =
      (sigmaMorphism.iterWord a m).drop t ++ sigmaMorphism.iterWord b m := by
    rw [h2m, List.drop_append, sigmaMorphism.length_iterWord, Nat.sub_eq_zero_of_le ht,
      List.drop_zero]
  have htake : ((infSlice seqS (4 ^ m * p) (2 * 4 ^ m)).drop t).take (4 ^ m) =
      (sigmaMorphism.iterWord a m).drop t ++ (sigmaMorphism.iterWord b m).take t := by
    rw [hdrop, List.take_append]
    have hlen_drop : ((sigmaMorphism.iterWord a m).drop t).length = 4 ^ m - t := by
      rw [List.length_drop, sigmaMorphism.length_iterWord]
    rw [hlen_drop, List.take_of_length_le (by omega), show 4 ^ m - (4 ^ m - t) = t by omega]
  rw [infSlice_drop, infSlice_take, Nat.min_eq_left (by omega)] at htake
  exact mem_oneSidedLanguageOfLength_iff.mpr ⟨4 ^ m * p + t, htake⟩

private lemma bridgeFactor_mem_language (m : ℕ) (b : ZMod 3) {t : ℕ} (ht : t ≤ 4 ^ m) :
    bridgeFactor m b t ∈ oneSidedLanguageOfLength seqS (4 ^ m) :=
  drop_append_take_mem_language m b (b + 1) ht

private lemma infSlice_pow_four_succ_decomp (i m : ℕ) :
    let k := i / 4 ^ m
    let r := i % 4 ^ m
    infSlice seqS i (4 ^ (m + 1)) =
      (sigmaMorphism.iterWord (seqS k) m).drop r ++
        sigmaMorphism.iterWord (seqS (k + 1)) m ++
        sigmaMorphism.iterWord (seqS (k + 2)) m ++
        sigmaMorphism.iterWord (seqS (k + 3)) m ++
        (sigmaMorphism.iterWord (seqS (k + 4)) m).take r := by
  intro k r
  have hpow : 0 < 4 ^ m := pow_pos (by norm_num) m
  have hi : i = 4 ^ m * k + r := (Nat.div_add_mod i (4 ^ m)).symm
  have hr : r < 4 ^ m := Nat.mod_lt i hpow
  have h4 : 4 ^ (m + 1) = (4 ^ m - r) + (4 ^ m + (4 ^ m + (4 ^ m + r))) := by
    rw [pow_succ']
    omega
  have ha1 : (4 ^ m * k + r) + (4 ^ m - r) = 4 ^ m * (k + 1) := by
    rw [mul_add, mul_one]
    omega
  have ha2 : 4 ^ m * (k + 1) + 4 ^ m = 4 ^ m * (k + 2) := by ring
  have ha3 : 4 ^ m * (k + 2) + 4 ^ m = 4 ^ m * (k + 3) := by ring
  have ha4 : 4 ^ m * (k + 3) + 4 ^ m = 4 ^ m * (k + 4) := by ring
  have hs0 : infSlice seqS (4 ^ m * k + r) (4 ^ m - r) =
      (sigmaMorphism.iterWord (seqS k) m).drop r := by
    rw [← infSlice_seqS_pow_four_mul m k, infSlice_drop]
  have hs4 : infSlice seqS (4 ^ m * (k + 4)) r =
      (sigmaMorphism.iterWord (seqS (k + 4)) m).take r := by
    rw [← infSlice_seqS_pow_four_mul m (k + 4), infSlice_take, Nat.min_eq_left hr.le]
  conv_lhs => rw [hi, h4]
  rw [infSlice_add, infSlice_add, infSlice_add, infSlice_add, ha1, ha2, ha3, ha4,
    hs0, hs4, infSlice_seqS_pow_four_mul m (k + 1), infSlice_seqS_pow_four_mul m (k + 2),
    infSlice_seqS_pow_four_mul m (k + 3)]
  simp only [List.append_assoc]

private lemma maxFactorWeight_succ_le (wt : ZMod 3 → ℝ) (m : ℕ) :
    maxFactorWeight wt (m + 1) ≤
      maxFactorWeight wt m + 3 * Finset.univ.sup' Finset.univ_nonempty (iterWeight wt m) := by
  obtain ⟨u, hu, hu_eq⟩ := (isGreatest_maxFactorWeight wt (m + 1)).1
  rw [← hu_eq]
  rw [mem_oneSidedLanguageOfLength_iff] at hu
  obtain ⟨i, rfl⟩ := hu
  set k := i / 4 ^ m
  set r := i % 4 ^ m
  have hr : r ≤ 4 ^ m := (Nat.mod_lt i (pow_pos (by norm_num) m)).le
  have hdec := infSlice_pow_four_succ_decomp i m
  dsimp only at hdec
  have hwt : wordWeight wt (infSlice seqS i (4 ^ (m + 1))) =
      wordWeight wt ((sigmaMorphism.iterWord (seqS k) m).drop r ++
        (sigmaMorphism.iterWord (seqS (k + 4)) m).take r) +
        iterWeight wt m (seqS (k + 1)) +
        iterWeight wt m (seqS (k + 2)) +
        iterWeight wt m (seqS (k + 3)) := by
    rw [hdec]
    simp only [wordWeight_append, iterWeight_def]
    ring
  have hbr : wordWeight wt ((sigmaMorphism.iterWord (seqS k) m).drop r ++
      (sigmaMorphism.iterWord (seqS (k + 4)) m).take r) ≤ maxFactorWeight wt m :=
    wordWeight_le_maxFactorWeight wt (drop_append_take_mem_language m (seqS k) (seqS (k + 4)) hr)
  have h1 : iterWeight wt m (seqS (k + 1)) ≤
      Finset.univ.sup' Finset.univ_nonempty (iterWeight wt m) :=
    Finset.le_sup' (iterWeight wt m) (Finset.mem_univ _)
  have h2 : iterWeight wt m (seqS (k + 2)) ≤
      Finset.univ.sup' Finset.univ_nonempty (iterWeight wt m) :=
    Finset.le_sup' (iterWeight wt m) (Finset.mem_univ _)
  have h3 : iterWeight wt m (seqS (k + 3)) ≤
      Finset.univ.sup' Finset.univ_nonempty (iterWeight wt m) :=
    Finset.le_sup' (iterWeight wt m) (Finset.mem_univ _)
  linarith

private lemma bridgeFactor_succ_left (m : ℕ) (c : ZMod 3) {t : ℕ} (ht : t < 4 ^ m) :
    bridgeFactor (m + 1) (c - 1) (2 * 4 ^ m + t) =
      (sigmaMorphism.iterWord (c - 1) m).drop t ++
        sigmaMorphism.iterWord c m ++
        sigmaMorphism.iterWord c m ++
        sigmaMorphism.iterWord c m ++
        (sigmaMorphism.iterWord c m).take t := by
  have hc1 : (c - 1 : ZMod 3) + 1 = c := by ring
  set U := fun a : ZMod 3 ↦ sigmaMorphism.iterWord a m
  have hlen : ∀ a : ZMod 3, (U a).length = 4 ^ m := fun a ↦ sigmaMorphism.length_iterWord a m
  have hL : sigmaMorphism.iterWord (c - 1) (m + 1) =
      (U (c - 1) ++ U (c - 1)) ++ (U (c - 1) ++ U c) := by
    rw [iterWord_sigmaMorphism_succ, hc1]
    simp only [U, List.append_assoc]
  have hR : sigmaMorphism.iterWord c (m + 1) =
      (U c ++ U c) ++ (U c ++ U (c + 1)) := by
    rw [iterWord_sigmaMorphism_succ]
    simp only [U, List.append_assoc]
  have hdrop : (sigmaMorphism.iterWord (c - 1) (m + 1)).drop (2 * 4 ^ m + t) =
      (U (c - 1)).drop t ++ U c := by
    rw [hL, List.drop_append]
    have hlen2 : (U (c - 1) ++ U (c - 1)).length = 2 * 4 ^ m := by
      rw [List.length_append, hlen, two_mul]
    rw [hlen2, List.drop_of_length_le (by omega), List.nil_append,
      show 2 * 4 ^ m + t - 2 * 4 ^ m = t by omega, List.drop_append, hlen,
      Nat.sub_eq_zero_of_le ht.le, List.drop_zero]
  have htake : (sigmaMorphism.iterWord c (m + 1)).take (2 * 4 ^ m + t) =
      U c ++ U c ++ (U c).take t := by
    rw [hR, List.take_append]
    have hlen2 : (U c ++ U c).length = 2 * 4 ^ m := by
      rw [List.length_append, hlen, two_mul]
    rw [hlen2, List.take_of_length_le (by omega), show 2 * 4 ^ m + t - 2 * 4 ^ m = t by omega,
      List.take_append, hlen, Nat.sub_eq_zero_of_le ht.le, List.take_zero, List.append_nil]
  rw [bridgeFactor, hc1, hdrop, htake]
  simp only [U, List.append_assoc]

private lemma bridgeFactor_succ_right (m : ℕ) (c : ZMod 3) {t : ℕ} (_ht : t < 4 ^ m) :
    bridgeFactor (m + 1) (c - 1) (3 * 4 ^ m + t) =
      (sigmaMorphism.iterWord c m).drop t ++
        sigmaMorphism.iterWord c m ++
        sigmaMorphism.iterWord c m ++
        sigmaMorphism.iterWord c m ++
        (sigmaMorphism.iterWord (c + 1) m).take t := by
  have hc1 : (c - 1 : ZMod 3) + 1 = c := by ring
  set U := fun a : ZMod 3 ↦ sigmaMorphism.iterWord a m
  have hlen : ∀ a : ZMod 3, (U a).length = 4 ^ m := fun a ↦ sigmaMorphism.length_iterWord a m
  have hL : sigmaMorphism.iterWord (c - 1) (m + 1) =
      (U (c - 1) ++ U (c - 1) ++ U (c - 1)) ++ U c := by
    rw [iterWord_sigmaMorphism_succ, hc1]
  have hR : sigmaMorphism.iterWord c (m + 1) =
      (U c ++ U c ++ U c) ++ U (c + 1) := by
    rw [iterWord_sigmaMorphism_succ]
  have hdrop : (sigmaMorphism.iterWord (c - 1) (m + 1)).drop (3 * 4 ^ m + t) =
      (U c).drop t := by
    rw [hL, List.drop_append]
    have hlen3 : (U (c - 1) ++ U (c - 1) ++ U (c - 1)).length = 3 * 4 ^ m := by
      rw [List.length_append, List.length_append, hlen]
      ring
    rw [hlen3, List.drop_of_length_le (by omega), List.nil_append,
      show 3 * 4 ^ m + t - 3 * 4 ^ m = t by omega]
  have htake : (sigmaMorphism.iterWord c (m + 1)).take (3 * 4 ^ m + t) =
      U c ++ U c ++ U c ++ (U (c + 1)).take t := by
    rw [hR, List.take_append]
    have hlen3 : (U c ++ U c ++ U c).length = 3 * 4 ^ m := by
      rw [List.length_append, List.length_append, hlen]
      ring
    rw [hlen3, List.take_of_length_le (by omega), show 3 * 4 ^ m + t - 3 * 4 ^ m = t by omega]
  rw [bridgeFactor, hc1, hdrop, htake]
  simp only [U, List.append_assoc]

private noncomputable def stepMaxLetter (wt : ZMod 3 → ℝ) (m : ℕ) (a : ZMod 3) : ZMod 3 :=
  if iterWeight wt (m + 1) (a - 1) ≤ iterWeight wt (m + 1) a then a else a - 1

private lemma stepMaxLetter_spec (wt : ZMod 3 → ℝ) {m : ℕ} {a : ZMod 3}
    (ha : ∀ x : ZMod 3, iterWeight wt m x ≤ iterWeight wt m a) :
    (stepMaxLetter wt m a = a ∨ stepMaxLetter wt m a = a - 1) ∧
      (∀ x : ZMod 3, iterWeight wt (m + 1) x ≤ iterWeight wt (m + 1) (stepMaxLetter wt m a)) := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  have ha2 : (a + 1 : ZMod 3) + 1 = a - 1 := calc
    (a + 1 : ZMod 3) + 1 = (a - 1) + 3 := by ring
    _ = a - 1 := by rw [h3, add_zero]
  have hadd : iterWeight wt (m + 1) (a + 1) ≤ iterWeight wt (m + 1) a := by
    rw [iterWeight_succ, iterWeight_succ, ha2]
    linarith [ha (a + 1), ha (a - 1)]
  rw [stepMaxLetter]
  split_ifs with hle
  · refine ⟨Or.inl rfl, fun x ↦ ?_⟩
    have hx : x - a = 0 ∨ x - a = 1 ∨ x - a = 2 := eq_zero_or_one_or_two (x - a)
    rcases hx with h0 | h1 | h2
    · rw [show x = a by linear_combination h0]
    · rw [show x = a + 1 by linear_combination h1]
      exact hadd
    · have hsub : x = a - 1 := calc
        x = (x - a) + a := by ring
        _ = 2 + a := by rw [h2]
        _ = (a - 1) + 3 := by ring
        _ = a - 1 := by rw [h3, add_zero]
      rw [hsub]
      exact hle
  · have hlt : iterWeight wt (m + 1) a < iterWeight wt (m + 1) (a - 1) := lt_of_not_ge hle
    refine ⟨Or.inr rfl, fun x ↦ ?_⟩
    have hx : x - a = 0 ∨ x - a = 1 ∨ x - a = 2 := eq_zero_or_one_or_two (x - a)
    rcases hx with h0 | h1 | h2
    · rw [show x = a by linear_combination h0]
      exact hlt.le
    · rw [show x = a + 1 by linear_combination h1]
      exact hadd.trans hlt.le
    · have hsub : x = a - 1 := calc
        x = (x - a) + a := by ring
        _ = 2 + a := by rw [h2]
        _ = (a - 1) + 3 := by ring
        _ = a - 1 := by rw [h3, add_zero]
      rw [hsub]

private lemma wordWeight_bridgeFactor_succ_eq {wt : ZMod 3 → ℝ} {k : ℕ} {b c : ZMod 3} {t : ℕ}
    (ht : t < 4 ^ k)
    (hbr : wordWeight wt (bridgeFactor k b t) = maxFactorWeight wt k)
    (hbc : b = c - 1 ∨ b = c) :
    ∃ pos < 4 ^ (k + 1),
      wordWeight wt (bridgeFactor (k + 1) (c - 1) pos) =
        maxFactorWeight wt k + 3 * iterWeight wt k c := by
  rcases hbc with rfl | rfl
  · refine ⟨2 * 4 ^ k + t, by rw [pow_succ']; omega, ?_⟩
    rw [bridgeFactor_succ_left k c ht]
    simp only [wordWeight_append, iterWeight_def]
    have hc1 : (c - 1 : ZMod 3) + 1 = c := by ring
    have heq : wordWeight wt ((sigmaMorphism.iterWord (c - 1) k).drop t) +
        wordWeight wt ((sigmaMorphism.iterWord c k).take t) = maxFactorWeight wt k := by
      have hb : wordWeight wt ((sigmaMorphism.iterWord (c - 1) k).drop t) +
          wordWeight wt ((sigmaMorphism.iterWord c k).take t) =
          wordWeight wt (bridgeFactor k (c - 1) t) := by
        rw [bridgeFactor, hc1, wordWeight_append]
      exact hb.trans hbr
    linarith
  · refine ⟨3 * 4 ^ k + t, by rw [pow_succ']; omega, ?_⟩
    rw [bridgeFactor_succ_right k b ht]
    simp only [wordWeight_append, iterWeight_def]
    have heq : wordWeight wt ((sigmaMorphism.iterWord b k).drop t) +
        wordWeight wt ((sigmaMorphism.iterWord (b + 1) k).take t) = maxFactorWeight wt k := by
      have hb : wordWeight wt ((sigmaMorphism.iterWord b k).drop t) +
          wordWeight wt ((sigmaMorphism.iterWord (b + 1) k).take t) =
          wordWeight wt (bridgeFactor k b t) := by
        rw [bridgeFactor, wordWeight_append]
      exact hb.trans hbr
    linarith

private lemma bridgeFactor_eq_maxFactorWeight_of_step {wt : ZMod 3 → ℝ} {k pos : ℕ}
    {c c' : ZMod 3} (hpos : pos ≤ 4 ^ (k + 1))
    (hc : ∀ x : ZMod 3, iterWeight wt k x ≤ iterWeight wt k c)
    (hstep : c' = c ∨ c' = c - 1)
    (hwt : wordWeight wt (bridgeFactor (k + 1) (c - 1) pos) =
      maxFactorWeight wt k + 3 * iterWeight wt k c) :
    wordWeight wt (bridgeFactor (k + 1) (c' - 1) pos) = maxFactorWeight wt (k + 1) ∨
      wordWeight wt (bridgeFactor (k + 1) c' pos) = maxFactorWeight wt (k + 1) := by
  have hle_max : maxFactorWeight wt k + 3 * iterWeight wt k c ≤ maxFactorWeight wt (k + 1) :=
    hwt ▸ wordWeight_le_maxFactorWeight wt (bridgeFactor_mem_language (k + 1) (c - 1) hpos)
  have hge_max : maxFactorWeight wt (k + 1) ≤ maxFactorWeight wt k + 3 * iterWeight wt k c := by
    have hsup : Finset.univ.sup' Finset.univ_nonempty (iterWeight wt k) = iterWeight wt k c :=
      le_antisymm (Finset.sup'_le _ _ fun x _ ↦ hc x)
        (Finset.le_sup' (iterWeight wt k) (Finset.mem_univ c))
    rw [← hsup]
    exact maxFactorWeight_succ_le wt k
  have heq : wordWeight wt (bridgeFactor (k + 1) (c - 1) pos) = maxFactorWeight wt (k + 1) :=
    le_antisymm (hwt ▸ hle_max) (hwt ▸ hge_max)
  rcases hstep with rfl | rfl
  · exact Or.inl heq
  · exact Or.inr heq

private lemma exists_bridgeFactor_eq_maxFactorWeight (wt : ZMod 3 → ℝ) (m : ℕ) :
    ∃ (c : ZMod 3) (t : ℕ), t < 4 ^ m ∧
      (∀ x : ZMod 3, iterWeight wt m x ≤ iterWeight wt m c) ∧
      (wordWeight wt (bridgeFactor m (c - 1) t) = maxFactorWeight wt m ∨
        wordWeight wt (bridgeFactor m c t) = maxFactorWeight wt m) := by
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (iterWeight wt 0)
  have hc₀_max : ∀ x : ZMod 3, iterWeight wt 0 x ≤ iterWeight wt 0 c₀ := fun x ↦
    hc₀ ▸ Finset.le_sup' (iterWeight wt 0) (Finset.mem_univ x)
  let c : ℕ → ZMod 3 := Nat.rec c₀ (fun k ak ↦ stepMaxLetter wt k ak)
  have hc_max : ∀ k : ℕ, ∀ x : ZMod 3, iterWeight wt k x ≤ iterWeight wt k (c k) := by
    intro k
    induction k with
    | zero => exact hc₀_max
    | succ k ih => exact (stepMaxLetter_spec wt ih).2
  have hc_step : ∀ k : ℕ, c (k + 1) = c k ∨ c (k + 1) = c k - 1 :=
    fun k ↦ (stepMaxLetter_spec wt (hc_max k)).1
  have hbridge : ∀ k : ℕ, ∃ t < 4 ^ k,
      wordWeight wt (bridgeFactor k (c k - 1) t) = maxFactorWeight wt k ∨
        wordWeight wt (bridgeFactor k (c k) t) = maxFactorWeight wt k := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, by norm_num, Or.inr ?_⟩
      have hbr0 : bridgeFactor 0 (c 0) 0 = [c 0] := by
        rw [bridgeFactor, UniformMorphism.iterWord_zero, UniformMorphism.iterWord_zero]
        rfl
      have hmem0 : ([c 0] : List (ZMod 3)) ∈ oneSidedLanguageOfLength seqS (4 ^ 0) :=
        hbr0 ▸ bridgeFactor_mem_language 0 (c 0) (by norm_num : 0 ≤ 4 ^ 0)
      rw [hbr0, wordWeight_cons, wordWeight_nil, add_zero]
      apply le_antisymm
      · simpa using wordWeight_le_maxFactorWeight wt hmem0
      · obtain ⟨u, hu, hu_eq⟩ := (isGreatest_maxFactorWeight wt 0).1
        rw [← hu_eq]
        rw [mem_oneSidedLanguageOfLength_iff] at hu
        obtain ⟨i, rfl⟩ := hu
        rw [pow_zero, infSlice_one, wordWeight_cons, wordWeight_nil, add_zero]
        simpa [iterWeight_zero] using hc_max 0 (seqS i)
    | succ k ih =>
      obtain ⟨t, ht, hcase⟩ := ih
      rcases hcase with hL | hR
      · obtain ⟨pos, hpos, hwt⟩ :=
          wordWeight_bridgeFactor_succ_eq ht hL (Or.inl rfl)
        exact ⟨pos, hpos, bridgeFactor_eq_maxFactorWeight_of_step
          hpos.le (hc_max k) (hc_step k) hwt⟩
      · obtain ⟨pos, hpos, hwt⟩ :=
          wordWeight_bridgeFactor_succ_eq ht hR (Or.inr rfl)
        exact ⟨pos, hpos, bridgeFactor_eq_maxFactorWeight_of_step
          hpos.le (hc_max k) (hc_step k) hwt⟩
  obtain ⟨t, ht, hcase⟩ := hbridge m
  exact ⟨c m, t, ht, hc_max m, hcase⟩

private lemma le_maxFactorWeight_succ (wt : ZMod 3 → ℝ) (m : ℕ) :
    maxFactorWeight wt m + 3 * Finset.univ.sup' Finset.univ_nonempty (iterWeight wt m) ≤
      maxFactorWeight wt (m + 1) := by
  obtain ⟨cm, t, ht, hc_max, hcase⟩ := exists_bridgeFactor_eq_maxFactorWeight wt m
  have hsup : Finset.univ.sup' Finset.univ_nonempty (iterWeight wt m) = iterWeight wt m cm :=
    le_antisymm (Finset.sup'_le _ _ fun x _ ↦ hc_max x)
      (Finset.le_sup' (iterWeight wt m) (Finset.mem_univ cm))
  rw [hsup]
  rcases hcase with hL | hR
  · obtain ⟨pos, hpos, hwt⟩ := wordWeight_bridgeFactor_succ_eq ht hL (Or.inl rfl)
    exact hwt ▸ wordWeight_le_maxFactorWeight wt
      (bridgeFactor_mem_language (m + 1) (cm - 1) hpos.le)
  · obtain ⟨pos, hpos, hwt⟩ := wordWeight_bridgeFactor_succ_eq ht hR (Or.inr rfl)
    exact hwt ▸ wordWeight_le_maxFactorWeight wt
      (bridgeFactor_mem_language (m + 1) (cm - 1) hpos.le)

/-- **Extremal length-`4^m` factor weight recurrence**:
`H_{m+1} = H_m + 3 * max_{a ∈ ZMod 3} wt_m(a)`. -/
theorem maxFactorWeight_succ (wt : ZMod 3 → ℝ) (m : ℕ) :
    maxFactorWeight wt (m + 1) =
      maxFactorWeight wt m + 3 * Finset.univ.sup' Finset.univ_nonempty (iterWeight wt m) :=
  le_antisymm (maxFactorWeight_succ_le wt m) (le_maxFactorWeight_succ wt m)

end Extrema

/-! ### 2. Exact Formula Along Powers of Four -/

section ComplexityFormula

private def wtZeroPos : ZMod 3 → ℝ := fun a ↦ if a = 0 then 1 else 0

private def wtZeroNeg : ZMod 3 → ℝ := fun a ↦ if a = 0 then -1 else 0

private lemma wordWeight_wtZeroPos (u : List (ZMod 3)) :
    wordWeight wtZeroPos u = (u.count 0 : ℝ) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [wordWeight_cons, ih, List.count_cons]
    by_cases ha : a = 0 <;> simp [wtZeroPos, ha]
    ring

private lemma wordWeight_wtZeroNeg (u : List (ZMod 3)) :
    wordWeight wtZeroNeg u = -(u.count 0 : ℝ) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [wordWeight_cons, ih, List.count_cons]
    by_cases ha : a = 0 <;> simp [wtZeroNeg, ha]

private lemma count_one_infSlice_seqB_eq_count_zero_infSlice_seqS (i n : ℕ) :
    (infSlice seqB i n).count 1 = (infSlice seqS i n).count 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [infSlice_add, infSlice_add, List.count_append, List.count_append, ih]
    congr 1
    simp only [infSlice_one, List.count_singleton, beq_iff_eq, seqB_eq_one_iff]

private lemma image_count_one_seqB_eq_count_zero_seqS (n : ℕ) :
    (fun u : List (Fin 2) ↦ u.count 1) '' oneSidedLanguageOfLength seqB n =
      (fun u : List (ZMod 3) ↦ u.count 0) '' oneSidedLanguageOfLength seqS n := by
  ext k
  simp only [Set.mem_image, mem_oneSidedLanguageOfLength_iff]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    refine ⟨infSlice seqS i n, ⟨i, rfl⟩, ?_⟩
    exact (count_one_infSlice_seqB_eq_count_zero_infSlice_seqS i n).symm
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    refine ⟨infSlice seqB i n, ⟨i, rfl⟩, ?_⟩
    exact count_one_infSlice_seqB_eq_count_zero_infSlice_seqS i n

private lemma maxFactorWeight_wtZeroPos_eq (m : ℕ) :
    maxFactorWeight wtZeroPos m = (oneSidedMaxLetterCount seqB 1 (4 ^ m) : ℝ) := by
  have hM := isGreatest_oneSidedMaxLetterCount seqB 1 (4 ^ m)
  rw [image_count_one_seqB_eq_count_zero_seqS] at hM
  have hgr : IsGreatest (wordWeight wtZeroPos '' oneSidedLanguageOfLength seqS (4 ^ m))
      (oneSidedMaxLetterCount seqB 1 (4 ^ m) : ℝ) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨u, hu, hcnt⟩ := hM.1
      dsimp only at hcnt
      exact ⟨u, hu, by rw [wordWeight_wtZeroPos, hcnt]⟩
    · rintro y ⟨u, hu, rfl⟩
      rw [wordWeight_wtZeroPos]
      exact Nat.cast_le.mpr (hM.2 ⟨u, hu, rfl⟩)
  rw [maxFactorWeight_def]
  exact hgr.csSup_eq

private lemma maxFactorWeight_wtZeroNeg_eq (m : ℕ) :
    maxFactorWeight wtZeroNeg m = -(oneSidedMinLetterCount seqB 1 (4 ^ m) : ℝ) := by
  have hL := isLeast_oneSidedMinLetterCount seqB 1 (4 ^ m)
  rw [image_count_one_seqB_eq_count_zero_seqS] at hL
  have hgr : IsGreatest (wordWeight wtZeroNeg '' oneSidedLanguageOfLength seqS (4 ^ m))
      (-(oneSidedMinLetterCount seqB 1 (4 ^ m) : ℝ)) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨u, hu, hcnt⟩ := hL.1
      dsimp only at hcnt
      exact ⟨u, hu, by rw [wordWeight_wtZeroNeg, hcnt]⟩
    · rintro y ⟨u, hu, rfl⟩
      rw [wordWeight_wtZeroNeg, neg_le_neg_iff]
      exact Nat.cast_le.mpr (hL.2 ⟨u, hu, rfl⟩)
  rw [maxFactorWeight_def]
  exact hgr.csSup_eq

private lemma sup_iterWeight_wtZeroPos_eq (m : ℕ) :
    Finset.univ.sup' Finset.univ_nonempty (iterWeight wtZeroPos m) =
      ((Finset.univ.sup' Finset.univ_nonempty (countN m) : ℕ) : ℝ) := by
  have hev : ∀ a : ZMod 3, iterWeight wtZeroPos m a = (countN m (0 - a) : ℝ) := by
    intro a
    rw [iterWeight_def, wordWeight_wtZeroPos, count_iterWord_sigmaMorphism]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun a _ ↦ ?_
    rw [hev]
    exact Nat.cast_le.mpr (Finset.le_sup' (countN m) (Finset.mem_univ (0 - a)))
  · obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (countN m)
    have hb' : ((Finset.univ.sup' Finset.univ_nonempty (countN m) : ℕ) : ℝ) =
        (countN m b : ℝ) := congrArg Nat.cast hb
    rw [hb']
    have hsub : (0 : ZMod 3) - (0 - b) = b := by ring
    calc
      (countN m b : ℝ) = iterWeight wtZeroPos m (0 - b) := by rw [hev, hsub]
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (iterWeight wtZeroPos m) :=
        Finset.le_sup' (iterWeight wtZeroPos m) (Finset.mem_univ (0 - b))

private lemma sup_iterWeight_wtZeroNeg_eq (m : ℕ) :
    Finset.univ.sup' Finset.univ_nonempty (iterWeight wtZeroNeg m) =
      -((Finset.univ.inf' Finset.univ_nonempty (countN m) : ℕ) : ℝ) := by
  have hev : ∀ a : ZMod 3, iterWeight wtZeroNeg m a = -(countN m (0 - a) : ℝ) := by
    intro a
    rw [iterWeight_def, wordWeight_wtZeroNeg, count_iterWord_sigmaMorphism]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun a _ ↦ ?_
    rw [hev, neg_le_neg_iff]
    exact Nat.cast_le.mpr (Finset.inf'_le (countN m) (Finset.mem_univ (0 - a)))
  · obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (countN m)
    have hb' : ((Finset.univ.inf' Finset.univ_nonempty (countN m) : ℕ) : ℝ) =
        (countN m b : ℝ) := congrArg Nat.cast hb
    rw [hb']
    have hsub : (0 : ZMod 3) - (0 - b) = b := by ring
    calc
      -(countN m b : ℝ) = iterWeight wtZeroNeg m (0 - b) := by rw [hev, hsub]
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (iterWeight wtZeroNeg m) :=
        Finset.le_sup' (iterWeight wtZeroNeg m) (Finset.mem_univ (0 - b))

private lemma maxLetterCount_seqB_pow_four_succ (m : ℕ) :
    oneSidedMaxLetterCount seqB 1 (4 ^ (m + 1)) =
      oneSidedMaxLetterCount seqB 1 (4 ^ m) +
        3 * Finset.univ.sup' Finset.univ_nonempty (countN m) := by
  have h := maxFactorWeight_succ wtZeroPos m
  rw [maxFactorWeight_wtZeroPos_eq, maxFactorWeight_wtZeroPos_eq,
    sup_iterWeight_wtZeroPos_eq] at h
  exact_mod_cast h

private lemma minLetterCount_seqB_pow_four_succ (m : ℕ) :
    oneSidedMinLetterCount seqB 1 (4 ^ (m + 1)) =
      oneSidedMinLetterCount seqB 1 (4 ^ m) +
        3 * Finset.univ.inf' Finset.univ_nonempty (countN m) := by
  have h := maxFactorWeight_succ wtZeroNeg m
  rw [maxFactorWeight_wtZeroNeg_eq, maxFactorWeight_wtZeroNeg_eq,
    sup_iterWeight_wtZeroNeg_eq] at h
  have hreal : (oneSidedMinLetterCount seqB 1 (4 ^ (m + 1)) : ℝ) =
      (oneSidedMinLetterCount seqB 1 (4 ^ m) : ℝ) +
        3 * ((Finset.univ.inf' Finset.univ_nonempty (countN m) : ℕ) : ℝ) := by
    linarith
  exact_mod_cast hreal

/-- **Recurrence for `oneSidedAbelianComplexity seqB` along powers of `4`**:
`oneSidedAbelianComplexity seqB (4 ^ (m + 1)) =`
`oneSidedAbelianComplexity seqB (4 ^ m) + 3 * countRange m`. -/
theorem abelianComplexityPowFour_succ (m : ℕ) :
    oneSidedAbelianComplexity seqB (4 ^ (m + 1)) =
      oneSidedAbelianComplexity seqB (4 ^ m) + 3 * countRange m := by
  rw [oneSidedAbelianComplexity_finTwo_eq, oneSidedAbelianComplexity_finTwo_eq,
    maxLetterCount_seqB_pow_four_succ, minLetterCount_seqB_pow_four_succ, countRange_def]
  have hMLm : oneSidedMinLetterCount seqB 1 (4 ^ m) ≤ oneSidedMaxLetterCount seqB 1 (4 ^ m) :=
    oneSidedMinLetterCount_le_oneSidedMaxLetterCount seqB 1 (4 ^ m)
  have hminmax : Finset.univ.inf' Finset.univ_nonempty (countN m) ≤
      Finset.univ.sup' Finset.univ_nonempty (countN m) :=
    min_countN_le_max_countN m
  omega

/-- **First-difference formula for `oneSidedAbelianComplexity seqB (4 ^ m)`**:
`oneSidedAbelianComplexity seqB (4 ^ (m + 1)) - oneSidedAbelianComplexity seqB (4 ^ m) =`
`3 * countRange m`. -/
theorem abelianComplexityPowFour_sub (m : ℕ) :
    oneSidedAbelianComplexity seqB (4 ^ (m + 1)) - oneSidedAbelianComplexity seqB (4 ^ m) =
      3 * countRange m := by
  rw [abelianComplexityPowFour_succ, Nat.add_sub_cancel_left]

/-- Integer first-difference formula for `oneSidedAbelianComplexity seqB (4 ^ m)`:
`(oneSidedAbelianComplexity seqB (4 ^ (m + 1)) : ℤ) -`
`(oneSidedAbelianComplexity seqB (4 ^ m) : ℤ) = 3 * (countRange m : ℤ)`. -/
theorem abelianComplexityPowFour_sub_int (m : ℕ) :
    (oneSidedAbelianComplexity seqB (4 ^ (m + 1)) : ℤ) -
      (oneSidedAbelianComplexity seqB (4 ^ m) : ℤ) = 3 * (countRange m : ℤ) := by
  rw [abelianComplexityPowFour_succ]
  push_cast
  ring

private lemma abelianComplexity_seqB_one : oneSidedAbelianComplexity seqB 1 = 2 := by
  have hM : IsGreatest
      ((fun u : List (Fin 2) ↦ u.count 1) '' oneSidedLanguageOfLength seqB 1) 1 := by
    refine ⟨⟨infSlice seqB 0 1, mem_oneSidedLanguageOfLength_iff.mpr ⟨0, rfl⟩, by
      rw [infSlice_one, seqB_zero]
      rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact List.count_le_length.trans_eq (length_eq_of_mem_oneSidedLanguageOfLength hu)
  have hL : IsLeast
      ((fun u : List (Fin 2) ↦ u.count 1) '' oneSidedLanguageOfLength seqB 1) 0 := by
    refine ⟨⟨infSlice seqB 3 1, mem_oneSidedLanguageOfLength_iff.mpr ⟨3, rfl⟩, by
      rw [infSlice_one]
      have hb3 : seqB 3 = 0 := by decide
      rw [hb3]
      rfl⟩, fun _ _ ↦ Nat.zero_le _⟩
  exact oneSidedAbelianComplexity_finTwo_eq_of_isGreatest_isLeast seqB hM hL

/-- **Closed sum formula for `oneSidedAbelianComplexity seqB (4 ^ m)`**:
`oneSidedAbelianComplexity seqB (4 ^ m) = 2 + 3 * ∑ j ∈ Finset.range m, countRange j`. -/
theorem abelianComplexityPowFour_eq (m : ℕ) :
    oneSidedAbelianComplexity seqB (4 ^ m) =
      2 + 3 * ∑ j ∈ Finset.range m, countRange j := by
  induction m with
  | zero =>
    simp [abelianComplexity_seqB_one]
  | succ m ih =>
    rw [abelianComplexityPowFour_succ, ih, Finset.sum_range_succ]
    ring

/-- **Modulo-`3` congruence for `oneSidedAbelianComplexity seqB (4 ^ m)`**:
`oneSidedAbelianComplexity seqB (4 ^ m) ≡ 2 [MOD 3]`. -/
theorem abelianComplexityPowFour_modEq (m : ℕ) :
    oneSidedAbelianComplexity seqB (4 ^ m) ≡ 2 [MOD 3] := by
  rw [abelianComplexityPowFour_eq, Nat.modEq_iff_dvd]
  refine ⟨-(∑ j ∈ Finset.range m, countRange j : ℤ), ?_⟩
  push_cast
  ring

end ComplexityFormula

end Papers.arxiv_2610_03837

end
