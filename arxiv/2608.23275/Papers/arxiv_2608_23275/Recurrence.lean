module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Wu, Stefan Grünewald, "On the maximum
   size of 2-weakly compatible split systems", arXiv:2608.23275,
   https://arxiv.org/abs/2608.23275. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23275.Preliminaries
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.PSeries

/-!
# Recurrence and Asymptotic Growth for Split Systems

This module formalizes Section 4 of Wu and Grünewald (`arXiv:2608.23275v1`), establishing the
general recurrence theorem converting linear-plus-sublinear digraph arc bounds on restrictions
into an `O(n ^ k)` size bound on split systems:

* `Papers.arxiv_2608_23275.rpow_div_le_rpow_pow`: Lemma 5,
  `(n - 1) / (n - 1 - k) ≤ ((n - k) / (n - 1 - k)) ^ k` for `1 ≤ k` and `k + 1 < n`.
* `Papers.arxiv_2608_23275.not_rpow_div_le_rpow_pow_half`: counterexample showing Lemma 5 fails
  for `0 < k < 1` at `n = 2, k = 1 / 2`.
* `Papers.arxiv_2608_23275.maxRestrictedCard`: maximum restriction cardinality
  `a_m = max_{Y ⊆ X, #Y = m} #(S|_Y)`.
* `Papers.arxiv_2608_23275.recurrence_step_maxRestrictedCard`: recurrence inequality relating
  `a_m` and `a_{m - 1}`.
* `Papers.arxiv_2608_23275.card_le_const_mul_rpow_of_arcCount_bound`: uniform explicit constant
  bound `#S ≤ C * (#X) ^ k` for all `0 < l < k` (including `0 < k < 1` and `1 ≤ k`).
* `Papers.arxiv_2608_23275.isBigO_card_splitSystem`: Theorem 3,
  `#(S n) = O(n ^ k)`.

## Source correspondence

`2-wc_0726.tex`:

* Section 4, Lemma 5: `rpow_div_le_rpow_pow`.
* Section 4, Theorem 3: `maxRestrictedCard`,
  `recurrence_step_maxRestrictedCard`, `card_le_const_mul_rpow_of_arcCount_bound`,
  `isBigO_card_splitSystem`.

## Formalization Notes

* Lemma 5: in the source, `(n - 1) / (n - 1 - k) ≤
  ((n - k) / (n - 1 - k)) ^ k` is stated for `n > k + 1 > 1` (i.e. `k > 0`), which fails for
  `0 < k < 1` (for example, `n = 2, k = 1 / 2` gives `2 ≤ √3`, false, proved in
  `not_rpow_div_le_rpow_pow_half`) because concavity of `log` requires nonnegative weights
  `1 / k` and `(k - 1) / k`, hence `1 ≤ k`. Theorem 3 remains valid for all `0 < l < k`
  by handling `0 < k < 1` directly with the unapproximated product weight
  `∏_{j=2}^m (j - 1) / (j - 1 - k)`.
-/

open Finset

namespace Papers.arxiv_2608_23275

public section

section LogConcavity

/-- Log-concavity inequality `(n - 1) / (n - 1 - k) ≤ ((n - k) / (n - 1 - k)) ^ k` for `1 ≤ k`
and `k + 1 < n`. -/
theorem rpow_div_le_rpow_pow {n k : ℝ} (hk : 1 ≤ k) (hn : k + 1 < n) :
    (n - 1) / (n - 1 - k) ≤ ((n - k) / (n - 1 - k)) ^ k := by
  have hk0 : 0 < k := by linarith
  have h1 : 0 < n - 1 - k := by linarith
  have h2 : 0 < n - k := by linarith
  have h3 : 0 < n - 1 := by linarith
  let x : ℝ := (n - 1) / (n - k)
  let y : ℝ := (n - 1 - k) / (n - k)
  have hx0 : 0 < x := div_pos h3 h2
  have hy0 : 0 < y := div_pos h1 h2
  have hw1 : 0 ≤ 1 / k := by positivity
  have hw2 : 0 ≤ (k - 1) / k := div_nonneg (by linarith) hk0.le
  have hconv : (1 / k) * x + ((k - 1) / k) * y = 1 := by
    dsimp only [x, y]
    field_simp
    ring
  have hlogx : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
  have hlogy : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy0
  have hcomb : (1 / k) * Real.log x + ((k - 1) / k) * Real.log y ≤ 0 := by
    calc (1 / k) * Real.log x + ((k - 1) / k) * Real.log y
        ≤ (1 / k) * (x - 1) + ((k - 1) / k) * (y - 1) := by
          gcongr
      _ = (1 / k) * x + ((k - 1) / k) * y - (1 / k + (k - 1) / k) := by ring
      _ = 1 - 1 := by
          rw [hconv]
          congr 1
          field_simp
          ring
      _ = 0 := sub_self 1
  have hmul : Real.log x + (k - 1) * Real.log y ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left hcomb hk0.le
    rw [mul_zero] at h
    have heq : k * ((1 / k) * Real.log x + ((k - 1) / k) * Real.log y) =
        Real.log x + (k - 1) * Real.log y := by
      field_simp
    linarith
  have hxy : x / y = (n - 1) / (n - 1 - k) := by
    dsimp only [x, y]
    field_simp
  have h1y : 1 / y = (n - k) / (n - 1 - k) := by
    dsimp only [y]
    field_simp
  have hlog_ineq : Real.log ((n - 1) / (n - 1 - k)) ≤ k * Real.log ((n - k) / (n - 1 - k)) := by
    rw [← hxy, ← h1y, Real.log_div hx0.ne' hy0.ne', Real.log_div one_ne_zero hy0.ne',
      Real.log_one]
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_ineq
  rw [Real.exp_log (div_pos h3 h1), mul_comm k _,
    ← Real.rpow_def_of_pos (div_pos h2 h1) k] at hexp
  exact hexp

/-- Counterexample showing the inequality of `rpow_div_le_rpow_pow` fails for `0 < k < 1` at
`n = 2` and `k = 1 / 2`. -/
theorem not_rpow_div_le_rpow_pow_half :
    ¬ (((2 : ℝ) - 1) / ((2 : ℝ) - 1 - (1 / 2)) ≤
      (((2 : ℝ) - (1 / 2)) / ((2 : ℝ) - 1 - (1 / 2))) ^ (1 / 2 : ℝ)) := by
  intro h
  have hlhs : ((2 : ℝ) - 1) / ((2 : ℝ) - 1 - (1 / 2)) = 2 := by norm_num
  have hrhs : ((2 : ℝ) - (1 / 2)) / ((2 : ℝ) - 1 - (1 / 2)) = 3 := by norm_num
  rw [hlhs, hrhs, ← Real.sqrt_eq_rpow] at h
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  nlinarith

end LogConcavity

section MaxRestrictedCard

variable {α : Type*} [DecidableEq α]

/-- The maximum cardinality `max_{Y ⊆ X, #Y = m} #(S|_Y)` of restrictions of a split system `S`
to `m`-element subsets of `X`. -/
def maxRestrictedCard {X : Finset α} (S : SplitSystem X) (m : ℕ) : ℕ :=
  (X.powersetCard m).attach.sup fun Y ↦ #(S.restrict (mem_powersetCard.mp Y.2).1)

/-- Definitional unfolding of `maxRestrictedCard`. -/
lemma maxRestrictedCard_def {X : Finset α} (S : SplitSystem X) (m : ℕ) :
    maxRestrictedCard S m =
      (X.powersetCard m).attach.sup fun Y ↦ #(S.restrict (mem_powersetCard.mp Y.2).1) := by rfl

/-- Any restriction of `S` to an `m`-element subset `Y ⊆ X` has cardinality at most
`maxRestrictedCard S m`. -/
theorem card_restrict_le_maxRestrictedCard {X Y : Finset α} (S : SplitSystem X)
    (hY : Y ⊆ X) {m : ℕ} (hm : #Y = m) :
    #(S.restrict hY) ≤ maxRestrictedCard S m := by
  rw [maxRestrictedCard_def]
  exact Finset.le_sup (f := fun Z : {Z // Z ∈ X.powersetCard m} ↦
    #(S.restrict (mem_powersetCard.mp Z.2).1)) (mem_attach _ ⟨Y, mem_powersetCard.mpr ⟨hY, hm⟩⟩)

/-- At `m = #X`, `maxRestrictedCard S (#X)` equals `#S`. -/
@[simp]
theorem maxRestrictedCard_card {X : Finset α} (S : SplitSystem X) :
    maxRestrictedCard S (#X) = #S := by
  apply le_antisymm
  · rw [maxRestrictedCard_def]
    refine Finset.sup_le fun Y _ ↦ ?_
    exact SplitSystem.card_restrict_le S (mem_powersetCard.mp Y.2).1
  · simpa only [SplitSystem.restrict_self] using
      card_restrict_le_maxRestrictedCard S Subset.rfl rfl

/-- When `m ≤ #X`, the maximum `maxRestrictedCard S m` is attained by some `m`-element subset
`Y ⊆ X`. -/
theorem exists_subset_card_eq_maxRestrictedCard {X : Finset α} (S : SplitSystem X)
    {m : ℕ} (hm : m ≤ #X) :
    ∃ (Y : Finset α) (hY : Y ⊆ X), #Y = m ∧ #(S.restrict hY) = maxRestrictedCard S m := by
  have hne : (X.powersetCard m).Nonempty := Finset.powersetCard_nonempty.mpr hm
  obtain ⟨Y, -, hsup⟩ := Finset.exists_mem_eq_sup (X.powersetCard m).attach hne.attach
    fun Z ↦ #(S.restrict (mem_powersetCard.mp Z.2).1)
  have hYm := mem_powersetCard.mp Y.2
  exact ⟨Y.1, hYm.1, hYm.2, by rw [maxRestrictedCard_def, hsup]⟩

/-- For `1 ≤ m`, `maxRestrictedCard S m` is bounded above by `2 ^ (m - 1)`. -/
theorem maxRestrictedCard_le_two_pow_pred {X : Finset α} (S : SplitSystem X)
    {m : ℕ} (hm : 1 ≤ m) : maxRestrictedCard S m ≤ 2 ^ (m - 1) := by
  rw [maxRestrictedCard_def]
  refine Finset.sup_le fun Y _ ↦ ?_
  have hYm := mem_powersetCard.mp Y.2
  have hsub : Y.1 ⊆ X := hYm.1
  have hcard : #Y.1 = m := hYm.2
  have hne : Y.1.Nonempty := Finset.card_pos.mp (by omega)
  have hle : #(S.restrict hsub) ≤ Fintype.card (Split Y.1) := Finset.card_le_univ _
  rw [Split.card_split, ite_eq_left_iff.mpr (fun h ↦ absurd hne h), hcard] at hle
  exact hle

/-- Recurrence inequality relating `maxRestrictedCard S m` and `maxRestrictedCard S (m - 1)`. -/
theorem recurrence_step_maxRestrictedCard {X : Finset α} (S : SplitSystem X)
    {c k l : ℝ} {m : ℕ} (hmX : m ≤ #X) (hm1 : 1 < m)
    (hbound : ∀ (Y : Finset α) (hY : Y ⊆ X), #Y = m → ∀ r ∈ Y,
      ((splitDigraph r (S.restrict hY)).arcCount : ℝ) ≤
        k * (#(splitVertexSet r (S.restrict hY)) : ℝ) + c * (#Y : ℝ) ^ l) :
    ((m : ℝ) - 1 - k) * (maxRestrictedCard S m : ℝ) ≤
      ((m : ℝ) - 1) * (maxRestrictedCard S (m - 1) : ℝ) + c * (m : ℝ) ^ l := by
  obtain ⟨Y, hY, hmY, hcardY⟩ := exists_subset_card_eq_maxRestrictedCard S hmX
  have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r, hr⟩ := hYne
  let Sm : SplitSystem Y := S.restrict hY
  have hdig := hbound Y hY hmY r hr
  have harc : (splitDigraph r Sm).arcCount = ∑ x ∈ Y.erase r, #(Sm.xPairs x) :=
    arcCount_splitDigraph_eq_sum_xPairs hr Sm
  have hterm : ∀ x ∈ Y.erase r,
      (maxRestrictedCard S m : ℝ) - (maxRestrictedCard S (m - 1) : ℝ) ≤ (#(Sm.xPairs x) : ℝ) := by
    intro x hx
    have hxY : x ∈ Y := (mem_erase.mp hx).2
    have hcard_er : #(Y.erase x) = m - 1 := by rw [card_erase_of_mem hxY, hmY]
    have hne_er : (Y.erase x).Nonempty := Finset.card_pos.mp (by omega)
    have hxp := card_splitSystem_eq_card_splitRestrict_add_card_xPairs Sm hxY hne_er
    have hres_eq : Sm.restrict (erase_subset x Y) = S.restrict ((erase_subset x Y).trans hY) :=
      SplitSystem.restrict_restrict S hY (erase_subset x Y)
    have hle : #(Sm.restrict (erase_subset x Y)) ≤ maxRestrictedCard S (m - 1) := by
      rw [hres_eq]
      exact card_restrict_le_maxRestrictedCard S ((erase_subset x Y).trans hY) hcard_er
    have hxpR : (#Sm : ℝ) = (#(Sm.restrict (erase_subset x Y)) : ℝ) + (#(Sm.xPairs x) : ℝ) := by
      exact_mod_cast hxp
    have hleR : (#(Sm.restrict (erase_subset x Y)) : ℝ) ≤ (maxRestrictedCard S (m - 1) : ℝ) := by
      exact_mod_cast hle
    have hSmR : (#Sm : ℝ) = (maxRestrictedCard S m : ℝ) := by exact_mod_cast hcardY
    linarith
  have hsum :
      ((#(Y.erase r) : ℕ) : ℝ) *
          ((maxRestrictedCard S m : ℝ) - (maxRestrictedCard S (m - 1) : ℝ)) ≤
        ((splitDigraph r Sm).arcCount : ℝ) := by
    rw [harc]
    push_cast
    calc ((#(Y.erase r) : ℕ) : ℝ) *
          ((maxRestrictedCard S m : ℝ) - (maxRestrictedCard S (m - 1) : ℝ))
        = ∑ _x ∈ Y.erase r,
            ((maxRestrictedCard S m : ℝ) - (maxRestrictedCard S (m - 1) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Y.erase r, (#(Sm.xPairs x) : ℝ) := Finset.sum_le_sum hterm
  have her_card : ((#(Y.erase r) : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [card_erase_of_mem hr, hmY, Nat.cast_sub (by omega), Nat.cast_one]
  have hvert : #(splitVertexSet r Sm) = maxRestrictedCard S m := by
    rw [card_splitVertexSet hr Sm, hcardY]
  rw [her_card] at hsum
  rw [hvert, hmY] at hdig
  linarith

end MaxRestrictedCard

section RecurrenceTheorem

private lemma bernoulli_rpow_le_one_add {t k : ℝ} (ht : 0 ≤ t) (hk0 : 0 < k) (hk1 : k < 1) :
    (1 + t) ^ k ≤ 1 + k * t := by
  have h1t : 0 < 1 + t := by linarith
  have h1kt : 0 < 1 + k * t := by nlinarith
  let u : ℝ := (1 + t) / (1 + k * t)
  let v : ℝ := 1 / (1 + k * t)
  have hu0 : 0 < u := div_pos h1t h1kt
  have hv0 : 0 < v := div_pos one_pos h1kt
  have hcomb : k * u + (1 - k) * v = 1 := by
    dsimp only [u, v]
    field_simp
    ring
  have hlog : k * Real.log u + (1 - k) * Real.log v ≤ 0 := by
    calc k * Real.log u + (1 - k) * Real.log v
        ≤ k * (u - 1) + (1 - k) * (v - 1) := by
          have hlu := Real.log_le_sub_one_of_pos hu0
          have hlv := Real.log_le_sub_one_of_pos hv0
          nlinarith
      _ = k * u + (1 - k) * v - (k + (1 - k)) := by ring
      _ = 1 - 1 := by rw [hcomb]; ring
      _ = 0 := sub_self 1
  have hu_log : Real.log u = Real.log (1 + t) - Real.log (1 + k * t) :=
    Real.log_div h1t.ne' h1kt.ne'
  have hv_log : Real.log v = -Real.log (1 + k * t) := by
    rw [show v = (1 + k * t)⁻¹ from one_div _, Real.log_inv]
  have hlog2 : k * Real.log (1 + t) ≤ Real.log (1 + k * t) := by
    rw [hu_log, hv_log] at hlog
    linarith
  have hexp := Real.exp_le_exp.mpr hlog2
  rw [Real.exp_log h1kt, mul_comm k _, ← Real.rpow_def_of_pos h1t k] at hexp
  exact hexp

private lemma harmonic_Icc_three_le (m : ℕ) (hm : 3 ≤ m) :
    ∑ j ∈ Finset.Icc 3 m, (1 : ℝ) / ((j : ℝ) - 2) ≤ 1 + Real.log ((m : ℝ) - 2) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hset : Finset.Icc 3 3 = {3} := by decide
    rw [hset, Finset.sum_singleton]
    norm_num
  | succ m hm ih =>
    have hsub : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 3 m := by simp
    rw [hsub, Finset.sum_insert hnot]
    have hm2 : (0 : ℝ) < (m : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm2 hm1)
    rw [Real.log_div hm2.ne' hm1.ne'] at hlog
    have hstep : (1 : ℝ) / ((m : ℝ) - 1) ≤
        Real.log ((m : ℝ) - 1) - Real.log ((m : ℝ) - 2) := by
      have heq2 : ((m : ℝ) - 2) / ((m : ℝ) - 1) - 1 = -(1 / ((m : ℝ) - 1)) := by
        field_simp; ring
      linarith
    have heq3 : (((m + 1 : ℕ) : ℝ) - 2) = (m : ℝ) - 1 := by push_cast; ring
    rw [heq3]
    linarith

private noncomputable def smallWeight (k : ℝ) (m : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 2 m, (((j : ℝ) - 1) / ((j : ℝ) - 1 - k))

private lemma smallWeight_pos {k : ℝ} (hk1 : k < 1) (m : ℕ) : 0 < smallWeight k m := by
  rw [smallWeight]
  refine Finset.prod_pos fun j hj ↦ ?_
  have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (mem_Icc.mp hj).1
  exact div_pos (by linarith) (by linarith)

private lemma smallWeight_one (k : ℝ) : smallWeight k 1 = 1 := by
  simp [smallWeight]

private lemma smallWeight_succ {k : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    smallWeight k (m + 1) = ((m : ℝ) / ((m : ℝ) - k)) * smallWeight k m := by
  rw [smallWeight, smallWeight]
  have hsub : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
    ext j; simp only [mem_Icc, mem_insert]; omega
  have hnot : m + 1 ∉ Finset.Icc 2 m := by simp
  rw [hsub, Finset.prod_insert hnot]
  push_cast
  ring_nf

private lemma rpow_le_smallWeight {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ^ k ≤ smallWeight k m := by
  induction m, hm using Nat.le_induction with
  | base => simp [smallWeight_one]
  | succ m hm ih =>
    rw [smallWeight_succ hm]
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hmk : 0 < (m : ℝ) - k := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hbern := bernoulli_rpow_le_one_add (div_nonneg zero_le_one hm0.le) hk0 hk1
    have hfrac : 1 + k * (1 / (m : ℝ)) ≤ (m : ℝ) / ((m : ℝ) - k) := by
      rw [le_div_iff₀ hmk]
      have hsq : 0 ≤ k ^ 2 := sq_nonneg k
      have heq : (1 + k * (1 / (m : ℝ))) * ((m : ℝ) - k) = ((m : ℝ) ^ 2 - k ^ 2) / (m : ℝ) := by
        field_simp; ring
      rw [heq, div_le_iff₀ hm0]
      nlinarith
    have hstep : (1 + 1 / (m : ℝ)) ^ k ≤ (m : ℝ) / ((m : ℝ) - k) := hbern.trans hfrac
    have hsplit : ((m + 1 : ℕ) : ℝ) = (1 + 1 / (m : ℝ)) * (m : ℝ) := by
      push_cast; field_simp
    rw [hsplit, Real.mul_rpow (by positivity) hm0.le]
    exact mul_le_mul hstep ih (Real.rpow_nonneg hm0.le k) (div_nonneg hm0.le hmk.le)

private lemma smallWeight_le_exp_mul_rpow {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {m : ℕ}
    (hm : 1 ≤ m) :
    smallWeight k m ≤ Real.exp (k / (1 - k) + k) * (m : ℝ) ^ k := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [smallWeight_one, Nat.cast_one, Real.one_rpow, mul_one]
    exact Real.one_le_exp (add_nonneg (div_nonneg hk0.le (by linarith)) hk0.le)
  · have hm_ge2 : 2 ≤ m := hm2
    have hprod : smallWeight k m ≤
        Real.exp (∑ j ∈ Finset.Icc 2 m, k / ((j : ℝ) - 1 - k)) := by
      rw [smallWeight, Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      · have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (mem_Icc.mp hj).1
        exact div_nonneg (by linarith) (by linarith)
      · have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (mem_Icc.mp hj).1
        have hden : 0 < (j : ℝ) - 1 - k := by linarith
        have heq : ((j : ℝ) - 1) / ((j : ℝ) - 1 - k) = k / ((j : ℝ) - 1 - k) + 1 := by
          field_simp; ring
        rw [heq]
        exact Real.add_one_le_exp _
    have hsum_split : Finset.Icc 2 m = insert 2 (Finset.Icc 3 m) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    have h2not : 2 ∉ Finset.Icc 3 m := by simp
    have hsum1 : ∑ j ∈ Finset.Icc 2 m, k / ((j : ℝ) - 1 - k) =
        k / (1 - k) + ∑ j ∈ Finset.Icc 3 m, k / ((j : ℝ) - 1 - k) := by
      rw [hsum_split, Finset.sum_insert h2not]
      norm_num
    have hsum2 : ∑ j ∈ Finset.Icc 3 m, k / ((j : ℝ) - 1 - k) ≤
        k * ∑ j ∈ Finset.Icc 3 m, (1 : ℝ) / ((j : ℝ) - 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj3 : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (mem_Icc.mp hj).1
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left hk0.le (by linarith) (by linarith)
    have hharm : ∑ j ∈ Finset.Icc 3 m, (1 : ℝ) / ((j : ℝ) - 2) ≤ 1 + Real.log (m : ℝ) := by
      by_cases hm3 : 3 ≤ m
      · have h3 := harmonic_Icc_three_le m hm3
        have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by
          have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
          linarith
        have hlog_le : Real.log ((m : ℝ) - 2) ≤ Real.log (m : ℝ) :=
          Real.log_le_log hm2_pos (by linarith)
        linarith
      · have hm_eq : m = 2 := by omega
        subst hm_eq
        have hIcc : Finset.Icc 3 2 = ∅ := by decide
        rw [hIcc, Finset.sum_empty]
        have hlog2 : 0 ≤ Real.log ((2 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
        linarith
    have hexp_bound : ∑ j ∈ Finset.Icc 2 m, k / ((j : ℝ) - 1 - k) ≤
        (k / (1 - k) + k) + Real.log (m : ℝ) * k := by
      have hmul : k * ∑ j ∈ Finset.Icc 3 m, (1 : ℝ) / ((j : ℝ) - 2) ≤
          k * (1 + Real.log (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hharm hk0.le
      linarith
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    calc smallWeight k m
        ≤ Real.exp (∑ j ∈ Finset.Icc 2 m, k / ((j : ℝ) - 1 - k)) := hprod
      _ ≤ Real.exp ((k / (1 - k) + k) + Real.log (m : ℝ) * k) := Real.exp_le_exp.mpr hexp_bound
      _ = Real.exp (k / (1 - k) + k) * Real.exp (Real.log (m : ℝ) * k) := Real.exp_add _ _
      _ = Real.exp (k / (1 - k) + k) * (m : ℝ) ^ k := by rw [← Real.rpow_def_of_pos hm0 k]

private lemma card_le_const_mul_rpow_ge_one {c k l : ℝ} (hc : 0 < c) (hlk : l < k) (hk1 : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type*} [DecidableEq α] {X : Finset α}, X.Nonempty →
        ∀ (S : SplitSystem X),
          (∀ (Y : Finset α) (hY : Y ⊆ X) (r : α), r ∈ Y →
            ((splitDigraph r (S.restrict hY)).arcCount : ℝ) ≤
              k * (#(splitVertexSet r (S.restrict hY)) : ℝ) + c * (#Y : ℝ) ^ l) →
          (#S : ℝ) ≤ C * (#X : ℝ) ^ k := by
  let m₀ : ℕ := ⌊k⌋₊ + 1
  have hm₀_gt : k < (m₀ : ℝ) := by
    push_cast [m₀]
    exact Nat.lt_floor_add_one k
  have hm₀_ge2 : 2 ≤ m₀ := by
    have : 1 ≤ ⌊k⌋₊ := Nat.floor_pos.mpr hk1
    omega
  have hm₀_sub : 0 < (m₀ : ℝ) - k := by linarith
  let δ : ℝ := ((m₀ : ℝ) - k) / ((m₀ : ℝ) + 1)
  have hδ : 0 < δ := div_pos hm₀_sub (by positivity)
  have hsum : Summable (fun m : ℕ ↦ (m : ℝ) ^ (l - k - 1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  let S_ser : ℝ := ∑' m : ℕ, (m : ℝ) ^ (l - k - 1)
  have hS_nn : 0 ≤ S_ser := tsum_nonneg fun m ↦ Real.rpow_nonneg (Nat.cast_nonneg m) _
  let C : ℝ := max ((2 : ℝ) ^ m₀)
    ((2 : ℝ) ^ m₀ / ((m₀ : ℝ) - k) ^ k + (c / δ ^ (1 + k)) * S_ser)
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC, fun {α} _ {X} hX S hbound ↦ ?_⟩
  let n : ℕ := #X
  have hn1 : 1 ≤ n := Finset.card_pos.mpr hX
  by_cases hn_le : n ≤ m₀
  · have hS_le : #S ≤ 2 ^ m₀ := by
      have h1 : #S ≤ Fintype.card (Split X) := Finset.card_le_univ S
      rw [Split.card_split, ite_eq_left_iff.mpr (fun h ↦ absurd hX h)] at h1
      exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hS_real : (#S : ℝ) ≤ (2 : ℝ) ^ m₀ := by exact_mod_cast hS_le
    have hnk : (1 : ℝ) ≤ (n : ℝ) ^ k :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by linarith)
    calc (#S : ℝ) ≤ (2 : ℝ) ^ m₀ := hS_real
      _ ≤ C := le_max_left _ _
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (n : ℝ) ^ k := mul_le_mul_of_nonneg_left hnk hC.le
  · have hm₀_le_n : m₀ ≤ n := by omega
    let φ : ℕ → ℝ := fun m ↦ (maxRestrictedCard S m : ℝ) / ((m : ℝ) - k) ^ k
    have hstep : ∀ (m : ℕ), m₀ + 1 ≤ m → m ≤ n →
        φ m ≤ φ (m - 1) + (c / δ ^ (1 + k)) * (m : ℝ) ^ (l - k - 1) := by
      intro m hm_lo hm_hi
      have hm1 : 1 < m := by omega
      have hrec := recurrence_step_maxRestrictedCard S hm_hi hm1
        (fun Y hY _ r hr ↦ hbound Y hY r hr)
      have hmk1 : k + 1 < (m : ℝ) := by
        have : (m₀ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_lo
        linarith
      have hden1 : 0 < (m : ℝ) - 1 - k := by linarith
      have hden2 : 0 < (m : ℝ) - k := by linarith
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hconc := rpow_div_le_rpow_pow hk1 hmk1
      have ha_nn : 0 ≤ (maxRestrictedCard S (m - 1) : ℝ) := Nat.cast_nonneg _
      have h1 : (maxRestrictedCard S m : ℝ) ≤
          ((m : ℝ) - 1) / ((m : ℝ) - 1 - k) * (maxRestrictedCard S (m - 1) : ℝ) +
            c * (m : ℝ) ^ l / ((m : ℝ) - 1 - k) := by
        have hdiv := div_le_div_of_nonneg_right hrec hden1.le
        rw [mul_div_cancel_left₀ _ hden1.ne'] at hdiv
        linarith [show (((m : ℝ) - 1) * (maxRestrictedCard S (m - 1) : ℝ) + c * (m : ℝ) ^ l) /
          ((m : ℝ) - 1 - k) = ((m : ℝ) - 1) / ((m : ℝ) - 1 - k) *
            (maxRestrictedCard S (m - 1) : ℝ) + c * (m : ℝ) ^ l / ((m : ℝ) - 1 - k) by ring]
      have h2 : (maxRestrictedCard S m : ℝ) ≤
          (((m : ℝ) - k) / ((m : ℝ) - 1 - k)) ^ k * (maxRestrictedCard S (m - 1) : ℝ) +
            c * (m : ℝ) ^ l / ((m : ℝ) - 1 - k) := by
        have := mul_le_mul_of_nonneg_right hconc ha_nn
        linarith
      have hmk_pow : 0 < ((m : ℝ) - k) ^ k := Real.rpow_pos_of_pos hden2 k
      have heq_rhs : (((m : ℝ) - k) / ((m : ℝ) - 1 - k)) ^ k *
          (maxRestrictedCard S (m - 1) : ℝ) / ((m : ℝ) - k) ^ k =
          (maxRestrictedCard S (m - 1) : ℝ) / ((m : ℝ) - 1 - k) ^ k := by
        rw [Real.div_rpow hden2.le hden1.le]
        field_simp [hmk_pow.ne']
      have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have h3 : φ m ≤ φ (m - 1) +
          c * (m : ℝ) ^ l / (((m : ℝ) - 1 - k) * ((m : ℝ) - k) ^ k) := by
        dsimp only [φ]
        have hdiv := div_le_div_of_nonneg_right h2 hmk_pow.le
        rw [add_div, heq_rhs, div_div] at hdiv
        rw [hm_sub]
        exact hdiv
      have hδ_lb : δ * (m : ℝ) ≤ (m : ℝ) - 1 - k := by
        have hm_ge : (m₀ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_lo
        have h1δ : 1 - δ = (1 + k) / ((m₀ : ℝ) + 1) := by
          dsimp only [δ]; field_simp; ring
        have hk_nn : 0 ≤ 1 + k := by linarith
        have hmul_le : ((m₀ : ℝ) + 1) * (1 - δ) ≤ (m : ℝ) * (1 - δ) := by
          rw [h1δ]
          exact mul_le_mul_of_nonneg_right hm_ge (div_nonneg hk_nn (by positivity))
        have heq_left : ((m₀ : ℝ) + 1) * (1 - δ) = 1 + k := by
          rw [h1δ]; field_simp
        linarith
      have hδ_lb2 : δ * (m : ℝ) ≤ (m : ℝ) - k := by linarith
      have hpow_lb : (δ * (m : ℝ)) ^ k ≤ ((m : ℝ) - k) ^ k :=
        Real.rpow_le_rpow (mul_nonneg hδ.le hm_pos.le) hδ_lb2 (by linarith)
      have hden_lb : δ ^ (1 + k) * (m : ℝ) ^ (1 + k) ≤
          ((m : ℝ) - 1 - k) * ((m : ℝ) - k) ^ k := by
        rw [Real.rpow_add hδ, Real.rpow_add hm_pos, Real.rpow_one, Real.rpow_one]
        rw [Real.mul_rpow hδ.le hm_pos.le] at hpow_lb
        calc δ * δ ^ k * ((m : ℝ) * (m : ℝ) ^ k)
            = (δ * (m : ℝ)) * (δ ^ k * (m : ℝ) ^ k) := by ring
          _ ≤ ((m : ℝ) - 1 - k) * ((m : ℝ) - k) ^ k :=
            mul_le_mul hδ_lb hpow_lb (by positivity) hden1.le
      have herr : c * (m : ℝ) ^ l / (((m : ℝ) - 1 - k) * ((m : ℝ) - k) ^ k) ≤
          (c / δ ^ (1 + k)) * (m : ℝ) ^ (l - k - 1) := by
        have hpow_eq : (m : ℝ) ^ l / (m : ℝ) ^ (1 + k) = (m : ℝ) ^ (l - k - 1) := by
          rw [← Real.rpow_sub hm_pos]; ring_nf
        have h1 : c * (m : ℝ) ^ l / (((m : ℝ) - 1 - k) * ((m : ℝ) - k) ^ k) ≤
            c * (m : ℝ) ^ l / (δ ^ (1 + k) * (m : ℝ) ^ (1 + k)) :=
          div_le_div_of_nonneg_left (mul_nonneg hc.le (Real.rpow_nonneg hm_pos.le l))
            (by positivity) hden_lb
        have h2' : c * (m : ℝ) ^ l / (δ ^ (1 + k) * (m : ℝ) ^ (1 + k)) =
            (c / δ ^ (1 + k)) * ((m : ℝ) ^ l / (m : ℝ) ^ (1 + k)) := by ring
        rw [h2', hpow_eq] at h1
        exact h1
      linarith
    have htele : ∀ j : ℕ, m₀ ≤ j → j ≤ n →
        φ j ≤ φ m₀ + (c / δ ^ (1 + k)) * ∑ m ∈ Finset.Icc (m₀ + 1) j, (m : ℝ) ^ (l - k - 1) := by
      intro j hj_lo hj_hi
      induction j, hj_lo using Nat.le_induction with
      | base =>
        have hIcc : Finset.Icc (m₀ + 1) m₀ = ∅ := by simp
        rw [hIcc, Finset.sum_empty, mul_zero, add_zero]
      | succ j hj_lo ih =>
        have hj_hi' : j ≤ n := by omega
        have hIcc : Finset.Icc (m₀ + 1) (j + 1) = insert (j + 1) (Finset.Icc (m₀ + 1) j) := by
          ext m; simp only [mem_Icc, mem_insert]; omega
        have hnot : j + 1 ∉ Finset.Icc (m₀ + 1) j := by simp
        rw [hIcc, Finset.sum_insert hnot, mul_add]
        have hs := hstep (j + 1) (by omega) hj_hi
        rw [Nat.add_sub_cancel] at hs
        have ih' := ih hj_hi'
        linarith
    have hφn := htele n hm₀_le_n le_rfl
    have hφm₀ : φ m₀ ≤ (2 : ℝ) ^ m₀ / ((m₀ : ℝ) - k) ^ k := by
      dsimp only [φ]
      have hcard_le : maxRestrictedCard S m₀ ≤ 2 ^ m₀ :=
        (maxRestrictedCard_le_two_pow_pred S (by omega)).trans
          (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le m₀ 1))
      have hcardR : (maxRestrictedCard S m₀ : ℝ) ≤ (2 : ℝ) ^ m₀ := by exact_mod_cast hcard_le
      exact div_le_div_of_nonneg_right hcardR (Real.rpow_pos_of_pos hm₀_sub k).le
    have hser_le : ∑ m ∈ Finset.Icc (m₀ + 1) n, (m : ℝ) ^ (l - k - 1) ≤ S_ser :=
      hsum.sum_le_tsum (Finset.Icc (m₀ + 1) n) fun m _ ↦
        Real.rpow_nonneg (Nat.cast_nonneg m) _
    have hφn_le_C : φ n ≤ C := by
      have hmul : (c / δ ^ (1 + k)) * ∑ m ∈ Finset.Icc (m₀ + 1) n, (m : ℝ) ^ (l - k - 1) ≤
          (c / δ ^ (1 + k)) * S_ser :=
        mul_le_mul_of_nonneg_left hser_le (div_nonneg hc.le (by positivity))
      exact le_trans (by linarith) (le_max_right _ _)
    have hnk_sub : 0 < (n : ℝ) - k := by
      have : (m₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm₀_le_n
      linarith
    have hnk_pow_pos : 0 < ((n : ℝ) - k) ^ k := Real.rpow_pos_of_pos hnk_sub k
    have hnk_pow_le : ((n : ℝ) - k) ^ k ≤ (n : ℝ) ^ k :=
      Real.rpow_le_rpow hnk_sub.le (by linarith) (by linarith)
    have hS_eq : (#S : ℝ) = φ n * ((n : ℝ) - k) ^ k := by
      dsimp only [φ, n]
      rw [maxRestrictedCard_card, div_mul_cancel₀ _ hnk_pow_pos.ne']
    calc (#S : ℝ) = φ n * ((n : ℝ) - k) ^ k := hS_eq
      _ ≤ C * ((n : ℝ) - k) ^ k := mul_le_mul_of_nonneg_right hφn_le_C hnk_pow_pos.le
      _ ≤ C * (n : ℝ) ^ k := mul_le_mul_of_nonneg_left hnk_pow_le hC.le

private lemma card_le_const_mul_rpow_lt_one {c k l : ℝ} (hc : 0 < c) (hl : 0 < l) (hlk : l < k)
    (hk1 : k < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type*} [DecidableEq α] {X : Finset α}, X.Nonempty →
        ∀ (S : SplitSystem X),
          (∀ (Y : Finset α) (hY : Y ⊆ X) (r : α), r ∈ Y →
            ((splitDigraph r (S.restrict hY)).arcCount : ℝ) ≤
              k * (#(splitVertexSet r (S.restrict hY)) : ℝ) + c * (#Y : ℝ) ^ l) →
          (#S : ℝ) ≤ C * (#X : ℝ) ^ k := by
  have hk0 : 0 < k := hl.trans hlk
  have hsum : Summable (fun m : ℕ ↦ (m : ℝ) ^ (l - k - 1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  let S_ser : ℝ := ∑' m : ℕ, (m : ℝ) ^ (l - k - 1)
  have hS_nn : 0 ≤ S_ser := tsum_nonneg fun m ↦ Real.rpow_nonneg (Nat.cast_nonneg m) _
  let K : ℝ := (1 + (c * (2 : ℝ) ^ l / (1 - k)) * S_ser)
  have hK : 0 < K := by
    have : 0 ≤ (c * (2 : ℝ) ^ l / (1 - k)) * S_ser :=
      mul_nonneg (div_nonneg (mul_nonneg hc.le (by positivity)) (by linarith)) hS_nn
    linarith
  let C : ℝ := K * Real.exp (k / (1 - k) + k)
  have hC : 0 < C := mul_pos hK (Real.exp_pos _)
  refine ⟨C, hC, fun {α} _ {X} hX S hbound ↦ ?_⟩
  let n : ℕ := #X
  have hn1 : 1 ≤ n := Finset.card_pos.mpr hX
  let ψ : ℕ → ℝ := fun m ↦ (maxRestrictedCard S m : ℝ) / smallWeight k m
  have hstep : ∀ (m : ℕ), 2 ≤ m → m ≤ n →
      ψ m ≤ ψ (m - 1) + (c * (2 : ℝ) ^ l / (1 - k)) * ((m - 1 : ℕ) : ℝ) ^ (l - k - 1) := by
    intro m hm2 hm_hi
    have hrec := recurrence_step_maxRestrictedCard S hm_hi (by omega)
      (fun Y hY _ r hr ↦ hbound Y hY r hr)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hm1_ge1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hden1 : 0 < (m : ℝ) - 1 - k := by linarith
    have hw_pos : 0 < smallWeight k m := smallWeight_pos hk1 m
    have hw_pred_pos : 0 < smallWeight k (m - 1) := smallWeight_pos hk1 (m - 1)
    have hw_succ : smallWeight k m =
        (((m : ℝ) - 1) / ((m : ℝ) - 1 - k)) * smallWeight k (m - 1) := by
      have hm_eq : (m - 1) + 1 = m := by omega
      have hs := smallWeight_succ (k := k) (by omega : 1 ≤ m - 1)
      rw [hm_eq, hm_sub] at hs
      exact hs
    have hdenom_eq :
        ((m : ℝ) - 1 - k) * smallWeight k m = ((m : ℝ) - 1) * smallWeight k (m - 1) := by
      rw [hw_succ]
      field_simp [hden1.ne']
    have hdiv_step : ψ m ≤
        ψ (m - 1) + c * (m : ℝ) ^ l / (((m : ℝ) - 1 - k) * smallWeight k m) := by
      dsimp only [ψ]
      have hprod_pos : 0 < ((m : ℝ) - 1 - k) * smallWeight k m := mul_pos hden1 hw_pos
      have hdiv := div_le_div_of_nonneg_right hrec hprod_pos.le
      have heq_lhs : ((m : ℝ) - 1 - k) * (maxRestrictedCard S m : ℝ) /
          (((m : ℝ) - 1 - k) * smallWeight k m) =
          (maxRestrictedCard S m : ℝ) / smallWeight k m := by
        field_simp [hden1.ne', hw_pos.ne']
      have heq_rhs : ((m : ℝ) - 1) * (maxRestrictedCard S (m - 1) : ℝ) /
          (((m : ℝ) - 1 - k) * smallWeight k m) =
          (maxRestrictedCard S (m - 1) : ℝ) / smallWeight k (m - 1) := by
        rw [hdenom_eq]
        field_simp [show (m : ℝ) - 1 ≠ 0 by linarith, hw_pred_pos.ne']
      rw [heq_lhs, add_div, heq_rhs] at hdiv
      exact hdiv
    have h1k_lb : (1 - k) * ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) - 1 - k := by
      rw [hm_sub]
      nlinarith
    have hw_lb : ((m - 1 : ℕ) : ℝ) ^ k ≤ smallWeight k m := by
      calc ((m - 1 : ℕ) : ℝ) ^ k
          ≤ (m : ℝ) ^ k := Real.rpow_le_rpow hm1_pos.le (by rw [hm_sub]; linarith) hk0.le
        _ ≤ smallWeight k m := rpow_le_smallWeight hk0 hk1 (by omega)
    have hden_lb : (1 - k) * ((m - 1 : ℕ) : ℝ) ^ (1 + k) ≤
        ((m : ℝ) - 1 - k) * smallWeight k m := by
      rw [Real.rpow_add hm1_pos, Real.rpow_one]
      calc (1 - k) * (((m - 1 : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ) ^ k)
          = ((1 - k) * ((m - 1 : ℕ) : ℝ)) * ((m - 1 : ℕ) : ℝ) ^ k := by ring
        _ ≤ ((m : ℝ) - 1 - k) * smallWeight k m :=
          mul_le_mul h1k_lb hw_lb (Real.rpow_nonneg hm1_pos.le k) hden1.le
    have hnum_ub : (m : ℝ) ^ l ≤ (2 : ℝ) ^ l * ((m - 1 : ℕ) : ℝ) ^ l := by
      rw [← Real.mul_rpow (by norm_num) hm1_pos.le]
      refine Real.rpow_le_rpow hm_pos.le ?_ hl.le
      rw [hm_sub]
      linarith
    have herr : c * (m : ℝ) ^ l / (((m : ℝ) - 1 - k) * smallWeight k m) ≤
        (c * (2 : ℝ) ^ l / (1 - k)) * ((m - 1 : ℕ) : ℝ) ^ (l - k - 1) := by
      have hpow_eq : ((m - 1 : ℕ) : ℝ) ^ l / ((m - 1 : ℕ) : ℝ) ^ (1 + k) =
          ((m - 1 : ℕ) : ℝ) ^ (l - k - 1) := by
        rw [← Real.rpow_sub hm1_pos]; ring_nf
      calc c * (m : ℝ) ^ l / (((m : ℝ) - 1 - k) * smallWeight k m)
          ≤ c * ((2 : ℝ) ^ l * ((m - 1 : ℕ) : ℝ) ^ l) /
              (((m : ℝ) - 1 - k) * smallWeight k m) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_ub hc.le)
              (mul_pos hden1 hw_pos).le
        _ ≤ c * ((2 : ℝ) ^ l * ((m - 1 : ℕ) : ℝ) ^ l) /
              ((1 - k) * ((m - 1 : ℕ) : ℝ) ^ (1 + k)) :=
            div_le_div_of_nonneg_left (by positivity)
              (mul_pos (by linarith) (Real.rpow_pos_of_pos hm1_pos _)) hden_lb
        _ = (c * (2 : ℝ) ^ l / (1 - k)) *
              (((m - 1 : ℕ) : ℝ) ^ l / ((m - 1 : ℕ) : ℝ) ^ (1 + k)) := by
            rw [← mul_assoc, mul_div_mul_comm]
        _ = (c * (2 : ℝ) ^ l / (1 - k)) * ((m - 1 : ℕ) : ℝ) ^ (l - k - 1) := by rw [hpow_eq]
    linarith
  have htele : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      ψ j ≤ ψ 1 + (c * (2 : ℝ) ^ l / (1 - k)) *
        ∑ r ∈ Finset.Icc 1 (j - 1), (r : ℝ) ^ (l - k - 1) := by
    intro j hj_lo hj_hi
    induction j, hj_lo using Nat.le_induction with
    | base =>
      have hIcc : Finset.Icc 1 (1 - 1) = ∅ := by decide
      rw [hIcc, Finset.sum_empty, mul_zero, add_zero]
    | succ j hj_lo ih =>
      have hj_hi' : j ≤ n := by omega
      have hIcc : Finset.Icc 1 ((j + 1) - 1) = insert j (Finset.Icc 1 (j - 1)) := by
        ext r; simp only [mem_Icc, mem_insert]; omega
      have hnot : j ∉ Finset.Icc 1 (j - 1) := by simp; omega
      rw [hIcc, Finset.sum_insert hnot, mul_add]
      have hs := hstep (j + 1) (by omega) hj_hi
      have hsub_eq : (j + 1) - 1 = j := by omega
      rw [hsub_eq] at hs
      have ih' := ih hj_hi'
      linarith
  have hψn := htele n hn1 le_rfl
  have hψ1 : ψ 1 ≤ 1 := by
    dsimp only [ψ]
    rw [smallWeight_one, div_one]
    have hcard1 : maxRestrictedCard S 1 ≤ 1 := by
      simpa using maxRestrictedCard_le_two_pow_pred S le_rfl
    exact_mod_cast hcard1
  have hser_le : ∑ r ∈ Finset.Icc 1 (n - 1), (r : ℝ) ^ (l - k - 1) ≤ S_ser :=
    hsum.sum_le_tsum (Finset.Icc 1 (n - 1)) fun r _ ↦ Real.rpow_nonneg (Nat.cast_nonneg r) _
  have hψn_le_K : ψ n ≤ K := by
    have hmul : (c * (2 : ℝ) ^ l / (1 - k)) * ∑ r ∈ Finset.Icc 1 (n - 1), (r : ℝ) ^ (l - k - 1) ≤
        (c * (2 : ℝ) ^ l / (1 - k)) * S_ser :=
      mul_le_mul_of_nonneg_left hser_le
        (div_nonneg (mul_nonneg hc.le (by positivity)) (by linarith))
    dsimp only [K]
    linarith
  have hwn_pos : 0 < smallWeight k n := smallWeight_pos hk1 n
  have hwn_ub : smallWeight k n ≤ Real.exp (k / (1 - k) + k) * (n : ℝ) ^ k :=
    smallWeight_le_exp_mul_rpow hk0 hk1 hn1
  have hS_eq : (#S : ℝ) = ψ n * smallWeight k n := by
    dsimp only [ψ, n]
    rw [maxRestrictedCard_card, div_mul_cancel₀ _ hwn_pos.ne']
  calc (#S : ℝ) = ψ n * smallWeight k n := hS_eq
    _ ≤ K * smallWeight k n := mul_le_mul_of_nonneg_right hψn_le_K hwn_pos.le
    _ ≤ K * (Real.exp (k / (1 - k) + k) * (n : ℝ) ^ k) := mul_le_mul_of_nonneg_left hwn_ub hK.le
    _ = C * (n : ℝ) ^ k := by dsimp only [C]; ring

/-- Uniform explicit upper bound `#S ≤ C * (#X) ^ k` whenever every restriction `S|_Y` and root
`r ∈ Y` satisfies the arc-count bound `arcCount ≤ k * #V + c * (#Y) ^ l` with `0 < l < k` and
`0 < c`. -/
theorem card_le_const_mul_rpow_of_arcCount_bound {c k l : ℝ} (hc : 0 < c) (hl : 0 < l)
    (hlk : l < k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type*} [DecidableEq α] {X : Finset α}, X.Nonempty →
        ∀ (S : SplitSystem X),
          (∀ (Y : Finset α) (hY : Y ⊆ X) (r : α), r ∈ Y →
            ((splitDigraph r (S.restrict hY)).arcCount : ℝ) ≤
              k * (#(splitVertexSet r (S.restrict hY)) : ℝ) + c * (#Y : ℝ) ^ l) →
          (#S : ℝ) ≤ C * (#X : ℝ) ^ k := by
  by_cases hk1 : 1 ≤ k
  · exact card_le_const_mul_rpow_ge_one hc hlk hk1
  · exact card_le_const_mul_rpow_lt_one hc hl hlk (lt_of_not_ge hk1)

/-- Asymptotic growth bound `#(S n) = O(n ^ k)` for any family of split systems `S n` on
`n`-element sets whose restrictions satisfy the arc-count bound `arcCount ≤ k * #V + c * (#Y) ^ l`
with `0 < l < k` and `0 < c`. -/
theorem isBigO_card_splitSystem {c k l : ℝ} (hc : 0 < c) (hl : 0 < l) (hlk : l < k)
    {α : Type*} [DecidableEq α] (X : ℕ → Finset α) (hcard : ∀ n, #(X n) = n)
    (S : (n : ℕ) → SplitSystem (X n))
    (hbound : ∀ (n : ℕ) (Y : Finset α) (hY : Y ⊆ X n) (r : α), r ∈ Y →
      ((splitDigraph r ((S n).restrict hY)).arcCount : ℝ) ≤
        k * (#(splitVertexSet r ((S n).restrict hY)) : ℝ) + c * (#Y : ℝ) ^ l) :
    (fun n : ℕ ↦ (#(S n) : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ k) := by
  obtain ⟨C, _, hC⟩ := card_le_const_mul_rpow_of_arcCount_bound hc hl hlk
  refine Asymptotics.IsBigO.of_bound C ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  have hXne : (X n).Nonempty := Finset.card_pos.mp (by rw [hcard n]; exact hn)
  have hle := hC hXne (S n) (hbound n)
  rw [hcard n] at hle
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) k)]
  exact hle

end RecurrenceTheorem

end

end Papers.arxiv_2608_23275
