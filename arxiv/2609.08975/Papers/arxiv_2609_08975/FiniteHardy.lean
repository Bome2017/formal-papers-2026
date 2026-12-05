module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinghuai Wang, "On the Two-Weight Problem
   for One-Sided Maximal Operators in Higher Dimensions", arXiv:2609.08975,
   https://arxiv.org/abs/2609.08975. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_08975/README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Two-Parameter Hardy Weights and Summation Estimates

Formalization of the finite grid $\Lambda_N = \{1, \ldots, N\}^2$, discrete weights $\mu_{ij}$ and
$\nu_{ij}$, cumulative sums $A_{ij}$ and $S_{ij}$, the explicit cancellation example at $N = 6$,
and the two-sided $N \log N$ growth bounds.

## Main declarations

* **Conjugate exponent, finite grid, and weights**: `Papers.arxiv_2609_08975.hardyConj`,
  `Papers.arxiv_2609_08975.hardyGrid`, `Papers.arxiv_2609_08975.hardyCoeff`,
  `Papers.arxiv_2609_08975.hardyMu`, `Papers.arxiv_2609_08975.hardyA`,
  `Papers.arxiv_2609_08975.hardyNu`, `Papers.arxiv_2609_08975.hardyS`,
  `Papers.arxiv_2609_08975.hardyA_eq`, `Papers.arxiv_2609_08975.sum_hardyMu_eq`,
  `Papers.arxiv_2609_08975.hardyNu_nonneg`, `Papers.arxiv_2609_08975.hardyNu_pos`.
* **Two-parameter identities and growth estimates**: `Papers.arxiv_2609_08975.example_N6`,
  `Papers.arxiv_2609_08975.hardyS_eq`, `Papers.arxiv_2609_08975.hardyA_mul_hardyS_rpow`,
  `Papers.arxiv_2609_08975.sum_hardyA_rpow_mul_hardyNu_bounds`,
  `Papers.arxiv_2609_08975.sum_hardyGrid_hardyA_rpow_mul_hardyNu_bounds`.

## Source correspondence

Corresponds to the first half of Section 2.2 ("Finite two-parameter Hardy operator") of Dinghuai
Wang, *On the Two-Weight Problem for One-Sided Maximal Operators in Higher Dimensions*
(`arXiv:2609.08975`, `One-side-FF.tex`, lines 363–588):

* : `Papers.arxiv_2609_08975.example_N6`.
*  and `\eqref{eq:NlogN}`: `Papers.arxiv_2609_08975.hardyS_eq`,
  `Papers.arxiv_2609_08975.hardyA_mul_hardyS_rpow`,
  `Papers.arxiv_2609_08975.sum_hardyA_rpow_mul_hardyNu_bounds`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped BigOperators

namespace Papers.arxiv_2609_08975

/-! ### 1. Conjugate Exponent, Finite Grid, and Discrete Weights -/

section GridAndWeights

/-- Conjugate exponent `p' = p / (p - 1)` associated with `p : ℝ`. -/
noncomputable def hardyConj (p : ℝ) : ℝ := p / (p - 1)

/-- Definitional unfolding of `hardyConj`. -/
theorem hardyConj_def (p : ℝ) : hardyConj p = p / (p - 1) := by rfl

/-- When `1 < p`, the conjugate exponent satisfies `1 < hardyConj p`. -/
theorem one_lt_hardyConj {p : ℝ} (hp : 1 < p) : 1 < hardyConj p := by
  rw [hardyConj_def, one_lt_div (sub_pos.2 hp)]
  linarith

/-- When `1 < p`, the conjugate exponent satisfies `0 < hardyConj p`. -/
theorem hardyConj_pos {p : ℝ} (hp : 1 < p) : 0 < hardyConj p :=
  zero_lt_one.trans (one_lt_hardyConj hp)

/-- Conjugate exponent identity `(1 - p') * (p - 1) = -1` for `1 < p`. -/
theorem one_sub_hardyConj_mul_sub_one {p : ℝ} (hp : 1 < p) :
    (1 - hardyConj p) * (p - 1) = -1 := by
  have hp1 : p - 1 ≠ 0 := (sub_pos.2 hp).ne'
  rw [hardyConj_def]
  field_simp
  ring

/-- Conjugate exponent identity `(p' - 1) * p = p'` for `1 < p`. -/
theorem hardyConj_sub_one_mul {p : ℝ} (hp : 1 < p) : (hardyConj p - 1) * p = hardyConj p := by
  have hp1 : p - 1 ≠ 0 := (sub_pos.2 hp).ne'
  rw [hardyConj_def]
  field_simp
  ring

/-- Reciprocal conjugate identity `1 / p + 1 / p' = 1` for `1 < p`. -/
theorem one_div_add_one_div_hardyConj {p : ℝ} (hp : 1 < p) : 1 / p + 1 / hardyConj p = 1 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp1 : p - 1 ≠ 0 := (sub_pos.2 hp).ne'
  rw [hardyConj_def]
  field_simp
  ring

/-- Identity `(p - 1) / p = 1 / p'` for `1 < p`. -/
theorem sub_one_div_eq_inv_hardyConj {p : ℝ} (hp : 1 < p) : (p - 1) / p = 1 / hardyConj p := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  rw [hardyConj_def]
  field_simp

/-- The finite two-dimensional index grid `{1, ..., N}^2`. -/
def hardyGrid (N : ℕ) : Finset (ℕ × ℕ) := Finset.Icc 1 N ×ˢ Finset.Icc 1 N

/-- Definitional unfolding of `hardyGrid`. -/
theorem hardyGrid_def (N : ℕ) : hardyGrid N = Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by rfl

@[simp, grind =]
theorem mem_hardyGrid {N : ℕ} {x : ℕ × ℕ} :
    x ∈ hardyGrid N ↔ 1 ≤ x.1 ∧ x.1 ≤ N ∧ 1 ≤ x.2 ∧ x.2 ≤ N := by
  simp [hardyGrid, and_assoc]

/-- The diagonal sequence `b_m = m ^ (1 - p')` for `m : ℕ` and `p : ℝ`. -/
noncomputable def hardyCoeff (p : ℝ) (m : ℕ) : ℝ := (m : ℝ) ^ (1 - hardyConj p)

/-- Definitional unfolding of `hardyCoeff`. -/
theorem hardyCoeff_def (p : ℝ) (m : ℕ) : hardyCoeff p m = (m : ℝ) ^ (1 - hardyConj p) := by rfl

/-- Positivity of `hardyCoeff p m` for `1 ≤ m`. -/
theorem hardyCoeff_pos (p : ℝ) {m : ℕ} (hm : 1 ≤ m) : 0 < hardyCoeff p m := by
  rw [hardyCoeff_def]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.2 hm) _

/-- Nonnegativity of `hardyCoeff p m` for all `m : ℕ`. -/
theorem hardyCoeff_nonneg (p : ℝ) (m : ℕ) : 0 ≤ hardyCoeff p m := by
  rw [hardyCoeff_def]
  exact Real.rpow_nonneg (Nat.cast_nonneg m) _

/-- Discrete anti-diagonal measure `μ_{ij}` supported on `{i + j = N + 1}` inside `hardyGrid N`. -/
def hardyMu (N i j : ℕ) : ℝ := if 1 ≤ i ∧ i ≤ N ∧ 1 ≤ j ∧ j ≤ N ∧ i + j = N + 1 then 1 else 0

/-- Definitional unfolding of `hardyMu`. -/
theorem hardyMu_def (N i j : ℕ) :
    hardyMu N i j = if 1 ≤ i ∧ i ≤ N ∧ 1 ≤ j ∧ j ≤ N ∧ i + j = N + 1 then 1 else 0 := by rfl

/-- Characterization of positive entries of `hardyMu N i j`. -/
@[simp]
theorem hardyMu_pos_iff {N i j : ℕ} :
    0 < hardyMu N i j ↔ 1 ≤ i ∧ i ≤ N ∧ 1 ≤ j ∧ j ≤ N ∧ i + j = N + 1 := by
  rw [hardyMu_def]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Nonnegativity of `hardyMu N i j`. -/
theorem hardyMu_nonneg (N i j : ℕ) : 0 ≤ hardyMu N i j := by
  rw [hardyMu_def]
  split_ifs <;> norm_num

/-- Upper bound `hardyMu N i j ≤ 1`. -/
theorem hardyMu_le_one (N i j : ℕ) : hardyMu N i j ≤ 1 := by
  rw [hardyMu_def]
  split_ifs <;> norm_num

/-- Cumulative lower-left sum `A_{ij} = ∑_{r=1}^i ∑_{s=1}^j μ_{rs}`. -/
def hardyA (N i j : ℕ) : ℝ := ∑ r ∈ Finset.Icc 1 i, ∑ s ∈ Finset.Icc 1 j, hardyMu N r s

/-- Definitional unfolding of `hardyA`. -/
theorem hardyA_def (N i j : ℕ) :
    hardyA N i j = ∑ r ∈ Finset.Icc 1 i, ∑ s ∈ Finset.Icc 1 j, hardyMu N r s := by rfl

/-- Nonnegativity of `hardyA N i j`. -/
theorem hardyA_nonneg (N i j : ℕ) : 0 ≤ hardyA N i j := by
  rw [hardyA_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hardyMu_nonneg N _ _

private lemma hardyA_eq_of_le {N i j : ℕ} (hiN : i ≤ N) (hjN : j ≤ N) :
    hardyA N i j = ((i + j - N : ℕ) : ℝ) := by
  rw [hardyA_def]
  have hinner : ∀ r ∈ Finset.Icc 1 i,
      (∑ s ∈ Finset.Icc 1 j, hardyMu N r s) = if N + 1 - j ≤ r then (1 : ℝ) else 0 := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    by_cases hrj : N + 1 - j ≤ r
    · rw [ite_eq_left hrj, Finset.sum_eq_single (N + 1 - r)]
      · simp [hardyMu_def, show 1 ≤ r by omega, show r ≤ N by omega,
          show 1 ≤ N + 1 - r by omega, show N + 1 - r ≤ N by omega,
          show r + (N + 1 - r) = N + 1 by omega]
      · intro s _ hs_ne
        rw [hardyMu_def, ite_eq_right_iff]
        intro ⟨_, _, _, _, hrs⟩
        omega
      · intro h_not
        exact absurd (Finset.mem_Icc.2 ⟨by omega, by omega⟩) h_not
    · rw [ite_eq_right hrj]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [Finset.mem_Icc] at hs
      rw [hardyMu_def, ite_eq_right_iff]
      intro ⟨_, _, _, _, hrs⟩
      omega
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  by_cases hij : N + 1 ≤ i + j
  · have : (Finset.Icc 1 i).filter (fun r ↦ N + 1 - j ≤ r) = Finset.Icc (N + 1 - j) i := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [this, Nat.card_Icc]
    omega
  · have : (Finset.Icc 1 i).filter (fun r ↦ N + 1 - j ≤ r) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r hr
      rw [Finset.mem_Icc] at hr
      omega
    rw [this, Finset.card_empty]
    omega

/-- Explicit formula `A_{ij} = ((i + j - N : ℕ) : ℝ)` for `1 ≤ i ≤ N` and `1 ≤ j ≤ N`. -/
theorem hardyA_eq {N i j : ℕ} (_hi1 : 1 ≤ i) (hiN : i ≤ N) (_hj1 : 1 ≤ j) (hjN : j ≤ N) :
    hardyA N i j = ((i + j - N : ℕ) : ℝ) :=
  hardyA_eq_of_le hiN hjN

/-- Positivity characterization of `hardyA N i j` when `i ≤ N` and `j ≤ N`. -/
theorem hardyA_pos_iff {N i j : ℕ} (hiN : i ≤ N) (hjN : j ≤ N) :
    0 < hardyA N i j ↔ N + 1 ≤ i + j := by
  rw [hardyA_eq_of_le hiN hjN, Nat.cast_pos]
  omega

/-- Total mass identity `∑ x ∈ hardyGrid N, μ_{x.1, x.2} = N` for `1 ≤ N`. -/
theorem sum_hardyMu_eq {N : ℕ} (hN : 1 ≤ N) :
    ∑ x ∈ hardyGrid N, hardyMu N x.1 x.2 = (N : ℝ) := by
  rw [hardyGrid_def, Finset.sum_product, ← hardyA_def, hardyA_eq hN le_rfl hN le_rfl]
  congr 1
  omega

/-- Discrete weight `ν_{ij}` on `ℕ × ℕ` defined via first and second differences of `hardyCoeff`. -/
noncomputable def hardyNu (p : ℝ) (N i j : ℕ) : ℝ :=
  if 1 ≤ i ∧ i ≤ N ∧ 1 ≤ j ∧ j ≤ N ∧ N + 1 ≤ i + j then
    let m := i + j - N
    if i < N ∧ j < N then hardyCoeff p m - 2 * hardyCoeff p (m + 1) + hardyCoeff p (m + 2)
    else if i = N ∧ j < N then hardyCoeff p j - hardyCoeff p (j + 1)
    else if i < N ∧ j = N then hardyCoeff p i - hardyCoeff p (i + 1)
    else hardyCoeff p N
  else 0

/-- Definitional unfolding of `hardyNu`. -/
theorem hardyNu_def (p : ℝ) (N i j : ℕ) :
    hardyNu p N i j =
      if 1 ≤ i ∧ i ≤ N ∧ 1 ≤ j ∧ j ≤ N ∧ N + 1 ≤ i + j then
        let m := i + j - N
        if i < N ∧ j < N then hardyCoeff p m - 2 * hardyCoeff p (m + 1) + hardyCoeff p (m + 2)
        else if i = N ∧ j < N then hardyCoeff p j - hardyCoeff p (j + 1)
        else if i < N ∧ j = N then hardyCoeff p i - hardyCoeff p (i + 1)
        else hardyCoeff p N
      else 0 := by rfl

/-- `hardyNu p N i j` vanishes whenever `i + j ≤ N`. -/
theorem hardyNu_eq_zero_of_add_le (p : ℝ) {N i j : ℕ} (hij : i + j ≤ N) :
    hardyNu p N i j = 0 := by
  rw [hardyNu_def, ite_eq_right (fun ⟨_, _, _, _, h⟩ ↦ by omega)]

/-- `hardyNu p N x.1 x.2` vanishes outside `hardyGrid N`. -/
theorem hardyNu_eq_zero_of_notMem (p : ℝ) {N : ℕ} {x : ℕ × ℕ} (hx : x ∉ hardyGrid N) :
    hardyNu p N x.1 x.2 = 0 := by
  rw [mem_hardyGrid] at hx
  rw [hardyNu_def, ite_eq_right (fun ⟨h1, h2, h3, h4, _⟩ ↦ hx ⟨h1, h2, h3, h4⟩)]

private lemma rpow_unit_diff {a : ℝ} (ha : 0 < a) (r : ℝ) :
    ∃ ξ ∈ Set.Ioo a (a + 1), (a + 1) ^ r - a ^ r = r * ξ ^ (r - 1) := by
  have hd : ∀ t ∈ Set.Icc a (a + 1), HasDerivAt (fun x : ℝ ↦ x ^ r) (r * t ^ (r - 1)) t :=
    fun t ht ↦ @Real.hasDerivAt_rpow_const t r (Or.inl (lt_of_lt_of_le ha ht.1).ne')
  obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ r)
    (fun t ↦ r * t ^ (r - 1)) (lt_add_one a)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hd t (Set.Ioo_subset_Icc_self ht))
  exact ⟨ξ, hξ, by rw [add_sub_cancel_left, div_one] at hs; exact hs.symm⟩

private lemma hardyCoeff_first_diff_eq {p : ℝ} (_hp : 1 < p) {m : ℕ} (hm : 1 ≤ m) :
    ∃ ξ ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1),
      hardyCoeff p m - hardyCoeff p (m + 1) = (hardyConj p - 1) * ξ ^ (-hardyConj p) := by
  let q : ℝ := hardyConj p - 1
  obtain ⟨ξ, hξ, hsub⟩ := rpow_unit_diff (Nat.cast_pos.2 hm : (0 : ℝ) < m) (-q)
  refine ⟨ξ, hξ, ?_⟩
  rw [hardyCoeff_def, hardyCoeff_def, Nat.cast_add, Nat.cast_one,
    show 1 - hardyConj p = -q by dsimp [q]; ring, show -hardyConj p = -q - 1 by dsimp [q]; ring]
  linarith

private lemma hardyCoeff_second_diff_eq {p : ℝ} (_hp : 1 < p) {m : ℕ} (hm : 1 ≤ m) :
    ∃ η ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 2),
      hardyCoeff p m - 2 * hardyCoeff p (m + 1) + hardyCoeff p (m + 2) =
        (hardyConj p - 1) * hardyConj p * η ^ (-hardyConj p - 1) := by
  let q : ℝ := hardyConj p - 1
  let g : ℝ → ℝ := fun t ↦ t ^ (-q) - (t + 1) ^ (-q)
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hd : ∀ t ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1),
      HasDerivAt g (-q * t ^ (-q - 1) - -q * (t + 1) ^ (-q - 1)) t := fun t ht ↦
    (@Real.hasDerivAt_rpow_const t (-q) (Or.inl (lt_of_lt_of_le hm0 ht.1).ne')).sub
      ((((hasDerivAt_id t).add_const 1).rpow_const
        (Or.inl (by linarith [ht.1] : 0 < t + 1).ne')).congr_deriv (by dsimp; ring))
  obtain ⟨ξ, hξ, hsg⟩ := exists_hasDerivAt_eq_slope g
    (fun t ↦ -q * t ^ (-q - 1) - -q * (t + 1) ^ (-q - 1)) (lt_add_one _)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hd t (Set.Ioo_subset_Icc_self ht))
  obtain ⟨η, hη, hsh⟩ := rpow_unit_diff (hm0.trans hξ.1) (-q - 1)
  refine ⟨η, ⟨hξ.1.trans hη.1, hη.2.trans (by linarith [hξ.2])⟩, ?_⟩
  rw [add_sub_cancel_left, div_one] at hsg
  rw [show -q - 1 - 1 = -q - 2 by ring] at hsh
  rw [hardyCoeff_def, hardyCoeff_def, hardyCoeff_def,
    show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring,
    show ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 1 + 1 by push_cast; ring,
    show 1 - hardyConj p = -q by dsimp [q]; ring, show -hardyConj p - 1 = -q - 2 by dsimp [q]; ring,
    show (hardyConj p - 1) * hardyConj p = q * (q + 1) by dsimp [q]; ring]
  have hsub_g : (m : ℝ) ^ (-q) - ((m : ℝ) + 1) ^ (-q) -
      (((m : ℝ) + 1) ^ (-q) - ((m : ℝ) + 1 + 1) ^ (-q)) =
      -q * ((ξ + 1) ^ (-q - 1) - ξ ^ (-q - 1)) := by dsimp [g] at hsg; linarith
  calc (m : ℝ) ^ (-q) - 2 * ((m : ℝ) + 1) ^ (-q) + ((m : ℝ) + 1 + 1) ^ (-q)
      = (m : ℝ) ^ (-q) - ((m : ℝ) + 1) ^ (-q) -
          (((m : ℝ) + 1) ^ (-q) - ((m : ℝ) + 1 + 1) ^ (-q)) := by ring
    _ = -q * ((ξ + 1) ^ (-q - 1) - ξ ^ (-q - 1)) := hsub_g
    _ = q * (q + 1) * η ^ (-q - 2) := by rw [hsh]; ring

/-- Strict positivity of `hardyNu p N i j` on the upper-right triangle `N + 1 ≤ i + j` inside
`hardyGrid N` for `1 < p`. -/
theorem hardyNu_pos {p : ℝ} (hp : 1 < p) {N i j : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N)
    (hj1 : 1 ≤ j) (hjN : j ≤ N) (hij : N + 1 ≤ i + j) : 0 < hardyNu p N i j := by
  have hq : 0 < hardyConj p - 1 := sub_pos.2 (one_lt_hardyConj hp)
  have hp' : 0 < hardyConj p := hardyConj_pos hp
  rw [hardyNu_def, ite_eq_left ⟨hi1, hiN, hj1, hjN, hij⟩]
  split_ifs
  · obtain ⟨η, hη, heq⟩ := hardyCoeff_second_diff_eq hp (by omega : 1 ≤ i + j - N)
    have : 0 < η := lt_of_le_of_lt (Nat.cast_nonneg _) hη.1
    rw [heq]
    positivity
  · obtain ⟨ξ, hξ, heq⟩ := hardyCoeff_first_diff_eq hp hj1
    have : 0 < ξ := lt_of_le_of_lt (Nat.cast_nonneg _) hξ.1
    rw [heq]
    positivity
  · obtain ⟨ξ, hξ, heq⟩ := hardyCoeff_first_diff_eq hp hi1
    have : 0 < ξ := lt_of_le_of_lt (Nat.cast_nonneg _) hξ.1
    rw [heq]
    positivity
  · exact hardyCoeff_pos p (by omega)

/-- Global nonnegativity of `hardyNu p N i j` for `1 < p`. -/
theorem hardyNu_nonneg {p : ℝ} (hp : 1 < p) (N i j : ℕ) : 0 ≤ hardyNu p N i j := by
  by_cases h : 1 ≤ i ∧ i ≤ N ∧ 1 ≤ j ∧ j ≤ N ∧ N + 1 ≤ i + j
  · exact (hardyNu_pos hp h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).le
  · rw [hardyNu_def, ite_eq_right h]

/-- Positivity characterization of `hardyNu p N i j` for `1 < p`. -/
theorem hardyNu_pos_iff {p : ℝ} (hp : 1 < p) {N i j : ℕ} :
    0 < hardyNu p N i j ↔ 1 ≤ i ∧ i ≤ N ∧ 1 ≤ j ∧ j ≤ N ∧ N + 1 ≤ i + j := by
  refine ⟨fun hpos ↦ ?_, fun h ↦ hardyNu_pos hp h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
  by_contra hnot
  rw [hardyNu_def, ite_eq_right hnot] at hpos
  exact lt_irrefl 0 hpos

/-- Cumulative upper-right sum `S_{ij} = ∑_{k=i}^N ∑_{l=j}^N ν_{kl}`. -/
noncomputable def hardyS (p : ℝ) (N i j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc i N, ∑ l ∈ Finset.Icc j N, hardyNu p N k l

/-- Definitional unfolding of `hardyS`. -/
theorem hardyS_def (p : ℝ) (N i j : ℕ) :
    hardyS p N i j = ∑ k ∈ Finset.Icc i N, ∑ l ∈ Finset.Icc j N, hardyNu p N k l := by rfl

end GridAndWeights

/-! ### 2. Explicit Example at `N = 6` and Two-Parameter Hardy Estimates -/

section HardyIdentitiesAndGrowth

/-- Concrete verification on the `6 × 6` grid at `(4, 4)`: `A_{44} = 2`,
`S_{44} = 2 ^ (1 - p')`, and `A_{44} * S_{44} ^ (p - 1) = 1`. -/
theorem example_N6 {p : ℝ} (hp : 1 < p) :
    hardyA 6 4 4 = 2 ∧ hardyS p 6 4 4 = (2 : ℝ) ^ (1 - hardyConj p) ∧
      hardyA 6 4 4 * (hardyS p 6 4 4) ^ (p - 1) = 1 := by
  have hA : hardyA 6 4 4 = 2 := by
    rw [hardyA_eq (by omega) (by omega) (by omega) (by omega)]
    norm_num
  have hIcc46 : Finset.Icc 4 6 = {4, 5, 6} := by decide
  have hS : hardyS p 6 4 4 = (2 : ℝ) ^ (1 - hardyConj p) := by
    have hsum : hardyS p 6 4 4 = hardyCoeff p 2 := by
      rw [hardyS_def, hIcc46]
      simp [hardyNu_def]
      ring
    rw [hsum, hardyCoeff_def]
    norm_num
  refine ⟨hA, hS, ?_⟩
  rw [hA, hS, ← Real.rpow_mul (by norm_num), one_sub_hardyConj_mul_sub_one hp, Real.rpow_neg_one]
  norm_num

private noncomputable def hardyB (p : ℝ) (N k l : ℕ) : ℝ :=
  if k ≤ N ∧ l ≤ N ∧ N + 1 ≤ k + l then hardyCoeff p (k + l - N) else 0

private lemma hardyNu_eq_hardyB (p : ℝ) {N k l : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hl1 : 1 ≤ l) (hlN : l ≤ N) (hkl : N + 1 ≤ k + l) :
    hardyNu p N k l = hardyB p N k l - hardyB p N (k + 1) l - hardyB p N k (l + 1) +
      hardyB p N (k + 1) (l + 1) := by
  have hb : ∀ a b, a ≤ N → b ≤ N → N + 1 ≤ a + b →
      hardyB p N a b = hardyCoeff p (a + b - N) := fun a b h1 h2 h3 ↦ ite_eq_left ⟨h1, h2, h3⟩
  have hb0l : ∀ a b, N < a → hardyB p N a b = 0 := fun a b h ↦ ite_eq_right (by omega)
  have hb0r : ∀ a b, N < b → hardyB p N a b = 0 := fun a b h ↦ ite_eq_right (by omega)
  rw [hardyNu_def, ite_eq_left ⟨hk1, hkN, hl1, hlN, hkl⟩]
  rcases lt_or_eq_of_le hkN with hk_lt | hk_eq <;> rcases lt_or_eq_of_le hlN with hl_lt | hl_eq
  · rw [ite_eq_left ⟨hk_lt, hl_lt⟩, hb k l hkN hlN hkl, hb (k + 1) l (by omega) hlN (by omega),
      hb k (l + 1) hkN (by omega) (by omega), hb (k + 1) (l + 1) (by omega) (by omega) (by omega),
      show k + 1 + l - N = k + l - N + 1 by omega, show k + (l + 1) - N = k + l - N + 1 by omega,
      show k + 1 + (l + 1) - N = k + l - N + 2 by omega]
    ring
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨hk_lt, hl_eq⟩,
      hb k l hkN hlN hkl, hb (k + 1) l (by omega) hlN (by omega), hb0r k (l + 1) (by omega),
      hb0r (k + 1) (l + 1) (by omega), hl_eq, show k + N - N = k by omega,
      show k + 1 + N - N = k + 1 by omega]
    ring
  · rw [ite_eq_right (by omega), ite_eq_left ⟨hk_eq, hl_lt⟩, hb k l hkN hlN hkl,
      hb0l (k + 1) l (by omega), hb k (l + 1) hkN (by omega) (by omega),
      hb0l (k + 1) (l + 1) (by omega), hk_eq, show N + l - N = l by omega,
      show N + (l + 1) - N = l + 1 by omega]
    ring
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      hb k l hkN hlN hkl, hb0l (k + 1) l (by omega), hb0r k (l + 1) (by omega),
      hb0l (k + 1) (l + 1) (by omega), hk_eq, hl_eq, show N + N - N = N by omega]
    ring

private lemma sum_Icc_sub (F : ℕ → ℝ) {a N : ℕ} (haN : a ≤ N) :
    ∑ x ∈ Finset.Icc a N, (F x - F (x + 1)) = F a - F (N + 1) := by
  induction N with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp
  | succ N ih =>
    rcases eq_or_lt_of_le haN with rfl | ha_lt
    · simp
    · have hIcc : Finset.Icc a (N + 1) = insert (N + 1) (Finset.Icc a N) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp), ih (by omega)]
      ring

/-- Explicit formula `S_{ij} = ((i + j - N : ℕ) : ℝ) ^ (1 - p')` for `1 < p`, `1 ≤ i, j ≤ N`,
and `N + 1 ≤ i + j`. -/
theorem hardyS_eq {p : ℝ} (_hp : 1 < p) {N i j : ℕ} (_hi1 : 1 ≤ i) (hiN : i ≤ N)
    (_hj1 : 1 ≤ j) (hjN : j ≤ N) (hij : N + 1 ≤ i + j) :
    hardyS p N i j = ((i + j - N : ℕ) : ℝ) ^ (1 - hardyConj p) := by
  rw [hardyS_def]
  have hinner : ∀ k ∈ Finset.Icc i N, (∑ l ∈ Finset.Icc j N, hardyNu p N k l) =
      hardyB p N k j - hardyB p N (k + 1) j := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have hterm : ∀ l ∈ Finset.Icc j N, hardyNu p N k l = (hardyB p N k l - hardyB p N (k + 1) l) -
        (hardyB p N k (l + 1) - hardyB p N (k + 1) (l + 1)) := fun l hl ↦ by
      rw [Finset.mem_Icc] at hl
      rw [hardyNu_eq_hardyB p (by omega) hk.2 (by omega) hl.2 (by omega)]
      ring
    rw [Finset.sum_congr rfl hterm,
      sum_Icc_sub (fun l ↦ hardyB p N k l - hardyB p N (k + 1) l) hjN]
    simp [hardyB]
  rw [Finset.sum_congr rfl hinner, sum_Icc_sub (fun k ↦ hardyB p N k j) hiN]
  simp [hardyB, hiN, hjN, hij, hardyCoeff_def]

/-- Exact duality product `A_{ij} * S_{ij} ^ (p - 1) = 1` for `1 < p`, `1 ≤ i, j ≤ N`, and
`N + 1 ≤ i + j`. -/
theorem hardyA_mul_hardyS_rpow {p : ℝ} (hp : 1 < p) {N i j : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N)
    (hj1 : 1 ≤ j) (hjN : j ≤ N) (hij : N + 1 ≤ i + j) :
    hardyA N i j * (hardyS p N i j) ^ (p - 1) = 1 := by
  rw [hardyA_eq hi1 hiN hj1 hjN, hardyS_eq hp hi1 hiN hj1 hjN hij]
  have hm_pos : (0 : ℝ) < ((i + j - N : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  rw [← Real.rpow_mul hm_pos.le, one_sub_hardyConj_mul_sub_one hp, Real.rpow_neg_one,
    mul_inv_cancel₀ hm_pos.ne']

private lemma sum_Icc_hardyA_rpow_mul_hardyNu_eq {p : ℝ} (_hp : 1 < p) {N : ℕ} (hN : 2 ≤ N) :
    (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, hardyA N i j ^ hardyConj p * hardyNu p N i j) =
      (∑ m ∈ Finset.Icc 1 (N - 2), ((N - m - 1 : ℕ) : ℝ) * (m : ℝ) ^ hardyConj p *
        (hardyCoeff p m - 2 * hardyCoeff p (m + 1) + hardyCoeff p (m + 2))) +
        2 * (∑ m ∈ Finset.Icc 1 (N - 1),
          (m : ℝ) ^ hardyConj p * (hardyCoeff p m - hardyCoeff p (m + 1))) +
        (N : ℝ) ^ hardyConj p * hardyCoeff p N := by
  let F : ℕ → ℕ → ℝ := fun i j ↦ hardyA N i j ^ hardyConj p * hardyNu p N i j
  have hN1 : 1 ≤ N := by omega
  have hIcc : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hN_not : N ∉ Finset.Icc 1 (N - 1) := by
    rw [Finset.mem_Icc]
    omega
  have hsplit : (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, F i j) =
      (∑ i ∈ Finset.Icc 1 (N - 1), ∑ j ∈ Finset.Icc 1 (N - 1), F i j) +
        (∑ j ∈ Finset.Icc 1 (N - 1), F N j) + (∑ i ∈ Finset.Icc 1 (N - 1), F i N) + F N N := by
    rw [hIcc, Finset.sum_insert hN_not, Finset.sum_insert hN_not,
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_insert hN_not, Finset.sum_add_distrib]
    ring
  have hNN : F N N = (N : ℝ) ^ hardyConj p * hardyCoeff p N := by
    dsimp [F]
    rw [hardyA_eq hN1 le_rfl hN1 le_rfl, show N + N - N = N by omega, hardyNu_def]
    simp [hN1]
  have hside : ∀ a b : ℕ → ℕ,
      (∀ m ∈ Finset.Icc 1 (N - 1), a m = N ∧ b m = m ∨ a m = m ∧ b m = N) →
      (∑ m ∈ Finset.Icc 1 (N - 1), F (a m) (b m)) = ∑ m ∈ Finset.Icc 1 (N - 1),
        (m : ℝ) ^ hardyConj p * (hardyCoeff p m - hardyCoeff p (m + 1)) := by
    intro a b hab
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_icc := Finset.mem_Icc.1 hm
    dsimp [F]
    rcases hab m hm with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb, hardyA_eq hN1 le_rfl hm_icc.1 (by omega), show N + m - N = m by omega,
        hardyNu_def]
      simp [hN1, hm_icc.1, show m ≤ N by omega, show m < N by omega, show N + 1 ≤ N + m by omega]
    · rw [ha, hb, hardyA_eq hm_icc.1 (by omega) hN1 le_rfl, show m + N - N = m by omega,
        hardyNu_def]
      simp [hN1, hm_icc.1, show m ≤ N by omega, show m < N by omega, show N + 1 ≤ m + N by omega]
  let G : ℕ → ℝ := fun m ↦
    (m : ℝ) ^ hardyConj p * (hardyCoeff p m - 2 * hardyCoeff p (m + 1) + hardyCoeff p (m + 2))
  let S_int : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 (N - 1) ×ˢ Finset.Icc 1 (N - 1)).filter (fun x ↦ N + 1 ≤ x.1 + x.2)
  have hS : ∀ x ∈ S_int, 1 ≤ x.1 ∧ x.1 ≤ N - 1 ∧ 1 ≤ x.2 ∧ x.2 ≤ N - 1 ∧ N + 1 ≤ x.1 + x.2 := by
    intro x hx
    simp only [S_int, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    omega
  have hint : (∑ i ∈ Finset.Icc 1 (N - 1), ∑ j ∈ Finset.Icc 1 (N - 1), F i j) =
      ∑ m ∈ Finset.Icc 1 (N - 2), ((N - m - 1 : ℕ) : ℝ) * G m := by
    rw [← Finset.sum_product (f := fun x : ℕ × ℕ ↦ F x.1 x.2)]
    have hfilt : (∑ x ∈ Finset.Icc 1 (N - 1) ×ˢ Finset.Icc 1 (N - 1), F x.1 x.2) =
        ∑ x ∈ S_int, G (x.1 + x.2 - N) := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (Finset.Icc 1 (N - 1) ×ˢ Finset.Icc 1 (N - 1)) (fun x ↦ N + 1 ≤ x.1 + x.2)]
      have hz : (∑ x ∈ (Finset.Icc 1 (N - 1) ×ˢ Finset.Icc 1 (N - 1)).filter
          (fun x ↦ ¬ N + 1 ≤ x.1 + x.2), F x.1 x.2) = 0 := Finset.sum_eq_zero fun x hx ↦ by
        rw [Finset.mem_filter] at hx
        dsimp [F]
        rw [hardyNu_eq_zero_of_add_le p (by omega), mul_zero]
      rw [hz, add_zero]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rcases hS x hx with ⟨h1, _, h3, _, h5⟩
      dsimp [F, G]
      rw [hardyA_eq h1 (by omega) h3 (by omega), hardyNu_def]
      simp [h1, h3, h5, show x.1 ≤ N by omega, show x.2 ≤ N by omega,
        show x.1 < N by omega, show x.2 < N by omega]
    have hmaps : ∀ x ∈ S_int, x.1 + x.2 - N ∈ Finset.Icc 1 (N - 2) := fun x hx ↦ by
      rcases hS x hx with ⟨_, _, _, _, _⟩
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    rw [hfilt, ← Finset.sum_fiberwise_of_maps_to hmaps (fun x ↦ G (x.1 + x.2 - N))]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    have hcongr : (∑ x ∈ S_int.filter (fun x ↦ x.1 + x.2 - N = m), G (x.1 + x.2 - N)) =
        ∑ _x ∈ S_int.filter (fun x ↦ x.1 + x.2 - N = m), G m :=
      Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.1 hx).2]
    have hcard : (S_int.filter (fun x ↦ x.1 + x.2 - N = m)).card =
        (Finset.Icc (m + 1) (N - 1)).card :=
      Finset.card_bij (fun x _ ↦ x.1)
        (fun x hx ↦ by
          rw [Finset.mem_filter] at hx
          rcases hS x hx.1 with ⟨_, _, _, _, _⟩
          exact Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        (fun x₁ hx₁ x₂ hx₂ h ↦ by
          rw [Finset.mem_filter] at hx₁ hx₂
          rcases hS x₁ hx₁.1 with ⟨_, _, _, _, _⟩
          rcases hS x₂ hx₂.1 with ⟨_, _, _, _, _⟩
          exact Prod.ext h (by omega))
        (fun i hi ↦ ⟨(i, N + m - i), by
          rw [Finset.mem_Icc] at hi
          simp only [S_int, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          omega, rfl⟩)
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard, Nat.card_Icc,
      show N - 1 + 1 - (m + 1) = N - m - 1 by omega]
  rw [hsplit, hNN, hside (fun _ ↦ N) (fun m ↦ m) (fun _ _ ↦ Or.inl ⟨rfl, rfl⟩),
    hside (fun m ↦ m) (fun _ ↦ N) (fun _ _ ↦ Or.inr ⟨rfl, rfl⟩), hint]
  simp only [G, mul_assoc]
  ring

private lemma hardyCoeff_first_diff_le {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ^ hardyConj p * (hardyCoeff p m - hardyCoeff p (m + 1)) ≤ hardyConj p - 1 := by
  obtain ⟨ξ, hξ, heq⟩ := hardyCoeff_first_diff_eq hp hm
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hq : 0 < hardyConj p - 1 := sub_pos.2 (one_lt_hardyConj hp)
  have hξ_le : ξ ^ (-hardyConj p) ≤ (m : ℝ) ^ (-hardyConj p) :=
    Real.rpow_le_rpow_of_nonpos hm0 hξ.1.le (by linarith [hardyConj_pos hp])
  calc (m : ℝ) ^ hardyConj p * (hardyCoeff p m - hardyCoeff p (m + 1))
      = (hardyConj p - 1) * ((m : ℝ) ^ hardyConj p * ξ ^ (-hardyConj p)) := by rw [heq]; ring
    _ ≤ (hardyConj p - 1) * ((m : ℝ) ^ hardyConj p * (m : ℝ) ^ (-hardyConj p)) := by gcongr
    _ = hardyConj p - 1 := by rw [← Real.rpow_add hm0, add_neg_cancel, Real.rpow_zero, mul_one]

private lemma hardyCoeff_second_diff_le {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ^ hardyConj p * (hardyCoeff p m - 2 * hardyCoeff p (m + 1) + hardyCoeff p (m + 2)) ≤
      (hardyConj p - 1) * hardyConj p / (m : ℝ) := by
  obtain ⟨η, hη, heq⟩ := hardyCoeff_second_diff_eq hp hm
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hp' : 0 < hardyConj p := hardyConj_pos hp
  have hq : 0 < hardyConj p - 1 := sub_pos.2 (one_lt_hardyConj hp)
  have hη_le : η ^ (-hardyConj p - 1) ≤ (m : ℝ) ^ (-hardyConj p - 1) :=
    Real.rpow_le_rpow_of_nonpos hm0 hη.1.le (by linarith)
  calc (m : ℝ) ^ hardyConj p * (hardyCoeff p m - 2 * hardyCoeff p (m + 1) + hardyCoeff p (m + 2))
      = (hardyConj p - 1) * hardyConj p * ((m : ℝ) ^ hardyConj p * η ^ (-hardyConj p - 1)) := by
          rw [heq]
          ring
    _ ≤ (hardyConj p - 1) * hardyConj p *
          ((m : ℝ) ^ hardyConj p * (m : ℝ) ^ (-hardyConj p - 1)) := by gcongr
    _ = (hardyConj p - 1) * hardyConj p / (m : ℝ) := by
          rw [← Real.rpow_add hm0, show hardyConj p + (-hardyConj p - 1) = -1 by ring,
            Real.rpow_neg_one, div_eq_mul_inv]

private lemma hardyCoeff_second_diff_ge {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m) :
    (hardyConj p - 1) * hardyConj p * (3 : ℝ) ^ (-hardyConj p - 1) / (m : ℝ) ≤
      (m : ℝ) ^ hardyConj p *
        (hardyCoeff p m - 2 * hardyCoeff p (m + 1) + hardyCoeff p (m + 2)) := by
  obtain ⟨η, hη, heq⟩ := hardyCoeff_second_diff_eq hp hm
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hp' : 0 < hardyConj p := hardyConj_pos hp
  have hq : 0 < hardyConj p - 1 := sub_pos.2 (one_lt_hardyConj hp)
  have h3m : (3 : ℝ) ^ (-hardyConj p - 1) * (m : ℝ) ^ (-hardyConj p - 1) ≤
      η ^ (-hardyConj p - 1) := by
    rw [← Real.mul_rpow (by norm_num) hm0.le]
    exact Real.rpow_le_rpow_of_nonpos (hm0.trans hη.1)
      (by linarith [hη.2, (Nat.one_le_cast.2 hm : (1 : ℝ) ≤ m)]) (by linarith)
  have h1 : (m : ℝ) ^ hardyConj p * (m : ℝ) ^ (-hardyConj p - 1) = (m : ℝ)⁻¹ := by
    rw [← Real.rpow_add hm0, show hardyConj p + (-hardyConj p - 1) = -1 by ring, Real.rpow_neg_one]
  calc (hardyConj p - 1) * hardyConj p * (3 : ℝ) ^ (-hardyConj p - 1) / (m : ℝ)
      = (hardyConj p - 1) * hardyConj p * ((m : ℝ) ^ hardyConj p *
          ((3 : ℝ) ^ (-hardyConj p - 1) * (m : ℝ) ^ (-hardyConj p - 1))) := by
          rw [mul_left_comm ((m : ℝ) ^ hardyConj p), h1, div_eq_mul_inv]
          ring
    _ ≤ (hardyConj p - 1) * hardyConj p * ((m : ℝ) ^ hardyConj p * η ^ (-hardyConj p - 1)) := by
          gcongr
    _ = (m : ℝ) ^ hardyConj p *
          (hardyCoeff p m - 2 * hardyCoeff p (m + 1) + hardyCoeff p (m + 2)) := by
          rw [heq]
          ring

private lemma log_succ_sub_log_bounds {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ∧
      Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ (1 : ℝ) / (m : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have h1 := Real.log_le_sub_one_of_pos (div_pos hm0 hm1)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hm1 hm0)
  rw [Real.log_div hm0.ne' hm1.ne'] at h1
  rw [Real.log_div hm1.ne' hm0.ne'] at h2
  rw [Nat.cast_add, Nat.cast_one] at h1 h2 ⊢
  have e1 : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by field_simp; ring
  have e2 : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by field_simp; ring
  exact ⟨by linarith, by linarith⟩

/-- For `8 ≤ N`, `1 ≤ Real.log N`. -/
theorem one_le_log_of_eight_le {N : ℕ} (hN : 8 ≤ N) : (1 : ℝ) ≤ Real.log N := by
  have hhalf : Real.log (1 / 2 : ℝ) ≤ 1 / 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one] at hhalf
  have hlog8 : Real.log ((2 : ℝ) ^ 3) ≤ Real.log N :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 ^ 3 ≤ N))
  rw [Real.log_pow] at hlog8
  norm_num at hlog8
  linarith

private lemma sum_inv_le_two_mul_log {N : ℕ} (hN : 8 ≤ N) :
    (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ)) ≤ 2 * Real.log N := by
  have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp), Nat.cast_one, div_one]
  have hsum2 : (∑ m ∈ Finset.Icc 2 N, (1 : ℝ) / (m : ℝ)) ≤ Real.log N := by
    calc (∑ m ∈ Finset.Icc 2 N, (1 : ℝ) / (m : ℝ))
        ≤ ∑ m ∈ Finset.Icc 2 N, (-Real.log ((m - 1 : ℕ) : ℝ) - -Real.log (m : ℝ)) :=
            Finset.sum_le_sum fun m hm ↦ by
              rw [Finset.mem_Icc] at hm
              have hb := (log_succ_sub_log_bounds (by omega : 1 ≤ m - 1)).1
              rw [Nat.sub_add_cancel (by omega)] at hb
              linarith
      _ = ∑ k ∈ Finset.Icc 1 (N - 1), (-Real.log (k : ℝ) - -Real.log ((k + 1 : ℕ) : ℝ)) :=
            Finset.sum_bij (fun m _ ↦ m - 1)
              (fun m hm ↦ Finset.mem_Icc.2 ⟨by rw [Finset.mem_Icc] at hm; omega,
                by rw [Finset.mem_Icc] at hm; omega⟩)
              (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_Icc] at hm₁ hm₂; omega)
              (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.2 ⟨by rw [Finset.mem_Icc] at hk; omega,
                by rw [Finset.mem_Icc] at hk; omega⟩, by omega⟩)
              (fun m hm ↦ by rw [Finset.mem_Icc] at hm; rw [Nat.sub_add_cancel (by omega)])
      _ = Real.log N := by
            rw [sum_Icc_sub (fun k ↦ -Real.log (k : ℝ)) (by omega),
              Nat.sub_add_cancel (by omega), Nat.cast_one, Real.log_one]
            ring
  linarith [one_le_log_of_eight_le hN]

private lemma sum_inv_ge_log_div_48 {N : ℕ} (hN : 8 ≤ N) :
    (1 / 48 : ℝ) * Real.log N ≤ ∑ m ∈ Finset.Icc 4 (N / 2), (1 : ℝ) / (m : ℝ) := by
  let K : ℕ := N / 2
  have htel : (∑ m ∈ Finset.Icc 4 K, (-Real.log (m : ℝ) - -Real.log ((m + 1 : ℕ) : ℝ))) =
      Real.log (((K + 1 : ℕ) : ℝ) / 4) := by
    rw [sum_Icc_sub (fun m ↦ -Real.log (m : ℝ)) (by omega : 4 ≤ K),
      Real.log_div (Nat.cast_ne_zero.2 (by omega)) (by norm_num)]
    norm_num
    ring
  have hsum_ge : Real.log (((K + 1 : ℕ) : ℝ) / 4) ≤ ∑ m ∈ Finset.Icc 4 K, (1 : ℝ) / (m : ℝ) :=
    htel.ge.trans (Finset.sum_le_sum fun m hm ↦ by
      rw [Finset.mem_Icc] at hm
      linarith [(log_succ_sub_log_bounds (by omega : 1 ≤ m)).2])
  let x : ℝ := ((K + 1 : ℕ) : ℝ) / 4
  have hx_ge : (5 / 4 : ℝ) ≤ x := by
    have : (5 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ K + 1)
    dsimp [x]
    linarith
  have hN_le_x48 : (N : ℝ) ≤ x ^ 48 := by
    by_cases hN16 : N < 16
    · have : (N : ℝ) ≤ 15 := by exact_mod_cast (by omega : N ≤ 15)
      have : (5 / 4 : ℝ) ^ 48 ≤ x ^ 48 := pow_le_pow_left₀ (by norm_num) hx_ge 48
      linarith
    · have hN8 : (N : ℝ) / 8 ≤ x := by
        have : (N : ℝ) ≤ 2 * ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * (K + 1))
        dsimp [x]
        linarith
      have hN16' : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 16 ≤ N)
      have h4096 : (4096 : ℝ) ≤ (N : ℝ) ^ 3 :=
        (by norm_num : (4096 : ℝ) = 16 ^ 3) ▸ pow_le_pow_left₀ (by norm_num) hN16' 3
      calc (N : ℝ) = (N : ℝ) * 1 := (mul_one _).symm
        _ ≤ (N : ℝ) * ((N : ℝ) ^ 3 / 4096) :=
            mul_le_mul_of_nonneg_left ((one_le_div (by norm_num)).2 h4096) (by positivity)
        _ = ((N : ℝ) / 8) ^ 4 := by ring
        _ ≤ x ^ 4 := pow_le_pow_left₀ (by positivity) hN8 4
        _ ≤ x ^ 48 := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ x) (by omega)
  have hlogN : Real.log N ≤ 48 * Real.log x := by
    have h := Real.log_le_log (Nat.cast_pos.2 (by omega)) hN_le_x48
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  exact (by linarith : (1 / 48 : ℝ) * Real.log N ≤ Real.log x).trans hsum_ge

/-- Two-sided `N log N` bounds for `∑_{i=1}^N ∑_{j=1}^N A_{ij}^{p'} ν_{ij}` when `1 < p` and
`8 ≤ N`. -/
theorem sum_hardyA_rpow_mul_hardyNu_bounds {p : ℝ} (hp : 1 < p) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ N : ℕ, 8 ≤ N →
      c * (N : ℝ) * Real.log N ≤
        ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N,
          hardyA N i j ^ hardyConj p * hardyNu p N i j ∧
      ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N,
        hardyA N i j ^ hardyConj p * hardyNu p N i j ≤
          C * (N : ℝ) * Real.log N := by
  let q : ℝ := hardyConj p - 1
  have hq : 0 < q := sub_pos.2 (one_lt_hardyConj hp)
  have hp' : 0 < hardyConj p := hardyConj_pos hp
  let c : ℝ := (1 / 192 : ℝ) * q * hardyConj p * (3 : ℝ) ^ (-hardyConj p - 1)
  let C : ℝ := 2 * q * hardyConj p + 2 * q + 1
  have hc_le_C : c ≤ C := by
    have h3 : (3 : ℝ) ^ (-hardyConj p - 1) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_zero 3)
    have h1 : c ≤ (1 / 192 : ℝ) * q * hardyConj p * 1 := by
      dsimp [c]
      gcongr
    linarith [mul_pos hq hp']
  refine ⟨c, C, by positivity, hc_le_C, fun N hN ↦ ?_⟩
  rw [sum_Icc_hardyA_rpow_mul_hardyNu_eq hp (by omega)]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hlog1 : (1 : ℝ) ≤ Real.log N := one_le_log_of_eight_le hN
  let d2 : ℕ → ℝ := fun m ↦
    (m : ℝ) ^ hardyConj p * (hardyCoeff p m - 2 * hardyCoeff p (m + 1) + hardyCoeff p (m + 2))
  let d1 : ℕ → ℝ := fun m ↦ (m : ℝ) ^ hardyConj p * (hardyCoeff p m - hardyCoeff p (m + 1))
  have hd2_nn : ∀ m : ℕ, 1 ≤ m → 0 ≤ d2 m := fun m hm ↦ by
    obtain ⟨η, hη, heq⟩ := hardyCoeff_second_diff_eq hp hm
    have : 0 < η := lt_of_le_of_lt (Nat.cast_nonneg _) hη.1
    dsimp [d2]
    rw [heq]
    positivity
  have hNN_eq : (N : ℝ) ^ hardyConj p * hardyCoeff p N = (N : ℝ) := by
    rw [hardyCoeff_def, ← Real.rpow_add hN_pos, add_sub_cancel, Real.rpow_one]
  have hlow : c * (N : ℝ) * Real.log N ≤
      (∑ m ∈ Finset.Icc 1 (N - 2), ((N - m - 1 : ℕ) : ℝ) * d2 m) +
        2 * (∑ m ∈ Finset.Icc 1 (N - 1), d1 m) + (N : ℝ) ^ hardyConj p * hardyCoeff p N := by
    have hsum_sub : (∑ m ∈ Finset.Icc 4 (N / 2), ((N - m - 1 : ℕ) : ℝ) * d2 m) ≤
        ∑ m ∈ Finset.Icc 1 (N - 2), ((N - m - 1 : ℕ) : ℝ) * d2 m :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
        fun m hm _ ↦ mul_nonneg (Nat.cast_nonneg _) (hd2_nn m (Finset.mem_Icc.1 hm).1)
    have hsum_low : c * (N : ℝ) * Real.log N ≤
        ∑ m ∈ Finset.Icc 4 (N / 2), ((N - m - 1 : ℕ) : ℝ) * d2 m := by
      calc c * (N : ℝ) * Real.log N
          = (1 / 4 : ℝ) * q * hardyConj p * (3 : ℝ) ^ (-hardyConj p - 1) * (N : ℝ) *
              ((1 / 48 : ℝ) * Real.log N) := by dsimp [c]; ring
        _ ≤ (1 / 4 : ℝ) * q * hardyConj p * (3 : ℝ) ^ (-hardyConj p - 1) * (N : ℝ) *
              ∑ m ∈ Finset.Icc 4 (N / 2), (1 : ℝ) / (m : ℝ) := by
              gcongr
              exact sum_inv_ge_log_div_48 hN
        _ = ∑ m ∈ Finset.Icc 4 (N / 2),
              (1 / 4 : ℝ) * q * hardyConj p * (3 : ℝ) ^ (-hardyConj p - 1) * (N : ℝ) *
                ((1 : ℝ) / (m : ℝ)) := by rw [Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum fun m hm ↦ by
              rw [Finset.mem_Icc] at hm
              have h4 : (N : ℝ) ≤ 4 * ((N - m - 1 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : N ≤ 4 * (N - m - 1))
              calc (1 / 4 : ℝ) * q * hardyConj p * (3 : ℝ) ^ (-hardyConj p - 1) * (N : ℝ) *
                      ((1 : ℝ) / (m : ℝ))
                  = ((1 / 4 : ℝ) * (N : ℝ)) *
                      (q * hardyConj p * (3 : ℝ) ^ (-hardyConj p - 1) / (m : ℝ)) := by ring
                _ ≤ ((N - m - 1 : ℕ) : ℝ) * d2 m := mul_le_mul (by linarith)
                      (hardyCoeff_second_diff_ge hp (by omega : 1 ≤ m)) (by positivity)
                      (Nat.cast_nonneg _)
    have hbd_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 (N - 1), d1 m := Finset.sum_nonneg fun m hm ↦ by
      obtain ⟨ξ, hξ, heq⟩ := hardyCoeff_first_diff_eq hp (Finset.mem_Icc.1 hm).1
      have : 0 < ξ := lt_of_le_of_lt (Nat.cast_nonneg _) hξ.1
      dsimp [d1]
      rw [heq]
      positivity
    linarith [show 0 ≤ (N : ℝ) ^ hardyConj p * hardyCoeff p N by rw [hNN_eq]; exact hN_pos.le]
  have hhigh : (∑ m ∈ Finset.Icc 1 (N - 2), ((N - m - 1 : ℕ) : ℝ) * d2 m) +
      2 * (∑ m ∈ Finset.Icc 1 (N - 1), d1 m) + (N : ℝ) ^ hardyConj p * hardyCoeff p N ≤
      C * (N : ℝ) * Real.log N := by
    have hint_le : (∑ m ∈ Finset.Icc 1 (N - 2), ((N - m - 1 : ℕ) : ℝ) * d2 m) ≤
        2 * q * hardyConj p * (N : ℝ) * Real.log N := by
      calc _ ≤ ∑ m ∈ Finset.Icc 1 (N - 2),
              q * hardyConj p * (N : ℝ) * ((1 : ℝ) / (m : ℝ)) := Finset.sum_le_sum fun m hm ↦ by
                rw [Finset.mem_Icc] at hm
                have hNm1 : ((N - m - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
                  exact_mod_cast (by omega : N - m - 1 ≤ N)
                calc ((N - m - 1 : ℕ) : ℝ) * d2 m ≤ (N : ℝ) * (q * hardyConj p / (m : ℝ)) :=
                      mul_le_mul hNm1 (hardyCoeff_second_diff_le hp hm.1) (hd2_nn m hm.1)
                        hN_pos.le
                  _ = q * hardyConj p * (N : ℝ) * ((1 : ℝ) / (m : ℝ)) := by ring
        _ = q * hardyConj p * (N : ℝ) * ∑ m ∈ Finset.Icc 1 (N - 2), (1 : ℝ) / (m : ℝ) := by
              rw [← Finset.mul_sum]
        _ ≤ q * hardyConj p * (N : ℝ) * ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) := by
              gcongr
              omega
        _ ≤ q * hardyConj p * (N : ℝ) * (2 * Real.log N) := by
              gcongr
              exact sum_inv_le_two_mul_log hN
        _ = 2 * q * hardyConj p * (N : ℝ) * Real.log N := by ring
    have hbd_le : (∑ m ∈ Finset.Icc 1 (N - 1), d1 m) ≤ q * (N : ℝ) * Real.log N := by
      have hN1_le : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N - 1 ≤ N)
      calc _ ≤ ∑ _m ∈ Finset.Icc 1 (N - 1), q :=
              Finset.sum_le_sum fun m hm ↦ hardyCoeff_first_diff_le hp (Finset.mem_Icc.1 hm).1
        _ = ((N - 1 : ℕ) : ℝ) * q := by simp
        _ ≤ (N : ℝ) * q * 1 := by nlinarith
        _ ≤ (N : ℝ) * q * Real.log N := by gcongr
        _ = q * (N : ℝ) * Real.log N := by ring
    have hNN_le : (N : ℝ) ^ hardyConj p * hardyCoeff p N ≤ (N : ℝ) * Real.log N := by
      rw [hNN_eq]
      calc (N : ℝ) = (N : ℝ) * 1 := (mul_one _).symm
        _ ≤ (N : ℝ) * Real.log N := by gcongr
    calc _ ≤ 2 * q * hardyConj p * (N : ℝ) * Real.log N +
            2 * (q * (N : ℝ) * Real.log N) + (N : ℝ) * Real.log N := by linarith
      _ = C * (N : ℝ) * Real.log N := by dsimp [C]; ring
  exact ⟨by simpa only [d1, d2, mul_assoc] using hlow,
    by simpa only [d1, d2, mul_assoc] using hhigh⟩

/-- Grid-sum form of the two-sided `N log N` bounds for `∑ x ∈ hardyGrid N, A_x^{p'} ν_x`. -/
theorem sum_hardyGrid_hardyA_rpow_mul_hardyNu_bounds {p : ℝ} (hp : 1 < p) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ N : ℕ, 8 ≤ N →
      c * (N : ℝ) * Real.log N ≤
        ∑ x ∈ hardyGrid N, hardyA N x.1 x.2 ^ hardyConj p * hardyNu p N x.1 x.2 ∧
      ∑ x ∈ hardyGrid N, hardyA N x.1 x.2 ^ hardyConj p * hardyNu p N x.1 x.2 ≤
        C * (N : ℝ) * Real.log N := by
  simpa only [hardyGrid_def, Finset.sum_product] using sum_hardyA_rpow_mul_hardyNu_bounds hp

end HardyIdentitiesAndGrowth

end Papers.arxiv_2609_08975
