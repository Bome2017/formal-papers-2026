module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Collier Gaiser, Mojtaba Ramezanpour, "A
   sharp lower bound for some reciprocal Rado numbers", arXiv:2607.04373 (v1),
   https://arxiv.org/abs/2607.04373v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import PaperLib.Combinatorics.Ramsey.ReciprocalRado
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unit-Fraction Discrete Spacing and Binary Lower Bound $f_r(2) \ge 4^r / 2$

This module formalizes the discrete unit-fraction spacing inequality, its sharp specialization to
distinct reciprocals in $U(n) = \{1/1, \dots, 1/n\}$, the positive unit-fraction gap set from the
concluding remarks, and the $r$-color lower bound $f_r(2) \ge 4^r / 2$ for $1 / x_1 + 1 / x_2 =
1 / x_3$ from Collier Gaiser and Mojtaba Ramezanpour, *A sharp lower bound for some reciprocal
Rado numbers* (`arXiv:2607.04373v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_04373.sub_inv_le_inv_sub_inv` and
  `Papers.arxiv_2607_04373.elementary_unit_fraction_spacing`: discrete spacing lower bound
  $1 / ((s + t - 1)(s + t)) \le 1 / a - 1 / b$ for integers $a < b$ in $\{s, \dots, s + t\}$.
- `Papers.arxiv_2607_04373.unitFractionSet`,
  `Papers.arxiv_2607_04373.min_unitFractionSet_dist`, and
  `Papers.arxiv_2607_04373.posUnitFractionGapSet_nonempty`: the finite set
  $U(n) = \{1/1, \dots, 1/n\}$, its exact minimum positive pairwise gap $1 / ((n - 1)n)$ for
  $n \ge 2$, and nonemptiness of the $k$-term positive gap set when $k < n$.
- `Papers.arxiv_2607_04373.recipRado₂Coloring` and
  `Papers.arxiv_2607_04373.not_hasMonoUnitFractionSol_recipRado₂Coloring`: explicit $r$-coloring
  of $\{1, \dots, 4^r / 2 - 1\}$ avoiding monochromatic solutions to $1 / x_1 + 1 / x_2 = 1 / y$.
- `Papers.arxiv_2607_04373.two_dvd_four_pow`,
  `Papers.arxiv_2607_04373.four_pow_div_two_le_recipRado_two`, and
  `Papers.arxiv_2607_04373.four_pow_div_two_le_recipRado_two_rat`: exact divisibility $2 \mid
  4^r$ and the lower bound $4^r / 2 \le f_r(2)$ for all $r \ge 1$.

## Source correspondence

Corresponds to `Lower_Bound_Unit_Fractions.tex`
(`arXiv:2607.04373v1`):
- `\label{Lemma:Elementary}` (lines 134–146): `sub_inv_le_inv_sub_inv`,
  `elementary_unit_fraction_spacing`.
- `\label{Theorem:Main}` ($k = 2$ part) and `\label{Lemma:CommonCoefficients_K=2}` (lines 88–92,
  156–211): `recipRado₂Coloring`, `not_hasMonoUnitFractionSol_recipRado₂Coloring`,
  `two_dvd_four_pow`, `four_pow_div_two_le_recipRado_two`,
  `four_pow_div_two_le_recipRado_two_rat`.
- Section 5 unit-fraction distance discussion and `\label{Problem:UnitFractionDistance}`
  (lines 645–652): `unitFractionSet`, `min_unitFractionSet_dist`, `posUnitFractionGapSet`,
  `posUnitFractionGapSet_nonempty`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2607_04373

/-! ### 1. Unit-Fraction Discrete Spacing Bound and Pairwise Minimum Gap -/

section Spacing

/-- Discrete spacing lower bound for distinct reciprocals in `{s, ..., s + t}`:
`1 / ((s + t - 1) * (s + t)) ≤ 1 / a - 1 / b` whenever `1 ≤ s ≤ a < b ≤ s + t`. -/
theorem sub_inv_le_inv_sub_inv {s t a b : ℕ} (hs : 1 ≤ s) (hsa : s ≤ a) (hab : a < b)
    (hb : b ≤ s + t) :
    (1 : ℚ) / (((s + t - 1 : ℕ) : ℚ) * ((s + t : ℕ) : ℚ)) ≤
      1 / (a : ℚ) - 1 / (b : ℚ) := by
  have ha_pos : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr (by omega)
  have hb_sub_pos : (0 : ℚ) < ((b - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr (by omega)
  have h1 : (1 : ℚ) / ((b - 1 : ℕ) : ℚ) ≤ 1 / (a : ℚ) :=
    one_div_le_one_div_of_le ha_pos (Nat.cast_le.mpr (by omega))
  have h2 : (1 : ℚ) / ((b - 1 : ℕ) : ℚ) - 1 / (b : ℚ) =
      1 / (((b - 1 : ℕ) : ℚ) * (b : ℚ)) := by
    have hbq : ((b - 1 : ℕ) : ℚ) + 1 = (b : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ b)
    field_simp
    linarith
  have h3 : (1 : ℚ) / (((s + t - 1 : ℕ) : ℚ) * ((s + t : ℕ) : ℚ)) ≤
      1 / (((b - 1 : ℕ) : ℚ) * (b : ℚ)) := by
    apply one_div_le_one_div_of_le (mul_pos hb_sub_pos hb_pos)
    exact mul_le_mul (Nat.cast_le.mpr (by omega)) (Nat.cast_le.mpr hb)
      (by positivity) (by positivity)
  linarith

/-- Interval-membership formulation of the discrete spacing lower bound: for `1 ≤ s` and
`a, b ∈ Finset.Icc s (s + t)` with `a < b`,
`1 / ((s + t - 1) * (s + t)) ≤ 1 / a - 1 / b`. -/
theorem elementary_unit_fraction_spacing {s t a b : ℕ} (hs : 1 ≤ s)
    (ha : a ∈ Finset.Icc s (s + t)) (hb : b ∈ Finset.Icc s (s + t)) (hab : a < b) :
    (1 : ℚ) / (((s + t - 1 : ℕ) : ℚ) * ((s + t : ℕ) : ℚ)) ≤
      1 / (a : ℚ) - 1 / (b : ℚ) :=
  sub_inv_le_inv_sub_inv hs (Finset.mem_Icc.mp ha).1 hab (Finset.mem_Icc.mp hb).2

/-- The finite set `U(n) = {1 / 1, 1 / 2, ..., 1 / n} ⊆ ℚ` of unit fractions with denominator at
most `n`. -/
def unitFractionSet (n : ℕ) : Finset ℚ :=
  (Finset.Icc 1 n).image fun m : ℕ ↦ (1 : ℚ) / (m : ℚ)

theorem unitFractionSet_def (n : ℕ) :
    unitFractionSet n = (Finset.Icc 1 n).image fun m : ℕ ↦ (1 : ℚ) / (m : ℚ) := by rfl

@[simp, grind =] theorem mem_unitFractionSet_iff {n : ℕ} {q : ℚ} :
    q ∈ unitFractionSet n ↔ ∃ m ∈ Finset.Icc 1 n, (1 : ℚ) / (m : ℚ) = q := by
  exact Finset.mem_image

/-- Exact minimum positive distance between distinct elements of `U(n)` for `2 ≤ n`: every pair
`u, v ∈ U(n)` with `v < u` satisfies `1 / ((n - 1) * n) ≤ u - v`, with equality attained at
`u = 1 / (n - 1)` and `v = 1 / n`. -/
theorem min_unitFractionSet_dist {n : ℕ} (hn : 2 ≤ n) :
    (∀ u ∈ unitFractionSet n, ∀ v ∈ unitFractionSet n, v < u →
      (1 : ℚ) / (((n - 1 : ℕ) : ℚ) * (n : ℚ)) ≤ u - v) ∧
    ∃ u ∈ unitFractionSet n, ∃ v ∈ unitFractionSet n,
      v < u ∧ u - v = (1 : ℚ) / (((n - 1 : ℕ) : ℚ) * (n : ℚ)) := by
  refine ⟨fun u hu v hv hvu ↦ ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem_unitFractionSet_iff.mp hu
    obtain ⟨b, hb, rfl⟩ := mem_unitFractionSet_iff.mp hv
    have ha_pos : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp ha).1
    have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hb).1
    have hab_q : (a : ℚ) < (b : ℚ) := (one_div_lt_one_div hb_pos ha_pos).mp hvu
    have hab : a < b := Nat.cast_lt.mp hab_q
    have h := sub_inv_le_inv_sub_inv (s := 1) (t := n - 1) le_rfl
      (Finset.mem_Icc.mp ha).1 hab (by have := (Finset.mem_Icc.mp hb).2; omega)
    have hn1 : 1 + (n - 1) = n := by omega
    simpa [hn1] using h
  · refine ⟨(1 : ℚ) / ((n - 1 : ℕ) : ℚ),
      mem_unitFractionSet_iff.mpr ⟨n - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩,
      (1 : ℚ) / (n : ℚ),
      mem_unitFractionSet_iff.mpr ⟨n, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩, ?_, ?_⟩
    · exact one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (by omega)) (Nat.cast_lt.mpr (by omega))
    · have hn_sub_pos : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
      have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
      have hadd : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
      field_simp
      linarith

/-- The finite set of positive differences `a - ∑ i : Fin k, b i > 0` with
`a, b₁, ..., b_k ∈ U(n)`. -/
def posUnitFractionGapSet (n k : ℕ) : Finset ℚ :=
  ((unitFractionSet n ×ˢ (Fintype.piFinset fun _ : Fin k ↦ unitFractionSet n)).image
    fun p : ℚ × (Fin k → ℚ) ↦ p.1 - ∑ i : Fin k, p.2 i).filter (0 < ·)

theorem posUnitFractionGapSet_def (n k : ℕ) :
    posUnitFractionGapSet n k =
      ((unitFractionSet n ×ˢ (Fintype.piFinset fun _ : Fin k ↦ unitFractionSet n)).image
        fun p : ℚ × (Fin k → ℚ) ↦ p.1 - ∑ i : Fin k, p.2 i).filter (0 < ·) := by rfl

/-- Whenever `k < n`, `posUnitFractionGapSet n k` is nonempty (witnessed by `a = 1 / 1` and
`b_i = 1 / n`), ensuring that its minimum is a well-defined positive rational number. -/
theorem posUnitFractionGapSet_nonempty {n k : ℕ} (hkn : k < n) :
    (posUnitFractionGapSet n k).Nonempty := by
  refine ⟨1 - (k : ℚ) / (n : ℚ), ?_⟩
  rw [posUnitFractionGapSet_def, Finset.mem_filter]
  have h1_mem : (1 : ℚ) ∈ unitFractionSet n :=
    mem_unitFractionSet_iff.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp⟩
  have hn_mem : (1 : ℚ) / (n : ℚ) ∈ unitFractionSet n :=
    mem_unitFractionSet_iff.mpr ⟨n, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
  refine ⟨Finset.mem_image.mpr ⟨(1, fun _ ↦ (1 : ℚ) / (n : ℚ)),
    Finset.mem_product.mpr ⟨h1_mem, Fintype.mem_piFinset.mpr fun _ ↦ hn_mem⟩, ?_⟩, ?_⟩
  · simp [div_eq_mul_inv]
  · have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
    have hlt : (k : ℚ) / (n : ℚ) < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hkn)
    linarith

end Spacing

/-! ### 2. Lower Bound for `k = 2`: `f_r(2) ≥ 4^r / 2` -/

section CaseKEqTwo

private def twoColorIndexAux (r z : ℕ) : ℕ :=
  if z < 2 ^ (r - 1) then
    if h : ∃ i ∈ Finset.Icc 2 r, 2 ^ (i - 2) ≤ z ∧ z < 2 ^ (i - 1) then
      Nat.find h - 1
    else 0
  else if z < 2 ^ r then 0
  else if h : ∃ i ∈ Finset.Icc 2 r,
      2 ^ (i - 2) * 2 ^ r ≤ z ∧ z < 2 ^ (i - 1) * 2 ^ r then
    Nat.find h - 1
  else 0

private lemma twoColorIndexAux_lt {r z : ℕ} (hr : 1 ≤ r) : twoColorIndexAux r z < r := by
  dsimp [twoColorIndexAux]
  split_ifs with h1 hex1 h2 hex2
  · have hbd := Finset.mem_Icc.mp (Nat.find_spec hex1).1
    omega
  · exact hr
  · exact hr
  · have hbd := Finset.mem_Icc.mp (Nat.find_spec hex2).1
    omega
  · exact hr

/-- Explicit `r`-coloring of `{1, ..., 4^r / 2 - 1}` partitioning into `A₁ = [2^(r-1), 2^r - 1]`
and `A_i = [2^(i-2), 2^(i-1) - 1] ∪ [2^(i-2) * 2^r, 2^(i-1) * 2^r - 1]` (`2 ≤ i ≤ r`) so that no
color class contains a solution to `1 / x₁ + 1 / x₂ = 1 / y`. -/
noncomputable def recipRado₂Coloring (r : ℕ) (hr : 1 ≤ r) :
    Finset.Icc 1 (4 ^ r / 2 - 1) → Fin r :=
  fun z ↦ ⟨twoColorIndexAux r z.1, twoColorIndexAux_lt hr⟩

private lemma coe_recipRado₂Coloring {r : ℕ} (hr : 1 ≤ r)
    (z : Finset.Icc 1 (4 ^ r / 2 - 1)) :
    (recipRado₂Coloring r hr z : ℕ) = twoColorIndexAux r z.1 := rfl

private lemma exists_pow_two_interval {z M : ℕ} (hz1 : 1 ≤ z) (hzM : z < 2 ^ M) :
    ∃ j ∈ Finset.Icc 1 M, 2 ^ (j - 1) ≤ z ∧ z < 2 ^ j := by
  induction M with
  | zero => simp at hzM; omega
  | succ M ih =>
    by_cases hlt : z < 2 ^ M
    · obtain ⟨j, hj, hlo, hhi⟩ := ih hlt
      have hjb := Finset.mem_Icc.mp hj
      exact ⟨j, Finset.mem_Icc.mpr ⟨hjb.1, by omega⟩, hlo, hhi⟩
    · refine ⟨M + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by simpa using not_lt.mp hlt, hzM⟩

private lemma exists_mul_pow_two_interval {z r : ℕ}
    (hz_ge : 2 ^ r ≤ z) (hz_lt : z < 2 ^ (r - 1) * 2 ^ r) :
    ∃ i ∈ Finset.Icc 2 r, 2 ^ (i - 2) * 2 ^ r ≤ z ∧ z < 2 ^ (i - 1) * 2 ^ r := by
  have hz_div_ge : 1 ≤ z / 2 ^ r :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hz_ge)
  have hz_div_lt : z / 2 ^ r < 2 ^ (r - 1) := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hz_lt
  obtain ⟨j, hj, hlo, hhi⟩ := exists_pow_two_interval hz_div_ge hz_div_lt
  have hj_b := Finset.mem_Icc.mp hj
  refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
  · have := Nat.mul_le_mul_right (2 ^ r) hlo
    have hdiv : z / 2 ^ r * 2 ^ r ≤ z := Nat.div_mul_le_self z (2 ^ r)
    simpa [Nat.add_sub_cancel] using le_trans this hdiv
  · exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (by simpa [Nat.add_sub_cancel] using hhi)

private def twoColorClass (r i : ℕ) : Set ℕ :=
  if i = 0 then {z | 2 ^ (r - 1) ≤ z ∧ z < 2 ^ r}
  else {z | (2 ^ (i - 1) ≤ z ∧ z < 2 ^ i) ∨ (2 ^ (i - 1) * 2 ^ r ≤ z ∧ z < 2 ^ i * 2 ^ r)}

private lemma twoColorIndexAux_mem_class {r z : ℕ}
    (hz1 : 1 ≤ z) (hz_lt : z < 2 ^ (r - 1) * 2 ^ r) :
    z ∈ twoColorClass r (twoColorIndexAux r z) := by
  dsimp [twoColorIndexAux]
  split_ifs with h1 hex1 h2 hex2
  · obtain ⟨hmem, hlo, hhi⟩ := Nat.find_spec hex1
    have hi2 := (Finset.mem_Icc.mp hmem).1
    have hne : Nat.find hex1 - 1 ≠ 0 := by omega
    have hsub2 : Nat.find hex1 - 1 - 1 = Nat.find hex1 - 2 := by omega
    simp only [twoColorClass, hne, ↓reduceIte, Set.mem_ofPred_eq]
    exact Or.inl ⟨hsub2 ▸ hlo, hhi⟩
  · exfalso
    obtain ⟨j, hj, hlo, hhi⟩ := exists_pow_two_interval hz1 h1
    have hjb := Finset.mem_Icc.mp hj
    have hj_lt_r : j < r := by
      by_contra hge
      have h1_pow : 2 ^ (r - 1) ≤ 2 ^ (j - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact hex1 ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      by simpa [Nat.add_sub_cancel] using hlo, by simpa [Nat.add_sub_cancel] using hhi⟩
  · simp [twoColorClass, h2]; omega
  · obtain ⟨hmem, hlo, hhi⟩ := Nat.find_spec hex2
    have hi2 := (Finset.mem_Icc.mp hmem).1
    have hne : Nat.find hex2 - 1 ≠ 0 := by omega
    have hsub2 : Nat.find hex2 - 1 - 1 = Nat.find hex2 - 2 := by omega
    simp only [twoColorClass, hne, ↓reduceIte, Set.mem_ofPred_eq]
    exact Or.inr ⟨hsub2 ▸ hlo, hhi⟩
  · exfalso
    exact hex2 (exists_mul_pow_two_interval (not_lt.mp h2) hz_lt)

private lemma not_sol_twoColorClass_zero {r : ℕ} {x : Fin 2 → ℕ} {y : ℕ}
    (hr : 1 ≤ r) (hx : ∀ j, x j ∈ twoColorClass r 0) (hy : y ∈ twoColorClass r 0)
    (hsol : Nat.IsUnitFractionSol 2 x y) : False := by
  simp only [twoColorClass, ↓reduceIte, Set.mem_ofPred_eq] at hx hy
  have hx0 := (hx 0).2
  have hx1 := (hx 1).2
  have h0q : (1 : ℚ) / (2 ^ r : ℕ) < 1 / (x 0 : ℚ) :=
    one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (hsol.pos_left 0)) (Nat.cast_lt.mpr hx0)
  have h1q : (1 : ℚ) / (2 ^ r : ℕ) < 1 / (x 1 : ℚ) :=
    one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (hsol.pos_left 1)) (Nat.cast_lt.mpr hx1)
  have hsum := hsol.sum_eq
  rw [Fin.sum_univ_two] at hsum
  have hpow : ((2 ^ r : ℕ) : ℚ) = 2 * ((2 ^ (r - 1) : ℕ) : ℚ) := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    exact_mod_cast pow_succ' 2 r'
  have hgt : (1 : ℚ) / ((2 ^ (r - 1) : ℕ) : ℚ) < 1 / (y : ℚ) := by
    have hsum_gt : (1 : ℚ) / (2 ^ r : ℕ) + 1 / (2 ^ r : ℕ) < 1 / (y : ℚ) := by linarith
    have h2r_pos : (0 : ℚ) < ((2 ^ (r - 1) : ℕ) : ℚ) := by positivity
    calc (1 : ℚ) / ((2 ^ (r - 1) : ℕ) : ℚ)
        = (1 : ℚ) / (2 ^ r : ℕ) + 1 / (2 ^ r : ℕ) := by
          rw [hpow]; field_simp; ring
      _ < 1 / (y : ℚ) := hsum_gt
  have hy_lt : y < 2 ^ (r - 1) := by
    have hq := (one_div_lt_one_div (by positivity : (0 : ℚ) < ((2 ^ (r - 1) : ℕ) : ℚ))
      (Nat.cast_pos.mpr hsol.pos_right)).mp hgt
    exact_mod_cast hq
  omega

private lemma not_sol_twoColorClass_pos {r i : ℕ} (hir : i ≤ r - 1) (hi1 : 1 ≤ i)
    {x : Fin 2 → ℕ} {y : ℕ} (hx : ∀ j, x j ∈ twoColorClass r i) (hy : y ∈ twoColorClass r i)
    (hsol : Nat.IsUnitFractionSol 2 x y) : False := by
  have hne : i ≠ 0 := by omega
  simp only [twoColorClass, hne, ↓reduceIte, Set.mem_ofPred_eq] at hx hy
  have hsum := hsol.sum_eq
  rw [Fin.sum_univ_two] at hsum
  have hgap : 2 ^ i ≤ 2 ^ (i - 1) * 2 ^ r := by
    have h1 : 2 ^ i = 2 ^ 1 * 2 ^ (i - 1) := by
      rw [← pow_add, show 1 + (i - 1) = i by omega]
    have h2 : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith [show 0 < 2 ^ (i - 1) from by positivity]
  have not_both_small : ∀ (u v : ℕ),
      (2 ^ (i - 1) ≤ u ∧ u < 2 ^ i) → (2 ^ (i - 1) ≤ v ∧ v < 2 ^ i) →
      (1 : ℚ) / u + 1 / v = 1 / y → False := by
    intro u v hu hv heq
    have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu.1
    have hv_pos : 0 < v := lt_of_lt_of_le (by positivity) hv.1
    have huq : (1 : ℚ) / (2 ^ i : ℕ) < 1 / (u : ℚ) :=
      one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hu_pos) (Nat.cast_lt.mpr hu.2)
    have hvq : (1 : ℚ) / (2 ^ i : ℕ) < 1 / (v : ℚ) :=
      one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hv_pos) (Nat.cast_lt.mpr hv.2)
    have hpow : ((2 ^ i : ℕ) : ℚ) = 2 * ((2 ^ (i - 1) : ℕ) : ℚ) := by
      obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      exact_mod_cast pow_succ' 2 i'
    have hgt : (1 : ℚ) / ((2 ^ (i - 1) : ℕ) : ℚ) < 1 / (y : ℚ) := by
      have h1 : (1 : ℚ) / (2 ^ i : ℕ) + 1 / (2 ^ i : ℕ) < 1 / (y : ℚ) := by linarith
      have h2i_pos : (0 : ℚ) < ((2 ^ (i - 1) : ℕ) : ℚ) := by positivity
      calc (1 : ℚ) / ((2 ^ (i - 1) : ℕ) : ℚ)
          = (1 : ℚ) / (2 ^ i : ℕ) + 1 / (2 ^ i : ℕ) := by rw [hpow]; field_simp; ring
        _ < 1 / (y : ℚ) := h1
    have hy_lt : y < 2 ^ (i - 1) := by
      have hq := (one_div_lt_one_div (by positivity : (0 : ℚ) < ((2 ^ (i - 1) : ℕ) : ℚ))
        (Nat.cast_pos.mpr hsol.pos_right)).mp hgt
      exact_mod_cast hq
    rcases hy with hyS | hyL <;> omega
  have not_small_large : ∀ (b₁ b₂ : ℕ),
      (2 ^ (i - 1) * 2 ^ r ≤ b₁ ∧ b₁ < 2 ^ i * 2 ^ r) →
      (2 ^ (i - 1) ≤ b₂ ∧ b₂ < 2 ^ i) →
      (1 : ℚ) / b₁ + 1 / b₂ = 1 / y → False := by
    intro b₁ b₂ hb₁ hb₂ heq
    have hb₁_pos : 0 < b₁ := lt_of_lt_of_le (by positivity) hb₁.1
    have hb₂_pos : 0 < b₂ := lt_of_lt_of_le (by positivity) hb₂.1
    have hy_lt_b2 : y < b₂ := by
      have hpos₁ : (0 : ℚ) < (1 : ℚ) / (b₁ : ℚ) := by positivity
      have hlt_q : (1 : ℚ) / (b₂ : ℚ) < 1 / (y : ℚ) := by linarith
      have hq := (one_div_lt_one_div (Nat.cast_pos.mpr hb₂_pos)
        (Nat.cast_pos.mpr hsol.pos_right)).mp hlt_q
      exact_mod_cast hq
    have hyS : 2 ^ (i - 1) ≤ y ∧ y < 2 ^ i := by
      rcases hy with hyS | hyL
      · exact hyS
      · omega
    rcases eq_or_lt_of_le hi1 with rfl | hi2
    · simp at hyS hb₂
      omega
    · have h2i_ge4 : 4 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ i)
        simpa using this
      have hlow : (1 : ℚ) / (((2 ^ i - 2 : ℕ) : ℚ) * ((2 ^ i - 1 : ℕ) : ℚ)) ≤
          1 / (y : ℚ) - 1 / (b₂ : ℚ) := by
        have hstep := sub_inv_le_inv_sub_inv (s := 1) (t := 2 ^ i - 2) le_rfl hsol.pos_right
          hy_lt_b2 (by omega)
        have ht1 : 1 + (2 ^ i - 2) - 1 = 2 ^ i - 2 := by omega
        have ht2 : 1 + (2 ^ i - 2) = 2 ^ i - 1 := by omega
        rw [ht1, ht2] at hstep
        exact hstep
      have hhi : (1 : ℚ) / (y : ℚ) - 1 / (b₂ : ℚ) ≤ 1 / ((2 ^ (i - 1) * 2 ^ r : ℕ) : ℚ) := by
        have heq' : 1 / (y : ℚ) - 1 / (b₂ : ℚ) = 1 / (b₁ : ℚ) := by linarith
        rw [heq']
        exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by positivity)) (Nat.cast_le.mpr hb₁.1)
      have hprod_pos : (0 : ℚ) < ((2 ^ i - 2 : ℕ) : ℚ) * ((2 ^ i - 1 : ℕ) : ℚ) :=
        mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
      have hprod_le : ((2 ^ (i - 1) * 2 ^ r : ℕ) : ℚ) ≤
          ((2 ^ i - 2 : ℕ) : ℚ) * ((2 ^ i - 1 : ℕ) : ℚ) :=
        (one_div_le_one_div hprod_pos (Nat.cast_pos.mpr (by positivity))).mp (le_trans hlow hhi)
      have hprod_nat : 2 ^ (i - 1) * 2 ^ r ≤ (2 ^ i - 2) * (2 ^ i - 1) := by
        exact_mod_cast hprod_le
      have h_2i1 : 2 ^ i = 2 * 2 ^ (i - 1) := by
        obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        exact pow_succ' 2 i'
      have hprod_lt : (2 ^ i - 2) * (2 ^ i - 1) < 2 ^ (i - 1) * 2 ^ r :=
        calc (2 ^ i - 2) * (2 ^ i - 1)
            < 2 ^ i * 2 ^ i := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
          _ = 2 ^ (i - 1) * 2 ^ (i + 1) := by
              rw [← pow_add, ← pow_add, show i + i = (i - 1) + (i + 1) by omega]
          _ ≤ 2 ^ (i - 1) * 2 ^ r :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      omega
  rcases hx 0 with h0S | h0L <;> rcases hx 1 with h1S | h1L
  · exact not_both_small (x 0) (x 1) h0S h1S hsum
  · exact not_small_large (x 1) (x 0) h1L h0S (by linarith)
  · exact not_small_large (x 0) (x 1) h0L h1S hsum
  · have hq0 : (1 : ℚ) / (x 0 : ℚ) ≤ 1 / ((2 ^ (i - 1) * 2 ^ r : ℕ) : ℚ) :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr (by positivity)) (Nat.cast_le.mpr h0L.1)
    have hq1 : (1 : ℚ) / (x 1 : ℚ) ≤ 1 / ((2 ^ (i - 1) * 2 ^ r : ℕ) : ℚ) :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr (by positivity)) (Nat.cast_le.mpr h1L.1)
    have hle_y : (1 : ℚ) / (y : ℚ) ≤ 1 / ((2 ^ (i - 1) * 2 ^ (r - 1) : ℕ) : ℚ) := by
      have hpow_r : 2 ^ r = 2 * 2 ^ (r - 1) := by
        have h : r = (r - 1) + 1 := by omega
        conv_lhs => rw [h, pow_succ']
      have hmul_eq : 2 ^ (i - 1) * 2 ^ r = 2 * (2 ^ (i - 1) * 2 ^ (r - 1)) := by
        rw [hpow_r]; ring
      have hcast : ((2 ^ (i - 1) * 2 ^ r : ℕ) : ℚ) =
          2 * ((2 ^ (i - 1) * 2 ^ (r - 1) : ℕ) : ℚ) := by
        exact_mod_cast hmul_eq
      have h2sum : (1 : ℚ) / ((2 ^ (i - 1) * 2 ^ r : ℕ) : ℚ) +
          1 / ((2 ^ (i - 1) * 2 ^ r : ℕ) : ℚ) =
          1 / ((2 ^ (i - 1) * 2 ^ (r - 1) : ℕ) : ℚ) := by
        rw [hcast]
        linarith [show (1 : ℚ) / (2 * ((2 ^ (i - 1) * 2 ^ (r - 1) : ℕ) : ℚ)) +
            1 / (2 * ((2 ^ (i - 1) * 2 ^ (r - 1) : ℕ) : ℚ)) =
            1 / ((2 ^ (i - 1) * 2 ^ (r - 1) : ℕ) : ℚ) by ring]
      linarith
    have hy_ge : 2 ^ (i - 1) * 2 ^ (r - 1) ≤ y := by
      have hq := (one_div_le_one_div (Nat.cast_pos.mpr hsol.pos_right)
        (Nat.cast_pos.mpr (by positivity : 0 < 2 ^ (i - 1) * 2 ^ (r - 1)))).mp hle_y
      exact_mod_cast hq
    have hlt0_q : (1 : ℚ) / ((2 ^ i * 2 ^ r : ℕ) : ℚ) < 1 / (x 0 : ℚ) :=
      one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (hsol.pos_left 0)) (Nat.cast_lt.mpr h0L.2)
    have hlt1_q : (1 : ℚ) / ((2 ^ i * 2 ^ r : ℕ) : ℚ) < 1 / (x 1 : ℚ) :=
      one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (hsol.pos_left 1)) (Nat.cast_lt.mpr h1L.2)
    have hgt_y : (1 : ℚ) / ((2 ^ (i - 1) * 2 ^ r : ℕ) : ℚ) < 1 / (y : ℚ) := by
      have hpow_i : 2 ^ i = 2 * 2 ^ (i - 1) := by
        have h : i = (i - 1) + 1 := by omega
        conv_lhs => rw [h, pow_succ']
      have hmul_eq : 2 ^ i * 2 ^ r = 2 * (2 ^ (i - 1) * 2 ^ r) := by
        rw [hpow_i]; ring
      have hcast : ((2 ^ i * 2 ^ r : ℕ) : ℚ) =
          2 * ((2 ^ (i - 1) * 2 ^ r : ℕ) : ℚ) := by
        exact_mod_cast hmul_eq
      have h2sum : (1 : ℚ) / ((2 ^ i * 2 ^ r : ℕ) : ℚ) +
          1 / ((2 ^ i * 2 ^ r : ℕ) : ℚ) =
          1 / ((2 ^ (i - 1) * 2 ^ r : ℕ) : ℚ) := by
        rw [hcast]; ring
      linarith
    have hy_lt : y < 2 ^ (i - 1) * 2 ^ r := by
      have hq := (one_div_lt_one_div
        (Nat.cast_pos.mpr (by positivity : 0 < 2 ^ (i - 1) * 2 ^ r))
        (Nat.cast_pos.mpr hsol.pos_right)).mp hgt_y
      exact_mod_cast hq
    have h2i_le_mid : 2 ^ i ≤ 2 ^ (i - 1) * 2 ^ (r - 1) := by
      have h1 : 2 ^ i = 2 ^ (i - 1) * 2 ^ 1 := by
        rw [← pow_add, show (i - 1) + 1 = i by omega]
      rw [h1]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    rcases hy with hyS | hyL <;> omega

/-- The `r`-coloring `recipRado₂Coloring r hr` has no monochromatic solution to
`1 / x₁ + 1 / x₂ = 1 / y`. -/
theorem not_hasMonoUnitFractionSol_recipRado₂Coloring {r : ℕ} (hr : 1 ≤ r) :
    ¬ Nat.HasMonoUnitFractionSol r 2 (4 ^ r / 2 - 1) (recipRado₂Coloring r hr) := by
  have h4pow : 4 ^ r / 2 = 2 ^ (r - 1) * 2 ^ r := by
    have h1 : 4 ^ r = 2 ^ (2 * r) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have h2 : 2 * r = 1 + ((r - 1) + r) := by omega
    rw [h1, h2, pow_add, pow_one, Nat.mul_div_right _ (by omega), pow_add]
  refine Nat.not_hasMonoUnitFractionSol_of_color_classes (fun col ↦ twoColorClass r col.1) ?_ ?_
  · intro z
    have hz := Finset.mem_Icc.mp z.2
    have hlt : z.1 < 2 ^ (r - 1) * 2 ^ r := by omega
    rw [coe_recipRado₂Coloring]
    exact twoColorIndexAux_mem_class hz.1 hlt
  · intro col x y hx hy hsol
    rcases Nat.eq_zero_or_pos col.1 with h0 | hpos
    · rw [h0] at hx hy
      exact not_sol_twoColorClass_zero hr hx hy hsol
    · exact not_sol_twoColorClass_pos (by omega : col.1 ≤ r - 1) hpos hx hy hsol

/-- Exact divisibility `2 ∣ 4 ^ r` for `1 ≤ r`, ensuring `4 ^ r / 2` has zero remainder. -/
theorem two_dvd_four_pow {r : ℕ} (hr : 1 ≤ r) : 2 ∣ 4 ^ r := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  exact ⟨2 * 4 ^ r', by rw [pow_succ']; ring⟩

/-- Exponential lower bound `4^r / 2 ≤ f_r(2)` for all `1 ≤ r`. -/
theorem four_pow_div_two_le_recipRado_two {r : ℕ} (hr : 1 ≤ r) :
    4 ^ r / 2 ≤ Nat.recipRado r 2 := by
  have hpow_ge : 2 ≤ 4 ^ r := by
    have : 4 ^ 1 ≤ 4 ^ r := Nat.pow_le_pow_right (by omega) hr
    omega
  suffices hlt : 4 ^ r / 2 - 1 < Nat.recipRado r 2 by omega
  rw [Nat.lt_recipRado_iff (show 1 ≤ 2 by omega), Nat.isRecipRadoRamsey_iff]
  push Not
  intro _
  exact ⟨recipRado₂Coloring r hr, not_hasMonoUnitFractionSol_recipRado₂Coloring hr⟩

/-- Rational formulation `(4 : ℚ) ^ r / 2 ≤ f_r(2)` for all `1 ≤ r`. -/
theorem four_pow_div_two_le_recipRado_two_rat {r : ℕ} (hr : 1 ≤ r) :
    (4 : ℚ) ^ r / 2 ≤ (Nat.recipRado r 2 : ℚ) := by
  have hnat : 4 ^ r = 2 * (4 ^ r / 2) := (Nat.mul_div_cancel' (two_dvd_four_pow hr)).symm
  have hle : 4 ^ r ≤ 2 * Nat.recipRado r 2 := by
    have := Nat.mul_le_mul_left 2 (four_pow_div_two_le_recipRado_two hr)
    omega
  have hq : (4 : ℚ) ^ r ≤ 2 * (Nat.recipRado r 2 : ℚ) := by exact_mod_cast hle
  linarith

end CaseKEqTwo

end Papers.arxiv_2607_04373
