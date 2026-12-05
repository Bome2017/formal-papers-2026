module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Hofmann, Thomas F. Eibert,
   Francesco P. Andriulli, and Simon B. Adrian, "An Explicit Higher-Order Dual Basis for a
   Multiplicatively Calderón Preconditioned Electric Field Integral Equation",
   arXiv:2607.08848 (v1), https://arxiv.org/abs/2607.08848v1. Original paper copyright (c) 2026
   the authors, retained under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/);
   legal code and Section 5 disclaimer of warranties (work provided without warranties):
   https://creativecommons.org/licenses/by/4.0/legalcode. Modifications: mathematical
   statements, constructions, and proofs formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.CurrySchoenberg

/-!
# Non-Uniform Dual Knot Refinement and Greville-Site Alignment

Formalizes Section III.C of Hofmann, Eibert, Andriulli, and Adrian (`arXiv:2607.08848v1`, Eqs.
(26)–(33)) aligning the dual degree-`(p - 1)` Greville mesh with the primal degree-`p` Greville
mesh on `[0, 1]`:

1. **Uniform primal and refined open knot sequences**: `(p + 1)`-clamped uniform knots on `[0, 1]`
   for `N` primal and `2 * N - 1` refined basis functions, monotonicity, and `IsSimpleOpenKnot`.
2. **Unclipped linear knot shift**: antisymmetric $\mu(u) = 2u - 1$ on `(0, 1)` (Eqs. (26)–(27)),
   Greville shift formula (Eq. (28)), slope quotient `grevilleSlopeQuot` (Eqs. (29)–(30)) and
   closed form `grevilleSlopeClosed p N = (p - 1) / (4 * (N - p))`, unique solvability of Eq. (29),
   and exact interior Greville alignment across `p - 1 ≤ i ≤ N - p` (`p = 2, N = 5` benchmark).
3. **Boundary clipping and strict knot separation**: `p = 4, N = 10` knot-inversion witness,
   continuity and antisymmetry of $\mu_a$ for `0 < a ≤ 1 / 2` (`3 * p + 1 ≤ 2 * N`, Eqs. (31)–(33)),
   uniform span lower bound `((p + 1) / (2 * p)) * hbar ≤ kTilde (j + 1) - kTilde j`,
   `IsSimpleOpenKnot`, and preserved interior Greville alignment for `p ≤ i` with `i + 1 ≤ N - p`.
4. **Sign and small-`N` boundary analysis**: positivity `grevilleSlopeQuot 2 5 = 1 / 12 > 0` and
   strict mismatch growth under `Δ < 0`, `0 / 0` degeneracy and non-uniqueness at `N = 2 * p - 1`
   versus `grevilleSlopeClosed p (2 * p - 1) = 1 / 4`, and jump discontinuity of
   `clippedShiftMu (clipParam p N)` on `[0, 1]` when `2 * N < 3 * p + 1` (`p = 3, N = 4`).

## Main declarations
* `primalUniformKnot`, `refinedUniformKnot`, `isSimpleOpenKnot_primalUniformKnot`,
  `isSimpleOpenKnot_refinedUniformKnot`, `knotShiftMu`, `unclippedRefinedKnot`,
  `greville_unclippedRefinedKnot`
* `grevilleSlopeNum`, `grevilleSlopeDenom`, `grevilleSlopeQuot`, `grevilleSlopeClosed`,
  `grevilleSlopeQuot_eq_closed`, `grevilleSlopeQuot_pos`,
  `greville_eq_midpoint_unclippedRefinedKnot_iff`,
  `unclippedRefinedKnot_greville_midpoint_eq_closed`,
  `unclippedRefinedKnot_greville_midpoint_eq_quot`, `greville_alignment_two_five_witness`
* `unclippedRefinedKnot_four_ten_inversion`, `clipParam`, `clippedShiftMu`, `clippedRefinedKnot`,
  `continuous_clippedShiftMu`, `clipParam_pos_and_le_half_iff`, `clippedRefinedKnot_succ_sub_ge`,
  `strictMonoOn_clippedRefinedKnot`, `monotone_clippedRefinedKnot`,
  `isSimpleOpenKnot_clippedRefinedKnot`, `clippedRefinedKnot_greville_midpoint_eq`
* `grevilleSlopeQuot_two_five`, `greville_mismatch_two_five_gt_of_neg`,
  `greville_mismatch_gt_unshifted_of_neg`, `grevilleSlopeDenom_two_mul_sub_one`,
  `greville_eq_midpoint_two_mul_sub_one`, `continuousOn_clippedShiftMu_clipParam_iff`,
  `clippedShiftMu_three_four_jump`

## Source correspondence
`main.tex` (`arXiv:2607.08848v1`):
* Eqs. (26)–(30): `primalUniformKnot`, `refinedUniformKnot`, `knotShiftMu`,
  `unclippedRefinedKnot`, `greville_unclippedRefinedKnot`, `grevilleSlopeNum`,
  `grevilleSlopeDenom`, `grevilleSlopeQuot`, `grevilleSlopeClosed`, `grevilleSlopeQuot_eq_closed`,
  `greville_eq_midpoint_unclippedRefinedKnot_iff`,
  `unclippedRefinedKnot_greville_midpoint_eq_closed`.
* Eqs. (31)–(33): `clipParam`,
  `clippedShiftMu`, `clippedRefinedKnot`, `continuous_clippedShiftMu`,
  `clippedRefinedKnot_succ_sub_ge`, `clippedRefinedKnot_greville_midpoint_eq`.

## Formalization Notes

* Section III.C prose after Eq. (30) calls $\Delta_{p_u}$ negative because knots in `(0, 1 / 2)`
  shift toward `0`; in Eq. (27), $\mu(u) = 2u - 1$ already supplies the negative sign on
  `(0, 1 / 2)`, while Eq. (30) has negative numerator and denominator for `2 ≤ p` and `2 * p ≤ N`,
  giving `grevilleSlopeQuot p N = (p - 1) / (4 * (N - p)) > 0` (`1 / 12` for `p = 2, N = 5`; any
  `Δ < 0` strictly increases the Greville mismatch).
* Figs. 6–7 sweep $N \in \{p + 1, \dots, 75\}$, covering `p + 1 ≤ N ≤ 2 * p - 1`: at
  `N = 2 * p - 1` (`2 ≤ p`), Eq. (29) holds for every `Δ : ℝ` and Eq. (30) is `0 / 0` (with
  continuation `grevilleSlopeClosed p (2 * p - 1) = 1 / 4`); for `2 * N < 3 * p + 1` (e.g.
  `p = 3, N = 4`, `a = 3 / 4 > 1 / 2`), Eq. (32) has a jump discontinuity at `u = a`, so
  continuity of $\mu_a$ on `[0, 1]` holds iff `3 * p + 1 ≤ 2 * N`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2607_08848

/-! ### 1. Uniform Primal and Refined Open Knot Sequences -/

/-- Uniform `(p + 1)`-clamped open knot sequence on `[0, 1]` (`0`-indexed) for degree `p` and `N`
basis functions (`N - p` equal spans when `p + 1 ≤ N`). -/
noncomputable def primalUniformKnot (p N j : ℕ) : ℝ :=
  if j ≤ p then 0 else if N ≤ j then 1 else ((j - p : ℕ) : ℝ) / ((N - p : ℕ) : ℝ)
theorem primalUniformKnot_def (p N : ℕ) : primalUniformKnot p N = fun j ↦
    if j ≤ p then 0 else if N ≤ j then 1 else ((j - p : ℕ) : ℝ) / ((N - p : ℕ) : ℝ) := rfl
@[simp, grind =] theorem primalUniformKnot_apply (p N j : ℕ) : primalUniformKnot p N j =
    if j ≤ p then 0 else if N ≤ j then 1 else ((j - p : ℕ) : ℝ) / ((N - p : ℕ) : ℝ) := rfl
theorem primalUniformKnot_of_le {p N j : ℕ} (hj : j ≤ p) : primalUniformKnot p N j = 0 := by
  rw [primalUniformKnot_apply, ite_eq_left hj]
theorem primalUniformKnot_of_ge {p N j : ℕ} (hpN : p + 1 ≤ N) (hj : N ≤ j) :
    primalUniformKnot p N j = 1 := by
  rw [primalUniformKnot_apply, ite_eq_right (by omega), ite_eq_left hj]
theorem primalUniformKnot_of_mem_Icc {p N j : ℕ} (hpN : p + 1 ≤ N) (hj : j ∈ Set.Icc p N) :
    primalUniformKnot p N j = ((j - p : ℕ) : ℝ) / ((N - p : ℕ) : ℝ) := by
  rcases Set.mem_Icc.mp hj with ⟨hj1, hj2⟩; rw [primalUniformKnot_apply]; split_ifs with h1 h2
  · simp [le_antisymm h1 hj1]
  · rw [le_antisymm hj2 h2, div_self (Nat.cast_ne_zero.mpr (by omega))]
  · rfl
/-- Agreement of `primalUniformKnot p N` with `BSpline.clampedUniformKnot (N - 1) p 0 1`. -/
theorem primalUniformKnot_eq_clampedUniformKnot {p N : ℕ} (hpN : p + 1 ≤ N) (j : ℕ) :
    primalUniformKnot p N j = BSpline.clampedUniformKnot (N - 1) p 0 1 j := by
  rw [primalUniformKnot_apply, BSpline.clampedUniformKnot_def,
    show N - 1 + 1 = N by omega, show N - 1 - p + 1 = N - p by omega]; split_ifs <;> ring
/-- Unconditional monotonicity of `primalUniformKnot p N` on `ℕ`. -/
theorem monotone_primalUniformKnot (p N : ℕ) : Monotone (primalUniformKnot p N) :=
  monotone_nat_of_le_succ fun j ↦ by
    simp only [primalUniformKnot_apply]; split_ifs
    · exact le_rfl
    · exact zero_le_one
    · positivity
    · omega
    · exact le_rfl
    · omega
    · omega
    · exact (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr (by omega))
    · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)
/-- Every knot of `primalUniformKnot p N` lies in `Set.Icc 0 1`. -/
theorem primalUniformKnot_mem_Icc (p N j : ℕ) : primalUniformKnot p N j ∈ Set.Icc 0 1 := by
  refine ⟨by simpa [primalUniformKnot_of_le (Nat.zero_le p)] using
    monotone_primalUniformKnot p N (Nat.zero_le j), ?_⟩
  rw [primalUniformKnot_apply]; split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr (by omega))
/-- Strict monotonicity of `primalUniformKnot p N` on `Set.Icc p N` when `p + 1 ≤ N`. -/
theorem strictMonoOn_primalUniformKnot {p N : ℕ} (hpN : p + 1 ≤ N) :
    StrictMonoOn (primalUniformKnot p N) (Set.Icc p N) := fun _ hi _ hj hij ↦ by
  rw [primalUniformKnot_of_mem_Icc hpN hi, primalUniformKnot_of_mem_Icc hpN hj]
  exact div_lt_div_of_pos_right
    (Nat.cast_lt.mpr (by have := hi.1; omega)) (Nat.cast_pos.mpr (by omega))
/-- `primalUniformKnot p N` is a simple open `(p + 1)`-clamped knot sequence on `[0, 1]`. -/
theorem isSimpleOpenKnot_primalUniformKnot {p N : ℕ} (hpN : p + 1 ≤ N) :
    BSpline.IsSimpleOpenKnot (primalUniformKnot p N) p (N + p + 1) 0 1 := by
  rw [BSpline.isSimpleOpenKnot_iff, show N + p + 1 - p - 1 = N by omega]
  exact ⟨by omega, zero_lt_one, monotone_primalUniformKnot p N, fun _ ↦ primalUniformKnot_of_le,
    strictMonoOn_primalUniformKnot hpN, fun _ ↦ primalUniformKnot_of_ge hpN⟩

/-- Uniformly refined open knot sequence on `[0, 1]` (`0`-indexed) with `2 * N - 1` basis functions
and `2 * N - 1 - p` uniform spans. -/
noncomputable def refinedUniformKnot (p N j : ℕ) : ℝ := primalUniformKnot p (2 * N - 1) j
theorem refinedUniformKnot_def (p N : ℕ) :
    refinedUniformKnot p N = primalUniformKnot p (2 * N - 1) := rfl
@[simp, grind =] theorem refinedUniformKnot_apply (p N j : ℕ) :
    refinedUniformKnot p N j = primalUniformKnot p (2 * N - 1) j := rfl
theorem refinedUniformKnot_of_le {p N j : ℕ} (hj : j ≤ p) : refinedUniformKnot p N j = 0 :=
  primalUniformKnot_of_le hj
theorem refinedUniformKnot_of_ge {p N j : ℕ} (hpN : p + 1 ≤ N) (hj : 2 * N - 1 ≤ j) :
    refinedUniformKnot p N j = 1 := primalUniformKnot_of_ge (by omega) hj
theorem refinedUniformKnot_of_mem_Icc {p N j : ℕ} (hpN : p + 1 ≤ 2 * N - 1)
    (hj : j ∈ Set.Icc p (2 * N - 1)) :
    refinedUniformKnot p N j = ((j - p : ℕ) : ℝ) / ((2 * N - 1 - p : ℕ) : ℝ) :=
  primalUniformKnot_of_mem_Icc hpN hj
theorem refinedUniformKnot_mem_Ioo {p N j : ℕ} (hj1 : p < j) (hj2 : j < 2 * N - 1) :
    refinedUniformKnot p N j ∈ Set.Ioo 0 1 := by
  rw [refinedUniformKnot_of_mem_Icc (by omega) ⟨hj1.le, hj2.le⟩]
  have hden : (0 : ℝ) < ((2 * N - 1 - p : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨div_pos (Nat.cast_pos.mpr (by omega)) hden,
    (div_lt_one hden).mpr (Nat.cast_lt.mpr (by omega))⟩
/-- Unconditional monotonicity of `refinedUniformKnot p N` on `ℕ`. -/
theorem monotone_refinedUniformKnot (p N : ℕ) : Monotone (refinedUniformKnot p N) :=
  monotone_primalUniformKnot p (2 * N - 1)
/-- `refinedUniformKnot p N` is a simple open `(p + 1)`-clamped knot sequence on `[0, 1]`. -/
theorem isSimpleOpenKnot_refinedUniformKnot {p N : ℕ} (hpN : p + 1 ≤ N) :
    BSpline.IsSimpleOpenKnot (refinedUniformKnot p N) p (2 * N + p) 0 1 := by
  rw [refinedUniformKnot_def, show 2 * N + p = (2 * N - 1) + p + 1 by omega]
  exact isSimpleOpenKnot_primalUniformKnot (by omega)

/-! ### 2. Linear Shift Function and Unclipped Refined Knots -/

/-- Unclipped piecewise-linear knot-shift function $\mu(u)$, equal to `2 * u - 1` on `(0, 1)` and
`0` outside `(0, 1)`. -/
noncomputable def knotShiftMu (u : ℝ) : ℝ := if 0 < u ∧ u < 1 then 2 * u - 1 else 0
theorem knotShiftMu_def (u : ℝ) : knotShiftMu u = if 0 < u ∧ u < 1 then 2 * u - 1 else 0 := rfl
@[simp, grind =] theorem knotShiftMu_zero : knotShiftMu 0 = 0 := by rw [knotShiftMu_def]; simp
@[simp, grind =] theorem knotShiftMu_one : knotShiftMu 1 = 0 := by rw [knotShiftMu_def]; simp
@[simp, grind =] theorem knotShiftMu_half : knotShiftMu (2⁻¹ : ℝ) = 0 := by
  rw [knotShiftMu_def]; norm_num
theorem knotShiftMu_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo 0 1) : knotShiftMu u = 2 * u - 1 := by
  rw [knotShiftMu_def, ite_eq_left (Set.mem_Ioo.mp hu)]
theorem knotShiftMu_of_le_zero {u : ℝ} (hu : u ≤ 0) : knotShiftMu u = 0 := by
  rw [knotShiftMu_def, ite_eq_right fun h ↦ not_lt_of_ge hu h.1]
theorem knotShiftMu_of_one_le {u : ℝ} (hu : 1 ≤ u) : knotShiftMu u = 0 := by
  rw [knotShiftMu_def, ite_eq_right fun h ↦ not_lt_of_ge hu h.2]
/-- Antisymmetry `knotShiftMu (1 - u) = -knotShiftMu u` around `u = 1 / 2` for all `u : ℝ`. -/
theorem knotShiftMu_one_sub (u : ℝ) : knotShiftMu (1 - u) = -knotShiftMu u := by
  rw [knotShiftMu_def, knotShiftMu_def]; by_cases hu : 0 < u ∧ u < 1
  · rw [ite_eq_left ⟨by linarith [hu.2], by linarith [hu.1]⟩, ite_eq_left hu]; ring
  · rw [ite_eq_right fun h ↦ hu ⟨by linarith [h.2], by linarith [h.1]⟩, ite_eq_right hu, neg_zero]
/-- Strict negativity `knotShiftMu u < 0` on `Set.Ioo 0 (1 / 2)`. -/
theorem knotShiftMu_neg_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo 0 (1 / 2)) : knotShiftMu u < 0 := by
  rw [knotShiftMu_of_mem_Ioo ⟨hu.1, by linarith [hu.2]⟩]; linarith [hu.2]
/-- Strict positivity `0 < knotShiftMu u` on `Set.Ioo (1 / 2) 1`. -/
theorem knotShiftMu_pos_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (1 / 2) 1) : 0 < knotShiftMu u := by
  rw [knotShiftMu_of_mem_Ioo ⟨by linarith [hu.1], hu.2⟩]; linarith [hu.1]

/-- Unclipped shifted refined knot sequence $\check{u}_j = \bar{u}_j + \Delta \mu(\bar{u}_j)$. -/
noncomputable def unclippedRefinedKnot (p N : ℕ) (Δ : ℝ) (j : ℕ) : ℝ :=
  refinedUniformKnot p N j + Δ * knotShiftMu (refinedUniformKnot p N j)
theorem unclippedRefinedKnot_def (p N : ℕ) (Δ : ℝ) : unclippedRefinedKnot p N Δ =
    fun j ↦ refinedUniformKnot p N j + Δ * knotShiftMu (refinedUniformKnot p N j) := rfl
@[simp, grind =] theorem unclippedRefinedKnot_apply (p N : ℕ) (Δ : ℝ) (j : ℕ) :
    unclippedRefinedKnot p N Δ j =
      refinedUniformKnot p N j + Δ * knotShiftMu (refinedUniformKnot p N j) := rfl
@[simp, grind =] theorem unclippedRefinedKnot_zero_slope (p N : ℕ) :
    unclippedRefinedKnot p N 0 = refinedUniformKnot p N := by ext j; simp
theorem unclippedRefinedKnot_of_le {p N : ℕ} (Δ : ℝ) {j : ℕ} (hj : j ≤ p) :
    unclippedRefinedKnot p N Δ j = 0 := by
  rw [unclippedRefinedKnot_apply, refinedUniformKnot_of_le hj, knotShiftMu_zero, mul_zero, add_zero]
theorem unclippedRefinedKnot_of_ge {p N : ℕ} (hpN : p + 1 ≤ N) (Δ : ℝ) {j : ℕ}
    (hj : 2 * N - 1 ≤ j) : unclippedRefinedKnot p N Δ j = 1 := by
  rw [unclippedRefinedKnot_apply, refinedUniformKnot_of_ge hpN hj, knotShiftMu_one, mul_zero,
    add_zero]
/-- **Refined Greville-site shift formula**: for `2 ≤ p`, shifting `refinedUniformKnot p N` along
`knotShiftMu` shifts degree-`(p - 1)` Greville sites by the knot average of `knotShiftMu`. -/
theorem greville_unclippedRefinedKnot {p : ℕ} (hp : 2 ≤ p) (N : ℕ) (Δ : ℝ) (i : ℕ) :
    BSpline.greville (unclippedRefinedKnot p N Δ) (p - 1) i =
      BSpline.greville (refinedUniformKnot p N) (p - 1) i + (Δ / ((p - 1 : ℕ) : ℝ)) *
        ∑ j ∈ Finset.Icc 1 (p - 1), knotShiftMu (refinedUniformKnot p N (i + j)) :=
  BSpline.greville_add_mul (refinedUniformKnot p N) knotShiftMu Δ (by omega) i

/-! ### 3. Greville Matching Equation, Slope Quotient, and Interior Alignment -/

private lemma cast_two_mul_sub_one_sub {p N : ℕ} (hp : p ≤ 2 * N - 1) (hN : 1 ≤ N) :
    (((2 * N - 1 - p : ℕ) : ℝ)) = 2 * (N : ℝ) - 1 - (p : ℝ) := by
  rw [Nat.cast_sub hp, Nat.cast_sub (by omega : 1 ≤ 2 * N)]; push_cast; rfl
private lemma sub_cast_ne_zero {p N : ℕ} (h : p < N) : (N : ℝ) - (p : ℝ) ≠ 0 :=
  sub_ne_zero.mpr (by exact_mod_cast h.ne')
private lemma two_mul_sub_one_sub_ne_zero {p N : ℕ} (h : p + 1 ≤ 2 * N - 1) :
    2 * (N : ℝ) - 1 - (p : ℝ) ≠ 0 := by
  rw [← cast_two_mul_sub_one_sub (by omega) (by omega)]; exact Nat.cast_ne_zero.mpr (by omega)
private lemma nat_div_le_nat_div {a b d : ℕ} (h : a ≤ b) :
    (a : ℝ) / (d : ℝ) ≤ (b : ℝ) / (d : ℝ) :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg d)
private lemma sum_Icc_cast (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, (j : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]; push_cast; ring
private lemma sum_Icc_affine_sub_div {m base p denom : ℕ} (hm : 1 ≤ m) (hbase : p ≤ base + 1)
    (k : ℕ → ℝ) (hk : ∀ j ∈ Finset.Icc 1 m,
      k (base + j) = ((base + j - p : ℕ) : ℝ) / (denom : ℝ)) :
    (∑ j ∈ Finset.Icc 1 m, k (base + j)) / (m : ℝ) =
      (2 * (base : ℝ) - 2 * (p : ℝ) + (m : ℝ) + 1) / (2 * (denom : ℝ)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcongr : ∑ j ∈ Finset.Icc 1 m, k (base + j) =
      (∑ j ∈ Finset.Icc 1 m, ((base : ℝ) - (p : ℝ) + (j : ℝ))) / (denom : ℝ) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hk j hj, Nat.cast_sub (by have := (Finset.mem_Icc.mp hj).1; omega), Nat.cast_add]; ring
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, sum_Icc_cast]; field_simp [hm_ne]; ring

/-- Closed form for interior primal Greville abscissae (`1 ≤ p`, `p - 1 ≤ i ≤ N - p`). -/
theorem greville_primalUniformKnot_interior {p N i : ℕ} (hp : 1 ≤ p) (hpN : p + 1 ≤ N)
    (hi1 : p - 1 ≤ i) (hi2 : i ≤ N - p) :
    BSpline.greville (primalUniformKnot p N) p i =
      (2 * (i : ℝ) - (p : ℝ) + 1) / (2 * ((N - p : ℕ) : ℝ)) := by
  rw [BSpline.greville_of_pos _ (by omega : 0 < p),
    sum_Icc_affine_sub_div hp (by omega) (primalUniformKnot p N) fun j hj ↦
      primalUniformKnot_of_mem_Icc hpN
        ⟨by have := (Finset.mem_Icc.mp hj).1; omega, by have := (Finset.mem_Icc.mp hj).2; omega⟩]
  ring
/-- Closed form for interior refined Greville abscissae of degree `p - 1` (`2 ≤ p`,
`p - 1 ≤ k`, `k + p - 1 ≤ 2 * N - 1`). -/
theorem greville_refinedUniformKnot_interior {p N k : ℕ} (hp : 2 ≤ p) (hk1 : p - 1 ≤ k)
    (hk2 : k + p - 1 ≤ 2 * N - 1) :
    BSpline.greville (refinedUniformKnot p N) (p - 1) k =
      (2 * (k : ℝ) - (p : ℝ)) / (2 * ((2 * N - 1 - p : ℕ) : ℝ)) := by
  rw [BSpline.greville_of_pos _ (by omega : 0 < p - 1),
    sum_Icc_affine_sub_div (by omega : 1 ≤ p - 1) (by omega) (refinedUniformKnot p N) fun j hj ↦
      refinedUniformKnot_of_mem_Icc (by omega)
        ⟨by have := (Finset.mem_Icc.mp hj).1; omega, by have := (Finset.mem_Icc.mp hj).2; omega⟩,
    Nat.cast_sub (by omega : 1 ≤ p)]; ring
private lemma avg_knotShiftMu_refinedUniformKnot {p N k : ℕ} (hp : 2 ≤ p) (hk1 : p ≤ k)
    (hk2 : k + p ≤ 2 * N - 1) :
    (((p - 1 : ℕ) : ℝ))⁻¹ *
        ∑ j ∈ Finset.Icc 1 (p - 1), knotShiftMu (refinedUniformKnot p N (k + j)) =
      2 * BSpline.greville (refinedUniformKnot p N) (p - 1) k - 1 := by
  have hp1_ne : (((p - 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ j ∈ Finset.Icc 1 (p - 1), knotShiftMu (refinedUniformKnot p N (k + j)) =
      2 * (∑ j ∈ Finset.Icc 1 (p - 1), refinedUniformKnot p N (k + j)) - ((p - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl fun j hj ↦ knotShiftMu_of_mem_Ioo
      (refinedUniformKnot_mem_Ioo (by have := (Finset.mem_Icc.mp hj).1; omega)
        (by have := (Finset.mem_Icc.mp hj).2; omega)),
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  rw [hsum, BSpline.greville_of_pos _ (by omega : 0 < p - 1)]; field_simp [hp1_ne]

/-- Numerator $2\gamma_{p_u}^u - \bar{\gamma}_{2p_u - 1}^u - \bar{\gamma}_{2p_u}^u$ (`0`-indexed:
indices `p - 1`, `2 * p - 2`, and `2 * p - 1`) of the Greville-matching slope quotient. -/
noncomputable def grevilleSlopeNum (p N : ℕ) : ℝ :=
  2 * BSpline.greville (primalUniformKnot p N) p (p - 1) -
    BSpline.greville (refinedUniformKnot p N) (p - 1) (2 * p - 2) -
    BSpline.greville (refinedUniformKnot p N) (p - 1) (2 * p - 1)
theorem grevilleSlopeNum_def (p N : ℕ) : grevilleSlopeNum p N =
    2 * BSpline.greville (primalUniformKnot p N) p (p - 1) -
      BSpline.greville (refinedUniformKnot p N) (p - 1) (2 * p - 2) -
      BSpline.greville (refinedUniformKnot p N) (p - 1) (2 * p - 1) := rfl
/-- Denominator $(p_u - 1)^{-1} \sum_{j=1}^{p_u - 1} [\mu(\bar{u}_{2p_u - 1 + j}) +
\mu(\bar{u}_{2p_u + j})]$ (`0`-indexed: `2 * p - 2 + j` and `2 * p - 1 + j`) of Eq. (30). -/
noncomputable def grevilleSlopeDenom (p N : ℕ) : ℝ :=
  (((p - 1 : ℕ) : ℝ))⁻¹ * ∑ j ∈ Finset.Icc 1 (p - 1),
    (knotShiftMu (refinedUniformKnot p N (2 * p - 2 + j)) +
      knotShiftMu (refinedUniformKnot p N (2 * p - 1 + j)))
theorem grevilleSlopeDenom_def (p N : ℕ) : grevilleSlopeDenom p N =
    (((p - 1 : ℕ) : ℝ))⁻¹ * ∑ j ∈ Finset.Icc 1 (p - 1),
      (knotShiftMu (refinedUniformKnot p N (2 * p - 2 + j)) +
        knotShiftMu (refinedUniformKnot p N (2 * p - 1 + j))) := rfl
/-- Greville-matching slope quotient `grevilleSlopeNum p N / grevilleSlopeDenom p N`. -/
noncomputable def grevilleSlopeQuot (p N : ℕ) : ℝ := grevilleSlopeNum p N / grevilleSlopeDenom p N
theorem grevilleSlopeQuot_def (p N : ℕ) :
    grevilleSlopeQuot p N = grevilleSlopeNum p N / grevilleSlopeDenom p N := rfl
/-- Simplified positive rational formula `(p - 1) / (4 * (N - p))` for $\Delta_{p_u}$. -/
noncomputable def grevilleSlopeClosed (p N : ℕ) : ℝ := ((p - 1 : ℕ) : ℝ) / (4 * ((N - p : ℕ) : ℝ))
theorem grevilleSlopeClosed_def (p N : ℕ) :
    grevilleSlopeClosed p N = ((p - 1 : ℕ) : ℝ) / (4 * ((N - p : ℕ) : ℝ)) := rfl

theorem grevilleSlopeNum_eq {p N : ℕ} (hp : 2 ≤ p) (hN : 2 * p - 1 ≤ N) :
    grevilleSlopeNum p N = ((p - 1 : ℕ) : ℝ) * (2 * (p : ℝ) - 1 - (N : ℝ)) /
      (((N - p : ℕ) : ℝ) * ((2 * N - 1 - p : ℕ) : ℝ)) := by
  rw [grevilleSlopeNum_def,
    greville_primalUniformKnot_interior (by omega) (by omega) le_rfl (by omega),
    greville_refinedUniformKnot_interior hp (by omega) (by omega),
    greville_refinedUniformKnot_interior hp (by omega) (by omega),
    Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 2 ≤ 2 * p),
    Nat.cast_sub (by omega : 1 ≤ 2 * p), Nat.cast_sub (by omega : p ≤ N),
    cast_two_mul_sub_one_sub (by omega) (by omega)]
  push_cast; field_simp [sub_cast_ne_zero (by omega : p < N),
    two_mul_sub_one_sub_ne_zero (by omega : p + 1 ≤ 2 * N - 1)]; ring
theorem grevilleSlopeDenom_eq {p N : ℕ} (hp : 2 ≤ p) (hN : 2 * p - 1 ≤ N) :
    grevilleSlopeDenom p N = 4 * (2 * (p : ℝ) - 1 - (N : ℝ)) / ((2 * N - 1 - p : ℕ) : ℝ) := by
  rw [grevilleSlopeDenom_def, Finset.sum_add_distrib, mul_add,
    avg_knotShiftMu_refinedUniformKnot hp (by omega) (by omega),
    avg_knotShiftMu_refinedUniformKnot hp (by omega) (by omega),
    greville_refinedUniformKnot_interior hp (by omega) (by omega),
    greville_refinedUniformKnot_interior hp (by omega) (by omega),
    Nat.cast_sub (by omega : 2 ≤ 2 * p), Nat.cast_sub (by omega : 1 ≤ 2 * p),
    cast_two_mul_sub_one_sub (by omega) (by omega)]
  push_cast; field_simp [two_mul_sub_one_sub_ne_zero (by omega : p + 1 ≤ 2 * N - 1)]; ring

/-- Strict negativity `grevilleSlopeDenom p N < 0` for all `2 ≤ p` and `2 * p ≤ N`. -/
theorem grevilleSlopeDenom_neg {p N : ℕ} (hp : 2 ≤ p) (hN : 2 * p ≤ N) :
    grevilleSlopeDenom p N < 0 := by
  rw [grevilleSlopeDenom_eq hp (by omega)]
  have hle : 2 * (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact div_neg_of_neg_of_pos (by linarith) (Nat.cast_pos.mpr (by omega))
/-- Strict negativity `grevilleSlopeNum p N < 0` for all `2 ≤ p` and `2 * p ≤ N`. -/
theorem grevilleSlopeNum_neg {p N : ℕ} (hp : 2 ≤ p) (hN : 2 * p ≤ N) :
    grevilleSlopeNum p N < 0 := by
  rw [grevilleSlopeNum_eq hp (by omega)]
  have hp1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : 2 * (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp1 (by linarith))
    (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
/-- **Closed-form slope evaluation**: for all `2 ≤ p` and `2 * p ≤ N`,
`grevilleSlopeQuot p N = grevilleSlopeClosed p N = (p - 1) / (4 * (N - p))`. -/
theorem grevilleSlopeQuot_eq_closed {p N : ℕ} (hp : 2 ≤ p) (hN : 2 * p ≤ N) :
    grevilleSlopeQuot p N = grevilleSlopeClosed p N := by
  rw [grevilleSlopeQuot_def, grevilleSlopeNum_eq hp (by omega),
    grevilleSlopeDenom_eq hp (by omega), grevilleSlopeClosed_def]
  have hd1 : (((N - p : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd2 : (((2 * N - 1 - p : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hle : 2 * (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  field_simp [hd1, hd2, (by linarith : 2 * (p : ℝ) - 1 - (N : ℝ) ≠ 0)]
theorem grevilleSlopeClosed_pos {p N : ℕ} (hp : 2 ≤ p) (hpN : p + 1 ≤ N) :
    0 < grevilleSlopeClosed p N := by
  rw [grevilleSlopeClosed_def]
  exact div_pos (Nat.cast_pos.mpr (by omega)) (mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega)))
/-- Strict positivity `0 < grevilleSlopeQuot p N` for all `2 ≤ p` and `2 * p ≤ N`. -/
theorem grevilleSlopeQuot_pos {p N : ℕ} (hp : 2 ≤ p) (hN : 2 * p ≤ N) :
    0 < grevilleSlopeQuot p N :=
  grevilleSlopeQuot_eq_closed hp hN ▸ grevilleSlopeClosed_pos hp (by omega)

/-- Exact interior Greville midpoint-error identity for any slope `Δ : ℝ` (`2 ≤ p`,
`p - 1 ≤ i ≤ N - p`). -/
theorem unclippedRefinedKnot_greville_midpoint_sub {p N i : ℕ} (hp : 2 ≤ p) (hi1 : p - 1 ≤ i)
    (hi2 : i ≤ N - p) (Δ : ℝ) :
    (BSpline.greville (unclippedRefinedKnot p N Δ) (p - 1) (2 * i) +
        BSpline.greville (unclippedRefinedKnot p N Δ) (p - 1) (2 * i + 1)) / 2 -
      BSpline.greville (primalUniformKnot p N) p i =
      (2 * (2 * (i : ℝ) + 1 - (N : ℝ)) / ((2 * N - 1 - p : ℕ) : ℝ)) *
        (Δ - grevilleSlopeClosed p N) := by
  have hshift (k : ℕ) (hk1 : p ≤ k) (hk2 : k + p ≤ 2 * N - 1) :
      (Δ / ((p - 1 : ℕ) : ℝ)) *
        ∑ j ∈ Finset.Icc 1 (p - 1), knotShiftMu (refinedUniformKnot p N (k + j)) =
      Δ * (2 * BSpline.greville (refinedUniformKnot p N) (p - 1) k - 1) := by
    rw [div_eq_mul_inv, mul_assoc, avg_knotShiftMu_refinedUniformKnot hp hk1 hk2]
  rw [greville_unclippedRefinedKnot hp N Δ (2 * i),
    greville_unclippedRefinedKnot hp N Δ (2 * i + 1),
    hshift (2 * i) (by omega) (by omega), hshift (2 * i + 1) (by omega) (by omega),
    greville_refinedUniformKnot_interior hp (by omega) (by omega),
    greville_refinedUniformKnot_interior hp (by omega) (by omega),
    greville_primalUniformKnot_interior (by omega) (by omega) hi1 hi2,
    grevilleSlopeClosed_def, Nat.cast_sub (by omega : p ≤ N),
    cast_two_mul_sub_one_sub (by omega) (by omega), Nat.cast_sub (by omega : 1 ≤ p)]
  push_cast; field_simp [sub_cast_ne_zero (by omega : p < N),
    two_mul_sub_one_sub_ne_zero (by omega : p + 1 ≤ 2 * N - 1)]; ring

/-- **Unique solvability of the Greville matching equation**: for `2 ≤ p` and `2 * p ≤ N`, the
`p`-th primal Greville site equals the midpoint of the `(2 * p - 1)`-th and `(2 * p)`-th unclipped
refined Greville sites iff `Δ = grevilleSlopeQuot p N`. -/
theorem greville_eq_midpoint_unclippedRefinedKnot_iff {p N : ℕ} (hp : 2 ≤ p) (hN : 2 * p ≤ N)
    (Δ : ℝ) :
    BSpline.greville (primalUniformKnot p N) p (p - 1) =
      (BSpline.greville (unclippedRefinedKnot p N Δ) (p - 1) (2 * p - 2) +
          BSpline.greville (unclippedRefinedKnot p N Δ) (p - 1) (2 * p - 1)) / 2 ↔
      Δ = grevilleSlopeQuot p N := by
  have hid := unclippedRefinedKnot_greville_midpoint_sub hp (N := N) (i := p - 1) le_rfl
    (by omega) Δ
  rw [show 2 * (p - 1) = 2 * p - 2 by omega, show 2 * p - 2 + 1 = 2 * p - 1 by omega,
    Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, ← grevilleSlopeQuot_eq_closed hp hN] at hid
  have hpref_ne : 2 * (2 * ((p : ℝ) - 1) + 1 - (N : ℝ)) / ((2 * N - 1 - p : ℕ) : ℝ) ≠ 0 := by
    refine div_ne_zero ?_ (Nat.cast_ne_zero.mpr (by omega))
    have : 2 * (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  refine ⟨fun hEq ↦ sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left hpref_ne), ?_⟩
  rintro rfl; linarith [show (2 * (2 * ((p : ℝ) - 1) + 1 - (N : ℝ)) / ((2 * N - 1 - p : ℕ) : ℝ)) *
      (grevilleSlopeQuot p N - grevilleSlopeQuot p N) = 0 by ring]

/-- **Exact interior Greville-site alignment** (closed-form slope): for all `2 ≤ p`, `2 * p ≤ N`,
and `p - 1 ≤ i ≤ N - p`, the unclipped dual Greville midpoint `(2 * i, 2 * i + 1)` matches the
primal Greville abscissa `i`. -/
theorem unclippedRefinedKnot_greville_midpoint_eq_closed {p N i : ℕ} (hp : 2 ≤ p)
    (_hN : 2 * p ≤ N) (hi1 : p - 1 ≤ i) (hi2 : i ≤ N - p) :
    (BSpline.greville (unclippedRefinedKnot p N (grevilleSlopeClosed p N)) (p - 1) (2 * i) +
        BSpline.greville (unclippedRefinedKnot p N (grevilleSlopeClosed p N))
          (p - 1) (2 * i + 1)) / 2 = BSpline.greville (primalUniformKnot p N) p i := by
  have hid := unclippedRefinedKnot_greville_midpoint_sub hp hi1 hi2 (grevilleSlopeClosed p N)
  linarith [show (2 * (2 * (i : ℝ) + 1 - (N : ℝ)) / ((2 * N - 1 - p : ℕ) : ℝ)) *
      (grevilleSlopeClosed p N - grevilleSlopeClosed p N) = 0 by ring]
/-- **Exact interior Greville-site alignment** (`grevilleSlopeQuot` form) across `p - 1 ≤ i ≤ N - p`
for all `2 ≤ p` and `2 * p ≤ N`. -/
theorem unclippedRefinedKnot_greville_midpoint_eq_quot {p N i : ℕ} (hp : 2 ≤ p)
    (hN : 2 * p ≤ N) (hi1 : p - 1 ≤ i) (hi2 : i ≤ N - p) :
    (BSpline.greville (unclippedRefinedKnot p N (grevilleSlopeQuot p N)) (p - 1) (2 * i) +
        BSpline.greville (unclippedRefinedKnot p N (grevilleSlopeQuot p N))
          (p - 1) (2 * i + 1)) / 2 = BSpline.greville (primalUniformKnot p N) p i :=
  grevilleSlopeQuot_eq_closed hp hN ▸ unclippedRefinedKnot_greville_midpoint_eq_closed hp hN hi1 hi2

/-- **Canonical `p = 2, N = 5` Greville-alignment benchmark**: `grevilleSlopeQuot 2 5 = 1 / 12`,
and at `i = 1, 2, 3` (`1`-based `2, 3, 4`) both primal sites and dual midpoints equal `1 / 6`,
`1 / 2`, `5 / 6`. -/
theorem greville_alignment_two_five_witness :
    grevilleSlopeQuot 2 5 = 1 / 12 ∧ BSpline.greville (primalUniformKnot 2 5) 2 1 = 1 / 6 ∧
      BSpline.greville (primalUniformKnot 2 5) 2 2 = 1 / 2 ∧
      BSpline.greville (primalUniformKnot 2 5) 2 3 = 5 / 6 ∧
      (BSpline.greville (unclippedRefinedKnot 2 5 (grevilleSlopeQuot 2 5)) 1 2 +
          BSpline.greville (unclippedRefinedKnot 2 5 (grevilleSlopeQuot 2 5)) 1 3) / 2 = 1 / 6 ∧
      (BSpline.greville (unclippedRefinedKnot 2 5 (grevilleSlopeQuot 2 5)) 1 4 +
          BSpline.greville (unclippedRefinedKnot 2 5 (grevilleSlopeQuot 2 5)) 1 5) / 2 = 1 / 2 ∧
      (BSpline.greville (unclippedRefinedKnot 2 5 (grevilleSlopeQuot 2 5)) 1 6 +
          BSpline.greville (unclippedRefinedKnot 2 5 (grevilleSlopeQuot 2 5)) 1 7) / 2 = 5 / 6 := by
  have hp (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 3) :
      BSpline.greville (primalUniformKnot 2 5) 2 i = (2 * (i : ℝ) - 1) / 6 := by
    rw [greville_primalUniformKnot_interior (by decide) (by decide) h1 h2]; norm_num; ring
  have hp1 : BSpline.greville (primalUniformKnot 2 5) 2 1 = 1 / 6 := by
    rw [hp 1 (by decide) (by decide)]; norm_num
  have hp2 : BSpline.greville (primalUniformKnot 2 5) 2 2 = 1 / 2 := by
    rw [hp 2 (by decide) (by decide)]; norm_num
  have hp3 : BSpline.greville (primalUniformKnot 2 5) 2 3 = 5 / 6 := by
    rw [hp 3 (by decide) (by decide)]; norm_num
  exact ⟨by rw [grevilleSlopeQuot_eq_closed (by decide) (by decide), grevilleSlopeClosed_def]
            norm_num, hp1, hp2, hp3,
    (unclippedRefinedKnot_greville_midpoint_eq_quot (by decide) (by decide) (i := 1)
      (by decide) (by decide)).trans hp1,
    (unclippedRefinedKnot_greville_midpoint_eq_quot (by decide) (by decide) (i := 2)
      (by decide) (by decide)).trans hp2,
    (unclippedRefinedKnot_greville_midpoint_eq_quot (by decide) (by decide) (i := 3)
      (by decide) (by decide)).trans hp3⟩

/-! ### 4. Necessity of Clipping, Clipped Shift Function, and Strict Knot Separation -/

/-- **Unclipped knot-inversion witness** (`p = 4, N = 10`): without clipping,
`grevilleSlopeQuot 4 10 = 1 / 8` sends the first interior knot `j = 5` to `-1 / 24 < 0`, violating
monotonicity of `unclippedRefinedKnot 4 10 (grevilleSlopeQuot 4 10)`. -/
theorem unclippedRefinedKnot_four_ten_inversion :
    grevilleSlopeQuot 4 10 = 1 / 8 ∧
      unclippedRefinedKnot 4 10 (grevilleSlopeQuot 4 10) 4 = 0 ∧
      unclippedRefinedKnot 4 10 (grevilleSlopeQuot 4 10) 5 = -1 / 24 ∧
      unclippedRefinedKnot 4 10 (grevilleSlopeQuot 4 10) 5 <
        unclippedRefinedKnot 4 10 (grevilleSlopeQuot 4 10) 4 ∧
      ¬ Monotone (unclippedRefinedKnot 4 10 (grevilleSlopeQuot 4 10)) := by
  have hq : grevilleSlopeQuot 4 10 = 1 / 8 := by
    rw [grevilleSlopeQuot_eq_closed (by decide) (by decide), grevilleSlopeClosed_def]; norm_num
  have hk4 : unclippedRefinedKnot 4 10 (grevilleSlopeQuot 4 10) 4 = 0 :=
    unclippedRefinedKnot_of_le _ (by decide)
  have hk5 : unclippedRefinedKnot 4 10 (grevilleSlopeQuot 4 10) 5 = -1 / 24 := by
    rw [unclippedRefinedKnot_apply, hq, refinedUniformKnot_apply, primalUniformKnot_apply,
      knotShiftMu_def]; norm_num
  exact ⟨hq, hk4, hk5, by linarith, fun hmono ↦ by linarith [hmono (by decide : 4 ≤ 5)]⟩

/-- Boundary clipping parameter $a = p / (2N - 1 - p)$. -/
noncomputable def clipParam (p N : ℕ) : ℝ := (p : ℝ) / ((2 * N - 1 - p : ℕ) : ℝ)
theorem clipParam_def (p N : ℕ) : clipParam p N = (p : ℝ) / ((2 * N - 1 - p : ℕ) : ℝ) := rfl
/-- Clipped piecewise-linear shift function $\mu_a(u)$ with linear boundary ramps on `u ≤ a` and
`1 - a < u` and slope-`2` interior `2 * u - 1` on `a < u ≤ 1 - a`. -/
noncomputable def clippedShiftMu (a u : ℝ) : ℝ :=
  if u ≤ a then ((2 * a - 1) / a) * u
  else if u ≤ 1 - a then 2 * u - 1 else ((2 * a - 1) / a) * (u - 1)
theorem clippedShiftMu_def (a u : ℝ) : clippedShiftMu a u =
    if u ≤ a then ((2 * a - 1) / a) * u
    else if u ≤ 1 - a then 2 * u - 1 else ((2 * a - 1) / a) * (u - 1) := rfl
/-- Modified refined knot sequence $\tilde{u}_j = \bar{u}_j + \Delta \mu_a(\bar{u}_j)$ with
$a = \mathrm{clipParam}(p, N)$. -/
noncomputable def clippedRefinedKnot (p N : ℕ) (Δ : ℝ) (j : ℕ) : ℝ :=
  refinedUniformKnot p N j + Δ * clippedShiftMu (clipParam p N) (refinedUniformKnot p N j)
theorem clippedRefinedKnot_def (p N : ℕ) (Δ : ℝ) : clippedRefinedKnot p N Δ = fun j ↦
    refinedUniformKnot p N j + Δ * clippedShiftMu (clipParam p N) (refinedUniformKnot p N j) := rfl
@[simp, grind =] theorem clippedRefinedKnot_apply (p N : ℕ) (Δ : ℝ) (j : ℕ) :
    clippedRefinedKnot p N Δ j =
      refinedUniformKnot p N j + Δ * clippedShiftMu (clipParam p N) (refinedUniformKnot p N j) :=
  rfl

theorem clippedShiftMu_zero {a : ℝ} (ha : 0 ≤ a) : clippedShiftMu a 0 = 0 := by
  rw [clippedShiftMu_def, ite_eq_left ha, mul_zero]
theorem clippedShiftMu_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : clippedShiftMu a 1 = 0 := by
  rw [clippedShiftMu_def, ite_eq_right (by linarith), ite_eq_right (by linarith), sub_self,
    mul_zero]
theorem clippedShiftMu_of_le {a u : ℝ} (hu : u ≤ a) :
    clippedShiftMu a u = ((2 * a - 1) / a) * u := by rw [clippedShiftMu_def, ite_eq_left hu]
theorem clippedShiftMu_eq_two_mul_sub_one {a u : ℝ} (ha0 : 0 < a) (hu : u ∈ Set.Icc a (1 - a)) :
    clippedShiftMu a u = 2 * u - 1 := by
  rw [clippedShiftMu_def]; rcases eq_or_lt_of_le hu.1 with rfl | hlt
  · rw [ite_eq_left le_rfl, div_mul_cancel₀ _ ha0.ne']
  · rw [ite_eq_right (not_le_of_gt hlt), ite_eq_left hu.2]
theorem clippedShiftMu_of_one_sub_le {a u : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 2) (hu : 1 - a ≤ u) :
    clippedShiftMu a u = ((2 * a - 1) / a) * (u - 1) := by
  rw [clippedShiftMu_def]; rcases eq_or_lt_of_le ha with rfl | ha_lt
  · norm_num; intro h1 h2; linarith
  · rcases eq_or_lt_of_le hu with rfl | hlt
    · rw [ite_eq_right (by linarith), ite_eq_left le_rfl]; field_simp [ha0.ne']; ring
    · rw [ite_eq_right (by linarith), ite_eq_right (not_le_of_gt hlt)]
theorem clippedShiftMu_eq_knotShiftMu_of_mem_Icc {a u : ℝ} (ha0 : 0 < a) (_ha : a ≤ 1 / 2)
    (hu : u ∈ Set.Icc a (1 - a)) : clippedShiftMu a u = knotShiftMu u := by
  rw [clippedShiftMu_eq_two_mul_sub_one ha0 hu,
    knotShiftMu_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩]
theorem clippedShiftMu_eq_knotShiftMu_of_mem_Ioo {a u : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 2)
    (hu : u ∈ Set.Ioo a (1 - a)) : clippedShiftMu a u = knotShiftMu u :=
  clippedShiftMu_eq_knotShiftMu_of_mem_Icc ha0 ha ⟨hu.1.le, hu.2.le⟩
/-- Global antisymmetry `clippedShiftMu a (1 - u) = -clippedShiftMu a u` for `0 < a ≤ 1 / 2`. -/
theorem clippedShiftMu_one_sub {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 2) (u : ℝ) :
    clippedShiftMu a (1 - u) = -clippedShiftMu a u := by
  by_cases hu1 : u ≤ a
  · rw [clippedShiftMu_of_le hu1, clippedShiftMu_of_one_sub_le ha0 ha (by linarith)]; ring
  · push Not at hu1; by_cases hu2 : u ≤ 1 - a
    · rw [clippedShiftMu_eq_two_mul_sub_one ha0 ⟨hu1.le, hu2⟩,
        clippedShiftMu_eq_two_mul_sub_one ha0 ⟨by linarith, by linarith⟩]; ring
    · push Not at hu2
      rw [clippedShiftMu_of_le (by linarith : 1 - u ≤ a),
        clippedShiftMu_of_one_sub_le ha0 ha hu2.le]; ring

/-- Global continuity of `clippedShiftMu a` on `ℝ` whenever `0 < a` and `a ≤ 1 / 2`. -/
theorem continuous_clippedShiftMu {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 2) :
    Continuous (clippedShiftMu a) := by
  have hright : Continuous (fun u : ℝ ↦
      if u ≤ 1 - a then 2 * u - 1 else ((2 * a - 1) / a) * (u - 1)) :=
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun u (hu : u = _) ↦
      by rw [hu]; field_simp [ha0.ne']; ring
  rw [show clippedShiftMu a = fun u ↦ if u ≤ a then ((2 * a - 1) / a) * u
      else if u ≤ 1 - a then 2 * u - 1 else ((2 * a - 1) / a) * (u - 1) from
    funext (clippedShiftMu_def a)]
  exact Continuous.if_le (by fun_prop) hright continuous_id continuous_const fun u (hu : u = a) ↦ by
    rw [hu, ite_eq_left (by linarith : a ≤ 1 - a), div_mul_cancel₀ _ ha0.ne']
theorem continuousOn_clippedShiftMu {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 2) :
    ContinuousOn (clippedShiftMu a) (Set.Icc 0 1) :=
  (continuous_clippedShiftMu ha0 ha).continuousOn

theorem clipParam_pos_and_lt_one {p N : ℕ} (hp : 1 ≤ p) (hpN : p + 1 ≤ N) :
    0 < clipParam p N ∧ clipParam p N < 1 := by
  rw [clipParam_def]
  have hden : (0 : ℝ) < ((2 * N - 1 - p : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨div_pos (Nat.cast_pos.mpr hp) hden,
    (div_lt_one hden).mpr (Nat.cast_lt.mpr (by omega))⟩
/-- Characterization `0 < clipParam p N ∧ clipParam p N ≤ 1 / 2 ↔ 3 * p + 1 ≤ 2 * N` (`1 ≤ p`,
`p + 1 ≤ N`). -/
theorem clipParam_pos_and_le_half_iff {p N : ℕ} (hp : 1 ≤ p) (hpN : p + 1 ≤ N) :
    (0 < clipParam p N ∧ clipParam p N ≤ 1 / 2) ↔ 3 * p + 1 ≤ 2 * N := by
  have hpos := (clipParam_pos_and_lt_one hp hpN).1
  have hden : (0 : ℝ) < ((2 * N - 1 - p : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [and_iff_right hpos, clipParam_def, div_le_iff₀ hden,
    cast_two_mul_sub_one_sub (by omega) (by omega)]
  refine ⟨fun h ↦ by exact_mod_cast (by linarith : 3 * (p : ℝ) + 1 ≤ 2 * (N : ℝ)), fun h ↦ ?_⟩
  have hR : 3 * (p : ℝ) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast h
  linarith
theorem clipParam_pos_and_le_half_of_two_mul_le {p N : ℕ} (hp : 1 ≤ p) (hN : 2 * p ≤ N) :
    0 < clipParam p N ∧ clipParam p N ≤ 1 / 2 :=
  (clipParam_pos_and_le_half_iff hp (by omega)).mpr (by omega)

private lemma one_sub_clipParam_eq {p N : ℕ} (hN : 2 * p ≤ N) (hp : 1 ≤ p) :
    1 - clipParam p N = ((2 * N - 1 - 2 * p : ℕ) : ℝ) / ((2 * N - 1 - p : ℕ) : ℝ) := by
  rw [clipParam_def, one_sub_div (Nat.cast_ne_zero.mpr (by omega))]; congr 1
  rw [cast_two_mul_sub_one_sub (by omega) (by omega),
    Nat.cast_sub (by omega : 2 * p ≤ 2 * N - 1), Nat.cast_sub (by omega : 1 ≤ 2 * N)]
  push_cast; ring

theorem clippedRefinedKnot_of_le {p N : ℕ} (Δ : ℝ) {j : ℕ} (hj : j ≤ p) :
    clippedRefinedKnot p N Δ j = 0 := by
  rw [clippedRefinedKnot_apply, refinedUniformKnot_of_le hj,
    clippedShiftMu_zero (by rw [clipParam_def]; positivity), mul_zero, add_zero]
theorem clippedRefinedKnot_of_ge {p N : ℕ} (hp : 1 ≤ p) (hpN : p + 1 ≤ N) (Δ : ℝ) {j : ℕ}
    (hj : 2 * N - 1 ≤ j) : clippedRefinedKnot p N Δ j = 1 := by
  obtain ⟨ha0, ha1⟩ := clipParam_pos_and_lt_one hp hpN
  rw [clippedRefinedKnot_apply, refinedUniformKnot_of_ge hpN hj, clippedShiftMu_one ha0 ha1,
    mul_zero, add_zero]

private lemma clipped_slope_factor_eq {p N : ℕ} (hp : 2 ≤ p) (hN : 2 * p ≤ N) :
    1 + grevilleSlopeQuot p N * ((2 * clipParam p N - 1) / clipParam p N) =
      ((p + 1 : ℕ) : ℝ) / (2 * (p : ℝ)) +
        (((p : ℝ) ^ 2 - 1) / (4 * (p : ℝ) * ((N - p : ℕ) : ℝ))) := by
  have ha_ne : clipParam p N ≠ 0 := (clipParam_pos_and_lt_one (by omega) (by omega)).1.ne'
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sub_div, mul_div_cancel_right₀ 2 ha_ne, clipParam_def, one_div_div,
    grevilleSlopeQuot_eq_closed hp hN, grevilleSlopeClosed_def, Nat.cast_sub (by omega : p ≤ N),
    cast_two_mul_sub_one_sub (by omega) (by omega), Nat.cast_sub (by omega : 1 ≤ p)]
  push_cast; field_simp [hp_ne, sub_cast_ne_zero (by omega : p < N)]; ring

private lemma clippedRefinedKnot_succ_sub_cases {p N j : ℕ} (hp : 2 ≤ p) (hN : 2 * p ≤ N)
    (hj1 : p ≤ j) (hj2 : j + 1 ≤ 2 * N - 1) :
    clippedRefinedKnot p N (grevilleSlopeQuot p N) (j + 1) -
        clippedRefinedKnot p N (grevilleSlopeQuot p N) j =
      (if j < 2 * p then 1 + grevilleSlopeQuot p N * ((2 * clipParam p N - 1) / clipParam p N)
       else if j < 2 * N - 1 - p then 1 + 2 * grevilleSlopeQuot p N
       else 1 + grevilleSlopeQuot p N * ((2 * clipParam p N - 1) / clipParam p N)) *
        (1 / ((2 * N - 1 - p : ℕ) : ℝ)) := by
  obtain ⟨ha0, ha_half⟩ := clipParam_pos_and_le_half_of_two_mul_le (by omega) hN
  have hu0 := refinedUniformKnot_of_mem_Icc (p := p) (N := N) (by omega) ⟨hj1, by omega⟩
  have hu1 := refinedUniformKnot_of_mem_Icc (p := p) (N := N) (by omega) ⟨by omega, hj2⟩
  have hstep : refinedUniformKnot p N (j + 1) - refinedUniformKnot p N j =
      1 / ((2 * N - 1 - p : ℕ) : ℝ) := by
    rw [hu0, hu1, show j + 1 - p = (j - p) + 1 by omega]; push_cast; ring
  have h1a := one_sub_clipParam_eq hN (by omega)
  rw [clippedRefinedKnot_apply, clippedRefinedKnot_apply]; split_ifs with hc1 hc2
  · rw [clippedShiftMu_of_le (by rw [hu1, clipParam_def]; exact nat_div_le_nat_div (by omega)),
      clippedShiftMu_of_le (by rw [hu0, clipParam_def]; exact nat_div_le_nat_div (by omega))]
    linear_combination
      (1 + grevilleSlopeQuot p N * ((2 * clipParam p N - 1) / clipParam p N)) * hstep
  · rw [clippedShiftMu_eq_two_mul_sub_one ha0
        ⟨by rw [hu1, clipParam_def]; exact nat_div_le_nat_div (by omega),
         by rw [hu1, h1a]; exact nat_div_le_nat_div (by omega)⟩,
      clippedShiftMu_eq_two_mul_sub_one ha0
        ⟨by rw [hu0, clipParam_def]; exact nat_div_le_nat_div (by omega),
         by rw [hu0, h1a]; exact nat_div_le_nat_div (by omega)⟩]
    linear_combination (1 + 2 * grevilleSlopeQuot p N) * hstep
  · rw [clippedShiftMu_of_one_sub_le ha0 ha_half
        (by rw [hu1, h1a]; exact nat_div_le_nat_div (by omega)),
      clippedShiftMu_of_one_sub_le ha0 ha_half
        (by rw [hu0, h1a]; exact nat_div_le_nat_div (by omega))]
    linear_combination
      (1 + grevilleSlopeQuot p N * ((2 * clipParam p N - 1) / clipParam p N)) * hstep

/-- **Uniform strict knot separation**: for all `2 ≤ p`, `2 * p ≤ N`, and `p ≤ j` with
`j + 1 ≤ 2 * N - 1`, `((p + 1) / (2 * p)) / (2 * N - 1 - p) ≤ kTilde (j + 1) - kTilde j`. -/
theorem clippedRefinedKnot_succ_sub_ge {p N j : ℕ} (hp : 2 ≤ p) (hN : 2 * p ≤ N) (hj1 : p ≤ j)
    (hj2 : j + 1 ≤ 2 * N - 1) :
    (((p + 1 : ℕ) : ℝ) / (2 * (p : ℝ))) * (1 / ((2 * N - 1 - p : ℕ) : ℝ)) ≤
      clippedRefinedKnot p N (grevilleSlopeQuot p N) (j + 1) -
        clippedRefinedKnot p N (grevilleSlopeQuot p N) j := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hclip_ge : ((p + 1 : ℕ) : ℝ) / (2 * (p : ℝ)) ≤
      1 + grevilleSlopeQuot p N * ((2 * clipParam p N - 1) / clipParam p N) := by
    rw [clipped_slope_factor_eq hp hN]
    linarith [show 0 ≤ ((p : ℝ) ^ 2 - 1) / (4 * (p : ℝ) * ((N - p : ℕ) : ℝ)) from
      div_nonneg (by nlinarith) (by positivity)]
  have hmid_ge : ((p + 1 : ℕ) : ℝ) / (2 * (p : ℝ)) ≤ 1 + 2 * grevilleSlopeQuot p N := by
    have hlt1 : ((p + 1 : ℕ) : ℝ) / (2 * (p : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast; linarith
    linarith [grevilleSlopeQuot_pos hp hN]
  rw [clippedRefinedKnot_succ_sub_cases hp hN hj1 hj2]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity); split_ifs <;> assumption
theorem clippedRefinedKnot_succ_sub_gt_half {p N j : ℕ} (hp : 2 ≤ p) (hN : 2 * p ≤ N)
    (hj1 : p ≤ j) (hj2 : j + 1 ≤ 2 * N - 1) :
    (1 / 2 : ℝ) * (1 / ((2 * N - 1 - p : ℕ) : ℝ)) <
      clippedRefinedKnot p N (grevilleSlopeQuot p N) (j + 1) -
        clippedRefinedKnot p N (grevilleSlopeQuot p N) j := by
  have hbar_pos : (0 : ℝ) < 1 / ((2 * N - 1 - p : ℕ) : ℝ) :=
    div_pos zero_lt_one (Nat.cast_pos.mpr (by omega))
  have hgt : (1 / 2 : ℝ) < ((p + 1 : ℕ) : ℝ) / (2 * (p : ℝ)) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; push_cast; linarith
  exact (mul_lt_mul_of_pos_right hgt hbar_pos).trans_le
    (clippedRefinedKnot_succ_sub_ge hp hN hj1 hj2)

/-- Strict monotonicity of `clippedRefinedKnot p N (grevilleSlopeQuot p N)` on
`Set.Icc p (2 * N - 1)` for all `2 ≤ p` and `2 * p ≤ N`. -/
theorem strictMonoOn_clippedRefinedKnot {p N : ℕ} (hp : 2 ≤ p) (hN : 2 * p ≤ N) :
    StrictMonoOn (clippedRefinedKnot p N (grevilleSlopeQuot p N)) (Set.Icc p (2 * N - 1)) := by
  rintro i ⟨hi1, hi2⟩ j ⟨hj1, hj2⟩ hij
  obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
  have hbar_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) * (1 / ((2 * N - 1 - p : ℕ) : ℝ)) := by positivity
  induction d with
  | zero => linarith [clippedRefinedKnot_succ_sub_gt_half hp hN hi1 (by omega)]
  | succ d ih =>
    have h1 := ih (by omega) (by omega) (by omega)
    have hpos := clippedRefinedKnot_succ_sub_gt_half hp hN (j := i + (d + 1)) (by omega) (by omega)
    rw [show i + (d + 1 + 1) = i + (d + 1) + 1 by omega]; linarith
/-- Global monotonicity of `clippedRefinedKnot p N (grevilleSlopeQuot p N)` on `ℕ` (`2 ≤ p`,
`2 * p ≤ N`). -/
theorem monotone_clippedRefinedKnot {p N : ℕ} (hp : 2 ≤ p) (hN : 2 * p ≤ N) :
    Monotone (clippedRefinedKnot p N (grevilleSlopeQuot p N)) :=
  monotone_nat_of_le_succ fun j ↦ by
    by_cases hj1 : j + 1 ≤ p
    · rw [clippedRefinedKnot_of_le _ (by omega), clippedRefinedKnot_of_le _ hj1]
    · by_cases hj2 : 2 * N - 1 ≤ j
      · rw [clippedRefinedKnot_of_ge (by omega) (by omega) _ hj2,
          clippedRefinedKnot_of_ge (by omega) (by omega) _ (by omega)]
      · have hpos := clippedRefinedKnot_succ_sub_gt_half hp hN (j := j) (by omega) (by omega)
        have hbar_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) * (1 / ((2 * N - 1 - p : ℕ) : ℝ)) := by positivity
        linarith
/-- `clippedRefinedKnot p N (grevilleSlopeQuot p N)` is a valid simple open `(p + 1)`-clamped knot
sequence of degree `p` and last index `2 * N + p` on `[0, 1]` (`2 ≤ p`, `2 * p ≤ N`). -/
theorem isSimpleOpenKnot_clippedRefinedKnot {p N : ℕ} (hp : 2 ≤ p) (hN : 2 * p ≤ N) :
    BSpline.IsSimpleOpenKnot (clippedRefinedKnot p N (grevilleSlopeQuot p N)) p (2 * N + p) 0 1 :=
  by
  rw [BSpline.isSimpleOpenKnot_iff, show 2 * N + p - p - 1 = 2 * N - 1 by omega]
  exact ⟨by omega, zero_lt_one, monotone_clippedRefinedKnot hp hN,
    fun _ hj ↦ clippedRefinedKnot_of_le _ hj, strictMonoOn_clippedRefinedKnot hp hN,
    fun _ hj ↦ clippedRefinedKnot_of_ge (by omega) (by omega) _ hj⟩
theorem clippedRefinedKnot_four_ten_first_span :
    clippedRefinedKnot 4 10 (grevilleSlopeQuot 4 10) 5 = 5 / 96 := by
  rw [clippedRefinedKnot_apply, unclippedRefinedKnot_four_ten_inversion.1, clipParam_def,
    refinedUniformKnot_apply, primalUniformKnot_apply, clippedShiftMu_def]; norm_num

theorem greville_clippedRefinedKnot_eq_unclippedRefinedKnot {p N k : ℕ} (hp : 2 ≤ p)
    (hN : 2 * p ≤ N) (Δ : ℝ) (hk1 : 2 * p - 1 ≤ k) (hk2 : k + p ≤ 2 * N - p) :
    BSpline.greville (clippedRefinedKnot p N Δ) (p - 1) k =
      BSpline.greville (unclippedRefinedKnot p N Δ) (p - 1) k := by
  obtain ⟨ha0, ha_half⟩ := clipParam_pos_and_le_half_of_two_mul_le (by omega) hN
  rw [BSpline.greville_of_pos _ (by omega : 0 < p - 1),
    BSpline.greville_of_pos _ (by omega : 0 < p - 1)]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
  rw [clippedRefinedKnot_apply, unclippedRefinedKnot_apply]
  have hu := refinedUniformKnot_of_mem_Icc (p := p) (N := N) (by omega) (j := k + j)
    ⟨by omega, by omega⟩
  rw [clippedShiftMu_eq_knotShiftMu_of_mem_Icc ha0 ha_half
    ⟨by rw [hu, clipParam_def]; exact nat_div_le_nat_div (by omega),
     by rw [hu, one_sub_clipParam_eq hN (by omega)]; exact nat_div_le_nat_div (by omega)⟩]
/-- **Interior Greville-site alignment preserved by clipping**: for all `2 ≤ p`, `2 * p ≤ N`, and
`p ≤ i` with `i + 1 ≤ N - p`, the clipped dual Greville midpoint `(2 * i, 2 * i + 1)` matches the
primal Greville abscissa `i`. -/
theorem clippedRefinedKnot_greville_midpoint_eq {p N i : ℕ} (hp : 2 ≤ p) (hN : 2 * p ≤ N)
    (hi1 : p ≤ i) (hi2 : i + 1 ≤ N - p) :
    (BSpline.greville (clippedRefinedKnot p N (grevilleSlopeQuot p N)) (p - 1) (2 * i) +
        BSpline.greville (clippedRefinedKnot p N (grevilleSlopeQuot p N))
          (p - 1) (2 * i + 1)) / 2 = BSpline.greville (primalUniformKnot p N) p i := by
  rw [greville_clippedRefinedKnot_eq_unclippedRefinedKnot hp hN _ (by omega) (by omega),
    greville_clippedRefinedKnot_eq_unclippedRefinedKnot hp hN _ (by omega) (by omega)]
  exact unclippedRefinedKnot_greville_midpoint_eq_quot hp hN (by omega) (by omega)

/-! ### 5. Sign Analysis and Small-`N` Domain Boundaries -/

/-- On `p = 2, N = 5`, `grevilleSlopeQuot 2 5 = 1 / 12` (refuting negativity). -/
theorem grevilleSlopeQuot_two_five : grevilleSlopeQuot 2 5 = 1 / 12 :=
  greville_alignment_two_five_witness.1
theorem not_grevilleSlopeQuot_two_five_neg : ¬ grevilleSlopeQuot 2 5 < 0 := by
  rw [grevilleSlopeQuot_two_five]; norm_num
theorem greville_mismatch_two_five_zero :
    |(BSpline.greville (unclippedRefinedKnot 2 5 0) 1 2 +
        BSpline.greville (unclippedRefinedKnot 2 5 0) 1 3) / 2 -
      BSpline.greville (primalUniformKnot 2 5) 2 1| = 1 / 21 := by
  have hid := unclippedRefinedKnot_greville_midpoint_sub (p := 2) (N := 5) (i := 1)
    (by decide) (by decide) (by decide) 0
  rw [grevilleSlopeClosed_def] at hid; norm_num at hid
  rw [unclippedRefinedKnot_zero_slope, hid]; norm_num
/-- For every `Δ < 0` on `p = 2, N = 5`, the Greville mismatch at `i = 1` strictly exceeds the
unshifted mismatch `1 / 21`. -/
theorem greville_mismatch_two_five_gt_of_neg {Δ : ℝ} (hΔ : Δ < 0) :
    (1 / 21 : ℝ) <
      |(BSpline.greville (unclippedRefinedKnot 2 5 Δ) 1 2 +
          BSpline.greville (unclippedRefinedKnot 2 5 Δ) 1 3) / 2 -
        BSpline.greville (primalUniformKnot 2 5) 2 1| := by
  have hid := unclippedRefinedKnot_greville_midpoint_sub (p := 2) (N := 5) (i := 1)
    (by decide) (by decide) (by decide) Δ
  rw [grevilleSlopeClosed_def] at hid
  have hval : (BSpline.greville (unclippedRefinedKnot 2 5 Δ) 1 2 +
      BSpline.greville (unclippedRefinedKnot 2 5 Δ) 1 3) / 2 -
      BSpline.greville (primalUniformKnot 2 5) 2 1 = 1 / 21 - (4 / 7 : ℝ) * Δ := by linarith
  rw [hval, abs_of_pos (by linarith)]; linarith

/-- General negative-slope mismatch theorem: for all `2 ≤ p`, `2 * p ≤ N`, and `Δ < 0`, shifting by
`Δ` strictly increases the `p`-th Greville mismatch above the unshifted (`Δ = 0`) mismatch. -/
theorem greville_mismatch_gt_unshifted_of_neg {p N : ℕ} (hp : 2 ≤ p) (hN : 2 * p ≤ N)
    {Δ : ℝ} (hΔ : Δ < 0) :
    |(BSpline.greville (refinedUniformKnot p N) (p - 1) (2 * p - 2) +
        BSpline.greville (refinedUniformKnot p N) (p - 1) (2 * p - 1)) / 2 -
      BSpline.greville (primalUniformKnot p N) p (p - 1)| <
      |(BSpline.greville (unclippedRefinedKnot p N Δ) (p - 1) (2 * p - 2) +
          BSpline.greville (unclippedRefinedKnot p N Δ) (p - 1) (2 * p - 1)) / 2 -
        BSpline.greville (primalUniformKnot p N) p (p - 1)| := by
  let c : ℝ := 2 * (2 * ((p - 1 : ℕ) : ℝ) + 1 - (N : ℝ)) / ((2 * N - 1 - p : ℕ) : ℝ)
  have hid0 := unclippedRefinedKnot_greville_midpoint_sub hp (N := N) (i := p - 1) le_rfl
    (by omega) 0
  have hidΔ := unclippedRefinedKnot_greville_midpoint_sub hp (N := N) (i := p - 1) le_rfl
    (by omega) Δ
  rw [unclippedRefinedKnot_zero_slope, show 2 * (p - 1) = 2 * p - 2 by omega,
    show 2 * p - 2 + 1 = 2 * p - 1 by omega] at hid0
  rw [show 2 * (p - 1) = 2 * p - 2 by omega, show 2 * p - 2 + 1 = 2 * p - 1 by omega] at hidΔ
  have hc_neg : c < 0 := by
    dsimp only [c]; refine div_neg_of_neg_of_pos ?_ (Nat.cast_pos.mpr (by omega))
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have : 2 * (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hc_pos : 0 < grevilleSlopeClosed p N := grevilleSlopeClosed_pos hp (by omega)
  have hrhs0 : 0 < c * (0 - grevilleSlopeClosed p N) := mul_pos_of_neg_of_neg hc_neg (by linarith)
  have hrhsΔ : c * (0 - grevilleSlopeClosed p N) < c * (Δ - grevilleSlopeClosed p N) :=
    mul_lt_mul_of_neg_left (by linarith) hc_neg
  change _ = c * (0 - grevilleSlopeClosed p N) at hid0
  change _ = c * (Δ - grevilleSlopeClosed p N) at hidΔ
  rw [hid0, hidΔ, abs_of_pos hrhs0, abs_of_pos (hrhs0.trans hrhsΔ)]; exact hrhsΔ

/-- At `N = 2 * p - 1` (`2 ≤ p`), `grevilleSlopeDenom` vanishes by midpoint antisymmetry. -/
theorem grevilleSlopeDenom_two_mul_sub_one {p : ℕ} (hp : 2 ≤ p) :
    grevilleSlopeDenom p (2 * p - 1) = 0 := by
  rw [grevilleSlopeDenom_eq hp le_rfl, Nat.cast_sub (by omega : 1 ≤ 2 * p)]; push_cast; ring
theorem grevilleSlopeNum_two_mul_sub_one {p : ℕ} (hp : 2 ≤ p) :
    grevilleSlopeNum p (2 * p - 1) = 0 := by
  rw [grevilleSlopeNum_eq hp le_rfl, Nat.cast_sub (by omega : 1 ≤ 2 * p)]; push_cast; ring
theorem grevilleSlopeClosed_two_mul_sub_one {p : ℕ} (hp : 2 ≤ p) :
    grevilleSlopeQuot p (2 * p - 1) = 0 ∧ grevilleSlopeClosed p (2 * p - 1) = 1 / 4 := by
  refine ⟨by rw [grevilleSlopeQuot_def, grevilleSlopeDenom_two_mul_sub_one hp, div_zero], ?_⟩
  rw [grevilleSlopeClosed_def, show 2 * p - 1 - p = p - 1 by omega]
  have hp1 : (((p - 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hp1]
/-- At `N = 2 * p - 1` (`2 ≤ p`), the `p`-th Greville matching equation holds simultaneously for
every slope `Δ : ℝ`, failing to determine `Δ` uniquely. -/
theorem greville_eq_midpoint_two_mul_sub_one {p : ℕ} (hp : 2 ≤ p) (Δ : ℝ) :
    BSpline.greville (primalUniformKnot p (2 * p - 1)) p (p - 1) =
      (BSpline.greville (unclippedRefinedKnot p (2 * p - 1) Δ) (p - 1) (2 * p - 2) +
          BSpline.greville (unclippedRefinedKnot p (2 * p - 1) Δ) (p - 1) (2 * p - 1)) / 2 := by
  have hid := unclippedRefinedKnot_greville_midpoint_sub hp (N := 2 * p - 1) (i := p - 1)
    le_rfl (by omega) Δ
  rw [show 2 * (p - 1) = 2 * p - 2 by omega, show 2 * p - 2 + 1 = 2 * p - 1 by omega,
    Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ 2 * p)] at hid
  push_cast at hid
  rw [show 2 * (2 * ((p : ℝ) - 1) + 1 - (2 * (p : ℝ) - 1)) = 0 by ring, zero_div, zero_mul] at hid
  linarith

theorem not_continuousOn_clippedShiftMu_of_gt_half {a : ℝ} (ha1 : 1 / 2 < a) (ha2 : a < 1) :
    ¬ ContinuousOn (clippedShiftMu a) (Set.Icc 0 1) := by
  intro hcont
  have ha0 : 0 < a := by linarith
  have hval_a : clippedShiftMu a a = 2 * a - 1 := by
    rw [clippedShiftMu_of_le le_rfl, div_mul_cancel₀ _ ha0.ne']
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousOn_iff.mp hcont a ⟨ha0.le, ha2.le⟩ (2 * a - 1) (by linarith)
  let y : ℝ := min 1 (a + δ / 2)
  have hy_gt : a < y := lt_min ha2 (by linarith)
  have hy_dist : dist y a < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy_gt)]; linarith [min_le_right 1 (a + δ / 2)]
  have hy_le : y ≤ 1 := min_le_left 1 (a + δ / 2)
  have hy_val : clippedShiftMu a y ≤ 0 := by
    rw [clippedShiftMu_def, ite_eq_right (not_le_of_gt hy_gt),
      ite_eq_right (not_le_of_gt (by linarith : 1 - a < y))]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) ha0.le) (by linarith)
  have hclose := hball y ⟨(ha0.trans hy_gt).le, hy_le⟩ hy_dist
  rw [Real.dist_eq, hval_a] at hclose
  linarith [le_abs_self (clippedShiftMu a y - (2 * a - 1)),
    neg_le_abs (clippedShiftMu a y - (2 * a - 1))]
/-- **Sharp continuity characterization**: for `1 ≤ p` and `p + 1 ≤ N`,
`clippedShiftMu (clipParam p N)` is continuous on `Set.Icc 0 1` iff `3 * p + 1 ≤ 2 * N`. -/
theorem continuousOn_clippedShiftMu_clipParam_iff {p N : ℕ} (hp : 1 ≤ p) (hpN : p + 1 ≤ N) :
    ContinuousOn (clippedShiftMu (clipParam p N)) (Set.Icc 0 1) ↔ 3 * p + 1 ≤ 2 * N := by
  obtain ⟨ha0, ha1⟩ := clipParam_pos_and_lt_one hp hpN
  refine ⟨fun hcont ↦ ?_, fun hle ↦
    continuousOn_clippedShiftMu ha0 ((clipParam_pos_and_le_half_iff hp hpN).mpr hle).2⟩
  by_contra hlt
  exact not_continuousOn_clippedShiftMu_of_gt_half
    (lt_of_not_ge fun hle ↦ hlt ((clipParam_pos_and_le_half_iff hp hpN).mp ⟨ha0, hle⟩)) ha1 hcont
theorem clipParam_three_four : clipParam 3 4 = 3 / 4 := by rw [clipParam_def]; norm_num
/-- Explicit jump-discontinuity witness at `p = 3, N = 4`: `clippedShiftMu (clipParam 3 4)` equals
`1 / 2` at `u = 3 / 4`, has right-hand limit `-1 / 6` as `u → (3 / 4)⁺`, and is discontinuous on
`Set.Icc 0 1`. -/
theorem clippedShiftMu_three_four_jump :
    clippedShiftMu (clipParam 3 4) (3 / 4) = 1 / 2 ∧
      Filter.Tendsto (clippedShiftMu (clipParam 3 4))
        (nhdsWithin (3 / 4) (Set.Ioi (3 / 4))) (nhds (-1 / 6)) ∧
      ¬ ContinuousOn (clippedShiftMu (clipParam 3 4)) (Set.Icc 0 1) := by
  rw [clipParam_three_four]
  have hlin : Filter.Tendsto (fun u : ℝ ↦ (2 / 3 : ℝ) * (u - 1))
      (nhdsWithin (3 / 4) (Set.Ioi (3 / 4))) (nhds (-1 / 6)) := by
    have hc : ContinuousAt (fun u : ℝ ↦ (2 / 3 : ℝ) * (u - 1)) (3 / 4) :=
      (by fun_prop : Continuous fun u : ℝ ↦ (2 / 3 : ℝ) * (u - 1)).continuousAt
    simpa [show (2 / 3 : ℝ) * (3 / 4 - 1) = -1 / 6 by norm_num] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨by rw [clippedShiftMu_of_le le_rfl]; norm_num, hlin.congr' ?_,
    not_continuousOn_clippedShiftMu_of_gt_half (by norm_num) (by norm_num)⟩
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu_gt : (3 / 4 : ℝ) < u := Set.mem_Ioi.mp hu
  rw [clippedShiftMu_def, ite_eq_right (by linarith), ite_eq_right (by linarith)]; norm_num

end Papers.arxiv_2607_08848
