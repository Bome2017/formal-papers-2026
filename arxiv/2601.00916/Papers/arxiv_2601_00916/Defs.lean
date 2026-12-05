module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chanatip Sujsuntinukul, Christophe
   Chesneau, "Variants of the Damascus inequality", arXiv:2601.00916 (v4),
   https://arxiv.org/abs/2601.00916, DOI: https://doi.org/10.1007/s11139-026-01345-1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Core Definitions and Shared Analytic Helpers for Variants of the Damascus Inequality

This module introduces the generalized Damascus objective `S_n^m`, the multiplicative constraint
hypersurface `H_m`, the violation locus `I_n^m`, tuple constructors for low dimensions, basic
monotonicity and rational comparison bounds for the summand `(x^n - 1)/(x^{n+1} + 1)`, the
characterization, weighted Jensen inequalities, and second-derivative criteria for GA-convex and
GA-concave functions on geometrically convex intervals `s ⊆ (0, ∞)`, and the open nesting
conjecture `chainOfSubsetsConjecture`.

## Main declarations

- `Papers.«arxiv-2601.00916».damascusTerm`, `Papers.«arxiv-2601.00916».damascusSum`,
  `Papers.«arxiv-2601.00916».damascusTerm_denom_pos`
- `Papers.«arxiv-2601.00916».constraintHypersurface`, `Papers.«arxiv-2601.00916».violationSet`
- `Papers.«arxiv-2601.00916».vec2`, `Papers.«arxiv-2601.00916».vec3`,
  `Papers.«arxiv-2601.00916».vec4`, `Papers.«arxiv-2601.00916».vec5`
- `Papers.«arxiv-2601.00916».isGAConvexOn_iff_convexOn_comp_exp`
- `Papers.«arxiv-2601.00916».gaConvexOn_le_weighted_prod`,
  `Papers.«arxiv-2601.00916».gaConcaveOn_weighted_prod_le`
- `Papers.«arxiv-2601.00916».isGAConvexOn_of_deriv_add_mul_deriv_deriv_nonneg`,
  `Papers.«arxiv-2601.00916».isGAConcaveOn_of_deriv_add_mul_deriv_deriv_nonpos`
- `Papers.«arxiv-2601.00916».chainOfSubsetsConjecture`

## Source correspondence

- `main.tex` (`arXiv:2601.00916v4`):
  - Section 1 (`\label{varineq}`): `damascusTerm`, `damascusSum`, `constraintHypersurface`.
  - Section 3 (Definition 3.3 `\label{GA}`, Remark 3.4 `\label{rem1}`, Remark 3.5 weighted
    Jensen, and Lemma 3.6 `\label{GAconlem}`): `IsGeomConvexSet`, `IsGAConvexOn`,
    `IsGAConcaveOn`, `isGAConvexOn_iff_convexOn_comp_exp`, `gaConvexOn_le_weighted_prod`,
    `gaConcaveOn_weighted_prod_le`, `isGAConvexOn_of_deriv_add_mul_deriv_deriv_nonneg`,
    `isGAConcaveOn_of_deriv_add_mul_deriv_deriv_nonpos`.
  - Section 5 (Conjecture 5.5 `\label{chainofsubset}`): `violationSet`,
    `chainOfSubsetsConjecture`.
-/

public section

namespace Papers.arxiv_2601_00916

open scoped BigOperators

/-! ### Generalized Damascus sum and constraint hypersurface -/

/-- The `n`-th Damascus summand `(x ^ n - 1) / (x ^ (n + 1) + 1)`. -/
@[expose]
noncomputable def damascusTerm (n : ℕ) (x : ℝ) : ℝ :=
  (x ^ n - 1) / (x ^ (n + 1) + 1)

theorem damascusTerm_def (n : ℕ) (x : ℝ) :
    damascusTerm n x = (x ^ n - 1) / (x ^ (n + 1) + 1) :=
  rfl

@[simp]
theorem damascusTerm_one (n : ℕ) : damascusTerm n 1 = 0 := by
  simp [damascusTerm]

@[simp]
theorem damascusTerm_zero (n : ℕ) (hn : 1 ≤ n) : damascusTerm n 0 = -1 := by
  have hn0 : n ≠ 0 := by omega
  simp [damascusTerm, hn0]

theorem damascusTerm_denom_pos {n : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 < x ^ (n + 1) + 1 := by
  positivity

theorem damascusTerm_neg_of_lt_one {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    damascusTerm n x < 0 := by
  rw [damascusTerm]
  refine div_neg_of_neg_of_pos ?_ (damascusTerm_denom_pos hx0)
  have hpow : x ^ n < 1 := pow_lt_one₀ hx0 hx1 (by omega)
  linarith

theorem damascusTerm_pos_of_one_lt {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx1 : 1 < x) :
    0 < damascusTerm n x := by
  have hx0 : 0 ≤ x := by linarith
  rw [damascusTerm]
  refine div_pos ?_ (damascusTerm_denom_pos hx0)
  have hpow : 1 < x ^ n := one_lt_pow₀ hx1 (by omega)
  linarith

theorem damascusTerm_nonpos_of_le_one {n : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    damascusTerm n x ≤ 0 := by
  rw [damascusTerm]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (damascusTerm_denom_pos hx0).le
  have hpow : x ^ n ≤ 1 := pow_le_one₀ hx0 hx1
  linarith

theorem damascusTerm_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    damascusTerm n x = 0 ↔ x = 1 := by
  constructor
  · intro h
    rcases lt_trichotomy x 1 with hlt | rfl | hgt
    · exact absurd h (damascusTerm_neg_of_lt_one hn hx hlt).ne
    · rfl
    · exact absurd h (damascusTerm_pos_of_one_lt hn hgt).ne'
  · rintro rfl
    exact damascusTerm_one n

/-- Elementary comparison bound `(x^n - 1)/(x^{n+1} + 1) ≤ (x - 1)/(x^2 + 1)` on `[0, 1]`. -/
theorem damascusTerm_le_linear_of_le_one {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    damascusTerm n x ≤ (x - 1) / (x ^ 2 + 1) := by
  rw [damascusTerm]
  have hd1 : 0 < x ^ (n + 1) + 1 := damascusTerm_denom_pos hx0
  have hd2 : 0 < x ^ 2 + 1 := by positivity
  rw [div_le_div_iff₀ hd1 hd2]
  have hpow : x ^ n ≤ x := by
    calc
      x ^ n ≤ x ^ 1 := pow_le_pow_of_le_one hx0 hx1 hn
      _ = x := pow_one x
  have hdiff : (x ^ n - 1) * (x ^ 2 + 1) - (x - 1) * (x ^ (n + 1) + 1) =
      (x ^ n - x) * (x + 1) := by
    rw [pow_succ]
    ring
  have hnonpos : (x ^ n - x) * (x + 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

/-- Elementary upper bound `(x^n - 1)/(x^{n+1} + 1) ≤ x⁻¹` for `1 ≤ x`. -/
theorem damascusTerm_le_inv_of_one_le {n : ℕ} {x : ℝ} (hx1 : 1 ≤ x) :
    damascusTerm n x ≤ x⁻¹ := by
  have hx0 : 0 < x := by linarith
  rw [damascusTerm, inv_eq_one_div, div_le_div_iff₀ (damascusTerm_denom_pos hx0.le) hx0]
  rw [pow_succ]
  nlinarith [pow_nonneg hx0.le n]

/-- Continuity of `damascusTerm n` on `[0, ∞)`. -/
theorem continuousOn_damascusTerm (n : ℕ) : ContinuousOn (damascusTerm n) (Set.Ici 0) := by
  unfold damascusTerm
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro x hx
  exact (damascusTerm_denom_pos hx).ne'

/-- `damascusTerm n` is strictly increasing on `(0, 1]`. -/
theorem strictMonoOn_damascusTerm_Ioc {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (damascusTerm n) (Set.Ioc 0 1) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx.1.le
  have hy0 : 0 ≤ y := hy.1.le
  rw [damascusTerm, damascusTerm,
    div_lt_div_iff₀ (damascusTerm_denom_pos hx0) (damascusTerm_denom_pos hy0)]
  have hxn1_lt_yn1 : x ^ (n + 1) < y ^ (n + 1) := pow_lt_pow_left₀ hxy hx0 (by omega)
  have hxn_le_one : x ^ n ≤ 1 := pow_le_one₀ hx0 (by linarith [hy.2])
  have hyn_le_yn1 : y ^ n ≤ y ^ (n - 1) :=
    pow_le_pow_of_le_one hy0 hy.2 (Nat.sub_le n 1)
  have hxnyn_le : x ^ n * y ^ n ≤ y ^ (n - 1) := by
    calc
      x ^ n * y ^ n ≤ 1 * y ^ n := mul_le_mul_of_nonneg_right hxn_le_one (pow_nonneg hy0 n)
      _ = y ^ n := one_mul _
      _ ≤ y ^ (n - 1) := hyn_le_yn1
  have hprod1 : x ^ n * y ^ n * (y - x) ≤ y ^ (n - 1) * (y - x) :=
    mul_le_mul_of_nonneg_right hxnyn_le (sub_nonneg.2 hxy.le)
  have hy_split : y ^ (n - 1) * y = y ^ n := by
    conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  have hx_split : x ^ (n - 1) * x = x ^ n := by
    conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  have hx_le_y_sub : x ^ (n - 1) ≤ y ^ (n - 1) :=
    pow_le_pow_left₀ hx0 hxy.le (n - 1)
  have hprod2 : x ^ n ≤ y ^ (n - 1) * x := by
    rw [← hx_split]
    exact mul_le_mul_of_nonneg_right hx_le_y_sub hx0
  have hid : (x ^ n - 1) * (y ^ (n + 1) + 1) - (y ^ n - 1) * (x ^ (n + 1) + 1) =
      x ^ n * y ^ n * (y - x) + (x ^ n - y ^ n) + (x ^ (n + 1) - y ^ (n + 1)) := by
    rw [pow_succ x, pow_succ y]
    ring
  linarith

private lemma pow_sub_pow_le {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (k : ℕ) :
    y ^ k - x ^ k ≤ (k : ℝ) * y ^ (k - 1) * (y - x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · simp
    · have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
      have hy0 : 0 ≤ y := hx0.trans hxy
      have hxk : x ^ k ≤ y ^ k := pow_le_pow_left₀ hx0 hxy k
      have hstep1 : y ^ (k + 1) - x ^ (k + 1) =
          y * (y ^ k - x ^ k) + x ^ k * (y - x) := by
        rw [pow_succ y, pow_succ x]
        ring
      have hstep2 : y * (y ^ k - x ^ k) ≤ y * ((k : ℝ) * y ^ (k - 1) * (y - x)) :=
        mul_le_mul_of_nonneg_left ih hy0
      have hstep3 : y * ((k : ℝ) * y ^ (k - 1) * (y - x)) = (k : ℝ) * y ^ k * (y - x) := by
        calc
          y * ((k : ℝ) * y ^ (k - 1) * (y - x)) =
              (k : ℝ) * (y ^ (k - 1) * y) * (y - x) := by ring
          _ = (k : ℝ) * y ^ k * (y - x) := by rw [← pow_succ, hk1]
      have hstep4 : x ^ k * (y - x) ≤ y ^ k * (y - x) :=
        mul_le_mul_of_nonneg_right hxk (sub_nonneg.2 hxy)
      push_cast
      linarith

private lemma three_mul_add_two_le_two_pow {n : ℕ} (hn : 2 ≤ n) :
    (3 * (n : ℝ) + 2) ≤ 2 * (2 : ℝ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    push_cast
    rw [pow_succ]
    have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpow_ge : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    linarith

/-- `damascusTerm n` is strictly decreasing on `[2, ∞)` for `2 ≤ n`. -/
theorem strictAntiOn_damascusTerm_Ici_two {n : ℕ} (hn : 2 ≤ n) :
    StrictAntiOn (damascusTerm n) (Set.Ici 2) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := by linarith [show (2 : ℝ) ≤ x from hx]
  have hy2 : 2 < y := lt_of_le_of_lt hx hxy
  have hy0 : 0 < y := by linarith
  rw [damascusTerm, damascusTerm,
    div_lt_div_iff₀ (damascusTerm_denom_pos hy0.le) (damascusTerm_denom_pos hx0.le)]
  have hb1 : y ^ n - x ^ n ≤ (n : ℝ) * y ^ (n - 1) * (y - x) :=
    pow_sub_pow_le hx0.le hxy.le n
  have hb2 : y ^ (n + 1) - x ^ (n + 1) ≤ ((n + 1 : ℕ) : ℝ) * y ^ n * (y - x) := by
    simpa using pow_sub_pow_le hx0.le hxy.le (n + 1)
  have hyn1 : 2 * y ^ (n - 1) ≤ y ^ n := by
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    calc
      2 * y ^ (n - 1) ≤ y * y ^ (n - 1) :=
        mul_le_mul_of_nonneg_right hy2.le (pow_nonneg hy0.le _)
      _ = y ^ n := by rw [mul_comm, ← pow_succ, hn1]
  have hb1' : 2 * (y ^ n - x ^ n) ≤ (n : ℝ) * y ^ n * (y - x) := by
    calc
      2 * (y ^ n - x ^ n) ≤ 2 * ((n : ℝ) * y ^ (n - 1) * (y - x)) := by linarith
      _ = (n : ℝ) * (2 * y ^ (n - 1)) * (y - x) := by ring
      _ ≤ (n : ℝ) * y ^ n * (y - x) := by
        gcongr
  have hcomb : 2 * ((y ^ n - x ^ n) + (y ^ (n + 1) - x ^ (n + 1))) ≤
      (3 * (n : ℝ) + 2) * y ^ n * (y - x) := by
    push_cast at hb2
    linarith
  have hcoeff : (3 * (n : ℝ) + 2) ≤ 2 * (2 : ℝ) ^ n := three_mul_add_two_le_two_pow hn
  have hx2 : (2 : ℝ) ≤ x := hx
  have hcoeff_le : (3 * (n : ℝ) + 2) * y ^ n * (y - x) ≤ 2 * (2 : ℝ) ^ n * y ^ n * (y - x) := by
    gcongr
  have hxn_strict : (2 : ℝ) ^ n * y ^ n * (y - x) ≤ x ^ n * y ^ n * (y - x) := by
    gcongr
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsub1_strict : 2 * (y ^ n - x ^ n) < (n : ℝ) * y ^ n * (y - x) := by
    have hyn1_lt : 2 * y ^ (n - 1) < y ^ n := by
      have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
      calc
        2 * y ^ (n - 1) < y * y ^ (n - 1) :=
          mul_lt_mul_of_pos_right hy2 (pow_pos hy0 _)
        _ = y ^ n := by rw [mul_comm, ← pow_succ, hn1]
    calc
      2 * (y ^ n - x ^ n) ≤ 2 * ((n : ℝ) * y ^ (n - 1) * (y - x)) := by linarith
      _ = (n : ℝ) * (2 * y ^ (n - 1)) * (y - x) := by ring
      _ < (n : ℝ) * y ^ n * (y - x) := by gcongr
  push_cast at hb2
  have hcomb_lt : 2 * ((y ^ n - x ^ n) + (y ^ (n + 1) - x ^ (n + 1))) <
      (3 * (n : ℝ) + 2) * y ^ n * (y - x) := by linarith
  have hid : (x ^ n - 1) * (y ^ (n + 1) + 1) - (y ^ n - 1) * (x ^ (n + 1) + 1) =
      (y - x) * (x ^ n * y ^ n) - ((y ^ n - x ^ n) + (y ^ (n + 1) - x ^ (n + 1))) := by
    rw [pow_succ x, pow_succ y]
    ring
  linarith

/-- The generalized Damascus sum `S_n^m(x_1, ..., x_m) = ∑_{j=1}^m (x_j^n - 1)/(x_j^{n+1} + 1)`. -/
@[expose]
noncomputable def damascusSum (m n : ℕ) (x : Fin m → ℝ) : ℝ :=
  ∑ j, damascusTerm n (x j)

theorem damascusSum_def (m n : ℕ) (x : Fin m → ℝ) :
    damascusSum m n x = ∑ j, damascusTerm n (x j) :=
  rfl

@[simp]
theorem damascusSum_ones (m n : ℕ) : damascusSum m n (fun _ ↦ 1) = 0 := by
  simp [damascusSum]

/-- Continuity of `damascusSum m n` on `[0, ∞)^m`. -/
theorem continuousOn_damascusSum (m n : ℕ) :
    ContinuousOn (damascusSum m n) {x : Fin m → ℝ | ∀ j, 0 ≤ x j} := by
  unfold damascusSum
  refine Finset.induction_on Finset.univ ?_ ?_
  · simp [continuousOn_const]
  · intro a s _ ih
    simp only [Finset.sum_insert ‹a ∉ s›]
    have ha : ContinuousOn (fun x : Fin m → ℝ ↦ damascusTerm n (x a))
        {x : Fin m → ℝ | ∀ j, 0 ≤ x j} :=
      (continuousOn_damascusTerm n).comp (continuous_apply a).continuousOn fun _ hx ↦ hx a
    exact ha.add ih

/-- The multiplicative constraint hypersurface
`H_m = { (x_1, ..., x_m) ∈ (0, ∞)^m : ∏_{j=1}^m x_j = 1 }`. -/
@[expose]
def constraintHypersurface (m : ℕ) : Set (Fin m → ℝ) :=
  {x | (∀ j, 0 < x j) ∧ ∏ j, x j = 1}

theorem constraintHypersurface_def (m : ℕ) :
    constraintHypersurface m = {x | (∀ j, 0 < x j) ∧ ∏ j, x j = 1} :=
  rfl

theorem mem_constraintHypersurface_iff {m : ℕ} {x : Fin m → ℝ} :
    x ∈ constraintHypersurface m ↔ (∀ j, 0 < x j) ∧ ∏ j, x j = 1 :=
  Iff.rfl

theorem ones_mem_constraintHypersurface (m : ℕ) :
    (fun _ : Fin m ↦ (1 : ℝ)) ∈ constraintHypersurface m := by
  simp [constraintHypersurface]

/-- The non-solution (violation) set `I_n^m = { x ∈ H_m : S_n^m(x) > 0 }`. -/
@[expose]
noncomputable def violationSet (m n : ℕ) : Set (Fin m → ℝ) :=
  {x ∈ constraintHypersurface m | 0 < damascusSum m n x}

theorem violationSet_def (m n : ℕ) :
    violationSet m n = {x ∈ constraintHypersurface m | 0 < damascusSum m n x} :=
  rfl

theorem mem_violationSet_iff {m n : ℕ} {x : Fin m → ℝ} :
    x ∈ violationSet m n ↔ x ∈ constraintHypersurface m ∧ 0 < damascusSum m n x :=
  Iff.rfl

/-! ### Low-dimensional tuple constructors and evaluation lemmas -/

/-- Pair constructor in `Fin 2 → ℝ`. -/
abbrev vec2 (x y : ℝ) : Fin 2 → ℝ := ![x, y]

/-- Triple constructor in `Fin 3 → ℝ`. -/
abbrev vec3 (x y z : ℝ) : Fin 3 → ℝ := ![x, y, z]

/-- Quadruple constructor in `Fin 4 → ℝ`. -/
abbrev vec4 (x y z w : ℝ) : Fin 4 → ℝ := ![x, y, z, w]

/-- Quintuple constructor in `Fin 5 → ℝ`. -/
abbrev vec5 (s w x y z : ℝ) : Fin 5 → ℝ := ![s, w, x, y, z]

@[simp]
theorem damascusSum_vec2 (n : ℕ) (x y : ℝ) :
    damascusSum 2 n (vec2 x y) = damascusTerm n x + damascusTerm n y := by
  simp [damascusSum, Fin.sum_univ_two]

@[simp]
theorem damascusSum_vec3 (n : ℕ) (x y z : ℝ) :
    damascusSum 3 n (vec3 x y z) =
      damascusTerm n x + damascusTerm n y + damascusTerm n z := by
  simp [damascusSum, Fin.sum_univ_three, add_assoc]

@[simp]
theorem damascusSum_vec4 (n : ℕ) (x y z w : ℝ) :
    damascusSum 4 n (vec4 x y z w) =
      damascusTerm n x + damascusTerm n y + damascusTerm n z + damascusTerm n w := by
  simp [damascusSum, Fin.sum_univ_four, add_assoc]

@[simp]
theorem damascusSum_vec5 (n : ℕ) (s w x y z : ℝ) :
    damascusSum 5 n (vec5 s w x y z) =
      damascusTerm n s + damascusTerm n w + damascusTerm n x +
        damascusTerm n y + damascusTerm n z := by
  simp [damascusSum, Fin.sum_univ_five, add_assoc]

theorem vec2_mem_constraintHypersurface_iff {x y : ℝ} :
    vec2 x y ∈ constraintHypersurface 2 ↔ 0 < x ∧ 0 < y ∧ x * y = 1 := by
  simp only [mem_constraintHypersurface_iff, Fin.forall_fin_two, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, and_assoc]

theorem vec3_mem_constraintHypersurface_iff {x y z : ℝ} :
    vec3 x y z ∈ constraintHypersurface 3 ↔ 0 < x ∧ 0 < y ∧ 0 < z ∧ x * y * z = 1 := by
  simp [mem_constraintHypersurface_iff, Fin.forall_fin_succ, Fin.prod_univ_three, mul_assoc,
    and_assoc]

theorem vec4_mem_constraintHypersurface_iff {x y z w : ℝ} :
    vec4 x y z w ∈ constraintHypersurface 4 ↔
      0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧ x * y * z * w = 1 := by
  simp [mem_constraintHypersurface_iff, Fin.forall_fin_succ, Fin.prod_univ_four, mul_assoc,
    and_assoc]

theorem vec5_mem_constraintHypersurface_iff {s w x y z : ℝ} :
    vec5 s w x y z ∈ constraintHypersurface 5 ↔
      0 < s ∧ 0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ s * w * x * y * z = 1 := by
  simp [mem_constraintHypersurface_iff, Fin.forall_fin_succ, Fin.prod_univ_five, mul_assoc,
    and_assoc]

/-! ### GA-convexity characterization, weighted Jensen inequalities, and derivative criteria -/

/-- A set `s ⊆ (0, ∞)` is geometrically convex if every element is positive and `s` is closed
under weighted geometric means `x ^ a * y ^ b` for `a, b ≥ 0` with `a + b = 1`. -/
@[expose]
def IsGeomConvexSet (s : Set ℝ) : Prop :=
  (∀ x ∈ s, 0 < x) ∧
    ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      x ^ a * y ^ b ∈ s

theorem IsGeomConvexSet.pos {s : Set ℝ} (hs : IsGeomConvexSet s) {x : ℝ} (hx : x ∈ s) : 0 < x :=
  hs.1 x hx

theorem IsGeomConvexSet.convex_preimage_exp {s : Set ℝ} (hs : IsGeomConvexSet s) :
    Convex ℝ (Real.exp ⁻¹' s) := by
  intro u hu v hv a b ha hb hab
  simp only [Set.mem_preimage] at hu hv ⊢
  have heq : Real.exp (a • u + b • v) = Real.exp u ^ a * Real.exp v ^ b := by
    simp only [smul_eq_mul]
    rw [Real.exp_add, Real.rpow_def_of_pos (Real.exp_pos u),
      Real.rpow_def_of_pos (Real.exp_pos v), Real.log_exp, Real.log_exp, mul_comm a u,
      mul_comm b v]
  rw [heq]
  exact hs.2 hu hv ha hb hab

theorem isGeomConvexSet_of_ordConnected {s : Set ℝ} (hpos : ∀ x ∈ s, 0 < x)
    (hord : s.OrdConnected) : IsGeomConvexSet s := by
  refine ⟨hpos, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases le_total x y with hxy | hyx
  · have hlo : x ≤ x ^ a * y ^ b := by
      calc
        x = x ^ (a + b) := by rw [hab, Real.rpow_one]
        _ = x ^ a * x ^ b := Real.rpow_add (hpos x hx) a b
        _ ≤ x ^ a * y ^ b := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (hpos x hx).le hxy hb) (Real.rpow_nonneg (hpos x hx).le a)
    have hhi : x ^ a * y ^ b ≤ y := by
      calc
        x ^ a * y ^ b ≤ y ^ a * y ^ b := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (hpos x hx).le hxy ha) (Real.rpow_nonneg (hpos y hy).le b)
        _ = y ^ (a + b) := (Real.rpow_add (hpos y hy) a b).symm
        _ = y := by rw [hab, Real.rpow_one]
    exact hord.out hx hy ⟨hlo, hhi⟩
  · have hlo : y ≤ x ^ a * y ^ b := by
      calc
        y = y ^ (a + b) := by rw [hab, Real.rpow_one]
        _ = y ^ a * y ^ b := Real.rpow_add (hpos y hy) a b
        _ ≤ x ^ a * y ^ b := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (hpos y hy).le hyx ha) (Real.rpow_nonneg (hpos y hy).le b)
    have hhi : x ^ a * y ^ b ≤ x := by
      calc
        x ^ a * y ^ b ≤ x ^ a * x ^ b := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (hpos y hy).le hyx hb) (Real.rpow_nonneg (hpos x hx).le a)
        _ = x ^ (a + b) := (Real.rpow_add (hpos x hx) a b).symm
        _ = x := by rw [hab, Real.rpow_one]
    exact hord.out hy hx ⟨hlo, hhi⟩

/-- A function `f : ℝ → ℝ` is GA-convex on `s ⊆ (0, ∞)` if `s` is geometrically convex and
`f (x ^ a * y ^ b) ≤ a * f x + b * f y` for all `x, y ∈ s` and `a, b ≥ 0` with `a + b = 1`. -/
@[expose]
def IsGAConvexOn (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  IsGeomConvexSet s ∧
    ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (x ^ a * y ^ b) ≤ a * f x + b * f y

/-- A function `f : ℝ → ℝ` is GA-concave on `s ⊆ (0, ∞)` if `s` is geometrically convex and
`a * f x + b * f y ≤ f (x ^ a * y ^ b)` for all `x, y ∈ s` and `a, b ≥ 0` with `a + b = 1`. -/
@[expose]
def IsGAConcaveOn (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  IsGeomConvexSet s ∧
    ∀ ⦃x : ℝ⦄, x ∈ s → ∀ ⦃y : ℝ⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a * f x + b * f y ≤ f (x ^ a * y ^ b)

theorem isGAConcaveOn_iff_neg {s : Set ℝ} {f : ℝ → ℝ} :
    IsGAConcaveOn s f ↔ IsGAConvexOn s (fun x ↦ -f x) := by
  simp only [IsGAConcaveOn, IsGAConvexOn, mul_neg, ← neg_add, neg_le_neg_iff]

/-- A function `f` on a geometrically convex interval `s ⊆ (0, ∞)` is GA-convex if and only if
`t ↦ f (Real.exp t)` is convex on `Real.exp ⁻¹' s`. -/
theorem isGAConvexOn_iff_convexOn_comp_exp {s : Set ℝ} {f : ℝ → ℝ}
    (hs : IsGeomConvexSet s) :
    IsGAConvexOn s f ↔ ConvexOn ℝ (Real.exp ⁻¹' s) (fun t ↦ f (Real.exp t)) := by
  constructor
  · rintro ⟨_, hf⟩
    refine ⟨hs.convex_preimage_exp, ?_⟩
    intro u hu v hv a b ha hb hab
    simp only [Set.mem_preimage] at hu hv
    simp only [smul_eq_mul]
    have heq : Real.exp (a * u + b * v) = Real.exp u ^ a * Real.exp v ^ b := by
      rw [Real.exp_add, Real.rpow_def_of_pos (Real.exp_pos u),
        Real.rpow_def_of_pos (Real.exp_pos v), Real.log_exp, Real.log_exp, mul_comm a u,
        mul_comm b v]
    rw [heq]
    exact hf hu hv ha hb hab
  · rintro ⟨_, hf⟩
    refine ⟨hs, ?_⟩
    intro x hx y hy a b ha hb hab
    have hx' : Real.log x ∈ Real.exp ⁻¹' s := by
      change Real.exp (Real.log x) ∈ s
      rwa [Real.exp_log (hs.pos hx)]
    have hy' : Real.log y ∈ Real.exp ⁻¹' s := by
      change Real.exp (Real.log y) ∈ s
      rwa [Real.exp_log (hs.pos hy)]
    have h := hf hx' hy' ha hb hab
    simp only [smul_eq_mul, Real.exp_log (hs.pos hx), Real.exp_log (hs.pos hy)] at h
    have heq : Real.exp (a * Real.log x + b * Real.log y) = x ^ a * y ^ b := by
      rw [Real.exp_add, Real.rpow_def_of_pos (hs.pos hx),
        Real.rpow_def_of_pos (hs.pos hy), mul_comm a (Real.log x),
        mul_comm b (Real.log y)]
    rwa [heq] at h

/-- Weighted geometric-arithmetic Jensen inequality for a GA-convex function `H` on a
geometrically convex set `s ⊆ (0, ∞)`. -/
theorem gaConvexOn_le_weighted_prod {ι : Type*} {s : Set ℝ} {H : ℝ → ℝ}
    (hH : IsGAConvexOn s H) (t : Finset ι) (w α : ι → ℝ)
    (hw0 : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1) (hα : ∀ i ∈ t, α i ∈ s) :
    H (∏ i ∈ t, α i ^ w i) ≤ ∑ i ∈ t, w i * H (α i) := by
  have hconv : ConvexOn ℝ (Real.exp ⁻¹' s) (fun u ↦ H (Real.exp u)) :=
    (isGAConvexOn_iff_convexOn_comp_exp hH.1).mp hH
  have hlog_mem : ∀ i ∈ t, Real.log (α i) ∈ Real.exp ⁻¹' s := by
    intro i hi
    simp only [Set.mem_preimage]
    rw [Real.exp_log (hH.1.pos (hα i hi))]
    exact hα i hi
  have hjensen := hconv.map_sum_le hw0 hw1 hlog_mem
  simp only [smul_eq_mul] at hjensen
  have hsum_eq : ∑ i ∈ t, w i * H (Real.exp (Real.log (α i))) = ∑ i ∈ t, w i * H (α i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Real.exp_log (hH.1.pos (hα i hi))]
  have hexp_eq : Real.exp (∑ i ∈ t, w i * Real.log (α i)) = ∏ i ∈ t, α i ^ w i := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [mul_comm, ← Real.rpow_def_of_pos (hH.1.pos (hα i hi)) (w i)]
  rw [hsum_eq, hexp_eq] at hjensen
  exact hjensen

/-- Weighted geometric-arithmetic Jensen inequality for a GA-concave function `H` on a
geometrically convex set `s ⊆ (0, ∞)`. -/
theorem gaConcaveOn_weighted_prod_le {ι : Type*} {s : Set ℝ} {H : ℝ → ℝ}
    (hH : IsGAConcaveOn s H) (t : Finset ι) (w α : ι → ℝ)
    (hw0 : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1) (hα : ∀ i ∈ t, α i ∈ s) :
    ∑ i ∈ t, w i * H (α i) ≤ H (∏ i ∈ t, α i ^ w i) := by
  have h := gaConvexOn_le_weighted_prod (isGAConcaveOn_iff_neg.mp hH) t w α hw0 hw1 hα
  simp only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at h
  exact h

private lemma exp_mem_interior_of_mem_interior_preimage {s : Set ℝ} {t : ℝ}
    (ht : t ∈ interior (Real.exp ⁻¹' s)) : Real.exp t ∈ interior s := by
  rw [mem_interior_iff_mem_nhds] at ht ⊢
  have hlog : Real.log ⁻¹' (Real.exp ⁻¹' s) ∈ nhds (Real.exp t) := by
    have hcont : ContinuousAt Real.log (Real.exp t) :=
      Real.continuousAt_log (Real.exp_pos t).ne'
    have hpre : Real.log ⁻¹' (Real.exp ⁻¹' s) ∈ nhds (Real.exp t) := by
      have := hcont.preimage_mem_nhds (by simpa [Real.log_exp] using ht)
      exact this
    exact hpre
  have hpos : Set.Ioi (0 : ℝ) ∈ nhds (Real.exp t) :=
    isOpen_Ioi.mem_nhds (Real.exp_pos t)
  refine Filter.mem_of_superset (Filter.inter_mem hpos hlog) ?_
  intro y hy
  have hy' : Real.exp (Real.log y) ∈ s := hy.2
  rwa [Real.exp_log hy.1] at hy'

/-- Second-derivative criterion for GA-convexity on a geometrically convex interval `s ⊆ (0, ∞)`:
if `f` is continuous on `s`, twice differentiable on `interior s`, and satisfies
`f'(x) + x f''(x) ≥ 0` on `interior s`, then `f` is GA-convex on `s`. -/
theorem isGAConvexOn_of_deriv_add_mul_deriv_deriv_nonneg {s : Set ℝ} {f : ℝ → ℝ}
    (hs : IsGeomConvexSet s) (hcont : ContinuousOn f s)
    (hdiff1 : DifferentiableOn ℝ f (interior s))
    (hdiff2 : DifferentiableOn ℝ (deriv f) (interior s))
    (hnonneg : ∀ x ∈ interior s, 0 ≤ deriv f x + x * deriv (deriv f) x) :
    IsGAConvexOn s f := by
  rw [isGAConvexOn_iff_convexOn_comp_exp hs]
  let g : ℝ → ℝ := fun u ↦ f (Real.exp u)
  have hg_cont : ContinuousOn g (Real.exp ⁻¹' s) :=
    hcont.comp Real.continuous_exp.continuousOn fun _ hu ↦ hu
  have hg_hasDeriv : ∀ t ∈ interior (Real.exp ⁻¹' s),
      HasDerivAt g (deriv f (Real.exp t) * Real.exp t) t := by
    intro t ht
    have hmem : Real.exp t ∈ interior s := exp_mem_interior_of_mem_interior_preimage ht
    have hf_at : DifferentiableAt ℝ f (Real.exp t) :=
      (hdiff1 (Real.exp t) hmem).differentiableAt (isOpen_interior.mem_nhds hmem)
    exact hf_at.hasDerivAt.comp t (Real.hasDerivAt_exp t)
  have hg_diff1 : DifferentiableOn ℝ g (interior (Real.exp ⁻¹' s)) := fun t ht ↦
    (hg_hasDeriv t ht).differentiableAt.differentiableWithinAt
  have hg_hasDeriv2 : ∀ t ∈ interior (Real.exp ⁻¹' s),
      HasDerivAt (deriv g)
        ((deriv (deriv f) (Real.exp t) * Real.exp t) * Real.exp t +
          deriv f (Real.exp t) * Real.exp t) t := by
    intro t ht
    have hmem : Real.exp t ∈ interior s := exp_mem_interior_of_mem_interior_preimage ht
    have hdiff2_at : DifferentiableAt ℝ (deriv f) (Real.exp t) :=
      (hdiff2 (Real.exp t) hmem).differentiableAt (isOpen_interior.mem_nhds hmem)
    have hprod : HasDerivAt (fun u ↦ deriv f (Real.exp u) * Real.exp u)
        ((deriv (deriv f) (Real.exp t) * Real.exp t) * Real.exp t +
          deriv f (Real.exp t) * Real.exp t) t :=
      (hdiff2_at.hasDerivAt.comp t (Real.hasDerivAt_exp t)).mul (Real.hasDerivAt_exp t)
    have hEq : deriv g =ᶠ[nhds t] fun u ↦ deriv f (Real.exp u) * Real.exp u := by
      filter_upwards [isOpen_interior.mem_nhds ht] with u hu
      exact (hg_hasDeriv u hu).deriv
    exact hprod.congr_of_eventuallyEq hEq
  have hg_diff2 : DifferentiableOn ℝ (deriv g) (interior (Real.exp ⁻¹' s)) := fun t ht ↦
    (hg_hasDeriv2 t ht).differentiableAt.differentiableWithinAt
  refine convexOn_of_deriv2_nonneg hs.convex_preimage_exp hg_cont hg_diff1 hg_diff2 ?_
  intro t ht
  have hmem : Real.exp t ∈ interior s := exp_mem_interior_of_mem_interior_preimage ht
  have hd2 : (deriv^[2] g) t =
      Real.exp t * (deriv f (Real.exp t) + Real.exp t * deriv (deriv f) (Real.exp t)) := by
    change deriv (deriv g) t = _
    rw [(hg_hasDeriv2 t ht).deriv]
    ring
  rw [hd2]
  exact mul_nonneg (Real.exp_pos t).le (hnonneg (Real.exp t) hmem)

/-- Second-derivative criterion for GA-concavity on a geometrically convex interval `s ⊆ (0, ∞)`:
if `f` is continuous on `s`, twice differentiable on `interior s`, and satisfies
`f'(x) + x f''(x) ≤ 0` on `interior s`, then `f` is GA-concave on `s`. -/
theorem isGAConcaveOn_of_deriv_add_mul_deriv_deriv_nonpos {s : Set ℝ} {f : ℝ → ℝ}
    (hs : IsGeomConvexSet s) (hcont : ContinuousOn f s)
    (hdiff1 : DifferentiableOn ℝ f (interior s))
    (hdiff2 : DifferentiableOn ℝ (deriv f) (interior s))
    (hnonpos : ∀ x ∈ interior s, deriv f x + x * deriv (deriv f) x ≤ 0) :
    IsGAConcaveOn s f := by
  rw [isGAConcaveOn_iff_neg]
  have hneg_deriv : deriv (fun y ↦ -f y) = fun y ↦ -deriv f y := by
    ext y
    exact deriv.neg
  refine isGAConvexOn_of_deriv_add_mul_deriv_deriv_nonneg hs hcont.neg hdiff1.neg ?_ ?_
  · rw [hneg_deriv]
    exact hdiff2.neg
  · intro x hx
    rw [hneg_deriv]
    have h2 : deriv (fun y ↦ -deriv f y) x = -deriv (deriv f) x := deriv.neg
    rw [h2]
    linarith [hnonpos x hx]

/-! ### Open nesting conjecture for m = 3 -/

/-- Conjecture (`\label{chainofsubset}`): for every positive integer `n ≥ 1`, the violation set
`I_n^3` is contained in `I_{n+1}^3`. -/
@[expose]
def chainOfSubsetsConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → violationSet 3 n ⊆ violationSet 3 (n + 1)

theorem chainOfSubsetsConjecture_def :
    chainOfSubsetsConjecture = (∀ n : ℕ, 1 ≤ n → violationSet 3 n ⊆ violationSet 3 (n + 1)) :=
  rfl

theorem chainOfSubsetsConjecture_iff :
    chainOfSubsetsConjecture ↔ ∀ n : ℕ, 1 ≤ n → violationSet 3 n ⊆ violationSet 3 (n + 1) :=
  Iff.rfl

end Papers.arxiv_2601_00916
