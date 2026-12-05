module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pahan Dewasurendra, Subhashini
   Jayawardhana, "Self-Bounding Regret Matching+ in Potential Games and Product-Simplex
   Optimization", arXiv:2608.17417, https://arxiv.org/abs/2608.17417. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.MixedStrategy
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Self-Bounding Regret Matching+

This module provides the foundational definitions and elementary norm, simplex, and smoothness
lemmas used throughout the formalization of *Self-Bounding Regret Matching+ in Potential Games
and Product-Simplex Optimization* (`arXiv:2608.17417`).

## Main definitions

* `Papers.arxiv_2608_17417.l1Norm`, `l2Norm`, `linfNorm`: finite-dimensional `ℓ₁`, `ℓ₂`, and
  `ℓ_∞` norms on `ι → ℝ`.
* `Papers.arxiv_2608_17417.posPart`, `normalizeVec`: positive truncation `[v]_+` and
  `ℓ₁`-normalization with fallback at the origin.
* `Papers.arxiv_2608_17417.rmPlusGain`, `rmPlusNextState`, `rmPlusNextStrategy`,
  `rmPlusForwardGain`, `rmPlusStepIncrement`: one-step Regret Matching+ (RM+) quantities.
* `Papers.arxiv_2608_17417.IsConsistentRegretState`: consistency invariant for an RM+
  regret-state and strategy pair `(r, x)`.
* `Papers.arxiv_2608_17417.rmPlusIter`, `rmPlusState`, `rmPlusStrategy`, `rmPlusRegret`,
  `rmPlusForwardGainAt`: RM+ trajectory along a utility sequence `u : ℕ → ι → ℝ`.
* `Papers.arxiv_2608_17417.simplexSet`: the standard simplex in `EuclideanSpace ℝ ι`.

## Main results

* `Papers.arxiv_2608_17417.l1Norm_normalize_sub_le`: `ℓ₁`-Lipschitz bound for normalization
  (`eq:normlip`, Appendix C).
* `Papers.arxiv_2608_17417.simplex_l2Norm_sub_le_sqrt_two`: Euclidean diameter bound `≤ √2`
  on the probability simplex.
* `Papers.arxiv_2608_17417.smooth_lower_bound_on_convex`: quadratic lower bound for a
  differentiable function with `L`-Lipschitz gradient on a convex subset of a real Hilbert space.
-/

public section

namespace Papers.arxiv_2608_17417

open Finset Cslib.GameTheory
open scoped RealInnerProductSpace

section Norms

variable {ι : Type*} [Fintype ι]

/-- The `ℓ₁` norm `∑ a, |v a|` of a finite-dimensional real vector `v : ι → ℝ`. -/
def l1Norm (v : ι → ℝ) : ℝ :=
  ∑ a, |v a|

/-- The `ℓ₂` (Euclidean) norm `√(∑ a, (v a)^2)` of a finite-dimensional real vector `v : ι → ℝ`. -/
noncomputable def l2Norm (v : ι → ℝ) : ℝ :=
  Real.sqrt (∑ a, v a ^ 2)

/-- The `ℓ_∞` (supremum) norm `max_a |v a|` of a finite-dimensional real vector `v : ι → ℝ`,
defined as `0` when `ι` is empty. -/
noncomputable def linfNorm (v : ι → ℝ) : ℝ :=
  if h : (univ : Finset ι).Nonempty then univ.sup' h (fun a ↦ |v a|) else 0

/-- The `ℓ₁` norm is nonnegative. -/
theorem l1Norm_nonneg (v : ι → ℝ) : 0 ≤ l1Norm v :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The `ℓ₂` norm is nonnegative. -/
theorem l2Norm_nonneg (v : ι → ℝ) : 0 ≤ l2Norm v :=
  Real.sqrt_nonneg _

/-- The `ℓ_∞` norm is nonnegative. -/
theorem linfNorm_nonneg (v : ι → ℝ) : 0 ≤ linfNorm v := by
  unfold linfNorm
  split_ifs with h
  · obtain ⟨a, ha⟩ := h
    exact (abs_nonneg (v a)).trans (le_sup' (fun b ↦ |v b|) ha)
  · exact le_rfl

/-- For a nonnegative vector, `l1Norm v = ∑ a, v a`. -/
theorem l1Norm_of_nonneg {v : ι → ℝ} (hv : ∀ a, 0 ≤ v a) :
    l1Norm v = ∑ a, v a :=
  sum_congr rfl fun a _ ↦ abs_of_nonneg (hv a)

/-- The `ℓ₁` norm of `0` is `0`. -/
@[simp]
theorem l1Norm_zero : l1Norm (0 : ι → ℝ) = 0 := by
  simp [l1Norm]

/-- The `ℓ₂` norm of `0` is `0`. -/
@[simp]
theorem l2Norm_zero : l2Norm (0 : ι → ℝ) = 0 := by
  simp [l2Norm]

/-- The `ℓ_∞` norm of `0` is `0`. -/
@[simp]
theorem linfNorm_zero : linfNorm (0 : ι → ℝ) = 0 := by
  unfold linfNorm
  split_ifs with h
  · exact le_antisymm (sup'_le h _ fun _ _ ↦ by simp)
      (let ⟨a, ha⟩ := h; le_sup' (fun b ↦ |(0 : ι → ℝ) b|) ha |> le_trans (by simp))
  · rfl

/-- The squared `ℓ₂` norm equals the sum of squared coordinates. -/
theorem l2Norm_sq (v : ι → ℝ) : l2Norm v ^ 2 = ∑ a, v a ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Formula for `l2Norm` as the square root of the sum of squares. -/
theorem l2Norm_eq_sqrt (v : ι → ℝ) : l2Norm v = Real.sqrt (∑ a, v a ^ 2) := by
  rfl

/-- Formula for `l1Norm` as the sum of absolute coordinates. -/
theorem l1Norm_eq_sum (v : ι → ℝ) : l1Norm v = ∑ a, |v a| := by
  rfl

/-- Symmetry of `linfNorm` under subtraction. -/
theorem linfNorm_sub_comm (u v : ι → ℝ) : linfNorm (u - v) = linfNorm (v - u) := by
  unfold linfNorm
  split_ifs with h
  · exact congrArg (univ.sup' h) (funext fun a ↦ abs_sub_comm (u a) (v a))
  · rfl

/-- `l2Norm v` agrees with the `EuclideanSpace ℝ ι` norm of `WithLp.toLp 2 v`. -/
theorem l2Norm_eq_euclideanNorm (v : ι → ℝ) :
    l2Norm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ := by
  rw [l2Norm, EuclideanSpace.norm_eq]
  congr 1
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- `l2Norm v = 0` iff `v = 0`. -/
theorem l2Norm_eq_zero_iff {v : ι → ℝ} : l2Norm v = 0 ↔ v = 0 := by
  rw [l2Norm_eq_euclideanNorm, norm_eq_zero]
  constructor
  · intro h
    funext a
    exact congrArg (fun w : EuclideanSpace ℝ ι ↦ w.ofLp a) h
  · intro h
    subst h
    rfl

/-- `0 < l2Norm v` iff `v ≠ 0`. -/
theorem l2Norm_pos_iff {v : ι → ℝ} : 0 < l2Norm v ↔ v ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, l2Norm_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨l2Norm_nonneg v, h⟩⟩

/-- `l1Norm v = 0` iff `v = 0`. -/
theorem l1Norm_eq_zero_iff {v : ι → ℝ} : l1Norm v = 0 ↔ v = 0 := by
  unfold l1Norm
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp [funext_iff]

/-- For a nonnegative vector `v`, `0 < ∑ a, v a` iff `v ≠ 0`. -/
theorem sum_pos_iff_ne_zero_of_nonneg {v : ι → ℝ} (hv : ∀ a, 0 ≤ v a) :
    0 < ∑ a, v a ↔ v ≠ 0 := by
  rw [← l1Norm_of_nonneg hv, lt_iff_le_and_ne, ne_comm, ne_eq, l1Norm_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨l1Norm_nonneg v, h⟩⟩

/-- Symmetry of `l1Norm` under subtraction. -/
theorem l1Norm_sub_comm (u v : ι → ℝ) : l1Norm (u - v) = l1Norm (v - u) :=
  sum_congr rfl fun a _ ↦ abs_sub_comm (u a) (v a)

/-- Symmetry of `l2Norm` under subtraction. -/
theorem l2Norm_sub_comm (u v : ι → ℝ) : l2Norm (u - v) = l2Norm (v - u) := by
  unfold l2Norm
  congr 1
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [Pi.sub_apply]
  ring

/-- Positive homogeneity of `l2Norm`. -/
theorem l2Norm_smul (c : ℝ) (v : ι → ℝ) : l2Norm (c • v) = |c| * l2Norm v := by
  rw [l2Norm_eq_euclideanNorm, l2Norm_eq_euclideanNorm]
  have h : (WithLp.toLp 2 (c • v) : EuclideanSpace ℝ ι) = c • WithLp.toLp 2 v := rfl
  rw [h, norm_smul, Real.norm_eq_abs]

/-- Positive homogeneity of `l1Norm`. -/
theorem l1Norm_smul (c : ℝ) (v : ι → ℝ) : l1Norm (c • v) = |c| * l1Norm v := by
  simp only [l1Norm, Pi.smul_apply, smul_eq_mul, abs_mul, mul_sum]

/-- Triangle inequality for `l1Norm`. -/
theorem l1Norm_add_le (u v : ι → ℝ) : l1Norm (u + v) ≤ l1Norm u + l1Norm v := by
  unfold l1Norm
  rw [← sum_add_distrib]
  exact sum_le_sum fun a _ ↦ abs_add_le (u a) (v a)

/-- Every coordinate satisfies `|v a| ≤ linfNorm v`. -/
theorem abs_le_linfNorm (v : ι → ℝ) (a : ι) : |v a| ≤ linfNorm v := by
  unfold linfNorm
  rw [dite_eq_left ⟨a, mem_univ a⟩]
  exact le_sup' (fun b ↦ |v b|) (mem_univ a)

/-- If every coordinate satisfies `|v a| ≤ C` (with `0 ≤ C`), then `linfNorm v ≤ C`. -/
theorem linfNorm_le_of_forall_abs_le {v : ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ a, |v a| ≤ C) : linfNorm v ≤ C := by
  unfold linfNorm
  split_ifs with h
  · exact sup'_le h _ fun a _ ↦ hv a
  · exact hC

/-- For a nonnegative vector on a nonempty index type, `linfNorm v = univ.sup' _ v`. -/
theorem linfNorm_eq_sup'_of_nonneg [Nonempty ι] {v : ι → ℝ} (hv : ∀ a, 0 ≤ v a) :
    linfNorm v = univ.sup' univ_nonempty v := by
  unfold linfNorm
  rw [dite_eq_left univ_nonempty]
  exact congrArg (univ.sup' univ_nonempty) (funext fun a ↦ abs_of_nonneg (hv a))

/-- Coordinatewise bound `|v a| ≤ l2Norm v`. -/
theorem abs_le_l2Norm (v : ι → ℝ) (a : ι) : |v a| ≤ l2Norm v := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (fun b _ ↦ sq_nonneg (v b)) (mem_univ a))

/-- `linfNorm v ≤ l2Norm v`. -/
theorem linfNorm_le_l2Norm (v : ι → ℝ) : linfNorm v ≤ l2Norm v :=
  linfNorm_le_of_forall_abs_le (l2Norm_nonneg v) (abs_le_l2Norm v)

/-- `l2Norm v ≤ l1Norm v`. -/
theorem l2Norm_le_l1Norm (v : ι → ℝ) : l2Norm v ≤ l1Norm v := by
  rw [l2Norm, Real.sqrt_le_iff]
  refine ⟨l1Norm_nonneg v, ?_⟩
  unfold l1Norm
  have hsq : ∑ a, v a ^ 2 = ∑ a, |v a| ^ 2 :=
    sum_congr rfl fun a _ ↦ (sq_abs (v a)).symm
  rw [hsq]
  exact sum_sq_le_sq_sum_of_nonneg fun a _ ↦ abs_nonneg (v a)

/-- Cauchy–Schwarz bound `l1Norm v ≤ √(card ι) * l2Norm v`. -/
theorem l1Norm_le_sqrt_card_mul_l2Norm (v : ι → ℝ) :
    l1Norm v ≤ Real.sqrt (Fintype.card ι : ℝ) * l2Norm v := by
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun _ ↦ (1 : ℝ)) (fun a ↦ |v a|)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hlhs : 0 ≤ l1Norm v := l1Norm_nonneg v
  have hrhs : 0 ≤ Real.sqrt (Fintype.card ι : ℝ) * l2Norm v :=
    mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg v)
  rw [← sq_le_sq₀ hlhs hrhs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), l2Norm_sq]
  exact hcs

/-- Cauchy–Schwarz inequality for finite-dimensional real vectors. -/
theorem abs_sum_mul_le_l2Norm_mul (u v : ι → ℝ) :
    |∑ a, u a * v a| ≤ l2Norm u * l2Norm v := by
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset ι) u v
  have hrhs : 0 ≤ l2Norm u * l2Norm v := mul_nonneg (l2Norm_nonneg u) (l2Norm_nonneg v)
  rw [← sq_le_sq₀ (abs_nonneg _) hrhs, sq_abs, mul_pow, l2Norm_sq, l2Norm_sq]
  exact hcs

/-- Hölder bound `|∑ a, x a * v a| ≤ linfNorm v` for a mixed strategy `x`. -/
theorem abs_sum_mul_le_linfNorm_of_isMixedStrategy {x : ι → ℝ} (hx : IsMixedStrategy x)
    (v : ι → ℝ) : |∑ a, x a * v a| ≤ linfNorm v := by
  calc |∑ a, x a * v a|
      ≤ ∑ a, |x a * v a| := abs_sum_le_sum_abs _ _
    _ = ∑ a, x a * |v a| := sum_congr rfl fun a _ ↦ by
        rw [abs_mul, abs_of_nonneg (hx.nonneg a)]
    _ ≤ ∑ a, x a * linfNorm v := sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (abs_le_linfNorm v a) (hx.nonneg a)
    _ = linfNorm v := by rw [← sum_mul, hx.sum_eq_one, one_mul]

/-- The Euclidean diameter of the probability simplex is at most `√2`. -/
theorem simplex_l2Norm_sub_le_sqrt_two {x y : ι → ℝ}
    (hx : IsMixedStrategy x) (hy : IsMixedStrategy y) :
    l2Norm (x - y) ≤ Real.sqrt 2 := by
  rw [l2Norm, Real.sqrt_le_sqrt_iff (by norm_num)]
  calc ∑ a, (x a - y a) ^ 2
      ≤ ∑ a, (x a ^ 2 + y a ^ 2) := sum_le_sum fun a _ ↦ by
        have hxy : 0 ≤ 2 * x a * y a := by
          have := hx.nonneg a
          have := hy.nonneg a
          positivity
        nlinarith
    _ = (∑ a, x a ^ 2) + ∑ a, y a ^ 2 := sum_add_distrib
    _ ≤ (∑ a, x a) ^ 2 + (∑ a, y a) ^ 2 := add_le_add
        (sum_sq_le_sq_sum_of_nonneg fun a _ ↦ hx.nonneg a)
        (sum_sq_le_sq_sum_of_nonneg fun a _ ↦ hy.nonneg a)
    _ = 2 := by rw [hx.sum_eq_one, hy.sum_eq_one]; norm_num

/-- Equation (18) (`eq:normlip`, Appendix C): for nonzero nonnegative vectors `r, r' : ι → ℝ`
with `ℓ₁` sums `s, s'`,
`‖r / s - r' / s'‖₁ ≤ ‖r - r'‖₁ * (1 / s + 1 / s')`. -/
theorem l1Norm_normalize_sub_le {r r' : ι → ℝ}
    (hr : ∀ a, 0 ≤ r a) (hr' : ∀ a, 0 ≤ r' a)
    (hs : 0 < ∑ a, r a) (hs' : 0 < ∑ a, r' a) :
    l1Norm ((∑ a, r a)⁻¹ • r - (∑ a, r' a)⁻¹ • r') ≤
      l1Norm (r - r') * ((∑ a, r a)⁻¹ + (∑ a, r' a)⁻¹) := by
  set s := ∑ a, r a
  set s' := ∑ a, r' a
  have hbound : ∀ u v : ι → ℝ, (∀ a, 0 ≤ u a) → (∀ a, 0 ≤ v a) →
      0 < ∑ a, u a → 0 < ∑ a, v a →
      l1Norm ((∑ a, u a)⁻¹ • u - (∑ a, v a)⁻¹ • v) ≤
        2 * (∑ a, u a)⁻¹ * l1Norm (u - v) := by
    intro u v hu hv hsu hsv
    set su := ∑ a, u a
    set sv := ∑ a, v a
    have hdiff : ∀ a, su⁻¹ * u a - sv⁻¹ * v a =
        su⁻¹ * (u a - v a) + (sv - su) * (su⁻¹ * (sv⁻¹ * v a)) := fun a ↦ by
      field_simp [hsu.ne', hsv.ne']
      ring
    have habs_s : |sv - su| ≤ l1Norm (u - v) := by
      have : sv - su = ∑ a, (v a - u a) := by simp [su, sv, sum_sub_distrib]
      rw [this, l1Norm_sub_comm]
      exact abs_sum_le_sum_abs _ _
    calc l1Norm (su⁻¹ • u - sv⁻¹ • v)
        = ∑ a, |su⁻¹ * u a - sv⁻¹ * v a| := rfl
      _ ≤ ∑ a, (|su⁻¹ * (u a - v a)| + |(sv - su) * (su⁻¹ * (sv⁻¹ * v a))|) :=
          sum_le_sum fun a _ ↦ by rw [hdiff a]; exact abs_add_le _ _
      _ = (∑ a, su⁻¹ * |u a - v a|) + ∑ a, |sv - su| * su⁻¹ * sv⁻¹ * v a := by
          rw [sum_add_distrib]
          congr 1
          · refine sum_congr rfl fun a _ ↦ ?_
            rw [abs_mul, abs_of_pos (inv_pos.2 hsu)]
          · refine sum_congr rfl fun a _ ↦ ?_
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hsu),
              abs_of_pos (inv_pos.2 hsv), abs_of_nonneg (hv a)]
            ring
      _ = su⁻¹ * l1Norm (u - v) + |sv - su| * su⁻¹ * (sv⁻¹ * sv) := by
          rw [← mul_sum, ← mul_sum]
          simp only [l1Norm, Pi.sub_apply, sv]
          ring
      _ = su⁻¹ * l1Norm (u - v) + |sv - su| * su⁻¹ := by
          rw [inv_mul_cancel₀ hsv.ne', mul_one]
      _ ≤ su⁻¹ * l1Norm (u - v) + l1Norm (u - v) * su⁻¹ := by
          gcongr
      _ = 2 * su⁻¹ * l1Norm (u - v) := by ring
  have h1 := hbound r r' hr hr' hs hs'
  have h2 := hbound r' r hr' hr hs' hs
  rw [l1Norm_sub_comm (s'⁻¹ • r') (s⁻¹ • r), l1Norm_sub_comm r' r] at h2
  linarith

/-- One-sided sharper `ℓ₁` normalization bound using only `s' = ∑ a, r' a`. -/
theorem l1Norm_normalize_sub_le_two_div {r r' : ι → ℝ}
    (hr : ∀ a, 0 ≤ r a)
    (hs : 0 < ∑ a, r a) (hs' : 0 < ∑ a, r' a) :
    l1Norm ((∑ a, r a)⁻¹ • r - (∑ a, r' a)⁻¹ • r') ≤
      2 * (∑ a, r' a)⁻¹ * l1Norm (r - r') := by
  have hdiff : ∀ a, (∑ b, r' b)⁻¹ * r' a - (∑ b, r b)⁻¹ * r a =
      (∑ b, r' b)⁻¹ * (r' a - r a) +
        ((∑ b, r b) - ∑ b, r' b) * ((∑ b, r' b)⁻¹ * ((∑ b, r b)⁻¹ * r a)) := fun a ↦ by
    field_simp [hs.ne', hs'.ne']
    ring
  have habs_s : |(∑ b, r b) - ∑ b, r' b| ≤ l1Norm (r - r') := by
    have : (∑ b, r b) - ∑ b, r' b = ∑ b, (r b - r' b) := by simp [sum_sub_distrib]
    rw [this]
    exact abs_sum_le_sum_abs _ _
  rw [l1Norm_sub_comm]
  calc l1Norm ((∑ b, r' b)⁻¹ • r' - (∑ b, r b)⁻¹ • r)
      = ∑ a, |(∑ b, r' b)⁻¹ * r' a - (∑ b, r b)⁻¹ * r a| := rfl
    _ ≤ ∑ a, (|(∑ b, r' b)⁻¹ * (r' a - r a)| +
          |((∑ b, r b) - ∑ b, r' b) * ((∑ b, r' b)⁻¹ * ((∑ b, r b)⁻¹ * r a))|) :=
        sum_le_sum fun a _ ↦ by rw [hdiff a]; exact abs_add_le _ _
    _ = (∑ a, (∑ b, r' b)⁻¹ * |r' a - r a|) +
          ∑ a, |(∑ b, r b) - ∑ b, r' b| * (∑ b, r' b)⁻¹ * (∑ b, r b)⁻¹ * r a := by
        rw [sum_add_distrib]
        congr 1
        · refine sum_congr rfl fun a _ ↦ ?_
          rw [abs_mul, abs_of_pos (inv_pos.2 hs')]
        · refine sum_congr rfl fun a _ ↦ ?_
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hs'),
            abs_of_pos (inv_pos.2 hs), abs_of_nonneg (hr a)]
          ring
    _ = (∑ b, r' b)⁻¹ * l1Norm (r' - r) +
          |(∑ b, r b) - ∑ b, r' b| * (∑ b, r' b)⁻¹ * ((∑ b, r b)⁻¹ * ∑ a, r a) := by
        rw [← mul_sum, ← mul_sum]
        simp only [l1Norm, Pi.sub_apply]
        ring
    _ = (∑ b, r' b)⁻¹ * l1Norm (r - r') + |(∑ b, r b) - ∑ b, r' b| * (∑ b, r' b)⁻¹ := by
        rw [l1Norm_sub_comm r' r, inv_mul_cancel₀ hs.ne', mul_one]
    _ ≤ (∑ b, r' b)⁻¹ * l1Norm (r - r') + l1Norm (r - r') * (∑ b, r' b)⁻¹ := by
        gcongr
    _ = 2 * (∑ b, r' b)⁻¹ * l1Norm (r - r') := by ring

end Norms

section PosPart

variable {ι : Type*}

/-- Componentwise positive truncation `[v]_+`. -/
def posPart (v : ι → ℝ) (a : ι) : ℝ :=
  max 0 (v a)

/-- `posPart v a` is nonnegative. -/
theorem posPart_nonneg (v : ι → ℝ) (a : ι) : 0 ≤ posPart v a :=
  le_max_left 0 (v a)

/-- `v a ≤ posPart v a`. -/
theorem le_posPart (v : ι → ℝ) (a : ι) : v a ≤ posPart v a :=
  le_max_right 0 (v a)

/-- When `posPart v a > 0`, `posPart v a = v a`. -/
theorem posPart_eq_of_pos {v : ι → ℝ} {a : ι} (h : 0 < posPart v a) :
    posPart v a = v a := by
  unfold posPart at h ⊢
  rcases max_choice 0 (v a) with hm | hm
  · linarith
  · exact hm

/-- When `0 ≤ v a`, `posPart v a = v a`. -/
theorem posPart_eq_of_nonneg {v : ι → ℝ} {a : ι} (h : 0 ≤ v a) :
    posPart v a = v a :=
  max_eq_right h

end PosPart

section RMPlus

variable {ι : Type*} [Fintype ι]

/-- `ℓ₁`-normalization of a vector `r` with fallback strategy `fallback` when `∑ a, r a = 0`. -/
noncomputable def normalizeVec (r fallback : ι → ℝ) : ι → ℝ :=
  by
    classical
    exact if ∑ a, r a = 0 then fallback else (∑ a, r a)⁻¹ • r

/-- If `r ≥ 0` and `r ≠ 0`, `normalizeVec r fallback = (∑ a, r a)⁻¹ • r`. -/
theorem normalizeVec_of_ne_zero {r fallback : ι → ℝ} (hr : ∀ a, 0 ≤ r a) (hne : r ≠ 0) :
    normalizeVec r fallback = (∑ a, r a)⁻¹ • r := by
  unfold normalizeVec
  have hpos : 0 < ∑ a, r a := (sum_pos_iff_ne_zero_of_nonneg hr).2 hne
  exact ite_eq_right hpos.ne'

/-- If `r = 0`, `normalizeVec r fallback = fallback`. -/
theorem normalizeVec_zero (fallback : ι → ℝ) :
    normalizeVec (0 : ι → ℝ) fallback = fallback := by
  unfold normalizeVec
  simp

/-- Normalization preserves mixed strategies when `r ≥ 0` and `fallback` is a mixed strategy. -/
theorem isMixedStrategy_normalizeVec {r fallback : ι → ℝ}
    (hr : ∀ a, 0 ≤ r a) (hf : IsMixedStrategy fallback) :
    IsMixedStrategy (normalizeVec r fallback) := by
  by_cases hne : r = 0
  · subst hne
    simpa [normalizeVec_zero] using hf
  · rw [normalizeVec_of_ne_zero hr hne]
    exact isMixedStrategy_inv_sum_smul hr hne

/-- The instantaneous regret (centered utility) vector `g_t = u_t - ⟨x_t, u_t⟩ 1`. -/
def rmPlusGain (x u : ι → ℝ) (a : ι) : ℝ :=
  u a - ∑ b, x b * u b

/-- Coordinate formula for `rmPlusGain`. -/
theorem rmPlusGain_apply (x u : ι → ℝ) (a : ι) :
    rmPlusGain x u a = u a - ∑ b, x b * u b := by
  rfl

/-- Orthogonality `⟨x, g⟩ = 0` for any mixed strategy `x`. -/
theorem sum_mul_rmPlusGain_eq_zero {x : ι → ℝ} (hx : IsMixedStrategy x) (u : ι → ℝ) :
    ∑ a, x a * rmPlusGain x u a = 0 := by
  simp only [rmPlusGain, mul_sub, sum_sub_distrib, ← sum_mul, hx.sum_eq_one, one_mul, sub_self]

/-- Shift invariance of `rmPlusGain` under adding a constant multiple of `1` to `u`. -/
theorem rmPlusGain_add_const {x : ι → ℝ} (hx : IsMixedStrategy x) (u : ι → ℝ) (c : ℝ) :
    rmPlusGain x (fun a ↦ u a + c) = rmPlusGain x u := by
  funext a
  simp only [rmPlusGain, mul_add, sum_add_distrib, ← sum_mul, hx.sum_eq_one, one_mul]
  ring

/-- Next RM+ regret state `r_t = [r_{t-1} + g_t]_+`. -/
def rmPlusNextState (r x u : ι → ℝ) : ι → ℝ :=
  posPart (r + rmPlusGain x u)

/-- Coordinate formula for `rmPlusNextState`. -/
theorem rmPlusNextState_apply (r x u : ι → ℝ) (a : ι) :
    rmPlusNextState r x u a = max 0 (r a + rmPlusGain x u a) := by
  rfl

/-- Lower bound `r a + g a ≤ rmPlusNextState r x u a` from positive truncation. -/
theorem add_rmPlusGain_le_rmPlusNextState (r x u : ι → ℝ) (a : ι) :
    r a + rmPlusGain x u a ≤ rmPlusNextState r x u a := by
  exact le_posPart (r + rmPlusGain x u) a

/-- On any positive coordinate, `rmPlusNextState r x u a = r a + rmPlusGain x u a`. -/
theorem rmPlusNextState_eq_of_pos {r x u : ι → ℝ} {a : ι}
    (h : 0 < rmPlusNextState r x u a) :
    rmPlusNextState r x u a = r a + rmPlusGain x u a := by
  exact posPart_eq_of_pos h

/-- When `0 ≤ r a + rmPlusGain x u a`, no clipping occurs on coordinate `a`. -/
theorem rmPlusNextState_eq_of_nonneg {r x u : ι → ℝ} {a : ι}
    (h : 0 ≤ r a + rmPlusGain x u a) :
    rmPlusNextState r x u a = r a + rmPlusGain x u a := by
  exact posPart_eq_of_nonneg h

/-- Squaring bound from positive truncation: `r'[a]^2 ≤ (r[a] + g[a])^2`. -/
theorem rmPlusNextState_sq_le (r x u : ι → ℝ) (a : ι) :
    rmPlusNextState r x u a ^ 2 ≤ (r a + rmPlusGain x u a) ^ 2 := by
  rw [rmPlusNextState_apply]
  rcases max_choice 0 (r a + rmPlusGain x u a) with hm | hm
  · rw [hm, zero_pow two_ne_zero]
    exact sq_nonneg _
  · rw [hm]

/-- Next RM+ strategy `x_{t+1} = r_t / ‖r_t‖₁` if `r_t ≠ 0`, else retaining `x_t`. -/
noncomputable def rmPlusNextStrategy (r x u : ι → ℝ) : ι → ℝ :=
  normalizeVec (rmPlusNextState r x u) x

/-- When `rmPlusNextState r x u ≠ 0`, `rmPlusNextStrategy` normalizes it by its `ℓ₁` sum. -/
theorem rmPlusNextStrategy_of_ne_zero {r x u : ι → ℝ} (hne : rmPlusNextState r x u ≠ 0) :
    rmPlusNextStrategy r x u =
      (∑ a, rmPlusNextState r x u a)⁻¹ • rmPlusNextState r x u :=
  normalizeVec_of_ne_zero (posPart_nonneg _) hne

/-- When `rmPlusNextState r x u = 0`, `rmPlusNextStrategy` retains the previous strategy `x`. -/
theorem rmPlusNextStrategy_of_eq_zero {r x u : ι → ℝ} (h0 : rmPlusNextState r x u = 0) :
    rmPlusNextStrategy r x u = x := by
  unfold rmPlusNextStrategy
  rw [h0, normalizeVec_zero]

/-- One-step RM+ state increment `q_t = r_t - r_{t-1}`. -/
def rmPlusStepIncrement (r x u : ι → ℝ) : ι → ℝ :=
  rmPlusNextState r x u - r

/-- Coordinate formula for `rmPlusStepIncrement`. -/
theorem rmPlusStepIncrement_apply (r x u : ι → ℝ) (a : ι) :
    rmPlusStepIncrement r x u a = rmPlusNextState r x u a - r a := by
  rfl

/-- One-step RM+ forward gain `D_t = ⟨x_{t+1} - x_t, u_t⟩`. -/
noncomputable def rmPlusForwardGain (r x u : ι → ℝ) : ℝ :=
  ∑ a, (rmPlusNextStrategy r x u a - x a) * u a

/-- Sum formula for `rmPlusForwardGain`. -/
theorem rmPlusForwardGain_eq_sum (r x u : ι → ℝ) :
    rmPlusForwardGain r x u = ∑ a, (rmPlusNextStrategy r x u a - x a) * u a := by
  rfl

/-- When `rmPlusNextState r x u = 0`, the forward gain is `0`. -/
theorem rmPlusForwardGain_of_nextState_eq_zero {r x u : ι → ℝ}
    (h0 : rmPlusNextState r x u = 0) :
    rmPlusForwardGain r x u = 0 := by
  rw [rmPlusForwardGain_eq_sum, rmPlusNextStrategy_of_eq_zero h0]
  simp

/-- `rmPlusNextState` is always coordinatewise nonnegative. -/
theorem rmPlusNextState_nonneg (r x u : ι → ℝ) (a : ι) : 0 ≤ rmPlusNextState r x u a :=
  posPart_nonneg _ a

/-- `rmPlusNextStrategy` is a mixed strategy whenever `x` is. -/
theorem isMixedStrategy_rmPlusNextStrategy (r : ι → ℝ) {x : ι → ℝ}
    (hx : IsMixedStrategy x) (u : ι → ℝ) :
    IsMixedStrategy (rmPlusNextStrategy r x u) :=
  isMixedStrategy_normalizeVec (rmPlusNextState_nonneg r x u) hx

/-- `D_t = ⟨x_{t+1}, g_t⟩` (Equation `eq:forward`). -/
theorem rmPlusForwardGain_eq_sum_mul_gain (r : ι → ℝ) {x : ι → ℝ}
    (hx : IsMixedStrategy x) (u : ι → ℝ) :
    rmPlusForwardGain r x u = ∑ a, rmPlusNextStrategy r x u a * rmPlusGain x u a := by
  have hx' := isMixedStrategy_rmPlusNextStrategy r hx u
  simp only [rmPlusForwardGain, rmPlusGain, sub_mul, mul_sub, sum_sub_distrib, ← sum_mul,
    hx'.sum_eq_one, one_mul]

/-- Consistency invariant for an RM+ pair `(r, x)`: `r ≥ 0`, `x ∈ Δ`, and `x = r / ‖r‖₁`
whenever `r ≠ 0`. -/
def IsConsistentRegretState (r x : ι → ℝ) : Prop :=
  (∀ a, 0 ≤ r a) ∧ IsMixedStrategy x ∧ (r ≠ 0 → x = (∑ a, r a)⁻¹ • r)

/-- Unfolding characterization of `IsConsistentRegretState`. -/
theorem isConsistentRegretState_iff {r x : ι → ℝ} :
    IsConsistentRegretState r x ↔
      (∀ a, 0 ≤ r a) ∧ IsMixedStrategy x ∧ (r ≠ 0 → x = (∑ a, r a)⁻¹ • r) :=
  Iff.rfl

/-- Projection: a consistent RM+ state `r` is coordinatewise nonnegative. -/
theorem IsConsistentRegretState.nonneg {r x : ι → ℝ} (h : IsConsistentRegretState r x) (a : ι) :
    0 ≤ r a :=
  h.1 a

/-- Projection: the strategy `x` of a consistent RM+ state is a mixed strategy. -/
theorem IsConsistentRegretState.isMixedStrategy {r x : ι → ℝ} (h : IsConsistentRegretState r x) :
    IsMixedStrategy x :=
  h.2.1

/-- Projection: when `r ≠ 0`, `x = (∑ a, r a)⁻¹ • r`. -/
theorem IsConsistentRegretState.eq_normalize {r x : ι → ℝ} (h : IsConsistentRegretState r x)
    (hr : r ≠ 0) : x = (∑ a, r a)⁻¹ • r :=
  h.2.2 hr

/-- Zero state with any mixed fallback strategy is a consistent RM+ state. -/
theorem isConsistentRegretState_zero {x : ι → ℝ} (hx : IsMixedStrategy x) :
    IsConsistentRegretState (0 : ι → ℝ) x :=
  ⟨fun _ ↦ le_rfl, hx, fun h ↦ absurd rfl h⟩

/-- A single RM+ step preserves consistency. -/
theorem isConsistentRegretState_next {r x : ι → ℝ} (h : IsConsistentRegretState r x)
    (u : ι → ℝ) :
    IsConsistentRegretState (rmPlusNextState r x u) (rmPlusNextStrategy r x u) :=
  ⟨rmPlusNextState_nonneg r x u, isMixedStrategy_rmPlusNextStrategy r h.2.1 u,
    fun hne ↦ normalizeVec_of_ne_zero (rmPlusNextState_nonneg r x u) hne⟩

/-- Orthogonality `⟨r, g⟩ = 0` for any consistent RM+ state `(r, x)`. -/
theorem sum_mul_rmPlusGain_eq_zero_of_consistent {r x : ι → ℝ}
    (h : IsConsistentRegretState r x) (u : ι → ℝ) :
    ∑ a, r a * rmPlusGain x u a = 0 := by
  by_cases hr : r = 0
  · simp [hr]
  · have hx := h.2.2 hr
    have hpos : 0 < ∑ a, r a := (sum_pos_iff_ne_zero_of_nonneg h.1).2 hr
    have hzero := sum_mul_rmPlusGain_eq_zero h.2.1 u
    rw [hx] at hzero ⊢
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum] at hzero
    exact (mul_eq_zero.1 hzero).resolve_left (inv_ne_zero hpos.ne')

/-- Recursive RM+ trajectory returning `(r_t, x_{t+1})` at step `t` (0-indexed: `t = 0` is
`(r₀, x₀)`, and step `t` uses utility `u t`). -/
noncomputable def rmPlusIter (u : ℕ → ι → ℝ) (r₀ x₀ : ι → ℝ) : ℕ → (ι → ℝ) × (ι → ℝ)
  | 0 => (r₀, x₀)
  | t + 1 =>
    let p := rmPlusIter u r₀ x₀ t
    (rmPlusNextState p.1 p.2 (u t), rmPlusNextStrategy p.1 p.2 (u t))

/-- The RM+ regret state `r_t` at step `t`. -/
noncomputable def rmPlusState (u : ℕ → ι → ℝ) (r₀ x₀ : ι → ℝ) (t : ℕ) : ι → ℝ :=
  (rmPlusIter u r₀ x₀ t).1

/-- The RM+ strategy `x_{t+1}` played at step `t` (`t = 0` is `x_1 = x₀`). -/
noncomputable def rmPlusStrategy (u : ℕ → ι → ℝ) (r₀ x₀ : ι → ℝ) (t : ℕ) : ι → ℝ :=
  (rmPlusIter u r₀ x₀ t).2

/-- The instantaneous regret vector `g_{t+1}` at step `t`. -/
noncomputable def rmPlusGainAt (u : ℕ → ι → ℝ) (r₀ x₀ : ι → ℝ) (t : ℕ) : ι → ℝ :=
  rmPlusGain (rmPlusStrategy u r₀ x₀ t) (u t)

/-- The forward gain `D_{t+1}` at step `t`. -/
noncomputable def rmPlusForwardGainAt (u : ℕ → ι → ℝ) (r₀ x₀ : ι → ℝ) (t : ℕ) : ℝ :=
  rmPlusForwardGain (rmPlusState u r₀ x₀ t) (rmPlusStrategy u r₀ x₀ t) (u t)

/-- Cumulative external regret `Reg_T = max_a ∑_{t < T} g_t[a]` (defined as `0` when `ι` is
empty). -/
noncomputable def rmPlusRegret (u : ℕ → ι → ℝ) (r₀ x₀ : ι → ℝ) (T : ℕ) : ℝ :=
  if h : (univ : Finset ι).Nonempty then
    univ.sup' h (fun a ↦ ∑ t ∈ range T, rmPlusGainAt u r₀ x₀ t a)
  else 0

/-- Formula for `rmPlusGainAt`. -/
theorem rmPlusGainAt_eq (u : ℕ → ι → ℝ) (r₀ x₀ : ι → ℝ) (t : ℕ) :
    rmPlusGainAt u r₀ x₀ t = rmPlusGain (rmPlusStrategy u r₀ x₀ t) (u t) := by rfl

/-- Formula for `rmPlusForwardGainAt`. -/
theorem rmPlusForwardGainAt_eq (u : ℕ → ι → ℝ) (r₀ x₀ : ι → ℝ) (t : ℕ) :
    rmPlusForwardGainAt u r₀ x₀ t =
      rmPlusForwardGain (rmPlusState u r₀ x₀ t) (rmPlusStrategy u r₀ x₀ t) (u t) := by rfl

/-- Upper bound for `rmPlusRegret` from a uniform coordinatewise bound. -/
theorem rmPlusRegret_le_of_forall_le {u : ℕ → ι → ℝ} {r₀ x₀ : ι → ℝ} {T : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ a, ∑ t ∈ range T, rmPlusGainAt u r₀ x₀ t a ≤ B) :
    rmPlusRegret u r₀ x₀ T ≤ B := by
  unfold rmPlusRegret
  split_ifs with hne
  · exact sup'_le hne _ fun a _ ↦ h a
  · exact hB

@[simp]
theorem rmPlusState_zero (u : ℕ → ι → ℝ) (r₀ x₀ : ι → ℝ) :
    rmPlusState u r₀ x₀ 0 = r₀ := by rfl

@[simp]
theorem rmPlusStrategy_zero (u : ℕ → ι → ℝ) (r₀ x₀ : ι → ℝ) :
    rmPlusStrategy u r₀ x₀ 0 = x₀ := by rfl

@[simp]
theorem rmPlusState_succ (u : ℕ → ι → ℝ) (r₀ x₀ : ι → ℝ) (t : ℕ) :
    rmPlusState u r₀ x₀ (t + 1) =
      rmPlusNextState (rmPlusState u r₀ x₀ t) (rmPlusStrategy u r₀ x₀ t) (u t) := by rfl

@[simp]
theorem rmPlusStrategy_succ (u : ℕ → ι → ℝ) (r₀ x₀ : ι → ℝ) (t : ℕ) :
    rmPlusStrategy u r₀ x₀ (t + 1) =
      rmPlusNextStrategy (rmPlusState u r₀ x₀ t) (rmPlusStrategy u r₀ x₀ t) (u t) := by rfl

/-- Every step of an RM+ trajectory preserves `IsConsistentRegretState`. -/
theorem isConsistentRegretState_rmPlusIter (u : ℕ → ι → ℝ) {r₀ x₀ : ι → ℝ}
    (h₀ : IsConsistentRegretState r₀ x₀) (t : ℕ) :
    IsConsistentRegretState (rmPlusState u r₀ x₀ t) (rmPlusStrategy u r₀ x₀ t) := by
  induction t with
  | zero => exact h₀
  | succ t ih => exact isConsistentRegretState_next ih (u t)

end RMPlus

section Smoothness

/-- The standard probability simplex as a subset of `EuclideanSpace ℝ ι`. -/
def simplexSet (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℝ ι) :=
  { x | IsMixedStrategy x.ofLp }

variable {ι : Type*} [Fintype ι]

/-- Membership characterization for `simplexSet`. -/
theorem mem_simplexSet_iff {x : EuclideanSpace ℝ ι} :
    x ∈ simplexSet ι ↔ IsMixedStrategy x.ofLp :=
  Iff.rfl

/-- `simplexSet ι` is convex. -/
theorem convex_simplexSet : Convex ℝ (simplexSet ι) := by
  intro x hx y hy a b ha hb hab
  refine isMixedStrategy_iff.2 ⟨fun i ↦ ?_, ?_⟩
  · exact add_nonneg (mul_nonneg ha (hx.nonneg i)) (mul_nonneg hb (hy.nonneg i))
  · change ∑ i, (a * x.ofLp i + b * y.ofLp i) = 1
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hx.sum_eq_one, hy.sum_eq_one, mul_one, mul_one,
      hab]

/-- `simplexSet ι` is closed in `EuclideanSpace ℝ ι`. -/
theorem isClosed_simplexSet : IsClosed (simplexSet ι) := by
  have h : simplexSet ι =
      (⋂ a : ι, { x : EuclideanSpace ℝ ι | 0 ≤ x.ofLp a }) ∩
        { x : EuclideanSpace ℝ ι | ∑ a : ι, x.ofLp a = 1 } := by
    ext x
    simp only [simplexSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      isMixedStrategy_iff]
  rw [h]
  refine IsClosed.inter (isClosed_iInter fun a ↦ isClosed_le continuous_const ?_)
    (isClosed_eq (continuous_finsetSum _ fun a _ ↦ ?_) continuous_const)
  · exact (continuous_apply a).comp (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ))
  · exact (continuous_apply a).comp (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ))

/-- `simplexSet ι` is bounded (contained in the closed unit ball of radius `1`). -/
theorem simplexSet_subset_closedBall :
    simplexSet ι ⊆ Metric.closedBall (0 : EuclideanSpace ℝ ι) 1 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, ← l2Norm_eq_euclideanNorm]
  exact (l2Norm_le_l1Norm x.ofLp).trans (by rw [l1Norm_of_nonneg hx.nonneg, hx.sum_eq_one])

/-- `simplexSet ι` is compact in `EuclideanSpace ℝ ι`. -/
theorem isCompact_simplexSet : IsCompact (simplexSet ι) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ ι) 1).of_isClosed_subset
    isClosed_simplexSet simplexSet_subset_closedBall

/-- `simplexSet ι` is nonempty whenever `ι` is nonempty. -/
theorem nonempty_simplexSet [Nonempty ι] : (simplexSet ι).Nonempty := by
  classical
  obtain ⟨a⟩ := ‹Nonempty ι›
  exact ⟨WithLp.toLp 2 (Pi.single a (1 : ℝ)), isMixedStrategy_single a⟩

/-- **Quadratic lower bound for an `L`-smooth function on a convex subset of a Hilbert space**:
if `f : E → ℝ` is differentiable at every point of a convex set `K` and `gradient f` is
`L`-Lipschitz on `K`, then for all `x, y ∈ K`,
`f x + ⟪∇ f x, y - x⟫ - (L / 2) * ‖y - x‖ ^ 2 ≤ f y`. -/
theorem smooth_lower_bound_on_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {K : Set E} (hK : Convex ℝ K) {f : E → ℝ} {L : NNReal}
    (hf : ∀ x ∈ K, DifferentiableAt ℝ f x) (hlip : LipschitzOnWith L (gradient f) K)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    f x + ⟪gradient f x, y - x⟫ - (L : ℝ) / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  set h := y - x
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • h ∈ K := fun t ht ↦ by
    have hconv := hK hx hy (sub_nonneg.2 ht.2) ht.1 (by ring)
    convert hconv using 1
    simp only [h]
    module
  set φ : ℝ → ℝ := fun t ↦ -f (x + t • h) + t * ⟪gradient f x, h⟫
  set φ' : ℝ → ℝ := fun t ↦ -⟪gradient f (x + t • h), h⟫ + ⟪gradient f x, h⟫
  have hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hcomp : HasDerivAt (fun s : ℝ ↦ f (x + s • h)) ⟪gradient f (x + t • h), h⟫ t := by
      have hfd := (hf (x + t • h) (hseg t ht)).hasGradientAt.hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
        simpa using ((hasDerivAt_id t).smul_const h).const_add x
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hfd.comp_hasDerivAt t hline
    exact hcomp.neg.add (hasDerivAt_mul_const ⟪gradient f x, h⟫)
  set B : ℝ → ℝ := fun t ↦ -f x + (L : ℝ) / 2 * ‖h‖ ^ 2 * t ^ 2
  have hB : ∀ t : ℝ, HasDerivAt B ((L : ℝ) * ‖h‖ ^ 2 * t) t := fun t ↦ by
    convert ((hasDerivAt_pow 2 t).const_mul ((L : ℝ) / 2 * ‖h‖ ^ 2)).const_add (-f x) using 1
    ring
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, φ' t ≤ (L : ℝ) * ‖h‖ ^ 2 * t := fun t ht ↦ by
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have hdist : ‖gradient f (x + t • h) - gradient f x‖ ≤ (L : ℝ) * (t * ‖h‖) := by
      have hl := hlip.dist_le_mul (x + t • h) (hseg t ht_icc) x hx
      simpa only [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] using hl
    calc φ' t = ⟪gradient f x - gradient f (x + t • h), h⟫ := by
          rw [inner_sub_left]; ring
      _ ≤ ‖gradient f x - gradient f (x + t • h)‖ * ‖h‖ := real_inner_le_norm _ _
      _ = ‖gradient f (x + t • h) - gradient f x‖ * ‖h‖ := by rw [norm_sub_rev]
      _ ≤ (L : ℝ) * (t * ‖h‖) * ‖h‖ := by gcongr
      _ = (L : ℝ) * ‖h‖ ^ 2 * t := by ring
  have key := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp [φ, B])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (Set.right_mem_Icc.2 zero_le_one)
  simp only [φ, B, one_smul, one_mul, one_pow, mul_one, h, add_sub_cancel] at key
  linarith

end Smoothness

end Papers.arxiv_2608_17417
