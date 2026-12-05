module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Kshitij Patel, Rustem Islamov,
   Sebastian U Stich, Aurelien Lucchi, Eduard Gorbunov, Lingxiao Wang, "What's in a Smoothness
   Constant? Tighter Rates for Local SGD with Bounded Second-order Heterogeneity",
   arXiv:2607.14731 (v1), https://arxiv.org/abs/2607.14731v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Setting, Finite Averages, Probability Moments, and Base Problem Class

This module formalizes the foundational distributed stochastic optimization setting, finite
averaging identities, probability-measure second-moment inequalities, and the base regularity class
`\mathcal{P}^{H, B, \sigma}` from `arXiv:2607.14731v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_14731.finAvg`, `Papers.arxiv_2607_14731.finAvgVec`: uniform finite
  averages with Cauchy-Schwarz (`sq_finAvg_mul_le`, `abs_finAvg_inner_le`), Jensen
  (`convexOn_map_finAvgVec_le`, `sq_norm_finAvgVec_le`), modified AM-GM (`mod_am_gm`,
  `norm_add_sq_le_mod_am_gm`, `norm_sub_sq_le_mod_am_gm`, `norm_add_sq_le_two_mul_add_two_mul`,
  `norm_sub_sq_le_two_mul_add_two_mul`), and the empirical variance minimization identity
  (`finAvg_norm_sub_sq_eq`, `empirical_variance_le`).
* `Papers.arxiv_2607_14731.integrable_of_integrable_norm_sq`,
  `Papers.arxiv_2607_14731.sq_norm_integral_le`,
  `Papers.arxiv_2607_14731.integral_norm_sub_sq_of_integral_eq_zero`,
  `Papers.arxiv_2607_14731.integral_norm_sub_mean_sq`,
  `Papers.arxiv_2607_14731.sq_integral_inner_le`,
  `Papers.arxiv_2607_14731.abs_integral_inner_le`: Bochner integrability, Pythagorean variance
  decomposition, Jensen, and Cauchy-Schwarz bounds on probability spaces.
* `Papers.arxiv_2607_14731.ProblemInstance`,
  `Papers.arxiv_2607_14731.ProblemInstance.ofDeterministic`,
  `Papers.arxiv_2607_14731.ProblemInstance.globalObj`,
  `Papers.arxiv_2607_14731.ProblemInstance.globalGrad`,
  `Papers.arxiv_2607_14731.ProblemInstance.bregmanDiv`: distributed stochastic optimization
  problem instances on `EuclideanSpace ℝ (Fin d)` with client probability measures `\mathcal{D}_m`
  on a measurable sample space `𝒵`.
* `Papers.arxiv_2607_14731.InProblemClassAt`, `Papers.arxiv_2607_14731.InProblemClass`,
  `Papers.arxiv_2607_14731.inProblemClassAt_ofDeterministic`,
  `Papers.arxiv_2607_14731.InProblemClassAt.bregmanDiv_sandwich`,
  `Papers.arxiv_2607_14731.InProblemClassAt.hasLipschitzGrad_globalObj`: base problem class
  `\mathcal{P}^{H, B, \sigma}` and its smoothness, convexity, and stochastic moment consequences.

## Source correspondence

From `neurips_2026.tex` (`arXiv:2607.14731v1`):

* Section 1 (`\label{prob:scalar}`, lines 189–193): `ProblemInstance.globalObj`,
  `ProblemInstance.globalGrad`.
* Section 2.1 (`\label{sec:setting}`, lines 238–255): `ProblemInstance`, `InProblemClassAt`,
  `InProblemClass`, `InProblemClassAt.bregmanDiv_sandwich`.
* Appendix B.2 (`\label{eq:luo_trick}`, lines 1127–1140): `finAvg_norm_sub_sq_eq`,
  `empirical_variance_le`.
* Appendix B.5 (`\label{lem:mod_am_gm}`, lines 1251–1268): `mod_am_gm`,
  `norm_add_sq_le_mod_am_gm`, `norm_sub_sq_le_mod_am_gm`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2607_14731

/-! ### 1. Uniform Finite Averages and Analytical Identities -/

section FinAvg

variable {α β : Type*} [Fintype α] [Fintype β] {E : Type*}

/-- Uniform average `(card α)⁻¹ * ∑ a, g a` of a real-valued family over a finite type `α`. -/
def finAvg (g : α → ℝ) : ℝ := (Fintype.card α : ℝ)⁻¹ * ∑ a : α, g a

/-- Definitional formula for `finAvg`. -/
theorem finAvg_def (g : α → ℝ) : finAvg g = (Fintype.card α : ℝ)⁻¹ * ∑ a : α, g a := by rfl

/-- Uniform average `(card α)⁻¹ • ∑ a, g a` of a vector-valued family over a finite type `α`. -/
def finAvgVec [AddCommMonoid E] [Module ℝ E] (g : α → E) : E :=
  (Fintype.card α : ℝ)⁻¹ • ∑ a : α, g a

/-- Definitional formula for `finAvgVec`. -/
theorem finAvgVec_def [AddCommMonoid E] [Module ℝ E] (g : α → E) :
    finAvgVec g = (Fintype.card α : ℝ)⁻¹ • ∑ a : α, g a := by rfl

/-- On `ℝ`, `finAvgVec` coincides with `finAvg`. -/
@[simp, grind =]
theorem finAvgVec_eq_finAvg (g : α → ℝ) : finAvgVec g = finAvg g := by rfl

/-- Uniform average of the zero scalar family is `0`. -/
@[simp, grind =]
theorem finAvg_zero : finAvg (fun _ : α ↦ (0 : ℝ)) = 0 := by simp [finAvg_def]

/-- Uniform average of the zero vector family is `0`. -/
@[simp, grind =]
theorem finAvgVec_zero [AddCommMonoid E] [Module ℝ E] :
    finAvgVec (fun _ : α ↦ (0 : E)) = 0 := by simp [finAvgVec_def]

/-- Additivity of `finAvg`. -/
theorem finAvg_add (f g : α → ℝ) : finAvg (fun a ↦ f a + g a) = finAvg f + finAvg g := by
  simp [finAvg_def, Finset.sum_add_distrib, mul_add]

/-- Additivity of `finAvgVec`. -/
theorem finAvgVec_add [AddCommMonoid E] [Module ℝ E] (f g : α → E) :
    finAvgVec (fun a ↦ f a + g a) = finAvgVec f + finAvgVec g := by
  simp [finAvgVec_def, Finset.sum_add_distrib, smul_add]

/-- Subtraction distributes through `finAvg`. -/
theorem finAvg_sub (f g : α → ℝ) : finAvg (fun a ↦ f a - g a) = finAvg f - finAvg g := by
  simp [finAvg_def, Finset.sum_sub_distrib, mul_sub]

/-- Subtraction distributes through `finAvgVec`. -/
theorem finAvgVec_sub [AddCommGroup E] [Module ℝ E] (f g : α → E) :
    finAvgVec (fun a ↦ f a - g a) = finAvgVec f - finAvgVec g := by
  simp [finAvgVec_def, Finset.sum_sub_distrib, smul_sub]

/-- Left scalar multiplication commutes with `finAvg`. -/
theorem finAvg_const_mul (c : ℝ) (g : α → ℝ) : finAvg (fun a ↦ c * g a) = c * finAvg g := by
  simp only [finAvg_def, ← Finset.mul_sum]; ring

/-- Right scalar multiplication commutes with `finAvg`. -/
theorem finAvg_mul_const (g : α → ℝ) (c : ℝ) : finAvg (fun a ↦ g a * c) = finAvg g * c := by
  simp only [finAvg_def, ← Finset.sum_mul]; ring

/-- Scalar multiplication commutes with `finAvgVec`. -/
theorem finAvgVec_smul [AddCommMonoid E] [Module ℝ E] (c : ℝ) (g : α → E) :
    finAvgVec (fun a ↦ c • g a) = c • finAvgVec g := by
  rw [finAvgVec_def, finAvgVec_def, ← Finset.smul_sum, smul_comm]

/-- Finite sums commute with `finAvg`. -/
theorem finAvg_sum {ι : Type*} (s : Finset ι) (g : ι → α → ℝ) :
    finAvg (fun a ↦ ∑ i ∈ s, g i a) = ∑ i ∈ s, finAvg (g i) := by
  rw [finAvg_def, Finset.sum_comm, Finset.mul_sum]; simp_rw [← finAvg_def]

/-- Finite sums commute with `finAvgVec`. -/
theorem finAvgVec_sum {ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) (g : ι → α → E) :
    finAvgVec (fun a ↦ ∑ i ∈ s, g i a) = ∑ i ∈ s, finAvgVec (g i) := by
  rw [finAvgVec_def, Finset.sum_comm, Finset.smul_sum]; simp_rw [← finAvgVec_def]

/-- Evaluation of `finAvg` on a constant family over a nonempty finite type. -/
@[simp]
theorem finAvg_const [Nonempty α] (c : ℝ) : finAvg (fun _ : α ↦ c) = c := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [finAvg_def, hcard]

/-- Evaluation of `finAvgVec` on a constant family over a nonempty finite type. -/
@[simp]
theorem finAvgVec_const [Nonempty α] [AddCommMonoid E] [Module ℝ E] (c : E) :
    finAvgVec (fun _ : α ↦ c) = c := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [finAvgVec_def, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hcard, one_smul]

/-- Centering a scalar family by its `finAvg` yields zero average. -/
@[simp]
theorem finAvg_sub_finAvg (g : α → ℝ) : finAvg (fun a ↦ g a - finAvg g) = 0 := by
  cases isEmpty_or_nonempty α
  · simp [finAvg_def]
  · rw [finAvg_sub, finAvg_const, sub_self]

/-- Centering a vector family by its `finAvgVec` yields zero average. -/
@[simp]
theorem finAvgVec_sub_finAvgVec [AddCommGroup E] [Module ℝ E] (g : α → E) :
    finAvgVec (fun a ↦ g a - finAvgVec g) = 0 := by
  cases isEmpty_or_nonempty α
  · simp [finAvgVec_def]
  · rw [finAvgVec_sub, finAvgVec_const, sub_self]

/-- Nonnegativity of `finAvg` on pointwise nonnegative families. -/
theorem finAvg_nonneg {g : α → ℝ} (hg : ∀ a, 0 ≤ g a) : 0 ≤ finAvg g :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun a _ ↦ hg a)

/-- Monotonicity of `finAvg`. -/
theorem finAvg_mono {f g : α → ℝ} (hfg : ∀ a, f a ≤ g a) : finAvg f ≤ finAvg g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hfg a)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Over a nonempty finite type, `finAvg g` is bounded above by any uniform upper bound. -/
theorem finAvg_le_of_forall_le [Nonempty α] {g : α → ℝ} {c : ℝ} (h : ∀ a, g a ≤ c) :
    finAvg g ≤ c := (finAvg_mono h).trans_eq (finAvg_const c)

/-- If `g ≥ 0` on a nonempty finite type and `finAvg g ≤ 0`, then `g` vanishes everywhere. -/
theorem eq_zero_of_finAvg_le_zero [Nonempty α] {g : α → ℝ}
    (hg : ∀ a, 0 ≤ g a) (hle : finAvg g ≤ 0) (a : α) : g a = 0 := by
  have hcard : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_nonpos : ∑ x : α, g x ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left hle hcard.le
    rwa [finAvg_def, ← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul, mul_zero] at hmul
  have hsum_zero : ∑ x : α, g x = 0 :=
    le_antisymm hsum_nonpos (Finset.sum_nonneg fun x _ ↦ hg x)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hg x).mp hsum_zero a (Finset.mem_univ a)

/-- Absolute-value triangle inequality for `finAvg`. -/
theorem abs_finAvg_le (g : α → ℝ) : |finAvg g| ≤ finAvg (fun a ↦ |g a|) := by
  rw [finAvg_def, finAvg_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- **Cauchy-Schwarz inequality** for `finAvg`. -/
theorem sq_finAvg_mul_le (f g : α → ℝ) :
    (finAvg fun a ↦ f a * g a) ^ 2 ≤ finAvg (fun a ↦ f a ^ 2) * finAvg (fun a ↦ g a ^ 2) := by
  rw [finAvg_def, finAvg_def, finAvg_def, mul_pow]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) f g
  calc
    ((Fintype.card α : ℝ)⁻¹) ^ 2 * (∑ a : α, f a * g a) ^ 2
      ≤ ((Fintype.card α : ℝ)⁻¹) ^ 2 * ((∑ a : α, f a ^ 2) * ∑ a : α, g a ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = ((Fintype.card α : ℝ)⁻¹ * ∑ a : α, f a ^ 2) *
          ((Fintype.card α : ℝ)⁻¹ * ∑ a : α, g a ^ 2) := by ring

/-- **Jensen's inequality** for convex functions and `finAvgVec` over a nonempty finite type. -/
theorem convexOn_map_finAvgVec_le [Nonempty α] [AddCommGroup E] [Module ℝ E]
    {F : E → ℝ} (hF : ConvexOn ℝ univ F) (x : α → E) :
    F (finAvgVec x) ≤ finAvg (fun a ↦ F (x a)) := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hle := hF.map_sum_le (t := Finset.univ) (w := fun _ : α ↦ (Fintype.card α : ℝ)⁻¹) (p := x)
    (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) (by simp [hcard]) (fun _ _ ↦ mem_univ _)
  rw [finAvgVec_def, finAvg_def, Finset.smul_sum]
  simpa only [smul_eq_mul, Finset.mul_sum] using hle

/-- Norm triangle inequality for `finAvgVec`. -/
theorem norm_finAvgVec_le [SeminormedAddCommGroup E] [NormedSpace ℝ E] (x : α → E) :
    ‖finAvgVec x‖ ≤ finAvg (fun a ↦ ‖x a‖) := by
  rw [finAvgVec_def, finAvg_def, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (norm_sum_le Finset.univ x) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- **Squared-norm Jensen inequality** for `finAvgVec`. -/
theorem sq_norm_finAvgVec_le [SeminormedAddCommGroup E] [NormedSpace ℝ E] (x : α → E) :
    ‖finAvgVec x‖ ^ 2 ≤ finAvg (fun a ↦ ‖x a‖ ^ 2) := by
  cases isEmpty_or_nonempty α
  · simp [finAvgVec_def, finAvg_def]
  · have hsq : ‖finAvgVec x‖ ^ 2 ≤ (finAvg fun a ↦ ‖x a‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_finAvgVec_le x) 2
    have hcs := sq_finAvg_mul_le (fun a ↦ ‖x a‖) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, one_pow, finAvg_const] at hcs
    exact hsq.trans hcs

section InnerProduct

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner product in the left slot commutes with `finAvgVec`. -/
theorem inner_finAvgVec_left (x : α → E) (y : E) :
    ⟪finAvgVec x, y⟫ = finAvg (fun a ↦ ⟪x a, y⟫) := by
  rw [finAvgVec_def, finAvg_def, real_inner_smul_left, sum_inner]

/-- Inner product in the right slot commutes with `finAvgVec`. -/
theorem inner_finAvgVec_right (x : E) (y : α → E) :
    ⟪x, finAvgVec y⟫ = finAvg (fun a ↦ ⟪x, y a⟫) := by
  rw [finAvgVec_def, finAvg_def, real_inner_smul_right, inner_sum]

/-- Inner-product Cauchy-Schwarz inequality for `finAvg` (squared form). -/
theorem sq_finAvg_inner_le (u v : α → E) :
    (finAvg fun a ↦ ⟪u a, v a⟫) ^ 2 ≤
      finAvg (fun a ↦ ‖u a‖ ^ 2) * finAvg (fun a ↦ ‖v a‖ ^ 2) := by
  have habs : |finAvg fun a ↦ ⟪u a, v a⟫| ≤ finAvg fun a ↦ ‖u a‖ * ‖v a‖ :=
    (abs_finAvg_le _).trans (finAvg_mono fun a ↦ abs_real_inner_le_norm (u a) (v a))
  have hsq : (finAvg fun a ↦ ⟪u a, v a⟫) ^ 2 ≤ (finAvg fun a ↦ ‖u a‖ * ‖v a‖) ^ 2 := by
    rw [← sq_abs (finAvg fun a ↦ ⟪u a, v a⟫)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  exact hsq.trans (sq_finAvg_mul_le (fun a ↦ ‖u a‖) (fun a ↦ ‖v a‖))

/-- Inner-product Cauchy-Schwarz inequality for `finAvg` (square-root form). -/
theorem abs_finAvg_inner_le (u v : α → E) :
    |finAvg fun a ↦ ⟪u a, v a⟫| ≤
      Real.sqrt (finAvg fun a ↦ ‖u a‖ ^ 2) * Real.sqrt (finAvg fun a ↦ ‖v a‖ ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (finAvg_nonneg fun a ↦ sq_nonneg ‖u a‖)]
  exact Real.sqrt_le_sqrt (sq_finAvg_inner_le u v)

/-- **Empirical variance identity** over a nonempty finite type `α`. -/
theorem finAvg_norm_sub_sq_eq [Nonempty α] (x : α → E) (y : E) :
    finAvg (fun a : α ↦ ‖x a - y‖ ^ 2) =
      finAvg (fun a : α ↦ ‖x a - finAvgVec x‖ ^ 2) + ‖finAvgVec x - y‖ ^ 2 := by
  have hexp : (fun a : α ↦ ‖x a - y‖ ^ 2) = fun a : α ↦
      (‖x a - finAvgVec x‖ ^ 2 + 2 * ⟪finAvgVec x - y, x a - finAvgVec x⟫) +
        ‖finAvgVec x - y‖ ^ 2 := by
    ext a
    calc
      ‖x a - y‖ ^ 2 = ‖(finAvgVec x - y) + (x a - finAvgVec x)‖ ^ 2 := by
        rw [sub_add_sub_cancel']
      _ = (‖x a - finAvgVec x‖ ^ 2 + 2 * ⟪finAvgVec x - y, x a - finAvgVec x⟫) +
            ‖finAvgVec x - y‖ ^ 2 := by rw [norm_add_sq_real]; ring
  rw [hexp, finAvg_add, finAvg_add, finAvg_const, finAvg_const_mul,
    ← inner_finAvgVec_right, finAvgVec_sub_finAvgVec, inner_zero_right, mul_zero, add_zero]

/-- Specialization of `finAvg_norm_sub_sq_eq` at `y = 0`. -/
theorem finAvg_norm_sq_eq [Nonempty α] (x : α → E) :
    finAvg (fun a : α ↦ ‖x a‖ ^ 2) =
      finAvg (fun a : α ↦ ‖x a - finAvgVec x‖ ^ 2) + ‖finAvgVec x‖ ^ 2 := by
  simpa only [sub_zero] using finAvg_norm_sub_sq_eq x 0

/-- **Empirical variance minimization**: the empirical mean `finAvgVec x` minimizes the average
squared distance across `a : α`. -/
theorem empirical_variance_le (x : α → E) (y : E) :
    finAvg (fun a : α ↦ ‖x a - finAvgVec x‖ ^ 2) ≤ finAvg (fun a : α ↦ ‖x a - y‖ ^ 2) := by
  cases isEmpty_or_nonempty α
  · simp [finAvg_def]
  · rw [finAvg_norm_sub_sq_eq x y]; linarith [sq_nonneg ‖finAvgVec x - y‖]

end InnerProduct

/-- **Modified AM-GM inequality** (`0 < γ`):
`(a + b) ^ 2 ≤ (1 + 1 / γ) * a ^ 2 + (1 + γ) * b ^ 2`. -/
theorem mod_am_gm {a b γ : ℝ} (hγ : 0 < γ) :
    (a + b) ^ 2 ≤ (1 + 1 / γ) * a ^ 2 + (1 + γ) * b ^ 2 := by
  have h0 : 0 ≤ (a - γ * b) ^ 2 / γ := div_nonneg (sq_nonneg _) hγ.le
  have hid : (1 + 1 / γ) * a ^ 2 + (1 + γ) * b ^ 2 - (a + b) ^ 2 = (a - γ * b) ^ 2 / γ := by
    field_simp [hγ.ne']; ring
  linarith

/-- **Modified AM-GM inequality** for squared norms of vector sums (`0 < γ`). -/
theorem norm_add_sq_le_mod_am_gm [SeminormedAddCommGroup E] (u v : E) {γ : ℝ} (hγ : 0 < γ) :
    ‖u + v‖ ^ 2 ≤ (1 + 1 / γ) * ‖u‖ ^ 2 + (1 + γ) * ‖v‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans (mod_am_gm hγ)

/-- **Modified AM-GM inequality** for squared norms of vector differences (`0 < γ`). -/
theorem norm_sub_sq_le_mod_am_gm [SeminormedAddCommGroup E] (u v : E) {γ : ℝ} (hγ : 0 < γ) :
    ‖u - v‖ ^ 2 ≤ (1 + 1 / γ) * ‖u‖ ^ 2 + (1 + γ) * ‖v‖ ^ 2 := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_sq_le_mod_am_gm u (-v) hγ

/-- Specialization of `norm_add_sq_le_mod_am_gm` at `γ = 1`. -/
theorem norm_add_sq_le_two_mul_add_two_mul [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  simpa [one_add_one_eq_two] using norm_add_sq_le_mod_am_gm u v zero_lt_one

/-- Specialization of `norm_sub_sq_le_mod_am_gm` at `γ = 1`. -/
theorem norm_sub_sq_le_two_mul_add_two_mul [SeminormedAddCommGroup E] (u v : E) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  simpa [one_add_one_eq_two] using norm_sub_sq_le_mod_am_gm u v zero_lt_one

end FinAvg

/-! ### 2. Probability Measure Second-Moment and Inner-Product Identities -/

section MeasureMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}

/-- On a finite measure space, square-integrability of `‖g ω‖ ^ 2` together with
`AEStronglyMeasurable` implies Bochner integrability of `g`. -/
theorem integrable_of_integrable_norm_sq [IsFiniteMeasure μ]
    {E : Type*} [NormedAddCommGroup E] {g : Ω → E}
    (hmeas : AEStronglyMeasurable g μ) (hsq : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ) :
    Integrable g μ := by
  refine ((integrable_const (1 : ℝ)).add hsq).mono' hmeas ?_
  filter_upwards with ω
  simp only [Pi.add_apply]
  nlinarith [norm_nonneg (g ω), sq_nonneg (‖g ω‖ - 1)]

/-- Square-integrability of `‖g ω‖ ^ 2` transfers to `‖g ω - y‖ ^ 2` on a finite measure space. -/
theorem integrable_norm_sub_sq [IsFiniteMeasure μ]
    {g : Ω → EuclideanSpace ℝ (Fin d)} (hg : Measurable g)
    (hsq : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ) (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ ‖g ω - y‖ ^ 2) μ := by
  refine ((hsq.const_mul 2).add (integrable_const (2 * ‖y‖ ^ 2))).mono'
    (((hg.sub measurable_const).norm.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards with ω
  rw [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_sub_sq_le_two_mul_add_two_mul (g ω) y

/-- Square-integrability of two measurable vector fields implies integrability of their pointwise
inner product on any measure space. -/
theorem integrable_inner_of_integrable_norm_sq
    {u v : Ω → EuclideanSpace ℝ (Fin d)} (hu : Measurable u) (hv : Measurable v)
    (hu_sq : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ) (hv_sq : Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫) μ := by
  have hm : Measurable fun ω ↦ ⟪u ω, v ω⟫ := continuous_inner.measurable.comp (hu.prodMk hv)
  refine (hu_sq.add hv_sq).mono' hm.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Pi.add_apply, Real.norm_eq_abs]
  have hcs := abs_real_inner_le_norm (u ω) (v ω)
  nlinarith [sq_nonneg (‖u ω‖ - ‖v ω‖)]

/-- Inner product with a constant vector on the left commutes with Bochner integration. -/
theorem integral_inner_const_left (c : EuclideanSpace ℝ (Fin d))
    {g : Ω → EuclideanSpace ℝ (Fin d)} (hg : Integrable g μ) :
    ∫ ω, ⟪c, g ω⟫ ∂μ = ⟪c, ∫ ω, g ω ∂μ⟫ :=
  (innerSL ℝ c).integral_comp_comm hg

/-- Inner product with a constant vector on the right commutes with Bochner integration. -/
theorem integral_inner_const_right {g : Ω → EuclideanSpace ℝ (Fin d)} (hg : Integrable g μ)
    (c : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ⟪g ω, c⟫ ∂μ = ⟪∫ ω, g ω ∂μ, c⟫ := by
  have h : (fun ω ↦ ⟪g ω, c⟫) = fun ω ↦ ⟪c, g ω⟫ := funext fun ω ↦ real_inner_comm c (g ω)
  rw [h, integral_inner_const_left c hg, real_inner_comm]

/-- **Squared-norm Jensen inequality** for Bochner integrals against a probability measure. -/
theorem sq_norm_integral_le [IsProbabilityMeasure μ]
    {g : Ω → EuclideanSpace ℝ (Fin d)} (hg : Measurable g)
    (hsq : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ) :
    ‖∫ ω, g ω ∂μ‖ ^ 2 ≤ ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
  have hg_int : Integrable g μ := integrable_of_integrable_norm_sq hg.aestronglyMeasurable hsq
  have hnorm_int : Integrable (fun ω ↦ ‖g ω‖) μ := hg_int.norm
  have hle1 : ‖∫ ω, g ω ∂μ‖ ≤ ∫ ω, ‖g ω‖ ∂μ := norm_integral_le_integral_norm g
  have hconv : ConvexOn ℝ univ (fun r : ℝ ↦ r ^ 2) := Even.convexOn_pow (by decide)
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ 2) univ := (continuous_pow 2).continuousOn
  have hjensen := hconv.map_integral_le hcont isClosed_univ
    (Filter.Eventually.of_forall fun _ ↦ mem_univ _) hnorm_int hsq
  exact (pow_le_pow_left₀ (norm_nonneg _) hle1 2).trans hjensen

/-- Pythagorean second-moment identity when subtracting a zero-mean random vector `ξ`. -/
theorem integral_norm_sub_sq_of_integral_eq_zero [IsProbabilityMeasure μ]
    (u : EuclideanSpace ℝ (Fin d)) {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_meas : Measurable ξ) (hξ_sq : Integrable (fun ω ↦ ‖ξ ω‖ ^ 2) μ)
    (hξ_zero : ∫ ω, ξ ω ∂μ = 0) :
    ∫ ω, ‖u - ξ ω‖ ^ 2 ∂μ = ‖u‖ ^ 2 + ∫ ω, ‖ξ ω‖ ^ 2 ∂μ := by
  have hξ_int : Integrable ξ μ :=
    integrable_of_integrable_norm_sq hξ_meas.aestronglyMeasurable hξ_sq
  have hinn_int : Integrable (fun ω ↦ 2 * ⟪u, ξ ω⟫) μ :=
    ((innerSL ℝ u).integrable_comp hξ_int).const_mul 2
  have h1 := integral_add (f := fun ω ↦ ‖u‖ ^ 2 - 2 * ⟪u, ξ ω⟫)
    ((integrable_const (‖u‖ ^ 2)).sub hinn_int) hξ_sq
  have h2 := integral_sub (integrable_const (‖u‖ ^ 2)) hinn_int
  have hexp : (fun ω ↦ ‖u - ξ ω‖ ^ 2) =
      fun ω ↦ (‖u‖ ^ 2 - 2 * ⟪u, ξ ω⟫) + ‖ξ ω‖ ^ 2 := by
    ext ω; simp [norm_sub_sq_real]
  rw [hexp, h1, h2, integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_inner_const_left u hξ_int, hξ_zero, inner_zero_right, mul_zero, sub_zero]

/-- Variance decomposition `∫ ‖g ω‖^2 ∂μ = ‖v‖^2 + ∫ ‖g ω - v‖^2 ∂μ` for an unbiased estimator
`g` of `v`. -/
theorem integral_norm_sub_mean_sq [IsProbabilityMeasure μ]
    {g : Ω → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)}
    (hg_meas : Measurable g) (hvar_int : Integrable (fun ω ↦ ‖g ω - v‖ ^ 2) μ)
    (hmean : ∫ ω, g ω ∂μ = v) :
    ∫ ω, ‖g ω‖ ^ 2 ∂μ = ‖v‖ ^ 2 + ∫ ω, ‖g ω - v‖ ^ 2 ∂μ := by
  have hdiff_meas : Measurable fun ω ↦ v - g ω := measurable_const.sub hg_meas
  have hdiff_sq : Integrable (fun ω ↦ ‖v - g ω‖ ^ 2) μ := by
    simpa only [norm_sub_rev] using hvar_int
  have hg_int : Integrable g μ := by
    have hsub := integrable_of_integrable_norm_sq
      (hg_meas.sub measurable_const).aestronglyMeasurable hvar_int
    have hg_eq : g = (fun ω ↦ g ω - v) + fun _ ↦ v := by ext ω; simp
    rw [hg_eq]; exact hsub.add (integrable_const v)
  have hzero : ∫ ω, (v - g ω) ∂μ = 0 := by
    rw [integral_sub (integrable_const v) hg_int, integral_const, probReal_univ, one_smul,
      hmean, sub_self]
  have hid := integral_norm_sub_sq_of_integral_eq_zero v hdiff_meas hdiff_sq hzero
  simpa only [sub_sub_cancel, norm_sub_rev v] using hid

/-- **Cauchy-Schwarz inequality** for `∫ ⟪u ω, v ω⟫ ∂μ` on any measure space (squared form). -/
theorem sq_integral_inner_le
    {u v : Ω → EuclideanSpace ℝ (Fin d)} (hu : Measurable u) (hv : Measurable v)
    (hu_sq : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ) (hv_sq : Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ) :
    (∫ ω, ⟪u ω, v ω⟫ ∂μ) ^ 2 ≤ (∫ ω, ‖u ω‖ ^ 2 ∂μ) * (∫ ω, ‖v ω‖ ^ 2 ∂μ) := by
  set A := ∫ ω, ‖u ω‖ ^ 2 ∂μ
  set B := ∫ ω, ‖v ω‖ ^ 2 ∂μ
  set I := ∫ ω, ⟪u ω, v ω⟫ ∂μ
  have hB0 : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hinn_int := integrable_inner_of_integrable_norm_sq hu hv hu_sq hv_sq
  by_cases hA : A = 0
  · have hzero : (fun ω ↦ ‖u ω‖ ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        hu_sq).mp hA
    have hI0 : I = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hzero] with ω hω
      have hu0 : u ω = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hω)
      simp [hu0]
    rw [hI0, hA, zero_mul, zero_pow two_ne_zero]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
    have hquad : 0 ≤ ∫ ω, ‖I • u ω - A • v ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 := integral_add (f := fun ω ↦ I ^ 2 * ‖u ω‖ ^ 2 - (2 * I * A) * ⟪u ω, v ω⟫)
      ((hu_sq.const_mul (I ^ 2)).sub (hinn_int.const_mul (2 * I * A)))
      (hv_sq.const_mul (A ^ 2))
    have h2 := integral_sub (hu_sq.const_mul (I ^ 2)) (hinn_int.const_mul (2 * I * A))
    have hexp : (fun ω ↦ ‖I • u ω - A • v ω‖ ^ 2) =
        fun ω ↦ (I ^ 2 * ‖u ω‖ ^ 2 - (2 * I * A) * ⟪u ω, v ω⟫) + A ^ 2 * ‖v ω‖ ^ 2 := by
      ext ω
      rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
      ring
    rw [hexp, h1, h2, integral_const_mul, integral_const_mul, integral_const_mul] at hquad
    have hmul : A * I ^ 2 ≤ A * (A * B) := by nlinarith [hB0]
    exact le_of_mul_le_mul_left hmul hA_pos

/-- **Cauchy-Schwarz inequality** for `∫ ⟪u ω, v ω⟫ ∂μ` on any measure space
(square-root form). -/
theorem abs_integral_inner_le
    {u v : Ω → EuclideanSpace ℝ (Fin d)} (hu : Measurable u) (hv : Measurable v)
    (hu_sq : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ) (hv_sq : Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ) :
    |∫ ω, ⟪u ω, v ω⟫ ∂μ| ≤
      Real.sqrt (∫ ω, ‖u ω‖ ^ 2 ∂μ) * Real.sqrt (∫ ω, ‖v ω‖ ^ 2 ∂μ) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact Real.sqrt_le_sqrt (sq_integral_inner_le hu hv hu_sq hv_sq)

end MeasureMoments

/-! ### 3. Distributed Problem Instances and Base Regularity Class `\mathcal{P}^{H, B, \sigma}` -/

section ProblemClasses

/-- A distributed stochastic optimization problem instance across `M` clients on
`EuclideanSpace ℝ (Fin d)` with measurable sample space `𝒵`. -/
structure ProblemInstance (M d : ℕ) (𝒵 : Type*) [MeasurableSpace 𝒵] where
  /-- Local data probability distributions `\mathcal{D}_m` on `𝒵`. -/
  dist : Fin M → Measure 𝒵
  /-- Sample loss function `f(x; z)`. -/
  loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ
  /-- Sample stochastic gradient `\nabla f(x; z)`. -/
  gradLoss : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)
  /-- Population client objectives `F_m(x) = \mathbb{E}_{z \sim \mathcal{D}_m}[f(x; z)]`. -/
  F : Fin M → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Population client gradients `\nabla F_m(x)`. -/
  gradF : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)

namespace ProblemInstance

variable {M d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- Canonical deterministic problem instance on discrete sample space `Fin M` (`\mathcal{D}_m =
\delta_m`) associated with deterministic client objectives `F` and gradients `gradF`. -/
def ofDeterministic (F : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ProblemInstance M d (Fin M) where
  dist m := Measure.dirac m
  loss x m := F m x
  gradLoss x m := gradF m x
  F := F
  gradF := gradF

/-- Evaluation of `dist` on `ProblemInstance.ofDeterministic`. -/
@[simp]
theorem ofDeterministic_dist (F : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (m : Fin M) :
    (ofDeterministic F gradF).dist m = Measure.dirac m := by rfl

/-- Evaluation of `loss` on `ProblemInstance.ofDeterministic`. -/
@[simp]
theorem ofDeterministic_loss (F : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (m : Fin M) :
    (ofDeterministic F gradF).loss x m = F m x := by rfl

/-- Evaluation of `gradLoss` on `ProblemInstance.ofDeterministic`. -/
@[simp]
theorem ofDeterministic_gradLoss (F : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (m : Fin M) :
    (ofDeterministic F gradF).gradLoss x m = gradF m x := by rfl

/-- Projection of `F` on `ProblemInstance.ofDeterministic`. -/
@[simp]
theorem ofDeterministic_F (F : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (ofDeterministic F gradF).F = F := by rfl

/-- Projection of `gradF` on `ProblemInstance.ofDeterministic`. -/
@[simp]
theorem ofDeterministic_gradF (F : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (ofDeterministic F gradF).gradF = gradF := by rfl

/-- Global average objective `F(x) = \frac{1}{M} \sum_{m=1}^M F_m(x)`. -/
def globalObj (P : ProblemInstance M d 𝒵) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  finAvg (fun m : Fin M ↦ P.F m x)

/-- Definitional formula for `ProblemInstance.globalObj`. -/
theorem globalObj_def (P : ProblemInstance M d 𝒵) (x : EuclideanSpace ℝ (Fin d)) :
    P.globalObj x = finAvg (fun m : Fin M ↦ P.F m x) := by rfl

/-- Global average gradient `\nabla F(x) = \frac{1}{M} \sum_{m=1}^M \nabla F_m(x)`. -/
def globalGrad (P : ProblemInstance M d 𝒵)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  finAvgVec (fun m : Fin M ↦ P.gradF m x)

/-- Definitional formula for `ProblemInstance.globalGrad`. -/
theorem globalGrad_def (P : ProblemInstance M d 𝒵) (x : EuclideanSpace ℝ (Fin d)) :
    P.globalGrad x = finAvgVec (fun m : Fin M ↦ P.gradF m x) := by rfl

/-- Client deviations `\nabla F_m(x) - \nabla F(x)` have zero uniform average. -/
@[simp]
theorem finAvgVec_gradF_sub_globalGrad (P : ProblemInstance M d 𝒵)
    (x : EuclideanSpace ℝ (Fin d)) :
    finAvgVec (fun m : Fin M ↦ P.gradF m x - P.globalGrad x) = 0 :=
  finAvgVec_sub_finAvgVec (fun m : Fin M ↦ P.gradF m x)

/-- Local Bregman divergence `\mathcal{D}_{F_m}(x, y) = F_m(x) - F_m(y) -
⟪\nabla F_m(y), x - y⟫`. -/
def bregmanDiv (P : ProblemInstance M d 𝒵) (m : Fin M)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  P.F m x - P.F m y - ⟪P.gradF m y, x - y⟫

/-- Definitional formula for `ProblemInstance.bregmanDiv`. -/
theorem bregmanDiv_def (P : ProblemInstance M d 𝒵) (m : Fin M)
    (x y : EuclideanSpace ℝ (Fin d)) :
    P.bregmanDiv m x y = P.F m x - P.F m y - ⟪P.gradF m y, x - y⟫ := by rfl

/-- Local Bregman divergence vanishes at `x = y`. -/
@[simp, grind =]
theorem bregmanDiv_self (P : ProblemInstance M d 𝒵) (m : Fin M)
    (x : EuclideanSpace ℝ (Fin d)) : P.bregmanDiv m x x = 0 := by simp [bregmanDiv_def]

/-- Symmetrized local Bregman divergence equals `⟪\nabla F_m(x) - \nabla F_m(y), x - y⟫`. -/
theorem bregmanDiv_add_symm (P : ProblemInstance M d 𝒵) (m : Fin M)
    (x y : EuclideanSpace ℝ (Fin d)) :
    P.bregmanDiv m x y + P.bregmanDiv m y x = ⟪P.gradF m x - P.gradF m y, x - y⟫ := by
  rw [bregmanDiv_def, bregmanDiv_def, show y - x = -(x - y) by abel, inner_neg_right,
    inner_sub_left]
  ring

/-- Orthogonality of a constant vector `v` against client deviations from `finAvgVec x`. -/
theorem finAvg_inner_sub_finAvgVec_eq_zero (v : EuclideanSpace ℝ (Fin d))
    (x : Fin M → EuclideanSpace ℝ (Fin d)) :
    finAvg (fun m : Fin M ↦ ⟪v, x m - finAvgVec x⟫) = 0 := by
  rw [← inner_finAvgVec_right, finAvgVec_sub_finAvgVec, inner_zero_right]

end ProblemInstance

variable {M d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- Base regularity class `\mathcal{P}^{H, B, \sigma}` witnessed at bounded global minimizer
`xStar`. -/
def InProblemClassAt (P : ProblemInstance M d 𝒵) (H B σ : ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < M ∧ 0 ≤ H ∧ 0 ≤ B ∧ 0 ≤ σ ∧
    (∀ m : Fin M, IsProbabilityMeasure (P.dist m)) ∧
    Measurable (Function.uncurry P.loss) ∧
    Measurable (Function.uncurry P.gradLoss) ∧
    (∀ x : EuclideanSpace ℝ (Fin d), ∀ z : 𝒵,
      HasFDerivAt (fun y ↦ P.loss y z) (innerSL ℝ (P.gradLoss x z)) x) ∧
    (∀ m : Fin M, ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (P.loss x) (P.dist m) ∧ ∫ z, P.loss x z ∂(P.dist m) = P.F m x) ∧
    (∀ m : Fin M, ConvexOn ℝ univ (P.F m)) ∧
    (∀ m : Fin M, TauCeti.HasLipschitzGrad H (P.F m) (P.gradF m)) ∧
    (∀ m : Fin M, ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (P.gradLoss x) (P.dist m) ∧ ∫ z, P.gradLoss x z ∂(P.dist m) = P.gradF m x) ∧
    (∀ m : Fin M, ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun z ↦ ‖P.gradLoss x z - P.gradF m x‖ ^ 2) (P.dist m) ∧
        ∫ z, ‖P.gradLoss x z - P.gradF m x‖ ^ 2 ∂(P.dist m) ≤ σ ^ 2) ∧
    IsMinOn P.globalObj univ xStar ∧ ‖xStar‖ ≤ B

/-- Constructor certifying `InProblemClassAt P H B σ xStar` from its component regularity,
unbiasedness, variance, and bounded-optimum conditions. -/
theorem InProblemClassAt.mk {P : ProblemInstance M d 𝒵} {H B σ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M) (hH : 0 ≤ H) (hB : 0 ≤ B) (hσ : 0 ≤ σ)
    (hprob : ∀ m : Fin M, IsProbabilityMeasure (P.dist m))
    (hmeas_loss : Measurable (Function.uncurry P.loss))
    (hmeas_grad : Measurable (Function.uncurry P.gradLoss))
    (hfderiv : ∀ x : EuclideanSpace ℝ (Fin d), ∀ z : 𝒵,
      HasFDerivAt (fun y ↦ P.loss y z) (innerSL ℝ (P.gradLoss x z)) x)
    (hloss_int : ∀ m : Fin M, ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (P.loss x) (P.dist m) ∧ ∫ z, P.loss x z ∂(P.dist m) = P.F m x)
    (hconv : ∀ m : Fin M, ConvexOn ℝ univ (P.F m))
    (hsmooth : ∀ m : Fin M, TauCeti.HasLipschitzGrad H (P.F m) (P.gradF m))
    (hunbiased : ∀ m : Fin M, ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (P.gradLoss x) (P.dist m) ∧ ∫ z, P.gradLoss x z ∂(P.dist m) = P.gradF m x)
    (hvar : ∀ m : Fin M, ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun z ↦ ‖P.gradLoss x z - P.gradF m x‖ ^ 2) (P.dist m) ∧
        ∫ z, ‖P.gradLoss x z - P.gradF m x‖ ^ 2 ∂(P.dist m) ≤ σ ^ 2)
    (hmin : IsMinOn P.globalObj univ xStar) (hxStar : ‖xStar‖ ≤ B) :
    InProblemClassAt P H B σ xStar :=
  ⟨hM, hH, hB, hσ, hprob, hmeas_loss, hmeas_grad, hfderiv, hloss_int, hconv, hsmooth,
    hunbiased, hvar, hmin, hxStar⟩

/-- Base regularity class `\mathcal{P}^{H, B, \sigma}` asserting the existence of a bounded global
minimizer `xStar` with `‖xStar‖ ≤ B`. -/
def InProblemClass (P : ProblemInstance M d 𝒵) (H B σ : ℝ) : Prop :=
  ∃ xStar : EuclideanSpace ℝ (Fin d), InProblemClassAt P H B σ xStar

/-- Definitional formula for `InProblemClass`. -/
theorem inProblemClass_def (P : ProblemInstance M d 𝒵) (H B σ : ℝ) :
    InProblemClass P H B σ = ∃ xStar, InProblemClassAt P H B σ xStar := by rfl

/-- Equivalence characterization of `InProblemClass`. -/
@[simp]
theorem inProblemClass_iff {P : ProblemInstance M d 𝒵} {H B σ : ℝ} :
    InProblemClass P H B σ ↔ ∃ xStar, InProblemClassAt P H B σ xStar := by rfl

/-- Constructor certifying `InProblemClassAt` for a deterministic problem instance
`ProblemInstance.ofDeterministic F gradF`. -/
theorem inProblemClassAt_ofDeterministic {F : Fin M → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {H B σ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M) (hB : 0 ≤ B) (hσ : 0 ≤ σ)
    (hconv : ∀ m : Fin M, ConvexOn ℝ univ (F m))
    (hsmooth : ∀ m : Fin M, TauCeti.HasLipschitzGrad H (F m) (gradF m))
    (hmin : IsMinOn (ProblemInstance.ofDeterministic F gradF).globalObj univ xStar)
    (hxStar : ‖xStar‖ ≤ B) :
    InProblemClassAt (ProblemInstance.ofDeterministic F gradF) H B σ xStar := by
  have hH : 0 ≤ H := (hsmooth ⟨0, hM⟩).nonneg
  have hmeas_loss :
      Measurable (Function.uncurry (ProblemInstance.ofDeterministic F gradF).loss) :=
    measurable_from_prod_countable_left fun m ↦ (hsmooth m).continuous.measurable
  have hmeas_grad :
      Measurable (Function.uncurry (ProblemInstance.ofDeterministic F gradF).gradLoss) :=
    measurable_from_prod_countable_left fun m ↦ (hsmooth m).continuous_grad.measurable
  refine ⟨hM, hH, hB, hσ, fun m ↦ Measure.dirac.isProbabilityMeasure,
    hmeas_loss, hmeas_grad, fun x m ↦ (hsmooth m).hasFDerivAt x,
    fun m x ↦ ⟨integrable_dirac (by simp), integral_dirac _ m⟩, hconv, hsmooth,
    fun m x ↦ ⟨integrable_dirac (by simp), integral_dirac _ m⟩,
    fun m x ↦ ⟨integrable_dirac (by simp), ?_⟩, hmin, hxStar⟩
  simp [integral_dirac, sq_nonneg σ]

namespace InProblemClassAt

variable {P : ProblemInstance M d 𝒵} {H B σ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}

/-- Forgetting the specific witness `xStar` yields `InProblemClass P H B σ`. -/
theorem inProblemClass (h : InProblemClassAt P H B σ xStar) : InProblemClass P H B σ :=
  ⟨xStar, h⟩

/-- Positive client count `0 < M`. -/
theorem M_pos (h : InProblemClassAt P H B σ xStar) : 0 < M := h.1

/-- Nonemptiness of `Fin M`. -/
theorem nonempty_finM (h : InProblemClassAt P H B σ xStar) : Nonempty (Fin M) :=
  Fin.pos_iff_nonempty.mp h.M_pos

/-- Nonnegativity of smoothness parameter `0 ≤ H`. -/
theorem H_nonneg (h : InProblemClassAt P H B σ xStar) : 0 ≤ H := h.2.1

/-- Nonnegativity of optimum norm bound `0 ≤ B`. -/
theorem B_nonneg (h : InProblemClassAt P H B σ xStar) : 0 ≤ B := h.2.2.1

/-- Nonnegativity of stochastic variance parameter `0 ≤ σ`. -/
theorem sigma_nonneg (h : InProblemClassAt P H B σ xStar) : 0 ≤ σ := h.2.2.2.1

/-- Client data distribution `P.dist m` is a probability measure. -/
theorem isProbabilityMeasure (h : InProblemClassAt P H B σ xStar) (m : Fin M) :
    IsProbabilityMeasure (P.dist m) := h.2.2.2.2.1 m

/-- Joint measurability of `P.loss`. -/
theorem measurable_loss (h : InProblemClassAt P H B σ xStar) :
    Measurable (Function.uncurry P.loss) := h.2.2.2.2.2.1

/-- Joint measurability of `P.gradLoss`. -/
theorem measurable_gradLoss (h : InProblemClassAt P H B σ xStar) :
    Measurable (Function.uncurry P.gradLoss) := h.2.2.2.2.2.2.1

/-- Sample-space measurability of `P.gradLoss x` at a fixed iterate `x`. -/
theorem measurable_gradLoss_at (h : InProblemClassAt P H B σ xStar)
    (x : EuclideanSpace ℝ (Fin d)) : Measurable (P.gradLoss x) :=
  h.measurable_gradLoss.of_uncurry_left

/-- Differentiability of `y ↦ P.loss y z` with gradient `P.gradLoss x z`. -/
theorem hasFDerivAt_loss (h : InProblemClassAt P H B σ xStar)
    (x : EuclideanSpace ℝ (Fin d)) (z : 𝒵) :
    HasFDerivAt (fun y ↦ P.loss y z) (innerSL ℝ (P.gradLoss x z)) x :=
  h.2.2.2.2.2.2.2.1 x z

/-- Integrability of `P.loss x` under `P.dist m`. -/
theorem integrable_loss (h : InProblemClassAt P H B σ xStar) (m : Fin M)
    (x : EuclideanSpace ℝ (Fin d)) : Integrable (P.loss x) (P.dist m) :=
  (h.2.2.2.2.2.2.2.2.1 m x).1

/-- Population loss identity `∫ z, P.loss x z ∂(P.dist m) = P.F m x`. -/
theorem integral_loss (h : InProblemClassAt P H B σ xStar) (m : Fin M)
    (x : EuclideanSpace ℝ (Fin d)) : ∫ z, P.loss x z ∂(P.dist m) = P.F m x :=
  (h.2.2.2.2.2.2.2.2.1 m x).2

/-- Convexity of each client objective `P.F m`. -/
theorem convexOn (h : InProblemClassAt P H B σ xStar) (m : Fin M) :
    ConvexOn ℝ univ (P.F m) := h.2.2.2.2.2.2.2.2.2.1 m

/-- `H`-smoothness of each client objective `P.F m` with gradient `P.gradF m`. -/
theorem hasLipschitzGrad (h : InProblemClassAt P H B σ xStar) (m : Fin M) :
    TauCeti.HasLipschitzGrad H (P.F m) (P.gradF m) := h.2.2.2.2.2.2.2.2.2.2.1 m

/-- Bochner integrability of `P.gradLoss x` under `P.dist m`. -/
theorem integrable_gradLoss (h : InProblemClassAt P H B σ xStar) (m : Fin M)
    (x : EuclideanSpace ℝ (Fin d)) : Integrable (P.gradLoss x) (P.dist m) :=
  (h.2.2.2.2.2.2.2.2.2.2.2.1 m x).1

/-- Unbiasedness `∫ z, P.gradLoss x z ∂(P.dist m) = P.gradF m x`. -/
theorem unbiased (h : InProblemClassAt P H B σ xStar) (m : Fin M)
    (x : EuclideanSpace ℝ (Fin d)) : ∫ z, P.gradLoss x z ∂(P.dist m) = P.gradF m x :=
  (h.2.2.2.2.2.2.2.2.2.2.2.1 m x).2

/-- Integrability of squared gradient noise `‖P.gradLoss x z - P.gradF m x‖ ^ 2`. -/
theorem integrable_noise_sq (h : InProblemClassAt P H B σ xStar) (m : Fin M)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z ↦ ‖P.gradLoss x z - P.gradF m x‖ ^ 2) (P.dist m) :=
  (h.2.2.2.2.2.2.2.2.2.2.2.2.1 m x).1

/-- Variance bound `∫ z, ‖P.gradLoss x z - P.gradF m x‖ ^ 2 ∂(P.dist m) ≤ σ ^ 2`. -/
theorem variance_le (h : InProblemClassAt P H B σ xStar) (m : Fin M)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ z, ‖P.gradLoss x z - P.gradF m x‖ ^ 2 ∂(P.dist m) ≤ σ ^ 2 :=
  (h.2.2.2.2.2.2.2.2.2.2.2.2.1 m x).2

/-- Global optimality of `xStar` for `P.globalObj`. -/
theorem isMinOn (h : InProblemClassAt P H B σ xStar) :
    IsMinOn P.globalObj univ xStar := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Norm bound `‖xStar‖ ≤ B`. -/
theorem norm_xStar_le (h : InProblemClassAt P H B σ xStar) :
    ‖xStar‖ ≤ B := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Centered stochastic gradient noise has zero expectation under `P.dist m`. -/
theorem integral_noise_eq_zero (h : InProblemClassAt P H B σ xStar) (m : Fin M)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ z, (P.gradLoss x z - P.gradF m x) ∂(P.dist m) = 0 := by
  have : IsProbabilityMeasure (P.dist m) := h.isProbabilityMeasure m
  rw [integral_sub (h.integrable_gradLoss m x) (integrable_const (P.gradF m x)),
    h.unbiased m x, integral_const, probReal_univ, one_smul, sub_self]

/-- Square-integrability of `‖P.gradLoss x z‖ ^ 2` under `P.dist m`. -/
theorem integrable_gradLoss_norm_sq (h : InProblemClassAt P H B σ xStar) (m : Fin M)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z ↦ ‖P.gradLoss x z‖ ^ 2) (P.dist m) := by
  have : IsProbabilityMeasure (P.dist m) := h.isProbabilityMeasure m
  have hm : Measurable fun z ↦ P.gradLoss x z - P.gradF m x :=
    (h.measurable_gradLoss_at x).sub measurable_const
  have hsub := integrable_norm_sub_sq hm (h.integrable_noise_sq m x) (-P.gradF m x)
  simpa only [sub_neg_eq_add, sub_add_cancel] using hsub

/-- Second-moment bound `\mathbb{E}_{z \sim \mathcal{D}_m}[‖\nabla f(x; z)‖^2] ≤
‖\nabla F_m(x)‖^2 + \sigma^2` on client `m`. -/
theorem second_moment_le (h : InProblemClassAt P H B σ xStar) (m : Fin M)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ z, ‖P.gradLoss x z‖ ^ 2 ∂(P.dist m) ≤ ‖P.gradF m x‖ ^ 2 + σ ^ 2 := by
  have : IsProbabilityMeasure (P.dist m) := h.isProbabilityMeasure m
  rw [integral_norm_sub_mean_sq (h.measurable_gradLoss_at x)
    (h.integrable_noise_sq m x) (h.unbiased m x)]
  linarith [h.variance_le m x]

/-- Nonnegativity of local Bregman divergence by convexity of `P.F m`. -/
theorem bregmanDiv_nonneg (h : InProblemClassAt P H B σ xStar) (m : Fin M)
    (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ P.bregmanDiv m y x := by
  have hle := (h.convexOn m).add_inner_le_of_hasFDerivAt ((h.hasLipschitzGrad m).hasFDerivAt x) y
  rw [ProblemInstance.bregmanDiv_def]; linarith

/-- Smoothness upper bound `P.bregmanDiv m y x ≤ (H / 2) * ‖x - y‖ ^ 2`. -/
theorem bregmanDiv_le (h : InProblemClassAt P H B σ xStar) (m : Fin M)
    (x y : EuclideanSpace ℝ (Fin d)) : P.bregmanDiv m y x ≤ (H / 2) * ‖x - y‖ ^ 2 := by
  have hle := (h.hasLipschitzGrad m).apply_le_add_inner_add_div_norm_sq x y
  rw [ProblemInstance.bregmanDiv_def, norm_sub_rev x y]; linarith

/-- **Quadratic smoothness and convexity sandwich** for client Bregman divergences. -/
theorem bregmanDiv_sandwich (h : InProblemClassAt P H B σ xStar) (m : Fin M)
    (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ P.bregmanDiv m y x ∧ P.bregmanDiv m y x ≤ (H / 2) * ‖x - y‖ ^ 2 :=
  ⟨h.bregmanDiv_nonneg m x y, h.bregmanDiv_le m x y⟩

/-- Monotonicity of each local gradient `0 ≤ ⟪P.gradF m x - P.gradF m y, x - y⟫`. -/
theorem inner_gradF_sub_nonneg (h : InProblemClassAt P H B σ xStar) (m : Fin M)
    (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ ⟪P.gradF m x - P.gradF m y, x - y⟫ := by
  rw [← P.bregmanDiv_add_symm m x y]
  exact add_nonneg (h.bregmanDiv_nonneg m y x) (h.bregmanDiv_nonneg m x y)

/-- Convexity of the global average objective `P.globalObj`. -/
theorem convexOn_globalObj (h : InProblemClassAt P H B σ xStar) :
    ConvexOn ℝ univ P.globalObj := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [ProblemInstance.globalObj_def, smul_eq_mul]
  calc
    finAvg (fun m : Fin M ↦ P.F m (a • x + b • y))
      ≤ finAvg (fun m : Fin M ↦ a * P.F m x + b * P.F m y) :=
        finAvg_mono fun m ↦ (h.convexOn m).2 hx hy ha hb hab
    _ = a * finAvg (fun m : Fin M ↦ P.F m x) + b * finAvg (fun m : Fin M ↦ P.F m y) := by
        rw [finAvg_add, finAvg_const_mul, finAvg_const_mul]

/-- `H`-smoothness of `P.globalObj` with gradient `P.globalGrad`. -/
theorem hasLipschitzGrad_globalObj (h : InProblemClassAt P H B σ xStar) :
    TauCeti.HasLipschitzGrad H P.globalObj P.globalGrad := by
  have : Nonempty (Fin M) := h.nonempty_finM
  refine ⟨h.H_nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum : HasFDerivAt (fun z ↦ ∑ m : Fin M, P.F m z)
        (∑ m : Fin M, innerSL ℝ (P.gradF m x)) x :=
      HasFDerivAt.fun_sum fun m _ ↦ (h.hasLipschitzGrad m).hasFDerivAt x
    refine (hsum.const_smul (Fintype.card (Fin M) : ℝ)⁻¹).congr_fderiv ?_
    ext v; simp [ProblemInstance.globalGrad_def, finAvgVec_def]
  · rw [ProblemInstance.globalGrad_def, ProblemInstance.globalGrad_def, ← finAvgVec_sub]
    calc
      ‖finAvgVec (fun m : Fin M ↦ P.gradF m x - P.gradF m y)‖
        ≤ finAvg (fun m : Fin M ↦ ‖P.gradF m x - P.gradF m y‖) := norm_finAvgVec_le _
      _ ≤ finAvg (fun _ : Fin M ↦ H * ‖x - y‖) :=
          finAvg_mono fun m ↦ (h.hasLipschitzGrad m).lipschitz x y
      _ = H * ‖x - y‖ := finAvg_const _

/-- Fermat stationarity `P.globalGrad xStar = 0` at the global minimizer `xStar`. -/
theorem globalGrad_xStar (h : InProblemClassAt P H B σ xStar) : P.globalGrad xStar = 0 :=
  h.hasLipschitzGrad_globalObj.grad_eq_zero_of_isMin h.isMinOn

/-- Global optimality inequality `P.globalObj xStar ≤ P.globalObj x`. -/
theorem globalObj_xStar_le (h : InProblemClassAt P H B σ xStar)
    (x : EuclideanSpace ℝ (Fin d)) : P.globalObj xStar ≤ P.globalObj x :=
  h.isMinOn (mem_univ x)

/-- Nonnegativity of global function suboptimality `0 ≤ P.globalObj x - P.globalObj xStar`. -/
theorem sub_globalObj_xStar_nonneg (h : InProblemClassAt P H B σ xStar)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ P.globalObj x - P.globalObj xStar :=
  sub_nonneg.mpr (h.globalObj_xStar_le x)

/-- Self-bounding inequality
`‖P.globalGrad x‖ ^ 2 ≤ 2 * H * (P.globalObj x - P.globalObj xStar)`. -/
theorem norm_globalGrad_sq_le (h : InProblemClassAt P H B σ xStar)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖P.globalGrad x‖ ^ 2 ≤ 2 * H * (P.globalObj x - P.globalObj xStar) :=
  h.hasLipschitzGrad_globalObj.norm_grad_sq_le_two_mul_sub_of_isMin h.isMinOn x

/-- Any two global minimizers of `P.globalObj` achieve the same optimal value. -/
theorem globalObj_eq_of_isMinOn (h : InProblemClassAt P H B σ xStar)
    {yStar : EuclideanSpace ℝ (Fin d)} (hy : IsMinOn P.globalObj univ yStar) :
    P.globalObj yStar = P.globalObj xStar :=
  le_antisymm (hy (mem_univ xStar)) (h.isMinOn (mem_univ yStar))

end InProblemClassAt

end ProblemClasses

end Papers.arxiv_2607_14731

end
