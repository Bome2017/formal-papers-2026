module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Barbarino, "A short note on
   $A_\alpha$-eigenvalues for simple graphs", arXiv:2601.18365 (v1),
   https://arxiv.org/abs/2601.18365. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.ConvexAdjRadius
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Comparison of $A_\alpha$ Spectral Radius Lower Bounds

For a simple graph with maximum degree $\Delta$ and minimum degree $\delta$, and a convex
combination parameter $\alpha \ge 0$, two classical lower bounds on the $A_\alpha$-spectral radius
$\lambda_1(A_\alpha)$ are given by
$$g(\Delta, \alpha) = \frac{1}{2}\left(\alpha(\Delta + 1) +
  \sqrt{\alpha^2(\Delta + 1)^2 + 4\Delta(1 - 2\alpha)}\right)$$
and
$$f(\delta, \Delta, \alpha) = \frac{1}{2}\left(\alpha(\Delta + \delta) +
  \sqrt{\alpha^2(\Delta - \delta)^2 + 4\Delta(1 - \alpha)^2}\right).$$
This module formalizes the complete algebraic comparison between $f(\delta, \Delta, \alpha)$
and $g(\Delta, \alpha)$, establishing when $f > g$, when $f = g$, and when $f < g$.

## Main declarations

- `nikiforovBoundUnhalved`, `silvaBoundUnhalved`, `nikiforovBound`, `silvaBound`: unhalved and
  halved spectral radius lower bound formulas (reusing `SimpleGraph.nikiforovAlphaBound` and
  `SimpleGraph.silvaAlphaBound`) together with `_def` unfolding lemmas, `two_mul_*` doubling
  identities, and scoped `@[scoped simp]` specializations at $\alpha = 0$, $\alpha = 1$,
  $\delta = 1$, and $\Delta = 0$.
- `alphaDiscriminant_eq`, `alphaDiscriminant_nonneg`, `silvaDiscriminant_nonneg`: discriminant
  rewrite and nonnegativity for $\Delta \ge 0$.
- `nikiforovBoundUnhalved_le_silvaBoundUnhalved`,
  `silvaBoundUnhalved_eq_nikiforovBoundUnhalved_iff`, `nikiforovBound_le_silvaBound`,
  `silvaBound_eq_nikiforovBound_iff_of_one_le`, `nikiforovBound_le_silvaBound_nat`,
  `silvaBound_eq_nikiforovBound_nat_iff_of_one_le`: dominance $g \le f$ and equality
  characterization when $\delta \ge 1$.
- `silvaBoundUnhalved_zero_le_nikiforovBoundUnhalved`,
  `silvaBoundUnhalved_zero_eq_nikiforovBoundUnhalved_iff`,
  `silvaBoundUnhalved_le_nikiforovBoundUnhalved_of_eq_zero`,
  `silvaBoundUnhalved_eq_nikiforovBoundUnhalved_iff_of_eq_zero`,
  `silvaBound_zero_le_nikiforovBound`, `silvaBound_zero_eq_nikiforovBound_iff`,
  `silvaBound_zero_le_nikiforovBound_nat`, `silvaBound_zero_eq_nikiforovBound_nat_iff`: reversal
  $f \le g$ and equality characterization when $\delta = 0$.
- `silvaBound_gt_nikiforovBound_iff`, `silvaBound_eq_nikiforovBound_iff`,
  `silvaBound_lt_nikiforovBound_iff`, `boundComparison_trichotomy`: complete trichotomy for
  nonnegative integer degrees $0 \le \delta \le \Delta$ and $\alpha \ge 0$.
- `benchmark_strict_improvement_witness`,
  `benchmark_isolated_vertex_strict_reversal_witness`,
  `benchmark_edgeless_alpha_one_reversal_witness`,
  `benchmark_isolated_vertex_alpha_one_equality_witness`: concrete numerical benchmark witnesses
  across all regimes.

## Source correspondence

Formalizes Section 2 (`Main Results`) of `main.tex`
(`arXiv:2601.18365v1`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_18365

/-! ### Bound Definitions and Basic Evaluation API -/

/-- Unhalved $A_\alpha$-spectral radius lower bound in terms of the maximum degree $\Delta$ and
parameter $\alpha$. -/
@[expose] noncomputable def nikiforovBoundUnhalved (Δ α : ℝ) : ℝ :=
  α * (Δ + 1) + Real.sqrt (α ^ 2 * (Δ + 1) ^ 2 + 4 * Δ * (1 - 2 * α))

/-- Unhalved $A_\alpha$-spectral radius lower bound in terms of the minimum degree $\delta$,
maximum degree $\Delta$, and parameter $\alpha$. -/
@[expose] noncomputable def silvaBoundUnhalved (δ Δ α : ℝ) : ℝ :=
  α * (Δ + δ) + Real.sqrt (α ^ 2 * (Δ - δ) ^ 2 + 4 * Δ * (1 - α) ^ 2)

/-- Halved $A_\alpha$-spectral radius lower bound $g(\Delta, \alpha)$ depending only on the
maximum degree $\Delta$ and parameter $\alpha$. -/
noncomputable abbrev nikiforovBound : ℝ → ℝ → ℝ :=
  SimpleGraph.nikiforovAlphaBound

/-- Halved $A_\alpha$-spectral radius lower bound $f(\delta, \Delta, \alpha)$ depending on the
minimum degree $\delta$, maximum degree $\Delta$, and parameter $\alpha$. -/
noncomputable abbrev silvaBound : ℝ → ℝ → ℝ → ℝ :=
  SimpleGraph.silvaAlphaBound

/-- Unfolding lemma for `nikiforovBoundUnhalved`. -/
theorem nikiforovBoundUnhalved_def (Δ α : ℝ) :
    nikiforovBoundUnhalved Δ α =
      α * (Δ + 1) + Real.sqrt (α ^ 2 * (Δ + 1) ^ 2 + 4 * Δ * (1 - 2 * α)) :=
  rfl

/-- Unfolding lemma for `silvaBoundUnhalved`. -/
theorem silvaBoundUnhalved_def (δ Δ α : ℝ) :
    silvaBoundUnhalved δ Δ α =
      α * (Δ + δ) + Real.sqrt (α ^ 2 * (Δ - δ) ^ 2 + 4 * Δ * (1 - α) ^ 2) :=
  rfl

/-- Unfolding lemma for `nikiforovBound`. -/
theorem nikiforovBound_def (Δ α : ℝ) :
    nikiforovBound Δ α = nikiforovBoundUnhalved Δ α / 2 :=
  rfl

/-- Unfolding lemma for `silvaBound`. -/
theorem silvaBound_def (δ Δ α : ℝ) :
    silvaBound δ Δ α = silvaBoundUnhalved δ Δ α / 2 :=
  rfl

/-- Doubling `nikiforovBound` recovers `nikiforovBoundUnhalved`. -/
@[scoped simp]
theorem two_mul_nikiforovBound (Δ α : ℝ) :
    2 * nikiforovBound Δ α = nikiforovBoundUnhalved Δ α := by
  rw [nikiforovBound_def]
  ring

/-- Doubling `silvaBound` recovers `silvaBoundUnhalved`. -/
@[scoped simp]
theorem two_mul_silvaBound (δ Δ α : ℝ) :
    2 * silvaBound δ Δ α = silvaBoundUnhalved δ Δ α := by
  rw [silvaBound_def]
  ring

/-! ### Discriminant Identity and Nonnegativity -/

/-- Discriminant rewrite showing that the radicand in `nikiforovBoundUnhalved` matches the
radicand in `silvaBoundUnhalved` at $\delta = 1$. -/
theorem alphaDiscriminant_eq (Δ α : ℝ) :
    α ^ 2 * (Δ + 1) ^ 2 + 4 * Δ * (1 - 2 * α) =
      α ^ 2 * (Δ - 1) ^ 2 + 4 * Δ * (1 - α) ^ 2 := by
  ring

/-- Nonnegativity of the discriminant in `nikiforovBoundUnhalved` for all $\Delta \ge 0$ and
$\alpha \in \mathbb{R}$. -/
theorem alphaDiscriminant_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) (α : ℝ) :
    0 ≤ α ^ 2 * (Δ + 1) ^ 2 + 4 * Δ * (1 - 2 * α) := by
  rw [alphaDiscriminant_eq]
  positivity

/-- Nonnegativity of the discriminant in `silvaBoundUnhalved` for all $\Delta \ge 0$ and
$\delta, \alpha \in \mathbb{R}$. -/
theorem silvaDiscriminant_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) (δ α : ℝ) :
    0 ≤ α ^ 2 * (Δ - δ) ^ 2 + 4 * Δ * (1 - α) ^ 2 := by
  positivity

private lemma sqrt_four_mul (Δ : ℝ) : Real.sqrt (4 * Δ) = 2 * Real.sqrt Δ := by
  rw [show (4 : ℝ) * Δ = 2 ^ 2 * Δ by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

private lemma add_abs_sub_eq_two_max (a b : ℝ) : a + b + |a - b| = 2 * max a b := by
  rcases le_total a b with hab | hab
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), max_eq_right hab]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hab), max_eq_left hab]
    ring

/-- Evaluation of `nikiforovBoundUnhalved` at $\alpha = 0$. -/
@[scoped simp, scoped grind =]
theorem nikiforovBoundUnhalved_zero_right (Δ : ℝ) :
    nikiforovBoundUnhalved Δ 0 = 2 * Real.sqrt Δ := by
  rw [nikiforovBoundUnhalved_def,
    show (0 : ℝ) ^ 2 * (Δ + 1) ^ 2 + 4 * Δ * (1 - 2 * 0) = 4 * Δ by ring,
    sqrt_four_mul, zero_mul, zero_add]

/-- Evaluation of `silvaBoundUnhalved` at $\alpha = 0$. -/
@[scoped simp, scoped grind =]
theorem silvaBoundUnhalved_zero_right (δ Δ : ℝ) :
    silvaBoundUnhalved δ Δ 0 = 2 * Real.sqrt Δ := by
  rw [silvaBoundUnhalved_def,
    show (0 : ℝ) ^ 2 * (Δ - δ) ^ 2 + 4 * Δ * (1 - 0) ^ 2 = 4 * Δ by ring,
    sqrt_four_mul, zero_mul, zero_add]

/-- Evaluation of `nikiforovBound` at $\alpha = 0$. -/
@[scoped simp, scoped grind =]
theorem nikiforovBound_zero_right (Δ : ℝ) :
    nikiforovBound Δ 0 = Real.sqrt Δ := by
  rw [nikiforovBound_def, nikiforovBoundUnhalved_zero_right]
  ring

/-- Evaluation of `silvaBound` at $\alpha = 0$. -/
@[scoped simp, scoped grind =]
theorem silvaBound_zero_right (δ Δ : ℝ) :
    silvaBound δ Δ 0 = Real.sqrt Δ := by
  rw [silvaBound_def, silvaBoundUnhalved_zero_right]
  ring

/-- Evaluation of `nikiforovBoundUnhalved` at $\alpha = 1$. -/
@[scoped simp, scoped grind =]
theorem nikiforovBoundUnhalved_one_right (Δ : ℝ) :
    nikiforovBoundUnhalved Δ 1 = 2 * max Δ 1 := by
  rw [nikiforovBoundUnhalved_def, alphaDiscriminant_eq,
    show (1 : ℝ) ^ 2 * (Δ - 1) ^ 2 + 4 * Δ * (1 - 1) ^ 2 = (Δ - 1) ^ 2 by ring,
    Real.sqrt_sq_eq_abs, one_mul, add_abs_sub_eq_two_max]

/-- Evaluation of `silvaBoundUnhalved` at $\alpha = 1$. -/
@[scoped simp, scoped grind =]
theorem silvaBoundUnhalved_one_right (δ Δ : ℝ) :
    silvaBoundUnhalved δ Δ 1 = 2 * max Δ δ := by
  rw [silvaBoundUnhalved_def,
    show (1 : ℝ) ^ 2 * (Δ - δ) ^ 2 + 4 * Δ * (1 - 1) ^ 2 = (Δ - δ) ^ 2 by ring,
    Real.sqrt_sq_eq_abs, one_mul, add_abs_sub_eq_two_max]

/-- Evaluation of `nikiforovBound` at $\alpha = 1$. -/
@[scoped simp, scoped grind =]
theorem nikiforovBound_one_right (Δ : ℝ) :
    nikiforovBound Δ 1 = max Δ 1 := by
  rw [nikiforovBound_def, nikiforovBoundUnhalved_one_right]
  ring

/-- Evaluation of `silvaBound` at $\alpha = 1$. -/
@[scoped simp, scoped grind =]
theorem silvaBound_one_right (δ Δ : ℝ) :
    silvaBound δ Δ 1 = max Δ δ := by
  rw [silvaBound_def, silvaBoundUnhalved_one_right]
  ring

/-- At $\delta = 1$, `silvaBoundUnhalved` agrees identically with `nikiforovBoundUnhalved`. -/
@[scoped simp, scoped grind =]
theorem silvaBoundUnhalved_one_left (Δ α : ℝ) :
    silvaBoundUnhalved 1 Δ α = nikiforovBoundUnhalved Δ α := by
  rw [silvaBoundUnhalved_def, nikiforovBoundUnhalved_def, alphaDiscriminant_eq]

/-- At $\delta = 1$, `silvaBound` agrees identically with `nikiforovBound`. -/
@[scoped simp, scoped grind =]
theorem silvaBound_one_left (Δ α : ℝ) :
    silvaBound 1 Δ α = nikiforovBound Δ α :=
  (SimpleGraph.nikiforovAlphaBound_eq_silvaAlphaBound_one Δ α).symm

/-- Evaluation of `nikiforovBoundUnhalved` at $\Delta = 0$. -/
@[scoped simp, scoped grind =]
theorem nikiforovBoundUnhalved_zero_left (α : ℝ) :
    nikiforovBoundUnhalved 0 α = 2 * max α 0 := by
  rw [nikiforovBoundUnhalved_def,
    show α ^ 2 * (0 + 1) ^ 2 + 4 * 0 * (1 - 2 * α) = α ^ 2 by ring,
    Real.sqrt_sq_eq_abs, zero_add, mul_one]
  simpa [zero_add] using add_abs_sub_eq_two_max α 0

/-- Evaluation of `silvaBoundUnhalved` at $\Delta = 0$. -/
@[scoped simp, scoped grind =]
theorem silvaBoundUnhalved_zero_mid (δ α : ℝ) :
    silvaBoundUnhalved δ 0 α = 2 * max (α * δ) 0 := by
  rw [silvaBoundUnhalved_def,
    show α ^ 2 * (0 - δ) ^ 2 + 4 * 0 * (1 - α) ^ 2 = (α * δ) ^ 2 by ring,
    Real.sqrt_sq_eq_abs, zero_add]
  simpa [zero_add] using add_abs_sub_eq_two_max (α * δ) 0

/-- Evaluation of `silvaBoundUnhalved` at $\delta = 0$ and $\Delta = 0$. -/
theorem silvaBoundUnhalved_zero_zero (α : ℝ) :
    silvaBoundUnhalved 0 0 α = 0 := by
  simp

/-- Evaluation of `nikiforovBound` at $\Delta = 0$. -/
@[scoped simp, scoped grind =]
theorem nikiforovBound_zero_left (α : ℝ) :
    nikiforovBound 0 α = max α 0 := by
  rw [nikiforovBound_def, nikiforovBoundUnhalved_zero_left]
  ring

/-- Evaluation of `silvaBound` at $\Delta = 0$. -/
@[scoped simp, scoped grind =]
theorem silvaBound_zero_mid (δ α : ℝ) :
    silvaBound δ 0 α = max (α * δ) 0 := by
  rw [silvaBound_def, silvaBoundUnhalved_zero_mid]
  ring

/-- Evaluation of `silvaBound` at $\delta = 0$ and $\Delta = 0$. -/
theorem silvaBound_zero_zero (α : ℝ) :
    silvaBound 0 0 α = 0 := by
  simp

/-! ### Positive Minimum Degree Comparison -/

private noncomputable def silvaRad (δ Δ α : ℝ) : ℝ :=
  α ^ 2 * (Δ - δ) ^ 2 + 4 * Δ * (1 - α) ^ 2

private lemma silvaRad_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) (δ α : ℝ) :
    0 ≤ silvaRad δ Δ α := by
  unfold silvaRad
  positivity

private lemma le_sqrt_of_sq_le {u y : ℝ} (huy : u ^ 2 ≤ y) : u ≤ Real.sqrt y :=
  (le_abs_self u).trans <| (Real.sqrt_sq_eq_abs u).symm.trans_le (Real.sqrt_le_sqrt huy)

private lemma prop1_sq_diff {Δ : ℝ} (hΔ : 0 ≤ Δ) (δ α : ℝ) :
    (α * (δ - 1) + Real.sqrt (silvaRad δ Δ α)) ^ 2 -
        (Real.sqrt (silvaRad 1 Δ α)) ^ 2 =
      2 * α * (δ - 1) * (Real.sqrt (silvaRad δ Δ α) - α * (Δ - δ)) := by
  have hx : (Real.sqrt (silvaRad δ Δ α)) ^ 2 = silvaRad δ Δ α :=
    Real.sq_sqrt (silvaRad_nonneg hΔ δ α)
  have hy : (Real.sqrt (silvaRad 1 Δ α)) ^ 2 = silvaRad 1 Δ α :=
    Real.sq_sqrt (silvaRad_nonneg hΔ 1 α)
  calc
    (α * (δ - 1) + Real.sqrt (silvaRad δ Δ α)) ^ 2 - (Real.sqrt (silvaRad 1 Δ α)) ^ 2
        = α ^ 2 * (δ - 1) ^ 2 + 2 * α * (δ - 1) * Real.sqrt (silvaRad δ Δ α) +
            (Real.sqrt (silvaRad δ Δ α)) ^ 2 - (Real.sqrt (silvaRad 1 Δ α)) ^ 2 := by ring
    _ = α ^ 2 * (δ - 1) ^ 2 + 2 * α * (δ - 1) * Real.sqrt (silvaRad δ Δ α) +
          silvaRad δ Δ α - silvaRad 1 Δ α := by rw [hx, hy]
    _ = 2 * α * (δ - 1) * (Real.sqrt (silvaRad δ Δ α) - α * (Δ - δ)) := by
          unfold silvaRad
          ring

private lemma prop1_sub_iff (Δ δ α : ℝ) :
    nikiforovBoundUnhalved Δ α ≤ silvaBoundUnhalved δ Δ α ↔
      Real.sqrt (silvaRad 1 Δ α) ≤ α * (δ - 1) + Real.sqrt (silvaRad δ Δ α) := by
  rw [nikiforovBoundUnhalved_def, alphaDiscriminant_eq, silvaBoundUnhalved_def]
  change α * (Δ + 1) + Real.sqrt (silvaRad 1 Δ α) ≤ α * (Δ + δ) + Real.sqrt (silvaRad δ Δ α) ↔ _
  constructor <;> intro h <;> linarith

private lemma prop1_eq_iff (Δ δ α : ℝ) :
    silvaBoundUnhalved δ Δ α = nikiforovBoundUnhalved Δ α ↔
      α * (δ - 1) + Real.sqrt (silvaRad δ Δ α) = Real.sqrt (silvaRad 1 Δ α) := by
  rw [silvaBoundUnhalved_def, nikiforovBoundUnhalved_def, alphaDiscriminant_eq]
  change α * (Δ + δ) + Real.sqrt (silvaRad δ Δ α) = α * (Δ + 1) + Real.sqrt (silvaRad 1 Δ α) ↔ _
  constructor <;> intro h <;> linarith

/-- When $\Delta \ge \delta \ge 1$ and $\alpha \ge 0$, the unhalved bound `silvaBoundUnhalved`
dominates `nikiforovBoundUnhalved`. -/
theorem nikiforovBoundUnhalved_le_silvaBoundUnhalved
    (Δ δ α : ℝ) (hδ : 1 ≤ δ) (hΔ : δ ≤ Δ) (hα : 0 ≤ α) :
    nikiforovBoundUnhalved Δ α ≤ silvaBoundUnhalved δ Δ α := by
  rw [prop1_sub_iff]
  have hΔ0 : 0 ≤ Δ := by linarith
  have hrad : (α * (Δ - δ)) ^ 2 ≤ silvaRad δ Δ α := by
    unfold silvaRad
    have hrem : 0 ≤ 4 * Δ * (1 - α) ^ 2 := by positivity
    linarith
  have hsqrt : α * (Δ - δ) ≤ Real.sqrt (silvaRad δ Δ α) := le_sqrt_of_sq_le hrad
  have hdiff : 0 ≤ (α * (δ - 1) + Real.sqrt (silvaRad δ Δ α)) ^ 2 -
      (Real.sqrt (silvaRad 1 Δ α)) ^ 2 := by
    rw [prop1_sq_diff hΔ0 δ α]
    have h1 : 0 ≤ 2 * α * (δ - 1) := by
      have hδ1 : 0 ≤ δ - 1 := sub_nonneg.mpr hδ
      positivity
    exact mul_nonneg h1 (sub_nonneg.mpr hsqrt)
  have hsq : (Real.sqrt (silvaRad 1 Δ α)) ^ 2 ≤
      (α * (δ - 1) + Real.sqrt (silvaRad δ Δ α)) ^ 2 := sub_nonneg.mp hdiff
  have hlhs : 0 ≤ α * (δ - 1) + Real.sqrt (silvaRad δ Δ α) := by
    have hδ1 : 0 ≤ δ - 1 := sub_nonneg.mpr hδ
    positivity
  exact abs_le_of_sq_le_sq' hsq hlhs |>.2

/-- Equality characterization between `silvaBoundUnhalved` and `nikiforovBoundUnhalved` when
$\Delta \ge \delta \ge 1$ and $\alpha \ge 0$. -/
theorem silvaBoundUnhalved_eq_nikiforovBoundUnhalved_iff
    (Δ δ α : ℝ) (hδ : 1 ≤ δ) (hΔ : δ ≤ Δ) (hα : 0 ≤ α) :
    silvaBoundUnhalved δ Δ α = nikiforovBoundUnhalved Δ α ↔ δ = 1 ∨ α = 0 ∨ α = 1 := by
  rw [prop1_eq_iff]
  have hΔ0 : 0 ≤ Δ := by linarith
  have hlhs : 0 ≤ α * (δ - 1) + Real.sqrt (silvaRad δ Δ α) := by
    have hδ1 : 0 ≤ δ - 1 := sub_nonneg.mpr hδ
    positivity
  have hrhs : 0 ≤ Real.sqrt (silvaRad 1 Δ α) := Real.sqrt_nonneg _
  rw [← sq_eq_sq₀ hlhs hrhs, ← sub_eq_zero, prop1_sq_diff hΔ0 δ α]
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero]
  have hsqrt_eq : Real.sqrt (silvaRad δ Δ α) = α * (Δ - δ) ↔ α = 1 := by
    have hu : 0 ≤ α * (Δ - δ) := mul_nonneg hα (sub_nonneg.mpr hΔ)
    rw [Real.sqrt_eq_iff_eq_sq (silvaRad_nonneg hΔ0 δ α) hu]
    have hsub : silvaRad δ Δ α - (α * (Δ - δ)) ^ 2 = 4 * Δ * (1 - α) ^ 2 := by
      unfold silvaRad
      ring
    rw [← sub_eq_zero, hsub]
    have hΔpos : Δ ≠ 0 := by linarith
    simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, hΔpos, sq_eq_zero_iff, sub_eq_zero]
    exact eq_comm
  rw [hsqrt_eq]
  tauto

/-- When $\Delta \ge \delta \ge 1$ and $\alpha \ge 0$, the halved bound `silvaBound` dominates
`nikiforovBound`. -/
theorem nikiforovBound_le_silvaBound
    (Δ δ α : ℝ) (hδ : 1 ≤ δ) (hΔ : δ ≤ Δ) (hα : 0 ≤ α) :
    nikiforovBound Δ α ≤ silvaBound δ Δ α := by
  rw [nikiforovBound_def, silvaBound_def]
  exact div_le_div_of_nonneg_right
    (nikiforovBoundUnhalved_le_silvaBoundUnhalved Δ δ α hδ hΔ hα) (by norm_num)

/-- Equality characterization between `silvaBound` and `nikiforovBound` when
$\Delta \ge \delta \ge 1$ and $\alpha \ge 0$. -/
theorem silvaBound_eq_nikiforovBound_iff_of_one_le
    (Δ δ α : ℝ) (hδ : 1 ≤ δ) (hΔ : δ ≤ Δ) (hα : 0 ≤ α) :
    silvaBound δ Δ α = nikiforovBound Δ α ↔ δ = 1 ∨ α = 0 ∨ α = 1 := by
  rw [silvaBound_def, nikiforovBound_def, div_left_inj₀ (by norm_num)]
  exact silvaBoundUnhalved_eq_nikiforovBoundUnhalved_iff Δ δ α hδ hΔ hα

/-- Natural-number degree specialization of `nikiforovBound_le_silvaBound` for
$1 \le \delta \le \Delta$ and $\alpha \ge 0$. -/
theorem nikiforovBound_le_silvaBound_nat
    (δ Δ : ℕ) (hδ : 1 ≤ δ) (hΔ : δ ≤ Δ) {α : ℝ} (hα : 0 ≤ α) :
    nikiforovBound Δ α ≤ silvaBound δ Δ α :=
  nikiforovBound_le_silvaBound Δ δ α (Nat.one_le_cast.mpr hδ) (Nat.cast_le.mpr hΔ) hα

/-- Natural-number degree specialization of `silvaBound_eq_nikiforovBound_iff_of_one_le` for
$1 \le \delta \le \Delta$ and $\alpha \ge 0$. -/
theorem silvaBound_eq_nikiforovBound_nat_iff_of_one_le
    (δ Δ : ℕ) (hδ : 1 ≤ δ) (hΔ : δ ≤ Δ) {α : ℝ} (hα : 0 ≤ α) :
    silvaBound δ Δ α = nikiforovBound Δ α ↔ δ = 1 ∨ α = 0 ∨ α = 1 := by
  rw [silvaBound_eq_nikiforovBound_iff_of_one_le Δ δ α
    (Nat.one_le_cast.mpr hδ) (Nat.cast_le.mpr hΔ) hα, Nat.cast_eq_one]

/-! ### Zero Minimum Degree Comparison -/

private lemma prop2_sq_diff {Δ : ℝ} (hΔ : 0 ≤ Δ) (α : ℝ) :
    (α + Real.sqrt (silvaRad 1 Δ α)) ^ 2 - (Real.sqrt (silvaRad 0 Δ α)) ^ 2 =
      2 * α * (Real.sqrt (silvaRad 1 Δ α) - α * (Δ - 1)) := by
  have hx : (Real.sqrt (silvaRad 0 Δ α)) ^ 2 = silvaRad 0 Δ α :=
    Real.sq_sqrt (silvaRad_nonneg hΔ 0 α)
  have hy : (Real.sqrt (silvaRad 1 Δ α)) ^ 2 = silvaRad 1 Δ α :=
    Real.sq_sqrt (silvaRad_nonneg hΔ 1 α)
  calc
    (α + Real.sqrt (silvaRad 1 Δ α)) ^ 2 - (Real.sqrt (silvaRad 0 Δ α)) ^ 2
        = α ^ 2 + 2 * α * Real.sqrt (silvaRad 1 Δ α) +
            (Real.sqrt (silvaRad 1 Δ α)) ^ 2 - (Real.sqrt (silvaRad 0 Δ α)) ^ 2 := by ring
    _ = α ^ 2 + 2 * α * Real.sqrt (silvaRad 1 Δ α) + silvaRad 1 Δ α - silvaRad 0 Δ α := by
          rw [hx, hy]
    _ = 2 * α * (Real.sqrt (silvaRad 1 Δ α) - α * (Δ - 1)) := by
          unfold silvaRad
          ring

private lemma prop2_sub_iff (Δ α : ℝ) :
    silvaBoundUnhalved 0 Δ α ≤ nikiforovBoundUnhalved Δ α ↔
      Real.sqrt (silvaRad 0 Δ α) ≤ α + Real.sqrt (silvaRad 1 Δ α) := by
  rw [silvaBoundUnhalved_def, nikiforovBoundUnhalved_def, alphaDiscriminant_eq]
  change α * (Δ + 0) + Real.sqrt (silvaRad 0 Δ α) ≤ α * (Δ + 1) + Real.sqrt (silvaRad 1 Δ α) ↔ _
  constructor <;> intro h <;> linarith

private lemma prop2_eq_iff (Δ α : ℝ) :
    silvaBoundUnhalved 0 Δ α = nikiforovBoundUnhalved Δ α ↔
      Real.sqrt (silvaRad 0 Δ α) = α + Real.sqrt (silvaRad 1 Δ α) := by
  rw [silvaBoundUnhalved_def, nikiforovBoundUnhalved_def, alphaDiscriminant_eq]
  change α * (Δ + 0) + Real.sqrt (silvaRad 0 Δ α) = α * (Δ + 1) + Real.sqrt (silvaRad 1 Δ α) ↔ _
  constructor <;> intro h <;> linarith

/-- When $\delta = 0$, $\Delta \ge 0$, and $\alpha \ge 0$, the comparison reverses:
`silvaBoundUnhalved 0 Δ α ≤ nikiforovBoundUnhalved Δ α`. -/
theorem silvaBoundUnhalved_zero_le_nikiforovBoundUnhalved
    (Δ α : ℝ) (hΔ : 0 ≤ Δ) (hα : 0 ≤ α) :
    silvaBoundUnhalved 0 Δ α ≤ nikiforovBoundUnhalved Δ α := by
  rw [prop2_sub_iff]
  have hrad : (α * (Δ - 1)) ^ 2 ≤ silvaRad 1 Δ α := by
    unfold silvaRad
    have hrem : 0 ≤ 4 * Δ * (1 - α) ^ 2 := by positivity
    linarith
  have hsqrt : α * (Δ - 1) ≤ Real.sqrt (silvaRad 1 Δ α) := le_sqrt_of_sq_le hrad
  have hdiff : 0 ≤ (α + Real.sqrt (silvaRad 1 Δ α)) ^ 2 -
      (Real.sqrt (silvaRad 0 Δ α)) ^ 2 := by
    rw [prop2_sq_diff hΔ α]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hsqrt)
  have hsq : (Real.sqrt (silvaRad 0 Δ α)) ^ 2 ≤ (α + Real.sqrt (silvaRad 1 Δ α)) ^ 2 :=
    sub_nonneg.mp hdiff
  have hrhs : 0 ≤ α + Real.sqrt (silvaRad 1 Δ α) := by positivity
  exact abs_le_of_sq_le_sq' hsq hrhs |>.2

/-- Equality characterization between `silvaBoundUnhalved 0 Δ α` and `nikiforovBoundUnhalved Δ α`
for $\Delta \ge 0$ and $\alpha \ge 0$. -/
theorem silvaBoundUnhalved_zero_eq_nikiforovBoundUnhalved_iff
    (Δ α : ℝ) (hΔ : 0 ≤ Δ) (hα : 0 ≤ α) :
    silvaBoundUnhalved 0 Δ α = nikiforovBoundUnhalved Δ α ↔ α = 0 ∨ α = 1 ∧ 1 ≤ Δ := by
  rw [prop2_eq_iff]
  have hlhs : 0 ≤ Real.sqrt (silvaRad 0 Δ α) := Real.sqrt_nonneg _
  have hrhs : 0 ≤ α + Real.sqrt (silvaRad 1 Δ α) := by positivity
  rw [← sq_eq_sq₀ hlhs hrhs, eq_comm, ← sub_eq_zero, prop2_sq_diff hΔ α]
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero]
  constructor
  · rintro (rfl | hsqrt)
    · exact Or.inl rfl
    · have hu : 0 ≤ α * (Δ - 1) := hsqrt ▸ Real.sqrt_nonneg _
      have hsq : silvaRad 1 Δ α = (α * (Δ - 1)) ^ 2 :=
        (Real.sqrt_eq_iff_eq_sq (silvaRad_nonneg hΔ 1 α) hu).mp hsqrt
      have hrem : 4 * Δ * (1 - α) ^ 2 = 0 := by
        have hsub : silvaRad 1 Δ α - (α * (Δ - 1)) ^ 2 = 4 * Δ * (1 - α) ^ 2 := by
          unfold silvaRad
          ring
        linarith
      simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sq_eq_zero_iff, sub_eq_zero] at hrem
      rcases hrem with rfl | hα1
      · have hle : α ≤ 0 := by linarith
        exact Or.inl (le_antisymm hle hα)
      · have hα_eq : α = 1 := hα1.symm
        rw [hα_eq, one_mul, sub_nonneg] at hu
        exact Or.inr ⟨hα_eq, hu⟩
  · rintro (rfl | ⟨rfl, hΔ1⟩)
    · exact Or.inl rfl
    · right
      rw [one_mul, Real.sqrt_eq_iff_eq_sq (silvaRad_nonneg hΔ 1 1) (sub_nonneg.mpr hΔ1)]
      unfold silvaRad
      ring

/-- General $\delta = 0$ formulation of `silvaBoundUnhalved_zero_le_nikiforovBoundUnhalved`
with explicit hypothesis `hδ : δ = 0`. -/
theorem silvaBoundUnhalved_le_nikiforovBoundUnhalved_of_eq_zero
    (δ Δ α : ℝ) (hδ : δ = 0) (hΔ : δ ≤ Δ) (hα : 0 ≤ α) :
    silvaBoundUnhalved δ Δ α ≤ nikiforovBoundUnhalved Δ α := by
  subst hδ
  exact silvaBoundUnhalved_zero_le_nikiforovBoundUnhalved Δ α hΔ hα

/-- General $\delta = 0$ formulation of `silvaBoundUnhalved_zero_eq_nikiforovBoundUnhalved_iff`
with explicit hypothesis `hδ : δ = 0`. -/
theorem silvaBoundUnhalved_eq_nikiforovBoundUnhalved_iff_of_eq_zero
    (δ Δ α : ℝ) (hδ : δ = 0) (hΔ : δ ≤ Δ) (hα : 0 ≤ α) :
    silvaBoundUnhalved δ Δ α = nikiforovBoundUnhalved Δ α ↔ α = 0 ∨ α = 1 ∧ 1 ≤ Δ := by
  subst hδ
  exact silvaBoundUnhalved_zero_eq_nikiforovBoundUnhalved_iff Δ α hΔ hα

/-- When $\delta = 0$, $\Delta \ge 0$, and $\alpha \ge 0$, the halved comparison reverses:
`silvaBound 0 Δ α ≤ nikiforovBound Δ α`. -/
theorem silvaBound_zero_le_nikiforovBound
    (Δ α : ℝ) (hΔ : 0 ≤ Δ) (hα : 0 ≤ α) :
    silvaBound 0 Δ α ≤ nikiforovBound Δ α := by
  rw [silvaBound_def, nikiforovBound_def]
  exact div_le_div_of_nonneg_right
    (silvaBoundUnhalved_zero_le_nikiforovBoundUnhalved Δ α hΔ hα) (by norm_num)

/-- Equality characterization between `silvaBound 0 Δ α` and `nikiforovBound Δ α` for
$\Delta \ge 0$ and $\alpha \ge 0$. -/
theorem silvaBound_zero_eq_nikiforovBound_iff
    (Δ α : ℝ) (hΔ : 0 ≤ Δ) (hα : 0 ≤ α) :
    silvaBound 0 Δ α = nikiforovBound Δ α ↔ α = 0 ∨ α = 1 ∧ 1 ≤ Δ := by
  rw [silvaBound_def, nikiforovBound_def, div_left_inj₀ (by norm_num)]
  exact silvaBoundUnhalved_zero_eq_nikiforovBoundUnhalved_iff Δ α hΔ hα

/-- Natural-number degree specialization of `silvaBound_zero_le_nikiforovBound` for
$\Delta \in \mathbb{N}$ and $\alpha \ge 0$. -/
theorem silvaBound_zero_le_nikiforovBound_nat
    (Δ : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    silvaBound 0 Δ α ≤ nikiforovBound Δ α :=
  silvaBound_zero_le_nikiforovBound Δ α (Nat.cast_nonneg Δ) hα

/-- Natural-number degree specialization of `silvaBound_zero_eq_nikiforovBound_iff` for
$\Delta \in \mathbb{N}$ and $\alpha \ge 0$. -/
theorem silvaBound_zero_eq_nikiforovBound_nat_iff
    (Δ : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    silvaBound 0 Δ α = nikiforovBound Δ α ↔ α = 0 ∨ α = 1 ∧ 1 ≤ Δ := by
  rw [silvaBound_zero_eq_nikiforovBound_iff Δ α (Nat.cast_nonneg Δ) hα, Nat.one_le_cast]

/-! ### Complete Trichotomy Theorem -/

/-- Strict improvement condition $g(\Delta, \alpha) < f(\delta, \Delta, \alpha)$ for nonnegative
integer degrees $\delta \le \Delta$ and $\alpha \ge 0$. -/
theorem silvaBound_gt_nikiforovBound_iff
    (δ Δ : ℕ) (hΔ : δ ≤ Δ) {α : ℝ} (hα : 0 ≤ α) :
    nikiforovBound Δ α < silvaBound δ Δ α ↔ 2 ≤ δ ∧ α ≠ 0 ∧ α ≠ 1 := by
  rcases Nat.eq_zero_or_pos δ with rfl | hδ
  · have hle : silvaBound 0 Δ α ≤ nikiforovBound Δ α := by
      simpa using silvaBound_zero_le_nikiforovBound_nat Δ hα
    have hnot : ¬ (nikiforovBound Δ α < silvaBound 0 Δ α) := not_lt.mpr hle
    simpa using hnot
  · have hle : nikiforovBound Δ α ≤ silvaBound δ Δ α :=
      nikiforovBound_le_silvaBound_nat δ Δ hδ hΔ hα
    have heq : silvaBound δ Δ α = nikiforovBound Δ α ↔ δ = 1 ∨ α = 0 ∨ α = 1 :=
      silvaBound_eq_nikiforovBound_nat_iff_of_one_le δ Δ hδ hΔ hα
    rw [lt_iff_le_and_ne, ne_comm, ne_eq, heq]
    have h2 : δ ≠ 1 ↔ 2 ≤ δ := by omega
    tauto

/-- Equality condition $f(\delta, \Delta, \alpha) = g(\Delta, \alpha)$ for nonnegative integer
degrees $\delta \le \Delta$ and $\alpha \ge 0$. -/
theorem silvaBound_eq_nikiforovBound_iff
    (δ Δ : ℕ) (hΔ : δ ≤ Δ) {α : ℝ} (hα : 0 ≤ α) :
    silvaBound δ Δ α = nikiforovBound Δ α ↔ α = 0 ∨ (α = 1 ∧ Δ ≠ 0) ∨ δ = 1 := by
  rcases Nat.eq_zero_or_pos δ with rfl | hδ
  · have heq : silvaBound 0 Δ α = nikiforovBound Δ α ↔ α = 0 ∨ α = 1 ∧ 1 ≤ Δ := by
      simpa using silvaBound_zero_eq_nikiforovBound_nat_iff Δ hα
    have hΔpos : 1 ≤ Δ ↔ Δ ≠ 0 := by omega
    simpa [hΔpos] using heq
  · have heq : silvaBound δ Δ α = nikiforovBound Δ α ↔ δ = 1 ∨ α = 0 ∨ α = 1 :=
      silvaBound_eq_nikiforovBound_nat_iff_of_one_le δ Δ hδ hΔ hα
    have hΔpos : Δ ≠ 0 := by omega
    tauto

/-- Strict reversal condition $f(\delta, \Delta, \alpha) < g(\Delta, \alpha)$ for nonnegative
integer degrees $\delta \le \Delta$ and $\alpha \ge 0$. -/
theorem silvaBound_lt_nikiforovBound_iff
    (δ Δ : ℕ) (hΔ : δ ≤ Δ) {α : ℝ} (hα : 0 ≤ α) :
    silvaBound δ Δ α < nikiforovBound Δ α ↔
      (δ = 0 ∧ α ≠ 0 ∧ α ≠ 1) ∨ (Δ = 0 ∧ α ≠ 0) := by
  rcases Nat.eq_zero_or_pos δ with rfl | hδ
  · have hle : silvaBound 0 Δ α ≤ nikiforovBound Δ α := by
      simpa using silvaBound_zero_le_nikiforovBound_nat Δ hα
    have heq : silvaBound 0 Δ α = nikiforovBound Δ α ↔ α = 0 ∨ α = 1 ∧ 1 ≤ Δ := by
      simpa using silvaBound_zero_eq_nikiforovBound_nat_iff Δ hα
    have hlt : silvaBound 0 Δ α < nikiforovBound Δ α ↔ ¬ (α = 0 ∨ α = 1 ∧ 1 ≤ Δ) := by
      simp only [lt_iff_le_and_ne, ne_eq, heq]
      tauto
    have hΔ0 : ¬ (1 ≤ Δ) ↔ Δ = 0 := by omega
    simpa [hΔ0] using by
      rw [hlt]
      tauto
  · have hle : nikiforovBound Δ α ≤ silvaBound δ Δ α :=
      nikiforovBound_le_silvaBound_nat δ Δ hδ hΔ hα
    have hnot : ¬ (silvaBound δ Δ α < nikiforovBound Δ α) := not_lt.mpr hle
    have hδ0 : δ ≠ 0 := by omega
    have hΔ0 : Δ ≠ 0 := by omega
    tauto

/-- Complete trichotomy comparing `silvaBound δ Δ α` and `nikiforovBound Δ α` for nonnegative
integer degrees $0 \le \delta \le \Delta$ and $\alpha \ge 0$. -/
theorem boundComparison_trichotomy
    (δ Δ : ℕ) (hΔ : δ ≤ Δ) {α : ℝ} (hα : 0 ≤ α) :
    (nikiforovBound Δ α < silvaBound δ Δ α ↔ 2 ≤ δ ∧ α ≠ 0 ∧ α ≠ 1) ∧
    (silvaBound δ Δ α = nikiforovBound Δ α ↔
      α = 0 ∨ (α = 1 ∧ Δ ≠ 0) ∨ δ = 1) ∧
    (silvaBound δ Δ α < nikiforovBound Δ α ↔
      (δ = 0 ∧ α ≠ 0 ∧ α ≠ 1) ∨ (Δ = 0 ∧ α ≠ 0)) :=
  ⟨silvaBound_gt_nikiforovBound_iff δ Δ hΔ hα,
   silvaBound_eq_nikiforovBound_iff δ Δ hΔ hα,
   silvaBound_lt_nikiforovBound_iff δ Δ hΔ hα⟩

/-! ### Concrete Algebraic Benchmark Witnesses -/

/-- Benchmark witness in the strict improvement regime ($\delta = 2$, $\Delta = 3$,
$\alpha = 1 / 2$), where $g(3, 1 / 2) = 2 < (5 + \sqrt{13}) / 4 = f(2, 3, 1 / 2)$. -/
theorem benchmark_strict_improvement_witness :
    nikiforovBound 3 (1 / 2) < silvaBound 2 3 (1 / 2) := by
  have h : (2 : ℕ) ≤ 2 ∧ (1 / 2 : ℝ) ≠ 0 ∧ (1 / 2 : ℝ) ≠ 1 := by norm_num
  simpa using (silvaBound_gt_nikiforovBound_iff 2 3 (by omega) (by norm_num)).mpr h

/-- Benchmark witness in the isolated-vertex strict reversal regime ($\delta = 0$, $\Delta = 1$,
$\alpha = 1 / 2$), where $f(0, 1, 1 / 2) = (1 + \sqrt{5}) / 4 < 1 = g(1, 1 / 2)$. -/
theorem benchmark_isolated_vertex_strict_reversal_witness :
    silvaBound 0 1 (1 / 2) < nikiforovBound 1 (1 / 2) := by
  have h : ((0 : ℕ) = 0 ∧ (1 / 2 : ℝ) ≠ 0 ∧ (1 / 2 : ℝ) ≠ 1) ∨
      ((1 : ℕ) = 0 ∧ (1 / 2 : ℝ) ≠ 0) :=
    Or.inl (by norm_num)
  simpa using (silvaBound_lt_nikiforovBound_iff 0 1 (by omega) (by norm_num)).mpr h

/-- Benchmark witness in the edgeless $\alpha = 1$ strict reversal regime ($\delta = 0$,
$\Delta = 0$, $\alpha = 1$), where $f(0, 0, 1) = 0 < 1 = g(0, 1)$. -/
theorem benchmark_edgeless_alpha_one_reversal_witness :
    silvaBound 0 0 1 < nikiforovBound 0 1 := by
  simp

/-- Benchmark witness in the isolated-vertex $\alpha = 1$ equality regime ($\delta = 0$,
$\Delta = 2$, $\alpha = 1$), where $f(0, 2, 1) = 2 = g(2, 1)$. -/
theorem benchmark_isolated_vertex_alpha_one_equality_witness :
    silvaBound 0 2 1 = nikiforovBound 2 1 := by
  simp

end Papers.arxiv_2601_18365
