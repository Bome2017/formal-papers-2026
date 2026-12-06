module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincenzo M. Scarrica, "A Partition-Based
   Generating Function for Row-Convex Polyominoes", arXiv:2605.03203 (v1),
   https://arxiv.org/abs/2605.03203v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2605_03203.RowStacking
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Klarner's Constant, Exact Binet Decomposition, and Asymptotic Growth of Row-Convex Polyominoes

This module formalizes the asymptotic analysis of the row-convex polyomino enumeration sequence
`rowConvexCount N` ($S(N)$) and its comparison with unrestricted integer partitions
`Nat.Partition N` from Vincenzo M. Scarrica, *A Partition-Based Generating Function for
Row-Convex Polyominoes* (`arXiv:2605.03203v1`, `main.tex`),
formalized under standard Lean axioms.

In Section 6.4, Theorem 6.2, the paper writes the denominator equation
of $G(x) = \frac{x(1-x)^3}{1 - 5x + 7x^2 - 4x^3}$ as $4x^3 - 7x^2 + 5x - 1 = 0$, treats $x = 1$
as a root cancelled by $(1 - x)^3$, and infers $S(N) \sim A \cdot 2^N \cos(N\theta + \phi)$ with
$\theta = \arctan(\sqrt{7}/3)$ (echoed in Remark 6.1 as dominant base-$2$ growth). Because
$1 - 5(1) + 7(1)^2 - 4(1)^3 = -1 \ne 0$, $x = 1$ is not a root of the denominator; we first
disprove both the $x = 1$ root claim and the $2^N \cos(N\theta + \phi)$ asymptotic equivalence
for every choice of $(A, \theta, \phi)$, then construct Klarner's reciprocal dominant pole
$\beta = \mathrm{klarnerBeta} \approx 3.20557$ (the unique real root of
$z^3 - 5z^2 + 7z - 4 = 0$), its subdominant complex conjugate roots $\alpha, \bar{\alpha}$ of
modulus $2 / \sqrt{\beta} \approx 1.117 < \beta$, the exact three-term complex Binet formula for
all $N \ge 2$, and the sharp asymptotic equivalence $S(N) \sim c_{\mathrm{Klarner}} \cdot \beta^N$.
Finally, we prove the exponential dominance of `rowConvexCount N` over
`Fintype.card (Nat.Partition N)` (`P(N) = o(S(N))`).

## Main declarations

- `Papers.arxiv_2605_03203.denomCubic`, `Papers.arxiv_2605_03203.denomCubic_one`,
  `Papers.arxiv_2605_03203.denomCubic_one_ne_zero`,
  `Papers.arxiv_2605_03203.tendsto_rowConvexCount_div_two_pow_atTop`,
  `Papers.arxiv_2605_03203.not_isEquivalent_two_pow_cos_general`,
  `Papers.arxiv_2605_03203.not_isEquivalent_two_pow_cos`: evaluation of
  $1 - 5x + 7x^2 - 4x^3$ at $x = 1$, divergence $S(N) / 2^N \to +\infty$, and refutation of
  $S(N) \sim A \cdot 2^N \cos(N\theta + \phi)$.
- `Papers.arxiv_2605_03203.charCubic`, `Papers.arxiv_2605_03203.existsUnique_klarnerBeta`,
  `Papers.arxiv_2605_03203.klarnerBeta`, `Papers.arxiv_2605_03203.klarnerBeta_spec`,
  `Papers.arxiv_2605_03203.klarnerBeta_bounds`,
  `Papers.arxiv_2605_03203.denomCubic_eq_zero_iff`: Klarner's constant
  $\beta \in (3.2055, 3.2056)$ as the unique real root of $z^3 - 5z^2 + 7z - 4 = 0$, and
  $1/\beta$ as the unique real root of $1 - 5x + 7x^2 - 4x^3$.
- `Papers.arxiv_2605_03203.klarnerAlpha`,
  `Papers.arxiv_2605_03203.charCubic_complex_klarnerAlpha`,
  `Papers.arxiv_2605_03203.norm_klarnerAlpha`,
  `Papers.arxiv_2605_03203.norm_klarnerAlpha_lt_klarnerBeta`: subdominant complex conjugate
  roots $\alpha, \bar{\alpha}$ of $z^3 - 5z^2 + 7z - 4$ with
  $|\alpha| = 2 / \sqrt{\beta} < 6 / 5 < \beta$.
- `Papers.arxiv_2605_03203.klarnerAmplitude`,
  `Papers.arxiv_2605_03203.klarnerAmplitude_bounds`,
  `Papers.arxiv_2605_03203.exists_binet_rowConvexCount`,
  `Papers.arxiv_2605_03203.exists_rowConvexCount_sub_klarner_le`,
  `Papers.arxiv_2605_03203.isEquivalent_rowConvexCount`: Klarner's amplitude
  $c = (\beta - 1)^2 / (\beta^2 (3\beta - 7)) \in (0.1808, 0.1810)$, exact complex Binet formula
  for $N \ge 2$, $(5/2)^N$ error bound, and sharp asymptotic equivalence
  $S(N) \sim c \cdot \beta^N$.
- `Papers.arxiv_2605_03203.card_partition_le_two_pow`,
  `Papers.arxiv_2605_03203.card_partition_lt_rowConvexCount`,
  `Papers.arxiv_2605_03203.isLittleO_partition_rowConvexCount`: upper bound
  $P(N) \le 2^{N-1}$ for $N \ge 1$, strict inequality $P(N) < S(N)$ for $N \ge 3$, and asymptotic
  negligibility $P(N) = o(S(N))$.

## Source correspondence

- `main.tex`:
  - Section 6.4, Theorem 6.2 (lines 662–696): `denomCubic`,
    `denomCubic_one`, `denomCubic_one_ne_zero`, `not_isEquivalent_two_pow_cos_general`,
    `not_isEquivalent_two_pow_cos`, and repaired statements `klarnerBeta`, `klarnerAlpha`,
    `klarnerAmplitude`, `exists_binet_rowConvexCount`, `isEquivalent_rowConvexCount`.
  - Section 6.4, Remark 6.1 (lines 698–705): `card_partition_le_two_pow`,
    `card_partition_lt_rowConvexCount`, `isLittleO_partition_rowConvexCount`.

## Formalization Notes

- In Section 6.4, Theorem 6.2 (lines 662–696) and Remark 6.1 (lines
  698–700) of `arXiv:2605.03203v1`, the proof factors the denominator $1 - 5x + 7x^2 - 4x^3$ as
  if $x = 1$ were a root ($(1 - x)(4x^2 - 3x + 1) = -4x^3 + 7x^2 - 4x + 1$, differing in the
  linear coefficient $-4x$ vs $-5x$), leading to complex poles $(3 \pm i\sqrt{7})/8$ of modulus
  $1/2$ and the stated oscillatory asymptotic $S(N) \sim A \cdot 2^N \cos(N\theta + \phi)$ with
  base $2$. In fact $1 - 5(1) + 7(1)^2 - 4(1)^3 = -1 \ne 0$ (`denomCubic_one_ne_zero`),
  $S(N) / 2^N \to +\infty$ (`tendsto_rowConvexCount_div_two_pow_atTop`), and no triple
  $(A, \theta, \phi)$ satisfies $S(N) \sim A \cdot 2^N \cos(N\theta + \phi)$
  (`not_isEquivalent_two_pow_cos_general`). The unique dominant singularity is the real simple
  pole $1/\beta \approx 0.311957$ where $\beta \approx 3.20557$ is Klarner's constant, giving
  $S(N) \sim c \cdot \beta^N$ (`isEquivalent_rowConvexCount`).
-/

public section

namespace Papers.arxiv_2605_03203

open Filter Topology Asymptotics

/-! ### Denominator Cubic Evaluation at One and Refutation of Base-Two Oscillatory Growth -/

section BaseTwoDisproof

/-- Real denominator polynomial $1 - 5x + 7x^2 - 4x^3$ of the row-convex polyomino generating
function $G(x) = x(1 - x)^3 / (1 - 5x + 7x^2 - 4x^3)$. -/
@[nolint defsWithUnderscore]
def denomCubic (x : ℝ) : ℝ := 1 - 5 * x + 7 * x ^ 2 - 4 * x ^ 3

lemma denomCubic_def : denomCubic = fun x : ℝ ↦ 1 - 5 * x + 7 * x ^ 2 - 4 * x ^ 3 := by rfl

@[simp, grind =] lemma denomCubic_apply (x : ℝ) :
    denomCubic x = 1 - 5 * x + 7 * x ^ 2 - 4 * x ^ 3 := by rfl

/-- Evaluating `denomCubic` at $x = 1$ gives $-1$. -/
theorem denomCubic_one : denomCubic 1 = -1 := by rw [denomCubic_apply]; norm_num

/-- $x = 1$ is not a root of $1 - 5x + 7x^2 - 4x^3$. -/
theorem denomCubic_one_ne_zero : denomCubic 1 ≠ 0 := by rw [denomCubic_one]; norm_num

/-- Negated denominator polynomial $4x^3 - 7x^2 + 5x - 1$ evaluates to $1 \ne 0$ at $x = 1$. -/
theorem neg_denomCubic_one_eq_one : 4 * (1 : ℝ) ^ 3 - 7 * (1 : ℝ) ^ 2 + 5 * (1 : ℝ) - 1 = 1 := by
  norm_num

private lemma div_two_pow_lower_bound {N : ℕ} (hN : 2 ≤ N) :
    (2 / 9 : ℝ) * (3 / 2 : ℝ) ^ N ≤ (rowConvexCount N : ℝ) / (2 : ℝ) ^ N := by
  have hcount : (2 * 3 ^ (N - 2) : ℝ) ≤ (rowConvexCount N : ℝ) := by
    exact_mod_cast two_mul_three_pow_le_rowConvexCount hN
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Nat.add_sub_cancel_left] at hcount
  rw [le_div_iff₀ (by positivity)]
  calc
    (2 / 9 : ℝ) * (3 / 2 : ℝ) ^ (2 + k) * (2 : ℝ) ^ (2 + k) =
        (2 / 9 : ℝ) * ((3 / 2 : ℝ) * 2) ^ (2 + k) := by rw [mul_assoc, ← mul_pow]
    _ = 2 * (3 : ℝ) ^ k := by ring
    _ ≤ (rowConvexCount (2 + k) : ℝ) := hcount

/-- The ratio $S_{\mathrm{row}}(N) / 2^N$ diverges to $+\infty$ as $N \to \infty$. -/
theorem tendsto_rowConvexCount_div_two_pow_atTop :
    Tendsto (fun N : ℕ ↦ (rowConvexCount N : ℝ) / (2 : ℝ) ^ N) atTop atTop := by
  have hgeom : Tendsto (fun N : ℕ ↦ (2 / 9 : ℝ) * (3 / 2 : ℝ) ^ N) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  refine tendsto_atTop_mono' atTop ?_ hgeom
  filter_upwards [eventually_ge_atTop 2] with N hN using div_two_pow_lower_bound hN

private lemma not_isEquivalent_two_pow_cos_of_pos {A : ℝ} (hA : 0 < A) (θ φ : ℝ) :
    ¬ IsEquivalent atTop (fun N : ℕ ↦ (rowConvexCount N : ℝ))
        (fun N : ℕ ↦ A * (2 : ℝ) ^ N * Real.cos ((N : ℝ) * θ + φ)) := by
  intro heq
  obtain ⟨C, _hCpos, hC⟩ := isBigO_iff'.mp heq.isTheta.isBigO
  have hdiv_bdd : ∀ᶠ N : ℕ in atTop, (rowConvexCount N : ℝ) / (2 : ℝ) ^ N ≤ C * A := by
    filter_upwards [hC] with N hN
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    rw [div_le_iff₀ h2pos]
    have h1 : (rowConvexCount N : ℝ) ≤ ‖(rowConvexCount N : ℝ)‖ := by
      rw [Real.norm_eq_abs]; exact le_abs_self _
    have hcos : |Real.cos ((N : ℝ) * θ + φ)| ≤ 1 := Real.abs_cos_le_one _
    have hnorm : ‖A * (2 : ℝ) ^ N * Real.cos ((N : ℝ) * θ + φ)‖ ≤ A * (2 : ℝ) ^ N := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hA, abs_of_pos h2pos]
      exact (mul_le_mul_of_nonneg_left hcos (mul_pos hA h2pos).le).trans_eq (mul_one _)
    calc
      (rowConvexCount N : ℝ) ≤ C * ‖A * (2 : ℝ) ^ N * Real.cos ((N : ℝ) * θ + φ)‖ := h1.trans hN
      _ ≤ C * (A * (2 : ℝ) ^ N) := by gcongr
      _ = C * A * (2 : ℝ) ^ N := by ring
  have hgt : ∀ᶠ N : ℕ in atTop, C * A + 1 ≤ (rowConvexCount N : ℝ) / (2 : ℝ) ^ N :=
    tendsto_rowConvexCount_div_two_pow_atTop (Ici_mem_atTop (C * A + 1))
  obtain ⟨N, hle, hge⟩ := (hdiv_bdd.and hgt).exists
  linarith

/-- No choice of real amplitude $A$, frequency $\theta$, and phase $\phi$ satisfies the asymptotic
equivalence $S_{\mathrm{row}}(N) \sim A \cdot 2^N \cos(N\theta + \phi)$ as $N \to \infty$. -/
theorem not_isEquivalent_two_pow_cos_general (A θ φ : ℝ) :
    ¬ IsEquivalent atTop (fun N : ℕ ↦ (rowConvexCount N : ℝ))
        (fun N : ℕ ↦ A * (2 : ℝ) ^ N * Real.cos ((N : ℝ) * θ + φ)) := by
  rcases lt_trichotomy A 0 with hneg | rfl | hpos
  · intro heq
    refine not_isEquivalent_two_pow_cos_of_pos (neg_pos.mpr hneg) θ (φ + Real.pi) ?_
    refine heq.congr_right (Eventually.of_forall fun N ↦ ?_)
    dsimp only
    rw [show (N : ℝ) * θ + (φ + Real.pi) = ((N : ℝ) * θ + φ) + Real.pi by ring, Real.cos_add_pi]
    ring
  · intro heq
    have hzero : (fun N : ℕ ↦ (rowConvexCount N : ℝ)) =ᶠ[atTop] 0 := by
      simpa [zero_mul] using isEquivalent_zero_iff_eventually_zero.mp
        (heq.congr_right (Eventually.of_forall fun N ↦ by simp))
    obtain ⟨N, hN2, hN0⟩ := ((eventually_ge_atTop 2).and hzero).exists
    have hpos : 0 < rowConvexCount N :=
      lt_of_lt_of_le (by positivity) (two_mul_three_pow_le_rowConvexCount hN2)
    exact (Nat.cast_pos.mpr hpos).ne' hN0
  · exact not_isEquivalent_two_pow_cos_of_pos hpos θ φ

/-- Refutation of $S_{\mathrm{row}}(N) \sim A \cdot 2^N \cos(N\theta + \phi)$ with
$\theta = \arctan(\sqrt{7} / 3)$ for every $A > 0$ and $\phi \in \mathbb{R}$. -/
theorem not_isEquivalent_two_pow_cos {A : ℝ} (hA : 0 < A) (φ : ℝ) :
    ¬ IsEquivalent atTop (fun N : ℕ ↦ (rowConvexCount N : ℝ))
        (fun N : ℕ ↦ A * (2 : ℝ) ^ N *
          Real.cos ((N : ℝ) * Real.arctan (Real.sqrt 7 / 3) + φ)) :=
  not_isEquivalent_two_pow_cos_of_pos hA (Real.arctan (Real.sqrt 7 / 3)) φ

end BaseTwoDisproof

/-! ### Klarner's Constant and the Characteristic Cubic Polynomial -/

section KlarnerRoots

/-- Reciprocal characteristic polynomial $z^3 - 5z^2 + 7z - 4$ governing the homogeneous
recurrence $S(N + 3) - 5 S(N + 2) + 7 S(N + 1) - 4 S(N) = 0$ for $N \ge 2$. -/
@[nolint defsWithUnderscore]
def charCubic (z : ℝ) : ℝ := z ^ 3 - 5 * z ^ 2 + 7 * z - 4

lemma charCubic_def : charCubic = fun z : ℝ ↦ z ^ 3 - 5 * z ^ 2 + 7 * z - 4 := by rfl

@[simp, grind =] lemma charCubic_apply (z : ℝ) :
    charCubic z = z ^ 3 - 5 * z ^ 2 + 7 * z - 4 := by rfl

/-- Key algebraic factorization shifting around $z = 3$:
$z^3 - 5z^2 + 7z - 4 = (z - 3)(z - 1)^2 - 1$. -/
theorem charCubic_eq_sub_three_mul_sq (z : ℝ) :
    charCubic z = (z - 3) * (z - 1) ^ 2 - 1 := by rw [charCubic_apply]; ring

/-- Reciprocal relation between `denomCubic` and `charCubic`: for $x \ne 0$,
$\mathrm{denomCubic}(x) = x^3 \cdot \mathrm{charCubic}(1 / x)$. -/
theorem denomCubic_eq_cube_mul_charCubic {x : ℝ} (hx : x ≠ 0) :
    denomCubic x = x ^ 3 * charCubic (1 / x) := by
  rw [denomCubic_apply, charCubic_apply]
  field_simp [hx]

/-- For every $z \le 3$, $\mathrm{charCubic}(z) \le -1 < 0$. -/
theorem charCubic_le_neg_one_of_le_three {z : ℝ} (hz : z ≤ 3) : charCubic z ≤ -1 := by
  rw [charCubic_eq_sub_three_mul_sq]
  linarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : z - 3 ≤ 0) (sq_nonneg (z - 1))]

/-- `charCubic` is strictly increasing on $[3, \infty)$. -/
theorem strictMonoOn_charCubic_Ici_three : StrictMonoOn charCubic (Set.Ici 3) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  simp only [Set.mem_Ici] at hz₁ hz₂
  rw [charCubic_eq_sub_three_mul_sq, charCubic_eq_sub_three_mul_sq]
  have hsq : (z₁ - 1) ^ 2 < (z₂ - 1) ^ 2 := by nlinarith
  nlinarith

private lemma charCubic_lo_neg : charCubic (32055 / 10000 : ℝ) < 0 := by
  rw [charCubic_apply]; norm_num

private lemma charCubic_hi_pos : 0 < charCubic (32056 / 10000 : ℝ) := by
  rw [charCubic_apply]; norm_num

private lemma continuous_charCubic : Continuous charCubic := by rw [charCubic_def]; fun_prop

/-- The characteristic cubic $z^3 - 5z^2 + 7z - 4$ has a unique real root. -/
theorem existsUnique_klarnerBeta : ∃! β : ℝ, charCubic β = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (charCubic (32055 / 10000)) (charCubic (32056 / 10000)) :=
    ⟨charCubic_lo_neg.le, charCubic_hi_pos.le⟩
  obtain ⟨β, hβIcc, hβ0⟩ :=
    intermediate_value_Icc (by norm_num : (32055 / 10000 : ℝ) ≤ 32056 / 10000)
      continuous_charCubic.continuousOn hmem
  refine ⟨β, hβ0, fun y hy ↦ ?_⟩
  have hβ3 : (3 : ℝ) ≤ β := by linarith [hβIcc.1]
  have hy3 : (3 : ℝ) ≤ y := by
    by_contra hlt
    linarith [charCubic_le_neg_one_of_le_three (le_of_not_ge hlt)]
  exact strictMonoOn_charCubic_Ici_three.injOn hy3 hβ3 (hy.trans hβ0.symm)

/-- Klarner's constant $\beta \approx 3.20556943$, defined as the unique real root of
$z^3 - 5z^2 + 7z - 4 = 0$. -/
@[nolint defsWithUnderscore]
noncomputable def klarnerBeta : ℝ := existsUnique_klarnerBeta.choose

/-- Defining cubic equation $\beta^3 - 5\beta^2 + 7\beta - 4 = 0$ for Klarner's constant. -/
theorem klarnerBeta_spec : charCubic klarnerBeta = 0 :=
  existsUnique_klarnerBeta.choose_spec.1

/-- Uniqueness of Klarner's constant among real roots of `charCubic`. -/
theorem klarnerBeta_unique {z : ℝ} (hz : charCubic z = 0) : z = klarnerBeta :=
  existsUnique_klarnerBeta.choose_spec.2 z hz

/-- Explicit cubic relation $\beta^3 = 5\beta^2 - 7\beta + 4$. -/
theorem klarnerBeta_cube :
    klarnerBeta ^ 3 = 5 * klarnerBeta ^ 2 - 7 * klarnerBeta + 4 := by
  have h := klarnerBeta_spec; rw [charCubic_apply] at h; linarith

/-- Certified rational enclosure $3.2055 < \beta < 3.2056$ for Klarner's constant. -/
theorem klarnerBeta_bounds :
    (32055 : ℝ) / 10000 < klarnerBeta ∧ klarnerBeta < (32056 : ℝ) / 10000 := by
  have hβ3 : (3 : ℝ) ≤ klarnerBeta := by
    by_contra hlt
    linarith [charCubic_le_neg_one_of_le_three (le_of_not_ge hlt), klarnerBeta_spec]
  constructor
  · by_contra hle; push Not at hle
    have hmono := strictMonoOn_charCubic_Ici_three.monotoneOn hβ3 (by norm_num) hle
    linarith [klarnerBeta_spec, charCubic_lo_neg]
  · by_contra hge; push Not at hge
    have hmono := strictMonoOn_charCubic_Ici_three.monotoneOn (by norm_num) hβ3 hge
    linarith [klarnerBeta_spec, charCubic_hi_pos]

/-- Klarner's constant satisfies $3 < \beta$. -/
theorem three_lt_klarnerBeta : (3 : ℝ) < klarnerBeta := by linarith [klarnerBeta_bounds.1]

/-- Klarner's constant is strictly positive. -/
theorem klarnerBeta_pos : 0 < klarnerBeta := by linarith [three_lt_klarnerBeta]

/-- A real number $x$ is a root of $1 - 5x + 7x^2 - 4x^3 = 0$ if and only if
$x = 1 / \beta$, where $\beta = \mathrm{klarnerBeta}$. -/
theorem denomCubic_eq_zero_iff {x : ℝ} : denomCubic x = 0 ↔ x = 1 / klarnerBeta := by
  constructor
  · intro hx0
    have hxne : x ≠ 0 := by rintro rfl; rw [denomCubic_apply] at hx0; norm_num at hx0
    rw [denomCubic_eq_cube_mul_charCubic hxne, mul_eq_zero, pow_eq_zero_iff (by omega)] at hx0
    rcases hx0 with rfl | hchar
    · exact absurd rfl hxne
    · rw [← klarnerBeta_unique hchar, one_div_one_div]
  · rintro rfl
    have hxne : (1 / klarnerBeta : ℝ) ≠ 0 := one_div_ne_zero klarnerBeta_pos.ne'
    rw [denomCubic_eq_cube_mul_charCubic hxne, one_div_one_div, klarnerBeta_spec, mul_zero]

/-! ### Subdominant Complex Conjugate Roots -/

private lemma klarner_disc_pos : 0 < 3 * klarnerBeta ^ 2 - 10 * klarnerBeta + 3 := by
  obtain ⟨hlo, hhi⟩ := klarnerBeta_bounds; nlinarith

/-- Subdominant upper-half-plane complex root
$\alpha = \frac{5 - \beta}{2} + \frac{i}{2}\sqrt{3\beta^2 - 10\beta + 3}$ of the characteristic
polynomial $z^3 - 5z^2 + 7z - 4$. -/
@[nolint defsWithUnderscore]
noncomputable def klarnerAlpha : ℂ :=
  ⟨(5 - klarnerBeta) / 2, Real.sqrt (3 * klarnerBeta ^ 2 - 10 * klarnerBeta + 3) / 2⟩

lemma klarnerAlpha_def :
    klarnerAlpha =
      ⟨(5 - klarnerBeta) / 2, Real.sqrt (3 * klarnerBeta ^ 2 - 10 * klarnerBeta + 3) / 2⟩ := by
  rfl

@[simp, grind =] lemma klarnerAlpha_re : klarnerAlpha.re = (5 - klarnerBeta) / 2 := by rfl

@[simp, grind =] lemma klarnerAlpha_im :
    klarnerAlpha.im = Real.sqrt (3 * klarnerBeta ^ 2 - 10 * klarnerBeta + 3) / 2 := by rfl

/-- The imaginary part of `klarnerAlpha` is strictly positive. -/
theorem klarnerAlpha_im_pos : 0 < klarnerAlpha.im :=
  div_pos (Real.sqrt_pos.mpr klarner_disc_pos) zero_lt_two

/-- `klarnerAlpha` satisfies the depressed quadratic factor
$\alpha^2 - (5 - \beta)\alpha + (\beta^2 - 5\beta + 7) = 0$. -/
theorem klarnerAlpha_quadratic :
    klarnerAlpha ^ 2 - ((5 - klarnerBeta : ℝ) : ℂ) * klarnerAlpha +
      ((klarnerBeta ^ 2 - 5 * klarnerBeta + 7 : ℝ) : ℂ) = 0 := by
  have hmul := Real.mul_self_sqrt klarner_disc_pos.le
  apply Complex.ext
  · simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, klarnerAlpha_re, klarnerAlpha_im, Complex.zero_re]
    rw [show 3 * (klarnerBeta * klarnerBeta) = 3 * klarnerBeta ^ 2 by ring]
    linarith [hmul]
  · simp only [sq, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, klarnerAlpha_re, klarnerAlpha_im, Complex.zero_im]
    ring

/-- `klarnerAlpha` is a root of $z^3 - 5z^2 + 7z - 4 = 0$ in $\mathbb{C}$. -/
theorem charCubic_complex_klarnerAlpha :
    klarnerAlpha ^ 3 - 5 * klarnerAlpha ^ 2 + 7 * klarnerAlpha - 4 = 0 := by
  have hfact :
      klarnerAlpha ^ 3 - 5 * klarnerAlpha ^ 2 + 7 * klarnerAlpha - 4 =
        (klarnerAlpha - (klarnerBeta : ℂ)) *
          (klarnerAlpha ^ 2 - ((5 - klarnerBeta : ℝ) : ℂ) * klarnerAlpha +
            ((klarnerBeta ^ 2 - 5 * klarnerBeta + 7 : ℝ) : ℂ)) +
          ((charCubic klarnerBeta : ℝ) : ℂ) := by rw [charCubic_apply]; push_cast; ring
  rw [hfact, klarnerAlpha_quadratic, mul_zero, zero_add, klarnerBeta_spec, Complex.ofReal_zero]

/-- The complex conjugate `star klarnerAlpha` is also a root of $z^3 - 5z^2 + 7z - 4 = 0$. -/
theorem charCubic_complex_conj_klarnerAlpha :
    (star klarnerAlpha) ^ 3 - 5 * (star klarnerAlpha) ^ 2 + 7 * star klarnerAlpha - 4 = 0 := by
  simpa using congr_arg star charCubic_complex_klarnerAlpha

/-- Squared modulus identity $|\alpha|^2 = \beta^2 - 5\beta + 7 = 4 / \beta$. -/
theorem normSq_klarnerAlpha : Complex.normSq klarnerAlpha = 4 / klarnerBeta := by
  have hmul := Real.mul_self_sqrt klarner_disc_pos.le
  rw [Complex.normSq_apply, klarnerAlpha_re, klarnerAlpha_im]
  have hquad :
      (5 - klarnerBeta) / 2 * ((5 - klarnerBeta) / 2) +
        Real.sqrt (3 * klarnerBeta ^ 2 - 10 * klarnerBeta + 3) / 2 *
          (Real.sqrt (3 * klarnerBeta ^ 2 - 10 * klarnerBeta + 3) / 2) =
      klarnerBeta ^ 2 - 5 * klarnerBeta + 7 := by linarith [hmul]
  rw [hquad, eq_div_iff klarnerBeta_pos.ne']
  linarith [klarnerBeta_cube]

/-- Exact modulus $|\alpha| = 2 / \sqrt{\beta}$ of the subdominant complex conjugate roots. -/
theorem norm_klarnerAlpha : ‖klarnerAlpha‖ = 2 / Real.sqrt klarnerBeta := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Complex.norm_def, normSq_klarnerAlpha, Real.sqrt_div (by norm_num), hsqrt4]

/-- Strict upper bound $|\alpha| < 6 / 5$, showing $|\alpha|$ is far smaller than $\beta > 3.2$. -/
theorem norm_klarnerAlpha_lt_six_fifths : ‖klarnerAlpha‖ < 6 / 5 := by
  have hnsq : Complex.normSq klarnerAlpha < (6 / 5) ^ 2 := by
    rw [normSq_klarnerAlpha, div_lt_iff₀ klarnerBeta_pos]; linarith [klarnerBeta_bounds.1]
  rw [Complex.normSq_eq_norm_sq] at hnsq
  nlinarith [norm_nonneg klarnerAlpha]

/-- Strict dominance $|\alpha| < \beta$ between the subdominant and dominant roots. -/
theorem norm_klarnerAlpha_lt_klarnerBeta : ‖klarnerAlpha‖ < klarnerBeta := by
  linarith [norm_klarnerAlpha_lt_six_fifths, three_lt_klarnerBeta]

end KlarnerRoots

/-! ### Exact Binet Formula and Sharp Asymptotic Equivalence -/

section KlarnerAsymptotics

/-- Klarner's asymptotic amplitude
$c = \frac{(\beta - 1)^2}{\beta^2 (3\beta - 7)} \approx 0.1809155$, equal to the residue weight of
$G(x) = \frac{x(1 - x)^3}{1 - 5x + 7x^2 - 4x^3}$ at its dominant pole $x = 1 / \beta$. -/
@[nolint defsWithUnderscore]
noncomputable def klarnerAmplitude : ℝ :=
  (klarnerBeta - 1) ^ 2 / (klarnerBeta ^ 2 * (3 * klarnerBeta - 7))

lemma klarnerAmplitude_def :
    klarnerAmplitude = (klarnerBeta - 1) ^ 2 / (klarnerBeta ^ 2 * (3 * klarnerBeta - 7)) := by rfl

/-- Klarner's amplitude is strictly positive. -/
theorem klarnerAmplitude_pos : 0 < klarnerAmplitude := by
  rw [klarnerAmplitude_def]
  exact div_pos (sq_pos_of_pos (by linarith [three_lt_klarnerBeta]))
    (mul_pos (sq_pos_of_pos klarnerBeta_pos) (by linarith [three_lt_klarnerBeta]))

/-- Certified rational enclosure $0.1808 < \mathrm{klarnerAmplitude} < 0.1810$. -/
theorem klarnerAmplitude_bounds :
    (1808 : ℝ) / 10000 < klarnerAmplitude ∧ klarnerAmplitude < (1810 : ℝ) / 10000 := by
  obtain ⟨hlo, hhi⟩ := klarnerBeta_bounds
  have hden : 0 < klarnerBeta ^ 2 * (3 * klarnerBeta - 7) :=
    mul_pos (sq_pos_of_pos klarnerBeta_pos) (by linarith)
  rw [klarnerAmplitude_def, lt_div_iff₀ hden, div_lt_iff₀ hden]
  have hnum_lo : (32055 / 10000 - 1 : ℝ) ^ 2 < (klarnerBeta - 1) ^ 2 := by nlinarith
  have hnum_hi : (klarnerBeta - 1) ^ 2 < (32056 / 10000 - 1 : ℝ) ^ 2 := by nlinarith
  have hsq_lo : (32055 / 10000 : ℝ) ^ 2 < klarnerBeta ^ 2 := by nlinarith
  have hsq_hi : klarnerBeta ^ 2 < (32056 / 10000 : ℝ) ^ 2 := by nlinarith
  have hden_hi : klarnerBeta ^ 2 * (3 * klarnerBeta - 7) <
      (32056 / 10000 : ℝ) ^ 2 * (3 * (32056 / 10000) - 7) := by nlinarith
  have hden_lo : (32055 / 10000 : ℝ) ^ 2 * (3 * (32055 / 10000) - 7) <
      klarnerBeta ^ 2 * (3 * klarnerBeta - 7) := by nlinarith
  constructor <;> linarith

private def shiftedCount (k : ℕ) : ℝ := (rowConvexCount (k + 2) : ℝ)

private lemma shiftedCount_recurrence (k : ℕ) :
    shiftedCount (k + 3) - 5 * shiftedCount (k + 2) + 7 * shiftedCount (k + 1) -
      4 * shiftedCount k = 0 := by
  simp only [shiftedCount]
  have hrec := rowConvexCount_recurrence (k + 1) (by omega)
  rw [show k + 1 + 4 = k + 3 + 2 by omega, show k + 1 + 3 = k + 2 + 2 by omega,
    show k + 1 + 1 = k + 2 by omega] at hrec
  have hreal : ((rowConvexCount (k + 3 + 2) + 7 * rowConvexCount (k + 1 + 2) : ℕ) : ℝ) =
      ((5 * rowConvexCount (k + 2 + 2) + 4 * rowConvexCount (k + 2) : ℕ) : ℝ) :=
    congr_arg Nat.cast hrec
  push_cast at hreal; linarith

private noncomputable def klarnerEigenSeq (k : ℕ) : ℝ :=
  shiftedCount (k + 2) + (klarnerBeta - 5) * shiftedCount (k + 1) +
    (klarnerBeta ^ 2 - 5 * klarnerBeta + 7) * shiftedCount k

private lemma klarnerEigenSeq_zero : klarnerEigenSeq 0 = (klarnerBeta - 1) ^ 3 := by
  change (rowConvexCount 4 : ℝ) + (klarnerBeta - 5) * (rowConvexCount 3 : ℝ) +
      (klarnerBeta ^ 2 - 5 * klarnerBeta + 7) * (rowConvexCount 2 : ℝ) = (klarnerBeta - 1) ^ 3
  rw [rowConvexCount_four, rowConvexCount_three, rowConvexCount_two]
  push_cast; linarith [klarnerBeta_cube]

private lemma klarnerEigenSeq_succ (k : ℕ) :
    klarnerEigenSeq (k + 1) = klarnerBeta * klarnerEigenSeq k := by
  simp only [klarnerEigenSeq]
  have hstep : shiftedCount (k + 3) =
      5 * shiftedCount (k + 2) - 7 * shiftedCount (k + 1) + 4 * shiftedCount k := by
    linarith [shiftedCount_recurrence k]
  rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega, hstep]
  linear_combination -shiftedCount k * klarnerBeta_cube

private lemma klarnerEigenSeq_eq (k : ℕ) :
    klarnerEigenSeq k = (klarnerBeta - 1) ^ 3 * klarnerBeta ^ k := by
  induction k with
  | zero => simp [klarnerEigenSeq_zero]
  | succ k ih => rw [klarnerEigenSeq_succ, ih, pow_succ]; ring

private noncomputable def errSeq (k : ℕ) : ℝ :=
  shiftedCount k - klarnerAmplitude * klarnerBeta ^ (k + 2)

private lemma klarnerEigen_of_pow (k : ℕ) :
    klarnerAmplitude * klarnerBeta ^ (k + 4) +
        (klarnerBeta - 5) * (klarnerAmplitude * klarnerBeta ^ (k + 3)) +
        (klarnerBeta ^ 2 - 5 * klarnerBeta + 7) * (klarnerAmplitude * klarnerBeta ^ (k + 2)) =
      (klarnerBeta - 1) ^ 3 * klarnerBeta ^ k := by
  have h37ne : 3 * klarnerBeta - 7 ≠ 0 := by linarith [three_lt_klarnerBeta]
  calc
    klarnerAmplitude * klarnerBeta ^ (k + 4) +
        (klarnerBeta - 5) * (klarnerAmplitude * klarnerBeta ^ (k + 3)) +
        (klarnerBeta ^ 2 - 5 * klarnerBeta + 7) * (klarnerAmplitude * klarnerBeta ^ (k + 2)) =
        klarnerAmplitude * (klarnerBeta ^ 2 * (3 * klarnerBeta - 7)) *
          ((klarnerBeta - 1) * klarnerBeta ^ k) := by ring
    _ = (klarnerBeta - 1) ^ 2 * ((klarnerBeta - 1) * klarnerBeta ^ k) := by
          rw [klarnerAmplitude_def,
            div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 klarnerBeta_pos.ne') h37ne)]
    _ = (klarnerBeta - 1) ^ 3 * klarnerBeta ^ k := by ring

private lemma errSeq_recurrence (k : ℕ) :
    errSeq (k + 2) =
      (5 - klarnerBeta) * errSeq (k + 1) - (klarnerBeta ^ 2 - 5 * klarnerBeta + 7) * errSeq k := by
  have hu := klarnerEigenSeq_eq k
  have hp := klarnerEigen_of_pow k
  simp only [klarnerEigenSeq] at hu
  simp only [errSeq, show k + 2 + 2 = k + 4 by omega, show k + 1 + 2 = k + 3 by omega]
  linarith

private lemma errSeq_bound_pair :
    ∃ C > 0, ∀ k : ℕ,
      |errSeq k| ≤ C * (5 / 2 : ℝ) ^ (k + 2) ∧
        |errSeq (k + 1)| ≤ C * (5 / 2 : ℝ) ^ (k + 3) := by
  let C : ℝ := max 1 (max |errSeq 0| |errSeq 1|)
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC0 : |errSeq 0| ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC1 : |errSeq 1| ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hCpos, fun k ↦ ?_⟩
  induction k with
  | zero =>
      exact ⟨hC0.trans (by nlinarith), hC1.trans (by nlinarith)⟩
  | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show k + 1 + 1 = k + 2 by omega, show k + 1 + 3 = k + 4 by omega, errSeq_recurrence]
      obtain ⟨hlo, hhi⟩ := klarnerBeta_bounds
      have hc1_pos : 0 ≤ 5 - klarnerBeta := by linarith
      have hc1_hi : 5 - klarnerBeta ≤ 9 / 5 := by linarith
      have hc2_pos : 0 ≤ klarnerBeta ^ 2 - 5 * klarnerBeta + 7 := by nlinarith
      have hc2_hi : klarnerBeta ^ 2 - 5 * klarnerBeta + 7 ≤ 5 / 4 := by nlinarith
      calc
        |(5 - klarnerBeta) * errSeq (k + 1) -
            (klarnerBeta ^ 2 - 5 * klarnerBeta + 7) * errSeq k| ≤
            |(5 - klarnerBeta) * errSeq (k + 1)| +
              |(klarnerBeta ^ 2 - 5 * klarnerBeta + 7) * errSeq k| := abs_sub _ _
        _ = (5 - klarnerBeta) * |errSeq (k + 1)| +
              (klarnerBeta ^ 2 - 5 * klarnerBeta + 7) * |errSeq k| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hc1_pos, abs_of_nonneg hc2_pos]
        _ ≤ (9 / 5) * (C * (5 / 2 : ℝ) ^ (k + 3)) +
              (5 / 4) * (C * (5 / 2 : ℝ) ^ (k + 2)) := by gcongr; exacts [ih.2, ih.1]
        _ = C * (5 / 2 : ℝ) ^ (k + 2) * ((9 / 5) * (5 / 2) + 5 / 4) := by ring
        _ ≤ C * (5 / 2 : ℝ) ^ (k + 2) * (5 / 2 : ℝ) ^ 2 := by
            have hpow : 0 ≤ C * (5 / 2 : ℝ) ^ (k + 2) := by positivity
            nlinarith
        _ = C * (5 / 2 : ℝ) ^ (k + 4) := by ring

/-- Quantitative exponential error bound around Klarner's leading term: there exists $C > 0$ such
that $|S_{\mathrm{row}}(N) - c \cdot \beta^N| \le C \cdot (5/2)^N$ for all $N \ge 2$. -/
theorem exists_rowConvexCount_sub_klarner_le :
    ∃ C > 0, ∀ N : ℕ, 2 ≤ N →
      |(rowConvexCount N : ℝ) - klarnerAmplitude * klarnerBeta ^ N| ≤ C * (5 / 2 : ℝ) ^ N := by
  obtain ⟨C, hCpos, hC⟩ := errSeq_bound_pair
  refine ⟨C, hCpos, fun N hN ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [add_comm 2 k]; exact (hC k).1

private lemma alpha_pow_recurrence (k : ℕ) :
    klarnerAlpha ^ (k + 2) =
      ((5 - klarnerBeta : ℝ) : ℂ) * klarnerAlpha ^ (k + 1) -
        ((klarnerBeta ^ 2 - 5 * klarnerBeta + 7 : ℝ) : ℂ) * klarnerAlpha ^ k := by
  calc
    klarnerAlpha ^ (k + 2) =
        klarnerAlpha ^ k *
          (klarnerAlpha ^ 2 -
            (klarnerAlpha ^ 2 - ((5 - klarnerBeta : ℝ) : ℂ) * klarnerAlpha +
              ((klarnerBeta ^ 2 - 5 * klarnerBeta + 7 : ℝ) : ℂ))) := by
        rw [klarnerAlpha_quadratic, sub_zero]; ring
    _ = ((5 - klarnerBeta : ℝ) : ℂ) * klarnerAlpha ^ (k + 1) -
          ((klarnerBeta ^ 2 - 5 * klarnerBeta + 7 : ℝ) : ℂ) * klarnerAlpha ^ k := by ring

private lemma conj_alpha_pow_recurrence (k : ℕ) :
    (star klarnerAlpha) ^ (k + 2) =
      ((5 - klarnerBeta : ℝ) : ℂ) * (star klarnerAlpha) ^ (k + 1) -
        ((klarnerBeta ^ 2 - 5 * klarnerBeta + 7 : ℝ) : ℂ) * (star klarnerAlpha) ^ k := by
  simpa using congr_arg star (alpha_pow_recurrence k)

/-- Exact complex Binet formula for row-convex polyomino counts: there exists a complex coefficient
$c_\alpha \in \mathbb{C}$ such that for every $N \ge 2$,
$S_{\mathrm{row}}(N) = c \cdot \beta^N + c_\alpha \alpha^N + \overline{c_\alpha} \bar{\alpha}^N$. -/
theorem exists_binet_rowConvexCount :
    ∃ cAlpha : ℂ, ∀ N : ℕ, 2 ≤ N →
      (rowConvexCount N : ℂ) =
        (klarnerAmplitude : ℂ) * (klarnerBeta : ℂ) ^ N +
          cAlpha * klarnerAlpha ^ N + star cAlpha * (star klarnerAlpha) ^ N := by
  have hα_ne : klarnerAlpha ≠ 0 := fun h0 ↦ by
    have him := congr_arg Complex.im h0; rw [Complex.zero_im] at him
    exact klarnerAlpha_im_pos.ne' him
  have hdiff_ne : klarnerAlpha - star klarnerAlpha ≠ 0 := by
    have hdiff_eq : klarnerAlpha - star klarnerAlpha = 2 * (klarnerAlpha.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [two_mul]
    rw [hdiff_eq]
    exact mul_ne_zero
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr klarnerAlpha_im_pos.ne'))
      Complex.I_ne_zero
  let d0 : ℂ :=
    ((errSeq 1 : ℂ) - (errSeq 0 : ℂ) * star klarnerAlpha) / (klarnerAlpha - star klarnerAlpha)
  let cAlpha : ℂ := d0 / klarnerAlpha ^ 2
  have hconj_d0 :
      star d0 =
        ((errSeq 0 : ℂ) * klarnerAlpha - (errSeq 1 : ℂ)) / (klarnerAlpha - star klarnerAlpha) := by
    dsimp only [d0]
    rw [star_div₀, star_sub, star_sub, star_mul', star_star, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.star_def,
      show star klarnerAlpha - klarnerAlpha = -(klarnerAlpha - star klarnerAlpha) by ring,
      div_neg, ← neg_div]
    congr 1; ring
  have hd_pair : ∀ k : ℕ,
      (errSeq k : ℂ) = d0 * klarnerAlpha ^ k + star d0 * (star klarnerAlpha) ^ k ∧
        (errSeq (k + 1) : ℂ) =
          d0 * klarnerAlpha ^ (k + 1) + star d0 * (star klarnerAlpha) ^ (k + 1) := fun k ↦ by
    induction k with
    | zero =>
        simp only [pow_zero, mul_one, zero_add, pow_one]; rw [hconj_d0]; dsimp only [d0]
        constructor <;> · field_simp [hdiff_ne]; ring
    | succ k ih =>
        refine ⟨ih.2, ?_⟩
        rw [show k + 1 + 1 = k + 2 by omega, errSeq_recurrence, Complex.ofReal_sub,
          Complex.ofReal_mul, Complex.ofReal_mul, ih.2, ih.1, alpha_pow_recurrence,
          conj_alpha_pow_recurrence]
        ring
  refine ⟨cAlpha, fun N hN ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [add_comm 2 k]
  have hk := (hd_pair k).1
  simp only [errSeq, shiftedCount, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast] at hk
  have hc1 : cAlpha * klarnerAlpha ^ (k + 2) = d0 * klarnerAlpha ^ k := by
    dsimp only [cAlpha]
    rw [pow_add, mul_comm (klarnerAlpha ^ k) (klarnerAlpha ^ 2), ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 hα_ne)]
  have hc2 : star cAlpha * (star klarnerAlpha) ^ (k + 2) = star d0 * (star klarnerAlpha) ^ k := by
    simpa using congr_arg star hc1
  rw [hc1, hc2]; linear_combination hk

/-- Sharp asymptotic equivalence $S_{\mathrm{row}}(N) \sim c \cdot \beta^N$ as $N \to \infty$,
where $\beta = \mathrm{klarnerBeta} \approx 3.20557$ and
$c = \mathrm{klarnerAmplitude} \approx 0.18092$. -/
theorem isEquivalent_rowConvexCount :
    IsEquivalent atTop (fun N : ℕ ↦ (rowConvexCount N : ℝ))
      (fun N : ℕ ↦ klarnerAmplitude * klarnerBeta ^ N) := by
  refine IsLittleO.isEquivalent ?_
  rw [isLittleO_iff_tendsto' (Eventually.of_forall fun N hzero ↦
    False.elim ((mul_pos klarnerAmplitude_pos (pow_pos klarnerBeta_pos N)).ne' hzero))]
  obtain ⟨C, _hCpos, hC⟩ := exists_rowConvexCount_sub_klarner_le
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hratio_lt : (5 / 2 : ℝ) / klarnerBeta < 1 := by
    rw [div_lt_one klarnerBeta_pos]; linarith [three_lt_klarnerBeta]
  have hgeom0 : Tendsto (fun N : ℕ ↦ (C / klarnerAmplitude) * ((5 / 2 : ℝ) / klarnerBeta) ^ N)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (by norm_num) klarnerBeta_pos.le)
        hratio_lt).const_mul (C / klarnerAmplitude)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hgeom0
  filter_upwards [eventually_ge_atTop 2] with N hN
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_div]
  have hden_pos : 0 < klarnerAmplitude * klarnerBeta ^ N :=
    mul_pos klarnerAmplitude_pos (pow_pos klarnerBeta_pos N)
  rw [abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  refine (hC N hN).trans_eq ?_
  have hpow : ((5 / 2 : ℝ) / klarnerBeta) ^ N * klarnerBeta ^ N = (5 / 2 : ℝ) ^ N := by
    rw [← mul_pow, div_mul_cancel₀ _ klarnerBeta_pos.ne']
  calc
    C * (5 / 2 : ℝ) ^ N =
        (C / klarnerAmplitude * klarnerAmplitude) *
          (((5 / 2 : ℝ) / klarnerBeta) ^ N * klarnerBeta ^ N) := by
      rw [div_mul_cancel₀ _ klarnerAmplitude_pos.ne', hpow]
    _ = C / klarnerAmplitude * ((5 / 2 : ℝ) / klarnerBeta) ^ N *
          (klarnerAmplitude * klarnerBeta ^ N) := by ring

end KlarnerAsymptotics

/-! ### Sub-Exponential Integer Partitions Versus Exponential Row-Convex Polyominoes -/

section PartitionComparison

/-- For every $N \ge 1$, the number of unrestricted integer partitions of $N$ satisfies
$P(N) \le 2^{N - 1}$ via the surjection from ordered compositions to partitions. -/
theorem card_partition_le_two_pow {N : ℕ} (hN : 1 ≤ N) :
    Fintype.card (Nat.Partition N) ≤ 2 ^ (N - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  exact (Fintype.card_le_of_surjective (Nat.Partition.ofComposition (1 + k))
    Nat.Partition.ofComposition_surj).trans_eq (composition_card (1 + k))

private lemma two_pow_pred_lt_two_mul_three_pow {N : ℕ} (hN : 3 ≤ N) :
    2 ^ (N - 1) < 2 * 3 ^ (N - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [show 3 + k - 1 = k + 2 by omega, show 3 + k - 2 = k + 1 by omega]
  clear hN
  induction k with
  | zero => norm_num
  | succ k ih =>
      have hpos : 0 < 3 ^ (k + 1) := Nat.pos_of_ne_zero (by positivity)
      calc
        2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by ring
        _ < 2 * (2 * 3 ^ (k + 1)) := by omega
        _ < 6 * 3 ^ (k + 1) := by omega
        _ = 2 * 3 ^ (k + 1 + 1) := by ring

/-- For every $N \ge 3$, the number of integer partitions of $N$ is strictly smaller than the
number of row-convex polyominoes of area $N$. -/
theorem card_partition_lt_rowConvexCount {N : ℕ} (hN : 3 ≤ N) :
    Fintype.card (Nat.Partition N) < rowConvexCount N :=
  ((card_partition_le_two_pow (by omega)).trans_lt (two_pow_pred_lt_two_mul_three_pow hN)).trans_le
    (two_mul_three_pow_le_rowConvexCount (by omega))

/-- Unrestricted integer partitions grow negligibly compared to row-convex polyominoes:
$P(N) = o(S_{\mathrm{row}}(N))$ as $N \to \infty$. -/
theorem isLittleO_partition_rowConvexCount :
    (fun N : ℕ ↦ (Fintype.card (Nat.Partition N) : ℝ)) =o[atTop]
      (fun N : ℕ ↦ (rowConvexCount N : ℝ)) := by
  have hno_zero : ∀ᶠ N : ℕ in atTop, (rowConvexCount N : ℝ) = 0 →
      (Fintype.card (Nat.Partition N) : ℝ) = 0 := by
    filter_upwards [eventually_ge_atTop 2] with N hN hzero
    have hpos : 0 < rowConvexCount N :=
      lt_of_lt_of_le (by positivity) (two_mul_three_pow_le_rowConvexCount hN)
    exact False.elim ((Nat.cast_pos.mpr hpos).ne' hzero)
  rw [isLittleO_iff_tendsto' hno_zero]
  have hgeom0 : Tendsto (fun N : ℕ ↦ (9 / 4 : ℝ) * (2 / 3 : ℝ) ^ N) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (9 / 4 : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hgeom0
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hpart : (Fintype.card (Nat.Partition N) : ℝ) ≤ (2 : ℝ) ^ (N - 1) := by
    exact_mod_cast card_partition_le_two_pow (by omega)
  have hrow : (2 * 3 ^ (N - 2) : ℝ) ≤ (rowConvexCount N : ℝ) := by
    exact_mod_cast two_mul_three_pow_le_rowConvexCount hN
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [show 2 + k - 1 = k + 1 by omega] at hpart
  rw [show 2 + k - 2 = k by omega] at hrow
  have hrow_pos : (0 : ℝ) < (rowConvexCount (2 + k) : ℝ) := lt_of_lt_of_le (by positivity) hrow
  rw [div_le_iff₀ hrow_pos]
  calc
    (Fintype.card (Nat.Partition (2 + k)) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := hpart
    _ = (9 / 4 : ℝ) * (2 / 3 : ℝ) ^ (2 + k) * (2 * (3 : ℝ) ^ k) := by
        rw [div_pow]; field_simp; ring
    _ ≤ (9 / 4 : ℝ) * (2 / 3 : ℝ) ^ (2 + k) * (rowConvexCount (2 + k) : ℝ) := by gcongr

end PartitionComparison

end Papers.arxiv_2605_03203
