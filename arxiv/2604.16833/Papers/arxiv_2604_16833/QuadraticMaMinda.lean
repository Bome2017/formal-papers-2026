module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Vasudevarao Allu and Shobhit Kumar,
"Sharp Estimates of Hankel Determinants for certain classes of convex univalent functions",
arXiv:2604.16833 (arXiv:2604.16833v1), https://arxiv.org/abs/2604.16833v1.
Original paper copyright (c) 2026 Vasudevarao Allu and Shobhit Kumar, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2604_16833/README.md.
-/

public import PaperLib.Analysis.Complex.SchlichtSubclasses.Subclasses
public import PaperLib.Analysis.UnivalentFunctions.MaMindaExtremal

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Quadratic Ma–Minda Functions and Convex Subclasses on the Unit Disc

This module formalizes the geometric function theory setup and quadratic Ma–Minda admissibility
criteria from Sections 1 and 2 of Vasudevarao Allu and Shobhit Kumar, *Sharp Estimates of Hankel
Determinants for certain classes of convex univalent functions* (`arXiv:2604.16833v1`).

For real parameter $t \in \mathbb{R}$ and rational specialization $t = m / n$
($m, n \in \mathbb{N}$), we study the quadratic holomorphic map
$$\varphi_t(z) = 1 + z + t z^2$$
on the open unit disc `Metric.ball (0 : ℂ) 1` together with its origin-centered companion
$g_t(z) = \varphi_t(z) - 1 = z + t z^2$ and boundary real-part quadratic
$q_t(x) = 2 t x^2 + x + 1 - t$.

## Main declarations

- `Papers.arxiv_2604_16833.quadMaMinda`, `Papers.arxiv_2604_16833.quadMaMindaRat`,
  `Papers.arxiv_2604_16833.quadShift`, `Papers.arxiv_2604_16833.quadBoundaryPoly`: the
  quadratic Ma–Minda kernel $\varphi_t(z) = 1 + z + t z^2$, its rational specialization
  $1 + z + \frac{m}{n} z^2$, its normalized shift $g_t(z) = z + t z^2$, and its unit-circle
  real-part polynomial $q_t(x) = 2 t x^2 + x + 1 - t$.
- `Papers.arxiv_2604_16833.injOn_quadMaMinda_ball_iff`,
  `Papers.arxiv_2604_16833.injOn_quadMaMinda_ball_iff_of_nonneg`,
  `Papers.arxiv_2604_16833.injOn_quadMaMindaRat_ball_iff`: exact univalence criteria
  $|t| \le 1 / 2$ (and $2 m \le n$ for $n > 0$) on `Metric.ball (0 : ℂ) 1`.
- `Papers.arxiv_2604_16833.re_logDeriv_quadShift_pos_iff`,
  `Papers.arxiv_2604_16833.isStarlikeUnivalent_quadShift_iff_abs_le`,
  `Papers.arxiv_2604_16833.starConvex_one_image_quadMaMinda_of_abs_le`,
  `Papers.arxiv_2604_16833.injOn_and_starConvex_quadMaMinda_iff_of_nonneg`,
  `Papers.arxiv_2604_16833.isStarlikeUnivalent_quadShift_rat_iff`: exact starlikeness criteria
  for $g_t \in \mathcal{S}^*$ and star-convexity of $\varphi_t(B(0, 1))$ with respect to $1$.
- `Papers.arxiv_2604_16833.quadBoundaryPoly_nonneg_on_Icc_iff`,
  `Papers.arxiv_2604_16833.re_quadMaMinda_pos_on_ball_iff`,
  `Papers.arxiv_2604_16833.re_quadMaMindaRat_pos_on_ball_iff`: exact positive-real-part
  characterization $\mathrm{Re}\,\varphi_t(z) > 0$ on $B(0, 1)$ iff $t \le (2 + \sqrt{2}) / 4$
  for $t \ge 0$.
- `Papers.arxiv_2604_16833.isMaMindaFunction_quadMaMinda_iff`,
  `Papers.arxiv_2604_16833.isMaMindaFunction_quadMaMinda_iff_of_nonneg`,
  `Papers.arxiv_2604_16833.isMaMindaFunction_quadMaMindaRat_iff`: complete Ma–Minda
  admissibility characterization $\varphi_t \in \mathrm{IsMaMindaFunction} \iff t \in [0, 1 / 2]$
  (and $2 m \le n$ for $m, n \in \mathbb{N}$ with $n > 0$), with univalence and convex-image
  consequences for `Complex.IsMaMindaConvex (quadMaMinda t)`.

## Source correspondence

In `GEN_CON_H.tex` (`arXiv:2604.16833v1`):

- Section 1 (`GEN_CON_H.tex:172-246`): normalized analytic class `Complex.IsNormalizedAnalytic`,
  schlicht class `Complex.IsSchlicht`, starlike equivalence
  `Complex.isStarlikeUnivalent_iff_re_mul_deriv_div_pos`, Study convexity equivalence
  `Complex.isConvexAnalytic_iff_isSchlicht_convex_image_ball`, Ma–Minda kernel class
  `Complex.IsMaMindaFunction`, Ma–Minda convex class `Complex.IsMaMindaConvex`, `quadMaMinda`,
  and `quadMaMindaRat`.
- Section 2 (`GEN_CON_H.tex:247-339`, univalence of $\varphi$): `quadMaMinda_sub_quadMaMinda`,
  `injOn_quadMaMinda_ball_iff`, `injOn_quadMaMinda_ball_iff_of_nonneg`,
  `injOn_quadMaMindaRat_ball_iff`.
- Section 2 (`GEN_CON_H.tex:340-426`, starlikeness of $\varphi$ with respect to $1$):
  `quadShift`, `starConvex_one_image_quadMaMinda_iff`, `re_logDeriv_quadShift_pos_iff`,
  `isStarlikeUnivalent_quadShift_iff_abs_le`, `isStarlikeUnivalent_quadShift_iff_le_of_nonneg`,
  `starConvex_one_image_quadMaMinda_of_abs_le`, `injOn_and_starConvex_quadMaMinda_iff_of_nonneg`,
  `isStarlikeUnivalent_quadShift_rat_iff`.
- Section 2 (`GEN_CON_H.tex:427-551`, positivity of $\mathrm{Re}\,\varphi$ and Ma–Minda
  admissibility): `quadBoundaryPoly`, `re_quadMaMinda_exp_I`,
  `re_quadMaMinda_eq_quadBoundaryPoly_add`, `quadBoundaryPoly_nonneg_on_Icc_iff`,
  `re_quadMaMinda_pos_on_ball_iff`, `re_quadMaMindaRat_pos_on_ball_iff`,
  `isMaMindaFunction_quadMaMinda_iff`, `isMaMindaFunction_quadMaMinda_iff_of_nonneg`,
  `isMaMindaFunction_quadMaMindaRat_iff`, `isConvexAnalytic_of_isMaMindaConvex_quadMaMinda`,
  `isSchlicht_of_isMaMindaConvex_quadMaMinda`, `convex_image_of_isMaMindaConvex_quadMaMinda`.

## Formalization Notes

None in Sections 1 and 2. Note that geometric starlikeness of $\varphi_t$ with respect to
$\varphi_t(0) = 1$ in univalent function theory means $g_t(z) = \varphi_t(z) - 1 \in \mathcal{S}^*$
(combining univalence on $B(0, 1)$ with star-convexity of the image); both the $\mathcal{S}^*$
equivalence and the standalone star-convexity implication for $|t| \le 1 / 2$ are formalized.
-/

@[expose] public section

namespace Papers.arxiv_2604_16833

open Complex Filter Metric PaperLib.Complex Set Topology

/-! ### 1. Quadratic Ma–Minda kernel and basic calculus API -/

section Definitions

/-- The quadratic Ma–Minda candidate function $\varphi_t(z) = 1 + z + t z^2$ for real parameter
`t : ℝ`. -/
noncomputable def quadMaMinda (t : ℝ) (z : ℂ) : ℂ :=
  1 + z + (t : ℂ) * z ^ 2

/-- Definitional formula for `quadMaMinda`. -/
theorem quadMaMinda_def (t : ℝ) :
    quadMaMinda t = fun z : ℂ ↦ 1 + z + (t : ℂ) * z ^ 2 := by
  rfl

@[simp]
theorem quadMaMinda_apply (t : ℝ) (z : ℂ) :
    quadMaMinda t z = 1 + z + (t : ℂ) * z ^ 2 := by
  rfl

/-- Normalization $\varphi_t(0) = 1$. -/
theorem quadMaMinda_zero (t : ℝ) : quadMaMinda t 0 = 1 := by
  simp [quadMaMinda_apply]

/-- Complex derivative of `quadMaMinda t` at any `z : ℂ`. -/
theorem hasDerivAt_quadMaMinda (t : ℝ) (z : ℂ) :
    HasDerivAt (quadMaMinda t) (1 + 2 * (t : ℂ) * z) z := by
  have hd1 : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 z := (hasDerivAt_id z).const_add 1
  have hd2 : HasDerivAt (fun w : ℂ ↦ (t : ℂ) * w ^ 2) ((t : ℂ) * (2 * z ^ 1)) z :=
    (hasDerivAt_pow 2 z).const_mul (t : ℂ)
  refine (hd1.add hd2).congr_deriv ?_
  ring

@[simp]
theorem deriv_quadMaMinda (t : ℝ) (z : ℂ) :
    deriv (quadMaMinda t) z = 1 + 2 * (t : ℂ) * z :=
  (hasDerivAt_quadMaMinda t z).deriv

/-- Derivative normalization $\varphi_t'(0) = 1$. -/
theorem deriv_quadMaMinda_zero (t : ℝ) :
    deriv (quadMaMinda t) 0 = 1 := by
  simp [deriv_quadMaMinda]

/-- `quadMaMinda t` is entire on `ℂ`. -/
theorem differentiable_quadMaMinda (t : ℝ) :
    Differentiable ℂ (quadMaMinda t) := fun z ↦
  (hasDerivAt_quadMaMinda t z).differentiableAt

/-- `quadMaMinda t` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_quadMaMinda (t : ℝ) :
    DifferentiableOn ℂ (quadMaMinda t) (Metric.ball 0 1) :=
  (differentiable_quadMaMinda t).differentiableOn

/-- Real-axis conjugate symmetry $\varphi_t(\overline{z}) = \overline{\varphi_t(z)}$. -/
theorem quadMaMinda_conj (t : ℝ) (z : ℂ) :
    quadMaMinda t (starRingEnd ℂ z) = starRingEnd ℂ (quadMaMinda t z) := by
  simp [quadMaMinda_apply]

/-- The rational-parameter quadratic Ma–Minda candidate
$\varphi_{m,n}(z) = 1 + z + \frac{m}{n} z^2$ for natural numbers `m n : ℕ`. -/
noncomputable def quadMaMindaRat (m n : ℕ) (z : ℂ) : ℂ :=
  quadMaMinda ((m : ℝ) / (n : ℝ)) z

/-- Definitional formula for `quadMaMindaRat`. -/
theorem quadMaMindaRat_def (m n : ℕ) :
    quadMaMindaRat m n = quadMaMinda ((m : ℝ) / (n : ℝ)) := by
  rfl

@[simp]
theorem quadMaMindaRat_apply (m n : ℕ) (z : ℂ) :
    quadMaMindaRat m n z = quadMaMinda ((m : ℝ) / (n : ℝ)) z := by
  rfl

/-- Origin-shifted quadratic map $g_t(z) = \varphi_t(z) - 1 = z + t z^2$ in $\mathcal{A}$. -/
noncomputable def quadShift (t : ℝ) (z : ℂ) : ℂ :=
  z + (t : ℂ) * z ^ 2

/-- Definitional formula for `quadShift`. -/
theorem quadShift_def (t : ℝ) :
    quadShift t = fun z : ℂ ↦ z + (t : ℂ) * z ^ 2 := by
  rfl

@[simp]
theorem quadShift_apply (t : ℝ) (z : ℂ) :
    quadShift t z = z + (t : ℂ) * z ^ 2 := by
  rfl

/-- Identity $\varphi_t(z) - 1 = g_t(z)$. -/
theorem quadMaMinda_sub_one (t : ℝ) (z : ℂ) :
    quadMaMinda t z - 1 = quadShift t z := by
  simp only [quadMaMinda_apply, quadShift_apply]
  ring

/-- Complex derivative of `quadShift t` at any `z : ℂ`. -/
theorem hasDerivAt_quadShift (t : ℝ) (z : ℂ) :
    HasDerivAt (quadShift t) (1 + 2 * (t : ℂ) * z) z := by
  have hd : HasDerivAt (fun w : ℂ ↦ (t : ℂ) * w ^ 2) ((t : ℂ) * (2 * z ^ 1)) z :=
    (hasDerivAt_pow 2 z).const_mul (t : ℂ)
  refine ((hasDerivAt_id z).add hd).congr_deriv ?_
  ring

@[simp]
theorem deriv_quadShift (t : ℝ) (z : ℂ) :
    deriv (quadShift t) z = 1 + 2 * (t : ℂ) * z :=
  (hasDerivAt_quadShift t z).deriv

/-- For every `t : ℝ`, `quadShift t` belongs to the normalized analytic class
`Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_quadShift (t : ℝ) :
    IsNormalizedAnalytic (quadShift t) := by
  refine isNormalizedAnalytic_iff.mpr ⟨?_, ?_, ?_⟩
  · exact fun z _ ↦ (hasDerivAt_quadShift t z).differentiableAt.differentiableWithinAt
  · simp [quadShift_apply]
  · simp [deriv_quadShift]

/-- Boundary quadratic polynomial $q_a(x) = 2 a x^2 + x + 1 - a$ governing the real part of
`quadMaMinda a` on the unit circle via $x = \cos\theta \in [-1, 1]$. -/
def quadBoundaryPoly (a x : ℝ) : ℝ :=
  2 * a * x ^ 2 + x + 1 - a

/-- Definitional formula for `quadBoundaryPoly`. -/
theorem quadBoundaryPoly_def (a x : ℝ) :
    quadBoundaryPoly a x = 2 * a * x ^ 2 + x + 1 - a := by
  rfl

@[simp]
theorem quadBoundaryPoly_apply (a x : ℝ) :
    quadBoundaryPoly a x = 2 * a * x ^ 2 + x + 1 - a := by
  rfl

end Definitions

/-! ### 2. Univalence of $\varphi_a(z) = 1 + z + a z^2$ on the open unit disc -/

section Univalence

/-- Difference factorization $\varphi_a(z_1) - \varphi_a(z_2) = (z_1 - z_2)(1 + a(z_1 + z_2))$. -/
theorem quadMaMinda_sub_quadMaMinda (a : ℝ) (z₁ z₂ : ℂ) :
    quadMaMinda a z₁ - quadMaMinda a z₂ = (z₁ - z₂) * (1 + (a : ℂ) * (z₁ + z₂)) := by
  simp only [quadMaMinda_apply]
  ring

/-- Exact univalence criterion for $\varphi_a(z) = 1 + z + a z^2$: `quadMaMinda a` is injective on
`Metric.ball (0 : ℂ) 1` if and only if `|a| ≤ 1 / 2`. -/
theorem injOn_quadMaMinda_ball_iff {a : ℝ} :
    Set.InjOn (quadMaMinda a) (Metric.ball 0 1) ↔ |a| ≤ 1 / 2 := by
  constructor
  · intro hinj
    by_contra hgt
    push Not at hgt
    have ha_ne : a ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hgt
      linarith
    have habs_pos : 0 < |a| := abs_pos.mpr ha_ne
    let c : ℝ := -1 / (2 * a)
    have hc_abs : |c| < 1 := by
      dsimp [c]
      rw [abs_div, abs_neg, abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [div_lt_one (by positivity)]
      linarith
    let ε : ℝ := (1 - |c|) / 2
    have hε_pos : 0 < ε := by
      dsimp [ε]
      linarith
    let z₁ : ℂ := ((c + ε : ℝ) : ℂ)
    let z₂ : ℂ := ((c - ε : ℝ) : ℂ)
    have hz₁_mem : z₁ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      have htri : |c + ε| ≤ |c| + |ε| := abs_add_le c ε
      rw [abs_of_pos hε_pos] at htri
      dsimp [ε] at htri
      linarith
    have hz₂_mem : z₂ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      have htri : |c - ε| ≤ |c| + |ε| := abs_sub c ε
      rw [abs_of_pos hε_pos] at htri
      dsimp [ε] at htri
      linarith
    have hsum : z₁ + z₂ = ((-1 / a : ℝ) : ℂ) := by
      dsimp [z₁, z₂, c]
      push_cast
      field_simp [ha_ne]
      ring
    have hfac : 1 + (a : ℂ) * (z₁ + z₂) = 0 := by
      rw [hsum]
      have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_ne
      push_cast
      field_simp [haC]
      ring
    have heq : quadMaMinda a z₁ = quadMaMinda a z₂ := by
      refine sub_eq_zero.mp ?_
      rw [quadMaMinda_sub_quadMaMinda, hfac, mul_zero]
    have hzeq : z₁ = z₂ := hinj hz₁_mem hz₂_mem heq
    have hre : c + ε = c - ε := by
      simpa [z₁, z₂] using congrArg Complex.re hzeq
    linarith
  · intro hle z₁ hz₁ z₂ hz₂ heq
    by_contra hne
    have hsub : quadMaMinda a z₁ - quadMaMinda a z₂ = 0 := sub_eq_zero.mpr heq
    rw [quadMaMinda_sub_quadMaMinda] at hsub
    have hfac : 1 + (a : ℂ) * (z₁ + z₂) = 0 :=
      (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
    have hprod : (a : ℂ) * (z₁ + z₂) = -1 := by
      linear_combination hfac
    have hnorm1 : ‖(a : ℂ) * (z₁ + z₂)‖ = 1 := by
      simpa using congrArg norm hprod
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hnorm1
    have hz₁_lt : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
    have hz₂_lt : ‖z₂‖ < 1 := mem_ball_zero_iff.mp hz₂
    have hsum_lt : ‖z₁ + z₂‖ < 2 := by
      linarith [norm_add_le z₁ z₂]
    rcases eq_or_lt_of_le (abs_nonneg a) with ha0 | hapos
    · rw [← ha0, zero_mul] at hnorm1
      norm_num at hnorm1
    · have hlt1 : |a| * ‖z₁ + z₂‖ < 1 := by
        have h1 : |a| * ‖z₁ + z₂‖ < |a| * 2 := mul_lt_mul_of_pos_left hsum_lt hapos
        linarith
      linarith

/-- Nonnegative-parameter univalence criterion: for `0 ≤ a`, `quadMaMinda a` is injective on
`Metric.ball (0 : ℂ) 1` if and only if `a ≤ 1 / 2`. -/
theorem injOn_quadMaMinda_ball_iff_of_nonneg {a : ℝ} (ha : 0 ≤ a) :
    Set.InjOn (quadMaMinda a) (Metric.ball 0 1) ↔ a ≤ 1 / 2 := by
  rw [injOn_quadMaMinda_ball_iff, abs_of_nonneg ha]

/-- Rational-parameter univalence criterion: for `m n : ℕ` with `0 < n`,
$\varphi_{m,n}(z) = 1 + z + \frac{m}{n} z^2$ is univalent on `Metric.ball (0 : ℂ) 1` if and only if
`2 * m ≤ n`. -/
theorem injOn_quadMaMindaRat_ball_iff {m n : ℕ} (hn : 0 < n) :
    Set.InjOn (quadMaMindaRat m n) (Metric.ball 0 1) ↔ 2 * m ≤ n := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnonneg : 0 ≤ (m : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg m) hnR.le
  rw [quadMaMindaRat_def, injOn_quadMaMinda_ball_iff_of_nonneg hnonneg, div_le_iff₀ hnR]
  constructor
  · intro hle
    have hreal : (2 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast hreal
  · intro hle
    have hreal : (2 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    linarith

end Univalence

/-! ### 3. Starlikeness of $\varphi_a$ with respect to $\varphi_a(0) = 1$ -/

section Starlikeness

/-- Translation invariance of star-convexity between `quadMaMinda a` at `1` and `quadShift a` at
`0`. -/
theorem starConvex_one_image_quadMaMinda_iff (a : ℝ) :
    StarConvex ℝ (1 : ℂ) (quadMaMinda a '' Metric.ball 0 1) ↔
      StarConvex ℝ (0 : ℂ) (quadShift a '' Metric.ball 0 1) := by
  constructor
  · intro hstar
    rintro _ ⟨z, hz, rfl⟩ s t hs ht hst
    have hmem := hstar ⟨z, hz, rfl⟩ hs ht hst
    rcases hmem with ⟨w, hw, hw_eq⟩
    refine ⟨w, hw, ?_⟩
    have hlin : quadMaMinda a w - 1 = (s • (1 : ℂ) + t • quadMaMinda a z) - 1 :=
      congrArg (fun u : ℂ ↦ u - 1) hw_eq
    rw [quadMaMinda_sub_one] at hlin
    rw [hlin]
    simp only [quadMaMinda_apply, quadShift_apply, Complex.real_smul]
    have hstC : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
    linear_combination hstC
  · intro hstar
    rintro _ ⟨z, hz, rfl⟩ s t hs ht hst
    have hmem := hstar ⟨z, hz, rfl⟩ hs ht hst
    rcases hmem with ⟨w, hw, hw_eq⟩
    refine ⟨w, hw, ?_⟩
    have hlin : quadShift a w + 1 = (s • (0 : ℂ) + t • quadShift a z) + 1 :=
      congrArg (fun u : ℂ ↦ u + 1) hw_eq
    have hqw : quadShift a w + 1 = quadMaMinda a w := by
      simp only [quadMaMinda_apply, quadShift_apply]
      ring
    rw [hqw] at hlin
    rw [hlin]
    simp only [quadMaMinda_apply, quadShift_apply, Complex.real_smul, mul_zero, zero_add]
    have hstC : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
    linear_combination -hstC

/-- Equivalence between `IsStarlikeUnivalent (quadShift a)` and univalence plus star-convexity of
`quadMaMinda a '' Metric.ball 0 1` with respect to `1`. -/
theorem isStarlikeUnivalent_quadShift_iff (a : ℝ) :
    IsStarlikeUnivalent (quadShift a) ↔
      Set.InjOn (quadMaMinda a) (Metric.ball 0 1) ∧
        StarConvex ℝ (1 : ℂ) (quadMaMinda a '' Metric.ball 0 1) := by
  rw [isStarlikeUnivalent_iff, isSchlicht_iff_isNormalizedAnalytic_and_injOn,
    starConvex_one_image_quadMaMinda_iff]
  have hA : IsNormalizedAnalytic (quadShift a) := isNormalizedAnalytic_quadShift a
  have hinj_iff : Set.InjOn (quadShift a) (Metric.ball 0 1) ↔
      Set.InjOn (quadMaMinda a) (Metric.ball 0 1) := by
    constructor
    · intro hinj z₁ hz₁ z₂ hz₂ heq
      apply hinj hz₁ hz₂
      have h1 := congrArg (fun u : ℂ ↦ u - 1) heq
      simpa only [quadMaMinda_sub_one] using h1
    · intro hinj z₁ hz₁ z₂ hz₂ heq
      apply hinj hz₁ hz₂
      have h1 := congrArg (fun u : ℂ ↦ u + 1) heq
      simpa only [quadMaMinda_apply, quadShift_apply, add_comm (1 : ℂ), add_assoc] using h1
  rw [hinj_iff]
  exact ⟨fun ⟨⟨_, hinj⟩, hsc⟩ ↦ ⟨hinj, hsc⟩, fun ⟨hinj, hsc⟩ ↦ ⟨⟨hA, hinj⟩, hsc⟩⟩

/-- Analytic logarithmic-derivative positivity criterion for `quadShift a`:
`1 + a z ≠ 0` and `0 < ((1 + 2 a z) / (1 + a z)).re` hold for all `z ∈ Metric.ball (0 : ℂ) 1`
if and only if `|a| ≤ 1 / 2`. -/
theorem re_logDeriv_quadShift_pos_iff {a : ℝ} :
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + (a : ℂ) * z ≠ 0 ∧ 0 < ((1 + 2 * (a : ℂ) * z) / (1 + (a : ℂ) * z)).re) ↔
      |a| ≤ 1 / 2 := by
  constructor
  · intro hall
    by_contra hgt
    push Not at hgt
    have ha_ne : a ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hgt
      linarith
    have habs_pos : 0 < |a| := abs_pos.mpr ha_ne
    let m : ℝ := min 1 (1 / |a|)
    have hm_gt : 1 / (2 * |a|) < m := by
      refine lt_min ?_ ?_
      · rw [div_lt_one (by positivity)]
        linarith
      · rw [div_lt_div_iff₀ (by positivity) habs_pos]
        linarith
    let r : ℝ := (1 / (2 * |a|) + m) / 2
    have hr_lo : 1 / (2 * |a|) < r := by
      dsimp [r]
      linarith
    have hr_lt_m : r < m := by
      dsimp [r]
      linarith
    have hr_pos : 0 < r := lt_trans (by positivity) hr_lo
    have hr_lt_one : r < 1 := lt_of_lt_of_le hr_lt_m (min_le_left 1 (1 / |a|))
    have hr_lt_inv : r < 1 / |a| := lt_of_lt_of_le hr_lt_m (min_le_right 1 (1 / |a|))
    have har_gt : 1 / 2 < |a| * r := by
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * |a|)).mp hr_lo
      linarith
    have har_lt : |a| * r < 1 := by
      have h1 := (lt_div_iff₀ habs_pos).mp hr_lt_inv
      linarith
    let z : ℂ := if 0 ≤ a then ((-r : ℝ) : ℂ) else ((r : ℝ) : ℂ)
    have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := by
      dsimp [z]
      split_ifs
      · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hr_pos]
        exact hr_lt_one
      · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
        exact hr_lt_one
    have haz_eq : (a : ℂ) * z = ((-(|a| * r) : ℝ) : ℂ) := by
      dsimp [z]
      split_ifs with hnonneg
      · rw [abs_of_nonneg hnonneg]
        push_cast
        ring
      · push Not at hnonneg
        rw [abs_of_neg hnonneg]
        push_cast
        ring
    have hpos := (hall z hz_mem).2
    have hquot : (1 + 2 * (a : ℂ) * z) / (1 + (a : ℂ) * z) =
        (((1 - 2 * (|a| * r)) / (1 - |a| * r) : ℝ) : ℂ) := by
      have hnum : (1 : ℂ) + 2 * ((-(|a| * r) : ℝ) : ℂ) =
          ((1 - 2 * (|a| * r) : ℝ) : ℂ) := by
        push_cast
        ring
      have hden : (1 : ℂ) + ((-(|a| * r) : ℝ) : ℂ) = ((1 - |a| * r : ℝ) : ℂ) := by
        push_cast
        ring
      rw [mul_assoc (2 : ℂ), haz_eq, hnum, hden, ofReal_div]
    rw [hquot, Complex.ofReal_re] at hpos
    have hneg : (1 - 2 * (|a| * r)) / (1 - |a| * r) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by linarith)
    linarith
  · intro hle z hz
    let w : ℂ := (a : ℂ) * z
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hw_lt : ‖w‖ < 1 / 2 := by
      dsimp [w]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rcases eq_or_lt_of_le (abs_nonneg a) with ha0 | hapos
      · rw [← ha0, zero_mul]
        norm_num
      · have h1 : |a| * ‖z‖ < |a| * 1 := mul_lt_mul_of_pos_left hz_lt hapos
        linarith
    have htri : 1 ≤ ‖1 + w‖ + ‖w‖ := by
      have h1 : (1 : ℝ) = ‖(1 + w) - w‖ := by simp
      rw [h1]
      exact norm_sub_le (1 + w) w
    have hden_gt : 1 / 2 < ‖1 + w‖ := by linarith
    have hden_ne : 1 + w ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hden_gt
      linarith
    refine ⟨hden_ne, ?_⟩
    have hsplit : (1 + 2 * (a : ℂ) * z) / (1 + (a : ℂ) * z) = 1 + w / (1 + w) := by
      rw [mul_assoc (2 : ℂ)]
      change (1 + 2 * w) / (1 + w) = 1 + w / (1 + w)
      field_simp [hden_ne]
      ring
    rw [hsplit, add_re, one_re]
    have hq_norm : ‖w / (1 + w)‖ < 1 := by
      rw [norm_div, div_lt_one (by linarith)]
      linarith
    have hre_ge : -‖w / (1 + w)‖ ≤ (w / (1 + w)).re :=
      (abs_le.mp (abs_re_le_norm (w / (1 + w)))).1
    linarith

/-- Full starlike-univalent characterization of $g_a(z) = z + a z^2$:
`IsStarlikeUnivalent (quadShift a)` holds if and only if `|a| ≤ 1 / 2`. -/
theorem isStarlikeUnivalent_quadShift_iff_abs_le {a : ℝ} :
    IsStarlikeUnivalent (quadShift a) ↔ |a| ≤ 1 / 2 := by
  rw [isStarlikeUnivalent_iff_re_mul_deriv_div_pos, ← re_logDeriv_quadShift_pos_iff]
  have hA : IsNormalizedAnalytic (quadShift a) := isNormalizedAnalytic_quadShift a
  constructor
  · rintro ⟨_, hpunc⟩ z hz
    by_cases hz0 : z = 0
    · subst hz0
      simp
    · obtain ⟨hg_ne, hre⟩ := hpunc z hz hz0
      have hfac : quadShift a z = z * (1 + (a : ℂ) * z) := by
        simp only [quadShift_apply]
        ring
      have h1az_ne : 1 + (a : ℂ) * z ≠ 0 := by
        intro h0
        apply hg_ne
        rw [hfac, h0, mul_zero]
      have hquot : z * deriv (quadShift a) z / quadShift a z =
          (1 + 2 * (a : ℂ) * z) / (1 + (a : ℂ) * z) := by
        rw [deriv_quadShift, hfac, mul_div_mul_left _ _ hz0]
      rw [hquot] at hre
      exact ⟨h1az_ne, hre⟩
  · intro hall
    refine ⟨hA, fun z hz hz0 ↦ ?_⟩
    obtain ⟨h1az_ne, hre⟩ := hall z hz
    have hfac : quadShift a z = z * (1 + (a : ℂ) * z) := by
      simp only [quadShift_apply]
      ring
    refine ⟨by rw [hfac]; exact mul_ne_zero hz0 h1az_ne, ?_⟩
    rw [deriv_quadShift, hfac, mul_div_mul_left _ _ hz0]
    exact hre

/-- Nonnegative-parameter starlike-univalent criterion: for `0 ≤ a`,
`IsStarlikeUnivalent (quadShift a)` holds if and only if `a ≤ 1 / 2`. -/
theorem isStarlikeUnivalent_quadShift_iff_le_of_nonneg {a : ℝ} (ha : 0 ≤ a) :
    IsStarlikeUnivalent (quadShift a) ↔ a ≤ 1 / 2 := by
  rw [isStarlikeUnivalent_quadShift_iff_abs_le, abs_of_nonneg ha]

/-- Whenever `|a| ≤ 1 / 2`, the image `quadMaMinda a '' Metric.ball 0 1` is star-convex over `ℝ`
with respect to `1`. -/
theorem starConvex_one_image_quadMaMinda_of_abs_le {a : ℝ} (ha : |a| ≤ 1 / 2) :
    StarConvex ℝ (1 : ℂ) (quadMaMinda a '' Metric.ball 0 1) := by
  have hstar : IsStarlikeUnivalent (quadShift a) :=
    isStarlikeUnivalent_quadShift_iff_abs_le.mpr ha
  exact ((isStarlikeUnivalent_quadShift_iff a).mp hstar).2

/-- For `0 ≤ a`, `quadMaMinda a` is univalent and maps `Metric.ball (0 : ℂ) 1` onto a domain
star-convex with respect to `1` if and only if `a ≤ 1 / 2`. -/
theorem injOn_and_starConvex_quadMaMinda_iff_of_nonneg {a : ℝ} (ha : 0 ≤ a) :
    Set.InjOn (quadMaMinda a) (Metric.ball 0 1) ∧
      StarConvex ℝ (1 : ℂ) (quadMaMinda a '' Metric.ball 0 1) ↔ a ≤ 1 / 2 := by
  rw [← isStarlikeUnivalent_quadShift_iff, isStarlikeUnivalent_quadShift_iff_le_of_nonneg ha]

/-- Rational-parameter starlike-univalent criterion: for `m n : ℕ` with `0 < n`,
`quadShift ((m : ℝ) / (n : ℝ))` belongs to `Complex.IsStarlikeUnivalent` if and only if
`2 * m ≤ n`. -/
theorem isStarlikeUnivalent_quadShift_rat_iff {m n : ℕ} (hn : 0 < n) :
    IsStarlikeUnivalent (quadShift ((m : ℝ) / (n : ℝ))) ↔ 2 * m ≤ n := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnonneg : 0 ≤ (m : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg m) hnR.le
  rw [isStarlikeUnivalent_quadShift_iff_le_of_nonneg hnonneg, div_le_iff₀ hnR]
  constructor
  · intro hle
    have hreal : (2 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast hreal
  · intro hle
    have hreal : (2 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    linarith

end Starlikeness

/-! ### 4. Positive real part of $\varphi_a$ and Ma–Minda admissibility -/

section PositiveRealPartAndMaMinda

/-- Boundary real-part formula on the unit circle:
$\mathrm{Re}\,\varphi_a(e^{i\theta}) = 2 a \cos^2\theta + \cos\theta + 1 - a$. -/
theorem re_quadMaMinda_exp_I (a θ : ℝ) :
    (quadMaMinda a (Complex.exp ((θ : ℂ) * I))).re = quadBoundaryPoly a (Real.cos θ) := by
  have hsq : (Complex.exp ((θ : ℂ) * I)) ^ 2 = Complex.exp (((2 * θ : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [quadMaMinda_apply, hsq]
  simp only [add_re, one_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Real.cos_two_mul, quadBoundaryPoly_apply]
  ring

/-- Exact interior-to-boundary real-part decomposition on `ℂ`:
$\mathrm{Re}\,\varphi_a(z) = q_a(\mathrm{Re}\,z) + a (1 - \|z\|^2)$. -/
theorem re_quadMaMinda_eq_quadBoundaryPoly_add (a : ℝ) (z : ℂ) :
    (quadMaMinda a z).re = quadBoundaryPoly a z.re + a * (1 - ‖z‖ ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, quadMaMinda_apply, quadBoundaryPoly_apply]
  simp only [sq, add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  ring

/-- Boundary polynomial nonnegativity characterization: for `0 < a`,
$q_a(x) = 2 a x^2 + x + 1 - a \ge 0$ for all $x \in [-1, 1]$ if and only if
$a \le (2 + \sqrt{2}) / 4$. -/
theorem quadBoundaryPoly_nonneg_on_Icc_iff {a : ℝ} (ha : 0 < a) :
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ quadBoundaryPoly a x) ↔ a ≤ (2 + Real.sqrt 2) / 4 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro hall
    by_cases ha4 : a ≤ 1 / 4
    · linarith
    · push Not at ha4
      let x₀ : ℝ := -1 / (4 * a)
      have hx₀_mem : x₀ ∈ Set.Icc (-1 : ℝ) 1 := by
        refine ⟨?_, ?_⟩
        · dsimp [x₀]
          rw [le_div_iff₀ (by positivity)]
          linarith
        · have hneg : x₀ < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
          linarith
      have hq0 : 0 ≤ quadBoundaryPoly a x₀ := hall x₀ hx₀_mem
      have hval : 8 * a * quadBoundaryPoly a x₀ = 8 * a - 8 * a ^ 2 - 1 := by
        rw [quadBoundaryPoly_apply]
        dsimp [x₀]
        field_simp [ha.ne']
        ring
      have hquad : 0 ≤ 8 * a - 8 * a ^ 2 - 1 := by
        have hmul : 0 ≤ 8 * a * quadBoundaryPoly a x₀ := mul_nonneg (by positivity) hq0
        linarith
      have hsq_le : (4 * a - 2) ^ 2 ≤ Real.sqrt 2 ^ 2 := by
        rw [hsq2]
        nlinarith
      have habs : |4 * a - 2| ≤ Real.sqrt 2 := by
        nlinarith [abs_nonneg (4 * a - 2), sq_abs (4 * a - 2)]
      have hupper : 4 * a - 2 ≤ Real.sqrt 2 := (abs_le.mp habs).2
      linarith
  · intro hle x hx
    by_cases ha4 : a ≤ 1 / 4
    · have hid : quadBoundaryPoly a x =
          2 * a * (x + 1) ^ 2 + (1 - 4 * a) * (x + 1) + a := by
        rw [quadBoundaryPoly_apply]
        ring
      rw [hid]
      have hx1 : 0 ≤ x + 1 := by linarith [hx.1]
      have h14a : 0 ≤ 1 - 4 * a := by linarith
      nlinarith [sq_nonneg (x + 1)]
    · push Not at ha4
      have hsqrt_gt_one : 1 < Real.sqrt 2 := by
        nlinarith
      have hlow : (2 - Real.sqrt 2) / 4 < a := by linarith
      have hdisc : 0 ≤ 8 * a - 8 * a ^ 2 - 1 := by
        have hfac : 8 * a - 8 * a ^ 2 - 1 =
            (1 / 2) * (Real.sqrt 2 ^ 2 - (4 * a - 2) ^ 2) := by
          rw [hsq2]
          ring
        rw [hfac]
        have habs : |4 * a - 2| ≤ Real.sqrt 2 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith [sq_abs (4 * a - 2)]
      have hid : 8 * a * quadBoundaryPoly a x =
          (4 * a * x + 1) ^ 2 + (8 * a - 8 * a ^ 2 - 1) := by
        rw [quadBoundaryPoly_apply]
        ring
      have hmul : 0 ≤ 8 * a * quadBoundaryPoly a x := by
        rw [hid]
        nlinarith [sq_nonneg (4 * a * x + 1)]
      exact nonneg_of_mul_nonneg_right hmul (by positivity)

/-- Exact positive-real-part characterization on `Metric.ball (0 : ℂ) 1`: for `0 ≤ a`,
`0 < (quadMaMinda a z).re` holds for every `z ∈ Metric.ball (0 : ℂ) 1` if and only if
`a ≤ (2 + Real.sqrt 2) / 4`. -/
theorem re_quadMaMinda_pos_on_ball_iff {a : ℝ} (ha : 0 ≤ a) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (quadMaMinda a z).re) ↔ a ≤ (2 + Real.sqrt 2) / 4 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro hall
    by_contra hgt
    push Not at hgt
    have ha4 : 1 / 4 < a := by linarith
    have ha_pos : 0 < a := by linarith
    let x₀ : ℝ := -1 / (4 * a)
    have hx₀_gt : -1 < x₀ := by
      dsimp [x₀]
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hx₀_lt : x₀ < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    have h1x : 0 ≤ 1 - x₀ ^ 2 := by nlinarith
    let w : ℂ := ⟨x₀, Real.sqrt (1 - x₀ ^ 2)⟩
    have hw_norm_sq : ‖w‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk, ← sq, ← sq, Real.sq_sqrt h1x]
      ring
    have hw_norm : ‖w‖ = 1 := by
      nlinarith [norm_nonneg w]
    let g : ℝ → ℝ := fun r ↦ (quadMaMinda a ((r : ℂ) * w)).re
    have hg_cont : Continuous g := by
      dsimp [g]
      exact Complex.continuous_re.comp
        ((differentiable_quadMaMinda a).continuous.comp
          (Complex.continuous_ofReal.mul continuous_const))
    have hg_lim : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 (g 1)) :=
      (hg_cont.tendsto 1).mono_left nhdsWithin_le_nhds
    have hg_ev : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), 0 ≤ g r := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hrw_mem : (r : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
          hw_norm, mul_one]
        exact hr.2
      exact (hall ((r : ℂ) * w) hrw_mem).le
    have hg1_nonneg : 0 ≤ g 1 := ge_of_tendsto hg_lim hg_ev
    have hg1_eq : g 1 = quadBoundaryPoly a x₀ := by
      change (quadMaMinda a (((1 : ℝ) : ℂ) * w)).re = quadBoundaryPoly a x₀
      rw [ofReal_one, one_mul, re_quadMaMinda_eq_quadBoundaryPoly_add, hw_norm]
      have hw_re : w.re = x₀ := rfl
      rw [hw_re]
      ring
    have hval : 8 * a * quadBoundaryPoly a x₀ = 8 * a - 8 * a ^ 2 - 1 := by
      rw [quadBoundaryPoly_apply]
      dsimp [x₀]
      field_simp [ha_pos.ne']
      ring
    have hgt_sq : Real.sqrt 2 ^ 2 < (4 * a - 2) ^ 2 := by
      nlinarith
    rw [hsq2] at hgt_sq
    have hneg : 8 * a * quadBoundaryPoly a x₀ < 0 := by linarith
    have hnonneg : 0 ≤ 8 * a * quadBoundaryPoly a x₀ := by
      rw [← hg1_eq]
      exact mul_nonneg (by positivity) hg1_nonneg
    linarith
  · intro hle z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [quadMaMinda_apply]
      simp only [ofReal_zero, zero_mul, add_zero, add_re, one_re]
      have hre_ge : -‖z‖ ≤ z.re := (abs_le.mp (abs_re_le_norm z)).1
      linarith
    · rw [re_quadMaMinda_eq_quadBoundaryPoly_add]
      have hx_mem : z.re ∈ Set.Icc (-1 : ℝ) 1 := by
        have habs : |z.re| ≤ ‖z‖ := abs_re_le_norm z
        exact ⟨by linarith [ (abs_le.mp habs).1 ], by linarith [ (abs_le.mp habs).2 ]⟩
      have hq_nonneg : 0 ≤ quadBoundaryPoly a z.re :=
        (quadBoundaryPoly_nonneg_on_Icc_iff ha_pos).mpr hle z.re hx_mem
      have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      nlinarith

/-- Rational-parameter positive-real-part characterization: for `m n : ℕ` with `0 < n`,
`0 < (quadMaMindaRat m n z).re` holds on `Metric.ball (0 : ℂ) 1` if and only if
`(m : ℝ) / (n : ℝ) ≤ (2 + Real.sqrt 2) / 4`. -/
theorem re_quadMaMindaRat_pos_on_ball_iff {m n : ℕ} (hn : 0 < n) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (quadMaMindaRat m n z).re) ↔
      (m : ℝ) / (n : ℝ) ≤ (2 + Real.sqrt 2) / 4 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact re_quadMaMinda_pos_on_ball_iff (div_nonneg (Nat.cast_nonneg m) hnR.le)

/-- Complete Ma–Minda admissibility characterization of $\varphi_t(z) = 1 + z + t z^2$:
`quadMaMinda t` belongs to `Complex.IsMaMindaFunction` iff `t ∈ Set.Icc (0 : ℝ) (1 / 2)`. -/
theorem isMaMindaFunction_quadMaMinda_iff {t : ℝ} :
    IsMaMindaFunction (quadMaMinda t) ↔ t ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  constructor
  · intro hΦ
    have hinj : |t| ≤ 1 / 2 := injOn_quadMaMinda_ball_iff.mp hΦ.injOn
    have ht_upper : t ≤ 1 / 2 := (abs_le.mp hinj).2
    refine ⟨?_, ht_upper⟩
    by_contra ht_neg
    push Not at ht_neg
    let g : ℝ → ℝ := fun r ↦ (quadMaMinda t ((-r : ℝ) : ℂ)).re
    have hg_cont : Continuous g := by
      dsimp [g]
      exact Complex.continuous_re.comp
        ((differentiable_quadMaMinda t).continuous.comp
          (Complex.continuous_ofReal.comp continuous_neg))
    have hg_lim : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 (g 1)) :=
      (hg_cont.tendsto 1).mono_left nhdsWithin_le_nhds
    have hg_ev : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), 0 ≤ g r := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hmem : ((-r : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hr.1]
        exact hr.2
      exact (hΦ.re_pos hmem).le
    have hg1_nonneg : 0 ≤ g 1 := ge_of_tendsto hg_lim hg_ev
    have hg1_eq : g 1 = t := by
      dsimp [g]
      rw [quadMaMinda_apply]
      norm_num
    linarith
  · rintro ⟨ht0, ht1⟩
    have habs : |t| ≤ 1 / 2 := by
      rw [abs_of_nonneg ht0]
      exact ht1
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have ht_re : t ≤ (2 + Real.sqrt 2) / 4 := by linarith
    refine isMaMindaFunction_iff.mpr
      ⟨differentiableOn_quadMaMinda t,
        injOn_quadMaMinda_ball_iff.mpr habs,
        quadMaMinda_zero t,
        by simp,
        by simp,
        (re_quadMaMinda_pos_on_ball_iff ht0).mpr ht_re,
        fun z _ ↦ quadMaMinda_conj t z,
        starConvex_one_image_quadMaMinda_of_abs_le habs⟩

/-- Nonnegative-parameter Ma–Minda admissibility criterion: for `0 ≤ t`,
`IsMaMindaFunction (quadMaMinda t)` holds if and only if `t ≤ 1 / 2`. -/
theorem isMaMindaFunction_quadMaMinda_iff_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    IsMaMindaFunction (quadMaMinda t) ↔ t ≤ 1 / 2 := by
  rw [isMaMindaFunction_quadMaMinda_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨ht, h⟩⟩

/-- Rational-parameter Ma–Minda admissibility criterion: for `m n : ℕ` with `0 < n`,
$\varphi_{m,n}(z) = 1 + z + \frac{m}{n} z^2$ belongs to `Complex.IsMaMindaFunction` if and only if
`2 * m ≤ n`. -/
theorem isMaMindaFunction_quadMaMindaRat_iff {m n : ℕ} (hn : 0 < n) :
    IsMaMindaFunction (quadMaMindaRat m n) ↔ 2 * m ≤ n := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnonneg : 0 ≤ (m : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg m) hnR.le
  rw [quadMaMindaRat_def, isMaMindaFunction_quadMaMinda_iff_of_nonneg hnonneg, div_le_iff₀ hnR]
  constructor
  · intro hle
    have hreal : (2 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast hreal
  · intro hle
    have hreal : (2 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    linarith

/-- Every `f ∈ Complex.IsMaMindaConvex (quadMaMinda t)` with `t ∈ Set.Icc (0 : ℝ) (1 / 2)` belongs
to the analytic convex class `Complex.IsConvexAnalytic`. -/
theorem isConvexAnalytic_of_isMaMindaConvex_quadMaMinda {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) {f : ℂ → ℂ} (hf : IsMaMindaConvex (quadMaMinda t) f) :
    IsConvexAnalytic f :=
  hf.isConvexAnalytic (isMaMindaFunction_quadMaMinda_iff.mpr ht).isNormalizedCaratheodory

/-- Every `f ∈ Complex.IsMaMindaConvex (quadMaMinda t)` with `t ∈ Set.Icc (0 : ℝ) (1 / 2)` is
normalized univalent (`Complex.IsSchlicht`). -/
theorem isSchlicht_of_isMaMindaConvex_quadMaMinda {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) {f : ℂ → ℂ} (hf : IsMaMindaConvex (quadMaMinda t) f) :
    IsSchlicht f :=
  hf.isSchlicht (isMaMindaFunction_quadMaMinda_iff.mpr ht).isNormalizedCaratheodory

/-- Every `f ∈ Complex.IsMaMindaConvex (quadMaMinda t)` with `t ∈ Set.Icc (0 : ℝ) (1 / 2)` maps
`Metric.ball (0 : ℂ) 1` onto a real-convex domain in `ℂ`. -/
theorem convex_image_of_isMaMindaConvex_quadMaMinda {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) {f : ℂ → ℂ} (hf : IsMaMindaConvex (quadMaMinda t) f) :
    Convex ℝ (f '' Metric.ball 0 1) :=
  hf.convex_image_ball (isMaMindaFunction_quadMaMinda_iff.mpr ht).isNormalizedCaratheodory

end PositiveRealPartAndMaMinda

end Papers.arxiv_2604_16833
