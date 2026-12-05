module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weihao Tang, Hongjin He, "A Robust Low-Rank
   Prior Model for Structured Cartoon-Texture Image Decomposition with Heavy-Tailed Noise",
   arXiv:2603.27579 (v1), https://arxiv.org/abs/2603.27579. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_27579/README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Huber Loss, Fenchel Conjugates, Clip/Shrinkage Operators, and Proximal Calculus

Formalizes the scalar and matrix Huber loss functions, Fenchel conjugates, clipping and soft
thresholding operators, and closed-form proximal operators from Section 2 and
Section 3 of Tang and He (`arXiv:2603.27579v1`).

## Main declarations

- **Huber loss & Fenchel conjugate**: `huberFn`, `huberMatrix`, `huberConj`,
  `fenchelConjugate_huberFn`, `fenchelConjugate_shifted_huberFn`,
  `fenchelConjugate_l1_eq_charIndicator_linf`.
- **Clipping, soft thresholding & proximal operators**: `clipScalar`, `clipPi`,
  `softThreshold_add_clipScalar`, `isProxMin_clipPi_iff`, `isProxMin_softThreshold_iff`,
  `proxHuberScalar`, `isProxMin_proxHuberScalar_iff`, `proxHuberConjScalar`,
  `isProxMin_proxHuberConjScalar_iff`, `moreau_huber_identity`.
- **Errata witness**: `printedProxHuberScalar`, `printed_proxHuber_not_minimizer_witness`.

## Source correspondence

Corresponds to `RLRP_0329.tex` (`arXiv:2603.27579v1`):
- `\eqref{def:prox}`: `isProxMin_clipPi_iff`, `isProxMin_softThreshold_iff`,
  `isProxMin_proxHuberScalar_iff`, `isProxMin_proxHuberConjScalar_iff`.
- `\eqref{clip_op}`: `clipScalar`, `clipPi`, `clipScalar_eq_sign_min`, `isProxMin_clipPi_iff`.
- `\eqref{shrinkv}`: `softThreshold_add_clipScalar`, `isProxMin_softThreshold_iff`.
- `\eqref{huber}`: `huberFn`, `huberMatrix`, `convexOn_huberFn`, `deriv_huberFn`.
- `\eqref{huber_con}`: `huberConj`, `fenchelConjugate_huberFn`, `fenchelConjugate_shifted_huberFn`.
- `\eqref{z_update}` & `\eqref{huber_con_prox}`: `proxHuberScalar`, `proxHuberConjScalar`,
  `moreau_huber_identity`.

## Formalization notes

- In the unnumbered display following `\eqref{z_update}` (lines 386–389 of `RLRP_0329.tex`),
  $\mathrm{prox}_{\beta \rho_c}(x)$ is written with threshold $|x| \le c$ and quadratic branch
  $\mathrm{prox}_{(\beta/2)\|\cdot\|}(x)$ instead of threshold $|x| \le (1 + \beta) c$ and branch
  $x / (1 + \beta)$; see `printed_proxHuber_not_minimizer_witness` at $c = 1, \beta = 1, x = 3/2$.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2603_27579

/-! ### 1. Scalar and Matrix Huber Functions -/

section HuberLoss

/-- The Huber loss function $\rho_c(x)$ with threshold parameter $c > 0$, defined as
$\frac{1}{2} x^2$ for $|x| \le c$ and $c|x| - \frac{c^2}{2}$ for $|x| > c$, scaled from
`VariationalAnalysis.huberLoss`. -/
noncomputable def huberFn (c x : ℝ) : ℝ :=
  c * VariationalAnalysis.huberLoss c x

/-- Definitional unfolding of `huberFn`. -/
theorem huberFn_def (c x : ℝ) :
    huberFn c x = c * VariationalAnalysis.huberLoss c x := rfl

/-- Quadratic-regime formula $\rho_c(x) = \frac{1}{2} x^2$ when $|x| \le c$ and $c \neq 0$. -/
theorem huberFn_of_abs_le {c x : ℝ} (hc : c ≠ 0) (hx : |x| ≤ c) :
    huberFn c x = x ^ 2 / 2 := by
  rw [huberFn_def, VariationalAnalysis.huberLoss_of_abs_le hx]
  field_simp [hc]

/-- Linear-regime formula $\rho_c(x) = c|x| - \frac{c^2}{2}$ when $|x| > c$. -/
theorem huberFn_of_lt_abs {c x : ℝ} (hx : c < |x|) :
    huberFn c x = c * |x| - c ^ 2 / 2 := by
  rw [huberFn_def, VariationalAnalysis.huberLoss_of_lt_abs hx]
  ring

/-- Evenness of the Huber function: $\rho_c(-x) = \rho_c(x)$. -/
@[simp, grind =]
theorem huberFn_neg (c x : ℝ) : huberFn c (-x) = huberFn c x := by
  rw [huberFn_def, VariationalAnalysis.huberLoss_neg, ← huberFn_def]

/-- Evaluation at zero: $\rho_c(0) = 0$. -/
theorem huberFn_zero {c : ℝ} (hc : 0 ≤ c) : huberFn c 0 = 0 := by
  by_cases hc0 : c = 0
  · simp [huberFn_def, hc0]
  · rw [huberFn_of_abs_le hc0 (by rwa [abs_zero])]
    ring

/-- Nonnegativity of $\rho_c(x)$ whenever $0 \le c$. -/
theorem huberFn_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : 0 ≤ huberFn c x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [huberFn_def]
  · by_cases hx : |x| ≤ c
    · rw [huberFn_of_abs_le hc_pos.ne' hx]
      positivity
    · rw [huberFn_of_lt_abs (lt_of_not_ge hx)]
      have hlt : c < |x| := lt_of_not_ge hx
      nlinarith [sq_nonneg c]

/-- Upper bound $\rho_c(x) \le \frac{1}{2} x^2$ for all $c > 0$ and $x \in \mathbb{R}$. -/
theorem huberFn_le_half_sq {c : ℝ} (hc : 0 < c) (x : ℝ) : huberFn c x ≤ x ^ 2 / 2 := by
  by_cases hx : |x| ≤ c
  · rw [huberFn_of_abs_le hc.ne' hx]
  · rw [huberFn_of_lt_abs (lt_of_not_ge hx), ← sq_abs x]
    nlinarith [sq_nonneg (|x| - c)]

/-- Upper bound $\rho_c(x) \le c|x|$ for all $c > 0$ and $x \in \mathbb{R}$. -/
theorem huberFn_le_linear {c : ℝ} (hc : 0 < c) (x : ℝ) : huberFn c x ≤ c * |x| := by
  by_cases hx : |x| ≤ c
  · rw [huberFn_of_abs_le hc.ne' hx, ← sq_abs x]
    nlinarith [abs_nonneg x, sq_nonneg (|x| - c)]
  · rw [huberFn_of_lt_abs (lt_of_not_ge hx)]
    linarith [sq_nonneg c]

/-- Entrywise matrix Huber loss $\rho_c(X) = \sum_{i,j} \rho_c(X_{ij})$. -/
noncomputable def huberMatrix {m n : Type*} [Fintype m] [Fintype n] (c : ℝ)
    (X : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, huberFn c (X i j)

/-- Definitional unfolding of `huberMatrix`. -/
theorem huberMatrix_def {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (X : Matrix m n ℝ) :
    huberMatrix c X = ∑ i, ∑ j, huberFn c (X i j) := rfl

/-- Nonnegativity of the matrix Huber loss when $0 \le c$. -/
theorem huberMatrix_nonneg {m n : Type*} [Fintype m] [Fintype n] {c : ℝ} (hc : 0 ≤ c)
    (X : Matrix m n ℝ) : 0 ≤ huberMatrix c X :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ huberFn_nonneg hc _

/-- Evaluation of `huberMatrix` at the zero matrix. -/
@[simp, grind =]
theorem huberMatrix_zero {m n : Type*} [Fintype m] [Fintype n] {c : ℝ} (hc : 0 ≤ c) :
    huberMatrix c (0 : Matrix m n ℝ) = 0 := by
  simp [huberMatrix_def, huberFn_zero hc]

/-- Evenness of `huberMatrix`: $\rho_c(-X) = \rho_c(X)$. -/
@[simp, grind =]
theorem huberMatrix_neg {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (X : Matrix m n ℝ) :
    huberMatrix c (-X) = huberMatrix c X := by
  simp [huberMatrix_def]

end HuberLoss

/-! ### 2. Scalar and Coordinatewise Clipping Operators -/

section ClipAndShrink

/-- Real sign function $\mathrm{sign}(a) \in \{-1, 0, 1\}$ used in `\eqref{clip_op}` and
`\eqref{shrinkv}`. -/
noncomputable def signScalar (a : ℝ) : ℝ :=
  if a < 0 then -1 else if a = 0 then 0 else 1

/-- Definitional unfolding of `signScalar`. -/
theorem signScalar_def (a : ℝ) :
    signScalar a = if a < 0 then -1 else if a = 0 then 0 else 1 := rfl

/-- Scalar clipping operator $\mathrm{Clip}_\tau(a) = \max(-\tau, \min(\tau, a))$
(written $\mathrm{sign}(a)\min(|a|, \tau)$ for $\tau \ge 0$). -/
def clipScalar (τ a : ℝ) : ℝ :=
  max (-τ) (min τ a)

/-- Definitional unfolding of `clipScalar`. -/
theorem clipScalar_def (τ a : ℝ) : clipScalar τ a = max (-τ) (min τ a) := rfl

/-- When $|a| \le \tau$, `clipScalar τ a = a`. -/
theorem clipScalar_eq_self_of_abs_le {τ a : ℝ} (ha : |a| ≤ τ) : clipScalar τ a = a := by
  rw [abs_le] at ha
  rw [clipScalar_def, min_eq_right ha.2, max_eq_right ha.1]

/-- When $\tau < a$ and $0 \le \tau$, `clipScalar τ a = τ`. -/
theorem clipScalar_eq_of_lt {τ a : ℝ} (hτ : 0 ≤ τ) (ha : τ < a) : clipScalar τ a = τ := by
  rw [clipScalar_def, min_eq_left ha.le, max_eq_right (by linarith)]

/-- When $a < -\tau$ and $0 \le \tau$, `clipScalar τ a = -τ`. -/
theorem clipScalar_eq_of_lt_neg {τ a : ℝ} (hτ : 0 ≤ τ) (ha : a < -τ) : clipScalar τ a = -τ := by
  rw [clipScalar_def, min_eq_right (by linarith), max_eq_left ha.le]

/-- Boundedness $|\mathrm{Clip}_\tau(a)| \le \tau$ whenever $0 \le \tau$. -/
theorem abs_clipScalar_le {τ : ℝ} (hτ : 0 ≤ τ) (a : ℝ) : |clipScalar τ a| ≤ τ := by
  rw [abs_le, clipScalar_def]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Equivalence with the paper's sign-magnitude formula `\eqref{clip_op}`:
$\mathrm{Clip}_\tau(a) = \mathrm{sign}(a)\min(|a|, \tau)$ for $0 \le \tau$. -/
theorem clipScalar_eq_sign_min {τ : ℝ} (hτ : 0 ≤ τ) (a : ℝ) :
    clipScalar τ a = signScalar a * min |a| τ := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hs : signScalar a = -1 := by simp [signScalar_def, ha]
    rw [hs, neg_one_mul, abs_of_neg ha]
    rcases le_or_gt (-a) τ with hle | hlt
    · rw [min_eq_left hle, clipScalar_eq_self_of_abs_le (by rwa [abs_of_neg ha])]
      ring
    · rw [min_eq_right hlt.le, clipScalar_eq_of_lt_neg hτ (by linarith)]
  · have h0 : |(0 : ℝ)| ≤ τ := by simpa using hτ
    simp [signScalar_def, clipScalar_eq_self_of_abs_le h0]
  · have hs : signScalar a = 1 := by simp [signScalar_def, not_lt.mpr ha.le, ha.ne']
    rw [hs, one_mul, abs_of_pos ha]
    rcases le_or_gt a τ with hle | hlt
    · rw [min_eq_left hle, clipScalar_eq_self_of_abs_le (by rwa [abs_of_pos ha])]
    · rw [min_eq_right hlt.le, clipScalar_eq_of_lt hτ hlt]

/-- Scalar Moreau identity between soft thresholding `\eqref{shrinkv}` and clipping
`\eqref{clip_op}`: $\mathrm{shrink}(a, \tau) + \mathrm{Clip}_\tau(a) = a$ for all $0 \le \tau$. -/
theorem softThreshold_add_clipScalar {τ : ℝ} (hτ : 0 ≤ τ) (a : ℝ) :
    Real.softThreshold τ a + clipScalar τ a = a := by
  rcases le_or_gt |a| τ with hle | hgt
  · rw [Real.softThreshold_of_abs_le hle, clipScalar_eq_self_of_abs_le hle, zero_add]
  · rcases lt_or_ge a 0 with ha | ha
    · have hlt : a < -τ := by
        have habs : |a| = -a := abs_of_neg ha
        linarith
      rw [Real.softThreshold_of_le_neg hτ hlt.le, clipScalar_eq_of_lt_neg hτ hlt]
      ring
    · have hgt' : τ < a := by
        have habs : |a| = a := abs_of_nonneg ha
        linarith
      rw [Real.softThreshold_of_ge hτ hgt'.le, clipScalar_eq_of_lt hτ hgt']
      ring

/-- Coordinatewise clipping operator $\mathrm{Clip}_\tau(\bm{a})$ on `ι → ℝ`. -/
def clipPi {ι : Type*} (τ : ℝ) (a : ι → ℝ) : ι → ℝ :=
  fun i ↦ clipScalar τ (a i)

/-- Definitional unfolding of `clipPi`. -/
theorem clipPi_def {ι : Type*} (τ : ℝ) (a : ι → ℝ) :
    clipPi τ a = fun i ↦ clipScalar τ (a i) := rfl

/-- Componentwise evaluation of `clipPi`. -/
@[simp, grind =]
theorem clipPi_apply {ι : Type*} (τ : ℝ) (a : ι → ℝ) (i : ι) :
    clipPi τ a i = clipScalar τ (a i) := rfl

private lemma scalar_clip_sq_le {τ a z : ℝ} (hτ : 0 ≤ τ) (hz : |z| ≤ τ) :
    (clipScalar τ a - a) ^ 2 + (z - clipScalar τ a) ^ 2 ≤ (z - a) ^ 2 := by
  rw [abs_le] at hz
  have hinner : 0 ≤ (a - clipScalar τ a) * (clipScalar τ a - z) := by
    rcases lt_trichotomy a (-τ) with hlt | heq | hgt
    · rw [clipScalar_eq_of_lt_neg hτ hlt]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · rw [heq, clipScalar_eq_self_of_abs_le (by simp [abs_neg, abs_of_nonneg hτ])]
      simp
    · rcases le_or_gt a τ with hle | hgt2
      · rw [clipScalar_eq_self_of_abs_le (abs_le.mpr ⟨hgt.le, hle⟩)]
        simp
      · rw [clipScalar_eq_of_lt hτ hgt2]
        exact mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Proximal characterization of `clipPi` (`\eqref{clip_op}`): for $0 \le \tau$ and $\beta > 0$,
`clipPi τ a` is the unique global minimizer of the $\ell_\infty$-ball proximal objective
$\delta_{\|\cdot\|_\infty \le \tau}(x) + \frac{1}{2\beta}\sum_i (x_i - a_i)^2$. -/
theorem isProxMin_clipPi_iff {ι : Type*} [Fintype ι] {τ β : ℝ} (hτ : 0 ≤ τ) (hβ : 0 < β)
    (a x : ι → ℝ) :
    ((∀ i, |x i| ≤ τ) ∧ ∀ z : ι → ℝ, (∀ i, |z i| ≤ τ) →
      ∑ i, (x i - a i) ^ 2 / (2 * β) ≤ ∑ i, (z i - a i) ^ 2 / (2 * β)) ↔
      x = clipPi τ a := by
  have h2β : (0 : ℝ) < 2 * β := by positivity
  have hclip_mem : ∀ i, |clipPi τ a i| ≤ τ := fun i ↦ abs_clipScalar_le hτ (a i)
  have hgap : ∀ z : ι → ℝ, (∀ i, |z i| ≤ τ) →
      ∑ i, (clipPi τ a i - a i) ^ 2 / (2 * β) + ∑ i, (z i - clipPi τ a i) ^ 2 / (2 * β) ≤
        ∑ i, (z i - a i) ^ 2 / (2 * β) := by
    intro z hz
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (scalar_clip_sq_le hτ (hz i)) h2β.le
  constructor
  · rintro ⟨hx, hmin⟩
    have h1 := hmin (clipPi τ a) hclip_mem
    have h2 := hgap x hx
    have hnonneg : 0 ≤ ∑ i, (x i - clipPi τ a i) ^ 2 / (2 * β) :=
      Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) h2β.le
    have hsum0 : ∑ i, (x i - clipPi τ a i) ^ 2 / (2 * β) = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) h2β.le] at hsum0
    ext i
    have hi0 := (div_eq_zero_iff.mp (hsum0 i (Finset.mem_univ i))).resolve_right h2β.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi0)
  · rintro rfl
    refine ⟨hclip_mem, fun z hz ↦ ?_⟩
    have hnonneg : 0 ≤ ∑ i, (z i - clipPi τ a i) ^ 2 / (2 * β) :=
      Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) h2β.le
    linarith [hgap z hz]

/-- Coordinatewise soft-thresholding proximal optimality (`\eqref{shrinkv}`, `\eqref{y_update}`):
for $0 \le \tau$ and $\beta > 0$, `fun i ↦ Real.softThreshold (β * τ) (a i)` is the unique global
minimizer of $\tau \|x\|_1 + \frac{1}{2\beta}\|x - a\|_2^2$. -/
theorem isProxMin_softThreshold_iff {ι : Type*} [Fintype ι] {τ β : ℝ} (hτ : 0 ≤ τ) (hβ : 0 < β)
    (a x : ι → ℝ) :
    (∀ z : ι → ℝ, τ * ∑ i, |x i| + ∑ i, (x i - a i) ^ 2 / (2 * β) ≤
      τ * ∑ i, |z i| + ∑ i, (z i - a i) ^ 2 / (2 * β)) ↔
      x = fun i ↦ Real.softThreshold (β * τ) (a i) := by
  have hpt_gap : ∀ i (z : ℝ),
      β * τ * |Real.softThreshold (β * τ) (a i)| +
          (Real.softThreshold (β * τ) (a i) - a i) ^ 2 / 2 +
          (z - Real.softThreshold (β * τ) (a i)) ^ 2 / 2 ≤
        β * τ * |z| + (z - a i) ^ 2 / 2 := by
    intro i z
    have hgap := Real.proximal_gap_softThreshold (mul_nonneg hβ.le hτ) (a i) z
    linarith
  have hscale : ∀ u : ι → ℝ,
      β * (τ * ∑ i, |u i| + ∑ i, (u i - a i) ^ 2 / (2 * β)) =
        ∑ i, (β * τ * |u i| + (u i - a i) ^ 2 / 2) := by
    intro u
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hβ.ne']
  constructor
  · intro hmin
    have hle := hmin (fun i ↦ Real.softThreshold (β * τ) (a i))
    have hmul := mul_le_mul_of_nonneg_left hle hβ.le
    rw [hscale x, hscale] at hmul
    have hsum_ge : ∑ i, (β * τ * |Real.softThreshold (β * τ) (a i)| +
        (Real.softThreshold (β * τ) (a i) - a i) ^ 2 / 2) ≤
        ∑ i, (β * τ * |x i| + (x i - a i) ^ 2 / 2) :=
      Finset.sum_le_sum fun i _ ↦ by
        linarith [hpt_gap i (x i), sq_nonneg (x i - Real.softThreshold (β * τ) (a i))]
    have heq_sum := le_antisymm hsum_ge hmul
    ext i
    have heq_i := (Finset.sum_eq_sum_iff_of_le fun j _ ↦ by
      linarith [hpt_gap j (x j), sq_nonneg (x j - Real.softThreshold (β * τ) (a j))]).mp
      heq_sum i (Finset.mem_univ i)
    have hnonneg : 0 ≤ (x i - Real.softThreshold (β * τ) (a i)) ^ 2 / 2 := by positivity
    have hsq0 : (x i - Real.softThreshold (β * τ) (a i)) ^ 2 / 2 = 0 := by
      linarith [hpt_gap i (x i)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  · rintro rfl z
    have hsum : ∑ i, (β * τ * |Real.softThreshold (β * τ) (a i)| +
        (Real.softThreshold (β * τ) (a i) - a i) ^ 2 / 2) ≤
        ∑ i, (β * τ * |z i| + (z i - a i) ^ 2 / 2) :=
      Finset.sum_le_sum fun i _ ↦ by
        linarith [hpt_gap i (z i), sq_nonneg (z i - Real.softThreshold (β * τ) (a i))]
    rw [← hscale, ← hscale] at hsum
    exact le_of_mul_le_mul_left hsum hβ

end ClipAndShrink

/-! ### 3. Fenchel Conjugate and Proximal Operators of the Huber Function -/

section HuberConjugateAndProx

/-- The Fenchel conjugate $\rho_c^*(y)$ (`\eqref{huber_con}`), equal to $\frac{1}{2}y^2$ on
$[-c, c]$ and $+\infty$ outside $[-c, c]$. -/
noncomputable def huberConj (c y : ℝ) : EReal :=
  if |y| ≤ c then ((y ^ 2 / 2 : ℝ) : EReal) else ⊤

/-- Definitional unfolding of `huberConj`. -/
theorem huberConj_def (c y : ℝ) :
    huberConj c y = if |y| ≤ c then ((y ^ 2 / 2 : ℝ) : EReal) else ⊤ := rfl

/-- Quadratic value of $\rho_c^*(y)$ when $|y| \le c$. -/
@[simp, grind =]
theorem huberConj_of_abs_le {c y : ℝ} (hy : |y| ≤ c) :
    huberConj c y = ((y ^ 2 / 2 : ℝ) : EReal) := by
  simp [huberConj_def, hy]

/-- Infinite value of $\rho_c^*(y)$ when $|y| > c$. -/
theorem huberConj_of_lt_abs {c y : ℝ} (hy : c < |y|) :
    huberConj c y = ⊤ := by
  simp [huberConj_def, not_le.mpr hy]

/-- Exact Fenchel conjugate of the scalar Huber function (`\eqref{huber_con}`):
for $c > 0$, $\rho_c^*(y) = \sup_{x \in \mathbb{R}} (yx - \rho_c(x))$ equals `huberConj c y`. -/
theorem fenchelConjugate_huberFn {c : ℝ} (hc : 0 < c) (y : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun x : ℝ ↦ (huberFn c x : EReal)) y = huberConj c y := by
  by_cases hy : |y| ≤ c
  · rw [huberConj_of_abs_le hy]
    refine le_antisymm ?_ ?_
    · refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun x ↦ ?_
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      by_cases hx : |x| ≤ c
      · rw [huberFn_of_abs_le hc.ne' hx]
        nlinarith [sq_nonneg (x - y)]
      · rw [huberFn_of_lt_abs (lt_of_not_ge hx)]
        have hyx : y * x ≤ |y| * |x| :=
          (le_abs_self (y * x)).trans (abs_mul y x).le
        have hysq : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
        have hx_gt : c < |x| := lt_of_not_ge hx
        have hnonneg : 0 ≤ (c - |y|) * (|x| - (c + |y|) / 2) :=
          mul_nonneg (sub_nonneg.mpr hy) (by linarith)
        nlinarith
    · have hle := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
        (fun x : ℝ ↦ (huberFn c x : EReal)) y y
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial,
        huberFn_of_abs_le hc.ne' hy, ← EReal.coe_sub] at hle
      convert hle using 2
      ring
  · have hgt : c < |y| := lt_of_not_ge hy
    rw [huberConj_of_lt_abs hgt, eq_top_iff]
    refine le_of_forall_lt fun z hz ↦ ?_
    induction z using EReal.rec with
    | bot =>
      exact bot_lt_iff_ne_bot.mpr
        (TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ)
          (f := fun x : ℝ ↦ (huberFn c x : EReal)) (x := 0) (EReal.coe_ne_top _) y)
    | top => exact (lt_irrefl ⊤ hz).elim
    | coe r =>
      have hdiff : 0 < |y| - c := sub_pos.mpr hgt
      set M : ℝ := max (c + 1) ((r + c ^ 2 / 2 + 1) / (|y| - c))
      have hM_gt_c : c < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      set x : ℝ := if 0 ≤ y then M else -M
      have hx_abs : |x| = M := by
        by_cases hy0 : 0 ≤ y
        · simp [x, hy0, abs_of_pos (lt_trans hc hM_gt_c)]
        · simp [x, hy0, abs_of_pos (lt_trans hc hM_gt_c)]
      have hyx : y * x = |y| * M := by
        by_cases hy0 : 0 ≤ y
        · simp [x, hy0, abs_of_nonneg hy0]
        · simp [x, hy0, abs_of_neg (lt_of_not_ge hy0)]
      have hlt_r : r < y * x - huberFn c x := by
        rw [huberFn_of_lt_abs (by rwa [hx_abs]), hx_abs, hyx]
        have hM_ge : (r + c ^ 2 / 2 + 1) / (|y| - c) ≤ M := le_max_right _ _
        have hmul := (div_le_iff₀ hdiff).mp hM_ge
        nlinarith
      refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt_r) ?_
      have hle := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
        (fun t : ℝ ↦ (huberFn c t : EReal)) x y
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub] at hle
      exact hle

/-- Shift property for the Fenchel conjugate of $\rho_c(\cdot - b)$ (`\eqref{c-p_problem}`,
line 488): $(\rho_c(\cdot - b))^*(y) = \rho_c^*(y) + y b$. -/
theorem fenchelConjugate_shifted_huberFn {c : ℝ} (hc : 0 < c) (b y : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun x : ℝ ↦ (huberFn c (x - b) : EReal)) y =
      huberConj c y + ((y * b : ℝ) : EReal) := by
  rw [← fenchelConjugate_huberFn hc y]
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun x ↦ ?_
    have hle := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
      (fun z : ℝ ↦ (huberFn c z : EReal)) (x - b) y
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at hle ⊢
    have hadd : ((y * (x - b) : ℝ) : EReal) - (huberFn c (x - b) : EReal) + ((y * b : ℝ) : EReal) ≤
        TauCeti.fenchelConjugate (innerₗ ℝ) (fun z : ℝ ↦ (huberFn c z : EReal)) y +
          ((y * b : ℝ) : EReal) :=
      add_le_add_left hle ((y * b : ℝ) : EReal)
    convert hadd using 1
    rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    ring
  · refine (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mp ?_
    refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun z ↦ ?_
    have hle := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
      (fun x : ℝ ↦ (huberFn c (x - b) : EReal)) (z + b) y
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, add_sub_cancel_right] at hle ⊢
    have hsub : ((y * (z + b) : ℝ) : EReal) - (huberFn c z : EReal) - ((y * b : ℝ) : EReal) ≤
        TauCeti.fenchelConjugate (innerₗ ℝ) (fun x : ℝ ↦ (huberFn c (x - b) : EReal)) y -
          ((y * b : ℝ) : EReal) :=
      EReal.sub_le_sub hle le_rfl
    convert hsub using 1
    rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    ring

/-- Fenchel conjugate of $\tau |\cdot|$ on $\mathbb{R}$ (`\eqref{c-p_problem}`, line 488):
$(\tau |\cdot|)^*(y) = \delta_{|y| \le \tau}(y)$. -/
theorem fenchelConjugate_tau_abs (τ y : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun x : ℝ ↦ ((τ * |x| : ℝ) : EReal)) y =
      VariationalAnalysis.charIndicator {z : ℝ | |z| ≤ τ} y := by
  by_cases hy : |y| ≤ τ
  · rw [VariationalAnalysis.charIndicator_of_mem hy]
    refine le_antisymm ?_ ?_
    · refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun x ↦ ?_
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
        EReal.coe_nonpos]
      have hyx : y * x ≤ τ * |x| :=
        (le_abs_self (y * x)).trans ((abs_mul y x).le.trans
          (mul_le_mul_of_nonneg_right hy (abs_nonneg x)))
      linarith
    · have h0 := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
        (fun x : ℝ ↦ ((τ * |x| : ℝ) : EReal)) 0 y
      simpa using h0
  · have hgt : τ < |y| := lt_of_not_ge hy
    rw [VariationalAnalysis.charIndicator_of_notMem hy, eq_top_iff]
    refine le_of_forall_lt fun z hz ↦ ?_
    induction z using EReal.rec with
    | bot =>
      exact bot_lt_iff_ne_bot.mpr
        (TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ)
          (f := fun x : ℝ ↦ ((τ * |x| : ℝ) : EReal)) (x := 0) (EReal.coe_ne_top _) y)
    | top => exact (lt_irrefl ⊤ hz).elim
    | coe r =>
      have hdiff : 0 < |y| - τ := sub_pos.mpr hgt
      set M : ℝ := max 1 ((r + 1) / (|y| - τ))
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      set x : ℝ := if 0 ≤ y then M else -M
      have hx_abs : |x| = M := by
        by_cases hy0 : 0 ≤ y
        · simp [x, hy0, abs_of_pos hM_pos]
        · simp [x, hy0, abs_of_pos hM_pos]
      have hyx : y * x = |y| * M := by
        by_cases hy0 : 0 ≤ y
        · simp [x, hy0, abs_of_nonneg hy0]
        · simp [x, hy0, abs_of_neg (lt_of_not_ge hy0)]
      have hlt_r : r < y * x - τ * |x| := by
        rw [hx_abs, hyx]
        have hM_ge : (r + 1) / (|y| - τ) ≤ M := le_max_right _ _
        have hmul := (div_le_iff₀ hdiff).mp hM_ge
        nlinarith
      refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt_r) ?_
      have hle := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
        (fun t : ℝ ↦ ((τ * |t| : ℝ) : EReal)) x y
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub] at hle
      exact hle

/-- Exact closed-form proximity operator $\mathrm{prox}_{\beta \rho_c}(a) =
\arg\min_{z \in \mathbb{R}} \{ \rho_c(z) + \frac{1}{2\beta}(z - a)^2 \}$ (`\eqref{z_update}`):
equals $\frac{a}{1+\beta}$ if $|a| \le (1 + \beta)c$ and $a - \beta c\,\mathrm{sign}(a)$
otherwise. -/
noncomputable def proxHuberScalar (β c a : ℝ) : ℝ :=
  if |a| ≤ (1 + β) * c then a / (1 + β)
  else if 0 ≤ a then a - β * c else a + β * c

/-- Definitional unfolding of `proxHuberScalar`. -/
theorem proxHuberScalar_def (β c a : ℝ) :
    proxHuberScalar β c a =
      if |a| ≤ (1 + β) * c then a / (1 + β)
      else if 0 ≤ a then a - β * c else a + β * c := rfl

/-- Inner quadratic regime of `proxHuberScalar`. -/
theorem proxHuberScalar_of_abs_le {β c a : ℝ} (ha : |a| ≤ (1 + β) * c) :
    proxHuberScalar β c a = a / (1 + β) := by
  simp [proxHuberScalar_def, ha]

/-- Outer positive regime of `proxHuberScalar`. -/
theorem proxHuberScalar_of_lt {β c a : ℝ} (hβ : 0 ≤ β) (hc : 0 ≤ c) (ha : (1 + β) * c < a) :
    proxHuberScalar β c a = a - β * c := by
  have ha_pos : 0 < a := lt_of_le_of_lt (by positivity) ha
  have hnot : ¬ |a| ≤ (1 + β) * c := not_le.mpr (by rwa [abs_of_pos ha_pos])
  simp [proxHuberScalar_def, hnot, ha_pos.le]

/-- Outer negative regime of `proxHuberScalar`. -/
theorem proxHuberScalar_of_lt_neg {β c a : ℝ} (hβ : 0 ≤ β) (hc : 0 ≤ c)
    (ha : a < -((1 + β) * c)) :
    proxHuberScalar β c a = a + β * c := by
  have ha_neg : a < 0 := lt_of_lt_of_le ha (by nlinarith)
  have hnot : ¬ |a| ≤ (1 + β) * c := not_le.mpr (by rw [abs_of_neg ha_neg]; linarith)
  simp [proxHuberScalar_def, hnot, not_le.mpr ha_neg]

/-- Exact proximal optimality characterization of `proxHuberScalar` (`\eqref{z_update}`):
for $\beta > 0$ and $c > 0$, `proxHuberScalar β c a` is the unique global minimizer of
$z \mapsto \rho_c(z) + \frac{1}{2\beta}(z - a)^2$. -/
theorem isProxMin_proxHuberScalar_iff {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) (a x : ℝ) :
    (∀ z : ℝ, huberFn c x + (x - a) ^ 2 / (2 * β) ≤ huberFn c z + (z - a) ^ 2 / (2 * β)) ↔
      x = proxHuberScalar β c a := by
  have h2β : (0 : ℝ) < 2 * β := by positivity
  have h1β : (0 : ℝ) < 1 + β := by linarith
  have hden : 2 * β * (1 + β) ^ 2 ≠ 0 := by positivity
  have hgap : ∀ z : ℝ,
      huberFn c (proxHuberScalar β c a) + (proxHuberScalar β c a - a) ^ 2 / (2 * β) +
          (z - proxHuberScalar β c a) ^ 2 / (2 * β) ≤
        huberFn c z + (z - a) ^ 2 / (2 * β) := by
    intro z
    by_cases ha : |a| ≤ (1 + β) * c
    · have hp : proxHuberScalar β c a = a / (1 + β) := proxHuberScalar_of_abs_le ha
      have hp_abs : |a / (1 + β)| ≤ c := by
        rw [abs_div, abs_of_pos h1β]
        exact (div_le_iff₀ h1β).mpr (by linarith)
      rw [hp, huberFn_of_abs_le hc.ne' hp_abs]
      by_cases hz : |z| ≤ c
      · rw [huberFn_of_abs_le hc.ne' hz]
        have hident :
            (z ^ 2 / 2 + (z - a) ^ 2 / (2 * β)) -
              ((a / (1 + β)) ^ 2 / 2 + (a / (1 + β) - a) ^ 2 / (2 * β) +
                (z - a / (1 + β)) ^ 2 / (2 * β)) =
              (z - a / (1 + β)) ^ 2 / 2 := by
          apply mul_left_cancel₀ hden
          field_simp [hβ.ne', h1β.ne']
          ring
        have hsq : 0 ≤ (z - a / (1 + β)) ^ 2 / 2 := by positivity
        linarith
      · rw [huberFn_of_lt_abs (lt_of_not_ge hz)]
        have hident :
            (c * |z| - c ^ 2 / 2 + (z - a) ^ 2 / (2 * β)) -
              ((a / (1 + β)) ^ 2 / 2 + (a / (1 + β) - a) ^ 2 / (2 * β) +
                (z - a / (1 + β)) ^ 2 / (2 * β)) =
              (c * |z| - (a / (1 + β)) * z) + ((a / (1 + β)) ^ 2 - c ^ 2) / 2 := by
          apply mul_left_cancel₀ hden
          field_simp [hβ.ne', h1β.ne']
          ring
        have hpz : (a / (1 + β)) * z ≤ |a / (1 + β)| * |z| :=
          (le_abs_self _).trans (abs_mul _ _).le
        have hpsq : (a / (1 + β)) ^ 2 = |a / (1 + β)| ^ 2 := (sq_abs _).symm
        have hz_gt : c < |z| := lt_of_not_ge hz
        have hnonneg : 0 ≤ (c - |a / (1 + β)|) * (|z| - (c + |a / (1 + β)|) / 2) :=
          mul_nonneg (sub_nonneg.mpr hp_abs) (by linarith)
        nlinarith
    · have hgt : (1 + β) * c < |a| := lt_of_not_ge ha
      rcases lt_or_ge a 0 with ha_neg | ha_nonneg
      · have ha_lt : a < -((1 + β) * c) := by linarith [abs_of_neg ha_neg]
        have hp : proxHuberScalar β c a = a + β * c := proxHuberScalar_of_lt_neg hβ.le hc.le ha_lt
        have hp_lt_neg_c : a + β * c < -c := by nlinarith
        have habs_p : |a + β * c| = -(a + β * c) := abs_of_neg (by linarith)
        rw [hp, huberFn_of_lt_abs (by rw [habs_p]; linarith)]
        by_cases hz : |z| ≤ c
        · rw [huberFn_of_abs_le hc.ne' hz]
          have hident :
              (z ^ 2 / 2 + (z - a) ^ 2 / (2 * β)) -
                (c * |a + β * c| - c ^ 2 / 2 + (a + β * c - a) ^ 2 / (2 * β) +
                  (z - (a + β * c)) ^ 2 / (2 * β)) =
                (z + c) ^ 2 / 2 := by
            rw [habs_p]
            field_simp [hβ.ne']
            ring
          have hsq : 0 ≤ (z + c) ^ 2 / 2 := by positivity
          linarith
        · rw [huberFn_of_lt_abs (lt_of_not_ge hz)]
          have hident :
              (c * |z| - c ^ 2 / 2 + (z - a) ^ 2 / (2 * β)) -
                (c * |a + β * c| - c ^ 2 / 2 + (a + β * c - a) ^ 2 / (2 * β) +
                  (z - (a + β * c)) ^ 2 / (2 * β)) =
                c * (|z| + z) := by
            rw [habs_p]
            field_simp [hβ.ne']
            ring
          have hnonneg : 0 ≤ c * (|z| + z) := mul_nonneg hc.le (by linarith [neg_abs_le z])
          linarith
      · have ha_gt : (1 + β) * c < a := by rwa [abs_of_nonneg ha_nonneg] at hgt
        have hp : proxHuberScalar β c a = a - β * c := proxHuberScalar_of_lt hβ.le hc.le ha_gt
        have hp_gt_c : c < a - β * c := by nlinarith
        have habs_p : |a - β * c| = a - β * c := abs_of_pos (by linarith)
        rw [hp, huberFn_of_lt_abs (by rw [habs_p]; linarith)]
        by_cases hz : |z| ≤ c
        · rw [huberFn_of_abs_le hc.ne' hz]
          have hident :
              (z ^ 2 / 2 + (z - a) ^ 2 / (2 * β)) -
                (c * |a - β * c| - c ^ 2 / 2 + (a - β * c - a) ^ 2 / (2 * β) +
                  (z - (a - β * c)) ^ 2 / (2 * β)) =
                (z - c) ^ 2 / 2 := by
            rw [habs_p]
            field_simp [hβ.ne']
            ring
          have hsq : 0 ≤ (z - c) ^ 2 / 2 := by positivity
          linarith
        · rw [huberFn_of_lt_abs (lt_of_not_ge hz)]
          have hident :
              (c * |z| - c ^ 2 / 2 + (z - a) ^ 2 / (2 * β)) -
                (c * |a - β * c| - c ^ 2 / 2 + (a - β * c - a) ^ 2 / (2 * β) +
                  (z - (a - β * c)) ^ 2 / (2 * β)) =
                c * (|z| - z) := by
            rw [habs_p]
            field_simp [hβ.ne']
            ring
          have hnonneg : 0 ≤ c * (|z| - z) := mul_nonneg hc.le (sub_nonneg.mpr (le_abs_self z))
          linarith
  constructor
  · intro hmin
    have h1 := hmin (proxHuberScalar β c a)
    have h2 := hgap x
    have hnonneg : 0 ≤ (x - proxHuberScalar β c a) ^ 2 / (2 * β) := by positivity
    have hsq0 : (x - proxHuberScalar β c a) ^ 2 / (2 * β) = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hsq0).resolve_right h2β.ne'))
  · rintro rfl z
    have hnonneg : 0 ≤ (z - proxHuberScalar β c a) ^ 2 / (2 * β) := by positivity
    linarith [hgap z]

/-- Closed-form proximity operator of the Huber Fenchel conjugate (`\eqref{huber_con_prox}`):
$\mathrm{prox}_{\sigma \rho_c^*}(a) = \frac{a}{1 + \sigma}$ if $|a| \le (\sigma + 1)c$ and
$c\,\mathrm{sign}(a)$ if $|a| > (\sigma + 1)c$. -/
noncomputable def proxHuberConjScalar (σ c a : ℝ) : ℝ :=
  if |a| ≤ (σ + 1) * c then a / (1 + σ)
  else if 0 ≤ a then c else -c

/-- Definitional unfolding of `proxHuberConjScalar`. -/
theorem proxHuberConjScalar_def (σ c a : ℝ) :
    proxHuberConjScalar σ c a =
      if |a| ≤ (σ + 1) * c then a / (1 + σ)
      else if 0 ≤ a then c else -c := rfl

/-- Reduction of `proxHuberConjScalar` to `clipScalar`:
$\mathrm{prox}_{\sigma \rho_c^*}(a) = \mathrm{Clip}_c(a / (1 + \sigma))$
for $\sigma > 0$ and $c \ge 0$. -/
theorem proxHuberConjScalar_eq_clipScalar {σ c : ℝ} (hσ : 0 < σ) (hc : 0 ≤ c) (a : ℝ) :
    proxHuberConjScalar σ c a = clipScalar c (a / (1 + σ)) := by
  have h1σ : (0 : ℝ) < 1 + σ := by linarith
  by_cases ha : |a| ≤ (σ + 1) * c
  · simp only [proxHuberConjScalar_def, ha, ↓reduceIte]
    refine (clipScalar_eq_self_of_abs_le ?_).symm
    rw [abs_div, abs_of_pos h1σ]
    exact (div_le_iff₀ h1σ).mpr (by linarith)
  · have hgt : (σ + 1) * c < |a| := lt_of_not_ge ha
    rcases lt_or_ge a 0 with ha_neg | ha_nonneg
    · simp only [proxHuberConjScalar_def, ha, ↓reduceIte, not_le.mpr ha_neg]
      refine (clipScalar_eq_of_lt_neg hc ?_).symm
      rw [div_lt_iff₀ h1σ]
      linarith [abs_of_neg ha_neg]
    · simp only [proxHuberConjScalar_def, ha, ↓reduceIte, ha_nonneg]
      refine (clipScalar_eq_of_lt hc ?_).symm
      rw [lt_div_iff₀ h1σ]
      linarith [abs_of_nonneg ha_nonneg]

/-- Exact proximal optimality characterization of `proxHuberConjScalar` (`\eqref{huber_con_prox}`):
for $\sigma > 0$ and $c \ge 0$, `proxHuberConjScalar σ c a` is the unique global minimizer of
$z \mapsto \rho_c^*(z) + \frac{1}{2\sigma}(z - a)^2$ over $|z| \le c$. -/
theorem isProxMin_proxHuberConjScalar_iff {σ c : ℝ} (hσ : 0 < σ) (hc : 0 ≤ c) (a x : ℝ) :
    (|x| ≤ c ∧ ∀ z : ℝ, |z| ≤ c →
      x ^ 2 / 2 + (x - a) ^ 2 / (2 * σ) ≤ z ^ 2 / 2 + (z - a) ^ 2 / (2 * σ)) ↔
      x = proxHuberConjScalar σ c a := by
  have h1σ : (0 : ℝ) < 1 + σ := by linarith
  have hscale : (1 + σ) / (2 * σ) > 0 := by positivity
  have hrew : ∀ z : ℝ,
      z ^ 2 / 2 + (z - a) ^ 2 / (2 * σ) =
        ((1 + σ) / (2 * σ)) * (z - a / (1 + σ)) ^ 2 + a ^ 2 / (2 * (1 + σ)) := by
    intro z
    field_simp [hσ.ne', h1σ.ne']
    ring
  rw [proxHuberConjScalar_eq_clipScalar hσ hc a]
  constructor
  · rintro ⟨hx, hmin⟩
    have hmin_fin : ∀ z : Fin 1 → ℝ, (∀ i, |z i| ≤ c) →
        ∑ i : Fin 1, ((fun _ : Fin 1 ↦ x) i - (fun _ : Fin 1 ↦ a / (1 + σ)) i) ^ 2 / (2 * 1) ≤
          ∑ i : Fin 1, (z i - (fun _ : Fin 1 ↦ a / (1 + σ)) i) ^ 2 / (2 * 1) := by
      intro z hz
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_one]
      have h1 := hmin (z 0) (hz 0)
      rw [hrew x, hrew (z 0)] at h1
      have h2 : (x - a / (1 + σ)) ^ 2 ≤ (z 0 - a / (1 + σ)) ^ 2 :=
        le_of_mul_le_mul_left (by linarith) hscale
      linarith
    have hpi := (isProxMin_clipPi_iff hc zero_lt_one (fun _ : Fin 1 ↦ a / (1 + σ))
      (fun _ : Fin 1 ↦ x)).mp ⟨fun _ ↦ hx, hmin_fin⟩
    exact congrFun hpi 0
  · rintro rfl
    refine ⟨abs_clipScalar_le hc _, fun z hz ↦ ?_⟩
    rw [hrew, hrew]
    have hpi := ((isProxMin_clipPi_iff hc zero_lt_one (fun _ : Fin 1 ↦ a / (1 + σ))
      (clipPi c (fun _ : Fin 1 ↦ a / (1 + σ)))).mpr rfl).2 (fun _ : Fin 1 ↦ z) (fun _ ↦ hz)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_one,
      clipPi_apply] at hpi
    have hsq : (clipScalar c (a / (1 + σ)) - a / (1 + σ)) ^ 2 ≤ (z - a / (1 + σ)) ^ 2 := by
      linarith
    nlinarith

/-- Moreau's proximal identity for the Huber function and its Fenchel conjugate:
$\mathrm{prox}_{\beta \rho_c}(a) + \beta\,\mathrm{prox}_{\frac{1}{\beta}\rho_c^*}(a/\beta) = a$
for all $\beta > 0$, $c \in \mathbb{R}$, and $a \in \mathbb{R}$. -/
theorem moreau_huber_identity {β : ℝ} (hβ : 0 < β) (c a : ℝ) :
    proxHuberScalar β c a + β * proxHuberConjScalar (1 / β) c (a / β) = a := by
  have h1β : (0 : ℝ) < 1 + β := by linarith
  by_cases ha : |a| ≤ (1 + β) * c
  · have ha' : |a / β| ≤ (1 / β + 1) * c := by
      rw [abs_div, abs_of_pos hβ, div_le_iff₀ hβ]
      have hmul : (1 / β + 1) * c * β = (1 + β) * c := by field_simp [hβ.ne']
      linarith
    simp only [proxHuberScalar_def, proxHuberConjScalar_def, ha, ha', ↓reduceIte]
    field_simp [hβ.ne', h1β.ne', (by positivity : 1 + 1 / β ≠ 0)]
    ring
  · have hgt : (1 + β) * c < |a| := lt_of_not_ge ha
    have hgt' : ¬ |a / β| ≤ (1 / β + 1) * c := by
      rw [abs_div, abs_of_pos hβ, div_le_iff₀ hβ]
      have hmul : (1 / β + 1) * c * β = (1 + β) * c := by field_simp [hβ.ne']
      linarith
    rcases lt_or_ge a 0 with ha_neg | ha_nonneg
    · have ha_div_neg : a / β < 0 := div_neg_of_neg_of_pos ha_neg hβ
      simp only [proxHuberScalar_def, proxHuberConjScalar_def, ha, hgt', ↓reduceIte,
        not_le.mpr ha_neg, not_le.mpr ha_div_neg]
      ring
    · have ha_div_nonneg : 0 ≤ a / β := div_nonneg ha_nonneg hβ.le
      simp only [proxHuberScalar_def, proxHuberConjScalar_def, ha, hgt', ↓reduceIte,
        ha_nonneg, ha_div_nonneg]
      ring

/-- The literal piecewise expression printed after `\eqref{z_update}` (lines 386–389 of
`RLRP_0329.tex`), which switches at $|a| \le c$ rather than $|a| \le (1 + \beta)c$. -/
noncomputable def printedProxHuberScalar (β c a : ℝ) : ℝ :=
  if |a| ≤ c then a / (1 + β) else Real.softThreshold (c * β) a

/-- **Errata witness for the unnumbered display after `\eqref{z_update}` (lines 386–389)**:
at $c = 1, \beta = 1, a = 3/2$ (where $c < |a| \le (1 + \beta)c$), the formula printed in the
paper evaluates to $1/2$ with proximal objective $5/8$, strictly worse than the true proximal
minimizer $\mathrm{prox}_{\rho_1}(3/2) = 3/4$ (which achieves $9/16$). -/
theorem printed_proxHuber_not_minimizer_witness :
    printedProxHuberScalar 1 1 (3 / 2) = 1 / 2 ∧
      proxHuberScalar 1 1 (3 / 2) = 3 / 4 ∧
      huberFn 1 (3 / 4) + (3 / 4 - 3 / 2) ^ 2 / (2 * 1) <
        huberFn 1 (printedProxHuberScalar 1 1 (3 / 2)) +
          (printedProxHuberScalar 1 1 (3 / 2) - 3 / 2) ^ 2 / (2 * 1) := by
  have hp : printedProxHuberScalar 1 1 (3 / 2) = 1 / 2 := by
    simp only [printedProxHuberScalar]
    norm_num [Real.softThreshold_of_ge]
  have ht : proxHuberScalar 1 1 (3 / 2) = 3 / 4 := by
    rw [proxHuberScalar_of_abs_le (by norm_num)]
    norm_num
  refine ⟨hp, ht, ?_⟩
  rw [hp, huberFn_of_abs_le one_ne_zero (by norm_num),
    huberFn_of_abs_le one_ne_zero (by norm_num)]
  norm_num

end HuberConjugateAndProx

end Papers.arxiv_2603_27579
