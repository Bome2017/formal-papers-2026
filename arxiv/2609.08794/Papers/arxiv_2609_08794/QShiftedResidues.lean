module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Virginia Worf, "MA(1)
   processes with Laplace innovations conditioned to stay positive", arXiv:2609.08794v1,
   https://arxiv.org/abs/2609.08794v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08794.QTrigProps
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Shifted $q$-Trigonometric Functions, Analyticity, and Residues

Formalizes the shifted $q$-trigonometric functions $\sin_\theta(z, y)$ and $\cos_\theta(z, y)$,
their power series expansions, Corollary 2.14 (entireness for $\theta \ge 1$ and $y \le 0$),
Lemma 2.15 (meromorphic continuation and locally uniform convergence on $\mathbb{C} \setminus
Z_\theta$ for $0 < \theta < 1$), Lemma 2.16 (simple-pole bounds and residue relations at
$z_k^\pm$), and the $y \to +\infty$ limits of $\sin_\theta(z, -y)$ and $\cos_\theta(z, -y)$ from
`arXiv:2609.08794`.

## Main declarations

- `hasSum_qCos_of_lt_one`, `hasSum_qSin_of_lt_one`, `hasSum_qCos_of_one_le`,
  `hasSum_qSin_of_one_le`: power series expansions of $\cos_\theta$ and $\sin_\theta$.
- `qSinShift`, `qCosShift`: shifted $q$-trigonometric functions $\sin_\theta(z, y)$ and
  $\cos_\theta(z, y)$, with algebraic symmetries (`qSinShift_zero`, `qSinShift_one`,
  `qSinShift_neg`, `qSinShift_conj`, `qSinShift_real_im_zero`) and continuity in $y$.
- `hasSum_qSinShift_of_lt_one`, `hasSum_qCosShift_of_lt_one`, `qSinShift_of_lt_one_eq`,
  `qCosShift_of_lt_one_eq`: power series agreement for $0 < \theta < 1$ and
  $|z| < (1 - \theta)^{-1}$.
- `differentiable_qSinShift_of_one_le`, `differentiable_qCosShift_of_one_le`: Corollary 2.14.
- `meromorphicOn_qSinShift_of_lt_one`, `meromorphicOn_qCosShift_of_lt_one`,
  `analyticAt_qSinShift_of_notMem_qPoleSet`, `analyticAt_qCosShift_of_notMem_qPoleSet`,
  `tendstoLocallyUniformlyOn_qSinShift_of_lt_one`,
  `tendstoLocallyUniformlyOn_qCosShift_of_lt_one`: Lemma 2.15.
- `neg_one_le_meromorphicOrderAt_qSinShift`, `neg_one_le_meromorphicOrderAt_qCosShift`,
  `residue_qCos_qPolePos_ne_zero`, `residue_qCos_qPoleNeg_ne_zero`,
  `residue_qSin_qPolePos`, `residue_qSin_qPoleNeg`,
  `residue_qSinShift_qPolePos`, `residue_qSinShift_qPoleNeg`,
  `residue_comp_const_mul`: Lemma 2.16 and scaling of simple-pole residues.
- `tendsto_qSinShift_neg_atTop`, `tendsto_qCosShift_neg_atTop`: $y \to +\infty$ limits.

## Source correspondence

Section 1.1 (lines 152--162), Section 2.2 (lines 532--635: `\label{sine_and_cose_prelim}`,
`\label{sin_e_and_cos_e_prelim}`, `\label{residue_sin_cos_prelim}`), and Section 4.1
(lines 1619--1637) of `arXiv:2609.08794`.

-/

public section

namespace Papers.arxiv_2609_08794

open Filter Set Topology Complex

/-! ### Power series expansions of $\cos_\theta$ and $\sin_\theta$ -/

private lemma qFactorial_ofReal_eq (θ : ℝ) (n : ℕ) :
    QAnalogue.qFactorial (θ : ℂ) n = ((QAnalogue.qFactorial θ n : ℝ) : ℂ) :=
  (QAnalogue.map_qFactorial Complex.ofRealHom θ n).symm

private lemma norm_pow_div_qFactorial {θ : ℝ} (hθ : 0 ≤ θ) (z : ℂ) (n : ℕ) :
    ‖z ^ n / QAnalogue.qFactorial (θ : ℂ) n‖ = ‖z‖ ^ n / QAnalogue.qFactorial θ n := by
  rw [qFactorial_ofReal_eq, norm_div, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (QCalculus.qFactorial_pos hθ n).le]

private lemma summable_norm_qExp_of_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {z : ℂ}
    (hz : ‖z‖ < (1 - θ)⁻¹) :
    Summable fun n : ℕ ↦ ‖z‖ ^ n / QAnalogue.qFactorial θ n := by
  have hzR : ‖((‖z‖ : ℝ) : ℂ)‖ < (1 - θ)⁻¹ := by
    rwa [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
  have hsum := Complex.reCLM.hasSum (hasSum_qExp_of_lt_one hθ0 hθ1 hzR)
  refine hsum.summable.congr fun n ↦ ?_
  dsimp only [Function.comp_def, Complex.reCLM_apply]
  rw [qFactorial_ofReal_eq, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]

private lemma summable_norm_qExp_of_one_le {θ : ℝ} (hθ : 1 ≤ θ) (z : ℂ) :
    Summable fun n : ℕ ↦ ‖z‖ ^ n / QAnalogue.qFactorial θ n := by
  have hsum := Complex.reCLM.hasSum (hasSum_qExp_of_one_le hθ (‖z‖ : ℂ))
  refine hsum.summable.congr fun n ↦ ?_
  dsimp only [Function.comp_def, Complex.reCLM_apply]
  rw [qFactorial_ofReal_eq, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]

private lemma hasSum_qCos_of_hasSum_qExp {θ : ℝ} {z : ℂ}
    (h1 : HasSum (fun n : ℕ ↦ (I * z) ^ n / QAnalogue.qFactorial (θ : ℂ) n) (qExp θ (I * z)))
    (h2 : HasSum (fun n : ℕ ↦ (-I * z) ^ n / QAnalogue.qFactorial (θ : ℂ) n) (qExp θ (-I * z))) :
    HasSum (fun j : ℕ ↦ (-1 : ℂ) ^ j * z ^ (2 * j) / QAnalogue.qFactorial (θ : ℂ) (2 * j))
      (qCos θ z) := by
  let c : ℕ → ℂ := fun n ↦
    ((I * z) ^ n / QAnalogue.qFactorial (θ : ℂ) n +
      (-I * z) ^ n / QAnalogue.qFactorial (θ : ℂ) n) / 2
  have hc : HasSum c (qCos θ z) := by rw [qCos_def]; exact (h1.add h2).div_const 2
  have hceven : ∀ j : ℕ,
      c (2 * j) = (-1 : ℂ) ^ j * z ^ (2 * j) / QAnalogue.qFactorial (θ : ℂ) (2 * j) := fun j ↦ by
    dsimp only [c]
    rw [mul_pow, mul_pow, pow_mul I 2 j, pow_mul (-I) 2 j, neg_sq, Complex.I_sq]; ring
  have hcodd : ∀ j : ℕ, c (2 * j + 1) = 0 := fun j ↦ by
    dsimp only [c]
    rw [pow_succ, pow_succ, mul_pow, mul_pow, pow_mul I 2 j, pow_mul (-I) 2 j, neg_sq,
      Complex.I_sq]; ring
  have he_sum : Summable fun j : ℕ ↦ c (2 * j) :=
    hc.summable.comp_injective (mul_right_injective₀ two_ne_zero)
  have ho_has : HasSum (fun j : ℕ ↦ c (2 * j + 1)) 0 := by
    simpa only [hcodd] using (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℂ)) 0)
  have hsplit : HasSum c (∑' j : ℕ, c (2 * j)) := by
    simpa only [add_zero] using he_sum.hasSum.even_add_odd ho_has
  exact ((hsplit.unique hc) ▸ he_sum.hasSum).congr_fun fun j ↦ (hceven j).symm

private lemma hasSum_qSin_of_hasSum_qExp {θ : ℝ} {z : ℂ}
    (h1 : HasSum (fun n : ℕ ↦ (I * z) ^ n / QAnalogue.qFactorial (θ : ℂ) n) (qExp θ (I * z)))
    (h2 : HasSum (fun n : ℕ ↦ (-I * z) ^ n / QAnalogue.qFactorial (θ : ℂ) n) (qExp θ (-I * z))) :
    HasSum
      (fun j : ℕ ↦ (-1 : ℂ) ^ j * z ^ (2 * j + 1) / QAnalogue.qFactorial (θ : ℂ) (2 * j + 1))
      (qSin θ z) := by
  let c : ℕ → ℂ := fun n ↦
    ((I * z) ^ n / QAnalogue.qFactorial (θ : ℂ) n -
      (-I * z) ^ n / QAnalogue.qFactorial (θ : ℂ) n) / (2 * I)
  have hc : HasSum c (qSin θ z) := by rw [qSin_def]; exact (h1.sub h2).div_const (2 * I)
  have hceven : ∀ j : ℕ, c (2 * j) = 0 := fun j ↦ by
    dsimp only [c]
    rw [mul_pow, mul_pow, pow_mul I 2 j, pow_mul (-I) 2 j, neg_sq, Complex.I_sq]; ring
  have hcodd : ∀ j : ℕ,
      c (2 * j + 1) =
        (-1 : ℂ) ^ j * z ^ (2 * j + 1) / QAnalogue.qFactorial (θ : ℂ) (2 * j + 1) := fun j ↦ by
    have hnum : (I * z) ^ (2 * j + 1) - (-I * z) ^ (2 * j + 1) =
        (2 * I) * ((-1 : ℂ) ^ j * z ^ (2 * j + 1)) := by
      rw [pow_succ, pow_succ, mul_pow, mul_pow, pow_mul I 2 j, pow_mul (-I) 2 j, neg_sq,
        Complex.I_sq]; ring
    dsimp only [c]
    rw [div_sub_div_same, hnum, div_div, mul_comm (QAnalogue.qFactorial _ _), ← div_div,
      mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
  have ho_sum : Summable fun j : ℕ ↦ c (2 * j + 1) :=
    hc.summable.comp_injective fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega
  have he_has : HasSum (fun j : ℕ ↦ c (2 * j)) 0 := by
    simpa only [hceven] using (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℂ)) 0)
  have hsplit : HasSum c (∑' j : ℕ, c (2 * j + 1)) := by
    simpa only [zero_add] using he_has.even_add_odd ho_sum.hasSum
  exact ((hsplit.unique hc) ▸ ho_sum.hasSum).congr_fun fun j ↦ (hcodd j).symm

/-- Power series expansion of $\cos_\theta(z)$ for $0 < \theta < 1$ and $|z| < (1 - \theta)^{-1}$.
-/
theorem hasSum_qCos_of_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {z : ℂ}
    (hz : ‖z‖ < (1 - θ)⁻¹) :
    HasSum (fun j : ℕ ↦ (-1 : ℂ) ^ j * z ^ (2 * j) / QAnalogue.qFactorial (θ : ℂ) (2 * j))
      (qCos θ z) :=
  hasSum_qCos_of_hasSum_qExp
    (hasSum_qExp_of_lt_one hθ0 hθ1 (by simpa [norm_mul, Complex.norm_I] using hz))
    (hasSum_qExp_of_lt_one hθ0 hθ1 (by simpa [norm_mul, Complex.norm_I] using hz))

/-- Power series expansion of $\sin_\theta(z)$ for $0 < \theta < 1$ and $|z| < (1 - \theta)^{-1}$.
-/
theorem hasSum_qSin_of_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {z : ℂ}
    (hz : ‖z‖ < (1 - θ)⁻¹) :
    HasSum
      (fun j : ℕ ↦ (-1 : ℂ) ^ j * z ^ (2 * j + 1) / QAnalogue.qFactorial (θ : ℂ) (2 * j + 1))
      (qSin θ z) :=
  hasSum_qSin_of_hasSum_qExp
    (hasSum_qExp_of_lt_one hθ0 hθ1 (by simpa [norm_mul, Complex.norm_I] using hz))
    (hasSum_qExp_of_lt_one hθ0 hθ1 (by simpa [norm_mul, Complex.norm_I] using hz))

/-- Power series expansion of $\cos_\theta(z)$ for $\theta \ge 1$ on all of $\mathbb{C}$. -/
theorem hasSum_qCos_of_one_le {θ : ℝ} (hθ : 1 ≤ θ) (z : ℂ) :
    HasSum (fun j : ℕ ↦ (-1 : ℂ) ^ j * z ^ (2 * j) / QAnalogue.qFactorial (θ : ℂ) (2 * j))
      (qCos θ z) :=
  hasSum_qCos_of_hasSum_qExp (hasSum_qExp_of_one_le hθ _) (hasSum_qExp_of_one_le hθ _)

/-- Power series expansion of $\sin_\theta(z)$ for $\theta \ge 1$ on all of $\mathbb{C}$. -/
theorem hasSum_qSin_of_one_le {θ : ℝ} (hθ : 1 ≤ θ) (z : ℂ) :
    HasSum
      (fun j : ℕ ↦ (-1 : ℂ) ^ j * z ^ (2 * j + 1) / QAnalogue.qFactorial (θ : ℂ) (2 * j + 1))
      (qSin θ z) :=
  hasSum_qSin_of_hasSum_qExp (hasSum_qExp_of_one_le hθ _) (hasSum_qExp_of_one_le hθ _)

/-! ### Shifted $q$-trigonometric functions $\sin_\theta(z, y)$ and $\cos_\theta(z, y)$ -/

/-- The shifted $q$-sine function $\sin_\theta(z, y)$, given by its meromorphic continuation
series for $\theta < 1$, its continuous extension $\sin(z e^y)$ for $\theta = 1$, and its defining
power series for $\theta > 1$ (convergent for $y \le 0$). -/
noncomputable def qSinShift (θ : ℝ) (z : ℂ) (y : ℝ) : ℂ :=
  if θ < 1 then
    (Real.exp (θ * y / (1 - θ)) : ℂ) *
      ∑' m : ℕ, ((-(θ * y / (1 - θ)) : ℝ) : ℂ) ^ m / (m.factorial : ℂ) *
        qSin θ ((θ : ℂ) ^ m * z)
  else if θ = 1 then
    Complex.sin (z * (Real.exp y : ℂ))
  else
    ∑' j : ℕ, (-1 : ℂ) ^ j * z ^ (2 * j + 1) / QAnalogue.qFactorial (θ : ℂ) (2 * j + 1) *
      (Real.exp (θ * (1 - θ ^ (2 * j + 1)) / (1 - θ) * y) : ℂ)

/-- The shifted $q$-cosine function $\cos_\theta(z, y)$, given by its meromorphic continuation
series for $\theta < 1$, its continuous extension $\cos(z e^y)$ for $\theta = 1$, and its
defining power series for $\theta > 1$ (convergent for $y \le 0$). -/
noncomputable def qCosShift (θ : ℝ) (z : ℂ) (y : ℝ) : ℂ :=
  if θ < 1 then
    (Real.exp (θ * y / (1 - θ)) : ℂ) *
      ∑' m : ℕ, ((-(θ * y / (1 - θ)) : ℝ) : ℂ) ^ m / (m.factorial : ℂ) *
        qCos θ ((θ : ℂ) ^ m * z)
  else if θ = 1 then
    Complex.cos (z * (Real.exp y : ℂ))
  else
    ∑' j : ℕ, (-1 : ℂ) ^ j * z ^ (2 * j) / QAnalogue.qFactorial (θ : ℂ) (2 * j) *
      (Real.exp (θ * (1 - θ ^ (2 * j)) / (1 - θ) * y) : ℂ)

lemma qSinShift_def (θ : ℝ) (z : ℂ) (y : ℝ) :
    qSinShift θ z y =
      if θ < 1 then
        (Real.exp (θ * y / (1 - θ)) : ℂ) *
          ∑' m : ℕ, ((-(θ * y / (1 - θ)) : ℝ) : ℂ) ^ m / (m.factorial : ℂ) *
            qSin θ ((θ : ℂ) ^ m * z)
      else if θ = 1 then
        Complex.sin (z * (Real.exp y : ℂ))
      else
        ∑' j : ℕ, (-1 : ℂ) ^ j * z ^ (2 * j + 1) / QAnalogue.qFactorial (θ : ℂ) (2 * j + 1) *
          (Real.exp (θ * (1 - θ ^ (2 * j + 1)) / (1 - θ) * y) : ℂ) := by
  unfold qSinShift; rfl

lemma qCosShift_def (θ : ℝ) (z : ℂ) (y : ℝ) :
    qCosShift θ z y =
      if θ < 1 then
        (Real.exp (θ * y / (1 - θ)) : ℂ) *
          ∑' m : ℕ, ((-(θ * y / (1 - θ)) : ℝ) : ℂ) ^ m / (m.factorial : ℂ) *
            qCos θ ((θ : ℂ) ^ m * z)
      else if θ = 1 then
        Complex.cos (z * (Real.exp y : ℂ))
      else
        ∑' j : ℕ, (-1 : ℂ) ^ j * z ^ (2 * j) / QAnalogue.qFactorial (θ : ℂ) (2 * j) *
          (Real.exp (θ * (1 - θ ^ (2 * j)) / (1 - θ) * y) : ℂ) := by
  unfold qCosShift; rfl

lemma qSinShift_of_lt_one {θ : ℝ} (hθ : θ < 1) (z : ℂ) (y : ℝ) :
    qSinShift θ z y =
      (Real.exp (θ * y / (1 - θ)) : ℂ) *
        ∑' m : ℕ, ((-(θ * y / (1 - θ)) : ℝ) : ℂ) ^ m / (m.factorial : ℂ) *
          qSin θ ((θ : ℂ) ^ m * z) := by
  rw [qSinShift_def, ite_eq_left_iff.mpr fun h ↦ absurd hθ h]

lemma qCosShift_of_lt_one {θ : ℝ} (hθ : θ < 1) (z : ℂ) (y : ℝ) :
    qCosShift θ z y =
      (Real.exp (θ * y / (1 - θ)) : ℂ) *
        ∑' m : ℕ, ((-(θ * y / (1 - θ)) : ℝ) : ℂ) ^ m / (m.factorial : ℂ) *
          qCos θ ((θ : ℂ) ^ m * z) := by
  rw [qCosShift_def, ite_eq_left_iff.mpr fun h ↦ absurd hθ h]

lemma qSinShift_of_gt_one {θ : ℝ} (hθ : 1 < θ) (z : ℂ) (y : ℝ) :
    qSinShift θ z y =
      ∑' j : ℕ, (-1 : ℂ) ^ j * z ^ (2 * j + 1) / QAnalogue.qFactorial (θ : ℂ) (2 * j + 1) *
        (Real.exp (θ * (1 - θ ^ (2 * j + 1)) / (1 - θ) * y) : ℂ) := by
  rw [qSinShift_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hθ.le),
    ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hθ)]

lemma qCosShift_of_gt_one {θ : ℝ} (hθ : 1 < θ) (z : ℂ) (y : ℝ) :
    qCosShift θ z y =
      ∑' j : ℕ, (-1 : ℂ) ^ j * z ^ (2 * j) / QAnalogue.qFactorial (θ : ℂ) (2 * j) *
        (Real.exp (θ * (1 - θ ^ (2 * j)) / (1 - θ) * y) : ℂ) := by
  rw [qCosShift_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hθ.le),
    ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hθ)]

@[simp]
lemma qSinShift_one (z : ℂ) (y : ℝ) : qSinShift 1 z y = Complex.sin (z * (Real.exp y : ℂ)) := by
  simp [qSinShift_def]

@[simp]
lemma qCosShift_one (z : ℂ) (y : ℝ) : qCosShift 1 z y = Complex.cos (z * (Real.exp y : ℂ)) := by
  simp [qCosShift_def]

@[simp]
lemma qSinShift_zero (θ : ℝ) (z : ℂ) : qSinShift θ z 0 = qSin θ z := by
  rcases lt_trichotomy θ 1 with hlt | rfl | hgt
  · rw [qSinShift_of_lt_one hlt]
    simp only [mul_zero, zero_div, Real.exp_zero, Complex.ofReal_one, one_mul, neg_zero,
      Complex.ofReal_zero]
    rw [show (fun m : ℕ ↦ (0 : ℂ) ^ m / (m.factorial : ℂ) * qSin θ ((θ : ℂ) ^ m * z)) =
        fun m : ℕ ↦ if m = 0 then qSin θ z else 0 from funext fun m ↦ by
      cases m <;> simp, tsum_ite_eq]
  · simp
  · rw [qSinShift_of_gt_one hgt]
    simp only [mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one]
    exact (hasSum_qSin_of_one_le hgt.le z).tsum_eq

@[simp]
lemma qCosShift_zero (θ : ℝ) (z : ℂ) : qCosShift θ z 0 = qCos θ z := by
  rcases lt_trichotomy θ 1 with hlt | rfl | hgt
  · rw [qCosShift_of_lt_one hlt]
    simp only [mul_zero, zero_div, Real.exp_zero, Complex.ofReal_one, one_mul, neg_zero,
      Complex.ofReal_zero]
    rw [show (fun m : ℕ ↦ (0 : ℂ) ^ m / (m.factorial : ℂ) * qCos θ ((θ : ℂ) ^ m * z)) =
        fun m : ℕ ↦ if m = 0 then qCos θ z else 0 from funext fun m ↦ by
      cases m <;> simp, tsum_ite_eq]
  · simp
  · rw [qCosShift_of_gt_one hgt]
    simp only [mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one]
    exact (hasSum_qCos_of_one_le hgt.le z).tsum_eq

@[simp]
lemma qSinShift_neg (θ : ℝ) (z : ℂ) (y : ℝ) : qSinShift θ (-z) y = -qSinShift θ z y := by
  rcases lt_trichotomy θ 1 with hlt | rfl | hgt
  · rw [qSinShift_of_lt_one hlt, qSinShift_of_lt_one hlt, ← mul_neg]
    congr 1; rw [← tsum_neg]
    refine tsum_congr fun m ↦ by rw [mul_neg, qSin_neg, mul_neg]
  · simp [Complex.sin_neg]
  · rw [qSinShift_of_gt_one hgt, qSinShift_of_gt_one hgt, ← tsum_neg]
    refine tsum_congr fun j ↦ ?_
    rw [pow_succ (-z), neg_pow z (2 * j), pow_mul (-1 : ℂ) 2 j, neg_one_sq, one_pow,
      one_mul, pow_succ z]
    ring

@[simp]
lemma qCosShift_neg (θ : ℝ) (z : ℂ) (y : ℝ) : qCosShift θ (-z) y = qCosShift θ z y := by
  rcases lt_trichotomy θ 1 with hlt | rfl | hgt
  · rw [qCosShift_of_lt_one hlt, qCosShift_of_lt_one hlt]
    congr 1; refine tsum_congr fun m ↦ by rw [mul_neg, qCos_neg]
  · simp [Complex.cos_neg]
  · rw [qCosShift_of_gt_one hgt, qCosShift_of_gt_one hgt]
    refine tsum_congr fun j ↦ ?_
    rw [neg_pow z (2 * j), pow_mul (-1 : ℂ) 2 j, neg_one_sq, one_pow, one_mul]

@[simp]
lemma qSinShift_eval_zero (θ : ℝ) (y : ℝ) : qSinShift θ 0 y = 0 := by
  rcases lt_trichotomy θ 1 with hlt | rfl | hgt
  · rw [qSinShift_of_lt_one hlt]; simp
  · simp
  · rw [qSinShift_of_gt_one hgt]; simp

@[simp]
lemma qCosShift_eval_zero (θ : ℝ) (y : ℝ) : qCosShift θ 0 y = 1 := by
  rcases lt_trichotomy θ 1 with hlt | rfl | hgt
  · rw [qCosShift_of_lt_one hlt]
    simp only [mul_zero, qCos_zero, mul_one]
    have hsum := NormedSpace.expSeries_div_hasSum_exp (((-(θ * y / (1 - θ)) : ℝ) : ℂ))
    rw [← Complex.exp_eq_exp_ℂ] at hsum
    rw [hsum.tsum_eq, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  · simp
  · rw [qCosShift_of_gt_one hgt]
    rw [show (fun j : ℕ ↦ (-1 : ℂ) ^ j * (0 : ℂ) ^ (2 * j) /
        QAnalogue.qFactorial (θ : ℂ) (2 * j) *
        (Real.exp (θ * (1 - θ ^ (2 * j)) / (1 - θ) * y) : ℂ)) =
        fun j : ℕ ↦ if j = 0 then (1 : ℂ) else 0 from
      funext fun j ↦ by cases j <;> simp [Nat.mul_succ], tsum_ite_eq]

/-- Conjugation equivariance $\overline{\sin_\theta(z, y)} = \sin_\theta(\bar z, y)$ for
$\theta > 0$. -/
lemma qSinShift_conj {θ : ℝ} (hθ : 0 < θ) (z : ℂ) (y : ℝ) :
    star (qSinShift θ z y) = qSinShift θ (star z) y := by
  change (starRingEnd ℂ) (qSinShift θ z y) = qSinShift θ ((starRingEnd ℂ) z) y
  rcases lt_trichotomy θ 1 with hlt | rfl | hgt
  · rw [qSinShift_of_lt_one hlt, qSinShift_of_lt_one hlt, map_mul, Complex.conj_ofReal,
      Complex.conj_tsum]
    congr 1; refine tsum_congr fun m ↦ ?_
    rw [map_mul, map_div₀, map_pow, Complex.conj_ofReal, Complex.conj_natCast,
      show (starRingEnd ℂ) (qSin θ ((θ : ℂ) ^ m * z)) =
        qSin θ ((θ : ℂ) ^ m * (starRingEnd ℂ) z) by
        simpa [map_mul, map_pow, Complex.conj_ofReal] using qSin_conj hθ ((θ : ℂ) ^ m * z)]
  · simp only [qSinShift_one, ← Complex.sin_conj, map_mul, Complex.conj_ofReal]
  · rw [qSinShift_of_gt_one hgt, qSinShift_of_gt_one hgt, Complex.conj_tsum]
    refine tsum_congr fun j ↦ ?_
    simp only [map_mul, map_div₀, map_pow, map_neg, map_one, Complex.conj_ofReal,
      qFactorial_ofReal_eq]

/-- Conjugation equivariance $\overline{\cos_\theta(z, y)} = \cos_\theta(\bar z, y)$ for
$\theta > 0$. -/
lemma qCosShift_conj {θ : ℝ} (hθ : 0 < θ) (z : ℂ) (y : ℝ) :
    star (qCosShift θ z y) = qCosShift θ (star z) y := by
  change (starRingEnd ℂ) (qCosShift θ z y) = qCosShift θ ((starRingEnd ℂ) z) y
  rcases lt_trichotomy θ 1 with hlt | rfl | hgt
  · rw [qCosShift_of_lt_one hlt, qCosShift_of_lt_one hlt, map_mul, Complex.conj_ofReal,
      Complex.conj_tsum]
    congr 1; refine tsum_congr fun m ↦ ?_
    rw [map_mul, map_div₀, map_pow, Complex.conj_ofReal, Complex.conj_natCast,
      show (starRingEnd ℂ) (qCos θ ((θ : ℂ) ^ m * z)) =
        qCos θ ((θ : ℂ) ^ m * (starRingEnd ℂ) z) by
        simpa [map_mul, map_pow, Complex.conj_ofReal] using qCos_conj hθ ((θ : ℂ) ^ m * z)]
  · simp only [qCosShift_one, ← Complex.cos_conj, map_mul, Complex.conj_ofReal]
  · rw [qCosShift_of_gt_one hgt, qCosShift_of_gt_one hgt, Complex.conj_tsum]
    refine tsum_congr fun j ↦ ?_
    simp only [map_mul, map_div₀, map_pow, map_neg, map_one, Complex.conj_ofReal,
      qFactorial_ofReal_eq]

/-- On the real axis, $\sin_\theta(x, y)$ is real-valued for $\theta > 0$. -/
lemma qSinShift_real_im_zero {θ : ℝ} (hθ : 0 < θ) (x y : ℝ) :
    (qSinShift θ (x : ℂ) y).im = 0 := by
  have h := qSinShift_conj hθ (x : ℂ) y
  simp only [Complex.star_def, Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h

/-- On the real axis, $\cos_\theta(x, y)$ is real-valued for $\theta > 0$. -/
lemma qCosShift_real_im_zero {θ : ℝ} (hθ : 0 < θ) (x y : ℝ) :
    (qCosShift θ (x : ℂ) y).im = 0 := by
  have h := qCosShift_conj hθ (x : ℂ) y
  simp only [Complex.star_def, Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h

/-! ### Uniform bounds, summability, and continuity in $y$ -/

private noncomputable def shiftSeries (θ : ℝ) (f : ℂ → ℂ) (z : ℂ) (y : ℝ) : ℂ :=
  (Real.exp (θ * y / (1 - θ)) : ℂ) *
    ∑' m : ℕ, ((-(θ * y / (1 - θ)) : ℝ) : ℂ) ^ m / (m.factorial : ℂ) * f ((θ : ℂ) ^ m * z)

private lemma qSinShift_eq_shiftSeries {θ : ℝ} (hθ : θ < 1) (y : ℝ) :
    (fun z : ℂ ↦ qSinShift θ z y) = fun z ↦ shiftSeries θ (qSin θ) z y :=
  funext fun z ↦ qSinShift_of_lt_one hθ z y

private lemma qCosShift_eq_shiftSeries {θ : ℝ} (hθ : θ < 1) (y : ℝ) :
    (fun z : ℂ ↦ qCosShift θ z y) = fun z ↦ shiftSeries θ (qCos θ) z y :=
  funext fun z ↦ qCosShift_of_lt_one hθ z y

private lemma qExp_norm_le_of_norm_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {R : ℝ}
    (hR : R < (1 - θ)⁻¹) {w : ℂ} (hw : ‖w‖ ≤ R) :
    ‖qExp θ w‖ ≤ (qExp θ (R : ℂ)).re := by
  have hR_norm : ‖(R : ℂ)‖ < (1 - θ)⁻¹ := by
    rwa [Complex.norm_real, Real.norm_of_nonneg ((norm_nonneg w).trans hw)]
  have hsum_w := hasSum_qExp_of_lt_one hθ0 hθ1 (hw.trans_lt hR)
  have hsum_R : HasSum (fun n : ℕ ↦ R ^ n / QAnalogue.qFactorial θ n) (qExp θ (R : ℂ)).re := by
    have h := Complex.reCLM.hasSum (hasSum_qExp_of_lt_one hθ0 hθ1 hR_norm)
    refine h.congr_fun fun n ↦ ?_
    dsimp only [Function.comp_def, Complex.reCLM_apply]
    rw [qFactorial_ofReal_eq, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
  refine hsum_w.norm_le_of_bounded hsum_R fun n ↦ ?_
  rw [norm_pow_div_qFactorial hθ0.le]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw n)
    (QCalculus.qFactorial_pos hθ0.le n).le

private lemma notMem_qPoleSet_of_norm_le_half {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {w : ℂ}
    (hw : ‖w‖ ≤ (2 * (1 - θ))⁻¹) : w ∉ qPoleSet θ :=
  notMem_qPoleSet_of_norm_lt hθ0 hθ1
    (hw.trans_lt (inv_strictAnti₀ (by positivity) (by linarith [sub_pos.mpr hθ1])))

private lemma qSin_norm_le_of_norm_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {w : ℂ}
    (hw : ‖w‖ ≤ (2 * (1 - θ))⁻¹) :
    ‖qSin θ w‖ ≤ (qExp θ (((2 * (1 - θ))⁻¹ : ℝ) : ℂ)).re := by
  have hh : (2 * (1 - θ))⁻¹ < (1 - θ)⁻¹ :=
    inv_strictAnti₀ (by positivity) (by linarith [sub_pos.mpr hθ1])
  have h1 := qExp_norm_le_of_norm_le hθ0 hθ1 hh (w := I * w) (by simpa [Complex.norm_I] using hw)
  have h2 := qExp_norm_le_of_norm_le hθ0 hθ1 hh (w := -I * w) (by simpa [Complex.norm_I] using hw)
  rw [qSin_def, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  exact (div_le_div_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans (by linarith)

private lemma qCos_norm_le_of_norm_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {w : ℂ}
    (hw : ‖w‖ ≤ (2 * (1 - θ))⁻¹) :
    ‖qCos θ w‖ ≤ (qExp θ (((2 * (1 - θ))⁻¹ : ℝ) : ℂ)).re := by
  have hh : (2 * (1 - θ))⁻¹ < (1 - θ)⁻¹ :=
    inv_strictAnti₀ (by positivity) (by linarith [sub_pos.mpr hθ1])
  have h1 := qExp_norm_le_of_norm_le hθ0 hθ1 hh (w := I * w) (by simpa [Complex.norm_I] using hw)
  have h2 := qExp_norm_le_of_norm_le hθ0 hθ1 hh (w := -I * w) (by simpa [Complex.norm_I] using hw)
  rw [qCos_def, norm_div, Complex.norm_ofNat]
  exact (div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)).trans (by linarith)

private lemma analyticAt_qSin_of_norm_le_half {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {w : ℂ}
    (hw : ‖w‖ ≤ (2 * (1 - θ))⁻¹) : AnalyticAt ℂ (qSin θ) w :=
  analyticAt_qSin_of_notMem_qPoleSet hθ0 hθ1 (notMem_qPoleSet_of_norm_le_half hθ0 hθ1 hw)

private lemma analyticAt_qCos_of_norm_le_half {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {w : ℂ}
    (hw : ‖w‖ ≤ (2 * (1 - θ))⁻¹) : AnalyticAt ℂ (qCos θ) w :=
  analyticAt_qCos_of_notMem_qPoleSet hθ0 hθ1 (notMem_qPoleSet_of_norm_le_half hθ0 hθ1 hw)

private lemma exists_nat_pow_mul_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (A B : ℝ) (hB : 0 < B) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, θ ^ m * A ≤ B := by
  rcases le_or_gt A 0 with hA | hA
  · exact ⟨0, fun m _ ↦ (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hθ0.le m) hA).trans hB.le⟩
  · have htend : Tendsto (fun m : ℕ ↦ θ ^ m * A) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).mul_const A
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hB))
    exact ⟨m₀, fun m hm ↦ (hm₀ m hm).le⟩

private lemma summable_shiftSeries_of_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {f : ℂ → ℂ}
    {C : ℝ} (hf_le : ∀ w : ℂ, ‖w‖ ≤ (2 * (1 - θ))⁻¹ → ‖f w‖ ≤ C) (z : ℂ) (y : ℝ) :
    Summable fun m : ℕ ↦
      ((-(θ * y / (1 - θ)) : ℝ) : ℂ) ^ m / (m.factorial : ℂ) * f ((θ : ℂ) ^ m * z) := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_pow_mul_le hθ0 hθ1 ‖z‖ (2 * (1 - θ))⁻¹
    (inv_pos.mpr (mul_pos two_pos (sub_pos.mpr hθ1)))
  let B : ℝ := |θ * y / (1 - θ)|
  refine Summable.of_norm_bounded_eventually_nat ((Real.summable_pow_div_factorial B).mul_right C)
    (eventually_atTop.mpr ⟨m₀, fun m hm ↦ ?_⟩)
  have hw : ‖(θ : ℂ) ^ m * z‖ ≤ (2 * (1 - θ))⁻¹ := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hθ0.le]
    exact hm₀ m hm
  rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
    abs_neg]
  exact mul_le_mul_of_nonneg_left (hf_le _ hw)
    (div_nonneg (pow_nonneg (abs_nonneg _) m) (Nat.cast_nonneg _))

private lemma one_sub_pow_div_one_sub_nonneg {θ : ℝ} (hθ : 1 < θ) (k : ℕ) :
    0 ≤ θ * (1 - θ ^ k) / (1 - θ) := by
  rw [mul_div_assoc]
  exact mul_nonneg (by linarith)
    (div_nonneg_of_nonpos (sub_nonpos.mpr (one_le_pow₀ hθ.le)) (sub_neg.mpr hθ).le)

private lemma one_sub_pow_div_one_sub_pos {θ : ℝ} (hθ : 1 < θ) {k : ℕ} (hk : 1 ≤ k) :
    0 < θ * (1 - θ ^ k) / (1 - θ) := by
  rw [mul_div_assoc]
  exact mul_pos (by linarith)
    (div_pos_of_neg_of_neg (sub_neg.mpr (one_lt_pow₀ hθ (by omega))) (sub_neg.mpr hθ))

private lemma norm_gt_one_shift_term_le {θ : ℝ} (hθ : 1 < θ) {y : ℝ} (hy : y ≤ 0) (z : ℂ)
    (j k : ℕ) :
    ‖(-1 : ℂ) ^ j * z ^ k / QAnalogue.qFactorial (θ : ℂ) k *
        (Real.exp (θ * (1 - θ ^ k) / (1 - θ) * y) : ℂ)‖ ≤
      ‖z‖ ^ k / QAnalogue.qFactorial θ k := by
  have hθ0 : 0 ≤ θ := by linarith
  have hexp_le : ‖(Real.exp (θ * (1 - θ ^ k) / (1 - θ) * y) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (one_sub_pow_div_one_sub_nonneg hθ k) hy)
  rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    qFactorial_ofReal_eq, Complex.norm_real,
    Real.norm_of_nonneg (QCalculus.qFactorial_pos hθ0 k).le]
  exact mul_le_of_le_one_right
    (div_nonneg (pow_nonneg (norm_nonneg z) k) (QCalculus.qFactorial_pos hθ0 k).le) hexp_le

private lemma continuous_shiftSeries_snd {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {f : ℂ → ℂ}
    {M : ℝ} (hf_le : ∀ w : ℂ, ‖w‖ ≤ (2 * (1 - θ))⁻¹ → ‖f w‖ ≤ M) (z : ℂ) :
    Continuous fun y : ℝ ↦ shiftSeries θ f z y := by
  refine (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const _))).mul ?_
  obtain ⟨m₀, hm₀⟩ := exists_nat_pow_mul_le hθ0 hθ1 ‖z‖ (2 * (1 - θ))⁻¹
    (inv_pos.mpr (mul_pos two_pos (sub_pos.mpr hθ1)))
  let C : ℝ := max M (∑ m ∈ Finset.range m₀, ‖f ((θ : ℂ) ^ m * z)‖)
  have hbound : ∀ m : ℕ, ‖f ((θ : ℂ) ^ m * z)‖ ≤ C := fun m ↦ by
    rcases lt_or_ge m m₀ with hlt | hge
    · exact (Finset.single_le_sum (f := fun k ↦ ‖f ((θ : ℂ) ^ k * z)‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hlt)).trans (le_max_right _ _)
    · have hw : ‖(θ : ℂ) ^ m * z‖ ≤ (2 * (1 - θ))⁻¹ := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hθ0.le]
        exact hm₀ m hge
      exact (hf_le _ hw).trans (le_max_left _ _)
  refine continuous_iff_continuousAt.mpr fun y₀ ↦ ?_
  let R : ℝ := |y₀| + 1
  have hmem : Set.Ioo (-R) R ∈ 𝓝 y₀ :=
    IsOpen.mem_nhds isOpen_Ioo ⟨by linarith [neg_abs_le y₀], by linarith [le_abs_self y₀]⟩
  let B : ℝ := θ * R / (1 - θ)
  have hcontOn : ContinuousOn
      (fun y : ℝ ↦ ∑' m : ℕ,
        ((-(θ * y / (1 - θ)) : ℝ) : ℂ) ^ m / (m.factorial : ℂ) * f ((θ : ℂ) ^ m * z))
      (Set.Icc (-R) R) := by
    refine continuousOn_tsum (fun m ↦ ?_)
      ((Real.summable_pow_div_factorial B).mul_right C) fun m y hy ↦ ?_
    · exact ((((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).div_const
        _).neg).pow m).div_const _).mul_const _).continuousOn
    · rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_natCast,
        Real.norm_eq_abs, abs_neg]
      have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
      have hrate : |θ * y / (1 - θ)| ≤ B := by
        rw [abs_div, abs_mul, abs_of_pos hθ0, abs_of_pos h1θ]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_le.mpr hy) hθ0.le) h1θ.le
      exact mul_le_mul
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hrate m) (Nat.cast_nonneg _))
        (hbound m) (norm_nonneg _) (by positivity)
  exact (hcontOn.mono Ioo_subset_Icc_self).continuousAt hmem

private lemma continuousOn_tsum_shift_of_gt_one {θ : ℝ} (hθ : 1 < θ) (z : ℂ) (k : ℕ → ℕ)
    (hk : Function.Injective k) :
    ContinuousOn
      (fun y : ℝ ↦ ∑' j : ℕ, (-1 : ℂ) ^ j * z ^ (k j) / QAnalogue.qFactorial (θ : ℂ) (k j) *
        (Real.exp (θ * (1 - θ ^ (k j)) / (1 - θ) * y) : ℂ))
      (Set.Iic 0) := by
  have hsumm : Summable fun j : ℕ ↦ ‖z‖ ^ (k j) / QAnalogue.qFactorial θ (k j) :=
    (summable_norm_qExp_of_one_le hθ.le z).comp_injective hk
  refine continuousOn_tsum (fun j ↦ ?_) hsumm
    fun j y hy ↦ norm_gt_one_shift_term_le hθ hy z j (k j)
  exact (continuous_const.mul (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn

/-- Continuity in `y` for fixed `z : ℂ` when `0 < θ ≤ 1`. -/
theorem continuous_qSinShift_snd {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (z : ℂ) :
    Continuous fun y : ℝ ↦ qSinShift θ z y := by
  rcases eq_or_lt_of_le hθ1 with rfl | hlt
  · simp only [qSinShift_one]
    exact Complex.continuous_sin.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_exp))
  · simpa only [qSinShift_of_lt_one hlt, shiftSeries] using
      continuous_shiftSeries_snd hθ0 hlt (fun _ hw ↦ qSin_norm_le_of_norm_le hθ0 hlt hw) z

/-- Continuity in `y` for fixed `z : ℂ` when `0 < θ ≤ 1`. -/
theorem continuous_qCosShift_snd {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (z : ℂ) :
    Continuous fun y : ℝ ↦ qCosShift θ z y := by
  rcases eq_or_lt_of_le hθ1 with rfl | hlt
  · simp only [qCosShift_one]
    exact Complex.continuous_cos.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_exp))
  · simpa only [qCosShift_of_lt_one hlt, shiftSeries] using
      continuous_shiftSeries_snd hθ0 hlt (fun _ hw ↦ qCos_norm_le_of_norm_le hθ0 hlt hw) z

/-- Continuity in `y` on `(-∞, 0]` for fixed `z : ℂ` and all `θ > 0`. -/
theorem continuousOn_qSinShift_snd {θ : ℝ} (hθ0 : 0 < θ) (z : ℂ) :
    ContinuousOn (fun y : ℝ ↦ qSinShift θ z y) (Set.Iic 0) := by
  rcases le_or_gt θ 1 with hle | hgt
  · exact (continuous_qSinShift_snd hθ0 hle z).continuousOn
  · simpa only [show (fun y : ℝ ↦ qSinShift θ z y) = _ from
        funext (qSinShift_of_gt_one hgt z)] using
      continuousOn_tsum_shift_of_gt_one hgt z (fun j ↦ 2 * j + 1)
        fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega

/-- Continuity in `y` on `(-∞, 0]` for fixed `z : ℂ` and all `θ > 0`. -/
theorem continuousOn_qCosShift_snd {θ : ℝ} (hθ0 : 0 < θ) (z : ℂ) :
    ContinuousOn (fun y : ℝ ↦ qCosShift θ z y) (Set.Iic 0) := by
  rcases le_or_gt θ 1 with hle | hgt
  · exact (continuous_qCosShift_snd hθ0 hle z).continuousOn
  · simpa only [show (fun y : ℝ ↦ qCosShift θ z y) = _ from
        funext (qCosShift_of_gt_one hgt z)] using
      continuousOn_tsum_shift_of_gt_one hgt z (fun j ↦ 2 * j) (mul_right_injective₀ two_ne_zero)

/-! ### Power series agreement for $0 < \theta < 1$ and Corollary 2.14 -/

private lemma hasSum_shiftSeries_powerSeries_of_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {z : ℂ} (hz : ‖z‖ < (1 - θ)⁻¹) (y : ℝ) (p : ℕ) (S : ℂ → ℂ)
    (hS : ∀ w : ℂ, ‖w‖ < (1 - θ)⁻¹ →
      HasSum (fun j : ℕ ↦
        (-1 : ℂ) ^ j * w ^ (2 * j + p) / QAnalogue.qFactorial (θ : ℂ) (2 * j + p)) (S w)) :
    HasSum
      (fun j : ℕ ↦ (-1 : ℂ) ^ j * z ^ (2 * j + p) / QAnalogue.qFactorial (θ : ℂ) (2 * j + p) *
        (Real.exp (θ * (1 - θ ^ (2 * j + p)) / (1 - θ) * y) : ℂ))
      (shiftSeries θ S z y) := by
  let r : ℝ := θ * y / (1 - θ)
  let f : ℕ → ℕ → ℂ := fun j m ↦
    ((-1 : ℂ) ^ j * z ^ (2 * j + p) / QAnalogue.qFactorial (θ : ℂ) (2 * j + p)) *
      (((((-r : ℝ) : ℂ) ^ m / (m.factorial : ℂ)) * (θ : ℂ) ^ ((2 * j + p) * m)))
  let u : ℕ → ℝ := fun j ↦ ‖z‖ ^ (2 * j + p) / QAnalogue.qFactorial θ (2 * j + p)
  let v : ℕ → ℝ := fun m ↦ |r| ^ m / (m.factorial : ℝ)
  have hu : Summable u := (summable_norm_qExp_of_lt_one hθ0 hθ1 hz).comp_injective
    fun a b (h : 2 * a + p = 2 * b + p) ↦ by omega
  have hv : Summable v := Real.summable_pow_div_factorial |r|
  have huv_prod : Summable fun q : ℕ × ℕ ↦ u q.1 * v q.2 := by
    refine (summable_prod_of_nonneg fun q ↦ mul_nonneg
      (div_nonneg (pow_nonneg (norm_nonneg z) _) (QCalculus.qFactorial_pos hθ0.le _).le)
      (div_nonneg (pow_nonneg (abs_nonneg r) _) (Nat.cast_nonneg _))).mpr
      ⟨fun j ↦ hv.mul_left (u j), ?_⟩
    simpa only [tsum_mul_left] using hu.mul_right (∑' m : ℕ, v m)
  have hf_norm : Summable fun q : ℕ × ℕ ↦ ‖Function.uncurry f q‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) huv_prod
    dsimp only [Function.uncurry, f, u, v]
    rw [norm_mul, norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, qFactorial_ofReal_eq, Complex.norm_real,
      Real.norm_of_nonneg (QCalculus.qFactorial_pos hθ0.le _).le,
      norm_div, norm_pow, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs, abs_neg,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hθ0.le]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (div_nonneg (pow_nonneg (abs_nonneg r) q.2) (Nat.cast_nonneg _))
        (pow_le_one₀ hθ0.le hθ1.le))
      (div_nonneg (pow_nonneg (norm_nonneg z) _) (QCalculus.qFactorial_pos hθ0.le _).le)
  have hf_sum : Summable (Function.uncurry f) := hf_norm.of_norm
  have hcol : ∀ m : ℕ, (∑' j : ℕ, f j m) =
      ((-r : ℝ) : ℂ) ^ m / (m.factorial : ℂ) * S ((θ : ℂ) ^ m * z) := fun m ↦ by
    have hm_norm : ‖(θ : ℂ) ^ m * z‖ < (1 - θ)⁻¹ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hθ0.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) (pow_le_one₀ hθ0.le hθ1.le)).trans_lt hz
    have hmul := (hS ((θ : ℂ) ^ m * z) hm_norm).mul_left
      (((-r : ℝ) : ℂ) ^ m / (m.factorial : ℂ))
    refine (hmul.tsum_eq.symm.trans (tsum_congr fun j ↦ ?_)).symm
    dsimp only [f]
    rw [mul_pow, ← pow_mul, mul_comm m (2 * j + p)]
    ring
  have hrow : ∀ j : ℕ, (∑' m : ℕ, f j m) =
      ((-1 : ℂ) ^ j * z ^ (2 * j + p) / QAnalogue.qFactorial (θ : ℂ) (2 * j + p)) *
        (Real.exp (-r * θ ^ (2 * j + p)) : ℂ) := fun j ↦ by
    have hexp := NormedSpace.expSeries_div_hasSum_exp (((-r : ℝ) : ℂ) * (θ : ℂ) ^ (2 * j + p))
    rw [← Complex.exp_eq_exp_ℂ] at hexp
    have hmul := hexp.mul_left
      ((-1 : ℂ) ^ j * z ^ (2 * j + p) / QAnalogue.qFactorial (θ : ℂ) (2 * j + p))
    have heq_f : (fun m : ℕ ↦
        ((-1 : ℂ) ^ j * z ^ (2 * j + p) / QAnalogue.qFactorial (θ : ℂ) (2 * j + p)) *
          (((((-r : ℝ) : ℂ) * (θ : ℂ) ^ (2 * j + p)) ^ m / (m.factorial : ℂ)))) =
        fun m : ℕ ↦ f j m := funext fun m ↦ by
      dsimp only [f]; rw [mul_pow, ← pow_mul]; ring
    rw [heq_f] at hmul; rw [hmul.tsum_eq]; congr 1; push_cast; rfl
  have houter : HasSum (fun j : ℕ ↦ (Real.exp r : ℂ) * ∑' m : ℕ, f j m)
      ((Real.exp r : ℂ) * ∑' j : ℕ, ∑' m : ℕ, f j m) :=
    hf_sum.prod.hasSum.mul_left (Real.exp r : ℂ)
  rw [hf_sum.tsum_comm.symm] at houter
  have hrhs : (Real.exp r : ℂ) * ∑' (m : ℕ) (j : ℕ), f j m = shiftSeries θ S z y := by
    dsimp only [shiftSeries, r]; congr 1; exact tsum_congr hcol
  rw [hrhs] at houter
  refine houter.congr_fun fun j ↦ ?_
  rw [hrow j]
  have hexp_eq : (Real.exp r : ℂ) * (Real.exp (-r * θ ^ (2 * j + p)) : ℂ) =
      (Real.exp (θ * (1 - θ ^ (2 * j + p)) / (1 - θ) * y) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; dsimp only [r]; ring
  rw [← mul_assoc, mul_comm (Real.exp r : ℂ), mul_assoc, hexp_eq]

/-- Lemma 2.15 (first display): for $0 < \theta < 1$, $y \in \mathbb{R}$, and
$|z| < (1 - \theta)^{-1}$, the defining power series for $\sin_\theta(z, y)$ sums to
`qSinShift θ z y`. -/
theorem hasSum_qSinShift_of_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {z : ℂ}
    (hz : ‖z‖ < (1 - θ)⁻¹) (y : ℝ) :
    HasSum
      (fun j : ℕ ↦ (-1 : ℂ) ^ j * z ^ (2 * j + 1) / QAnalogue.qFactorial (θ : ℂ) (2 * j + 1) *
        (Real.exp (θ * (1 - θ ^ (2 * j + 1)) / (1 - θ) * y) : ℂ))
      (qSinShift θ z y) := by
  rw [qSinShift_of_lt_one hθ1]
  exact hasSum_shiftSeries_powerSeries_of_lt_one hθ0 hθ1 hz y 1 (qSin θ)
    fun _ hw ↦ hasSum_qSin_of_lt_one hθ0 hθ1 hw

/-- Lemma 2.15 (first display): for $0 < \theta < 1$, $y \in \mathbb{R}$, and
$|z| < (1 - \theta)^{-1}$, the defining power series for $\cos_\theta(z, y)$ sums to
`qCosShift θ z y`. -/
theorem hasSum_qCosShift_of_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {z : ℂ}
    (hz : ‖z‖ < (1 - θ)⁻¹) (y : ℝ) :
    HasSum
      (fun j : ℕ ↦ (-1 : ℂ) ^ j * z ^ (2 * j) / QAnalogue.qFactorial (θ : ℂ) (2 * j) *
        (Real.exp (θ * (1 - θ ^ (2 * j)) / (1 - θ) * y) : ℂ))
      (qCosShift θ z y) := by
  rw [qCosShift_of_lt_one hθ1]
  exact hasSum_shiftSeries_powerSeries_of_lt_one hθ0 hθ1 hz y 0 (qCos θ)
    fun _ hw ↦ hasSum_qCos_of_lt_one hθ0 hθ1 hw

/-- Equality form of `hasSum_qSinShift_of_lt_one`. -/
theorem qSinShift_of_lt_one_eq {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {z : ℂ}
    (hz : ‖z‖ < (1 - θ)⁻¹) (y : ℝ) :
    qSinShift θ z y =
      ∑' j : ℕ, (-1 : ℂ) ^ j * z ^ (2 * j + 1) / QAnalogue.qFactorial (θ : ℂ) (2 * j + 1) *
        (Real.exp (θ * (1 - θ ^ (2 * j + 1)) / (1 - θ) * y) : ℂ) :=
  (hasSum_qSinShift_of_lt_one hθ0 hθ1 hz y).tsum_eq.symm

/-- Equality form of `hasSum_qCosShift_of_lt_one`. -/
theorem qCosShift_of_lt_one_eq {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {z : ℂ}
    (hz : ‖z‖ < (1 - θ)⁻¹) (y : ℝ) :
    qCosShift θ z y =
      ∑' j : ℕ, (-1 : ℂ) ^ j * z ^ (2 * j) / QAnalogue.qFactorial (θ : ℂ) (2 * j) *
        (Real.exp (θ * (1 - θ ^ (2 * j)) / (1 - θ) * y) : ℂ) :=
  (hasSum_qCosShift_of_lt_one hθ0 hθ1 hz y).tsum_eq.symm

private lemma differentiable_tsum_shift_of_gt_one {θ : ℝ} (hθ : 1 < θ) {y : ℝ} (hy : y ≤ 0)
    (k : ℕ → ℕ) (hk : Function.Injective k) :
    Differentiable ℂ fun z : ℂ ↦
      ∑' j : ℕ, (-1 : ℂ) ^ j * z ^ (k j) / QAnalogue.qFactorial (θ : ℂ) (k j) *
        (Real.exp (θ * (1 - θ ^ (k j)) / (1 - θ) * y) : ℂ) := by
  intro z₀
  let R : ℝ := ‖z₀‖ + 1
  have hθ0 : 0 ≤ θ := by linarith
  have hR_pos : 0 < R := by positivity
  have hsumm : Summable fun j : ℕ ↦ R ^ (k j) / QAnalogue.qFactorial θ (k j) := by
    refine ((summable_norm_qExp_of_one_le hθ.le (R : ℂ)).comp_injective hk).congr fun j ↦ ?_
    dsimp only [Function.comp_def]
    rw [Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
  have hdiffOn : DifferentiableOn ℂ
      (fun z : ℂ ↦ ∑' j : ℕ, (-1 : ℂ) ^ j * z ^ (k j) / QAnalogue.qFactorial (θ : ℂ) (k j) *
        (Real.exp (θ * (1 - θ ^ (k j)) / (1 - θ) * y) : ℂ))
      (Metric.ball 0 R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsumm (fun j ↦ ?_) Metric.isOpen_ball
      fun j w hw ↦ ?_
    · exact (((((differentiable_const _).mul (differentiable_id.pow (k j))).div_const _).mul_const
        _)).differentiableOn
    · rw [Metric.mem_ball, dist_zero_right] at hw
      refine (norm_gt_one_shift_term_le hθ hy w j (k j)).trans ?_
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw.le _)
        (QCalculus.qFactorial_pos hθ0 _).le
  exact hdiffOn.differentiableAt (Metric.isOpen_ball.mem_nhds
    (by rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith))

/-- Corollary 2.14 (`sine_and_cose_prelim`): for $\theta \ge 1$ and $y \le 0$,
$z \mapsto \sin_\theta(z, y)$ is entire. -/
theorem differentiable_qSinShift_of_one_le {θ : ℝ} (hθ : 1 ≤ θ) {y : ℝ} (hy : y ≤ 0) :
    Differentiable ℂ fun z : ℂ ↦ qSinShift θ z y := by
  rcases eq_or_lt_of_le hθ with rfl | hgt
  · simp only [qSinShift_one]
    exact Complex.differentiable_sin.comp (differentiable_id.mul_const _)
  · simpa only [show (fun z : ℂ ↦ qSinShift θ z y) = _ from
        funext fun z ↦ qSinShift_of_gt_one hgt z y] using
      differentiable_tsum_shift_of_gt_one hgt hy (fun j ↦ 2 * j + 1)
        fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega

/-- Corollary 2.14 (`sine_and_cose_prelim`): for $\theta \ge 1$ and $y \le 0$,
$z \mapsto \cos_\theta(z, y)$ is entire. -/
theorem differentiable_qCosShift_of_one_le {θ : ℝ} (hθ : 1 ≤ θ) {y : ℝ} (hy : y ≤ 0) :
    Differentiable ℂ fun z : ℂ ↦ qCosShift θ z y := by
  rcases eq_or_lt_of_le hθ with rfl | hgt
  · simp only [qCosShift_one]
    exact Complex.differentiable_cos.comp (differentiable_id.mul_const _)
  · simpa only [show (fun z : ℂ ↦ qCosShift θ z y) = _ from
        funext fun z ↦ qCosShift_of_gt_one hgt z y] using
      differentiable_tsum_shift_of_gt_one hgt hy (fun j ↦ 2 * j)
        (mul_right_injective₀ two_ne_zero)

/-! ### Meromorphicity, analyticity, and locally uniform convergence (Lemma 2.15) -/

private lemma theta_pow_mul_notMem_qPoleSet {θ : ℝ} (hθ0 : 0 < θ) {z : ℂ}
    (hz : z ∉ qPoleSet θ) (m : ℕ) : (θ : ℂ) ^ m * z ∉ qPoleSet θ := by
  intro hmem
  apply hz
  rw [mem_qPoleSet_iff] at hmem ⊢
  have hθC : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ0.ne'
  obtain ⟨k, h | h⟩ := hmem
  · refine ⟨k + m, Or.inl ?_⟩
    have hmul : z = (θ : ℂ) ^ (-(m : ℤ)) * qPolePos θ k := by
      rw [← h, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hθC, neg_add_cancel, zpow_zero, one_mul]
    rw [hmul, qPolePos_def, qPolePos_def, pow_add, zpow_neg, zpow_natCast]
    field_simp [pow_ne_zero m hθC]
  · refine ⟨k + m, Or.inr ?_⟩
    have hmul : z = (θ : ℂ) ^ (-(m : ℤ)) * qPoleNeg θ k := by
      rw [← h, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hθC, neg_add_cancel, zpow_zero, one_mul]
    rw [hmul, qPoleNeg_def, qPoleNeg_def, pow_add, zpow_neg, zpow_natCast]
    field_simp [pow_ne_zero m hθC]

private lemma norm_le_add_one_of_mem_ball {w z₀ : ℂ} (hw : w ∈ Metric.ball z₀ 1) :
    ‖w‖ ≤ ‖z₀‖ + 1 := by
  have hd : ‖w - z₀‖ < 1 := by rwa [← dist_eq_norm, ← Metric.mem_ball]
  calc ‖w‖ = ‖(w - z₀) + z₀‖ := by ring_nf
    _ ≤ ‖w - z₀‖ + ‖z₀‖ := norm_add_le _ _
    _ ≤ ‖z₀‖ + 1 := by linarith

private lemma head_add_tail_shiftSeries {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {f : ℂ → ℂ} {C : ℝ}
    (hf_le : ∀ w : ℂ, ‖w‖ ≤ (2 * (1 - θ))⁻¹ → ‖f w‖ ≤ C) (y : ℝ) (m₀ : ℕ) (z : ℂ) :
    shiftSeries θ f z y =
      (Real.exp (θ * y / (1 - θ)) : ℂ) *
        ((∑ m ∈ Finset.range m₀,
            ((-(θ * y / (1 - θ)) : ℝ) : ℂ) ^ m / (m.factorial : ℂ) * f ((θ : ℂ) ^ m * z)) +
          ∑' m : ℕ, ((-(θ * y / (1 - θ)) : ℝ) : ℂ) ^ (m + m₀) / ((m + m₀).factorial : ℂ) *
            f ((θ : ℂ) ^ (m + m₀) * z)) := by
  dsimp only [shiftSeries]
  rw [(summable_shiftSeries_of_lt_one hθ0 hθ1 hf_le z y).sum_add_tsum_nat_add m₀]

private lemma analyticAt_tail_shiftSeries {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {f : ℂ → ℂ} {C : ℝ}
    (hf_an : ∀ w : ℂ, ‖w‖ ≤ (2 * (1 - θ))⁻¹ → AnalyticAt ℂ f w)
    (hf_le : ∀ w : ℂ, ‖w‖ ≤ (2 * (1 - θ))⁻¹ → ‖f w‖ ≤ C)
    (y : ℝ) (z₀ : ℂ) :
    ∃ m₀ : ℕ, (∀ m ≥ m₀, ∀ w ∈ Metric.ball z₀ 1, ‖(θ : ℂ) ^ m * w‖ ≤ (2 * (1 - θ))⁻¹) ∧
      AnalyticAt ℂ
        (fun z : ℂ ↦ ∑' m : ℕ,
          ((-(θ * y / (1 - θ)) : ℝ) : ℂ) ^ (m + m₀) / ((m + m₀).factorial : ℂ) *
            f ((θ : ℂ) ^ (m + m₀) * z))
        z₀ := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_pow_mul_le hθ0 hθ1 (‖z₀‖ + 1) (2 * (1 - θ))⁻¹
    (inv_pos.mpr (mul_pos two_pos (sub_pos.mpr hθ1)))
  have hball : ∀ m ≥ m₀, ∀ w ∈ Metric.ball z₀ 1, ‖(θ : ℂ) ^ m * w‖ ≤ (2 * (1 - θ))⁻¹ := by
    intro m hm w hw
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hθ0.le]
    exact (mul_le_mul_of_nonneg_left (norm_le_add_one_of_mem_ball hw)
      (pow_nonneg hθ0.le m)).trans (hm₀ m hm)
  let B : ℝ := |θ * y / (1 - θ)|
  have hsumm : Summable fun m : ℕ ↦ B ^ (m + m₀) / ((m + m₀).factorial : ℝ) * C :=
    ((Real.summable_pow_div_factorial B).mul_right C).comp_injective
      fun a b (h : a + m₀ = b + m₀) ↦ by omega
  have hdiffOn : DifferentiableOn ℂ
      (fun z : ℂ ↦ ∑' m : ℕ,
        ((-(θ * y / (1 - θ)) : ℝ) : ℂ) ^ (m + m₀) / ((m + m₀).factorial : ℂ) *
          f ((θ : ℂ) ^ (m + m₀) * z))
      (Metric.ball z₀ 1) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsumm (fun m w hw ↦ ?_)
      Metric.isOpen_ball fun m w hw ↦ ?_
    · have han_f : AnalyticAt ℂ f ((θ : ℂ) ^ (m + m₀) * w) :=
        hf_an _ (hball (m + m₀) (by omega) w hw)
      have hmul_an : AnalyticAt ℂ (fun z : ℂ ↦ (θ : ℂ) ^ (m + m₀) * z) w :=
        ((differentiable_const ((θ : ℂ) ^ (m + m₀))).mul differentiable_id).analyticAt w
      exact ((analyticAt_const (𝕜 := ℂ)).mul (han_f.comp hmul_an)).differentiableAt
        |>.differentiableWithinAt
    · rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
        abs_neg]
      exact mul_le_mul_of_nonneg_left (hf_le _ (hball (m + m₀) (by omega) w hw))
        (div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _))
  exact ⟨m₀, hball, hdiffOn.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self
    zero_lt_one))⟩

private lemma meromorphicAt_shiftSeries {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {f : ℂ → ℂ} {C : ℝ}
    (hf_mero : MeromorphicOn f univ)
    (hf_an : ∀ w : ℂ, ‖w‖ ≤ (2 * (1 - θ))⁻¹ → AnalyticAt ℂ f w)
    (hf_le : ∀ w : ℂ, ‖w‖ ≤ (2 * (1 - θ))⁻¹ → ‖f w‖ ≤ C)
    (y : ℝ) (z₀ : ℂ) :
    MeromorphicAt (fun z : ℂ ↦ shiftSeries θ f z y) z₀ := by
  obtain ⟨m₀, _, htail⟩ := analyticAt_tail_shiftSeries hθ0 hθ1 hf_an hf_le y z₀
  rw [funext (head_add_tail_shiftSeries hθ0 hθ1 hf_le y m₀)]
  have hhead : MeromorphicAt
      (fun z : ℂ ↦ ∑ m ∈ Finset.range m₀,
        ((-(θ * y / (1 - θ)) : ℝ) : ℂ) ^ m / (m.factorial : ℂ) * f ((θ : ℂ) ^ m * z))
      z₀ := by
    refine MeromorphicAt.fun_sum fun m _ ↦ analyticAt_const.meromorphicAt.mul ?_
    exact (hf_mero _ (mem_univ _)).comp_analyticAt
      (((differentiable_const ((θ : ℂ) ^ m)).mul differentiable_id).analyticAt z₀)
  exact analyticAt_const.meromorphicAt.mul (hhead.add htail.meromorphicAt)

private lemma analyticAt_shiftSeries {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {f : ℂ → ℂ} {C : ℝ}
    (hf_an : ∀ w : ℂ, ‖w‖ ≤ (2 * (1 - θ))⁻¹ → AnalyticAt ℂ f w)
    (hf_le : ∀ w : ℂ, ‖w‖ ≤ (2 * (1 - θ))⁻¹ → ‖f w‖ ≤ C)
    (y : ℝ) {z₀ : ℂ} (hz_head : ∀ m : ℕ, AnalyticAt ℂ f ((θ : ℂ) ^ m * z₀)) :
    AnalyticAt ℂ (fun z : ℂ ↦ shiftSeries θ f z y) z₀ := by
  obtain ⟨m₀, _, htail⟩ := analyticAt_tail_shiftSeries hθ0 hθ1 hf_an hf_le y z₀
  rw [funext (head_add_tail_shiftSeries hθ0 hθ1 hf_le y m₀)]
  have hhead : AnalyticAt ℂ
      (fun z : ℂ ↦ ∑ m ∈ Finset.range m₀,
        ((-(θ * y / (1 - θ)) : ℝ) : ℂ) ^ m / (m.factorial : ℂ) * f ((θ : ℂ) ^ m * z))
      z₀ := by
    refine Finset.analyticAt_fun_sum _ fun m _ ↦ analyticAt_const.mul ?_
    exact (hz_head m).comp
      (((differentiable_const ((θ : ℂ) ^ m)).mul differentiable_id).analyticAt z₀)
  exact analyticAt_const.mul (hhead.add htail)

private lemma tendstoLocallyUniformlyOn_shiftSeries {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {f : ℂ → ℂ} {C : ℝ} (hf_le : ∀ w : ℂ, ‖w‖ ≤ (2 * (1 - θ))⁻¹ → ‖f w‖ ≤ C)
    (y : ℝ) (s : Set ℂ) :
    TendstoLocallyUniformlyOn
      (fun N z ↦ (Real.exp (θ * y / (1 - θ)) : ℂ) *
        ∑ m ∈ Finset.range N,
          ((-(θ * y / (1 - θ)) : ℝ) : ℂ) ^ m / (m.factorial : ℂ) * f ((θ : ℂ) ^ m * z))
      (fun z ↦ shiftSeries θ f z y) atTop s := by
  intro u hu z₀ _
  obtain ⟨m₀, hm₀⟩ := exists_nat_pow_mul_le hθ0 hθ1 (‖z₀‖ + 1) (2 * (1 - θ))⁻¹
    (inv_pos.mpr (mul_pos two_pos (sub_pos.mpr hθ1)))
  let r : ℝ := θ * y / (1 - θ)
  have hsumm : Summable fun m : ℕ ↦ (Real.exp r : ℝ) * (|r| ^ m / (m.factorial : ℝ) * C) :=
    ((Real.summable_pow_div_factorial |r|).mul_right C).mul_left (Real.exp r)
  have htend : TendstoUniformlyOn
      (fun N z ↦ ∑ m ∈ Finset.range N,
        (Real.exp r : ℂ) * ((((-r : ℝ) : ℂ) ^ m / (m.factorial : ℂ)) * f ((θ : ℂ) ^ m * z)))
      (fun z ↦ ∑' m : ℕ,
        (Real.exp r : ℂ) * ((((-r : ℝ) : ℂ) ^ m / (m.factorial : ℂ)) * f ((θ : ℂ) ^ m * z)))
      atTop (Metric.ball z₀ 1) := by
    refine tendstoUniformlyOn_tsum_nat_eventually hsumm
      (eventually_atTop.mpr ⟨m₀, fun m hm w hw ↦ ?_⟩)
    have hθw : ‖(θ : ℂ) ^ m * w‖ ≤ (2 * (1 - θ))⁻¹ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hθ0.le]
      exact (mul_le_mul_of_nonneg_left (norm_le_add_one_of_mem_ball hw)
        (pow_nonneg hθ0.le m)).trans (hm₀ m hm)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      abs_neg]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf_le _ hθw)
      (div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _))) (Real.exp_pos _).le
  have htend2 : TendstoUniformlyOn
      (fun N z ↦ (Real.exp r : ℂ) *
        ∑ m ∈ Finset.range N, ((-r : ℝ) : ℂ) ^ m / (m.factorial : ℂ) * f ((θ : ℂ) ^ m * z))
      (fun z ↦ shiftSeries θ f z y) atTop (Metric.ball z₀ 1) :=
    (htend.congr (Eventually.of_forall fun N w _ ↦
      (Finset.mul_sum (Finset.range N) _ _).symm)).congr_right fun w _ ↦ by
      dsimp only [shiftSeries, r]
      exact (summable_shiftSeries_of_lt_one hθ0 hθ1 hf_le w y).tsum_mul_left _
  exact ⟨Metric.ball z₀ 1, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z₀ zero_lt_one),
    htend2 u hu⟩

/-- Lemma 2.15 (`sin_e_and_cos_e_prelim`): for $0 < \theta < 1$ and $y \in \mathbb{R}$,
$z \mapsto \sin_\theta(z, y)$ is meromorphic on $\mathbb{C}$. -/
theorem meromorphicOn_qSinShift_of_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (y : ℝ) :
    MeromorphicOn (fun z : ℂ ↦ qSinShift θ z y) univ := fun z _ ↦ by
  rw [qSinShift_eq_shiftSeries hθ1]
  exact meromorphicAt_shiftSeries hθ0 hθ1 (meromorphicOn_qSin_of_lt_one hθ0 hθ1)
    (fun _ hw ↦ analyticAt_qSin_of_norm_le_half hθ0 hθ1 hw)
    (fun _ hw ↦ qSin_norm_le_of_norm_le hθ0 hθ1 hw) y z

/-- Lemma 2.15 (`sin_e_and_cos_e_prelim`): for $0 < \theta < 1$ and $y \in \mathbb{R}$,
$z \mapsto \cos_\theta(z, y)$ is meromorphic on $\mathbb{C}$. -/
theorem meromorphicOn_qCosShift_of_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (y : ℝ) :
    MeromorphicOn (fun z : ℂ ↦ qCosShift θ z y) univ := fun z _ ↦ by
  rw [qCosShift_eq_shiftSeries hθ1]
  exact meromorphicAt_shiftSeries hθ0 hθ1 (meromorphicOn_qCos_of_lt_one hθ0 hθ1)
    (fun _ hw ↦ analyticAt_qCos_of_norm_le_half hθ0 hθ1 hw)
    (fun _ hw ↦ qCos_norm_le_of_norm_le hθ0 hθ1 hw) y z

/-- Lemma 2.15: for $0 < \theta < 1$ and $y \in \mathbb{R}$, $z \mapsto \sin_\theta(z, y)$ is
analytic at every $z \notin Z_\theta$. -/
theorem analyticAt_qSinShift_of_notMem_qPoleSet {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (y : ℝ)
    {z : ℂ} (hz : z ∉ qPoleSet θ) :
    AnalyticAt ℂ (fun w : ℂ ↦ qSinShift θ w y) z := by
  rw [qSinShift_eq_shiftSeries hθ1]
  exact analyticAt_shiftSeries hθ0 hθ1 (fun _ hw ↦ analyticAt_qSin_of_norm_le_half hθ0 hθ1 hw)
    (fun _ hw ↦ qSin_norm_le_of_norm_le hθ0 hθ1 hw) y
    fun m ↦ analyticAt_qSin_of_notMem_qPoleSet hθ0 hθ1 (theta_pow_mul_notMem_qPoleSet hθ0 hz m)

/-- Lemma 2.15: for $0 < \theta < 1$ and $y \in \mathbb{R}$, $z \mapsto \cos_\theta(z, y)$ is
analytic at every $z \notin Z_\theta$. -/
theorem analyticAt_qCosShift_of_notMem_qPoleSet {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (y : ℝ)
    {z : ℂ} (hz : z ∉ qPoleSet θ) :
    AnalyticAt ℂ (fun w : ℂ ↦ qCosShift θ w y) z := by
  rw [qCosShift_eq_shiftSeries hθ1]
  exact analyticAt_shiftSeries hθ0 hθ1 (fun _ hw ↦ analyticAt_qCos_of_norm_le_half hθ0 hθ1 hw)
    (fun _ hw ↦ qCos_norm_le_of_norm_le hθ0 hθ1 hw) y
    fun m ↦ analyticAt_qCos_of_notMem_qPoleSet hθ0 hθ1 (theta_pow_mul_notMem_qPoleSet hθ0 hz m)

/-- Lemma 2.15: for $0 < \theta < 1$ and $y \in \mathbb{R}$, the meromorphic continuation series
for $\sin_\theta(z, y)$ converges locally uniformly on $\mathbb{C} \setminus Z_\theta$. -/
theorem tendstoLocallyUniformlyOn_qSinShift_of_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (y : ℝ) :
    TendstoLocallyUniformlyOn
      (fun N z ↦ (Real.exp (θ * y / (1 - θ)) : ℂ) *
        ∑ m ∈ Finset.range N,
          ((-(θ * y / (1 - θ)) : ℝ) : ℂ) ^ m / (m.factorial : ℂ) *
            qSin θ ((θ : ℂ) ^ m * z))
      (fun z ↦ qSinShift θ z y) atTop (qPoleSet θ)ᶜ := by
  rw [qSinShift_eq_shiftSeries hθ1]
  exact tendstoLocallyUniformlyOn_shiftSeries hθ0 hθ1
    (fun _ hw ↦ qSin_norm_le_of_norm_le hθ0 hθ1 hw) y (qPoleSet θ)ᶜ

/-- Lemma 2.15: for $0 < \theta < 1$ and $y \in \mathbb{R}$, the meromorphic continuation series
for $\cos_\theta(z, y)$ converges locally uniformly on $\mathbb{C} \setminus Z_\theta$. -/
theorem tendstoLocallyUniformlyOn_qCosShift_of_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (y : ℝ) :
    TendstoLocallyUniformlyOn
      (fun N z ↦ (Real.exp (θ * y / (1 - θ)) : ℂ) *
        ∑ m ∈ Finset.range N,
          ((-(θ * y / (1 - θ)) : ℝ) : ℂ) ^ m / (m.factorial : ℂ) *
            qCos θ ((θ : ℂ) ^ m * z))
      (fun z ↦ qCosShift θ z y) atTop (qPoleSet θ)ᶜ := by
  rw [qCosShift_eq_shiftSeries hθ1]
  exact tendstoLocallyUniformlyOn_shiftSeries hθ0 hθ1
    (fun _ hw ↦ qCos_norm_le_of_norm_le hθ0 hθ1 hw) y (qPoleSet θ)ᶜ

/-! ### Pole order bounds and residue relations (Lemma 2.16) -/

private lemma neg_one_le_meromorphicOrderAt_of_poles {θ : ℝ} {f : ℂ → ℂ}
    (hp : ∀ k : ℕ, meromorphicOrderAt f (qPolePos θ k) = (-1 : WithTop ℤ))
    (hn : ∀ k : ℕ, meromorphicOrderAt f (qPoleNeg θ k) = (-1 : WithTop ℤ))
    (ha : ∀ {w : ℂ}, w ∉ qPoleSet θ → AnalyticAt ℂ f w) (w : ℂ) :
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt f w := by
  by_cases hw : w ∈ qPoleSet θ
  · rw [mem_qPoleSet_iff] at hw
    obtain ⟨k, rfl | rfl⟩ := hw
    · rw [hp k]
    · rw [hn k]
  · exact le_trans (by decide : (-1 : WithTop ℤ) ≤ 0) (ha hw).meromorphicOrderAt_nonneg

private lemma neg_one_le_meromorphicOrderAt_finset_sum {ι : Type*} (s : Finset ι)
    {g : ι → ℂ → ℂ} {z₀ : ℂ}
    (hg_mero : ∀ i ∈ s, MeromorphicAt (g i) z₀)
    (hg_ord : ∀ i ∈ s, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (g i) z₀) :
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt (∑ i ∈ s, g i) z₀ ∧
      MeromorphicAt (∑ i ∈ s, g i) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : AnalyticAt ℂ (0 : ℂ → ℂ) z₀ := analyticAt_const
    exact ⟨le_trans (by decide : (-1 : WithTop ℤ) ≤ 0) h0.meromorphicOrderAt_nonneg,
      h0.meromorphicAt⟩
  | insert a s ha ih =>
    have hsub := ih (fun i hi ↦ hg_mero i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hg_ord i (Finset.mem_insert_of_mem hi))
    have ha_m := hg_mero a (Finset.mem_insert_self a s)
    have ha_o := hg_ord a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha]
    exact ⟨le_trans (le_min ha_o hsub.1) (meromorphicOrderAt_add ha_m hsub.2), ha_m.add hsub.2⟩

private lemma neg_one_le_meromorphicOrderAt_shiftSeries {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {f : ℂ → ℂ} {C : ℝ} (hf_mero : MeromorphicOn f univ)
    (hf_an : ∀ w : ℂ, ‖w‖ ≤ (2 * (1 - θ))⁻¹ → AnalyticAt ℂ f w)
    (hf_le : ∀ w : ℂ, ‖w‖ ≤ (2 * (1 - θ))⁻¹ → ‖f w‖ ≤ C)
    (hf_ord : ∀ w : ℂ, (-1 : WithTop ℤ) ≤ meromorphicOrderAt f w)
    (y : ℝ) (z₀ : ℂ) :
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun z : ℂ ↦ shiftSeries θ f z y) z₀ := by
  obtain ⟨m₀, _, htail⟩ := analyticAt_tail_shiftSeries hθ0 hθ1 hf_an hf_le y z₀
  let headTerm : ℕ → ℂ → ℂ := fun m z ↦
    ((-(θ * y / (1 - θ)) : ℝ) : ℂ) ^ m / (m.factorial : ℂ) * f ((θ : ℂ) ^ m * z)
  have hfun : (fun z : ℂ ↦ shiftSeries θ f z y) = (Real.exp (θ * y / (1 - θ)) : ℂ) •
      ((∑ m ∈ Finset.range m₀, headTerm m) + fun z : ℂ ↦
        ∑' m : ℕ, ((-(θ * y / (1 - θ)) : ℝ) : ℂ) ^ (m + m₀) / ((m + m₀).factorial : ℂ) *
          f ((θ : ℂ) ^ (m + m₀) * z)) :=
    funext fun z ↦ by
      simpa only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul] using
        head_add_tail_shiftSeries hθ0 hθ1 hf_le y m₀ z
  have hterm_mero : ∀ m ∈ Finset.range m₀, MeromorphicAt (headTerm m) z₀ := fun m _ ↦
    analyticAt_const.meromorphicAt.mul ((hf_mero _ (mem_univ _)).comp_analyticAt
      (((differentiable_const ((θ : ℂ) ^ m)).mul differentiable_id).analyticAt z₀))
  have hterm_ord : ∀ m ∈ Finset.range m₀, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (headTerm m) z₀ :=
    fun m _ ↦ by
    let c : ℂ := ((-(θ * y / (1 - θ)) : ℝ) : ℂ) ^ m / (m.factorial : ℂ)
    by_cases hc : c = 0
    · have hzero : headTerm m = 0 := funext fun z ↦ by
        dsimp [headTerm]; change c * _ = 0; rw [hc, zero_mul]
      rw [hzero]
      exact le_trans (by decide : (-1 : WithTop ℤ) ≤ 0)
        (analyticAt_const (v := (0 : ℂ))).meromorphicOrderAt_nonneg
    · have hg : AnalyticAt ℂ (fun z : ℂ ↦ (θ : ℂ) ^ m * z) z₀ :=
        ((differentiable_const ((θ : ℂ) ^ m)).mul differentiable_id).analyticAt z₀
      have hg' : deriv (fun z : ℂ ↦ (θ : ℂ) ^ m * z) z₀ ≠ 0 := by
        have hd : HasDerivAt (fun z : ℂ ↦ (θ : ℂ) ^ m * z) ((θ : ℂ) ^ m) z₀ := by
          simpa using (hasDerivAt_id z₀).const_mul ((θ : ℂ) ^ m)
        rw [hd.deriv]; exact pow_ne_zero m (by exact_mod_cast hθ0.ne')
      change (-1 : WithTop ℤ) ≤ meromorphicOrderAt (c • (f ∘ fun z ↦ (θ : ℂ) ^ m * z)) z₀
      rw [meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hc,
        meromorphicOrderAt_comp_of_deriv_ne_zero hg hg']
      exact hf_ord _
  have hhead := neg_one_le_meromorphicOrderAt_finset_sum (Finset.range m₀) hterm_mero hterm_ord
  have hsum_ord := le_trans (le_min hhead.1
    (le_trans (by decide : (-1 : WithTop ℤ) ≤ 0) htail.meromorphicOrderAt_nonneg))
    (meromorphicOrderAt_add hhead.2 htail.meromorphicAt)
  have hexp_ne : (Real.exp (θ * y / (1 - θ)) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  rw [hfun, meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hexp_ne]
  exact hsum_ord

/-- Lemma 2.16 (`residue_sin_cos_prelim`): for $0 < \theta < 1$ and $y \in \mathbb{R}$, every
singularity of $\sin_\theta(z, y)$ is at most a simple pole. -/
theorem neg_one_le_meromorphicOrderAt_qSinShift {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (y : ℝ)
    (z₀ : ℂ) :
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun z : ℂ ↦ qSinShift θ z y) z₀ := by
  rw [qSinShift_eq_shiftSeries hθ1]
  exact neg_one_le_meromorphicOrderAt_shiftSeries hθ0 hθ1 (meromorphicOn_qSin_of_lt_one hθ0 hθ1)
    (fun _ hw ↦ analyticAt_qSin_of_norm_le_half hθ0 hθ1 hw)
    (fun _ hw ↦ qSin_norm_le_of_norm_le hθ0 hθ1 hw)
    (neg_one_le_meromorphicOrderAt_of_poles (meromorphicOrderAt_qSin_qPolePos hθ0 hθ1)
      (meromorphicOrderAt_qSin_qPoleNeg hθ0 hθ1) (analyticAt_qSin_of_notMem_qPoleSet hθ0 hθ1))
    y z₀

/-- Lemma 2.16 (`residue_sin_cos_prelim`): for $0 < \theta < 1$ and $y \in \mathbb{R}$, every
singularity of $\cos_\theta(z, y)$ is at most a simple pole. -/
theorem neg_one_le_meromorphicOrderAt_qCosShift {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (y : ℝ)
    (z₀ : ℂ) :
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun z : ℂ ↦ qCosShift θ z y) z₀ := by
  rw [qCosShift_eq_shiftSeries hθ1]
  exact neg_one_le_meromorphicOrderAt_shiftSeries hθ0 hθ1 (meromorphicOn_qCos_of_lt_one hθ0 hθ1)
    (fun _ hw ↦ analyticAt_qCos_of_norm_le_half hθ0 hθ1 hw)
    (fun _ hw ↦ qCos_norm_le_of_norm_le hθ0 hθ1 hw)
    (neg_one_le_meromorphicOrderAt_of_poles (meromorphicOrderAt_qCos_qPolePos hθ0 hθ1)
      (meromorphicOrderAt_qCos_qPoleNeg hθ0 hθ1) (analyticAt_qCos_of_notMem_qPoleSet hθ0 hθ1))
    y z₀

/-- For $0 < \theta < 1$, the residue of $\cos_\theta$ at $z_k^+$ is nonzero. -/
theorem residue_qCos_qPolePos_ne_zero {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (k : ℕ) :
    TauCeti.Contour.residue (qCos θ) (qPolePos θ k) ≠ 0 := by
  have hord := meromorphicOrderAt_qCos_qPolePos hθ0 hθ1 k
  rw [TauCeti.Contour.residue_eq_meromorphicTrailingCoeffAt_of_order_eq_neg_one hord]
  exact (meromorphicOn_qCos_of_lt_one hθ0 hθ1 _ (mem_univ _)).meromorphicTrailingCoeffAt_ne_zero
    (by rw [hord]; decide)

/-- For $0 < \theta < 1$, the residue of $\cos_\theta$ at $z_k^-$ is nonzero. -/
theorem residue_qCos_qPoleNeg_ne_zero {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (k : ℕ) :
    TauCeti.Contour.residue (qCos θ) (qPoleNeg θ k) ≠ 0 := by
  have hord := meromorphicOrderAt_qCos_qPoleNeg hθ0 hθ1 k
  rw [TauCeti.Contour.residue_eq_meromorphicTrailingCoeffAt_of_order_eq_neg_one hord]
  exact (meromorphicOn_qCos_of_lt_one hθ0 hθ1 _ (mem_univ _)).meromorphicTrailingCoeffAt_ne_zero
    (by rw [hord]; decide)

private lemma qSin_sub_I_mul_qCos (θ : ℝ) (w : ℂ) :
    qSin θ w - I * qCos θ w = -I * qExp θ (I * w) := by
  rw [qExp_I_mul]; ring_nf; rw [Complex.I_sq]; ring

private lemma qSin_add_I_mul_qCos (θ : ℝ) (w : ℂ) :
    qSin θ w + I * qCos θ w = I * qExp θ (-I * w) := by
  rw [qExp_neg_I_mul]; ring_nf; rw [Complex.I_sq]; ring

private lemma I_mul_qPolePos_re_neg {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (k : ℕ) :
    (I * qPolePos θ k).re < 0 := by
  rw [qPolePos_def, show I * (I / ((1 - (θ : ℂ)) * (θ : ℂ) ^ k)) =
      -(((((1 - θ) * θ ^ k)⁻¹ : ℝ) : ℂ)) by
    rw [mul_div_assoc', ← sq, Complex.I_sq, neg_div, one_div]; push_cast; rfl,
    ← Complex.ofReal_neg, Complex.ofReal_re, neg_lt_zero]
  exact inv_pos.mpr (mul_pos (sub_pos.mpr hθ1) (pow_pos hθ0 k))

private lemma neg_I_mul_qPoleNeg_re_neg {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (k : ℕ) :
    (-I * qPoleNeg θ k).re < 0 := by
  rw [qPoleNeg_eq_neg_qPolePos, mul_neg, neg_mul, neg_neg]
  exact I_mul_qPolePos_re_neg hθ0 hθ1 k

private lemma analyticAt_qExp_mul_shiftSeries {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {s c z₀ : ℂ} (hs : ‖s‖ = 1) (hz₀ : (s * z₀).re ≤ 0) (y : ℝ) :
    AnalyticAt ℂ (fun z : ℂ ↦ shiftSeries θ (fun w ↦ c * qExp θ (s * w)) z y) z₀ := by
  have hhalf : (2 * (1 - θ))⁻¹ < (1 - θ)⁻¹ :=
    inv_strictAnti₀ (by positivity) (by linarith [sub_pos.mpr hθ1])
  let M : ℝ := ‖c‖ * (qExp θ (((2 * (1 - θ))⁻¹ : ℝ) : ℂ)).re
  refine analyticAt_shiftSeries hθ0 hθ1 (C := M) (fun w hw ↦ ?_) (fun w hw ↦ ?_) y fun m ↦ ?_
  · refine analyticAt_const.mul ((analyticAt_qExp_of_lt_one hθ0 hθ1 ?_).comp
      (((differentiable_const s).mul differentiable_id).analyticAt w))
    intro n heq
    have hnorm : ‖s * w‖ < (1 - θ)⁻¹ := by
      rw [norm_mul, hs, one_mul]; exact hw.trans_lt hhalf
    have hge : (1 - θ)⁻¹ ≤ ‖s * w‖ := by
      rw [heq, show ((1 - (θ : ℂ)) * (θ : ℂ) ^ n)⁻¹ = ((((1 - θ) * θ ^ n)⁻¹ : ℝ) : ℂ) by
          push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (inv_pos.mpr (mul_pos (sub_pos.mpr hθ1) (pow_pos hθ0 n))).le]
      exact inv_anti₀ (mul_pos (sub_pos.mpr hθ1) (pow_pos hθ0 n))
        (mul_le_of_le_one_right (sub_pos.mpr hθ1).le (pow_le_one₀ hθ0.le hθ1.le))
    linarith
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (qExp_norm_le_of_norm_le hθ0 hθ1 hhalf (by simpa [norm_mul, hs] using hw))
      (norm_nonneg c)
  · refine analyticAt_const.mul ((analyticAt_qExp_of_lt_one hθ0 hθ1 ?_).comp
      (((differentiable_const s).mul differentiable_id).analyticAt _))
    have hre : (s * ((θ : ℂ) ^ m * z₀)).re ≤ 0 := by
      rw [← mul_assoc, mul_comm s ((θ : ℂ) ^ m), mul_assoc,
        show (θ : ℂ) ^ m * (s * z₀) = ((θ ^ m : ℝ) : ℂ) * (s * z₀) by push_cast; rfl,
        Complex.re_ofReal_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hθ0.le m) hz₀
    exact not_qPole_of_re_le_zero hθ0 hθ1 hre

private lemma residue_qSinShift_linear {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {c s z₀ : ℂ}
    (hs : ‖s‖ = 1) (hz₀ : (s * z₀).re ≤ 0)
    (hlin : ∀ w : ℂ, qSin θ w - c * qCos θ w = -c * qExp θ (s * w)) (y : ℝ) :
    TauCeti.Contour.residue (fun z : ℂ ↦ qSinShift θ z y) z₀ =
      c * TauCeti.Contour.residue (fun z : ℂ ↦ qCosShift θ z y) z₀ := by
  have hdiff_eq : (fun z : ℂ ↦ qSinShift θ z y - c * qCosShift θ z y) =
      fun z ↦ shiftSeries θ (fun w ↦ -c * qExp θ (s * w)) z y := by
    ext z
    rw [qSinShift_of_lt_one hθ1, qCosShift_of_lt_one hθ1]
    dsimp only [shiftSeries]
    have hs_sin := summable_shiftSeries_of_lt_one hθ0 hθ1
      (fun _ hw ↦ qSin_norm_le_of_norm_le hθ0 hθ1 hw) z y
    have hs_cos := summable_shiftSeries_of_lt_one hθ0 hθ1
      (fun _ hw ↦ qCos_norm_le_of_norm_le hθ0 hθ1 hw) z y
    rw [← mul_assoc c (Real.exp (θ * y / (1 - θ)) : ℂ), mul_comm c (Real.exp _ : ℂ), mul_assoc,
      ← mul_sub, ← tsum_mul_left, ← hs_sin.tsum_sub (hs_cos.mul_left c)]
    congr 1; refine tsum_congr fun m ↦ ?_; rw [← hlin]; ring
  have han := analyticAt_qExp_mul_shiftSeries hθ0 hθ1 (c := -c) hs hz₀ y
  have hres0 : TauCeti.Contour.residue (fun z : ℂ ↦ qSinShift θ z y - c * qCosShift θ z y)
      z₀ = 0 := by
    rw [hdiff_eq]; exact TauCeti.Contour.residue_eq_zero_of_analyticAt han
  have hm_sin : MeromorphicAt (fun z : ℂ ↦ qSinShift θ z y) z₀ :=
    meromorphicOn_qSinShift_of_lt_one hθ0 hθ1 y _ (mem_univ _)
  have hm_cos : MeromorphicAt (fun z : ℂ ↦ c * qCosShift θ z y) z₀ :=
    (meromorphicOn_qCosShift_of_lt_one hθ0 hθ1 y _ (mem_univ _)).const_smul c
  change TauCeti.Contour.residue
    ((fun z : ℂ ↦ qSinShift θ z y) - fun z ↦ c * qCosShift θ z y) z₀ = 0 at hres0
  rw [TauCeti.Contour.residue_sub hm_sin hm_cos, TauCeti.Contour.residue_const_mul] at hres0
  exact sub_eq_zero.mp hres0

/-- Lemma 2.16: for $0 < \theta < 1$ and $y \in \mathbb{R}$,
$\mathrm{Res}_{z = z_k^+} \sin_\theta(z, y) = i\, \mathrm{Res}_{z = z_k^+} \cos_\theta(z, y)$. -/
theorem residue_qSinShift_qPolePos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (k : ℕ) (y : ℝ) :
    TauCeti.Contour.residue (fun z : ℂ ↦ qSinShift θ z y) (qPolePos θ k) =
      I * TauCeti.Contour.residue (fun z : ℂ ↦ qCosShift θ z y) (qPolePos θ k) :=
  residue_qSinShift_linear hθ0 hθ1 Complex.norm_I (I_mul_qPolePos_re_neg hθ0 hθ1 k).le
    (qSin_sub_I_mul_qCos θ) y

/-- Lemma 2.16: for $0 < \theta < 1$ and $y \in \mathbb{R}$,
$\mathrm{Res}_{z = z_k^-} \sin_\theta(z, y) = -i\, \mathrm{Res}_{z = z_k^-} \cos_\theta(z, y)$. -/
theorem residue_qSinShift_qPoleNeg {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (k : ℕ) (y : ℝ) :
    TauCeti.Contour.residue (fun z : ℂ ↦ qSinShift θ z y) (qPoleNeg θ k) =
      -I * TauCeti.Contour.residue (fun z : ℂ ↦ qCosShift θ z y) (qPoleNeg θ k) :=
  residue_qSinShift_linear hθ0 hθ1 (by simp [Complex.norm_I])
    (neg_I_mul_qPoleNeg_re_neg hθ0 hθ1 k).le
    (fun w ↦ by rw [neg_mul, sub_neg_eq_add, neg_neg]; exact qSin_add_I_mul_qCos θ w) y

/-- Lemma 2.16 (Equation `\eqref{Res_sin_cos_pos}`): for $0 < \theta < 1$,
$\mathrm{Res}_{z = z_k^+} \sin_\theta(z) = i\, \mathrm{Res}_{z = z_k^+} \cos_\theta(z)$. -/
theorem residue_qSin_qPolePos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (k : ℕ) :
    TauCeti.Contour.residue (qSin θ) (qPolePos θ k) =
      I * TauCeti.Contour.residue (qCos θ) (qPolePos θ k) := by
  simpa only [qSinShift_zero, qCosShift_zero] using residue_qSinShift_qPolePos hθ0 hθ1 k 0

/-- Lemma 2.16 (Equation `\eqref{Res_sin_cos_neg}`): for $0 < \theta < 1$,
$\mathrm{Res}_{z = z_k^-} \sin_\theta(z) = -i\, \mathrm{Res}_{z = z_k^-} \cos_\theta(z)$. -/
theorem residue_qSin_qPoleNeg {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (k : ℕ) :
    TauCeti.Contour.residue (qSin θ) (qPoleNeg θ k) =
      -I * TauCeti.Contour.residue (qCos θ) (qPoleNeg θ k) := by
  simpa only [qSinShift_zero, qCosShift_zero] using residue_qSinShift_qPoleNeg hθ0 hθ1 k 0

/-- Scaling of residues at at-most-simple poles: if `c ≠ 0` and `f` is meromorphic at `c * z₀`
with `meromorphicOrderAt f (c * z₀) ≥ -1`, then
`residue (fun z ↦ f (c * z)) z₀ = c⁻¹ * residue f (c * z₀)`. -/
theorem residue_comp_const_mul {f : ℂ → ℂ} {c z₀ : ℂ} (hc : c ≠ 0)
    (hf : MeromorphicAt f (c * z₀))
    (hord : (-1 : WithTop ℤ) ≤ meromorphicOrderAt f (c * z₀)) :
    TauCeti.Contour.residue (fun z ↦ f (c * z)) z₀ =
      c⁻¹ * TauCeti.Contour.residue f (c * z₀) := by
  obtain ⟨φ, hφ_an, hφ_eq⟩ := TauCeti.Contour.exists_analyticAt_eventuallyEq_zpow_smul hf hord
  have hg_an : AnalyticAt ℂ (fun z : ℂ ↦ c * z) z₀ :=
    ((differentiable_const c).mul differentiable_id).analyticAt z₀
  have htend : Tendsto (fun z : ℂ ↦ c * z) (𝓝[≠] z₀) (𝓝[≠] (c * z₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hg_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun z hz heq ↦ hz (mul_left_cancel₀ hc heq)⟩
  have hcomp_eq : (fun z : ℂ ↦ f (c * z)) =ᶠ[𝓝[≠] z₀]
      fun z ↦ (z - z₀) ^ (-1 : ℤ) • (c⁻¹ * φ (c * z)) := by
    filter_upwards [hφ_eq.comp_tendsto htend] with z hz
    dsimp only [Function.comp_def] at hz
    rw [hz, smul_eq_mul, smul_eq_mul, zpow_neg_one, zpow_neg_one,
      show c * z - c * z₀ = c * (z - z₀) by ring, mul_inv]
    ring
  have hψ_an : AnalyticAt ℂ (fun z : ℂ ↦ c⁻¹ * φ (c * z)) z₀ :=
    analyticAt_const.mul (hφ_an.comp hg_an)
  rw [TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (n := -1) le_rfl hψ_an hcomp_eq,
    TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (n := -1) le_rfl hφ_an hφ_eq]
  simp

/-! ### Asymptotic limits as $y \to +\infty$ -/

private lemma tendsto_poisson_tsum {r : ℝ} (hr : 0 < r) {a : ℕ → ℂ} {L : ℂ}
    (ha_lim : Tendsto a atTop (𝓝 L)) :
    Tendsto
      (fun y : ℝ ↦ (Real.exp (-(r * y)) : ℂ) *
        ∑' m : ℕ, ((r * y : ℝ) : ℂ) ^ m / (m.factorial : ℂ) * a m)
      atTop (𝓝 L) := by
  have ha_diff_lim : Tendsto (fun m : ℕ ↦ ‖a m - L‖) atTop (𝓝 0) := by
    simpa only [← tendsto_iff_norm_sub_tendsto_zero] using ha_lim
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (ha_diff_lim.eventually (gt_mem_nhds zero_lt_one))
  let C : ℝ := max 1 (∑ m ∈ Finset.range M₀, ‖a m - L‖)
  have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have ha_bound : ∀ m : ℕ, ‖a m - L‖ ≤ C := fun m ↦ by
    rcases lt_or_ge m M₀ with hlt | hge
    · exact (Finset.single_le_sum (f := fun k ↦ ‖a k - L‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr hlt)).trans (le_max_right _ _)
    · exact (hM₀ m hge).le.trans (le_max_left _ _)
  let p : ℝ → ℕ → ℝ := fun y m ↦ Real.exp (-(r * y)) * (r * y) ^ m / (m.factorial : ℝ)
  have hp_hasSum : ∀ y : ℝ, HasSum (p y) 1 := fun y ↦ by
    have hs := NormedSpace.expSeries_div_hasSum_exp (r * y)
    rw [← Real.exp_eq_exp_ℝ] at hs
    have h := hs.mul_left (Real.exp (-(r * y)))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    exact h.congr_fun fun m ↦ by dsimp only [p]; ring
  have hp_nonneg : ∀ {y : ℝ}, 0 ≤ y → ∀ m : ℕ, 0 ≤ p y m := fun hy m ↦
    div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (mul_nonneg hr.le hy) m))
      (Nat.cast_nonneg _)
  have hp_tendsto : ∀ m : ℕ, Tendsto (fun y : ℝ ↦ p y m) atTop (𝓝 0) := fun m ↦ by
    have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
      (Tendsto.const_mul_atTop hr (tendsto_id : Tendsto (fun y : ℝ ↦ y) atTop atTop))).div_const
      (m.factorial : ℝ)
    rw [zero_div] at ht
    exact ht.congr fun y ↦ by dsimp only [Function.comp_def, id_eq, p]; ring
  have hfin_tend : ∀ k : ℕ, Tendsto (fun y : ℝ ↦ ∑ m ∈ Finset.range k, p y m) atTop (𝓝 0) :=
    fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => simpa only [Finset.sum_range_succ, add_zero] using ih.add (hp_tendsto k)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (ha_diff_lim.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp
    ((hfin_tend M).eventually (gt_mem_nhds (div_pos (half_pos hε) hC_pos)))
  refine ⟨max Y₀ 0, fun y hy ↦ ?_⟩
  have hy0 : 0 ≤ y := (le_max_right Y₀ 0).trans hy
  have hp_summ : Summable fun m : ℕ ↦ p y m := (hp_hasSum y).summable
  have hC_summ : Summable fun m : ℕ ↦ ((p y m : ℝ) : ℂ) * a m := by
    refine Summable.of_norm_bounded (hp_summ.mul_right (C + ‖L‖)) fun m ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nonneg hy0 m)]
    have ha_le : ‖a m‖ ≤ C + ‖L‖ := by
      simpa only [sub_add_cancel] using (norm_add_le (a m - L) L).trans
        (add_le_add (ha_bound m) le_rfl)
    exact mul_le_mul_of_nonneg_left ha_le (hp_nonneg hy0 m)
  have hL_hasSum : HasSum (fun m : ℕ ↦ ((p y m : ℝ) : ℂ) * L) L := by
    simpa only [Complex.ofReal_one, one_mul] using
      (Complex.hasSum_ofReal.mpr (hp_hasSum y)).mul_right L
  have hs_inner : Summable fun m : ℕ ↦ ((r * y : ℝ) : ℂ) ^ m / (m.factorial : ℂ) * a m := by
    refine (hC_summ.mul_left (Real.exp (r * y) : ℂ)).congr fun m ↦ ?_
    dsimp only [p]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_assoc', ← mul_assoc, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_mul]
    push_cast; rfl
  have hdiff_summ : Summable fun m : ℕ ↦ p y m * ‖a m - L‖ :=
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (hp_nonneg hy0 m) (norm_nonneg _))
      (fun m ↦ mul_le_mul_of_nonneg_left (ha_bound m) (hp_nonneg hy0 m)) (hp_summ.mul_right C)
  have hsub_eq : (Real.exp (-(r * y)) : ℂ) *
        (∑' m : ℕ, ((r * y : ℝ) : ℂ) ^ m / (m.factorial : ℂ) * a m) - L =
      ∑' m : ℕ, ((p y m : ℝ) : ℂ) * (a m - L) := by
    conv_lhs => rw [← hs_inner.tsum_mul_left, ← hL_hasSum.tsum_eq]
    have h1 : (∑' m : ℕ, (Real.exp (-(r * y)) : ℂ) *
          (((r * y : ℝ) : ℂ) ^ m / (m.factorial : ℂ) * a m)) =
        ∑' m : ℕ, ((p y m : ℝ) : ℂ) * a m := tsum_congr fun m ↦ by dsimp only [p]; push_cast; ring
    rw [h1, ← hC_summ.tsum_sub hL_hasSum.summable]
    exact tsum_congr fun m ↦ by ring
  have hnorm_tsum : ‖∑' m : ℕ, ((p y m : ℝ) : ℂ) * (a m - L)‖ ≤ ∑' m : ℕ, p y m * ‖a m - L‖ := by
    refine (norm_tsum_le_tsum_norm (hdiff_summ.congr fun m ↦ ?_)).trans_eq
      (tsum_congr fun m ↦ ?_) <;>
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nonneg hy0 m)]
  have hhead_lt : ∑ m ∈ Finset.range M, p y m * ‖a m - L‖ < ε / 2 := by
    refine (Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_left (ha_bound m) (hp_nonneg hy0 m)).trans_lt ?_
    rw [← Finset.sum_mul]
    exact (lt_div_iff₀ hC_pos).mp (hY₀ y ((le_max_left Y₀ 0).trans hy))
  have htail_le : ∑' m : ℕ, p y (m + M) * ‖a (m + M) - L‖ ≤ ε / 2 := by
    have h1 := (hdiff_summ.comp_injective (add_left_injective M)).tsum_le_tsum
      (fun m ↦ mul_le_mul_of_nonneg_left (hM (m + M) (by omega)).le (hp_nonneg hy0 _))
      ((hp_summ.comp_injective (add_left_injective M)).mul_right (ε / 2))
    rw [tsum_mul_right] at h1
    have hsum_le : ∑' m : ℕ, p y (m + M) ≤ 1 := by
      have hsp := hp_summ.sum_add_tsum_nat_add M
      rw [(hp_hasSum y).tsum_eq] at hsp
      linarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.range M) ↦ hp_nonneg hy0 m]
    exact h1.trans (by nlinarith [half_pos hε])
  rw [← hdiff_summ.sum_add_tsum_nat_add M] at hnorm_tsum
  rw [dist_eq_norm, hsub_eq]
  linarith

private lemma tendsto_shiftSeries_neg_atTop {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {f : ℂ → ℂ}
    {L : ℂ} (hf0 : ContinuousAt f 0) (hfL : f 0 = L) (z : ℂ) :
    Tendsto (fun y : ℝ ↦ shiftSeries θ f z (-y)) atTop (𝓝 L) := by
  have hpow : Tendsto (fun m : ℕ ↦ (θ : ℂ) ^ m * z) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
      rw [Complex.norm_real, Real.norm_of_nonneg hθ0.le]; exact hθ1)).mul_const z
  have ha_lim : Tendsto (fun m : ℕ ↦ f ((θ : ℂ) ^ m * z)) atTop (𝓝 L) := by
    simpa only [Function.comp_def, hfL] using hf0.tendsto.comp hpow
  refine (tendsto_poisson_tsum (div_pos hθ0 (sub_pos.mpr hθ1)) ha_lim).congr fun y ↦ ?_
  dsimp only [shiftSeries]
  have h1 : -(θ / (1 - θ) * y) = θ * (-y) / (1 - θ) := by ring
  have h2 : θ / (1 - θ) * y = -(θ * (-y) / (1 - θ)) := by ring
  rw [h1, h2]

private lemma tendsto_mul_exp_neg_atTop (z : ℂ) :
    Tendsto (fun y : ℝ ↦ z * (Real.exp (-y) : ℂ)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Complex.ofReal_zero, mul_zero] using
    tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto 0).comp
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot))

private lemma tendsto_const_mul_exp_mul_neg_atTop {θ : ℝ} (hθ : 1 < θ) {k : ℕ} (hk : 1 ≤ k)
    (a : ℂ) :
    Tendsto (fun y : ℝ ↦ a * (Real.exp (θ * (1 - θ ^ k) / (1 - θ) * (-y)) : ℂ))
      atTop (𝓝 0) := by
  have hbot : Tendsto (fun y : ℝ ↦ θ * (1 - θ ^ k) / (1 - θ) * (-y)) atTop atBot :=
    Tendsto.const_mul_atBot (one_sub_pow_div_one_sub_pos hθ hk) tendsto_neg_atTop_atBot
  simpa only [Function.comp_def, Complex.ofReal_zero, mul_zero] using
    tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto 0).comp
      (Real.tendsto_exp_atBot.comp hbot))

/-- For $\theta > 0$ and $z \in \mathbb{C}$ (outside $Z_\theta$ when $\theta < 1$),
$\lim_{y \to +\infty} \sin_\theta(z, -y) = 0$. -/
theorem tendsto_qSinShift_neg_atTop {θ : ℝ} (hθ : 0 < θ) {z : ℂ} (hz : θ < 1 → z ∉ qPoleSet θ) :
    Tendsto (fun y : ℝ ↦ qSinShift θ z (-y)) atTop (𝓝 0) := by
  rcases lt_trichotomy θ 1 with hlt | rfl | hgt
  · have hsin_at : ContinuousAt (qSin θ) 0 :=
      (analyticAt_qSin_of_notMem_qPoleSet hθ hlt (notMem_qPoleSet_of_norm_lt hθ hlt (by
        rw [norm_zero]; exact inv_pos.mpr (sub_pos.mpr hlt)))).continuousAt
    exact (tendsto_shiftSeries_neg_atTop hθ hlt hsin_at (qSin_zero θ) z).congr fun y ↦
      (qSinShift_of_lt_one hlt z (-y)).symm
  · simpa only [Function.comp_def, qSinShift_one, Complex.sin_zero] using
      (Complex.continuous_sin.tendsto 0).comp (tendsto_mul_exp_neg_atTop z)
  · have hbound : Summable fun j : ℕ ↦ ‖z‖ ^ (2 * j + 1) / QAnalogue.qFactorial θ (2 * j + 1) :=
      (summable_norm_qExp_of_one_le hgt.le z).comp_injective
        fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega
    have htend : ∀ j : ℕ, Tendsto
        (fun y : ℝ ↦ (-1 : ℂ) ^ j * z ^ (2 * j + 1) / QAnalogue.qFactorial (θ : ℂ) (2 * j + 1) *
          (Real.exp (θ * (1 - θ ^ (2 * j + 1)) / (1 - θ) * (-y)) : ℂ))
        atTop (𝓝 0) := fun j ↦ tendsto_const_mul_exp_mul_neg_atTop hgt (by omega) _
    have hdom : ∀ᶠ y : ℝ in atTop, ∀ j : ℕ,
        ‖(-1 : ℂ) ^ j * z ^ (2 * j + 1) / QAnalogue.qFactorial (θ : ℂ) (2 * j + 1) *
          (Real.exp (θ * (1 - θ ^ (2 * j + 1)) / (1 - θ) * (-y)) : ℂ)‖ ≤
          ‖z‖ ^ (2 * j + 1) / QAnalogue.qFactorial θ (2 * j + 1) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy j
      exact norm_gt_one_shift_term_le hgt (neg_nonpos.mpr hy) z j (2 * j + 1)
    simpa only [show (fun y : ℝ ↦ qSinShift θ z (-y)) = _ from
        funext fun y ↦ qSinShift_of_gt_one hgt z (-y), tsum_zero] using
      tendsto_tsum_of_dominated_convergence hbound htend hdom

/-- For $\theta > 0$ and $z \in \mathbb{C}$ (outside $Z_\theta$ when $\theta < 1$),
$\lim_{y \to +\infty} \cos_\theta(z, -y) = 1$. -/
theorem tendsto_qCosShift_neg_atTop {θ : ℝ} (hθ : 0 < θ) {z : ℂ} (hz : θ < 1 → z ∉ qPoleSet θ) :
    Tendsto (fun y : ℝ ↦ qCosShift θ z (-y)) atTop (𝓝 1) := by
  rcases lt_trichotomy θ 1 with hlt | rfl | hgt
  · have hcos_at : ContinuousAt (qCos θ) 0 :=
      (analyticAt_qCos_of_notMem_qPoleSet hθ hlt (notMem_qPoleSet_of_norm_lt hθ hlt (by
        rw [norm_zero]; exact inv_pos.mpr (sub_pos.mpr hlt)))).continuousAt
    exact (tendsto_shiftSeries_neg_atTop hθ hlt hcos_at (qCos_zero θ) z).congr fun y ↦
      (qCosShift_of_lt_one hlt z (-y)).symm
  · simpa only [Function.comp_def, qCosShift_one, Complex.cos_zero] using
      (Complex.continuous_cos.tendsto 0).comp (tendsto_mul_exp_neg_atTop z)
  · have hbound : Summable fun j : ℕ ↦ ‖z‖ ^ (2 * j) / QAnalogue.qFactorial θ (2 * j) :=
      (summable_norm_qExp_of_one_le hgt.le z).comp_injective (mul_right_injective₀ two_ne_zero)
    have htend : ∀ j : ℕ, Tendsto
        (fun y : ℝ ↦ (-1 : ℂ) ^ j * z ^ (2 * j) / QAnalogue.qFactorial (θ : ℂ) (2 * j) *
          (Real.exp (θ * (1 - θ ^ (2 * j)) / (1 - θ) * (-y)) : ℂ))
        atTop (𝓝 (if j = 0 then (1 : ℂ) else 0)) := fun j ↦ by
      cases j with
      | zero =>
        simp only [↓reduceIte, pow_zero, mul_one, QAnalogue.qFactorial_zero,
          div_one, sub_self, mul_zero, zero_div, zero_mul, Real.exp_zero, Complex.ofReal_one]
        exact tendsto_const_nhds
      | succ j =>
        simpa only [Nat.succ_ne_zero, ↓reduceIte] using
          tendsto_const_mul_exp_mul_neg_atTop hgt (by omega) _
    have hdom : ∀ᶠ y : ℝ in atTop, ∀ j : ℕ,
        ‖(-1 : ℂ) ^ j * z ^ (2 * j) / QAnalogue.qFactorial (θ : ℂ) (2 * j) *
          (Real.exp (θ * (1 - θ ^ (2 * j)) / (1 - θ) * (-y)) : ℂ)‖ ≤
          ‖z‖ ^ (2 * j) / QAnalogue.qFactorial θ (2 * j) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy j
      exact norm_gt_one_shift_term_le hgt (neg_nonpos.mpr hy) z j (2 * j)
    simpa only [show (fun y : ℝ ↦ qCosShift θ z (-y)) = _ from
        funext fun y ↦ qCosShift_of_gt_one hgt z (-y), tsum_ite_eq] using
      tendsto_tsum_of_dominated_convergence hbound htend hdom

end Papers.arxiv_2609_08794
