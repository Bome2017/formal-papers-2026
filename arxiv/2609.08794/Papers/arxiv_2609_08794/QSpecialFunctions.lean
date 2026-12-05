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

public import PaperLib.Analysis.QCalculus.QBinomial
public import Mathlib.Analysis.Meromorphic.Order

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

/-!
# $q$-Exponential and $q$-Trigonometric Functions

Formalizes the analytic continuation, product formulas, zero/pole structure, and basic symmetries
of $e_\theta$, $\cos_\theta$, and $\sin_\theta$ for $\theta > 0$, built directly on
`TauCeti.qPochhammer`, `TauCeti.qPochhammerInf`, `QAnalogue.qFactorial`, and
`QCalculus.hasSum_inv_qPochhammer_mul_pow`.

## Main declarations

- `qFactorial_eq_qPochhammer_div`, `qFactorial_inv_relation`: algebraic $q$-factorial identities.
- `qExp`, `qCos`, `qSin`: meromorphic ($0 < \theta < 1$) and entire ($\theta \ge 1$) $q$-exponential
  and $q$-trigonometric functions, with inversion, Euler, and conjugation identities.
- `qPolePos`, `qPoleNeg`, `qPoleSet`: simple-pole sequences $z_k^\pm$ and pole set $Z_\theta$.
- `hasSum_qExp_of_lt_one`, `not_summable_qExp_of_ge`, `qExp_eq_tprod_of_lt_one`,
  `qExp_ne_zero_of_lt_one`, `meromorphicOn_qExp_of_lt_one`, `analyticAt_qExp_of_lt_one`,
  `meromorphicOrderAt_qExp_pole_of_lt_one`, `qExp_re_pos_of_lt_one`: analytic properties of
  $e_\theta$ for $0 < \theta < 1$.
- `differentiable_qExp_of_gt_one`, `differentiable_qExp_of_one_le`,
  `hasSum_qExp_qPochhammer_of_gt_one`, `hasSum_qExp_of_gt_one`, `hasSum_qExp_of_one_le`,
  `qExp_eq_tprod_of_gt_one`, `qExp_eq_zero_iff_of_gt_one`, `analyticOrderAt_qExp_zero_of_gt_one`:
  entireness, power series, product formula, and simple zeros of $e_\theta$ for $\theta \ge 1$.

## Source correspondence

Corresponds to Section 1.1 (lines 142--162) and Section 2.2 (`\label{sec:auxiliaryqexpetc}`:
`\label{e_theta_singularities_thetale1}`, `\label{e_theta_entire_thetage1}`, `\label{sin_sum_e}`,
`\label{def_zk}`) of `arXiv:2609.08794`.

-/

public section

namespace Papers.arxiv_2609_08794

open Filter Set Topology Complex

/-! ### Algebraic $q$-factorial identities -/

/-- Closed-form quotient representation $[n]_q! = (q; q)_n / (1 - q)^n$ over a field for
$q \ne 1$. -/
lemma qFactorial_eq_qPochhammer_div {K : Type*} [Field K] {q : K} (hq : q ≠ 1) (n : ℕ) :
    QAnalogue.qFactorial q n = TauCeti.qPochhammer q q n / (1 - q) ^ n := by
  have h1q : (1 - q) ^ n ≠ 0 := pow_ne_zero n (sub_ne_zero.mpr hq.symm)
  rw [QCalculus.qPochhammer_self_eq_one_sub_pow_mul_qFactorial, mul_div_cancel_left₀ _ h1q]

private lemma qInt_inv_relation {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (n : ℕ) :
    QAnalogue.qInt q (n + 1) = q ^ n * QAnalogue.qInt q⁻¹ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [QAnalogue.qInt_succ q (n + 1), QAnalogue.qInt_succ' q⁻¹ (n + 1), ih, pow_succ]
    field_simp [hq]
    ring

/-- Inversion identity $[n]_q! = q^{n(n-1)/2} [n]_{q^{-1}}!$ over a field for $q \ne 0$. -/
lemma qFactorial_inv_relation {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (n : ℕ) :
    QAnalogue.qFactorial q n = q ^ (n * (n - 1) / 2) * QAnalogue.qFactorial q⁻¹ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [QAnalogue.qFactorial_succ, QAnalogue.qFactorial_succ, ih, qInt_inv_relation hq n]
    have hexp : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
      cases n with
      | zero => simp
      | succ m =>
        have h : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        rw [Nat.add_sub_cancel, h, Nat.add_mul_div_left _ _ two_pos]
    rw [Nat.add_sub_cancel, hexp, pow_add]
    ring

/-! ### Core definitions: $e_\theta$, $\cos_\theta$, $\sin_\theta$, and pole set $Z_\theta$ -/

/-- The $q$-exponential function $e_\theta(z)$ extended to $\mathbb{C}$:
- for $\theta < 1$, $(z(1 - \theta); \theta)_\infty^{-1}$ (meromorphic continuation of
  $\sum_{n=0}^\infty z^n / [n]_\theta!$ when $0 < \theta < 1$);
- for $\theta = 1$, $\exp(z)$;
- for $\theta > 1$, $(-z(1 - \theta^{-1}); \theta^{-1})_\infty$ (entire). -/
noncomputable def qExp (θ : ℝ) (z : ℂ) : ℂ :=
  if θ < 1 then
    (TauCeti.qPochhammerInf (z * (1 - (θ : ℂ))) (θ : ℂ))⁻¹
  else if θ = 1 then
    Complex.exp z
  else
    TauCeti.qPochhammerInf (-z * (1 - ((θ⁻¹ : ℝ) : ℂ))) ((θ⁻¹ : ℝ) : ℂ)

lemma qExp_def (θ : ℝ) (z : ℂ) :
    qExp θ z =
      if θ < 1 then
        (TauCeti.qPochhammerInf (z * (1 - (θ : ℂ))) (θ : ℂ))⁻¹
      else if θ = 1 then
        Complex.exp z
      else
        TauCeti.qPochhammerInf (-z * (1 - ((θ⁻¹ : ℝ) : ℂ))) ((θ⁻¹ : ℝ) : ℂ) := by
  unfold qExp; rfl

lemma qExp_of_lt_one {θ : ℝ} (hθ : θ < 1) (z : ℂ) :
    qExp θ z = (TauCeti.qPochhammerInf (z * (1 - (θ : ℂ))) (θ : ℂ))⁻¹ := by
  simp [qExp_def, hθ]

@[simp]
lemma qExp_one (z : ℂ) : qExp 1 z = Complex.exp z := by
  simp [qExp_def]

lemma qExp_of_gt_one {θ : ℝ} (hθ : 1 < θ) (z : ℂ) :
    qExp θ z = TauCeti.qPochhammerInf (-z * (1 - ((θ⁻¹ : ℝ) : ℂ))) ((θ⁻¹ : ℝ) : ℂ) := by
  simp [qExp_def, not_lt.mpr hθ.le, ne_of_gt hθ]

@[simp]
lemma qExp_zero (θ : ℝ) : qExp θ 0 = 1 := by
  rw [qExp_def]
  split_ifs <;> simp

/-- Unconditional inversion identity $e_\theta(z) = (e_{\theta^{-1}}(-z))^{-1}$ for $\theta > 0$
and all $z \in \mathbb{C}$. -/
lemma qExp_eq_inv_qExp_inv {θ : ℝ} (hθ : 0 < θ) (z : ℂ) :
    qExp θ z = (qExp θ⁻¹ (-z))⁻¹ := by
  rcases lt_trichotomy θ 1 with hlt | rfl | hgt
  · have hinv : 1 < θ⁻¹ := one_lt_inv₀ hθ |>.mpr hlt
    rw [qExp_of_lt_one hlt, qExp_of_gt_one hinv, neg_neg, inv_inv]
  · simp [Complex.exp_neg]
  · have hinv : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    rw [qExp_of_gt_one hgt, qExp_of_lt_one hinv, inv_inv]

/-- Reciprocal identity $e_\theta(z) e_{\theta^{-1}}(-z) = 1$ for $\theta > 0$ whenever
$e_{\theta^{-1}}(-z) \ne 0$. -/
lemma qExp_mul_qExp_inv_neg {θ : ℝ} (hθ : 0 < θ) {z : ℂ} (hz : qExp θ⁻¹ (-z) ≠ 0) :
    qExp θ z * qExp θ⁻¹ (-z) = 1 := by
  rw [qExp_eq_inv_qExp_inv hθ z, inv_mul_cancel₀ hz]

/-- Conjugation equivariance $\overline{e_\theta(z)} = e_\theta(\bar z)$ for $\theta > 0$. -/
lemma qExp_conj {θ : ℝ} (hθ : 0 < θ) (z : ℂ) : star (qExp θ z) = qExp θ (star z) := by
  rcases lt_trichotomy θ 1 with hlt | rfl | hgt
  · have hq : ‖(θ : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hθ.le]; exact hlt
    rw [qExp_of_lt_one hlt, qExp_of_lt_one hlt, star_inv₀, TauCeti.star_qPochhammerInf hq]
    simp
  · simp [← Complex.exp_conj]
  · have hinv0 : 0 < θ⁻¹ := inv_pos.mpr hθ
    have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    have hq : ‖((θ⁻¹ : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hinv0.le]; exact hinv1
    rw [qExp_of_gt_one hgt, qExp_of_gt_one hgt, TauCeti.star_qPochhammerInf hq]
    simp

/-- On the real axis, $e_\theta(x)$ is real-valued for $\theta > 0$. -/
lemma qExp_real_im_zero {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : (qExp θ (x : ℂ)).im = 0 := by
  have h := qExp_conj hθ (x : ℂ)
  simp only [Complex.star_def, Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h

/-- The $q$-cosine function $\cos_\theta(z) = (e_\theta(iz) + e_\theta(-iz)) / 2$. -/
noncomputable def qCos (θ : ℝ) (z : ℂ) : ℂ :=
  (qExp θ (I * z) + qExp θ (-I * z)) / 2

/-- The $q$-sine function $\sin_\theta(z) = (e_\theta(iz) - e_\theta(-iz)) / (2i)$. -/
noncomputable def qSin (θ : ℝ) (z : ℂ) : ℂ :=
  (qExp θ (I * z) - qExp θ (-I * z)) / (2 * I)

lemma qCos_def (θ : ℝ) (z : ℂ) :
    qCos θ z = (qExp θ (I * z) + qExp θ (-I * z)) / 2 := by
  unfold qCos; rfl

lemma qSin_def (θ : ℝ) (z : ℂ) :
    qSin θ z = (qExp θ (I * z) - qExp θ (-I * z)) / (2 * I) := by
  unfold qSin; rfl

@[simp]
lemma qCos_zero (θ : ℝ) : qCos θ 0 = 1 := by
  simp [qCos_def]

@[simp]
lemma qSin_zero (θ : ℝ) : qSin θ 0 = 0 := by
  simp [qSin_def]

@[simp]
lemma qCos_neg (θ : ℝ) (z : ℂ) : qCos θ (-z) = qCos θ z := by
  simp only [qCos_def, mul_neg, neg_mul, neg_neg, add_comm]

@[simp]
lemma qSin_neg (θ : ℝ) (z : ℂ) : qSin θ (-z) = -qSin θ z := by
  simp only [qSin_def, mul_neg, neg_mul, neg_neg]
  ring

@[simp]
lemma qCos_one (z : ℂ) : qCos 1 z = Complex.cos z := by
  rw [qCos_def, qExp_one, qExp_one, Complex.cos]
  congr 1
  ring_nf

@[simp]
lemma qSin_one (z : ℂ) : qSin 1 z = Complex.sin z := by
  rw [qSin_def, qExp_one, qExp_one, Complex.sin]
  have h1 : Complex.exp (-z * I) = Complex.exp (-I * z) := by rw [neg_mul, mul_comm z I, ← neg_mul]
  have h2 : Complex.exp (z * I) = Complex.exp (I * z) := by rw [mul_comm]
  have h3 : Complex.exp (-(I * z)) = Complex.exp (-I * z) := by rw [neg_mul]
  rw [h1, h2]
  field_simp [Complex.I_ne_zero]
  rw [h3]
  linear_combination (Complex.exp (I * z) - Complex.exp (-I * z)) * Complex.I_sq

/-- Euler relation $e_\theta(iz) = \cos_\theta(z) + i \sin_\theta(z)$. -/
lemma qExp_I_mul (θ : ℝ) (z : ℂ) : qExp θ (I * z) = qCos θ z + I * qSin θ z := by
  rw [qCos_def, qSin_def]
  field_simp [Complex.I_ne_zero]
  ring

/-- Conjugate Euler relation $e_\theta(-iz) = \cos_\theta(z) - i \sin_\theta(z)$. -/
lemma qExp_neg_I_mul (θ : ℝ) (z : ℂ) : qExp θ (-I * z) = qCos θ z - I * qSin θ z := by
  rw [qCos_def, qSin_def]
  field_simp [Complex.I_ne_zero]
  ring

/-- Conjugation equivariance $\overline{\cos_\theta(z)} = \cos_\theta(\bar z)$ for $\theta > 0$. -/
lemma qCos_conj {θ : ℝ} (hθ : 0 < θ) (z : ℂ) : star (qCos θ z) = qCos θ (star z) := by
  rw [qCos_def, qCos_def, star_div₀, star_add, qExp_conj hθ, qExp_conj hθ]
  simp only [star_mul', Complex.star_def, Complex.conj_I, star_neg, neg_neg, Complex.conj_ofNat,
    neg_mul, add_comm]

/-- Conjugation equivariance $\overline{\sin_\theta(z)} = \sin_\theta(\bar z)$ for $\theta > 0$. -/
lemma qSin_conj {θ : ℝ} (hθ : 0 < θ) (z : ℂ) : star (qSin θ z) = qSin θ (star z) := by
  rw [qSin_def, qSin_def, star_div₀, star_sub, qExp_conj hθ, qExp_conj hθ]
  simp only [star_mul', Complex.star_def, Complex.conj_I, star_neg, neg_neg, Complex.conj_ofNat,
    neg_mul, mul_neg]
  ring

/-- On the real axis, $\cos_\theta(x)$ is real-valued for $\theta > 0$. -/
lemma qCos_real_im_zero {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : (qCos θ (x : ℂ)).im = 0 := by
  have h := qCos_conj hθ (x : ℂ)
  simp only [Complex.star_def, Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h

/-- On the real axis, $\sin_\theta(x)$ is real-valued for $\theta > 0$. -/
lemma qSin_real_im_zero {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : (qSin θ (x : ℂ)).im = 0 := by
  have h := qSin_conj hθ (x : ℂ)
  simp only [Complex.star_def, Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h

/-- Positive-imaginary simple pole $z_k^+ = i / ((1 - \theta) \theta^k)$ of $\sin_\theta$ and
$\cos_\theta$ for $0 < \theta < 1$. -/
noncomputable def qPolePos (θ : ℝ) (k : ℕ) : ℂ :=
  I / ((1 - (θ : ℂ)) * (θ : ℂ) ^ k)

/-- Negative-imaginary simple pole $z_k^- = -i / ((1 - \theta) \theta^k)$ of $\sin_\theta$ and
$\cos_\theta$ for $0 < \theta < 1$. -/
noncomputable def qPoleNeg (θ : ℝ) (k : ℕ) : ℂ :=
  -I / ((1 - (θ : ℂ)) * (θ : ℂ) ^ k)

/-- The pole set $Z_\theta = \{z_k^+, z_k^- : k \in \mathbb{N}\}$ of $\sin_\theta$ and
$\cos_\theta$ for $0 < \theta < 1$. -/
def qPoleSet (θ : ℝ) : Set ℂ :=
  {w | ∃ k : ℕ, w = qPolePos θ k ∨ w = qPoleNeg θ k}

lemma qPolePos_def (θ : ℝ) (k : ℕ) : qPolePos θ k = I / ((1 - (θ : ℂ)) * (θ : ℂ) ^ k) := by
  unfold qPolePos; rfl

lemma qPoleNeg_def (θ : ℝ) (k : ℕ) : qPoleNeg θ k = -I / ((1 - (θ : ℂ)) * (θ : ℂ) ^ k) := by
  unfold qPoleNeg; rfl

lemma qPoleNeg_eq_neg_qPolePos (θ : ℝ) (k : ℕ) : qPoleNeg θ k = -qPolePos θ k := by
  rw [qPoleNeg_def, qPolePos_def, neg_div]

lemma qPoleSet_def (θ : ℝ) : qPoleSet θ = {w | ∃ k : ℕ, w = qPolePos θ k ∨ w = qPoleNeg θ k} := by
  unfold qPoleSet; rfl

@[simp]
lemma mem_qPoleSet_iff (θ : ℝ) (w : ℂ) :
    w ∈ qPoleSet θ ↔ ∃ k : ℕ, w = qPolePos θ k ∨ w = qPoleNeg θ k := by
  rw [qPoleSet_def]; rfl

lemma qPolePos_mem_qPoleSet (θ : ℝ) (k : ℕ) : qPolePos θ k ∈ qPoleSet θ :=
  ⟨k, Or.inl rfl⟩

lemma qPoleNeg_mem_qPoleSet (θ : ℝ) (k : ℕ) : qPoleNeg θ k ∈ qPoleSet θ :=
  ⟨k, Or.inr rfl⟩

lemma norm_qPolePos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (k : ℕ) :
    ‖qPolePos θ k‖ = ((1 - θ) * θ ^ k)⁻¹ := by
  rw [qPolePos_def, norm_div, Complex.norm_I, one_div, norm_mul, norm_pow,
    show (1 - (θ : ℂ)) = ((1 - θ : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hθ1.le), Real.norm_of_nonneg hθ0.le]

lemma norm_qPoleNeg {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (k : ℕ) :
    ‖qPoleNeg θ k‖ = ((1 - θ) * θ ^ k)⁻¹ := by
  rw [qPoleNeg_eq_neg_qPolePos, norm_neg, norm_qPolePos hθ0 hθ1]

lemma norm_ge_of_mem_qPoleSet {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {w : ℂ} (hw : w ∈ qPoleSet θ) :
    (1 - θ)⁻¹ ≤ ‖w‖ := by
  obtain ⟨k, rfl | rfl⟩ := hw
  · rw [norm_qPolePos hθ0 hθ1]
    exact inv_anti₀ (mul_pos (sub_pos.mpr hθ1) (pow_pos hθ0 k))
      (mul_le_of_le_one_right (sub_pos.mpr hθ1).le (pow_le_one₀ hθ0.le hθ1.le))
  · rw [norm_qPoleNeg hθ0 hθ1]
    exact inv_anti₀ (mul_pos (sub_pos.mpr hθ1) (pow_pos hθ0 k))
      (mul_le_of_le_one_right (sub_pos.mpr hθ1).le (pow_le_one₀ hθ0.le hθ1.le))

lemma notMem_qPoleSet_of_norm_lt {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {z : ℂ}
    (hz : ‖z‖ < (1 - θ)⁻¹) : z ∉ qPoleSet θ := fun h ↦
  not_lt_of_ge (norm_ge_of_mem_qPoleSet hθ0 hθ1 h) hz

lemma ofReal_notMem_qPoleSet {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (x : ℝ) :
    (x : ℂ) ∉ qPoleSet θ := by
  rintro ⟨k, h | h⟩
  · have him := congr_arg Complex.im h
    rw [Complex.ofReal_im, qPolePos_def,
      show (1 - (θ : ℂ)) * (θ : ℂ) ^ k = (((1 - θ) * θ ^ k : ℝ) : ℂ) by push_cast; rfl,
      div_ofReal_im, Complex.I_im] at him
    have hpos : 0 < (1 - θ) * θ ^ k := mul_pos (sub_pos.mpr hθ1) (pow_pos hθ0 k)
    exact absurd him.symm (div_ne_zero one_ne_zero hpos.ne')
  · have him := congr_arg Complex.im h
    rw [Complex.ofReal_im, qPoleNeg_def,
      show (1 - (θ : ℂ)) * (θ : ℂ) ^ k = (((1 - θ) * θ ^ k : ℝ) : ℂ) by push_cast; rfl,
      div_ofReal_im, Complex.neg_im, Complex.I_im] at him
    have hpos : 0 < (1 - θ) * θ ^ k := mul_pos (sub_pos.mpr hθ1) (pow_pos hθ0 k)
    exact absurd him.symm (div_ne_zero (neg_ne_zero.mpr one_ne_zero) hpos.ne')

/-! ### Infinite $q$-Pochhammer helpers: zeros, simple factorization, and Euler's second identity -/

private lemma qPochhammerInf_eq_tprod {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜) :
    TauCeti.qPochhammerInf a q = ∏' n : ℕ, (1 - a * q ^ n) := by
  have hm : Multipliable fun n : ℕ ↦ 1 - a * q ^ (n + 1) :=
    (TauCeti.multipliable_one_sub_pow_mul hq a).congr fun n ↦ by ring
  rw [tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - a * q ^ n) hm, pow_zero, mul_one,
    TauCeti.qPochhammerInf_def]
  congr 1
  exact tprod_congr fun n ↦ by ring

private lemma multipliable_one_sub_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜) :
    Multipliable fun n : ℕ ↦ 1 - a * q ^ n := by
  refine multipliable_one_sub_of_summable ?_
  simpa only [norm_mul, norm_pow] using
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖a‖

private lemma qPochhammerInf_eq_zero_iff {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (a : 𝕜) :
    TauCeti.qPochhammerInf a q = 0 ↔ ∃ n : ℕ, a * q ^ n = 1 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    exact TauCeti.qPochhammerInf_ne_zero hq hne h
  · rintro ⟨n, hn⟩
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a (n + 1),
      TauCeti.qPochhammer_eq_zero_iff.mpr ⟨n, Nat.lt_succ_self n, hn⟩, zero_mul]

private lemma qPochhammerInf_ofReal {q : ℝ} (hq : |q| < 1) (a : ℝ) :
    TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) = ((TauCeti.qPochhammerInf a q : ℝ) : ℂ) := by
  have hqR : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  have hqC : ‖(q : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have h1 : Tendsto (fun m ↦ ((TauCeti.qPochhammer a q m : ℝ) : ℂ)) atTop
      (𝓝 ((TauCeti.qPochhammerInf a q : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (TauCeti.tendsto_qPochhammer hqR a)
  have h2 : Tendsto (fun m ↦ TauCeti.qPochhammer (a : ℂ) (q : ℂ) m) atTop
      (𝓝 (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ))) :=
    TauCeti.tendsto_qPochhammer hqC (a : ℂ)
  have heq : ∀ m, TauCeti.qPochhammer (a : ℂ) (q : ℂ) m = ((TauCeti.qPochhammer a q m : ℝ) : ℂ) :=
    fun m ↦ (TauCeti.map_qPochhammer Complex.ofRealHom a q m).symm
  exact tendsto_nhds_unique (h2.congr heq) h1

private lemma differentiable_qPochhammer (q : ℂ) (n : ℕ) :
    Differentiable ℂ fun w : ℂ ↦ TauCeti.qPochhammer w q n := by
  induction n with
  | zero =>
    simpa only [TauCeti.qPochhammer_zero] using differentiable_const (1 : ℂ)
  | succ k ih =>
    have hsucc : (fun w : ℂ ↦ TauCeti.qPochhammer w q (k + 1)) =
        fun w ↦ TauCeti.qPochhammer w q k * (1 - w * q ^ k) :=
      funext fun w ↦ TauCeti.qPochhammer_succ w q k
    rw [hsucc]
    exact ih.mul ((differentiable_const 1).sub (differentiable_id.mul_const _))

/-- Local linear factorization of `w ↦ qPochhammerInf w q` at a zero `w₀` with `w₀ * q^n = 1`. -/
private lemma qPochhammerInf_simple_zero_factor {q w₀ : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {n : ℕ} (hw₀ : w₀ * q ^ n = 1) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g w₀ ≠ 0 ∧
      ∀ w : ℂ, TauCeti.qPochhammerInf w q = (w - w₀) * g w := by
  refine ⟨fun w ↦ -(q ^ n) * TauCeti.qPochhammer w q n *
      TauCeti.qPochhammerInf (w * q ^ (n + 1)) q, ?_, ?_, ?_⟩
  · have h1 := differentiable_qPochhammer q n
    have h2 : Differentiable ℂ fun w : ℂ ↦ TauCeti.qPochhammerInf (w * q ^ (n + 1)) q :=
      (TauCeti.differentiable_qPochhammerInf_left hq1).comp (differentiable_id.mul_const _)
    exact ((differentiable_const _).mul h1).mul h2
  · refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero n hq0)) ?_) ?_
    · rw [TauCeti.qPochhammer_ne_zero_iff]
      intro k hk heq
      have hmul : w₀ * q ^ k * q ^ (n - k) = 1 := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hk.le, hw₀]
      rw [heq, one_mul] at hmul
      have hlt : ‖q ^ (n - k)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (Nat.sub_ne_zero_of_lt hk)
      rw [hmul, norm_one] at hlt
      exact lt_irrefl 1 hlt
    · have hval : w₀ * q ^ (n + 1) = q := by
        rw [pow_succ, ← mul_assoc, hw₀, one_mul]
      rw [hval]
      exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hq1
  · intro w
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq1 w (n + 1), TauCeti.qPochhammer_succ]
    have hlin : 1 - w * q ^ n = (w - w₀) * -(q ^ n) := by
      linear_combination -hw₀
    rw [hlin]
    ring

/-- Euler's second $q$-exponential series: for `‖q‖ < 1` in `ℂ`,
$\sum_{n=0}^\infty q^{n(n-1)/2} (-w)^n / (q; q)_n = (w; q)_\infty$. -/
private lemma hasSum_euler_second_qExp {q : ℂ} (hq : ‖q‖ < 1) (w : ℂ) :
    HasSum (fun n : ℕ ↦ q ^ (n * (n - 1) / 2) * (-w) ^ n / TauCeti.qPochhammer q q n)
      (TauCeti.qPochhammerInf w q) := by
  have hchoose : ∀ n : ℕ, n * (n - 1) / 2 = n.choose 2 := fun n ↦ (Nat.choose_two_right n).symm
  have hsumm_norm : ∀ u : ℂ, Summable fun n : ℕ ↦
      ‖q ^ (n * (n - 1) / 2) * (-u) ^ n / TauCeti.qPochhammer q q n‖ := fun u ↦ by
    have h0 := QCalculus.summable_norm_basicHypergeomTerm_of_le (r := 0) (s := 0) le_rfl ![]
      (b := ![]) hq (fun j ↦ Fin.elim0 j) (-u)
    refine h0.congr fun n ↦ ?_
    rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_zero, mul_one, one_div]
    simp only [Nat.cast_zero, add_zero, sub_zero, zpow_one, norm_mul, norm_div, norm_inv,
      norm_pow, norm_neg, norm_one, one_pow, one_mul, hchoose]
    ring
  have hsumm : ∀ u : ℂ, Summable fun n : ℕ ↦
      q ^ (n * (n - 1) / 2) * (-u) ^ n / TauCeti.qPochhammer q q n := fun u ↦ (hsumm_norm u).of_norm
  let F : ℂ → ℂ := fun u ↦ ∑' n : ℕ, q ^ (n * (n - 1) / 2) * (-u) ^ n / TauCeti.qPochhammer q q n
  have hfeq : ∀ u : ℂ, F u = (1 - u) * F (q * u) := fun u ↦ by
    have hsub : F u - F (q * u) = -u * F (q * u) := by
      change (∑' n : ℕ, q ^ (n * (n - 1) / 2) * (-u) ^ n / TauCeti.qPochhammer q q n) -
          (∑' n : ℕ, q ^ (n * (n - 1) / 2) * (-(q * u)) ^ n / TauCeti.qPochhammer q q n) =
        -u * ∑' n : ℕ, q ^ (n * (n - 1) / 2) * (-(q * u)) ^ n / TauCeti.qPochhammer q q n
      rw [← (hsumm u).tsum_sub (hsumm (q * u)),
        ((hsumm u).sub (hsumm (q * u))).tsum_eq_zero_add]
      simp only [pow_zero, mul_one, TauCeti.qPochhammer_zero, div_one, sub_self, zero_add]
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      have h1q : 1 - q ^ (m + 1) ≠ 0 := by
        intro h
        have hlt : ‖q ^ (m + 1)‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
        rw [← sub_eq_zero.mp h, norm_one] at hlt
        exact lt_irrefl 1 hlt
      have hqqm : TauCeti.qPochhammer q q m ≠ 0 :=
        QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m
      have hexp : (m + 1) * (m + 1 - 1) / 2 = m * (m - 1) / 2 + m := by
        rw [hchoose (m + 1), hchoose m, Nat.choose_succ_succ' m 1, Nat.choose_one_right, add_comm]
      rw [hexp, pow_add, TauCeti.qPochhammer_succ, ← pow_succ' q m,
        show (-(q * u)) ^ (m + 1) = q ^ (m + 1) * (-u) ^ (m + 1) by rw [← mul_pow]; ring_nf,
        show (-(q * u)) ^ m = q ^ m * (-u) ^ m by rw [← mul_pow]; ring_nf,
        pow_succ (-u) m]
      field_simp [hqqm, h1q]
      ring
    linear_combination hsub
  have hiter : ∀ N : ℕ, F w = TauCeti.qPochhammer w q N * F (q ^ N * w) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [ih, hfeq (q ^ N * w), TauCeti.qPochhammer_succ, mul_assoc, mul_comm w (q ^ N),
        show q * (q ^ N * w) = q ^ (N + 1) * w by rw [pow_succ']; ring]
  have hF_tendsto : Tendsto (fun N : ℕ ↦ F (q ^ N * w)) atTop (𝓝 1) := by
    have htail_sum : Summable fun m : ℕ ↦
        ‖q ^ ((m + 1) * m / 2) / TauCeti.qPochhammer q q (m + 1)‖ := by
      have h1 := (hsumm_norm 1).comp_injective Nat.succ_injective
      refine h1.congr fun m ↦ ?_
      simp [norm_pow]
    set S : ℝ := ∑' m : ℕ, ‖q ^ ((m + 1) * m / 2) / TauCeti.qPochhammer q q (m + 1)‖
    have hqN : Tendsto (fun N : ℕ ↦ q ^ N * w) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const w
    have hqN_norm : Tendsto (fun N : ℕ ↦ ‖q ^ N * w‖) atTop (𝓝 0) := by
      simpa using hqN.norm
    have hbound : Tendsto (fun N : ℕ ↦ ‖q ^ N * w‖ * S) atTop (𝓝 0) := by
      simpa using hqN_norm.mul_const S
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
    filter_upwards [hqN_norm.eventually (gt_mem_nhds zero_lt_one)] with N hN
    set u := q ^ N * w
    have hu : ‖u‖ ≤ 1 := hN.le
    change ‖(∑' n : ℕ, q ^ (n * (n - 1) / 2) * (-u) ^ n / TauCeti.qPochhammer q q n) - 1‖ ≤
      ‖u‖ * S
    rw [(hsumm u).tsum_eq_zero_add]
    simp only [Nat.zero_mul, Nat.zero_div, pow_zero, mul_one, TauCeti.qPochhammer_zero, div_one,
      add_sub_cancel_left]
    have hsplit : (∑' m : ℕ, q ^ ((m + 1) * (m + 1 - 1) / 2) * (-u) ^ (m + 1) /
        TauCeti.qPochhammer q q (m + 1)) =
        (-u) * ∑' m : ℕ, q ^ ((m + 1) * m / 2) * (-u) ^ m / TauCeti.qPochhammer q q (m + 1) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun m ↦ by rw [Nat.add_sub_cancel, pow_succ']; ring
    rw [hsplit, norm_mul (-u), norm_neg]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg u)
    have hle : ∀ m : ℕ, ‖q ^ ((m + 1) * m / 2) * (-u) ^ m / TauCeti.qPochhammer q q (m + 1)‖ ≤
        ‖q ^ ((m + 1) * m / 2) / TauCeti.qPochhammer q q (m + 1)‖ := fun m ↦ by
      rw [norm_div, norm_mul, norm_pow (-u), norm_neg, norm_div]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg u) hu)) (norm_nonneg _)
    have hs_inner : Summable fun m : ℕ ↦
        ‖q ^ ((m + 1) * m / 2) * (-u) ^ m / TauCeti.qPochhammer q q (m + 1)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle htail_sum
    exact (norm_tsum_le_tsum_norm hs_inner).trans (hs_inner.tsum_le_tsum hle htail_sum)
  have hprod := (TauCeti.tendsto_qPochhammer hq w).mul hF_tendsto
  rw [mul_one] at hprod
  have hconst : Tendsto (fun _ : ℕ ↦ F w) atTop (𝓝 (TauCeti.qPochhammerInf w q)) :=
    hprod.congr fun N ↦ (hiter N).symm
  have hFeq : F w = TauCeti.qPochhammerInf w q := tendsto_nhds_unique tendsto_const_nhds hconst
  exact hFeq ▸ (hsumm w).hasSum

/-! ### Lemma 2.6 ($0 < \theta < 1$) and Lemma 2.7 ($\theta > 1$) -/

/-- For $0 < \theta < 1$ and $|z| < (1 - \theta)^{-1}$, the power series
$\sum_{n=0}^\infty z^n / [n]_\theta!$ sums to $e_\theta(z)$. -/
theorem hasSum_qExp_of_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {z : ℂ}
    (hz : ‖z‖ < (1 - θ)⁻¹) :
    HasSum (fun n : ℕ ↦ z ^ n / QAnalogue.qFactorial (θ : ℂ) n) (qExp θ z) := by
  have hq : ‖(θ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hθ0.le]; exact hθ1
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
  have ht : ‖z * (1 - (θ : ℂ))‖ < 1 := by
    rw [norm_mul, show 1 - (θ : ℂ) = ((1 - θ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg h1θ_pos.le]
    exact (lt_div_iff₀ h1θ_pos).mp (by simpa [one_div] using hz)
  have h := QCalculus.hasSum_inv_qPochhammer_mul_pow hq ht
  rw [one_div, ← qExp_of_lt_one hθ1] at h
  have hθ_ne : (θ : ℂ) ≠ 1 := by exact_mod_cast hθ1.ne
  refine h.congr_fun fun n ↦ ?_
  rw [qFactorial_eq_qPochhammer_div hθ_ne, div_div_eq_mul_div, mul_pow]

/-- Sharpness of the radius of convergence: for $0 < \theta < 1$ and $(1 - \theta)^{-1} \le |z|$,
the power series $\sum_{n=0}^\infty z^n / [n]_\theta!$ is not summable. -/
theorem not_summable_qExp_of_ge {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {z : ℂ}
    (hz : (1 - θ)⁻¹ ≤ ‖z‖) :
    ¬ Summable (fun n : ℕ ↦ z ^ n / QAnalogue.qFactorial (θ : ℂ) n) := by
  have hq : ‖(θ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hθ0.le]; exact hθ1
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
  have ht : 1 ≤ ‖z * (1 - (θ : ℂ))‖ := by
    rw [norm_mul, show 1 - (θ : ℂ) = ((1 - θ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg h1θ_pos.le]
    exact (inv_le_iff_one_le_mul₀ h1θ_pos).mp hz
  have hnot := QCalculus.not_summable_qBinomial_of_one_le_norm (a := (0 : ℂ)) hq ht (by simp)
  have hθ_ne : (θ : ℂ) ≠ 1 := by exact_mod_cast hθ1.ne
  intro hs
  refine hnot (hs.congr fun n ↦ ?_)
  rw [TauCeti.qPochhammer_zero_left, one_div_mul_eq_div, qFactorial_eq_qPochhammer_div hθ_ne,
    div_div_eq_mul_div, mul_pow]

/-- Infinite product representation of $e_\theta(z)$ away from its poles for $0 < \theta < 1$. -/
theorem qExp_eq_tprod_of_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {z : ℂ}
    (hz : ∀ n : ℕ, z ≠ ((1 - (θ : ℂ)) * (θ : ℂ) ^ n)⁻¹) :
    qExp θ z = ∏' n : ℕ, (1 - z * (1 - (θ : ℂ)) * (θ : ℂ) ^ n)⁻¹ := by
  have hq : ‖(θ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hθ0.le]; exact hθ1
  have hne : TauCeti.qPochhammerInf (z * (1 - (θ : ℂ))) (θ : ℂ) ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero hq fun n heq ↦ hz n ?_
    rw [mul_assoc] at heq
    exact eq_inv_of_mul_eq_one_left heq
  have hprod : HasProd (fun n : ℕ ↦ 1 - z * (1 - (θ : ℂ)) * (θ : ℂ) ^ n)
      (TauCeti.qPochhammerInf (z * (1 - (θ : ℂ))) (θ : ℂ)) := by
    rw [qPochhammerInf_eq_tprod hq]
    exact (multipliable_one_sub_mul_pow hq _).hasProd
  have hinv : HasProd (fun n : ℕ ↦ (1 - z * (1 - (θ : ℂ)) * (θ : ℂ) ^ n)⁻¹)
      (TauCeti.qPochhammerInf (z * (1 - (θ : ℂ))) (θ : ℂ))⁻¹ := by
    rw [HasProd] at hprod ⊢
    simpa only [Finset.prod_inv_distrib] using hprod.inv₀ hne
  rw [qExp_of_lt_one hθ1, hinv.tprod_eq]

/-- For $0 < \theta < 1$, $e_\theta$ is nonvanishing away from its poles. -/
theorem qExp_ne_zero_of_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {z : ℂ}
    (hz : ∀ n : ℕ, z ≠ ((1 - (θ : ℂ)) * (θ : ℂ) ^ n)⁻¹) : qExp θ z ≠ 0 := by
  have hq : ‖(θ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hθ0.le]; exact hθ1
  rw [qExp_of_lt_one hθ1]
  refine inv_ne_zero (TauCeti.qPochhammerInf_ne_zero hq fun n heq ↦ hz n ?_)
  rw [mul_assoc] at heq
  exact eq_inv_of_mul_eq_one_left heq

/-- For $0 < \theta < 1$, $e_\theta$ is meromorphic on all of $\mathbb{C}$. -/
theorem meromorphicOn_qExp_of_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    MeromorphicOn (qExp θ) univ := by
  have hq : ‖(θ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hθ0.le]; exact hθ1
  have hdiff : Differentiable ℂ fun z : ℂ ↦ TauCeti.qPochhammerInf (z * (1 - (θ : ℂ))) (θ : ℂ) :=
    (TauCeti.differentiable_qPochhammerInf_left hq).comp (differentiable_id.mul_const _)
  have heq : qExp θ = fun z ↦ (TauCeti.qPochhammerInf (z * (1 - (θ : ℂ))) (θ : ℂ))⁻¹ :=
    funext (qExp_of_lt_one hθ1)
  rw [heq]
  intro z _
  exact (hdiff.analyticAt z).meromorphicAt.inv

/-- For $0 < \theta < 1$, $e_\theta$ is analytic at every point away from its poles. -/
theorem analyticAt_qExp_of_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {z : ℂ}
    (hz : ∀ n : ℕ, z ≠ ((1 - (θ : ℂ)) * (θ : ℂ) ^ n)⁻¹) : AnalyticAt ℂ (qExp θ) z := by
  have hq : ‖(θ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hθ0.le]; exact hθ1
  have hdiff : Differentiable ℂ fun w : ℂ ↦ TauCeti.qPochhammerInf (w * (1 - (θ : ℂ))) (θ : ℂ) :=
    (TauCeti.differentiable_qPochhammerInf_left hq).comp (differentiable_id.mul_const _)
  have hne : TauCeti.qPochhammerInf (z * (1 - (θ : ℂ))) (θ : ℂ) ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero hq fun n heq ↦ hz n ?_
    rw [mul_assoc] at heq
    exact eq_inv_of_mul_eq_one_left heq
  have heq : qExp θ = fun w ↦ (TauCeti.qPochhammerInf (w * (1 - (θ : ℂ))) (θ : ℂ))⁻¹ :=
    funext (qExp_of_lt_one hθ1)
  rw [heq]
  exact (hdiff.analyticAt z).inv hne

/-- For $0 < \theta < 1$, $e_\theta$ has a simple pole at $z_n = ((1 - \theta)\theta^n)^{-1}$. -/
theorem meromorphicOrderAt_qExp_pole_of_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (n : ℕ) :
    meromorphicOrderAt (qExp θ) (((1 - (θ : ℂ)) * (θ : ℂ) ^ n)⁻¹) = -1 := by
  have hq0 : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ0.ne'
  have hq1 : ‖(θ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hθ0.le]; exact hθ1
  have h1θ : 1 - (θ : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hθ1.ne')
  set z₀ : ℂ := ((1 - (θ : ℂ)) * (θ : ℂ) ^ n)⁻¹
  have hw₀ : (z₀ * (1 - (θ : ℂ))) * (θ : ℂ) ^ n = 1 := by
    rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero h1θ (pow_ne_zero n hq0))]
  obtain ⟨g, hg_diff, hg_ne, hg_eq⟩ := qPochhammerInf_simple_zero_factor hq0 hq1 hw₀
  have hden_eq : (fun z : ℂ ↦ TauCeti.qPochhammerInf (z * (1 - (θ : ℂ))) (θ : ℂ)) =
      fun z ↦ (z - z₀) * ((1 - (θ : ℂ)) * g (z * (1 - (θ : ℂ)))) := by
    ext z
    rw [hg_eq (z * (1 - (θ : ℂ)))]
    ring
  have hphi_an : AnalyticAt ℂ (fun z : ℂ ↦ ((1 - (θ : ℂ)) * g (z * (1 - (θ : ℂ))))⁻¹) z₀ := by
    have hcomp : Differentiable ℂ fun z : ℂ ↦ (1 - (θ : ℂ)) * g (z * (1 - (θ : ℂ))) :=
      (differentiable_const _).mul (hg_diff.comp (differentiable_id.mul_const _))
    exact (hcomp.analyticAt z₀).inv (mul_ne_zero h1θ hg_ne)
  have hphi_ne : ((1 - (θ : ℂ)) * g (z₀ * (1 - (θ : ℂ))))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero h1θ hg_ne)
  have hpres : qExp θ =ᶠ[𝓝[≠] z₀]
      fun z ↦ (z - z₀) ^ (-1 : ℤ) • ((1 - (θ : ℂ)) * g (z * (1 - (θ : ℂ))))⁻¹ := by
    refine Eventually.of_forall fun z ↦ ?_
    dsimp only
    rw [qExp_of_lt_one hθ1, congr_fun hden_eq z, mul_inv, smul_eq_mul, zpow_neg_one]
  exact (meromorphicOrderAt_eq_int_iff (meromorphicOn_qExp_of_lt_one hθ0 hθ1 z₀ (mem_univ _))).mpr
    ⟨_, hphi_an, hphi_ne, hpres⟩

/-- For $0 < \theta < 1$ and real $x < (1 - \theta)^{-1}$, $e_\theta(x)$ is real and strictly
positive. -/
theorem qExp_re_pos_of_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {x : ℝ}
    (hx : x < (1 - θ)⁻¹) : 0 < (qExp θ (x : ℂ)).re := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have ha : x * (1 - θ) < 1 := (lt_div_iff₀ h1θ).mp (by simpa [one_div] using hx)
  have hqR : ‖θ‖ < 1 := by rw [Real.norm_of_nonneg hθ0.le]; exact hθ1
  have hpoch_nonneg : 0 ≤ TauCeti.qPochhammerInf (x * (1 - θ)) θ :=
    ge_of_tendsto (TauCeti.tendsto_qPochhammer hqR (x * (1 - θ)))
      (Eventually.of_forall fun m ↦ (TauCeti.qPochhammer_pos ha hθ0.le hθ1.le m).le)
  have hpoch_ne : TauCeti.qPochhammerInf (x * (1 - θ)) θ ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero hqR fun k heq ↦ ?_
    have hlt : x * (1 - θ) * θ ^ k < 1 := by
      rcases le_or_gt 0 (x * (1 - θ)) with h | h
      · exact (mul_le_of_le_one_right h (pow_le_one₀ hθ0.le hθ1.le)).trans_lt ha
      · exact (mul_nonpos_of_nonpos_of_nonneg h.le (pow_nonneg hθ0.le k)).trans_lt zero_lt_one
    linarith
  have hpoch_pos : 0 < TauCeti.qPochhammerInf (x * (1 - θ)) θ :=
    lt_of_le_of_ne hpoch_nonneg hpoch_ne.symm
  have hre : (qExp θ (x : ℂ)).re = (TauCeti.qPochhammerInf (x * (1 - θ)) θ)⁻¹ := by
    rw [qExp_of_lt_one hθ1, show (x : ℂ) * (1 - (θ : ℂ)) = ((x * (1 - θ) : ℝ) : ℂ) by
      push_cast; rfl, qPochhammerInf_ofReal (by rw [abs_of_pos hθ0]; exact hθ1),
      ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hre]
  exact inv_pos.mpr hpoch_pos

/-- For $\theta > 1$, $e_\theta$ is entire. -/
theorem differentiable_qExp_of_gt_one {θ : ℝ} (hθ : 1 < θ) : Differentiable ℂ (qExp θ) := by
  have hinv0 : 0 < θ⁻¹ := inv_pos.mpr (zero_lt_one.trans hθ)
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have hq : ‖((θ⁻¹ : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hinv0.le]; exact hinv1
  have heq : qExp θ = fun z ↦
      TauCeti.qPochhammerInf (-z * (1 - ((θ⁻¹ : ℝ) : ℂ))) ((θ⁻¹ : ℝ) : ℂ) :=
    funext (qExp_of_gt_one hθ)
  rw [heq]
  exact (TauCeti.differentiable_qPochhammerInf_left hq).comp (differentiable_id.neg.mul_const _)

/-- For $\theta \ge 1$, $e_\theta$ is entire. -/
theorem differentiable_qExp_of_one_le {θ : ℝ} (hθ : 1 ≤ θ) : Differentiable ℂ (qExp θ) := by
  rcases eq_or_lt_of_le hθ with rfl | hgt
  · simpa only [show qExp 1 = Complex.exp from funext qExp_one] using Complex.differentiable_exp
  · exact differentiable_qExp_of_gt_one hgt

/-- For $\theta > 1$, the power series
$\sum_{n=0}^\infty \bar\theta^{n(n-1)/2} ((1 - \bar\theta) z)^n / (\bar\theta; \bar\theta)_n$
sums to $e_\theta(z)$ on all of $\mathbb{C}$. -/
theorem hasSum_qExp_qPochhammer_of_gt_one {θ : ℝ} (hθ : 1 < θ) (z : ℂ) :
    HasSum
      (fun n : ℕ ↦ ((θ⁻¹ : ℝ) : ℂ) ^ (n * (n - 1) / 2) * ((1 - ((θ⁻¹ : ℝ) : ℂ)) * z) ^ n /
        TauCeti.qPochhammer ((θ⁻¹ : ℝ) : ℂ) ((θ⁻¹ : ℝ) : ℂ) n)
      (qExp θ z) := by
  have hinv0 : 0 < θ⁻¹ := inv_pos.mpr (zero_lt_one.trans hθ)
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have hq : ‖((θ⁻¹ : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hinv0.le]; exact hinv1
  rw [qExp_of_gt_one hθ]
  refine (hasSum_euler_second_qExp hq (-z * (1 - ((θ⁻¹ : ℝ) : ℂ)))).congr_fun fun n ↦ ?_
  congr 2
  ring

/-- For $\theta > 1$, the power series $\sum_{n=0}^\infty z^n / [n]_\theta!$ sums to $e_\theta(z)$
for all $z \in \mathbb{C}$. -/
theorem hasSum_qExp_of_gt_one {θ : ℝ} (hθ : 1 < θ) (z : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ n / QAnalogue.qFactorial (θ : ℂ) n) (qExp θ z) := by
  have hθ0 : (θ : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hθ).ne'
  have hinv1 : ((θ⁻¹ : ℝ) : ℂ) ≠ 1 := by
    exact_mod_cast (inv_lt_one_of_one_lt₀ hθ).ne
  refine (hasSum_qExp_qPochhammer_of_gt_one hθ z).congr_fun fun n ↦ ?_
  rw [qFactorial_inv_relation hθ0, ← Complex.ofReal_inv, qFactorial_eq_qPochhammer_div hinv1,
    Complex.ofReal_inv, inv_pow, mul_pow]
  have h1q : (1 - (θ : ℂ)⁻¹) ^ n ≠ 0 := pow_ne_zero n (sub_ne_zero.mpr (by
    rw [← Complex.ofReal_inv]; exact hinv1.symm))
  have hpow : (θ : ℂ) ^ (n * (n - 1) / 2) ≠ 0 := pow_ne_zero _ hθ0
  field_simp [h1q, hpow]

/-- For $\theta \ge 1$, the power series $\sum_{n=0}^\infty z^n / [n]_\theta!$ sums to $e_\theta(z)$
for all $z \in \mathbb{C}$. -/
theorem hasSum_qExp_of_one_le {θ : ℝ} (hθ : 1 ≤ θ) (z : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ n / QAnalogue.qFactorial (θ : ℂ) n) (qExp θ z) := by
  rcases eq_or_lt_of_le hθ with rfl | hgt
  · rw [qExp_one, Complex.exp_eq_exp_ℂ]
    refine (NormedSpace.expSeries_div_hasSum_exp z).congr_fun fun n ↦ ?_
    simp [Complex.ofReal_one]
  · exact hasSum_qExp_of_gt_one hgt z

/-- Infinite product representation of $e_\theta(z)$ for $\theta > 1$ and all $z \in \mathbb{C}$. -/
theorem qExp_eq_tprod_of_gt_one {θ : ℝ} (hθ : 1 < θ) (z : ℂ) :
    qExp θ z = ∏' k : ℕ, (1 + z * (1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ) ^ k) := by
  have hinv0 : 0 < θ⁻¹ := inv_pos.mpr (zero_lt_one.trans hθ)
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have hq : ‖((θ⁻¹ : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hinv0.le]; exact hinv1
  rw [qExp_of_gt_one hθ, qPochhammerInf_eq_tprod hq]
  exact tprod_congr fun k ↦ by ring

/-- Exact zero set of $e_\theta$ for $\theta > 1$:
$e_\theta(z) = 0 \iff \exists n \in \mathbb{N},\; z = -((1 - \theta^{-1}) (\theta^{-1})^n)^{-1}$. -/
theorem qExp_eq_zero_iff_of_gt_one {θ : ℝ} (hθ : 1 < θ) (z : ℂ) :
    qExp θ z = 0 ↔ ∃ n : ℕ, z = -((1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ) ^ n)⁻¹ := by
  have hinv0 : 0 < θ⁻¹ := inv_pos.mpr (zero_lt_one.trans hθ)
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have hq : ‖((θ⁻¹ : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hinv0.le]; exact hinv1
  have h1q : 1 - ((θ⁻¹ : ℝ) : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hinv1.ne')
  have hq0 : ((θ⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hinv0.ne'
  rw [qExp_of_gt_one hθ, qPochhammerInf_eq_zero_iff hq]
  refine exists_congr fun n ↦ ?_
  have hden : (1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ) ^ n ≠ 0 :=
    mul_ne_zero h1q (pow_ne_zero n hq0)
  constructor
  · intro h
    have h' : (-z) * ((1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ) ^ n) = 1 := by
      linear_combination h
    exact neg_eq_iff_eq_neg.mp (eq_inv_of_mul_eq_one_left h')
  · intro h
    rw [h, neg_neg, mul_assoc, inv_mul_cancel₀ hden]

/-- Every zero of $e_\theta$ for $\theta > 1$ is simple: its analytic order is `1` and
$e_\theta'(z_0) \ne 0$. -/
theorem analyticOrderAt_qExp_zero_of_gt_one {θ : ℝ} (hθ : 1 < θ) (n : ℕ) :
    analyticOrderAt (qExp θ) (-((1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ) ^ n)⁻¹) = 1 ∧
      deriv (qExp θ) (-((1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ) ^ n)⁻¹) ≠ 0 := by
  have hinv0 : 0 < θ⁻¹ := inv_pos.mpr (zero_lt_one.trans hθ)
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have hq0 : ((θ⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hinv0.ne'
  have hq1 : ‖((θ⁻¹ : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hinv0.le]; exact hinv1
  have h1q : 1 - ((θ⁻¹ : ℝ) : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hinv1.ne')
  set z₀ : ℂ := -((1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ) ^ n)⁻¹
  have hw₀ : (-z₀ * (1 - ((θ⁻¹ : ℝ) : ℂ))) * ((θ⁻¹ : ℝ) : ℂ) ^ n = 1 := by
    rw [show -z₀ = ((1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ) ^ n)⁻¹ from neg_neg _,
      mul_assoc, inv_mul_cancel₀ (mul_ne_zero h1q (pow_ne_zero n hq0))]
  obtain ⟨g, hg_diff, hg_ne, hg_eq⟩ := qPochhammerInf_simple_zero_factor hq0 hq1 hw₀
  set ψ : ℂ → ℂ := fun z ↦ -(1 - ((θ⁻¹ : ℝ) : ℂ)) * g (-z * (1 - ((θ⁻¹ : ℝ) : ℂ)))
  have hψ_diff : Differentiable ℂ ψ :=
    (differentiable_const _).mul (hg_diff.comp (differentiable_id.neg.mul_const _))
  have hψ_ne : ψ z₀ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h1q) hg_ne
  have heq : qExp θ = fun z ↦ (z - z₀) * ψ z := by
    ext z
    rw [qExp_of_gt_one hθ, hg_eq (-z * (1 - ((θ⁻¹ : ℝ) : ℂ)))]
    dsimp only [ψ]
    ring
  constructor
  · have han : AnalyticAt ℂ (qExp θ) z₀ := (differentiable_qExp_of_gt_one hθ).analyticAt z₀
    have hψ_an : AnalyticAt ℂ ψ z₀ := hψ_diff.analyticAt z₀
    rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, han.analyticOrderAt_eq_natCast]
    refine ⟨ψ, hψ_an, hψ_ne, Eventually.of_forall fun z ↦ ?_⟩
    rw [congr_fun heq z, pow_one, smul_eq_mul]
  · have hderiv : HasDerivAt (qExp θ) (ψ z₀) z₀ := by
      rw [heq]
      have h1 : HasDerivAt (fun z : ℂ ↦ z - z₀) 1 z₀ := (hasDerivAt_id z₀).sub_const z₀
      have h2 := h1.fun_mul (hψ_diff z₀).hasDerivAt
      simpa only [sub_self, zero_mul, add_zero, one_mul] using h2
    rw [hderiv.deriv]
    exact hψ_ne

end Papers.arxiv_2609_08794
