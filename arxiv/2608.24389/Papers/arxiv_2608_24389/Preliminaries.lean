module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Bogdan, Bartłomiej Dyda, Antoni
   Szczukiewicz, "Critical fractional Hardy inequalities", arXiv:2608.24389v1,
   https://arxiv.org/abs/2608.24389v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Krzysztof Bogdan, Bartłomiej Dyda, and Antoni
Szczukiewicz, "Critical fractional Hardy inequalities", arXiv:2608.24389v1 (2026),
https://arxiv.org/abs/2608.24389v1. Original paper copyright (c) 2026 Krzysztof Bogdan, Bartłomiej
Dyda, and Antoni Szczukiewicz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2608.24389/README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Preliminaries for Critical Fractional Hardy Inequalities

Foundational analytic definitions, scalar power inequalities, homogeneous and bounded kernel
classes, Sobolev–Bregman forms, test-function spaces, Hardy weight predicates, and asymmetric
ground states for Bogdan–Dyda–Szczukiewicz (*Critical fractional Hardy inequalities*,
`arXiv:2608.24389`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2608.24389»`:

- **Signed power**: `signedPow` (`a^{\langle k \rangle}` with `0^{\langle k \rangle} = 0`), with
  algebraic, measurability, continuity (`0 < k`), monotonicity, and sign-difference lemmas.
- **Bregman divergence and comparisons**: `bregmanPow` (`F_p(a, b)`), `bregmanPow_nonneg`,
  `bregmanPow_eq_zero_iff`, `bregmanPow_symm_add`, `bregmanSymm_bounds`,
  `bregmanPow_doob_identity`, and `exists_bregmanPow_signedPow_two_div_le`.
- **Canonical singular kernels**: `nuAlpha` (`\nu_\alpha`) and `muAlpha` (`\mu_\alpha`) in `ℝ≥0∞`.
- **Kernel classes**: `IsHomogKernel` (`K_\alpha`), `IsMuBoundedKernel` (`K_\alpha^0`) with
  `isMuBoundedKernel_iff_bdd_unit`, and `IsReducibleKernel` / `IsIrreducibleKernel` with
  `isReducibleKernel_iff_ae_mul_neg`.
- **Sobolev–Bregman forms and Hardy weights**: `sobolevBregmanForm`, `quadDirichletForm`,
  `IsCompactlySupportedContinuousOn`, `weightMeasure`, `IsHardyWeight`, `IsCriticalHardyWeight`,
  `IsHardyWeightOnHalfLine`, `IsCriticalHardyWeightOnHalfLine`, `groundStateBase`, and
  `groundState`.

## Source correspondence

- `cHi-3-arXiv.tex` (`arXiv:2608.24389`):
  - Section 1 (`\eqref{e.na}`, `\eqref{definition: quadratic formg}`, `\eqref{e:dEp}`):
    `nuAlpha`, `quadDirichletForm`, `sobolevBregmanForm`, `signedPow`.
  - Section 2 (`\label{sec:Pre}`, `\eqref{e:fp}`, `\eqref{e.dEp2}`, `\eqref{e.cHk}`,
    `\eqref{equation: general inequality}`, `\eqref{equation: general inequality half-line}`,
    `\eqref{e.dhbs}`):
    `IsHomogKernel`, `bregmanPow`, `bregmanPow_symm_add`, `sobolevBregmanForm_eq_bregmanPow`,
    `bregmanSymm_bounds`, `IsCompactlySupportedContinuousOn`, `IsHardyWeight`,
    `IsCriticalHardyWeight`, `IsHardyWeightOnHalfLine`, `IsCriticalHardyWeightOnHalfLine`,
    `groundStateBase`, `groundState`.
  - Section 3: `IsReducibleKernel`, `IsIrreducibleKernel`, `isReducibleKernel_iff_ae_mul_neg`.
  - Section 4.1 (`\eqref{equation: rownosc liczbowa}`): `muAlpha`, `IsMuBoundedKernel`,
    `isMuBoundedKernel_iff_bdd_unit`, `bregmanPow_doob_identity`.
  - Section 4.2 (`\label{lemma: comparability}`): `exists_bregmanPow_signedPow_two_div_le`.
-/

@[expose] public section

namespace Papers.arxiv_2608_24389

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### Signed powers -/

/-- The signed power `a^{\langle k \rangle} := |a|^k \mathrm{sgn}(a)` with convention
`0^{\langle k \rangle} = 0` for all `k : ℝ`. -/
noncomputable def signedPow (a k : ℝ) : ℝ :=
  if 0 < a then a ^ k else if a < 0 then -((-a) ^ k) else 0

/-- Defining formula for `signedPow`. -/
theorem signedPow_def (a k : ℝ) :
    signedPow a k = if 0 < a then a ^ k else if a < 0 then -((-a) ^ k) else 0 := rfl

@[simp] theorem signedPow_zero (k : ℝ) : signedPow 0 k = 0 := by simp [signedPow_def]

@[simp] theorem signedPow_of_pos {a : ℝ} (ha : 0 < a) (k : ℝ) : signedPow a k = a ^ k := by
  simp [signedPow_def, ha]

@[simp] theorem signedPow_of_neg {a : ℝ} (ha : a < 0) (k : ℝ) : signedPow a k = -((-a) ^ k) := by
  simp [signedPow_def, ha, ha.not_gt]

@[simp] theorem signedPow_neg (a k : ℝ) : signedPow (-a) k = -signedPow a k := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> simp [*]

/-- Alternative representation `a^{\langle k \rangle} = |a|^k \cdot \mathrm{sign}(a)`. -/
theorem signedPow_eq_abs_rpow_mul_sign (a k : ℝ) : signedPow a k = |a| ^ k * Real.sign a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;>
    simp [*, abs_of_neg, abs_of_pos, Real.sign_of_neg, Real.sign_of_pos]

@[simp] theorem abs_signedPow {a k : ℝ} (hk : k ≠ 0) : |signedPow a k| = |a| ^ k := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · simp [ha, abs_of_neg ha, abs_of_nonneg (Real.rpow_nonneg (neg_pos.mpr ha).le k)]
  · simp [Real.zero_rpow hk]
  · simp [ha, abs_of_pos ha, abs_of_nonneg (Real.rpow_nonneg ha.le k)]

/-- For nonzero `a`, `|a^{\langle k \rangle}| = |a|^k` holds for every real `k`. -/
theorem abs_signedPow_of_ne_zero {a : ℝ} (ha : a ≠ 0) (k : ℝ) : |signedPow a k| = |a| ^ k := by
  rcases ha.lt_or_gt with ha' | ha'
  · simp [ha', abs_of_neg ha', abs_of_nonneg (Real.rpow_nonneg (neg_pos.mpr ha').le k)]
  · simp [ha', abs_of_pos ha', abs_of_nonneg (Real.rpow_nonneg ha'.le k)]

/-- For all `a, k : ℝ`, `|a^{\langle k \rangle}| ≤ |a|^k`. -/
theorem abs_signedPow_le (a k : ℝ) : |signedPow a k| ≤ |a| ^ k := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using Real.rpow_nonneg le_rfl k
  · exact (abs_signedPow_of_ne_zero ha k).le

@[simp] theorem signedPow_one (a : ℝ) : signedPow a 1 = a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> simp [*]

/-- At exponent `0`, `signedPow a 0` equals `Real.sign a`. -/
theorem signedPow_zero_exp (a : ℝ) : signedPow a 0 = Real.sign a := by
  simp [signedPow_eq_abs_rpow_mul_sign]

/-- Positive scaling law for `signedPow`. -/
theorem signedPow_mul_of_pos {c : ℝ} (hc : 0 < c) (a k : ℝ) :
    signedPow (c * a) k = c ^ k * signedPow a k := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · simp only [signedPow_of_neg (mul_neg_of_pos_of_neg hc ha), signedPow_of_neg ha,
      show -(c * a) = c * (-a) by ring, Real.mul_rpow hc.le (neg_pos.mpr ha).le, neg_mul_eq_mul_neg]
  · simp
  · simp [mul_pos hc ha, ha, Real.mul_rpow hc.le ha.le]

/-- Positive division law for `signedPow`. -/
theorem signedPow_div_of_pos {c : ℝ} (hc : 0 < c) (a k : ℝ) :
    signedPow (a / c) k = signedPow a k / c ^ k := by
  rw [div_eq_inv_mul, signedPow_mul_of_pos (inv_pos.mpr hc), Real.inv_rpow hc.le, inv_mul_eq_div]

/-- Composition law
`(a^{\langle k₁ \rangle})^{\langle k₂ \rangle} = a^{\langle k₁ * k₂ \rangle}`. -/
theorem signedPow_signedPow (a k₁ k₂ : ℝ) :
    signedPow (signedPow a k₁) k₂ = signedPow a (k₁ * k₂) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · simp [ha, neg_lt_zero.mpr (Real.rpow_pos_of_pos (neg_pos.mpr ha) k₁),
      ← Real.rpow_mul (neg_pos.mpr ha).le]
  · simp
  · simp [ha, Real.rpow_pos_of_pos ha k₁, ← Real.rpow_mul ha.le]

/-- For `p ≠ 0`, `a^{\langle p - 1 \rangle} * a = |a|^p`. -/
theorem signedPow_sub_one_mul_self {a p : ℝ} (hp : p ≠ 0) :
    signedPow a (p - 1) * a = |a| ^ p := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [signedPow_of_neg ha, abs_of_neg ha,
      show -(-a) ^ (p - 1) * a = (-a) ^ (p - 1) * (-a) by ring,
      ← Real.rpow_add_one (neg_pos.mpr ha).ne' (p - 1), sub_add_cancel]
  · simp [Real.zero_rpow hp]
  · rw [signedPow_of_pos ha, abs_of_pos ha, ← Real.rpow_add_one ha.ne' (p - 1), sub_add_cancel]

/-- Nonnegativity of `signedPow a k` matches nonnegativity of `a`. -/
theorem signedPow_nonneg_iff {a k : ℝ} : 0 ≤ signedPow a k ↔ 0 ≤ a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · simp [ha, ha.not_ge, Real.rpow_pos_of_pos (neg_pos.mpr ha) k]
  · simp
  · simp [ha, ha.le, (Real.rpow_pos_of_pos ha k).le]

/-- Measurability of `signedPow · k` for any real exponent `k`. -/
@[fun_prop] theorem measurable_signedPow (k : ℝ) : Measurable (fun a ↦ signedPow a k) := by
  simp only [signedPow_def]
  exact Measurable.ite measurableSet_Ioi (measurable_id.pow_const k)
    (Measurable.ite measurableSet_Iio (measurable_id.neg.pow_const k).neg measurable_const)

/-- Continuity of `signedPow · k` for positive exponent `k`. -/
theorem continuous_signedPow {k : ℝ} (hk : 0 < k) : Continuous (fun a ↦ signedPow a k) := by
  have h_eq : (fun a : ℝ ↦ signedPow a k) = fun a ↦ (max a 0) ^ k - (max (-a) 0) ^ k := by
    ext a; rcases lt_trichotomy a 0 with ha | rfl | ha
    · simp [ha, max_eq_right ha.le, max_eq_left (neg_pos.mpr ha).le, Real.zero_rpow hk.ne']
    · simp [Real.zero_rpow hk.ne']
    · simp [ha, max_eq_left ha.le, max_eq_right (neg_lt_zero.mpr ha).le, Real.zero_rpow hk.ne']
  rw [h_eq]; have hcont := Real.continuous_rpow_const hk.le
  exact (hcont.comp (continuous_id.max continuous_const)).sub
    (hcont.comp (continuous_neg.max continuous_const))

/-- Monotonicity of `signedPow · k` for `0 ≤ k`. -/
theorem monotone_signedPow {k : ℝ} (hk : 0 ≤ k) : Monotone (fun a ↦ signedPow a k) := by
  intro a b hab
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · simpa [ha, hb] using neg_le_neg (Real.rpow_le_rpow (neg_pos.mpr hb).le (neg_le_neg hab) hk)
  · simp [ha, (Real.rpow_pos_of_pos (neg_pos.mpr ha) k).le]
  · exact (show signedPow a k ≤ 0 by simp [ha, (Real.rpow_pos_of_pos (neg_pos.mpr ha) k).le]).trans
      (signedPow_nonneg_iff.mpr hb.le)
  · linarith
  · simp
  · simpa using signedPow_nonneg_iff.mpr hb.le
  · linarith
  · linarith
  · simp [ha, hb, Real.rpow_le_rpow ha.le hab hk]

/-- Strict monotonicity of `signedPow · k` for `0 < k`. -/
theorem strictMono_signedPow {k : ℝ} (hk : 0 < k) : StrictMono (fun a ↦ signedPow a k) := by
  intro a b hab
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · simpa [ha, hb] using neg_lt_neg (Real.rpow_lt_rpow (neg_pos.mpr hb).le (neg_lt_neg hab) hk)
  · simp [ha, Real.rpow_pos_of_pos (neg_pos.mpr ha) k]
  · exact (show signedPow a k < 0 by simp [ha, Real.rpow_pos_of_pos (neg_pos.mpr ha) k]).trans_le
      (signedPow_nonneg_iff.mpr hb.le)
  · linarith
  · linarith
  · simp [hb, Real.rpow_pos_of_pos hb k]
  · linarith
  · linarith
  · simp [ha, hb, Real.rpow_lt_rpow ha.le hab hk]

/-- Monotone-pairing nonnegativity for `1 ≤ p`:
`(a - b) * (a^{\langle p-1 \rangle} - b^{\langle p-1 \rangle}) ≥ 0`. -/
theorem signedPow_sub_mul_sub_nonneg {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    0 ≤ (a - b) * (signedPow a (p - 1) - signedPow b (p - 1)) := by
  have hmono := monotone_signedPow (sub_nonneg.mpr hp)
  rcases le_total a b with hab | hba
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab) (sub_nonpos.mpr (hmono hab))
  · exact mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr (hmono hba))

/-! ### Bregman power divergence and scalar comparisons -/

/-- The Bregman power divergence
`F_p(a, b) := |b|^p - |a|^p - p a^{\langle p - 1 \rangle} (b - a)`. -/
noncomputable def bregmanPow (p a b : ℝ) : ℝ :=
  |b| ^ p - |a| ^ p - p * signedPow a (p - 1) * (b - a)

/-- Defining formula for `bregmanPow`. -/
theorem bregmanPow_def (p a b : ℝ) :
    bregmanPow p a b = |b| ^ p - |a| ^ p - p * signedPow a (p - 1) * (b - a) := rfl

@[simp] theorem bregmanPow_two (a b : ℝ) : bregmanPow 2 a b = (b - a) ^ 2 := by
  rw [bregmanPow_def, show (2 : ℝ) - 1 = 1 by norm_num, signedPow_one, Real.rpow_two,
    Real.rpow_two, sq_abs, sq_abs]; ring

@[simp] theorem bregmanPow_self (p a : ℝ) : bregmanPow p a a = 0 := by simp [bregmanPow_def]

private lemma bregmanPow_eq_radial_add {p : ℝ} (hp : p ≠ 0) (a b : ℝ) :
    bregmanPow p a b = (|b| ^ p - |a| ^ p - p * |a| ^ (p - 1) * (|b| - |a|)) +
        p * (|a| ^ (p - 1) * |b| - signedPow a (p - 1) * b) := by
  rw [bregmanPow_def]
  have hrad : |a| ^ (p - 1) * |a| = |a| ^ p := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp [Real.zero_rpow hp]
    · rw [← Real.rpow_add_one (abs_pos.mpr ha).ne' (p - 1), sub_add_cancel]
  linear_combination p * signedPow_sub_one_mul_self (a := a) hp - p * hrad

private lemma sign_align_nonneg {p : ℝ} (hp0 : 0 ≤ p) (a b : ℝ) :
    0 ≤ p * (|a| ^ (p - 1) * |b| - signedPow a (p - 1) * b) :=
  mul_nonneg hp0 (sub_nonneg.mpr <| (le_abs_self _).trans <| by
    simpa [abs_mul] using mul_le_mul_of_nonneg_right (abs_signedPow_le a _) (abs_nonneg b))

/-- Nonnegativity of `bregmanPow p a b` for `1 ≤ p`. -/
theorem bregmanPow_nonneg {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) : 0 ≤ bregmanPow p a b := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have htan := Real.rpow_add_mul_rpow_sub_one_mul_sub_le_rpow hp (abs_nonneg b) (abs_nonneg a)
  rw [bregmanPow_eq_radial_add hp0.ne' a b]
  exact add_nonneg (by linarith) (sign_align_nonneg hp0.le a b)

/-- For `1 < p`, `bregmanPow p a b = 0` if and only if `a = b`. -/
theorem bregmanPow_eq_zero_iff {p : ℝ} (hp : 1 < p) {a b : ℝ} :
    bregmanPow p a b = 0 ↔ a = b := by
  refine ⟨fun h => ?_, fun h => by subst h; exact bregmanPow_self p a⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [bregmanPow_eq_radial_add hp0.ne' a b] at h
  have hrad_nonneg : 0 ≤ |b| ^ p - |a| ^ p - p * |a| ^ (p - 1) * (|b| - |a|) := by
    linarith [Real.rpow_add_mul_rpow_sub_one_mul_sub_le_rpow hp.le (abs_nonneg b) (abs_nonneg a)]
  have hsign_nonneg := sign_align_nonneg hp0.le a b
  have hsign_zero : p * (|a| ^ (p - 1) * |b| - signedPow a (p - 1) * b) = 0 := by linarith
  have habs : |b| = |a| := by
    by_contra hne
    linarith [Real.rpow_add_mul_rpow_sub_one_mul_sub_lt_rpow hp (abs_nonneg b) (abs_nonneg a) hne]
  rcases eq_or_ne a 0 with rfl | ha
  · exact (abs_eq_zero.mp (by simpa using habs)).symm
  · have hsign_eq : |a| ^ (p - 1) * |b| = signedPow a (p - 1) * b := by
      have := (mul_eq_zero.mp hsign_zero).resolve_left hp0.ne'; linarith
    rw [signedPow_eq_abs_rpow_mul_sign, mul_assoc] at hsign_eq
    have hsb := mul_left_cancel₀ (Real.rpow_pos_of_pos (abs_pos.mpr ha) (p - 1)).ne' hsign_eq
    rcases ha.lt_or_gt with ha' | ha'
    · rw [Real.sign_of_neg ha', neg_one_mul] at hsb
      rw [abs_of_nonpos (by linarith [abs_nonneg b]), abs_of_neg ha'] at habs; linarith
    · rw [Real.sign_of_pos ha', one_mul] at hsb
      rw [abs_of_nonneg (hsb ▸ abs_nonneg b), abs_of_pos ha'] at habs; exact habs.symm

/-- Symmetrization identity for `bregmanPow`:
`F_p(a, b) + F_p(b, a) = p * (b - a) * (b^{\langle p-1 \rangle} - a^{\langle p-1 \rangle})`. -/
theorem bregmanPow_add_symm (p a b : ℝ) : bregmanPow p a b + bregmanPow p b a =
    p * ((b - a) * (signedPow b (p - 1) - signedPow a (p - 1))) := by
  simp only [bregmanPow_def]; ring

/-- Symmetrization identity for `bregmanPow` with factor `1 / 2`. -/
theorem bregmanPow_symm_add (p a b : ℝ) : 2⁻¹ * (bregmanPow p a b + bregmanPow p b a) =
    (p / 2) * ((b - a) * (signedPow b (p - 1) - signedPow a (p - 1))) := by
  rw [bregmanPow_add_symm]; ring

/-- Positive homogeneity of degree `p` for `bregmanPow`. -/
theorem bregmanPow_mul_of_pos {c : ℝ} (hc : 0 < c) (p a b : ℝ) :
    bregmanPow p (c * a) (c * b) = c ^ p * bregmanPow p a b := by
  simp only [bregmanPow_def, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _),
    signedPow_mul_of_pos hc]
  have hc_pow : c ^ (p - 1) * c = c ^ p := by
    rw [← Real.rpow_add_one hc.ne' (p - 1), sub_add_cancel]
  linear_combination -p * signedPow a (p - 1) * (b - a) * hc_pow

/-- Symmetry of `bregmanPow` under negation of both arguments. -/
theorem bregmanPow_neg (p a b : ℝ) : bregmanPow p (-a) (-b) = bregmanPow p a b := by
  simp only [bregmanPow_def, abs_neg, signedPow_neg]; ring

/-- Measurability of `(a, b) ↦ bregmanPow p a b` on `ℝ × ℝ`. -/
@[fun_prop] theorem measurable_bregmanPow (p : ℝ) :
    Measurable (fun x : ℝ × ℝ ↦ bregmanPow p x.1 x.2) := by
  simp only [bregmanPow_def]
  exact (((continuous_abs.measurable.comp measurable_snd).pow_const p).sub
    ((continuous_abs.measurable.comp measurable_fst).pow_const p)).sub
    ((measurable_const.mul ((measurable_signedPow (p - 1)).comp measurable_fst)).mul
      (measurable_snd.sub measurable_fst))

/-- Continuity of `(a, b) ↦ bregmanPow p a b` on `ℝ × ℝ` for `1 < p`. -/
theorem continuous_bregmanPow {p : ℝ} (hp : 1 < p) :
    Continuous (fun x : ℝ × ℝ ↦ bregmanPow p x.1 x.2) := by
  simp only [bregmanPow_def]
  have hpow := Real.continuous_rpow_const (zero_lt_one.trans hp).le
  exact ((hpow.comp continuous_snd.abs).sub (hpow.comp continuous_fst.abs)).sub
    ((continuous_const.mul ((continuous_signedPow (sub_pos.mpr hp)).comp continuous_fst)).mul
      (continuous_snd.sub continuous_fst))

private lemma sinh_mul_le_mul_sinh {c u : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hu : 0 ≤ u) :
    Real.sinh (c * u) ≤ c * Real.sinh u := by
  let g : ℝ → ℝ := fun x ↦ c * Real.sinh x - Real.sinh (c * x)
  have hg_cont : Continuous g := (continuous_const.mul Real.continuous_sinh).sub
    (Real.continuous_sinh.comp (continuous_const.mul continuous_id))
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (c * (Real.cosh x - Real.cosh (c * x))) x := fun x ↦ by
    have hmul : HasDerivAt (fun t : ℝ ↦ c * t) c x := by simpa using (hasDerivAt_id x).const_mul c
    exact (((Real.hasDerivAt_sinh x).const_mul c).sub
      ((Real.hasDerivAt_sinh (c * x)).comp x hmul)).congr_deriv (by ring)
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_cont.continuousOn
      (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
        rw [interior_Ici] at hx; rw [(hg_deriv x).deriv]
        refine mul_nonneg hc0 (sub_nonneg.mpr (Real.cosh_le_cosh.mpr ?_))
        rw [abs_of_nonneg (mul_nonneg hc0 hx.le), abs_of_nonneg hx.le]
        exact mul_le_of_le_one_left hx.le hc1
  have hgu : 0 ≤ g u :=
    (show g 0 = 0 by simp [g]) ▸ hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  dsimp [g] at hgu; linarith

private lemma sinh_one_add_mul_sinh_one_sub (δ u : ℝ) :
    Real.sinh ((1 + δ) * u) * Real.sinh ((1 - δ) * u) =
      Real.sinh u ^ 2 - Real.sinh (δ * u) ^ 2 := by
  simp only [Real.sinh_eq]
  have hmul : ∀ a b : ℝ, Real.exp a * Real.exp b = Real.exp (a + b) := fun a b ↦
    (Real.exp_add a b).symm
  have hpow : ∀ x : ℝ, Real.exp x ^ 2 = Real.exp (2 * x) := fun x ↦ by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hneg : ∀ x : ℝ, Real.exp x * Real.exp (-x) = 1 := fun x ↦ by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [show ((Real.exp u - Real.exp (-u)) / 2) ^ 2 -
      ((Real.exp (δ * u) - Real.exp (-(δ * u))) / 2) ^ 2 =
      (Real.exp (2 * u) + Real.exp (-(2 * u)) -
        Real.exp (2 * (δ * u)) - Real.exp (-(2 * (δ * u)))) / 4 by
    rw [div_pow, div_pow, sub_sq, sub_sq, hpow u, hpow (-u), hpow (δ * u), hpow (-(δ * u)),
      mul_assoc (2 : ℝ) (Real.exp u), hneg u, mul_assoc (2 : ℝ) (Real.exp (δ * u)), hneg (δ * u),
      show (2 : ℝ) * -u = -(2 * u) by ring, show (2 : ℝ) * -(δ * u) = -(2 * (δ * u)) by ring]; ring]
  rw [show (Real.exp ((1 + δ) * u) - Real.exp (-((1 + δ) * u))) / 2 *
      ((Real.exp ((1 - δ) * u) - Real.exp (-((1 - δ) * u))) / 2) =
      (Real.exp ((1 + δ) * u) * Real.exp ((1 - δ) * u) +
        Real.exp (-((1 + δ) * u)) * Real.exp (-((1 - δ) * u)) -
        Real.exp ((1 + δ) * u) * Real.exp (-((1 - δ) * u)) -
        Real.exp (-((1 + δ) * u)) * Real.exp ((1 - δ) * u)) / 4 by ring]
  simp only [hmul]; ring_nf

private lemma rpow_pair_prod_and_amgm {q t : ℝ} (ht0 : 0 ≤ t) :
    t ^ q * t ^ (2 - q) = t ^ 2 ∧ 2 * t ≤ t ^ q + t ^ (2 - q) := by
  have hprod : t ^ q * t ^ (2 - q) = t ^ 2 := by
    rw [← Real.rpow_add' ht0 (by linarith : q + (2 - q) ≠ 0),
      show q + (2 - q) = (2 : ℝ) by ring, Real.rpow_two]
  have h1 : (t ^ (q / 2)) ^ 2 = t ^ q := by
    rw [← Real.rpow_mul_natCast ht0, Nat.cast_ofNat, div_mul_cancel₀ q two_ne_zero]
  have h2 : (t ^ ((2 - q) / 2)) ^ 2 = t ^ (2 - q) := by
    rw [← Real.rpow_mul_natCast ht0, Nat.cast_ofNat, div_mul_cancel₀ (2 - q) two_ne_zero]
  have h12 : t ^ (q / 2) * t ^ ((2 - q) / 2) = t := by
    rw [← Real.rpow_add' ht0 (by linarith : q / 2 + (2 - q) / 2 ≠ 0),
      show q / 2 + (2 - q) / 2 = (1 : ℝ) by ring, Real.rpow_one]
  exact ⟨hprod, by linarith [sq_nonneg (t ^ (q / 2) - t ^ ((2 - q) / 2))]⟩

private lemma bregmanSymm_unit_nonneg {q t : ℝ} (hq0 : 0 < q) (hq2 : q < 2) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    q * (2 - q) * (1 - t) ^ 2 ≤ (1 - t ^ q) * (1 - t ^ (2 - q)) ∧
      (1 - t ^ q) * (1 - t ^ (2 - q)) ≤ 2 * (1 - t) ^ 2 := by
  have h2q : 0 < 2 - q := sub_pos.mpr hq2
  obtain ⟨hprod, ham⟩ := rpow_pair_prod_and_amgm (q := q) ht0
  have hexp : (1 - t ^ q) * (1 - t ^ (2 - q)) = 1 - (t ^ q + t ^ (2 - q)) + t ^ 2 := by
    rw [← hprod]; ring
  refine ⟨?_, (by linarith : (1 - t ^ q) * (1 - t ^ (2 - q)) ≤ (1 - t) ^ 2).trans
    (le_mul_of_one_le_left (sq_nonneg _) one_le_two)⟩
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp only [Real.zero_rpow hq0.ne', Real.zero_rpow h2q.ne', sub_zero, mul_one, one_pow]
    nlinarith [sq_nonneg (q - 1)]
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt1; · simp
  let u : ℝ := -Real.log t / 2
  have hu : 0 < u := div_pos (neg_pos.mpr (Real.log_neg ht_pos ht_lt1)) two_pos
  have ht_exp : t = Real.exp (-2 * u) := by
    dsimp [u]; rw [show -2 * (-Real.log t / 2) = Real.log t by ring, Real.exp_log ht_pos]
  let δ : ℝ := q - 1
  have hδ : |δ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h_sinh : ∀ a : ℝ,
      1 - Real.exp (-2 * a * u) = 2 * Real.exp (-a * u) * Real.sinh (a * u) := fun a ↦ by
    rw [Real.sinh_eq]
    rw [← show Real.exp (-a * u) * Real.exp (a * u) = 1 by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero],
      ← show Real.exp (-a * u) * Real.exp (-(a * u)) = Real.exp (-2 * a * u) by
        rw [← Real.exp_add]; congr 1; ring]; ring
  have h_rpow : ∀ a : ℝ, t ^ a = Real.exp (-2 * a * u) := fun a ↦ by
    rw [ht_exp, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring
  have h_sin_sq : Real.sinh (δ * u) ^ 2 ≤ δ ^ 2 * Real.sinh u ^ 2 := by
    have h1 : |Real.sinh (δ * u)| = Real.sinh (|δ| * u) := by
      rcases le_or_gt 0 δ with hδ0 | hδ0
      · rw [abs_of_nonneg hδ0, abs_of_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hδ0 hu.le))]
      · rw [abs_of_neg hδ0, show Real.sinh (δ * u) = -Real.sinh ((-δ) * u) by
          rw [← Real.sinh_neg]; congr 1; ring, abs_neg,
          abs_of_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg (neg_pos.mpr hδ0).le hu.le))]
    have h2 := sinh_mul_le_mul_sinh (abs_nonneg δ) hδ hu.le
    have h3 : 0 ≤ Real.sinh (|δ| * u) := Real.sinh_nonneg_iff.mpr (mul_nonneg (abs_nonneg δ) hu.le)
    nlinarith [sq_abs (Real.sinh (δ * u)), sq_abs δ]
  have h_key : (1 - δ ^ 2) * Real.sinh u ^ 2 ≤
      Real.sinh ((1 + δ) * u) * Real.sinh ((1 - δ) * u) := by
    rw [sinh_one_add_mul_sinh_one_sub]; linarith
  have h_lhs : q * (2 - q) * (1 - t) ^ 2 =
      4 * Real.exp (-2 * u) * ((1 - δ ^ 2) * Real.sinh u ^ 2) := by
    conv_lhs => rw [ht_exp, show (-2 * u : ℝ) = -2 * 1 * u by ring, h_sinh 1]
    rw [show q * (2 - q) = 1 - δ ^ 2 by dsimp [δ]; ring, mul_pow, mul_pow, one_mul,
      show Real.exp (-1 * u) ^ 2 = Real.exp (-2 * u) by rw [sq, ← Real.exp_add]; congr 1; ring]
    ring
  have h_rhs : (1 - t ^ q) * (1 - t ^ (2 - q)) =
      4 * Real.exp (-2 * u) * (Real.sinh ((1 + δ) * u) * Real.sinh ((1 - δ) * u)) := by
    rw [h_rpow q, h_rpow (2 - q), show q = 1 + δ by dsimp [δ]; ring,
      show 2 - (1 + δ) = 1 - δ by ring, h_sinh (1 + δ), h_sinh (1 - δ)]
    have hex : Real.exp (-(1 + δ) * u) * Real.exp (-(1 - δ) * u) = Real.exp (-2 * u) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination 4 * (Real.sinh ((1 + δ) * u) * Real.sinh ((1 - δ) * u)) * hex
  rw [h_lhs, h_rhs]
  exact mul_le_mul_of_nonneg_left h_key (mul_nonneg zero_le_four (Real.exp_pos _).le)

private lemma bregmanSymm_unit_neg {q t : ℝ} (hq0 : 0 < q) (hq2 : q < 2) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    q * (2 - q) * (1 + t) ^ 2 ≤ (1 + t ^ q) * (1 + t ^ (2 - q)) ∧
      (1 + t ^ q) * (1 + t ^ (2 - q)) ≤ 2 * (1 + t) ^ 2 := by
  have h2q : 0 < 2 - q := sub_pos.mpr hq2
  obtain ⟨hprod, ham⟩ := rpow_pair_prod_and_amgm (q := q) ht0
  have hexp : (1 + t ^ q) * (1 + t ^ (2 - q)) = 1 + (t ^ q + t ^ (2 - q)) + t ^ 2 := by
    rw [← hprod]; ring
  have hq_le1 : q * (2 - q) ≤ 1 := by nlinarith [sq_nonneg (q - 1)]
  have hlower : q * (2 - q) * (1 + t) ^ 2 ≤ (1 + t ^ q) * (1 + t ^ (2 - q)) := by
    have := mul_le_mul_of_nonneg_right hq_le1 (sq_nonneg (1 + t)); linarith
  have hsum_le : t ^ q + t ^ (2 - q) ≤ 1 + t := by
    rcases le_total q 1 with hq1 | h1q
    · have := Real.rpow_le_one ht0 ht1 hq0.le
      have := Real.rpow_le_rpow_of_exponent_ge' ht0 ht1 zero_le_one (by linarith : (1 : ℝ) ≤ 2 - q)
      rw [Real.rpow_one] at *; linarith
    · have := Real.rpow_le_one ht0 ht1 h2q.le
      have := Real.rpow_le_rpow_of_exponent_ge' ht0 ht1 zero_le_one h1q
      rw [Real.rpow_one] at *; linarith
  exact ⟨hlower, by nlinarith [ht0]⟩

/-- Comparability bounds for the symmetrized Bregman form: for `1 < p` and all `a, b : ℝ`,
`4(p-1)/p^2 (b^{\langle p/2 \rangle} - a^{\langle p/2 \rangle})^2 ≤`
`(b - a)(b^{\langle p-1 \rangle} - a^{\langle p-1 \rangle}) ≤`
`2 (b^{\langle p/2 \rangle} - a^{\langle p/2 \rangle})^2`. -/
theorem bregmanSymm_bounds {p : ℝ} (hp : 1 < p) (a b : ℝ) :
    4 * (p - 1) / p ^ 2 * (signedPow b (p / 2) - signedPow a (p / 2)) ^ 2 ≤
        (b - a) * (signedPow b (p - 1) - signedPow a (p - 1)) ∧
      (b - a) * (signedPow b (p - 1) - signedPow a (p - 1)) ≤
        2 * (signedPow b (p / 2) - signedPow a (p / 2)) ^ 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  wlog hab : |a| ≤ |b| generalizing a b
  · have hswap := this b a (le_of_not_ge hab)
    rwa [sub_sq_comm, show (a - b) * (signedPow a (p - 1) - signedPow b (p - 1)) =
      (b - a) * (signedPow b (p - 1) - signedPow a (p - 1)) by ring] at hswap
  wlog hb_nonneg : 0 ≤ b generalizing a b
  · have hneg := this (-a) (-b) (by simpa using hab) (neg_nonneg.mpr (le_of_not_ge hb_nonneg))
    simp only [signedPow_neg] at hneg
    rwa [show (-b - -a) * (-signedPow b (p - 1) - -signedPow a (p - 1)) =
        (b - a) * (signedPow b (p - 1) - signedPow a (p - 1)) by ring,
      show (-signedPow b (p / 2) - -signedPow a (p / 2)) ^ 2 =
        (signedPow b (p / 2) - signedPow a (p / 2)) ^ 2 by ring] at hneg
  rcases eq_or_lt_of_le hb_nonneg with rfl | hb_pos
  · obtain rfl : a = 0 := abs_nonpos_iff.mp (by simpa using hab); simp
  have hba : |a / b| ≤ 1 := by
    rw [abs_div, abs_of_pos hb_pos, div_le_one hb_pos]; rwa [abs_of_pos hb_pos] at hab
  let q : ℝ := 2 / p
  have hq0 : 0 < q := div_pos two_pos hp0
  have hq2 : q < 2 := by rw [show q = 2 / p from rfl, div_lt_iff₀ hp0]; linarith
  have hconst : 4 * (p - 1) / p ^ 2 = q * (2 - q) := by dsimp [q]; field_simp [hp0.ne']; ring
  have h2q : 2 - q = 2 * (p - 1) / p := by dsimp [q]; field_simp [hp0.ne']
  have ha_eq : a = b * (a / b) := (mul_div_cancel₀ a hb_pos.ne').symm
  have h_scale_sq : (signedPow b (p / 2) - signedPow a (p / 2)) ^ 2 =
      b ^ p * (1 - signedPow (a / b) (p / 2)) ^ 2 := by
    conv_lhs => rw [ha_eq, signedPow_mul_of_pos hb_pos, signedPow_of_pos hb_pos]
    rw [← show (b ^ (p / 2)) ^ 2 = b ^ p by
      rw [← Real.rpow_mul_natCast hb_pos.le, Nat.cast_ofNat, div_mul_cancel₀ p two_ne_zero]]; ring
  have h_scale_mid : (b - a) * (signedPow b (p - 1) - signedPow a (p - 1)) =
      b ^ p * ((1 - a / b) * (1 - signedPow (a / b) (p - 1))) := by
    conv_lhs => rw [ha_eq, signedPow_mul_of_pos hb_pos, signedPow_of_pos hb_pos]
    rw [← show b * b ^ (p - 1) = b ^ p by
      rw [mul_comm, ← Real.rpow_add_one hb_pos.ne' (p - 1), sub_add_cancel]]; ring
  rw [h_scale_sq, h_scale_mid]
  have hbp0 : 0 ≤ b ^ p := Real.rpow_nonneg hb_pos.le p
  suffices hunit :
      q * (2 - q) * (1 - signedPow (a / b) (p / 2)) ^ 2 ≤
          (1 - a / b) * (1 - signedPow (a / b) (p - 1)) ∧
        (1 - a / b) * (1 - signedPow (a / b) (p - 1)) ≤
          2 * (1 - signedPow (a / b) (p / 2)) ^ 2 by
    refine ⟨?_, ?_⟩
    · rw [hconst, mul_left_comm (q * (2 - q)) (b ^ p) _]
      exact mul_le_mul_of_nonneg_left hunit.1 hbp0
    · rw [mul_left_comm 2 (b ^ p) _]
      exact mul_le_mul_of_nonneg_left hunit.2 hbp0
  let x : ℝ := a / b
  have h_rpow_pair : ∀ y : ℝ, 0 ≤ y →
      y = (y ^ (p / 2)) ^ q ∧ signedPow y (p - 1) = (y ^ (p / 2)) ^ (2 - q) := fun y hy0 ↦ by
    refine ⟨by dsimp [q]; rw [← Real.rpow_mul hy0, show p / 2 * (2 / p) = 1 by
      field_simp [hp0.ne'], Real.rpow_one], ?_⟩
    rw [h2q]
    rcases eq_or_lt_of_le hy0 with rfl | hy_pos
    · simp [Real.zero_rpow (by positivity : p / 2 ≠ 0),
        Real.zero_rpow (by positivity : 2 * (p - 1) / p ≠ 0)]
    · rw [signedPow_of_pos hy_pos, ← Real.rpow_mul hy0]; congr 1; field_simp [hp0.ne']
  rcases le_total 0 x with hx0 | hx0
  · obtain ⟨htx, htp1⟩ := h_rpow_pair x hx0
    have ht1 : x ^ (p / 2) ≤ 1 :=
      Real.rpow_le_one hx0 (by rwa [abs_of_nonneg hx0] at hba) (by positivity)
    have ht_sp : signedPow x (p / 2) = x ^ (p / 2) := by
      rcases eq_or_lt_of_le hx0 with hxz | hx_pos
      · rw [← hxz, signedPow_zero, Real.zero_rpow (by positivity)]
      · exact signedPow_of_pos hx_pos _
    have hunit := bregmanSymm_unit_nonneg hq0 hq2 (Real.rpow_nonneg hx0 (p / 2)) ht1
    rwa [← htx, ← htp1, ← ht_sp] at hunit
  · let y : ℝ := -x; have hy0 : 0 ≤ y := neg_nonneg.mpr hx0
    obtain ⟨hty, htp1⟩ := h_rpow_pair y hy0
    have ht1 : y ^ (p / 2) ≤ 1 :=
      Real.rpow_le_one hy0 (by dsimp [y]; rwa [abs_of_nonpos hx0] at hba) (by positivity)
    have ht_sp : 1 - signedPow x (p / 2) = 1 + y ^ (p / 2) := by
      rw [show x = -y by dsimp [y]; ring, signedPow_neg, sub_neg_eq_add]
      rcases eq_or_lt_of_le hy0 with hyz | hy_pos
      · rw [← hyz, signedPow_zero, Real.zero_rpow (by positivity)]
      · rw [signedPow_of_pos hy_pos]
    have htp1' : 1 - signedPow x (p - 1) = 1 + (y ^ (p / 2)) ^ (2 - q) := by
      rw [show x = -y by dsimp [y]; ring, signedPow_neg, sub_neg_eq_add, htp1]
    have htx' : 1 - x = 1 + (y ^ (p / 2)) ^ q := by
      rw [show x = -y by dsimp [y]; ring, sub_neg_eq_add, ← hty]
    have hunit := bregmanSymm_unit_neg hq0 hq2 (Real.rpow_nonneg hy0 (p / 2)) ht1
    rwa [← htx', ← htp1', ← ht_sp] at hunit

/-- Doob conditioning algebraic identity for `bregmanPow`: for `1 < p`, `a₁, a₂ : ℝ`, and
`b₁, b₂ > 0`,
`F_p(a₁, a₂) = F_p(a₁/b₁, a₂/b₂) b₁^{p-1} b₂ + |a₂|^p (b₂^{p-1} - b₁^{p-1})/b₂^{p-1}`
`+ (p-1)|a₁|^p (b₁ - b₂)/b₁`. -/
theorem bregmanPow_doob_identity {p a₁ a₂ b₁ b₂ : ℝ} (hp : 1 < p) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    bregmanPow p a₁ a₂ =
      bregmanPow p (a₁ / b₁) (a₂ / b₂) * b₁ ^ (p - 1) * b₂ +
        |a₂| ^ p * ((b₂ ^ (p - 1) - b₁ ^ (p - 1)) / b₂ ^ (p - 1)) +
        (p - 1) * |a₁| ^ p * ((b₁ - b₂) / b₁) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hb₁p : 0 < b₁ ^ (p - 1) := Real.rpow_pos_of_pos hb₁ (p - 1)
  have hb₂p : 0 < b₂ ^ (p - 1) := Real.rpow_pos_of_pos hb₂ (p - 1)
  have hb₁_pow : b₁ ^ p = b₁ ^ (p - 1) * b₁ := by
    rw [← Real.rpow_add_one hb₁.ne' (p - 1), sub_add_cancel]
  have hb₂_pow : b₂ ^ p = b₂ ^ (p - 1) * b₂ := by
    rw [← Real.rpow_add_one hb₂.ne' (p - 1), sub_add_cancel]
  have ha₁_self := signedPow_sub_one_mul_self (a := a₁) hp0
  have h_lhs : p * signedPow a₁ (p - 1) * (a₂ - a₁) =
      p * signedPow a₁ (p - 1) * a₂ - p * |a₁| ^ p := by linear_combination -p * ha₁_self
  have hmul :
      p * (signedPow a₁ (p - 1) / b₁ ^ (p - 1)) * (a₂ / b₂ - a₁ / b₁) * b₁ ^ (p - 1) * b₂ =
        p * signedPow a₁ (p - 1) * a₂ - p * |a₁| ^ p * (b₂ / b₁) := by
    calc p * (signedPow a₁ (p - 1) / b₁ ^ (p - 1)) * (a₂ / b₂ - a₁ / b₁) * b₁ ^ (p - 1) * b₂
        = p * signedPow a₁ (p - 1) * a₂ - p * (signedPow a₁ (p - 1) * a₁) * (b₂ / b₁) := by
          field_simp [hb₁.ne', hb₂.ne', hb₁p.ne']
      _ = p * signedPow a₁ (p - 1) * a₂ - p * |a₁| ^ p * (b₂ / b₁) := by rw [ha₁_self]
  simp only [bregmanPow_def, abs_div, abs_of_pos hb₁, abs_of_pos hb₂,
    Real.div_rpow (abs_nonneg _) hb₁.le, Real.div_rpow (abs_nonneg _) hb₂.le,
    signedPow_div_of_pos hb₁]
  rw [h_lhs, sub_mul, sub_mul, hmul, hb₁_pow, hb₂_pow]
  field_simp [hb₁.ne', hb₂.ne', hb₁p.ne', hb₂p.ne']; ring

/-- Comparability of `F_p(a^{\langle 2/p \rangle}, b^{\langle 2/p \rangle})` with `(a - b)^2`
for `1 < p`. -/
theorem exists_bregmanPow_signedPow_two_div_le {p : ℝ} (hp : 1 < p) :
    ∃ c > 0, ∀ a b : ℝ,
      bregmanPow p (signedPow a (2 / p)) (signedPow b (2 / p)) ≤ c * (a - b) ^ 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨2 * p, by positivity, fun a b ↦ ?_⟩
  let x := signedPow a (2 / p); let y := signedPow b (2 / p)
  have hbd := (bregmanSymm_bounds hp x y).2
  have hxy_id : ∀ z : ℝ, signedPow (signedPow z (2 / p)) (p / 2) = z := fun z ↦ by
    rw [signedPow_signedPow, show 2 / p * (p / 2) = 1 by field_simp [hp0.ne'], signedPow_one]
  rw [hxy_id a, hxy_id b] at hbd
  calc bregmanPow p x y ≤ bregmanPow p x y + bregmanPow p y x :=
        le_add_of_nonneg_right (bregmanPow_nonneg hp.le y x)
    _ = p * ((y - x) * (signedPow y (p - 1) - signedPow x (p - 1))) := bregmanPow_add_symm p x y
    _ ≤ p * (2 * (b - a) ^ 2) := mul_le_mul_of_nonneg_left hbd hp0.le
    _ = (2 * p) * (a - b) ^ 2 := by rw [sub_sq_comm]; ring

/-! ### Canonical singular kernels `nuAlpha` and `muAlpha` -/

private lemma ofReal_mul_rpow_ennreal {r t s : ℝ} (hr : 0 < r) :
    (ENNReal.ofReal (r * t)) ^ s = ENNReal.ofReal (r ^ s) * (ENNReal.ofReal t) ^ s := by
  rw [ENNReal.ofReal_mul hr.le, ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top, ENNReal.ofReal_rpow_of_pos hr]

private lemma rpow_le_rpow_of_nonpos_ennreal {a b : ℝ≥0∞} {s : ℝ} (hab : a ≤ b) (hs : s ≤ 0) :
    b ^ s ≤ a ^ s := by
  simpa [← ENNReal.rpow_neg] using
    ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hab (neg_nonneg.mpr hs))

/-- The canonical homogeneous kernel `\nu_\alpha(x, y) := |x - y|^{-\alpha - 1}` valued in
`ℝ≥0∞`, so diagonal entries take `⊤` when `-1 < \alpha`. -/
noncomputable def nuAlpha (α x y : ℝ) : ℝ≥0∞ := (ENNReal.ofReal |x - y|) ^ (-α - 1)

/-- Defining formula for `nuAlpha`. -/
theorem nuAlpha_def (α x y : ℝ) : nuAlpha α x y = (ENNReal.ofReal |x - y|) ^ (-α - 1) := rfl

/-- Diagonal evaluation of `nuAlpha`: for `-1 < α`, `nuAlpha α x x = ⊤`. -/
theorem nuAlpha_self {α : ℝ} (hα : -1 < α) (x : ℝ) : nuAlpha α x x = ⊤ := by
  simp [nuAlpha_def, ENNReal.zero_rpow_of_neg (by linarith : -α - 1 < 0)]

/-- Off-diagonal evaluation of `nuAlpha` as `ENNReal.ofReal (|x - y| ^ (-α - 1))`. -/
theorem nuAlpha_of_ne (α : ℝ) {x y : ℝ} (hxy : x ≠ y) :
    nuAlpha α x y = ENNReal.ofReal (|x - y| ^ (-α - 1)) := by
  rw [nuAlpha_def, ENNReal.ofReal_rpow_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy))]

/-- Symmetry of `nuAlpha`. -/
theorem nuAlpha_symm (α x y : ℝ) : nuAlpha α x y = nuAlpha α y x := by
  simp [nuAlpha_def, abs_sub_comm]

/-- Homogeneity of order `-α - 1` for `nuAlpha`. -/
theorem nuAlpha_homog (α : ℝ) {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    nuAlpha α (r * x) (r * y) = ENNReal.ofReal (r ^ (-α - 1)) * nuAlpha α x y := by
  rw [nuAlpha_def, nuAlpha_def, ← mul_sub, abs_mul, abs_of_pos hr]; exact ofReal_mul_rpow_ennreal hr

/-- Reflection invariance of `nuAlpha`. -/
theorem nuAlpha_neg (α x y : ℝ) : nuAlpha α (-x) (-y) = nuAlpha α x y := by
  rw [nuAlpha_def, nuAlpha_def, show |-x - -y| = |x - y| by rw [← abs_neg]; congr 1; ring]

/-- Joint Borel measurability of `nuAlpha α`. -/
@[fun_prop] theorem measurable_nuAlpha (α : ℝ) : Measurable (Function.uncurry (nuAlpha α)) := by
  change Measurable (fun p : ℝ × ℝ ↦ (ENNReal.ofReal |p.1 - p.2|) ^ (-α - 1))
  exact (ENNReal.measurable_ofReal.comp
    (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))).pow_const _

/-- The dominating kernel `\mu_\alpha(x, y) := (\max(|x|, |y|))^{-\alpha - 1}` valued in
`ℝ≥0∞`. -/
noncomputable def muAlpha (α x y : ℝ) : ℝ≥0∞ := (ENNReal.ofReal (max |x| |y|)) ^ (-α - 1)

/-- Defining formula for `muAlpha`. -/
theorem muAlpha_def (α x y : ℝ) :
    muAlpha α x y = (ENNReal.ofReal (max |x| |y|)) ^ (-α - 1) := rfl

/-- Symmetry of `muAlpha`. -/
theorem muAlpha_symm (α x y : ℝ) : muAlpha α x y = muAlpha α y x := by simp [muAlpha_def, max_comm]

/-- Homogeneity of order `-α - 1` for `muAlpha`. -/
theorem muAlpha_homog (α : ℝ) {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    muAlpha α (r * x) (r * y) = ENNReal.ofReal (r ^ (-α - 1)) * muAlpha α x y := by
  rw [muAlpha_def, muAlpha_def, abs_mul, abs_mul, abs_of_pos hr, ← mul_max_of_nonneg _ _ hr.le]
  exact ofReal_mul_rpow_ennreal hr

/-- When `x` and `y` have the same sign (or one vanishes) and `-1 ≤ α`,
`muAlpha α x y ≤ nuAlpha α x y`. -/
theorem muAlpha_le_nuAlpha {α : ℝ} (hα : -1 ≤ α) {x y : ℝ} (hxy : 0 ≤ x * y) :
    muAlpha α x y ≤ nuAlpha α x y := by
  rw [muAlpha_def, nuAlpha_def]
  refine rpow_le_rpow_of_nonpos_ennreal (ENNReal.ofReal_le_ofReal ?_) (by linarith)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hy := nonpos_of_mul_nonneg_right hxy hx
    rw [abs_of_neg hx, abs_of_nonpos hy, abs_sub_le_iff]
    constructor <;> linarith [le_max_left (-x) (-y), le_max_right (-x) (-y)]
  · simp
  · have hy := nonneg_of_mul_nonneg_right hxy hx
    rw [abs_of_pos hx, abs_of_nonneg hy, abs_sub_le_iff]
    constructor <;> linarith [le_max_left x y, le_max_right x y]

/-- When `x` and `y` have opposite signs (or one vanishes) and `-1 ≤ α`,
`nuAlpha α x y ≤ muAlpha α x y`. -/
theorem nuAlpha_le_muAlpha_of_mul_nonpos {α : ℝ} (hα : -1 ≤ α) {x y : ℝ} (hxy : x * y ≤ 0) :
    nuAlpha α x y ≤ muAlpha α x y := by
  rw [muAlpha_def, nuAlpha_def]
  refine rpow_le_rpow_of_nonpos_ennreal (ENNReal.ofReal_le_ofReal ?_) (by linarith)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hy : 0 ≤ y := by nlinarith
    rw [abs_of_neg hx, abs_of_nonneg hy, abs_of_nonpos (by linarith : x - y ≤ 0)]
    exact max_le (by linarith) (by linarith)
  · simp
  · have hy : y ≤ 0 := by nlinarith
    rw [abs_of_pos hx, abs_of_nonpos hy, abs_of_nonneg (by linarith : 0 ≤ x - y)]
    exact max_le (by linarith) (by linarith)

/-- Global comparison `muAlpha α x y ≤ 2^{α + 1} nuAlpha α x y` for `-1 ≤ α`. -/
theorem muAlpha_le_mul_nuAlpha {α : ℝ} (hα : -1 ≤ α) (x y : ℝ) :
    muAlpha α x y ≤ ENNReal.ofReal (2 ^ (α + 1)) * nuAlpha α x y := by
  have hle : |x - y| ≤ 2 * max |x| |y| := by
    linarith [abs_sub x y, le_max_left |x| |y|, le_max_right |x| |y|]
  have hpow : ENNReal.ofReal (2 ^ (-α - 1)) * muAlpha α x y ≤ nuAlpha α x y := by
    rw [muAlpha_def, ← ofReal_mul_rpow_ennreal two_pos]
    exact rpow_le_rpow_of_nonpos_ennreal (ENNReal.ofReal_le_ofReal hle) (by linarith)
  calc muAlpha α x y
      = ENNReal.ofReal (2 ^ (α + 1)) * (ENNReal.ofReal (2 ^ (-α - 1)) * muAlpha α x y) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _),
          ← Real.rpow_add two_pos, show α + 1 + (-α - 1) = 0 by ring, Real.rpow_zero,
          ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (2 ^ (α + 1)) * nuAlpha α x y := by gcongr

/-- Joint Borel measurability of `muAlpha α`. -/
@[fun_prop] theorem measurable_muAlpha (α : ℝ) : Measurable (Function.uncurry (muAlpha α)) := by
  change Measurable (fun p : ℝ × ℝ ↦ (ENNReal.ofReal (max |p.1| |p.2|)) ^ (-α - 1))
  exact (ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp measurable_fst).max
    (continuous_abs.measurable.comp measurable_snd))).pow_const _

/-! ### Kernel typeclasses and reducibility -/

/-- The class `K_\alpha` of symmetric Borel measurable kernels `k : ℝ → ℝ → ℝ≥0∞` that are
positively homogeneous of degree `-α - 1` and dominated by a positive multiple of `nuAlpha α`. -/
class IsHomogKernel (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) : Prop where
  /-- Joint Borel measurability of `k`. -/
  measurable : Measurable (Function.uncurry k)
  /-- Symmetry `k x y = k y x`. -/
  symm : ∀ x y, k x y = k y x
  /-- Positive homogeneity of order `-α - 1`. -/
  homog : ∀ {r : ℝ}, 0 < r → ∀ x y, k (r * x) (r * y) = ENNReal.ofReal (r ^ (-α - 1)) * k x y
  /-- Domination by a positive multiple of `nuAlpha α`. -/
  bound_nu : ∃ c : ℝ, 0 < c ∧ ∀ x y, k x y ≤ ENNReal.ofReal c * nuAlpha α x y

namespace IsHomogKernel

/-- Measurability of `x ↦ k x y` for fixed `y`. -/
theorem measurable_left {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] (y : ℝ) :
    Measurable (fun x ↦ k x y) :=
  (IsHomogKernel.measurable (α := α) (k := k)).comp (measurable_id.prodMk measurable_const)

/-- Measurability of `y ↦ k x y` for fixed `x`. -/
theorem measurable_right {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] (x : ℝ) :
    Measurable (fun y ↦ k x y) :=
  (IsHomogKernel.measurable (α := α) (k := k)).comp (measurable_const.prodMk measurable_id)

/-- Reduction of `k x y` to `k 1 (y / x)` for `0 < x`. -/
theorem homog_one {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] {x : ℝ} (hx : 0 < x) (y : ℝ) :
    k x y = ENNReal.ofReal (x ^ (-α - 1)) * k 1 (y / x) := by
  rw [← IsHomogKernel.homog hx 1 (y / x), mul_one, mul_div_cancel₀ y hx.ne']

/-- Reduction of `k x y` to `k (-1) (y / (-x))` for `x < 0`. -/
theorem homog_neg_one {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] {x : ℝ} (hx : x < 0)
    (y : ℝ) : k x y = ENNReal.ofReal ((-x) ^ (-α - 1)) * k (-1) (y / (-x)) := by
  rw [← IsHomogKernel.homog (neg_pos.mpr hx) (-1) (y / (-x)), mul_neg_one, neg_neg,
    mul_div_cancel₀ y (neg_pos.mpr hx).ne']

/-- Inversion identity `k 1 t = t^{-α - 1} k 1 t⁻¹` for `0 < t`. -/
theorem ofReal_rpow_mul_inv {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] {t : ℝ} (ht : 0 < t) :
    k 1 t = ENNReal.ofReal (t ^ (-α - 1)) * k 1 t⁻¹ := by
  rw [IsHomogKernel.symm (α := α) (k := k) 1 t, IsHomogKernel.homog_one (α := α) (k := k) ht 1,
    one_div]

/-- Cross-sign inversion identity `k (-1) t = t^{-α - 1} k 1 (-t⁻¹)` for `0 < t`. -/
theorem neg_one_eq_ofReal_rpow_mul_inv {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] {t : ℝ}
    (ht : 0 < t) : k (-1) t = ENNReal.ofReal (t ^ (-α - 1)) * k 1 (-t⁻¹) := by
  rw [IsHomogKernel.symm (α := α) (k := k) (-1) t,
    IsHomogKernel.homog_one (α := α) (k := k) ht (-1), neg_div, one_div]

end IsHomogKernel

/-- The identically zero kernel belongs to `K_\alpha`. -/
theorem isHomogKernel_zero (α : ℝ) : IsHomogKernel α (fun _ _ ↦ 0) where
  measurable := measurable_const; symm _ _ := rfl; homog _ _ _ := by simp
  bound_nu := ⟨1, one_pos, fun _ _ ↦ bot_le⟩

/-- The canonical kernel `nuAlpha α` belongs to `K_\alpha`. -/
theorem isHomogKernel_nuAlpha (α : ℝ) : IsHomogKernel α (nuAlpha α) where
  measurable := measurable_nuAlpha α; symm := nuAlpha_symm α
  homog hr := nuAlpha_homog α hr; bound_nu := ⟨1, one_pos, fun x y ↦ by simp⟩

/-- Scaling a kernel in `K_\alpha` by `ENNReal.ofReal c` with `0 ≤ c` remains in `K_\alpha`. -/
theorem isHomogKernel_const_mul {α c : ℝ} (hc : 0 ≤ c) {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] :
    IsHomogKernel α (fun x y ↦ ENNReal.ofReal c * k x y) where
  measurable := measurable_const.mul (IsHomogKernel.measurable (α := α) (k := k))
  symm x y := by rw [IsHomogKernel.symm (α := α) (k := k) x y]
  homog hr x y := by rw [IsHomogKernel.homog (α := α) (k := k) hr x y, mul_left_comm]
  bound_nu := by
    obtain ⟨c₀, hc₀, hbd⟩ := IsHomogKernel.bound_nu (α := α) (k := k)
    rcases hc.eq_or_lt with rfl | hc_pos
    · exact ⟨1, one_pos, fun x y ↦ by simp⟩
    · refine ⟨c * c₀, mul_pos hc_pos hc₀, fun x y ↦ ?_⟩
      rw [ENNReal.ofReal_mul hc, mul_assoc]; have := hbd x y; gcongr

/-- Restricting a kernel in `K_\alpha` to `(0, ∞) × (0, ∞)` stays in `K_\alpha`. -/
theorem isHomogKernel_restrictPos {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] :
    IsHomogKernel α (fun x y ↦ if 0 < x ∧ 0 < y then k x y else 0) where
  measurable := by
    change Measurable (fun p : ℝ × ℝ ↦ if 0 < p.1 ∧ 0 < p.2 then Function.uncurry k p else 0)
    exact Measurable.ite (measurableSet_Ioi.prod measurableSet_Ioi)
      (IsHomogKernel.measurable (α := α) (k := k)) measurable_const
  symm x y := by
    by_cases hxy : 0 < x ∧ 0 < y
    · simp [hxy, IsHomogKernel.symm (α := α) (k := k) x y]
    · have hyx : ¬ (0 < y ∧ 0 < x) := fun h ↦ hxy ⟨h.2, h.1⟩; simp [hxy, hyx]
  homog {r} hr x y := by
    have h1 := mul_pos_iff_of_pos_left hr (b := x); have h2 := mul_pos_iff_of_pos_left hr (b := y)
    by_cases hxy : 0 < x ∧ 0 < y
    · simp only [hxy, h1.mpr hxy.1, h2.mpr hxy.2, and_self, ↓reduceIte,
        IsHomogKernel.homog (α := α) (k := k) hr x y]
    · simp [hxy, h1, h2]
  bound_nu := by
    obtain ⟨c, hc, hbd⟩ := IsHomogKernel.bound_nu (α := α) (k := k)
    exact ⟨c, hc, fun x y ↦ by split_ifs <;> [exact hbd x y; exact bot_le]⟩

/-- Reflecting a kernel `(x, y) ↦ k (-x) (-y)` preserves `K_\alpha`. -/
theorem isHomogKernel_reflect {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] :
    IsHomogKernel α (fun x y ↦ k (-x) (-y)) where
  measurable := (IsHomogKernel.measurable (α := α) (k := k)).comp
    (measurable_fst.neg.prodMk measurable_snd.neg)
  symm x y := IsHomogKernel.symm (α := α) (k := k) (-x) (-y)
  homog {r} hr x y := by
    rw [show -(r * x) = r * (-x) by ring, show -(r * y) = r * (-y) by ring,
      IsHomogKernel.homog (α := α) (k := k) hr (-x) (-y)]
  bound_nu := by
    obtain ⟨c, hc, hbd⟩ := IsHomogKernel.bound_nu (α := α) (k := k)
    exact ⟨c, hc, fun x y ↦ by simpa [nuAlpha_neg] using hbd (-x) (-y)⟩

/-- The subclass `K_\alpha^0` of kernels in `K_\alpha` bounded by a positive multiple of
`muAlpha α`. -/
class IsMuBoundedKernel (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) : Prop extends IsHomogKernel α k where
  /-- Domination by a positive multiple of `muAlpha α`. -/
  bound_mu : ∃ c : ℝ, 0 < c ∧ ∀ x y, k x y ≤ ENNReal.ofReal c * muAlpha α x y

/-- Characterization of `K_\alpha^0` via boundedness on `(0, 1]` at `x = ±1`. -/
theorem isMuBoundedKernel_iff_bdd_unit {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] :
    IsMuBoundedKernel α k ↔
      ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        k 1 t ≤ ENNReal.ofReal c ∧ k (-1) (-t) ≤ ENNReal.ofReal c := by
  constructor
  · intro hk; obtain ⟨c, hc, hbd⟩ := hk.bound_mu; refine ⟨c, hc, fun t ht ↦ ?_⟩
    exact ⟨by simpa [muAlpha_def, abs_of_nonneg ht.1.le, max_eq_left ht.2] using hbd 1 t,
      by simpa [muAlpha_def, abs_of_nonneg ht.1.le, max_eq_left ht.2] using hbd (-1) (-t)⟩
  · rintro ⟨c, hc, hbd⟩
    obtain ⟨cν, hcν, hν⟩ := IsHomogKernel.bound_nu (α := α) (k := k)
    let C₀ : ℝ := if -1 ≤ α then cν else cν * 2 ^ (-α - 1); let C : ℝ := max c C₀
    have hc_le_C : ENNReal.ofReal c ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (le_max_left _ _)
    have hC₀_le_C : ENNReal.ofReal C₀ ≤ ENNReal.ofReal C :=
      ENNReal.ofReal_le_ofReal (le_max_right _ _)
    refine ⟨⟨C, lt_of_lt_of_le hc (le_max_left c C₀), fun x y ↦ ?_⟩⟩
    rcases le_or_gt (x * y) 0 with hxy | hxy
    · by_cases hα : -1 ≤ α
      · have hC₀_eq : C₀ = cν := by simp [C₀, hα]
        calc k x y ≤ ENNReal.ofReal cν * nuAlpha α x y := hν x y
          _ ≤ ENNReal.ofReal cν * muAlpha α x y := by
              have := nuAlpha_le_muAlpha_of_mul_nonpos hα hxy; gcongr
          _ ≤ ENNReal.ofReal C * muAlpha α x y := by rw [← hC₀_eq]; gcongr
      · have hα' : 0 ≤ -α - 1 := by linarith
        have hC₀_eq : C₀ = cν * 2 ^ (-α - 1) := by simp [C₀, hα]
        have hle : |x - y| ≤ 2 * max |x| |y| := by
          linarith [abs_sub x y, le_max_left |x| |y|, le_max_right |x| |y|]
        have hnu : nuAlpha α x y ≤ ENNReal.ofReal (2 ^ (-α - 1)) * muAlpha α x y := by
          rw [nuAlpha_def, muAlpha_def, ← ofReal_mul_rpow_ennreal two_pos]
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) hα'
        calc k x y ≤ ENNReal.ofReal cν * nuAlpha α x y := hν x y
          _ ≤ ENNReal.ofReal C₀ * muAlpha α x y := by
              rw [hC₀_eq, ENNReal.ofReal_mul hcν.le, mul_assoc]; gcongr
          _ ≤ ENNReal.ofReal C * muAlpha α x y := by gcongr
    · rcases mul_pos_iff.mp hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · clear hxy; wlog hyx : y ≤ x generalizing x y
        · rw [IsHomogKernel.symm (α := α) (k := k) x y, muAlpha_symm]
          exact this y x hy hx (le_of_not_ge hyx)
        have hmu : muAlpha α x y = ENNReal.ofReal (x ^ (-α - 1)) := by
          rw [muAlpha_def, abs_of_pos hx, abs_of_pos hy, max_eq_left hyx,
            ENNReal.ofReal_rpow_of_pos hx]
        have hbd1 := (hbd (y / x) ⟨div_pos hy hx, (div_le_one hx).mpr hyx⟩).1
        calc k x y = ENNReal.ofReal (x ^ (-α - 1)) * k 1 (y / x) := IsHomogKernel.homog_one hx y
          _ ≤ ENNReal.ofReal c * muAlpha α x y := by rw [hmu, mul_comm]; gcongr
          _ ≤ ENNReal.ofReal C * muAlpha α x y := by gcongr
      · clear hxy; wlog hxy_le : x ≤ y generalizing x y
        · rw [IsHomogKernel.symm (α := α) (k := k) x y, muAlpha_symm]
          exact this y x hy hx (le_of_not_ge hxy_le)
        have hnx : 0 < -x := neg_pos.mpr hx; have hnyx : -y ≤ -x := neg_le_neg hxy_le
        have hmu : muAlpha α x y = ENNReal.ofReal ((-x) ^ (-α - 1)) := by
          rw [muAlpha_def, abs_of_neg hx, abs_of_neg hy, max_eq_left hnyx,
            ENNReal.ofReal_rpow_of_pos hnx]
        have hbd2 := (hbd ((-y) / (-x)) ⟨div_pos (neg_pos.mpr hy) hnx, (div_le_one hnx).mpr hnyx⟩).2
        calc k x y = ENNReal.ofReal ((-x) ^ (-α - 1)) * k (-1) (y / (-x)) :=
              IsHomogKernel.homog_neg_one hx y
          _ ≤ ENNReal.ofReal c * muAlpha α x y := by
              rw [show y / (-x) = -((-y) / (-x)) by ring, hmu, mul_comm]; gcongr
          _ ≤ ENNReal.ofReal C * muAlpha α x y := by gcongr

/-- A kernel `k` is *reducible* if `k (-1) t = 0` for a.e. `t ∈ (0, ∞)`. -/
def IsReducibleKernel (_α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) : Prop :=
  ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi 0)), k (-1) t = 0

/-- A kernel `k` is *irreducible* if it is not reducible. -/
def IsIrreducibleKernel (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) : Prop := ¬ IsReducibleKernel α k

/-- Characterization of `IsReducibleKernel`. -/
theorem isReducibleKernel_iff {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} :
    IsReducibleKernel α k ↔
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi 0)), k (-1) t = 0 := Iff.rfl

/-- Characterization of `IsIrreducibleKernel`. -/
theorem isIrreducibleKernel_iff {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} :
    IsIrreducibleKernel α k ↔ ¬ IsReducibleKernel α k := Iff.rfl

/-- A kernel `k ∈ K_\alpha` is reducible if and only if `k x y = 0` for a.e. `(x, y) ∈ ℝ²` with
`x * y < 0`. -/
theorem isReducibleKernel_iff_ae_mul_neg {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] :
    IsReducibleKernel α k ↔
      ∀ᵐ p ∂(MeasureTheory.volume.restrict {p : ℝ × ℝ | p.1 * p.2 < 0}), k p.1 p.2 = 0 := by
  let S : Set ℝ := {t : ℝ | 0 < t ∧ k (-1) t ≠ 0}
  let E₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < 0 ∧ 0 < p.2 ∧ k p.1 p.2 ≠ 0}
  let E₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.2 < 0 ∧ k p.1 p.2 ≠ 0}
  have hred_iff : IsReducibleKernel α k ↔ MeasureTheory.volume S = 0 := by
    rw [isReducibleKernel_iff, ae_restrict_iff' measurableSet_Ioi, ae_iff,
      show {a : ℝ | ¬ (a ∈ Set.Ioi 0 → k (-1) a = 0)} = S by ext t; simp [S]]
  have hE₁_meas : MeasurableSet E₁ :=
    (measurableSet_lt measurable_fst measurable_const).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        ((IsHomogKernel.measurable (α := α) (k := k)) (measurableSet_singleton 0)).compl)
  have hvol_E₂ : MeasureTheory.volume E₂ = MeasureTheory.volume E₁ := by
    have hE₂_eq : E₂ = Prod.swap ⁻¹' E₁ := by
      ext p; simp only [E₁, E₂, Set.mem_preimage, Prod.fst_swap, Prod.snd_swap, Set.mem_ofPred_eq]
      rw [IsHomogKernel.symm (α := α) (k := k) p.2 p.1]; tauto
    rw [hE₂_eq, MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
    exact MeasureTheory.Measure.measurePreserving_swap.measure_preimage hE₁_meas.nullMeasurableSet
  have hae_iff :
      (∀ᵐ p ∂(MeasureTheory.volume.restrict {p : ℝ × ℝ | p.1 * p.2 < 0}), k p.1 p.2 = 0) ↔
        MeasureTheory.volume E₁ = 0 := by
    have hE_eq : {a : ℝ × ℝ | ¬ (a ∈ {p : ℝ × ℝ | p.1 * p.2 < 0} → k a.1 a.2 = 0)} = E₁ ∪ E₂ := by
      ext p; simp only [E₁, E₂, Set.mem_union, Set.mem_ofPred_eq, not_imp]
      refine ⟨fun ⟨hp, hk⟩ ↦ (mul_neg_iff.mp hp).elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, h2, hk⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1, h2, hk⟩), fun h ↦ h.elim
        (fun ⟨h1, h2, hk⟩ ↦ ⟨mul_neg_of_neg_of_pos h1 h2, hk⟩)
        (fun ⟨h1, h2, hk⟩ ↦ ⟨mul_neg_of_pos_of_neg h1 h2, hk⟩)⟩
    have hm : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 < 0} :=
      measurableSet_lt (measurable_fst.mul measurable_snd) measurable_const
    rw [ae_restrict_iff' hm, ae_iff, hE_eq]
    exact ⟨fun h ↦ le_antisymm (le_trans (measure_mono Set.subset_union_left) h.le) bot_le,
      fun h ↦ le_antisymm ((measure_union_le E₁ E₂).trans (by rw [h, hvol_E₂, h, add_zero]))
        bot_le⟩
  rw [hred_iff, hae_iff, MeasureTheory.Measure.volume_eq_prod ℝ ℝ,
    MeasureTheory.Measure.measure_prod_null hE₁_meas]
  have hslice : ∀ {x : ℝ}, x < 0 →
      (MeasureTheory.volume {y : ℝ | (x, y) ∈ E₁} = 0 ↔ MeasureTheory.volume S = 0) := by
    intro x hx; let r : ℝ := -x; have hr : 0 < r := neg_pos.mpr hx
    have hrpow : ENNReal.ofReal (r ^ (-α - 1)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr (-α - 1))).ne'
    have hset : {y : ℝ | (x, y) ∈ E₁} = (fun y ↦ r⁻¹ * y) ⁻¹' S := by
      ext y; simp only [E₁, S, Set.mem_preimage, Set.mem_ofPred_eq]
      rw [IsHomogKernel.homog_neg_one (α := α) (k := k) hx y, div_eq_inv_mul]
      have hy_iff : 0 < y ↔ 0 < r⁻¹ * y := (mul_pos_iff_of_pos_left (inv_pos.mpr hr)).symm
      exact ⟨fun ⟨_, hy, hk⟩ ↦ ⟨hy_iff.mp hy, fun h0 ↦ hk (by rw [h0, mul_zero])⟩,
        fun ⟨hy, hk⟩ ↦ ⟨hx, hy_iff.mpr hy, mul_ne_zero hrpow hk⟩⟩
    rw [hset, Real.volume_preimage_mul_left (inv_ne_zero hr.ne'), inv_inv, abs_of_pos hr]
    simp [ENNReal.ofReal_eq_zero, hr.not_ge]
  refine ⟨fun hS ↦ Filter.Eventually.of_forall fun x ↦ ?_, fun hae ↦ ?_⟩
  · change MeasureTheory.volume {y : ℝ | (x, y) ∈ E₁} = 0
    rcases lt_or_ge x 0 with hx | hx
    · exact (hslice hx).mpr hS
    · rw [show {y : ℝ | (x, y) ∈ E₁} = ∅ from (by
        ext y; simp only [E₁, Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq]
        rintro ⟨hx', _⟩; linarith), measure_empty]
  · have hfreq : ∃ x ∈ Set.Iio (0 : ℝ), MeasureTheory.volume {y : ℝ | (x, y) ∈ E₁} = 0 := by
      by_contra hnone; push Not at hnone
      have hne : MeasureTheory.volume (Set.Iio (0 : ℝ)) ≠ 0 := by simp [Real.volume_Iio]
      exact hne (le_antisymm ((measure_mono fun x hx ↦ hnone x hx).trans (ae_iff.mp hae).le)
        bot_le)
    obtain ⟨x, hx, hvol⟩ := hfreq; exact (hslice hx).mp hvol

/-! ### Sobolev–Bregman forms, test functions, weighted spaces, Hardy weights, and ground states -/

/-- The Sobolev–Bregman form `\mathcal{E}_{k, p}[u]` defined in `ℝ≥0∞`:
`2⁻¹ * ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((u x - u y) * (u x ^ ⟨p-1⟩ - u y ^ ⟨p-1⟩)) * k x y`. -/
noncomputable def sobolevBregmanForm (k : ℝ → ℝ → ℝ≥0∞) (p : ℝ) (u : ℝ → ℝ) : ℝ≥0∞ :=
  2⁻¹ * ∫⁻ x, ∫⁻ y,
    ENNReal.ofReal ((u x - u y) * (signedPow (u x) (p - 1) - signedPow (u y) (p - 1))) * k x y

/-- Defining formula for `sobolevBregmanForm`. -/
theorem sobolevBregmanForm_def (k : ℝ → ℝ → ℝ≥0∞) (p : ℝ) (u : ℝ → ℝ) :
    sobolevBregmanForm k p u = 2⁻¹ * ∫⁻ x, ∫⁻ y,
      ENNReal.ofReal ((u x - u y) * (signedPow (u x) (p - 1) - signedPow (u y) (p - 1))) *
        k x y := rfl

/-- The quadratic Dirichlet form `\mathcal{E}_k[u] := \mathcal{E}_{k, 2}[u]`. -/
noncomputable def quadDirichletForm (k : ℝ → ℝ → ℝ≥0∞) (u : ℝ → ℝ) : ℝ≥0∞ :=
  sobolevBregmanForm k 2 u

/-- Defining formula for `quadDirichletForm`. -/
theorem quadDirichletForm_def (k : ℝ → ℝ → ℝ≥0∞) (u : ℝ → ℝ) :
    quadDirichletForm k u = sobolevBregmanForm k 2 u := rfl

/-- Explicit squared-difference expression for `quadDirichletForm`. -/
theorem quadDirichletForm_eq (k : ℝ → ℝ → ℝ≥0∞) (u : ℝ → ℝ) :
    quadDirichletForm k u = 2⁻¹ * ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((u x - u y) ^ 2) * k x y := by
  rw [quadDirichletForm_def, sobolevBregmanForm_def, show (2 : ℝ) - 1 = 1 by norm_num]
  simp only [signedPow_one, ← sq]

/-- Bregman-divergence representation of `sobolevBregmanForm` for any symmetric measurable kernel
and `1 ≤ p`. -/
theorem sobolevBregmanForm_eq_bregmanPow_of_symm {k : ℝ → ℝ → ℝ≥0∞}
    (hk_meas : Measurable (Function.uncurry k)) (hk_symm : ∀ x y, k x y = k y x)
    {p : ℝ} (hp : 1 ≤ p) {u : ℝ → ℝ} (hu : Measurable u) :
    sobolevBregmanForm k p u =
      (ENNReal.ofReal p)⁻¹ *
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (bregmanPow p (u x) (u y)) * k x y := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let f : ℝ → ℝ → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (bregmanPow p (u x) (u y)) * k x y
  let g : ℝ → ℝ → ℝ≥0∞ := fun x y ↦
    ENNReal.ofReal ((u x - u y) * (signedPow (u x) (p - 1) - signedPow (u y) (p - 1))) * k x y
  have hf_meas : Measurable (Function.uncurry f) := (ENNReal.measurable_ofReal.comp
    ((measurable_bregmanPow p).comp ((hu.comp measurable_fst).prodMk
      (hu.comp measurable_snd)))).mul hk_meas
  have hg_meas : Measurable (Function.uncurry g) := by
    have hsp := (measurable_signedPow (p - 1)).comp hu
    exact (ENNReal.measurable_ofReal.comp (((hu.comp measurable_fst).sub
      (hu.comp measurable_snd)).mul ((hsp.comp measurable_fst).sub
        (hsp.comp measurable_snd)))).mul hk_meas
  have hf_int_meas : Measurable (fun x ↦ ∫⁻ y, f x y) := hf_meas.lintegral_prod_right'
  have hg_int_meas : Measurable (fun x ↦ ∫⁻ y, g x y) := hg_meas.lintegral_prod_right'
  have hsymm_int : ∫⁻ x, ∫⁻ y, f y x =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (bregmanPow p (u y) (u x)) * k x y :=
    lintegral_congr fun x ↦ lintegral_congr fun y ↦ by dsimp [f]; rw [hk_symm y x]
  have hdouble : (2 : ℝ≥0∞) * ∫⁻ x, ∫⁻ y, f x y = ENNReal.ofReal p * ∫⁻ x, ∫⁻ y, g x y := by
    calc (2 : ℝ≥0∞) * ∫⁻ x, ∫⁻ y, f x y
        = (∫⁻ x, ∫⁻ y, f x y) +
            (∫⁻ x, ∫⁻ y, ENNReal.ofReal (bregmanPow p (u y) (u x)) * k x y) := by
          rw [two_mul, lintegral_lintegral_swap hf_meas.aemeasurable, hsymm_int]
      _ = ∫⁻ x, ((∫⁻ y, f x y) + ∫⁻ y, ENNReal.ofReal (bregmanPow p (u y) (u x)) * k x y) :=
          (lintegral_add_left hf_int_meas _).symm
      _ = ∫⁻ x, ∫⁻ y, (f x y + ENNReal.ofReal (bregmanPow p (u y) (u x)) * k x y) :=
          lintegral_congr fun x ↦ (lintegral_add_left hf_meas.of_uncurry_left _).symm
      _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal p * g x y := lintegral_congr fun x ↦ lintegral_congr fun y ↦ by
          dsimp [f, g]
          rw [← add_mul, ← ENNReal.ofReal_add (bregmanPow_nonneg hp _ _) (bregmanPow_nonneg hp _ _),
            bregmanPow_add_symm, ENNReal.ofReal_mul hp0.le, mul_assoc,
            show (u y - u x) * (signedPow (u y) (p - 1) - signedPow (u x) (p - 1)) =
              (u x - u y) * (signedPow (u x) (p - 1) - signedPow (u y) (p - 1)) by ring]
      _ = ∫⁻ x, ENNReal.ofReal p * ∫⁻ y, g x y :=
          lintegral_congr fun x ↦ lintegral_const_mul _ hg_meas.of_uncurry_left
      _ = ENNReal.ofReal p * ∫⁻ x, ∫⁻ y, g x y := lintegral_const_mul _ hg_int_meas
  rw [sobolevBregmanForm_def]
  change 2⁻¹ * ∫⁻ x, ∫⁻ y, g x y = (ENNReal.ofReal p)⁻¹ * ∫⁻ x, ∫⁻ y, f x y
  have h2_inv : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hp_inv : (ENNReal.ofReal p)⁻¹ * ENNReal.ofReal p = 1 :=
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  calc 2⁻¹ * ∫⁻ x, ∫⁻ y, g x y
      = (ENNReal.ofReal p)⁻¹ * (2⁻¹ * (ENNReal.ofReal p * ∫⁻ x, ∫⁻ y, g x y)) := by
        rw [mul_left_comm (ENNReal.ofReal p)⁻¹ 2⁻¹ _, ← mul_assoc (ENNReal.ofReal p)⁻¹ _,
          hp_inv, one_mul]
    _ = (ENNReal.ofReal p)⁻¹ * (2⁻¹ * (2 * ∫⁻ x, ∫⁻ y, f x y)) := by rw [hdouble]
    _ = (ENNReal.ofReal p)⁻¹ * ∫⁻ x, ∫⁻ y, f x y := by rw [← mul_assoc 2⁻¹ 2, h2_inv, one_mul]

/-- Bregman-divergence representation of `sobolevBregmanForm k p u` for `k ∈ K_\alpha`, `1 ≤ p`,
and measurable `u : ℝ → ℝ`. -/
theorem sobolevBregmanForm_eq_bregmanPow {α p : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hp : 1 ≤ p) {u : ℝ → ℝ} (hu : Measurable u) :
    sobolevBregmanForm k p u =
      (ENNReal.ofReal p)⁻¹ *
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (bregmanPow p (u x) (u y)) * k x y :=
  sobolevBregmanForm_eq_bregmanPow_of_symm (IsHomogKernel.measurable (α := α) (k := k))
    (IsHomogKernel.symm (α := α) (k := k)) hp hu

/-- Restriction of `sobolevBregmanForm` to the positive quadrant kernel matches the half-line
Bregman double integral. -/
theorem sobolevBregmanForm_restrictPos_eq {α p : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    (hp : 1 ≤ p) {u : ℝ → ℝ} (hu : Measurable u) :
    sobolevBregmanForm (fun x y ↦ if 0 < x ∧ 0 < y then k x y else 0) p u =
      (ENNReal.ofReal p)⁻¹ *
        ∫⁻ x in Set.Ioi 0, ∫⁻ y in Set.Ioi 0,
          ENNReal.ofReal (bregmanPow p (u x) (u y)) * k x y := by
  have hk_pos : IsHomogKernel α (fun x y ↦ if 0 < x ∧ 0 < y then k x y else 0) :=
    isHomogKernel_restrictPos
  rw [@sobolevBregmanForm_eq_bregmanPow α p _ hk_pos hp u hu,
    ← lintegral_indicator measurableSet_Ioi
      (fun x ↦ ∫⁻ y in Set.Ioi 0, ENNReal.ofReal (bregmanPow p (u x) (u y)) * k x y)]
  congr 1; refine lintegral_congr fun x ↦ ?_
  by_cases hx : 0 < x
  · rw [Set.indicator_of_mem hx, ← lintegral_indicator measurableSet_Ioi]
    exact lintegral_congr fun y ↦ by by_cases hy : 0 < y <;> simp [hx, hy]
  · simp [hx]

/-- The space `C_c(D)` of continuous functions `u : ℝ → ℝ` with compact support whose topological
support `tsupport u` is contained in `D`. -/
def IsCompactlySupportedContinuousOn (D : Set ℝ) (u : ℝ → ℝ) : Prop :=
  Continuous u ∧ HasCompactSupport u ∧ tsupport u ⊆ D

/-- Equivalence characterizing `IsCompactlySupportedContinuousOn`. -/
theorem isCompactlySupportedContinuousOn_iff {D : Set ℝ} {u : ℝ → ℝ} :
    IsCompactlySupportedContinuousOn D u ↔
      Continuous u ∧ HasCompactSupport u ∧ tsupport u ⊆ D := Iff.rfl

namespace IsCompactlySupportedContinuousOn

/-- Continuity of `u ∈ C_c(D)`. -/
theorem continuous {D : Set ℝ} {u : ℝ → ℝ}
    (hu : IsCompactlySupportedContinuousOn D u) : Continuous u := hu.1

/-- Compactness of `tsupport u` for `u ∈ C_c(D)`. -/
theorem hasCompactSupport {D : Set ℝ} {u : ℝ → ℝ}
    (hu : IsCompactlySupportedContinuousOn D u) : HasCompactSupport u := hu.2.1

/-- Inclusion `tsupport u ⊆ D` for `u ∈ C_c(D)`. -/
theorem tsupport_subset {D : Set ℝ} {u : ℝ → ℝ}
    (hu : IsCompactlySupportedContinuousOn D u) : tsupport u ⊆ D := hu.2.2

/-- Borel measurability of `u ∈ C_c(D)`. -/
theorem measurable {D : Set ℝ} {u : ℝ → ℝ}
    (hu : IsCompactlySupportedContinuousOn D u) : Measurable u := hu.continuous.measurable

/-- Any `u ∈ C_c(D)` vanishes outside `D`. -/
theorem eq_zero_of_notMem {D : Set ℝ} {u : ℝ → ℝ} (hu : IsCompactlySupportedContinuousOn D u)
    {x : ℝ} (hx : x ∉ D) : u x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hu.tsupport_subset hmem)

/-- Domain monotonicity for `C_c(D)`. -/
theorem mono {D₁ D₂ : Set ℝ} (hD : D₁ ⊆ D₂) {u : ℝ → ℝ}
    (hu : IsCompactlySupportedContinuousOn D₁ u) : IsCompactlySupportedContinuousOn D₂ u :=
  ⟨hu.continuous, hu.hasCompactSupport, hu.tsupport_subset.trans hD⟩

/-- Precomposition with `|·|` maps `C_c(D)` into `C_c(abs ⁻¹' D)`. -/
theorem comp_abs_preimage {D : Set ℝ} {v : ℝ → ℝ} (hv : IsCompactlySupportedContinuousOn D v) :
    IsCompactlySupportedContinuousOn (abs ⁻¹' D) (fun x ↦ v |x|) := by
  refine ⟨hv.continuous.comp continuous_abs, ?_,
    (tsupport_comp_subset_preimage v continuous_abs).trans (Set.preimage_mono hv.tsupport_subset)⟩
  obtain ⟨R, hR⟩ := hv.hasCompactSupport.isBounded.subset_closedBall 0
  exact IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
    ((tsupport_comp_subset_preimage v continuous_abs).trans fun x hx ↦
      abs_le.mp (by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hR hx))

/-- Precomposition with `|·|` maps `C_c(0, ∞)` into `C_c(ℝ \ {0})`. -/
theorem comp_abs {v : ℝ → ℝ} (hv : IsCompactlySupportedContinuousOn (Set.Ioi 0) v) :
    IsCompactlySupportedContinuousOn ({0}ᶜ) (fun x ↦ v |x|) := by
  simpa [show abs ⁻¹' Set.Ioi (0 : ℝ) = ({0}ᶜ : Set ℝ) by ext x; simp] using hv.comp_abs_preimage

/-- Sum of two functions in `C_c(D)` lies in `C_c(D)`. -/
theorem add {D : Set ℝ} {u v : ℝ → ℝ} (hu : IsCompactlySupportedContinuousOn D u)
    (hv : IsCompactlySupportedContinuousOn D v) : IsCompactlySupportedContinuousOn D (u + v) :=
  ⟨hu.continuous.add hv.continuous, hu.hasCompactSupport.add hv.hasCompactSupport,
    (tsupport_add u v).trans (Set.union_subset hu.tsupport_subset hv.tsupport_subset)⟩

/-- Scalar multiple of a function in `C_c(D)` lies in `C_c(D)`. -/
theorem smul {D : Set ℝ} (c : ℝ) {u : ℝ → ℝ} (hu : IsCompactlySupportedContinuousOn D u) :
    IsCompactlySupportedContinuousOn D (c • u) :=
  ⟨hu.continuous.const_smul c, hu.hasCompactSupport.smul_left,
    (tsupport_smul_subset_right (fun _ ↦ c) u).trans hu.tsupport_subset⟩

/-- Scaling `x ↦ u (r * x)` for `0 < r` sends `C_c(D)` into `C_c((r * ·) ⁻¹' D)`. -/
theorem comp_mul {D : Set ℝ} {u : ℝ → ℝ} (hu : IsCompactlySupportedContinuousOn D u)
    {r : ℝ} (hr : 0 < r) :
    IsCompactlySupportedContinuousOn ((fun x ↦ r * x) ⁻¹' D) (fun x ↦ u (r * x)) := by
  let e : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ r hr.ne'
  refine ⟨hu.continuous.comp (continuous_const.mul continuous_id),
    by simpa [e, Function.comp_def] using hu.hasCompactSupport.comp_homeomorph e, ?_⟩
  rw [show tsupport (fun x ↦ u (r * x)) = e ⁻¹' tsupport u from tsupport_comp_eq_preimage u e]
  exact Set.preimage_mono hu.tsupport_subset

/-- Scaling `x ↦ u (r * x)` for `0 < r` preserves `C_c(0, ∞)`. -/
theorem comp_mul_Ioi {u : ℝ → ℝ} (hu : IsCompactlySupportedContinuousOn (Set.Ioi 0) u)
    {r : ℝ} (hr : 0 < r) : IsCompactlySupportedContinuousOn (Set.Ioi 0) (fun x ↦ u (r * x)) := by
  simpa [show (fun x ↦ r * x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi 0 by
    ext x; simp [mul_pos_iff_of_pos_left hr]] using hu.comp_mul hr

/-- Scaling `x ↦ u (r * x)` for `0 < r` preserves `C_c(ℝ \ {0})`. -/
theorem comp_mul_compl_zero {u : ℝ → ℝ} (hu : IsCompactlySupportedContinuousOn ({0}ᶜ) u)
    {r : ℝ} (hr : 0 < r) : IsCompactlySupportedContinuousOn ({0}ᶜ) (fun x ↦ u (r * x)) := by
  simpa [show (fun x ↦ r * x) ⁻¹' ({0}ᶜ : Set ℝ) = ({0}ᶜ : Set ℝ) by ext x; simp [hr.ne']]
    using hu.comp_mul hr

/-- Postcomposition with `signedPow · k` for `0 < k` preserves `C_c(D)`. -/
theorem comp_signedPow {D : Set ℝ} {u : ℝ → ℝ} (hu : IsCompactlySupportedContinuousOn D u)
    {k : ℝ} (hk : 0 < k) : IsCompactlySupportedContinuousOn D (fun x ↦ signedPow (u x) k) := by
  have hsupp : Function.support (fun x ↦ signedPow (u x) k) ⊆ Function.support u :=
    fun x hx hu0 ↦ hx (by simp [hu0])
  exact ⟨(continuous_signedPow hk).comp hu.continuous, hu.hasCompactSupport.mono hsupp,
    (closure_mono hsupp).trans hu.tsupport_subset⟩

/-- Multiplying `u ∈ C_c(D)` by a function `g` continuous on an open set `D` yields a function in
`C_c(D)`. -/
theorem continuousOn_mul {D : Set ℝ} (hD : IsOpen D) {g u : ℝ → ℝ} (hg : ContinuousOn g D)
    (hu : IsCompactlySupportedContinuousOn D u) :
    IsCompactlySupportedContinuousOn D (fun x ↦ g x * u x) := by
  have hcont : Continuous (fun x ↦ g x * u x) := continuous_of_tsupport fun x hx ↦
    (hg.continuousAt (hD.mem_nhds (hu.tsupport_subset (tsupport_mul_subset_right hx)))).mul
      hu.continuous.continuousAt
  exact ⟨hcont, hu.hasCompactSupport.mul_left, tsupport_mul_subset_right.trans hu.tsupport_subset⟩

/-- For `u ∈ C_c(D)`, `w` locally integrable on `D`, and `0 < p`, the weighted product
`x ↦ |u x| ^ p * w x` is integrable on `ℝ`. -/
theorem integrable_abs_rpow_mul {D : Set ℝ} {u w : ℝ → ℝ} {p : ℝ}
    (hu : IsCompactlySupportedContinuousOn D u)
    (hw : MeasureTheory.LocallyIntegrableOn w D MeasureTheory.volume) (hp : 0 < p) :
    MeasureTheory.Integrable (fun x ↦ |u x| ^ p * w x) MeasureTheory.volume := by
  have hwK := hw.integrableOn_compact_subset hu.tsupport_subset hu.hasCompactSupport
  have hmulK := hwK.continuousOn_mul
    ((Real.continuous_rpow_const hp.le).comp hu.continuous.abs).continuousOn hu.hasCompactSupport
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp hmulK
  intro x hx; simp only [Function.mem_support, ne_eq] at hx
  by_contra hnx; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnx, Real.zero_rpow hp.ne'])

end IsCompactlySupportedContinuousOn

/-- The reference weighted measure `|x|^{-\alpha}\,dx` on `ℝ`. -/
noncomputable def weightMeasure (α : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.withDensity (fun x ↦ ENNReal.ofReal (|x| ^ (-α)))

/-- Defining formula for `weightMeasure`. -/
theorem weightMeasure_def (α : ℝ) :
    weightMeasure α = MeasureTheory.volume.withDensity (fun x ↦ ENNReal.ofReal (|x| ^ (-α))) :=
  rfl

/-- Every `u ∈ C_c(ℝ \ {0})` belongs to `L^q(weightMeasure α)` for every `q : ℝ≥0∞`. -/
theorem memLp_weightMeasure_of_isCompactlySupportedContinuousOn {α : ℝ} (q : ℝ≥0∞)
    {u : ℝ → ℝ} (hu : IsCompactlySupportedContinuousOn ({0}ᶜ) u) :
    MeasureTheory.MemLp u q (weightMeasure α) := by
  let K : Set ℝ := tsupport u
  have hK_comp : IsCompact K := hu.hasCompactSupport
  have hK_meas : MeasurableSet K := (isClosed_tsupport u).measurableSet
  obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn fun x hx ↦
    ((Real.continuousAt_rpow_const _ _ (Or.inl (abs_ne_zero.mpr (hu.tsupport_subset hx)))).comp
      continuous_abs.continuousAt).continuousWithinAt
  have hK_fin : (weightMeasure α) K < ⊤ := by
    rw [weightMeasure_def, withDensity_apply _ hK_meas]
    calc ∫⁻ x in K, ENNReal.ofReal (|x| ^ (-α))
        ≤ ∫⁻ _ in K, ENNReal.ofReal C := setLIntegral_mono' hK_meas fun x hx ↦
          ENNReal.ofReal_le_ofReal
            ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC x hx))
      _ = ENNReal.ofReal C * MeasureTheory.volume K := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_comp.measure_lt_top
  obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn hu.continuous.continuousOn
  have : IsFiniteMeasure ((weightMeasure α).restrict K) := isFiniteMeasure_restrict.mpr hK_fin.ne
  rw [← Set.indicator_eq_self.mpr (subset_tsupport u),
    memLp_indicator_iff_restrict hK_meas.nullMeasurableSet]
  refine MeasureTheory.MemLp.of_bound hu.continuous.aestronglyMeasurable (max B 0)
    (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ K
  · exact (hB x hx).trans (le_max_left B 0)
  · simp [image_eq_zero_of_notMem_tsupport hx]

private lemma ae_eq_of_le_iff_not_exists_pos_measure_gt {P : (ℝ → ℝ) → Prop}
    (μ : MeasureTheory.Measure ℝ) {w : ℝ → ℝ} :
    (∀ w', P w' → (∀ᵐ x ∂μ, w x ≤ w' x) → ∀ᵐ x ∂μ, w' x = w x) ↔
      ¬ ∃ w' : ℝ → ℝ, P w' ∧ (∀ᵐ x ∂μ, w x ≤ w' x) ∧ 0 < μ {x | w x < w' x} := by
  refine ⟨fun h ⟨w', hw', hle, hpos⟩ ↦ hpos.ne' (le_antisymm
    ((measure_mono fun _ hx ↦ ne_of_gt hx).trans (ae_iff.mp (h w' hw' hle)).le) bot_le),
    fun h w' hw' hle ↦ ?_⟩
  have hzero : μ {x | w x < w' x} = 0 := by
    by_contra hnz; exact h ⟨w', hw', hle, pos_iff_ne_zero.mpr hnz⟩
  filter_upwards [hle, (by rw [ae_iff]; simpa using hzero : ∀ᵐ x ∂μ, ¬ (w x < w' x))] with
    x hx1 hx2
  exact le_antisymm (le_of_not_gt hx2) hx1

/-- Predicate asserting that a measurable weight `w : ℝ → ℝ`, locally integrable on `ℝ \ {0}`,
satisfies the `(k, p)`-Hardy inequality for every `u ∈ C_c(ℝ \ {0})`. -/
def IsHardyWeight (k : ℝ → ℝ → ℝ≥0∞) (p : ℝ) (w : ℝ → ℝ) : Prop :=
  Measurable w ∧ MeasureTheory.LocallyIntegrableOn w ({0}ᶜ) MeasureTheory.volume ∧
    ∀ u, IsCompactlySupportedContinuousOn ({0}ᶜ) u →
      ((∫ x, |u x| ^ p * w x : ℝ) : EReal) ≤ (sobolevBregmanForm k p u : EReal)

/-- Characterization of `IsHardyWeight`. -/
theorem isHardyWeight_iff {k : ℝ → ℝ → ℝ≥0∞} {p : ℝ} {w : ℝ → ℝ} :
    IsHardyWeight k p w ↔
      Measurable w ∧ MeasureTheory.LocallyIntegrableOn w ({0}ᶜ) MeasureTheory.volume ∧
        ∀ u, IsCompactlySupportedContinuousOn ({0}ᶜ) u →
          ((∫ x, |u x| ^ p * w x : ℝ) : EReal) ≤ (sobolevBregmanForm k p u : EReal) := Iff.rfl

/-- Predicate asserting that `w` is a critical `(k, p)`-Hardy weight: it is a `(k, p)`-Hardy
weight and cannot be increased a.e. on any set of positive Lebesgue measure. -/
def IsCriticalHardyWeight (k : ℝ → ℝ → ℝ≥0∞) (p : ℝ) (w : ℝ → ℝ) : Prop :=
  IsHardyWeight k p w ∧
    ∀ w', IsHardyWeight k p w' → (∀ᵐ x ∂MeasureTheory.volume, w x ≤ w' x) →
      ∀ᵐ x ∂MeasureTheory.volume, w' x = w x

/-- Characterization of `IsCriticalHardyWeight`. -/
theorem isCriticalHardyWeight_iff {k : ℝ → ℝ → ℝ≥0∞} {p : ℝ} {w : ℝ → ℝ} :
    IsCriticalHardyWeight k p w ↔
      IsHardyWeight k p w ∧
        ∀ w', IsHardyWeight k p w' → (∀ᵐ x ∂MeasureTheory.volume, w x ≤ w' x) →
          ∀ᵐ x ∂MeasureTheory.volume, w' x = w x := Iff.rfl

/-- Equivalent formulation of criticality: no `(k, p)`-Hardy weight `w' ≥ w` a.e. can strictly
exceed `w` on a set of positive Lebesgue measure. -/
theorem isCriticalHardyWeight_iff_not_exists_pos_measure_gt {k : ℝ → ℝ → ℝ≥0∞} {p : ℝ}
    {w : ℝ → ℝ} :
    IsCriticalHardyWeight k p w ↔
      IsHardyWeight k p w ∧
        ¬ ∃ w' : ℝ → ℝ, IsHardyWeight k p w' ∧ (∀ᵐ x ∂MeasureTheory.volume, w x ≤ w' x) ∧
          0 < MeasureTheory.volume {x | w x < w' x} :=
  and_congr_right fun _ ↦
    ae_eq_of_le_iff_not_exists_pos_measure_gt (P := IsHardyWeight k p) MeasureTheory.volume

/-- Predicate asserting that a measurable weight `w : ℝ → ℝ`, locally integrable on `(0, ∞)`,
satisfies the half-line `(k, p)`-Hardy inequality for every `u ∈ C_c(0, ∞)`. -/
def IsHardyWeightOnHalfLine (k : ℝ → ℝ → ℝ≥0∞) (p : ℝ) (w : ℝ → ℝ) : Prop :=
  Measurable w ∧ MeasureTheory.LocallyIntegrableOn w (Set.Ioi 0) MeasureTheory.volume ∧
    ∀ u, IsCompactlySupportedContinuousOn (Set.Ioi 0) u →
      ((∫ x in Set.Ioi 0, |u x| ^ p * w x : ℝ) : EReal) ≤
        (((ENNReal.ofReal p)⁻¹ *
          ∫⁻ x in Set.Ioi 0, ∫⁻ y in Set.Ioi 0,
            ENNReal.ofReal (bregmanPow p (u x) (u y)) * k x y : ℝ≥0∞) : EReal)

/-- Characterization of `IsHardyWeightOnHalfLine`. -/
theorem isHardyWeightOnHalfLine_iff {k : ℝ → ℝ → ℝ≥0∞} {p : ℝ} {w : ℝ → ℝ} :
    IsHardyWeightOnHalfLine k p w ↔
      Measurable w ∧ MeasureTheory.LocallyIntegrableOn w (Set.Ioi 0) MeasureTheory.volume ∧
        ∀ u, IsCompactlySupportedContinuousOn (Set.Ioi 0) u →
          ((∫ x in Set.Ioi 0, |u x| ^ p * w x : ℝ) : EReal) ≤
            (((ENNReal.ofReal p)⁻¹ *
              ∫⁻ x in Set.Ioi 0, ∫⁻ y in Set.Ioi 0,
                ENNReal.ofReal (bregmanPow p (u x) (u y)) * k x y : ℝ≥0∞) : EReal) := Iff.rfl

/-- Predicate asserting that `w` is a critical `(k, p)`-Hardy weight on `(0, ∞)`. -/
def IsCriticalHardyWeightOnHalfLine (k : ℝ → ℝ → ℝ≥0∞) (p : ℝ) (w : ℝ → ℝ) : Prop :=
  IsHardyWeightOnHalfLine k p w ∧
    ∀ w', IsHardyWeightOnHalfLine k p w' →
      (∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioi 0)), w x ≤ w' x) →
      ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioi 0)), w' x = w x

/-- Characterization of `IsCriticalHardyWeightOnHalfLine`. -/
theorem isCriticalHardyWeightOnHalfLine_iff {k : ℝ → ℝ → ℝ≥0∞} {p : ℝ} {w : ℝ → ℝ} :
    IsCriticalHardyWeightOnHalfLine k p w ↔
      IsHardyWeightOnHalfLine k p w ∧
        ∀ w', IsHardyWeightOnHalfLine k p w' →
          (∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioi 0)), w x ≤ w' x) →
          ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioi 0)), w' x = w x := Iff.rfl

/-- Equivalent formulation of criticality on `(0, ∞)`: no `(k, p)`-Hardy weight `w' ≥ w` a.e. on
`(0, ∞)` strictly exceeds `w` on a subset of `(0, ∞)` of positive Lebesgue measure. -/
theorem isCriticalHardyWeightOnHalfLine_iff_not_exists_pos_measure_gt
    {k : ℝ → ℝ → ℝ≥0∞} {p : ℝ} {w : ℝ → ℝ} :
    IsCriticalHardyWeightOnHalfLine k p w ↔
      IsHardyWeightOnHalfLine k p w ∧
        ¬ ∃ w' : ℝ → ℝ, IsHardyWeightOnHalfLine k p w' ∧
          (∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioi 0)), w x ≤ w' x) ∧
          0 < (MeasureTheory.volume.restrict (Set.Ioi 0)) {x | w x < w' x} :=
  and_congr_right fun _ ↦ ae_eq_of_le_iff_not_exists_pos_measure_gt
    (P := IsHardyWeightOnHalfLine k p) (MeasureTheory.volume.restrict (Set.Ioi 0))

/-- The base asymmetric power ground state `h_{\beta, s}(x) := |x|^\beta` on `(0, ∞)` and
`s |x|^\beta` on `(-∞, 0)`, vanishing at `0`. -/
noncomputable def groundStateBase (β s x : ℝ) : ℝ :=
  if 0 < x then x ^ β else if x < 0 then s * (-x) ^ β else 0

/-- Defining formula for `groundStateBase`. -/
theorem groundStateBase_def (β s x : ℝ) :
    groundStateBase β s x = if 0 < x then x ^ β else if x < 0 then s * (-x) ^ β else 0 := rfl

@[simp] theorem groundStateBase_zero (β s : ℝ) : groundStateBase β s 0 = 0 := by
  simp [groundStateBase_def]

@[simp] theorem groundStateBase_of_pos (β s : ℝ) {x : ℝ} (hx : 0 < x) :
    groundStateBase β s x = x ^ β := by simp [groundStateBase_def, hx]

@[simp] theorem groundStateBase_of_neg (β s : ℝ) {x : ℝ} (hx : x < 0) :
    groundStateBase β s x = s * (-x) ^ β := by simp [groundStateBase_def, hx, hx.not_gt]

/-- Symmetry of `groundStateBase` when `s = 1`. -/
theorem groundStateBase_one (β : ℝ) {x : ℝ} (hx : x ≠ 0) : groundStateBase β 1 x = |x| ^ β := by
  rcases hx.lt_or_gt with hx' | hx' <;> simp [*, abs_of_neg, abs_of_pos]

/-- Nonnegativity of `groundStateBase` for `0 ≤ s`. -/
theorem groundStateBase_nonneg (β : ℝ) {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    0 ≤ groundStateBase β s x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [hx, mul_nonneg hs (Real.rpow_nonneg (neg_pos.mpr hx).le β)]
  · simp
  · simp [hx, Real.rpow_nonneg hx.le β]

/-- Strict positivity of `groundStateBase β s x` on `{0}ᶜ` when `0 < s`. -/
theorem groundStateBase_pos_of_ne_zero (β : ℝ) {s x : ℝ} (hs : 0 < s) (hx : x ≠ 0) :
    0 < groundStateBase β s x := by
  rcases hx.lt_or_gt with hx' | hx'
  · rw [groundStateBase_of_neg β s hx']; exact mul_pos hs (Real.rpow_pos_of_pos (neg_pos.mpr hx') β)
  · rw [groundStateBase_of_pos β s hx']; exact Real.rpow_pos_of_pos hx' β

/-- Positive scaling law for `groundStateBase`. -/
theorem groundStateBase_mul_of_pos (β s : ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    groundStateBase β s (r * x) = r ^ β * groundStateBase β s x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [groundStateBase_of_neg β s (mul_neg_of_pos_of_neg hr hx), groundStateBase_of_neg β s hx,
      show -(r * x) = r * (-x) by ring, Real.mul_rpow hr.le (neg_pos.mpr hx).le]; ring
  · simp
  · rw [groundStateBase_of_pos β s (mul_pos hr hx), groundStateBase_of_pos β s hx,
      Real.mul_rpow hr.le hx.le]

/-- Measurability of `groundStateBase β s`. -/
@[fun_prop] theorem measurable_groundStateBase (β s : ℝ) : Measurable (groundStateBase β s) := by
  change Measurable (fun x : ℝ ↦ if 0 < x then x ^ β else if x < 0 then s * (-x) ^ β else 0)
  exact Measurable.ite measurableSet_Ioi (measurable_id.pow_const β)
    (Measurable.ite measurableSet_Iio (measurable_const.mul (measurable_id.neg.pow_const β))
      measurable_const)

/-- Continuity of `groundStateBase β s` on `ℝ \ {0}`. -/
theorem continuousOn_groundStateBase (β s : ℝ) : ContinuousOn (groundStateBase β s) ({0}ᶜ) := by
  intro x hx; rcases (show x ≠ 0 from hx).lt_or_gt with hx' | hx'
  · have hev : groundStateBase β s =ᶠ[𝓝 x] fun y ↦ s * (-y) ^ β :=
      (isOpen_Iio.eventually_mem hx').mono fun y hy ↦ groundStateBase_of_neg β s hy
    have hcont : ContinuousAt (fun y : ℝ ↦ s * (-y) ^ β) x := continuousAt_const.mul
      ((Real.continuousAt_rpow_const (-x) β
        (Or.inl (neg_pos.mpr hx').ne')).comp continuousAt_id.neg)
    exact (hcont.congr hev.symm).continuousWithinAt
  · have hev : groundStateBase β s =ᶠ[𝓝 x] fun y ↦ y ^ β :=
      (isOpen_Ioi.eventually_mem hx').mono fun y hy ↦ groundStateBase_of_pos β s hy
    exact ((Real.continuousAt_rpow_const x β (Or.inl hx'.ne')).congr hev.symm).continuousWithinAt

/-- The `L^p`-normalized ground state `h_{p, \beta, s} := h_{\beta/p, s^{1/p}}`. -/
noncomputable def groundState (p β s x : ℝ) : ℝ := groundStateBase (β / p) (s ^ (1 / p)) x

/-- Defining formula for `groundState`. -/
theorem groundState_def (p β s x : ℝ) :
    groundState p β s x = groundStateBase (β / p) (s ^ (1 / p)) x := rfl

@[simp] theorem groundState_zero (p β s : ℝ) : groundState p β s 0 = 0 := by simp [groundState_def]

@[simp] theorem groundState_of_pos (p β s : ℝ) {x : ℝ} (hx : 0 < x) :
    groundState p β s x = x ^ (β / p) := by simp [groundState_def, hx]

@[simp] theorem groundState_of_neg (p β s : ℝ) {x : ℝ} (hx : x < 0) :
    groundState p β s x = s ^ (1 / p) * (-x) ^ (β / p) := by simp [groundState_def, hx]

/-- Relation `h_{p, \beta, s}(x) = h_{\beta, s}(x)^{1/p}` for `0 < s` and `0 < p`. -/
theorem groundState_eq_rpow {p β s : ℝ} (hp : 0 < p) (hs : 0 < s) (x : ℝ) :
    groundState p β s x = (groundStateBase β s x) ^ (1 / p) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [groundState_of_neg p β s hx, groundStateBase_of_neg β s hx, Real.mul_rpow hs.le
      (Real.rpow_nonneg (neg_pos.mpr hx).le β), ← Real.rpow_mul (neg_pos.mpr hx).le, mul_one_div]
  · rw [groundState_zero, groundStateBase_zero, Real.zero_rpow (one_div_pos.mpr hp).ne']
  · rw [groundState_of_pos p β s hx, groundStateBase_of_pos β s hx, ← Real.rpow_mul hx.le,
      mul_one_div]

/-- Nonnegativity of `groundState` for `0 ≤ s`. -/
theorem groundState_nonneg (p β : ℝ) {s : ℝ} (hs : 0 ≤ s) (x : ℝ) : 0 ≤ groundState p β s x :=
  groundStateBase_nonneg (β / p) (Real.rpow_nonneg hs (1 / p)) x

/-- Strict positivity of `groundState p β s x` on `{0}ᶜ` when `0 < s`. -/
theorem groundState_pos_of_ne_zero (p β : ℝ) {s x : ℝ} (hs : 0 < s) (hx : x ≠ 0) :
    0 < groundState p β s x :=
  groundStateBase_pos_of_ne_zero (β / p) (Real.rpow_pos_of_pos hs (1 / p)) hx

/-- Conjugate-exponent power identity `h_{p, \beta, s}(x)^{p - 1} = h_{q, \beta, s}(x)`. -/
theorem groundState_rpow_sub_one {p q β s : ℝ} (hpq : p.HolderConjugate q) (hs : 0 < s) (x : ℝ) :
    (groundState p β s x) ^ (p - 1) = groundState q β s x := by
  have hpq_exp : (1 / p) * (p - 1) = 1 / q := by
    rw [one_div, one_div, ← hpq.one_sub_inv]; field_simp [hpq.ne_zero]
  have hbpq : (β / p) * (p - 1) = β / q := by
    rw [div_eq_mul_inv, mul_assoc, ← one_div, hpq_exp, mul_one_div]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp only [groundState_of_neg, hx]
    rw [Real.mul_rpow (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg (neg_pos.mpr hx).le _),
      ← Real.rpow_mul hs.le, ← Real.rpow_mul (neg_pos.mpr hx).le, hpq_exp, hbpq]
  · simp [Real.zero_rpow hpq.sub_one_ne_zero]
  · simp only [groundState_of_pos, hx]; rw [← Real.rpow_mul hx.le, hbpq]

/-- `p`-th power identity `h_{p, \beta, s}(x)^p = h_{\beta, s}(x)` for `p ≠ 0` and `0 < s`. -/
theorem groundState_rpow_self {p β s : ℝ} (hp : p ≠ 0) (hs : 0 < s) (x : ℝ) :
    (groundState p β s x) ^ p = groundStateBase β s x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp only [groundState_of_neg, groundStateBase_of_neg, hx]
    rw [Real.mul_rpow (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg (neg_pos.mpr hx).le _),
      ← Real.rpow_mul hs.le, ← Real.rpow_mul (neg_pos.mpr hx).le,
      one_div_mul_cancel hp, Real.rpow_one, div_mul_cancel₀ β hp]
  · simp [Real.zero_rpow hp]
  · simp only [groundState_of_pos, groundStateBase_of_pos, hx]
    rw [← Real.rpow_mul hx.le, div_mul_cancel₀ β hp]

/-- Measurability of `groundState p β s`. -/
@[fun_prop] theorem measurable_groundState (p β s : ℝ) : Measurable (groundState p β s) :=
  measurable_groundStateBase (β / p) (s ^ (1 / p))

/-- Continuity of `groundState p β s` on `ℝ \ {0}`. -/
theorem continuousOn_groundState (p β s : ℝ) : ContinuousOn (groundState p β s) ({0}ᶜ) :=
  continuousOn_groundStateBase (β / p) (s ^ (1 / p))

end Papers.arxiv_2608_24389
