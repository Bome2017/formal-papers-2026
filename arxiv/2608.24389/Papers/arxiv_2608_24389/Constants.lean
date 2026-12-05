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

public import Papers.arxiv_2608_24389.Preliminaries

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Hardy-Weight Constants and Kernel Approximation

Section 2 constant and Hardy-weight definitions (`\label{definition: gamma C}`,
`\label{definition: D}`, `\eqref{e.dV}`), cross-sign inversion identities (`\eqref{eq:k(-1,t)}`),
and Section 4.1 integrability, dominated convergence, and bounded-kernel approximation lemmas
for Bogdan–Dyda–Szczukiewicz (*Critical fractional Hardy inequalities*, `arXiv:2608.24389`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2608.24389»`:

- **Off-diagonal finiteness and `toReal` kernel laws**: `IsHomogKernel.ne_top_of_ne`,
  `IsHomogKernel.ofReal_toReal_of_ne`, `IsHomogKernel.toReal_le_bound_nu`,
  `IsHomogKernel.toReal_symm`, `IsHomogKernel.toReal_homog`, `IsHomogKernel.toReal_homog_one`,
  `IsHomogKernel.toReal_homog_neg_one`, `IsHomogKernel.toReal_ofReal_rpow_mul_inv`, and
  `IsHomogKernel.toReal_neg_one_eq_rpow_mul_inv`.
- **Constants and Hardy weights**: `gammaPlus`, `gammaMinus`, `constPlus`, `constMinus`,
  `coeffPlus`, `coeffMinus`, `hardyWeight`, and `critHardyWeight`, with definitional,
  conjugate-exponent, measurability, continuity, and local-integrability lemmas.
- **Symmetries, sign identity, and cross-sign inversion**: `sign_one_sub_rpow_mul`,
  `gammaPlus_symm`, `gammaMinus_symm`, `gammaPlus_zero_exp`, `gammaMinus_zero_exp`,
  `gammaPlus_nonneg_of_eq`, `gammaMinus_nonneg_of_eq`, `gammaMinus_eq_gammaPlus_reflect`,
  `constMinus_eq_constPlus_reflect`, `integral_Ioi_kernel_neg_one_eq`, and
  `integral_Ioi_rpow_mul_kernel_neg_one_eq`.
- **Integrability and finiteness (Lemma 4.1)**: `integrableOn_gammaPlus_integrand`,
  `integrableOn_gammaMinus_integrand`, `integrableOn_kernel_one_neg`,
  `integrableOn_kernel_neg_one`, `integrableOn_rpow_mul_kernel_one_neg`,
  `integrableOn_rpow_mul_kernel_neg_one`, and their `lintegral < ⊤` counterparts.
- **Convergence of constants (Corollary 4.2)**: `tendsto_constPlus_of_monotone`,
  `tendsto_constMinus_of_monotone`, `tendsto_coeffPlus_of_monotone`,
  `tendsto_coeffMinus_of_monotone`, and sequential `atTop` variants (`tendsto_constPlus_seq`,
  `tendsto_constMinus_seq`, `tendsto_coeffPlus_seq`, `tendsto_coeffMinus_seq`).
- **Approximation by `K_\alpha^0` kernels (Lemma 4.4)**: `approxRegion`, `approxKernel`,
  `isHomogKernel_approxKernel`, `isMuBoundedKernel_approxKernel`, `approxKernel_le`,
  `approxKernel_antitone`, `tendsto_approxKernel`, and `exists_approxKernel_monotone`.

## Source correspondence

- `cHi-3-arXiv.tex` (`arXiv:2608.24389`):
  - Section 2 (`\label{definition: gamma C}`, `\label{definition: D}`, `\eqref{e.dV}`,
    lines 380–425): `gammaPlus`, `gammaMinus`, `constPlus`, `constMinus`, `coeffPlus`,
    `coeffMinus`, `hardyWeight`, `critHardyWeight`.
  - Section 4.1 (sign remark, Lemma 4.1, Corollary `\label{collary: zbieznosc stalych}`,
    Lemma `\label{lemma: aproksymacja k}`, lines 767–826): `sign_one_sub_rpow_mul`,
    `integrableOn_*`, `tendsto_*`, `approxRegion`, `approxKernel`,
    `isMuBoundedKernel_approxKernel`, `exists_approxKernel_monotone`.
  - Section 4.3 (`\eqref{eq:k(-1,t)}`, lines 1272–1280): `integral_Ioi_kernel_neg_one_eq`,
    `integral_Ioi_rpow_mul_kernel_neg_one_eq`, `integral_Ioi_rpow_div_conj_kernel_neg_one_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2608_24389

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### Off-diagonal finiteness and `toReal` kernel laws -/

namespace IsHomogKernel

/-- Any homogeneous kernel `k ∈ K_\alpha` is finite off the diagonal. -/
theorem ne_top_of_ne {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] {x y : ℝ} (hxy : x ≠ y) :
    k x y ≠ ⊤ := by
  obtain ⟨c, _, hbd⟩ := IsHomogKernel.bound_nu (α := α) (k := k)
  refine ne_top_of_le_ne_top ?_ (hbd x y)
  rw [nuAlpha_of_ne α hxy]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- Off the diagonal, `ENNReal.ofReal (k x y).toReal = k x y`. -/
theorem ofReal_toReal_of_ne {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] {x y : ℝ}
    (hxy : x ≠ y) : ENNReal.ofReal (k x y).toReal = k x y :=
  ENNReal.ofReal_toReal (IsHomogKernel.ne_top_of_ne (α := α) (k := k) hxy)

/-- Real-valued domination `(k x y).toReal ≤ c * |x - y| ^ (-α - 1)` off the diagonal. -/
theorem toReal_le_bound_nu {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] :
    ∃ c : ℝ, 0 < c ∧ ∀ {x y : ℝ}, x ≠ y → (k x y).toReal ≤ c * |x - y| ^ (-α - 1) := by
  obtain ⟨c, hc, hbd⟩ := IsHomogKernel.bound_nu (α := α) (k := k)
  refine ⟨c, hc, fun {x y} hxy ↦ ?_⟩
  have h := hbd x y; rw [nuAlpha_of_ne α hxy] at h
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg (x - y)) _)] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h

/-- Symmetry of `(k x y).toReal`. -/
theorem toReal_symm {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] (x y : ℝ) :
    (k x y).toReal = (k y x).toReal := by rw [IsHomogKernel.symm (α := α) (k := k) x y]

/-- Positive homogeneity of `(k x y).toReal`. -/
theorem toReal_homog {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] {r : ℝ} (hr : 0 < r)
    (x y : ℝ) : (k (r * x) (r * y)).toReal = r ^ (-α - 1) * (k x y).toReal := by
  rw [IsHomogKernel.homog (α := α) (k := k) hr x y, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]

/-- Reduction of `(k x y).toReal` to `x ^ (-α - 1) * (k 1 (y / x)).toReal` for `0 < x`. -/
theorem toReal_homog_one {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] {x : ℝ} (hx : 0 < x)
    (y : ℝ) : (k x y).toReal = x ^ (-α - 1) * (k 1 (y / x)).toReal := by
  rw [IsHomogKernel.homog_one (α := α) (k := k) hx y, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hx.le _)]

/-- Reduction of `(k x y).toReal` to `(-x) ^ (-α - 1) * (k (-1) (y / (-x))).toReal` for `x < 0`. -/
theorem toReal_homog_neg_one {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] {x : ℝ} (hx : x < 0)
    (y : ℝ) : (k x y).toReal = (-x) ^ (-α - 1) * (k (-1) (y / (-x))).toReal := by
  rw [IsHomogKernel.homog_neg_one (α := α) (k := k) hx y, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (neg_pos.mpr hx).le _)]

/-- Real-valued inversion identity `(k 1 t).toReal = t ^ (-α - 1) * (k 1 t⁻¹).toReal` for
`0 < t`. -/
theorem toReal_ofReal_rpow_mul_inv {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] {t : ℝ}
    (ht : 0 < t) : (k 1 t).toReal = t ^ (-α - 1) * (k 1 t⁻¹).toReal := by
  rw [IsHomogKernel.ofReal_rpow_mul_inv (α := α) (k := k) ht, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _)]

/-- Real-valued cross-sign inversion identity
`(k (-1) t).toReal = t ^ (-α - 1) * (k 1 (-t⁻¹)).toReal` for `0 < t`. -/
theorem toReal_neg_one_eq_rpow_mul_inv {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] {t : ℝ}
    (ht : 0 < t) : (k (-1) t).toReal = t ^ (-α - 1) * (k 1 (-t⁻¹)).toReal := by
  rw [IsHomogKernel.neg_one_eq_ofReal_rpow_mul_inv (α := α) (k := k) ht, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _)]

end IsHomogKernel

/-! ### Constant and Hardy-weight definitions -/

/-- The positive-side integral constant
`γ_+(k, ρ) := ∫ t in Ioo 0 1, (1 - t ^ ρ) * (1 - t ^ (α - 1 - ρ)) * (k 1 t).toReal`. -/
noncomputable def gammaPlus (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (ρ : ℝ) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, (1 - t ^ ρ) * (1 - t ^ (α - 1 - ρ)) * (k 1 t).toReal

/-- Defining formula for `gammaPlus`. -/
theorem gammaPlus_def (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (ρ : ℝ) :
    gammaPlus α k ρ =
      ∫ t in Ioo (0 : ℝ) 1, (1 - t ^ ρ) * (1 - t ^ (α - 1 - ρ)) * (k 1 t).toReal := rfl

/-- The negative-side integral constant
`γ_-(k, ρ) := ∫ t in Ioo 0 1, (1 - t ^ ρ) * (1 - t ^ (α - 1 - ρ)) * (k (-1) (-t)).toReal`. -/
noncomputable def gammaMinus (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (ρ : ℝ) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1, (1 - t ^ ρ) * (1 - t ^ (α - 1 - ρ)) * (k (-1) (-t)).toReal

/-- Defining formula for `gammaMinus`. -/
theorem gammaMinus_def (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (ρ : ℝ) :
    gammaMinus α k ρ =
      ∫ t in Ioo (0 : ℝ) 1, (1 - t ^ ρ) * (1 - t ^ (α - 1 - ρ)) * (k (-1) (-t)).toReal := rfl

/-- The positive-side Hardy constant
`C_+(k, r, ρ) := γ_+(k, ρ) + ∫_0^∞ k(1, -t) dt - r * ∫_0^∞ t ^ ρ * k(1, -t) dt`. -/
noncomputable def constPlus (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (r ρ : ℝ) : ℝ :=
  gammaPlus α k ρ + (∫ t in Ioi (0 : ℝ), (k 1 (-t)).toReal) -
    r * ∫ t in Ioi (0 : ℝ), t ^ ρ * (k 1 (-t)).toReal

/-- Defining formula for `constPlus`. -/
theorem constPlus_def (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (r ρ : ℝ) :
    constPlus α k r ρ =
      gammaPlus α k ρ + (∫ t in Ioi (0 : ℝ), (k 1 (-t)).toReal) -
        r * ∫ t in Ioi (0 : ℝ), t ^ ρ * (k 1 (-t)).toReal := rfl

/-- The negative-side Hardy constant
`C_-(k, r, ρ) := γ_-(k, ρ) + ∫_0^∞ k(-1, t) dt - r⁻¹ * ∫_0^∞ t ^ ρ * k(-1, t) dt`. -/
noncomputable def constMinus (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (r ρ : ℝ) : ℝ :=
  gammaMinus α k ρ + (∫ t in Ioi (0 : ℝ), (k (-1) t).toReal) -
    r⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ ρ * (k (-1) t).toReal

/-- Defining formula for `constMinus`. -/
theorem constMinus_def (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (r ρ : ℝ) :
    constMinus α k r ρ =
      gammaMinus α k ρ + (∫ t in Ioi (0 : ℝ), (k (-1) t).toReal) -
        r⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ ρ * (k (-1) t).toReal := rfl

/-- The positive-side Hardy weight coefficient
`D_+(k, p, s, β) := p⁻¹ * C_+(k, s^(1/q), β/q) + q⁻¹ * C_+(k, s^(1/p), β/p)` with `q = p/(p-1)`.
-/
noncomputable def coeffPlus (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (p s β : ℝ) : ℝ :=
  let q := p / (p - 1)
  p⁻¹ * constPlus α k (s ^ (1 / q)) (β / q) + q⁻¹ * constPlus α k (s ^ (1 / p)) (β / p)

/-- Defining formula for `coeffPlus`. -/
theorem coeffPlus_def (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (p s β : ℝ) :
    coeffPlus α k p s β =
      p⁻¹ * constPlus α k (s ^ (1 / (p / (p - 1)))) (β / (p / (p - 1))) +
        (p / (p - 1))⁻¹ * constPlus α k (s ^ (1 / p)) (β / p) := rfl

/-- The negative-side Hardy weight coefficient
`D_-(k, p, s, β) := p⁻¹ * C_-(k, s^(1/q), β/q) + q⁻¹ * C_-(k, s^(1/p), β/p)` with `q = p/(p-1)`.
-/
noncomputable def coeffMinus (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (p s β : ℝ) : ℝ :=
  let q := p / (p - 1)
  p⁻¹ * constMinus α k (s ^ (1 / q)) (β / q) + q⁻¹ * constMinus α k (s ^ (1 / p)) (β / p)

/-- Defining formula for `coeffMinus`. -/
theorem coeffMinus_def (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (p s β : ℝ) :
    coeffMinus α k p s β =
      p⁻¹ * constMinus α k (s ^ (1 / (p / (p - 1)))) (β / (p / (p - 1))) +
        (p / (p - 1))⁻¹ * constMinus α k (s ^ (1 / p)) (β / p) := rfl

private lemma holderConjugate_div_sub_one {p q : ℝ} (hpq : p.HolderConjugate q) :
    p / (p - 1) = q := by
  have hinv := hpq.inv_add_inv_eq_one
  field_simp [hpq.ne_zero, hpq.symm.ne_zero, hpq.sub_one_ne_zero] at hinv ⊢; linarith

/-- Expression for `coeffPlus` in terms of an explicit conjugate exponent `q`. -/
theorem coeffPlus_eq {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} {p q : ℝ} (hpq : p.HolderConjugate q) (s β : ℝ) :
    coeffPlus α k p s β =
      p⁻¹ * constPlus α k (s ^ (1 / q)) (β / q) + q⁻¹ * constPlus α k (s ^ (1 / p)) (β / p) := by
  rw [coeffPlus_def, holderConjugate_div_sub_one hpq]

/-- Expression for `coeffMinus` in terms of an explicit conjugate exponent `q`. -/
theorem coeffMinus_eq {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} {p q : ℝ} (hpq : p.HolderConjugate q) (s β : ℝ) :
    coeffMinus α k p s β =
      p⁻¹ * constMinus α k (s ^ (1 / q)) (β / q) +
        q⁻¹ * constMinus α k (s ^ (1 / p)) (β / p) := by
  rw [coeffMinus_def, holderConjugate_div_sub_one hpq]

/-- The Hardy weight `w_{k, p, s, β}(x) := |x| ^ (-α) * D_±(k, p, s, β)` on `x ≷ 0`,
vanishing at `0`. -/
noncomputable def hardyWeight (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (p s β x : ℝ) : ℝ :=
  |x| ^ (-α) * (if 0 < x then coeffPlus α k p s β else if x < 0 then coeffMinus α k p s β else 0)

/-- Defining formula for `hardyWeight`. -/
theorem hardyWeight_def (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (p s β x : ℝ) :
    hardyWeight α k p s β x =
      |x| ^ (-α) *
        (if 0 < x then coeffPlus α k p s β else if x < 0 then coeffMinus α k p s β else 0) := rfl

@[simp] theorem hardyWeight_of_pos (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (p s β : ℝ) {x : ℝ} (hx : 0 < x) :
    hardyWeight α k p s β x = x ^ (-α) * coeffPlus α k p s β := by
  simp [hardyWeight_def, abs_of_pos hx, hx]

@[simp] theorem hardyWeight_of_neg (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (p s β : ℝ) {x : ℝ} (hx : x < 0) :
    hardyWeight α k p s β x = (-x) ^ (-α) * coeffMinus α k p s β := by
  simp [hardyWeight_def, abs_of_neg hx, hx, hx.not_gt]

@[simp] theorem hardyWeight_zero (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (p s β : ℝ) :
    hardyWeight α k p s β 0 = 0 := by simp [hardyWeight_def]

/-- The critical Hardy weight `w_{k, p, s, \alpha - 1}`. -/
noncomputable def critHardyWeight (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (p s x : ℝ) : ℝ :=
  hardyWeight α k p s (α - 1) x

/-- Defining formula for `critHardyWeight`. -/
theorem critHardyWeight_def (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (p s x : ℝ) :
    critHardyWeight α k p s x = hardyWeight α k p s (α - 1) x := rfl

@[simp] theorem critHardyWeight_of_pos (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (p s : ℝ) {x : ℝ} (hx : 0 < x) :
    critHardyWeight α k p s x = x ^ (-α) * coeffPlus α k p s (α - 1) := by
  simp [critHardyWeight_def, hx]

@[simp] theorem critHardyWeight_of_neg (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (p s : ℝ) {x : ℝ} (hx : x < 0) :
    critHardyWeight α k p s x = (-x) ^ (-α) * coeffMinus α k p s (α - 1) := by
  simp [critHardyWeight_def, hx]

@[simp] theorem critHardyWeight_zero (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (p s : ℝ) :
    critHardyWeight α k p s 0 = 0 := by simp [critHardyWeight_def]

/-- Borel measurability of `hardyWeight α k p s β`. -/
@[fun_prop] theorem measurable_hardyWeight (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (p s β : ℝ) :
    Measurable (hardyWeight α k p s β) := by
  unfold hardyWeight
  exact (continuous_abs.measurable.pow_const (-α)).mul
    (Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const))

/-- Borel measurability of `critHardyWeight α k p s`. -/
@[fun_prop] theorem measurable_critHardyWeight (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (p s : ℝ) :
    Measurable (critHardyWeight α k p s) := measurable_hardyWeight α k p s (α - 1)

/-- Continuity of `hardyWeight α k p s β` on `ℝ \ {0}`. -/
theorem continuousOn_hardyWeight (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (p s β : ℝ) :
    ContinuousOn (hardyWeight α k p s β) ({0}ᶜ) := by
  intro x hx; rcases (show x ≠ 0 from hx).lt_or_gt with hx' | hx'
  · have hev : hardyWeight α k p s β =ᶠ[𝓝 x] fun y ↦ (-y) ^ (-α) * coeffMinus α k p s β :=
      (isOpen_Iio.eventually_mem hx').mono fun y hy ↦ hardyWeight_of_neg α k p s β hy
    exact ((((Real.continuousAt_rpow_const (-x) (-α)
      (Or.inl (neg_pos.mpr hx').ne')).comp continuousAt_id.neg).mul
      continuousAt_const).congr hev.symm).continuousWithinAt
  · have hev : hardyWeight α k p s β =ᶠ[𝓝 x] fun y ↦ y ^ (-α) * coeffPlus α k p s β :=
      (isOpen_Ioi.eventually_mem hx').mono fun y hy ↦ hardyWeight_of_pos α k p s β hy
    exact (((Real.continuousAt_rpow_const x (-α) (Or.inl hx'.ne')).mul
      continuousAt_const).congr hev.symm).continuousWithinAt

/-- Continuity of `critHardyWeight α k p s` on `ℝ \ {0}`. -/
theorem continuousOn_critHardyWeight (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (p s : ℝ) :
    ContinuousOn (critHardyWeight α k p s) ({0}ᶜ) := continuousOn_hardyWeight α k p s (α - 1)

/-- Local integrability of `hardyWeight α k p s β` on `ℝ \ {0}`. -/
theorem locallyIntegrableOn_hardyWeight (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (p s β : ℝ) :
    LocallyIntegrableOn (hardyWeight α k p s β) ({0}ᶜ) volume :=
  (continuousOn_hardyWeight α k p s β).locallyIntegrableOn isOpen_compl_singleton.measurableSet

/-- Local integrability of `critHardyWeight α k p s` on `ℝ \ {0}`. -/
theorem locallyIntegrableOn_critHardyWeight (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (p s : ℝ) :
    LocallyIntegrableOn (critHardyWeight α k p s) ({0}ᶜ) volume :=
  locallyIntegrableOn_hardyWeight α k p s (α - 1)

/-! ### Symmetries, sign remark, and cross-sign inversion identities -/

private lemma real_sign_mul (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb <;>
    simp [*, Real.sign_of_neg, Real.sign_of_pos, mul_pos_of_neg_of_neg, mul_neg_of_neg_of_pos,
      mul_neg_of_pos_of_neg]

private lemma sign_one_sub_rpow {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (a : ℝ) :
    Real.sign (1 - t ^ a) = Real.sign a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [Real.sign_of_neg (sub_neg.mpr (Real.one_lt_rpow_of_pos_of_lt_one_of_neg ht0 ht1 ha)),
      Real.sign_of_neg ha]
  · simp
  · rw [Real.sign_of_pos (sub_pos.mpr (Real.rpow_lt_one ht0.le ht1 ha)), Real.sign_of_pos ha]

/-- Sign identity: for `t ∈ (0, 1)` and `α, ρ ∈ ℝ`,
`Real.sign ((1 - t ^ ρ) * (1 - t ^ (α - 1 - ρ))) = Real.sign (ρ * (α - 1 - ρ))`. -/
theorem sign_one_sub_rpow_mul {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (α ρ : ℝ) :
    Real.sign ((1 - t ^ ρ) * (1 - t ^ (α - 1 - ρ))) = Real.sign (ρ * (α - 1 - ρ)) := by
  rw [real_sign_mul, sign_one_sub_rpow ht0 ht1 ρ, sign_one_sub_rpow ht0 ht1 (α - 1 - ρ),
    ← real_sign_mul]

/-- Reflection symmetry `\gamma_+(k, \alpha - 1 - \rho) = \gamma_+(k, \rho)`. -/
theorem gammaPlus_symm (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (ρ : ℝ) :
    gammaPlus α k (α - 1 - ρ) = gammaPlus α k ρ := by
  simp only [gammaPlus_def, sub_sub_cancel]; congr 1; ext t; ring

/-- Reflection symmetry `\gamma_-(k, \alpha - 1 - \rho) = \gamma_-(k, \rho)`. -/
theorem gammaMinus_symm (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (ρ : ℝ) :
    gammaMinus α k (α - 1 - ρ) = gammaMinus α k ρ := by
  simp only [gammaMinus_def, sub_sub_cancel]; congr 1; ext t; ring

/-- At exponent `ρ = 0`, `\gamma_+(k, 0) = 0`. -/
theorem gammaPlus_zero_exp (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) : gammaPlus α k 0 = 0 := by
  simp [gammaPlus_def]

/-- At exponent `ρ = 0`, `\gamma_-(k, 0) = 0`. -/
theorem gammaMinus_zero_exp (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) : gammaMinus α k 0 = 0 := by
  simp [gammaMinus_def]

/-- At exponent `ρ = α - 1`, `\gamma_+(k, \alpha - 1) = 0`. -/
theorem gammaPlus_sub_one (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) : gammaPlus α k (α - 1) = 0 := by
  simpa using (gammaPlus_symm α k 0).trans (gammaPlus_zero_exp α k)

/-- At exponent `ρ = α - 1`, `\gamma_-(k, \alpha - 1) = 0`. -/
theorem gammaMinus_sub_one (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) : gammaMinus α k (α - 1) = 0 := by
  simpa using (gammaMinus_symm α k 0).trans (gammaMinus_zero_exp α k)

private lemma sub_div_holderConjugate {p q : ℝ} (hpq : p.HolderConjugate q) (c : ℝ) :
    c - c / p = c / q := by
  have h1 : 1 - p⁻¹ = q⁻¹ := by linarith [hpq.inv_add_inv_eq_one]
  rw [div_eq_mul_inv, div_eq_mul_inv, ← h1]; ring

/-- Conjugate-exponent symmetry `\gamma_+(k, (\alpha - 1) / q) = \gamma_+(k, (\alpha - 1) / p)`. -/
theorem gammaPlus_div_conj {p q : ℝ} (hpq : p.HolderConjugate q) (α : ℝ)
    (k : ℝ → ℝ → ℝ≥0∞) : gammaPlus α k ((α - 1) / q) = gammaPlus α k ((α - 1) / p) := by
  rw [← sub_div_holderConjugate hpq (α - 1), gammaPlus_symm]

/-- Conjugate-exponent symmetry `\gamma_-(k, (\alpha - 1) / q) = \gamma_-(k, (\alpha - 1) / p)`. -/
theorem gammaMinus_div_conj {p q : ℝ} (hpq : p.HolderConjugate q) (α : ℝ)
    (k : ℝ → ℝ → ℝ≥0∞) : gammaMinus α k ((α - 1) / q) = gammaMinus α k ((α - 1) / p) := by
  rw [← sub_div_holderConjugate hpq (α - 1), gammaMinus_symm]

private lemma one_sub_rpow_mul_nonneg {t α ρ : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hρ : 0 ≤ ρ * (α - 1 - ρ)) : 0 ≤ (1 - t ^ ρ) * (1 - t ^ (α - 1 - ρ)) := by
  by_contra hneg; push Not at hneg
  have hs := sign_one_sub_rpow_mul ht0 ht1 α ρ; rw [Real.sign_of_neg hneg] at hs
  rcases hρ.eq_or_lt with h0 | hpos
  · rw [← h0, Real.sign_zero] at hs; norm_num at hs
  · rw [Real.sign_of_pos hpos] at hs; norm_num at hs

private lemma one_sub_rpow_mul_nonpos {t α ρ : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hρ : ρ * (α - 1 - ρ) ≤ 0) : (1 - t ^ ρ) * (1 - t ^ (α - 1 - ρ)) ≤ 0 := by
  by_contra hpos; push Not at hpos
  have hs := sign_one_sub_rpow_mul ht0 ht1 α ρ; rw [Real.sign_of_pos hpos] at hs
  rcases hρ.eq_or_lt with h0 | hneg
  · rw [h0, Real.sign_zero] at hs; norm_num at hs
  · rw [Real.sign_of_neg hneg] at hs; norm_num at hs

private lemma div_mul_sub_div_nonneg {c p : ℝ} (hp : 1 ≤ p) : 0 ≤ c / p * (c - c / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hfac : c / p * (c - c / p) = c ^ 2 * (p - 1) / p ^ 2 := by field_simp [hp0.ne']
  rw [hfac]; exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hp)) (sq_nonneg _)

/-- Nonnegativity of `gammaPlus α k ρ` whenever `0 ≤ ρ * (α - 1 - ρ)`. -/
theorem gammaPlus_nonneg_of_mul_nonneg {α ρ : ℝ} (hρ : 0 ≤ ρ * (α - 1 - ρ))
    (k : ℝ → ℝ → ℝ≥0∞) : 0 ≤ gammaPlus α k ρ :=
  setIntegral_nonneg measurableSet_Ioo fun _ ht ↦
    mul_nonneg (one_sub_rpow_mul_nonneg ht.1 ht.2 hρ) ENNReal.toReal_nonneg

/-- Nonnegativity of `gammaMinus α k ρ` whenever `0 ≤ ρ * (α - 1 - ρ)`. -/
theorem gammaMinus_nonneg_of_mul_nonneg {α ρ : ℝ} (hρ : 0 ≤ ρ * (α - 1 - ρ))
    (k : ℝ → ℝ → ℝ≥0∞) : 0 ≤ gammaMinus α k ρ :=
  setIntegral_nonneg measurableSet_Ioo fun _ ht ↦
    mul_nonneg (one_sub_rpow_mul_nonneg ht.1 ht.2 hρ) ENNReal.toReal_nonneg

/-- Nonpositivity of `gammaPlus α k ρ` whenever `ρ * (α - 1 - ρ) ≤ 0`. -/
theorem gammaPlus_nonpos_of_mul_nonpos {α ρ : ℝ} (hρ : ρ * (α - 1 - ρ) ≤ 0)
    (k : ℝ → ℝ → ℝ≥0∞) : gammaPlus α k ρ ≤ 0 :=
  setIntegral_nonpos measurableSet_Ioo fun _ ht ↦
    mul_nonpos_of_nonpos_of_nonneg (one_sub_rpow_mul_nonpos ht.1 ht.2 hρ) ENNReal.toReal_nonneg

/-- Nonpositivity of `gammaMinus α k ρ` whenever `ρ * (α - 1 - ρ) ≤ 0`. -/
theorem gammaMinus_nonpos_of_mul_nonpos {α ρ : ℝ} (hρ : ρ * (α - 1 - ρ) ≤ 0)
    (k : ℝ → ℝ → ℝ≥0∞) : gammaMinus α k ρ ≤ 0 :=
  setIntegral_nonpos measurableSet_Ioo fun _ ht ↦
    mul_nonpos_of_nonpos_of_nonneg (one_sub_rpow_mul_nonpos ht.1 ht.2 hρ) ENNReal.toReal_nonneg

/-- For `1 ≤ p` and any `α : ℝ`, `\gamma_+(k, (\alpha - 1) / p) ≥ 0`. -/
theorem gammaPlus_nonneg_of_eq {α p : ℝ} (hp : 1 ≤ p) (k : ℝ → ℝ → ℝ≥0∞) :
    0 ≤ gammaPlus α k ((α - 1) / p) :=
  gammaPlus_nonneg_of_mul_nonneg (div_mul_sub_div_nonneg hp) k

/-- For `1 ≤ p` and any `α : ℝ`, `\gamma_-(k, (\alpha - 1) / p) ≥ 0`. -/
theorem gammaMinus_nonneg_of_eq {α p : ℝ} (hp : 1 ≤ p) (k : ℝ → ℝ → ℝ≥0∞) :
    0 ≤ gammaMinus α k ((α - 1) / p) :=
  gammaMinus_nonneg_of_mul_nonneg (div_mul_sub_div_nonneg hp) k

/-- Reflection relation `\gamma_-(k, \rho) = \gamma_+(\tilde k, \rho)` where
`\tilde k(x, y) = k(-x, -y)`. -/
theorem gammaMinus_eq_gammaPlus_reflect (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (ρ : ℝ) :
    gammaMinus α k ρ = gammaPlus α (fun x y ↦ k (-x) (-y)) ρ := rfl

/-- Reflection relation `C_-(k, r, \rho) = C_+(\tilde k, r^{-1}, \rho)` where
`\tilde k(x, y) = k(-x, -y)`. -/
theorem constMinus_eq_constPlus_reflect (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (r ρ : ℝ) :
    constMinus α k r ρ = constPlus α (fun x y ↦ k (-x) (-y)) r⁻¹ ρ := by
  simp [constMinus_def, constPlus_def, gammaMinus_eq_gammaPlus_reflect]

/-- Reflection relation `D_-(k, p, s, \beta) = D_+(\tilde k, p, s^{-1}, \beta)` for `0 ≤ s`. -/
theorem coeffMinus_eq_coeffPlus_reflect (α : ℝ) (k : ℝ → ℝ → ℝ≥0∞) (p : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (β : ℝ) : coeffMinus α k p s β = coeffPlus α (fun x y ↦ k (-x) (-y)) p s⁻¹ β := by
  simp only [coeffMinus_def, coeffPlus_def, constMinus_eq_constPlus_reflect, Real.inv_rpow hs]

/-- Cross-sign inversion identity for any `k ∈ K_\alpha` and `α, ρ : ℝ`:
`∫ t in Ioi 0, t ^ ρ * (k (-1) t).toReal = ∫ t in Ioi 0, t ^ (α - 1 - ρ) * (k 1 (-t)).toReal`. -/
theorem integral_Ioi_rpow_mul_kernel_neg_one_eq {α ρ : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] :
    ∫ t in Ioi (0 : ℝ), t ^ ρ * (k (-1) t).toReal =
      ∫ t in Ioi (0 : ℝ), t ^ (α - 1 - ρ) * (k 1 (-t)).toReal := by
  have himg : (fun u : ℝ ↦ u⁻¹) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t; exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ inv_pos.mpr hu, fun ht ↦ ⟨t⁻¹, inv_pos.mpr ht, inv_inv t⟩⟩
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x⁻¹) (-(u ^ 2)⁻¹) (Ioi 0) u :=
    fun u hu ↦ (hasDerivAt_inv hu.ne').hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ u⁻¹) (Ioi (0 : ℝ)) := fun _ _ _ _ h ↦ inv_injective h
  conv_lhs => rw [← himg]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  simp only [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu))]
  rw [IsHomogKernel.toReal_neg_one_eq_rpow_mul_inv (α := α) (k := k) (inv_pos.mpr hu), inv_inv,
    Real.inv_rpow hu.le, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le, ← Real.rpow_neg hu.le,
    show (u ^ 2)⁻¹ = u ^ (-2 : ℝ) by
      rw [Real.rpow_neg hu.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
    ← mul_assoc, ← mul_assoc, ← Real.rpow_add hu, ← Real.rpow_add hu]
  congr 2; ring

/-- Cross-sign inversion identity at `ρ = 0`:
`∫ t in (0, ∞), k(-1, t) = ∫ t in (0, ∞), t ^ (α - 1) * k(1, -t)`. -/
theorem integral_Ioi_kernel_neg_one_eq {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] :
    ∫ t in Ioi (0 : ℝ), (k (-1) t).toReal =
      ∫ t in Ioi (0 : ℝ), t ^ (α - 1) * (k 1 (-t)).toReal := by
  simpa using integral_Ioi_rpow_mul_kernel_neg_one_eq (α := α) (ρ := 0) (k := k)

/-- Conjugate-exponent cross-sign inversion identity for `k ∈ K_\alpha`, `α : ℝ`, and conjugate
exponents `p, q`:
`∫ t in Ioi 0, t ^ ((α - 1) / p) * (k (-1) t).toReal =`
`∫ t in Ioi 0, t ^ ((α - 1) / q) * (k 1 (-t)).toReal`. -/
theorem integral_Ioi_rpow_div_conj_kernel_neg_one_eq {α p q : ℝ} (hpq : p.HolderConjugate q)
    {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] :
    ∫ t in Ioi (0 : ℝ), t ^ ((α - 1) / p) * (k (-1) t).toReal =
      ∫ t in Ioi (0 : ℝ), t ^ ((α - 1) / q) * (k 1 (-t)).toReal := by
  rw [integral_Ioi_rpow_mul_kernel_neg_one_eq (α := α), sub_div_holderConjugate hpq (α - 1)]

/-! ### Lemma 4.1: integrability and finiteness of defining integrals -/

private lemma abs_one_sub_rpow_le_of_mem_Icc (a : ℝ) :
    ∃ C > 0, ∀ t ∈ Icc (1 / 2 : ℝ) 1, |1 - t ^ a| ≤ C * (1 - t) := by
  let M : ℝ := max (|a| * max ((1 / 2 : ℝ) ^ (a - 1)) 1) 1
  refine ⟨M, lt_of_lt_of_le one_pos (le_max_right _ _), fun t ht ↦ ?_⟩
  have hderiv : ∀ x ∈ Icc (1 / 2 : ℝ) 1,
      HasDerivWithinAt (fun y : ℝ ↦ y ^ a) (a * x ^ (a - 1)) (Icc (1 / 2) 1) x := fun x hx ↦
    (Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1] : x ≠ 0))).hasDerivWithinAt
  have hbound : ∀ x ∈ Icc (1 / 2 : ℝ) 1, ‖a * x ^ (a - 1)‖ ≤ M := fun x hx ↦ by
    have hx0 : 0 < x := by linarith [hx.1]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    have hrpow : x ^ (a - 1) ≤ max ((1 / 2 : ℝ) ^ (a - 1)) 1 := by
      rcases le_total 0 (a - 1) with ha | ha
      · exact (Real.rpow_le_one hx0.le hx.2 ha).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1 ha).trans (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_left hrpow (abs_nonneg a)).trans (le_max_left _ _)
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc _ _)
      ht ⟨by norm_num, le_rfl⟩

private lemma integrableOn_Ioo_rpow {b r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ r) (Ioo 0 b) volume :=
  (intervalIntegral.intervalIntegrable_rpow' hr).1.mono_set Ioo_subset_Ioc_self

/-- For `0 < α < 2`, `-1 < ρ < α`, and `k ∈ K_\alpha`, the defining integrand of
`gammaPlus α k ρ` is integrable on `(0, 1)`. -/
theorem integrableOn_gammaPlus_integrand {α ρ : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hρ₁ : -1 < ρ) (hρα : ρ < α) {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] :
    IntegrableOn (fun t ↦ (1 - t ^ ρ) * (1 - t ^ (α - 1 - ρ)) * (k 1 t).toReal)
      (Ioo (0 : ℝ) 1) volume := by
  let f : ℝ → ℝ := fun t ↦ (1 - t ^ ρ) * (1 - t ^ (α - 1 - ρ)) * (k 1 t).toReal
  have hf_meas : Measurable f :=
    ((measurable_const.sub (measurable_id.pow_const ρ)).mul
      (measurable_const.sub (measurable_id.pow_const (α - 1 - ρ)))).mul
      (ENNReal.measurable_toReal.comp (IsHomogKernel.measurable_right (α := α) (k := k) 1))
  obtain ⟨c, hc, hbd⟩ := IsHomogKernel.toReal_le_bound_nu (α := α) (k := k)
  rw [(Ioo_union_Ico_eq_Ioo (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).symm]
  refine IntegrableOn.union ?_ ?_
  · let g₁ : ℝ → ℝ := fun t ↦
      c * (1 / 2 : ℝ) ^ (-α - 1) * (1 + t ^ ρ + t ^ (α - 1 - ρ) + t ^ (α - 1))
    have hg₁ : IntegrableOn g₁ (Ioo (0 : ℝ) (1 / 2)) volume :=
      ((((integrableOn_const (hs := measure_Ioo_lt_top.ne)).add (integrableOn_Ioo_rpow hρ₁)).add
        (integrableOn_Ioo_rpow (by linarith))).add
        (integrableOn_Ioo_rpow (by linarith))).const_mul _
    refine hg₁.mono' hf_meas.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht ↦ ?_))
    have ht0 : 0 < t := ht.1; have ht1 : t < 1 := lt_trans ht.2 (by norm_num)
    have hk_le : (k 1 t).toReal ≤ c * (1 / 2 : ℝ) ^ (-α - 1) := by
      have hk1 := hbd (x := 1) (y := t) ht1.ne'; rw [abs_of_pos (sub_pos.mpr ht1)] at hk1
      exact hk1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [ht.2]) (by linarith)) hc.le)
    have h1 : |1 - t ^ ρ| ≤ 1 + t ^ ρ := by
      simpa [abs_of_nonneg (Real.rpow_nonneg ht0.le ρ)] using abs_sub (1 : ℝ) (t ^ ρ)
    have h2 : |1 - t ^ (α - 1 - ρ)| ≤ 1 + t ^ (α - 1 - ρ) := by
      simpa [abs_of_nonneg (Real.rpow_nonneg ht0.le (α - 1 - ρ))] using
        abs_sub (1 : ℝ) (t ^ (α - 1 - ρ))
    have habs : |(1 - t ^ ρ) * (1 - t ^ (α - 1 - ρ))| ≤
        1 + t ^ ρ + t ^ (α - 1 - ρ) + t ^ (α - 1) := by
      calc |(1 - t ^ ρ) * (1 - t ^ (α - 1 - ρ))| = |1 - t ^ ρ| * |1 - t ^ (α - 1 - ρ)| :=
            abs_mul _ _
        _ ≤ (1 + t ^ ρ) * (1 + t ^ (α - 1 - ρ)) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = 1 + t ^ ρ + t ^ (α - 1 - ρ) + t ^ ρ * t ^ (α - 1 - ρ) := by ring
        _ = 1 + t ^ ρ + t ^ (α - 1 - ρ) + t ^ (α - 1) := by
            rw [← Real.rpow_add ht0, show ρ + (α - 1 - ρ) = α - 1 by ring]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    calc |(1 - t ^ ρ) * (1 - t ^ (α - 1 - ρ))| * (k 1 t).toReal
        ≤ (1 + t ^ ρ + t ^ (α - 1 - ρ) + t ^ (α - 1)) * (c * (1 / 2 : ℝ) ^ (-α - 1)) :=
          mul_le_mul habs hk_le ENNReal.toReal_nonneg (by positivity)
      _ = g₁ t := by dsimp [g₁]; ring
  · obtain ⟨C₁, _, hbd₁⟩ := abs_one_sub_rpow_le_of_mem_Icc ρ
    obtain ⟨C₂, _, hbd₂⟩ := abs_one_sub_rpow_le_of_mem_Icc (α - 1 - ρ)
    let g₂ : ℝ → ℝ := fun t ↦ (C₁ * C₂ * c) * (1 - t) ^ (1 - α)
    have hg₂ : IntegrableOn g₂ (Ico (1 / 2 : ℝ) 1) volume := by
      have hint : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (1 - α)) volume (1 / 2) 1 := by
        simpa [sub_zero, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num] using
          ((intervalIntegral.intervalIntegrable_rpow' (r := 1 - α) (by linarith)
            (a := 0) (b := 1 / 2)).comp_sub_left 1).symm
      exact ((intervalIntegrable_iff_integrableOn_Ico_of_le (by norm_num)).mp hint).const_mul _
    refine hg₂.mono' hf_meas.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ico).mpr (ae_of_all _ fun t ht ↦ ?_))
    have hu : 0 < 1 - t := sub_pos.mpr ht.2
    have hk_le : (k 1 t).toReal ≤ c * (1 - t) ^ (-α - 1) := by
      have hk1 := hbd (x := 1) (y := t) ht.2.ne'; rwa [abs_of_pos hu] at hk1
    have hpow : (1 - t) * (1 - t) * (1 - t) ^ (-α - 1) = (1 - t) ^ (1 - α) := by
      have h1 : (1 - t) * (1 - t) = (1 - t) ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
      rw [h1, ← Real.rpow_add hu]; congr 1; ring
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    calc |1 - t ^ ρ| * |1 - t ^ (α - 1 - ρ)| * (k 1 t).toReal
        ≤ (C₁ * (1 - t)) * (C₂ * (1 - t)) * (c * (1 - t) ^ (-α - 1)) := by
          gcongr
          · exact hbd₁ t ⟨ht.1, ht.2.le⟩
          · exact hbd₂ t ⟨ht.1, ht.2.le⟩
      _ = (C₁ * C₂ * c) * ((1 - t) * (1 - t) * (1 - t) ^ (-α - 1)) := by ring
      _ = g₂ t := by dsimp [g₂]; rw [hpow]

/-- For `0 < α < 2`, `-1 < ρ < α`, and `k ∈ K_\alpha`, the defining integrand of
`gammaMinus α k ρ` is integrable on `(0, 1)`. -/
theorem integrableOn_gammaMinus_integrand {α ρ : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hρ₁ : -1 < ρ) (hρα : ρ < α) {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] :
    IntegrableOn (fun t ↦ (1 - t ^ ρ) * (1 - t ^ (α - 1 - ρ)) * (k (-1) (-t)).toReal)
      (Ioo (0 : ℝ) 1) volume := by
  have : IsHomogKernel α (fun x y ↦ k (-x) (-y)) := isHomogKernel_reflect
  exact integrableOn_gammaPlus_integrand hα₀ hα₂ hρ₁ hρα (k := fun x y ↦ k (-x) (-y))

/-- For `-1 < ρ < α` and `k ∈ K_\alpha`, `t ↦ t ^ ρ * (k 1 (-t)).toReal` is integrable on
`(0, ∞)`. -/
theorem integrableOn_rpow_mul_kernel_one_neg {α ρ : ℝ} (hρ₁ : -1 < ρ) (hρα : ρ < α)
    {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] :
    IntegrableOn (fun t ↦ t ^ ρ * (k 1 (-t)).toReal) (Ioi (0 : ℝ)) volume := by
  let f : ℝ → ℝ := fun t ↦ t ^ ρ * (k 1 (-t)).toReal
  have hf_meas : Measurable f :=
    (measurable_id.pow_const ρ).mul (ENNReal.measurable_toReal.comp
      ((IsHomogKernel.measurable_right (α := α) (k := k) 1).comp measurable_neg))
  obtain ⟨c, hc, hbd⟩ := IsHomogKernel.toReal_le_bound_nu (α := α) (k := k)
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  refine IntegrableOn.union ?_ ?_
  · have hg₁ : IntegrableOn (fun t : ℝ ↦ c * t ^ ρ) (Ioc (0 : ℝ) 1) volume :=
      (intervalIntegral.intervalIntegrable_rpow' hρ₁).1.const_mul c
    refine hg₁.mono' hf_meas.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht ↦ ?_))
    have hk_le : (k 1 (-t)).toReal ≤ c := by
      have hk1 := hbd (x := 1) (y := -t) (by linarith [ht.1])
      rw [sub_neg_eq_add, abs_of_pos (by linarith [ht.1] : (0 : ℝ) < 1 + t)] at hk1
      have hpow : (1 + t) ^ (-α - 1) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [ht.1] : (1 : ℝ) ≤ 1 + t)
          (by linarith : -α - 1 ≤ 0)
      exact hk1.trans (by simpa using mul_le_mul_of_nonneg_left hpow hc.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le ρ)
      ENNReal.toReal_nonneg), mul_comm c]
    exact mul_le_mul_of_nonneg_left hk_le (Real.rpow_nonneg ht.1.le ρ)
  · have hg₂ : IntegrableOn (fun t : ℝ ↦ c * t ^ (ρ - α - 1)) (Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : ρ - α - 1 < -1) zero_lt_one).const_mul c
    refine hg₂.mono' hf_meas.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht ↦ ?_))
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hk_le : (k 1 (-t)).toReal ≤ c * t ^ (-α - 1) := by
      have hk1 := hbd (x := 1) (y := -t) (by linarith)
      rw [sub_neg_eq_add, abs_of_pos (by linarith : (0 : ℝ) < 1 + t)] at hk1
      exact hk1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ht0 (by linarith : t ≤ 1 + t) (by linarith)) hc.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le ρ)
      ENNReal.toReal_nonneg)]
    calc t ^ ρ * (k 1 (-t)).toReal ≤ t ^ ρ * (c * t ^ (-α - 1)) :=
          mul_le_mul_of_nonneg_left hk_le (Real.rpow_nonneg ht0.le ρ)
      _ = c * (t ^ ρ * t ^ (-α - 1)) := by ring
      _ = c * t ^ (ρ - α - 1) := by rw [← Real.rpow_add ht0]; congr 2; ring

/-- For `-1 < ρ < α` and `k ∈ K_\alpha`, `t ↦ t ^ ρ * (k (-1) t).toReal` is integrable on
`(0, ∞)`. -/
theorem integrableOn_rpow_mul_kernel_neg_one {α ρ : ℝ} (hρ₁ : -1 < ρ) (hρα : ρ < α)
    {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] :
    IntegrableOn (fun t ↦ t ^ ρ * (k (-1) t).toReal) (Ioi (0 : ℝ)) volume := by
  have : IsHomogKernel α (fun x y ↦ k (-x) (-y)) := isHomogKernel_reflect
  simpa using integrableOn_rpow_mul_kernel_one_neg hρ₁ hρα (k := fun x y ↦ k (-x) (-y))

/-- For `0 < α` and `k ∈ K_\alpha`, `t ↦ (k 1 (-t)).toReal` is integrable on `(0, ∞)`. -/
theorem integrableOn_kernel_one_neg {α : ℝ} (hα₀ : 0 < α) {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] :
    IntegrableOn (fun t ↦ (k 1 (-t)).toReal) (Ioi (0 : ℝ)) volume := by
  simpa using integrableOn_rpow_mul_kernel_one_neg (α := α) (ρ := 0) (by norm_num) hα₀ (k := k)

/-- For `0 < α` and `k ∈ K_\alpha`, `t ↦ (k (-1) t).toReal` is integrable on `(0, ∞)`. -/
theorem integrableOn_kernel_neg_one {α : ℝ} (hα₀ : 0 < α) {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] :
    IntegrableOn (fun t ↦ (k (-1) t).toReal) (Ioi (0 : ℝ)) volume := by
  simpa using integrableOn_rpow_mul_kernel_neg_one (α := α) (ρ := 0) (by norm_num) hα₀ (k := k)

/-- `ℝ≥0∞` finiteness of the `gammaPlus` absolute integral for `0 < α < 2`, `-1 < ρ < α`. -/
theorem lintegral_gammaPlus_abs_lt_top {α ρ : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hρ₁ : -1 < ρ) (hρα : ρ < α) {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] :
    ∫⁻ t in Ioo (0 : ℝ) 1,
      ENNReal.ofReal |(1 - t ^ ρ) * (1 - t ^ (α - 1 - ρ))| * k 1 t < ⊤ := by
  refine lt_of_eq_of_lt ?_ (integrableOn_gammaPlus_integrand hα₀ hα₂ hρ₁ hρα (k := k)).2
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, abs_mul ((1 - t ^ ρ) * _), abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul (abs_nonneg _),
    IsHomogKernel.ofReal_toReal_of_ne (α := α) (k := k) ht.2.ne']

/-- `ℝ≥0∞` finiteness of the `gammaMinus` absolute integral for `0 < α < 2`, `-1 < ρ < α`. -/
theorem lintegral_gammaMinus_abs_lt_top {α ρ : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hρ₁ : -1 < ρ) (hρα : ρ < α) {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] :
    ∫⁻ t in Ioo (0 : ℝ) 1,
      ENNReal.ofReal |(1 - t ^ ρ) * (1 - t ^ (α - 1 - ρ))| * k (-1) (-t) < ⊤ := by
  have : IsHomogKernel α (fun x y ↦ k (-x) (-y)) := isHomogKernel_reflect
  exact lintegral_gammaPlus_abs_lt_top hα₀ hα₂ hρ₁ hρα (k := fun x y ↦ k (-x) (-y))

/-- `ℝ≥0∞` finiteness of `∫⁻ t in (0, ∞), ENNReal.ofReal (t ^ ρ) * k 1 (-t)` for `-1 < ρ < α`. -/
theorem lintegral_rpow_mul_kernel_one_neg_lt_top {α ρ : ℝ} (hρ₁ : -1 < ρ) (hρα : ρ < α)
    {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ ρ) * k 1 (-t) < ⊤ := by
  refine lt_of_eq_of_lt ?_ (integrableOn_rpow_mul_kernel_one_neg hρ₁ hρα (k := k)).2
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le ρ)
    ENNReal.toReal_nonneg), ENNReal.ofReal_mul (Real.rpow_nonneg ht.le ρ),
    IsHomogKernel.ofReal_toReal_of_ne (α := α) (k := k) (by linarith [mem_Ioi.mp ht])]

/-- `ℝ≥0∞` finiteness of `∫⁻ t in (0, ∞), ENNReal.ofReal (t ^ ρ) * k (-1) t` for `-1 < ρ < α`. -/
theorem lintegral_rpow_mul_kernel_neg_one_lt_top {α ρ : ℝ} (hρ₁ : -1 < ρ) (hρα : ρ < α)
    {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ ρ) * k (-1) t < ⊤ := by
  have : IsHomogKernel α (fun x y ↦ k (-x) (-y)) := isHomogKernel_reflect
  simpa using lintegral_rpow_mul_kernel_one_neg_lt_top hρ₁ hρα (k := fun x y ↦ k (-x) (-y))

/-- `ℝ≥0∞` finiteness of `∫⁻ t in (0, ∞), k 1 (-t)` for `0 < α`. -/
theorem lintegral_kernel_one_neg_lt_top {α : ℝ} (hα₀ : 0 < α) {k : ℝ → ℝ → ℝ≥0∞}
    [IsHomogKernel α k] : ∫⁻ t in Ioi (0 : ℝ), k 1 (-t) < ⊤ := by
  simpa using lintegral_rpow_mul_kernel_one_neg_lt_top (α := α) (ρ := 0) (by norm_num) hα₀ (k := k)

/-- `ℝ≥0∞` finiteness of `∫⁻ t in (0, ∞), k (-1) t` for `0 < α`. -/
theorem lintegral_kernel_neg_one_lt_top {α : ℝ} (hα₀ : 0 < α) {k : ℝ → ℝ → ℝ≥0∞}
    [IsHomogKernel α k] : ∫⁻ t in Ioi (0 : ℝ), k (-1) t < ⊤ := by
  simpa using lintegral_rpow_mul_kernel_neg_one_lt_top (α := α) (ρ := 0) (by norm_num) hα₀ (k := k)

/-! ### Corollary 4.2: convergence of constants under kernel approximation -/

private lemma tendsto_toReal_of_ne {ι : Type*} {l : Filter ι} {α : ℝ}
    {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] {kε : ι → ℝ → ℝ → ℝ≥0∞}
    (hlim : ∀ x y, x ≠ y → Tendsto (fun i ↦ kε i x y) l (𝓝 (k x y))) {x y : ℝ} (hxy : x ≠ y) :
    Tendsto (fun i ↦ (kε i x y).toReal) l (𝓝 (k x y).toReal) :=
  (ENNReal.continuousAt_toReal (IsHomogKernel.ne_top_of_ne (α := α) (k := k) hxy)).tendsto.comp
    (hlim x y hxy)

private lemma tendsto_gammaPlus_filter {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {α ρ : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hρ₁ : -1 < ρ) (hρα : ρ < α)
    {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] {kε : ι → ℝ → ℝ → ℝ≥0∞}
    (hkε : ∀ᶠ i in l, IsHomogKernel α (kε i)) (hle : ∀ᶠ i in l, ∀ x y, kε i x y ≤ k x y)
    (hlim : ∀ x y, x ≠ y → Tendsto (fun i ↦ kε i x y) l (𝓝 (k x y))) :
    Tendsto (fun i ↦ gammaPlus α (kε i) ρ) l (𝓝 (gammaPlus α k ρ)) := by
  simp only [gammaPlus_def]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ ‖(1 - t ^ ρ) * (1 - t ^ (α - 1 - ρ)) * (k 1 t).toReal‖)
    (hkε.mono fun i hi ↦ (((measurable_const.sub (measurable_id.pow_const ρ)).mul
      (measurable_const.sub (measurable_id.pow_const (α - 1 - ρ)))).mul
      (ENNReal.measurable_toReal.comp
        (@IsHomogKernel.measurable_right α (kε i) hi 1))).aestronglyMeasurable)
    (hle.mono fun i hi ↦ (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul ((1 - t ^ ρ) * _), abs_mul ((1 - t ^ ρ) * _),
        abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono (IsHomogKernel.ne_top_of_ne (α := α) (k := k) ht.2.ne') (hi 1 t))
        (abs_nonneg _)))
    (integrableOn_gammaPlus_integrand hα₀ hα₂ hρ₁ hρα (k := k)).norm
    ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun _ ht ↦
      (tendsto_toReal_of_ne (α := α) hlim ht.2.ne').const_mul _))

private lemma tendsto_rpow_mul_kernel_one_neg_filter {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {α ρ : ℝ} (hρ₁ : -1 < ρ) (hρα : ρ < α)
    {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] {kε : ι → ℝ → ℝ → ℝ≥0∞}
    (hkε : ∀ᶠ i in l, IsHomogKernel α (kε i)) (hle : ∀ᶠ i in l, ∀ x y, kε i x y ≤ k x y)
    (hlim : ∀ x y, x ≠ y → Tendsto (fun i ↦ kε i x y) l (𝓝 (k x y))) :
    Tendsto (fun i ↦ ∫ t in Ioi (0 : ℝ), t ^ ρ * (kε i 1 (-t)).toReal) l
      (𝓝 (∫ t in Ioi (0 : ℝ), t ^ ρ * (k 1 (-t)).toReal)) :=
  tendsto_integral_filter_of_dominated_convergence (fun t ↦ t ^ ρ * (k 1 (-t)).toReal)
    (hkε.mono fun i hi ↦ ((measurable_id.pow_const ρ).mul (ENNReal.measurable_toReal.comp
      ((@IsHomogKernel.measurable_right α (kε i) hi 1).comp measurable_neg))).aestronglyMeasurable)
    (hle.mono fun i hi ↦ (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le ρ)
        ENNReal.toReal_nonneg)]
      exact mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono (IsHomogKernel.ne_top_of_ne (α := α) (k := k)
          (by linarith [mem_Ioi.mp ht])) (hi 1 (-t))) (Real.rpow_nonneg ht.le ρ)))
    (integrableOn_rpow_mul_kernel_one_neg hρ₁ hρα (k := k))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun _ ht ↦
      (tendsto_toReal_of_ne (α := α) hlim (by linarith [mem_Ioi.mp ht])).const_mul _))

private lemma tendsto_constPlus_filter {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {α r ρ : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hρ₁ : -1 < ρ) (hρα : ρ < α)
    {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] {kε : ι → ℝ → ℝ → ℝ≥0∞}
    (hkε : ∀ᶠ i in l, IsHomogKernel α (kε i)) (hle : ∀ᶠ i in l, ∀ x y, kε i x y ≤ k x y)
    (hlim : ∀ x y, x ≠ y → Tendsto (fun i ↦ kε i x y) l (𝓝 (k x y))) :
    Tendsto (fun i ↦ constPlus α (kε i) r ρ) l (𝓝 (constPlus α k r ρ)) := by
  simp only [constPlus_def]
  have h2 : Tendsto (fun i ↦ ∫ t in Ioi (0 : ℝ), (kε i 1 (-t)).toReal) l
      (𝓝 (∫ t in Ioi (0 : ℝ), (k 1 (-t)).toReal)) := by
    simpa using tendsto_rpow_mul_kernel_one_neg_filter (α := α) (ρ := 0) (by norm_num) hα₀
      hkε hle hlim
  exact ((tendsto_gammaPlus_filter hα₀ hα₂ hρ₁ hρα hkε hle hlim).add h2).sub
    ((tendsto_rpow_mul_kernel_one_neg_filter hρ₁ hρα hkε hle hlim).const_mul r)

private lemma tendsto_constMinus_filter {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {α r ρ : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hρ₁ : -1 < ρ) (hρα : ρ < α)
    {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] {kε : ι → ℝ → ℝ → ℝ≥0∞}
    (hkε : ∀ᶠ i in l, IsHomogKernel α (kε i)) (hle : ∀ᶠ i in l, ∀ x y, kε i x y ≤ k x y)
    (hlim : ∀ x y, x ≠ y → Tendsto (fun i ↦ kε i x y) l (𝓝 (k x y))) :
    Tendsto (fun i ↦ constMinus α (kε i) r ρ) l (𝓝 (constMinus α k r ρ)) := by
  simp only [constMinus_eq_constPlus_reflect]
  have : IsHomogKernel α (fun x y ↦ k (-x) (-y)) := isHomogKernel_reflect
  exact tendsto_constPlus_filter (k := fun x y ↦ k (-x) (-y)) (kε := fun i x y ↦ kε i (-x) (-y))
    hα₀ hα₂ hρ₁ hρα (hkε.mono fun i hi ↦ @isHomogKernel_reflect α (kε i) hi)
    (hle.mono fun i hi x y ↦ hi (-x) (-y))
    (fun x y hxy ↦ hlim (-x) (-y) fun h ↦ hxy (neg_inj.mp h))

private lemma tendsto_coeffPlus_filter {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {α p q s β : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hpq : p.HolderConjugate q)
    (hβp₁ : -p < β) (hβpα : β < p * α) (hβq₁ : -q < β) (hβqα : β < q * α)
    {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] {kε : ι → ℝ → ℝ → ℝ≥0∞}
    (hkε : ∀ᶠ i in l, IsHomogKernel α (kε i)) (hle : ∀ᶠ i in l, ∀ x y, kε i x y ≤ k x y)
    (hlim : ∀ x y, x ≠ y → Tendsto (fun i ↦ kε i x y) l (𝓝 (k x y))) :
    Tendsto (fun i ↦ coeffPlus α (kε i) p s β) l (𝓝 (coeffPlus α k p s β)) := by
  simp only [coeffPlus_eq hpq]
  exact ((tendsto_constPlus_filter (r := s ^ (1 / q)) (ρ := β / q) hα₀ hα₂
    ((lt_div_iff₀ hpq.symm.pos).mpr (by linarith)) ((div_lt_iff₀ hpq.symm.pos).mpr (by linarith))
    hkε hle hlim).const_mul p⁻¹).add
    ((tendsto_constPlus_filter (r := s ^ (1 / p)) (ρ := β / p) hα₀ hα₂
      ((lt_div_iff₀ hpq.pos).mpr (by linarith)) ((div_lt_iff₀ hpq.pos).mpr (by linarith))
      hkε hle hlim).const_mul q⁻¹)

private lemma tendsto_coeffMinus_filter {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {α p q s β : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hpq : p.HolderConjugate q)
    (hβp₁ : -p < β) (hβpα : β < p * α) (hβq₁ : -q < β) (hβqα : β < q * α)
    {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] {kε : ι → ℝ → ℝ → ℝ≥0∞}
    (hkε : ∀ᶠ i in l, IsHomogKernel α (kε i)) (hle : ∀ᶠ i in l, ∀ x y, kε i x y ≤ k x y)
    (hlim : ∀ x y, x ≠ y → Tendsto (fun i ↦ kε i x y) l (𝓝 (k x y))) :
    Tendsto (fun i ↦ coeffMinus α (kε i) p s β) l (𝓝 (coeffMinus α k p s β)) := by
  simp only [coeffMinus_eq hpq]
  exact ((tendsto_constMinus_filter (r := s ^ (1 / q)) (ρ := β / q) hα₀ hα₂
    ((lt_div_iff₀ hpq.symm.pos).mpr (by linarith)) ((div_lt_iff₀ hpq.symm.pos).mpr (by linarith))
    hkε hle hlim).const_mul p⁻¹).add
    ((tendsto_constMinus_filter (r := s ^ (1 / p)) (ρ := β / p) hα₀ hα₂
      ((lt_div_iff₀ hpq.pos).mpr (by linarith)) ((div_lt_iff₀ hpq.pos).mpr (by linarith))
      hkε hle hlim).const_mul q⁻¹)

/-- The critical exponent `β = α - 1` lies in `(-p, p * α)` whenever `0 < α` and `1 < p`. -/
theorem critBeta_bounds {α p : ℝ} (hα₀ : 0 < α) (hp : 1 < p) :
    -p < α - 1 ∧ α - 1 < p * α := ⟨by linarith, by nlinarith⟩

/-- Dominated convergence for `constPlus` along `𝓝[>] 0`: if `0 < α < 2`, `-1 < ρ < α`, `r : ℝ`,
and kernels `kε ε ∈ K_\alpha` eventually satisfy `kε ε ≤ k` and converge pointwise to `k ∈ K_\alpha`
off the diagonal, then `constPlus α (kε ε) r ρ → constPlus α k r ρ`. -/
theorem tendsto_constPlus_of_monotone {α r ρ : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hρ₁ : -1 < ρ) (hρα : ρ < α) {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    {kε : ℝ → ℝ → ℝ → ℝ≥0∞} (hkε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsHomogKernel α (kε ε))
    (hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x y, kε ε x y ≤ k x y)
    (hlim : ∀ x y, x ≠ y → Tendsto (fun ε ↦ kε ε x y) (𝓝[>] (0 : ℝ)) (𝓝 (k x y))) :
    Tendsto (fun ε ↦ constPlus α (kε ε) r ρ) (𝓝[>] (0 : ℝ)) (𝓝 (constPlus α k r ρ)) :=
  tendsto_constPlus_filter hα₀ hα₂ hρ₁ hρα hkε hle hlim

/-- Dominated convergence for `constMinus` along `𝓝[>] 0`: if `0 < α < 2`, `-1 < ρ < α`, `r : ℝ`,
and kernels `kε ε ∈ K_\alpha` eventually satisfy `kε ε ≤ k` and converge pointwise to `k ∈ K_\alpha`
off the diagonal, then `constMinus α (kε ε) r ρ → constMinus α k r ρ`. -/
theorem tendsto_constMinus_of_monotone {α r ρ : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hρ₁ : -1 < ρ) (hρα : ρ < α) {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    {kε : ℝ → ℝ → ℝ → ℝ≥0∞} (hkε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsHomogKernel α (kε ε))
    (hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x y, kε ε x y ≤ k x y)
    (hlim : ∀ x y, x ≠ y → Tendsto (fun ε ↦ kε ε x y) (𝓝[>] (0 : ℝ)) (𝓝 (k x y))) :
    Tendsto (fun ε ↦ constMinus α (kε ε) r ρ) (𝓝[>] (0 : ℝ)) (𝓝 (constMinus α k r ρ)) :=
  tendsto_constMinus_filter hα₀ hα₂ hρ₁ hρα hkε hle hlim

/-- Dominated convergence for `coeffPlus` along `𝓝[>] 0`: for `0 < α < 2`, conjugate exponents
`p, q`, `β ∈ (-p, p * α) ∩ (-q, q * α)`, `s : ℝ`, and dominated kernels `kε ε ≤ k` in `K_\alpha`
converging pointwise to `k` off the diagonal, `coeffPlus α (kε ε) p s β → coeffPlus α k p s β`. -/
theorem tendsto_coeffPlus_of_monotone {α p q s β : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hpq : p.HolderConjugate q) (hβp₁ : -p < β) (hβpα : β < p * α)
    (hβq₁ : -q < β) (hβqα : β < q * α) {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    {kε : ℝ → ℝ → ℝ → ℝ≥0∞} (hkε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsHomogKernel α (kε ε))
    (hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x y, kε ε x y ≤ k x y)
    (hlim : ∀ x y, x ≠ y → Tendsto (fun ε ↦ kε ε x y) (𝓝[>] (0 : ℝ)) (𝓝 (k x y))) :
    Tendsto (fun ε ↦ coeffPlus α (kε ε) p s β) (𝓝[>] (0 : ℝ)) (𝓝 (coeffPlus α k p s β)) :=
  tendsto_coeffPlus_filter hα₀ hα₂ hpq hβp₁ hβpα hβq₁ hβqα hkε hle hlim

/-- Dominated convergence for `coeffMinus` along `𝓝[>] 0`: for `0 < α < 2`, conjugate exponents
`p, q`, `β ∈ (-p, p * α) ∩ (-q, q * α)`, `s : ℝ`, and dominated kernels `kε ε ≤ k` in `K_\alpha`
converging pointwise to `k` off the diagonal,
`coeffMinus α (kε ε) p s β → coeffMinus α k p s β`. -/
theorem tendsto_coeffMinus_of_monotone {α p q s β : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hpq : p.HolderConjugate q) (hβp₁ : -p < β) (hβpα : β < p * α)
    (hβq₁ : -q < β) (hβqα : β < q * α) {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    {kε : ℝ → ℝ → ℝ → ℝ≥0∞} (hkε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsHomogKernel α (kε ε))
    (hle : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x y, kε ε x y ≤ k x y)
    (hlim : ∀ x y, x ≠ y → Tendsto (fun ε ↦ kε ε x y) (𝓝[>] (0 : ℝ)) (𝓝 (k x y))) :
    Tendsto (fun ε ↦ coeffMinus α (kε ε) p s β) (𝓝[>] (0 : ℝ)) (𝓝 (coeffMinus α k p s β)) :=
  tendsto_coeffMinus_filter hα₀ hα₂ hpq hβp₁ hβpα hβq₁ hβqα hkε hle hlim

/-- Sequential dominated convergence for `constPlus` along `atTop`: for `0 < α < 2`,
`-1 < ρ < α`, `r : ℝ`, and kernels `kn n ∈ K_\alpha` satisfying `kn n ≤ k` and converging pointwise
to `k ∈ K_\alpha` off the diagonal, `constPlus α (kn n) r ρ → constPlus α k r ρ`. -/
theorem tendsto_constPlus_seq {α r ρ : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hρ₁ : -1 < ρ) (hρα : ρ < α) {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    {kn : ℕ → ℝ → ℝ → ℝ≥0∞} (hkn : ∀ n, IsHomogKernel α (kn n))
    (hle : ∀ n x y, kn n x y ≤ k x y)
    (hlim : ∀ x y, x ≠ y → Tendsto (fun n ↦ kn n x y) atTop (𝓝 (k x y))) :
    Tendsto (fun n ↦ constPlus α (kn n) r ρ) atTop (𝓝 (constPlus α k r ρ)) :=
  tendsto_constPlus_filter hα₀ hα₂ hρ₁ hρα (Eventually.of_forall hkn) (Eventually.of_forall hle)
    hlim

/-- Sequential dominated convergence for `constMinus` along `atTop`: for `0 < α < 2`,
`-1 < ρ < α`, `r : ℝ`, and kernels `kn n ∈ K_\alpha` satisfying `kn n ≤ k` and converging pointwise
to `k ∈ K_\alpha` off the diagonal, `constMinus α (kn n) r ρ → constMinus α k r ρ`. -/
theorem tendsto_constMinus_seq {α r ρ : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hρ₁ : -1 < ρ) (hρα : ρ < α) {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    {kn : ℕ → ℝ → ℝ → ℝ≥0∞} (hkn : ∀ n, IsHomogKernel α (kn n))
    (hle : ∀ n x y, kn n x y ≤ k x y)
    (hlim : ∀ x y, x ≠ y → Tendsto (fun n ↦ kn n x y) atTop (𝓝 (k x y))) :
    Tendsto (fun n ↦ constMinus α (kn n) r ρ) atTop (𝓝 (constMinus α k r ρ)) :=
  tendsto_constMinus_filter hα₀ hα₂ hρ₁ hρα (Eventually.of_forall hkn) (Eventually.of_forall hle)
    hlim

/-- Sequential dominated convergence for `coeffPlus` along `atTop`: for `0 < α < 2`, conjugate
exponents `p, q`, `β ∈ (-p, p * α) ∩ (-q, q * α)`, `s : ℝ`, and kernels `kn n ∈ K_\alpha` with
`kn n ≤ k` converging pointwise to `k` off the diagonal,
`coeffPlus α (kn n) p s β → coeffPlus α k p s β`. -/
theorem tendsto_coeffPlus_seq {α p q s β : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hpq : p.HolderConjugate q) (hβp₁ : -p < β) (hβpα : β < p * α)
    (hβq₁ : -q < β) (hβqα : β < q * α) {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    {kn : ℕ → ℝ → ℝ → ℝ≥0∞} (hkn : ∀ n, IsHomogKernel α (kn n))
    (hle : ∀ n x y, kn n x y ≤ k x y)
    (hlim : ∀ x y, x ≠ y → Tendsto (fun n ↦ kn n x y) atTop (𝓝 (k x y))) :
    Tendsto (fun n ↦ coeffPlus α (kn n) p s β) atTop (𝓝 (coeffPlus α k p s β)) :=
  tendsto_coeffPlus_filter hα₀ hα₂ hpq hβp₁ hβpα hβq₁ hβqα (Eventually.of_forall hkn)
    (Eventually.of_forall hle) hlim

/-- Sequential dominated convergence for `coeffMinus` along `atTop`: for `0 < α < 2`, conjugate
exponents `p, q`, `β ∈ (-p, p * α) ∩ (-q, q * α)`, `s : ℝ`, and kernels `kn n ∈ K_\alpha` with
`kn n ≤ k` converging pointwise to `k` off the diagonal,
`coeffMinus α (kn n) p s β → coeffMinus α k p s β`. -/
theorem tendsto_coeffMinus_seq {α p q s β : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hpq : p.HolderConjugate q) (hβp₁ : -p < β) (hβpα : β < p * α)
    (hβq₁ : -q < β) (hβqα : β < q * α) {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k]
    {kn : ℕ → ℝ → ℝ → ℝ≥0∞} (hkn : ∀ n, IsHomogKernel α (kn n))
    (hle : ∀ n x y, kn n x y ≤ k x y)
    (hlim : ∀ x y, x ≠ y → Tendsto (fun n ↦ kn n x y) atTop (𝓝 (k x y))) :
    Tendsto (fun n ↦ coeffMinus α (kn n) p s β) atTop (𝓝 (coeffMinus α k p s β)) :=
  tendsto_coeffMinus_filter hα₀ hα₂ hpq hβp₁ hβpα hβq₁ hβqα (Eventually.of_forall hkn)
    (Eventually.of_forall hle) hlim

/-! ### Lemma 4.4: monotone approximation by `K_\alpha^0` kernels -/

/-- The conical off-diagonal cutoff region
`U_ε := {(x, y) ∈ ℝ² | x * y ≠ 0 ∧ 1 - ε < x / y ∧ x / y < (1 - ε)⁻¹}ᶜ`. -/
def approxRegion (ε : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 * p.2 ≠ 0 ∧ 1 - ε < p.1 / p.2 ∧ p.1 / p.2 < (1 - ε)⁻¹}ᶜ

/-- Defining formula for `approxRegion`. -/
theorem approxRegion_def (ε : ℝ) :
    approxRegion ε =
      {p : ℝ × ℝ | p.1 * p.2 ≠ 0 ∧ 1 - ε < p.1 / p.2 ∧ p.1 / p.2 < (1 - ε)⁻¹}ᶜ := rfl

/-- Borel measurability of `approxRegion ε`. -/
theorem measurableSet_approxRegion (ε : ℝ) : MeasurableSet (approxRegion ε) := by
  rw [approxRegion_def]
  exact (((measurable_fst.mul measurable_snd) (measurableSet_singleton 0)).compl.inter
    ((measurableSet_lt measurable_const (measurable_fst.div measurable_snd)).inter
      (measurableSet_lt (measurable_fst.div measurable_snd) measurable_const))).compl

private lemma approxRegion_compl_symm {ε : ℝ} (hε₁ : ε < 1) {x y : ℝ}
    (h : x * y ≠ 0 ∧ 1 - ε < x / y ∧ x / y < (1 - ε)⁻¹) :
    y * x ≠ 0 ∧ 1 - ε < y / x ∧ y / x < (1 - ε)⁻¹ := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
  have hdiv : 0 < x / y := lt_trans h1ε h.2.1
  have hyx : y / x = (x / y)⁻¹ := (inv_div x y).symm
  refine ⟨by rw [mul_comm]; exact h.1, ?_, ?_⟩
  · rw [hyx, ← inv_inv (1 - ε)]; exact inv_strictAnti₀ hdiv h.2.2
  · rw [hyx]; exact inv_strictAnti₀ h1ε h.2.1

/-- Symmetry of `approxRegion ε` for `ε < 1`. -/
theorem approxRegion_symm {ε : ℝ} (hε₁ : ε < 1) (x y : ℝ) :
    (x, y) ∈ approxRegion ε ↔ (y, x) ∈ approxRegion ε := by
  simp only [approxRegion_def, mem_compl_iff, mem_ofPred_eq]
  exact not_congr ⟨approxRegion_compl_symm hε₁, approxRegion_compl_symm hε₁⟩

/-- Positive radial invariance of `approxRegion ε`. -/
theorem approxRegion_mul (ε : ℝ) {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    (r * x, r * y) ∈ approxRegion ε ↔ (x, y) ∈ approxRegion ε := by
  simp only [approxRegion_def, mem_compl_iff, mem_ofPred_eq, mul_div_mul_left x y hr.ne']
  have hmul : (r * x) * (r * y) ≠ 0 ↔ x * y ≠ 0 := by
    rw [show (r * x) * (r * y) = (r * r) * (x * y) by ring]
    exact mul_ne_zero_iff_left (mul_ne_zero hr.ne' hr.ne')
  rw [hmul]

/-- The truncated approximating kernel `k_\varepsilon := k \mathds{1}_{U_\varepsilon}`. -/
noncomputable def approxKernel (k : ℝ → ℝ → ℝ≥0∞) (ε x y : ℝ) : ℝ≥0∞ :=
  (approxRegion ε).indicator (Function.uncurry k) (x, y)

/-- Defining formula for `approxKernel`. -/
theorem approxKernel_def (k : ℝ → ℝ → ℝ≥0∞) (ε x y : ℝ) :
    approxKernel k ε x y = (approxRegion ε).indicator (Function.uncurry k) (x, y) := rfl

@[simp] theorem approxKernel_of_mem {k : ℝ → ℝ → ℝ≥0∞} {ε x y : ℝ}
    (h : (x, y) ∈ approxRegion ε) : approxKernel k ε x y = k x y :=
  Set.indicator_of_mem h _

@[simp] theorem approxKernel_of_notMem {k : ℝ → ℝ → ℝ≥0∞} {ε x y : ℝ}
    (h : (x, y) ∉ approxRegion ε) : approxKernel k ε x y = 0 :=
  Set.indicator_of_notMem h _

/-- Pointwise bound `approxKernel k ε x y ≤ k x y`. -/
theorem approxKernel_le (k : ℝ → ℝ → ℝ≥0∞) (ε x y : ℝ) : approxKernel k ε x y ≤ k x y := by
  by_cases h : (x, y) ∈ approxRegion ε <;> simp [h]

/-- Antitonicity of `approxKernel k ε x y` in `ε` on `(-∞, 1)`. -/
theorem approxKernel_antitone {ε₁ ε₂ : ℝ} (h₁₂ : ε₁ ≤ ε₂) (hε₂ : ε₂ < 1)
    (k : ℝ → ℝ → ℝ≥0∞) (x y : ℝ) : approxKernel k ε₂ x y ≤ approxKernel k ε₁ x y := by
  have hsub : approxRegion ε₂ ⊆ approxRegion ε₁ := fun p hp2 hp1 ↦ hp2
    ⟨hp1.1, by linarith [hp1.2.1],
      lt_of_lt_of_le hp1.2.2 (inv_anti₀ (sub_pos.mpr hε₂) (by linarith))⟩
  by_cases h2 : (x, y) ∈ approxRegion ε₂
  · simp [h2, hsub h2]
  · simp [h2]

/-- For `ε < 1`, `approxKernel k ε` remains in `K_\alpha`. -/
theorem isHomogKernel_approxKernel {α ε : ℝ} (hε₁ : ε < 1) {k : ℝ → ℝ → ℝ≥0∞}
    [IsHomogKernel α k] : IsHomogKernel α (approxKernel k ε) where
  measurable :=
    (IsHomogKernel.measurable (α := α) (k := k)).indicator (measurableSet_approxRegion ε)
  symm x y := by
    by_cases h : (x, y) ∈ approxRegion ε
    · rw [approxKernel_of_mem h, approxKernel_of_mem ((approxRegion_symm hε₁ x y).mp h),
        IsHomogKernel.symm (α := α) (k := k) x y]
    · rw [approxKernel_of_notMem h,
        approxKernel_of_notMem (mt (approxRegion_symm hε₁ x y).mpr h)]
  homog {r} hr x y := by
    by_cases h : (x, y) ∈ approxRegion ε
    · rw [approxKernel_of_mem ((approxRegion_mul ε hr x y).mpr h), approxKernel_of_mem h,
        IsHomogKernel.homog (α := α) (k := k) hr x y]
    · rw [approxKernel_of_notMem (mt (approxRegion_mul ε hr x y).mp h),
        approxKernel_of_notMem h, mul_zero]
  bound_nu := by
    obtain ⟨c, hc, hbd⟩ := IsHomogKernel.bound_nu (α := α) (k := k)
    exact ⟨c, hc, fun x y ↦ (approxKernel_le k ε x y).trans (hbd x y)⟩

/-- For any `α : ℝ`, `0 < ε < 1`, and `k ∈ K_\alpha`, the cutoff kernel `approxKernel k ε`
satisfies `IsMuBoundedKernel α (approxKernel k ε)`. -/
theorem isMuBoundedKernel_approxKernel {α ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] : IsMuBoundedKernel α (approxKernel k ε) := by
  have : IsHomogKernel α (approxKernel k ε) := isHomogKernel_approxKernel hε₁
  rw [isMuBoundedKernel_iff_bdd_unit]
  obtain ⟨c, hc, hbd⟩ := IsHomogKernel.bound_nu (α := α) (k := k)
  let M : ℝ := c * max (ε ^ (-α - 1)) 1
  refine ⟨M, mul_pos hc (lt_of_lt_of_le one_pos (le_max_right _ _)), fun t ht ↦ ?_⟩
  have hbound_of_mem : ∀ x y : ℝ, |x - y| = 1 - t → (1, t) ∈ approxRegion ε →
      k x y ≤ ENNReal.ofReal M := by
    intro x y habs hmem
    have ht_le : t ≤ 1 - ε := by
      by_contra hlt; push Not at hlt
      refine hmem ⟨by linarith [ht.1], by linarith [(one_le_div ht.1).mpr ht.2], ?_⟩
      rw [one_div, inv_lt_inv₀ ht.1 (sub_pos.mpr hε₁)]; exact hlt
    have hε_le : ε ≤ 1 - t := by linarith
    have h1t_pos : 0 < 1 - t := lt_of_lt_of_le hε₀ hε_le
    have hxy : x ≠ y := fun h ↦ by subst h; simp at habs; linarith
    have hpow : (1 - t) ^ (-α - 1) ≤ max (ε ^ (-α - 1)) 1 := by
      rcases le_total 0 (-α - 1) with hexp | hexp
      · exact (Real.rpow_le_one h1t_pos.le (by linarith [ht.1]) hexp).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hε₀ hε_le hexp).trans (le_max_left _ _)
    calc k x y ≤ ENNReal.ofReal c * nuAlpha α x y := hbd x y
      _ = ENNReal.ofReal c * ENNReal.ofReal ((1 - t) ^ (-α - 1)) := by
          rw [nuAlpha_of_ne α hxy, habs]
      _ = ENNReal.ofReal (c * (1 - t) ^ (-α - 1)) := (ENNReal.ofReal_mul hc.le).symm
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow hc.le)
  have hneg_mem : (-1, -t) ∈ approxRegion ε ↔ (1, t) ∈ approxRegion ε := by
    simp [approxRegion_def]
  constructor
  · by_cases hmem : (1, t) ∈ approxRegion ε
    · rw [approxKernel_of_mem hmem]
      exact hbound_of_mem 1 t (abs_of_nonneg (sub_nonneg.mpr ht.2)) hmem
    · simp [hmem]
  · by_cases hmem : (1, t) ∈ approxRegion ε
    · rw [approxKernel_of_mem (hneg_mem.mpr hmem)]
      refine hbound_of_mem (-1) (-t) ?_ hmem
      rw [show |-1 - -t| = |1 - t| by rw [← abs_neg]; congr 1; ring]
      exact abs_of_nonneg (sub_nonneg.mpr ht.2)
    · rw [approxKernel_of_notMem (mt hneg_mem.mp hmem)]; exact bot_le

/-- Every off-diagonal point `(x, y)` eventually lies in `approxRegion ε` as `ε → 0⁺`. -/
theorem eventually_mem_approxRegion {x y : ℝ} (hxy : x ≠ y) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (x, y) ∈ approxRegion ε := by
  by_cases hmul : x * y = 0
  · exact Eventually.of_forall fun ε h ↦ h.1 hmul
  · have hy0 : y ≠ 0 := right_ne_zero_of_mul hmul
    have hdiv_ne : x / y ≠ 1 := fun h ↦ hxy ((div_eq_one_iff_eq hy0).mp h)
    rcases hdiv_ne.lt_or_gt with hlt | hgt
    · exact Filter.mem_of_superset (Ioo_mem_nhdsGT (sub_pos.mpr hlt)) fun ε hε hmem ↦
        by linarith [hε.2, hmem.2.1]
    · have hyx_pos : 0 < y / x := by rw [← inv_div]; exact inv_pos.mpr (zero_lt_one.trans hgt)
      have hyx_lt : y / x < 1 := by rw [← inv_div]; exact inv_lt_one_of_one_lt₀ hgt
      refine Filter.mem_of_superset (Ioo_mem_nhdsGT (sub_pos.mpr hyx_lt)) fun ε hε hmem ↦ ?_
      have hinv : (1 - ε)⁻¹ < x / y := by
        rw [show x / y = (y / x)⁻¹ by rw [inv_div]]
        exact inv_strictAnti₀ hyx_pos (by linarith [hε.2])
      exact not_lt.mpr hinv.le hmem.2.2

/-- Pointwise convergence `approxKernel k ε x y → k x y` as `ε → 0⁺` for every `x ≠ y`. -/
theorem tendsto_approxKernel {k : ℝ → ℝ → ℝ≥0∞} {x y : ℝ} (hxy : x ≠ y) :
    Tendsto (fun ε ↦ approxKernel k ε x y) (𝓝[>] (0 : ℝ)) (𝓝 (k x y)) :=
  tendsto_const_nhds.congr' ((eventually_mem_approxRegion hxy).mono fun _ hε ↦
    (approxKernel_of_mem hε).symm)

/-- Every kernel `k ∈ K_\alpha` (for any `α : ℝ`) admits a family `kε ε` (`ε ∈ (0, 1)`) in
`K_\alpha^0` that is antitone in `ε`, bounded above by `k`, and converges pointwise to `k` off the
diagonal as `ε → 0⁺`. -/
theorem exists_approxKernel_monotone {α : ℝ} {k : ℝ → ℝ → ℝ≥0∞} [IsHomogKernel α k] :
    ∃ kε : ℝ → ℝ → ℝ → ℝ≥0∞,
      (∀ ε ∈ Ioo (0 : ℝ) 1, IsMuBoundedKernel α (kε ε)) ∧
      (∀ x y, AntitoneOn (fun ε ↦ kε ε x y) (Ioo (0 : ℝ) 1)) ∧
      (∀ ε ∈ Ioo (0 : ℝ) 1, ∀ x y, kε ε x y ≤ k x y) ∧
      (∀ x y, x ≠ y → Tendsto (fun ε ↦ kε ε x y) (𝓝[>] (0 : ℝ)) (𝓝 (k x y))) :=
  ⟨approxKernel k,
    fun _ hε ↦ isMuBoundedKernel_approxKernel hε.1 hε.2,
    fun x y _ _ _ hε₂ h₁₂ ↦ approxKernel_antitone h₁₂ hε₂.2 k x y,
    fun ε _ x y ↦ approxKernel_le k ε x y,
    fun _ _ hxy ↦ tendsto_approxKernel hxy⟩

end Papers.arxiv_2608_24389
