module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matia Bojović, Saverio Salzo, and
   Massimiliano Pontil, "AdaGrad does not adapt to Hölder-smoothness for composite objectives",
   arXiv:2606.29893 (v1), https://arxiv.org/abs/2606.29893. Original paper copyright (c) 2026
   Matia Bojović, Saverio Salzo, and Massimiliano Pontil, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.HolderSmoothness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Scalar Hölder Smoothness and the Pathological Composite Objective

Formalization of the scalar $C^{1,\nu}(\mathbb{R})$ smoothness class, the Huber-like radial
smooth core $g_{p,c}$, the composite objective $F_{p,c}(x) = f_{p,c}(x) + \varphi(x)$ with
$f_{p,c}(x) = g_{p,c}(x) - x$ and $\varphi(x) = x$, global Lipschitz and Hölder smoothness,
convexity, bounded gradient variation, and nonvanishing smooth derivative at the composite
minimizer $0$.

## Main declarations

- **Scalar $C^{1,\nu}(\mathbb{R})$ smoothness and bridge to `Optimization.HasHolderGradOn`**:
  `Papers.arxiv_2606_29893.IsHolderSmooth1D`, `Papers.arxiv_2606_29893.isHolderSmooth1D_def`,
  `Papers.arxiv_2606_29893.isHolderSmooth1D_iff`,
  `Papers.arxiv_2606_29893.IsHolderSmooth1D.differentiable`,
  `Papers.arxiv_2606_29893.IsHolderSmooth1D.exists_hasHolderGradOn_univ`,
  `Papers.arxiv_2606_29893.HasHolderGradOn.isHolderSmooth1D`,
  `Papers.arxiv_2606_29893.isHolderSmooth1D_iff_exists_hasHolderGradOn`.
- **Smooth core $g_{p,c}$, derivative $g'_{p,c}$, smooth part $f_{p,c}$, and composite objective**:
  `Papers.arxiv_2606_29893.huberPower`, `Papers.arxiv_2606_29893.huberPower_def`,
  `Papers.arxiv_2606_29893.huberPowerDeriv`, `Papers.arxiv_2606_29893.huberPowerDeriv_def`,
  `Papers.arxiv_2606_29893.compositeSmoothPart`,
  `Papers.arxiv_2606_29893.compositeSmoothPart_def`,
  `Papers.arxiv_2606_29893.compositeLinearReg`, `Papers.arxiv_2606_29893.compositeLinearReg_def`,
  `Papers.arxiv_2606_29893.compositePathologicalObj`,
  `Papers.arxiv_2606_29893.compositePathologicalObj_def`,
  `Papers.arxiv_2606_29893.compositePathologicalObj_eq_huberPower`,
  `Papers.arxiv_2606_29893.compositePathologicalObj_le_of_abs_le`,
  `Papers.arxiv_2606_29893.isProper_coe_compositeLinearReg`,
  `Papers.arxiv_2606_29893.lowerSemicontinuous_coe_compositeLinearReg`,
  `Papers.arxiv_2606_29893.convex_epigraph_coe_compositeLinearReg`.
- **Calculus, convexity, Lipschitz smoothness, and boundedness**:
  `Papers.arxiv_2606_29893.hasDerivAt_huberPower`, `Papers.arxiv_2606_29893.deriv_huberPower`,
  `Papers.arxiv_2606_29893.hasDerivAt_compositeSmoothPart`,
  `Papers.arxiv_2606_29893.deriv_compositeSmoothPart`,
  `Papers.arxiv_2606_29893.continuous_huberPowerDeriv`,
  `Papers.arxiv_2606_29893.contDiff_one_huberPower`,
  `Papers.arxiv_2606_29893.contDiff_one_compositeSmoothPart`,
  `Papers.arxiv_2606_29893.hasDerivAt_huberPowerDeriv_of_mem_Ioo`,
  `Papers.arxiv_2606_29893.hasDerivAt_huberPowerDeriv_of_notMem_Icc`,
  `Papers.arxiv_2606_29893.abs_huberPowerDeriv_sub_le`,
  `Papers.arxiv_2606_29893.abs_huberPowerDeriv_le_mul_abs`,
  `Papers.arxiv_2606_29893.hasLipschitzGrad_huberPower`,
  `Papers.arxiv_2606_29893.hasLipschitzGrad_compositeSmoothPart`,
  `Papers.arxiv_2606_29893.monotone_huberPowerDeriv`,
  `Papers.arxiv_2606_29893.convexOn_huberPower`,
  `Papers.arxiv_2606_29893.convexOn_compositeSmoothPart`,
  `Papers.arxiv_2606_29893.abs_huberPowerDeriv_le`,
  `Papers.arxiv_2606_29893.deriv_compositeSmoothPart_bounds`,
  `Papers.arxiv_2606_29893.abs_deriv_compositeSmoothPart_bounds`.
- **Hölder smoothness and minimality at `0`**:
  `Papers.arxiv_2606_29893.abs_deriv_compositeSmoothPart_sub_le_max`,
  `Papers.arxiv_2606_29893.hasHolderGradOn_compositeSmoothPart`,
  `Papers.arxiv_2606_29893.compositeSmoothPart_holder_smoothness`,
  `Papers.arxiv_2606_29893.deriv_compositeSmoothPart_zero_eq_neg_one`,
  `Papers.arxiv_2606_29893.deriv_compositeSmoothPart_zero_ne_zero`,
  `Papers.arxiv_2606_29893.neg_deriv_compositeSmoothPart_zero_mem_subdifferential`,
  `Papers.arxiv_2606_29893.isMinOn_erealCompositeObj_zero`.

## Source correspondence

Read against `adagrad_holder.tex` (`arXiv:2606.29893v1`):

- Notation (`lines 164–168`): `Papers.arxiv_2606_29893.IsHolderSmooth1D`,
  `Papers.arxiv_2606_29893.isHolderSmooth1D_iff_exists_hasHolderGradOn`.
- Section 2 (Eqs. (3)–(4)):
  `Papers.arxiv_2606_29893.huberPower`, `Papers.arxiv_2606_29893.huberPowerDeriv`,
  `Papers.arxiv_2606_29893.compositeSmoothPart`, `Papers.arxiv_2606_29893.compositeLinearReg`,
  `Papers.arxiv_2606_29893.compositePathologicalObj`,
  `Papers.arxiv_2606_29893.hasDerivAt_huberPower`, `Papers.arxiv_2606_29893.deriv_huberPower`.
- Proposition 1 (`lines 288–351`):
  `Papers.arxiv_2606_29893.hasDerivAt_huberPowerDeriv_of_mem_Ioo`,
  `Papers.arxiv_2606_29893.hasDerivAt_huberPowerDeriv_of_notMem_Icc`,
  `Papers.arxiv_2606_29893.abs_huberPowerDeriv_sub_le`,
  `Papers.arxiv_2606_29893.hasLipschitzGrad_compositeSmoothPart`,
  `Papers.arxiv_2606_29893.convexOn_compositeSmoothPart`,
  `Papers.arxiv_2606_29893.deriv_compositeSmoothPart_bounds`,
  `Papers.arxiv_2606_29893.abs_deriv_compositeSmoothPart_sub_le_max`,
  `Papers.arxiv_2606_29893.hasHolderGradOn_compositeSmoothPart`,
  `Papers.arxiv_2606_29893.compositeSmoothPart_holder_smoothness`.
- Remark 1 (`lines 353–359`): `Papers.arxiv_2606_29893.deriv_compositeSmoothPart_zero_eq_neg_one`,
  `Papers.arxiv_2606_29893.deriv_compositeSmoothPart_zero_ne_zero`,
  `Papers.arxiv_2606_29893.neg_deriv_compositeSmoothPart_zero_mem_subdifferential`,
  `Papers.arxiv_2606_29893.isMinOn_erealCompositeObj_zero`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Topology

namespace Papers.arxiv_2606_29893

/-! ### Scalar $C^{1,\nu}(\mathbb{R})$ smoothness -/

section HolderSmooth1D

/-- A function `h : ℝ → ℝ` belongs to the scalar Hölder-smooth class `C^{1,ν}(ℝ)` if it is
differentiable everywhere on `ℝ` and there exists `L > 0` such that
`|deriv h x - deriv h y| ≤ L * |x - y| ^ ν` for all `x, y : ℝ`. -/
def IsHolderSmooth1D (ν : ℝ) (h : ℝ → ℝ) : Prop :=
  Differentiable ℝ h ∧ ∃ L > 0, ∀ x y : ℝ, |deriv h x - deriv h y| ≤ L * |x - y| ^ ν

/-- Definitional unfolding of `Papers.arxiv_2606_29893.IsHolderSmooth1D`. -/
theorem isHolderSmooth1D_def (ν : ℝ) (h : ℝ → ℝ) :
    IsHolderSmooth1D ν h =
      (Differentiable ℝ h ∧ ∃ L > 0, ∀ x y : ℝ, |deriv h x - deriv h y| ≤ L * |x - y| ^ ν) :=
  rfl

/-- Characterization of `Papers.arxiv_2606_29893.IsHolderSmooth1D` as global differentiability
together with a positive `ν`-Hölder bound on `deriv h`. -/
@[simp, grind =]
theorem isHolderSmooth1D_iff {ν : ℝ} {h : ℝ → ℝ} :
    IsHolderSmooth1D ν h ↔
      Differentiable ℝ h ∧ ∃ L > 0, ∀ x y : ℝ, |deriv h x - deriv h y| ≤ L * |x - y| ^ ν :=
  Iff.rfl

/-- A function satisfying `IsHolderSmooth1D ν h` is differentiable everywhere on `ℝ`. -/
theorem IsHolderSmooth1D.differentiable {ν : ℝ} {h : ℝ → ℝ} (hh : IsHolderSmooth1D ν h) :
    Differentiable ℝ h :=
  hh.1

/-- Bridge from scalar `IsHolderSmooth1D ν h` (`0 ≤ ν ≤ 1`) to coordinate-free
`Optimization.HasHolderGradOn ν L h (deriv h) Set.univ` with a strictly positive constant `L`. -/
theorem IsHolderSmooth1D.exists_hasHolderGradOn_univ {ν : ℝ} {h : ℝ → ℝ} (hν₀ : 0 ≤ ν)
    (hν₁ : ν ≤ 1) (hh : IsHolderSmooth1D ν h) :
    ∃ L > 0, Optimization.HasHolderGradOn ν L h (deriv h) Set.univ := by
  obtain ⟨L, hLpos, hL⟩ := hh.2
  refine ⟨L, hLpos, hν₀, hν₁, hLpos.le, fun x _ ↦ ?_, fun x _ y _ ↦ ?_⟩
  · refine (hh.1 x).hasDerivAt.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [innerSL_apply_apply]
  · simpa only [Real.norm_eq_abs] using hL y x

/-- Bridge from coordinate-free `Optimization.HasHolderGradOn ν L h g Set.univ` to scalar
`IsHolderSmooth1D ν h`, replacing `L ≥ 0` by `max L 1 > 0`. -/
theorem HasHolderGradOn.isHolderSmooth1D {ν L : ℝ} {h g : ℝ → ℝ}
    (hh : Optimization.HasHolderGradOn ν L h g Set.univ) : IsHolderSmooth1D ν h := by
  have hd : ∀ x : ℝ, HasDerivAt h (g x) x := fun x ↦ by
    simpa [innerSL_apply_apply] using (hh.hasFDerivAt (mem_univ x)).hasDerivAt
  refine ⟨fun x ↦ (hd x).differentiableAt, max L 1,
    lt_of_lt_of_le zero_lt_one (le_max_right L 1), fun x y ↦ ?_⟩
  rw [(hd x).deriv, (hd y).deriv]
  have hle : ‖g x - g y‖ ≤ L * ‖x - y‖ ^ ν := hh.norm_sub_le (mem_univ y) (mem_univ x)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left L 1) (Real.rpow_nonneg (abs_nonneg _) _))

/-- For `ν ∈ Set.Icc 0 1`, scalar `IsHolderSmooth1D ν h` holds if and only if there exists `L > 0`
such that `Optimization.HasHolderGradOn ν L h (deriv h) Set.univ`. -/
theorem isHolderSmooth1D_iff_exists_hasHolderGradOn {ν : ℝ} {h : ℝ → ℝ} (hν : ν ∈ Icc 0 1) :
    IsHolderSmooth1D ν h ↔ ∃ L > 0, Optimization.HasHolderGradOn ν L h (deriv h) Set.univ :=
  ⟨fun hh ↦ hh.exists_hasHolderGradOn_univ hν.1 hν.2,
    fun ⟨_, _, hh⟩ ↦ HasHolderGradOn.isHolderSmooth1D hh⟩

end HolderSmooth1D

/-! ### Huber-like radial core, derivative, smooth part, and composite objective -/

section CoreDefs

/-- Huber-like radial power core `g_{p,c}(x)` equal to `(c / p) * |x| ^ p` on `|x| ≤ 1` and
`c * (|x| - 1 + 1 / p)` for `|x| > 1`. -/
def huberPower (p c x : ℝ) : ℝ :=
  if |x| ≤ 1 then (c / p) * |x| ^ p else c * (|x| - 1 + 1 / p)

/-- Definitional formula for `Papers.arxiv_2606_29893.huberPower`. -/
theorem huberPower_def (p c x : ℝ) :
    huberPower p c x = if |x| ≤ 1 then (c / p) * |x| ^ p else c * (|x| - 1 + 1 / p) :=
  rfl

/-- Explicit derivative formula `g'_{p,c}(x)` equal to `c * Real.sign x * |x| ^ (p - 1)` on
`|x| ≤ 1` and `c * Real.sign x` for `|x| > 1`. -/
def huberPowerDeriv (p c x : ℝ) : ℝ :=
  if |x| ≤ 1 then c * Real.sign x * |x| ^ (p - 1) else c * Real.sign x

/-- Definitional formula for `Papers.arxiv_2606_29893.huberPowerDeriv`. -/
theorem huberPowerDeriv_def (p c x : ℝ) :
    huberPowerDeriv p c x =
      if |x| ≤ 1 then c * Real.sign x * |x| ^ (p - 1) else c * Real.sign x :=
  rfl

/-- Smooth part `f_{p,c}(x) = g_{p,c}(x) - x` of the composite objective. -/
def compositeSmoothPart (p c x : ℝ) : ℝ :=
  huberPower p c x - x

/-- Definitional formula for `Papers.arxiv_2606_29893.compositeSmoothPart`. -/
theorem compositeSmoothPart_def (p c x : ℝ) :
    compositeSmoothPart p c x = huberPower p c x - x :=
  rfl

/-- Linear regularizer `φ(x) = x` on `ℝ`. -/
def compositeLinearReg (x : ℝ) : ℝ :=
  x

/-- Definitional formula for `Papers.arxiv_2606_29893.compositeLinearReg`. -/
theorem compositeLinearReg_def (x : ℝ) : compositeLinearReg x = x :=
  rfl

/-- Evaluation of `Papers.arxiv_2606_29893.compositeLinearReg`. -/
@[simp, grind =]
theorem compositeLinearReg_apply (x : ℝ) : compositeLinearReg x = x :=
  rfl

/-- The extended-real coercion of `compositeLinearReg` is proper on `ℝ`. -/
theorem isProper_coe_compositeLinearReg :
    TauCeti.IsProper (fun x : ℝ ↦ (compositeLinearReg x : EReal)) :=
  TauCeti.isProper_coe compositeLinearReg

/-- The extended-real coercion of `compositeLinearReg` is lower semicontinuous on `ℝ`. -/
theorem lowerSemicontinuous_coe_compositeLinearReg :
    LowerSemicontinuous (fun x : ℝ ↦ (compositeLinearReg x : EReal)) :=
  (continuous_coe_real_ereal.comp continuous_id).lowerSemicontinuous

/-- The extended-real coercion of `compositeLinearReg` has a convex real epigraph. -/
theorem convex_epigraph_coe_compositeLinearReg :
    Convex ℝ {q : ℝ × ℝ | (compositeLinearReg q.1 : EReal) ≤ q.2} := by
  have hconv : Convex ℝ {q : ℝ × ℝ | compositeLinearReg q.1 ≤ q.2} := by
    simpa only [compositeLinearReg_apply, mem_univ, true_and, id_eq] using
      (convexOn_id convex_univ).convex_epigraph
  simpa only [compositeLinearReg_apply, EReal.coe_le_coe_iff] using hconv

/-- Composite objective `F_{p,c}(x) = f_{p,c}(x) + φ(x)` modeled via `TauCeti.compositeObj`. -/
def compositePathologicalObj (p c x : ℝ) : ℝ :=
  TauCeti.compositeObj (compositeSmoothPart p c) (fun y ↦ (compositeLinearReg y : EReal)) x

/-- Definitional formula for `Papers.arxiv_2606_29893.compositePathologicalObj`. -/
theorem compositePathologicalObj_def (p c x : ℝ) :
    compositePathologicalObj p c x =
      TauCeti.compositeObj (compositeSmoothPart p c) (fun y ↦ (compositeLinearReg y : EReal)) x :=
  rfl

/-- Evaluation of `huberPower` inside `|x| ≤ 1`. -/
theorem huberPower_of_abs_le {p c x : ℝ} (hx : |x| ≤ 1) :
    huberPower p c x = (c / p) * |x| ^ p := by
  rw [huberPower_def, ite_eq_left_iff.2 fun h ↦ absurd hx h]

/-- Evaluation of `huberPower` for `1 < |x|`. -/
theorem huberPower_of_one_lt_abs {p c x : ℝ} (hx : 1 < |x|) :
    huberPower p c x = c * (|x| - 1 + 1 / p) := by
  rw [huberPower_def, ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hx)]

/-- Evaluation of `huberPowerDeriv` inside `|x| ≤ 1`. -/
theorem huberPowerDeriv_of_abs_le {p c x : ℝ} (hx : |x| ≤ 1) :
    huberPowerDeriv p c x = c * Real.sign x * |x| ^ (p - 1) := by
  rw [huberPowerDeriv_def, ite_eq_left_iff.2 fun h ↦ absurd hx h]

/-- Evaluation of `huberPowerDeriv` for `1 < |x|`. -/
theorem huberPowerDeriv_of_one_lt_abs {p c x : ℝ} (hx : 1 < |x|) :
    huberPowerDeriv p c x = c * Real.sign x := by
  rw [huberPowerDeriv_def, ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hx)]

/-- Value of `huberPower` at `0` for `0 < p`. -/
@[simp]
theorem huberPower_zero {p : ℝ} (hp : 0 < p) (c : ℝ) : huberPower p c 0 = 0 := by
  rw [huberPower_of_abs_le (by simp), abs_zero, Real.zero_rpow hp.ne', mul_zero]

/-- Value of `huberPowerDeriv` at `0` for `1 < p`. -/
@[simp]
theorem huberPowerDeriv_zero {p : ℝ} (hp : 1 < p) (c : ℝ) : huberPowerDeriv p c 0 = 0 := by
  rw [huberPowerDeriv_of_abs_le (by simp), abs_zero, Real.zero_rpow (by linarith), mul_zero]

/-- Value of `compositeSmoothPart` at `0` for `0 < p`. -/
@[simp]
theorem compositeSmoothPart_zero {p : ℝ} (hp : 0 < p) (c : ℝ) :
    compositeSmoothPart p c 0 = 0 := by
  rw [compositeSmoothPart_def, huberPower_zero hp c, sub_zero]

/-- `huberPower` is even: `huberPower p c (-x) = huberPower p c x`. -/
@[simp, grind =]
theorem huberPower_neg (p c x : ℝ) : huberPower p c (-x) = huberPower p c x := by
  simp only [huberPower_def, abs_neg]

/-- Radial invariance of `huberPower`: `huberPower p c |x| = huberPower p c x`. -/
theorem huberPower_abs (p c x : ℝ) : huberPower p c |x| = huberPower p c x := by
  simp only [huberPower_def, abs_abs]

/-- `huberPowerDeriv` is odd: `huberPowerDeriv p c (-x) = -huberPowerDeriv p c x`. -/
@[simp, grind =]
theorem huberPowerDeriv_neg (p c x : ℝ) :
    huberPowerDeriv p c (-x) = -huberPowerDeriv p c x := by
  simp only [huberPowerDeriv_def, abs_neg, Real.sign_neg]
  split_ifs <;> ring

/-- Nonnegativity of `huberPowerDeriv` on `[0, ∞)` when `0 ≤ c`. -/
theorem huberPowerDeriv_nonneg_of_nonneg {p c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    0 ≤ huberPowerDeriv p c x := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp [huberPowerDeriv_def]
  · rw [huberPowerDeriv_def]
    split_ifs
    · exact mul_nonneg (mul_nonneg hc (by rw [Real.sign_of_pos hxpos]; norm_num))
        (Real.rpow_nonneg (abs_nonneg x) _)
    · rw [Real.sign_of_pos hxpos, mul_one]; exact hc

/-- Nonpositivity of `huberPowerDeriv` on `(-∞, 0]` when `0 ≤ c`. -/
theorem huberPowerDeriv_nonpos_of_nonpos {p c x : ℝ} (hc : 0 ≤ c) (hx : x ≤ 0) :
    huberPowerDeriv p c x ≤ 0 := by
  rw [← neg_neg x, huberPowerDeriv_neg, neg_nonpos]
  exact huberPowerDeriv_nonneg_of_nonneg hc (neg_nonneg.2 hx)

/-- Magnitude symmetry of `huberPowerDeriv`: for `0 ≤ c` and `1 < p`,
`|huberPowerDeriv p c x| = huberPowerDeriv p c |x|`. -/
theorem abs_huberPowerDeriv {p c : ℝ} (hc : 0 ≤ c) (hp : 1 < p) (x : ℝ) :
    |huberPowerDeriv p c x| = huberPowerDeriv p c |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx, huberPowerDeriv_neg,
      abs_of_nonpos (huberPowerDeriv_nonpos_of_nonpos hc hx.le)]
  · rw [abs_zero, huberPowerDeriv_zero hp c, abs_zero]
  · rw [abs_of_pos hx, abs_of_nonneg (huberPowerDeriv_nonneg_of_nonneg hc hx.le)]

/-- Strict positivity of `huberPowerDeriv` on `(0, ∞)` when `0 < c`. -/
theorem huberPowerDeriv_pos_of_pos {p c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    0 < huberPowerDeriv p c x := by
  rw [huberPowerDeriv_def, Real.sign_of_pos hx, mul_one]
  split_ifs
  · exact mul_pos hc (Real.rpow_pos_of_pos (abs_pos.2 hx.ne') _)
  · exact hc

/-- Strict negativity of `huberPowerDeriv` on `(-∞, 0)` when `0 < c`. -/
theorem huberPowerDeriv_neg_of_neg {p c x : ℝ} (hc : 0 < c) (hx : x < 0) :
    huberPowerDeriv p c x < 0 := by
  rw [← neg_neg x, huberPowerDeriv_neg, neg_lt_zero]
  exact huberPowerDeriv_pos_of_pos hc (neg_pos.2 hx)

/-- Characterization of zeros of `huberPowerDeriv` for `0 < c`. -/
theorem huberPowerDeriv_eq_zero_iff {p c x : ℝ} (hc : 0 < c) :
    huberPowerDeriv p c x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [huberPowerDeriv_def]⟩
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact absurd h (huberPowerDeriv_neg_of_neg hc hx).ne
  · rfl
  · exact absurd h (huberPowerDeriv_pos_of_pos hc hx).ne'

/-- Exact cancellation of the linear part `-x` and `φ(x) = x`:
`compositePathologicalObj p c x = huberPower p c x`. -/
theorem compositePathologicalObj_eq_huberPower (p c x : ℝ) :
    compositePathologicalObj p c x = huberPower p c x := by
  rw [compositePathologicalObj_def, TauCeti.compositeObj_coe, compositeSmoothPart_def,
    compositeLinearReg_apply, sub_add_cancel]

/-- Value of `compositePathologicalObj` at `0` for `0 < p`. -/
@[simp]
theorem compositePathologicalObj_zero {p : ℝ} (hp : 0 < p) (c : ℝ) :
    compositePathologicalObj p c 0 = 0 := by
  rw [compositePathologicalObj_eq_huberPower, huberPower_zero hp c]

/-- `compositePathologicalObj` is even: `compositePathologicalObj p c (-x) =
compositePathologicalObj p c x`. -/
@[simp, grind =]
theorem compositePathologicalObj_neg (p c x : ℝ) :
    compositePathologicalObj p c (-x) = compositePathologicalObj p c x := by
  simp only [compositePathologicalObj_eq_huberPower, huberPower_neg]

/-- Radial invariance of `compositePathologicalObj`:
`compositePathologicalObj p c |x| = compositePathologicalObj p c x`. -/
theorem compositePathologicalObj_abs (p c x : ℝ) :
    compositePathologicalObj p c |x| = compositePathologicalObj p c x := by
  simp only [compositePathologicalObj_eq_huberPower, huberPower_abs]

/-- Nonnegativity of `huberPower` for `0 < p` and `0 ≤ c`. -/
theorem huberPower_nonneg {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (x : ℝ) :
    0 ≤ huberPower p c x := by
  rw [huberPower_def]
  split_ifs with hx
  · exact mul_nonneg (div_nonneg hc hp.le) (Real.rpow_nonneg (abs_nonneg x) _)
  · have h1 : 1 < |x| := not_le.1 hx
    have hinv : 0 < 1 / p := div_pos zero_lt_one hp
    exact mul_nonneg hc (by linarith)

/-- Nonnegativity of `compositePathologicalObj` for `0 < p` and `0 ≤ c`. -/
theorem compositePathologicalObj_nonneg {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (x : ℝ) :
    0 ≤ compositePathologicalObj p c x := by
  rw [compositePathologicalObj_eq_huberPower]
  exact huberPower_nonneg hp hc x

/-- `0` is a global minimizer of `compositePathologicalObj p c` on `ℝ` for `0 < p` and `0 ≤ c`. -/
theorem isMinOn_compositePathologicalObj_zero {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) :
    IsMinOn (compositePathologicalObj p c) univ 0 := fun x _ ↦ by
  rw [compositePathologicalObj_zero hp c]
  exact compositePathologicalObj_nonneg hp hc x

/-- The infimum of `Set.range (compositePathologicalObj p c)` is `0` for `0 < p` and `0 ≤ c`. -/
theorem sInf_range_compositePathologicalObj_eq_zero {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) :
    sInf (range (compositePathologicalObj p c)) = 0 := by
  refine le_antisymm ?_ (le_csInf (range_nonempty _) ?_)
  · exact csInf_le
      ⟨0, fun y hy ↦ by rcases hy with ⟨x, rfl⟩; exact compositePathologicalObj_nonneg hp hc x⟩
      ⟨0, compositePathologicalObj_zero hp c⟩
  · rintro _ ⟨x, rfl⟩
    exact compositePathologicalObj_nonneg hp hc x

/-- The unconditional infimum `⨅ x, compositePathologicalObj p c x` equals `0` for `0 < p` and
`0 ≤ c`. -/
theorem iInf_compositePathologicalObj_eq_zero {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) :
    ⨅ x, compositePathologicalObj p c x = 0 := by
  rw [iInf, sInf_range_compositePathologicalObj_eq_zero hp hc]

/-- For `0 < p` and `0 < c`, `compositePathologicalObj p c x > 0` if and only if `x ≠ 0`. -/
theorem compositePathologicalObj_pos_iff_ne_zero {p c x : ℝ} (hp : 0 < p) (hc : 0 < c) :
    0 < compositePathologicalObj p c x ↔ x ≠ 0 := by
  refine ⟨fun h hx ↦ by subst hx; rw [compositePathologicalObj_zero hp c] at h; exact lt_irrefl _ h,
    fun hx ↦ ?_⟩
  rw [compositePathologicalObj_eq_huberPower, huberPower_def]
  split_ifs with hle
  · exact mul_pos (div_pos hc hp) (Real.rpow_pos_of_pos (abs_pos.2 hx) _)
  · have h1 : 1 < |x| := not_le.1 hle
    have hinv : 0 < 1 / p := div_pos zero_lt_one hp
    exact mul_pos hc (by linarith)

/-- Radial monotonicity of `compositePathologicalObj`: for `0 < p` and `0 ≤ c`, `|x| ≤ |y|`
implies `compositePathologicalObj p c x ≤ compositePathologicalObj p c y`. -/
theorem compositePathologicalObj_le_of_abs_le {p c x y : ℝ} (hp : 0 < p) (hc : 0 ≤ c)
    (hxy : |x| ≤ |y|) : compositePathologicalObj p c x ≤ compositePathologicalObj p c y := by
  rw [compositePathologicalObj_eq_huberPower, compositePathologicalObj_eq_huberPower]
  by_cases hy : |y| ≤ 1
  · have hx : |x| ≤ 1 := hxy.trans hy
    rw [huberPower_of_abs_le hx, huberPower_of_abs_le hy]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg x) hxy hp.le)
      (div_nonneg hc hp.le)
  · have hy1 : 1 < |y| := not_le.1 hy
    rw [huberPower_of_one_lt_abs hy1]
    by_cases hx : |x| ≤ 1
    · rw [huberPower_of_abs_le hx]
      have hpow : |x| ^ p ≤ 1 := by
        simpa using Real.rpow_le_rpow (abs_nonneg x) hx hp.le
      have h1 : (c / p) * |x| ^ p ≤ c / p := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (div_nonneg hc hp.le)
      have h2 : c / p ≤ c * (|y| - 1 + 1 / p) := by
        rw [show c / p = c * (0 + 1 / p) by ring]
        exact mul_le_mul_of_nonneg_left (by linarith) hc
      exact h1.trans h2
    · rw [huberPower_of_one_lt_abs (not_le.1 hx)]
      exact mul_le_mul_of_nonneg_left (by linarith) hc

end CoreDefs

/-! ### Derivatives, convexity, global Lipschitz smoothness, and Proposition 1 -/

section SmoothnessAndConvexity

private lemma hasDerivAt_abs_rpow {p c : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (c / p) * |y| ^ p) (c * Real.sign x * |x| ^ (p - 1)) x := by
  have hp_ne : p ≠ 0 := by linarith
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun y : ℝ ↦ (c / p) * |y| ^ p) =ᶠ[𝓝 x] fun y ↦ (c / p) * (-y) ^ p := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [abs_of_neg hy]
    have hd_neg : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id x).neg
    have hd_pow : HasDerivAt (fun y : ℝ ↦ (-y) ^ p) ((-1) * p * (-x) ^ (p - 1)) x :=
      hd_neg.rpow_const (Or.inl (neg_ne_zero.2 hx.ne))
    have hd_mul : HasDerivAt (fun y : ℝ ↦ (c / p) * (-y) ^ p)
        ((c / p) * ((-1) * p * (-x) ^ (p - 1))) x := hd_pow.const_mul (c / p)
    have hval : (c / p) * ((-1) * p * (-x) ^ (p - 1)) = c * Real.sign x * |x| ^ (p - 1) := by
      rw [Real.sign_of_neg hx, abs_of_neg hx]
      field_simp
    rw [hval] at hd_mul
    exact hd_mul.congr_of_eventuallyEq hev
  · have hval : c * Real.sign 0 * |(0 : ℝ)| ^ (p - 1) = 0 := by simp
    rw [hval, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    have hleft : HasDerivWithinAt (fun y : ℝ ↦ (c / p) * |y| ^ p) 0 (Iic 0) 0 := by
      have hd_neg : HasDerivAt (fun y : ℝ ↦ -y) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
      have hd_pow : HasDerivAt (fun y : ℝ ↦ (-y) ^ p) ((-1) * p * (-0 : ℝ) ^ (p - 1)) 0 :=
        hd_neg.rpow_const (Or.inr hp.le)
      have hd_mul : HasDerivAt (fun y : ℝ ↦ (c / p) * (-y) ^ p)
          ((c / p) * ((-1) * p * (-0 : ℝ) ^ (p - 1))) 0 := hd_pow.const_mul (c / p)
      rw [neg_zero, Real.zero_rpow (by linarith), mul_zero, mul_zero] at hd_mul
      exact hd_mul.hasDerivWithinAt.congr (fun y hy ↦ by rw [abs_of_nonpos (mem_Iic.1 hy)])
        (by simp)
    have hright : HasDerivWithinAt (fun y : ℝ ↦ (c / p) * |y| ^ p) 0 (Ici 0) 0 := by
      have hd_pow : HasDerivAt (fun y : ℝ ↦ y ^ p) (1 * p * (0 : ℝ) ^ (p - 1)) 0 :=
        (hasDerivAt_id (0 : ℝ)).rpow_const (Or.inr hp.le)
      have hd_mul : HasDerivAt (fun y : ℝ ↦ (c / p) * y ^ p)
          ((c / p) * (1 * p * (0 : ℝ) ^ (p - 1))) 0 := hd_pow.const_mul (c / p)
      rw [Real.zero_rpow (by linarith), mul_zero, mul_zero] at hd_mul
      exact hd_mul.hasDerivWithinAt.congr (fun y hy ↦ by rw [abs_of_nonneg (mem_Ici.1 hy)])
        (by simp)
    exact hleft.union hright
  · have hev : (fun y : ℝ ↦ (c / p) * |y| ^ p) =ᶠ[𝓝 x] fun y ↦ (c / p) * y ^ p := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [abs_of_pos hy]
    have hd_pow : HasDerivAt (fun y : ℝ ↦ y ^ p) (1 * p * x ^ (p - 1)) x :=
      (hasDerivAt_id x).rpow_const (Or.inl hx.ne')
    have hd_mul : HasDerivAt (fun y : ℝ ↦ (c / p) * y ^ p)
        ((c / p) * (1 * p * x ^ (p - 1))) x := hd_pow.const_mul (c / p)
    have hval : (c / p) * (1 * p * x ^ (p - 1)) = c * Real.sign x * |x| ^ (p - 1) := by
      rw [Real.sign_of_pos hx, abs_of_pos hx]
      field_simp
    rw [hval] at hd_mul
    exact hd_mul.congr_of_eventuallyEq hev

private lemma hasDerivAt_sign_abs_rpow {p c : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c * Real.sign y * |y| ^ (p - 1))
      (c * (p - 1) * |x| ^ (p - 2)) x := by
  have hp1 : 1 < p - 1 := by linarith
  have hp2 : p - 2 ≠ 0 := by linarith
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun y : ℝ ↦ c * Real.sign y * |y| ^ (p - 1)) =ᶠ[𝓝 x]
        fun y ↦ (-c) * (-y) ^ (p - 1) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [Real.sign_of_neg hy, abs_of_neg hy]
      ring
    have hd_pow : HasDerivAt (fun y : ℝ ↦ (-y) ^ (p - 1))
        ((-1) * (p - 1) * (-x) ^ (p - 1 - 1)) x :=
      (hasDerivAt_id x).neg.rpow_const (Or.inl (neg_ne_zero.2 hx.ne))
    have hd_mul := hd_pow.const_mul (-c)
    have hval : (-c) * ((-1) * (p - 1) * (-x) ^ (p - 1 - 1)) =
        c * (p - 1) * |x| ^ (p - 2) := by
      rw [abs_of_neg hx, show p - 1 - 1 = p - 2 by ring]
      ring
    rw [hval] at hd_mul
    exact hd_mul.congr_of_eventuallyEq hev
  · have hval : c * (p - 1) * |(0 : ℝ)| ^ (p - 2) = 0 := by
      rw [abs_zero, Real.zero_rpow hp2, mul_zero]
    rw [hval, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    have hleft : HasDerivWithinAt (fun y : ℝ ↦ c * Real.sign y * |y| ^ (p - 1)) 0 (Iic 0) 0 := by
      have hd_pow : HasDerivAt (fun y : ℝ ↦ (-y) ^ (p - 1))
          ((-1) * (p - 1) * (-0 : ℝ) ^ (p - 1 - 1)) 0 :=
        (hasDerivAt_id (0 : ℝ)).neg.rpow_const (Or.inr hp1.le)
      have hd_mul := hd_pow.const_mul (-c)
      rw [neg_zero, show p - 1 - 1 = p - 2 by ring, Real.zero_rpow hp2, mul_zero, mul_zero]
        at hd_mul
      refine hd_mul.hasDerivWithinAt.congr (fun y hy ↦ ?_)
        (by simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)])
      rcases (mem_Iic.1 hy).eq_or_lt with rfl | hy_lt
      · rw [Real.sign_zero, mul_zero, zero_mul, neg_zero, Real.zero_rpow (by linarith), mul_zero]
      · rw [Real.sign_of_neg hy_lt, abs_of_neg hy_lt]; ring
    have hright : HasDerivWithinAt (fun y : ℝ ↦ c * Real.sign y * |y| ^ (p - 1)) 0 (Ici 0) 0 := by
      have hd_pow : HasDerivAt (fun y : ℝ ↦ y ^ (p - 1))
          (1 * (p - 1) * (0 : ℝ) ^ (p - 1 - 1)) 0 :=
        (hasDerivAt_id (0 : ℝ)).rpow_const (Or.inr hp1.le)
      have hd_mul := hd_pow.const_mul c
      rw [show p - 1 - 1 = p - 2 by ring, Real.zero_rpow hp2, mul_zero, mul_zero] at hd_mul
      refine hd_mul.hasDerivWithinAt.congr (fun y hy ↦ ?_)
        (by simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)])
      rcases (mem_Ici.1 hy).eq_or_lt with rfl | hy_gt
      · rw [Real.sign_zero, mul_zero, zero_mul, Real.zero_rpow (by linarith), mul_zero]
      · rw [Real.sign_of_pos hy_gt, abs_of_pos hy_gt]; ring
    exact hleft.union hright
  · have hev : (fun y : ℝ ↦ c * Real.sign y * |y| ^ (p - 1)) =ᶠ[𝓝 x]
        fun y ↦ c * y ^ (p - 1) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [Real.sign_of_pos hy, abs_of_pos hy, mul_one]
    have hd_pow : HasDerivAt (fun y : ℝ ↦ y ^ (p - 1)) (1 * (p - 1) * x ^ (p - 1 - 1)) x :=
      (hasDerivAt_id x).rpow_const (Or.inl hx.ne')
    have hd_mul := hd_pow.const_mul c
    have hval : c * (1 * (p - 1) * x ^ (p - 1 - 1)) = c * (p - 1) * |x| ^ (p - 2) := by
      rw [abs_of_pos hx, show p - 1 - 1 = p - 2 by ring]; ring
    rw [hval] at hd_mul
    exact hd_mul.congr_of_eventuallyEq hev

/-- Exact derivative of `huberPower p c` at every `x : ℝ` for `2 < p`. -/
theorem hasDerivAt_huberPower {p : ℝ} (hp : 2 < p) (c x : ℝ) :
    HasDerivAt (huberPower p c) (huberPowerDeriv p c x) x := by
  have hp1 : 1 < p := by linarith
  have hpos_lin : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ c * (z - 1 + 1 / p)) c y := fun y ↦ by
    simpa using (((hasDerivAt_id y).sub_const 1).add_const (1 / p)).const_mul c
  have hneg_lin : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ c * (-z - 1 + 1 / p)) (-c) y := fun y ↦ by
    simpa using ((((hasDerivAt_id y).neg.sub_const 1).add_const (1 / p)).const_mul c)
  rcases lt_trichotomy |x| 1 with hx | hx | hx
  · have hmem : Ioo (-1 : ℝ) 1 ∈ 𝓝 x := Ioo_mem_nhds (abs_lt.1 hx).1 (abs_lt.1 hx).2
    have hev : huberPower p c =ᶠ[𝓝 x] fun y ↦ (c / p) * |y| ^ p := by
      filter_upwards [hmem] with y hy
      exact huberPower_of_abs_le (abs_le.2 ⟨hy.1.le, hy.2.le⟩)
    rw [huberPowerDeriv_of_abs_le hx.le]
    exact (hasDerivAt_abs_rpow hp1 x).congr_of_eventuallyEq hev
  · rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.1 hx with rfl | rfl
    · have hderiv1 : huberPowerDeriv p c 1 = c := by
        rw [huberPowerDeriv_of_abs_le (by simp), Real.sign_one, abs_one, Real.one_rpow,
          mul_one, mul_one]
      rw [hderiv1]
      have hleft : HasDerivWithinAt (huberPower p c) c (Icc 0 1) 1 := by
        have hd := hasDerivAt_abs_rpow (c := c) hp1 1
        simp only [Real.sign_one, mul_one, abs_one, Real.one_rpow] at hd
        refine hd.hasDerivWithinAt.congr (fun y hy ↦ ?_) ?_
        · exact huberPower_of_abs_le (abs_le.2 ⟨by linarith [hy.1], hy.2⟩)
        · rw [huberPower_of_abs_le (by simp)]
      have hright : HasDerivWithinAt (huberPower p c) c (Ici 1) 1 := by
        refine (hpos_lin 1).hasDerivWithinAt.congr (fun y hy ↦ ?_) ?_
        · rcases eq_or_lt_of_le (mem_Ici.1 hy) with rfl | hgt
          · rw [huberPower_of_abs_le (by simp)]; simp [div_eq_mul_inv]
          · rw [huberPower_of_one_lt_abs (by rwa [abs_of_pos (zero_lt_one.trans hgt)]),
              abs_of_pos (zero_lt_one.trans hgt)]
        · rw [huberPower_of_abs_le (by simp)]; simp [div_eq_mul_inv]
      have hunion := hleft.union hright
      rw [Icc_union_Ici_eq_Ici zero_le_one] at hunion
      exact hunion.hasDerivAt (Ici_mem_nhds zero_lt_one)
    · have hderivm1 : huberPowerDeriv p c (-1) = -c := by
        rw [huberPowerDeriv_of_abs_le (by simp), Real.sign_of_neg (by norm_num), abs_neg,
          abs_one, Real.one_rpow, mul_one, mul_neg_one]
      rw [hderivm1]
      have hleft : HasDerivWithinAt (huberPower p c) (-c) (Iic (-1)) (-1) := by
        refine (hneg_lin (-1)).hasDerivWithinAt.congr (fun y hy ↦ ?_) ?_
        · rcases eq_or_lt_of_le (mem_Iic.1 hy) with rfl | hlt
          · rw [huberPower_of_abs_le (by simp)]; simp [div_eq_mul_inv]
          · have hylt : y < -1 := mem_Iio.1 hlt
            rw [huberPower_of_one_lt_abs (by rw [abs_of_neg (by linarith)]; linarith),
              abs_of_neg (by linarith)]
        · rw [huberPower_of_abs_le (by simp)]; simp [div_eq_mul_inv]
      have hright : HasDerivWithinAt (huberPower p c) (-c) (Icc (-1) 0) (-1) := by
        have hd := hasDerivAt_abs_rpow (c := c) hp1 (-1)
        simp only [Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0), abs_neg, abs_one,
          Real.one_rpow, mul_one] at hd
        rw [mul_neg_one] at hd
        refine hd.hasDerivWithinAt.congr (fun y hy ↦ ?_) ?_
        · exact huberPower_of_abs_le (abs_le.2 ⟨hy.1, by linarith [hy.2]⟩)
        · rw [huberPower_of_abs_le (by simp)]
      have hunion := hleft.union hright
      rw [Iic_union_Icc_eq_Iic (by norm_num : (-1 : ℝ) ≤ 0)] at hunion
      exact hunion.hasDerivAt (Iic_mem_nhds (by norm_num))
  · rcases lt_abs.1 hx with hgt | hlt
    · have hev : huberPower p c =ᶠ[𝓝 x] fun y ↦ c * (y - 1 + 1 / p) := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        have hygt : 1 < y := mem_Ioi.1 hy
        rw [huberPower_of_one_lt_abs (by rwa [abs_of_pos (zero_lt_one.trans hygt)]),
          abs_of_pos (zero_lt_one.trans hygt)]
      rw [huberPowerDeriv_of_one_lt_abs hx, Real.sign_of_pos (zero_lt_one.trans hgt), mul_one]
      exact (hpos_lin x).congr_of_eventuallyEq hev
    · have hlt' : x < -1 := by linarith
      have hev : huberPower p c =ᶠ[𝓝 x] fun y ↦ c * (-y - 1 + 1 / p) := by
        filter_upwards [Iio_mem_nhds hlt'] with y hy
        have hylt : y < -1 := mem_Iio.1 hy
        rw [huberPower_of_one_lt_abs (by rw [abs_of_neg (by linarith)]; linarith),
          abs_of_neg (by linarith)]
      rw [huberPowerDeriv_of_one_lt_abs hx, Real.sign_of_neg (by linarith), mul_neg_one]
      exact (hneg_lin x).congr_of_eventuallyEq hev

/-- Derivative value `deriv (huberPower p c) x = huberPowerDeriv p c x` for `2 < p`. -/
theorem deriv_huberPower {p : ℝ} (hp : 2 < p) (c x : ℝ) :
    deriv (huberPower p c) x = huberPowerDeriv p c x :=
  (hasDerivAt_huberPower hp c x).deriv

/-- Exact derivative of `compositeSmoothPart p c` at every `x : ℝ` for `2 < p`. -/
theorem hasDerivAt_compositeSmoothPart {p : ℝ} (hp : 2 < p) (c x : ℝ) :
    HasDerivAt (compositeSmoothPart p c) (huberPowerDeriv p c x - 1) x :=
  (hasDerivAt_huberPower hp c x).sub (hasDerivAt_id x)

/-- Derivative value `deriv (compositeSmoothPart p c) x = huberPowerDeriv p c x - 1` for
`2 < p`. -/
theorem deriv_compositeSmoothPart {p : ℝ} (hp : 2 < p) (c x : ℝ) :
    deriv (compositeSmoothPart p c) x = huberPowerDeriv p c x - 1 :=
  (hasDerivAt_compositeSmoothPart hp c x).deriv

/-- Global continuity of `huberPowerDeriv p c` on `ℝ` for `1 < p`. -/
theorem continuous_huberPowerDeriv {p : ℝ} (hp : 1 < p) (c : ℝ) :
    Continuous (huberPowerDeriv p c) := by
  have hp1 : 0 ≤ p - 1 := by linarith
  have hpsi_pos : Continuous (fun y : ℝ ↦ c * y ^ (p - 1)) :=
    continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hp1)
  have hpsi_neg : Continuous (fun y : ℝ ↦ (-c) * (-y) ^ (p - 1)) :=
    continuous_const.mul (continuous_neg.rpow_const fun _ ↦ Or.inr hp1)
  have hpsi_cont : Continuous (fun y : ℝ ↦ c * Real.sign y * |y| ^ (p - 1)) := by
    have hleft : ContinuousOn (fun y : ℝ ↦ c * Real.sign y * |y| ^ (p - 1)) (Iic 0) := by
      refine hpsi_neg.continuousOn.congr fun y hy ↦ ?_
      rcases (mem_Iic.1 hy).eq_or_lt with rfl | hlt
      · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
      · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
    have hright : ContinuousOn (fun y : ℝ ↦ c * Real.sign y * |y| ^ (p - 1)) (Ici 0) := by
      refine hpsi_pos.continuousOn.congr fun y hy ↦ ?_
      rcases (mem_Ici.1 hy).eq_or_lt with rfl | hgt
      · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
      · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
    have hU := hleft.union_of_isClosed hright isClosed_Iic isClosed_Ici
    rwa [Iic_union_Ici, continuousOn_univ] at hU
  have hIic : ContinuousOn (huberPowerDeriv p c) (Iic (-1)) := by
    refine (continuousOn_const (c := -c)).congr fun y hy ↦ ?_
    rcases (mem_Iic.1 hy).eq_or_lt with rfl | hlt
    · rw [huberPowerDeriv_of_abs_le (by simp), Real.sign_of_neg (by norm_num), abs_neg, abs_one,
        Real.one_rpow, mul_one, mul_neg_one]
    · have hylt : y < -1 := hlt
      rw [huberPowerDeriv_of_one_lt_abs (by rw [abs_of_neg (by linarith)]; linarith),
        Real.sign_of_neg (by linarith), mul_neg_one]
  have hIcc : ContinuousOn (huberPowerDeriv p c) (Icc (-1) 1) :=
    hpsi_cont.continuousOn.congr fun y hy ↦ huberPowerDeriv_of_abs_le (abs_le.2 hy)
  have hIci : ContinuousOn (huberPowerDeriv p c) (Ici 1) := by
    refine (continuousOn_const (c := c)).congr fun y hy ↦ ?_
    rcases (mem_Ici.1 hy).eq_or_lt with rfl | hgt
    · rw [huberPowerDeriv_of_abs_le (by simp)]; simp
    · rw [huberPowerDeriv_of_one_lt_abs (by rwa [abs_of_pos (zero_lt_one.trans hgt)]),
        Real.sign_of_pos (zero_lt_one.trans hgt), mul_one]
  have hU1 := hIic.union_of_isClosed hIcc isClosed_Iic isClosed_Icc
  rw [Iic_union_Icc_eq_Iic (by norm_num : (-1 : ℝ) ≤ 1)] at hU1
  have hU2 := hU1.union_of_isClosed hIci isClosed_Iic isClosed_Ici
  rwa [Iic_union_Ici, continuousOn_univ] at hU2

/-- Continuous differentiability (`ContDiff ℝ 1`) of `huberPower p c` on `ℝ` for `2 < p`. -/
theorem contDiff_one_huberPower {p : ℝ} (hp : 2 < p) (c : ℝ) :
    ContDiff ℝ 1 (huberPower p c) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_huberPower hp c x).differentiableAt, ?_⟩
  have hderiv : deriv (huberPower p c) = huberPowerDeriv p c := funext (deriv_huberPower hp c)
  rw [hderiv]
  exact continuous_huberPowerDeriv (by linarith) c

/-- Continuous differentiability (`ContDiff ℝ 1`) of `compositeSmoothPart p c` on `ℝ` for
`2 < p`. -/
theorem contDiff_one_compositeSmoothPart {p : ℝ} (hp : 2 < p) (c : ℝ) :
    ContDiff ℝ 1 (compositeSmoothPart p c) :=
  (contDiff_one_huberPower hp c).sub contDiff_id

/-- Second derivative of `huberPower p c` on `Set.Ioo (-1) 1` for `2 < p`. -/
theorem hasDerivAt_huberPowerDeriv_of_mem_Ioo {p : ℝ} (hp : 2 < p) {c x : ℝ}
    (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (huberPowerDeriv p c) (c * (p - 1) * |x| ^ (p - 2)) x := by
  have hev : huberPowerDeriv p c =ᶠ[𝓝 x] fun y ↦ c * Real.sign y * |y| ^ (p - 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact huberPowerDeriv_of_abs_le (abs_le.2 ⟨hy.1.le, hy.2.le⟩)
  exact (hasDerivAt_sign_abs_rpow hp x).congr_of_eventuallyEq hev

/-- Second derivative of `huberPower p c` outside `Set.Icc (-1) 1`. -/
theorem hasDerivAt_huberPowerDeriv_of_notMem_Icc {p c x : ℝ} (hx : x ∉ Icc (-1) 1) :
    HasDerivAt (huberPowerDeriv p c) 0 x := by
  have hxabs : 1 < |x| := not_le.1 fun hle ↦ hx (abs_le.1 hle)
  rcases lt_abs.1 hxabs with hgt | hlt
  · have hev : huberPowerDeriv p c =ᶠ[𝓝 x] fun _ ↦ c := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      rw [huberPowerDeriv_of_one_lt_abs (by rwa [abs_of_pos (zero_lt_one.trans hy)]),
        Real.sign_of_pos (zero_lt_one.trans hy), mul_one]
    exact (hasDerivAt_const x c).congr_of_eventuallyEq hev
  · have hlt' : x < -1 := by linarith
    have hev : huberPowerDeriv p c =ᶠ[𝓝 x] fun _ ↦ -c := by
      filter_upwards [Iio_mem_nhds hlt'] with y hy
      have hylt : y < -1 := mem_Iio.1 hy
      rw [huberPowerDeriv_of_one_lt_abs (by rw [abs_of_neg (by linarith)]; linarith),
        Real.sign_of_neg (by linarith), mul_neg_one]
    exact (hasDerivAt_const x (-c)).congr_of_eventuallyEq hev

private def clampUnit (x : ℝ) : ℝ := max (-1) (min 1 x)

private lemma clampUnit_mem_Icc (x : ℝ) : clampUnit x ∈ Icc (-1) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clampUnit_mono : Monotone clampUnit := fun _ _ h ↦
  max_le_max_left (-1) (min_le_min_left 1 h)

private lemma abs_clampUnit_sub_le (x y : ℝ) : |clampUnit x - clampUnit y| ≤ |x - y| := by
  have hle : ∀ a b : ℝ, clampUnit a - clampUnit b ≤ |a - b| := fun a b ↦ by
    have hab : a - b ≤ |a - b| := le_abs_self _
    have hnn : 0 ≤ |a - b| := abs_nonneg _
    have hm11 : max (-1 : ℝ) 1 = 1 := max_eq_right (by norm_num)
    dsimp only [clampUnit]
    rcases le_total 1 a with ha1 | ha1 <;> rcases le_total 1 b with hb1 | hb1
    · rw [min_eq_left ha1, min_eq_left hb1, sub_self]; exact hnn
    · rw [min_eq_left ha1, min_eq_right hb1, hm11]
      rcases le_total (-1) b with hb2 | hb2
      · rw [max_eq_right hb2]; linarith
      · rw [max_eq_left hb2]; linarith
    · rw [min_eq_right ha1, min_eq_left hb1, hm11]
      rcases le_total (-1) a with ha2 | ha2
      · rw [max_eq_right ha2]; linarith
      · rw [max_eq_left ha2]; linarith
    · rw [min_eq_right ha1, min_eq_right hb1]
      rcases le_total (-1) a with ha2 | ha2 <;> rcases le_total (-1) b with hb2 | hb2
      · rw [max_eq_right ha2, max_eq_right hb2]; exact hab
      · rw [max_eq_right ha2, max_eq_left hb2]; linarith
      · rw [max_eq_left ha2, max_eq_right hb2]; linarith
      · rw [max_eq_left ha2, max_eq_left hb2, sub_self]; exact hnn
  exact abs_le.2 ⟨by linarith [hle y x, abs_sub_comm y x], hle x y⟩

private lemma huberPowerDeriv_clampUnit (p c x : ℝ) :
    huberPowerDeriv p c (clampUnit x) = huberPowerDeriv p c x := by
  by_cases h1 : x ≤ -1
  · have hc : clampUnit x = -1 := by
      dsimp only [clampUnit]; rw [min_eq_right (by linarith), max_eq_left h1]
    rw [hc]
    rcases h1.eq_or_lt with rfl | hlt
    · rfl
    · rw [huberPowerDeriv_of_abs_le (by simp), huberPowerDeriv_of_one_lt_abs
        (by rw [abs_of_neg (by linarith)]; linarith), Real.sign_of_neg (by norm_num),
        Real.sign_of_neg (by linarith)]
      simp
  · push Not at h1
    by_cases h2 : 1 ≤ x
    · have hc : clampUnit x = 1 := by
        dsimp only [clampUnit]; rw [min_eq_left h2, max_eq_right (by norm_num)]
      rw [hc]
      rcases h2.eq_or_lt with rfl | hgt
      · rfl
      · rw [huberPowerDeriv_of_abs_le (by simp), huberPowerDeriv_of_one_lt_abs
          (by rwa [abs_of_pos (zero_lt_one.trans hgt)]), Real.sign_one,
          Real.sign_of_pos (zero_lt_one.trans hgt)]
        simp
    · push Not at h2
      have hc : clampUnit x = x := by
        dsimp only [clampUnit]; rw [min_eq_right h2.le, max_eq_right h1.le]
      rw [hc]

/-- Global Lipschitz bound for `huberPowerDeriv p c` with constant `c * (p - 1)` when `2 < p`
and `0 ≤ c`. -/
theorem abs_huberPowerDeriv_sub_le {p c : ℝ} (hp : 2 < p) (hc : 0 ≤ c) (x y : ℝ) :
    |huberPowerDeriv p c x - huberPowerDeriv p c y| ≤ c * (p - 1) * |x - y| := by
  have hd_within : ∀ z ∈ Icc (-1 : ℝ) 1,
      HasDerivWithinAt (huberPowerDeriv p c) (c * (p - 1) * |z| ^ (p - 2)) (Icc (-1) 1) z :=
    fun z hz ↦ (hasDerivAt_sign_abs_rpow hp z).hasDerivWithinAt.congr
      (fun w hw ↦ huberPowerDeriv_of_abs_le (abs_le.2 hw))
      (huberPowerDeriv_of_abs_le (abs_le.2 hz))
  have hbd : ∀ z ∈ Icc (-1 : ℝ) 1, ‖c * (p - 1) * |z| ^ (p - 2)‖ ≤ c * (p - 1) := fun z hz ↦ by
    have hz1 : |z| ≤ 1 := abs_le.2 hz
    have hpow : |z| ^ (p - 2) ≤ 1 := by
      simpa using Real.rpow_le_rpow (abs_nonneg z) hz1 (by linarith)
    have hnonneg : 0 ≤ c * (p - 1) * |z| ^ (p - 2) :=
      mul_nonneg (mul_nonneg hc (by linarith)) (Real.rpow_nonneg (abs_nonneg z) _)
    rw [Real.norm_of_nonneg hnonneg]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (mul_nonneg hc (by linarith))
  have hmvt := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd_within hbd (clampUnit_mem_Icc y) (clampUnit_mem_Icc x)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, huberPowerDeriv_clampUnit,
    huberPowerDeriv_clampUnit] at hmvt
  exact hmvt.trans (mul_le_mul_of_nonneg_left (abs_clampUnit_sub_le x y)
    (mul_nonneg hc (by linarith)))

/-- Linear bound `|huberPowerDeriv p c x| ≤ c * (p - 1) * |x|` for `2 < p` and `0 ≤ c`. -/
theorem abs_huberPowerDeriv_le_mul_abs {p c : ℝ} (hp : 2 < p) (hc : 0 ≤ c) (x : ℝ) :
    |huberPowerDeriv p c x| ≤ c * (p - 1) * |x| := by
  simpa [huberPowerDeriv_zero (lt_trans one_lt_two hp) c] using
    abs_huberPowerDeriv_sub_le hp hc x 0

/-- Global `c * (p - 1)`-Lipschitz gradient smoothness of `huberPower p c` for `2 < p` and
`0 ≤ c`. -/
theorem hasLipschitzGrad_huberPower {p c : ℝ} (hp : 2 < p) (hc : 0 ≤ c) :
    TauCeti.HasLipschitzGrad (c * (p - 1)) (huberPower p c) (huberPowerDeriv p c) := by
  refine ⟨mul_nonneg hc (by linarith), fun x ↦ ?_, fun x y ↦ ?_⟩
  · refine (hasDerivAt_huberPower hp c x).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [innerSL_apply_apply]
  · simpa only [Real.norm_eq_abs] using abs_huberPowerDeriv_sub_le hp hc x y

/-- Global `c * (p - 1)`-Lipschitz gradient smoothness of `compositeSmoothPart p c` for `2 < p`
and `0 ≤ c`. -/
theorem hasLipschitzGrad_compositeSmoothPart {p c : ℝ} (hp : 2 < p) (hc : 0 ≤ c) :
    TauCeti.HasLipschitzGrad (c * (p - 1)) (compositeSmoothPart p c)
      (fun x ↦ huberPowerDeriv p c x - 1) := by
  refine ⟨mul_nonneg hc (by linarith), fun x ↦ ?_, fun x y ↦ ?_⟩
  · refine (hasDerivAt_compositeSmoothPart hp c x).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [innerSL_apply_apply]
    ring
  · simpa only [Real.norm_eq_abs, sub_sub_sub_cancel_right] using
      abs_huberPowerDeriv_sub_le hp hc x y

/-- Global monotonicity of `huberPowerDeriv p c` on `ℝ` for `2 < p` and `0 ≤ c`. -/
theorem monotone_huberPowerDeriv {p c : ℝ} (hp : 2 < p) (hc : 0 ≤ c) :
    Monotone (huberPowerDeriv p c) := by
  have hmono_Icc : MonotoneOn (huberPowerDeriv p c) (Icc (-1) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-1) 1)
      (continuous_huberPowerDeriv (lt_trans one_lt_two hp) c).continuousOn
      (f' := fun z ↦ c * (p - 1) * |z| ^ (p - 2)) (fun z hz ↦ ?_) (fun z _ ↦ ?_)
    · rw [interior_Icc] at hz
      exact (hasDerivAt_huberPowerDeriv_of_mem_Ioo hp hz).hasDerivWithinAt
    · exact mul_nonneg (mul_nonneg hc (by linarith)) (Real.rpow_nonneg (abs_nonneg z) _)
  intro x y hxy
  rw [← huberPowerDeriv_clampUnit p c x, ← huberPowerDeriv_clampUnit p c y]
  exact hmono_Icc (clampUnit_mem_Icc x) (clampUnit_mem_Icc y) (clampUnit_mono hxy)

/-- Global convexity of `huberPower p c` on `ℝ` for `2 < p` and `0 ≤ c`. -/
theorem convexOn_huberPower {p c : ℝ} (hp : 2 < p) (hc : 0 ≤ c) :
    ConvexOn ℝ univ (huberPower p c) := by
  refine MonotoneOn.convexOn_of_deriv convex_univ
    (contDiff_one_huberPower hp c).continuous.continuousOn
    (fun x _ ↦ (hasDerivAt_huberPower hp c x).differentiableAt.differentiableWithinAt) ?_
  intro x _ y _ hxy
  rw [deriv_huberPower hp c x, deriv_huberPower hp c y]
  exact monotone_huberPowerDeriv hp hc hxy

/-- Global convexity of `compositeSmoothPart p c` on `ℝ` for `2 < p` and `0 ≤ c`. -/
theorem convexOn_compositeSmoothPart {p c : ℝ} (hp : 2 < p) (hc : 0 ≤ c) :
    ConvexOn ℝ univ (compositeSmoothPart p c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hg := (convexOn_huberPower hp hc).2 (mem_univ x) (mem_univ y) ha hb hab
  dsimp only [compositeSmoothPart, smul_eq_mul] at hg ⊢
  linarith

/-- Global bound `|huberPowerDeriv p c x| ≤ c` for `1 < p` and `0 ≤ c`. -/
theorem abs_huberPowerDeriv_le {p c : ℝ} (hp : 1 < p) (hc : 0 ≤ c) (x : ℝ) :
    |huberPowerDeriv p c x| ≤ c := by
  rw [abs_huberPowerDeriv hc hp x, huberPowerDeriv_def]
  split_ifs with hle
  · rw [abs_abs] at hle
    have hpow : |x| ^ (p - 1) ≤ 1 := by
      simpa using Real.rpow_le_rpow (abs_nonneg x) hle (by linarith)
    rcases (abs_nonneg x).eq_or_lt with h0 | hpos
    · rw [← h0, Real.sign_zero, mul_zero, zero_mul]; exact hc
    · rw [abs_abs, Real.sign_of_pos hpos, mul_one]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hc
  · rcases (abs_nonneg x).eq_or_lt with h0 | hpos
    · rw [← h0, Real.sign_zero, mul_zero]; exact hc
    · rw [Real.sign_of_pos hpos, mul_one]

/-- Two-sided derivative bounds `-(1 + c) ≤ deriv (compositeSmoothPart p c) x ≤ -(1 - c)` for
`2 < p` and `0 ≤ c`. -/
theorem deriv_compositeSmoothPart_bounds {p c : ℝ} (hp : 2 < p) (hc : 0 ≤ c) (x : ℝ) :
    -(1 + c) ≤ deriv (compositeSmoothPart p c) x ∧
      deriv (compositeSmoothPart p c) x ≤ -(1 - c) := by
  rw [deriv_compositeSmoothPart hp c x]
  obtain ⟨hl, hu⟩ := abs_le.1 (abs_huberPowerDeriv_le (lt_trans one_lt_two hp) hc x)
  exact ⟨by linarith, by linarith⟩

/-- Two-sided gradient magnitude bounds `1 - c ≤ |deriv (compositeSmoothPart p c) x| ≤ 1 + c` for
`2 < p`, `0 ≤ c`, and `c ≤ 1`. -/
theorem abs_deriv_compositeSmoothPart_bounds {p c : ℝ} (hp : 2 < p) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (x : ℝ) :
    1 - c ≤ |deriv (compositeSmoothPart p c) x| ∧
      |deriv (compositeSmoothPart p c) x| ≤ 1 + c := by
  obtain ⟨hl, hu⟩ := deriv_compositeSmoothPart_bounds hp hc₀ x
  have hnonpos : deriv (compositeSmoothPart p c) x ≤ 0 := by linarith
  rw [abs_of_nonpos hnonpos]
  exact ⟨by linarith, by linarith⟩

/-- Global `(ν, max (c * (p - 1)) (2 * c))`-Hölder continuity of
`deriv (compositeSmoothPart p c)` for `2 < p`, `c ∈ Set.Ioo 0 1`, and `ν ∈ Set.Ioc 0 1`. -/
theorem abs_deriv_compositeSmoothPart_sub_le_max {p c ν : ℝ} (hp : 2 < p) (hc : c ∈ Ioo 0 1)
    (hν : ν ∈ Ioc 0 1) (x y : ℝ) :
    |deriv (compositeSmoothPart p c) x - deriv (compositeSmoothPart p c) y| ≤
      max (c * (p - 1)) (2 * c) * |x - y| ^ ν := by
  by_cases hxy : |x - y| ≤ 1
  · have hlip : |deriv (compositeSmoothPart p c) x - deriv (compositeSmoothPart p c) y| ≤
        c * (p - 1) * |x - y| := by
      rw [deriv_compositeSmoothPart hp c x, deriv_compositeSmoothPart hp c y,
        sub_sub_sub_cancel_right]
      exact abs_huberPowerDeriv_sub_le hp hc.1.le x y
    have hrpow : |x - y| ≤ |x - y| ^ ν := by
      rcases (abs_nonneg (x - y)).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow hν.1.ne']
      · conv_lhs => rw [← Real.rpow_one |x - y|]
        exact Real.rpow_le_rpow_of_exponent_ge hpos hxy hν.2
    have hmul : c * (p - 1) * |x - y| ≤ max (c * (p - 1)) (2 * c) * |x - y| ^ ν :=
      mul_le_mul (le_max_left _ _) hrpow (abs_nonneg _)
        (le_max_of_le_right (by linarith [hc.1]))
    exact hlip.trans hmul
  · have h1 : 1 ≤ |x - y| := (not_le.1 hxy).le
    have hbd : |deriv (compositeSmoothPart p c) x - deriv (compositeSmoothPart p c) y| ≤
        2 * c := by
      rw [deriv_compositeSmoothPart hp c x, deriv_compositeSmoothPart hp c y,
        sub_sub_sub_cancel_right]
      have hx := abs_huberPowerDeriv_le (lt_trans one_lt_two hp) hc.1.le x
      have hy := abs_huberPowerDeriv_le (lt_trans one_lt_two hp) hc.1.le y
      exact (abs_sub _ _).trans (by linarith)
    have hrpow : 1 ≤ |x - y| ^ ν := Real.one_le_rpow h1 hν.1.le
    have hmul : 2 * c ≤ max (c * (p - 1)) (2 * c) * |x - y| ^ ν := by
      calc 2 * c = 2 * c * 1 := (mul_one _).symm
        _ ≤ max (c * (p - 1)) (2 * c) * |x - y| ^ ν :=
            mul_le_mul (le_max_right _ _) hrpow zero_le_one
              (le_max_of_le_right (by linarith [hc.1]))
    exact hbd.trans hmul

/-- Coordinate-free `Optimization.HasHolderGradOn` witness for `compositeSmoothPart p c` on
`Set.univ` with gradient `fun x ↦ huberPowerDeriv p c x - 1` for `2 < p`, `c ∈ Set.Ioo 0 1`, and
`ν ∈ Set.Ioc 0 1`. -/
theorem hasHolderGradOn_compositeSmoothPart {p c ν : ℝ} (hp : 2 < p) (hc : c ∈ Ioo 0 1)
    (hν : ν ∈ Ioc 0 1) :
    Optimization.HasHolderGradOn ν (max (c * (p - 1)) (2 * c)) (compositeSmoothPart p c)
      (fun x ↦ huberPowerDeriv p c x - 1) Set.univ := by
  refine ⟨hν.1.le, hν.2, le_max_of_le_right (by linarith [hc.1]), fun x _ ↦ ?_,
    fun x _ y _ ↦ ?_⟩
  · exact (hasLipschitzGrad_compositeSmoothPart hp hc.1.le).hasFDerivAt x
  · have h := abs_deriv_compositeSmoothPart_sub_le_max hp hc hν y x
    rw [deriv_compositeSmoothPart hp c y, deriv_compositeSmoothPart hp c x] at h
    simpa only [Real.norm_eq_abs] using h

/-- For `2 < p` and `c ∈ Set.Ioo 0 1`, the smooth part `compositeSmoothPart p c` is convex,
continuously differentiable, has a `c * (p - 1)`-Lipschitz and globally bounded derivative, and
belongs to `IsHolderSmooth1D ν` for every `ν ∈ Set.Ioc 0 1`. -/
theorem compositeSmoothPart_holder_smoothness {p c : ℝ} (hp : 2 < p) (hc : c ∈ Ioo 0 1) :
    ConvexOn ℝ univ (compositeSmoothPart p c) ∧
      ContDiff ℝ 1 (compositeSmoothPart p c) ∧
      LipschitzWith (Real.toNNReal (c * (p - 1))) (deriv (compositeSmoothPart p c)) ∧
      Bornology.IsBounded (range (deriv (compositeSmoothPart p c))) ∧
      ∀ ν ∈ Ioc 0 1, IsHolderSmooth1D ν (compositeSmoothPart p c) := by
  refine ⟨convexOn_compositeSmoothPart hp hc.1.le, contDiff_one_compositeSmoothPart hp c,
    ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg hc.1.le (by linarith)),
      deriv_compositeSmoothPart hp c x, deriv_compositeSmoothPart hp c y,
      sub_sub_sub_cancel_right]
    exact abs_huberPowerDeriv_sub_le hp hc.1.le x y
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1 + c, fun y hy ↦ ?_⟩
    rcases hy with ⟨x, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact (abs_deriv_compositeSmoothPart_bounds hp hc.1.le hc.2.le x).2
  · intro ν hν
    exact HasHolderGradOn.isHolderSmooth1D (hasHolderGradOn_compositeSmoothPart hp hc hν)

end SmoothnessAndConvexity

/-! ### Nonvanishing smooth gradient at the composite minimizer `0` -/

section OptimalityAtZero

/-- At `0`, the derivative of `compositeSmoothPart p c` equals `-1` for `2 < p`. -/
theorem deriv_compositeSmoothPart_zero_eq_neg_one {p : ℝ} (hp : 2 < p) (c : ℝ) :
    deriv (compositeSmoothPart p c) 0 = -1 := by
  rw [deriv_compositeSmoothPart hp c 0, huberPowerDeriv_zero (lt_trans one_lt_two hp) c, zero_sub]

/-- At `0`, the derivative of `compositeSmoothPart p c` is nonzero for `2 < p`. -/
theorem deriv_compositeSmoothPart_zero_ne_zero {p : ℝ} (hp : 2 < p) (c : ℝ) :
    deriv (compositeSmoothPart p c) 0 ≠ 0 := by
  rw [deriv_compositeSmoothPart_zero_eq_neg_one hp c]
  norm_num

/-- First-order composite optimality condition at `0`: `-deriv (compositeSmoothPart p c) 0`
belongs to the subdifferential of `fun y : ℝ ↦ (compositeLinearReg y : EReal)` at `0`. -/
theorem neg_deriv_compositeSmoothPart_zero_mem_subdifferential {p : ℝ} (hp : 2 < p) (c : ℝ) :
    -deriv (compositeSmoothPart p c) 0 ∈
      TauCeti.subdifferential (innerₗ ℝ) (fun y : ℝ ↦ (compositeLinearReg y : EReal)) 0 := by
  rw [deriv_compositeSmoothPart_zero_eq_neg_one hp c, neg_neg, TauCeti.mem_subdifferential_coe_iff]
  intro x'
  simp [innerₗ_apply_apply]

/-- Global minimality of `0` for `TauCeti.erealCompositeObj` of `(compositeSmoothPart p c,
compositeLinearReg)` when `2 < p` and `0 ≤ c`. -/
theorem isMinOn_erealCompositeObj_zero {p c : ℝ} (hp : 2 < p) (hc : 0 ≤ c) :
    IsMinOn (TauCeti.erealCompositeObj (compositeSmoothPart p c)
      (fun y : ℝ ↦ (compositeLinearReg y : EReal))) univ 0 := by
  rw [isMinOn_univ_iff]
  refine (TauCeti.neg_mem_subdifferential_iff_forall_erealCompositeObj_le
    isProper_coe_compositeLinearReg convex_epigraph_coe_compositeLinearReg
    (convexOn_compositeSmoothPart hp hc) (fun x ↦ ?_) 0).1
    (neg_deriv_compositeSmoothPart_zero_mem_subdifferential hp c)
  rw [deriv_compositeSmoothPart hp c x]
  exact (hasLipschitzGrad_compositeSmoothPart hp hc).hasFDerivAt x

end OptimalityAtZero

end Papers.arxiv_2606_29893

end
