module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. S. Hallyburton, I. Giorgio, C.
   Rodriguez, "One-dimensional second-gradient elasticity: pantograph-inspired energies and
   solitary waves", arXiv:2610.36198 (v1), https://arxiv.org/abs/2610.36198. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.RealLine
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Filter
public import Papers.arxiv_2610_36198.Kinematics
public import Papers.arxiv_2610_36198.VirtualPower
public import Papers.arxiv_2610_36198.FirstIntegral
public import Papers.arxiv_2610_36198.ExistenceCriterion
public import Papers.arxiv_2610_36198.StrainTransform

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Hencky-Strain Model, Stored-Energy Coercivity, and Uniform Stretch Bounds

Formalizes Section 4.7 Part 1 (the Hencky-strain model, canonical strain map `R_L`, pullback
lower-order energy `\mathscr{U}_L`, Taylor expansion, collapse/extension asymptotics, physical
positivity properties, and stored-energy coercivity `\label{prop:stored_energy_coercivity}`) and
Appendix B (proof of stored-energy coercivity and uniform stretch bounds via the sharp 1D Sobolev
inequality on `TauCeti.W1p`) of R. S. Hallyburton, I. Giorgio, and C. Rodriguez, *One-dimensional
second-gradient elasticity: pantograph-inspired energies and solitary waves* (`arXiv:2610.36198v1`).

## Main declarations

* `henckyStrainMap`, `henckyLowerEnergy`, `henckyStoredEnergy`: canonical Hencky strain map
  `R_L(L) = 1 - e^{-L}`, weighted pullback lower-order energy `\mathscr{U}_L`, and complete
  Hencky second-gradient stored-energy density `\Psi_L(F, H)`.
* `henckyStrainMap_eq_canonicalStrainMap`, `hasDerivAt_henckyStrainMap`, `image_henckyStrainMap`,
  `henckyLowerEnergy_eq_pullback`, `henckyLowerEnergy_log_eq`, `henckyLowerEnergy_contDiff`,
  `henckyLowerEnergy_reference`, `henckyLowerEnergy_taylor`,
  `henckyLowerEnergy_asymptotics_collapse`, `henckyLowerEnergy_asymptotics_extension`,
  `henckyStoredEnergy_physical_properties`, `contDiffAt_henckyStoredEnergy`: exact algebraic,
  analytic, asymptotic, regularity, and positivity properties of `\mathscr{U}_L` and `\Psi_L`.
* `weightedH1Sq`, `weightedH1Sq_eq_w1p_norm_sq`, `weighted_sobolev_linfty_le_h1`: weighted
  `H^1(\mathbb{R})` energy norm, canonical bridge to `TauCeti.W1p`, and sharp one-dimensional
  weighted Sobolev inequality `f(X)^2 \le \frac{1}{2\ell} \|f\|_{H^1}^2`.
* `henckyLowerEnergy_ge_quad`, `hencky_stored_energy_coercivity`,
  `whole_line_energy_conservation_of_flux_vanish`, `proposition_stored_energy_coercivity`:
  global quadratic lower bound on `\mathscr{U}_L`, stored-energy coercivity in `H^1(\mathbb{R})`,
  whole-line energy conservation under vanishing far-field power flux, and uniform exponential
  stretch bounds `e^{-M} \le F(X, t) \le e^M`.

## Source correspondence

Corresponds to `1D_SG_Elasticity_v26.tex`, Section 4.7 Part 1
(lines 1767–1871, `\label{solvable-hencky-energy-general}` through
`\label{prop:stored_energy_coercivity}`) and Appendix B (lines 2129–2142).

## Formalization Notes

No mathematical errors requiring counterexample repair were found; one formalization note
applies to Proposition 2: at
`1D_SG_Elasticity_v26.tex:1861`, the Proposition 2 statement reads
"classical unforced finite-energy solution to `\eqref{dynamic-equation}` on `[0, T]`", while the
surrounding text (lines 314 and 1852) explicitly specifies "energy-conserving" evolutions and
Appendix B (line 2141) asserts whole-line energy conservation `\mathcal{E}(t) = \mathcal{E}_0`
for all `t \in [0, T]` without proving spatial far-field flux decay. Accordingly,
`proposition_stored_energy_coercivity` states whole-line energy conservation
`\mathcal{E}(t) = \mathcal{E}_0` explicitly, while `whole_line_energy_conservation_of_flux_vanish`
proves `\mathcal{E}(t) = \mathcal{E}_0` whenever the far-field power flux `(P - M_X) V + M V_X`
vanishes uniformly on `[0, T]`.
-/

public section

namespace Papers.arxiv_2610_36198

open Filter MeasureTheory Set Topology Asymptotics

/-! ### Section 4.7: Canonical Hencky Strain Map and Pullback Energy -/

/-- Canonical strain transformation for the Hencky (logarithmic) strain:
`R_L(L) = 1 - e^{-L}`. -/
noncomputable def henckyStrainMap (L : ℝ) : ℝ :=
  1 - Real.exp (-L)

lemma henckyStrainMap_def (L : ℝ) : henckyStrainMap L = 1 - Real.exp (-L) := by
  rfl

/-- Lower-order Hencky stored energy obtained by weighted pullback of the quartic potential:
`\mathscr{U}_L(L) = e^{2L} \mathscr{V}(1 - e^{-L})`. -/
noncomputable def henckyLowerEnergy (μ a b L : ℝ) : ℝ :=
  Real.exp (2 * L) * quarticPotential μ a b (1 - Real.exp (-L))

lemma henckyLowerEnergy_def (μ a b L : ℝ) :
    henckyLowerEnergy μ a b L =
      Real.exp (2 * L) * quarticPotential μ a b (1 - Real.exp (-L)) := by
  rfl

/-- Complete matched Hencky second-gradient stored-energy density:
`\Psi_L(F, H) = \frac{\kappa_L}{2} (\eta_0'(F) H)^2 + \mathscr{U}_L(\eta_0(F))`. -/
noncomputable def henckyStoredEnergy (κL μ a b F H : ℝ) : ℝ :=
  matchedEnergy κL henckyNormalizedStrain.η (henckyLowerEnergy μ a b) F H

lemma henckyStoredEnergy_def (κL μ a b F H : ℝ) :
    henckyStoredEnergy κL μ a b F H =
      matchedEnergy κL henckyNormalizedStrain.η (henckyLowerEnergy μ a b) F H := by
  rfl

/-- Derivative of the canonical Hencky strain map: `R_L'(L) = e^{-L}`. -/
theorem hasDerivAt_henckyStrainMap (L : ℝ) :
    HasDerivAt henckyStrainMap (Real.exp (-L)) L := by
  rw [show henckyStrainMap = fun x ↦ 1 - Real.exp (-x) from funext henckyStrainMap_def]
  have hd := (hasDerivAt_neg L).exp.const_sub 1
  convert hd using 1
  ring

/-- Pointwise derivative formula `R_L'(L) = e^{-L}`. -/
lemma deriv_henckyStrainMap (L : ℝ) : deriv henckyStrainMap L = Real.exp (-L) :=
  (hasDerivAt_henckyStrainMap L).deriv

/-- Image of `\mathbb{R}` under `R_L(L) = 1 - e^{-L}` is `(-\infty, 1)`. -/
theorem image_henckyStrainMap : henckyStrainMap '' univ = Iio 1 := by
  ext y
  simp only [mem_image, mem_univ, true_and, mem_Iio, henckyStrainMap_def]
  constructor
  · rintro ⟨L, rfl⟩
    linarith [Real.exp_pos (-L)]
  · intro hy
    refine ⟨-Real.log (1 - y), ?_⟩
    rw [neg_neg, Real.exp_log (sub_pos.mpr hy)]
    ring

/-- The closed-form map `R_L(L) = 1 - e^{-L}` coincides with `canonicalStrainMap` for the
Hencky strain measure on all of `\mathbb{R}`. -/
theorem henckyStrainMap_eq_canonicalStrainMap (L : ℝ) :
    henckyStrainMap L = canonicalStrainMap henckyNormalizedStrain L := by
  have hdiff : DifferentiableOn ℝ henckyStrainMap henckyNormalizedStrain.range :=
    fun x _ ↦ (hasDerivAt_henckyStrainMap x).differentiableAt.differentiableWithinAt
  have h0 : henckyStrainMap 0 = 0 := by simp [henckyStrainMap_def]
  have hd0 : deriv henckyStrainMap 0 = 1 := by rw [deriv_henckyStrainMap]; simp
  have hode : ∀ x ∈ henckyNormalizedStrain.range,
      deriv henckyStrainMap x * (henckyNormalizedStrain.inv x - 1) = henckyStrainMap x := by
    intro x _
    rw [deriv_henckyStrainMap, henckyNormalizedStrain_inv, henckyStrainMap_def]
    calc Real.exp (-x) * (Real.exp x - 1)
        = Real.exp (-x) * Real.exp x - Real.exp (-x) := by ring
      _ = 1 - Real.exp (-x) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  exact canonicalStrainMap_eq_of_ode henckyNormalizedStrain hdiff h0 hd0 hode L
    (by simp [henckyNormalizedStrain_range])

/-- The explicit lower-order Hencky energy `\mathscr{U}_L` equals the weighted pullback energy
of the quartic potential `\mathscr{V}`. -/
theorem henckyLowerEnergy_eq_pullback (μ a b L : ℝ) :
    henckyLowerEnergy μ a b L =
      pullbackEnergy henckyNormalizedStrain (quarticPotential μ a b) L := by
  have hfun : canonicalStrainMap henckyNormalizedStrain = henckyStrainMap :=
    funext fun x ↦ (henckyStrainMap_eq_canonicalStrainMap x).symm
  rw [pullbackEnergy_def, hfun, deriv_henckyStrainMap, henckyLowerEnergy_def, henckyStrainMap_def]
  have hexp : (Real.exp (-L)) ^ 2 = (Real.exp (2 * L))⁻¹ := by
    rw [sq, ← Real.exp_add, ← Real.exp_neg]
    congr 1; ring
  rw [hexp, div_inv_eq_mul, mul_comm]

/-- Explicit stretch formula for the lower-order Hencky energy: for `F > 0`,
`\mathscr{U}_L(\log F) = \frac{\mu}{2}(F - 1)^2 - \frac{a}{3}\frac{(F - 1)^3}{F}
  + \frac{b}{4}\frac{(F - 1)^4}{F^2}`. -/
theorem henckyLowerEnergy_log_eq (μ a b : ℝ) {F : ℝ} (hF : 0 < F) :
    henckyLowerEnergy μ a b (Real.log F) =
      μ / 2 * (F - 1) ^ 2 - a / 3 * (F - 1) ^ 3 / F + b / 4 * (F - 1) ^ 4 / F ^ 2 := by
  rw [henckyLowerEnergy_def, quarticPotential_def]
  have h1 : Real.exp (2 * Real.log F) = F ^ 2 := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hF, Real.rpow_two]
  have h2 : Real.exp (-Real.log F) = F⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hF]
  rw [h1, h2]
  field_simp [hF.ne']

/-- Smoothness (`C^\infty`) of the lower-order Hencky energy `\mathscr{U}_L` on `\mathbb{R}`. -/
theorem henckyLowerEnergy_contDiff (μ a b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (henckyLowerEnergy μ a b) := by
  rw [show henckyLowerEnergy μ a b =
      fun L ↦ Real.exp (2 * L) * quarticPotential μ a b (1 - Real.exp (-L)) from
    funext (henckyLowerEnergy_def μ a b)]
  have hq : ContDiff ℝ (⊤ : ℕ∞) (quarticPotential μ a b) := (quarticPotential_reference μ a b).2.2.2
  have hexp1 : ContDiff ℝ (⊤ : ℕ∞) (fun L : ℝ ↦ Real.exp (2 * L)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have harg : ContDiff ℝ (⊤ : ℕ∞) (fun L : ℝ ↦ 1 - Real.exp (-L)) :=
    contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)
  exact hexp1.mul (hq.comp harg)

/-- Reference-state normalization of `\mathscr{U}_L`: `\mathscr{U}_L(0) = 0`,
`\mathscr{U}_L'(0) = 0`, and `\mathscr{U}_L''(0) = \mu`. -/
theorem henckyLowerEnergy_reference (μ a b : ℝ) :
    henckyLowerEnergy μ a b 0 = 0 ∧
    deriv (henckyLowerEnergy μ a b) 0 = 0 ∧
    iteratedDeriv 2 (henckyLowerEnergy μ a b) 0 = μ := by
  have hfun : henckyLowerEnergy μ a b =
      pullbackEnergy henckyNormalizedStrain (quarticPotential μ a b) :=
    funext (henckyLowerEnergy_eq_pullback μ a b)
  rw [hfun]
  obtain ⟨hV0, hV'0, hV''0, hV_cd⟩ := quarticPotential_reference μ a b
  have href := pullbackEnergy_reference_state henckyNormalizedStrain
    ((hV_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) hV0 hV'0
  rwa [hV''0] at href

private lemma isBigO_exp_taylor_five (c : ℝ) :
    (fun L : ℝ ↦ Real.exp (c * L) -
      (1 + c * L + c ^ 2 / 2 * L ^ 2 + c ^ 3 / 6 * L ^ 3 + c ^ 4 / 24 * L ^ 4)) =O[𝓝 0]
      (fun L : ℝ ↦ L ^ 5) := by
  have hcd : ContDiffAt ℝ (5 : ℕ) (fun L : ℝ ↦ Real.exp (c * L)) 0 :=
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).of_le
      (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have hiter : ∀ k : ℕ, iteratedDeriv k (fun L : ℝ ↦ Real.exp (c * L)) =
      fun L ↦ c ^ k * Real.exp (c * L) := by
    intro k
    induction k with
    | zero => ext L; simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      ext L
      have hd : HasDerivAt (fun x : ℝ ↦ c ^ k * Real.exp (c * x))
          (c ^ k * (Real.exp (c * L) * c)) L := by
        convert (((hasDerivAt_id' L).const_mul c).exp).const_mul (c ^ k) using 1
        ring
      rw [hd.deriv]; ring
  refine (isBigO_taylor_sub_of_contDiffAt (n := 4) hcd).congr'
    (Eventually.of_forall fun L ↦ ?_) (Eventually.of_forall fun L ↦ by simp)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hiter, mul_zero, Real.exp_zero, mul_one, Nat.factorial, Nat.cast_one, Nat.cast_mul, sub_zero]
  norm_num

private lemma isBigO_pow_ge_five {k : ℕ} (hk : 5 ≤ k) :
    (fun L : ℝ ↦ L ^ k) =O[𝓝 0] (fun L : ℝ ↦ L ^ 5) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with L hL
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hL
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, one_mul]
  exact pow_le_pow_of_le_one (abs_nonneg L) hL.le hk

/-- Fourth-order Taylor expansion of `\mathscr{U}_L(L)` around the natural state `L = 0`:
`\mathscr{U}_L(L) = \frac{\mu}{2} L^2 + (\frac{\mu}{2} - \frac{a}{3}) L^3
  + (\frac{7\mu}{24} - \frac{a}{6} + \frac{b}{4}) L^4 + O(L^5)` as `L \to 0`. -/
theorem henckyLowerEnergy_taylor (μ a b : ℝ) :
    (fun L : ℝ ↦ henckyLowerEnergy μ a b L -
      (μ / 2 * L ^ 2 + (μ / 2 - a / 3) * L ^ 3 +
        (7 * μ / 24 - a / 6 + b / 4) * L ^ 4)) =O[𝓝 0] (fun L : ℝ ↦ L ^ 5) := by
  have hexp_expand : ∀ L : ℝ, henckyLowerEnergy μ a b L =
      (μ / 2 - a / 3 + b / 4) * Real.exp (2 * L) +
      (-μ + a - b) * Real.exp L +
      (μ / 2 - a + 3 * b / 2) * 1 +
      (a / 3 - b) * Real.exp (-L) +
      (b / 4) * Real.exp (-2 * L) := fun L ↦ by
    rw [henckyLowerEnergy_def, quarticPotential_def]
    have e1 : Real.exp (2 * L) * Real.exp (-L) = Real.exp L := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (2 * L) * (Real.exp (-L)) ^ 2 = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, show 2 * L + (-L + -L) = 0 by ring, Real.exp_zero]
    have e3 : Real.exp (2 * L) * (Real.exp (-L)) ^ 3 = Real.exp (-L) := by
      rw [pow_succ, ← mul_assoc, e2, one_mul]
    have e4 : Real.exp (2 * L) * (Real.exp (-L)) ^ 4 = Real.exp (-2 * L) := by
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, ← mul_assoc, e2, one_mul, sq, ← Real.exp_add]
      congr 1; ring
    linear_combination
      (μ - 2 * a + 3 * b) / 2 * e2 + (-μ + a - b) * e1 + (a / 3 - b) * e3 + b / 4 * e4
  have h2 := (isBigO_exp_taylor_five 2).const_mul_left (μ / 2 - a / 3 + b / 4)
  have h1 := (isBigO_exp_taylor_five 1).const_mul_left (-μ + a - b)
  have hm1 := (isBigO_exp_taylor_five (-1)).const_mul_left (a / 3 - b)
  have hm2 := (isBigO_exp_taylor_five (-2)).const_mul_left (b / 4)
  refine (((h2.add h1).add hm1).add hm2).congr' (Eventually.of_forall fun L ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [hexp_expand L, one_mul, neg_one_mul]
  ring

/-- Collapse asymptotics of the lower-order Hencky energy as `F \to 0^+`:
`\mathscr{U}_L(\log F) = \frac{b}{4 F^2} + O(F^{-1})`. -/
theorem henckyLowerEnergy_asymptotics_collapse (μ a b : ℝ) :
    (fun F : ℝ ↦ henckyLowerEnergy μ a b (Real.log F) - b / (4 * F ^ 2)) =O[𝓝[>] 0]
      (fun F : ℝ ↦ F⁻¹) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨|μ / 2 - a / 3 + b / 4| + |-μ + a - b| + |μ / 2 - a + 3 * b / 2| + |a / 3 - b|, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with F hF
  rw [henckyLowerEnergy_log_eq μ a b hF.1, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hF.1)]
  have hrew : μ / 2 * (F - 1) ^ 2 - a / 3 * (F - 1) ^ 3 / F + b / 4 * (F - 1) ^ 4 / F ^ 2 -
      b / (4 * F ^ 2) =
      ((μ / 2 - a / 3 + b / 4) * F ^ 3 + (-μ + a - b) * F ^ 2 +
        (μ / 2 - a + 3 * b / 2) * F + (a / 3 - b)) * F⁻¹ := by
    field_simp [hF.1.ne']; ring
  rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hF.1)]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hF.1.le)
  have hF1 : |F| ≤ 1 := by rw [abs_of_pos hF.1]; exact hF.2.le
  have hF2 : |F ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg F) hF1
  have hF3 : |F ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg F) hF1
  calc |(μ / 2 - a / 3 + b / 4) * F ^ 3 + (-μ + a - b) * F ^ 2 +
          (μ / 2 - a + 3 * b / 2) * F + (a / 3 - b)|
      ≤ |(μ / 2 - a / 3 + b / 4) * F ^ 3| + |(-μ + a - b) * F ^ 2| +
          |(μ / 2 - a + 3 * b / 2) * F| + |a / 3 - b| := by
        linarith [abs_add_le ((μ / 2 - a / 3 + b / 4) * F ^ 3 + (-μ + a - b) * F ^ 2 +
            (μ / 2 - a + 3 * b / 2) * F) (a / 3 - b),
          abs_add_le ((μ / 2 - a / 3 + b / 4) * F ^ 3 + (-μ + a - b) * F ^ 2)
            ((μ / 2 - a + 3 * b / 2) * F),
          abs_add_le ((μ / 2 - a / 3 + b / 4) * F ^ 3) ((-μ + a - b) * F ^ 2)]
    _ = |μ / 2 - a / 3 + b / 4| * |F ^ 3| + |-μ + a - b| * |F ^ 2| +
          |μ / 2 - a + 3 * b / 2| * |F| + |a / 3 - b| := by
        simp only [abs_mul]
    _ ≤ |μ / 2 - a / 3 + b / 4| * 1 + |-μ + a - b| * 1 +
          |μ / 2 - a + 3 * b / 2| * 1 + |a / 3 - b| := by gcongr
    _ = |μ / 2 - a / 3 + b / 4| + |-μ + a - b| + |μ / 2 - a + 3 * b / 2| + |a / 3 - b| := by
        ring

/-- Extension asymptotics of the lower-order Hencky energy as `F \to +\infty`:
`\mathscr{U}_L(\log F) = \mathscr{V}(1) F^2 + O(F)`. -/
theorem henckyLowerEnergy_asymptotics_extension (μ a b : ℝ) :
    (fun F : ℝ ↦ henckyLowerEnergy μ a b (Real.log F) -
      quarticPotential μ a b 1 * F ^ 2) =O[atTop] (fun F : ℝ ↦ F) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨|-μ + a - b| + |μ / 2 - a + 3 * b / 2| + |a / 3 - b| + |b / 4|, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with F hF
  have hF_pos : 0 < F := lt_of_lt_of_le zero_lt_one hF
  rw [henckyLowerEnergy_log_eq μ a b hF_pos, quarticPotential_def, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hF_pos]
  have hrew : μ / 2 * (F - 1) ^ 2 - a / 3 * (F - 1) ^ 3 / F + b / 4 * (F - 1) ^ 4 / F ^ 2 -
      (μ / 2 * 1 ^ 2 - a / 3 * 1 ^ 3 + b / 4 * 1 ^ 4) * F ^ 2 =
      ((-μ + a - b) + (μ / 2 - a + 3 * b / 2) * F⁻¹ +
        (a / 3 - b) * (F⁻¹) ^ 2 + (b / 4) * (F⁻¹) ^ 3) * F := by
    field_simp [hF_pos.ne']; ring
  rw [hrew, abs_mul, abs_of_pos hF_pos]
  refine mul_le_mul_of_nonneg_right ?_ hF_pos.le
  have hi1 : |F⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr hF_pos)]; exact inv_le_one_of_one_le₀ hF
  have hi2 : |(F⁻¹) ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hi1
  have hi3 : |(F⁻¹) ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hi1
  calc |(-μ + a - b) + (μ / 2 - a + 3 * b / 2) * F⁻¹ +
          (a / 3 - b) * (F⁻¹) ^ 2 + b / 4 * (F⁻¹) ^ 3|
      ≤ |-μ + a - b| + |(μ / 2 - a + 3 * b / 2) * F⁻¹| +
          |(a / 3 - b) * (F⁻¹) ^ 2| + |b / 4 * (F⁻¹) ^ 3| := by
        linarith [abs_add_le ((-μ + a - b) + (μ / 2 - a + 3 * b / 2) * F⁻¹ +
            (a / 3 - b) * (F⁻¹) ^ 2) (b / 4 * (F⁻¹) ^ 3),
          abs_add_le ((-μ + a - b) + (μ / 2 - a + 3 * b / 2) * F⁻¹) ((a / 3 - b) * (F⁻¹) ^ 2),
          abs_add_le (-μ + a - b) ((μ / 2 - a + 3 * b / 2) * F⁻¹)]
    _ = |-μ + a - b| + |μ / 2 - a + 3 * b / 2| * |F⁻¹| +
          |a / 3 - b| * |(F⁻¹) ^ 2| + |b / 4| * |(F⁻¹) ^ 3| := by
        simp only [abs_mul]
    _ ≤ |-μ + a - b| + |μ / 2 - a + 3 * b / 2| * 1 +
          |a / 3 - b| * 1 + |b / 4| * 1 := by gcongr
    _ = |-μ + a - b| + |μ / 2 - a + 3 * b / 2| + |a / 3 - b| + |b / 4| := by ring

private lemma quarticPotential_pos_of_ne_zero {μ a b r : ℝ}
    (hb : 0 < b) (hpos : 2 * a ^ 2 < 9 * b * μ) (hr : r ≠ 0) :
    0 < quarticPotential μ a b r := by
  have hfac : quarticPotential μ a b r = r ^ 2 * (μ / 2 - a / 3 * r + b / 4 * r ^ 2) := by
    rw [quarticPotential_def]; ring
  have hmin := (quarticPotential_quadratic_min (μ := μ) (a := a) hb).1 r
  have h9b : (0 : ℝ) < 9 * b := by positivity
  have hq : 0 < μ / 2 - a ^ 2 / (9 * b) := by rw [sub_pos, div_lt_iff₀ h9b]; linarith
  rw [hfac]
  exact mul_pos (sq_pos_of_ne_zero hr) (lt_of_lt_of_le hq hmin)

/-- Physical admissibility of the complete Hencky stored-energy density `\Psi_L`: under
`\kappa_L > 0`, `b > 0`, and `2 a^2 < 9 b \mu`, `\Psi_L(F, H) \ge 0` for all `F > 0` and
`H \in \mathbb{R}`, and `\Psi_L(F, H) = 0` if and only if `(F, H) = (1, 0)`. -/
theorem henckyStoredEnergy_physical_properties {κL μ a b F H : ℝ}
    (hκL : 0 < κL) (hb : 0 < b) (hpos : 2 * a ^ 2 < 9 * b * μ) (hF : 0 < F) :
    0 ≤ henckyStoredEnergy κL μ a b F H ∧
    (henckyStoredEnergy κL μ a b F H = 0 ↔ F = 1 ∧ H = 0) := by
  have hspec := (matchedEnergy_specializations κL (henckyLowerEnergy μ a b) hF H).2.2
  rw [henckyStoredEnergy_def, hspec]
  have hgrad_nn : 0 ≤ κL / (2 * F ^ 2) * H ^ 2 := by positivity
  have hlow_nn : 0 ≤ henckyLowerEnergy μ a b (Real.log F) := by
    rw [henckyLowerEnergy_def]
    by_cases h1 : 1 - Real.exp (-Real.log F) = 0
    · rw [h1, quarticPotential_def]; simp
    · exact mul_nonneg (Real.exp_pos _).le (quarticPotential_pos_of_ne_zero hb hpos h1).le
  refine ⟨add_nonneg hgrad_nn hlow_nn, ?_⟩
  constructor
  · intro hzero
    have hgrad0 : κL / (2 * F ^ 2) * H ^ 2 = 0 := by linarith
    have hlow0 : henckyLowerEnergy μ a b (Real.log F) = 0 := by linarith
    have hH : H = 0 := by
      have hcoef : κL / (2 * F ^ 2) ≠ 0 := (div_pos hκL (by positivity)).ne'
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hgrad0).resolve_left hcoef)
    have hF1 : F = 1 := by
      rw [henckyLowerEnergy_def] at hlow0
      have hq0 : quarticPotential μ a b (1 - Real.exp (-Real.log F)) = 0 :=
        (mul_eq_zero.mp hlow0).resolve_left (Real.exp_pos _).ne'
      have hr0 : 1 - Real.exp (-Real.log F) = 0 := by
        by_contra hne
        exact (quarticPotential_pos_of_ne_zero hb hpos hne).ne' hq0
      rw [Real.exp_neg, Real.exp_log hF] at hr0
      have hinv : F⁻¹ = 1 := by linarith
      exact inv_eq_one.mp hinv
    exact ⟨hF1, hH⟩
  · rintro ⟨rfl, rfl⟩
    simp [henckyLowerEnergy_def, quarticPotential_def]

/-! ### Weighted `H^1(\mathbb{R})` Norm and Sharp Sobolev Inequality via `TauCeti.W1p` -/

/-- Weighted `H^1(\mathbb{R})` squared norm
`\|f\|_{H^1}^2 = \int_{\mathbb{R}} (\ell^2 (f'(X))^2 + f(X)^2)\,dX` for a fixed length scale
`\ell > 0`. -/
noncomputable def weightedH1Sq (ℓ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ X : ℝ, (ℓ ^ 2 * (deriv f X) ^ 2 + (f X) ^ 2)

lemma weightedH1Sq_def (ℓ : ℝ) (f : ℝ → ℝ) :
    weightedH1Sq ℓ f = ∫ X : ℝ, (ℓ ^ 2 * (deriv f X) ^ 2 + (f X) ^ 2) := by
  rfl

/-- Canonical bridge between the weighted `H^1(\mathbb{R})` norm with length scale `\ell > 0`
and the canonical Hilbert Sobolev carrier `TauCeti.W1p volume (⊤ : Opens ℝ) 2` via spatial
rescaling `y \mapsto f(\ell y)`. -/
theorem weightedH1Sq_eq_w1p_norm_sq {ℓ : ℝ} (hℓ : 0 < ℓ) {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ (1 : ℕ) f)
    (hf_int : Integrable (fun X : ℝ ↦ ℓ ^ 2 * (deriv f X) ^ 2 + (f X) ^ 2) volume) :
    ∃ u : TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2,
      (∀ y : ℝ, TauCeti.W1p.realLineEval u y = f (ℓ * y)) ∧
      ‖u‖ ^ 2 = ℓ⁻¹ * weightedH1Sq ℓ f := by
  have hf_cont : Continuous f := hf_cd.continuous
  have hf'_cont : Continuous (deriv f) := hf_cd.continuous_deriv (by norm_num)
  have hf_sq_int : Integrable (fun X : ℝ ↦ (f X) ^ 2) volume := by
    refine hf_int.mono' (hf_cont.pow 2).aestronglyMeasurable (Eventually.of_forall fun X ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    linarith [show 0 ≤ ℓ ^ 2 * (deriv f X) ^ 2 by positivity]
  have hℓf'_sq_int : Integrable (fun X : ℝ ↦ ℓ ^ 2 * (deriv f X) ^ 2) volume := by
    refine hf_int.mono' ((continuous_const.mul (hf'_cont.pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun X ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith [sq_nonneg (f X)]
  have hf'_sq_int : Integrable (fun X : ℝ ↦ (deriv f X) ^ 2) volume := by
    have hm := hℓf'_sq_int.const_mul (ℓ ^ 2)⁻¹
    refine hm.congr (Eventually.of_forall fun X ↦ ?_)
    field_simp [hℓ.ne']
  have hf_lp : MemLp f 2 volume :=
    (memLp_two_iff_integrable_sq hf_cont.aestronglyMeasurable).mpr hf_sq_int
  have hf'_lp : MemLp (deriv f) 2 volume :=
    (memLp_two_iff_integrable_sq hf'_cont.aestronglyMeasurable).mpr hf'_sq_int
  let g : ℝ → ℝ := fun y ↦ f (ℓ * y)
  let dg : ℝ → ℝ := fun y ↦ ℓ * deriv f (ℓ * y)
  have hg_cont : Continuous g := hf_cont.comp (continuous_const.mul continuous_id)
  have hdg_cont : Continuous dg :=
    continuous_const.mul (hf'_cont.comp (continuous_const.mul continuous_id))
  have hg_sq_int : Integrable (fun y : ℝ ↦ (g y) ^ 2) volume :=
    (integrable_comp_mul_left_iff (fun X : ℝ ↦ (f X) ^ 2) hℓ.ne').mpr hf_sq_int
  have hdg_sq_int : Integrable (fun y : ℝ ↦ (dg y) ^ 2) volume := by
    have hcomp := (integrable_comp_mul_left_iff (fun X : ℝ ↦ ℓ ^ 2 * (deriv f X) ^ 2) hℓ.ne').mpr
      hℓf'_sq_int
    refine hcomp.congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only [dg]
    ring
  have hg_lp : MemLp g 2 volume :=
    (memLp_two_iff_integrable_sq hg_cont.aestronglyMeasurable).mpr hg_sq_int
  have hdg_lp : MemLp dg 2 volume :=
    (memLp_two_iff_integrable_sq hdg_cont.aestronglyMeasurable).mpr hdg_sq_int
  have hftc : ∀ a b : ℝ, a ≤ b → g b - g a = ∫ t in a..b, dg t := by
    intro a b _
    have hderiv : ∀ t ∈ uIcc a b, HasDerivAt g (dg t) t := fun t _ ↦ by
      have hf_at : HasDerivAt f (deriv f (ℓ * t)) (ℓ * t) :=
        (hf_cd.differentiable (by norm_num) (ℓ * t)).hasDerivAt
      have hlin : HasDerivAt (fun y : ℝ ↦ ℓ * y) ℓ t := by
        simpa using (hasDerivAt_id' t).const_mul ℓ
      exact (hf_at.comp t hlin).congr_deriv (mul_comm _ _)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hdg_cont.intervalIntegrable a b)).symm
  let u : TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2 :=
    TauCeti.W1p.ofRealLineFTC hg_cont hg_lp hdg_lp hftc
  refine ⟨u, fun y ↦ TauCeti.W1p.realLineEval_ofRealLineFTC hg_cont hg_lp hdg_lp hftc y, ?_⟩
  have hval_sq : ‖TauCeti.h1ValueL u‖ ^ 2 = ℓ⁻¹ * ∫ X : ℝ, (f X) ^ 2 := by
    have h1 := (MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (TauCeti.h1ValueL u)).symm
    have h2 : ∫ y : ℝ, ‖TauCeti.h1ValueL u y‖ ^ 2 = ∫ y : ℝ, (g y) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.h1ValueL_ofRealLineFTC_ae hg_cont hg_lp hdg_lp hftc]
        with y hy
      rw [hy, Real.norm_eq_abs, sq_abs]
    have h3 : ∫ y : ℝ, (g y) ^ 2 = ℓ⁻¹ * ∫ X : ℝ, (f X) ^ 2 := by
      simpa only [g, smul_eq_mul, abs_of_pos (inv_pos.mpr hℓ)] using
        MeasureTheory.Measure.integral_comp_mul_left (fun X : ℝ ↦ (f X) ^ 2) ℓ
    rw [h1, h2, h3]
  have hderiv_sq : ‖TauCeti.h1DerivL u‖ ^ 2 =
      ℓ⁻¹ * ∫ X : ℝ, ℓ ^ 2 * (deriv f X) ^ 2 := by
    have h1 := (MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (TauCeti.h1DerivL u)).symm
    have h2 : ∫ y : ℝ, ‖TauCeti.h1DerivL u y‖ ^ 2 = ∫ y : ℝ, (dg y) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.h1DerivL_ofRealLineFTC_ae hg_cont hg_lp hdg_lp hftc]
        with y hy
      rw [hy, Real.norm_eq_abs, sq_abs]
    have h3 : ∫ y : ℝ, (dg y) ^ 2 = ∫ y : ℝ, ℓ ^ 2 * (deriv f (ℓ * y)) ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only [dg]; ring)
    have h4 : ∫ y : ℝ, ℓ ^ 2 * (deriv f (ℓ * y)) ^ 2 =
        ℓ⁻¹ * ∫ X : ℝ, ℓ ^ 2 * (deriv f X) ^ 2 := by
      simpa only [smul_eq_mul, abs_of_pos (inv_pos.mpr hℓ)] using
        MeasureTheory.Measure.integral_comp_mul_left (fun X : ℝ ↦ ℓ ^ 2 * (deriv f X) ^ 2) ℓ
    rw [h1, h2, h3, h4]
  rw [TauCeti.norm_sq_h1_eq u, hval_sq, hderiv_sq, ← mul_add, add_comm,
    ← integral_add hℓf'_sq_int hf_sq_int, weightedH1Sq_def]

/-- Sharp weighted `1`-dimensional Sobolev inequality:
`(f X)^2 \le \frac{1}{2\ell} \|f\|_{H^1}^2` for every `f \in C^1(\mathbb{R})` with finite
weighted `H^1` norm. -/
theorem weighted_sobolev_linfty_le_h1 {ℓ : ℝ} (hℓ : 0 < ℓ) {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ (1 : ℕ) f)
    (hf_int : Integrable (fun X : ℝ ↦ ℓ ^ 2 * (deriv f X) ^ 2 + (f X) ^ 2) volume)
    (X : ℝ) :
    (f X) ^ 2 ≤ (2 * ℓ)⁻¹ * weightedH1Sq ℓ f := by
  obtain ⟨u, hu_eval, hu_norm⟩ := weightedH1Sq_eq_w1p_norm_sq hℓ hf_cd hf_int
  have hpt : f X = TauCeti.W1p.realLineEval u (ℓ⁻¹ * X) := by
    rw [hu_eval, mul_inv_cancel_left₀ hℓ.ne']
  have hagmon := TauCeti.W1p.abs_realLineEval_le_inv_sqrt_two_mul_norm u (ℓ⁻¹ * X)
  rw [← hpt] at hagmon
  have hsq : |f X| ^ 2 ≤ ((Real.sqrt 2)⁻¹ * ‖u‖) ^ 2 := by
    nlinarith [abs_nonneg (f X), show 0 ≤ (Real.sqrt 2)⁻¹ * ‖u‖ by positivity]
  rw [sq_abs, mul_pow, inv_pow, Real.sq_sqrt (by norm_num), hu_norm] at hsq
  calc (f X) ^ 2 ≤ 2⁻¹ * (ℓ⁻¹ * weightedH1Sq ℓ f) := hsq
    _ = (2 * ℓ)⁻¹ * weightedH1Sq ℓ f := by field_simp [hℓ.ne']

/-! ### Proposition 2 & Appendix B: Coercivity, Energy Conservation, and Stretch Bounds -/

/-- Global quadratic lower bound for the Hencky lower-order energy `\mathscr{U}_L`:
under `b > 0` and `2 a^2 < 9 b \mu`, there exists `c > 0` such that
`\frac{c}{2} L^2 \le \mathscr{U}_L(L)` for all `L \in \mathbb{R}`. -/
theorem henckyLowerEnergy_ge_quad {μ a b : ℝ} (hb : 0 < b) (hpos : 2 * a ^ 2 < 9 * b * μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, c / 2 * L ^ 2 ≤ henckyLowerEnergy μ a b L := by
  set q₀ : ℝ := μ / 2 - a ^ 2 / (9 * b)
  have h9b : (0 : ℝ) < 9 * b := by positivity
  have hq₀ : 0 < q₀ := by
    dsimp only [q₀]
    rw [sub_pos, div_lt_iff₀ h9b]
    linarith
  set T₀ : ℝ := max 1 (4 * |a| / (3 * b))
  have hT₀_ge_one : 1 ≤ T₀ := le_max_left _ _
  have hT₀_ge_a : 4 * |a| / (3 * b) ≤ T₀ := le_max_right _ _
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one hT₀_ge_one
  have he1_sub : 0 < 1 - Real.exp (-1) := by
    have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  let c : ℝ := min (2 * q₀) (min (2 * q₀ * Real.exp (-2))
    (min (2 * (1 - Real.exp (-1)) ^ 2 * q₀ / T₀ ^ 2) ((1 - Real.exp (-1)) ^ 2 * b / 8)))
  have hc_pos : 0 < c := by
    have h1 : 0 < 2 * q₀ := by positivity
    have h2 : 0 < 2 * q₀ * Real.exp (-2) := by positivity
    have h3 : 0 < 2 * (1 - Real.exp (-1)) ^ 2 * q₀ / T₀ ^ 2 := by positivity
    have h4 : 0 < (1 - Real.exp (-1)) ^ 2 * b / 8 := by positivity
    exact lt_min h1 (lt_min h2 (lt_min h3 h4))
  have hc1 : c / 2 ≤ q₀ := by
    have := min_le_left (2 * q₀) (min (2 * q₀ * Real.exp (-2))
      (min (2 * (1 - Real.exp (-1)) ^ 2 * q₀ / T₀ ^ 2) ((1 - Real.exp (-1)) ^ 2 * b / 8)))
    linarith
  have hc2 : c / 2 ≤ q₀ * Real.exp (-2) := by
    have h : c ≤ min (2 * q₀ * Real.exp (-2))
        (min (2 * (1 - Real.exp (-1)) ^ 2 * q₀ / T₀ ^ 2) ((1 - Real.exp (-1)) ^ 2 * b / 8)) :=
      min_le_right _ _
    have h' := h.trans (min_le_left _ _)
    linarith
  have hc3 : c / 2 ≤ (1 - Real.exp (-1)) ^ 2 * q₀ / T₀ ^ 2 := by
    have h1 : c ≤ min (2 * q₀ * Real.exp (-2))
        (min (2 * (1 - Real.exp (-1)) ^ 2 * q₀ / T₀ ^ 2) ((1 - Real.exp (-1)) ^ 2 * b / 8)) :=
      min_le_right _ _
    have h2 := h1.trans (min_le_right _ _)
    have h3 := h2.trans (min_le_left _ _)
    linarith [show 2 * (1 - Real.exp (-1)) ^ 2 * q₀ / T₀ ^ 2 =
      2 * ((1 - Real.exp (-1)) ^ 2 * q₀ / T₀ ^ 2) by ring]
  have hc4 : c / 2 ≤ (1 - Real.exp (-1)) ^ 2 * b / 16 := by
    have h1 : c ≤ min (2 * q₀ * Real.exp (-2))
        (min (2 * (1 - Real.exp (-1)) ^ 2 * q₀ / T₀ ^ 2) ((1 - Real.exp (-1)) ^ 2 * b / 8)) :=
      min_le_right _ _
    have h2 := h1.trans (min_le_right _ _)
    have h3 := h2.trans (min_le_right _ _)
    linarith [show (1 - Real.exp (-1)) ^ 2 * b / 8 =
      2 * ((1 - Real.exp (-1)) ^ 2 * b / 16) by ring]
  have hfac : ∀ L : ℝ, henckyLowerEnergy μ a b L =
      (Real.exp L - 1) ^ 2 *
        (μ / 2 - a / 3 * (1 - Real.exp (-L)) + b / 4 * (1 - Real.exp (-L)) ^ 2) := fun L ↦ by
    rw [henckyLowerEnergy_def, quarticPotential_def]
    have hexp : Real.exp (2 * L) = (Real.exp L) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have he2 : Real.exp L * (1 - Real.exp (-L)) = Real.exp L - 1 := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc Real.exp (2 * L) * (μ / 2 * (1 - Real.exp (-L)) ^ 2 -
            a / 3 * (1 - Real.exp (-L)) ^ 3 + b / 4 * (1 - Real.exp (-L)) ^ 4)
        = (Real.exp L * (1 - Real.exp (-L))) ^ 2 *
            (μ / 2 - a / 3 * (1 - Real.exp (-L)) + b / 4 * (1 - Real.exp (-L)) ^ 2) := by
          rw [hexp]; ring
      _ = (Real.exp L - 1) ^ 2 *
            (μ / 2 - a / 3 * (1 - Real.exp (-L)) + b / 4 * (1 - Real.exp (-L)) ^ 2) := by
          rw [he2]
  have hq_min : ∀ r : ℝ, q₀ ≤ μ / 2 - a / 3 * r + b / 4 * r ^ 2 :=
    (quarticPotential_quadratic_min (μ := μ) (a := a) hb).1
  refine ⟨c, hc_pos, fun L ↦ ?_⟩
  rw [hfac L]
  rcases le_or_gt 0 L with hL_nn | hL_neg
  · have hlin : L ≤ Real.exp L - 1 := by linarith [Real.add_one_le_exp L]
    have hsq : L ^ 2 ≤ (Real.exp L - 1) ^ 2 := by nlinarith
    have hq := hq_min (1 - Real.exp (-L))
    calc c / 2 * L ^ 2 ≤ q₀ * L ^ 2 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg L)
      _ ≤ (Real.exp L - 1) ^ 2 * q₀ := by nlinarith
      _ ≤ (Real.exp L - 1) ^ 2 *
            (μ / 2 - a / 3 * (1 - Real.exp (-L)) + b / 4 * (1 - Real.exp (-L)) ^ 2) :=
          mul_le_mul_of_nonneg_left hq (sq_nonneg _)
  · rcases le_or_gt (-1) L with hL_ge_m1 | hL_lt_m1
    · have hexp_ge : Real.exp (-2) ≤ Real.exp (2 * L) := Real.exp_le_exp.mpr (by linarith)
      have ht_le : -L ≤ Real.exp (-L) - 1 := by linarith [Real.add_one_le_exp (-L)]
      have ht_sq : L ^ 2 ≤ (Real.exp (-L) - 1) ^ 2 := by
        have ht_nn : 0 ≤ -L := by linarith
        nlinarith
      have hfactor_eq : (Real.exp L - 1) ^ 2 = Real.exp (2 * L) * (Real.exp (-L) - 1) ^ 2 := by
        have hmul : Real.exp L * (Real.exp (-L) - 1) = 1 - Real.exp L := by
          rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hexp : Real.exp (2 * L) = (Real.exp L) ^ 2 := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        calc (Real.exp L - 1) ^ 2 = (1 - Real.exp L) ^ 2 := by ring
          _ = (Real.exp L * (Real.exp (-L) - 1)) ^ 2 := by rw [hmul]
          _ = Real.exp (2 * L) * (Real.exp (-L) - 1) ^ 2 := by rw [hexp]; ring
      have hpre : Real.exp (-2) * L ^ 2 ≤ (Real.exp L - 1) ^ 2 := by
        rw [hfactor_eq]
        exact mul_le_mul hexp_ge ht_sq (sq_nonneg L) (Real.exp_pos _).le
      have hq := hq_min (1 - Real.exp (-L))
      calc c / 2 * L ^ 2 ≤ (q₀ * Real.exp (-2)) * L ^ 2 :=
            mul_le_mul_of_nonneg_right hc2 (sq_nonneg L)
        _ = (Real.exp (-2) * L ^ 2) * q₀ := by ring
        _ ≤ (Real.exp L - 1) ^ 2 * q₀ := mul_le_mul_of_nonneg_right hpre hq₀.le
        _ ≤ (Real.exp L - 1) ^ 2 *
              (μ / 2 - a / 3 * (1 - Real.exp (-L)) + b / 4 * (1 - Real.exp (-L)) ^ 2) :=
            mul_le_mul_of_nonneg_left hq (sq_nonneg _)
    · have hexp_le : Real.exp L ≤ Real.exp (-1) := Real.exp_le_exp.mpr hL_lt_m1.le
      have hsub_ge : 1 - Real.exp (-1) ≤ 1 - Real.exp L := by linarith
      have hpre : (1 - Real.exp (-1)) ^ 2 ≤ (Real.exp L - 1) ^ 2 := by
        have h1 : (1 - Real.exp (-1)) ^ 2 ≤ (1 - Real.exp L) ^ 2 := by nlinarith
        linarith [show (Real.exp L - 1) ^ 2 = (1 - Real.exp L) ^ 2 by ring]
      rcases le_or_gt (-T₀) L with hL_ge_T₀ | hL_lt_T₀
      · have hL_sq : L ^ 2 ≤ T₀ ^ 2 := by nlinarith
        have hfrac : L ^ 2 / T₀ ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hT₀_pos)).mpr hL_sq
        have hq := hq_min (1 - Real.exp (-L))
        calc c / 2 * L ^ 2 ≤ ((1 - Real.exp (-1)) ^ 2 * q₀ / T₀ ^ 2) * L ^ 2 :=
              mul_le_mul_of_nonneg_right hc3 (sq_nonneg L)
          _ = (1 - Real.exp (-1)) ^ 2 * q₀ * (L ^ 2 / T₀ ^ 2) := by ring
          _ ≤ (1 - Real.exp (-1)) ^ 2 * q₀ * 1 :=
              mul_le_mul_of_nonneg_left hfrac (by positivity)
          _ = (1 - Real.exp (-1)) ^ 2 * q₀ := mul_one _
          _ ≤ (Real.exp L - 1) ^ 2 * q₀ := mul_le_mul_of_nonneg_right hpre hq₀.le
          _ ≤ (Real.exp L - 1) ^ 2 *
                (μ / 2 - a / 3 * (1 - Real.exp (-L)) + b / 4 * (1 - Real.exp (-L)) ^ 2) :=
              mul_le_mul_of_nonneg_left hq (sq_nonneg _)
      · have hsq_id : ∀ r : ℝ,
            μ / 2 - a / 3 * r + b / 4 * r ^ 2 = q₀ + b / 4 * (r - 2 * a / (3 * b)) ^ 2 := by
          intro r; dsimp only [q₀]; field_simp [hb.ne']; ring
        have hlin : -L ≤ Real.exp (-L) - 1 := by linarith [Real.add_one_le_exp (-L)]
        have ha_le : -(2 * |a| / (3 * b)) ≤ 2 * a / (3 * b) := by
          have h := neg_abs_le a
          have h3b : (0 : ℝ) < 3 * b := by positivity
          rw [show -(2 * |a| / (3 * b)) = (-2 * |a|) / (3 * b) by ring]
          exact div_le_div_of_nonneg_right (by linarith) h3b.le
        have h_half : -L / 2 ≤ -((1 - Real.exp (-L)) - 2 * a / (3 * b)) := by
          have h42 : 2 * (2 * |a| / (3 * b)) = 4 * |a| / (3 * b) := by ring
          have h2a : 2 * |a| / (3 * b) ≤ T₀ / 2 := by linarith [hT₀_ge_a, h42]
          linarith
        have h_sq_quad : b / 16 * L ^ 2 ≤
            μ / 2 - a / 3 * (1 - Real.exp (-L)) + b / 4 * (1 - Real.exp (-L)) ^ 2 := by
          rw [hsq_id]
          have h1 : (-L / 2) ^ 2 ≤ ((1 - Real.exp (-L)) - 2 * a / (3 * b)) ^ 2 := by
            have hnn : 0 ≤ -L / 2 := by linarith
            nlinarith
          nlinarith
        calc c / 2 * L ^ 2 ≤ ((1 - Real.exp (-1)) ^ 2 * b / 16) * L ^ 2 :=
              mul_le_mul_of_nonneg_right hc4 (sq_nonneg L)
          _ = (1 - Real.exp (-1)) ^ 2 * (b / 16 * L ^ 2) := by ring
          _ ≤ (Real.exp L - 1) ^ 2 *
                (μ / 2 - a / 3 * (1 - Real.exp (-L)) + b / 4 * (1 - Real.exp (-L)) ^ 2) :=
              mul_le_mul hpre h_sq_quad (by positivity) (sq_nonneg _)

/-- Stored-energy coercivity for the Hencky model (inequality `\eqref{eq:hencky_coercivity}`):
under `\kappa_L > 0`, `b > 0`, `2 a^2 < 9 b \mu`, and `\ell > 0`, there exists `C > 0` such that
every `C^1` positive stretch field `F` with finite stored energy satisfies
`\log F \in H^1(\mathbb{R})` and `C \|\log F\|_{H^1}^2 \le \int_{\mathbb{R}} \Psi_L(F, F_X)\,dX`.
-/
theorem hencky_stored_energy_coercivity {κL μ a b ℓ : ℝ}
    (hκL : 0 < κL) (hb : 0 < b) (hpos : 2 * a ^ 2 < 9 * b * μ) (hℓ : 0 < ℓ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ F : ℝ → ℝ, ContDiff ℝ (1 : ℕ) F → (∀ X : ℝ, 0 < F X) →
        Integrable (fun X : ℝ ↦ henckyStoredEnergy κL μ a b (F X) (deriv F X)) volume →
        Integrable (fun X : ℝ ↦
          ℓ ^ 2 * (deriv (fun x ↦ Real.log (F x)) X) ^ 2 + (Real.log (F X)) ^ 2) volume ∧
        C * weightedH1Sq ℓ (fun X ↦ Real.log (F X)) ≤
          ∫ X : ℝ, henckyStoredEnergy κL μ a b (F X) (deriv F X) := by
  obtain ⟨c, hc_pos, hc_quad⟩ := henckyLowerEnergy_ge_quad (μ := μ) (a := a) hb hpos
  let C : ℝ := min (κL * ℓ⁻¹ ^ 2) c / 2
  have hC_pos : 0 < C := by
    have h1 : 0 < κL * ℓ⁻¹ ^ 2 := by positivity
    exact half_pos (lt_min h1 hc_pos)
  have hC_κ : C * ℓ ^ 2 ≤ κL / 2 := by
    have hmin := min_le_left (κL * ℓ⁻¹ ^ 2) c
    calc C * ℓ ^ 2 = min (κL * ℓ⁻¹ ^ 2) c / 2 * ℓ ^ 2 := rfl
      _ ≤ (κL * ℓ⁻¹ ^ 2) / 2 * ℓ ^ 2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          hmin (by norm_num)) (sq_nonneg ℓ)
      _ = κL / 2 := by field_simp [hℓ.ne']
  have hC_c : C ≤ c / 2 := by
    exact div_le_div_of_nonneg_right (min_le_right (κL * ℓ⁻¹ ^ 2) c) (by norm_num)
  refine ⟨C, hC_pos, fun F hF_cd hF_pos hΨ_int ↦ ?_⟩
  let L : ℝ → ℝ := fun X ↦ Real.log (F X)
  have hL_cd : ContDiff ℝ (1 : ℕ) L :=
    contDiff_iff_contDiffAt.mpr fun X ↦
      (Real.contDiffAt_log.mpr (hF_pos X).ne').comp X hF_cd.contDiffAt
  have hL_deriv : ∀ X : ℝ, deriv L X = deriv F X / F X := fun X ↦ by
    have hd : HasDerivAt L ((F X)⁻¹ * deriv F X) X :=
      (Real.hasDerivAt_log (hF_pos X).ne').comp X
        (hF_cd.differentiable (by norm_num) X).hasDerivAt
    rw [hd.deriv, inv_mul_eq_div]
  have hΨ_eq : ∀ X : ℝ, henckyStoredEnergy κL μ a b (F X) (deriv F X) =
      κL / 2 * (deriv L X) ^ 2 + henckyLowerEnergy μ a b (L X) := fun X ↦ by
    rw [henckyStoredEnergy_def,
      (matchedEnergy_specializations κL (henckyLowerEnergy μ a b) (hF_pos X) (deriv F X)).2.2,
      hL_deriv X]
    dsimp only [L]
    field_simp [(hF_pos X).ne']
  have hpt : ∀ X : ℝ,
      C * (ℓ ^ 2 * (deriv L X) ^ 2 + (L X) ^ 2) ≤
        henckyStoredEnergy κL μ a b (F X) (deriv F X) := fun X ↦ by
    rw [hΨ_eq X]
    have h1 : C * ℓ ^ 2 * (deriv L X) ^ 2 ≤ κL / 2 * (deriv L X) ^ 2 :=
      mul_le_mul_of_nonneg_right hC_κ (sq_nonneg _)
    have h2 : C * (L X) ^ 2 ≤ henckyLowerEnergy μ a b (L X) :=
      le_trans (mul_le_mul_of_nonneg_right hC_c (sq_nonneg _)) (hc_quad (L X))
    linarith [show C * (ℓ ^ 2 * (deriv L X) ^ 2 + (L X) ^ 2) =
      C * ℓ ^ 2 * (deriv L X) ^ 2 + C * (L X) ^ 2 by ring]
  have hL_cont : Continuous L := hL_cd.continuous
  have hL'_cont : Continuous (deriv L) := hL_cd.continuous_deriv (by norm_num)
  have hC_cont : Continuous (fun X : ℝ ↦ C * (ℓ ^ 2 * (deriv L X) ^ 2 + (L X) ^ 2)) :=
    continuous_const.mul ((continuous_const.mul (hL'_cont.pow 2)).add (hL_cont.pow 2))
  have hC_int : Integrable (fun X : ℝ ↦ C * (ℓ ^ 2 * (deriv L X) ^ 2 + (L X) ^ 2)) volume := by
    refine hΨ_int.mono' hC_cont.aestronglyMeasurable (Eventually.of_forall fun X ↦ ?_)
    have hnn : 0 ≤ C * (ℓ ^ 2 * (deriv L X) ^ 2 + (L X) ^ 2) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hpt X
  have hH1_int : Integrable (fun X : ℝ ↦ ℓ ^ 2 * (deriv L X) ^ 2 + (L X) ^ 2) volume := by
    simpa [inv_mul_cancel_left₀ hC_pos.ne'] using hC_int.const_mul C⁻¹
  refine ⟨hH1_int, ?_⟩
  rw [weightedH1Sq_def, ← integral_const_mul]
  exact integral_mono hC_int hΨ_int hpt

/-- Smoothness (`C^\infty`) of the Hencky stored-energy density `\Psi_L(F, H)` at every
positive stretch `F > 0` and arbitrary stretch gradient `H \in \mathbb{R}`. -/
theorem contDiffAt_henckyStoredEnergy (κL μ a b : ℝ) {F H : ℝ} (hF : 0 < F) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ henckyStoredEnergy κL μ a b p.1 p.2) (F, H) := by
  let g : ℝ × ℝ → ℝ := fun p ↦ κL / (2 * p.1 ^ 2) * p.2 ^ 2 + henckyLowerEnergy μ a b (Real.log p.1)
  have hg : ContDiffAt ℝ (⊤ : ℕ∞) g (F, H) := by
    have hf1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ p.1) (F, H) := contDiffAt_fst
    have hf2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ p.2) (F, H) := contDiffAt_snd
    have hterm1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ κL / (2 * p.1 ^ 2) * p.2 ^ 2) (F, H) :=
      (contDiffAt_const.div (contDiffAt_const.mul (hf1.pow 2)) (by positivity)).mul (hf2.pow 2)
    have hlog : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ Real.log p.1) (F, H) :=
      ContDiffAt.comp (g := Real.log) (f := fun p : ℝ × ℝ ↦ p.1) (F, H)
        (Real.contDiffAt_log.mpr hF.ne') hf1
    have hterm2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ henckyLowerEnergy μ a b (Real.log p.1))
        (F, H) :=
      ContDiffAt.comp (g := henckyLowerEnergy μ a b) (f := fun p : ℝ × ℝ ↦ Real.log p.1)
        (F, H) ((henckyLowerEnergy_contDiff μ a b).contDiffAt (x := Real.log F)) hlog
    exact hterm1.add hterm2
  refine hg.congr_of_eventuallyEq ?_
  have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  filter_upwards [hopen.mem_nhds hF] with p hp
  rw [henckyStoredEnergy_def,
    (matchedEnergy_specializations κL (henckyLowerEnergy μ a b) hp p.2).2.2]

private lemma partialF_contDiffAt {Φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {n : ℕ}
    (hΦ : ContDiffAt ℝ (n + 1 : ℕ) Φ p) :
    ContDiffAt ℝ (n : ℕ) (partialF Φ) p := by
  have hev : partialF Φ =ᶠ[𝓝 p] fun q ↦ fderiv ℝ Φ q (1, 0) := by
    filter_upwards [hΦ.eventually (by simp)] with q hq
    rw [partialF_def]
    have h1 : HasDerivAt (fun x : ℝ ↦ (x, q.2)) (1, 0) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    exact ((hq.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.1 h1).deriv
  exact ((hΦ.fderiv_right (m := n) (by norm_cast)).clm_apply
    contDiffAt_const).congr_of_eventuallyEq hev

private lemma partialH_contDiffAt {Φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {n : ℕ}
    (hΦ : ContDiffAt ℝ (n + 1 : ℕ) Φ p) :
    ContDiffAt ℝ (n : ℕ) (partialH Φ) p := by
  have hev : partialH Φ =ᶠ[𝓝 p] fun q ↦ fderiv ℝ Φ q (0, 1) := by
    filter_upwards [hΦ.eventually (by simp)] with q hq
    rw [partialH_def]
    have h1 : HasDerivAt (fun y : ℝ ↦ (q.1, y)) (0, 1) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    exact ((hq.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.2 h1).deriv
  exact ((hΦ.fderiv_right (m := n) (by norm_cast)).clm_apply
    contDiffAt_const).congr_of_eventuallyEq hev

/-- Whole-line mechanical energy conservation on `[0, T]` for unforced classical finite-energy
solutions whose endpoint power flux `(P - M_X) V + M V_X` vanishes uniformly as `|X| \to \infty`. -/
theorem whole_line_energy_conservation_of_flux_vanish
    {ρ₀ T : ℝ} (hT : 0 ≤ T) {U : ℝ × ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_sub : Icc 0 T ⊆ s)
    (hU : ∀ X : ℝ, ∀ t ∈ s, ContDiffAt ℝ (4 : ℕ) U (X, t))
    (hΨ : ∀ X : ℝ, ∀ t ∈ s,
      ContDiffAt ℝ (3 : ℕ) Ψ (1 + partialF U (X, t), partialF (partialF U) (X, t)))
    (hdyn : ∀ t ∈ Icc 0 T, ∀ X : ℝ,
      let F : ℝ → ℝ := fun x ↦ 1 + partialF U (x, t)
      let H : ℝ → ℝ := fun x ↦ partialF (partialF U) (x, t)
      let P : ℝ → ℝ := fun x ↦ partialF Ψ (F x, H x)
      let M : ℝ → ℝ := fun x ↦ partialH Ψ (F x, H x)
      ρ₀ * partialH (partialH U) (X, t) = deriv (fun x ↦ P x - deriv M x) X)
    (hE_int : ∀ t ∈ Icc 0 T,
      Integrable (fun X : ℝ ↦ ρ₀ / 2 * (partialH U (X, t)) ^ 2 +
        Ψ (1 + partialF U (X, t), partialF (partialF U) (X, t))) volume)
    (hflux : ∀ ε > 0, ∃ R₀ : ℝ, ∀ X : ℝ, R₀ ≤ |X| → ∀ t ∈ Icc 0 T,
      let F : ℝ → ℝ := fun x ↦ 1 + partialF U (x, t)
      let H : ℝ → ℝ := fun x ↦ partialF (partialF U) (x, t)
      let P : ℝ → ℝ := fun x ↦ partialF Ψ (F x, H x)
      let M : ℝ → ℝ := fun x ↦ partialH Ψ (F x, H x)
      let V : ℝ → ℝ := fun x ↦ partialH U (x, t)
      |(P X - deriv M X) * V X + M X * deriv V X| ≤ ε) :
    ∀ t ∈ Icc 0 T,
      ∫ X : ℝ, (ρ₀ / 2 * (partialH U (X, t)) ^ 2 +
        Ψ (1 + partialF U (X, t), partialF (partialF U) (X, t))) =
      ∫ X : ℝ, (ρ₀ / 2 * (partialH U (X, 0)) ^ 2 +
        Ψ (1 + partialF U (X, 0), partialF (partialF U) (X, 0))) := by
  let energy : ℝ → ℝ → ℝ := fun t X ↦
    ρ₀ / 2 * (partialH U (X, t)) ^ 2 +
      Ψ (1 + partialF U (X, t), partialF (partialF U) (X, t))
  let flux : ℝ → ℝ → ℝ := fun X t ↦
    let F : ℝ → ℝ := fun x ↦ 1 + partialF U (x, t)
    let H : ℝ → ℝ := fun x ↦ partialF (partialF U) (x, t)
    let P : ℝ → ℝ := fun x ↦ partialF Ψ (F x, H x)
    let M : ℝ → ℝ := fun x ↦ partialH Ψ (F x, H x)
    let V : ℝ → ℝ := fun x ↦ partialH U (x, t)
    (P X - deriv M X) * V X + M X * deriv V X
  have hflux_cont : ∀ X : ℝ, ContinuousOn (fun τ : ℝ ↦ flux X τ) s := by
    intro X τ₀ hτ₀
    have hp₀ : ContDiffAt ℝ (4 : ℕ) U (X, τ₀) := hU X τ₀ hτ₀
    have hΨ₀ : ContDiffAt ℝ (3 : ℕ) Ψ
        (1 + partialF U (X, τ₀), partialF (partialF U) (X, τ₀)) := hΨ X τ₀ hτ₀
    have hF_cd : ContDiffAt ℝ (3 : ℕ) (fun p ↦ 1 + partialF U p) (X, τ₀) :=
      contDiffAt_const.add (partialF_contDiffAt (n := 3) hp₀)
    have hH_cd : ContDiffAt ℝ (2 : ℕ) (fun p ↦ partialF (partialF U) p) (X, τ₀) :=
      partialF_contDiffAt (n := 2) (partialF_contDiffAt (n := 3) hp₀)
    have hU3_cd : ContDiffAt ℝ (1 : ℕ) (fun p ↦ partialF (partialF (partialF U)) p) (X, τ₀) :=
      partialF_contDiffAt (n := 1) hH_cd
    have hV_cd : ContDiffAt ℝ (3 : ℕ) (partialH U) (X, τ₀) := partialH_contDiffAt (n := 3) hp₀
    have hVx_cd : ContDiffAt ℝ (2 : ℕ) (fun p ↦ partialF (partialH U) p) (X, τ₀) :=
      partialF_contDiffAt (n := 2) hV_cd
    have hΦ_τ : ContinuousAt
        (fun τ : ℝ ↦ (1 + partialF U (X, τ), partialF (partialF U) (X, τ))) τ₀ :=
      ContinuousAt.comp
        (g := fun p : ℝ × ℝ ↦ (1 + partialF U p, partialF (partialF U) p))
        (f := fun τ : ℝ ↦ (X, τ))
        ((hF_cd.of_le (by norm_num)).prodMk hH_cd).continuousAt
        (continuousAt_const.prodMk continuousAt_id)
    have hP_c : ContinuousAt (fun τ ↦ partialF Ψ (1 + partialF U (X, τ),
        partialF (partialF U) (X, τ))) τ₀ :=
      ContinuousAt.comp (g := partialF Ψ)
        (f := fun τ : ℝ ↦ (1 + partialF U (X, τ), partialF (partialF U) (X, τ)))
        (partialF_contDiffAt (n := 2) hΨ₀).continuousAt hΦ_τ
    have hM_c : ContinuousAt (fun τ ↦ partialH Ψ (1 + partialF U (X, τ),
        partialF (partialF U) (X, τ))) τ₀ :=
      ContinuousAt.comp (g := partialH Ψ)
        (f := fun τ : ℝ ↦ (1 + partialF U (X, τ), partialF (partialF U) (X, τ)))
        (partialH_contDiffAt (n := 2) hΨ₀).continuousAt hΦ_τ
    have hHF_c : ContinuousAt (fun τ ↦ partialH (partialF Ψ) (1 + partialF U (X, τ),
        partialF (partialF U) (X, τ))) τ₀ :=
      ContinuousAt.comp (g := partialH (partialF Ψ))
        (f := fun τ : ℝ ↦ (1 + partialF U (X, τ), partialF (partialF U) (X, τ)))
        (partialH_contDiffAt (n := 1) (partialF_contDiffAt (n := 2) hΨ₀)).continuousAt hΦ_τ
    have hHH_c : ContinuousAt (fun τ ↦ partialH (partialH Ψ) (1 + partialF U (X, τ),
        partialF (partialF U) (X, τ))) τ₀ :=
      ContinuousAt.comp (g := partialH (partialH Ψ))
        (f := fun τ : ℝ ↦ (1 + partialF U (X, τ), partialF (partialF U) (X, τ)))
        (partialH_contDiffAt (n := 1) (partialH_contDiffAt (n := 2) hΨ₀)).continuousAt hΦ_τ
    have hH_c : ContinuousAt (fun τ ↦ partialF (partialF U) (X, τ)) τ₀ :=
      ContinuousAt.comp (g := partialF (partialF U)) (f := fun τ : ℝ ↦ (X, τ))
        hH_cd.continuousAt (continuousAt_const.prodMk continuousAt_id)
    have hU3_c : ContinuousAt (fun τ ↦ partialF (partialF (partialF U)) (X, τ)) τ₀ :=
      ContinuousAt.comp (g := partialF (partialF (partialF U))) (f := fun τ : ℝ ↦ (X, τ))
        hU3_cd.continuousAt (continuousAt_const.prodMk continuousAt_id)
    have hV_c : ContinuousAt (fun τ ↦ partialH U (X, τ)) τ₀ :=
      ContinuousAt.comp (g := partialH U) (f := fun τ : ℝ ↦ (X, τ))
        hV_cd.continuousAt (continuousAt_const.prodMk continuousAt_id)
    have hVx_c : ContinuousAt (fun τ ↦ partialF (partialH U) (X, τ)) τ₀ :=
      ContinuousAt.comp (g := partialF (partialH U)) (f := fun τ : ℝ ↦ (X, τ))
        hVx_cd.continuousAt (continuousAt_const.prodMk continuousAt_id)
    have hM'_eq : ∀ τ ∈ s,
        deriv (fun x ↦ partialH Ψ (1 + partialF U (x, τ), partialF (partialF U) (x, τ))) X =
        partialH (partialF Ψ) (1 + partialF U (X, τ), partialF (partialF U) (X, τ)) *
          partialF (partialF U) (X, τ) +
        partialH (partialH Ψ) (1 + partialF U (X, τ), partialF (partialF U) (X, τ)) *
          partialF (partialF (partialF U)) (X, τ) := by
      intro τ hτ
      have hslice : ContDiffAt ℝ (3 : ℕ) (fun x : ℝ ↦ U (x, τ)) X :=
        ((hU X τ hτ).of_le (by norm_num)).comp X (contDiffAt_id.prodMk contDiffAt_const)
      have hd1 : ∀ x : ℝ, deriv (fun y ↦ U (y, τ)) x = partialF U (x, τ) := fun x ↦
        (partialF_def U (x, τ)).symm
      have hd2 : ∀ x : ℝ, iteratedDeriv 2 (fun y ↦ U (y, τ)) x =
          partialF (partialF U) (x, τ) := fun x ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1, partialF_def]
      have hd3 : iteratedDeriv 3 (fun y ↦ U (y, τ)) X =
          partialF (partialF (partialF U)) (X, τ) := by
        rw [iteratedDeriv_succ, funext hd2, partialF_def]
      have hΨτ : ContDiffAt ℝ (2 : ℕ) Ψ (1 + deriv (fun y ↦ U (y, τ)) X,
          iteratedDeriv 2 (fun y ↦ U (y, τ)) X) := by
        rw [hd1, hd2]
        exact (hΨ X τ hτ).of_le (by norm_num)
      have hexp := (expanded_deriv_M hΨτ hslice).deriv
      simpa only [hd1, hd2, hd3] using hexp
    have hVx_eq : ∀ τ : ℝ, deriv (fun x ↦ partialH U (x, τ)) X =
        partialF (partialH U) (X, τ) := fun τ ↦ (partialF_def (partialH U) (X, τ)).symm
    have hev : (fun τ ↦ flux X τ) =ᶠ[𝓝[s] τ₀] fun τ ↦
        (partialF Ψ (1 + partialF U (X, τ), partialF (partialF U) (X, τ)) -
          (partialH (partialF Ψ) (1 + partialF U (X, τ), partialF (partialF U) (X, τ)) *
            partialF (partialF U) (X, τ) +
          partialH (partialH Ψ) (1 + partialF U (X, τ), partialF (partialF U) (X, τ)) *
            partialF (partialF (partialF U)) (X, τ))) * partialH U (X, τ) +
        partialH Ψ (1 + partialF U (X, τ), partialF (partialF U) (X, τ)) *
          partialF (partialH U) (X, τ) := by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      dsimp only [flux]
      rw [hM'_eq τ hτ, hVx_eq τ]
    have hcont_rhs : ContinuousAt (fun τ ↦
        (partialF Ψ (1 + partialF U (X, τ), partialF (partialF U) (X, τ)) -
          (partialH (partialF Ψ) (1 + partialF U (X, τ), partialF (partialF U) (X, τ)) *
            partialF (partialF U) (X, τ) +
          partialH (partialH Ψ) (1 + partialF U (X, τ), partialF (partialF U) (X, τ)) *
            partialF (partialF (partialF U)) (X, τ))) * partialH U (X, τ) +
        partialH Ψ (1 + partialF U (X, τ), partialF (partialF U) (X, τ)) *
          partialF (partialH U) (X, τ)) τ₀ :=
      ((hP_c.sub ((hHF_c.mul hH_c).add (hHH_c.mul hU3_c))).mul hV_c).add (hM_c.mul hVx_c)
    exact (hcont_rhs.continuousWithinAt).congr_of_eventuallyEq hev
      (by dsimp only [flux]; rw [hM'_eq τ₀ hτ₀, hVx_eq τ₀])
  intro t ht
  let ER : ℝ → ℝ → ℝ := fun R τ ↦
    totalMechanicalEnergy (-R) R (fun _ ↦ ρ₀) (fun X ↦ partialH U (X, τ))
      (fun X ↦ 1 + partialF U (X, τ)) (fun X ↦ partialF (partialF U) (X, τ)) Ψ
  have hdiff_ER : ∀ R : ℝ, ∀ τ ∈ Icc 0 t,
      HasDerivAt (ER R) (flux R τ - flux (-R) τ) τ := by
    intro R τ hτ
    have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
    have hbal := global_energy_balance (a := -R) (b := R) (t₀ := τ)
      (τa := -(partialF Ψ (1 + partialF U (-R, τ), partialF (partialF U) (-R, τ)) -
        deriv (fun x ↦ partialH Ψ (1 + partialF U (x, τ),
          partialF (partialF U) (x, τ))) (-R)))
      (τb := partialF Ψ (1 + partialF U (R, τ), partialF (partialF U) (R, τ)) -
        deriv (fun x ↦ partialH Ψ (1 + partialF U (x, τ),
          partialF (partialF U) (x, τ))) R)
      (μa := partialH Ψ (1 + partialF U (-R, τ), partialF (partialF U) (-R, τ)))
      (μb := partialH Ψ (1 + partialF U (R, τ), partialF (partialF U) (R, τ)))
      (ρ₀ := fun _ ↦ ρ₀) (B := fun _ _ ↦ 0)
      (hs_open.mem_nhds (hs_sub hτT)) continuousOn_const
      (fun X _ t' ht' ↦ hU X t' ht') (fun X _ t' ht' ↦ hΨ X t' ht')
      continuousOn_const (fun X _ ↦ by simpa using hdyn τ hτT X) rfl rfl rfl rfl
    convert hbal using 1
    simp only [zero_mul, intervalIntegral.integral_zero, zero_add]
    dsimp only [flux]
    ring
  have hER_sub : ∀ R : ℝ, ER R t - ER R 0 = ∫ τ in (0 : ℝ)..t, (flux R τ - flux (-R) τ) := by
    intro R
    have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 t := by rw [uIcc_of_le ht.1]
    have hint : IntervalIntegrable (fun τ ↦ flux R τ - flux (-R) τ) volume 0 t := by
      have hc : ContinuousOn (fun τ ↦ flux R τ - flux (-R) τ) (uIcc 0 t) :=
        ((hflux_cont R).sub (hflux_cont (-R))).mono (hsub.trans (fun τ hτ ↦
          hs_sub ⟨hτ.1, hτ.2.trans ht.2⟩))
      exact hc.intervalIntegrable
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ hdiff_ER R τ (hsub hτ)) hint).symm
  have hER_diff_tend : Tendsto (fun R : ℝ ↦ ER R t - ER R 0) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let η : ℝ := ε / (2 * (T + 1))
    have hη : 0 < η := div_pos hε (by linarith)
    obtain ⟨R₀, hR₀⟩ := hflux η hη
    refine ⟨max R₀ 0, fun R hR ↦ ?_⟩
    have hR_nn : 0 ≤ R := le_trans (le_max_right R₀ 0) hR
    have hR_ge : R₀ ≤ |R| := by rw [abs_of_nonneg hR_nn]; exact le_trans (le_max_left _ _) hR
    have hmR_ge : R₀ ≤ |-R| := by rw [abs_neg]; exact hR_ge
    rw [Real.dist_eq, sub_zero, hER_sub R]
    have hbd : ∀ τ ∈ uIcc (0 : ℝ) t, ‖flux R τ - flux (-R) τ‖ ≤ 2 * η := fun τ hτ ↦ by
      rw [uIcc_of_le ht.1] at hτ
      have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
      rw [Real.norm_eq_abs]
      calc |flux R τ - flux (-R) τ| ≤ |flux R τ| + |flux (-R) τ| := abs_sub _ _
        _ ≤ η + η := add_le_add (hR₀ R hR_ge τ hτT) (hR₀ (-R) hmR_ge τ hτT)
        _ = 2 * η := by ring
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const
      (fun τ hτ ↦ hbd τ (uIoc_subset_uIcc hτ))
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hint_le
    calc |∫ τ in (0 : ℝ)..t, (flux R τ - flux (-R) τ)|
        ≤ 2 * η * t := hint_le
      _ ≤ 2 * η * T := by nlinarith [ht.2]
      _ < ε := by
        dsimp only [η]
        have hpos_den : 0 < 2 * (T + 1) := by linarith
        calc 2 * (ε / (2 * (T + 1))) * T = ε * (T / (T + 1)) := by
              field_simp [hpos_den.ne']
          _ < ε * 1 := by
              gcongr
              rw [div_lt_one (by linarith)]; linarith
          _ = ε := mul_one ε
  have hER_t_tend : Tendsto (fun R : ℝ ↦ ER R t) atTop (𝓝 (∫ X : ℝ, energy t X)) := by
    have ht' := MeasureTheory.intervalIntegral_tendsto_integral (hE_int t ht)
      tendsto_neg_atTop_atBot tendsto_id
    refine ht'.congr (fun R ↦ ?_)
    dsimp only [ER, energy]
    rw [totalMechanicalEnergy_def]
    rfl
  have hER_0_tend : Tendsto (fun R : ℝ ↦ ER R 0) atTop
      (𝓝 (∫ X : ℝ, energy 0 X)) := by
    have ht' := MeasureTheory.intervalIntegral_tendsto_integral (hE_int 0 (left_mem_Icc.mpr hT))
      tendsto_neg_atTop_atBot tendsto_id
    refine ht'.congr (fun R ↦ ?_)
    dsimp only [ER, energy]
    rw [totalMechanicalEnergy_def]
    rfl
  have hdiff_lim : (∫ X : ℝ, energy t X) - (∫ X : ℝ, energy 0 X) = 0 :=
    tendsto_nhds_unique (hER_t_tend.sub hER_0_tend) hER_diff_tend
  exact sub_eq_zero.mp hdiff_lim

/-- **Proposition 2**: stored-energy coercivity in
`H^1(\mathbb{R})` and uniform compressive and extension stretch bounds along energy-conserving
classical unforced finite-energy solutions to `\eqref{dynamic-equation}` on `[0, T]` (using
`\mathcal{E}(t) = \mathcal{E}_0` from `1D_SG_Elasticity_v26.tex:314, 1852, 2141`). -/
theorem proposition_stored_energy_coercivity {κL μ a b ℓ : ℝ}
    (hκL : 0 < κL) (hb : 0 < b) (hpos : 2 * a ^ 2 < 9 * b * μ) (hℓ : 0 < ℓ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ F : ℝ → ℝ, ContDiff ℝ (1 : ℕ) F → (∀ X : ℝ, 0 < F X) →
        Integrable (fun X : ℝ ↦ henckyStoredEnergy κL μ a b (F X) (deriv F X)) volume →
        Integrable (fun X : ℝ ↦
          ℓ ^ 2 * (deriv (fun x ↦ Real.log (F x)) X) ^ 2 + (Real.log (F X)) ^ 2) volume ∧
        C * weightedH1Sq ℓ (fun X ↦ Real.log (F X)) ≤
          ∫ X : ℝ, henckyStoredEnergy κL μ a b (F X) (deriv F X)) ∧
      (∀ {ρ₀ T : ℝ}, 0 < ρ₀ → 0 ≤ T →
        ∀ {U : ℝ × ℝ → ℝ} {s : Set ℝ}, IsOpen s → Icc 0 T ⊆ s →
        (∀ X : ℝ, ∀ t ∈ s, ContDiffAt ℝ (4 : ℕ) U (X, t)) →
        (∀ X : ℝ, ∀ t ∈ s, 0 < 1 + partialF U (X, t)) →
        (∀ t ∈ Icc 0 T, ∀ X : ℝ,
          let F : ℝ → ℝ := fun x ↦ 1 + partialF U (x, t)
          let H : ℝ → ℝ := fun x ↦ partialF (partialF U) (x, t)
          let Ψ : ℝ × ℝ → ℝ := fun p ↦ henckyStoredEnergy κL μ a b p.1 p.2
          let P : ℝ → ℝ := fun x ↦ partialF Ψ (F x, H x)
          let M : ℝ → ℝ := fun x ↦ partialH Ψ (F x, H x)
          ρ₀ * partialH (partialH U) (X, t) = deriv (fun x ↦ P x - deriv M x) X) →
        (∀ t ∈ Icc 0 T,
          Integrable (fun X : ℝ ↦ ρ₀ / 2 * (partialH U (X, t)) ^ 2 +
            henckyStoredEnergy κL μ a b (1 + partialF U (X, t))
              (partialF (partialF U) (X, t))) volume) →
        (∀ t ∈ Icc 0 T,
          (∫ X : ℝ, (ρ₀ / 2 * (partialH U (X, t)) ^ 2 +
            henckyStoredEnergy κL μ a b (1 + partialF U (X, t))
              (partialF (partialF U) (X, t)))) =
          (∫ X : ℝ, (ρ₀ / 2 * (partialH U (X, 0)) ^ 2 +
            henckyStoredEnergy κL μ a b (1 + partialF U (X, 0))
              (partialF (partialF U) (X, 0))))) →
        let E₀ : ℝ := ∫ X : ℝ, (ρ₀ / 2 * (partialH U (X, 0)) ^ 2 +
          henckyStoredEnergy κL μ a b (1 + partialF U (X, 0))
            (partialF (partialF U) (X, 0)))
        let Mbound : ℝ := Real.sqrt (E₀ / (2 * ℓ * C))
        ∀ X : ℝ, ∀ t ∈ Icc 0 T,
          Real.exp (-Mbound) ≤ 1 + partialF U (X, t) ∧
          1 + partialF U (X, t) ≤ Real.exp Mbound) := by
  obtain ⟨C, hC_pos, hcoerc⟩ := hencky_stored_energy_coercivity hκL hb hpos hℓ
  refine ⟨C, hC_pos, hcoerc, ?_⟩
  intro ρ₀ T hρ₀ hT U s hs_open hs_sub hU hF_pos hdyn hE_int hE_cons E₀ Mbound X t ht
  have hE_cons_t : (∫ X : ℝ, (ρ₀ / 2 * (partialH U (X, t)) ^ 2 +
      henckyStoredEnergy κL μ a b (1 + partialF U (X, t))
        (partialF (partialF U) (X, t)))) = E₀ :=
    hE_cons t ht
  let Ft : ℝ → ℝ := fun x ↦ 1 + partialF U (x, t)
  have hFt_cd3 : ContDiff ℝ (3 : ℕ) Ft := by
    refine contDiff_const.add (contDiff_iff_contDiffAt.mpr fun x ↦ ?_)
    exact (partialF_contDiffAt (n := 3) (hU x t (hs_sub ht))).comp x
      (contDiffAt_id.prodMk contDiffAt_const)
  have hFt_pos : ∀ x : ℝ, 0 < Ft x := fun x ↦ hF_pos x t (hs_sub ht)
  have hFt_deriv : ∀ x : ℝ, deriv Ft x = partialF (partialF U) (x, t) := fun x ↦ by
    dsimp only [Ft]
    rw [deriv_const_add', partialF_def]
  have hΨ_cont : Continuous (fun x : ℝ ↦ henckyStoredEnergy κL μ a b (Ft x) (deriv Ft x)) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    have hpair : ContinuousAt (fun y ↦ (Ft y, deriv Ft y)) x :=
      (hFt_cd3.continuous.prodMk (hFt_cd3.continuous_deriv (by norm_num))).continuousAt
    exact ContinuousAt.comp
      (g := fun p : ℝ × ℝ ↦ henckyStoredEnergy κL μ a b p.1 p.2)
      (f := fun y ↦ (Ft y, deriv Ft y))
      (contDiffAt_henckyStoredEnergy κL μ a b (hFt_pos x)).continuousAt hpair
  have hΨ_nn : ∀ x : ℝ, 0 ≤ henckyStoredEnergy κL μ a b (Ft x) (deriv Ft x) := fun x ↦
    (henckyStoredEnergy_physical_properties hκL hb hpos (hFt_pos x)).1
  have hΨ_le : ∀ x : ℝ, henckyStoredEnergy κL μ a b (Ft x) (deriv Ft x) ≤
      ρ₀ / 2 * (partialH U (x, t)) ^ 2 +
        henckyStoredEnergy κL μ a b (1 + partialF U (x, t)) (partialF (partialF U) (x, t)) := by
    intro x
    rw [← hFt_deriv x]
    have hkin_nn : 0 ≤ ρ₀ / 2 * (partialH U (x, t)) ^ 2 := by positivity
    linarith
  have hΨ_int :
      Integrable (fun x : ℝ ↦ henckyStoredEnergy κL μ a b (Ft x) (deriv Ft x)) volume := by
    refine (hE_int t ht).mono' hΨ_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hΨ_nn x)]
    exact hΨ_le x
  obtain ⟨hH1_int, hcoerc_Ft⟩ := hcoerc Ft (hFt_cd3.of_le (by norm_num)) hFt_pos hΨ_int
  have hW_le_E : ∫ x : ℝ, henckyStoredEnergy κL μ a b (Ft x) (deriv Ft x) ≤ E₀ := by
    dsimp only [E₀] at hE_cons_t ⊢
    rw [← hE_cons_t]
    exact integral_mono hΨ_int (hE_int t ht) hΨ_le
  have hLt_cd : ContDiff ℝ (1 : ℕ) (fun x : ℝ ↦ Real.log (Ft x)) :=
    contDiff_iff_contDiffAt.mpr fun x ↦
      (Real.contDiffAt_log.mpr (hFt_pos x).ne').comp x (hFt_cd3.of_le (by norm_num)).contDiffAt
  have hsob := weighted_sobolev_linfty_le_h1 hℓ hLt_cd hH1_int X
  have h2ℓC : (0 : ℝ) < 2 * ℓ * C := by positivity
  have hlog_sq : (Real.log (Ft X)) ^ 2 ≤ E₀ / (2 * ℓ * C) := by
    calc (Real.log (Ft X)) ^ 2 ≤ (2 * ℓ)⁻¹ * weightedH1Sq ℓ (fun x ↦ Real.log (Ft x)) := hsob
      _ = (2 * ℓ * C)⁻¹ * (C * weightedH1Sq ℓ (fun x ↦ Real.log (Ft x))) := by
            field_simp [hℓ.ne', hC_pos.ne']
      _ ≤ (2 * ℓ * C)⁻¹ * ∫ x : ℝ, henckyStoredEnergy κL μ a b (Ft x) (deriv Ft x) :=
            mul_le_mul_of_nonneg_left hcoerc_Ft (by positivity)
      _ ≤ (2 * ℓ * C)⁻¹ * E₀ := mul_le_mul_of_nonneg_left hW_le_E (by positivity)
      _ = E₀ / (2 * ℓ * C) := by rw [inv_mul_eq_div]
  have hE₀_nn : 0 ≤ E₀ / (2 * ℓ * C) :=
    le_trans (sq_nonneg _) hlog_sq
  have habs_le : |Real.log (Ft X)| ≤ Mbound := by
    dsimp only [Mbound]
    rw [← Real.sqrt_sq (abs_nonneg _), Real.sqrt_le_sqrt_iff hE₀_nn, sq_abs]
    exact hlog_sq
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs_le
  have hFt_eq : 1 + partialF U (X, t) = Real.exp (Real.log (Ft X)) :=
    (Real.exp_log (hFt_pos X)).symm
  rw [hFt_eq]
  exact ⟨Real.exp_le_exp.mpr hlo, Real.exp_le_exp.mpr hhi⟩

end Papers.arxiv_2610_36198
