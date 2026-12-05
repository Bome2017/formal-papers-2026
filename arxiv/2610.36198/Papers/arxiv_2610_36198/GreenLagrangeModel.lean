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

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Filter
public import Papers.arxiv_2610_36198.Kinematics
public import Papers.arxiv_2610_36198.FirstIntegral
public import Papers.arxiv_2610_36198.ExistenceCriterion
public import Papers.arxiv_2610_36198.StrainTransform

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Green–Lagrange-Strain Model and Explicit Lambert `W_0` Solitary Waves

Formalizes Section 4.6 (the Green–Lagrange-strain model, canonical strain map `R_G(E) = s e^s`,
pullback lower-order stored energy `\mathscr{U}_G`, reference-state `O(E^5)` expansion, positivity,
asymptotic limits at extension and collapse, explicit Lambert `W_0` solitary-wave profiles,
compressive admissibility and speed conditions, and matching with the general solitary-wave
criterion) together with the Green–Lagrange case of Section 4.8 (explicit physical tail
asymptotics) of R. S. Hallyburton, I. Giorgio, and C. Rodriguez, *One-dimensional second-gradient
elasticity: pantograph-inspired energies and solitary waves* (`arXiv:2610.36198v1`).

## Main declarations

* `contDiffOn_lambertW`: `C^\infty` regularity of the principal Lambert branch `Real.lambertW` on
  `(-e^{-1}, \infty)`.
* `greenStretchIncrement`, `greenStrainMap`, `hasDerivAt_greenStrainMap`, `deriv_greenStrainMap`,
  `greenStrainMap_eq_canonicalStrainMap`, `image_greenStrainMap`: stretch increment `s(E)`,
  canonical Green–Lagrange strain map `R_G(E) = s(E) e^{s(E)}`, its derivative `e^{s(E)}`,
  identification with `canonicalStrainMap greenLagrangeNormalizedStrain`, and image
  `(-e^{-1}, \infty)`.
* `greenLowerEnergy`, `pullbackEnergy_greenLagrange`, `greenLowerEnergy_eq_exp_mul_quartic`,
  `greenLowerEnergy_eq_pullback`, `greenLowerEnergy_contDiffOn`, `greenLowerEnergy_reference`,
  `greenLowerEnergy_taylor`, `greenLowerEnergy_pos`, `greenLowerEnergy_tendsto_atTop`,
  `greenLowerEnergy_tendsto_collapse`: explicit pullback energy `\mathscr{U}_G`, `C^\infty`
  regularity, reference-state normalization, `O(E^5)` expansion, strict positivity, blow-up as
  `F \to +\infty`, and finite collapse limit as `F \to 0^+`.
* `greenStretchIncrementProfile`, `greenStretchProfile`, `greenStrainProfile`,
  `green_compressive_amplitude_iff`, `green_compressive_speed_iff`,
  `greenProfile_admissible_tensile`, `greenProfile_admissible_compressive`, `green_turning_point`,
  `greenProfile_solitary_wave`, `greenProfile_decay`, `greenStrainProfile_decay`: explicit
  Lambert `W_0` solitary-wave profiles, compressive admissibility and wave-speed equivalences,
  verification of the general solitary-wave criterion and exact ODE identification, and physical
  exponential tail asymptotics.

## Source correspondence

Corresponds to `1D_SG_Elasticity_v26.tex`, Section 4.6
(lines 1657–1766, `\label{solvable-green-energy-general}` through
`\label{green-profile-speed-condition}`) and the Green–Lagrange case of Section 4.8
(lines 1928–1950).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36198

open Filter MeasureTheory Set Topology Asymptotics

/-! ### Smoothness of the Principal Lambert `W_0` Branch -/

/-- The principal real branch `Real.lambertW` is `C^\infty` on `(-e^{-1}, \infty)`. -/
theorem contDiffOn_lambertW :
    ContDiffOn ℝ (⊤ : ℕ∞) Real.lambertW (Ioi (-Real.exp (-1))) := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact Real.continuousOn_lambertW.mono Ioi_subset_Ici_self
  | succ n ih =>
    have hsucc : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by simp
    rw [hsucc, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx ↦ (Real.hasDerivAt_lambertW hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have hderiv_eq : EqOn (deriv Real.lambertW)
        (fun x ↦ Real.exp (-Real.lambertW x) / (1 + Real.lambertW x))
        (Ioi (-Real.exp (-1))) := fun x hx ↦ Real.deriv_lambertW hx
    refine ContDiffOn.congr ?_ hderiv_eq
    have hexp : ContDiffOn ℝ (n : ℕ∞) (fun x ↦ Real.exp (-Real.lambertW x))
        (Ioi (-Real.exp (-1))) :=
      (Real.contDiff_exp.of_le le_top).comp_contDiffOn ih.neg
    refine hexp.div (contDiffOn_const.add ih) fun x hx ↦ ?_
    linarith [Real.lambertW_neg_one_lt hx]

/-! ### Section 4.6: Stretch Increment and Canonical Green–Lagrange Strain Map -/

/-- Stretch increment `s(E) = \sqrt{1 + 2 E} - 1` associated with Green–Lagrange strain `E`. -/
noncomputable def greenStretchIncrement (E : ℝ) : ℝ :=
  Real.sqrt (1 + 2 * E) - 1

lemma greenStretchIncrement_def (E : ℝ) :
    greenStretchIncrement E = Real.sqrt (1 + 2 * E) - 1 := by
  rfl

/-- Vanishing of the Green–Lagrange stretch increment at the reference state `E = 0`. -/
@[simp]
lemma greenStretchIncrement_zero : greenStretchIncrement 0 = 0 := by
  simp [greenStretchIncrement_def]

/-- For every positive stretch `F > 0`, `s((F^2 - 1) / 2) = F - 1`. -/
lemma greenStretchIncrement_of_stretch {F : ℝ} (hF : 0 < F) :
    greenStretchIncrement ((F ^ 2 - 1) / 2) = F - 1 := by
  rw [greenStretchIncrement_def]
  have h1 : 1 + 2 * ((F ^ 2 - 1) / 2) = F ^ 2 := by ring
  rw [h1, Real.sqrt_sq hF.le]

/-- For every admissible Green–Lagrange strain `E > -1 / 2`, `s(E) = \eta_2^{-1}(E) - 1`. -/
lemma greenStretchIncrement_eq_inv_sub_one {E : ℝ} (hE : -1 / 2 < E) :
    greenStretchIncrement E = greenLagrangeNormalizedStrain.inv E - 1 := by
  rw [greenStretchIncrement_def, greenLagrangeNormalizedStrain_inv hE]

/-- For every admissible Green–Lagrange strain `E > -1 / 2`, `-1 < s(E)`. -/
lemma greenStretchIncrement_gt_neg_one {E : ℝ} (hE : -1 / 2 < E) :
    -1 < greenStretchIncrement E := by
  rw [greenStretchIncrement_def]
  have hpos : 0 < Real.sqrt (1 + 2 * E) := Real.sqrt_pos.mpr (by linarith)
  linarith

/-- Quadratic inversion identity `s(E) + s(E)^2 / 2 = E` for all `E > -1 / 2`. -/
lemma greenStretchIncrement_quad {E : ℝ} (hE : -1 / 2 < E) :
    greenStretchIncrement E + (greenStretchIncrement E) ^ 2 / 2 = E := by
  rw [greenStretchIncrement_def]
  have hsq : (Real.sqrt (1 + 2 * E)) ^ 2 = 1 + 2 * E := Real.sq_sqrt (by linarith)
  linarith [hsq]

/-- Derivative of `greenStretchIncrement` at `E > -1 / 2`: `s'(E) = 1 / \sqrt{1 + 2 E}`. -/
theorem hasDerivAt_greenStretchIncrement {E : ℝ} (hE : -1 / 2 < E) :
    HasDerivAt greenStretchIncrement (1 / Real.sqrt (1 + 2 * E)) E := by
  have hfun : greenStretchIncrement = fun x : ℝ ↦ Real.sqrt (1 + 2 * x) - 1 :=
    funext greenStretchIncrement_def
  rw [hfun]
  have hpos : 0 < 1 + 2 * E := by linarith
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x) 2 E := by
    have h := ((hasDerivAt_id' E).const_mul 2).const_add 1
    simpa only [mul_one] using h
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + 2 * x))
      (2 / (2 * Real.sqrt (1 + 2 * E))) E :=
    hlin.sqrt hpos.ne'
  convert hsqrt.sub_const 1 using 1
  have hs_ne : Real.sqrt (1 + 2 * E) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hs_ne]

/-- Smoothness (`C^\infty`) of `greenStretchIncrement` on `(-1 / 2, \infty)`. -/
theorem contDiffOn_greenStretchIncrement :
    ContDiffOn ℝ (⊤ : ℕ∞) greenStretchIncrement (Ioi (-1 / 2)) := by
  have hfun : greenStretchIncrement = fun x : ℝ ↦ Real.sqrt (1 + 2 * x) - 1 :=
    funext greenStretchIncrement_def
  rw [hfun]
  have hlin : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ 1 + 2 * x) (Ioi (-1 / 2)) :=
    contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)
  refine (hlin.sqrt fun E hE ↦ ?_).sub contDiffOn_const
  rw [mem_Ioi] at hE
  linarith

/-- Canonical Green–Lagrange strain map `R_G(E) = s(E) e^{s(E)}` with
`s(E) = \sqrt{1 + 2 E} - 1`. -/
noncomputable def greenStrainMap (E : ℝ) : ℝ :=
  greenStretchIncrement E * Real.exp (greenStretchIncrement E)

lemma greenStrainMap_def (E : ℝ) :
    greenStrainMap E = greenStretchIncrement E * Real.exp (greenStretchIncrement E) := by
  rfl

/-- Reference-state normalization `R_G(0) = 0`. -/
@[simp]
lemma greenStrainMap_zero : greenStrainMap 0 = 0 := by
  simp [greenStrainMap_def]

/-- Derivative of the canonical Green–Lagrange strain map: `R_G'(E) = e^{s(E)}` for all
`E > -1 / 2`. -/
theorem hasDerivAt_greenStrainMap {E : ℝ} (hE : -1 / 2 < E) :
    HasDerivAt greenStrainMap (Real.exp (greenStretchIncrement E)) E := by
  have hfun : greenStrainMap =
      fun x : ℝ ↦ greenStretchIncrement x * Real.exp (greenStretchIncrement x) :=
    funext greenStrainMap_def
  rw [hfun]
  have hs := hasDerivAt_greenStretchIncrement hE
  have hprod := hs.fun_mul hs.exp
  convert hprod using 1
  have hpos : 0 < 1 + 2 * E := by linarith
  have hs_ne : Real.sqrt (1 + 2 * E) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [greenStretchIncrement_def]
  field_simp [hs_ne]
  ring

/-- Pointwise derivative formula `R_G'(E) = e^{s(E)}` for `E > -1 / 2`. -/
theorem deriv_greenStrainMap {E : ℝ} (hE : -1 / 2 < E) :
    deriv greenStrainMap E = Real.exp (greenStretchIncrement E) :=
  (hasDerivAt_greenStrainMap hE).deriv

/-- Identification of `greenStrainMap` with the canonical strain transformation
`canonicalStrainMap greenLagrangeNormalizedStrain` on `(-1 / 2, \infty)`. -/
theorem greenStrainMap_eq_canonicalStrainMap :
    ∀ E ∈ greenLagrangeNormalizedStrain.range,
      greenStrainMap E = canonicalStrainMap greenLagrangeNormalizedStrain E := by
  refine canonicalStrainMap_eq_of_ode greenLagrangeNormalizedStrain ?_ greenStrainMap_zero ?_ ?_
  · intro E hE
    rw [greenLagrangeNormalizedStrain_range, mem_Ioi] at hE
    exact (hasDerivAt_greenStrainMap hE).differentiableAt.differentiableWithinAt
  · rw [deriv_greenStrainMap (by norm_num), greenStretchIncrement_zero, Real.exp_zero]
  · intro E hE
    rw [greenLagrangeNormalizedStrain_range, mem_Ioi] at hE
    rw [deriv_greenStrainMap hE, ← greenStretchIncrement_eq_inv_sub_one hE, greenStrainMap_def,
      mul_comm]

/-- Pointwise derivative of `canonicalStrainMap greenLagrangeNormalizedStrain` on
`(-1 / 2, \infty)`. -/
theorem deriv_canonicalStrainMap_greenLagrange {E : ℝ} (hE : -1 / 2 < E) :
    deriv (canonicalStrainMap greenLagrangeNormalizedStrain) E =
      Real.exp (greenStretchIncrement E) := by
  have hev : canonicalStrainMap greenLagrangeNormalizedStrain =ᶠ[𝓝 E] greenStrainMap := by
    filter_upwards [Ioi_mem_nhds hE] with x hx
    have hx' : x ∈ greenLagrangeNormalizedStrain.range := by
      rw [greenLagrangeNormalizedStrain_range]; exact hx
    exact (greenStrainMap_eq_canonicalStrainMap x hx').symm
  rw [hev.deriv_eq, deriv_greenStrainMap hE]

/-- Image of the admissible Green–Lagrange strain range `(-1 / 2, \infty)` under `R_G` is
`(-e^{-1}, \infty)`. -/
theorem image_greenStrainMap :
    greenStrainMap '' Ioi (-1 / 2) = Ioi (-Real.exp (-1)) := by
  ext r
  constructor
  · rintro ⟨E, hE, rfl⟩
    rw [mem_Ioi] at hE ⊢
    rw [greenStrainMap_def]
    set s := greenStretchIncrement E
    have hs : -1 < s := greenStretchIncrement_gt_neg_one hE
    have hu_ne : -(s + 1) ≠ 0 := by linarith
    have hlt := Real.add_one_lt_exp hu_ne
    have hexp_split : Real.exp (-(s + 1)) = Real.exp (-1) * (Real.exp s)⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]
      congr 1; ring
    rw [hexp_split] at hlt
    have hmul : (-s) * Real.exp s < (Real.exp (-1) * (Real.exp s)⁻¹) * Real.exp s :=
      mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos s)
    rw [mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero s), mul_one] at hmul
    linarith
  · intro hr
    rw [mem_Ioi] at hr
    set s := Real.lambertW r
    have hs : -1 < s := Real.lambertW_neg_one_lt hr
    have hs1 : 0 < 1 + s := by linarith
    let E : ℝ := s + s ^ 2 / 2
    have h12E : 1 + 2 * E = (1 + s) ^ 2 := by dsimp only [E]; ring
    have hE_mem : E ∈ Ioi (-1 / 2) := by
      rw [mem_Ioi]
      nlinarith [sq_pos_of_pos hs1, h12E]
    refine ⟨E, hE_mem, ?_⟩
    have hs_eq : greenStretchIncrement E = s := by
      rw [greenStretchIncrement_def, h12E, Real.sqrt_sq hs1.le]
      ring
    rw [greenStrainMap_def, hs_eq]
    exact Real.lambertW_mul_exp hr.le

/-! ### Section 4.6: Pullback Lower-Order Energy, Expansion, and Asymptotics -/

/-- General weighted pullback formula for the Green–Lagrange strain measure:
`\mathscr{U}_G(E) = e^{-2 s(E)} \mathscr{V}(s(E) e^{s(E)})` for `E > -1 / 2`. -/
theorem pullbackEnergy_greenLagrange (V : ℝ → ℝ) {E : ℝ} (hE : -1 / 2 < E) :
    pullbackEnergy greenLagrangeNormalizedStrain V E =
      Real.exp (-2 * greenStretchIncrement E) * V (greenStrainMap E) := by
  have hE_mem : E ∈ greenLagrangeNormalizedStrain.range := by
    rw [greenLagrangeNormalizedStrain_range]; exact hE
  rw [pullbackEnergy_def, ← greenStrainMap_eq_canonicalStrainMap E hE_mem,
    deriv_canonicalStrainMap_greenLagrange hE, div_eq_inv_mul, ← Real.exp_nat_mul, ← Real.exp_neg]
  congr 2
  ring

/-- Explicit Green–Lagrange lower-order stored energy `\mathscr{U}_G(E)` obtained by pulling back
the quartic transformed potential `\mathscr{V}` along `R_G`:
`\mathscr{U}_G(E) = \frac{\mu}{2} s^2 - \frac{a}{3} s^3 e^s + \frac{b}{4} s^4 e^{2 s}` with
`s = \sqrt{1 + 2 E} - 1`. -/
noncomputable def greenLowerEnergy (μ a b E : ℝ) : ℝ :=
  let s := greenStretchIncrement E
  μ / 2 * s ^ 2 - a / 3 * s ^ 3 * Real.exp s + b / 4 * s ^ 4 * Real.exp (2 * s)

lemma greenLowerEnergy_def (μ a b E : ℝ) :
    greenLowerEnergy μ a b E =
      μ / 2 * (greenStretchIncrement E) ^ 2 -
        a / 3 * (greenStretchIncrement E) ^ 3 * Real.exp (greenStretchIncrement E) +
        b / 4 * (greenStretchIncrement E) ^ 4 * Real.exp (2 * greenStretchIncrement E) := by
  rfl

/-- Algebraic pullback identity
`\mathscr{U}_G(E) = e^{-2 s(E)} \mathscr{V}(s(E) e^{s(E)})` for every `E \in \mathbb{R}`. -/
theorem greenLowerEnergy_eq_exp_mul_quartic (μ a b E : ℝ) :
    greenLowerEnergy μ a b E =
      Real.exp (-2 * greenStretchIncrement E) * quarticPotential μ a b (greenStrainMap E) := by
  set s := greenStretchIncrement E
  rw [greenLowerEnergy_def, quarticPotential_def, greenStrainMap_def]
  have h2 : Real.exp (-2 * s) * (Real.exp s) ^ 2 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have h0 : -2 * s + (2 : ℕ) * s = 0 := by push_cast; ring
    rw [h0, Real.exp_zero]
  have h3 : Real.exp (-2 * s) * (Real.exp s) ^ 3 = Real.exp s := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  have h4 : Real.exp (-2 * s) * (Real.exp s) ^ 4 = Real.exp (2 * s) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  calc μ / 2 * s ^ 2 - a / 3 * s ^ 3 * Real.exp s + b / 4 * s ^ 4 * Real.exp (2 * s)
      = μ / 2 * s ^ 2 * (Real.exp (-2 * s) * (Real.exp s) ^ 2) -
          a / 3 * s ^ 3 * (Real.exp (-2 * s) * (Real.exp s) ^ 3) +
          b / 4 * s ^ 4 * (Real.exp (-2 * s) * (Real.exp s) ^ 4) := by rw [h2, h3, h4, mul_one]
    _ = Real.exp (-2 * s) *
          (μ / 2 * (s * Real.exp s) ^ 2 - a / 3 * (s * Real.exp s) ^ 3 +
            b / 4 * (s * Real.exp s) ^ 4) := by ring

/-- Identification of `greenLowerEnergy` with `pullbackEnergy` on `(-1 / 2, \infty)`. -/
theorem greenLowerEnergy_eq_pullback (μ a b : ℝ) :
    ∀ E > -1 / 2,
      greenLowerEnergy μ a b E =
        pullbackEnergy greenLagrangeNormalizedStrain (quarticPotential μ a b) E := fun E hE ↦ by
  rw [greenLowerEnergy_eq_exp_mul_quartic, pullbackEnergy_greenLagrange _ hE]

/-- Smoothness (`C^\infty`) of `greenLowerEnergy μ a b` on `(-1 / 2, \infty)`. -/
theorem greenLowerEnergy_contDiffOn (μ a b : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (greenLowerEnergy μ a b) (Ioi (-1 / 2)) := by
  have hfun : greenLowerEnergy μ a b = fun E ↦
      μ / 2 * (greenStretchIncrement E) ^ 2 -
        a / 3 * (greenStretchIncrement E) ^ 3 * Real.exp (greenStretchIncrement E) +
        b / 4 * (greenStretchIncrement E) ^ 4 * Real.exp (2 * greenStretchIncrement E) :=
    funext (greenLowerEnergy_def μ a b)
  rw [hfun]
  have hs := contDiffOn_greenStretchIncrement
  have hexp1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun E ↦ Real.exp (greenStretchIncrement E)) (Ioi (-1 / 2)) :=
    Real.contDiff_exp.comp_contDiffOn hs
  have hexp2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun E ↦ Real.exp (2 * greenStretchIncrement E))
      (Ioi (-1 / 2)) :=
    Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hs)
  exact ((contDiffOn_const.mul (hs.pow 2)).sub
    ((contDiffOn_const.mul (hs.pow 3)).mul hexp1)).add
    ((contDiffOn_const.mul (hs.pow 4)).mul hexp2)

/-- Reference-state normalization of `\mathscr{U}_G`: `\mathscr{U}_G(0) = 0`,
`\mathscr{U}_G'(0) = 0`, and `\mathscr{U}_G''(0) = \mu`. -/
theorem greenLowerEnergy_reference (μ a b : ℝ) :
    greenLowerEnergy μ a b 0 = 0 ∧
    deriv (greenLowerEnergy μ a b) 0 = 0 ∧
    iteratedDeriv 2 (greenLowerEnergy μ a b) 0 = μ := by
  have hev : greenLowerEnergy μ a b =ᶠ[𝓝 (0 : ℝ)]
      pullbackEnergy greenLagrangeNormalizedStrain (quarticPotential μ a b) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)] with E hE
    exact greenLowerEnergy_eq_pullback μ a b E hE
  obtain ⟨hV0, hV'0, hV''0, hVcd⟩ := quarticPotential_reference μ a b
  have hVcd2 : ContDiffAt ℝ (2 : ℕ) (quarticPotential μ a b) 0 :=
    (hVcd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  obtain ⟨hU0, hU'0, hU''0⟩ :=
    pullbackEnergy_reference_state greenLagrangeNormalizedStrain hVcd2 hV0 hV'0
  refine ⟨by rw [hev.self_of_nhds, hU0], by rw [hev.deriv_eq, hU'0], ?_⟩
  rw [hev.iteratedDeriv_eq 2, hU''0, hV''0]

private lemma isBigO_pow_le_of_nhds_zero {m n : ℕ} (h : m ≤ n) :
    (fun E : ℝ ↦ E ^ n) =O[𝓝 (0 : ℝ)] (fun E : ℝ ↦ E ^ m) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with E hE
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hE
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, one_mul]
  exact pow_le_pow_of_le_one (abs_nonneg E) hE.le h

private lemma greenStretchIncrement_taylor_order4 :
    (fun E : ℝ ↦ greenStretchIncrement E -
      (E - E ^ 2 / 2 + E ^ 3 / 2 - 5 / 8 * E ^ 4)) =O[𝓝 (0 : ℝ)] (fun E : ℝ ↦ E ^ 5) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨8, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with E hE
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hE
  have hE_abs : |E| ≤ 1 / 4 := hE.le
  have hE_bounds : -(1 / 4) ≤ E ∧ E ≤ 1 / 4 := abs_le.mp hE_abs
  set p : ℝ := 1 + E - E ^ 2 / 2 + E ^ 3 / 2 - 5 / 8 * E ^ 4
  have h12E : 0 < 1 + 2 * E := by linarith
  have hp_ge : 1 / 2 ≤ p := by
    have hE2 : E ^ 2 ≤ 1 / 16 := by nlinarith
    have hE3 : -1 / 64 ≤ E ^ 3 := by nlinarith
    have hE4 : E ^ 4 ≤ 1 / 256 := by nlinarith
    dsimp only [p]; linarith
  have hden_ge : 1 / 2 ≤ Real.sqrt (1 + 2 * E) + p := by
    linarith [Real.sqrt_nonneg (1 + 2 * E)]
  have hden_pos : 0 < Real.sqrt (1 + 2 * E) + p := by linarith
  have hdiff : greenStretchIncrement E - (E - E ^ 2 / 2 + E ^ 3 / 2 - 5 / 8 * E ^ 4) =
      Real.sqrt (1 + 2 * E) - p := by
    rw [greenStretchIncrement_def]; dsimp only [p]; ring
  have hrat : Real.sqrt (1 + 2 * E) - p =
      (1 + 2 * E - p ^ 2) / (Real.sqrt (1 + 2 * E) + p) := by
    rw [eq_div_iff hden_pos.ne']
    have hsq : (Real.sqrt (1 + 2 * E)) ^ 2 = 1 + 2 * E := Real.sq_sqrt h12E.le
    nlinarith [hsq]
  have hpoly : 1 + 2 * E - p ^ 2 =
      E ^ 5 * (7 / 4 - 7 / 8 * E + 5 / 8 * E ^ 2 - 25 / 64 * E ^ 3) := by
    dsimp only [p]; ring
  have hq_le : |7 / 4 - 7 / 8 * E + 5 / 8 * E ^ 2 - 25 / 64 * E ^ 3| ≤ 4 := by
    have hE2 : E ^ 2 ≤ 1 / 16 := by nlinarith
    have hE3_lo : -1 / 64 ≤ E ^ 3 := by nlinarith
    have hE3_hi : E ^ 3 ≤ 1 / 64 := by nlinarith
    rw [abs_le]
    constructor <;> linarith [sq_nonneg E]
  rw [hdiff, hrat, hpoly, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos hden_pos]
  calc |E ^ 5| * |7 / 4 - 7 / 8 * E + 5 / 8 * E ^ 2 - 25 / 64 * E ^ 3| /
        (Real.sqrt (1 + 2 * E) + p)
      ≤ |E ^ 5| * 4 / (1 / 2) := by
        refine div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hq_le (abs_nonneg _)) (by norm_num) hden_ge
    _ = 8 * |E ^ 5| := by ring

/-- Fourth-order reference-state Taylor expansion of the explicit Green–Lagrange lower-order
stored energy:
`\mathscr{U}_G(E) = \frac{\mu}{2} E^2 - (\frac{\mu}{2} + \frac{a}{3}) E^3
 + (\frac{5\mu}{8} + \frac{a}{6} + \frac{b}{4}) E^4 + O(E^5)` as `E \to 0`. -/
theorem greenLowerEnergy_taylor (μ a b : ℝ) :
    (fun E : ℝ ↦ greenLowerEnergy μ a b E -
      (μ / 2 * E ^ 2 - (μ / 2 + a / 3) * E ^ 3 + (5 * μ / 8 + a / 6 + b / 4) * E ^ 4))
      =O[𝓝 0] (fun E : ℝ ↦ E ^ 5) := by
  let s := greenStretchIncrement
  have hs4 : (fun E : ℝ ↦ s E - (E - E ^ 2 / 2 + E ^ 3 / 2 - 5 / 8 * E ^ 4))
      =O[𝓝 0] (fun E : ℝ ↦ E ^ 5) := greenStretchIncrement_taylor_order4
  have h53 : (fun E : ℝ ↦ E ^ 5) =O[𝓝 0] (fun E : ℝ ↦ E ^ 3) :=
    isBigO_pow_le_of_nhds_zero (by norm_num)
  have h43 : (fun E : ℝ ↦ E ^ 4) =O[𝓝 0] (fun E : ℝ ↦ E ^ 3) :=
    isBigO_pow_le_of_nhds_zero (by norm_num)
  have h32 : (fun E : ℝ ↦ E ^ 3) =O[𝓝 0] (fun E : ℝ ↦ E ^ 2) :=
    isBigO_pow_le_of_nhds_zero (by norm_num)
  have h21 : (fun E : ℝ ↦ E ^ 2) =O[𝓝 0] (fun E : ℝ ↦ E) := by
    simpa only [pow_one] using isBigO_pow_le_of_nhds_zero (m := 1) (n := 2) (by norm_num)
  have hs3 : (fun E : ℝ ↦ s E - (E - E ^ 2 / 2)) =O[𝓝 0] (fun E : ℝ ↦ E ^ 3) := by
    have hrem : (fun E : ℝ ↦ E ^ 3 / 2 - 5 / 8 * E ^ 4) =O[𝓝 0] (fun E : ℝ ↦ E ^ 3) :=
      ((isBigO_refl (fun E : ℝ ↦ E ^ 3) (𝓝 0)).const_mul_left (1 / 2)).sub
        (h43.const_mul_left (5 / 8)) |>.congr' (Eventually.of_forall fun E ↦ by ring)
        (Eventually.of_forall fun _ ↦ rfl)
    exact ((hs4.trans h53).add hrem).congr'
      (Eventually.of_forall fun E ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  have hs2 : (fun E : ℝ ↦ s E - E) =O[𝓝 0] (fun E : ℝ ↦ E ^ 2) := by
    have hrem : (fun E : ℝ ↦ -(E ^ 2 / 2)) =O[𝓝 0] (fun E : ℝ ↦ E ^ 2) :=
      ((isBigO_refl (fun E : ℝ ↦ E ^ 2) (𝓝 0)).const_mul_left (-(1 / 2))).congr'
        (Eventually.of_forall fun E ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
    exact ((hs3.trans h32).add hrem).congr'
      (Eventually.of_forall fun E ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  have hs1 : s =O[𝓝 0] (fun E : ℝ ↦ E) :=
    ((hs2.trans h21).add (isBigO_refl (fun E : ℝ ↦ E) (𝓝 0))).congr'
      (Eventually.of_forall fun E ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  have hs_tend : Tendsto s (𝓝 0) (𝓝 0) := by
    have h := (contDiffOn_greenStretchIncrement.continuousOn.continuousAt
      (Ioi_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0))).tendsto
    rwa [greenStretchIncrement_zero] at h
  have hterm1 : (fun E : ℝ ↦ (s E) ^ 2 - (E ^ 2 - E ^ 3 + 5 / 4 * E ^ 4))
      =O[𝓝 0] (fun E : ℝ ↦ E ^ 5) := by
    refine (hs4.const_mul_left (-2)).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)] with E hE
    have hq := greenStretchIncrement_quad hE
    dsimp only [s]
    linarith [hq]
  have hexp_t2 : (fun t : ℝ ↦ Real.exp t - (1 + t)) =O[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
    have hcd : ContDiffAt ℝ (2 : ℕ) Real.exp 0 :=
      (Real.contDiff_exp.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    refine (isBigO_taylor_sub_of_contDiffAt (n := 1) hcd).congr'
      (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun t ↦ by simp)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, iteratedDeriv_one, Real.deriv_exp, Real.exp_zero, Nat.factorial,
      Nat.cast_one, sub_zero]
    ring
  have hexp_t1 : (fun t : ℝ ↦ Real.exp t - 1) =O[𝓝 0] (fun t : ℝ ↦ t) := by
    have hcd : ContDiffAt ℝ (1 : ℕ) Real.exp 0 :=
      (Real.contDiff_exp.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    refine (isBigO_taylor_sub_of_contDiffAt (n := 0) hcd).congr'
      (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun t ↦ by simp)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, Real.exp_zero, Nat.factorial, Nat.cast_one, sub_zero]
    ring
  have hexp_s_lin : (fun E : ℝ ↦ Real.exp (s E) - (1 + E)) =O[𝓝 0] (fun E : ℝ ↦ E ^ 2) :=
    (((hexp_t2.comp_tendsto hs_tend).trans (hs1.pow 2)).add hs2).congr'
      (Eventually.of_forall fun E ↦ by simp only [Function.comp_apply]; ring)
      (Eventually.of_forall fun _ ↦ rfl)
  have hs_cont0 : ContinuousAt s 0 :=
    contDiffOn_greenStretchIncrement.continuousOn.continuousAt
      (Ioi_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0))
  have hexp_s_bdd : (fun E : ℝ ↦ Real.exp (s E)) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    ((Real.continuous_exp.continuousAt (x := s 0)).comp hs_cont0).isBigO_one ℝ
  have hexp_2s_bdd : (fun E : ℝ ↦ Real.exp (2 * s E)) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (ContinuousAt.comp (g := Real.exp) (f := fun E ↦ 2 * s E)
      (Real.continuous_exp.continuousAt) (hs_cont0.const_mul 2)).isBigO_one ℝ
  have hexp_2s_1 : (fun E : ℝ ↦ Real.exp (2 * s E) - 1) =O[𝓝 0] (fun E : ℝ ↦ E) := by
    have h2s_tend : Tendsto (fun E : ℝ ↦ 2 * s E) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero] using hs_tend.const_mul 2
    exact (hexp_t1.comp_tendsto h2s_tend).trans (hs1.const_mul_left 2)
  have hs_cubed : (fun E : ℝ ↦ (s E) ^ 3 - (E ^ 3 - 3 / 2 * E ^ 4))
      =O[𝓝 0] (fun E : ℝ ↦ E ^ 5) := by
    have hlin : (fun E : ℝ ↦ E - E ^ 2 / 2) =O[𝓝 0] (fun E : ℝ ↦ E) :=
      ((isBigO_refl (fun E : ℝ ↦ E) (𝓝 0)).sub (h21.const_mul_left (1 / 2))).congr'
        (Eventually.of_forall fun E ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
    have h12 : (fun E : ℝ ↦ s E * (E - E ^ 2 / 2)) =O[𝓝 0] (fun E : ℝ ↦ E ^ 2) :=
      (hs1.mul hlin).congr' (Eventually.of_forall fun _ ↦ rfl)
        (Eventually.of_forall fun E ↦ (sq E).symm)
    have hfac2 : (fun E : ℝ ↦ (s E) ^ 2 + s E * (E - E ^ 2 / 2) + (E - E ^ 2 / 2) ^ 2)
        =O[𝓝 0] (fun E : ℝ ↦ E ^ 2) :=
      ((hs1.pow 2).add h12).add (hlin.pow 2)
    have hpart1 : (fun E : ℝ ↦ (s E) ^ 3 - (E - E ^ 2 / 2) ^ 3) =O[𝓝 0] (fun E : ℝ ↦ E ^ 5) :=
      (hs3.mul hfac2).congr' (Eventually.of_forall fun E ↦ by ring)
        (Eventually.of_forall fun E ↦ by ring)
    have hpart2 : (fun E : ℝ ↦ (E - E ^ 2 / 2) ^ 3 - (E ^ 3 - 3 / 2 * E ^ 4))
        =O[𝓝 0] (fun E : ℝ ↦ E ^ 5) := by
      have h65 : (fun E : ℝ ↦ E ^ 6) =O[𝓝 0] (fun E : ℝ ↦ E ^ 5) :=
        isBigO_pow_le_of_nhds_zero (by norm_num)
      exact (((isBigO_refl (fun E : ℝ ↦ E ^ 5) (𝓝 0)).const_mul_left (3 / 4)).sub
        (h65.const_mul_left (1 / 8))).congr'
        (Eventually.of_forall fun E ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
    exact (hpart1.add hpart2).congr'
      (Eventually.of_forall fun E ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  have hterm2 : (fun E : ℝ ↦ (s E) ^ 3 * Real.exp (s E) - (E ^ 3 - 1 / 2 * E ^ 4))
      =O[𝓝 0] (fun E : ℝ ↦ E ^ 5) := by
    have hp1 : (fun E : ℝ ↦ ((s E) ^ 3 - (E ^ 3 - 3 / 2 * E ^ 4)) * Real.exp (s E))
        =O[𝓝 0] (fun E : ℝ ↦ E ^ 5) :=
      (hs_cubed.mul hexp_s_bdd).congr' (Eventually.of_forall fun _ ↦ rfl)
        (Eventually.of_forall fun E ↦ by ring)
    have hpoly3 : (fun E : ℝ ↦ E ^ 3 - 3 / 2 * E ^ 4) =O[𝓝 0] (fun E : ℝ ↦ E ^ 3) :=
      (isBigO_refl (fun E : ℝ ↦ E ^ 3) (𝓝 0)).sub (h43.const_mul_left (3 / 2))
    have hp2 : (fun E : ℝ ↦ (E ^ 3 - 3 / 2 * E ^ 4) * (Real.exp (s E) - (1 + E)))
        =O[𝓝 0] (fun E : ℝ ↦ E ^ 5) :=
      (hpoly3.mul hexp_s_lin).congr' (Eventually.of_forall fun _ ↦ rfl)
        (Eventually.of_forall fun E ↦ by ring)
    have hp3 : (fun E : ℝ ↦ (E ^ 3 - 3 / 2 * E ^ 4) * (1 + E) - (E ^ 3 - 1 / 2 * E ^ 4))
        =O[𝓝 0] (fun E : ℝ ↦ E ^ 5) :=
      ((isBigO_refl (fun E : ℝ ↦ E ^ 5) (𝓝 0)).const_mul_left (-(3 / 2))).congr'
        (Eventually.of_forall fun E ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
    exact ((hp1.add hp2).add hp3).congr'
      (Eventually.of_forall fun E ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  have hterm3 : (fun E : ℝ ↦ (s E) ^ 4 * Real.exp (2 * s E) - E ^ 4)
      =O[𝓝 0] (fun E : ℝ ↦ E ^ 5) := by
    have hfac3 : (fun E : ℝ ↦ (s E) ^ 3 + (s E) ^ 2 * E + s E * E ^ 2 + E ^ 3)
        =O[𝓝 0] (fun E : ℝ ↦ E ^ 3) := by
      have h1 : (fun E : ℝ ↦ (s E) ^ 3) =O[𝓝 0] (fun E : ℝ ↦ E ^ 3) := hs1.pow 3
      have h2 : (fun E : ℝ ↦ (s E) ^ 2 * E) =O[𝓝 0] (fun E : ℝ ↦ E ^ 3) :=
        ((hs1.pow 2).mul (isBigO_refl (fun E : ℝ ↦ E) (𝓝 0))).congr'
          (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun E ↦ by ring)
      have h3 : (fun E : ℝ ↦ s E * E ^ 2) =O[𝓝 0] (fun E : ℝ ↦ E ^ 3) :=
        (hs1.mul (isBigO_refl (fun E : ℝ ↦ E ^ 2) (𝓝 0))).congr'
          (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun E ↦ by ring)
      exact ((h1.add h2).add h3).add (isBigO_refl (fun E : ℝ ↦ E ^ 3) (𝓝 0))
    have hs4_diff : (fun E : ℝ ↦ (s E) ^ 4 - E ^ 4) =O[𝓝 0] (fun E : ℝ ↦ E ^ 5) :=
      (hs2.mul hfac3).congr' (Eventually.of_forall fun E ↦ by ring)
        (Eventually.of_forall fun E ↦ by ring)
    have hp1 : (fun E : ℝ ↦ ((s E) ^ 4 - E ^ 4) * Real.exp (2 * s E))
        =O[𝓝 0] (fun E : ℝ ↦ E ^ 5) :=
      (hs4_diff.mul hexp_2s_bdd).congr' (Eventually.of_forall fun _ ↦ rfl)
        (Eventually.of_forall fun E ↦ by ring)
    have hp2 : (fun E : ℝ ↦ E ^ 4 * (Real.exp (2 * s E) - 1)) =O[𝓝 0] (fun E : ℝ ↦ E ^ 5) :=
      ((isBigO_refl (fun E : ℝ ↦ E ^ 4) (𝓝 0)).mul hexp_2s_1).congr'
        (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun E ↦ by ring)
    exact (hp1.add hp2).congr'
      (Eventually.of_forall fun E ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  refine (((hterm1.const_mul_left (μ / 2)).sub (hterm2.const_mul_left (a / 3))).add
    (hterm3.const_mul_left (b / 4))).congr' (Eventually.of_forall fun E ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  dsimp only [s]
  rw [greenLowerEnergy_def]
  ring

/-- Strict positivity of `\mathscr{U}_G(E)` for every nonzero admissible Green–Lagrange strain
`E > -1 / 2` whenever `b > 0` and `2 a^2 < 9 b \mu`. -/
theorem greenLowerEnergy_pos {μ a b : ℝ} (hb : 0 < b) (hpos : 2 * a ^ 2 < 9 * b * μ) :
    ∀ E > -1 / 2, E ≠ 0 → 0 < greenLowerEnergy μ a b E := by
  intro E hE hE0
  rw [greenLowerEnergy_eq_exp_mul_quartic]
  set s := greenStretchIncrement E
  have hs_ne : s ≠ 0 := by
    intro hs0
    have hq := greenStretchIncrement_quad hE
    dsimp only [s] at hs0
    rw [hs0] at hq
    exact hE0 (by linarith)
  have hr_ne : greenStrainMap E ≠ 0 := by
    rw [greenStrainMap_def]
    exact mul_ne_zero hs_ne (Real.exp_ne_zero s)
  have h9b : (0 : ℝ) < 9 * b := by positivity
  have hmin : 0 < μ / 2 - a ^ 2 / (9 * b) := by
    rw [sub_pos, div_lt_iff₀ h9b]
    linarith
  have hV_pos : 0 < quarticPotential μ a b (greenStrainMap E) := by
    have hfac : quarticPotential μ a b (greenStrainMap E) =
        (greenStrainMap E) ^ 2 *
          (μ / 2 - a / 3 * greenStrainMap E + b / 4 * (greenStrainMap E) ^ 2) := by
      rw [quarticPotential_def]; ring
    rw [hfac]
    exact mul_pos (sq_pos_of_ne_zero hr_ne)
      (lt_of_lt_of_le hmin ((quarticPotential_quadratic_min (μ := μ) (a := a) hb).1 _))
  exact mul_pos (Real.exp_pos _) hV_pos

/-- Unbounded growth of the Green–Lagrange lower-order energy as `F \to +\infty` whenever `b > 0`.
-/
theorem greenLowerEnergy_tendsto_atTop {μ a b : ℝ} (hb : 0 < b) :
    Tendsto (fun F : ℝ ↦ greenLowerEnergy μ a b ((F ^ 2 - 1) / 2)) atTop atTop := by
  have hr_top : Tendsto (fun F : ℝ ↦ (F - 1) * Real.exp (F - 1)) atTop atTop := by
    have hsub : Tendsto (fun F : ℝ ↦ F - 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-1) tendsto_id
    refine tendsto_atTop_mono' atTop ?_ hsub
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with F hF
    have hF1 : 0 ≤ F - 1 := by linarith
    calc F - 1 = (F - 1) * 1 := (mul_one _).symm
      _ ≤ (F - 1) * Real.exp (F - 1) := mul_le_mul_of_nonneg_left (Real.one_le_exp hF1) hF1
  have hquad_top : Tendsto (fun F : ℝ ↦
      μ / 2 - a / 3 * ((F - 1) * Real.exp (F - 1)) +
        b / 4 * ((F - 1) * Real.exp (F - 1)) ^ 2) atTop atTop := by
    have hshift : Tendsto (fun F : ℝ ↦ (F - 1) * Real.exp (F - 1) - 2 * a / (3 * b))
        atTop atTop :=
      tendsto_atTop_add_const_right atTop (-(2 * a / (3 * b))) hr_top
    have hsq : Tendsto (fun F : ℝ ↦ ((F - 1) * Real.exp (F - 1) - 2 * a / (3 * b)) ^ 2)
        atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp hshift
    have hscale : Tendsto (fun F : ℝ ↦
        (μ / 2 - a ^ 2 / (9 * b)) +
          b / 4 * ((F - 1) * Real.exp (F - 1) - 2 * a / (3 * b)) ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left atTop (μ / 2 - a ^ 2 / (9 * b))
        (Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < b / 4) hsq)
    refine hscale.congr fun F ↦ ?_
    field_simp [hb.ne']; ring
  refine tendsto_atTop_mono' atTop ?_ hquad_top
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    hquad_top.eventually (eventually_ge_atTop (0 : ℝ))] with F hF hq
  have hF_pos : 0 < F := by linarith
  have hs : greenStretchIncrement ((F ^ 2 - 1) / 2) = F - 1 :=
    greenStretchIncrement_of_stretch hF_pos
  have hrew : greenLowerEnergy μ a b ((F ^ 2 - 1) / 2) =
      (F - 1) ^ 2 * (μ / 2 - a / 3 * ((F - 1) * Real.exp (F - 1)) +
        b / 4 * ((F - 1) * Real.exp (F - 1)) ^ 2) := by
    rw [greenLowerEnergy_def, hs]
    have hexp2 : Real.exp (2 * (F - 1)) = (Real.exp (F - 1)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hexp2]; ring
  rw [hrew]
  have hsq_ge : 1 ≤ (F - 1) ^ 2 := by nlinarith
  nlinarith

/-- Finite collapse limit of the Green–Lagrange lower-order energy as `F \to 0^+`:
`\mathscr{U}_G((F^2 - 1) / 2) \to \frac{\mu}{2} + \frac{a}{3} e^{-1} + \frac{b}{4} e^{-2}`. -/
theorem greenLowerEnergy_tendsto_collapse (μ a b : ℝ) :
    Tendsto (fun F : ℝ ↦ greenLowerEnergy μ a b ((F ^ 2 - 1) / 2)) (𝓝[>] 0)
      (𝓝 (μ / 2 + a / 3 * Real.exp (-1) + b / 4 * Real.exp (-2))) := by
  let g : ℝ → ℝ := fun F ↦
    μ / 2 * (F - 1) ^ 2 - a / 3 * (F - 1) ^ 3 * Real.exp (F - 1) +
      b / 4 * (F - 1) ^ 4 * Real.exp (2 * (F - 1))
  have hg_cont : Continuous g := by
    dsimp only [g]
    have hsub : Continuous (fun F : ℝ ↦ F - 1) := continuous_id.sub continuous_const
    exact ((continuous_const.mul (hsub.pow 2)).sub
      ((continuous_const.mul (hsub.pow 3)).mul (Real.continuous_exp.comp hsub))).add
      ((continuous_const.mul (hsub.pow 4)).mul
        (Real.continuous_exp.comp (continuous_const.mul hsub)))
  have hg0 : g 0 = μ / 2 + a / 3 * Real.exp (-1) + b / 4 * Real.exp (-2) := by
    dsimp only [g]
    norm_num
  have htend : Tendsto g (𝓝[>] 0) (𝓝 (μ / 2 + a / 3 * Real.exp (-1) + b / 4 * Real.exp (-2))) := by
    rw [← hg0]
    exact (hg_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with F hF
  rw [greenLowerEnergy_def, greenStretchIncrement_of_stretch hF]

/-! ### Section 4.6 & 4.8: Explicit Lambert `W_0` Solitary-Wave Profiles and Decay -/

/-- Explicit Green–Lagrange stretch-increment profile `s_c(z) = W_0(r_{G,c}(z))`. -/
noncomputable def greenStretchIncrementProfile (μc a b κG z₀ z : ℝ) : ℝ :=
  Real.lambertW (quarticProfile μc a b κG z₀ z)

lemma greenStretchIncrementProfile_def (μc a b κG z₀ z : ℝ) :
    greenStretchIncrementProfile μc a b κG z₀ z =
      Real.lambertW (quarticProfile μc a b κG z₀ z) := by
  rfl

/-- Explicit Green–Lagrange stretch profile `F_{G,c}(z) = 1 + W_0(r_{G,c}(z))`. -/
noncomputable def greenStretchProfile (μc a b κG z₀ z : ℝ) : ℝ :=
  1 + Real.lambertW (quarticProfile μc a b κG z₀ z)

lemma greenStretchProfile_def (μc a b κG z₀ z : ℝ) :
    greenStretchProfile μc a b κG z₀ z =
      1 + Real.lambertW (quarticProfile μc a b κG z₀ z) := by
  rfl

/-- Explicit Green–Lagrange strain profile
`E_c(z) = W_0(r_{G,c}(z)) + \frac{1}{2} W_0(r_{G,c}(z))^2`. -/
noncomputable def greenStrainProfile (μc a b κG z₀ z : ℝ) : ℝ :=
  let w := Real.lambertW (quarticProfile μc a b κG z₀ z)
  w + w ^ 2 / 2

lemma greenStrainProfile_def (μc a b κG z₀ z : ℝ) :
    greenStrainProfile μc a b κG z₀ z =
      Real.lambertW (quarticProfile μc a b κG z₀ z) +
        (Real.lambertW (quarticProfile μc a b κG z₀ z)) ^ 2 / 2 := by
  rfl

/-- Algebraic compatibility `\eta_2(F_{G,c}(z)) = E_c(z)` between the explicit Green–Lagrange
stretch and strain profiles. -/
lemma greenLagrangeNormalizedStrain_eta_greenStretchProfile (μc a b κG z₀ z : ℝ) :
    greenLagrangeNormalizedStrain.η (greenStretchProfile μc a b κG z₀ z) =
      greenStrainProfile μc a b κG z₀ z := by
  rw [greenLagrangeNormalizedStrain_η, greenStretchProfile_def, greenStrainProfile_def]
  ring

/-- Compressive admissibility criterion for the Green–Lagrange quartic model: under `b > 0` and
positive discriminant `4 a^2 / 9 - 2 b \mu_c > 0`, the amplitude bound `\widehat{r}_*(c) < e^{-1}`
holds automatically whenever `2 |a| / 3 \le b / e`, and when `b / e < 2 |a| / 3` it is equivalent
to `\mu_c < 2 |a| / (3 e) - b / (2 e^2)`. -/
theorem green_compressive_amplitude_iff {μc a b : ℝ}
    (hb : 0 < b) (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * μc) :
    (2 * |a| / 3 ≤ b / Real.exp 1 → quarticAmplitude μc a b < Real.exp (-1)) ∧
    (b / Real.exp 1 < 2 * |a| / 3 →
      (quarticAmplitude μc a b < Real.exp (-1) ↔
        μc < 2 * |a| / (3 * Real.exp 1) - b / (2 * Real.exp 1 ^ 2))) := by
  set δ := quarticDelta a b μc
  set e := Real.exp 1
  have he : 0 < e := Real.exp_pos 1
  have hδ : 0 < δ := by dsimp only [δ]; rw [quarticDelta_def]; exact Real.sqrt_pos.mpr hΔ
  have hδ_sq : δ ^ 2 = 4 * a ^ 2 / 9 - 2 * b * μc := by
    dsimp only [δ]; rw [quarticDelta_def]; exact Real.sq_sqrt hΔ.le
  have hden0 : 0 < 2 * |a| / 3 + δ := by
    have h0 : (0 : ℝ) ≤ 2 * |a| / 3 := by positivity
    linarith
  have hamp_eq : quarticAmplitude μc a b = (2 * |a| / 3 - δ) / b := by
    rw [quarticAmplitude_def, div_eq_div_iff hden0.ne' hb.ne']
    nlinarith [hδ_sq, sq_abs a]
  have hexp_inv : Real.exp (-1) = e⁻¹ := Real.exp_neg 1
  have hiff_lin : quarticAmplitude μc a b < Real.exp (-1) ↔ 2 * |a| / 3 - b / e < δ := by
    rw [hamp_eq, hexp_inv, div_lt_iff₀ hb]
    have hbe : e⁻¹ * b = b / e := by rw [div_eq_mul_inv, mul_comm]
    rw [hbe]
    constructor <;> intro h <;> linarith
  refine ⟨fun hle ↦ hiff_lin.mpr (by linarith), fun hgt ↦ ?_⟩
  rw [hiff_lin]
  have hpos_lhs : 0 < 2 * |a| / 3 - b / e := sub_pos.mpr hgt
  have hsq_iff : 2 * |a| / 3 - b / e < δ ↔ (2 * |a| / 3 - b / e) ^ 2 < δ ^ 2 := by
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [hsq_iff, hδ_sq]
  have halg : (2 * |a| / 3 - b / e) ^ 2 < 4 * a ^ 2 / 9 - 2 * b * μc ↔
      2 * b * μc < 2 * b * (2 * |a| / (3 * e) - b / (2 * e ^ 2)) := by
    have hid : (2 * |a| / 3 - b / e) ^ 2 =
        4 * a ^ 2 / 9 - 2 * b * (2 * |a| / (3 * e) - b / (2 * e ^ 2)) := by
      have hsqa : |a| ^ 2 = a ^ 2 := sq_abs a
      field_simp [he.ne']
      nlinarith [hsqa]
    rw [hid]
    constructor <;> intro h <;> linarith
  rw [halg]
  have h2b : 0 < 2 * b := by positivity
  exact mul_lt_mul_iff_right₀ h2b

/-- Wave-speed formulation of the Green–Lagrange compressive amplitude condition when `b > 0`,
`4 a^2 / 9 - 2 b (\mu - \rho_0 c^2) > 0`, and `b / e < 2 |a| / 3`. -/
theorem green_compressive_speed_iff {μ a b ρ₀ c : ℝ}
    (hb : 0 < b) (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * (μ - ρ₀ * c ^ 2))
    (hab : b / Real.exp 1 < 2 * |a| / 3) :
    quarticAmplitude (μ - ρ₀ * c ^ 2) a b < Real.exp (-1) ↔
      μ - 2 * |a| / (3 * Real.exp 1) + b / (2 * Real.exp 1 ^ 2) < ρ₀ * c ^ 2 := by
  rw [(green_compressive_amplitude_iff hb hΔ).2 hab]
  constructor <;> intro h <;> linarith

private lemma quarticProfile_abs_le_amplitude {μc a b κG z₀ : ℝ}
    (hμc : 0 < μc) (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * μc) (z : ℝ) :
    |quarticProfile μc a b κG z₀ z| ≤ quarticAmplitude μc a b := by
  have hδ : 0 < quarticDelta a b μc := by rw [quarticDelta_def]; exact Real.sqrt_pos.mpr hΔ
  have hden0 : 0 < 2 * |a| / 3 + quarticDelta a b μc := by
    have h0 : (0 : ℝ) ≤ 2 * |a| / 3 := by positivity
    linarith
  have hcosh : 1 ≤ Real.cosh (quarticDecayRate μc κG * (z - z₀)) := Real.one_le_cosh _
  have hden_pos :
      0 < 2 * |a| / 3 + quarticDelta a b μc * Real.cosh (quarticDecayRate μc κG * (z - z₀)) := by
    nlinarith
  rw [quarticProfile_def, abs_mul, abs_quarticSign, one_mul,
    abs_of_pos (div_pos (by linarith) hden_pos), quarticAmplitude_def]
  exact div_le_div_of_nonneg_left (by linarith) hden0 (by nlinarith)

/-- Tensile Green–Lagrange solitary-wave profiles (`a > 0`) are automatically admissible and
satisfy `F_{G,c}(z) > 1` everywhere. -/
theorem greenProfile_admissible_tensile {μc a b κG z₀ : ℝ}
    (hμc : 0 < μc) (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * μc) (ha : 0 < a) :
    ∀ z : ℝ, 1 < greenStretchProfile μc a b κG z₀ z := fun z ↦ by
  rw [greenStretchProfile_def]
  have hpos : 0 < quarticProfile μc a b κG z₀ z :=
    (quarticProfile_sign (κ := κG) (z₀ := z₀) hμc hΔ).1 ha z
  linarith [Real.lambertW_pos hpos]

/-- Compressive Green–Lagrange solitary-wave profiles (`a < 0`) with peak amplitude
`\widehat{r}_*(c) < e^{-1}` stay above the Lambert branch point `-e^{-1}` and satisfy
`0 < F_{G,c}(z) < 1` everywhere. -/
theorem greenProfile_admissible_compressive {μc a b κG z₀ : ℝ}
    (hμc : 0 < μc) (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * μc) (ha : a < 0)
    (hamp : quarticAmplitude μc a b < Real.exp (-1)) :
    ∀ z : ℝ, 0 < greenStretchProfile μc a b κG z₀ z ∧
      greenStretchProfile μc a b κG z₀ z < 1 := by
  intro z
  have hneg : quarticProfile μc a b κG z₀ z < 0 :=
    (quarticProfile_sign (κ := κG) (z₀ := z₀) hμc hΔ).2 ha z
  have hle : |quarticProfile μc a b κG z₀ z| ≤ quarticAmplitude μc a b :=
    quarticProfile_abs_le_amplitude hμc hΔ z
  rw [abs_of_neg hneg] at hle
  have hgt : -Real.exp (-1) < quarticProfile μc a b κG z₀ z := by linarith
  have hW_gt : -1 < Real.lambertW (quarticProfile μc a b κG z₀ z) := Real.lambertW_neg_one_lt hgt
  have hW_lt : Real.lambertW (quarticProfile μc a b κG z₀ z) < 0 := by
    rw [← Real.lambertW_zero]
    exact Real.lambertW_strictMonoOn hgt.le (neg_lt_zero.mpr (Real.exp_pos (-1))).le hneg
  rw [greenStretchProfile_def]
  exact ⟨by linarith, by linarith⟩

private lemma quarticProfile_gt_branch {μc a b κG z₀ : ℝ}
    (hμc : 0 < μc) (hb : 0 < b) (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * μc)
    (hamp : a < 0 → quarticAmplitude μc a b < Real.exp (-1)) (z : ℝ) :
    -Real.exp (-1) < quarticProfile μc a b κG z₀ z := by
  have ha_ne : a ≠ 0 := fun h0 ↦ by subst h0; nlinarith
  rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
  · have hneg : quarticProfile μc a b κG z₀ z < 0 :=
      (quarticProfile_sign (κ := κG) (z₀ := z₀) hμc hΔ).2 ha_neg z
    have hle := quarticProfile_abs_le_amplitude (κG := κG) (z₀ := z₀) hμc hΔ z
    rw [abs_of_neg hneg] at hle
    linarith [hamp ha_neg]
  · have hpos : 0 < quarticProfile μc a b κG z₀ z :=
      (quarticProfile_sign (κ := κG) (z₀ := z₀) hμc hΔ).1 ha_pos z
    linarith [Real.exp_pos (-1)]

/-- Turning-point verification for the Green–Lagrange model with explicit lower-order energy
`\mathscr{U}_G` under the homoclinic speed window and compressive amplitude bound. -/
theorem green_turning_point {μ a b ρ₀ c : ℝ}
    (hμc : 0 < μ - ρ₀ * c ^ 2) (hb : 0 < b)
    (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * (μ - ρ₀ * c ^ 2))
    (hamp : a < 0 → quarticAmplitude (μ - ρ₀ * c ^ 2) a b < Real.exp (-1)) :
    let σ := quarticSign a
    let w := Real.lambertW (σ * quarticAmplitude (μ - ρ₀ * c ^ 2) a b)
    let A := σ * (w + w ^ 2 / 2)
    (σ = 1 ∨ σ = -1) ∧
    0 < A ∧
    uIcc 0 (σ * A) ⊆ greenLagrangeNormalizedStrain.range ∧
    (∀ s ∈ Ioo 0 A,
      0 < effectivePotential greenLagrangeNormalizedStrain (greenLowerEnergy μ a b) ρ₀ c
        (σ * s)) ∧
    effectivePotential greenLagrangeNormalizedStrain (greenLowerEnergy μ a b) ρ₀ c (σ * A) = 0 ∧
    deriv (fun s ↦
      effectivePotential greenLagrangeNormalizedStrain (greenLowerEnergy μ a b) ρ₀ c (σ * s))
      A < 0 := by
  intro σ w A
  let S := greenLagrangeNormalizedStrain
  let V := quarticPotential μ a b
  set μc := μ - ρ₀ * c ^ 2
  set Rstar := quarticAmplitude μc a b
  have ha_ne : a ≠ 0 := fun h0 ↦ by subst h0; nlinarith
  have hσ2 : σ * σ = 1 := quarticSign_mul_self a
  rcases quartic_transformedPotential_turning_point hμc hb hΔ with
    ⟨hσ, hRstar_pos, hpos, hzero, hneg⟩
  have hσR_gt : -Real.exp (-1) < σ * Rstar := by
    rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
    · have hσn : σ = -1 := quarticSign_of_neg ha_neg
      rw [hσn, neg_one_mul]
      linarith [hamp ha_neg]
    · have hσp : σ = 1 := quarticSign_of_pos ha_pos
      rw [hσp, one_mul]
      linarith [Real.exp_pos (-1)]
  have hw_gt : -1 < w := Real.lambertW_neg_one_lt hσR_gt
  have hσA_eq : σ * A = w + w ^ 2 / 2 := by
    dsimp only [A]
    rw [← mul_assoc, hσ2, one_mul]
  have hσA_mem : σ * A ∈ S.range := by
    rw [greenLagrangeNormalizedStrain_range, mem_Ioi, hσA_eq]
    have hsq : 0 < (1 + w) ^ 2 := sq_pos_of_pos (by linarith)
    linarith
  have hA_pos : 0 < A := by
    dsimp only [A]
    rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
    · have hσn : σ = -1 := quarticSign_of_neg ha_neg
      have hσR_neg : σ * Rstar < 0 := by rw [hσn]; linarith
      have hw_neg : w < 0 := by
        dsimp only [w]
        rw [← Real.lambertW_zero]
        exact Real.lambertW_strictMonoOn hσR_gt.le
          (neg_lt_zero.mpr (Real.exp_pos (-1))).le hσR_neg
      rw [hσn]
      nlinarith
    · have hσp : σ = 1 := quarticSign_of_pos ha_pos
      have hσR_pos : 0 < σ * Rstar := by rw [hσp]; linarith
      have hw_pos : 0 < w := Real.lambertW_pos hσR_pos
      rw [hσp]
      nlinarith
  have hR_image : canonicalStrainMap S '' S.range = Ioi (-Real.exp (-1)) := by
    rw [← image_greenStrainMap, ← greenLagrangeNormalizedStrain_range]
    exact image_congr fun E hE ↦ (greenStrainMap_eq_canonicalStrainMap E hE).symm
  have him : uIcc 0 (σ * Rstar) ⊆ canonicalStrainMap S '' S.range := by
    rw [hR_image]
    exact ordConnected_Ioi.uIcc_subset (neg_lt_zero.mpr (Real.exp_pos (-1))) hσR_gt
  rcases pullback_turning_point_transfer S V hσ hRstar_pos him hpos hzero hneg with
    ⟨A', ⟨_, hsegA', hRA', hqpos', hqzero', hqneg'⟩, _⟩
  have hRA : canonicalStrainMap S (σ * A) = σ * Rstar := by
    rw [← greenStrainMap_eq_canonicalStrainMap (σ * A) hσA_mem, greenStrainMap_def]
    have hs_eq : greenStretchIncrement (σ * A) = w := by
      rw [greenStretchIncrement_def, hσA_eq]
      have h1 : 1 + 2 * (w + w ^ 2 / 2) = (1 + w) ^ 2 := by ring
      rw [h1, Real.sqrt_sq (by linarith)]
      ring
    rw [hs_eq]
    exact Real.lambertW_mul_exp hσR_gt.le
  have hA'_eq : A' = A := by
    have heq : σ * A' = σ * A :=
      (canonicalStrainMap_strictMonoOn S).injOn (hsegA' right_mem_uIcc) hσA_mem
        (hRA'.trans hRA.symm)
    calc A' = σ * (σ * A') := by rw [← mul_assoc, hσ2, one_mul]
      _ = σ * (σ * A) := by rw [heq]
      _ = A := by rw [← mul_assoc, hσ2, one_mul]
  subst hA'_eq
  have heq_on : ∀ s : ℝ, σ * s ∈ S.range →
      pullbackEnergy S V (σ * s) - ρ₀ * c ^ 2 / 2 * (S.inv (σ * s) - 1) ^ 2 =
      effectivePotential S (greenLowerEnergy μ a b) ρ₀ c (σ * s) := fun s hs ↦ by
    rw [effectivePotential_def]
    have hs' : -1 / 2 < σ * s := by rwa [greenLagrangeNormalizedStrain_range, mem_Ioi] at hs
    rw [greenLowerEnergy_eq_pullback μ a b (σ * s) hs']
  refine ⟨hσ, hA_pos, hsegA', fun s hs ↦ ?_, ?_, ?_⟩
  · have hmem : σ * s ∈ S.range := by
      apply hsegA'
      dsimp only [σ]
      rcases hσ with h1 | h2
      · rw [h1, one_mul, one_mul, uIcc_of_le hA_pos.le]; exact ⟨hs.1.le, hs.2.le⟩
      · rw [h2, neg_one_mul, neg_one_mul, uIcc_of_ge (by linarith)]
        exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [← heq_on s hmem]
    exact hqpos' s hs
  · rw [← heq_on A hσA_mem]
    exact hqzero'
  · have hev : (fun s ↦ pullbackEnergy S V (σ * s) - ρ₀ * c ^ 2 / 2 * (S.inv (σ * s) - 1) ^ 2)
        =ᶠ[𝓝 A] fun s ↦ effectivePotential S (greenLowerEnergy μ a b) ρ₀ c (σ * s) := by
      filter_upwards [((continuous_const.mul continuous_id).continuousAt).eventually
        (S.isOpen_range.mem_nhds hσA_mem)] with s hs
      exact heq_on s hs
    rwa [← hev.deriv_eq]

/-- Complete solitary-wave verification and exact identification for the explicit Lambert `W_0`
Green–Lagrange profile: under subsonic speed `\mu_c = \mu - \rho_0 c^2 > 0`, `b > 0`,
`4 a^2 / 9 - 2 b \mu_c > 0`, and compressive amplitude bound `\widehat{r}_*(c) < e^{-1}` when
`a < 0`, the explicit centered strain and stretch profiles `E_c` and `F_{G,c}` coincide
identically with the unique solitary wave produced by the general turning-point criterion, solve
the full dynamic second-gradient PDE with positive stretch and orientation-preserving bijective
motion, have finite total mechanical energy and a nonzero signed displacement offset, and are
unique up to translation and additive displacement constant. -/
theorem greenProfile_solitary_wave {μ a b ρ₀ c κG : ℝ}
    (hκ : 0 < κG) (hμc : 0 < μ - ρ₀ * c ^ 2) (hb : 0 < b)
    (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * (μ - ρ₀ * c ^ 2))
    (hamp : a < 0 → quarticAmplitude (μ - ρ₀ * c ^ 2) a b < Real.exp (-1)) :
    let μc := μ - ρ₀ * c ^ 2
    let σ := quarticSign a
    let w := Real.lambertW (σ * quarticAmplitude μc a b)
    let A := σ * (w + w ^ 2 / 2)
    let q : ℝ → ℝ := fun s ↦
      effectivePotential greenLagrangeNormalizedStrain (greenLowerEnergy μ a b) ρ₀ c (σ * s)
    let E : ℝ → ℝ := greenStrainProfile μc a b κG 0
    let F : ℝ → ℝ := greenStretchProfile μc a b κG 0
    let disp : ℝ → ℝ :=
      centeredDisplacementProfile greenLagrangeNormalizedStrain (greenLowerEnergy μ a b)
        ρ₀ c κG σ A 0
    A = |E 0| ∧
    (∀ z, E z = centeredStrainProfile σ κG q A z) ∧
    (∀ z, F z = centeredStretchProfile greenLagrangeNormalizedStrain (greenLowerEnergy μ a b)
      ρ₀ c κG σ A z) ∧
    IsMatchedTravelingSolitaryWave greenLagrangeNormalizedStrain (greenLowerEnergy μ a b)
      ρ₀ c κG disp ∧
    ContDiff ℝ (⊤ : ℕ∞) disp ∧
    (¬ ∃ C : ℝ, ∀ z, disp z = C) ∧
    (∀ z, 1 + deriv disp z = F z) ∧
    (∀ z, 0 < F z) ∧
    (∀ z, greenLagrangeNormalizedStrain.η (F z) = E z) ∧
    (∀ t : ℝ, StrictMono (fun X ↦ X + disp (X - c * t)) ∧
      Function.Bijective (fun X ↦ X + disp (X - c * t))) ∧
    Integrable (fun z ↦ ρ₀ * c ^ 2 / 2 * (F z - 1) ^ 2 +
      κG / 2 * (deriv E z) ^ 2 + greenLowerEnergy μ a b (E z)) volume ∧
    Tendsto disp atBot (𝓝 0) ∧
    Tendsto disp atTop (𝓝 (∫ y, (F y - 1))) ∧
    0 < σ * ∫ y, (F y - 1) ∧
    (∀ disp₂ : ℝ → ℝ,
      IsMatchedTravelingSolitaryWave greenLagrangeNormalizedStrain (greenLowerEnergy μ a b)
        ρ₀ c κG disp₂ →
      (¬ ∃ C : ℝ, ∀ z, disp₂ z = C) →
      (∀ z, greenLagrangeNormalizedStrain.η (1 + deriv disp₂ z) ∈ uIcc 0 (σ * A)) →
      ∃ z₀ C₀ : ℝ, ∀ z, disp₂ (z + z₀) = disp z + C₀) := by
  intro μc σ w A q E F disp
  let S := greenLagrangeNormalizedStrain
  let U := greenLowerEnergy μ a b
  have hσ2 : σ * σ = 1 := quarticSign_mul_self a
  have hU_cd : ContDiffOn ℝ (⊤ : ℕ∞) U S.range := by
    rw [greenLagrangeNormalizedStrain_range]
    exact greenLowerEnergy_contDiffOn μ a b
  obtain ⟨hU0, hU'0, hU''0⟩ := greenLowerEnergy_reference μ a b
  obtain ⟨hσ, hA_pos, hseg, hq_pos, hq_A, hq'_A⟩ :=
    green_turning_point hμc hb hΔ hamp
  let r : ℝ → ℝ := quarticProfile μc a b κG 0
  have hr_gt : ∀ z : ℝ, -Real.exp (-1) < r z :=
    quarticProfile_gt_branch hμc hb hΔ hamp
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ Real.lambertW (r z)) :=
    contDiffOn_lambertW.comp_contDiff (quarticProfile_contDiff hΔ) hr_gt
  have hE_cd : ContDiff ℝ (⊤ : ℕ∞) E := by
    have hfun : E = fun z ↦ Real.lambertW (r z) + (Real.lambertW (r z)) ^ 2 / 2 :=
      funext (greenStrainProfile_def μc a b κG 0)
    rw [hfun]
    exact hw_cd.add ((hw_cd.pow 2).div_const 2)
  have hE_mem : ∀ z : ℝ, E z ∈ S.range := fun z ↦ by
    rw [greenLagrangeNormalizedStrain_range, mem_Ioi]
    dsimp only [E]; rw [greenStrainProfile_def]
    have hw_gt : -1 < Real.lambertW (r z) := Real.lambertW_neg_one_lt (hr_gt z)
    have hsq : 0 < (1 + Real.lambertW (r z)) ^ 2 := sq_pos_of_pos (by linarith)
    linarith
  have hr0 : r 0 = σ * quarticAmplitude μc a b := by
    dsimp only [r, σ]
    rw [quarticProfile_def, quarticAmplitude_def]
    simp
  have hE0 : E 0 = σ * A := by
    dsimp only [E, A]
    rw [greenStrainProfile_def, ← mul_assoc, hσ2, one_mul]
    change Real.lambertW (r 0) + (Real.lambertW (r 0)) ^ 2 / 2 = w + w ^ 2 / 2
    rw [hr0]
  have hA_abs : A = |E 0| := by
    rw [hE0, abs_mul, abs_quarticSign, one_mul, abs_of_pos hA_pos]
  have hE_even : ∀ z : ℝ, E (-z) = E z := fun z ↦ by
    dsimp only [E]
    rw [greenStrainProfile_def, greenStrainProfile_def, quarticProfile_even_centered]
  have hE'_0 : deriv E 0 = 0 := by
    have h0 : HasDerivAt E (deriv E (-(0 : ℝ))) (-(0 : ℝ)) :=
      (hE_cd.differentiable (by simp) (-(0 : ℝ))).hasDerivAt
    have hd : HasDerivAt (fun x ↦ E (-x)) (-deriv E 0) 0 := by
      simpa only [Function.comp_def, neg_zero, mul_neg_one] using
        h0.comp 0 (hasDerivAt_neg (0 : ℝ))
    have hfun : (fun x ↦ E (-x)) = E := funext hE_even
    rw [hfun] at hd
    linarith [hd.deriv]
  have hRE : ∀ z : ℝ, canonicalStrainMap S (E z) = r z := fun z ↦ by
    rw [← greenStrainMap_eq_canonicalStrainMap (E z) (hE_mem z), greenStrainMap_def]
    have hw_gt : -1 < Real.lambertW (r z) := Real.lambertW_neg_one_lt (hr_gt z)
    have hs_eq : greenStretchIncrement (E z) = Real.lambertW (r z) := by
      dsimp only [E]
      rw [greenStretchIncrement_def, greenStrainProfile_def]
      have h1 : 1 + 2 * (Real.lambertW (r z) + (Real.lambertW (r z)) ^ 2 / 2) =
          (1 + Real.lambertW (r z)) ^ 2 := by ring
      rw [h1, Real.sqrt_sq (by linarith)]
      ring
    rw [hs_eq]
    exact Real.lambertW_mul_exp (hr_gt z).le
  have hE_fi : ∀ z : ℝ,
      κG / 2 * (deriv E z) ^ 2 = effectivePotential S U ρ₀ c (E z) := fun z ↦ by
    have hfi_r := quarticProfile_first_integral (z₀ := 0) hμc hκ hΔ z
    have hcomp_eq : (fun x ↦ canonicalStrainMap S (E x)) = r := funext hRE
    have hiff := transformed_first_integral_iff S (quarticPotential μ a b) ρ₀ c κG
      (hE_cd.differentiable (by simp) z) (hE_mem z)
    rw [hcomp_eq, hRE z] at hiff
    have hE_gt : -1 / 2 < E z := by
      have hm := hE_mem z
      rwa [greenLagrangeNormalizedStrain_range, mem_Ioi] at hm
    dsimp only [U]
    rw [effectivePotential_def, greenLowerEnergy_eq_pullback μ a b (E z) hE_gt]
    exact hiff.mp hfi_r
  have hQ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (effectivePotential S U ρ₀ c) S.range :=
    contDiffOn_effectivePotential S ρ₀ c hU_cd
  have hE_ode_ne : ∀ z : ℝ, z ≠ 0 →
      κG * iteratedDeriv 2 E z = deriv (effectivePotential S U ρ₀ c) (E z) := by
    intro z hz
    have hE1 : HasDerivAt E (deriv E z) z := (hE_cd.differentiable (by simp) z).hasDerivAt
    have hE2 : HasDerivAt (deriv E) (iteratedDeriv 2 E z) z := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hE_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).deriv'
        (n := 1)).differentiable (by simp) z |>.hasDerivAt
    have hQ_at : HasDerivAt (effectivePotential S U ρ₀ c)
        (deriv (effectivePotential S U ρ₀ c) (E z)) (E z) :=
      ((hQ_cd.contDiffAt (S.isOpen_range.mem_nhds (hE_mem z))).differentiableAt
        (by simp)).hasDerivAt
    have hLHS_d : HasDerivAt (fun x ↦ κG / 2 * (deriv E x) ^ 2)
        (κG * deriv E z * iteratedDeriv 2 E z) z := by
      convert (hE2.fun_pow 2).const_mul (κG / 2) using 1
      norm_num; ring
    have hRHS_d : HasDerivAt (fun x ↦ effectivePotential S U ρ₀ c (E x))
        (deriv (effectivePotential S U ρ₀ c) (E z) * deriv E z) z :=
      hQ_at.comp z hE1
    have hfun_fi : (fun x ↦ κG / 2 * (deriv E x) ^ 2) =
        fun x ↦ effectivePotential S U ρ₀ c (E x) := funext hE_fi
    rw [hfun_fi] at hLHS_d
    have hmul_eq : κG * deriv E z * iteratedDeriv 2 E z =
        deriv (effectivePotential S U ρ₀ c) (E z) * deriv E z :=
      hLHS_d.unique hRHS_d
    have hE'_ne : deriv E z ≠ 0 := by
      obtain ⟨-, -, -, -, hlt_amp⟩ := quarticAmplitude_eq (κ := κG) (z₀ := 0) hμc hb hκ hΔ
      obtain ⟨-, -, hV_pos, -, -⟩ := quartic_transformedPotential_turning_point hμc hb hΔ
      have ha_ne : a ≠ 0 := fun h0 ↦ by subst h0; nlinarith
      have hr_ne : r z ≠ 0 := by
        rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
        · exact ((quarticProfile_sign (κ := κG) (z₀ := 0) hμc hΔ).2 ha_neg z).ne
        · exact ((quarticProfile_sign (κ := κG) (z₀ := 0) hμc hΔ).1 ha_pos z).ne'
      have hσr_eq : σ * |r z| = r z := by
        rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
        · have hneg := (quarticProfile_sign (κ := κG) (z₀ := 0) hμc hΔ).2 ha_neg z
          rw [show σ = -1 from quarticSign_of_neg ha_neg, abs_of_neg hneg]; ring
        · have hpos := (quarticProfile_sign (κ := κG) (z₀ := 0) hμc hΔ).1 ha_pos z
          rw [show σ = 1 from quarticSign_of_pos ha_pos, abs_of_pos hpos, one_mul]
      have hQtilde_pos : 0 < transformedPotential (quarticPotential μ a b) ρ₀ c (r z) := by
        rw [← hσr_eq]
        exact hV_pos |r z| ⟨abs_pos.mpr hr_ne, hlt_amp z hz⟩
      have hE_gt : -1 / 2 < E z := by
        have hm := hE_mem z
        rwa [greenLagrangeNormalizedStrain_range, mem_Ioi] at hm
      have hQ_pos : 0 < effectivePotential S U ρ₀ c (E z) := by
        dsimp only [U]
        rw [effectivePotential_def, greenLowerEnergy_eq_pullback μ a b (E z) hE_gt,
          effectivePotential_pullback_eq S (quarticPotential μ a b) ρ₀ c (hE_mem z), hRE z]
        exact div_pos hQtilde_pos (sq_pos_of_pos (canonicalStrainMap_deriv_pos S (E z) (hE_mem z)))
      intro h0
      have hfi_z := hE_fi z
      rw [h0, zero_pow two_ne_zero, mul_zero] at hfi_z
      linarith
    have hfac : (κG * iteratedDeriv 2 E z - deriv (effectivePotential S U ρ₀ c) (E z)) *
        deriv E z = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hE'_ne)
  have hE_ode : ∀ z : ℝ,
      κG * iteratedDeriv 2 E z = deriv (effectivePotential S U ρ₀ c) (E z) := fun z ↦ by
    by_cases hz : z = 0
    · subst hz
      have hLHS_cont : ContinuousAt (fun x ↦ κG * iteratedDeriv 2 E x) 0 := by
        have h2 : Continuous (iteratedDeriv 2 E) := by
          have heq : iteratedDeriv 2 E = deriv (deriv E) := by
            ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]
          rw [heq]
          exact (((hE_cd.of_le (by simp : (3 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).deriv'
            (n := 2)).deriv' (n := 1)).continuous
        exact (continuous_const.mul h2).continuousAt
      have hRHS_cont : ContinuousAt (fun x ↦ deriv (effectivePotential S U ρ₀ c) (E x)) 0 := by
        have hQ'_cont : ContinuousAt (deriv (effectivePotential S U ρ₀ c)) (E 0) :=
          (hQ_cd.deriv_of_isOpen S.isOpen_range (m := (⊤ : ℕ∞))
            (by simp)).continuousOn.continuousAt (S.isOpen_range.mem_nhds (hE_mem 0))
        exact hQ'_cont.comp hE_cd.continuous.continuousAt
      have ht1 : Tendsto (fun x ↦ κG * iteratedDeriv 2 E x) (𝓝[≠] 0)
          (𝓝 (κG * iteratedDeriv 2 E 0)) :=
        hLHS_cont.tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto (fun x ↦ deriv (effectivePotential S U ρ₀ c) (E x)) (𝓝[≠] 0)
          (𝓝 (deriv (effectivePotential S U ρ₀ c) (E 0))) :=
        hRHS_cont.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique ht1
        (ht2.congr' (by
          filter_upwards [self_mem_nhdsWithin] with x hx
          exact (hE_ode_ne x hx).symm))
    · exact hE_ode_ne z hz
  have hE_eq : ∀ z : ℝ, E z = centeredStrainProfile σ κG q A z :=
    centeredStrainProfile_eq_of_first_integral S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA_pos hseg
      hq_pos hq_A hq'_A (hE_cd.of_le (by simp)) hE_mem hE0 hE'_0 hE_ode
  have hF_eq : ∀ z : ℝ, F z = centeredStretchProfile S U ρ₀ c κG σ A z := fun z ↦ by
    rw [centeredStretchProfile_def, ← hE_eq z]
    have hηF : S.η (F z) = E z :=
      greenLagrangeNormalizedStrain_eta_greenStretchProfile μc a b κG 0 z
    rw [← hηF]
    have hFJ : F z ∈ S.J := by
      rw [greenLagrangeNormalizedStrain_J, mem_Ioi]
      dsimp only [F]; rw [greenStretchProfile_def]
      linarith [Real.lambertW_neg_one_lt (hr_gt z)]
    exact (S.inv_apply hFJ).symm
  obtain ⟨hwave, hdisp_cd, hnc, h1add, hf_pos, hηf, hbij, -, -, -, -, -, -, -, -, -,
    henergy, hbot, htop, hoff, huniq⟩ :=
    proposition_general_solitary_wave S hκ hμc hU_cd hU0 hU'0 hU''0 hσ hA_pos hseg
      hq_pos hq_A hq'_A
  have h1add' : ∀ z, 1 + deriv disp z = F z := fun z ↦ (h1add z).trans (hF_eq z).symm
  have hf_pos' : ∀ z, 0 < F z := fun z ↦ by rw [hF_eq z]; exact hf_pos z
  have hηf' : ∀ z, S.η (F z) = E z := fun z ↦ by rw [hF_eq z, hE_eq z]; exact hηf z
  have henergy' : Integrable (fun z ↦ ρ₀ * c ^ 2 / 2 * (F z - 1) ^ 2 +
      κG / 2 * (deriv E z) ^ 2 + greenLowerEnergy μ a b (E z)) volume := by
    have hE_fun : E = centeredStrainProfile σ κG q A := funext hE_eq
    refine henergy.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only [U]
    rw [← hF_eq z, ← hE_fun]
  have htop' : Tendsto disp atTop (𝓝 (∫ y, (F y - 1))) := by
    have hF_fun : (fun y ↦ F y - 1) =
        fun y ↦ centeredStretchProfile S U ρ₀ c κG σ A y - 1 := funext fun y ↦ by rw [hF_eq y]
    simpa only [hF_fun] using htop
  have hoff' : 0 < σ * ∫ y, (F y - 1) := by
    have hF_fun : (fun y ↦ F y - 1) =
        fun y ↦ centeredStretchProfile S U ρ₀ c κG σ A y - 1 := funext fun y ↦ by rw [hF_eq y]
    simpa only [hF_fun] using hoff
  exact ⟨hA_abs, hE_eq, hF_eq, hwave, hdisp_cd, hnc, h1add', hf_pos', hηf', hbij, henergy', hbot,
    htop', hoff', huniq⟩

/-- Exponential physical tail asymptotics for the Green–Lagrange solitary-wave stretch profile:
`F_{G,c}(z) - 1 = \sigma (4 \mu_c / \delta_c) \exp(-\lambda_c |z - z_0|)
 + O(\exp(-2 \lambda_c |z - z_0|))` as `|z| \to \infty`. -/
theorem greenProfile_decay {μc a b κG z₀ : ℝ}
    (hμc : 0 < μc) (hκ : 0 < κG) (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * μc) :
    (fun z : ℝ ↦ (greenStretchProfile μc a b κG z₀ z - 1) -
      quarticSign a * (4 * μc / quarticDelta a b μc) *
        Real.exp (-quarticDecayRate μc κG * |z - z₀|)) =O[cocompact ℝ]
      (fun z : ℝ ↦ Real.exp (-2 * quarticDecayRate μc κG * |z - z₀|)) := by
  let r : ℝ → ℝ := quarticProfile μc a b κG z₀
  set lam := quarticDecayRate μc κG
  have hlam : 0 < lam := by
    dsimp only [lam]; rw [quarticDecayRate_def]; exact Real.sqrt_pos.mpr (div_pos hμc hκ)
  have h0_mem : (0 : ℝ) ∈ Ioi (-Real.exp (-1)) := neg_lt_zero.mpr (Real.exp_pos (-1))
  have hW_cd2 : ContDiffAt ℝ (2 : ℕ) Real.lambertW 0 :=
    (contDiffOn_lambertW.contDiffAt (isOpen_Ioi.mem_nhds h0_mem)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hW'_0 : deriv Real.lambertW 0 = 1 := by
    rw [Real.deriv_lambertW h0_mem, Real.lambertW_zero]
    simp
  have hW_lin : (fun x : ℝ ↦ Real.lambertW x - x) =O[𝓝 0] (fun x : ℝ ↦ x ^ 2) := by
    refine (isBigO_taylor_sub_of_contDiffAt (n := 1) hW_cd2).congr'
      (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ by simp)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, iteratedDeriv_one, Real.lambertW_zero, hW'_0, Nat.factorial,
      Nat.cast_one, sub_zero]
    ring
  have hr_dec := quarticProfile_decay (z₀ := z₀) hμc hκ hΔ
  have hexp21 : (fun z : ℝ ↦ Real.exp (-2 * lam * |z - z₀|)) =O[cocompact ℝ]
      (fun z : ℝ ↦ Real.exp (-lam * |z - z₀|)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Eventually.of_forall fun z ↦ ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _), one_mul]
    exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (z - z₀)])
  have hr_bigO : r =O[cocompact ℝ] (fun z : ℝ ↦ Real.exp (-lam * |z - z₀|)) :=
    ((hr_dec.trans hexp21).add
      ((isBigO_refl (fun z : ℝ ↦ Real.exp (-lam * |z - z₀|)) (cocompact ℝ)).const_mul_left
        (quarticSign a * (4 * μc / quarticDelta a b μc)))).congr'
      (Eventually.of_forall fun z ↦ by dsimp only [r]; ring)
      (Eventually.of_forall fun _ ↦ rfl)
  have hexp_tend : Tendsto (fun z : ℝ ↦ Real.exp (-lam * |z - z₀|)) (cocompact ℝ) (𝓝 0) := by
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    have htop_base : Tendsto (fun u : ℝ ↦ Real.exp (-lam * u)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))
    have hshift_top : Tendsto (fun z : ℝ ↦ z - z₀) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-z₀) tendsto_id
    have hshift_bot : Tendsto (fun z : ℝ ↦ -(z - z₀)) atBot atTop :=
      tendsto_neg_atBot_atTop.comp (tendsto_atBot_add_const_right atBot (-z₀) tendsto_id)
    refine ⟨(htop_base.comp hshift_bot).congr' ?_, (htop_base.comp hshift_top).congr' ?_⟩
    · filter_upwards [eventually_le_atBot z₀] with z hz
      dsimp only [Function.comp_apply]
      rw [abs_of_nonpos (sub_nonpos.mpr hz)]
    · filter_upwards [eventually_ge_atTop z₀] with z hz
      dsimp only [Function.comp_apply]
      rw [abs_of_nonneg (sub_nonneg.mpr hz)]
  have hr_tend : Tendsto r (cocompact ℝ) (𝓝 0) := hr_bigO.trans_tendsto hexp_tend
  have hWr_diff : (fun z : ℝ ↦ Real.lambertW (r z) - r z) =O[cocompact ℝ]
      (fun z : ℝ ↦ Real.exp (-2 * lam * |z - z₀|)) := by
    refine ((hW_lin.comp_tendsto hr_tend).trans (hr_bigO.pow 2)).congr'
      (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [sq, ← Real.exp_add]
    congr 1; ring
  exact (hWr_diff.add hr_dec).congr'
    (Eventually.of_forall fun z ↦ by
      dsimp only [r, lam]
      rw [greenStretchProfile_def]
      ring)
    (Eventually.of_forall fun _ ↦ rfl)

/-- Exponential physical tail asymptotics for the Green–Lagrange solitary-wave strain profile:
`E_c(z) = \sigma (4 \mu_c / \delta_c) \exp(-\lambda_c |z - z_0|)
 + O(\exp(-2 \lambda_c |z - z_0|))` as `|z| \to \infty`. -/
theorem greenStrainProfile_decay {μc a b κG z₀ : ℝ}
    (hμc : 0 < μc) (hκ : 0 < κG) (hΔ : 0 < 4 * a ^ 2 / 9 - 2 * b * μc) :
    (fun z : ℝ ↦ greenStrainProfile μc a b κG z₀ z -
      quarticSign a * (4 * μc / quarticDelta a b μc) *
        Real.exp (-quarticDecayRate μc κG * |z - z₀|)) =O[cocompact ℝ]
      (fun z : ℝ ↦ Real.exp (-2 * quarticDecayRate μc κG * |z - z₀|)) := by
  set lam := quarticDecayRate μc κG
  have hlam : 0 < lam := by
    dsimp only [lam]; rw [quarticDecayRate_def]; exact Real.sqrt_pos.mpr (div_pos hμc hκ)
  have hF_dec := greenProfile_decay (z₀ := z₀) hμc hκ hΔ
  have hexp21 : (fun z : ℝ ↦ Real.exp (-2 * lam * |z - z₀|)) =O[cocompact ℝ]
      (fun z : ℝ ↦ Real.exp (-lam * |z - z₀|)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Eventually.of_forall fun z ↦ ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _), one_mul]
    exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (z - z₀)])
  have hw_bigO : (fun z : ℝ ↦ Real.lambertW (quarticProfile μc a b κG z₀ z))
      =O[cocompact ℝ] (fun z : ℝ ↦ Real.exp (-lam * |z - z₀|)) :=
    ((hF_dec.trans hexp21).add
      ((isBigO_refl (fun z : ℝ ↦ Real.exp (-lam * |z - z₀|)) (cocompact ℝ)).const_mul_left
        (quarticSign a * (4 * μc / quarticDelta a b μc)))).congr'
      (Eventually.of_forall fun z ↦ by dsimp only [lam]; rw [greenStretchProfile_def]; ring)
      (Eventually.of_forall fun _ ↦ rfl)
  have hsq_bigO : (fun z : ℝ ↦ (Real.lambertW (quarticProfile μc a b κG z₀ z)) ^ 2 / 2)
      =O[cocompact ℝ] (fun z : ℝ ↦ Real.exp (-2 * lam * |z - z₀|)) := by
    refine ((hw_bigO.pow 2).const_mul_left (1 / 2)).congr'
      (Eventually.of_forall fun z ↦ by dsimp only; ring) (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [sq, ← Real.exp_add]
    congr 1; ring
  exact (hF_dec.add hsq_bigO).congr'
    (Eventually.of_forall fun z ↦ by
      dsimp only [lam]
      rw [greenStretchProfile_def, greenStrainProfile_def]
      ring)
    (Eventually.of_forall fun _ ↦ rfl)

end Papers.arxiv_2610_36198
