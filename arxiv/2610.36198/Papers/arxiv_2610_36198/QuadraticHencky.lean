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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Filter
public import Papers.arxiv_2610_36198.Kinematics
public import Papers.arxiv_2610_36198.FirstIntegral
public import Papers.arxiv_2610_36198.ExistenceCriterion
public import Papers.arxiv_2610_36198.QuadraticEnergy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue

/-!
# Solitary Waves and Smooth `\mathrm{sech}^2` Quadrature for Quadratic Hencky Strain

Formalizes Section 4.2.2 and Section 4.9 (for the quadratic Hencky model): turning-point analysis
via `g(L) = (e^L - 1) / L`, existence and exhaustion of tensile subsonic solitary waves for
`0 < |c| < \sqrt{\mu / \rho_0}`, nonexistence on compressive strains and at zero speed, and the
smooth `L(\tau) = A \mathrm{sech}^2(\tau)` quadrature change of variables removing the inverse-
square-root singularity at the crest, from R. S. Hallyburton, I. Giorgio, and C. Rodriguez,
*One-dimensional second-gradient elasticity: pantograph-inspired energies and solitary waves*
(`arXiv:2610.36198v1`).

## Main declarations

* `henckyQuadG`, `henckyQuadG_deriv_pos`, `henckyQuadG_strictMonoOn`, `henckyQuadG_bijOn`:
  auxiliary ratio `g(L) = (e^L - 1)/L` and its bijectivity `(0, \infty) \to (1, \infty)`.
* `quadraticHencky_effectivePotential_eq`, `quadraticHencky_effectivePotential_factor`,
  `quadraticHencky_exists_unique_turning_point`, `quadraticHencky_turning_point`,
  `quadraticHencky_solitary_wave_exists`: existence and uniqueness of tensile subsonic solitary
  waves for all `0 < |c| < \sqrt{\mu / \rho_0}`.
* `quadraticHencky_no_compressive_turning_point`, `quadraticHencky_zero_speed_pos`,
  `quadraticHencky_subsonic_solitary_wave_exhaustion`: exhaustion proving every nonconstant
  subsonic solitary wave is tensile with nonzero speed.
* `quadraticHencky_sech_sq_quadrature`: smooth `L = A \mathrm{sech}^2 \tau` quadrature
  substitution with finite right-hand crest limit `2 \sqrt{A / (-Q_c'(A))}`.

## Source correspondence

Corresponds to `1D_SG_Elasticity_v26.tex`, Section 4.2.2
(lines 1368–1414) and Section 4.9 (lines 1964–1966).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36198

open Filter MeasureTheory Set Topology

/-! ### Section 4.2.2: Quadratic Hencky Strain Model -/

/-- Auxiliary ratio `g(L) := (e^L - 1) / L` governing turning points of the quadratic Hencky
model. -/
noncomputable def henckyQuadG (L : ℝ) : ℝ :=
  (Real.exp L - 1) / L

lemma henckyQuadG_def (L : ℝ) : henckyQuadG L = (Real.exp L - 1) / L := by
  rfl

/-- Effective potential for Hencky strain with quadratic spring energy:
`Q_c(L) = \frac{\mu}{2}\left[L^2 - \theta^2(e^L - 1)^2\right]`. -/
theorem quadraticHencky_effectivePotential_eq (μ ρ₀ c L : ℝ) (hρ : 0 ≤ ρ₀) (hμ : 0 < μ) :
    effectivePotential henckyNormalizedStrain (quadraticEnergy μ) ρ₀ c L =
      μ / 2 * (L ^ 2 - (normalizedSpeed ρ₀ μ c) ^ 2 * (Real.exp L - 1) ^ 2) := by
  rw [effectivePotential_def, quadraticEnergy_def, henckyNormalizedStrain_inv,
    (mul_normalizedSpeed_sq hρ hμ).symm]
  ring

/-- Factored effective potential for Hencky strain with quadratic spring energy at nonzero strain
`L \ne 0`: `Q_c(L) = \frac{\mu}{2} L^2 \left[1 - \theta^2 g(L)^2\right]`. -/
theorem quadraticHencky_effectivePotential_factor {μ ρ₀ c L : ℝ} (hρ : 0 ≤ ρ₀) (hμ : 0 < μ)
    (hL : L ≠ 0) :
    effectivePotential henckyNormalizedStrain (quadraticEnergy μ) ρ₀ c L =
      μ / 2 * L ^ 2 * (1 - (normalizedSpeed ρ₀ μ c) ^ 2 * (henckyQuadG L) ^ 2) := by
  rw [quadraticHencky_effectivePotential_eq μ ρ₀ c L hρ hμ, henckyQuadG_def]
  field_simp [hL]

/-- Derivative formula and positivity `g'(L) > 0` for `g(L) = (e^L - 1) / L` on `L > 0`. -/
theorem henckyQuadG_deriv_pos {L : ℝ} (hL : 0 < L) :
    HasDerivAt henckyQuadG ((Real.exp L * (L - 1) + 1) / L ^ 2) L ∧
    0 < deriv henckyQuadG L := by
  have hfun : henckyQuadG = fun x ↦ (Real.exp x - 1) / x := funext henckyQuadG_def
  have hd : HasDerivAt henckyQuadG ((Real.exp L * (L - 1) + 1) / L ^ 2) L := by
    rw [hfun]
    convert ((Real.hasDerivAt_exp L).sub_const 1).div (hasDerivAt_id' L) hL.ne' using 1
    ring
  have hnum_pos : 0 < Real.exp L * (L - 1) + 1 := by
    have hlt : -L + 1 < Real.exp (-L) := Real.add_one_lt_exp (neg_ne_zero.mpr hL.ne')
    have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos L)
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  exact ⟨hd, by rw [hd.deriv]; exact div_pos hnum_pos (sq_pos_of_pos hL)⟩

/-- Strict monotonicity of `g(L) = (e^L - 1) / L` on `(0, \infty)`. -/
theorem henckyQuadG_strictMonoOn : StrictMonoOn henckyQuadG (Ioi 0) := by
  have hcont : ContinuousOn henckyQuadG (Ioi 0) := by
    intro L hL
    exact (henckyQuadG_deriv_pos hL).1.continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont fun L hL ↦ ?_
  rw [interior_Ioi] at hL
  exact (henckyQuadG_deriv_pos hL).2

/-- Bijectivity of `g(L) = (e^L - 1) / L` from `(0, \infty)` onto `(1, \infty)`. -/
theorem henckyQuadG_bijOn : BijOn henckyQuadG (Ioi 0) (Ioi 1) := by
  have hmaps : MapsTo henckyQuadG (Ioi 0) (Ioi 1) := by
    intro L hL
    rw [mem_Ioi, henckyQuadG_def, one_lt_div hL]
    linarith [Real.add_one_lt_exp hL.ne']
  have hlim0 : Tendsto henckyQuadG (𝓝[>] 0) (𝓝 1) := by
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_exp 0)
    rw [Real.exp_zero] at hslope
    have hmono := hslope.mono_left (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi 0) ↦ (mem_Ioi.mp hx).ne')
    refine hmono.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with L _
    simp [henckyQuadG_def, smul_eq_mul, div_eq_inv_mul]
  have hlimTop : Tendsto henckyQuadG atTop atTop := by
    have h1 : Tendsto (fun L : ℝ ↦ Real.exp L / L ^ 1) atTop atTop :=
      Real.tendsto_exp_div_pow_atTop 1
    have h2 : Tendsto (fun L : ℝ ↦ Real.exp L / L) atTop atTop := by
      simpa only [pow_one] using h1
    have h3 : Tendsto (fun L : ℝ ↦ (1 : ℝ) / L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hsub : Tendsto (fun L : ℝ ↦ Real.exp L / L - 1 / L) atTop atTop :=
      h2.atTop_add (by simpa using h3.neg)
    refine hsub.congr fun L ↦ ?_
    rw [henckyQuadG_def, sub_div]
  have hsurj : SurjOn henckyQuadG (Ioi 0) (Ioi 1) := by
    intro y hy
    rw [mem_Ioi] at hy
    have hev0 : ∀ᶠ L in 𝓝[>] (0 : ℝ), henckyQuadG L < y :=
      hlim0.eventually (Iio_mem_nhds hy)
    obtain ⟨a, ha_lt, ha_pos⟩ := (hev0.and self_mem_nhdsWithin).exists
    have hevTop : ∀ᶠ L in atTop, y < henckyQuadG L :=
      hlimTop.eventually (Ioi_mem_atTop y)
    obtain ⟨b, hb_gt, hb_ge⟩ := (hevTop.and (eventually_ge_atTop a)).exists
    have hcont : ContinuousOn henckyQuadG (Icc a b) := fun L hL ↦
      (henckyQuadG_deriv_pos
        (lt_of_lt_of_le (mem_Ioi.mp ha_pos) hL.1)).1.continuousAt.continuousWithinAt
    obtain ⟨A, hA_mem, hA_eq⟩ := intermediate_value_Icc hb_ge hcont ⟨ha_lt.le, hb_gt.le⟩
    exact ⟨A, lt_of_lt_of_le (mem_Ioi.mp ha_pos) hA_mem.1, hA_eq⟩
  exact ⟨hmaps, henckyQuadG_strictMonoOn.injOn, hsurj⟩

/-- For every normalized speed `0 < \theta < 1`, there exists a unique positive turning point
`A > 0` satisfying `g(A) = \theta^{-1}` (equivalently `A = \theta(e^A - 1)`). -/
theorem quadraticHencky_exists_unique_turning_point {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃! A : ℝ, 0 < A ∧ henckyQuadG A = θ⁻¹ := by
  have hinv_gt : (1 : ℝ) < θ⁻¹ := one_lt_inv_iff₀.mpr ⟨hθ0, hθ1⟩
  obtain ⟨A, hA_pos, hA_eq⟩ := henckyQuadG_bijOn.2.2 hinv_gt
  refine ⟨A, ⟨hA_pos, hA_eq⟩, fun B ⟨hB_pos, hB_eq⟩ ↦ ?_⟩
  exact henckyQuadG_bijOn.2.1 hB_pos hA_pos (hB_eq.trans hA_eq.symm)

/-- Turning-point analysis for the quadratic Hencky model at `A > 0` satisfying
`g(A) = \theta^{-1}`: the segment `[0, A]` lies in the strain range `\mathbb{R}`,
`A = \theta(e^A - 1)`, `Q_c > 0` on `(0, A)`, `Q_c(A) = 0`, and
`Q_c'(A) = -\mu\theta A^2 g'(A) < 0`. -/
theorem quadraticHencky_turning_point {μ ρ₀ c A : ℝ} (hρ : 0 < ρ₀) (hμ : 0 < μ)
    (hθ0 : 0 < normalizedSpeed ρ₀ μ c) (hθ1 : normalizedSpeed ρ₀ μ c < 1)
    (hA_pos : 0 < A) (hA_eq : henckyQuadG A = (normalizedSpeed ρ₀ μ c)⁻¹) :
    let θ : ℝ := normalizedSpeed ρ₀ μ c
    let Q : ℝ → ℝ := effectivePotential henckyNormalizedStrain (quadraticEnergy μ) ρ₀ c
    uIcc 0 A ⊆ henckyNormalizedStrain.range ∧
    A = θ * (Real.exp A - 1) ∧
    (∀ s ∈ Ioo 0 A, 0 < Q s) ∧
    Q A = 0 ∧
    deriv Q A = -μ * θ * A ^ 2 * deriv henckyQuadG A ∧
    deriv Q A < 0 := by
  intro θ Q
  have hseg : uIcc 0 A ⊆ henckyNormalizedStrain.range := by
    rw [henckyNormalizedStrain_range]; exact subset_univ _
  have hA_rel : A = θ * (Real.exp A - 1) := by
    have h1 := hA_eq
    rw [henckyQuadG_def] at h1
    have h2 : θ * ((Real.exp A - 1) / A) = 1 := by
      rw [h1, mul_inv_cancel₀ hθ0.ne']
    field_simp [hA_pos.ne'] at h2
    linarith
  have hQ_pos : ∀ s ∈ Ioo 0 A, 0 < Q s := by
    intro s hs
    dsimp only [Q]
    rw [quadraticHencky_effectivePotential_factor hρ.le hμ hs.1.ne']
    have hgs_pos : 0 < henckyQuadG s := by
      have hgt : 1 < henckyQuadG s := henckyQuadG_bijOn.1 hs.1
      linarith
    have hgs_lt : henckyQuadG s < θ⁻¹ := by
      rw [← hA_eq]
      exact henckyQuadG_strictMonoOn hs.1 hA_pos hs.2
    have hθg_lt : θ * henckyQuadG s < 1 := by
      have hm := mul_lt_mul_of_pos_left hgs_lt hθ0
      rwa [mul_inv_cancel₀ hθ0.ne'] at hm
    have hθg_pos : 0 < θ * henckyQuadG s := mul_pos hθ0 hgs_pos
    have hfac : 0 < 1 - θ ^ 2 * (henckyQuadG s) ^ 2 := by nlinarith
    exact mul_pos (mul_pos (half_pos hμ) (sq_pos_of_pos hs.1)) hfac
  have hQ_A : Q A = 0 := by
    dsimp only [Q]
    rw [quadraticHencky_effectivePotential_factor hρ.le hμ hA_pos.ne', hA_eq]
    have h1 : θ ^ 2 * (θ⁻¹) ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hθ0.ne', one_pow]
    rw [h1]; ring
  have hQ_deriv : deriv Q A = -μ * θ * A ^ 2 * deriv henckyQuadG A := by
    have hloc : Q =ᶠ[𝓝 A] fun L ↦ μ / 2 * L ^ 2 * (1 - θ ^ 2 * (henckyQuadG L) ^ 2) := by
      filter_upwards [isOpen_Ioi.mem_nhds hA_pos] with L hL
      exact quadraticHencky_effectivePotential_factor hρ.le hμ hL.ne'
    have hg_d : HasDerivAt henckyQuadG (deriv henckyQuadG A) A :=
      (henckyQuadG_deriv_pos hA_pos).1.differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun L : ℝ ↦ μ / 2 * L ^ 2) (μ * A) A := by
      convert ((hasDerivAt_id' A).pow 2).const_mul (μ / 2) using 1
      ring
    have h2 : HasDerivAt (fun L : ℝ ↦ 1 - θ ^ 2 * (henckyQuadG L) ^ 2)
        (-(θ ^ 2 * (2 * henckyQuadG A * deriv henckyQuadG A))) A := by
      convert ((hg_d.pow 2).const_mul (θ ^ 2)).const_sub 1 using 1
      ring
    have hmul := h1.mul h2
    have hQ_d : HasDerivAt Q
        (μ * A * (1 - θ ^ 2 * (henckyQuadG A) ^ 2) +
          μ / 2 * A ^ 2 * -(θ ^ 2 * (2 * henckyQuadG A * deriv henckyQuadG A))) A :=
      hmul.congr_of_eventuallyEq hloc
    rw [hQ_d.deriv, hA_eq]
    field_simp [hθ0.ne']
    ring
  have hQ_deriv_neg : deriv Q A < 0 := by
    rw [hQ_deriv]
    have hg'_pos : 0 < deriv henckyQuadG A := (henckyQuadG_deriv_pos hA_pos).2
    have hpos : 0 < μ * θ * A ^ 2 * deriv henckyQuadG A :=
      mul_pos (mul_pos (mul_pos hμ hθ0) (sq_pos_of_pos hA_pos)) hg'_pos
    linarith
  exact ⟨hseg, hA_rel, hQ_pos, hQ_A, hQ_deriv, hQ_deriv_neg⟩

/-- Existence, qualitative properties, exponential tails, finite mechanical energy, positive
displacement offset, and uniqueness of the tensile solitary wave for Hencky strain with quadratic
spring energy on the speed window `0 < |c| < \sqrt{\mu/\rho_0}`. -/
theorem quadraticHencky_solitary_wave_exists {μ ρ₀ c κ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ₀)
    (hμ : 0 < μ) (hc0 : c ≠ 0) (hc_hi : |c| < Real.sqrt (μ / ρ₀)) :
    let θ : ℝ := normalizedSpeed ρ₀ μ c
    let Q : ℝ → ℝ := effectivePotential henckyNormalizedStrain (quadraticEnergy μ) ρ₀ c
    let lam : ℝ := Real.sqrt ((μ - ρ₀ * c ^ 2) / κ)
    ∃ A : ℝ,
      0 < A ∧
      henckyQuadG A = θ⁻¹ ∧
      A = θ * (Real.exp A - 1) ∧
      let ε : ℝ → ℝ := centeredStrainProfile 1 κ Q A
      let f : ℝ → ℝ :=
        centeredStretchProfile henckyNormalizedStrain (quadraticEnergy μ) ρ₀ c κ 1 A
      let disp : ℝ → ℝ :=
        centeredDisplacementProfile henckyNormalizedStrain (quadraticEnergy μ) ρ₀ c κ 1 A 0
      IsMatchedTravelingSolitaryWave henckyNormalizedStrain (quadraticEnergy μ) ρ₀ c κ disp ∧
      ContDiff ℝ (⊤ : ℕ∞) disp ∧
      (¬ ∃ C : ℝ, ∀ z, disp z = C) ∧
      (∀ z, 1 + deriv disp z = f z) ∧
      (∀ z, 0 < f z) ∧
      (∀ z, henckyNormalizedStrain.η (f z) = ε z) ∧
      f 0 = Real.exp A ∧
      StrictAntiOn f (Ici 0) ∧
      (∀ t : ℝ, StrictMono (fun X ↦ X + disp (X - c * t)) ∧
        Function.Bijective (fun X ↦ X + disp (X - c * t))) ∧
      (∀ z, ε (-z) = ε z) ∧
      ε 0 = A ∧
      (∀ z, 0 < ε z ∧ ε z ≤ A) ∧
      (∀ z, κ / 2 * (deriv ε z) ^ 2 = Q (ε z)) ∧
      Tendsto f (cocompact ℝ) (𝓝 1) ∧
      (∃ C > 0,
        (fun z ↦ ε z - C * Real.exp (-lam * |z|))
          =O[cocompact ℝ] (fun z ↦ Real.exp (-2 * lam * |z|)) ∧
        (fun z ↦ f z - 1 - C * Real.exp (-lam * |z|))
          =O[cocompact ℝ] (fun z ↦ Real.exp (-2 * lam * |z|))) ∧
      Integrable (fun z ↦ ρ₀ * c ^ 2 / 2 * (f z - 1) ^ 2 +
        κ / 2 * (deriv ε z) ^ 2 + quadraticEnergy μ (ε z)) volume ∧
      Tendsto disp atBot (𝓝 0) ∧
      Tendsto disp atTop (𝓝 (∫ y, (f y - 1))) ∧
      0 < ∫ y, (f y - 1) ∧
      (∀ disp₂ : ℝ → ℝ,
        IsMatchedTravelingSolitaryWave henckyNormalizedStrain (quadraticEnergy μ) ρ₀ c κ disp₂ →
        (¬ ∃ C : ℝ, ∀ z, disp₂ z = C) →
        (∀ z, henckyNormalizedStrain.η (1 + deriv disp₂ z) ∈ uIcc 0 A) →
        ∃ z₀ C₀ : ℝ, ∀ z, disp₂ (z + z₀) = disp z + C₀) := by
  intro θ Q lam
  have hθ0 : 0 < θ := (normalizedSpeed_pos_iff hρ hμ).mpr hc0
  have hθ1 : θ < 1 := (normalizedSpeed_lt_one_iff_abs hρ hμ).mpr hc_hi
  have hμc : 0 < μ - ρ₀ * c ^ 2 := (normalizedSpeed_lt_one_iff hρ hμ).mp hθ1
  obtain ⟨A, ⟨hA_pos, hA_eq⟩, -⟩ := quadraticHencky_exists_unique_turning_point hθ0 hθ1
  obtain ⟨hseg, hA_rel, hQ_pos, hQ_A, -, hQ'_A⟩ :=
    quadraticHencky_turning_point hρ hμ hθ0 hθ1 hA_pos hA_eq
  obtain ⟨hU0, hU'0, hU''0⟩ := quadraticEnergy_reference μ
  have hq_eq : (fun s ↦ Q (1 * s)) = Q := funext fun s ↦ by rw [one_mul]
  obtain ⟨hwave, hdisp_cd, hnc, h1add, hf_pos, hηf, hbij, hε_even, hε0, hε_bounds, hε_anti,
    hε_fi, hf_lim, -, -, ⟨C, hC_pos, hε_tail, hf_tail⟩, henergy, hbot, htop, hoff, huniq⟩ :=
    proposition_general_solitary_wave henckyNormalizedStrain hκ hμc
      (quadraticEnergy_contDiff μ).contDiffOn hU0 hU'0 hU''0 (Or.inl rfl) hA_pos
      (by simpa only [one_mul] using hseg)
      (fun s hs ↦ by simpa only [one_mul] using hQ_pos s hs)
      (by simpa only [one_mul] using hQ_A)
      (by have hfun : (fun s ↦ effectivePotential henckyNormalizedStrain
        (quadraticEnergy μ) ρ₀ c (1 * s)) = Q := hq_eq; rw [hfun]; exact hQ'_A)
  rw [hq_eq] at hηf hε_even hε0 hε_bounds hε_anti hε_fi hε_tail henergy
  have hε0' : centeredStrainProfile 1 κ Q A 0 = A := by simpa only [one_mul] using hε0
  have hε_bounds' : ∀ z, 0 < centeredStrainProfile 1 κ Q A z ∧
      centeredStrainProfile 1 κ Q A z ≤ A := fun z ↦ by
    simpa only [one_mul] using hε_bounds z
  have hf0 : centeredStretchProfile henckyNormalizedStrain (quadraticEnergy μ) ρ₀ c κ 1 A 0 =
      Real.exp A := by
    rw [centeredStretchProfile_def, hq_eq, hε0', henckyNormalizedStrain_inv]
  have hf_anti : StrictAntiOn
      (centeredStretchProfile henckyNormalizedStrain (quadraticEnergy μ) ρ₀ c κ 1 A) (Ici 0) := by
    intro x hx y hy hxy
    have habs := hε_anti hx hy hxy
    dsimp only at habs
    rw [abs_of_pos (hε_bounds' y).1, abs_of_pos (hε_bounds' x).1] at habs
    rw [centeredStretchProfile_def, centeredStretchProfile_def, hq_eq,
      henckyNormalizedStrain_inv, henckyNormalizedStrain_inv]
    exact Real.exp_lt_exp.mpr habs
  have hε_tail' : (fun z ↦ centeredStrainProfile 1 κ Q A z - C * Real.exp (-lam * |z|))
      =O[cocompact ℝ] (fun z ↦ Real.exp (-2 * lam * |z|)) := by
    simpa only [one_mul] using hε_tail
  have hf_tail' : (fun z ↦ centeredStretchProfile henckyNormalizedStrain (quadraticEnergy μ)
        ρ₀ c κ 1 A z - 1 - C * Real.exp (-lam * |z|))
      =O[cocompact ℝ] (fun z ↦ Real.exp (-2 * lam * |z|)) := by
    simpa only [one_mul] using hf_tail
  have hoff' : 0 < ∫ y, (centeredStretchProfile henckyNormalizedStrain (quadraticEnergy μ)
      ρ₀ c κ 1 A y - 1) := by
    simpa only [one_mul] using hoff
  exact ⟨A, hA_pos, hA_eq, hA_rel, hwave, hdisp_cd, hnc, h1add, hf_pos, hηf, hf0, hf_anti,
    hbij, hε_even, hε0', hε_bounds', hε_fi, hf_lim, ⟨C, hC_pos, hε_tail', hf_tail'⟩, henergy,
    hbot, htop, hoff',
    fun disp₂ hw₂ hnc₂ hseg₂ ↦ huniq disp₂ hw₂ hnc₂ (by simpa only [one_mul] using hseg₂)⟩

/-- For subsonic speeds `\mu - \rho_0 c^2 > 0`, the quadratic Hencky effective potential is
strictly positive for all compressive strains `L < 0` (using `0 < (e^L - 1)/L < 1`), so no
compressive turning point exists. -/
theorem quadraticHencky_no_compressive_turning_point {μ ρ₀ c L : ℝ} (hρ : 0 < ρ₀) (hμ : 0 < μ)
    (hsub : 0 < μ - ρ₀ * c ^ 2) (hL : L < 0) :
    0 < effectivePotential henckyNormalizedStrain (quadraticEnergy μ) ρ₀ c L := by
  have hθ_hi : normalizedSpeed ρ₀ μ c < 1 := (normalizedSpeed_lt_one_iff hρ hμ).mpr hsub
  have hθ0 : 0 ≤ normalizedSpeed ρ₀ μ c := normalizedSpeed_nonneg ρ₀ μ c
  rw [quadraticHencky_effectivePotential_factor hρ.le hμ hL.ne]
  have hexp_lt : Real.exp L < 1 := Real.exp_lt_one_iff.mpr hL
  have hadd : L + 1 < Real.exp L := Real.add_one_lt_exp hL.ne
  have hg_pos : 0 < henckyQuadG L := by
    rw [henckyQuadG_def]
    exact div_pos_of_neg_of_neg (by linarith) hL
  have hg_lt : henckyQuadG L < 1 := by
    rw [henckyQuadG_def, div_lt_one_of_neg hL]
    linarith
  have hprod_lt : normalizedSpeed ρ₀ μ c * henckyQuadG L < 1 := by nlinarith
  have hprod_nn : 0 ≤ normalizedSpeed ρ₀ μ c * henckyQuadG L := mul_nonneg hθ0 hg_pos.le
  have hsq_lt : (normalizedSpeed ρ₀ μ c) ^ 2 * (henckyQuadG L) ^ 2 < 1 := by nlinarith
  have hfac : 0 < 1 - (normalizedSpeed ρ₀ μ c) ^ 2 * (henckyQuadG L) ^ 2 := by linarith
  exact mul_pos (mul_pos (half_pos hμ) (sq_pos_of_ne_zero hL.ne)) hfac

/-- At zero wave speed `c = 0`, the quadratic Hencky effective potential reduces to
`\frac{\mu}{2} L^2 > 0` for all `L \ne 0`, so no static solitary wave exists. -/
theorem quadraticHencky_zero_speed_pos {μ ρ₀ L : ℝ} (hμ : 0 < μ) (hL : L ≠ 0) :
    0 < effectivePotential henckyNormalizedStrain (quadraticEnergy μ) ρ₀ 0 L := by
  rw [effectivePotential_def, quadraticEnergy_def]
  have h0 : ρ₀ * (0 : ℝ) ^ 2 / 2 * (henckyNormalizedStrain.inv L - 1) ^ 2 = 0 := by ring
  rw [h0, sub_zero]
  exact mul_pos (half_pos hμ) (sq_pos_of_ne_zero hL)

/-- Exhaustion of nonconstant subsonic solitary waves for the quadratic Hencky model:
every nonconstant classical subsonic solitary wave has nonzero speed `c \ne 0`, is strictly
tensile (`1 + \mathcal{U}'(z) > 1` everywhere), and coincides up to spatial translation and an
additive displacement constant with the unique centered tensile solitary wave. -/
theorem quadraticHencky_subsonic_solitary_wave_exhaustion {μ ρ₀ c κ : ℝ} {disp : ℝ → ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ₀) (hμ : 0 < μ) (hsub : 0 < μ - ρ₀ * c ^ 2)
    (hwave : IsMatchedTravelingSolitaryWave henckyNormalizedStrain (quadraticEnergy μ)
      ρ₀ c κ disp)
    (hnc : ¬ ∃ C : ℝ, ∀ z, disp z = C) :
    let θ : ℝ := normalizedSpeed ρ₀ μ c
    let Q : ℝ → ℝ := effectivePotential henckyNormalizedStrain (quadraticEnergy μ) ρ₀ c
    c ≠ 0 ∧
    (∀ z, 1 < 1 + deriv disp z) ∧
    ∃ A : ℝ,
      0 < A ∧
      henckyQuadG A = θ⁻¹ ∧
      ∃ z₀ C₀ : ℝ,
        (∀ z, disp (z + z₀) =
          centeredDisplacementProfile henckyNormalizedStrain (quadraticEnergy μ)
            ρ₀ c κ 1 A 0 z + C₀) ∧
        (∀ z, 1 + deriv disp (z + z₀) =
          centeredStretchProfile henckyNormalizedStrain (quadraticEnergy μ) ρ₀ c κ 1 A z) ∧
        (∀ z, henckyNormalizedStrain.η (1 + deriv disp (z + z₀)) =
          centeredStrainProfile 1 κ Q A z) := by
  intro θ Q
  obtain ⟨hU0, hU'0, hU''0⟩ := quadraticEnergy_reference μ
  have hU_cd2 : ContDiffOn ℝ (2 : ℕ) (quadraticEnergy μ) henckyNormalizedStrain.range :=
    ((quadraticEnergy_contDiff μ).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
  obtain ⟨z₀, -, hz₀_ne, hQ_z₀, hmax_all, hsign⟩ :=
    solitary_wave_extremum_and_sign henckyNormalizedStrain hκ hU_cd2 hU0 hU'0 hwave hnc
  let f : ℝ → ℝ := fun z ↦ 1 + deriv disp z
  let ε : ℝ → ℝ := fun z ↦ henckyNormalizedStrain.η (f z)
  have hc0 : c ≠ 0 := by
    intro hc
    subst hc
    exact (quadraticHencky_zero_speed_pos hμ hz₀_ne).ne' hQ_z₀
  have hε_z₀_pos : 0 < ε z₀ := by
    rcases lt_or_gt_of_ne hz₀_ne with hneg | hpos
    · exact absurd hQ_z₀ (quadraticHencky_no_compressive_turning_point hρ hμ hsub hneg).ne'
    · exact hpos
  have hε_all_pos : ∀ z, 0 < ε z := by
    rcases hsign with hpos | hneg
    · exact hpos
    · exact absurd (hneg z₀) (not_lt_of_gt hε_z₀_pos)
  have hf_gt_one : ∀ z, 1 < f z := by
    intro z
    have hwave' := hwave
    rw [isMatchedTravelingSolitaryWave_iff_profile_ode] at hwave'
    have hfJ : f z ∈ henckyNormalizedStrain.J := hwave'.2.1 z
    have hgt : henckyNormalizedStrain.η 1 < henckyNormalizedStrain.η (f z) := by
      rw [henckyNormalizedStrain.map_one]
      exact hε_all_pos z
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hgt; exact lt_irrefl _ hgt
    · exact lt_asymm hgt
        (henckyNormalizedStrain.strictMonoOn hfJ henckyNormalizedStrain.one_mem hlt)
  have hθ0 : 0 < θ := (normalizedSpeed_pos_iff hρ hμ).mpr hc0
  have hθ1 : θ < 1 := (normalizedSpeed_lt_one_iff hρ hμ).mpr hsub
  obtain ⟨A, ⟨hA_pos, hA_eq⟩, hA_uniq⟩ := quadraticHencky_exists_unique_turning_point hθ0 hθ1
  have hε_z₀_eq : ε z₀ = A := by
    have hfac := hQ_z₀
    rw [quadraticHencky_effectivePotential_factor hρ.le hμ hε_z₀_pos.ne'] at hfac
    have h0 : 1 - θ ^ 2 * (henckyQuadG (ε z₀)) ^ 2 = 0 :=
      (mul_eq_zero.mp hfac).resolve_left
        (mul_pos (half_pos hμ) (sq_pos_of_pos hε_z₀_pos)).ne'
    have hg_pos : 0 < henckyQuadG (ε z₀) := by
      have hgt : 1 < henckyQuadG (ε z₀) := henckyQuadG_bijOn.1 hε_z₀_pos
      linarith
    have hfac0 : (1 - θ * henckyQuadG (ε z₀)) * (1 + θ * henckyQuadG (ε z₀)) = 0 := by linarith
    have hpos_sum : 0 < 1 + θ * henckyQuadG (ε z₀) := by positivity
    have hθg_eq : θ * henckyQuadG (ε z₀) = 1 := by
      linarith [(mul_eq_zero.mp hfac0).resolve_right hpos_sum.ne']
    have hg_eq : henckyQuadG (ε z₀) = θ⁻¹ := by
      field_simp [hθ0.ne']; linarith
    exact hA_uniq (ε z₀) ⟨hε_z₀_pos, hg_eq⟩
  obtain ⟨hseg, -, hQ_pos, hQ_A, -, hQ'_A⟩ :=
    quadraticHencky_turning_point hρ hμ hθ0 hθ1 hA_pos hA_eq
  have hq_eq : (fun s ↦ Q (1 * s)) = Q := funext fun s ↦ by rw [one_mul]
  have hseg_wave : ∀ z, ε z ∈ uIcc 0 (1 * A) := fun z ↦ by
    rw [one_mul, uIcc_of_le hA_pos.le]
    have hle := hmax_all z
    rw [abs_of_pos (hε_all_pos z), abs_of_pos hε_z₀_pos, hε_z₀_eq] at hle
    exact ⟨(hε_all_pos z).le, hle⟩
  have hQ'_A1 : deriv (fun s ↦
      effectivePotential henckyNormalizedStrain (quadraticEnergy μ) ρ₀ c (1 * s)) A < 0 := by
    have hfun : (fun s ↦
        effectivePotential henckyNormalizedStrain (quadraticEnergy μ) ρ₀ c (1 * s)) = Q := hq_eq
    rw [hfun]
    exact hQ'_A
  obtain ⟨z₁, C₀, hdisp_eq, hf_eq, hε_eq⟩ :=
    matched_solitary_wave_unique henckyNormalizedStrain hκ hsub
      (quadraticEnergy_contDiff μ).contDiffOn hU0 hU'0 hU''0 (Or.inl rfl) hA_pos
      (by simpa only [one_mul] using hseg)
      (fun s hs ↦ by simpa only [one_mul] using hQ_pos s hs)
      (by simpa only [one_mul] using hQ_A)
      hQ'_A1
      hwave hnc hseg_wave
  rw [hq_eq] at hε_eq
  exact ⟨hc0, hf_gt_one, A, hA_pos, hA_eq, z₁, C₀, hdisp_eq, hf_eq, hε_eq⟩

/-! ### Smooth `\mathrm{sech}^2` Quadrature Substitution for the Quadratic Hencky Model -/

/-- Smooth quadrature substitution `L(\tau) = A / \cosh^2 \tau` for the quadratic Hencky solitary
wave: for every `\xi > 0`, the singular quadrature integral `Z(A / \cosh^2 \xi)` equals the
regularized integral
`\sqrt{\kappa/2} \int_0^\xi \frac{2A\sinh\tau / \cosh^3\tau}{\sqrt{Q_c(A/\cosh^2\tau)}}\,d\tau`,
whose integrand is interval-integrable on `[0, \xi]` and has finite right-hand crest limit
`2\sqrt{A / (-Q_c'(A))}` as `\tau \to 0^+`. -/
theorem quadraticHencky_sech_sq_quadrature {μ ρ₀ c κ A : ℝ}
    (hρ : 0 < ρ₀) (hμ : 0 < μ)
    (hθ0 : 0 < normalizedSpeed ρ₀ μ c) (hθ1 : normalizedSpeed ρ₀ μ c < 1)
    (hA_pos : 0 < A) (hA_eq : henckyQuadG A = (normalizedSpeed ρ₀ μ c)⁻¹)
    {ξ : ℝ} (hξ : 0 < ξ) :
    let q : ℝ → ℝ := effectivePotential henckyNormalizedStrain (quadraticEnergy μ) ρ₀ c
    let h : ℝ → ℝ :=
      fun τ ↦ (2 * A * Real.sinh τ / Real.cosh τ ^ 3) / Real.sqrt (q (A / Real.cosh τ ^ 2))
    IntervalIntegrable h volume 0 ξ ∧
    Tendsto h (𝓝[>] 0) (𝓝 (2 * Real.sqrt (A / (-deriv q A)))) ∧
    quadratureZ κ q A (A / Real.cosh ξ ^ 2) = Real.sqrt (κ / 2) * ∫ τ in (0 : ℝ)..ξ, h τ := by
  intro q h
  obtain ⟨-, -, hq_pos, hq_A, -, hq'_A⟩ :=
    quadraticHencky_turning_point hρ hμ hθ0 hθ1 hA_pos hA_eq
  have hq_cd : ContDiff ℝ (⊤ : ℕ∞) q := by
    have hcd := contDiffOn_effectivePotential henckyNormalizedStrain ρ₀ c
      (quadraticEnergy_contDiff μ).contDiffOn
    rwa [henckyNormalizedStrain_range, contDiffOn_univ] at hcd
  have hq_cont : Continuous q := hq_cd.continuous
  have hq_diffA : DifferentiableAt ℝ q A := (hq_cd.differentiable (by simp) A)
  let L : ℝ → ℝ := fun τ ↦ A / Real.cosh τ ^ 2
  have hL_deriv : ∀ τ : ℝ, HasDerivAt L (-(2 * A * Real.sinh τ / Real.cosh τ ^ 3)) τ := by
    intro τ
    have hc : HasDerivAt (fun x : ℝ ↦ Real.cosh x ^ 2) (2 * Real.cosh τ * Real.sinh τ) τ := by
      convert (Real.hasDerivAt_cosh τ).pow 2 using 1; ring
    have hd := (hasDerivAt_const τ A).div hc (pow_ne_zero 2 (Real.cosh_pos τ).ne')
    convert hd using 1
    have hne : Real.cosh τ ≠ 0 := (Real.cosh_pos τ).ne'
    field_simp [hne]; ring
  have hL_pos : ∀ τ : ℝ, 0 < L τ := fun τ ↦ div_pos hA_pos (sq_pos_of_pos (Real.cosh_pos τ))
  have hL_lt_A : ∀ {τ : ℝ}, 0 < τ → L τ < A := fun {τ} hτ ↦ by
    dsimp only [L]
    have hc_gt : 1 < Real.cosh τ := by
      have hsq : Real.cosh τ ^ 2 = 1 + Real.sinh τ ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq τ]
      have hs : 0 < Real.sinh τ := Real.sinh_pos_iff.mpr hτ
      nlinarith [Real.cosh_pos τ]
    have hc2 : 1 < Real.cosh τ ^ 2 := by nlinarith
    exact (div_lt_iff₀ (sq_pos_of_pos (Real.cosh_pos τ))).mpr (by nlinarith)
  have hL_sub : ∀ τ : ℝ, A - L τ = A * (Real.sinh τ / Real.cosh τ) ^ 2 := fun τ ↦ by
    dsimp only [L]
    have hcs : Real.cosh τ ^ 2 - Real.sinh τ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq τ
    have hne : Real.cosh τ ≠ 0 := (Real.cosh_pos τ).ne'
    field_simp [hne]
    nlinarith [hcs]
  have hL_cont : Continuous L := continuous_const.div (Real.continuous_cosh.pow 2)
    fun τ ↦ pow_ne_zero 2 (Real.cosh_pos τ).ne'
  have hL_tend0 : Tendsto L (𝓝[>] 0) (𝓝 A) := by
    have h0 : L 0 = A := by dsimp only [L]; rw [Real.cosh_zero]; norm_num
    simpa only [h0] using (hL_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hL_anti : StrictAntiOn L (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hL_cont.continuousOn fun τ hτ ↦ ?_
    rw [interior_Ici] at hτ
    rw [(hL_deriv τ).deriv]
    have hpos : 0 < 2 * A * Real.sinh τ / Real.cosh τ ^ 3 :=
      div_pos (mul_pos (mul_pos two_pos hA_pos) (Real.sinh_pos_iff.mpr hτ))
        (pow_pos (Real.cosh_pos τ) 3)
    linarith
  have hlim : Tendsto h (𝓝[>] 0) (𝓝 (2 * Real.sqrt (A / (-deriv q A)))) := by
    have hslope : Tendsto (fun t ↦ (q t - q A) / (t - A)) (𝓝[≠] A) (𝓝 (deriv q A)) := by
      have hd := hasDerivAt_iff_tendsto_slope.mp hq_diffA.hasDerivAt
      refine hd.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
    have hqA' : q A = 0 := hq_A
    have hratio : Tendsto (fun t ↦ q t / (A - t)) (𝓝[≠] A) (𝓝 (-deriv q A)) := by
      refine hslope.neg.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hqA', sub_zero]
      have hne : t - A ≠ 0 := sub_ne_zero.mpr ht
      have hne' : A - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
      field_simp [hne, hne']
      ring
    have hL_ne : Tendsto L (𝓝[>] 0) (𝓝[≠] A) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hL_tend0
        (by filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ); exact (hL_lt_A hτ).ne)
    have hq_ratio : Tendsto (fun τ ↦ q (L τ) / (A - L τ)) (𝓝[>] 0) (𝓝 (-deriv q A)) :=
      hratio.comp hL_ne
    have hnum_tend : Tendsto (fun τ : ℝ ↦ 2 * A / Real.cosh τ ^ 2) (𝓝[>] 0) (𝓝 (2 * A)) := by
      have hc : ContinuousAt (fun τ : ℝ ↦ 2 * A / Real.cosh τ ^ 2) 0 :=
        (continuous_const.div (Real.continuous_cosh.pow 2)
          fun τ ↦ pow_ne_zero 2 (Real.cosh_pos τ).ne').continuousAt
      simpa [Real.cosh_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hden_tend : Tendsto (fun τ ↦ Real.sqrt (A * (q (L τ) / (A - L τ)))) (𝓝[>] 0)
        (𝓝 (Real.sqrt (A * (-deriv q A)))) :=
      (Real.continuous_sqrt.continuousAt.tendsto).comp (hq_ratio.const_mul A)
    have hden_pos : 0 < Real.sqrt (A * (-deriv q A)) :=
      Real.sqrt_pos.mpr (mul_pos hA_pos (by linarith))
    have hdiv_tend := hnum_tend.div hden_tend hden_pos.ne'
    have htarget : 2 * A / Real.sqrt (A * (-deriv q A)) = 2 * Real.sqrt (A / (-deriv q A)) := by
      have hnd : 0 < -deriv q A := by linarith
      rw [Real.sqrt_mul hA_pos.le, Real.sqrt_div hA_pos.le]
      have hsA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA_pos.le
      have hsA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
      have hsd_ne : Real.sqrt (-deriv q A) ≠ 0 := (Real.sqrt_pos.mpr hnd).ne'
      field_simp [hsA_ne, hsd_ne]
      linarith [hsA]
    rw [htarget] at hdiv_tend
    refine hdiv_tend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    have hsinh_pos : 0 < Real.sinh τ := Real.sinh_pos_iff.mpr hτ
    have hcosh_pos : 0 < Real.cosh τ := Real.cosh_pos τ
    have hratio_pos : 0 < q (L τ) / (A - L τ) :=
      div_pos (hq_pos (L τ) ⟨hL_pos τ, hL_lt_A hτ⟩) (by linarith [hL_lt_A hτ])
    have hsqrt_eq : Real.sqrt (q (L τ)) =
        (Real.sinh τ / Real.cosh τ) * Real.sqrt (A * (q (L τ) / (A - L τ))) := by
      have hsub_pos : 0 < A - L τ := by linarith [hL_lt_A hτ]
      have hq_eq' : q (L τ) = (Real.sinh τ / Real.cosh τ) ^ 2 * (A * (q (L τ) / (A - L τ))) := by
        calc q (L τ) = (A - L τ) * (q (L τ) / (A - L τ)) := by field_simp [hsub_pos.ne']
          _ = A * (Real.sinh τ / Real.cosh τ) ^ 2 * (q (L τ) / (A - L τ)) := by rw [hL_sub τ]
          _ = (Real.sinh τ / Real.cosh τ) ^ 2 * (A * (q (L τ) / (A - L τ))) := by ring
      calc Real.sqrt (q (L τ))
          = Real.sqrt ((Real.sinh τ / Real.cosh τ) ^ 2 * (A * (q (L τ) / (A - L τ)))) :=
              congrArg Real.sqrt hq_eq'
        _ = (Real.sinh τ / Real.cosh τ) * Real.sqrt (A * (q (L τ) / (A - L τ))) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_pos hsinh_pos hcosh_pos).le]
    have hs_ne : Real.sinh τ ≠ 0 := hsinh_pos.ne'
    have hc_ne : Real.cosh τ ≠ 0 := hcosh_pos.ne'
    have hsq_ne : Real.sqrt (A * (q (L τ) / (A - L τ))) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos hA_pos hratio_pos)).ne'
    change (2 * A / Real.cosh τ ^ 2) / Real.sqrt (A * (q (L τ) / (A - L τ))) = h τ
    dsimp only [h]
    change (2 * A / Real.cosh τ ^ 2) / Real.sqrt (A * (q (L τ) / (A - L τ))) =
      (2 * A * Real.sinh τ / Real.cosh τ ^ 3) / Real.sqrt (q (L τ))
    rw [hsqrt_eq]
    field_simp [hs_ne, hc_ne, hsq_ne]
  have hh_cont_pos : ∀ {τ : ℝ}, 0 < τ → ContinuousAt h τ := fun {τ} hτ ↦ by
    have hnum : ContinuousAt (fun x ↦ 2 * A * Real.sinh x / Real.cosh x ^ 3) τ :=
      ((continuous_const.mul Real.continuous_sinh).div (Real.continuous_cosh.pow 3)
        fun x ↦ pow_ne_zero 3 (Real.cosh_pos x).ne').continuousAt
    have hden : ContinuousAt (fun x ↦ Real.sqrt (q (L x))) τ :=
      (Real.continuous_sqrt.comp (hq_cont.comp hL_cont)).continuousAt
    have hden_ne : Real.sqrt (q (L τ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (hq_pos (L τ) ⟨hL_pos τ, hL_lt_A hτ⟩)).ne'
    exact hnum.div hden hden_ne
  let h_ext : ℝ → ℝ := fun τ ↦ if τ = 0 then 2 * Real.sqrt (A / (-deriv q A)) else h τ
  have hh_ext_cont : ContinuousOn h_ext (Icc 0 ξ) := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
    · rw [ContinuousWithinAt]
      have h0 : h_ext 0 = 2 * Real.sqrt (A / (-deriv q A)) := by simp [h_ext]
      rw [h0]
      refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
      refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
      by_cases hx0 : x = 0
      · simp [h_ext, hx0, hε]
      · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
        simpa [h_ext, hx0] using hball hx_pos hdist
    · have heq : h_ext =ᶠ[𝓝 τ] h := by
        filter_upwards [isOpen_Ioi.mem_nhds hτ_pos] with x hx
        simp [h_ext, hx.ne']
      exact ((hh_cont_pos hτ_pos).congr heq.symm).continuousWithinAt
  have hh_ext_int : IntervalIntegrable h_ext volume 0 ξ :=
    hh_ext_cont.intervalIntegrable_of_Icc hξ.le
  have hh_ae : EqOn h_ext h (Ioc 0 ξ) := fun τ hτ ↦ by simp [h_ext, hτ.1.ne']
  have hh_int : IntervalIntegrable h volume 0 ξ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hξ.le] at hh_ext_int ⊢
    exact hh_ext_int.congr_fun hh_ae measurableSet_Ioc
  have hsub_delta : ∀ δ ∈ Ioo 0 ξ,
      ∫ t in (L ξ)..(L δ), (Real.sqrt (q t))⁻¹ = ∫ τ in δ..ξ, h τ := by
    intro δ hδ
    have hf_cont : ContinuousOn (fun t ↦ (Real.sqrt (q t))⁻¹) (L '' uIcc δ ξ) := by
      intro t ht
      rcases ht with ⟨τ, hτ, rfl⟩
      rw [uIcc_of_le hδ.2.le] at hτ
      have hτ_pos : 0 < τ := lt_of_lt_of_le hδ.1 hτ.1
      have hq_t : 0 < q (L τ) := hq_pos (L τ) ⟨hL_pos τ, hL_lt_A hτ_pos⟩
      exact ((Real.continuous_sqrt.comp hq_cont).continuousAt.inv₀
        (Real.sqrt_pos.mpr hq_t).ne').continuousWithinAt
    have hL'_cont : ContinuousOn (fun τ ↦ -(2 * A * Real.sinh τ / Real.cosh τ ^ 3))
        (uIcc δ ξ) :=
      (((continuous_const.mul Real.continuous_sinh).div (Real.continuous_cosh.pow 3)
        fun x ↦ pow_ne_zero 3 (Real.cosh_pos x).ne').neg).continuousOn
    have hcov := intervalIntegral.integral_comp_mul_deriv'
      (a := δ) (b := ξ) (f := L) (f' := fun τ ↦ -(2 * A * Real.sinh τ / Real.cosh τ ^ 3))
      (g := fun t ↦ (Real.sqrt (q t))⁻¹)
      (fun τ _ ↦ hL_deriv τ) hL'_cont hf_cont
    rw [intervalIntegral.integral_symm (L δ) (L ξ), ← hcov, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    dsimp only [Function.comp_apply, h]
    ring
  have hinv_int : IntervalIntegrable (fun t ↦ (Real.sqrt (q t))⁻¹) volume (L ξ) A :=
    integrableOn_inv_sqrt_q hq_cont.continuousOn hq_diffA hq_pos hq_A hq'_A (L ξ)
      ⟨hL_pos ξ, hL_lt_A hξ⟩
  have hLHS_tend : Tendsto (fun δ ↦ ∫ t in (L ξ)..(L δ), (Real.sqrt (q t))⁻¹)
      (𝓝[>] 0) (𝓝 (∫ t in (L ξ)..A, (Real.sqrt (q t))⁻¹)) := by
    have hprim : ContinuousOn (fun u ↦ ∫ t in (L ξ)..u, (Real.sqrt (q t))⁻¹) (uIcc (L ξ) A) :=
      intervalIntegral.continuousOn_primitive_interval' hinv_int left_mem_uIcc
    rw [uIcc_of_le (hL_lt_A hξ).le] at hprim
    have hL_in : Tendsto L (𝓝[>] 0) (𝓝[Icc (L ξ) A] A) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hL_tend0 ?_
      filter_upwards [Ioo_mem_nhdsGT hξ] with δ hδ
      exact ⟨(hL_anti hδ.1.le hξ.le hδ.2).le, (hL_lt_A hδ.1).le⟩
    exact (hprim A ⟨(hL_lt_A hξ).le, le_rfl⟩).tendsto.comp hL_in
  have hRHS_tend : Tendsto (fun δ ↦ ∫ τ in δ..ξ, h τ)
      (𝓝[>] 0) (𝓝 (∫ τ in (0 : ℝ)..ξ, h τ)) := by
    have hprim : ContinuousOn (fun u ↦ -(∫ τ in ξ..u, h τ)) (uIcc 0 ξ) :=
      (intervalIntegral.continuousOn_primitive_interval' hh_int right_mem_uIcc).neg
    have hprim_eq : ContinuousOn (fun u ↦ ∫ τ in u..ξ, h τ) (uIcc 0 ξ) :=
      hprim.congr fun u _ ↦ by dsimp only; rw [intervalIntegral.integral_symm ξ u]
    rw [uIcc_of_le hξ.le] at hprim_eq
    have hid_in : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝[Icc 0 ξ] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_id.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [Ioo_mem_nhdsGT hξ] with δ hδ; exact ⟨hδ.1.le, hδ.2.le⟩)
    exact (hprim_eq 0 ⟨le_rfl, hξ.le⟩).tendsto.comp hid_in
  have hint_eq : ∫ t in (L ξ)..A, (Real.sqrt (q t))⁻¹ = ∫ τ in (0 : ℝ)..ξ, h τ :=
    tendsto_nhds_unique hLHS_tend (hRHS_tend.congr'
      (by filter_upwards [Ioo_mem_nhdsGT hξ] with δ hδ; exact (hsub_delta δ hδ).symm))
  have hZ_eq : quadratureZ κ q A (A / Real.cosh ξ ^ 2) =
      Real.sqrt (κ / 2) * ∫ τ in (0 : ℝ)..ξ, h τ := by
    rw [quadratureZ_def]
    exact congrArg (Real.sqrt (κ / 2) * ·) hint_eq
  exact ⟨hh_int, hlim, hZ_eq⟩

end Papers.arxiv_2610_36198
