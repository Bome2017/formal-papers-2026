module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyuan Yu, Zhi Chang, Shiwei Lan,
   "Probabilistic Geodesic Flow Matching on Location-Scale Families", arXiv:2609.34613 (v1),
   https://arxiv.org/abs/2609.34613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34613.PoincareGeodesic

import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Poincaré Hyperbolic Flow, Euler–Lagrange Equations, and Boundary Limits

This module formalizes the hyperbolic `sech`/`tanh` parametrization, Euler–Lagrange geodesic
equations, conditional geodesic vector field and ODE identities, hybrid conditional flow,
sinusoidal limit, and boundary Fisher–Rao blowup in Zeyuan Yu, Zhi Chang, and Shiwei Lan,
*Probabilistic Geodesic Flow Matching on Location-Scale Families* (`arXiv:2609.34613v1`), under
standard Lean axioms.

## Main declarations

* `sin_two_mul_arctan_exp_neg`, `cos_two_mul_arctan_exp_neg`,
  `poincareSemicircle_eq_hyperbolic`: hyperbolic `sech`/`tanh` equivalence and boundary system.
* `poincareGeodesic_eulerLagrange`: second-order Fisher–Rao Euler–Lagrange equations.
* `hasDerivAt_affineFlow_poincareGeodesic`, `poincareConditionalFlow_and_deriv`,
  `poincareSemicircle_hyperbolic_conditionalFlow`: explicit conditional geodesic flows, vector
  fields, and `HasDerivAt` ODE identities.
* `hybridConditionalFlow`, `hybridConditionalFlow_endpoints_and_deriv`: piecewise geodesic–linear
  hybrid conditional flow, endpoints, and branchwise derivatives.
* `tendsto_semicircle_sinusoidal_limit`, `tendsto_expPowerFisherRaoDist_nhdsWithin_zero`,
  `tendsto_abs_semicircleLogSpeed_nhdsWithin_zero`: sinusoidal limit and boundary blowup.

## Source correspondence

* `pgFM_arXiv.tex` (`arXiv:2609.34613v1`): Section 4 (`\label{eq:pgvf}`, sinusoidal limit, and
  hybrid conditional flow limitation) and Appendix A (`\label{eq:geod_qep}`, hyperbolic
  conditional flow specialization).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_34613

open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped ENNReal RealInnerProductSpace Topology

/-! ### Hyperbolic Equivalence, Geodesic ODEs, Conditional Flow, Sinusoidal Limit, and Blowup -/

section HyperbolicAndFlow

variable {ι : Type*} [Fintype ι]

/-- Bridge identity `sin (2 * arctan (exp (-s))) = (cosh s)⁻¹`. -/
theorem sin_two_mul_arctan_exp_neg (s : ℝ) :
    Real.sin (2 * Real.arctan (Real.exp (-s))) = (Real.cosh s)⁻¹ := by
  rw [(sin_cos_two_mul_arctan (Real.exp (-s))).1, Real.cosh_eq, Real.exp_neg s]
  field_simp [(Real.exp_pos s).ne']

/-- Bridge identity `cos (2 * arctan (exp (-s))) = tanh s`. -/
theorem cos_two_mul_arctan_exp_neg (s : ℝ) :
    Real.cos (2 * Real.arctan (Real.exp (-s))) = Real.tanh s := by
  rw [(sin_cos_two_mul_arctan (Real.exp (-s))).2, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq,
    Real.cosh_eq, Real.exp_neg s]
  field_simp [(Real.exp_pos s).ne']

/-- Hyperbolic `sech`/`tanh` equivalence, boundary algebraic system, and generating vector field
formula for `μ₁ ≠ μ₀`. -/
theorem poincareSemicircle_eq_hyperbolic {d : ℕ} {q : ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ ι} {σ₀ σ₁ : ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hμ : μ₁ ≠ μ₀) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    let Δ := ‖μ₁ - μ₀‖
    let ω := -semicircleLogSpeed d q Δ σ₀ σ₁
    let α := -Real.log (Real.tan (semicircleTheta0 d q Δ σ₀ σ₁ / 2))
    let κ := ω * geodesicAspectRatio d q / semicircleRadius d q Δ σ₀ σ₁
    0 < ω ∧ 0 < κ ∧ Real.tanh (ω + α) ≠ Real.tanh α ∧
      (ω / κ) * (Real.cosh α)⁻¹ = σ₀ ∧
      (ω / κ) * (Real.cosh (ω + α))⁻¹ = σ₁ ∧
      κ = Δ * (κ ^ 2 * √(expPowerFisherLocConst d q / expPowerFisherScaleConst d q) /
        (ω * (Real.tanh (ω + α) - Real.tanh α))) ∧
      (∀ t : ℝ, poincareSemicircleLoc d q μ₀ μ₁ σ₀ σ₁ t =
        μ₀ + ((Real.tanh (ω * t + α) - Real.tanh α) /
          (Real.tanh (ω + α) - Real.tanh α)) • (μ₁ - μ₀)) ∧
      (∀ t : ℝ, poincareSemicircleScale d q μ₀ μ₁ σ₀ σ₁ t =
        (ω / κ) * (Real.cosh (ω * t + α))⁻¹) ∧
      (∀ (t : ℝ) (x : EuclideanSpace ℝ ι),
        locationScaleVectorField (poincareSemicircleLoc d q μ₀ μ₁ σ₀ σ₁)
          (poincareSemicircleScale d q μ₀ μ₁ σ₀ σ₁) t x =
        ω • (((1 - Real.tanh (ω * t + α) * Real.tanh α) /
          (Real.tanh (ω + α) - Real.tanh α)) • (μ₁ - μ₀) -
          Real.tanh (ω * t + α) • (x - μ₀))) := by
  intro Δ ω α κ
  have hΔ : 0 < Δ := norm_sub_pos_iff.mpr hμ
  have hlam := geodesicAspectRatio_pos hμc hσc
  have hR := semicircleRadius_pos Δ σ₁ hμc hσc hσ₀
  have ht0 := tan_half_semicircleTheta0_pos Δ σ₁ hμc hσc hσ₀
  have hω : 0 < ω := neg_pos.mpr (semicircleLogSpeed_neg_of_pos hμc hσc hΔ hσ₀ hσ₁)
  have hκ : 0 < κ := div_pos (mul_pos hω hlam) hR
  have hωκ : ω / κ = semicircleRadius d q Δ σ₀ σ₁ / geodesicAspectRatio d q := by
    dsimp only [κ]; field_simp [hω.ne', hlam.ne', hR.ne']
  have hθ_eq : ∀ t : ℝ, semicircleAngle d q Δ σ₀ σ₁ t =
      2 * Real.arctan (Real.exp (-(ω * t + α))) := fun t ↦ by
    rw [semicircleAngle_apply]; congr 2
    rw [show -(ω * t + α) = semicircleLogSpeed d q Δ σ₀ σ₁ * t +
        Real.log (Real.tan (semicircleTheta0 d q Δ σ₀ σ₁ / 2)) by dsimp only [ω, α]; ring,
      Real.exp_add, Real.exp_log ht0]
  have hsc_eq : ∀ t : ℝ, poincareSemicircleScale d q μ₀ μ₁ σ₀ σ₁ t =
      (ω / κ) * (Real.cosh (ω * t + α))⁻¹ := fun t ↦ by
    rw [poincareSemicircleScale_apply, hθ_eq t, sin_two_mul_arctan_exp_neg, hωκ]
  have hx_eq : ∀ t : ℝ, semicircleProj d q Δ σ₀ σ₁ t =
      semicircleCenter d q Δ σ₀ σ₁ + semicircleRadius d q Δ σ₀ σ₁ * Real.tanh (ω * t + α) := by
    intro t; rw [semicircleProj_apply, hθ_eq t, cos_two_mul_arctan_exp_neg]
  obtain ⟨hx0, hx1, hs0, hs1, _, _⟩ := semicircleProj_and_scale_properties hμc hσc hΔ.ne' hσ₀ hσ₁
  have hx0' : semicircleCenter d q Δ σ₀ σ₁ + semicircleRadius d q Δ σ₀ σ₁ * Real.tanh α = 0 := by
    have h := hx_eq 0; simp only [mul_zero, zero_add] at h; linarith
  have hx1' : semicircleRadius d q Δ σ₀ σ₁ * (Real.tanh (ω + α) - Real.tanh α) = Δ := by
    have h := hx_eq 1; simp only [mul_one] at h; linarith
  have htanh_ne : Real.tanh (ω + α) ≠ Real.tanh α := fun heq ↦ by
    rw [heq, sub_self, mul_zero] at hx1'; exact hΔ.ne' hx1'.symm
  have hD : Real.tanh (ω + α) - Real.tanh α ≠ 0 := sub_ne_zero.mpr htanh_ne
  have hsub_tanh : Real.tanh (ω + α) - Real.tanh α = Δ / semicircleRadius d q Δ σ₀ σ₁ := by
    rw [eq_div_iff hR.ne']; linarith [hx1']
  have hloc_eq : ∀ t : ℝ, poincareSemicircleLoc d q μ₀ μ₁ σ₀ σ₁ t =
      μ₀ + ((Real.tanh (ω * t + α) - Real.tanh α) /
        (Real.tanh (ω + α) - Real.tanh α)) • (μ₁ - μ₀) := fun t ↦ by
    have hproj : semicircleProj d q Δ σ₀ σ₁ t =
        Δ * ((Real.tanh (ω * t + α) - Real.tanh α) / (Real.tanh (ω + α) - Real.tanh α)) := by
      calc semicircleProj d q Δ σ₀ σ₁ t
        _ = semicircleRadius d q Δ σ₀ σ₁ * (Real.tanh (ω * t + α) - Real.tanh α) := by
            linarith [hx_eq t, hx0']
        _ = Δ * ((Real.tanh (ω * t + α) - Real.tanh α) / (Real.tanh (ω + α) - Real.tanh α)) := by
            rw [hsub_tanh]; field_simp [hR.ne', hΔ.ne']
    rw [poincareSemicircleLoc_apply]
    change μ₀ + semicircleProj d q Δ σ₀ σ₁ t • (Δ⁻¹ • (μ₁ - μ₀)) = _
    rw [hproj, mul_comm Δ _, ← smul_smul, smul_smul Δ Δ⁻¹, mul_inv_cancel₀ hΔ.ne', one_smul]
  refine ⟨hω, hκ, htanh_ne, ?_, ?_, ?_, hloc_eq, hsc_eq, fun t x ↦ ?_⟩
  · have h := hsc_eq 0
    simp only [mul_zero, zero_add, poincareSemicircleScale_eq_semicircleScale] at h
    exact h.symm.trans hs0
  · have h := hsc_eq 1
    simp only [mul_one, poincareSemicircleScale_eq_semicircleScale] at h; exact h.symm.trans hs1
  · rw [show √(expPowerFisherLocConst d q / expPowerFisherScaleConst d q) =
      (geodesicAspectRatio d q)⁻¹ by rw [geodesicAspectRatio_apply, ← Real.sqrt_inv, inv_div],
      hsub_tanh]; dsimp only [κ]; field_simp [hω.ne', hlam.ne', hR.ne', hΔ.ne']
  · set s := ω * t + α
    have hlin : HasDerivAt (fun τ : ℝ ↦ ω * τ + α) ω t :=
      (((hasDerivAt_id t).const_mul ω).add_const α).congr_deriv (by simp)
    have hd_loc : HasDerivAt (poincareSemicircleLoc d q μ₀ μ₁ σ₀ σ₁)
        ((ω * (1 / Real.cosh s ^ 2) / (Real.tanh (ω + α) - Real.tanh α)) • (μ₁ - μ₀)) t := by
      rw [funext hloc_eq]
      exact ((((((Real.hasDerivAt_tanh s).comp t hlin).sub_const (Real.tanh α)).div_const
        (Real.tanh (ω + α) - Real.tanh α)).smul_const (μ₁ - μ₀)).const_add μ₀).congr_deriv
        (by congr 1; ring)
    have hd_sc : HasDerivAt (poincareSemicircleScale d q μ₀ μ₁ σ₀ σ₁)
        ((ω / κ) * (-Real.tanh s * (Real.cosh s)⁻¹ * ω)) t := by
      rw [funext hsc_eq]
      exact (((Real.hasDerivAt_inv_cosh s).comp t hlin).const_mul (ω / κ)).congr_deriv (by ring)
    have hch_ne : (Real.cosh s)⁻¹ ≠ 0 := inv_ne_zero (Real.cosh_pos s).ne'
    have hωκ_ne : ω / κ ≠ 0 := div_ne_zero hω.ne' hκ.ne'
    rw [locationScaleVectorField_apply, hd_loc.deriv, hd_sc.deriv, hsc_eq t, hloc_eq t,
      ← Real.one_sub_tanh_sq s,
      show (ω / κ * (-Real.tanh s * (Real.cosh s)⁻¹ * ω)) / ((ω / κ) * (Real.cosh s)⁻¹) =
        -(ω * Real.tanh s) by field_simp [hωκ_ne, hch_ne]]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hD]; ring

/-- Second-order Euler–Lagrange geodesic equations satisfied by the unified Fisher–Rao geodesic
`(poincareGeodesicLoc, poincareGeodesicScale)` for all `μ₀, μ₁` and all `t : ℝ`. -/
theorem poincareGeodesic_eulerLagrange {d : ℕ} {q : ℝ}
    (μ₀ μ₁ : EuclideanSpace ℝ ι) {σ₀ σ₁ : ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (t : ℝ) :
    let μ := poincareGeodesicLoc d q μ₀ μ₁ σ₀ σ₁
    let σ := poincareGeodesicScale d q μ₀ μ₁ σ₀ σ₁
    deriv (deriv μ) t - (2 / σ t) • (deriv σ t • deriv μ t) = 0 ∧
      deriv (deriv σ) t +
        (expPowerFisherLocConst d q / (expPowerFisherScaleConst d q * σ t)) * ‖deriv μ t‖ ^ 2 -
        deriv σ t ^ 2 / σ t = 0 := by
  intro μ σ
  rcases eq_or_ne μ₀ μ₁ with rfl | hμ0
  · have hμ_eq : μ = fun _ : ℝ ↦ μ₀ := funext fun _ ↦ by simp [μ]
    have hσ_eq : σ = fun s : ℝ ↦ σ₀ ^ (1 - s) * σ₁ ^ s := funext fun _ ↦ by simp [σ]
    have hdσ_eq : deriv σ = fun s : ℝ ↦ Real.log (σ₁ / σ₀) * σ s := funext fun s ↦ by
      rw [hσ_eq, (hasDerivAt_verticalScale hσ₀ hσ₁ s).deriv]
    have hddσ : HasDerivAt (deriv σ) (Real.log (σ₁ / σ₀) ^ 2 * σ t) t := by
      rw [hdσ_eq]; exact ((hσ_eq ▸ hasDerivAt_verticalScale hσ₀ hσ₁ t).const_mul
        (Real.log (σ₁ / σ₀))).congr_deriv (by rw [hσ_eq]; ring)
    have hσt_pos := poincareGeodesicScale_pos μ₀ μ₀ hμc hσc hσ₀ hσ₁ t
    have hdμ_eq : deriv μ = fun _ : ℝ ↦ 0 := funext fun _ ↦ by rw [hμ_eq, deriv_const]
    rw [hdμ_eq, deriv_const, smul_zero, smul_zero, sub_self, norm_zero, hddσ.deriv, hdσ_eq]
    exact ⟨rfl, by field_simp [hσt_pos.ne']; ring⟩
  · have hμ : μ₁ ≠ μ₀ := hμ0.symm; have hΔ : ‖μ₁ - μ₀‖ ≠ 0 := norm_sub_eq_zero_iff.not.mpr hμ
    have hlam := geodesicAspectRatio_pos hμc hσc; have hlam2 := geodesicAspectRatio_sq hμc.le hσc.le
    have hR := semicircleRadius_pos ‖μ₁ - μ₀‖ σ₁ hμc hσc hσ₀
    have hμ_eq : μ = poincareSemicircleLoc d q μ₀ μ₁ σ₀ σ₁ :=
      funext (poincareGeodesicLoc_of_ne d q hμ σ₀ σ₁)
    have hσ_eq : σ = poincareSemicircleScale d q μ₀ μ₁ σ₀ σ₁ :=
      funext (poincareGeodesicScale_of_ne d q hμ σ₀ σ₁)
    set e := ‖μ₁ - μ₀‖⁻¹ • (μ₁ - μ₀)
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hΔ]
    set R := semicircleRadius d q ‖μ₁ - μ₀‖ σ₀ σ₁
    set L := semicircleLogSpeed d q ‖μ₁ - μ₀‖ σ₀ σ₁
    set lam := geodesicAspectRatio d q
    set θ : ℝ → ℝ := semicircleAngle d q ‖μ₁ - μ₀‖ σ₀ σ₁
    have hθt := semicircleAngle_mem_Ioo ‖μ₁ - μ₀‖ σ₁ t hμc hσc hσ₀
    have hsin' : Real.sin (semicircleAngle d q ‖μ₁ - μ₀‖ σ₀ σ₁ t) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hθt.1 hθt.2).ne'
    have hσt_pos := poincareGeodesicScale_pos μ₀ μ₁ hμc hσc hσ₀ hσ₁ t
    have hlam' : geodesicAspectRatio d q ≠ 0 := hlam.ne'
    have hR' : semicircleRadius d q ‖μ₁ - μ₀‖ σ₀ σ₁ ≠ 0 := hR.ne'
    have hdμ_fun : deriv μ = fun s ↦ ((-L * lam ^ 2 / R) * σ s ^ 2) • e := funext fun s ↦ by
      rw [hμ_eq, (hasDerivAt_poincareSemicircle d q μ₀ μ₁ σ₀ σ₁ s).1.deriv, hσ_eq,
        poincareSemicircleScale_apply]; congr 1; dsimp only [R, L, lam]; field_simp [hlam', hR']
    have hdσ_at : HasDerivAt σ ((R * L / lam) * Real.sin (θ t) * Real.cos (θ t)) t := by
      rw [hσ_eq]; exact (hasDerivAt_poincareSemicircle d q μ₀ μ₁ σ₀ σ₁ t).2
    have hddμ : HasDerivAt (deriv μ) (((-L * lam ^ 2 / R) * (2 * σ t * deriv σ t)) • e) t := by
      rw [hdμ_fun]; exact ((((hdσ_at.pow 2).congr_deriv (by rw [hdσ_at.deriv]; ring)).const_mul
        (-L * lam ^ 2 / R)).smul_const e)
    have hdσ_fun : deriv σ = fun s ↦ (R * L / lam) * (Real.sin (θ s) * Real.cos (θ s)) :=
      funext fun s ↦ by
        rw [hσ_eq, (hasDerivAt_poincareSemicircle d q μ₀ μ₁ σ₀ σ₁ s).2.deriv, mul_assoc]
    have hθ_d := hasDerivAt_semicircleAngle d q ‖μ₁ - μ₀‖ σ₀ σ₁ t
    have hddσ : HasDerivAt (deriv σ)
        ((R * L ^ 2 / lam) * Real.sin (θ t) * (Real.cos (θ t) ^ 2 - Real.sin (θ t) ^ 2)) t := by
      rw [hdσ_fun]; exact (((hθ_d.sin.mul hθ_d.cos).const_mul (R * L / lam))).congr_deriv
        (by dsimp only [θ]; ring)
    refine ⟨?_, ?_⟩
    · rw [hddμ.deriv, congrFun hdμ_fun t]; ext i
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      field_simp [hσt_pos.ne']; ring
    · rw [hddσ.deriv, hμ_eq, (hasDerivAt_poincareSemicircle d q μ₀ μ₁ σ₀ σ₁ t).1.deriv,
        hdσ_at.deriv, hσ_eq, poincareSemicircleScale_apply, norm_smul, he_norm, mul_one,
        Real.norm_eq_abs, sq_abs]
      have hratio : expPowerFisherLocConst d q / expPowerFisherScaleConst d q = 1 / lam ^ 2 := by
        dsimp only [lam]; rw [hlam2]; field_simp [hμc.ne', hσc.ne']
      have hrew : expPowerFisherLocConst d q /
          (expPowerFisherScaleConst d q * (R / lam * Real.sin (θ t))) =
          (expPowerFisherLocConst d q / expPowerFisherScaleConst d q) /
            (R / lam * Real.sin (θ t)) := by ring
      dsimp only [R, L, lam, θ] at hrew hratio ⊢
      rw [hrew, hratio]; field_simp [hlam', hR', hsin']; ring

/-- Time-derivative ODE identity `HasDerivAt (fun s ↦ affineFlow μ σ s x)
(locationScaleVectorField μ σ t (affineFlow μ σ t x)) t` for the unified Poincaré geodesic. -/
theorem hasDerivAt_affineFlow_poincareGeodesic {d : ℕ} {q : ℝ}
    (μ₀ μ₁ : EuclideanSpace ℝ ι) {σ₀ σ₁ : ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    let μ := poincareGeodesicLoc d q μ₀ μ₁ σ₀ σ₁
    let σ := poincareGeodesicScale d q μ₀ μ₁ σ₀ σ₁
    HasDerivAt (fun s ↦ affineFlow μ σ s x)
      (locationScaleVectorField μ σ t (affineFlow μ σ t x)) t := by
  intro μ σ
  have hσt := poincareGeodesicScale_pos μ₀ μ₁ hμc hσc hσ₀ hσ₁ t
  have hvf : locationScaleVectorField μ σ t (affineFlow μ σ t x) =
      deriv μ t + deriv σ t • x := by
    rw [locationScaleVectorField_apply, affineFlow_apply, add_sub_cancel_left, smul_smul,
      div_mul_cancel₀ _ hσt.ne']
  rw [hvf, show (fun s ↦ affineFlow μ σ s x) = fun s ↦ μ s + σ s • x from
    funext fun s ↦ affineFlow_apply μ σ s x]
  rcases eq_or_ne μ₀ μ₁ with rfl | hμ0
  · have hμ_eq : μ = fun _ : ℝ ↦ μ₀ := funext fun _ ↦ by simp [μ]
    have hσ_eq : σ = fun s : ℝ ↦ σ₀ ^ (1 - s) * σ₁ ^ s := funext fun _ ↦ by simp [σ]
    have hdμ : HasDerivAt μ (deriv μ t) t := by
      rw [hμ_eq, deriv_const]; exact hasDerivAt_const t μ₀
    have hdσ_at := hasDerivAt_verticalScale hσ₀ hσ₁ t
    have hdσ : HasDerivAt σ (deriv σ t) t := by rw [hσ_eq, hdσ_at.deriv]; exact hdσ_at
    exact hdμ.add (hdσ.smul_const x)
  · have hμ : μ₁ ≠ μ₀ := hμ0.symm
    have hμ_eq : μ = poincareSemicircleLoc d q μ₀ μ₁ σ₀ σ₁ :=
      funext (poincareGeodesicLoc_of_ne d q hμ σ₀ σ₁)
    have hσ_eq : σ = poincareSemicircleScale d q μ₀ μ₁ σ₀ σ₁ :=
      funext (poincareGeodesicScale_of_ne d q hμ σ₀ σ₁)
    obtain ⟨hdμ_at, hdσ_at⟩ := hasDerivAt_poincareSemicircle d q μ₀ μ₁ σ₀ σ₁ t
    have hdμ : HasDerivAt μ (deriv μ t) t := by rw [hμ_eq, hdμ_at.deriv]; exact hdμ_at
    have hdσ : HasDerivAt σ (deriv σ t) t := by rw [hσ_eq, hdσ_at.deriv]; exact hdσ_at
    exact hdμ.add (hdσ.smul_const x)

/-- Conditional geodesic flow and vector field formula for `x₁ ≠ 0`, `μ₀ = 0`, `σ₀ = 1`, and
`σ₁ = σ_min > 0`. -/
theorem poincareConditionalFlow_and_deriv {d : ℕ} {q : ℝ}
    {x₁ : EuclideanSpace ℝ ι} (hx₁ : x₁ ≠ 0) {σ_min : ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hσm : 0 < σ_min) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    let μ := poincareGeodesicLoc d q 0 x₁ 1 σ_min
    let σ := poincareGeodesicScale d q 0 x₁ 1 σ_min
    let R := semicircleRadius d q ‖x₁‖ 1 σ_min
    let L := semicircleLogSpeed d q ‖x₁‖ 1 σ_min
    let θ := semicircleAngle d q ‖x₁‖ 1 σ_min t
    affineFlow μ σ t x =
        semicircleProj d q ‖x₁‖ 1 σ_min t • (‖x₁‖⁻¹ • x₁) +
          ((R / geodesicAspectRatio d q) * Real.sin θ) • x ∧
      deriv (fun s ↦ affineFlow μ σ s x) t = locationScaleVectorField μ σ t (affineFlow μ σ t x) ∧
      locationScaleVectorField μ σ t (affineFlow μ σ t x) =
        (R * L * Real.sin θ) •
          ((-Real.sin θ) • (‖x₁‖⁻¹ • x₁) +
            ((geodesicAspectRatio d q)⁻¹ * Real.cos θ) • x) := by
  intro μ σ R L θ
  have hμ_eq : μ = poincareSemicircleLoc d q 0 x₁ 1 σ_min :=
    funext (poincareGeodesicLoc_of_ne d q hx₁ 1 σ_min)
  have hσ_eq : σ = poincareSemicircleScale d q 0 x₁ 1 σ_min :=
    funext (poincareGeodesicScale_of_ne d q hx₁ 1 σ_min)
  have hσt_pos := poincareGeodesicScale_pos 0 x₁ hμc hσc zero_lt_one hσm t
  obtain ⟨hdμ, hdσ⟩ := hasDerivAt_poincareSemicircle d q 0 x₁ 1 σ_min t
  have hflow_d := hasDerivAt_affineFlow_poincareGeodesic 0 x₁ hμc hσc zero_lt_one hσm t x
  have hvf : locationScaleVectorField μ σ t (affineFlow μ σ t x) = deriv μ t + deriv σ t • x := by
    rw [locationScaleVectorField_apply, affineFlow_apply, add_sub_cancel_left, smul_smul,
      div_mul_cancel₀ _ hσt_pos.ne']
  refine ⟨by rw [affineFlow_apply, hμ_eq, hσ_eq, poincareSemicircleLoc_apply,
      poincareSemicircleScale_apply, sub_zero, zero_add], hflow_d.deriv, ?_⟩
  rw [hvf, hμ_eq, hσ_eq, hdμ.deriv, hdσ.deriv]; simp only [sub_zero, smul_add, smul_smul]
  dsimp only [R, L, θ]; congr 1 <;> congr 1 <;> ring

/-- Hyperbolic specialization of `poincareSemicircle_eq_hyperbolic` to `(0, x₁, 1, σ_min)` with
`x₁ ≠ 0`, giving the explicit hyperbolic conditional vector field, conditional flow, and
`HasDerivAt` ODE identity. -/
theorem poincareSemicircle_hyperbolic_conditionalFlow {d : ℕ} {q : ℝ}
    {x₁ : EuclideanSpace ℝ ι} (hx₁ : x₁ ≠ 0) {σ_min : ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hσm : 0 < σ_min) :
    let μ := poincareGeodesicLoc d q 0 x₁ 1 σ_min
    let σ := poincareGeodesicScale d q 0 x₁ 1 σ_min
    let ω := -semicircleLogSpeed d q ‖x₁‖ 1 σ_min
    let α := -Real.log (Real.tan (semicircleTheta0 d q ‖x₁‖ 1 σ_min / 2))
    let κ := ω * geodesicAspectRatio d q / semicircleRadius d q ‖x₁‖ 1 σ_min
    0 < ω ∧ 0 < κ ∧ Real.tanh (ω + α) ≠ Real.tanh α ∧
      (∀ (t : ℝ) (x : EuclideanSpace ℝ ι),
        locationScaleVectorField μ σ t x =
          ω • (((1 - Real.tanh (ω * t + α) * Real.tanh α) /
            (Real.tanh (ω + α) - Real.tanh α)) • x₁ - Real.tanh (ω * t + α) • x)) ∧
      (∀ (t : ℝ) (x : EuclideanSpace ℝ ι),
        affineFlow μ σ t x =
          ((Real.tanh (ω * t + α) - Real.tanh α) /
            (Real.tanh (ω + α) - Real.tanh α)) • x₁ +
            ((ω / κ) * (Real.cosh (ω * t + α))⁻¹) • x) ∧
      (∀ (t : ℝ) (x : EuclideanSpace ℝ ι),
        HasDerivAt (fun s ↦ affineFlow μ σ s x)
          (locationScaleVectorField μ σ t (affineFlow μ σ t x)) t) := by
  intro μ σ ω α κ
  obtain ⟨hω, hκ, htanh, _, _, _, hloc, hsc, hvf⟩ :=
    poincareSemicircle_eq_hyperbolic hμc hσc hx₁ zero_lt_one hσm
  simp only [sub_zero] at hω hκ htanh hloc hsc hvf
  have hμ_eq : μ = poincareSemicircleLoc d q 0 x₁ 1 σ_min :=
    funext (poincareGeodesicLoc_of_ne d q hx₁ 1 σ_min)
  have hσ_eq : σ = poincareSemicircleScale d q 0 x₁ 1 σ_min :=
    funext (poincareGeodesicScale_of_ne d q hx₁ 1 σ_min)
  refine ⟨hω, hκ, htanh, fun t x ↦ ?_, fun t x ↦ ?_, fun t x ↦ ?_⟩
  · rw [hμ_eq, hσ_eq]; exact hvf t x
  · rw [affineFlow_apply, hμ_eq, hσ_eq, hloc t, hsc t, zero_add]
  · exact hasDerivAt_affineFlow_poincareGeodesic 0 x₁ hμc hσc zero_lt_one hσm t x

/-- Hybrid conditional flow combining the Poincaré geodesic flow on `t < t_c` with the linear
interpolation path `t • x₁ + (1 - t) • x` on `t_c ≤ t`. -/
def hybridConditionalFlow (d : ℕ) (q σ_min t_c : ℝ)
    (x₁ : EuclideanSpace ℝ ι) (t : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  if t < t_c then
    affineFlow (poincareGeodesicLoc d q 0 x₁ 1 σ_min)
      (poincareGeodesicScale d q 0 x₁ 1 σ_min) t x
  else t • x₁ + (1 - t) • x

/-- Unapplied definitional expansion of `hybridConditionalFlow`. -/
theorem hybridConditionalFlow_def (d : ℕ) (q σ_min t_c : ℝ)
    (x₁ : EuclideanSpace ℝ ι) :
    hybridConditionalFlow d q σ_min t_c x₁ = fun t x ↦
      if t < t_c then
        affineFlow (poincareGeodesicLoc d q 0 x₁ 1 σ_min)
          (poincareGeodesicScale d q 0 x₁ 1 σ_min) t x
      else t • x₁ + (1 - t) • x := by rfl

/-- Pointwise evaluation of `hybridConditionalFlow`. -/
@[simp] theorem hybridConditionalFlow_apply (d : ℕ) (q σ_min t_c : ℝ)
    (x₁ : EuclideanSpace ℝ ι) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    hybridConditionalFlow d q σ_min t_c x₁ t x =
      if t < t_c then
        affineFlow (poincareGeodesicLoc d q 0 x₁ 1 σ_min)
          (poincareGeodesicScale d q 0 x₁ 1 σ_min) t x
      else t • x₁ + (1 - t) • x := by rfl

/-- Endpoint conditions and branchwise ODE derivatives of `hybridConditionalFlow`: the flow maps
`0 ↦ x` for `0 < t_c` and `1 ↦ x₁` for `t_c ≤ 1`, satisfies the Poincaré geodesic ODE for
`t < t_c`, and has linear velocity `x₁ - x` for `t_c < t`. -/
theorem hybridConditionalFlow_endpoints_and_deriv {d : ℕ} {q : ℝ}
    (x₁ : EuclideanSpace ℝ ι) {σ_min : ℝ} (t_c : ℝ)
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hσm : 0 < σ_min) (x : EuclideanSpace ℝ ι) :
    let μ := poincareGeodesicLoc d q 0 x₁ 1 σ_min
    let σ := poincareGeodesicScale d q 0 x₁ 1 σ_min
    (0 < t_c → hybridConditionalFlow d q σ_min t_c x₁ 0 x = x) ∧
      (t_c ≤ 1 → hybridConditionalFlow d q σ_min t_c x₁ 1 x = x₁) ∧
      (∀ t < t_c, HasDerivAt (fun s ↦ hybridConditionalFlow d q σ_min t_c x₁ s x)
        (locationScaleVectorField μ σ t
          (hybridConditionalFlow d q σ_min t_c x₁ t x)) t) ∧
      (∀ t, t_c < t → HasDerivAt (fun s ↦ hybridConditionalFlow d q σ_min t_c x₁ s x)
        (x₁ - x) t) := by
  intro μ σ
  refine ⟨fun ht0 ↦ ?_, fun ht1 ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨hl0, _, hs0, _, _⟩ := poincareGeodesic_endpoints_and_pos 0 x₁ hμc hσc zero_lt_one hσm
    rw [hybridConditionalFlow_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht0 h,
      affineFlow_apply, hl0, hs0, one_smul, zero_add]
  · rw [hybridConditionalFlow_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht1),
      sub_self, zero_smul, add_zero, one_smul]
  · have hgeod := hasDerivAt_affineFlow_poincareGeodesic 0 x₁ hμc hσc zero_lt_one hσm t x
    have hev : (fun s ↦ hybridConditionalFlow d q σ_min t_c x₁ s x) =ᶠ[𝓝 t]
        fun s ↦ affineFlow μ σ s x := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [hybridConditionalFlow_apply, ite_eq_left_iff.mpr fun h ↦ absurd (mem_Iio.mp hs) h]
    rw [hybridConditionalFlow_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    exact hgeod.congr_of_eventuallyEq hev
  · have hlin : HasDerivAt (fun s : ℝ ↦ s • x₁ + (1 - s) • x) (x₁ - x) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • x₁) ((1 : ℝ) • x₁) t :=
        (hasDerivAt_id t).smul_const x₁
      have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x) ((-1 : ℝ) • x) t :=
        (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).smul_const x).congr_deriv
          (by simp)
      exact (h1.add h2).congr_deriv (by simp [sub_eq_add_neg])
    have hev : (fun s ↦ hybridConditionalFlow d q σ_min t_c x₁ s x) =ᶠ[𝓝 t]
        fun s ↦ s • x₁ + (1 - s) • x := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [hybridConditionalFlow_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (mem_Ioi.mp hs).le)]
    exact hlin.congr_of_eventuallyEq hev

/-- Sinusoidal curve limit (`pgFM_arXiv.tex:871–876`): when `‖x₁‖ = geodesicAspectRatio d q`,
letting `σ_min → 0⁺` sends `μ_c → 0`, `R → λ`, `θ₀ → π / 2`, `θ₁ → 0`, preserves the semicircle
locus, and converges along the monotone time reparametrization solving `θ(s(t)) = π(1 - t)/2` on
`t ∈ [0, 1)` (together with `s = 1` at `t = 1`) to the sinusoidal path
`affineFlow (sinusoidalLoc x₁) sinusoidalScale`. -/
theorem tendsto_semicircle_sinusoidal_limit {d : ℕ} {q : ℝ}
    {x₁ : EuclideanSpace ℝ ι} (hμc : 0 < expPowerFisherLocConst d q)
    (hσc : 0 < expPowerFisherScaleConst d q) (hx₁ : ‖x₁‖ = geodesicAspectRatio d q) :
    let lam := geodesicAspectRatio d q
    let reparam : ℝ → ℝ → ℝ := fun σ_min t ↦
      Real.log (Real.tan (Real.pi * (1 - t) / 4) /
        Real.tan (semicircleTheta0 d q ‖x₁‖ 1 σ_min / 2)) /
        semicircleLogSpeed d q ‖x₁‖ 1 σ_min
    Tendsto (fun σ_min ↦ semicircleCenter d q ‖x₁‖ 1 σ_min) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun σ_min ↦ semicircleRadius d q ‖x₁‖ 1 σ_min) (𝓝[>] 0) (𝓝 lam) ∧
      Tendsto (fun σ_min ↦ semicircleTheta0 d q ‖x₁‖ 1 σ_min) (𝓝[>] 0) (𝓝 (Real.pi / 2)) ∧
      Tendsto (fun σ_min ↦ semicircleTheta1 d q ‖x₁‖ 1 σ_min) (𝓝[>] 0) (𝓝 0) ∧
      (∀ σ_min > 0, ∀ s : ℝ,
        (semicircleProj d q ‖x₁‖ 1 σ_min s - semicircleCenter d q ‖x₁‖ 1 σ_min) ^ 2 +
          (lam * poincareGeodesicScale d q 0 x₁ 1 σ_min s) ^ 2 =
            semicircleRadius d q ‖x₁‖ 1 σ_min ^ 2) ∧
      (∀ σ_min > 0, StrictMonoOn (reparam σ_min) (Ico 0 1)) ∧
      (∀ t ∈ Ico (0 : ℝ) 1,
        (∀ᶠ σ_min in 𝓝[>] 0, reparam σ_min t ∈ Ioo 0 1 ∧
          semicircleAngle d q ‖x₁‖ 1 σ_min (reparam σ_min t) = Real.pi * (1 - t) / 2) ∧
        Tendsto (fun σ_min ↦ poincareGeodesicLoc d q 0 x₁ 1 σ_min (reparam σ_min t))
          (𝓝[>] 0) (𝓝 (sinusoidalLoc x₁ t)) ∧
        Tendsto (fun σ_min ↦ poincareGeodesicScale d q 0 x₁ 1 σ_min (reparam σ_min t))
          (𝓝[>] 0) (𝓝 (sinusoidalScale t)) ∧
        ∀ x : EuclideanSpace ℝ ι,
          Tendsto (fun σ_min ↦
            affineFlow (poincareGeodesicLoc d q 0 x₁ 1 σ_min)
              (poincareGeodesicScale d q 0 x₁ 1 σ_min) (reparam σ_min t) x)
            (𝓝[>] 0) (𝓝 (affineFlow (sinusoidalLoc x₁) sinusoidalScale t x))) ∧
      (∀ σ_min > 0, poincareGeodesicLoc d q 0 x₁ 1 σ_min 1 = sinusoidalLoc x₁ 1) ∧
      Tendsto (fun σ_min ↦ poincareGeodesicScale d q 0 x₁ 1 σ_min 1)
        (𝓝[>] 0) (𝓝 (sinusoidalScale 1)) ∧
      ∀ x : EuclideanSpace ℝ ι,
        Tendsto (fun σ_min ↦
          affineFlow (poincareGeodesicLoc d q 0 x₁ 1 σ_min)
            (poincareGeodesicScale d q 0 x₁ 1 σ_min) 1 x)
          (𝓝[>] 0) (𝓝 (affineFlow (sinusoidalLoc x₁) sinusoidalScale 1 x)) := by
  intro lam reparam
  have hlam : 0 < lam := geodesicAspectRatio_pos hμc hσc
  have hΔ : 0 < ‖x₁‖ := hx₁ ▸ hlam
  have hx₁_ne : x₁ ≠ 0 := norm_pos_iff.mp hΔ
  have h0_nhds : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hc_lim : Tendsto (fun σ_min ↦ semicircleCenter d q ‖x₁‖ 1 σ_min) (𝓝[>] 0) (𝓝 0) := by
    have hc_eq : (fun σ_min : ℝ ↦ semicircleCenter d q ‖x₁‖ 1 σ_min) =
        fun σ_min ↦ (lam / 2) * σ_min ^ 2 := by
      funext σ_min; rw [semicircleCenter_apply, hx₁]; dsimp only [lam]; field_simp [hlam.ne']; ring
    rw [hc_eq]; simpa using tendsto_const_nhds.mul (h0_nhds.pow 2)
  have hR_lim : Tendsto (fun σ_min ↦ semicircleRadius d q ‖x₁‖ 1 σ_min) (𝓝[>] 0) (𝓝 lam) := by
    simp_rw [semicircleRadius_apply]
    rw [show lam = √(0 ^ 2 + lam ^ 2 * 1 ^ 2) by
      rw [zero_pow two_ne_zero, zero_add, one_pow, mul_one, Real.sqrt_sq hlam.le]]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp ((hc_lim.pow 2).add tendsto_const_nhds)
  have hθ0_lim : Tendsto (fun σ_min ↦ semicircleTheta0 d q ‖x₁‖ 1 σ_min)
      (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
    let g0 : ℝ → ℂ := fun u ↦ ((-u : ℝ) : ℂ) + ((geodesicAspectRatio d q * 1 : ℝ) : ℂ) * Complex.I
    have hslit : g0 0 ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
      simp only [g0, neg_zero, Complex.ofReal_zero, zero_add, mul_one, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      exact hlam.ne'
    have hg0_c : Continuous g0 := by dsimp only [g0]; fun_prop
    have hlim := ((Complex.continuousAt_arg hslit).comp hg0_c.continuousAt).tendsto.comp hc_lim
    have harg0 : Complex.arg (g0 0) = Real.pi / 2 := by
      dsimp only [g0]
      rw [neg_zero, Complex.ofReal_zero, zero_add, mul_one, Complex.arg_real_mul _ hlam,
        Complex.arg_I]
    dsimp only [Function.comp_apply] at hlim
    rw [harg0] at hlim
    exact hlim.congr fun σ_min ↦ by
      simp only [Function.comp_apply, g0, semicircleTheta0_apply, Real.arctan2_def]
  have hθ1_lim : Tendsto (fun σ_min ↦ semicircleTheta1 d q ‖x₁‖ 1 σ_min) (𝓝[>] 0) (𝓝 0) := by
    let g1 : ℝ × ℝ → ℂ := fun p ↦
      ((‖x₁‖ - p.1 : ℝ) : ℂ) + ((geodesicAspectRatio d q * p.2 : ℝ) : ℂ) * Complex.I
    have hslit : g1 (0, 0) ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
      dsimp only [g1]; rw [hx₁, sub_zero, mul_zero, Complex.ofReal_zero, zero_mul, add_zero,
        Complex.ofReal_re]; exact hlam
    have hg1_c : Continuous g1 := by dsimp only [g1]; fun_prop
    have hlim := ((Complex.continuousAt_arg hslit).comp hg1_c.continuousAt).tendsto.comp
      (hc_lim.prodMk_nhds h0_nhds)
    have harg1 : Complex.arg (g1 (0, 0)) = 0 := by
      dsimp only [g1]; rw [hx₁, sub_zero, mul_zero, Complex.ofReal_zero, zero_mul, add_zero,
        Complex.arg_ofReal_of_nonneg hlam.le]
    dsimp only [Function.comp_apply] at hlim
    rw [harg1] at hlim
    exact hlim.congr fun σ_min ↦ by
      simp only [Function.comp_apply, g1, semicircleTheta1_apply, Real.arctan2_def]
  have hc_pos : ∀ σ_min > 0, 0 < semicircleCenter d q ‖x₁‖ 1 σ_min := fun σ_min hσm ↦ by
    rw [semicircleCenter_apply, hx₁]
    have heq : (geodesicAspectRatio d q ^ 2 +
        geodesicAspectRatio d q ^ 2 * (σ_min ^ 2 - 1 ^ 2)) /
        (2 * geodesicAspectRatio d q) = (geodesicAspectRatio d q / 2) * σ_min ^ 2 := by
      field_simp [hlam.ne']; ring
    rw [heq]; exact mul_pos (half_pos hlam) (sq_pos_of_pos hσm)
  have hθ0_gt : ∀ σ_min > 0, Real.pi / 2 < semicircleTheta0 d q ‖x₁‖ 1 σ_min := fun σ_min hσm ↦ by
    have hR := semicircleRadius_pos ‖x₁‖ σ_min hμc hσc zero_lt_one
    have hθ0 := semicircleTheta0_mem_Ioo ‖x₁‖ σ_min hμc hσc zero_lt_one
    have hcos_neg : Real.cos (semicircleTheta0 d q ‖x₁‖ 1 σ_min) < 0 := by
      have hc0 := (semicircleRadius_mul_cos_sin_theta0 d q ‖x₁‖ 1 σ_min).1
      exact neg_of_mul_neg_right (by linarith [hc_pos σ_min hσm]) hR.le
    by_contra hle
    have hcos_nn : 0 ≤ Real.cos (semicircleTheta0 d q ‖x₁‖ 1 σ_min) := by
      simpa only [Real.cos_pi_div_two] using Real.antitoneOn_cos
        ⟨hθ0.1.le, hθ0.2.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ (not_lt.mp hle)
    linarith
  have hlocus : ∀ σ_min > 0, ∀ s : ℝ,
      (semicircleProj d q ‖x₁‖ 1 σ_min s - semicircleCenter d q ‖x₁‖ 1 σ_min) ^ 2 +
        (lam * poincareGeodesicScale d q 0 x₁ 1 σ_min s) ^ 2 =
          semicircleRadius d q ‖x₁‖ 1 σ_min ^ 2 := fun σ_min hσm s ↦ by
    rw [poincareGeodesicScale_of_ne d q hx₁_ne 1 σ_min s,
      poincareSemicircleScale_eq_semicircleScale, sub_zero]
    exact (semicircleProj_and_scale_properties hμc hσc hΔ.ne' zero_lt_one hσm).2.2.2.2.2 s
  have hmono : ∀ σ_min > 0, StrictMonoOn (reparam σ_min) (Ico 0 1) := by
    intro σ_min hσm t₁ ht₁ t₂ ht₂ htt
    have hL_neg : semicircleLogSpeed d q ‖x₁‖ 1 σ_min < 0 :=
      semicircleLogSpeed_neg_of_pos hμc hσc hΔ zero_lt_one hσm
    have ht0 : 0 < Real.tan (semicircleTheta0 d q ‖x₁‖ 1 σ_min / 2) :=
      tan_half_semicircleTheta0_pos ‖x₁‖ σ_min hμc hσc zero_lt_one
    have hq2 : 0 < Real.pi * (1 - t₂) / 4 :=
      div_pos (mul_pos Real.pi_pos (sub_pos.mpr ht₂.2)) (by norm_num)
    have hq1 : Real.pi * (1 - t₁) / 4 < Real.pi / 2 := by nlinarith [Real.pi_pos, ht₁.1]
    have hq2_lt : Real.pi * (1 - t₂) / 4 < Real.pi * (1 - t₁) / 4 := by nlinarith [Real.pi_pos, htt]
    have htan_pos : 0 < Real.tan (Real.pi * (1 - t₂) / 4) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two hq2 (hq2_lt.trans hq1)
    have htan_lt : Real.tan (Real.pi * (1 - t₂) / 4) < Real.tan (Real.pi * (1 - t₁) / 4) :=
      Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [hq2_lt, hq1]⟩
        ⟨by linarith [Real.pi_pos, hq2], hq1⟩ hq2_lt
    have hlog_lt : Real.log (Real.tan (Real.pi * (1 - t₂) / 4) /
          Real.tan (semicircleTheta0 d q ‖x₁‖ 1 σ_min / 2)) <
        Real.log (Real.tan (Real.pi * (1 - t₁) / 4) /
          Real.tan (semicircleTheta0 d q ‖x₁‖ 1 σ_min / 2)) :=
      Real.log_lt_log (div_pos htan_pos ht0) (div_lt_div_of_pos_right htan_lt ht0)
    dsimp only [reparam]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_neg_right hlog_lt (inv_lt_zero.mpr hL_neg)
  refine ⟨hc_lim, hR_lim, hθ0_lim, hθ1_lim, hlocus, hmono, fun t ht ↦ ?_, fun σ_min hσm ↦ ?_, ?_,
      fun x ↦ ?_⟩
  · have hφ_pos : 0 < Real.pi * (1 - t) / 2 :=
      div_pos (mul_pos Real.pi_pos (sub_pos.mpr ht.2)) two_pos
    have hφ_le : Real.pi * (1 - t) / 2 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, ht.1]
    have hev : ∀ᶠ σ_min in 𝓝[>] 0, reparam σ_min t ∈ Ioo 0 1 ∧
        semicircleAngle d q ‖x₁‖ 1 σ_min (reparam σ_min t) = Real.pi * (1 - t) / 2 := by
      filter_upwards [self_mem_nhdsWithin, hθ1_lim.eventually (Iio_mem_nhds hφ_pos)] with
        σ_min hσm hθ1_lt
      have hσm_pos : 0 < σ_min := hσm
      have hθ0_mem := semicircleTheta0_mem_Ioo ‖x₁‖ σ_min hμc hσc zero_lt_one
      have hθ1_mem := semicircleTheta1_mem_Ioo ‖x₁‖ 1 hμc hσc hσm_pos
      have ht0 : 0 < Real.tan (semicircleTheta0 d q ‖x₁‖ 1 σ_min / 2) :=
        tan_half_semicircleTheta0_pos ‖x₁‖ σ_min hμc hσc zero_lt_one
      have ht1 : 0 < Real.tan (semicircleTheta1 d q ‖x₁‖ 1 σ_min / 2) :=
        tan_half_semicircleTheta1_pos ‖x₁‖ 1 hμc hσc hσm_pos
      have hφ_lt_θ0 : Real.pi * (1 - t) / 2 < semicircleTheta0 d q ‖x₁‖ 1 σ_min :=
        lt_of_le_of_lt hφ_le (hθ0_gt σ_min hσm_pos)
      have htan_1φ : Real.tan (semicircleTheta1 d q ‖x₁‖ 1 σ_min / 2) <
          Real.tan (Real.pi * (1 - t) / 4) := by
        rw [show Real.pi * (1 - t) / 4 = (Real.pi * (1 - t) / 2) / 2 by ring]
        exact Real.strictMonoOn_tan
          ⟨by linarith [hθ1_mem.1, Real.pi_pos], by linarith [hθ1_mem.2]⟩
          ⟨by linarith [Real.pi_pos, hφ_pos], by linarith [hφ_lt_θ0, hθ0_mem.2]⟩
          (by linarith)
      have htan_φ0 : Real.tan (Real.pi * (1 - t) / 4) <
          Real.tan (semicircleTheta0 d q ‖x₁‖ 1 σ_min / 2) := by
        rw [show Real.pi * (1 - t) / 4 = (Real.pi * (1 - t) / 2) / 2 by ring]
        exact Real.strictMonoOn_tan
          ⟨by linarith [Real.pi_pos, hφ_pos], by linarith [hφ_lt_θ0, hθ0_mem.2]⟩
          ⟨by linarith [hθ0_mem.1, Real.pi_pos], by linarith [hθ0_mem.2]⟩
          (by linarith)
      have htan_φ_pos : 0 < Real.tan (Real.pi * (1 - t) / 4) := ht1.trans htan_1φ
      have hlog_1 : semicircleLogSpeed d q ‖x₁‖ 1 σ_min <
          Real.log (Real.tan (Real.pi * (1 - t) / 4) /
            Real.tan (semicircleTheta0 d q ‖x₁‖ 1 σ_min / 2)) := by
        rw [semicircleLogSpeed_apply]
        exact Real.log_lt_log (div_pos ht1 ht0) (div_lt_div_of_pos_right htan_1φ ht0)
      have hlog_0 : Real.log (Real.tan (Real.pi * (1 - t) / 4) /
          Real.tan (semicircleTheta0 d q ‖x₁‖ 1 σ_min / 2)) < 0 :=
        Real.log_neg (div_pos htan_φ_pos ht0) ((div_lt_one ht0).mpr htan_φ0)
      have hL_neg : semicircleLogSpeed d q ‖x₁‖ 1 σ_min < 0 :=
        semicircleLogSpeed_neg_of_pos hμc hσc hΔ zero_lt_one hσm_pos
      have hs_mem : reparam σ_min t ∈ Ioo 0 1 := by
        dsimp only [reparam]
        exact ⟨div_pos_of_neg_of_neg hlog_0 hL_neg, (div_lt_one_of_neg hL_neg).mpr hlog_1⟩
      have hang : semicircleAngle d q ‖x₁‖ 1 σ_min (reparam σ_min t) = Real.pi * (1 - t) / 2 := by
        dsimp only [reparam]
        rw [semicircleAngle_apply, mul_div_cancel₀ _ hL_neg.ne,
          Real.exp_log (div_pos htan_φ_pos ht0), div_mul_cancel₀ _ ht0.ne',
          Real.arctan_tan (by linarith [Real.pi_pos, hφ_pos]) (by linarith [hφ_le])]
        ring
      exact ⟨hs_mem, hang⟩
    have hloc_lim : Tendsto
        (fun σ_min ↦ poincareGeodesicLoc d q 0 x₁ 1 σ_min (reparam σ_min t))
        (𝓝[>] 0) (𝓝 (sinusoidalLoc x₁ t)) := by
      have htarget : (0 + lam * Real.cos (Real.pi * (1 - t) / 2)) • (‖x₁‖⁻¹ • x₁) =
          sinusoidalLoc x₁ t := by
        rw [zero_add, hx₁, mul_comm lam _, ← smul_smul, smul_smul lam lam⁻¹,
          mul_inv_cancel₀ hlam.ne', one_smul, show Real.pi * (1 - t) / 2 =
            Real.pi / 2 - Real.pi * t / 2 by ring, Real.cos_pi_div_two_sub, sinusoidalLoc_apply]
      have hlim_aux : Tendsto (fun σ_min ↦
          (semicircleCenter d q ‖x₁‖ 1 σ_min +
            semicircleRadius d q ‖x₁‖ 1 σ_min * Real.cos (Real.pi * (1 - t) / 2)) •
            (‖x₁‖⁻¹ • x₁)) (𝓝[>] 0) (𝓝 (sinusoidalLoc x₁ t)) := by
        rw [← htarget]
        exact ((hc_lim.add (hR_lim.mul tendsto_const_nhds)).smul_const (‖x₁‖⁻¹ • x₁))
      refine hlim_aux.congr' ?_
      filter_upwards [hev] with σ_min ⟨_, hang⟩
      rw [poincareGeodesicLoc_of_ne d q hx₁_ne 1 σ_min, poincareSemicircleLoc_apply,
        semicircleProj_apply, sub_zero, zero_add, hang]
    have hsc_lim : Tendsto
        (fun σ_min ↦ poincareGeodesicScale d q 0 x₁ 1 σ_min (reparam σ_min t))
        (𝓝[>] 0) (𝓝 (sinusoidalScale t)) := by
      have htarget : (lam / lam) * Real.sin (Real.pi * (1 - t) / 2) = sinusoidalScale t := by
        rw [div_self hlam.ne', one_mul, show Real.pi * (1 - t) / 2 =
          Real.pi / 2 - Real.pi * t / 2 by ring, Real.sin_pi_div_two_sub, sinusoidalScale_apply]
      have hlim_aux : Tendsto (fun σ_min ↦
          (semicircleRadius d q ‖x₁‖ 1 σ_min / lam) * Real.sin (Real.pi * (1 - t) / 2))
          (𝓝[>] 0) (𝓝 (sinusoidalScale t)) := by
        rw [← htarget]
        exact (hR_lim.div_const lam).mul tendsto_const_nhds
      refine hlim_aux.congr' ?_
      filter_upwards [hev] with σ_min ⟨_, hang⟩
      rw [poincareGeodesicScale_of_ne d q hx₁_ne 1 σ_min, poincareSemicircleScale_apply,
        sub_zero, hang]
    exact ⟨hev, hloc_lim, hsc_lim, fun x ↦ by
      simp_rw [affineFlow_apply]
      exact hloc_lim.add (hsc_lim.smul_const x)⟩
  · have hloc1 := (poincareGeodesic_endpoints_and_pos 0 x₁ hμc hσc zero_lt_one hσm).2.1
    rw [hloc1, sinusoidalLoc_apply, mul_one, Real.sin_pi_div_two, one_smul]
  · have htarget : (0 : ℝ) = sinusoidalScale 1 := by
      rw [sinusoidalScale_apply, mul_one, Real.cos_pi_div_two]
    rw [← htarget]
    refine h0_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ_min hσm
    exact ((poincareGeodesic_endpoints_and_pos 0 x₁ hμc hσc zero_lt_one hσm).2.2.2.1).symm
  · have hsc1 : Tendsto (fun σ_min ↦ poincareGeodesicScale d q 0 x₁ 1 σ_min 1)
        (𝓝[>] 0) (𝓝 (sinusoidalScale 1)) := by
      rw [show sinusoidalScale 1 = (0 : ℝ) by
        rw [sinusoidalScale_apply, mul_one, Real.cos_pi_div_two]]
      refine h0_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ_min hσm
      exact ((poincareGeodesic_endpoints_and_pos 0 x₁ hμc hσc zero_lt_one hσm).2.2.2.1).symm
    have hloc1 : ∀ᶠ σ_min in 𝓝[>] 0,
        poincareGeodesicLoc d q 0 x₁ 1 σ_min 1 = sinusoidalLoc x₁ 1 := by
      filter_upwards [self_mem_nhdsWithin] with σ_min hσm
      rw [(poincareGeodesic_endpoints_and_pos 0 x₁ hμc hσc zero_lt_one hσm).2.1,
        sinusoidalLoc_apply, mul_one, Real.sin_pi_div_two, one_smul]
    simp_rw [affineFlow_apply]
    exact (tendsto_const_nhds.congr' (hloc1.mono fun _ h ↦ h.symm)).add (hsc1.smul_const x)

/-- Geodesic distance blowup: as `σ₁ → 0⁺`, `expPowerFisherRaoDist d q μ₀ σ₀ μ₁ σ₁ → +∞` whenever
`0 ≤ c_μ`, `0 < c_σ`, and `0 < σ₀`. -/
theorem tendsto_expPowerFisherRaoDist_nhdsWithin_zero {d : ℕ} {q : ℝ}
    (μ₀ μ₁ : EuclideanSpace ℝ ι) {σ₀ : ℝ}
    (hμc : 0 ≤ expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hσ₀ : 0 < σ₀) :
    Tendsto (fun σ₁ ↦ expPowerFisherRaoDist d q μ₀ σ₀ μ₁ σ₁) (𝓝[>] 0) atTop := by
  have harcosh_top : Tendsto Real.arcosh atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ Real.tendsto_log_atTop
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    rw [Real.arcosh]
    exact Real.log_le_log (by linarith) (by linarith [Real.sqrt_nonneg (u ^ 2 - 1)])
  have harg_top : Tendsto (fun σ₁ : ℝ ↦
      1 + (expPowerFisherLocConst d q * ‖μ₁ - μ₀‖ ^ 2 +
        expPowerFisherScaleConst d q * |σ₁ - σ₀| ^ 2) /
        (2 * expPowerFisherScaleConst d q * σ₀ * σ₁)) (𝓝[>] 0) atTop := by
    have hc_pos : 0 < σ₀ / 8 := by positivity
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_
      (tendsto_atTop_add_const_left _ 1 (tendsto_inv_nhdsGT_zero.const_mul_atTop hc_pos))
    filter_upwards [Ioo_mem_nhdsGT (half_pos hσ₀)] with σ₁ hσ₁
    have h1 : (σ₀ / 2) ^ 2 ≤ |σ₁ - σ₀| ^ 2 := by rw [sq_abs]; nlinarith [hσ₁.1, hσ₁.2]
    have h2 : expPowerFisherScaleConst d q * (σ₀ / 2) ^ 2 ≤
        expPowerFisherLocConst d q * ‖μ₁ - μ₀‖ ^ 2 +
          expPowerFisherScaleConst d q * |σ₁ - σ₀| ^ 2 := by
      nlinarith [mul_nonneg hμc (sq_nonneg ‖μ₁ - μ₀‖), h1, hσc]
    have hden : 0 < 2 * expPowerFisherScaleConst d q * σ₀ * σ₁ :=
      mul_pos (mul_pos (mul_pos two_pos hσc) hσ₀) hσ₁.1
    have hdiv : σ₀ / 8 * σ₁⁻¹ = (expPowerFisherScaleConst d q * (σ₀ / 2) ^ 2) /
        (2 * expPowerFisherScaleConst d q * σ₀ * σ₁) := by
      field_simp [hσc.ne', hσ₀.ne', hσ₁.1.ne']; ring
    linarith [hdiv, div_le_div_of_nonneg_right h2 hden.le]
  simp_rw [expPowerFisherRaoDist_def]
  exact (harcosh_top.comp harg_top).const_mul_atTop (Real.sqrt_pos.mpr hσc)

/-- Log-speed blowup: for `Δ ≠ 0`, `|semicircleLogSpeed d q Δ σ₀ σ₁| → +∞` as `σ₁ → 0⁺`. -/
theorem tendsto_abs_semicircleLogSpeed_nhdsWithin_zero {d : ℕ} {q Δ σ₀ : ℝ}
    (hμc : 0 < expPowerFisherLocConst d q) (hσc : 0 < expPowerFisherScaleConst d q)
    (hΔ : Δ ≠ 0) (hσ₀ : 0 < σ₀) :
    Tendsto (fun σ₁ ↦ |semicircleLogSpeed d q Δ σ₀ σ₁|) (𝓝[>] 0) atTop := by
  have h1 := tendsto_expPowerFisherRaoDist_nhdsWithin_zero
    (0 : EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.single 0 Δ) hμc.le hσc hσ₀
  have hnorm : ‖(EuclideanSpace.single 0 Δ : EuclideanSpace ℝ (Fin 1)) - 0‖ = |Δ| := by
    rw [sub_zero, PiLp.norm_single, Real.norm_eq_abs]
  have h2 := h1.const_mul_atTop (inv_pos.mpr (Real.sqrt_pos.mpr hσc))
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ₁ hσ₁
  rw [expPowerFisherRaoDist_def, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hσc).ne', hnorm, sq_abs,
    ← abs_semicircleLogSpeed_eq_arcosh hμc hσc hΔ hσ₀ hσ₁]

end HyperbolicAndFlow

end Papers.arxiv_2609_34613

end

end
