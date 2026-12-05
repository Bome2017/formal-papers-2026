module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natesh S. Pillai, "Microergodicity implies
   orthogonality of Matérn fields on bounded domains in $\mathbb{R}^4$", arXiv:2603.23959,
   https://arxiv.org/abs/2603.23959v1. Original paper copyright (c) 2026 Natesh S. Pillai,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23959.LocalizedFourier

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Diagonal Asymptotics and Logarithmic Information Scale

Formalization of Section 6 of Natesh S. Pillai, *"Microergodicity implies orthogonality of Matérn
fields on bounded domains in $\mathbb{R}^4$"* (`arXiv:2603.23959`).

## Main declarations

* `Papers.arxiv_2603_23959.hSpec`, `Papers.arxiv_2603_23959.hSpec_def`,
  `Papers.arxiv_2603_23959.deltaCoeff`, `Papers.arxiv_2603_23959.deltaCoeff_def`: spectral
  density difference `h(ξ) = f₂(ξ) - f₁(ξ)` and relative diagonal variance mismatch
  `δ_k = v₂(k) / v₁(k) - 1`.
* `Papers.arxiv_2603_23959.tendsto_maternDiagVar_div_spectralDensity`,
  `Papers.arxiv_2603_23959.isEquivalent_maternDiagVar_cutoffEnergy`,
  `Papers.arxiv_2603_23959.tendsto_maternDiagVar_sub_div_hSpec`,
  `Papers.arxiv_2603_23959.isEquivalent_maternDiagVar_sub_cutoffEnergy`: high-frequency
  asymptotics `v_j(k) ~ c_χ f_j(k)` and `v₂(k) - v₁(k) ~ c_χ h(k)`.
* `Papers.arxiv_2603_23959.deltaCoeff_asymptotic`,
  `Papers.arxiv_2603_23959.deltaCoeff_isLittleO`,
  `Papers.arxiv_2603_23959.isEquivalent_deltaCoeff`,
  `Papers.arxiv_2603_23959.exists_threshold_deltaCoeff_bounds`: asymptotic expansion
  `δ_k = (ν + 2)(α₁² - α₂²) ‖k‖⁻² + o(‖k‖⁻²)` and uniform shell bounds.
* `Papers.arxiv_2603_23959.shellIndexSet`, `Papers.arxiv_2603_23959.mem_shellIndexSet`,
  `Papers.arxiv_2603_23959.infoScale`, `Papers.arxiv_2603_23959.infoScale_def`,
  `Papers.arxiv_2603_23959.log_growth_infoScale`,
  `Papers.arxiv_2603_23959.exists_log_growth_infoScale`: frequency shells `Λ_N`, information
  scale `L_N = ∑_{k ∈ Λ_N} δ_k²`, logarithmic growth `L_N ≍ log N`, and `L_N → ∞`.

## Source correspondence

* `Maternd4.tex`: Section 6.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Real Topology

namespace Papers.arxiv_2603_23959

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ### Diagonal asymptotics and relative variance mismatch -/

section DiagonalAsymptotics

/-- Spectral density difference `h(ξ) = f₂(ξ) - f₁(ξ)` between two four-dimensional Matérn
models. -/
def hSpec (σ₁ α₁ σ₂ α₂ ν : ℝ) (ξ : E4) : ℝ :=
  maternSpectralDensity4 σ₂ α₂ ν ξ - maternSpectralDensity4 σ₁ α₁ ν ξ

/-- Definitional formula for `hSpec`. -/
theorem hSpec_def (σ₁ α₁ σ₂ α₂ ν : ℝ) (ξ : E4) :
    hSpec σ₁ α₁ σ₂ α₂ ν ξ =
      maternSpectralDensity4 σ₂ α₂ ν ξ - maternSpectralDensity4 σ₁ α₁ ν ξ := by rfl

/-- Relative diagonal variance mismatch `δ_k = v₂(k) / v₁(k) - 1`. -/
def deltaCoeff (χ : E4 → ℝ) (σ₁ α₁ σ₂ α₂ ν : ℝ) (k : Fin 4 → ℕ) : ℝ :=
  maternDiagVar χ σ₂ α₂ ν k / maternDiagVar χ σ₁ α₁ ν k - 1

/-- Definitional formula for `deltaCoeff`. -/
theorem deltaCoeff_def (χ : E4 → ℝ) (σ₁ α₁ σ₂ α₂ ν : ℝ) (k : Fin 4 → ℕ) :
    deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k =
      maternDiagVar χ σ₂ α₂ ν k / maternDiagVar χ σ₁ α₁ ν k - 1 := by rfl

private lemma tendsto_norm_kVec_inv :
    Tendsto (fun k : Fin 4 → ℕ ↦ ‖kVec k‖⁻¹)
      (Filter.comap (fun k : Fin 4 → ℕ ↦ ‖kVec k‖) atTop) (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_comap

private lemma tendsto_norm_sub_div_norm (η : E4) :
    Tendsto (fun k : Fin 4 → ℕ ↦ ‖kVec k - η‖ / ‖kVec k‖)
      (Filter.comap (fun k : Fin 4 → ℕ ↦ ‖kVec k‖) atTop) (𝓝 1) := by
  have hpos : ∀ᶠ k in Filter.comap (fun k : Fin 4 → ℕ ↦ ‖kVec k‖) atTop, 0 < ‖kVec k‖ :=
    tendsto_comap.eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub (tendsto_norm_kVec_inv.const_mul ‖η‖))
    (by simpa using tendsto_const_nhds.add (tendsto_norm_kVec_inv.const_mul ‖η‖))
    (hpos.mono fun k hk ↦ by
      have htri := norm_add_le (kVec k - η) η
      rw [sub_add_cancel] at htri
      rw [le_div_iff₀ hk, sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hk.ne', mul_one]
      linarith)
    (hpos.mono fun k hk ↦ by
      rw [div_le_iff₀ hk, add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hk.ne', mul_one]
      exact norm_sub_le (kVec k) η)

private lemma tendsto_aff_inv_sq_add_one {l : Filter (Fin 4 → ℕ)}
    (hl : l = Filter.comap (fun k : Fin 4 → ℕ ↦ ‖kVec k‖) atTop) (a : ℝ) :
    Tendsto (fun k : Fin 4 → ℕ ↦ a * (‖kVec k‖⁻¹) ^ 2 + 1) l (𝓝 1) :=
  hl ▸ by simpa using (tendsto_const_nhds.mul (tendsto_norm_kVec_inv.pow 2)).add tendsto_const_nhds

private lemma tendsto_aff_inv_sq_add_norm_sq {l : Filter (Fin 4 → ℕ)}
    (hl : l = Filter.comap (fun k : Fin 4 → ℕ ↦ ‖kVec k‖) atTop) (a : ℝ) (η : E4) :
    Tendsto (fun k : Fin 4 → ℕ ↦ a * (‖kVec k‖⁻¹) ^ 2 + (‖kVec k - η‖ / ‖kVec k‖) ^ 2)
      l (𝓝 1) :=
  hl ▸ by simpa using
    (tendsto_const_nhds.mul (tendsto_norm_kVec_inv.pow 2)).add ((tendsto_norm_sub_div_norm η).pow 2)

private lemma tendsto_rpow_ratio_one {l : Filter (Fin 4 → ℕ)} {f g : (Fin 4 → ℕ) → ℝ} (q : ℝ)
    (hf : Tendsto f l (𝓝 1)) (hg : Tendsto g l (𝓝 1)) :
    Tendsto (fun k : Fin 4 → ℕ ↦ (f k / g k) ^ q) l (𝓝 1) := by
  have hdiv : Tendsto (fun k : Fin 4 → ℕ ↦ f k / g k) l (𝓝 1) := by
    have h := hf.div hg (one_ne_zero : (1 : ℝ) ≠ 0)
    rw [div_one] at h
    exact h
  simpa [Real.one_rpow] using hdiv.rpow_const (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))

private lemma tendsto_maternRatio_integral {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    (R : (Fin 4 → ℕ) → E4 → ℝ) (hR_cont : ∀ k, Continuous (R k))
    (C₀ q : ℝ) (hR_bound : ∀ k η, ‖R k η‖ ≤ C₀ * (1 + ‖η‖) ^ q)
    (hR_lim : ∀ η,
      Tendsto (fun k ↦ R k η) (Filter.comap (fun k : Fin 4 → ℕ ↦ ‖kVec k‖) atTop) (𝓝 1)) :
    Tendsto (fun k : Fin 4 → ℕ ↦ ((2 * π) ^ 4)⁻¹ * ∫ η : E4, R k η * ‖chiHat χ η‖ ^ 2)
      (Filter.comap (fun k : Fin 4 → ℕ ↦ ‖kVec k‖) atTop) (𝓝 (cutoffEnergy χ)) := by
  rw [cutoffEnergy_def]
  refine Tendsto.const_mul (((2 * π) ^ 4)⁻¹) (tendsto_integral_filter_of_dominated_convergence
    (fun η ↦ C₀ * ((1 + ‖η‖) ^ q * ‖chiHat χ η‖ ^ 2))
    (Eventually.of_forall fun k ↦
      ((hR_cont k).mul ((continuous_chiHat hχ).norm.pow 2)).aestronglyMeasurable)
    (Eventually.of_forall fun k ↦ ae_of_all volume fun η ↦ by
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hR_bound k η) (sq_nonneg _))
    ((integrable_one_add_norm_rpow_mul_chiHat_sq hχ q).const_mul C₀)
    (ae_of_all volume fun η ↦ by simpa using (hR_lim η).mul tendsto_const_nhds))

/-- High-frequency asymptotics of the diagonal variance:
`maternDiagVar χ σ α ν k / maternSpectralDensity4 σ α ν (kVec k) → cutoffEnergy χ`
as `‖k‖ → ∞`. -/
theorem tendsto_maternDiagVar_div_spectralDensity
    {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ α ν : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν) :
    Tendsto (fun k : Fin 4 → ℕ ↦ maternDiagVar χ σ α ν k / maternSpectralDensity4 σ α ν (kVec k))
      (Filter.comap (fun k : Fin 4 → ℕ ↦ ‖kVec k‖) atTop) (𝓝 (cutoffEnergy χ)) := by
  rw [show (fun k : Fin 4 → ℕ ↦ maternDiagVar χ σ α ν k / maternSpectralDensity4 σ α ν (kVec k)) =
      fun k ↦ ((2 * π) ^ 4)⁻¹ * ∫ η : E4,
        (maternSpectralDensity4 σ α ν (kVec k - η) / maternSpectralDensity4 σ α ν (kVec k)) *
          ‖chiHat χ η‖ ^ 2 from funext fun k ↦ by
      rw [maternDiagVar_def, div_eq_mul_inv, mul_assoc,
        mul_comm _ (maternSpectralDensity4 σ α ν (kVec k))⁻¹, ← integral_const_mul]
      exact congrArg _ (integral_congr_ae (.of_forall fun η ↦ by ring))]
  refine tendsto_maternRatio_integral hχ _ (fun k ↦ ((continuous_maternSpectralDensity4 σ
      hα ν).comp (continuous_const.sub continuous_id)).div_const (maternSpectralDensity4 σ α ν
      (kVec k)))
    ((max (α ^ 2) 1 / (min (α ^ 2) 1 / 2)) ^ (ν + 2)) (2 * (ν + 2)) (fun k η ↦ by
      rw [Real.norm_of_nonneg (div_pos (maternSpectralDensity4_pos hσ hα hν _)
        (maternSpectralDensity4_pos hσ hα hν _)).le]
      simpa [sub_sub_cancel_left, norm_neg] using
        maternSpectralDensity4_ratio_bound hσ hα hν (kVec k - η) (kVec k))
    fun η ↦ ?_
  have hpos : ∀ᶠ k in Filter.comap (fun k : Fin 4 → ℕ ↦ ‖kVec k‖) atTop, 0 < ‖kVec k‖ :=
    tendsto_comap.eventually (eventually_gt_atTop 0)
  refine Tendsto.congr' (EventuallyEq.symm (hpos.mono fun k hk ↦ ?_))
    (tendsto_rpow_ratio_one (ν + 2)
      (tendsto_aff_inv_sq_add_one rfl (α ^ 2)) (tendsto_aff_inv_sq_add_norm_sq rfl (α ^ 2) η))
  dsimp only
  have hfc : ((2 * π) ^ 4 * Real.Gamma (ν + 2) / (π ^ 2 * Real.Gamma ν)) *
      σ ^ 2 * α ^ (2 * ν) ≠ 0 := by
    have := Real.Gamma_pos_of_pos hν; have := Real.Gamma_pos_of_pos (by positivity : 0 < ν + 2)
    positivity
  rw [maternSpectralDensity4_eq σ α ν (kVec k - η), maternSpectralDensity4_eq σ α ν (kVec k)]
  rw [show ((2 * π) ^ 4 * Real.Gamma (ν + 2) / (π ^ 2 * Real.Gamma ν) * σ ^ 2 * α ^ (2 * ν) *
        (α ^ 2 + ‖kVec k - η‖ ^ 2) ^ (-(ν + 2))) /
      ((2 * π) ^ 4 * Real.Gamma (ν + 2) / (π ^ 2 * Real.Gamma ν) * σ ^ 2 * α ^ (2 * ν) *
        (α ^ 2 + ‖kVec k‖ ^ 2) ^ (-(ν + 2))) =
      ((α ^ 2 + ‖kVec k‖ ^ 2) / (α ^ 2 + ‖kVec k - η‖ ^ 2)) ^ (ν + 2) by
      rw [mul_div_mul_left _ _ hfc, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
        inv_div_inv, ← Real.div_rpow (by positivity) (by positivity)]]
  congr 1; field_simp [hk.ne']

/-- Asymptotic equivalence `v_j(k) ~ c_χ f_j(k)` as `‖k‖ → ∞`. -/
theorem isEquivalent_maternDiagVar_cutoffEnergy
    {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ α ν : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν) :
    (fun k : Fin 4 → ℕ ↦ maternDiagVar χ σ α ν k)
      ~[Filter.comap (fun k : Fin 4 → ℕ ↦ ‖kVec k‖) atTop]
    (fun k : Fin 4 → ℕ ↦ cutoffEnergy χ * maternSpectralDensity4 σ α ν (kVec k)) := by
  have hcpos : 0 < cutoffEnergy χ := cutoffEnergy_pos hχ
  have ht := (tendsto_maternDiagVar_div_spectralDensity hχ hσ hα hν).div_const (cutoffEnergy χ)
  rw [div_self hcpos.ne'] at ht
  refine Asymptotics.isEquivalent_iff_tendsto_one (Eventually.of_forall fun k hzero ↦ ?_) |>.mpr ?_
  · exact absurd hzero (mul_pos hcpos (maternSpectralDensity4_pos hσ hα hν (kVec k))).ne'
  · have ht' : Tendsto (fun k ↦ maternDiagVar χ σ α ν k /
        (cutoffEnergy χ * maternSpectralDensity4 σ α ν (kVec k)))
        (Filter.comap (fun k : Fin 4 → ℕ ↦ ‖kVec k‖) atTop) (𝓝 1) := by
      simpa only [div_mul_eq_div_div, div_right_comm] using ht
    exact ht'

private lemma exists_hasDerivAt_eq_slope_symm {g g' : ℝ → ℝ} {u v : ℝ}
    (huv : u ≠ v) (hderiv : ∀ x, min u v ≤ x → x ≤ max u v → HasDerivAt g (g' x) x) :
    ∃ θ : ℝ, min u v < θ ∧ θ < max u v ∧ g v - g u = g' θ * (v - u) := by
  have haux : ∀ a b : ℝ, a < b → (∀ x, a ≤ x → x ≤ b → HasDerivAt g (g' x) x) →
      ∃ θ : ℝ, a < θ ∧ θ < b ∧ g b - g a = g' θ * (b - a) := fun a b hab hda ↦ by
    obtain ⟨θ, hθ, hs⟩ := exists_hasDerivAt_eq_slope g g' hab
      (fun x hx ↦ (hda x hx.1 hx.2).continuousAt.continuousWithinAt)
      (fun x hx ↦ hda x hx.1.le hx.2.le)
    exact ⟨θ, hθ.1, hθ.2, by rw [hs, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]⟩
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · obtain ⟨θ, h1, h2, hs⟩ := haux u v hlt fun x hx1 hx2 ↦
      hderiv x ((min_eq_left hlt.le).symm ▸ hx1) ((max_eq_right hlt.le).symm ▸ hx2)
    rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact ⟨θ, h1, h2, hs⟩
  · obtain ⟨θ, h1, h2, hs⟩ := haux v u hgt fun x hx1 hx2 ↦
      hderiv x ((min_eq_right hgt.le).symm ▸ hx1) ((max_eq_left hgt.le).symm ▸ hx2)
    rw [min_eq_right hgt.le, max_eq_left hgt.le]; exact ⟨θ, h1, h2, by linarith⟩

private lemma hSpec_mvt_factor {σ₁ α₁ σ₂ α₂ ν : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hm : σ₁ ^ 2 * α₁ ^ (2 * ν) = σ₂ ^ 2 * α₂ ^ (2 * ν)) (hα_ne : α₁ ≠ α₂) (ζ : E4) :
    ∃ θ : ℝ, min (α₁ ^ 2) (α₂ ^ 2) < θ ∧ θ < max (α₁ ^ 2) (α₂ ^ 2) ∧
      hSpec σ₁ α₁ σ₂ α₂ ν ζ = (2 * π) ^ 4 * (Real.Gamma (ν + 2) / (π ^ 2 * Real.Gamma ν)) *
        (σ₁ ^ 2 * α₁ ^ (2 * ν)) * (ν + 2) * (α₁ ^ 2 - α₂ ^ 2) *
        (θ + ‖ζ‖ ^ 2) ^ (-((ν + 2) + 1)) := by
  let p : ℝ := ν + 2; let g : ℝ → ℝ := fun u ↦ (u + ‖ζ‖ ^ 2) ^ (-p)
  let g' : ℝ → ℝ := fun u ↦ (-p) * (u + ‖ζ‖ ^ 2) ^ (-p - 1)
  have hmin : 0 < min (α₁ ^ 2) (α₂ ^ 2) := lt_min (sq_pos_of_pos hα₁) (sq_pos_of_pos hα₂)
  obtain ⟨θ, hθ1, hθ2, hdiff_g⟩ := exists_hasDerivAt_eq_slope_symm (g := g) (g' := g')
    (fun h ↦ hα_ne ((sq_eq_sq₀ hα₁.le hα₂.le).mp h)) (fun u hu _ ↦ by
      have hu_pos : 0 < u + ‖ζ‖ ^ 2 := by have := hmin.trans_le hu; positivity
      have hd := ((hasDerivAt_id u).add_const (‖ζ‖ ^ 2)).rpow_const (Or.inl hu_pos.ne') (p := -p)
      simpa [g', mul_one, mul_comm (-p)] using hd)
  refine ⟨θ, hθ1, hθ2, ?_⟩
  rw [hSpec_def, maternSpectralDensity4_eq σ₂ α₂ ν ζ, maternSpectralDensity4_eq σ₁ α₁ ν ζ,
    mul_assoc _ (σ₂ ^ 2) (α₂ ^ (2 * ν)), ← hm]
  have hdiff' : g (α₂ ^ 2) - g (α₁ ^ 2) = p * (α₁ ^ 2 - α₂ ^ 2) * (θ + ‖ζ‖ ^ 2) ^ (-(p + 1)) := by
    rw [hdiff_g]; dsimp [g']; rw [show -p - 1 = -(p + 1) by ring]; ring
  dsimp [g] at hdiff'
  linear_combination ((2 * π) ^ 4 * Real.Gamma (ν + 2) / (π ^ 2 * Real.Gamma ν) *
    σ₁ ^ 2 * α₁ ^ (2 * ν)) * hdiff'

private lemma hSpec_ne_zero {σ₁ α₁ σ₂ α₂ ν : ℝ} (hσ₁ : 0 < σ₁) (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hν : 0 < ν) (hm : σ₁ ^ 2 * α₁ ^ (2 * ν) = σ₂ ^ 2 * α₂ ^ (2 * ν))
    (hα_ne : α₁ ≠ α₂) (ζ : E4) : hSpec σ₁ α₁ σ₂ α₂ ν ζ ≠ 0 := by
  obtain ⟨θ, hθ1, _, hfac⟩ := hSpec_mvt_factor hα₁ hα₂ hm hα_ne ζ; rw [hfac]
  have hden : 0 < θ + ‖ζ‖ ^ 2 := by
    have := (lt_min (sq_pos_of_pos hα₁) (sq_pos_of_pos hα₂)).trans hθ1; positivity
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (maternFactorConst_pos hσ₁ hα₁ hν).ne'
    (by positivity)) (sub_ne_zero.mpr fun h ↦ hα_ne ((sq_eq_sq₀ hα₁.le hα₂.le).mp h)))
    (Real.rpow_pos_of_pos hden _).ne'

private lemma hSpec_div_eq_of_mvt {σ₁ α₁ σ₂ α₂ ν : ℝ} (hσ₁ : 0 < σ₁) (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hν : 0 < ν) (hm : σ₁ ^ 2 * α₁ ^ (2 * ν) = σ₂ ^ 2 * α₂ ^ (2 * ν))
    (hα_ne : α₁ ≠ α₂) (ζ₁ ζ₂ : E4) :
    ∃ θ₁ θ₂ : ℝ, min (α₁ ^ 2) (α₂ ^ 2) < θ₁ ∧ θ₁ < max (α₁ ^ 2) (α₂ ^ 2) ∧
      min (α₁ ^ 2) (α₂ ^ 2) < θ₂ ∧ θ₂ < max (α₁ ^ 2) (α₂ ^ 2) ∧
      hSpec σ₁ α₁ σ₂ α₂ ν ζ₁ / hSpec σ₁ α₁ σ₂ α₂ ν ζ₂ =
        ((θ₂ + ‖ζ₂‖ ^ 2) / (θ₁ + ‖ζ₁‖ ^ 2)) ^ (ν + 3) := by
  obtain ⟨θ₁, hθ₁_lo, hθ₁_hi, hfac₁⟩ := hSpec_mvt_factor hα₁ hα₂ hm hα_ne ζ₁
  obtain ⟨θ₂, hθ₂_lo, hθ₂_hi, hfac₂⟩ := hSpec_mvt_factor hα₁ hα₂ hm hα_ne ζ₂
  have haMin : 0 < min (α₁ ^ 2) (α₂ ^ 2) := lt_min (sq_pos_of_pos hα₁) (sq_pos_of_pos hα₂)
  have hθ₁ : 0 < θ₁ := haMin.trans hθ₁_lo; have hθ₂ : 0 < θ₂ := haMin.trans hθ₂_lo
  have hA : (2 * π) ^ 4 * (Real.Gamma (ν + 2) / (π ^ 2 * Real.Gamma ν)) *
      (σ₁ ^ 2 * α₁ ^ (2 * ν)) * (ν + 2) * (α₁ ^ 2 - α₂ ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (maternFactorConst_pos hσ₁ hα₁ hν).ne' (by positivity))
      (sub_ne_zero.mpr fun h ↦ hα_ne ((sq_eq_sq₀ hα₁.le hα₂.le).mp h))
  refine ⟨θ₁, θ₂, hθ₁_lo, hθ₁_hi, hθ₂_lo, hθ₂_hi, ?_⟩
  rw [hfac₁, hfac₂, mul_div_mul_left _ _ hA, show (ν + 2) + 1 = ν + 3 by ring,
    Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), inv_div_inv,
    ← Real.div_rpow (by positivity) (by positivity)]

private lemma abs_hSpec_ratio_bound {σ₁ α₁ σ₂ α₂ ν : ℝ} (hσ₁ : 0 < σ₁) (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hν : 0 < ν) (hm : σ₁ ^ 2 * α₁ ^ (2 * ν) = σ₂ ^ 2 * α₂ ^ (2 * ν))
    (hα_ne : α₁ ≠ α₂) (k : Fin 4 → ℕ) (η : E4) :
    |hSpec σ₁ α₁ σ₂ α₂ ν (kVec k - η) / hSpec σ₁ α₁ σ₂ α₂ ν (kVec k)| ≤
      ((max (max (α₁ ^ 2) (α₂ ^ 2)) 1) / (min (min (α₁ ^ 2) (α₂ ^ 2)) 1 / 2)) ^ (ν + 3) *
        (1 + ‖η‖) ^ (2 * (ν + 3)) := by
  obtain ⟨θ₁, θ₂, hθ₁_lo, _, hθ₂_lo, hθ₂_hi, hdiv⟩ :=
    hSpec_div_eq_of_mvt hσ₁ hα₁ hα₂ hν hm hα_ne (kVec k - η) (kVec k)
  have haMin : 0 < min (α₁ ^ 2) (α₂ ^ 2) := lt_min (sq_pos_of_pos hα₁) (sq_pos_of_pos hα₂)
  rw [hdiv, abs_of_pos (Real.rpow_pos_of_pos (div_pos (add_pos_of_pos_of_nonneg
    (haMin.trans hθ₂_lo) (sq_nonneg _)) (add_pos_of_pos_of_nonneg (haMin.trans hθ₁_lo)
    (sq_nonneg _))) _)]
  simpa [sub_sub_cancel_left, norm_neg] using rpow_add_norm_sq_div_le haMin
    (lt_of_lt_of_le haMin min_le_max) hθ₁_lo.le (haMin.trans hθ₂_lo).le hθ₂_hi.le
    (by positivity : 0 ≤ ν + 3) (kVec k - η) (kVec k)

private lemma hSpec_div_ratio_bounds {σ₁ α₁ σ₂ α₂ ν : ℝ} (hσ₁ : 0 < σ₁) (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hν : 0 < ν) (hm : σ₁ ^ 2 * α₁ ^ (2 * ν) = σ₂ ^ 2 * α₂ ^ (2 * ν))
    (hα_ne : α₁ ≠ α₂) {k : Fin 4 → ℕ} (hk : 0 < ‖kVec k‖) (η : E4) :
    ((min (α₁ ^ 2) (α₂ ^ 2) * (‖kVec k‖⁻¹) ^ 2 + 1) /
      (max (α₁ ^ 2) (α₂ ^ 2) * (‖kVec k‖⁻¹) ^ 2 + (‖kVec k - η‖ / ‖kVec k‖) ^ 2)) ^ (ν + 3) ≤
    hSpec σ₁ α₁ σ₂ α₂ ν (kVec k - η) / hSpec σ₁ α₁ σ₂ α₂ ν (kVec k) ∧
    hSpec σ₁ α₁ σ₂ α₂ ν (kVec k - η) / hSpec σ₁ α₁ σ₂ α₂ ν (kVec k) ≤
    ((max (α₁ ^ 2) (α₂ ^ 2) * (‖kVec k‖⁻¹) ^ 2 + 1) /
      (min (α₁ ^ 2) (α₂ ^ 2) * (‖kVec k‖⁻¹) ^ 2 + (‖kVec k - η‖ / ‖kVec k‖) ^ 2)) ^ (ν + 3) := by
  obtain ⟨θ₁, θ₂, hθ₁_lo, hθ₁_hi, hθ₂_lo, hθ₂_hi, hdiv⟩ :=
    hSpec_div_eq_of_mvt hσ₁ hα₁ hα₂ hν hm hα_ne (kVec k - η) (kVec k)
  have haMin : 0 < min (α₁ ^ 2) (α₂ ^ 2) := lt_min (sq_pos_of_pos hα₁) (sq_pos_of_pos hα₂)
  have hθ₁ : 0 < θ₁ := haMin.trans hθ₁_lo; have hθ₂ : 0 < θ₂ := haMin.trans hθ₂_lo
  have hrew : ∀ a b : ℝ,
      (a * (‖kVec k‖⁻¹) ^ 2 + 1) / (b * (‖kVec k‖⁻¹) ^ 2 + (‖kVec k - η‖ / ‖kVec k‖) ^ 2) =
      (a + ‖kVec k‖ ^ 2) / (b + ‖kVec k - η‖ ^ 2) := fun a b ↦ by field_simp [hk.ne']
  rw [hdiv, hrew (min (α₁ ^ 2) (α₂ ^ 2)) (max (α₁ ^ 2) (α₂ ^ 2)),
    hrew (max (α₁ ^ 2) (α₂ ^ 2)) (min (α₁ ^ 2) (α₂ ^ 2))]
  exact ⟨Real.rpow_le_rpow (by positivity) (div_le_div₀ (by positivity)
      (add_le_add hθ₂_lo.le le_rfl) (by positivity) (add_le_add hθ₁_hi.le le_rfl)) (by positivity),
    Real.rpow_le_rpow (by positivity) (div_le_div₀ (by positivity)
      (add_le_add hθ₂_hi.le le_rfl) (by positivity) (add_le_add hθ₁_lo.le le_rfl)) (by positivity)⟩

/-- High-frequency asymptotics of the diagonal variance difference under microergodic matching:
`(v₂(k) - v₁(k)) / h(k) → c_χ` as `‖k‖ → ∞`. -/
theorem tendsto_maternDiagVar_sub_div_hSpec
    {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ₁ α₁ σ₂ α₂ ν : ℝ} (hσ₁ : 0 < σ₁) (hα₁ : 0 < α₁)
    (hσ₂ : 0 < σ₂) (hα₂ : 0 < α₂) (hν : 0 < ν)
    (hm : σ₁ ^ 2 * α₁ ^ (2 * ν) = σ₂ ^ 2 * α₂ ^ (2 * ν)) (hα_ne : α₁ ≠ α₂) :
    Tendsto (fun k : Fin 4 → ℕ ↦
        (maternDiagVar χ σ₂ α₂ ν k - maternDiagVar χ σ₁ α₁ ν k) /
          hSpec σ₁ α₁ σ₂ α₂ ν (kVec k))
      (Filter.comap (fun k : Fin 4 → ℕ ↦ ‖kVec k‖) atTop) (𝓝 (cutoffEnergy χ)) := by
  rw [show (fun k : Fin 4 → ℕ ↦ (maternDiagVar χ σ₂ α₂ ν k - maternDiagVar χ σ₁ α₁ ν k) /
        hSpec σ₁ α₁ σ₂ α₂ ν (kVec k)) = fun k : Fin 4 → ℕ ↦ ((2 * π) ^ 4)⁻¹ * ∫ η : E4,
        (hSpec σ₁ α₁ σ₂ α₂ ν (kVec k - η) / hSpec σ₁ α₁ σ₂ α₂ ν (kVec k)) *
          ‖chiHat χ η‖ ^ 2 from funext fun k ↦ by
      rw [maternDiagVar_def, maternDiagVar_def, ← mul_sub,
        ← integral_sub (integrable_maternSpectralDensity4_mul_chiHat_sq hχ hσ₂ hα₂ hν k)
          (integrable_maternSpectralDensity4_mul_chiHat_sq hχ hσ₁ hα₁ hν k),
        div_eq_mul_inv, mul_assoc, mul_comm _ (hSpec σ₁ α₁ σ₂ α₂ ν (kVec k))⁻¹,
        ← integral_const_mul]
      exact congrArg _ (integral_congr_ae (.of_forall fun η ↦ by simp only [hSpec_def]; ring))]
  refine tendsto_maternRatio_integral hχ _ (fun k ↦ (((continuous_maternSpectralDensity4 σ₂
      hα₂ ν).sub (continuous_maternSpectralDensity4 σ₁ hα₁ ν)).comp
      (continuous_const.sub continuous_id)).div_const (hSpec σ₁ α₁ σ₂ α₂ ν (kVec k)))
    (((max (max (α₁ ^ 2) (α₂ ^ 2)) 1) / (min (min (α₁ ^ 2) (α₂ ^ 2)) 1 / 2)) ^ (ν + 3))
    (2 * (ν + 3)) (fun k η ↦ by
      rw [Real.norm_eq_abs]; exact abs_hSpec_ratio_bound hσ₁ hα₁ hα₂ hν hm hα_ne k η)
    fun η ↦ ?_
  have hpos : ∀ᶠ k in Filter.comap (fun k : Fin 4 → ℕ ↦ ‖kVec k‖) atTop, 0 < ‖kVec k‖ :=
    tendsto_comap.eventually (eventually_gt_atTop 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_rpow_ratio_one (ν + 3) (tendsto_aff_inv_sq_add_one rfl (min (α₁ ^ 2) (α₂ ^ 2)))
      (tendsto_aff_inv_sq_add_norm_sq rfl (max (α₁ ^ 2) (α₂ ^ 2)) η))
    (tendsto_rpow_ratio_one (ν + 3) (tendsto_aff_inv_sq_add_one rfl (max (α₁ ^ 2) (α₂ ^ 2)))
      (tendsto_aff_inv_sq_add_norm_sq rfl (min (α₁ ^ 2) (α₂ ^ 2)) η))
    (hpos.mono fun k hk ↦ (hSpec_div_ratio_bounds hσ₁ hα₁ hα₂ hν hm hα_ne hk η).1)
    (hpos.mono fun k hk ↦ (hSpec_div_ratio_bounds hσ₁ hα₁ hα₂ hν hm hα_ne hk η).2)

/-- Asymptotic equivalence `v₂(k) - v₁(k) ~ c_χ h(k)` as `‖k‖ → ∞`. -/
theorem isEquivalent_maternDiagVar_sub_cutoffEnergy
    {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ₁ α₁ σ₂ α₂ ν : ℝ} (hσ₁ : 0 < σ₁) (hα₁ : 0 < α₁)
    (hσ₂ : 0 < σ₂) (hα₂ : 0 < α₂) (hν : 0 < ν)
    (hm : σ₁ ^ 2 * α₁ ^ (2 * ν) = σ₂ ^ 2 * α₂ ^ (2 * ν)) (hα_ne : α₁ ≠ α₂) :
    (fun k : Fin 4 → ℕ ↦ maternDiagVar χ σ₂ α₂ ν k - maternDiagVar χ σ₁ α₁ ν k)
      ~[Filter.comap (fun k : Fin 4 → ℕ ↦ ‖kVec k‖) atTop]
    (fun k : Fin 4 → ℕ ↦ cutoffEnergy χ * hSpec σ₁ α₁ σ₂ α₂ ν (kVec k)) := by
  have hcpos : 0 < cutoffEnergy χ := cutoffEnergy_pos hχ
  have ht := (tendsto_maternDiagVar_sub_div_hSpec hχ hσ₁ hα₁ hσ₂ hα₂ hν hm hα_ne).div_const
    (cutoffEnergy χ)
  rw [div_self hcpos.ne'] at ht
  refine Asymptotics.isEquivalent_iff_tendsto_one (Eventually.of_forall fun k hzero ↦ ?_) |>.mpr ?_
  · exact absurd hzero (mul_ne_zero hcpos.ne' (hSpec_ne_zero hσ₁ hα₁ hα₂ hν hm hα_ne (kVec k)))
  · have ht' : Tendsto (fun k ↦ (maternDiagVar χ σ₂ α₂ ν k - maternDiagVar χ σ₁ α₁ ν k) /
        (cutoffEnergy χ * hSpec σ₁ α₁ σ₂ α₂ ν (kVec k)))
        (Filter.comap (fun k : Fin 4 → ℕ ↦ ‖kVec k‖) atTop) (𝓝 1) := by
      simpa only [div_mul_eq_div_div, div_right_comm] using ht
    exact ht'

private lemma hSpec_div_spectralDensity_bounds {σ₁ α₁ σ₂ α₂ ν : ℝ} (hσ₁ : 0 < σ₁) (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hν : 0 < ν) (hm : σ₁ ^ 2 * α₁ ^ (2 * ν) = σ₂ ^ 2 * α₂ ^ (2 * ν))
    (hα_ne : α₁ ≠ α₂) {ζ : E4} (hζ : 0 < ‖ζ‖) :
    (α₁ ^ 2 * (‖ζ‖⁻¹) ^ 2 + 1) ^ (ν + 2) /
      (max (α₁ ^ 2) (α₂ ^ 2) * (‖ζ‖⁻¹) ^ 2 + 1) ^ (ν + 3) ≤
    (hSpec σ₁ α₁ σ₂ α₂ ν ζ / maternSpectralDensity4 σ₁ α₁ ν ζ) /
      ((ν + 2) * (α₁ ^ 2 - α₂ ^ 2) * ‖ζ‖ ^ (-2 : ℝ)) ∧
    (hSpec σ₁ α₁ σ₂ α₂ ν ζ / maternSpectralDensity4 σ₁ α₁ ν ζ) /
      ((ν + 2) * (α₁ ^ 2 - α₂ ^ 2) * ‖ζ‖ ^ (-2 : ℝ)) ≤
    (α₁ ^ 2 * (‖ζ‖⁻¹) ^ 2 + 1) ^ (ν + 2) /
      (min (α₁ ^ 2) (α₂ ^ 2) * (‖ζ‖⁻¹) ^ 2 + 1) ^ (ν + 3) := by
  obtain ⟨θ, hθ_lo, hθ_hi, hfac⟩ := hSpec_mvt_factor hα₁ hα₂ hm hα_ne ζ
  have hθ_pos : 0 < θ := (lt_min (sq_pos_of_pos hα₁) (sq_pos_of_pos hα₂)).trans hθ_lo
  have hsub : α₁ ^ 2 - α₂ ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ hα_ne ((sq_eq_sq₀ hα₁.le hα₂.le).mp h)
  have hrew : ∀ a : ℝ, a * (‖ζ‖⁻¹) ^ 2 + 1 = (a + ‖ζ‖ ^ 2) / ‖ζ‖ ^ 2 := fun a ↦ by
    field_simp [hζ.ne']
  have hp : ∀ q : ℝ, (‖ζ‖ ^ 2) ^ q = ‖ζ‖ ^ (2 * q) := fun q ↦ by
    rw [← Real.rpow_natCast ‖ζ‖ 2, ← Real.rpow_mul hζ.le, Nat.cast_ofNat]
  have ha1_sq : 0 < α₁ ^ 2 + ‖ζ‖ ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hα₁) (sq_nonneg _)
  have hθ_sq : 0 < θ + ‖ζ‖ ^ 2 := add_pos_of_pos_of_nonneg hθ_pos (sq_nonneg _)
  have hconst : (2 * π) ^ 4 * Real.Gamma (ν + 2) / (π ^ 2 * Real.Gamma ν) *
      σ₁ ^ 2 * α₁ ^ (2 * ν) ≠ 0 := by
    have := Real.Gamma_pos_of_pos hν; have := Real.Gamma_pos_of_pos (by positivity : 0 < ν + 2)
    positivity
  have hz_id : (‖ζ‖ ^ (-2 : ℝ))⁻¹ = ‖ζ‖ ^ (2 * (ν + 3)) / ‖ζ‖ ^ (2 * (ν + 2)) := by
    rw [← Real.rpow_neg hζ.le, neg_neg, ← Real.rpow_sub hζ]; congr 1; ring
  rw [show (hSpec σ₁ α₁ σ₂ α₂ ν ζ / maternSpectralDensity4 σ₁ α₁ ν ζ) /
        ((ν + 2) * (α₁ ^ 2 - α₂ ^ 2) * ‖ζ‖ ^ (-2 : ℝ)) =
      (α₁ ^ 2 * (‖ζ‖⁻¹) ^ 2 + 1) ^ (ν + 2) / (θ * (‖ζ‖⁻¹) ^ 2 + 1) ^ (ν + 3) by
      rw [hfac, maternSpectralDensity4_eq σ₁ α₁ ν ζ, show (ν + 2) + 1 = ν + 3 by ring,
        hrew (α₁ ^ 2), hrew θ, Real.div_rpow ha1_sq.le (sq_nonneg _),
        Real.div_rpow hθ_sq.le (sq_nonneg _), hp (ν + 2), hp (ν + 3),
        Real.rpow_neg ha1_sq.le, Real.rpow_neg hθ_sq.le, inv_eq_one_div, inv_eq_one_div]
      calc (((2 * π) ^ 4 * (Real.Gamma (ν + 2) / (π ^ 2 * Real.Gamma ν)) *
              (σ₁ ^ 2 * α₁ ^ (2 * ν)) * (ν + 2) * (α₁ ^ 2 - α₂ ^ 2) *
              (1 / (θ + ‖ζ‖ ^ 2) ^ (ν + 3))) /
            ((2 * π) ^ 4 * Real.Gamma (ν + 2) / (π ^ 2 * Real.Gamma ν) * σ₁ ^ 2 * α₁ ^ (2 * ν) *
              (1 / (α₁ ^ 2 + ‖ζ‖ ^ 2) ^ (ν + 2)))) /
          ((ν + 2) * (α₁ ^ 2 - α₂ ^ 2) * ‖ζ‖ ^ (-2 : ℝ))
          = ((α₁ ^ 2 + ‖ζ‖ ^ 2) ^ (ν + 2) / (θ + ‖ζ‖ ^ 2) ^ (ν + 3)) *
              (‖ζ‖ ^ (-2 : ℝ))⁻¹ := by
            field_simp [hconst, hsub, (Real.rpow_pos_of_pos hζ (-2 : ℝ)).ne',
              (Real.rpow_pos_of_pos ha1_sq (ν + 2)).ne',
              (Real.rpow_pos_of_pos hθ_sq (ν + 3)).ne']
        _ = ((α₁ ^ 2 + ‖ζ‖ ^ 2) ^ (ν + 2) / (θ + ‖ζ‖ ^ 2) ^ (ν + 3)) *
              (‖ζ‖ ^ (2 * (ν + 3)) / ‖ζ‖ ^ (2 * (ν + 2))) := by rw [hz_id]
        _ = ((α₁ ^ 2 + ‖ζ‖ ^ 2) ^ (ν + 2) / ‖ζ‖ ^ (2 * (ν + 2))) /
            ((θ + ‖ζ‖ ^ 2) ^ (ν + 3) / ‖ζ‖ ^ (2 * (ν + 3))) := by
              field_simp [(Real.rpow_pos_of_pos hζ (2 * (ν + 2))).ne',
                (Real.rpow_pos_of_pos hζ (2 * (ν + 3))).ne']]
  have hmono : ∀ u v : ℝ, 0 < u → u ≤ v →
      (α₁ ^ 2 * (‖ζ‖⁻¹) ^ 2 + 1) ^ (ν + 2) / (v * (‖ζ‖⁻¹) ^ 2 + 1) ^ (ν + 3) ≤
      (α₁ ^ 2 * (‖ζ‖⁻¹) ^ 2 + 1) ^ (ν + 2) / (u * (‖ζ‖⁻¹) ^ 2 + 1) ^ (ν + 3) :=
    fun u v hu huv ↦ div_le_div_of_nonneg_left (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_le_rpow (by positivity)
        (add_le_add (mul_le_mul_of_nonneg_right huv (by positivity)) le_rfl) (by positivity))
  exact ⟨hmono θ _ hθ_pos hθ_hi.le, hmono _ θ (by positivity) hθ_lo.le⟩

/-- Explicit asymptotic expansion of the relative diagonal variance mismatch:
`δ_k = (ν + 2) (α₁² - α₂²) ‖k‖⁻² + o(‖k‖⁻²)` as `‖k‖ → ∞`. -/
theorem deltaCoeff_asymptotic
    {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ₁ α₁ σ₂ α₂ ν : ℝ} (hσ₁ : 0 < σ₁) (hα₁ : 0 < α₁)
    (hσ₂ : 0 < σ₂) (hα₂ : 0 < α₂) (hν : 0 < ν)
    (hm : σ₁ ^ 2 * α₁ ^ (2 * ν) = σ₂ ^ 2 * α₂ ^ (2 * ν)) (hα_ne : α₁ ≠ α₂) :
    ∀ ε > 0, ∃ R : ℝ, ∀ k : Fin 4 → ℕ, R ≤ ‖kVec k‖ →
      |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k - (ν + 2) * (α₁ ^ 2 - α₂ ^ 2) * ‖kVec k‖ ^ (-2 : ℝ)| ≤
        ε * ‖kVec k‖ ^ (-2 : ℝ) := by
  let l := Filter.comap (fun k : Fin 4 → ℕ ↦ ‖kVec k‖) atTop
  let Q : (Fin 4 → ℕ) → ℝ := fun k ↦
    (hSpec σ₁ α₁ σ₂ α₂ ν (kVec k) / maternSpectralDensity4 σ₁ α₁ ν (kVec k)) /
      ((ν + 2) * (α₁ ^ 2 - α₂ ^ 2) * ‖kVec k‖ ^ (-2 : ℝ))
  have hpos : ∀ᶠ k in l, 0 < ‖kVec k‖ := tendsto_comap.eventually (eventually_gt_atTop 0)
  have ht : ∀ b q : ℝ, Tendsto (fun k : Fin 4 → ℕ ↦ (b * (‖kVec k‖⁻¹) ^ 2 + 1) ^ q) l (𝓝 1) :=
    fun b q ↦ by simpa [Real.one_rpow] using
      (tendsto_aff_inv_sq_add_one rfl b).rpow_const (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))
  have hdiv : ∀ a : ℝ, Tendsto (fun k : Fin 4 → ℕ ↦ (α₁ ^ 2 * (‖kVec k‖⁻¹) ^ 2 + 1) ^ (ν + 2) /
      (a * (‖kVec k‖⁻¹) ^ 2 + 1) ^ (ν + 3)) l (𝓝 1) := fun a ↦ by
    have h := (ht (α₁ ^ 2) (ν + 2)).div (ht a (ν + 3)) (one_ne_zero : (1 : ℝ) ≠ 0)
    rw [div_one] at h
    exact h
  have hQ_lim : Tendsto Q l (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hdiv (max (α₁ ^ 2) (α₂ ^ 2))) (hdiv (min (α₁ ^ 2) (α₂ ^ 2)))
    (hpos.mono fun k hk ↦ (hSpec_div_spectralDensity_bounds hσ₁ hα₁ hα₂ hν hm hα_ne hk).1)
    (hpos.mono fun k hk ↦ (hSpec_div_spectralDensity_bounds hσ₁ hα₁ hα₂ hν hm hα_ne hk).2)
  let r₁ : (Fin 4 → ℕ) → ℝ := fun k ↦
    maternDiagVar χ σ₁ α₁ ν k / maternSpectralDensity4 σ₁ α₁ ν (kVec k)
  let r₂ : (Fin 4 → ℕ) → ℝ := fun k ↦
    (maternDiagVar χ σ₂ α₂ ν k - maternDiagVar χ σ₁ α₁ ν k) / hSpec σ₁ α₁ σ₂ α₂ ν (kVec k)
  have hW_lim : Tendsto (fun k : Fin 4 → ℕ ↦ Q k * (r₂ k / r₁ k)) l (𝓝 1) := by
    simpa [div_self (cutoffEnergy_pos hχ).ne'] using hQ_lim.mul
      ((tendsto_maternDiagVar_sub_div_hSpec hχ hσ₁ hα₁ hσ₂ hα₂ hν hm hα_ne).div
        (tendsto_maternDiagVar_div_spectralDensity hχ hσ₁ hα₁ hν) (cutoffEnergy_pos hχ).ne')
  intro ε hε; set A : ℝ := |(ν + 2) * (α₁ ^ 2 - α₂ ^ 2)|
  have hsub : α₁ ^ 2 - α₂ ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ hα_ne ((sq_eq_sq₀ hα₁.le hα₂.le).mp h)
  have hA : 0 < A := by positivity
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (Filter.eventually_comap.mp
    (hW_lim.eventually (Metric.ball_mem_nhds 1 (div_pos hε hA))))
  refine ⟨max R 1, fun k hk ↦ ?_⟩
  have hk_pos : 0 < ‖kVec k‖ := lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans hk)
  rw [show deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k = (Q k * (r₂ k / r₁ k)) *
      ((ν + 2) * (α₁ ^ 2 - α₂ ^ 2) * ‖kVec k‖ ^ (-2 : ℝ)) by
      dsimp [deltaCoeff, Q, r₁, r₂]
      field_simp [(maternDiagVar_pos hχ hσ₁ hα₁ hν k).ne',
        (maternSpectralDensity4_pos hσ₁ hα₁ hν (kVec k)).ne',
        hSpec_ne_zero hσ₁ hα₁ hα₂ hν hm hα_ne (kVec k), hsub,
        (Real.rpow_pos_of_pos hk_pos (-2 : ℝ)).ne'],
    ← sub_one_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hk_pos (-2 : ℝ))]
  exact (mul_le_mul_of_nonneg_right
    (by simpa [Real.dist_eq] using (hR ‖kVec k‖ ((le_max_left R 1).trans hk) k rfl).le)
    (by positivity)).trans_eq (by dsimp [A]; field_simp [hA.ne'])

/-- Little-o formulation of the relative diagonal variance mismatch asymptotics. -/
theorem deltaCoeff_isLittleO
    {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ₁ α₁ σ₂ α₂ ν : ℝ} (hσ₁ : 0 < σ₁) (hα₁ : 0 < α₁)
    (hσ₂ : 0 < σ₂) (hα₂ : 0 < α₂) (hν : 0 < ν)
    (hm : σ₁ ^ 2 * α₁ ^ (2 * ν) = σ₂ ^ 2 * α₂ ^ (2 * ν)) (hα_ne : α₁ ≠ α₂) :
    (fun k : Fin 4 → ℕ ↦
      deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k - (ν + 2) * (α₁ ^ 2 - α₂ ^ 2) * ‖kVec k‖ ^ (-2 : ℝ))
      =o[Filter.comap (fun k : Fin 4 → ℕ ↦ ‖kVec k‖) atTop]
    (fun k : Fin 4 → ℕ ↦ ‖kVec k‖ ^ (-2 : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  obtain ⟨R, hR⟩ := deltaCoeff_asymptotic hχ hσ₁ hα₁ hσ₂ hα₂ hν hm hα_ne ε hε
  exact Filter.eventually_comap.mpr (Filter.eventually_atTop.mpr ⟨R, fun b hb k hkb ↦ by
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hR k (hkb ▸ hb)⟩)

/-- Asymptotic equivalence `δ_k ~ (ν + 2)(α₁² - α₂²) ‖k‖⁻²` as `‖k‖ → ∞`. -/
theorem isEquivalent_deltaCoeff
    {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ₁ α₁ σ₂ α₂ ν : ℝ} (hσ₁ : 0 < σ₁) (hα₁ : 0 < α₁)
    (hσ₂ : 0 < σ₂) (hα₂ : 0 < α₂) (hν : 0 < ν)
    (hm : σ₁ ^ 2 * α₁ ^ (2 * ν) = σ₂ ^ 2 * α₂ ^ (2 * ν)) (hα_ne : α₁ ≠ α₂) :
    (fun k : Fin 4 → ℕ ↦ deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k)
      ~[Filter.comap (fun k : Fin 4 → ℕ ↦ ‖kVec k‖) atTop]
    (fun k : Fin 4 → ℕ ↦ (ν + 2) * (α₁ ^ 2 - α₂ ^ 2) * ‖kVec k‖ ^ (-2 : ℝ)) := by
  have hsub : (ν + 2) * (α₁ ^ 2 - α₂ ^ 2) ≠ 0 :=
    mul_ne_zero (by positivity) (sub_ne_zero.mpr fun h ↦ hα_ne ((sq_eq_sq₀ hα₁.le hα₂.le).mp h))
  exact (deltaCoeff_isLittleO hχ hσ₁ hα₁ hσ₂ hα₂ hν hm hα_ne).trans_isBigO
    (by
      refine Asymptotics.IsBigO.of_bound |(ν + 2) * (α₁ ^ 2 - α₂ ^ 2)|⁻¹
        (Eventually.of_forall fun k ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul ((ν + 2) * (α₁ ^ 2 - α₂ ^ 2)), ← mul_assoc,
        inv_mul_cancel₀ (abs_pos.mpr hsub).ne', one_mul])

/-- Existence of a frequency threshold `K₀ ≥ 2` and positive constants `0 < c₁ ≤ c₂` such that for
all `k` with `‖k‖_∞ ≥ K₀`, `c₁ ‖k‖⁻² ≤ |δ_k| ≤ c₂ ‖k‖⁻²` and `1/2 ≤ v₂(k) / v₁(k) ≤ 2`. -/
theorem exists_threshold_deltaCoeff_bounds
    {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ₁ α₁ σ₂ α₂ ν : ℝ} (hσ₁ : 0 < σ₁) (hα₁ : 0 < α₁)
    (hσ₂ : 0 < σ₂) (hα₂ : 0 < α₂) (hν : 0 < ν)
    (hm : σ₁ ^ 2 * α₁ ^ (2 * ν) = σ₂ ^ 2 * α₂ ^ (2 * ν)) (hα_ne : α₁ ≠ α₂) :
    ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ k : Fin 4 → ℕ, K₀ ≤ Finset.univ.sup k →
        c₁ * ‖kVec k‖ ^ (-2 : ℝ) ≤ |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| ∧
        |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| ≤ c₂ * ‖kVec k‖ ^ (-2 : ℝ) ∧
        (1 / 2 : ℝ) ≤ maternDiagVar χ σ₂ α₂ ν k / maternDiagVar χ σ₁ α₁ ν k ∧
        maternDiagVar χ σ₂ α₂ ν k / maternDiagVar χ σ₁ α₁ ν k ≤ 2 := by
  have hsub : α₁ ^ 2 - α₂ ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ hα_ne ((sq_eq_sq₀ hα₁.le hα₂.le).mp h)
  set A : ℝ := |(ν + 2) * (α₁ ^ 2 - α₂ ^ 2)|; have hA : 0 < A := by positivity
  obtain ⟨R₁, hR₁⟩ := deltaCoeff_asymptotic hχ hσ₁ hα₁ hσ₂ hα₂ hν hm hα_ne (A / 2) (half_pos hA)
  let c₁ : ℝ := A / 2; let c₂ : ℝ := 3 * A / 2
  let K₀ : ℕ := max 2 (Nat.ceil (max R₁ (Real.sqrt (2 * c₂))))
  refine ⟨K₀, le_max_left 2 _, c₁, c₂, half_pos hA, by dsimp [c₁, c₂]; linarith, fun k hk ↦ ?_⟩
  have hK_le : (K₀ : ℝ) ≤ ‖kVec k‖ := (Nat.cast_le.mpr hk).trans (sup_le_norm_kVec k)
  have hceil : (Nat.ceil (max R₁ (Real.sqrt (2 * c₂))) : ℝ) ≤ ‖kVec k‖ :=
    (Nat.cast_le.mpr (le_max_right 2 _)).trans hK_le
  have hk2 : (2 : ℝ) ≤ K₀ := by
    exact_mod_cast le_max_left 2 (Nat.ceil (max R₁ (Real.sqrt (2 * c₂))))
  have hk_pos : 0 < ‖kVec k‖ := by linarith
  have herr := hR₁ k ((le_max_left _ _).trans ((Nat.le_ceil _).trans hceil))
  set L : ℝ := (ν + 2) * (α₁ ^ 2 - α₂ ^ 2) * ‖kVec k‖ ^ (-2 : ℝ)
  have hLabs : |L| = A * ‖kVec k‖ ^ (-2 : ℝ) := by
    dsimp [L, A]; rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hk_pos _)]
  have hlo : c₁ * ‖kVec k‖ ^ (-2 : ℝ) ≤ |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| := by
    have := abs_add_le (deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k) (L - deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k)
    rw [add_sub_cancel, abs_sub_comm L, hLabs] at this; dsimp [c₁]; linarith
  have hhi : |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| ≤ c₂ * ‖kVec k‖ ^ (-2 : ℝ) := by
    have := abs_add_le (deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k - L) L
    rw [sub_add_cancel, hLabs] at this; dsimp [c₂]; linarith
  have hhalf : |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| ≤ 1 / 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      ((le_max_right _ _).trans ((Nat.le_ceil _).trans hceil)) 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    refine hhi.trans ?_
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hk_pos.le,
      Real.rpow_natCast, ← div_eq_mul_inv, div_le_div_iff₀ (sq_pos_of_pos hk_pos) zero_lt_two]
    linarith
  rw [deltaCoeff_def, abs_sub_le_iff] at hhalf; refine ⟨hlo, hhi, by linarith, by linarith⟩

end DiagonalAsymptotics

/-! ### Frequency shells and logarithmic growth of information scale -/

section LogarithmicGrowth

/-- Frequency shell `Λ_N = {k ∈ ℕ⁴ : K₀ ≤ ‖k‖_∞ ≤ N}`. -/
def shellIndexSet (K₀ N : ℕ) : Finset (Fin 4 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 4 ↦ Finset.range (N + 1)).filter fun k ↦ K₀ ≤ Finset.univ.sup k

@[simp, grind =]
theorem mem_shellIndexSet {K₀ N : ℕ} {k : Fin 4 → ℕ} :
    k ∈ shellIndexSet K₀ N ↔ K₀ ≤ Finset.univ.sup k ∧ Finset.univ.sup k ≤ N := by
  simp only [shellIndexSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, and_comm]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ Finset.sup_le fun i _ ↦ h i, fun h i ↦ (Finset.le_sup (Finset.mem_univ i)).trans h⟩

/-- Information scale `L_N = ∑ k ∈ Λ_N, δ_k²`. -/
def infoScale (χ : E4 → ℝ) (σ₁ α₁ σ₂ α₂ ν : ℝ) (K₀ N : ℕ) : ℝ :=
  ∑ k ∈ shellIndexSet K₀ N, deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k ^ 2

/-- Definitional formula for `infoScale`. -/
theorem infoScale_def (χ : E4 → ℝ) (σ₁ α₁ σ₂ α₂ ν : ℝ) (K₀ N : ℕ) :
    infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N =
      ∑ k ∈ shellIndexSet K₀ N, deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k ^ 2 := by rfl

private def layerIndexSet (n : ℕ) : Finset (Fin 4 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 4 ↦ Finset.range (n + 1)).filter fun k ↦ Finset.univ.sup k = n

private lemma mem_layerIndexSet {n : ℕ} {k : Fin 4 → ℕ} :
    k ∈ layerIndexSet n ↔ Finset.univ.sup k = n := by
  simp only [layerIndexSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, and_iff_right_iff_imp]
  exact fun h i ↦ (Finset.le_sup (Finset.mem_univ i)).trans h.le

private lemma shellIndexSet_eq_biUnion_layerIndexSet (K₀ N : ℕ) :
    shellIndexSet K₀ N = (Finset.Icc K₀ N).biUnion layerIndexSet := by
  ext k; simp [mem_shellIndexSet, mem_layerIndexSet]

private lemma pairwiseDisjoint_layerIndexSet (K₀ N : ℕ) :
    Set.PairwiseDisjoint (Finset.Icc K₀ N : Set ℕ) layerIndexSet := fun _ _ _ _ hne ↦
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_layerIndexSet.mp h₁).symm.trans (mem_layerIndexSet.mp h₂))

private lemma card_layerIndexSet_bounds {n : ℕ} (hn : 1 ≤ n) :
    4 * n ^ 3 ≤ (layerIndexSet n).card ∧ (layerIndexSet n).card ≤ 15 * n ^ 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let B : ℕ → Finset (Fin 4 → ℕ) := fun r ↦ Fintype.piFinset fun _ : Fin 4 ↦ Finset.range r
  have hsup : ∀ r : ℕ, ∀ k : Fin 4 → ℕ, (∀ i : Fin 4, k i ≤ r) ↔ Finset.univ.sup k ≤ r :=
    fun r k ↦ ⟨fun h ↦ Finset.sup_le fun i _ ↦ h i,
      fun h i ↦ (Finset.le_sup (Finset.mem_univ i)).trans h⟩
  rw [show layerIndexSet (m + 1) = B (m + 2) \ B (m + 1) from by
    ext k; simp only [mem_layerIndexSet, Finset.mem_sdiff, B, Fintype.mem_piFinset,
      Finset.mem_range, Nat.lt_succ_iff, hsup]; omega,
    Finset.card_sdiff_of_subset fun k hk ↦ Fintype.mem_piFinset.mpr fun i ↦
      Finset.range_mono (by omega) (Fintype.mem_piFinset.mp hk i)]
  simp only [Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact ⟨Nat.le_sub_of_add_le (by nlinarith [sq_nonneg m]),
    Nat.sub_le_of_le_add (by nlinarith [sq_nonneg m])⟩

private lemma log_succ_sub_log_bounds (n : ℕ) (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ∧
      Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.log (fun x : ℝ ↦ x⁻¹)
    (Nat.cast_lt.mpr (Nat.lt_succ_self n))
    (fun x hx ↦ (Real.continuousAt_log (lt_of_lt_of_le hn_pos hx.1).ne').continuousWithinAt)
    (fun x hx ↦ Real.hasDerivAt_log (lt_trans hn_pos hx.1).ne')
  rw [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, div_one] at hslope; rw [← hslope]
  exact ⟨inv_anti₀ (lt_trans hn_pos hc.1) hc.2.le, inv_anti₀ hn_pos hc.1.le⟩

private lemma sum_Icc_sub (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc a b, (f (n + 1) - f n) = f (b + 1) - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring

private lemma harmonic_sum_bounds {K₀ N : ℕ} (hK₀ : 2 ≤ K₀) (hKN : K₀ ≤ N) :
    Real.log (N : ℝ) - Real.log (K₀ : ℝ) ≤ ∑ n ∈ Finset.Icc K₀ N, (n : ℝ)⁻¹ ∧
      ∑ n ∈ Finset.Icc K₀ N, (n : ℝ)⁻¹ ≤ Real.log (N : ℝ) := by
  have htel : ∀ a b : ℕ, a ≤ b → ∑ m ∈ Finset.Icc a b,
      (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) =
      Real.log ((b + 1 : ℕ) : ℝ) - Real.log (a : ℝ) := fun a b hab ↦ by
    simpa [Nat.cast_add, Nat.cast_one] using sum_Icc_sub (fun m : ℕ ↦ Real.log (m : ℝ)) hab
  have hshift : ∑ n ∈ Finset.Icc K₀ N, (n : ℝ)⁻¹ =
      ∑ m ∈ Finset.Icc (K₀ - 1) (N - 1), ((m + 1 : ℕ) : ℝ)⁻¹ :=
    Finset.sum_bij (fun n _ ↦ n - 1) (fun n hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega)
      (fun n₁ hn₁ n₂ hn₂ _ ↦ by rw [Finset.mem_Icc] at hn₁ hn₂; omega)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm; exact ⟨m + 1, Finset.mem_Icc.mpr
        ⟨by omega, by omega⟩, by omega⟩)
      (fun n hn ↦ by rw [Finset.mem_Icc] at hn; rw [show n - 1 + 1 = n by omega])
  have h1 : ((N - 1 + 1 : ℕ) : ℝ) = N := by exact_mod_cast (by omega : N - 1 + 1 = N)
  have ht := htel (K₀ - 1) (N - 1) (by omega); rw [h1] at ht
  have hlo : Real.log (N : ℝ) - Real.log (K₀ : ℝ) ≤ ∑ n ∈ Finset.Icc K₀ N, (n : ℝ)⁻¹ := by
    have hsum : ∑ n ∈ Finset.Icc K₀ N, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤
        ∑ n ∈ Finset.Icc K₀ N, (n : ℝ)⁻¹ := Finset.sum_le_sum fun n hn ↦
      (log_succ_sub_log_bounds n (le_trans (by omega : 1 ≤ K₀) (Finset.mem_Icc.mp hn).1)).2
    rw [htel K₀ N hKN] at hsum
    have hNlog := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < N))
      (Nat.cast_le.mpr (by omega : N ≤ N + 1))
    linarith
  have hhi : ∑ n ∈ Finset.Icc K₀ N, (n : ℝ)⁻¹ ≤ Real.log (N : ℝ) := by
    have hsum : ∑ m ∈ Finset.Icc (K₀ - 1) (N - 1), ((m + 1 : ℕ) : ℝ)⁻¹ ≤
        ∑ m ∈ Finset.Icc (K₀ - 1) (N - 1),
          (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := Finset.sum_le_sum fun m hm ↦
      (log_succ_sub_log_bounds m
        (le_trans (by omega : 1 ≤ K₀ - 1) (Finset.mem_Icc.mp hm).1)).1
    rw [← hshift, ht] at hsum
    have hlogK := Real.log_nonneg
      (by exact_mod_cast (by omega : 1 ≤ K₀ - 1) : (1 : ℝ) ≤ (K₀ - 1 : ℕ))
    linarith
  exact ⟨hlo, hhi⟩

private lemma layer_sum_deltaCoeff_bounds {χ : E4 → ℝ} {σ₁ α₁ σ₂ α₂ ν : ℝ}
    {K₀ n : ℕ} (hn : K₀ ≤ n) (hn1 : 1 ≤ n) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (h_lower : ∀ k : Fin 4 → ℕ, K₀ ≤ Finset.univ.sup k →
      c₁ * ‖kVec k‖ ^ (-2 : ℝ) ≤ |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k|)
    (h_upper : ∀ k : Fin 4 → ℕ, K₀ ≤ Finset.univ.sup k →
      |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| ≤ c₂ * ‖kVec k‖ ^ (-2 : ℝ)) :
    (c₁ ^ 2 / 4) * (n : ℝ)⁻¹ ≤ ∑ k ∈ layerIndexSet n, deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k ^ 2 ∧
    ∑ k ∈ layerIndexSet n, deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k ^ 2 ≤ (15 * c₂ ^ 2) * (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hcard := card_layerIndexSet_bounds hn1
  have hn34 : (n : ℝ) ^ 3 * (n : ℝ) ^ (-4 : ℝ) = (n : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_add hn_pos,
      show ((3 : ℕ) : ℝ) + -4 = -1 by norm_num, Real.rpow_neg_one]
  have hr4 : ∀ x : ℝ, 0 ≤ x → (x ^ (-2 : ℝ)) ^ 2 = x ^ (-4 : ℝ) := fun x hx ↦ by
    rw [← Real.rpow_natCast (x ^ (-2 : ℝ)) 2, ← Real.rpow_mul hx]; ring_nf
  have hsum_lo : ((layerIndexSet n).card : ℝ) * ((c₁ ^ 2 / 16) * (n : ℝ) ^ (-4 : ℝ)) ≤
      ∑ k ∈ layerIndexSet n, deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_le_sum fun k hk ↦ ?_
    have hsup := mem_layerIndexSet.mp hk
    have hk_pos : 0 < ‖kVec k‖ := by have := sup_le_norm_kVec k; rw [hsup] at this; linarith
    have hsq : c₁ ^ 2 * ‖kVec k‖ ^ (-4 : ℝ) ≤ deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k ^ 2 := by
      rw [← hr4 _ hk_pos.le]; simpa [mul_pow, sq_abs] using
        pow_le_pow_left₀ (by positivity) (h_lower k (hsup ▸ hn)) 2
    have hr := Real.rpow_le_rpow_of_nonpos hk_pos
      (by simpa [hsup] using norm_kVec_le_two_mul_sup k) (by norm_num : (-4 : ℝ) ≤ 0)
    rw [Real.mul_rpow zero_le_two hn_pos.le, show (2 : ℝ) ^ (-4 : ℝ) = 1 / 16 by norm_num] at hr
    nlinarith [sq_pos_of_pos hc₁]
  have hsum_hi : ∑ k ∈ layerIndexSet n, deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k ^ 2 ≤
      ((layerIndexSet n).card : ℝ) * (c₂ ^ 2 * (n : ℝ) ^ (-4 : ℝ)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_le_sum fun k hk ↦ ?_
    have hsup := mem_layerIndexSet.mp hk
    have hsq : deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k ^ 2 ≤ c₂ ^ 2 * ‖kVec k‖ ^ (-4 : ℝ) := by
      rw [← hr4 _ (norm_nonneg _)]; simpa [mul_pow, sq_abs] using
        pow_le_pow_left₀ (abs_nonneg _) (h_upper k (hsup ▸ hn)) 2
    have hr := Real.rpow_le_rpow_of_nonpos hn_pos (by simpa [hsup] using sup_le_norm_kVec k)
      (by norm_num : (-4 : ℝ) ≤ 0)
    nlinarith [sq_nonneg c₂]
  have hcard1 : (4 * (n : ℝ) ^ 3) ≤ ((layerIndexSet n).card : ℝ) := by exact_mod_cast hcard.1
  have hcard2 : ((layerIndexSet n).card : ℝ) ≤ (15 * (n : ℝ) ^ 3) := by exact_mod_cast hcard.2
  refine ⟨?_, ?_⟩
  · calc (c₁ ^ 2 / 4) * (n : ℝ)⁻¹
        = (4 * (n : ℝ) ^ 3) * ((c₁ ^ 2 / 16) * (n : ℝ) ^ (-4 : ℝ)) := by
          rw [← hn34]; ring
      _ ≤ ((layerIndexSet n).card : ℝ) * ((c₁ ^ 2 / 16) * (n : ℝ) ^ (-4 : ℝ)) := by gcongr
      _ ≤ ∑ k ∈ layerIndexSet n, deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k ^ 2 := hsum_lo
  · calc ∑ k ∈ layerIndexSet n, deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k ^ 2
        ≤ ((layerIndexSet n).card : ℝ) * (c₂ ^ 2 * (n : ℝ) ^ (-4 : ℝ)) := hsum_hi
      _ ≤ (15 * (n : ℝ) ^ 3) * (c₂ ^ 2 * (n : ℝ) ^ (-4 : ℝ)) := by gcongr
      _ = (15 * c₂ ^ 2) * (n : ℝ)⁻¹ := by rw [← hn34]; ring

/-- Logarithmic growth `L_N ≍ log N` (and divergence `L_N → ∞`) of the information scale
`infoScale` for a threshold `K₀ ≥ 2` satisfying the high-frequency diagonal mismatch bounds. -/
theorem log_growth_infoScale
    {χ : E4 → ℝ} {σ₁ α₁ σ₂ α₂ ν : ℝ} {K₀ : ℕ} (hK₀ : 2 ≤ K₀) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (h_lower : ∀ k : Fin 4 → ℕ, K₀ ≤ Finset.univ.sup k →
      c₁ * ‖kVec k‖ ^ (-2 : ℝ) ≤ |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k|)
    (h_upper : ∀ k : Fin 4 → ℕ, K₀ ≤ Finset.univ.sup k →
      |deltaCoeff χ σ₁ α₁ σ₂ α₂ ν k| ≤ c₂ * ‖kVec k‖ ^ (-2 : ℝ)) :
    ∃ cL CL : ℝ, 0 < cL ∧ cL ≤ CL ∧ ∃ N₀ : ℕ, K₀ ≤ N₀ ∧
      (∀ N : ℕ, K₀ ≤ N → 0 < infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N) ∧
      (∀ N : ℕ, N₀ ≤ N →
        cL * Real.log N ≤ infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N ∧
        infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N ≤ CL * Real.log N) ∧
      Tendsto (fun N : ℕ ↦ infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N) atTop atTop := by
  have hsup0 : Finset.univ.sup (fun _ : Fin 4 ↦ K₀) = K₀ :=
    Finset.sup_const Finset.univ_nonempty K₀
  have hc₂ : c₁ ≤ c₂ := le_of_mul_le_mul_right ((h_lower _ hsup0.ge).trans (h_upper _ hsup0.ge))
    (Real.rpow_pos_of_pos (lt_of_lt_of_le (Nat.cast_pos.mpr (by omega))
      (hsup0 ▸ sup_le_norm_kVec _)) _)
  have hinfo_harm : ∀ N : ℕ,
      (c₁ ^ 2 / 4) * ∑ n ∈ Finset.Icc K₀ N, (n : ℝ)⁻¹ ≤ infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N ∧
      infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N ≤ (15 * c₂ ^ 2) * ∑ n ∈ Finset.Icc K₀ N, (n : ℝ)⁻¹ :=
    fun N ↦ by
      rw [infoScale_def, shellIndexSet_eq_biUnion_layerIndexSet,
        Finset.sum_biUnion (pairwiseDisjoint_layerIndexSet K₀ N), Finset.mul_sum, Finset.mul_sum]
      exact ⟨Finset.sum_le_sum fun n hn ↦ (layer_sum_deltaCoeff_bounds (Finset.mem_Icc.mp hn).1
          (by have := (Finset.mem_Icc.mp hn).1; omega) hc₁ h_lower h_upper).1,
        Finset.sum_le_sum fun n hn ↦ (layer_sum_deltaCoeff_bounds (Finset.mem_Icc.mp hn).1
          (by have := (Finset.mem_Icc.mp hn).1; omega) hc₁ h_lower h_upper).2⟩
  have hlow_N : ∀ N : ℕ, K₀ ^ 2 ≤ N → (c₁ ^ 2 / 8) * Real.log (N : ℝ) ≤
      infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N := fun N hN₀ ↦ by
    have hKpos : (0 : ℝ) < K₀ := Nat.cast_pos.mpr (by omega)
    have hlog_sq : Real.log ((K₀ : ℝ) ^ 2) = 2 * Real.log (K₀ : ℝ) := by
      rw [← Real.rpow_natCast (K₀ : ℝ) 2, Real.log_rpow hKpos]; norm_num
    have hlogK := Real.log_le_log (sq_pos_of_pos hKpos) (by exact_mod_cast hN₀ : (K₀ : ℝ) ^ 2 ≤ N)
    have hharm := (harmonic_sum_bounds hK₀ (le_trans (by nlinarith) hN₀)).1
    have hlog_half : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ ∑ n ∈ Finset.Icc K₀ N, (n : ℝ)⁻¹ := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlog_half (by positivity : 0 ≤ c₁ ^ 2 / 4)
    linarith [(hinfo_harm N).1]
  refine ⟨c₁ ^ 2 / 8, 15 * c₂ ^ 2, by positivity, by nlinarith [sq_pos_of_pos hc₁], K₀ ^ 2,
    by nlinarith, fun N hKN ↦ ?_, fun N hN₀ ↦ ⟨hlow_N N hN₀, le_trans (hinfo_harm N).2
      (mul_le_mul_of_nonneg_left (harmonic_sum_bounds hK₀ (le_trans (by nlinarith) hN₀)).2
        (by positivity))⟩,
    tendsto_atTop_mono' atTop (eventually_ge_atTop (K₀ ^ 2) |>.mono hlow_N)
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity))⟩
  have hle_sum := Finset.single_le_sum (f := fun n : ℕ ↦ (n : ℝ)⁻¹)
    (fun n _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.mem_Icc.mpr ⟨le_rfl, hKN⟩)
  linarith [(hinfo_harm N).1, mul_pos (by positivity : 0 < c₁ ^ 2 / 4)
      (inv_pos.mpr (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < K₀)),
    mul_le_mul_of_nonneg_left hle_sum (by positivity : 0 ≤ c₁ ^ 2 / 4)]

/-- Existential packaging of threshold selection and logarithmic growth of `infoScale` under
microergodic matching. -/
theorem exists_log_growth_infoScale
    {D : Set E4} {χ : E4 → ℝ} (hχ : IsSmoothCutoff D χ)
    {σ₁ α₁ σ₂ α₂ ν : ℝ} (hσ₁ : 0 < σ₁) (hα₁ : 0 < α₁)
    (hσ₂ : 0 < σ₂) (hα₂ : 0 < α₂) (hν : 0 < ν)
    (hm : σ₁ ^ 2 * α₁ ^ (2 * ν) = σ₂ ^ 2 * α₂ ^ (2 * ν)) (hα_ne : α₁ ≠ α₂) :
    ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∃ cL CL : ℝ, 0 < cL ∧ cL ≤ CL ∧ ∃ N₀ : ℕ, K₀ ≤ N₀ ∧
      (∀ N : ℕ, K₀ ≤ N → 0 < infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N) ∧
      (∀ N : ℕ, N₀ ≤ N →
        cL * Real.log N ≤ infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N ∧
        infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N ≤ CL * Real.log N) ∧
      Tendsto (fun N : ℕ ↦ infoScale χ σ₁ α₁ σ₂ α₂ ν K₀ N) atTop atTop := by
  obtain ⟨K₀, hK₀, c₁, _, hc₁, _, hbounds⟩ :=
    exists_threshold_deltaCoeff_bounds hχ hσ₁ hα₁ hσ₂ hα₂ hν hm hα_ne
  exact ⟨K₀, hK₀, log_growth_infoScale hK₀ hc₁
    (fun k hk ↦ (hbounds k hk).1) (fun k hk ↦ (hbounds k hk).2.1)⟩

end LogarithmicGrowth

end Papers.arxiv_2603_23959

end
