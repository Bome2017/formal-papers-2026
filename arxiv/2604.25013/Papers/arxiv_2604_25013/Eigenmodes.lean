module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Moreno-Insertis, E. R. Priest, D.
   Nóbrega-Siverio, "The Singular Behaviour of Ambipolar Diffusion Revealed by 1D Cartesian
   Solutions", arXiv:2604.25013 (v1), https://arxiv.org/abs/2604.25013v1, DOI:
   https://doi.org/10.1051/0004-6361/202659489. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.IntrinsicScaling.Barenblatt
public import PaperLib.Analysis.PorousMedium.ZkbOneDim
public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2604_25013.Defs
public import Papers.arxiv_2604_25013.SelfSimilar

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Fundamental Symmetric (ZKBP) and First Antisymmetric (Dipole) Eigenmodes

Formalization under standard Lean axioms of the two exact closed-form self-similar eigenmodes of
the 1D Cartesian purely ambipolar induction equation: the fundamental symmetric ZKBP mode (Eq. 30,
Table 1 row 0) together with bridges to canonical porous-medium profiles, and the first
antisymmetric Zel'dovich--Barenblatt dipole harmonic (Eqs. 31, 46--48, Table 2 row 1).

## Main declarations

- `Papers.arxiv_2604_25013.symmetricMode0`,
  `Papers.arxiv_2604_25013.symmetricMode0_satisfiesPiecewiseSelfSimilarODE`,
  `Papers.arxiv_2604_25013.zkbpScale`, `Papers.arxiv_2604_25013.zkbpField`: fundamental
  symmetric mode and ZKBP spacetime field.
- `Papers.arxiv_2604_25013.zkbConstD_two`, `Papers.arxiv_2604_25013.zkbpField_eq_zkbProfile`,
  `Papers.arxiv_2604_25013.zkbpField_eq_barenblattProfile`: canonical porous-medium bridges.
- `Papers.arxiv_2604_25013.zkbpField_isAmbipolarOhmicSol`,
  `Papers.arxiv_2604_25013.zkbpField_totalFlux_eq`,
  `Papers.arxiv_2604_25013.zkbpField_unsignedFlux_eq`: PDE verification and flux conservation.
- `Papers.arxiv_2604_25013.antisymmetricFamily`, `Papers.arxiv_2604_25013.antisymmetricMode1`,
  `Papers.arxiv_2604_25013.dipoleEndpoint`, `Papers.arxiv_2604_25013.dipoleH`,
  `Papers.arxiv_2604_25013.dipoleK`: one-parameter antisymmetric family, normalization
  selection `C = 3^(2/3)`, and Table 2 row 1 parameters.
- `Papers.arxiv_2604_25013.dipoleScale`, `Papers.arxiv_2604_25013.dipoleField`,
  `Papers.arxiv_2604_25013.dipoleField_isAmbipolarOhmicSol`,
  `Papers.arxiv_2604_25013.dipoleField_tendsto_centralFlux`,
  `Papers.arxiv_2604_25013.dipoleField_tendsto_outerFlux`,
  `Papers.arxiv_2604_25013.dipoleField_totalFlux_eq_zero`: dipole PDE verification, nonzero
  central flux, vanishing outer flux, and zero total net flux.

## Source correspondence

- `ambipolar_diffusion_accepted.tex`, Sections 3.1, 3.3, and 3.4 (`arXiv:2604.25013v1`):
  Eqs. (30)--(31), (45)--(48), Table 1 row 0, and Table 2 row 1.

## Formalization Notes

None in the results formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_25013

open Real Filter Set MeasureTheory
open scoped Topology Interval

/-! ### File-local helpers -/

private lemma intervalIntegral_odd_eq_zero {f : ℝ → ℝ} (hodd : ∀ x, f (-x) = -f x) (a : ℝ) :
    ∫ x in (-a)..a, f x = 0 := by
  have h1 : ∫ x in (-a)..a, f x = -(∫ x in (-a)..a, f (-x)) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [hodd x, neg_neg]
  have h2 : ∫ x in (-a)..a, f (-x) = ∫ x in (-a)..a, f x := by
    rw [intervalIntegral.integral_comp_neg, neg_neg]
  linarith

private lemma intervalIntegral_even_symm {f : ℝ → ℝ} (hc : Continuous f)
    (heven : ∀ x, f (-x) = f x) (a : ℝ) :
    ∫ x in (-a)..a, f x = 2 * ∫ x in (0 : ℝ)..a, f x := by
  have hleft : ∫ x in (-a)..(0 : ℝ), f x = ∫ x in (0 : ℝ)..a, f x := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := a) f
    simp only [neg_zero] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun x _ ↦ heven x
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (-a) 0) (hc.intervalIntegrable 0 a)
  rw [← hadd, hleft, two_mul]

private lemma isAmbipolarOhmicSol_congr_timeSet {η χ_a : ℝ} {B₁ B₂ : ℝ → ℝ → ℝ}
    {T : Set ℝ} {U : Set (ℝ × ℝ)} (hT_open : IsOpen T)
    (hU_sub : ∀ x t, (x, t) ∈ U → t ∈ T) (hEq : ∀ x, ∀ t ∈ T, B₁ x t = B₂ x t)
    (hsol : IsAmbipolarOhmicSol η χ_a B₁ U) : IsAmbipolarOhmicSol η χ_a B₂ U := by
  rw [isAmbipolarOhmicSol_iff] at hsol ⊢
  intro x t hxU
  have ht : t ∈ T := hU_sub x t hxU
  have hev : (fun s ↦ B₁ x s) =ᶠ[𝓝 t] fun s ↦ B₂ x s :=
    Filter.eventually_of_mem (hT_open.mem_nhds ht) fun s hs ↦ hEq x s hs
  have hbt_eq : deriv (fun s ↦ B₁ x s) t = deriv (fun s ↦ B₂ x s) t := hev.deriv_eq
  obtain ⟨hBx, hBt, hFx⟩ := hsol x t hxU
  have hfun : ∀ z, B₁ z t = B₂ z t := fun z ↦ hEq z t ht
  have hfun' : (fun z ↦ B₁ z t) = fun z ↦ B₂ z t := funext hfun
  have hflux_fun : (fun y ↦ diffusiveFlux η χ_a B₁ y t) =
      fun y ↦ diffusiveFlux η χ_a B₂ y t := by
    ext y; rw [diffusiveFlux_def, diffusiveFlux_def, hfun y, hfun']
  rw [← hbt_eq]
  refine ⟨hfun' ▸ hBx, hBt.congr_of_eventuallyEq hev.symm, ?_⟩
  rw [← hflux_fun]; exact hFx

private lemma satisfiesStretchedODE_neg_of_odd {Khat : ℝ} {fhat : ℝ → ℝ} {S : Set ℝ}
    (hodd : ∀ y, fhat (-y) = -fhat y) (hode : SatisfiesStretchedODE Khat fhat S) :
    SatisfiesStretchedODE Khat fhat (Neg.neg ⁻¹' S) := by
  rw [satisfiesStretchedODE_iff] at hode ⊢
  intro y hy
  have hfun : (fun z ↦ -fhat (-z)) = fhat := funext fun z ↦ by rw [hodd z, neg_neg]
  have hderiv_even : ∀ u, deriv fhat (-u) = deriv fhat u := fun u ↦ by
    by_cases hd : DifferentiableAt ℝ fhat (-u)
    · have h1 : HasDerivAt (fun z ↦ -fhat (-z)) (-(deriv fhat (-u) * -1)) u :=
        (hd.hasDerivAt.comp u (hasDerivAt_neg u)).neg
      rw [hfun] at h1; simpa using h1.deriv.symm
    · have hnd : ¬ DifferentiableAt ℝ fhat u := fun hdu ↦ by
        rw [← neg_neg u] at hdu
        have hcomp : DifferentiableAt ℝ (fun z ↦ -fhat (-z)) (-u) :=
          (hdu.comp (-u) (hasDerivAt_neg (-u)).differentiableAt).neg
        rw [hfun] at hcomp; exact hd hcomp
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd]
  have hflux_even : (fun u ↦ fhat (-u) ^ 2 * deriv fhat (-u)) =
      fun u ↦ fhat u ^ 2 * deriv fhat u := by
    ext u; rw [hodd u, neg_sq, hderiv_even u]
  rcases hode (-y) hy with ⟨f', w, hf, hw, hrel⟩
  refine ⟨f', -w, ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun z ↦ -fhat (-z)) (-(f' * -1)) y :=
      (hf.comp y (hasDerivAt_neg y)).neg
    rw [hfun] at h1; simpa using h1
  · have h1 : HasDerivAt (fun u ↦ fhat (-u) ^ 2 * deriv fhat (-u)) (w * -1) y :=
      hw.comp y (hasDerivAt_neg y)
    rw [hflux_even] at h1; simpa using h1
  · rw [hodd y] at hrel; linarith

private lemma deriv_comp_mul_const_left {c : ℝ} (hc : c ≠ 0) (f : ℝ → ℝ) (u : ℝ) :
    deriv (fun z ↦ f (c * z)) u = c * deriv f (c * u) := by
  by_cases hd : DifferentiableAt ℝ f (c * u)
  · exact ((hd.hasDerivAt.comp u ((hasDerivAt_id u).const_mul c)).congr_deriv
      (by ring)).deriv
  · have hnd : ¬ DifferentiableAt ℝ (fun z ↦ f (c * z)) u := fun hdc ↦ by
      let g := fun z ↦ f (c * z)
      have hm : DifferentiableAt ℝ (fun v ↦ v / c) (c * u) := differentiableAt_id.div_const c
      have hg' : DifferentiableAt ℝ g ((c * u) / c) := by
        simpa [g, mul_div_cancel_left₀ _ hc] using hdc
      have hcomp : DifferentiableAt ℝ (g ∘ fun v ↦ v / c) (c * u) := hg'.comp (c * u) hm
      have hgf : g ∘ (fun v ↦ v / c) = f := funext fun v ↦ by simp [g, mul_div_cancel₀ _ hc]
      rw [hgf] at hcomp; exact hd hcomp
    rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd, mul_zero]

/-! ### Fundamental symmetric mode and ZKBP solution (Eq. 30, Table 1 row 0) -/

/-- Fundamental symmetric stretched-coordinate eigenmode $\hat{f}_0(\hat{\xi}) =
\sqrt{\max(0, 1 - \hat{\xi}^2)}$. -/
def symmetricMode0 (ξ : ℝ) : ℝ := √(max 0 (1 - ξ ^ 2))

theorem symmetricMode0_def (ξ : ℝ) : symmetricMode0 ξ = √(max 0 (1 - ξ ^ 2)) := by rfl

theorem symmetricMode0_nonneg (ξ : ℝ) : 0 ≤ symmetricMode0 ξ := by
  rw [symmetricMode0_def]; exact Real.sqrt_nonneg _

@[simp]
theorem symmetricMode0_neg (ξ : ℝ) : symmetricMode0 (-ξ) = symmetricMode0 ξ := by
  simp only [symmetricMode0_def, neg_sq]

theorem symmetricMode0_of_abs_le_one {ξ : ℝ} (hξ : |ξ| ≤ 1) :
    symmetricMode0 ξ = √(1 - ξ ^ 2) := by
  rw [symmetricMode0_def, max_eq_right (sub_nonneg.mpr (by nlinarith [sq_abs ξ, abs_nonneg ξ]))]

theorem symmetricMode0_pos {ξ : ℝ} (hξ : |ξ| < 1) : 0 < symmetricMode0 ξ := by
  rw [symmetricMode0_of_abs_le_one hξ.le]
  exact Real.sqrt_pos.mpr (sub_pos.mpr (by nlinarith [sq_abs ξ, abs_nonneg ξ]))

theorem continuous_symmetricMode0 : Continuous symmetricMode0 := by
  have h : symmetricMode0 = fun ξ ↦ √(max 0 (1 - ξ ^ 2)) := funext symmetricMode0_def
  rw [h]; exact (continuous_const.max (continuous_const.sub (continuous_pow 2))).sqrt

/-- Normalization `symmetricMode0 0 = 1`. -/
@[simp]
theorem symmetricMode0_zero : symmetricMode0 0 = 1 := by
  rw [symmetricMode0_def]; norm_num

/-- Outer boundary value `symmetricMode0 1 = 0`. -/
@[simp]
theorem symmetricMode0_one : symmetricMode0 1 = 0 := by
  rw [symmetricMode0_def]; norm_num

/-- Derivative of `symmetricMode0` at any interior point `ξ ∈ Ioo (-1) 1`. -/
theorem hasDerivAt_symmetricMode0 {ξ : ℝ} (hξ : ξ ∈ Ioo (-1) 1) :
    HasDerivAt symmetricMode0 (-ξ / symmetricMode0 ξ) ξ := by
  have hpos : 0 < 1 - ξ ^ 2 := sub_pos.mpr (by nlinarith [hξ.1, hξ.2])
  have hinner : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * ξ) ξ := by
    simpa using ((hasDerivAt_pow 2 ξ).const_sub (1 : ℝ)).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun u : ℝ ↦ √(1 - u ^ 2)) (-ξ / √(1 - ξ ^ 2)) ξ :=
    (hinner.sqrt hpos.ne').congr_deriv (by ring)
  have hev : (fun u ↦ √(1 - u ^ 2)) =ᶠ[𝓝 ξ] symmetricMode0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hξ] with u hu
    exact (symmetricMode0_of_abs_le_one (abs_lt.mpr hu).le).symm
  rw [symmetricMode0_of_abs_le_one (abs_lt.mpr hξ).le]
  exact hsqrt.congr_of_eventuallyEq hev.symm

/-- Vanishing central slope `HasDerivAt symmetricMode0 0 0`. -/
theorem hasDerivAt_symmetricMode0_zero : HasDerivAt symmetricMode0 0 0 := by
  simpa using hasDerivAt_symmetricMode0 (ξ := 0) (by norm_num)

/-- `symmetricMode0` satisfies `SatisfiesStretchedODE 1` on `Ioo (-1) 1`. -/
theorem symmetricMode0_solves_stretchedODE :
    SatisfiesStretchedODE 1 symmetricMode0 (Ioo (-1) 1) := by
  rw [satisfiesStretchedODE_iff]
  intro y hy
  have hf := hasDerivAt_symmetricMode0 hy
  have hflux_ev : (fun u ↦ symmetricMode0 u ^ 2 * deriv symmetricMode0 u) =ᶠ[𝓝 y]
      fun u ↦ -u * symmetricMode0 u := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with u hu
    have hpos : 0 < symmetricMode0 u := symmetricMode0_pos (abs_lt.mpr hu)
    have hsq : symmetricMode0 u ^ 2 = 1 - u ^ 2 := by
      rw [symmetricMode0_of_abs_le_one (abs_lt.mpr hu).le]
      exact Real.sq_sqrt (sub_nonneg.mpr (by nlinarith [hu.1, hu.2]))
    rw [(hasDerivAt_symmetricMode0 hu).deriv]
    field_simp [hpos.ne']
  refine ⟨_, _, hf, ((hasDerivAt_neg y).mul hf).congr_of_eventuallyEq hflux_ev, ?_⟩
  ring

/-- `symmetricMode0` satisfies `SatisfiesPiecewiseSelfSimilarODE 1 1 symmetricMode0 ∅` on
`[0, 1]`. -/
theorem symmetricMode0_satisfiesPiecewiseSelfSimilarODE :
    SatisfiesPiecewiseSelfSimilarODE 1 1 symmetricMode0 ∅ := by
  refine satisfiesPiecewiseSelfSimilarODE_empty continuous_symmetricMode0.continuousOn ?_
  rw [satisfiesSelfSimilarODE_iff]
  intro ξ hξ
  exact (satisfiesStretchedODE_iff 1 symmetricMode0 (Ioo (-1) 1)).mp
    symmetricMode0_solves_stretchedODE ξ ⟨by linarith [hξ.1], hξ.2⟩

/-- Vanishing outer-edge diffusive flux `f₀^2 f₀' → 0` as `ξ → 1⁻`. -/
theorem tendsto_symmetricMode0_flux_one :
    Tendsto (fun ξ ↦ symmetricMode0 ξ ^ 2 * deriv symmetricMode0 ξ) (𝓝[<] 1) (𝓝 0) := by
  have hev : (fun ξ ↦ symmetricMode0 ξ ^ 2 * deriv symmetricMode0 ξ) =ᶠ[𝓝[<] 1]
      fun ξ ↦ -ξ * symmetricMode0 ξ := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with ξ hξ
    have hpos : 0 < symmetricMode0 ξ := symmetricMode0_pos (abs_lt.mpr hξ)
    rw [(hasDerivAt_symmetricMode0 hξ).deriv]
    field_simp [hpos.ne']
  rw [tendsto_congr' hev]
  have hlim : Tendsto (fun ξ ↦ -ξ * symmetricMode0 ξ) (𝓝[<] 1) (𝓝 (-1 * symmetricMode0 1)) :=
    ((continuousAt_id.neg.mul continuous_symmetricMode0.continuousAt).tendsto).mono_left
      nhdsWithin_le_nhds
  simpa [symmetricMode0_one] using hlim

/-- Total dimensionless flux integral `∫_{-1}^1 symmetricMode0 = π / 2`. -/
theorem integral_symmetricMode0 :
    ∫ ξ in (-1 : ℝ)..1, symmetricMode0 ξ = π / 2 := by
  have hcongr : ∫ ξ in (-1 : ℝ)..1, symmetricMode0 ξ = ∫ ξ in (-1 : ℝ)..1, √(1 - ξ ^ 2) := by
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hξ
    exact symmetricMode0_of_abs_le_one (abs_le.mpr hξ)
  rw [hcongr, integral_sqrt_one_sub_sq]

/-- Fundamental symmetric mode field decay exponent `α = -1 / 4`. -/
theorem zkbp_alphaExponent : alphaExponent 1 1 = -1 / 4 := by
  rw [alphaExponent_def]; norm_num

/-- Fundamental symmetric mode length-scale exponent `γ = 1 / 4`. -/
theorem zkbp_gammaExponent : gammaExponent 1 1 = 1 / 4 := by
  rw [gammaExponent_def]; norm_num

/-- ZKBP dimensionless time factor `s_Z(t) = 1 + 4 t / t₀`. -/
def zkbpScale (t₀ t : ℝ) : ℝ := 1 + 4 * t / t₀

theorem zkbpScale_def (t₀ t : ℝ) : zkbpScale t₀ t = 1 + 4 * t / t₀ := by rfl

@[simp]
theorem zkbpScale_zero (t₀ : ℝ) : zkbpScale t₀ 0 = 1 := by simp [zkbpScale_def]

theorem zkbpScale_eq_tauSelfSimilar (t₀ t : ℝ) :
    zkbpScale t₀ t = tauSelfSimilar 1 1 0 (t / t₀) := by
  rw [zkbpScale_def, tauSelfSimilar_def]; ring

/-- Fundamental symmetric ZKBP ambipolar magnetic field:
`B(x, t) = (B₀₀ / s_Z(t)^(1/4)) * √(max 0 (1 - (x / (L₀₀ * s_Z(t)^(1/4)))^2))`. -/
def zkbpField (χ_a B₀₀ L₀₀ x t : ℝ) : ℝ :=
  let t₀ := ambipolarTimescale L₀₀ χ_a B₀₀
  let s := zkbpScale t₀ t
  (B₀₀ / s ^ (1 / 4 : ℝ)) * √(max 0 (1 - (x / (L₀₀ * s ^ (1 / 4 : ℝ))) ^ 2))

theorem zkbpField_def (χ_a B₀₀ L₀₀ x t : ℝ) :
    zkbpField χ_a B₀₀ L₀₀ x t =
      let t₀ := ambipolarTimescale L₀₀ χ_a B₀₀
      let s := zkbpScale t₀ t
      (B₀₀ / s ^ (1 / 4 : ℝ)) * √(max 0 (1 - (x / (L₀₀ * s ^ (1 / 4 : ℝ))) ^ 2)) := by rfl

theorem zkbpField_nonneg {χ_a B₀₀ L₀₀ x t : ℝ} (hB₀ : 0 ≤ B₀₀)
    (hs : 0 ≤ zkbpScale (ambipolarTimescale L₀₀ χ_a B₀₀) t) :
    0 ≤ zkbpField χ_a B₀₀ L₀₀ x t := by
  rw [zkbpField_def]
  exact mul_nonneg (div_nonneg hB₀ (Real.rpow_nonneg hs _)) (Real.sqrt_nonneg _)

/-- Exact coincidence between `zkbpField` and the self-similar reconstruction from
`symmetricMode0` with `H = 1`, `K = 1`, `α = -1 / 4`, `γ = 1 / 4`. -/
theorem zkbpField_eq_selfSimilar {χ_a B₀₀ L₀₀ x t : ℝ}
    (hs : 0 < zkbpScale (ambipolarTimescale L₀₀ χ_a B₀₀) t) :
    let t₀ := ambipolarTimescale L₀₀ χ_a B₀₀
    let Bcal : ℝ → ℝ := fun u ↦ B₀₀ * tauSelfSimilar 1 1 0 (u / t₀) ^ alphaExponent 1 1
    let Lcal : ℝ → ℝ := fun u ↦ L₀₀ * tauSelfSimilar 1 1 0 (u / t₀) ^ gammaExponent 1 1
    zkbpField χ_a B₀₀ L₀₀ x t = selfSimilarField Bcal Lcal symmetricMode0 x t := by
  intro t₀ Bcal Lcal
  rw [zkbpField_def, selfSimilarField_def, symmetricMode0_def]
  dsimp only [Bcal, Lcal]
  rw [← zkbpScale_eq_tauSelfSimilar t₀ t, zkbp_alphaExponent, zkbp_gammaExponent,
    show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg hs.le, ← div_eq_mul_inv]

/-- Exact evaluation of the 1D ZKB normalizing constant `PorousMedium.zkbConstD 2 = π`. -/
theorem zkbConstD_two : PorousMedium.zkbConstD 2 = π := by
  rw [PorousMedium.zkbConstD_eq_two_mul_integral (by norm_num : (0 : ℝ) < 2),
    PorousMedium.zkbRho_two]
  have hI : IntegrableOn (fun y : ℝ ↦ max 0 (1 - (1 / 4 : ℝ) * y ^ 2) ^ (1 / (2 : ℝ)))
      (Ioi 0) := by
    simpa [PorousMedium.zkbRho_two] using
      PorousMedium.integrableOn_Ioi_zkbKernel (m := 2) (by norm_num)
  have hzero : ∫ y in Ioi (2 : ℝ),
      max 0 (1 - (1 / 4 : ℝ) * y ^ 2) ^ (1 / (2 : ℝ)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have hy2 : 2 < y := mem_Ioi.mp hy
    rw [max_eq_left (by nlinarith : 1 - (1 / 4 : ℝ) * y ^ 2 ≤ 0), Real.zero_rpow (by norm_num)]
  have hsplit : ∫ y in Ioi (0 : ℝ),
      max 0 (1 - (1 / 4 : ℝ) * y ^ 2) ^ (1 / (2 : ℝ)) =
      ∫ y in (0 : ℝ)..2, √(1 - (y / 2) ^ 2) := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2),
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hI.mono_set Ioc_subset_Ioi_self)
        (hI.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 2))),
      hzero, add_zero, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hy
    rw [show (1 / 4 : ℝ) * y ^ 2 = (y / 2) ^ 2 by ring,
      max_eq_right (by nlinarith [hy.1, hy.2] : 0 ≤ 1 - (y / 2) ^ 2), ← Real.sqrt_eq_rpow]
  have hsub : ∫ y in (0 : ℝ)..2, √(1 - (y / 2) ^ 2) =
      2 * ∫ u in (0 : ℝ)..1, √(1 - u ^ 2) := by
    simpa [smul_eq_mul] using intervalIntegral.integral_comp_div (fun u ↦ √(1 - u ^ 2))
      (by norm_num : (2 : ℝ) ≠ 0) (a := (0 : ℝ)) (b := 2)
  have heven : ∫ u in (-1 : ℝ)..1, √(1 - u ^ 2) =
      2 * ∫ u in (0 : ℝ)..1, √(1 - u ^ 2) :=
    intervalIntegral_even_symm ((continuous_const.sub (continuous_pow 2)).sqrt)
      (fun u ↦ by simp) 1
  rw [hsplit, hsub, ← heven, integral_sqrt_one_sub_sq]; ring

private lemma zkbp_bridge_core {k B₀₀ L₀₀ x s : ℝ} (hk : 0 < k) (hB₀ : 0 < B₀₀) (hL₀ : 0 < L₀₀)
    (hs : 0 < s) :
    let A := B₀₀ * L₀₀ / √k
    let τ := (L₀₀ ^ 2 / (k * B₀₀ ^ 2)) * s
    (B₀₀ / s ^ (1 / 4 : ℝ)) * √(max 0 (1 - (x / (L₀₀ * s ^ (1 / 4 : ℝ))) ^ 2)) =
      τ ^ (-(1 / 4 : ℝ)) * √(max 0 (A - (1 / k) * x ^ 2 * τ ^ (-(1 / 2 : ℝ)))) := by
  intro A τ
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  have hA : 0 < A := by dsimp only [A]; positivity
  have hτ_neg12 : τ ^ (-(1 / 2 : ℝ)) = (√k * B₀₀ / L₀₀) * s ^ (-(1 / 2 : ℝ)) := by
    dsimp only [τ]
    rw [Real.mul_rpow (by positivity) hs.le, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by positivity), Real.sqrt_sq hL₀.le, Real.sqrt_mul hk.le,
      Real.sqrt_sq hB₀.le, inv_div]
  have hs12 : (s ^ (1 / 4 : ℝ)) ^ 2 = s ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast (s ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hs.le]; norm_num
  have hquad : (1 / k) * x ^ 2 * τ ^ (-(1 / 2 : ℝ)) =
      A * (x / (L₀₀ * s ^ (1 / 4 : ℝ))) ^ 2 := by
    rw [hτ_neg12, div_pow, mul_pow, hs12, Real.rpow_neg hs.le]
    dsimp only [A]
    field_simp [hk.ne', hL₀.ne', (Real.rpow_pos_of_pos hs (1 / 2)).ne']
    nlinarith [Real.sq_sqrt hk.le]
  have hpref : τ ^ (-(1 / 4 : ℝ)) * √A = B₀₀ / s ^ (1 / 4 : ℝ) := by
    have hlhs : 0 < τ ^ (-(1 / 4 : ℝ)) * √A := by positivity
    have hrhs : 0 < B₀₀ / s ^ (1 / 4 : ℝ) := by positivity
    have hsq : (τ ^ (-(1 / 4 : ℝ)) * √A) ^ 2 = (B₀₀ / s ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hA.le, hs12,
        ← Real.rpow_natCast (τ ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul hτ_pos.le,
        show -(1 / 4 : ℝ) * (2 : ℕ) = -(1 / 2 : ℝ) by norm_num, hτ_neg12, Real.rpow_neg hs.le]
      dsimp only [A]
      field_simp [hL₀.ne', (Real.rpow_pos_of_pos hs (1 / 2)).ne']
    nlinarith
  have hmax : max 0 (A - A * (x / (L₀₀ * s ^ (1 / 4 : ℝ))) ^ 2) =
      A * max 0 (1 - (x / (L₀₀ * s ^ (1 / 4 : ℝ))) ^ 2) := by
    rw [mul_max_of_nonneg _ _ hA.le]; ring_nf
  rw [hquad, hmax, Real.sqrt_mul hA.le, ← mul_assoc, hpref]

/-- Bridge from `zkbpField` to the canonical 1D porous-medium ZKB profile
`PorousMedium.zkbProfile 2` (`PaperLib.Analysis.PorousMedium.ZkbOneDim`). -/
theorem zkbpField_eq_zkbProfile {χ_a B₀₀ L₀₀ x t : ℝ}
    (hχ : 0 < χ_a) (hB₀ : 0 < B₀₀) (hL₀ : 0 < L₀₀)
    (hs : 0 < zkbpScale (ambipolarTimescale L₀₀ χ_a B₀₀) t) :
    zkbpField χ_a B₀₀ L₀₀ x t =
      PorousMedium.zkbProfile 2 (π / 2 * B₀₀ * L₀₀) x
        ((2 / 3) * χ_a * (t + ambipolarTimescale L₀₀ χ_a B₀₀ / 4)) := by
  set t₀ := ambipolarTimescale L₀₀ χ_a B₀₀
  set s := zkbpScale t₀ t
  set τ := (2 / 3 : ℝ) * χ_a * (t + t₀ / 4)
  have ht₀ : t₀ = L₀₀ ^ 2 / (χ_a * B₀₀ ^ 2) := ambipolarTimescale_def L₀₀ χ_a B₀₀
  have hτ_eq : τ = (L₀₀ ^ 2 / (6 * B₀₀ ^ 2)) * s := by
    dsimp only [τ, s]
    rw [zkbpScale_def, ht₀]; field_simp [hχ.ne', hB₀.ne', hL₀.ne']; ring
  have hτ_pos : 0 < τ := by rw [hτ_eq]; positivity
  rw [PorousMedium.zkbProfile_of_pos 2 (π / 2 * B₀₀ * L₀₀) x hτ_pos,
    zkbConstD_two, PorousMedium.zkbRho_two, zkbpField_def]
  have hamp : (√2 * (π / 2 * B₀₀ * L₀₀) / (π * √(2 + 1))) ^ ((2 * 2 : ℝ) / (2 + 2)) =
      B₀₀ * L₀₀ / √6 := by
    norm_num only
    rw [Real.rpow_one, show √6 = √2 * √3 by rw [← Real.sqrt_mul (by norm_num)]; norm_num]
    field_simp [Real.pi_ne_zero]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcore := zkbp_bridge_core (k := 6) (by norm_num) hB₀ hL₀ hs (x := x)
  dsimp only at hcore
  rw [← hτ_eq] at hcore
  rw [hamp, show (2 + 2 : ℝ) = 4 by norm_num, show (2 : ℝ) / 4 = 1 / 2 by norm_num,
    show 2 * (1 / 4 : ℝ) * x ^ 2 / ((2 + 1) * τ ^ (1 / 2 : ℝ)) =
      (1 / 6 : ℝ) * x ^ 2 * τ ^ (-(1 / 2 : ℝ)) by
        rw [Real.rpow_neg hτ_pos.le]; ring,
    ← Real.sqrt_eq_rpow]
  exact hcore

/-- Bridge from `zkbpField` to the canonical $n$-dimensional Barenblatt--Pattle profile
`TauCeti.PDE.barenblattProfile (E := ℝ) 3`
(`PaperLib.Analysis.NonlinearParabolicRegularity.IntrinsicScaling.Barenblatt`). -/
theorem zkbpField_eq_barenblattProfile {χ_a B₀₀ L₀₀ x t : ℝ}
    (hχ : 0 < χ_a) (hB₀ : 0 < B₀₀) (hL₀ : 0 < L₀₀)
    (hs : 0 < zkbpScale (ambipolarTimescale L₀₀ χ_a B₀₀) t) :
    zkbpField χ_a B₀₀ L₀₀ x t =
      TauCeti.PDE.barenblattProfile (E := ℝ) 3 (B₀₀ * L₀₀ / √12)
        ((1 / 3) * χ_a * (t + ambipolarTimescale L₀₀ χ_a B₀₀ / 4)) x := by
  set t₀ := ambipolarTimescale L₀₀ χ_a B₀₀
  set s := zkbpScale t₀ t
  set τ := (1 / 3 : ℝ) * χ_a * (t + t₀ / 4)
  set A := B₀₀ * L₀₀ / √12
  have ht₀ : t₀ = L₀₀ ^ 2 / (χ_a * B₀₀ ^ 2) := ambipolarTimescale_def L₀₀ χ_a B₀₀
  have hτ_eq : τ = (L₀₀ ^ 2 / (12 * B₀₀ ^ 2)) * s := by
    dsimp only [τ, s]
    rw [zkbpScale_def, ht₀]; field_simp [hχ.ne', hB₀.ne', hL₀.ne']; ring
  have hτ_pos : 0 < τ := by rw [hτ_eq]; positivity
  have hden : ((1 : ℕ) : ℝ) * (3 - 1) + 2 ≠ 0 := by norm_num
  have hα : TauCeti.PDE.porousMediumAlpha 1 3 = 1 / 4 := by
    rw [TauCeti.PDE.porousMediumAlpha_of_ne_zero hden]; norm_num
  have hβ : TauCeti.PDE.porousMediumBeta 1 3 = 1 / 4 := by
    rw [TauCeti.PDE.porousMediumBeta_of_ne_zero hden]; norm_num
  have hκ : TauCeti.PDE.porousMediumKappa 1 3 = 1 / 12 := by
    rw [TauCeti.PDE.porousMediumKappa_of_ne_zero (by norm_num) hden]; norm_num
  rw [TauCeti.PDE.barenblattProfile_of_pos 3 A hτ_pos x, Module.finrank_self ℝ, hα, hβ, hκ,
    Real.norm_eq_abs, sq_abs, zkbpField_def, max_comm,
    show -(2 * (1 / 4 : ℝ)) = -(1 / 2 : ℝ) by norm_num,
    show (1 / ((3 : ℝ) - 1)) = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
  have hcore := zkbp_bridge_core (k := 12) (by norm_num) hB₀ hL₀ hs (x := x)
  dsimp only at hcore
  rw [← hτ_eq] at hcore
  exact hcore

/-- The ZKBP field solves the 1D purely ambipolar PDE `IsAmbipolarOhmicSol 0 χ_a` on
`{p | 0 < zkbpScale t₀ p.2 ∧ |p.1| < L₀₀ * zkbpScale t₀ p.2 ^ (1 / 4)}`. -/
theorem zkbpField_isAmbipolarOhmicSol {χ_a B₀₀ L₀₀ : ℝ}
    (hχ : χ_a ≠ 0) (hB₀ : B₀₀ ≠ 0) (hL₀ : 0 < L₀₀) :
    let t₀ := ambipolarTimescale L₀₀ χ_a B₀₀
    IsAmbipolarOhmicSol 0 χ_a (zkbpField χ_a B₀₀ L₀₀)
      {p : ℝ × ℝ | 0 < zkbpScale t₀ p.2 ∧ |p.1| < L₀₀ * zkbpScale t₀ p.2 ^ (1 / 4 : ℝ)} := by
  intro t₀
  let Bcal : ℝ → ℝ := fun u ↦ B₀₀ * tauSelfSimilar 1 1 0 (u / t₀) ^ alphaExponent 1 1
  let Lcal : ℝ → ℝ := fun u ↦ L₀₀ * tauSelfSimilar 1 1 0 (u / t₀) ^ gammaExponent 1 1
  let U : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | 0 < zkbpScale t₀ p.2 ∧ |p.1| < L₀₀ * zkbpScale t₀ p.2 ^ (1 / 4 : ℝ)}
  have hss : IsAmbipolarOhmicSol 0 χ_a
      (selfSimilarField Bcal Lcal (fun ξ ↦ symmetricMode0 (√1 * ξ))) U := by
    refine stretched_powerLaw_isAmbipolarOhmicSol (H := 1) (K := 1) (t₀₀ := 0) (S := Ioo (-1) 1)
      hχ hB₀ hL₀ one_pos (by norm_num) ?_ ?_
    · simpa using symmetricMode0_solves_stretchedODE
    · intro x t hxU
      have hτ : 0 < tauSelfSimilar 1 1 0 (t / t₀) := by
        simpa [← zkbpScale_eq_tauSelfSimilar] using hxU.1
      refine ⟨hτ, ?_⟩
      have hLpos : 0 < L₀₀ * tauSelfSimilar 1 1 0 (t / t₀) ^ gammaExponent 1 1 :=
        mul_pos hL₀ (Real.rpow_pos_of_pos hτ _)
      have hx' : |x| < L₀₀ * tauSelfSimilar 1 1 0 (t / t₀) ^ gammaExponent 1 1 := by
        simpa [← zkbpScale_eq_tauSelfSimilar, zkbp_gammaExponent] using hxU.2
      rw [Real.sqrt_one, one_mul]
      exact abs_lt.mp (by rw [abs_div, abs_of_pos hLpos]; exact (div_lt_one hLpos).mpr hx')
  have hcont_scale : Continuous (fun u : ℝ ↦ zkbpScale t₀ u) := by
    have h : zkbpScale t₀ = fun u ↦ 1 + 4 * u / t₀ := funext (zkbpScale_def t₀)
    rw [h]; exact continuous_const.add ((continuous_const.mul continuous_id).div_const t₀)
  refine isAmbipolarOhmicSol_congr_timeSet (isOpen_lt continuous_const hcont_scale)
    (fun _ _ hxU ↦ hxU.1) (fun x t ht ↦ ?_) hss
  have hfun : (fun ξ ↦ symmetricMode0 (√1 * ξ)) = symmetricMode0 := by ext ξ; simp
  rw [hfun]; exact (zkbpField_eq_selfSimilar ht).symm

/-- Exact total magnetic flux conservation of `zkbpField`:
`∫_{-L(t)}^{L(t)} zkbpField(x, t) dx = (π / 2) * B₀₀ * L₀₀`. -/
theorem zkbpField_totalFlux_eq {χ_a B₀₀ L₀₀ t : ℝ} (hL₀ : 0 < L₀₀)
    (hs : 0 < zkbpScale (ambipolarTimescale L₀₀ χ_a B₀₀) t) :
    let t₀ := ambipolarTimescale L₀₀ χ_a B₀₀
    let L := L₀₀ * zkbpScale t₀ t ^ (1 / 4 : ℝ)
    ∫ x in (-L)..L, zkbpField χ_a B₀₀ L₀₀ x t = π / 2 * B₀₀ * L₀₀ := by
  intro t₀ L
  let Bcal : ℝ → ℝ := fun u ↦ B₀₀ * tauSelfSimilar 1 1 0 (u / t₀) ^ alphaExponent 1 1
  let Lcal : ℝ → ℝ := fun u ↦ L₀₀ * tauSelfSimilar 1 1 0 (u / t₀) ^ gammaExponent 1 1
  have hτ : 0 < tauSelfSimilar 1 1 0 (t / t₀) := by
    simpa [← zkbpScale_eq_tauSelfSimilar] using hs
  have hlobe := selfSimilar_lobeFlux_const (B₀₀ := B₀₀) (L₀₀ := L₀₀) (H := 1) (K := 1)
    (t₀₀ := 0) (t := t / t₀) (ξ₁ := -1) (ξ₂ := 1) hτ hL₀ one_pos (by norm_num) symmetricMode0
    (Or.inl (by norm_num))
  have hcongr : ∫ x in (-L)..L, zkbpField χ_a B₀₀ L₀₀ x t =
      ∫ x in (-L)..L, selfSimilarField (fun s ↦ B₀₀ * tauSelfSimilar 1 1 0 s ^ alphaExponent 1 1)
        (fun s ↦ L₀₀ * tauSelfSimilar 1 1 0 s ^ gammaExponent 1 1) symmetricMode0 x (t / t₀) :=
    intervalIntegral.integral_congr fun x _ ↦ by
      rw [zkbpField_eq_selfSimilar hs, selfSimilarField_def, selfSimilarField_def]
  have hL_eq : L = 1 * L₀₀ * tauSelfSimilar 1 1 0 (t / t₀) ^ gammaExponent 1 1 := by
    dsimp only [L]; rw [zkbpScale_eq_tauSelfSimilar, zkbp_gammaExponent, one_mul]
  have hnL_eq : -L = (-1) * L₀₀ * tauSelfSimilar 1 1 0 (t / t₀) ^ gammaExponent 1 1 := by
    rw [hL_eq]; ring
  rw [hcongr, hnL_eq, hL_eq, hlobe, integral_symmetricMode0]; ring

/-- Exact unsigned magnetic flux conservation of `zkbpField` for `0 ≤ B₀₀`. -/
theorem zkbpField_unsignedFlux_eq {χ_a B₀₀ L₀₀ t : ℝ} (hB₀ : 0 ≤ B₀₀) (hL₀ : 0 < L₀₀)
    (hs : 0 < zkbpScale (ambipolarTimescale L₀₀ χ_a B₀₀) t) :
    let t₀ := ambipolarTimescale L₀₀ χ_a B₀₀
    let L := L₀₀ * zkbpScale t₀ t ^ (1 / 4 : ℝ)
    ∫ x in (-L)..L, |zkbpField χ_a B₀₀ L₀₀ x t| = π / 2 * B₀₀ * L₀₀ := by
  intro t₀ L
  rw [intervalIntegral.integral_congr fun x _ ↦ abs_of_nonneg (zkbpField_nonneg hB₀ hs.le)]
  exact zkbpField_totalFlux_eq hL₀ hs

/-- Vanishing outer-front diffusive flux of `zkbpField` as `x → L(t)⁻`. -/
theorem zkbpField_tendsto_outerFlux {χ_a B₀₀ L₀₀ t : ℝ} (hL₀ : 0 < L₀₀)
    (hs : 0 < zkbpScale (ambipolarTimescale L₀₀ χ_a B₀₀) t) :
    let t₀ := ambipolarTimescale L₀₀ χ_a B₀₀
    let L := L₀₀ * zkbpScale t₀ t ^ (1 / 4 : ℝ)
    Tendsto (fun x ↦ diffusiveFlux 0 χ_a (zkbpField χ_a B₀₀ L₀₀) x t) (𝓝[<] L) (𝓝 0) := by
  intro t₀ L
  let Bcal : ℝ → ℝ := fun u ↦ B₀₀ * tauSelfSimilar 1 1 0 (u / t₀) ^ alphaExponent 1 1
  let Lcal : ℝ → ℝ := fun u ↦ L₀₀ * tauSelfSimilar 1 1 0 (u / t₀) ^ gammaExponent 1 1
  have hL_eq : Lcal t = L := by
    dsimp only [Lcal, L]; rw [zkbpScale_eq_tauSelfSimilar, zkbp_gammaExponent]
  have hLpos : 0 < Lcal t := by rw [hL_eq]; exact mul_pos hL₀ (Real.rpow_pos_of_pos hs _)
  have heq : (fun x ↦ diffusiveFlux 0 χ_a (zkbpField χ_a B₀₀ L₀₀) x t) =
      fun x ↦ (-(χ_a * (Bcal t ^ 3 / Lcal t))) *
        (symmetricMode0 (x / Lcal t) ^ 2 * deriv symmetricMode0 (x / Lcal t)) := by
    ext x
    have hpt : ∀ y, zkbpField χ_a B₀₀ L₀₀ y t = selfSimilarField Bcal Lcal symmetricMode0 y t :=
      fun y ↦ zkbpField_eq_selfSimilar hs
    have hfun : (fun y ↦ zkbpField χ_a B₀₀ L₀₀ y t) =
        fun y ↦ selfSimilarField Bcal Lcal symmetricMode0 y t := funext hpt
    rw [diffusiveFlux_pure, hfun, hpt x, ← diffusiveFlux_pure, selfSimilar_diffusiveFlux_eq hLpos,
      selfSimilarFluxProfile_def]
    ring
  have harg : Tendsto (fun x ↦ x / Lcal t) (𝓝[<] L) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun x : ℝ ↦ x / Lcal t) (𝓝 L) (𝓝 (L / Lcal t)) :=
        (continuousAt_id.div_const (Lcal t)).tendsto
      have hdiv : L / Lcal t = 1 := by rw [hL_eq, div_self (hL_eq ▸ hLpos).ne']
      rw [hdiv] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change x < L at hx; change x / Lcal t < 1
      rw [← hL_eq] at hx
      exact (div_lt_one hLpos).mpr hx
  rw [heq]
  simpa using (tendsto_const_nhds (x := -(χ_a * (Bcal t ^ 3 / Lcal t)))).mul
    (tendsto_symmetricMode0_flux_one.comp harg)

/-! ### First antisymmetric harmonic and Zel'dovich--Barenblatt dipole (Eqs. 31, 46--48) -/

/-- One-parameter family of first antisymmetric stretched-coordinate profiles,
odd-extended via `Real.signedCbrt`:
`f_C(ξ̂) = Real.signedCbrt ξ̂ * √(max 0 (C - (3 / 2) * |ξ̂|^(4 / 3)))`. -/
def antisymmetricFamily (C ξ : ℝ) : ℝ :=
  Real.signedCbrt ξ * √(max 0 (C - (3 / 2) * (|ξ| ^ (4 / 3 : ℝ))))

theorem antisymmetricFamily_def (C ξ : ℝ) :
    antisymmetricFamily C ξ =
      Real.signedCbrt ξ * √(max 0 (C - (3 / 2) * (|ξ| ^ (4 / 3 : ℝ)))) := by rfl

@[simp]
theorem antisymmetricFamily_neg (C ξ : ℝ) :
    antisymmetricFamily C (-ξ) = -antisymmetricFamily C ξ := by
  rw [antisymmetricFamily_def, antisymmetricFamily_def, Real.signedCbrt_neg, abs_neg]; ring

@[simp]
theorem antisymmetricFamily_zero (C : ℝ) : antisymmetricFamily C 0 = 0 := by
  rw [antisymmetricFamily_def, Real.signedCbrt_zero, zero_mul]

theorem antisymmetricFamily_endpoint {C : ℝ} (hC : 0 ≤ C) :
    antisymmetricFamily C ((2 * C / 3) ^ (3 / 4 : ℝ)) = 0 := by
  set R := (2 * C / 3) ^ (3 / 4 : ℝ)
  have hpow : R ^ (4 / 3 : ℝ) = 2 * C / 3 := by
    dsimp only [R]; rw [← Real.rpow_mul (by positivity)]; norm_num
  rw [antisymmetricFamily_def, abs_of_nonneg (Real.rpow_nonneg (by positivity) _), hpow]
  norm_num

private lemma antisymmetricFamily_factor_pos {C ξ : ℝ} (hC : 0 < C)
    (hξ : ξ ∈ Ioo 0 ((2 * C / 3) ^ (3 / 4 : ℝ))) :
    0 < C - (3 / 2) * ξ ^ (4 / 3 : ℝ) := by
  have hpow := Real.rpow_lt_rpow hξ.1.le hξ.2 (by norm_num : (0 : ℝ) < 4 / 3)
  have hR : ((2 * C / 3) ^ (3 / 4 : ℝ)) ^ (4 / 3 : ℝ) = 2 * C / 3 := by
    rw [← Real.rpow_mul (by positivity)]; norm_num
  linarith [hpow, hR]

private lemma hasDerivAt_antisymmetricFamily_of_mem {C ξ : ℝ} (hC : 0 < C)
    (hξ : ξ ∈ Ioo 0 ((2 * C / 3) ^ (3 / 4 : ℝ))) :
    let g := C - (3 / 2) * ξ ^ (4 / 3 : ℝ)
    HasDerivAt (antisymmetricFamily C)
      ((C / 3 - (3 / 2) * ξ ^ (4 / 3 : ℝ)) * ξ ^ (-(2 / 3 : ℝ)) / √g) ξ := by
  intro g
  have hpos_x : 0 < ξ := hξ.1
  have hg_pos : 0 < g := antisymmetricFamily_factor_pos hC hξ
  have hx13 : HasDerivAt (fun u : ℝ ↦ u ^ (1 / 3 : ℝ))
      ((1 / 3 : ℝ) * ξ ^ (-(2 / 3 : ℝ))) ξ :=
    (Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl hpos_x.ne')).congr_deriv (by
      rw [show (1 / 3 : ℝ) - 1 = -(2 / 3 : ℝ) by norm_num])
  have hg_der : HasDerivAt (fun u : ℝ ↦ C - (3 / 2) * u ^ (4 / 3 : ℝ))
      (-2 * ξ ^ (1 / 3 : ℝ)) ξ := by
    have hx43 : HasDerivAt (fun u : ℝ ↦ u ^ (4 / 3 : ℝ))
        ((4 / 3 : ℝ) * ξ ^ (1 / 3 : ℝ)) ξ :=
      (Real.hasDerivAt_rpow_const (p := (4 / 3 : ℝ)) (Or.inl hpos_x.ne')).congr_deriv (by
        rw [show (4 / 3 : ℝ) - 1 = (1 / 3 : ℝ) by norm_num])
    exact ((hx43.const_mul (3 / 2 : ℝ)).const_sub C).congr_deriv (by ring)
  have hsqrt_der : HasDerivAt (fun u : ℝ ↦ √(C - (3 / 2) * u ^ (4 / 3 : ℝ)))
      (-ξ ^ (1 / 3 : ℝ) / √g) ξ :=
    (hg_der.sqrt hg_pos.ne').congr_deriv (by ring)
  have hprod : HasDerivAt (fun u : ℝ ↦ u ^ (1 / 3 : ℝ) * √(C - (3 / 2) * u ^ (4 / 3 : ℝ)))
      ((C / 3 - (3 / 2) * ξ ^ (4 / 3 : ℝ)) * ξ ^ (-(2 / 3 : ℝ)) / √g) ξ := by
    refine (hx13.mul hsqrt_der).congr_deriv ?_
    have hpow_mul : ξ ^ (-(2 / 3 : ℝ)) * ξ ^ (4 / 3 : ℝ) = ξ ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hpos_x]; norm_num
    have hpow_13 : ξ ^ (1 / 3 : ℝ) * ξ ^ (1 / 3 : ℝ) = ξ ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hpos_x]; norm_num
    have hsqrt_ne : √g ≠ 0 := (Real.sqrt_pos.mpr hg_pos).ne'
    calc
      (1 / 3 : ℝ) * ξ ^ (-(2 / 3 : ℝ)) * √g + ξ ^ (1 / 3 : ℝ) * (-ξ ^ (1 / 3 : ℝ) / √g)
        = ((1 / 3 : ℝ) * ξ ^ (-(2 / 3 : ℝ)) * √g ^ 2 - (ξ ^ (1 / 3 : ℝ) * ξ ^ (1 / 3 : ℝ))) /
            √g := by field_simp [hsqrt_ne]; ring
      _ = ((1 / 3 : ℝ) * g - ξ ^ (4 / 3 : ℝ)) * ξ ^ (-(2 / 3 : ℝ)) / √g := by
            rw [Real.sq_sqrt hg_pos.le, hpow_13, ← hpow_mul]; ring
      _ = (C / 3 - (3 / 2) * ξ ^ (4 / 3 : ℝ)) * ξ ^ (-(2 / 3 : ℝ)) / √g := by
            dsimp only [g]; ring
  have hev : (fun u : ℝ ↦ u ^ (1 / 3 : ℝ) * √(C - (3 / 2) * u ^ (4 / 3 : ℝ))) =ᶠ[𝓝 ξ]
      antisymmetricFamily C := by
    filter_upwards [isOpen_Ioo.mem_nhds hξ] with u hu
    rw [antisymmetricFamily_def, Real.signedCbrt_of_nonneg hu.1.le, abs_of_pos hu.1,
      max_eq_right (antisymmetricFamily_factor_pos hC hu).le]
  exact hprod.congr_of_eventuallyEq hev.symm

/-- Exact dimensionless flux factorization for `antisymmetricFamily C` on
`Ioo 0 ((2 * C / 3) ^ (3 / 4 : ℝ))`. -/
theorem antisymmetricFamily_flux_eq_of_mem {C ξ : ℝ} (hC : 0 < C)
    (hξ : ξ ∈ Ioo 0 ((2 * C / 3) ^ (3 / 4 : ℝ))) :
    antisymmetricFamily C ξ ^ 2 * deriv (antisymmetricFamily C) ξ =
      (C / 3 - (3 / 2) * ξ ^ (4 / 3 : ℝ)) * √(C - (3 / 2) * ξ ^ (4 / 3 : ℝ)) := by
  have hpos_x : 0 < ξ := hξ.1
  have hg_pos : 0 < C - (3 / 2) * ξ ^ (4 / 3 : ℝ) := antisymmetricFamily_factor_pos hC hξ
  have hf_val : antisymmetricFamily C ξ = ξ ^ (1 / 3 : ℝ) * √(C - (3 / 2) * ξ ^ (4 / 3 : ℝ)) := by
    rw [antisymmetricFamily_def, Real.signedCbrt_of_nonneg hpos_x.le, abs_of_pos hpos_x,
      max_eq_right hg_pos.le]
  have hpow : (ξ ^ (1 / 3 : ℝ)) ^ 2 * ξ ^ (-(2 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_natCast (ξ ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hpos_x.le,
      ← Real.rpow_add hpos_x]
    norm_num
  have hsqrt_ne : √(C - (3 / 2) * ξ ^ (4 / 3 : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hg_pos).ne'
  have hdiv : (C - (3 / 2) * ξ ^ (4 / 3 : ℝ)) / √(C - (3 / 2) * ξ ^ (4 / 3 : ℝ)) =
      √(C - (3 / 2) * ξ ^ (4 / 3 : ℝ)) := by
    conv_lhs => lhs; rw [← Real.sq_sqrt hg_pos.le]
    field_simp [hsqrt_ne]
  rw [hf_val, (hasDerivAt_antisymmetricFamily_of_mem hC hξ).deriv, mul_pow,
    Real.sq_sqrt hg_pos.le]
  calc
    (ξ ^ (1 / 3 : ℝ)) ^ 2 * (C - (3 / 2) * ξ ^ (4 / 3 : ℝ)) *
        ((C / 3 - (3 / 2) * ξ ^ (4 / 3 : ℝ)) * ξ ^ (-(2 / 3 : ℝ)) /
          √(C - (3 / 2) * ξ ^ (4 / 3 : ℝ)))
      = ((ξ ^ (1 / 3 : ℝ)) ^ 2 * ξ ^ (-(2 / 3 : ℝ))) *
          ((C / 3 - (3 / 2) * ξ ^ (4 / 3 : ℝ)) *
            ((C - (3 / 2) * ξ ^ (4 / 3 : ℝ)) / √(C - (3 / 2) * ξ ^ (4 / 3 : ℝ)))) := by ring
    _ = (C / 3 - (3 / 2) * ξ ^ (4 / 3 : ℝ)) * √(C - (3 / 2) * ξ ^ (4 / 3 : ℝ)) := by
          rw [hpow, one_mul, hdiv]

/-- `antisymmetricFamily C` solves `SatisfiesStretchedODE 2` on the positive lobe
`Ioo 0 ((2 * C / 3) ^ (3 / 4 : ℝ))` for `0 < C`. -/
theorem antisymmetricFamily_solves_stretchedODE_pos {C : ℝ} (hC : 0 < C) :
    SatisfiesStretchedODE 2 (antisymmetricFamily C) (Ioo 0 ((2 * C / 3) ^ (3 / 4 : ℝ))) := by
  rw [satisfiesStretchedODE_iff]
  intro y hy
  have hpos_y : 0 < y := hy.1
  have hg_pos : 0 < C - (3 / 2) * y ^ (4 / 3 : ℝ) := antisymmetricFamily_factor_pos hC hy
  have hf := hasDerivAt_antisymmetricFamily_of_mem hC hy
  have hflux_ev : (fun u ↦ antisymmetricFamily C u ^ 2 * deriv (antisymmetricFamily C) u) =ᶠ[𝓝 y]
      fun u ↦ (C / 3 - (3 / 2) * u ^ (4 / 3 : ℝ)) * √(C - (3 / 2) * u ^ (4 / 3 : ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with u hu
    exact antisymmetricFamily_flux_eq_of_mem hC hu
  have hu43 : HasDerivAt (fun u : ℝ ↦ u ^ (4 / 3 : ℝ)) ((4 / 3 : ℝ) * y ^ (1 / 3 : ℝ)) y :=
    (Real.hasDerivAt_rpow_const (p := (4 / 3 : ℝ)) (Or.inl hpos_y.ne')).congr_deriv (by
      rw [show (4 / 3 : ℝ) - 1 = (1 / 3 : ℝ) by norm_num])
  have h1 : HasDerivAt (fun u : ℝ ↦ C / 3 - (3 / 2) * u ^ (4 / 3 : ℝ))
      (-2 * y ^ (1 / 3 : ℝ)) y :=
    ((hu43.const_mul (3 / 2 : ℝ)).const_sub (C / 3)).congr_deriv (by ring)
  have hg_der : HasDerivAt (fun u : ℝ ↦ C - (3 / 2) * u ^ (4 / 3 : ℝ))
      (-2 * y ^ (1 / 3 : ℝ)) y :=
    ((hu43.const_mul (3 / 2 : ℝ)).const_sub C).congr_deriv (by ring)
  have h2 : HasDerivAt (fun u : ℝ ↦ √(C - (3 / 2) * u ^ (4 / 3 : ℝ)))
      (-y ^ (1 / 3 : ℝ) / √(C - (3 / 2) * y ^ (4 / 3 : ℝ))) y :=
    (hg_der.sqrt hg_pos.ne').congr_deriv (by ring)
  have hprod : HasDerivAt
      (fun u ↦ (C / 3 - (3 / 2) * u ^ (4 / 3 : ℝ)) * √(C - (3 / 2) * u ^ (4 / 3 : ℝ)))
      (-2 * y ^ (1 / 3 : ℝ) * √(C - (3 / 2) * y ^ (4 / 3 : ℝ)) +
        (C / 3 - (3 / 2) * y ^ (4 / 3 : ℝ)) *
          (-y ^ (1 / 3 : ℝ) / √(C - (3 / 2) * y ^ (4 / 3 : ℝ)))) y :=
    h1.mul h2
  refine ⟨_, _, hf, hprod.congr_of_eventuallyEq hflux_ev, ?_⟩
  have hf_val : antisymmetricFamily C y =
      y ^ (1 / 3 : ℝ) * √(C - (3 / 2) * y ^ (4 / 3 : ℝ)) := by
    rw [antisymmetricFamily_def, Real.signedCbrt_of_nonneg hpos_y.le, abs_of_pos hpos_y,
      max_eq_right hg_pos.le]
  have hy_pow : y * y ^ (-(2 / 3 : ℝ)) = y ^ (1 / 3 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one y]
    rw [← Real.rpow_add hpos_y]; norm_num
  rw [hf_val]
  calc
    2 * (y ^ (1 / 3 : ℝ) * √(C - (3 / 2) * y ^ (4 / 3 : ℝ))) +
        1 * y * ((C / 3 - (3 / 2) * y ^ (4 / 3 : ℝ)) * y ^ (-(2 / 3 : ℝ)) /
          √(C - (3 / 2) * y ^ (4 / 3 : ℝ))) +
        (-2 * y ^ (1 / 3 : ℝ) * √(C - (3 / 2) * y ^ (4 / 3 : ℝ)) +
          (C / 3 - (3 / 2) * y ^ (4 / 3 : ℝ)) *
            (-y ^ (1 / 3 : ℝ) / √(C - (3 / 2) * y ^ (4 / 3 : ℝ))))
      = ((C / 3 - (3 / 2) * y ^ (4 / 3 : ℝ)) * (y * y ^ (-(2 / 3 : ℝ))) -
          (C / 3 - (3 / 2) * y ^ (4 / 3 : ℝ)) * y ^ (1 / 3 : ℝ)) /
            √(C - (3 / 2) * y ^ (4 / 3 : ℝ)) := by ring
    _ = 0 := by rw [hy_pow, sub_self, zero_div]

/-- `antisymmetricFamily C` solves `SatisfiesStretchedODE 2` on the negative lobe
`Ioo (-((2 * C / 3) ^ (3 / 4 : ℝ))) 0` for `0 < C` by odd symmetry. -/
theorem antisymmetricFamily_solves_stretchedODE_neg {C : ℝ} (hC : 0 < C) :
    SatisfiesStretchedODE 2 (antisymmetricFamily C)
      (Ioo (-((2 * C / 3) ^ (3 / 4 : ℝ))) 0) := by
  have hpre : Ioo (-((2 * C / 3) ^ (3 / 4 : ℝ))) 0 =
      Neg.neg ⁻¹' Ioo 0 ((2 * C / 3) ^ (3 / 4 : ℝ)) := by
    ext y; simp only [mem_Ioo, mem_preimage]; constructor <;> intro h <;> constructor <;> linarith
  rw [hpre]
  exact satisfiesStretchedODE_neg_of_odd (antisymmetricFamily_neg C)
    (antisymmetricFamily_solves_stretchedODE_pos hC)

/-- Central dimensionless flux limit `f_C^2 f_C' → C^(3/2) / 3` as `ξ → 0⁺` for `0 < C`. -/
theorem tendsto_antisymmetricFamily_central_flux {C : ℝ} (hC : 0 < C) :
    Tendsto (fun ξ ↦ antisymmetricFamily C ξ ^ 2 * deriv (antisymmetricFamily C) ξ)
      (𝓝[>] 0) (𝓝 (C ^ (3 / 2 : ℝ) / 3)) := by
  have hev : (fun ξ ↦ antisymmetricFamily C ξ ^ 2 * deriv (antisymmetricFamily C) ξ) =ᶠ[𝓝[>] 0]
      fun ξ ↦ (C / 3 - (3 / 2) * ξ ^ (4 / 3 : ℝ)) * √(C - (3 / 2) * ξ ^ (4 / 3 : ℝ)) := by
    filter_upwards [Ioo_mem_nhdsGT (Real.rpow_pos_of_pos (by positivity : 0 < 2 * C / 3) _)]
      with ξ hξ
    exact antisymmetricFamily_flux_eq_of_mem hC hξ
  rw [tendsto_congr' hev]
  have hpow0 : Tendsto (fun ξ : ℝ ↦ ξ ^ (4 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hev_abs : (fun ξ : ℝ ↦ ξ ^ (4 / 3 : ℝ)) =ᶠ[𝓝[>] 0] fun ξ ↦ |ξ| ^ (4 / 3 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with ξ (hξ : 0 < ξ); rw [abs_of_pos hξ]
    rw [tendsto_congr' hev_abs]
    simpa using ((continuousAt_id.abs.rpow_const (Or.inr (by norm_num))).tendsto.mono_left
      nhdsWithin_le_nhds :
      Tendsto (fun ξ : ℝ ↦ |ξ| ^ (4 / 3 : ℝ)) (𝓝[>] 0) (𝓝 (|(0 : ℝ)| ^ (4 / 3 : ℝ))))
  have h1 : Tendsto (fun ξ : ℝ ↦ C / 3 - (3 / 2) * ξ ^ (4 / 3 : ℝ)) (𝓝[>] 0) (𝓝 (C / 3)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow0)
  have h2 : Tendsto (fun ξ : ℝ ↦ √(C - (3 / 2) * ξ ^ (4 / 3 : ℝ))) (𝓝[>] 0) (𝓝 √C) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      (by simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow0))
  have hlim : (C / 3) * √C = C ^ (3 / 2 : ℝ) / 3 := by
    rw [Real.sqrt_eq_rpow, show C / 3 * C ^ (1 / 2 : ℝ) = (C ^ (1 : ℝ) * C ^ (1 / 2 : ℝ)) / 3
      by rw [Real.rpow_one]; ring, ← Real.rpow_add hC]
    norm_num
  simpa [hlim] using h1.mul h2

/-- Outer-front vanishing flux limit `f_C^2 f_C' → 0` as `ξ → ((2 * C / 3)^(3/4))⁻`
for `0 < C`. -/
theorem tendsto_antisymmetricFamily_outer_flux {C : ℝ} (hC : 0 < C) :
    Tendsto (fun ξ ↦ antisymmetricFamily C ξ ^ 2 * deriv (antisymmetricFamily C) ξ)
      (𝓝[<] ((2 * C / 3) ^ (3 / 4 : ℝ))) (𝓝 0) := by
  set R := (2 * C / 3) ^ (3 / 4 : ℝ)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have hev : (fun ξ ↦ antisymmetricFamily C ξ ^ 2 * deriv (antisymmetricFamily C) ξ) =ᶠ[𝓝[<] R]
      fun ξ ↦ (C / 3 - (3 / 2) * ξ ^ (4 / 3 : ℝ)) * √(C - (3 / 2) * ξ ^ (4 / 3 : ℝ)) := by
    filter_upwards [Ioo_mem_nhdsLT hR_pos] with ξ hξ
    exact antisymmetricFamily_flux_eq_of_mem hC hξ
  rw [tendsto_congr' hev]
  have hRpow : R ^ (4 / 3 : ℝ) = 2 * C / 3 := by
    dsimp only [R]; rw [← Real.rpow_mul (by positivity)]; norm_num
  have hpow : ContinuousAt (fun ξ : ℝ ↦ ξ ^ (4 / 3 : ℝ)) R :=
    continuousAt_id.rpow_const (Or.inl hR_pos.ne')
  have hprod_cont : ContinuousAt
      (fun ξ : ℝ ↦ (C / 3 - (3 / 2) * ξ ^ (4 / 3 : ℝ)) * √(C - (3 / 2) * ξ ^ (4 / 3 : ℝ))) R :=
    (continuousAt_const.sub (continuousAt_const.mul hpow)).mul
      (Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.sub (continuousAt_const.mul hpow)))
  have hlim : (C / 3 - (3 / 2) * R ^ (4 / 3 : ℝ)) * √(C - (3 / 2) * R ^ (4 / 3 : ℝ)) = 0 := by
    rw [hRpow]; norm_num
  simpa [hlim] using (hprod_cont.tendsto.mono_left nhdsWithin_le_nhds)

/-- Uniqueness of `C = 3^(2/3)` from the central flux condition `C^(3/2) / 3 = 1`. -/
theorem antisymmetricFamily_norm_param_iff {C : ℝ} (hC : 0 < C) :
    C ^ (3 / 2 : ℝ) / 3 = 1 ↔ C = (3 : ℝ) ^ (2 / 3 : ℝ) := by
  constructor
  · intro h
    calc
      C = (C ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_mul hC.le]; norm_num
      _ = (3 : ℝ) ^ (2 / 3 : ℝ) := by rw [show C ^ (3 / 2 : ℝ) = 3 by linarith]
  · intro h; subst h; rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num

/-- First antisymmetric harmonic (dipole profile) normalized by `f^2 f' → 1` at `0⁺`,
odd-extended via `Real.signedCbrt`:
`f₁(ξ̂) = Real.signedCbrt (3 * ξ̂) * √(max 0 (1 - (3^(1/3) / 2) * |ξ̂|^(4/3)))`. -/
def antisymmetricMode1 (ξ : ℝ) : ℝ :=
  Real.signedCbrt (3 * ξ) * √(max 0 (1 - (3 ^ (1 / 3 : ℝ) / 2) * (|ξ| ^ (4 / 3 : ℝ))))

theorem antisymmetricMode1_def (ξ : ℝ) :
    antisymmetricMode1 ξ =
      Real.signedCbrt (3 * ξ) * √(max 0 (1 - (3 ^ (1 / 3 : ℝ) / 2) * (|ξ| ^ (4 / 3 : ℝ)))) := by
  rfl

/-- Exact identification `antisymmetricMode1 = antisymmetricFamily (3^(2/3))`. -/
theorem antisymmetricMode1_eq_antisymmetricFamily :
    antisymmetricMode1 = antisymmetricFamily ((3 : ℝ) ^ (2 / 3 : ℝ)) := by
  ext ξ
  have h3_13 : (0 : ℝ) ≤ (3 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have hsq : ((3 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (3 : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]; norm_num
  have hmul : (3 : ℝ) ^ (2 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ) = 3 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; norm_num
  have hcbrt : Real.signedCbrt (3 * ξ) = (3 : ℝ) ^ (1 / 3 : ℝ) * Real.signedCbrt ξ := by
    rw [Real.signedCbrt_mul, Real.signedCbrt_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  have hrad : (3 : ℝ) ^ (1 / 3 : ℝ) * √(max 0 (1 - (3 ^ (1 / 3 : ℝ) / 2) * |ξ| ^ (4 / 3 : ℝ))) =
      √(max 0 ((3 : ℝ) ^ (2 / 3 : ℝ) - (3 / 2) * |ξ| ^ (4 / 3 : ℝ))) := by
    calc
      (3 : ℝ) ^ (1 / 3 : ℝ) * √(max 0 (1 - (3 ^ (1 / 3 : ℝ) / 2) * |ξ| ^ (4 / 3 : ℝ)))
        = √(((3 : ℝ) ^ (1 / 3 : ℝ)) ^ 2) *
            √(max 0 (1 - (3 ^ (1 / 3 : ℝ) / 2) * |ξ| ^ (4 / 3 : ℝ))) := by rw [Real.sqrt_sq h3_13]
      _ = √((3 : ℝ) ^ (2 / 3 : ℝ) * max 0 (1 - (3 ^ (1 / 3 : ℝ) / 2) * |ξ| ^ (4 / 3 : ℝ))) := by
            rw [← Real.sqrt_mul (sq_nonneg _), hsq]
      _ = √(max 0 ((3 : ℝ) ^ (2 / 3 : ℝ) - (3 / 2) * |ξ| ^ (4 / 3 : ℝ))) := by
            have hcoeff : (3 : ℝ) ^ (2 / 3 : ℝ) * ((3 : ℝ) ^ (1 / 3 : ℝ) / 2) = 3 / 2 := by
              rw [← mul_div_assoc, hmul]
            rw [mul_max_of_nonneg _ _ (Real.rpow_nonneg (by norm_num) _), mul_zero, mul_sub,
              mul_one, ← mul_assoc, hcoeff]
  rw [antisymmetricMode1_def, antisymmetricFamily_def, hcbrt, mul_comm ((3 : ℝ) ^ (1 / 3 : ℝ)),
    mul_assoc, hrad]

@[simp]
theorem antisymmetricMode1_neg (ξ : ℝ) : antisymmetricMode1 (-ξ) = -antisymmetricMode1 ξ := by
  rw [antisymmetricMode1_eq_antisymmetricFamily, antisymmetricFamily_neg]

@[simp]
theorem antisymmetricMode1_zero : antisymmetricMode1 0 = 0 := by
  rw [antisymmetricMode1_eq_antisymmetricFamily, antisymmetricFamily_zero]

/-- Stretched-coordinate outer front of the dipole eigenmode `ξ̂_r = (8 / 3)^(1 / 4)`. -/
def dipoleEndpoint : ℝ := (8 / 3 : ℝ) ^ (1 / 4 : ℝ)

theorem dipoleEndpoint_def : dipoleEndpoint = (8 / 3 : ℝ) ^ (1 / 4 : ℝ) := by rfl

theorem dipoleEndpoint_pos : 0 < dipoleEndpoint := by rw [dipoleEndpoint_def]; positivity

theorem dipoleEndpoint_eq_family_endpoint :
    dipoleEndpoint = (2 * (3 : ℝ) ^ (2 / 3 : ℝ) / 3) ^ (3 / 4 : ℝ) := by
  have hp1 : dipoleEndpoint ^ (4 : ℕ) = 8 / 3 := by
    rw [dipoleEndpoint_def, ← Real.rpow_natCast ((8 / 3 : ℝ) ^ (1 / 4 : ℝ)) 4,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hp2 : ((2 * (3 : ℝ) ^ (2 / 3 : ℝ) / 3) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = 8 / 3 := by
    rw [← Real.rpow_natCast ((2 * (3 : ℝ) ^ (2 / 3 : ℝ) / 3) ^ (3 / 4 : ℝ)) 4,
      ← Real.rpow_mul (by positivity),
      show (3 / 4 : ℝ) * (4 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow,
      mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ (2 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  exact (pow_left_inj₀ dipoleEndpoint_pos.le (by positivity) (by norm_num : 4 ≠ 0)).mp
    (hp1.trans hp2.symm)

/-- Outer boundary condition `antisymmetricMode1 dipoleEndpoint = 0`. -/
@[simp]
theorem antisymmetricMode1_endpoint : antisymmetricMode1 dipoleEndpoint = 0 := by
  rw [antisymmetricMode1_eq_antisymmetricFamily, dipoleEndpoint_eq_family_endpoint]
  exact antisymmetricFamily_endpoint (by positivity)

/-- `antisymmetricMode1` solves `SatisfiesStretchedODE 2` on `Ioo 0 dipoleEndpoint`. -/
theorem antisymmetricMode1_solves_stretchedODE_pos :
    SatisfiesStretchedODE 2 antisymmetricMode1 (Ioo 0 dipoleEndpoint) := by
  rw [antisymmetricMode1_eq_antisymmetricFamily, dipoleEndpoint_eq_family_endpoint]
  exact antisymmetricFamily_solves_stretchedODE_pos (by positivity)

/-- `antisymmetricMode1` solves `SatisfiesStretchedODE 2` on `Ioo (-dipoleEndpoint) 0`. -/
theorem antisymmetricMode1_solves_stretchedODE_neg :
    SatisfiesStretchedODE 2 antisymmetricMode1 (Ioo (-dipoleEndpoint) 0) := by
  rw [antisymmetricMode1_eq_antisymmetricFamily, dipoleEndpoint_eq_family_endpoint]
  exact antisymmetricFamily_solves_stretchedODE_neg (by positivity)

/-- Central flux normalization `f₁^2 f₁' → 1` as `ξ → 0⁺`. -/
theorem tendsto_antisymmetricMode1_central_flux :
    Tendsto (fun ξ ↦ antisymmetricMode1 ξ ^ 2 * deriv antisymmetricMode1 ξ) (𝓝[>] 0) (𝓝 1) := by
  rw [antisymmetricMode1_eq_antisymmetricFamily]
  have h := tendsto_antisymmetricFamily_central_flux (C := (3 : ℝ) ^ (2 / 3 : ℝ)) (by positivity)
  rwa [(antisymmetricFamily_norm_param_iff (by positivity)).mpr rfl] at h

/-- Vanishing outer-front flux `f₁^2 f₁' → 0` as `ξ → dipoleEndpoint⁻`. -/
theorem tendsto_antisymmetricMode1_outer_flux :
    Tendsto (fun ξ ↦ antisymmetricMode1 ξ ^ 2 * deriv antisymmetricMode1 ξ)
      (𝓝[<] dipoleEndpoint) (𝓝 0) := by
  rw [antisymmetricMode1_eq_antisymmetricFamily, dipoleEndpoint_eq_family_endpoint]
  exact tendsto_antisymmetricFamily_outer_flux (by positivity)

/-- Dipole eigenmode length-scale coefficient `H = 2 √6 / 3` (`= ξ̂_r^2`). -/
def dipoleH : ℝ := 2 * √6 / 3

theorem dipoleH_def : dipoleH = 2 * √6 / 3 := by rfl

/-- Dipole eigenmode field-decay coefficient `K = 4 √6 / 3` (`= 2 H`). -/
def dipoleK : ℝ := 4 * √6 / 3

theorem dipoleK_def : dipoleK = 4 * √6 / 3 := by rfl

theorem dipoleH_pos : 0 < dipoleH := by rw [dipoleH_def]; positivity

theorem dipoleK_pos : 0 < dipoleK := by rw [dipoleK_def]; positivity

/-- Exact dipole parameter identity `dipoleEndpoint^2 = dipoleH`. -/
theorem dipoleEndpoint_sq : dipoleEndpoint ^ 2 = dipoleH := by
  have h1 : 0 < dipoleEndpoint ^ 2 := sq_pos_of_pos dipoleEndpoint_pos
  have h2 : 0 < dipoleH := dipoleH_pos
  have hp1 : (dipoleEndpoint ^ 2) ^ 2 = 8 / 3 := by
    rw [dipoleEndpoint_def, ← pow_mul, ← Real.rpow_natCast ((8 / 3 : ℝ) ^ (1 / 4 : ℝ)) 4,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hp2 : dipoleH ^ 2 = 8 / 3 := by
    rw [dipoleH_def]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith

/-- Identification `√dipoleH = dipoleEndpoint`. -/
theorem sqrt_dipoleH : √dipoleH = dipoleEndpoint := by
  rw [← dipoleEndpoint_sq, Real.sqrt_sq dipoleEndpoint_pos.le]

/-- Exact dipole eigenvalue `K̂ = K / H = 2`. -/
theorem dipoleK_div_dipoleH : dipoleK / dipoleH = 2 := by
  rw [dipoleK_def, dipoleH_def]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne']; ring

/-- Exact dipole decay exponent `α = -1 / 3`. -/
theorem dipole_alphaExponent : alphaExponent dipoleH dipoleK = -1 / 3 := by
  rw [alphaExponent_def, dipoleH_def, dipoleK_def]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne']; ring

/-- Exact dipole expansion exponent `γ = 1 / 6`. -/
theorem dipole_gammaExponent : gammaExponent dipoleH dipoleK = 1 / 6 := by
  rw [gammaExponent_def, dipoleH_def, dipoleK_def]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne']; ring

/-- Exact dipole timescale coefficient `2 (H + K) = 4 √6`. -/
theorem two_mul_dipoleH_add_dipoleK : 2 * (dipoleH + dipoleK) = 4 * √6 := by
  rw [dipoleH_def, dipoleK_def]; ring

/-- Dipole dimensionless time factor `s_d(t) = 1 + 4 √6 t / t₀`. -/
def dipoleScale (t₀ t : ℝ) : ℝ := 1 + 4 * √6 * t / t₀

theorem dipoleScale_def (t₀ t : ℝ) : dipoleScale t₀ t = 1 + 4 * √6 * t / t₀ := by rfl

@[simp]
theorem dipoleScale_zero (t₀ : ℝ) : dipoleScale t₀ 0 = 1 := by simp [dipoleScale_def]

theorem dipoleScale_eq_tauSelfSimilar (t₀ t : ℝ) :
    dipoleScale t₀ t = tauSelfSimilar dipoleH dipoleK 0 (t / t₀) := by
  rw [dipoleScale_def, tauSelfSimilar_def, sub_zero, mul_assoc, two_mul_dipoleH_add_dipoleK]; ring

/-- Zel'dovich--Barenblatt dipole ambipolar magnetic field, odd-extended via `Real.signedCbrt`:
`B(x, t) = (B₀₀ / s_d(t)^(1/3)) * √(max 0 (1 - (|x| / (L₀₀ s_d(t)^(1/6)))^(4/3))) *
Real.signedCbrt (6^(3/4) x / (L₀₀ s_d(t)^(1/6)))`. -/
def dipoleField (χ_a B₀₀ L₀₀ x t : ℝ) : ℝ :=
  let t₀ := ambipolarTimescale L₀₀ χ_a B₀₀
  let s := dipoleScale t₀ t
  (B₀₀ / s ^ (1 / 3 : ℝ)) * √(max 0 (1 - (|x| / (L₀₀ * s ^ (1 / 6 : ℝ))) ^ (4 / 3 : ℝ))) *
    Real.signedCbrt (6 ^ (3 / 4 : ℝ) * x / (L₀₀ * s ^ (1 / 6 : ℝ)))

theorem dipoleField_def (χ_a B₀₀ L₀₀ x t : ℝ) :
    dipoleField χ_a B₀₀ L₀₀ x t =
      let t₀ := ambipolarTimescale L₀₀ χ_a B₀₀
      let s := dipoleScale t₀ t
      (B₀₀ / s ^ (1 / 3 : ℝ)) * √(max 0 (1 - (|x| / (L₀₀ * s ^ (1 / 6 : ℝ))) ^ (4 / 3 : ℝ))) *
        Real.signedCbrt (6 ^ (3 / 4 : ℝ) * x / (L₀₀ * s ^ (1 / 6 : ℝ))) := by rfl

@[simp]
theorem dipoleField_neg (χ_a B₀₀ L₀₀ x t : ℝ) :
    dipoleField χ_a B₀₀ L₀₀ (-x) t = -dipoleField χ_a B₀₀ L₀₀ x t := by
  rw [dipoleField_def, dipoleField_def]
  dsimp only
  rw [abs_neg, show 6 ^ (3 / 4 : ℝ) * -x /
      (L₀₀ * dipoleScale (ambipolarTimescale L₀₀ χ_a B₀₀) t ^ (1 / 6 : ℝ)) =
      -(6 ^ (3 / 4 : ℝ) * x /
        (L₀₀ * dipoleScale (ambipolarTimescale L₀₀ χ_a B₀₀) t ^ (1 / 6 : ℝ))) by ring,
    Real.signedCbrt_neg]
  ring

@[simp]
theorem dipoleField_zero (χ_a B₀₀ L₀₀ t : ℝ) : dipoleField χ_a B₀₀ L₀₀ 0 t = 0 := by
  rw [dipoleField_def]; simp

private lemma three_mul_dipoleEndpoint : 3 * dipoleEndpoint = (6 : ℝ) ^ (3 / 4 : ℝ) := by
  have hp1 : (3 * dipoleEndpoint) ^ (4 : ℕ) = 216 := by
    rw [mul_pow, dipoleEndpoint_def, ← Real.rpow_natCast ((8 / 3 : ℝ) ^ (1 / 4 : ℝ)) 4,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hp2 : ((6 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = 216 := by
    rw [← Real.rpow_natCast ((6 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]; norm_num
  exact (pow_left_inj₀ (mul_pos (by norm_num) dipoleEndpoint_pos).le (by positivity)
    (by norm_num : 4 ≠ 0)).mp (hp1.trans hp2.symm)

private lemma three_rpow_one_third_div_two_mul_dipoleEndpoint :
    ((3 : ℝ) ^ (1 / 3 : ℝ) / 2) * dipoleEndpoint ^ (4 / 3 : ℝ) = 1 := by
  have hpow : dipoleEndpoint ^ (4 / 3 : ℝ) = (8 / 3 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [dipoleEndpoint_def, ← Real.rpow_mul (by norm_num)]; norm_num
  have h83 : (8 / 3 : ℝ) ^ (1 / 3 : ℝ) = 2 / (3 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [Real.div_rpow (by norm_num) (by norm_num),
      show (8 : ℝ) ^ (1 / 3 : ℝ) = 2 by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
          ← Real.rpow_mul (by norm_num)]
        norm_num]
  rw [hpow, h83]
  field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (1 / 3)).ne']

/-- Exact coincidence between `dipoleField` and the self-similar reconstruction from
`antisymmetricMode1` using `dipoleH`, `dipoleK`. -/
theorem dipoleField_eq_selfSimilar {χ_a B₀₀ L₀₀ x t : ℝ} (hL₀ : 0 < L₀₀)
    (hs : 0 < dipoleScale (ambipolarTimescale L₀₀ χ_a B₀₀) t) :
    let t₀ := ambipolarTimescale L₀₀ χ_a B₀₀
    let Bcal : ℝ → ℝ := fun u ↦
      B₀₀ * tauSelfSimilar dipoleH dipoleK 0 (u / t₀) ^ alphaExponent dipoleH dipoleK
    let Lcal : ℝ → ℝ := fun u ↦
      L₀₀ * tauSelfSimilar dipoleH dipoleK 0 (u / t₀) ^ gammaExponent dipoleH dipoleK
    dipoleField χ_a B₀₀ L₀₀ x t =
      selfSimilarField Bcal Lcal (fun ξ ↦ antisymmetricMode1 (√dipoleH * ξ)) x t := by
  intro t₀ Bcal Lcal
  set s := dipoleScale t₀ t
  set L := L₀₀ * s ^ (1 / 6 : ℝ)
  have hLpos : 0 < L := mul_pos hL₀ (Real.rpow_pos_of_pos hs _)
  rw [dipoleField_def, selfSimilarField_def]
  dsimp only [Bcal, Lcal]
  rw [← dipoleScale_eq_tauSelfSimilar t₀ t, dipole_alphaExponent, dipole_gammaExponent,
    antisymmetricMode1_def, sqrt_dipoleH]
  have hB : B₀₀ * s ^ (-1 / 3 : ℝ) = B₀₀ / s ^ (1 / 3 : ℝ) := by
    rw [show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by norm_num, Real.rpow_neg hs.le, ← div_eq_mul_inv]
  have hrad_arg : (3 ^ (1 / 3 : ℝ) / 2) * |dipoleEndpoint * (x / L)| ^ (4 / 3 : ℝ) =
      (|x| / L) ^ (4 / 3 : ℝ) := by
    rw [abs_mul, abs_of_pos dipoleEndpoint_pos, abs_div, abs_of_pos hLpos,
      Real.mul_rpow dipoleEndpoint_pos.le (by positivity), ← mul_assoc,
      three_rpow_one_third_div_two_mul_dipoleEndpoint, one_mul]
  have hcbrt_arg : 3 * (dipoleEndpoint * (x / L)) = 6 ^ (3 / 4 : ℝ) * x / L := by
    rw [← mul_assoc, three_mul_dipoleEndpoint]; ring
  rw [hB, hrad_arg, hcbrt_arg]; ring

/-- `dipoleField` solves `IsAmbipolarOhmicSol 0 χ_a` on both the positive and negative lobes
`0 < |x| < L₀₀ * s_d(t)^(1/6)`. -/
theorem dipoleField_isAmbipolarOhmicSol {χ_a B₀₀ L₀₀ : ℝ}
    (hχ : χ_a ≠ 0) (hB₀ : B₀₀ ≠ 0) (hL₀ : 0 < L₀₀) :
    let t₀ := ambipolarTimescale L₀₀ χ_a B₀₀
    IsAmbipolarOhmicSol 0 χ_a (dipoleField χ_a B₀₀ L₀₀)
      {p : ℝ × ℝ | 0 < dipoleScale t₀ p.2 ∧
        0 < |p.1| ∧ |p.1| < L₀₀ * dipoleScale t₀ p.2 ^ (1 / 6 : ℝ)} := by
  intro t₀
  let Bcal : ℝ → ℝ := fun u ↦
    B₀₀ * tauSelfSimilar dipoleH dipoleK 0 (u / t₀) ^ alphaExponent dipoleH dipoleK
  let Lcal : ℝ → ℝ := fun u ↦
    L₀₀ * tauSelfSimilar dipoleH dipoleK 0 (u / t₀) ^ gammaExponent dipoleH dipoleK
  let S : Set ℝ := Ioo (-dipoleEndpoint) 0 ∪ Ioo 0 dipoleEndpoint
  let U : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | 0 < dipoleScale t₀ p.2 ∧
      0 < |p.1| ∧ |p.1| < L₀₀ * dipoleScale t₀ p.2 ^ (1 / 6 : ℝ)}
  have hode_S : SatisfiesStretchedODE (dipoleK / dipoleH) antisymmetricMode1 S := by
    rw [dipoleK_div_dipoleH, satisfiesStretchedODE_iff]
    rintro y (hy | hy)
    · exact (satisfiesStretchedODE_iff _ _ _).mp antisymmetricMode1_solves_stretchedODE_neg y hy
    · exact (satisfiesStretchedODE_iff _ _ _).mp antisymmetricMode1_solves_stretchedODE_pos y hy
  have hHK : dipoleH + dipoleK ≠ 0 := (add_pos dipoleH_pos dipoleK_pos).ne'
  have hss : IsAmbipolarOhmicSol 0 χ_a
      (selfSimilarField Bcal Lcal (fun ξ ↦ antisymmetricMode1 (√dipoleH * ξ))) U := by
    refine stretched_powerLaw_isAmbipolarOhmicSol (H := dipoleH) (K := dipoleK) (t₀₀ := 0)
      hχ hB₀ hL₀ dipoleH_pos hHK hode_S ?_
    intro x t hxU
    have hτ : 0 < tauSelfSimilar dipoleH dipoleK 0 (t / t₀) := by
      simpa [← dipoleScale_eq_tauSelfSimilar] using hxU.1
    refine ⟨hτ, ?_⟩
    set L := L₀₀ * tauSelfSimilar dipoleH dipoleK 0 (t / t₀) ^ gammaExponent dipoleH dipoleK
    have hLpos : 0 < L := mul_pos hL₀ (Real.rpow_pos_of_pos hτ _)
    have hx' : |x| < L := by
      simpa [L, ← dipoleScale_eq_tauSelfSimilar, dipole_gammaExponent] using hxU.2.2
    rw [sqrt_dipoleH]
    rcases lt_or_gt_of_ne (abs_pos.mp hxU.2.1) with hxneg | hxpos
    · left
      have hdiv_neg : x / L < 0 := div_neg_of_neg_of_pos hxneg hLpos
      have hdiv_gt : -1 < x / L := (abs_lt.mp (by
        rw [abs_div, abs_of_pos hLpos]; exact (div_lt_one hLpos).mpr hx')).1
      rw [mul_div_assoc]
      exact ⟨by nlinarith [mul_lt_mul_of_pos_left hdiv_gt dipoleEndpoint_pos],
        mul_neg_of_pos_of_neg dipoleEndpoint_pos hdiv_neg⟩
    · right
      have hdiv_pos : 0 < x / L := div_pos hxpos hLpos
      have hdiv_lt : x / L < 1 := (abs_lt.mp (by
        rw [abs_div, abs_of_pos hLpos]; exact (div_lt_one hLpos).mpr hx')).2
      rw [mul_div_assoc]
      exact ⟨mul_pos dipoleEndpoint_pos hdiv_pos,
        by nlinarith [mul_lt_mul_of_pos_left hdiv_lt dipoleEndpoint_pos]⟩
  have hcont_scale : Continuous (fun u : ℝ ↦ dipoleScale t₀ u) := by
    have h : dipoleScale t₀ = fun u ↦ 1 + 4 * √6 * u / t₀ := funext (dipoleScale_def t₀)
    rw [h]; exact continuous_const.add ((continuous_const.mul continuous_id).div_const t₀)
  exact isAmbipolarOhmicSol_congr_timeSet (isOpen_lt continuous_const hcont_scale)
    (fun _ _ hxU ↦ hxU.1) (fun x t ht ↦ (dipoleField_eq_selfSimilar hL₀ ht).symm) hss

private lemma dipoleField_flux_eq {χ_a B₀₀ L₀₀ t : ℝ} (hL₀ : 0 < L₀₀)
    (hs : 0 < dipoleScale (ambipolarTimescale L₀₀ χ_a B₀₀) t) :
    let t₀ := ambipolarTimescale L₀₀ χ_a B₀₀
    let Bcal : ℝ → ℝ := fun u ↦
      B₀₀ * tauSelfSimilar dipoleH dipoleK 0 (u / t₀) ^ alphaExponent dipoleH dipoleK
    let Lcal : ℝ → ℝ := fun u ↦
      L₀₀ * tauSelfSimilar dipoleH dipoleK 0 (u / t₀) ^ gammaExponent dipoleH dipoleK
    (fun x ↦ diffusiveFlux 0 χ_a (dipoleField χ_a B₀₀ L₀₀) x t) =
      fun x ↦ (-(χ_a * (Bcal t ^ 3 / Lcal t) * √dipoleH)) *
        (antisymmetricMode1 (√dipoleH * (x / Lcal t)) ^ 2 *
          deriv antisymmetricMode1 (√dipoleH * (x / Lcal t))) := by
  intro t₀ Bcal Lcal
  have hτ : 0 < tauSelfSimilar dipoleH dipoleK 0 (t / t₀) := by
    simpa [← dipoleScale_eq_tauSelfSimilar] using hs
  have hLpos : 0 < Lcal t := mul_pos hL₀ (Real.rpow_pos_of_pos hτ _)
  have hc_ne : √dipoleH ≠ 0 := (Real.sqrt_pos.mpr dipoleH_pos).ne'
  ext x
  have hpt : ∀ y, dipoleField χ_a B₀₀ L₀₀ y t =
      selfSimilarField Bcal Lcal (fun ξ ↦ antisymmetricMode1 (√dipoleH * ξ)) y t :=
    fun y ↦ dipoleField_eq_selfSimilar hL₀ hs
  have hfun : (fun y ↦ dipoleField χ_a B₀₀ L₀₀ y t) =
      fun y ↦ selfSimilarField Bcal Lcal (fun ξ ↦ antisymmetricMode1 (√dipoleH * ξ)) y t :=
    funext hpt
  rw [diffusiveFlux_pure, hfun, hpt x, ← diffusiveFlux_pure, selfSimilar_diffusiveFlux_eq hLpos,
    selfSimilarFluxProfile_def, deriv_comp_mul_const_left hc_ne antisymmetricMode1 (x / Lcal t)]
  ring

/-- Nonzero central diffusive flux of `dipoleField` as `x → 0⁺`. -/
theorem dipoleField_tendsto_centralFlux {χ_a B₀₀ L₀₀ t : ℝ} (hL₀ : 0 < L₀₀)
    (hs : 0 < dipoleScale (ambipolarTimescale L₀₀ χ_a B₀₀) t) :
    let t₀ := ambipolarTimescale L₀₀ χ_a B₀₀
    Tendsto (fun x ↦ diffusiveFlux 0 χ_a (dipoleField χ_a B₀₀ L₀₀) x t) (𝓝[>] 0)
      (𝓝 (-(6 ^ (3 / 4 : ℝ) / 3) * χ_a * B₀₀ ^ 3 / (L₀₀ * dipoleScale t₀ t ^ (7 / 6 : ℝ)))) := by
  intro t₀
  set s := dipoleScale t₀ t
  let Bcal : ℝ → ℝ := fun u ↦
    B₀₀ * tauSelfSimilar dipoleH dipoleK 0 (u / t₀) ^ alphaExponent dipoleH dipoleK
  let Lcal : ℝ → ℝ := fun u ↦
    L₀₀ * tauSelfSimilar dipoleH dipoleK 0 (u / t₀) ^ gammaExponent dipoleH dipoleK
  have hL_eq : Lcal t = L₀₀ * s ^ (1 / 6 : ℝ) := by
    dsimp only [Lcal]; rw [← dipoleScale_eq_tauSelfSimilar t₀ t, dipole_gammaExponent]
  have hLpos : 0 < Lcal t := by rw [hL_eq]; exact mul_pos hL₀ (Real.rpow_pos_of_pos hs _)
  have hc_pos : 0 < √dipoleH := Real.sqrt_pos.mpr dipoleH_pos
  have harg : Tendsto (fun x ↦ √dipoleH * (x / Lcal t)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun x : ℝ ↦ √dipoleH * (x / Lcal t)) (𝓝 0)
          (𝓝 (√dipoleH * (0 / Lcal t))) :=
        (continuousAt_const.mul (continuousAt_id.div_const (Lcal t))).tendsto
      simpa using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact mul_pos hc_pos (div_pos hx hLpos)
  have hpref : -(χ_a * (Bcal t ^ 3 / Lcal t) * √dipoleH) =
      -(6 ^ (3 / 4 : ℝ) / 3) * χ_a * B₀₀ ^ 3 / (L₀₀ * s ^ (7 / 6 : ℝ)) := by
    have hB3 : Bcal t ^ 3 = B₀₀ ^ 3 / s := by
      dsimp only [Bcal]
      rw [← dipoleScale_eq_tauSelfSimilar t₀ t, dipole_alphaExponent, mul_pow,
        ← Real.rpow_natCast (s ^ (-1 / 3 : ℝ)) 3, ← Real.rpow_mul hs.le,
        show (-1 / 3 : ℝ) * (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv]
    have hs76 : s * s ^ (1 / 6 : ℝ) = s ^ (7 / 6 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one s]
      rw [← Real.rpow_add hs]; norm_num
    have hsqrtH : √dipoleH = 6 ^ (3 / 4 : ℝ) / 3 := by
      rw [sqrt_dipoleH, ← three_mul_dipoleEndpoint]; ring
    rw [hB3, hL_eq, hsqrtH]
    field_simp [hs.ne', hL₀.ne', (Real.rpow_pos_of_pos hs (1 / 6)).ne']
    rw [mul_assoc _ s, hs76]
  rw [dipoleField_flux_eq hL₀ hs, ← hpref]
  simpa using tendsto_const_nhds.mul (tendsto_antisymmetricMode1_central_flux.comp harg)

/-- Nonvanishing of the central dipole diffusive flux whenever `χ_a ≠ 0` and `B₀₀ ≠ 0`. -/
theorem dipoleField_centralFlux_ne_zero {χ_a B₀₀ L₀₀ t : ℝ}
    (hχ : χ_a ≠ 0) (hB₀ : B₀₀ ≠ 0) (hL₀ : 0 < L₀₀)
    (hs : 0 < dipoleScale (ambipolarTimescale L₀₀ χ_a B₀₀) t) :
    -(6 ^ (3 / 4 : ℝ) / 3) * χ_a * B₀₀ ^ 3 /
        (L₀₀ * dipoleScale (ambipolarTimescale L₀₀ χ_a B₀₀) t ^ (7 / 6 : ℝ)) ≠ 0 := by
  have hnum : -(6 ^ (3 / 4 : ℝ) / 3) * χ_a * B₀₀ ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by positivity)) hχ) (pow_ne_zero 3 hB₀)
  have hden : L₀₀ * dipoleScale (ambipolarTimescale L₀₀ χ_a B₀₀) t ^ (7 / 6 : ℝ) ≠ 0 :=
    (mul_pos hL₀ (Real.rpow_pos_of_pos hs _)).ne'
  exact div_ne_zero hnum hden

/-- Vanishing outer-front diffusive flux of `dipoleField` as `x → (L₀₀ s_d(t)^(1/6))⁻`. -/
theorem dipoleField_tendsto_outerFlux {χ_a B₀₀ L₀₀ t : ℝ} (hL₀ : 0 < L₀₀)
    (hs : 0 < dipoleScale (ambipolarTimescale L₀₀ χ_a B₀₀) t) :
    let t₀ := ambipolarTimescale L₀₀ χ_a B₀₀
    let L := L₀₀ * dipoleScale t₀ t ^ (1 / 6 : ℝ)
    Tendsto (fun x ↦ diffusiveFlux 0 χ_a (dipoleField χ_a B₀₀ L₀₀) x t) (𝓝[<] L) (𝓝 0) := by
  intro t₀ L
  let Lcal : ℝ → ℝ := fun u ↦
    L₀₀ * tauSelfSimilar dipoleH dipoleK 0 (u / t₀) ^ gammaExponent dipoleH dipoleK
  have hL_eq : Lcal t = L := by
    dsimp only [Lcal, L]; rw [← dipoleScale_eq_tauSelfSimilar t₀ t, dipole_gammaExponent]
  have hLpos : 0 < Lcal t := by rw [hL_eq]; exact mul_pos hL₀ (Real.rpow_pos_of_pos hs _)
  have hc_pos : 0 < √dipoleH := Real.sqrt_pos.mpr dipoleH_pos
  have harg : Tendsto (fun x ↦ √dipoleH * (x / Lcal t)) (𝓝[<] L) (𝓝[<] dipoleEndpoint) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun x : ℝ ↦ √dipoleH * (x / Lcal t)) (𝓝 L)
          (𝓝 (√dipoleH * (L / Lcal t))) :=
        (continuousAt_const.mul (continuousAt_id.div_const (Lcal t))).tendsto
      have hlim : √dipoleH * (L / Lcal t) = dipoleEndpoint := by
        rw [hL_eq, div_self (hL_eq ▸ hLpos).ne', mul_one, sqrt_dipoleH]
      rw [hlim] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change x < L at hx; change √dipoleH * (x / Lcal t) < dipoleEndpoint
      rw [← hL_eq] at hx
      rw [← sqrt_dipoleH]
      exact (mul_lt_mul_of_pos_left ((div_lt_one hLpos).mpr hx) hc_pos).trans_eq (mul_one _)
  rw [dipoleField_flux_eq hL₀ hs]
  simpa only [mul_zero, Function.comp_apply] using
    tendsto_const_nhds.mul (tendsto_antisymmetricMode1_outer_flux.comp harg)

/-- Zero total net magnetic flux across the symmetric domain `[-L(t), L(t)]` for `dipoleField`. -/
theorem dipoleField_totalFlux_eq_zero {χ_a B₀₀ L₀₀ t : ℝ} :
    let t₀ := ambipolarTimescale L₀₀ χ_a B₀₀
    let L := L₀₀ * dipoleScale t₀ t ^ (1 / 6 : ℝ)
    ∫ x in (-L)..L, dipoleField χ_a B₀₀ L₀₀ x t = 0 :=
  intervalIntegral_odd_eq_zero (fun x ↦ dipoleField_neg χ_a B₀₀ L₀₀ x t) _

end Papers.arxiv_2604_25013
