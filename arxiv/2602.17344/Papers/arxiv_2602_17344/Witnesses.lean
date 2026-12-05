module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Elbau, Noemi Naujoks, "Invertibility
   of the Fourier diffraction relation in raster scan diffraction tomography", arXiv:2602.17344,
   https://arxiv.org/abs/2602.17344, DOI: https://doi.org/10.1088/1361-6420/aea594. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2602_17344.Defs
public import Papers.arxiv_2602_17344.ThreeDimImplicit
public import Papers.arxiv_2602_17344.TwoDimGraph

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2602_17344.CouplingSegments
import Papers.arxiv_2602_17344.CouplingSets
import Papers.arxiv_2602_17344.HigherDim
import Papers.arxiv_2602_17344.ThreeDimUniqueness
import Papers.arxiv_2602_17344.TwoDimUniqueness

/-!
# Intended-Domain Joint Non-Vacuity Witnesses

Concrete Gaussian Herglotz beam realizations (`gaussianHerglotz`, `bOfHerglotz`) jointly
satisfying every hypothesis and non-degeneracy condition of the main uniqueness, manifold,
non-uniqueness, and measure-dichotomy theorems in dimensions `d = 4`, `d = 3`, and `d = 2`.

## Main declarations

* `witnessHigherNu`, `witnessHigherOmega`, `witnessHigherB`: Gaussian beam setup for `d ≥ 3`
  (`ν = e₀`, `ω = (e₀ + e₁) / √2`, `b = bOfHerglotz 1 (gaussianHerglotz ω 1) ν`).
* `witnessHigherB_eq_exp_on_nbhd`, `contDiffOn_witnessHigherB`,
  `dense_complexGrad_witnessHigherB`: explicit exponential formula `b(x) = exp(2 x₀ x₁ / ‖x‖²)`,
  `C^∞` smoothness on `Σ_{2, 1/2}`, and dense non-collinear complex gradient condition for all
  `d ≥ 3`.
* `witnessFour_exists_nhds_levelCoupling_isManifold`, `witnessFour_eq_zero_on_union`: `d = 4`
  joint witnesses for the manifold theorem (`\label{th:C}`) and global uniqueness
  (`\label{thm:uq2}`), with nonempty `𝒴₁`, `𝒴₂`, and `(𝒴₂ ∩ ℬ⁴₂) \ ℝν`.
* `witnessThree_eq_zero_at_regular_triple`, `witnessThree_eq_zero_on_union`,
  `witnessThree_exists_ne_couplingSet_inter_openSegment`: `d = 3` joint witnesses for pointwise
  uniqueness at a regular triple (`\label{prop:uq3}`), global uniqueness (`\label{thm:uq3}`), and
  overlapping shifted coupling sets (`\label{lem:openBy}`).
* `witnessTwoBeamOmega`, `witnessTwoBeamNu`, `witnessTwoBeamB`: exact rational Gaussian beam setup
  for `d = 2` (`ω = (4/5, -3/5)`, `ν = (7/25, 24/25)`).
* `witnessTwoBeam_tildeY_nonempty_and_pos_volume`, `witnessTwoBeam_fourCycle_and_pos_volume`:
  joint non-vacuity of `tildeY`, existence of a four-edge component with nontrivial homogeneous
  solutions (`\label{thm:circle_system}`), and positive Lebesgue measure of both `𝒴₁ ∪ tildeY` and
  `𝒴₂ \ (𝒴₁ ∪ tildeY)` in the almost-everywhere uniqueness / non-uniqueness dichotomy
  (`\label{thm:uq1}`).

## Source correspondence

`problem.tex`, `coupling.tex`, `uniqueness.tex`:
* Gaussian beam model (`problem.tex:23-33`, `\label{eq:defb}`): `witnessHigherB`,
  `witnessTwoBeamB`.
* `\label{lem:openBy}`: `witnessThree_exists_ne_couplingSet_inter_openSegment`.
* `\label{th:C}`, `\label{thm:uq2}`: `witnessFour_exists_nhds_levelCoupling_isManifold`,
  `witnessFour_eq_zero_on_union`.
* `\label{prop:uq3}`, `\label{thm:uq3}`: `witnessThree_eq_zero_at_regular_triple`,
  `witnessThree_eq_zero_on_union`.
* `\label{thm:circle_system}`, `\label{thm:uq1}`:
  `witnessTwoBeam_tildeY_nonempty_and_pos_volume`, `witnessTwoBeam_fourCycle_and_pos_volume`.

## Formalization notes

None.
-/

@[expose] public section

open scoped InnerProductSpace RealInnerProductSpace Topology Manifold Pointwise

namespace Papers.arxiv_2602_17344

/-! ### Higher-dimensional Gaussian Herglotz beam (`d ≥ 3`) -/

/-- Scan normal `ν = e₀` in `ℝ^d` (`0` when `d = 0`). -/
noncomputable def witnessHigherNu (d : ℕ) : Euc d :=
  if h : 0 < d then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0

theorem witnessHigherNu_def (d : ℕ) :
    witnessHigherNu d = if h : 0 < d then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0 := rfl

theorem witnessHigherNu_of_pos {d : ℕ} (hd : 0 < d) :
    witnessHigherNu d = EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) := by
  simp [witnessHigherNu_def, hd]

/-- Illumination direction `ω = (1 / √2) (e₀ + e₁)` in `ℝ^d` (`0` when `d < 2`). -/
noncomputable def witnessHigherOmega (d : ℕ) : Euc d :=
  if h : 2 ≤ d then
    (1 / Real.sqrt 2) •
      (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) + EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ))
  else 0

theorem witnessHigherOmega_def (d : ℕ) :
    witnessHigherOmega d =
      if h : 2 ≤ d then
        (1 / Real.sqrt 2) •
          (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
            EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ))
      else 0 := rfl

theorem witnessHigherOmega_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    witnessHigherOmega d =
      (1 / Real.sqrt 2) •
        (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) +
          EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)) := by
  simp [witnessHigherOmega_def, hd]

/-- Coefficient ratio `b(x) = a(σ) / a(H_ν σ)` induced by
`gaussianHerglotz (witnessHigherOmega d) 1` for `k₀ = 1` and `ν = witnessHigherNu d`. -/
noncomputable def witnessHigherB (d : ℕ) : Euc d → ℂ :=
  bOfHerglotz 1 (gaussianHerglotz (witnessHigherOmega d) 1) (witnessHigherNu d)

theorem witnessHigherB_def (d : ℕ) :
    witnessHigherB d =
      bOfHerglotz 1 (gaussianHerglotz (witnessHigherOmega d) 1) (witnessHigherNu d) := rfl

/-- Unit norm of `witnessHigherNu d` when `0 < d`. -/
theorem norm_witnessHigherNu {d : ℕ} (hd : 0 < d) : ‖witnessHigherNu d‖ = 1 := by
  rw [witnessHigherNu_of_pos hd]; simp [PiLp.norm_single]

/-- Unit norm of `witnessHigherOmega d` when `2 ≤ d`. -/
theorem norm_witnessHigherOmega {d : ℕ} (hd : 2 ≤ d) : ‖witnessHigherOmega d‖ = 1 := by
  rw [witnessHigherOmega_of_two_le hd]
  let e₀ : Euc d := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let e₁ : Euc d := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  have hsum_sq : ‖e₀ + e₁‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, show ⟪e₀, e₁⟫_ℝ = 0 by simp [e₀, e₁, EuclideanSpace.inner_single_left]]
    simp [e₀, e₁, PiLp.norm_single]; norm_num
  have hsum_norm : ‖e₀ + e₁‖ = Real.sqrt 2 := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hsum_sq
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  change (1 / Real.sqrt 2) * ‖e₀ + e₁‖ = 1
  rw [hsum_norm, one_div_mul_cancel (by positivity)]

/-- `witnessHigherB d` is radially constant on
`sigmaTwoNbhd 1 (witnessHigherOmega d) (witnessHigherNu d) (1 / 2)`. -/
theorem isRadialOnSigmaTwo_witnessHigherB (d : ℕ) :
    IsRadialOnSigmaTwo 1 (witnessHigherOmega d) (witnessHigherNu d) (1 / 2) (witnessHigherB d) :=
  isRadialOnSigmaTwo_bOfHerglotz one_pos _ _ _ (by norm_num)

/-- `witnessHigherB d` vanishes nowhere on
`sigmaTwoNbhd 1 (witnessHigherOmega d) (witnessHigherNu d) (1 / 2)`. -/
theorem nonvanishingOnSigmaTwoNbhd_witnessHigherB (d : ℕ) :
    NonvanishingOnSigmaTwoNbhd 1 (witnessHigherOmega d) (witnessHigherNu d) (1 / 2)
      (witnessHigherB d) :=
  nonvanishingOnSigmaTwoNbhd_bOfHerglotz one_pos
    (fun _ hs ↦ (gaussianHerglotz_ne_zero_iff _ _ _).2 (inner_pos_of_mem_hemisphere hs))
    (by norm_num)

/-- `witnessHigherB d` satisfies `b(τ) b(H_ν τ) = 1` on
`sigmaTwo 1 (witnessHigherOmega d) (witnessHigherNu d)`. -/
theorem isReciprocalOnSigmaTwo_witnessHigherB {d : ℕ} (hd : 0 < d) :
    IsReciprocalOnSigmaTwo 1 (witnessHigherOmega d) (witnessHigherNu d) (witnessHigherB d) :=
  isReciprocalOnSigmaTwo_bOfHerglotz one_pos (norm_witnessHigherNu hd)
    fun _ hs ↦ (gaussianHerglotz_ne_zero_iff _ _ _).2 (inner_pos_of_mem_hemisphere hs)

private lemma norm_sub_proj_unit_sq {d : ℕ} {ω s : Euc d} (hω : ‖ω‖ = 1) (hs : ‖s‖ = 1) :
    ‖s - ⟪s, ω⟫_ℝ • ω‖ ^ 2 = 1 - ⟪s, ω⟫_ℝ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, hω, mul_one, Real.norm_eq_abs, sq_abs, hs]
  ring

private lemma inner_householderReflect_witnessHigherNu {d : ℕ} (hd : 2 ≤ d) (x : Euc d) :
    ⟪householderReflect (witnessHigherNu d) x, witnessHigherOmega d⟫_ℝ =
      (1 / Real.sqrt 2) * (-x ⟨0, by omega⟩ + x ⟨1, by omega⟩) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
  have hν_eq := witnessHigherNu_of_pos (by omega : 0 < d)
  have hω_eq := witnessHigherOmega_of_two_le hd
  have hx0 : ⟪x, witnessHigherNu d⟫_ℝ = x i₀ := by
    rw [hν_eq, EuclideanSpace.inner_single_right]; simp [i₀]
  have hH0 : (householderReflect (witnessHigherNu d) x) i₀ = -x i₀ := by
    rw [householderReflect_def, hx0, PiLp.sub_apply, PiLp.smul_apply, hν_eq, PiLp.single_apply,
      ite_eq_left (rfl : i₀ = ⟨0, by omega⟩), smul_eq_mul, mul_one]
    ring
  have hH1 : (householderReflect (witnessHigherNu d) x) i₁ = x i₁ := by
    rw [householderReflect_def, hx0, PiLp.sub_apply, PiLp.smul_apply, hν_eq, PiLp.single_apply,
      ite_eq_right h01.symm, smul_eq_mul, mul_zero, sub_zero]
  rw [hω_eq, real_inner_smul_right, inner_add_right, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_right]
  simp only [conj_trivial, one_mul]
  dsimp only [i₀, i₁] at hH0 hH1
  rw [hH0, hH1]

private lemma inner_witnessHigherOmega {d : ℕ} (hd : 2 ≤ d) (x : Euc d) :
    ⟪x, witnessHigherOmega d⟫_ℝ = (1 / Real.sqrt 2) * (x ⟨0, by omega⟩ + x ⟨1, by omega⟩) := by
  rw [witnessHigherOmega_of_two_le hd, real_inner_smul_right, inner_add_right,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
  simp

/-- Closed-form expression `witnessHigherB d x = exp(2 x₀ x₁ / ‖x‖²)` on `Σ_{2, 1/2}`. -/
theorem witnessHigherB_eq_exp_on_nbhd {d : ℕ} (hd : 2 ≤ d) {x : Euc d}
    (hx : x ∈ sigmaTwoNbhd 1 (witnessHigherOmega d) (witnessHigherNu d) (1 / 2)) :
    witnessHigherB d x =
      Complex.exp (((2 * x ⟨0, by omega⟩ * x ⟨1, by omega⟩ / ‖x‖ ^ 2 : ℝ) : ℂ)) := by
  rcases mem_sigmaTwoNbhd.1 hx with ⟨σ, hσ, c, hc, rfl⟩
  have hσ_norm : ‖σ‖ = 1 := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
  have hν_norm : ‖witnessHigherNu d‖ = 1 := norm_witnessHigherNu (by omega)
  have hω_norm : ‖witnessHigherOmega d‖ = 1 := norm_witnessHigherOmega hd
  have hc_pos : 0 < c := by linarith [hc.1]
  have hσω : 0 < ⟪σ, witnessHigherOmega d⟫_ℝ := inner_pos_of_mem_hemisphere hσ.1
  have hHσω : 0 < ⟪householderReflect (witnessHigherNu d) σ, witnessHigherOmega d⟫_ℝ :=
    inner_pos_of_mem_hemisphere hσ.2
  rw [witnessHigherB_def, bOfHerglotz_smul_eq one_pos _ _ hσ_norm hc_pos,
    gaussianHerglotz_apply_of_pos 1 hσω, gaussianHerglotz_apply_of_pos 1 hHσω, ← Complex.exp_sub]
  have hHσ_norm : ‖householderReflect (witnessHigherNu d) σ‖ = 1 := by
    rw [norm_householderReflect hν_norm, hσ_norm]
  have h1 := norm_sub_proj_unit_sq hω_norm hσ_norm
  have h2 := norm_sub_proj_unit_sq hω_norm hHσ_norm
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hexp_eq : -(1 * ‖σ - ⟪σ, witnessHigherOmega d⟫_ℝ • witnessHigherOmega d‖ ^ 2) -
      -(1 * ‖householderReflect (witnessHigherNu d) σ -
        ⟪householderReflect (witnessHigherNu d) σ, witnessHigherOmega d⟫_ℝ •
          witnessHigherOmega d‖ ^ 2) =
      2 * (c • σ) ⟨0, by omega⟩ * (c • σ) ⟨1, by omega⟩ / ‖c • σ‖ ^ 2 := by
    rw [h1, h2, inner_witnessHigherOmega hd, inner_householderReflect_witnessHigherNu hd]
    have hnorm_c : ‖c • σ‖ = c := by
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le, hσ_norm, mul_one]
    rw [hnorm_c, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    have hsq_half : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, hsqrt]
    calc
      -(1 * (1 - ((1 / Real.sqrt 2) * (σ ⟨0, by omega⟩ + σ ⟨1, by omega⟩)) ^ 2)) -
          -(1 * (1 - ((1 / Real.sqrt 2) * (-σ ⟨0, by omega⟩ + σ ⟨1, by omega⟩)) ^ 2))
          = (1 / Real.sqrt 2) ^ 2 * ((σ ⟨0, by omega⟩ + σ ⟨1, by omega⟩) ^ 2 -
              (-σ ⟨0, by omega⟩ + σ ⟨1, by omega⟩) ^ 2) := by ring
      _ = 2 * (c * σ ⟨0, by omega⟩) * (c * σ ⟨1, by omega⟩) / c ^ 2 := by
          rw [hsq_half]; field_simp [hc_pos.ne']; ring
  congr 1; exact_mod_cast hexp_eq

private lemma norm_sq_ne_zero_of_mem_sigmaTwoNbhd {d : ℕ} {x : Euc d}
    (hx : x ∈ sigmaTwoNbhd 1 (witnessHigherOmega d) (witnessHigherNu d) (1 / 2)) :
    ‖x‖ ^ 2 ≠ 0 := by
  rcases mem_sigmaTwoNbhd.1 hx with ⟨σ, hσ, c, hc, rfl⟩
  have hσ_norm : ‖σ‖ = 1 := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
  have hc_pos : 0 < c := by linarith [hc.1]
  rw [norm_smul, Real.norm_of_nonneg hc_pos.le, hσ_norm, mul_one]
  exact pow_ne_zero 2 hc_pos.ne'

/-- Smoothness (`C^∞`) of `witnessHigherB d` on
`sigmaTwoNbhd 1 (witnessHigherOmega d) (witnessHigherNu d) (1 / 2)`. -/
theorem contDiffOn_witnessHigherB {d : ℕ} (hd : 2 ≤ d) :
    ContDiffOn ℝ ⊤ (witnessHigherB d)
      (sigmaTwoNbhd 1 (witnessHigherOmega d) (witnessHigherNu d) (1 / 2)) := by
  let S := sigmaTwoNbhd 1 (witnessHigherOmega d) (witnessHigherNu d) (1 / 2)
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  let L₀ : Euc d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i₀
  let L₁ : Euc d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i₁
  let f : Euc d → ℂ := fun x ↦ Complex.exp (((2 * x i₀ * x i₁ / ‖x‖ ^ 2 : ℝ) : ℂ))
  have hnum : ContDiffOn ℝ ⊤ (fun x : Euc d ↦ 2 * x i₀ * x i₁) S :=
    ((contDiff_const.mul L₀.contDiff).mul L₁.contDiff).contDiffOn
  have hden : ContDiffOn ℝ ⊤ (fun x : Euc d ↦ ‖x‖ ^ 2) S := (contDiff_norm_sq ℝ).contDiffOn
  have hratio : ContDiffOn ℝ ⊤ (fun x : Euc d ↦ 2 * x i₀ * x i₁ / ‖x‖ ^ 2) S :=
    hnum.div hden fun _ hx ↦ norm_sq_ne_zero_of_mem_sigmaTwoNbhd hx
  have hf_cd : ContDiffOn ℝ ⊤ f S :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hratio).cexp
  exact hf_cd.congr fun _ hx ↦ witnessHigherB_eq_exp_on_nbhd hd hx

private lemma hasFDerivAt_witnessHigherB_on_sigmaTwo {d : ℕ} (hd : 2 ≤ d) {σ : Euc d}
    (hσ : σ ∈ sigmaTwo 1 (witnessHigherOmega d) (witnessHigherNu d)) :
    let i₀ : Fin d := ⟨0, by omega⟩
    let i₁ : Fin d := ⟨1, by omega⟩
    fderiv ℝ (witnessHigherB d) σ =
      Complex.ofRealCLM.comp
        ((Real.exp (2 * σ i₀ * σ i₁)) •
          ((2 * σ i₁) • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i₀) +
            (2 * σ i₀) • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i₁) -
            (4 * σ i₀ * σ i₁) • innerSL ℝ σ)) ∧
      fderiv ℝ (fun x ↦ (witnessHigherB d x).re) σ =
        (Real.exp (2 * σ i₀ * σ i₁)) •
          ((2 * σ i₁) • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i₀) +
            (2 * σ i₀) • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i₁) -
            (4 * σ i₀ * σ i₁) • innerSL ℝ σ) := by
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
  let L₀ : Euc d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i₀
  let L₁ : Euc d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i₁
  have hσ_norm : ‖σ‖ = 1 := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
  have hqσ : ‖σ‖ ^ 2 = 1 := by rw [hσ_norm, one_pow]
  have hp : HasFDerivAt (fun x : Euc d ↦ 2 * x i₀ * x i₁)
      ((2 * σ i₀) • L₁ + σ i₁ • ((2 : ℝ) • L₀)) σ :=
    (L₀.hasFDerivAt.const_mul (2 : ℝ)).mul L₁.hasFDerivAt
  have hq : HasFDerivAt (fun x : Euc d ↦ ‖x‖ ^ 2) (2 • innerSL ℝ σ) σ :=
    (hasStrictFDerivAt_norm_sq σ).hasFDerivAt
  have hinv : HasFDerivAt (fun x : Euc d ↦ (‖x‖ ^ 2)⁻¹)
      ((-((‖σ‖ ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ σ)) σ :=
    ((hasDerivAt_inv (by rw [hqσ]; exact one_ne_zero : ‖σ‖ ^ 2 ≠ 0)).comp_hasFDerivAt
      σ hq).congr_fderiv (by ext v; simp [smul_eq_mul])
  have hratio : HasFDerivAt (fun x : Euc d ↦ 2 * x i₀ * x i₁ / ‖x‖ ^ 2)
      ((2 * σ i₁) • L₀ + (2 * σ i₀) • L₁ - (4 * σ i₀ * σ i₁) • innerSL ℝ σ) σ := by
    refine ((hp.mul hinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)).congr_fderiv ?_
    ext v
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, hσ_norm, one_pow, inv_one,
      innerSL_apply_apply]
    ring
  have hexp : HasFDerivAt (fun x : Euc d ↦ Real.exp (2 * x i₀ * x i₁ / ‖x‖ ^ 2))
      ((Real.exp (2 * σ i₀ * σ i₁)) •
        ((2 * σ i₁) • L₀ + (2 * σ i₀) • L₁ - (4 * σ i₀ * σ i₁) • innerSL ℝ σ)) σ := by
    simpa [Function.comp_def, hqσ] using
      (Real.hasDerivAt_exp (2 * σ i₀ * σ i₁ / ‖σ‖ ^ 2)).comp_hasFDerivAt σ hratio
  have hS_nhds : sigmaTwoNbhd 1 (witnessHigherOmega d) (witnessHigherNu d) (1 / 2) ∈ 𝓝 σ :=
    (isOpen_sigmaTwoNbhd one_pos (norm_witnessHigherNu (by omega)) (by norm_num)).mem_nhds
      (subset_sigmaTwoNbhd (by norm_num) hσ)
  have hev_c : witnessHigherB d =ᶠ[𝓝 σ]
      fun x : Euc d ↦ ((Real.exp (2 * x i₀ * x i₁ / ‖x‖ ^ 2) : ℝ) : ℂ) := by
    filter_upwards [hS_nhds] with x hx
    rw [witnessHigherB_eq_exp_on_nbhd hd hx, Complex.ofReal_exp]
  have hev_re : (fun x : Euc d ↦ (witnessHigherB d x).re) =ᶠ[𝓝 σ]
      fun x : Euc d ↦ Real.exp (2 * x i₀ * x i₁ / ‖x‖ ^ 2) := by
    filter_upwards [hS_nhds] with x hx
    rw [witnessHigherB_eq_exp_on_nbhd hd hx, ← Complex.ofReal_exp, Complex.ofReal_re]
  exact ⟨((Complex.ofRealCLM.hasFDerivAt.comp σ hexp).congr_of_eventuallyEq hev_c).fderiv,
    (hexp.congr_of_eventuallyEq hev_re).fderiv⟩

private lemma complexGrad_witnessHigherB_notMem_span {d : ℕ} (hd : 3 ≤ d) {σ : Euc d}
    (hσ : σ ∈ sigmaTwo 1 (witnessHigherOmega d) (witnessHigherNu d))
    (hσ0 : σ ⟨0, by omega⟩ ≠ 0) (hσ2 : σ ⟨2, by omega⟩ ≠ 0) :
    complexGrad (witnessHigherB d) σ ∉
      (Submodule.span ℂ {complexOfRealVec d (piProj σ (witnessHigherNu d))} :
        Set (EuclideanSpace ℂ (Fin d))) := by
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩; let i₂ : Fin d := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
  have h02 : i₀ ≠ i₂ := by intro h; have := congrArg Fin.val h; simp [i₀, i₂] at this
  have h12 : i₁ ≠ i₂ := by intro h; have := congrArg Fin.val h; simp [i₁, i₂] at this
  have hσ_norm : ‖σ‖ = 1 := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
  have hfd := (hasFDerivAt_witnessHigherB_on_sigmaTwo (by omega) hσ).2
  have hcoord (i : Fin d) : gradient (fun y ↦ (witnessHigherB d y).re) σ i =
      fderiv ℝ (fun y ↦ (witnessHigherB d y).re) σ (EuclideanSpace.single i 1) := by
    have hin : ⟪gradient (fun y ↦ (witnessHigherB d y).re) σ, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
        gradient (fun y ↦ (witnessHigherB d y).re) σ i := by
      rw [EuclideanSpace.inner_single_right]; simp
    rw [← hin, inner_gradient_left]
  have hg1 : gradient (fun y ↦ (witnessHigherB d y).re) σ i₁ =
      Real.exp (2 * σ i₀ * σ i₁) * (2 * σ i₀ * (1 - 2 * σ i₁ ^ 2)) := by
    rw [hcoord i₁, hfd]
    simp only [smul_apply, sub_apply, add_apply, smul_eq_mul, PiLp.proj_apply,
      innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial]
    rw [PiLp.single_apply, PiLp.single_apply, ite_eq_right (h01 : (⟨0, by omega⟩ : Fin d) ≠ i₁),
      ite_eq_left (rfl : (⟨1, by omega⟩ : Fin d) = i₁)]
    ring
  have hg2 : gradient (fun y ↦ (witnessHigherB d y).re) σ i₂ =
      Real.exp (2 * σ i₀ * σ i₁) * (-4 * σ i₀ * σ i₁ * σ i₂) := by
    rw [hcoord i₂, hfd]
    simp only [smul_apply, sub_apply, add_apply, smul_eq_mul, PiLp.proj_apply,
      innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial]
    rw [PiLp.single_apply, PiLp.single_apply, ite_eq_right (h02 : (⟨0, by omega⟩ : Fin d) ≠ i₂),
      ite_eq_right (h12 : (⟨1, by omega⟩ : Fin d) ≠ i₂)]
    ring
  have hν_eq := witnessHigherNu_of_pos (by omega : 0 < d)
  have hpi1 : piProj σ (witnessHigherNu d) i₁ = -(σ i₀ * σ i₁) := by
    rw [piProj_def, hσ_norm, one_pow, div_one, hν_eq, EuclideanSpace.inner_single_left,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, ite_eq_right h01.symm]
    simp [i₀]
  have hpi2 : piProj σ (witnessHigherNu d) i₂ = -(σ i₀ * σ i₂) := by
    rw [piProj_def, hσ_norm, one_pow, div_one, hν_eq, EuclideanSpace.inner_single_left,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, ite_eq_right h02.symm]
    simp [i₀]
  rw [SetLike.mem_coe, complexGrad_mem_span_iff]
  rintro ⟨hre, _⟩
  rcases Submodule.mem_span_singleton.1 hre with ⟨c, hc⟩
  have h1 := congrArg (fun v : Euc d ↦ v i₁) hc
  have h2 := congrArg (fun v : Euc d ↦ v i₂) hc
  simp only [PiLp.smul_apply, smul_eq_mul, hpi1, hpi2, hg1, hg2] at h1 h2
  have hc_val : c = 4 * Real.exp (2 * σ i₀ * σ i₁) * σ i₁ :=
    sub_eq_zero.1 ((mul_eq_zero.1 (by linear_combination -h2 :
      (c - 4 * Real.exp (2 * σ i₀ * σ i₁) * σ i₁) * (σ i₀ * σ i₂) = 0)).resolve_right
      (mul_ne_zero hσ0 hσ2))
  rw [hc_val] at h1
  exact hσ0 ((mul_eq_zero.1 (by linear_combination -h1 :
    2 * Real.exp (2 * σ i₀ * σ i₁) * σ i₀ = 0)).resolve_left
    (mul_ne_zero two_ne_zero (Real.exp_pos _).ne'))

/-- Density of points in `Σ₂` where `∇b(σ) ∉ ℂ π_σ ν` (`\label{eq:densityPropHigherDim}`) for
`d ≥ 3`. -/
theorem dense_complexGrad_witnessHigherB {d : ℕ} (hd : 3 ≤ d) :
    sigmaTwo 1 (witnessHigherOmega d) (witnessHigherNu d) ⊆
      closure {σ ∈ sigmaTwo 1 (witnessHigherOmega d) (witnessHigherNu d) |
        complexGrad (witnessHigherB d) σ ∉
          (Submodule.span ℂ {complexOfRealVec d (piProj σ (witnessHigherNu d))} :
            Set (EuclideanSpace ℂ (Fin d)))} := by
  let i₀ : Fin d := ⟨0, by omega⟩; let i₂ : Fin d := ⟨2, by omega⟩
  let e₀ : Euc d := EuclideanSpace.single i₀ (1 : ℝ)
  let e₂ : Euc d := EuclideanSpace.single i₂ (1 : ℝ)
  let ω := witnessHigherOmega d; let ν := witnessHigherNu d
  have hν_norm : ‖ν‖ = 1 := norm_witnessHigherNu (by omega)
  intro σ hσ
  have hσ_norm : ‖σ‖ = 1 := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
  rw [Metric.mem_closure_iff]; intro ε hε
  let g : ℝ × ℝ → Euc d := fun p ↦ σ + p.1 • e₀ + p.2 • e₂
  let τ : ℝ × ℝ → Euc d := fun p ↦ (1 / ‖g p‖) • g p
  have hg0 : g (0, 0) = σ := by simp [g]
  have hτ0 : τ (0, 0) = σ := by simp [τ, hg0, hσ_norm]
  have hcont_g : Continuous g :=
    (continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const)
  have hcont_τ : ContinuousAt τ (0, 0) :=
    (continuousAt_const.div hcont_g.norm.continuousAt (by simp [hg0, hσ_norm])).smul
      hcont_g.continuousAt
  have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), 0 < ‖g p‖ :=
    hcont_g.norm.continuousAt.eventually (isOpen_Ioi.mem_nhds (by simp [hg0, hσ_norm]))
  have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), dist (τ p) σ < ε :=
    (hcont_τ.dist continuousAt_const).eventually (isOpen_Iio.mem_nhds (by simpa [hτ0] using hε))
  have h3 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), 0 < ⟪τ p, ω⟫_ℝ :=
    (hcont_τ.inner continuousAt_const).eventually
      (isOpen_Ioi.mem_nhds (by simpa [hτ0] using inner_pos_of_mem_hemisphere hσ.1))
  have h4 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), 0 < ⟪householderReflect ν (τ p), ω⟫_ℝ :=
    (((continuous_householderReflect ν).continuousAt.comp hcont_τ).inner
      continuousAt_const).eventually
      (isOpen_Ioi.mem_nhds (by simpa [hτ0] using inner_pos_of_mem_hemisphere hσ.2))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 (h1.and (h2.and (h3.and h4)))
  let t₀ : ℝ := if σ i₀ + r / 2 = 0 then r / 4 else r / 2
  let t₂ : ℝ := if σ i₂ + r / 2 = 0 then r / 4 else r / 2
  have ht_lt (a : ℝ) : |if a + r / 2 = 0 then r / 4 else r / 2| < r := by
    by_cases h : a + r / 2 = 0 <;>
      simp [h, abs_of_pos (by positivity : 0 < r / 4),
        abs_of_pos (by positivity : 0 < r / 2)] <;> linarith
  have ht_ne (a : ℝ) : a + (if a + r / 2 = 0 then r / 4 else r / 2) ≠ 0 := by
    by_cases h : a + r / 2 = 0
    · simp [h]; linarith
    · simp [h]
  have hball : (t₀, t₂) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r := by
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff]
    simpa [Real.norm_eq_abs] using ⟨ht_lt (σ i₀), ht_lt (σ i₂)⟩
  obtain ⟨hg_pos, hdist, hω_t, hHω_t⟩ := hr_sub hball
  have hτ_norm : ‖τ (t₀, t₂)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hg_pos.le), one_div_mul_cancel hg_pos.ne']
  have hτ_mem : τ (t₀, t₂) ∈ sigmaTwo 1 ω ν :=
    mem_sigmaTwo.2 ⟨mem_hemisphere.2 ⟨hτ_norm, hω_t⟩,
      mem_hemisphere.2 ⟨(norm_householderReflect hν_norm _).trans hτ_norm, hHω_t⟩⟩
  have h02 : i₀ ≠ i₂ := by intro h; have := congrArg Fin.val h; simp [i₀, i₂] at this
  have hτ0_ne : τ (t₀, t₂) i₀ ≠ 0 := by
    have hsum0 : g (t₀, t₂) i₀ = σ i₀ + t₀ := by
      simp [g, e₀, e₂, PiLp.add_apply, PiLp.smul_apply, h02.symm]
    simp only [τ, PiLp.smul_apply, smul_eq_mul, hsum0]
    exact mul_ne_zero (one_div_ne_zero hg_pos.ne') (ht_ne (σ i₀))
  have hτ2_ne : τ (t₀, t₂) i₂ ≠ 0 := by
    have hsum2 : g (t₀, t₂) i₂ = σ i₂ + t₂ := by
      simp [g, e₀, e₂, PiLp.add_apply, PiLp.smul_apply, h02]
    simp only [τ, PiLp.smul_apply, smul_eq_mul, hsum2]
    exact mul_ne_zero (one_div_ne_zero hg_pos.ne') (ht_ne (σ i₂))
  exact ⟨τ (t₀, t₂), ⟨hτ_mem, complexGrad_witnessHigherB_notMem_span hd hτ_mem hτ0_ne hτ2_ne⟩,
    by simpa [dist_comm] using hdist⟩

/-! ### Dimension `d = 4` joint non-vacuity witnesses (`\label{th:C}`, `\label{thm:uq2}`) -/

private lemma stdLastBasis_mem_hemisphere {d : ℕ} (hd : 0 < d) :
    stdLastBasis d ∈ hemisphere 1 (stdLastBasis d) := by
  refine mem_hemisphere.2 ⟨norm_stdLastBasis hd, ?_⟩
  rw [real_inner_self_eq_norm_sq, norm_stdLastBasis hd, one_pow]; exact one_pos

private lemma nonempty_regionYOne_witnessHigher {d : ℕ} (hd : 2 ≤ d) :
    (regionYOne 1 (witnessHigherOmega d) (witnessHigherNu d)).Nonempty := by
  let σ₁ : Euc d := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have hσ₁_norm : ‖σ₁‖ = 1 := by simp [σ₁, PiLp.norm_single]
  have hσω : ⟪σ₁, witnessHigherOmega d⟫_ℝ = 1 / Real.sqrt 2 := by
    rw [inner_witnessHigherOmega hd, PiLp.single_apply, PiLp.single_apply]
    simp [Fin.ext_iff]
  have hHσω : ⟪householderReflect (witnessHigherNu d) σ₁, witnessHigherOmega d⟫_ℝ =
      -(1 / Real.sqrt 2) := by
    rw [inner_householderReflect_witnessHigherNu hd, PiLp.single_apply, PiLp.single_apply]
    simp [Fin.ext_iff]
  have hσ₁_mem : σ₁ ∈ sigmaOne 1 (witnessHigherOmega d) (witnessHigherNu d) := by
    refine mem_sigmaOne.2 ⟨mem_hemisphere.2 ⟨hσ₁_norm, by rw [hσω]; positivity⟩, fun h ↦ ?_⟩
    have hpos := inner_pos_of_mem_hemisphere h
    rw [hHσω] at hpos; linarith [show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]
  exact ⟨stdLastBasis d - σ₁, mem_regionYOne.2
    ⟨stdLastBasis d, stdLastBasis_mem_hemisphere (by omega), σ₁, hσ₁_mem, rfl⟩⟩

/-- Illumination direction `η = e₃` on `S_{e₄}` in `Euc 4`. -/
noncomputable def witnessFourEta : Euc 4 := stdLastBasis 4

/-- Coupled direction `σ = e₁` on `Σ₂` in `Euc 4`. -/
noncomputable def witnessFourSigma : Euc 4 := EuclideanSpace.single 1 (1 : ℝ)

/-- Non-degenerate Fourier point `y = e₃ - e₁` in `𝒴₂ ∩ ℬ⁴₂ \ ℝν` in `Euc 4`. -/
noncomputable def witnessFourY : Euc 4 := witnessFourEta - witnessFourSigma

/-- Membership of `witnessFourEta` in the upper hemisphere `S_{e₄}`. -/
theorem witnessFourEta_mem_hemisphere :
    witnessFourEta ∈ hemisphere 1 (stdLastBasis 4) :=
  stdLastBasis_mem_hemisphere (by omega)

/-- Membership of `witnessFourSigma` in the coupled hemisphere subset `Σ₂` in `Euc 4`. -/
theorem witnessFourSigma_mem_sigmaTwo :
    witnessFourSigma ∈ sigmaTwo 1 (witnessHigherOmega 4) (witnessHigherNu 4) := by
  have hnorm : ‖witnessFourSigma‖ = 1 := by simp [witnessFourSigma, PiLp.norm_single]
  have hν : ‖witnessHigherNu 4‖ = 1 := norm_witnessHigherNu (by omega)
  have hω : ⟪witnessFourSigma, witnessHigherOmega 4⟫_ℝ = 1 / Real.sqrt 2 := by
    rw [inner_witnessHigherOmega (by omega)]; simp [witnessFourSigma]
  have hHω : ⟪householderReflect (witnessHigherNu 4) witnessFourSigma,
      witnessHigherOmega 4⟫_ℝ = 1 / Real.sqrt 2 := by
    rw [inner_householderReflect_witnessHigherNu (by omega)]; simp [witnessFourSigma]
  exact mem_sigmaTwo.2 ⟨mem_hemisphere.2 ⟨hnorm, by rw [hω]; positivity⟩,
    mem_hemisphere.2 ⟨(norm_householderReflect hν _).trans hnorm, by rw [hHω]; positivity⟩⟩

/-- Nonemptiness of `regionYOne` for `(witnessHigherOmega 4, witnessHigherNu 4)`. -/
theorem nonempty_regionYOne_witnessFour :
    (regionYOne 1 (witnessHigherOmega 4) (witnessHigherNu 4)).Nonempty :=
  nonempty_regionYOne_witnessHigher (by omega)

/-- Nonemptiness of `regionYTwo` for `(witnessHigherOmega 4, witnessHigherNu 4)`. -/
theorem nonempty_regionYTwo_witnessFour :
    (regionYTwo 1 (witnessHigherOmega 4) (witnessHigherNu 4)).Nonempty :=
  ⟨witnessFourY, mem_regionYTwo.2
    ⟨witnessFourEta, witnessFourEta_mem_hemisphere, witnessFourSigma,
      witnessFourSigma_mem_sigmaTwo, rfl⟩⟩

/-- Membership of `witnessFourY` in `(𝒴₂ ∩ ℬ⁴₂) \ ℝν`. -/
theorem witnessFourY_mem_inter_ball_sdiff_span :
    witnessFourY ∈
      (regionYTwo 1 (witnessHigherOmega 4) (witnessHigherNu 4) ∩ Metric.ball 0 2) \
        (ℝ ∙ witnessHigherNu 4 : Set (Euc 4)) := by
  have hY2 : witnessFourY ∈ regionYTwo 1 (witnessHigherOmega 4) (witnessHigherNu 4) :=
    mem_regionYTwo.2 ⟨witnessFourEta, witnessFourEta_mem_hemisphere, witnessFourSigma,
      witnessFourSigma_mem_sigmaTwo, rfl⟩
  have hnorm_sq : ‖witnessFourY‖ ^ 2 = 2 := by
    have hortho : ⟪witnessFourEta, witnessFourSigma⟫_ℝ = 0 := by
      simp [witnessFourEta, witnessFourSigma, stdLastBasis_succ, EuclideanSpace.inner_single_left,
        Fin.last]
    rw [witnessFourY, norm_sub_sq_real, hortho,
      norm_eq_of_mem_hemisphere witnessFourEta_mem_hemisphere,
      norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ witnessFourSigma_mem_sigmaTwo)]
    ring
  have hball : witnessFourY ∈ Metric.ball (0 : Euc 4) 2 := by
    rw [Metric.mem_ball, dist_zero_right]; nlinarith [norm_nonneg witnessFourY]
  have hnot_span : witnessFourY ∉ (ℝ ∙ witnessHigherNu 4 : Set (Euc 4)) := by
    intro hmem; rcases Submodule.mem_span_singleton.1 hmem with ⟨c, hc⟩
    have h1 := congrArg (fun v : Euc 4 ↦ v 1) hc
    simp [witnessHigherNu_of_pos (by omega : 0 < 4), witnessFourY, witnessFourEta,
      witnessFourSigma, stdLastBasis_succ, Fin.last] at h1
  exact ⟨⟨hY2, hball⟩, hnot_span⟩

/-- Nonemptiness of `(𝒴₂ ∩ ℬ⁴₂) \ ℝν` for `(witnessHigherOmega 4, witnessHigherNu 4)`. -/
theorem nonempty_regionYTwo_inter_ball_sdiff_span_witnessFour :
    ((regionYTwo 1 (witnessHigherOmega 4) (witnessHigherNu 4) ∩ Metric.ball 0 2) \
      (ℝ ∙ witnessHigherNu 4 : Set (Euc 4))).Nonempty :=
  ⟨witnessFourY, witnessFourY_mem_inter_ball_sdiff_span⟩

/-- Joint witness for the 4D manifold theorem `\label{th:C}`: `C_{y', λ'}` is a nonempty smooth
`1`-manifold on an open neighborhood `V` of `witnessFourY` and a nonempty open interval `I`, with
tangent space `(span {y', σ', ν})ᗮ`. -/
theorem witnessFour_exists_nhds_levelCoupling_isManifold :
    ∃ V : Set (Euc 4), ∃ I : Set ℝ, IsOpen V ∧ witnessFourY ∈ V ∧ IsOpen I ∧ I.Nonempty ∧
      (∃ a b : ℝ, a < b ∧ I = Set.Ioo a b) ∧
      ∀ y' ∈ V, ∀ lam' ∈ I,
        (levelCoupling 1 (witnessHigherOmega 4) (witnessHigherNu 4) y' lam').Nonempty ∧
          (∃ C : ChartedSpace (Euc 1)
              (levelCoupling 1 (witnessHigherOmega 4) (witnessHigherNu 4) y' lam'),
            let := C
            IsManifold 𝓘(ℝ, Euc 1) ⊤
              (levelCoupling 1 (witnessHigherOmega 4) (witnessHigherNu 4) y' lam') ∧
              ContMDiff 𝓘(ℝ, Euc 1) 𝓘(ℝ, Euc 4) ⊤
                (Subtype.val :
                  levelCoupling 1 (witnessHigherOmega 4) (witnessHigherNu 4) y' lam' → Euc 4)) ∧
          ∀ σ' ∈ levelCoupling 1 (witnessHigherOmega 4) (witnessHigherNu 4) y' lam',
            LinearIndependent ℝ ![y', σ', witnessHigherNu 4] ∧
              tangentConeAt ℝ
                  (levelCoupling 1 (witnessHigherOmega 4) (witnessHigherNu 4) y' lam') σ' =
                ((Submodule.span ℝ ({y', σ', witnessHigherNu 4} : Set (Euc 4)))ᗮ :
                  Set (Euc 4)) := by
  have hy := witnessFourY_mem_inter_ball_sdiff_span
  rw [show (2 : ℝ) = 2 * 1 by norm_num] at hy
  exact exists_nhds_levelCoupling_isManifold (by omega : 3 < 4) one_pos
    (norm_witnessHigherNu (by omega)) hy

/-- Joint witness for `\label{thm:uq2}` in dimension `d = 4` on `witnessHigherB 4`. -/
theorem witnessFour_eq_zero_on_union {g : Euc 4 → ℂ} (hg_cont : Continuous g)
    (hg_sol : IsHomSolution 1 (witnessHigherOmega 4) (witnessHigherNu 4) (witnessHigherB 4) g) :
    ∀ y ∈ regionYOne 1 (witnessHigherOmega 4) (witnessHigherNu 4) ∪
        regionYTwo 1 (witnessHigherOmega 4) (witnessHigherNu 4),
      g y = 0 :=
  eq_zero_on_union_higher (by omega : 3 < 4) one_pos (norm_witnessHigherNu (by omega))
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (isRadialOnSigmaTwo_witnessHigherB 4)
    ((contDiffOn_witnessHigherB (by omega : 2 ≤ 4)).of_le (by simp))
    (dense_complexGrad_witnessHigherB (by omega : 3 ≤ 4)) hg_cont hg_sol

/-! ### Dimension `d = 3` joint non-vacuity witnesses (`\label{prop:uq3}`, `\label{thm:uq3}`) -/

/-- Illumination direction `η = (0, 0, 1)` on `S_{e₃}` in `Euc 3`. -/
noncomputable def witnessThreeEta : Euc 3 := stdLastBasis 3

/-- Regular coupled direction `σ = (1/3, 2/3, 2/3)` on `Σ₂` in `Euc 3`. -/
noncomputable def witnessThreeSigma : Euc 3 := WithLp.toLp 2 ![1 / 3, 2 / 3, 2 / 3]

/-- Membership of `witnessThreeEta` in `S_{e₃}`. -/
theorem witnessThreeEta_mem_hemisphere :
    witnessThreeEta ∈ hemisphere 1 (stdLastBasis 3) :=
  stdLastBasis_mem_hemisphere (by omega)

/-- Membership of `witnessThreeSigma` in `Σ₂` for `(witnessHigherOmega 3, witnessHigherNu 3)`. -/
theorem witnessThreeSigma_mem_sigmaTwo :
    witnessThreeSigma ∈ sigmaTwo 1 (witnessHigherOmega 3) (witnessHigherNu 3) := by
  have hsq : ‖witnessThreeSigma‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp [witnessThreeSigma]; norm_num
  have hnorm : ‖witnessThreeSigma‖ = 1 := by nlinarith [norm_nonneg witnessThreeSigma]
  have hν : ‖witnessHigherNu 3‖ = 1 := norm_witnessHigherNu (by omega)
  have hω : ⟪witnessThreeSigma, witnessHigherOmega 3⟫_ℝ = 1 / Real.sqrt 2 := by
    rw [inner_witnessHigherOmega (by omega)]; simp [witnessThreeSigma]; ring
  have hHω : ⟪householderReflect (witnessHigherNu 3) witnessThreeSigma,
      witnessHigherOmega 3⟫_ℝ = 1 / (3 * Real.sqrt 2) := by
    rw [inner_householderReflect_witnessHigherNu (by omega)]; simp [witnessThreeSigma]; ring
  exact mem_sigmaTwo.2 ⟨mem_hemisphere.2 ⟨hnorm, by rw [hω]; positivity⟩,
    mem_hemisphere.2 ⟨(norm_householderReflect hν _).trans hnorm, by rw [hHω]; positivity⟩⟩

/-- Nonemptiness of `regionYOne` for `(witnessHigherOmega 3, witnessHigherNu 3)`. -/
theorem nonempty_regionYOne_witnessThree :
    (regionYOne 1 (witnessHigherOmega 3) (witnessHigherNu 3)).Nonempty :=
  nonempty_regionYOne_witnessHigher (by omega)

/-- Nonemptiness of `regionYTwo` for `(witnessHigherOmega 3, witnessHigherNu 3)`. -/
theorem nonempty_regionYTwo_witnessThree :
    (regionYTwo 1 (witnessHigherOmega 3) (witnessHigherNu 3)).Nonempty :=
  ⟨witnessThreeEta - witnessThreeSigma, mem_regionYTwo.2
    ⟨witnessThreeEta, witnessThreeEta_mem_hemisphere, witnessThreeSigma,
      witnessThreeSigma_mem_sigmaTwo, rfl⟩⟩

/-- Linear independence of `(witnessThreeEta, witnessThreeSigma, witnessHigherNu 3)` in `Euc 3`. -/
theorem linearIndependent_witnessThree :
    LinearIndependent ℝ ![witnessThreeEta, witnessThreeSigma, witnessHigherNu 3] := by
  rw [← triple_product_ne_zero_iff_linearIndependent]
  have htriple : ⟪witnessThreeEta, cross3 witnessThreeSigma (witnessHigherNu 3)⟫_ℝ = -(2 / 3) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [witnessThreeEta, witnessThreeSigma, witnessHigherNu_of_pos (by omega : 0 < 3),
      stdLastBasis_succ, Fin.last, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
  rw [htriple]
  norm_num

/-- Nonvanishing of the directional derivative `fderiv ℝ (witnessHigherB 3) σ (ν ×₃ σ)` at the
regular 3D witness `σ = witnessThreeSigma`. -/
theorem fderiv_cross3_witnessHigherB_three_ne_zero :
    fderiv ℝ (witnessHigherB 3) witnessThreeSigma
      (cross3 (witnessHigherNu 3) witnessThreeSigma) ≠ 0 := by
  rw [(hasFDerivAt_witnessHigherB_on_sigmaTwo (by omega : 2 ≤ 3)
    witnessThreeSigma_mem_sigmaTwo).1]
  have hcross_ortho : ⟪witnessThreeSigma, cross3 (witnessHigherNu 3) witnessThreeSigma⟫_ℝ = 0 :=
    inner_cross3_right _ _
  have hc0 : cross3 (witnessHigherNu 3) witnessThreeSigma ⟨0, by omega⟩ = 0 := by
    simp [witnessHigherNu_of_pos (by omega : 0 < 3), witnessThreeSigma]
  have hc1 : cross3 (witnessHigherNu 3) witnessThreeSigma ⟨1, by omega⟩ = -(2 / 3) := by
    simp [witnessHigherNu_of_pos (by omega : 0 < 3), witnessThreeSigma]
  have h0 : witnessThreeSigma ⟨0, by omega⟩ = 1 / 3 := by simp [witnessThreeSigma]
  have h1 : witnessThreeSigma ⟨1, by omega⟩ = 2 / 3 := by simp [witnessThreeSigma]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, sub_apply, add_apply, smul_eq_mul,
    PiLp.proj_apply, innerSL_apply_apply, hc0, hc1, hcross_ortho, h0, h1]
  have hnz : (Real.exp (2 * (1 / 3) * (2 / 3)) *
      ((2 * (2 / 3) * 0 + 2 * (1 / 3) * -(2 / 3)) - 4 * (1 / 3) * (2 / 3) * 0) : ℝ) ≠ 0 := by
    refine mul_ne_zero (Real.exp_pos _).ne' (by norm_num)
  exact Complex.ofReal_ne_zero.mpr hnz

/-- Joint witness for `\label{prop:uq3}` at
`(witnessThreeEta, witnessThreeSigma, witnessHigherNu 3)`. -/
theorem witnessThree_eq_zero_at_regular_triple {g : Euc 3 → ℂ} (hg_cont : Continuous g)
    (hg_sol : IsHomSolution 1 (witnessHigherOmega 3) (witnessHigherNu 3) (witnessHigherB 3) g) :
    g (witnessThreeEta - witnessThreeSigma) = 0 :=
  eq_zero_of_fderiv_cross3_ne_zero one_pos (norm_witnessHigherNu (by omega))
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (isRadialOnSigmaTwo_witnessHigherB 3) (nonvanishingOnSigmaTwoNbhd_witnessHigherB 3)
    ((contDiffOn_witnessHigherB (by omega : 2 ≤ 3)).of_le (by norm_num))
    witnessThreeEta_mem_hemisphere witnessThreeSigma_mem_sigmaTwo
    linearIndependent_witnessThree hg_cont hg_sol fderiv_cross3_witnessHigherB_three_ne_zero

/-- Joint witness for `\label{thm:uq3}` in dimension `d = 3` on `witnessHigherB 3`. -/
theorem witnessThree_eq_zero_on_union {g : Euc 3 → ℂ} (hg_cont : Continuous g)
    (hg_sol : IsHomSolution 1 (witnessHigherOmega 3) (witnessHigherNu 3) (witnessHigherB 3) g) :
    ∀ y ∈ regionYOne 1 (witnessHigherOmega 3) (witnessHigherNu 3) ∪
        regionYTwo 1 (witnessHigherOmega 3) (witnessHigherNu 3),
      g y = 0 :=
  eq_zero_on_union_three one_pos (norm_witnessHigherNu (by omega))
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (isRadialOnSigmaTwo_witnessHigherB 3) (nonvanishingOnSigmaTwoNbhd_witnessHigherB 3)
    ((contDiffOn_witnessHigherB (by omega : 2 ≤ 3)).of_le (by norm_num))
    (dense_complexGrad_witnessHigherB (by omega : 3 ≤ 3)) hg_cont hg_sol

/-- Joint witness for `\label{lem:openBy}` in dimension `d = 3`: overlapping shifted coupling sets
around `witnessThreeEta - witnessThreeSigma`. -/
theorem witnessThree_exists_ne_couplingSet_inter_openSegment :
    ∃ ytilde ∈ Metric.ball (0 : Euc 3) (2 * 1),
      ytilde ∈ ({witnessThreeEta - witnessThreeSigma} +
        (ℝ ∙ witnessHigherNu 3 : Set (Euc 3))) ∧
      ytilde ≠ witnessThreeEta - witnessThreeSigma ∧
      ∃ a b : ℝ, a < b ∧
        {(witnessThreeEta - witnessThreeSigma) + (2 * lam) • witnessHigherNu 3 |
            lam ∈ Set.Ioo a b} ⊆
          couplingSet 1 (witnessHigherOmega 3) (witnessHigherNu 3)
              (witnessThreeEta - witnessThreeSigma) ∩
            couplingSet 1 (witnessHigherOmega 3) (witnessHigherNu 3) ytilde := by
  have hnorm_sq : ‖witnessThreeEta - witnessThreeSigma‖ ^ 2 = 2 / 3 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp [witnessThreeEta, witnessThreeSigma, stdLastBasis_succ, Fin.last]; norm_num
  have hball : witnessThreeEta - witnessThreeSigma ∈ Metric.ball (0 : Euc 3) (2 * 1) := by
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg (witnessThreeEta - witnessThreeSigma)]
  have hnot_span :
      witnessThreeEta - witnessThreeSigma ∉ (ℝ ∙ witnessHigherNu 3 : Set (Euc 3)) := by
    intro hmem; rcases Submodule.mem_span_singleton.1 hmem with ⟨c, hc⟩
    have h1 := congrArg (fun v : Euc 3 ↦ v 1) hc
    simp [witnessHigherNu_of_pos (by omega : 0 < 3), witnessThreeEta, witnessThreeSigma,
      stdLastBasis_succ, Fin.last] at h1
  have hFy : (couplingSet 1 (witnessHigherOmega 3) (witnessHigherNu 3)
      (witnessThreeEta - witnessThreeSigma)).Nonempty :=
    ⟨witnessThreeEta - householderReflect (witnessHigherNu 3) witnessThreeSigma,
      mem_couplingSet.2 ⟨witnessThreeEta, witnessThreeEta_mem_hemisphere, witnessThreeSigma,
        witnessThreeSigma_mem_sigmaTwo, rfl, rfl⟩⟩
  exact exists_ne_couplingSet_inter_openSegment (by omega : 3 ≤ 3) one_pos
    (norm_witnessHigherNu (by omega)) hball hnot_span hFy

/-! ### Dimension `d = 2` Gaussian Herglotz beam and measure dichotomy -/

/-- Exact rational illumination direction `ω = (4/5, -3/5)` in `Euc 2`. -/
noncomputable def witnessTwoBeamOmega : Euc 2 := WithLp.toLp 2 ![4 / 5, -(3 / 5)]

/-- Exact rational scan normal `ν = (7/25, 24/25)` in `Euc 2`. -/
noncomputable def witnessTwoBeamNu : Euc 2 := WithLp.toLp 2 ![7 / 25, 24 / 25]

/-- Coefficient ratio `b = bOfHerglotz 1 (gaussianHerglotz witnessTwoBeamOmega 1) witnessTwoBeamNu`
in `Euc 2`. -/
noncomputable def witnessTwoBeamB : Euc 2 → ℂ :=
  bOfHerglotz 1 (gaussianHerglotz witnessTwoBeamOmega 1) witnessTwoBeamNu

theorem witnessTwoBeamOmega_def :
    witnessTwoBeamOmega = WithLp.toLp 2 ![4 / 5, -(3 / 5)] := rfl

theorem witnessTwoBeamNu_def :
    witnessTwoBeamNu = WithLp.toLp 2 ![7 / 25, 24 / 25] := rfl

theorem witnessTwoBeamB_def :
    witnessTwoBeamB =
      bOfHerglotz 1 (gaussianHerglotz witnessTwoBeamOmega 1) witnessTwoBeamNu := rfl

private lemma inner_sub_proj_unit {d : ℕ} (u e : Euc d) (he : ‖e‖ = 1) :
    ⟪u - ⟪u, e⟫_ℝ • e, e⟫_ℝ = 0 := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one,
    sub_self]

private lemma norm_eq_one_of_sq_eq_one {d : ℕ} {x : Euc d} (h : ‖x‖ ^ 2 = 1) : ‖x‖ = 1 := by
  nlinarith [norm_nonneg x]

private lemma inner_toLp_two (a b c d : ℝ) :
    ⟪(WithLp.toLp 2 ![a, b] : Euc 2), WithLp.toLp 2 ![c, d]⟫_ℝ = a * c + b * d := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring

private lemma norm_toLp_two_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![a, b] : Euc 2)‖ = 1 :=
  norm_eq_one_of_sq_eq_one (by rw [← real_inner_self_eq_norm_sq, inner_toLp_two]; linarith)

private lemma householderReflect_toLp_two (a b u v : ℝ) :
    householderReflect (WithLp.toLp 2 ![u, v]) (WithLp.toLp 2 ![a, b]) =
      WithLp.toLp 2 ![a - 2 * (a * u + b * v) * u, b - 2 * (a * u + b * v) * v] := by
  rw [householderReflect_def, inner_toLp_two]; ext i; fin_cases i <;> simp

/-- Unit norm of `witnessTwoBeamOmega`. -/
theorem norm_witnessTwoBeamOmega : ‖witnessTwoBeamOmega‖ = 1 := norm_toLp_two_eq_one (by norm_num)

/-- Unit norm of `witnessTwoBeamNu`. -/
theorem norm_witnessTwoBeamNu : ‖witnessTwoBeamNu‖ = 1 := norm_toLp_two_eq_one (by norm_num)

/-- `witnessTwoBeamB` is radially constant on `Σ_{2, 1/2}`. -/
theorem isRadialOnSigmaTwo_witnessTwoBeamB :
    IsRadialOnSigmaTwo 1 witnessTwoBeamOmega witnessTwoBeamNu (1 / 2) witnessTwoBeamB :=
  isRadialOnSigmaTwo_bOfHerglotz one_pos _ _ _ (by norm_num)

/-- `witnessTwoBeamB` vanishes nowhere on `Σ_{2, 1/2}`. -/
theorem nonvanishingOnSigmaTwoNbhd_witnessTwoBeamB :
    NonvanishingOnSigmaTwoNbhd 1 witnessTwoBeamOmega witnessTwoBeamNu (1 / 2) witnessTwoBeamB :=
  nonvanishingOnSigmaTwoNbhd_bOfHerglotz one_pos
    (fun _ hs ↦ (gaussianHerglotz_ne_zero_iff _ _ _).2 (inner_pos_of_mem_hemisphere hs))
    (by norm_num)

/-- `witnessTwoBeamB` satisfies `b(τ) b(H_ν τ) = 1` on `Σ₂`. -/
theorem isReciprocalOnSigmaTwo_witnessTwoBeamB :
    IsReciprocalOnSigmaTwo 1 witnessTwoBeamOmega witnessTwoBeamNu witnessTwoBeamB :=
  isReciprocalOnSigmaTwo_bOfHerglotz one_pos norm_witnessTwoBeamNu
    fun _ hs ↦ (gaussianHerglotz_ne_zero_iff _ _ _).2 (inner_pos_of_mem_hemisphere hs)

private lemma witnessTwoBeamB_ne_zero_on_sigmaTwo :
    ∀ σ ∈ sigmaTwo 1 witnessTwoBeamOmega witnessTwoBeamNu, witnessTwoBeamB σ ≠ 0 :=
  fun _ hσ ↦ ne_zero_of_nonvanishing nonvanishingOnSigmaTwoNbhd_witnessTwoBeamB (by norm_num) hσ

private lemma inner_toLp_two_pos {a b c d : ℝ} (h : 0 < a * c + b * d) :
    0 < ⟪(WithLp.toLp 2 ![a, b] : Euc 2), WithLp.toLp 2 ![c, d]⟫_ℝ := by
  rw [inner_toLp_two]; exact h

private lemma isOpen_pos_on_prod {f : Euc 2 × Euc 2 → ℝ} (hf : Continuous f) :
    IsOpen {p : Euc 2 × Euc 2 | 0 < f p} := isOpen_Ioi.preimage hf

private lemma isOpen_neg_on_prod {f : Euc 2 × Euc 2 → ℝ} (hf : Continuous f) :
    IsOpen {p : Euc 2 × Euc 2 | f p < 0} := isOpen_Iio.preimage hf

private lemma norm_sq_half_add_sqrt_eq_one {y u : Euc 2} {a : ℝ} (habs : |a| = 1 / 2)
    (hy : ‖y‖ ^ 2 < 4) (hu : ‖u‖ = 1) (hyu : ⟪y, u⟫_ℝ = 0) :
    ‖a • y + Real.sqrt (1 - ‖y‖ ^ 2 / 4) • u‖ ^ 2 = 1 := by
  have horth : ⟪a • y, Real.sqrt (1 - ‖y‖ ^ 2 / 4) • u⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, hyu, mul_zero, mul_zero]
  have hrad : 0 ≤ 1 - ‖y‖ ^ 2 / 4 := by linarith
  rw [norm_add_sq_real, horth, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hu,
    mul_one, Real.norm_eq_abs, habs, mul_pow, Real.sq_sqrt hrad]
  ring

private noncomputable def circleDiffUnit (u₀ y' : Euc 2) : Euc 2 :=
  let e₀ := (1 / ‖y'‖) • y'
  let uPerp := u₀ - ⟪u₀, e₀⟫_ℝ • e₀
  (1 / ‖uPerp‖) • uPerp

private noncomputable def circleDiffSigma (u₀ y' : Euc 2) : Euc 2 :=
  -(1 / 2 : ℝ) • y' + Real.sqrt (1 - ‖y'‖ ^ 2 / 4) • circleDiffUnit u₀ y'

private lemma stdLastBasis_two_eq : stdLastBasis 2 = WithLp.toLp 2 ![0, 1] := by
  ext i; fin_cases i <;> simp [stdLastBasis_succ, Fin.last]

private lemma neg_stdLastBasis_two_eq : -stdLastBasis 2 = WithLp.toLp 2 ![0, -1] := by
  rw [stdLastBasis_two_eq]; ext i; fin_cases i <;> simp

private lemma volume_pos_of_ball_subset {y : Euc 2} {r : ℝ} (hr : 0 < r) {s : Set (Euc 2)}
    (hsub : Metric.ball y r ⊆ s) : 0 < MeasureTheory.volume s :=
  (Metric.isOpen_ball.measure_pos MeasureTheory.volume ⟨y, Metric.mem_ball_self hr⟩).trans_le
    (MeasureTheory.measure_mono hsub)

private lemma norm_unit_smul_two {v : Euc 2} (hv : v ≠ 0) : ‖(1 / ‖v‖) • v‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 (norm_nonneg _)),
    one_div_mul_cancel (norm_ne_zero_iff.2 hv)]

private lemma exists_ball_circle_diff_open {η₀ σ₀ : Euc 2} (hη₀ : ‖η₀‖ = 1) (hσ₀ : ‖σ₀‖ = 1)
    (hy_ne : η₀ - σ₀ ≠ 0) (hy_lt : ‖η₀ - σ₀‖ < 2) {P : Set (Euc 2 × Euc 2)}
    (hP_open : IsOpen P) (hP_mem : (η₀, σ₀) ∈ P) :
    ∃ r > 0, ∀ y' ∈ Metric.ball (η₀ - σ₀) r,
      ∃ η' σ' : Euc 2, ‖η'‖ = 1 ∧ ‖σ'‖ = 1 ∧ y' ≠ 0 ∧ η' - σ' = y' ∧ (η', σ') ∈ P := by
  let y₀ := η₀ - σ₀
  have hsum_sq : ‖σ₀ + y₀‖ ^ 2 = 1 := by rw [show σ₀ + y₀ = η₀ by dsimp [y₀]; abel, hη₀, one_pow]
  have hadd_sq := norm_add_sq_real σ₀ y₀
  rw [hσ₀, one_pow] at hadd_sq
  have hinner_y : ⟪σ₀, y₀⟫_ℝ = -(‖y₀‖ ^ 2 / 2) := by linarith
  let w₀ := σ₀ + (1 / 2 : ℝ) • y₀
  have hw₀_y : ⟪w₀, y₀⟫_ℝ = 0 := by
    dsimp only [w₀]; rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hinner_y]
    ring
  have hw₀_sq : ‖w₀‖ ^ 2 = 1 - ‖y₀‖ ^ 2 / 4 := by
    dsimp only [w₀]; rw [norm_add_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (by norm_num), hσ₀, hinner_y]; ring
  have hy₀_sq_lt : ‖y₀‖ ^ 2 < 4 := by
    have := (sq_lt_sq₀ (norm_nonneg y₀) (by norm_num)).2 hy_lt; linarith
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.2 fun h0 ↦ by
    have hpos : 0 < ‖w₀‖ ^ 2 := by linarith
    simp [h0] at hpos
  let u₀ := (1 / ‖w₀‖) • w₀
  have hu₀_norm : ‖u₀‖ = 1 := norm_unit_smul_two (norm_pos_iff.1 hw₀_pos)
  have huPerp_at : u₀ - ⟪u₀, (1 / ‖y₀‖) • y₀⟫_ℝ • ((1 / ‖y₀‖) • y₀) = u₀ := by
    rw [real_inner_smul_right, show ⟪u₀, y₀⟫_ℝ = 0 by
      dsimp only [u₀]; rw [real_inner_smul_left, hw₀_y, mul_zero], mul_zero, zero_smul, sub_zero]
  have huPerp_at_ne : u₀ - ⟪u₀, (1 / ‖y₀‖) • y₀⟫_ℝ • ((1 / ‖y₀‖) • y₀) ≠ 0 := by
    rw [huPerp_at]; exact norm_ne_zero_iff.1 (by simp [hu₀_norm])
  have hcont_uPerp : ContinuousAt (fun y' : Euc 2 ↦
      u₀ - ⟪u₀, (1 / ‖y'‖) • y'⟫_ℝ • ((1 / ‖y'‖) • y')) y₀ := by
    have he₀ : ContinuousAt (fun y' : Euc 2 ↦ (1 / ‖y'‖) • y') y₀ :=
      (continuousAt_const.div continuous_norm.continuousAt (norm_ne_zero_iff.2 hy_ne)).smul
        continuousAt_id
    exact continuousAt_const.sub ((continuousAt_const.inner (𝕜 := ℝ) he₀).smul he₀)
  have hcont_unit : ContinuousAt (circleDiffUnit u₀) y₀ :=
    (continuousAt_const.div hcont_uPerp.norm (norm_ne_zero_iff.2 huPerp_at_ne)).smul hcont_uPerp
  have hcont_sig : ContinuousAt (circleDiffSigma u₀) y₀ :=
    ((continuousAt_const : ContinuousAt (fun _ : Euc 2 ↦ -(1 / 2 : ℝ)) y₀).smul
      continuousAt_id).add
      (((continuousAt_const.sub ((continuous_norm.continuousAt.pow 2).div_const 4)).sqrt).smul
        hcont_unit)
  have hσ_at : circleDiffSigma u₀ y₀ = σ₀ := by
    have hunit_at : circleDiffUnit u₀ y₀ = u₀ := by
      dsimp only [circleDiffUnit]; rw [huPerp_at, hu₀_norm, div_one, one_smul]
    dsimp only [circleDiffSigma]; rw [hunit_at, ← hw₀_sq, Real.sqrt_sq hw₀_pos.le]
    dsimp only [u₀]; rw [smul_smul, mul_one_div, div_self hw₀_pos.ne', one_smul]; dsimp only [w₀]
    module
  have hpair_at : (circleDiffSigma u₀ y₀ + y₀, circleDiffSigma u₀ y₀) = (η₀, σ₀) := by
    rw [hσ_at]; ext <;> simp [y₀]
  have h1 : ∀ᶠ y' : Euc 2 in 𝓝 y₀, y' ≠ 0 := isOpen_ne.mem_nhds hy_ne
  have h2 : ∀ᶠ y' : Euc 2 in 𝓝 y₀, ‖y'‖ < 2 :=
    continuous_norm.continuousAt.eventually (isOpen_Iio.mem_nhds hy_lt)
  have h3 : ∀ᶠ y' : Euc 2 in 𝓝 y₀, u₀ - ⟪u₀, (1 / ‖y'‖) • y'⟫_ℝ • ((1 / ‖y'‖) • y') ≠ 0 :=
    hcont_uPerp.eventually (isOpen_ne.mem_nhds huPerp_at_ne)
  have hcont_pair :
      ContinuousAt (fun y' : Euc 2 ↦ (circleDiffSigma u₀ y' + y', circleDiffSigma u₀ y')) y₀ :=
    (hcont_sig.add continuousAt_id).prodMk hcont_sig
  have h4 : ∀ᶠ y' : Euc 2 in 𝓝 y₀, (circleDiffSigma u₀ y' + y', circleDiffSigma u₀ y') ∈ P :=
    hcont_pair.preimage_mem_nhds (hP_open.mem_nhds (by rwa [hpair_at]))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 (h1.and (h2.and (h3.and h4)))
  refine ⟨r, hr_pos, fun y' hy' ↦ ?_⟩
  obtain ⟨hy'_ne, hy'_lt, hu_ne, hP'⟩ := hr_sub hy'
  let e₀ := (1 / ‖y'‖) • y'; let u₁ := circleDiffUnit u₀ y'
  have he₀_norm : ‖e₀‖ = 1 := norm_unit_smul_two hy'_ne
  have hu₁_norm : ‖u₁‖ = 1 := norm_unit_smul_two hu_ne
  have hy'_u₁ : ⟪y', u₁⟫_ℝ = 0 := by
    rw [real_inner_comm]
    have hy'_eq : ‖y'‖ • e₀ = y' := by
      dsimp only [e₀]; rw [smul_smul, mul_one_div, div_self (norm_ne_zero_iff.2 hy'_ne), one_smul]
    conv_lhs => rhs; rw [← hy'_eq]
    rw [real_inner_smul_right]
    have hsmul_u₁ : u₁ = (1 / ‖u₀ - ⟪u₀, e₀⟫_ℝ • e₀‖) • (u₀ - ⟪u₀, e₀⟫_ℝ • e₀) := rfl
    rw [hsmul_u₁, real_inner_smul_left, inner_sub_proj_unit u₀ e₀ he₀_norm, mul_zero, mul_zero]
  have hy'_sq_lt : ‖y'‖ ^ 2 < 4 := by
    have := (sq_lt_sq₀ (norm_nonneg y') (by norm_num)).2 hy'_lt; linarith
  let σ' := circleDiffSigma u₀ y'; let η' := σ' + y'
  have hσ'_sq : ‖σ'‖ ^ 2 = 1 :=
    norm_sq_half_add_sqrt_eq_one (by norm_num : |-(1 / 2 : ℝ)| = 1 / 2) hy'_sq_lt hu₁_norm hy'_u₁
  have hη'_sq : ‖η'‖ ^ 2 = 1 := by
    rw [show η' = (1 / 2 : ℝ) • y' + Real.sqrt (1 - ‖y'‖ ^ 2 / 4) • u₁ by
      dsimp only [η', σ', circleDiffSigma]; module]
    exact norm_sq_half_add_sqrt_eq_one (by norm_num : |(1 / 2 : ℝ)| = 1 / 2) hy'_sq_lt hu₁_norm
      hy'_u₁
  exact ⟨η', σ', norm_eq_one_of_sq_eq_one hη'_sq, norm_eq_one_of_sq_eq_one hσ'_sq, hy'_ne,
    by dsimp only [η']; abel, hP'⟩

/-- Nonemptiness of `regionYOne` for `(witnessTwoBeamOmega, witnessTwoBeamNu)`. -/
theorem nonempty_regionYOne_witnessTwoBeam :
    (regionYOne 1 witnessTwoBeamOmega witnessTwoBeamNu).Nonempty := by
  let η₀ : Euc 2 := WithLp.toLp 2 ![0, 1]; let σ₀ : Euc 2 := WithLp.toLp 2 ![3 / 5, -(4 / 5)]
  have hneg_σ₀ : -σ₀ = WithLp.toLp 2 ![-(3 / 5), 4 / 5] := by ext i; fin_cases i <;> simp [σ₀]
  have hneg_η₀ : -η₀ = WithLp.toLp 2 ![0, -1] := by ext i; fin_cases i <;> simp [η₀]
  have hHneg_η₀ : householderReflect witnessTwoBeamNu (-η₀) =
      WithLp.toLp 2 ![336 / 625, 527 / 625] := by
    rw [hneg_η₀, witnessTwoBeamNu_def, householderReflect_toLp_two]
    ext i; fin_cases i <;> simp <;> norm_num
  have hη_mem : -σ₀ ∈ hemisphere 1 (stdLastBasis 2) :=
    mem_hemisphere.2 ⟨by rw [norm_neg]; exact norm_toLp_two_eq_one (by norm_num),
      by rw [hneg_σ₀, stdLastBasis_two_eq]; exact inner_toLp_two_pos (by norm_num)⟩
  have hσ_mem : -η₀ ∈ sigmaOne 1 witnessTwoBeamOmega witnessTwoBeamNu := by
    refine mem_sigmaOne.2 ⟨mem_hemisphere.2
        ⟨by rw [norm_neg]; exact norm_toLp_two_eq_one (by norm_num),
         by rw [hneg_η₀, witnessTwoBeamOmega_def]; exact inner_toLp_two_pos (by norm_num)⟩,
      fun h ↦ ?_⟩
    have hp := inner_pos_of_mem_hemisphere h
    rw [hHneg_η₀, witnessTwoBeamOmega_def, inner_toLp_two] at hp; norm_num at hp
  exact ⟨(-σ₀) - (-η₀), mem_regionYOne.2 ⟨-σ₀, hη_mem, -η₀, hσ_mem, rfl⟩⟩

/-- Open ball inside `tildeY 1 witnessTwoBeamOmega witnessTwoBeamNu` witness:
`(η, σ) = ((0, 1), (3/5, -4/5))` gives `y₀ = η - H_ν σ ∈ interior tildeY`, hence `tildeY` and
`𝒴₁ ∪ tildeY` have strictly positive 2D Lebesgue measure. -/
theorem witnessTwoBeam_tildeY_nonempty_and_pos_volume :
    (tildeY 1 witnessTwoBeamOmega witnessTwoBeamNu).Nonempty ∧
      (∃ y₀ : Euc 2, ∃ r > 0,
        Metric.ball y₀ r ⊆ tildeY 1 witnessTwoBeamOmega witnessTwoBeamNu) ∧
      0 < MeasureTheory.volume (tildeY 1 witnessTwoBeamOmega witnessTwoBeamNu) ∧
      0 < MeasureTheory.volume
        (regionYOne 1 witnessTwoBeamOmega witnessTwoBeamNu ∪
          tildeY 1 witnessTwoBeamOmega witnessTwoBeamNu) := by
  let ω := witnessTwoBeamOmega; let ν := witnessTwoBeamNu
  let η₀ : Euc 2 := WithLp.toLp 2 ![0, 1]; let σ₀ : Euc 2 := WithLp.toLp 2 ![3 / 5, -(4 / 5)]
  let τ₀ : Euc 2 := householderReflect ν σ₀
  have hν_norm : ‖ν‖ = 1 := norm_witnessTwoBeamNu
  have hη₀_norm : ‖η₀‖ = 1 := norm_toLp_two_eq_one (by norm_num)
  have hτ₀_norm : ‖τ₀‖ = 1 := by
    rw [norm_householderReflect hν_norm]; exact norm_toLp_two_eq_one (by norm_num)
  have hτ₀_val : τ₀ = WithLp.toLp 2 ![117 / 125, 44 / 125] := by
    dsimp only [τ₀, σ₀, ν, witnessTwoBeamNu]; rw [householderReflect_toLp_two]
    ext i; fin_cases i <;> simp <;> norm_num
  have hdiff_ne : η₀ - τ₀ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : Euc 2 ↦ v 0) h0; simp [η₀, hτ₀_val] at h1
  have hdiff_lt : ‖η₀ - τ₀‖ < 2 := by
    have hsq : ‖η₀ - τ₀‖ ^ 2 = 162 / 125 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp [η₀, hτ₀_val]; norm_num
    nlinarith [norm_nonneg (η₀ - τ₀)]
  let P : Set (Euc 2 × Euc 2) :=
    {p | 0 < ⟪p.1, stdLastBasis 2⟫_ℝ} ∩ {p | 0 < ⟪-p.1, ω⟫_ℝ} ∩
      {p | ⟪householderReflect ν (-p.1), ω⟫_ℝ < 0} ∩ {p | 0 < ⟪p.2, ω⟫_ℝ} ∩
      {p | 0 < ⟪householderReflect ν p.2, ω⟫_ℝ} ∩
      {p | 0 < ⟪householderReflect ν p.2, -stdLastBasis 2⟫_ℝ} ∩ {p | ⟪p.2, -stdLastBasis 2⟫_ℝ < 0}
  have hP_open : IsOpen P :=
    ((((((isOpen_pos_on_prod (continuous_fst.inner continuous_const)).inter
      (isOpen_pos_on_prod (continuous_fst.neg.inner continuous_const))).inter
      (isOpen_neg_on_prod (((continuous_householderReflect ν).comp continuous_fst.neg).inner
        continuous_const))).inter
      (isOpen_pos_on_prod (continuous_snd.inner continuous_const))).inter
      (isOpen_pos_on_prod (((continuous_householderReflect ν).comp continuous_snd).inner
        continuous_const))).inter
      (isOpen_pos_on_prod (((continuous_householderReflect ν).comp continuous_snd).inner
        continuous_const))).inter
      (isOpen_neg_on_prod (continuous_snd.inner continuous_const))
  have hP_mem : (η₀, τ₀) ∈ P := by
    have hneg_η₀ : -η₀ = WithLp.toLp 2 ![0, -1] := by ext i; fin_cases i <;> simp [η₀]
    have hHη : householderReflect ν (-η₀) = WithLp.toLp 2 ![336 / 625, 527 / 625] := by
      rw [hneg_η₀, show ν = WithLp.toLp 2 ![7 / 25, 24 / 25] from rfl, householderReflect_toLp_two]
      ext i; fin_cases i <;> simp <;> norm_num
    have hHτ : householderReflect ν τ₀ = σ₀ := by
      simp [τ₀, householderReflect_householderReflect hν_norm]
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · change 0 < ⟪η₀, stdLastBasis 2⟫_ℝ; rw [stdLastBasis_two_eq]
      exact inner_toLp_two_pos (by norm_num)
    · change 0 < ⟪-η₀, ω⟫_ℝ; rw [hneg_η₀]; dsimp only [ω]; rw [witnessTwoBeamOmega_def]
      exact inner_toLp_two_pos (by norm_num)
    · change ⟪householderReflect ν (-η₀), ω⟫_ℝ < 0; rw [hHη]; dsimp only [ω]
      rw [witnessTwoBeamOmega_def, inner_toLp_two]; norm_num
    · change 0 < ⟪τ₀, ω⟫_ℝ; rw [hτ₀_val]; dsimp only [ω]; rw [witnessTwoBeamOmega_def]
      exact inner_toLp_two_pos (by norm_num)
    · change 0 < ⟪householderReflect ν τ₀, ω⟫_ℝ; rw [hHτ]; dsimp only [ω]
      rw [witnessTwoBeamOmega_def]; exact inner_toLp_two_pos (by norm_num)
    · change 0 < ⟪householderReflect ν τ₀, -stdLastBasis 2⟫_ℝ; rw [hHτ, neg_stdLastBasis_two_eq]
      exact inner_toLp_two_pos (by norm_num)
    · change ⟪τ₀, -stdLastBasis 2⟫_ℝ < 0; rw [hτ₀_val, neg_stdLastBasis_two_eq, inner_toLp_two]
      norm_num
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    exists_ball_circle_diff_open hη₀_norm hτ₀_norm hdiff_ne hdiff_lt hP_open hP_mem
  have hball_sub : Metric.ball (η₀ - τ₀) r ⊆ tildeY 1 ω ν := by
    intro y' hy'
    obtain ⟨η', τ', hη'_norm, hτ'_norm, _, rfl, hP'⟩ := hr_sub y' hy'
    rcases hP' with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    change 0 < ⟪η', stdLastBasis 2⟫_ℝ at h1; change 0 < ⟪-η', ω⟫_ℝ at h2
    change ⟪householderReflect ν (-η'), ω⟫_ℝ < 0 at h3; change 0 < ⟪τ', ω⟫_ℝ at h4
    change 0 < ⟪householderReflect ν τ', ω⟫_ℝ at h5
    change 0 < ⟪householderReflect ν τ', -stdLastBasis 2⟫_ℝ at h6
    change ⟪τ', -stdLastBasis 2⟫_ℝ < 0 at h7
    let σ' := householderReflect ν τ'
    have hσ'_norm : ‖σ'‖ = 1 := by rw [norm_householderReflect hν_norm, hτ'_norm]
    have hHσ' : householderReflect ν σ' = τ' := householderReflect_householderReflect hν_norm τ'
    refine mem_tildeY.2 ⟨η', ⟨Set.mem_neg.2 (mem_sigmaOne.2
        ⟨mem_hemisphere.2 ⟨by simpa using hη'_norm, h2⟩,
        fun h ↦ lt_irrefl _ (h3.trans (inner_pos_of_mem_hemisphere h))⟩),
      mem_hemisphere.2 ⟨hη'_norm, h1⟩⟩,
      σ', ⟨mem_sigmaTwo.2 ⟨mem_hemisphere.2 ⟨hσ'_norm, h5⟩,
        mem_hemisphere.2 ⟨by rw [hHσ']; exact hτ'_norm, by rwa [hHσ']⟩⟩,
      mem_hemisphere.2 ⟨hσ'_norm, h6⟩⟩,
      fun h ↦ lt_irrefl _ (by rw [hHσ'] at h; exact h7.trans (inner_pos_of_mem_hemisphere h)),
      by rw [hHσ']⟩
  have hvol_tilde : 0 < MeasureTheory.volume (tildeY 1 ω ν) :=
    volume_pos_of_ball_subset hr_pos hball_sub
  exact ⟨⟨η₀ - τ₀, hball_sub (Metric.mem_ball_self hr_pos)⟩, ⟨η₀ - τ₀, r, hr_pos, hball_sub⟩,
    hvol_tilde, hvol_tilde.trans_le (MeasureTheory.measure_mono Set.subset_union_right)⟩

private lemma isFourEdgeComponent_of_witness {ω ν η' σ' : Euc 2} (hν : ‖ν‖ = 1)
    (hη' : η' ∈ (-sigmaTwo 1 ω ν) ∩ hemisphere 1 (stdLastBasis 2))
    (hσ' : σ' ∈ sigmaTwo 1 ω ν ∩ hemisphere 1 (-stdLastBasis 2))
    (hHη' : householderReflect ν η' ∈ hemisphere 1 (stdLastBasis 2))
    (hHσ' : householderReflect ν σ' ∈ hemisphere 1 (-stdLastBasis 2))
    (hnd : η' - σ' ∈ nondegYTwo 1 ω ν) :
    let u₀ : regionYTwo 1 ω ν := ⟨η' - σ', nondegYTwo_subset_regionYTwo 1 ω ν hnd⟩
    IsFourEdgeComponent 1 ω ν ((couplingGraph 1 ω ν).connectedComponentMk u₀) := by
  intro u₀; let C := (couplingGraph 1 ω ν).connectedComponentMk u₀
  have hu₀C : u₀ ∈ C := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
  have hne := nondegYTwo_quadruple_pairwise_ne hν hnd hη'.2 hσ'.1
  have hHσ'_sig := (householderReflect_mem_sigmaTwo_iff hν).2 hσ'.1
  have hneg_σ' := neg_mem_hemisphere_iff.2 hσ'.2
  have hneg_Hσ' := neg_mem_hemisphere_iff.2 hHσ'
  have hneg_η' : -η' ∈ sigmaTwo 1 ω ν := Set.mem_neg.1 hη'.1
  have hneg_Hη' : -householderReflect ν η' ∈ sigmaTwo 1 ω ν := by
    rw [← householderReflect_neg]; exact (householderReflect_mem_sigmaTwo_iff hν).2 hneg_η'
  let u₁ : regionYTwo 1 ω ν := ⟨η' - householderReflect ν σ', ⟨η', hη'.2, _, hHσ'_sig, rfl⟩⟩
  let u₂ : regionYTwo 1 ω ν := ⟨householderReflect ν η' - σ', ⟨-σ', hneg_σ', _, hneg_Hη', by abel⟩⟩
  let u₃ : regionYTwo 1 ω ν :=
    ⟨householderReflect ν η' - householderReflect ν σ',
      ⟨-householderReflect ν σ', hneg_Hσ', _, hneg_Hη', by abel⟩⟩
  have hadj01 : (couplingGraph 1 ω ν).Adj u₀ u₁ :=
    (couplingGraph_adj_iff hν).2 ⟨hne.1, mem_couplingSet.2 ⟨η', hη'.2, σ', hσ'.1, rfl, rfl⟩⟩
  have hadj02 : (couplingGraph 1 ω ν).Adj u₀ u₂ :=
    (couplingGraph_adj_iff hν).2 ⟨hne.2.1, mem_couplingSet.2
      ⟨-σ', hneg_σ', -η', hneg_η', by dsimp [u₀]; abel,
        by dsimp [u₂]; rw [householderReflect_neg]; abel⟩⟩
  have hadj13 : (couplingGraph 1 ω ν).Adj u₁ u₃ :=
    (couplingGraph_adj_iff hν).2 ⟨hne.2.2.2.2.1, mem_couplingSet.2
      ⟨-householderReflect ν σ', hneg_Hσ', -η', hneg_η', by dsimp [u₁]; abel,
        by dsimp [u₃]; rw [householderReflect_neg]; abel⟩⟩
  have hadj23 : (couplingGraph 1 ω ν).Adj u₂ u₃ :=
    (couplingGraph_adj_iff hν).2 ⟨hne.2.2.2.2.2, mem_couplingSet.2
      ⟨householderReflect ν η', hHη', σ', hσ'.1, rfl, rfl⟩⟩
  have hu₁C : u₁ ∈ C := (C.mem_supp_congr_adj hadj01).1 hu₀C
  have hu₂C : u₂ ∈ C := (C.mem_supp_congr_adj hadj02).1 hu₀C
  have hu₃C : u₃ ∈ C := (C.mem_supp_congr_adj hadj13).1 hu₁C
  have hdistinct_four : ∀ a b c : Euc 2, Subtype.val '' C.supp = {a, b, c} → False := by
    intro a b c hsupp
    have hm₀ : u₀.1 ∈ ({a, b, c} : Set (Euc 2)) := hsupp ▸ ⟨u₀, hu₀C, rfl⟩
    have hm₁ : u₁.1 ∈ ({a, b, c} : Set (Euc 2)) := hsupp ▸ ⟨u₁, hu₁C, rfl⟩
    have hm₂ : u₂.1 ∈ ({a, b, c} : Set (Euc 2)) := hsupp ▸ ⟨u₂, hu₂C, rfl⟩
    have hm₃ : u₃.1 ∈ ({a, b, c} : Set (Euc 2)) := hsupp ▸ ⟨u₃, hu₃C, rfl⟩
    rcases hm₀ with rfl | rfl | rfl <;> rcases hm₁ with h1 | h1 | h1 <;>
        rcases hm₂ with h2 | h2 | h2 <;> rcases hm₃ with h3 | h3 | h3 <;>
      first
        | exact hne.1 h1.symm | exact hne.2.1 h2.symm | exact hne.2.2.1 h3.symm
        | exact hne.2.2.2.1 (h1.trans h2.symm) | exact hne.2.2.2.2.1 (h1.trans h3.symm)
        | exact hne.2.2.2.2.2 (h2.trans h3.symm)
  rcases connectedComponent_classification_of_mem_nondegYTwo hν ⟨u₀, hu₀C, hnd⟩ with
    h1 | h2 | h3 | h4
  · rcases (isOneEdgeComponent_def 1 ω ν C).1 h1 with ⟨η₁, _, σ₁, _, _, _, hsupp, _⟩
    exact False.elim (hdistinct_four (η₁ - σ₁) (η₁ - householderReflect ν σ₁)
      (η₁ - householderReflect ν σ₁)
      (by rw [hsupp]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto))
  · rcases (isTwoEdgeComponent_def 1 ω ν C).1 h2 with ⟨_, _, _, _, _, _, _, hsupp, _⟩
    exact False.elim (hdistinct_four _ _ _ hsupp)
  · rcases (isThreeEdgeComponent_def 1 ω ν C).1 h3 with
      ⟨η₃, hη₃, σ₃, hσ₃, _, _, hnd₃, hsupp₃, hedge₃⟩
    have hne₃ := nondegYTwo_quadruple_pairwise_ne hν hnd₃ hη₃.2 hσ₃.1
    rcases (by rw [hsupp₃]; simp : householderReflect ν η₃ - σ₃ ∈ Subtype.val '' C.supp) with
      ⟨a, haC, ha_eq⟩
    have ha_quad := mem_quadruple_of_reachable hν hη'.2 hσ'.1 hnd rfl
      (C.reachable_of_mem_supp hu₀C haC)
    have two_nbrs : ∃ b₁ ∈ C, ∃ b₂ ∈ C, b₁.1 ≠ b₂.1 ∧
        (couplingGraph 1 ω ν).Adj a b₁ ∧ (couplingGraph 1 ω ν).Adj a b₂ := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_quad
      rcases ha_quad with h0 | h1 | h2 | h3
      · have ha0 : a = u₀ := Subtype.ext h0
        exact ⟨u₁, hu₁C, u₂, hu₂C, hne.2.2.2.1, ha0 ▸ hadj01, ha0 ▸ hadj02⟩
      · have ha1 : a = u₁ := Subtype.ext h1
        exact ⟨u₀, hu₀C, u₃, hu₃C, hne.2.2.1, ha1 ▸ hadj01.symm, ha1 ▸ hadj13⟩
      · have ha2 : a = u₂ := Subtype.ext h2
        exact ⟨u₀, hu₀C, u₃, hu₃C, hne.2.2.1, ha2 ▸ hadj02.symm, ha2 ▸ hadj23⟩
      · have ha3 : a = u₃ := Subtype.ext h3
        exact ⟨u₁, hu₁C, u₂, hu₂C, hne.2.2.2.1, ha3 ▸ hadj13.symm, ha3 ▸ hadj23.symm⟩
    rcases two_nbrs with ⟨b₁, hb₁C, b₂, hb₂C, hne_b, ha1, ha2⟩
    have hb_eq (b : regionYTwo 1 ω ν) (hbC : b ∈ C) (hab : (couplingGraph 1 ω ν).Adj a b) :
        b.1 = η₃ - σ₃ := by
      rw [hedge₃ a b haC hbC, ha_eq] at hab
      simpa [hne₃.2.1.symm, hne₃.2.2.2.1.symm, hne₃.2.2.2.2.symm] using hab
    exact False.elim (hne_b ((hb_eq b₁ hb₁C ha1).trans (hb_eq b₂ hb₂C ha2).symm))
  · exact h4

/-- Joint non-vacuity witness for `\label{thm:circle_system}` and `\label{thm:uq1}` on
`witnessTwoBeamB`: exhibits a four-edge component with a nontrivial homogeneous solution `g`
nonvanishing on `η' - σ'` while vanishing a.e. on `𝒴₁ ∪ tildeY`, shows an open ball around
`η' - σ'` lies inside `𝒴₂ \ (𝒴₁ ∪ tildeY)` (giving positive Lebesgue measure), and verifies both
branches of `\label{thm:uq1}` jointly on `witnessTwoBeamB`. -/
theorem witnessTwoBeam_fourCycle_and_pos_volume :
    let ω := witnessTwoBeamOmega
    let ν := witnessTwoBeamNu
    let b := witnessTwoBeamB
    let η' : Euc 2 := WithLp.toLp 2 ![-(12 / 13), 5 / 13]
    let σ' : Euc 2 := WithLp.toLp 2 ![15 / 17, -(8 / 17)]
    (∃ C : (couplingGraph 1 ω ν).ConnectedComponent,
      IsFourEdgeComponent 1 ω ν C ∧ η' - σ' ∈ Subtype.val '' C.supp) ∧
    (∃ g : Euc 2 → ℂ, IsHomSolution 1 ω ν b g ∧ g (η' - σ') ≠ 0 ∧
      ∀ᵐ y ∂(MeasureTheory.volume.restrict (regionYOne 1 ω ν ∪ tildeY 1 ω ν)), g y = 0) ∧
    (∃ r > 0, Metric.ball (η' - σ') r ⊆
      regionYTwo 1 ω ν \ (regionYOne 1 ω ν ∪ tildeY 1 ω ν)) ∧
    0 < MeasureTheory.volume (regionYTwo 1 ω ν \ (regionYOne 1 ω ν ∪ tildeY 1 ω ν)) ∧
    (∀ g : Euc 2 → ℂ, IsHomSolution 1 ω ν b g →
      ∀ᵐ y ∂(MeasureTheory.volume.restrict (regionYOne 1 ω ν ∪ tildeY 1 ω ν)), g y = 0) ∧
    (∀ᵐ y ∂(MeasureTheory.volume.restrict
        (regionYTwo 1 ω ν \ (regionYOne 1 ω ν ∪ tildeY 1 ω ν))),
      ∃ g : Euc 2 → ℂ, IsHomSolution 1 ω ν b g ∧ g y ≠ 0) := by
  let ω := witnessTwoBeamOmega; let ν := witnessTwoBeamNu; let b := witnessTwoBeamB
  let η' : Euc 2 := WithLp.toLp 2 ![-(12 / 13), 5 / 13]
  let σ' : Euc 2 := WithLp.toLp 2 ![15 / 17, -(8 / 17)]
  have hν_norm : ‖ν‖ = 1 := norm_witnessTwoBeamNu
  have hη'_norm : ‖η'‖ = 1 := norm_toLp_two_eq_one (by norm_num)
  have hσ'_norm : ‖σ'‖ = 1 := norm_toLp_two_eq_one (by norm_num)
  have hHη' : householderReflect ν η' = WithLp.toLp 2 ![-(8004 / 8125), 1397 / 8125] := by
    dsimp only [η', ν, witnessTwoBeamNu]; rw [householderReflect_toLp_two]
    ext i; fin_cases i <;> simp <;> norm_num
  have hHσ' : householderReflect ν σ' = WithLp.toLp 2 ![10593 / 10625, -(824 / 10625)] := by
    dsimp only [σ', ν, witnessTwoBeamNu]; rw [householderReflect_toLp_two]
    ext i; fin_cases i <;> simp <;> norm_num
  have hneg_η' : -η' = WithLp.toLp 2 ![12 / 13, -(5 / 13)] := by ext i; fin_cases i <;> simp [η']
  have hHneg_η' : householderReflect ν (-η') = WithLp.toLp 2 ![8004 / 8125, -(1397 / 8125)] := by
    rw [householderReflect_neg, hHη']; ext i; fin_cases i <;> simp
  have hη'_mem : η' ∈ (-sigmaTwo 1 ω ν) ∩ hemisphere 1 (stdLastBasis 2) := by
    refine ⟨Set.mem_neg.2 (mem_sigmaTwo.2 ⟨mem_hemisphere.2 ⟨by simpa using hη'_norm, ?_⟩,
        mem_hemisphere.2 ⟨by rw [norm_householderReflect hν_norm, norm_neg]; exact hη'_norm, ?_⟩⟩),
      mem_hemisphere.2 ⟨hη'_norm, ?_⟩⟩
    · dsimp only [η']; rw [hneg_η']; dsimp only [ω]; rw [witnessTwoBeamOmega_def]
      exact inner_toLp_two_pos (by norm_num)
    · rw [hHneg_η']; dsimp only [ω]; rw [witnessTwoBeamOmega_def]
      exact inner_toLp_two_pos (by norm_num)
    · dsimp only [η']; rw [stdLastBasis_two_eq]; exact inner_toLp_two_pos (by norm_num)
  have hσ'_mem : σ' ∈ sigmaTwo 1 ω ν ∩ hemisphere 1 (-stdLastBasis 2) := by
    refine ⟨mem_sigmaTwo.2 ⟨mem_hemisphere.2 ⟨hσ'_norm, ?_⟩,
        mem_hemisphere.2 ⟨by rw [norm_householderReflect hν_norm]; exact hσ'_norm, ?_⟩⟩,
      mem_hemisphere.2 ⟨hσ'_norm, ?_⟩⟩
    · dsimp only [σ', ω]; rw [witnessTwoBeamOmega_def]; exact inner_toLp_two_pos (by norm_num)
    · rw [hHσ']; dsimp only [ω]; rw [witnessTwoBeamOmega_def]
      exact inner_toLp_two_pos (by norm_num)
    · dsimp only [σ']; rw [neg_stdLastBasis_two_eq]; exact inner_toLp_two_pos (by norm_num)
  have hHη'_mem : householderReflect ν η' ∈ hemisphere 1 (stdLastBasis 2) :=
    mem_hemisphere.2 ⟨by rw [norm_householderReflect hν_norm]; exact hη'_norm,
      by rw [hHη', stdLastBasis_two_eq]; exact inner_toLp_two_pos (by norm_num)⟩
  have hHσ'_mem : householderReflect ν σ' ∈ hemisphere 1 (-stdLastBasis 2) :=
    mem_hemisphere.2 ⟨by rw [norm_householderReflect hν_norm]; exact hσ'_norm,
      by rw [hHσ', neg_stdLastBasis_two_eq]; exact inner_toLp_two_pos (by norm_num)⟩
  have hdiff_ne : η' - σ' ≠ 0 := by
    intro h0; have h1 := congrArg (fun v : Euc 2 ↦ v 0) h0; simp [η', σ'] at h1; norm_num at h1
  have hdiff_lt : ‖η' - σ'‖ < 2 * 1 := by
    have hsq : ‖η' - σ'‖ ^ 2 < 4 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp [η', σ']; norm_num
    nlinarith [norm_nonneg (η' - σ')]
  have hην_nz : ⟪η', ν⟫_ℝ ≠ 0 := by
    dsimp only [η', ν, witnessTwoBeamNu]; rw [inner_toLp_two]; norm_num
  have hσν_nz : ⟪σ', ν⟫_ℝ ≠ 0 := by
    dsimp only [σ', ν, witnessTwoBeamNu]; rw [inner_toLp_two]; norm_num
  have hbad_not : η' - σ' ∉ badSetS 1 ω ν := by
    rintro ⟨η₁, hη₁, σ₁, hσ₁, hdiff₁, h0 | h0⟩
    · rcases two_dim_sphere_diff_eq_cases hdiff_ne hη'_norm hσ'_norm (norm_eq_of_mem_hemisphere
          hη₁) (norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ₁))
          rfl hdiff₁.symm with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hην_nz (h1 ▸ h0)
      · exact hσν_nz (neg_eq_zero.1 (by rwa [h1, inner_neg_left] at h0))
    · rcases two_dim_sphere_diff_eq_cases hdiff_ne hη'_norm hσ'_norm (norm_eq_of_mem_hemisphere
          hη₁) (norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ₁))
          rfl hdiff₁.symm with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hσν_nz (h2 ▸ h0)
      · exact hην_nz (neg_eq_zero.1 (by rwa [h2, inner_neg_left] at h0))
  have hinner_nz : ⟪η' - σ', ν⟫_ℝ ≠ 0 := by
    rw [inner_sub_left]; dsimp only [η', σ', ν, witnessTwoBeamNu]
    rw [inner_toLp_two, inner_toLp_two]; norm_num
  have hnot_span : η' - σ' ∉ (ℝ ∙ ν : Set (Euc 2)) := by
    intro hmem; rcases Submodule.mem_span_singleton.1 hmem with ⟨c, hc⟩
    let νPerp : Euc 2 := WithLp.toLp 2 ![-(24 / 25), 7 / 25]
    have h0 : ⟪c • ν, νPerp⟫_ℝ = 0 := by
      rw [real_inner_smul_left]; dsimp only [ν, witnessTwoBeamNu, νPerp]; rw [inner_toLp_two]; ring
    rw [hc, inner_sub_left] at h0; dsimp only [η', σ', νPerp] at h0
    rw [inner_toLp_two, inner_toLp_two] at h0; norm_num at h0
  have hnd : η' - σ' ∈ nondegYTwo 1 ω ν :=
    mem_nondegYTwo.2 ⟨mem_regionYTwo.2 ⟨η', hη'_mem.2, σ', hσ'_mem.1, rfl⟩,
      hdiff_lt, hbad_not, hinner_nz, hnot_span⟩
  let u₀ : regionYTwo 1 ω ν := ⟨η' - σ', nondegYTwo_subset_regionYTwo 1 ω ν hnd⟩
  let C := (couplingGraph 1 ω ν).connectedComponentMk u₀
  have hC_four : IsFourEdgeComponent 1 ω ν C :=
    isFourEdgeComponent_of_witness hν_norm hη'_mem hσ'_mem hHη'_mem hHσ'_mem hnd
  have hu₀_mem : η' - σ' ∈ Subtype.val '' C.supp :=
    ⟨u₀, SimpleGraph.ConnectedComponent.connectedComponentMk_mem, rfl⟩
  obtain ⟨g, hg_sol, hg_ne⟩ := exists_isHomSolution_ne_zero_of_isFourEdgeComponent hν_norm
    isReciprocalOnSigmaTwo_witnessTwoBeamB witnessTwoBeamB_ne_zero_on_sigmaTwo hC_four
    (η' - σ') hu₀_mem
  have hae_part1 : ∀ g' : Euc 2 → ℂ, IsHomSolution 1 ω ν b g' →
      ∀ᵐ y ∂(MeasureTheory.volume.restrict (regionYOne 1 ω ν ∪ tildeY 1 ω ν)), g' y = 0 :=
    fun _ hg' ↦ ae_eq_zero_on_regionYOne_union_tildeY hν_norm
      witnessTwoBeamB_ne_zero_on_sigmaTwo hg'
  have hae_part2 : ∀ᵐ y ∂(MeasureTheory.volume.restrict
      (regionYTwo 1 ω ν \ (regionYOne 1 ω ν ∪ tildeY 1 ω ν))),
      ∃ g' : Euc 2 → ℂ, IsHomSolution 1 ω ν b g' ∧ g' y ≠ 0 :=
    ae_exists_isHomSolution_ne_zero_on_regionYTwo_sdiff hν_norm
      isReciprocalOnSigmaTwo_witnessTwoBeamB witnessTwoBeamB_ne_zero_on_sigmaTwo
  let P : Set (Euc 2 × Euc 2) :=
    {p | 0 < ⟪p.1, stdLastBasis 2⟫_ℝ} ∩
      {p | 0 < ⟪-p.1, ω⟫_ℝ} ∩
      {p | 0 < ⟪householderReflect ν (-p.1), ω⟫_ℝ} ∩
      {p | 0 < ⟪p.2, ω⟫_ℝ} ∩
      {p | 0 < ⟪householderReflect ν p.2, ω⟫_ℝ}
  have hP_open : IsOpen P :=
    ((((isOpen_pos_on_prod (continuous_fst.inner continuous_const)).inter
      (isOpen_pos_on_prod (continuous_fst.neg.inner continuous_const))).inter
      (isOpen_pos_on_prod (((continuous_householderReflect ν).comp continuous_fst.neg).inner
        continuous_const))).inter
      (isOpen_pos_on_prod (continuous_snd.inner continuous_const))).inter
      (isOpen_pos_on_prod (((continuous_householderReflect ν).comp continuous_snd).inner
        continuous_const))
  have hP_mem : (η', σ') ∈ P :=
    ⟨⟨⟨⟨inner_pos_of_mem_hemisphere hη'_mem.2,
      inner_pos_of_mem_hemisphere (Set.mem_neg.1 hη'_mem.1).1⟩,
      inner_pos_of_mem_hemisphere (Set.mem_neg.1 hη'_mem.1).2⟩,
      inner_pos_of_mem_hemisphere hσ'_mem.1.1⟩,
      inner_pos_of_mem_hemisphere hσ'_mem.1.2⟩
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    exists_ball_circle_diff_open hη'_norm hσ'_norm hdiff_ne (by linarith : ‖η' - σ'‖ < 2)
      hP_open hP_mem
  have hball_sub : Metric.ball (η' - σ') r ⊆
      regionYTwo 1 ω ν \ (regionYOne 1 ω ν ∪ tildeY 1 ω ν) := by
    intro y'' hy''
    obtain ⟨η'', σ'', hη''_norm, hσ''_norm, hy''_ne, rfl, hP''⟩ := hr_sub y'' hy''
    rcases hP'' with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    have hη''_hem : η'' ∈ hemisphere 1 (stdLastBasis 2) := mem_hemisphere.2 ⟨hη''_norm, h1⟩
    have hneg_η''_sig : -η'' ∈ sigmaTwo 1 ω ν :=
      mem_sigmaTwo.2 ⟨mem_hemisphere.2 ⟨by simpa using hη''_norm, h2⟩,
        mem_hemisphere.2 ⟨by rw [norm_householderReflect hν_norm, norm_neg]; exact hη''_norm, h3⟩⟩
    have hσ''_sig : σ'' ∈ sigmaTwo 1 ω ν :=
      mem_sigmaTwo.2 ⟨mem_hemisphere.2 ⟨hσ''_norm, h4⟩,
        mem_hemisphere.2 ⟨by rw [norm_householderReflect hν_norm]; exact hσ''_norm, h5⟩⟩
    refine ⟨mem_regionYTwo.2 ⟨η'', hη''_hem, σ'', hσ''_sig, rfl⟩, fun hmem ↦ ?_⟩
    rcases hmem with hY1 | htilde
    · rcases mem_regionYOne.1 hY1 with ⟨η₁, hη₁, σ₁, hσ₁, heq⟩
      have hη₁n := norm_eq_of_mem_hemisphere hη₁
      have hσ₁n := norm_eq_of_mem_hemisphere (sigmaOne_subset_hemisphere _ _ _ hσ₁)
      rcases two_dim_sphere_diff_eq_cases hy''_ne hη''_norm hσ''_norm hη₁n hσ₁n rfl heq.symm with
        ⟨_, hσ_eq⟩ | ⟨_, hσ_eq⟩
      · exact (Set.disjoint_left.1 (disjoint_sigmaOne_sigmaTwo 1 ω ν)) (hσ_eq ▸ hσ₁) hσ''_sig
      · exact (Set.disjoint_left.1 (disjoint_sigmaOne_sigmaTwo 1 ω ν))
          (by simpa [hσ_eq] using hσ₁) hneg_η''_sig
    · rcases mem_tildeY.1 htilde with ⟨η₁, hη₁, σ₁, hσ₁, _, heq⟩
      have hη₁n := norm_eq_of_mem_hemisphere hη₁.2
      have hHσ₁n : ‖householderReflect ν σ₁‖ = 1 := by
        rw [norm_householderReflect hν_norm]
        exact norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ₁.1)
      rcases two_dim_sphere_diff_eq_cases hy''_ne hη''_norm hσ''_norm hη₁n hHσ₁n rfl heq.symm with
        ⟨hη_eq, _⟩ | ⟨hη_eq, _⟩
      · exact (Set.disjoint_left.1 (disjoint_sigmaOne_sigmaTwo 1 ω ν))
          (by simpa [hη_eq] using Set.mem_neg.1 hη₁.1) hneg_η''_sig
      · exact (Set.disjoint_left.1 (disjoint_sigmaOne_sigmaTwo 1 ω ν))
          (by simpa [hη_eq] using Set.mem_neg.1 hη₁.1) hσ''_sig
  exact ⟨⟨C, hC_four, hu₀_mem⟩, ⟨g, hg_sol, hg_ne, hae_part1 g hg_sol⟩,
    ⟨r, hr_pos, hball_sub⟩, volume_pos_of_ball_subset hr_pos hball_sub, hae_part1, hae_part2⟩

end Papers.arxiv_2602_17344

end
