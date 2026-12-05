module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minyoung Kim, "Linear stability of
   electroconvection in a viscoelastic electrolyte: polymeric-work pathways and eigenmode
   selection", arXiv:2610.02474 (v1), https://arxiv.org/abs/2610.02474. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02474.Defs
public import Papers.arxiv_2610_02474.BaseStateAndSpectrum
public import Papers.arxiv_2610_02474.LinearizedReductions

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Normal-Mode Linearization Consistency and Witness Construction

Completes the $\delta = 0$ differentiation of 2D normal-mode perturbations for momentum and
Nernst--Planck equations, proves equivalence with the linearized eigenproblem for $k \neq 0$,
and constructs an explicit joint non-vacuity witness on `[0, 2]`.

## Main declarations

* `Papers.«arxiv-2610.02474».normalMode_momentum_deriv_at_zero`
* `Papers.«arxiv-2610.02474».normalMode_nernstPlanck_deriv_at_zero`
* `Papers.«arxiv-2610.02474».normalMode_linearization_deriv_at_zero`
* `Papers.«arxiv-2610.02474».linearized_divergenceFree_momentum_conformation_witness`

## Source correspondence

Formalizes Section 2.2 (`eq:perturbAxx`--`eq:perturbc-`, `eq:perturbphi`, `eq:perturbmomentum`)
of `FLMguide.tex` (`arXiv:2610.02474v1`).
-/

public section
noncomputable section
namespace Papers.arxiv_2610_02474

open MeasureTheory Set
open scoped ContDiff

/-! ### 1. Calculus and Normal-Mode Differentiation Helpers -/

private lemma cd_diff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {n : ℕ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) : Differentiable ℝ f :=
  hf.differentiable (by simp)

private lemma cd_ofReal {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (fun y ↦ (f y : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

private lemma hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ (f s).re) f'.re x := by
  simpa [Function.comp_def] using (Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt).hasDerivAt

private lemma hd_add {f g : ℝ → ℝ} {f' g' : ℝ}
    (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0) :
    HasDerivAt (fun δ ↦ f δ + g δ) (f' + g') 0 := hf.add hg
private lemma hd_sub {f g : ℝ → ℝ} {f' g' : ℝ}
    (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0) :
    HasDerivAt (fun δ ↦ f δ - g δ) (f' - g') 0 := hf.sub hg
private lemma hd_neg {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun δ ↦ -f δ) (-f') 0 := hf.neg
private lemma hd_cmul (c : ℝ) {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun δ ↦ c * f δ) (c * f') 0 := hf.const_mul c
private lemma hd_mul {f g : ℝ → ℝ} {f' g' : ℝ}
    (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0) :
    HasDerivAt (fun δ ↦ f δ * g δ) (f' * g 0 + f 0 * g') 0 := hf.mul hg
private lemma hd_linear (a₁ : ℝ) : HasDerivAt (fun δ : ℝ ↦ δ * a₁) a₁ 0 := by
  simpa using (hasDerivAt_id 0).mul_const a₁
private lemma hd_affine (a₀ a₁ : ℝ) : HasDerivAt (fun δ : ℝ ↦ a₀ + δ * a₁) a₁ 0 :=
  (hd_linear a₁).const_add a₀
private lemma re_ofReal_mul (r : ℝ) (z : ℂ) : r * z.re = ((r : ℂ) * z).re := by
  simp [Complex.mul_re]
private lemma re_mul_ofReal (z : ℂ) (r : ℝ) : z.re * r = (z * (r : ℂ)).re := by
  simp [Complex.mul_re]

private lemma hd_cexp (c a b : ℂ) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * Complex.exp (a * (s : ℂ) + b))
      (a * c * Complex.exp (a * (x : ℂ) + b)) x := by
  have harg : HasDerivAt (fun s : ℝ ↦ a * (s : ℂ) + b) a x := by
    simpa using ((HasDerivAt.ofReal_comp (hasDerivAt_id x)).const_mul a).add_const b
  convert ((Complex.hasDerivAt_exp _).comp x harg).const_mul c using 1
  · ext s; simp
  · ring

private lemma hasDerivAt_modeExp_x (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ) (x y t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ qhat y * Complex.exp (Complex.I * (k : ℂ) * (s : ℂ) + σ * (t : ℂ)))
      (Complex.I * (k : ℂ) * qhat y *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))) x := by
  simpa [mul_assoc] using hd_cexp (qhat y) (Complex.I * (k : ℂ)) (σ * (t : ℂ)) x

private lemma pdx_normalModeField (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ)
    (δ x y t : ℝ) :
    pdx (normalModeField qbar qhat k σ δ) x y t =
      δ * (Complex.I * (k : ℂ) * qhat y *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re := by
  rw [pdx_apply]
  have h : HasDerivAt (fun s ↦ normalModeField qbar qhat k σ δ s y t)
      (δ * (Complex.I * (k : ℂ) * qhat y *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re) x := by
    convert ((hasDerivAt_re (hasDerivAt_modeExp_x qhat k σ x y t)).const_mul δ).const_add
      (qbar y) using 1
    ext s; simp [normalModeField_apply]
  exact h.deriv

private lemma pdy_normalModeField (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ)
    (δ x : ℝ) {y : ℝ} (t : ℝ) (hbar : DifferentiableAt ℝ qbar y)
    (hhat : DifferentiableAt ℝ qhat y) :
    pdy (normalModeField qbar qhat k σ δ) x y t =
      deriv qbar y + δ * (deriv qhat y *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re := by
  rw [pdy_apply]
  let E := Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))
  have hmul : HasDerivAt (fun s : ℝ ↦ qhat s * E) (deriv qhat y * E) y :=
    hhat.hasDerivAt.mul_const _
  have h : HasDerivAt (fun s ↦ normalModeField qbar qhat k σ δ x s t)
      (deriv qbar y + δ * (deriv qhat y * E).re) y := by
    convert hbar.hasDerivAt.add ((hasDerivAt_re hmul).const_mul δ) using 1
    ext s; simp [normalModeField_apply, E]
  exact h.deriv

private lemma pdt_normalModeField (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ)
    (δ x y t : ℝ) :
    pdt (normalModeField qbar qhat k σ δ) x y t =
      δ * (σ * qhat y *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re := by
  rw [pdt_apply]
  have hexp : HasDerivAt
      (fun s : ℝ ↦ qhat y * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (s : ℂ)))
      (σ * qhat y * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))) t := by
    simpa [add_comm] using hd_cexp (qhat y) σ (Complex.I * (k : ℂ) * (x : ℂ)) t
  have h : HasDerivAt (fun s ↦ normalModeField qbar qhat k σ δ x y s)
      (δ * (σ * qhat y *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re) t := by
    convert ((hasDerivAt_re hexp).const_mul δ).const_add (qbar y) using 1
    ext s; simp [normalModeField_apply]
  exact h.deriv

private lemma lap2D_normalModeField (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ)
    (δ x y t : ℝ) (hbar : ContDiff ℝ 2 qbar) (hhat : ContDiff ℝ 2 qhat) :
    lap2D (normalModeField qbar qhat k σ δ) x y t =
      deriv (deriv qbar) y +
        δ * ((deriv (deriv qhat) y - (k : ℂ) ^ 2 * qhat y) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re := by
  have hbar1 := cd_diff (n := 1) hbar; have hbar2 := cd_diff (n := 0) hbar.deriv'
  have hhat1 := cd_diff (n := 1) hhat; have hhat2 := cd_diff (n := 0) hhat.deriv'
  let E := Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))
  have hpxx : pdx (pdx (normalModeField qbar qhat k σ δ)) x y t =
      δ * (-(k : ℂ) ^ 2 * qhat y * E).re := by
    rw [pdx_apply, funext fun s ↦ pdx_normalModeField qbar qhat k σ δ s y t]
    have h := (hasDerivAt_re (hasDerivAt_modeExp_x (fun z ↦ Complex.I * (k : ℂ) * qhat z)
      k σ x y t)).const_mul δ
    convert h.deriv using 2; dsimp only [E]; ring_nf; simp [Complex.I_sq]
  have hpyy : pdy (pdy (normalModeField qbar qhat k σ δ)) x y t =
      deriv (deriv qbar) y + δ * (deriv (deriv qhat) y * E).re := by
    rw [pdy_apply, funext fun s ↦ pdy_normalModeField qbar qhat k σ δ x t (hbar1 s) (hhat1 s)]
    have hmul : HasDerivAt (fun s : ℝ ↦ deriv qhat s * E) (deriv (deriv qhat) y * E) y :=
      (hhat2 y).hasDerivAt.mul_const _
    have h : HasDerivAt (fun s ↦ deriv qbar s + δ * (deriv qhat s * E).re)
        (deriv (deriv qbar) y + δ * (deriv (deriv qhat) y * E).re) y := by
      convert (hbar2 y).hasDerivAt.add ((hasDerivAt_re hmul).const_mul δ) using 1
    exact h.deriv
  have hre : (-(k : ℂ) ^ 2 * qhat y * E).re + (deriv (deriv qhat) y * E).re =
      ((deriv (deriv qhat) y - (k : ℂ) ^ 2 * qhat y) * E).re := by
    rw [← Complex.add_re]; congr 1; ring
  rw [lap2D_apply, hpxx, hpyy, ← hre]; ring

private lemma hd_nm (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ) (x y t : ℝ) :
    HasDerivAt (fun δ ↦ normalModeField qbar qhat k σ δ x y t)
      (qhat y * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re 0 := by
  simp only [normalModeField_apply]; exact hd_affine _ _
private lemma hd_pdx_nm (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ) (x y t : ℝ) :
    HasDerivAt (fun δ ↦ pdx (normalModeField qbar qhat k σ δ) x y t)
      (Complex.I * (k : ℂ) * qhat y *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re 0 := by
  simp only [pdx_normalModeField]; exact hd_linear _
private lemma hd_pdy_nm (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ) (x : ℝ) {y : ℝ} (t : ℝ)
    (hbar : DifferentiableAt ℝ qbar y) (hhat : DifferentiableAt ℝ qhat y) :
    HasDerivAt (fun δ ↦ pdy (normalModeField qbar qhat k σ δ) x y t)
      (deriv qhat y * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re 0 := by
  simp only [pdy_normalModeField _ _ _ _ _ _ t hbar hhat]; exact hd_affine _ _
private lemma hd_pdt_nm (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ) (x y t : ℝ) :
    HasDerivAt (fun δ ↦ pdt (normalModeField qbar qhat k σ δ) x y t)
      (σ * qhat y * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re 0 := by
  simp only [pdt_normalModeField]; exact hd_linear _
private lemma hd_lap2D_nm (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ) (x y t : ℝ)
    (hbar : ContDiff ℝ 2 qbar) (hhat : ContDiff ℝ 2 qhat) :
    HasDerivAt (fun δ ↦ lap2D (normalModeField qbar qhat k σ δ) x y t)
      ((deriv (deriv qhat) y - (k : ℂ) ^ 2 * qhat y) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re 0 := by
  simp only [lap2D_normalModeField _ _ _ _ _ _ _ _ hbar hhat]; exact hd_affine _ _

private lemma nm_zero (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ) (x y t : ℝ) :
    normalModeField qbar qhat k σ 0 x y t = qbar y := by simp
private lemma pdx_nm_zero (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ) (x y t : ℝ) :
    pdx (normalModeField qbar qhat k σ 0) x y t = 0 := by
  rw [pdx_normalModeField, zero_mul]
private lemma pdy_nm_zero (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ) (x : ℝ) {y : ℝ} (t : ℝ)
    (hbar : DifferentiableAt ℝ qbar y) (hhat : DifferentiableAt ℝ qhat y) :
    pdy (normalModeField qbar qhat k σ 0) x y t = deriv qbar y := by
  rw [pdy_normalModeField _ _ _ _ _ _ t hbar hhat, zero_mul, add_zero]
private lemma lap_nm_zero (qbar : ℝ → ℝ) (qhat : ℝ → ℂ) (k : ℝ) (σ : ℂ) (x y t : ℝ)
    (hbar : ContDiff ℝ 2 qbar) (hhat : ContDiff ℝ 2 qhat) :
    lap2D (normalModeField qbar qhat k σ 0) x y t = deriv (deriv qbar) y := by
  rw [lap2D_normalModeField _ _ _ _ _ _ _ _ hbar hhat, zero_mul, add_zero]

private lemma mode_eval_eq_zero_of_re_eq_zero {k : ℝ} (hk : k ≠ 0) (σ : ℂ) (z : ℂ)
    (hz : ∀ x t : ℝ,
      (z * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))).re = 0) :
    z = 0 := by
  have hre : z.re = 0 := by simpa using hz 0 0
  have him : z.im = 0 := by
    have hpi := hz (-(Real.pi / (2 * k))) 0
    have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    have harg : Complex.I * (k : ℂ) * ((-(Real.pi / (2 * k)) : ℝ) : ℂ) + σ * ((0 : ℝ) : ℂ) =
        (-(Real.pi / 2) : ℝ) * Complex.I := by
      push_cast; field_simp [hkC]; ring
    rw [harg, Complex.exp_mul_I] at hpi
    have hcos : Complex.cos ((-(Real.pi / 2) : ℝ) : ℂ) = 0 := by norm_cast; simp
    have hsin : Complex.sin ((-(Real.pi / 2) : ℝ) : ℂ) = -1 := by norm_cast; simp
    rw [hcos, hsin] at hpi
    have hsimp : (z * (0 + -1 * Complex.I)).re = z.im := by simp [Complex.mul_re]
    linarith
  exact Complex.ext hre him

/-! ### 2. Momentum, Nernst--Planck, and Full Normal-Mode Linearization -/

/-- Differentiating the 2D Stokes--Oldroyd-B momentum equations at $\delta = 0$ under
incompressibility recovers `SatisfiesLinearizedMomentumOn`. -/
theorem normalMode_momentum_deriv_at_zero {β Wi k Pe RaE : ℝ} (σ : ℂ)
    {Ubar phiBar : ℝ → ℝ} {pBar : ℝ → ℝ → ℝ}
    {uHat vHat pHat phiHat AxxHat AxyHat AyyHat : ℝ → ℂ} {AxxBar AxyBar AyyBar : ℝ → ℝ}
    {x y t : ℝ}
    (hUb : ContDiff ℝ 2 Ubar) (hu : ContDiff ℝ 2 uHat) (hv : ContDiff ℝ 2 vHat)
    (hpb : ContDiff ℝ 2 phiBar) (hph : ContDiff ℝ 2 phiHat)
    (hAxyBar : DifferentiableAt ℝ AxyBar y) (hAyyBar : DifferentiableAt ℝ AyyBar y)
    (hAxy : Differentiable ℝ AxyHat) (hAyy : Differentiable ℝ AyyHat)
    (hp : Differentiable ℝ pHat) (hpBarX : DifferentiableAt ℝ (fun s ↦ pBar s y) x)
    (hpBarY : DifferentiableAt ℝ (pBar x) y)
    (hdiv : ∀ y, Complex.I * (k : ℂ) * uHat y + deriv vHat y = 0) :
    let E := Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))
    let u := fun δ ↦ normalModeField Ubar uHat k σ δ
    let v := fun δ ↦ normalModeField (fun _ ↦ 0) vHat k σ δ
    let p := fun δ x' y' (t' : ℝ) ↦ pBar x' y' +
      δ * (pHat y' * Complex.exp (Complex.I * (k : ℂ) * (x' : ℂ) + σ * (t' : ℂ))).re
    let phi := fun δ ↦ normalModeField phiBar phiHat k σ δ
    let A := fun δ ↦ normalModeConformation AxxBar AxyBar AyyBar AxxHat AxyHat AyyHat k σ δ
    deriv (fun δ ↦ -pdx (p δ) x y t + β * lap2D (u δ) x y t +
        ((1 - β) / Wi) * matDivVec2D (A δ) x y t 0 +
        (RaE / Pe) * lap2D (phi δ) x y t * pdx (phi δ) x y t) 0 =
      ((-(Complex.I * (k : ℂ) * pHat y) +
        (Complex.I * (k : ℂ) * solventStressXX β k uHat y +
          deriv (solventStressXY β k uHat vHat) y) +
        (Complex.I * (k : ℂ) * polymerStressComp β Wi (AxxHat y) +
          deriv (fun s ↦ polymerStressComp β Wi (AxyHat s)) y) +
        linearizedElectricForceX RaE Pe k phiBar phiHat y) * E).re ∧
    deriv (fun δ ↦ -pdy (p δ) x y t + β * lap2D (v δ) x y t +
        ((1 - β) / Wi) * matDivVec2D (A δ) x y t 1 +
        (RaE / Pe) * lap2D (phi δ) x y t * pdy (phi δ) x y t) 0 =
      ((-deriv pHat y +
        (Complex.I * (k : ℂ) * solventStressXY β k uHat vHat y +
          deriv (solventStressYY β vHat) y) +
        (Complex.I * (k : ℂ) * polymerStressComp β Wi (AxyHat y) +
          deriv (fun s ↦ polymerStressComp β Wi (AyyHat s)) y) +
        linearizedElectricForceY RaE Pe k phiBar phiHat y) * E).re := by
  let E := Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))
  have hu1 := cd_diff (n := 1) hu; have hu2 := cd_diff (n := 0) hu.deriv'
  have hv1 := cd_diff (n := 1) hv; have hv2 := cd_diff (n := 0) hv.deriv'
  have hpb1 := cd_diff (n := 1) hpb; have hph1 := cd_diff (n := 1) hph
  have hsxy : deriv (solventStressXY β k uHat vHat) y =
      (β : ℂ) * (deriv (deriv uHat) y + Complex.I * (k : ℂ) * deriv vHat y) := by
    have hfn : solventStressXY β k uHat vHat =
        fun z ↦ (β : ℂ) * (deriv uHat z + Complex.I * (k : ℂ) * vHat z) :=
      funext fun z ↦ by simp [solventStressXY_apply, shearRate_apply]
    rw [hfn]; exact (((hu2 y).hasDerivAt.add ((hv1 y).hasDerivAt.const_mul _)).const_mul _).deriv
  have hsyy : deriv (solventStressYY β vHat) y = 2 * (β : ℂ) * deriv (deriv vHat) y := by
    rw [show solventStressYY β vHat = fun z ↦ 2 * (β : ℂ) * deriv vHat z from
      funext fun z ↦ by simp [solventStressYY_apply]]
    exact ((hv2 y).hasDerivAt.const_mul _).deriv
  have hpxy : deriv (fun s ↦ polymerStressComp β Wi (AxyHat s)) y =
      (((1 - β) / Wi : ℝ) : ℂ) * deriv AxyHat y := by
    rw [show (fun s ↦ polymerStressComp β Wi (AxyHat s)) =
        fun s ↦ (((1 - β) / Wi : ℝ) : ℂ) * AxyHat s from
      funext fun s ↦ by simp [polymerStressComp_apply]]
    exact ((hAxy y).hasDerivAt.const_mul _).deriv
  have hpyy : deriv (fun s ↦ polymerStressComp β Wi (AyyHat s)) y =
      (((1 - β) / Wi : ℝ) : ℂ) * deriv AyyHat y := by
    rw [show (fun s ↦ polymerStressComp β Wi (AyyHat s)) =
        fun s ↦ (((1 - β) / Wi : ℝ) : ℂ) * AyyHat s from
      funext fun s ↦ by simp [polymerStressComp_apply]]
    exact ((hAyy y).hasDerivAt.const_mul _).deriv
  have hd_v : deriv (deriv vHat) y = -(Complex.I * (k : ℂ) * deriv uHat y) := by
    have h0 : deriv (fun z ↦ Complex.I * (k : ℂ) * uHat z + deriv vHat z) y = 0 := by
      rw [funext hdiv, deriv_const]
    have hd : HasDerivAt (fun z ↦ Complex.I * (k : ℂ) * uHat z + deriv vHat z)
        (Complex.I * (k : ℂ) * deriv uHat y + deriv (deriv vHat) y) y :=
      ((hu1 y).hasDerivAt.const_mul (Complex.I * (k : ℂ))).add (hv2 y).hasDerivAt
    rw [hd.deriv] at h0; exact eq_neg_of_add_eq_zero_right h0
  have hpxD_p : HasDerivAt (fun δ ↦ pdx (fun x' y' (t' : ℝ) ↦ pBar x' y' +
      δ * (pHat y' * Complex.exp (Complex.I * (k : ℂ) * (x' : ℂ) +
        σ * (t' : ℂ))).re) x y t)
      (Complex.I * (k : ℂ) * pHat y * E).re 0 := by
    have hpx (δ : ℝ) : pdx (fun x' y' (t' : ℝ) ↦ pBar x' y' +
        δ * (pHat y' * Complex.exp (Complex.I * (k : ℂ) * (x' : ℂ) +
          σ * (t' : ℂ))).re) x y t =
        deriv (fun s ↦ pBar s y) x + δ * (Complex.I * (k : ℂ) * pHat y * E).re := by
      rw [pdx_apply]
      convert (hpBarX.hasDerivAt.add
        ((hasDerivAt_re (hasDerivAt_modeExp_x pHat k σ x y t)).const_mul δ)).deriv using 2
    simp only [hpx]; exact hd_affine _ _
  have hpyD_p : HasDerivAt (fun δ ↦ pdy (fun x' y' (t' : ℝ) ↦ pBar x' y' +
      δ * (pHat y' * Complex.exp (Complex.I * (k : ℂ) * (x' : ℂ) +
        σ * (t' : ℂ))).re) x y t)
      (deriv pHat y * E).re 0 := by
    have hpy (δ : ℝ) : pdy (fun x' y' (t' : ℝ) ↦ pBar x' y' +
        δ * (pHat y' * Complex.exp (Complex.I * (k : ℂ) * (x' : ℂ) +
          σ * (t' : ℂ))).re) x y t =
        deriv (pBar x) y + δ * (deriv pHat y * E).re := by
      rw [pdy_apply]
      have hmul : HasDerivAt (fun s : ℝ ↦ pHat s * E) (deriv pHat y * E) y :=
        (hp y).hasDerivAt.mul_const _
      convert (hpBarY.hasDerivAt.add ((hasDerivAt_re hmul).const_mul δ)).deriv using 2
    simp only [hpy]; exact hd_affine _ _
  have hlD_phi := hd_lap2D_nm phiBar phiHat k σ x y t hpb hph
  have hpxD_phi := hd_pdx_nm phiBar phiHat k σ x y t
  have hpyD_phi := hd_pdy_nm phiBar phiHat k σ x t (hpb1 y) (hph1 y)
  constructor
  · simp only [matDivVec2D_apply, normalModeConformation_apply]
    have hA0 := hd_pdx_nm AxxBar AxxHat k σ x y t
    have hA1 := hd_pdy_nm AxyBar AxyHat k σ x t hAxyBar (hAxy y)
    have hlu := hd_cmul β (hd_lap2D_nm Ubar uHat k σ x y t hUb hu)
    have hel := hd_mul (hd_cmul (RaE / Pe) hlD_phi) hpxD_phi
    have hmomD := hd_add (hd_add (hd_add (hd_neg hpxD_p) hlu)
      (hd_cmul ((1 - β) / Wi) (hd_add hA0 hA1))) hel
    rw [hmomD.deriv, hpxy]
    simp only [pdx_nm_zero, lap_nm_zero _ _ _ _ _ _ _ hpb hph, mul_zero, zero_add,
      solventStressXX_apply, hsxy, polymerStressComp_apply, linearizedElectricForceX_apply]
    have hdv : deriv vHat y = -(Complex.I * (k : ℂ) * uHat y) :=
      eq_neg_of_add_eq_zero_right (hdiv y)
    simp only [re_ofReal_mul, ← Complex.add_re, ← Complex.neg_re]
    congr 1; dsimp only [E]; rw [hdv]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  · simp only [matDivVec2D_apply, normalModeConformation_apply]
    have hA0 := hd_pdx_nm AxyBar AxyHat k σ x y t
    have hA1 := hd_pdy_nm AyyBar AyyHat k σ x t hAyyBar (hAyy y)
    have hlv := hd_cmul β (hd_lap2D_nm (fun _ ↦ 0) vHat k σ x y t contDiff_const hv)
    have hel := hd_mul (hd_cmul (RaE / Pe) hlD_phi) hpyD_phi
    have hmomD := hd_add (hd_add (hd_add (hd_neg hpyD_p) hlv)
      (hd_cmul ((1 - β) / Wi) (hd_add hA0 hA1))) hel
    rw [hmomD.deriv, hpyy]
    simp only [pdy_nm_zero _ _ _ _ _ _ (hpb1 y) (hph1 y),
      lap_nm_zero _ _ _ _ _ _ _ hpb hph, solventStressXY_apply, shearRate_apply,
      hsyy, polymerStressComp_apply, linearizedElectricForceY_apply,
      re_ofReal_mul, re_mul_ofReal, ← Complex.add_re, ← Complex.neg_re]
    congr 1; dsimp only [E]; rw [hd_v]; push_cast; ring_nf; simp [Complex.I_sq]; ring

/-- Differentiating the 2D cation and anion Nernst--Planck equations at $\delta = 0$ recovers
`eq:perturbc+` and `eq:perturbc-`. -/
theorem normalMode_nernstPlanck_deriv_at_zero {Pe V k : ℝ} (σ : ℂ)
    {Ubar cPosBar cNegBar phiBar : ℝ → ℝ}
    {uHat vHat cPosHat cNegHat phiHat : ℝ → ℂ}
    (hcPb : ContDiff ℝ 2 cPosBar) (hcNb : ContDiff ℝ 2 cNegBar) (hpb : ContDiff ℝ 2 phiBar)
    (hcPh : ContDiff ℝ 2 cPosHat) (hcNh : ContDiff ℝ 2 cNegHat) (hph : ContDiff ℝ 2 phiHat)
    (x y t : ℝ) :
    let E := Complex.exp (Complex.I * (k : ℂ) * (x : ℂ) + σ * (t : ℂ))
    let u := fun δ ↦ normalModeField Ubar uHat k σ δ
    let v := fun δ ↦ normalModeField (fun _ ↦ 0) vHat k σ δ
    let cPos := fun δ ↦ normalModeField cPosBar cPosHat k σ δ
    let cNeg := fun δ ↦ normalModeField cNegBar cNegHat k σ δ
    let phi := fun δ ↦ normalModeField phiBar phiHat k σ δ
    deriv (fun δ ↦ pdt (cPos δ) x y t + adv2D (u δ) (v δ) (cPos δ) x y t -
        (1 / Pe) * (V * (gradDot2D (cPos δ) (phi δ) x y t +
          cPos δ x y t * lap2D (phi δ) x y t) + lap2D (cPos δ) x y t)) 0 =
      (((σ * cPosHat y + Complex.I * (k : ℂ) * (Ubar y : ℂ) * cPosHat y +
          vHat y * ((deriv cPosBar y : ℝ) : ℂ)) -
        ((Pe⁻¹ : ℝ) : ℂ) * (deriv (deriv cPosHat) y - (k : ℂ) ^ 2 * cPosHat y -
          (k : ℂ) ^ 2 * (V : ℂ) * (cPosBar y : ℂ) * phiHat y +
          (V : ℂ) * deriv (fun s ↦ (cPosBar s : ℂ) * deriv phiHat s +
            cPosHat s * ((deriv phiBar s : ℝ) : ℂ)) y)) * E).re ∧
    deriv (fun δ ↦ pdt (cNeg δ) x y t + adv2D (u δ) (v δ) (cNeg δ) x y t +
        (1 / Pe) * (V * (gradDot2D (cNeg δ) (phi δ) x y t +
          cNeg δ x y t * lap2D (phi δ) x y t) - lap2D (cNeg δ) x y t)) 0 =
      (((σ * cNegHat y + Complex.I * (k : ℂ) * (Ubar y : ℂ) * cNegHat y +
          vHat y * ((deriv cNegBar y : ℝ) : ℂ)) -
        ((Pe⁻¹ : ℝ) : ℂ) * (deriv (deriv cNegHat) y - (k : ℂ) ^ 2 * cNegHat y +
          (k : ℂ) ^ 2 * (V : ℂ) * (cNegBar y : ℂ) * phiHat y -
          (V : ℂ) * deriv (fun s ↦ (cNegBar s : ℂ) * deriv phiHat s +
            cNegHat s * ((deriv phiBar s : ℝ) : ℂ)) y)) * E).re := by
  have hcPb1 := cd_diff (n := 1) hcPb; have hcNb1 := cd_diff (n := 1) hcNb
  have hpb1 := cd_diff (n := 1) hpb; have hpb2 := cd_diff (n := 0) hpb.deriv'
  have hcPh1 := cd_diff (n := 1) hcPh; have hcNh1 := cd_diff (n := 1) hcNh
  have hph1 := cd_diff (n := 1) hph; have hph2 := cd_diff (n := 0) hph.deriv'
  have huD := hd_nm Ubar uHat k σ x y t; have hvD := hd_nm (fun _ ↦ 0) vHat k σ x y t
  have hpx_phiD := hd_pdx_nm phiBar phiHat k σ x y t
  have hpy_phiD := hd_pdy_nm phiBar phiHat k σ x t (hpb1 y) (hph1 y)
  have hlap_phiD := hd_lap2D_nm phiBar phiHat k σ x y t hpb hph
  have hflux_deriv (cBar : ℝ → ℝ) (hc1 : Differentiable ℝ cBar)
      (cHat : ℝ → ℂ) (hh1 : Differentiable ℝ cHat) :
      deriv (fun s ↦ (cBar s : ℂ) * deriv phiHat s + cHat s * ((deriv phiBar s : ℝ) : ℂ)) y =
        ((deriv cBar y : ℝ) : ℂ) * deriv phiHat y + (cBar y : ℂ) * deriv (deriv phiHat) y +
          deriv cHat y * ((deriv phiBar y : ℝ) : ℂ) +
          cHat y * ((deriv (deriv phiBar) y : ℝ) : ℂ) := by
    have hd1 : HasDerivAt (fun s ↦ (cBar s : ℂ) * deriv phiHat s) _ y :=
      (hc1 y).hasDerivAt.ofReal_comp.mul (hph2 y).hasDerivAt
    have hd2 : HasDerivAt (fun s ↦ cHat s * ((deriv phiBar s : ℝ) : ℂ)) _ y :=
      (hh1 y).hasDerivAt.mul (hpb2 y).hasDerivAt.ofReal_comp
    have hd12 : HasDerivAt
        (fun s ↦ (cBar s : ℂ) * deriv phiHat s + cHat s * ((deriv phiBar s : ℝ) : ℂ)) _ y :=
      hd1.add hd2
    rw [hd12.deriv]; ring
  refine ⟨?_, ?_⟩
  · simp only [adv2D_apply, gradDot2D_apply]
    have hcD := hd_nm cPosBar cPosHat k σ x y t
    have hctD := hd_pdt_nm cPosBar cPosHat k σ x y t
    have hcxD := hd_pdx_nm cPosBar cPosHat k σ x y t
    have hcyD := hd_pdy_nm cPosBar cPosHat k σ x t (hcPb1 y) (hcPh1 y)
    have hclapD := hd_lap2D_nm cPosBar cPosHat k σ x y t hcPb hcPh
    have hdPos := hd_sub (hd_add hctD (hd_add (hd_mul huD hcxD) (hd_mul hvD hcyD)))
      (hd_cmul (1 / Pe) (hd_add (hd_cmul V (hd_add (hd_add (hd_mul hcxD hpx_phiD)
        (hd_mul hcyD hpy_phiD)) (hd_mul hcD hlap_phiD))) hclapD))
    rw [hdPos.deriv]
    simp only [nm_zero, pdx_nm_zero, pdy_nm_zero _ _ _ _ _ _ (hcPb1 y) (hcPh1 y),
      pdy_nm_zero _ _ _ _ _ _ (hpb1 y) (hph1 y), lap_nm_zero _ _ _ _ _ _ _ hpb hph,
      zero_mul, mul_zero, add_zero, zero_add, re_ofReal_mul, re_mul_ofReal,
      ← Complex.add_re, ← Complex.sub_re, one_div]
    rw [hflux_deriv cPosBar hcPb1 cPosHat hcPh1]; congr 1; push_cast; ring
  · simp only [adv2D_apply, gradDot2D_apply]
    have hcD := hd_nm cNegBar cNegHat k σ x y t
    have hctD := hd_pdt_nm cNegBar cNegHat k σ x y t
    have hcxD := hd_pdx_nm cNegBar cNegHat k σ x y t
    have hcyD := hd_pdy_nm cNegBar cNegHat k σ x t (hcNb1 y) (hcNh1 y)
    have hclapD := hd_lap2D_nm cNegBar cNegHat k σ x y t hcNb hcNh
    have hdNeg := hd_add (hd_add hctD (hd_add (hd_mul huD hcxD) (hd_mul hvD hcyD)))
      (hd_cmul (1 / Pe) (hd_sub (hd_cmul V (hd_add (hd_add (hd_mul hcxD hpx_phiD)
        (hd_mul hcyD hpy_phiD)) (hd_mul hcD hlap_phiD))) hclapD))
    rw [hdNeg.deriv]
    simp only [nm_zero, pdx_nm_zero, pdy_nm_zero _ _ _ _ _ _ (hcNb1 y) (hcNh1 y),
      pdy_nm_zero _ _ _ _ _ _ (hpb1 y) (hph1 y), lap_nm_zero _ _ _ _ _ _ _ hpb hph,
      zero_mul, mul_zero, add_zero, zero_add, re_ofReal_mul, re_mul_ofReal,
      ← Complex.add_re, ← Complex.sub_re, one_div]
    rw [hflux_deriv cNegBar hcNb1 cNegHat hcNh1]; congr 1; push_cast; ring

/-- For $k \neq 0$, vanishing of the $\delta = 0$ normal-mode derivatives at every $(x, t)$ on
$[y_1, y_2]$ is equivalent to satisfying `SatisfiesLinearizedConformationOn`,
`SatisfiesLinearizedMomentumOn`, `eq:perturbphi`, and `eq:perturbc+`--`eq:perturbc-`. -/
theorem normalMode_linearization_deriv_at_zero {y₁ y₂ β Wi k Pe RaE V ε : ℝ}
    (hk : k ≠ 0) (σ : ℂ) {Ubar AxxBar AxyBar cPosBar cNegBar phiBar : ℝ → ℝ}
    {pBar : ℝ → ℝ → ℝ}
    {uHat vHat pHat phiHat cPosHat cNegHat AxxHat AxyHat AyyHat : ℝ → ℂ}
    (hUb : ContDiff ℝ 2 Ubar) (hAxb : Differentiable ℝ AxxBar)
    (hAyb : Differentiable ℝ AxyBar)
    (hcPb : ContDiff ℝ 2 cPosBar) (hcNb : ContDiff ℝ 2 cNegBar) (hpb : ContDiff ℝ 2 phiBar)
    (hu : ContDiff ℝ 2 uHat) (hv : ContDiff ℝ 2 vHat)
    (hp : Differentiable ℝ pHat) (hph : ContDiff ℝ 2 phiHat)
    (hcPh : ContDiff ℝ 2 cPosHat) (hcNh : ContDiff ℝ 2 cNegHat)
    (hAxx : Differentiable ℝ AxxHat) (hAxy : Differentiable ℝ AxyHat)
    (hAyy : Differentiable ℝ AyyHat)
    (hpBarX : ∀ x y, DifferentiableAt ℝ (fun s ↦ pBar s y) x)
    (hpBarY : ∀ x y, DifferentiableAt ℝ (pBar x) y)
    (hdiv : ∀ y, Complex.I * (k : ℂ) * uHat y + deriv vHat y = 0) :
    (∀ y ∈ Icc y₁ y₂, ∀ x t : ℝ,
      let u := fun δ ↦ normalModeField Ubar uHat k σ δ
      let v := fun δ ↦ normalModeField (fun _ ↦ 0) vHat k σ δ
      let p := fun δ x' y' (t' : ℝ) ↦ pBar x' y' +
        δ * (pHat y' * Complex.exp (Complex.I * (k : ℂ) * (x' : ℂ) + σ * (t' : ℂ))).re
      let cPos := fun δ ↦ normalModeField cPosBar cPosHat k σ δ
      let cNeg := fun δ ↦ normalModeField cNegBar cNegHat k σ δ
      let phi := fun δ ↦ normalModeField phiBar phiHat k σ δ
      let A := fun δ ↦ normalModeConformation AxxBar AxyBar (fun _ ↦ 1)
        AxxHat AxyHat AyyHat k σ δ
      deriv (fun δ ↦ (upperConvectedLHS (u δ) (v δ) (A δ) x y t +
          (1 / Wi) • (A δ x y t - 1)) 0 0) 0 = 0 ∧
      deriv (fun δ ↦ (upperConvectedLHS (u δ) (v δ) (A δ) x y t +
          (1 / Wi) • (A δ x y t - 1)) 0 1) 0 = 0 ∧
      deriv (fun δ ↦ (upperConvectedLHS (u δ) (v δ) (A δ) x y t +
          (1 / Wi) • (A δ x y t - 1)) 1 1) 0 = 0 ∧
      deriv (fun δ ↦ -pdx (p δ) x y t + β * lap2D (u δ) x y t +
          ((1 - β) / Wi) * matDivVec2D (A δ) x y t 0 +
          (RaE / Pe) * lap2D (phi δ) x y t * pdx (phi δ) x y t) 0 = 0 ∧
      deriv (fun δ ↦ -pdy (p δ) x y t + β * lap2D (v δ) x y t +
          ((1 - β) / Wi) * matDivVec2D (A δ) x y t 1 +
          (RaE / Pe) * lap2D (phi δ) x y t * pdy (phi δ) x y t) 0 = 0 ∧
      deriv (fun δ ↦ -2 * ε ^ 2 * V * lap2D (phi δ) x y t -
          (cPos δ x y t - cNeg δ x y t)) 0 = 0 ∧
      deriv (fun δ ↦ pdt (cPos δ) x y t + adv2D (u δ) (v δ) (cPos δ) x y t -
          (1 / Pe) * (V * (gradDot2D (cPos δ) (phi δ) x y t +
            cPos δ x y t * lap2D (phi δ) x y t) + lap2D (cPos δ) x y t)) 0 = 0 ∧
      deriv (fun δ ↦ pdt (cNeg δ) x y t + adv2D (u δ) (v δ) (cNeg δ) x y t +
          (1 / Pe) * (V * (gradDot2D (cNeg δ) (phi δ) x y t +
            cNeg δ x y t * lap2D (phi δ) x y t) - lap2D (cNeg δ) x y t)) 0 = 0) ↔
      SatisfiesLinearizedConformationOn y₁ y₂ Wi k σ Ubar AxxBar AxyBar (fun _ ↦ 1)
          uHat vHat AxxHat AxyHat AyyHat ∧
        SatisfiesLinearizedMomentumOn y₁ y₂ β Wi k Pe RaE phiBar
          uHat vHat pHat phiHat AxxHat AxyHat AyyHat ∧
        ∀ y ∈ Icc y₁ y₂,
          -2 * (ε : ℂ) ^ 2 * (V : ℂ) * (deriv (deriv phiHat) y - (k : ℂ) ^ 2 * phiHat y) =
            cPosHat y - cNegHat y ∧
          σ * cPosHat y + Complex.I * (k : ℂ) * (Ubar y : ℂ) * cPosHat y +
              vHat y * ((deriv cPosBar y : ℝ) : ℂ) =
            ((Pe⁻¹ : ℝ) : ℂ) * (deriv (deriv cPosHat) y - (k : ℂ) ^ 2 * cPosHat y -
              (k : ℂ) ^ 2 * (V : ℂ) * (cPosBar y : ℂ) * phiHat y +
              (V : ℂ) * deriv (fun s ↦ (cPosBar s : ℂ) * deriv phiHat s +
                cPosHat s * ((deriv phiBar s : ℝ) : ℂ)) y) ∧
          σ * cNegHat y + Complex.I * (k : ℂ) * (Ubar y : ℂ) * cNegHat y +
              vHat y * ((deriv cNegBar y : ℝ) : ℂ) =
            ((Pe⁻¹ : ℝ) : ℂ) * (deriv (deriv cNegHat) y - (k : ℂ) ^ 2 * cNegHat y +
              (k : ℂ) ^ 2 * (V : ℂ) * (cNegBar y : ℂ) * phiHat y -
              (V : ℂ) * deriv (fun s ↦ (cNegBar s : ℂ) * deriv phiHat s +
                cNegHat s * ((deriv phiBar s : ℝ) : ℂ)) y) := by
  have hUb1 := cd_diff (n := 1) hUb; have hu1 := cd_diff (n := 1) hu
  have hv1 := cd_diff (n := 1) hv
  rw [satisfiesLinearizedConformationOn_iff, satisfiesLinearizedMomentumOn_iff]
  constructor
  · intro h
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · have hc := fun x t ↦ normalMode_conformation_deriv_at_zero (Wi := Wi) (k := k) σ
        (hUb1 y) (hAxb y) (hAyb y) (differentiableAt_const 1) (deriv_const y 1)
        (hu1 y) (hv1 y) (hAxx y) (hAxy y) (hAyy y) (hdiv y) x t
      exact ⟨sub_eq_zero.mp (mode_eval_eq_zero_of_re_eq_zero hk σ _ fun x t ↦
          (hc x t).1.symm.trans (h y hy x t).1),
        sub_eq_zero.mp (mode_eval_eq_zero_of_re_eq_zero hk σ _ fun x t ↦
          (hc x t).2.1.symm.trans (h y hy x t).2.1),
        sub_eq_zero.mp (mode_eval_eq_zero_of_re_eq_zero hk σ _ fun x t ↦
          (hc x t).2.2.symm.trans (h y hy x t).2.2.1)⟩
    · have hm := fun x t ↦ normalMode_momentum_deriv_at_zero (β := β) (Wi := Wi) (k := k)
        (Pe := Pe) (RaE := RaE) (Ubar := Ubar) (pBar := pBar) (AxxHat := AxxHat)
        (AxxBar := AxxBar) σ hUb hu hv hpb hph (hAyb y) (differentiableAt_const 1) hAxy
        hAyy hp (hpBarX x y) (hpBarY x y) hdiv (x := x) (y := y) (t := t)
      exact ⟨(mode_eval_eq_zero_of_re_eq_zero hk σ _ fun x t ↦
          (hm x t).1.symm.trans (h y hy x t).2.2.2.1).symm,
        (mode_eval_eq_zero_of_re_eq_zero hk σ _ fun x t ↦
          (hm x t).2.symm.trans (h y hy x t).2.2.2.2.1).symm⟩
    · have hpo := fun x t ↦ normalMode_poisson_deriv_at_zero ε V k σ
        (cPosBar := cPosBar) (cNegBar := cNegBar) (cPosHat := cPosHat) (cNegHat := cNegHat)
        hpb hph x y t
      have hnp := fun x t ↦ normalMode_nernstPlanck_deriv_at_zero (Pe := Pe) (V := V) (k := k)
        σ (Ubar := Ubar) (uHat := uHat) (vHat := vHat) hcPb hcNb hpb hcPh hcNh hph x y t
      exact ⟨sub_eq_zero.mp (mode_eval_eq_zero_of_re_eq_zero hk σ _ fun x t ↦
          (hpo x t).symm.trans (h y hy x t).2.2.2.2.2.1),
        sub_eq_zero.mp (mode_eval_eq_zero_of_re_eq_zero hk σ _ fun x t ↦
          (hnp x t).1.symm.trans (h y hy x t).2.2.2.2.2.2.1),
        sub_eq_zero.mp (mode_eval_eq_zero_of_re_eq_zero hk σ _ fun x t ↦
          (hnp x t).2.symm.trans (h y hy x t).2.2.2.2.2.2.2)⟩
  · rintro ⟨hconf, hmom, hrest⟩ y hy x t
    rcases hconf y hy with ⟨hA1, hA2, hA3⟩
    rcases hmom y hy with ⟨hm1, hm2⟩
    rcases hrest y hy with ⟨hpEq, hnp1, hnp2⟩
    have hc := normalMode_conformation_deriv_at_zero (Wi := Wi) (k := k) σ
      (hUb1 y) (hAxb y) (hAyb y) (differentiableAt_const 1) (deriv_const y 1)
      (hu1 y) (hv1 y) (hAxx y) (hAxy y) (hAyy y) (hdiv y) x t
    have hm := normalMode_momentum_deriv_at_zero (β := β) (Wi := Wi) (k := k)
      (Pe := Pe) (RaE := RaE) (Ubar := Ubar) (pBar := pBar) (AxxHat := AxxHat)
      (AxxBar := AxxBar) σ hUb hu hv hpb hph (hAyb y) (differentiableAt_const 1) hAxy hAyy hp
      (hpBarX x y) (hpBarY x y) hdiv (x := x) (y := y) (t := t)
    have hpe := normalMode_poisson_deriv_at_zero ε V k σ
      (cPosBar := cPosBar) (cNegBar := cNegBar) (cPosHat := cPosHat) (cNegHat := cNegHat)
      hpb hph x y t
    have hnp := normalMode_nernstPlanck_deriv_at_zero (Pe := Pe) (V := V) (k := k) σ
      (Ubar := Ubar) (uHat := uHat) (vHat := vHat) hcPb hcNb hpb hcPh hcNh hph x y t
    exact ⟨by rw [hc.1, hA1, sub_self, zero_mul, Complex.zero_re],
      by rw [hc.2.1, hA2, sub_self, zero_mul, Complex.zero_re],
      by rw [hc.2.2, hA3, sub_self, zero_mul, Complex.zero_re],
      by rw [hm.1, ← hm1, zero_mul, Complex.zero_re],
      by rw [hm.2, ← hm2, zero_mul, Complex.zero_re],
      by rw [hpe, hpEq, sub_self, zero_mul, Complex.zero_re],
      by rw [hnp.1, hnp1, sub_self, zero_mul, Complex.zero_re],
      by rw [hnp.2, hnp2, sub_self, zero_mul, Complex.zero_re]⟩

/-! ### 3. Joint Non-Vacuity Witness -/

private lemma hasDerivAt_vop_sol (R : ℝ → ℂ) (hR : Continuous R) (y : ℝ) :
    let f : ℝ → ℂ := fun z : ℝ ↦ (1 / 2 : ℂ) *
      (Complex.exp (z : ℂ) * (∫ s in (0 : ℝ)..z, Complex.exp (-(s : ℂ)) * R s) -
        Complex.exp (-(z : ℂ)) * (∫ s in (0 : ℝ)..z, Complex.exp (s : ℂ) * R s))
    let g : ℝ → ℂ := fun z : ℝ ↦ (1 / 2 : ℂ) *
      (Complex.exp (z : ℂ) * (∫ s in (0 : ℝ)..z, Complex.exp (-(s : ℂ)) * R s) +
        Complex.exp (-(z : ℂ)) * (∫ s in (0 : ℝ)..z, Complex.exp (s : ℂ) * R s))
    HasDerivAt f (g y) y ∧ HasDerivAt g (f y + R y) y := by
  have hc1 : Continuous (fun s : ℝ ↦ Complex.exp (-(s : ℂ)) * R s) := by fun_prop
  have hc2 : Continuous (fun s : ℝ ↦ Complex.exp (s : ℂ) * R s) := by fun_prop
  have hi1 := (hc1.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hi2 := (hc2.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hexp : HasDerivAt (fun z : ℝ ↦ Complex.exp (z : ℂ)) (Complex.exp (y : ℂ)) y := by
    simpa using hd_cexp 1 1 0 y
  have hexpn :
      HasDerivAt (fun z : ℝ ↦ Complex.exp (-(z : ℂ))) (-Complex.exp (-(y : ℂ))) y := by
    simpa using hd_cexp 1 (-1) 0 y
  have h1 : Complex.exp (y : ℂ) * Complex.exp (-(y : ℂ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h2 : Complex.exp (-(y : ℂ)) * Complex.exp (y : ℂ) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  dsimp only
  refine ⟨(((hexp.mul hi1).sub (hexpn.mul hi2)).const_mul (1 / 2 : ℂ)).congr_deriv ?_,
    (((hexp.mul hi1).add (hexpn.mul hi2)).const_mul (1 / 2 : ℂ)).congr_deriv ?_⟩
  · linear_combination (1 / 2 : ℂ) * R y * h1 - (1 / 2 : ℂ) * R y * h2
  · linear_combination (1 / 2 : ℂ) * R y * h1 + (1 / 2 : ℂ) * R y * h2

/-- Joint non-vacuity of `IsDivergenceFreeModeOn`, `SatisfiesLinearizedConformationOn`, and
`SatisfiesLinearizedMomentumOn` on `[0, 2]` with non-zero no-slip velocity
$\hat{v}(y) = y^2(2 - y)^2$ and the analytical Poiseuille/Oldroyd-B base state. -/
theorem linearized_divergenceFree_momentum_conformation_witness :
    ∃ (uHat vHat pHat phiHat AxxHat AxyHat AyyHat : ℝ → ℂ),
      vHat 1 ≠ 0 ∧ vHat 0 = 0 ∧ vHat 2 = 0 ∧ deriv vHat 0 = 0 ∧ deriv vHat 2 = 0 ∧
      uHat 0 = 0 ∧ uHat 2 = 0 ∧
      IsDivergenceFreeModeOn 0 2 1 uHat vHat ∧
      SatisfiesLinearizedConformationOn 0 2 1 1 1
        poiseuilleBaseVel (baseAxx 1) (baseAxy 1) (baseAyy 1)
        uHat vHat AxxHat AxyHat AyyHat ∧
      SatisfiesLinearizedMomentumOn 0 2 (1 / 2) 1 1 1 1 (fun y ↦ y / 2)
        uHat vHat pHat phiHat AxxHat AxyHat AyyHat := by
  let vHat : ℝ → ℂ := fun y ↦ ((y ^ 2 * (2 - y) ^ 2 : ℝ) : ℂ)
  let uHat : ℝ → ℂ := fun y ↦ Complex.I * deriv vHat y
  let phiBar : ℝ → ℝ := fun y ↦ y / 2
  let lam : ℝ → ℂ := fun y ↦ (2 : ℂ) + Complex.I * (poiseuilleBaseVel y : ℂ)
  let AyyHat : ℝ → ℂ := fun y ↦
    (2 * (baseAxy 1 y : ℂ) * (Complex.I * vHat y) + 2 * (baseAyy 1 y : ℂ) * deriv vHat y) / lam y
  let AxyHat : ℝ → ℂ := fun y ↦
    (((deriv poiseuilleBaseVel y : ℝ) : ℂ) * AyyHat y + (baseAyy 1 y : ℂ) * deriv uHat y -
      vHat y * ((deriv (baseAxy 1) y : ℝ) : ℂ) +
      (baseAxx 1 y : ℂ) * (Complex.I * vHat y)) / lam y
  let AxxHat : ℝ → ℂ := fun y ↦
    (2 * ((deriv poiseuilleBaseVel y : ℝ) : ℂ) * AxyHat y + 2 * (baseAxy 1 y : ℂ) * deriv uHat y -
      2 * (baseAxx 1 y : ℂ) * deriv vHat y - vHat y * ((deriv (baseAxx 1) y : ℝ) : ℂ)) / lam y
  let pHat : ℝ → ℂ := fun y ↦ -Complex.I *
    ((Complex.I * solventStressXX (1 / 2) 1 uHat y +
        deriv (solventStressXY (1 / 2) 1 uHat vHat) y) +
      (Complex.I * polymerStressComp (1 / 2) 1 (AxxHat y) +
        deriv (fun s ↦ polymerStressComp (1 / 2) 1 (AxyHat s)) y))
  let yMech : ℝ → ℂ := fun y ↦
    (Complex.I * solventStressXY (1 / 2) 1 uHat vHat y + deriv (solventStressYY (1 / 2) vHat) y) +
      (Complex.I * polymerStressComp (1 / 2) 1 (AxyHat y) +
        deriv (fun s ↦ polymerStressComp (1 / 2) 1 (AyyHat s)) y)
  let R : ℝ → ℂ := fun y ↦ 2 * (deriv pHat y - yMech y)
  let phiHat : ℝ → ℂ := fun y ↦ (1 / 2 : ℂ) *
    (Complex.exp (y : ℂ) * (∫ s in (0 : ℝ)..y, Complex.exp (-(s : ℂ)) * R s) -
      Complex.exp (-(y : ℂ)) * (∫ s in (0 : ℝ)..y, Complex.exp (s : ℂ) * R s))
  have hv_cd : ContDiff ℝ ⊤ vHat := cd_ofReal (by fun_prop)
  have hdv_eq : deriv vHat = fun y : ℝ ↦ ((4 * y * (2 - y) * (1 - y) : ℝ) : ℂ) := by
    ext y
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) y :=
      ((hasDerivAt_id y).const_sub (2 : ℝ)).congr_deriv (by ring)
    have hb : HasDerivAt (fun s : ℝ ↦ (2 - s) ^ 2) (-2 * (2 - y)) y :=
      (hlin.pow 2).congr_deriv (by norm_num)
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * (2 - s) ^ 2)
        (4 * y * (2 - y) * (1 - y)) y := by
      convert (hasDerivAt_pow 2 y).mul hb using 1; ring
    exact h1.ofReal_comp.deriv
  have hdv_cd : ContDiff ℝ ⊤ (deriv vHat) := by rw [hdv_eq]; exact cd_ofReal (by fun_prop)
  have hu_cd : ContDiff ℝ ⊤ uHat := by
    change ContDiff ℝ ⊤ (fun y ↦ Complex.I * deriv vHat y); fun_prop
  have hdu_cd : ContDiff ℝ ⊤ (deriv uHat) := hu_cd.deriv'
  have hlam_ne : ∀ y : ℝ, lam y ≠ 0 := fun y hy ↦ by
    have hre : (lam y).re = 0 := by rw [hy]; simp
    simp [lam, poiseuilleBaseVel_apply] at hre
  have hlam_cd : ContDiff ℝ ⊤ lam :=
    contDiff_const.add
      (contDiff_const.mul (cd_ofReal (by simp only [poiseuilleBaseVel_def]; fun_prop)))
  have hAxyB_cd : ContDiff ℝ ⊤ (fun y ↦ (baseAxy 1 y : ℂ)) :=
    cd_ofReal (by simp only [baseAxy_def]; fun_prop)
  have hAyyB_cd : ContDiff ℝ ⊤ (fun y ↦ (baseAyy 1 y : ℂ)) :=
    cd_ofReal (by simp only [baseAyy_def]; fun_prop)
  have hAxxB_cd : ContDiff ℝ ⊤ (fun y ↦ (baseAxx 1 y : ℂ)) :=
    cd_ofReal (by simp only [baseAxx_def]; fun_prop)
  have hdU_cd : ContDiff ℝ ⊤ (fun y ↦ ((deriv poiseuilleBaseVel y : ℝ) : ℂ)) := by
    simp_rw [deriv_poiseuilleBaseVel, poiseuilleBaseShear_apply]; exact cd_ofReal (by fun_prop)
  have hlam_inv : ContDiff ℝ ⊤ (fun y ↦ (lam y)⁻¹) := hlam_cd.fun_inv hlam_ne
  have hAyy_cd : ContDiff ℝ ⊤ AyyHat := by
    simp only [AyyHat, div_eq_mul_inv]; fun_prop
  have hAxy_cd : ContDiff ℝ ⊤ AxyHat := by
    have h3 : ContDiff ℝ ⊤ (fun y ↦ ((deriv (baseAxy 1) y : ℝ) : ℂ)) := by
      simp_rw [deriv_baseAxy]; exact cd_ofReal (by fun_prop)
    simp only [AxyHat, div_eq_mul_inv]; fun_prop
  have hAxx_cd : ContDiff ℝ ⊤ AxxHat := by
    have h4 : ContDiff ℝ ⊤ (fun y ↦ ((deriv (baseAxx 1) y : ℝ) : ℂ)) := by
      simp_rw [deriv_baseAxx]; exact cd_ofReal (by fun_prop)
    simp only [AxxHat, div_eq_mul_inv]; fun_prop
  have hsxy_cd : ContDiff ℝ ⊤ (fun y ↦ solventStressXY (1 / 2) 1 uHat vHat y) := by
    simp only [solventStressXY_apply, shearRate_apply]; fun_prop
  have hpxy_cd : ContDiff ℝ ⊤ (fun y ↦ polymerStressComp (1 / 2) 1 (AxyHat y)) := by
    simp only [polymerStressComp_apply]; fun_prop
  have hp_cd : ContDiff ℝ ⊤ pHat := by
    have hsxy_d : ContDiff ℝ ⊤ (deriv (solventStressXY (1 / 2) 1 uHat vHat)) := hsxy_cd.deriv'
    have hpxy_d : ContDiff ℝ ⊤ (deriv (fun s ↦ polymerStressComp (1 / 2) 1 (AxyHat s))) :=
      hpxy_cd.deriv'
    simp only [pHat, solventStressXX_apply, polymerStressComp_apply]; fun_prop
  have hyMech_cd : ContDiff ℝ ⊤ yMech := by
    have hsyy_cd : ContDiff ℝ ⊤ (fun y ↦ solventStressYY (1 / 2) vHat y) := by
      simp only [solventStressYY_apply]; fun_prop
    have hpyy_cd : ContDiff ℝ ⊤ (fun y ↦ polymerStressComp (1 / 2) 1 (AyyHat y)) := by
      simp only [polymerStressComp_apply]; fun_prop
    have hsyy_d : ContDiff ℝ ⊤ (deriv (solventStressYY (1 / 2) vHat)) := hsyy_cd.deriv'
    have hpyy_d : ContDiff ℝ ⊤ (deriv (fun s ↦ polymerStressComp (1 / 2) 1 (AyyHat s))) :=
      hpyy_cd.deriv'
    fun_prop
  have hR_cont : Continuous R := ((hp_cd.deriv').sub hyMech_cd).continuous.const_mul 2
  refine ⟨uHat, vHat, pHat, phiHat, AxxHat, AxyHat, AyyHat,
    by norm_num [vHat], by simp [vHat], by simp [vHat],
    by simp [hdv_eq], by simp [hdv_eq], by simp [uHat, hdv_eq], by simp [uHat, hdv_eq],
    ?_, ?_, ?_⟩
  · rw [isDivergenceFreeModeOn_iff]; intro y _
    simp only [uHat, Complex.ofReal_one, mul_one]
    calc Complex.I * (Complex.I * deriv vHat y) + deriv vHat y
        = (Complex.I * Complex.I + 1) * deriv vHat y := by ring
      _ = 0 := by rw [Complex.I_mul_I]; ring
  · rw [satisfiesLinearizedConformationOn_iff]; intro y _
    have hl : (1 : ℂ) + Complex.I * ((1 : ℝ) : ℂ) * (poiseuilleBaseVel y : ℂ) +
        (((1 : ℝ)⁻¹ : ℝ) : ℂ) = lam y := by
      simp only [lam, Complex.ofReal_one, inv_one, mul_one]; ring
    rw [hl]; simp only [Complex.ofReal_one, mul_one]
    exact ⟨mul_div_cancel₀ _ (hlam_ne y), mul_div_cancel₀ _ (hlam_ne y),
      mul_div_cancel₀ _ (hlam_ne y)⟩
  · rw [satisfiesLinearizedMomentumOn_iff]; intro y _
    have hpb1 : deriv phiBar y = 1 / 2 := by simp [phiBar]
    have hpb2 : deriv (deriv phiBar) y = 0 := by
      have hfn : deriv phiBar = fun _ ↦ (1 / 2 : ℝ) := funext fun z ↦ by simp [phiBar]
      rw [hfn, deriv_const]
    have helecX : linearizedElectricForceX 1 1 1 phiBar phiHat y = 0 := by
      simp [linearizedElectricForceX_apply, hpb2]
    have hphi_d2 : deriv (deriv phiHat) y - phiHat y = R y := by
      have hfn_g : deriv phiHat = fun z : ℝ ↦ (1 / 2 : ℂ) *
          (Complex.exp (z : ℂ) * (∫ s in (0 : ℝ)..z, Complex.exp (-(s : ℂ)) * R s) +
            Complex.exp (-(z : ℂ)) * (∫ s in (0 : ℝ)..z, Complex.exp (s : ℂ) * R s)) :=
        funext fun z ↦ (hasDerivAt_vop_sol R hR_cont z).1.deriv
      have hd2 := (hasDerivAt_vop_sol R hR_cont y).2.deriv
      rw [← hfn_g] at hd2; rw [hd2]; ring
    have helecY : linearizedElectricForceY 1 1 1 phiBar phiHat y = deriv pHat y - yMech y := by
      simp only [linearizedElectricForceY_apply, hpb1, hpb2, Complex.ofReal_one, one_pow,
        one_mul, div_one, Complex.ofReal_zero, zero_mul, zero_add]
      rw [hphi_d2]; simp only [R]; push_cast; ring
    refine ⟨?_, ?_⟩
    · rw [helecX]; simp only [pHat, Complex.ofReal_one, mul_one, add_zero]
      ring_nf; simp [Complex.I_sq]; ring
    · rw [helecY]; simp only [Complex.ofReal_one, mul_one, yMech]; ring

end Papers.arxiv_2610_02474
