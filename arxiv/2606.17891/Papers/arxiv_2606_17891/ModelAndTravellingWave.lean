module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia L. Celora, Marjorie Watts, Carles
   Falcó, Mohit P. Dalwadi, "A nonlinear theory for chemotactic fronts of mixed populations",
   arXiv:2606.17891 (v2), https://arxiv.org/abs/2606.17891. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_17891.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Model Reduction and Travelling-Wave Formulation

This module formalizes the foundational model transformations and travelling-wave ODE reductions
from *A nonlinear theory for chemotactic fronts of mixed populations* (`arXiv:2606.17891v2`):
the inverse Cole–Hopf transform from the dimensional Keller–Segel system to the forced viscous
Burgers system, dimensional-to-nondimensional equivalence (with the dimensionally consistent
chemotactic-signal scaling `S̃ = (v / χ̃_ρ) S`), conservative travelling-wave first integrals and
far-field consistency, the sensor integrating-factor representation, the back-of-wave
linearization exponent `α_S`, and explicit non-constant logistic travelling-wave witnesses.

## Main declarations

- `coleHopfSignal`, `deriv_log_eq_coleHopfSignal`, `coleHopf_burgers_flux_eq`,
  `coleHopf_chemoAttractant_to_burgers_of_schwarz`, `coleHopf_chemoAttractant_to_burgers`,
  `chemoTransport_log_iff_coleHopf`: inverse Cole–Hopf transform `S = ∂_x a / a = ∂_x ln a`.
- `nondim_coupling_coeff_eq`, `nondimChemoPDE_iff_dimensional`: equivalence between the
  dimensional PDE system and `NondimChemoPDE`.
- `nondimChemoPDE_travellingWave`, `travellingWaveODE_to_conservativeTWSystem`,
  `conservativeTWSystem_eq_constants`,
  `conservativeTWSystem_iff_travellingWaveODE_of_tendsto_atTop`,
  `conservativeTWSystem_iff_travellingWaveODE_of_tendsto_atBot`,
  `travellingWaveODE_steady_back`, `travellingWaveODE_steady_front`,
  `travellingWaveODE_limit_algebraic_atTop`: conservative travelling-wave reduction and
  far-field consistency.
- `sensorIntegratingFactor_ode`, `travellingWave_eta_eq_integratingFactor`: integrating-factor
  equivalence for the sensor density `η`.
- `alphaS_pos`, `alphaS_quadratic`, `alphaS_unique_pos`, `alphaS_linearized_eigenvector`:
  positivity, characteristic quadratic, uniqueness, and linearized eigenvector for `α_S`.
- `logisticTW_travellingWaveODE`, `logisticTW_nondimChemoPDE`, `logisticTW_dimensionalPDE`,
  `logisticTW_innerSharpODE`: explicit positive non-constant logistic travelling-wave witnesses
  for `TravellingWaveODE`, `ConservativeTWSystem`, `NondimChemoPDE`, dimensional
  `ChemoAttractantPDE`/`BurgersSignalPDE`/`ChemoTransportPDE`, and `InnerSharpODE`.

## Source correspondence

- Compiled source `apssamp.tex` (`arXiv:2606.17891v2`):
  - Section 1 (`apssamp.tex:78-126`, `eq:time-dependent problem_a`, `eq:velocity`,
    `eq:time-dependent problem`, `eq:travelling_wave_population`),
  - Appendix A (`apssamp.tex:281-298`, `eq:scalings`, `sys:nondimensional`),
  - Appendix A.2 (`apssamp.tex:353-380`, `eq: TW ansatz`, `sys: TW 1`, `eq: far-field`,
    `sys:fitting`),
  - Appendix B (`apssamp.tex:407-416`, `initial condition fitting`, `eq:expression alphaS`),
  - Appendix C (`apssamp.tex:492-496`, `eq:eta implicit S`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_17891

open Filter Topology

/-! ### Cole–Hopf transformation -/

/-- Inverse Cole–Hopf chemotactic signal `S(x, t) = ∂_x a(x, t) / a(x, t)`. -/
def coleHopfSignal (a : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun u ↦ a u t) x / a x t

@[simp]
theorem coleHopfSignal_apply (a : ℝ → ℝ → ℝ) (x t : ℝ) :
    coleHopfSignal a x t = deriv (fun u ↦ a u t) x / a x t := by rfl

theorem coleHopfSignal_def :
    coleHopfSignal = fun a x t ↦ deriv (fun u ↦ a u t) x / a x t := by rfl

/-- When `a(·, t)` is differentiable and positive at `x`, `∂_x ln a(x, t) = S(x, t)`. -/
theorem deriv_log_eq_coleHopfSignal {a : ℝ → ℝ → ℝ} {x t : ℝ}
    (ha : DifferentiableAt ℝ (fun u ↦ a u t) x) (hpos : 0 < a x t) :
    deriv (fun u ↦ Real.log (a u t)) x = coleHopfSignal a x t := by
  rw [coleHopfSignal_apply]
  exact (ha.hasDerivAt.log hpos.ne').deriv

private lemma coleHopf_burgers_flux_eq_of_diff {a : ℝ → ℝ → ℝ} {x t : ℝ}
    (ha : DifferentiableAt ℝ (fun u ↦ a u t) x)
    (hax : DifferentiableAt ℝ (fun y ↦ deriv (fun u ↦ a u t) y) x)
    (hpos : 0 < a x t) :
    deriv (fun u ↦ coleHopfSignal a u t) x + coleHopfSignal a x t ^ 2 =
      deriv (fun y ↦ deriv (fun u ↦ a u t) y) x / a x t := by
  have hfun : (fun u ↦ coleHopfSignal a u t) = fun u ↦ deriv (fun v ↦ a v t) u / a u t := by
    funext u; exact coleHopfSignal_apply a u t
  have hdiv : HasDerivAt (fun u ↦ coleHopfSignal a u t)
      ((deriv (fun y ↦ deriv (fun u ↦ a u t) y) x * a x t -
        deriv (fun u ↦ a u t) x * deriv (fun u ↦ a u t) x) / a x t ^ 2) x := by
    rw [hfun]
    exact hax.hasDerivAt.div ha.hasDerivAt hpos.ne'
  rw [hdiv.deriv, coleHopfSignal_apply]
  have hne : a x t ≠ 0 := hpos.ne'
  field_simp [hne]
  ring

/-- Cole–Hopf flux identity `∂_x S + S² = ∂_{xx} a / a` for locally `C²` positive `a`. -/
theorem coleHopf_burgers_flux_eq {a : ℝ → ℝ → ℝ} {x t : ℝ}
    (ha : ContDiffAt ℝ 2 (fun u ↦ a u t) x) (hpos : 0 < a x t) :
    deriv (fun u ↦ coleHopfSignal a u t) x + coleHopfSignal a x t ^ 2 =
      deriv (fun y ↦ deriv (fun u ↦ a u t) y) x / a x t := by
  have hf : DifferentiableAt ℝ (fun u ↦ a u t) x := ha.differentiableAt (by simp)
  have hfx : DifferentiableAt ℝ (fun y ↦ deriv (fun u ↦ a u t) y) x :=
    (ha.derivWithin (m := 1) le_rfl).differentiableAt (by simp)
  exact coleHopf_burgers_flux_eq_of_diff hf hfx hpos

/-- Inverse Cole–Hopf reduction from `ChemoAttractantPDE` to `BurgersSignalPDE` under explicit
partial differentiability and Schwarz mixed-derivative symmetry. -/
theorem coleHopf_chemoAttractant_to_burgers_of_schwarz {dA rRho : ℝ} {a ρ : ℝ → ℝ → ℝ}
    (hpde : ChemoAttractantPDE dA rRho a ρ) (hpos : ∀ x t : ℝ, 0 < a x t)
    (hx : ∀ x t : ℝ, DifferentiableAt ℝ (fun u ↦ a u t) x)
    (hxx : ∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ deriv (fun u ↦ a u t) y) x)
    (ht : ∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ a x s) t)
    (htx : ∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ deriv (fun u ↦ a u s) x) t)
    (hxt : ∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ deriv (fun s ↦ a y s) t) x)
    (hschwarz : ∀ x t : ℝ,
      deriv (fun s ↦ deriv (fun u ↦ a u s) x) t =
        deriv (fun u ↦ deriv (fun s ↦ a u s) t) x)
    (hρ : ∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ ρ y t) x) :
    BurgersSignalPDE dA rRho (coleHopfSignal a) ρ := by
  rw [burgersSignalPDE_iff]
  intro x t
  have hS_t :
      deriv (fun s ↦ coleHopfSignal a x s) t =
        deriv (fun y ↦ deriv (fun s ↦ a y s) t / a y t) x := by
    have h1 : (fun s ↦ coleHopfSignal a x s) = fun s ↦ deriv (fun u ↦ a u s) x / a x s := by
      funext s; exact coleHopfSignal_apply a x s
    have hdiv_t : HasDerivAt (fun s ↦ deriv (fun u ↦ a u s) x / a x s)
        ((deriv (fun s ↦ deriv (fun u ↦ a u s) x) t * a x t -
          deriv (fun u ↦ a u t) x * deriv (fun s ↦ a x s) t) / a x t ^ 2) t :=
      (htx x t).hasDerivAt.div (ht x t).hasDerivAt (hpos x t).ne'
    have hdiv_x : HasDerivAt (fun y ↦ deriv (fun s ↦ a y s) t / a y t)
        ((deriv (fun y ↦ deriv (fun s ↦ a y s) t) x * a x t -
          deriv (fun s ↦ a x s) t * deriv (fun u ↦ a u t) x) / a x t ^ 2) x :=
      (hxt x t).hasDerivAt.div (hx x t).hasDerivAt (hpos x t).ne'
    rw [h1, hdiv_t.deriv, hdiv_x.deriv, hschwarz x t]
    ring
  have hpde_div : ∀ y : ℝ,
      deriv (fun s ↦ a y s) t / a y t =
        dA * (deriv (fun u ↦ coleHopfSignal a u t) y + coleHopfSignal a y t ^ 2) -
          rRho * ρ y t := by
    intro y
    have hyeq := (chemoAttractantPDE_iff dA rRho a ρ).1 hpde y t
    have hflux := coleHopf_burgers_flux_eq_of_diff (hx y t) (hxx y t) (hpos y t)
    have hne : a y t ≠ 0 := (hpos y t).ne'
    rw [hflux, hyeq]
    field_simp [hne]
  have hfun_eq : (fun y ↦ deriv (fun s ↦ a y s) t / a y t) =
      fun y ↦ dA * (deriv (fun u ↦ coleHopfSignal a u t) y + coleHopfSignal a y t ^ 2) -
        rRho * ρ y t := funext hpde_div
  rw [hS_t, hfun_eq]
  by_cases hdA : dA = 0
  · have hneg : (fun y ↦ dA * (deriv (fun u ↦ coleHopfSignal a u t) y +
        coleHopfSignal a y t ^ 2) - rRho * ρ y t) = fun y ↦ (-rRho) * ρ y t := by
      funext y; simp [hdA]
    rw [hneg, deriv_const_mul_field]
    simp [hdA]
  · let g : ℝ → ℝ := fun y ↦ deriv (fun u ↦ coleHopfSignal a u t) y + coleHopfSignal a y t ^ 2
    have hg_eq : g = fun y ↦
        dA⁻¹ * (deriv (fun s ↦ a y s) t / a y t + rRho * ρ y t) := by
      funext y
      dsimp only [g]
      have hy := hpde_div y
      field_simp [hdA]
      linarith
    have hquot_diff : DifferentiableAt ℝ (fun y ↦ deriv (fun s ↦ a y s) t / a y t) x :=
      (hxt x t).div (hx x t) (hpos x t).ne'
    have hg_diff : DifferentiableAt ℝ g x := by
      rw [hg_eq]
      exact (hquot_diff.add ((hρ x t).const_mul rRho)).const_mul dA⁻¹
    exact ((hg_diff.hasDerivAt.const_mul dA).sub ((hρ x t).hasDerivAt.const_mul rRho)).deriv

/-- Inverse Cole–Hopf reduction from `ChemoAttractantPDE` to `BurgersSignalPDE` for a jointly
`C²` positive attractant field `a` and spatially differentiable consumer field `ρ`. -/
theorem coleHopf_chemoAttractant_to_burgers {dA rRho : ℝ} {a ρ : ℝ → ℝ → ℝ}
    (hpde : ChemoAttractantPDE dA rRho a ρ) (hpos : ∀ x t : ℝ, 0 < a x t)
    (ha : ContDiff ℝ 2 (Function.uncurry a))
    (hρ : ∀ t : ℝ, Differentiable ℝ (fun x ↦ ρ x t)) :
    BurgersSignalPDE dA rRho (coleHopfSignal a) ρ := by
  let f : ℝ × ℝ → ℝ := Function.uncurry a
  have hf_diff : Differentiable ℝ f := ha.differentiable (by simp)
  have hf'_diff : Differentiable ℝ (fderiv ℝ f) :=
    (ha.fderiv_right (m := 1) le_rfl).differentiable (by simp)
  have hdx : ∀ u s : ℝ, deriv (fun v ↦ a v s) u = fderiv ℝ f (u, s) (1, 0) := by
    intro u s
    have hι : HasDerivAt (fun v : ℝ ↦ (v, s)) (1, 0) u :=
      (hasDerivAt_id u).prodMk (hasDerivAt_const u s)
    exact ((hf_diff (u, s)).hasFDerivAt.comp_hasDerivAt u hι).deriv
  have hdt : ∀ u s : ℝ, deriv (fun r ↦ a u r) s = fderiv ℝ f (u, s) (0, 1) := by
    intro u s
    have hι : HasDerivAt (fun r : ℝ ↦ (u, r)) (0, 1) s :=
      (hasDerivAt_const s u).prodMk (hasDerivAt_id s)
    exact ((hf_diff (u, s)).hasFDerivAt.comp_hasDerivAt s hι).deriv
  have hx : ∀ x t : ℝ, DifferentiableAt ℝ (fun u ↦ a u t) x := by
    intro x t
    exact (ha.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x
  have hxx : ∀ x t : ℝ, DifferentiableAt ℝ (fun y ↦ deriv (fun u ↦ a u t) y) x := by
    intro x t
    exact (ha.comp (contDiff_id.prodMk contDiff_const)).differentiable_deriv_two x
  have ht : ∀ x t : ℝ, DifferentiableAt ℝ (fun s ↦ a x s) t := by
    intro x t
    exact (ha.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t
  have htx_deriv : ∀ x t : ℝ, HasDerivAt (fun s ↦ deriv (fun u ↦ a u s) x)
      (fderiv ℝ (fderiv ℝ f) (x, t) (0, 1) (1, 0)) t := by
    intro x t
    have hfun : (fun s ↦ deriv (fun u ↦ a u s) x) = fun s ↦ fderiv ℝ f (x, s) (1, 0) := by
      funext s; exact hdx x s
    rw [hfun]
    have hι : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have h1 := (hf'_diff (x, t)).hasFDerivAt.comp_hasDerivAt t hι
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t h1
  have hxt_deriv : ∀ x t : ℝ, HasDerivAt (fun y ↦ deriv (fun s ↦ a y s) t)
      (fderiv ℝ (fderiv ℝ f) (x, t) (1, 0) (0, 1)) x := by
    intro x t
    have hfun : (fun y ↦ deriv (fun s ↦ a y s) t) = fun y ↦ fderiv ℝ f (y, t) (0, 1) := by
      funext y; exact hdt y t
    rw [hfun]
    have hι : HasDerivAt (fun y : ℝ ↦ (y, t)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    have h1 := (hf'_diff (x, t)).hasFDerivAt.comp_hasDerivAt x hι
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt x h1
  have hschwarz : ∀ x t : ℝ,
      deriv (fun s ↦ deriv (fun u ↦ a u s) x) t =
        deriv (fun u ↦ deriv (fun s ↦ a u s) t) x := by
    intro x t
    rw [(htx_deriv x t).deriv, (hxt_deriv x t).deriv]
    exact (ha.contDiffAt.isSymmSndFDerivAt (by simp)) (0, 1) (1, 0)
  exact coleHopf_chemoAttractant_to_burgers_of_schwarz hpde hpos hx hxx ht
    (fun x t ↦ (htx_deriv x t).differentiableAt)
    (fun x t ↦ (hxt_deriv x t).differentiableAt) hschwarz (fun x t ↦ hρ t x)

/-- Replacing `∂_x ln a` by `coleHopfSignal a` preserves `ChemoTransportPDE` for spatially
differentiable positive `a`. -/
theorem chemoTransport_log_iff_coleHopf {dPhi chiPhi : ℝ} {φ a : ℝ → ℝ → ℝ}
    (ha : ∀ x t : ℝ, DifferentiableAt ℝ (fun u ↦ a u t) x)
    (hpos : ∀ x t : ℝ, 0 < a x t) :
    ChemoTransportPDE dPhi chiPhi φ (fun x t ↦ deriv (fun u ↦ Real.log (a u t)) x) ↔
      ChemoTransportPDE dPhi chiPhi φ (coleHopfSignal a) := by
  have hS : (fun x t ↦ deriv (fun u ↦ Real.log (a u t)) x) = coleHopfSignal a := by
    funext x t
    exact deriv_log_eq_coleHopfSignal (ha x t) (hpos x t)
  rw [hS]

/-! ### Nondimensionalisation -/

private lemma deriv_comp_mul_left (f : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) (z : ℝ) :
    deriv (fun t ↦ f (c * t)) z = c * deriv f (c * z) := by
  by_cases hf : DifferentiableAt ℝ f (c * z)
  · have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c z := by
      simpa using (hasDerivAt_id z).const_mul c
    have hcomp : HasDerivAt (fun t ↦ f (c * t)) (deriv f (c * z) * c) z :=
      hf.hasDerivAt.comp z hlin
    rw [hcomp.deriv, mul_comm]
  · have hnd : ¬ DifferentiableAt ℝ (fun t ↦ f (c * t)) z := by
      intro hd
      have hlin : DifferentiableAt ℝ (fun y : ℝ ↦ c⁻¹ * y) (c * z) :=
        differentiableAt_id.const_mul c⁻¹
      have hd' : DifferentiableAt ℝ (fun t ↦ f (c * t)) (c⁻¹ * (c * z)) := by
        rwa [inv_mul_cancel_left₀ hc]
      have hcomp : DifferentiableAt ℝ (fun y : ℝ ↦ f (c * (c⁻¹ * y))) (c * z) :=
        hd'.comp (c * z) hlin
      have hfun : (fun y : ℝ ↦ f (c * (c⁻¹ * y))) = f := by
        funext y; rw [mul_inv_cancel_left₀ hc]
      rw [hfun] at hcomp
      exact hf hcomp
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnd,
      mul_zero]

/-- Exact dimensionless coupling coefficient `(1 + χ_ρ) / χ_ρ = r_ρ ρ† χ̃_ρ / v²` from the
travelling-wave speed formula. -/
theorem nondim_coupling_coeff_eq {dA rRho chiRhoDim rhoBack : ℝ}
    (hdA : 0 < dA) (hr : 0 < rRho) (hchiDim : 0 < chiRhoDim) (hrhoBack : 0 < rhoBack) :
    rRho * rhoBack * chiRhoDim / waveSpeed dA rRho chiRhoDim rhoBack ^ 2 =
      (1 + chiRhoDim / dA) / (chiRhoDim / dA) := by
  rw [waveSpeed_sq hdA.le hr.le hchiDim.le hrhoBack.le]
  have hdA0 : dA ≠ 0 := hdA.ne'
  have hr0 : rRho ≠ 0 := hr.ne'
  have hchi0 : chiRhoDim ≠ 0 := hchiDim.ne'
  have hrho0 : rhoBack ≠ 0 := hrhoBack.ne'
  have hsum : dA + chiRhoDim ≠ 0 := (add_pos hdA hchiDim).ne'
  field_simp [hdA0, hr0, hchi0, hrho0, hsum]

private lemma chemoTransport_rescaled_iff (dPhiDim chiPhiDim dA v scalePhi scaleS : ℝ)
    (hdA : dA ≠ 0) (hv : v ≠ 0) (hscalePhi : scalePhi ≠ 0)
    (φDim SDim φ S : ℝ → ℝ → ℝ)
    (hφ : ∀ xt tt : ℝ, φDim xt tt = scalePhi * φ (v / dA * xt) (v ^ 2 / dA * tt))
    (hS : ∀ xt tt : ℝ, SDim xt tt = scaleS * S (v / dA * xt) (v ^ 2 / dA * tt)) :
    ChemoTransportPDE dPhiDim chiPhiDim φDim SDim ↔
      ChemoTransportPDE (dPhiDim / dA) (chiPhiDim * scaleS / v) φ S := by
  let ax : ℝ := v / dA
  let at_ : ℝ := v ^ 2 / dA
  have hax : ax ≠ 0 := div_ne_zero hv hdA
  have hat : at_ ≠ 0 := div_ne_zero (pow_ne_zero 2 hv) hdA
  have hφ_fun : φDim = fun xt tt ↦ scalePhi * φ (ax * xt) (at_ * tt) := funext₂ hφ
  have hS_fun : SDim = fun xt tt ↦ scaleS * S (ax * xt) (at_ * tt) := funext₂ hS
  rw [chemoTransportPDE_iff, chemoTransportPDE_iff]
  have hpt : ∀ xt tt : ℝ,
      (deriv (fun s ↦ φDim xt s) tt =
        deriv (fun y ↦ dPhiDim * deriv (fun u ↦ φDim u tt) y -
          chiPhiDim * SDim y tt * φDim y tt) xt) ↔
      (deriv (fun s ↦ φ (ax * xt) s) (at_ * tt) =
        deriv (fun x' ↦ (dPhiDim / dA) * deriv (fun u ↦ φ u (at_ * tt)) x' -
          (chiPhiDim * scaleS / v) * S x' (at_ * tt) * φ x' (at_ * tt)) (ax * xt)) := by
    intro xt tt
    rw [hφ_fun, hS_fun]
    have hlhs : deriv (fun s ↦ scalePhi * φ (ax * xt) (at_ * s)) tt =
        (scalePhi * at_) * deriv (fun s ↦ φ (ax * xt) s) (at_ * tt) := by
      rw [deriv_const_mul_field, deriv_comp_mul_left (fun s ↦ φ (ax * xt) s) hat tt,
        mul_assoc]
    have hflux : (fun y ↦ dPhiDim * deriv (fun u ↦ scalePhi * φ (ax * u) (at_ * tt)) y -
        chiPhiDim * (scaleS * S (ax * y) (at_ * tt)) *
          (scalePhi * φ (ax * y) (at_ * tt))) =
        fun y ↦ (scalePhi * v) *
          ((dPhiDim / dA) * deriv (fun u ↦ φ u (at_ * tt)) (ax * y) -
            (chiPhiDim * scaleS / v) * S (ax * y) (at_ * tt) * φ (ax * y) (at_ * tt)) := by
      funext y
      rw [deriv_const_mul_field, deriv_comp_mul_left (fun u ↦ φ u (at_ * tt)) hax y]
      dsimp only [ax]
      field_simp [hdA, hv]
    have hrhs : deriv (fun y ↦ dPhiDim * deriv (fun u ↦ scalePhi * φ (ax * u) (at_ * tt)) y -
        chiPhiDim * (scaleS * S (ax * y) (at_ * tt)) *
          (scalePhi * φ (ax * y) (at_ * tt))) xt =
        (scalePhi * at_) * deriv (fun x' ↦
          (dPhiDim / dA) * deriv (fun u ↦ φ u (at_ * tt)) x' -
            (chiPhiDim * scaleS / v) * S x' (at_ * tt) * φ x' (at_ * tt)) (ax * xt) := by
      rw [hflux, deriv_const_mul_field,
        deriv_comp_mul_left (fun x' ↦ (dPhiDim / dA) * deriv (fun u ↦ φ u (at_ * tt)) x' -
          (chiPhiDim * scaleS / v) * S x' (at_ * tt) * φ x' (at_ * tt)) hax xt]
      dsimp only [ax, at_]
      ring
    rw [hlhs, hrhs]
    have hcoeff : scalePhi * at_ ≠ 0 := mul_ne_zero hscalePhi hat
    exact mul_right_inj' hcoeff
  constructor
  · intro h x t
    have hx := h (x / ax) (t / at_)
    rw [hpt] at hx
    rwa [mul_div_cancel₀ x hax, mul_div_cancel₀ t hat] at hx
  · intro h xt tt
    rw [hpt]
    exact h (ax * xt) (at_ * tt)

/-- Equivalence between the dimensional Keller–Segel / Burgers chemotaxis PDE system and
`NondimChemoPDE` under the signal scaling `S̃ = (v / χ̃_ρ) S` (`apssamp.tex:284`). -/
theorem nondimChemoPDE_iff_dimensional
    {dA rRho chiRhoDim dRhoDim dEtaDim chiEtaDim rhoBack : ℝ}
    (hdA : 0 < dA) (hr : 0 < rRho) (hchiDim : 0 < chiRhoDim) (hrhoBack : 0 < rhoBack)
    {tildeRho tildeEta tildeS rho eta S : ℝ → ℝ → ℝ}
    (htildeRho : ∀ xt tt : ℝ,
      tildeRho xt tt =
        rhoBack * rho (waveSpeed dA rRho chiRhoDim rhoBack / dA * xt)
          (waveSpeed dA rRho chiRhoDim rhoBack ^ 2 / dA * tt))
    (htildeEta : ∀ xt tt : ℝ,
      tildeEta xt tt =
        eta (waveSpeed dA rRho chiRhoDim rhoBack / dA * xt)
          (waveSpeed dA rRho chiRhoDim rhoBack ^ 2 / dA * tt))
    (htildeS : ∀ xt tt : ℝ,
      tildeS xt tt =
        (waveSpeed dA rRho chiRhoDim rhoBack / chiRhoDim) *
          S (waveSpeed dA rRho chiRhoDim rhoBack / dA * xt)
            (waveSpeed dA rRho chiRhoDim rhoBack ^ 2 / dA * tt)) :
    (ChemoTransportPDE dRhoDim chiRhoDim tildeRho tildeS ∧
      ChemoTransportPDE dEtaDim chiEtaDim tildeEta tildeS ∧
      BurgersSignalPDE dA rRho tildeS tildeRho) ↔
      NondimChemoPDE (chiRhoDim / dA) (dRhoDim / dA) (dEtaDim / dA)
        (chiEtaDim / chiRhoDim) rho eta S := by
  let v : ℝ := waveSpeed dA rRho chiRhoDim rhoBack
  have hv_pos : 0 < v := waveSpeed_pos hdA hr hchiDim hrhoBack
  have hv : v ≠ 0 := hv_pos.ne'
  have hdA0 : dA ≠ 0 := hdA.ne'
  have hchi0 : chiRhoDim ≠ 0 := hchiDim.ne'
  have hrho0 : rhoBack ≠ 0 := hrhoBack.ne'
  have htr_rho : ChemoTransportPDE dRhoDim chiRhoDim tildeRho tildeS ↔
      ChemoTransportPDE (dRhoDim / dA) 1 rho S := by
    have h1 := chemoTransport_rescaled_iff dRhoDim chiRhoDim dA v rhoBack (v / chiRhoDim)
      hdA0 hv hrho0 tildeRho tildeS rho S htildeRho htildeS
    have hcoeff : chiRhoDim * (v / chiRhoDim) / v = 1 := by field_simp [hchi0, hv]
    rwa [hcoeff] at h1
  have htr_eta : ChemoTransportPDE dEtaDim chiEtaDim tildeEta tildeS ↔
      ChemoTransportPDE (dEtaDim / dA) (chiEtaDim / chiRhoDim) eta S := by
    have h1 := chemoTransport_rescaled_iff dEtaDim chiEtaDim dA v 1 (v / chiRhoDim)
      hdA0 hv one_ne_zero tildeEta tildeS eta S
      (fun xt tt ↦ by rw [htildeEta xt tt, one_mul]) htildeS
    have hcoeff : chiEtaDim * (v / chiRhoDim) / v = chiEtaDim / chiRhoDim := by
      field_simp [hchi0, hv]
    rwa [hcoeff] at h1
  let ax : ℝ := v / dA
  let at_ : ℝ := v ^ 2 / dA
  have hax : ax ≠ 0 := div_ne_zero hv hdA0
  have hat : at_ ≠ 0 := div_ne_zero (pow_ne_zero 2 hv) hdA0
  have hS_fun : tildeS = fun xt tt ↦ (v / chiRhoDim) * S (ax * xt) (at_ * tt) :=
    funext₂ htildeS
  have hrho_fun : tildeRho = fun xt tt ↦ rhoBack * rho (ax * xt) (at_ * tt) :=
    funext₂ htildeRho
  have hburg_pt : ∀ xt tt : ℝ,
      (deriv (fun s ↦ tildeS xt s) tt =
        dA * deriv (fun y ↦ deriv (fun u ↦ tildeS u tt) y + tildeS y tt ^ 2) xt -
          rRho * deriv (fun y ↦ tildeRho y tt) xt) ↔
      (deriv (fun s ↦ S (ax * xt) s) (at_ * tt) =
        deriv (fun x' ↦ deriv (fun u ↦ S u (at_ * tt)) x' +
          S x' (at_ * tt) ^ 2 / (chiRhoDim / dA)) (ax * xt) -
          (1 + chiRhoDim / dA) / (chiRhoDim / dA) *
            deriv (fun x' ↦ rho x' (at_ * tt)) (ax * xt)) := by
    intro xt tt
    rw [hS_fun, hrho_fun]
    have hcoeff_neq : v ^ 3 / (dA * chiRhoDim) ≠ 0 :=
      div_ne_zero (pow_ne_zero 3 hv) (mul_ne_zero hdA0 hchi0)
    have hlhs : deriv (fun s ↦ (v / chiRhoDim) * S (ax * xt) (at_ * s)) tt =
        (v ^ 3 / (dA * chiRhoDim)) * deriv (fun s ↦ S (ax * xt) s) (at_ * tt) := by
      rw [deriv_const_mul_field, deriv_comp_mul_left (fun s ↦ S (ax * xt) s) hat tt]
      dsimp only [at_]
      ring
    have hflux : (fun y ↦ deriv (fun u ↦ (v / chiRhoDim) * S (ax * u) (at_ * tt)) y +
        ((v / chiRhoDim) * S (ax * y) (at_ * tt)) ^ 2) =
        fun y ↦ (v ^ 2 / (dA * chiRhoDim)) *
          (deriv (fun u ↦ S u (at_ * tt)) (ax * y) +
            S (ax * y) (at_ * tt) ^ 2 / (chiRhoDim / dA)) := by
      funext y
      rw [deriv_const_mul_field, deriv_comp_mul_left (fun u ↦ S u (at_ * tt)) hax y]
      dsimp only [ax]
      field_simp [hdA0, hchi0]
    have hterm1 : dA * deriv (fun y ↦
        deriv (fun u ↦ (v / chiRhoDim) * S (ax * u) (at_ * tt)) y +
          ((v / chiRhoDim) * S (ax * y) (at_ * tt)) ^ 2) xt =
        (v ^ 3 / (dA * chiRhoDim)) * deriv (fun x' ↦
          deriv (fun u ↦ S u (at_ * tt)) x' +
            S x' (at_ * tt) ^ 2 / (chiRhoDim / dA)) (ax * xt) := by
      rw [hflux, deriv_const_mul_field,
        deriv_comp_mul_left (fun x' ↦ deriv (fun u ↦ S u (at_ * tt)) x' +
          S x' (at_ * tt) ^ 2 / (chiRhoDim / dA)) hax xt]
      dsimp only [ax]
      field_simp [hdA0, hchi0]
    have hcouple := nondim_coupling_coeff_eq hdA hr hchiDim hrhoBack
    have hrhs_coeff : rRho * rhoBack * ax =
        (v ^ 3 / (dA * chiRhoDim)) * ((1 + chiRhoDim / dA) / (chiRhoDim / dA)) := by
      rw [← hcouple]
      dsimp only [ax, v]
      field_simp [hdA0, hchi0, hv]
    have hterm2 : rRho * deriv (fun y ↦ rhoBack * rho (ax * y) (at_ * tt)) xt =
        (v ^ 3 / (dA * chiRhoDim)) *
          ((1 + chiRhoDim / dA) / (chiRhoDim / dA) *
            deriv (fun x' ↦ rho x' (at_ * tt)) (ax * xt)) := by
      rw [deriv_const_mul_field, deriv_comp_mul_left (fun u ↦ rho u (at_ * tt)) hax xt]
      calc
        rRho * (rhoBack * (ax * deriv (fun u ↦ rho u (at_ * tt)) (ax * xt)))
            = (rRho * rhoBack * ax) * deriv (fun u ↦ rho u (at_ * tt)) (ax * xt) := by ring
        _ = (v ^ 3 / (dA * chiRhoDim)) * ((1 + chiRhoDim / dA) / (chiRhoDim / dA) *
              deriv (fun x' ↦ rho x' (at_ * tt)) (ax * xt)) := by
            rw [hrhs_coeff]; ring
    rw [hlhs, hterm1, hterm2, ← mul_sub]
    exact mul_right_inj' hcoeff_neq
  have hburg : BurgersSignalPDE dA rRho tildeS tildeRho ↔
      ∀ x t : ℝ, deriv (fun s ↦ S x s) t =
        deriv (fun y ↦ deriv (fun u ↦ S u t) y + S y t ^ 2 / (chiRhoDim / dA)) x -
          (1 + chiRhoDim / dA) / (chiRhoDim / dA) * deriv (fun y ↦ rho y t) x := by
    rw [burgersSignalPDE_iff]
    constructor
    · intro h x t
      have hx := h (x / ax) (t / at_)
      rw [hburg_pt] at hx
      rwa [mul_div_cancel₀ x hax, mul_div_cancel₀ t hat] at hx
    · intro h xt tt
      rw [hburg_pt]
      exact h (ax * xt) (at_ * tt)
  rw [nondimChemoPDE_iff]
  exact and_congr htr_rho (and_congr htr_eta hburg)

/-! ### Travelling-wave reduction and conservative first integrals -/

private lemma deriv_const_sub_comp (f : ℝ → ℝ) (x t : ℝ) :
    deriv (fun s ↦ f (x - s)) t = -deriv f (x - t) := by
  by_cases hf : DifferentiableAt ℝ f (x - t)
  · have hlin : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t :=
      (hasDerivAt_id t).const_sub x
    have hcomp : HasDerivAt (fun s ↦ f (x - s)) (deriv f (x - t) * (-1)) t :=
      hf.hasDerivAt.comp t hlin
    rw [hcomp.deriv]
    ring
  · have hnd : ¬ DifferentiableAt ℝ (fun s ↦ f (x - s)) t := by
      intro hd
      have hlin : DifferentiableAt ℝ (fun s : ℝ ↦ x - s) (x - t) :=
        (differentiableAt_const x).sub differentiableAt_id
      have hd' : DifferentiableAt ℝ (fun s ↦ f (x - s)) (x - (x - t)) := by
        simpa [sub_sub_cancel] using hd
      have hcomp : DifferentiableAt ℝ (fun s : ℝ ↦ f (x - (x - s))) (x - t) :=
        hd'.comp (x - t) hlin
      have hfun : (fun s : ℝ ↦ f (x - (x - s))) = f := by funext s; ring_nf
      rw [hfun] at hcomp
      exact hf hcomp
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnd,
      neg_zero]

/-- Travelling-wave reduction of `NondimChemoPDE` under `z = x - t` yields the conservative
second-order ODE system `ConservativeTWSystem`. -/
theorem nondimChemoPDE_travellingWave {chiRho dRho dEta kappa : ℝ} {ρ η S : ℝ → ℝ}
    (hpde : NondimChemoPDE chiRho dRho dEta kappa
      (fun x t ↦ ρ (x - t)) (fun x t ↦ η (x - t)) (fun x t ↦ S (x - t)))
    (hρ : ContDiff ℝ 2 ρ) (hη : ContDiff ℝ 2 η) (hS : ContDiff ℝ 2 S) :
    ConservativeTWSystem chiRho dRho dEta kappa ρ η S := by
  rw [nondimChemoPDE_iff, chemoTransportPDE_iff, chemoTransportPDE_iff] at hpde
  rcases hpde with ⟨hρ_pde, hη_pde, hS_pde⟩
  have hρ_d : Differentiable ℝ ρ := hρ.differentiable (by simp)
  have hρ'_d : Differentiable ℝ (deriv ρ) := hρ.differentiable_deriv_two
  have hη_d : Differentiable ℝ η := hη.differentiable (by simp)
  have hη'_d : Differentiable ℝ (deriv η) := hη.differentiable_deriv_two
  have hS_d : Differentiable ℝ S := hS.differentiable (by simp)
  have hS'_d : Differentiable ℝ (deriv S) := hS.differentiable_deriv_two
  rw [conservativeTWSystem_iff]
  intro z
  have h1 : deriv (fun y ↦ dRho * deriv ρ y + ρ y - S y * ρ y) z = 0 := by
    have hpt := hρ_pde z 0
    have hlhs : deriv (fun s ↦ ρ (z - s)) 0 = -deriv ρ z := by
      simpa using deriv_const_sub_comp ρ z 0
    have hrhs_fun : (fun y ↦ dRho * deriv (fun u ↦ ρ (u - 0)) y -
        1 * S (y - 0) * ρ (y - 0)) =
        fun y ↦ dRho * deriv ρ y - S y * ρ y := by
      funext y
      simp only [sub_zero, one_mul]
    rw [hlhs, hrhs_fun] at hpt
    have hflux_diff : DifferentiableAt ℝ (fun y ↦ dRho * deriv ρ y - S y * ρ y) z :=
      ((hρ'_d z).const_mul dRho).sub ((hS_d z).mul (hρ_d z))
    have hsub : (fun y ↦ dRho * deriv ρ y + ρ y - S y * ρ y) =
        fun y ↦ (dRho * deriv ρ y - S y * ρ y) + ρ y := by funext y; ring
    have hder1 : HasDerivAt (fun y ↦ dRho * deriv ρ y - S y * ρ y + ρ y)
        (deriv (fun y ↦ dRho * deriv ρ y - S y * ρ y) z + deriv ρ z) z :=
      hflux_diff.hasDerivAt.add (hρ_d z).hasDerivAt
    rw [hsub, hder1.deriv, ← hpt]
    ring
  have h2 : deriv (fun y ↦ dEta * deriv η y + η y - kappa * S y * η y) z = 0 := by
    have hpt := hη_pde z 0
    have hlhs : deriv (fun s ↦ η (z - s)) 0 = -deriv η z := by
      simpa using deriv_const_sub_comp η z 0
    have hrhs_fun : (fun y ↦ dEta * deriv (fun u ↦ η (u - 0)) y -
        kappa * S (y - 0) * η (y - 0)) =
        fun y ↦ dEta * deriv η y - kappa * S y * η y := by
      funext y
      simp only [sub_zero]
    rw [hlhs, hrhs_fun] at hpt
    have hflux_diff : DifferentiableAt ℝ (fun y ↦ dEta * deriv η y - kappa * S y * η y) z :=
      ((hη'_d z).const_mul dEta).sub (((hS_d z).const_mul kappa).mul (hη_d z))
    have hsub : (fun y ↦ dEta * deriv η y + η y - kappa * S y * η y) =
        fun y ↦ (dEta * deriv η y - kappa * S y * η y) + η y := by funext y; ring
    have hder2 : HasDerivAt (fun y ↦ dEta * deriv η y - kappa * S y * η y + η y)
        (deriv (fun y ↦ dEta * deriv η y - kappa * S y * η y) z + deriv η z) z :=
      hflux_diff.hasDerivAt.add (hη_d z).hasDerivAt
    rw [hsub, hder2.deriv, ← hpt]
    ring
  have h3 :
      deriv (fun y ↦ deriv S y + S y ^ 2 / chiRho + S y - (1 + chiRho) / chiRho * ρ y) z = 0 := by
    have hpt := hS_pde z 0
    have hlhs : deriv (fun s ↦ S (z - s)) 0 = -deriv S z := by
      simpa using deriv_const_sub_comp S z 0
    have hrhs_fun1 : (fun y ↦ deriv (fun u ↦ S (u - 0)) y + S (y - 0) ^ 2 / chiRho) =
        fun y ↦ deriv S y + S y ^ 2 / chiRho := by
      funext y
      simp only [sub_zero]
    have hrhs_fun2 : (fun y ↦ ρ (y - 0)) = ρ := by funext y; simp only [sub_zero]
    rw [hlhs, hrhs_fun1, hrhs_fun2] at hpt
    have hflux_diff : DifferentiableAt ℝ (fun y ↦ deriv S y + S y ^ 2 / chiRho) z :=
      (hS'_d z).add (((hS_d z).pow 2).div_const chiRho)
    have hderiv3 : HasDerivAt
        (fun y ↦ deriv S y + S y ^ 2 / chiRho + S y - (1 + chiRho) / chiRho * ρ y)
        ((deriv (fun y ↦ deriv S y + S y ^ 2 / chiRho) z + deriv S z) -
          (1 + chiRho) / chiRho * deriv ρ z) z :=
      (hflux_diff.hasDerivAt.add (hS_d z).hasDerivAt).sub
        ((hρ_d z).hasDerivAt.const_mul ((1 + chiRho) / chiRho))
    rw [hderiv3.deriv]
    linarith
  exact ⟨h1, h2, h3⟩

/-- Any solution of the first-order system `TravellingWaveODE` satisfies `ConservativeTWSystem`
when `χ_ρ ≠ 0`. -/
theorem travellingWaveODE_to_conservativeTWSystem {chiRho dRho dEta kappa : ℝ}
    {ρ η S : ℝ → ℝ} (hchi : chiRho ≠ 0)
    (hode : TravellingWaveODE chiRho dRho dEta kappa ρ η S) :
    ConservativeTWSystem chiRho dRho dEta kappa ρ η S := by
  rw [travellingWaveODE_iff] at hode
  rw [conservativeTWSystem_iff]
  have hflux1 : (fun y ↦ dRho * deriv ρ y + ρ y - S y * ρ y) = fun _ ↦ 0 := by
    funext y
    linarith [(hode y).1]
  have hflux2 : (fun y ↦ dEta * deriv η y + η y - kappa * S y * η y) = fun _ ↦ 0 := by
    funext y
    linarith [(hode y).2.1]
  have hflux3 :
      (fun y ↦ deriv S y + S y ^ 2 / chiRho + S y - (1 + chiRho) / chiRho * ρ y) =
        fun _ ↦ 0 := by
    funext y
    have h3 := (hode y).2.2
    field_simp [hchi]
    linarith
  intro z
  rw [hflux1, hflux2, hflux3]
  simp

/-- Integration of `ConservativeTWSystem`: differentiable conservative fluxes are globally
constant on `ℝ`. -/
theorem conservativeTWSystem_eq_constants {chiRho dRho dEta kappa : ℝ} {ρ η S : ℝ → ℝ}
    (hcons : ConservativeTWSystem chiRho dRho dEta kappa ρ η S)
    (h1 : Differentiable ℝ (fun y ↦ dRho * deriv ρ y + ρ y - S y * ρ y))
    (h2 : Differentiable ℝ (fun y ↦ dEta * deriv η y + η y - kappa * S y * η y))
    (h3 : Differentiable ℝ
      (fun y ↦ deriv S y + S y ^ 2 / chiRho + S y - (1 + chiRho) / chiRho * ρ y)) :
    ∃ C₁ C₂ C₃ : ℝ, ∀ z : ℝ,
      dRho * deriv ρ z + ρ z - S z * ρ z = C₁ ∧
        dEta * deriv η z + η z - kappa * S z * η z = C₂ ∧
        deriv S z + S z ^ 2 / chiRho + S z - (1 + chiRho) / chiRho * ρ z = C₃ := by
  rw [conservativeTWSystem_iff] at hcons
  refine ⟨dRho * deriv ρ 0 + ρ 0 - S 0 * ρ 0,
    dEta * deriv η 0 + η 0 - kappa * S 0 * η 0,
    deriv S 0 + S 0 ^ 2 / chiRho + S 0 - (1 + chiRho) / chiRho * ρ 0,
    fun z ↦ ⟨?_, ?_, ?_⟩⟩
  · exact is_const_of_deriv_eq_zero h1 (fun y ↦ (hcons y).1) z 0
  · exact is_const_of_deriv_eq_zero h2 (fun y ↦ (hcons y).2.1) z 0
  · exact is_const_of_deriv_eq_zero h3 (fun y ↦ (hcons y).2.2) z 0

private lemma exists_seq_tendsto_deriv_zero_atTop {f : ℝ → ℝ} {L : ℝ}
    (hf : Differentiable ℝ f) (hlim : Tendsto f atTop (𝓝 L)) :
    ∃ c : ℕ → ℝ, Tendsto c atTop atTop ∧ Tendsto (fun n ↦ deriv f (c n)) atTop (𝓝 0) := by
  have hstep : ∀ n : ℕ, ∃ c ∈ Set.Ioo (n : ℝ) (n + 1 : ℝ),
      deriv f c = f (n + 1 : ℝ) - f (n : ℝ) := by
    intro n
    have hlt : (n : ℝ) < (n + 1 : ℝ) := by linarith
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt
      hf.continuous.continuousOn (fun x _ ↦ (hf x).hasDerivAt)
    refine ⟨c, hc_mem, ?_⟩
    rw [hc_eq]
    have hden : (n + 1 : ℝ) - (n : ℝ) = 1 := by ring
    rw [hden, div_one]
  choose c hc_mem hc_eq using hstep
  refine ⟨c, ?_, ?_⟩
  · rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt b
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
    exact le_trans hN.le (le_trans hn_le (hc_mem n).1.le)
  · have hc_fun : (fun n : ℕ ↦ deriv f (c n)) = fun n : ℕ ↦ f (n + 1 : ℝ) - f (n : ℝ) :=
      funext hc_eq
    rw [hc_fun]
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ ↦ f ((n : ℝ) + 1)) atTop (𝓝 L) :=
      hlim.comp (hnat.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun n : ℕ ↦ f (n : ℝ)) atTop (𝓝 L) := hlim.comp hnat
    simpa using h1.sub h2

private lemma exists_seq_tendsto_deriv_zero_atBot {f : ℝ → ℝ} {L : ℝ}
    (hf : Differentiable ℝ f) (hlim : Tendsto f atBot (𝓝 L)) :
    ∃ c : ℕ → ℝ, Tendsto c atTop atBot ∧ Tendsto (fun n ↦ deriv f (c n)) atTop (𝓝 0) := by
  have hstep : ∀ n : ℕ, ∃ c ∈ Set.Ioo (-(n + 1 : ℝ)) (-(n : ℝ)),
      deriv f c = f (-(n : ℝ)) - f (-(n + 1 : ℝ)) := by
    intro n
    have hlt : -(n + 1 : ℝ) < -(n : ℝ) := by linarith
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt
      hf.continuous.continuousOn (fun x _ ↦ (hf x).hasDerivAt)
    refine ⟨c, hc_mem, ?_⟩
    rw [hc_eq]
    have hden : -(n : ℝ) - -(n + 1 : ℝ) = 1 := by ring
    rw [hden, div_one]
  choose c hc_mem hc_eq using hstep
  refine ⟨c, ?_, ?_⟩
  · rw [tendsto_atTop_atBot]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt (-b)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
    have hcn : c n < -(n : ℝ) := (hc_mem n).2
    linarith
  · have hc_fun : (fun n : ℕ ↦ deriv f (c n)) =
        fun n : ℕ ↦ f (-(n : ℝ)) - f (-(n + 1 : ℝ)) := funext hc_eq
    rw [hc_fun]
    have hneg : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    have hneg1 : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ ↦ f (-(n : ℝ))) atTop (𝓝 L) := hlim.comp hneg
    have h2 : Tendsto (fun n : ℕ ↦ f (-((n : ℝ) + 1))) atTop (𝓝 L) := hlim.comp hneg1
    simpa using h1.sub h2

/-- Equivalence between `ConservativeTWSystem` and `TravellingWaveODE` under the leading-edge
far-field condition `(ρ, η, S) → (0, 0, 0)` as `z → +∞`. -/
theorem conservativeTWSystem_iff_travellingWaveODE_of_tendsto_atTop
    {chiRho dRho dEta kappa : ℝ} {ρ η S : ℝ → ℝ} (hchi : chiRho ≠ 0)
    (hρ : Differentiable ℝ ρ) (hη : Differentiable ℝ η) (hS : Differentiable ℝ S)
    (h1 : Differentiable ℝ (fun y ↦ dRho * deriv ρ y + ρ y - S y * ρ y))
    (h2 : Differentiable ℝ (fun y ↦ dEta * deriv η y + η y - kappa * S y * η y))
    (h3 : Differentiable ℝ
      (fun y ↦ deriv S y + S y ^ 2 / chiRho + S y - (1 + chiRho) / chiRho * ρ y))
    (hρ_lim : Tendsto ρ atTop (𝓝 0))
    (hη_lim : Tendsto η atTop (𝓝 0))
    (hS_lim : Tendsto S atTop (𝓝 0)) :
    ConservativeTWSystem chiRho dRho dEta kappa ρ η S ↔
      TravellingWaveODE chiRho dRho dEta kappa ρ η S := by
  refine ⟨fun hcons ↦ ?_, travellingWaveODE_to_conservativeTWSystem hchi⟩
  obtain ⟨C₁, C₂, C₃, hC⟩ := conservativeTWSystem_eq_constants hcons h1 h2 h3
  have hC1 : C₁ = 0 := by
    obtain ⟨c, hc_lim, hc_deriv⟩ := exists_seq_tendsto_deriv_zero_atTop hρ hρ_lim
    have hval : Tendsto (fun n ↦ dRho * deriv ρ (c n) + ρ (c n) - S (c n) * ρ (c n))
        atTop (𝓝 (dRho * 0 + 0 - 0 * 0)) :=
      ((tendsto_const_nhds.mul hc_deriv).add (hρ_lim.comp hc_lim)).sub
        ((hS_lim.comp hc_lim).mul (hρ_lim.comp hc_lim))
    have hconst : Tendsto (fun n ↦ dRho * deriv ρ (c n) + ρ (c n) - S (c n) * ρ (c n))
        atTop (𝓝 C₁) := by
      simp [fun n ↦ (hC (c n)).1]
    have hlim_eq := tendsto_nhds_unique hconst hval
    linarith
  have hC2 : C₂ = 0 := by
    obtain ⟨c, hc_lim, hc_deriv⟩ := exists_seq_tendsto_deriv_zero_atTop hη hη_lim
    have hval : Tendsto (fun n ↦ dEta * deriv η (c n) + η (c n) - kappa * S (c n) * η (c n))
        atTop (𝓝 (dEta * 0 + 0 - kappa * 0 * 0)) :=
      ((tendsto_const_nhds.mul hc_deriv).add (hη_lim.comp hc_lim)).sub
        (((tendsto_const_nhds.mul (hS_lim.comp hc_lim)).mul (hη_lim.comp hc_lim)))
    have hconst : Tendsto
        (fun n ↦ dEta * deriv η (c n) + η (c n) - kappa * S (c n) * η (c n))
        atTop (𝓝 C₂) := by
      simp [fun n ↦ (hC (c n)).2.1]
    have hlim_eq := tendsto_nhds_unique hconst hval
    linarith
  have hC3 : C₃ = 0 := by
    obtain ⟨c, hc_lim, hc_deriv⟩ := exists_seq_tendsto_deriv_zero_atTop hS hS_lim
    have hval : Tendsto (fun n ↦ deriv S (c n) + S (c n) ^ 2 / chiRho + S (c n) -
        (1 + chiRho) / chiRho * ρ (c n))
        atTop (𝓝 (0 + 0 ^ 2 / chiRho + 0 - (1 + chiRho) / chiRho * 0)) :=
      ((hc_deriv.add (((hS_lim.comp hc_lim).pow 2).div_const chiRho)).add
        (hS_lim.comp hc_lim)).sub (tendsto_const_nhds.mul (hρ_lim.comp hc_lim))
    have hconst : Tendsto (fun n ↦ deriv S (c n) + S (c n) ^ 2 / chiRho + S (c n) -
        (1 + chiRho) / chiRho * ρ (c n)) atTop (𝓝 C₃) := by
      simp [fun n ↦ (hC (c n)).2.2]
    have hlim_eq := tendsto_nhds_unique hconst hval
    simpa using hlim_eq
  rw [travellingWaveODE_iff]
  intro z
  rcases hC z with ⟨hz1, hz2, hz3⟩
  rw [hC1] at hz1
  rw [hC2] at hz2
  rw [hC3] at hz3
  refine ⟨by linarith, by linarith, ?_⟩
  field_simp [hchi] at hz3
  linarith

/-- Equivalence between `ConservativeTWSystem` and `TravellingWaveODE` under the back-of-wave
far-field condition `(ρ, η, S) → (1, 0, 1)` as `z → -∞`. -/
theorem conservativeTWSystem_iff_travellingWaveODE_of_tendsto_atBot
    {chiRho dRho dEta kappa : ℝ} {ρ η S : ℝ → ℝ} (hchi : chiRho ≠ 0)
    (hρ : Differentiable ℝ ρ) (hη : Differentiable ℝ η) (hS : Differentiable ℝ S)
    (h1 : Differentiable ℝ (fun y ↦ dRho * deriv ρ y + ρ y - S y * ρ y))
    (h2 : Differentiable ℝ (fun y ↦ dEta * deriv η y + η y - kappa * S y * η y))
    (h3 : Differentiable ℝ
      (fun y ↦ deriv S y + S y ^ 2 / chiRho + S y - (1 + chiRho) / chiRho * ρ y))
    (hρ_lim : Tendsto ρ atBot (𝓝 1))
    (hη_lim : Tendsto η atBot (𝓝 0))
    (hS_lim : Tendsto S atBot (𝓝 1)) :
    ConservativeTWSystem chiRho dRho dEta kappa ρ η S ↔
      TravellingWaveODE chiRho dRho dEta kappa ρ η S := by
  refine ⟨fun hcons ↦ ?_, travellingWaveODE_to_conservativeTWSystem hchi⟩
  obtain ⟨C₁, C₂, C₃, hC⟩ := conservativeTWSystem_eq_constants hcons h1 h2 h3
  have hC1 : C₁ = 0 := by
    obtain ⟨c, hc_lim, hc_deriv⟩ := exists_seq_tendsto_deriv_zero_atBot hρ hρ_lim
    have hval : Tendsto (fun n ↦ dRho * deriv ρ (c n) + ρ (c n) - S (c n) * ρ (c n))
        atTop (𝓝 (dRho * 0 + 1 - 1 * 1)) :=
      ((tendsto_const_nhds.mul hc_deriv).add (hρ_lim.comp hc_lim)).sub
        ((hS_lim.comp hc_lim).mul (hρ_lim.comp hc_lim))
    have hconst : Tendsto (fun n ↦ dRho * deriv ρ (c n) + ρ (c n) - S (c n) * ρ (c n))
        atTop (𝓝 C₁) := by
      simp [fun n ↦ (hC (c n)).1]
    have hlim_eq := tendsto_nhds_unique hconst hval
    linarith
  have hC2 : C₂ = 0 := by
    obtain ⟨c, hc_lim, hc_deriv⟩ := exists_seq_tendsto_deriv_zero_atBot hη hη_lim
    have hval : Tendsto (fun n ↦ dEta * deriv η (c n) + η (c n) - kappa * S (c n) * η (c n))
        atTop (𝓝 (dEta * 0 + 0 - kappa * 1 * 0)) :=
      ((tendsto_const_nhds.mul hc_deriv).add (hη_lim.comp hc_lim)).sub
        (((tendsto_const_nhds.mul (hS_lim.comp hc_lim)).mul (hη_lim.comp hc_lim)))
    have hconst : Tendsto
        (fun n ↦ dEta * deriv η (c n) + η (c n) - kappa * S (c n) * η (c n))
        atTop (𝓝 C₂) := by
      simp [fun n ↦ (hC (c n)).2.1]
    have hlim_eq := tendsto_nhds_unique hconst hval
    linarith
  have hC3 : C₃ = 0 := by
    obtain ⟨c, hc_lim, hc_deriv⟩ := exists_seq_tendsto_deriv_zero_atBot hS hS_lim
    have hval : Tendsto (fun n ↦ deriv S (c n) + S (c n) ^ 2 / chiRho + S (c n) -
        (1 + chiRho) / chiRho * ρ (c n))
        atTop (𝓝 (0 + 1 ^ 2 / chiRho + 1 - (1 + chiRho) / chiRho * 1)) :=
      ((hc_deriv.add (((hS_lim.comp hc_lim).pow 2).div_const chiRho)).add
        (hS_lim.comp hc_lim)).sub (tendsto_const_nhds.mul (hρ_lim.comp hc_lim))
    have hconst : Tendsto (fun n ↦ deriv S (c n) + S (c n) ^ 2 / chiRho + S (c n) -
        (1 + chiRho) / chiRho * ρ (c n)) atTop (𝓝 C₃) := by
      simp [fun n ↦ (hC (c n)).2.2]
    have hlim_eq := tendsto_nhds_unique hconst hval
    have hzero : 0 + (1 : ℝ) ^ 2 / chiRho + 1 - (1 + chiRho) / chiRho * 1 = 0 := by
      field_simp [hchi]
      ring
    rwa [hzero] at hlim_eq
  rw [travellingWaveODE_iff]
  intro z
  rcases hC z with ⟨hz1, hz2, hz3⟩
  rw [hC1] at hz1
  rw [hC2] at hz2
  rw [hC3] at hz3
  refine ⟨by linarith, by linarith, ?_⟩
  field_simp [hchi] at hz3
  linarith

/-- The constant back-of-wave state `(1, 0, 1)` satisfies `TravellingWaveODE`. -/
theorem travellingWaveODE_steady_back (chiRho dRho dEta kappa : ℝ) :
    TravellingWaveODE chiRho dRho dEta kappa (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) := by
  rw [travellingWaveODE_iff]
  intro z
  simp [mul_add]

/-- The constant leading-edge state `(0, 0, 0)` satisfies `TravellingWaveODE`. -/
theorem travellingWaveODE_steady_front (chiRho dRho dEta kappa : ℝ) :
    TravellingWaveODE chiRho dRho dEta kappa (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
  rw [travellingWaveODE_iff]
  intro z
  simp

/-- Any differentiable solution of `TravellingWaveODE` converging as `z → +∞` converges to a
steady-state equilibrium of the algebraic right-hand sides. -/
theorem travellingWaveODE_limit_algebraic_atTop {chiRho dRho dEta kappa Lρ Lη LS : ℝ}
    {ρ η S : ℝ → ℝ} (hode : TravellingWaveODE chiRho dRho dEta kappa ρ η S)
    (hρ : Differentiable ℝ ρ) (hη : Differentiable ℝ η) (hS : Differentiable ℝ S)
    (hρ_lim : Tendsto ρ atTop (𝓝 Lρ)) (hη_lim : Tendsto η atTop (𝓝 Lη))
    (hS_lim : Tendsto S atTop (𝓝 LS)) :
    Lρ * (LS - 1) = 0 ∧ Lη * (kappa * LS - 1) = 0 ∧
      (1 + chiRho) * Lρ - LS * (LS + chiRho) = 0 := by
  rw [travellingWaveODE_iff] at hode
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c, hc_lim, hc_deriv⟩ := exists_seq_tendsto_deriv_zero_atTop hρ hρ_lim
    have h1 : Tendsto (fun n ↦ dRho * deriv ρ (c n)) atTop (𝓝 (dRho * 0)) :=
      tendsto_const_nhds.mul hc_deriv
    have h2 : Tendsto (fun n ↦ ρ (c n) * (S (c n) - 1)) atTop (𝓝 (Lρ * (LS - 1))) :=
      (hρ_lim.comp hc_lim).mul ((hS_lim.comp hc_lim).sub tendsto_const_nhds)
    have heq : (fun n ↦ dRho * deriv ρ (c n)) = fun n ↦ ρ (c n) * (S (c n) - 1) :=
      funext fun n ↦ (hode (c n)).1
    rw [heq] at h1
    simpa using (tendsto_nhds_unique h1 h2).symm
  · obtain ⟨c, hc_lim, hc_deriv⟩ := exists_seq_tendsto_deriv_zero_atTop hη hη_lim
    have h1 : Tendsto (fun n ↦ dEta * deriv η (c n)) atTop (𝓝 (dEta * 0)) :=
      tendsto_const_nhds.mul hc_deriv
    have h2 : Tendsto (fun n ↦ η (c n) * (kappa * S (c n) - 1))
        atTop (𝓝 (Lη * (kappa * LS - 1))) :=
      (hη_lim.comp hc_lim).mul
        ((tendsto_const_nhds.mul (hS_lim.comp hc_lim)).sub tendsto_const_nhds)
    have heq : (fun n ↦ dEta * deriv η (c n)) = fun n ↦ η (c n) * (kappa * S (c n) - 1) :=
      funext fun n ↦ (hode (c n)).2.1
    rw [heq] at h1
    simpa using (tendsto_nhds_unique h1 h2).symm
  · obtain ⟨c, hc_lim, hc_deriv⟩ := exists_seq_tendsto_deriv_zero_atTop hS hS_lim
    have h1 : Tendsto (fun n ↦ chiRho * deriv S (c n)) atTop (𝓝 (chiRho * 0)) :=
      tendsto_const_nhds.mul hc_deriv
    have h2 : Tendsto (fun n ↦ (1 + chiRho) * ρ (c n) - S (c n) * (S (c n) + chiRho))
        atTop (𝓝 ((1 + chiRho) * Lρ - LS * (LS + chiRho))) :=
      (tendsto_const_nhds.mul (hρ_lim.comp hc_lim)).sub
        ((hS_lim.comp hc_lim).mul ((hS_lim.comp hc_lim).add tendsto_const_nhds))
    have heq : (fun n ↦ chiRho * deriv S (c n)) =
        fun n ↦ (1 + chiRho) * ρ (c n) - S (c n) * (S (c n) + chiRho) :=
      funext fun n ↦ (hode (c n)).2.2
    rw [heq] at h1
    simpa using (tendsto_nhds_unique h1 h2).symm

/-! ### Sensor integrating factor -/

/-- The integrating-factor expression `η(z) = K_η exp(D_η⁻¹ ∫_{z₀}^z (κ S(t) - 1) dt)`
satisfies the sensor ODE `D_η η'(z) = η(z)(κ S(z) - 1)`. -/
theorem sensorIntegratingFactor_ode {dEta kappa K_eta z₀ : ℝ} {S η : ℝ → ℝ}
    (hdEta : 0 < dEta) (hS : Continuous S)
    (hη : ∀ z : ℝ, η z = K_eta * Real.exp ((1 / dEta) * ∫ t in z₀..z, (kappa * S t - 1))) :
    ∀ z : ℝ, dEta * deriv η z = η z * (kappa * S z - 1) := by
  intro z
  have hg_cont : Continuous (fun t ↦ kappa * S t - 1) :=
    (continuous_const.mul hS).sub continuous_const
  let I : ℝ → ℝ := fun y ↦ ∫ t in z₀..y, (kappa * S t - 1)
  have hI : HasDerivAt I (kappa * S z - 1) z :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable z₀ z)
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  have hfun : η = fun y ↦ K_eta * Real.exp ((1 / dEta) * I y) := funext hη
  have hη_deriv : HasDerivAt η
      (K_eta * (Real.exp ((1 / dEta) * I z) * ((1 / dEta) * (kappa * S z - 1)))) z := by
    rw [hfun]
    have hexp : HasDerivAt (fun y ↦ Real.exp ((1 / dEta) * I y))
        (Real.exp ((1 / dEta) * I z) * ((1 / dEta) * (kappa * S z - 1))) z :=
      (hI.const_mul (1 / dEta)).exp
    exact hexp.const_mul K_eta
  rw [hη_deriv.deriv, hη z]
  have hd0 : dEta ≠ 0 := hdEta.ne'
  let E : ℝ := Real.exp ((1 / dEta) * I z)
  change dEta * (K_eta * (E * ((1 / dEta) * (kappa * S z - 1)))) =
    K_eta * E * (kappa * S z - 1)
  field_simp [hd0]

/-- Any differentiable solution of `D_η η'(z) = η(z)(κ S(z) - 1)` coincides with the
integrating-factor formula normalized at `z₀`. -/
theorem travellingWave_eta_eq_integratingFactor {dEta kappa z₀ : ℝ} {S η : ℝ → ℝ}
    (hdEta : 0 < dEta) (hS : Continuous S) (hη_diff : Differentiable ℝ η)
    (hode : ∀ z : ℝ, dEta * deriv η z = η z * (kappa * S z - 1)) :
    ∀ z : ℝ, η z = η z₀ * Real.exp ((1 / dEta) * ∫ t in z₀..z, (kappa * S t - 1)) := by
  have hg_cont : Continuous (fun t ↦ kappa * S t - 1) :=
    (continuous_const.mul hS).sub continuous_const
  let I : ℝ → ℝ := fun y ↦ ∫ t in z₀..y, (kappa * S t - 1)
  let Φ : ℝ → ℝ := fun y ↦ η y * Real.exp (-(1 / dEta) * I y)
  have hd0 : dEta ≠ 0 := hdEta.ne'
  have hΦ_deriv : ∀ y : ℝ, HasDerivAt Φ 0 y := by
    intro y
    have hI : HasDerivAt I (kappa * S y - 1) y :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable z₀ y)
        hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
    have hE : HasDerivAt (fun u ↦ Real.exp (-(1 / dEta) * I u))
        (Real.exp (-(1 / dEta) * I y) * (-(1 / dEta) * (kappa * S y - 1))) y :=
      (hI.const_mul (-(1 / dEta))).exp
    have hmul := (hη_diff y).hasDerivAt.mul hE
    have hzero : deriv η y * Real.exp (-(1 / dEta) * I y) +
        η y * (Real.exp (-(1 / dEta) * I y) * (-(1 / dEta) * (kappa * S y - 1))) = 0 := by
      have hy := hode y
      have hderiv_eq : deriv η y = η y * (kappa * S y - 1) / dEta := by
        field_simp [hd0]
        linarith
      rw [hderiv_eq]
      field_simp [hd0]
      ring
    rwa [hzero] at hmul
  have hΦ_diff : Differentiable ℝ Φ := fun y ↦ (hΦ_deriv y).differentiableAt
  have hΦ_zero : ∀ y : ℝ, deriv Φ y = 0 := fun y ↦ (hΦ_deriv y).deriv
  intro z
  have hconst := is_const_of_deriv_eq_zero hΦ_diff hΦ_zero z z₀
  have hI0 : I z₀ = 0 := intervalIntegral.integral_same
  have hΦz0 : Φ z₀ = η z₀ := by
    dsimp only [Φ]
    rw [hI0, mul_zero, Real.exp_zero, mul_one]
  rw [hΦz0] at hconst
  dsimp only [Φ] at hconst
  have hexp_mul : Real.exp (-(1 / dEta) * I z) * Real.exp ((1 / dEta) * I z) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    η z = (η z * Real.exp (-(1 / dEta) * I z)) * Real.exp ((1 / dEta) * I z) := by
          rw [mul_assoc, hexp_mul, mul_one]
    _ = η z₀ * Real.exp ((1 / dEta) * I z) := by rw [hconst]

/-! ### Back-of-wave linearization exponent `α_S` -/

/-- Positivity of the unstable back-of-wave exponent `α_S` for positive `χ_ρ, D_ρ`. -/
theorem alphaS_pos {chiRho dRho : ℝ} (hchi : 0 < chiRho) (hdRho : 0 < dRho) :
    0 < alphaS chiRho dRho := by
  rw [alphaS_apply]
  let b : ℝ := (1 + chiRho / 2) / chiRho
  let c : ℝ := (1 + chiRho) / (chiRho * dRho)
  have hb : 0 < b := div_pos (by linarith) hchi
  have hc : 0 < c := div_pos (by linarith) (mul_pos hchi hdRho)
  have hsq : b < Real.sqrt (b ^ 2 + c) := by
    have hb_eq : b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb.le).symm
    conv_lhs => rw [hb_eq]
    exact Real.sqrt_lt_sqrt (sq_nonneg b) (lt_add_of_pos_right (b ^ 2) hc)
  have hdiff : b - Real.sqrt (b ^ 2 + c) < 0 := sub_lt_zero.2 hsq
  change 0 < -dRho * (b - Real.sqrt (b ^ 2 + c))
  exact mul_pos_of_neg_of_neg (neg_lt_zero.2 hdRho) hdiff

/-- Characteristic quadratic satisfied by `α_S`:
`(χ_ρ / D_ρ) α_S² + (2 + χ_ρ) α_S - (1 + χ_ρ) = 0`. -/
theorem alphaS_quadratic {chiRho dRho : ℝ} (hchi : 0 < chiRho) (hdRho : 0 < dRho) :
    chiRho / dRho * alphaS chiRho dRho ^ 2 + (2 + chiRho) * alphaS chiRho dRho -
      (1 + chiRho) = 0 := by
  rw [alphaS_apply]
  let b : ℝ := (1 + chiRho / 2) / chiRho
  let c : ℝ := (1 + chiRho) / (chiRho * dRho)
  have hrad_nonneg : 0 ≤ b ^ 2 + c := add_nonneg (sq_nonneg b)
    (div_nonneg (by linarith) (mul_nonneg hchi.le hdRho.le))
  have hsq : Real.sqrt (b ^ 2 + c) ^ 2 = b ^ 2 + c := Real.sq_sqrt hrad_nonneg
  change chiRho / dRho * (-dRho * (b - Real.sqrt (b ^ 2 + c))) ^ 2 +
    (2 + chiRho) * (-dRho * (b - Real.sqrt (b ^ 2 + c))) - (1 + chiRho) = 0
  have hchi0 : chiRho ≠ 0 := hchi.ne'
  have hdRho0 : dRho ≠ 0 := hdRho.ne'
  have hexpand :
      chiRho / dRho * (-dRho * (b - Real.sqrt (b ^ 2 + c))) ^ 2 +
        (2 + chiRho) * (-dRho * (b - Real.sqrt (b ^ 2 + c))) - (1 + chiRho) =
      chiRho * dRho * (Real.sqrt (b ^ 2 + c) ^ 2 - (b ^ 2 + c)) := by
    dsimp only [b, c]
    field_simp [hchi0, hdRho0]
    ring
  rw [hexpand, hsq, sub_self, mul_zero]

/-- Uniqueness of the positive root `α_S` of the back-of-wave characteristic quadratic. -/
theorem alphaS_unique_pos {chiRho dRho α : ℝ} (hchi : 0 < chiRho) (hdRho : 0 < dRho)
    (hα : 0 < α)
    (hq : chiRho / dRho * α ^ 2 + (2 + chiRho) * α - (1 + chiRho) = 0) :
    α = alphaS chiRho dRho := by
  have hq0 := alphaS_quadratic hchi hdRho
  have hα0_pos := alphaS_pos hchi hdRho
  have hdiff : (α - alphaS chiRho dRho) *
      (chiRho / dRho * (α + alphaS chiRho dRho) + (2 + chiRho)) = 0 := by
    calc
      (α - alphaS chiRho dRho) *
          (chiRho / dRho * (α + alphaS chiRho dRho) + (2 + chiRho))
          = (chiRho / dRho * α ^ 2 + (2 + chiRho) * α - (1 + chiRho)) -
              (chiRho / dRho * alphaS chiRho dRho ^ 2 +
                (2 + chiRho) * alphaS chiRho dRho - (1 + chiRho)) := by ring
      _ = 0 - 0 := by rw [hq, hq0]
      _ = 0 := sub_self 0
  have hpos_factor : 0 < chiRho / dRho * (α + alphaS chiRho dRho) + (2 + chiRho) :=
    add_pos (mul_pos (div_pos hchi hdRho) (add_pos hα hα0_pos)) (by linarith)
  rcases mul_eq_zero.1 hdiff with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h hpos_factor.ne'

/-- Exponential eigenmode `δρ(z) = δ₀ exp((α_S / D_ρ) z)`,
`δS(z) = α_S δ₀ exp((α_S / D_ρ) z)` solves the linearized travelling-wave ODE around `(1, 1)`. -/
theorem alphaS_linearized_eigenvector {chiRho dRho δ₀ : ℝ}
    (hchi : 0 < chiRho) (hdRho : 0 < dRho) :
    let lam := alphaS chiRho dRho / dRho
    let δρ : ℝ → ℝ := fun z ↦ δ₀ * Real.exp (lam * z)
    let δS : ℝ → ℝ := fun z ↦ alphaS chiRho dRho * δ₀ * Real.exp (lam * z)
    ∀ z : ℝ,
      dRho * deriv δρ z = δS z ∧
        chiRho * deriv δS z = (1 + chiRho) * δρ z - (2 + chiRho) * δS z := by
  intro lam δρ δS z
  have hlin : HasDerivAt (fun t : ℝ ↦ lam * t) lam z := by
    simpa using (hasDerivAt_id z).const_mul lam
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (lam * t)) (Real.exp (lam * z) * lam) z :=
    (Real.hasDerivAt_exp (lam * z)).comp z hlin
  have hδρ : deriv δρ z = δ₀ * (Real.exp (lam * z) * lam) := (hexp.const_mul δ₀).deriv
  have hδS : deriv δS z = (alphaS chiRho dRho * δ₀) * (Real.exp (lam * z) * lam) :=
    (hexp.const_mul (alphaS chiRho dRho * δ₀)).deriv
  have hdRho0 : dRho ≠ 0 := hdRho.ne'
  have hquad := alphaS_quadratic hchi hdRho
  refine ⟨?_, ?_⟩
  · rw [hδρ]
    dsimp only [δS, lam]
    field_simp [hdRho0]
  · rw [hδS]
    dsimp only [δρ, δS, lam]
    have hcoeff : chiRho * (alphaS chiRho dRho * (alphaS chiRho dRho / dRho)) =
        (1 + chiRho) - (2 + chiRho) * alphaS chiRho dRho := by
      have hq' : chiRho / dRho * alphaS chiRho dRho ^ 2 =
          (1 + chiRho) - (2 + chiRho) * alphaS chiRho dRho := by linarith
      calc
        chiRho * (alphaS chiRho dRho * (alphaS chiRho dRho / dRho))
            = chiRho / dRho * alphaS chiRho dRho ^ 2 := by ring
        _ = (1 + chiRho) - (2 + chiRho) * alphaS chiRho dRho := hq'
    calc
      chiRho * (alphaS chiRho dRho * δ₀ * (Real.exp (alphaS chiRho dRho / dRho * z) *
          (alphaS chiRho dRho / dRho)))
          = (chiRho * (alphaS chiRho dRho * (alphaS chiRho dRho / dRho))) *
              (δ₀ * Real.exp (alphaS chiRho dRho / dRho * z)) := by ring
      _ = ((1 + chiRho) - (2 + chiRho) * alphaS chiRho dRho) *
            (δ₀ * Real.exp (alphaS chiRho dRho / dRho * z)) := by rw [hcoeff]
      _ = (1 + chiRho) * (δ₀ * Real.exp (alphaS chiRho dRho / dRho * z)) -
            (2 + chiRho) * (alphaS chiRho dRho * δ₀ *
              Real.exp (alphaS chiRho dRho / dRho * z)) := by ring

/-! ### Explicit non-constant logistic travelling-wave witnesses -/

private def logisticS (z : ℝ) : ℝ := (Real.exp z + 1)⁻¹

private def logisticRho (z : ℝ) : ℝ := logisticS z ^ 2

private def logisticEta (z : ℝ) : ℝ := Real.exp z / (Real.exp z + 1) ^ 2

private lemma logisticS_pos (z : ℝ) : 0 < logisticS z :=
  inv_pos.2 (by positivity)

private lemma logisticS_lt_one (z : ℝ) : logisticS z < 1 :=
  inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos z])

private lemma logisticRho_pos (z : ℝ) : 0 < logisticRho z :=
  sq_pos_of_pos (logisticS_pos z)

private lemma logisticEta_pos (z : ℝ) : 0 < logisticEta z :=
  div_pos (Real.exp_pos z) (by positivity)

private lemma logisticEta_eq (z : ℝ) :
    logisticEta z = logisticS z * (1 - logisticS z) := by
  rw [logisticEta, logisticS]
  have h : Real.exp z + 1 ≠ 0 := by positivity
  field_simp [h]
  ring

private lemma one_sub_logisticS (z : ℝ) :
    (1 + Real.exp (-z))⁻¹ = 1 - logisticS z := by
  rw [logisticS, Real.exp_neg]
  have h1 : Real.exp z ≠ 0 := (Real.exp_pos z).ne'
  have h2 : Real.exp z + 1 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

private lemma hasDerivAt_logisticS (z : ℝ) :
    HasDerivAt logisticS (-logisticS z * (1 - logisticS z)) z := by
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp u + 1) (Real.exp z) z :=
    (Real.hasDerivAt_exp z).add_const 1
  refine (hexp.inv (by positivity)).congr_deriv ?_
  rw [logisticS]
  have h : Real.exp z + 1 ≠ 0 := by positivity
  field_simp [h]
  ring

private lemma hasDerivAt_logisticRho (z : ℝ) :
    HasDerivAt logisticRho (2 * (logisticRho z * (logisticS z - 1))) z := by
  refine ((hasDerivAt_logisticS z).pow 2).congr_deriv ?_
  rw [logisticRho]
  ring

private lemma hasDerivAt_logisticEta (z : ℝ) :
    HasDerivAt logisticEta (logisticEta z * (2 * logisticS z - 1)) z := by
  have hfun : logisticEta = fun u ↦ logisticS u * (1 - logisticS u) :=
    funext logisticEta_eq
  rw [hfun]
  have hs := hasDerivAt_logisticS z
  refine (hs.mul (hs.const_sub 1)).congr_deriv ?_
  dsimp only
  ring

private lemma logisticS_contDiff : ContDiff ℝ 2 logisticS :=
  (Real.contDiff_exp.add contDiff_const).inv (fun z ↦ by positivity)

private lemma logisticRho_contDiff : ContDiff ℝ 2 logisticRho :=
  logisticS_contDiff.pow 2

private lemma logisticEta_contDiff : ContDiff ℝ 2 logisticEta := by
  have hfun : logisticEta = fun z ↦ logisticS z * (1 - logisticS z) :=
    funext logisticEta_eq
  rw [hfun]
  exact logisticS_contDiff.mul (contDiff_const.sub logisticS_contDiff)

private lemma logisticS_strictAnti : StrictAnti logisticS := fun _ _ hxy ↦
  inv_strictAnti₀ (by positivity) (by linarith [Real.exp_strictMono hxy])

private lemma logisticRho_strictAnti : StrictAnti logisticRho := fun _ _ hxy ↦
  pow_lt_pow_left₀ (logisticS_strictAnti hxy) (logisticS_pos _).le (by norm_num)

private lemma logisticS_tendsto_atBot : Tendsto logisticS atBot (𝓝 1) := by
  have h := (Real.tendsto_exp_atBot.add_const (1 : ℝ)).inv₀ (by norm_num)
  rw [show ((0 : ℝ) + 1)⁻¹ = 1 by norm_num] at h
  exact h

private lemma logisticS_tendsto_atTop : Tendsto logisticS atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.atTop_add tendsto_const_nhds)

private lemma logisticTW_ode_aux :
    TravellingWaveODE 1 (1 / 2) 1 2 logisticRho logisticEta logisticS := by
  rw [travellingWaveODE_iff]
  intro z
  refine ⟨?_, ?_, ?_⟩
  · rw [(hasDerivAt_logisticRho z).deriv]
    ring
  · rw [one_mul, (hasDerivAt_logisticEta z).deriv]
  · rw [one_mul, (hasDerivAt_logisticS z).deriv, logisticRho]
    ring

private lemma deriv_sub_const_comp {f : ℝ → ℝ} (hf : Differentiable ℝ f) (y t : ℝ) :
    deriv (fun u ↦ f (u - t)) y = deriv f (y - t) := by
  have h := ((hf (y - t)).hasDerivAt.comp y ((hasDerivAt_id y).sub_const t)).deriv
  rw [mul_one] at h
  exact h

private lemma travellingWaveODE_to_nondimChemoPDE {chiRho dRho dEta kappa : ℝ}
    {ρ η S : ℝ → ℝ} (hchi : chiRho ≠ 0) (hρ : Differentiable ℝ ρ)
    (hη : Differentiable ℝ η) (hS : Differentiable ℝ S)
    (hode : TravellingWaveODE chiRho dRho dEta kappa ρ η S) :
    NondimChemoPDE chiRho dRho dEta kappa
      (fun x t ↦ ρ (x - t)) (fun x t ↦ η (x - t)) (fun x t ↦ S (x - t)) := by
  rw [travellingWaveODE_iff] at hode
  rw [nondimChemoPDE_iff, chemoTransportPDE_iff, chemoTransportPDE_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x t
    rw [deriv_const_sub_comp ρ x t]
    have hflux :
        (fun y ↦ dRho * deriv (fun u ↦ ρ (u - t)) y - 1 * S (y - t) * ρ (y - t)) =
          fun y ↦ -ρ (y - t) := by
      funext y
      rw [deriv_sub_const_comp hρ y t]
      linarith [(hode (y - t)).1]
    rw [hflux]
    have hd := ((hρ (x - t)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const t)).neg.deriv
    rw [mul_one] at hd
    change deriv (fun y ↦ -ρ (y - t)) x = -deriv ρ (x - t) at hd
    exact hd.symm
  · intro x t
    rw [deriv_const_sub_comp η x t]
    have hflux :
        (fun y ↦ dEta * deriv (fun u ↦ η (u - t)) y - kappa * S (y - t) * η (y - t)) =
          fun y ↦ -η (y - t) := by
      funext y
      rw [deriv_sub_const_comp hη y t]
      linarith [(hode (y - t)).2.1]
    rw [hflux]
    have hd := ((hη (x - t)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const t)).neg.deriv
    rw [mul_one] at hd
    change deriv (fun y ↦ -η (y - t)) x = -deriv η (x - t) at hd
    exact hd.symm
  · intro x t
    rw [deriv_const_sub_comp S x t]
    have hflux : (fun y ↦ deriv (fun u ↦ S (u - t)) y + S (y - t) ^ 2 / chiRho) =
        fun y ↦ (1 + chiRho) / chiRho * ρ (y - t) - S (y - t) := by
      funext y
      rw [deriv_sub_const_comp hS y t]
      have h3 := (hode (y - t)).2.2
      field_simp [hchi]
      linarith
    rw [hflux, deriv_sub_const_comp hρ x t]
    have hdρ := ((hρ (x - t)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const t)).const_mul
      ((1 + chiRho) / chiRho)
    have hdS := (hS (x - t)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const t)
    have hd := (hdρ.sub hdS).deriv
    rw [mul_one, mul_one] at hd
    change deriv (fun y ↦ (1 + chiRho) / chiRho * ρ (y - t) - S (y - t)) x =
      (1 + chiRho) / chiRho * deriv ρ (x - t) - deriv S (x - t) at hd
    rw [hd]
    ring

/-- Explicit positive non-constant logistic travelling-wave witness for `TravellingWaveODE`
and `ConservativeTWSystem` at `(χ_ρ, D_ρ, D_η, κ) = (1, 1/2, 1, 2)`. -/
theorem logisticTW_travellingWaveODE :
    let S : ℝ → ℝ := fun z ↦ (Real.exp z + 1)⁻¹
    let ρ : ℝ → ℝ := fun z ↦ S z ^ 2
    let η : ℝ → ℝ := fun z ↦ Real.exp z / (Real.exp z + 1) ^ 2
    (∀ z : ℝ, 0 < ρ z ∧ 0 < η z ∧ 0 < S z) ∧
      ContDiff ℝ 2 ρ ∧ ContDiff ℝ 2 η ∧ ContDiff ℝ 2 S ∧
      StrictAnti S ∧ StrictAnti ρ ∧ η 1 < η 0 ∧
      TravellingWaveODE 1 (1 / 2) 1 2 ρ η S ∧
      ConservativeTWSystem 1 (1 / 2) 1 2 ρ η S ∧
      Tendsto ρ atBot (𝓝 1) ∧ Tendsto ρ atTop (𝓝 0) ∧
      Tendsto η atBot (𝓝 0) ∧ Tendsto η atTop (𝓝 0) ∧
      Tendsto S atBot (𝓝 1) ∧ Tendsto S atTop (𝓝 0) := by
  intro S ρ η
  have hη_fun : logisticEta = fun z ↦ logisticS z * (1 - logisticS z) :=
    funext logisticEta_eq
  refine ⟨fun z ↦ ⟨logisticRho_pos z, logisticEta_pos z, logisticS_pos z⟩,
    logisticRho_contDiff, logisticEta_contDiff, logisticS_contDiff,
    logisticS_strictAnti, logisticRho_strictAnti, ?_, logisticTW_ode_aux,
    travellingWaveODE_to_conservativeTWSystem one_ne_zero logisticTW_ode_aux,
    ?_, ?_, ?_, ?_, logisticS_tendsto_atBot, logisticS_tendsto_atTop⟩
  · have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 zero_lt_one
    change logisticEta 1 < logisticEta 0
    rw [logisticEta, logisticEta, Real.exp_zero,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos (sub_pos.2 he)]
  · change Tendsto (fun z ↦ logisticS z ^ 2) atBot (𝓝 1)
    rw [show (1 : ℝ) = 1 ^ 2 by norm_num]
    exact logisticS_tendsto_atBot.pow 2
  · change Tendsto (fun z ↦ logisticS z ^ 2) atTop (𝓝 0)
    rw [show (0 : ℝ) = 0 ^ 2 by norm_num]
    exact logisticS_tendsto_atTop.pow 2
  · change Tendsto logisticEta atBot (𝓝 0)
    rw [hη_fun, show (0 : ℝ) = 1 * (1 - 1) by norm_num]
    exact logisticS_tendsto_atBot.mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub logisticS_tendsto_atBot)
  · change Tendsto logisticEta atTop (𝓝 0)
    rw [hη_fun, show (0 : ℝ) = 0 * (1 - 0) by norm_num]
    exact logisticS_tendsto_atTop.mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub logisticS_tendsto_atTop)

/-- Explicit positive non-constant logistic travelling-wave witness for `NondimChemoPDE` at
`(χ_ρ, D_ρ, D_η, κ) = (1, 1/2, 1, 2)`. -/
theorem logisticTW_nondimChemoPDE :
    let S : ℝ → ℝ := fun z ↦ (Real.exp z + 1)⁻¹
    let ρ : ℝ → ℝ := fun z ↦ S z ^ 2
    let η : ℝ → ℝ := fun z ↦ Real.exp z / (Real.exp z + 1) ^ 2
    NondimChemoPDE 1 (1 / 2) 1 2
      (fun x t ↦ ρ (x - t)) (fun x t ↦ η (x - t)) (fun x t ↦ S (x - t)) := by
  intro S ρ η
  exact travellingWaveODE_to_nondimChemoPDE one_ne_zero
    (logisticRho_contDiff.differentiable (by simp))
    (logisticEta_contDiff.differentiable (by simp))
    (logisticS_contDiff.differentiable (by simp))
    logisticTW_ode_aux

/-- Explicit positive non-constant dimensional logistic travelling-wave witness for
`ChemoAttractantPDE`, `BurgersSignalPDE`, and `ChemoTransportPDE` via `coleHopfSignal`. -/
theorem logisticTW_dimensionalPDE :
    let a : ℝ → ℝ → ℝ := fun x t ↦ (1 + Real.exp (-(x - t)))⁻¹
    let S : ℝ → ℝ := fun z ↦ (Real.exp z + 1)⁻¹
    let ρ : ℝ → ℝ → ℝ := fun x t ↦ S (x - t) ^ 2
    let η : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (x - t) / (Real.exp (x - t) + 1) ^ 2
    waveSpeed 1 2 1 1 = 1 ∧
      (∀ x t : ℝ, 0 < a x t ∧ 0 < ρ x t ∧ 0 < η x t) ∧
      ContDiff ℝ 2 (Function.uncurry a) ∧
      (∀ x t : ℝ, coleHopfSignal a x t = S (x - t)) ∧
      ChemoAttractantPDE 1 2 a ρ ∧
      BurgersSignalPDE 1 2 (coleHopfSignal a) ρ ∧
      ChemoTransportPDE (1 / 2) 1 ρ (coleHopfSignal a) ∧
      ChemoTransportPDE 1 2 η (coleHopfSignal a) ∧
      a 0 0 < a 1 0 := by
  intro a S ρ η
  have ha_eq : ∀ x t : ℝ, a x t = 1 - logisticS (x - t) :=
    fun x t ↦ one_sub_logisticS (x - t)
  have ha_dx : ∀ x t : ℝ, HasDerivAt (fun u ↦ a u t) (logisticEta (x - t)) x := by
    intro x t
    have hfun : (fun u ↦ a u t) = fun u ↦ 1 - logisticS (u - t) := funext fun u ↦ ha_eq u t
    rw [hfun]
    have hd := ((hasDerivAt_logisticS (x - t)).comp x ((hasDerivAt_id x).sub_const t)).const_sub 1
    refine hd.congr_deriv ?_
    rw [logisticEta_eq]
    ring
  have hcole : ∀ x t : ℝ, coleHopfSignal a x t = S (x - t) := by
    intro x t
    rw [coleHopfSignal_apply, (ha_dx x t).deriv, logisticEta_eq, ha_eq x t]
    have hne : 1 - logisticS (x - t) ≠ 0 := sub_ne_zero.2 (logisticS_lt_one (x - t)).ne'
    exact mul_div_cancel_right₀ _ hne
  have ha_c2 : ContDiff ℝ 2 (Function.uncurry a) := by
    have hfun : Function.uncurry a = fun p : ℝ × ℝ ↦ 1 - logisticS (p.1 - p.2) := by
      funext p
      exact ha_eq p.1 p.2
    rw [hfun]
    exact contDiff_const.sub (logisticS_contDiff.comp (contDiff_fst.sub contDiff_snd))
  have hpde_a : ChemoAttractantPDE 1 2 a ρ := by
    rw [chemoAttractantPDE_iff]
    intro x t
    have hfun_t : (fun s ↦ a x s) = fun s ↦ 1 - logisticS (x - s) := funext fun s ↦ ha_eq x s
    have hdt : HasDerivAt (fun s ↦ a x s) (-logisticEta (x - t)) t := by
      rw [hfun_t]
      have hd :=
        ((hasDerivAt_logisticS (x - t)).comp t ((hasDerivAt_id t).const_sub x)).const_sub 1
      refine hd.congr_deriv ?_
      rw [logisticEta_eq]
      ring
    have hfun_x : (fun y ↦ deriv (fun u ↦ a u t) y) = fun y ↦ logisticEta (y - t) :=
      funext fun y ↦ (ha_dx y t).deriv
    have hdxx :
        deriv (fun y ↦ deriv (fun u ↦ a u t) y) x =
          logisticEta (x - t) * (2 * logisticS (x - t) - 1) := by
      rw [hfun_x]
      have h1 := ((hasDerivAt_logisticEta (x - t)).comp x ((hasDerivAt_id x).sub_const t)).deriv
      rw [mul_one] at h1
      exact h1
    rw [hdt.deriv, hdxx, ha_eq x t, logisticEta_eq]
    change -(logisticS (x - t) * (1 - logisticS (x - t))) =
      1 * (logisticS (x - t) * (1 - logisticS (x - t)) * (2 * logisticS (x - t) - 1)) -
        2 * (1 - logisticS (x - t)) * logisticS (x - t) ^ 2
    ring
  have hburg : BurgersSignalPDE 1 2 (coleHopfSignal a) ρ :=
    coleHopf_chemoAttractant_to_burgers hpde_a (fun x t ↦ inv_pos.2 (by positivity)) ha_c2
      (fun t ↦ (logisticRho_contDiff.differentiable (by simp)).comp
        (differentiable_id.sub_const t))
  have hnd := logisticTW_nondimChemoPDE
  rw [nondimChemoPDE_iff] at hnd
  have hcole_fun : coleHopfSignal a = fun x t ↦ S (x - t) := funext₂ hcole
  refine ⟨?_, fun x t ↦ ⟨inv_pos.2 (by positivity), logisticRho_pos _, logisticEta_pos _⟩,
    ha_c2, hcole, hpde_a, hburg, ?_, ?_, ?_⟩
  · rw [waveSpeed_apply]
    norm_num
  · rw [hcole_fun]
    exact hnd.1
  · rw [hcole_fun]
    exact hnd.2.1
  · dsimp only [a]
    simp only [sub_zero, neg_zero, Real.exp_zero]
    have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    exact inv_strictAnti₀ (by positivity) (by linarith)

/-- Explicit positive non-constant logistic witness for the exact boundary-layer system
`InnerSharpODE` at `(χ_ρ, ε) = (1, 1 / √2)`. -/
theorem logisticTW_innerSharpODE :
    let S : ℝ → ℝ := fun z ↦ (Real.exp z + 1)⁻¹
    let ρ_in : ℝ → ℝ := fun u ↦ S (u / 2) ^ 2
    let Y_in : ℝ → ℝ := fun u ↦ Real.exp (u / 2) / (Real.exp (u / 2) + 1)
    innerWidthScale 1 ((1 / Real.sqrt 2) ^ 2) = 1 / 2 ∧
      (∀ u : ℝ, 0 < ρ_in u ∧ 0 < Y_in u) ∧
      Differentiable ℝ ρ_in ∧ Differentiable ℝ Y_in ∧
      StrictAnti ρ_in ∧ StrictMono Y_in ∧
      InnerSharpODE 1 (1 / Real.sqrt 2) ρ_in Y_in ∧
      Tendsto ρ_in atBot (𝓝 1) ∧ Tendsto Y_in atBot (𝓝 0) ∧
      Tendsto ρ_in atTop (𝓝 0) ∧ Tendsto Y_in atTop (𝓝 1) := by
  intro S ρ_in Y_in
  have hY_eq : ∀ u : ℝ, Y_in u = 1 - logisticS (u / 2) := by
    intro u
    dsimp only [Y_in]
    rw [logisticS]
    have h : Real.exp (u / 2) + 1 ≠ 0 := by positivity
    field_simp [h]
    ring
  have hY_fun : Y_in = fun u ↦ 1 - logisticS (u / 2) := funext hY_eq
  have hdiv_bot : Tendsto (fun u : ℝ ↦ u / 2) atBot atBot := by
    simpa [div_eq_mul_inv] using Filter.tendsto_id.atBot_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
  have hdiv_top : Tendsto (fun u : ℝ ↦ u / 2) atTop atTop := by
    simpa [div_eq_mul_inv] using Filter.tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
  have hS_bot : Tendsto (fun u : ℝ ↦ logisticS (u / 2)) atBot (𝓝 1) :=
    logisticS_tendsto_atBot.comp hdiv_bot
  have hS_top : Tendsto (fun u : ℝ ↦ logisticS (u / 2)) atTop (𝓝 0) :=
    logisticS_tendsto_atTop.comp hdiv_top
  refine ⟨?_, fun u ↦ ⟨logisticRho_pos (u / 2), div_pos (Real.exp_pos _) (by positivity)⟩,
    (logisticRho_contDiff.differentiable (by simp)).comp (differentiable_id.div_const 2),
    ?_, logisticRho_strictAnti.comp_strictMono (fun _ _ h ↦ by linarith), ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [innerWidthScale_apply]
    have hsq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [hsq, show (1 : ℝ) / (1 + 1) * (1 / 2) = (1 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · rw [hY_fun]
    exact (differentiable_const 1).sub
      ((logisticS_contDiff.differentiable (by simp)).comp (differentiable_id.div_const 2))
  · intro a b hab
    rw [hY_eq a, hY_eq b]
    have hlt := logisticS_strictAnti (show a / 2 < b / 2 by linarith)
    linarith
  · rw [innerSharpODE_iff]
    intro u
    have hsqrt2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have heps : (1 / Real.sqrt 2 : ℝ) * Real.sqrt ((1 + 1) / 1) = 1 := by
      rw [show (1 + 1 : ℝ) / 1 = 2 by norm_num, one_div_mul_cancel hsqrt2]
    have hdρ : HasDerivAt ρ_in (-ρ_in u * Y_in u) u := by
      have h1 := (hasDerivAt_logisticRho (u / 2)).comp u ((hasDerivAt_id u).div_const 2)
      refine h1.congr_deriv ?_
      rw [hY_eq u]
      change 2 * (logisticS (u / 2) ^ 2 * (logisticS (u / 2) - 1)) * (1 / 2) =
        -(logisticS (u / 2) ^ 2) * (1 - logisticS (u / 2))
      ring
    have hdY : HasDerivAt Y_in (1 / 2 * logisticS (u / 2) * Y_in u) u := by
      rw [hY_fun]
      have h1 :=
        ((hasDerivAt_logisticS (u / 2)).comp u ((hasDerivAt_id u).div_const 2)).const_sub 1
      refine h1.congr_deriv ?_
      rw [← hY_fun, hY_eq u]
      ring
    refine ⟨hdρ.deriv, ?_⟩
    rw [hdY.deriv, heps, hY_eq u]
    change (1 + 1) * (1 / 2 * logisticS (u / 2) * (1 - logisticS (u / 2))) =
      -(1 + 1) * (logisticS (u / 2) ^ 2 - 1 + 1 * (1 - logisticS (u / 2))) -
        1 * (1 - logisticS (u / 2)) * (1 - 1 * (1 - logisticS (u / 2)))
    ring
  · change Tendsto (fun u ↦ logisticS (u / 2) ^ 2) atBot (𝓝 1)
    rw [show (1 : ℝ) = 1 ^ 2 by norm_num]
    exact hS_bot.pow 2
  · rw [hY_fun, show (0 : ℝ) = 1 - 1 by norm_num]
    exact (tendsto_const_nhds (x := (1 : ℝ))).sub hS_bot
  · change Tendsto (fun u ↦ logisticS (u / 2) ^ 2) atTop (𝓝 0)
    rw [show (0 : ℝ) = 0 ^ 2 by norm_num]
    exact hS_top.pow 2
  · rw [hY_fun]
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hS_top
    rw [sub_zero] at h
    exact h

end Papers.arxiv_2606_17891
