module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nangao Zhang, "Stability threshold of the
   Poiseuille flow in 2D Navier-Stokes Boussinesq equations", arXiv:2610.07598,
   https://arxiv.org/abs/2610.07598. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.07598/README.md.
-/

public import Papers.arxiv_2610_07598.Functionals

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Horizontal Fourier Mode Calculus and Derivation of Systems `(zero)` and `(4.1)` from `(1.3)`

Horizontal Fourier differentiation, Leibniz differentiation under the horizontal Haar integral on
`Torus2Pi`, horizontal Fourier convolution for the planar advection operator
`advect2D (gradPerp φ) f`, and complete derivation of the zero-mode system `\eqref{zero}` and the
single nonzero-mode evolution `\eqref{4.1}` (`IsSingleModeEvolution`) from classical solutions
`IsPoiseuilleNSBSolution` of the 2D Navier-Stokes Boussinesq perturbation system `\eqref{1.3}` in
Nangao Zhang, *Stability threshold of the Poiseuille flow in 2D Navier-Stokes Boussinesq equations*
(`arXiv:2610.07598`, `arXiv:2610.07598v1`), under standard Lean axioms.

## Main declarations

* `SmoothPeriodicField.xMode_dxFun`, `SmoothPeriodicField.zeroModeReal_dxFun`,
  `SmoothPeriodicField.xMode_dxxFun`, `SmoothPeriodicField.zeroModeReal_dxxFun`: horizontal Fourier
  multiplier identities `(∂_x f)_k = ik f_k` and `(∂_{xx} f)_k = -k² f_k`.
* `SmoothPeriodicField.deriv_t_xMode`, `SmoothPeriodicField.deriv_t_zeroModeReal`,
  `SmoothPeriodicField.dyFun_xMode`, `SmoothPeriodicField.dyyFun_xMode`,
  `SmoothPeriodicField.dyFun_zeroModeReal`, `SmoothPeriodicField.dyyFun_zeroModeReal`,
  `SmoothPeriodicField.dt_dy_xMode`, `SmoothPeriodicField.dt_dy_zeroModeReal`: differentiation
  under the horizontal Fourier integral and spatiotemporal partial commutation.
* `xMode_advect2D_gradPerp`, `differentiable_modeAdvect`: Fourier convolution identity
  `(∇^⊥ φ · ∇f)_k = modeAdvect (xMode φ) (xMode f) k` and vertical differentiability.
* `VerticalDomain.uniqueDiffOn_domainSet`: unique differentiability on `ℝ`, `[0, ∞)`, and
  `[-1, 1]`.
* `IsPoiseuilleNSBSolution.u01_eq`, `IsPoiseuilleNSBSolution.ω0_eq`,
  `IsPoiseuilleNSBSolution.θ0_eq`, `IsPoiseuilleNSBSolution.reg_ω0`,
  `IsPoiseuilleNSBSolution.reg_θ0`, `IsPoiseuilleNSBSolution.isSingleModeEvolution`: derivation of
  the zero-mode PDEs `\eqref{zero}` and nonzero-mode system `\eqref{4.1}` from `\eqref{1.3}`.

## Source correspondence

Corresponds to `arXiv:2610.07598` (`arXiv:2610.07598v1`):
* Section 1, `\eqref{1.3}`.
* Section 3, `\eqref{zero}`.
* Section 4, `\eqref{4.1}`.
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Complex Filter
open scoped Topology

/-- Fact instance witnessing `0 < 2 * Real.pi` for `fourierCoeff` and `haarAddCircle`. -/
local instance instFactTwoPiPosFourierModes : Fact (0 < 2 * Real.pi) :=
  ⟨by positivity⟩

/-! ### Internal `C^n` Spatiotemporal Lift Calculus on `(-1/2, ∞) × ℝ × ℝ` -/

private abbrev timeOpenSet : Set (ℝ × ℝ × ℝ) :=
  {p | -1 / 2 < p.1}

private theorem isOpen_timeOpenSet : IsOpen timeOpenSet :=
  isOpen_lt continuous_const continuous_fst

private theorem isOpen_gt_neg_half : IsOpen {s : ℝ | -1 / 2 < s} :=
  isOpen_Ioi

private noncomputable abbrev liftField (f : ℝ → Torus2Pi → ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  f p.1 (p.2.1 : Torus2Pi) p.2.2

private def SmoothOrder (n : ℕ) (f : ℝ → Torus2Pi → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ n (liftField f) timeOpenSet

private theorem smoothOrder_three_of_smoothPeriodicField {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothPeriodicField f) : SmoothOrder 3 f := by
  rw [smoothPeriodicField_def] at hf
  exact hf

private theorem SmoothOrder.of_le {m n : ℕ} {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothOrder n f) (hmn : m ≤ n) : SmoothOrder m f :=
  ContDiffOn.of_le hf (by exact_mod_cast hmn)

private theorem SmoothOrder.contDiffAt {n : ℕ} {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothOrder n f) {p : ℝ × ℝ × ℝ} (hp : -1 / 2 < p.1) :
    ContDiffAt ℝ n (liftField f) p :=
  ContDiffOn.contDiffAt hf (isOpen_timeOpenSet.mem_nhds hp)

private theorem SmoothOrder.differentiableAt {n : ℕ} {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothOrder (n + 1) f) {p : ℝ × ℝ × ℝ} (hp : -1 / 2 < p.1) :
    DifferentiableAt ℝ (liftField f) p :=
  (hf.contDiffAt hp).differentiableAt (by simp)

private theorem continuous_on_torus_of_continuous_coe {E : Type*} [TopologicalSpace E]
    {g : Torus2Pi → E} (hg : Continuous fun s : ℝ ↦ g (s : Torus2Pi)) :
    Continuous g :=
  (QuotientAddGroup.isOpenMap_coe.isQuotientMap continuous_quotient_mk'
    QuotientAddGroup.mk_surjective).continuous_iff.mpr hg

private theorem SmoothOrder.continuous_x {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothOrder 0 f) {t : ℝ} (ht : -1 / 2 < t) (y : ℝ) :
    Continuous (fun x : Torus2Pi ↦ f t x y) := by
  refine continuous_on_torus_of_continuous_coe ?_
  have hmap : Continuous (fun s : ℝ ↦ (t, (s, y))) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  exact hf.continuousOn.comp_continuous hmap fun _ ↦ ht

private theorem continuous_memLp_two_haar {g : Torus2Pi → ℂ} (hg : Continuous g) :
    MemLp g 2 AddCircle.haarAddCircle := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun x ↦ hC x (mem_univ x))

private theorem continuous_integrable_haar {E : Type*} [NormedAddCommGroup E]
    {g : Torus2Pi → E} (hg : Continuous g) :
    Integrable g AddCircle.haarAddCircle :=
  hg.integrable_of_hasCompactSupport (.of_compactSpace _)

private noncomputable def dtField (f : ℝ → Torus2Pi → ℝ → ℝ) (t : ℝ) (x : Torus2Pi) (y : ℝ) : ℝ :=
  deriv (fun τ ↦ f τ x y) t

private noncomputable def dxField (f : ℝ → Torus2Pi → ℝ → ℝ) (t : ℝ) (x : Torus2Pi) (y : ℝ) : ℝ :=
  dxFun (fun x' ↦ f t x' y) x

private noncomputable def dyField (f : ℝ → Torus2Pi → ℝ → ℝ) (t : ℝ) (x : Torus2Pi) (y : ℝ) : ℝ :=
  dyFun (fun z ↦ f t x z) y

private theorem dxField_dxField_eq (f : ℝ → Torus2Pi → ℝ → ℝ) (t : ℝ) :
    dxField (dxField f) t = fun x y' ↦ dxxFun (fun x' ↦ f t x' y') x := by
  ext x y'
  simp [dxField, dxxFun_apply]

private theorem dyField_dyField_eq (f : ℝ → Torus2Pi → ℝ → ℝ) (t : ℝ) :
    dyField (dyField f) t = fun x y' ↦ dyyFun (fun z ↦ f t x z) y' := by
  ext x y'
  simp [dyField]

private theorem SmoothOrder.hasDerivAt_t {n : ℕ} {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothOrder (n + 1) f) {t : ℝ} (ht : -1 / 2 < t) (x : Torus2Pi) (y : ℝ) :
    HasDerivAt (fun τ ↦ f τ x y) (dtField f t x y) t := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hcurve : HasDerivAt (fun τ : ℝ ↦ (τ, (s, y))) (1, (0, 0)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (s, y))
  have hd : HasDerivAt (fun τ ↦ f τ (s : Torus2Pi) y)
      (fderiv ℝ (liftField f) (t, (s, y)) (1, (0, 0))) t :=
    (hf.differentiableAt ht).hasFDerivAt.comp_hasDerivAt t hcurve
  simpa [dtField, Function.comp_def, hd.deriv] using hd

private theorem SmoothOrder.lift_dtField_eq {n : ℕ} {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothOrder (n + 1) f) {p : ℝ × ℝ × ℝ} (hp : -1 / 2 < p.1) :
    liftField (dtField f) p = fderiv ℝ (liftField f) p (1, (0, 0)) := by
  have hcurve : HasDerivAt (fun τ : ℝ ↦ (τ, p.2)) (1, (0, 0)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact ((hf.differentiableAt hp).hasFDerivAt.comp_hasDerivAt p.1 hcurve).deriv

private theorem SmoothOrder.hasDerivAt_x_coe {n : ℕ} {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothOrder (n + 1) f) {t : ℝ} (ht : -1 / 2 < t) (s y : ℝ) :
    HasDerivAt (fun s' : ℝ ↦ f t (s' : Torus2Pi) y) (dxField f t (s : Torus2Pi) y) s := by
  have hcurve0 : HasDerivAt (fun r : ℝ ↦ (t, (s + r, y))) (0, (1, 0)) (0 : ℝ) :=
    (hasDerivAt_const (0 : ℝ) t).prodMk
      (((hasDerivAt_id (0 : ℝ)).const_add s).prodMk (hasDerivAt_const (0 : ℝ) y))
  have hp0 : -1 / 2 < (t, (s + (0 : ℝ), y)).1 := ht
  have hd0 := (hf.differentiableAt hp0).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcurve0
  dsimp only [Function.comp_def] at hd0
  have hfn0 : (fun r : ℝ ↦ liftField f (t, (s + r, y))) =
      fun r : ℝ ↦ f t ((s : Torus2Pi) + (r : Torus2Pi)) y := by
    ext r
    simp [liftField]
  rw [hfn0, add_zero] at hd0
  have hdx : dxField f t (s : Torus2Pi) y = fderiv ℝ (liftField f) (t, (s, y)) (0, (1, 0)) := by
    rw [dxField, dxFun_apply, hd0.deriv]
  have hcurve : HasDerivAt (fun s' : ℝ ↦ (t, (s', y))) (0, (1, 0)) s :=
    (hasDerivAt_const s t).prodMk ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
  have hd := (hf.differentiableAt ht).hasFDerivAt.comp_hasDerivAt s hcurve
  simpa [liftField, Function.comp_def, hdx] using hd

private theorem SmoothOrder.lift_dxField_eq {n : ℕ} {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothOrder (n + 1) f) {p : ℝ × ℝ × ℝ} (hp : -1 / 2 < p.1) :
    liftField (dxField f) p = fderiv ℝ (liftField f) p (0, (1, 0)) := by
  have hcurve : HasDerivAt (fun s' : ℝ ↦ (p.1, (s', p.2.2))) (0, (1, 0)) p.2.1 :=
    (hasDerivAt_const p.2.1 p.1).prodMk
      ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2))
  have hd := (hf.differentiableAt hp).hasFDerivAt.comp_hasDerivAt p.2.1 hcurve
  exact (hf.hasDerivAt_x_coe hp p.2.1 p.2.2).unique hd

private theorem SmoothOrder.hasDerivAt_y {n : ℕ} {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothOrder (n + 1) f) {t : ℝ} (ht : -1 / 2 < t) (x : Torus2Pi) (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ f t x z) (dyField f t x y) y := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hcurve : HasDerivAt (fun z : ℝ ↦ (t, (s, z))) (0, (0, 1)) y :=
    (hasDerivAt_const y t).prodMk ((hasDerivAt_const y s).prodMk (hasDerivAt_id y))
  have hd : HasDerivAt (fun z ↦ f t (s : Torus2Pi) z)
      (fderiv ℝ (liftField f) (t, (s, y)) (0, (0, 1))) y :=
    (hf.differentiableAt ht).hasFDerivAt.comp_hasDerivAt y hcurve
  simpa [dyField, Function.comp_def, hd.deriv] using hd

private theorem SmoothOrder.differentiable_y {n : ℕ} {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothOrder (n + 1) f) {t : ℝ} (ht : -1 / 2 < t) (x : Torus2Pi) :
    Differentiable ℝ (fun z : ℝ ↦ f t x z) :=
  fun y ↦ (hf.hasDerivAt_y ht x y).differentiableAt

private theorem SmoothOrder.lift_dyField_eq {n : ℕ} {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothOrder (n + 1) f) {p : ℝ × ℝ × ℝ} (hp : -1 / 2 < p.1) :
    liftField (dyField f) p = fderiv ℝ (liftField f) p (0, (0, 1)) := by
  have hcurve : HasDerivAt (fun z : ℝ ↦ (p.1, (p.2.1, z))) (0, (0, 1)) p.2.2 :=
    (hasDerivAt_const p.2.2 p.1).prodMk
      ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))
  simpa [liftField, dyField, Function.comp_def] using
    ((hf.differentiableAt hp).hasFDerivAt.comp_hasDerivAt p.2.2 hcurve).deriv

private theorem SmoothOrder.of_fderiv_dir {n : ℕ} {f g : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothOrder (n + 1) f) (v : ℝ × ℝ × ℝ)
    (heq : ∀ p : ℝ × ℝ × ℝ, -1 / 2 < p.1 → liftField g p = fderiv ℝ (liftField f) p v) :
    SmoothOrder n g := by
  intro p hp
  have hAt : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) (liftField f) p := by
    simpa [Nat.cast_add, Nat.cast_one] using hf.contDiffAt hp
  have hfderiv : ContDiffAt ℝ n (fderiv ℝ (liftField f)) p := hAt.fderiv_right_succ
  have happ : ContDiffAt ℝ n (fun q ↦ fderiv ℝ (liftField f) q v) p :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp p hfderiv
  have hev : liftField g =ᶠ[𝓝 p] fun q ↦ fderiv ℝ (liftField f) q v := by
    filter_upwards [isOpen_timeOpenSet.mem_nhds hp] with q hq using heq q hq
  exact (happ.congr_of_eventuallyEq hev).contDiffWithinAt

private theorem SmoothOrder.dt {n : ℕ} {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothOrder (n + 1) f) : SmoothOrder n (dtField f) :=
  hf.of_fderiv_dir (1, (0, 0)) fun _ hp ↦ hf.lift_dtField_eq hp

private theorem SmoothOrder.dx {n : ℕ} {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothOrder (n + 1) f) : SmoothOrder n (dxField f) :=
  hf.of_fderiv_dir (0, (1, 0)) fun _ hp ↦ hf.lift_dxField_eq hp

private theorem SmoothOrder.dy {n : ℕ} {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothOrder (n + 1) f) : SmoothOrder n (dyField f) :=
  hf.of_fderiv_dir (0, (0, 1)) fun _ hp ↦ hf.lift_dyField_eq hp

private theorem SmoothOrder.dt_dy_eq_dy_dt {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothOrder 2 f) {t : ℝ} (ht : -1 / 2 < t) (x : Torus2Pi) (y : ℝ) :
    dtField (dyField f) t x y = dyField (dtField f) t x y := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  set p : ℝ × ℝ × ℝ := (t, (s, y))
  have hp : -1 / 2 < p.1 := ht
  have h1 : SmoothOrder 1 f := hf.of_le (by omega)
  have hf_ev : ∀ᶠ q in 𝓝 p, HasFDerivAt (liftField f) (fderiv ℝ (liftField f) q) q := by
    filter_upwards [isOpen_timeOpenSet.mem_nhds hp] with q hq
    exact (h1.differentiableAt hq).hasFDerivAt
  have hAt2 : ContDiffAt ℝ ((1 : WithTop ℕ∞) + 1) (liftField f) p := hf.contDiffAt hp
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ (liftField f)) p :=
    hAt2.fderiv_right_succ.differentiableAt_one
  have hsymm := second_derivative_symmetric_of_eventually_of_real hf_ev hf'_diff.hasFDerivAt
    (1, (0, 0)) (0, (0, 1))
  have hdy_ev : liftField (dyField f) =ᶠ[𝓝 p]
      fun q ↦ (ContinuousLinearMap.apply ℝ ℝ (0, (0, 1))) (fderiv ℝ (liftField f) q) := by
    filter_upwards [isOpen_timeOpenSet.mem_nhds hp] with q hq using h1.lift_dyField_eq hq
  have hdt_ev : liftField (dtField f) =ᶠ[𝓝 p]
      fun q ↦ (ContinuousLinearMap.apply ℝ ℝ (1, (0, 0))) (fderiv ℝ (liftField f) q) := by
    filter_upwards [isOpen_timeOpenSet.mem_nhds hp] with q hq using h1.lift_dtField_eq hq
  have hd1 : HasFDerivAt (liftField (dyField f))
      ((ContinuousLinearMap.apply ℝ ℝ (0, (0, 1))).comp
        (fderiv ℝ (fderiv ℝ (liftField f)) p)) p :=
    (((ContinuousLinearMap.apply ℝ ℝ (0, (0, 1))).hasFDerivAt.comp p
      hf'_diff.hasFDerivAt)).congr_of_eventuallyEq hdy_ev
  have hd2 : HasFDerivAt (liftField (dtField f))
      ((ContinuousLinearMap.apply ℝ ℝ (1, (0, 0))).comp
        (fderiv ℝ (fderiv ℝ (liftField f)) p)) p :=
    (((ContinuousLinearMap.apply ℝ ℝ (1, (0, 0))).hasFDerivAt.comp p
      hf'_diff.hasFDerivAt)).congr_of_eventuallyEq hdt_ev
  have hlhs : liftField (dtField (dyField f)) p =
      fderiv ℝ (fderiv ℝ (liftField f)) p (1, (0, 0)) (0, (0, 1)) := by
    rw [hf.dy.lift_dtField_eq hp, hd1.fderiv]
    rfl
  have hrhs : liftField (dyField (dtField f)) p =
      fderiv ℝ (fderiv ℝ (liftField f)) p (0, (0, 1)) (1, (0, 0)) := by
    rw [hf.dt.lift_dyField_eq hp, hd2.fderiv]
    rfl
  change liftField (dtField (dyField f)) p = liftField (dyField (dtField f)) p
  rw [hlhs, hrhs, hsymm]

/-! ### Horizontal Fourier Multiplier and Parametric Differentiation Helpers -/

private theorem SmoothOrder.xMode_dxFun_aux {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothOrder 1 f) {t : ℝ} (ht : -1 / 2 < t) (k : ℤ) (y : ℝ) :
    xMode (dxField f t) k y = Complex.I * (k : ℂ) * xMode (f t) k y := by
  set G : ℝ → ℂ := fun s ↦ (f t (s : Torus2Pi) y : ℂ)
  set G' : ℝ → ℂ := fun s ↦ (dxField f t (s : Torus2Pi) y : ℂ)
  set E : ℝ → ℂ := fun s ↦ (fourier (-k) (s : Torus2Pi) : ℂ)
  have hG : ∀ s : ℝ, HasDerivAt G (G' s) s := fun s ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hf.hasDerivAt_x_coe ht s y))
  have hE : ∀ s : ℝ, HasDerivAt E (-Complex.I * (k : ℂ) * E s) s := by
    intro s
    have hd := hasDerivAt_fourier_neg (2 * Real.pi) k s
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    convert hd using 1
    dsimp only [E]
    field_simp [hpi]
    push_cast
    ring
  have hprod : ∀ s ∈ uIcc (0 : ℝ) (0 + 2 * Real.pi),
      HasDerivAt (fun r ↦ E r * G r) ((-Complex.I * (k : ℂ)) * (E s * G s) + E s * G' s) s := by
    intro s _
    convert (hE s).mul (hG s) using 1
    ring
  have hcontE : Continuous E :=
    (map_continuous (fourier (-k))).comp continuous_quotient_mk'
  have hcontG : Continuous G :=
    Complex.continuous_ofReal.comp
      ((hf.of_le (by omega)).continuous_x ht y |>.comp continuous_quotient_mk')
  have hcontG' : Continuous G' :=
    Complex.continuous_ofReal.comp
      (hf.dx.continuous_x ht y |>.comp continuous_quotient_mk')
  have hint1 : IntervalIntegrable (fun s ↦ E s * G s) volume 0 (0 + 2 * Real.pi) :=
    (hcontE.mul hcontG).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun s ↦ E s * G' s) volume 0 (0 + 2 * Real.pi) :=
    (hcontE.mul hcontG').intervalIntegrable _ _
  have hint : IntervalIntegrable
      (fun s ↦ (-Complex.I * (k : ℂ)) * (E s * G s) + E s * G' s) volume 0 (0 + 2 * Real.pi) :=
    (hint1.const_mul _).add hint2
  have hper : E (0 + 2 * Real.pi) * G (0 + 2 * Real.pi) - E 0 * G 0 = 0 := by
    have hcoe : ((0 + 2 * Real.pi : ℝ) : Torus2Pi) = ((0 : ℝ) : Torus2Pi) :=
      AddCircle.coe_add_period (2 * Real.pi) 0
    dsimp only [E, G]
    rw [hcoe, sub_self]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod hint
  rw [hper, intervalIntegral.integral_add (hint1.const_mul _) hint2,
    intervalIntegral.integral_const_mul] at hftc
  have hmode1 : xMode (f t) k y =
      (1 / (2 * Real.pi) : ℝ) • ∫ s in (0 : ℝ)..(0 + 2 * Real.pi), E s * G s := by
    rw [xMode_def, fourierCoeff_eq_intervalIntegral _ k 0]
    rfl
  have hmode2 : xMode (dxField f t) k y =
      (1 / (2 * Real.pi) : ℝ) • ∫ s in (0 : ℝ)..(0 + 2 * Real.pi), E s * G' s := by
    rw [xMode_def, fourierCoeff_eq_intervalIntegral _ k 0]
    rfl
  rw [hmode2, hmode1, Complex.real_smul, Complex.real_smul]
  have hftc' : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ((-Complex.I * (k : ℂ)) * (∫ s in (0 : ℝ)..(0 + 2 * Real.pi), E s * G s) +
        ∫ s in (0 : ℝ)..(0 + 2 * Real.pi), E s * G' s) = 0 := by
    rw [hftc, mul_zero]
  linear_combination hftc'

private theorem hasDerivAt_fourierCoeff_param {G G' : ℝ → Torus2Pi → ℝ} {r₀ ε : ℝ}
    (hε : 0 < ε) (k : ℤ)
    (hG_cont : ∀ r ∈ Metric.ball r₀ ε, Continuous (G r))
    (hG'_cont : Continuous (G' r₀))
    (hG'_contOn : ContinuousOn (fun q : ℝ × ℝ ↦ G' q.1 (q.2 : Torus2Pi))
      (Metric.closedBall r₀ ε ×ˢ Icc (0 : ℝ) (0 + 2 * Real.pi)))
    (hderiv : ∀ x : Torus2Pi, ∀ r ∈ Metric.ball r₀ ε, HasDerivAt (fun τ ↦ G τ x) (G' r x) r) :
    HasDerivAt (fun r ↦ fourierCoeff (fun x ↦ (G r x : ℂ)) k)
      (fourierCoeff (fun x ↦ (G' r₀ x : ℂ)) k) r₀ := by
  have hK : IsCompact (Metric.closedBall r₀ ε ×ˢ Icc (0 : ℝ) (0 + 2 * Real.pi)) :=
    (isCompact_closedBall r₀ ε).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hG'_contOn
  set F : ℝ → Torus2Pi → ℂ := fun r x ↦ fourier (-k) x • (G r x : ℂ)
  set F' : ℝ → Torus2Pi → ℂ := fun r x ↦ fourier (-k) x • (G' r x : ℂ)
  have hF_cont : ∀ r ∈ Metric.ball r₀ ε, Continuous (F r) := fun r hr ↦
    (map_continuous (fourier (-k))).smul (Complex.continuous_ofReal.comp (hG_cont r hr))
  have hF'_cont : Continuous (F' r₀) :=
    (map_continuous (fourier (-k))).smul (Complex.continuous_ofReal.comp hG'_cont)
  have hF_meas : ∀ᶠ r in 𝓝 r₀, AEStronglyMeasurable (F r) AddCircle.haarAddCircle := by
    filter_upwards [Metric.ball_mem_nhds r₀ hε] with r hr using (hF_cont r hr).aestronglyMeasurable
  have hbound : ∀ x : Torus2Pi, ∀ r ∈ Metric.ball r₀ ε, ‖F' r x‖ ≤ M := by
    intro x r hr
    let s : ℝ := (AddCircle.equivIoc (2 * Real.pi) 0 x).1
    have hs_mem : s ∈ Icc (0 : ℝ) (0 + 2 * Real.pi) :=
      Ioc_subset_Icc_self (AddCircle.equivIoc (2 * Real.pi) 0 x).2
    have hs_coe : (s : Torus2Pi) = x := by
      simp [s]
    have h1 := hM (r, s) ⟨Metric.ball_subset_closedBall hr, hs_mem⟩
    dsimp only at h1
    rw [hs_coe] at h1
    change ‖fourier (-k) x • (G' r x : ℂ)‖ ≤ M
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real]
    exact h1
  have hdiff : ∀ x : Torus2Pi, ∀ r ∈ Metric.ball r₀ ε, HasDerivAt (F · x) (F' r x) r := by
    intro x r hr
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hderiv x r hr)).const_smul
      (fourier (-k) x : ℂ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds r₀ hε)
    hF_meas (continuous_integrable_haar (hF_cont r₀ (Metric.mem_ball_self hε)))
    hF'_cont.aestronglyMeasurable (ae_of_all _ hbound) (integrable_const M)
    (ae_of_all _ hdiff)).2

private theorem SmoothOrder.hasDerivAt_t_xMode {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothOrder 1 f) {t : ℝ} (ht : -1 / 2 < t) (k : ℤ) (y : ℝ) :
    HasDerivAt (fun τ ↦ xMode (f τ) k y) (xMode (dtField f t) k y) t := by
  set ε : ℝ := (t - (-1 / 2)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hsub : ∀ τ ∈ Metric.closedBall t ε, -1 / 2 < τ := by
    intro τ hτ
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hτ
    dsimp [ε] at hτ
    linarith
  have hmap : Continuous (fun q : ℝ × ℝ ↦ (q.1, (q.2, y))) :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  have hres := hasDerivAt_fourierCoeff_param (G := fun τ x ↦ f τ x y)
    (G' := fun τ x ↦ dtField f τ x y) hε k
    (fun τ hτ ↦ (hf.of_le (by omega)).continuous_x (hsub τ (Metric.ball_subset_closedBall hτ)) y)
    (hf.dt.continuous_x ht y)
    (hf.dt.continuousOn.comp hmap.continuousOn fun q hq ↦ hsub q.1 hq.1)
    (fun x τ hτ ↦ hf.hasDerivAt_t (hsub τ (Metric.ball_subset_closedBall hτ)) x y)
  simpa only [xMode_def] using hres

private theorem SmoothOrder.hasDerivAt_y_xMode {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothOrder 1 f) {t : ℝ} (ht : -1 / 2 < t) (k : ℤ) (y : ℝ) :
    HasDerivAt (xMode (f t) k) (xMode (dyField f t) k y) y := by
  have hmap : Continuous (fun q : ℝ × ℝ ↦ (t, (q.2, q.1))) :=
    continuous_const.prodMk (continuous_snd.prodMk continuous_fst)
  have hres := hasDerivAt_fourierCoeff_param (G := fun z x ↦ f t x z)
    (G' := fun z x ↦ dyField f t x z) zero_lt_one k
    (fun z _ ↦ (hf.of_le (by omega)).continuous_x ht z)
    (hf.dy.continuous_x ht y)
    (hf.dy.continuousOn.comp hmap.continuousOn fun _ _ ↦ ht)
    (fun x z _ ↦ hf.hasDerivAt_y ht x z)
  have heq : xMode (f t) k = fun r ↦ fourierCoeff (fun x ↦ (f t x r : ℂ)) k :=
    funext fun r ↦ xMode_def (f t) k r
  rw [heq, xMode_def]
  exact hres

private theorem SmoothOrder.hasDerivAt_t_zeroModeReal {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothOrder 1 f) {t : ℝ} (ht : -1 / 2 < t) (y : ℝ) :
    HasDerivAt (fun τ ↦ zeroModeReal (f τ) y) (zeroModeReal (dtField f t) y) t := by
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hf.hasDerivAt_t_xMode ht 0 y)
  have hval : Complex.reCLM (xMode (dtField f t) 0 y) = zeroModeReal (dtField f t) y := by
    simp [xMode_zero_eq_zeroModeReal]
  rw [hval] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp [xMode_zero_eq_zeroModeReal])

private theorem SmoothOrder.hasDerivAt_y_zeroModeReal {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothOrder 1 f) {t : ℝ} (ht : -1 / 2 < t) (y : ℝ) :
    HasDerivAt (zeroModeReal (f t)) (zeroModeReal (dyField f t) y) y := by
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hf.hasDerivAt_y_xMode ht 0 y)
  have hval : Complex.reCLM (xMode (dyField f t) 0 y) = zeroModeReal (dyField f t) y := by
    simp [xMode_zero_eq_zeroModeReal]
  rw [hval] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp [xMode_zero_eq_zeroModeReal])

private theorem SmoothOrder.dt_dy_xMode_aux {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothOrder 2 f) {t : ℝ} (ht : -1 / 2 < t) (k : ℤ) (y : ℝ) :
    deriv (fun τ ↦ dyFun (xMode (f τ) k) y) t =
      dyFun (fun y' ↦ deriv (fun τ ↦ xMode (f τ) k y') t) y := by
  have h1 : SmoothOrder 1 f := hf.of_le (by omega)
  have hev : (fun τ ↦ dyFun (xMode (f τ) k) y) =ᶠ[𝓝 t] fun τ ↦ xMode (dyField f τ) k y := by
    filter_upwards [isOpen_gt_neg_half.mem_nhds ht] with τ hτ
    rw [dyFun_apply]
    exact (h1.hasDerivAt_y_xMode hτ k y).deriv
  have hlhs : deriv (fun τ ↦ dyFun (xMode (f τ) k) y) t = xMode (dtField (dyField f) t) k y := by
    rw [hev.deriv_eq, (hf.dy.hasDerivAt_t_xMode ht k y).deriv]
  have hfn : (fun y' ↦ deriv (fun τ ↦ xMode (f τ) k y') t) = xMode (dtField f t) k := by
    ext y'
    exact (h1.hasDerivAt_t_xMode ht k y').deriv
  have hrhs : dyFun (fun y' ↦ deriv (fun τ ↦ xMode (f τ) k y') t) y =
      xMode (dyField (dtField f) t) k y := by
    rw [hfn, dyFun_apply, (hf.dt.hasDerivAt_y_xMode ht k y).deriv]
  rw [hlhs, hrhs]
  have hcomm : dtField (dyField f) t = dyField (dtField f) t := by
    ext x z
    exact hf.dt_dy_eq_dy_dt ht x z
  rw [hcomm]

private theorem SmoothOrder.dt_dy_zeroModeReal_aux {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothOrder 2 f) {t : ℝ} (ht : -1 / 2 < t) (y : ℝ) :
    deriv (fun τ ↦ dyFun (zeroModeReal (f τ)) y) t =
      dyFun (fun y' ↦ deriv (fun τ ↦ zeroModeReal (f τ) y') t) y := by
  have h1 : SmoothOrder 1 f := hf.of_le (by omega)
  have hev : (fun τ ↦ dyFun (zeroModeReal (f τ)) y) =ᶠ[𝓝 t]
      fun τ ↦ zeroModeReal (dyField f τ) y := by
    filter_upwards [isOpen_gt_neg_half.mem_nhds ht] with τ hτ
    rw [dyFun_apply]
    exact (h1.hasDerivAt_y_zeroModeReal hτ y).deriv
  have hlhs : deriv (fun τ ↦ dyFun (zeroModeReal (f τ)) y) t =
      zeroModeReal (dtField (dyField f) t) y := by
    rw [hev.deriv_eq, (hf.dy.hasDerivAt_t_zeroModeReal ht y).deriv]
  have hfn : (fun y' ↦ deriv (fun τ ↦ zeroModeReal (f τ) y') t) =
      zeroModeReal (dtField f t) := by
    ext y'
    exact (h1.hasDerivAt_t_zeroModeReal ht y').deriv
  have hrhs : dyFun (fun y' ↦ deriv (fun τ ↦ zeroModeReal (f τ) y') t) y =
      zeroModeReal (dyField (dtField f) t) y := by
    rw [hfn, dyFun_apply, (hf.dt.hasDerivAt_y_zeroModeReal ht y).deriv]
  rw [hlhs, hrhs]
  have hcomm : dtField (dyField f) t = dyField (dtField f) t := by
    ext x z
    exact hf.dt_dy_eq_dy_dt ht x z
  rw [hcomm]

private theorem xMode_advect2D_gradPerp_of_smoothOrder1 {φ f : ℝ → Torus2Pi → ℝ → ℝ}
    (hφ : SmoothOrder 1 φ) (hf : SmoothOrder 1 f) {t : ℝ} (ht : -1 / 2 < t) (k : ℤ) (y : ℝ) :
    xMode (advect2D (gradPerp (φ t)) (f t)) k y = modeAdvect (xMode (φ t)) (xMode (f t)) k y := by
  set A₁ : Torus2Pi → ℂ := fun x ↦ ((-dyField φ t x y : ℝ) : ℂ)
  set B₁ : Torus2Pi → ℂ := fun x ↦ (dxField f t x y : ℂ)
  set A₂ : Torus2Pi → ℂ := fun x ↦ (dxField φ t x y : ℂ)
  set B₂ : Torus2Pi → ℂ := fun x ↦ (dyField f t x y : ℂ)
  have hA₁_cont : Continuous A₁ :=
    Complex.continuous_ofReal.comp (hφ.dy.continuous_x ht y).neg
  have hB₁_cont : Continuous B₁ :=
    Complex.continuous_ofReal.comp (hf.dx.continuous_x ht y)
  have hA₂_cont : Continuous A₂ :=
    Complex.continuous_ofReal.comp (hφ.dx.continuous_x ht y)
  have hB₂_cont : Continuous B₂ :=
    Complex.continuous_ofReal.comp (hf.dy.continuous_x ht y)
  have hsplit : xMode (advect2D (gradPerp (φ t)) (f t)) k y =
      fourierCoeff (A₁ * B₁) k + fourierCoeff (A₂ * B₂) k := by
    have hfn : (fun x : Torus2Pi ↦ (advect2D (gradPerp (φ t)) (f t) x y : ℂ)) =
        A₁ * B₁ + A₂ * B₂ := by
      ext x
      simp [advect2D_apply, gradPerp_apply, A₁, B₁, A₂, B₂, dxField, dyField]
    rw [xMode_def, hfn, fourierCoeff.add (continuous_integrable_haar (hA₁_cont.mul hB₁_cont))
      (continuous_integrable_haar (hA₂_cont.mul hB₂_cont)), Pi.add_apply]
  have hsum₁ := (continuous_memLp_two_haar hA₁_cont).hasSum_fourierCoeff_mul
    (continuous_memLp_two_haar hB₁_cont) k
  rw [← (Equiv.subLeft k).hasSum_iff] at hsum₁
  have hsum₂ := (continuous_memLp_two_haar hA₂_cont).hasSum_fourierCoeff_mul
    (continuous_memLp_two_haar hB₂_cont) k
  rw [← (Equiv.subLeft k).hasSum_iff] at hsum₂
  have hsum := hsum₁.add hsum₂
  have hterm : (fun l : ℤ ↦
      fourierCoeff A₁ (k - l) * fourierCoeff B₁ (k - (k - l)) +
        fourierCoeff A₂ (k - l) * fourierCoeff B₂ (k - (k - l))) =
      fun l : ℤ ↦ modeAdvectTerm (xMode (φ t)) (xMode (f t)) k l y := by
    ext l
    have hsub : k - (k - l) = l := by omega
    rw [hsub]
    have hcA₁ : fourierCoeff A₁ (k - l) = -dyFun (xMode (φ t) (k - l)) y := by
      have hneg : A₁ = fun x ↦ (-1 : ℂ) * (dyField φ t x y : ℂ) := by
        ext x; simp [A₁]
      rw [hneg, fourierCoeff.const_mul, ← xMode_def,
        ← (hφ.hasDerivAt_y_xMode ht (k - l) y).deriv, ← dyFun_apply]
      ring
    have hcB₁ : fourierCoeff B₁ l = Complex.I * (l : ℂ) * xMode (f t) l y := by
      rw [← xMode_def, hf.xMode_dxFun_aux ht l y]
    have hcA₂ : fourierCoeff A₂ (k - l) =
        Complex.I * ((k - l : ℤ) : ℂ) * xMode (φ t) (k - l) y := by
      rw [← xMode_def, hφ.xMode_dxFun_aux ht (k - l) y]
    have hcB₂ : fourierCoeff B₂ l = dyFun (xMode (f t) l) y := by
      rw [← xMode_def, ← (hf.hasDerivAt_y_xMode ht l y).deriv, ← dyFun_apply]
    rw [hcA₁, hcB₁, hcA₂, hcB₂, modeAdvectTerm_apply]
  change HasSum (fun l : ℤ ↦
      fourierCoeff A₁ (k - l) * fourierCoeff B₁ (k - (k - l)) +
        fourierCoeff A₂ (k - l) * fourierCoeff B₂ (k - (k - l)))
    (fourierCoeff (A₁ * B₁) k + fourierCoeff (A₂ * B₂) k) at hsum
  rw [hterm] at hsum
  rw [hsplit, modeAdvect_def, hsum.tsum_eq]

/-! ### Section 1: Public Horizontal & Spatiotemporal Calculus for `SmoothPeriodicField` -/

private theorem neg_half_lt_of_nonneg {t : ℝ} (ht : 0 ≤ t) : -1 / 2 < t := by linarith

/-- Horizontal Fourier multiplier formula `(∂_x f)_k(y) = ik f_k(y)` on `Torus2Pi`. -/
theorem SmoothPeriodicField.xMode_dxFun {f : ℝ → Torus2Pi → ℝ → ℝ} (hf : SmoothPeriodicField f)
    {t : ℝ} (ht : 0 ≤ t) (k : ℤ) (y : ℝ) :
    xMode (fun x y' ↦ dxFun (fun x' ↦ f t x' y') x) k y =
      Complex.I * (k : ℂ) * xMode (f t) k y :=
  ((smoothOrder_three_of_smoothPeriodicField hf).of_le (by omega)).xMode_dxFun_aux
    (neg_half_lt_of_nonneg ht) k y

/-- Vanishing of the zero horizontal mode of a horizontal derivative `(∂_x f)_0(y) = 0`. -/
theorem SmoothPeriodicField.zeroModeReal_dxFun {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothPeriodicField f) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    zeroModeReal (fun x y' ↦ dxFun (fun x' ↦ f t x' y') x) y = 0 := by
  have h0 := hf.xMode_dxFun ht 0 y
  simp only [xMode_zero_eq_zeroModeReal, Int.cast_zero, mul_zero, zero_mul,
    Complex.ofReal_eq_zero] at h0
  exact h0

/-- Second horizontal Fourier multiplier formula `(∂_{xx} f)_k(y) = -k² f_k(y)` on `Torus2Pi`. -/
theorem SmoothPeriodicField.xMode_dxxFun {f : ℝ → Torus2Pi → ℝ → ℝ} (hf : SmoothPeriodicField f)
    {t : ℝ} (ht : 0 ≤ t) (k : ℤ) (y : ℝ) :
    xMode (fun x y' ↦ dxxFun (fun x' ↦ f t x' y') x) k y =
      -((k : ℂ) ^ 2) * xMode (f t) k y := by
  have h3 := smoothOrder_three_of_smoothPeriodicField hf
  have ht' := neg_half_lt_of_nonneg ht
  have h1 := (h3.dx.of_le (by omega)).xMode_dxFun_aux ht' k y
  have h2 := (h3.of_le (by omega)).xMode_dxFun_aux ht' k y
  rw [← dxField_dxField_eq f t, h1, h2]
  calc
    Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * xMode (f t) k y)
      = (Complex.I ^ 2) * ((k : ℂ) ^ 2) * xMode (f t) k y := by ring
    _ = -((k : ℂ) ^ 2) * xMode (f t) k y := by rw [Complex.I_sq]; ring

/-- Vanishing of the zero horizontal mode of a second horizontal derivative
`(∂_{xx} f)_0(y) = 0`. -/
theorem SmoothPeriodicField.zeroModeReal_dxxFun {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothPeriodicField f) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    zeroModeReal (fun x y' ↦ dxxFun (fun x' ↦ f t x' y') x) y = 0 := by
  have h0 := hf.xMode_dxxFun ht 0 y
  simp only [xMode_zero_eq_zeroModeReal, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, neg_zero, zero_mul, Complex.ofReal_eq_zero] at h0
  exact h0

/-- Time differentiation under the `k`-th horizontal Fourier integral. -/
theorem SmoothPeriodicField.deriv_t_xMode {f : ℝ → Torus2Pi → ℝ → ℝ} (hf : SmoothPeriodicField f)
    {t : ℝ} (ht : 0 ≤ t) (k : ℤ) (y : ℝ) :
    deriv (fun τ ↦ xMode (f τ) k y) t =
      xMode (fun x y' ↦ deriv (fun τ ↦ f τ x y') t) k y :=
  (((smoothOrder_three_of_smoothPeriodicField hf).of_le (by omega)).hasDerivAt_t_xMode
    (neg_half_lt_of_nonneg ht) k y).deriv

/-- Time differentiation under the real zero-mode integral. -/
theorem SmoothPeriodicField.deriv_t_zeroModeReal {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothPeriodicField f) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    deriv (fun τ ↦ zeroModeReal (f τ) y) t =
      zeroModeReal (fun x y' ↦ deriv (fun τ ↦ f τ x y') t) y :=
  (((smoothOrder_three_of_smoothPeriodicField hf).of_le (by omega)).hasDerivAt_t_zeroModeReal
    (neg_half_lt_of_nonneg ht) y).deriv

/-- Vertical differentiation under the `k`-th horizontal Fourier integral. -/
theorem SmoothPeriodicField.dyFun_xMode {f : ℝ → Torus2Pi → ℝ → ℝ} (hf : SmoothPeriodicField f)
    {t : ℝ} (ht : 0 ≤ t) (k : ℤ) (y : ℝ) :
    dyFun (xMode (f t) k) y = xMode (fun x y' ↦ dyFun (fun z ↦ f t x z) y') k y := by
  rw [dyFun_apply]
  exact (((smoothOrder_three_of_smoothPeriodicField hf).of_le (by omega)).hasDerivAt_y_xMode
    (neg_half_lt_of_nonneg ht) k y).deriv

/-- Second vertical differentiation under the `k`-th horizontal Fourier integral. -/
theorem SmoothPeriodicField.dyyFun_xMode {f : ℝ → Torus2Pi → ℝ → ℝ} (hf : SmoothPeriodicField f)
    {t : ℝ} (ht : 0 ≤ t) (k : ℤ) (y : ℝ) :
    dyyFun (xMode (f t) k) y = xMode (fun x y' ↦ dyyFun (fun z ↦ f t x z) y') k y := by
  have h3 := smoothOrder_three_of_smoothPeriodicField hf
  have ht' := neg_half_lt_of_nonneg ht
  have hfn : deriv (xMode (f t) k) = xMode (dyField f t) k := by
    ext z
    exact ((h3.of_le (by omega)).hasDerivAt_y_xMode ht' k z).deriv
  rw [dyyFun_apply, hfn, ((h3.dy.of_le (by omega)).hasDerivAt_y_xMode ht' k y).deriv,
    dyField_dyField_eq]

/-- Vertical differentiation under the real zero-mode integral. -/
theorem SmoothPeriodicField.dyFun_zeroModeReal {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothPeriodicField f) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    dyFun (zeroModeReal (f t)) y = zeroModeReal (fun x y' ↦ dyFun (fun z ↦ f t x z) y') y := by
  rw [dyFun_apply]
  exact (((smoothOrder_three_of_smoothPeriodicField hf).of_le (by omega)).hasDerivAt_y_zeroModeReal
    (neg_half_lt_of_nonneg ht) y).deriv

/-- Second vertical differentiation under the real zero-mode integral. -/
theorem SmoothPeriodicField.dyyFun_zeroModeReal {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothPeriodicField f) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    dyyFun (zeroModeReal (f t)) y = zeroModeReal (fun x y' ↦ dyyFun (fun z ↦ f t x z) y') y := by
  have h3 := smoothOrder_three_of_smoothPeriodicField hf
  have ht' := neg_half_lt_of_nonneg ht
  have hfn : deriv (zeroModeReal (f t)) = zeroModeReal (dyField f t) := by
    ext z
    exact ((h3.of_le (by omega)).hasDerivAt_y_zeroModeReal ht' z).deriv
  rw [dyyFun_apply, hfn, ((h3.dy.of_le (by omega)).hasDerivAt_y_zeroModeReal ht' y).deriv,
    dyField_dyField_eq]

/-- Vertical differentiability of `xMode (f t) k`. -/
theorem SmoothPeriodicField.differentiable_xMode {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothPeriodicField f) {t : ℝ} (ht : 0 ≤ t) (k : ℤ) :
    Differentiable ℝ (xMode (f t) k) := fun y ↦
  (((smoothOrder_three_of_smoothPeriodicField hf).of_le (by omega)).hasDerivAt_y_xMode
    (neg_half_lt_of_nonneg ht) k y).differentiableAt

/-- Vertical differentiability of `dyFun (xMode (f t) k)`. -/
theorem SmoothPeriodicField.differentiable_dyFun_xMode {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothPeriodicField f) {t : ℝ} (ht : 0 ≤ t) (k : ℤ) :
    Differentiable ℝ (dyFun (xMode (f t) k)) := by
  have h3 := smoothOrder_three_of_smoothPeriodicField hf
  have ht' := neg_half_lt_of_nonneg ht
  have hfn : dyFun (xMode (f t) k) = xMode (dyField f t) k := by
    ext y
    exact hf.dyFun_xMode ht k y
  rw [hfn]
  exact fun y ↦ ((h3.dy.of_le (by omega)).hasDerivAt_y_xMode ht' k y).differentiableAt

/-- Vertical differentiability of `dyyFun (xMode (f t) k)`. -/
theorem SmoothPeriodicField.differentiable_dyyFun_xMode {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothPeriodicField f) {t : ℝ} (ht : 0 ≤ t) (k : ℤ) :
    Differentiable ℝ (dyyFun (xMode (f t) k)) := by
  have h3 := smoothOrder_three_of_smoothPeriodicField hf
  have ht' := neg_half_lt_of_nonneg ht
  have hfn : dyyFun (xMode (f t) k) = xMode (dyField (dyField f) t) k := by
    ext y
    rw [hf.dyyFun_xMode ht k y, ← dyField_dyField_eq]
  rw [hfn]
  exact fun y ↦ (h3.dy.dy.hasDerivAt_y_xMode ht' k y).differentiableAt

/-- Vertical differentiability of `zeroModeReal (f t)`. -/
theorem SmoothPeriodicField.differentiable_zeroModeReal {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothPeriodicField f) {t : ℝ} (ht : 0 ≤ t) :
    Differentiable ℝ (zeroModeReal (f t)) := fun y ↦
  (((smoothOrder_three_of_smoothPeriodicField hf).of_le (by omega)).hasDerivAt_y_zeroModeReal
    (neg_half_lt_of_nonneg ht) y).differentiableAt

/-- Vertical differentiability of `dyFun (zeroModeReal (f t))`. -/
theorem SmoothPeriodicField.differentiable_dyFun_zeroModeReal {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothPeriodicField f) {t : ℝ} (ht : 0 ≤ t) :
    Differentiable ℝ (dyFun (zeroModeReal (f t))) := by
  have h3 := smoothOrder_three_of_smoothPeriodicField hf
  have ht' := neg_half_lt_of_nonneg ht
  have hfn : dyFun (zeroModeReal (f t)) = zeroModeReal (dyField f t) := by
    ext y
    exact hf.dyFun_zeroModeReal ht y
  rw [hfn]
  exact fun y ↦ ((h3.dy.of_le (by omega)).hasDerivAt_y_zeroModeReal ht' y).differentiableAt

/-- Vertical differentiability of `dyyFun (zeroModeReal (f t))`. -/
theorem SmoothPeriodicField.differentiable_dyyFun_zeroModeReal {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothPeriodicField f) {t : ℝ} (ht : 0 ≤ t) :
    Differentiable ℝ (dyyFun (zeroModeReal (f t))) := by
  have h3 := smoothOrder_three_of_smoothPeriodicField hf
  have ht' := neg_half_lt_of_nonneg ht
  have hfn : dyyFun (zeroModeReal (f t)) = zeroModeReal (dyField (dyField f) t) := by
    ext y
    rw [hf.dyyFun_zeroModeReal ht y, ← dyField_dyField_eq]
  rw [hfn]
  exact fun y ↦ (h3.dy.dy.hasDerivAt_y_zeroModeReal ht' y).differentiableAt

/-- Vertical differentiability of the time derivative `y ↦ ∂_t f_k(t, y)`. -/
theorem SmoothPeriodicField.differentiable_dt_xMode {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothPeriodicField f) {t : ℝ} (ht : 0 ≤ t) (k : ℤ) :
    Differentiable ℝ (fun y ↦ deriv (fun τ ↦ xMode (f τ) k y) t) := by
  have h3 := smoothOrder_three_of_smoothPeriodicField hf
  have ht' := neg_half_lt_of_nonneg ht
  have hfn : (fun y ↦ deriv (fun τ ↦ xMode (f τ) k y) t) = xMode (dtField f t) k := by
    ext y
    exact hf.deriv_t_xMode ht k y
  rw [hfn]
  exact fun y ↦ ((h3.dt.of_le (by omega)).hasDerivAt_y_xMode ht' k y).differentiableAt

/-- Vertical differentiability of `∂_y ∂_t f_k(t, ·)`. -/
theorem SmoothPeriodicField.differentiable_dy_dt_xMode {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothPeriodicField f) {t : ℝ} (ht : 0 ≤ t) (k : ℤ) :
    Differentiable ℝ (dyFun fun y ↦ deriv (fun τ ↦ xMode (f τ) k y) t) := by
  have h3 := smoothOrder_three_of_smoothPeriodicField hf
  have ht' := neg_half_lt_of_nonneg ht
  have hfn : (dyFun fun y ↦ deriv (fun τ ↦ xMode (f τ) k y) t) =
      xMode (dyField (dtField f) t) k := by
    ext y
    have hfn1 : (fun y' ↦ deriv (fun τ ↦ xMode (f τ) k y') t) = xMode (dtField f t) k := by
      ext y'
      exact hf.deriv_t_xMode ht k y'
    rw [dyFun_apply, hfn1, ((h3.dt.of_le (by omega)).hasDerivAt_y_xMode ht' k y).deriv]
  rw [hfn]
  exact fun y ↦ (h3.dt.dy.hasDerivAt_y_xMode ht' k y).differentiableAt

/-- Vertical differentiability of the time derivative `y ↦ ∂_t f_0(t, y)`. -/
theorem SmoothPeriodicField.differentiable_dt_zeroModeReal {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothPeriodicField f) {t : ℝ} (ht : 0 ≤ t) :
    Differentiable ℝ (fun y ↦ deriv (fun τ ↦ zeroModeReal (f τ) y) t) := by
  have h3 := smoothOrder_three_of_smoothPeriodicField hf
  have ht' := neg_half_lt_of_nonneg ht
  have hfn : (fun y ↦ deriv (fun τ ↦ zeroModeReal (f τ) y) t) = zeroModeReal (dtField f t) := by
    ext y
    exact hf.deriv_t_zeroModeReal ht y
  rw [hfn]
  exact fun y ↦ ((h3.dt.of_le (by omega)).hasDerivAt_y_zeroModeReal ht' y).differentiableAt

/-- Commutation of `∂_t` and `∂_y` on the `k`-th horizontal Fourier mode `xMode (f τ) k`. -/
theorem SmoothPeriodicField.dt_dy_xMode {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothPeriodicField f) {t : ℝ} (ht : 0 ≤ t) (k : ℤ) (y : ℝ) :
    deriv (fun τ ↦ dyFun (xMode (f τ) k) y) t =
      dyFun (fun y' ↦ deriv (fun τ ↦ xMode (f τ) k y') t) y :=
  ((smoothOrder_three_of_smoothPeriodicField hf).of_le (by omega)).dt_dy_xMode_aux
    (neg_half_lt_of_nonneg ht) k y

/-- Commutation of `∂_t` and `∂_y` on the real zero horizontal mode `zeroModeReal (f τ)`. -/
theorem SmoothPeriodicField.dt_dy_zeroModeReal {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothPeriodicField f) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    deriv (fun τ ↦ dyFun (zeroModeReal (f τ)) y) t =
      dyFun (fun y' ↦ deriv (fun τ ↦ zeroModeReal (f τ) y') t) y :=
  ((smoothOrder_three_of_smoothPeriodicField hf).of_le (by omega)).dt_dy_zeroModeReal_aux
    (neg_half_lt_of_nonneg ht) y

/-- Horizontal Fourier convolution identity `(∇^⊥ φ · ∇f)_k = modeAdvect (xMode φ) (xMode f) k`. -/
theorem xMode_advect2D_gradPerp {φ f : ℝ → Torus2Pi → ℝ → ℝ}
    (hφ : SmoothPeriodicField φ) (hf : SmoothPeriodicField f)
    {t : ℝ} (ht : 0 ≤ t) (k : ℤ) (y : ℝ) :
    xMode (advect2D (gradPerp (φ t)) (f t)) k y =
      modeAdvect (xMode (φ t)) (xMode (f t)) k y :=
  xMode_advect2D_gradPerp_of_smoothOrder1
    ((smoothOrder_three_of_smoothPeriodicField hφ).of_le (by omega))
    ((smoothOrder_three_of_smoothPeriodicField hf).of_le (by omega))
    (neg_half_lt_of_nonneg ht) k y

/-- Vertical differentiability of `modeAdvect (xMode (φ t)) (xMode (f t)) k` for smooth periodic
fields `φ, f`. -/
theorem differentiable_modeAdvect {φ f : ℝ → Torus2Pi → ℝ → ℝ}
    (hφ : SmoothPeriodicField φ) (hf : SmoothPeriodicField f)
    {t : ℝ} (ht : 0 ≤ t) (k : ℤ) :
    Differentiable ℝ (modeAdvect (xMode (φ t)) (xMode (f t)) k) := by
  have hfn : modeAdvect (xMode (φ t)) (xMode (f t)) k =
      xMode (advect2D (gradPerp (φ t)) (f t)) k := by
    ext y
    exact (xMode_advect2D_gradPerp hφ hf ht k y).symm
  rw [hfn]
  have hφ3 := smoothOrder_three_of_smoothPeriodicField hφ
  have hf3 := smoothOrder_three_of_smoothPeriodicField hf
  have hadv : SmoothOrder 1 (fun s x y ↦ advect2D (gradPerp (φ s)) (f s) x y) := by
    have hφ_dy : ContDiffOn ℝ 1 (liftField (dyField φ)) timeOpenSet := hφ3.dy.of_le (by omega)
    have hφ_dx : ContDiffOn ℝ 1 (liftField (dxField φ)) timeOpenSet := hφ3.dx.of_le (by omega)
    have hf_dx : ContDiffOn ℝ 1 (liftField (dxField f)) timeOpenSet := hf3.dx.of_le (by omega)
    have hf_dy : ContDiffOn ℝ 1 (liftField (dyField f)) timeOpenSet := hf3.dy.of_le (by omega)
    have hadv_eq : liftField (fun s x y ↦ advect2D (gradPerp (φ s)) (f s) x y) =
        fun p ↦ -liftField (dyField φ) p * liftField (dxField f) p +
          liftField (dxField φ) p * liftField (dyField f) p := by
      ext p
      simp [liftField, advect2D_apply, gradPerp_apply, dxField, dyField]
    rw [SmoothOrder, hadv_eq]
    exact (hφ_dy.neg.mul hf_dx).add (hφ_dx.mul hf_dy)
  exact fun y ↦ (hadv.hasDerivAt_y_xMode (neg_half_lt_of_nonneg ht) k y).differentiableAt

/-! ### Section 2: `UniqueDiffOn` on `VerticalDomain` -/

/-- Every vertical domain `D ∈ {ℝ, [0, ∞), [-1, 1]}` has unique derivatives on `D.domainSet`. -/
theorem VerticalDomain.uniqueDiffOn_domainSet (D : VerticalDomain) :
    UniqueDiffOn ℝ D.domainSet := by
  cases D with
  | wholeLine =>
    rw [VerticalDomain.domainSet_wholeLine]
    exact uniqueDiffOn_univ
  | halfLine =>
    rw [VerticalDomain.domainSet_halfLine]
    exact uniqueDiffOn_Ici (0 : ℝ)
  | channel =>
    rw [VerticalDomain.domainSet_channel]
    exact uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)

private theorem deriv_eq_of_eqOn_domainSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : VerticalDomain) {g₁ g₂ : ℝ → E}
    (hg₁ : Differentiable ℝ g₁) (hg₂ : Differentiable ℝ g₂)
    (heq : ∀ y ∈ D.domainSet, g₁ y = g₂ y) {y : ℝ} (hy : y ∈ D.domainSet) :
    deriv g₁ y = deriv g₂ y := by
  have hU := D.uniqueDiffOn_domainSet y hy
  rw [← (hg₁ y).derivWithin hU, ← (hg₂ y).derivWithin hU]
  exact derivWithin_congr heq (heq y hy)

private theorem deriv_eq_of_eqOn_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₁ g₂ : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hg₁ : DifferentiableAt ℝ g₁ t) (hg₂ : DifferentiableAt ℝ g₂ t)
    (heq : ∀ s ≥ 0, g₁ s = g₂ s) :
    deriv g₁ t = deriv g₂ t := by
  have hU := uniqueDiffOn_Ici (0 : ℝ) t ht
  rw [← hg₁.derivWithin hU, ← hg₂.derivWithin hU]
  exact derivWithin_congr (fun s hs ↦ heq s hs) (heq t ht)

/-! ### Section 3: Derivation of Systems `(zero)` and `(4.1)` on `IsPoiseuilleNSBSolution` -/

private theorem xMode_congr_x {f₁ f₂ : Torus2Pi → ℝ → ℝ} {y : ℝ}
    (heq : ∀ x : Torus2Pi, f₁ x y = f₂ x y) (k : ℤ) :
    xMode f₁ k y = xMode f₂ k y := by
  simp only [xMode_def]
  congr 1
  ext x
  simp [heq x]

private theorem xMode_add_of_cont {f₁ f₂ : Torus2Pi → ℝ → ℝ} {y : ℝ}
    (hf₁ : Continuous fun x ↦ f₁ x y) (hf₂ : Continuous fun x ↦ f₂ x y) (k : ℤ) :
    xMode (fun x y' ↦ f₁ x y' + f₂ x y') k y = xMode f₁ k y + xMode f₂ k y := by
  let g₁ : Torus2Pi → ℂ := fun x ↦ (f₁ x y : ℂ)
  let g₂ : Torus2Pi → ℂ := fun x ↦ (f₂ x y : ℂ)
  have hi₁ : Integrable g₁ AddCircle.haarAddCircle :=
    continuous_integrable_haar (Complex.continuous_ofReal.comp hf₁)
  have hi₂ : Integrable g₂ AddCircle.haarAddCircle :=
    continuous_integrable_haar (Complex.continuous_ofReal.comp hf₂)
  have hfn : (fun x : Torus2Pi ↦ ((f₁ x y + f₂ x y : ℝ) : ℂ)) = g₁ + g₂ := by ext x; simp [g₁, g₂]
  rw [xMode_def, hfn, fourierCoeff.add hi₁ hi₂, Pi.add_apply, xMode_def, xMode_def]

private theorem xMode_const_mul (c : ℝ) (f : Torus2Pi → ℝ → ℝ) (k : ℤ) (y : ℝ) :
    xMode (fun x y' ↦ c * f x y') k y = (c : ℂ) * xMode f k y := by
  have hfn : (fun x : Torus2Pi ↦ ((c * f x y : ℝ) : ℂ)) = fun x ↦ (c : ℂ) * (f x y : ℂ) := by
    ext x; simp
  rw [xMode_def, hfn, fourierCoeff.const_mul, ← xMode_def]

private theorem xMode_sub_of_cont {f₁ f₂ : Torus2Pi → ℝ → ℝ} {y : ℝ}
    (hf₁ : Continuous fun x ↦ f₁ x y) (hf₂ : Continuous fun x ↦ f₂ x y) (k : ℤ) :
    xMode (fun x y' ↦ f₁ x y' - f₂ x y') k y = xMode f₁ k y - xMode f₂ k y := by
  have heq : ∀ x, f₁ x y - f₂ x y = f₁ x y + (-1 : ℝ) * f₂ x y := fun _ ↦ by ring
  have hc₂ : Continuous (fun x ↦ (-1 : ℝ) * f₂ x y) := continuous_const.mul hf₂
  rw [xMode_congr_x (y := y) (f₂ := fun x y' ↦ f₁ x y' + (-1 : ℝ) * f₂ x y') heq,
    xMode_add_of_cont (f₁ := f₁) (f₂ := fun x y' ↦ (-1 : ℝ) * f₂ x y') hf₁ hc₂,
    xMode_const_mul]
  push_cast; ring

private theorem SmoothPeriodicField.cont_dt_x {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothPeriodicField f) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    Continuous (fun x : Torus2Pi ↦ deriv (fun s ↦ f s x y) t) :=
  ((smoothOrder_three_of_smoothPeriodicField hf).dt.of_le (by omega)).continuous_x
    (neg_half_lt_of_nonneg ht) y

private theorem SmoothPeriodicField.cont_dx_x {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothPeriodicField f) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    Continuous (fun x : Torus2Pi ↦ dxFun (fun x' ↦ f t x' y) x) :=
  ((smoothOrder_three_of_smoothPeriodicField hf).dx.of_le (by omega)).continuous_x
    (neg_half_lt_of_nonneg ht) y

private theorem SmoothPeriodicField.cont_dxx_x {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothPeriodicField f) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    Continuous (fun x : Torus2Pi ↦ dxxFun (fun x' ↦ f t x' y) x) := by
  simpa only [dxField_dxField_eq] using
    ((smoothOrder_three_of_smoothPeriodicField hf).dx.dx.of_le (by omega)).continuous_x
      (neg_half_lt_of_nonneg ht) y

private theorem SmoothPeriodicField.cont_dy_x {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothPeriodicField f) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    Continuous (fun x : Torus2Pi ↦ dyFun (fun z ↦ f t x z) y) :=
  ((smoothOrder_three_of_smoothPeriodicField hf).dy.of_le (by omega)).continuous_x
    (neg_half_lt_of_nonneg ht) y

private theorem SmoothPeriodicField.cont_dyy_x {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothPeriodicField f) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    Continuous (fun x : Torus2Pi ↦ dyyFun (fun z ↦ f t x z) y) := by
  simpa only [dyField_dyField_eq] using
    ((smoothOrder_three_of_smoothPeriodicField hf).dy.dy.of_le (by omega)).continuous_x
      (neg_half_lt_of_nonneg ht) y

private theorem SmoothPeriodicField.cont_lap2D_x {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothPeriodicField f) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    Continuous (fun x : Torus2Pi ↦ lap2D (f t) x y) := by
  have heq : (fun x : Torus2Pi ↦ lap2D (f t) x y) =
      fun x ↦ dxxFun (fun x' ↦ f t x' y) x + dyyFun (fun z ↦ f t x z) y :=
    funext fun x ↦ lap2D_apply (f t) x y
  exact heq ▸ (hf.cont_dxx_x ht y).add (hf.cont_dyy_x ht y)

private theorem cont_advect2D_gradPerp_x {φ f : ℝ → Torus2Pi → ℝ → ℝ}
    (hφ : SmoothOrder 1 φ) (hf : SmoothOrder 1 f) {t : ℝ} (ht : -1 / 2 < t) (y : ℝ) :
    Continuous (fun x : Torus2Pi ↦ advect2D (gradPerp (φ t)) (f t) x y) := by
  have heq : (fun x : Torus2Pi ↦ advect2D (gradPerp (φ t)) (f t) x y) =
      fun x ↦ -dyField φ t x y * dxField f t x y + dxField φ t x y * dyField f t x y := by
    ext x; simp [advect2D_apply, gradPerp_apply, dxField, dyField]
  exact heq ▸ ((hφ.dy.continuous_x ht y).neg.mul (hf.dx.continuous_x ht y)).add
    ((hφ.dx.continuous_x ht y).mul (hf.dy.continuous_x ht y))

private theorem SmoothPeriodicField.xMode_lap2D {f : ℝ → Torus2Pi → ℝ → ℝ}
    (hf : SmoothPeriodicField f) {t : ℝ} (ht : 0 ≤ t) (k : ℤ) (y : ℝ) :
    xMode (lap2D (f t)) k y = modeLap k (xMode (f t) k) y := by
  rw [xMode_congr_x (y := y) (f₂ := fun x y' ↦ dxxFun (fun x' ↦ f t x' y') x +
        dyyFun (fun z ↦ f t x z) y') (fun x ↦ lap2D_apply (f t) x y) k,
    xMode_add_of_cont (hf.cont_dxx_x ht y) (hf.cont_dyy_x ht y),
    hf.xMode_dxxFun ht k y, ← hf.dyyFun_xMode ht k y, modeLap_apply]
  push_cast; ring

private theorem IsPoiseuilleNSBSolution.poisson_xMode {D : VerticalDomain} {ν μ m : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    {t : ℝ} (ht : 0 ≤ t) (k : ℤ) {y : ℝ} (hy : y ∈ D.domainSet) :
    modeLap k (xMode (φ t) k) y = xMode (ω t) k y := by
  rw [← hsol.smooth_φ.xMode_lap2D ht k y]
  exact xMode_congr_x (y := y) (fun x ↦ hsol.stream_eq t ht x y hy) k

private theorem IsPoiseuilleNSBSolution.vort_xMode {D : VerticalDomain} {ν μ m : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    {t : ℝ} (ht : 0 ≤ t) (k : ℤ) {y : ℝ} (hy : y ∈ D.domainSet) :
    deriv (fun s ↦ xMode (ω s) k y) t +
      Complex.I * (k : ℂ) * ((y : ℂ) ^ 2) * xMode (ω t) k y -
      2 * Complex.I * (k : ℂ) * xMode (φ t) k y -
      (ν : ℂ) * modeLap k (xMode (ω t) k) y +
      modeAdvect (xMode (φ t)) (xMode (ω t)) k y =
      Complex.I * (k : ℂ) * xMode (θ t) k y := by
  have ht' := neg_half_lt_of_nonneg ht
  have hφ1 : SmoothOrder 1 φ :=
    (smoothOrder_three_of_smoothPeriodicField hsol.smooth_φ).of_le (by omega)
  have hω1 : SmoothOrder 1 ω :=
    (smoothOrder_three_of_smoothPeriodicField hsol.smooth_ω).of_le (by omega)
  let g₁ : Torus2Pi → ℝ → ℝ := fun x y' ↦ deriv (fun s ↦ ω s x y') t
  let g₂ : Torus2Pi → ℝ → ℝ := fun x y' ↦ y ^ 2 * dxFun (fun x' ↦ ω t x' y') x
  let g₃ : Torus2Pi → ℝ → ℝ := fun x y' ↦ 2 * dxFun (fun x' ↦ φ t x' y') x
  let g₄ : Torus2Pi → ℝ → ℝ := fun x y' ↦ ν * lap2D (ω t) x y'
  let g₅ : Torus2Pi → ℝ → ℝ := fun x y' ↦ advect2D (gradPerp (φ t)) (ω t) x y'
  have hc1 : Continuous (fun x ↦ g₁ x y) := hsol.smooth_ω.cont_dt_x ht y
  have hc2 : Continuous (fun x ↦ g₂ x y) := continuous_const.mul (hsol.smooth_ω.cont_dx_x ht y)
  have hc3 : Continuous (fun x ↦ g₃ x y) := continuous_const.mul (hsol.smooth_φ.cont_dx_x ht y)
  have hc4 : Continuous (fun x ↦ g₄ x y) := continuous_const.mul (hsol.smooth_ω.cont_lap2D_x ht y)
  have hc5 : Continuous (fun x ↦ g₅ x y) := cont_advect2D_gradPerp_x hφ1 hω1 ht' y
  have hc12 : Continuous (fun x ↦ g₁ x y + g₂ x y) := hc1.add hc2
  have hc123 : Continuous (fun x ↦ (g₁ x y + g₂ x y) - g₃ x y) := hc12.sub hc3
  have hc1234 : Continuous (fun x ↦ ((g₁ x y + g₂ x y) - g₃ x y) - g₄ x y) := hc123.sub hc4
  have hpde := xMode_congr_x (y := y)
    (f₁ := fun x y' ↦ (((g₁ x y' + g₂ x y') - g₃ x y') - g₄ x y') + g₅ x y')
    (f₂ := fun x y' ↦ dxFun (fun x' ↦ θ t x' y') x)
    (fun x ↦ by
      have hv := hsol.vort_eq t ht x y hy
      rwa [show advect2D (u t) (ω t) x y = advect2D (gradPerp (φ t)) (ω t) x y by
        simp [advect2D_apply, hsol.vel_eq t ht x y hy]] at hv) k
  rw [xMode_add_of_cont (f₁ := fun x y' ↦ ((g₁ x y' + g₂ x y') - g₃ x y') - g₄ x y')
      (f₂ := g₅) hc1234 hc5,
    xMode_sub_of_cont (f₁ := fun x y' ↦ (g₁ x y' + g₂ x y') - g₃ x y') (f₂ := g₄) hc123 hc4,
    xMode_sub_of_cont (f₁ := fun x y' ↦ g₁ x y' + g₂ x y') (f₂ := g₃) hc12 hc3,
    xMode_add_of_cont (f₁ := g₁) (f₂ := g₂) hc1 hc2] at hpde
  dsimp only [g₁, g₂, g₃, g₄, g₅] at hpde
  rw [← hsol.smooth_ω.deriv_t_xMode ht k y,
    xMode_const_mul, hsol.smooth_ω.xMode_dxFun ht k y,
    xMode_const_mul, hsol.smooth_φ.xMode_dxFun ht k y,
    xMode_const_mul, hsol.smooth_ω.xMode_lap2D ht k y,
    xMode_advect2D_gradPerp hsol.smooth_φ hsol.smooth_ω ht k y,
    hsol.smooth_θ.xMode_dxFun ht k y] at hpde
  push_cast at hpde; linear_combination hpde

private theorem IsPoiseuilleNSBSolution.temp_xMode {D : VerticalDomain} {ν μ m : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    {t : ℝ} (ht : 0 ≤ t) (k : ℤ) {y : ℝ} (hy : y ∈ D.domainSet) :
    deriv (fun s ↦ xMode (θ s) k y) t +
      Complex.I * (k : ℂ) * ((y : ℂ) ^ 2) * xMode (θ t) k y +
      modeAdvect (xMode (φ t)) (xMode (θ t)) k y -
      (μ : ℂ) * modeLap k (xMode (θ t) k) y = 0 := by
  have ht' := neg_half_lt_of_nonneg ht
  have hφ1 : SmoothOrder 1 φ :=
    (smoothOrder_three_of_smoothPeriodicField hsol.smooth_φ).of_le (by omega)
  have hθ1 : SmoothOrder 1 θ :=
    (smoothOrder_three_of_smoothPeriodicField hsol.smooth_θ).of_le (by omega)
  let g₁ : Torus2Pi → ℝ → ℝ := fun x y' ↦ deriv (fun s ↦ θ s x y') t
  let g₂ : Torus2Pi → ℝ → ℝ := fun x y' ↦ y ^ 2 * dxFun (fun x' ↦ θ t x' y') x
  let g₃ : Torus2Pi → ℝ → ℝ := fun x y' ↦ advect2D (gradPerp (φ t)) (θ t) x y'
  let g₄ : Torus2Pi → ℝ → ℝ := fun x y' ↦ μ * lap2D (θ t) x y'
  have hc1 : Continuous (fun x ↦ g₁ x y) := hsol.smooth_θ.cont_dt_x ht y
  have hc2 : Continuous (fun x ↦ g₂ x y) := continuous_const.mul (hsol.smooth_θ.cont_dx_x ht y)
  have hc3 : Continuous (fun x ↦ g₃ x y) := cont_advect2D_gradPerp_x hφ1 hθ1 ht' y
  have hc4 : Continuous (fun x ↦ g₄ x y) := continuous_const.mul (hsol.smooth_θ.cont_lap2D_x ht y)
  have hc12 : Continuous (fun x ↦ g₁ x y + g₂ x y) := hc1.add hc2
  have hc123 : Continuous (fun x ↦ (g₁ x y + g₂ x y) + g₃ x y) := hc12.add hc3
  have hpde := xMode_congr_x (y := y)
    (f₁ := fun x y' ↦ ((g₁ x y' + g₂ x y') + g₃ x y') - g₄ x y')
    (f₂ := fun _ _ ↦ 0)
    (fun x ↦ by
      have hv := hsol.temp_eq t ht x y hy
      rwa [show advect2D (u t) (θ t) x y = advect2D (gradPerp (φ t)) (θ t) x y by
        simp [advect2D_apply, hsol.vel_eq t ht x y hy]] at hv) k
  rw [xMode_eq_zero_of_forall_zero (f := fun _ _ ↦ 0) (fun _ ↦ rfl) k,
    xMode_sub_of_cont (f₁ := fun x y' ↦ (g₁ x y' + g₂ x y') + g₃ x y') (f₂ := g₄) hc123 hc4,
    xMode_add_of_cont (f₁ := fun x y' ↦ g₁ x y' + g₂ x y') (f₂ := g₃) hc12 hc3,
    xMode_add_of_cont (f₁ := g₁) (f₂ := g₂) hc1 hc2] at hpde
  dsimp only [g₁, g₂, g₃, g₄] at hpde
  rw [← hsol.smooth_θ.deriv_t_xMode ht k y,
    xMode_const_mul, hsol.smooth_θ.xMode_dxFun ht k y,
    xMode_advect2D_gradPerp hsol.smooth_φ hsol.smooth_θ ht k y,
    xMode_const_mul, hsol.smooth_θ.xMode_lap2D ht k y] at hpde
  push_cast at hpde; linear_combination hpde

/-- Vertical differentiability of the zero-mode stream function `φ_0(t, ·)`. -/
theorem IsPoiseuilleNSBSolution.diff_φ0 {D : VerticalDomain} {ν μ m : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ) {t : ℝ} (ht : 0 ≤ t) :
    Differentiable ℝ (zeroModeReal (φ t)) :=
  hsol.smooth_φ.differentiable_zeroModeReal ht

/-- Vertical differentiability of the zero-mode horizontal velocity `u_0^1(t, ·)`. -/
theorem IsPoiseuilleNSBSolution.diff_u01 {D : VerticalDomain} {ν μ m : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ) {t : ℝ} (ht : 0 ≤ t) :
    Differentiable ℝ (zeroModeReal (fun x y ↦ (u t x y).1)) :=
  hsol.smooth_u1.differentiable_zeroModeReal ht

/-- Biot-Savart zero-mode relation `u_0^1(t, y) = -∂_y φ_0(t, y)` on `D`. -/
theorem IsPoiseuilleNSBSolution.u01_eq_neg_dy_φ0 {D : VerticalDomain} {ν μ m : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    {t : ℝ} (ht : 0 ≤ t) {y : ℝ} (hy : y ∈ D.domainSet) :
    zeroModeReal (fun x y' ↦ (u t x y').1) y = -dyFun (zeroModeReal (φ t)) y := by
  have heq : (fun x : Torus2Pi ↦ (u t x y).1) = fun x ↦ -dyFun (fun z ↦ φ t x z) y := by
    ext x; simp [hsol.vel_eq t ht x y hy, gradPerp_apply]
  rw [zeroModeReal_def, heq, integral_neg, ← zeroModeReal_def,
    ← hsol.smooth_φ.dyFun_zeroModeReal ht y]

/-- Complex zero-mode stream derivative `∂_y φ_0(t, y) = -u_0^1(t, y)` on `D`. -/
theorem IsPoiseuilleNSBSolution.dy_xMode_zero_φ {D : VerticalDomain} {ν μ m : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    {t : ℝ} (ht : 0 ≤ t) {y : ℝ} (hy : y ∈ D.domainSet) :
    dyFun (xMode (φ t) 0) y = (-(zeroModeReal (fun x y' ↦ (u t x y').1) y) : ℂ) := by
  rw [hsol.smooth_φ.dyFun_xMode ht 0 y, xMode_zero_eq_zeroModeReal,
    ← hsol.smooth_φ.dyFun_zeroModeReal ht y, hsol.u01_eq_neg_dy_φ0 ht hy]
  push_cast; ring

/-- Zero-mode vorticity-velocity relation `∂_y u_0^1(t, y) = -ω_0(t, y)` on `D`. -/
theorem IsPoiseuilleNSBSolution.dy_u01_eq_neg_ω0 {D : VerticalDomain} {ν μ m : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    {t : ℝ} (ht : 0 ≤ t) {y : ℝ} (hy : y ∈ D.domainSet) :
    dyFun (zeroModeReal (fun x y' ↦ (u t x y').1)) y = -zeroModeReal (ω t) y := by
  have hd_u : Differentiable ℝ (zeroModeReal (fun x y' ↦ (u t x y').1)) := hsol.diff_u01 ht
  have hd_φ : Differentiable ℝ (fun y' ↦ -dyFun (zeroModeReal (φ t)) y') :=
    (hsol.smooth_φ.differentiable_dyFun_zeroModeReal ht).neg
  have h1 := deriv_eq_of_eqOn_domainSet D hd_u hd_φ
    (fun y' hy' ↦ hsol.u01_eq_neg_dy_φ0 ht hy') hy
  have hfn_neg : (fun y' ↦ -dyFun (zeroModeReal (φ t)) y') = -deriv (zeroModeReal (φ t)) := by
    ext y'; simp
  rw [dyFun_apply, h1, hfn_neg, deriv.neg, ← dyyFun_apply]
  have hp0 := congrArg Complex.re (hsol.poisson_xMode ht 0 hy)
  simp only [modeLap_apply, Int.cast_zero, Complex.ofReal_zero, zero_pow two_ne_zero, zero_mul,
    sub_zero, xMode_zero_eq_zeroModeReal, Complex.ofReal_re] at hp0
  rw [hsol.smooth_φ.dyyFun_xMode ht 0 y, xMode_zero_eq_zeroModeReal, Complex.ofReal_re,
    ← hsol.smooth_φ.dyyFun_zeroModeReal ht y] at hp0
  rw [hp0]

/-- Homogeneous Dirichlet boundary condition `φ_0(t, y) = 0` on `∂D`. -/
theorem IsPoiseuilleNSBSolution.bdry_φ0 {D : VerticalDomain} {ν μ m : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    {t : ℝ} (_ht : 0 ≤ t) {y : ℝ} (hy : y ∈ D.boundarySet) :
    zeroModeReal (φ t) y = 0 :=
  zeroModeReal_eq_zero_of_forall_zero fun x ↦ hsol.bdry_φ t x y hy

/-- Navier-slip zero-mode boundary condition `∂_y u_0^1(t, y) = 0` on `∂D`. -/
theorem IsPoiseuilleNSBSolution.bdry_dy_u01 {D : VerticalDomain} {ν μ m : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    {t : ℝ} (ht : 0 ≤ t) {y : ℝ} (hy : y ∈ D.boundarySet) :
    dyFun (zeroModeReal (fun x y' ↦ (u t x y').1)) y = 0 := by
  rw [hsol.dy_u01_eq_neg_ω0 ht (D.boundarySet_subset_domainSet hy),
    zeroModeReal_eq_zero_of_forall_zero fun x ↦ hsol.bdry_ω t x y hy, neg_zero]

private theorem dxFun_eq_zero_of_forall_zero {g : Torus2Pi → ℝ} (hg : ∀ x, g x = 0)
    (x : Torus2Pi) : dxFun g x = 0 := by
  rw [dxFun_apply]; simp [hg]

private theorem dxxFun_eq_zero_of_forall_zero {g : Torus2Pi → ℝ} (hg : ∀ x, g x = 0)
    (x : Torus2Pi) : dxxFun g x = 0 := by
  rw [dxxFun_apply]; exact dxFun_eq_zero_of_forall_zero (dxFun_eq_zero_of_forall_zero hg) x

/-- Classical `ZeroModeRegular` regularity and boundary compatibility `ω_0 = ∂_{yy} ω_0 = 0` on
`∂D` for `ω_0(t, ·)`. -/
theorem IsPoiseuilleNSBSolution.reg_ω0 {D : VerticalDomain} {ν μ m : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ) (hν : ν ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ZeroModeRegular D (zeroModeReal (ω t)) where
  toZeroModeDecay := hsol.decay_ω0 t ht
  diff_g := hsol.smooth_ω.differentiable_zeroModeReal ht
  diff_dy := hsol.smooth_ω.differentiable_dyFun_zeroModeReal ht
  diff_dyy := hsol.smooth_ω.differentiable_dyyFun_zeroModeReal ht
  bdry_zero _ hy := zeroModeReal_eq_zero_of_forall_zero fun x ↦ hsol.bdry_ω t x _ hy
  bdry_dyy_zero y hy := by
    rw [hsol.smooth_ω.dyyFun_zeroModeReal ht y]
    refine zeroModeReal_eq_zero_of_forall_zero fun x ↦ ?_
    have hy_dom := D.boundarySet_subset_domainSet hy
    have hvort := hsol.vort_eq t ht x y hy_dom
    have hdt : deriv (fun s ↦ ω s x y) t = 0 := by
      simp [show (fun s ↦ ω s x y) = fun _ ↦ 0 from funext fun s ↦ hsol.bdry_ω s x y hy]
    have hdx_ω := dxFun_eq_zero_of_forall_zero (fun x' ↦ hsol.bdry_ω t x' y hy) x
    have hdxx_ω := dxxFun_eq_zero_of_forall_zero (fun x' ↦ hsol.bdry_ω t x' y hy) x
    have hdx_φ := dxFun_eq_zero_of_forall_zero (fun x' ↦ hsol.bdry_φ t x' y hy) x
    have hdx_θ := dxFun_eq_zero_of_forall_zero (fun x' ↦ hsol.bdry_θ t x' y hy) x
    have hu2 : (u t x y).2 = 0 := by rw [hsol.vel_eq t ht x y hy_dom, gradPerp_apply, hdx_φ]
    have hadv : advect2D (u t) (ω t) x y = 0 := by
      rw [advect2D_apply, hdx_ω, hu2, mul_zero, zero_mul, add_zero]
    rw [hdt, hdx_ω, hdx_φ, hdx_θ, hadv, lap2D_apply, hdxx_ω, zero_add] at hvort
    exact (mul_eq_zero.mp (by linarith : ν * dyyFun (fun z ↦ ω t x z) y = 0)).resolve_left hν

/-- Classical `ZeroModeRegular` regularity and boundary compatibility `θ_0 = ∂_{yy} θ_0 = 0` on
`∂D` for `θ_0(t, ·)`. -/
theorem IsPoiseuilleNSBSolution.reg_θ0 {D : VerticalDomain} {ν μ m : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ) (hμ : μ ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ZeroModeRegular D (zeroModeReal (θ t)) where
  toZeroModeDecay := hsol.decay_θ0 t ht
  diff_g := hsol.smooth_θ.differentiable_zeroModeReal ht
  diff_dy := hsol.smooth_θ.differentiable_dyFun_zeroModeReal ht
  diff_dyy := hsol.smooth_θ.differentiable_dyyFun_zeroModeReal ht
  bdry_zero _ hy := zeroModeReal_eq_zero_of_forall_zero fun x ↦ hsol.bdry_θ t x _ hy
  bdry_dyy_zero y hy := by
    rw [hsol.smooth_θ.dyyFun_zeroModeReal ht y]
    refine zeroModeReal_eq_zero_of_forall_zero fun x ↦ ?_
    have hy_dom := D.boundarySet_subset_domainSet hy
    have htemp := hsol.temp_eq t ht x y hy_dom
    have hdt : deriv (fun s ↦ θ s x y) t = 0 := by
      simp [show (fun s ↦ θ s x y) = fun _ ↦ 0 from funext fun s ↦ hsol.bdry_θ s x y hy]
    have hdx_θ := dxFun_eq_zero_of_forall_zero (fun x' ↦ hsol.bdry_θ t x' y hy) x
    have hdxx_θ := dxxFun_eq_zero_of_forall_zero (fun x' ↦ hsol.bdry_θ t x' y hy) x
    have hdx_φ := dxFun_eq_zero_of_forall_zero (fun x' ↦ hsol.bdry_φ t x' y hy) x
    have hu2 : (u t x y).2 = 0 := by rw [hsol.vel_eq t ht x y hy_dom, gradPerp_apply, hdx_φ]
    have hadv : advect2D (u t) (θ t) x y = 0 := by
      rw [advect2D_apply, hdx_θ, hu2, mul_zero, zero_mul, add_zero]
    rw [hdt, hdx_θ, hadv, lap2D_apply, hdxx_θ, zero_add] at htemp
    exact (mul_eq_zero.mp (by linarith : μ * dyyFun (fun z ↦ θ t x z) y = 0)).resolve_left hμ

/-- Zero-mode horizontal velocity equation `\eqref{zero}_1`:
`∂_t u_0^1 - ν ∂_{yy} u_0^1 = (∇^⊥ φ · ∇ ∂_y φ)_0` on `t ≥ 0, y ∈ D`. -/
theorem IsPoiseuilleNSBSolution.u01_eq {D : VerticalDomain} {ν μ m : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    {t : ℝ} (ht : 0 ≤ t) {y : ℝ} (hy : y ∈ D.domainSet) :
    deriv (fun s ↦ zeroModeReal (fun x y' ↦ (u s x y').1) y) t -
      ν * dyyFun (zeroModeReal (fun x y' ↦ (u t x y').1)) y =
      (modeAdvect (xMode (φ t)) (fun l ↦ dyFun (xMode (φ t) l)) 0 y).re := by
  obtain ⟨p, hp_smooth, hp_eq⟩ := hsol.horiz_mom_eq
  set u₁ : ℝ → Torus2Pi → ℝ → ℝ := fun s x y' ↦ (u s x y').1
  have ht' := neg_half_lt_of_nonneg ht
  have hu₁ := smoothOrder_three_of_smoothPeriodicField hsol.smooth_u1
  have hφ := smoothOrder_three_of_smoothPeriodicField hsol.smooth_φ
  have hadv_eq : ∀ x : Torus2Pi,
      advect2D (u t) (u₁ t) x y = -advect2D (gradPerp (φ t)) (dyField φ t) x y := by
    intro x
    have hvel := hsol.vel_eq t ht x y hy
    have hdx_u1 : dxFun (fun x' ↦ u₁ t x' y) x = -dxFun (fun x' ↦ dyField φ t x' y) x := by
      have hfn : (fun x' : Torus2Pi ↦ u₁ t x' y) = fun x' ↦ -dyField φ t x' y := by
        ext x'; simp [u₁, hsol.vel_eq t ht x' y hy, gradPerp_apply, dyField]
      rw [hfn, dxFun_apply, dxFun_apply]
      have hfn2 : (fun s : ℝ ↦ -dyField φ t (x + (s : Torus2Pi)) y) =
          -(fun s : ℝ ↦ dyField φ t (x + (s : Torus2Pi)) y) := rfl
      rw [hfn2, deriv.neg]
    have hdy_u1 : dyFun (fun y' ↦ u₁ t x y') y = -dyFun (fun y' ↦ dyField φ t x y') y := by
      have hd1 : Differentiable ℝ (fun y' ↦ u₁ t x y') := hu₁.differentiable_y ht' x
      have hd2 : Differentiable ℝ (fun y' ↦ dyField φ t x y') := hφ.dy.differentiable_y ht' x
      have heq_y : ∀ y' ∈ D.domainSet, u₁ t x y' = (-fun z ↦ dyField φ t x z) y' := by
        intro y' hy'; simp [u₁, hsol.vel_eq t ht x y' hy', gradPerp_apply, dyField]
      rw [dyFun_apply, deriv_eq_of_eqOn_domainSet D hd1 hd2.neg heq_y hy, deriv.neg, dyFun_apply]
    rw [advect2D_apply, hvel, gradPerp_apply, hdx_u1, hdy_u1, advect2D_apply, gradPerp_apply]
    ring
  have hφ1 : SmoothOrder 1 φ := hφ.of_le (by omega)
  have hφdy1 : SmoothOrder 1 (dyField φ) := hφ.dy.of_le (by omega)
  let q₁ : Torus2Pi → ℝ → ℝ := fun x y' ↦ deriv (fun s ↦ u₁ s x y') t
  let q₂ : Torus2Pi → ℝ → ℝ := fun x y' ↦ y ^ 2 * dxFun (fun x' ↦ u₁ t x' y') x
  let q₃ : Torus2Pi → ℝ → ℝ := fun x y' ↦ (2 * y) * dxFun (fun x' ↦ φ t x' y') x
  let q₄ : Torus2Pi → ℝ → ℝ := fun x y' ↦ (-1 : ℝ) * advect2D (gradPerp (φ t)) (dyField φ t) x y'
  let q₅ : Torus2Pi → ℝ → ℝ := fun x y' ↦ dxFun (fun x' ↦ p t x' y') x
  let q₆ : Torus2Pi → ℝ → ℝ := fun x y' ↦ ν * lap2D (u₁ t) x y'
  have hc1 : Continuous (fun x ↦ q₁ x y) := hsol.smooth_u1.cont_dt_x ht y
  have hc2 : Continuous (fun x ↦ q₂ x y) := continuous_const.mul (hsol.smooth_u1.cont_dx_x ht y)
  have hc3 : Continuous (fun x ↦ q₃ x y) :=
    continuous_const.mul (hsol.smooth_φ.cont_dx_x ht y)
  have hc4 : Continuous (fun x ↦ q₄ x y) :=
    continuous_const.mul (cont_advect2D_gradPerp_x hφ1 hφdy1 ht' y)
  have hc5 : Continuous (fun x ↦ q₅ x y) := hp_smooth.cont_dx_x ht y
  have hc6 : Continuous (fun x ↦ q₆ x y) := continuous_const.mul (hsol.smooth_u1.cont_lap2D_x ht y)
  have hc12 : Continuous (fun x ↦ q₁ x y + q₂ x y) := hc1.add hc2
  have hc123 : Continuous (fun x ↦ (q₁ x y + q₂ x y) + q₃ x y) := hc12.add hc3
  have hc1234 : Continuous (fun x ↦ ((q₁ x y + q₂ x y) + q₃ x y) + q₄ x y) := hc123.add hc4
  have hc12345 : Continuous (fun x ↦ (((q₁ x y + q₂ x y) + q₃ x y) + q₄ x y) + q₅ x y) :=
    hc1234.add hc5
  have hpde := xMode_congr_x (y := y)
    (f₁ := fun x y' ↦ ((((q₁ x y' + q₂ x y') + q₃ x y') + q₄ x y') + q₅ x y') - q₆ x y')
    (f₂ := fun _ _ ↦ 0)
    (fun x ↦ by
      have hm := hp_eq t ht x y hy
      have hu2 : (u t x y).2 = dxFun (fun x' ↦ φ t x' y) x := by
        simp [hsol.vel_eq t ht x y hy, gradPerp_apply]
      have hadv := hadv_eq x
      dsimp only [q₁, q₂, q₃, q₄, q₅, q₆, u₁] at hadv ⊢
      rw [hu2, hadv] at hm
      linear_combination hm) 0
  rw [xMode_eq_zero_of_forall_zero (f := fun _ _ ↦ 0) (fun _ ↦ rfl) 0,
    xMode_sub_of_cont (f₁ := fun x y' ↦ (((q₁ x y' + q₂ x y') + q₃ x y') + q₄ x y') + q₅ x y')
      (f₂ := q₆) hc12345 hc6,
    xMode_add_of_cont (f₁ := fun x y' ↦ ((q₁ x y' + q₂ x y') + q₃ x y') + q₄ x y')
      (f₂ := q₅) hc1234 hc5,
    xMode_add_of_cont (f₁ := fun x y' ↦ (q₁ x y' + q₂ x y') + q₃ x y')
      (f₂ := q₄) hc123 hc4,
    xMode_add_of_cont (f₁ := fun x y' ↦ q₁ x y' + q₂ x y') (f₂ := q₃) hc12 hc3,
    xMode_add_of_cont (f₁ := q₁) (f₂ := q₂) hc1 hc2] at hpde
  dsimp only [q₁, q₂, q₃, q₄, q₅, q₆] at hpde
  rw [← hsol.smooth_u1.deriv_t_xMode ht 0 y,
    xMode_const_mul, hsol.smooth_u1.xMode_dxFun ht 0 y,
    xMode_const_mul, hsol.smooth_φ.xMode_dxFun ht 0 y,
    xMode_const_mul,
    xMode_advect2D_gradPerp_of_smoothOrder1 hφ1 hφdy1 ht' 0 y,
    hp_smooth.xMode_dxFun ht 0 y,
    xMode_const_mul, hsol.smooth_u1.xMode_lap2D ht 0 y] at hpde
  have h0 := congrArg Complex.re hpde
  have hdt : (deriv (fun s ↦ xMode (u₁ s) 0 y) t).re =
      deriv (fun s ↦ zeroModeReal (u₁ s) y) t := by
    rw [hsol.smooth_u1.deriv_t_xMode ht 0 y, hsol.smooth_u1.deriv_t_zeroModeReal ht y,
      xMode_zero_eq_zeroModeReal, Complex.ofReal_re]
  have hlap : (modeLap 0 (xMode (u₁ t) 0) y).re = dyyFun (zeroModeReal (u₁ t)) y := by
    rw [modeLap_apply, Int.cast_zero, Complex.ofReal_zero, zero_pow two_ne_zero, zero_mul,
      sub_zero, hsol.smooth_u1.dyyFun_xMode ht 0 y, hsol.smooth_u1.dyyFun_zeroModeReal ht y,
      xMode_zero_eq_zeroModeReal, Complex.ofReal_re]
  have hdy_eq : xMode (dyField φ t) = fun l ↦ dyFun (xMode (φ t) l) := by
    ext l z; exact (hsol.smooth_φ.dyFun_xMode ht l z).symm
  rw [hdy_eq] at h0
  simp only [Int.cast_zero, mul_zero, zero_mul, add_zero, Complex.ofReal_neg, Complex.ofReal_one,
    neg_one_mul, Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero, Complex.zero_re] at h0
  rw [hdt, hlap] at h0
  linarith

/-- Zero-mode vorticity equation `\eqref{zero}_2`:
`∂_t ω_0 - ν ∂_{yy} ω_0 = -(∇^⊥ φ · ∇ω)_0` on `t ≥ 0, y ∈ D`. -/
theorem IsPoiseuilleNSBSolution.ω0_eq {D : VerticalDomain} {ν μ m : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    {t : ℝ} (ht : 0 ≤ t) {y : ℝ} (hy : y ∈ D.domainSet) :
    deriv (fun s ↦ zeroModeReal (ω s) y) t - ν * dyyFun (zeroModeReal (ω t)) y =
      -(modeAdvect (xMode (φ t)) (xMode (ω t)) 0 y).re := by
  have h0 := congrArg Complex.re (hsol.vort_xMode ht 0 hy)
  have hdt : (deriv (fun s ↦ xMode (ω s) 0 y) t).re = deriv (fun s ↦ zeroModeReal (ω s) y) t := by
    rw [hsol.smooth_ω.deriv_t_xMode ht 0 y, hsol.smooth_ω.deriv_t_zeroModeReal ht y,
      xMode_zero_eq_zeroModeReal, Complex.ofReal_re]
  have hlap : (modeLap 0 (xMode (ω t) 0) y).re = dyyFun (zeroModeReal (ω t)) y := by
    rw [modeLap_apply, Int.cast_zero, Complex.ofReal_zero, zero_pow two_ne_zero, zero_mul,
      sub_zero, hsol.smooth_ω.dyyFun_xMode ht 0 y, hsol.smooth_ω.dyyFun_zeroModeReal ht y,
      xMode_zero_eq_zeroModeReal, Complex.ofReal_re]
  simp only [Int.cast_zero, mul_zero, zero_mul, add_zero, sub_zero, Complex.add_re,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at h0
  rw [hdt, hlap] at h0
  linarith

/-- Zero-mode temperature equation `\eqref{zero}_3`:
`∂_t θ_0 - μ ∂_{yy} θ_0 = -(∇^⊥ φ · ∇θ)_0` on `t ≥ 0, y ∈ D`. -/
theorem IsPoiseuilleNSBSolution.θ0_eq {D : VerticalDomain} {ν μ m : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    {t : ℝ} (ht : 0 ≤ t) {y : ℝ} (hy : y ∈ D.domainSet) :
    deriv (fun s ↦ zeroModeReal (θ s) y) t - μ * dyyFun (zeroModeReal (θ t)) y =
      -(modeAdvect (xMode (φ t)) (xMode (θ t)) 0 y).re := by
  have h0 := congrArg Complex.re (hsol.temp_xMode ht 0 hy)
  have hdt : (deriv (fun s ↦ xMode (θ s) 0 y) t).re = deriv (fun s ↦ zeroModeReal (θ s) y) t := by
    rw [hsol.smooth_θ.deriv_t_xMode ht 0 y, hsol.smooth_θ.deriv_t_zeroModeReal ht y,
      xMode_zero_eq_zeroModeReal, Complex.ofReal_re]
  have hlap : (modeLap 0 (xMode (θ t) 0) y).re = dyyFun (zeroModeReal (θ t)) y := by
    rw [modeLap_apply, Int.cast_zero, Complex.ofReal_zero, zero_pow two_ne_zero, zero_mul,
      sub_zero, hsol.smooth_θ.dyyFun_xMode ht 0 y, hsol.smooth_θ.dyyFun_zeroModeReal ht y,
      xMode_zero_eq_zeroModeReal, Complex.ofReal_re]
  simp only [Int.cast_zero, mul_zero, zero_mul, add_zero, sub_zero, Complex.add_re,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at h0
  rw [hdt, hlap] at h0
  linarith

/-- Vertical differentiability of `y ↦ ∂_t ω_0(t, y)`. -/
theorem IsPoiseuilleNSBSolution.diff_dt_ω0 {D : VerticalDomain} {ν μ m : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ) {t : ℝ} (ht : 0 ≤ t) :
    Differentiable ℝ (fun y ↦ deriv (fun s ↦ zeroModeReal (ω s) y) t) :=
  hsol.smooth_ω.differentiable_dt_zeroModeReal ht

/-- Commutation `∂_t ∂_y ω_0 = ∂_y ∂_t ω_0` on `t ≥ 0`. -/
theorem IsPoiseuilleNSBSolution.dt_dy_ω0 {D : VerticalDomain} {ν μ m : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    deriv (fun s ↦ dyFun (zeroModeReal (ω s)) y) t =
      dyFun (fun y' ↦ deriv (fun s ↦ zeroModeReal (ω s) y') t) y :=
  hsol.smooth_ω.dt_dy_zeroModeReal ht y

/-- Vertical differentiability of `y ↦ ∂_t θ_0(t, y)`. -/
theorem IsPoiseuilleNSBSolution.diff_dt_θ0 {D : VerticalDomain} {ν μ m : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ) {t : ℝ} (ht : 0 ≤ t) :
    Differentiable ℝ (fun y ↦ deriv (fun s ↦ zeroModeReal (θ s) y) t) :=
  hsol.smooth_θ.differentiable_dt_zeroModeReal ht

/-- Commutation `∂_t ∂_y θ_0 = ∂_y ∂_t θ_0` on `t ≥ 0`. -/
theorem IsPoiseuilleNSBSolution.dt_dy_θ0 {D : VerticalDomain} {ν μ m : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    deriv (fun s ↦ dyFun (zeroModeReal (θ s)) y) t =
      dyFun (fun y' ↦ deriv (fun s ↦ zeroModeReal (θ s) y') t) y :=
  hsol.smooth_θ.dt_dy_zeroModeReal ht y

/-- Every nonzero horizontal Fourier mode `k ≠ 0` of a classical solution `IsPoiseuilleNSBSolution`
of `\eqref{1.3}` satisfies `IsSingleModeEvolution` (`\eqref{4.1}`). -/
theorem IsPoiseuilleNSBSolution.isSingleModeEvolution {D : VerticalDomain} {ν μ m : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ) {k : ℤ} (hk : k ≠ 0) :
    IsSingleModeEvolution D ν μ k
      (fun t ↦ xMode (ω t) k)
      (fun t ↦ xMode (φ t) k)
      (fun t ↦ xMode (θ t) k)
      (fun t ↦ modeAdvect (xMode (φ t)) (xMode (ω t)) k)
      (fun t ↦ modeAdvect (xMode (φ t)) (xMode (θ t)) k) where
  hk := hk
  reg_ω t ht :=
    { toModeProfileDecay := hsol.decay_ω t ht k hk
      diff_g := hsol.smooth_ω.differentiable_xMode ht k
      diff_dy := hsol.smooth_ω.differentiable_dyFun_xMode ht k
      bdry_zero := fun y hy ↦ xMode_eq_zero_of_forall_zero (fun x ↦ hsol.bdry_ω t x y hy) k }
  reg_φ t ht :=
    { toModeProfileDecay := hsol.decay_φ t ht k hk
      diff_g := hsol.smooth_φ.differentiable_xMode ht k
      diff_dy := hsol.smooth_φ.differentiable_dyFun_xMode ht k
      bdry_zero := fun y hy ↦ xMode_eq_zero_of_forall_zero (fun x ↦ hsol.bdry_φ t x y hy) k }
  reg_θ t ht :=
    { toModeProfileDecay := hsol.decay_θ t ht k hk
      diff_g := hsol.smooth_θ.differentiable_xMode ht k
      diff_dy := hsol.smooth_θ.differentiable_dyFun_xMode ht k
      bdry_zero := fun y hy ↦ xMode_eq_zero_of_forall_zero (fun x ↦ hsol.bdry_θ t x y hy) k }
  poisson_eq t ht y hy := hsol.poisson_xMode ht k hy
  vort_mode_eq t ht y hy := hsol.vort_xMode ht k hy
  temp_mode_eq t ht y hy := hsol.temp_xMode ht k hy
  diff_Nω _ ht := differentiable_modeAdvect hsol.smooth_φ hsol.smooth_ω ht k
  diff_Nθ _ ht := differentiable_modeAdvect hsol.smooth_φ hsol.smooth_θ ht k
  bdry_Nω t _ y hy := by
    have hfn : (fun l : ℤ ↦ modeAdvectTerm (xMode (φ t)) (xMode (ω t)) k l y) = fun _ ↦ 0 := by
      ext l
      rw [modeAdvectTerm_apply,
        xMode_eq_zero_of_forall_zero (fun x ↦ hsol.bdry_ω t x y hy) l,
        xMode_eq_zero_of_forall_zero (fun x ↦ hsol.bdry_φ t x y hy) (k - l)]
      simp
    rw [modeAdvect_def, hfn, tsum_zero]
  bdry_Nθ t _ y hy := by
    have hfn : (fun l : ℤ ↦ modeAdvectTerm (xMode (φ t)) (xMode (θ t)) k l y) = fun _ ↦ 0 := by
      ext l
      rw [modeAdvectTerm_apply,
        xMode_eq_zero_of_forall_zero (fun x ↦ hsol.bdry_θ t x y hy) l,
        xMode_eq_zero_of_forall_zero (fun x ↦ hsol.bdry_φ t x y hy) (k - l)]
      simp
    rw [modeAdvect_def, hfn, tsum_zero]
  memLp_Nω t ht := (hsol.memLp_advect_ω t ht k hk).1
  memLp_dy_Nω t ht := (hsol.memLp_advect_ω t ht k hk).2
  memLp_Nθ t ht := (hsol.memLp_advect_θ t ht k hk).1
  memLp_dy_Nθ t ht := (hsol.memLp_advect_θ t ht k hk).2
  time_θ := hsol.time_θ k hk
  time_dy_θ := hsol.time_dy_θ k hk
  time_y_θ := hsol.time_y_θ k hk
  time_ω := hsol.time_ω k hk
  time_dy_ω := hsol.time_dy_ω k hk
  time_y_ω := hsol.time_y_ω k hk
  time_φ := hsol.time_φ k hk
  time_dy_φ := hsol.time_dy_φ k hk
  bdry_dt_θ t _ y hy := by
    have hfn : (fun s ↦ xMode (θ s) k y) = fun _ ↦ 0 :=
      funext fun s ↦ xMode_eq_zero_of_forall_zero (fun x ↦ hsol.bdry_θ s x y hy) k
    simp [hfn]
  bdry_dt_ω t _ y hy := by
    have hfn : (fun s ↦ xMode (ω s) k y) = fun _ ↦ 0 :=
      funext fun s ↦ xMode_eq_zero_of_forall_zero (fun x ↦ hsol.bdry_ω s x y hy) k
    simp [hfn]
  bdry_dt_φ t _ y hy := by
    have hfn : (fun s ↦ xMode (φ s) k y) = fun _ ↦ 0 :=
      funext fun s ↦ xMode_eq_zero_of_forall_zero (fun x ↦ hsol.bdry_φ s x y hy) k
    simp [hfn]
  diff_dt_θ _ ht := hsol.smooth_θ.differentiable_dt_xMode ht k
  dt_dy_θ _ ht y := hsol.smooth_θ.dt_dy_xMode ht k y
  diff_dt_ω _ ht := hsol.smooth_ω.differentiable_dt_xMode ht k
  dt_dy_ω _ ht y := hsol.smooth_ω.dt_dy_xMode ht k y
  diff_dt_φ _ ht := hsol.smooth_φ.differentiable_dt_xMode ht k
  diff_dy_dt_φ _ ht := hsol.smooth_φ.differentiable_dy_dt_xMode ht k
  memLp_dyy_dt_φ t ht := hsol.memLp_dyy_dt_φ t ht k hk
  dt_dy_φ _ ht y := hsol.smooth_φ.dt_dy_xMode ht k y
  dt_poisson_eq t ht y hy := by
    have hφ := smoothOrder_three_of_smoothPeriodicField hsol.smooth_φ
    have hω := smoothOrder_three_of_smoothPeriodicField hsol.smooth_ω
    have ht' := neg_half_lt_of_nonneg ht
    have hdyy_ev : (fun s ↦ dyyFun (xMode (φ s) k) y) =ᶠ[𝓝 t]
        fun s ↦ xMode (dyField (dyField φ) s) k y := by
      filter_upwards [isOpen_gt_neg_half.mem_nhds ht'] with s hs
      have hfn : deriv (xMode (φ s) k) = xMode (dyField φ s) k :=
        funext fun z ↦ ((hφ.of_le (by omega)).hasDerivAt_y_xMode hs k z).deriv
      rw [dyyFun_apply, hfn, ((hφ.dy.of_le (by omega)).hasDerivAt_y_xMode hs k y).deriv]
    have hd_dyy : HasDerivAt (fun s ↦ dyyFun (xMode (φ s) k) y)
        (dyyFun (fun y' ↦ deriv (fun s ↦ xMode (φ s) k y') t) y) t := by
      have hd0 := (hφ.dy.dy.hasDerivAt_t_xMode ht' k y).congr_of_eventuallyEq hdyy_ev
      have hev1 : (fun s ↦ dyFun (xMode (dyField φ s) k) y) =ᶠ[𝓝 t]
          fun s ↦ xMode (dyField (dyField φ) s) k y := by
        filter_upwards [isOpen_gt_neg_half.mem_nhds ht'] with s hs
        rw [dyFun_apply]; exact ((hφ.dy.of_le (by omega)).hasDerivAt_y_xMode hs k y).deriv
      have heq_deriv : xMode (dtField (dyField (dyField φ)) t) k y =
          dyyFun (fun y' ↦ deriv (fun s ↦ xMode (φ s) k y') t) y := by
        rw [← (hφ.dy.dy.hasDerivAt_t_xMode ht' k y).deriv, ← hev1.deriv_eq,
          hφ.dy.dt_dy_xMode_aux ht' k y]
        have hfn2 : (fun y' ↦ deriv (fun s ↦ xMode (dyField φ s) k y') t) =
            fun y' ↦ deriv (fun z ↦ deriv (fun s ↦ xMode (φ s) k z) t) y' := funext fun y' ↦ by
          have hev2 : (fun s ↦ dyFun (xMode (φ s) k) y') =ᶠ[𝓝 t]
              fun s ↦ xMode (dyField φ s) k y' := by
            filter_upwards [isOpen_gt_neg_half.mem_nhds ht'] with s hs
            rw [dyFun_apply]; exact ((hφ.of_le (by omega)).hasDerivAt_y_xMode hs k y').deriv
          rw [← hev2.deriv_eq, (hφ.of_le (by omega)).dt_dy_xMode_aux ht' k y', dyFun_apply]
        rw [dyFun_apply, hfn2, ← dyyFun_apply]
      rwa [heq_deriv] at hd0
    have hd_φ : HasDerivAt (fun s ↦ xMode (φ s) k y) (deriv (fun s ↦ xMode (φ s) k y) t) t := by
      have hd := (hφ.of_le (by omega)).hasDerivAt_t_xMode ht' k y; rwa [hd.deriv]
    have hd_sub := hd_dyy.sub (hd_φ.const_mul (((k : ℝ) ^ 2 : ℂ)))
    have hd_lhs : HasDerivAt (fun s ↦ modeLap k (xMode (φ s) k) y)
        (modeLap k (fun y' ↦ deriv (fun s ↦ xMode (φ s) k y') t) y) t := by
      have hval : dyyFun (fun y' ↦ deriv (fun s ↦ xMode (φ s) k y') t) y -
          ((k : ℝ) ^ 2 : ℂ) * deriv (fun s ↦ xMode (φ s) k y) t =
          modeLap k (fun y' ↦ deriv (fun s ↦ xMode (φ s) k y') t) y :=
        (modeLap_apply k _ y).symm
      rw [hval] at hd_sub
      exact hd_sub.congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ modeLap_apply k (xMode (φ s) k) y)
    have hd_rhs : DifferentiableAt ℝ (fun s ↦ xMode (ω s) k y) t :=
      ((hω.of_le (by omega)).hasDerivAt_t_xMode ht' k y).differentiableAt
    have heq_Ici := deriv_eq_of_eqOn_Ici ht hd_lhs.differentiableAt hd_rhs
      fun s hs ↦ hsol.poisson_xMode hs k hy
    rwa [hd_lhs.deriv] at heq_Ici

end Papers.arxiv_2610_07598
