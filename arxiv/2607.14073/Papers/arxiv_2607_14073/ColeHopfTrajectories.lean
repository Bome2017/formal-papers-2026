module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Jangid, Soumyabrata Saha, Kapil
   Sharma, Jitendra Kethepalli, Benjamin Guiselin, Jacopo De Nardis, Tridib Sadhu, "An exactly
   solvable macroscopic fluctuation theory of single-file diffusion", arXiv:2607.14073 (v1),
   https://arxiv.org/abs/2607.14073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14073.Defs
public import Papers.arxiv_2607_14073.PointParticleMapping
public import TauCeti.Analysis.PDE.HeatKernel.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Cole–Hopf Solution and Optimal Trajectories for Point-Particle MFT

Formalization of the Cole–Hopf transformation reducing the coupled nonlinear point-particle MFT
PDEs to decoupled forward and backward heat equations, the Green's function explicit optimal
trajectories in both annealed and quenched ensembles, initial/final boundary conditions, and
exact time-reversal symmetries of the annealed optimal trajectories.

## Main declarations

- `heatKernel1D`, `heatKernel1D_apply`, `integral_heatKernel1D_Ioi`: one-dimensional heat kernel
  $\mathcal{G}_s(X) = (4\pi s)^{-1/2}\mathrm{e}^{-X^2/(4s)}$ specialized from
  `TauCeti.heatKernel`.
- `IsHeatSolution`, `IsBackwardHeatSolution`, `IsPointParticleMFTSolution`: forward/backward heat
  equations and coupled point-particle MFT PDEs.
- `coleHopfQ`, `coleHopfP`, `invColeHopfR`, `invColeHopfRHat`, `coleHopf_heat_iff_mft`,
  `invColeHopf_mft_iff_heat`: exact equivalence between the point-particle MFT system and the
  decoupled heat equations.
- `heaviside`, `weightV0`, `weightV1`, `weightV0Supp`, `tracerCoupling`, `currentCoupling`,
  `localHeightCoupling`: observable weights for tracer-position, integrated-current, and
  local-height.
- `calR`, `optPointHatR`, `forwardFactorAnnealed`, `forwardFactorQuenched`,
  `optPointDensityAnnealed`, `optPointDensityQuenched`, `optHardRodCoord`, `optHardRodDensity`:
  explicit Green's function solutions and parametric hard-rod trajectories.
- `optPointDensityAnnealed_solves_mft`, `optPointDensityQuenched_solves_mft`,
  `tendsto_optPointHatR_one`, `tendsto_optPointDensityQuenched_zero`: PDE and boundary verification.
- `optPointDensityAnnealed_const_timeReversal`, `coleHopfCurrent`,
  `optPointCurrent_timeReversal`, `optHardRod_tracer_timeReversal`,
  `optHardRodCoord_current_timeReversal`, `optHardRod_current_timeReversal`,
  `mass_between_tracers_at_one`, `hasDerivAt_mass_between_tracers`,
  `mass_between_tracers_const_of_continuity`, `optHardRod_current_timeReversal_fig2_nonvacuous`:
  annealed time-reversal symmetries in Lagrangian and Eulerian coordinates, including the faithful
  integrated-current Eulerian reflection $x(a j - X, 1 - s) = -x(X, s)$ and its conservation law.

## Source correspondence

- `arXiv:2607.14073v1` (`letter.tex`, Fig. 2 caption, Eqs. (6), (E.8), Optimal trajectory
  lines 120–137; `supplement.tex`, Section 3.a–3.b).

## Formalization notes

- `letter.tex` line 120 (`arXiv:2607.14073v1`): `optHardRodCoord` uses the corrected finite
  upper limit $X$ instead of the printed limit $\infty$.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14073

open MeasureTheory Set Filter Topology Real
open scoped Convolution Interval ContDiff

/-! ## Green's Function, PDE Predicates & Cole–Hopf Equivalence -/

/-- One-dimensional heat kernel $\mathcal{G}_s(X) = (4\pi s)^{-1/2}\mathrm{e}^{-X^2/(4s)}$
(`letter.tex`, Eq. (6)) defined via `TauCeti.heatKernel`. -/
def heatKernel1D (s X : ℝ) : ℝ :=
  TauCeti.heatKernel (E := ℝ) s X

theorem heatKernel1D_def (s X : ℝ) :
    heatKernel1D s X = TauCeti.heatKernel (E := ℝ) s X := by
  rw [heatKernel1D]

/-- Closed-form formula $\mathcal{G}_s(X) = (4\pi s)^{-1/2}\mathrm{e}^{-X^2/(4s)}$. -/
theorem heatKernel1D_apply (s X : ℝ) :
    heatKernel1D s X = (4 * π * s) ^ (-(1 : ℝ) / 2) * Real.exp (-X ^ 2 / (4 * s)) := by
  rw [heatKernel1D_def, TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one,
    Real.norm_eq_abs, sq_abs]

theorem heatKernel1D_pos {s : ℝ} (hs : 0 < s) (X : ℝ) : 0 < heatKernel1D s X := by
  rw [heatKernel1D_def]; exact TauCeti.heatKernel_pos hs X

@[simp]
theorem heatKernel1D_neg (s X : ℝ) : heatKernel1D s (-X) = heatKernel1D s X := by
  rw [heatKernel1D_def, heatKernel1D_def, TauCeti.heatKernel_neg]

@[simp]
theorem integral_heatKernel1D {s : ℝ} (hs : 0 < s) : ∫ X : ℝ, heatKernel1D s X = 1 := by
  simp_rw [heatKernel1D_def]; exact TauCeti.integral_heatKernel hs

/-- The 1D heat kernel solves $\partial_s \mathcal{G}_s(X) = \partial_X^2 \mathcal{G}_s(X)$ for
$s > 0$. -/
theorem hasDerivAt_heatKernel1D_time {s : ℝ} (hs : 0 < s) (X : ℝ) :
    HasDerivAt (fun t => heatKernel1D t X) (iteratedDeriv 2 (fun y => heatKernel1D s y) X) s := by
  rw [← InnerProductSpace.laplacian_eq_iteratedDeriv_real]
  simpa [heatKernel1D_def] using TauCeti.hasDerivAt_heatKernel (E := ℝ) hs X

/-- Tail integral of the unit-time heat kernel:
$\int_Y^\infty \mathcal{G}_1(u)\,\mathrm{d}u = H(Y)$. -/
theorem integral_heatKernel1D_Ioi (Y : ℝ) :
    ∫ u in Ioi Y, heatKernel1D 1 u = erfcHalf Y := by
  have hsqrt : (4 * π * 1 : ℝ) ^ (-(1 : ℝ) / 2) = 1 / (2 * √π) := by
    have h4pi : 4 * π * 1 = (2 * √π) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [h4pi, ← Real.rpow_natCast (2 * √π) 2, ← Real.rpow_mul (by positivity)]
    have hexp : ((2 : ℕ) : ℝ) * (-(1 : ℝ) / 2) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one, one_div]
  have hderiv : ∀ u ∈ Ici Y, HasDerivAt (fun x => -erfcHalf x) (heatKernel1D 1 u) u := by
    intro u _
    refine (hasDerivAt_erfcHalf u).neg.congr_deriv ?_
    rw [heatKernel1D_apply, hsqrt]
    field_simp
  have hint : IntegrableOn (heatKernel1D 1) (Ioi Y) := by
    have h_eq : heatKernel1D 1 = fun u => (4 * π * 1 : ℝ) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 4 : ℝ) * u ^ 2) := funext fun u => by rw [heatKernel1D_apply]; ring_nf
    rw [h_eq]
    exact ((integrable_exp_neg_mul_sq (b := 1 / 4) (by positivity)).const_mul _).integrableOn
  have htend : Tendsto (fun x => -erfcHalf x) atTop (𝓝 0) := by
    simpa using tendsto_erfcHalf_atTop.neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  linarith

/-- Forward 1D heat equation $\partial_s Q = \partial_X^2 Q$ on a time set $I$. -/
def IsHeatSolution (Q : ℝ → ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ X : ℝ, ∀ s ∈ I, ContDiff ℝ 2 (fun y => Q y s) ∧
    HasDerivAt (fun t => Q X t) (iteratedDeriv 2 (fun y => Q y s) X) s

theorem isHeatSolution_iff (Q : ℝ → ℝ → ℝ) (I : Set ℝ) :
    IsHeatSolution Q I ↔ ∀ X : ℝ, ∀ s ∈ I, ContDiff ℝ 2 (fun y => Q y s) ∧
      HasDerivAt (fun t => Q X t) (iteratedDeriv 2 (fun y => Q y s) X) s := by
  rw [IsHeatSolution]

/-- Backward 1D heat equation $\partial_s P = -\partial_X^2 P$ on a time set $I$. -/
def IsBackwardHeatSolution (P : ℝ → ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ X : ℝ, ∀ s ∈ I, ContDiff ℝ 2 (fun y => P y s) ∧
    HasDerivAt (fun t => P X t) (-(iteratedDeriv 2 (fun y => P y s) X)) s

theorem isBackwardHeatSolution_iff (P : ℝ → ℝ → ℝ) (I : Set ℝ) :
    IsBackwardHeatSolution P I ↔ ∀ X : ℝ, ∀ s ∈ I, ContDiff ℝ 2 (fun y => P y s) ∧
      HasDerivAt (fun t => P X t) (-(iteratedDeriv 2 (fun y => P y s) X)) s := by
  rw [IsBackwardHeatSolution]

/-- Coupled point-particle MFT equations (`supplement.tex`, Eqs. (51)–(52)):
$\partial_s r = \partial_X^2 r - 2\partial_X(r\partial_X\hat{r})$ and
$\partial_s \hat{r} = -\partial_X^2\hat{r} - (\partial_X\hat{r})^2$. -/
def IsPointParticleMFTSolution (r rHat : ℝ → ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ X : ℝ, ∀ s ∈ I,
    ContDiff ℝ 2 (fun y => r y s) ∧ ContDiff ℝ 2 (fun y => rHat y s) ∧
      HasDerivAt (fun t => r X t)
        (iteratedDeriv 2 (fun y => r y s) X -
          2 * deriv (fun y => r y s * deriv (fun z => rHat z s) y) X) s ∧
      HasDerivAt (fun t => rHat X t)
        (-(iteratedDeriv 2 (fun y => rHat y s) X) -
          (deriv (fun y => rHat y s) X) ^ 2) s

theorem isPointParticleMFTSolution_iff (r rHat : ℝ → ℝ → ℝ) (I : Set ℝ) :
    IsPointParticleMFTSolution r rHat I ↔
      ∀ X : ℝ, ∀ s ∈ I,
        ContDiff ℝ 2 (fun y => r y s) ∧ ContDiff ℝ 2 (fun y => rHat y s) ∧
          HasDerivAt (fun t => r X t)
            (iteratedDeriv 2 (fun y => r y s) X -
              2 * deriv (fun y => r y s * deriv (fun z => rHat z s) y) X) s ∧
          HasDerivAt (fun t => rHat X t)
            (-(iteratedDeriv 2 (fun y => rHat y s) X) -
              (deriv (fun y => rHat y s) X) ^ 2) s := by
  rw [IsPointParticleMFTSolution]

/-- Cole–Hopf forward field $Q(X, s) = r(X, s)\,\mathrm{e}^{-\hat{r}(X, s)}$
(`supplement.tex`, line 368). -/
def coleHopfQ (r rHat : ℝ → ℝ → ℝ) (X s : ℝ) : ℝ :=
  r X s * Real.exp (-rHat X s)

theorem coleHopfQ_def (r rHat : ℝ → ℝ → ℝ) (X s : ℝ) :
    coleHopfQ r rHat X s = r X s * Real.exp (-rHat X s) := by
  rw [coleHopfQ]

/-- Cole–Hopf backward field $P(X, s) = \mathrm{e}^{\hat{r}(X, s)}$
(`supplement.tex`, line 368). -/
def coleHopfP (rHat : ℝ → ℝ → ℝ) (X s : ℝ) : ℝ :=
  Real.exp (rHat X s)

theorem coleHopfP_def (rHat : ℝ → ℝ → ℝ) (X s : ℝ) :
    coleHopfP rHat X s = Real.exp (rHat X s) := by
  rw [coleHopfP]

theorem coleHopfP_pos (rHat : ℝ → ℝ → ℝ) (X s : ℝ) : 0 < coleHopfP rHat X s := by
  rw [coleHopfP_def]; exact Real.exp_pos _

@[simp]
theorem coleHopfQ_mul_coleHopfP (r rHat : ℝ → ℝ → ℝ) (X s : ℝ) :
    coleHopfQ r rHat X s * coleHopfP rHat X s = r X s := by
  rw [coleHopfQ_def, coleHopfP_def, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    mul_one]

/-- Inverse Cole–Hopf density $r(X, s) = Q(X, s)\,P(X, s)$. -/
def invColeHopfR (Q P : ℝ → ℝ → ℝ) (X s : ℝ) : ℝ :=
  Q X s * P X s

theorem invColeHopfR_def (Q P : ℝ → ℝ → ℝ) (X s : ℝ) :
    invColeHopfR Q P X s = Q X s * P X s := by
  rw [invColeHopfR]

/-- Inverse Cole–Hopf response field $\hat{r}(X, s) = \ln P(X, s)$. -/
def invColeHopfRHat (P : ℝ → ℝ → ℝ) (X s : ℝ) : ℝ :=
  Real.log (P X s)

theorem invColeHopfRHat_def (P : ℝ → ℝ → ℝ) (X s : ℝ) :
    invColeHopfRHat P X s = Real.log (P X s) := by
  rw [invColeHopfRHat]

theorem coleHopfQ_invColeHopf (Q P : ℝ → ℝ → ℝ) {X s : ℝ} (hP : 0 < P X s) :
    coleHopfQ (invColeHopfR Q P) (invColeHopfRHat P) X s = Q X s := by
  rw [coleHopfQ_def, invColeHopfR_def, invColeHopfRHat_def, Real.exp_neg, Real.exp_log hP]
  field_simp [hP.ne']

theorem coleHopfP_invColeHopf (P : ℝ → ℝ → ℝ) {X s : ℝ} (hP : 0 < P X s) :
    coleHopfP (invColeHopfRHat P) X s = P X s := by
  rw [coleHopfP_def, invColeHopfRHat_def, Real.exp_log hP]

private lemma iteratedDeriv_two_exp {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (X : ℝ) :
    iteratedDeriv 2 (fun y => Real.exp (φ y)) X =
      Real.exp (φ X) * (iteratedDeriv 2 φ X + (deriv φ X) ^ 2) := by
  have h1 : ∀ y, deriv (fun z => Real.exp (φ z)) y = Real.exp (φ y) * deriv φ y := fun y =>
    ((hφ.differentiable (by norm_num) y).hasDerivAt.exp).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext h1]
  have hd_exp : HasDerivAt (fun y => Real.exp (φ y)) (Real.exp (φ X) * deriv φ X) X :=
    (hφ.differentiable (by norm_num) X).hasDerivAt.exp
  have hd_dφ : HasDerivAt (deriv φ) (iteratedDeriv 2 φ X) X := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hφ.differentiable_deriv_two X).hasDerivAt
  have hd : deriv (fun x => Real.exp (φ x) * deriv φ x) X = _ := (hd_exp.mul hd_dφ).deriv
  rw [hd]; ring

private lemma iteratedDeriv_two_mul {ψ φ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hφ : ContDiff ℝ 2 φ)
    (X : ℝ) :
    iteratedDeriv 2 (fun y => ψ y * φ y) X =
      iteratedDeriv 2 ψ X * φ X + 2 * deriv ψ X * deriv φ X + ψ X * iteratedDeriv 2 φ X := by
  have h1 : ∀ y, deriv (fun z => ψ z * φ z) y = deriv ψ y * φ y + ψ y * deriv φ y := fun y =>
    ((hψ.differentiable (by norm_num) y).hasDerivAt.mul
      (hφ.differentiable (by norm_num) y).hasDerivAt).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext h1]
  have h_dψ : HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ X) X := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hψ.differentiable_deriv_two X).hasDerivAt
  have h_dφ : HasDerivAt (deriv φ) (iteratedDeriv 2 φ X) X := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hφ.differentiable_deriv_two X).hasDerivAt
  have hd : deriv (fun x => deriv ψ x * φ x + ψ x * deriv φ x) X = _ :=
    ((h_dψ.mul (hφ.differentiable (by norm_num) X).hasDerivAt).add
      ((hψ.differentiable (by norm_num) X).hasDerivAt.mul h_dφ)).deriv
  rw [hd]; ring

private lemma deriv_mul_deriv {ψ φ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hφ : ContDiff ℝ 2 φ) (X : ℝ) :
    deriv (fun y => ψ y * deriv φ y) X =
      deriv ψ X * deriv φ X + ψ X * iteratedDeriv 2 φ X := by
  have h_dφ : HasDerivAt (deriv φ) (iteratedDeriv 2 φ X) X := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hφ.differentiable_deriv_two X).hasDerivAt
  exact ((hψ.differentiable (by norm_num) X).hasDerivAt.mul h_dφ).deriv

/-- Cole–Hopf equivalence (`supplement.tex`, line 368): $(r, \hat{r})$ solves the point-particle
MFT PDEs if and only if $(Q, P) = (r\mathrm{e}^{-\hat{r}}, \mathrm{e}^{\hat{r}})$ solves the
forward and backward heat equations. -/
theorem coleHopf_heat_iff_mft (r rHat : ℝ → ℝ → ℝ) (I : Set ℝ) :
    IsPointParticleMFTSolution r rHat I ↔
      IsHeatSolution (coleHopfQ r rHat) I ∧ IsBackwardHeatSolution (coleHopfP rHat) I := by
  rw [isPointParticleMFTSolution_iff, isHeatSolution_iff, isBackwardHeatSolution_iff]
  constructor
  · intro hmft
    refine ⟨fun X s hs => ?_, fun X s hs => ?_⟩
    · obtain ⟨hr, hrHat, hdt_r, hdt_rHat⟩ := hmft X s hs
      have hQ_cd : ContDiff ℝ 2 (fun y => coleHopfQ r rHat y s) := by
        simp_rw [coleHopfQ_def]; exact hr.mul hrHat.neg.exp
      refine ⟨hQ_cd, ((hdt_r.mul hdt_rHat.neg.exp).congr_of_eventuallyEq
        (Eventually.of_forall fun t => coleHopfQ_def r rHat X t)).congr_deriv ?_⟩
      have hid_Q : iteratedDeriv 2 (fun y => coleHopfQ r rHat y s) X =
          iteratedDeriv 2 (fun y => r y s * Real.exp (-rHat y s)) X := by
        rw [show (fun y => coleHopfQ r rHat y s) = fun y => r y s * Real.exp (-rHat y s) from
          funext fun y => coleHopfQ_def r rHat y s]
      have hd_e : deriv (fun y => Real.exp (-rHat y s)) X =
          Real.exp (-rHat X s) * deriv (fun y => -rHat y s) X :=
        ((hrHat.neg.differentiable (by norm_num) X).hasDerivAt.exp).deriv
      have hd_neg : deriv (fun y => -rHat y s) X = -deriv (fun y => rHat y s) X := deriv.neg
      have hdd_neg : iteratedDeriv 2 (fun y => -rHat y s) X =
          -iteratedDeriv 2 (fun y => rHat y s) X := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
          show deriv (fun y => -rHat y s) = fun y => -deriv (fun z => rHat z s) y from
            funext fun _ => deriv.neg]
        exact deriv.neg
      rw [hid_Q, iteratedDeriv_two_mul hr hrHat.neg.exp X,
        iteratedDeriv_two_exp hrHat.neg X, deriv_mul_deriv hr hrHat X, hd_e, hd_neg, hdd_neg]
      simp only [Pi.neg_apply]; ring
    · obtain ⟨_, hrHat, _, hdt_rHat⟩ := hmft X s hs
      refine ⟨by simp_rw [coleHopfP_def]; exact hrHat.exp,
        (hdt_rHat.exp.congr_of_eventuallyEq
          (Eventually.of_forall fun t => coleHopfP_def rHat X t)).congr_deriv ?_⟩
      have hid_P : iteratedDeriv 2 (fun y => coleHopfP rHat y s) X =
          iteratedDeriv 2 (fun y => Real.exp (rHat y s)) X := by
        rw [show (fun y => coleHopfP rHat y s) = fun y => Real.exp (rHat y s) from
          funext fun y => coleHopfP_def rHat y s]
      rw [hid_P, iteratedDeriv_two_exp hrHat X]; ring
  · rintro ⟨hQ, hP⟩ X s hs
    obtain ⟨hQ_cd, hQ_t⟩ := hQ X s hs
    obtain ⟨hP_cd, hP_t⟩ := hP X s hs
    have hP_pos : ∀ y, 0 < coleHopfP rHat y s := fun y => coleHopfP_pos rHat y s
    have hr_eq : (fun y => r y s) = fun y => coleHopfQ r rHat y s * coleHopfP rHat y s :=
      funext fun y => (coleHopfQ_mul_coleHopfP r rHat y s).symm
    have hrHat_eq : (fun y => rHat y s) = fun y => Real.log (coleHopfP rHat y s) :=
      funext fun y => by rw [coleHopfP_def, Real.log_exp]
    have hr_cd : ContDiff ℝ 2 (fun y => r y s) := hr_eq ▸ hQ_cd.mul hP_cd
    have hrHat_cd : ContDiff ℝ 2 (fun y => rHat y s) :=
      hrHat_eq ▸ hP_cd.log (fun y => (hP_pos y).ne')
    have hid_P : iteratedDeriv 2 (fun y => coleHopfP rHat y s) X =
        coleHopfP rHat X s * (iteratedDeriv 2 (fun y => rHat y s) X +
          (deriv (fun y => rHat y s) X) ^ 2) := by
      rw [show (fun y => coleHopfP rHat y s) = fun y => Real.exp (rHat y s) from
        funext fun y => coleHopfP_def rHat y s, iteratedDeriv_two_exp hrHat_cd X, coleHopfP_def]
    have hdt_rHat : HasDerivAt (fun t => rHat X t)
        (-(iteratedDeriv 2 (fun y => rHat y s) X) - (deriv (fun y => rHat y s) X) ^ 2) s := by
      refine ((hP_t.log (hP_pos X).ne').congr_of_eventuallyEq (Eventually.of_forall fun t => by
        dsimp only; rw [coleHopfP_def, Real.log_exp])).congr_deriv ?_
      rw [hid_P]; field_simp [(hP_pos X).ne']; ring
    have hdt_r : HasDerivAt (fun t => r X t)
        (iteratedDeriv 2 (fun y => r y s) X -
          2 * deriv (fun y => r y s * deriv (fun z => rHat z s) y) X) s := by
      refine ((hQ_t.mul hP_t).congr_of_eventuallyEq
        (Eventually.of_forall fun t => (coleHopfQ_mul_coleHopfP r rHat X t).symm)).congr_deriv ?_
      have hd_r : deriv (fun y => r y s) X =
          deriv (fun y => coleHopfQ r rHat y s) X * coleHopfP rHat X s +
            coleHopfQ r rHat X s * deriv (fun y => coleHopfP rHat y s) X := by
        rw [hr_eq]; exact ((hQ_cd.differentiable (by norm_num) X).hasDerivAt.mul
          (hP_cd.differentiable (by norm_num) X).hasDerivAt).deriv
      have hd_rHat : deriv (fun y => rHat y s) X =
          deriv (fun y => coleHopfP rHat y s) X / coleHopfP rHat X s := by
        rw [hrHat_eq]
        exact ((hP_cd.differentiable (by norm_num) X).hasDerivAt.log (hP_pos X).ne').deriv
      have hid_rHat : iteratedDeriv 2 (fun y => rHat y s) X =
          (iteratedDeriv 2 (fun y => coleHopfP rHat y s) X * coleHopfP rHat X s -
            (deriv (fun y => coleHopfP rHat y s) X) ^ 2) / (coleHopfP rHat X s) ^ 2 := by
        rw [hid_P, hd_rHat]; field_simp [(hP_pos X).ne']; ring
      rw [hr_eq, iteratedDeriv_two_mul hQ_cd hP_cd X, deriv_mul_deriv hr_cd hrHat_cd X,
        hd_r, hd_rHat, hid_rHat, ← coleHopfQ_mul_coleHopfP r rHat X s]
      field_simp [(hP_pos X).ne']; ring
    exact ⟨hr_cd, hrHat_cd, hdt_r, hdt_rHat⟩

/-- Inverse Cole–Hopf equivalence (`supplement.tex`, line 368): on an open time set $I$ with
$P > 0$, $(Q P, \ln P)$ solves the point-particle MFT PDEs if and only if $(Q, P)$ solves the
forward and backward heat equations. -/
theorem invColeHopf_mft_iff_heat (Q P : ℝ → ℝ → ℝ) {I : Set ℝ} (hI : IsOpen I)
    (hP : ∀ X : ℝ, ∀ s ∈ I, 0 < P X s) :
    IsPointParticleMFTSolution (invColeHopfR Q P) (invColeHopfRHat P) I ↔
      IsHeatSolution Q I ∧ IsBackwardHeatSolution P I := by
  rw [coleHopf_heat_iff_mft, isHeatSolution_iff, isHeatSolution_iff,
    isBackwardHeatSolution_iff, isBackwardHeatSolution_iff]
  have hQ_eq : ∀ s ∈ I, (fun y => coleHopfQ (invColeHopfR Q P) (invColeHopfRHat P) y s) =
      fun y => Q y s := fun s hs => funext fun y => coleHopfQ_invColeHopf Q P (hP y s hs)
  have hP_eq : ∀ s ∈ I, (fun y => coleHopfP (invColeHopfRHat P) y s) = fun y => P y s :=
    fun s hs => funext fun y => coleHopfP_invColeHopf P (hP y s hs)
  refine and_congr ⟨fun h X s hs => ?_, fun h X s hs => ?_⟩ ⟨fun h X s hs => ?_, fun h X s hs => ?_⟩
  · obtain ⟨hcd, hdt⟩ := h X s hs; rw [hQ_eq s hs] at hcd hdt
    exact ⟨hcd, hdt.congr_of_eventuallyEq <| by
      filter_upwards [hI.mem_nhds hs] with t ht; exact (coleHopfQ_invColeHopf Q P (hP X t ht)).symm⟩
  · obtain ⟨hcd, hdt⟩ := h X s hs; rw [hQ_eq s hs]
    exact ⟨hcd, hdt.congr_of_eventuallyEq <| by
      filter_upwards [hI.mem_nhds hs] with t ht; exact coleHopfQ_invColeHopf Q P (hP X t ht)⟩
  · obtain ⟨hcd, hdt⟩ := h X s hs; rw [hP_eq s hs] at hcd hdt
    exact ⟨hcd, hdt.congr_of_eventuallyEq <| by
      filter_upwards [hI.mem_nhds hs] with t ht; exact (coleHopfP_invColeHopf P (hP X t ht)).symm⟩
  · obtain ⟨hcd, hdt⟩ := h X s hs; rw [hP_eq s hs]
    exact ⟨hcd, hdt.congr_of_eventuallyEq <| by
      filter_upwards [hI.mem_nhds hs] with t ht; exact coleHopfP_invColeHopf P (hP X t ht)⟩

/-! ## Observable Weights & Explicit Green's Function Trajectories -/

/-- Heaviside step function $\theta(x) = \mathbf{1}_{0 < x}$ (`letter.tex`, Eq. (6);
`supplement.tex`, Eqs. (57)–(58)). -/
def heaviside (x : ℝ) : ℝ :=
  if 0 < x then 1 else 0

theorem heaviside_def (x : ℝ) : heaviside x = if 0 < x then 1 else 0 := by
  rw [heaviside]

@[simp]
theorem heaviside_of_pos {x : ℝ} (hx : 0 < x) : heaviside x = 1 := by
  simp [heaviside_def, hx]

@[simp]
theorem heaviside_of_nonpos {x : ℝ} (hx : x ≤ 0) : heaviside x = 0 := by
  simp [heaviside_def, not_lt.mpr hx]

theorem heaviside_zero : heaviside 0 = 0 :=
  heaviside_of_nonpos le_rfl

theorem heaviside_nonneg (x : ℝ) : 0 ≤ heaviside x := by
  rw [heaviside_def]; split_ifs <;> norm_num

theorem heaviside_le_one (x : ℝ) : heaviside x ≤ 1 := by
  rw [heaviside_def]; split_ifs <;> norm_num

theorem heaviside_add_neg {x : ℝ} (hx : x ≠ 0) : heaviside x + heaviside (-x) = 1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [heaviside_of_nonpos h.le, heaviside_of_pos (neg_pos.mpr h)]; ring
  · rw [heaviside_of_pos h, heaviside_of_nonpos (neg_nonpos.mpr h.le)]; ring

theorem measurable_heaviside : Measurable heaviside := by
  rw [funext heaviside_def]
  exact measurable_const.piecewise measurableSet_Ioi measurable_const

theorem continuousAt_heaviside {x : ℝ} (hx : x ≠ 0) : ContinuousAt heaviside x := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact continuousAt_const.congr (by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact (heaviside_of_nonpos hy.out.le).symm)
  · exact continuousAt_const.congr (by
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact (heaviside_of_pos hy).symm)

/-- Initial observable weight $\mathcal{V}_0(X) = \mathrm{e}^{\lambda c \theta(X)}$
(`letter.tex`, Eqs. (6d)–(6e), (E.8)). -/
def weightV0 (lam c X : ℝ) : ℝ :=
  Real.exp (lam * c * heaviside X)

theorem weightV0_def (lam c X : ℝ) :
    weightV0 lam c X = Real.exp (lam * c * heaviside X) := by
  rw [weightV0]

/-- Final observable weight $\mathcal{V}_1(X) = \mathrm{e}^{\lambda c \theta(X - \mathrm{shift})}$
(`letter.tex`, Eqs. (6d)–(6e), (E.8)). -/
def weightV1 (lam c shift X : ℝ) : ℝ :=
  Real.exp (lam * c * heaviside (X - shift))

theorem weightV1_def (lam c shift X : ℝ) :
    weightV1 lam c shift X = Real.exp (lam * c * heaviside (X - shift)) := by
  rw [weightV1]

/-- Functional-derivative initial kernel $\widetilde{\mathcal{V}}_0(X) = -c\,\theta(X)$ in the
convention of `supplement.tex`, Eq. (57), satisfying
$\mathrm{e}^{\lambda\widetilde{\mathcal{V}}_0(X)} = 1 / \mathcal{V}_0(X)$. -/
def weightV0Supp (c X : ℝ) : ℝ :=
  -c * heaviside X

theorem weightV0Supp_def (c X : ℝ) : weightV0Supp c X = -c * heaviside X := by
  rw [weightV0Supp]

theorem exp_mul_weightV0Supp_eq_inv_weightV0 (lam c X : ℝ) :
    Real.exp (lam * weightV0Supp c X) = (weightV0 lam c X)⁻¹ := by
  rw [weightV0Supp_def, weightV0_def, ← Real.exp_neg]
  congr 1; ring

theorem weightV0_pos (lam c X : ℝ) : 0 < weightV0 lam c X := by
  rw [weightV0_def]; exact Real.exp_pos _

theorem weightV1_pos (lam c shift X : ℝ) : 0 < weightV1 lam c shift X := by
  rw [weightV1_def]; exact Real.exp_pos _

theorem measurable_weightV0 (lam c : ℝ) : Measurable (weightV0 lam c) := by
  rw [funext (weightV0_def lam c)]
  exact ((measurable_const.mul measurable_heaviside)).exp

theorem measurable_weightV1 (lam c shift : ℝ) : Measurable (weightV1 lam c shift) := by
  rw [funext (weightV1_def lam c shift)]
  exact (measurable_const.mul (measurable_heaviside.comp (measurable_id.sub_const shift))).exp

theorem weightV0_le_exp_abs (lam c X : ℝ) : weightV0 lam c X ≤ Real.exp |lam * c| := by
  rw [weightV0_def]
  apply Real.exp_le_exp.mpr
  calc lam * c * heaviside X ≤ |lam * c * heaviside X| := le_abs_self _
    _ = |lam * c| * heaviside X := by rw [abs_mul, abs_of_nonneg (heaviside_nonneg X)]
    _ ≤ |lam * c| * 1 := mul_le_mul_of_nonneg_left (heaviside_le_one X) (abs_nonneg _)
    _ = |lam * c| := mul_one _

theorem exp_neg_abs_le_weightV0 (lam c X : ℝ) : Real.exp (-|lam * c|) ≤ weightV0 lam c X := by
  rw [weightV0_def]
  apply Real.exp_le_exp.mpr
  have h1 : |lam * c * heaviside X| ≤ |lam * c| := by
    rw [abs_mul, abs_of_nonneg (heaviside_nonneg X)]
    exact mul_le_of_le_one_right (abs_nonneg _) (heaviside_le_one X)
  linarith [neg_abs_le (lam * c * heaviside X)]

theorem weightV1_le_exp_abs (lam c shift X : ℝ) :
    weightV1 lam c shift X ≤ Real.exp |lam * c| := by
  rw [weightV1_def, ← weightV0_def lam c (X - shift)]
  exact weightV0_le_exp_abs lam c (X - shift)

theorem exp_neg_abs_le_weightV1 (lam c shift X : ℝ) :
    Real.exp (-|lam * c|) ≤ weightV1 lam c shift X := by
  rw [weightV1_def, ← weightV0_def lam c (X - shift)]
  exact exp_neg_abs_le_weightV0 lam c (X - shift)

/-- Coupling constant $1 / r(\xi, 1)$ for tracer-position weights (`letter.tex`, Eq. (6d);
`supplement.tex`, Eqs. (57)–(58)). -/
def tracerCoupling (rXi1 : ℝ) : ℝ :=
  1 / rXi1

theorem tracerCoupling_def (rXi1 : ℝ) : tracerCoupling rXi1 = 1 / rXi1 := by
  rw [tracerCoupling]

/-- Coupling constant $1 / (1 + a r(aj, 1))$ for integrated-current weights (`letter.tex`,
Eq. (6e); `supplement.tex`, Eqs. (57)–(58)). -/
def currentCoupling (a rAj1 : ℝ) : ℝ :=
  1 / (1 + a * rAj1)

theorem currentCoupling_def (a rAj1 : ℝ) : currentCoupling a rAj1 = 1 / (1 + a * rAj1) := by
  rw [currentCoupling]

/-- Coupling constant $1 / (1 + a r(\zeta + a\kappa, 1))$ for local-height weights
(`letter.tex`, Eq. (E.8); `supplement.tex`, Eqs. (57)–(58)). -/
def localHeightCoupling (a rShift1 : ℝ) : ℝ :=
  1 / (1 + a * rShift1)

theorem localHeightCoupling_def (a rShift1 : ℝ) :
    localHeightCoupling a rShift1 = 1 / (1 + a * rShift1) := by
  rw [localHeightCoupling]

/-- Backward Cole–Hopf propagator $\mathcal{R}_s(X) = \int_{-\infty}^\infty \mathcal{G}_{1-s}(X-X')
\mathcal{V}_1(X')\,\mathrm{d}X'$ (`letter.tex`, Eq. (6c)). -/
def calR (V₁ : ℝ → ℝ) (s X : ℝ) : ℝ :=
  ∫ X', heatKernel1D (1 - s) (X - X') * V₁ X'

theorem calR_def (V₁ : ℝ → ℝ) (s X : ℝ) :
    calR V₁ s X = ∫ X', heatKernel1D (1 - s) (X - X') * V₁ X' := by
  rw [calR]

/-- Point-particle optimal response field $\hat{r}(X, s) = \ln \mathcal{R}_s(X)$
(`supplement.tex`, Eq. (56)). -/
def optPointHatR (V₁ : ℝ → ℝ) (s X : ℝ) : ℝ :=
  Real.log (calR V₁ s X)

theorem optPointHatR_def (V₁ : ℝ → ℝ) (s X : ℝ) :
    optPointHatR V₁ s X = Real.log (calR V₁ s X) := by
  rw [optPointHatR]

/-- Forward Cole–Hopf propagator in the annealed ensemble:
$Q_{\mathcal{A}}(X, s) = \int_{-\infty}^\infty \mathcal{G}_s(X - X')\frac{\bar{r}(X')}
{\mathcal{V}_0(X')}\,\mathrm{d}X'$ (`letter.tex`, Eq. (6a); `supplement.tex`, Eq. (54)). -/
def forwardFactorAnnealed (rBar V₀ : ℝ → ℝ) (s X : ℝ) : ℝ :=
  ∫ X', heatKernel1D s (X - X') * (rBar X' / V₀ X')

theorem forwardFactorAnnealed_def (rBar V₀ : ℝ → ℝ) (s X : ℝ) :
    forwardFactorAnnealed rBar V₀ s X = ∫ X', heatKernel1D s (X - X') * (rBar X' / V₀ X') := by
  rw [forwardFactorAnnealed]

/-- Forward Cole–Hopf propagator in the quenched ensemble:
$Q_{\mathcal{Q}}(X, s) = \int_{-\infty}^\infty \mathcal{G}_s(X - X')\frac{\bar{r}(X')}
{\mathcal{R}_0(X')}\,\mathrm{d}X'$ (`letter.tex`, Eq. (6b); `supplement.tex`, Eq. (55)). -/
def forwardFactorQuenched (rBar V₁ : ℝ → ℝ) (s X : ℝ) : ℝ :=
  ∫ X', heatKernel1D s (X - X') * (rBar X' / calR V₁ 0 X')

theorem forwardFactorQuenched_def (rBar V₁ : ℝ → ℝ) (s X : ℝ) :
    forwardFactorQuenched rBar V₁ s X =
      ∫ X', heatKernel1D s (X - X') * (rBar X' / calR V₁ 0 X') := by
  rw [forwardFactorQuenched]

/-- Annealed optimal point-particle density trajectory
$r_{\mathcal{A}}(X, s) = \mathcal{R}_s(X)\int_{-\infty}^\infty \mathcal{G}_s(X - X')
\frac{\bar{r}(X')}{\mathcal{V}_0(X')}\,\mathrm{d}X'$ (`letter.tex`, Eq. (6a)). -/
def optPointDensityAnnealed (rBar V₀ V₁ : ℝ → ℝ) (s X : ℝ) : ℝ :=
  calR V₁ s X * ∫ X', heatKernel1D s (X - X') * (rBar X' / V₀ X')

theorem optPointDensityAnnealed_def (rBar V₀ V₁ : ℝ → ℝ) (s X : ℝ) :
    optPointDensityAnnealed rBar V₀ V₁ s X =
      calR V₁ s X * ∫ X', heatKernel1D s (X - X') * (rBar X' / V₀ X') := by
  rw [optPointDensityAnnealed]

theorem optPointDensityAnnealed_eq_mul_forwardFactor (rBar V₀ V₁ : ℝ → ℝ) (s X : ℝ) :
    optPointDensityAnnealed rBar V₀ V₁ s X = calR V₁ s X * forwardFactorAnnealed rBar V₀ s X := by
  rw [optPointDensityAnnealed_def, forwardFactorAnnealed_def]

/-- Quenched optimal point-particle density trajectory
$r_{\mathcal{Q}}(X, s) = \mathcal{R}_s(X)\int_{-\infty}^\infty \mathcal{G}_s(X - X')
\frac{\bar{r}(X')}{\mathcal{R}_0(X')}\,\mathrm{d}X'$ (`letter.tex`, Eq. (6b)). -/
def optPointDensityQuenched (rBar V₁ : ℝ → ℝ) (s X : ℝ) : ℝ :=
  calR V₁ s X * ∫ X', heatKernel1D s (X - X') * (rBar X' / calR V₁ 0 X')

theorem optPointDensityQuenched_def (rBar V₁ : ℝ → ℝ) (s X : ℝ) :
    optPointDensityQuenched rBar V₁ s X =
      calR V₁ s X * ∫ X', heatKernel1D s (X - X') * (rBar X' / calR V₁ 0 X') := by
  rw [optPointDensityQuenched]

theorem optPointDensityQuenched_eq_mul_forwardFactor (rBar V₁ : ℝ → ℝ) (s X : ℝ) :
    optPointDensityQuenched rBar V₁ s X = calR V₁ s X * forwardFactorQuenched rBar V₁ s X := by
  rw [optPointDensityQuenched_def, forwardFactorQuenched_def]

/-- Parametric hard-rod spatial coordinate $x(X, s) = X + a \int_{\mathfrak{z}(s)}^X r(X', s)\,
\mathrm{d}X'$ (`letter.tex`, line 120 repaired). -/
def optHardRodCoord (a : ℝ) (r : ℝ → ℝ → ℝ) (z : ℝ → ℝ) (X s : ℝ) : ℝ :=
  invFreeVolumeCoord a r z X s

theorem optHardRodCoord_def (a : ℝ) (r : ℝ → ℝ → ℝ) (z : ℝ → ℝ) (X s : ℝ) :
    optHardRodCoord a r z X s = invFreeVolumeCoord a r z X s := by
  rw [optHardRodCoord]

/-- Parametric hard-rod optimal density $\rho(x(X, s), s) = \frac{r(X, s)}{1 + a r(X, s)}$
(`letter.tex`, line 120). -/
def optHardRodDensity (a : ℝ) (r : ℝ → ℝ → ℝ) (X s : ℝ) : ℝ :=
  invRenormDensity a (r X s)

theorem optHardRodDensity_def (a : ℝ) (r : ℝ → ℝ → ℝ) (X s : ℝ) :
    optHardRodDensity a r X s = invRenormDensity a (r X s) := by
  rw [optHardRodDensity]

/-! ## PDE & Boundary Verification for Explicit Green's Function Solutions -/

private lemma integral_heatKernel1D_eq_convolution (t : ℝ) (g : ℝ → ℝ) (X : ℝ) :
    (∫ X', heatKernel1D t (X - X') * g X') =
      ((TauCeti.heatKernel (E := ℝ) t) ⋆ g) X := by
  rw [convolution_lsmul_swap]
  simp_rw [heatKernel1D_def, smul_eq_mul]

private lemma integrable_heatKernel1D {t : ℝ} (ht : 0 < t) :
    Integrable (fun z : ℝ => heatKernel1D t z) := by
  have h_eq : (fun z : ℝ => heatKernel1D t z) =
      fun z : ℝ => (4 * π * t) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / (4 * t)) * z ^ 2) :=
    funext fun z => by rw [heatKernel1D_apply]; ring_nf
  rw [h_eq]
  exact (integrable_exp_neg_mul_sq (b := 1 / (4 * t)) (by positivity)).const_mul _

private lemma integrable_heatKernel1D_mul {t : ℝ} (ht : 0 < t) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g) {M : ℝ} (hM : ∀ X, ‖g X‖ ≤ M) (X : ℝ) :
    Integrable (fun X' : ℝ => heatKernel1D t (X - X') * g X') := by
  have hk : Integrable (fun X' : ℝ => heatKernel1D t (X - X')) :=
    (integrable_heatKernel1D ht).comp_sub_left X
  refine (hk.mul_const (max M 0)).mono'
    ((TauCeti.contDiff_heatKernel (E := ℝ) (k := 0) t).continuous.comp
      (continuous_const.sub continuous_id) |>.aestronglyMeasurable.mul hg) ?_
  filter_upwards with X'
  rw [norm_mul, Real.norm_of_nonneg (heatKernel1D_pos ht (X - X')).le]
  exact mul_le_mul_of_nonneg_left ((hM X').trans (le_max_left M 0))
    (heatKernel1D_pos ht (X - X')).le

private lemma heatKernel1D_conv_lower_bound {t : ℝ} (ht : 0 < t) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g) {c M : ℝ} (hc : ∀ X, c ≤ g X) (hM : ∀ X, ‖g X‖ ≤ M)
    (X : ℝ) :
    c ≤ ∫ X', heatKernel1D t (X - X') * g X' := by
  have hk_int : Integrable (fun X' : ℝ => heatKernel1D t (X - X')) :=
    (integrable_heatKernel1D ht).comp_sub_left X
  have hk_mass : ∫ X', heatKernel1D t (X - X') = 1 := by
    rw [integral_sub_left_eq_self (fun z => heatKernel1D t z) volume X, integral_heatKernel1D ht]
  have hlo : ∫ X', heatKernel1D t (X - X') * c = c := by
    rw [integral_mul_const, hk_mass, one_mul]
  rw [← hlo]
  exact integral_mono (hk_int.mul_const c) (integrable_heatKernel1D_mul ht hg hM X) fun X' =>
    mul_le_mul_of_nonneg_left (hc X') (heatKernel1D_pos ht (X - X')).le

private lemma heatKernel1D_conv_upper_bound {t : ℝ} (ht : 0 < t) {g : ℝ → ℝ}
    {M : ℝ} (hM : ∀ X, ‖g X‖ ≤ M) (X : ℝ) :
    ‖∫ X', heatKernel1D t (X - X') * g X'‖ ≤ max M 0 := by
  rw [integral_heatKernel1D_eq_convolution]
  exact TauCeti.norm_heatKernel_convolution_le ht
    (Eventually.of_forall fun y => (hM y).trans (le_max_left M 0)) X

/-- Any bounded datum $g$ convolved with the 1D heat kernel solves the forward heat
equation on $(0, \infty)$ and is smooth in space. -/
theorem heatKernel1D_convolution_isHeatSolution {g : ℝ → ℝ}
    {M : ℝ} (hM : ∀ X, ‖g X‖ ≤ M) :
    IsHeatSolution (fun X s => ∫ X', heatKernel1D s (X - X') * g X') (Ioi 0) := by
  rw [isHeatSolution_iff]
  intro X s hs
  have hM_ae : ∀ᵐ y, ‖g y‖ ≤ M := Eventually.of_forall hM
  have hconv : ∀ t y, (∫ X', heatKernel1D t (y - X') * g X') =
      ((TauCeti.heatKernel (E := ℝ) t) ⋆ g) y :=
    fun t y => integral_heatKernel1D_eq_convolution t g y
  have hcd_top : ContDiff ℝ ∞ ((TauCeti.heatKernel (E := ℝ) s) ⋆ g) :=
    TauCeti.contDiff_heatKernel_convolution (E := ℝ) hs hM_ae
  have hcd2 : ContDiff ℝ 2 (fun y => ∫ X', heatKernel1D s (y - X') * g X') := by
    rw [funext (hconv s)]
    exact hcd_top.of_le (by simp)
  have hdt := TauCeti.hasDerivAt_heatKernel_convolution (E := ℝ) hs hM_ae X
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real] at hdt
  have hdt' : HasDerivAt (fun t => ∫ X', heatKernel1D t (X - X') * g X')
      (iteratedDeriv 2 (fun y => ∫ X', heatKernel1D s (y - X') * g X') X) s := by
    rw [funext (hconv s)]
    exact hdt.congr_of_eventuallyEq (Eventually.of_forall fun t => hconv t X)
  exact ⟨hcd2, hdt'⟩

/-- Positivity and uniform upper bound for the backward Cole–Hopf propagator $\mathcal{R}_s(X)$
when $0 < c_1 \le \mathcal{V}_1(X) \le C_1$. -/
theorem calR_pos_and_le {V₁ : ℝ → ℝ} (hV₁_meas : AEStronglyMeasurable V₁)
    {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hV₁_lo : ∀ X, c₁ ≤ V₁ X) (hV₁_hi : ∀ X, V₁ X ≤ C₁)
    {s : ℝ} (hs : s < 1) (X : ℝ) :
    c₁ ≤ calR V₁ s X ∧ calR V₁ s X ≤ C₁ := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs
  have hC₁_pos : 0 < C₁ := hc₁.trans_le (hV₁_lo 0 |>.trans (hV₁_hi 0))
  have hnorm : ∀ y, ‖V₁ y‖ ≤ C₁ := fun y => by
    rw [Real.norm_of_nonneg (hc₁.le.trans (hV₁_lo y))]; exact hV₁_hi y
  rw [calR_def]
  refine ⟨heatKernel1D_conv_lower_bound h1s hV₁_meas hV₁_lo hnorm X, ?_⟩
  have hub := heatKernel1D_conv_upper_bound h1s hnorm X
  rw [max_eq_left hC₁_pos.le] at hub
  exact le_of_abs_le (by simpa [Real.norm_eq_abs] using hub)

theorem calR_pos {V₁ : ℝ → ℝ} (hV₁_meas : AEStronglyMeasurable V₁)
    {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hV₁_lo : ∀ X, c₁ ≤ V₁ X) (hV₁_hi : ∀ X, V₁ X ≤ C₁)
    {s : ℝ} (hs : s < 1) (X : ℝ) :
    0 < calR V₁ s X :=
  hc₁.trans_le (calR_pos_and_le hV₁_meas hc₁ hV₁_lo hV₁_hi hs X).1

/-- For bounded $\mathcal{V}_1$, $\mathcal{R}_s(X)$ is $C^\infty$ in $X$ for $s < 1$
and solves the backward heat equation $\partial_s \mathcal{R} = -\partial_X^2 \mathcal{R}$ on
$(-\infty, 1)$. -/
theorem calR_isBackwardHeatSolution {V₁ : ℝ → ℝ}
    {M : ℝ} (hM : ∀ X, ‖V₁ X‖ ≤ M) :
    IsBackwardHeatSolution (fun X s => calR V₁ s X) (Iio 1) := by
  have hfwd := heatKernel1D_convolution_isHeatSolution hM
  rw [isHeatSolution_iff] at hfwd
  rw [isBackwardHeatSolution_iff]
  intro X s hs
  have h1s : 1 - s ∈ Ioi (0 : ℝ) := sub_pos.mpr hs
  obtain ⟨hcd, hdt⟩ := hfwd X (1 - s) h1s
  have heq : (fun y => calR V₁ s y) = fun y => ∫ X', heatKernel1D (1 - s) (y - X') * V₁ X' :=
    funext fun y => calR_def V₁ s y
  rw [heq]
  refine ⟨hcd, ?_⟩
  have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub 1
  have hcomp := (hdt.comp s hsub).congr_of_eventuallyEq
    (Eventually.of_forall fun t => (calR_def V₁ t X).symm)
  exact hcomp.congr_deriv (by ring)

/-- Smoothness ($C^\infty$) in $X$ of `calR V₁ s` for $s < 1$. -/
theorem contDiff_calR {V₁ : ℝ → ℝ}
    {M : ℝ} (hM : ∀ X, ‖V₁ X‖ ≤ M) {s : ℝ} (hs : s < 1) :
    ContDiff ℝ ∞ (fun X => calR V₁ s X) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs
  have heq : (fun X => calR V₁ s X) = ((TauCeti.heatKernel (E := ℝ) (1 - s)) ⋆ V₁) :=
    funext fun X => by rw [calR_def, integral_heatKernel1D_eq_convolution]
  rw [heq]
  exact TauCeti.contDiff_heatKernel_convolution (E := ℝ) h1s (Eventually.of_forall hM)

/-- The annealed Green's function trajectory $(r_{\mathcal{A}}, \hat{r})$ is strictly positive
when $\bar{r} \ge c_r > 0$ and solves the coupled point-particle MFT PDEs on $(0, 1)$
(`letter.tex`, Eqs. (6a), (6c); `supplement.tex`, Eqs. (54), (56)). -/
theorem optPointDensityAnnealed_solves_mft {rBar V₀ V₁ : ℝ → ℝ}
    (hV₁_meas : AEStronglyMeasurable V₁)
    {Mr c₀ c₁ C₁ : ℝ} (hrBar_bdd : ∀ X, ‖rBar X‖ ≤ Mr)
    (hc₀ : 0 < c₀) (hV₀_lo : ∀ X, c₀ ≤ V₀ X)
    (hc₁ : 0 < c₁) (hV₁_lo : ∀ X, c₁ ≤ V₁ X) (hV₁_hi : ∀ X, V₁ X ≤ C₁) :
    IsHeatSolution (fun X s => forwardFactorAnnealed rBar V₀ s X) (Ioo 0 1) ∧
      IsBackwardHeatSolution (fun X s => calR V₁ s X) (Ioo 0 1) ∧
      IsPointParticleMFTSolution (fun X s => optPointDensityAnnealed rBar V₀ V₁ s X)
        (fun X s => optPointHatR V₁ s X) (Ioo 0 1) := by
  have hg_bdd : ∀ X, ‖rBar X / V₀ X‖ ≤ max Mr 0 / c₀ := fun X => by
    rw [norm_div, Real.norm_of_nonneg (hc₀.le.trans (hV₀_lo X))]
    exact div_le_div₀ (le_max_right Mr 0) ((hrBar_bdd X).trans (le_max_left Mr 0)) hc₀ (hV₀_lo X)
  have hQ_all := heatKernel1D_convolution_isHeatSolution hg_bdd
  have hQ : IsHeatSolution (fun X s => forwardFactorAnnealed rBar V₀ s X) (Ioo 0 1) := by
    rw [isHeatSolution_iff]; intro X s hs
    simpa [forwardFactorAnnealed_def] using (isHeatSolution_iff _ _).mp hQ_all X s hs.1
  have hV₁_norm : ∀ X, ‖V₁ X‖ ≤ C₁ := fun X => by
    rw [Real.norm_of_nonneg (hc₁.le.trans (hV₁_lo X))]; exact hV₁_hi X
  have hP_all := calR_isBackwardHeatSolution hV₁_norm
  have hP : IsBackwardHeatSolution (fun X s => calR V₁ s X) (Ioo 0 1) :=
    fun X s hs => hP_all X s hs.2
  have hP_pos : ∀ X : ℝ, ∀ s ∈ Ioo (0 : ℝ) 1, 0 < calR V₁ s X :=
    fun X s hs => calR_pos hV₁_meas hc₁ hV₁_lo hV₁_hi hs.2 X
  have hmft_inv := (invColeHopf_mft_iff_heat (fun X s => forwardFactorAnnealed rBar V₀ s X)
    (fun X s => calR V₁ s X) isOpen_Ioo hP_pos).mpr ⟨hQ, hP⟩
  have hr_eq : (fun X s => optPointDensityAnnealed rBar V₀ V₁ s X) =
      invColeHopfR (fun X s => forwardFactorAnnealed rBar V₀ s X) (fun X s => calR V₁ s X) :=
    funext fun X => funext fun s => by
      rw [optPointDensityAnnealed_eq_mul_forwardFactor, invColeHopfR_def, mul_comm]
  have hrHat_eq : (fun X s => optPointHatR V₁ s X) = invColeHopfRHat (fun X s => calR V₁ s X) :=
    funext fun X => funext fun s => by rw [optPointHatR_def, invColeHopfRHat_def]
  rw [← hr_eq, ← hrHat_eq] at hmft_inv
  exact ⟨hQ, hP, hmft_inv⟩

/-- Strict positivity of `optPointDensityAnnealed` when $\bar{r} \ge c_r > 0$ and
$0 < c_0 \le \mathcal{V}_0 \le C_0$, $0 < c_1 \le \mathcal{V}_1 \le C_1$. -/
theorem optPointDensityAnnealed_pos {rBar V₀ V₁ : ℝ → ℝ}
    (hrBar_meas : AEStronglyMeasurable rBar)
    (hV₀_meas : AEStronglyMeasurable V₀) (hV₁_meas : AEStronglyMeasurable V₁)
    {cr Mr c₀ C₀ c₁ C₁ : ℝ} (hcr : 0 < cr) (hrBar_lo : ∀ X, cr ≤ rBar X)
    (hrBar_hi : ∀ X, rBar X ≤ Mr)
    (hc₀ : 0 < c₀) (hV₀_lo : ∀ X, c₀ ≤ V₀ X) (hV₀_hi : ∀ X, V₀ X ≤ C₀)
    (hc₁ : 0 < c₁) (hV₁_lo : ∀ X, c₁ ≤ V₁ X) (hV₁_hi : ∀ X, V₁ X ≤ C₁)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (X : ℝ) :
    0 < optPointDensityAnnealed rBar V₀ V₁ s X := by
  rw [optPointDensityAnnealed_eq_mul_forwardFactor]
  refine mul_pos (calR_pos hV₁_meas hc₁ hV₁_lo hV₁_hi hs.2 X) ?_
  have hC₀ : 0 < C₀ := hc₀.trans_le (hV₀_lo 0 |>.trans (hV₀_hi 0))
  have hMr : 0 < Mr := hcr.trans_le (hrBar_lo 0 |>.trans (hrBar_hi 0))
  have hg_lo : ∀ y, cr / C₀ ≤ rBar y / V₀ y := fun y =>
    div_le_div₀ (hcr.le.trans (hrBar_lo y)) (hrBar_lo y) (hc₀.trans_le (hV₀_lo y)) (hV₀_hi y)
  have hg_norm : ∀ y, ‖rBar y / V₀ y‖ ≤ Mr / c₀ := fun y => by
    rw [norm_div, Real.norm_of_nonneg (hcr.le.trans (hrBar_lo y)),
      Real.norm_of_nonneg (hc₀.le.trans (hV₀_lo y))]
    exact div_le_div₀ hMr.le (hrBar_hi y) hc₀ (hV₀_lo y)
  have hg_meas : AEStronglyMeasurable (fun y => rBar y / V₀ y) :=
    hrBar_meas.mul hV₀_meas.inv₀
  have hQ_lo := heatKernel1D_conv_lower_bound hs.1 hg_meas hg_lo hg_norm X
  rw [forwardFactorAnnealed_def]
  exact (div_pos hcr hC₀).trans_le hQ_lo

/-- The quenched Green's function trajectory $(r_{\mathcal{Q}}, \hat{r})$ solves the coupled
point-particle MFT PDEs on $(0, 1)$ (`letter.tex`, Eqs. (6b), (6c); `supplement.tex`,
Eqs. (55)–(56)). -/
theorem optPointDensityQuenched_solves_mft {rBar V₁ : ℝ → ℝ}
    (hV₁_meas : AEStronglyMeasurable V₁)
    {Mr c₁ C₁ : ℝ} (hrBar_bdd : ∀ X, ‖rBar X‖ ≤ Mr)
    (hc₁ : 0 < c₁) (hV₁_lo : ∀ X, c₁ ≤ V₁ X) (hV₁_hi : ∀ X, V₁ X ≤ C₁) :
    IsHeatSolution (fun X s => forwardFactorQuenched rBar V₁ s X) (Ioo 0 1) ∧
      IsBackwardHeatSolution (fun X s => calR V₁ s X) (Ioo 0 1) ∧
      IsPointParticleMFTSolution (fun X s => optPointDensityQuenched rBar V₁ s X)
        (fun X s => optPointHatR V₁ s X) (Ioo 0 1) := by
  have hR0_lo : ∀ X, c₁ ≤ calR V₁ 0 X := fun X =>
    (calR_pos_and_le hV₁_meas hc₁ hV₁_lo hV₁_hi zero_lt_one X).1
  have hsim := optPointDensityAnnealed_solves_mft hV₁_meas hrBar_bdd
    hc₁ hR0_lo hc₁ hV₁_lo hV₁_hi
  simpa [forwardFactorQuenched_def, forwardFactorAnnealed_def,
    optPointDensityQuenched_def, optPointDensityAnnealed_def] using hsim

/-- Initial boundary limit $r_{\mathcal{A}}(X_0, s) \to \mathcal{R}_0(X_0)\frac{\bar{r}(X_0)}
{\mathcal{V}_0(X_0)}$ as $s \to 0^+$ at continuity points of $\bar{r}$ and $\mathcal{V}_0$,
matching $\hat{r}(X_0, 0) = -\ln \mathcal{V}_0(X_0) + \ln(r_{\mathcal{A}}(X_0, 0)/\bar{r}(X_0))$
(`supplement.tex`, Eq. (53)). -/
theorem tendsto_optPointDensityAnnealed_zero {rBar V₀ V₁ : ℝ → ℝ}
    (hrBar_meas : AEStronglyMeasurable rBar)
    (hV₀_meas : AEStronglyMeasurable V₀)
    {Mr c₀ C₁ : ℝ} (hrBar_bdd : ∀ X, ‖rBar X‖ ≤ Mr)
    (hc₀ : 0 < c₀) (hV₀_lo : ∀ X, c₀ ≤ V₀ X) (hV₁_bdd : ∀ X, ‖V₁ X‖ ≤ C₁)
    {X₀ : ℝ} (hrBar_cont : ContinuousAt rBar X₀) (hV₀_cont : ContinuousAt V₀ X₀) :
    Tendsto (fun s => optPointDensityAnnealed rBar V₀ V₁ s X₀) (𝓝[>] 0)
      (𝓝 (calR V₁ 0 X₀ * (rBar X₀ / V₀ X₀))) := by
  have hg_meas : AEStronglyMeasurable (fun X => rBar X / V₀ X) :=
    hrBar_meas.mul hV₀_meas.inv₀
  have hg_bdd : ∀ᵐ X, ‖rBar X / V₀ X‖ ≤ max Mr 0 / c₀ := Eventually.of_forall fun X => by
    rw [norm_div, Real.norm_of_nonneg (hc₀.le.trans (hV₀_lo X))]
    exact div_le_div₀ (le_max_right Mr 0) ((hrBar_bdd X).trans (le_max_left Mr 0)) hc₀ (hV₀_lo X)
  have hg_cont : ContinuousAt (fun X => rBar X / V₀ X) X₀ :=
    hrBar_cont.div hV₀_cont (hc₀.trans_le (hV₀_lo X₀)).ne'
  have ht_Q : Tendsto (fun s => forwardFactorAnnealed rBar V₀ s X₀) (𝓝[>] 0)
      (𝓝 (rBar X₀ / V₀ X₀)) := by
    have ht := (TauCeti.tendsto_heatKernel_convolution (E := ℝ) hg_meas hg_bdd hg_cont).comp
      (Filter.Tendsto.prodMk (tendsto_id : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝[>] 0))
        tendsto_const_nhds)
    exact ht.congr fun s => by
      simp only [Function.comp_apply, id_eq]
      rw [forwardFactorAnnealed_def, integral_heatKernel1D_eq_convolution]
  have ht_R : Tendsto (fun s => calR V₁ s X₀) (𝓝[>] 0) (𝓝 (calR V₁ 0 X₀)) := by
    have hdiff := ((calR_isBackwardHeatSolution hV₁_bdd) X₀ 0 zero_lt_one).2
    exact hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa [optPointDensityAnnealed_eq_mul_forwardFactor] using ht_R.mul ht_Q

/-- Quenched initial boundary condition $r_{\mathcal{Q}}(X_0, s) \to \bar{r}(X_0)$ as $s \to 0^+$
at every continuity point $X_0$ of $\bar{r}$ (`letter.tex`, line 186). -/
theorem tendsto_optPointDensityQuenched_zero {rBar V₁ : ℝ → ℝ}
    (hrBar_meas : AEStronglyMeasurable rBar) (hV₁_meas : AEStronglyMeasurable V₁)
    {Mr c₁ C₁ : ℝ} (hrBar_bdd : ∀ X, ‖rBar X‖ ≤ Mr)
    (hc₁ : 0 < c₁) (hV₁_lo : ∀ X, c₁ ≤ V₁ X) (hV₁_hi : ∀ X, V₁ X ≤ C₁)
    {X₀ : ℝ} (hrBar_cont : ContinuousAt rBar X₀) :
    Tendsto (fun s => optPointDensityQuenched rBar V₁ s X₀) (𝓝[>] 0) (𝓝 (rBar X₀)) := by
  have hV₁_norm : ∀ X, ‖V₁ X‖ ≤ C₁ := fun X => by
    rw [Real.norm_of_nonneg (hc₁.le.trans (hV₁_lo X))]; exact hV₁_hi X
  have hR0_cd : ContDiff ℝ ∞ (fun X => calR V₁ 0 X) :=
    contDiff_calR hV₁_norm zero_lt_one
  have hR0_lo : ∀ X, c₁ ≤ calR V₁ 0 X := fun X =>
    (calR_pos_and_le hV₁_meas hc₁ hV₁_lo hV₁_hi zero_lt_one X).1
  have ht := tendsto_optPointDensityAnnealed_zero hrBar_meas
    hR0_cd.continuous.aestronglyMeasurable hrBar_bdd hc₁ hR0_lo hV₁_norm
    hrBar_cont hR0_cd.continuous.continuousAt
  have hR0_ne : calR V₁ 0 X₀ ≠ 0 := (hc₁.trans_le (hR0_lo X₀)).ne'
  have hcancel : calR V₁ 0 X₀ * (rBar X₀ / calR V₁ 0 X₀) = rBar X₀ :=
    mul_div_cancel₀ _ hR0_ne
  rw [hcancel] at ht
  exact ht.congr fun s => by rw [optPointDensityAnnealed_def, optPointDensityQuenched_def]

/-- Final boundary condition $\hat{r}(X_0, s) \to \ln \mathcal{V}_1(X_0)$ as $s \to 1^-$ at
every continuity point $X_0$ of $\mathcal{V}_1$; in particular for `weightV1 lam c shift` at
$X_0 \ne \mathrm{shift}$, $\hat{r}(X_0, s) \to \lambda c\,\theta(X_0 - \mathrm{shift})$
(`supplement.tex`, Eq. (53)). -/
theorem tendsto_optPointHatR_one {V₁ : ℝ → ℝ} (hV₁_meas : AEStronglyMeasurable V₁)
    {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hV₁_lo : ∀ X, c₁ ≤ V₁ X) (hV₁_hi : ∀ X, V₁ X ≤ C₁)
    {X₀ : ℝ} (hV₁_cont : ContinuousAt V₁ X₀) :
    Tendsto (fun s => optPointHatR V₁ s X₀) (𝓝[<] 1) (𝓝 (Real.log (V₁ X₀))) := by
  have hV₁_ae : ∀ᵐ X, ‖V₁ X‖ ≤ C₁ := Eventually.of_forall fun X => by
    rw [Real.norm_of_nonneg (hc₁.le.trans (hV₁_lo X))]; exact hV₁_hi X
  have hsub : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun s : ℝ => 1 - s) 1 :=
        (by fun_prop : Continuous fun s : ℝ => 1 - s).continuousAt
      simpa only [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr hs
  have ht_R : Tendsto (fun s => calR V₁ s X₀) (𝓝[<] 1) (𝓝 (V₁ X₀)) := by
    have ht := (TauCeti.tendsto_heatKernel_convolution (E := ℝ) hV₁_meas hV₁_ae hV₁_cont).comp
      (Filter.Tendsto.prodMk hsub tendsto_const_nhds)
    exact ht.congr fun s => by
      simp only [Function.comp_apply]
      rw [calR_def, integral_heatKernel1D_eq_convolution]
  have hlog : ContinuousAt Real.log (V₁ X₀) :=
    Real.continuousAt_log (hc₁.trans_le (hV₁_lo X₀)).ne'
  exact (hlog.tendsto.comp ht_R).congr fun s => (optPointHatR_def V₁ s X₀).symm

/-- Specialization of `tendsto_optPointHatR_one` to `weightV1 lam c shift` at
$X_0 \ne \mathrm{shift}$. -/
theorem tendsto_optPointHatR_weightV1_one (lam c shift : ℝ) {X₀ : ℝ} (hX₀ : X₀ ≠ shift) :
    Tendsto (fun s => optPointHatR (weightV1 lam c shift) s X₀) (𝓝[<] 1)
      (𝓝 (lam * c * heaviside (X₀ - shift))) := by
  have hcont : ContinuousAt (weightV1 lam c shift) X₀ := by
    rw [funext (weightV1_def lam c shift)]
    have hsub_ne : X₀ - shift ≠ 0 := sub_ne_zero.mpr hX₀
    have hc_h : ContinuousAt (fun X => heaviside (X - shift)) X₀ :=
      (continuousAt_heaviside hsub_ne).comp (f := fun X => X - shift)
        (continuousAt_id.sub continuousAt_const)
    exact Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hc_h)
  have ht := tendsto_optPointHatR_one (measurable_weightV1 lam c shift).aestronglyMeasurable
    (Real.exp_pos (-|lam * c|)) (exp_neg_abs_le_weightV1 lam c shift)
    (weightV1_le_exp_abs lam c shift) hcont
  rwa [weightV1_def, Real.log_exp] at ht

/-! ## Annealed Time-Reversal Symmetries & Fig. 2 Non-Vacuity -/

private lemma integral_sub_left_eq_self_real (f : ℝ → ℝ) (d : ℝ) :
    (∫ x : ℝ, f (d - x)) = ∫ x : ℝ, f x :=
  MeasureTheory.integral_sub_left_eq_self f volume d

/-- For step weights $\mathcal{V}_0(X) = \mathrm{e}^{\lambda c\,\theta(X)}$ and
$\mathcal{V}_1(X) = \mathrm{e}^{\lambda c\,\theta(X - \mathrm{shift})}$, reflecting $X' \mapsto
\mathrm{shift} - X'$ exchanges $\mathcal{V}_1$ and $\mathrm{e}^{\lambda c}/\mathcal{V}_0$ a.e.
($X' \ne 0$). -/
theorem weightV1_comp_shift_sub (lam c shift : ℝ) :
    ∀ᵐ X' : ℝ, weightV1 lam c shift (shift - X') =
      Real.exp (lam * c) / weightV0 lam c X' := by
  filter_upwards [show ∀ᵐ X' : ℝ, X' ≠ 0 by rw [ae_iff]; simp] with X' hX'
  rw [weightV1_def, weightV0_def, show shift - X' - shift = -X' by ring, ← Real.exp_sub]
  congr 1; linarith [mul_comm (lam * c) (heaviside X' + heaviside (-X')),
    congrArg (lam * c * ·) (heaviside_add_neg hX')]

/-- Reflection identity between the backward propagator $\mathcal{R}_{1-s}(\mathrm{shift} - X)$
and the shifted forward propagator $\int \mathcal{G}_s(X - X')\,\frac{1}{\mathcal{V}_0(X')}\,
\mathrm{d}X'$ (`letter.tex`, Fig. 2 caption). -/
theorem calR_one_sub_shift_sub (lam c shift s X : ℝ) :
    calR (weightV1 lam c shift) (1 - s) (shift - X) =
      Real.exp (lam * c) *
        ∫ X', heatKernel1D s (X - X') * (weightV0 lam c X')⁻¹ := by
  rw [calR_def, sub_sub_cancel, ← integral_sub_left_eq_self_real
    (fun X' => heatKernel1D s (shift - X - X') * weightV1 lam c shift X') shift,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [weightV1_comp_shift_sub lam c shift] with Y' hV
  rw [hV, show shift - X - (shift - Y') = -(X - Y') by ring, heatKernel1D_neg, div_eq_mul_inv]; ring

/-- Dual reflection identity for the forward annealed factor with homogeneous initial profile
$\bar{r}(X') \equiv r_0$: $\mathrm{e}^{\lambda c} \int \mathcal{G}_{1-s}(X - X')
\frac{r_0}{\mathcal{V}_0(X')}\,\mathrm{d}X' = r_0 \mathcal{R}_s(\mathrm{shift} - X)$. -/
theorem forwardFactorAnnealed_const_one_sub_shift_sub (r₀ lam c shift s X : ℝ) :
    forwardFactorAnnealed (fun _ => r₀) (weightV0 lam c) (1 - s) (shift - X) =
      r₀ * Real.exp (-(lam * c)) * calR (weightV1 lam c shift) s X := by
  rw [forwardFactorAnnealed_def, calR_def, ← integral_sub_left_eq_self_real
    (fun X' => heatKernel1D (1 - s) (shift - X - X') * (r₀ / weightV0 lam c X')) shift,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [show ∀ᵐ Y' : ℝ, Y' ≠ shift by rw [ae_iff]; simp] with Y' hY'
  have hV : (weightV0 lam c (shift - Y'))⁻¹ = Real.exp (-(lam * c)) * weightV1 lam c shift Y' := by
    rw [weightV0_def, weightV1_def, ← Real.exp_neg, ← Real.exp_add]; congr 1
    have hadd := heaviside_add_neg (sub_ne_zero.mpr hY')
    rw [show -(Y' - shift) = shift - Y' by ring] at hadd
    linarith [congrArg (lam * c * ·) hadd]
  rw [show shift - X - (shift - Y') = -(X - Y') by ring, heatKernel1D_neg, div_eq_mul_inv, hV]
  ring

/-- General step-profile reflection identity for the annealed optimal point-particle density
(`letter.tex`, Fig. 2 caption): at homogeneous initial density $\bar{r}_- = \bar{r}_+ = r_0$,
$r_{\mathcal{A}}(\mathrm{shift} - X, 1 - s) = r_{\mathcal{A}}(X, s)$. -/
theorem optPointDensityAnnealed_const_timeReversal (r₀ lam c shift s X : ℝ) :
    optPointDensityAnnealed (fun _ => r₀) (weightV0 lam c) (weightV1 lam c shift)
        (1 - s) (shift - X) =
      optPointDensityAnnealed (fun _ => r₀) (weightV0 lam c) (weightV1 lam c shift) s X := by
  rw [optPointDensityAnnealed_eq_mul_forwardFactor, optPointDensityAnnealed_eq_mul_forwardFactor,
    calR_one_sub_shift_sub, forwardFactorAnnealed_const_one_sub_shift_sub,
    forwardFactorAnnealed_def]
  have h1 : (∫ X', heatKernel1D s (X - X') * (r₀ / weightV0 lam c X')) =
      r₀ * ∫ X', heatKernel1D s (X - X') * (weightV0 lam c X')⁻¹ := by
    rw [← integral_const_mul]; congr 1; ext X'; rw [div_eq_mul_inv]; ring
  have hexp : Real.exp (lam * c) * Real.exp (-(lam * c)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h1]
  calc _ = (Real.exp (lam * c) * Real.exp (-(lam * c))) * calR (weightV1 lam c shift) s X *
          (r₀ * ∫ X', heatKernel1D s (X - X') * (weightV0 lam c X')⁻¹) := by ring
    _ = _ := by rw [hexp, one_mul]

/-- Step-profile time-reversal corollary for `stepProfile rMinus rPlus`: when $r_- = r_+$, the
annealed optimal point-particle density obeys
$r_{\mathcal{A}}(\mathrm{shift} - X, 1 - s) = r_{\mathcal{A}}(X, s)$ (`letter.tex`, Fig. 2
caption). -/
theorem optPointDensityAnnealed_stepProfile_timeReversal {rMinus rPlus : ℝ}
    (hr : rMinus = rPlus) (lam c shift s X : ℝ) :
    optPointDensityAnnealed (stepProfile rMinus rPlus) (weightV0 lam c) (weightV1 lam c shift)
        (1 - s) (shift - X) =
      optPointDensityAnnealed (stepProfile rMinus rPlus) (weightV0 lam c) (weightV1 lam c shift)
        s X := by
  have hstep : stepProfile rMinus rPlus = fun _ => rPlus := funext fun Y => by
    subst hr; rw [stepProfile_def]; split_ifs <;> rfl
  rw [hstep]
  exact optPointDensityAnnealed_const_timeReversal rPlus lam c shift s X

/-- Excess mass symmetry on the point-particle coordinate: when $r(\mathrm{shift} - Y, 1 - s) =
r(Y, s)$ and $z(1 - s) + z(s) = \mathrm{shift}$, the integral transformation gives
$\int_{z(1-s)}^{\mathrm{shift} - X} r(Y, 1 - s)\,\mathrm{d}Y = -\int_{z(s)}^X r(Y, s)\,
\mathrm{d}Y$. -/
theorem intervalIntegral_timeReversal_coord {r : ℝ → ℝ → ℝ} {z : ℝ → ℝ} {shift s X : ℝ}
    (hr_sym : ∀ Y, r (shift - Y) (1 - s) = r Y s)
    (hz_sym : z (1 - s) + z s = shift) :
    (∫ Y in z (1 - s)..(shift - X), r Y (1 - s)) = -∫ Y in z s..X, r Y s := by
  have h1 : (∫ Y in z s..X, r (shift - Y) (1 - s)) = ∫ Y in z s..X, r Y s :=
    intervalIntegral.integral_congr fun Y _ => hr_sym Y
  have h2 := intervalIntegral.integral_comp_sub_left (fun Y => r Y (1 - s)) shift (a := z s)
    (b := X)
  rw [show shift - z s = z (1 - s) by linarith,
    intervalIntegral.integral_symm (z (1 - s)) (shift - X)] at h2
  linarith

/-- Hard-rod coordinate reflection symmetry (`letter.tex`, Fig. 2 caption): when $r$ satisfies
$r(\mathrm{shift} - Y, 1 - s) = r(Y, s)$ and the tracer trajectory satisfies
$z(1 - s) + z(s) = \mathrm{shift}$, the Lagrangian-to-Eulerian coordinate map obeys
$x(\mathrm{shift} - X, 1 - s) = \mathrm{shift} - x(X, s)$. -/
theorem optHardRodCoord_timeReversal (a : ℝ) {r : ℝ → ℝ → ℝ} {z : ℝ → ℝ} {shift s X : ℝ}
    (hr_sym : ∀ Y, r (shift - Y) (1 - s) = r Y s)
    (hz_sym : z (1 - s) + z s = shift) :
    optHardRodCoord a r z (shift - X) (1 - s) = shift - optHardRodCoord a r z X s := by
  rw [optHardRodCoord_def, optHardRodCoord_def, invFreeVolumeCoord_def, invFreeVolumeCoord_def,
    intervalIntegral_timeReversal_coord hr_sym hz_sym]
  ring

/-- Eulerian hard-rod density time-reversal symmetry (`letter.tex`, Fig. 2 caption):
under $r(\mathrm{shift} - X, 1 - s) = r(X, s)$, the hard-rod density at the reflected coordinate
satisfies $\rho(x(\mathrm{shift} - X, 1 - s), 1 - s) = \rho(x(X, s), s)$. -/
theorem optHardRodDensity_timeReversal (a : ℝ) {r : ℝ → ℝ → ℝ} {shift s X : ℝ}
    (hr_sym : ∀ Y, r (shift - Y) (1 - s) = r Y s) :
    optHardRodDensity a r (shift - X) (1 - s) = optHardRodDensity a r X s := by
  rw [optHardRodDensity_def, optHardRodDensity_def, hr_sym]

/-- Specialization to the annealed tracer-position trajectory (`letter.tex`, Fig. 2c caption):
with `shift = ξ`, homogeneous initial profile `stepProfile rBar rBar`, and symmetric tracer
midpoint $z(1 - s) + z(s) = \xi$, the Eulerian hard-rod profile obeys
$\rho_{\mathcal{A}}^{\mathrm{tp}}(\xi - x(X, s), 1 - s) =
\rho_{\mathcal{A}}^{\mathrm{tp}}(x(X, s), s)$. -/
theorem optHardRod_tracer_timeReversal (a rBar lam c ξ : ℝ) (z : ℝ → ℝ)
    (hz_sym : ∀ s, z (1 - s) + z s = ξ) (s X : ℝ) :
    let rA := fun Y t =>
      optPointDensityAnnealed (stepProfile rBar rBar) (weightV0 lam c) (weightV1 lam c ξ) t Y
    optHardRodCoord a rA z (ξ - X) (1 - s) = ξ - optHardRodCoord a rA z X s ∧
      optHardRodDensity a rA (ξ - X) (1 - s) = optHardRodDensity a rA X s := by
  intro rA
  have hr_sym : ∀ Y, rA (ξ - Y) (1 - s) = rA Y s := fun Y =>
    optPointDensityAnnealed_stepProfile_timeReversal rfl lam c ξ s Y
  exact ⟨optHardRodCoord_timeReversal a hr_sym (hz_sym s),
    optHardRodDensity_timeReversal a hr_sym⟩

/-- Cole–Hopf point-particle MFT current $J_r(X, s) = Q(X, s)\,\partial_X P(X, s) -
P(X, s)\,\partial_X Q(X, s)$, matching $J_r = -\partial_X r + 2 r \partial_X \hat{r}$ for
$r = Q P$ and $\hat{r} = \ln P$. -/
def coleHopfCurrent (Q P : ℝ → ℝ → ℝ) (X s : ℝ) : ℝ :=
  Q X s * deriv (fun Y => P Y s) X - P X s * deriv (fun Y => Q Y s) X

theorem coleHopfCurrent_def (Q P : ℝ → ℝ → ℝ) (X s : ℝ) :
    coleHopfCurrent Q P X s =
      Q X s * deriv (fun Y => P Y s) X - P X s * deriv (fun Y => Q Y s) X := by
  rw [coleHopfCurrent]

/-- Continuity equation $\partial_s (Q P) = -\partial_X J_r$ for any forward/backward heat
pair $(Q, P)$ with $J_r = Q \partial_X P - P \partial_X Q$. -/
theorem hasDerivAt_invColeHopfR_eq_neg_deriv_coleHopfCurrent {Q P : ℝ → ℝ → ℝ} {I : Set ℝ}
    (hQ : IsHeatSolution Q I) (hP : IsBackwardHeatSolution P I) {s : ℝ} (hs : s ∈ I) (X : ℝ) :
    HasDerivAt (fun t => invColeHopfR Q P X t)
        (-deriv (fun Y => coleHopfCurrent Q P Y s) X) s ∧
      HasDerivAt (fun Y => coleHopfCurrent Q P Y s)
        (Q X s * iteratedDeriv 2 (fun Y => P Y s) X -
          P X s * iteratedDeriv 2 (fun Y => Q Y s) X) X := by
  obtain ⟨hQ_cd, hQ_t⟩ := (isHeatSolution_iff Q I).mp hQ X s hs
  obtain ⟨hP_cd, hP_t⟩ := (isBackwardHeatSolution_iff P I).mp hP X s hs
  have hQ_xx : HasDerivAt (deriv fun Y => Q Y s) (iteratedDeriv 2 (fun Y => Q Y s) X) X := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hQ_cd.differentiable_deriv_two X).hasDerivAt
  have hP_xx : HasDerivAt (deriv fun Y => P Y s) (iteratedDeriv 2 (fun Y => P Y s) X) X := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hP_cd.differentiable_deriv_two X).hasDerivAt
  have hJx : HasDerivAt (fun Y => coleHopfCurrent Q P Y s)
      (Q X s * iteratedDeriv 2 (fun Y => P Y s) X -
        P X s * iteratedDeriv 2 (fun Y => Q Y s) X) X :=
    ((((hQ_cd.differentiable (by norm_num) X).hasDerivAt.mul hP_xx).sub
      ((hP_cd.differentiable (by norm_num) X).hasDerivAt.mul hQ_xx)).congr_of_eventuallyEq
      (Eventually.of_forall fun Y => (coleHopfCurrent_def Q P Y s).symm)).congr_deriv (by ring)
  exact ⟨((hQ_t.mul hP_t).congr_of_eventuallyEq
      (Eventually.of_forall fun t => (invColeHopfR_def Q P X t).symm)).congr_deriv
      (by rw [hJx.deriv]; ring), hJx⟩

/-- Time-reversal symmetry of the annealed Cole–Hopf point-particle MFT current
(`letter.tex`, Fig. 2 caption): for homogeneous initial profile $\bar{r} \equiv r_0$ and
$s \in (0, 1)$, $J_r(\mathrm{shift} - X, 1 - s) = J_r(X, s)$. -/
theorem optPointCurrent_timeReversal (r₀ lam c shift : ℝ) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (X : ℝ) :
    let Q := fun Y t => forwardFactorAnnealed (fun _ => r₀) (weightV0 lam c) t Y
    let P := fun Y t => calR (weightV1 lam c shift) t Y
    coleHopfCurrent Q P (shift - X) (1 - s) = coleHopfCurrent Q P X s := by
  intro Q P
  let F : ℝ → ℝ := fun Y => ∫ X', heatKernel1D s (Y - X') * (weightV0 lam c X')⁻¹
  have hQ_eq : ∀ Y, Q Y s = r₀ * F Y := fun Y => by
    dsimp only [Q, F]; rw [forwardFactorAnnealed_def, ← integral_const_mul]
    congr 1; ext X'; rw [div_eq_mul_inv]; ring
  have hP_sym : ∀ Y, P (shift - Y) (1 - s) = Real.exp (lam * c) * F Y :=
    calR_one_sub_shift_sub lam c shift s
  have hQ_sym : ∀ Y, Q (shift - Y) (1 - s) = r₀ * Real.exp (-(lam * c)) * P Y s :=
    forwardFactorAnnealed_const_one_sub_shift_sub r₀ lam c shift s
  have hV₁_norm : ∀ Y, ‖weightV1 lam c shift Y‖ ≤ Real.exp |lam * c| := fun Y => by
    rw [Real.norm_of_nonneg (weightV1_pos lam c shift Y).le]
    exact weightV1_le_exp_abs lam c shift Y
  have hP_diff : Differentiable ℝ (fun Y => P Y s) :=
    (contDiff_calR hV₁_norm hs.2).differentiable (by simp)
  have hP1_diff : Differentiable ℝ (fun Y => P Y (1 - s)) :=
    (contDiff_calR hV₁_norm (by linarith [hs.1])).differentiable (by simp)
  have hV₀inv_norm : ∀ Y, ‖(weightV0 lam c Y)⁻¹‖ ≤ Real.exp |lam * c| := fun Y => by
    rw [norm_inv, Real.norm_of_nonneg (weightV0_pos lam c Y).le,
      inv_le_comm₀ (weightV0_pos lam c Y) (Real.exp_pos _), ← Real.exp_neg]
    exact exp_neg_abs_le_weightV0 lam c Y
  have hF_diff : Differentiable ℝ F := by
    have heq : F = ((TauCeti.heatKernel (E := ℝ) s) ⋆ fun Y => (weightV0 lam c Y)⁻¹) :=
      funext fun Y => integral_heatKernel1D_eq_convolution s _ Y
    rw [heq]; exact (TauCeti.contDiff_heatKernel_convolution (E := ℝ) hs.1
      (Eventually.of_forall hV₀inv_norm)).differentiable (by simp)
  have hQ1_diff : Differentiable ℝ (fun Y => Q Y (1 - s)) := by
    have heq : (fun Y => Q Y (1 - s)) = fun Y => r₀ * Real.exp (-(lam * c)) * P (shift - Y) s :=
      funext fun Y => by have h := hQ_sym (shift - Y); rwa [sub_sub_cancel] at h
    rw [heq]; exact (hP_diff.comp (differentiable_const shift |>.sub differentiable_id)).const_mul _
  have hsub : HasDerivAt (fun Y : ℝ => shift - Y) (-1) X := by
    simpa using (hasDerivAt_id X).const_sub shift
  have hQ_deriv : deriv (fun Y => Q Y s) X = r₀ * deriv F X :=
    (((hF_diff X).hasDerivAt.const_mul r₀).congr_of_eventuallyEq
      (Eventually.of_forall hQ_eq)).deriv
  have hP1_deriv : -deriv (fun Y => P Y (1 - s)) (shift - X) = Real.exp (lam * c) * deriv F X :=
    (((hP1_diff (shift - X)).hasDerivAt.comp X hsub).congr_deriv (by ring)).unique
      (((hF_diff X).hasDerivAt.const_mul (Real.exp (lam * c))).congr_of_eventuallyEq
        (Eventually.of_forall hP_sym))
  have hQ1_deriv : -deriv (fun Y => Q Y (1 - s)) (shift - X) =
      r₀ * Real.exp (-(lam * c)) * deriv (fun Y => P Y s) X :=
    (((hQ1_diff (shift - X)).hasDerivAt.comp X hsub).congr_deriv (by ring)).unique
      (((hP_diff X).hasDerivAt.const_mul (r₀ * Real.exp (-(lam * c)))).congr_of_eventuallyEq
        (Eventually.of_forall hQ_sym))
  have hexp : Real.exp (lam * c) * Real.exp (-(lam * c)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [coleHopfCurrent_def, coleHopfCurrent_def, hQ_sym X, hP_sym X, hQ_eq X, hQ_deriv,
    show deriv (fun Y => P Y (1 - s)) (shift - X) = -(Real.exp (lam * c) * deriv F X) by linarith,
    show deriv (fun Y => Q Y (1 - s)) (shift - X) =
      -(r₀ * Real.exp (-(lam * c)) * deriv (fun Y => P Y s) X) by linarith]
  calc _ = (Real.exp (lam * c) * Real.exp (-(lam * c))) *
          (r₀ * F X * deriv (fun Y => P Y s) X - P X s * (r₀ * deriv F X)) := by ring
    _ = _ := by rw [hexp, one_mul]

private lemma continuous_optPointDensityAnnealed_step (rBar lam c shift : ℝ) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    Continuous (fun Y => optPointDensityAnnealed (stepProfile rBar rBar) (weightV0 lam c)
      (weightV1 lam c shift) s Y) := by
  have hstep : stepProfile rBar rBar = fun _ => rBar := funext fun Y => by
    rw [stepProfile_def]; split_ifs <;> rfl
  have hmft := (optPointDensityAnnealed_solves_mft (rBar := stepProfile rBar rBar)
    (V₀ := weightV0 lam c) (V₁ := weightV1 lam c shift)
    (measurable_weightV1 lam c shift).aestronglyMeasurable
    (Mr := |rBar|) (fun Y => by rw [hstep]; exact le_rfl)
    (Real.exp_pos (-|lam * c|)) (exp_neg_abs_le_weightV0 lam c)
    (Real.exp_pos (-|lam * c|)) (exp_neg_abs_le_weightV1 lam c shift)
    (weightV1_le_exp_abs lam c shift)).2.2
  exact ((isPointParticleMFTSolution_iff _ _ _).mp hmft 0 s hs).1.continuous

/-- Hard-rod coordinate reflection symmetry for the integrated-current trajectory
(`letter.tex`, Fig. 2d caption): when $r(a j - Y, 1 - s) = r(Y, s)$ and the particle mass
between the reflected and actual tracer positions equals $j$, i.e.
$\int_{a j - z(1 - s)}^{z(s)} r(Y, s)\,\mathrm{d}Y = j$, the Eulerian coordinate obeys the
origin-centered reflection $x(a j - X, 1 - s) = -x(X, s)$. -/
theorem optHardRodCoord_current_timeReversal (a j : ℝ) {r : ℝ → ℝ → ℝ} {z : ℝ → ℝ} {s X : ℝ}
    (hr_sym : ∀ Y, r (a * j - Y) (1 - s) = r Y s)
    (hr_int : ∀ u v, IntervalIntegrable (fun Y => r Y s) volume u v)
    (hmass : (∫ Y in (a * j - z (1 - s))..(z s), r Y s) = j) :
    optHardRodCoord a r z (a * j - X) (1 - s) = -optHardRodCoord a r z X s := by
  rw [optHardRodCoord_def, optHardRodCoord_def, invFreeVolumeCoord_def, invFreeVolumeCoord_def]
  have hcov := intervalIntegral.integral_comp_sub_left (fun Y => r Y (1 - s)) (a * j)
    (a := X) (b := a * j - z (1 - s))
  rw [show a * j - (a * j - z (1 - s)) = z (1 - s) by ring] at hcov
  have hcongr : (∫ U in X..(a * j - z (1 - s)), r (a * j - U) (1 - s)) =
      ∫ U in X..(a * j - z (1 - s)), r U s :=
    intervalIntegral.integral_congr fun U _ => hr_sym U
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hr_int (z s) X) (hr_int X (a * j - z (1 - s)))
  rw [intervalIntegral.integral_symm (a * j - z (1 - s)) (z s), hmass] at hsplit
  rw [← hcov, hcongr,
    show (∫ U in X..(a * j - z (1 - s)), r U s) = -j - ∫ U in z s..X, r U s by linarith]
  ring

/-- Specialization to the annealed integrated-current trajectory (`letter.tex`, Fig. 2d caption):
for homogeneous initial profile `stepProfile rBar rBar`, $s \in (0, 1)$, and a tracer trajectory
satisfying $\int_{a j - z(1 - s)}^{z(s)} r_{\mathcal{A}}(Y, s)\,\mathrm{d}Y = j$, the Eulerian
hard-rod coordinate reflects around the origin, $x(a j - X, 1 - s) = -x(X, s)$, and preserves the
Eulerian density $\rho_{\mathcal{A}}^{\mathrm{ic}}(-x, 1 - s) =
\rho_{\mathcal{A}}^{\mathrm{ic}}(x, s)$. -/
theorem optHardRod_current_timeReversal (a rBar lam c j : ℝ) (z : ℝ → ℝ) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1)
    (hmass : (∫ Y in (a * j - z (1 - s))..(z s),
      optPointDensityAnnealed (stepProfile rBar rBar) (weightV0 lam c)
        (weightV1 lam c (a * j)) s Y) = j)
    (X : ℝ) :
    let rA := fun Y t =>
      optPointDensityAnnealed (stepProfile rBar rBar) (weightV0 lam c)
        (weightV1 lam c (a * j)) t Y
    optHardRodCoord a rA z (a * j - X) (1 - s) = -optHardRodCoord a rA z X s ∧
      optHardRodDensity a rA (a * j - X) (1 - s) = optHardRodDensity a rA X s := by
  intro rA
  have hr_sym : ∀ Y, rA (a * j - Y) (1 - s) = rA Y s := fun Y =>
    optPointDensityAnnealed_stepProfile_timeReversal rfl lam c (a * j) s Y
  have hr_cont : Continuous (fun Y => rA Y s) :=
    continuous_optPointDensityAnnealed_step rBar lam c (a * j) hs
  exact ⟨optHardRodCoord_current_timeReversal a j hr_sym
      (fun u v => hr_cont.intervalIntegrable (μ := volume) u v) hmass,
    optHardRodDensity_timeReversal a hr_sym⟩

/-- Physical $s = 1$ boundary condition for the mass between reflected and actual tracer
positions: when $a \ne 0$, $z(0) = 0$, and $x(a j, 1) = 0$, the integrated point-particle density
satisfies $\int_{a j - z(0)}^{z(1)} r(Y, 1)\,\mathrm{d}Y = j$. -/
theorem mass_between_tracers_at_one {a j : ℝ} {r : ℝ → ℝ → ℝ} {z : ℝ → ℝ}
    (ha : a ≠ 0) (hz0 : z 0 = 0)
    (hx1 : optHardRodCoord a r z (a * j) 1 = 0) :
    (∫ Y in (a * j - z 0)..(z 1), r Y 1) = j := by
  rw [optHardRodCoord_def, invFreeVolumeCoord_def,
    intervalIntegral.integral_symm (a * j) (z 1)] at hx1
  rw [hz0, sub_zero]
  have hsub : j - ∫ Y in (a * j)..(z 1), r Y 1 = 0 :=
    (mul_eq_zero.mp (by linarith : a * (j - ∫ Y in (a * j)..(z 1), r Y 1) = 0)).resolve_left ha
  linarith

/-- Time derivative of the mass between reflected and actual tracers vanishes under continuity
$\partial_s r = -\partial_X J_r$, time-reversal symmetries of $r$ and $J_r$, and tracer rank
conservation $\dot{z}(s)\,r(z(s), s) = J_r(z(s), s)$. -/
theorem hasDerivAt_mass_between_tracers {a j s₀ : ℝ} {z z' : ℝ → ℝ}
    {r dtr Jr dXJr : ℝ → ℝ → ℝ}
    (hz_s : HasDerivAt z (z' s₀) s₀) (hz_1s : HasDerivAt z (z' (1 - s₀)) (1 - s₀))
    (hr_cont : Continuous (fun p : ℝ × ℝ => r p.1 p.2))
    (hdtr_cont : Continuous (fun p : ℝ × ℝ => dtr p.1 p.2))
    (hdtr : ∀ Y t, HasDerivAt (fun s => r Y s) (dtr Y t) t)
    (hcont_eq : ∀ Y, dtr Y s₀ = -dXJr Y s₀)
    (hJ_deriv : ∀ Y, HasDerivAt (fun U => Jr U s₀) (dXJr Y s₀) Y)
    (hdXJr_cont : Continuous (fun Y => dXJr Y s₀))
    (hr_sym : r (a * j - z (1 - s₀)) s₀ = r (z (1 - s₀)) (1 - s₀))
    (hJ_sym : Jr (a * j - z (1 - s₀)) s₀ = Jr (z (1 - s₀)) (1 - s₀))
    (hrank_s : z' s₀ * r (z s₀) s₀ = Jr (z s₀) s₀)
    (hrank_1s : z' (1 - s₀) * r (z (1 - s₀)) (1 - s₀) = Jr (z (1 - s₀)) (1 - s₀)) :
    HasDerivAt (fun s => ∫ Y in (a * j - z (1 - s))..(z s), r Y s) 0 s₀ := by
  have hu : HasDerivAt (fun s => a * j - z (1 - s)) (z' (1 - s₀)) s₀ :=
    ((hz_1s.comp s₀ (by simpa using (hasDerivAt_id s₀).const_sub 1)).const_sub
      (a * j)).congr_deriv (by ring)
  have hL := hasDerivAt_intervalIntegral_left_param hu hr_cont hdtr_cont hdtr (x := 0)
  have hR := hasDerivAt_intervalIntegral_left_param hz_s hr_cont hdtr_cont hdtr (x := 0)
  have hdecomp : ∀ s, (∫ Y in (a * j - z (1 - s))..(z s), r Y s) =
      (∫ Y in (a * j - z (1 - s))..0, r Y s) - (∫ Y in z s..0, r Y s) := fun s => by
    have hr_y : Continuous (fun Y => r Y s) := hr_cont.comp (continuous_id.prodMk continuous_const)
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hr_y.intervalIntegrable (μ := volume) (a * j - z (1 - s)) (z s))
      (hr_y.intervalIntegrable (μ := volume) (z s) 0)]
  have hdtr_y : Continuous (fun Y => dtr Y s₀) :=
    hdtr_cont.comp (continuous_id.prodMk continuous_const)
  have hdt_add := intervalIntegral.integral_add_adjacent_intervals
    (hdtr_y.intervalIntegrable (μ := volume) (a * j - z (1 - s₀)) (z s₀))
    (hdtr_y.intervalIntegrable (μ := volume) (z s₀) 0)
  have hint_dt : (∫ Y in (a * j - z (1 - s₀))..(z s₀), dtr Y s₀) =
      Jr (a * j - z (1 - s₀)) s₀ - Jr (z s₀) s₀ := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun Y _ => hJ_deriv Y)
      (hdXJr_cont.intervalIntegrable (μ := volume) (a * j - z (1 - s₀)) (z s₀))
    simp_rw [hcont_eq, intervalIntegral.integral_neg, hftc]; ring
  refine ((hL.sub hR).congr_of_eventuallyEq (Eventually.of_forall hdecomp)).congr_deriv ?_
  have hdiff : (∫ Y in (a * j - z (1 - s₀))..0, dtr Y s₀) - (∫ Y in z s₀..0, dtr Y s₀) =
      Jr (a * j - z (1 - s₀)) s₀ - Jr (z s₀) s₀ := by linarith
  rw [hr_sym]; rw [hJ_sym] at hdiff; linarith

/-- Conservation of the mass between reflected and actual tracers across $s \in [0, 1]$:
continuity $\partial_s r = -\partial_X J_r$, time-reversal symmetries
$r(a j - Y, 1 - s) = r(Y, s)$ and $J_r(a j - Y, 1 - s) = J_r(Y, s)$, tracer rank conservation
$\dot{z}(s)\,r(z(s), s) = J_r(z(s), s)$, and $z(0) = 0$, $x(a j, 1) = 0$ ($a \ne 0$) imply
$\int_{a j - z(1 - s)}^{z(s)} r(Y, s)\,\mathrm{d}Y = j$ for all $s \in [0, 1]$. -/
theorem mass_between_tracers_const_of_continuity {a j : ℝ} {z z' : ℝ → ℝ}
    {r dtr Jr dXJr : ℝ → ℝ → ℝ}
    (ha : a ≠ 0) (hz0 : z 0 = 0) (hx1 : optHardRodCoord a r z (a * j) 1 = 0)
    (hz_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt z (z' s) s)
    (hr_cont : Continuous (fun p : ℝ × ℝ => r p.1 p.2))
    (hdtr_cont : Continuous (fun p : ℝ × ℝ => dtr p.1 p.2))
    (hdtr : ∀ Y t, HasDerivAt (fun s => r Y s) (dtr Y t) t)
    (hcont_eq : ∀ Y, ∀ s ∈ Icc (0 : ℝ) 1, dtr Y s = -dXJr Y s)
    (hJ_deriv : ∀ Y, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun U => Jr U s) (dXJr Y s) Y)
    (hdXJr_cont : ∀ s ∈ Icc (0 : ℝ) 1, Continuous (fun Y => dXJr Y s))
    (hr_sym : ∀ Y, ∀ s ∈ Icc (0 : ℝ) 1, r (a * j - Y) (1 - s) = r Y s)
    (hJ_sym : ∀ Y, ∀ s ∈ Icc (0 : ℝ) 1, Jr (a * j - Y) (1 - s) = Jr Y s)
    (hrank : ∀ s ∈ Icc (0 : ℝ) 1, z' s * r (z s) s = Jr (z s) s) :
    ∀ s ∈ Icc (0 : ℝ) 1, (∫ Y in (a * j - z (1 - s))..(z s), r Y s) = j := by
  let M : ℝ → ℝ := fun s => ∫ Y in (a * j - z (1 - s))..(z s), r Y s
  have hM_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt M 0 t := fun t ht => by
    have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hr_s := hr_sym (z (1 - t)) (1 - t) h1t
    have hJ_s := hJ_sym (z (1 - t)) (1 - t) h1t
    rw [sub_sub_cancel] at hr_s hJ_s
    exact hasDerivAt_mass_between_tracers (hz_deriv t ht) (hz_deriv (1 - t) h1t)
      hr_cont hdtr_cont hdtr (fun Y => hcont_eq Y t ht) (fun Y => hJ_deriv Y t ht)
      (hdXJr_cont t ht) hr_s hJ_s (hrank t ht) (hrank (1 - t) h1t)
  have hM1 : M 1 = j := by
    dsimp only [M]; rw [sub_self]; exact mass_between_tracers_at_one ha hz0 hx1
  intro s hs
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · exact hM1
  · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope M (fun _ => 0) hlt
      (fun t ht => (hM_deriv t ⟨hs.1.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt)
      (fun t ht => hM_deriv t ⟨hs.1.trans ht.1.le, ht.2.le⟩)
    have hsub : M 1 - M s = 0 :=
      (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
    change M s = j; linarith

/-- Concrete non-vacuity witness for `optHardRod_current_timeReversal` on the Fig. 2d
integrated-current parameters ($a = 1$, $\bar{\rho} = 1/4$, $\bar{r} = 1/3$, $j = 3/8$,
$\lambda = 1$, $c = 1 / (1 + a\bar{r}) = 3/4$, $s = 1/2$): by the intermediate value theorem,
there exists $z_{\mathrm{mid}}$ satisfying $\int_{a j - z_{\mathrm{mid}}}^{z_{\mathrm{mid}}}
r_{\mathcal{A}}(Y, 1/2)\,\mathrm{d}Y = j$, yielding the origin-centered Eulerian reflection
$x(a j - X, 1 - 1/2) = -x(X, 1/2)$ and density symmetry for all $X \in \mathbb{R}$. -/
theorem optHardRod_current_timeReversal_fig2_nonvacuous :
    let a : ℝ := 1
    let ρBar : ℝ := 1 / 4
    let rBarVal : ℝ := renormDensity a ρBar
    let j : ℝ := 3 / 8
    let lam : ℝ := 1
    let c : ℝ := currentCoupling a rBarVal
    let rA : ℝ → ℝ → ℝ := fun Y t =>
      optPointDensityAnnealed (stepProfile rBarVal rBarVal) (weightV0 lam c)
        (weightV1 lam c (a * j)) t Y
    ∃ zMid : ℝ,
      (∫ Y in (a * j - zMid)..zMid, rA Y (1 / 2)) = j ∧
      ∀ X : ℝ,
        optHardRodCoord a rA (fun _ => zMid) (a * j - X) (1 - 1 / 2) =
          -optHardRodCoord a rA (fun _ => zMid) X (1 / 2) ∧
        optHardRodDensity a rA (a * j - X) (1 - 1 / 2) =
          optHardRodDensity a rA X (1 / 2) := by
  intro a ρBar rBarVal j lam c rA
  have hrBar_eq : rBarVal = 1 / 3 := by
    dsimp only [rBarVal, a, ρBar]; rw [renormDensity_def]; norm_num
  have hstep : stepProfile rBarVal rBarVal = fun _ => rBarVal := funext fun Y => by
    rw [stepProfile_def]; split_ifs <;> rfl
  have hs : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hr_cont : Continuous (fun Y => rA Y (1 / 2)) :=
    continuous_optPointDensityAnnealed_step rBarVal lam c (a * j) hs
  let cLo : ℝ := Real.exp (-|lam * c|) * (rBarVal / Real.exp |lam * c|)
  have hcLo_pos : 0 < cLo := by dsimp only [cLo]; rw [hrBar_eq]; positivity
  have hr_lo : ∀ Y, cLo ≤ rA Y (1 / 2) := fun Y => by
    dsimp only [rA, cLo]; rw [optPointDensityAnnealed_eq_mul_forwardFactor, hstep]
    have hR := (calR_pos_and_le (measurable_weightV1 lam c (a * j)).aestronglyMeasurable
      (Real.exp_pos (-|lam * c|)) (exp_neg_abs_le_weightV1 lam c (a * j))
      (weightV1_le_exp_abs lam c (a * j)) hs.2 Y).1
    have hQ : rBarVal / Real.exp |lam * c| ≤
        forwardFactorAnnealed (fun _ => rBarVal) (weightV0 lam c) (1 / 2) Y := by
      rw [forwardFactorAnnealed_def]
      refine heatKernel1D_conv_lower_bound (g := fun y => rBarVal / weightV0 lam c y) hs.1
        (measurable_const.div (measurable_weightV0 lam c)).aestronglyMeasurable
        (fun y => div_le_div₀ (by rw [hrBar_eq]; norm_num) le_rfl
          (weightV0_pos lam c y) (weightV0_le_exp_abs lam c y))
        (M := rBarVal / Real.exp (-|lam * c|)) (fun y => by
          rw [norm_div, Real.norm_of_nonneg (by rw [hrBar_eq]; norm_num),
            Real.norm_of_nonneg (weightV0_pos lam c y).le]
          exact div_le_div₀ (by rw [hrBar_eq]; norm_num) le_rfl
            (Real.exp_pos _) (exp_neg_abs_le_weightV0 lam c y)) Y
    exact mul_le_mul hR hQ (by rw [hrBar_eq]; positivity) (le_trans (by positivity) hR)
  let f : ℝ → ℝ := fun u => ∫ Y in (a * j - u)..u, rA Y (1 / 2)
  have hf_cont : Continuous f := by
    have heq : f = fun u => (∫ Y in (0 : ℝ)..u, rA Y (1 / 2)) -
        (∫ Y in (0 : ℝ)..(a * j - u), rA Y (1 / 2)) := funext fun u => by
      dsimp only [f]; linarith [intervalIntegral.integral_add_adjacent_intervals
        (hr_cont.intervalIntegrable (μ := volume) 0 (a * j - u))
        (hr_cont.intervalIntegrable (μ := volume) (a * j - u) u)]
    rw [heq]
    have hp := intervalIntegral.continuous_primitive
      (fun u v => hr_cont.intervalIntegrable (μ := volume) u v) 0
    exact hp.sub (hp.comp (continuous_const.sub continuous_id))
  let u₀ : ℝ := a * j / 2
  let u₁ : ℝ := a * j / 2 + j / cLo
  have hj_pos : 0 < j := by dsimp only [j]; norm_num
  have hf0 : f u₀ = 0 := by
    dsimp only [f, u₀]; rw [show a * j - a * j / 2 = a * j / 2 by ring,
      intervalIntegral.integral_same]
  have hf1 : j ≤ f u₁ := by
    have hle : a * j - u₁ ≤ u₁ := by dsimp only [u₁]; linarith [div_pos hj_pos hcLo_pos]
    have hmono := intervalIntegral.integral_mono_on hle intervalIntegrable_const
      (hr_cont.intervalIntegrable (μ := volume) _ _) (fun Y _ => hr_lo Y)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hval : (u₁ - (a * j - u₁)) * cLo = 2 * j := by
      dsimp only [u₁]; field_simp [hcLo_pos.ne']; ring
    calc j ≤ 2 * j := by linarith
      _ = (u₁ - (a * j - u₁)) * cLo := hval.symm
      _ ≤ f u₁ := hmono
  obtain ⟨zMid, _, hzMid⟩ := intermediate_value_Icc
    (by dsimp only [u₀, u₁]; linarith [div_pos hj_pos hcLo_pos] : u₀ ≤ u₁)
    hf_cont.continuousOn ⟨by linarith, hf1⟩
  exact ⟨zMid, hzMid, fun X =>
    optHardRod_current_timeReversal a rBarVal lam c j (fun _ => zMid) hs hzMid X⟩

/-- Explicit non-vacuity witness on the Fig. 2 parameters ($a = 1$, $\bar{\rho} = 1/4$,
$\bar{r} = 1/3$, $\xi = 3/2$, $j = 3/8$, $\lambda = 1$) verifying positivity, MFT PDE
satisfaction on $(0, 1)$, annealed time-reversal symmetry, and the hard-rod bijection. -/
theorem coleHopfTrajectories_fig2_nonvacuous :
    let a : ℝ := 1
    let ρBar : ℝ := 1 / 4
    let rBarVal : ℝ := renormDensity a ρBar
    let ξ : ℝ := 3 / 2
    let j : ℝ := 3 / 8
    let lam : ℝ := 1
    let c := tracerCoupling rBarVal
    let rBar : ℝ → ℝ := fun _ => rBarVal
    let V₀ := weightV0 lam c
    let V₁ := weightV1 lam c ξ
    rBarVal = 1 / 3 ∧ invRenormDensity a rBarVal = ρBar ∧
      c = 3 ∧ currentCoupling a rBarVal = 3 / 4 ∧
      0 < optPointDensityAnnealed rBar V₀ V₁ (1 / 2) 0 ∧
      IsPointParticleMFTSolution (fun X s => optPointDensityAnnealed rBar V₀ V₁ s X)
        (fun X s => optPointHatR V₁ s X) (Ioo 0 1) ∧
      IsPointParticleMFTSolution (fun X s => optPointDensityQuenched rBar V₁ s X)
        (fun X s => optPointHatR V₁ s X) (Ioo 0 1) ∧
      optPointDensityAnnealed rBar V₀ V₁ (1 - 1 / 3) (ξ - 1 / 4) =
        optPointDensityAnnealed rBar V₀ V₁ (1 / 3) (1 / 4) ∧
      j = 3 / 8 := by
  intro a ρBar rBarVal ξ j lam c rBar V₀ V₁
  have hrBar_eq : rBarVal = 1 / 3 := by
    dsimp only [rBarVal, a, ρBar]; rw [renormDensity_def]; norm_num
  have hinv_eq : invRenormDensity a rBarVal = ρBar := by
    rw [hrBar_eq, invRenormDensity_def]; dsimp only [a, ρBar]; norm_num
  have hc_eq : c = 3 := by
    dsimp only [c]; rw [tracerCoupling_def, hrBar_eq]; norm_num
  have hj_eq : currentCoupling a rBarVal = 3 / 4 := by
    rw [currentCoupling_def, hrBar_eq]; dsimp only [a]; norm_num
  have hpos := optPointDensityAnnealed_pos (rBar := rBar) (V₀ := V₀) (V₁ := V₁)
    aestronglyMeasurable_const (measurable_weightV0 lam c).aestronglyMeasurable
    (measurable_weightV1 lam c ξ).aestronglyMeasurable
    (cr := 1 / 3) (Mr := 1 / 3) (by positivity) (fun _ => by dsimp [rBar]; linarith [hrBar_eq])
    (fun _ => by dsimp [rBar]; linarith [hrBar_eq])
    (Real.exp_pos (-|lam * c|)) (exp_neg_abs_le_weightV0 lam c) (weightV0_le_exp_abs lam c)
    (Real.exp_pos (-|lam * c|)) (exp_neg_abs_le_weightV1 lam c ξ) (weightV1_le_exp_abs lam c ξ)
    (s := 1 / 2) ⟨by norm_num, by norm_num⟩ 0
  have hmftA := (optPointDensityAnnealed_solves_mft (rBar := rBar) (V₀ := V₀) (V₁ := V₁)
    (measurable_weightV1 lam c ξ).aestronglyMeasurable
    (Mr := 1 / 3) (fun _ => by dsimp [rBar]; rw [hrBar_eq]; norm_num)
    (Real.exp_pos (-|lam * c|)) (exp_neg_abs_le_weightV0 lam c)
    (Real.exp_pos (-|lam * c|)) (exp_neg_abs_le_weightV1 lam c ξ)
    (weightV1_le_exp_abs lam c ξ)).2.2
  have hmftQ := (optPointDensityQuenched_solves_mft (rBar := rBar) (V₁ := V₁)
    (measurable_weightV1 lam c ξ).aestronglyMeasurable
    (Mr := 1 / 3) (fun _ => by dsimp [rBar]; rw [hrBar_eq]; norm_num)
    (Real.exp_pos (-|lam * c|)) (exp_neg_abs_le_weightV1 lam c ξ)
    (weightV1_le_exp_abs lam c ξ)).2.2
  have htr : optPointDensityAnnealed rBar V₀ V₁ (1 - 1 / 3) (ξ - 1 / 4) =
      optPointDensityAnnealed rBar V₀ V₁ (1 / 3) (1 / 4) :=
    optPointDensityAnnealed_const_timeReversal rBarVal lam c ξ (1 / 3) (1 / 4)
  exact ⟨hrBar_eq, hinv_eq, hc_eq, hj_eq, hpos, hmftA, hmftQ, htr, rfl⟩

end Papers.arxiv_2607_14073
