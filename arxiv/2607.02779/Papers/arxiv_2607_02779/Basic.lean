module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgia R. Weatherley, Adrianne L. Jenner,
   Michael C. Dallaston, "Invading and receding travelling waves of the Fisher-KPP equation with
   a mass-conserving, moving boundary", arXiv:2607.02779, https://arxiv.org/abs/2607.02779v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.FisherKPP.Nonlinearity
public import PaperLib.Analysis.PDE.FisherKPP.TravelingWave
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Free-Boundary Fisher–KPP PDE, Nondimensionalization, and Travelling-Wave Reduction

This file formalizes Sections 1 and 2.1–2.2 (through the travelling-wave reduction and Table 1
boundary comparison) of Weatherley, Jenner, and Dallaston,
*Invading and receding travelling waves of the Fisher-KPP equation with a mass-conserving,
moving boundary* (`arXiv:2607.02779`):

1. **Dimensional and nondimensional free-boundary Fisher–KPP PDEs**:
   classical solutions `HasDimFisherKPPPDE` and `HasNondimFisherKPPPDE` on `(-∞, L(t))`,
   the mass-conservation Leibniz differentiation identity on `[a, L(t)]`, and the exact
   nondimensionalization equivalence under `nondimU`, `nondimL`, `nondimF`.
2. **Nondimensionalization discrepancies**: explicit smooth PDE witnesses showing that omitting
   the diffusivity factor `D` in the dimensional flux boundary condition or rescaling `f` by
   `√(D / λ)` instead of `1 / √(D * λ)` fails to match the nondimensional system when `D ≠ 1`.
3. **Travelling wave reduction and boundary-condition comparison**: the autonomous phase-plane
   vector field `twVectorField`, the travelling-wave ODE `IsTravellingWaveODE`, the
   mass-conserving travelling wave predicate `IsMassConservingTW`, the PDE-to-ODE travelling wave
   reduction, the uniform steady state `U ≡ 1`, bridges to `TauCeti.PDE.IsFisherKPP` and
   `TauCeti.PDE.IsTravelingFront`, and comparison with the Fisher–Stefan and modified
   Fisher–Stefan boundary conditions.

## Main declarations

* `Papers.arxiv_2607_02779.HasDimFisherKPPPDE`,
  `Papers.arxiv_2607_02779.HasNondimFisherKPPPDE`
* `Papers.arxiv_2607_02779.hasDerivAt_massIntegral`,
  `Papers.arxiv_2607_02779.boundaryMassFlux_eq_zero_iff`
* `Papers.arxiv_2607_02779.nondimU`, `Papers.arxiv_2607_02779.nondimL`,
  `Papers.arxiv_2607_02779.nondimF`, `Papers.arxiv_2607_02779.hasDimFisherKPPPDE_iff_nondim`
* `Papers.arxiv_2607_02779.unscaledDimBC_fails_nondim`,
  `Papers.arxiv_2607_02779.paperVelocityRescaling_fails_nondim`,
  `Papers.arxiv_2607_02779.paperVelocityRescaling_fails_nondim_witness`
* `Papers.arxiv_2607_02779.twVectorField`, `Papers.arxiv_2607_02779.IsTravellingWaveODE`,
  `Papers.arxiv_2607_02779.IsMassConservingTW`
* `Papers.arxiv_2607_02779.hasNondimFisherKPPPDE_of_travellingWave`,
  `Papers.arxiv_2607_02779.isMassConservingTW_const_one`,
  `Papers.arxiv_2607_02779.isTravellingWaveODE_of_isTravelingFront`,
  `Papers.arxiv_2607_02779.kppFront_isTravellingWaveODE`
* `Papers.arxiv_2607_02779.IsFisherStefanBC`,
  `Papers.arxiv_2607_02779.IsModifiedFisherStefanBC`,
  `Papers.arxiv_2607_02779.IsMassConservingBC`

## Source correspondence

* Dimensional free-boundary Fisher–KPP system: `\label{Our model dimen}`,
  `\label{1.4}` (repaired with diffusivity factor `D`).
* Nondimensional system and rescaling: Section 2.1,
  `\label{BC L}` (repaired with `f̂(U) = f(K U) / √(D λ)`).
* Travelling wave ODE, BCs, and Table 1 comparison: Section 2.2, `\label{2.6}`–`\label{2.9}`,
  Table `\label{Summary of BCs across models}`.

## Formalization Notes

Two scaling discrepancies in the dimensional formulation and nondimensionalization of
`arXiv:2607.02779` are witnessed explicitly on an exact classical Ablowitz–Zeppetella solution
of the dimensional Fisher–KPP PDE in `unscaledDimBC_fails_nondim` and
`paperVelocityRescaling_fails_nondim_witness` (with `paperVelocityRescaling_fails_nondim` giving
the general statement):
1. The dimensional mass-conserving flux condition `\label{1.4}` omits the diffusivity factor `D`
   and should read `D * ∂u/∂x(L(t), t) = -u(L(t), t) * dL/dt`.
2. The velocity rescaling in Section 2.1 states `f ↦ √(D / λ) f` instead of
   `f̂(U) = f(K U) / √(D λ)`.
-/

public section

open Filter Topology Matrix MeasureTheory Set
open scoped Interval

namespace Papers.arxiv_2607_02779

/-! ### 1. Dimensional and nondimensional free-boundary Fisher–KPP PDE -/

/-- A classical solution `(u, L)` of the dimensional free-boundary Fisher–KPP PDE with
diffusivity `D`, proliferation rate `lam`, carrying capacity `K`, and boundary velocity law `f`:
1. `u_t = D u_xx + lam u (1 - u / K)` for all `t > 0` and `x < L t`;
2. `L'(t) = f(u(L(t), t))` for all `t > 0`;
3. `u_x(L(t), t) = -(u(L(t), t) * f(u(L(t), t))) / D` for all `t > 0` (dimensional
   mass-conserving boundary flux `D u_x(L(t), t) = -u(L(t), t) L'(t)`). -/
def HasDimFisherKPPPDE (D lam K : ℝ) (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (L : ℝ → ℝ) : Prop :=
  (∀ t > 0, ∀ x < L t, ∃ ux uxx ut,
    HasDerivAt (fun y ↦ u y t) ux x ∧
    HasDerivAt (fun y ↦ deriv (fun z ↦ u z t) y) uxx x ∧
    HasDerivAt (fun s ↦ u x s) ut t ∧
    ut = D * uxx + lam * u x t * (1 - u x t / K)) ∧
  (∀ t > 0, HasDerivAt L (f (u (L t) t)) t) ∧
  (∀ t > 0, HasDerivAt (fun y ↦ u y t) (-(u (L t) t * f (u (L t) t)) / D) (L t))

lemma hasDimFisherKPPPDE_iff (D lam K : ℝ) (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (L : ℝ → ℝ) :
    HasDimFisherKPPPDE D lam K f u L ↔
      (∀ t > 0, ∀ x < L t, ∃ ux uxx ut,
        HasDerivAt (fun y ↦ u y t) ux x ∧
        HasDerivAt (fun y ↦ deriv (fun z ↦ u z t) y) uxx x ∧
        HasDerivAt (fun s ↦ u x s) ut t ∧
        ut = D * uxx + lam * u x t * (1 - u x t / K)) ∧
      (∀ t > 0, HasDerivAt L (f (u (L t) t)) t) ∧
      (∀ t > 0, HasDerivAt (fun y ↦ u y t) (-(u (L t) t * f (u (L t) t)) / D) (L t)) := by
  rfl

/-- A classical solution `(u, L)` of the nondimensional free-boundary Fisher–KPP PDE
(`D = lam = K = 1`). -/
def HasNondimFisherKPPPDE (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (L : ℝ → ℝ) : Prop :=
  HasDimFisherKPPPDE 1 1 1 f u L

lemma hasNondimFisherKPPPDE_def (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (L : ℝ → ℝ) :
    HasNondimFisherKPPPDE f u L = HasDimFisherKPPPDE 1 1 1 f u L := by
  rfl

lemma hasNondimFisherKPPPDE_iff (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (L : ℝ → ℝ) :
    HasNondimFisherKPPPDE f u L ↔
      (∀ t > 0, ∀ x < L t, ∃ ux uxx ut,
        HasDerivAt (fun y ↦ u y t) ux x ∧
        HasDerivAt (fun y ↦ deriv (fun z ↦ u z t) y) uxx x ∧
        HasDerivAt (fun s ↦ u x s) ut t ∧
        ut = uxx + u x t * (1 - u x t)) ∧
      (∀ t > 0, HasDerivAt L (f (u (L t) t)) t) ∧
      (∀ t > 0, HasDerivAt (fun y ↦ u y t) (-(u (L t) t * f (u (L t) t))) (L t)) := by
  simp only [HasNondimFisherKPPPDE, HasDimFisherKPPPDE, one_mul, div_one]

/-- In a dimensional solution with `D ≠ 0`, the boundary spatial derivative satisfies the
mass-conserving flux law `D * u_x(L(t), t) = -u(L(t), t) * L'(t)`. -/
theorem HasDimFisherKPPPDE.flux_eq_neg_mul_deriv {D lam K : ℝ} (hD : D ≠ 0)
    {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {L : ℝ → ℝ} (h : HasDimFisherKPPPDE D lam K f u L)
    {t : ℝ} (ht : 0 < t) :
    D * deriv (fun y ↦ u y t) (L t) = -(u (L t) t * deriv L t) := by
  have hL := (h.2.1 t ht).deriv
  have hux := (h.2.2 t ht).deriv
  rw [hL, hux]
  field_simp [hD]

/-! ### 2. Mass-conservation Leibniz identity -/

/-- The net boundary mass flux across the moving boundary `x = L(t)` for diffusivity `D`:
`D * u_x(L(t), t) + u(L(t), t) * L'(t)`. -/
noncomputable def boundaryMassFlux (D : ℝ) (u : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (t : ℝ) : ℝ :=
  D * deriv (fun y ↦ u y t) (L t) + u (L t) t * deriv L t

lemma boundaryMassFlux_def (D : ℝ) (u : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (t : ℝ) :
    boundaryMassFlux D u L t = D * deriv (fun y ↦ u y t) (L t) + u (L t) t * deriv L t := by
  rfl

/-- The boundary mass flux vanishes if and only if `D * u_x(L(t), t) = -u(L(t), t) * L'(t)`. -/
@[simp]
theorem boundaryMassFlux_eq_zero_iff (D : ℝ) (u : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (t : ℝ) :
    boundaryMassFlux D u L t = 0 ↔
      D * deriv (fun y ↦ u y t) (L t) = -(u (L t) t * deriv L t) := by
  rw [boundaryMassFlux_def]
  constructor <;> intro h <;> linarith

/-- Helper Leibniz rule for differentiating `t ↦ ∫ x in a..L(t), u(x, t)` at `t₀` when
`u` is continuous in `(x, t)` at `(L t₀, t₀)` and differentiable in `t` with a dominated
continuous partial derivative on a neighborhood of `t₀`. -/
private theorem hasDerivAt_intervalIntegral_movingRight
    {u ut : ℝ → ℝ → ℝ} {L : ℝ → ℝ} {a t₀ L' : ℝ}
    (hL : HasDerivAt L L' t₀)
    {δ : ℝ} (hδ : 0 < δ)
    (hcont_x : ∀ t ∈ Metric.ball t₀ δ, ContinuousOn (fun x ↦ u x t) (uIcc a (L t₀)))
    (hcont_right : ContinuousAt (fun p : ℝ × ℝ ↦ u p.1 p.2) (L t₀, t₀))
    (hut_cont : ContinuousOn (fun x ↦ ut x t₀) (uIcc a (L t₀)))
    {bound : ℝ → ℝ} (hbound_int : IntervalIntegrable bound volume a (L t₀))
    (hbound : ∀ x ∈ Ι a (L t₀), ∀ t ∈ Metric.ball t₀ δ, ‖ut x t‖ ≤ bound x)
    (hdiff_t : ∀ x ∈ Ι a (L t₀), ∀ t ∈ Metric.ball t₀ δ,
      HasDerivAt (fun s ↦ u x s) (ut x t) t)
    (hint_near : ∀ᶠ t in 𝓝 t₀, IntervalIntegrable (fun x ↦ u x t) volume a (L t₀) ∧
      IntervalIntegrable (fun x ↦ u x t) volume (L t₀) (L t)) :
    HasDerivAt (fun t ↦ ∫ x in a..L t, u x t)
      (u (L t₀) t₀ * L' + ∫ x in a..L t₀, ut x t₀) t₀ := by
  have hfixed : HasDerivAt (fun t ↦ ∫ x in a..L t₀, u x t) (∫ x in a..L t₀, ut x t₀) t₀ := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t x ↦ u x t) (F' := fun t x ↦ ut x t) (bound := bound)
      (Metric.ball_mem_nhds t₀ hδ) ?_ ?_ ?_ ?_ hbound_int ?_).2
    · filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
      exact ((hcont_x t ht).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · exact (hcont_x t₀ (Metric.mem_ball_self hδ)).intervalIntegrable
    · exact (hut_cont.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · exact Eventually.of_forall fun x hx t ht ↦ hbound x hx t ht
    · exact Eventually.of_forall fun x hx t ht ↦ hdiff_t x hx t ht
  have hshift : Tendsto (fun h : ℝ ↦ t₀ + h) (𝓝 (0 : ℝ)) (𝓝 t₀) := by
    have hc : ContinuousAt (fun h : ℝ ↦ t₀ + h) (0 : ℝ) :=
      (continuous_const.add continuous_id).continuousAt
    simpa [add_zero] using hc.tendsto
  have htail : HasDerivAt (fun t ↦ ∫ x in L t₀..L t, u x t) (u (L t₀) t₀ * L') t₀ := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hrem : (fun h : ℝ ↦ ∫ x in L t₀..L (t₀ + h), (u x (t₀ + h) - u (L t₀) t₀))
        =o[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h) := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have hL_diff : (fun h : ℝ ↦ L (t₀ + h) - L t₀) =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h) := by
        have h1 := (hasDerivAt_iff_isLittleO_nhds_zero.mp hL).isBigO
        have h2 : (fun h : ℝ ↦ h • L') =O[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h) :=
          Asymptotics.isBigO_iff.mpr ⟨‖L'‖, Eventually.of_forall fun h ↦ by
            simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul, mul_comm]
            exact le_rfl⟩
        simpa [sub_add_cancel] using h1.add h2
      obtain ⟨M, hM⟩ := hL_diff.bound
      set M' : ℝ := max M 1
      have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
      have hM_le : M ≤ M' := le_max_left M 1
      have hε_pos : 0 < c / M' := div_pos hc hM'_pos
      obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hcont_right (c / M') hε_pos
      have hL_tend : Tendsto (fun h : ℝ ↦ L (t₀ + h)) (𝓝 (0 : ℝ)) (𝓝 (L t₀)) :=
        hL.continuousAt.tendsto.comp hshift
      have hL_close : ∀ᶠ h in 𝓝 (0 : ℝ), |L (t₀ + h) - L t₀| < r := by
        filter_upwards [hL_tend (Metric.ball_mem_nhds (L t₀) hr_pos)] with h hh
        simpa [Real.dist_eq] using hh
      have hh_close : ∀ᶠ h in 𝓝 (0 : ℝ), |h| < r := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos] with h hh
        simpa [Real.dist_eq] using hh
      have hint_shift : ∀ᶠ h in 𝓝 (0 : ℝ),
          IntervalIntegrable (fun x ↦ u x (t₀ + h)) volume (L t₀) (L (t₀ + h)) := by
        filter_upwards [hshift hint_near] with h hh
        exact hh.2
      filter_upwards [hM, hL_close, hh_close, hint_shift] with h hMh hLh hhr hint_h
      have hbd : ∀ x ∈ uIoc (L t₀) (L (t₀ + h)), ‖u x (t₀ + h) - u (L t₀) t₀‖ ≤ c / M' := by
        intro x hx
        have hx_dist : |x - L t₀| < r := by
          have hx_le : |x - L t₀| ≤ |L (t₀ + h) - L t₀| := by
            rw [Set.uIoc_eq_union] at hx
            rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [abs_of_pos (sub_pos.mpr h1), abs_of_nonneg (by linarith)]
              linarith
            · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (by linarith)]
              linarith
          exact lt_of_le_of_lt hx_le hLh
        have hdist : dist (x, t₀ + h) (L t₀, t₀) < r := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          exact max_lt hx_dist (by simpa using hhr)
        exact le_of_lt (by simpa [Real.dist_eq] using hr hdist)
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      calc ‖∫ x in L t₀..L (t₀ + h), (u x (t₀ + h) - u (L t₀) t₀)‖
          ≤ c / M' * |L (t₀ + h) - L t₀| := hnorm
        _ ≤ c / M' * (M * ‖h‖) := by
            gcongr
            simpa [Real.norm_eq_abs] using hMh
        _ ≤ c / M' * (M' * ‖h‖) := by
            gcongr
        _ = c * ‖h‖ := by
            have hM'_ne : M' ≠ 0 := ne_of_gt hM'_pos
            field_simp [hM'_ne]
    have hmain : (fun h : ℝ ↦ (L (t₀ + h) - L t₀) * u (L t₀) t₀ - h * (u (L t₀) t₀ * L'))
        =o[𝓝 (0 : ℝ)] (fun h : ℝ ↦ h) := by
      have hL0 := hasDerivAt_iff_isLittleO_nhds_zero.mp hL
      have hscaled := hL0.const_mul_left (u (L t₀) t₀)
      refine hscaled.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
      simp only [smul_eq_mul]
      ring
    have hcomb := hrem.add hmain
    refine hcomb.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [hshift hint_near] with h hh
    have hsub_int : ∫ x in L t₀..L (t₀ + h), (u x (t₀ + h) - u (L t₀) t₀) =
        (∫ x in L t₀..L (t₀ + h), u x (t₀ + h)) -
          (L (t₀ + h) - L t₀) * u (L t₀) t₀ := by
      rw [intervalIntegral.integral_sub hh.2 intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
    simp only [intervalIntegral.integral_same, sub_zero, smul_eq_mul, hsub_int]
    ring
  have hsum := htail.add hfixed
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hint_near] with t ht
  rw [add_comm]
  exact (intervalIntegral.integral_add_adjacent_intervals ht.1 ht.2).symm

/-- **Mass-conservation Leibniz identity**: for a smooth solution `(u, L)` of the dimensional
Fisher–KPP PDE on `[a, L(t₀)]` with zero diffusive flux at the left endpoint `x = a`
(`u_x(a, t₀) = 0`), the time derivative of the total mass `M(t) = ∫ x in a..L(t), u(x, t)` at `t₀`
splits into the moving-boundary mass flux `boundaryMassFlux D u L t₀` plus the integrated logistic
reaction term `∫ x in a..L(t₀), lam * u(x, t₀) * (1 - u(x, t₀) / K)`.
Consequently, when the mass-conserving boundary condition holds, mass change arises solely from the
reaction term. -/
theorem hasDerivAt_massIntegral {D lam K a t₀ L' : ℝ}
    {u ut : ℝ → ℝ → ℝ} {L : ℝ → ℝ}
    (hL : HasDerivAt L L' t₀)
    {δ : ℝ} (hδ : 0 < δ)
    (hcont_x : ∀ t ∈ Metric.ball t₀ δ, ContinuousOn (fun x ↦ u x t) (uIcc a (L t₀)))
    (hcont_right : ContinuousAt (fun p : ℝ × ℝ ↦ u p.1 p.2) (L t₀, t₀))
    (hut_cont : ContinuousOn (fun x ↦ ut x t₀) (uIcc a (L t₀)))
    {bound : ℝ → ℝ} (hbound_int : IntervalIntegrable bound volume a (L t₀))
    (hbound : ∀ x ∈ Ι a (L t₀), ∀ t ∈ Metric.ball t₀ δ, ‖ut x t‖ ≤ bound x)
    (hdiff_t : ∀ x ∈ Ι a (L t₀), ∀ t ∈ Metric.ball t₀ δ,
      HasDerivAt (fun s ↦ u x s) (ut x t) t)
    (hint_near : ∀ᶠ t in 𝓝 t₀, IntervalIntegrable (fun x ↦ u x t) volume a (L t₀) ∧
      IntervalIntegrable (fun x ↦ u x t) volume (L t₀) (L t))
    (hux_deriv : ∀ x ∈ uIcc a (L t₀),
      HasDerivAt (fun y ↦ deriv (fun z ↦ u z t₀) y)
        (deriv (fun y ↦ deriv (fun z ↦ u z t₀) y) x) x)
    (huxx_int : IntervalIntegrable
      (fun x ↦ deriv (fun y ↦ deriv (fun z ↦ u z t₀) y) x) volume a (L t₀))
    (hreact_int : IntervalIntegrable
      (fun x ↦ lam * u x t₀ * (1 - u x t₀ / K)) volume a (L t₀))
    (hpde : ∀ x ∈ uIcc a (L t₀),
      ut x t₀ = D * deriv (fun y ↦ deriv (fun z ↦ u z t₀) y) x +
        lam * u x t₀ * (1 - u x t₀ / K))
    (hleft : deriv (fun y ↦ u y t₀) a = 0) :
    HasDerivAt (fun t ↦ ∫ x in a..L t, u x t)
      (boundaryMassFlux D u L t₀ +
        ∫ x in a..L t₀, lam * u x t₀ * (1 - u x t₀ / K)) t₀ := by
  have hleib := hasDerivAt_intervalIntegral_movingRight hL hδ hcont_x hcont_right
    hut_cont hbound_int hbound hdiff_t hint_near
  have hftc : ∫ x in a..L t₀, deriv (fun y ↦ deriv (fun z ↦ u z t₀) y) x =
      deriv (fun y ↦ u y t₀) (L t₀) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hux_deriv huxx_int
    rw [hleft, sub_zero] at h
    exact h
  have hint_eq : ∫ x in a..L t₀, ut x t₀ =
      D * deriv (fun y ↦ u y t₀) (L t₀) +
        ∫ x in a..L t₀, lam * u x t₀ * (1 - u x t₀ / K) := by
    have hcongr : ∫ x in a..L t₀, ut x t₀ =
        ∫ x in a..L t₀, (D * deriv (fun y ↦ deriv (fun z ↦ u z t₀) y) x +
          lam * u x t₀ * (1 - u x t₀ / K)) :=
      intervalIntegral.integral_congr fun x hx ↦ hpde x hx
    rw [hcongr, intervalIntegral.integral_add (huxx_int.const_mul D) hreact_int,
      intervalIntegral.integral_const_mul, hftc]
  have hval : u (L t₀) t₀ * L' + ∫ x in a..L t₀, ut x t₀ =
      boundaryMassFlux D u L t₀ + ∫ x in a..L t₀, lam * u x t₀ * (1 - u x t₀ / K) := by
    rw [hint_eq, boundaryMassFlux_def, hL.deriv]
    ring
  rwa [hval] at hleib

/-! ### 3. Nondimensionalization equivalence -/

/-- Nondimensional density `û(X, T) = u(X * √(D / lam), T / lam) / K`. -/
noncomputable def nondimU (D lam K : ℝ) (u : ℝ → ℝ → ℝ) (X T : ℝ) : ℝ :=
  u (X * Real.sqrt (D / lam)) (T / lam) / K

lemma nondimU_def (D lam K : ℝ) (u : ℝ → ℝ → ℝ) (X T : ℝ) :
    nondimU D lam K u X T = u (X * Real.sqrt (D / lam)) (T / lam) / K := by
  rfl

/-- Nondimensional moving boundary `L̂(T) = L(T / lam) * √(lam / D)`. -/
noncomputable def nondimL (D lam : ℝ) (L : ℝ → ℝ) (T : ℝ) : ℝ :=
  L (T / lam) * Real.sqrt (lam / D)

lemma nondimL_def (D lam : ℝ) (L : ℝ → ℝ) (T : ℝ) :
    nondimL D lam L T = L (T / lam) * Real.sqrt (lam / D) := by
  rfl

/-- Nondimensional boundary velocity function `f̂(U) = f(K * U) / √(D * lam)`. -/
noncomputable def nondimF (D lam K : ℝ) (f : ℝ → ℝ) (U : ℝ) : ℝ :=
  f (K * U) / Real.sqrt (D * lam)

lemma nondimF_def (D lam K : ℝ) (f : ℝ → ℝ) (U : ℝ) :
    nondimF D lam K f U = f (K * U) / Real.sqrt (D * lam) := by
  rfl

private lemma sqrt_div_mul_sqrt_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / b) * Real.sqrt (b / a) = 1 := by
  rw [← Real.sqrt_mul (div_nonneg ha.le hb.le)]
  have : a / b * (b / a) = 1 := by field_simp [ha.ne', hb.ne']
  rw [this, Real.sqrt_one]

private lemma inv_sqrt_div_mul_inv_eq {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam) :
    Real.sqrt (lam / D) / lam = 1 / Real.sqrt (D * lam) := by
  have h1 : 0 < Real.sqrt (D * lam) := Real.sqrt_pos.mpr (mul_pos hD hlam)
  rw [div_eq_div_iff hlam.ne' h1.ne', one_mul]
  rw [← Real.sqrt_mul (div_nonneg hlam.le hD.le)]
  have : lam / D * (D * lam) = lam ^ 2 := by field_simp [hD.ne']
  rw [this, Real.sqrt_sq hlam.le]

/-- Rescaling a real derivative along a linear map `y ↦ y * α`. -/
private lemma hasDerivAt_comp_mul_right {g : ℝ → ℝ} {g' x α : ℝ}
    (hg : HasDerivAt g g' (x * α)) :
    HasDerivAt (fun y ↦ g (y * α)) (g' * α) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ y * α) α x := by
    simpa using (hasDerivAt_id x).mul_const α
  exact hg.comp x hlin

/-- Rescaling a real derivative along `y ↦ y / α`. -/
private lemma hasDerivAt_comp_div_right {g : ℝ → ℝ} {g' x α : ℝ}
    (hg : HasDerivAt g g' (x / α)) :
    HasDerivAt (fun y ↦ g (y / α)) (g' / α) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ y / α) (1 / α) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).div_const α
  have hcomp : HasDerivAt (fun y ↦ g (y / α)) (g' * (1 / α)) x := hg.comp x hlin
  simpa [div_eq_mul_inv] using hcomp

/-- **Nondimensionalization equivalence**: for positive parameters `D, lam, K > 0`, `(u, L)` solves
the dimensional free-boundary Fisher–KPP PDE with boundary velocity `f` if and only if
`(nondimU D lam K u, nondimL D lam L)` solves the nondimensional free-boundary Fisher–KPP PDE
with boundary velocity `nondimF D lam K f`. -/
theorem hasDimFisherKPPPDE_iff_nondim {D lam K : ℝ} (hD : 0 < D) (hlam : 0 < lam) (hK : 0 < K)
    (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (L : ℝ → ℝ) :
    HasDimFisherKPPPDE D lam K f u L ↔
      HasNondimFisherKPPPDE (nondimF D lam K f) (nondimU D lam K u) (nondimL D lam L) := by
  set α : ℝ := Real.sqrt (D / lam) with hα_def
  set β : ℝ := Real.sqrt (lam / D) with hβ_def
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hD hlam)
  have hαβ : α * β = 1 := sqrt_div_mul_sqrt_div hD hlam
  have hβ_eq : β = 1 / α := by
    rw [eq_div_iff hα_pos.ne']
    linarith [hαβ]
  have hα_sq : α ^ 2 = D / lam := Real.sq_sqrt (div_nonneg hD.le hlam.le)
  have hβ_lam : β / lam = 1 / Real.sqrt (D * lam) := inv_sqrt_div_mul_inv_eq hD hlam
  have hsqrt_pos : 0 < Real.sqrt (D * lam) := Real.sqrt_pos.mpr (mul_pos hD hlam)
  rw [hasDimFisherKPPPDE_iff, hasNondimFisherKPPPDE_iff]
  constructor
  · rintro ⟨hpde, hL, hbc⟩
    refine ⟨?_, ?_, ?_⟩
    · intro T hT X hX
      have ht : 0 < T / lam := div_pos hT hlam
      have hx : X * α < L (T / lam) := by
        have hX' : X < L (T / lam) * β := hX
        calc X * α < (L (T / lam) * β) * α := by nlinarith
          _ = L (T / lam) * (α * β) := by ring
          _ = L (T / lam) := by rw [hαβ, mul_one]
      obtain ⟨ux, uxx, ut, hux, huxx, hut, heq⟩ := hpde (T / lam) ht (X * α) hx
      refine ⟨ux * α / K, uxx * α ^ 2 / K, ut / (lam * K), ?_, ?_, ?_, ?_⟩
      · have h1 := (hasDerivAt_comp_mul_right hux).div_const K
        simpa [nondimU, α] using h1
      · have hderiv_eq : ∀ᶠ Y in 𝓝 X,
            deriv (fun Z ↦ nondimU D lam K u Z T) Y =
              deriv (fun z ↦ u z (T / lam)) (Y * α) * α / K := by
          have hopen : {Y : ℝ | Y * α < L (T / lam)} ∈ 𝓝 X :=
            IsOpen.mem_nhds (isOpen_lt (continuous_id.mul continuous_const) continuous_const) hx
          filter_upwards [hopen] with Y hY
          obtain ⟨uy, _, _, huy, _, _, _⟩ := hpde (T / lam) ht (Y * α) hY
          have h1 : HasDerivAt (fun Z ↦ nondimU D lam K u Z T) (uy * α / K) Y := by
            simpa [nondimU, α] using (hasDerivAt_comp_mul_right huy).div_const K
          rw [h1.deriv, huy.deriv]
        have h2 := ((hasDerivAt_comp_mul_right huxx).mul_const α).div_const K
        have h2' : HasDerivAt (fun Y ↦ deriv (fun z ↦ u z (T / lam)) (Y * α) * α / K)
            (uxx * α ^ 2 / K) X := by
          convert h2 using 1
          ring
        exact h2'.congr_of_eventuallyEq hderiv_eq
      · have h3 := (hasDerivAt_comp_div_right hut).div_const K
        have h3' : HasDerivAt (fun S ↦ u (X * α) (S / lam) / K) (ut / (lam * K)) T := by
          convert h3 using 1
          ring
        exact h3'
      · simp only [nondimU, ← hα_def]
        rw [heq, hα_sq]
        field_simp [hlam.ne', hK.ne']
    · intro T hT
      have ht : 0 < T / lam := div_pos hT hlam
      have hL' := hL (T / lam) ht
      have hcomp := (hasDerivAt_comp_div_right hL').mul_const β
      have harg : nondimL D lam L T * α = L (T / lam) := by
        rw [nondimL_def, ← hβ_def]
        calc L (T / lam) * β * α = L (T / lam) * (α * β) := by ring
          _ = L (T / lam) := by rw [hαβ, mul_one]
      have hKmul : K * nondimU D lam K u (nondimL D lam L T) T = u (L (T / lam)) (T / lam) := by
        simp only [nondimU, ← hα_def, harg]
        exact mul_div_cancel₀ _ hK.ne'
      have hderiv_eq : nondimF D lam K f (nondimU D lam K u (nondimL D lam L T) T) =
          f (u (L (T / lam)) (T / lam)) / lam * β := by
        rw [nondimF_def, hKmul]
        calc f (u (L (T / lam)) (T / lam)) / Real.sqrt (D * lam)
            = f (u (L (T / lam)) (T / lam)) * (1 / Real.sqrt (D * lam)) := by ring
          _ = f (u (L (T / lam)) (T / lam)) * (β / lam) := by rw [← hβ_lam]
          _ = f (u (L (T / lam)) (T / lam)) / lam * β := by ring
      rw [hderiv_eq]
      exact hcomp
    · intro T hT
      have ht : 0 < T / lam := div_pos hT hlam
      have harg : nondimL D lam L T * α = L (T / lam) := by
        rw [nondimL_def, ← hβ_def]
        calc L (T / lam) * β * α = L (T / lam) * (α * β) := by ring
          _ = L (T / lam) := by rw [hαβ, mul_one]
      have hbc' := hbc (T / lam) ht
      rw [← harg] at hbc'
      have h1 : HasDerivAt (fun y ↦ nondimU D lam K u y T)
          (-(u (L (T / lam)) (T / lam) * f (u (L (T / lam)) (T / lam))) / D * α / K)
          (nondimL D lam L T) := by
        have h1' := (hasDerivAt_comp_mul_right hbc').div_const K
        rw [harg] at h1'
        simpa [nondimU, ← hα_def] using h1'
      have hKmul : K * nondimU D lam K u (nondimL D lam L T) T = u (L (T / lam)) (T / lam) := by
        simp only [nondimU, ← hα_def, harg]
        exact mul_div_cancel₀ _ hK.ne'
      have hα_over_D : α / D = 1 / Real.sqrt (D * lam) := by
        calc α / D = (α ^ 2 / D) / α := by field_simp [hα_pos.ne', hD.ne']
          _ = (D / lam / D) / α := by rw [hα_sq]
          _ = (1 / lam) / α := by field_simp [hD.ne', hlam.ne']
          _ = (1 / α) / lam := by ring
          _ = β / lam := by rw [hβ_eq]
          _ = 1 / Real.sqrt (D * lam) := hβ_lam
      have hderiv_eq :
          -(nondimU D lam K u (nondimL D lam L T) T *
              nondimF D lam K f (nondimU D lam K u (nondimL D lam L T) T)) =
            -(u (L (T / lam)) (T / lam) * f (u (L (T / lam)) (T / lam))) / D * α / K := by
        rw [nondimF_def, hKmul, nondimU_def, ← hα_def, harg]
        calc -(u (L (T / lam)) (T / lam) / K *
                (f (u (L (T / lam)) (T / lam)) / Real.sqrt (D * lam)))
            = -(u (L (T / lam)) (T / lam) * f (u (L (T / lam)) (T / lam))) *
                (1 / Real.sqrt (D * lam)) / K := by ring
          _ = -(u (L (T / lam)) (T / lam) * f (u (L (T / lam)) (T / lam))) * (α / D) / K := by
                rw [hα_over_D]
          _ = -(u (L (T / lam)) (T / lam) * f (u (L (T / lam)) (T / lam))) / D * α / K := by ring
      rw [hderiv_eq]
      exact h1
  · rintro ⟨hpde, hL, hbc⟩
    have hrecover_u : ∀ y s, u y s = K * nondimU D lam K u (y / α) (s * lam) := by
      intro y s
      rw [nondimU_def, ← hα_def, div_mul_cancel₀ y hα_pos.ne',
        mul_div_cancel_right₀ s hlam.ne']
      exact (mul_div_cancel₀ _ hK.ne').symm
    have hX_of_x : ∀ t x, x < L t → x / α < nondimL D lam L (t * lam) := by
      intro t x hx
      rw [nondimL_def, ← hβ_def, mul_div_cancel_right₀ t hlam.ne', hβ_eq]
      simpa [div_eq_mul_inv] using (div_lt_div_iff_of_pos_right hα_pos).mpr hx
    refine ⟨?_, ?_, ?_⟩
    · intro t ht x hx
      have hT : 0 < t * lam := mul_pos ht hlam
      obtain ⟨Ux, Uxx, Ut, hUx, hUxx, hUt, heq⟩ := hpde (t * lam) hT (x / α) (hX_of_x t x hx)
      refine ⟨K * Ux / α, K * Uxx / α ^ 2, K * lam * Ut, ?_, ?_, ?_, ?_⟩
      · have h1 := (hasDerivAt_comp_div_right hUx).const_mul K
        have hfun : (fun y ↦ K * nondimU D lam K u (y / α) (t * lam)) = (fun y ↦ u y t) := by
          ext y
          exact (hrecover_u y t).symm
        rw [hfun] at h1
        have heq_d : K * (Ux / α) = K * Ux / α := by ring
        rwa [heq_d] at h1
      · have hderiv_eq : ∀ᶠ y in 𝓝 x,
            deriv (fun z ↦ u z t) y =
              K / α * deriv (fun Z ↦ nondimU D lam K u Z (t * lam)) (y / α) := by
          have hopen : {y : ℝ | y < L t} ∈ 𝓝 x :=
            IsOpen.mem_nhds (isOpen_lt continuous_id continuous_const) hx
          filter_upwards [hopen] with y hy
          obtain ⟨Uy, _, _, hUy, _, _, _⟩ := hpde (t * lam) hT (y / α) (hX_of_x t y hy)
          have h1 := (hasDerivAt_comp_div_right hUy).const_mul K
          have hfun : (fun z ↦ K * nondimU D lam K u (z / α) (t * lam)) = (fun z ↦ u z t) := by
            ext z
            exact (hrecover_u z t).symm
          rw [hfun] at h1
          rw [h1.deriv, hUy.deriv]
          ring
        have h2 := (hasDerivAt_comp_div_right hUxx).const_mul (K / α)
        have heq_d : K / α * (Uxx / α) = K * Uxx / α ^ 2 := by ring
        rw [heq_d] at h2
        exact h2.congr_of_eventuallyEq hderiv_eq
      · have h3 := (hasDerivAt_comp_mul_right hUt).const_mul K
        have hfun : (fun s ↦ K * nondimU D lam K u (x / α) (s * lam)) = (fun s ↦ u x s) := by
          ext s
          exact (hrecover_u x s).symm
        rw [hfun] at h3
        have heq_d : K * (Ut * lam) = K * lam * Ut := by ring
        rwa [heq_d] at h3
      · have hu_eq : nondimU D lam K u (x / α) (t * lam) = u x t / K := by
          rw [nondimU_def, ← hα_def, div_mul_cancel₀ x hα_pos.ne',
            mul_div_cancel_right₀ t hlam.ne']
        rw [heq, hu_eq, hα_sq]
        field_simp [hD.ne', hlam.ne', hK.ne']
    · intro t ht
      have hT : 0 < t * lam := mul_pos ht hlam
      have hL' := hL (t * lam) hT
      have hcomp := (hasDerivAt_comp_mul_right hL').mul_const α
      have hfun : (fun s ↦ nondimL D lam L (s * lam) * α) = L := by
        ext s
        rw [nondimL_def, ← hβ_def, mul_div_cancel_right₀ s hlam.ne']
        calc L s * β * α = L s * (α * β) := by ring
          _ = L s := by rw [hαβ, mul_one]
      rw [hfun] at hcomp
      have harg : nondimL D lam L (t * lam) * α = L t := by
        rw [nondimL_def, ← hβ_def, mul_div_cancel_right₀ t hlam.ne']
        calc L t * β * α = L t * (α * β) := by ring
          _ = L t := by rw [hαβ, mul_one]
      have hKmul : K * nondimU D lam K u (nondimL D lam L (t * lam)) (t * lam) = u (L t) t := by
        rw [nondimU_def, ← hα_def, harg, mul_div_cancel_right₀ t hlam.ne']
        exact mul_div_cancel₀ _ hK.ne'
      have hlam_α : lam * α = Real.sqrt (D * lam) := by
        rw [hα_def]
        calc lam * Real.sqrt (D / lam)
            = Real.sqrt (lam ^ 2) * Real.sqrt (D / lam) := by rw [Real.sqrt_sq hlam.le]
          _ = Real.sqrt (lam ^ 2 * (D / lam)) := (Real.sqrt_mul (sq_nonneg lam) _).symm
          _ = Real.sqrt (D * lam) := by congr 1; field_simp [hlam.ne']
      have heq_d :
          nondimF D lam K f (nondimU D lam K u (nondimL D lam L (t * lam)) (t * lam)) * lam * α =
            f (u (L t) t) := by
        rw [nondimF_def, hKmul]
        calc f (u (L t) t) / Real.sqrt (D * lam) * lam * α
            = f (u (L t) t) / Real.sqrt (D * lam) * (lam * α) := by ring
          _ = f (u (L t) t) / Real.sqrt (D * lam) * Real.sqrt (D * lam) := by rw [hlam_α]
          _ = f (u (L t) t) := div_mul_cancel₀ _ hsqrt_pos.ne'
      rwa [heq_d] at hcomp
    · intro t ht
      have hT : 0 < t * lam := mul_pos ht hlam
      have harg : nondimL D lam L (t * lam) = L t / α := by
        rw [nondimL_def, ← hβ_def, mul_div_cancel_right₀ t hlam.ne', hβ_eq]
        ring
      have hbc' := hbc (t * lam) hT
      have hKmul : K * nondimU D lam K u (nondimL D lam L (t * lam)) (t * lam) = u (L t) t := by
        rw [nondimU_def, ← hα_def, harg, div_mul_cancel₀ _ hα_pos.ne',
          mul_div_cancel_right₀ t hlam.ne']
        exact mul_div_cancel₀ _ hK.ne'
      rw [harg] at hbc'
      have h1 := (hasDerivAt_comp_div_right hbc').const_mul K
      have hfun : (fun y ↦ K * nondimU D lam K u (y / α) (t * lam)) = (fun y ↦ u y t) := by
        ext y
        exact (hrecover_u y t).symm
      rw [hfun] at h1
      have hα_sqrt : α * Real.sqrt (D * lam) = D := by
        rw [hα_def, ← Real.sqrt_mul (div_nonneg hD.le hlam.le)]
        have : D / lam * (D * lam) = D ^ 2 := by field_simp [hlam.ne']
        rw [this, Real.sqrt_sq hD.le]
      have heq_d :
          K * (-(nondimU D lam K u (L t / α) (t * lam) *
                nondimF D lam K f (nondimU D lam K u (L t / α) (t * lam))) / α) =
            -(u (L t) t * f (u (L t) t)) / D := by
        rw [← harg, nondimF_def, hKmul, nondimU_def, ← hα_def, harg,
          div_mul_cancel₀ _ hα_pos.ne', mul_div_cancel_right₀ t hlam.ne']
        calc K * (-(u (L t) t / K * (f (u (L t) t) / Real.sqrt (D * lam))) / α)
            = -(u (L t) t * f (u (L t) t)) / (α * Real.sqrt (D * lam)) := by
                field_simp [hK.ne', hα_pos.ne', hsqrt_pos.ne']
          _ = -(u (L t) t * f (u (L t) t)) / D := by rw [hα_sqrt]
      rwa [heq_d] at h1

/-! ### 4. Discrepancy counterexamples for dimensional scaling -/

/-- Explicit smooth Ablowitz–Zeppetella Fisher–KPP travelling wave `1 / (1 + exp(2 x - 5 t / 6))^2`
solving `u_t = (1/24) u_xx + u(1 - u)`. -/
noncomputable def azWave (x t : ℝ) : ℝ :=
  1 / (1 + Real.exp (2 * x - 5 / 6 * t)) ^ 2

/-- Moving front `L(t) = (5/12) t + (1/2) log(5/43)` matching the unscaled dimensional flux
condition `u_x(L(t), t) = -u(L(t), t) L'(t)` along `azWave`. -/
noncomputable def azFront (t : ℝ) : ℝ :=
  5 / 12 * t + Real.log (5 / 43) / 2

private lemma azWave_denom_pos (x t : ℝ) : 0 < 1 + Real.exp (2 * x - 5 / 6 * t) := by
  have : 0 < Real.exp (2 * x - 5 / 6 * t) := Real.exp_pos _
  linarith

private lemma azWave_hasDerivAt_x (x t : ℝ) :
    HasDerivAt (fun y ↦ azWave y t)
      (-4 * Real.exp (2 * x - 5 / 6 * t) / (1 + Real.exp (2 * x - 5 / 6 * t)) ^ 3) x := by
  let w : ℝ → ℝ := fun y ↦ 1 + Real.exp (2 * y - 5 / 6 * t)
  have hw_pos : 0 < w x := azWave_denom_pos x t
  have hw_ne : w x ≠ 0 := hw_pos.ne'
  have hθ : HasDerivAt (fun y : ℝ ↦ 2 * y - 5 / 6 * t) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const (5 / 6 * t)
  have hexp : HasDerivAt (fun y ↦ Real.exp (2 * y - 5 / 6 * t))
      (Real.exp (2 * x - 5 / 6 * t) * 2) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (2 * x - 5 / 6 * t)).comp x hθ
  have hw : HasDerivAt w (Real.exp (2 * x - 5 / 6 * t) * 2) x := by
    simpa [w] using hexp.const_add (1 : ℝ)
  have hw2 : HasDerivAt (fun y ↦ w y ^ 2) (2 * w x * (Real.exp (2 * x - 5 / 6 * t) * 2)) x := by
    have hp := hw.pow 2
    convert hp using 1
    ring
  have hinv := hw2.inv (pow_ne_zero 2 hw_ne)
  have hfun : (fun y ↦ w y ^ 2)⁻¹ = (fun y ↦ azWave y t) := by
    ext y; simp [azWave, w, one_div]
  rw [hfun] at hinv
  convert hinv using 1
  dsimp only [w]
  field_simp [hw_ne]
  ring

private lemma azWave_hasDerivAt_xx (x t : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ azWave z t) y)
      (8 * Real.exp (2 * x - 5 / 6 * t) * (2 * Real.exp (2 * x - 5 / 6 * t) - 1) /
        (1 + Real.exp (2 * x - 5 / 6 * t)) ^ 4) x := by
  let e : ℝ → ℝ := fun y ↦ Real.exp (2 * y - 5 / 6 * t)
  let w : ℝ → ℝ := fun y ↦ 1 + e y
  have hw_pos : 0 < w x := azWave_denom_pos x t
  have hw_ne : w x ≠ 0 := hw_pos.ne'
  have hfn : (fun y ↦ deriv (fun z ↦ azWave z t) y) =
      fun y ↦ -4 * e y / w y ^ 3 := by
    ext y; exact (azWave_hasDerivAt_x y t).deriv
  rw [hfn]
  have hθ : HasDerivAt (fun y : ℝ ↦ 2 * y - 5 / 6 * t) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const (5 / 6 * t)
  have he : HasDerivAt e (e x * 2) x := by
    simpa [e, Function.comp_def] using (Real.hasDerivAt_exp (2 * x - 5 / 6 * t)).comp x hθ
  have hw : HasDerivAt w (e x * 2) x := by simpa [w] using he.const_add (1 : ℝ)
  have hw3 : HasDerivAt (fun y ↦ w y ^ 3) (3 * w x ^ 2 * (e x * 2)) x := by
    have hp := hw.pow 3
    convert hp using 1
  have hdiv := (he.const_mul (-4 : ℝ)).div hw3 (pow_ne_zero 3 hw_ne)
  convert hdiv using 1
  dsimp only [w, e]
  field_simp [hw_ne]
  ring

private lemma azWave_hasDerivAt_t (x t : ℝ) :
    HasDerivAt (fun s ↦ azWave x s)
      (5 / 3 * Real.exp (2 * x - 5 / 6 * t) / (1 + Real.exp (2 * x - 5 / 6 * t)) ^ 3) t := by
  let w : ℝ → ℝ := fun s ↦ 1 + Real.exp (2 * x - 5 / 6 * s)
  have hw_pos : 0 < w t := azWave_denom_pos x t
  have hw_ne : w t ≠ 0 := hw_pos.ne'
  have hθ : HasDerivAt (fun s : ℝ ↦ 2 * x - 5 / 6 * s) (-(5 / 6)) t := by
    simpa using (hasDerivAt_const t (2 * x)).fun_sub ((hasDerivAt_id t).const_mul (5 / 6 : ℝ))
  have hexp : HasDerivAt (fun s ↦ Real.exp (2 * x - 5 / 6 * s))
      (Real.exp (2 * x - 5 / 6 * t) * (-(5 / 6))) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (2 * x - 5 / 6 * t)).comp t hθ
  have hw : HasDerivAt w (Real.exp (2 * x - 5 / 6 * t) * (-(5 / 6))) t := by
    simpa [w] using hexp.const_add (1 : ℝ)
  have hw2 : HasDerivAt (fun s ↦ w s ^ 2)
      (2 * w t * (Real.exp (2 * x - 5 / 6 * t) * (-(5 / 6)))) t := by
    have hp := hw.pow 2
    convert hp using 1
    ring
  have hinv := hw2.inv (pow_ne_zero 2 hw_ne)
  have hfun : (fun s ↦ w s ^ 2)⁻¹ = (fun s ↦ azWave x s) := by
    ext s; simp [azWave, w, one_div]
  rw [hfun] at hinv
  convert hinv using 1
  dsimp only [w]
  field_simp [hw_ne]
  ring

private lemma azWave_solves_unscaled_system :
    (∀ t > (0 : ℝ), ∀ x < azFront t, ∃ ux uxx ut,
      HasDerivAt (fun y ↦ azWave y t) ux x ∧
      HasDerivAt (fun y ↦ deriv (fun z ↦ azWave z t) y) uxx x ∧
      HasDerivAt (fun s ↦ azWave x s) ut t ∧
      ut = (1 / 24 : ℝ) * uxx + 1 * azWave x t * (1 - azWave x t / 1)) ∧
    (∀ t : ℝ, HasDerivAt azFront (5 / 12) t) ∧
    (∀ t : ℝ, HasDerivAt (fun y ↦ azWave y t) (-(azWave (azFront t) t * (5 / 12)))
      (azFront t)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t _ x _
    refine ⟨_, _, _, azWave_hasDerivAt_x x t, azWave_hasDerivAt_xx x t,
      azWave_hasDerivAt_t x t, ?_⟩
    have hw_ne : (1 + Real.exp (2 * x - 5 / 6 * t)) ≠ 0 := (azWave_denom_pos x t).ne'
    simp only [azWave]
    field_simp [hw_ne]
    ring
  · intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ 5 / 12 * s) (5 / 12) t := by
      simpa using (hasDerivAt_id t).const_mul (5 / 12 : ℝ)
    exact h1.add_const (Real.log (5 / 43) / 2)
  · intro t
    have harg : 2 * azFront t - 5 / 6 * t = Real.log (5 / 43) := by
      simp only [azFront]; ring
    have hexp : Real.exp (2 * azFront t - 5 / 6 * t) = 5 / 43 := by
      rw [harg, Real.exp_log (by norm_num)]
    have hd := azWave_hasDerivAt_x (azFront t) t
    convert hd using 1
    simp only [azWave, hexp]
    norm_num

/-- Counterexample witnessing on a genuine classical Fisher–KPP PDE solution `(azWave, azFront)`
with `D = 1 / 24`, `lam = 1`, `K = 1`, and `f ≡ 5 / 12` that omitting the diffusivity factor `D`
in the dimensional boundary condition (`u_x(L(t), t) = -u(L(t), t) L'(t)`) fails to transform into
the nondimensional boundary condition `∂û/∂X(L̂(T), T) = -û(L̂(T), T) L̂'(T)`:
all three unscaled dimensional equations hold, yet the nondimensionalized derivatives differ by a
factor of `1 / D = 24`. -/
theorem unscaledDimBC_fails_nondim :
    let D : ℝ := 1 / 24
    let f : ℝ → ℝ := fun _ ↦ 5 / 12
    (∀ t > (0 : ℝ), ∀ x < azFront t, ∃ ux uxx ut,
      HasDerivAt (fun y ↦ azWave y t) ux x ∧
      HasDerivAt (fun y ↦ deriv (fun z ↦ azWave z t) y) uxx x ∧
      HasDerivAt (fun s ↦ azWave x s) ut t ∧
      ut = D * uxx + 1 * azWave x t * (1 - azWave x t / 1)) ∧
    (∀ t : ℝ, HasDerivAt azFront (f (azWave (azFront t) t)) t) ∧
    (∀ t : ℝ, HasDerivAt (fun y ↦ azWave y t)
      (-(azWave (azFront t) t * f (azWave (azFront t) t))) (azFront t)) ∧
    ∀ T : ℝ,
      deriv (fun Y ↦ nondimU D 1 1 azWave Y T) (nondimL D 1 azFront T) ≠
        -(nondimU D 1 1 azWave (nondimL D 1 azFront T) T * deriv (nondimL D 1 azFront) T) := by
  intro D f
  obtain ⟨hpde, hL, hbc⟩ := azWave_solves_unscaled_system
  refine ⟨hpde, hL, hbc, fun T ↦ ?_⟩
  let α : ℝ := Real.sqrt (D / 1)
  let β : ℝ := Real.sqrt (1 / D)
  have hD_pos : 0 < D := by norm_num [D]
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hαβ : α * β = 1 := sqrt_div_mul_sqrt_div hD_pos zero_lt_one
  have harg : nondimL D 1 azFront T * α = azFront T := by
    rw [nondimL_def, div_one]
    calc azFront T * β * α = azFront T * (α * β) := by ring
      _ = azFront T := by rw [hαβ, mul_one]
  have hdU : HasDerivAt (fun Y ↦ nondimU D 1 1 azWave Y T)
      (-(azWave (azFront T) T * (5 / 12)) * α) (nondimL D 1 azFront T) := by
    have hu0 := hbc T
    rw [← harg] at hu0
    have h1 := (hasDerivAt_comp_mul_right hu0).div_const (1 : ℝ)
    have hfun : (fun Y ↦ azWave (Y * α) T / 1) = (fun Y ↦ nondimU D 1 1 azWave Y T) := by
      ext Y; simp [nondimU_def, α]
    rw [hfun, harg, div_one] at h1
    exact h1
  have hnL_eq : nondimL D 1 azFront = fun S ↦ azFront S * β := by
    ext S; simp [nondimL_def, β]
  have hdL : HasDerivAt (nondimL D 1 azFront) (5 / 12 * β) T := by
    rw [hnL_eq]; exact (hL T).mul_const β
  have hU_val : nondimU D 1 1 azWave (nondimL D 1 azFront T) T = azWave (azFront T) T := by
    change azWave (nondimL D 1 azFront T * α) (T / 1) / 1 = azWave (azFront T) T
    rw [harg, div_one, div_one]
  have hu_pos : 0 < azWave (azFront T) T := by
    simp only [azWave]
    positivity
  have hα_ne_β : α ≠ β := by
    intro heq
    have h1 : α ^ 2 = 1 / 24 := by
      simp only [α, D, div_one]
      exact Real.sq_sqrt (by norm_num)
    have h2 : β ^ 2 = 24 := by
      simp only [β, D]
      norm_num
    rw [heq] at h1
    linarith [h1, h2]
  rw [hdU.deriv, hU_val, hdL.deriv]
  intro heq
  apply hα_ne_β
  have hfac : azWave (azFront T) T * (5 / 12) ≠ 0 := by positivity
  have heq' : (azWave (azFront T) T * (5 / 12)) * α = (azWave (azFront T) T * (5 / 12)) * β := by
    linarith
  exact mul_left_cancel₀ hfac heq'

/-- Counterexample witnessing on the exact same dimensional Fisher–KPP PDE solution
`(azWave, azFront)` with `D = 1 / 24`, `lam = 1`, `K = 1`, `f ≡ 5 / 12` that the paper's stated
velocity rescaling `f̂_paper(U) = √(D / lam) * f(K * U)` differs from `dL̂/dT` by a factor of
`D`. -/
theorem paperVelocityRescaling_fails_nondim_witness :
    let D : ℝ := 1 / 24
    let f : ℝ → ℝ := fun _ ↦ 5 / 12
    let fPaper : ℝ → ℝ := fun U ↦ Real.sqrt (D / 1) * f (1 * U)
    (∀ t > (0 : ℝ), ∀ x < azFront t, ∃ ux uxx ut,
      HasDerivAt (fun y ↦ azWave y t) ux x ∧
      HasDerivAt (fun y ↦ deriv (fun z ↦ azWave z t) y) uxx x ∧
      HasDerivAt (fun s ↦ azWave x s) ut t ∧
      ut = D * uxx + 1 * azWave x t * (1 - azWave x t / 1)) ∧
    (∀ t : ℝ, HasDerivAt azFront (f (azWave (azFront t) t)) t) ∧
    ∀ T : ℝ,
      deriv (nondimL D 1 azFront) T ≠
        fPaper (nondimU D 1 1 azWave (nondimL D 1 azFront T) T) := by
  intro D f fPaper
  obtain ⟨hpde, hL, _⟩ := azWave_solves_unscaled_system
  refine ⟨hpde, hL, fun T ↦ ?_⟩
  let α : ℝ := Real.sqrt (D / 1)
  let β : ℝ := Real.sqrt (1 / D)
  have hD_pos : 0 < D := by norm_num [D]
  have hnL_eq : nondimL D 1 azFront = fun S ↦ azFront S * β := by
    ext S; simp [nondimL_def, β]
  have hdL : HasDerivAt (nondimL D 1 azFront) (5 / 12 * β) T := by
    rw [hnL_eq]; exact (hL T).mul_const β
  rw [hdL.deriv]
  change 5 / 12 * β ≠ α * (5 / 12)
  have hα_ne_β : α ≠ β := by
    intro heq
    have h1 : α ^ 2 = 1 / 24 := by
      simp only [α, D, div_one]; exact Real.sq_sqrt (by norm_num)
    have h2 : β ^ 2 = 24 := by
      simp only [β, D]; norm_num
    rw [heq] at h1
    linarith [h1, h2]
  intro heq
  exact hα_ne_β (by linarith)

/-- General velocity-rescaling mismatch for `D = 4, lam = 1, K = 1`: the paper's stated velocity
rescaling `f̂_paper(U) = √(D / lam) * f(K * U)` equals `2 * f(U)`, whereas
`dL̂/dT = (1 / 2) * dL/dt = (1 / 2) * f(U)`, so they disagree whenever `f(U) ≠ 0`. -/
theorem paperVelocityRescaling_fails_nondim {f : ℝ → ℝ} {L : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T : ℝ}
    (hL : HasDerivAt L (f (u (L T) T)) T)
    (hf : f (u (L T) T) ≠ 0) :
    let fPaper : ℝ → ℝ := fun U ↦ Real.sqrt (4 / 1) * f (1 * U)
    deriv (nondimL 4 1 L) T = (1 / 2) * f (u (L T) T) ∧
    fPaper (nondimU 4 1 1 u (nondimL 4 1 L T) T) = 2 * f (u (L T) T) ∧
    deriv (nondimL 4 1 L) T ≠ fPaper (nondimU 4 1 1 u (nondimL 4 1 L T) T) := by
  intro fPaper
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hnL_eq : nondimL 4 1 L = fun S ↦ L S * (1 / 2) := by
    ext S
    simp [nondimL, hsqrt4]
  have hdL : HasDerivAt (nondimL 4 1 L) ((1 / 2) * f (u (L T) T)) T := by
    rw [hnL_eq]
    convert hL.mul_const (1 / 2 : ℝ) using 1
    ring
  have hU_eq : nondimU 4 1 1 u (nondimL 4 1 L T) T = u (L T) T := by
    rw [nondimU_def, hnL_eq]
    simp only [div_one, hsqrt4]
    have : L T * (1 / 2) * 2 = L T := by ring
    rw [this]
  have hfP : fPaper (nondimU 4 1 1 u (nondimL 4 1 L T) T) = 2 * f (u (L T) T) := by
    simp [fPaper, hsqrt4, hU_eq]
  refine ⟨hdL.deriv, hfP, ?_⟩
  rw [hdL.deriv, hfP]
  intro heq
  apply hf
  linarith

/-! ### 5. Travelling wave reduction, phase-plane ODE, and Table 1 comparison -/

/-- The autonomous first-order phase-plane vector field for travelling waves of speed `c`:
`F_c(U, W) = (W, -c W - U (1 - U))`. -/
def twVectorField (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, -c * p.2 - p.1 * (1 - p.1))

lemma twVectorField_def (c : ℝ) (p : ℝ × ℝ) :
    twVectorField c p = (p.2, -c * p.2 - p.1 * (1 - p.1)) := by
  rfl

@[simp]
lemma twVectorField_apply (c U W : ℝ) :
    twVectorField c (U, W) = (W, -c * W - U * (1 - U)) := by
  rfl

@[simp]
lemma twVectorField_fst (c : ℝ) (p : ℝ × ℝ) :
    (twVectorField c p).1 = p.2 := by
  rfl

@[simp]
lemma twVectorField_snd (c : ℝ) (p : ℝ × ℝ) :
    (twVectorField c p).2 = -c * p.2 - p.1 * (1 - p.1) := by
  rfl

/-- A travelling-wave profile `U : ℝ → ℝ` satisfies the second-order Fisher–KPP travelling-wave
ODE `U'' + c U' + U (1 - U) = 0` on `(-∞, 0]`. -/
def IsTravellingWaveODE (c : ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ z ≤ 0, HasDerivAt U (deriv U z) z ∧
    HasDerivAt (deriv U) (-c * deriv U z - U z * (1 - U z)) z

lemma isTravellingWaveODE_iff (c : ℝ) (U : ℝ → ℝ) :
    IsTravellingWaveODE c U ↔
      ∀ z ≤ 0, HasDerivAt U (deriv U z) z ∧
        HasDerivAt (deriv U) (-c * deriv U z - U z * (1 - U z)) z := by
  rfl

/-- Equivalence with the first-order phase-plane ODE `(U', W') = twVectorField c (U, W)` on
`(-∞, 0]`. -/
theorem isTravellingWaveODE_iff_phasePlane (c : ℝ) (U : ℝ → ℝ) :
    IsTravellingWaveODE c U ↔
      ∀ z ≤ 0, HasDerivAt (fun s ↦ (U s, deriv U s)) (twVectorField c (U z, deriv U z)) z := by
  rw [isTravellingWaveODE_iff]
  constructor
  · intro h z hz
    obtain ⟨h1, h2⟩ := h z hz
    exact h1.prodMk h2
  · intro h z hz
    have hp := h z hz
    refine ⟨?_, ?_⟩
    · have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)
        (p := (U z, deriv U z))).comp_hasDerivAt z hp
      exact h1
    · have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
        (p := (U z, deriv U z))).comp_hasDerivAt z hp
      exact h2

/-- A strictly positive mass-conserving travelling wave of speed `c` for boundary velocity law `f`:
`U` solves the travelling-wave ODE on `(-∞, 0]`, approaches carrying capacity `1` as `z → -∞`,
satisfies `U'(0) = -U(0) c` and `c = f(U(0))`, and stays strictly positive on `(-∞, 0]`. -/
def IsMassConservingTW (c : ℝ) (f : ℝ → ℝ) (U : ℝ → ℝ) : Prop :=
  IsTravellingWaveODE c U ∧
  Tendsto U atBot (𝓝 1) ∧
  deriv U 0 = -U 0 * c ∧
  c = f (U 0) ∧
  ∀ z ≤ 0, 0 < U z

lemma isMassConservingTW_iff (c : ℝ) (f : ℝ → ℝ) (U : ℝ → ℝ) :
    IsMassConservingTW c f U ↔
      IsTravellingWaveODE c U ∧
      Tendsto U atBot (𝓝 1) ∧
      deriv U 0 = -U 0 * c ∧
      c = f (U 0) ∧
      ∀ z ≤ 0, 0 < U z := by
  rfl

/-- **PDE-to-ODE travelling wave theorem**: if `U` solves `IsTravellingWaveODE c U` with
`U'(0) = -U(0) c` and `c = f(U(0))`, then `u(x, t) = U(x - c t)` and `L(t) = c t` form a
classical solution of the nondimensional free-boundary Fisher–KPP PDE `HasNondimFisherKPPPDE`. -/
theorem hasNondimFisherKPPPDE_of_travellingWave {c : ℝ} {f : ℝ → ℝ} {U : ℝ → ℝ}
    (hode : IsTravellingWaveODE c U)
    (hflux : deriv U 0 = -U 0 * c)
    (hvel : c = f (U 0)) :
    HasNondimFisherKPPPDE f (fun x t ↦ U (x - c * t)) (fun t ↦ c * t) := by
  rw [hasNondimFisherKPPPDE_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro t _ x hx
    have hz : x - c * t ≤ 0 := sub_nonpos.mpr hx.le
    obtain ⟨hU, hU'⟩ := hode (x - c * t) hz
    refine ⟨deriv U (x - c * t), -c * deriv U (x - c * t) - U (x - c * t) * (1 - U (x - c * t)),
      -c * deriv U (x - c * t), ?_, ?_, ?_, ?_⟩
    · have hlin : HasDerivAt (fun y : ℝ ↦ y - c * t) 1 x := (hasDerivAt_id x).sub_const (c * t)
      have hcomp : HasDerivAt (fun y ↦ U (y - c * t)) (deriv U (x - c * t) * 1) x :=
        hU.comp x hlin
      simpa using hcomp
    · have hderiv_eq : ∀ᶠ y in 𝓝 x,
          deriv (fun z ↦ U (z - c * t)) y = deriv U (y - c * t) := by
        have hopen : {y : ℝ | y < c * t} ∈ 𝓝 x :=
          IsOpen.mem_nhds (isOpen_lt continuous_id continuous_const) hx
        filter_upwards [hopen] with y hy
        obtain ⟨hUy, _⟩ := hode (y - c * t) (sub_nonpos.mpr hy.le)
        have hlin : HasDerivAt (fun z : ℝ ↦ z - c * t) 1 y := (hasDerivAt_id y).sub_const (c * t)
        have hcomp : HasDerivAt (fun z ↦ U (z - c * t)) (deriv U (y - c * t) * 1) y :=
          hUy.comp y hlin
        simpa using hcomp.deriv
      have hlin : HasDerivAt (fun y : ℝ ↦ y - c * t) 1 x := (hasDerivAt_id x).sub_const (c * t)
      have hcomp := HasDerivAt.comp x hU' hlin
      have hcomp' : HasDerivAt (fun y ↦ deriv U (y - c * t))
          (-c * deriv U (x - c * t) - U (x - c * t) * (1 - U (x - c * t))) x := by
        simpa [Function.comp_def] using hcomp
      exact hcomp'.congr_of_eventuallyEq hderiv_eq
    · have hlin : HasDerivAt (fun s : ℝ ↦ x - c * s) (-c) t := by
        have hmul : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
          simpa using (hasDerivAt_id t).const_mul c
        have hneg : HasDerivAt (fun s : ℝ ↦ -(c * s)) (-c) t := hmul.neg
        have hadd : HasDerivAt (fun s : ℝ ↦ -(c * s) + x) (-c) t := hneg.add_const x
        have hfun : (fun s : ℝ ↦ -(c * s) + x) = (fun s : ℝ ↦ x - c * s) := by
          ext s; ring
        rwa [hfun] at hadd
      have hcomp : HasDerivAt (fun s ↦ U (x - c * s)) (deriv U (x - c * t) * (-c)) t :=
        HasDerivAt.comp t hU hlin
      have hmul_comm : deriv U (x - c * t) * (-c) = -c * deriv U (x - c * t) := by ring
      rwa [hmul_comm] at hcomp
    · ring
  · intro t _
    have hL : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    simpa [sub_self, hvel] using hL
  · intro t _
    obtain ⟨hU0, _⟩ := hode 0 le_rfl
    have hU0' : HasDerivAt U (deriv U 0) (c * t - c * t) := by
      rwa [sub_self]
    have hlin : HasDerivAt (fun y : ℝ ↦ y - c * t) 1 (c * t) :=
      (hasDerivAt_id (c * t)).sub_const (c * t)
    have hcomp : HasDerivAt (fun y ↦ U (y - c * t)) (deriv U 0 * 1) (c * t) :=
      HasDerivAt.comp (c * t) hU0' hlin
    have hval : deriv U 0 * 1 = -(U (c * t - c * t) * f (U (c * t - c * t))) := by
      simp only [mul_one, sub_self]
      rw [hflux, ← hvel]
      ring
    rwa [hval] at hcomp

/-- The constant carrying-capacity profile `U ≡ 1` with zero wave speed `c = 0` is a
mass-conserving travelling wave whenever `f 1 = 0`. -/
theorem isMassConservingTW_const_one {f : ℝ → ℝ} (hf : f 1 = 0) :
    IsMassConservingTW 0 f (fun _ ↦ 1) := by
  rw [isMassConservingTW_iff]
  have hderiv : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by
    ext z
    exact (hasDerivAt_const z (1 : ℝ)).deriv
  refine ⟨?_, tendsto_const_nhds, ?_, ?_, fun _ _ ↦ zero_lt_one⟩
  · intro z _
    rw [hderiv]
    refine ⟨hasDerivAt_const z (1 : ℝ), ?_⟩
    simpa using hasDerivAt_const z (0 : ℝ)
  · simp [hderiv]
  · exact hf.symm

/-- Fisher–Stefan phase-plane boundary condition at `(U0, W0)`: `U0 = 0` and `c = -κ * W0`. -/
def IsFisherStefanBC (κ c U0 W0 : ℝ) : Prop :=
  U0 = 0 ∧ c = -κ * W0

/-- Modified Fisher–Stefan phase-plane boundary condition at `(U0, W0)` with prescribed front
density `uf`: `U0 = uf` and `c = -κ * W0`. -/
def IsModifiedFisherStefanBC (κ uf c U0 W0 : ℝ) : Prop :=
  U0 = uf ∧ c = -κ * W0

/-- Mass-conserving phase-plane boundary condition at `(U0, W0)` with velocity law `f`:
`W0 = -c * U0` and `c = f U0`. -/
def IsMassConservingBC (f : ℝ → ℝ) (c U0 W0 : ℝ) : Prop :=
  W0 = -c * U0 ∧ c = f U0

@[simp]
lemma isFisherStefanBC_iff (κ c U0 W0 : ℝ) :
    IsFisherStefanBC κ c U0 W0 ↔ U0 = 0 ∧ c = -κ * W0 := by
  rfl

@[simp]
lemma isModifiedFisherStefanBC_iff (κ uf c U0 W0 : ℝ) :
    IsModifiedFisherStefanBC κ uf c U0 W0 ↔ U0 = uf ∧ c = -κ * W0 := by
  rfl

@[simp]
lemma isMassConservingBC_iff (f : ℝ → ℝ) (c U0 W0 : ℝ) :
    IsMassConservingBC f c U0 W0 ↔ W0 = -c * U0 ∧ c = f U0 := by
  rfl

/-- Setting `uf = 0` in the modified Fisher–Stefan boundary condition recovers the classical
Fisher–Stefan boundary condition. -/
theorem isModifiedFisherStefanBC_zero_iff (κ c U0 W0 : ℝ) :
    IsModifiedFisherStefanBC κ 0 c U0 W0 ↔ IsFisherStefanBC κ c U0 W0 := by
  rfl

/-- Truncation point characterization for the Fisher–Stefan model when `κ ≠ 0`:
`(U0, W0) = (0, -c / κ)`. -/
theorem isFisherStefanBC_iff_truncation {κ : ℝ} (hκ : κ ≠ 0) (c U0 W0 : ℝ) :
    IsFisherStefanBC κ c U0 W0 ↔ (U0, W0) = (0, -c / κ) := by
  rw [isFisherStefanBC_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hU, hc⟩
    refine ⟨hU, ?_⟩
    field_simp [hκ]
    linarith
  · rintro ⟨hU, hW⟩
    refine ⟨hU, ?_⟩
    rw [hW]
    field_simp [hκ]

/-- Truncation point characterization for the modified Fisher–Stefan model when `κ ≠ 0`:
`(U0, W0) = (uf, -c / κ)`. -/
theorem isModifiedFisherStefanBC_iff_truncation {κ : ℝ} (hκ : κ ≠ 0) (uf c U0 W0 : ℝ) :
    IsModifiedFisherStefanBC κ uf c U0 W0 ↔ (U0, W0) = (uf, -c / κ) := by
  rw [isModifiedFisherStefanBC_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hU, hc⟩
    refine ⟨hU, ?_⟩
    field_simp [hκ]
    linarith
  · rintro ⟨hU, hW⟩
    refine ⟨hU, ?_⟩
    rw [hW]
    field_simp [hκ]

/-- Truncation point characterization for the mass-conserving model:
`(U0, W0) = (U*, -c * U*)` with `c = f U*`. -/
theorem isMassConservingBC_iff_truncation (f : ℝ → ℝ) (c U0 W0 : ℝ) :
    IsMassConservingBC f c U0 W0 ↔ ∃ Ustar, (U0, W0) = (Ustar, -c * Ustar) ∧ c = f Ustar := by
  rw [isMassConservingBC_iff]
  constructor
  · rintro ⟨hW, hc⟩
    exact ⟨U0, Prod.ext rfl hW, hc⟩
  · rintro ⟨Ustar, hp, hc⟩
    rw [Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    exact ⟨rfl, hc⟩

/-- Bridge to upstream Fisher–KPP front theory: any classical `TauCeti.PDE.IsTravelingFront`
for the logistic nonlinearity `s ↦ s * (1 - s)` solves `IsTravellingWaveODE c φ` on `(-∞, 0]`. -/
theorem isTravellingWaveODE_of_isTravelingFront {c : ℝ} {φ : ℝ → ℝ}
    (hφ : TauCeti.PDE.IsTravelingFront (fun s : ℝ ↦ s * (1 - s)) c φ) :
    IsTravellingWaveODE c φ := by
  intro z _
  refine ⟨(hφ.differentiable z).hasDerivAt, ?_⟩
  have hd : HasDerivAt (deriv φ) (deriv (deriv φ) z) z :=
    (hφ.differentiable_deriv z).hasDerivAt
  have hode := hφ.ode z
  rw [TauCeti.PDE.kppExt_of_mem_Icc (Ioo_subset_Icc_self (hφ.mem_Ioo z))] at hode
  have hval : deriv (deriv φ) z = -c * deriv φ z - φ z * (1 - φ z) := by linarith
  rwa [hval] at hd

/-- The canonical minimal-speed Fisher–KPP travelling front `TauCeti.PDE.kppFront` for the
logistic reaction nonlinearity solves `IsTravellingWaveODE 2` with `φ(z) ∈ (0, 1)`,
`φ'(z) < 0`, and `φ(-∞) = 1`. -/
theorem kppFront_isTravellingWaveODE :
    let φ := TauCeti.PDE.kppFront (fun s : ℝ ↦ s * (1 - s))
    IsTravellingWaveODE 2 φ ∧
    Tendsto φ atBot (𝓝 1) ∧
    (∀ z : ℝ, φ z ∈ Ioo (0 : ℝ) 1) ∧
    (∀ z : ℝ, deriv φ z < 0) := by
  have hkpp := TauCeti.PDE.isFisherKPP_logistic
  have hfront : TauCeti.PDE.IsTravelingFront (fun s : ℝ ↦ s * (1 - s)) 2
      (TauCeti.PDE.kppFront (fun s : ℝ ↦ s * (1 - s))) := by
    rw [← TauCeti.PDE.kppMinimalSpeed_logistic]
    exact TauCeti.PDE.isTravelingFront_kppFront hkpp
  exact ⟨isTravellingWaveODE_of_isTravelingFront hfront,
    hfront.tendsto_atBot, hfront.mem_Ioo, fun z ↦ hfront.deriv_neg hkpp z⟩

end Papers.arxiv_2607_02779
