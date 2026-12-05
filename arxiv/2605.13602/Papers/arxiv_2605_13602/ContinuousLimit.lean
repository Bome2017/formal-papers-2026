module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Abeyaratne, Roberto Paroni, Marco
   Picchi Scardaoni, "Surface Growth Driven by an Optimality Criterion", arXiv:2605.13602 (v1),
   https://arxiv.org/abs/2605.13602v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_13602.RegularizedFirstVariation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous-Time Limit of the Regularized Incremental Scheme

Formalization of the piecewise-constant time interpolations $m^\tau(t)$, $h^\tau(x,t)$,
$\varphi^\tau(x,t)$, $(\varepsilon^p)^\tau(x,t)$, and $(\kappa^p)^\tau(x,t)$, equivalence between
the discrete-step and time-interpolated weak formulations, and the passage to the continuous-time
constrained gradient-flow weak formulation as $\tau \to 0^+$.

## Main declarations

- `timeStepIndex`, `piecewiseTimeMass`, `piecewiseTimeField`, `piecewiseTimeMass_eq_of_mem_Ico`,
  `piecewiseTimeField_eq_of_mem_Ico`, `timeStep_grid_bounds`, `tendsto_piecewiseTimeMass`:
  piecewise-constant time interpolations indexed by $\lfloor t/\tau \rfloor$, step-evaluation
  identities, bracket bounds, and convergence $\lim_{\tau \to 0^+} m^\tau(t) = m(t)$.
- `IsDiscreteStepWeakSolution`, `IsInterpolatedWeakSolution`,
  `discreteWeakForm_iff_interpolatedWeakForm`: equivalence between the discrete weak formulation
  and the interpolated weak formulation.
- `ContinuousTimeSliceVariation`, `ContinuousTimeVariation`,
  `IsContinuousGradientFlowWeakSolution`, `tendsto_interpolatedWeakForm_single`,
  `tendsto_continuousWeakForm`, `uniformGrowth_continuousWeakForm_nonvacuous`: continuous-time
  test variation spaces $\mathcal{A}$, constrained gradient-flow weak formulation, limit passage as
  $\tau \to 0^+$, and concrete constant-moment benchmark verification.

## Source correspondence

- Section 5, equations `\label{prob_i_wf}`, and `\label{prob_i_wf3}`
  (`arXiv:2605.13602v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_13602

open Filter MeasureTheory Set Topology

/-! ### Piecewise-Constant Time Interpolations and Continuous-Time Limit -/

/-- Discrete step index $\lfloor t / \tau \rfloor$ associated with time $t$ and step size
$\tau > 0$. -/
noncomputable def timeStepIndex (τ t : ℝ) : ℤ :=
  ⌊t / τ⌋

theorem timeStepIndex_def (τ t : ℝ) :
    timeStepIndex τ t = ⌊t / τ⌋ :=
  rfl

/-- Piecewise-constant time interpolation $m^\tau(t) := m(\lfloor t / \tau \rfloor \tau)$ of the
prescribed mass history $t \mapsto m(t)$. -/
noncomputable def piecewiseTimeMass (m : ℝ → ℝ) (τ t : ℝ) : ℝ :=
  m ((timeStepIndex τ t : ℝ) * τ)

theorem piecewiseTimeMass_def (m : ℝ → ℝ) (τ t : ℝ) :
    piecewiseTimeMass m τ t = m ((timeStepIndex τ t : ℝ) * τ) :=
  rfl

/-- Piecewise-constant time interpolation $u^\tau(x, t) := u_{\lfloor t / \tau \rfloor}(x)$ of a
discrete-time sequence of spatial profiles $(u_i)_{i \in \mathbb{Z}}$. -/
noncomputable def piecewiseTimeField (uSeq : ℤ → ℝ → ℝ) (τ x t : ℝ) : ℝ :=
  uSeq (timeStepIndex τ t) x

theorem piecewiseTimeField_def (uSeq : ℤ → ℝ → ℝ) (τ x t : ℝ) :
    piecewiseTimeField uSeq τ x t = uSeq (timeStepIndex τ t) x :=
  rfl

/-- On each half-open time interval $t \in [i\tau, (i+1)\tau)$ with $\tau > 0$, the step index
$\lfloor t / \tau \rfloor$ equals $i$. -/
theorem timeStepIndex_eq_of_mem_Ico {τ t : ℝ} {i : ℤ} (hτ : 0 < τ)
    (ht : t ∈ Ico ((i : ℝ) * τ) (((i + 1 : ℤ) : ℝ) * τ)) :
    timeStepIndex τ t = i := by
  rw [timeStepIndex, Int.floor_eq_iff, le_div_iff₀ hτ, div_lt_iff₀ hτ]
  simpa [Int.cast_add, Int.cast_one] using ht

/-- On each half-open time interval $t \in [i\tau, (i+1)\tau)$ with $\tau > 0$, the shifted step
index $\lfloor (t - \tau) / \tau \rfloor$ equals $i - 1$. -/
theorem timeStepIndex_sub_tau_eq_of_mem_Ico {τ t : ℝ} {i : ℤ} (hτ : 0 < τ)
    (ht : t ∈ Ico ((i : ℝ) * τ) (((i + 1 : ℤ) : ℝ) * τ)) :
    timeStepIndex τ (t - τ) = i - 1 := by
  refine timeStepIndex_eq_of_mem_Ico hτ ?_
  rw [mem_Ico] at ht ⊢
  push_cast at ht ⊢
  constructor <;> linarith

/-- Evaluation of $m^\tau(t)$ and $m^\tau(t - \tau)$ on $t \in [i\tau, (i+1)\tau)$:
when $m_i = m(i\tau)$ for all $i \in \mathbb{Z}$, we have $m^\tau(t) = m_i$ and
$m^\tau(t - \tau) = m_{i-1}$. -/
theorem piecewiseTimeMass_eq_of_mem_Ico {m : ℝ → ℝ} {mSeq : ℤ → ℝ} {τ t : ℝ} {i : ℤ}
    (hm_grid : ∀ i : ℤ, mSeq i = m ((i : ℝ) * τ)) (hτ : 0 < τ)
    (ht : t ∈ Ico ((i : ℝ) * τ) (((i + 1 : ℤ) : ℝ) * τ)) :
    piecewiseTimeMass m τ t = mSeq i ∧ piecewiseTimeMass m τ (t - τ) = mSeq (i - 1) := by
  rw [piecewiseTimeMass, piecewiseTimeMass, timeStepIndex_eq_of_mem_Ico hτ ht,
    timeStepIndex_sub_tau_eq_of_mem_Ico hτ ht, hm_grid i, hm_grid (i - 1)]
  exact ⟨rfl, rfl⟩

/-- Evaluation of any piecewise-constant interpolated field $u^\tau(x, t)$ and its time-shifted
value $u^\tau(x, t - \tau)$ on $t \in [i\tau, (i+1)\tau)$:
$u^\tau(x, t) = u_i(x)$ and $u^\tau(x, t - \tau) = u_{i-1}(x)$. -/
theorem piecewiseTimeField_eq_of_mem_Ico (uSeq : ℤ → ℝ → ℝ) {τ x t : ℝ} {i : ℤ} (hτ : 0 < τ)
    (ht : t ∈ Ico ((i : ℝ) * τ) (((i + 1 : ℤ) : ℝ) * τ)) :
    piecewiseTimeField uSeq τ x t = uSeq i x ∧
      piecewiseTimeField uSeq τ x (t - τ) = uSeq (i - 1) x := by
  rw [piecewiseTimeField, piecewiseTimeField, timeStepIndex_eq_of_mem_Ico hτ ht,
    timeStepIndex_sub_tau_eq_of_mem_Ico hτ ht]
  exact ⟨rfl, rfl⟩

/-- Bracket inequality $t - \tau \le \lfloor t / \tau \rfloor \tau \le t$ for $\tau > 0$. -/
theorem timeStep_grid_bounds {τ t : ℝ} (hτ : 0 < τ) :
    t - τ ≤ (timeStepIndex τ t : ℝ) * τ ∧ (timeStepIndex τ t : ℝ) * τ ≤ t := by
  have h1 : (⌊t / τ⌋ : ℝ) ≤ t / τ := Int.floor_le (t / τ)
  have h2 : t / τ - 1 ≤ (⌊t / τ⌋ : ℝ) := le_of_lt (Int.sub_one_lt_floor (t / τ))
  rw [timeStepIndex]
  constructor
  · have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt hτ)
    have hdiv : (t / τ - 1) * τ = t - τ := by field_simp [ne_of_gt hτ]
    linarith
  · exact (le_div_iff₀ hτ).mp h1

/-- Convergence $\lim_{\tau \to 0^+} m^\tau(t) = m(t)$ for every continuous mass history
$m : \mathbb{R} \to \mathbb{R}$ and every $t \in \mathbb{R}$. -/
theorem tendsto_piecewiseTimeMass {m : ℝ → ℝ} (hm : Continuous m) (t : ℝ) :
    Tendsto (fun τ ↦ piecewiseTimeMass m τ t) (𝓝[>] 0) (𝓝 (m t)) := by
  have hgrid : Tendsto (fun τ ↦ (timeStepIndex τ t : ℝ) * τ) (𝓝[>] 0) (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun τ ↦ t - τ) (h := fun _ ↦ t) ?_ tendsto_const_nhds ?_ ?_
    · have h0 : Tendsto (fun τ : ℝ ↦ τ) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := t)).sub h0
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact (timeStep_grid_bounds hτ).1
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact (timeStep_grid_bounds hτ).2
  exact (hm.tendsto t).comp hgrid

/-- Discrete weak formulation `\label{prob_i_wf}` at step $i \in \mathbb{Z}$ for step size
$\tau > 0$, guarded by integrability of the height profile and weak-form drift on $[0,\ell]$. -/
def IsDiscreteStepWeakSolution (ℓ τ : ℝ) (c' : ℝ → ℝ → ℝ → ℝ)
    (hSeq εpSeq κpSeq : ℤ → ℝ → ℝ) (mSeq : ℤ → ℝ) (i : ℤ) : Prop :=
  IntervalIntegrable (hSeq i) volume 0 ℓ ∧
  IntervalIntegrable
    (fun x ↦ c' (hSeq i x) (εpSeq i x) (κpSeq i x) + (1 / τ) * (hSeq i x - hSeq (i - 1) x))
    volume 0 ℓ ∧
  (∀ φᵢ ∈ AdmissibleVariation ℓ (hSeq i) (hSeq (i - 1)),
    (∫ x in (0 : ℝ)..ℓ,
      (c' (hSeq i x) (εpSeq i x) (κpSeq i x) + (1 / τ) * (hSeq i x - hSeq (i - 1) x)) *
        φᵢ x) = 0) ∧
  (∫ x in (0 : ℝ)..ℓ, hSeq i x) = mSeq i ∧
  ∀ x ∈ Icc (0 : ℝ) ℓ, hSeq (i - 1) x ≤ hSeq i x

theorem isDiscreteStepWeakSolution_def (ℓ τ : ℝ) (c' : ℝ → ℝ → ℝ → ℝ)
    (hSeq εpSeq κpSeq : ℤ → ℝ → ℝ) (mSeq : ℤ → ℝ) (i : ℤ) :
    IsDiscreteStepWeakSolution ℓ τ c' hSeq εpSeq κpSeq mSeq i ↔
      IntervalIntegrable (hSeq i) volume 0 ℓ ∧
      IntervalIntegrable
        (fun x ↦ c' (hSeq i x) (εpSeq i x) (κpSeq i x) + (1 / τ) * (hSeq i x - hSeq (i - 1) x))
        volume 0 ℓ ∧
      (∀ φᵢ ∈ AdmissibleVariation ℓ (hSeq i) (hSeq (i - 1)),
        (∫ x in (0 : ℝ)..ℓ,
          (c' (hSeq i x) (εpSeq i x) (κpSeq i x) + (1 / τ) * (hSeq i x - hSeq (i - 1) x)) *
            φᵢ x) = 0) ∧
      (∫ x in (0 : ℝ)..ℓ, hSeq i x) = mSeq i ∧
      ∀ x ∈ Icc (0 : ℝ) ℓ, hSeq (i - 1) x ≤ hSeq i x :=
  Iff.rfl

/-- Piecewise-constant interpolated weak formulation `\label{prob_i_wf2}` at time
$t \in \mathbb{R}$, guarded by integrability of the interpolated height and drift on $[0,\ell]$. -/
def IsInterpolatedWeakSolution (ℓ τ : ℝ) (c' : ℝ → ℝ → ℝ → ℝ)
    (hSeq εpSeq κpSeq : ℤ → ℝ → ℝ) (m : ℝ → ℝ) (t : ℝ) : Prop :=
  IntervalIntegrable (fun x ↦ piecewiseTimeField hSeq τ x t) volume 0 ℓ ∧
  IntervalIntegrable
    (fun x ↦ c' (piecewiseTimeField hSeq τ x t)
        (piecewiseTimeField εpSeq τ x t)
        (piecewiseTimeField κpSeq τ x t) +
      (piecewiseTimeField hSeq τ x t - piecewiseTimeField hSeq τ x (t - τ)) / τ)
    volume 0 ℓ ∧
  (∀ φSeq : ℤ → ℝ → ℝ,
    (fun x ↦ piecewiseTimeField φSeq τ x t) ∈
      AdmissibleVariation ℓ (hSeq (timeStepIndex τ t)) (hSeq (timeStepIndex τ t - 1)) →
    (∫ x in (0 : ℝ)..ℓ,
      (c' (piecewiseTimeField hSeq τ x t)
          (piecewiseTimeField εpSeq τ x t)
          (piecewiseTimeField κpSeq τ x t) +
        (piecewiseTimeField hSeq τ x t - piecewiseTimeField hSeq τ x (t - τ)) / τ) *
        piecewiseTimeField φSeq τ x t) = 0) ∧
  (∫ x in (0 : ℝ)..ℓ, piecewiseTimeField hSeq τ x t) = piecewiseTimeMass m τ t ∧
  ∀ x ∈ Icc (0 : ℝ) ℓ,
    0 ≤ (piecewiseTimeField hSeq τ x t - piecewiseTimeField hSeq τ x (t - τ)) / τ

theorem isInterpolatedWeakSolution_def (ℓ τ : ℝ) (c' : ℝ → ℝ → ℝ → ℝ)
    (hSeq εpSeq κpSeq : ℤ → ℝ → ℝ) (m : ℝ → ℝ) (t : ℝ) :
    IsInterpolatedWeakSolution ℓ τ c' hSeq εpSeq κpSeq m t ↔
      IntervalIntegrable (fun x ↦ piecewiseTimeField hSeq τ x t) volume 0 ℓ ∧
      IntervalIntegrable
        (fun x ↦ c' (piecewiseTimeField hSeq τ x t)
            (piecewiseTimeField εpSeq τ x t)
            (piecewiseTimeField κpSeq τ x t) +
          (piecewiseTimeField hSeq τ x t - piecewiseTimeField hSeq τ x (t - τ)) / τ)
        volume 0 ℓ ∧
      (∀ φSeq : ℤ → ℝ → ℝ,
        (fun x ↦ piecewiseTimeField φSeq τ x t) ∈
          AdmissibleVariation ℓ (hSeq (timeStepIndex τ t)) (hSeq (timeStepIndex τ t - 1)) →
        (∫ x in (0 : ℝ)..ℓ,
          (c' (piecewiseTimeField hSeq τ x t)
               (piecewiseTimeField εpSeq τ x t)
               (piecewiseTimeField κpSeq τ x t) +
            (piecewiseTimeField hSeq τ x t - piecewiseTimeField hSeq τ x (t - τ)) / τ) *
            piecewiseTimeField φSeq τ x t) = 0) ∧
      (∫ x in (0 : ℝ)..ℓ, piecewiseTimeField hSeq τ x t) = piecewiseTimeMass m τ t ∧
      ∀ x ∈ Icc (0 : ℝ) ℓ,
        0 ≤ (piecewiseTimeField hSeq τ x t - piecewiseTimeField hSeq τ x (t - τ)) / τ :=
  Iff.rfl

private lemma timeStepIndex_sub_tau_eq {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    timeStepIndex τ (t - τ) = timeStepIndex τ t - 1 := by
  have hmem : t ∈ Ico ((timeStepIndex τ t : ℝ) * τ)
      (((timeStepIndex τ t + 1 : ℤ) : ℝ) * τ) := by
    have hb := timeStep_grid_bounds (t := t) hτ
    have hlt : t < ((timeStepIndex τ t : ℝ) + 1) * τ := by
      rw [timeStepIndex]
      exact (div_lt_iff₀ hτ).mp (Int.lt_floor_add_one (t / τ))
    rw [Int.cast_add, Int.cast_one]
    exact ⟨hb.2, hlt⟩
  exact timeStepIndex_sub_tau_eq_of_mem_Ico hτ hmem

/-- Equivalence between the discrete-step weak formulation `\label{prob_i_wf}` at every step
$i \in \mathbb{Z}$ and the piecewise-constant time-interpolated weak formulation
`\label{prob_i_wf2}` at every time $t \in \mathbb{R}$. -/
theorem discreteWeakForm_iff_interpolatedWeakForm {ℓ τ : ℝ} (hτ : 0 < τ)
    (c' : ℝ → ℝ → ℝ → ℝ) (hSeq εpSeq κpSeq : ℤ → ℝ → ℝ) {m : ℝ → ℝ} {mSeq : ℤ → ℝ}
    (hm_grid : ∀ i : ℤ, mSeq i = m ((i : ℝ) * τ)) :
    (∀ i : ℤ, IsDiscreteStepWeakSolution ℓ τ c' hSeq εpSeq κpSeq mSeq i) ↔
      (∀ t : ℝ, IsInterpolatedWeakSolution ℓ τ c' hSeq εpSeq κpSeq m t) := by
  constructor
  · intro hdisc t
    rcases hdisc (timeStepIndex τ t) with ⟨hh_int, hv_int, hwf, hmass, hirrev⟩
    refine ⟨hh_int, ?_, ?_, ?_, ?_⟩
    · convert hv_int using 1
      ext x
      simp only [piecewiseTimeField, timeStepIndex_sub_tau_eq hτ t]
      ring
    · intro φSeq hφ
      convert hwf (fun x ↦ piecewiseTimeField φSeq τ x t) hφ using 2
      ext x
      simp only [piecewiseTimeField, timeStepIndex_sub_tau_eq hτ t]
      ring
    · simpa [piecewiseTimeField, piecewiseTimeMass, hm_grid] using hmass
    · intro x hx
      simp only [piecewiseTimeField, timeStepIndex_sub_tau_eq hτ t]
      exact div_nonneg (sub_nonneg.mpr (hirrev x hx)) (le_of_lt hτ)
  · intro hinterp i
    have ht : (i : ℝ) * τ ∈ Ico ((i : ℝ) * τ) (((i + 1 : ℤ) : ℝ) * τ) := by
      push_cast
      exact ⟨le_rfl, by linarith⟩
    rcases hinterp ((i : ℝ) * τ) with ⟨hh_int, hv_int, hwf, hmass, hirrev⟩
    have hidx := timeStepIndex_eq_of_mem_Ico hτ ht
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [piecewiseTimeField, hidx] using hh_int
    · convert hv_int using 1
      ext x
      simp only [piecewiseTimeField, timeStepIndex_sub_tau_eq hτ ((i : ℝ) * τ), hidx]
      ring
    · intro φᵢ hφ
      have hφ' : (fun x ↦ piecewiseTimeField (fun _ ↦ φᵢ) τ x ((i : ℝ) * τ)) ∈
          AdmissibleVariation ℓ (hSeq (timeStepIndex τ ((i : ℝ) * τ)))
            (hSeq (timeStepIndex τ ((i : ℝ) * τ) - 1)) := by
        simpa [piecewiseTimeField, hidx] using hφ
      convert hwf (fun _ ↦ φᵢ) hφ' using 2
      ext x
      simp only [piecewiseTimeField, timeStepIndex_sub_tau_eq hτ ((i : ℝ) * τ), hidx]
      ring
    · simpa [piecewiseTimeField, piecewiseTimeMass, hidx, hm_grid i] using hmass
    · intro x hx
      have hnonneg := hirrev x hx
      simp only [piecewiseTimeField, timeStepIndex_sub_tau_eq hτ ((i : ℝ) * τ), hidx] at hnonneg
      exact sub_nonneg.mp ((div_nonneg_iff.mp hnonneg).resolve_right
        (fun hbad ↦ not_lt_of_ge hbad.2 hτ)).1

/-! ### Continuous-Time Test Variations and Constrained Gradient-Flow Limit -/

/-- Spatial slice at time $t$ of the continuous-time test variation space $\mathcal{A}$:
continuous functions $\psi : [0,\ell] \to \mathbb{R}$ with $\int_0^\ell \psi(x)\,dx = 0$ that
vanish wherever the time derivative $\partial_t h(x, t)$ (`deriv (fun s ↦ h x s) t`) is zero. -/
def ContinuousTimeSliceVariation (ℓ : ℝ) (h : ℝ → ℝ → ℝ) (t : ℝ) : Set (ℝ → ℝ) :=
  {ψ | ContinuousOn ψ (Icc (0 : ℝ) ℓ) ∧
    (∫ x in (0 : ℝ)..ℓ, ψ x) = 0 ∧
    ∀ x ∈ Icc (0 : ℝ) ℓ, deriv (fun s ↦ h x s) t = 0 → ψ x = 0}

theorem continuousTimeSliceVariation_def (ℓ : ℝ) (h : ℝ → ℝ → ℝ) (t : ℝ) :
    ContinuousTimeSliceVariation ℓ h t =
      {ψ | ContinuousOn ψ (Icc (0 : ℝ) ℓ) ∧
        (∫ x in (0 : ℝ)..ℓ, ψ x) = 0 ∧
        ∀ x ∈ Icc (0 : ℝ) ℓ, deriv (fun s ↦ h x s) t = 0 → ψ x = 0} :=
  rfl

@[simp]
theorem mem_continuousTimeSliceVariation_iff {ℓ t : ℝ} {h : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} :
    ψ ∈ ContinuousTimeSliceVariation ℓ h t ↔
      ContinuousOn ψ (Icc (0 : ℝ) ℓ) ∧
        (∫ x in (0 : ℝ)..ℓ, ψ x) = 0 ∧
        ∀ x ∈ Icc (0 : ℝ) ℓ, deriv (fun s ↦ h x s) t = 0 → ψ x = 0 :=
  Iff.rfl

/-- Space $\mathcal{A}$ of space-time test variations $\varphi : \mathbb{R} \to \mathbb{R} \to
\mathbb{R}$ on $[0,\ell] \times (0,\infty)$ whose spatial slice at every $t > 0$ belongs to
`ContinuousTimeSliceVariation ℓ h t`. -/
def ContinuousTimeVariation (ℓ : ℝ) (h : ℝ → ℝ → ℝ) : Set (ℝ → ℝ → ℝ) :=
  {φ | ∀ t > 0, (fun x ↦ φ x t) ∈ ContinuousTimeSliceVariation ℓ h t}

theorem continuousTimeVariation_def (ℓ : ℝ) (h : ℝ → ℝ → ℝ) :
    ContinuousTimeVariation ℓ h =
      {φ | ∀ t > 0, (fun x ↦ φ x t) ∈ ContinuousTimeSliceVariation ℓ h t} :=
  rfl

/-- Continuous-time constrained gradient-flow weak formulation `\label{prob_i_wf3}` at time $t$:
time-differentiability of $s \mapsto h(x, s)$ at $t$ on $[0,\ell]$, integrability of $h(\cdot, t)$
and $c'(h(\cdot, t); \varepsilon^p(\cdot, t), \kappa^p(\cdot, t)) + \partial_t h(\cdot, t)$ on
$[0,\ell]$, $\int_0^\ell \big(c'(h(x,t); \varepsilon^p(x,t), \kappa^p(x,t)) + \partial_t h(x,t)\big)
\psi(x)\,dx = 0$ for every $\psi \in \mathrm{ContinuousTimeSliceVariation}\ \ell\ h\ t$,
$\int_0^\ell h(x,t)\,dx = m(t)$, and $\partial_t h(x,t) \ge 0$ on $[0,\ell]$. -/
def IsContinuousGradientFlowWeakSolution (ℓ : ℝ) (c' : ℝ → ℝ → ℝ → ℝ)
    (h εp κp : ℝ → ℝ → ℝ) (m : ℝ → ℝ) (t : ℝ) : Prop :=
  (∀ x ∈ Icc (0 : ℝ) ℓ, DifferentiableAt ℝ (fun s ↦ h x s) t) ∧
  IntervalIntegrable (fun x ↦ h x t) volume 0 ℓ ∧
  IntervalIntegrable
    (fun x ↦ c' (h x t) (εp x t) (κp x t) + deriv (fun s ↦ h x s) t) volume 0 ℓ ∧
  (∀ ψ ∈ ContinuousTimeSliceVariation ℓ h t,
    (∫ x in (0 : ℝ)..ℓ,
      (c' (h x t) (εp x t) (κp x t) + deriv (fun s ↦ h x s) t) * ψ x) = 0) ∧
  (∫ x in (0 : ℝ)..ℓ, h x t) = m t ∧
  ∀ x ∈ Icc (0 : ℝ) ℓ, 0 ≤ deriv (fun s ↦ h x s) t

theorem isContinuousGradientFlowWeakSolution_def (ℓ : ℝ) (c' : ℝ → ℝ → ℝ → ℝ)
    (h εp κp : ℝ → ℝ → ℝ) (m : ℝ → ℝ) (t : ℝ) :
    IsContinuousGradientFlowWeakSolution ℓ c' h εp κp m t ↔
      (∀ x ∈ Icc (0 : ℝ) ℓ, DifferentiableAt ℝ (fun s ↦ h x s) t) ∧
      IntervalIntegrable (fun x ↦ h x t) volume 0 ℓ ∧
      IntervalIntegrable
        (fun x ↦ c' (h x t) (εp x t) (κp x t) + deriv (fun s ↦ h x s) t) volume 0 ℓ ∧
      (∀ ψ ∈ ContinuousTimeSliceVariation ℓ h t,
        (∫ x in (0 : ℝ)..ℓ,
          (c' (h x t) (εp x t) (κp x t) + deriv (fun s ↦ h x s) t) * ψ x) = 0) ∧
      (∫ x in (0 : ℝ)..ℓ, h x t) = m t ∧
      ∀ x ∈ Icc (0 : ℝ) ℓ, 0 ≤ deriv (fun s ↦ h x s) t :=
  Iff.rfl

/-- Space-time evaluation corollary: if `IsContinuousGradientFlowWeakSolution` holds at time
$t > 0$, then every $\varphi \in \mathrm{ContinuousTimeVariation}\ \ell\ h$ satisfies
$\int_0^\ell \big(c'(h(x,t); \varepsilon^p(x,t), \kappa^p(x,t)) + \partial_t h(x,t)\big)
\varphi(x,t)\,dx = 0$. -/
theorem continuousGradientFlow_apply_spaceTime {ℓ t : ℝ} (ht : 0 < t)
    {c' : ℝ → ℝ → ℝ → ℝ} {h εp κp : ℝ → ℝ → ℝ} {m : ℝ → ℝ}
    (hsol : IsContinuousGradientFlowWeakSolution ℓ c' h εp κp m t)
    {φ : ℝ → ℝ → ℝ} (hφ : φ ∈ ContinuousTimeVariation ℓ h) :
    (∫ x in (0 : ℝ)..ℓ,
      (c' (h x t) (εp x t) (κp x t) + deriv (fun s ↦ h x s) t) * φ x t) = 0 :=
  hsol.2.2.2.1 (fun x ↦ φ x t) (hφ t ht)

/-- Single-family limit passage: if a convergent family of discrete admissible variations
$\varphi^\tau(x, t) \to \varphi(x, t)$ satisfies the interpolated weak equation eventually as
$\tau \to 0^+$ under integrable domination and $c'$ is continuous on $\{p \mid 0 < p_1\}$ with
$0 < h(x, t)$ on $[0,\ell]$, then the limit satisfies the continuous weak equation. -/
theorem tendsto_interpolatedWeakForm_single {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {c' : ℝ → ℝ → ℝ → ℝ}
    (hc'_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ c' p.1 p.2.1 p.2.2) {p | 0 < p.1})
    {hSeq εpSeq κpSeq φSeq : ℝ → ℤ → ℝ → ℝ} {m : ℝ → ℝ}
    {h εp κp φ : ℝ → ℝ → ℝ} {t : ℝ}
    (hh_pos : ∀ x ∈ Icc (0 : ℝ) ℓ, 0 < h x t)
    (hstep : ∀ τ > 0, IsInterpolatedWeakSolution ℓ τ c' (hSeq τ) (εpSeq τ) (κpSeq τ) m t)
    (hh_lim : ∀ x ∈ Icc (0 : ℝ) ℓ,
      Tendsto (fun τ ↦ piecewiseTimeField (hSeq τ) τ x t) (𝓝[>] 0) (𝓝 (h x t)))
    (hdt_lim : ∀ x ∈ Icc (0 : ℝ) ℓ,
      Tendsto (fun τ ↦ (piecewiseTimeField (hSeq τ) τ x t -
        piecewiseTimeField (hSeq τ) τ x (t - τ)) / τ) (𝓝[>] 0) (𝓝 (deriv (fun s ↦ h x s) t)))
    (hεp_lim : ∀ x ∈ Icc (0 : ℝ) ℓ,
      Tendsto (fun τ ↦ piecewiseTimeField (εpSeq τ) τ x t) (𝓝[>] 0) (𝓝 (εp x t)))
    (hκp_lim : ∀ x ∈ Icc (0 : ℝ) ℓ,
      Tendsto (fun τ ↦ piecewiseTimeField (κpSeq τ) τ x t) (𝓝[>] 0) (𝓝 (κp x t)))
    (hφ_lim : ∀ x ∈ Icc (0 : ℝ) ℓ,
      Tendsto (fun τ ↦ piecewiseTimeField (φSeq τ) τ x t) (𝓝[>] 0) (𝓝 (φ x t)))
    (hφ_adm : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      (fun x ↦ piecewiseTimeField (φSeq τ) τ x t) ∈
        AdmissibleVariation ℓ (hSeq τ (timeStepIndex τ t)) (hSeq τ (timeStepIndex τ t - 1)))
    {B : ℝ → ℝ} (hB_int : IntervalIntegrable B volume 0 ℓ)
    (hprod_meas : ∀ τ > 0, AEStronglyMeasurable
      (fun x ↦ (c' (piecewiseTimeField (hSeq τ) τ x t)
          (piecewiseTimeField (εpSeq τ) τ x t)
          (piecewiseTimeField (κpSeq τ) τ x t) +
        (piecewiseTimeField (hSeq τ) τ x t -
          piecewiseTimeField (hSeq τ) τ x (t - τ)) / τ) *
        piecewiseTimeField (φSeq τ) τ x t)
      (volume.restrict (uIoc 0 ℓ)))
    (hprod_dom : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂volume, x ∈ uIoc 0 ℓ →
      ‖(c' (piecewiseTimeField (hSeq τ) τ x t)
          (piecewiseTimeField (εpSeq τ) τ x t)
          (piecewiseTimeField (κpSeq τ) τ x t) +
        (piecewiseTimeField (hSeq τ) τ x t -
          piecewiseTimeField (hSeq τ) τ x (t - τ)) / τ) *
        piecewiseTimeField (φSeq τ) τ x t‖ ≤ B x) :
    (∫ x in (0 : ℝ)..ℓ,
      (c' (h x t) (εp x t) (κp x t) + deriv (fun s ↦ h x s) t) * φ x t) = 0 := by
  let G : ℝ → ℝ → ℝ := fun τ x ↦
    if 0 < τ then
      (c' (piecewiseTimeField (hSeq τ) τ x t)
          (piecewiseTimeField (εpSeq τ) τ x t)
          (piecewiseTimeField (κpSeq τ) τ x t) +
        (piecewiseTimeField (hSeq τ) τ x t -
          piecewiseTimeField (hSeq τ) τ x (t - τ)) / τ) *
        piecewiseTimeField (φSeq τ) τ x t
    else 0
  have hG_meas : ∀ τ : ℝ, AEStronglyMeasurable (G τ) (volume.restrict (uIoc 0 ℓ)) := by
    intro τ
    by_cases hτ : 0 < τ
    · refine (hprod_meas τ hτ).congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp [G, hτ]
    · refine (aestronglyMeasurable_const (b := (0 : ℝ))).congr
        (Filter.Eventually.of_forall fun x ↦ ?_)
      simp [G, hτ]
  have hG_dom : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂volume, x ∈ uIoc 0 ℓ → ‖G τ x‖ ≤ B x := by
    filter_upwards [self_mem_nhdsWithin, hprod_dom] with τ hτ hdom
    have hτ_pos : 0 < τ := mem_Ioi.mp hτ
    filter_upwards [hdom] with x hx_dom hx_mem
    simpa [G, hτ_pos] using hx_dom hx_mem
  have hG_lim : Tendsto (fun τ ↦ ∫ x in (0 : ℝ)..ℓ, G τ x) (𝓝[>] 0)
      (𝓝 (∫ x in (0 : ℝ)..ℓ,
        (c' (h x t) (εp x t) (κp x t) + deriv (fun s ↦ h x s) t) * φ x t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence B
      (Filter.Eventually.of_forall hG_meas) hG_dom hB_int
      (Filter.Eventually.of_forall fun x hx ↦ ?_)
    rw [uIoc_of_le hℓ] at hx
    have hxIcc : x ∈ Icc (0 : ℝ) ℓ := Ioc_subset_Icc_self hx
    have htriple : Tendsto
        (fun τ ↦ (piecewiseTimeField (hSeq τ) τ x t,
          (piecewiseTimeField (εpSeq τ) τ x t, piecewiseTimeField (κpSeq τ) τ x t)))
        (𝓝[>] 0) (𝓝 (h x t, (εp x t, κp x t))) :=
      (hh_lim x hxIcc).prodMk_nhds ((hεp_lim x hxIcc).prodMk_nhds (hκp_lim x hxIcc))
    have hc'_at : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ c' p.1 p.2.1 p.2.2)
        (h x t, (εp x t, κp x t)) :=
      hc'_cont.continuousAt ((isOpen_lt continuous_const continuous_fst).mem_nhds (hh_pos x hxIcc))
    have hc'_lim := hc'_at.tendsto.comp htriple
    refine (((hc'_lim.add (hdt_lim x hxIcc)).mul (hφ_lim x hxIcc))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    simp [G, mem_Ioi.mp hτ]
  have hG_zero : Tendsto (fun τ ↦ ∫ x in (0 : ℝ)..ℓ, G τ x) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hφ_adm] with τ hτ hadm
    have hτ_pos : 0 < τ := mem_Ioi.mp hτ
    have hfun : G τ = fun x ↦
        (c' (piecewiseTimeField (hSeq τ) τ x t)
            (piecewiseTimeField (εpSeq τ) τ x t)
            (piecewiseTimeField (κpSeq τ) τ x t) +
          (piecewiseTimeField (hSeq τ) τ x t -
            piecewiseTimeField (hSeq τ) τ x (t - τ)) / τ) *
          piecewiseTimeField (φSeq τ) τ x t := by
      ext x
      simp [G, hτ_pos]
    rw [hfun]
    exact ((hstep τ hτ_pos).2.2.1 (φSeq τ) hadm).symm
  exact tendsto_nhds_unique hG_lim hG_zero

private lemma integral_subinterval_le_of_nonneg {a b ℓ : ℝ} {f : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ ℓ)
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) ℓ))
    (hf_nonneg : ∀ x ∈ Icc (0 : ℝ) ℓ, 0 ≤ f x) :
    (∫ x in a..b, f x) ≤ ∫ x in (0 : ℝ)..ℓ, f x := by
  have hint0a : IntervalIntegrable f volume 0 a :=
    (hf_cont.mono (Icc_subset_Icc_right (le_trans hab hb))).intervalIntegrable_of_Icc ha
  have hintab : IntervalIntegrable f volume a b :=
    (hf_cont.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have hintbℓ : IntervalIntegrable f volume b ℓ :=
    (hf_cont.mono (Icc_subset_Icc_left (le_trans ha hab))).intervalIntegrable_of_Icc hb
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint0a hintab
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint0a.trans hintab) hintbℓ
  have hnonneg1 : 0 ≤ ∫ x in (0 : ℝ)..a, f x :=
    intervalIntegral.integral_nonneg ha fun x hx ↦
      hf_nonneg x ⟨hx.1, le_trans hx.2 (le_trans hab hb)⟩
  have hnonneg2 : 0 ≤ ∫ x in b..ℓ, f x :=
    intervalIntegral.integral_nonneg hb fun x hx ↦
      hf_nonneg x ⟨le_trans (le_trans ha hab) hx.1, hx.2⟩
  linarith

private lemma intervalIntegrable_of_tendsto_nhdsWithin_pos {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {F : ℝ → ℝ → ℝ} {f B : ℝ → ℝ}
    (hF_meas : ∀ τ > 0, AEStronglyMeasurable (F τ) (volume.restrict (Ioc 0 ℓ)))
    (hF_lim : ∀ x ∈ Icc (0 : ℝ) ℓ, Tendsto (fun τ ↦ F τ x) (𝓝[>] 0) (𝓝 (f x)))
    (hB_int : IntervalIntegrable B volume 0 ℓ)
    (hF_dom : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂volume, x ∈ uIoc 0 ℓ → ‖F τ x‖ ≤ B x) :
    IntervalIntegrable f volume 0 ℓ := by
  let τSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hτ_pos : ∀ n : ℕ, 0 < τSeq n := fun n ↦ by positivity
  have hτ_lim : Tendsto τSeq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Filter.Eventually.of_forall hτ_pos⟩
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioc 0 ℓ)) := by
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop) (f := fun n x ↦ F (τSeq n) x)
      (fun n ↦ hF_meas (τSeq n) (hτ_pos n)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (hF_lim x (Ioc_subset_Icc_self hx)).comp hτ_lim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hτ_lim.eventually hF_dom)
  have hae_all : ∀ᵐ x ∂volume, ∀ n ≥ N, x ∈ uIoc 0 ℓ → ‖F (τSeq n) x‖ ≤ B x := by
    refine ae_all_iff.mpr fun n ↦ ?_
    by_cases hn : N ≤ n
    · exact (hN n hn).mono fun _ hx _ hmem ↦ hx hmem
    · exact Filter.Eventually.of_forall fun _ hbad ↦ (hn hbad).elim
  refine ⟨hB_int.1.mono' hf_meas ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae hae_all, ae_restrict_mem measurableSet_Ioc] with x hbound hx
    have hx_u : x ∈ uIoc 0 ℓ := by rwa [uIoc_of_le hℓ]
    exact le_of_tendsto (((hF_lim x (Ioc_subset_Icc_self hx)).comp hτ_lim).norm)
      (eventually_atTop.mpr ⟨N, fun n hn ↦ hbound n hn hx_u⟩)
  · rw [Ioc_eq_empty (not_lt.mpr hℓ)]
    exact integrableOn_empty

/-- Full limit passage `\label{prob_i_wf2}` $\implies$ `\label{prob_i_wf3}` from the interpolated
discrete weak formulation to `IsContinuousGradientFlowWeakSolution` as $\tau \to 0^+$ under
pointwise convergence and integrable domination, with $c'$ continuous on the positive-height domain
$\{p \mid 0 < p_1\}$ and $s \mapsto h(x, s)$ differentiable at $t$, constructing the discrete
zero-mean contact-set test variations internally from each $\psi \in
\mathrm{ContinuousTimeSliceVariation}\ \ell\ h\ t$. -/
theorem tendsto_continuousWeakForm {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {c' : ℝ → ℝ → ℝ → ℝ}
    (hc'_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ c' p.1 p.2.1 p.2.2) {p | 0 < p.1})
    {hSeq εpSeq κpSeq : ℝ → ℤ → ℝ → ℝ} {m : ℝ → ℝ} (hm_cont : Continuous m)
    {h εp κp : ℝ → ℝ → ℝ} {t : ℝ}
    (hh_pos : ∀ x ∈ Icc (0 : ℝ) ℓ, 0 < h x t)
    (hh_diff : ∀ x ∈ Icc (0 : ℝ) ℓ, DifferentiableAt ℝ (fun s ↦ h x s) t)
    (hstep : ∀ τ > 0, IsInterpolatedWeakSolution ℓ τ c' (hSeq τ) (εpSeq τ) (κpSeq τ) m t)
    (hh_cont : ∀ τ > 0, ∀ i : ℤ, ContinuousOn (hSeq τ i) (Icc (0 : ℝ) ℓ))
    (hh_lim : ∀ x ∈ Icc (0 : ℝ) ℓ,
      Tendsto (fun τ ↦ piecewiseTimeField (hSeq τ) τ x t) (𝓝[>] 0) (𝓝 (h x t)))
    (hdt_lim : ∀ x ∈ Icc (0 : ℝ) ℓ,
      Tendsto (fun τ ↦ (piecewiseTimeField (hSeq τ) τ x t -
        piecewiseTimeField (hSeq τ) τ x (t - τ)) / τ) (𝓝[>] 0) (𝓝 (deriv (fun s ↦ h x s) t)))
    (hεp_lim : ∀ x ∈ Icc (0 : ℝ) ℓ,
      Tendsto (fun τ ↦ piecewiseTimeField (εpSeq τ) τ x t) (𝓝[>] 0) (𝓝 (εp x t)))
    (hκp_lim : ∀ x ∈ Icc (0 : ℝ) ℓ,
      Tendsto (fun τ ↦ piecewiseTimeField (κpSeq τ) τ x t) (𝓝[>] 0) (𝓝 (κp x t)))
    {Bh Bv : ℝ → ℝ} (hBh_int : IntervalIntegrable Bh volume 0 ℓ)
    (hBv_int : IntervalIntegrable Bv volume 0 ℓ)
    (hh_dom : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂volume, x ∈ uIoc 0 ℓ →
      ‖piecewiseTimeField (hSeq τ) τ x t‖ ≤ Bh x)
    (hv_dom : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂volume, x ∈ uIoc 0 ℓ →
      ‖c' (piecewiseTimeField (hSeq τ) τ x t)
          (piecewiseTimeField (εpSeq τ) τ x t)
          (piecewiseTimeField (κpSeq τ) τ x t) +
        (piecewiseTimeField (hSeq τ) τ x t -
          piecewiseTimeField (hSeq τ) τ x (t - τ)) / τ‖ ≤ Bv x) :
    IsContinuousGradientFlowWeakSolution ℓ c' h εp κp m t := by
  have hdt_nonneg : ∀ x ∈ Icc (0 : ℝ) ℓ, 0 ≤ deriv (fun s ↦ h x s) t := by
    intro x hx
    exact ge_of_tendsto (hdt_lim x hx)
      (eventually_nhdsWithin_of_forall fun τ hτ ↦ (hstep τ (mem_Ioi.mp hτ)).2.2.2.2 x hx)
  have hh_int : IntervalIntegrable (fun x ↦ h x t) volume 0 ℓ :=
    intervalIntegrable_of_tendsto_nhdsWithin_pos hℓ
      (fun τ hτ ↦ (hstep τ hτ).1.1.aestronglyMeasurable) hh_lim hBh_int hh_dom
  have hv_int : IntervalIntegrable
      (fun x ↦ c' (h x t) (εp x t) (κp x t) + deriv (fun s ↦ h x s) t) volume 0 ℓ := by
    refine intervalIntegrable_of_tendsto_nhdsWithin_pos hℓ
      (fun τ hτ ↦ (hstep τ hτ).2.1.1.aestronglyMeasurable) (fun x hx ↦ ?_) hBv_int hv_dom
    have htriple := (hh_lim x hx).prodMk_nhds ((hεp_lim x hx).prodMk_nhds (hκp_lim x hx))
    have hc'_at : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ c' p.1 p.2.1 p.2.2)
        (h x t, (εp x t, κp x t)) :=
      hc'_cont.continuousAt ((isOpen_lt continuous_const continuous_fst).mem_nhds (hh_pos x hx))
    exact (hc'_at.tendsto.comp htriple).add (hdt_lim x hx)
  refine ⟨hh_diff, hh_int, hv_int, ?_, ?_, hdt_nonneg⟩
  · intro ψ hψ
    rcases eq_or_lt_of_le hℓ with rfl | hℓ_pos
    · simp
    by_cases hψ_all_zero : ∀ x ∈ Icc (0 : ℝ) ℓ, ψ x = 0
    · have hcongr : (∫ x in (0 : ℝ)..ℓ,
          (c' (h x t) (εp x t) (κp x t) + deriv (fun s ↦ h x s) t) * ψ x) =
          ∫ _ in (0 : ℝ)..ℓ, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le hℓ] at hx
        rw [hψ_all_zero x hx, mul_zero]
      rw [hcongr, intervalIntegral.integral_zero]
    push Not at hψ_all_zero
    rcases hψ_all_zero with ⟨x₀, hx₀, hψ₀⟩
    rcases hψ with ⟨hψ_cont, hψ_zero, hψ_vanish⟩
    obtain ⟨Mψ, hMψ_pos, hMψ⟩ : ∃ Mψ > 0, ∀ x ∈ Icc (0 : ℝ) ℓ, |ψ x| ≤ Mψ := by
      obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_cont
      refine ⟨max M₀ 1, by positivity, fun x hx ↦ ?_⟩
      simpa [Real.norm_eq_abs] using le_trans (hM₀ x hx) (le_max_left M₀ 1)
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousWithinAt_iff.mp (hψ_cont x₀ hx₀) (|ψ x₀| / 2) (half_pos (abs_pos.mpr hψ₀))
    set a : ℝ := max 0 (x₀ - δ / 2)
    set b : ℝ := min ℓ (x₀ + δ / 2)
    have ha0 : 0 ≤ a := le_max_left 0 _
    have hbℓ : b ≤ ℓ := min_le_left ℓ _
    have hab : a < b := by
      simp only [a, b, max_lt_iff, lt_min_iff]
      exact ⟨⟨hℓ_pos, by linarith [hx₀.1, hx₀.2]⟩,
        ⟨by linarith [hx₀.1, hx₀.2], by linarith⟩⟩
    have hψ_ne_on_ab : ∀ x ∈ Icc a b, ψ x ≠ 0 := by
      intro x hx hy0
      have hxIcc : x ∈ Icc (0 : ℝ) ℓ := ⟨le_trans ha0 hx.1, le_trans hx.2 hbℓ⟩
      have hdist_x : dist x x₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : x₀ - δ / 2 ≤ x := le_trans (le_max_right 0 _) hx.1
        have h2 : x ≤ x₀ + δ / 2 := le_trans hx.2 (min_le_right ℓ _)
        constructor <;> linarith
      have hd := hδ hxIcc hdist_x
      rw [Real.dist_eq, hy0, zero_sub, abs_neg] at hd
      linarith [abs_pos.mpr hψ₀]
    set q : ℝ → ℝ → ℝ := fun τ x ↦
      (piecewiseTimeField (hSeq τ) τ x t - piecewiseTimeField (hSeq τ) τ x (t - τ)) / τ
    set w : ℝ → ℝ → ℝ := fun τ x ↦ if 0 < τ then q τ x / (q τ x + τ) else 0
    have hq_nonneg : ∀ {τ : ℝ}, 0 < τ → ∀ x ∈ Icc (0 : ℝ) ℓ, 0 ≤ q τ x :=
      fun hτ x hx ↦ (hstep _ hτ).2.2.2.2 x hx
    have hq_cont : ∀ {τ : ℝ}, 0 < τ → ContinuousOn (q τ) (Icc (0 : ℝ) ℓ) := by
      intro τ hτ
      have heq : q τ = fun x ↦
          (hSeq τ (timeStepIndex τ t) x - hSeq τ (timeStepIndex τ t - 1) x) / τ := by
        ext x
        simp [q, piecewiseTimeField, timeStepIndex_sub_tau_eq hτ t]
      rw [heq]
      exact ((hh_cont τ hτ (timeStepIndex τ t)).sub
        (hh_cont τ hτ (timeStepIndex τ t - 1))).div_const τ
    have hw_cont : ∀ {τ : ℝ}, 0 < τ → ContinuousOn (w τ) (Icc (0 : ℝ) ℓ) := by
      intro τ hτ
      have heq : w τ = fun x ↦ q τ x / (q τ x + τ) := by ext x; simp [w, hτ]
      rw [heq]
      refine (hq_cont hτ).div ((hq_cont hτ).add continuousOn_const) fun x hx ↦ ?_
      linarith [hq_nonneg hτ x hx]
    have hw_bounds : ∀ {τ : ℝ}, 0 < τ → ∀ x ∈ Icc (0 : ℝ) ℓ, 0 ≤ w τ x ∧ w τ x ≤ 1 := by
      intro τ hτ x hx
      have hqx := hq_nonneg hτ x hx
      simp only [w, hτ, ↓reduceIte]
      exact ⟨div_nonneg hqx (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    have hw_lim_of_pos : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) ℓ → 0 < deriv (fun s ↦ h x s) t →
        Tendsto (fun τ ↦ w τ x) (𝓝[>] 0) (𝓝 1) := by
      intro x hx hpos
      have hnum : Tendsto (fun τ ↦ q τ x) (𝓝[>] 0) (𝓝 (deriv (fun s ↦ h x s) t)) := hdt_lim x hx
      have hden : Tendsto (fun τ ↦ q τ x + τ) (𝓝[>] 0) (𝓝 (deriv (fun s ↦ h x s) t)) := by
        have h0 : Tendsto (fun τ : ℝ ↦ τ) (𝓝[>] 0) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using hnum.add h0
      have hdiv : Tendsto (fun τ ↦ q τ x / (q τ x + τ)) (𝓝[>] 0) (𝓝 1) := by
        rw [← div_self hpos.ne']
        exact hnum.div hden hpos.ne'
      refine hdiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      simp [w, mem_Ioi.mp hτ]
    have hwψ_lim : ∀ x ∈ Icc (0 : ℝ) ℓ,
        Tendsto (fun τ ↦ w τ x * ψ x) (𝓝[>] 0) (𝓝 (ψ x)) := by
      intro x hx
      by_cases hψx : ψ x = 0
      · simp [hψx]
      · have hne : deriv (fun s ↦ h x s) t ≠ 0 := fun h0 ↦ hψx (hψ_vanish x hx h0)
        have hpos : 0 < deriv (fun s ↦ h x s) t :=
          lt_of_le_of_ne (hdt_nonneg x hx) hne.symm
        simpa using (hw_lim_of_pos hx hpos).mul_const (ψ x)
    set W : ℝ → ℝ := fun τ ↦ ∫ x in (0 : ℝ)..ℓ, w τ x
    set Iψ : ℝ → ℝ := fun τ ↦ ∫ x in (0 : ℝ)..ℓ, w τ x * ψ x
    have hW_ab_lim : Tendsto (fun τ ↦ ∫ x in a..b, w τ x) (𝓝[>] 0) (𝓝 (b - a)) := by
      have hmeas : ∀ τ : ℝ, AEStronglyMeasurable (w τ) (volume.restrict (uIoc a b)) := by
        intro τ
        by_cases hτ : 0 < τ
        · rw [uIoc_of_le (le_of_lt hab)]
          exact ((hw_cont hτ).mono (Icc_subset_Icc ha0 hbℓ)
            |>.intervalIntegrable_of_Icc (le_of_lt hab)).1.aestronglyMeasurable
        · refine (aestronglyMeasurable_const (b := (0 : ℝ))).congr
            (Filter.Eventually.of_forall fun x ↦ ?_)
          simp [w, hτ]
      have hdom : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂volume, x ∈ uIoc a b → ‖w τ x‖ ≤ (1 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with τ hτ
        refine Filter.Eventually.of_forall fun x hx ↦ ?_
        rw [uIoc_of_le (le_of_lt hab)] at hx
        have hxIcc : x ∈ Icc (0 : ℝ) ℓ :=
          ⟨le_trans ha0 (le_of_lt hx.1), le_trans hx.2 hbℓ⟩
        have hbnd := hw_bounds (mem_Ioi.mp hτ) x hxIcc
        rw [Real.norm_eq_abs, abs_of_nonneg hbnd.1]
        exact hbnd.2
      have hlim_const : (∫ _ in a..b, (1 : ℝ)) = b - a := by simp
      rw [← hlim_const]
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (Filter.Eventually.of_forall hmeas) hdom intervalIntegrable_const
        (Filter.Eventually.of_forall fun x hx ↦ ?_)
      rw [uIoc_of_le (le_of_lt hab)] at hx
      have hxab : x ∈ Icc a b := Ioc_subset_Icc_self hx
      have hxIcc : x ∈ Icc (0 : ℝ) ℓ := ⟨le_trans ha0 hxab.1, le_trans hxab.2 hbℓ⟩
      have hne : deriv (fun s ↦ h x s) t ≠ 0 :=
        fun h0 ↦ hψ_ne_on_ab x hxab (hψ_vanish x hxIcc h0)
      exact hw_lim_of_pos hxIcc (lt_of_le_of_ne (hdt_nonneg x hxIcc) hne.symm)
    have hW_ev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), (b - a) / 2 < W τ := by
      have hgt : ∀ᶠ τ in 𝓝[>] (0 : ℝ), (b - a) / 2 < ∫ x in a..b, w τ x :=
        hW_ab_lim.eventually (Ioi_mem_nhds (by linarith))
      filter_upwards [self_mem_nhdsWithin, hgt] with τ hτ hlt
      have hτ_pos : 0 < τ := mem_Ioi.mp hτ
      exact lt_of_lt_of_le hlt
        (integral_subinterval_le_of_nonneg ha0 (le_of_lt hab) hbℓ (hw_cont hτ_pos)
          (fun x hx ↦ (hw_bounds hτ_pos x hx).1))
    have hIψ_lim : Tendsto Iψ (𝓝[>] 0) (𝓝 0) := by
      have hmeas : ∀ τ : ℝ,
          AEStronglyMeasurable (fun x ↦ w τ x * ψ x) (volume.restrict (uIoc 0 ℓ)) := by
        intro τ
        by_cases hτ : 0 < τ
        · rw [uIoc_of_le hℓ]
          exact (((hw_cont hτ).mul hψ_cont).intervalIntegrable_of_Icc hℓ).1.aestronglyMeasurable
        · refine (aestronglyMeasurable_const (b := (0 : ℝ))).congr
            (Filter.Eventually.of_forall fun x ↦ ?_)
          simp [w, hτ]
      have hdom : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
          ∀ᵐ x ∂volume, x ∈ uIoc 0 ℓ → ‖w τ x * ψ x‖ ≤ Mψ := by
        filter_upwards [self_mem_nhdsWithin] with τ hτ
        refine Filter.Eventually.of_forall fun x hx ↦ ?_
        rw [uIoc_of_le hℓ] at hx
        have hxIcc : x ∈ Icc (0 : ℝ) ℓ := Ioc_subset_Icc_self hx
        have hbnd := hw_bounds (mem_Ioi.mp hτ) x hxIcc
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hbnd.1]
        calc w τ x * |ψ x| ≤ 1 * Mψ :=
              mul_le_mul hbnd.2 (hMψ x hxIcc) (abs_nonneg _) zero_le_one
          _ = Mψ := one_mul Mψ
      have hlim : Tendsto Iψ (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..ℓ, ψ x)) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Mψ)
          (Filter.Eventually.of_forall hmeas) hdom intervalIntegrable_const
          (Filter.Eventually.of_forall fun x hx ↦ ?_)
        rw [uIoc_of_le hℓ] at hx
        exact hwψ_lim x (Ioc_subset_Icc_self hx)
      rwa [hψ_zero] at hlim
    set cCoeff : ℝ → ℝ := fun τ ↦ Iψ τ / W τ
    have hc_lim : Tendsto cCoeff (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hupper : Tendsto (fun τ ↦ |Iψ τ| / ((b - a) / 2)) (𝓝[>] 0) (𝓝 0) := by
        simpa using hIψ_lim.abs.div_const ((b - a) / 2)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [hW_ev] with τ hWτ
      have hba2 : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_trans hba2 hWτ)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hba2 (le_of_lt hWτ)
    have hc_le1 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), |cCoeff τ| ≤ 1 := by
      filter_upwards [hc_lim.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with τ hτ
      have hlt : dist (cCoeff τ) 0 < 1 := hτ
      rw [Real.dist_eq, sub_zero] at hlt
      exact le_of_lt hlt
    let φLift : ℝ → ℝ → ℝ := fun τ x ↦
      if 0 < τ ∧ (b - a) / 2 < W τ ∧ |cCoeff τ| ≤ 1 then
        w τ x * ψ x - cCoeff τ * w τ x
      else 0
    let φSeq : ℝ → ℤ → ℝ → ℝ := fun τ _ ↦ φLift τ
    have hP_ev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ ∧ (b - a) / 2 < W τ ∧ |cCoeff τ| ≤ 1 := by
      filter_upwards [self_mem_nhdsWithin, hW_ev, hc_le1] with τ hτ hWτ hcτ
      exact ⟨mem_Ioi.mp hτ, hWτ, hcτ⟩
    have hφ_adm : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
        (fun x ↦ piecewiseTimeField (φSeq τ) τ x t) ∈
          AdmissibleVariation ℓ (hSeq τ (timeStepIndex τ t))
            (hSeq τ (timeStepIndex τ t - 1)) := by
      filter_upwards [hP_ev] with τ hP
      rcases hP with ⟨hτ_pos, hWτ, hcτ⟩
      have hfun : (fun x ↦ piecewiseTimeField (φSeq τ) τ x t) =
          fun x ↦ w τ x * ψ x - cCoeff τ * w τ x := by
        ext x
        simp [φSeq, φLift, piecewiseTimeField, hτ_pos, hWτ, hcτ]
      rw [hfun]
      have hw_int : IntervalIntegrable (w τ) volume 0 ℓ :=
        (hw_cont hτ_pos).intervalIntegrable_of_Icc hℓ
      have hwψ_int : IntervalIntegrable (fun x ↦ w τ x * ψ x) volume 0 ℓ :=
        ((hw_cont hτ_pos).mul hψ_cont).intervalIntegrable_of_Icc hℓ
      have hW_pos : 0 < W τ := lt_trans (half_pos (sub_pos.mpr hab)) hWτ
      refine ⟨(hw_cont hτ_pos).mul hψ_cont |>.sub (continuousOn_const.mul (hw_cont hτ_pos)),
        ?_, ?_⟩
      · rw [intervalIntegral.integral_sub hwψ_int (hw_int.const_mul (cCoeff τ)),
          intervalIntegral.integral_const_mul]
        change Iψ τ - (Iψ τ / W τ) * W τ = 0
        rw [div_mul_cancel₀ _ hW_pos.ne', sub_self]
      · intro x _ heq_h
        have hq0 : q τ x = 0 := by
          simp [q, piecewiseTimeField, timeStepIndex_sub_tau_eq hτ_pos t, heq_h]
        have hw0 : w τ x = 0 := by simp [w, hτ_pos, hq0]
        simp [hw0]
    have hφ_lim : ∀ x ∈ Icc (0 : ℝ) ℓ,
        Tendsto (fun τ ↦ piecewiseTimeField (φSeq τ) τ x t) (𝓝[>] 0) (𝓝 (ψ x)) := by
      intro x hx
      have hc_abs : Tendsto (fun τ ↦ |cCoeff τ|) (𝓝[>] 0) (𝓝 0) := by
        simpa using hc_lim.abs
      have hcw_lim : Tendsto (fun τ ↦ cCoeff τ * w τ x) (𝓝[>] 0) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc_abs
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        filter_upwards [self_mem_nhdsWithin] with τ hτ
        have hbnd := hw_bounds (mem_Ioi.mp hτ) x hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hbnd.1]
        calc |cCoeff τ| * w τ x ≤ |cCoeff τ| * 1 :=
              mul_le_mul_of_nonneg_left hbnd.2 (abs_nonneg _)
          _ = |cCoeff τ| := mul_one _
      have hdiff_lim : Tendsto (fun τ ↦ w τ x * ψ x - cCoeff τ * w τ x) (𝓝[>] 0) (𝓝 (ψ x)) := by
        simpa using (hwψ_lim x hx).sub hcw_lim
      refine hdiff_lim.congr' ?_
      filter_upwards [hP_ev] with τ hP
      rcases hP with ⟨hτ_pos, hWτ, hcτ⟩
      simp [φSeq, φLift, piecewiseTimeField, hτ_pos, hWτ, hcτ]
    have hprod_meas : ∀ τ > 0, AEStronglyMeasurable
        (fun x ↦ (c' (piecewiseTimeField (hSeq τ) τ x t)
            (piecewiseTimeField (εpSeq τ) τ x t)
            (piecewiseTimeField (κpSeq τ) τ x t) +
          (piecewiseTimeField (hSeq τ) τ x t -
            piecewiseTimeField (hSeq τ) τ x (t - τ)) / τ) *
          piecewiseTimeField (φSeq τ) τ x t)
        (volume.restrict (uIoc 0 ℓ)) := by
      intro τ hτ
      have hv_m : AEStronglyMeasurable
          (fun x ↦ c' (piecewiseTimeField (hSeq τ) τ x t)
              (piecewiseTimeField (εpSeq τ) τ x t)
              (piecewiseTimeField (κpSeq τ) τ x t) +
            (piecewiseTimeField (hSeq τ) τ x t -
              piecewiseTimeField (hSeq τ) τ x (t - τ)) / τ)
          (volume.restrict (uIoc 0 ℓ)) := by
        rw [uIoc_of_le hℓ]
        exact (hstep τ hτ).2.1.1.aestronglyMeasurable
      have hφ_m : AEStronglyMeasurable
          (fun x ↦ piecewiseTimeField (φSeq τ) τ x t) (volume.restrict (uIoc 0 ℓ)) := by
        by_cases hcond : (b - a) / 2 < W τ ∧ |cCoeff τ| ≤ 1
        · have heq : (fun x ↦ piecewiseTimeField (φSeq τ) τ x t) =
              fun x ↦ w τ x * ψ x - cCoeff τ * w τ x := by
            ext x
            simp [φSeq, φLift, piecewiseTimeField, hτ, hcond.1, hcond.2]
          rw [heq, uIoc_of_le hℓ]
          have hc_diff : ContinuousOn (fun x ↦ w τ x * ψ x - cCoeff τ * w τ x) (Icc 0 ℓ) :=
            (hw_cont hτ).mul hψ_cont |>.sub (continuousOn_const.mul (hw_cont hτ))
          exact (hc_diff.intervalIntegrable_of_Icc hℓ).1.aestronglyMeasurable
        · refine (aestronglyMeasurable_const (b := (0 : ℝ))).congr
            (Filter.Eventually.of_forall fun x ↦ ?_)
          by_cases h1 : (b - a) / 2 < W τ
          · have h2 : ¬ |cCoeff τ| ≤ 1 := fun h2 ↦ hcond ⟨h1, h2⟩
            simp [φSeq, φLift, piecewiseTimeField, hτ, h1, h2]
          · simp [φSeq, φLift, piecewiseTimeField, hτ, h1]
      exact hv_m.mul hφ_m
    have hprod_dom : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂volume, x ∈ uIoc 0 ℓ →
        ‖(c' (piecewiseTimeField (hSeq τ) τ x t)
            (piecewiseTimeField (εpSeq τ) τ x t)
            (piecewiseTimeField (κpSeq τ) τ x t) +
          (piecewiseTimeField (hSeq τ) τ x t -
            piecewiseTimeField (hSeq τ) τ x (t - τ)) / τ) *
          piecewiseTimeField (φSeq τ) τ x t‖ ≤ |Bv x| * (Mψ + 1) := by
      filter_upwards [hP_ev, hv_dom] with τ hP hdom
      rcases hP with ⟨hτ_pos, hWτ, hcτ⟩
      filter_upwards [hdom] with x hx_dom hx_mem
      rw [uIoc_of_le hℓ] at hx_mem
      have hxIcc : x ∈ Icc (0 : ℝ) ℓ := Ioc_subset_Icc_self hx_mem
      have hbnd := hw_bounds hτ_pos x hxIcc
      have hφ_le : ‖piecewiseTimeField (φSeq τ) τ x t‖ ≤ Mψ + 1 := by
        simp only [φSeq, φLift, piecewiseTimeField, hτ_pos, hWτ, hcτ, and_self, ↓reduceIte,
          Real.norm_eq_abs]
        calc |w τ x * ψ x - cCoeff τ * w τ x|
            ≤ |w τ x * ψ x| + |cCoeff τ * w τ x| := abs_sub _ _
          _ = w τ x * |ψ x| + |cCoeff τ| * w τ x := by
              rw [abs_mul, abs_mul, abs_of_nonneg hbnd.1]
          _ ≤ 1 * Mψ + 1 * 1 :=
              add_le_add
                (mul_le_mul hbnd.2 (hMψ x hxIcc) (abs_nonneg _) zero_le_one)
                (mul_le_mul hcτ hbnd.2 hbnd.1 zero_le_one)
          _ = Mψ + 1 := by ring
      have hv_le : ‖c' (piecewiseTimeField (hSeq τ) τ x t)
            (piecewiseTimeField (εpSeq τ) τ x t)
            (piecewiseTimeField (κpSeq τ) τ x t) +
          (piecewiseTimeField (hSeq τ) τ x t -
            piecewiseTimeField (hSeq τ) τ x (t - τ)) / τ‖ ≤ |Bv x| := by
        have hx_u : x ∈ uIoc 0 ℓ := by rwa [uIoc_of_le hℓ]
        exact le_trans (hx_dom hx_u) (le_abs_self _)
      rw [norm_mul]
      exact mul_le_mul hv_le hφ_le (norm_nonneg _) (abs_nonneg _)
    exact tendsto_interpolatedWeakForm_single (φ := fun x _ ↦ ψ x) hℓ hc'_cont hh_pos hstep
      hh_lim hdt_lim hεp_lim hκp_lim hφ_lim hφ_adm (hBv_int.abs.mul_const (Mψ + 1))
      hprod_meas hprod_dom
  · let H : ℝ → ℝ → ℝ := fun τ x ↦
      if 0 < τ then piecewiseTimeField (hSeq τ) τ x t else 0
    have hH_meas : ∀ τ : ℝ, AEStronglyMeasurable (H τ) (volume.restrict (uIoc 0 ℓ)) := by
      intro τ
      by_cases hτ : 0 < τ
      · rw [uIoc_of_le hℓ]
        refine (hstep τ hτ).1.1.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun x ↦ ?_)
        simp [H, hτ]
      · refine (aestronglyMeasurable_const (b := (0 : ℝ))).congr
          (Filter.Eventually.of_forall fun x ↦ ?_)
        simp [H, hτ]
    have hH_dom : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂volume, x ∈ uIoc 0 ℓ → ‖H τ x‖ ≤ Bh x := by
      filter_upwards [self_mem_nhdsWithin, hh_dom] with τ hτ hdom
      have hτ_pos : 0 < τ := mem_Ioi.mp hτ
      filter_upwards [hdom] with x hx_dom hx_mem
      simpa [H, hτ_pos] using hx_dom hx_mem
    have hH_lim : Tendsto (fun τ ↦ ∫ x in (0 : ℝ)..ℓ, H τ x) (𝓝[>] 0)
        (𝓝 (∫ x in (0 : ℝ)..ℓ, h x t)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence Bh
        (Filter.Eventually.of_forall hH_meas) hH_dom hBh_int
        (Filter.Eventually.of_forall fun x hx ↦ ?_)
      rw [uIoc_of_le hℓ] at hx
      refine (hh_lim x (Ioc_subset_Icc_self hx)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      simp [H, mem_Ioi.mp hτ]
    have hH_mass : Tendsto (fun τ ↦ ∫ x in (0 : ℝ)..ℓ, H τ x) (𝓝[>] 0) (𝓝 (m t)) := by
      refine (tendsto_piecewiseTimeMass hm_cont t).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hτ_pos : 0 < τ := mem_Ioi.mp hτ
      have hfun : H τ = fun x ↦ piecewiseTimeField (hSeq τ) τ x t := by ext x; simp [H, hτ_pos]
      rw [hfun]
      exact ((hstep τ hτ_pos).2.2.2.1).symm
    exact tendsto_nhds_unique hH_lim hH_mass

/-- Concrete non-vacuity verification on the Section 4 constant-moment benchmark ($\ell = 20$,
$E = 10^5$, $h_0 = 3/10$, $M = 20$, $\varepsilon^p = 0$, $\kappa^p = 0$) with linear mass accretion
$m(s) = 6 + s$ at $t = 1$ using the genuine un-truncated baseline compliance derivative
$c'(y; \varepsilon^p, \kappa^p) = -36 M^2 / (E y^4)$: the discrete uniform-growth sequence
satisfies all hypotheses of `tendsto_continuousWeakForm`, yields
`IsContinuousGradientFlowWeakSolution`, and admits the non-zero variation $\psi(x) = x - 10$ in
`ContinuousTimeSliceVariation`. -/
theorem uniformGrowth_continuousWeakForm_nonvacuous :
    let ℓ : ℝ := 20
    let c' : ℝ → ℝ → ℝ → ℝ := fun y _ _ ↦ -36 * (20 : ℝ) ^ 2 / ((10 : ℝ) ^ 5 * y ^ 4)
    let m : ℝ → ℝ := fun s ↦ 6 + s
    let h : ℝ → ℝ → ℝ := fun _ s ↦ 3 / 10 + s / 20
    let z : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let ψ : ℝ → ℝ := fun x ↦ x - 10
    ψ ∈ ContinuousTimeSliceVariation ℓ h 1 ∧
      ψ 0 ≠ 0 ∧
      IsContinuousGradientFlowWeakSolution ℓ c' h z z m 1 := by
  dsimp only
  set ℓ : ℝ := 20
  set c' : ℝ → ℝ → ℝ → ℝ := fun y _ _ ↦ -36 * (20 : ℝ) ^ 2 / ((10 : ℝ) ^ 5 * y ^ 4)
  set m : ℝ → ℝ := fun s ↦ 6 + s
  set h : ℝ → ℝ → ℝ := fun _ s ↦ 3 / 10 + s / 20
  set z : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  set ψ : ℝ → ℝ := fun x ↦ x - 10
  have hhasDeriv_h : ∀ x : ℝ, HasDerivAt (fun s ↦ h x s) (1 / 20) 1 := fun _ ↦
    (((hasDerivAt_const (1 : ℝ) (3 / 10 : ℝ)).add
      ((hasDerivAt_id (1 : ℝ)).div_const 20)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hderiv_h : ∀ x : ℝ, deriv (fun s ↦ h x s) 1 = 1 / 20 := fun x ↦ (hhasDeriv_h x).deriv
  have hψ_mem : ψ ∈ ContinuousTimeSliceVariation ℓ h 1 := by
    refine ⟨(continuous_id.sub continuous_const).continuousOn, ?_, ?_⟩
    · have hderiv_q : ∀ x ∈ uIcc (0 : ℝ) 20,
          HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 - 10 * s) (x - 10) x := by
        intro x _
        have hp := ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
        have hl : HasDerivAt (fun s : ℝ ↦ 10 * s) 10 x := by
          simpa using (hasDerivAt_id x).const_mul 10
        exact hp.sub hl
      rw [show (∫ x in (0 : ℝ)..ℓ, ψ x) = ∫ x in (0 : ℝ)..20, (x - 10) from rfl,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_q
          ((continuous_id.sub continuous_const).intervalIntegrable 0 20)]
      norm_num
    · intro x _ h0
      rw [hderiv_h x] at h0
      norm_num at h0
  refine ⟨hψ_mem, by norm_num, ?_⟩
  let hSeq : ℝ → ℤ → ℝ → ℝ := fun τ i _ ↦ 3 / 10 + (i : ℝ) * τ / 20
  let zSeq : ℝ → ℤ → ℝ → ℝ := fun _ _ _ ↦ 0
  have hc'_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ c' p.1 p.2.1 p.2.2) {p | 0 < p.1} := by
    refine continuousOn_const.div (continuousOn_const.mul (continuousOn_fst.pow 4)) fun p hp ↦ ?_
    have hp0 : 0 < p.1 := hp
    positivity
  have hq_eq : ∀ {τ : ℝ}, 0 < τ → ∀ x : ℝ,
      (piecewiseTimeField (hSeq τ) τ x 1 - piecewiseTimeField (hSeq τ) τ x (1 - τ)) / τ =
        1 / 20 := by
    intro τ hτ x
    simp only [piecewiseTimeField, hSeq, timeStepIndex_sub_tau_eq hτ 1]
    push_cast
    field_simp [hτ.ne']
    ring
  have hstep : ∀ τ > 0, IsInterpolatedWeakSolution ℓ τ c' (hSeq τ) (zSeq τ) (zSeq τ) m 1 := by
    intro τ hτ
    refine ⟨intervalIntegrable_const, ?_, ?_, ?_, ?_⟩
    · have hconst : (fun x ↦ c' (piecewiseTimeField (hSeq τ) τ x 1)
            (piecewiseTimeField (zSeq τ) τ x 1) (piecewiseTimeField (zSeq τ) τ x 1) +
          (piecewiseTimeField (hSeq τ) τ x 1 - piecewiseTimeField (hSeq τ) τ x (1 - τ)) / τ) =
          fun _ ↦ c' (3 / 10 + (timeStepIndex τ 1 : ℝ) * τ / 20) 0 0 + 1 / 20 := by
        ext x
        rw [hq_eq hτ x]
        rfl
      rw [hconst]
      exact intervalIntegrable_const
    · intro φSeq hφ
      have hconst_int :
          (∫ x in (0 : ℝ)..ℓ,
            (c' (piecewiseTimeField (hSeq τ) τ x 1)
                (piecewiseTimeField (zSeq τ) τ x 1)
                (piecewiseTimeField (zSeq τ) τ x 1) +
              (piecewiseTimeField (hSeq τ) τ x 1 -
                piecewiseTimeField (hSeq τ) τ x (1 - τ)) / τ) *
              piecewiseTimeField φSeq τ x 1) =
          (c' (3 / 10 + (timeStepIndex τ 1 : ℝ) * τ / 20) 0 0 + 1 / 20) *
            ∫ x in (0 : ℝ)..ℓ, piecewiseTimeField φSeq τ x 1 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ ↦ by rw [hq_eq hτ x]; rfl
      rw [hconst_int, hφ.2.1, mul_zero]
    · simp only [piecewiseTimeField, piecewiseTimeMass, hSeq, m, ℓ,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    · intro x _
      rw [hq_eq hτ x]
      norm_num
  have hh_lim : ∀ x ∈ Icc (0 : ℝ) ℓ,
      Tendsto (fun τ ↦ piecewiseTimeField (hSeq τ) τ x 1) (𝓝[>] 0) (𝓝 (h x 1)) := by
    intro x _
    have hm_lim :=
      (tendsto_piecewiseTimeMass (m := m) (continuous_const.add continuous_id) 1).div_const 20
    have hm_eq : m 1 / 20 = h x 1 := by simp only [h, m]; ring
    rw [← hm_eq]
    exact hm_lim.congr fun τ ↦ by simp only [piecewiseTimeMass, piecewiseTimeField, hSeq, m]; ring
  have hdt_lim : ∀ x ∈ Icc (0 : ℝ) ℓ,
      Tendsto (fun τ ↦ (piecewiseTimeField (hSeq τ) τ x 1 -
        piecewiseTimeField (hSeq τ) τ x (1 - τ)) / τ) (𝓝[>] 0)
        (𝓝 (deriv (fun s ↦ h x s) 1)) := by
    intro x _
    rw [hderiv_h x]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (hq_eq (mem_Ioi.mp hτ) x).symm
  refine tendsto_continuousWeakForm (Bh := fun _ ↦ 1) (Bv := fun _ ↦ 200)
    (by norm_num : (0 : ℝ) ≤ ℓ) hc'_cont (continuous_const.add continuous_id)
    (fun _ _ ↦ by norm_num [h]) (fun x _ ↦ (hhasDeriv_h x).differentiableAt) hstep
    (fun _ _ _ ↦ continuousOn_const) hh_lim hdt_lim
    (fun _ _ ↦ tendsto_const_nhds) (fun _ _ ↦ tendsto_const_nhds)
    intervalIntegrable_const intervalIntegrable_const ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ_pos : 0 < τ := mem_Ioi.mp hτ
    have hb := timeStep_grid_bounds (t := 1) hτ_pos
    have hidx_nonneg : 0 ≤ (timeStepIndex τ 1 : ℝ) * τ := by
      have hfl : (0 : ℤ) ≤ ⌊1 / τ⌋ := Int.floor_nonneg.mpr (le_of_lt (one_div_pos.mpr hτ_pos))
      have hfl' : (0 : ℝ) ≤ (⌊1 / τ⌋ : ℝ) := by exact_mod_cast hfl
      exact mul_nonneg hfl' (le_of_lt hτ_pos)
    refine Filter.Eventually.of_forall fun x _ ↦ ?_
    simp only [piecewiseTimeField, hSeq, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith)]
    linarith [hb.2]
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ_pos : 0 < τ := mem_Ioi.mp hτ
    have hidx_nonneg : 0 ≤ (timeStepIndex τ 1 : ℝ) * τ := by
      have hfl : (0 : ℤ) ≤ ⌊1 / τ⌋ := Int.floor_nonneg.mpr (le_of_lt (one_div_pos.mpr hτ_pos))
      have hfl' : (0 : ℝ) ≤ (⌊1 / τ⌋ : ℝ) := by exact_mod_cast hfl
      exact mul_nonneg hfl' (le_of_lt hτ_pos)
    refine Filter.Eventually.of_forall fun x _ ↦ ?_
    rw [hq_eq hτ_pos x, Real.norm_eq_abs]
    set y := piecewiseTimeField (hSeq τ) τ x 1
    have hy_ge : (3 / 10 : ℝ) ≤ y := by
      dsimp only [y, piecewiseTimeField, hSeq]
      linarith
    have hpow_ge : (3 / 10 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy_ge 4
    have hc'_abs : |c' y 0 0| ≤ 36 * (20 : ℝ) ^ 2 / ((10 : ℝ) ^ 5 * (3 / 10 : ℝ) ^ 4) := by
      dsimp only [c']
      have hneg : -36 * (20 : ℝ) ^ 2 / ((10 : ℝ) ^ 5 * y ^ 4) =
          -(36 * (20 : ℝ) ^ 2 / ((10 : ℝ) ^ 5 * y ^ 4)) := by ring
      rw [hneg, abs_neg, abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (mul_le_mul_of_nonneg_left hpow_ge (by norm_num))
    have htri : |c' y 0 0 + 1 / 20| ≤ |c' y 0 0| + |1 / 20| := abs_add_le _ _
    linarith [show 36 * (20 : ℝ) ^ 2 / ((10 : ℝ) ^ 5 * (3 / 10 : ℝ) ^ 4) + |(1 / 20 : ℝ)| ≤ 200
      by norm_num]

end Papers.arxiv_2605_13602

end
