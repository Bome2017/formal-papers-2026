module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Ying, Yuxuan Wang, Bowen Yang, Peijie
   Zhou, Lei Zhang, "Beyond Continuity: Simulation-free Reconstruction of Discrete Branching
   Dynamics from Single-cell Snapshots", arXiv:2605.00545 (v1),
   https://arxiv.org/abs/2605.00545v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00545.TravellingDirac

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination

/-!
# Single-Dirac WFR/RUOT Variational Values, Cut-Locus Counterexample, and General RUOT ODEs

Formalizes the single-Dirac variational values $\mathrm{WFR\text{-}DD}_{\delta}^2$ and
$\mathrm{RUOT\text{-}DD}$, the above-cut-locus counterexample separating single-Dirac WFR from
two-spike static WFR, the semi-coupling Dirac-integral representation of static RUOT, and the
general RUOT travelling Dirac Euler–Lagrange ODE theory, polynomial $\Psi''$ characterization, and
cosine/hyperbolic-cosine mass solutions of `arXiv:2605.00545v1` (Appendix E.1–E.2) under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2605_00545.IsAdmissibleDiracTrajectory`,
  `Papers.arxiv_2605_00545.wfrDiracValue`,
  `Papers.arxiv_2605_00545.wfrKernel_dirac_le_wfrDiracValue`,
  `Papers.arxiv_2605_00545.wfrDiracValue_eq_staticWfr_of_sub_cutLocus`,
  `Papers.arxiv_2605_00545.staticWfr_lt_wfrDiracValue_above_cutLocus`: admissible $C^1$ positive
  single-Dirac trajectories, $\mathrm{WFR\text{-}DD}_{\delta}^2$ variational value, sharp
  `MeasureTheory.wfrKernel` lower bound, exact sub-cut-locus equality with `staticWfrSqValue`, and
  concrete above-cut-locus counterexample at $d = 1, \delta = 1, m_0 = m_1 = 1, \|\bm{x}_0 -
  \bm{x}_1\|_2 = 4 > \pi$.
- `Papers.arxiv_2605_00545.ruotDiracAction`,
  `Papers.arxiv_2605_00545.ruotDiracValue`,
  `Papers.arxiv_2605_00545.staticRuotSemiCouplingFunctional`,
  `Papers.arxiv_2605_00545.staticRuotSemiCouplingValue`: general dynamic RUOT Dirac action,
  $\mathrm{RUOT\text{-}DD}$ variational value, and static semi-coupling Dirac-integral infimum.
- `Papers.arxiv_2605_00545.ruotDiracLagrangian`,
  `Papers.arxiv_2605_00545.ruotDirac_eulerLagrange_mass_iff`,
  `Papers.arxiv_2605_00545.ruotDirac_mass_ode_momentum_iff`,
  `Papers.arxiv_2605_00545.exists_deriv_deriv_eq_const_iff_quadratic`,
  `Papers.arxiv_2605_00545.ruot_quad_mass_ode_iff`,
  `Papers.arxiv_2605_00545.integral_linear_growth_eq_sub`,
  `Papers.arxiv_2605_00545.ruotDiracAction_add_linear_eq`,
  `Papers.arxiv_2605_00545.cosineMass`,
  `Papers.arxiv_2605_00545.cosineMass_ode_eq`,
  `Papers.arxiv_2605_00545.coshMass`,
  `Papers.arxiv_2605_00545.coshMass_ode_eq`: general RUOT mass Euler–Lagrange equation, constant
  $\Psi''$ quadratic-polynomial characterization, linear growth boundary invariance, and cosine /
  hyperbolic-cosine mass laws.

## Source correspondence

Read against `camera_ready.tex` (`arXiv:2605.00545v1`):
- Appendix E.1 Eq. `\label{Dirac WFR}` (line 1878) and line 1912: `IsAdmissibleDiracTrajectory`,
  `wfrDiracValue`, `wfrKernel_dirac_le_wfrDiracValue`, `wfrDiracValue_eq_staticWfr_of_sub_cutLocus`,
  `staticWfr_lt_wfrDiracValue_above_cutLocus`.
- Appendix E.2 Eqs. `\label{Dirac RUOT}`, lines 1922–1957: `ruotDiracAction`, `ruotDiracValue`,
  `staticRuotSemiCouplingFunctional`, `staticRuotSemiCouplingValue`, `ruotDiracLagrangian`,
  `ruotDirac_eulerLagrange_mass_iff`, `ruotDirac_mass_ode_momentum_iff`,
  `exists_deriv_deriv_eq_const_iff_quadratic`, `ruot_quad_mass_ode_iff`,
  `integral_linear_growth_eq_sub`, `ruotDiracAction_add_linear_eq`, `cosineMass`,
  `cosineMass_ode_eq`, `coshMass`, `coshMass_ode_eq`.

## Formalization Notes

- Appendix E.1 Eq. `\label{Dirac WFR}` (line 1878) and line 1912 write
  $\mathrm{WFR\text{-}DD}_{\delta}^2(m_0\delta_{\bm{x}_0}, m_1\delta_{\bm{x}_1}) =
  2\delta^2(m_0 + m_1 - 2\sqrt{m_0 m_1}\,\overline{\cos}(\|\bm{x}_0 - \bm{x}_1\|_2 / (2\delta)))$
  without restricting to the sub-cut-locus regime $\|\bm{x}_0 - \bm{x}_1\|_2 \le \pi\delta$. Above
  the cut locus ($\|\bm{x}_0 - \bm{x}_1\|_2 > \pi\delta$), measure-valued WFR teleports via two
  Dirac spikes, whereas any single positive travelling Dirac incurs `MeasureTheory.wfrKernel`
  ($\cos(\min(\cdot, \pi)) < 0 = \overline{\cos}(\cdot)$);
  `staticWfr_lt_wfrDiracValue_above_cutLocus` exhibits a strict gap at
  $d = 1, \delta = 1, m_0 = m_1 = 1, x_0 = 0, x_1 = 4\bm{e}_0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_00545

open Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology

section SingleDiracValuesAndRuot

variable {d : ℕ}

private lemma setIntegral_Icc_zero_one_eq_intervalIntegral_local {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ t in Icc (0 : ℝ) 1, f t = ∫ t in (0 : ℝ)..1, f t := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

/-- Admissibility of a $C^1$ positive single-Dirac trajectory $t \mapsto m(t)\delta_{\bm{x}(t)}$ on
`[0, 1]` bridging `(m₀, x₀)` and `(m₁, x₁)`. -/
structure IsAdmissibleDiracTrajectory (m₀ m₁ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin d))
    (m : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Differentiability of `m` at every `t ∈ [0, 1]`. -/
  m_diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ m t
  /-- Continuity of `deriv m` on `[0, 1]`. -/
  deriv_m_cont : ContinuousOn (deriv m) (Icc (0 : ℝ) 1)
  /-- Differentiability of `x` at every `t ∈ [0, 1]`. -/
  x_diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ x t
  /-- Continuity of `deriv x` on `[0, 1]`. -/
  deriv_x_cont : ContinuousOn (deriv x) (Icc (0 : ℝ) 1)
  /-- Strict positivity of mass `0 < m t` on `[0, 1]`. -/
  m_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < m t
  /-- Initial mass `m 0 = m₀`. -/
  m_zero : m 0 = m₀
  /-- Terminal mass `m 1 = m₁`. -/
  m_one : m 1 = m₁
  /-- Initial position `x 0 = x₀`. -/
  x_zero : x 0 = x₀
  /-- Terminal position `x 1 = x₁`. -/
  x_one : x 1 = x₁

/-- Linear interpolation `(fun t ↦ (1 - t) * m₀ + t * m₁, fun t ↦ (1 - t) • x₀ + t • x₁)` is an
admissible positive $C^1$ single-Dirac trajectory whenever `0 < m₀` and `0 < m₁`. -/
theorem isAdmissibleDiracTrajectory_linear {m₀ m₁ : ℝ} (hm₀ : 0 < m₀) (hm₁ : 0 < m₁)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    IsAdmissibleDiracTrajectory m₀ m₁ x₀ x₁
      (fun t ↦ (1 - t) * m₀ + t * m₁) (fun t ↦ (1 - t) • x₀ + t • x₁) := by
  have hm_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ (1 - s) * m₀ + s * m₁) (m₁ - m₀) t := fun t ↦ by
    have h := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const m₀).add
      ((hasDerivAt_id t).mul_const m₁)
    exact (show (0 - 1) * m₀ + 1 * m₁ = m₁ - m₀ by ring) ▸ h
  have hx_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ (1 - s) • x₀ + s • x₁) (x₁ - x₀) t := fun t ↦ by
    have h := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x₀).add
      ((hasDerivAt_id t).smul_const x₁)
    exact (show (0 - 1 : ℝ) • x₀ + (1 : ℝ) • x₁ = x₁ - x₀ by simp [sub_eq_add_neg, add_comm]) ▸ h
  refine
    { m_diff := fun t _ ↦ (hm_deriv t).differentiableAt
      deriv_m_cont := by
        rw [show deriv (fun s : ℝ ↦ (1 - s) * m₀ + s * m₁) = fun _ ↦ m₁ - m₀ from
          funext fun t ↦ (hm_deriv t).deriv]
        exact continuousOn_const
      x_diff := fun t _ ↦ (hx_deriv t).differentiableAt
      deriv_x_cont := by
        rw [show deriv (fun s : ℝ ↦ (1 - s) • x₀ + s • x₁) = fun _ ↦ x₁ - x₀ from
          funext fun t ↦ (hx_deriv t).deriv]
        exact continuousOn_const
      m_pos := fun t ht ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · simpa using hm₀
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hm₀.le)
            (mul_pos ht_pos hm₁)
      m_zero := by simp
      m_one := by simp
      x_zero := by simp
      x_one := by simp }

/-- Single-Dirac dynamic WFR variational value $\mathrm{WFR\text{-}DD}_{\delta}^2(m_0\delta_{x_0},
m_1\delta_{x_1})$ over positive $C^1$ trajectories on `[0, 1]`. -/
def wfrDiracValue (δ m₀ m₁ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {r : ℝ | ∃ m x, IsAdmissibleDiracTrajectory m₀ m₁ x₀ x₁ m x ∧ wfrDiracAction δ m x = r}

/-- Definitional unfolding of `wfrDiracValue`. -/
theorem wfrDiracValue_def (δ m₀ m₁ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    wfrDiracValue δ m₀ m₁ x₀ x₁ =
      sInf {r : ℝ | ∃ m x,
        IsAdmissibleDiracTrajectory m₀ m₁ x₀ x₁ m x ∧ wfrDiracAction δ m x = r} := by rfl

/-- Universal `MeasureTheory.wfrKernel` lower bound on `wfrDiracValue` for `0 < δ`, `0 < m₀`,
`0 < m₁` (valid both below and above the cut locus). -/
theorem wfrKernel_dirac_le_wfrDiracValue {δ m₀ m₁ : ℝ} (hδ : 0 < δ) (hm₀ : 0 < m₀) (hm₁ : 0 < m₁)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    2 * δ ^ 2 * (m₀ + m₁ - 2 * Real.sqrt (m₀ * m₁) * MeasureTheory.wfrKernel δ x₀ x₁) ≤
      wfrDiracValue δ m₀ m₁ x₀ x₁ := by
  rw [wfrDiracValue_def]
  refine le_csInf ⟨_, _, _, isAdmissibleDiracTrajectory_linear hm₀ hm₁ x₀ x₁, rfl⟩ ?_
  rintro _ ⟨m, x, hadm, rfl⟩
  exact wfrKernel_dirac_le_wfrDiracAction hδ hm₀ hm₁ hadm.m_diff hadm.deriv_m_cont
    hadm.x_diff hadm.deriv_x_cont hadm.m_pos hadm.m_zero hadm.m_one hadm.x_zero hadm.x_one

/-- **Sub-Cut-Locus Exact Evaluation of `wfrDiracValue`**: below `dist x₀ x₁ < π * δ`, the
single-Dirac variational infimum `wfrDiracValue δ m₀ m₁ x₀ x₁` equals the static WFR formula
$2\delta^2(m_0 + m_1 - 2\sqrt{m_0 m_1}\,\overline{\cos}(d(x_0, x_1)/(2\delta)))$. -/
theorem wfrDiracValue_eq_staticWfr_of_sub_cutLocus {δ m₀ m₁ : ℝ} (hδ : 0 < δ)
    (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) {x₀ x₁ : EuclideanSpace ℝ (Fin d)}
    (hcut : dist x₀ x₁ < Real.pi * δ) :
    wfrDiracValue δ m₀ m₁ x₀ x₁ =
      2 * δ ^ 2 * (m₀ + m₁ - 2 * Real.sqrt (m₀ * m₁) * truncCos (dist x₀ x₁ / (2 * δ))) ∧
    wfrDiracValue δ m₀ m₁ x₀ x₁ =
      staticWfrSqValue δ (ENNReal.ofReal m₀ • Measure.dirac x₀)
        (ENNReal.ofReal m₁ • Measure.dirac x₁) := by
  set m := travellingDiracMass δ m₀ m₁ x₀ x₁
  set x := travellingDiracPos δ m₀ m₁ x₀ x₁
  have hm_cont : ContinuousOn m (Icc (0 : ℝ) 1) :=
    fun t _ ↦ (hasDerivAt_quadraticMass _ _ _ t).continuousAt.continuousWithinAt
  have hadm : IsAdmissibleDiracTrajectory m₀ m₁ x₀ x₁ m x :=
    { m_diff := fun t _ ↦ (hasDerivAt_quadraticMass _ _ _ t).differentiableAt
      deriv_m_cont := by
        rw [show deriv m = fun t ↦ 2 * travellingDiracA δ m₀ m₁ x₀ x₁ * t +
          travellingDiracB δ m₀ m₁ x₀ x₁ from funext (deriv_quadraticMass _ _ _)]
        fun_prop
      x_diff := fun t ht ↦ (hasDerivAt_travellingDiracPos hδ hm₀ hm₁ hcut ht).differentiableAt
      deriv_x_cont := by
        refine ContinuousOn.congr
          ((hm_cont.inv₀ fun t ht ↦ (travellingDiracMass_pos hδ hm₀ hm₁ hcut ht).ne').smul
            (continuousOn_const (c := travellingDiracMomentum δ m₀ m₁ x₀ x₁))) fun t ht ↦ ?_
        exact (hasDerivAt_travellingDiracPos hδ hm₀ hm₁ hcut ht).deriv
      m_pos := fun t ht ↦ travellingDiracMass_pos hδ hm₀ hm₁ hcut ht
      m_zero := travellingDiracMass_zero δ m₀ m₁ x₀ x₁
      m_one := travellingDiracMass_one δ m₀ m₁ x₀ x₁
      x_zero := travellingDiracPos_zero δ m₀ m₁ x₀ x₁
      x_one := travellingDiracPos_one hδ hm₁ hcut }
  have ⟨hact1, hact2⟩ := wfrDiracAction_travellingDirac_eq hδ hm₀ hm₁ hcut
  have hbdd : BddBelow {r : ℝ | ∃ m' x',
      IsAdmissibleDiracTrajectory m₀ m₁ x₀ x₁ m' x' ∧ wfrDiracAction δ m' x' = r} :=
    ⟨2 * δ ^ 2 * (m₀ + m₁ - 2 * Real.sqrt (m₀ * m₁) * truncCos (dist x₀ x₁ / (2 * δ))),
      fun _ ⟨m', x', h, hr⟩ ↦ hr ▸ staticWfr_dirac_le_wfrDiracAction hδ hm₀ hm₁
        h.m_diff h.deriv_m_cont h.x_diff h.deriv_x_cont h.m_pos h.m_zero h.m_one h.x_zero h.x_one⟩
  have hle : wfrDiracValue δ m₀ m₁ x₀ x₁ ≤ wfrDiracAction δ m x :=
    csInf_le hbdd ⟨m, x, hadm, rfl⟩
  have hge : 2 * δ ^ 2 * (m₀ + m₁ - 2 * Real.sqrt (m₀ * m₁) * truncCos (dist x₀ x₁ / (2 * δ))) ≤
      wfrDiracValue δ m₀ m₁ x₀ x₁ :=
    le_csInf ⟨_, m, x, hadm, rfl⟩ fun _ ⟨m', x', h, hr⟩ ↦ hr ▸
      staticWfr_dirac_le_wfrDiracAction hδ hm₀ hm₁
        h.m_diff h.deriv_m_cont h.x_diff h.deriv_x_cont h.m_pos h.m_zero h.m_one h.x_zero h.x_one
  have heq1 : wfrDiracValue δ m₀ m₁ x₀ x₁ =
      2 * δ ^ 2 * (m₀ + m₁ - 2 * Real.sqrt (m₀ * m₁) * truncCos (dist x₀ x₁ / (2 * δ))) :=
    le_antisymm (hle.trans_eq hact1) hge
  exact ⟨heq1, heq1.trans (hact1.symm.trans hact2)⟩

/-- **Above-Cut-Locus Counterexample to Single-Dirac `truncCos` Formula**: at `d = 1`, `δ = 1`,
`m₀ = m₁ = 1`, `x₀ = 0`, and `x₁ = 4 • e₀` (`dist x₀ x₁ = 4 > π * 1`), the two-spike static WFR
value equals `4`, whereas `wfrDiracValue 1 1 1 x₀ x₁ ≥ 4 - 4 * cos 2 > 4`. -/
theorem staticWfr_lt_wfrDiracValue_above_cutLocus :
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 4
    Real.pi * 1 < dist x₀ x₁ ∧
      2 * (1 : ℝ) ^ 2 * (1 + 1 - 2 * Real.sqrt (1 * 1) * truncCos (dist x₀ x₁ / (2 * 1))) = 4 ∧
      4 - 4 * Real.cos 2 ≤ wfrDiracValue 1 1 1 x₀ x₁ ∧
      2 * (1 : ℝ) ^ 2 * (1 + 1 - 2 * Real.sqrt (1 * 1) * truncCos (dist x₀ x₁ / (2 * 1))) <
        wfrDiracValue 1 1 1 x₀ x₁ := by
  intro x₀ x₁
  have hdist : dist x₀ x₁ = 4 := by
    rw [dist_zero_left, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq]
    simp [x₁]
  have hpi_lt : Real.pi * 1 < dist x₀ x₁ := by rw [hdist]; linarith [Real.pi_lt_four]
  have hpi2_lt : Real.pi / 2 < 2 := by linarith [Real.pi_lt_four]
  have h2_lt_pi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have htrunc : truncCos (dist x₀ x₁ / (2 * 1)) = 0 := by
    rw [hdist, show (4 : ℝ) / (2 * 1) = 2 by norm_num,
      (truncCos_eq_zero_iff (by norm_num)).mpr hpi2_lt.le]
  have hstat : 2 * (1 : ℝ) ^ 2 *
      (1 + 1 - 2 * Real.sqrt (1 * 1) * truncCos (dist x₀ x₁ / (2 * 1))) = 4 := by
    rw [htrunc, mul_one, Real.sqrt_one]; norm_num
  have hker : MeasureTheory.wfrKernel 1 x₀ x₁ = Real.cos 2 := by
    rw [MeasureTheory.wfrKernel_def, hdist, show (4 : ℝ) / (2 * 1) = 2 by norm_num,
      min_eq_left h2_lt_pi.le]
  have hlb := wfrKernel_dirac_le_wfrDiracValue zero_lt_one zero_lt_one zero_lt_one x₀ x₁
  rw [hker, mul_one, Real.sqrt_one] at hlb
  have hlb' : 4 - 4 * Real.cos 2 ≤ wfrDiracValue 1 1 1 x₀ x₁ := by linarith
  have hcos2_neg : Real.cos 2 < 0 := by
    rw [← Real.cos_pi_div_two]
    exact Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by norm_num, h2_lt_pi.le⟩ hpi2_lt
  exact ⟨hpi_lt, hstat, hlb', by linarith⟩

/-- Dynamic RUOT action along $t \mapsto m(t)\delta_{\bm{x}(t)}$ with growth penalty $\Psi$. -/
def ruotDiracAction (Ψ : ℝ → ℝ) (m : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, (1 / 2) * (‖deriv x t‖ ^ 2 + Ψ (deriv m t / m t)) * m t

/-- Definitional unfolding of `ruotDiracAction`. -/
theorem ruotDiracAction_def (Ψ : ℝ → ℝ) (m : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)) :
    ruotDiracAction Ψ m x =
      ∫ t in Icc (0 : ℝ) 1, (1 / 2) * (‖deriv x t‖ ^ 2 + Ψ (deriv m t / m t)) * m t := by rfl

/-- For $\Psi(g) = \delta^2 g^2$, `ruotDiracAction` coincides with `wfrDiracAction`. -/
@[simp] theorem ruotDiracAction_quad_eq_wfrDiracAction (δ : ℝ) (m : ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin d)) :
    ruotDiracAction (fun g ↦ δ ^ 2 * g ^ 2) m x = wfrDiracAction δ m x := by
  rw [ruotDiracAction_def, wfrDiracAction_def]

/-- Single-Dirac dynamic RUOT variational value
$\mathrm{RUOT\text{-}DD}(m_0\delta_{\bm{x}_0}, m_1\delta_{\bm{x}_1})$ over positive $C^1$
trajectories on `[0, 1]`. -/
def ruotDiracValue (Ψ : ℝ → ℝ) (m₀ m₁ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {r : ℝ | ∃ m x, IsAdmissibleDiracTrajectory m₀ m₁ x₀ x₁ m x ∧ ruotDiracAction Ψ m x = r}

/-- Definitional unfolding of `ruotDiracValue`. -/
theorem ruotDiracValue_def (Ψ : ℝ → ℝ) (m₀ m₁ : ℝ) (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    ruotDiracValue Ψ m₀ m₁ x₀ x₁ =
      sInf {r : ℝ | ∃ m x,
        IsAdmissibleDiracTrajectory m₀ m₁ x₀ x₁ m x ∧ ruotDiracAction Ψ m x = r} := by rfl

/-- For $\Psi(g) = \delta^2 g^2$, `ruotDiracValue` reduces to `wfrDiracValue δ`. -/
@[simp] theorem ruotDiracValue_quad_eq_wfrDiracValue (δ m₀ m₁ : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    ruotDiracValue (fun g ↦ δ ^ 2 * g ^ 2) m₀ m₁ x₀ x₁ = wfrDiracValue δ m₀ m₁ x₀ x₁ := by
  simp [ruotDiracValue_def, wfrDiracValue_def]

/-- Nonnegativity of `ruotDiracValue` when `∀ g, 0 ≤ Ψ g` and `0 < m₀, 0 < m₁`. -/
theorem ruotDiracValue_nonneg {Ψ : ℝ → ℝ} (hΨ : ∀ g, 0 ≤ Ψ g) {m₀ m₁ : ℝ}
    (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ruotDiracValue Ψ m₀ m₁ x₀ x₁ := by
  rw [ruotDiracValue_def]
  refine le_csInf ⟨_, _, _, isAdmissibleDiracTrajectory_linear hm₀ hm₁ x₀ x₁, rfl⟩ ?_
  rintro _ ⟨m, x, hadm, rfl⟩
  rw [ruotDiracAction_def]
  exact setIntegral_nonneg measurableSet_Icc fun t ht ↦
    mul_nonneg (mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (hΨ _))) (hadm.m_pos t ht).le

/-- Static RUOT Dirac-integral functional integrating `ruotDiracValue` against the densities of a
pair `(γ₀, γ₁)` with respect to `γ₀ + γ₁`. -/
def staticRuotSemiCouplingFunctional (Ψ : ℝ → ℝ)
    (γ₀ γ₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ z, ruotDiracValue Ψ (γ₀.rnDeriv (γ₀ + γ₁) z).toReal
    (γ₁.rnDeriv (γ₀ + γ₁) z).toReal z.1 z.2 ∂(γ₀ + γ₁)

/-- Definitional unfolding of `staticRuotSemiCouplingFunctional`. -/
theorem staticRuotSemiCouplingFunctional_def (Ψ : ℝ → ℝ)
    (γ₀ γ₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    staticRuotSemiCouplingFunctional Ψ γ₀ γ₁ =
      ∫ z, ruotDiracValue Ψ (γ₀.rnDeriv (γ₀ + γ₁) z).toReal
        (γ₁.rnDeriv (γ₀ + γ₁) z).toReal z.1 z.2 ∂(γ₀ + γ₁) := by rfl

/-- Static semi-coupling Dirac-integral formulation of RUOT
$\inf_{(\gamma_0, \gamma_1)} \int \mathrm{RUOT\text{-}DD}(\gamma_0(\bm{x}, \bm{y})\delta_{\bm{x}},
\gamma_1(\bm{x}, \bm{y})\delta_{\bm{y}})\,\mathrm{d}(\gamma_0 + \gamma_1)$. -/
def staticRuotSemiCouplingValue (Ψ : ℝ → ℝ) (μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf {r : ℝ | ∃ γ₀ γ₁, MeasureTheory.IsSemiCoupling γ₀ γ₁ μ₀ μ₁ ∧
    staticRuotSemiCouplingFunctional Ψ γ₀ γ₁ = r}

/-- Definitional unfolding of `staticRuotSemiCouplingValue`. -/
theorem staticRuotSemiCouplingValue_def (Ψ : ℝ → ℝ)
    (μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))) :
    staticRuotSemiCouplingValue Ψ μ₀ μ₁ =
      sInf {r : ℝ | ∃ γ₀ γ₁, MeasureTheory.IsSemiCoupling γ₀ γ₁ μ₀ μ₁ ∧
        staticRuotSemiCouplingFunctional Ψ γ₀ γ₁ = r} := by rfl

/-- Pointwise Lagrangian of the dynamic RUOT Dirac action. -/
def ruotDiracLagrangian (Ψ : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin d)) (m md : ℝ) : ℝ :=
  (1 / 2) * (‖v‖ ^ 2 + Ψ (md / m)) * m

/-- Definitional unfolding of `ruotDiracLagrangian`. -/
theorem ruotDiracLagrangian_def (Ψ : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin d)) (m md : ℝ) :
    ruotDiracLagrangian Ψ v m md = (1 / 2) * (‖v‖ ^ 2 + Ψ (md / m)) * m := by rfl

/-- **Pointwise RUOT Mass Euler–Lagrange Equation**: for `ContDiff ℝ 2 Ψ` and twice-differentiable
`m` with `m t ≠ 0`, vanishing of `(∂L/∂m) - (d/dt)(∂L/∂md)` for `ruotDiracLagrangian` is equivalent
to $\|\dot{x}\|^2 + \Psi(\dot{m}/m) - (\dot{m}/m)\Psi'(\dot{m}/m) =
\frac{\ddot{m} m - \dot{m}^2}{m^2}\Psi''(\dot{m}/m)$. -/
theorem ruotDirac_eulerLagrange_mass_iff {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    {m : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hm0 : m t ≠ 0) (hm1 : DifferentiableAt ℝ m t) (hm2 : DifferentiableAt ℝ (deriv m) t) :
    (deriv (fun μ ↦ ruotDiracLagrangian Ψ (deriv x t) μ (deriv m t)) (m t) =
      deriv (fun s ↦ deriv (fun md ↦ ruotDiracLagrangian Ψ (deriv x s) (m s) md) (deriv m s)) t) ↔
      ‖deriv x t‖ ^ 2 + Ψ (deriv m t / m t) - (deriv m t / m t) * deriv Ψ (deriv m t / m t) =
        ((deriv (deriv m) t * m t - (deriv m t) ^ 2) / (m t) ^ 2) *
          deriv (deriv Ψ) (deriv m t / m t) := by
  have hΨ_diff : Differentiable ℝ Ψ := hΨ.differentiable two_ne_zero
  have hΨ'_diff : Differentiable ℝ (deriv Ψ) := hΨ.differentiable_deriv_two
  set g := deriv m t / m t
  have hd_m : HasDerivAt (fun μ ↦ ruotDiracLagrangian Ψ (deriv x t) μ (deriv m t))
      ((1 / 2) * (‖deriv x t‖ ^ 2 + Ψ g - g * deriv Ψ g)) (m t) := by
    have hq : HasDerivAt (fun μ : ℝ ↦ deriv m t / μ) (deriv m t * -((m t) ^ 2)⁻¹) (m t) := by
      simp_rw [div_eq_mul_inv]; exact (hasDerivAt_inv hm0).const_mul (deriv m t)
    have hprod := ((((hΨ_diff g).hasDerivAt.comp (m t) hq).const_add
      (‖deriv x t‖ ^ 2)).const_mul (1 / 2)).mul (hasDerivAt_id (m t))
    change HasDerivAt (fun μ ↦ ruotDiracLagrangian Ψ (deriv x t) μ (deriv m t)) _ (m t) at hprod
    exact (by dsimp only [g]; field_simp [hm0]; ring :
      1 / 2 * (deriv Ψ g * (deriv m t * -((m t) ^ 2)⁻¹)) * m t +
        1 / 2 * (‖deriv x t‖ ^ 2 + Ψ g) * 1 =
        (1 / 2) * (‖deriv x t‖ ^ 2 + Ψ g - g * deriv Ψ g)) ▸ hprod
  have hd_md_eq : (fun s ↦ deriv (fun md ↦ ruotDiracLagrangian Ψ (deriv x s) (m s) md)
      (deriv m s)) =ᶠ[𝓝 t] fun s ↦ (1 / 2) * deriv Ψ (deriv m s / m s) := by
    filter_upwards [hm1.continuousAt.eventually_ne hm0] with s hs
    have hlin : HasDerivAt (fun md : ℝ ↦ md / m s) (1 * (m s)⁻¹) (deriv m s) := by
      simp_rw [div_eq_mul_inv]; exact (hasDerivAt_id (deriv m s)).mul_const (m s)⁻¹
    have hp := ((((hΨ_diff (deriv m s / m s)).hasDerivAt.comp (deriv m s) hlin).const_add
      (‖deriv x s‖ ^ 2)).const_mul (1 / 2)).mul_const (m s)
    change HasDerivAt (fun md ↦ ruotDiracLagrangian Ψ (deriv x s) (m s) md) _ (deriv m s) at hp
    rw [hp.deriv]; field_simp [hs]
  have hd_time : HasDerivAt (fun s ↦ (1 / 2) * deriv Ψ (deriv m s / m s))
      ((1 / 2) * (((deriv (deriv m) t * m t - (deriv m t) ^ 2) / (m t) ^ 2) *
        deriv (deriv Ψ) g)) t := by
    have hch := ((hΨ'_diff g).hasDerivAt.comp t
      (hm2.hasDerivAt.div hm1.hasDerivAt hm0)).const_mul (1 / 2)
    change HasDerivAt (fun s ↦ (1 / 2) * deriv Ψ (deriv m s / m s)) _ t at hch
    exact (by ring : 1 / 2 * (deriv (deriv Ψ) g *
      ((deriv (deriv m) t * m t - deriv m t * deriv m t) / (m t) ^ 2)) =
      (1 / 2) * (((deriv (deriv m) t * m t - (deriv m t) ^ 2) / (m t) ^ 2) *
        deriv (deriv Ψ) g)) ▸ hch
  rw [hd_m.deriv, hd_md_eq.deriv_eq, hd_time.deriv]
  constructor <;> intro h <;> linarith

/-- **RUOT Mass ODE under Constant Momentum**: when `m t • deriv x t = ω` and `m t ≠ 0`, the RUOT
mass Euler–Lagrange ODE becomes $\|\omega\|^2 + m^2 \Psi(\dot{m}/m) - m\dot{m}\Psi'(\dot{m}/m) =
(\ddot{m} m - \dot{m}^2)\Psi''(\dot{m}/m)$. -/
theorem ruotDirac_mass_ode_momentum_iff {Ψ : ℝ → ℝ} {m : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin d)} {ω : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hω : m t • deriv x t = ω) (hm0 : m t ≠ 0) :
    (‖deriv x t‖ ^ 2 + Ψ (deriv m t / m t) - (deriv m t / m t) * deriv Ψ (deriv m t / m t) =
      ((deriv (deriv m) t * m t - (deriv m t) ^ 2) / (m t) ^ 2) *
        deriv (deriv Ψ) (deriv m t / m t)) ↔
      ‖ω‖ ^ 2 + (m t) ^ 2 * Ψ (deriv m t / m t) - m t * deriv m t * deriv Ψ (deriv m t / m t) =
        (deriv (deriv m) t * m t - (deriv m t) ^ 2) * deriv (deriv Ψ) (deriv m t / m t) := by
  have hnorm_ω : ‖ω‖ ^ 2 = (m t) ^ 2 * ‖deriv x t‖ ^ 2 := by
    rw [← hω, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hm2 : (m t) ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  rw [show ‖deriv x t‖ ^ 2 = ‖ω‖ ^ 2 / (m t) ^ 2 by rw [hnorm_ω, mul_div_cancel_left₀ _ hm2]]
  constructor <;> intro h <;> (field_simp [hm0, hm2] at h ⊢; linarith)

/-- **Polynomial Degree-$\le 2$ Characterization of Constant $\Psi''$**: for `ContDiff ℝ 2 Ψ`,
$\Psi''$ is constant on `ℝ` iff $\Psi(z) = a z^2 + b z + c$ for some $a, b, c \in \mathbb{R}$. -/
theorem exists_deriv_deriv_eq_const_iff_quadratic {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ 2 Ψ) :
    (∃ k : ℝ, ∀ z : ℝ, deriv (deriv Ψ) z = k) ↔
      ∃ a b c : ℝ, ∀ z : ℝ, Ψ z = a * z ^ 2 + b * z + c := by
  constructor
  · rintro ⟨k, hk⟩
    have hΨ_diff : Differentiable ℝ Ψ := hΨ.differentiable two_ne_zero
    have hΨ'_diff : Differentiable ℝ (deriv Ψ) := hΨ.differentiable_deriv_two
    refine ⟨k / 2, deriv Ψ 0, Ψ 0, ?_⟩
    have h1 : ∀ z : ℝ, deriv Ψ z = 2 * (k / 2) * z + deriv Ψ 0 := by
      set f : ℝ → ℝ := fun z ↦ deriv Ψ z - (2 * (k / 2) * z + deriv Ψ 0)
      have hf_diff : Differentiable ℝ f :=
        hΨ'_diff.sub (((differentiable_id.const_mul _)).add (differentiable_const _))
      have hf_deriv : ∀ z : ℝ, deriv f z = 0 := fun z ↦ by
        have hdf := (hΨ'_diff z).hasDerivAt.sub
          (((hasDerivAt_id z).const_mul (2 * (k / 2))).add_const (deriv Ψ 0))
        change HasDerivAt f _ z at hdf; rw [hdf.deriv, hk z]; ring
      intro z
      have hz0 := is_const_of_deriv_eq_zero hf_diff hf_deriv z 0
      dsimp only [f] at hz0; linarith
    set G : ℝ → ℝ := fun z ↦ Ψ z - quadraticMass (k / 2) (deriv Ψ 0) (Ψ 0) z
    have hG_diff : Differentiable ℝ G :=
      hΨ_diff.sub
        (fun z ↦ (hasDerivAt_quadraticMass (k / 2) (deriv Ψ 0) (Ψ 0) z).differentiableAt)
    have hG_deriv : ∀ z : ℝ, deriv G z = 0 := fun z ↦ by
      have hdG := (hΨ_diff z).hasDerivAt.sub (hasDerivAt_quadraticMass (k / 2) (deriv Ψ 0) (Ψ 0) z)
      change HasDerivAt G _ z at hdG; rw [hdG.deriv, h1 z]; ring
    intro z
    have hz0 := is_const_of_deriv_eq_zero hG_diff hG_deriv z 0
    dsimp only [G] at hz0; rw [quadraticMass_def, quadraticMass_def] at hz0; linarith
  · rintro ⟨a, b, c, hpoly⟩
    refine ⟨2 * a, fun z ↦ ?_⟩
    rw [show Ψ = quadraticMass a b c from funext fun w ↦ by rw [hpoly w, quadraticMass_def],
      deriv_deriv_quadraticMass]

/-- **Quadratic-Polynomial Mass ODE Reduction**: for $\Psi(z) = a z^2 + b z + c$ and `m t ≠ 0`,
the RUOT mass ODE reduces to $\|\omega\|^2 + c\,m(t)^2 = 2 a \ddot{m}(t) m(t) - a \dot{m}(t)^2$. -/
theorem ruot_quad_mass_ode_iff (a b c : ℝ) {m : ℝ → ℝ}
    {ω : EuclideanSpace ℝ (Fin d)} {t : ℝ} (hm0 : m t ≠ 0) :
    let Ψ : ℝ → ℝ := fun z ↦ a * z ^ 2 + b * z + c
    (‖ω‖ ^ 2 + (m t) ^ 2 * Ψ (deriv m t / m t) - m t * deriv m t * deriv Ψ (deriv m t / m t) =
      (deriv (deriv m) t * m t - (deriv m t) ^ 2) * deriv (deriv Ψ) (deriv m t / m t)) ↔
      ‖ω‖ ^ 2 + c * (m t) ^ 2 = 2 * a * deriv (deriv m) t * m t - a * (deriv m t) ^ 2 := by
  intro Ψ
  have hΨ_eq : Ψ = quadraticMass a b c := funext fun w ↦ (quadraticMass_def a b c w).symm
  rw [hΨ_eq, deriv_quadraticMass, deriv_deriv_quadraticMass, quadraticMass_def]
  field_simp [hm0]; constructor <;> intro h <;> linarith

/-- **First-Order Linear Growth Term Boundary Evaluation**: for $C^1$ nonvanishing `m` on `[0, 1]`,
the action contribution of $b z$ equals $(b / 2)\int_0^1 \dot{m}(t)\,\mathrm{d}t =
(b / 2)(m(1) - m(0))$. -/
theorem integral_linear_growth_eq_sub (b : ℝ) {m : ℝ → ℝ}
    (hm_diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ m t)
    (hm'_cont : ContinuousOn (deriv m) (Icc (0 : ℝ) 1)) (hm_ne : ∀ t ∈ Icc (0 : ℝ) 1, m t ≠ 0) :
    (∫ t in Icc (0 : ℝ) 1, (1 / 2) * (b * (deriv m t / m t)) * m t) =
      (b / 2) * (∫ t in Icc (0 : ℝ) 1, deriv m t) ∧
    (b / 2) * (∫ t in Icc (0 : ℝ) 1, deriv m t) = (b / 2) * (m 1 - m 0) := by
  rw [setIntegral_Icc_zero_one_eq_intervalIntegral_local,
    setIntegral_Icc_zero_one_eq_intervalIntegral_local]
  have hcongr : ∫ t in (0 : ℝ)..1, (1 / 2) * (b * (deriv m t / m t)) * m t =
      ∫ t in (0 : ℝ)..1, (b / 2) * deriv m t :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht; field_simp [hm_ne t ht]
  have hm_cont : ContinuousOn m (Icc (0 : ℝ) 1) := fun t ht ↦
    (hm_diff t ht).continuousAt.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hm_cont
    (fun t ht ↦ (hm_diff t (Ioo_subset_Icc_self ht)).hasDerivAt)
    (hm'_cont.intervalIntegrable_of_Icc zero_le_one)
  rw [hcongr, intervalIntegral.integral_const_mul]; exact ⟨rfl, by rw [hftc]⟩

/-- Adding a linear term $b z$ to a continuous growth penalty $\Psi$ shifts `ruotDiracAction` by
$(b / 2)(m(1) - m(0))$. -/
theorem ruotDiracAction_add_linear_eq {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ) (b : ℝ)
    {m : ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hm_diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ m t)
    (hm'_cont : ContinuousOn (deriv m) (Icc (0 : ℝ) 1))
    (hx'_cont : ContinuousOn (deriv x) (Icc (0 : ℝ) 1)) (hm_ne : ∀ t ∈ Icc (0 : ℝ) 1, m t ≠ 0) :
    ruotDiracAction (fun z ↦ Ψ z + b * z) m x = ruotDiracAction Ψ m x + (b / 2) * (m 1 - m 0) := by
  have hm_cont : ContinuousOn m (Icc (0 : ℝ) 1) := fun t ht ↦
    (hm_diff t ht).continuousAt.continuousWithinAt
  rw [ruotDiracAction_def, ruotDiracAction_def,
    setIntegral_Icc_zero_one_eq_intervalIntegral_local,
    setIntegral_Icc_zero_one_eq_intervalIntegral_local]
  have hbase_cont : ContinuousOn
      (fun t ↦ (1 / 2) * (‖deriv x t‖ ^ 2 + Ψ (deriv m t / m t)) * m t) (Icc (0 : ℝ) 1) :=
    ((continuousOn_const.mul ((hx'_cont.norm.pow 2).add
      (hΨ.comp_continuousOn (hm'_cont.div hm_cont hm_ne)))).mul hm_cont)
  have hlin_cont : ContinuousOn
      (fun t ↦ (1 / 2) * (b * (deriv m t / m t)) * m t) (Icc (0 : ℝ) 1) :=
    ((continuousOn_const.mul (continuousOn_const.mul (hm'_cont.div hm_cont hm_ne))).mul hm_cont)
  have hsplit : ∫ t in (0 : ℝ)..1,
      (1 / 2) * (‖deriv x t‖ ^ 2 + (Ψ (deriv m t / m t) + b * (deriv m t / m t))) * m t =
      (∫ t in (0 : ℝ)..1, (1 / 2) * (‖deriv x t‖ ^ 2 + Ψ (deriv m t / m t)) * m t) +
        ∫ t in (0 : ℝ)..1, (1 / 2) * (b * (deriv m t / m t)) * m t := by
    rw [← intervalIntegral.integral_add (hbase_cont.intervalIntegrable_of_Icc zero_le_one)
      (hlin_cont.intervalIntegrable_of_Icc zero_le_one)]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have ⟨hlin1, hlin2⟩ := integral_linear_growth_eq_sub b hm_diff hm'_cont hm_ne
  rw [setIntegral_Icc_zero_one_eq_intervalIntegral_local] at hlin1
  rw [hsplit, hlin1, hlin2]

/-- Cosine-law mass trajectory $m(t) = \alpha + \beta \cos(\sqrt{-c / a}\,t + \varphi)$. -/
def cosineMass (a c α β φ t : ℝ) : ℝ := α + β * Real.cos (Real.sqrt (-c / a) * t + φ)

/-- Definitional unfolding of `cosineMass`. -/
theorem cosineMass_def (a c α β φ t : ℝ) :
    cosineMass a c α β φ t = α + β * Real.cos (Real.sqrt (-c / a) * t + φ) := by rfl

/-- **Cosine Solution Law ($a c < 0$)**: when $a c < 0$, `cosineMass a c α β φ` satisfies
$2 a \ddot{m}(t) m(t) - a \dot{m}(t)^2 - c\,m(t)^2 = c (\beta^2 - \alpha^2)$ for all $t$. -/
theorem cosineMass_ode_eq {a c : ℝ} (hac : a * c < 0) (α β φ t : ℝ) :
    let m := cosineMass a c α β φ
    2 * a * deriv (deriv m) t * m t - a * (deriv m t) ^ 2 - c * (m t) ^ 2 =
      c * (β ^ 2 - α ^ 2) := by
  intro m; have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at hac
  have hratio_pos : 0 < -c / a := by
    rw [show -c / a = -(a * c) / a ^ 2 by field_simp [ha_ne]]
    exact div_pos (neg_pos.mpr hac) (sq_pos_of_ne_zero ha_ne)
  set k := Real.sqrt (-c / a)
  have hak2 : a * k ^ 2 = -c := by
    dsimp only [k]; rw [Real.sq_sqrt hratio_pos.le, mul_div_cancel₀ _ ha_ne]
  have hd1 : ∀ s : ℝ, HasDerivAt m (-β * k * Real.sin (k * s + φ)) s := fun s ↦ by
    have hcos := ((((hasDerivAt_id s).const_mul k).add_const φ).cos.const_mul β).const_add α
    change HasDerivAt m _ s at hcos
    exact (by dsimp; ring : β * (-Real.sin (k * id s + φ) * (k * 1)) =
      -β * k * Real.sin (k * s + φ)) ▸ hcos
  have hd2 : HasDerivAt (deriv m) (-β * k ^ 2 * Real.cos (k * t + φ)) t := by
    rw [show deriv m = fun s ↦ -β * k * Real.sin (k * s + φ) from funext fun s ↦ (hd1 s).deriv]
    have hsin := (((hasDerivAt_id t).const_mul k).add_const φ).sin.const_mul (-β * k)
    exact (by dsimp; ring : -β * k * (Real.cos (k * id t + φ) * (k * 1)) =
      -β * k ^ 2 * Real.cos (k * t + φ)) ▸ hsin
  rw [hd2.deriv, (hd1 t).deriv]; dsimp only [m]; rw [cosineMass_def]
  linear_combination -(2 * α * β * Real.cos (k * t + φ) + 2 * β ^ 2 * Real.cos (k * t + φ) ^ 2 +
    β ^ 2 * Real.sin (k * t + φ) ^ 2) * hak2 + (c * β ^ 2) * Real.cos_sq_add_sin_sq (k * t + φ)

/-- Hyperbolic-cosine mass trajectory $m(t) = \alpha + \beta \cosh(\sqrt{c / a}\,t + \varphi)$. -/
def coshMass (a c α β φ t : ℝ) : ℝ := α + β * Real.cosh (Real.sqrt (c / a) * t + φ)

/-- Definitional unfolding of `coshMass`. -/
theorem coshMass_def (a c α β φ t : ℝ) :
    coshMass a c α β φ t = α + β * Real.cosh (Real.sqrt (c / a) * t + φ) := by rfl

/-- **Hyperbolic Cosine Solution Law ($a c > 0$)**: when $a c > 0$, `coshMass a c α β φ` satisfies
$2 a \ddot{m}(t) m(t) - a \dot{m}(t)^2 - c\,m(t)^2 = c (\beta^2 - \alpha^2)$ for all $t$. -/
theorem coshMass_ode_eq {a c : ℝ} (hac : 0 < a * c) (α β φ t : ℝ) :
    let m := coshMass a c α β φ
    2 * a * deriv (deriv m) t * m t - a * (deriv m t) ^ 2 - c * (m t) ^ 2 =
      c * (β ^ 2 - α ^ 2) := by
  intro m; have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at hac
  have hratio_pos : 0 < c / a := by
    rw [show c / a = (a * c) / a ^ 2 by field_simp [ha_ne]]
    exact div_pos hac (sq_pos_of_ne_zero ha_ne)
  set k := Real.sqrt (c / a)
  have hak2 : a * k ^ 2 = c := by
    dsimp only [k]; rw [Real.sq_sqrt hratio_pos.le, mul_div_cancel₀ _ ha_ne]
  have hd1 : ∀ s : ℝ, HasDerivAt m (β * k * Real.sinh (k * s + φ)) s := fun s ↦ by
    have hch := ((((hasDerivAt_id s).const_mul k).add_const φ).cosh.const_mul β).const_add α
    change HasDerivAt m _ s at hch
    exact (by dsimp; ring : β * (Real.sinh (k * id s + φ) * (k * 1)) =
      β * k * Real.sinh (k * s + φ)) ▸ hch
  have hd2 : HasDerivAt (deriv m) (β * k ^ 2 * Real.cosh (k * t + φ)) t := by
    rw [show deriv m = fun s ↦ β * k * Real.sinh (k * s + φ) from funext fun s ↦ (hd1 s).deriv]
    have hsh := (((hasDerivAt_id t).const_mul k).add_const φ).sinh.const_mul (β * k)
    exact (by dsimp; ring : β * k * (Real.cosh (k * id t + φ) * (k * 1)) =
      β * k ^ 2 * Real.cosh (k * t + φ)) ▸ hsh
  rw [hd2.deriv, (hd1 t).deriv]; dsimp only [m]; rw [coshMass_def]
  linear_combination (2 * α * β * Real.cosh (k * t + φ) + 2 * β ^ 2 * Real.cosh (k * t + φ) ^ 2 -
    β ^ 2 * Real.sinh (k * t + φ) ^ 2) * hak2 + (c * β ^ 2) * Real.cosh_sq_sub_sinh_sq (k * t + φ)

end SingleDiracValuesAndRuot

end Papers.arxiv_2605_00545
