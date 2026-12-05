module

/- Source paper attribution (adapted work):
   Adapted from: George Adu-Boahen, Troy Day, Michael J. Plank, and Amy Hurford,
   "Regional factors determine the feasibility of an elimination strategy",
   arXiv:2608.08956v1, https://arxiv.org/abs/2608.08956v1. Copyright (c) 2026
   George Adu-Boahen, Troy Day, Michael J. Plank, and Amy Hurford, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2608_08956.Defs

import PaperLib.Optimization.Control.MaximumPrinciple.Nonlinear
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Papers.arxiv_2608_08956.SwitchingCalculus
import Papers.arxiv_2608_08956.WellPosedness
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Pontryagin–KKT Bridge, Immediate Switching Times, and Global Optimal Control

Pontryagin Maximum Principle and Karush–Kuhn–Tucker bridge, canonical immediate-implementation
switching times, global optimality of single-switch bang-bang controls, and necessary bang-bang
characterization of all optimal controls under standard Lean axioms for George Adu-Boahen,
Troy Day, Michael J. Plank, and Amy Hurford, *"Regional factors determine the feasibility of an
elimination strategy"* (`arXiv:2608.08956v1`, `BMB-draft.tex`).

This module establishes:
- the bridge (`Papers.arxiv_2608_08956.exists_isPontryaginExtremal_of_optimal`) from any measurable
  optimal epidemic control pair minimizing `Papers.arxiv_2608_08956.outbreakCost` to a normalized
  (`lam₀ = 1`) `Papers.arxiv_2608_08956.IsPontryaginExtremal` and
  `Papers.arxiv_2608_08956.IsFullAdjointTrajectory`, derived by applying
  `Dynamics.pontryagin_maximum_principle_fixedHorizon` to
  `Papers.arxiv_2608_08956.localizedEpidemicField` with Mayer terminal cost `φ(x) = -x₀` and
  Mordukhovich limiting-normal cone calculus on the terminal resource half-spaces;
- the canonical immediate-implementation switching times
  `Papers.arxiv_2608_08956.travellerSwitchTime` and `Papers.arxiv_2608_08956.communitySwitchTime`,
  their strict positivity and horizon-saturation criteria, and uniqueness
  (`Papers.arxiv_2608_08956.eq_communitySwitchTime_of_bangBang_resource`) from resource exhaustion;
- Theorem 1 (`Papers.arxiv_2608_08956.immediate_bangBangControl_optimal`,
  `Papers.arxiv_2608_08956.optimal_measurable_control_bang_bang`, and
  `Papers.arxiv_2608_08956.optimal_admissible_control_bang_bang`): global optimality of the
  immediate implementation strategy over both measurable and piecewise-continuous admissible
  controls, and the single-switch bang-bang characterization of every optimal control (both almost
  everywhere on `[0, T]` and pointwise at every interior continuity point).

## Main declarations

- **Pontryagin Maximum Principle & KKT bridge**:
  `Papers.arxiv_2608_08956.exists_isPontryaginExtremal_of_optimal`.
- **Canonical immediate-implementation switching times**:
  `Papers.arxiv_2608_08956.travellerSwitchTime`, `Papers.arxiv_2608_08956.travellerSwitchTime_def`,
  `Papers.arxiv_2608_08956.travellerSwitchTime_apply`,
  `Papers.arxiv_2608_08956.travellerSwitchTime_mem_Ioc`,
  `Papers.arxiv_2608_08956.communitySwitchTime`, `Papers.arxiv_2608_08956.communitySwitchTime_def`,
  `Papers.arxiv_2608_08956.communitySwitchTime_mem_Ioc`,
  `Papers.arxiv_2608_08956.communitySwitchTime_eq_horizon_iff`,
  `Papers.arxiv_2608_08956.communitySwitchTime_lt_horizon_iff`,
  `Papers.arxiv_2608_08956.eq_communitySwitchTime_of_bangBang_resource`.
- **Global optimality & necessary characterization of optimal controls (Theorem 1)**:
  `Papers.arxiv_2608_08956.immediate_bangBangControl_optimal`,
  `Papers.arxiv_2608_08956.optimal_measurable_control_bang_bang`,
  `Papers.arxiv_2608_08956.optimal_admissible_control_bang_bang`.

## Source correspondence

Anchored to `BMB-draft.tex`, Section 3.1:
- Lines 288–310 (Equations `\label{eq:ad1}`–`\label{eq:adend}` and KKT conditions):
  `Papers.arxiv_2608_08956.exists_isPontryaginExtremal_of_optimal`.
- Theorem 1 (lines 324–336), Section 3.1.1 (lines 365–502), and Section 3.2 (line 520,
  immediate-implementation strategy):
  `Papers.arxiv_2608_08956.travellerSwitchTime`, `Papers.arxiv_2608_08956.communitySwitchTime`,
  `Papers.arxiv_2608_08956.eq_communitySwitchTime_of_bangBang_resource`,
  `Papers.arxiv_2608_08956.immediate_bangBangControl_optimal`,
  `Papers.arxiv_2608_08956.optimal_measurable_control_bang_bang`,
  `Papers.arxiv_2608_08956.optimal_admissible_control_bang_bang`.
-/

@[expose] public section

open Filter Function MeasureTheory Set Dynamics
open scoped Topology

namespace Papers.arxiv_2608_08956

/-! ### 1. Pontryagin Maximum Principle and KKT extremal bridge -/

section PontryaginBridge

private lemma epidemicCutoffRadius_nonneg_of_pos {S₀ I₁₀ I₂₀ θ p u₁max u₂max T : ℝ}
    (hT : 0 ≤ T) (hp : 0 ≤ p) (hθ : 0 ≤ θ) (hu₁ : 0 ≤ u₁max) (hu₂ : 0 ≤ u₂max)
    (hS₀ : 0 ≤ S₀) (hI₁₀ : 0 ≤ I₁₀) (hI₂₀ : 0 ≤ I₂₀) :
    0 ≤ epidemicCutoffRadius S₀ I₁₀ I₂₀ θ p u₁max u₂max T := by
  rw [epidemicCutoffRadius_apply]
  have h1 : 0 ≤ p * θ * T := mul_nonneg (mul_nonneg hp hθ) hT
  have h2 : 0 ≤ u₁max * (S₀ + I₁₀) * T := mul_nonneg (mul_nonneg hu₁ (by linarith)) hT
  have h3 : 0 ≤ θ * u₂max * T := mul_nonneg (mul_nonneg hθ hu₂) hT
  linarith

private lemma clamp_controlBox_aestronglyMeasurable {u₁max u₂max T : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu₁m : 0 ≤ u₁max) (hu₂m : 0 ≤ u₂max)
    (hu : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂) :
    ∃ u : ℝ → (Icc (0 : ℝ) u₁max × Icc (0 : ℝ) u₂max),
      AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), (u t).1.1 = u₁ t ∧ (u t).2.1 = u₂ t) := by
  rw [isMeasurableAdmissibleControl_iff] at hu
  rcases hu with ⟨hm₁, hm₂, hb₁, hb₂⟩
  let cl₁ : ℝ → Icc (0 : ℝ) u₁max := fun r ↦
    ⟨max 0 (min u₁max r), le_max_left _ _, max_le hu₁m (min_le_left _ _)⟩
  let cl₂ : ℝ → Icc (0 : ℝ) u₂max := fun r ↦
    ⟨max 0 (min u₂max r), le_max_left _ _, max_le hu₂m (min_le_left _ _)⟩
  have hcl₁ : Continuous cl₁ :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hcl₂ : Continuous cl₂ :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  refine ⟨fun t ↦ (cl₁ (u₁ t), cl₂ (u₂ t)),
    (hcl₁.comp_aestronglyMeasurable hm₁).prodMk (hcl₂.comp_aestronglyMeasurable hm₂), ?_⟩
  filter_upwards [hb₁, hb₂] with t ht₁ ht₂
  exact ⟨by dsimp [cl₁]; rw [min_eq_right ht₁.2, max_eq_right ht₁.1],
    by dsimp [cl₂]; rw [min_eq_right ht₂.2, max_eq_right ht₂.1]⟩

private lemma localizedEpidemicField_eq_of_lt {u₁max u₂max : ℝ} (β μ θ p γ R : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) (u : Icc (0 : ℝ) u₁max × Icc (0 : ℝ) u₂max)
    (hx₀ : |x 0| < R) (hx₁ : |x 1| < R) (hx₂ : |x 2| < R) :
    localizedEpidemicField β μ θ p γ R (x, u) =
      !₂[susceptibleRate β (x 0) (x 1) (x 2),
        communityInfectedRate β μ (x 0) (x 1) (x 2) u.1,
        travellerInfectedRate θ p γ (x 2) u.2,
        communityResourceRate (x 1) u.1,
        travellerResourceRate θ u.2] := by
  have hdef : localizedEpidemicField β μ θ p γ R (x, u) =
      !₂[susceptibleRate β (smoothLinearCutoff R (x 0))
          (smoothLinearCutoff R (x 1)) (smoothLinearCutoff R (x 2)),
        communityInfectedRate β μ (smoothLinearCutoff R (x 0))
          (smoothLinearCutoff R (x 1)) (smoothLinearCutoff R (x 2)) u.1,
        travellerInfectedRate θ p γ (smoothLinearCutoff R (x 2)) u.2,
        communityResourceRate (smoothLinearCutoff R (x 1)) u.1,
        travellerResourceRate θ u.2] := rfl
  rw [hdef, smoothLinearCutoff_eq_self hx₀.le, smoothLinearCutoff_eq_self hx₁.le,
    smoothLinearCutoff_eq_self hx₂.le]

private lemma ae_mem_Ioo_of_restrict_Icc {a b : ℝ} :
    ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b := by
  let E : Finset ℝ := {a, b}
  have hE : ∀ᵐ t ∂volume, t ∉ (E : Set ℝ) :=
    compl_mem_ae_iff.mpr (E.finite_toSet.measure_zero volume)
  filter_upwards [ae_restrict_of_ae hE, ae_restrict_mem measurableSet_Icc] with t htE htIcc
  simp only [E, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
    not_or] at htE
  exact ⟨htIcc.1.lt_of_ne' htE.1, htIcc.2.lt_of_ne htE.2⟩

private lemma eq_terminal_of_ac_and_ae_zero {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hac : AbsolutelyContinuousOnInterval f 0 T)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt f 0 t) :
    ∀ t ∈ Icc 0 T, f t = f T := by
  have hd' : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt f 0 t := by
    rw [uIcc_of_le hT]
    exact (ae_restrict_iff' measurableSet_Icc).mp hd
  obtain ⟨C, hC⟩ := hac.const_of_ae_hasDerivAt_zero hd'
  intro t ht
  exact (hC t (uIcc_of_le hT ▸ ht)).trans (hC T right_mem_uIcc).symm

@[simp] private lemma vec5_zero (a b c d e : ℝ) : (![a, b, c, d, e] : Fin 5 → ℝ) 0 = a := rfl
@[simp] private lemma vec5_one (a b c d e : ℝ) : (![a, b, c, d, e] : Fin 5 → ℝ) 1 = b := rfl
@[simp] private lemma vec5_two (a b c d e : ℝ) : (![a, b, c, d, e] : Fin 5 → ℝ) 2 = c := rfl
@[simp] private lemma vec5_three (a b c d e : ℝ) : (![a, b, c, d, e] : Fin 5 → ℝ) 3 = d := rfl
@[simp] private lemma vec5_four (a b c d e : ℝ) : (![a, b, c, d, e] : Fin 5 → ℝ) 4 = e := rfl

/-- **Pontryagin Maximum Principle and Karush–Kuhn–Tucker bridge**: for any measurable admissible,
resource-feasible Carathéodory epidemic trajectory minimizing
`Papers.arxiv_2608_08956.outbreakCost` on `[0, T]` under standing parameter and initial-state
positivity, there exist absolutely continuous costates `(lamS, lamI₁, lamI₂)` and nonpositive
terminal resource multipliers `(lamU₁Star, lamU₂Star)` satisfying both
`Papers.arxiv_2608_08956.IsFullAdjointTrajectory` (with normalized objective multiplier `1` and
constant resource multipliers) and `Papers.arxiv_2608_08956.IsPontryaginExtremal` with
`lam₀ = 1`. -/
theorem exists_isPontryaginExtremal_of_optimal
    {β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ : ℝ}
    {u₁Star u₂Star SStar I₁Star I₂Star U₁Star U₂Star : ℝ → ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hμ : 0 < μ) (hθ : 0 < θ)
    (hp : p ∈ Ioo 0 1) (hγ : 0 < γ)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1)
    (hU₁max : 0 < U₁max) (hU₂max : 0 < U₂max)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀)
    (hadm : IsMeasurableAdmissibleControl u₁max u₂max T u₁Star u₂Star)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
      u₁Star u₂Star SStar I₁Star I₂Star U₁Star U₂Star)
    (hfeas : IsResourceFeasible U₁max U₂max T U₁Star U₂Star)
    (hopt : ∀ u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ,
      IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂ →
      IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂ →
      IsResourceFeasible U₁max U₂max T U₁ U₂ →
      outbreakCost β T SStar I₁Star I₂Star ≤ outbreakCost β T S I₁ I₂) :
    ∃ (lamS lamI₁ lamI₂ : ℝ → ℝ) (lamU₁Star lamU₂Star : ℝ),
      IsFullAdjointTrajectory β μ γ T SStar I₁Star I₂Star u₁Star
        (fun _ ↦ 1) lamS lamI₁ lamI₂ (fun _ ↦ lamU₁Star) (fun _ ↦ lamU₂Star) ∧
      IsPontryaginExtremal β μ θ p γ u₁max u₂max U₁max U₂max T
        SStar I₁Star I₂Star U₁Star U₂Star u₁Star u₂Star
        1 lamS lamI₁ lamI₂ lamU₁Star lamU₂Star := by
  let R := epidemicCutoffRadius S₀ I₁₀ I₂₀ θ p u₁max u₂max T
  have hR_nn := epidemicCutoffRadius_nonneg_of_pos hT.le hp.1.le hθ.le hu₁max.le hu₂max.1.le
    hS₀.le hI₁₀.le hI₂₀.le
  obtain ⟨M, L, hf⟩ := exists_isRegularControlField_localizedEpidemicField
    (β := β) (μ := μ) (θ := θ) (p := p) (γ := γ) hR_nn hu₁max.le hu₂max.1.le
  obtain ⟨u_raw, hu_raw_m, hu_raw_ae⟩ :=
    clamp_controlBox_aestronglyMeasurable hu₁max.le hu₂max.1.le hadm
  let U_ctrl := Icc (0 : ℝ) u₁max × Icc (0 : ℝ) u₂max
  let u_bar : EkelandControl 0 T U_ctrl := EkelandControl.mk u_raw hu_raw_m
  let x₀ : EuclideanSpace ℝ (Fin 5) := !₂[S₀, I₁₀, I₂₀, 0, 0]
  let x_bar := controlTraj hf hT.le x₀ u_bar
  have hx_bar_prop := controlTraj_localizedEpidemicField_isCaratheodoryEpidemicTrajectory
    hT.le hβ hμ hθ hp hγ hu₁max.le ⟨hu₂max.1.le, hu₂max.2⟩ hS₀ hI₁₀ hI₂₀ hf u_bar
  have hrep_ae : u_bar.rep =ᵐ[volume.restrict (Icc 0 T)] u_raw :=
    EkelandControl.rep_mk_ae u_raw hu_raw_m
  have hu₁_ae : (fun t ↦ ((u_bar.rep t).1 : ℝ)) =ᵐ[volume.restrict (Icc 0 T)] u₁Star :=
    (hrep_ae.and hu_raw_ae).mono fun _ ⟨hr, ha⟩ ↦ by dsimp only; rw [hr]; exact ha.1
  have hu₂_ae : (fun t ↦ ((u_bar.rep t).2 : ℝ)) =ᵐ[volume.restrict (Icc 0 T)] u₂Star :=
    (hrep_ae.and hu_raw_ae).mono fun _ ⟨hr, ha⟩ ↦ by dsimp only; rw [hr]; exact ha.2
  have hubar_adm : IsMeasurableAdmissibleControl u₁max u₂max T
      (fun t ↦ ((u_bar.rep t).1 : ℝ)) (fun t ↦ ((u_bar.rep t).2 : ℝ)) := by
    rw [isMeasurableAdmissibleControl_iff]
    exact ⟨(continuous_subtype_val.comp continuous_fst).comp_aestronglyMeasurable
        u_bar.aestronglyMeasurable_rep,
      (continuous_subtype_val.comp continuous_snd).comp_aestronglyMeasurable
        u_bar.aestronglyMeasurable_rep,
      Eventually.of_forall fun t ↦ (u_bar.rep t).1.2,
      Eventually.of_forall fun t ↦ (u_bar.rep t).2.2⟩
  obtain ⟨heqS, heqI₁, heqI₂, heqU₁, heqU₂⟩ := eqOn_of_isCaratheodoryEpidemicTrajectory
    hT.le hβ hμ hθ hp hγ hu₁max.le ⟨hu₂max.1.le, hu₂max.2⟩ hS₀ hI₁₀ hI₂₀
    hubar_adm hadm hu₁_ae hu₂_ae hx_bar_prop.2 htraj
  let e₀ : EuclideanSpace ℝ (Fin 5) := EuclideanSpace.single (0 : Fin 5) (1 : ℝ)
  let φ : EuclideanSpace ℝ (Fin 5) → ℝ := fun x ↦ innerSL ℝ (-e₀) x
  have hφ_eq : ∀ x : EuclideanSpace ℝ (Fin 5), φ x = -x 0 := fun x ↦ by
    dsimp only [φ, e₀]
    simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]
  have hφ_cd : ContDiff ℝ 1 φ := (innerSL ℝ (-e₀)).contDiff
  let S_term : Fin 5 → Set ℝ := ![univ, univ, univ, Iic U₁max, Iic U₂max]
  let C_term : Set (EuclideanSpace ℝ (Fin 5)) := WithLp.ofLp ⁻¹' (Set.univ.pi S_term)
  let C : Set (WithLp 2 (EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5))) :=
    WithLp.ofLp ⁻¹' (({x₀} : Set (EuclideanSpace ℝ (Fin 5))) ×ˢ C_term)
  have hC_term_closed : IsClosed C_term := by
    refine (isClosed_set_pi fun i _ ↦ ?_).preimage (PiLp.continuous_ofLp 2 _)
    fin_cases i <;> [exact isClosed_univ; exact isClosed_univ; exact isClosed_univ;
      exact isClosed_Iic; exact isClosed_Iic]
  have hC_closed : IsClosed C :=
    (isClosed_singleton.prod hC_term_closed).preimage
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous
  have hT_mem : T ∈ Icc 0 T := right_mem_Icc.mpr hT.le
  have hfeas_rw := (isResourceFeasible_iff U₁max U₂max T U₁Star U₂Star).mp hfeas
  have hx_bar_3 : x_bar T 3 = U₁Star T := heqU₁ hT_mem
  have hx_bar_4 : x_bar T 4 = U₂Star T := heqU₂ hT_mem
  have h_feas_C : WithLp.toLp 2 (x_bar 0, x_bar T) ∈ C := by
    refine ⟨by dsimp only [x_bar]; rw [controlTraj_initial]; rfl, fun i _ ↦ ?_⟩
    fin_cases i
    · exact mem_univ _
    · exact mem_univ _
    · exact mem_univ _
    · change x_bar T 3 ≤ U₁max; rw [hx_bar_3]; exact hfeas_rw.1
    · change x_bar T 4 ≤ U₂max; rw [hx_bar_4]; exact hfeas_rw.2
  have h_opt_C : ∀ (y₀ : EuclideanSpace ℝ (Fin 5)) (u : EkelandControl 0 T U_ctrl),
      WithLp.toLp 2 (y₀, controlTraj hf hT.le y₀ u T) ∈ C →
        φ (x_bar T) ≤ φ (controlTraj hf hT.le y₀ u T) := by
    intro y₀ u hmem
    rcases hmem with ⟨hy₀_eq, hyT_mem⟩
    have hy₀ : y₀ = x₀ := hy₀_eq
    subst hy₀
    have hu_prop := controlTraj_localizedEpidemicField_isCaratheodoryEpidemicTrajectory
      hT.le hβ hμ hθ hp hγ hu₁max.le ⟨hu₂max.1.le, hu₂max.2⟩ hS₀ hI₁₀ hI₂₀ hf u
    have hu_adm_u : IsMeasurableAdmissibleControl u₁max u₂max T
        (fun t ↦ ((u.rep t).1 : ℝ)) (fun t ↦ ((u.rep t).2 : ℝ)) := by
      rw [isMeasurableAdmissibleControl_iff]
      exact ⟨(continuous_subtype_val.comp continuous_fst).comp_aestronglyMeasurable
          u.aestronglyMeasurable_rep,
        (continuous_subtype_val.comp continuous_snd).comp_aestronglyMeasurable
          u.aestronglyMeasurable_rep,
        Eventually.of_forall fun t ↦ (u.rep t).1.2,
        Eventually.of_forall fun t ↦ (u.rep t).2.2⟩
    have hu_feas : IsResourceFeasible U₁max U₂max T
        (fun t ↦ controlTraj hf hT.le x₀ u t 3) (fun t ↦ controlTraj hf hT.le x₀ u t 4) := by
      rw [isResourceFeasible_iff]
      exact ⟨hyT_mem 3 (mem_univ 3), hyT_mem 4 (mem_univ 4)⟩
    have hle := hopt _ _ _ _ _ _ _ hu_adm_u hu_prop.2 hu_feas
    rw [outbreakCost_eq_sub_susceptible htraj hT.le,
      outbreakCost_eq_sub_susceptible hu_prop.2 hT.le] at hle
    rw [hφ_eq, hφ_eq, show x_bar T 0 = SStar T from heqS hT_mem]
    linarith
  obtain ⟨lam, q, hlam_nn, hnontriv, hq_ac, hq_sol, htrans, hmax⟩ :=
    pontryagin_maximum_principle_fixedHorizon hT hf hφ_cd hC_closed x₀ u_bar h_feas_C h_opt_C
  have hgrad_φ : gradient φ (x_bar T) = -e₀ :=
    (hasGradientAt_iff_hasFDerivAt.mpr (innerSL ℝ (-e₀)).hasFDerivAt).gradient
  have htrans_term : -(q T) - lam • (-e₀) ∈
      VariationalAnalysis.innerLimitingNormalCone C_term (x_bar T) := by
    rw [ ← hgrad_φ]
    exact (VariationalAnalysis.mem_innerLimitingNormalCone_prodLp_iff.mp htrans).2
  rw [VariationalAnalysis.mem_innerLimitingNormalCone_piLp_iff] at htrans_term
  have he0_0 : e₀ 0 = 1 := by simp [e₀]
  have he0_ne : ∀ {i : Fin 5}, i ≠ 0 → e₀ i = 0 := fun hi ↦ by simp [e₀, hi]
  have hqT0 : q T 0 = lam := by
    have h0 := htrans_term 0
    rw [show S_term 0 = univ from rfl, VariationalAnalysis.innerLimitingNormalCone_univ,
      mem_singleton_iff] at h0
    change -(q T 0) - lam * (-(e₀ 0)) = 0 at h0
    rw [he0_0] at h0
    linarith
  have hqT1 : q T 1 = 0 := by
    have h1 := htrans_term 1
    rw [show S_term 1 = univ from rfl, VariationalAnalysis.innerLimitingNormalCone_univ,
      mem_singleton_iff] at h1
    change -(q T 1) - lam * (-(e₀ 1)) = 0 at h1
    rw [he0_ne (by decide)] at h1
    linarith
  have hqT2 : q T 2 = 0 := by
    have h2 := htrans_term 2
    rw [show S_term 2 = univ from rfl, VariationalAnalysis.innerLimitingNormalCone_univ,
      mem_singleton_iff] at h2
    change -(q T 2) - lam * (-(e₀ 2)) = 0 at h2
    rw [he0_ne (by decide)] at h2
    linarith
  have hqT3_kkt : q T 3 ≤ 0 ∧ q T 3 * (U₁Star T - U₁max) = 0 := by
    have h3 := htrans_term 3
    rw [show S_term 3 = Iic U₁max from rfl,
      VariationalAnalysis.mem_innerLimitingNormalCone_Iic_iff, hx_bar_3] at h3
    have hval : (-(q T) - lam • (-e₀)) 3 = -(q T 3) := by
      change -(q T 3) - lam * (-(e₀ 3)) = -(q T 3)
      rw [he0_ne (by decide)]; ring
    rw [hval] at h3
    refine ⟨by linarith [h3.2.1], ?_⟩
    rcases h3.1.lt_or_eq with hlt | heq
    · have hz : q T 3 = 0 := by linarith [h3.2.2 hlt]
      rw [hz, zero_mul]
    · rw [heq, sub_self, mul_zero]
  have hqT4_kkt : q T 4 ≤ 0 ∧ q T 4 * (U₂Star T - U₂max) = 0 := by
    have h4 := htrans_term 4
    rw [show S_term 4 = Iic U₂max from rfl,
      VariationalAnalysis.mem_innerLimitingNormalCone_Iic_iff, hx_bar_4] at h4
    have hval : (-(q T) - lam • (-e₀)) 4 = -(q T 4) := by
      change -(q T 4) - lam * (-(e₀ 4)) = -(q T 4)
      rw [he0_ne (by decide)]; ring
    rw [hval] at h4
    refine ⟨by linarith [h4.2.1], ?_⟩
    rcases h4.1.lt_or_eq with hlt | heq
    · have hz : q T 4 = 0 := by linarith [h4.2.2 hlt]
      rw [hz, zero_mul]
    · rw [heq, sub_self, mul_zero]
  obtain ⟨q', _, _, _, hq'_deriv, hq'_uniq⟩ :=
    existsUnique_controlAdjoint hf hT.le x₀ u_bar (q T)
  have hqq' : EqOn q q' (Icc 0 T) :=
    hq'_uniq q (uIcc_of_le hT.le ▸ hq_ac.continuousOn) hq_sol
  have hq_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt q (-(controlJacobian hf hT.le x₀ u_bar t).adjoint (q t)) t := by
    filter_upwards [hq'_deriv, ae_mem_Ioo_of_restrict_Icc] with t hd htIoo
    have hmem : t ∈ Icc 0 T := Ioo_subset_Icc_self htIoo
    rw [hqq' hmem]
    exact hd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Icc_mem_nhds htIoo.1 htIoo.2) hqq')
  have hq_coord_ac : ∀ i : Fin 5, AbsolutelyContinuousOnInterval (fun t ↦ q t i) 0 T := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).lipschitzWith.comp_absolutelyContinuousOnInterval hq_ac
  have hq_coord_deriv : ∀ i : Fin 5, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun s ↦ q s i)
        ((-(controlJacobian hf hT.le x₀ u_bar t).adjoint (q t)) i) t := fun i ↦
    hq_deriv.mono fun t ht ↦
      HasFDerivAt.comp_hasDerivAt t (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt ht
  have hadj_vec : ∀ t ∈ Icc 0 T,
      (controlJacobian hf hT.le x₀ u_bar t).adjoint (q t) =
        !₂[-β * (I₁Star t + I₂Star t) * (q t 0 - q t 1),
          -β * SStar t * (q t 0 - q t 1) - (μ + (u_bar.rep t).1) * q t 1 +
            (u_bar.rep t).1 * q t 3,
          -β * SStar t * (q t 0 - q t 1) - γ * q t 2,
          0,
          0] := fun t ht ↦ by
    have hlt := hx_bar_prop.1 t ht
    rw [controlJacobian_def, fderiv_localizedEpidemicField_adjoint_eq _ _ _ hlt.1 hlt.2.1 hlt.2.2,
      show controlTraj hf hT.le x₀ u_bar t 0 = SStar t from heqS ht,
      show controlTraj hf hT.le x₀ u_bar t 1 = I₁Star t from heqI₁ ht,
      show controlTraj hf hT.le x₀ u_bar t 2 = I₂Star t from heqI₂ ht]
  have hq3_const : ∀ t ∈ Icc 0 T, q t 3 = q T 3 :=
    eq_terminal_of_ac_and_ae_zero hT.le (hq_coord_ac 3)
      ((hq_coord_deriv 3).and (ae_restrict_mem measurableSet_Icc) |>.mono fun t ⟨hd, ht⟩ ↦
        hd.congr_deriv (by rw [PiLp.neg_apply, hadj_vec t ht]; simp))
  let lamS0 : ℝ → ℝ := fun t ↦ q t 0 - lam
  let lamI₁0 : ℝ → ℝ := fun t ↦ q t 1
  let lamI₂0 : ℝ → ℝ := fun t ↦ q t 2
  let lamU₁0 : ℝ := q T 3
  let lamU₂0 : ℝ := q T 4
  have hq4_const : ∀ t ∈ Icc 0 T, q t 4 = q T 4 :=
    eq_terminal_of_ac_and_ae_zero hT.le (hq_coord_ac 4)
      ((hq_coord_deriv 4).and (ae_restrict_mem measurableSet_Icc) |>.mono fun t ⟨hd, ht⟩ ↦
        hd.congr_deriv (by rw [PiLp.neg_apply, hadj_vec t ht]; simp))
  have hntriv0 : lam ≠ 0 ∨ lamU₁0 ≠ 0 ∨ lamU₂0 ≠ 0 ∨
      ∃ t ∈ Icc 0 T, lamS0 t ≠ 0 ∨ lamI₁0 t ≠ 0 ∨ lamI₂0 t ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨hlam0, hU₁0, hU₂0, _⟩
    have hqT_zero : q T = 0 := by
      apply PiLp.ext; intro i
      fin_cases i
      · change q T 0 = 0; rw [hqT0, hlam0]
      · exact hqT1
      · exact hqT2
      · exact hU₁0
      · exact hU₂0
    exact hnontriv (by rw [hlam0, hqT_zero, norm_zero, add_zero])
  have hext0 : IsPontryaginExtremal β μ θ p γ u₁max u₂max U₁max U₂max T
      SStar I₁Star I₂Star U₁Star U₂Star u₁Star u₂Star
      lam lamS0 lamI₁0 lamI₂0 lamU₁0 lamU₂0 := by
    rw [isPontryaginExtremal_iff]
    have hlam_const_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ lam) 0 T :=
      (LipschitzWith.const lam).lipschitzOnWith.absolutelyContinuousOnInterval
    refine ⟨hlam_nn, hntriv0, (hq_coord_ac 0).sub hlam_const_ac, hq_coord_ac 1, hq_coord_ac 2,
      ?_, by dsimp [lamS0]; linarith [hqT0], hqT1, hqT2,
      hqT3_kkt.1, hqT3_kkt.2, hqT4_kkt.1, hqT4_kkt.2, ?_⟩
    · filter_upwards [hq_coord_deriv 0, hq_coord_deriv 1, hq_coord_deriv 2, hu₁_ae,
        ae_restrict_mem measurableSet_Icc] with t hd0 hd1 hd2 hu1t ht
      have hpsi : costatePsi lam (lamS0 t) (lamI₁0 t) = q t 0 - q t 1 := by
        simp only [costatePsi_apply, lamS0, lamI₁0]; ring
      refine ⟨?_, ?_, ?_⟩
      · refine (hd0.sub (hasDerivAt_const t lam)).congr_deriv ?_
        rw [PiLp.neg_apply, hadj_vec t ht, hpsi]
        simp only [vec5_zero]; ring
      · refine hd1.congr_deriv ?_
        rw [PiLp.neg_apply, hadj_vec t ht, hq3_const t ht, hu1t, hpsi]
        simp only [vec5_one, lamI₁0, lamU₁0]; ring
      · refine hd2.congr_deriv ?_
        rw [PiLp.neg_apply, hadj_vec t ht, hpsi]
        simp only [vec5_two, lamI₂0]; ring
    · rw [isMeasurableAdmissibleControl_iff] at hadm
      filter_upwards [hmax, hu₁_ae, hu₂_ae, hadm.2.2.1, hadm.2.2.2,
        ae_restrict_mem measurableSet_Icc] with t hm hu1t hu2t hb1 hb2 ht v₁ hv₁ v₂ hv₂
      have hinner : ∀ w : U_ctrl,
          inner ℝ (q t) (localizedEpidemicField β μ θ p γ R (x_bar t, w)) =
            epidemicHamiltonian β μ θ p γ (SStar t) (I₁Star t) (I₂Star t) w.1.1 w.2.1
              lam (lamS0 t) (lamI₁0 t) (lamI₂0 t) lamU₁0 lamU₂0 := fun w ↦ by
        have hlt := hx_bar_prop.1 t ht
        rw [localizedEpidemicField_eq_of_lt β μ θ p γ R (x_bar t) w hlt.1 hlt.2.1 hlt.2.2,
          show x_bar t 0 = SStar t from heqS ht,
          show x_bar t 1 = I₁Star t from heqI₁ ht,
          show x_bar t 2 = I₂Star t from heqI₂ ht]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_five,
          vec5_zero, vec5_one, vec5_two, vec5_three, vec5_four,
          susceptibleRate_apply, communityInfectedRate_apply, travellerInfectedRate_apply,
          communityResourceRate_apply, travellerResourceRate_apply, epidemicHamiltonian_apply,
          costatePsi_apply, hq3_const t ht, hq4_const t ht,
          lamS0, lamI₁0, lamI₂0, lamU₁0, lamU₂0]
        ring
      have hle := hm (⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩)
      rw [hinner (⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩), hinner (u_bar.rep t), hu1t, hu2t] at hle
      exact hle
  have hlam_pos : 0 < lam := lam0_pos_of_isPontryaginExtremal hβ hθ hp hu₁max hu₂max
    hU₁max hU₂max hS₀ hI₁₀ hI₂₀ hT htraj hadm hext0
  have hext1 := isPontryaginExtremal_normalize_lam0 hlam_pos.ne' hext0
  have hext1_rw := (isPontryaginExtremal_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
    hext1
  have hac_const : ∀ c : ℝ, AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) 0 T := fun c ↦
    (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  have hfull : IsFullAdjointTrajectory β μ γ T SStar I₁Star I₂Star u₁Star
      (fun _ ↦ 1) (fun t ↦ lam⁻¹ * lamS0 t) (fun t ↦ lam⁻¹ * lamI₁0 t)
      (fun t ↦ lam⁻¹ * lamI₂0 t) (fun _ ↦ lam⁻¹ * lamU₁0) (fun _ ↦ lam⁻¹ * lamU₂0) := by
    rw [isFullAdjointTrajectory_iff]
    refine ⟨hac_const 1, hext1_rw.2.2.1, hext1_rw.2.2.2.1, hext1_rw.2.2.2.2.1,
      hac_const (lam⁻¹ * lamU₁0), hac_const (lam⁻¹ * lamU₂0), ?_⟩
    filter_upwards [hext1_rw.2.2.2.2.2.1] with t hd
    exact ⟨hd.1, hd.2.1, hd.2.2, hasDerivAt_const t _, hasDerivAt_const t _, hasDerivAt_const t _⟩
  exact ⟨_, _, _, _, _, hfull, hext1⟩

end PontryaginBridge

/-! ### 2. Canonical immediate-implementation switching times -/

section CanonicalSwitchingTimes

/-- Canonical immediate-implementation switching time `min T (U₂max / (θ * u₂max))` for the
traveller quarantine/isolation control `u₂`. -/
noncomputable def travellerSwitchTime (θ u₂max U₂max T : ℝ) : ℝ :=
  min T (U₂max / (θ * u₂max))

/-- Definitional unfolding of `Papers.arxiv_2608_08956.travellerSwitchTime`. -/
theorem travellerSwitchTime_def (θ u₂max U₂max T : ℝ) :
    travellerSwitchTime θ u₂max U₂max T = min T (U₂max / (θ * u₂max)) := rfl

@[simp, grind =]
theorem travellerSwitchTime_apply (θ u₂max U₂max T : ℝ) :
    travellerSwitchTime θ u₂max U₂max T = min T (U₂max / (θ * u₂max)) := rfl

/-- Strict positivity and horizon bound `travellerSwitchTime θ u₂max U₂max T ∈ (0, T]` when
`0 < θ`, `0 < u₂max`, `0 < U₂max`, and `0 < T`. -/
theorem travellerSwitchTime_mem_Ioc {θ u₂max U₂max T : ℝ}
    (hθ : 0 < θ) (hu₂max : 0 < u₂max) (hU₂max : 0 < U₂max) (hT : 0 < T) :
    travellerSwitchTime θ u₂max U₂max T ∈ Ioc 0 T :=
  ⟨lt_min hT (div_pos hU₂max (mul_pos hθ hu₂max)), min_le_left _ _⟩

/-- Canonical immediate-implementation switching time for the community test-trace-isolate control
`u₁`: the unique time in `[0, T]` at which cumulative community resource consumption `U₁` along the
trajectory driven by `(fun _ ↦ u₁max, bangBangControl u₂max (travellerSwitchTime θ u₂max U₂max T))`
reaches `U₁max`, or `T` if `U₁(T) ≤ U₁max`. -/
noncomputable def communitySwitchTime
    (β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ : ℝ) : ℝ :=
  sInf (insert T {t ∈ Icc 0 T |
    ∃ S I₁ I₂ U₁ U₂ : ℝ → ℝ,
      IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
        (fun _ ↦ u₁max) (bangBangControl u₂max (travellerSwitchTime θ u₂max U₂max T))
        S I₁ I₂ U₁ U₂ ∧
      U₁max ≤ U₁ t})

/-- Definitional unfolding of `Papers.arxiv_2608_08956.communitySwitchTime`. -/
theorem communitySwitchTime_def (β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ : ℝ) :
    communitySwitchTime β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ =
      sInf (insert T {t ∈ Icc 0 T |
        ∃ S I₁ I₂ U₁ U₂ : ℝ → ℝ,
          IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
            (fun _ ↦ u₁max) (bangBangControl u₂max (travellerSwitchTime θ u₂max U₂max T))
            S I₁ I₂ U₁ U₂ ∧
          U₁max ≤ U₁ t}) := rfl

private lemma isAdmissibleControl_const_bangBang {u₁max u₂max T τ₂ : ℝ}
    (hu₁max : 0 ≤ u₁max) (hu₂max : 0 ≤ u₂max) :
    IsAdmissibleControl u₁max u₂max T (fun _ ↦ u₁max) (bangBangControl u₂max τ₂) := by
  rw [isAdmissibleControl_iff]
  exact ⟨isPiecewiseContinuousOn_const u₁max 0 T,
    isPiecewiseContinuousOn_bangBangControl u₂max τ₂ 0 T,
    fun _ _ ↦ ⟨hu₁max, le_rfl⟩,
    fun _ _ ↦ bangBangControl_mem_Icc hu₂max⟩

private lemma communitySwitchTime_characterization
    {β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ : ℝ}
    {Sm I₁m I₂m U₁m U₂m : ℝ → ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hμ : 0 < μ) (hθ : 0 < θ)
    (hp : p ∈ Ioo 0 1) (hγ : 0 < γ)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1) (hU₁max : 0 < U₁max)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀)
    (htraj_m : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
      (fun _ ↦ u₁max) (bangBangControl u₂max (travellerSwitchTime θ u₂max U₂max T))
      Sm I₁m I₂m U₁m U₂m) :
    let τ₁ := communitySwitchTime β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀
    τ₁ ∈ Ioc 0 T ∧
      StrictMonoOn U₁m (Icc 0 T) ∧
      (U₁m T ≤ U₁max → τ₁ = T) ∧
      (U₁max < U₁m T → τ₁ < T ∧ U₁m τ₁ = U₁max) := by
  intro τ₁
  have hadm_m : IsMeasurableAdmissibleControl u₁max u₂max T
      (fun _ ↦ u₁max) (bangBangControl u₂max (travellerSwitchTime θ u₂max U₂max T)) :=
    (isAdmissibleControl_const_bangBang hu₁max.le hu₂max.1.le).isMeasurableAdmissibleControl hT.le
  have hstrict : StrictMonoOn U₁m (Icc 0 T) :=
    strictMonoOn_communityResource_of_eq_max htraj_m hadm_m hT.le hβ.le hp.1.le hθ.le
      hu₁max hu₂max.2.le hS₀ hI₁₀ hI₂₀ EventuallyEq.rfl
  have htraj_rw := (isCaratheodoryEpidemicTrajectory_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp htraj_m
  have hU₁m0 : U₁m 0 = 0 := htraj_rw.2.2.2.1
  have hU₁m_cont : ContinuousOn U₁m (Icc 0 T) :=
    uIcc_of_le hT.le ▸ htraj_rw.2.2.2.2.2.2.2.2.1.continuousOn
  have hset_eq : {t ∈ Icc 0 T |
      ∃ S I₁ I₂ U₁ U₂ : ℝ → ℝ,
        IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
          (fun _ ↦ u₁max) (bangBangControl u₂max (travellerSwitchTime θ u₂max U₂max T))
          S I₁ I₂ U₁ U₂ ∧
        U₁max ≤ U₁ t} = {t ∈ Icc 0 T | U₁max ≤ U₁m t} := by
    ext t
    simp only [mem_ofPred_eq, and_congr_right_iff]
    intro ht
    constructor
    · rintro ⟨S, I₁, I₂, U₁, U₂, htr, hle⟩
      have heq := (eqOn_of_isCaratheodoryEpidemicTrajectory hT.le hβ hμ hθ hp hγ hu₁max.le
        ⟨hu₂max.1.le, hu₂max.2⟩ hS₀ hI₁₀ hI₂₀ hadm_m hadm_m EventuallyEq.rfl EventuallyEq.rfl
        htr htraj_m).2.2.2.1 ht
      rwa [← heq]
    · exact fun hle ↦ ⟨Sm, I₁m, I₂m, U₁m, U₂m, htraj_m, hle⟩
  have hτ₁_eq : τ₁ = sInf (insert T {t ∈ Icc 0 T | U₁max ≤ U₁m t}) := by
    dsimp only [τ₁]; rw [communitySwitchTime_def, hset_eq]
  rcases le_or_gt (U₁m T) U₁max with hle | hgt
  · have hins_singleton : insert T {t ∈ Icc 0 T | U₁max ≤ U₁m t} = {T} := by
      ext t
      simp only [mem_insert_iff, mem_ofPred_eq, mem_Icc, mem_singleton_iff]
      refine ⟨?_, fun h ↦ Or.inl h⟩
      rintro (rfl | ⟨⟨ht0, htT⟩, hU⟩)
      · rfl
      · by_contra hne
        have hlt : U₁m t < U₁m T := hstrict ⟨ht0, htT⟩ ⟨hT.le, le_rfl⟩ (htT.lt_of_ne hne)
        linarith
    have hτ_T : τ₁ = T := by rw [hτ₁_eq, hins_singleton, csInf_singleton]
    refine ⟨by rw [hτ_T]; exact ⟨hT, le_rfl⟩, hstrict, fun _ ↦ hτ_T,
      fun h ↦ absurd h (not_lt_of_ge hle)⟩
  · have hmem_iv : U₁max ∈ Icc (U₁m 0) (U₁m T) := ⟨by linarith [hU₁m0], hgt.le⟩
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc hT.le hU₁m_cont hmem_iv
    have ht₀_pos : 0 < t₀ := ht₀_mem.1.lt_of_ne' fun h0 ↦ by linarith [h0 ▸ ht₀_eq, hU₁m0]
    have ht₀_lt_T : t₀ < T := ht₀_mem.2.lt_of_ne fun hT' ↦ by linarith [hT' ▸ ht₀_eq]
    have hins_Icc : insert T {t ∈ Icc 0 T | U₁max ≤ U₁m t} = Icc t₀ T := by
      ext t
      simp only [mem_insert_iff, mem_ofPred_eq, mem_Icc]
      constructor
      · rintro (rfl | ⟨⟨ht0, htT⟩, hU⟩)
        · exact ⟨ht₀_lt_T.le, le_rfl⟩
        · refine ⟨?_, htT⟩
          by_contra hlt
          have hltU : U₁m t < U₁m t₀ := hstrict ⟨ht0, htT⟩ ht₀_mem (not_le.mp hlt)
          linarith
      · rintro ⟨htt₀, htT⟩
        refine Or.inr ⟨⟨ht₀_mem.1.trans htt₀, htT⟩, ?_⟩
        rw [← ht₀_eq]
        exact hstrict.monotoneOn ht₀_mem ⟨ht₀_mem.1.trans htt₀, htT⟩ htt₀
    have hτ_t₀ : τ₁ = t₀ := by rw [hτ₁_eq, hins_Icc, csInf_Icc ht₀_lt_T.le]
    refine ⟨by rw [hτ_t₀]; exact ⟨ht₀_pos, ht₀_lt_T.le⟩, hstrict,
      fun h ↦ absurd h (not_le_of_gt hgt),
      fun _ ↦ ⟨by rw [hτ_t₀]; exact ht₀_lt_T, by rw [hτ_t₀]; exact ht₀_eq⟩⟩

/-- Strict positivity and horizon bound `communitySwitchTime ... ∈ (0, T]` under standing parameter
and initial-state positivity. -/
theorem communitySwitchTime_mem_Ioc
    {β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hμ : 0 < μ) (hθ : 0 < θ)
    (hp : p ∈ Ioo 0 1) (hγ : 0 < γ)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1) (hU₁max : 0 < U₁max)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) :
    communitySwitchTime β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ ∈ Ioc 0 T := by
  have hadm_m : IsMeasurableAdmissibleControl u₁max u₂max T
      (fun _ ↦ u₁max) (bangBangControl u₂max (travellerSwitchTime θ u₂max U₂max T)) :=
    (isAdmissibleControl_const_bangBang hu₁max.le hu₂max.1.le).isMeasurableAdmissibleControl hT.le
  obtain ⟨Sm, I₁m, I₂m, U₁m, U₂m, htraj_m⟩ := exists_isCaratheodoryEpidemicTrajectory
    hT.le hβ hμ hθ hp hγ hu₁max.le ⟨hu₂max.1.le, hu₂max.2⟩ hS₀ hI₁₀ hI₂₀ hadm_m
  exact (communitySwitchTime_characterization hT hβ hμ hθ hp hγ hu₁max hu₂max hU₁max
    hS₀ hI₁₀ hI₂₀ htraj_m).1

/-- Along any Carathéodory trajectory `(Sm, I₁m, I₂m, U₁m, U₂m)` driven by
`(fun _ ↦ u₁max, bangBangControl u₂max (travellerSwitchTime θ u₂max U₂max T))`,
`communitySwitchTime = T` if and only if `U₁m T ≤ U₁max`. -/
theorem communitySwitchTime_eq_horizon_iff
    {β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ : ℝ}
    {Sm I₁m I₂m U₁m U₂m : ℝ → ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hμ : 0 < μ) (hθ : 0 < θ)
    (hp : p ∈ Ioo 0 1) (hγ : 0 < γ)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1) (hU₁max : 0 < U₁max)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀)
    (htraj_m : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
      (fun _ ↦ u₁max) (bangBangControl u₂max (travellerSwitchTime θ u₂max U₂max T))
      Sm I₁m I₂m U₁m U₂m) :
    communitySwitchTime β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ = T ↔ U₁m T ≤ U₁max := by
  obtain ⟨_, _, hle, hgt⟩ := communitySwitchTime_characterization hT hβ hμ hθ hp hγ
    hu₁max hu₂max hU₁max hS₀ hI₁₀ hI₂₀ htraj_m
  exact ⟨fun heq ↦ le_of_not_gt fun h ↦ (hgt h).1.ne heq, hle⟩

/-- Along any Carathéodory trajectory `(Sm, I₁m, I₂m, U₁m, U₂m)` driven by
`(fun _ ↦ u₁max, bangBangControl u₂max (travellerSwitchTime θ u₂max U₂max T))`,
`communitySwitchTime < T` if and only if `U₁max < U₁m T`. -/
theorem communitySwitchTime_lt_horizon_iff
    {β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ : ℝ}
    {Sm I₁m I₂m U₁m U₂m : ℝ → ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hμ : 0 < μ) (hθ : 0 < θ)
    (hp : p ∈ Ioo 0 1) (hγ : 0 < γ)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1) (hU₁max : 0 < U₁max)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀)
    (htraj_m : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
      (fun _ ↦ u₁max) (bangBangControl u₂max (travellerSwitchTime θ u₂max U₂max T))
      Sm I₁m I₂m U₁m U₂m) :
    communitySwitchTime β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ < T ↔ U₁max < U₁m T := by
  obtain ⟨hmem, _, hle, hgt⟩ := communitySwitchTime_characterization hT hβ hμ hθ hp hγ
    hu₁max hu₂max hU₁max hS₀ hI₁₀ hI₂₀ htraj_m
  exact ⟨fun hlt ↦ lt_of_not_ge fun h ↦ hlt.ne (hle h), fun h ↦ (hgt h).1⟩

private lemma isCaratheodoryEpidemicTrajectory_restrict
    {β μ θ p γ T τ S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (hτ : τ ∈ Icc 0 T)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂) :
    IsCaratheodoryEpidemicTrajectory β μ θ p γ τ S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂ := by
  have hT : 0 ≤ T := hτ.1.trans hτ.2
  have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ.2
  have hsub_u : uIcc 0 τ ⊆ uIcc 0 T := by rwa [uIcc_of_le hτ.1, uIcc_of_le hT]
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj ⊢
  rcases htraj with ⟨hS0, hI₁0, hI₂0, hU₁0, hU₂0, haS, haI₁, haI₂, haU₁, haU₂, hd⟩
  exact ⟨hS0, hI₁0, hI₂0, hU₁0, hU₂0, haS.mono hsub_u, haI₁.mono hsub_u, haI₂.mono hsub_u,
    haU₁.mono hsub_u, haU₂.mono hsub_u, ae_restrict_of_ae_restrict_of_subset hsub hd⟩

private lemma bangBang_communityResource_eq_at_switch
    {β μ θ p γ u₁max u₂max T τ₁ τ₂ S₀ I₁₀ I₂₀ : ℝ}
    {S I₁ I₂ U₁ U₂ Sm I₁m I₂m U₁m U₂m : ℝ → ℝ}
    (hβ : 0 < β) (hμ : 0 < μ) (hθ : 0 < θ) (hp : p ∈ Ioo 0 1) (hγ : 0 < γ)
    (hu₁max : 0 ≤ u₁max) (hu₂max : u₂max ∈ Ico 0 1)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀)
    (hτ₁ : τ₁ ∈ Icc 0 T)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
      (bangBangControl u₁max τ₁) (bangBangControl u₂max τ₂) S I₁ I₂ U₁ U₂)
    (htraj_m : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
      (fun _ ↦ u₁max) (bangBangControl u₂max τ₂) Sm I₁m I₂m U₁m U₂m) :
    (∀ t ∈ Icc 0 τ₁, U₁ t = U₁m t) ∧ (∀ t ∈ Icc τ₁ T, U₁ t = U₁m τ₁) := by
  have hT : 0 ≤ T := hτ₁.1.trans hτ₁.2
  have hadm : IsMeasurableAdmissibleControl u₁max u₂max T
      (bangBangControl u₁max τ₁) (bangBangControl u₂max τ₂) :=
    (isAdmissibleControl_bangBangControl hu₁max hu₂max.1).isMeasurableAdmissibleControl hT
  have hadm_τ₁ : IsMeasurableAdmissibleControl u₁max u₂max τ₁
      (bangBangControl u₁max τ₁) (bangBangControl u₂max τ₂) :=
    (isAdmissibleControl_bangBangControl hu₁max hu₂max.1).isMeasurableAdmissibleControl hτ₁.1
  have hadm_m_τ₁ : IsMeasurableAdmissibleControl u₁max u₂max τ₁
      (fun _ ↦ u₁max) (bangBangControl u₂max τ₂) :=
    (isAdmissibleControl_const_bangBang hu₁max hu₂max.1).isMeasurableAdmissibleControl hτ₁.1
  have hae_τ₁ : bangBangControl u₁max τ₁ =ᵐ[volume.restrict (Icc 0 τ₁)] fun _ ↦ u₁max := by
    have hne : ∀ᵐ t ∂volume, t ≠ τ₁ := compl_mem_ae_iff.mpr (measure_singleton τ₁)
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Icc] with t hne' ht
    exact bangBangControl_of_lt (ht.2.lt_of_ne hne')
  have heq_left : EqOn U₁ U₁m (Icc 0 τ₁) :=
    (eqOn_of_isCaratheodoryEpidemicTrajectory hτ₁.1 hβ hμ hθ hp hγ hu₁max hu₂max hS₀ hI₁₀ hI₂₀
      hadm_τ₁ hadm_m_τ₁ hae_τ₁ EventuallyEq.rfl
      (isCaratheodoryEpidemicTrajectory_restrict hτ₁ htraj)
      (isCaratheodoryEpidemicTrajectory_restrict hτ₁ htraj_m)).2.2.2.1
  have hU₁τ₁ : U₁ τ₁ = U₁m τ₁ := heq_left ⟨hτ₁.1, le_rfl⟩
  obtain ⟨hcS, hcI₁, hcI₂, _, _, hint⟩ :=
    (isCaratheodoryEpidemicTrajectory_iff_integral hT hadm).mp htraj
  have hiU₁ := (integrableOn_epidemicRates β μ θ p γ hadm hcS hcI₁ hcI₂).2.2.2.1
  refine ⟨heq_left, fun t ht ↦ ?_⟩
  have ht_Icc : t ∈ Icc 0 T := ⟨hτ₁.1.trans ht.1, ht.2⟩
  have hii1 : IntervalIntegrable
      (fun s ↦ communityResourceRate (I₁ s) (bangBangControl u₁max τ₁ s)) volume 0 τ₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ₁.1).mpr
      (hiU₁.mono_set (Icc_subset_Icc_right hτ₁.2))
  have hii2 : IntervalIntegrable
      (fun s ↦ communityResourceRate (I₁ s) (bangBangControl u₁max τ₁ s)) volume τ₁ t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hiU₁.mono_set (Icc_subset_Icc hτ₁.1 ht.2))
  have hzero_tail : (∫ s in τ₁..t,
      communityResourceRate (I₁ s) (bangBangControl u₁max τ₁ s)) = 0 := by
    have hcongr : EqOn (fun s ↦ communityResourceRate (I₁ s) (bangBangControl u₁max τ₁ s))
        (fun _ ↦ 0) (uIoc τ₁ t) := fun s hs ↦ by
      rw [uIoc_of_le ht.1] at hs
      simp [communityResourceRate_apply, bangBangControl_of_ge hs.1.le]
    rw [intervalIntegral.integral_congr_ae (Eventually.of_forall hcongr),
      intervalIntegral.integral_zero]
  rw [← hU₁τ₁, (hint t ht_Icc).2.2.2.1, (hint τ₁ hτ₁).2.2.2.1,
    ← intervalIntegral.integral_add_adjacent_intervals hii1 hii2, hzero_tail, add_zero]

private lemma bangBang_travellerResource_eq
    {β μ θ p γ u₁max u₂max T τ₂ S₀ I₁₀ I₂₀ : ℝ}
    {u₁ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ₂ : τ₂ ∈ Icc 0 T)
    (hadm : IsMeasurableAdmissibleControl u₁max u₂max T u₁ (bangBangControl u₂max τ₂))
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
      u₁ (bangBangControl u₂max τ₂) S I₁ I₂ U₁ U₂) :
    U₂ τ₂ = θ * u₂max * τ₂ ∧ U₂ T = θ * u₂max * τ₂ := by
  obtain ⟨hcS, hcI₁, hcI₂, _, _, hint⟩ :=
    (isCaratheodoryEpidemicTrajectory_iff_integral hT hadm).mp htraj
  have hiU₂ := (integrableOn_epidemicRates β μ θ p γ hadm hcS hcI₁ hcI₂).2.2.2.2
  have h_at_τ₂ : U₂ τ₂ = θ * u₂max * τ₂ := by
    rw [(hint τ₂ hτ₂).2.2.2.2]
    have hne : ∀ᵐ s ∂volume, s ≠ τ₂ := compl_mem_ae_iff.mpr (measure_singleton τ₂)
    have hcongr : ∀ᵐ s, s ∈ uIoc 0 τ₂ →
        travellerResourceRate θ (bangBangControl u₂max τ₂ s) = θ * u₂max := by
      rw [uIoc_of_le hτ₂.1]
      filter_upwards [hne] with s hne' hs
      rw [travellerResourceRate_apply, bangBangControl_of_lt (hs.2.lt_of_ne hne')]
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, mul_comm]
  refine ⟨h_at_τ₂, ?_⟩
  have hii1 : IntervalIntegrable
      (fun s ↦ travellerResourceRate θ (bangBangControl u₂max τ₂ s)) volume 0 τ₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ₂.1).mpr
      (hiU₂.mono_set (Icc_subset_Icc_right hτ₂.2))
  have hii2 : IntervalIntegrable
      (fun s ↦ travellerResourceRate θ (bangBangControl u₂max τ₂ s)) volume τ₂ T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ₂.2).mpr
      (hiU₂.mono_set (Icc_subset_Icc_left hτ₂.1))
  have hzero_tail : (∫ s in τ₂..T,
      travellerResourceRate θ (bangBangControl u₂max τ₂ s)) = 0 := by
    have hcongr : EqOn (fun s ↦ travellerResourceRate θ (bangBangControl u₂max τ₂ s))
        (fun _ ↦ 0) (uIoc τ₂ T) := fun s hs ↦ by
      rw [uIoc_of_le hτ₂.2] at hs
      simp [travellerResourceRate_apply, bangBangControl_of_ge hs.1.le]
    rw [intervalIntegral.integral_congr_ae (Eventually.of_forall hcongr),
      intervalIntegral.integral_zero]
  rw [← h_at_τ₂, (hint T ⟨hT, le_rfl⟩).2.2.2.2, (hint τ₂ hτ₂).2.2.2.2,
    ← intervalIntegral.integral_add_adjacent_intervals hii1 hii2, hzero_tail, add_zero]

/-- **Uniqueness of `communitySwitchTime` from terminal resource feasibility and
complementary slackness**: if `τ₁ ∈ [0, T]` drives a Carathéodory epidemic trajectory under
`(bangBangControl u₁max τ₁, bangBangControl u₂max (travellerSwitchTime θ u₂max U₂max T))`
satisfying `U₁ T ≤ U₁max` and `(τ₁ < T → U₁ T = U₁max)`, then `τ₁` equals
`communitySwitchTime β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀`. -/
theorem eq_communitySwitchTime_of_bangBang_resource
    {β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ τ₁ : ℝ}
    {S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hμ : 0 < μ) (hθ : 0 < θ)
    (hp : p ∈ Ioo 0 1) (hγ : 0 < γ)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1) (hU₁max : 0 < U₁max)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀)
    (hτ₁ : τ₁ ∈ Icc 0 T)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
      (bangBangControl u₁max τ₁)
      (bangBangControl u₂max (travellerSwitchTime θ u₂max U₂max T)) S I₁ I₂ U₁ U₂)
    (hU₁_le : U₁ T ≤ U₁max)
    (hU₁_sat : τ₁ < T → U₁ T = U₁max) :
    τ₁ = communitySwitchTime β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ := by
  have hadm_m : IsMeasurableAdmissibleControl u₁max u₂max T
      (fun _ ↦ u₁max) (bangBangControl u₂max (travellerSwitchTime θ u₂max U₂max T)) :=
    (isAdmissibleControl_const_bangBang hu₁max.le hu₂max.1.le).isMeasurableAdmissibleControl hT.le
  obtain ⟨Sm, I₁m, I₂m, U₁m, U₂m, htraj_m⟩ := exists_isCaratheodoryEpidemicTrajectory
    hT.le hβ hμ hθ hp hγ hu₁max.le ⟨hu₂max.1.le, hu₂max.2⟩ hS₀ hI₁₀ hI₂₀ hadm_m
  obtain ⟨hτStar_mem, hstrict, hle_T, hgt_T⟩ := communitySwitchTime_characterization
    hT hβ hμ hθ hp hγ hu₁max hu₂max hU₁max hS₀ hI₁₀ hI₂₀ htraj_m
  have hU₁T_eq : U₁ T = U₁m τ₁ :=
    (bangBang_communityResource_eq_at_switch hβ hμ hθ hp hγ hu₁max.le ⟨hu₂max.1.le, hu₂max.2⟩
      hS₀ hI₁₀ hI₂₀ hτ₁ htraj htraj_m).2 T ⟨hτ₁.2, le_rfl⟩
  rcases hτ₁.2.eq_or_lt with rfl | hlt
  · exact (hle_T (hU₁T_eq ▸ hU₁_le)).symm
  · have hU₁m_τ₁ : U₁m τ₁ = U₁max := hU₁T_eq ▸ hU₁_sat hlt
    have hU₁max_lt : U₁max < U₁m T := hU₁m_τ₁ ▸ hstrict hτ₁ ⟨hT.le, le_rfl⟩ hlt
    obtain ⟨_, hU₁m_τStar⟩ := hgt_T hU₁max_lt
    exact hstrict.injOn hτ₁ (Ioc_subset_Icc_self hτStar_mem) (hU₁m_τ₁.trans hU₁m_τStar.symm)

end CanonicalSwitchingTimes

/-! ### 3. Global optimality and necessary characterization of optimal controls -/

section GlobalOptimality

private lemma isCaratheodoryEpidemicTrajectory_congr_ae
    {β μ θ p γ T S₀ I₁₀ I₂₀ : ℝ} {u₁ u₂ v₁ v₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hu₁ : u₁ =ᵐ[volume.restrict (Icc 0 T)] v₁)
    (hu₂ : u₂ =ᵐ[volume.restrict (Icc 0 T)] v₂) :
    IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ v₁ v₂ S I₁ I₂ U₁ U₂ := by
  rw [isCaratheodoryEpidemicTrajectory_iff] at htraj ⊢
  rcases htraj with ⟨hS0, hI₁0, hI₂0, hU₁0, hU₂0, haS, haI₁, haI₂, haU₁, haU₂, hd⟩
  refine ⟨hS0, hI₁0, hI₂0, hU₁0, hU₂0, haS, haI₁, haI₂, haU₁, haU₂, ?_⟩
  filter_upwards [hd, hu₁, hu₂] with t ht h1 h2
  exact ⟨ht.1, h1 ▸ ht.2.1, h2 ▸ ht.2.2.1, h1 ▸ ht.2.2.2.1, h2 ▸ ht.2.2.2.2⟩

private lemma eq_of_ae_eq_bangBangControl_of_continuousAt
    {u : ℝ → ℝ} {uMax T τ t : ℝ} (hτ : τ ∈ Icc 0 T)
    (hae : u =ᵐ[volume.restrict (Icc 0 T)] bangBangControl uMax τ)
    (ht : t ∈ Ioo 0 T) (hcont : ContinuousAt u t) :
    (t < τ → u t = uMax) ∧ (τ < t → u t = 0) := by
  have hzero_meas : volume.restrict (Icc 0 T) {s | u s ≠ bangBangControl uMax τ s} = 0 := by
    rwa [Filter.EventuallyEq, ae_iff] at hae
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · by_contra hne
    have hnhds : u ⁻¹' {y : ℝ | y ≠ uMax} ∩ Ioo 0 τ ∈ 𝓝 t :=
      Filter.inter_mem (hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hne))
        (Ioo_mem_nhds ht.1 hlt)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let J := Ioo (t - δ) (t + δ)
    have hJ_ball : J = Metric.ball t δ := (Real.ball_eq_Ioo t δ).symm
    have hJ_sub_Icc : J ⊆ Icc 0 T := fun s hs ↦ by
      have hsI := (hball (hJ_ball ▸ hs)).2
      exact ⟨hsI.1.le, hsI.2.le.trans hτ.2⟩
    have hJ_sub_bad : J ⊆ {s | u s ≠ bangBangControl uMax τ s} := fun s hs ↦ by
      have hsW := hball (hJ_ball ▸ hs)
      change u s ≠ bangBangControl uMax τ s
      rw [bangBangControl_of_lt hsW.2.2]
      exact hsW.1
    have hvol_zero : volume J = 0 := by
      have hres : volume.restrict (Icc 0 T) J = volume J := by
        rw [Measure.restrict_apply isOpen_Ioo.measurableSet,
          inter_eq_self_of_subset_left hJ_sub_Icc]
      exact nonpos_iff_eq_zero.mp (hres ▸ (measure_mono hJ_sub_bad).trans_eq hzero_meas)
    have hvol_pos : 0 < volume J := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact hvol_pos.ne' hvol_zero
  · by_contra hne
    have hnhds : u ⁻¹' {y : ℝ | y ≠ 0} ∩ Ioo τ T ∈ 𝓝 t :=
      Filter.inter_mem (hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hne))
        (Ioo_mem_nhds hgt ht.2)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let J := Ioo (t - δ) (t + δ)
    have hJ_ball : J = Metric.ball t δ := (Real.ball_eq_Ioo t δ).symm
    have hJ_sub_Icc : J ⊆ Icc 0 T := fun s hs ↦ by
      have hsI := (hball (hJ_ball ▸ hs)).2
      exact ⟨hτ.1.trans hsI.1.le, hsI.2.le⟩
    have hJ_sub_bad : J ⊆ {s | u s ≠ bangBangControl uMax τ s} := fun s hs ↦ by
      have hsW := hball (hJ_ball ▸ hs)
      change u s ≠ bangBangControl uMax τ s
      rw [bangBangControl_of_ge hsW.2.1.le]
      exact hsW.1
    have hvol_zero : volume J = 0 := by
      have hres : volume.restrict (Icc 0 T) J = volume J := by
        rw [Measure.restrict_apply isOpen_Ioo.measurableSet,
          inter_eq_self_of_subset_left hJ_sub_Icc]
      exact nonpos_iff_eq_zero.mp (hres ▸ (measure_mono hJ_sub_bad).trans_eq hzero_meas)
    have hvol_pos : 0 < volume J := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact hvol_pos.ne' hvol_zero

/-- **Necessary single-switch bang-bang characterization for measurable optimal controls**: every
measurable admissible, resource-feasible Carathéodory epidemic trajectory minimizing
`outbreakCost` over measurable admissible controls agrees almost everywhere on `[0, T]`
with the canonical immediate-implementation bang-bang pair `(bangBangControl u₁max τ₁,
bangBangControl u₂max τ₂)` where `τ₁ = communitySwitchTime ... ∈ (0, T]` and
`τ₂ = travellerSwitchTime ... ∈ (0, T]`. -/
theorem optimal_measurable_control_bang_bang
    {β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ : ℝ}
    {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hμ : 0 < μ) (hθ : 0 < θ)
    (hp : p ∈ Ioo 0 1) (hγ : 0 < γ)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1)
    (hU₁max : 0 < U₁max) (hU₂max : 0 < U₂max)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀)
    (hadm : IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂)
    (htraj : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hfeas : IsResourceFeasible U₁max U₂max T U₁ U₂)
    (hopt : ∀ u₁' u₂' S' I₁' I₂' U₁' U₂' : ℝ → ℝ,
      IsMeasurableAdmissibleControl u₁max u₂max T u₁' u₂' →
      IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁' u₂' S' I₁' I₂' U₁' U₂' →
      IsResourceFeasible U₁max U₂max T U₁' U₂' →
      outbreakCost β T S I₁ I₂ ≤ outbreakCost β T S' I₁' I₂') :
    let τ₁ := communitySwitchTime β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀
    let τ₂ := travellerSwitchTime θ u₂max U₂max T
    τ₁ ∈ Ioc 0 T ∧ τ₂ ∈ Ioc 0 T ∧
      (u₁ =ᵐ[volume.restrict (Icc 0 T)] bangBangControl u₁max τ₁) ∧
      (u₂ =ᵐ[volume.restrict (Icc 0 T)] bangBangControl u₂max τ₂) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), (t < τ₁ → u₁ t = u₁max) ∧ (τ₁ < t → u₁ t = 0)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), (t < τ₂ → u₂ t = u₂max) ∧ (τ₂ < t → u₂ t = 0)) ∧
      (τ₁ < T → U₁ T = U₁max) ∧ (τ₂ < T → U₂ T = U₂max) := by
  intro τ₁Star τ₂Star
  obtain ⟨lamS, lamI₁, lamI₂, lamU₁Star, lamU₂Star, _, hext⟩ :=
    exists_isPontryaginExtremal_of_optimal hT hβ hμ hθ hp hγ hu₁max hu₂max hU₁max hU₂max
      hS₀ hI₁₀ hI₂₀ hadm htraj hfeas hopt
  obtain ⟨τ₁, hτ₁_mem, hτ₁_pos, hu₁_ae, hu₁_imp, hU₁_sat⟩ :=
    exists_switch_time_control1 hβ hθ hp hu₁max hu₂max hU₁max hU₂max hS₀ hI₁₀ hI₂₀ hT
      htraj hadm hext
  obtain ⟨τ₂, hτ₂_mem, hτ₂_pos, hu₂_ae, hu₂_imp, hU₂_sat, hτ₂_eq⟩ :=
    exists_switch_time_control2 hβ hθ hp hu₁max hu₂max hU₁max hU₂max hS₀ hI₁₀ hI₂₀ hT
      htraj hadm hfeas hext
  have hτ₂_star : τ₂ = τ₂Star := hτ₂_eq.trans (travellerSwitchTime_apply θ u₂max U₂max T).symm
  subst hτ₂_star
  have htraj_bb := isCaratheodoryEpidemicTrajectory_congr_ae htraj hu₁_ae hu₂_ae
  have hfeas_rw := (isResourceFeasible_iff U₁max U₂max T U₁ U₂).mp hfeas
  have hτ₁_star : τ₁ = τ₁Star :=
    eq_communitySwitchTime_of_bangBang_resource hT hβ hμ hθ hp hγ hu₁max hu₂max hU₁max
      hS₀ hI₁₀ hI₂₀ hτ₁_mem htraj_bb hfeas_rw.1 hU₁_sat
  subst hτ₁_star
  exact ⟨⟨hτ₁_pos, hτ₁_mem.2⟩, ⟨hτ₂_pos, hτ₂_mem.2⟩, hu₁_ae, hu₂_ae, hu₁_imp, hu₂_imp,
    hU₁_sat, hU₂_sat⟩

/-- **Global optimality of immediate implementation**: under standing parameter and
initial-state positivity, the single-switch immediate-implementation control pair
`u₁* = bangBangControl u₁max (communitySwitchTime ...)` and
`u₂* = bangBangControl u₂max (travellerSwitchTime ...)` has switching times in `(0, T]`, is
piecewise-continuous admissible, generates a resource-feasible piecewise-`C¹` and Carathéodory
epidemic trajectory exhausting the corresponding budget whenever `τᵢ* < T`, and globally minimizes
`Papers.arxiv_2608_08956.outbreakCost` over all measurable admissible controls as well as over all
piecewise-continuous admissible controls. -/
theorem immediate_bangBangControl_optimal
    {β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hμ : 0 < μ) (hθ : 0 < θ)
    (hp : p ∈ Ioo 0 1) (hγ : 0 < γ)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1)
    (hU₁max : 0 < U₁max) (hU₂max : 0 < U₂max)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀) :
    let τ₁Star := communitySwitchTime β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀
    let τ₂Star := travellerSwitchTime θ u₂max U₂max T
    let u₁Star := bangBangControl u₁max τ₁Star
    let u₂Star := bangBangControl u₂max τ₂Star
    τ₁Star ∈ Ioc 0 T ∧ τ₂Star ∈ Ioc 0 T ∧
      IsAdmissibleControl u₁max u₂max T u₁Star u₂Star ∧
      ∃ SStar I₁Star I₂Star U₁Star U₂Star : ℝ → ℝ,
        IsEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
          u₁Star u₂Star SStar I₁Star I₂Star U₁Star U₂Star ∧
        IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
          u₁Star u₂Star SStar I₁Star I₂Star U₁Star U₂Star ∧
        IsResourceFeasible U₁max U₂max T U₁Star U₂Star ∧
        (τ₁Star < T → U₁Star τ₁Star = U₁max ∧ U₁Star T = U₁max) ∧
        (τ₂Star < T → U₂Star τ₂Star = U₂max ∧ U₂Star T = U₂max) ∧
        (∀ u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ,
          IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂ →
          IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂ →
          IsResourceFeasible U₁max U₂max T U₁ U₂ →
          outbreakCost β T SStar I₁Star I₂Star ≤ outbreakCost β T S I₁ I₂) ∧
        (∀ u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ,
          IsAdmissibleControl u₁max u₂max T u₁ u₂ →
          IsEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂ →
          IsResourceFeasible U₁max U₂max T U₁ U₂ →
          outbreakCost β T SStar I₁Star I₂Star ≤ outbreakCost β T S I₁ I₂) := by
  intro τ₁Star τ₂Star u₁Star u₂Star
  have hτ₁_Ioc : τ₁Star ∈ Ioc 0 T :=
    communitySwitchTime_mem_Ioc hT hβ hμ hθ hp hγ hu₁max hu₂max hU₁max hS₀ hI₁₀ hI₂₀
  have hτ₂_Ioc : τ₂Star ∈ Ioc 0 T := travellerSwitchTime_mem_Ioc hθ hu₂max.1 hU₂max hT
  have hadmStar : IsAdmissibleControl u₁max u₂max T u₁Star u₂Star :=
    isAdmissibleControl_bangBangControl hu₁max.le hu₂max.1.le
  have hadmStar_m : IsMeasurableAdmissibleControl u₁max u₂max T u₁Star u₂Star :=
    hadmStar.isMeasurableAdmissibleControl hT.le
  obtain ⟨SStar, I₁Star, I₂Star, U₁Star, U₂Star, htrajStar_ep⟩ :=
    exists_isEpidemicTrajectory hT.le hβ hμ hθ hp hγ hu₁max.le ⟨hu₂max.1.le, hu₂max.2⟩
      hS₀ hI₁₀ hI₂₀ hadmStar
  have htrajStar : IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀
      u₁Star u₂Star SStar I₁Star I₂Star U₁Star U₂Star :=
    (isEpidemicTrajectory_iff_isCaratheodoryEpidemicTrajectory hT.le hadmStar).mp htrajStar_ep
  obtain ⟨u₁Bar, u₂Bar, SBar, I₁Bar, I₂Bar, U₁Bar, U₂Bar, hadmBar, htrajBar, hfeasBar, hoptBar⟩ :=
    exists_measurable_optimal_control hT hβ hμ hθ hp hγ hu₁max hu₂max hU₁max hU₂max
      hS₀ hI₁₀ hI₂₀
  obtain ⟨_, _, hu₁Bar_ae, hu₂Bar_ae, _, _, _, _⟩ :=
    optimal_measurable_control_bang_bang hT hβ hμ hθ hp hγ hu₁max hu₂max hU₁max hU₂max
      hS₀ hI₁₀ hI₂₀ hadmBar htrajBar hfeasBar hoptBar
  obtain ⟨heqS, _, _, heqU₁, heqU₂⟩ := eqOn_of_isCaratheodoryEpidemicTrajectory
    hT.le hβ hμ hθ hp hγ hu₁max.le ⟨hu₂max.1.le, hu₂max.2⟩ hS₀ hI₁₀ hI₂₀
    hadmStar_m hadmBar hu₁Bar_ae.symm hu₂Bar_ae.symm htrajStar htrajBar
  have hT_mem : T ∈ Icc 0 T := right_mem_Icc.mpr hT.le
  have hfeasStar : IsResourceFeasible U₁max U₂max T U₁Star U₂Star := by
    rw [isResourceFeasible_iff] at hfeasBar ⊢
    rw [heqU₁ hT_mem, heqU₂ hT_mem]; exact hfeasBar
  have hadm_m : IsMeasurableAdmissibleControl u₁max u₂max T
      (fun _ ↦ u₁max) u₂Star :=
    (isAdmissibleControl_const_bangBang hu₁max.le hu₂max.1.le).isMeasurableAdmissibleControl hT.le
  obtain ⟨Sm, I₁m, I₂m, U₁m, U₂m, htraj_m⟩ := exists_isCaratheodoryEpidemicTrajectory
    hT.le hβ hμ hθ hp hγ hu₁max.le ⟨hu₂max.1.le, hu₂max.2⟩ hS₀ hI₁₀ hI₂₀ hadm_m
  obtain ⟨_, _, _, hgt_T⟩ := communitySwitchTime_characterization
    hT hβ hμ hθ hp hγ hu₁max hu₂max hU₁max hS₀ hI₁₀ hI₂₀ htraj_m
  have hU₁_eq := bangBang_communityResource_eq_at_switch hβ hμ hθ hp hγ hu₁max.le
    ⟨hu₂max.1.le, hu₂max.2⟩ hS₀ hI₁₀ hI₂₀ (Ioc_subset_Icc_self hτ₁_Ioc) htrajStar htraj_m
  have hU₁_sat_star : τ₁Star < T → U₁Star τ₁Star = U₁max ∧ U₁Star T = U₁max := fun hlt ↦ by
    have hlt_m : U₁max < U₁m T :=
      (communitySwitchTime_lt_horizon_iff hT hβ hμ hθ hp hγ hu₁max hu₂max hU₁max
        hS₀ hI₁₀ hI₂₀ htraj_m).mp hlt
    have hval : U₁m τ₁Star = U₁max := (hgt_T hlt_m).2
    exact ⟨(hU₁_eq.1 τ₁Star ⟨hτ₁_Ioc.1.le, le_rfl⟩).trans hval,
      (hU₁_eq.2 T ⟨hlt.le, le_rfl⟩).trans hval⟩
  have hU₂_eq := bangBang_travellerResource_eq hT.le (Ioc_subset_Icc_self hτ₂_Ioc)
    hadmStar_m htrajStar
  have hU₂_sat_star : τ₂Star < T → U₂Star τ₂Star = U₂max ∧ U₂Star T = U₂max := fun hlt ↦ by
    have hθu : 0 < θ * u₂max := mul_pos hθ hu₂max.1
    have hτ₂_div : τ₂Star = U₂max / (θ * u₂max) := by
      have hlt' : min T (U₂max / (θ * u₂max)) < T := by
        dsimp only [τ₂Star] at hlt; rwa [travellerSwitchTime_apply] at hlt
      dsimp only [τ₂Star]; rw [travellerSwitchTime_apply]
      exact min_eq_right (le_of_not_ge fun hle ↦ hlt'.ne (min_eq_left hle))
    have hprod : θ * u₂max * τ₂Star = U₂max := by
      rw [hτ₂_div, mul_div_cancel₀ U₂max hθu.ne']
    exact ⟨hU₂_eq.1.trans hprod, hU₂_eq.2.trans hprod⟩
  have hcost_eq : outbreakCost β T SStar I₁Star I₂Star = outbreakCost β T SBar I₁Bar I₂Bar := by
    rw [outbreakCost_eq_sub_susceptible htrajStar hT.le,
      outbreakCost_eq_sub_susceptible htrajBar hT.le, heqS hT_mem]
  have hopt_meas : ∀ u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ,
      IsMeasurableAdmissibleControl u₁max u₂max T u₁ u₂ →
      IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂ →
      IsResourceFeasible U₁max U₂max T U₁ U₂ →
      outbreakCost β T SStar I₁Star I₂Star ≤ outbreakCost β T S I₁ I₂ := fun u₁ u₂ S I₁ I₂ U₁ U₂
    hu htr hfs ↦ hcost_eq ▸ hoptBar u₁ u₂ S I₁ I₂ U₁ U₂ hu htr hfs
  refine ⟨hτ₁_Ioc, hτ₂_Ioc, hadmStar, SStar, I₁Star, I₂Star, U₁Star, U₂Star,
    htrajStar_ep, htrajStar, hfeasStar, hU₁_sat_star, hU₂_sat_star, hopt_meas, ?_⟩
  intro u₁ u₂ S I₁ I₂ U₁ U₂ hu htr hfs
  exact hopt_meas u₁ u₂ S I₁ I₂ U₁ U₂ (hu.isMeasurableAdmissibleControl hT.le)
    ((isEpidemicTrajectory_iff_isCaratheodoryEpidemicTrajectory hT.le hu).mp htr) hfs

/-- **Necessary single-switch bang-bang characterization for piecewise-continuous
optimal controls**: for any piecewise-continuous admissible
(`Papers.arxiv_2608_08956.IsAdmissibleControl`), resource-feasible
(`Papers.arxiv_2608_08956.IsResourceFeasible`) epidemic trajectory
(`Papers.arxiv_2608_08956.IsEpidemicTrajectory`) minimizing `Papers.arxiv_2608_08956.outbreakCost`
among all piecewise-continuous admissible resource-feasible trajectories, there exist switching
times `τ₁, τ₂ ∈ [0, T]`
(canonically `τ₁ = communitySwitchTime ... ∈ (0, T]` and
`τ₂ = travellerSwitchTime ... ∈ (0, T]`) such that `u₁` and `u₂` agree with
`bangBangControl u₁max τ₁` and `bangBangControl u₂max τ₂` almost everywhere on `[0, T]` and
pointwise at every interior continuity point `t ∈ (0, T)`. -/
theorem optimal_admissible_control_bang_bang
    {β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ : ℝ}
    {u₁ u₂ S I₁ I₂ U₁ U₂ : ℝ → ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hμ : 0 < μ) (hθ : 0 < θ)
    (hp : p ∈ Ioo 0 1) (hγ : 0 < γ)
    (hu₁max : 0 < u₁max) (hu₂max : u₂max ∈ Ioo 0 1)
    (hU₁max : 0 < U₁max) (hU₂max : 0 < U₂max)
    (hS₀ : 0 < S₀) (hI₁₀ : 0 < I₁₀) (hI₂₀ : 0 < I₂₀)
    (hadm : IsAdmissibleControl u₁max u₂max T u₁ u₂)
    (htraj : IsEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁ u₂ S I₁ I₂ U₁ U₂)
    (hfeas : IsResourceFeasible U₁max U₂max T U₁ U₂)
    (hopt : ∀ u₁' u₂' S' I₁' I₂' U₁' U₂' : ℝ → ℝ,
      IsAdmissibleControl u₁max u₂max T u₁' u₂' →
      IsEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁' u₂' S' I₁' I₂' U₁' U₂' →
      IsResourceFeasible U₁max U₂max T U₁' U₂' →
      outbreakCost β T S I₁ I₂ ≤ outbreakCost β T S' I₁' I₂') :
    ∃ τ₁ ∈ Icc 0 T, ∃ τ₂ ∈ Icc 0 T,
      τ₁ = communitySwitchTime β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ ∧
      τ₂ = travellerSwitchTime θ u₂max U₂max T ∧
      0 < τ₁ ∧ 0 < τ₂ ∧
      (u₁ =ᵐ[volume.restrict (Icc 0 T)] bangBangControl u₁max τ₁) ∧
      (u₂ =ᵐ[volume.restrict (Icc 0 T)] bangBangControl u₂max τ₂) ∧
      (∀ t ∈ Ioo 0 T, ContinuousAt u₁ t → (t < τ₁ → u₁ t = u₁max) ∧ (τ₁ < t → u₁ t = 0)) ∧
      (∀ t ∈ Ioo 0 T, ContinuousAt u₂ t → (t < τ₂ → u₂ t = u₂max) ∧ (τ₂ < t → u₂ t = 0)) ∧
      (τ₁ < T → U₁ T = U₁max) ∧ (τ₂ < T → U₂ T = U₂max) := by
  obtain ⟨_, _, hadmStar, SStar, I₁Star, I₂Star, U₁Star, U₂Star,
      htrajStar_ep, _, hfeasStar, _, _, hoptStar_meas, _⟩ :=
    immediate_bangBangControl_optimal hT hβ hμ hθ hp hγ hu₁max hu₂max hU₁max hU₂max
      hS₀ hI₁₀ hI₂₀
  have hle_star : outbreakCost β T S I₁ I₂ ≤ outbreakCost β T SStar I₁Star I₂Star :=
    hopt _ _ SStar I₁Star I₂Star U₁Star U₂Star hadmStar htrajStar_ep hfeasStar
  have hopt_meas : ∀ u₁' u₂' S' I₁' I₂' U₁' U₂' : ℝ → ℝ,
      IsMeasurableAdmissibleControl u₁max u₂max T u₁' u₂' →
      IsCaratheodoryEpidemicTrajectory β μ θ p γ T S₀ I₁₀ I₂₀ u₁' u₂' S' I₁' I₂' U₁' U₂' →
      IsResourceFeasible U₁max U₂max T U₁' U₂' →
      outbreakCost β T S I₁ I₂ ≤ outbreakCost β T S' I₁' I₂' :=
    fun u₁' u₂' S' I₁' I₂' U₁' U₂' hu' htr' hfs' ↦
      hle_star.trans (hoptStar_meas u₁' u₂' S' I₁' I₂' U₁' U₂' hu' htr' hfs')
  have hadm_m := hadm.isMeasurableAdmissibleControl hT.le
  have htraj_c :=
    (isEpidemicTrajectory_iff_isCaratheodoryEpidemicTrajectory hT.le hadm).mp htraj
  obtain ⟨hτ₁_Ioc, hτ₂_Ioc, hu₁_ae, hu₂_ae, _, _, hU₁_sat, hU₂_sat⟩ :=
    optimal_measurable_control_bang_bang hT hβ hμ hθ hp hγ hu₁max hu₂max hU₁max hU₂max
      hS₀ hI₁₀ hI₂₀ hadm_m htraj_c hfeas hopt_meas
  have hτ₁_Icc : communitySwitchTime β μ θ p γ u₁max u₂max U₁max U₂max T S₀ I₁₀ I₂₀ ∈ Icc 0 T :=
    Ioc_subset_Icc_self hτ₁_Ioc
  have hτ₂_Icc : travellerSwitchTime θ u₂max U₂max T ∈ Icc 0 T :=
    Ioc_subset_Icc_self hτ₂_Ioc
  exact ⟨_, hτ₁_Icc, _, hτ₂_Icc, rfl, rfl, hτ₁_Ioc.1, hτ₂_Ioc.1, hu₁_ae, hu₂_ae,
    fun t ht hc ↦ eq_of_ae_eq_bangBangControl_of_continuousAt hτ₁_Icc hu₁_ae ht hc,
    fun t ht hc ↦ eq_of_ae_eq_bangBangControl_of_continuousAt hτ₂_Icc hu₂_ae ht hc,
    hU₁_sat, hU₂_sat⟩

end GlobalOptimality

end Papers.arxiv_2608_08956

end
