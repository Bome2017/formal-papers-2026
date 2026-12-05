module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Mourrat, Loucas
   Pillaud-Vivien, "Oscillating solutions to the mean-field Langevin descent-ascent flow",
   arXiv:2604.11134, https://arxiv.org/abs/2604.11134. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2604_11134.PoincareMap

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Existence, Uniqueness, Global Attraction, and Symmetry of the Limit Cycle (Orbits)

Existence, uniqueness, minimal period bounds `(2.3)`, global attraction for all nonzero
initial conditions (Proposition 2.1), $\pi/2$-rotation symmetry, and first/second moment
identities `(2.6)–(2.7)` along the periodic orbit (Proposition 2.2) in Jean-Christophe Mourrat
and Loucas Pillaud-Vivien, *Oscillating solutions to the mean-field Langevin descent-ascent
flow* (`arXiv:2604.11134`, `wasserstein_gda.tex`, Section 2).

## Main declarations

- `limitCycleInitRadius`, `limitCyclePeriod`, `limitCycleTrajectory`, `limitCycle`: canonical
  radius, minimal period $T_\alpha$, global periodic parameterization, and limit cycle
  $\mathscr{C}_\alpha \subseteq \mathcal{A}$.
- `limitCycle_exists_unique`: Proposition 2.1 (`\label{p.limitcycle}`,
  `\label{e.limitcycle.period}`), establishing existence, minimal period bounds `(2.3)`,
  uniqueness, annulus containment, winding number $1$, global attraction for $p_0 \ne 0$, and
  quarter-turn symmetry.
- `square_average_limitCycle`: Proposition 2.2 (`\label{p.square}`, `\label{e.mean}`,
  `\label{e.square}`), establishing zero coordinate means and equal squared coordinate averages
  bounded in $[3/2, 3]$ over a period.

## Source correspondence

- Propositions 2.1 and 2.2 and equations `(2.3)`, `(2.6)–(2.7)` in Section 2 of
  `wasserstein_gda.tex`.

-/

open Filter MeasureTheory Set Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2604_11134

public section

/-! ### Elementary annulus and planar-point helpers -/

private lemma pos_of_mem_Icc_sqrt {r : ℝ}
    (hr : r ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6)) : 0 < r :=
  lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hr.1

private lemma sq_bounds_of_mem_Icc_sqrt {r : ℝ}
    (hr : r ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6)) :
    3 ≤ r ^ 2 ∧ r ^ 2 ≤ 6 :=
  ⟨(Real.sq_sqrt (by norm_num)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg 3) hr.1 2),
    (pow_le_pow_left₀ (pos_of_mem_Icc_sqrt hr).le hr.2 2).trans_eq (Real.sq_sqrt (by norm_num))⟩

private lemma mem_Icc_sqrt_of_sq_bounds {r : ℝ} (hr_nn : 0 ≤ r)
    (hlo : 3 ≤ r ^ 2) (hhi : r ^ 2 ≤ 6) :
    r ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6) :=
  ⟨(Real.sqrt_sq hr_nn) ▸ Real.sqrt_le_sqrt hlo,
   (Real.sqrt_sq hr_nn) ▸ Real.sqrt_le_sqrt hhi⟩

private lemma planarPt_mem_annulus_of_mem_Icc {r : ℝ}
    (hr : r ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6)) :
    planarPt r 0 ∈ annulus := by
  rw [mem_annulus_iff, norm_sq_planarPt, zero_pow (by norm_num : 2 ≠ 0), add_zero]
  exact sq_bounds_of_mem_Icc_sqrt hr

private lemma planarPt_ne_zero_of_pos {r : ℝ} (hr : 0 < r) : planarPt r 0 ≠ 0 := by
  intro h; have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h; simp at h0; linarith

private lemma planarPt_ne_zero_of_mem_Icc {r : ℝ}
    (hr : r ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6)) : planarPt r 0 ≠ 0 :=
  planarPt_ne_zero_of_pos (pos_of_mem_Icc_sqrt hr)

private lemma ne_zero_of_mem_annulus {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ annulus) :
    p ≠ 0 := by
  rintro rfl; rw [mem_annulus_iff, norm_zero] at hp; norm_num at hp

private lemma norm_planarPt_of_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖planarPt r 0‖ = r := by
  have hsq : ‖planarPt r 0‖ ^ 2 = r ^ 2 := by simp [norm_sq_planarPt]
  nlinarith [norm_nonneg (planarPt r 0)]

private lemma detAngle_planarPt_zero {α r : ℝ} (hr : 0 < r) :
    detAngle α (planarPt r 0) 0 = 0 := by
  rw [detAngle_zero]
  simp only [planarPt_apply_zero, planarPt_apply_one, Complex.ofReal_zero, zero_mul, add_zero]
  exact Complex.arg_ofReal_of_nonneg hr.le

private lemma strictMonoOn_detAngle_of_mem_annulus {α : ℝ} (hα : 1 ≤ α)
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ annulus) :
    StrictMonoOn (detAngle α p₀) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ _ hlt
  have hsub := (detAngle_sub_bounds_of_mem_annulus (α := α) hp₀ ht₁ hlt.le).1
  have hpos : 0 < (α - 1 / 2) * (t₂ - t₁) := mul_pos (by linarith) (sub_pos.mpr hlt)
  linarith

/-! ### Canonical limit cycle radius, period, trajectory, and orbit -/

/-- Unique fixed-point radius $r_* \in [\sqrt{3}, \sqrt{6}]$ of the radial Poincaré return map
`poincareReturnRadius α` on the positive horizontal axis. -/
noncomputable def limitCycleInitRadius (α : ℝ) : ℝ :=
  sInf {r ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6) | poincareReturnRadius α r = r}

/-- Minimal period $T_\alpha > 0$ of the deterministic limit cycle. -/
noncomputable def limitCyclePeriod (α : ℝ) : ℝ :=
  poincareReturnTime α (limitCycleInitRadius α)

/-- Global periodic parameterization $\gamma_\alpha : \mathbb{R} \to \mathbb{R}^2$ of the
limit cycle starting at $(r_*, 0)$. -/
noncomputable def limitCycleTrajectory (α : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  detTrajectory α (planarPt (limitCycleInitRadius α) 0)
    (t - (⌊t / limitCyclePeriod α⌋ : ℝ) * limitCyclePeriod α)

/-- The unique non-constant periodic orbit $\mathscr{C}_\alpha \subseteq \mathcal{A}$ of the
deterministic descent-ascent ODE dynamics. -/
noncomputable def limitCycle (α : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range (limitCycleTrajectory α)

private lemma inv_sq_mem_Icc_one_sixth {r : ℝ}
    (hr : r ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6)) :
    1 / r ^ 2 ∈ Set.Icc (1 / 6 : ℝ) (1 / 3) := by
  have hr_pos := pos_of_mem_Icc_sqrt hr
  obtain ⟨hlo, hhi⟩ := sq_bounds_of_mem_Icc_sqrt hr
  refine ⟨?_, ?_⟩
  · rw [one_div (r ^ 2), one_div (6 : ℝ), inv_le_inv₀ (by norm_num) (sq_pos_of_pos hr_pos)]
    exact hhi
  · rw [one_div (r ^ 2), one_div (3 : ℝ), inv_le_inv₀ (sq_pos_of_pos hr_pos) (by norm_num)]
    exact hlo

private lemma one_div_sqrt_inv_sq {r : ℝ}
    (hr : r ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6)) :
    1 / Real.sqrt (1 / r ^ 2) = r := by
  have hr_nn : 0 ≤ r := (pos_of_mem_Icc_sqrt hr).le
  rw [one_div (Real.sqrt (1 / r ^ 2)), one_div (r ^ 2), Real.sqrt_inv, Real.sqrt_sq hr_nn, inv_inv]

private lemma existsUnique_limitCycleInitRadius {α : ℝ} (hα : 1 ≤ α) :
    ∃! rStar : ℝ, rStar ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6) ∧
      poincareReturnRadius α rStar = rStar := by
  let S : Set ℝ := Set.Icc (1 / 6 : ℝ) (1 / 3)
  have : Nonempty S := ⟨⟨1 / 4, by norm_num, by norm_num⟩⟩
  have : CompleteSpace S := isClosed_Icc.completeSpace_coe
  let f : S → S := (poincareReturnInvSq_mapsTo hα).restrict (poincareReturnInvSq α) S S
  have hf := poincareReturnInvSq_contractingWith hα
  let vStar : S := hf.fixedPoint f
  have hvStar_fix : poincareReturnInvSq α vStar.1 = vStar.1 :=
    congrArg Subtype.val hf.fixedPoint_isFixedPt
  let rStar : ℝ := 1 / Real.sqrt vStar.1
  have hrStar_mem : rStar ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6) := inv_sqrt_mem_Icc vStar.2
  have hrStar_pos := pos_of_mem_Icc_sqrt hrStar_mem
  have hrRet_pos := pos_of_mem_Icc_sqrt (poincareReturnRadius_mem_Icc hα hrStar_mem)
  have hrStar_fix : poincareReturnRadius α rStar = rStar := by
    have hv_pos : 0 < vStar.1 := lt_of_lt_of_le (by norm_num) vStar.2.1
    have h1 : 1 / poincareReturnRadius α rStar ^ 2 = vStar.1 := by
      rw [← poincareReturnInvSq_def]; exact hvStar_fix
    have h2 : rStar ^ 2 = vStar.1⁻¹ := by
      dsimp [rStar]; rw [one_div, inv_pow, Real.sq_sqrt hv_pos.le]
    rw [one_div, inv_eq_iff_eq_inv] at h1; nlinarith
  refine ⟨rStar, ⟨hrStar_mem, hrStar_fix⟩, ?_⟩
  rintro r' ⟨hr'_mem, hr'_fix⟩
  have hv'_fix : Function.IsFixedPt f ⟨1 / r' ^ 2, inv_sq_mem_Icc_one_sixth hr'_mem⟩ := by
    apply Subtype.ext
    change poincareReturnInvSq α (1 / r' ^ 2) = 1 / r' ^ 2
    rw [poincareReturnInvSq_def, one_div_sqrt_inv_sq hr'_mem, hr'_fix]
  have hv_val : 1 / r' ^ 2 = vStar.1 := congrArg Subtype.val (hf.fixedPoint_unique hv'_fix)
  dsimp [rStar]; rw [← hv_val, one_div_sqrt_inv_sq hr'_mem]

private lemma limitCycleInitRadius_spec {α : ℝ} (hα : 1 ≤ α) :
    limitCycleInitRadius α ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6) ∧
      poincareReturnRadius α (limitCycleInitRadius α) = limitCycleInitRadius α := by
  obtain ⟨rStar, ⟨hr_mem, hr_fix⟩, huniq⟩ := existsUnique_limitCycleInitRadius hα
  have heq : limitCycleInitRadius α = rStar := le_antisymm
    (csInf_le ⟨Real.sqrt 3, fun _ h ↦ h.1.1⟩ ⟨hr_mem, hr_fix⟩)
    (le_csInf ⟨rStar, hr_mem, hr_fix⟩ fun r ⟨hrm, hrf⟩ ↦ (huniq r ⟨hrm, hrf⟩).ge)
  rw [heq]; exact ⟨hr_mem, hr_fix⟩

/-- The fixed-point initial radius $r_*$ lies in $[\sqrt{3}, \sqrt{6}]$. -/
theorem limitCycleInitRadius_mem_Icc {α : ℝ} (hα : 1 ≤ α) :
    limitCycleInitRadius α ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6) :=
  (limitCycleInitRadius_spec hα).1

/-- The fixed-point initial radius $r_*$ is fixed by the radial Poincaré return map. -/
theorem poincareReturnRadius_limitCycleInitRadius {α : ℝ} (hα : 1 ≤ α) :
    poincareReturnRadius α (limitCycleInitRadius α) = limitCycleInitRadius α :=
  (limitCycleInitRadius_spec hα).2

/-- Two-sided bounds $4\pi / (2\alpha + 1) \le T_\alpha \le 4\pi / (2\alpha - 1)$ on the limit
cycle period for $\alpha \ge 1$. -/
theorem limitCyclePeriod_bounds {α : ℝ} (hα : 1 ≤ α) :
    4 * Real.pi / (2 * α + 1) ≤ limitCyclePeriod α ∧
      limitCyclePeriod α ≤ 4 * Real.pi / (2 * α - 1) := by
  have hspec := poincareReturnTime_spec hα (limitCycleInitRadius_mem_Icc hα)
  exact ⟨hspec.2.2.1, hspec.2.2.2⟩

/-- Strict positivity of the limit cycle period $T_\alpha > 0$ for $\alpha \ge 1$. -/
theorem limitCyclePeriod_pos {α : ℝ} (hα : 1 ≤ α) : 0 < limitCyclePeriod α :=
  poincareReturnTime_pos hα (limitCycleInitRadius_mem_Icc hα)

/-- After one period $T_\alpha$, the forward trajectory starting at $(r_*, 0)$ returns to
$(r_*, 0)$. -/
theorem detTrajectory_limitCycleInit_period {α : ℝ} (hα : 1 ≤ α) :
    detTrajectory α (planarPt (limitCycleInitRadius α) 0) (limitCyclePeriod α) =
      planarPt (limitCycleInitRadius α) 0 := by
  dsimp [limitCyclePeriod]
  rw [detTrajectory_poincareReturnTime hα (limitCycleInitRadius_mem_Icc hα),
    poincareReturnRadius_limitCycleInitRadius hα]

/-- At $t = 0$, the periodic limit cycle parameterization starts at $(r_*, 0)$. -/
theorem limitCycleTrajectory_zero {α : ℝ} :
    limitCycleTrajectory α 0 = planarPt (limitCycleInitRadius α) 0 := by
  simp [limitCycleTrajectory]

/-- On $[0, T_\alpha]$, `limitCycleTrajectory α t` coincides with the forward deterministic
trajectory starting at $(r_*, 0)$. -/
theorem limitCycleTrajectory_eq_detTrajectory_of_mem_Icc {α t : ℝ} (hα : 1 ≤ α)
    (ht : t ∈ Set.Icc 0 (limitCyclePeriod α)) :
    limitCycleTrajectory α t = detTrajectory α (planarPt (limitCycleInitRadius α) 0) t := by
  set T := limitCyclePeriod α; have hT : 0 < T := limitCyclePeriod_pos hα
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · dsimp [limitCycleTrajectory]
    rw [div_self hT.ne', Int.floor_one, Int.cast_one, one_mul, sub_self, detTrajectory_zero]
    exact (detTrajectory_limitCycleInit_period hα).symm
  · have hfl : ⌊t / T⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨div_nonneg ht.1 hT.le, (div_lt_one hT).mpr hlt⟩
    dsimp [limitCycleTrajectory]; rw [hfl, Int.cast_zero, zero_mul, sub_zero]

/-- Periodicity of `limitCycleTrajectory α` with period $T_\alpha$. -/
theorem periodic_limitCycleTrajectory {α : ℝ} (hα : 1 ≤ α) :
    Function.Periodic (limitCycleTrajectory α) (limitCyclePeriod α) := by
  intro t; set T := limitCyclePeriod α; have hT : 0 < T := limitCyclePeriod_pos hα
  have hdiv : (t + T) / T = t / T + 1 := by field_simp [hT.ne']
  dsimp [limitCycleTrajectory]
  rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]; congr 1; ring

private lemma hasDerivAt_limitCycleTrajectory_zero {α : ℝ} (hα : 1 ≤ α) :
    HasDerivAt (limitCycleTrajectory α) (driftVec α (limitCycleTrajectory α 0)) 0 := by
  set T := limitCyclePeriod α; have hT : 0 < T := limitCyclePeriod_pos hα
  set pStar := planarPt (limitCycleInitRadius α) 0
  have hev : limitCycleTrajectory α =ᶠ[𝓝 0] fun s ↦ detTrajectory α pStar (T + s) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hT) hT] with s hs
    rcases lt_trichotomy s 0 with hneg | rfl | hpos
    · have hfl : ⌊s / T⌋ = -1 := by
        rw [Int.floor_eq_iff, Int.cast_neg, Int.cast_one]
        exact ⟨(le_div_iff₀ hT).mpr (by linarith [hs.1]), (div_lt_iff₀ hT).mpr (by linarith)⟩
      dsimp [limitCycleTrajectory]; rw [hfl, Int.cast_neg, Int.cast_one]; congr 1; ring
    · simp only [add_zero, limitCycleTrajectory_zero]
      exact (detTrajectory_limitCycleInit_period hα).symm
    · rw [limitCycleTrajectory_eq_detTrajectory_of_mem_Icc hα ⟨hpos.le, hs.2.le⟩,
        detTrajectory_add α pStar hT.le hpos.le, detTrajectory_limitCycleInit_period hα]
  have hc : HasDerivAt (fun s : ℝ ↦ T + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add T
  have hd : HasDerivAt (fun s ↦ detTrajectory α pStar (T + s))
      (driftVec α (detTrajectory α pStar (T + 0))) 0 := by
    have h1 := HasDerivAt.scomp 0
      (hasDerivAt_detTrajectory_of_pos (α := α) (p₀ := pStar) (by linarith : 0 < T + 0)) hc
    rw [one_smul] at h1; exact h1
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [add_zero, detTrajectory_limitCycleInit_period hα, limitCycleTrajectory_zero]

/-- The periodic trajectory `limitCycleTrajectory α` is a global two-sided solution of the
deterministic ODE. -/
theorem isDetTrajectory_limitCycleTrajectory {α : ℝ} (hα : 1 ≤ α) :
    IsDetTrajectory α (limitCycleTrajectory α) := by
  intro t; set T := limitCyclePeriod α; have hT : 0 < T := limitCyclePeriod_pos hα
  set pStar := planarPt (limitCycleInitRadius α) 0
  set k : ℤ := ⌊t / T⌋; set s₀ : ℝ := t - (k : ℝ) * T
  have hs₀_nonneg : 0 ≤ s₀ := by
    have := (le_div_iff₀ hT).mp (Int.floor_le (t / T)); dsimp [s₀]; linarith
  have hs₀_lt : s₀ < T := by
    have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T)); dsimp [s₀]; linarith
  have hper_k : ∀ u : ℝ, limitCycleTrajectory α (u + (k : ℝ) * T) = limitCycleTrajectory α u :=
    fun u ↦ by simpa [zsmul_eq_mul, add_comm] using (periodic_limitCycleTrajectory hα).int_mul k u
  have hd_s₀ : HasDerivAt (limitCycleTrajectory α)
      (driftVec α (limitCycleTrajectory α s₀)) s₀ := by
    rcases eq_or_lt_of_le hs₀_nonneg with hs₀_eq | hs₀_pos
    · rw [← hs₀_eq]; exact hasDerivAt_limitCycleTrajectory_zero hα
    · have hev : limitCycleTrajectory α =ᶠ[𝓝 s₀] detTrajectory α pStar := by
        filter_upwards [Ioo_mem_nhds hs₀_pos hs₀_lt] with u hu
        exact limitCycleTrajectory_eq_detTrajectory_of_mem_Icc hα ⟨hu.1.le, hu.2.le⟩
      have hd := (hasDerivAt_detTrajectory_of_pos (α := α) (p₀ := pStar)
        hs₀_pos).congr_of_eventuallyEq hev
      rwa [limitCycleTrajectory_eq_detTrajectory_of_mem_Icc hα ⟨hs₀_pos.le, hs₀_lt.le⟩]
  have hc : HasDerivAt (fun u : ℝ ↦ u - (k : ℝ) * T) 1 t := by
    simpa using (hasDerivAt_id t).sub_const ((k : ℝ) * T)
  have hshift : HasDerivAt (fun u : ℝ ↦ limitCycleTrajectory α (u - (k : ℝ) * T))
      (driftVec α (limitCycleTrajectory α s₀)) t := by
    have h1 := HasDerivAt.scomp t hd_s₀ hc
    rw [one_smul] at h1; exact h1
  refine (hshift.congr_of_eventuallyEq (.of_forall fun u ↦ ?_)).congr_deriv ?_
  · simpa [sub_add_cancel] using hper_k (u - (k : ℝ) * T)
  · dsimp [s₀]; simpa [sub_add_cancel] using congrArg (driftVec α) (hper_k (t - (k : ℝ) * T)).symm

private lemma fract_mul_mem_Icc {T : ℝ} (hT : 0 < T) (t : ℝ) :
    t - (⌊t / T⌋ : ℝ) * T ∈ Set.Icc 0 T :=
  ⟨by linarith [(le_div_iff₀ hT).mp (Int.floor_le (t / T))],
   by linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))]⟩

private lemma periodic_range_eq_image_Icc {β : Type*} {f : ℝ → β} {T : ℝ}
    (hT : 0 < T) (hf : Function.Periodic f T) :
    Set.range f = f '' Set.Icc 0 T := by
  ext p; refine ⟨?_, ?_⟩
  · rintro ⟨t, rfl⟩
    refine ⟨t - (⌊t / T⌋ : ℝ) * T, fract_mul_mem_Icc hT t, ?_⟩
    simpa [zsmul_eq_mul, sub_add_cancel] using (hf.int_mul ⌊t / T⌋ (t - (⌊t / T⌋ : ℝ) * T)).symm
  · rintro ⟨s, _, rfl⟩; exact ⟨s, rfl⟩

private lemma isDetTrajectory_eq_detTrajectory {α : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsDetTrajectory α γ) {s : ℝ} (hs : 0 ≤ s) :
    γ s = detTrajectory α (γ 0) s :=
  eqOn_detTrajectory_of_isForwardDetTrajectory rfl
    ((isForwardDetTrajectory_iff α γ).mpr fun u _ ↦ (hγ u).hasDerivWithinAt) hs

/-- Every point on `limitCycleTrajectory α` stays inside the invariant annulus $\mathcal{A}$. -/
theorem limitCycleTrajectory_mem_annulus {α : ℝ} (hα : 1 ≤ α) (t : ℝ) :
    limitCycleTrajectory α t ∈ annulus :=
  detTrajectory_mem_annulus_of_mem α
    (planarPt_mem_annulus_of_mem_Icc (limitCycleInitRadius_mem_Icc hα))
    (fract_mul_mem_Icc (limitCyclePeriod_pos hα) t).1

/-- The limit cycle `limitCycle α` is contained in the annulus $\mathcal{A}$. -/
theorem limitCycle_subset_annulus {α : ℝ} (hα : 1 ≤ α) : limitCycle α ⊆ annulus := by
  rintro _ ⟨t, rfl⟩; exact limitCycleTrajectory_mem_annulus hα t

/-- The limit cycle equals the image of $[0, T_\alpha]$ under `limitCycleTrajectory α`. -/
theorem limitCycle_eq_image_Icc {α : ℝ} (hα : 1 ≤ α) :
    limitCycle α = limitCycleTrajectory α '' Set.Icc 0 (limitCyclePeriod α) :=
  periodic_range_eq_image_Icc (limitCyclePeriod_pos hα) (periodic_limitCycleTrajectory hα)

/-- Compactness of `limitCycle α`. -/
theorem isCompact_limitCycle {α : ℝ} (hα : 1 ≤ α) : IsCompact (limitCycle α) := by
  rw [limitCycle_eq_image_Icc hα]
  exact isCompact_Icc.image (isDetTrajectory_limitCycleTrajectory hα).continuous

/-- Closedness of `limitCycle α`. -/
theorem isClosed_limitCycle {α : ℝ} (hα : 1 ≤ α) : IsClosed (limitCycle α) :=
  (isCompact_limitCycle hα).isClosed

/-- Nonemptiness of `limitCycle α`. -/
theorem nonempty_limitCycle (α : ℝ) : (limitCycle α).Nonempty :=
  ⟨limitCycleTrajectory α 0, 0, rfl⟩

/-! ### Proposition 2.1: Existence, uniqueness, global attraction, and symmetry -/

/-- `limitCycle α` is a non-constant periodic orbit of the deterministic ODE for $\alpha \ge 1$. -/
theorem isPeriodicOrbit_limitCycle {α : ℝ} (hα : 1 ≤ α) : IsPeriodicOrbit α (limitCycle α) :=
  ⟨limitCycleTrajectory α, limitCyclePeriod α, limitCyclePeriod_pos hα,
    isDetTrajectory_limitCycleTrajectory hα, periodic_limitCycleTrajectory hα,
    fun t ↦ ne_zero_of_mem_annulus (limitCycleTrajectory_mem_annulus hα t), rfl⟩

/-- `limitCyclePeriod α` is the minimal positive period of `limitCycle α`. -/
theorem isMinimalPeriod_limitCycle {α : ℝ} (hα : 1 ≤ α) :
    IsMinimalPeriod α (limitCycle α) (limitCyclePeriod α) := by
  refine ⟨limitCyclePeriod_pos hα, limitCycleTrajectory α, isDetTrajectory_limitCycleTrajectory hα,
    rfl, periodic_limitCycleTrajectory hα, fun T' hT' hper' ↦ ?_⟩
  set pStar := planarPt (limitCycleInitRadius α) 0; set T := limitCyclePeriod α
  have hr_mem := limitCycleInitRadius_mem_Icc hα; have hr_pos := pos_of_mem_Icc_sqrt hr_mem
  have hp_mem := planarPt_mem_annulus_of_mem_Icc hr_mem
  have hp_ne := planarPt_ne_zero_of_pos hr_pos
  have hdet_eq : ∀ s ≥ 0, limitCycleTrajectory α s = detTrajectory α pStar s := fun s hs ↦ by
    simpa [limitCycleTrajectory_zero] using
      isDetTrajectory_eq_detTrajectory (isDetTrajectory_limitCycleTrajectory hα) hs
  have hT'_pt : detTrajectory α pStar T' = pStar := by
    dsimp only [pStar]
    rw [← hdet_eq T' hT'.le, ← limitCycleTrajectory_zero (α := α), ← zero_add T']; exact hper' 0
  have hpol := detTrajectory_eq_polar (α := α) hp_ne hT'.le
  rw [hT'_pt, norm_planarPt_of_nonneg hr_pos.le] at hpol
  have hsin : Real.sin (detAngle α pStar T') = 0 := by
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hpol
    simp only [pStar, planarPt_apply_one] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hr_pos.ne'
  have hang_pos : 0 < detAngle α pStar T' := by
    rw [← detAngle_planarPt_zero (α := α) hr_pos]
    exact strictMonoOn_detAngle_of_mem_annulus hα hp_mem le_rfl hT'.le hT'
  have hcos_shift : Real.cos (detAngle α pStar T' - Real.pi / 2) = 0 := by
    rw [Real.cos_sub_pi_div_two]; exact hsin
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos_shift
  have hcos : Real.cos (detAngle α pStar T') = 1 := by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hpol
    simp only [pStar, planarPt_apply_zero] at h0
    nlinarith
  have hk_ge1 : (1 : ℤ) ≤ k := by
    by_contra hnot
    have hk_le0 : k ≤ 0 := by omega
    have hk_ge0 : (0 : ℤ) ≤ k := by
      by_contra hneg_k
      have hk_m1 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith [Real.pi_pos]
    have hk0 : k = 0 := le_antisymm hk_le0 hk_ge0
    subst hk0
    have hang_pi : detAngle α pStar T' = Real.pi := by
      simp only [Int.cast_zero, mul_zero, zero_add] at hk
      linarith
    rw [hang_pi, Real.cos_pi] at hcos
    norm_num at hcos
  have hk_ge1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
  have hang_ge : 2 * Real.pi ≤ detAngle α pStar T' := by nlinarith [Real.pi_pos]
  have hT_ang : detAngle α pStar T = 2 * Real.pi := (poincareReturnTime_spec hα hr_mem).2.1
  by_contra hlt
  have hmono := strictMonoOn_detAngle_of_mem_annulus hα hp_mem hT'.le
    (limitCyclePeriod_pos hα).le (not_le.mp hlt)
  linarith

private lemma exists_poincareSection_of_mem_annulus {α : ℝ} (hα : 1 ≤ α)
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ annulus) :
    ∃ t₀ ∈ Set.Icc 0 (4 * Real.pi / (α - 1 / 2)),
      ∃ r₀ ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6),
        detTrajectory α p₀ t₀ = planarPt r₀ 0 := by
  have hp₀_ne := ne_zero_of_mem_annulus hp₀
  set tHi : ℝ := 4 * Real.pi / (α - 1 / 2)
  have htHi_pos : 0 < tHi := div_pos (by positivity) (by linarith)
  have h0_le : detAngle α p₀ 0 ≤ 2 * Real.pi := by
    rw [detAngle_zero]; linarith [Complex.arg_le_pi (p₀ 0 + p₀ 1 * Complex.I), Real.pi_pos]
  have hhi_ge : 2 * Real.pi ≤ detAngle α p₀ tHi := by
    have hb := (detAngle_sub_bounds_of_mem_annulus (α := α) hp₀ le_rfl htHi_pos.le).1
    have hid : (α - 1 / 2) * tHi = 4 * Real.pi :=
      mul_div_cancel₀ _ (show α - 1 / 2 ≠ 0 by linarith)
    have harg_gt : -Real.pi < detAngle α p₀ 0 := by
      rw [detAngle_zero]; exact Complex.neg_pi_lt_arg _
    linarith
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc htHi_pos.le
    ((continuousOn_detAngle hp₀_ne).mono Set.Icc_subset_Ici_self) ⟨h0_le, hhi_ge⟩
  refine ⟨t₀, ht₀_mem, ‖detTrajectory α p₀ t₀‖, ?_, ?_⟩
  · have hmem := detTrajectory_mem_annulus_of_mem α hp₀ ht₀_mem.1
    rw [mem_annulus_iff] at hmem
    exact mem_Icc_sqrt_of_sq_bounds (norm_nonneg _) hmem.1 hmem.2
  · rw [detTrajectory_eq_polar (α := α) hp₀_ne ht₀_mem.1, ht₀_eq, Real.cos_two_pi,
      Real.sin_two_pi, mul_one, mul_zero, norm_planarPt_of_nonneg (norm_nonneg _)]

private noncomputable def poincareIterRadius (α r₀ : ℝ) : ℕ → ℝ
  | 0 => r₀
  | n + 1 => poincareReturnRadius α (poincareIterRadius α r₀ n)

private noncomputable def poincareIterTime (α r₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => poincareIterTime α r₀ n + poincareReturnTime α (poincareIterRadius α r₀ n)

private lemma poincareIter_spec {α r₀ : ℝ} (hα : 1 ≤ α)
    (hr₀ : r₀ ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6)) (n : ℕ) :
    poincareIterRadius α r₀ n ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6) ∧
      0 ≤ poincareIterTime α r₀ n ∧
      detTrajectory α (planarPt r₀ 0) (poincareIterTime α r₀ n) =
        planarPt (poincareIterRadius α r₀ n) 0 ∧
      |1 / poincareIterRadius α r₀ n ^ 2 - 1 / limitCycleInitRadius α ^ 2| ≤
        (poincareContractionFactor α : ℝ) ^ n * (1 / 6) := by
  let S : Set ℝ := Set.Icc (1 / 6 : ℝ) (1 / 3)
  let f : S → S := (poincareReturnInvSq_mapsTo hα).restrict (poincareReturnInvSq α) S S
  have hf := poincareReturnInvSq_contractingWith hα
  have hvStar_mem : 1 / limitCycleInitRadius α ^ 2 ∈ S :=
    inv_sq_mem_Icc_one_sixth (limitCycleInitRadius_mem_Icc hα)
  have hvStar_fix : Function.IsFixedPt f ⟨1 / limitCycleInitRadius α ^ 2, hvStar_mem⟩ := by
    apply Subtype.ext
    change poincareReturnInvSq α (1 / limitCycleInitRadius α ^ 2) = 1 / limitCycleInitRadius α ^ 2
    rw [poincareReturnInvSq_def, one_div_sqrt_inv_sq (limitCycleInitRadius_mem_Icc hα),
      poincareReturnRadius_limitCycleInitRadius hα]
  have hv₀_mem : 1 / r₀ ^ 2 ∈ S := inv_sq_mem_Icc_one_sixth hr₀
  have haux : ∀ m : ℕ,
      poincareIterRadius α r₀ m ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6) ∧
        0 ≤ poincareIterTime α r₀ m ∧
        detTrajectory α (planarPt r₀ 0) (poincareIterTime α r₀ m) =
          planarPt (poincareIterRadius α r₀ m) 0 ∧
        1 / poincareIterRadius α r₀ m ^ 2 = (f^[m] ⟨1 / r₀ ^ 2, hv₀_mem⟩).1 := by
    intro m; induction m with
    | zero => exact ⟨hr₀, le_rfl, detTrajectory_zero α (planarPt r₀ 0), rfl⟩
    | succ m ih =>
      obtain ⟨hrm, htm, htraj, hv_eq⟩ := ih
      have hret_time := poincareReturnTime_spec hα hrm
      refine ⟨poincareReturnRadius_mem_Icc hα hrm, add_nonneg htm hret_time.1, ?_, ?_⟩
      · dsimp [poincareIterTime, poincareIterRadius]
        rw [detTrajectory_add α (planarPt r₀ 0) htm hret_time.1, htraj,
          detTrajectory_poincareReturnTime hα hrm]
      · dsimp [poincareIterRadius]
        rw [← Function.iterate_succ_apply f m ⟨1 / r₀ ^ 2, hv₀_mem⟩,
          Function.iterate_succ_apply' f m ⟨1 / r₀ ^ 2, hv₀_mem⟩]
        change 1 / poincareReturnRadius α (poincareIterRadius α r₀ m) ^ 2 =
          poincareReturnInvSq α (f^[m] ⟨1 / r₀ ^ 2, hv₀_mem⟩).1
        rw [← hv_eq, poincareReturnInvSq_def, one_div_sqrt_inv_sq hrm]
  obtain ⟨hrm, htm, htraj, hv_eq⟩ := haux n
  refine ⟨hrm, htm, htraj, ?_⟩
  have hlip := (hf.toLipschitzWith.iterate n).dist_le_mul ⟨1 / r₀ ^ 2, hv₀_mem⟩
    ⟨1 / limitCycleInitRadius α ^ 2, hvStar_mem⟩
  rw [hvStar_fix.iterate n] at hlip
  simp only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_pow] at hlip
  rw [← hv_eq] at hlip
  have hinit_dist : |1 / r₀ ^ 2 - 1 / limitCycleInitRadius α ^ 2| ≤ 1 / 6 := by
    rw [abs_le]; refine ⟨?_, ?_⟩ <;> linarith [hv₀_mem.1, hv₀_mem.2, hvStar_mem.1, hvStar_mem.2]
  exact hlip.trans (mul_le_mul_of_nonneg_left hinit_dist (by positivity))

private lemma abs_radius_sub_le_of_inv_sq {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6))
    (hr₂ : r₂ ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6)) :
    |r₁ - r₂| ≤ 18 * |1 / r₁ ^ 2 - 1 / r₂ ^ 2| := by
  have hr₁_pos := pos_of_mem_Icc_sqrt hr₁; have hr₂_pos := pos_of_mem_Icc_sqrt hr₂
  obtain ⟨_, h1_hi⟩ := sq_bounds_of_mem_Icc_sqrt hr₁
  obtain ⟨_, h2_hi⟩ := sq_bounds_of_mem_Icc_sqrt hr₂
  have hid : r₁ - r₂ = -(r₁ ^ 2 * r₂ ^ 2) / (r₁ + r₂) * (1 / r₁ ^ 2 - 1 / r₂ ^ 2) := by
    field_simp [hr₁_pos.ne', hr₂_pos.ne', show r₁ + r₂ ≠ 0 by linarith]; ring
  rw [hid, abs_mul, abs_div, abs_neg,
    abs_of_pos (mul_pos (sq_pos_of_pos hr₁_pos) (sq_pos_of_pos hr₂_pos)),
    abs_of_pos (by linarith)]
  have hsqrt1 : 1 ≤ Real.sqrt 3 := (Real.sqrt_one) ▸ Real.sqrt_le_sqrt (by norm_num)
  have hquot : r₁ ^ 2 * r₂ ^ 2 / (r₁ + r₂) ≤ 18 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [hr₁.1, hr₂.1]
  exact mul_le_mul_of_nonneg_right hquot (abs_nonneg _)

/-- Uniqueness of the non-constant periodic orbit `limitCycle α` for all `α ≥ 1`. -/
theorem limitCycle_unique {α : ℝ} (hα : 1 ≤ α) {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : IsPeriodicOrbit α C) : C = limitCycle α := by
  obtain ⟨γ, T', hT'_pos, hγ_traj, hγ_per, hγ_ne, rfl⟩ := hC
  have hγ0_mem : γ 0 ∈ annulus := by
    rw [mem_annulus_iff]
    have hstep : ∀ η > 0, 3 - η ≤ ‖γ 0‖ ^ 2 ∧ ‖γ 0‖ ^ 2 ≤ 6 + η := by
      intro η hη
      obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
        (eventually_detTrajectory_norm_sq_bounds α (hγ_ne 0) hη)
      obtain ⟨N, hN⟩ := exists_nat_ge (M₀ / T')
      have hN_ge : M₀ ≤ (N : ℝ) * T' := (div_le_iff₀ hT'_pos).mp hN
      have hN_nn : 0 ≤ (N : ℝ) * T' := mul_nonneg (Nat.cast_nonneg N) hT'_pos.le
      have hb := hM₀ ((N : ℝ) * T') hN_ge
      rw [← isDetTrajectory_eq_detTrajectory hγ_traj hN_nn,
        show γ ((N : ℝ) * T') = γ 0 by simpa [nsmul_eq_mul] using hγ_per.nat_mul N 0] at hb
      exact hb
    exact ⟨le_of_forall_pos_le_add fun η hη ↦ by linarith [(hstep η hη).1],
      le_of_forall_pos_le_add fun η hη ↦ (hstep η hη).2⟩
  obtain ⟨t₀, ht₀_mem, r₀, hr₀_mem, ht₀_eq⟩ := exists_poincareSection_of_mem_annulus hα hγ0_mem
  have hγ_t₀ : γ t₀ = planarPt r₀ 0 := by
    rw [isDetTrajectory_eq_detTrajectory hγ_traj ht₀_mem.1, ht₀_eq]
  have hseq_mem : ∀ n : ℕ, planarPt (poincareIterRadius α r₀ n) 0 ∈ Set.range γ := by
    intro n; obtain ⟨_, htn, htraj, _⟩ := poincareIter_spec hα hr₀_mem n
    refine ⟨t₀ + poincareIterTime α r₀ n, ?_⟩
    rw [isDetTrajectory_eq_detTrajectory hγ_traj (add_nonneg ht₀_mem.1 htn),
      detTrajectory_add α (γ 0) ht₀_mem.1 htn,
      ← isDetTrajectory_eq_detTrajectory hγ_traj ht₀_mem.1, hγ_t₀, htraj]
  have hclosed_range : IsClosed (Set.range γ) := by
    rw [periodic_range_eq_image_Icc hT'_pos hγ_per]
    exact (isCompact_Icc.image hγ_traj.continuous).isClosed
  have hlim_rad : Tendsto (poincareIterRadius α r₀) atTop (𝓝 (limitCycleInitRadius α)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hK_lt := poincareContractionFactor_lt_one hα
    have hK_nn : 0 ≤ (poincareContractionFactor α : ℝ) := (poincareContractionFactor α).2
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 3)) hK_lt
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hrm, _, _, hv_bound⟩ := poincareIter_spec hα hr₀_mem n
    have hpow := pow_le_pow_of_le_one hK_nn hK_lt.le hn
    rw [Real.dist_eq]
    calc |poincareIterRadius α r₀ n - limitCycleInitRadius α|
      _ ≤ 18 * |1 / poincareIterRadius α r₀ n ^ 2 - 1 / limitCycleInitRadius α ^ 2| :=
          abs_radius_sub_le_of_inv_sq hrm (limitCycleInitRadius_mem_Icc hα)
      _ ≤ 18 * ((poincareContractionFactor α : ℝ) ^ n * (1 / 6)) :=
          mul_le_mul_of_nonneg_left hv_bound (by norm_num)
      _ = 3 * (poincareContractionFactor α : ℝ) ^ n := by ring
      _ ≤ 3 * (poincareContractionFactor α : ℝ) ^ N :=
          mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ < ε := by
          have hN' : (poincareContractionFactor α : ℝ) ^ N < ε / 3 := by
            simpa [NNReal.coe_pow] using hN
          linarith
  have hlim_pt : Tendsto (fun n ↦ planarPt (poincareIterRadius α r₀ n) 0) atTop
      (𝓝 (planarPt (limitCycleInitRadius α) 0)) := by
    have hsmul : ∀ r : ℝ, planarPt r 0 = r • planarPt 1 0 := fun r ↦ by
      ext i; fin_cases i <;> simp [planarPt_apply_zero, planarPt_apply_one]
    rw [show (fun n ↦ planarPt (poincareIterRadius α r₀ n) 0) =
      fun n ↦ poincareIterRadius α r₀ n • planarPt 1 0 from funext fun n ↦ hsmul _,
      hsmul (limitCycleInitRadius α)]
    exact hlim_rad.smul_const (planarPt 1 0)
  obtain ⟨t₁, ht₁⟩ := hclosed_range.mem_of_tendsto hlim_pt (Eventually.of_forall hseq_mem)
  have hγ_from_t₁ : ∀ s ≥ 0,
      γ (t₁ + s) = detTrajectory α (planarPt (limitCycleInitRadius α) 0) s := fun s hs ↦ by
    simpa [ht₁, add_comm t₁ s] using isDetTrajectory_eq_detTrajectory (hγ_traj.shift t₁) hs
  ext p; refine ⟨?_, ?_⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨m, hm⟩ := exists_nat_ge ((t₁ - t) / T')
    have hm_nn : 0 ≤ t + (m : ℝ) * T' - t₁ := by rw [div_le_iff₀ hT'_pos] at hm; linarith
    have hper_m : γ (t + (m : ℝ) * T') = γ t := by
      simpa [nsmul_eq_mul] using hγ_per.nat_mul m t
    rw [← hper_m, show t + (m : ℝ) * T' = t₁ + (t + (m : ℝ) * T' - t₁) by ring,
      hγ_from_t₁ _ hm_nn]
    set s := t + (m : ℝ) * T' - t₁; set T := limitCyclePeriod α
    have hT : 0 < T := limitCyclePeriod_pos hα
    let k : ℕ := ⌊s / T⌋₊
    have hdet_per : ∀ j : ℕ, ∀ u ≥ 0,
        detTrajectory α (planarPt (limitCycleInitRadius α) 0) ((j : ℝ) * T + u) =
          detTrajectory α (planarPt (limitCycleInitRadius α) 0) u := by
      intro j; induction j with
      | zero => intro u _; simp
      | succ j ih =>
        intro u hu
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc,
          ih (T + u) (add_nonneg hT.le hu), detTrajectory_add α _ hT.le hu,
          detTrajectory_limitCycleInit_period hα]
    have hfl_le := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg hm_nn hT.le))
    have hfl_lt := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (s / T))
    have hrem_mem : s - (k : ℝ) * T ∈ Set.Icc 0 T := ⟨by linarith, by linarith⟩
    rw [show s = (k : ℝ) * T + (s - (k : ℝ) * T) by ring, hdet_per k _ hrem_mem.1,
      ← limitCycleTrajectory_eq_detTrajectory_of_mem_Icc hα hrem_mem]
    exact ⟨s - (k : ℝ) * T, rfl⟩
  · rintro ⟨t, rfl⟩
    have hmem : limitCycleTrajectory α t ∈
        limitCycleTrajectory α '' Set.Icc 0 (limitCyclePeriod α) := by
      rw [← limitCycle_eq_image_Icc hα]; exact ⟨t, rfl⟩
    obtain ⟨s, hs, hs_eq⟩ := hmem
    refine ⟨t₁ + s, ?_⟩
    rw [← hs_eq, hγ_from_t₁ s hs.1, ← limitCycleTrajectory_eq_detTrajectory_of_mem_Icc hα hs]

/-- The polar angle winds by `2π` over one period `limitCyclePeriod α` around the origin. -/
theorem detAngle_limitCycleTrajectory_sub {α : ℝ} (hα : 1 ≤ α) :
    detAngle α (limitCycleTrajectory α 0) (limitCyclePeriod α) -
      detAngle α (limitCycleTrajectory α 0) 0 = 2 * Real.pi := by
  have hr_mem := limitCycleInitRadius_mem_Icc hα
  rw [limitCycleTrajectory_zero, detAngle_planarPt_zero (pos_of_mem_Icc_sqrt hr_mem), sub_zero]
  exact (poincareReturnTime_spec hα hr_mem).2.1

private lemma uniform_infDist_limitCycle_of_mem_annulus {α ε : ℝ} (hα : 1 ≤ α) (hε : 0 < ε) :
    ∃ S > 0, ∀ p₀ ∈ annulus, ∀ t ≥ S,
      Metric.infDist (detTrajectory α p₀ t) (limitCycle α) < ε := by
  set tHi0 : ℝ := 4 * Real.pi / (α - 1 / 2)
  set tHi : ℝ := 4 * Real.pi / (2 * α - 1)
  have htHi0_pos : 0 < tHi0 := div_pos (by positivity) (by linarith)
  have htHi_pos : 0 < tHi := div_pos (by positivity) (by linarith)
  set L : ℝ := Real.sqrt 2 * (|α| + 1 + (max (Real.sqrt 6) 3) ^ 2)
  set C_lip : ℝ := Real.exp (L * tHi)
  have hC_pos : 0 < C_lip := Real.exp_pos _
  have hK_lt := poincareContractionFactor_lt_one hα
  have hK_nn : 0 ≤ (poincareContractionFactor α : ℝ) := (poincareContractionFactor α).2
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 3) hC_pos)) hK_lt
  set S : ℝ := tHi0 + ((N : ℝ) + 1) * tHi
  refine ⟨S, by positivity, fun p₀ hp₀ t ht ↦ ?_⟩
  obtain ⟨t₀, ht₀_mem, r₀, hr₀_mem, ht₀_eq⟩ := exists_poincareSection_of_mem_annulus hα hp₀
  have hiter_growth : ∀ m : ℕ,
      poincareIterTime α r₀ (m + 1) - poincareIterTime α r₀ m ≤ tHi ∧
        poincareIterTime α r₀ m ≤ (m : ℝ) * tHi := by
    intro m; induction m with
    | zero =>
      have hspec := poincareReturnTime_spec hα hr₀_mem
      dsimp [poincareIterTime, poincareIterRadius]
      simp only [zero_add, Nat.cast_zero, zero_mul]; exact ⟨by linarith [hspec.2.2.2], le_rfl⟩
    | succ m ih =>
      obtain ⟨hrm, _, _, _⟩ := poincareIter_spec hα hr₀_mem (m + 1)
      have hspec := poincareReturnTime_spec hα hrm
      dsimp [poincareIterTime] at ih ⊢; rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact ⟨by linarith [hspec.2.2.2], by linarith [ih.2, hspec.2.2.2]⟩
  have hiter_top : Tendsto (poincareIterTime α r₀) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
        (div_pos (by positivity : (0 : ℝ) < 4 * Real.pi) (by linarith : 0 < 2 * α + 1)))
    filter_upwards with m; induction m with
    | zero => simp [poincareIterTime]
    | succ m ih =>
      obtain ⟨hrm, _, _, _⟩ := poincareIter_spec hα hr₀_mem m
      have hspec := poincareReturnTime_spec hα hrm
      dsimp [poincareIterTime]; rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith [hspec.2.2.1]
  have ht_ge_N : t₀ + poincareIterTime α r₀ N ≤ t := by
    have hN_le := (hiter_growth N).2; dsimp [S] at ht; linarith [ht₀_mem.2, htHi_pos]
  let P : ℕ → Prop := fun m ↦ t₀ + poincareIterTime α r₀ m ≤ t
  obtain ⟨M, hM_gt⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hiter_top (t - t₀ + 1))
  have hP_bdd : BddAbove {m : ℕ | P m} := by
    refine ⟨M, fun m hm ↦ ?_⟩; by_contra hnot
    have hgt := hM_gt m (le_of_not_ge hnot); change t₀ + poincareIterTime α r₀ m ≤ t at hm; linarith
  let k : ℕ := sSup {m : ℕ | P m}
  have hk_mem : k ∈ {m : ℕ | P m} := Nat.sSup_mem ⟨N, ht_ge_N⟩ hP_bdd
  have hNk : N ≤ k := le_csSup hP_bdd ht_ge_N
  have hk1_not : ¬ P (k + 1) := fun h ↦ Nat.not_succ_le_self k (le_csSup hP_bdd h)
  set s := t - (t₀ + poincareIterTime α r₀ k)
  have hs_nn : 0 ≤ s := by dsimp [s]; linarith [show t₀ + poincareIterTime α r₀ k ≤ t from hk_mem]
  have hs_le : s ≤ tHi := by
    have hlt1 : t < t₀ + poincareIterTime α r₀ (k + 1) := lt_of_not_ge hk1_not
    dsimp [s]; linarith [(hiter_growth k).1]
  obtain ⟨hrk_mem, htk_nn, htraj_k, hv_bound⟩ := poincareIter_spec hα hr₀_mem k
  have hrk_norm : ‖planarPt (poincareIterRadius α r₀ k) 0‖ ≤ Real.sqrt 6 := by
    rw [norm_planarPt_of_nonneg (pos_of_mem_Icc_sqrt hrk_mem).le]; exact hrk_mem.2
  have hpStar_norm : ‖planarPt (limitCycleInitRadius α) 0‖ ≤ Real.sqrt 6 := by
    rw [norm_planarPt_of_nonneg (pos_of_mem_Icc_sqrt (limitCycleInitRadius_mem_Icc hα)).le]
    exact (limitCycleInitRadius_mem_Icc hα).2
  have hdet_t : detTrajectory α p₀ t =
      detTrajectory α (planarPt (poincareIterRadius α r₀ k) 0) s := by
    rw [show t = (t₀ + poincareIterTime α r₀ k) + s by dsimp [s]; ring,
      detTrajectory_add α p₀ (add_nonneg ht₀_mem.1 htk_nn) hs_nn,
      detTrajectory_add α p₀ ht₀_mem.1 htk_nn, ht₀_eq, htraj_k]
  have hcyc_pt : detTrajectory α (planarPt (limitCycleInitRadius α) 0) s ∈ limitCycle α := by
    rw [← limitCycleTrajectory_zero (α := α),
      ← isDetTrajectory_eq_detTrajectory (isDetTrajectory_limitCycleTrajectory hα) hs_nn]
    exact ⟨s, rfl⟩
  have hdist_le : Metric.infDist (detTrajectory α p₀ t) (limitCycle α) ≤
      ‖detTrajectory α (planarPt (poincareIterRadius α r₀ k) 0) s -
        detTrajectory α (planarPt (limitCycleInitRadius α) 0) s‖ := by
    rw [hdet_t]; exact Metric.infDist_le_dist_of_mem hcyc_pt
  have hlip := norm_detTrajectory_sub_le (α := α) hpStar_norm hrk_norm hs_nn
  have hexp_le : Real.exp (L * s) ≤ C_lip :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_le (by positivity))
  have hpt_diff : ‖planarPt (poincareIterRadius α r₀ k) 0 -
      planarPt (limitCycleInitRadius α) 0‖ =
      |poincareIterRadius α r₀ k - limitCycleInitRadius α| := by
    have hsq : ‖planarPt (poincareIterRadius α r₀ k) 0 -
        planarPt (limitCycleInitRadius α) 0‖ ^ 2 =
        (poincareIterRadius α r₀ k - limitCycleInitRadius α) ^ 2 := by simp [norm_sq_eq_sum_sq]
    rw [← sq_abs (poincareIterRadius α r₀ k - limitCycleInitRadius α)] at hsq
    nlinarith [norm_nonneg (planarPt (poincareIterRadius α r₀ k) 0 -
      planarPt (limitCycleInitRadius α) 0),
      abs_nonneg (poincareIterRadius α r₀ k - limitCycleInitRadius α)]
  have hpow := pow_le_pow_of_le_one hK_nn hK_lt.le hNk
  calc Metric.infDist (detTrajectory α p₀ t) (limitCycle α)
    _ ≤ ‖planarPt (poincareIterRadius α r₀ k) 0 -
          planarPt (limitCycleInitRadius α) 0‖ * Real.exp (L * s) := hdist_le.trans hlip
    _ ≤ |poincareIterRadius α r₀ k - limitCycleInitRadius α| * C_lip := by
        rw [hpt_diff]; exact mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
    _ ≤ (18 * ((poincareContractionFactor α : ℝ) ^ k * (1 / 6))) * C_lip :=
        mul_le_mul_of_nonneg_right
          ((abs_radius_sub_le_of_inv_sq hrk_mem (limitCycleInitRadius_mem_Icc hα)).trans
            (mul_le_mul_of_nonneg_left hv_bound (by norm_num))) hC_pos.le
    _ = (poincareContractionFactor α : ℝ) ^ k * (3 * C_lip) := by ring
    _ ≤ (poincareContractionFactor α : ℝ) ^ N * (3 * C_lip) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ < ε := (lt_div_iff₀ (mul_pos (by norm_num) hC_pos)).mp hN

/-- Global attraction: every deterministic trajectory with nonzero initial condition converges
to `limitCycle α` in distance as `t → ∞`. -/
theorem tendsto_infDist_limitCycle {α : ℝ} (hα : 1 ≤ α)
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ≠ 0) :
    Tendsto (fun t ↦ Metric.infDist (detTrajectory α p₀ t) (limitCycle α)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨S, hS_pos, hS_ann⟩ := uniform_infDist_limitCycle_of_mem_annulus hα (half_pos hε)
  set L : ℝ := Real.sqrt 2 * (|α| + 1 + (max (Real.sqrt 7) 3) ^ 2)
  set E : ℝ := Real.exp (L * S)
  have hE_pos : 0 < E := Real.exp_pos _
  let η₁ : ℝ := min (1 / 2) (ε / (4 * E))
  have hη₁_pos : 0 < η₁ := lt_min (by norm_num) (by positivity)
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp
    (eventually_detTrajectory_norm_sq_bounds α hp₀ hη₁_pos)
  refine ⟨max T₁ 0 + S, fun t ht ↦ ?_⟩
  set t₀ := t - S
  have ht₀_ge_T₁ : T₁ ≤ t₀ := by dsimp [t₀]; linarith [le_max_left T₁ 0]
  have ht₀_nn : 0 ≤ t₀ := by dsimp [t₀]; linarith [le_max_right T₁ 0]
  obtain ⟨hlow, hhigh⟩ := hT₁ t₀ ht₀_ge_T₁
  set q := detTrajectory α p₀ t₀
  have hq_norm_pos : 0 < ‖q‖ := norm_pos_iff.mpr (detTrajectory_ne_zero hp₀ ht₀_nn)
  let r' : ℝ := max (Real.sqrt 3) (min (Real.sqrt 6) ‖q‖)
  have hr'_mem : r' ∈ Set.Icc (Real.sqrt 3) (Real.sqrt 6) :=
    ⟨le_max_left _ _, max_le (Real.sqrt_le_sqrt (by norm_num)) (min_le_left _ _)⟩
  let q' : EuclideanSpace ℝ (Fin 2) := (r' / ‖q‖) • q
  have hq'_norm : ‖q'‖ = r' := by
    dsimp [q']; rw [norm_smul, Real.norm_of_nonneg (div_nonneg (pos_of_mem_Icc_sqrt hr'_mem).le
      hq_norm_pos.le), div_mul_cancel₀ _ hq_norm_pos.ne']
  have hq'_ann : q' ∈ annulus := by
    rw [mem_annulus_iff, hq'_norm]; exact sq_bounds_of_mem_Icc_sqrt hr'_mem
  have hq_norm_le7 : ‖q‖ ≤ Real.sqrt 7 :=
    (Real.sqrt_sq hq_norm_pos.le) ▸
      Real.sqrt_le_sqrt (by linarith [min_le_left (1 / 2 : ℝ) (ε / (4 * E))])
  have hq'_norm_le7 : ‖q'‖ ≤ Real.sqrt 7 :=
    hq'_norm ▸ hr'_mem.2.trans (Real.sqrt_le_sqrt (by norm_num))
  have hqq'_diff : ‖q - q'‖ ≤ ε / (4 * E) := by
    have heq : q - q' = (1 - r' / ‖q‖) • q := by dsimp [q']; rw [sub_smul, one_smul]
    rw [heq, norm_smul, Real.norm_eq_abs,
      show |1 - r' / ‖q‖| * ‖q‖ = |‖q‖ - r'| by
        rw [show 1 - r' / ‖q‖ = (‖q‖ - r') / ‖q‖ by field_simp [hq_norm_pos.ne'],
          abs_div, abs_of_pos hq_norm_pos, div_mul_cancel₀ _ hq_norm_pos.ne']]
    have hη_bound : η₁ ≤ ε / (4 * E) := min_le_right _ _
    have hsqrt1_3 : 1 ≤ Real.sqrt 3 := (Real.sqrt_one) ▸ Real.sqrt_le_sqrt (by norm_num)
    have hsqrt1_6 : 1 ≤ Real.sqrt 6 := (Real.sqrt_one) ▸ Real.sqrt_le_sqrt (by norm_num)
    rw [abs_le]; refine ⟨?_, ?_⟩
    · by_cases hge : Real.sqrt 3 ≤ ‖q‖
      · have hr'_le : r' ≤ ‖q‖ := max_le hge (min_le_right _ _); linarith
      · push Not at hge
        have hr'_eq : r' = Real.sqrt 3 := by
          dsimp [r']
          rw [min_eq_right (hge.le.trans (Real.sqrt_le_sqrt (by norm_num))), max_eq_left hge.le]
        have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3); nlinarith
    · by_cases hle : ‖q‖ ≤ Real.sqrt 6
      · have hr'_ge : ‖q‖ ≤ r' :=
          (le_min hle (le_refl ‖q‖)).trans
            (le_max_right (Real.sqrt 3) (min (Real.sqrt 6) ‖q‖))
        linarith
      · push Not at hle
        have hr'_eq : r' = Real.sqrt 6 := by
          dsimp [r']; rw [min_eq_left hle.le, max_eq_right (Real.sqrt_le_sqrt (by norm_num))]
        have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6); nlinarith
  have hdet_split : detTrajectory α p₀ t = detTrajectory α q S := by
    rw [show t = t₀ + S by dsimp [t₀]; ring, detTrajectory_add α p₀ ht₀_nn hS_pos.le]
  have hlip := norm_detTrajectory_sub_le (α := α) hq'_norm_le7 hq_norm_le7 hS_pos.le
  rw [← hdet_split] at hlip
  have htri := Metric.infDist_le_infDist_add_dist (x := detTrajectory α p₀ t)
    (y := detTrajectory α q' S) (s := limitCycle α)
  rw [dist_eq_norm] at htri
  have hq'_inf := hS_ann q' hq'_ann S le_rfl
  have hdiff_bound : ‖detTrajectory α p₀ t - detTrajectory α q' S‖ ≤ ε / 4 := by
    calc ‖detTrajectory α p₀ t - detTrajectory α q' S‖
      _ ≤ ‖q - q'‖ * E := hlip
      _ ≤ (ε / (4 * E)) * E := mul_le_mul_of_nonneg_right hqq'_diff hE_pos.le
      _ = ε / 4 := by field_simp [hE_pos.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]; linarith

/-- Quarter-turn invariance: `rot90 '' limitCycle α = limitCycle α`. -/
theorem rot90_image_limitCycle {α : ℝ} (hα : 1 ≤ α) :
    rot90 '' limitCycle α = limitCycle α := by
  apply limitCycle_unique hα
  refine ⟨fun t ↦ rot90 (limitCycleTrajectory α t), limitCyclePeriod α,
    limitCyclePeriod_pos hα, (isDetTrajectory_limitCycleTrajectory hα).rot90_traj,
    fun t ↦ by dsimp only; rw [(periodic_limitCycleTrajectory hα) t], fun t h0 ↦ ?_, ?_⟩
  · have hnorm := congrArg norm h0
    rw [norm_rot90, norm_zero, norm_eq_zero] at hnorm
    exact ne_zero_of_mem_annulus (limitCycleTrajectory_mem_annulus hα t) hnorm
  · ext x; simp [limitCycle]

/-- Advancing by one quarter-period along `limitCycleTrajectory α` applies `rot90`. -/
theorem limitCycleTrajectory_add_quarter_period {α : ℝ} (hα : 1 ≤ α) (t : ℝ) :
    limitCycleTrajectory α (t + limitCyclePeriod α / 4) =
      rot90 (limitCycleTrajectory α t) := by
  set T := limitCyclePeriod α; have hT : 0 < T := limitCyclePeriod_pos hα
  set pStar := planarPt (limitCycleInitRadius α) 0
  have hr_mem := limitCycleInitRadius_mem_Icc hα; have hr_pos := pos_of_mem_Icc_sqrt hr_mem
  have hp_mem := planarPt_mem_annulus_of_mem_Icc hr_mem
  have hp_ne := planarPt_ne_zero_of_pos hr_pos
  have hrot_mem : rot90 pStar ∈ limitCycle α := by
    rw [← rot90_image_limitCycle hα]; exact ⟨pStar, ⟨0, limitCycleTrajectory_zero⟩, rfl⟩
  rw [limitCycle_eq_image_Icc hα] at hrot_mem
  obtain ⟨τq, hτq_mem, hτq_eq⟩ := hrot_mem
  rw [limitCycleTrajectory_eq_detTrajectory_of_mem_Icc hα hτq_mem] at hτq_eq
  have hτq_lt_T : τq < T := lt_of_le_of_ne hτq_mem.2 fun h_eq ↦ by
    rw [h_eq, detTrajectory_limitCycleInit_period hα] at hτq_eq
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hτq_eq
    simp only [pStar, rot90_apply_zero, planarPt_apply_zero, planarPt_apply_one] at h0
    linarith
  have hτq_pos : 0 < τq := lt_of_le_of_ne hτq_mem.1 fun h_eq ↦ by
    rw [← h_eq, detTrajectory_zero] at hτq_eq
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hτq_eq
    simp only [pStar, rot90_apply_zero, planarPt_apply_zero, planarPt_apply_one] at h0
    linarith
  have hdet_shift : ∀ s ≥ 0, detTrajectory α pStar (s + τq) = rot90 (detTrajectory α pStar s) :=
    fun s hs ↦ by
      rw [add_comm, detTrajectory_add α pStar hτq_mem.1 hs, hτq_eq, detTrajectory_rot90 α pStar hs]
  have hang_τq : detAngle α pStar τq = Real.pi / 2 := by
    have hmono := strictMonoOn_detAngle_of_mem_annulus hα hp_mem
    have hang_pos : 0 < detAngle α pStar τq :=
      (detAngle_planarPt_zero (α := α) hr_pos) ▸ hmono le_rfl hτq_mem.1 hτq_pos
    have hang_lt : detAngle α pStar τq < 2 * Real.pi :=
      (poincareReturnTime_spec hα hr_mem).2.1 ▸
        hmono hτq_mem.1 (limitCyclePeriod_pos hα).le hτq_lt_T
    have hpol := detTrajectory_eq_polar (α := α) hp_ne hτq_mem.1
    rw [hτq_eq, norm_rot90, norm_planarPt_of_nonneg hr_pos.le] at hpol
    have hcos0 : Real.cos (detAngle α pStar τq) = 0 := by
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hpol
      simp only [pStar, rot90_apply_zero, planarPt_apply_one, neg_zero, planarPt_apply_zero] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left hr_pos.ne'
    have hsin1 : Real.sin (detAngle α pStar τq) = 1 := by
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hpol
      simp only [pStar, rot90_apply_one, planarPt_apply_zero, planarPt_apply_one] at h1; nlinarith
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos0
    have hk_ge : (0 : ℤ) ≤ k := by
      by_contra hnot; have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith [Real.pi_pos]
    have hk_le : k ≤ 1 := by
      by_contra hnot; have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
      nlinarith [Real.pi_pos]
    interval_cases k
    · simpa using hk
    · rw [hk, Int.cast_one] at hsin1
      have h3pi : (2 * (1 : ℝ) + 1) * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [h3pi, Real.sin_add_pi, Real.sin_pi_div_two] at hsin1; norm_num at hsin1
  have hang_shift : ∀ s ≥ 0, detAngle α pStar (s + τq) = detAngle α pStar s + Real.pi / 2 := by
    intro s hs
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rw [zero_add, detAngle_planarPt_zero hr_pos, zero_add, hang_τq]
    · have hcont : ContinuousOn (fun u ↦ detAngle α pStar (u + τq) - detAngle α pStar u)
          (Set.Icc 0 s) :=
        ((continuousOn_detAngle hp_ne).comp (continuous_id.add continuous_const).continuousOn
          fun (u : ℝ) (hu : u ∈ Set.Icc 0 s) ↦ add_nonneg hu.1 hτq_mem.1).sub
          ((continuousOn_detAngle hp_ne).mono Set.Icc_subset_Ici_self)
      have hderiv : ∀ u ∈ interior (Set.Icc 0 s),
          HasDerivWithinAt (fun x ↦ detAngle α pStar (x + τq) - detAngle α pStar x)
            0 (interior (Set.Icc 0 s)) u := by
        intro u hu; rw [interior_Icc] at hu; have hu_pos : 0 < u := hu.1
        have hd1 := hasDerivAt_detAngle (α := α) hp_ne (add_pos hu_pos hτq_pos)
        have hd2 := hasDerivAt_detAngle (α := α) hp_ne hu_pos
        have hd1' : HasDerivAt (detAngle α pStar)
            (deriv (detAngle α pStar) (u + τq)) (u + τq) := by
          rw [hd1.deriv]; exact hd1
        have h1 := HasDerivAt.scomp u hd1' ((hasDerivAt_id u).add_const τq)
        rw [one_smul] at h1
        refine ((h1.sub hd2).hasDerivWithinAt).congr_deriv ?_
        have hsh : detTrajectory α (planarPt (limitCycleInitRadius α) 0) (u + τq) =
            rot90 (detTrajectory α (planarPt (limitCycleInitRadius α) 0) u) :=
          hdet_shift u hu_pos.le
        rw [hd1.deriv, hsh, norm_rot90, rot90_apply_zero, rot90_apply_one]
        ring
      have heq := le_antisymm
        (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 s) hcont hderiv
          (fun _ _ ↦ le_rfl) ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs)
        (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s) hcont hderiv
          (fun _ _ ↦ le_rfl) ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs)
      simp only [zero_add] at heq; rw [detAngle_planarPt_zero hr_pos, sub_zero] at heq
      linarith [hang_τq]
  have h4τq : 4 * τq = T := by
    have h4_ang : detAngle α pStar (4 * τq) = 2 * Real.pi := by
      have h2 := hang_shift τq hτq_mem.1
      have h3 := hang_shift (2 * τq) (by positivity)
      have h4 := hang_shift (3 * τq) (by positivity)
      rw [show τq + τq = 2 * τq by ring] at h2
      rw [show 2 * τq + τq = 3 * τq by ring] at h3
      rw [show 3 * τq + τq = 4 * τq by ring] at h4
      linarith [hang_τq]
    exact poincareReturnTime_unique hα hr_mem (by positivity) h4_ang
  have hτq_eq_div : τq = T / 4 := by linarith
  have htraj_shift_nonneg : ∀ s ≥ 0,
      limitCycleTrajectory α (s + T / 4) = rot90 (limitCycleTrajectory α s) := by
    intro s hs
    have hdet : ∀ u ≥ 0, limitCycleTrajectory α u = detTrajectory α pStar u := fun u hu ↦ by
      simpa [limitCycleTrajectory_zero] using
        isDetTrajectory_eq_detTrajectory (isDetTrajectory_limitCycleTrajectory hα) hu
    rw [hdet (s + T / 4) (by positivity), hdet s hs, ← hτq_eq_div, hdet_shift s hs]
  obtain ⟨m, hm⟩ := exists_nat_ge (-t / T)
  have hm_nn : 0 ≤ t + (m : ℝ) * T := by rw [div_le_iff₀ hT] at hm; linarith
  have hper_m : ∀ u : ℝ, limitCycleTrajectory α (u + (m : ℝ) * T) = limitCycleTrajectory α u :=
    fun u ↦ by simpa [nsmul_eq_mul] using (periodic_limitCycleTrajectory hα).nat_mul m u
  rw [← hper_m (t + T / 4), show t + T / 4 + (m : ℝ) * T = (t + (m : ℝ) * T) + T / 4 by ring,
    htraj_shift_nonneg (t + (m : ℝ) * T) hm_nn, hper_m t]

/-- Advancing by one half-period along `limitCycleTrajectory α` negates the position. -/
theorem limitCycleTrajectory_add_half_period {α : ℝ} (hα : 1 ≤ α) (t : ℝ) :
    limitCycleTrajectory α (t + limitCyclePeriod α / 2) = -limitCycleTrajectory α t := by
  set T := limitCyclePeriod α
  rw [show t + T / 2 = (t + T / 4) + T / 4 by ring,
    limitCycleTrajectory_add_quarter_period hα (t + T / 4),
    limitCycleTrajectory_add_quarter_period hα t, rot90_rot90]

/-- Existence and uniqueness of the deterministic limit cycle:
for every $\alpha \ge 1$, the deterministic system admits a unique non-constant periodic orbit
$\mathscr{C}_\alpha = \mathrm{limitCycle}\ \alpha \subseteq \mathcal{A}$, with minimal period
$T_\alpha$ satisfying $\frac{4\pi}{2\alpha + 1} \le T_\alpha \le \frac{4\pi}{2\alpha - 1}$,
winding number $1$ around the origin, global attraction for every $p_0 \ne 0$, and quarter-turn
$\pi/2$-rotation symmetry. -/
theorem limitCycle_exists_unique {α : ℝ} (hα : 1 ≤ α) :
    IsPeriodicOrbit α (limitCycle α) ∧
      IsMinimalPeriod α (limitCycle α) (limitCyclePeriod α) ∧
      (∀ C : Set (EuclideanSpace ℝ (Fin 2)), IsPeriodicOrbit α C → C = limitCycle α) ∧
      (limitCycle α ⊆ annulus ∧ IsCompact (limitCycle α) ∧ IsClosed (limitCycle α) ∧
        (limitCycle α).Nonempty) ∧
      (4 * Real.pi / (2 * α + 1) ≤ limitCyclePeriod α ∧
        limitCyclePeriod α ≤ 4 * Real.pi / (2 * α - 1)) ∧
      (detAngle α (limitCycleTrajectory α 0) (limitCyclePeriod α) -
        detAngle α (limitCycleTrajectory α 0) 0 = 2 * Real.pi) ∧
      (∀ p₀ : EuclideanSpace ℝ (Fin 2), p₀ ≠ 0 →
        Tendsto (fun t ↦ Metric.infDist (detTrajectory α p₀ t) (limitCycle α)) atTop (𝓝 0)) ∧
      (rot90 '' limitCycle α = limitCycle α ∧
        ∀ t : ℝ, limitCycleTrajectory α (t + limitCyclePeriod α / 2) =
          -limitCycleTrajectory α t) :=
  ⟨isPeriodicOrbit_limitCycle hα,
    isMinimalPeriod_limitCycle hα,
    fun _ hC ↦ limitCycle_unique hα hC,
    ⟨limitCycle_subset_annulus hα, isCompact_limitCycle hα, isClosed_limitCycle hα,
      nonempty_limitCycle α⟩,
    limitCyclePeriod_bounds hα,
    detAngle_limitCycleTrajectory_sub hα,
    fun _ hp₀ ↦ tendsto_infDist_limitCycle hα hp₀,
    ⟨rot90_image_limitCycle hα, limitCycleTrajectory_add_half_period hα⟩⟩

/-! ### First and second coordinate averages along the limit cycle -/

/-- Coordinate means and mean squares along the limit cycle:
for every $\alpha \ge 1$ and every $T_\alpha$-periodic solution $\gamma$ tracing
$\mathscr{C}_\alpha$, both coordinates have zero mean over $[0, T_\alpha]$ and equal mean square
bounded in $[3/2, 3]$. -/
theorem square_average_limitCycle {α : ℝ} (hα : 1 ≤ α)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ_traj : IsDetTrajectory α γ)
    (hγ_range : Set.range γ = limitCycle α)
    (hγ_per : Function.Periodic γ (limitCyclePeriod α)) :
    ((1 / limitCyclePeriod α) * ∫ t in (0 : ℝ)..limitCyclePeriod α, γ t 0 = 0 ∧
      (1 / limitCyclePeriod α) * ∫ t in (0 : ℝ)..limitCyclePeriod α, γ t 1 = 0) ∧
      ((1 / limitCyclePeriod α) * ∫ t in (0 : ℝ)..limitCyclePeriod α, γ t 0 ^ 2 =
        (1 / limitCyclePeriod α) * ∫ t in (0 : ℝ)..limitCyclePeriod α, γ t 1 ^ 2) ∧
      (3 / 2 ≤ (1 / limitCyclePeriod α) * ∫ t in (0 : ℝ)..limitCyclePeriod α, γ t 0 ^ 2 ∧
        (1 / limitCyclePeriod α) * ∫ t in (0 : ℝ)..limitCyclePeriod α, γ t 0 ^ 2 ≤ 3) := by
  set T := limitCyclePeriod α; have hT : 0 < T := limitCyclePeriod_pos hα
  obtain ⟨t₀, ht₀⟩ := (hγ_range ▸ ⟨0, rfl⟩ : γ 0 ∈ limitCycle α)
  have hγ_shift_eq : ∀ t : ℝ, γ t = limitCycleTrajectory α (t₀ + t) := by
    intro t; obtain ⟨m, hm⟩ := exists_nat_ge (-t / T)
    have hm_nn : 0 ≤ t + (m : ℝ) * T := by rw [div_le_iff₀ hT] at hm; linarith
    have hforw : ∀ s ≥ 0, γ s = limitCycleTrajectory α (t₀ + s) := by
      intro s hs
      have h1 := isDetTrajectory_eq_detTrajectory hγ_traj hs
      have h2 := isDetTrajectory_eq_detTrajectory
        ((isDetTrajectory_limitCycleTrajectory hα).shift t₀) hs
      rw [zero_add, ht₀] at h2; rw [add_comm t₀ s, h1, h2]
    have hp1 : γ (t + (m : ℝ) * T) = γ t := by
      simpa [nsmul_eq_mul] using hγ_per.nat_mul m t
    have hp2 : limitCycleTrajectory α (t₀ + (t + (m : ℝ) * T)) =
        limitCycleTrajectory α (t₀ + t) := by
      simpa [nsmul_eq_mul, add_assoc] using (periodic_limitCycleTrajectory hα).nat_mul m (t₀ + t)
    rw [← hp1, hforw _ hm_nn, hp2]
  have hγ_quarter : ∀ t : ℝ, γ (t + T / 4) = rot90 (γ t) := fun t ↦ by
    rw [hγ_shift_eq (t + T / 4), hγ_shift_eq t, show t₀ + (t + T / 4) = (t₀ + t) + T / 4 by ring]
    exact limitCycleTrajectory_add_quarter_period hα (t₀ + t)
  have hγ_half : ∀ t : ℝ, γ (t + T / 2) = -γ t := fun t ↦ by
    rw [hγ_shift_eq (t + T / 2), hγ_shift_eq t, show t₀ + (t + T / 2) = (t₀ + t) + T / 2 by ring]
    exact limitCycleTrajectory_add_half_period hα (t₀ + t)
  have hc_cont : ∀ i : Fin 2, Continuous (fun t ↦ γ t i) := fun i ↦
    ((continuous_apply i).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).comp
      hγ_traj.continuous
  have hc_per : ∀ i : Fin 2, Function.Periodic (fun t ↦ γ t i) T := fun i t ↦
    congrArg (fun p ↦ p i) (hγ_per t)
  have hmean : ∀ i : Fin 2, ∫ t in (0 : ℝ)..T, γ t i = 0 := by
    intro i
    have hshift : ∫ t in (0 : ℝ)..T, γ (t + T / 2) i = ∫ t in (0 : ℝ)..T, γ t i := by
      rw [intervalIntegral.integral_comp_add_right (a := 0) (b := T) (fun t ↦ γ t i) (T / 2),
        zero_add, add_comm, (hc_per i).intervalIntegral_add_eq (T / 2) 0, zero_add]
    have hneg : ∫ t in (0 : ℝ)..T, γ (t + T / 2) i = -(∫ t in (0 : ℝ)..T, γ t i) := by
      simp_rw [hγ_half, PiLp.neg_apply]; exact intervalIntegral.integral_neg
    linarith
  have hsq_eq : ∫ t in (0 : ℝ)..T, γ t 0 ^ 2 = ∫ t in (0 : ℝ)..T, γ t 1 ^ 2 := by
    have hc1sq_per : Function.Periodic (fun t ↦ γ t 1 ^ 2) T := fun t ↦ by
      dsimp only; exact congrArg (· ^ 2) (hc_per 1 t)
    have hshift : ∫ t in (0 : ℝ)..T, γ (t + T / 4) 1 ^ 2 = ∫ t in (0 : ℝ)..T, γ t 1 ^ 2 := by
      rw [intervalIntegral.integral_comp_add_right (a := 0) (b := T) (fun t ↦ γ t 1 ^ 2) (T / 4),
        zero_add, add_comm, hc1sq_per.intervalIntegral_add_eq (T / 4) 0, zero_add]
    have hrot : ∀ t : ℝ, γ (t + T / 4) 1 ^ 2 = γ t 0 ^ 2 := fun t ↦ by
      rw [hγ_quarter t, rot90_apply_one]
    simp_rw [hrot] at hshift; exact hshift
  have hsum_int : ∫ t in (0 : ℝ)..T, (γ t 0 ^ 2 + γ t 1 ^ 2) =
      2 * ∫ t in (0 : ℝ)..T, γ t 0 ^ 2 := by
    have hadd := intervalIntegral.integral_add (μ := MeasureTheory.volume)
      (((hc_cont 0).pow 2).intervalIntegrable 0 T)
      (((hc_cont 1).pow 2).intervalIntegrable 0 T)
    simp only [Pi.pow_apply] at hadd; linarith
  have hnorm_bounds : ∀ t ∈ Set.Icc (0 : ℝ) T,
      (3 : ℝ) ≤ γ t 0 ^ 2 + γ t 1 ^ 2 ∧ γ t 0 ^ 2 + γ t 1 ^ 2 ≤ 6 := by
    intro t _
    have hmem : γ t ∈ annulus := limitCycle_subset_annulus hα (hγ_range ▸ ⟨t, rfl⟩)
    rw [mem_annulus_iff, norm_sq_eq_sum_sq] at hmem; exact hmem
  have hint_lo : 3 * T ≤ ∫ t in (0 : ℝ)..T, (γ t 0 ^ 2 + γ t 1 ^ 2) := by
    have h := intervalIntegral.integral_mono_on hT.le
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      ((((hc_cont 0).pow 2).add ((hc_cont 1).pow 2)).intervalIntegrable 0 T)
      fun t ht ↦ (hnorm_bounds t ht).1
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
  have hint_hi : ∫ t in (0 : ℝ)..T, (γ t 0 ^ 2 + γ t 1 ^ 2) ≤ 6 * T := by
    have h := intervalIntegral.integral_mono_on hT.le
      ((((hc_cont 0).pow 2).add ((hc_cont 1).pow 2)).intervalIntegrable 0 T)
      (intervalIntegrable_const (μ := MeasureTheory.volume)) fun t ht ↦ (hnorm_bounds t ht).2
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · rw [hmean 0, mul_zero]
  · rw [hmean 1, mul_zero]
  · rw [hsq_eq]
  · rw [one_div, inv_mul_eq_div, le_div_iff₀ hT]; linarith
  · rw [one_div, inv_mul_eq_div, div_le_iff₀ hT]; linarith

end

end Papers.arxiv_2604_11134
