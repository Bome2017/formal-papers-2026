module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, "Feature Normalization under
   Finite Training Budgets", arXiv:2610.16845 (v1), https://arxiv.org/abs/2610.16845. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16845.LimitingTransient
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Limiting Trajectory Reduction and Rate Regularity

Appendix B.4 trajectory reductions, time monotonicity, reflection domination, and uniform
rate-Lipschitz bounds for the continuous-time limiting trajectories of `arXiv:2610.16845v1`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_16845.limitingTrajectoryStd_ge_min_endpoints` /
  `limitingTrajectoryUnscaled_ge_min_endpoints`: endpoint minimum bounds from time monotonicity on
  `0 < α < 2`.
* `Papers.arxiv_2610_16845.limitingTrajectoryStd_two_sub_le` /
  `limitingTrajectoryUnscaled_two_sub_le`: reflection domination on `α ∈ (1, 2)` by `2 - α`.
* `Papers.arxiv_2610_16845.limit_trajectory_reduction_standardized` /
  `limit_trajectory_reduction_unscaled` / `limit_trajectory_reduction`: trajectory reduction
  `Ψ_A(α, t) ≥ L_A(T)` for `0 ≤ α ≤ 2` and `0 ≤ t ≤ T` (`eq:limit-trajectory-reduction`).
* `Papers.arxiv_2610_16845.limitingTrajectoryStd_lipschitz_rate` /
  `limitingTrajectoryUnscaled_lipschitz_rate`: uniform rate-Lipschitz bounds on
  `[0, 3] × [0, T₁]`.
* `Papers.arxiv_2610_16845.abs_limitingOracleRisk_standardized_sub_le` /
  `abs_limitingOracleRisk_unscaled_sub_le`: uniform time-Lipschitz bounds for `L_S` and `L_U`.

## Source correspondence

* Appendix B (`sec:oracle-limit-proofs`), Subsection B.4 (`main.tex` lines 1287–1315), including
  `eq:limit-trajectory-reduction` (line 1309), and Subsection B.5 time-Lipschitz bounds
  (`main.tex` lines 1358–1365) of `arXiv:2610.16845v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16845

open Filter
open scoped Topology

/-! ### Derivative and Lipschitz Regularity of `expDecayKernel` -/

private lemma abs_sub_le_of_hasDerivAt {f f' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ Set.Icc a b, |f' x| ≤ M) :
    |f b - f a| ≤ M * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ hf x)
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
    rw [← hslope, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
    exact mul_le_mul_of_nonneg_right (hf' ξ ⟨hξ.1.le, hξ.2.le⟩) (sub_nonneg.mpr hab)

private noncomputable def expDecayKernelDeriv (x : ℝ) : ℝ :=
  if x = 0 then -1 / 2 else (Real.exp (-x) * (1 + x) - 1) / x ^ 2

private lemma abs_exp_neg_sub_taylor_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp (-x) - 1 + x - x ^ 2 / 2| ≤ |x| ^ 3 := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (-u) - 1 + u - u ^ 2 / 2
  let g' : ℝ → ℝ := fun u ↦ -(Real.exp (-u) - 1 - (-u))
  have hg : ∀ u, HasDerivAt g (g' u) u := fun u ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) u u := by
      simpa using (hasDerivAt_pow 2 u).div_const 2
    exact (((h1.sub_const 1).add (hasDerivAt_id u)).sub h2).congr_deriv (by dsimp [g']; ring)
  have hg' : ∀ u, |u| ≤ |x| → |g' u| ≤ x ^ 2 := fun u hu ↦ by
    dsimp [g']; rw [abs_neg]
    have h1 : |-u| ≤ 1 := by rw [abs_neg]; exact hu.trans hx
    have h2 := Real.abs_exp_sub_one_sub_id_le h1
    rw [neg_sq] at h2
    exact h2.trans (sq_le_sq.mpr hu)
  have hg0 : g 0 = 0 := by simp [g]
  rcases le_total 0 x with hx0 | hx0
  · have hmv := abs_sub_le_of_hasDerivAt hx0 hg fun u hu ↦
      hg' u (by rw [abs_of_nonneg hu.1, abs_of_nonneg hx0]; exact hu.2)
    rw [hg0, sub_zero, sub_zero] at hmv
    refine hmv.trans_eq ?_
    rw [abs_of_nonneg hx0]; ring
  · have hmv := abs_sub_le_of_hasDerivAt hx0 hg fun u hu ↦
      hg' u (by rw [abs_of_nonpos hu.2, abs_of_nonpos hx0]; linarith only [hu.1])
    rw [hg0, zero_sub, abs_neg] at hmv
    refine hmv.trans_eq ?_
    rw [abs_of_nonpos hx0, zero_sub]; ring

private lemma hasDerivAt_expDecayKernel (x : ℝ) :
    HasDerivAt expDecayKernel (expDecayKernelDeriv x) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [expDecayKernelDeriv, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
    have hle : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖t⁻¹ • (expDecayKernel (0 + t) - expDecayKernel 0) -
        (-1 / 2)‖ ≤ |t| := by
      have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht ht0
      have htne : t ≠ 0 := ht0
      have htabs : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
      rw [zero_add, expDecayKernel_zero, expDecayKernel_of_ne_zero htne, smul_eq_mul,
        Real.norm_eq_abs]
      have hid : t⁻¹ * ((1 - Real.exp (-t)) / t - 1) - (-1 / 2) =
          -(Real.exp (-t) - 1 + t - t ^ 2 / 2) / t ^ 2 := by
        field_simp [htne]; ring
      rw [hid, abs_div, abs_neg, abs_pow, sq_abs]
      refine (div_le_iff₀ (sq_pos_of_ne_zero htne)).mpr ?_
      exact (abs_exp_neg_sub_taylor_le htabs).trans_eq (by rw [← sq_abs]; ring)
    have hlim : Tendsto abs (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hle
  · rw [expDecayKernelDeriv, ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    let f : ℝ → ℝ := fun u ↦ (1 - Real.exp (-u)) / u
    have hev : expDecayKernel =ᶠ[𝓝 x] f :=
      Filter.Eventually.mono (isOpen_ne.mem_nhds hx) fun u hu ↦ expDecayKernel_of_ne_zero hu
    have hnum : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (Real.exp (-x)) x := by
      simpa using ((hasDerivAt_id x).neg.exp).const_sub 1
    have hdiv : HasDerivAt f ((Real.exp (-x) * x - (1 - Real.exp (-x)) * 1) / x ^ 2) x :=
      hnum.div (hasDerivAt_id x) hx
    refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
    ring

private lemma abs_expDecayKernelDeriv_le (x : ℝ) :
    |expDecayKernelDeriv x| ≤ Real.exp (max (-x) 0) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [expDecayKernelDeriv, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    norm_num
  · rw [expDecayKernelDeriv, ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    let h : ℝ → ℝ := fun u ↦ Real.exp (-u) * (1 + u) - 1
    let h' : ℝ → ℝ := fun u ↦ -u * Real.exp (-u)
    have hh : ∀ u, HasDerivAt h (h' u) u := fun u ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-u)) u := by
        simpa using (hasDerivAt_id u).neg.exp
      have h2 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 u := by
        simpa using (hasDerivAt_id u).const_add 1
      exact ((h1.mul h2).sub_const 1).congr_deriv (by dsimp [h']; ring)
    have hh0 : h 0 = 0 := by simp [h]
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    have hbd : |h x| ≤ Real.exp (max (-x) 0) * x ^ 2 := by
      rcases le_total 0 x with hx0 | hx0
      · have hmv := abs_sub_le_of_hasDerivAt hx0 hh fun u hu ↦ by
          dsimp [h']
          rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_nonneg hu.1]
          have hexp : Real.exp (-u) ≤ Real.exp (max (-x) 0) :=
            Real.exp_le_exp.mpr (le_trans (by linarith only [hu.1]) (le_max_right (-x) 0))
          exact mul_le_mul hu.2 hexp (Real.exp_pos _).le hx0
        rw [hh0, sub_zero, sub_zero] at hmv
        refine hmv.trans_eq (by ring)
      · have hmv := abs_sub_le_of_hasDerivAt hx0 hh fun u hu ↦ by
          dsimp [h']
          rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_nonpos hu.2]
          have hexp : Real.exp (-u) ≤ Real.exp (max (-x) 0) :=
            Real.exp_le_exp.mpr (le_trans (by linarith only [hu.1]) (le_max_left (-x) 0))
          exact mul_le_mul (b := -x) (by linarith only [hu.1]) hexp (Real.exp_pos _).le
            (by linarith only [hx0])
        rw [hh0, zero_sub, abs_neg, zero_sub] at hmv
        refine hmv.trans_eq (by ring)
    rw [abs_div, abs_pow, sq_abs]
    exact (div_le_iff₀ hx2).mpr hbd

/-! ### Appendix B.4: Time Monotonicity, Reflection Domination, and Trajectory Reduction -/

private lemma limitingDecayRate_pos_of_mem_Ioo {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    0 < limitingDecayRate α := by
  rw [limitingDecayRate_def]
  exact mul_pos hα0 (sub_pos.mpr hα2)

private lemma limitingTrajectoryStd_sub_eq {s r ν α t₁ t₂ : ℝ} (hα : 2 - α ≠ 0) :
    limitingTrajectoryStd s r ν α t₂ - limitingTrajectoryStd s r ν α t₁ =
      ((initialSubgroupSignal s r - ν * α / (2 - α)) / 2) *
        (Real.exp (-t₂ * limitingDecayRate α) - Real.exp (-t₁ * limitingDecayRate α)) := by
  rw [limitingTrajectoryStd_eq_limitingObjective s r ν α t₂ hα,
    limitingTrajectoryStd_eq_limitingObjective s r ν α t₁ hα,
    limitingObjective_standardized, limitingObjective_standardized,
    limitingDecayFactor_def, limitingDecayFactor_def]
  ring

/-- For `0 < α < 2`, `limitingTrajectoryStd s r ν α` is monotone (nondecreasing or nonincreasing)
in time `t`. -/
theorem limitingTrajectoryStd_time_mono_or_anti (s r ν : ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    (∀ t₁ t₂, t₁ ≤ t₂ → limitingTrajectoryStd s r ν α t₁ ≤ limitingTrajectoryStd s r ν α t₂) ∨
      (∀ t₁ t₂, t₁ ≤ t₂ →
        limitingTrajectoryStd s r ν α t₂ ≤ limitingTrajectoryStd s r ν α t₁) := by
  have hd : 0 < limitingDecayRate α := limitingDecayRate_pos_of_mem_Ioo hα0 hα2
  have h2α : 2 - α ≠ 0 := sub_ne_zero.mpr hα2.ne'
  have hexp : ∀ {t₁ t₂ : ℝ}, t₁ ≤ t₂ →
      Real.exp (-t₂ * limitingDecayRate α) ≤ Real.exp (-t₁ * limitingDecayRate α) :=
    fun ht ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ht) hd.le)
  rcases le_total (initialSubgroupSignal s r) (ν * α / (2 - α)) with hle | hle
  · left; intro t₁ t₂ ht
    have hdiff :=
      limitingTrajectoryStd_sub_eq (s := s) (r := r) (ν := ν) (t₁ := t₁) (t₂ := t₂) h2α
    have hnonpos : (initialSubgroupSignal s r - ν * α / (2 - α)) / 2 ≤ 0 := by linarith only [hle]
    have hprod : 0 ≤ ((initialSubgroupSignal s r - ν * α / (2 - α)) / 2) *
        (Real.exp (-t₂ * limitingDecayRate α) - Real.exp (-t₁ * limitingDecayRate α)) :=
      mul_nonneg_of_nonpos_of_nonpos hnonpos (sub_nonpos.mpr (hexp ht))
    linarith only [hdiff, hprod]
  · right; intro t₁ t₂ ht
    have hdiff :=
      limitingTrajectoryStd_sub_eq (s := s) (r := r) (ν := ν) (t₁ := t₁) (t₂ := t₂) h2α
    have hnonneg : 0 ≤ (initialSubgroupSignal s r - ν * α / (2 - α)) / 2 := by linarith only [hle]
    have hprod : ((initialSubgroupSignal s r - ν * α / (2 - α)) / 2) *
        (Real.exp (-t₂ * limitingDecayRate α) - Real.exp (-t₁ * limitingDecayRate α)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hnonneg (sub_nonpos.mpr (hexp ht))
    linarith only [hdiff, hprod]

/-- For `0 < α < 2` and `t₁ ≤ t ≤ t₂`, `limitingTrajectoryStd s r ν α t` lies above the smaller
endpoint value. -/
theorem limitingTrajectoryStd_ge_min_endpoints (s r ν : ℝ) {α t₁ t t₂ : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (ht1 : t₁ ≤ t) (ht2 : t ≤ t₂) :
    min (limitingTrajectoryStd s r ν α t₁) (limitingTrajectoryStd s r ν α t₂) ≤
      limitingTrajectoryStd s r ν α t := by
  rcases limitingTrajectoryStd_time_mono_or_anti s r ν hα0 hα2 with hmono | hanti
  · exact (min_le_left _ _).trans (hmono t₁ t ht1)
  · exact (min_le_right _ _).trans (hanti t t₂ ht2)

private lemma limitingTrajectoryUnscaled_sub_eq {r ν α t₁ t₂ : ℝ} (hα : 2 - α ≠ 0) :
    limitingTrajectoryUnscaled r ν α t₂ - limitingTrajectoryUnscaled r ν α t₁ =
      ((r - α * (ν + unscaledCommonNoise ν α) / (2 - α)) / 2) *
        (Real.exp (-t₂ * limitingDecayRate α) - Real.exp (-t₁ * limitingDecayRate α)) := by
  rw [limitingTrajectoryUnscaled_eq_limitingObjective 0 r ν α t₂ hα,
    limitingTrajectoryUnscaled_eq_limitingObjective 0 r ν α t₁ hα,
    limitingObjective_unscaled, limitingObjective_unscaled,
    limitingDecayFactor_def, limitingDecayFactor_def]
  ring

/-- For `0 < α < 2`, `limitingTrajectoryUnscaled r ν α` is monotone (nondecreasing or
nonincreasing) in time `t`. -/
theorem limitingTrajectoryUnscaled_time_mono_or_anti (r ν : ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    (∀ t₁ t₂, t₁ ≤ t₂ →
        limitingTrajectoryUnscaled r ν α t₁ ≤ limitingTrajectoryUnscaled r ν α t₂) ∨
      (∀ t₁ t₂, t₁ ≤ t₂ →
        limitingTrajectoryUnscaled r ν α t₂ ≤ limitingTrajectoryUnscaled r ν α t₁) := by
  have hd : 0 < limitingDecayRate α := limitingDecayRate_pos_of_mem_Ioo hα0 hα2
  have h2α : 2 - α ≠ 0 := sub_ne_zero.mpr hα2.ne'
  have hexp : ∀ {t₁ t₂ : ℝ}, t₁ ≤ t₂ →
      Real.exp (-t₂ * limitingDecayRate α) ≤ Real.exp (-t₁ * limitingDecayRate α) :=
    fun ht ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ht) hd.le)
  rcases le_total r (α * (ν + unscaledCommonNoise ν α) / (2 - α)) with hle | hle
  · left; intro t₁ t₂ ht
    have hdiff :=
      limitingTrajectoryUnscaled_sub_eq (r := r) (ν := ν) (t₁ := t₁) (t₂ := t₂) h2α
    have hnonpos : (r - α * (ν + unscaledCommonNoise ν α) / (2 - α)) / 2 ≤ 0 := by
      linarith only [hle]
    have hprod : 0 ≤ ((r - α * (ν + unscaledCommonNoise ν α) / (2 - α)) / 2) *
        (Real.exp (-t₂ * limitingDecayRate α) - Real.exp (-t₁ * limitingDecayRate α)) :=
      mul_nonneg_of_nonpos_of_nonpos hnonpos (sub_nonpos.mpr (hexp ht))
    linarith only [hdiff, hprod]
  · right; intro t₁ t₂ ht
    have hdiff :=
      limitingTrajectoryUnscaled_sub_eq (r := r) (ν := ν) (t₁ := t₁) (t₂ := t₂) h2α
    have hnonneg : 0 ≤ (r - α * (ν + unscaledCommonNoise ν α) / (2 - α)) / 2 := by
      linarith only [hle]
    have hprod : ((r - α * (ν + unscaledCommonNoise ν α) / (2 - α)) / 2) *
        (Real.exp (-t₂ * limitingDecayRate α) - Real.exp (-t₁ * limitingDecayRate α)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hnonneg (sub_nonpos.mpr (hexp ht))
    linarith only [hdiff, hprod]

/-- For `0 < α < 2` and `t₁ ≤ t ≤ t₂`, `limitingTrajectoryUnscaled r ν α t` lies above the
smaller endpoint value. -/
theorem limitingTrajectoryUnscaled_ge_min_endpoints (r ν : ℝ) {α t₁ t t₂ : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (ht1 : t₁ ≤ t) (ht2 : t ≤ t₂) :
    min (limitingTrajectoryUnscaled r ν α t₁) (limitingTrajectoryUnscaled r ν α t₂) ≤
      limitingTrajectoryUnscaled r ν α t := by
  rcases limitingTrajectoryUnscaled_time_mono_or_anti r ν hα0 hα2 with hmono | hanti
  · exact (min_le_left _ _).trans (hmono t₁ t ht1)
  · exact (min_le_right _ _).trans (hanti t t₂ ht2)

lemma limitingDecayRate_two_sub (α : ℝ) :
    limitingDecayRate (2 - α) = limitingDecayRate α := by
  rw [limitingDecayRate_def, limitingDecayRate_def]; ring

lemma unscaledCommonNoise_two_sub_le {ν α : ℝ} (hν : 0 ≤ ν) (hα1 : 1 ≤ α) (hα2 : α ≤ 2) :
    unscaledCommonNoise ν (2 - α) ≤ unscaledCommonNoise ν α := by
  rw [unscaledCommonNoise_def, unscaledCommonNoise_def]
  have hden1 : 0 < 8 - α := by linarith only [hα2]
  have hden2 : 0 < 8 - (2 - α) := by linarith only [hα1]
  rw [div_le_div_iff₀ hden2 hden1]
  nlinarith only [hν, hα1, hα2]

lemma stdNoiseCoeff_two_sub_le {ν α : ℝ} (hν : 0 ≤ ν) (hα1 : 1 ≤ α) (hα2 : α < 2) :
    ν * (2 - α) / (2 - (2 - α)) ≤ ν * α / (2 - α) := by
  have h1 : 0 < 2 - (2 - α) := by linarith only [hα1]
  have h2 : 0 < 2 - α := by linarith only [hα2]
  rw [div_le_div_iff₀ h1 h2]
  nlinarith only [hν, hα1, hα2]

lemma unscaledNoiseCoeff_two_sub_le {ν α : ℝ} (hν : 0 ≤ ν) (hα1 : 1 ≤ α) (hα2 : α < 2) :
    (2 - α) * (ν + unscaledCommonNoise ν (2 - α)) / (2 - (2 - α)) ≤
      α * (ν + unscaledCommonNoise ν α) / (2 - α) := by
  have h1 : 0 < 2 - (2 - α) := by linarith only [hα1]
  have h2 : 0 < 2 - α := by linarith only [hα2]
  have hg : unscaledCommonNoise ν (2 - α) ≤ unscaledCommonNoise ν α :=
    unscaledCommonNoise_two_sub_le hν hα1 hα2.le
  have hg0 : 0 ≤ ν + unscaledCommonNoise ν (2 - α) := by
    rw [unscaledCommonNoise_def]
    have : 0 ≤ ν * (2 - α) / (8 - (2 - α)) :=
      div_nonneg (mul_nonneg hν (by linarith only [hα2])) (by linarith only [hα1])
    linarith only [hν, this]
  have hratio : (2 - α) / (2 - (2 - α)) ≤ α / (2 - α) := by
    rw [div_le_div_iff₀ h1 h2]; nlinarith only [hα1, hα2]
  calc (2 - α) * (ν + unscaledCommonNoise ν (2 - α)) / (2 - (2 - α))
      = ((2 - α) / (2 - (2 - α))) * (ν + unscaledCommonNoise ν (2 - α)) := by ring
    _ ≤ (α / (2 - α)) * (ν + unscaledCommonNoise ν α) :=
      mul_le_mul hratio (by linarith only [hg]) hg0 (div_nonneg (by linarith only [hα1]) h2.le)
    _ = α * (ν + unscaledCommonNoise ν α) / (2 - α) := by ring

/-- Reflection domination on `α ∈ [1, 2)`: `Ψ_S(2 - α, t) ≤ Ψ_S(α, t)` for `ν ≥ 0, t ≥ 0`. -/
theorem limitingTrajectoryStd_two_sub_le {s r ν α t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t)
    (hα1 : 1 ≤ α) (hα2 : α < 2) :
    limitingTrajectoryStd s r ν (2 - α) t ≤ limitingTrajectoryStd s r ν α t := by
  have h2α : 2 - α ≠ 0 := by linarith only [hα2]
  have h2r : 2 - (2 - α) ≠ 0 := by linarith only [hα1]
  rw [limitingTrajectoryStd_eq_limitingObjective s r ν (2 - α) t h2r,
    limitingTrajectoryStd_eq_limitingObjective s r ν α t h2α,
    limitingObjective_standardized, limitingObjective_standardized,
    limitingDecayFactor_def, limitingDecayFactor_def, limitingDecayRate_two_sub]
  have hd : 0 ≤ limitingDecayRate α := by
    rw [limitingDecayRate_def]
    exact mul_nonneg (by linarith only [hα1]) (by linarith only [hα2])
  have hz1 : 0 ≤ 1 - Real.exp (-t * limitingDecayRate α) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [ht, hd]))
  have hnoise := mul_le_mul_of_nonneg_right (stdNoiseCoeff_two_sub_le hν hα1 hα2) hz1
  linarith only [hnoise]

/-- Reflection domination on `α ∈ [1, 2)`: `Ψ_U(2 - α, t) ≤ Ψ_U(α, t)` for `ν ≥ 0, t ≥ 0`. -/
theorem limitingTrajectoryUnscaled_two_sub_le {r ν α t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t)
    (hα1 : 1 ≤ α) (hα2 : α < 2) :
    limitingTrajectoryUnscaled r ν (2 - α) t ≤ limitingTrajectoryUnscaled r ν α t := by
  have h2α : 2 - α ≠ 0 := by linarith only [hα2]
  have h2r : 2 - (2 - α) ≠ 0 := by linarith only [hα1]
  rw [limitingTrajectoryUnscaled_eq_limitingObjective 0 r ν (2 - α) t h2r,
    limitingTrajectoryUnscaled_eq_limitingObjective 0 r ν α t h2α,
    limitingObjective_unscaled, limitingObjective_unscaled,
    limitingDecayFactor_def, limitingDecayFactor_def, limitingDecayRate_two_sub]
  have hd : 0 ≤ limitingDecayRate α := by
    rw [limitingDecayRate_def]
    exact mul_nonneg (by linarith only [hα1]) (by linarith only [hα2])
  have hz1 : 0 ≤ 1 - Real.exp (-t * limitingDecayRate α) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [ht, hd]))
  have hg := unscaledCommonNoise_two_sub_le hν hα1 hα2.le
  have hnoise := mul_le_mul_of_nonneg_right (unscaledNoiseCoeff_two_sub_le hν hα1 hα2) hz1
  linarith only [hg, hnoise]

/-- Rate-two standardized trajectory dominates the limiting oracle risk `L_S(T)`. -/
theorem limitingTrajectoryStd_two_ge_oracleRisk {s r ν t T : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) :
    limitingOracleRisk .standardized s r ν T ≤ limitingTrajectoryStd s r ν 2 t := by
  have h0 : limitingOracleRisk .standardized s r ν T ≤
      limitingObjective .standardized s r ν T 0 :=
    limitingOracleRisk_le .standardized s r ν T ⟨le_rfl, zero_le_one⟩
  have h0eq : limitingObjective .standardized s r ν T 0 = initialSubgroupSignal s r / 2 := by
    rw [← limitingTrajectoryStd_eq_limitingObjective s r ν 0 T (by norm_num),
      limitingTrajectoryStd_zero_rate]
  rw [limitingTrajectoryStd_two_rate]
  linarith only [h0, h0eq, mul_nonneg hν ht]

/-- Rate-two unscaled trajectory dominates the limiting oracle risk `L_U(T)`. -/
theorem limitingTrajectoryUnscaled_two_ge_oracleRisk {s r ν t T : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) :
    limitingOracleRisk .unscaled s r ν T ≤ limitingTrajectoryUnscaled r ν 2 t := by
  have h0 : limitingOracleRisk .unscaled s r ν T ≤ limitingObjective .unscaled s r ν T 0 :=
    limitingOracleRisk_le .unscaled s r ν T ⟨le_rfl, zero_le_one⟩
  have h0eq : limitingObjective .unscaled s r ν T 0 = r / 2 := by
    rw [← limitingTrajectoryUnscaled_eq_limitingObjective s r ν 0 T (by norm_num),
      limitingTrajectoryUnscaled_zero_rate]
  have hg2 : 0 ≤ unscaledCommonNoise ν 2 := by
    rw [unscaledCommonNoise_def]; positivity
  rw [limitingTrajectoryUnscaled_two_rate]
  nlinarith only [h0, h0eq, hg2, hν, ht]

/-- Trajectory reduction (`eq:limit-trajectory-reduction`) for standardized scaling:
`L_S(T) ≤ Ψ_S(α, t)` for all `0 ≤ α ≤ 2` and `0 ≤ t ≤ T`. -/
theorem limit_trajectory_reduction_standardized {s r ν α t T : ℝ}
    (hν : 0 ≤ ν) (hα0 : 0 ≤ α) (hα2 : α ≤ 2) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    limitingOracleRisk .standardized s r ν T ≤ limitingTrajectoryStd s r ν α t := by
  rcases eq_or_lt_of_le hα0 with rfl | hα0_lt
  · rw [limitingTrajectoryStd_zero_rate,
      ← limitingTrajectoryStd_zero_rate s r ν T,
      limitingTrajectoryStd_eq_limitingObjective s r ν 0 T (by norm_num)]
    exact limitingOracleRisk_le .standardized s r ν T ⟨le_rfl, zero_le_one⟩
  · rcases eq_or_lt_of_le hα2 with rfl | hα2_lt
    · exact limitingTrajectoryStd_two_ge_oracleRisk hν ht0
    · have hmin := limitingTrajectoryStd_ge_min_endpoints s r ν hα0_lt hα2_lt ht0 htT
      refine le_trans (le_min ?_ ?_) hmin
      · rw [limitingTrajectoryStd_zero_time, ← limitingTrajectoryStd_zero_rate s r ν T,
          limitingTrajectoryStd_eq_limitingObjective s r ν 0 T (by norm_num)]
        exact limitingOracleRisk_le .standardized s r ν T ⟨le_rfl, zero_le_one⟩
      · rcases le_total α 1 with hα1 | hα1
        · rw [limitingTrajectoryStd_eq_limitingObjective s r ν α T (by linarith only [hα2_lt])]
          exact limitingOracleRisk_le .standardized s r ν T ⟨hα0, hα1⟩
        · have hT0 : 0 ≤ T := ht0.trans htT
          have href := limitingTrajectoryStd_two_sub_le (s := s) (r := r) hν hT0 hα1 hα2_lt
          rw [limitingTrajectoryStd_eq_limitingObjective s r ν (2 - α) T
            (by linarith only [hα0_lt])] at href
          exact (limitingOracleRisk_le .standardized s r ν T
            ⟨by linarith only [hα2_lt], by linarith only [hα1]⟩).trans href

/-- Trajectory reduction (`eq:limit-trajectory-reduction`) for unscaled features:
`L_U(T) ≤ Ψ_U(α, t)` for all `0 ≤ α ≤ 2` and `0 ≤ t ≤ T`. -/
theorem limit_trajectory_reduction_unscaled {s r ν α t T : ℝ}
    (hν : 0 ≤ ν) (hα0 : 0 ≤ α) (hα2 : α ≤ 2) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    limitingOracleRisk .unscaled s r ν T ≤ limitingTrajectoryUnscaled r ν α t := by
  rcases eq_or_lt_of_le hα0 with rfl | hα0_lt
  · rw [limitingTrajectoryUnscaled_zero_rate,
      ← limitingTrajectoryUnscaled_zero_rate r ν T,
      limitingTrajectoryUnscaled_eq_limitingObjective s r ν 0 T (by norm_num)]
    exact limitingOracleRisk_le .unscaled s r ν T ⟨le_rfl, zero_le_one⟩
  · rcases eq_or_lt_of_le hα2 with rfl | hα2_lt
    · exact limitingTrajectoryUnscaled_two_ge_oracleRisk (s := s) hν ht0
    · have hmin := limitingTrajectoryUnscaled_ge_min_endpoints r ν hα0_lt hα2_lt ht0 htT
      refine le_trans (le_min ?_ ?_) hmin
      · have h0 : limitingOracleRisk .unscaled s r ν T ≤ r / 2 := by
          rw [← limitingTrajectoryUnscaled_zero_rate r ν T,
            limitingTrajectoryUnscaled_eq_limitingObjective s r ν 0 T (by norm_num)]
          exact limitingOracleRisk_le .unscaled s r ν T ⟨le_rfl, zero_le_one⟩
        have hg0 : 0 ≤ unscaledCommonNoise ν α := by
          rw [unscaledCommonNoise_def]
          exact div_nonneg (mul_nonneg hν hα0) (by linarith only [hα2_lt])
        rw [limitingTrajectoryUnscaled_zero_time]; linarith only [h0, hg0]
      · rcases le_total α 1 with hα1 | hα1
        · rw [limitingTrajectoryUnscaled_eq_limitingObjective s r ν α T
            (by linarith only [hα2_lt])]
          exact limitingOracleRisk_le .unscaled s r ν T ⟨hα0, hα1⟩
        · have hT0 : 0 ≤ T := ht0.trans htT
          have href := limitingTrajectoryUnscaled_two_sub_le (r := r) hν hT0 hα1 hα2_lt
          rw [limitingTrajectoryUnscaled_eq_limitingObjective s r ν (2 - α) T
            (by linarith only [hα0_lt])] at href
          exact (limitingOracleRisk_le .unscaled s r ν T
            ⟨by linarith only [hα2_lt], by linarith only [hα1]⟩).trans href

/-- Trajectory reduction (`eq:limit-trajectory-reduction`) for `limitingObjective` on `0 ≤ α < 2`.
-/
theorem limit_trajectory_reduction (A : FeatureScaling) {s r ν α t T : ℝ}
    (hν : 0 ≤ ν) (hα0 : 0 ≤ α) (hα2 : α < 2) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    limitingOracleRisk A s r ν T ≤ limitingObjective A s r ν t α := by
  have hne : 2 - α ≠ 0 := by linarith only [hα2]
  cases A with
  | standardized =>
      rw [← limitingTrajectoryStd_eq_limitingObjective s r ν α t hne]
      exact limit_trajectory_reduction_standardized hν hα0 hα2.le ht0 htT
  | unscaled =>
      rw [← limitingTrajectoryUnscaled_eq_limitingObjective s r ν α t hne]
      exact limit_trajectory_reduction_unscaled hν hα0 hα2.le ht0 htT

/-! ### Uniform Rate-Lipschitz Bounds on `[0, 3] × [0, T₁]` and Cutoff Excesses -/

lemma stdRateCutoff_sub_two_le {b : ℝ} (hb0 : 0 ≤ b) (hb9 : b ≤ 1 / 9) :
    0 ≤ stdRateCutoff b - 2 ∧ stdRateCutoff b - 2 ≤ 9 * b := by
  rw [stdRateCutoff_def]
  have hc : 2 / 3 ≤ 1 - 3 * b + b ^ 2 := by nlinarith only [hb9, sq_nonneg b]
  have hcpos : 0 < 1 - 3 * b + b ^ 2 := by linarith only [hc]
  have hid : 2 / (1 - 3 * b + b ^ 2) - 2 = 2 * b * (3 - b) / (1 - 3 * b + b ^ 2) := by
    field_simp [hcpos.ne']; ring
  rw [hid]
  refine ⟨div_nonneg (by nlinarith only [hb0, hb9]) hcpos.le, ?_⟩
  rw [div_le_iff₀ hcpos]
  nlinarith only [hb0, hb9, hc, sq_nonneg b]

lemma unscaledRateCutoff_sub_two_le {b : ℝ} (hb0 : 0 ≤ b) (hb9 : b ≤ 1 / 9) :
    0 ≤ unscaledRateCutoff b - 2 ∧ unscaledRateCutoff b - 2 ≤ 9 * b := by
  rw [unscaledRateCutoff_def]
  have hc : 2 / 3 ≤ 1 - 3 * b := by linarith only [hb9]
  have hcpos : 0 < 1 - 3 * b := by linarith only [hc]
  have hid : 2 / (1 - 3 * b) - 2 = 6 * b / (1 - 3 * b) := by
    field_simp [hcpos.ne']; ring
  rw [hid]
  refine ⟨div_nonneg (by positivity) hcpos.le, ?_⟩
  rw [div_le_iff₀ hcpos]
  nlinarith only [hb0, hc]

private lemma hasDerivAt_limitingDecayRate (α : ℝ) :
    HasDerivAt limitingDecayRate (2 - 2 * α) α := by
  have hid : limitingDecayRate = (fun a : ℝ ↦ a) * (fun a : ℝ ↦ 2 - a) :=
    funext limitingDecayRate_def
  rw [hid]
  exact ((hasDerivAt_id α).mul ((hasDerivAt_id α).const_sub 2)).congr_deriv
    (by simp only [id_eq]; ring)

private lemma hasDerivAt_unscaledCommonNoise {ν α : ℝ} (hα : 8 - α ≠ 0) :
    HasDerivAt (unscaledCommonNoise ν) (8 * ν / (8 - α) ^ 2) α := by
  have hid : unscaledCommonNoise ν = (fun a : ℝ ↦ ν * a) / (fun a : ℝ ↦ 8 - a) :=
    funext (unscaledCommonNoise_def ν)
  rw [hid]
  exact (((hasDerivAt_id α).const_mul ν).div ((hasDerivAt_id α).const_sub 8) hα).congr_deriv
    (by simp only [id_eq]; field_simp [hα]; ring)

/-- Uniform rate-Lipschitz bound for `limitingTrajectoryStd` on `[0, 3] × [0, T₁]`. -/
theorem limitingTrajectoryStd_lipschitz_rate (s r ν T₁ : ℝ)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hν : 0 ≤ ν) (hT : 0 ≤ T₁) :
    ∃ L ≥ 0, ∀ {α₁ α₂ t : ℝ}, α₁ ∈ Set.Icc (0 : ℝ) 3 → α₂ ∈ Set.Icc (0 : ℝ) 3 →
      t ∈ Set.Icc (0 : ℝ) T₁ →
        |limitingTrajectoryStd s r ν α₁ t - limitingTrajectoryStd s r ν α₂ t| ≤
          L * |α₁ - α₂| := by
  let v := initialSubgroupSignal s r
  have hv : 0 ≤ v := by dsimp [v]; rw [initialSubgroupSignal_def]; positivity
  let L := (4 * v * T₁ + (6 * ν * T₁ + 36 * ν * T₁ ^ 2)) * Real.exp (3 * T₁) / 2
  refine ⟨L, by dsimp [L]; positivity, ?_⟩
  intro α₁ α₂ t hα₁ hα₂ ht
  have ht0 : 0 ≤ t := ht.1
  let f : ℝ → ℝ := fun α ↦ limitingTrajectoryStd s r ν α t
  let f' : ℝ → ℝ := fun α ↦
    (v * (-t * (2 - 2 * α)) * Real.exp (-t * limitingDecayRate α) +
      (2 * α * ν * t * expDecayKernel (t * limitingDecayRate α) +
        α ^ 2 * ν * t *
          (expDecayKernelDeriv (t * limitingDecayRate α) * (t * (2 - 2 * α))))) / 2
  have hderiv : ∀ α, HasDerivAt f (f' α) α := fun α ↦ by
    have hd : HasDerivAt (fun a ↦ -t * limitingDecayRate a) (-t * (2 - 2 * α)) α :=
      (hasDerivAt_limitingDecayRate α).const_mul (-t)
    have hexp : HasDerivAt (fun a ↦ Real.exp (-t * limitingDecayRate a))
        (Real.exp (-t * limitingDecayRate α) * (-t * (2 - 2 * α))) α := hd.exp
    have htd : HasDerivAt (fun a ↦ t * limitingDecayRate a) (t * (2 - 2 * α)) α :=
      (hasDerivAt_limitingDecayRate α).const_mul t
    have hker : HasDerivAt (fun a ↦ expDecayKernel (t * limitingDecayRate a))
        (expDecayKernelDeriv (t * limitingDecayRate α) * (t * (2 - 2 * α))) α :=
      (hasDerivAt_expDecayKernel (t * limitingDecayRate α)).comp α htd
    have hpre : HasDerivAt (fun a ↦ a ^ 2 * ν * t) (2 * α * ν * t) α := by
      simpa using (((hasDerivAt_pow 2 α).mul_const ν).mul_const t)
    have hfull := (((hexp.const_mul v).add (hpre.mul hker)).div_const 2)
    refine (hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun a ↦ ?_)).congr_deriv ?_
    · dsimp [f, v]; rw [limitingTrajectoryStd_def]
    · dsimp [f']; ring
  have hbd : ∀ α ∈ Set.Icc (0 : ℝ) 3, |f' α| ≤ L := fun α hα ↦ by
    have hα0 : 0 ≤ α := hα.1
    have hd3 : |limitingDecayRate α| ≤ 3 := abs_limitingDecayRate_le_three hα.1 hα.2
    have htd : max (-(t * limitingDecayRate α)) 0 ≤ 3 * T₁ := max_le (by
      have := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hd3) ht0
      nlinarith only [this, ht0, ht.2]) (by positivity)
    have hexp_le : Real.exp (-t * limitingDecayRate α) ≤ Real.exp (3 * T₁) := by
      rw [neg_mul]
      exact Real.exp_le_exp.mpr ((le_max_left _ _).trans htd)
    have hker_le : expDecayKernel (t * limitingDecayRate α) ≤ Real.exp (3 * T₁) :=
      (expDecayKernel_le_exp_max _).trans (Real.exp_le_exp.mpr htd)
    have hkderiv_le : |expDecayKernelDeriv (t * limitingDecayRate α)| ≤ Real.exp (3 * T₁) :=
      (abs_expDecayKernelDeriv_le _).trans (Real.exp_le_exp.mpr htd)
    have hd' : |2 - 2 * α| ≤ 4 := by rw [abs_le]; constructor <;> linarith only [hα.1, hα.2]
    have h1 : |v * (-t * (2 - 2 * α)) * Real.exp (-t * limitingDecayRate α)| ≤
        4 * v * T₁ * Real.exp (3 * T₁) := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hv, abs_of_nonneg ht0,
        abs_of_pos (Real.exp_pos _)]
      have hmul : v * (t * |2 - 2 * α|) ≤ 4 * v * T₁ := by
        have := mul_le_mul ht.2 hd' (abs_nonneg _) hT
        nlinarith only [hv, this]
      exact mul_le_mul hmul hexp_le (Real.exp_pos _).le (by positivity)
    have h2 : |2 * α * ν * t * expDecayKernel (t * limitingDecayRate α)| ≤
        6 * ν * T₁ * Real.exp (3 * T₁) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * α * ν * t),
        abs_of_nonneg (expDecayKernel_nonneg _)]
      have hpre : 2 * α * ν * t ≤ 6 * ν * T₁ :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hα.2]) hν) ht.2 ht0
          (by positivity)
      exact mul_le_mul hpre hker_le (expDecayKernel_nonneg _) (by positivity)
    have h3 : |α ^ 2 * ν * t *
        (expDecayKernelDeriv (t * limitingDecayRate α) * (t * (2 - 2 * α)))| ≤
        36 * ν * T₁ ^ 2 * Real.exp (3 * T₁) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ α ^ 2 * ν * t),
        abs_mul, abs_mul, abs_of_nonneg ht0]
      have ha9 : α ^ 2 ≤ 9 := by nlinarith only [hα.1, hα.2]
      have hb1 : α ^ 2 * ν * t ≤ 9 * ν * T₁ :=
        mul_le_mul (mul_le_mul_of_nonneg_right ha9 hν) ht.2 ht0 (by positivity)
      have hb2 : |expDecayKernelDeriv (t * limitingDecayRate α)| * (t * |2 - 2 * α|) ≤
          Real.exp (3 * T₁) * (4 * T₁) :=
        mul_le_mul hkderiv_le ((mul_le_mul ht.2 hd' (abs_nonneg _) hT).trans_eq (mul_comm _ _))
          (by positivity) (Real.exp_pos _).le
      exact (mul_le_mul hb1 hb2 (by positivity) (by positivity)).trans_eq (by ring)
    dsimp [f', L]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri :=
      (abs_add_le _ _).trans (add_le_add h1 ((abs_add_le _ _).trans (add_le_add h2 h3)))
    exact div_le_div_of_nonneg_right (htri.trans_eq (by ring)) (by norm_num)
  rcases le_total α₁ α₂ with hle | hle
  · rw [abs_sub_comm (f α₁) (f α₂), abs_sub_comm α₁ α₂, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact abs_sub_le_of_hasDerivAt hle hderiv fun α hα ↦
      hbd α ⟨hα₁.1.trans hα.1, hα.2.trans hα₂.2⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact abs_sub_le_of_hasDerivAt hle hderiv fun α hα ↦
      hbd α ⟨hα₂.1.trans hα.1, hα.2.trans hα₁.2⟩

/-- Uniform rate-Lipschitz bound for `limitingTrajectoryUnscaled` on `[0, 3] × [0, T₁]`. -/
theorem limitingTrajectoryUnscaled_lipschitz_rate (r ν T₁ : ℝ)
    (hr : 0 ≤ r) (hν : 0 ≤ ν) (hT : 0 ≤ T₁) :
    ∃ L ≥ 0, ∀ {α₁ α₂ t : ℝ}, α₁ ∈ Set.Icc (0 : ℝ) 3 → α₂ ∈ Set.Icc (0 : ℝ) 3 →
      t ∈ Set.Icc (0 : ℝ) T₁ →
        |limitingTrajectoryUnscaled r ν α₁ t - limitingTrajectoryUnscaled r ν α₂ t| ≤
          L * |α₁ - α₂| := by
  let L := (8 * ν / 25 +
    (4 * r * T₁ + (13 * ν * T₁ + 60 * ν * T₁ ^ 2)) * Real.exp (3 * T₁)) / 2
  refine ⟨L, by dsimp [L]; positivity, ?_⟩
  intro α₁ α₂ t hα₁ hα₂ ht
  have ht0 : 0 ≤ t := ht.1
  let f : ℝ → ℝ := fun α ↦ limitingTrajectoryUnscaled r ν α t
  let c' : ℝ → ℝ := fun α ↦ 2 * α * (ν + unscaledCommonNoise ν α) + α ^ 2 * (8 * ν / (8 - α) ^ 2)
  let f' : ℝ → ℝ := fun α ↦
    (8 * ν / (8 - α) ^ 2 + r * (-t * (2 - 2 * α)) * Real.exp (-t * limitingDecayRate α) +
      (c' α * t * expDecayKernel (t * limitingDecayRate α) +
        α ^ 2 * (ν + unscaledCommonNoise ν α) * t *
          (expDecayKernelDeriv (t * limitingDecayRate α) * (t * (2 - 2 * α))))) / 2
  have hderiv : ∀ α ∈ Set.Icc (0 : ℝ) 3, HasDerivWithinAt f (f' α) (Set.Icc 0 3) α :=
    fun α hα ↦ by
      have h8 : 8 - α ≠ 0 := by linarith only [hα.2]
      have hg := hasDerivAt_unscaledCommonNoise (ν := ν) h8
      have hd : HasDerivAt (fun a ↦ -t * limitingDecayRate a) (-t * (2 - 2 * α)) α :=
        (hasDerivAt_limitingDecayRate α).const_mul (-t)
      have hexp : HasDerivAt (fun a ↦ Real.exp (-t * limitingDecayRate a))
          (Real.exp (-t * limitingDecayRate α) * (-t * (2 - 2 * α))) α := hd.exp
      have htd : HasDerivAt (fun a ↦ t * limitingDecayRate a) (t * (2 - 2 * α)) α :=
        (hasDerivAt_limitingDecayRate α).const_mul t
      have hker : HasDerivAt (fun a ↦ expDecayKernel (t * limitingDecayRate a))
          (expDecayKernelDeriv (t * limitingDecayRate α) * (t * (2 - 2 * α))) α :=
        (hasDerivAt_expDecayKernel (t * limitingDecayRate α)).comp α htd
      have hpre : HasDerivAt (fun a ↦ a ^ 2 * (ν + unscaledCommonNoise ν a) * t)
          (c' α * t) α := by
        have h1 := (hasDerivAt_pow 2 α).mul (hg.const_add ν)
        simpa [c'] using (h1.mul_const t)
      have hfull := (((hg.add (hexp.const_mul r)).add (hpre.mul hker)).div_const 2)
      refine (hfull.hasDerivWithinAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun a ↦ ?_) ?_).congr_deriv ?_
      · dsimp [f]; rw [limitingTrajectoryUnscaled_def, limitingRareFlowUnscaled_def]; ring
      · dsimp [f]; rw [limitingTrajectoryUnscaled_def, limitingRareFlowUnscaled_def]; ring
      · dsimp [f', c']; ring
  have hbd : ∀ α ∈ Set.Icc (0 : ℝ) 3, |f' α| ≤ L := fun α hα ↦ by
    have hα0 : 0 ≤ α := hα.1
    obtain ⟨hg0, hg3⟩ := unscaledCommonNoise_bounds hν hα.1 hα.2
    have h8 : 5 ≤ 8 - α := by linarith only [hα.2]
    have hg'_bd : |8 * ν / (8 - α) ^ 2| ≤ 8 * ν / 25 := by
      rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith only [h8])
    have hc'_bd : |c' α| ≤ 13 * ν := by
      dsimp [c']
      rw [abs_of_nonneg (by positivity)]
      have h1 : 2 * α * (ν + unscaledCommonNoise ν α) ≤ 6 * (8 * ν / 5) :=
        mul_le_mul (by linarith only [hα.2]) (by linarith only [hg3]) (by positivity)
          (by norm_num)
      have h2 : α ^ 2 * (8 * ν / (8 - α) ^ 2) ≤ 9 * (8 * ν / 25) := by
        have : 8 * ν / (8 - α) ^ 2 ≤ 8 * ν / 25 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith only [h8])
        exact mul_le_mul (by nlinarith only [hα.1, hα.2]) this (by positivity) (by norm_num)
      linarith only [h1, h2, hν]
    have hd3 : |limitingDecayRate α| ≤ 3 := abs_limitingDecayRate_le_three hα.1 hα.2
    have htd : max (-(t * limitingDecayRate α)) 0 ≤ 3 * T₁ := max_le (by
      have := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hd3) ht0
      nlinarith only [this, ht0, ht.2]) (by positivity)
    have hexp_le : Real.exp (-t * limitingDecayRate α) ≤ Real.exp (3 * T₁) := by
      rw [neg_mul]
      exact Real.exp_le_exp.mpr ((le_max_left _ _).trans htd)
    have hker_le : expDecayKernel (t * limitingDecayRate α) ≤ Real.exp (3 * T₁) :=
      (expDecayKernel_le_exp_max _).trans (Real.exp_le_exp.mpr htd)
    have hkderiv_le : |expDecayKernelDeriv (t * limitingDecayRate α)| ≤ Real.exp (3 * T₁) :=
      (abs_expDecayKernelDeriv_le _).trans (Real.exp_le_exp.mpr htd)
    have hd' : |2 - 2 * α| ≤ 4 := by rw [abs_le]; constructor <;> linarith only [hα.1, hα.2]
    have h1 : |r * (-t * (2 - 2 * α)) * Real.exp (-t * limitingDecayRate α)| ≤
        4 * r * T₁ * Real.exp (3 * T₁) := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hr, abs_of_nonneg ht0,
        abs_of_pos (Real.exp_pos _)]
      have hmul : r * (t * |2 - 2 * α|) ≤ 4 * r * T₁ := by
        have := mul_le_mul ht.2 hd' (abs_nonneg _) hT
        nlinarith only [hr, this]
      exact mul_le_mul hmul hexp_le (Real.exp_pos _).le (by positivity)
    have h2 : |c' α * t * expDecayKernel (t * limitingDecayRate α)| ≤
        13 * ν * T₁ * Real.exp (3 * T₁) := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (expDecayKernel_nonneg _)]
      exact mul_le_mul (mul_le_mul hc'_bd ht.2 ht0 (by positivity)) hker_le
        (expDecayKernel_nonneg _) (by positivity)
    have h3 : |α ^ 2 * (ν + unscaledCommonNoise ν α) * t *
        (expDecayKernelDeriv (t * limitingDecayRate α) * (t * (2 - 2 * α)))| ≤
        60 * ν * T₁ ^ 2 * Real.exp (3 * T₁) := by
      rw [abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ α ^ 2 * (ν + unscaledCommonNoise ν α) * t),
        abs_mul, abs_mul, abs_of_nonneg ht0]
      have ha9 : α ^ 2 ≤ 9 := by nlinarith only [hα.1, hα.2]
      have hb1 : α ^ 2 * (ν + unscaledCommonNoise ν α) * t ≤ 15 * ν * T₁ := by
        have hnu : α ^ 2 * (ν + unscaledCommonNoise ν α) ≤ 9 * (8 * ν / 5) :=
          mul_le_mul ha9 (by linarith only [hg3]) (by positivity) (by norm_num)
        have ht9 : α ^ 2 * (ν + unscaledCommonNoise ν α) * t ≤ 9 * (8 * ν / 5) * T₁ :=
          mul_le_mul hnu ht.2 ht0 (by positivity)
        nlinarith only [ht9, hν, hT]
      have hb2 : |expDecayKernelDeriv (t * limitingDecayRate α)| * (t * |2 - 2 * α|) ≤
          Real.exp (3 * T₁) * (4 * T₁) :=
        mul_le_mul hkderiv_le ((mul_le_mul ht.2 hd' (abs_nonneg _) hT).trans_eq (mul_comm _ _))
          (by positivity) (Real.exp_pos _).le
      exact (mul_le_mul hb1 hb2 (by positivity) (by positivity)).trans_eq (by ring)
    dsimp [f', L]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add hg'_bd h1)) ((abs_add_le _ _).trans (add_le_add h2 h3)))
    exact div_le_div_of_nonneg_right (htri.trans_eq (by ring)) (by norm_num)
  have hmv : ∀ {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) 3 → b ∈ Set.Icc (0 : ℝ) 3 → a ≤ b →
      |f b - f a| ≤ L * (b - a) := fun {a b} ha hb hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hmem : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 3 := fun x hx ↦ ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
      have hcont : ContinuousOn f (Set.Icc a b) := fun x hx ↦
        ((hderiv x (hmem hx)).continuousWithinAt).mono hmem
      have hdiff : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x := fun x hx ↦ by
        have hx3 : x ∈ Set.Ioo (0 : ℝ) 3 := ⟨ha.1.trans_lt hx.1, lt_of_lt_of_le hx.2 hb.2⟩
        exact (hderiv x ⟨hx3.1.le, hx3.2.le⟩).hasDerivAt (Icc_mem_nhds hx3.1 hx3.2)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hdiff
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
      rw [← hslope, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right (hbd ξ (hmem ⟨hξ.1.le, hξ.2.le⟩)) (sub_nonneg.mpr hab)
  rcases le_total α₁ α₂ with hle | hle
  · rw [abs_sub_comm (f α₁) (f α₂), abs_sub_comm α₁ α₂, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hmv hα₁ hα₂ hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hmv hα₂ hα₁ hle

/-! ### Time-Lipschitz Continuity of `L_S` and `L_U` (`main.tex:1361-1365`) -/

private lemma abs_limitingOracleRisk_sub_le_of_pointwise (A : FeatureScaling) (s r ν T τ L : ℝ)
    (hpt : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      |limitingObjective A s r ν T α - limitingObjective A s r ν τ α| ≤ L * |T - τ|) :
    |limitingOracleRisk A s r ν T - limitingOracleRisk A s r ν τ| ≤ L * |T - τ| := by
  obtain ⟨αT, hαT, heqT, -⟩ := exists_mem_Icc_limitingObjective_eq A s r ν T
  obtain ⟨ατ, hατ, heqτ, -⟩ := exists_mem_Icc_limitingObjective_eq A s r ν τ
  have h1 : limitingOracleRisk A s r ν T - limitingOracleRisk A s r ν τ ≤ L * |T - τ| := by
    have hmin := limitingOracleRisk_le A s r ν T hατ
    have hdiff := (abs_le.mp (hpt ατ hατ)).2
    linarith only [hmin, heqτ, hdiff]
  have h2 : -(L * |T - τ|) ≤ limitingOracleRisk A s r ν T - limitingOracleRisk A s r ν τ := by
    have hmin := limitingOracleRisk_le A s r ν τ hαT
    have hdiff := (abs_le.mp (hpt αT hαT)).1
    linarith only [hmin, heqT, hdiff]
  exact abs_le.mpr ⟨h2, h1⟩

/-- Uniform time-Lipschitz bound for `limitingOracleRisk .standardized`:
`|L_S(T) - L_S(τ)| ≤ ((v + ν) / 2) * |T - τ|` for `T, τ ≥ 0` (`main.tex:1361`). -/
theorem abs_limitingOracleRisk_standardized_sub_le {s r ν T τ : ℝ}
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hν : 0 ≤ ν) (hT : 0 ≤ T) (hτ : 0 ≤ τ) :
    |limitingOracleRisk .standardized s r ν T - limitingOracleRisk .standardized s r ν τ| ≤
      ((initialSubgroupSignal s r + ν) / 2) * |T - τ| := by
  let v := initialSubgroupSignal s r
  have hv : 0 ≤ v := by dsimp [v]; rw [initialSubgroupSignal_def]; positivity
  refine abs_limitingOracleRisk_sub_le_of_pointwise .standardized s r ν T τ ((v + ν) / 2)
    fun α hα ↦ ?_
  have hα0 : 0 ≤ α := hα.1
  have hα1 : α ≤ 1 := hα.2
  have h2α : 2 - α ≠ 0 := by linarith only [hα1]
  let d := limitingDecayRate α
  have hd_eq : d = α * (2 - α) := limitingDecayRate_def α
  have hd0 : 0 ≤ d := by rw [hd_eq]; exact mul_nonneg hα0 (by linarith only [hα1])
  have hd1 : d ≤ 1 := by
    have hid : α * (2 - α) = 1 - (α - 1) ^ 2 := by ring
    linarith only [hd_eq, hid, sq_nonneg (α - 1)]
  let f : ℝ → ℝ := fun t ↦ limitingObjective .standardized s r ν t α
  let f' : ℝ → ℝ := fun t ↦ (-d * v + α ^ 2 * ν) * Real.exp (-t * d) / 2
  have hderiv : ∀ t, HasDerivAt f (f' t) t := fun t ↦ by
    have heq : f = fun u ↦ (v * Real.exp (-u * d) + (ν * α / (2 - α)) *
        (1 - Real.exp (-u * d))) / 2 := funext fun u ↦ by
      dsimp [f, d, v]; rw [limitingObjective_standardized, limitingDecayFactor_def]
    rw [heq]
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u * d)) (-d * Real.exp (-t * d)) t :=
      ((hasDerivAt_id t).neg.mul_const d).exp.congr_deriv
        (by simp only [Pi.neg_apply, id_eq]; ring)
    have hfull :=
      (((hexp.const_mul v).add ((hexp.const_sub 1).const_mul (ν * α / (2 - α)))).div_const 2)
    refine hfull.congr_deriv ?_
    dsimp [f']; rw [hd_eq]; field_simp [h2α]
  have hbd : ∀ t, 0 ≤ t → |f' t| ≤ (v + ν) / 2 := fun t ht ↦ by
    have hexp1 : Real.exp (-t * d) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg ht hd0))
    have ha1 : α ^ 2 ≤ 1 := by rw [sq_le_one_iff_abs_le_one, abs_of_nonneg hα0]; exact hα1
    dsimp [f']
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |-d * v + α ^ 2 * ν| ≤ d * v + α ^ 2 * ν :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_neg, abs_of_nonneg hd0, abs_of_nonneg hv,
        abs_of_nonneg (mul_nonneg (sq_nonneg α) hν)])
    have h2 : d * v + α ^ 2 * ν ≤ v + ν :=
      add_le_add (mul_le_of_le_one_left hv hd1) (mul_le_of_le_one_left hν ha1)
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right (h1.trans h2)
      (Real.exp_pos _).le).trans (mul_le_of_le_one_right (by positivity) hexp1)) (by norm_num)
  change |f T - f τ| ≤ (v + ν) / 2 * |T - τ|
  rcases le_total T τ with hle | hle
  · rw [abs_sub_comm (f T) (f τ), abs_sub_comm T τ, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact abs_sub_le_of_hasDerivAt hle hderiv fun t ht ↦ hbd t (hT.trans ht.1)
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact abs_sub_le_of_hasDerivAt hle hderiv fun t ht ↦ hbd t (hτ.trans ht.1)

/-- Uniform time-Lipschitz bound for `limitingOracleRisk .unscaled`:
`|L_U(T) - L_U(τ)| ≤ ((r + 8 * ν / 7) / 2) * |T - τ|` for `T, τ ≥ 0` (`main.tex:1362-1365`). -/
theorem abs_limitingOracleRisk_unscaled_sub_le {s r ν T τ : ℝ}
    (hr : 0 ≤ r) (hν : 0 ≤ ν) (hT : 0 ≤ T) (hτ : 0 ≤ τ) :
    |limitingOracleRisk .unscaled s r ν T - limitingOracleRisk .unscaled s r ν τ| ≤
      ((r + 8 * ν / 7) / 2) * |T - τ| := by
  refine abs_limitingOracleRisk_sub_le_of_pointwise .unscaled s r ν T τ ((r + 8 * ν / 7) / 2)
    fun α hα ↦ ?_
  have hα0 : 0 ≤ α := hα.1
  have hα1 : α ≤ 1 := hα.2
  have h2α : 2 - α ≠ 0 := by linarith only [hα1]
  let d := limitingDecayRate α
  let g := unscaledCommonNoise ν α
  have hd_eq : d = α * (2 - α) := limitingDecayRate_def α
  have hd0 : 0 ≤ d := by rw [hd_eq]; exact mul_nonneg hα0 (by linarith only [hα1])
  have hd1 : d ≤ 1 := by
    have hid : α * (2 - α) = 1 - (α - 1) ^ 2 := by ring
    linarith only [hd_eq, hid, sq_nonneg (α - 1)]
  have hg0 : 0 ≤ g := (unscaledCommonNoise_bounds hν hα0 (hα1.trans (by norm_num))).1
  have hg7 : g ≤ ν / 7 := by
    dsimp [g]
    rw [unscaledCommonNoise_def, div_le_div_iff₀ (by linarith only [hα1]) (by norm_num)]
    linarith only [mul_nonneg hν (sub_nonneg.mpr hα1)]
  let f : ℝ → ℝ := fun t ↦ limitingObjective .unscaled s r ν t α
  let f' : ℝ → ℝ := fun t ↦ (-d * r + α ^ 2 * (ν + g)) * Real.exp (-t * d) / 2
  have hderiv : ∀ t, HasDerivAt f (f' t) t := fun t ↦ by
    have heq : f = fun u ↦ (g + r * Real.exp (-u * d) +
        (α * (ν + g) / (2 - α)) * (1 - Real.exp (-u * d))) / 2 := funext fun u ↦ by
      dsimp [f, d, g]; rw [limitingObjective_unscaled, limitingDecayFactor_def]
    rw [heq]
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u * d)) (-d * Real.exp (-t * d)) t :=
      ((hasDerivAt_id t).neg.mul_const d).exp.congr_deriv
        (by simp only [Pi.neg_apply, id_eq]; ring)
    have hfull := ((((hexp.const_mul r).const_add g).add
      ((hexp.const_sub 1).const_mul (α * (ν + g) / (2 - α)))).div_const 2)
    refine hfull.congr_deriv ?_
    dsimp [f']; rw [hd_eq]; field_simp [h2α]
  have hbd : ∀ t, 0 ≤ t → |f' t| ≤ (r + 8 * ν / 7) / 2 := fun t ht ↦ by
    have hexp1 : Real.exp (-t * d) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg ht hd0))
    have ha1 : α ^ 2 ≤ 1 := by rw [sq_le_one_iff_abs_le_one, abs_of_nonneg hα0]; exact hα1
    dsimp [f']
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |-d * r + α ^ 2 * (ν + g)| ≤ d * r + α ^ 2 * (ν + g) :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_neg, abs_of_nonneg hd0, abs_of_nonneg hr,
        abs_of_nonneg (mul_nonneg (sq_nonneg α) (add_nonneg hν hg0))])
    have h2 : d * r + α ^ 2 * (ν + g) ≤ r + 8 * ν / 7 := by
      have hnu : α ^ 2 * (ν + g) ≤ ν + g := mul_le_of_le_one_left (add_nonneg hν hg0) ha1
      linarith only [mul_le_of_le_one_left hr hd1, hnu, hg7]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right (h1.trans h2)
      (Real.exp_pos _).le).trans (mul_le_of_le_one_right (by positivity) hexp1)) (by norm_num)
  change |f T - f τ| ≤ ((r + 8 * ν / 7) / 2) * |T - τ|
  rcases le_total T τ with hle | hle
  · rw [abs_sub_comm (f T) (f τ), abs_sub_comm T τ, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact abs_sub_le_of_hasDerivAt hle hderiv fun t ht ↦ hbd t (hT.trans ht.1)
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact abs_sub_le_of_hasDerivAt hle hderiv fun t ht ↦ hbd t (hτ.trans ht.1)

end Papers.arxiv_2610_16845
