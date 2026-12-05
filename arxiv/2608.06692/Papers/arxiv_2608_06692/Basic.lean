/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, Ba Khiet Le, "Stationarity
   Floors and Vanishing Perturbations in Sharpness-Aware Minimization", arXiv:2608.06692,
   https://arxiv.org/abs/2608.06692. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity

/-!
# Perturbed Smooth Descent, Local Robust Increase, and SAM_α Iterations

Section 2 foundational estimates and core algorithmic definitions from Samir Adly and Ba Khiet Le,
*Stationarity Floors and Vanishing Perturbations in Sharpness-Aware Minimization*
(`arXiv:2608.06692`, 2026-08-07), formalized on real Hilbert spaces
(`[NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]`) using
`TauCeti.HasLipschitzGrad`.

## Main declarations

All declarations live in `Papers.arxiv_2608_06692`:

* Local robust increase (sharpness measure): `localRobustIncrease`, `localRobustIncrease_def`,
  `localRobustIncrease_zero_radius`, `localRobustIncrease_neg_radius`,
  `localRobustIncrease_nonneg`, `bddAbove_localRobustIncrease_image`,
  `localRobustIncrease_eq_max`, `localRobustIncrease_le`,
  `localRobustIncrease_samAlpha_radius_le`.
* Best-iterate gradient norm: `minGradNorm`, `minGradNorm_def`, `minGradNorm_zero`,
  `minGradNorm_nonneg`, `minGradNorm_le`, `le_minGradNorm_iff`,
  `exists_lt_norm_gradient_eq_minGradNorm`, `minGradNorm_eq_finset_min'`.
* Constant-$\rho$ $\mathrm{SAM}_\alpha$ iteration: `samAlphaPerturb`, `samAlphaStep`,
  `samAlphaIter`, `norm_samAlphaPerturb_sub_of_ne`, `norm_samAlphaPerturb_sub_le`,
  `samAlphaIter_fixed_of_grad_eq_zero`.
* Clipped $\mathrm{SAM}_\alpha$ iteration: `clippedSamRho`, `clippedSamPerturb`,
  `clippedSamStep`, `clippedSamIter`, `norm_clippedSamPerturb_sub_of_ne`,
  `norm_clippedSamPerturb_sub_le`, `norm_clippedSamPerturb_sub_le_rho`,
  `clippedSamIter_fixed_of_grad_eq_zero`.
* Perturbed descent lemmas: `perturbed_descent`, `perturbed_descent_radius`,
  `perturbed_descent_seq`, `perturbed_descent_radius_seq`.

## Source correspondence

From `Adly_Le_2026.tex` (`arXiv:2608.06692`, 2026-08-07):

* Section , , :
  reuses `TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq` and
  `TauCeti.HasLipschitzGrad.apply_sub_smul_le_of_mul_le_one`.
* :
  `perturbed_descent`, `perturbed_descent_radius`, `perturbed_descent_seq`,
  `perturbed_descent_radius_seq`.
* Section 2.1, : `localRobustIncrease` and
  `localRobustIncrease_eq_max`.
* :
  `localRobustIncrease_le`, `localRobustIncrease_samAlpha_radius_le`.
* Section :
  `samAlphaPerturb`, `samAlphaStep`, `samAlphaIter`, `minGradNorm`.
* Section :
  `clippedSamRho`, `clippedSamPerturb`, `clippedSamStep`, `clippedSamIter`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set TauCeti Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2608_06692

/-! ### Local robust increase (finite-radius sharpness measure) -/

section LocalRobustIncrease

variable {H : Type*} [NormedAddCommGroup H]

/-- Local robust increase $\mathcal{S}_r(x) = \sup_{\|u\| \le r} (f(x + u) - f(x))$. -/
def localRobustIncrease (f : H → ℝ) (r : ℝ) (x : H) : ℝ :=
  sSup ((fun u : H ↦ f (x + u) - f x) '' Metric.closedBall 0 r)

/-- Definitional formula for `localRobustIncrease`. -/
theorem localRobustIncrease_def (f : H → ℝ) (r : ℝ) (x : H) :
    localRobustIncrease f r x =
      sSup ((fun u : H ↦ f (x + u) - f x) '' Metric.closedBall 0 r) := by rfl

/-- At radius `0`, the local robust increase vanishes. -/
@[simp, grind =]
theorem localRobustIncrease_zero_radius (f : H → ℝ) (x : H) :
    localRobustIncrease f 0 x = 0 := by
  rw [localRobustIncrease_def, Metric.closedBall_zero, Set.image_singleton, add_zero, sub_self,
    csSup_singleton]

/-- At any negative radius `r < 0`, the closed ball is empty and `localRobustIncrease` is `0`. -/
theorem localRobustIncrease_neg_radius {r : ℝ} (hr : r < 0) (f : H → ℝ) (x : H) :
    localRobustIncrease f r x = 0 := by
  rw [localRobustIncrease_def, Metric.closedBall_eq_empty.2 hr, Set.image_empty, Real.sSup_empty]

/-- For `0 ≤ r`, `localRobustIncrease f r x` is nonnegative. -/
theorem localRobustIncrease_nonneg {r : ℝ} (hr : 0 ≤ r) (f : H → ℝ) (x : H) :
    0 ≤ localRobustIncrease f r x := by
  by_cases hbdd : BddAbove ((fun u : H ↦ f (x + u) - f x) '' Metric.closedBall 0 r)
  · refine le_csSup hbdd ⟨0, mem_closedBall_self hr, ?_⟩
    simp
  · rw [localRobustIncrease_def, Real.sSup_of_not_bddAbove hbdd]

end LocalRobustIncrease

section

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private lemma norm_div_rpow_smul_eq {c α : ℝ} {v : H} (hc : 0 ≤ c) (hv : v ≠ 0) :
    ‖(c / ‖v‖ ^ α) • v‖ = c * ‖v‖ ^ (1 - α) := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hpow_pos : 0 < ‖v‖ ^ α := Real.rpow_pos_of_pos hvn α
  have hcoeff_nn : 0 ≤ c / ‖v‖ ^ α := div_nonneg hc hpow_pos.le
  rw [norm_smul, Real.norm_of_nonneg hcoeff_nn]
  calc (c / ‖v‖ ^ α) * ‖v‖
      = c * (‖v‖ ^ (1 : ℝ) * ‖v‖ ^ (-α)) := by
        rw [Real.rpow_one, Real.rpow_neg hvn.le, div_eq_mul_inv]
        ring
    _ = c * ‖v‖ ^ (1 - α) := by rw [← Real.rpow_add hvn, sub_eq_add_neg]

end

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma sub_le_radius_bound_of_mem_closedBall {L r : ℝ} {f : H → ℝ}
    (hsmooth : HasLipschitzGrad L f (gradient f)) (x : H) {u : H}
    (hu : u ∈ Metric.closedBall (0 : H) r) :
    f (x + u) - f x ≤ r * ‖gradient f x‖ + L / 2 * r ^ 2 := by
  have hu_norm : ‖u‖ ≤ r := mem_closedBall_zero_iff.1 hu
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq x (x + u)
  rw [add_sub_cancel_left] at hdesc
  have hinner : ⟪gradient f x, u⟫ ≤ r * ‖gradient f x‖ :=
    (real_inner_le_norm (gradient f x) u).trans
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hu_norm (norm_nonneg (gradient f x)))
  have hquad : L / 2 * ‖u‖ ^ 2 ≤ L / 2 * r ^ 2 := by
    have hsq : ‖u‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg u]
    exact mul_le_mul_of_nonneg_left hsq (div_nonneg hsmooth.nonneg zero_le_two)
  linarith

/-- For an `L`-smooth function `f`, the robust-increase image over `Metric.closedBall 0 r` is
bounded above. -/
theorem bddAbove_localRobustIncrease_image {L r : ℝ} {f : H → ℝ}
    (hsmooth : HasLipschitzGrad L f (gradient f)) (x : H) :
    BddAbove ((fun u : H ↦ f (x + u) - f x) '' Metric.closedBall 0 r) :=
  ⟨r * ‖gradient f x‖ + L / 2 * r ^ 2, by
    rintro _ ⟨u, hu, rfl⟩
    exact sub_le_radius_bound_of_mem_closedBall hsmooth x hu⟩

/-- On a proper real inner product space, the supremum in `localRobustIncrease` is attained at a
maximizer in `Metric.closedBall 0 r` whenever `0 ≤ r` and `f` is `L`-smooth. -/
theorem localRobustIncrease_eq_max [ProperSpace H] {L r : ℝ} {f : H → ℝ}
    (hsmooth : HasLipschitzGrad L f (gradient f)) (hr : 0 ≤ r) (x : H) :
    ∃ u ∈ Metric.closedBall (0 : H) r,
      IsMaxOn (fun v ↦ f (x + v) - f x) (Metric.closedBall (0 : H) r) u ∧
        localRobustIncrease f r x = f (x + u) - f x := by
  have hcomp : IsCompact (Metric.closedBall (0 : H) r) := isCompact_closedBall (0 : H) r
  have hne : (Metric.closedBall (0 : H) r).Nonempty := ⟨0, mem_closedBall_self hr⟩
  have hcont : ContinuousOn (fun v : H ↦ f (x + v) - f x) (Metric.closedBall (0 : H) r) :=
    ((hsmooth.continuous.comp (continuous_const.add continuous_id)).sub
      continuous_const).continuousOn
  obtain ⟨u, hu_mem, hu_max⟩ := hcomp.exists_isMaxOn hne hcont
  refine ⟨u, hu_mem, hu_max, le_antisymm ?_ ?_⟩
  · refine csSup_le ⟨f (x + u) - f x, u, hu_mem, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hu_max hv
  · exact le_csSup (bddAbove_localRobustIncrease_image hsmooth x) ⟨u, hu_mem, rfl⟩

/-! ### Minimum gradient norm over the first `T` iterates -/

/-- Best gradient norm $\min_{0 \le k < T} \|\nabla f(x_k)\|$ over the first `T` iterates. -/
def minGradNorm (f : H → ℝ) (x : ℕ → H) (T : ℕ) : ℝ :=
  sInf ((fun k ↦ ‖gradient f (x k)‖) '' Set.Iio T)

/-- Definitional formula for `minGradNorm`. -/
theorem minGradNorm_def (f : H → ℝ) (x : ℕ → H) (T : ℕ) :
    minGradNorm f x T = sInf ((fun k ↦ ‖gradient f (x k)‖) '' Set.Iio T) := by rfl

/-- Over `0` iterates, `minGradNorm` is `0`. -/
@[simp, grind =]
theorem minGradNorm_zero (f : H → ℝ) (x : ℕ → H) : minGradNorm f x 0 = 0 := by
  have hbot : Set.Iio (0 : ℕ) = ∅ := by ext k; simp
  rw [minGradNorm_def, hbot, Set.image_empty, Real.sInf_empty]

/-- `minGradNorm` is always nonnegative. -/
theorem minGradNorm_nonneg (f : H → ℝ) (x : ℕ → H) (T : ℕ) : 0 ≤ minGradNorm f x T := by
  rw [minGradNorm_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _

/-- `minGradNorm f x T` is at most `‖gradient f (x k)‖` for every `k < T`. -/
theorem minGradNorm_le {f : H → ℝ} {x : ℕ → H} {k T : ℕ} (hk : k < T) :
    minGradNorm f x T ≤ ‖gradient f (x k)‖ := by
  rw [minGradNorm_def]
  refine csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _⟩ ⟨k, hk, rfl⟩

/-- Lower-bound characterization for `minGradNorm f x T` when `0 < T`. -/
theorem le_minGradNorm_iff {f : H → ℝ} {x : ℕ → H} {T : ℕ} (hT : 0 < T) {c : ℝ} :
    c ≤ minGradNorm f x T ↔ ∀ k < T, c ≤ ‖gradient f (x k)‖ := by
  refine ⟨fun hc k hk ↦ hc.trans (minGradNorm_le hk), fun h ↦ ?_⟩
  rw [minGradNorm_def]
  refine le_csInf ⟨‖gradient f (x 0)‖, ⟨0, hT, rfl⟩⟩ ?_
  rintro _ ⟨k, hk, rfl⟩
  exact h k hk

/-- For `0 < T`, the minimum gradient norm is attained at some index `k < T`. -/
theorem exists_lt_norm_gradient_eq_minGradNorm {f : H → ℝ} {x : ℕ → H} {T : ℕ} (hT : 0 < T) :
    ∃ k < T, ‖gradient f (x k)‖ = minGradNorm f x T := by
  have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.2 hT.ne'
  obtain ⟨k, hk_mem, hk_min⟩ := Finset.exists_min_image (Finset.range T)
    (fun j ↦ ‖gradient f (x j)‖) hne
  have hk : k < T := Finset.mem_range.1 hk_mem
  refine ⟨k, hk, le_antisymm ?_ (minGradNorm_le hk)⟩
  exact (le_minGradNorm_iff hT).2 fun j hj ↦ hk_min j (Finset.mem_range.2 hj)

/-- Finite-set minimum formula for `minGradNorm f x T` when `0 < T`. -/
theorem minGradNorm_eq_finset_min' {f : H → ℝ} {x : ℕ → H} {T : ℕ} (hT : 0 < T) :
    minGradNorm f x T =
      ((Finset.range T).image fun k ↦ ‖gradient f (x k)‖).min'
        (Finset.Nonempty.image (Finset.nonempty_range_iff.2 hT.ne') _) := by
  set S := (Finset.range T).image fun k ↦ ‖gradient f (x k)‖
  have hne : S.Nonempty := Finset.Nonempty.image (Finset.nonempty_range_iff.2 hT.ne') _
  refine le_antisymm ?_ ?_
  · obtain ⟨k, hk_mem, hk_eq⟩ := Finset.mem_image.1 (S.min'_mem hne)
    exact hk_eq ▸ minGradNorm_le (Finset.mem_range.1 hk_mem)
  · exact (le_minGradNorm_iff hT).2 fun k hk ↦
      S.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hk))

/-! ### Constant-`ρ` `SAM_α` perturbation, step, and iteration -/

/-- Perturbed point $x + \rho \frac{\nabla f(x)}{\|\nabla f(x)\|^\alpha}$ for constant-$\rho$
$\mathrm{SAM}_\alpha$, stopping at `x` when $\nabla f(x) = 0$. -/
def samAlphaPerturb (f : H → ℝ) (ρ α : ℝ) (x : H) : H := by
  classical exact
    if gradient f x = 0 then x else x + (ρ / ‖gradient f x‖ ^ α) • gradient f x

/-- Definitional formula for `samAlphaPerturb`. -/
theorem samAlphaPerturb_def (f : H → ℝ) (ρ α : ℝ) (x : H) :
    samAlphaPerturb f ρ α x = (by
      classical exact
        if gradient f x = 0 then x else x + (ρ / ‖gradient f x‖ ^ α) • gradient f x) := by rfl

@[simp, grind =]
theorem samAlphaPerturb_of_grad_eq_zero {f : H → ℝ} (ρ α : ℝ) {x : H}
    (hg : gradient f x = 0) : samAlphaPerturb f ρ α x = x := by
  classical simp [samAlphaPerturb_def, hg]

@[simp, grind =]
theorem samAlphaPerturb_of_grad_ne_zero {f : H → ℝ} (ρ α : ℝ) {x : H}
    (hg : gradient f x ≠ 0) :
    samAlphaPerturb f ρ α x = x + (ρ / ‖gradient f x‖ ^ α) • gradient f x := by
  classical simp [samAlphaPerturb_def, hg]

/-- At `α = 0`, `samAlphaPerturb` reduces unconditionally to `x + ρ • gradient f x`. -/
theorem samAlphaPerturb_zero_alpha (f : H → ℝ) (ρ : ℝ) (x : H) :
    samAlphaPerturb f ρ 0 x = x + ρ • gradient f x := by
  by_cases hg : gradient f x = 0
  · simp [hg]
  · simp [hg]

/-- Displacement formula `samAlphaPerturb f ρ α x - x`. -/
theorem samAlphaPerturb_sub_self (f : H → ℝ) (ρ α : ℝ) (x : H) :
    samAlphaPerturb f ρ α x - x = (ρ / ‖gradient f x‖ ^ α) • gradient f x := by
  by_cases hg : gradient f x = 0
  · simp [hg]
  · simp [hg]

/-- Exact perturbation radius when `gradient f x ≠ 0` and `0 ≤ ρ`. -/
theorem norm_samAlphaPerturb_sub_of_ne {f : H → ℝ} {ρ α : ℝ} {x : H}
    (hg : gradient f x ≠ 0) (hρ : 0 ≤ ρ) :
    ‖samAlphaPerturb f ρ α x - x‖ = ρ * ‖gradient f x‖ ^ (1 - α) := by
  rw [samAlphaPerturb_sub_self]
  exact norm_div_rpow_smul_eq hρ hg

/-- Effective perturbation radius bound
`‖samAlphaPerturb f ρ α x - x‖ ≤ ρ * ‖gradient f x‖ ^ (1 - α)`. -/
theorem norm_samAlphaPerturb_sub_le {f : H → ℝ} {ρ α : ℝ} (hρ : 0 ≤ ρ) (x : H) :
    ‖samAlphaPerturb f ρ α x - x‖ ≤ ρ * ‖gradient f x‖ ^ (1 - α) := by
  by_cases hg : gradient f x = 0
  · simp only [samAlphaPerturb_of_grad_eq_zero ρ α hg, sub_self, norm_zero]
    exact mul_nonneg hρ (Real.rpow_nonneg (norm_nonneg _) _)
  · exact (norm_samAlphaPerturb_sub_of_ne hg hρ).le

/-- One step of constant-$\rho$ $\mathrm{SAM}_\alpha$, stopping at `x` when $\nabla f(x) = 0$. -/
def samAlphaStep (f : H → ℝ) (h ρ α : ℝ) (x : H) : H := by
  classical exact
    if gradient f x = 0 then x else x - h • gradient f (samAlphaPerturb f ρ α x)

/-- Definitional formula for `samAlphaStep`. -/
theorem samAlphaStep_def (f : H → ℝ) (h ρ α : ℝ) (x : H) :
    samAlphaStep f h ρ α x = (by
      classical exact
        if gradient f x = 0 then x else x - h • gradient f (samAlphaPerturb f ρ α x)) := by rfl

@[simp, grind =]
theorem samAlphaStep_of_grad_eq_zero {f : H → ℝ} (h ρ α : ℝ) {x : H}
    (hg : gradient f x = 0) : samAlphaStep f h ρ α x = x := by
  classical simp [samAlphaStep_def, hg]

@[simp, grind =]
theorem samAlphaStep_of_grad_ne_zero {f : H → ℝ} (h ρ α : ℝ) {x : H}
    (hg : gradient f x ≠ 0) :
    samAlphaStep f h ρ α x = x - h • gradient f (samAlphaPerturb f ρ α x) := by
  classical simp [samAlphaStep_def, hg]

/-- At `α = 0`, `samAlphaStep` reduces unconditionally to unnormalized SAM. -/
theorem samAlphaStep_zero_alpha (f : H → ℝ) (h ρ : ℝ) (x : H) :
    samAlphaStep f h ρ 0 x = x - h • gradient f (x + ρ • gradient f x) := by
  by_cases hg : gradient f x = 0 <;> simp [hg]

/-- Unconditional gradient-step representation `samAlphaStep f h ρ α x =
x - h • gradient f (samAlphaPerturb f ρ α x)`. -/
theorem samAlphaStep_eq_sub (f : H → ℝ) (h ρ α : ℝ) (x : H) :
    samAlphaStep f h ρ α x = x - h • gradient f (samAlphaPerturb f ρ α x) := by
  by_cases hg : gradient f x = 0 <;> simp [hg]

/-- Constant-$\rho$ $\mathrm{SAM}_\alpha$ iteration sequence starting from `x₀`. -/
def samAlphaIter (f : H → ℝ) (h ρ α : ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => samAlphaStep f h ρ α (samAlphaIter f h ρ α x₀ k)

/-- Definitional characterization of `samAlphaIter` as repeated `samAlphaStep`. -/
theorem samAlphaIter_def (f : H → ℝ) (h ρ α : ℝ) (x₀ : H) (k : ℕ) :
    samAlphaIter f h ρ α x₀ k = (samAlphaStep f h ρ α)^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact congrArg (samAlphaStep f h ρ α) ih

@[simp, grind =]
theorem samAlphaIter_zero (f : H → ℝ) (h ρ α : ℝ) (x₀ : H) :
    samAlphaIter f h ρ α x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem samAlphaIter_succ (f : H → ℝ) (h ρ α : ℝ) (x₀ : H) (k : ℕ) :
    samAlphaIter f h ρ α x₀ (k + 1) =
      samAlphaStep f h ρ α (samAlphaIter f h ρ α x₀ k) := by rfl

/-- Once `gradient f (samAlphaIter f h ρ α x₀ k) = 0`, all subsequent iterates remain fixed. -/
theorem samAlphaIter_fixed_of_grad_eq_zero {f : H → ℝ} {h ρ α : ℝ} {x₀ : H} {k : ℕ}
    (hg : gradient f (samAlphaIter f h ρ α x₀ k) = 0) {m : ℕ} (hm : k ≤ m) :
    samAlphaIter f h ρ α x₀ m = samAlphaIter f h ρ α x₀ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, samAlphaIter_succ, ih (Nat.le_add_right k d),
      samAlphaStep_of_grad_eq_zero _ _ _ hg]

/-! ### Clipped `SAM_α` radius, perturbation, step, and iteration -/

/-- Clipped perturbation parameter
$\rho_k = \min\{\rho, \frac{\theta}{L} \|\nabla f(x)\|^\alpha\}$. -/
def clippedSamRho (f : H → ℝ) (L ρ α θ : ℝ) (x : H) : ℝ :=
  min ρ (θ / L * ‖gradient f x‖ ^ α)

/-- Definitional formula for `clippedSamRho`. -/
theorem clippedSamRho_def (f : H → ℝ) (L ρ α θ : ℝ) (x : H) :
    clippedSamRho f L ρ α θ x = min ρ (θ / L * ‖gradient f x‖ ^ α) := by rfl

/-- Nonnegativity of `clippedSamRho` when `0 ≤ L`, `0 ≤ ρ`, `0 ≤ θ`. -/
theorem clippedSamRho_nonneg {f : H → ℝ} {L ρ α θ : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ)
    (hθ : 0 ≤ θ) (x : H) : 0 ≤ clippedSamRho f L ρ α θ x :=
  le_min hρ (mul_nonneg (div_nonneg hθ hL) (Real.rpow_nonneg (norm_nonneg _) _))

/-- `clippedSamRho` never exceeds `ρ`. -/
theorem clippedSamRho_le_rho (f : H → ℝ) (L ρ α θ : ℝ) (x : H) :
    clippedSamRho f L ρ α θ x ≤ ρ :=
  min_le_left _ _

/-- `clippedSamRho` never exceeds `θ / L * ‖gradient f x‖ ^ α`. -/
theorem clippedSamRho_le_div (f : H → ℝ) (L ρ α θ : ℝ) (x : H) :
    clippedSamRho f L ρ α θ x ≤ θ / L * ‖gradient f x‖ ^ α :=
  min_le_right _ _

/-- In the unclipped regime `ρ ≤ θ / L * ‖gradient f x‖ ^ α`, `clippedSamRho` equals `ρ`. -/
theorem clippedSamRho_eq_rho_of_le {f : H → ℝ} {L ρ α θ : ℝ} {x : H}
    (hle : ρ ≤ θ / L * ‖gradient f x‖ ^ α) : clippedSamRho f L ρ α θ x = ρ :=
  min_eq_left hle

/-- In the clipped regime `θ / L * ‖gradient f x‖ ^ α ≤ ρ`, `clippedSamRho` equals the cap. -/
theorem clippedSamRho_eq_div_of_le {f : H → ℝ} {L ρ α θ : ℝ} {x : H}
    (hle : θ / L * ‖gradient f x‖ ^ α ≤ ρ) :
    clippedSamRho f L ρ α θ x = θ / L * ‖gradient f x‖ ^ α :=
  min_eq_right hle

/-- Clipped $\mathrm{SAM}_\alpha$ perturbed point
$x + \rho_k \frac{\nabla f(x)}{\|\nabla f(x)\|^\alpha}$, stopping at `x` when $\nabla f(x) = 0$. -/
def clippedSamPerturb (f : H → ℝ) (L ρ α θ : ℝ) (x : H) : H := by
  classical exact
    if gradient f x = 0 then x
    else x + (clippedSamRho f L ρ α θ x / ‖gradient f x‖ ^ α) • gradient f x

/-- Definitional formula for `clippedSamPerturb`. -/
theorem clippedSamPerturb_def (f : H → ℝ) (L ρ α θ : ℝ) (x : H) :
    clippedSamPerturb f L ρ α θ x = (by
      classical exact
        if gradient f x = 0 then x
        else x + (clippedSamRho f L ρ α θ x / ‖gradient f x‖ ^ α) • gradient f x) := by rfl

@[simp, grind =]
theorem clippedSamPerturb_of_grad_eq_zero {f : H → ℝ} (L ρ α θ : ℝ) {x : H}
    (hg : gradient f x = 0) : clippedSamPerturb f L ρ α θ x = x := by
  classical simp [clippedSamPerturb_def, hg]

@[simp, grind =]
theorem clippedSamPerturb_of_grad_ne_zero {f : H → ℝ} (L ρ α θ : ℝ) {x : H}
    (hg : gradient f x ≠ 0) :
    clippedSamPerturb f L ρ α θ x =
      x + (clippedSamRho f L ρ α θ x / ‖gradient f x‖ ^ α) • gradient f x := by
  classical simp [clippedSamPerturb_def, hg]

/-- Displacement formula `clippedSamPerturb f L ρ α θ x - x`. -/
theorem clippedSamPerturb_sub_self (f : H → ℝ) (L ρ α θ : ℝ) (x : H) :
    clippedSamPerturb f L ρ α θ x - x =
      (clippedSamRho f L ρ α θ x / ‖gradient f x‖ ^ α) • gradient f x := by
  by_cases hg : gradient f x = 0
  · simp [hg]
  · simp [hg]

/-- Exact clipped perturbation radius when `gradient f x ≠ 0` and `0 ≤ L, ρ, θ`. -/
theorem norm_clippedSamPerturb_sub_of_ne {f : H → ℝ} {L ρ α θ : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ)
    (hθ : 0 ≤ θ) {x : H} (hg : gradient f x ≠ 0) :
    ‖clippedSamPerturb f L ρ α θ x - x‖ =
      clippedSamRho f L ρ α θ x * ‖gradient f x‖ ^ (1 - α) := by
  rw [clippedSamPerturb_sub_self]
  exact norm_div_rpow_smul_eq (clippedSamRho_nonneg hL hρ hθ x) hg

/-- Relative gradient-scaled bound
`‖clippedSamPerturb f L ρ α θ x - x‖ ≤ θ / L * ‖gradient f x‖`. -/
theorem norm_clippedSamPerturb_sub_le {f : H → ℝ} {L ρ α θ : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ)
    (hθ : 0 ≤ θ) (x : H) :
    ‖clippedSamPerturb f L ρ α θ x - x‖ ≤ θ / L * ‖gradient f x‖ := by
  by_cases hg : gradient f x = 0
  · simp [hg]
  · have hgn : 0 < ‖gradient f x‖ := norm_pos_iff.2 hg
    rw [norm_clippedSamPerturb_sub_of_ne hL hρ hθ hg]
    calc clippedSamRho f L ρ α θ x * ‖gradient f x‖ ^ (1 - α)
        ≤ (θ / L * ‖gradient f x‖ ^ α) * ‖gradient f x‖ ^ (1 - α) :=
          mul_le_mul_of_nonneg_right (clippedSamRho_le_div f L ρ α θ x)
            (Real.rpow_nonneg (norm_nonneg _) _)
      _ = θ / L * (‖gradient f x‖ ^ α * ‖gradient f x‖ ^ (1 - α)) := mul_assoc _ _ _
      _ = θ / L * ‖gradient f x‖ := by
          rw [← Real.rpow_add hgn, add_sub_cancel, Real.rpow_one]

/-- Unclipped-envelope bound
`‖clippedSamPerturb f L ρ α θ x - x‖ ≤ ρ * ‖gradient f x‖ ^ (1 - α)`. -/
theorem norm_clippedSamPerturb_sub_le_rho {f : H → ℝ} {L ρ α θ : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ)
    (hθ : 0 ≤ θ) (x : H) :
    ‖clippedSamPerturb f L ρ α θ x - x‖ ≤ ρ * ‖gradient f x‖ ^ (1 - α) := by
  by_cases hg : gradient f x = 0
  · simp only [clippedSamPerturb_of_grad_eq_zero L ρ α θ hg, sub_self, norm_zero]
    exact mul_nonneg hρ (Real.rpow_nonneg (norm_nonneg _) _)
  · rw [norm_clippedSamPerturb_sub_of_ne hL hρ hθ hg]
    exact mul_le_mul_of_nonneg_right (clippedSamRho_le_rho f L ρ α θ x)
      (Real.rpow_nonneg (norm_nonneg _) _)

/-- When `ρ ≤ θ / L * ‖gradient f x‖ ^ α`, `clippedSamPerturb` agrees with `samAlphaPerturb`. -/
theorem clippedSamPerturb_eq_samAlphaPerturb_of_le {f : H → ℝ} {L ρ α θ : ℝ} {x : H}
    (hle : ρ ≤ θ / L * ‖gradient f x‖ ^ α) :
    clippedSamPerturb f L ρ α θ x = samAlphaPerturb f ρ α x := by
  by_cases hg : gradient f x = 0
  · simp [hg]
  · simp [hg, clippedSamRho_eq_rho_of_le hle]

/-- When `θ / L * ‖gradient f x‖ ^ α ≤ ρ`, `clippedSamPerturb` reduces to
`x + (θ / L) • gradient f x`. -/
theorem clippedSamPerturb_eq_add_smul_of_le {f : H → ℝ} {L ρ α θ : ℝ} {x : H}
    (hle : θ / L * ‖gradient f x‖ ^ α ≤ ρ) :
    clippedSamPerturb f L ρ α θ x = x + (θ / L) • gradient f x := by
  by_cases hg : gradient f x = 0
  · simp [hg]
  · have hpow_ne : ‖gradient f x‖ ^ α ≠ 0 :=
      (Real.rpow_pos_of_pos (norm_pos_iff.2 hg) α).ne'
    simp [hg, clippedSamRho_eq_div_of_le hle, mul_div_cancel_right₀ _ hpow_ne]

/-- One step of clipped $\mathrm{SAM}_\alpha$, stopping at `x` when $\nabla f(x) = 0$. -/
def clippedSamStep (f : H → ℝ) (L h ρ α θ : ℝ) (x : H) : H := by
  classical exact
    if gradient f x = 0 then x else x - h • gradient f (clippedSamPerturb f L ρ α θ x)

/-- Definitional formula for `clippedSamStep`. -/
theorem clippedSamStep_def (f : H → ℝ) (L h ρ α θ : ℝ) (x : H) :
    clippedSamStep f L h ρ α θ x = (by
      classical exact
        if gradient f x = 0 then x else x - h • gradient f (clippedSamPerturb f L ρ α θ x)) := by
  rfl

@[simp, grind =]
theorem clippedSamStep_of_grad_eq_zero {f : H → ℝ} (L h ρ α θ : ℝ) {x : H}
    (hg : gradient f x = 0) : clippedSamStep f L h ρ α θ x = x := by
  classical simp [clippedSamStep_def, hg]

@[simp, grind =]
theorem clippedSamStep_of_grad_ne_zero {f : H → ℝ} (L h ρ α θ : ℝ) {x : H}
    (hg : gradient f x ≠ 0) :
    clippedSamStep f L h ρ α θ x = x - h • gradient f (clippedSamPerturb f L ρ α θ x) := by
  classical simp [clippedSamStep_def, hg]

/-- When `ρ ≤ θ / L * ‖gradient f x‖ ^ α`, `clippedSamStep` agrees with `samAlphaStep`. -/
theorem clippedSamStep_eq_samAlphaStep_of_le {f : H → ℝ} (h : ℝ) {L ρ α θ : ℝ} {x : H}
    (hle : ρ ≤ θ / L * ‖gradient f x‖ ^ α) :
    clippedSamStep f L h ρ α θ x = samAlphaStep f h ρ α x := by
  by_cases hg : gradient f x = 0
  · simp [hg]
  · simp [hg, clippedSamRho_eq_rho_of_le hle]

/-- Unconditional gradient-step representation `clippedSamStep f L h ρ α θ x =
x - h • gradient f (clippedSamPerturb f L ρ α θ x)`. -/
theorem clippedSamStep_eq_sub (f : H → ℝ) (L h ρ α θ : ℝ) (x : H) :
    clippedSamStep f L h ρ α θ x = x - h • gradient f (clippedSamPerturb f L ρ α θ x) := by
  by_cases hg : gradient f x = 0 <;> simp [hg]

/-- Clipped $\mathrm{SAM}_\alpha$ iteration sequence starting from `x₀`. -/
def clippedSamIter (f : H → ℝ) (L h ρ α θ : ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => clippedSamStep f L h ρ α θ (clippedSamIter f L h ρ α θ x₀ k)

/-- Definitional characterization of `clippedSamIter` as iterated `clippedSamStep`. -/
theorem clippedSamIter_def (f : H → ℝ) (L h ρ α θ : ℝ) (x₀ : H) (k : ℕ) :
    clippedSamIter f L h ρ α θ x₀ k = (clippedSamStep f L h ρ α θ)^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact congrArg (clippedSamStep f L h ρ α θ) ih

@[simp, grind =]
theorem clippedSamIter_zero (f : H → ℝ) (L h ρ α θ : ℝ) (x₀ : H) :
    clippedSamIter f L h ρ α θ x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem clippedSamIter_succ (f : H → ℝ) (L h ρ α θ : ℝ) (x₀ : H) (k : ℕ) :
    clippedSamIter f L h ρ α θ x₀ (k + 1) =
      clippedSamStep f L h ρ α θ (clippedSamIter f L h ρ α θ x₀ k) := by rfl

/-- Once `gradient f (clippedSamIter f L h ρ α θ x₀ k) = 0`, all subsequent iterates stay
fixed. -/
theorem clippedSamIter_fixed_of_grad_eq_zero {f : H → ℝ} {L h ρ α θ : ℝ} {x₀ : H} {k : ℕ}
    (hg : gradient f (clippedSamIter f L h ρ α θ x₀ k) = 0) {m : ℕ} (hm : k ≤ m) :
    clippedSamIter f L h ρ α θ x₀ m = clippedSamIter f L h ρ α θ x₀ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, clippedSamIter_succ, ih (Nat.le_add_right k d),
      clippedSamStep_of_grad_eq_zero _ _ _ _ _ hg]

/-! ### Section 2: Perturbed descent and local robust increase bounds -/

/-- **Perturbed descent (gradient-error form).**
For an `L`-smooth function `f` (`0 < L`) and stepsize `0 < h ≤ 1 / L`,
`f (x - h • gradient f y) ≤
  f x - h / 2 * (‖gradient f x‖ ^ 2 - ‖gradient f y - gradient f x‖ ^ 2)`. -/
theorem perturbed_descent {L h : ℝ} {f : H → ℝ} (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f (gradient f)) (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x y : H) :
    f (x - h • gradient f y) ≤
      f x - h / 2 * (‖gradient f x‖ ^ 2 - ‖gradient f y - gradient f x‖ ^ 2) := by
  have h1 := PaperLib.Optimization.HasLipschitzGrad.apply_sub_smul_le_of_mul_le_one hsmooth
    x (gradient f y) hh0.le (by simpa [mul_comm] using (le_div_iff₀ hL).1 hhL)
  exact h1.trans_eq (by ring)

/-- **Perturbed descent (radius form).**
For an `L`-smooth function `f` (`0 < L`) and stepsize `0 < h ≤ 1 / L`,
`f (x - h • gradient f y) ≤ f x - h / 2 * (‖gradient f x‖ ^ 2 - L ^ 2 * ‖y - x‖ ^ 2)`. -/
theorem perturbed_descent_radius {L h : ℝ} {f : H → ℝ} (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f (gradient f)) (hh0 : 0 < h) (hhL : h ≤ 1 / L) (x y : H) :
    f (x - h • gradient f y) ≤
      f x - h / 2 * (‖gradient f x‖ ^ 2 - L ^ 2 * ‖y - x‖ ^ 2) := by
  have hdesc := perturbed_descent hL hsmooth hh0 hhL x y
  have hlip : ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖ := hsmooth.lipschitz y x
  have hsq : ‖gradient f y - gradient f x‖ ^ 2 ≤ L ^ 2 * ‖y - x‖ ^ 2 := by
    have hnn : 0 ≤ ‖gradient f y - gradient f x‖ := norm_nonneg _
    nlinarith
  have hmul : h / 2 * ‖gradient f y - gradient f x‖ ^ 2 ≤ h / 2 * (L ^ 2 * ‖y - x‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hsq (div_nonneg hh0.le zero_le_two)
  linarith

/-- Sequence form of `perturbed_descent` along
`x (k + 1) = x k - h • gradient f (y k)`. -/
theorem perturbed_descent_seq {L h : ℝ} {f : H → ℝ} (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f (gradient f)) (hh0 : 0 < h) (hhL : h ≤ 1 / L)
    {x y : ℕ → H} (hx : ∀ k, x (k + 1) = x k - h • gradient f (y k)) (k : ℕ) :
    f (x (k + 1)) ≤
      f (x k) - h / 2 * (‖gradient f (x k)‖ ^ 2 - ‖gradient f (y k) - gradient f (x k)‖ ^ 2) := by
  rw [hx k]
  exact perturbed_descent hL hsmooth hh0 hhL (x k) (y k)

/-- Sequence form of `perturbed_descent_radius` along
`x (k + 1) = x k - h • gradient f (y k)`. -/
theorem perturbed_descent_radius_seq {L h : ℝ} {f : H → ℝ} (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f (gradient f)) (hh0 : 0 < h) (hhL : h ≤ 1 / L)
    {x y : ℕ → H} (hx : ∀ k, x (k + 1) = x k - h • gradient f (y k)) (k : ℕ) :
    f (x (k + 1)) ≤
      f (x k) - h / 2 * (‖gradient f (x k)‖ ^ 2 - L ^ 2 * ‖y k - x k‖ ^ 2) := by
  rw [hx k]
  exact perturbed_descent_radius hL hsmooth hh0 hhL (x k) (y k)

/-- **Local robust increase bound.**
For an `L`-smooth function `f` and `0 ≤ r`,
`0 ≤ localRobustIncrease f r x ≤ r * ‖gradient f x‖ + L / 2 * r ^ 2`. -/
theorem localRobustIncrease_le {L r : ℝ} {f : H → ℝ}
    (hsmooth : HasLipschitzGrad L f (gradient f)) (hr : 0 ≤ r) (x : H) :
    0 ≤ localRobustIncrease f r x ∧
      localRobustIncrease f r x ≤ r * ‖gradient f x‖ + L / 2 * r ^ 2 := by
  refine ⟨localRobustIncrease_nonneg hr f x, ?_⟩
  refine csSup_le ⟨0, 0, mem_closedBall_self hr, by simp⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  exact sub_le_radius_bound_of_mem_closedBall hsmooth x hu

/-- **Local robust increase at the effective `SAM_α` radius.**
For an `L`-smooth function `f` and `0 ≤ ρ`, evaluates `localRobustIncrease_le` at
`r = ρ * ‖gradient f x‖ ^ (1 - α)`. -/
theorem localRobustIncrease_samAlpha_radius_le {L ρ α : ℝ} {f : H → ℝ}
    (hsmooth : HasLipschitzGrad L f (gradient f)) (hρ : 0 ≤ ρ) (x : H) :
    localRobustIncrease f (ρ * ‖gradient f x‖ ^ (1 - α)) x ≤
      ρ * ‖gradient f x‖ ^ (2 - α) + L * ρ ^ 2 / 2 * ‖gradient f x‖ ^ (2 * (1 - α)) := by
  have hr : 0 ≤ ρ * ‖gradient f x‖ ^ (1 - α) :=
    mul_nonneg hρ (Real.rpow_nonneg (norm_nonneg _) _)
  have hbound := (localRobustIncrease_le hsmooth hr x).2
  by_cases hg : gradient f x = 0
  · have hnorm0 : ‖gradient f x‖ = 0 := by simp [hg]
    rcases eq_or_ne α 1 with rfl | hα
    · simp only [sub_self, Real.rpow_zero, mul_one, hnorm0, mul_zero, zero_add] at hbound ⊢
      have hrhs : (2 : ℝ) - 1 = 1 := by norm_num
      rw [hrhs, Real.rpow_one, mul_zero, zero_add]
      exact hbound.trans_eq (by ring)
    · have hr0 : ρ * ‖gradient f x‖ ^ (1 - α) = 0 := by
        rw [hnorm0, Real.zero_rpow (sub_ne_zero.2 (Ne.symm hα)), mul_zero]
      rw [hr0, localRobustIncrease_zero_radius]
      exact add_nonneg (mul_nonneg hρ (Real.rpow_nonneg (norm_nonneg _) _))
        (mul_nonneg (div_nonneg (mul_nonneg hsmooth.nonneg (sq_nonneg ρ)) zero_le_two)
          (Real.rpow_nonneg (norm_nonneg _) _))
  · have hgn : 0 < ‖gradient f x‖ := norm_pos_iff.2 hg
    refine hbound.trans_eq ?_
    have h1 : (ρ * ‖gradient f x‖ ^ (1 - α)) * ‖gradient f x‖ =
        ρ * ‖gradient f x‖ ^ (2 - α) := by
      calc (ρ * ‖gradient f x‖ ^ (1 - α)) * ‖gradient f x‖
          = ρ * (‖gradient f x‖ ^ (1 - α) * ‖gradient f x‖ ^ (1 : ℝ)) := by
            rw [Real.rpow_one, mul_assoc]
        _ = ρ * ‖gradient f x‖ ^ (1 - α + 1) := by rw [Real.rpow_add hgn]
        _ = ρ * ‖gradient f x‖ ^ (2 - α) := by congr 2; ring
    have h2 : L / 2 * (ρ * ‖gradient f x‖ ^ (1 - α)) ^ 2 =
        L * ρ ^ 2 / 2 * ‖gradient f x‖ ^ (2 * (1 - α)) := by
      have hsq : (‖gradient f x‖ ^ (1 - α)) ^ 2 = ‖gradient f x‖ ^ (2 * (1 - α)) := by
        rw [← Real.rpow_natCast (‖gradient f x‖ ^ (1 - α)) 2, ← Real.rpow_mul hgn.le]
        congr 1; norm_num; ring
      calc L / 2 * (ρ * ‖gradient f x‖ ^ (1 - α)) ^ 2
          = L * ρ ^ 2 / 2 * (‖gradient f x‖ ^ (1 - α)) ^ 2 := by ring
        _ = L * ρ ^ 2 / 2 * ‖gradient f x‖ ^ (2 * (1 - α)) := by rw [hsq]
    rw [h1, h2]

end

end Papers.arxiv_2608_06692

end
