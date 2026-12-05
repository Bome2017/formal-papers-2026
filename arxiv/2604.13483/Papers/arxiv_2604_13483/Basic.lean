/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Hanmin Li, Xun Qian,
   Peter Richtárik, "Broximal Alignment for Global Non-Convex Optimization", arXiv:2604.13483,
   https://arxiv.org/abs/2604.13483. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_13483/README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2604_13483.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Normal Cone of Weighted Balls, First-Order Optimality, and First Brox Theorem

Establishes the foundational variational-analysis facts used throughout the paper:
the subdifferential of the indicator function and explicit normal cone of a weighted ball
$\mathcal{B}_{\mathbf{X}}(x, t)$, the first-order normal-cone optimality condition for
differentiable minimization over $\mathcal{B}_{\mathbf{X}}(x, t)$, and the non-convex
First Brox Theorem guaranteeing nonemptiness of $\mathrm{brox}^t_f(x)$ and optimality when
the ball intersects $\mathcal{X}_f$.

## Main declarations

- `posDef_one`: positive definiteness of the identity matrix over `ℝ`.
- `erealSubdifferential_erealIndicator_xBall`, `normalCone_xBall_eq_of_eq`,
  `normalCone_xBall_eq_of_lt`, `normalCone_xBall_eq_of_gt`, `normalCone_xBall_one_eq_of_eq`:
  subdifferential of $\delta_{\mathcal{B}_{\mathbf{X}}(x, t)}$ and normal cone characterization.
- `neg_gradient_mem_normalCone_of_isMinOn`, `neg_gradient_mem_normalCone_of_mem_brox`:
  first-order optimality $-\nabla f(u) \in \mathcal{N}_{\mathcal{B}_{\mathbf{X}}(x, t)}(u)$.
- `brox_nonempty`, `brox_subset_globalMinimizers_of_inter_nonempty`, `first_brox_nonconvex`:
  non-convex First Brox Theorem.

## Source correspondence

Read against `example_paper.tex` (`arXiv:2604.13483`):
- Appendix A: `erealSubdifferential_erealIndicator_xBall`,
  `normalCone_xBall_eq_of_eq`, `normalCone_xBall_eq_of_lt`, `normalCone_xBall_eq_of_gt`.
- Appendix A: `neg_gradient_mem_normalCone_of_isMinOn`,
  `neg_gradient_mem_normalCone_of_mem_brox`.
- Appendix A: `brox_nonempty`,
  `brox_subset_globalMinimizers_of_inter_nonempty`, `first_brox_nonconvex`.

## Formalization Notes

None for the results in this module.
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2604_13483

section NormalConeOfBall

variable {d : ℕ}

/-- The identity matrix in `Matrix (Fin d) (Fin d) ℝ` is positive definite. -/
theorem posDef_one : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one, fun v hv ↦ ?_⟩
  simp only [Matrix.one_mulVec, dotProduct, star_trivial]
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- The extended-real subdifferential of the indicator function of $\mathcal{B}_{\mathbf{X}}(x, t)$
equals its normal cone. -/
theorem erealSubdifferential_erealIndicator_xBall (X : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Optimization.erealSubdifferential (Optimization.erealIndicator (xBall X x t)) y =
      Optimization.normalCone (xBall X x t) y :=
  Optimization.erealSubdifferential_erealIndicator_eq_normalCone (xBall X x t) y

/-- Outside the ball ($\|x - y\|_{\mathbf{X}} > t$), the normal cone of
$\mathcal{B}_{\mathbf{X}}(x, t)$ at $y$ is empty. -/
theorem normalCone_xBall_eq_of_gt {X : Matrix (Fin d) (Fin d) ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} {t : ℝ} (hy : t < xNorm X (x - y)) :
    Optimization.normalCone (xBall X x t) y = ∅ := by
  apply Optimization.normalCone_of_notMem
  rw [mem_xBall_iff, xNorm_sub_rev]
  exact not_le.mpr hy

/-- Strictly inside the ball ($\|x - y\|_{\mathbf{X}} < t$), the normal cone of
$\mathcal{B}_{\mathbf{X}}(x, t)$ at $y$ is $\{0\}$. -/
theorem normalCone_xBall_eq_of_lt {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    {x y : EuclideanSpace ℝ (Fin d)} {t : ℝ} (hy : xNorm X (x - y) < t) :
    Optimization.normalCone (xBall X x t) y = {0} := by
  have hy_mem : y ∈ xBall X x t := by
    rw [mem_xBall_iff, xNorm_sub_rev]
    exact hy.le
  ext g
  simp only [Optimization.mem_normalCone_iff, mem_singleton_iff]
  constructor
  · rintro ⟨-, hcone⟩
    by_cases hg : g = 0
    · exact hg
    · have hng : 0 < xNorm X g := (xNorm_pos_iff hX).mpr hg
      have hgap : 0 < t - xNorm X (y - x) := by
        rw [xNorm_sub_rev]
        linarith
      let ε : ℝ := (t - xNorm X (y - x)) / xNorm X g
      have hε : 0 < ε := div_pos hgap hng
      have hz : y + ε • g ∈ xBall X x t := by
        rw [mem_xBall_iff]
        have hsub : y + ε • g - x = (y - x) + ε • g := by abel
        rw [hsub]
        calc
          xNorm X ((y - x) + ε • g) ≤ xNorm X (y - x) + xNorm X (ε • g) := xNorm_add_le hX _ _
          _ = xNorm X (y - x) + ε * xNorm X g := by rw [xNorm_smul, abs_of_pos hε]
          _ = t := by
            dsimp [ε]
            rw [div_mul_cancel₀ _ hng.ne']
            ring
      have hle := hcone (y + ε • g) hz
      rw [add_sub_cancel_left, real_inner_smul_right] at hle
      have hgg : ⟪g, g⟫ ≤ 0 := by nlinarith
      have hgn : ‖g‖ ^ 2 ≤ 0 := by rwa [← real_inner_self_eq_norm_sq]
      exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg g]) (norm_nonneg g))
  · rintro rfl
    exact ⟨hy_mem, fun _ _ ↦ by simp⟩

/-- On the boundary of a positive-radius $\mathbf{X}$-ball ($\|x - y\|_{\mathbf{X}} = t > 0$),
the normal cone is the nonnegative ray $\mathbb{R}_{\ge 0}\,\mathbf{X}(y - x)$. -/
theorem normalCone_xBall_eq_of_eq {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    {x y : EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : 0 < t) (hy : xNorm X (x - y) = t) :
    Optimization.normalCone (xBall X x t) y =
      {g | ∃ c : ℝ, 0 ≤ c ∧ g = c • X.toEuclideanLin (y - x)} := by
  have hy' : xNorm X (y - x) = t := by rwa [xNorm_sub_rev] at hy
  have hy_mem : y ∈ xBall X x t := by rw [mem_xBall_iff, hy']
  let w : EuclideanSpace ℝ (Fin d) := X.toEuclideanLin (y - x)
  have hwy : ⟪w, y - x⟫ = t ^ 2 := by
    rw [show ⟪w, y - x⟫ = xInner X (y - x) (y - x) from (xInner_def X (y - x) (y - x)).symm,
      ← xNorm_sq hX, hy']
  have hw_ne : w ≠ 0 := by
    intro hw0
    rw [hw0, inner_zero_left] at hwy
    nlinarith
  ext g
  simp only [Optimization.mem_normalCone_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨-, hcone⟩
    have horth : ∀ v : EuclideanSpace ℝ (Fin d), ⟪w, v⟫ = 0 → ⟪g, v⟫ ≤ 0 := by
      intro v hv
      have hxv : xInner X (y - x) v = 0 := by rwa [xInner_def]
      let r : ℝ → ℝ := fun ε ↦ xNorm X ((y - x) + ε • v)
      have hr_sq : ∀ ε : ℝ, r ε ^ 2 = t ^ 2 + ε ^ 2 * xNorm X v ^ 2 := by
        intro ε
        dsimp [r]
        rw [xNorm_add_sq hX, hy', xInner_smul_right, hxv, xNorm_smul, mul_pow, sq_abs]
        ring
      have hr_pos : ∀ ε : ℝ, 0 < r ε := by
        intro ε
        have hsq : 0 < r ε ^ 2 := by
          rw [hr_sq ε]
          have : 0 ≤ ε ^ 2 * xNorm X v ^ 2 := by positivity
          nlinarith
        exact lt_of_le_of_ne (xNorm_nonneg X _) (by intro h0; rw [← h0] at hsq; norm_num at hsq)
      have hquot : ∀ ε : ℝ, 0 < ε →
          (t / r ε) * ⟪g, v⟫ ≤
            ε * (xNorm X v ^ 2 / (r ε * (r ε + t))) * ⟪g, y - x⟫ := by
        intro ε hε
        let z : EuclideanSpace ℝ (Fin d) := x + (t / r ε) • ((y - x) + ε • v)
        have hz_mem : z ∈ xBall X x t := by
          rw [mem_xBall_iff]
          have hsub : z - x = (t / r ε) • ((y - x) + ε • v) := by
            dsimp [z]
            abel
          rw [hsub, xNorm_smul, abs_of_pos (div_pos ht (hr_pos ε))]
          change (t / r ε) * r ε ≤ t
          rw [div_mul_cancel₀ _ (hr_pos ε).ne']
        have hle := hcone z hz_mem
        have hzy : z - y = (t / r ε - 1) • (y - x) + (t / r ε * ε) • v := by
          dsimp [z]
          module
        rw [hzy, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hle
        have hdiff : 1 - t / r ε = ε ^ 2 * xNorm X v ^ 2 / (r ε * (r ε + t)) := by
          have hrp : r ε ≠ 0 := (hr_pos ε).ne'
          have hrpt : r ε + t ≠ 0 := by linarith [hr_pos ε]
          have hnum : r ε ^ 2 - t ^ 2 = ε ^ 2 * xNorm X v ^ 2 := by linarith [hr_sq ε]
          field_simp [hrp, hrpt]
          nlinarith
        have h1 : (t / r ε * ε) * ⟪g, v⟫ ≤ (1 - t / r ε) * ⟪g, y - x⟫ := by linarith
        rw [hdiff] at h1
        have hdiv := div_le_div_of_nonneg_right h1 hε.le
        have hL : (t / r ε * ε) * ⟪g, v⟫ / ε = (t / r ε) * ⟪g, v⟫ := by
          field_simp [hε.ne']
        have hR : ε ^ 2 * xNorm X v ^ 2 / (r ε * (r ε + t)) * ⟪g, y - x⟫ / ε =
            ε * (xNorm X v ^ 2 / (r ε * (r ε + t))) * ⟪g, y - x⟫ := by
          field_simp [hε.ne']
        rwa [hL, hR] at hdiv
      have hr_tendsto : Tendsto r (𝓝[>] (0 : ℝ)) (𝓝 t) := by
        have hcont : Continuous r :=
          (continuous_xNorm X).comp
            (continuous_const.add (continuous_id.smul continuous_const))
        have h0 : r 0 = t := by simp [r, hy']
        exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by rw [h0])
      have hL_tendsto : Tendsto (fun ε ↦ (t / r ε) * ⟪g, v⟫) (𝓝[>] (0 : ℝ)) (𝓝 ⟪g, v⟫) := by
        have h1 : Tendsto (fun ε ↦ t / r ε) (𝓝[>] (0 : ℝ)) (𝓝 (t / t)) :=
          tendsto_const_nhds.div hr_tendsto ht.ne'
        rw [div_self ht.ne'] at h1
        simpa using h1.mul tendsto_const_nhds
      have hR_tendsto :
          Tendsto (fun ε ↦ ε * (xNorm X v ^ 2 / (r ε * (r ε + t))) * ⟪g, y - x⟫)
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hden : Tendsto (fun ε ↦ r ε * (r ε + t)) (𝓝[>] (0 : ℝ)) (𝓝 (t * (t + t))) :=
          hr_tendsto.mul (hr_tendsto.add tendsto_const_nhds)
        have hden_ne : t * (t + t) ≠ 0 := by positivity
        have hfrac : Tendsto (fun ε ↦ xNorm X v ^ 2 / (r ε * (r ε + t)))
            (𝓝[>] (0 : ℝ)) (𝓝 (xNorm X v ^ 2 / (t * (t + t)))) :=
          tendsto_const_nhds.div hden hden_ne
        have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        simpa using (hid.mul hfrac).mul tendsto_const_nhds
      exact le_of_tendsto_of_tendsto hL_tendsto hR_tendsto
        (eventually_nhdsWithin_of_forall fun ε hε ↦ hquot ε hε)
    have horth_eq : ∀ v : EuclideanSpace ℝ (Fin d), ⟪w, v⟫ = 0 → ⟪g, v⟫ = 0 := by
      intro v hv
      have h1 := horth v hv
      have h2 := horth (-v) (by rw [inner_neg_right, hv, neg_zero])
      rw [inner_neg_right] at h2
      linarith
    let c : ℝ := ⟪w, g⟫ / ‖w‖ ^ 2
    let v : EuclideanSpace ℝ (Fin d) := g - c • w
    have hw_sq_pos : 0 < ‖w‖ ^ 2 := by positivity
    have hwv : ⟪w, v⟫ = 0 := by
      dsimp [v, c]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hw_sq_pos.ne', sub_self]
    have hgv : ⟪g, v⟫ = 0 := horth_eq v hwv
    have hvv : ⟪v, v⟫ = 0 := by
      calc
        ⟪v, v⟫ = ⟪g - c • w, v⟫ := rfl
        _ = ⟪g, v⟫ - c * ⟪w, v⟫ := by rw [inner_sub_left, real_inner_smul_left]
        _ = 0 := by rw [hgv, hwv, mul_zero, sub_zero]
    have hv0 : v = 0 := inner_self_eq_zero.mp hvv
    have hgc : g = c • w := sub_eq_zero.mp hv0
    have hc : 0 ≤ c := by
      have hx_mem : x ∈ xBall X x t := self_mem_xBall X x ht.le
      have hle := hcone x hx_mem
      rw [hgc, real_inner_smul_left, ← neg_sub y x, inner_neg_right, hwy] at hle
      nlinarith [sq_pos_of_pos ht]
    exact ⟨c, hc, hgc⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨hy_mem, fun z hz ↦ ?_⟩
    rw [mem_xBall_iff] at hz
    rw [real_inner_smul_left, ← xInner_def]
    have hzy : z - y = (z - x) - (y - x) := by abel
    rw [hzy, xInner_sub_right, ← xNorm_sq hX, hy']
    have hcs : xInner X (y - x) (z - x) ≤ t * t := by
      calc
        xInner X (y - x) (z - x) ≤ xNorm X (y - x) * xNorm X (z - x) :=
          xInner_le_xNorm_mul_xNorm hX _ _
        _ = t * xNorm X (z - x) := by rw [hy']
        _ ≤ t * t := mul_le_mul_of_nonneg_left hz ht.le
    nlinarith

/-- Specialization of `normalCone_xBall_eq_of_eq` to the Euclidean ball
($\mathbf{X} = \mathbf{I}$). -/
theorem normalCone_xBall_one_eq_of_eq {x y : EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : 0 < t)
    (hy : ‖x - y‖ = t) :
    Optimization.normalCone (xBall (1 : Matrix (Fin d) (Fin d) ℝ) x t) y =
      {g | ∃ c : ℝ, 0 ≤ c ∧ g = c • (y - x)} := by
  have h := normalCone_xBall_eq_of_eq (posDef_one (d := d)) ht (by simpa using hy)
  simpa using h

end NormalConeOfBall

section FirstOrderOptimality

variable {d : ℕ}

/-- First-order optimality condition for differentiable minimization over an $\mathbf{X}$-ball:
if $u \in \arg\min_{z \in \mathcal{B}_{\mathbf{X}}(x, t)} f(z)$ and $f$ is differentiable at $u$,
then $-\nabla f(u) \in \mathcal{N}_{\mathcal{B}_{\mathbf{X}}(x, t)}(u)$. -/
theorem neg_gradient_mem_normalCone_of_isMinOn {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x u : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hu_mem : u ∈ xBall X x t) (hmin : IsMinOn f (xBall X x t) u)
    (hdiff : DifferentiableAt ℝ f u) :
    -(gradient f u) ∈ Optimization.normalCone (xBall X x t) u := by
  rw [Optimization.mem_normalCone_iff]
  refine ⟨hu_mem, fun z hz ↦ ?_⟩
  rw [inner_neg_left, neg_nonpos]
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ u + s • (z - u)
  have hγ : HasDerivAt γ (z - u) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • (z - u)) ((1 : ℝ) • (z - u)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (z - u)
    simpa [γ] using h1.const_add u
  have hfg : HasDerivAt (f ∘ γ) (⟪gradient f u, z - u⟫) 0 := by
    have hf : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient f u))
        (γ 0) := by
      simpa [γ] using hdiff.hasGradientAt.hasFDerivAt
    simpa using hf.comp_hasDerivAt 0 hγ
  have hslope := hfg.tendsto_slope_zero_right
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ s⁻¹ • ((f ∘ γ) (0 + s) - (f ∘ γ) 0) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hmem : γ s ∈ xBall X x t := by
      have hconv := convex_xBall hX x t hu_mem hz (sub_nonneg.mpr hs.2.le) hs.1.le
        (sub_add_cancel 1 s)
      have heq : (1 - s) • u + s • z = γ s := by
        dsimp [γ]
        module
      rwa [heq] at hconv
    have hfle : f (γ 0) ≤ f (γ s) := by
      simpa [γ] using hmin hmem
    rw [zero_add, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hs.1.le) (sub_nonneg.mpr hfle)
  exact ge_of_tendsto hslope hev

/-- Convenience form of `neg_gradient_mem_normalCone_of_isMinOn` for `brox` of a coerced
real-valued function. -/
theorem neg_gradient_mem_normalCone_of_mem_brox {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x u : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hu : u ∈ brox X t (fun z ↦ (f z : EReal)) x) (hdiff : DifferentiableAt ℝ f u) :
    -(gradient f u) ∈ Optimization.normalCone (xBall X x t) u := by
  rw [mem_brox_iff] at hu
  refine neg_gradient_mem_normalCone_of_isMinOn hX hu.1 (fun z hz ↦ ?_) hdiff
  exact_mod_cast hu.2 z hz

end FirstOrderOptimality

section FirstBrox

variable {d : ℕ}

/-- Nonemptiness of the broximal set for a closed (lower semicontinuous) function
at any point $x$ and radius $t \ge 0$. -/
theorem brox_nonempty {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    {f : EuclideanSpace ℝ (Fin d) → EReal}
    (hlsc : LowerSemicontinuous f) {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : 0 ≤ t) :
    (brox X t f x).Nonempty := by
  obtain ⟨u, hu_mem, hu_min⟩ :=
    (hlsc.lowerSemicontinuousOn (xBall X x t)).exists_isMinOn
      ⟨x, self_mem_xBall X x ht⟩ (isCompact_xBall hX x t)
  exact ⟨u, mem_brox_iff.mpr ⟨hu_mem, hu_min⟩⟩

/-- If the ball $\mathcal{B}_{\mathbf{X}}(x, t)$ intersects the global minimizer set
$\mathcal{X}_f$, then every broximal minimizer in $\mathrm{brox}^t_f(x)$ is globally optimal. -/
theorem brox_subset_globalMinimizers_of_inter_nonempty {X : Matrix (Fin d) (Fin d) ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hinter : (xBall X x t ∩ globalMinimizers f).Nonempty) :
    brox X t f x ⊆ globalMinimizers f := by
  obtain ⟨xStar, hxBall, hxMin⟩ := hinter
  intro u hu
  rw [mem_brox_iff] at hu
  rw [mem_globalMinimizers_iff] at hxMin ⊢
  have hle : f u ≤ f xStar := hu.2 xStar hxBall
  exact ⟨ne_top_of_le_ne_top hxMin.1 hle, fun y ↦ le_trans hle (hxMin.2 y)⟩

/-- Non-convex First Brox Theorem: for a closed (lower semicontinuous) function $f$ and
$t \ge 0$, the broximal set $\mathrm{brox}^t_f(x)$ is nonempty; moreover, if
$\mathcal{B}_{\mathbf{X}}(x, t) \cap \mathcal{X}_f \ne \emptyset$, then
$\mathrm{brox}^t_f(x)$ is a nonempty subset of $\mathcal{X}_f$. -/
theorem first_brox_nonconvex {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef)
    {f : EuclideanSpace ℝ (Fin d) → EReal} (hlsc : LowerSemicontinuous f)
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : 0 ≤ t) :
    (brox X t f x).Nonempty ∧
      ((xBall X x t ∩ globalMinimizers f).Nonempty → brox X t f x ⊆ globalMinimizers f) :=
  ⟨brox_nonempty hX hlsc ht, brox_subset_globalMinimizers_of_inter_nonempty⟩

end FirstBrox

end Papers.arxiv_2604_13483
