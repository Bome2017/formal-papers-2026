module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqian Li, Enrique Zuazua, "Hamiltonian
   Interface Dynamics for Reduced-Order Optimization of Incompressible Mixing",
   arXiv:2605.04688, https://arxiv.org/abs/2605.04688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04688.DiscreteAdjoint

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polyline Quadrature Repair, Ball Projection, and Projected PR-CG Optimization

Section 4.2 quadrature counterexample for the unscaled polyline length (`eq:polyline_length`)
together with the step-scaled repair and sharp $O(1/N_p)$ quadrature error bound, closed-ball
projection (`eq:projection`) with variational and non-expansiveness properties, Polak–Ribière
conjugate-gradient descent directions, and projected Armijo line-search existence and boundary
analysis (`alg:optimize`).

## Main declarations

* `Papers.arxiv_2605_04688.straightSegment`,
  `Papers.arxiv_2605_04688.straightSegment_isW2InfCurve`,
  `Papers.arxiv_2605_04688.polylineLength_unscaled_diverges_on_segment`,
  `Papers.arxiv_2605_04688.not_polylineLength_quadrature_bound`: counterexample showing that
  the unscaled polyline sum $\sum_{j=1}^{N_p-1} \ell_\varepsilon(X^{j+1}-X^j)$ diverges as
  $N_p \to \infty$ at fixed $\varepsilon > 0$ even on a straight unit segment.
* `Papers.arxiv_2605_04688.scaledPolylineLength`,
  `Papers.arxiv_2605_04688.scaledPolylineLength_eq_polylineLength_div`,
  `Papers.arxiv_2605_04688.abs_scaledPolylineLength_sub_integral_le`,
  `Papers.arxiv_2605_04688.abs_scaledPolylineLength_sub_integral_deriv_le`,
  `Papers.arxiv_2605_04688.abs_scaledPolylineLength_sub_integral_of_isW2InfCurve`,
  `Papers.arxiv_2605_04688.hasFDerivAt_scaledDiscreteCost_midpointTrajectory`: repaired
  step-scaled polyline length, sharp $O(1/N_p)$ quadrature bound, and exact discrete gradient.
* `Papers.arxiv_2605_04688.ballProjection`, `Papers.arxiv_2605_04688.norm_ballProjection_le`,
  `Papers.arxiv_2605_04688.ballProjection_eq_self`,
  `Papers.arxiv_2605_04688.inner_sub_ballProjection_nonpos`,
  `Papers.arxiv_2605_04688.norm_sub_ballProjection_le`,
  `Papers.arxiv_2605_04688.norm_ballProjection_sub_le`: closed-form Euclidean/Hilbert ball
  projection (`eq:projection`) and its metric-projection properties.
* `Papers.arxiv_2605_04688.prBeta`, `Papers.arxiv_2605_04688.prSearchDir`,
  `Papers.arxiv_2605_04688.inner_prSearchDir_neg`,
  `Papers.arxiv_2605_04688.exists_projected_armijo_step`,
  `Papers.arxiv_2605_04688.exists_projected_armijo_backtracking`,
  `Papers.arxiv_2605_04688.exists_projected_armijo_step_prSearchDir`,
  `Papers.arxiv_2605_04688.not_projected_armijo_step_on_boundary`,
  `Papers.arxiv_2605_04688.not_projected_armijo_step_nonstationary_boundary`,
  `Papers.arxiv_2605_04688.projectedTangentDir`,
  `Papers.arxiv_2605_04688.exists_projected_armijo_step_of_inner_nonpos`,
  `Papers.arxiv_2605_04688.exists_bertsekas_projected_armijo_step`,
  `Papers.arxiv_2605_04688.exists_bertsekas_projected_armijo_backtracking`: Polak–Ribière
  search direction, boundary counterexamples for the unmodified Armijo test, and sharp Bertsekas
  projected Armijo line-search existence across all $\|u\| \le R$.

## Source correspondence

* `arXiv:2605.04688`, `main.tex`:
  - Section 4.2 (`eq:polyline_length` and quadrature display, lines 666–681):
    `polylineLength_unscaled_diverges_on_segment`, `not_polylineLength_quadrature_bound`,
    `scaledPolylineLength`, `abs_scaledPolylineLength_sub_integral_deriv_le`.
  - Section 4.4 (`eq:projection`, Algorithm `alg:optimize`, lines 765–803): `ballProjection`,
    `norm_ballProjection_sub_le`, `prBeta`, `prSearchDir`, `inner_prSearchDir_neg`,
    `exists_projected_armijo_step`, `exists_projected_armijo_backtracking`,
    `not_projected_armijo_step_on_boundary`, `exists_bertsekas_projected_armijo_step`.

## Formalization Notes

* Section 4.2 (`arXiv:2605.04688`, lines 666–680): the displayed quadrature estimate and
  convergence claim for the unscaled polyline length $\mathcal{L}_{h,\varepsilon}(X_M) =
  \sum_{j=1}^{N_p-1} \ell_\varepsilon(X_M^{j+1} - X_M^j)$ with fixed $\varepsilon > 0$ fails on
  the straight segment $\gamma(s) = (s, 0)$ (`not_polylineLength_quadrature_bound`). Replacing
  $\varepsilon$ by $\varepsilon / (N_p - 1)$ (`scaledPolylineLength`) restores the sharp
  $O(1/N_p)$ quadrature error bound (`abs_scaledPolylineLength_sub_integral_deriv_le`) while
  preserving exact discrete adjoint differentiation
  (`hasFDerivAt_scaledDiscreteCost_midpointTrajectory`).
* Section 4.4 (`alg:optimize`, Step (1), lines 784–788): testing the projected trial point
  against the unprojected directional derivative $c_1 \eta \langle g, d \rangle$ can fail for all
  $\eta > 0$ at active boundary points $\|u\| = R$ with $\langle u, d \rangle > 0$
  (`not_projected_armijo_step_on_boundary`, `not_projected_armijo_step_nonstationary_boundary`).
  The unmodified Armijo inequality holds whenever $\|u\| < R$ or $\langle u, d \rangle \le 0$
  (`exists_projected_armijo_step`, `exists_projected_armijo_step_of_inner_nonpos`), while the
  Bertsekas projected test against $\langle g, \Pi_{B_R}(u + \eta d) - u \rangle$ holds on the
  entire closed ball $\|u\| \le R$ whenever
  $\langle g, \mathrm{projectedTangentDir}\;R\;u\;d\rangle < 0$
  (`exists_bertsekas_projected_armijo_step`, `exists_bertsekas_projected_armijo_backtracking`).
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2605_04688

/-! ### Section 4.2 polyline quadrature discrepancy and step-scaled repair -/

section PolylineQuadrature

/-- The unit horizontal line segment $\gamma(s) = (s, 0)$ in $\mathbb{R}^2$. -/
@[nolint defsWithUnderscore]
noncomputable def straightSegment (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  s • EuclideanSpace.single 0 1

/-- Definitional unfolding of `straightSegment`. -/
lemma straightSegment_def (s : ℝ) :
    straightSegment s = s • EuclideanSpace.single 0 1 := by
  rw [straightSegment]

/-- Exact derivative of `straightSegment`. -/
theorem hasDerivAt_straightSegment (s : ℝ) :
    HasDerivAt straightSegment (EuclideanSpace.single 0 1) s := by
  rw [show straightSegment = fun y ↦ y • EuclideanSpace.single 0 1 from funext straightSegment_def]
  simpa using (hasDerivAt_id s).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

/-- Pointwise derivative `deriv straightSegment s = e₀`. -/
@[simp]
theorem deriv_straightSegment (s : ℝ) :
    deriv straightSegment s = EuclideanSpace.single 0 1 :=
  (hasDerivAt_straightSegment s).deriv

/-- `straightSegment` is a $W^{2,\infty}([0, 1]; \overline{B(0, 2)})$ curve in the bounded $C^2$
domain $B(0, 2)$. -/
theorem straightSegment_isW2InfCurve :
    IsW2InfCurve (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2) straightSegment := by
  rw [isW2InfCurve_def]
  refine ⟨fun s hs ↦ subset_closure ?_,
    fun _ ↦ EuclideanSpace.single 0 1, fun _ ↦ 0, 0, le_rfl,
    fun s _ ↦ (hasDerivAt_straightSegment s).hasDerivWithinAt,
    aestronglyMeasurable_const, Eventually.of_forall fun _ ↦ by simp,
    fun s _ ↦ by simp⟩
  rw [Metric.mem_ball, dist_zero_right, straightSegment_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hs.1, PiLp.norm_single, norm_one, mul_one]
  linarith [hs.2]

/-- The $L^\infty([0, 1])$ norm of the second derivative of `straightSegment` vanishes. -/
theorem curveSecondDerivNorm_straightSegment :
    curveSecondDerivNorm straightSegment = 0 := by
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hcd : ∀ s ∈ Icc (0 : ℝ) 1, curveDeriv straightSegment s = EuclideanSpace.single 0 1 :=
    fun s hs ↦ by
      rw [curveDeriv_def]
      exact ((hasDerivAt_straightSegment s).hasDerivWithinAt).derivWithin (huniq s hs)
  have hae : deriv (curveDeriv straightSegment) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    have hne01 : ∀ᵐ s : ℝ ∂volume, s ≠ 0 ∧ s ≠ 1 :=
      (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
    filter_upwards [hne01] with s ⟨hs0, hs1⟩ hs
    have hmem : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hs.1 hs0.symm, lt_of_le_of_ne hs.2 hs1⟩
    have hev : curveDeriv straightSegment =ᶠ[𝓝 s] fun _ ↦ EuclideanSpace.single 0 1 :=
      Filter.eventually_of_mem (Icc_mem_nhds hmem.1 hmem.2) hcd
    rw [Pi.zero_apply, hev.deriv_eq, deriv_const]
  rw [curveSecondDerivNorm_def, eLpNorm_congr_ae hae, eLpNorm_zero, ENNReal.toReal_zero]

/-- Continuous regularized length of `straightSegment` equals $\sqrt{1 + \varepsilon^2}$. -/
theorem integral_regNorm_deriv_straightSegment (ε : ℝ) :
    ∫ s in (0 : ℝ)..1, regNorm ε (deriv straightSegment s) = Real.sqrt (1 + ε ^ 2) := by
  simp [regNorm_def, PiLp.norm_single]

/-- Exact value of the unscaled polyline length `polylineLength` on uniformly spaced markers along
`straightSegment`. -/
theorem polylineLength_straightSegment_eq {m : ℕ} (hm : 1 ≤ m) (ε : ℝ) :
    polylineLength ε (fun j : Fin (m + 1) ↦ straightSegment ((j : ℝ) / m)) =
      (m : ℝ) * Real.sqrt ((1 / (m : ℝ)) ^ 2 + ε ^ 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  rw [polylineLength_def]
  have hterm : ∀ j : Fin m,
      regNorm ε (straightSegment (((j.succ : Fin (m + 1)) : ℝ) / m) -
        straightSegment (((j.castSucc : Fin (m + 1)) : ℝ) / m)) =
      Real.sqrt ((1 / (m : ℝ)) ^ 2 + ε ^ 2) := fun j ↦ by
    have hsub : straightSegment (((j.succ : Fin (m + 1)) : ℝ) / m) -
        straightSegment (((j.castSucc : Fin (m + 1)) : ℝ) / m) =
        (1 / (m : ℝ)) • EuclideanSpace.single 0 1 := by
      simp only [straightSegment_def, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one,
        ← sub_smul]
      congr 1
      field_simp [hm_pos.ne']
      ring
    rw [hsub, regNorm_def, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      PiLp.norm_single, norm_one, mul_one]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Lower bound $m \varepsilon \le \mathcal{L}_{h,\varepsilon}(X)$ on the straight unit segment. -/
theorem le_polylineLength_straightSegment {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 ≤ ε) :
    (m : ℝ) * ε ≤ polylineLength ε (fun j : Fin (m + 1) ↦ straightSegment ((j : ℝ) / m)) := by
  rw [polylineLength_straightSegment_eq hm ε]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
  calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε).symm
    _ ≤ Real.sqrt ((1 / (m : ℝ)) ^ 2 + ε ^ 2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- Counterexample witness (Section 4.2): at fixed $\varepsilon > 0$, the unscaled polyline length
`polylineLength` diverges linearly in $m = N_p - 1$ on `straightSegment`, violating convergence
to $\int_0^1 \ell_\varepsilon(\gamma'(s))\,ds$. -/
theorem polylineLength_unscaled_diverges_on_segment {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧
      B < |polylineLength ε (fun j : Fin (m + 1) ↦ straightSegment ((j : ℝ) / m)) -
        ∫ s in (0 : ℝ)..1, regNorm ε (deriv straightSegment s)| := by
  set T : ℝ := max B 0 + Real.sqrt (1 + ε ^ 2) + 1
  set m : ℕ := max 1 (Nat.ceil (T / ε))
  have hm1 : 1 ≤ m := le_max_left 1 _
  refine ⟨m, hm1, ?_⟩
  have hm_ge : T / ε ≤ (m : ℝ) :=
    (Nat.le_ceil (T / ε)).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hmε : T ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp hm_ge
  have hlen := le_polylineLength_straightSegment hm1 hε.le
  rw [integral_regNorm_deriv_straightSegment]
  have hdiff : B < polylineLength ε (fun j : Fin (m + 1) ↦ straightSegment ((j : ℝ) / m)) -
      Real.sqrt (1 + ε ^ 2) := by
    have hB : B ≤ max B 0 := le_max_left B 0
    linarith
  exact lt_of_lt_of_le hdiff (le_abs_self _)

/-- Counterexample refuting the displayed Section 4.2 quadrature bound for the unscaled polyline
length `polylineLength` on the $W^{2,\infty}$ curve `straightSegment` (whose second derivative
vanishes identically). -/
theorem not_polylineLength_quadrature_bound {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧
      (C / ((m + 1 : ℕ) : ℝ)) * curveSecondDerivNorm straightSegment <
        |polylineLength ε (fun j : Fin (m + 1) ↦ straightSegment ((j : ℝ) / m)) -
          ∫ s in (0 : ℝ)..1, regNorm ε (deriv straightSegment s)| := by
  obtain ⟨m, hm, hgt⟩ := polylineLength_unscaled_diverges_on_segment hε 0
  refine ⟨m, hm, ?_⟩
  rw [curveSecondDerivNorm_straightSegment, mul_zero]
  exact hgt

/-- Repaired step-scaled polyline length
$\widetilde{\mathcal{L}}_{h,\varepsilon}(X) = \frac{1}{m} \sum_{j=0}^{m-1}
\ell_\varepsilon(m (X^{j+1} - X^j))$, corresponding to scaling $\varepsilon \mapsto \varepsilon / m$
in `polylineLength`. -/
@[nolint defsWithUnderscore]
noncomputable def scaledPolylineLength {m : ℕ} (ε : ℝ)
    (X : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j : Fin m, (1 / (m : ℝ)) * regNorm ε ((m : ℝ) • (X j.succ - X j.castSucc))

/-- Definitional unfolding of `scaledPolylineLength`. -/
lemma scaledPolylineLength_def {m : ℕ} (ε : ℝ)
    (X : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) :
    scaledPolylineLength ε X =
      ∑ j : Fin m, (1 / (m : ℝ)) * regNorm ε ((m : ℝ) • (X j.succ - X j.castSucc)) := by
  rw [scaledPolylineLength]

/-- Step-scaling equivalence: for $m \ge 1$,
`scaledPolylineLength ε X = polylineLength (ε / m) X`. -/
theorem scaledPolylineLength_eq_polylineLength_div {m : ℕ} (hm : 1 ≤ m) (ε : ℝ)
    (X : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) :
    scaledPolylineLength ε X = polylineLength (ε / m) X := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  rw [scaledPolylineLength_def, polylineLength_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [regNorm_def, regNorm_def, norm_smul, Real.norm_eq_abs, abs_of_pos hm_pos]
  have h1 : (1 / (m : ℝ)) = Real.sqrt ((1 / (m : ℝ)) ^ 2) :=
    (Real.sqrt_sq (by positivity)).symm
  rw [h1, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  field_simp [hm_pos.ne']

private lemma integral_split_uniform {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    ∫ s in (0 : ℝ)..1, g s =
      ∑ j : Fin m, ∫ s in ((j : ℝ) / m)..(((j.val + 1 : ℕ) : ℝ) / m), g s := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have haux : ∀ k (hk : k ≤ m),
      ∫ s in (0 : ℝ)..((k : ℝ) / m), g s =
        ∑ j : Fin k, ∫ s in ((j : ℝ) / m)..(((j.val + 1 : ℕ) : ℝ) / m), g s := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih (by omega)]
      have hsub1 : uIcc (0 : ℝ) ((r : ℝ) / m) ⊆ Icc 0 1 := by
        rw [uIcc_of_le (by positivity)]
        exact Icc_subset_Icc_right
          ((div_le_one hm_pos).mpr (by exact_mod_cast Nat.le_of_succ_le hr))
      have hsub2 : uIcc ((r : ℝ) / m) (((r + 1 : ℕ) : ℝ) / m) ⊆ Icc 0 1 := by
        have hle : (r : ℝ) / m ≤ ((r + 1 : ℕ) : ℝ) / m :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ r) hm_pos.le
        rw [uIcc_of_le hle]
        exact Icc_subset_Icc (by positivity) ((div_le_one hm_pos).mpr (by exact_mod_cast hr))
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((hg.mono hsub1).intervalIntegrable) ((hg.mono hsub2).intervalIntegrable)).symm
  have h1 := haux m le_rfl
  rwa [div_self hm_pos.ne'] at h1

/-- Sharp quadrature error bound for `scaledPolylineLength`: if $\gamma$ has derivative $\gamma'$
on $[0, 1]$ with $\gamma'$ $M_2$-Lipschitz on $[0, 1]$, then for every $m \ge 1$ and
$\varepsilon > 0$,
$\left|\widetilde{\mathcal{L}}_{h,\varepsilon}(X) - \int_0^1 \ell_\varepsilon(\gamma'(s))\,ds\right|
\le \frac{1}{m} M_2$. -/
theorem abs_scaledPolylineLength_sub_integral_le {m : ℕ} (hm : 1 ≤ m) {ε M₂ : ℝ}
    (hε : 0 < ε) (hM₂ : 0 ≤ M₂)
    {γ γ' : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (γ' s) (Icc 0 1) s)
    (hlip : ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1, ‖γ' s₁ - γ' s₂‖ ≤ M₂ * |s₁ - s₂|) :
    |scaledPolylineLength ε (fun j : Fin (m + 1) ↦ γ ((j : ℝ) / m)) -
      ∫ s in (0 : ℝ)..1, regNorm ε (γ' s)| ≤ (1 / (m : ℝ)) * M₂ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hγ'_cont : ContinuousOn γ' (Icc (0 : ℝ) 1) :=
    (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal M₂) fun s₁ hs₁ s₂ hs₂ ↦ by
      rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hM₂]
      exact hlip s₁ hs₁ s₂ hs₂).continuousOn
  have hreg_cont : ContinuousOn (fun s ↦ regNorm ε (γ' s)) (Icc (0 : ℝ) 1) :=
    (contDiff_regNorm hε).continuous.comp_continuousOn hγ'_cont
  rw [scaledPolylineLength_def, integral_split_uniform hm hreg_cont, ← Finset.sum_sub_distrib]
  have hcell : ∀ j : Fin m,
      |(1 / (m : ℝ)) * regNorm ε ((m : ℝ) •
          (γ (((j.succ : Fin (m + 1)) : ℝ) / m) - γ (((j.castSucc : Fin (m + 1)) : ℝ) / m))) -
        ∫ s in ((j : ℝ) / m)..(((j.val + 1 : ℕ) : ℝ) / m), regNorm ε (γ' s)| ≤
      M₂ / (m : ℝ) ^ 2 := by
    intro j
    set a : ℝ := (j : ℝ) / m
    set b : ℝ := ((j.val + 1 : ℕ) : ℝ) / m
    have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j.val) hm_pos.le
    have hba : b - a = 1 / (m : ℝ) := by
      simp only [a, b, Nat.cast_add, Nat.cast_one]
      field_simp [hm_pos.ne']
      ring
    have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc (by positivity) ((div_le_one hm_pos).mpr (by exact_mod_cast j.isLt))
    have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
    have hγ'_int : IntervalIntegrable γ' volume a b :=
      (hγ'_cont.mono (huIcc.symm ▸ hsub)).intervalIntegrable
    have hftc : ∫ t in a..b, γ' t = γ b - γ a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
        (fun s hs ↦ (hderiv s (hsub hs)).continuousWithinAt.mono hsub)
        (fun s hs ↦ (hderiv s (hsub ⟨hs.1.le, hs.2.le⟩)).hasDerivAt
          (Icc_mem_nhds (lt_of_le_of_lt (by positivity) hs.1)
            (lt_of_lt_of_le hs.2 ((div_le_one hm_pos).mpr (by exact_mod_cast j.isLt)))))
        hγ'_int
    set d : EuclideanSpace ℝ (Fin 2) := (m : ℝ) • (γ b - γ a)
    have hd_eq : (m : ℝ) • (γ (((j.succ : Fin (m + 1)) : ℝ) / m) -
        γ (((j.castSucc : Fin (m + 1)) : ℝ) / m)) = d := by
      simp [d, a, b, Fin.val_succ, Fin.val_castSucc]
    rw [hd_eq]
    have hconst : (1 / (m : ℝ)) * regNorm ε d = ∫ _ in a..b, regNorm ε d := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hba]
    have hreg_int : IntervalIntegrable (fun s ↦ regNorm ε (γ' s)) volume a b :=
      (hreg_cont.mono (huIcc.symm ▸ hsub)).intervalIntegrable
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hreg_int,
      ← Real.norm_eq_abs]
    have hpt : ∀ s ∈ Ioc a b, ‖regNorm ε d - regNorm ε (γ' s)‖ ≤ M₂ / (m : ℝ) := by
      intro s hs
      have hs_icc : s ∈ Icc (0 : ℝ) 1 := hsub ⟨hs.1.le, hs.2⟩
      rw [Real.norm_eq_abs]
      refine (abs_regNorm_sub_le hε d (γ' s)).trans ?_
      have hd_sub : d - γ' s = (m : ℝ) • ∫ t in a..b, (γ' t - γ' s) := by
        rw [intervalIntegral.integral_sub hγ'_int intervalIntegrable_const,
          intervalIntegral.integral_const, hftc, hba, smul_sub, smul_smul,
          mul_one_div_cancel hm_pos.ne', one_smul]
      rw [hd_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hm_pos]
      have hinner : ‖∫ t in a..b, (γ' t - γ' s)‖ ≤ (1 / (m : ℝ)) * (M₂ / (m : ℝ)) := by
        refine (intervalIntegral.norm_integral_le_of_norm_le hab ?_
          (intervalIntegrable_const (c := M₂ / (m : ℝ)))).trans_eq ?_
        · refine Eventually.of_forall fun t ht ↦ ?_
          have ht_icc : t ∈ Icc (0 : ℝ) 1 := hsub ⟨ht.1.le, ht.2⟩
          have hdist : |t - s| ≤ 1 / (m : ℝ) := by
            rw [abs_le]
            constructor <;> linarith [ht.1, ht.2, hs.1, hs.2, hba]
          calc ‖γ' t - γ' s‖
            _ ≤ M₂ * |t - s| := hlip t ht_icc s hs_icc
            _ ≤ M₂ * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left hdist hM₂
            _ = M₂ / (m : ℝ) := by ring
        · rw [intervalIntegral.integral_const, smul_eq_mul, hba]
      calc (m : ℝ) * ‖∫ t in a..b, (γ' t - γ' s)‖
        _ ≤ (m : ℝ) * ((1 / (m : ℝ)) * (M₂ / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hinner hm_pos.le
        _ = M₂ / (m : ℝ) := by field_simp [hm_pos.ne']
    refine (intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall hpt)
      intervalIntegrable_const).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, hba]
    ring
  calc |∑ j : Fin m,
        ((1 / (m : ℝ)) * regNorm ε ((m : ℝ) •
            (γ (((j.succ : Fin (m + 1)) : ℝ) / m) - γ (((j.castSucc : Fin (m + 1)) : ℝ) / m))) -
          ∫ s in ((j : ℝ) / m)..(((j.val + 1 : ℕ) : ℝ) / m), regNorm ε (γ' s))|
    _ ≤ ∑ j : Fin m,
        |(1 / (m : ℝ)) * regNorm ε ((m : ℝ) •
            (γ (((j.succ : Fin (m + 1)) : ℝ) / m) - γ (((j.castSucc : Fin (m + 1)) : ℝ) / m))) -
          ∫ s in ((j : ℝ) / m)..(((j.val + 1 : ℕ) : ℝ) / m), regNorm ε (γ' s)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin m, M₂ / (m : ℝ) ^ 2 := Finset.sum_le_sum fun j _ ↦ hcell j
    _ = (1 / (m : ℝ)) * M₂ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_pos.ne']

/-- Sharp $O(1/N_p)$ quadrature bound for `scaledPolylineLength` on $C^1$ curves with
$M_2$-Lipschitz derivative on $[0, 1]$, giving both the $\frac{1}{m} M_2$ and
$\frac{2}{N_p} M_2$ rates ($N_p = m + 1$). -/
theorem abs_scaledPolylineLength_sub_integral_deriv_le {m : ℕ} (hm : 1 ≤ m) {ε M₂ : ℝ}
    (hε : 0 < ε) (hM₂ : 0 ≤ M₂)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt γ (deriv γ s) s)
    (hlip : ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1,
      ‖deriv γ s₁ - deriv γ s₂‖ ≤ M₂ * |s₁ - s₂|) :
    |scaledPolylineLength ε (fun j : Fin (m + 1) ↦ γ ((j : ℝ) / m)) -
      ∫ s in (0 : ℝ)..1, regNorm ε (deriv γ s)| ≤ (1 / (m : ℝ)) * M₂ ∧
    |scaledPolylineLength ε (fun j : Fin (m + 1) ↦ γ ((j : ℝ) / m)) -
      ∫ s in (0 : ℝ)..1, regNorm ε (deriv γ s)| ≤ (2 / ((m + 1 : ℕ) : ℝ)) * M₂ := by
  have h1 := abs_scaledPolylineLength_sub_integral_le hm hε hM₂
    (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) hlip
  refine ⟨h1, h1.trans (mul_le_mul_of_nonneg_right ?_ hM₂)⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ hm_pos hm1_pos]
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast
  linarith

/-- Sharp $O(1/N_p)$ quadrature error bound for `scaledPolylineLength` directly on any
$W^{2,\infty}([0, 1]; \overline{\Omega})$ curve `γ` in terms of `curveSecondDerivNorm γ`
($\|\gamma''\|_{L^\infty([0, 1])}$), giving both the $\frac{1}{N_p - 1}$ and $\frac{2}{N_p}$
rates ($N_p = m + 1$). -/
theorem abs_scaledPolylineLength_sub_integral_of_isW2InfCurve
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsW2InfCurve Ω γ) {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    |scaledPolylineLength ε (fun j : Fin (m + 1) ↦ γ ((j : ℝ) / m)) -
      ∫ s in (0 : ℝ)..1, regNorm ε (curveDeriv γ s)| ≤
      (1 / (m : ℝ)) * curveSecondDerivNorm γ ∧
    |scaledPolylineLength ε (fun j : Fin (m + 1) ↦ γ ((j : ℝ) / m)) -
      ∫ s in (0 : ℝ)..1, regNorm ε (curveDeriv γ s)| ≤
      (2 / ((m + 1 : ℕ) : ℝ)) * curveSecondDerivNorm γ := by
  have h1 := abs_scaledPolylineLength_sub_integral_le hm hε (curveSecondDerivNorm_nonneg γ)
    hγ.exists_deriv_lipschitz.2.1 (fun s₁ hs₁ s₂ hs₂ ↦ norm_curveDeriv_sub_le hγ hs₁ hs₂)
  refine ⟨h1, h1.trans (mul_le_mul_of_nonneg_right ?_ (curveSecondDerivNorm_nonneg γ))⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ hm_pos hm1_pos]
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast
  linarith

/-- Exact discrete gradient formula (Remark `rem:discrete_exact`) for the step-scaled objective
with `scaledPolylineLength ε X = polylineLength (ε / m) X` ($m = N_p - 1 \ge 1$). -/
theorem hasFDerivAt_scaledDiscreteCost_midpointTrajectory {N M m : ℕ} (hm : 1 ≤ m)
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {L : Fin N → ℝ} {Δt ε : ℝ} {γ : Fin N → ℝ}
    (hε : 0 < ε) (hh : ∀ k : Fin N, ContDiff ℝ 2 (h k)) (hL0 : ∀ k : Fin N, 0 ≤ L k)
    (hLip : ∀ k : Fin N, ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖streamVelocity (h k) x - streamVelocity (h k) y‖ ≤ L k * ‖x - y‖)
    (X₀ : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) {u : Fin M → Fin N → ℝ}
    (hsmall : ∀ n : Fin M, |Δt| / 2 * (∑ k : Fin N, |u n k| * L k) < 1) :
    let X := midpointMarkerTrajectory h Δt u X₀
    let p := discreteAdjoint h Δt (ε / m) X u
    HasFDerivAt
      (fun u' ↦ -scaledPolylineLength ε (midpointMarkerTrajectory h Δt u' X₀ (Fin.last M)) +
        (Δt / 2) * ∑ n : Fin M, ∑ k : Fin N, γ k * (u' n k) ^ 2)
      (∑ n : Fin M, ∑ k : Fin N, discreteGrad h Δt γ X p u k n • controlCoordProj n k) u := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hεm : 0 < ε / m := div_pos hε hm_pos
  have hfun :
      (fun u' ↦ -scaledPolylineLength ε (midpointMarkerTrajectory h Δt u' X₀ (Fin.last M)) +
          (Δt / 2) * ∑ n : Fin M, ∑ k : Fin N, γ k * (u' n k) ^ 2) =
        fun u' ↦ discreteCost Δt (ε / m) γ
          (midpointMarkerTrajectory h Δt u' X₀ (Fin.last M)) u' := by
    ext u'
    rw [discreteCost_def, scaledPolylineLength_eq_polylineLength_div hm]
  rw [hfun]
  exact hasFDerivAt_discreteCost_midpointTrajectory hεm hh hL0 hLip X₀ hsmall

end PolylineQuadrature

/-! ### Closed-ball projection (`eq:projection`) -/

section BallProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Closed-form projection onto the closed ball of radius $R$ (`eq:projection`):
$\Pi_{B_R}(u) = \min(1, R / \|u\|) \cdot u$. -/
@[nolint defsWithUnderscore]
noncomputable def ballProjection (R : ℝ) (u : H) : H :=
  min 1 (R / ‖u‖) • u

/-- Definitional unfolding of `ballProjection`. -/
lemma ballProjection_def (R : ℝ) (u : H) :
    ballProjection R u = min 1 (R / ‖u‖) • u := by
  rw [ballProjection]

/-- Points inside the closed ball of radius $R$ are fixed by `ballProjection`. -/
theorem ballProjection_eq_self {R : ℝ} {u : H} (hu : ‖u‖ ≤ R) :
    ballProjection R u = u := by
  rw [ballProjection_def]
  by_cases hu0 : u = 0
  · simp [hu0]
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hge : 1 ≤ R / ‖u‖ := (one_le_div hpos).mpr hu
    rw [min_eq_left hge, one_smul]

/-- The image of `ballProjection R` lies in the closed ball of radius $R$ whenever $R \ge 0$. -/
theorem norm_ballProjection_le {R : ℝ} (hR : 0 ≤ R) (u : H) :
    ‖ballProjection R u‖ ≤ R := by
  by_cases hu : ‖u‖ ≤ R
  · rw [ballProjection_eq_self hu]; exact hu
  · push Not at hu
    have hpos : 0 < ‖u‖ := lt_of_le_of_lt hR hu
    have hlt : R / ‖u‖ ≤ 1 := (div_le_one hpos).mpr hu.le
    rw [ballProjection_def, min_eq_right hlt, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hR hpos.le), div_mul_cancel₀ _ hpos.ne']

/-- Variational inequality characterizing the Hilbert-space ball projection:
$\langle u - \Pi_{B_R}(u), w - \Pi_{B_R}(u) \rangle \le 0$ for all $\|w\| \le R$. -/
theorem inner_sub_ballProjection_nonpos {R : ℝ} (hR : 0 ≤ R) (u : H) {w : H} (hw : ‖w‖ ≤ R) :
    ⟪u - ballProjection R u, w - ballProjection R u⟫_ℝ ≤ 0 := by
  by_cases hu : ‖u‖ ≤ R
  · rw [ballProjection_eq_self hu, sub_self, inner_zero_left]
  · push Not at hu
    have hpos : 0 < ‖u‖ := lt_of_le_of_lt hR hu
    set α : ℝ := R / ‖u‖
    have hα_lt : α < 1 := (div_lt_one hpos).mpr hu
    have hproj : ballProjection R u = α • u := by
      rw [ballProjection_def, min_eq_right hα_lt.le]
    rw [hproj, show u - α • u = (1 - α) • u by rw [sub_smul, one_smul],
      inner_smul_left, RCLike.conj_to_real, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    have h1α : 0 < 1 - α := sub_pos.mpr hα_lt
    have hαu : α * ‖u‖ ^ 2 = R * ‖u‖ := by
      simp only [α]; field_simp [hpos.ne']
    have hcs : ⟪u, w⟫_ℝ ≤ R * ‖u‖ := by
      calc ⟪u, w⟫_ℝ ≤ ‖u‖ * ‖w‖ := real_inner_le_norm u w
        _ ≤ ‖u‖ * R := mul_le_mul_of_nonneg_left hw (norm_nonneg u)
        _ = R * ‖u‖ := mul_comm _ _
    exact mul_nonpos_of_nonneg_of_nonpos h1α.le (by linarith)

/-- Best-approximation property of `ballProjection`: $\Pi_{B_R}(u)$ minimizes $\|u - w\|$ over
$\|w\| \le R$. -/
theorem norm_sub_ballProjection_le {R : ℝ} (hR : 0 ≤ R) (u : H) {w : H} (hw : ‖w‖ ≤ R) :
    ‖u - ballProjection R u‖ ≤ ‖u - w‖ := by
  set p := ballProjection R u
  have hvar := inner_sub_ballProjection_nonpos hR u hw
  have hsplit : u - w = (u - p) + (p - w) := by abel
  have hsq : ‖u - w‖ ^ 2 = ‖u - p‖ ^ 2 + 2 * ⟪u - p, p - w⟫_ℝ + ‖p - w‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real]
  have hge : 0 ≤ ⟪u - p, p - w⟫_ℝ := by
    have : ⟪u - p, p - w⟫_ℝ = -⟪u - p, w - p⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  have hsq_le : ‖u - p‖ ^ 2 ≤ ‖u - w‖ ^ 2 := by nlinarith [sq_nonneg ‖p - w‖]
  nlinarith [norm_nonneg (u - p), norm_nonneg (u - w)]

/-- Firm non-expansiveness of `ballProjection`:
$\|\Pi_{B_R}(u) - \Pi_{B_R}(v)\|^2 \le \langle u - v, \Pi_{B_R}(u) - \Pi_{B_R}(v) \rangle$. -/
theorem norm_ballProjection_sub_sq_le_inner {R : ℝ} (hR : 0 ≤ R) (u v : H) :
    ‖ballProjection R u - ballProjection R v‖ ^ 2 ≤
      ⟪u - v, ballProjection R u - ballProjection R v⟫_ℝ := by
  set pu := ballProjection R u
  set pv := ballProjection R v
  have h1 := inner_sub_ballProjection_nonpos hR u (norm_ballProjection_le hR v)
  have h2 := inner_sub_ballProjection_nonpos hR v (norm_ballProjection_le hR u)
  have hsum : ⟪u - pu, pv - pu⟫_ℝ + ⟪v - pv, pu - pv⟫_ℝ ≤ 0 := add_nonpos h1 h2
  have hident : ⟪u - pu, pv - pu⟫_ℝ + ⟪v - pv, pu - pv⟫_ℝ =
      ‖pu - pv‖ ^ 2 - ⟪u - v, pu - pv⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, show pv - pu = -(pu - pv) by abel, inner_neg_right,
      inner_sub_left, inner_sub_left, inner_sub_left, inner_sub_left]
    ring
  linarith

/-- Global non-expansiveness ($1$-Lipschitzness) of `ballProjection`:
$\|\Pi_{B_R}(u) - \Pi_{B_R}(v)\| \le \|u - v\|$. -/
theorem norm_ballProjection_sub_le {R : ℝ} (hR : 0 ≤ R) (u v : H) :
    ‖ballProjection R u - ballProjection R v‖ ≤ ‖u - v‖ := by
  have hfirm := norm_ballProjection_sub_sq_le_inner hR u v
  have hcs := real_inner_le_norm (u - v) (ballProjection R u - ballProjection R v)
  have hsq : ‖ballProjection R u - ballProjection R v‖ ^ 2 ≤
      ‖u - v‖ * ‖ballProjection R u - ballProjection R v‖ := hfirm.trans hcs
  by_cases h0 : ‖ballProjection R u - ballProjection R v‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖ballProjection R u - ballProjection R v‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

end BallProjection

/-! ### Polak–Ribière conjugate gradient and projected Armijo line search (`alg:optimize`) -/

section PolakRibiereCG

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Clamped Polak–Ribière conjugate-gradient parameter (`alg:optimize`, Step 5(ii)):
$\beta^{(\ell)} = \max(0, \langle g_{\text{curr}}, g_{\text{curr}} - g_{\text{prev}} \rangle /
\|g_{\text{prev}}\|^2)$. -/
@[nolint defsWithUnderscore]
noncomputable def prBeta (g_prev g_curr : H) : ℝ :=
  max 0 (⟪g_curr, g_curr - g_prev⟫_ℝ / ‖g_prev‖ ^ 2)

/-- Definitional unfolding of `prBeta`. -/
lemma prBeta_def (g_prev g_curr : H) :
    prBeta g_prev g_curr = max 0 (⟪g_curr, g_curr - g_prev⟫_ℝ / ‖g_prev‖ ^ 2) := by
  rw [prBeta]

/-- Nonnegativity of `prBeta`. -/
lemma prBeta_nonneg (g_prev g_curr : H) : 0 ≤ prBeta g_prev g_curr := by
  rw [prBeta_def]
  exact le_max_left _ _

/-- At $g_{\text{prev}} = 0$, the clamped Polak–Ribière parameter vanishes. -/
@[simp]
lemma prBeta_zero_left (g_curr : H) : prBeta 0 g_curr = 0 := by
  simp [prBeta_def]

/-- Polak–Ribière search direction with automatic steepest-descent reset (`alg:optimize`,
Steps 5(iii)–(iv)): sets $d = -g_{\text{curr}} + \beta d_{\text{prev}}$ and resets to
$-g_{\text{curr}}$ whenever $\langle g_{\text{curr}}, d \rangle \ge 0$. -/
@[nolint defsWithUnderscore]
noncomputable def prSearchDir (g_prev g_curr d_prev : H) : H :=
  let d := -g_curr + prBeta g_prev g_curr • d_prev
  if 0 ≤ ⟪g_curr, d⟫_ℝ then -g_curr else d

/-- Definitional unfolding of `prSearchDir`. -/
lemma prSearchDir_def (g_prev g_curr d_prev : H) :
    prSearchDir g_prev g_curr d_prev =
      let d := -g_curr + prBeta g_prev g_curr • d_prev
      if 0 ≤ ⟪g_curr, d⟫_ℝ then -g_curr else d := by
  rw [prSearchDir]

/-- Non-ascent property of `prSearchDir`: $\langle g_{\text{curr}}, d \rangle \le 0$. -/
theorem inner_prSearchDir_nonpos (g_prev g_curr d_prev : H) :
    ⟪g_curr, prSearchDir g_prev g_curr d_prev⟫_ℝ ≤ 0 := by
  rw [prSearchDir_def]
  dsimp only
  split_ifs with h
  · rw [inner_neg_right, real_inner_self_eq_norm_sq]
    linarith [sq_nonneg ‖g_curr‖]
  · exact le_of_lt (lt_of_not_ge h)

/-- Strict descent property of `prSearchDir`: whenever $g_{\text{curr}} \ne 0$,
$\langle g_{\text{curr}}, d \rangle < 0$ for
$d = \text{prSearchDir}\; g_{\text{prev}}\; g_{\text{curr}}\; d_{\text{prev}}$. -/
theorem inner_prSearchDir_neg {g_prev g_curr d_prev : H} (hg : g_curr ≠ 0) :
    ⟪g_curr, prSearchDir g_prev g_curr d_prev⟫_ℝ < 0 := by
  rw [prSearchDir_def]
  dsimp only
  split_ifs with h
  · rw [inner_neg_right, real_inner_self_eq_norm_sq]
    have hpos : 0 < ‖g_curr‖ := norm_pos_iff.mpr hg
    nlinarith
  · exact lt_of_not_ge h

/-- Existence of a projected Armijo step size (`alg:optimize`, Step (1)): for any Fréchet
differentiable objective $J$ at an interior feasible point $\|u\| < R$ with gradient $g$,
descent direction $\langle g, d \rangle < 0$, and Armijo parameter $c_1 < 1$, there exists
$\eta_0 > 0$ such that every $\eta \in (0, \eta_0)$ leaves the projection inactive and satisfies
the projected Armijo decrease inequality. -/
theorem exists_projected_armijo_step {J : H → ℝ} {u g d : H} {R c₁ : ℝ}
    (hJ : HasFDerivAt J (innerSL ℝ g) u) (hu : ‖u‖ < R)
    (hc₁_lt : c₁ < 1) (hdesc : ⟪g, d⟫_ℝ < 0) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo (0 : ℝ) η₀,
      ballProjection R (u + η • d) = u + η • d ∧
        J (ballProjection R (u + η • d)) ≤ J u + c₁ * η * ⟪g, d⟫_ℝ := by
  have hline : HasDerivAt (fun η : ℝ ↦ J (u + η • d)) ⟪g, d⟫_ℝ 0 := by
    have h1 : HasDerivAt (fun η : ℝ ↦ u + η • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add u
    have hJ0 : HasFDerivAt J (innerSL ℝ g) (u + (0 : ℝ) • d) := by simpa using hJ
    simpa [Function.comp_def, innerSL_apply_apply] using hJ0.comp_hasDerivAt 0 h1
  have hslope : Tendsto (fun η : ℝ ↦ (J (u + η • d) - J u) / η) (𝓝[>] (0 : ℝ)) (𝓝 ⟪g, d⟫_ℝ) := by
    have hs := hline.tendsto_slope_zero_right
    simpa [slope_def_field, zero_smul, add_zero, div_eq_inv_mul] using hs
  have hlt : ⟪g, d⟫_ℝ < c₁ * ⟪g, d⟫_ℝ := by nlinarith
  have hev := hslope.eventually (gt_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  set η_ball : ℝ := (R - ‖u‖) / (‖d‖ + 1)
  have hη_ball_pos : 0 < η_ball := div_pos (sub_pos.mpr hu) (by positivity)
  refine ⟨min δ η_ball, lt_min hδ_pos hη_ball_pos, fun η hη ↦ ?_⟩
  have hη_pos : 0 < η := hη.1
  have hη_δ : η < δ := lt_of_lt_of_le hη.2 (min_le_left _ _)
  have hη_ball : η < η_ball := lt_of_lt_of_le hη.2 (min_le_right _ _)
  have hnorm_le : ‖u + η • d‖ ≤ R := by
    have hmul : η * ‖d‖ ≤ R - ‖u‖ := by
      have h1 : η * (‖d‖ + 1) < R - ‖u‖ := (lt_div_iff₀ (by positivity)).mp hη_ball
      nlinarith
    calc ‖u + η • d‖ ≤ ‖u‖ + ‖η • d‖ := norm_add_le _ _
      _ = ‖u‖ + η * ‖d‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos]
      _ ≤ R := by linarith
  have hproj : ballProjection R (u + η • d) = u + η • d := ballProjection_eq_self hnorm_le
  refine ⟨hproj, ?_⟩
  rw [hproj]
  have hdist : dist η 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
    exact hη_δ
  have hquot : (J (u + η • d) - J u) / η < c₁ * ⟪g, d⟫_ℝ := hδ hdist hη_pos
  have hmul : J (u + η • d) - J u < c₁ * ⟪g, d⟫_ℝ * η := (div_lt_iff₀ hη_pos).mp hquot
  linarith

/-- Finite termination of halving backtracking projected Armijo line search from any initial step
size $\eta_{\text{init}} > 0$. -/
theorem exists_projected_armijo_backtracking {J : H → ℝ} {u g d : H} {R c₁ η_init : ℝ}
    (hJ : HasFDerivAt J (innerSL ℝ g) u) (hu : ‖u‖ < R)
    (hc₁_lt : c₁ < 1) (hdesc : ⟪g, d⟫_ℝ < 0) (hη_init : 0 < η_init) :
    ∃ k : ℕ,
      let η := (1 / 2 : ℝ) ^ k * η_init
      0 < η ∧ J (ballProjection R (u + η • d)) ≤ J u + c₁ * η * ⟪g, d⟫_ℝ := by
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := exists_projected_armijo_step hJ hu hc₁_lt hdesc
  have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * η_init) atTop (𝓝 (0 * η_init)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const η_init
  rw [zero_mul] at htend
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hη₀_pos)).exists
  have hpos : 0 < (1 / 2 : ℝ) ^ k * η_init := by positivity
  exact ⟨k, hpos, (hη₀ _ ⟨hpos, hk⟩).2⟩

/-- Projected Armijo step-size existence specifically along the Polak–Ribière search direction
`prSearchDir` whenever the current gradient $g_{\text{curr}} \ne 0$. -/
theorem exists_projected_armijo_step_prSearchDir {J : H → ℝ} {u g_prev g_curr d_prev : H}
    {R c₁ : ℝ}
    (hJ : HasFDerivAt J (innerSL ℝ g_curr) u) (hu : ‖u‖ < R)
    (hc₁_lt : c₁ < 1) (hg : g_curr ≠ 0) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo (0 : ℝ) η₀,
      ballProjection R (u + η • prSearchDir g_prev g_curr d_prev) =
        u + η • prSearchDir g_prev g_curr d_prev ∧
      J (ballProjection R (u + η • prSearchDir g_prev g_curr d_prev)) ≤
        J u + c₁ * η * ⟪g_curr, prSearchDir g_prev g_curr d_prev⟫_ℝ :=
  exists_projected_armijo_step hJ hu hc₁_lt (inner_prSearchDir_neg hg)

/-- Counterexample showing that at an active boundary point $\|u\| = R$ (`alg:optimize`, Step (1)),
the unmodified Armijo test against the unprojected slope $c_1 \eta \langle g, d \rangle$ can fail
for every $\eta > 0$ even along the steepest-descent direction $d = -g \ne 0$ and for every
$c_1 > 0$. -/
theorem not_projected_armijo_step_on_boundary {c₁ : ℝ} (hc₁ : 0 < c₁) :
    let R : ℝ := 1
    let J : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -x 0
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let g : EuclideanSpace ℝ (Fin 2) := -EuclideanSpace.single 0 1
    let d : EuclideanSpace ℝ (Fin 2) := -g
    HasFDerivAt J (innerSL ℝ g) u ∧ ‖u‖ = R ∧ ⟪g, d⟫_ℝ < 0 ∧
      ∀ η : ℝ, 0 < η →
        J u + c₁ * η * ⟪g, d⟫_ℝ < J (ballProjection R (u + η • d)) := by
  intro R J u g d
  have hJ : HasFDerivAt J (innerSL ℝ g) u := by
    have hp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(x 0))
        (-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) u :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.neg
    refine hp.congr_fderiv ?_
    ext v
    simp [g, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  have hu : ‖u‖ = R := by
    dsimp only [u, R]
    rw [PiLp.norm_single, norm_one]
  have hd : d = EuclideanSpace.single 0 1 := by simp [d, g]
  have hinner00 : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_single_left]; simp [EuclideanSpace.single]
  have hgd_val : ⟪g, d⟫_ℝ = -1 := by
    dsimp only [g]
    rw [hd, inner_neg_left, hinner00]
  have hgd : ⟪g, d⟫_ℝ < 0 := by linarith
  refine ⟨hJ, hu, hgd, fun η hη ↦ ?_⟩
  have hsum : u + η • d = (1 + η) • EuclideanSpace.single (0 : Fin 2) 1 := by
    rw [hd]; dsimp only [u]; rw [add_smul, one_smul]
  have hnorm : ‖u + η • d‖ = 1 + η := by
    rw [hsum, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), PiLp.norm_single, norm_one,
      mul_one]
  have hle : R / ‖u + η • d‖ ≤ 1 := by
    rw [hnorm]
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hproj : ballProjection R (u + η • d) = u := by
    rw [ballProjection_def, min_eq_right hle, hnorm, hsum, smul_smul]
    have h1 : R / (1 + η) * (1 + η) = 1 := by
      dsimp only [R]; field_simp [(by linarith : (1 + η) ≠ 0)]
    rw [h1, one_smul]
  rw [hproj, hgd_val]
  nlinarith

/-- Non-stationary active-boundary counterexample (`alg:optimize`, Step (1)): even when $u$ is not
a constrained stationary point ($\langle g, d_{\mathrm{tan}} \rangle < 0$ for the projected
tangent direction), the unmodified Armijo test against $c_1 \eta \langle g, d \rangle$ can still
fail for every $\eta > 0$ when $\langle u, d \rangle > 0$ (here with $c_1 = 1 / 2$ and $d = -g$). -/
theorem not_projected_armijo_step_nonstationary_boundary :
    let R : ℝ := 1
    let J : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -10 * x 0 - x 1
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let g : EuclideanSpace ℝ (Fin 2) :=
      -(10 : ℝ) • EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1
    let d : EuclideanSpace ℝ (Fin 2) := -g
    let c₁ : ℝ := 1 / 2
    HasFDerivAt J (innerSL ℝ g) u ∧ ‖u‖ = R ∧ 0 < c₁ ∧ c₁ < 1 ∧ ⟪g, d⟫_ℝ < 0 ∧
      ⟪g, d - (⟪u, d⟫_ℝ / R ^ 2) • u⟫_ℝ < 0 ∧
      ∀ η : ℝ, 0 < η →
        J u + c₁ * η * ⟪g, d⟫_ℝ < J (ballProjection R (u + η • d)) := by
  intro R J u g d c₁
  have hinner00 : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_single_left]; simp [EuclideanSpace.single]
  have hinner11 : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_single_left]; simp [EuclideanSpace.single]
  have hinner01 : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_single_left]; simp [EuclideanSpace.single]
  have hinner10 : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact hinner01
  have hJ : HasFDerivAt J (innerSL ℝ g) u := by
    have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ -10 * x 0)
        ((-10 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).const_mul (-10 : ℝ)
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    refine (h0.sub h1).congr_fderiv ?_
    ext v
    simp only [sub_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, innerSL_apply_apply,
      g, inner_sub_left, inner_smul_left, EuclideanSpace.inner_single_left, starRingEnd_apply,
      star_trivial, one_mul]
  have hu : ‖u‖ = R := by
    dsimp only [u, R]
    rw [PiLp.norm_single, norm_one]
  have hgd_val : ⟪g, d⟫_ℝ = -101 := by
    simp only [d, g, inner_neg_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, hinner00, hinner11, hinner01,
      hinner10]
    norm_num
  have hud_val : ⟪u, d⟫_ℝ = 10 := by
    simp only [d, g, u, inner_neg_right, inner_sub_right, inner_smul_right, hinner00, hinner01]
    norm_num
  have hdtan_val : ⟪g, d - (⟪u, d⟫_ℝ / R ^ 2) • u⟫_ℝ = -1 := by
    rw [inner_sub_right, hgd_val, hud_val]
    have hgu : ⟪g, u⟫_ℝ = -10 := by
      simp only [g, u, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        hinner00, hinner10]
      norm_num
    rw [inner_smul_right, hgu]
    dsimp only [R]
    norm_num
  refine ⟨hJ, hu, by norm_num, by norm_num, by linarith, by linarith, fun η hη ↦ ?_⟩
  have hnorm_ge : 1 + 10 * η ≤ ‖u + η • d‖ := by
    have h0 : (u + η • d) 0 = 1 + 10 * η := by
      simp [u, d, g, EuclideanSpace.single]
      ring
    have hle : ‖(u + η • d) 0‖ ≤ ‖u + η • d‖ := PiLp.norm_apply_le (u + η • d) 0
    rw [h0, Real.norm_eq_abs, abs_of_pos (by linarith)] at hle
    exact hle
  have hnorm_gt : R < ‖u + η • d‖ := by dsimp only [R]; linarith
  have hα_pos : 0 < R / ‖u + η • d‖ := div_pos zero_lt_one (lt_trans zero_lt_one hnorm_gt)
  have hα_le : R / ‖u + η • d‖ ≤ 1 := (div_le_one (lt_trans zero_lt_one hnorm_gt)).mpr hnorm_gt.le
  have hproj : ballProjection R (u + η • d) = (R / ‖u + η • d‖) • (u + η • d) := by
    rw [ballProjection_def, min_eq_right hα_le]
  have hx0_le : ballProjection R (u + η • d) 0 ≤ 1 := by
    have hle : ‖ballProjection R (u + η • d) 0‖ ≤ ‖ballProjection R (u + η • d)‖ :=
      PiLp.norm_apply_le _ 0
    rw [Real.norm_eq_abs] at hle
    exact (le_abs_self _).trans (hle.trans (norm_ballProjection_le zero_le_one _))
  have hx1_le : ballProjection R (u + η • d) 1 ≤ η := by
    rw [hproj, PiLp.smul_apply, smul_eq_mul]
    have h1 : (u + η • d) 1 = η := by
      simp [u, d, g, EuclideanSpace.single]
    rw [h1]
    exact mul_le_of_le_one_left hη.le hα_le
  have hJ_ge : -10 - η ≤ J (ballProjection R (u + η • d)) := by
    dsimp only [J]
    linarith
  have hJu : J u = -10 := by simp [J, u, EuclideanSpace.single]
  rw [hJu, hgd_val]
  dsimp only [c₁]
  linarith

/-- Projected tangent-cone direction at `u` along `d` with respect to the closed ball of radius
$R$: equals `d` on the interior $\|u\| < R$ or when $\langle u, d \rangle \le 0$, and projects out
the outward radial component when $\|u\| = R$ and $\langle u, d \rangle > 0$. -/
@[nolint defsWithUnderscore]
noncomputable def projectedTangentDir (R : ℝ) (u d : H) : H :=
  if ‖u‖ = R ∧ 0 < ⟪u, d⟫_ℝ then d - (⟪u, d⟫_ℝ / R ^ 2) • u else d

/-- Definitional unfolding of `projectedTangentDir`. -/
lemma projectedTangentDir_def (R : ℝ) (u d : H) :
    projectedTangentDir R u d =
      if ‖u‖ = R ∧ 0 < ⟪u, d⟫_ℝ then d - (⟪u, d⟫_ℝ / R ^ 2) • u else d := by
  rw [projectedTangentDir]

/-- Right-hand directional derivative of $\eta \mapsto \Pi_{B_R}(u + \eta d)$ at $\eta = 0^+$
for any point $u$ in the closed ball $\|u\| \le R$ ($R > 0$). -/
theorem tendsto_slope_ballProjection {R : ℝ} (hR : 0 < R) {u : H} (hu : ‖u‖ ≤ R) (d : H) :
    Tendsto (fun η : ℝ ↦ η⁻¹ • (ballProjection R (u + η • d) - u))
      (𝓝[>] (0 : ℝ)) (𝓝 (projectedTangentDir R u d)) := by
  by_cases h_inact : ‖u‖ < R ∨ ⟪u, d⟫_ℝ < 0
  · have htan : projectedTangentDir R u d = d := by
      rw [projectedTangentDir_def]
      rcases h_inact with hlt | hneg
      · simp [hlt.ne]
      · simp [not_lt.mpr hneg.le]
    rw [htan]
    have hev : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
        η⁻¹ • (ballProjection R (u + η • d) - u) = d := by
      rcases h_inact with hlt | hneg
      · set η₁ : ℝ := (R - ‖u‖) / (‖d‖ + 1)
        have hη₁ : 0 < η₁ := div_pos (sub_pos.mpr hlt) (by positivity)
        filter_upwards [Ioo_mem_nhdsGT hη₁] with η hη
        have hnorm_le : ‖u + η • d‖ ≤ R := by
          have h1 : η * (‖d‖ + 1) < R - ‖u‖ := (lt_div_iff₀ (by positivity)).mp hη.2
          have hmul : η * ‖d‖ ≤ R - ‖u‖ := by nlinarith [hη.1]
          calc ‖u + η • d‖ ≤ ‖u‖ + ‖η • d‖ := norm_add_le _ _
            _ = ‖u‖ + η * ‖d‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη.1]
            _ ≤ R := by linarith
        rw [ballProjection_eq_self hnorm_le, add_sub_cancel_left, smul_smul,
          inv_mul_cancel₀ hη.1.ne', one_smul]
      · have hd0 : d ≠ 0 := by
          intro h0
          rw [h0, inner_zero_right] at hneg
          exact lt_irrefl 0 hneg
        have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd0)
        set η₁ : ℝ := (-2 * ⟪u, d⟫_ℝ) / ‖d‖ ^ 2
        have hη₁ : 0 < η₁ := div_pos (by linarith) hd_pos
        filter_upwards [Ioo_mem_nhdsGT hη₁] with η hη
        have hmul : η * ‖d‖ ^ 2 < -2 * ⟪u, d⟫_ℝ := (lt_div_iff₀ hd_pos).mp hη.2
        have hsq : ‖u + η • d‖ ^ 2 ≤ R ^ 2 := by
          rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hη.1]
          have hu_sq : ‖u‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg u]) hu
          nlinarith [hη.1]
        have hnorm_le : ‖u + η • d‖ ≤ R := by
          nlinarith [norm_nonneg (u + η • d), hR]
        rw [ballProjection_eq_self hnorm_le, add_sub_cancel_left, smul_smul,
          inv_mul_cancel₀ hη.1.ne', one_smul]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · push Not at h_inact
    have hu_eq : ‖u‖ = R := le_antisymm hu h_inact.1
    have hud : 0 ≤ ⟪u, d⟫_ℝ := h_inact.2
    by_cases hd0 : d = 0
    · subst hd0
      simp only [projectedTangentDir_def, inner_zero_right, lt_irrefl, and_false, ↓reduceIte,
        smul_zero, add_zero, ballProjection_eq_self hu, sub_self]
      exact tendsto_const_nhds
    · have htan : projectedTangentDir R u d = d - (⟪u, d⟫_ℝ / R ^ 2) • u := by
        rw [projectedTangentDir_def]
        rcases eq_or_lt_of_le hud with h0 | hpos
        · simp [← h0]
        · simp [hu_eq, hpos]
      rw [htan]
      let q : ℝ → ℝ := fun η ↦ R ^ 2 + 2 * η * ⟪u, d⟫_ℝ + η ^ 2 * ‖d‖ ^ 2
      have hq0 : q 0 = R ^ 2 := by simp [q]
      have hq_deriv : HasDerivAt q (2 * ⟪u, d⟫_ℝ) 0 := by
        have h1 : HasDerivAt (fun η : ℝ ↦ R ^ 2 + 2 * η * ⟪u, d⟫_ℝ) (2 * ⟪u, d⟫_ℝ) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2 |>.mul_const ⟪u, d⟫_ℝ).const_add (R ^ 2)
        have h2 : HasDerivAt (fun η : ℝ ↦ η ^ 2 * ‖d‖ ^ 2) 0 0 := by
          simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖d‖ ^ 2))
        simpa [q] using h1.fun_add h2
      let φ : ℝ → ℝ := fun η ↦ R / Real.sqrt (q η)
      have hsqrt_deriv : HasDerivAt (fun η ↦ Real.sqrt (q η)) (⟪u, d⟫_ℝ / R) 0 := by
        have hs := (Real.hasDerivAt_sqrt (hq0 ▸ (sq_pos_of_pos hR).ne')).comp 0 hq_deriv
        rw [hq0, Real.sqrt_sq hR.le] at hs
        refine hs.congr_deriv ?_
        field_simp [hR.ne']
      have hφ_deriv : HasDerivAt φ (-(⟪u, d⟫_ℝ / R ^ 2)) 0 := by
        have hs0 : Real.sqrt (q 0) = R := by rw [hq0, Real.sqrt_sq hR.le]
        have hdiv := (hasDerivAt_const (0 : ℝ) R).div hsqrt_deriv (by rw [hs0]; exact hR.ne')
        rw [hs0] at hdiv
        refine hdiv.congr_deriv ?_
        field_simp [hR.ne']
        ring
      let ψ : ℝ → H := fun η ↦ φ η • (u + η • d)
      have hline : HasDerivAt (fun η : ℝ ↦ u + η • d) d 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add u
      have hψ_deriv : HasDerivAt ψ (d - (⟪u, d⟫_ℝ / R ^ 2) • u) 0 := by
        have hφ0 : φ 0 = 1 := by simp [φ, hq0, Real.sqrt_sq hR.le, div_self hR.ne']
        have hsmul := hφ_deriv.fun_smul hline
        rw [zero_smul, add_zero, hφ0] at hsmul
        refine hsmul.congr_deriv ?_
        rw [one_smul, sub_eq_add_neg, neg_smul]
      have hψ_slope : Tendsto (fun η : ℝ ↦ η⁻¹ • (ψ η - ψ 0))
          (𝓝[≠] (0 : ℝ)) (𝓝 (d - (⟪u, d⟫_ℝ / R ^ 2) • u)) := by
        have hs := hψ_deriv.tendsto_slope_zero
        refine hs.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with η _
        rw [zero_add]
      have hψ_gt : Tendsto (fun η : ℝ ↦ η⁻¹ • (ψ η - ψ 0))
          (𝓝[>] (0 : ℝ)) (𝓝 (d - (⟪u, d⟫_ℝ / R ^ 2) • u)) :=
        hψ_slope.mono_left (nhdsWithin_mono 0 (fun _ h ↦ ne_of_gt h))
      have hev_eq : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
          η⁻¹ • (ballProjection R (u + η • d) - u) = η⁻¹ • (ψ η - ψ 0) := by
        filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
        have hnorm_sq : ‖u + η • d‖ ^ 2 = q η := by
          dsimp only [q]
          rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hη, hu_eq]
          ring
        have hnorm_eq : ‖u + η • d‖ = Real.sqrt (q η) := by
          rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
        have hgt : R < ‖u + η • d‖ := by
          have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd0)
          have hsq_gt : R ^ 2 < ‖u + η • d‖ ^ 2 := by
            rw [hnorm_sq]
            dsimp only [q]
            nlinarith [sq_pos_of_pos hη]
          nlinarith [norm_nonneg (u + η • d), hR]
        have hproj : ballProjection R (u + η • d) = ψ η := by
          rw [ballProjection_def, min_eq_right ((div_le_one (lt_trans hR hgt)).mpr hgt.le),
            hnorm_eq]
        have hψ0 : ψ 0 = u := by
          simp [ψ, φ, hq0, Real.sqrt_sq hR.le, div_self hR.ne']
        rw [hproj, hψ0]
      exact hψ_gt.congr' (hev_eq.mono fun _ h ↦ h.symm)

/-- Extension of `exists_projected_armijo_step` to boundary points $\|u\| = R$ ($R > 0$) whenever
the search direction is non-outward ($\langle u, d \rangle \le 0$): even on the boundary, the
unmodified Armijo inequality holds for all sufficiently small $\eta > 0$. -/
theorem exists_projected_armijo_step_of_inner_nonpos {J : H → ℝ} {u g d : H} {R c₁ : ℝ}
    (hJ : HasFDerivAt J (innerSL ℝ g) u) (hR : 0 < R) (hu : ‖u‖ ≤ R)
    (hud : ⟪u, d⟫_ℝ ≤ 0) (hc₁_lt : c₁ < 1) (hdesc : ⟪g, d⟫_ℝ < 0) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo (0 : ℝ) η₀,
      J (ballProjection R (u + η • d)) ≤ J u + c₁ * η * ⟪g, d⟫_ℝ := by
  have htan : projectedTangentDir R u d = d := by
    rw [projectedTangentDir_def]
    simp [not_lt.mpr hud]
  have hslope := tendsto_slope_ballProjection hR hu d
  rw [htan] at hslope
  have hx_tend : Tendsto (fun η : ℝ ↦ ballProjection R (u + η • d)) (𝓝[>] (0 : ℝ)) (𝓝 u) := by
    have h0 : Tendsto (fun η : ℝ ↦ η • (η⁻¹ • (ballProjection R (u + η • d) - u)) + u)
        (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) • d + u)) :=
      ((continuousWithinAt_id.tendsto).smul hslope).add tendsto_const_nhds
    rw [zero_smul, zero_add] at h0
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    rw [smul_smul, mul_inv_cancel₀ hη.ne', one_smul, sub_add_cancel]
  have hJ_slope :
      Tendsto (fun η : ℝ ↦ (J (ballProjection R (u + η • d)) - J u) / η)
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪g, d⟫_ℝ) := by
    have hrem : Tendsto (fun η : ℝ ↦
        (J (ballProjection R (u + η • d)) - J u -
          ⟪g, ballProjection R (u + η • d) - u⟫_ℝ) / η)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have ho := hJ.isLittleO
      rw [Asymptotics.isLittleO_iff] at ho
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hnorm_lim : Tendsto (fun η : ℝ ↦ η⁻¹ * ‖ballProjection R (u + η • d) - u‖)
          (𝓝[>] (0 : ℝ)) (𝓝 ‖d‖) := by
        have := hslope.norm
        refine this.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hη)]
      have hnorm_bd : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
          η⁻¹ * ‖ballProjection R (u + η • d) - u‖ ≤ ‖d‖ + 1 :=
        hnorm_lim.eventually (ge_mem_nhds (by linarith))
      set δ : ℝ := ε / (2 * (‖d‖ + 1))
      have hδ : 0 < δ := div_pos hε (by positivity)
      have ho_ev : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
          ‖J (ballProjection R (u + η • d)) - J u -
            innerSL ℝ g (ballProjection R (u + η • d) - u)‖ ≤
          δ * ‖ballProjection R (u + η • d) - u‖ :=
        hx_tend.eventually (ho hδ)
      filter_upwards [self_mem_nhdsWithin, hnorm_bd, ho_ev] with η (hη : 0 < η) hbd hrem_le
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hη]
      rw [innerSL_apply_apply, Real.norm_eq_abs] at hrem_le
      calc |J (ballProjection R (u + η • d)) - J u -
              ⟪g, ballProjection R (u + η • d) - u⟫_ℝ| / η
        _ ≤ (δ * ‖ballProjection R (u + η • d) - u‖) / η :=
            div_le_div_of_nonneg_right hrem_le hη.le
        _ = δ * (η⁻¹ * ‖ballProjection R (u + η • d) - u‖) := by ring
        _ ≤ δ * (‖d‖ + 1) := mul_le_mul_of_nonneg_left hbd hδ.le
        _ = ε / 2 := by dsimp only [δ]; field_simp [(by positivity : ‖d‖ + 1 ≠ 0)]
        _ < ε := half_lt_self hε
    have hlin : Tendsto (fun η : ℝ ↦ ⟪g, ballProjection R (u + η • d) - u⟫_ℝ / η)
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪g, d⟫_ℝ) := by
      have hlin' := (innerSL ℝ g).continuous.continuousAt.tendsto.comp hslope
      simpa [Function.comp_def, innerSL_apply_apply, inner_smul_right, div_eq_inv_mul] using hlin'
    have hsum := hrem.add hlin
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η _
    ring
  have hev : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
      (J (ballProjection R (u + η • d)) - J u) / η < c₁ * ⟪g, d⟫_ℝ :=
    hJ_slope.eventually (gt_mem_nhds (by nlinarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := hev
  refine ⟨η₀, hη₀_pos, fun η hη ↦ ?_⟩
  have hdist : dist η 0 < η₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη.1]
    exact hη.2
  have hquot := hη₀ hdist hη.1
  have hmul := (div_lt_iff₀ hη.1).mp hquot
  linarith

/-- Sharp Bertsekas projected Armijo step-size existence valid across the entire closed ball
$\|u\| \le R$ ($R > 0$), including active boundary points $\|u\| = R$ with
$\langle u, d \rangle > 0$: whenever $d_{\mathrm{tan}} = \mathrm{projectedTangentDir}\;R\;u\;d$
satisfies $\langle g, d_{\mathrm{tan}} \rangle < 0$, every sufficiently small $\eta > 0$ satisfies
both the Bertsekas projected Armijo inequality against
$\langle g, \Pi_{B_R}(u + \eta d) - u \rangle$ and the tangent-cone Armijo inequality against
$\eta \langle g, d_{\mathrm{tan}} \rangle$. -/
theorem exists_bertsekas_projected_armijo_step {J : H → ℝ} {u g d : H} {R c₁ : ℝ}
    (hJ : HasFDerivAt J (innerSL ℝ g) u) (hR : 0 < R) (hu : ‖u‖ ≤ R)
    (hc₁_lt : c₁ < 1) (hdesc : ⟪g, projectedTangentDir R u d⟫_ℝ < 0) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo (0 : ℝ) η₀,
      J (ballProjection R (u + η • d)) ≤
        J u + c₁ * ⟪g, ballProjection R (u + η • d) - u⟫_ℝ ∧
      J (ballProjection R (u + η • d)) ≤
        J u + c₁ * η * ⟪g, projectedTangentDir R u d⟫_ℝ := by
  set d_tan : H := projectedTangentDir R u d
  have hslope := tendsto_slope_ballProjection hR hu d
  have hx_tend : Tendsto (fun η : ℝ ↦ ballProjection R (u + η • d)) (𝓝[>] (0 : ℝ)) (𝓝 u) := by
    have h0 : Tendsto (fun η : ℝ ↦ η • (η⁻¹ • (ballProjection R (u + η • d) - u)) + u)
        (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) • d_tan + u)) :=
      ((continuousWithinAt_id.tendsto).smul hslope).add tendsto_const_nhds
    rw [zero_smul, zero_add] at h0
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    rw [smul_smul, mul_inv_cancel₀ hη.ne', one_smul, sub_add_cancel]
  have hlin : Tendsto (fun η : ℝ ↦ ⟪g, ballProjection R (u + η • d) - u⟫_ℝ / η)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪g, d_tan⟫_ℝ) := by
    have hlin' := (innerSL ℝ g).continuous.continuousAt.tendsto.comp hslope
    simpa [Function.comp_def, innerSL_apply_apply, inner_smul_right, div_eq_inv_mul] using hlin'
  have hJ_slope :
      Tendsto (fun η : ℝ ↦ (J (ballProjection R (u + η • d)) - J u) / η)
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪g, d_tan⟫_ℝ) := by
    have hrem : Tendsto (fun η : ℝ ↦
        (J (ballProjection R (u + η • d)) - J u -
          ⟪g, ballProjection R (u + η • d) - u⟫_ℝ) / η)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have ho := hJ.isLittleO
      rw [Asymptotics.isLittleO_iff] at ho
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hnorm_lim : Tendsto (fun η : ℝ ↦ η⁻¹ * ‖ballProjection R (u + η • d) - u‖)
          (𝓝[>] (0 : ℝ)) (𝓝 ‖d_tan‖) := by
        have := hslope.norm
        refine this.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hη)]
      have hnorm_bd : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
          η⁻¹ * ‖ballProjection R (u + η • d) - u‖ ≤ ‖d_tan‖ + 1 :=
        hnorm_lim.eventually (ge_mem_nhds (by linarith))
      set δ : ℝ := ε / (2 * (‖d_tan‖ + 1))
      have hδ : 0 < δ := div_pos hε (by positivity)
      have ho_ev : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
          ‖J (ballProjection R (u + η • d)) - J u -
            innerSL ℝ g (ballProjection R (u + η • d) - u)‖ ≤
          δ * ‖ballProjection R (u + η • d) - u‖ :=
        hx_tend.eventually (ho hδ)
      filter_upwards [self_mem_nhdsWithin, hnorm_bd, ho_ev] with η (hη : 0 < η) hbd hrem_le
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hη]
      rw [innerSL_apply_apply, Real.norm_eq_abs] at hrem_le
      calc |J (ballProjection R (u + η • d)) - J u -
              ⟪g, ballProjection R (u + η • d) - u⟫_ℝ| / η
        _ ≤ (δ * ‖ballProjection R (u + η • d) - u‖) / η :=
            div_le_div_of_nonneg_right hrem_le hη.le
        _ = δ * (η⁻¹ * ‖ballProjection R (u + η • d) - u‖) := by ring
        _ ≤ δ * (‖d_tan‖ + 1) := mul_le_mul_of_nonneg_left hbd hδ.le
        _ = ε / 2 := by dsimp only [δ]; field_simp [(by positivity : ‖d_tan‖ + 1 ≠ 0)]
        _ < ε := half_lt_self hε
    have hsum := hrem.add hlin
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η _
    ring
  have hdiff_tend : Tendsto (fun η : ℝ ↦
      (J (ballProjection R (u + η • d)) - J u) / η -
        c₁ * (⟪g, ballProjection R (u + η • d) - u⟫_ℝ / η))
      (𝓝[>] (0 : ℝ)) (𝓝 (⟪g, d_tan⟫_ℝ - c₁ * ⟪g, d_tan⟫_ℝ)) :=
    hJ_slope.sub (hlin.const_mul c₁)
  have hev1 : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
      (J (ballProjection R (u + η • d)) - J u) / η -
        c₁ * (⟪g, ballProjection R (u + η • d) - u⟫_ℝ / η) < 0 :=
    hdiff_tend.eventually (gt_mem_nhds (by nlinarith))
  have hev2 : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
      (J (ballProjection R (u + η • d)) - J u) / η < c₁ * ⟪g, d_tan⟫_ℝ :=
    hJ_slope.eventually (gt_mem_nhds (by nlinarith))
  have hev := hev1.and hev2
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := hev
  refine ⟨η₀, hη₀_pos, fun η hη ↦ ?_⟩
  have hdist : dist η 0 < η₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη.1]
    exact hη.2
  obtain ⟨h1, h2⟩ := hη₀ hdist hη.1
  have h1' : (J (ballProjection R (u + η • d)) - J u) / η <
      c₁ * (⟪g, ballProjection R (u + η • d) - u⟫_ℝ / η) := by linarith
  have hmul1 : J (ballProjection R (u + η • d)) - J u <
      c₁ * ⟪g, ballProjection R (u + η • d) - u⟫_ℝ := by
    have := (mul_lt_mul_iff_left₀ hη.1).mpr h1'
    have hl : η * ((J (ballProjection R (u + η • d)) - J u) / η) =
        J (ballProjection R (u + η • d)) - J u := by field_simp [hη.1.ne']
    have hr : η * (c₁ * (⟪g, ballProjection R (u + η • d) - u⟫_ℝ / η)) =
        c₁ * ⟪g, ballProjection R (u + η • d) - u⟫_ℝ := by field_simp [hη.1.ne']
    linarith
  have hmul2 : J (ballProjection R (u + η • d)) - J u < c₁ * ⟪g, d_tan⟫_ℝ * η :=
    (div_lt_iff₀ hη.1).mp h2
  exact ⟨by linarith, by linarith⟩

/-- Finite termination of halving backtracking for the Bertsekas projected Armijo line search
across the entire closed ball $\|u\| \le R$ ($R > 0$). -/
theorem exists_bertsekas_projected_armijo_backtracking {J : H → ℝ} {u g d : H}
    {R c₁ η_init : ℝ} (hJ : HasFDerivAt J (innerSL ℝ g) u) (hR : 0 < R) (hu : ‖u‖ ≤ R)
    (hc₁_lt : c₁ < 1) (hdesc : ⟪g, projectedTangentDir R u d⟫_ℝ < 0) (hη_init : 0 < η_init) :
    ∃ k : ℕ,
      let η := (1 / 2 : ℝ) ^ k * η_init
      0 < η ∧
        J (ballProjection R (u + η • d)) ≤
          J u + c₁ * ⟪g, ballProjection R (u + η • d) - u⟫_ℝ ∧
        J (ballProjection R (u + η • d)) ≤
          J u + c₁ * η * ⟪g, projectedTangentDir R u d⟫_ℝ := by
  obtain ⟨η₀, hη₀_pos, hη₀⟩ :=
    exists_bertsekas_projected_armijo_step hJ hR hu hc₁_lt hdesc
  have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * η_init) atTop (𝓝 (0 * η_init)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const η_init
  rw [zero_mul] at htend
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hη₀_pos)).exists
  have hpos : 0 < (1 / 2 : ℝ) ^ k * η_init := by positivity
  exact ⟨k, hpos, hη₀ _ ⟨hpos, hk⟩⟩

end PolakRibiereCG

end Papers.arxiv_2605_04688
