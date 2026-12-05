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
conjugate-gradient descent directions, and projected Armijo line-search existence (`alg:optimize`).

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
  `Papers.arxiv_2605_04688.abs_scaledPolylineLength_sub_integral_of_isW2InfCurve`: repaired
  step-scaled polyline length and sharp $O(1/N_p)$ quadrature bound.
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
  `Papers.arxiv_2605_04688.exists_projected_armijo_step_prSearchDir`: Polak–Ribière parameter,
  strictly descending reset search direction, and existence of projected Armijo step sizes.

## Source correspondence

* `arXiv:2605.04688`, `main.tex`:
  - Section 4.2 (`\label{eq:polyline_length}` and quadrature display):
    `polylineLength_unscaled_diverges_on_segment`, `not_polylineLength_quadrature_bound`,
    `scaledPolylineLength`, `abs_scaledPolylineLength_sub_integral_deriv_le`.
  - Section 4.4: `ballProjection`,
    `norm_ballProjection_sub_le`, `prBeta`, `prSearchDir`, `inner_prSearchDir_neg`,
    `exists_projected_armijo_step`, `exists_projected_armijo_backtracking`.

## Formalization Notes

* Section 4.2 (`arXiv:2605.04688`, lines 668–679): the displayed quadrature estimate and
  convergence claim for the unscaled polyline length $\mathcal{L}_{h,\varepsilon}(X_M) =
  \sum_{j=1}^{N_p-1} \ell_\varepsilon(X_M^{j+1} - X_M^j)$ with fixed $\varepsilon > 0$ fails on
  the straight segment $\gamma(s) = (s, 0)$ (`not_polylineLength_quadrature_bound`). Replacing
  $\varepsilon$ by $\varepsilon / (N_p - 1)$ (`scaledPolylineLength`) restores the sharp
  $O(1/N_p)$ quadrature error bound (`abs_scaledPolylineLength_sub_integral_deriv_le`).
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2605_04688

/-! ### Section 4.2 polyline quadrature erratum and step-scaled repair -/

section PolylineQuadrature

/-- The unit horizontal line segment $\gamma(s) = (s, 0)$ in $\mathbb{R}^2$. -/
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

/-- Erratum witness (Section 4.2): at fixed $\varepsilon > 0$, the unscaled polyline length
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

end PolylineQuadrature

/-! ### Closed-ball projection (`eq:projection`) -/

section BallProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Closed-form projection onto the closed ball of radius $R$ (`eq:projection`):
$\Pi_{B_R}(u) = \min(1, R / \|u\|) \cdot u$. -/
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

end PolakRibiereCG

end Papers.arxiv_2605_04688
