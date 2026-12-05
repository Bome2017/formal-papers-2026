module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Tian Wu, "A singular profile for the
   relativistic heat cost and the special Lagrangian curvature equation", arXiv:2607.26970,
   https://arxiv.org/abs/2607.26970. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26970.GraphCurvature
public import Papers.arxiv_2607_26970.PerturbedODE
public import Papers.arxiv_2607_26970.SingularProfile

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Perturbed Graphical Solutions and Singular Limit for the Special Lagrangian Curvature Equation

This module formalizes Section 4 of `arXiv:2607.26970v1`: for any phase $\Theta \in (0, \pi/2)$
with parameters $a = \tan \Theta$ and $\lambda = 1 / \cos^2 \Theta$, the $\varepsilon$-perturbed
meridians $r_\varepsilon$ generate smooth graphical solutions
$u_\varepsilon(x', t) = \sqrt{r_\varepsilon(t)^2 - |x'|^2}$ of both the relativistic optimal
transport PDE and the two-dimensional special Lagrangian curvature equation on a fixed open ball
$B_\eta(0) \subset \mathbb{R}^2$. Passing to the dyadic sequence
$\varepsilon_j = \varepsilon_0 / 2^j$ yields smooth graphical solutions $u_j$ converging
uniformly on $B_\eta(0)$ to the singular profile
$u_\infty \in C^{1,1/3}(B_\eta(0)) \setminus \bigcup_{\beta > 1/3} C^{1,\beta}(B_\eta(0))$, while
$D^2 u_j(0)$ blows up as $j \to \infty$ despite uniform $C^0$ bounds (Theorem B).

## Main declarations

* `Papers.arxiv_2607_26970.pertProfile`: the smooth $\varepsilon$-perturbed radial profile
  $u_\varepsilon(x', t) = \sqrt{r_\varepsilon(t)^2 - |x'|^2}$ on $\mathbb{R}^2$.
* `Papers.arxiv_2607_26970.contDiffOn_pertProfile_ball`,
  `Papers.arxiv_2607_26970.isSmoothOTSolution_pertProfile_ball`,
  `Papers.arxiv_2607_26970.otPDEMatrix_pertProfile_trace_zero_pos`,
  `Papers.arxiv_2607_26970.isSmoothSLCESolution_pertProfile_ball`: smoothness, relativistic
  optimal transport PDE solution property, positive center trace, and special Lagrangian curvature
  solution property of `pertProfile` on $B_\eta(0)$.
* `Papers.arxiv_2607_26970.hessianMatrix_pertProfile_zero`,
  `Papers.arxiv_2607_26970.tendsto_deriv_pertTime_zero`,
  `Papers.arxiv_2607_26970.tendstoUniformlyOn_pertProfile_seq_ball`: explicit center Hessian
  formula $D^2 u_\varepsilon(0) = \mathrm{diag}(-1/(a+\varepsilon),\, t_\varepsilon'(0)^{-1})$,
  blowup as $\varepsilon \to 0^+$, and uniform $C^0$ convergence $u_{\varepsilon_j} \to u_0$ on
  $B_\eta(0)$.
* `Papers.arxiv_2607_26970.exists_smoothSLCESolution_seq_tendstoUniformlyOn_exact_holder`,
  `Papers.arxiv_2607_26970.exists_smoothSLCESolution_seq_ge_one_tendstoUniformlyOn_exact_holder`:
  Theorem B establishing the sequence of smooth graphical solutions of the two-dimensional special
  Lagrangian curvature equation converging uniformly to a $C^{1,1/3}$ limit with unbounded
  center Hessian.

## Source correspondence

* Section 4 (`\label{lem:perturbed}`(iii)): `pertProfile`, `contDiffOn_pertProfile_ball`,
  `isSmoothOTSolution_pertProfile_ball`, `otPDEMatrix_pertProfile_trace_zero_pos`,
  `isSmoothSLCESolution_pertProfile_ball`.
* Section 1 & Section 4: `tendstoUniformlyOn_pertProfile_seq_ball`,
  `hessianMatrix_pertProfile_zero`,
  `exists_smoothSLCESolution_seq_tendstoUniformlyOn_exact_holder`,
  `exists_smoothSLCESolution_seq_ge_one_tendstoUniformlyOn_exact_holder`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace Papers.arxiv_2607_26970

/-! ### Smooth Perturbed Radial Profiles in Dimension $n = 2$ (`lem:perturbed(iii)`) -/

/-- Smooth $\varepsilon$-perturbed radial profile
$u_\varepsilon(x', t) = \sqrt{r_\varepsilon(t)^2 - |x'|^2}$ in dimension $n = 2$. -/
def pertProfile (a lam eps : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  radialProfile (pertMeridian a lam eps)

/-- Definitional unfolding lemma for `pertProfile`. -/
theorem pertProfile_def (a lam eps : ℝ) :
    pertProfile a lam eps = radialProfile (pertMeridian a lam eps) := by rfl

/-- Evaluation lemma for `pertProfile`. -/
@[simp]
theorem pertProfile_apply (a lam eps : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    pertProfile a lam eps z = radialProfile (pertMeridian a lam eps) z := by rfl

private theorem pertMeridian_contDiffOn_Ioo {a lam eps η : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4)
    (hsub : Set.Icc (-η) η ⊆
      Set.Ioo (pertTime a lam eps (-odeDelta 2 a lam / 2))
        (pertTime a lam eps (odeDelta 2 a lam / 2))) :
    ContDiffOn ℝ ∞ (pertMeridian a lam eps) (Set.Ioo (-η) η) :=
  (contDiffOn_pertMeridian ha hlam heps heps_hi).mono (Set.Ioo_subset_Icc_self.trans hsub)

private theorem le_pertMeridian_on_Ioo {a lam eps η t : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4)
    (hsub : Set.Icc (-η) η ⊆
      Set.Ioo (pertTime a lam eps (-odeDelta 2 a lam / 2))
        (pertTime a lam eps (odeDelta 2 a lam / 2)))
    (ht : t ∈ Set.Ioo (-η) η) :
    a ≤ pertMeridian a lam eps t :=
  le_pertMeridian ha hlam heps heps_hi (hsub (Set.Ioo_subset_Icc_self ht))

/-- Strict positivity `0 < pertProfile a lam eps z` on `Metric.ball 0 η` when `η < a` and
`[-η, η]` lies inside the domain of `pertMeridian a lam eps`. -/
theorem pertProfile_pos_on_ball {a lam eps η : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (hη_lt : η < a) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4)
    (hsub : Set.Icc (-η) η ⊆
      Set.Ioo (pertTime a lam eps (-odeDelta 2 a lam / 2))
        (pertTime a lam eps (odeDelta 2 a lam / 2)))
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) η) :
    0 < pertProfile a lam eps z :=
  radialProfile_pos_of_mem_ball hη_lt
    (fun _ ht ↦ le_pertMeridian_on_Ioo ha hlam heps heps_hi hsub ht) hz

/-- Smoothness `ContDiffOn ℝ ∞ (pertProfile a lam eps) (Metric.ball 0 η)` when `η < a` and
`[-η, η]` lies inside the domain of `pertMeridian a lam eps`. -/
theorem contDiffOn_pertProfile_ball {a lam eps η : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (hη_lt : η < a) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4)
    (hsub : Set.Icc (-η) η ⊆
      Set.Ioo (pertTime a lam eps (-odeDelta 2 a lam / 2))
        (pertTime a lam eps (odeDelta 2 a lam / 2))) :
    ContDiffOn ℝ ∞ (pertProfile a lam eps) (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) η) :=
  contDiffOn_radialProfile_ball (pertMeridian_contDiffOn_Ioo ha hlam heps heps_hi hsub)
    fun _ ht ↦ hη_lt.le.trans (le_pertMeridian_on_Ioo ha hlam heps heps_hi hsub ht)

/-- Classical relativistic optimal transport solution property
`IsSmoothOTSolution a lam (Metric.ball 0 η) (pertProfile a lam eps)` (`lem:perturbed(iii)`). -/
theorem isSmoothOTSolution_pertProfile_ball {a lam eps η : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < a) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4)
    (hsub : Set.Icc (-η) η ⊆
      Set.Ioo (pertTime a lam eps (-odeDelta 2 a lam / 2))
        (pertTime a lam eps (odeDelta 2 a lam / 2))) :
    IsSmoothOTSolution a lam (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) η)
      (pertProfile a lam eps) := by
  refine (isSmoothOTSolution_radialProfile_iff (by norm_num : 1 ≤ 2) hη_pos
    (pertMeridian_contDiffOn_Ioo ha hlam heps heps_hi hsub)
    (fun _ ht ↦ hη_lt.le.trans (le_pertMeridian_on_Ioo ha hlam heps heps_hi hsub ht))).2 ?_
  intro t ht
  have hode := (satisfiesMeridianODE_iff 2 a lam _ _).mp
    (satisfiesMeridianODE_pertMeridian ha hlam heps heps_hi) t
    (Set.Ioo_subset_Icc_self.trans hsub ht)
  simpa only [radialFactorProfile_def] using hode

private theorem zero_mem_pertTime_domain {a lam eps : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4) :
    (0 : ℝ) ∈ Set.Ioo (pertTime a lam eps (-odeDelta 2 a lam / 2))
      (pertTime a lam eps (odeDelta 2 a lam / 2)) := by
  have hδ := odeDelta_pos (by norm_num : 2 ≤ 2) ha hlam
  have hsol := isODESystemSolution_pertTime_pertRadius ha hlam heps heps_hi
  have hsm := strictMonoOn_pertTime ha hlam heps heps_hi
  have hneg_mem : -odeDelta 2 a lam / 2 ∈
      Set.Icc (-odeDelta 2 a lam / 2) (odeDelta 2 a lam / 2) := ⟨le_rfl, by linarith⟩
  have hzero_mem : (0 : ℝ) ∈
      Set.Icc (-odeDelta 2 a lam / 2) (odeDelta 2 a lam / 2) := ⟨by linarith, by linarith⟩
  have hpos_mem : odeDelta 2 a lam / 2 ∈
      Set.Icc (-odeDelta 2 a lam / 2) (odeDelta 2 a lam / 2) := ⟨by linarith, le_rfl⟩
  refine ⟨?_, ?_⟩
  · simpa [hsol.t_zero] using hsm hneg_mem hzero_mem (by linarith)
  · simpa [hsol.t_zero] using hsm hzero_mem hpos_mem (by linarith)

private theorem pertPhaseInv_at_zero {a lam eps : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4) :
    pertPhaseInv a lam eps 0 = 0 := by
  have hδ := odeDelta_pos (by norm_num : 2 ≤ 2) ha hlam
  have hsol := isODESystemSolution_pertTime_pertRadius ha hlam heps heps_hi
  have h := iccInv_apply (by linarith : -odeDelta 2 a lam / 2 < odeDelta 2 a lam / 2)
    (hsol.contDiffOn_t.continuousOn.mono fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (strictMonoOn_pertTime ha hlam heps heps_hi)
    (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈
      Set.Icc (-odeDelta 2 a lam / 2) (odeDelta 2 a lam / 2))
  simpa [pertPhaseInv_def, hsol.t_zero] using h

private theorem pertMeridian_contDiffAt_zero {a lam eps : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4) :
    ContDiffAt ℝ 2 (pertMeridian a lam eps) 0 :=
  ((contDiffOn_pertMeridian ha hlam heps heps_hi).contDiffAt
    (isOpen_Ioo.mem_nhds (zero_mem_pertTime_domain ha hlam heps heps_hi))).of_le (by simp)

private theorem pertMeridian_zero {a lam eps : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4) :
    pertMeridian a lam eps 0 = a + eps := by
  have hsol := isODESystemSolution_pertTime_pertRadius ha hlam heps heps_hi
  rw [pertMeridian_def, pertPhaseInv_at_zero ha hlam heps heps_hi, hsol.R_zero]

private theorem deriv_pertMeridian_zero {a lam eps : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4) :
    deriv (pertMeridian a lam eps) 0 = 0 := by
  rw [deriv_pertMeridian ha hlam heps heps_hi (zero_mem_pertTime_domain ha hlam heps heps_hi),
    pertPhaseInv_at_zero ha hlam heps heps_hi]

/-- Strict positivity of the trace of `otPDEMatrix a (pertProfile a lam eps) 0` at the origin,
selecting the $\Theta$ branch in `GraphCurvature`. -/
theorem otPDEMatrix_pertProfile_trace_zero_pos {a lam eps : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4) :
    0 < (otPDEMatrix a (pertProfile a lam eps) (0 : EuclideanSpace ℝ (Fin 2))).trace := by
  have hr_cd := pertMeridian_contDiffAt_zero ha hlam heps heps_hi
  have hr0 := pertMeridian_zero ha hlam heps heps_hi
  have hdr0 := deriv_pertMeridian_zero ha hlam heps heps_hi
  obtain ⟨_, hd2_pos⟩ := deriv_deriv_pertMeridian_zero ha hlam heps heps_hi
  rw [pertProfile_def, otPDEMatrix_radialProfile_trace_two_zero a hr_cd (by linarith),
    radialFactorProfile_def, deriv_radialShiftProfile a hr_cd, hr0, hdr0]
  have hae_pos : 0 < a + eps := by linarith
  have h1 : 0 < 1 - a / ((a + eps) * √(1 + 0 ^ 2)) := by
    have hdiv : a / ((a + eps) * √(1 + 0 ^ 2)) < 1 := by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_one,
        mul_one, div_lt_one hae_pos]
      linarith
    linarith
  have h2 : 0 < 1 + a * deriv (deriv (pertMeridian a lam eps)) 0 /
      (1 + (0 : ℝ) ^ 2) ^ ((3 : ℝ) / 2) := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.one_rpow,
      div_one]
    positivity
  linarith

/-- Smooth special Lagrangian curvature solution property (`lem:perturbed(iii)`):
for $\Theta \in (0, \pi/2)$, $a = \tan\Theta$, and $\lambda = 1 / \cos^2\Theta$,
`pertProfile a lam eps` solves the two-dimensional special Lagrangian curvature equation with
phase $\Theta$ on `Metric.ball 0 η`. -/
theorem isSmoothSLCESolution_pertProfile_ball {Θ eps η : ℝ}
    (hΘ : Θ ∈ Set.Ioo 0 (Real.pi / 2)) (hη_pos : 0 < η) (hη_lt : η < Real.tan Θ)
    (heps : 0 < eps)
    (heps_hi : eps ≤ Real.tan Θ * firstIntegralBound 2 (1 / Real.cos Θ ^ 2) / 4)
    (hsub : Set.Icc (-η) η ⊆
      Set.Ioo
        (pertTime (Real.tan Θ) (1 / Real.cos Θ ^ 2) eps
          (-odeDelta 2 (Real.tan Θ) (1 / Real.cos Θ ^ 2) / 2))
        (pertTime (Real.tan Θ) (1 / Real.cos Θ ^ 2) eps
          (odeDelta 2 (Real.tan Θ) (1 / Real.cos Θ ^ 2) / 2))) :
    IsSmoothSLCESolution Θ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) η)
      (pertProfile (Real.tan Θ) (1 / Real.cos Θ ^ 2) eps) := by
  have ha : 0 < Real.tan Θ := Real.tan_pos_of_pos_of_lt_pi_div_two hΘ.1 hΘ.2
  have hcos : 0 < Real.cos Θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hΘ.1, Real.pi_pos], hΘ.2⟩
  have hlam : 0 < 1 / Real.cos Θ ^ 2 := by positivity
  exact isSmoothSLCESolution_on_ball_of_isSmoothOTSolution_of_center_trace_pos hΘ 0 hη_pos
    (isSmoothOTSolution_pertProfile_ball ha hlam hη_pos hη_lt heps heps_hi hsub)
    (otPDEMatrix_pertProfile_trace_zero_pos ha hlam heps heps_hi)

/-! ### Center Hessian Blowup and Uniform $C^0$ Convergence (`thm:B`) -/

/-- Coordinate Hessian matrix of `pertProfile a lam eps` at the origin in dimension $n = 2$:
$D^2 u_\varepsilon(0) = \mathrm{diag}(-1 / (a + \varepsilon),\, t_\varepsilon'(0)^{-1})$. -/
theorem hessianMatrix_pertProfile_zero {a lam eps : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4) :
    hessianMatrix (pertProfile a lam eps) (0 : EuclideanSpace ℝ (Fin 2)) =
      Matrix.diagonal ![-1 / (a + eps), (deriv (pertTime a lam eps) 0)⁻¹] := by
  have hr_cd := pertMeridian_contDiffAt_zero ha hlam heps heps_hi
  have hr0 := pertMeridian_zero ha hlam heps heps_hi
  have hdr0 := deriv_pertMeridian_zero ha hlam heps heps_hi
  obtain ⟨hd2_eq, _⟩ := deriv_deriv_pertMeridian_zero ha hlam heps heps_hi
  rw [pertProfile_def,
    hessianMatrix_radialProfile_two_zero hr_cd (by linarith) hdr0, hr0, hd2_eq]

/-- Vanishing of the slope derivative `deriv (pertTime a lam eps) 0 → 0` as `ε → 0+`, implying
blowup of `hessianMatrix (pertProfile a lam eps) 0 1 1 = (deriv (pertTime a lam eps) 0)⁻¹ → +∞`. -/
theorem tendsto_deriv_pertTime_zero {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    Tendsto (fun eps ↦ deriv (pertTime a lam eps) 0) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  set B := a * firstIntegralBound 2 lam / 4
  have hb := firstIntegralBound_pos (by norm_num : 2 ≤ 2) hlam
  have hB_pos : 0 < B := by positivity
  have hzero_in : ∀ eps ∈ Set.Ioo 0 B,
      (0 : ℝ) ∈ Set.Ioo (-odeDelta 2 a lam) (odeDelta 2 a lam) := fun _ _ ↦
    ⟨neg_lt_zero.2 (odeDelta_pos (by norm_num : 2 ≤ 2) ha hlam),
      odeDelta_pos (by norm_num : 2 ≤ 2) ha hlam⟩
  have hlo : ∀ᶠ eps in nhdsWithin 0 (Set.Ioi 0), (0 : ℝ) ≤ deriv (pertTime a lam eps) 0 := by
    filter_upwards [Ioo_mem_nhdsGT hB_pos] with eps heps
    exact (pertTime_deriv_pos ha hlam heps.1 heps.2.le (hzero_in eps heps)).le
  have hhi : ∀ᶠ eps in nhdsWithin 0 (Set.Ioi 0),
      deriv (pertTime a lam eps) 0 ≤ (2 / lam) * eps := by
    filter_upwards [Ioo_mem_nhdsGT hB_pos] with eps heps
    have heps_pos : 0 < eps := heps.1
    have hsol := isODESystemSolution_pertTime_pertRadius ha hlam heps_pos heps.2.le
    have hA0_pos : 0 < pertInitA a eps := pertInitA_pos ha heps_pos
    have hA0_le_half : pertInitA a eps ≤ lam / 2 := by
      have h1 := pertInitA_le_quarter_bound ha hlam heps_pos heps.2.le
      have h2 : firstIntegralBound 2 lam ≤ lam / 2 := by
        rw [firstIntegralBound_def]; exact min_le_right _ _
      linarith
    have hA0_eps : pertInitA a eps ≤ eps / a := by
      rw [pertInitA_def]
      exact div_le_div_of_nonneg_left heps_pos.le ha (by linarith)
    have hrad0 : radialFactorOfRadius a 0 (pertRadius a lam eps 0) = pertInitA a eps := by
      rw [hsol.R_zero, radialFactorOfRadius_def]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_one,
        mul_one]
      have hae : a + eps ≠ 0 := by linarith
      rw [pertInitA_def, one_sub_div hae]
      ring
    rw [(hsol.hasDerivAt_t 0 (hzero_in eps heps)).deriv, odeTimeRHS_def, hrad0]
    simp only [Nat.reduceSub, pow_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, Real.one_rpow, mul_one]
    have hden_ge : lam / 2 ≤ lam - pertInitA a eps := by linarith
    calc
      a * pertInitA a eps / (lam - pertInitA a eps)
        ≤ a * pertInitA a eps / (lam / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = (2 * a / lam) * pertInitA a eps := by field_simp [hlam.ne']
      _ ≤ (2 * a / lam) * (eps / a) := mul_le_mul_of_nonneg_left hA0_eps (by positivity)
      _ = (2 / lam) * eps := by field_simp [ha.ne']
  have hlim_hi : Tendsto (fun eps : ℝ ↦ (2 / lam) * eps) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hid : Tendsto (fun eps : ℝ ↦ eps) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hid.const_mul (2 / lam)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi hlo hhi

/-- Uniform convergence `pertProfile a lam (eps_seq j) → singularProfile 2 a lam` on
`Metric.ball 0 η` for any sequence `eps_seq : ℕ → ℝ` in `(0, eps₀)` tending to `0`. -/
theorem tendstoUniformlyOn_pertProfile_seq_ball {a lam η : ℝ}
    (ha : 0 < a) (hlam : 0 < lam)
    (hη_pos : 0 < η) (hη_lt_T : η < odeTimeBound 2 a lam) (hη_lt_a : η < a)
    {eps₀ : ℝ} (heps₀_mem : eps₀ ∈ Set.Ioo 0 (a * firstIntegralBound 2 lam / 4))
    (heps₀_sub : ∀ eps ∈ Set.Ioo 0 eps₀,
      Set.Icc (-η) η ⊆
        Set.Ioo (pertTime a lam eps (-odeDelta 2 a lam / 2))
          (pertTime a lam eps (odeDelta 2 a lam / 2)))
    {eps_seq : ℕ → ℝ} (heps_mem : ∀ j : ℕ, eps_seq j ∈ Set.Ioo 0 eps₀)
    (heps_tendsto : Tendsto eps_seq atTop (nhdsWithin 0 (Set.Ioi 0))) :
    TendstoUniformlyOn (fun j z ↦ pertProfile a lam (eps_seq j) z) (singularProfile 2 a lam)
      atTop (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) η) := by
  rw [singularProfile_def]
  refine tendstoUniformlyOn_radialProfile hη_pos hη_lt_a
    (fun j t ht ↦ ?_)
    (fun t ht ↦ le_singularMeridian (t := t) (by norm_num : 2 ≤ 2) ha hlam
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      heps_tendsto.eventually (Metric.tendstoUniformlyOn_iff.mp
        (tendstoUniformlyOn_pertMeridian ha hlam hη_pos hη_lt_T) ε hε))
  have hj := heps_mem j
  exact le_pertMeridian ha hlam hj.1 (hj.2.le.trans heps₀_mem.2.le) (heps₀_sub (eps_seq j) hj ht)

/-- **Theorem B (`thm:B`, `ℕ`-indexed form).** For every phase $\Theta \in (0, \pi/2)$, there exist
an open ball $B_\eta(0) \subset \mathbb{R}^2$ ($\eta > 0$), a sequence $(u_j)_{j \in \mathbb{N}}$ of
smooth graphical solutions of the special Lagrangian curvature equation with phase $\Theta$ on
$B_\eta(0)$, and a limit function $u_\infty : \mathbb{R}^2 \to \mathbb{R}$ such that:
1. $u_j \to u_\infty$ uniformly on $B_\eta(0)$ as $j \to \infty$;
2. $u_\infty \in C^{1, 1/3}(B_\eta(0))$, whereas $u_\infty \notin C^{1, \beta}(B_\eta(0))$ for every
   $\beta > 1/3$;
3. $(u_j)_{j \in \mathbb{N}}$ is uniformly bounded in $C^0(B_\eta(0))$ while the vertical second
   derivative $(D^2 u_j(0))_{1,1} \to +\infty$ as $j \to \infty$ (ruling out any pure interior
   curvature estimate). -/
theorem exists_smoothSLCESolution_seq_tendstoUniformlyOn_exact_holder {Θ : ℝ}
    (hΘ : Θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ∃ η > 0, ∃ (u : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ) (u_inf : EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ j : ℕ, IsSmoothSLCESolution Θ (Metric.ball 0 η) (u j)) ∧
        TendstoUniformlyOn u u_inf atTop (Metric.ball 0 η) ∧
        IsC1HolderOn ((1 : ℝ) / 3) (Metric.ball 0 η) u_inf ∧
        (∀ β : ℝ, (1 : ℝ) / 3 < β → ¬ IsC1HolderOn β (Metric.ball 0 η) u_inf) ∧
        (∃ M : ℝ, ∀ j : ℕ, ∀ z ∈ Metric.ball 0 η, |u j z| ≤ M) ∧
        Tendsto (fun j ↦ hessianMatrix (u j) 0 1 1) atTop atTop := by
  have ha : 0 < Real.tan Θ := Real.tan_pos_of_pos_of_lt_pi_div_two hΘ.1 hΘ.2
  have hcos : 0 < Real.cos Θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hΘ.1, Real.pi_pos], hΘ.2⟩
  set a : ℝ := Real.tan Θ
  set lam : ℝ := 1 / Real.cos Θ ^ 2
  have hlam : 0 < lam := by positivity
  set η : ℝ := singularRadius 2 a lam
  have hη_pos : 0 < η := singularRadius_pos (by norm_num : 2 ≤ 2) ha hlam
  have hη_lt_T : η < odeTimeBound 2 a lam :=
    singularRadius_lt_odeTimeBound (by norm_num : 2 ≤ 2) ha hlam
  have hη_lt_a : η < a := by
    linarith [singularRadius_lt_eighth_a (by norm_num : 2 ≤ 2) ha hlam]
  obtain ⟨eps₀, heps₀_mem, heps₀_sub⟩ := exists_pert_domain_inclusion ha hlam hη_pos hη_lt_T
  let eps_seq : ℕ → ℝ := fun j ↦ eps₀ / (2 : ℝ) ^ (j + 1)
  have heps_seq_mem : ∀ j : ℕ, eps_seq j ∈ Set.Ioo 0 eps₀ := fun j ↦ by
    have hp : (1 : ℝ) < (2 : ℝ) ^ (j + 1) :=
      one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero j)
    refine ⟨div_pos heps₀_mem.1 (by positivity), div_lt_self heps₀_mem.1 hp⟩
  have heps_seq_tendsto : Tendsto eps_seq atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun j ↦ (heps_seq_mem j).1⟩
    have hpow : Tendsto (fun j : ℕ ↦ ((1 : ℝ) / 2) ^ (j + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have hmul := hpow.const_mul eps₀
    rw [mul_zero] at hmul
    refine hmul.congr fun j ↦ ?_
    simp [eps_seq, div_eq_mul_inv, inv_pow]
  let u : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun j ↦ pertProfile a lam (eps_seq j)
  let u_inf : EuclideanSpace ℝ (Fin 2) → ℝ := singularProfile 2 a lam
  have hslce : ∀ j : ℕ, IsSmoothSLCESolution Θ (Metric.ball 0 η) (u j) := fun j ↦ by
    have hj := heps_seq_mem j
    exact isSmoothSLCESolution_pertProfile_ball hΘ hη_pos hη_lt_a hj.1
      (hj.2.le.trans heps₀_mem.2.le) (heps₀_sub (eps_seq j) hj)
  have hunif : TendstoUniformlyOn u u_inf atTop (Metric.ball 0 η) :=
    tendstoUniformlyOn_pertProfile_seq_ball ha hlam hη_pos hη_lt_T hη_lt_a
      heps₀_mem heps₀_sub heps_seq_mem heps_seq_tendsto
  have hholder : IsC1HolderOn ((1 : ℝ) / 3) (Metric.ball 0 η) u_inf := by
    have h := isC1HolderOn_singularProfile (by norm_num : 2 ≤ 2) ha hlam
    norm_num at h
    exact h
  have hnot_holder : ∀ β : ℝ, (1 : ℝ) / 3 < β → ¬ IsC1HolderOn β (Metric.ball 0 η) u_inf := by
    intro β hβ
    exact not_isC1HolderOn_singularProfile (by norm_num : 2 ≤ 2) ha hlam (by norm_num; exact hβ)
  have hbdd : ∃ M : ℝ, ∀ j : ℕ, ∀ z ∈ Metric.ball 0 η, |u j z| ≤ M := by
    refine ⟨2 * a, fun j z hz ↦ ?_⟩
    have hj := heps_seq_mem j
    have heps_hi : eps_seq j ≤ a * firstIntegralBound 2 lam / 4 :=
      hj.2.le.trans heps₀_mem.2.le
    have hpos_u := pertProfile_pos_on_ball ha hlam hη_lt_a hj.1 heps_hi
      (heps₀_sub (eps_seq j) hj) hz
    rw [abs_of_pos hpos_u, pertProfile_apply, radialProfile_def]
    have ht_mem : timeCoord z ∈ Set.Ioo (-η) η := timeCoord_mem_Ioo_of_mem_ball hz
    have ht_pert := heps₀_sub (eps_seq j) hj (Set.Ioo_subset_Icc_self ht_mem)
    set s := pertPhaseInv a lam (eps_seq j) (timeCoord z)
    have hδ := odeDelta_pos (by norm_num : 2 ≤ 2) ha hlam
    have hs_mem : s ∈ Set.Ioo (-odeDelta 2 a lam / 2) (odeDelta 2 a lam / 2) := by
      dsimp only [s]
      rw [pertPhaseInv_def]
      have hsol := isODESystemSolution_pertTime_pertRadius ha hlam hj.1 heps_hi
      exact iccInv_mem_Ioo (by linarith : -odeDelta 2 a lam / 2 < odeDelta 2 a lam / 2)
        (hsol.contDiffOn_t.continuousOn.mono fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
        (strictMonoOn_pertTime ha hlam hj.1 heps_hi) ht_pert
    have hs_abs : |s| ≤ 2 * odeDelta 2 a lam :=
      abs_le.2 ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
    have hb_le := firstIntegralBound_le_sixth (by norm_num : 2 ≤ 2) lam
    have hA_hi : pertScriptA a lam (eps_seq j) s ≤ firstIntegralBound 2 lam / 2 := by
      rw [pertScriptA_def]
      exact (genScriptA_bounds (by norm_num : 2 ≤ 2) hlam (pertInitA_pos ha hj.1).le
        (pertInitA_le_quarter_bound ha hlam hj.1 heps_hi) hs_abs).2
    have h1A : (1 : ℝ) / 2 ≤ 1 - pertScriptA a lam (eps_seq j) s := by linarith
    have hsq_ge : 1 ≤ √(1 + s ^ 2) := Real.one_le_sqrt.2 (by linarith [sq_nonneg s])
    have hden_ge : (1 : ℝ) / 2 ≤
        (1 - pertScriptA a lam (eps_seq j) s) * √(1 + s ^ 2) := by
      calc
        (1 : ℝ) / 2 = (1 / 2) * 1 := by ring
        _ ≤ (1 - pertScriptA a lam (eps_seq j) s) * √(1 + s ^ 2) := by gcongr
    have hr_le : pertMeridian a lam (eps_seq j) (timeCoord z) ≤ 2 * a := by
      rw [pertMeridian_def, pertRadius_def, genRadius_def, ← pertScriptA_def]
      calc
        a / ((1 - pertScriptA a lam (eps_seq j) s) * √(1 + s ^ 2))
          ≤ a / ((1 : ℝ) / 2) := div_le_div_of_nonneg_left ha.le (by norm_num) hden_ge
        _ = 2 * a := by ring
    have hr_nn : 0 ≤ pertMeridian a lam (eps_seq j) (timeCoord z) :=
      ha.le.trans (le_pertMeridian ha hlam hj.1 heps_hi ht_pert)
    calc
      √(pertMeridian a lam (eps_seq j) (timeCoord z) ^ 2 - ‖spatialPart z‖ ^ 2)
        ≤ √(pertMeridian a lam (eps_seq j) (timeCoord z) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖spatialPart z‖])
      _ = pertMeridian a lam (eps_seq j) (timeCoord z) := Real.sqrt_sq hr_nn
      _ ≤ 2 * a := hr_le
  have hhess_blowup : Tendsto (fun j ↦ hessianMatrix (u j) 0 1 1) atTop atTop := by
    have hδ := odeDelta_pos (by norm_num : 2 ≤ 2) ha hlam
    have h0_in : (0 : ℝ) ∈ Set.Ioo (-odeDelta 2 a lam) (odeDelta 2 a lam) :=
      ⟨by linarith, hδ⟩
    have hdt_lim : Tendsto (fun j ↦ deriv (pertTime a lam (eps_seq j)) 0) atTop
        (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(tendsto_deriv_pertTime_zero ha hlam).comp heps_seq_tendsto,
        Filter.Eventually.of_forall fun j ↦ ?_⟩
      have hj := heps_seq_mem j
      exact pertTime_deriv_pos ha hlam hj.1 (hj.2.le.trans heps₀_mem.2.le) h0_in
    have hinv_lim := tendsto_inv_nhdsGT_zero.comp hdt_lim
    refine hinv_lim.congr fun j ↦ ?_
    have hj := heps_seq_mem j
    dsimp only [Function.comp_def, u]
    rw [hessianMatrix_pertProfile_zero ha hlam hj.1 (hj.2.le.trans heps₀_mem.2.le)]
    simp
  exact ⟨η, hη_pos, u, u_inf, hslce, hunif, hholder, hnot_holder, hbdd, hhess_blowup⟩

/-- **Theorem B (`thm:B`, `j ≥ 1`-indexed form).** For every phase $\Theta \in (0, \pi/2)$, there
exist an open ball $B_\eta(0) \subset \mathbb{R}^2$ ($\eta > 0$), a sequence $(u_j)_{j \ge 1}$ of
smooth graphical solutions of the special Lagrangian curvature equation with phase $\Theta$ on
$B_\eta(0)$, and a limit function $u_\infty : \mathbb{R}^2 \to \mathbb{R}$ such that $u_j \to
u_\infty$ uniformly on $B_\eta(0)$ as $j \to \infty$ and $u_\infty \in C^{1,1/3}(B_\eta(0))$
whereas $u_\infty \notin C^{1,\beta}(B_\eta(0))$ for every $\beta > 1/3$. -/
theorem exists_smoothSLCESolution_seq_ge_one_tendstoUniformlyOn_exact_holder {Θ : ℝ}
    (hΘ : Θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ∃ η > 0, ∃ (u : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ) (u_inf : EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ j : ℕ, 1 ≤ j → IsSmoothSLCESolution Θ (Metric.ball 0 η) (u j)) ∧
        TendstoUniformlyOn u u_inf atTop (Metric.ball 0 η) ∧
        IsC1HolderOn ((1 : ℝ) / 3) (Metric.ball 0 η) u_inf ∧
        ∀ β : ℝ, (1 : ℝ) / 3 < β → ¬ IsC1HolderOn β (Metric.ball 0 η) u_inf := by
  obtain ⟨η, hη_pos, u₀, u_inf, hslce₀, hunif₀, hholder, hnot_holder, _, _⟩ :=
    exists_smoothSLCESolution_seq_tendstoUniformlyOn_exact_holder hΘ
  refine ⟨η, hη_pos, fun j ↦ u₀ (j - 1), u_inf, fun j _ ↦ hslce₀ (j - 1), ?_, hholder,
    hnot_holder⟩
  rw [Metric.tendstoUniformlyOn_iff] at hunif₀ ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hunif₀ ε hε)
  exact Filter.eventually_atTop.mpr ⟨N + 1, fun j hj ↦ hN (j - 1) (by omega)⟩

end Papers.arxiv_2607_26970
