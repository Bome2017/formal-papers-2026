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

public import Papers.arxiv_2607_26970.AutonomousSystem
public import Papers.arxiv_2607_26970.SingularAndPerturbedODE

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.UniformSpace.Compact

/-!
# Perturbed Autonomous ODE System and Uniform Convergence to the Singular Meridian

This module constructs the smooth $\varepsilon$-perturbed autonomous ordinary differential equation
trajectories $(t_\varepsilon, R_\varepsilon)$ with displaced initial radius $R_\varepsilon(0) = a +
\varepsilon$ in dimension $n = 2$, establishes strict positivity of $\mathcal{A}_\varepsilon$,
strict monotonicity and $C^\infty$ invertibility of $t_\varepsilon$, the scalar second-order
meridian equation for $r_\varepsilon = R_\varepsilon \circ s_\varepsilon$, and uniform convergence
$r_\varepsilon \to r$ on compact subintervals $[-\eta, \eta] \subset (-T, T)$ as $\varepsilon \to
0^+$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_26970.pertInitA`, `Papers.arxiv_2607_26970.pertScriptA`,
  `Papers.arxiv_2607_26970.pertRadius`, `Papers.arxiv_2607_26970.pertTime`,
  `Papers.arxiv_2607_26970.pertPhaseInv`, `Papers.arxiv_2607_26970.pertMeridian`: the
  perturbed initial radial factor $\varepsilon / (a + \varepsilon)$, slope-parametrized ODE
  trajectories, inverse phase $s_\varepsilon(t)$, and smooth perturbed meridian $r_\varepsilon(t)$.
* `Papers.arxiv_2607_26970.isODESystemSolution_pertTime_pertRadius`,
  `Papers.arxiv_2607_26970.pertScriptA_pos`, `Papers.arxiv_2607_26970.pertTime_deriv_pos`,
  `Papers.arxiv_2607_26970.strictMonoOn_pertTime`,
  `Papers.arxiv_2607_26970.contDiffOn_pertPhaseInv`,
  `Papers.arxiv_2607_26970.contDiffOn_pertMeridian`,
  `Papers.arxiv_2607_26970.le_pertMeridian`,
  `Papers.arxiv_2607_26970.deriv_deriv_pertMeridian_zero`,
  `Papers.arxiv_2607_26970.satisfiesMeridianODE_pertMeridian`: smoothness, strict positivity,
  monotonicity, and scalar meridian ODE properties for the perturbed trajectories.
* `Papers.arxiv_2607_26970.pertScriptA_sub_odeScriptA_bound`,
  `Papers.arxiv_2607_26970.pertRadius_sub_odeRadius_bound`,
  `Papers.arxiv_2607_26970.pertTime_sub_odeTime_bound`,
  `Papers.arxiv_2607_26970.exists_pert_domain_inclusion`,
  `Papers.arxiv_2607_26970.tendstoUniformlyOn_pertMeridian`: quantitative $O(\varepsilon)$
  continuous-dependence bounds and uniform convergence $r_\varepsilon \to r$ on $[-\eta, \eta]$.

## Source correspondence

* Section 4: `pertInitA`, `pertScriptA`,
  `pertRadius`, `pertTime`, `isODESystemSolution_pertTime_pertRadius`.
* Section 4 (`\label{lem:perturbed}`(i)–(iii)): `pertScriptA_pos`, `pertTime_deriv_pos`,
  `strictMonoOn_pertTime`, `contDiffOn_pertPhaseInv`, `contDiffOn_pertMeridian`,
  `le_pertMeridian`, `deriv_deriv_pertMeridian_zero`, `satisfiesMeridianODE_pertMeridian`,
  `exists_pert_domain_inclusion`.
* Section 4 (Proof of Theorem `\ref{thm:B}` uniform meridian limit):
  `pertScriptA_sub_odeScriptA_bound`, `pertRadius_sub_odeRadius_bound`,
  `pertTime_sub_odeTime_bound`, `tendstoUniformlyOn_pertMeridian`.
-/

public section

noncomputable section

open scoped ContDiff Topology

namespace Papers.arxiv_2607_26970

/-! ### Perturbed initial condition and ODE trajectories (`n = 2`, `R_ε(0) = a + ε`) -/

/-- Perturbed initial radial contraction factor `𝒜_ε(0) = ε / (a + ε)` corresponding to
`R_ε(0) = a + ε`. -/
def pertInitA (a eps : ℝ) : ℝ :=
  eps / (a + eps)

/-- Definitional unfolding lemma for `pertInitA`. -/
theorem pertInitA_def (a eps : ℝ) :
    pertInitA a eps = eps / (a + eps) := by rfl

/-- Strict positivity of `pertInitA a eps` for `0 < a` and `0 < eps`. -/
theorem pertInitA_pos {a eps : ℝ} (ha : 0 < a) (heps : 0 < eps) :
    0 < pertInitA a eps :=
  div_pos heps (by linarith)

/-- Strict upper bound `pertInitA a eps < 1` for `0 < a` and `0 < eps`. -/
theorem pertInitA_lt_one {a eps : ℝ} (ha : 0 < a) (heps : 0 < eps) :
    pertInitA a eps < 1 := by
  rw [pertInitA_def, div_lt_one (by linarith)]
  linarith

/-- Identity `a / (1 - pertInitA a eps) = a + eps` recovering the displaced initial radius. -/
theorem div_one_sub_pertInitA {a eps : ℝ} (ha : 0 < a) (heps : 0 < eps) :
    a / (1 - pertInitA a eps) = a + eps := by
  have hae : a + eps ≠ 0 := by linarith
  rw [pertInitA_def, one_sub_div hae, add_sub_cancel_right, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ ha.ne']

/-- Upper bound `pertInitA a eps ≤ firstIntegralBound 2 lam / 4` when
`eps ≤ a * firstIntegralBound 2 lam / 4`. -/
theorem pertInitA_le_quarter_bound {a lam eps : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    (heps : 0 < eps) (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4) :
    pertInitA a eps ≤ firstIntegralBound 2 lam / 4 := by
  have hb := firstIntegralBound_pos (by norm_num : 2 ≤ 2) hlam
  rw [pertInitA_def]
  calc
    eps / (a + eps) ≤ (a * firstIntegralBound 2 lam / 4) / (a + eps) :=
      div_le_div_of_nonneg_right heps_hi (by linarith)
    _ ≤ (a * firstIntegralBound 2 lam / 4) / a :=
      div_le_div_of_nonneg_left (by positivity) ha (by linarith)
    _ = firstIntegralBound 2 lam / 4 := by field_simp [ha.ne']

private theorem pertInitA_le_eps_div_a {a eps : ℝ} (ha : 0 < a) (heps : 0 ≤ eps) :
    pertInitA a eps ≤ eps / a := by
  rw [pertInitA_def]
  exact div_le_div_of_nonneg_left heps ha (by linarith)

/-- Perturbed radial contraction factor `𝒜_ε(s)` in dimension `n = 2`. -/
def pertScriptA (a lam eps s : ℝ) : ℝ :=
  genScriptA 2 lam (pertInitA a eps) s

/-- Definitional unfolding lemma for `pertScriptA`. -/
theorem pertScriptA_def (a lam eps s : ℝ) :
    pertScriptA a lam eps s = genScriptA 2 lam (pertInitA a eps) s := by rfl

/-- Perturbed radius trajectory `R_ε(s)` in dimension `n = 2`. -/
def pertRadius (a lam eps : ℝ) : ℝ → ℝ :=
  genRadius 2 a lam (pertInitA a eps)

/-- Definitional unfolding lemma for `pertRadius`. -/
theorem pertRadius_def (a lam eps : ℝ) :
    pertRadius a lam eps = genRadius 2 a lam (pertInitA a eps) := by rfl

/-- Perturbed time trajectory `t_ε(s)` in dimension `n = 2`. -/
def pertTime (a lam eps : ℝ) : ℝ → ℝ :=
  genTime 2 a lam (pertInitA a eps)

/-- Definitional unfolding lemma for `pertTime`. -/
theorem pertTime_def (a lam eps : ℝ) :
    pertTime a lam eps = genTime 2 a lam (pertInitA a eps) := by rfl

/-- Inverse slope function `s_ε(t)` inverting `pertTime a lam eps` on
`[-odeDelta 2 a lam / 2, odeDelta 2 a lam / 2]`. -/
def pertPhaseInv (a lam eps : ℝ) : ℝ → ℝ :=
  iccInv (pertTime a lam eps) (-odeDelta 2 a lam / 2) (odeDelta 2 a lam / 2)

/-- Definitional unfolding lemma for `pertPhaseInv`. -/
theorem pertPhaseInv_def (a lam eps : ℝ) :
    pertPhaseInv a lam eps =
      iccInv (pertTime a lam eps) (-odeDelta 2 a lam / 2) (odeDelta 2 a lam / 2) := by rfl

/-- Smooth perturbed meridian `r_ε(t) = R_ε(s_ε(t))` in dimension `n = 2`. -/
def pertMeridian (a lam eps t : ℝ) : ℝ :=
  pertRadius a lam eps (pertPhaseInv a lam eps t)

/-- Definitional unfolding lemma for `pertMeridian`. -/
theorem pertMeridian_def (a lam eps t : ℝ) :
    pertMeridian a lam eps t = pertRadius a lam eps (pertPhaseInv a lam eps t) := by rfl

/-! ### Smoothness, strict positivity, monotonicity, and scalar ODE for `r_ε` -/

/-- The perturbed trajectories `(pertTime a lam eps, pertRadius a lam eps)` solve the autonomous
ODE system in dimension `n = 2` with initial radius `R_ε(0) = a + eps`. -/
theorem isODESystemSolution_pertTime_pertRadius {a lam eps : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4) :
    IsODESystemSolution 2 a lam (a + eps) (odeDelta 2 a lam)
      (pertTime a lam eps) (pertRadius a lam eps) := by
  have hgen := isODESystemSolution_gen (by norm_num : 2 ≤ 2) ha hlam
    (pertInitA_pos ha heps).le (pertInitA_le_quarter_bound ha hlam heps heps_hi)
  rw [div_one_sub_pertInitA ha heps] at hgen
  simpa only [pertTime_def, pertRadius_def] using hgen

/-- Strict positivity `0 < pertScriptA a lam eps s` for `|s| ≤ 2 * odeDelta 2 a lam`. -/
theorem pertScriptA_pos {a lam eps s : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4)
    (hs : |s| ≤ 2 * odeDelta 2 a lam) :
    0 < pertScriptA a lam eps s :=
  (pertInitA_pos ha heps).trans_le
    (genScriptA_bounds (by norm_num : 2 ≤ 2) hlam
      (pertInitA_pos ha heps).le (pertInitA_le_quarter_bound ha hlam heps heps_hi) hs).1

private theorem radialFactor_pertRadius {a lam eps s : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    radialFactorOfRadius a s (pertRadius a lam eps s) = pertScriptA a lam eps s :=
  radialFactor_genRadius (by norm_num : 2 ≤ 2) ha hlam

/-- Strict positivity `0 < deriv (pertTime a lam eps) s` everywhere on
`(-odeDelta 2 a lam, odeDelta 2 a lam)`, including at `s = 0`. -/
theorem pertTime_deriv_pos {a lam eps s : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4)
    (hs : s ∈ Set.Ioo (-odeDelta 2 a lam) (odeDelta 2 a lam)) :
    0 < deriv (pertTime a lam eps) s := by
  have hδ := odeDelta_pos (by norm_num : 2 ≤ 2) ha hlam
  have hsol := isODESystemSolution_pertTime_pertRadius ha hlam heps heps_hi
  have hs_abs : |s| ≤ 2 * odeDelta 2 a lam := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hA_pos : 0 < pertScriptA a lam eps s := pertScriptA_pos ha hlam heps heps_hi hs_abs
  have hA_den : 0 < lam - pertScriptA a lam eps s ^ (2 - 1) :=
    (genScriptA_deriv_pos (by norm_num : 2 ≤ 2) hlam).1
  have hsq : 0 < (1 + s ^ 2) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  rw [(hsol.hasDerivAt_t s hs).deriv, odeTimeRHS_def, radialFactor_pertRadius ha hlam]
  positivity

private theorem pertTime_continuousOn_half {a lam eps : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4) :
    ContinuousOn (pertTime a lam eps)
      (Set.Icc (-odeDelta 2 a lam / 2) (odeDelta 2 a lam / 2)) := by
  have hδ := odeDelta_pos (by norm_num : 2 ≤ 2) ha hlam
  have hsol := isODESystemSolution_pertTime_pertRadius ha hlam heps heps_hi
  exact hsol.contDiffOn_t.continuousOn.mono fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Strict monotonicity of `pertTime a lam eps` on
`[-odeDelta 2 a lam / 2, odeDelta 2 a lam / 2]`. -/
theorem strictMonoOn_pertTime {a lam eps : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4) :
    StrictMonoOn (pertTime a lam eps)
      (Set.Icc (-odeDelta 2 a lam / 2) (odeDelta 2 a lam / 2)) := by
  have hδ := odeDelta_pos (by norm_num : 2 ≤ 2) ha hlam
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (pertTime_continuousOn_half ha hlam heps heps_hi)
  intro s hs
  rw [interior_Icc] at hs
  exact pertTime_deriv_pos ha hlam heps heps_hi ⟨by linarith [hs.1], by linarith [hs.2]⟩

private theorem pertPhaseInv_mem_Ioo {a lam eps t : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4)
    (ht : t ∈ Set.Ioo (pertTime a lam eps (-odeDelta 2 a lam / 2))
      (pertTime a lam eps (odeDelta 2 a lam / 2))) :
    pertPhaseInv a lam eps t ∈ Set.Ioo (-odeDelta 2 a lam / 2) (odeDelta 2 a lam / 2) := by
  have hδ := odeDelta_pos (by norm_num : 2 ≤ 2) ha hlam
  exact iccInv_mem_Ioo (by linarith : -odeDelta 2 a lam / 2 < odeDelta 2 a lam / 2)
    (pertTime_continuousOn_half ha hlam heps heps_hi)
    (strictMonoOn_pertTime ha hlam heps heps_hi) ht

private theorem pertPhaseInv_mem_Ioo_delta {a lam eps t : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4)
    (ht : t ∈ Set.Ioo (pertTime a lam eps (-odeDelta 2 a lam / 2))
      (pertTime a lam eps (odeDelta 2 a lam / 2))) :
    pertPhaseInv a lam eps t ∈ Set.Ioo (-odeDelta 2 a lam) (odeDelta 2 a lam) := by
  have hδ := odeDelta_pos (by norm_num : 2 ≤ 2) ha hlam
  have hs_mem := pertPhaseInv_mem_Ioo ha hlam heps heps_hi ht
  exact ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩

private theorem pertPhaseInv_zero {a lam eps : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4) :
    pertPhaseInv a lam eps 0 = 0 := by
  have hδ := odeDelta_pos (by norm_num : 2 ≤ 2) ha hlam
  have hsol := isODESystemSolution_pertTime_pertRadius ha hlam heps heps_hi
  have h := iccInv_apply (by linarith : -odeDelta 2 a lam / 2 < odeDelta 2 a lam / 2)
    (pertTime_continuousOn_half ha hlam heps heps_hi)
    (strictMonoOn_pertTime ha hlam heps heps_hi)
    (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Icc (-odeDelta 2 a lam / 2) (odeDelta 2 a lam / 2))
  simpa [pertPhaseInv_def, hsol.t_zero] using h

/-- Derivative formula
`HasDerivAt (pertPhaseInv a lam eps) (deriv (pertTime ...) (pertPhaseInv ...) t)⁻¹ t`
on `(pertTime (-δ/2), pertTime (δ/2))`. -/
theorem hasDerivAt_pertPhaseInv {a lam eps t : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4)
    (ht : t ∈ Set.Ioo (pertTime a lam eps (-odeDelta 2 a lam / 2))
      (pertTime a lam eps (odeDelta 2 a lam / 2))) :
    HasDerivAt (pertPhaseInv a lam eps)
      (deriv (pertTime a lam eps) (pertPhaseInv a lam eps t))⁻¹ t := by
  have hδ := odeDelta_pos (by norm_num : 2 ≤ 2) ha hlam
  have hs_full := pertPhaseInv_mem_Ioo_delta ha hlam heps heps_hi ht
  have hd_t := (isODESystemSolution_pertTime_pertRadius ha hlam heps heps_hi).hasDerivAt_t
    (pertPhaseInv a lam eps t) hs_full
  have hd_t' : HasDerivAt (pertTime a lam eps)
      (deriv (pertTime a lam eps) (pertPhaseInv a lam eps t)) (pertPhaseInv a lam eps t) := by
    rw [hd_t.deriv]; exact hd_t
  exact hasDerivAt_iccInv (by linarith : -odeDelta 2 a lam / 2 < odeDelta 2 a lam / 2)
    (pertTime_continuousOn_half ha hlam heps heps_hi)
    (strictMonoOn_pertTime ha hlam heps heps_hi) ht hd_t'
    (pertTime_deriv_pos ha hlam heps heps_hi hs_full).ne'

/-- `pertPhaseInv a lam eps` is `C^∞` on `(pertTime a lam eps (-δ/2), pertTime a lam eps (δ/2))`. -/
theorem contDiffOn_pertPhaseInv {a lam eps : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4) :
    ContDiffOn ℝ ∞ (pertPhaseInv a lam eps)
      (Set.Ioo (pertTime a lam eps (-odeDelta 2 a lam / 2))
        (pertTime a lam eps (odeDelta 2 a lam / 2))) := by
  have hδ := odeDelta_pos (by norm_num : 2 ≤ 2) ha hlam
  have hsol := isODESystemSolution_pertTime_pertRadius ha hlam heps heps_hi
  intro t ht
  have hs_full := pertPhaseInv_mem_Ioo_delta ha hlam heps heps_hi ht
  have hd_t := hsol.hasDerivAt_t (pertPhaseInv a lam eps t) hs_full
  have hd_t' : HasDerivAt (pertTime a lam eps)
      (deriv (pertTime a lam eps) (pertPhaseInv a lam eps t)) (pertPhaseInv a lam eps t) := by
    rw [hd_t.deriv]; exact hd_t
  have hcd_t := hsol.contDiffOn_t.contDiffAt (isOpen_Ioo.mem_nhds hs_full)
  exact (contDiffAt_iccInv (by linarith : -odeDelta 2 a lam / 2 < odeDelta 2 a lam / 2)
    (pertTime_continuousOn_half ha hlam heps heps_hi)
    (strictMonoOn_pertTime ha hlam heps heps_hi) ht hd_t'
    (pertTime_deriv_pos ha hlam heps heps_hi hs_full).ne' hcd_t).contDiffWithinAt

/-- Derivative formula `HasDerivAt (pertMeridian a lam eps) (pertPhaseInv a lam eps t) t` on
`(pertTime (-δ/2), pertTime (δ/2))`. -/
theorem hasDerivAt_pertMeridian {a lam eps t : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4)
    (ht : t ∈ Set.Ioo (pertTime a lam eps (-odeDelta 2 a lam / 2))
      (pertTime a lam eps (odeDelta 2 a lam / 2))) :
    HasDerivAt (pertMeridian a lam eps) (pertPhaseInv a lam eps t) t := by
  have hsol := isODESystemSolution_pertTime_pertRadius ha hlam heps heps_hi
  have hs_full := pertPhaseInv_mem_Ioo_delta ha hlam heps heps_hi ht
  have hdt_pos := pertTime_deriv_pos ha hlam heps heps_hi hs_full
  have hd_R := hsol.hasDerivAt_R (pertPhaseInv a lam eps t) hs_full
  have hcomp := hd_R.comp t (hasDerivAt_pertPhaseInv ha hlam heps heps_hi ht)
  have hrhs_ne : odeTimeRHS 2 a lam (pertPhaseInv a lam eps t)
      (pertRadius a lam eps (pertPhaseInv a lam eps t)) ≠ 0 := by
    rw [← (hsol.hasDerivAt_t (pertPhaseInv a lam eps t) hs_full).deriv]
    exact hdt_pos.ne'
  have hmer_eq : pertMeridian a lam eps = pertRadius a lam eps ∘ pertPhaseInv a lam eps :=
    funext fun _ ↦ rfl
  rw [hmer_eq]
  convert hcomp using 1
  rw [(hsol.hasDerivAt_t (pertPhaseInv a lam eps t) hs_full).deriv]
  field_simp [hrhs_ne]

/-- Exact derivative identity `deriv (pertMeridian a lam eps) t = pertPhaseInv a lam eps t`. -/
theorem deriv_pertMeridian {a lam eps t : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4)
    (ht : t ∈ Set.Ioo (pertTime a lam eps (-odeDelta 2 a lam / 2))
      (pertTime a lam eps (odeDelta 2 a lam / 2))) :
    deriv (pertMeridian a lam eps) t = pertPhaseInv a lam eps t :=
  (hasDerivAt_pertMeridian ha hlam heps heps_hi ht).deriv

/-- `pertMeridian a lam eps` is `C^∞` on `(pertTime a lam eps (-δ/2), pertTime a lam eps (δ/2))`. -/
theorem contDiffOn_pertMeridian {a lam eps : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4) :
    ContDiffOn ℝ ∞ (pertMeridian a lam eps)
      (Set.Ioo (pertTime a lam eps (-odeDelta 2 a lam / 2))
        (pertTime a lam eps (odeDelta 2 a lam / 2))) :=
  (isODESystemSolution_pertTime_pertRadius ha hlam heps heps_hi).contDiffOn_R.comp
    (contDiffOn_pertPhaseInv ha hlam heps heps_hi) fun _ ht ↦
      pertPhaseInv_mem_Ioo_delta ha hlam heps heps_hi ht

private theorem le_pertRadius {a lam eps s : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4)
    (hs : s ∈ Set.Ioo (-odeDelta 2 a lam) (odeDelta 2 a lam)) :
    a ≤ pertRadius a lam eps s := by
  set δ := odeDelta 2 a lam
  have hδ := odeDelta_pos (by norm_num : 2 ≤ 2) ha hlam
  have hsol := isODESystemSolution_pertTime_pertRadius ha hlam heps heps_hi
  rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
  · have hsub : Set.Icc s 0 ⊆ Set.Ioo (-δ) δ :=
      fun τ hτ ↦ ⟨lt_of_lt_of_le hs.1 hτ.1, lt_of_le_of_lt hτ.2 hδ⟩
    have hcont : ContinuousOn (pertRadius a lam eps) (Set.Icc s 0) :=
      hsol.contDiffOn_R.continuousOn.mono hsub
    have hderiv_nonpos : ∀ τ ∈ Set.Ioo s 0, deriv (pertRadius a lam eps) τ ≤ 0 := by
      intro τ hτ
      have hτI := hsub (Set.Ioo_subset_Icc_self hτ)
      rw [(hsol.hasDerivAt_R τ hτI).deriv]
      have ht_nn : 0 ≤ odeTimeRHS 2 a lam τ (pertRadius a lam eps τ) := by
        simpa [(hsol.hasDerivAt_t τ hτI).deriv] using
          (pertTime_deriv_pos ha hlam heps heps_hi hτI).le
      exact mul_nonpos_of_nonpos_of_nonneg hτ.2.le ht_nn
    have hanti : AntitoneOn (pertRadius a lam eps) (Set.Icc s 0) :=
      antitoneOn_of_deriv_nonpos (convex_Icc s 0) hcont
        (hsol.contDiffOn_R.differentiableOn (by simp) |>.mono (hsub.trans' interior_subset))
        fun τ hτ ↦ hderiv_nonpos τ (by simpa [interior_Icc] using hτ)
    have hge := hanti ⟨le_rfl, hs_neg.le⟩ ⟨hs_neg.le, le_rfl⟩ hs_neg.le
    rw [hsol.R_zero] at hge
    linarith
  · rw [hsol.R_zero]; linarith
  · have hsub : Set.Icc 0 s ⊆ Set.Ioo (-δ) δ :=
      fun τ hτ ↦ ⟨lt_of_lt_of_le (neg_lt_zero.2 hδ) hτ.1, lt_of_le_of_lt hτ.2 hs.2⟩
    have hcont : ContinuousOn (pertRadius a lam eps) (Set.Icc 0 s) :=
      hsol.contDiffOn_R.continuousOn.mono hsub
    have hderiv_nonneg : ∀ τ ∈ Set.Ioo 0 s, 0 ≤ deriv (pertRadius a lam eps) τ := by
      intro τ hτ
      have hτI := hsub (Set.Ioo_subset_Icc_self hτ)
      rw [(hsol.hasDerivAt_R τ hτI).deriv]
      have ht_nn : 0 ≤ odeTimeRHS 2 a lam τ (pertRadius a lam eps τ) := by
        simpa [(hsol.hasDerivAt_t τ hτI).deriv] using
          (pertTime_deriv_pos ha hlam heps heps_hi hτI).le
      exact mul_nonneg hτ.1.le ht_nn
    have hmono : MonotoneOn (pertRadius a lam eps) (Set.Icc 0 s) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 s) hcont
        (hsol.contDiffOn_R.differentiableOn (by simp) |>.mono (hsub.trans' interior_subset))
        fun τ hτ ↦ hderiv_nonneg τ (by simpa [interior_Icc] using hτ)
    have hge := hmono ⟨le_rfl, hs_pos.le⟩ ⟨hs_pos.le, le_rfl⟩ hs_pos.le
    rw [hsol.R_zero] at hge
    linarith

/-- Lower bound `a ≤ pertMeridian a lam eps t` on
`(pertTime a lam eps (-δ/2), pertTime a lam eps (δ/2))`. -/
theorem le_pertMeridian {a lam eps t : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4)
    (ht : t ∈ Set.Ioo (pertTime a lam eps (-odeDelta 2 a lam / 2))
      (pertTime a lam eps (odeDelta 2 a lam / 2))) :
    a ≤ pertMeridian a lam eps t :=
  le_pertRadius ha hlam heps heps_hi (pertPhaseInv_mem_Ioo_delta ha hlam heps heps_hi ht)

private theorem zero_mem_pertTime_Ioo {a lam eps : ℝ}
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

/-- Second derivative of `pertMeridian a lam eps` at `t = 0`:
`deriv (deriv (pertMeridian a lam eps)) 0 = (deriv (pertTime a lam eps) 0)⁻¹ > 0`. -/
theorem deriv_deriv_pertMeridian_zero {a lam eps : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4) :
    deriv (deriv (pertMeridian a lam eps)) 0 = (deriv (pertTime a lam eps) 0)⁻¹ ∧
      0 < deriv (deriv (pertMeridian a lam eps)) 0 := by
  have hδ := odeDelta_pos (by norm_num : 2 ≤ 2) ha hlam
  have h0_mem := zero_mem_pertTime_Ioo ha hlam heps heps_hi
  have hev : deriv (pertMeridian a lam eps) =ᶠ[𝓝 0] pertPhaseInv a lam eps :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds h0_mem) fun t ht ↦
      deriv_pertMeridian ha hlam heps heps_hi ht
  have hd_eq : deriv (deriv (pertMeridian a lam eps)) 0 = deriv (pertPhaseInv a lam eps) 0 :=
    hev.deriv_eq
  have hd0 := (hasDerivAt_pertPhaseInv ha hlam heps heps_hi h0_mem).deriv
  rw [pertPhaseInv_zero ha hlam heps heps_hi] at hd0
  have hpos := pertTime_deriv_pos ha hlam heps heps_hi
    (⟨by linarith, hδ⟩ : (0 : ℝ) ∈ Set.Ioo (-odeDelta 2 a lam) (odeDelta 2 a lam))
  refine ⟨hd_eq.trans hd0, ?_⟩
  rw [hd_eq, hd0]
  exact inv_pos.2 hpos

/-- The perturbed meridian `pertMeridian a lam eps` satisfies the scalar second-order meridian ODE
in dimension `n = 2` on `(pertTime a lam eps (-δ/2), pertTime a lam eps (δ/2))`. -/
theorem satisfiesMeridianODE_pertMeridian {a lam eps : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (heps : 0 < eps)
    (heps_hi : eps ≤ a * firstIntegralBound 2 lam / 4) :
    SatisfiesMeridianODE 2 a lam
      (Set.Ioo (pertTime a lam eps (-odeDelta 2 a lam / 2))
        (pertTime a lam eps (odeDelta 2 a lam / 2)))
      (pertMeridian a lam eps) := by
  rw [satisfiesMeridianODE_iff]
  intro t ht
  have hδ := odeDelta_pos (by norm_num : 2 ≤ 2) ha hlam
  have hsol := isODESystemSolution_pertTime_pertRadius ha hlam heps heps_hi
  have hs_full := pertPhaseInv_mem_Ioo_delta ha hlam heps heps_hi ht
  have hev : deriv (pertMeridian a lam eps) =ᶠ[𝓝 t] pertPhaseInv a lam eps :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun τ hτ ↦
      deriv_pertMeridian ha hlam heps heps_hi hτ
  have hd1 : deriv (pertMeridian a lam eps) t = pertPhaseInv a lam eps t :=
    deriv_pertMeridian ha hlam heps heps_hi ht
  have hd2 : deriv (deriv (pertMeridian a lam eps)) t =
      (deriv (pertTime a lam eps) (pertPhaseInv a lam eps t))⁻¹ :=
    hev.deriv_eq.trans (hasDerivAt_pertPhaseInv ha hlam heps heps_hi ht).deriv
  have hdt_eq : deriv (pertTime a lam eps) (pertPhaseInv a lam eps t) =
      odeTimeRHS 2 a lam (pertPhaseInv a lam eps t)
        (pertRadius a lam eps (pertPhaseInv a lam eps t)) :=
    (hsol.hasDerivAt_t (pertPhaseInv a lam eps t) hs_full).deriv
  have hs_abs : |pertPhaseInv a lam eps t| ≤ 2 * odeDelta 2 a lam :=
    abs_le.2 ⟨by linarith [hs_full.1], by linarith [hs_full.2]⟩
  have hA_pos := pertScriptA_pos ha hlam heps heps_hi hs_abs
  have hA_den : 0 < lam - pertScriptA a lam eps (pertPhaseInv a lam eps t) ^ (2 - 1) :=
    (genScriptA_deriv_pos (by norm_num : 2 ≤ 2) hlam).1
  have hq_pos : 0 < (1 + pertPhaseInv a lam eps t ^ 2) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  rw [hd1, hd2, hdt_eq, pertMeridian_def, ← radialFactorOfRadius_def,
    radialFactor_pertRadius ha hlam, odeTimeRHS_def, radialFactor_pertRadius ha hlam]
  set A := pertScriptA a lam eps (pertPhaseInv a lam eps t)
  have hA_ne : A ≠ 0 := hA_pos.ne'
  have hden_ne : lam - A ^ (2 - 1) ≠ 0 := hA_den.ne'
  have ha_ne : a ≠ 0 := ha.ne'
  have hq_ne : (1 + pertPhaseInv a lam eps t ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 := hq_pos.ne'
  simp only [Nat.reduceSub, pow_one] at hden_ne ⊢
  field_simp
  ring

/-! ### Uniform convergence as `ε → 0+` (`lem:perturbed(iii)` & Theorem `thm:B`) -/

/-- Quantitative `O(ε)` Lipschitz bound for `pertScriptA a lam eps s - odeScriptA 2 a lam s`
uniformly on `[-odeDelta 2 a lam, odeDelta 2 a lam]`. -/
theorem pertScriptA_sub_odeScriptA_bound {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    ∃ C_A : ℝ, 0 ≤ C_A ∧
      ∀ eps ∈ Set.Ioc 0 (a * firstIntegralBound 2 lam / 4),
        ∀ s ∈ Set.Icc (-odeDelta 2 a lam) (odeDelta 2 a lam),
          |pertScriptA a lam eps s - odeScriptA 2 a lam s| ≤ C_A * eps := by
  refine ⟨8 / a, by positivity, fun eps heps s hs ↦ ?_⟩
  set b := firstIntegralBound 2 lam
  set δ := odeDelta 2 a lam
  have hb_pos := firstIntegralBound_pos (by norm_num : 2 ≤ 2) hlam
  have hδ_pos := odeDelta_pos (by norm_num : 2 ≤ 2) ha hlam
  have huv : -b < b := by linarith
  have hcont := continuousOn_firstIntegralFn (by norm_num : 2 ≤ 2) hlam
  have hmono := strictMonoOn_firstIntegralFn (by norm_num : 2 ≤ 2) hlam
  set A₀ := pertInitA a eps
  have hA₀_pos : 0 < A₀ := pertInitA_pos ha heps.1
  have hA₀_hi : A₀ ≤ b / 4 := pertInitA_le_quarter_bound ha hlam heps.1 heps.2
  have hs_abs : |s| ≤ 2 * δ := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hA_eps_eq : pertScriptA a lam eps s = genScriptA 2 lam A₀ s := rfl
  have hA_0_eq : odeScriptA 2 a lam s = genScriptA 2 lam 0 s :=
    odeScriptA_eq_genScriptA (by norm_num : 2 ≤ 2) ha hlam
  rw [hA_eps_eq, hA_0_eq]
  have hb_eps := genScriptA_bounds (by norm_num : 2 ≤ 2) hlam hA₀_pos.le hA₀_hi hs_abs
  have hb_0 := genScriptA_bounds (by norm_num : 2 ≤ 2) hlam le_rfl (by linarith) hs_abs
  have hF0_le_FA0 : firstIntegralFn 2 lam 0 ≤ firstIntegralFn 2 lam A₀ :=
    hmono.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hA₀_pos.le
  have hW_nn : 0 ≤ (√(1 + s ^ 2)) ^ 2 := by positivity
  have harg_le : firstIntegralFn 2 lam 0 * (√(1 + s ^ 2)) ^ 2 ≤
      firstIntegralFn 2 lam A₀ * (√(1 + s ^ 2)) ^ 2 :=
    mul_le_mul_of_nonneg_right hF0_le_FA0 hW_nn
  have hF_gen_eps := firstIntegralFn_genScriptA (by norm_num : 2 ≤ 2) hlam hA₀_pos.le hA₀_hi hs_abs
  have hF_gen_0 := firstIntegralFn_genScriptA (by norm_num : 2 ≤ 2) hlam le_rfl (by linarith) hs_abs
  have hA0_le_Aeps : genScriptA 2 lam 0 s ≤ genScriptA 2 lam A₀ s := by
    refine (hmono.le_iff_le ⟨by linarith [hb_0.1], by linarith [hb_0.2]⟩
      ⟨by linarith [hb_eps.1], by linarith [hb_eps.2]⟩).1 ?_
    rw [hF_gen_0, hF_gen_eps]
    exact harg_le
  have hmvt_lo := (firstIntegralFn_mvt_bounds (by norm_num : 2 ≤ 2) hlam
    hb_0.1 hA0_le_Aeps (by linarith [hb_eps.2])).1
  have hmvt_hi := (firstIntegralFn_mvt_bounds (by norm_num : 2 ≤ 2) hlam
    le_rfl hA₀_pos.le (by linarith)).2
  rw [hF_gen_eps, hF_gen_0, ← sub_mul] at hmvt_lo
  have hW_eq : (√(1 + s ^ 2)) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hs_lt_one : |s| < 1 := (abs_le.2 hs).trans_lt ((odeDelta_lt_quarter ha).trans (by norm_num))
  have hs2_lt_one : s ^ 2 < 1 := by
    nlinarith [sq_abs s, abs_nonneg s]
  have hW_le_two : (√(1 + s ^ 2)) ^ 2 ≤ 2 := by linarith
  have heps_pos : 0 < eps := heps.1
  have hA₀_eps : A₀ ≤ eps / a := pertInitA_le_eps_div_a ha heps_pos.le
  have hdiff_F : firstIntegralFn 2 lam A₀ - firstIntegralFn 2 lam 0 ≤ 4 * lam * (eps / a) := by
    calc
      firstIntegralFn 2 lam A₀ - firstIntegralFn 2 lam 0
        ≤ 2 * (2 : ℝ) * lam * (A₀ - 0) := hmvt_hi
      _ = 4 * lam * A₀ := by ring
      _ ≤ 4 * lam * (eps / a) := mul_le_mul_of_nonneg_left hA₀_eps (by positivity)
  have hdiff_F_nn : 0 ≤ firstIntegralFn 2 lam A₀ - firstIntegralFn 2 lam 0 :=
    sub_nonneg.2 hF0_le_FA0
  have hlam_bound : lam * (genScriptA 2 lam A₀ s - genScriptA 2 lam 0 s) ≤
      lam * (8 / a * eps) := by
    calc
      lam * (genScriptA 2 lam A₀ s - genScriptA 2 lam 0 s)
        = (2 : ℝ) * lam / 2 * (genScriptA 2 lam A₀ s - genScriptA 2 lam 0 s) := by ring
      _ ≤ (firstIntegralFn 2 lam A₀ - firstIntegralFn 2 lam 0) * (√(1 + s ^ 2)) ^ 2 := hmvt_lo
      _ ≤ (4 * lam * (eps / a)) * 2 :=
          mul_le_mul hdiff_F hW_le_two hW_nn (by positivity)
      _ = lam * (8 / a * eps) := by ring
  rw [abs_of_nonneg (sub_nonneg.2 hA0_le_Aeps)]
  exact le_of_mul_le_mul_left hlam_bound hlam

/-- Quantitative `O(ε)` Lipschitz bound for `pertRadius a lam eps s - odeRadius 2 a lam s`
uniformly on `[-odeDelta 2 a lam, odeDelta 2 a lam]`. -/
theorem pertRadius_sub_odeRadius_bound {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    ∃ C_R : ℝ, 0 ≤ C_R ∧
      ∀ eps ∈ Set.Ioc 0 (a * firstIntegralBound 2 lam / 4),
        ∀ s ∈ Set.Icc (-odeDelta 2 a lam) (odeDelta 2 a lam),
          |pertRadius a lam eps s - odeRadius 2 a lam s| ≤ C_R * eps := by
  obtain ⟨C_A, hC_A_nn, hC_A⟩ := pertScriptA_sub_odeScriptA_bound ha hlam
  refine ⟨4 * a * C_A, by positivity, fun eps heps s hs ↦ ?_⟩
  set b := firstIntegralBound 2 lam
  have hb_pos := firstIntegralBound_pos (by norm_num : 2 ≤ 2) hlam
  have hb_le := firstIntegralBound_le_sixth (by norm_num : 2 ≤ 2) lam
  set δ := odeDelta 2 a lam
  have hδ_pos := odeDelta_pos (by norm_num : 2 ≤ 2) ha hlam
  have hs_abs : |s| ≤ 2 * δ := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hA₀_pos : 0 < pertInitA a eps := pertInitA_pos ha heps.1
  have hA₀_hi : pertInitA a eps ≤ b / 4 := pertInitA_le_quarter_bound ha hlam heps.1 heps.2
  have hA_eps_hi : pertScriptA a lam eps s ≤ b / 2 :=
    (genScriptA_bounds (by norm_num : 2 ≤ 2) hlam hA₀_pos.le hA₀_hi hs_abs).2
  have hA_0_hi : odeScriptA 2 a lam s ≤ b / 2 := by
    rw [odeScriptA_eq_genScriptA (by norm_num : 2 ≤ 2) ha hlam]
    exact (genScriptA_bounds (by norm_num : 2 ≤ 2) hlam le_rfl (by linarith) hs_abs).2
  have h1_eps : (1 : ℝ) / 2 ≤ 1 - pertScriptA a lam eps s := by linarith
  have h1_0 : (1 : ℝ) / 2 ≤ 1 - odeScriptA 2 a lam s := by linarith
  have hsq_ge : 1 ≤ √(1 + s ^ 2) := Real.one_le_sqrt.2 (by linarith [sq_nonneg s])
  have hden_ge : (1 : ℝ) / 4 ≤
      (1 - pertScriptA a lam eps s) * (1 - odeScriptA 2 a lam s) * √(1 + s ^ 2) := by
    calc
      (1 : ℝ) / 4 = (1 / 2) * (1 / 2) * 1 := by norm_num
      _ ≤ (1 - pertScriptA a lam eps s) * (1 - odeScriptA 2 a lam s) * √(1 + s ^ 2) := by
          gcongr
  have hR_diff : pertRadius a lam eps s - odeRadius 2 a lam s =
      a * (pertScriptA a lam eps s - odeScriptA 2 a lam s) /
        ((1 - pertScriptA a lam eps s) * (1 - odeScriptA 2 a lam s) * √(1 + s ^ 2)) := by
    rw [pertRadius_def, genRadius_def, odeRadius_def, genRadius_def,
      ← pertScriptA_def, ← odeScriptA_eq_genScriptA (by norm_num : 2 ≤ 2) ha hlam]
    have h1e : 1 - pertScriptA a lam eps s ≠ 0 := by linarith
    have h10 : 1 - odeScriptA 2 a lam s ≠ 0 := by linarith
    have hsq0 : √(1 + s ^ 2) ≠ 0 := by linarith
    field_simp
    ring
  rw [hR_diff, abs_div, abs_mul, abs_of_pos ha,
    abs_of_pos (by linarith : 0 < (1 - pertScriptA a lam eps s) *
      (1 - odeScriptA 2 a lam s) * √(1 + s ^ 2))]
  calc
    a * |pertScriptA a lam eps s - odeScriptA 2 a lam s| /
        ((1 - pertScriptA a lam eps s) * (1 - odeScriptA 2 a lam s) * √(1 + s ^ 2))
      ≤ a * |pertScriptA a lam eps s - odeScriptA 2 a lam s| / ((1 : ℝ) / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
    _ = 4 * a * |pertScriptA a lam eps s - odeScriptA 2 a lam s| := by ring
    _ ≤ 4 * a * (C_A * eps) := mul_le_mul_of_nonneg_left (hC_A eps heps s hs) (by positivity)
    _ = (4 * a * C_A) * eps := by ring

/-- Quantitative `O(ε)` Lipschitz bound for `pertTime a lam eps s - odeTime 2 a lam s`
uniformly on `[-odeDelta 2 a lam, odeDelta 2 a lam]`. -/
theorem pertTime_sub_odeTime_bound {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    ∃ C_t : ℝ, 0 ≤ C_t ∧
      ∀ eps ∈ Set.Ioc 0 (a * firstIntegralBound 2 lam / 4),
        ∀ s ∈ Set.Icc (-odeDelta 2 a lam) (odeDelta 2 a lam),
          |pertTime a lam eps s - odeTime 2 a lam s| ≤ C_t * eps := by
  obtain ⟨C_A, hC_A_nn, hC_A⟩ := pertScriptA_sub_odeScriptA_bound ha hlam
  set δ := odeDelta 2 a lam
  have hδ_pos := odeDelta_pos (by norm_num : 2 ≤ 2) ha hlam
  refine ⟨4 * a / lam * C_A * δ, by positivity, fun eps heps s hs ↦ ?_⟩
  set b := firstIntegralBound 2 lam
  have hb_pos := firstIntegralBound_pos (by norm_num : 2 ≤ 2) hlam
  have hb_le_lam : b ≤ lam / 2 := by
    rw [show b = firstIntegralBound 2 lam from rfl, firstIntegralBound_def]
    exact min_le_right _ _
  have heps_pos : 0 < eps := heps.1
  have hA₀_pos : 0 < pertInitA a eps := pertInitA_pos ha heps_pos
  have hA₀_hi : pertInitA a eps ≤ b / 4 := pertInitA_le_quarter_bound ha hlam heps_pos heps.2
  let g : ℝ → ℝ := fun τ ↦ pertTime a lam eps τ - odeTime 2 a lam τ
  let g' : ℝ → ℝ := fun τ ↦
    odeTimeRHS 2 a lam τ (pertRadius a lam eps τ) - odeTimeRHS 2 a lam τ (odeRadius 2 a lam τ)
  have hderiv : ∀ τ ∈ Set.Icc (-δ) δ, HasDerivWithinAt g (g' τ) (Set.Icc (-δ) δ) τ := by
    intro τ hτ
    have hτ_Ioo : τ ∈ Set.Ioo (-2 * δ) (2 * δ) :=
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hd1 := hasDerivAt_genTime (by norm_num : 2 ≤ 2) ha hlam hA₀_pos.le hA₀_hi hτ_Ioo
    have hd2 := hasDerivAt_genTime (by norm_num : 2 ≤ 2) ha hlam le_rfl (by linarith) hτ_Ioo
    have hg_eq : g = fun τ ↦ genTime 2 a lam (pertInitA a eps) τ - genTime 2 a lam 0 τ := by
      ext τ; simp [g, pertTime_def, odeTime_def]
    have hg'_val : g' τ =
        odeTimeRHS 2 a lam τ (genRadius 2 a lam (pertInitA a eps) τ) -
          odeTimeRHS 2 a lam τ (genRadius 2 a lam 0 τ) := by
      simp [g', pertRadius_def, odeRadius_def]
    rw [hg_eq, hg'_val]
    exact (hd1.sub hd2).hasDerivWithinAt
  have hbound : ∀ τ ∈ Set.Icc (-δ) δ, ‖g' τ‖ ≤ 4 * a / lam * C_A * eps := by
    intro τ hτ
    have hτ_abs : |τ| ≤ 2 * δ := abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hA_eps_hi : pertScriptA a lam eps τ ≤ b / 2 :=
      (genScriptA_bounds (by norm_num : 2 ≤ 2) hlam hA₀_pos.le hA₀_hi hτ_abs).2
    have hA_0_hi : odeScriptA 2 a lam τ ≤ b / 2 := by
      rw [odeScriptA_eq_genScriptA (by norm_num : 2 ≤ 2) ha hlam]
      exact (genScriptA_bounds (by norm_num : 2 ≤ 2) hlam le_rfl (by linarith) hτ_abs).2
    have hlam_eps : lam / 2 ≤ lam - pertScriptA a lam eps τ := by linarith
    have hlam_0 : lam / 2 ≤ lam - odeScriptA 2 a lam τ := by linarith
    have hW_ge : 1 ≤ (1 + τ ^ 2) ^ ((3 : ℝ) / 2) :=
      Real.one_le_rpow (by linarith [sq_nonneg τ]) (by norm_num)
    have hlam_sq_pos : 0 < lam ^ 2 / 4 := div_pos (sq_pos_of_pos hlam) (by norm_num)
    have hden_ge : lam ^ 2 / 4 ≤
        (lam - pertScriptA a lam eps τ) * (lam - odeScriptA 2 a lam τ) *
          (1 + τ ^ 2) ^ ((3 : ℝ) / 2) := by
      calc
        lam ^ 2 / 4 = (lam / 2) * (lam / 2) * 1 := by ring
        _ ≤ (lam - pertScriptA a lam eps τ) * (lam - odeScriptA 2 a lam τ) *
              (1 + τ ^ 2) ^ ((3 : ℝ) / 2) := by
            have h12 : (lam / 2) * (lam / 2) ≤
                (lam - pertScriptA a lam eps τ) * (lam - odeScriptA 2 a lam τ) :=
              mul_le_mul hlam_eps hlam_0 (by linarith) (by linarith)
            exact mul_le_mul h12 hW_ge zero_le_one (mul_nonneg (by linarith) (by linarith))
    have hg'_eq : g' τ =
        a * lam * (pertScriptA a lam eps τ - odeScriptA 2 a lam τ) /
          ((lam - pertScriptA a lam eps τ) * (lam - odeScriptA 2 a lam τ) *
            (1 + τ ^ 2) ^ ((3 : ℝ) / 2)) := by
      dsimp only [g']
      rw [odeTimeRHS_def, radialFactor_pertRadius ha hlam, odeTimeRHS_def, ← odeScriptA_def]
      have h1e : lam - pertScriptA a lam eps τ ≠ 0 := by linarith
      have h10 : lam - odeScriptA 2 a lam τ ≠ 0 := by linarith
      have hW0 : (1 + τ ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 := by linarith
      simp only [Nat.reduceSub, pow_one]
      field_simp
      ring
    have hden_pos : 0 < (lam - pertScriptA a lam eps τ) * (lam - odeScriptA 2 a lam τ) *
        (1 + τ ^ 2) ^ ((3 : ℝ) / 2) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos (by positivity) _)
    rw [Real.norm_eq_abs, hg'_eq, abs_div, abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hlam,
      abs_of_pos hden_pos]
    have hnum_nn : 0 ≤ a * lam * |pertScriptA a lam eps τ - odeScriptA 2 a lam τ| :=
      mul_nonneg (mul_nonneg ha.le hlam.le) (abs_nonneg _)
    calc
      a * lam * |pertScriptA a lam eps τ - odeScriptA 2 a lam τ| /
          ((lam - pertScriptA a lam eps τ) * (lam - odeScriptA 2 a lam τ) *
            (1 + τ ^ 2) ^ ((3 : ℝ) / 2))
        ≤ a * lam * |pertScriptA a lam eps τ - odeScriptA 2 a lam τ| / (lam ^ 2 / 4) :=
          div_le_div_of_nonneg_left hnum_nn hlam_sq_pos hden_ge
      _ = 4 * a / lam * |pertScriptA a lam eps τ - odeScriptA 2 a lam τ| := by
          field_simp [hlam.ne']
      _ ≤ 4 * a / lam * (C_A * eps) :=
          mul_le_mul_of_nonneg_left (hC_A eps heps τ hτ) (by positivity)
      _ = 4 * a / lam * C_A * eps := by ring
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc (-δ) δ) (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Icc (-δ) δ) hs
  have hg0 : g 0 = 0 := by
    simp [g, pertTime_def, odeTime_def, genTime_zero]
  rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have hs_abs_le : |s| ≤ δ := abs_le.2 hs
  calc
    |pertTime a lam eps s - odeTime 2 a lam s|
      ≤ 4 * a / lam * C_A * eps * |s| := hmv
    _ ≤ 4 * a / lam * C_A * eps * δ :=
        mul_le_mul_of_nonneg_left hs_abs_le (by positivity)
    _ = 4 * a / lam * C_A * δ * eps := by ring

private theorem eta_lt_odeTime_half {a lam η : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    (hη_pos : 0 < η) (hη_lt : η < odeTimeBound 2 a lam) :
    odeTime 2 a lam (-odeDelta 2 a lam / 2) < -η ∧
      η < odeTime 2 a lam (odeDelta 2 a lam / 2) := by
  set δ := odeDelta 2 a lam
  set T' := (η + odeTimeBound 2 a lam) / 2
  have hδ := odeDelta_pos (by norm_num : 2 ≤ 2) ha hlam
  have hT'_pos : 0 < T' := by dsimp only [T']; linarith
  have hT'_lt : T' < odeTimeBound 2 a lam := by dsimp only [T']; linarith
  have hη_lt' : η < T' := by dsimp only [T']; linarith
  have hneg_mem : -T' ∈ Set.Ioo (-odeTimeBound 2 a lam) (odeTimeBound 2 a lam) :=
    ⟨by linarith, by linarith⟩
  have hpos_mem : T' ∈ Set.Ioo (-odeTimeBound 2 a lam) (odeTimeBound 2 a lam) :=
    ⟨by linarith, hT'_lt⟩
  have hs_neg := odePhaseInv_mem_Ioo (by norm_num : 2 ≤ 2) ha hlam hneg_mem
  have hs_pos := odePhaseInv_mem_Ioo (by norm_num : 2 ≤ 2) ha hlam hpos_mem
  have ht_neg := odeTime_odePhaseInv (by norm_num : 2 ≤ 2) ha hlam
    (Set.Ioo_subset_Icc_self hneg_mem)
  have ht_pos := odeTime_odePhaseInv (by norm_num : 2 ≤ 2) ha hlam
    (Set.Ioo_subset_Icc_self hpos_mem)
  have hsm := strictMonoOn_odeTime (by norm_num : 2 ≤ 2) ha hlam
  refine ⟨?_, ?_⟩
  · have hlt := hsm ⟨by linarith, by linarith⟩ ⟨by linarith [hs_neg.1], by linarith [hs_neg.2]⟩
      hs_neg.1
    rw [ht_neg] at hlt
    linarith
  · have hlt := hsm ⟨by linarith [hs_pos.1], by linarith [hs_pos.2]⟩ ⟨by linarith, by linarith⟩
      hs_pos.2
    rw [ht_pos] at hlt
    linarith

/-- For every `η ∈ (0, odeTimeBound 2 a lam)`, there exists `eps₀ > 0` such that
`[-η, η] ⊂ (pertTime a lam eps (-δ/2), pertTime a lam eps (δ/2))` for all `eps ∈ (0, eps₀)`. -/
theorem exists_pert_domain_inclusion {a lam η : ℝ}
    (ha : 0 < a) (hlam : 0 < lam)
    (hη_pos : 0 < η) (hη_lt : η < odeTimeBound 2 a lam) :
    ∃ eps₀ ∈ Set.Ioo 0 (a * firstIntegralBound 2 lam / 4),
      ∀ eps ∈ Set.Ioo 0 eps₀,
        Set.Icc (-η) η ⊆
          Set.Ioo (pertTime a lam eps (-odeDelta 2 a lam / 2))
            (pertTime a lam eps (odeDelta 2 a lam / 2)) := by
  set δ := odeDelta 2 a lam
  have hδ := odeDelta_pos (by norm_num : 2 ≤ 2) ha hlam
  have hb := firstIntegralBound_pos (by norm_num : 2 ≤ 2) hlam
  obtain ⟨ht_lo, ht_hi⟩ := eta_lt_odeTime_half ha hlam hη_pos hη_lt
  obtain ⟨C_t, hC_t_nn, hC_t⟩ := pertTime_sub_odeTime_bound ha hlam
  set B := a * firstIntegralBound 2 lam / 4
  set gap := min (-η - odeTime 2 a lam (-δ / 2)) (odeTime 2 a lam (δ / 2) - η)
  have hgap : 0 < gap := lt_min (by linarith) (by linarith)
  set eps₀ := min (B / 2) (gap / (2 * (C_t + 1)))
  have heps₀_pos : 0 < eps₀ := lt_min (by positivity) (by positivity)
  have heps₀_lt_B : eps₀ < B := (min_le_left _ _).trans_lt (half_lt_self (by positivity))
  refine ⟨eps₀, ⟨heps₀_pos, heps₀_lt_B⟩, fun eps heps t ht ↦ ?_⟩
  have heps_mem : eps ∈ Set.Ioc 0 B := ⟨heps.1, heps.2.le.trans heps₀_lt_B.le⟩
  have heps_gap : C_t * eps < gap := by
    have h1 : eps < gap / (2 * (C_t + 1)) := heps.2.trans_le (min_le_right _ _)
    have h2 : (C_t + 1) * eps < gap / 2 := by
      have hmul := mul_lt_mul_of_pos_left h1 (by linarith : 0 < C_t + 1)
      have hne : C_t + 1 ≠ 0 := by linarith
      field_simp [hne] at hmul
      linarith
    nlinarith
  have hd_lo := hC_t eps heps_mem (-δ / 2) ⟨by linarith, by linarith⟩
  have hd_hi := hC_t eps heps_mem (δ / 2) ⟨by linarith, by linarith⟩
  have hpert_lo : pertTime a lam eps (-δ / 2) < -η := by
    have h1 := (abs_le.1 hd_lo).2
    have h2 : gap ≤ -η - odeTime 2 a lam (-δ / 2) := min_le_left _ _
    linarith
  have hpert_hi : η < pertTime a lam eps (δ / 2) := by
    have h1 := (abs_le.1 hd_hi).1
    have h2 : gap ≤ odeTime 2 a lam (δ / 2) - η := min_le_right _ _
    linarith
  exact ⟨hpert_lo.trans_le ht.1, ht.2.trans_lt hpert_hi⟩

private theorem exists_lipschitz_odeRadius_half {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    ∃ L_R : ℝ, 0 < L_R ∧
      ∀ s₁ ∈ Set.Icc (-odeDelta 2 a lam / 2) (odeDelta 2 a lam / 2),
        ∀ s₂ ∈ Set.Icc (-odeDelta 2 a lam / 2) (odeDelta 2 a lam / 2),
          |odeRadius 2 a lam s₁ - odeRadius 2 a lam s₂| ≤ L_R * |s₁ - s₂| := by
  set δ := odeDelta 2 a lam
  have hδ := odeDelta_pos (by norm_num : 2 ≤ 2) ha hlam
  have hsol := isODESystemSolution_odeTime_odeRadius (by norm_num : 2 ≤ 2) ha hlam
  have hsub : Set.Icc (-δ / 2) (δ / 2) ⊆ Set.Ioo (-δ) δ :=
    fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcd_deriv : ContinuousOn (deriv (odeRadius 2 a lam)) (Set.Icc (-δ / 2) (δ / 2)) := by
    have h1 : ContDiffOn ℝ 1 (odeRadius 2 a lam) (Set.Ioo (-δ) δ) :=
      hsol.contDiffOn_R.of_le (by simp)
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo] at h1
    rw [contDiffOn_zero] at h1
    exact h1.2.2.mono hsub
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcd_deriv
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := odeRadius 2 a lam) (f' := deriv (odeRadius 2 a lam)) (s := Set.Icc (-δ / 2) (δ / 2))
    (fun s hs ↦ by
      have hd := hsol.hasDerivAt_R s (hsub hs)
      rw [← hd.deriv] at hd
      exact hd.hasDerivWithinAt)
    (fun s hs ↦ (hM s hs).trans (le_max_left M 1))
    (convex_Icc (-δ / 2) (δ / 2)) hs₂ hs₁
  simpa only [Real.norm_eq_abs] using hmv

/-- Uniform convergence `pertMeridian a lam eps → singularMeridian 2 a lam` on `[-η, η]` as
`ε → 0+` for every `η ∈ (0, odeTimeBound 2 a lam)`. -/
theorem tendstoUniformlyOn_pertMeridian {a lam η : ℝ}
    (ha : 0 < a) (hlam : 0 < lam)
    (hη_pos : 0 < η) (hη_lt : η < odeTimeBound 2 a lam) :
    TendstoUniformlyOn (fun eps t ↦ pertMeridian a lam eps t) (singularMeridian 2 a lam)
      (nhdsWithin 0 (Set.Ioi 0)) (Set.Icc (-η) η) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro γ hγ
  set δ := odeDelta 2 a lam
  have hδ := odeDelta_pos (by norm_num : 2 ≤ 2) ha hlam
  obtain ⟨eps₀, heps₀_mem, heps₀_sub⟩ := exists_pert_domain_inclusion ha hlam hη_pos hη_lt
  obtain ⟨C_R, hC_R_nn, hC_R⟩ := pertRadius_sub_odeRadius_bound ha hlam
  obtain ⟨C_t, hC_t_nn, hC_t⟩ := pertTime_sub_odeTime_bound ha hlam
  obtain ⟨L_R, hL_R_pos, hL_R⟩ := exists_lipschitz_odeRadius_half ha hlam
  obtain ⟨ht_lo, ht_hi⟩ := eta_lt_odeTime_half ha hlam hη_pos hη_lt
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    ((continuous_odePhaseInv (by norm_num : 2 ≤ 2) ha hlam).continuousOn
      (s := Set.Icc (odeTime 2 a lam (-δ / 2)) (odeTime 2 a lam (δ / 2))))
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨ρ, hρ_pos, hρ⟩ := huc (γ / (2 * L_R)) (by positivity)
  set eps₁ := min eps₀ (min (ρ / (2 * (C_t + 1))) (γ / (2 * (C_R + 1))))
  have heps₁_pos : 0 < eps₁ := lt_min heps₀_mem.1 (lt_min (by positivity) (by positivity))
  filter_upwards [Ioo_mem_nhdsGT heps₁_pos] with eps heps t ht
  have heps_eps₀ : eps ∈ Set.Ioo 0 eps₀ := ⟨heps.1, heps.2.trans_le (min_le_left _ _)⟩
  have heps_B : eps ∈ Set.Ioc 0 (a * firstIntegralBound 2 lam / 4) :=
    ⟨heps.1, heps_eps₀.2.le.trans heps₀_mem.2.le⟩
  have ht_pert := heps₀_sub eps heps_eps₀ ht
  set s_eps := pertPhaseInv a lam eps t
  set s_0 := odePhaseInv 2 a lam t
  have hs_eps_Ioo : s_eps ∈ Set.Ioo (-δ / 2) (δ / 2) :=
    pertPhaseInv_mem_Ioo ha hlam heps_B.1 heps_B.2 ht_pert
  have hs_eps_Icc : s_eps ∈ Set.Icc (-δ / 2) (δ / 2) := Set.Ioo_subset_Icc_self hs_eps_Ioo
  have ht_T : t ∈ Set.Ioo (-odeTimeBound 2 a lam) (odeTimeBound 2 a lam) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hs_0_Icc : s_0 ∈ Set.Icc (-δ / 2) (δ / 2) :=
    Set.Ioo_subset_Icc_self (odePhaseInv_mem_Ioo (by norm_num : 2 ≤ 2) ha hlam ht_T)
  have ht_eq_pert : pertTime a lam eps s_eps = t :=
    apply_iccInv (by linarith : -δ / 2 < δ / 2)
      (pertTime_continuousOn_half ha hlam heps_B.1 heps_B.2)
      (strictMonoOn_pertTime ha hlam heps_B.1 heps_B.2) (Set.Ioo_subset_Icc_self ht_pert)
  have hsm0 := (strictMonoOn_odeTime (by norm_num : 2 ≤ 2) ha hlam).monotoneOn
  have ht1_mem : odeTime 2 a lam s_eps ∈
      Set.Icc (odeTime 2 a lam (-δ / 2)) (odeTime 2 a lam (δ / 2)) :=
    ⟨hsm0 ⟨by linarith, by linarith⟩ ⟨by linarith [hs_eps_Ioo.1], by linarith [hs_eps_Ioo.2]⟩
        hs_eps_Icc.1,
      hsm0 ⟨by linarith [hs_eps_Ioo.1], by linarith [hs_eps_Ioo.2]⟩ ⟨by linarith, by linarith⟩
        hs_eps_Icc.2⟩
  have ht2_mem : t ∈ Set.Icc (odeTime 2 a lam (-δ / 2)) (odeTime 2 a lam (δ / 2)) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hdist_t : dist (odeTime 2 a lam s_eps) t < ρ := by
    rw [Real.dist_eq, ← ht_eq_pert, abs_sub_comm]
    have h1 := hC_t eps heps_B s_eps ⟨by linarith [hs_eps_Icc.1], by linarith [hs_eps_Icc.2]⟩
    have h2 : eps < ρ / (2 * (C_t + 1)) :=
      (heps.2.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    have h3 : (C_t + 1) * eps < ρ / 2 := by
      have hmul := mul_lt_mul_of_pos_left h2 (by linarith : 0 < C_t + 1)
      have hne : C_t + 1 ≠ 0 := by linarith
      field_simp [hne] at hmul
      linarith
    nlinarith
  have hs_diff : |s_eps - s_0| < γ / (2 * L_R) := by
    have hinv_t1 : odePhaseInv 2 a lam (odeTime 2 a lam s_eps) = s_eps :=
      odePhaseInv_odeTime (by norm_num : 2 ≤ 2) ha hlam hs_eps_Icc
    have h := hρ (odeTime 2 a lam s_eps) ht1_mem t ht2_mem hdist_t
    rwa [Real.dist_eq, hinv_t1] at h
  have hR_diff1 : |pertRadius a lam eps s_eps - odeRadius 2 a lam s_eps| < γ / 2 := by
    have h1 := hC_R eps heps_B s_eps ⟨by linarith [hs_eps_Icc.1], by linarith [hs_eps_Icc.2]⟩
    have h2 : eps < γ / (2 * (C_R + 1)) :=
      (heps.2.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    have h3 : (C_R + 1) * eps < γ / 2 := by
      have hmul := mul_lt_mul_of_pos_left h2 (by linarith : 0 < C_R + 1)
      have hne : C_R + 1 ≠ 0 := by linarith
      field_simp [hne] at hmul
      linarith
    nlinarith
  have hR_diff2 : |odeRadius 2 a lam s_eps - odeRadius 2 a lam s_0| < γ / 2 := by
    have h1 := hL_R s_eps hs_eps_Icc s_0 hs_0_Icc
    have h2 : L_R * |s_eps - s_0| < γ / 2 := by
      have hmul := mul_lt_mul_of_pos_left hs_diff hL_R_pos
      have hne : L_R ≠ 0 := hL_R_pos.ne'
      field_simp [hne] at hmul
      linarith
    exact h1.trans_lt h2
  rw [Real.dist_eq, singularMeridian_def, pertMeridian_def, abs_sub_comm]
  calc
    |pertRadius a lam eps s_eps - odeRadius 2 a lam s_0|
      ≤ |pertRadius a lam eps s_eps - odeRadius 2 a lam s_eps| +
          |odeRadius 2 a lam s_eps - odeRadius 2 a lam s_0| := abs_sub_le _ _ _
    _ < γ / 2 + γ / 2 := add_lt_add hR_diff1 hR_diff2
    _ = γ := add_halves γ

end Papers.arxiv_2607_26970
