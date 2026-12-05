module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ram Massas, Michael Margaliot, "On the gain
   of entrainment in stable linear control systems with a nonlinear output", arXiv:2606.23149,
   https://arxiv.org/abs/2606.23149. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23149.Defs
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Analysis.Convex.HessianTaylor
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Second-Order Perturbation Analysis, Convexity, and Bregman Divergence (`arXiv:2606.23149`)

This module formalizes Subsections II-A and II-B of:
* Ram Massas and Michael Margaliot, *"On the gain of entrainment in stable linear control systems
  with a nonlinear output"*, `arXiv:2606.23149`.

## Main definitions and results

* `perturbedControl` (Eq. (8)) and `perturbedOrbit`:
  $u_\varepsilon(t) = \bar v + \varepsilon w(t)$ and
  $\gamma^{u_\varepsilon}(t) = e^{\bar v} + \varepsilon \gamma^w(t)$.
* `prop_2_gainOfEntrainment_secondOrder_integral_isLittleO` and
  `prop_2_gainOfEntrainment_secondOrder_trace_isLittleO` (**Proposition 2**,
  Eq. (9)): for a $C^2$ output $h$ and zero-average $T$-periodic perturbation $w$,
  $$\mathrm{GOE}(u_\varepsilon)
    = \frac{\varepsilon^2}{2T}\int_0^T (\gamma^w(t))^\top \nabla^2 h(e^{\bar v}) \gamma^w(t)\,dt
      + o(\varepsilon^2)
    = \frac{\varepsilon^2}{2}\mathrm{tr}(\nabla^2 h(e^{\bar v})\,\Sigma^w) + o(\varepsilon^2).$$
* `prop_3_gainOfEntrainment_nonneg_of_convexOn_reachableSubmodule`,
  `prop_3_gainOfEntrainment_nonpos_of_concaveOn_reachableSubmodule`,
  `prop_3_gainOfEntrainment_pos_of_strictConvexOn_reachableSubmodule`,
  `prop_3_gainOfEntrainment_neg_of_strictConcaveOn_reachableSubmodule`, and
  `gainOfEntrainment_eq_zero_of_linear_on_reachableSubmodule` (**Proposition 3**):
  convexity/concavity of $h$ restricted to the controllable subspace
  $\mathcal C$ determines the sign of $\mathrm{GOE}(v)$, with strict inequalities for nonconstant
  periodic orbits under strict convexity/concavity.
* `example4A`, `example4B`, `example4Output`, and `example_4_gainOfEntrainment_nonneg`
  (**Example 4**): an explicit 2D Hurwitz system whose output $h(x) = x_1 x_2$ is neither convex
  nor concave on $\mathbb R^2$, yet strictly convex on $\mathcal C = \mathrm{span}\{[1,1]^\top\}$.
* `prop_6_gainOfEntrainment_eq_timeAverage_bregmanDivergence` (**Proposition 6**, Eq. (14)):
  $\mathrm{GOE}(v) = \frac{1}{T}\int_0^T D_h(\gamma^v(t), e^{\bar v})\,dt$.
* `openSimplex`, `negEntropyOutput`, `klDivergence`,
  `remark_7_bregmanDivergence_negEntropy_eq_klDivergence`, and
  `remark_7_gainOfEntrainment_negEntropy_eq_timeAverage_klDivergence` (**Remark 7**):
  for negative entropy on the open probability simplex, the Bregman divergence is the
  Kullback–Leibler divergence and $\mathrm{GOE}(v)$ is its time average.

All results are proved under standard Lean axioms.
-/

public section

open scoped Matrix Real Topology
open MeasureTheory Set Filter Asymptotics

namespace Papers.arxiv_2606_23149

variable {ι κ : Type*}

/-! ### Subsection II-A: Second-order perturbation analysis of GOE -/

section PerturbationAnalysis

/-- The perturbed periodic control $u_\varepsilon(t) := \bar v + \varepsilon w(t)$
(`main.tex`, Eq. (8)). -/
def perturbedControl (vBar : κ → ℝ) (w : ℝ → (κ → ℝ)) (ε : ℝ) (t : ℝ) : κ → ℝ :=
  vBar + ε • w t

theorem perturbedControl_def (vBar : κ → ℝ) (w : ℝ → (κ → ℝ)) (ε : ℝ) (t : ℝ) :
    perturbedControl vBar w ε t = vBar + ε • w t := by
  rfl

@[simp]
theorem perturbedControl_apply (vBar : κ → ℝ) (w : ℝ → (κ → ℝ)) (ε : ℝ) (t : ℝ) (j : κ) :
    perturbedControl vBar w ε t j = vBar j + ε * w t j := by
  rfl

/-- The perturbed periodic orbit $\gamma^{u_\varepsilon}(t) := e^{\bar v} + \varepsilon \gamma^w(t)$
(`main.tex`, proof of Proposition 2, line 417). -/
noncomputable def perturbedOrbit [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (vBar : κ → ℝ) (γw : ℝ → (ι → ℝ)) (ε : ℝ) (t : ℝ) : ι → ℝ :=
  equilibrium A B vBar + ε • γw t

theorem perturbedOrbit_def [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (vBar : κ → ℝ) (γw : ℝ → (ι → ℝ)) (ε : ℝ) (t : ℝ) :
    perturbedOrbit A B vBar γw ε t = equilibrium A B vBar + ε • γw t := by
  rfl

@[simp]
theorem perturbedOrbit_apply [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (vBar : κ → ℝ) (γw : ℝ → (ι → ℝ)) (ε : ℝ) (t : ℝ) (i : ι) :
    perturbedOrbit A B vBar γw ε t i = equilibrium A B vBar i + ε * γw t i := by
  rfl

/-- When $w$ has zero time average over $[0, T]$ ($T \ne 0$), the perturbed control
$u_\varepsilon(t) = \bar v + \varepsilon w(t)$ has time average $\bar v$. -/
theorem timeAverage_perturbedControl [Fintype κ]
    {T : ℝ} (hT : T ≠ 0) (vBar : κ → ℝ) {w : ℝ → (κ → ℝ)}
    (hw : IntervalIntegrable w volume 0 T) (hw0 : timeAverage T w = 0) (ε : ℝ) :
    timeAverage T (perturbedControl vBar w ε) = vBar := by
  have hfn : perturbedControl vBar w ε = (fun _ : ℝ ↦ vBar) + (ε • w) := by
    ext t j
    simp
  have hsm : timeAverage T (ε • w) = ε • timeAverage T w := timeAverage_smul T ε w
  rw [hfn, timeAverage_add intervalIntegrable_const (hw.smul ε),
    timeAverage_const hT, hsm, hw0, smul_zero, add_zero]

/-- When $w$ has zero time average over $[0, T]$ ($T \ne 0$), the averaged equilibrium of the
perturbed control $u_\varepsilon(t) = \bar v + \varepsilon w(t)$ is $e^{\bar v}$. -/
theorem avgEquilibrium_perturbedControl [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    {T : ℝ} (hT : T ≠ 0) (vBar : κ → ℝ) {w : ℝ → (κ → ℝ)}
    (hw : IntervalIntegrable w volume 0 T) (hw0 : timeAverage T w = 0) (ε : ℝ) :
    avgEquilibrium A B T (perturbedControl vBar w ε) = equilibrium A B vBar := by
  rw [avgEquilibrium_def, timeAverage_perturbedControl hT vBar hw hw0 ε]

/-- If $\gamma^w$ is a $T$-periodic orbit for $w$ and $A$ is Hurwitz, then
$e^{\bar v} + \varepsilon \gamma^w$ is a $T$-periodic orbit for $u_\varepsilon$. -/
theorem isPeriodicOrbit_perturbedOrbit [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix ι κ ℝ} {T : ℝ} (vBar : κ → ℝ) {w : ℝ → (κ → ℝ)} {γw : ℝ → (ι → ℝ)}
    (hγw : IsPeriodicOrbit A B T w γw) (ε : ℝ) :
    IsPeriodicOrbit A B T (perturbedControl vBar w ε) (perturbedOrbit A B vBar γw ε) := by
  rw [isPeriodicOrbit_iff]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · simp [perturbedOrbit_def, hγw.periodic t]
  · have hder : HasDerivAt (perturbedOrbit A B vBar γw ε)
        (ε • (A.mulVec (γw t) + B.mulVec (w t))) t := by
      have hfn : perturbedOrbit A B vBar γw ε = fun s ↦ equilibrium A B vBar + ε • γw s := rfl
      rw [hfn]
      have h1 : HasDerivAt (fun s ↦ equilibrium A B vBar + ε • γw s)
          (0 + ε • (A.mulVec (γw t) + B.mulVec (w t))) t :=
        (hasDerivAt_const t (equilibrium A B vBar)).add ((hγw.hasDerivAt t).const_smul ε)
      simpa only [zero_add] using h1
    convert hder using 1
    rw [perturbedOrbit_def, perturbedControl_def, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, add_add_add_comm,
      mulVec_equilibrium_add_mulVec hA.isUnit_det, zero_add, smul_add]

/-- Conversely, for $\varepsilon \ne 0$, $T > 0$, and Hurwitz $A$, any $T$-periodic orbit
$\gamma^{u_\varepsilon}$ of $u_\varepsilon$ satisfies
$\varepsilon^{-1}(\gamma^{u_\varepsilon} - e^{\bar v}) = \gamma^w$
(`main.tex`, proof of Proposition 2, lines 419–429). -/
theorem sub_equilibrium_smul_eq_periodicOrbit [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix ι κ ℝ} {T : ℝ} (hT : 0 < T) (vBar : κ → ℝ)
    {w : ℝ → (κ → ℝ)} {γw γε : ℝ → (ι → ℝ)} {ε : ℝ} (hε : ε ≠ 0)
    (hγw : IsPeriodicOrbit A B T w γw)
    (hγε : IsPeriodicOrbit A B T (perturbedControl vBar w ε) γε) :
    (fun t ↦ ε⁻¹ • (γε t - equilibrium A B vBar)) = γw := by
  let z : ℝ → (ι → ℝ) := fun t ↦ ε⁻¹ • (γε t - equilibrium A B vBar)
  have hz : IsPeriodicOrbit A B T w z := by
    rw [isPeriodicOrbit_iff]
    refine ⟨fun t ↦ by simp [z, hγε.periodic t], fun t ↦ ?_⟩
    have hder : HasDerivAt z
        (ε⁻¹ • (A.mulVec (γε t) + B.mulVec (perturbedControl vBar w ε t) - 0)) t :=
      ((hγε.hasDerivAt t).sub (hasDerivAt_const t (equilibrium A B vBar))).const_smul ε⁻¹
    convert hder using 1
    have hzero : A.mulVec (equilibrium A B vBar) + B.mulVec vBar = 0 :=
      mulVec_equilibrium_add_mulVec hA.isUnit_det B vBar
    rw [sub_zero, perturbedControl_def, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have hdecomp : A.mulVec (γε t) + (B.mulVec vBar + ε • B.mulVec (w t)) =
        A.mulVec (γε t - equilibrium A B vBar) + ε • B.mulVec (w t) := by
      rw [Matrix.mulVec_sub]
      have : A.mulVec (equilibrium A B vBar) = -B.mulVec vBar := eq_neg_of_add_eq_zero_left hzero
      rw [this]
      abel
    rw [hdecomp, smul_add, smul_smul, inv_mul_cancel₀ hε, one_smul]
  exact hz.unique_of_isHurwitzStable hA hT hγw

/-- Uniqueness form of the perturbed periodic orbit: $\gamma^{u_\varepsilon}(t) = e^{\bar v} +
\varepsilon \gamma^w(t)$ whenever $A$ is Hurwitz and $T > 0$. -/
theorem eq_perturbedOrbit_of_isPeriodicOrbit [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix ι κ ℝ} {T : ℝ} (hT : 0 < T) (vBar : κ → ℝ)
    {w : ℝ → (κ → ℝ)} {γw γε : ℝ → (ι → ℝ)} (ε : ℝ)
    (hγw : IsPeriodicOrbit A B T w γw)
    (hγε : IsPeriodicOrbit A B T (perturbedControl vBar w ε) γε) :
    γε = perturbedOrbit A B vBar γw ε :=
  hγε.unique_of_isHurwitzStable hA hT (isPeriodicOrbit_perturbedOrbit hA vBar hγw ε)

/-- If $w$ has zero time average, then its averaged equilibrium $e^{\bar w}$ is zero. -/
theorem avgEquilibrium_eq_zero_of_timeAverage_eq_zero [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) {T : ℝ} {w : ℝ → (κ → ℝ)}
    (hw0 : timeAverage T w = 0) :
    avgEquilibrium A B T w = 0 := by
  rw [avgEquilibrium_def, hw0, equilibrium_zero]

/-- If $w$ has zero time average, then its $T$-periodic orbit $\gamma^w$ also has zero time
average (`main.tex`, proof of Proposition 2, line 449). -/
theorem timeAverage_periodicOrbit_eq_zero_of_timeAverage_eq_zero
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix ι κ ℝ} {T : ℝ} {w : ℝ → (κ → ℝ)} {γw : ℝ → (ι → ℝ)}
    (hγw : IsPeriodicOrbit A B T w γw) (hw : IntervalIntegrable w volume 0 T)
    (hw0 : timeAverage T w = 0) :
    timeAverage T γw = 0 := by
  rw [lemma_1_timeAverage_periodicOrbit_eq_avgEquilibrium hA hγw hw,
    avgEquilibrium_eq_zero_of_timeAverage_eq_zero A B hw0]

private lemma timeAverage_finset_sum {α : Type*} {T : ℝ} (s : Finset α)
    (f : α → ℝ → ℝ) (hf : ∀ a ∈ s, IntervalIntegrable (f a) volume 0 T) :
    timeAverage T (fun t ↦ ∑ a ∈ s, f a t) = ∑ a ∈ s, timeAverage T (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf_a : IntervalIntegrable (f a) volume 0 T := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ b ∈ s, IntervalIntegrable (f b) volume 0 T := fun b hb ↦
      hf b (Finset.mem_insert_of_mem hb)
    have hsum_int : IntervalIntegrable (fun t ↦ ∑ b ∈ s, f b t) volume 0 T := by
      have h1 : (fun t ↦ ∑ b ∈ s, f b t) = ∑ b ∈ s, f b := by ext t; simp
      rw [h1]
      exact IntervalIntegrable.sum s hf_s
    have hfun : (fun t ↦ ∑ b ∈ insert a s, f b t) = f a + fun t ↦ ∑ b ∈ s, f b t := by
      ext t
      simp [Finset.sum_insert ha]
    rw [hfun, timeAverage_add hf_a hsum_int, ih hf_s, Finset.sum_insert ha]

/-- Trace identity for the time average of a quadratic form along a zero-mean periodic orbit:
$$\frac{1}{T}\int_0^T (\gamma^w(t))^\top M \gamma^w(t)\,dt = \mathrm{tr}(M\,\Sigma^w)$$
(`main.tex`, proof of Proposition 2, lines 450–461). -/
theorem timeAverage_quad_eq_trace_mul_orbitCovariance [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {T : ℝ}
    {w : ℝ → (κ → ℝ)} {γw : ℝ → (ι → ℝ)}
    (hγw : IsPeriodicOrbit A B T w γw) (hw0 : timeAverage T w = 0)
    (M : Matrix ι ι ℝ) :
    timeAverage T (fun t ↦ dotProduct (γw t) (M.mulVec (γw t))) =
      (M * orbitCovariance A B T w γw).trace := by
  have he0 : avgEquilibrium A B T w = 0 := avgEquilibrium_eq_zero_of_timeAverage_eq_zero A B hw0
  have hcont_i : ∀ i : ι, Continuous fun t ↦ γw t i := fun i ↦
    (continuous_apply i).comp hγw.continuous
  have hprod_int : ∀ i j : ι, IntervalIntegrable (fun t ↦ M i j * (γw t j * γw t i)) volume 0 T :=
    fun i j ↦ ((continuous_const.mul ((hcont_i j).mul (hcont_i i))).intervalIntegrable 0 T)
  have hsum_int : ∀ i : ι,
      IntervalIntegrable (fun t ↦ ∑ j : ι, M i j * (γw t j * γw t i)) volume 0 T := fun i ↦ by
    have h1 : (fun t ↦ ∑ j : ι, M i j * (γw t j * γw t i)) =
        ∑ j : ι, fun t ↦ M i j * (γw t j * γw t i) := by
      ext t
      simp
    rw [h1]
    exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hprod_int i j
  have hquad_eq : (fun t ↦ dotProduct (γw t) (M.mulVec (γw t))) =
      fun t ↦ ∑ i : ι, ∑ j : ι, M i j * (γw t j * γw t i) := by
    ext t
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hquad_eq, timeAverage_finset_sum Finset.univ _ (fun i _ ↦ hsum_int i)]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [timeAverage_finset_sum Finset.univ _ (fun j _ ↦ hprod_int i j), Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [orbitCovariance_apply, he0]
  simp only [Pi.zero_apply, sub_zero]
  simpa only [smul_eq_mul] using timeAverage_smul T (M i j) (fun t ↦ γw t j * γw t i)

/-- Specialized trace identity for the Hessian $\nabla^2 h(e^{\bar v})$
(`main.tex`, proof of Proposition 2, lines 450–461). -/
theorem timeAverage_hessian_quad_eq_trace_mul_orbitCovariance
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {T : ℝ}
    (h : (ι → ℝ) → ℝ) (vBar : κ → ℝ) {w : ℝ → (κ → ℝ)} {γw : ℝ → (ι → ℝ)}
    (hγw : IsPeriodicOrbit A B T w γw) (hw0 : timeAverage T w = 0) :
    timeAverage T
        (fun t ↦ dotProduct (γw t) ((hessianMatrix h (equilibrium A B vBar)).mulVec (γw t))) =
      (hessianMatrix h (equilibrium A B vBar) * orbitCovariance A B T w γw).trace :=
  timeAverage_quad_eq_trace_mul_orbitCovariance hγw hw0 (hessianMatrix h (equilibrium A B vBar))

private lemma continuous_fderiv_fderiv_of_contDiff_two [Fintype ι]
    {h : (ι → ℝ) → ℝ} (hh : ContDiff ℝ 2 h) :
    Continuous (fderiv ℝ (fderiv ℝ h)) := by
  have h1 : ContDiff ℝ (1 : ℕ∞) (fderiv ℝ h) := hh.fderiv_right (m := 1) (by norm_num)
  have h0 : ContDiff ℝ (0 : ℕ∞) (fderiv ℝ (fderiv ℝ h)) := h1.fderiv_right (m := 0) (by norm_num)
  exact h0.continuous

private lemma integral_one_sub_zero_one : ∫ s in (0 : ℝ)..1, (1 - s) = 1 / 2 := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - s) s := fun s _ ↦ by
    have h1 := (hasDerivAt_id' s).sub (((hasDerivAt_pow 2 s).div_const 2))
    convert h1 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
  norm_num

/-- Exact second-order integral Taylor remainder representation for the perturbed GOE:
$$\mathrm{GOE}(u_\varepsilon) = \varepsilon^2 \cdot \frac{1}{T}\int_0^T \left(\int_0^1
(1 - s)\,D^2 h(e^{\bar v} + (s\varepsilon)\bullet \gamma^w(t))(\gamma^w(t))(\gamma^w(t))\,ds
\right) dt.$$ -/
theorem gainOfEntrainment_perturbed_eq_integral_remainder
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix ι κ ℝ} {h : (ι → ℝ) → ℝ} (hh : ContDiff ℝ 2 h)
    {T : ℝ} (hT : T ≠ 0) (vBar : κ → ℝ) {w : ℝ → (κ → ℝ)} {γw : ℝ → (ι → ℝ)}
    (hγw : IsPeriodicOrbit A B T w γw) (hw : IntervalIntegrable w volume 0 T)
    (hw0 : timeAverage T w = 0) (ε : ℝ) :
    gainOfEntrainment A B h T (perturbedControl vBar w ε) (perturbedOrbit A B vBar γw ε) =
      ε ^ 2 * timeAverage T (fun t ↦
        ∫ s in (0 : ℝ)..1,
          (1 - s) * fderiv ℝ (fderiv ℝ h)
            (equilibrium A B vBar + (s * ε) • γw t) (γw t) (γw t)) := by
  let e : ι → ℝ := equilibrium A B vBar
  let R : ℝ → ℝ := fun t ↦
    ∫ s in (0 : ℝ)..1, (1 - s) * fderiv ℝ (fderiv ℝ h) (e + (s * ε) • γw t) (γw t) (γw t)
  have hpoint : ∀ t : ℝ, h (perturbedOrbit A B vBar γw ε t) =
      h e + ε * fderiv ℝ h e (γw t) + ε ^ 2 * R t := by
    intro t
    have hrem := Convex.taylorRemainder_eq_integral_fderiv_fderiv
      (f := h) (U := Set.univ) isOpen_univ hh.contDiffOn (x := e + ε • γw t) (y := e)
      (Set.subset_univ _)
    rw [Convex.taylorRemainder_def, add_sub_cancel_left] at hrem
    have hlin : fderiv ℝ h e (ε • γw t) = ε * fderiv ℝ h e (γw t) := by
      rw [map_smul, smul_eq_mul]
    have hint_eq : (∫ s in (0 : ℝ)..1, (1 - s) •
        fderiv ℝ (fderiv ℝ h) (e + s • (ε • γw t)) (ε • γw t) (ε • γw t)) = ε ^ 2 * R t := by
      have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          (1 - s) • fderiv ℝ (fderiv ℝ h) (e + s • (ε • γw t)) (ε • γw t) (ε • γw t) =
            ε ^ 2 * ((1 - s) * fderiv ℝ (fderiv ℝ h) (e + (s * ε) • γw t) (γw t) (γw t)) := by
        intro s _
        simp only [smul_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    rw [perturbedOrbit_def]
    linarith [hrem, hlin, hint_eq]
  have hh_cont : Continuous fun t ↦ h (perturbedOrbit A B vBar γw ε t) := by
    have hcont_orb : Continuous (perturbedOrbit A B vBar γw ε) := by
      change Continuous fun t ↦ equilibrium A B vBar + ε • γw t
      exact continuous_const.add (hγw.continuous.const_smul ε)
    exact hh.continuous.comp hcont_orb
  have hlin_cont : Continuous fun t ↦ ε * fderiv ℝ h e (γw t) :=
    continuous_const.mul ((fderiv ℝ h e).continuous.comp hγw.continuous)
  have hrem_int : IntervalIntegrable (fun t ↦ ε ^ 2 * R t) volume 0 T := by
    have heq : (fun t ↦ ε ^ 2 * R t) =
        fun t ↦ h (perturbedOrbit A B vBar γw ε t) - (h e + ε * fderiv ℝ h e (γw t)) := by
      ext t
      linarith [hpoint t]
    rw [heq]
    exact (hh_cont.sub (continuous_const.add hlin_cont)).intervalIntegrable 0 T
  have hlin_avg : timeAverage T (fun t ↦ ε * fderiv ℝ h e (γw t)) = 0 := by
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm (fderiv ℝ h e)
      (hγw.intervalIntegrable 0 T)
    have hγw0 : timeAverage T γw = 0 :=
      timeAverage_periodicOrbit_eq_zero_of_timeAverage_eq_zero hA hγw hw hw0
    have h1 : timeAverage T (fun t ↦ fderiv ℝ h e (γw t)) = fderiv ℝ h e (timeAverage T γw) := by
      rw [timeAverage_def, timeAverage_def, map_smul, hcomm]
    calc timeAverage T (fun t ↦ ε * fderiv ℝ h e (γw t))
        = ε * timeAverage T (fun t ↦ fderiv ℝ h e (γw t)) := by
          simpa only [smul_eq_mul] using timeAverage_smul T ε (fun t ↦ fderiv ℝ h e (γw t))
      _ = ε * fderiv ℝ h e (timeAverage T γw) := by rw [h1]
      _ = 0 := by rw [hγw0, map_zero, mul_zero]
  rw [gainOfEntrainment_def, avgEquilibrium_perturbedControl A B hT vBar hw hw0 ε]
  have hfn : (fun t ↦ h (perturbedOrbit A B vBar γw ε t)) =
      ((fun _ : ℝ ↦ h e) + (fun t ↦ ε * fderiv ℝ h e (γw t))) + (fun t ↦ ε ^ 2 * R t) := by
    ext t
    exact hpoint t
  have h12 : IntervalIntegrable
      ((fun _ : ℝ ↦ h e) + (fun t ↦ ε * fderiv ℝ h e (γw t))) volume 0 T :=
    intervalIntegrable_const.add (hlin_cont.intervalIntegrable 0 T)
  rw [hfn, timeAverage_add h12 hrem_int,
    timeAverage_add intervalIntegrable_const (hlin_cont.intervalIntegrable 0 T),
    timeAverage_const hT, hlin_avg, add_zero, add_sub_cancel_left]
  simpa only [smul_eq_mul] using timeAverage_smul T (ε ^ 2) R

/-- **Proposition 2 (`\label{prop:perturb}`, first part of Eq. (9), `main.tex`, lines 377–389)**:
For a $C^2$ output $h$, Hurwitz $A$, $T > 0$, and $T$-periodic zero-average perturbation $w$ with
entrained orbit $\gamma^w$,
$$\mathrm{GOE}(u_\varepsilon)
  = \frac{\varepsilon^2}{2T}\int_0^T (\gamma^w(t))^\top \nabla^2 h(e^{\bar v})\gamma^w(t)\,dt
    + o(\varepsilon^2) \qquad (\varepsilon \to 0).$$ -/
theorem prop_2_gainOfEntrainment_secondOrder_integral_isLittleO
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix ι κ ℝ} {h : (ι → ℝ) → ℝ} (hh : ContDiff ℝ 2 h)
    {T : ℝ} (hT : 0 < T) (vBar : κ → ℝ) {w : ℝ → (κ → ℝ)} {γw : ℝ → (ι → ℝ)}
    (hγw : IsPeriodicOrbit A B T w γw) (hw : IntervalIntegrable w volume 0 T)
    (hw0 : timeAverage T w = 0) :
    (fun ε : ℝ ↦
      gainOfEntrainment A B h T (perturbedControl vBar w ε) (perturbedOrbit A B vBar γw ε) -
        (ε ^ 2 / 2) * timeAverage T
          (fun t ↦ dotProduct (γw t) ((hessianMatrix h (equilibrium A B vBar)).mulVec (γw t))))
      =o[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) := by
  let e : ι → ℝ := equilibrium A B vBar
  let Φ : (ι → ℝ) → ((ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ)) := fderiv ℝ (fderiv ℝ h)
  have hΦ_cont : Continuous Φ := continuous_fderiv_fderiv_of_contDiff_two hh
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hγw.continuous.continuousOn
  let C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right C₀ 0
  have hγw_bd : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖γw t‖ ≤ C := fun t ht ↦
    (hC₀ t ht).trans (le_max_left C₀ 0)
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let δ : ℝ := c / (C ^ 2 + 1)
  have hδ_pos : 0 < δ := div_pos hc (by positivity)
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.1 (hΦ_cont.continuousAt (x := e)) δ hδ_pos
  let ρ : ℝ := r / (C + 1)
  have hρ_pos : 0 < ρ := div_pos hr_pos (by linarith)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ_pos] with ε hε_ball
  have hε_abs : |ε| < ρ := by
    simpa [Metric.mem_ball, Real.dist_eq] using hε_ball
  let R : ℝ → ℝ := fun t ↦
    ∫ s in (0 : ℝ)..1, (1 - s) * Φ (e + (s * ε) • γw t) (γw t) (γw t)
  let Q : ℝ → ℝ := fun t ↦ (1 / 2) * Φ e (γw t) (γw t)
  have hGOE := gainOfEntrainment_perturbed_eq_integral_remainder hA hh hT.ne' vBar hγw hw hw0 ε
  have hQ_eq : (ε ^ 2 / 2) * timeAverage T
      (fun t ↦ dotProduct (γw t) ((hessianMatrix h e).mulVec (γw t))) =
      ε ^ 2 * timeAverage T Q := by
    have hdot : (fun t ↦ dotProduct (γw t) ((hessianMatrix h e).mulVec (γw t))) =
        fun t ↦ Φ e (γw t) (γw t) := by
      ext t
      exact dotProduct_mulVec_hessianMatrix h e (γw t) (γw t)
    rw [hdot]
    have hsmul : timeAverage T Q = (1 / 2) * timeAverage T (fun t ↦ Φ e (γw t) (γw t)) := by
      simpa only [Q, smul_eq_mul] using timeAverage_smul T (1 / 2) (fun t ↦ Φ e (γw t) (γw t))
    rw [hsmul]
    ring
  have hR_cont : Continuous R := by
    let F : ℝ × ℝ → ℝ := fun p ↦ (1 - p.2) * Φ (e + (p.2 * ε) • γw p.1) (γw p.1) (γw p.1)
    have hF_cont : Continuous F := by
      have harg : Continuous fun p : ℝ × ℝ ↦ e + (p.2 * ε) • γw p.1 :=
        continuous_const.add ((continuous_snd.mul continuous_const).smul
          (hγw.continuous.comp continuous_fst))
      have h1 : Continuous fun p : ℝ × ℝ ↦ (Φ (e + (p.2 * ε) • γw p.1)) (γw p.1) :=
        isBoundedBilinearMap_apply.continuous.comp
          ((hΦ_cont.comp harg).prodMk (hγw.continuous.comp continuous_fst))
      have h2 : Continuous fun p : ℝ × ℝ ↦ ((Φ (e + (p.2 * ε) • γw p.1)) (γw p.1)) (γw p.1) :=
        isBoundedBilinearMap_apply.continuous.comp (h1.prodMk (hγw.continuous.comp continuous_fst))
      exact (continuous_const.sub continuous_snd).mul h2
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont 0 1
  have hQ_cont : Continuous Q := by
    have h1 : Continuous fun t : ℝ ↦ (Φ e) (γw t) := (Φ e).continuous.comp hγw.continuous
    have h2 : Continuous fun t : ℝ ↦ ((Φ e) (γw t)) (γw t) :=
      isBoundedBilinearMap_apply.continuous.comp (h1.prodMk hγw.continuous)
    exact continuous_const.mul h2
  have hdiff_eq : gainOfEntrainment A B h T (perturbedControl vBar w ε)
        (perturbedOrbit A B vBar γw ε) -
      (ε ^ 2 / 2) * timeAverage T
        (fun t ↦ dotProduct (γw t) ((hessianMatrix h e).mulVec (γw t))) =
      ε ^ 2 * timeAverage T (R - Q) := by
    rw [hGOE, hQ_eq, ← mul_sub,
      timeAverage_sub (hR_cont.intervalIntegrable 0 T) (hQ_cont.intervalIntegrable 0 T)]
  have hpoint_bd : ∀ t ∈ Set.uIoc (0 : ℝ) T, ‖(R - Q) t‖ ≤ c := by
    intro t ht
    rw [Set.uIoc_of_le hT.le] at ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
    have hQ_int : Q t = ∫ s in (0 : ℝ)..1, (1 - s) * Φ e (γw t) (γw t) := by
      rw [intervalIntegral.integral_mul_const, integral_one_sub_zero_one]
    have hinner_cont1 : Continuous fun s : ℝ ↦
        (1 - s) * Φ (e + (s * ε) • γw t) (γw t) (γw t) := by
      have harg : Continuous fun s : ℝ ↦ e + (s * ε) • γw t :=
        continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
      have h1 : Continuous fun s : ℝ ↦ Φ (e + (s * ε) • γw t) (γw t) :=
        (ContinuousLinearMap.apply ℝ ((ι → ℝ) →L[ℝ] ℝ) (γw t)).continuous.comp (hΦ_cont.comp harg)
      have h2 : Continuous fun s : ℝ ↦ Φ (e + (s * ε) • γw t) (γw t) (γw t) :=
        (ContinuousLinearMap.apply ℝ ℝ (γw t)).continuous.comp h1
      exact (continuous_const.sub continuous_id).mul h2
    have hinner_cont2 : Continuous fun s : ℝ ↦ (1 - s) * Φ e (γw t) (γw t) :=
      (continuous_const.sub continuous_id).mul continuous_const
    have hsub_int : (R - Q) t = ∫ s in (0 : ℝ)..1,
        (1 - s) * ((Φ (e + (s * ε) • γw t) - Φ e) (γw t) (γw t)) := by
      simp only [Pi.sub_apply, R, hQ_int]
      rw [← intervalIntegral.integral_sub (hinner_cont1.intervalIntegrable 0 1)
        (hinner_cont2.intervalIntegrable 0 1)]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [sub_apply]
      ring
    rw [hsub_int]
    have hs_bd : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
        ‖(1 - s) * ((Φ (e + (s * ε) • γw t) - Φ e) (γw t) (γw t))‖ ≤ δ * C ^ 2 := by
      intro s hs
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hdist : dist (e + (s * ε) • γw t) e < r := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_pos hs.1]
        have hstep1 : s * |ε| * ‖γw t‖ ≤ 1 * |ε| * C := by
          have h1 : s * |ε| ≤ 1 * |ε| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg ε)
          exact mul_le_mul h1 (hγw_bd t htIcc) (norm_nonneg _) (by positivity)
        have hstep2 : |ε| * C < r := by
          calc |ε| * C ≤ ρ * C := mul_le_mul_of_nonneg_right hε_abs.le hC_nonneg
            _ = r * (C / (C + 1)) := by simp only [ρ]; ring
            _ < r * 1 := by
              refine mul_lt_mul_of_pos_left ?_ hr_pos
              rw [div_lt_one (by linarith)]
              linarith
            _ = r := mul_one r
        linarith
      have hΦ_diff : ‖Φ (e + (s * ε) • γw t) - Φ e‖ ≤ δ := by
        have := hr hdist
        rw [dist_eq_norm] at this
        exact this.le
      have h1s : ‖1 - s‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hs.2)]
        linarith [hs.1]
      have hquad_norm : ‖(Φ (e + (s * ε) • γw t) - Φ e) (γw t) (γw t)‖ ≤ δ * C ^ 2 := by
        calc ‖(Φ (e + (s * ε) • γw t) - Φ e) (γw t) (γw t)‖
            ≤ ‖(Φ (e + (s * ε) • γw t) - Φ e) (γw t)‖ * ‖γw t‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖Φ (e + (s * ε) • γw t) - Φ e‖ * ‖γw t‖) * ‖γw t‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ (δ * C) * C := by
              refine mul_le_mul (mul_le_mul hΦ_diff (hγw_bd t htIcc) (norm_nonneg _) hδ_pos.le)
                (hγw_bd t htIcc) (norm_nonneg _) (by positivity)
          _ = δ * C ^ 2 := by ring
      rw [norm_mul]
      calc ‖1 - s‖ * ‖(Φ (e + (s * ε) • γw t) - Φ e) (γw t) (γw t)‖
          ≤ 1 * (δ * C ^ 2) := mul_le_mul h1s hquad_norm (norm_nonneg _) zero_le_one
        _ = δ * C ^ 2 := one_mul _
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hs_bd
    have hδC : δ * C ^ 2 ≤ c := by
      simp only [δ]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    calc ‖∫ s in (0 : ℝ)..1, (1 - s) * ((Φ (e + (s * ε) • γw t) - Φ e) (γw t) (γw t))‖
        ≤ δ * C ^ 2 * |1 - 0| := hint_bd
      _ = δ * C ^ 2 := by norm_num
      _ ≤ c := hδC
  have havg_bd : ‖timeAverage T (R - Q)‖ ≤ c := by
    rw [timeAverage_real_eq, norm_mul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hT)]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpoint_bd
    have hsub : |T - 0| = T := by rw [sub_zero, abs_of_pos hT]
    rw [hsub] at h1
    calc (1 / T) * ‖∫ t in (0 : ℝ)..T, (R - Q) t‖
        ≤ (1 / T) * (c * T) := mul_le_mul_of_nonneg_left h1 (one_div_pos.2 hT).le
      _ = c := by field_simp [hT.ne']
  rw [hdiff_eq, norm_mul, mul_comm ‖ε ^ 2‖]
  exact mul_le_mul_of_nonneg_right havg_bd (norm_nonneg _)

/-- **Proposition 2 (`\label{prop:perturb}`, trace form of Eq. (9), `main.tex`, lines 377–398)**:
$$\mathrm{GOE}(u_\varepsilon)
  = \frac{\varepsilon^2}{2}\mathrm{tr}(\nabla^2 h(e^{\bar v})\,\Sigma^w) + o(\varepsilon^2)
  \qquad (\varepsilon \to 0).$$ -/
theorem prop_2_gainOfEntrainment_secondOrder_trace_isLittleO
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix ι κ ℝ} {h : (ι → ℝ) → ℝ} (hh : ContDiff ℝ 2 h)
    {T : ℝ} (hT : 0 < T) (vBar : κ → ℝ) {w : ℝ → (κ → ℝ)} {γw : ℝ → (ι → ℝ)}
    (hγw : IsPeriodicOrbit A B T w γw) (hw : IntervalIntegrable w volume 0 T)
    (hw0 : timeAverage T w = 0) :
    (fun ε : ℝ ↦
      gainOfEntrainment A B h T (perturbedControl vBar w ε) (perturbedOrbit A B vBar γw ε) -
        (ε ^ 2 / 2) * (hessianMatrix h (equilibrium A B vBar) * orbitCovariance A B T w γw).trace)
      =o[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) := by
  rw [← timeAverage_hessian_quad_eq_trace_mul_orbitCovariance h vBar hγw hw0]
  exact prop_2_gainOfEntrainment_secondOrder_integral_isLittleO hA hh hT vBar hγw hw hw0

end PerturbationAnalysis

/-! ### Subsection II-B: Convexity, Example 4, Bregman divergence, and Remark 7 -/

section ConvexityAndBregman

private lemma submodule_subset_intrinsicInterior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Submodule ℝ E) :
    (S : Set E) ⊆ intrinsicInterior ℝ (S : Set E) := by
  intro x hx
  rw [mem_intrinsicInterior]
  refine ⟨⟨x, subset_affineSpan ℝ (S : Set E) hx⟩, ?_, rfl⟩
  have hpre : ((↑) ⁻¹' (S : Set E) : Set (affineSpan ℝ (S : Set E))) = Set.univ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    have hle : affineSpan ℝ (S : Set E) ≤ S.toAffineSubspace :=
      affineSpan_le.2 (subset_rfl : (S : Set E) ⊆ (S.toAffineSubspace : Set E))
    exact hle y.2
  rw [hpre, interior_univ]
  exact Set.mem_univ _

/-- A convex function on a linear subspace of a finite-dimensional real normed space is
automatically continuous on that subspace. -/
theorem continuousOn_of_convexOn_submodule {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Submodule ℝ E} {h : E → ℝ}
    (hh : ConvexOn ℝ (S : Set E) h) :
    ContinuousOn h (S : Set E) :=
  hh.continuousOn_intrinsicInterior.mono (submodule_subset_intrinsicInterior S)

/-- A concave function on a linear subspace of a finite-dimensional real normed space is
automatically continuous on that subspace. -/
theorem continuousOn_of_concaveOn_submodule {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Submodule ℝ E} {h : E → ℝ}
    (hh : ConcaveOn ℝ (S : Set E) h) :
    ContinuousOn h (S : Set E) :=
  hh.continuousOn_intrinsicInterior.mono (submodule_subset_intrinsicInterior S)

private lemma timeAverage_eq_setAverage_Ioc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) (f : ℝ → E) :
    timeAverage T f = ⨍ t in Set.Ioc 0 T, f t ∂volume := by
  rw [timeAverage_def, intervalIntegral.integral_of_le hT.le, setAverage_eq,
    Real.volume_real_Ioc_of_le hT.le, sub_zero]

private lemma volume_Ioc_ne_zero {T : ℝ} (hT : 0 < T) :
    volume (Set.Ioc (0 : ℝ) T) ≠ 0 := by
  rw [Real.volume_Ioc, sub_zero]
  exact (ENNReal.ofReal_pos.2 hT).ne'

private lemma eq_const_of_ae_eq_const_on_Ioc {E : Type*} [TopologicalSpace E] [T2Space E]
    {T : ℝ} (hT : 0 < T) {γ : ℝ → E} {c : E}
    (hcont : Continuous γ) (hper : Function.Periodic γ T)
    (hae : γ =ᵐ[volume.restrict (Set.Ioc 0 T)] Function.const ℝ c) :
    ∀ t : ℝ, γ t = c := by
  have hIoo : ∀ t ∈ Set.Ioo (0 : ℝ) T, γ t = c := by
    intro t ht
    by_contra hne
    have hopen : IsOpen {s : ℝ | γ s ≠ c} := isOpen_ne_fun hcont continuous_const
    have hmem : t ∈ {s : ℝ | γ s ≠ c} ∩ Set.Ioo 0 T := ⟨hne, ht⟩
    have hU_open : IsOpen ({s : ℝ | γ s ≠ c} ∩ Set.Ioo 0 T) := hopen.inter isOpen_Ioo
    have hU_pos : 0 < volume ({s : ℝ | γ s ≠ c} ∩ Set.Ioo 0 T) :=
      hU_open.measure_pos volume ⟨t, hmem⟩
    have hsub : {s : ℝ | γ s ≠ c} ∩ Set.Ioo 0 T ⊆ {s : ℝ | γ s ≠ c} ∩ Set.Ioc 0 T :=
      Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self
    have hzero : volume ({s : ℝ | γ s ≠ c} ∩ Set.Ioc 0 T) = 0 := by
      have h1 : (volume.restrict (Set.Ioc 0 T)) {s : ℝ | γ s ≠ c} = 0 := ae_iff.1 hae
      rwa [Measure.restrict_apply' measurableSet_Ioc] at h1
    exact hU_pos.ne' (measure_mono_null hsub hzero)
  have hIcc : ∀ t ∈ Set.Icc (0 : ℝ) T, γ t = c := by
    have hclosed : IsClosed {s : ℝ | γ s = c} := isClosed_eq hcont continuous_const
    have hsub : closure (Set.Ioo (0 : ℝ) T) ⊆ {s : ℝ | γ s = c} :=
      closure_minimal hIoo hclosed
    rw [closure_Ioo hT.ne] at hsub
    exact fun t ht ↦ hsub ht
  intro t
  let t₀ : ℝ := t - ⌊t / T⌋ • T
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) T := by
    refine ⟨?_, ?_⟩
    · simp only [t₀, zsmul_eq_mul, sub_nonneg]
      exact (le_div_iff₀ hT).1 (Int.floor_le (t / T))
    · simp only [t₀, zsmul_eq_mul, sub_le_iff_le_add]
      have h1 := (div_lt_iff₀ hT).1 (Int.lt_floor_add_one (t / T))
      linarith
  have hper_eq : γ t₀ = γ t := by
    simpa [t₀, sub_eq_add_neg, ← neg_zsmul] using hper.zsmul (-⌊t / T⌋) t
  rw [← hper_eq]
  exact hIcc t₀ ht₀_mem

/-- **Proposition 3 (`\label{prop:convex_h}`, convex case, `main.tex`, lines 621–631)**:
If $h$ is convex when restricted to the controllable subspace $\mathcal C$, then
$\mathrm{GOE}(v) \ge 0$ for every $T$-periodic control $v$. -/
theorem prop_3_gainOfEntrainment_nonneg_of_convexOn_reachableSubmodule
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix ι κ ℝ} {h : (ι → ℝ) → ℝ} {T : ℝ} (hT : 0 < T)
    {v : ℝ → (κ → ℝ)} {γ : ℝ → (ι → ℝ)}
    (hγ : IsPeriodicOrbit A B T v γ) (hv : IntervalIntegrable v volume 0 T)
    (hh : ConvexOn ℝ (Matrix.reachableSubmodule A B : Set (ι → ℝ)) h) :
    0 ≤ gainOfEntrainment A B h T v γ := by
  let C : Submodule ℝ (ι → ℝ) := Matrix.reachableSubmodule A B
  have hcontOn : ContinuousOn h (C : Set (ι → ℝ)) := continuousOn_of_convexOn_submodule hh
  have hclosed : IsClosed (C : Set (ι → ℝ)) := C.isClosed_of_finiteDimensional
  have hmem : ∀ t : ℝ, γ t ∈ (C : Set (ι → ℝ)) := periodicOrbit_mem_reachableSubmodule hA hT hγ
  have hhγ_cont : Continuous (h ∘ γ) := hcontOn.comp_continuous hγ.continuous hmem
  have hjensen := hh.map_set_average_le hcontOn hclosed (volume_Ioc_ne_zero hT)
    measure_Ioc_lt_top.ne (Filter.Eventually.of_forall hmem)
    hγ.continuous.integrableOn_Ioc hhγ_cont.integrableOn_Ioc
  rw [← timeAverage_eq_setAverage_Ioc hT, ← timeAverage_eq_setAverage_Ioc hT,
    lemma_1_timeAverage_periodicOrbit_eq_avgEquilibrium hA hγ hv] at hjensen
  rw [gainOfEntrainment_def]
  exact sub_nonneg.2 hjensen

/-- **Proposition 3 (`\label{prop:convex_h}`, concave case, `main.tex`, lines 621–631)**:
If $h$ is concave when restricted to the controllable subspace $\mathcal C$, then
$\mathrm{GOE}(v) \le 0$ for every $T$-periodic control $v$. -/
theorem prop_3_gainOfEntrainment_nonpos_of_concaveOn_reachableSubmodule
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix ι κ ℝ} {h : (ι → ℝ) → ℝ} {T : ℝ} (hT : 0 < T)
    {v : ℝ → (κ → ℝ)} {γ : ℝ → (ι → ℝ)}
    (hγ : IsPeriodicOrbit A B T v γ) (hv : IntervalIntegrable v volume 0 T)
    (hh : ConcaveOn ℝ (Matrix.reachableSubmodule A B : Set (ι → ℝ)) h) :
    gainOfEntrainment A B h T v γ ≤ 0 := by
  let C : Submodule ℝ (ι → ℝ) := Matrix.reachableSubmodule A B
  have hcontOn : ContinuousOn h (C : Set (ι → ℝ)) := continuousOn_of_concaveOn_submodule hh
  have hclosed : IsClosed (C : Set (ι → ℝ)) := C.isClosed_of_finiteDimensional
  have hmem : ∀ t : ℝ, γ t ∈ (C : Set (ι → ℝ)) := periodicOrbit_mem_reachableSubmodule hA hT hγ
  have hhγ_cont : Continuous (h ∘ γ) := hcontOn.comp_continuous hγ.continuous hmem
  have hjensen := hh.le_map_set_average hcontOn hclosed (volume_Ioc_ne_zero hT)
    measure_Ioc_lt_top.ne (Filter.Eventually.of_forall hmem)
    hγ.continuous.integrableOn_Ioc hhγ_cont.integrableOn_Ioc
  rw [← timeAverage_eq_setAverage_Ioc hT, ← timeAverage_eq_setAverage_Ioc hT,
    lemma_1_timeAverage_periodicOrbit_eq_avgEquilibrium hA hγ hv] at hjensen
  rw [gainOfEntrainment_def]
  exact sub_nonpos.2 hjensen

/-- **Proposition 3 (`\label{prop:convex_h}`, strictly convex case, `main.tex`, lines 627–628)**:
If $h$ is strictly convex on $\mathcal C$ and $\gamma^v$ is nonconstant, then
$\mathrm{GOE}(v) > 0$. -/
theorem prop_3_gainOfEntrainment_pos_of_strictConvexOn_reachableSubmodule
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix ι κ ℝ} {h : (ι → ℝ) → ℝ} {T : ℝ} (hT : 0 < T)
    {v : ℝ → (κ → ℝ)} {γ : ℝ → (ι → ℝ)}
    (hγ : IsPeriodicOrbit A B T v γ) (hv : IntervalIntegrable v volume 0 T)
    (hh : StrictConvexOn ℝ (Matrix.reachableSubmodule A B : Set (ι → ℝ)) h)
    (hnc : ¬ ∃ c : ι → ℝ, ∀ t : ℝ, γ t = c) :
    0 < gainOfEntrainment A B h T v γ := by
  let C : Submodule ℝ (ι → ℝ) := Matrix.reachableSubmodule A B
  have hcontOn : ContinuousOn h (C : Set (ι → ℝ)) :=
    continuousOn_of_convexOn_submodule hh.convexOn
  have hclosed : IsClosed (C : Set (ι → ℝ)) := C.isClosed_of_finiteDimensional
  have hmem : ∀ t : ℝ, γ t ∈ (C : Set (ι → ℝ)) := periodicOrbit_mem_reachableSubmodule hA hT hγ
  have hhγ_cont : Continuous (h ∘ γ) := hcontOn.comp_continuous hγ.continuous hmem
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hdisj := hh.ae_eq_const_or_map_average_lt (μ := volume.restrict (Set.Ioc 0 T))
    hcontOn hclosed (Filter.Eventually.of_forall hmem)
    hγ.continuous.integrableOn_Ioc hhγ_cont.integrableOn_Ioc
  rcases hdisj with hae | hlt
  · exfalso
    exact hnc ⟨_, eq_const_of_ae_eq_const_on_Ioc hT hγ.continuous hγ.periodic hae⟩
  · rw [← timeAverage_eq_setAverage_Ioc hT, ← timeAverage_eq_setAverage_Ioc hT,
      lemma_1_timeAverage_periodicOrbit_eq_avgEquilibrium hA hγ hv] at hlt
    rw [gainOfEntrainment_def]
    exact sub_pos.2 hlt

/-- **Proposition 3 (`\label{prop:convex_h}`, strictly concave case, `main.tex`, lines 627–628)**:
If $h$ is strictly concave on $\mathcal C$ and $\gamma^v$ is nonconstant, then
$\mathrm{GOE}(v) < 0$. -/
theorem prop_3_gainOfEntrainment_neg_of_strictConcaveOn_reachableSubmodule
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix ι κ ℝ} {h : (ι → ℝ) → ℝ} {T : ℝ} (hT : 0 < T)
    {v : ℝ → (κ → ℝ)} {γ : ℝ → (ι → ℝ)}
    (hγ : IsPeriodicOrbit A B T v γ) (hv : IntervalIntegrable v volume 0 T)
    (hh : StrictConcaveOn ℝ (Matrix.reachableSubmodule A B : Set (ι → ℝ)) h)
    (hnc : ¬ ∃ c : ι → ℝ, ∀ t : ℝ, γ t = c) :
    gainOfEntrainment A B h T v γ < 0 := by
  let C : Submodule ℝ (ι → ℝ) := Matrix.reachableSubmodule A B
  have hcontOn : ContinuousOn h (C : Set (ι → ℝ)) :=
    continuousOn_of_concaveOn_submodule hh.concaveOn
  have hclosed : IsClosed (C : Set (ι → ℝ)) := C.isClosed_of_finiteDimensional
  have hmem : ∀ t : ℝ, γ t ∈ (C : Set (ι → ℝ)) := periodicOrbit_mem_reachableSubmodule hA hT hγ
  have hhγ_cont : Continuous (h ∘ γ) := hcontOn.comp_continuous hγ.continuous hmem
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hdisj := hh.ae_eq_const_or_lt_map_average (μ := volume.restrict (Set.Ioc 0 T))
    hcontOn hclosed (Filter.Eventually.of_forall hmem)
    hγ.continuous.integrableOn_Ioc hhγ_cont.integrableOn_Ioc
  rcases hdisj with hae | hlt
  · exfalso
    exact hnc ⟨_, eq_const_of_ae_eq_const_on_Ioc hT hγ.continuous hγ.periodic hae⟩
  · rw [← timeAverage_eq_setAverage_Ioc hT, ← timeAverage_eq_setAverage_Ioc hT,
      lemma_1_timeAverage_periodicOrbit_eq_avgEquilibrium hA hγ hv] at hlt
    rw [gainOfEntrainment_def]
    exact sub_neg.2 hlt

/-- If $h$ is both convex and concave on the controllable subspace $\mathcal C$, then
$\mathrm{GOE}(v) = 0$ (`main.tex`, line 638). -/
theorem gainOfEntrainment_eq_zero_of_convexOn_and_concaveOn
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix ι κ ℝ} {h : (ι → ℝ) → ℝ} {T : ℝ} (hT : 0 < T)
    {v : ℝ → (κ → ℝ)} {γ : ℝ → (ι → ℝ)}
    (hγ : IsPeriodicOrbit A B T v γ) (hv : IntervalIntegrable v volume 0 T)
    (hconv : ConvexOn ℝ (Matrix.reachableSubmodule A B : Set (ι → ℝ)) h)
    (hconc : ConcaveOn ℝ (Matrix.reachableSubmodule A B : Set (ι → ℝ)) h) :
    gainOfEntrainment A B h T v γ = 0 :=
  le_antisymm
    (prop_3_gainOfEntrainment_nonpos_of_concaveOn_reachableSubmodule hA hT hγ hv hconc)
    (prop_3_gainOfEntrainment_nonneg_of_convexOn_reachableSubmodule hA hT hγ hv hconv)

/-- Every affine (in particular linear) output function $h(x) = c^\top x + d$ is both convex and
concave on $\mathcal C$, hence has $\mathrm{GOE}(v) = 0$ (`main.tex`, line 638). -/
theorem gainOfEntrainment_eq_zero_of_linear_on_reachableSubmodule
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix ι κ ℝ} {T : ℝ} (hT : 0 < T)
    {v : ℝ → (κ → ℝ)} {γ : ℝ → (ι → ℝ)}
    (hγ : IsPeriodicOrbit A B T v γ) (hv : IntervalIntegrable v volume 0 T)
    (c : ι → ℝ) (d : ℝ) :
    gainOfEntrainment A B (fun x ↦ dotProduct c x + d) T v γ = 0 := by
  have hconv : ConvexOn ℝ (Matrix.reachableSubmodule A B : Set (ι → ℝ))
      (fun x ↦ dotProduct c x + d) := by
    refine ⟨(Matrix.reachableSubmodule A B).convex, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have heq : a * (c ⬝ᵥ x) + b * (c ⬝ᵥ y) + d =
        a * (c ⬝ᵥ x + d) + b * (c ⬝ᵥ y + d) := by
      have hd : d = (a + b) * d := by rw [hab, one_mul]
      linarith
    exact heq.le
  have hconc : ConcaveOn ℝ (Matrix.reachableSubmodule A B : Set (ι → ℝ))
      (fun x ↦ dotProduct c x + d) := by
    refine ⟨(Matrix.reachableSubmodule A B).convex, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have heq : a * (c ⬝ᵥ x) + b * (c ⬝ᵥ y) + d =
        a * (c ⬝ᵥ x + d) + b * (c ⬝ᵥ y + d) := by
      have hd : d = (a + b) * d := by rw [hab, one_mul]
      linarith
    exact heq.ge
  exact gainOfEntrainment_eq_zero_of_convexOn_and_concaveOn hA hT hγ hv hconv hconc

/-! #### Example 4 (`main.tex`, lines 669–683) -/

/-- State matrix $A = \begin{bmatrix} -2 & 1 \\ 1 & -2 \end{bmatrix}$ in Example 4. -/
def example4A : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 1; 1, -2]

/-- Input matrix $B = \begin{bmatrix} 1 \\ 1 \end{bmatrix}$ in Example 4. -/
def example4B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]

/-- Output function $h(x) = x_1 x_2$ in Example 4. -/
def example4Output (x : Fin 2 → ℝ) : ℝ := x 0 * x 1

theorem example4A_def : example4A = !![-2, 1; 1, -2] := by rfl

theorem example4B_def : example4B = !![1; 1] := by rfl

theorem example4Output_def (x : Fin 2 → ℝ) : example4Output x = x 0 * x 1 := by rfl

@[simp]
theorem example4Output_apply (x : Fin 2 → ℝ) : example4Output x = x 0 * x 1 := by rfl

/-- The matrix $A = \begin{bmatrix} -2 & 1 \\ 1 & -2 \end{bmatrix}$ in Example 4 is Hurwitz. -/
theorem isHurwitzStable_example4A : example4A.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff]
  norm_num [example4A, Matrix.trace_fin_two, Matrix.det_fin_two]

/-- The controllable subspace in Example 4 is $\mathcal C = \mathrm{span}\{[1, 1]^\top\}$. -/
theorem reachableSubmodule_example4_eq_span :
    Matrix.reachableSubmodule example4A example4B =
      Submodule.span ℝ ({(![1, 1] : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) := by
  have hcard : Matrix.reachableSubmodule example4A example4B =
      Matrix.reachableSubmoduleUpTo example4A example4B 2 := by
    simpa using (Matrix.reachableSubmoduleUpTo_card example4A example4B).symm
  rw [hcard, Matrix.reachableSubmoduleUpTo_succ, Matrix.reachableSubmoduleUpTo_succ,
    Matrix.reachableSubmoduleUpTo_zero, bot_sup_eq]
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rintro _ ⟨u, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨u 0, ?_⟩
      ext i
      fin_cases i <;>
        simp [example4A, example4B, Matrix.mulVec, dotProduct]
    · rintro _ ⟨u, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨-(u 0), ?_⟩
      ext i
      fin_cases i <;>
        simp [example4A, example4B, Matrix.mulVec, dotProduct] <;> ring
  · rw [Submodule.span_singleton_le_iff_mem]
    refine Submodule.mem_sup_left ?_
    refine ⟨![1], ?_⟩
    ext i
    fin_cases i <;>
      simp [example4A, example4B, Matrix.mulVec, dotProduct]

/-- Membership in the controllable subspace of Example 4 is characterized by $x_0 = x_1$. -/
theorem mem_reachableSubmodule_example4_iff (x : Fin 2 → ℝ) :
    x ∈ Matrix.reachableSubmodule example4A example4B ↔ x 0 = x 1 := by
  rw [reachableSubmodule_example4_eq_span, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    simp
  · intro h
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i <;> simp [h]

/-- The output $h(x) = x_1 x_2$ in Example 4 is not convex on $\mathbb R^2$. -/
theorem not_convexOn_univ_example4Output : ¬ ConvexOn ℝ Set.univ example4Output := by
  intro hconv
  have h := hconv.2 (Set.mem_univ (![1, -1] : Fin 2 → ℝ)) (Set.mem_univ (![-1, 1] : Fin 2 → ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • (![1, -1] : Fin 2 → ℝ) + (1 / 2 : ℝ) • (![-1, 1] : Fin 2 → ℝ) = 0 := by
    ext i
    fin_cases i <;> norm_num
  rw [hmid] at h
  norm_num [example4Output] at h

/-- The output $h(x) = x_1 x_2$ in Example 4 is not concave on $\mathbb R^2$. -/
theorem not_concaveOn_univ_example4Output : ¬ ConcaveOn ℝ Set.univ example4Output := by
  intro hconc
  have h := hconc.2 (Set.mem_univ (![1, 1] : Fin 2 → ℝ)) (Set.mem_univ (![-1, -1] : Fin 2 → ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • (![1, 1] : Fin 2 → ℝ) + (1 / 2 : ℝ) • (![-1, -1] : Fin 2 → ℝ) = 0 := by
    ext i
    fin_cases i <;> norm_num
  rw [hmid] at h
  norm_num [example4Output] at h

/-- Restricted to the controllable subspace $\mathcal C$ of Example 4, $h(x) = x_1^2$. -/
theorem example4Output_eq_sq_on_reachableSubmodule :
    ∀ x ∈ Matrix.reachableSubmodule example4A example4B, example4Output x = (x 0) ^ 2 := by
  intro x hx
  have h01 : x 0 = x 1 := (mem_reachableSubmodule_example4_iff x).1 hx
  rw [example4Output_def, ← h01, sq]

/-- Restricted to $\mathcal C$, the Example 4 output $h(x) = x_1 x_2$ is strictly convex. -/
theorem strictConvexOn_reachableSubmodule_example4Output :
    StrictConvexOn ℝ (Matrix.reachableSubmodule example4A example4B : Set (Fin 2 → ℝ))
      example4Output := by
  refine ⟨(Matrix.reachableSubmodule example4A example4B).convex,
    fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  have hx01 : x 0 = x 1 := (mem_reachableSubmodule_example4_iff x).1 hx
  have hy01 : y 0 = y 1 := (mem_reachableSubmodule_example4_iff y).1 hy
  have hne0 : x 0 ≠ y 0 := by
    intro heq
    apply hne
    ext i
    fin_cases i
    · exact heq
    · simpa [← hx01, ← hy01] using heq
  have hcomb : a • x + b • y ∈ Matrix.reachableSubmodule example4A example4B :=
    (Matrix.reachableSubmodule example4A example4B).add_mem
      ((Matrix.reachableSubmodule example4A example4B).smul_mem a hx)
      ((Matrix.reachableSubmodule example4A example4B).smul_mem b hy)
  rw [example4Output_eq_sq_on_reachableSubmodule _ hcomb,
    example4Output_eq_sq_on_reachableSubmodule _ hx,
    example4Output_eq_sq_on_reachableSubmodule _ hy]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hdiff : (a * x 0 ^ 2 + b * y 0 ^ 2) - (a * x 0 + b * y 0) ^ 2 =
      a * b * (x 0 - y 0) ^ 2 := by
    have ha1 : a = 1 - b := by linarith
    rw [ha1]
    ring
  have hpos : 0 < a * b * (x 0 - y 0) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.2 hne0))
  linarith

/-- Restricted to $\mathcal C$, the Example 4 output $h(x) = x_1 x_2$ is convex. -/
theorem convexOn_reachableSubmodule_example4Output :
    ConvexOn ℝ (Matrix.reachableSubmodule example4A example4B : Set (Fin 2 → ℝ))
      example4Output :=
  strictConvexOn_reachableSubmodule_example4Output.convexOn

/-- **Example 4 (`main.tex`, lines 669–683)**: for every $T > 0$ and $T$-periodic orbit of
`(example4A, example4B)`, $\mathrm{GOE}(v) \ge 0$. -/
theorem example_4_gainOfEntrainment_nonneg
    {T : ℝ} (hT : 0 < T) {v : ℝ → (Fin 1 → ℝ)} {γ : ℝ → (Fin 2 → ℝ)}
    (hγ : IsPeriodicOrbit example4A example4B T v γ) (hv : IntervalIntegrable v volume 0 T) :
    0 ≤ gainOfEntrainment example4A example4B example4Output T v γ :=
  prop_3_gainOfEntrainment_nonneg_of_convexOn_reachableSubmodule
    isHurwitzStable_example4A hT hγ hv convexOn_reachableSubmodule_example4Output

/-- Strict version of Example 4: for any nonconstant $T$-periodic orbit of
`(example4A, example4B)`, $\mathrm{GOE}(v) > 0$. -/
theorem example_4_gainOfEntrainment_pos
    {T : ℝ} (hT : 0 < T) {v : ℝ → (Fin 1 → ℝ)} {γ : ℝ → (Fin 2 → ℝ)}
    (hγ : IsPeriodicOrbit example4A example4B T v γ) (hv : IntervalIntegrable v volume 0 T)
    (hnc : ¬ ∃ c : Fin 2 → ℝ, ∀ t : ℝ, γ t = c) :
    0 < gainOfEntrainment example4A example4B example4Output T v γ :=
  prop_3_gainOfEntrainment_pos_of_strictConvexOn_reachableSubmodule
    isHurwitzStable_example4A hT hγ hv strictConvexOn_reachableSubmodule_example4Output hnc

/-! #### Proposition 6: Bregman divergence representation (`main.tex`, lines 704–745) -/

/-- **Proposition 6 (`main.tex`, lines 704–745)**:
The gain of entrainment equals the time-averaged Bregman divergence between the entrained
periodic orbit $\gamma^v(t)$ and the averaged equilibrium $e^{\bar v}$:
$$\mathrm{GOE}(v) = \frac{1}{T}\int_0^T D_h(\gamma^v(t), e^{\bar v})\,dt.$$ -/
theorem prop_6_gainOfEntrainment_eq_timeAverage_bregmanDivergence
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix ι κ ℝ} {h : (ι → ℝ) → ℝ} {T : ℝ} (hT : T ≠ 0)
    {v : ℝ → (κ → ℝ)} {γ : ℝ → (ι → ℝ)}
    (hγ : IsPeriodicOrbit A B T v γ) (hv : IntervalIntegrable v volume 0 T)
    (hh : IntervalIntegrable (fun t ↦ h (γ t)) volume 0 T) :
    gainOfEntrainment A B h T v γ =
      timeAverage T (fun t ↦ bregmanDivergence h (γ t) (avgEquilibrium A B T v)) := by
  let e : ι → ℝ := avgEquilibrium A B T v
  have hsub_int : IntervalIntegrable (fun t ↦ γ t - e) volume 0 T :=
    (hγ.continuous.sub continuous_const).intervalIntegrable 0 T
  have hlin_int : IntervalIntegrable (fun t ↦ dotProduct (gradVec h e) (γ t - e)) volume 0 T := by
    have hcont : Continuous fun t ↦ dotProduct (gradVec h e) (γ t - e) := by
      simp_rw [dotProduct_gradVec]
      exact (fderiv ℝ h e).continuous.comp (hγ.continuous.sub continuous_const)
    exact hcont.intervalIntegrable 0 T
  have hlin_avg : timeAverage T (fun t ↦ dotProduct (gradVec h e) (γ t - e)) = 0 := by
    rw [← dotProduct_timeAverage (gradVec h e) T hsub_int]
    have havg_sub : timeAverage T (fun t ↦ γ t - e) = 0 := by
      have hfn : (fun t ↦ γ t - e) = γ - (fun _ : ℝ ↦ e) := rfl
      rw [hfn, timeAverage_sub (hγ.intervalIntegrable 0 T) intervalIntegrable_const,
        timeAverage_const hT, lemma_1_timeAverage_periodicOrbit_eq_avgEquilibrium hA hγ hv,
        sub_self]
    rw [havg_sub, dotProduct_zero]
  have hbreg_eq : (fun t ↦ bregmanDivergence h (γ t) e) =
      ((fun t ↦ h (γ t)) - (fun _ : ℝ ↦ h e)) -
        (fun t ↦ dotProduct (gradVec h e) (γ t - e)) := by
    ext t
    exact bregmanDivergence_def h (γ t) e
  have hsub_h : IntervalIntegrable ((fun t ↦ h (γ t)) - (fun _ : ℝ ↦ h e)) volume 0 T :=
    hh.sub intervalIntegrable_const
  rw [hbreg_eq, timeAverage_sub hsub_h hlin_int,
    timeAverage_sub hh intervalIntegrable_const, timeAverage_const hT, hlin_avg, sub_zero,
    gainOfEntrainment_def]

/-- Convenience form of Proposition 6 for $C^1$ output functions $h$. -/
theorem prop_6_gainOfEntrainment_eq_timeAverage_bregmanDivergence_of_contDiff
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix ι κ ℝ} {h : (ι → ℝ) → ℝ} (hh : ContDiff ℝ 1 h)
    {T : ℝ} (hT : T ≠ 0) {v : ℝ → (κ → ℝ)} {γ : ℝ → (ι → ℝ)}
    (hγ : IsPeriodicOrbit A B T v γ) (hv : IntervalIntegrable v volume 0 T) :
    gainOfEntrainment A B h T v γ =
      timeAverage T (fun t ↦ bregmanDivergence h (γ t) (avgEquilibrium A B T v)) :=
  prop_6_gainOfEntrainment_eq_timeAverage_bregmanDivergence hA hT hγ hv
    ((hh.continuous.comp hγ.continuous).intervalIntegrable 0 T)

/-! #### Remark 7: Negative entropy and KL divergence on the open simplex (lines 749–773) -/

/-- The open probability simplex $\mathbb S := \{x \in \mathbb R^\iota : x_i > 0\text{ for all }i
\text{ and } \sum_i x_i = 1\}$ (`main.tex`, Remark 7, lines 751–752). -/
def openSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i = 1}

theorem openSimplex_def (ι : Type*) [Fintype ι] :
    openSimplex ι = {x | (∀ i, 0 < x i) ∧ ∑ i, x i = 1} := by
  rfl

@[simp]
theorem mem_openSimplex_iff [Fintype ι] {x : ι → ℝ} :
    x ∈ openSimplex ι ↔ (∀ i, 0 < x i) ∧ ∑ i, x i = 1 :=
  Iff.rfl

/-- The negative entropy output $h(x) := \sum_i x_i \log(x_i)$
(`main.tex`, Remark 7, line 754). -/
noncomputable def negEntropyOutput [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∑ i, x i * Real.log (x i)

theorem negEntropyOutput_def [Fintype ι] (x : ι → ℝ) :
    negEntropyOutput x = ∑ i, x i * Real.log (x i) := by
  rfl

/-- The Kullback–Leibler divergence $D_{\mathrm{KL}}(x, z) := \sum_i x_i \log(x_i / z_i)$
(`main.tex`, Remark 7, lines 760–763). -/
noncomputable def klDivergence [Fintype ι] (x z : ι → ℝ) : ℝ :=
  ∑ i, x i * Real.log (x i / z i)

theorem klDivergence_def [Fintype ι] (x z : ι → ℝ) :
    klDivergence x z = ∑ i, x i * Real.log (x i / z i) := by
  rfl

private lemma hasDerivAt_mul_log {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ s * Real.log s) (Real.log t + 1) t := by
  have h := (hasDerivAt_id' t).mul (Real.hasDerivAt_log ht)
  exact h.congr_deriv (by field_simp [ht])

private lemma hasFDerivAt_negEntropyOutput [Fintype ι] {z : ι → ℝ} (hz : ∀ i, 0 < z i) :
    HasFDerivAt negEntropyOutput
      (∑ i : ι,
        (Real.log (z i) + 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) z := by
  have hterm : ∀ i : ι, HasFDerivAt (fun x : ι → ℝ ↦ x i * Real.log (x i))
      ((Real.log (z i) + 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) z :=
    fun i ↦ by
      have h1 := (hasDerivAt_mul_log (hz i).ne').comp_hasFDerivAt z
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt
      exact h1
  change HasFDerivAt (fun x : ι → ℝ ↦ ∑ i : ι, x i * Real.log (x i)) _ z
  exact HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i

/-- **Remark 7 (first identity, `main.tex`, lines 758–763)**:
On the open simplex $\mathbb S$, the Bregman divergence of the negative entropy equals the
Kullback–Leibler divergence:
$$D_h(x, z) = \sum_i x_i \log(x_i / z_i) = D_{\mathrm{KL}}(x, z).$$ -/
theorem remark_7_bregmanDivergence_negEntropy_eq_klDivergence [Fintype ι] [DecidableEq ι]
    {x z : ι → ℝ} (hx : x ∈ openSimplex ι) (hz : z ∈ openSimplex ι) :
    bregmanDivergence negEntropyOutput x z = klDivergence x z := by
  rw [bregmanDivergence_eq_fderiv, (hasFDerivAt_negEntropyOutput hz.1).fderiv]
  simp only [negEntropyOutput_def, klDivergence_def, FunLike.coe_sum,
    FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply,
    Pi.sub_apply, smul_eq_mul]
  have hsum_diff : (∑ i : ι, x i * Real.log (x i)) - (∑ i : ι, z i * Real.log (z i)) -
      (∑ i : ι, (Real.log (z i) + 1) * (x i - z i)) =
      (∑ i : ι, x i * Real.log (x i / z i)) - (∑ i : ι, x i) + (∑ i : ι, z i) := by
    have h1 : (∑ i : ι, x i * Real.log (x i)) - (∑ i : ι, z i * Real.log (z i)) -
        (∑ i : ι, (Real.log (z i) + 1) * (x i - z i)) =
        ∑ i : ι, (x i * Real.log (x i / z i) - x i + z i) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.log_div (hx.1 i).ne' (hz.1 i).ne']
      ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsum_diff, hx.2, hz.2]
  ring

/-- If an entrained $T$-periodic orbit stays in the open simplex $\mathbb S$ for all $t$, then
the averaged equilibrium $e^{\bar v}$ also belongs to $\mathbb S$. -/
theorem avgEquilibrium_mem_openSimplex [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix ι κ ℝ} {T : ℝ} (hT : 0 < T) {v : ℝ → (κ → ℝ)} {γ : ℝ → (ι → ℝ)}
    (hγ : IsPeriodicOrbit A B T v γ) (hv : IntervalIntegrable v volume 0 T)
    (hγS : ∀ t : ℝ, γ t ∈ openSimplex ι) :
    avgEquilibrium A B T v ∈ openSimplex ι := by
  rw [← lemma_1_timeAverage_periodicOrbit_eq_avgEquilibrium hA hγ hv, mem_openSimplex_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [timeAverage_pi_apply T (hγ.intervalIntegrable 0 T) i, timeAverage_real_eq]
    have hcont_i : Continuous fun t ↦ γ t i := (continuous_apply i).comp hγ.continuous
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMinOn
      ⟨(0 : ℝ), left_mem_Icc.2 hT.le⟩ hcont_i.continuousOn
    have hmin_pos : 0 < γ t₀ i := (hγS t₀).1 i
    have hle : ∫ _ in (0 : ℝ)..T, γ t₀ i ≤ ∫ t in (0 : ℝ)..T, γ t i :=
      intervalIntegral.integral_mono_on hT.le intervalIntegrable_const
        (hcont_i.intervalIntegrable 0 T) fun t ht ↦ ht₀ ht
    have hconst_int : ∫ _ in (0 : ℝ)..T, γ t₀ i = T * γ t₀ i := by
      simp [intervalIntegral.integral_const]
    have hint_pos : 0 < ∫ t in (0 : ℝ)..T, γ t i := by
      linarith [mul_pos hT hmin_pos]
    exact mul_pos (one_div_pos.2 hT) hint_pos
  · have hsum_dot : ∑ i : ι, timeAverage T γ i = dotProduct (fun _ : ι ↦ (1 : ℝ))
        (timeAverage T γ) := by
      simp [dotProduct]
    rw [hsum_dot, dotProduct_timeAverage (fun _ : ι ↦ (1 : ℝ)) T (hγ.intervalIntegrable 0 T)]
    have hfn : (fun t ↦ dotProduct (fun _ : ι ↦ (1 : ℝ)) (γ t)) = fun _ ↦ (1 : ℝ) := by
      ext t
      simpa [dotProduct] using (hγS t).2
    rw [hfn, timeAverage_const hT.ne']

/-- **Remark 7 (second identity, `main.tex`, lines 765–770)**:
When the periodic orbit $\gamma^v(t)$ remains in the open probability simplex $\mathbb S$ for all
$t$ and $h$ is the negative entropy, the gain of entrainment equals the time-averaged
Kullback–Leibler divergence between $\gamma^v(t)$ and $e^{\bar v}$:
$$\mathrm{GOE}(v) = \frac{1}{T}\int_0^T D_{\mathrm{KL}}(\gamma^v(t), e^{\bar v})\,dt.$$ -/
theorem remark_7_gainOfEntrainment_negEntropy_eq_timeAverage_klDivergence
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix ι κ ℝ} {T : ℝ} (hT : 0 < T) {v : ℝ → (κ → ℝ)} {γ : ℝ → (ι → ℝ)}
    (hγ : IsPeriodicOrbit A B T v γ) (hv : IntervalIntegrable v volume 0 T)
    (hγS : ∀ t : ℝ, γ t ∈ openSimplex ι) :
    avgEquilibrium A B T v ∈ openSimplex ι ∧
      gainOfEntrainment A B negEntropyOutput T v γ =
        timeAverage T (fun t ↦ klDivergence (γ t) (avgEquilibrium A B T v)) := by
  have heS : avgEquilibrium A B T v ∈ openSimplex ι :=
    avgEquilibrium_mem_openSimplex hA hT hγ hv hγS
  refine ⟨heS, ?_⟩
  have hh_int : IntervalIntegrable (fun t ↦ negEntropyOutput (γ t)) volume 0 T := by
    have hterm : ∀ i : ι, Continuous fun s ↦ γ s i * Real.log (γ s i) := fun i ↦ by
      rw [continuous_iff_continuousAt]
      intro t
      have hi : ContinuousAt (fun s ↦ γ s i) t :=
        ((continuous_apply i).comp hγ.continuous).continuousAt
      have hlog : ContinuousAt (fun s ↦ Real.log (γ s i)) t :=
        ContinuousAt.comp (g := Real.log) (Real.continuousAt_log ((hγS t).1 i).ne') hi
      exact hi.mul hlog
    have hfn : (fun t ↦ negEntropyOutput (γ t)) = ∑ i : ι, fun s ↦ γ s i * Real.log (γ s i) := by
      ext t
      simp [negEntropyOutput_def]
    rw [hfn]
    exact IntervalIntegrable.sum Finset.univ fun i _ ↦ (hterm i).intervalIntegrable 0 T
  rw [prop_6_gainOfEntrainment_eq_timeAverage_bregmanDivergence hA hT.ne' hγ hv hh_int]
  congr 1
  ext t
  exact remark_7_bregmanDivergence_negEntropy_eq_klDivergence (hγS t) heS

/-- Non-vacuity witness for Remark 7: there exists a 2-state Hurwitz linear system admitting a
nonconstant $2\pi$-periodic orbit remaining in the open probability simplex $\mathbb S$ at all
times. -/
theorem exists_nonconst_periodicOrbit_openSimplex :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ)
      (v : ℝ → (Fin 2 → ℝ)) (γ : ℝ → (Fin 2 → ℝ)),
      A.IsHurwitzStable ∧
      IsPeriodicOrbit A B (2 * Real.pi) v γ ∧
      IntervalIntegrable v volume 0 (2 * Real.pi) ∧
      (∀ t : ℝ, γ t ∈ openSimplex (Fin 2)) ∧
      (¬ ∃ c : Fin 2 → ℝ, ∀ t : ℝ, γ t = c) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let v : ℝ → (Fin 2 → ℝ) := fun t ↦
    ![1 / 2 + (Real.sin t + Real.cos t) / 4, 1 / 2 - (Real.sin t + Real.cos t) / 4]
  let γ : ℝ → (Fin 2 → ℝ) := fun t ↦ ![1 / 2 + Real.sin t / 4, 1 / 2 - Real.sin t / 4]
  have hA : A.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_two_iff]
    norm_num [A, Matrix.trace_fin_two, Matrix.det_fin_two]
  have hper : Function.Periodic γ (2 * Real.pi) := fun t ↦ by
    ext i
    fin_cases i <;> simp [γ, Real.sin_add_two_pi]
  have hderiv : ∀ t : ℝ, HasDerivAt γ (A.mulVec (γ t) + B.mulVec (v t)) t := by
    intro t
    have hcoord :
        ∀ i : Fin 2, HasDerivAt (fun s ↦ γ s i) ((A.mulVec (γ t) + B.mulVec (v t)) i) t := by
      intro i
      fin_cases i
      · have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) + Real.sin s / 4) (Real.cos t / 4) t :=
          ((Real.hasDerivAt_sin t).div_const 4).const_add (1 / 2 : ℝ)
        exact h1.congr_deriv (by simp [A, B, v, γ]; ring)
      · have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) - Real.sin s / 4) (-(Real.cos t / 4)) t :=
          ((Real.hasDerivAt_sin t).div_const 4).const_sub (1 / 2 : ℝ)
        exact h1.congr_deriv (by simp [A, B, v, γ]; ring)
    have hpi : HasFDerivAt γ
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          ContinuousLinearMap.toSpanSingleton ℝ ((A.mulVec (γ t) + B.mulVec (v t)) i)) t :=
      hasFDerivAt_pi.2 fun i ↦ (hcoord i).hasFDerivAt
    refine hasDerivAt_iff_hasFDerivAt.2 ?_
    convert hpi using 1
    ext s
    simp
  have hv_int : IntervalIntegrable v volume 0 (2 * Real.pi) := by
    have hv_cont : Continuous v := by
      rw [continuous_pi_iff]
      intro i
      fin_cases i <;> dsimp [v] <;> fun_prop
    exact hv_cont.intervalIntegrable 0 (2 * Real.pi)
  have hS : ∀ t : ℝ, γ t ∈ openSimplex (Fin 2) := fun t ↦ by
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hle : Real.sin t ≤ 1 := Real.sin_le_one t
      have hge : -1 ≤ Real.sin t := Real.neg_one_le_sin t
      fin_cases i <;> dsimp [γ] <;> linarith
    · simp [γ, Fin.sum_univ_two]
      ring
  have hnc : ¬ ∃ c : Fin 2 → ℝ, ∀ t : ℝ, γ t = c := by
    rintro ⟨c, hc⟩
    have h0 := congrFun (hc 0) 0
    have h1 := congrFun (hc (Real.pi / 2)) 0
    simp only [γ, Matrix.cons_val_zero, Real.sin_zero, Real.sin_pi_div_two] at h0 h1
    linarith
  exact ⟨A, B, v, γ, hA, (isPeriodicOrbit_iff A B (2 * Real.pi) v γ).2 ⟨hper, hderiv⟩,
    hv_int, hS, hnc⟩

end ConvexityAndBregman

end Papers.arxiv_2606_23149

end
