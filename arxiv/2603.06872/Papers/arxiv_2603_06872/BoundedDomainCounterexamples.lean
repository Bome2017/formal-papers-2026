module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Boumediene Hamzi, Houman Owhadi, Umesh Vaidya, "Kernel Methods for Some Transport Equations with
Application to Learning Kernels for the Approximation of Koopman Eigenfunctions: A Unified Approach
via Variational Methods, Green's Functions and the Method of Characteristics", arXiv:2603.06872
(2026-03-06, v1), https://arxiv.org/abs/2603.06872v1. Original paper copyright (c) 2026 Boumediene
Hamzi, Houman Owhadi, Umesh Vaidya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
proofs, and formalization notes translated into Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2603_06872.KernelUnification
public import Papers.arxiv_2603_06872.TransportEquations

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Bounded-Domain Complete-Flow Counterexamples for Transport Green and Unification Kernels

Formalization under standard Lean axioms of bounded-domain smooth complete-flow counterexamples from
Sections 3.1, 3.3, and Appendix D of `arXiv:2603.06872v1`:
1. **Planar unit disk (`d = 2`)**: on `unitDiskDomain = Metric.ball 0 1 ⊂ ℝ²` with `unitDiskVec`,
   complete invertible flow `unitDiskFlow`, and transversal chord `unitDiskChord` met in unique
   finite time `unitDiskHitTime`, no measurable or `L²` Green section exists at `0`.
2. **Logistic interval (`d = 1`)**: on `Set.Ioo (0 : ℝ) 1` with `logisticVec`, complete flow
   `logisticFlow`, and `λ = -1`, `logisticGreenSection ∈ L²(0, 1)` yields `logisticGreenKernel` and
   `logisticResolventKernel` refuting all three literal equalities `K^{var} = K^G = K^{res}_α`.

## Main declarations
* `unitDiskDomain`, `unitDiskVec`, `unitDiskFlow`, `contDiff_unitDiskVec`,
  `pointwiseDiv_unitDiskVec`, `unitDiskFlow_den_pos`, `unitDiskFlow_mem`, `unitDiskFlow_zero`,
  `unitDiskFlow_add`, `unitDiskFlow_neg_apply`, `unitDiskFlow_apply_neg`,
  `contDiffOn_uncurry_unitDiskFlow`, `contDiffOn_unitDiskFlow`, `hasDerivAt_unitDiskFlow`,
  `unitDiskChord`, `unitDiskChord_transversal`, `unitDiskHitTime`,
  `unitDiskFlow_mem_unitDiskChord_iff`, `existsUnique_unitDiskFlow_mem_unitDiskChord`,
  `not_exists_l2_green_section_unitDisk`, `not_exists_lp_green_section_unitDisk`.
* `logisticVec`, `logisticFlow`, `contDiff_logisticVec`, `logisticFlow_mem_Ioo`,
  `logisticFlow_zero`, `logisticFlow_add`, `logisticFlow_neg_apply`, `logisticFlow_apply_neg`,
  `hasDerivAt_logisticFlow`, `logisticGreenSection`, `memLp_logisticGreenSection`,
  `integral_logisticGreenSection_reproduces`, `logisticGreenKernel`,
  `logisticGreenKernel_eq_closedForm`, `logisticResolventKernel`,
  `integral_logisticResolventKernel_eq`, `logisticResolventKernel_trajectory_pairing`,
  `logistic_kernelUnification_counterexample`.

## Source correspondence
* `main_koopman.tex` (`arXiv:2603.06872v1`): Section 3.1 (lines
  458–517), Section 3.3 (`\label{thm:unification}`, lines 752–772), and Appendix D
  (`\label{sect:proof_thm_unification}`, lines 2375–2470).

## Formalization Notes
* Section 3.1 (`arXiv:2603.06872v1`, lines 458–517): on `B(0, 1) ⊂ ℝ²` with complete smooth
  invertible flow, transversal chord with unique finite hitting time, and `w = 1`, the retarded
  Green distribution carries a transverse Dirac factor (`not_exists_l2_green_section_unitDisk`,
  `not_exists_lp_green_section_unitDisk`).
* `\label{thm:unification}` & `\label{sect:proof_thm_unification}` (`arXiv:2603.06872v1`, lines
  752–772, 2378–2469): on `(0, 1)` with `f(x) = x(1 - x)` and `λ = -1`, `K^{res}_α` depends on `α`,
  is asymmetric, differs from `K^G`, and unweighted graph inner products fail to reproduce
  evaluation against `K^G` (`logistic_kernelUnification_counterexample`).
-/

public section
noncomputable section
namespace Papers.arxiv_2603_06872
open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal

private lemma hd_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E)
    {f : ℝ → E} {f' : E} {t : ℝ} (h : HasDerivAt f f' t) (heq : ∀ r : ℝ, g r = f r) :
    HasDerivAt g f' t := h.congr_of_eventuallyEq (Eventually.of_forall heq)
private lemma hfd_congr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt f f' x) (heq : ∀ y : E, g y = f y) :
    HasFDerivAt g f' x := h.congr_of_eventuallyEq (Eventually.of_forall heq)

/-! ### 1. Planar Unit-Disk Complete-Flow and Transversal-Chord Counterexample -/

section UnitDiskCounterexample
private def proj2d (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
private def e2d (i : Fin 2) : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1
private lemma ext_fin2 {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by refine PiLp.ext ?_; rw [Fin.forall_fin_two]; exact ⟨h0, h1⟩
private lemma toLp_pair_eq_smul (a b : ℝ) : !₂[a, b] = a • e2d 0 + b • e2d 1 := by
  refine ext_fin2 ?_ ?_ <;> simp [e2d, EuclideanSpace.single]

/-- Open unit disk `Ω = B(0, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitDiskDomain : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
/-- Unfolding formula for `unitDiskDomain`. -/
theorem unitDiskDomain_def : unitDiskDomain = Metric.ball 0 1 := by rfl
/-- Coordinate characterization `x ∈ unitDiskDomain ↔ x₀² + x₁² < 1`. -/
@[simp, grind =] theorem mem_unitDiskDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitDiskDomain ↔ (x 0) ^ 2 + (x 1) ^ 2 < 1 := by
  rw [unitDiskDomain_def, mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg x) zero_le_one, one_pow,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
/-- Metric boundedness of `unitDiskDomain`. -/
theorem isBounded_unitDiskDomain : Bornology.IsBounded unitDiskDomain := Metric.isBounded_ball
/-- Openness of `unitDiskDomain`. -/
theorem isOpen_unitDiskDomain : IsOpen unitDiskDomain := Metric.isOpen_ball
/-- Exact topological boundary `frontier unitDiskDomain = Metric.sphere 0 1`. -/
theorem frontier_unitDiskDomain : frontier unitDiskDomain = Metric.sphere 0 1 :=
  frontier_ball 0 one_ne_zero
/-- Smooth planar vector field `f(x) = (1 - x₀² - x₁², 0)` vanishing on the unit circle. -/
def unitDiskVec (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 - (x 0) ^ 2 - (x 1) ^ 2, 0]
/-- Unfolding formula for `unitDiskVec`. -/
theorem unitDiskVec_def (x : EuclideanSpace ℝ (Fin 2)) :
    unitDiskVec x = !₂[1 - (x 0) ^ 2 - (x 1) ^ 2, 0] := by rfl
/-- First coordinate of `unitDiskVec`. -/
@[simp, grind =] theorem unitDiskVec_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    unitDiskVec x 0 = 1 - (x 0) ^ 2 - (x 1) ^ 2 := by simp [unitDiskVec_def]
/-- Second coordinate of `unitDiskVec`. -/
@[simp, grind =] theorem unitDiskVec_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    unitDiskVec x 1 = 0 := by simp [unitDiskVec_def]
/-- Global `C^∞` smoothness of `unitDiskVec` on `ℝ²`. -/
theorem contDiff_unitDiskVec : ContDiff ℝ (⊤ : ℕ∞) unitDiskVec := by
  rw [show unitDiskVec = fun x ↦ (1 - (proj2d 0 x) ^ 2 - (proj2d 1 x) ^ 2) • e2d 0 by
    funext x; refine ext_fin2 ?_ ?_ <;> simp [unitDiskVec_def, proj2d, e2d, EuclideanSpace.single]]
  fun_prop
private lemma pointwiseDiv_smul_e0 {Φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} (hΦ : HasFDerivAt Φ L x) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ Φ y • e2d 0) x = L (e2d 0) := by
  rw [TauCeti.PDE.pointwiseDiv_apply, (hΦ.smul_const (e2d 0)).fderiv,
    ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight]; rfl
/-- Exact divergence `div unitDiskVec x = -2 * x₀` on `ℝ²`. -/
theorem pointwiseDiv_unitDiskVec (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.pointwiseDiv unitDiskVec x = -2 * x 0 := by
  have hd (i : Fin 2) : HasFDerivAt (fun y ↦ (proj2d i y) ^ 2) ((2 * x i) • proj2d i) x :=
    hfd_congr _ (((proj2d i).hasFDerivAt.pow 2).congr_fderiv (by ext v; simp [proj2d])) fun _ ↦ rfl
  have hsub := hfd_congr (fun y ↦ 1 - (proj2d 0 y) ^ 2 - (proj2d 1 y) ^ 2)
    (((hasFDerivAt_const (1 : ℝ) x).sub (hd 0)).sub (hd 1)) fun _ ↦ rfl
  rw [show unitDiskVec = fun y ↦ (1 - (proj2d 0 y) ^ 2 - (proj2d 1 y) ^ 2) • e2d 0 by
    funext y; refine ext_fin2 ?_ ?_ <;> simp [unitDiskVec_def, proj2d, e2d, EuclideanSpace.single],
    pointwiseDiv_smul_e0 hsub]
  simp [proj2d, e2d, EuclideanSpace.single]

/-- Complete two-sided flow of `unitDiskVec` along horizontal chords of `unitDiskDomain`. -/
def unitDiskFlow (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let r := Real.sqrt (1 - (x 1) ^ 2)
  !₂[r * (x 0 * Real.cosh (r * t) + r * Real.sinh (r * t)) /
      (r * Real.cosh (r * t) + x 0 * Real.sinh (r * t)), x 1]
/-- Unfolding formula for `unitDiskFlow`. -/
theorem unitDiskFlow_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    unitDiskFlow t x = let r := Real.sqrt (1 - (x 1) ^ 2)
      !₂[r * (x 0 * Real.cosh (r * t) + r * Real.sinh (r * t)) /
          (r * Real.cosh (r * t) + x 0 * Real.sinh (r * t)), x 1] := by rfl
/-- First coordinate of `unitDiskFlow`. -/
@[simp, grind =] theorem unitDiskFlow_apply_zero (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    unitDiskFlow t x 0 = Real.sqrt (1 - (x 1) ^ 2) *
      (x 0 * Real.cosh (Real.sqrt (1 - (x 1) ^ 2) * t) +
        Real.sqrt (1 - (x 1) ^ 2) * Real.sinh (Real.sqrt (1 - (x 1) ^ 2) * t)) /
      (Real.sqrt (1 - (x 1) ^ 2) * Real.cosh (Real.sqrt (1 - (x 1) ^ 2) * t) +
        x 0 * Real.sinh (Real.sqrt (1 - (x 1) ^ 2) * t)) := by simp [unitDiskFlow_def]
/-- Second coordinate of `unitDiskFlow`. -/
@[simp, grind =] theorem unitDiskFlow_apply_one (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    unitDiskFlow t x 1 = x 1 := by simp [unitDiskFlow_def]
private lemma unitDisk_chord_bounds {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitDiskDomain) :
    let r := Real.sqrt (1 - (x 1) ^ 2)
    0 < 1 - (x 1) ^ 2 ∧ 0 < r ∧ r ^ 2 = 1 - (x 1) ^ 2 ∧ 0 < r + x 0 ∧ 0 < r - x 0 := by
  rw [mem_unitDiskDomain_iff] at hx
  have h1 : 0 < 1 - (x 1) ^ 2 := by nlinarith [sq_nonneg (x 0)]
  have hr : 0 < Real.sqrt (1 - (x 1) ^ 2) := Real.sqrt_pos_of_pos h1
  have hsq : Real.sqrt (1 - (x 1) ^ 2) ^ 2 = 1 - (x 1) ^ 2 := Real.sq_sqrt h1.le
  have habs : |x 0| < Real.sqrt (1 - (x 1) ^ 2) :=
    (sq_lt_sq₀ (abs_nonneg (x 0)) hr.le).mp (by rw [sq_abs, hsq]; linarith)
  rcases abs_lt.mp habs with ⟨l, u⟩
  exact ⟨h1, hr, hsq, by linarith, by linarith⟩
/-- Strict positivity of the hyperbolic denominator of `unitDiskFlow` on `unitDiskDomain`. -/
theorem unitDiskFlow_den_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitDiskDomain) (t : ℝ) :
    0 < Real.sqrt (1 - (x 1) ^ 2) * Real.cosh (Real.sqrt (1 - (x 1) ^ 2) * t) +
      x 0 * Real.sinh (Real.sqrt (1 - (x 1) ^ 2) * t) := by
  obtain ⟨_, _, _, hadd, hsub⟩ := unitDisk_chord_bounds hx; set r := Real.sqrt (1 - (x 1) ^ 2)
  rw [show r * Real.cosh (r * t) + x 0 * Real.sinh (r * t) = (r + x 0) / 2 * Real.exp (r * t) +
    (r - x 0) / 2 * Real.exp (-(r * t)) by rw [Real.cosh_eq, Real.sinh_eq]; ring]; positivity
/-- Complete invariance of `unitDiskDomain` under `unitDiskFlow t` for all `t : ℝ`. -/
theorem unitDiskFlow_mem (t : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitDiskDomain) :
    unitDiskFlow t x ∈ unitDiskDomain := by
  obtain ⟨_, hr_pos, hr_sq, _, _⟩ := unitDisk_chord_bounds hx
  have hden := unitDiskFlow_den_pos hx t
  rw [mem_unitDiskDomain_iff] at hx ⊢; simp only [unitDiskFlow_apply_zero, unitDiskFlow_apply_one]
  set r := Real.sqrt (1 - (x 1) ^ 2)
  set N := x 0 * Real.cosh (r * t) + r * Real.sinh (r * t)
  set D := r * Real.cosh (r * t) + x 0 * Real.sinh (r * t)
  have hdiff : D ^ 2 - N ^ 2 = r ^ 2 - (x 0) ^ 2 := by
    linear_combination (r ^ 2 - (x 0) ^ 2) * Real.cosh_sq_sub_sinh_sq (r * t)
  have hquot : (r * N / D) ^ 2 < r ^ 2 := by
    rw [div_pow, mul_pow, div_lt_iff₀ (sq_pos_of_pos hden)]
    exact mul_lt_mul_of_pos_left (by linarith [hr_sq]) (sq_pos_of_pos hr_pos)
  linarith [hr_sq]
/-- Initial-time identity `unitDiskFlow 0 x = x` on `unitDiskDomain`. -/
theorem unitDiskFlow_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitDiskDomain) :
    unitDiskFlow 0 x = x := by
  refine ext_fin2 ?_ (unitDiskFlow_apply_one 0 x)
  simp only [unitDiskFlow_apply_zero, mul_zero, Real.cosh_zero, Real.sinh_zero, mul_one, add_zero]
  exact mul_div_cancel_left₀ (x 0) (unitDisk_chord_bounds hx).2.1.ne'
/-- One-parameter flow group law `unitDiskFlow (s + t) x = unitDiskFlow s (unitDiskFlow t x)`. -/
theorem unitDiskFlow_add (s t : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitDiskDomain) :
    unitDiskFlow (s + t) x = unitDiskFlow s (unitDiskFlow t x) := by
  have hr_ne := (unitDisk_chord_bounds hx).2.1.ne'
  have hDt := (unitDiskFlow_den_pos hx t).ne'; have hDst := (unitDiskFlow_den_pos hx (s + t)).ne'
  have hDs := (unitDiskFlow_den_pos (unitDiskFlow_mem t hx) s).ne'
  refine ext_fin2 ?_ (by simp); simp only [unitDiskFlow_apply_zero, unitDiskFlow_apply_one] at hDs ⊢
  rw [mul_add (Real.sqrt (1 - (x 1) ^ 2)) s t, Real.cosh_add, Real.sinh_add] at hDst ⊢
  rw [div_eq_div_iff hDst hDs]; field_simp; ring
/-- Left-inverse law `unitDiskFlow (-t) (unitDiskFlow t x) = x` on `unitDiskDomain`. -/
theorem unitDiskFlow_neg_apply (t : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitDiskDomain) :
    unitDiskFlow (-t) (unitDiskFlow t x) = x := by
  rw [← unitDiskFlow_add (-t) t hx, neg_add_cancel, unitDiskFlow_zero hx]
/-- Right-inverse law `unitDiskFlow t (unitDiskFlow (-t) x) = x` on `unitDiskDomain`. -/
theorem unitDiskFlow_apply_neg (t : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitDiskDomain) :
    unitDiskFlow t (unitDiskFlow (-t) x) = x := by
  rw [← unitDiskFlow_add t (-t) hx, add_neg_cancel, unitDiskFlow_zero hx]
/-- Joint `C^∞` smoothness of `(t, x) ↦ unitDiskFlow t x` on `Set.univ ×ˢ unitDiskDomain`. -/
theorem contDiffOn_uncurry_unitDiskFlow :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry unitDiskFlow) (Set.univ ×ˢ unitDiskDomain) := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := Set.univ ×ˢ unitDiskDomain
  have hp (i : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × _ ↦ proj2d i q.2) S :=
    ((proj2d i).contDiff.comp contDiff_snd).contDiffOn
  have hr := (contDiffOn_const.sub ((hp 1).pow 2)).sqrt fun q hq ↦
    (unitDisk_chord_bounds hq.2).1.ne'
  have hch := Real.contDiff_cosh.comp_contDiffOn (hr.mul contDiff_fst.contDiffOn)
  have hsh := Real.contDiff_sinh.comp_contDiffOn (hr.mul contDiff_fst.contDiffOn)
  have hc0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q ↦ (Function.uncurry unitDiskFlow q) 0) S :=
    (hr.mul (((hp 0).mul hch).add (hr.mul hsh))).div ((hr.mul hch).add ((hp 0).mul hsh))
      fun q hq ↦ (unitDiskFlow_den_pos hq.2 q.1).ne'
  rw [show Function.uncurry unitDiskFlow =
    fun q ↦ ((Function.uncurry unitDiskFlow q) 0) • e2d 0 + (proj2d 1 q.2) • e2d 1 by
    funext ⟨t, x⟩; refine ext_fin2 ?_ ?_ <;> simp [proj2d, e2d, EuclideanSpace.single]]
  exact (hc0.smul contDiffOn_const).add ((hp 1).smul contDiffOn_const)
/-- Spatial `C^∞` smoothness of `unitDiskFlow t` on `unitDiskDomain` for each `t : ℝ`. -/
theorem contDiffOn_unitDiskFlow (t : ℝ) : ContDiffOn ℝ (⊤ : ℕ∞) (unitDiskFlow t) unitDiskDomain :=
  contDiffOn_uncurry_unitDiskFlow.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun _ hx ↦ ⟨trivial, hx⟩
/-- Exact autonomous ODE `d/ds (unitDiskFlow s x)|_{s = t} = unitDiskVec (unitDiskFlow t x)`. -/
theorem hasDerivAt_unitDiskFlow {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitDiskDomain) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ unitDiskFlow s x) (unitDiskVec (unitDiskFlow t x)) t := by
  set r := Real.sqrt (1 - (x 1) ^ 2); have hr_sq := (unitDisk_chord_bounds hx).2.2.1
  have hrt : HasDerivAt (fun s : ℝ ↦ r * s) r t :=
    hd_congr _ (((hasDerivAt_id t).const_mul r).congr_deriv (mul_one r)) fun _ ↦ rfl
  have hch := (Real.hasDerivAt_cosh (r * t)).comp t hrt
  have hsh := (Real.hasDerivAt_sinh (r * t)).comp t hrt
  let u : ℝ → ℝ := fun s ↦ r * (x 0 * Real.cosh (r * s) + r * Real.sinh (r * s))
  let v : ℝ → ℝ := fun s ↦ r * Real.cosh (r * s) + x 0 * Real.sinh (r * s)
  have hu : HasDerivAt u (r ^ 2 * v t) t := hd_congr u
    ((((hch.const_mul (x 0)).add (hsh.const_mul r)).const_mul r).congr_deriv (by dsimp [v]; ring))
    fun _ ↦ rfl
  have hv : HasDerivAt v (u t) t := hd_congr v
    (((hch.const_mul r).add (hsh.const_mul (x 0))).congr_deriv (by dsimp [u]; ring)) fun _ ↦ rfl
  have hv_ne : v t ≠ 0 := (unitDiskFlow_den_pos hx t).ne'
  have hdiv : HasDerivAt (fun s : ℝ ↦ u s / v s) (1 - (u t / v t) ^ 2 - (x 1) ^ 2) t :=
    hd_congr _ ((hu.div hv hv_ne).congr_deriv (by
      rw [show 1 - (u t / v t) ^ 2 - (x 1) ^ 2 = r ^ 2 - (u t / v t) ^ 2 by linarith [hr_sq]]
      field_simp [hv_ne])) fun _ ↦ rfl
  rw [show (fun s : ℝ ↦ unitDiskFlow s x) = fun s ↦ (u s / v s) • e2d 0 + x 1 • e2d 1 from
    funext fun _ ↦ toLp_pair_eq_smul _ _]
  exact hd_congr _ (((hdiv.smul_const (e2d 0)).add (hasDerivAt_const t (x 1 • e2d 1))).congr_deriv
    (by refine ext_fin2 ?_ ?_ <;> simp [u, v, r, e2d, EuclideanSpace.single])) fun _ ↦ rfl

/-- Vertical interior diameter `Σ = {x ∈ unitDiskDomain | x₀ = 0}`. -/
def unitDiskChord : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ unitDiskDomain | x 0 = 0}
/-- Unfolding formula for `unitDiskChord`. -/
theorem unitDiskChord_def : unitDiskChord = {x ∈ unitDiskDomain | x 0 = 0} := by rfl
/-- Membership characterization for `unitDiskChord`. -/
@[simp, grind =] theorem mem_unitDiskChord_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitDiskChord ↔ x ∈ unitDiskDomain ∧ x 0 = 0 := by rfl
/-- Inclusion `unitDiskChord ⊆ unitDiskDomain`. -/
theorem unitDiskChord_subset : unitDiskChord ⊆ unitDiskDomain := fun _ hx ↦ hx.1
/-- Strict normal transversality `⟪unitDiskVec x, e₀⟫_ℝ = 1 - x₁² > 0` along `unitDiskChord`. -/
theorem unitDiskChord_transversal {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitDiskChord) :
    ⟪unitDiskVec x, EuclideanSpace.single 0 1⟫_ℝ = 1 - (x 1) ^ 2 ∧
      0 < ⟪unitDiskVec x, EuclideanSpace.single 0 1⟫_ℝ := by
  have hinn : ⟪unitDiskVec x, EuclideanSpace.single 0 1⟫_ℝ = 1 - (x 1) ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [hx.2, EuclideanSpace.single]
  exact ⟨hinn, hinn ▸ (unitDisk_chord_bounds hx.1).1⟩
/-- Exact hitting time `T(x)` at which `unitDiskFlow` from `x` crosses `unitDiskChord`. -/
def unitDiskHitTime (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(2 * Real.sqrt (1 - (x 1) ^ 2))⁻¹ *
    Real.log ((Real.sqrt (1 - (x 1) ^ 2) + x 0) / (Real.sqrt (1 - (x 1) ^ 2) - x 0))
/-- Unfolding formula for `unitDiskHitTime`. -/
theorem unitDiskHitTime_def (x : EuclideanSpace ℝ (Fin 2)) :
    unitDiskHitTime x = -(2 * Real.sqrt (1 - (x 1) ^ 2))⁻¹ *
      Real.log ((Real.sqrt (1 - (x 1) ^ 2) + x 0) / (Real.sqrt (1 - (x 1) ^ 2) - x 0)) := by rfl
/-- Characterization `unitDiskFlow t x ∈ unitDiskChord ↔ t = unitDiskHitTime x`. -/
theorem unitDiskFlow_mem_unitDiskChord_iff {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitDiskDomain)
    (t : ℝ) : unitDiskFlow t x ∈ unitDiskChord ↔ t = unitDiskHitTime x := by
  obtain ⟨_, hr_pos, _, hadd, hsub⟩ := unitDisk_chord_bounds hx
  rw [mem_unitDiskChord_iff, and_iff_right (unitDiskFlow_mem t hx), unitDiskFlow_apply_zero,
    div_eq_zero_iff, or_iff_left (unitDiskFlow_den_pos hx t).ne', mul_eq_zero,
    or_iff_right hr_pos.ne']
  set r := Real.sqrt (1 - (x 1) ^ 2) with hr_def
  have hexp : x 0 * Real.cosh (r * t) + r * Real.sinh (r * t) =
      Real.exp (-(r * t)) / 2 * ((r + x 0) * Real.exp (2 * r * t) - (r - x 0)) := by
    have he : Real.exp (r * t) ≠ 0 := (Real.exp_pos (r * t)).ne'
    rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, show 2 * r * t = r * t + r * t by ring,
      Real.exp_add]; field_simp; ring
  rw [hexp, mul_eq_zero, or_iff_right (by positivity : Real.exp (-(r * t)) / 2 ≠ 0), sub_eq_zero,
    unitDiskHitTime_def, ← hr_def]
  have hr2 : 2 * r ≠ 0 := by positivity
  refine ⟨fun heq ↦ ?_, fun ht ↦ ?_⟩
  · have hlog := congrArg Real.log (show Real.exp (2 * r * t) = ((r + x 0) / (r - x 0))⁻¹ by
      rw [inv_div, eq_div_iff hadd.ne', mul_comm]; exact heq)
    rw [Real.log_exp, Real.log_inv] at hlog; field_simp; linarith
  · rw [show 2 * r * t = -Real.log ((r + x 0) / (r - x 0)) by rw [ht]; field_simp,
      Real.exp_neg, Real.exp_log (div_pos hadd hsub), inv_div]; field_simp
/-- Every point `x ∈ unitDiskDomain` crosses `unitDiskChord` at a unique finite time `t : ℝ`. -/
theorem existsUnique_unitDiskFlow_mem_unitDiskChord {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitDiskDomain) : ∃! t : ℝ, unitDiskFlow t x ∈ unitDiskChord :=
  ⟨unitDiskHitTime x, (unitDiskFlow_mem_unitDiskChord_iff hx _).mpr rfl,
    fun _ ht ↦ (unitDiskFlow_mem_unitDiskChord_iff hx _).mp ht⟩

private def diskBump0 : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
private def diskBump1 : ContDiffBump (0 : ℝ) := ⟨1 / 2, 3 / 5, by norm_num, by norm_num⟩
private def diskCut : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
  ⟨4 / 5, 9 / 10, by norm_num, by norm_num⟩
private def diskSmoothDenom (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - diskCut x * ((x 0) ^ 2 + (x 1) ^ 2)
private lemma diskBump1_zero {s : ℝ} (hs : 3 / 5 ≤ |s|) : diskBump1 s = 0 :=
  diskBump1.zero_of_le_dist (by rw [dist_zero_right, Real.norm_eq_abs]; exact hs)
private lemma diskSmoothDenom_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < diskSmoothDenom x := by
  dsimp only [diskSmoothDenom]; by_cases hx : ‖x‖ < 9 / 10
  · have hsq : (x 0) ^ 2 + (x 1) ^ 2 < (9 / 10) ^ 2 := by
      rw [← Fin.sum_univ_two fun i ↦ (x i) ^ 2, ← EuclideanSpace.real_norm_sq_eq]
      exact (sq_lt_sq₀ (norm_nonneg x) (by norm_num)).mpr hx
    linarith [mul_le_mul (diskCut.le_one (x := x)) hsq.le (by positivity) zero_le_one]
  · rw [diskCut.zero_of_le_dist (by rw [dist_zero_right]; exact not_lt.mp hx), zero_mul, sub_zero]
    exact zero_lt_one
private def diskPsiAux (b : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  diskBump0 (x 0) * b (x 1) / diskSmoothDenom x
private lemma diskPsiAux_props {b : ℝ → ℝ} (hb_sm : ContDiff ℝ (⊤ : ℕ∞) b)
    (hb : ∀ s : ℝ, 3 / 5 ≤ |s| → b s = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (diskPsiAux b) ∧ HasCompactSupport (diskPsiAux b) ∧
      tsupport (diskPsiAux b) ⊆ unitDiskDomain ∧ ∀ x : EuclideanSpace ℝ (Fin 2),
        TauCeti.PDE.pointwiseDiv (fun y ↦ diskPsiAux b y • unitDiskVec y) x =
          deriv diskBump0 (x 0) * b (x 1) := by
  let B45 := closedBall (0 : EuclideanSpace ℝ (Fin 2)) (4 / 5)
  have hsupp : Function.support (diskPsiAux b) ⊆ B45 := fun x hx ↦ by
    rw [Function.mem_support] at hx
    have hx0 : |x 0| < 1 / 2 := by
      by_contra h; exact hx (by simp [diskPsiAux, diskBump0.zero_of_le_dist
        (by rw [dist_zero_right, Real.norm_eq_abs]; exact not_lt.mp h)])
    have hx1 : |x 1| < 3 / 5 := by
      by_contra h; exact hx (by simp [diskPsiAux, hb (x 1) (not_lt.mp h)])
    rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg x) (by norm_num),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith [abs_lt.mp hx0, abs_lt.mp hx1]
  have hden_sm : ContDiff ℝ (⊤ : ℕ∞) diskSmoothDenom :=
    contDiff_const.sub ((diskCut.contDiff (n := (⊤ : ℕ∞))).mul
      (((proj2d 0).contDiff.pow 2).add ((proj2d 1).contDiff.pow 2)))
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (diskPsiAux b) :=
    (((diskBump0.contDiff (n := (⊤ : ℕ∞))).comp (proj2d 0).contDiff).mul
      (hb_sm.comp (proj2d 1).contDiff)).div hden_sm fun x ↦ (diskSmoothDenom_pos x).ne'
  have hvec_eq (y : EuclideanSpace ℝ (Fin 2)) :
      diskPsiAux b y • unitDiskVec y = (diskBump0 (y 0) * b (y 1)) • e2d 0 := by
    rw [show unitDiskVec y = (1 - (y 0) ^ 2 - (y 1) ^ 2) • e2d 0 by
      refine ext_fin2 ?_ ?_ <;> simp [unitDiskVec_def, e2d, EuclideanSpace.single], smul_smul]
    congr 1; by_cases hy : y ∈ B45
    · have hden_eq : diskSmoothDenom y = 1 - (y 0) ^ 2 - (y 1) ^ 2 := by
        dsimp [diskSmoothDenom]; rw [diskCut.one_of_mem_closedBall hy]; ring
      dsimp [diskPsiAux]; rw [← hden_eq]; exact div_mul_cancel₀ _ (diskSmoothDenom_pos y).ne'
    · have hzero : diskPsiAux b y = 0 := by
        by_contra hne; exact hy (hsupp (Function.mem_support.mpr hne))
      rw [hzero, (div_eq_zero_iff.mp hzero).resolve_right (diskSmoothDenom_pos y).ne', zero_mul]
  refine ⟨hsm, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (4 / 5)) hsupp,
    (closure_minimal hsupp isClosed_closedBall).trans (closedBall_subset_ball (by norm_num)),
    fun x ↦ ?_⟩
  let a : ℝ → ℝ := diskBump0
  have ha := ((diskBump0.contDiff (n := 1)).differentiable one_ne_zero (proj2d 0 x)).hasDerivAt
  have hbw := (hb_sm.differentiable (by simp) (proj2d 1 x)).hasDerivAt
  rw [show (fun y ↦ diskPsiAux b y • unitDiskVec y) =
    fun y ↦ (a (proj2d 0 y) * b (proj2d 1 y)) • e2d 0 from funext hvec_eq,
    pointwiseDiv_smul_e0 (hfd_congr (fun y ↦ a (proj2d 0 y) * b (proj2d 1 y))
      ((ha.comp_hasFDerivAt x (proj2d 0).hasFDerivAt).mul
        (hbw.comp_hasFDerivAt x (proj2d 1).hasFDerivAt)) fun _ ↦ rfl)]
  simp [proj2d, e2d, EuclideanSpace.single, mul_comm]

private lemma not_exists_green_section_unitDisk_core {G : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hGm : AEStronglyMeasurable G (volume.restrict unitDiskDomain))
    (hBase_int : IntegrableOn
      (fun x ↦ G x * (-TauCeti.PDE.pointwiseDiv (fun y ↦ diskPsiAux diskBump1 y • unitDiskVec y) x))
      unitDiskDomain volume)
    (hrep : ∀ ψ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ unitDiskDomain → (∫ x in unitDiskDomain,
        G x * (-TauCeti.PDE.pointwiseDiv (fun y ↦ ψ y • unitDiskVec y) x)) = ψ 0) : False := by
  let μ := volume.restrict unitDiskDomain
  let ψBase := diskPsiAux diskBump1
  let ψSeq (n : ℕ) := diskPsiAux fun s ↦ diskBump0 ((n + 1 : ℝ) * s)
  have hbn (n : ℕ) : ∀ s : ℝ, 3 / 5 ≤ |s| → diskBump0 ((n + 1 : ℝ) * s) = 0 := fun s hs ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    refine diskBump0.zero_of_le_dist ?_
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg (zero_le_one.trans hn1)]
    exact (by linarith : (1 / 2 : ℝ) ≤ |s|).trans (le_mul_of_one_le_left (abs_nonneg s) hn1)
  obtain ⟨_, _, _, hd_base⟩ := diskPsiAux_props (diskBump1.contDiff (n := (⊤ : ℕ∞)))
    fun _ ↦ diskBump1_zero
  have hp_seq (n : ℕ) := diskPsiAux_props (b := fun s ↦ diskBump0 ((n + 1 : ℝ) * s))
    ((diskBump0.contDiff (n := (⊤ : ℕ∞))).comp
      ((contDiff_const (c := (n + 1 : ℝ))).mul contDiff_id)) (hbn n)
  have hd_seq (n : ℕ) (x) : TauCeti.PDE.pointwiseDiv (fun y ↦ ψSeq n y • unitDiskVec y) x =
      deriv diskBump0 (x 0) * diskBump0 ((n + 1 : ℝ) * x 1) := (hp_seq n).2.2.2 x
  have hF_meas (n : ℕ) : AEStronglyMeasurable
      (fun x ↦ G x * (-TauCeti.PDE.pointwiseDiv (fun y ↦ ψSeq n y • unitDiskVec y) x)) μ := by
    rw [show (fun x ↦ G x * (-TauCeti.PDE.pointwiseDiv (fun y ↦ ψSeq n y • unitDiskVec y) x)) =
      fun x ↦ G x * -(deriv diskBump0 (x 0) * diskBump0 ((n + 1 : ℝ) * x 1)) by ext x; rw [hd_seq]]
    exact hGm.mul (continuous_neg.comp (((((diskBump0.contDiff (n := 1)).continuous_deriv
      le_rfl).comp (proj2d 0).continuous)).mul (diskBump0.continuous.comp
      (continuous_const.mul (proj2d 1).continuous)))).aestronglyMeasurable
  have hdom (n : ℕ) (s : ℝ) : diskBump0 ((n + 1 : ℝ) * s) ≤ diskBump1 s := by
    by_cases hs : |s| ≤ 1 / 2
    · rw [diskBump1.one_of_mem_closedBall
        (by rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; exact hs)]; exact diskBump0.le_one
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
      rw [diskBump0.zero_of_le_dist (by
        rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg (zero_le_one.trans hn1)]
        exact (not_le.mp hs).le.trans (le_mul_of_one_le_left (abs_nonneg s) hn1))]
      exact diskBump1.nonneg
  have hF_le (n : ℕ) : ∀ᵐ x ∂μ,
      ‖G x * (-TauCeti.PDE.pointwiseDiv (fun y ↦ ψSeq n y • unitDiskVec y) x)‖ ≤
        ‖G x * (-TauCeti.PDE.pointwiseDiv (fun y ↦ ψBase y • unitDiskVec y) x)‖ :=
    Eventually.of_forall fun x ↦ by
      rw [hd_seq, hd_base, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_neg,
        abs_mul, abs_mul, abs_of_nonneg (diskBump0.nonneg' _), abs_of_nonneg (diskBump1.nonneg' _)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hdom n (x 1)) (abs_nonneg _)) (abs_nonneg _)
  have hae_ne : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂μ, x 1 ≠ 0 := by
    refine ae_restrict_of_ae ?_; rw [ae_iff]
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := LinearMap.ker (proj2d 1).toLinearMap
    rw [show {x : EuclideanSpace ℝ (Fin 2) | ¬ x 1 ≠ 0} = (K : Set _) by ext x; simp [K, proj2d]]
    exact Measure.addHaar_submodule volume K fun htop ↦ by
      have hmem : e2d 1 ∈ K := htop ▸ Submodule.mem_top
      simp [K, proj2d, e2d, EuclideanSpace.single] at hmem
  have hF_lim : ∀ᵐ x ∂μ, Tendsto
      (fun n ↦ G x * (-TauCeti.PDE.pointwiseDiv (fun y ↦ ψSeq n y • unitDiskVec y) x))
      atTop (𝓝 0) := by
    filter_upwards [hae_ne] with x hx1; refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 / 2) / |x 1|)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hpos : 0 < |x 1| := abs_pos.mpr hx1
    have hle : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hn
    have hdist : diskBump0.rOut ≤ dist ((n + 1 : ℝ) * x 1) 0 := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (le_add_of_nonneg_of_le (Nat.cast_nonneg n) zero_le_one)]
      exact ((div_lt_iff₀ hpos).mp hN).le.trans (mul_le_mul_of_nonneg_right hle hpos.le)
    symm; rw [hd_seq, diskBump0.zero_of_le_dist hdist, mul_zero, neg_zero, mul_zero]
  have htend := tendsto_integral_of_dominated_convergence
    (fun x ↦ ‖G x * (-TauCeti.PDE.pointwiseDiv (fun y ↦ ψBase y • unitDiskVec y) x)‖) hF_meas
    hBase_int.norm hF_le hF_lim
  have hval (n : ℕ) :
      (∫ x, G x * (-TauCeti.PDE.pointwiseDiv (fun y ↦ ψSeq n y • unitDiskVec y) x) ∂μ) = 1 := by
    rw [hrep (ψSeq n) (hp_seq n).1 (hp_seq n).2.1 (hp_seq n).2.2.1]
    dsimp only [ψSeq, diskPsiAux, diskSmoothDenom]
    simp only [PiLp.zero_apply, mul_zero, sq, add_zero, sub_zero, div_one]
    rw [diskBump0.one_of_mem_closedBall (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 4)),
      mul_one]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds
    (by simpa only [integral_zero] using htend.congr hval))

/-- **Unit-disk transverse Dirac obstruction (measurable section)**: no measurable
`G : EuclideanSpace ℝ (Fin 2) → ℝ` has `G * (-div (ψ • unitDiskVec))` integrable on
`unitDiskDomain` with integral `ψ 0` for all `ψ ∈ C_c^∞(unitDiskDomain)`. -/
theorem not_exists_l2_green_section_unitDisk :
    ¬ ∃ G : EuclideanSpace ℝ (Fin 2) → ℝ, Measurable G ∧
      ∀ ψ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ unitDiskDomain →
        IntegrableOn (fun x ↦ G x * (-TauCeti.PDE.pointwiseDiv (fun y ↦ ψ y • unitDiskVec y) x))
          unitDiskDomain volume ∧
        (∫ x in unitDiskDomain,
          G x * (-TauCeti.PDE.pointwiseDiv (fun y ↦ ψ y • unitDiskVec y) x)) = ψ 0 := by
  rintro ⟨G, hGm, hG⟩
  obtain ⟨hsm, hcs, hts, _⟩ := diskPsiAux_props (diskBump1.contDiff (n := (⊤ : ℕ∞)))
    fun _ ↦ diskBump1_zero
  exact not_exists_green_section_unitDisk_core hGm.aestronglyMeasurable (hG _ hsm hcs hts).1
    fun ψ h1 h2 h3 ↦ (hG ψ h1 h2 h3).2

/-- **`L²(unitDiskDomain)` Green-section nonexistence**: no `G_lp : Lp ℝ 2 (volume.restrict
unitDiskDomain)` reproduces `ψ 0` against `-div (ψ • unitDiskVec)` for all
`ψ ∈ C_c^∞(unitDiskDomain)`. -/
theorem not_exists_lp_green_section_unitDisk :
    ¬ ∃ G_lp : Lp ℝ 2 (volume.restrict unitDiskDomain),
      ∀ ψ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ unitDiskDomain →
        (∫ x in unitDiskDomain,
          G_lp x * (-TauCeti.PDE.pointwiseDiv (fun y ↦ ψ y • unitDiskVec y) x)) = ψ 0 := by
  rintro ⟨G_lp, hG⟩
  have : Fact (volume unitDiskDomain < ⊤) := ⟨by rw [unitDiskDomain_def]; exact measure_ball_lt_top⟩
  obtain ⟨_, _, _, hd_base⟩ := diskPsiAux_props (diskBump1.contDiff (n := (⊤ : ℕ∞)))
    fun _ ↦ diskBump1_zero
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(deriv diskBump0 (x 0) * diskBump1 (x 1))
  have hφ : Continuous φ := continuous_neg.comp (((((diskBump0.contDiff (n := 1)).continuous_deriv
    le_rfl).comp (proj2d 0).continuous)).mul (diskBump1.continuous.comp (proj2d 1).continuous))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    1).exists_bound_of_continuousOn hφ.continuousOn
  refine not_exists_green_section_unitDisk_core (Lp.aestronglyMeasurable G_lp) ?_ hG
  rw [show (fun x ↦ G_lp x *
    (-TauCeti.PDE.pointwiseDiv (fun y ↦ diskPsiAux diskBump1 y • unitDiskVec y) x)) =
    fun x ↦ G_lp x * φ x by ext x; dsimp only [φ]; rw [hd_base x]]
  refine (((Lp.memLp G_lp).integrable one_le_two).norm.mul_const |C|).mono'
    ((Lp.aestronglyMeasurable G_lp).mul hφ.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem isOpen_unitDiskDomain.measurableSet] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hC x (ball_subset_closedBall hx)).trans (le_abs_self C))
    (norm_nonneg _)
end UnitDiskCounterexample

/-! ### 2. Bounded-Interval Logistic Complete-Flow Counterexample to Kernel Unification -/

section LogisticUnificationCounterexample
private lemma hd_one_sub_inv {ξ : ℝ} (h1ξ : 1 - ξ ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (1 - s)⁻¹) (((1 - ξ) ^ 2)⁻¹) ξ := by
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) ξ :=
    hd_congr _ (((hasDerivAt_const ξ (1 : ℝ)).sub (hasDerivAt_id ξ)).congr_deriv (zero_sub 1))
      fun _ ↦ rfl
  exact hd_congr _ ((hsub.inv h1ξ).congr_deriv (by ring)) fun _ ↦ rfl

/-- Smooth 1D logistic vector field `f(x) = x * (1 - x)` vanishing at `0` and `1`. -/
def logisticVec (x : ℝ) : ℝ := x * (1 - x)
/-- Unfolding formula for `logisticVec`. -/
theorem logisticVec_def (x : ℝ) : logisticVec x = x * (1 - x) := by rfl
/-- Pointwise evaluation formula for `logisticVec`. -/
@[simp, grind =] theorem logisticVec_apply (x : ℝ) : logisticVec x = x * (1 - x) := by rfl
/-- Global `C^∞` smoothness of `logisticVec` on `ℝ`. -/
theorem contDiff_logisticVec : ContDiff ℝ (⊤ : ℕ∞) logisticVec :=
  contDiff_id.mul (contDiff_const.sub contDiff_id)
/-- Exact complete logistic flow `s_t(x) = x * exp t / (1 - x + x * exp t)` on `(0, 1)`. -/
def logisticFlow (t x : ℝ) : ℝ := x * Real.exp t / (1 - x + x * Real.exp t)
/-- Unfolding formula for `logisticFlow`. -/
theorem logisticFlow_def (t x : ℝ) :
    logisticFlow t x = x * Real.exp t / (1 - x + x * Real.exp t) := by rfl
/-- Pointwise evaluation formula for `logisticFlow`. -/
@[simp, grind =] theorem logisticFlow_apply (t x : ℝ) :
    logisticFlow t x = x * Real.exp t / (1 - x + x * Real.exp t) := by rfl
private lemma logisticFlow_den_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    0 < 1 - x + x * Real.exp t := by
  have hx0 : 0 < x := hx.1; have hx1 : 0 < 1 - x := sub_pos.mpr hx.2; positivity
/-- Complete invariance of `Set.Ioo (0 : ℝ) 1` under `logisticFlow t` for all `t : ℝ`. -/
theorem logisticFlow_mem_Ioo (t : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    logisticFlow t x ∈ Ioo (0 : ℝ) 1 := by
  have hx0 : 0 < x := hx.1; have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hden := logisticFlow_den_pos hx t; rw [logisticFlow_apply]
  exact ⟨div_pos (by positivity) hden, (div_lt_one hden).mpr (by linarith)⟩
/-- Initial-time identity `logisticFlow 0 x = x`. -/
theorem logisticFlow_zero (x : ℝ) : logisticFlow 0 x = x := by simp [logisticFlow_apply]
/-- One-parameter flow group law `logisticFlow (s + t) x = logisticFlow s (logisticFlow t x)`. -/
theorem logisticFlow_add (s t : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    logisticFlow (s + t) x = logisticFlow s (logisticFlow t x) := by
  have hDt := (logisticFlow_den_pos hx t).ne'; have hDst := (logisticFlow_den_pos hx (s + t)).ne'
  have hDs := (logisticFlow_den_pos (logisticFlow_mem_Ioo t hx) s).ne'
  simp only [logisticFlow_apply] at hDs ⊢; rw [Real.exp_add] at hDst ⊢
  rw [div_eq_div_iff hDst hDs]; field_simp; ring
/-- Left-inverse law `logisticFlow (-t) (logisticFlow t x) = x` on `Set.Ioo (0 : ℝ) 1`. -/
theorem logisticFlow_neg_apply (t : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    logisticFlow (-t) (logisticFlow t x) = x := by
  rw [← logisticFlow_add (-t) t hx, neg_add_cancel, logisticFlow_zero]
/-- Right-inverse law `logisticFlow t (logisticFlow (-t) x) = x` on `Set.Ioo (0 : ℝ) 1`. -/
theorem logisticFlow_apply_neg (t : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    logisticFlow t (logisticFlow (-t) x) = x := by
  rw [← logisticFlow_add t (-t) hx, add_neg_cancel, logisticFlow_zero]
/-- Exact ODE `d/dr (logisticFlow r x)|_{r = t} = logisticVec (logisticFlow t x)` on `(0, 1)`. -/
theorem hasDerivAt_logisticFlow {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ logisticFlow r x) (logisticVec (logisticFlow t x)) t := by
  have hu := (Real.hasDerivAt_exp t).const_mul x
  have hv : HasDerivAt (fun r : ℝ ↦ 1 - x + x * Real.exp r) (x * Real.exp t) t :=
    hd_congr _ (((hasDerivAt_const t (1 - x)).add hu).congr_deriv (zero_add _)) fun _ ↦ rfl
  have hden_ne := (logisticFlow_den_pos hx t).ne'
  refine hd_congr _ ((hu.div hv hden_ne).congr_deriv ?_) fun _ ↦ rfl
  rw [logisticVec_apply, logisticFlow_apply]; field_simp

/-- Causal Green section `G(x, ξ) = 1_{[0, x]}(ξ) * (1 - x) / (x * (1 - ξ)²)` on `(0, 1)`. -/
def logisticGreenSection (x ξ : ℝ) : ℝ :=
  if ξ ∈ Icc (0 : ℝ) x then (1 - x) / (x * (1 - ξ) ^ 2) else 0
/-- Unfolding formula for `logisticGreenSection`. -/
theorem logisticGreenSection_def (x ξ : ℝ) :
    logisticGreenSection x ξ =
      if ξ ∈ Icc (0 : ℝ) x then (1 - x) / (x * (1 - ξ) ^ 2) else 0 := by rfl
/-- Pointwise evaluation formula for `logisticGreenSection`. -/
@[simp, grind =] theorem logisticGreenSection_apply (x ξ : ℝ) :
    logisticGreenSection x ξ =
      if ξ ∈ Icc (0 : ℝ) x then (1 - x) / (x * (1 - ξ) ^ 2) else 0 := by rfl
/-- Square-integrability `MemLp (logisticGreenSection x) 2 (volume.restrict (Ioo 0 1))` for every
`x ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem memLp_logisticGreenSection {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    MemLp (logisticGreenSection x) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have : Fact (volume (Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  have hx0 : 0 < x := hx.1; have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hmeas : Measurable (logisticGreenSection x) := by
    rw [show logisticGreenSection x =
      (Icc (0 : ℝ) x).indicator (fun ξ ↦ (1 - x) / (x * (1 - ξ) ^ 2)) by
      ext ξ; simp [logisticGreenSection_apply, Set.indicator_apply]]
    exact (measurable_const.div (measurable_const.mul
      ((measurable_const.sub measurable_id).pow_const 2))).indicator measurableSet_Icc
  refine MemLp.of_bound hmeas.aestronglyMeasurable ((x * (1 - x))⁻¹)
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [logisticGreenSection_apply]; split_ifs with hξ
  · have h1ξ : 1 - x ≤ 1 - ξ := by linarith [hξ.2]
    have hpos : 0 < x * (1 - x) ^ 2 := by positivity
    have hle : x * (1 - x) ^ 2 ≤ x * (1 - ξ) ^ 2 :=
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ hx1.le (hx1.le.trans h1ξ)).mpr h1ξ) hx0.le
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hx1.le (hpos.le.trans hle))]
    exact (div_le_div_of_nonneg_left hx1.le hpos hle).trans_eq (by field_simp)
  · rw [norm_zero]; positivity

private lemma intervalIntegral_indicator_Icc_eq_sub {f F : ℝ → ℝ} {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1)
    (hf : ContinuousOn f (Icc 0 m)) (hF : ∀ ξ ∈ Icc 0 m, HasDerivAt F (f ξ) ξ) :
    (∫ ξ in (0 : ℝ)..1, (if ξ ∈ Icc (0 : ℝ) m then f ξ else 0)) = F m - F 0 := by
  let g : ℝ → ℝ := fun ξ ↦ if ξ ∈ Icc (0 : ℝ) m then f ξ else 0
  have h1 : ∀ᵐ ξ ∂volume, ξ ∈ uIoc 0 m → f ξ = g ξ := Eventually.of_forall fun ξ hξ ↦ by
    rw [uIoc_of_le hm.1.le] at hξ
    have hmem : ξ ∈ Icc (0 : ℝ) m := ⟨hξ.1.le, hξ.2⟩; dsimp [g]; simp only [hmem, ↓reduceIte]
  have h2 : ∀ᵐ ξ ∂volume, ξ ∈ uIoc m 1 → (0 : ℝ) = g ξ := Eventually.of_forall fun ξ hξ ↦ by
    rw [uIoc_of_le hm.2.le] at hξ
    have hnot : ξ ∉ Icc (0 : ℝ) m := fun hk ↦ not_le.mpr hξ.1 hk.2
    dsimp [g]; simp only [hnot, ↓reduceIte]
  have hfi : IntervalIntegrable f volume 0 m := hf.intervalIntegrable_of_Icc hm.1.le
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hfi.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr h1))
      ((intervalIntegrable_const (c := (0 : ℝ))).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr h2)),
    ← intervalIntegral.integral_congr_ae h1, ← intervalIntegral.integral_congr_ae h2,
    intervalIntegral.integral_zero, add_zero]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hm.1.le]) hfi

/-- **Exact Green reproduction on `(0, 1)`**: for every `C¹` function `u : ℝ → ℝ` and every
`x ∈ Set.Ioo (0 : ℝ) 1`, integrating `logisticGreenSection x` against
`L u(ξ) = logisticVec ξ * deriv u ξ - (-1) * u ξ` over `0..1` recovers `u x`. -/
theorem integral_logisticGreenSection_reproduces {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    (∫ ξ in (0 : ℝ)..1,
      logisticGreenSection x ξ * (logisticVec ξ * deriv u ξ - (-1 : ℝ) * u ξ)) = u x := by
  have hx0 : x ≠ 0 := hx.1.ne'; have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  let f : ℝ → ℝ := fun ξ ↦ (1 - x) / x * ((logisticVec ξ * deriv u ξ + u ξ) / (1 - ξ) ^ 2)
  let F : ℝ → ℝ := fun ξ ↦ (1 - x) / x * (ξ * u ξ / (1 - ξ))
  have hcongr (ξ : ℝ) : logisticGreenSection x ξ *
      (logisticVec ξ * deriv u ξ - (-1 : ℝ) * u ξ) = if ξ ∈ Icc (0 : ℝ) x then f ξ else 0 := by
    rw [logisticGreenSection_apply]; split_ifs with hξ
    · have h1ξ : 1 - ξ ≠ 0 := by linarith [hξ.2, hx.2]
      dsimp [f]; field_simp; ring
    · ring
  have hf_cont : ContinuousOn f (Icc 0 x) :=
    continuousOn_const.mul (ContinuousOn.div
      (((contDiff_logisticVec.continuous.mul (hu.continuous_deriv le_rfl)).add
        hu.continuous).continuousOn) (((continuous_const.sub continuous_id).pow 2).continuousOn)
      fun ξ hξ ↦ pow_ne_zero 2 (by linarith [hξ.2, hx.2]))
  have hderiv : ∀ ξ ∈ Icc 0 x, HasDerivAt F (f ξ) ξ := fun ξ hξ ↦ by
    have h1ξ : 1 - ξ ≠ 0 := by linarith [hξ.2, hx.2]
    have hnum : HasDerivAt (fun s : ℝ ↦ s * u s) (1 * u ξ + ξ * deriv u ξ) ξ :=
      hd_congr _ ((hasDerivAt_id ξ).mul ((hu.differentiable one_ne_zero ξ).hasDerivAt)) fun _ ↦ rfl
    have hden : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) ξ :=
      hd_congr _ (((hasDerivAt_const ξ (1 : ℝ)).sub (hasDerivAt_id ξ)).congr_deriv (zero_sub 1))
        fun _ ↦ rfl
    exact hd_congr F (((hnum.div hden h1ξ).const_mul ((1 - x) / x)).congr_deriv
      (by dsimp [f, logisticVec]; ring)) fun _ ↦ rfl
  simp_rw [hcongr]
  rw [intervalIntegral_indicator_Icc_eq_sub hx hf_cont hderiv]; dsimp [F]; field_simp; ring

/-- Symmetrized Green kernel `K^G(x, y) = ∫_0^1 G(x, ξ) G(y, ξ) dξ` for `logisticGreenSection`. -/
def logisticGreenKernel (x y : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..1, logisticGreenSection x ξ * logisticGreenSection y ξ
/-- Unfolding formula for `logisticGreenKernel`. -/
theorem logisticGreenKernel_def (x y : ℝ) :
    logisticGreenKernel x y =
      ∫ ξ in (0 : ℝ)..1, logisticGreenSection x ξ * logisticGreenSection y ξ := by rfl
/-- Pointwise evaluation formula for `logisticGreenKernel`. -/
@[simp, grind =] theorem logisticGreenKernel_apply (x y : ℝ) :
    logisticGreenKernel x y =
      ∫ ξ in (0 : ℝ)..1, logisticGreenSection x ξ * logisticGreenSection y ξ := by rfl
/-- Exact closed form `logisticGreenKernel x y = ((1 - x)(1 - y) / (3 x y)) * ((1 - min x y)⁻³ - 1)`
for all `x, y ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem logisticGreenKernel_eq_closedForm {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    logisticGreenKernel x y =
      ((1 - x) * (1 - y)) / (3 * x * y) * ((1 - min x y)⁻¹ ^ 3 - 1) := by
  have hx0 : x ≠ 0 := hx.1.ne'; have hy0 : y ≠ 0 := hy.1.ne'
  let m := min x y
  have hm : m ∈ Ioo (0 : ℝ) 1 := ⟨lt_min hx.1 hy.1, (min_le_left x y).trans_lt hx.2⟩
  let c : ℝ := (1 - x) * (1 - y) / (x * y)
  let f : ℝ → ℝ := fun ξ ↦ c * ((1 - ξ) ^ 4)⁻¹
  let F : ℝ → ℝ := fun ξ ↦ c / 3 * (1 - ξ)⁻¹ ^ 3
  have hcongr (ξ : ℝ) : logisticGreenSection x ξ * logisticGreenSection y ξ =
      if ξ ∈ Icc (0 : ℝ) m then f ξ else 0 := by
    have hiff : (ξ ∈ Icc (0 : ℝ) x ∧ ξ ∈ Icc (0 : ℝ) y) ↔ ξ ∈ Icc (0 : ℝ) m := by
      simp only [m, mem_Icc, le_min_iff]; tauto
    by_cases hm_ξ : ξ ∈ Icc (0 : ℝ) m
    · rcases hiff.mpr hm_ξ with ⟨hx_ξ, hy_ξ⟩
      have h1ξ : 1 - ξ ≠ 0 := by linarith [hm_ξ.2, hm.2]
      simp only [logisticGreenSection_apply, hx_ξ, hy_ξ, hm_ξ, ↓reduceIte, f, c]; field_simp
    · rcases not_and_or.mp (mt hiff.mp hm_ξ) with hnx | hny
      · simp only [logisticGreenSection_apply, hnx, hm_ξ, ↓reduceIte, zero_mul]
      · simp only [logisticGreenSection_apply, hny, hm_ξ, ↓reduceIte, mul_zero]
  have hf_cont : ContinuousOn f (Icc 0 m) :=
    continuousOn_const.mul (ContinuousOn.inv₀
      (((continuous_const.sub continuous_id).pow 4).continuousOn)
      fun ξ hξ ↦ pow_ne_zero 4 (by linarith [hξ.2, hm.2]))
  have hderiv : ∀ ξ ∈ Icc 0 m, HasDerivAt F (f ξ) ξ := fun ξ hξ ↦ by
    have h1ξ : 1 - ξ ≠ 0 := by linarith [hξ.2, hm.2]
    exact hd_congr F ((((hd_one_sub_inv h1ξ).pow 3).const_mul (c / 3)).congr_deriv
      (by dsimp [f]; field_simp)) fun _ ↦ rfl
  rw [logisticGreenKernel_apply]; simp_rw [hcongr]
  rw [intervalIntegral_indicator_Icc_eq_sub hm hf_cont hderiv]; dsimp [F, c, m]; ring

/-- Trajectory Laplace resolvent kernel `K^{res}_α(x, y)` for `logisticFlow` on `(0, 1)`. -/
def logisticResolventKernel (α x y : ℝ) : ℝ :=
  if x ≤ y then (y * (1 - y))⁻¹ * ((x * (1 - y)) / (y * (1 - x))) ^ α else 0
/-- Unfolding formula for `logisticResolventKernel`. -/
theorem logisticResolventKernel_def (α x y : ℝ) :
    logisticResolventKernel α x y =
      if x ≤ y then (y * (1 - y))⁻¹ * ((x * (1 - y)) / (y * (1 - x))) ^ α else 0 := by rfl
/-- Pointwise evaluation formula for `logisticResolventKernel`. -/
@[simp, grind =] theorem logisticResolventKernel_apply (α x y : ℝ) :
    logisticResolventKernel α x y =
      if x ≤ y then (y * (1 - y))⁻¹ * ((x * (1 - y)) / (y * (1 - x))) ^ α else 0 := by rfl
private lemma logisticFlow_injOn {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    InjOn (fun t : ℝ ↦ logisticFlow t x) (Ioi (0 : ℝ)) := by
  intro t₁ _ t₂ _ heq
  have h1 := (logisticFlow_den_pos hx t₁).ne'; have h2 := (logisticFlow_den_pos hx t₂).ne'
  dsimp only at heq; simp only [logisticFlow_apply] at heq; rw [div_eq_div_iff h1 h2] at heq
  exact Real.exp_injective (mul_left_cancel₀ (mul_ne_zero hx.1.ne' (sub_pos.mpr hx.2).ne')
    (by linear_combination heq))
private lemma image_logisticFlow_Ioi {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (fun t : ℝ ↦ logisticFlow t x) '' Ioi (0 : ℝ) = Ioo x 1 := by
  have hx0 : 0 < x := hx.1; have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  ext y; constructor
  · rintro ⟨t, ht, rfl⟩; dsimp only
    have hden := logisticFlow_den_pos hx t; have hexp : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    exact ⟨by rw [logisticFlow_apply, lt_div_iff₀ hden]; nlinarith [mul_pos hx0 hx1],
      (logisticFlow_mem_Ioo t hx).2⟩
  · rintro ⟨hxy, hy1⟩
    have hy0 : 0 < y := hx0.trans hxy; have hy1' : 0 < 1 - y := sub_pos.mpr hy1
    let q := (y * (1 - x)) / (x * (1 - y))
    have hq1 : 1 < q := by rw [one_lt_div (by positivity)]; nlinarith
    refine ⟨Real.log q, Real.log_pos hq1, ?_⟩
    dsimp only; rw [logisticFlow_apply, Real.exp_log (zero_lt_one.trans hq1)]
    have hden_q : (1 - x) * (1 - y) + (1 - x) * y ≠ 0 := by nlinarith
    dsimp [q]; field_simp; ring
private lemma logisticResolvent_jacobian_ident (α : ℝ) {x t : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (ht : 0 < t) (ψ : ℝ → ℝ) :
    |logisticVec (logisticFlow t x)| •
        (logisticResolventKernel α x (logisticFlow t x) * ψ (logisticFlow t x)) =
      Real.exp (-α * t) * ψ (logisticFlow t x) := by
  set y := logisticFlow t x with hy_def
  have hy_mem : y ∈ Ioo x 1 := by rw [← image_logisticFlow_Ioi hx]; exact ⟨t, ht, rfl⟩
  have hy0 : 0 < y := hx.1.trans hy_mem.1; have hy1 : 0 < 1 - y := sub_pos.mpr hy_mem.2
  have hx0 : 0 < x := hx.1; have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hden := logisticFlow_den_pos hx t
  have hratio : (x * (1 - y)) / (y * (1 - x)) = Real.exp (-t) := by
    rw [hy_def, logisticFlow_apply, Real.exp_neg]; field_simp; ring
  have hrpow : (Real.exp (-t)) ^ α = Real.exp (-α * t) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos (-t)), Real.log_exp]; congr 1; ring
  rw [abs_of_pos (by rw [logisticVec_apply]; positivity)]
  simp only [smul_eq_mul, logisticResolventKernel_apply, hy_mem.1.le, ↓reduceIte,
    logisticVec_apply, hratio, hrpow]; field_simp

/-- **Trajectory-to-spatial change of variables** for `logisticResolventKernel` on `(0, 1)`. -/
theorem integral_logisticResolventKernel_eq (α : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (ψ : ℝ → ℝ) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-α * t) * ψ (logisticFlow t x)) =
      ∫ y in Ioo (0 : ℝ) 1, logisticResolventKernel α x y * ψ y := by
  let g : ℝ → ℝ := fun y ↦ logisticResolventKernel α x y * ψ y
  have hsub : Ioo x 1 ⊆ Ioo (0 : ℝ) 1 := fun y hy ↦ ⟨hx.1.trans hy.1, hy.2⟩
  have hae_diff : ∀ᵐ y ∂volume, y ∈ Ioo (0 : ℝ) 1 \ Ioo x 1 → g y = 0 := by
    have hne : ∀ᵐ y ∂volume, y ≠ x := by
      rw [ae_iff, show {y : ℝ | ¬ y ≠ x} = {x} by ext y; simp, Real.volume_singleton]
    filter_upwards [hne] with y hyx hy
    simp [g, logisticResolventKernel_apply,
      not_le.mpr (lt_of_le_of_ne (not_lt.mp fun hgt ↦ hy.2 ⟨hgt, hy.1.2⟩) hyx)]
  have himg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ ↦ (hasDerivAt_logisticFlow hx t).hasDerivWithinAt) (logisticFlow_injOn hx) g
  rw [image_logisticFlow_Ioi hx] at himg
  rw [show (∫ y in Ioo (0 : ℝ) 1, logisticResolventKernel α x y * ψ y) = ∫ y in Ioo (0 : ℝ) 1, g y
      from rfl,
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet hsub hae_diff,
    himg]; symm
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
    logisticResolvent_jacobian_ident α hx ht ψ

/-- **Laplace resolvent kernel pairing and PDE right-inverse identity** on `(0, 1)` for `0 < α`
(hence `α > Re(-1)`) and `ψ ∈ C_c¹(0, 1)`. -/
theorem logisticResolventKernel_trajectory_pairing {α : ℝ} (hα : 0 < α) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ)
    (htsupp : tsupport ψ ⊆ Ioo (0 : ℝ) 1) :
    (-1 : ℂ).re < α ∧
    IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t) * ψ (logisticFlow t x)) (Ioi (0 : ℝ)) volume ∧
    (∫ t in Ioi (0 : ℝ), Real.exp (-α * t) * ψ (logisticFlow t x)) =
      ∫ y in Ioo (0 : ℝ) 1, logisticResolventKernel α x y * ψ y ∧
    (∫ y : ℝ, logisticResolventKernel α x y * ψ y) =
      ∫ y in Ioo (0 : ℝ) 1, logisticResolventKernel α x y * ψ y ∧
    (∫ y in Ioo (0 : ℝ) 1,
      logisticResolventKernel α x y * (α * ψ y - logisticVec y * deriv ψ y)) = ψ x := by
  obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hψ.continuous
  have hflow_cont : Continuous (fun t : ℝ ↦ logisticFlow t x) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_logisticFlow hx t).continuousAt
  have hint_t : IntegrableOn (fun t : ℝ ↦ Real.exp (-α * t) * ψ (logisticFlow t x))
      (Ioi (0 : ℝ)) volume := by
    refine ((exp_neg_integrableOn_Ioi (0 : ℝ) hα).const_mul (max M 0)).mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hψ.continuous.comp hflow_cont)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((Real.norm_eq_abs _ ▸ hM (logisticFlow t x)).trans (le_max_left M 0)) (Real.exp_pos _).le
  have hfull : (∫ y : ℝ, logisticResolventKernel α x y * ψ y) =
      ∫ y in Ioo (0 : ℝ) 1, logisticResolventKernel α x y * ψ y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hy (htsupp hm)), mul_zero]).symm
  have hd_cont : Continuous (fun y : ℝ ↦ logisticVec y * deriv ψ y) :=
    contDiff_logisticVec.continuous.mul (hψ.continuous_deriv le_rfl)
  obtain ⟨M', hM'⟩ := hsupp.deriv.mul_left.exists_bound_of_continuous hd_cont
  have hfderiv_eq (y : ℝ) : fderiv ℝ ψ y (logisticVec y) = logisticVec y * deriv ψ y := by
    rw [((hψ.differentiable one_ne_zero y).hasDerivAt).hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hcont_orb : Continuous (fun t : ℝ ↦ fderiv ℝ ψ (logisticFlow t x)
      (logisticVec (logisticFlow t x))) := by
    rw [show (fun t : ℝ ↦ fderiv ℝ ψ (logisticFlow t x) (logisticVec (logisticFlow t x))) =
      (fun y ↦ logisticVec y * deriv ψ y) ∘ (fun t ↦ logisticFlow t x) by ext t; exact hfderiv_eq _]
    exact hd_cont.comp hflow_cont
  have hres := resolvent_along_flow hα (logisticFlow_zero x) (hasDerivAt_logisticFlow hx)
    (fun t ↦ hψ.differentiable one_ne_zero (logisticFlow t x)) hcont_orb
    ⟨M, fun t _ ↦ Real.norm_eq_abs _ ▸ hM (logisticFlow t x)⟩
    ⟨M', fun t _ ↦ by rw [hfderiv_eq]; exact Real.norm_eq_abs _ ▸ hM' (logisticFlow t x)⟩
  simp_rw [hfderiv_eq] at hres
  rw [integral_logisticResolventKernel_eq α hx (fun y ↦ α * ψ y - logisticVec y * deriv ψ y)]
    at hres
  exact ⟨by simp; linarith, hint_t, integral_logisticResolventKernel_eq α hx ψ, hfull, hres⟩

/-- **Bounded-interval logistic counterexample to literal kernel unification** on `Ω = (0, 1)`
with `closure Ω = [0, 1]`, `f = logisticVec`, complete flow `logisticFlow`, and `λ = -1`. -/
theorem logistic_kernelUnification_counterexample :
    let v : ℝ → ℝ := fun ξ ↦ 1 - ξ
    let u : ℝ → ℝ := logisticGreenKernel (1 / 2)
    closure (Ioo (0 : ℝ) 1) = Icc (0 : ℝ) 1 ∧
    (-1 : ℂ).re < (1 : ℝ) ∧ (-1 : ℂ).re < (2 : ℝ) ∧
    logisticResolventKernel 1 (1 / 3) (2 / 3) = 9 / 8 ∧
    logisticResolventKernel 2 (1 / 3) (2 / 3) = 9 / 32 ∧
    logisticResolventKernel 1 (1 / 3) (2 / 3) ≠ logisticResolventKernel 2 (1 / 3) (2 / 3) ∧
    logisticResolventKernel 1 (1 / 3) (2 / 3) ≠ logisticResolventKernel 1 (2 / 3) (1 / 3) ∧
    logisticGreenKernel (1 / 3) (2 / 3) = 19 / 24 ∧
    logisticResolventKernel 1 (1 / 3) (2 / 3) ≠ logisticGreenKernel (1 / 3) (2 / 3) ∧
    (∫ ξ in (0 : ℝ)..1,
      logisticGreenSection (1 / 2) ξ * (logisticVec ξ * deriv v ξ - (-1 : ℝ) * v ξ)) = v (1 / 2) ∧
    (∀ y ∈ Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2 : ℝ) 1,
      logisticVec y * deriv u y - (-1 : ℝ) * u y = logisticGreenSection (1 / 2) y) ∧
    0 < (∫ y in (0 : ℝ)..1, u y * v y) ∧
    ((∫ y in (0 : ℝ)..1, u y * v y) +
      ∫ y in (0 : ℝ)..1,
        logisticGreenSection (1 / 2) y * (logisticVec y * deriv v y - (-1 : ℝ) * v y)) ≠
      v (1 / 2) := by
  intro v u
  have hk1 : logisticResolventKernel 1 (1 / 3) (2 / 3) = 9 / 8 := by
    simp only [logisticResolventKernel_apply, show (1 / 3 : ℝ) ≤ 2 / 3 by norm_num, ↓reduceIte,
      Real.rpow_one]; norm_num
  have hk2 : logisticResolventKernel 2 (1 / 3) (2 / 3) = 9 / 32 := by
    simp only [logisticResolventKernel_apply, show (1 / 3 : ℝ) ≤ 2 / 3 by norm_num, ↓reduceIte]
    norm_cast; norm_num
  have hkasym : logisticResolventKernel 1 (2 / 3) (1 / 3) = 0 := by
    simp only [logisticResolventKernel_apply, show ¬ ((2 / 3 : ℝ) ≤ 1 / 3) by norm_num, ↓reduceIte]
  have hkg : logisticGreenKernel (1 / 3) (2 / 3) = 19 / 24 := by
    rw [logisticGreenKernel_eq_closedForm ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩,
      min_eq_left (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)]; norm_num
  have hv_sm : ContDiff ℝ 1 v := contDiff_const.sub contDiff_id
  have hv_rep := integral_logisticGreenSection_reproduces hv_sm
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1)
  have hu_closed : ∀ z ∈ Ioo (0 : ℝ) 1,
      u z = (1 - z) / (3 * z) * ((1 - min (1 / 2) z)⁻¹ ^ 3 - 1) := fun z hz ↦ by
    rw [show u z = logisticGreenKernel (1 / 2) z from rfl,
      logisticGreenKernel_eq_closedForm ⟨by norm_num, by norm_num⟩ hz]; ring
  have hu_pde : ∀ y ∈ Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2 : ℝ) 1,
      logisticVec y * deriv u y - (-1 : ℝ) * u y = logisticGreenSection (1 / 2) y := by
    rintro y (hy1 | hy2)
    · have hev : u =ᶠ[𝓝 y] fun z ↦ 3⁻¹ * ((1 - z)⁻¹ ^ 2 + (1 - z)⁻¹ + 1) := by
        filter_upwards [isOpen_Ioo.mem_nhds hy1] with z hz
        rw [hu_closed z ⟨hz.1, hz.2.trans (by norm_num)⟩, min_eq_right hz.2.le]
        have hz0 : z ≠ 0 := hz.1.ne'; have hz1 : 1 - z ≠ 0 := by linarith [hz.2]
        field_simp; ring
      have hy_1 : 1 - y ≠ 0 := by linarith [hy1.2]
      have hinv := hd_one_sub_inv hy_1
      have hd1 : HasDerivAt (fun z : ℝ ↦ 3⁻¹ * ((1 - z)⁻¹ ^ 2 + (1 - z)⁻¹ + 1))
          (3⁻¹ * (2 * (1 - y)⁻¹ * ((1 - y) ^ 2)⁻¹ + ((1 - y) ^ 2)⁻¹)) y :=
        hd_congr _ (((((hinv.pow 2).add hinv).add_const 1).const_mul 3⁻¹).congr_deriv
          (by ring)) fun _ ↦ rfl
      have hymem : y ∈ Icc (0 : ℝ) (1 / 2) := ⟨hy1.1.le, hy1.2.le⟩
      rw [hev.deriv_eq, hd1.deriv, hev.self_of_nhds, logisticVec_apply]
      simp only [logisticGreenSection_apply, hymem, ↓reduceIte]; field_simp; ring
    · have hev : u =ᶠ[𝓝 y] fun z ↦ (7 / 3 : ℝ) * (z⁻¹ - 1) := by
        filter_upwards [isOpen_Ioo.mem_nhds hy2] with z hz
        have hz0 : z ≠ 0 := ((by norm_num : (0 : ℝ) < 1 / 2).trans hz.1).ne'
        rw [hu_closed z ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hz.1, hz.2⟩, min_eq_left hz.1.le]
        field_simp; ring
      have hy0 : y ≠ 0 := ((by norm_num : (0 : ℝ) < 1 / 2).trans hy2.1).ne'
      have hd2 : HasDerivAt (fun z : ℝ ↦ (7 / 3 : ℝ) * (z⁻¹ - 1)) ((7 / 3 : ℝ) * (-(y ^ 2)⁻¹)) y :=
        hd_congr _ ((((hasDerivAt_inv hy0).sub_const 1).const_mul (7 / 3 : ℝ)).congr_deriv
          (by ring)) fun _ ↦ rfl
      have hynmem : y ∉ Icc (0 : ℝ) (1 / 2) := fun hm ↦ not_le.mpr hy2.1 hm.2
      rw [hev.deriv_eq, hd2.deriv, hev.self_of_nhds, logisticVec_apply]
      simp only [logisticGreenSection_apply, hynmem, ↓reduceIte]; field_simp; ring
  let U_cont : ℝ → ℝ := fun y ↦ (1 - y) * (3 - 3 * min (1 / 2) y + min (1 / 2) y ^ 2) /
    (6 * max (1 / 2) y * (1 - min (1 / 2) y) ^ 3)
  have hU_cont : Continuous U_cont := Continuous.div (by fun_prop) (by fun_prop) fun z ↦ by
    have hM : (0 : ℝ) < max (1 / 2) z := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hm : (0 : ℝ) < 1 - min (1 / 2) z := by linarith [min_le_left (1 / 2 : ℝ) z]
    positivity
  have hae_uv : (fun y ↦ U_cont y * v y) =ᵐ[volume.restrict (uIoc 0 1)] fun y ↦ u y * v y := by
    rw [uIoc_of_le zero_le_one]
    change ∀ᵐ y ∂(volume.restrict (Ioc (0 : ℝ) 1)), U_cont y * v y = u y * v y
    refine ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun y hy ↦ ?_))
    congr 1; dsimp only [U_cont]; rw [hu_closed y hy]
    have hy0 : y ≠ 0 := hy.1.ne'; have hy1 : 1 - y ≠ 0 := (sub_pos.mpr hy.2).ne'
    rcases le_total y (1 / 2) with h | h
    · rw [min_eq_right h, max_eq_left h]; field_simp; ring
    · rw [min_eq_left h, max_eq_right h]; field_simp; ring
  have huv_pos : 0 < ∫ y in (0 : ℝ)..1, u y * v y := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (((hU_cont.mul hv_sm.continuous).intervalIntegrable 0 1).congr_ae hae_uv)
      (fun y hy ↦ ?_) zero_lt_one
    rw [hu_closed y hy]
    have hy0 : 0 < y := hy.1; have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
    have hm0 : 0 < min (1 / 2) y := lt_min (by norm_num : (0 : ℝ) < 1 / 2) hy0
    have hm1 : 0 < 1 - min (1 / 2) y := sub_pos.mpr ((min_le_left _ _).trans_lt (by norm_num))
    exact mul_pos (mul_pos (div_pos hy1 (by positivity))
      (sub_pos.mpr (one_lt_pow₀ ((one_lt_inv₀ hm1).mpr (by linarith)) (by norm_num)))) hy1
  refine ⟨closure_Ioo zero_ne_one, by simp, by simp; norm_num, hk1, hk2,
    by rw [hk1, hk2]; norm_num, by rw [hk1, hkasym]; norm_num, hkg,
    by rw [hk1, hkg]; norm_num, hv_rep, hu_pde, huv_pos, ?_⟩
  rw [hv_rep]; linarith
end LogisticUnificationCounterexample
end Papers.arxiv_2603_06872
