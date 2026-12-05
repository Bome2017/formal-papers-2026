/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "RG Limit Cycles
   in BKT Flows $\equiv$ Periodic Real-Time Dynamics in the Current-Current Perturbed $SU(2)_1$
   WZW Model", arXiv:2609.34248 (v1), https://arxiv.org/abs/2609.34248. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34248.Defs
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# One-Loop BKT Flow, Regime Classification, Cyclic Periods, and Functional Equation

Formalizes the one-loop Berezinskii-Kosterlitz-Thouless (BKT) renormalization-group flow
analysis from Section 1 (`RGcycle.tex`, `arXiv:2609.34248v1`) and the continuous affine
characterization needed for the difference-form Yang-Baxter constraint in Section 3.2, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Conservation of the RG invariant: `rgInvariant_hasDerivAt_of_isBKTFlow`,
  `rgInvariant_const_of_isBKTFlow`, `rgInvariant_const_on_Ioo`.
* Monotonicity and fixed points: `bktBetaParallel_nonpos`, `bktBetaParallel_neg_iff`,
  `gPar_antitone_of_isBKTFlow`, `gPar_strictAnti_of_isBKTFlow`, `bktFixedPoint_iff`.
* Phase-portrait trajectories (matching `kt.pdf`): `afPar`, `afPerp`, `afTrajectory`,
  `wcPar`, `wcPerp`, `wcTrajectory`, `sepPar`, `sepPerp`, `separatrixTrajectory`, together
  with ODE satisfaction, `rgInvariant` evaluation, regime bounds, and UV/IR limits.
* Cyclic crossover regime: `oneLoopCyclicTan`, `oneLoopCyclicSec`, `oneLoopCyclicCot`,
  `oneLoopCyclicCsc`, ODE satisfaction, `rgInvariant = -(h^2 / 16)`, `oneLoopCyclicTan_periodic`,
  and least positive period `oneLoopPeriod_minimal`.
* Cauchy shifted-difference lemma: `continuous_affine_of_diff_indep_module`,
  `continuous_affine_of_diff_indep`, `continuous_affine_of_diff_indep_complex`.

## Source correspondence

* , : `rgInvariant_hasDerivAt_of_isBKTFlow`,
  `rgInvariant_const_of_isBKTFlow`, `gPar_antitone_of_isBKTFlow`, `bktFixedPoint_iff`.
* Fig.  (`kt.pdf`, included as `KT.pdf` at `RGcycle.tex:117`):
  `afTrajectory_isBKTFlowOn`, `afPar_tendsto_atTop`, `wcTrajectory_isBKTFlowOn`,
  `wcPar_tendsto_atBot`, `separatrixTrajectory_isBKTFlowOn`.
* , , , :
  `oneLoopCyclicTan`, `oneLoopCyclicSec`, `oneLoopCyclicCot`, `oneLoopCyclicCsc`,
  `oneLoopCyclicTan_isBKTFlowOn`, `oneLoopCyclicTan_periodic`, `oneLoopPeriod_minimal`.
* : `continuous_affine_of_diff_indep`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_34248

/-! ### 1. Conservation of the RG invariant $Q = g_\parallel^2 - g_\perp^2$ -/

/-- Along any differentiable BKT RG trajectory on `s`, the RG invariant $Q = g_\parallel^2 -
g_\perp^2$ has zero derivative at every `ℓ ∈ s`. -/
theorem rgInvariant_hasDerivAt_of_isBKTFlow {s : Set ℝ} {gPar gPerp : ℝ → ℝ}
    (h : IsBKTFlowOn s gPar gPerp) {ℓ : ℝ} (hℓ : ℓ ∈ s) :
    HasDerivAt (fun x ↦ rgInvariant (gPar x) (gPerp x)) 0 ℓ := by
  obtain ⟨hpar, hperp⟩ := h ℓ hℓ
  rw [bktBetaParallel_apply] at hpar
  rw [bktBetaPerp_apply] at hperp
  have hd := ((hpar.mul hpar).sub (hperp.mul hperp)).congr_deriv (show _ = (0 : ℝ) by ring)
  exact hd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [rgInvariant_apply, sq])

/-- On any open preconnected set `s` (in particular any open interval), `rgInvariant` is
constant along every BKT flow trajectory. -/
theorem rgInvariant_const_of_isBKTFlow {s : Set ℝ} (hs : IsOpen s) (hsc : IsPreconnected s)
    {gPar gPerp : ℝ → ℝ} (h : IsBKTFlowOn s gPar gPerp) {ℓ₁ ℓ₂ : ℝ} (h₁ : ℓ₁ ∈ s)
    (h₂ : ℓ₂ ∈ s) :
    rgInvariant (gPar ℓ₁) (gPerp ℓ₁) = rgInvariant (gPar ℓ₂) (gPerp ℓ₂) := by
  let Q : ℝ → ℝ := fun ℓ ↦ rgInvariant (gPar ℓ) (gPerp ℓ)
  have hdiff : DifferentiableOn ℝ Q s := fun ℓ hℓ ↦
    (rgInvariant_hasDerivAt_of_isBKTFlow h hℓ).differentiableAt.differentiableWithinAt
  have hderiv : s.EqOn (deriv Q) 0 := fun ℓ hℓ ↦
    (rgInvariant_hasDerivAt_of_isBKTFlow h hℓ).deriv
  exact hs.is_const_of_deriv_eq_zero hsc hdiff hderiv h₁ h₂

/-- Specialization of `rgInvariant_const_of_isBKTFlow` to an open interval `Set.Ioo a b`. -/
theorem rgInvariant_const_on_Ioo {a b : ℝ} {gPar gPerp : ℝ → ℝ}
    (h : IsBKTFlowOn (Set.Ioo a b) gPar gPerp) {ℓ₁ ℓ₂ : ℝ} (h₁ : ℓ₁ ∈ Set.Ioo a b)
    (h₂ : ℓ₂ ∈ Set.Ioo a b) :
    rgInvariant (gPar ℓ₁) (gPerp ℓ₁) = rgInvariant (gPar ℓ₂) (gPerp ℓ₂) :=
  rgInvariant_const_of_isBKTFlow isOpen_Ioo isPreconnected_Ioo h h₁ h₂

/-! ### 2. Global monotonicity, symmetries, and fixed points -/

/-- The longitudinal beta function $\beta_\parallel = -4 g_\perp^2$ is everywhere
nonpositive. -/
theorem bktBetaParallel_nonpos (gPar gPerp : ℝ) : bktBetaParallel gPar gPerp ≤ 0 := by
  rw [bktBetaParallel_apply]
  nlinarith [sq_nonneg gPerp]

/-- The longitudinal beta function $\beta_\parallel$ is strictly negative if and only if
$g_\perp \neq 0$. -/
theorem bktBetaParallel_neg_iff {gPar gPerp : ℝ} :
    bktBetaParallel gPar gPerp < 0 ↔ gPerp ≠ 0 := by
  rw [bktBetaParallel_apply]
  constructor
  · intro h h0
    subst h0
    norm_num at h
  · intro hne
    linarith [sq_pos_of_ne_zero hne]

/-- Stationary points of the one-loop BKT flow are precisely the points on the $g_\perp = 0$
axis. -/
theorem bktFixedPoint_iff (gPar gPerp : ℝ) :
    (bktBetaParallel gPar gPerp = 0 ∧ bktBetaPerp gPar gPerp = 0) ↔ gPerp = 0 := by
  simp only [bktBetaParallel_apply, bktBetaPerp_apply]
  constructor
  · rintro ⟨hpar, -⟩
    exact sq_eq_zero_iff.mp (by linarith)
  · intro h0
    subst h0
    norm_num

/-- On any convex set `s`, $g_\parallel$ is antitone (non-increasing) along a BKT flow. -/
theorem gPar_antitoneOn_of_isBKTFlow {s : Set ℝ} (hs : Convex ℝ s) {gPar gPerp : ℝ → ℝ}
    (h : IsBKTFlowOn s gPar gPerp) :
    AntitoneOn gPar s := by
  refine antitoneOn_of_deriv_nonpos hs ?_ ?_ ?_
  · exact fun x hx ↦ (h x hx).1.continuousAt.continuousWithinAt
  · exact fun x hx ↦ (h x (interior_subset hx)).1.differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(h x (interior_subset hx)).1.deriv]
    exact bktBetaParallel_nonpos (gPar x) (gPerp x)

/-- Along any BKT flow on `Set.Ioo a b`, $g_\parallel$ is non-increasing. -/
theorem gPar_antitone_of_isBKTFlow {a b : ℝ} {gPar gPerp : ℝ → ℝ}
    (h : IsBKTFlowOn (Set.Ioo a b) gPar gPerp) :
    AntitoneOn gPar (Set.Ioo a b) :=
  gPar_antitoneOn_of_isBKTFlow (convex_Ioo a b) h

/-- On any convex set `s`, if $g_\perp \neq 0$ on `interior s`, then $g_\parallel$ is
strictly decreasing on `s`. -/
theorem gPar_strictAntiOn_of_isBKTFlow {s : Set ℝ} (hs : Convex ℝ s) {gPar gPerp : ℝ → ℝ}
    (h : IsBKTFlowOn s gPar gPerp) (hnz : ∀ ℓ ∈ interior s, gPerp ℓ ≠ 0) :
    StrictAntiOn gPar s := by
  refine strictAntiOn_of_deriv_neg hs ?_ ?_
  · exact fun x hx ↦ (h x hx).1.continuousAt.continuousWithinAt
  · intro x hx
    rw [(h x (interior_subset hx)).1.deriv]
    exact bktBetaParallel_neg_iff.mpr (hnz x hx)

/-- Along any BKT flow on `Set.Ioo a b` with $g_\perp \neq 0$ throughout `Set.Ioo a b`,
$g_\parallel$ is strictly decreasing. -/
theorem gPar_strictAnti_of_isBKTFlow {a b : ℝ} {gPar gPerp : ℝ → ℝ}
    (h : IsBKTFlowOn (Set.Ioo a b) gPar gPerp) (hnz : ∀ ℓ ∈ Set.Ioo a b, gPerp ℓ ≠ 0) :
    StrictAntiOn gPar (Set.Ioo a b) :=
  gPar_strictAntiOn_of_isBKTFlow (convex_Ioo a b) h (by simpa [interior_Ioo] using hnz)

/-- Sign reflection symmetry $g_\perp \mapsto -g_\perp$ preserves BKT flow solutions. -/
theorem IsBKTFlowOn.neg_perp {s : Set ℝ} {gPar gPerp : ℝ → ℝ}
    (h : IsBKTFlowOn s gPar gPerp) :
    IsBKTFlowOn s gPar (fun ℓ ↦ -gPerp ℓ) := by
  intro ℓ hℓ
  obtain ⟨hpar, hperp⟩ := h ℓ hℓ
  simp only [bktBetaParallel_apply, bktBetaPerp_apply] at hpar hperp ⊢
  exact ⟨by simpa using hpar, by convert hperp.neg using 1; ring⟩

/-! ### 3. Explicit phase-portrait trajectories: AF, WC, and separatrices -/

/-- Longitudinal coupling in the AF regime ($Q = c^2 > 0$, $g_\parallel > 0$, $\ell > \ell_0$):
$g_\parallel(\ell) = c \coth(4c(\ell - \ell_0))$. -/
@[expose] noncomputable def afPar (c ℓ₀ ℓ : ℝ) : ℝ :=
  c * Real.cosh (4 * c * (ℓ - ℓ₀)) / Real.sinh (4 * c * (ℓ - ℓ₀))

theorem afPar_def (c ℓ₀ ℓ : ℝ) :
    afPar c ℓ₀ ℓ = c * Real.cosh (4 * c * (ℓ - ℓ₀)) / Real.sinh (4 * c * (ℓ - ℓ₀)) := rfl

@[simp, grind =]
theorem afPar_apply (c ℓ₀ ℓ : ℝ) :
    afPar c ℓ₀ ℓ = c * Real.cosh (4 * c * (ℓ - ℓ₀)) / Real.sinh (4 * c * (ℓ - ℓ₀)) := rfl

/-- Transverse coupling in the AF regime: $g_\perp(\ell) = c / \sinh(4c(\ell - \ell_0))$. -/
@[expose] noncomputable def afPerp (c ℓ₀ ℓ : ℝ) : ℝ :=
  c / Real.sinh (4 * c * (ℓ - ℓ₀))

theorem afPerp_def (c ℓ₀ ℓ : ℝ) :
    afPerp c ℓ₀ ℓ = c / Real.sinh (4 * c * (ℓ - ℓ₀)) := rfl

@[simp, grind =]
theorem afPerp_apply (c ℓ₀ ℓ : ℝ) :
    afPerp c ℓ₀ ℓ = c / Real.sinh (4 * c * (ℓ - ℓ₀)) := rfl

/-- Explicit BKT trajectory $(g_\parallel, g_\perp)$ in the asymptotic-freedom (AF) regime. -/
@[expose] noncomputable def afTrajectory (c ℓ₀ ℓ : ℝ) : ℝ × ℝ :=
  (afPar c ℓ₀ ℓ, afPerp c ℓ₀ ℓ)

theorem afTrajectory_def (c ℓ₀ ℓ : ℝ) :
    afTrajectory c ℓ₀ ℓ = (afPar c ℓ₀ ℓ, afPerp c ℓ₀ ℓ) := rfl

@[simp, grind =]
theorem afTrajectory_apply (c ℓ₀ ℓ : ℝ) :
    afTrajectory c ℓ₀ ℓ = (afPar c ℓ₀ ℓ, afPerp c ℓ₀ ℓ) := rfl

/-- Relation `afPar c ℓ₀ ℓ = c / Real.tanh (4 * c * (ℓ - ℓ₀))`. -/
theorem afPar_eq_div_tanh (c ℓ₀ ℓ : ℝ) :
    afPar c ℓ₀ ℓ = c / Real.tanh (4 * c * (ℓ - ℓ₀)) := by
  rw [afPar_apply, Real.tanh_eq_sinh_div_cosh, div_div_eq_mul_div]

private lemma tendsto_sinh_atTop :
    Filter.Tendsto Real.sinh Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun M ↦ ?_
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp Real.tendsto_exp_atTop (2 * max M 0 + 1)
  refine ⟨max N 0, fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := le_trans (le_max_right N 0) hx
  have hxp : 2 * max M 0 + 1 ≤ Real.exp x := hN x (le_trans (le_max_left N 0) hx)
  have hxn : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx0)
  rw [Real.sinh_eq]
  linarith [le_max_left M 0]

private lemma tendsto_lin_atTop {a b : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun ℓ : ℝ ↦ a * (ℓ - b)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨M / a + b, fun ℓ hℓ ↦ ?_⟩
  have h1 : M / a ≤ ℓ - b := by linarith
  calc
    M = a * (M / a) := by field_simp
    _ ≤ a * (ℓ - b) := mul_le_mul_of_nonneg_left h1 ha.le

private lemma tendsto_negLin_atBot {a b : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun ℓ : ℝ ↦ a * (b - ℓ)) Filter.atBot Filter.atTop := by
  refine Filter.tendsto_atTop.mpr fun M ↦ Filter.eventually_atBot.mpr ⟨b - M / a, fun ℓ hℓ ↦ ?_⟩
  have h1 : M / a ≤ b - ℓ := by linarith
  calc
    M = a * (M / a) := by field_simp
    _ ≤ a * (b - ℓ) := mul_le_mul_of_nonneg_left h1 ha.le

/-- For `c > 0`, the AF trajectory solves the one-loop BKT flow on `{ℓ | ℓ > ℓ₀}`. -/
theorem afTrajectory_isBKTFlowOn {c : ℝ} (hc : 0 < c) (ℓ₀ : ℝ) :
    IsBKTFlowOn {ℓ : ℝ | ℓ > ℓ₀} (afPar c ℓ₀) (afPerp c ℓ₀) := by
  intro ℓ hℓ
  have hpos : 0 < 4 * c * (ℓ - ℓ₀) := mul_pos (mul_pos four_pos hc) (sub_pos.mpr hℓ)
  have hsinh : Real.sinh (4 * c * (ℓ - ℓ₀)) ≠ 0 := (Real.sinh_pos_iff.mpr hpos).ne'
  have hu : HasDerivAt (fun x ↦ 4 * c * (x - ℓ₀)) (4 * c) ℓ := by
    simpa using ((hasDerivAt_id ℓ).sub_const ℓ₀).const_mul (4 * c)
  have hnum : HasDerivAt (fun x ↦ c * Real.cosh (4 * c * (x - ℓ₀)))
      (c * (Real.sinh (4 * c * (ℓ - ℓ₀)) * (4 * c))) ℓ :=
    ((Real.hasDerivAt_cosh _).comp ℓ hu).const_mul c
  have hden : HasDerivAt (fun x ↦ Real.sinh (4 * c * (x - ℓ₀)))
      (Real.cosh (4 * c * (ℓ - ℓ₀)) * (4 * c)) ℓ :=
    (Real.hasDerivAt_sinh _).comp ℓ hu
  have hcs := Real.cosh_sq_sub_sinh_sq (4 * c * (ℓ - ℓ₀))
  refine ⟨?_, ?_⟩
  · have hd := hnum.div hden hsinh
    rw [bktBetaParallel_apply, afPerp_apply]
    refine hd.congr_deriv ?_
    set C := Real.cosh (4 * c * (ℓ - ℓ₀))
    set S := Real.sinh (4 * c * (ℓ - ℓ₀))
    have hC2 : C ^ 2 = S ^ 2 + 1 := by linarith
    field_simp [hsinh]
    rw [hC2]
    ring
  · have hd := (hasDerivAt_const ℓ c).div hden hsinh
    rw [bktBetaPerp_apply, afPar_apply, afPerp_apply]
    refine hd.congr_deriv ?_
    field_simp [hsinh]
    ring

/-- The AF trajectory has constant RG invariant $Q = c^2$. -/
theorem afTrajectory_rgInvariant {c : ℝ} (hc : c ≠ 0) {ℓ₀ ℓ : ℝ} (hℓ : ℓ ≠ ℓ₀) :
    rgInvariant (afPar c ℓ₀ ℓ) (afPerp c ℓ₀ ℓ) = c ^ 2 := by
  have hu : 4 * c * (ℓ - ℓ₀) ≠ 0 := mul_ne_zero (mul_ne_zero four_ne_zero hc) (sub_ne_zero.mpr hℓ)
  have hsinh : Real.sinh (4 * c * (ℓ - ℓ₀)) ≠ 0 := Real.sinh_ne_zero.mpr hu
  have hcs := Real.cosh_sq_sub_sinh_sq (4 * c * (ℓ - ℓ₀))
  rw [rgInvariant_apply, afPar_apply, afPerp_apply]
  set C := Real.cosh (4 * c * (ℓ - ℓ₀))
  set S := Real.sinh (4 * c * (ℓ - ℓ₀))
  have hC2 : C ^ 2 = S ^ 2 + 1 := by linarith
  field_simp [hsinh]
  rw [hC2]
  ring

/-- For `c > 0` and `ℓ > ℓ₀`, the AF trajectory lies in the AF sector $|g_\perp| < g_\parallel$
with $g_\parallel > 0$ and $g_\perp > 0$. -/
theorem afTrajectory_regime {c ℓ₀ ℓ : ℝ} (hc : 0 < c) (hℓ : ℓ₀ < ℓ) :
    |afPerp c ℓ₀ ℓ| < afPar c ℓ₀ ℓ ∧ 0 < afPerp c ℓ₀ ℓ := by
  have hu : 0 < 4 * c * (ℓ - ℓ₀) := mul_pos (mul_pos four_pos hc) (sub_pos.mpr hℓ)
  have hsinh : 0 < Real.sinh (4 * c * (ℓ - ℓ₀)) := Real.sinh_pos_iff.mpr hu
  have hperp_pos : 0 < afPerp c ℓ₀ ℓ := by rw [afPerp_apply]; exact div_pos hc hsinh
  have hcs := Real.cosh_sq_sub_sinh_sq (4 * c * (ℓ - ℓ₀))
  have hcosh_gt : 1 < Real.cosh (4 * c * (ℓ - ℓ₀)) := by
    have hsq : 1 < Real.cosh (4 * c * (ℓ - ℓ₀)) ^ 2 := by
      nlinarith [sq_pos_of_pos hsinh]
    nlinarith [Real.cosh_pos (4 * c * (ℓ - ℓ₀))]
  refine ⟨?_, hperp_pos⟩
  rw [abs_of_pos hperp_pos, afPar_apply, afPerp_apply]
  exact div_lt_div_of_pos_right (lt_mul_of_one_lt_right hc hcosh_gt) hsinh

/-- UV limit ($\ell \to +\infty$) of the AF longitudinal coupling: $g_\parallel(\ell) \to c$. -/
theorem afPar_tendsto_atTop {c : ℝ} (hc : 0 < c) (ℓ₀ : ℝ) :
    Filter.Tendsto (afPar c ℓ₀) Filter.atTop (nhds c) := by
  have htanh := Real.tendsto_tanh_atTop.comp (tendsto_lin_atTop (a := 4 * c) (b := ℓ₀)
    (by positivity))
  have hdiv := (tendsto_const_nhds (x := c)).div htanh one_ne_zero
  rw [div_one] at hdiv
  exact hdiv.congr fun ℓ ↦ by
    change c / Real.tanh (4 * c * (ℓ - ℓ₀)) = afPar c ℓ₀ ℓ
    exact (afPar_eq_div_tanh c ℓ₀ ℓ).symm

/-- UV limit ($\ell \to +\infty$) of the AF transverse coupling: $g_\perp(\ell) \to 0$. -/
theorem afPerp_tendsto_atTop {c : ℝ} (hc : 0 < c) (ℓ₀ : ℝ) :
    Filter.Tendsto (afPerp c ℓ₀) Filter.atTop (nhds 0) := by
  have hsinh := tendsto_sinh_atTop.comp (tendsto_lin_atTop (a := 4 * c) (b := ℓ₀) (by positivity))
  exact (tendsto_const_nhds.div_atTop hsinh).congr fun ℓ ↦ (afPerp_apply c ℓ₀ ℓ).symm

/-- Longitudinal coupling in the WC regime ($Q = c^2 > 0$, $g_\parallel < 0$, $\ell < \ell_0$):
$g_\parallel(\ell) = -c \cosh(4c(\ell_0 - \ell)) / \sinh(4c(\ell_0 - \ell))$. -/
@[expose] noncomputable def wcPar (c ℓ₀ ℓ : ℝ) : ℝ :=
  -c * Real.cosh (4 * c * (ℓ₀ - ℓ)) / Real.sinh (4 * c * (ℓ₀ - ℓ))

theorem wcPar_def (c ℓ₀ ℓ : ℝ) :
    wcPar c ℓ₀ ℓ = -c * Real.cosh (4 * c * (ℓ₀ - ℓ)) / Real.sinh (4 * c * (ℓ₀ - ℓ)) := rfl

@[simp, grind =]
theorem wcPar_apply (c ℓ₀ ℓ : ℝ) :
    wcPar c ℓ₀ ℓ = -c * Real.cosh (4 * c * (ℓ₀ - ℓ)) / Real.sinh (4 * c * (ℓ₀ - ℓ)) := rfl

/-- Transverse coupling in the WC regime: $g_\perp(\ell) = c / \sinh(4c(\ell_0 - \ell))$. -/
@[expose] noncomputable def wcPerp (c ℓ₀ ℓ : ℝ) : ℝ :=
  c / Real.sinh (4 * c * (ℓ₀ - ℓ))

theorem wcPerp_def (c ℓ₀ ℓ : ℝ) :
    wcPerp c ℓ₀ ℓ = c / Real.sinh (4 * c * (ℓ₀ - ℓ)) := rfl

@[simp, grind =]
theorem wcPerp_apply (c ℓ₀ ℓ : ℝ) :
    wcPerp c ℓ₀ ℓ = c / Real.sinh (4 * c * (ℓ₀ - ℓ)) := rfl

/-- Explicit BKT trajectory $(g_\parallel, g_\perp)$ in the weak-coupling (WC) regime. -/
@[expose] noncomputable def wcTrajectory (c ℓ₀ ℓ : ℝ) : ℝ × ℝ :=
  (wcPar c ℓ₀ ℓ, wcPerp c ℓ₀ ℓ)

theorem wcTrajectory_def (c ℓ₀ ℓ : ℝ) :
    wcTrajectory c ℓ₀ ℓ = (wcPar c ℓ₀ ℓ, wcPerp c ℓ₀ ℓ) := rfl

@[simp, grind =]
theorem wcTrajectory_apply (c ℓ₀ ℓ : ℝ) :
    wcTrajectory c ℓ₀ ℓ = (wcPar c ℓ₀ ℓ, wcPerp c ℓ₀ ℓ) := rfl

/-- Relation `wcPar c ℓ₀ ℓ = -c / Real.tanh (4 * c * (ℓ₀ - ℓ))`. -/
theorem wcPar_eq_neg_div_tanh (c ℓ₀ ℓ : ℝ) :
    wcPar c ℓ₀ ℓ = -c / Real.tanh (4 * c * (ℓ₀ - ℓ)) := by
  rw [wcPar_apply, Real.tanh_eq_sinh_div_cosh, div_div_eq_mul_div]

/-- For `c > 0`, the WC trajectory solves the one-loop BKT flow on `{ℓ | ℓ < ℓ₀}`. -/
theorem wcTrajectory_isBKTFlowOn {c : ℝ} (hc : 0 < c) (ℓ₀ : ℝ) :
    IsBKTFlowOn {ℓ : ℝ | ℓ < ℓ₀} (wcPar c ℓ₀) (wcPerp c ℓ₀) := by
  intro ℓ hℓ
  have hpos : 0 < 4 * c * (ℓ₀ - ℓ) := mul_pos (mul_pos four_pos hc) (sub_pos.mpr hℓ)
  have hsinh : Real.sinh (4 * c * (ℓ₀ - ℓ)) ≠ 0 := (Real.sinh_pos_iff.mpr hpos).ne'
  have hu : HasDerivAt (fun x ↦ 4 * c * (ℓ₀ - x)) (-4 * c) ℓ := by
    have hsub : HasDerivAt (fun x ↦ ℓ₀ + (-x)) (-1) ℓ := (hasDerivAt_id ℓ).neg.const_add ℓ₀
    have hsub' : HasDerivAt (fun x ↦ ℓ₀ - x) (-1) ℓ := by
      simpa only [sub_eq_add_neg] using hsub
    simpa [mul_neg] using hsub'.const_mul (4 * c)
  have hnum : HasDerivAt (fun x ↦ -c * Real.cosh (4 * c * (ℓ₀ - x)))
      (-c * (Real.sinh (4 * c * (ℓ₀ - ℓ)) * (-4 * c))) ℓ :=
    ((Real.hasDerivAt_cosh _).comp ℓ hu).const_mul (-c)
  have hden : HasDerivAt (fun x ↦ Real.sinh (4 * c * (ℓ₀ - x)))
      (Real.cosh (4 * c * (ℓ₀ - ℓ)) * (-4 * c)) ℓ :=
    (Real.hasDerivAt_sinh _).comp ℓ hu
  have hcs := Real.cosh_sq_sub_sinh_sq (4 * c * (ℓ₀ - ℓ))
  refine ⟨?_, ?_⟩
  · have hd := hnum.div hden hsinh
    rw [bktBetaParallel_apply, wcPerp_apply]
    refine hd.congr_deriv ?_
    set C := Real.cosh (4 * c * (ℓ₀ - ℓ))
    set S := Real.sinh (4 * c * (ℓ₀ - ℓ))
    have hC2 : C ^ 2 = S ^ 2 + 1 := by linarith
    field_simp [hsinh]
    rw [hC2]
    ring
  · have hd := (hasDerivAt_const ℓ c).div hden hsinh
    rw [bktBetaPerp_apply, wcPar_apply, wcPerp_apply]
    refine hd.congr_deriv ?_
    field_simp [hsinh]
    ring

/-- The WC trajectory has constant RG invariant $Q = c^2$. -/
theorem wcTrajectory_rgInvariant {c : ℝ} (hc : c ≠ 0) {ℓ₀ ℓ : ℝ} (hℓ : ℓ ≠ ℓ₀) :
    rgInvariant (wcPar c ℓ₀ ℓ) (wcPerp c ℓ₀ ℓ) = c ^ 2 := by
  have hu : 4 * c * (ℓ₀ - ℓ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero four_ne_zero hc) (sub_ne_zero.mpr hℓ.symm)
  have hsinh : Real.sinh (4 * c * (ℓ₀ - ℓ)) ≠ 0 := Real.sinh_ne_zero.mpr hu
  have hcs := Real.cosh_sq_sub_sinh_sq (4 * c * (ℓ₀ - ℓ))
  rw [rgInvariant_apply, wcPar_apply, wcPerp_apply]
  set C := Real.cosh (4 * c * (ℓ₀ - ℓ))
  set S := Real.sinh (4 * c * (ℓ₀ - ℓ))
  have hC2 : C ^ 2 = S ^ 2 + 1 := by linarith
  field_simp [hsinh]
  rw [hC2]
  ring

/-- For `c > 0` and `ℓ < ℓ₀`, the WC trajectory lies in the WC sector $g_\parallel < -|g_\perp|$
with $g_\parallel < 0$ and $g_\perp > 0$. -/
theorem wcTrajectory_regime {c ℓ₀ ℓ : ℝ} (hc : 0 < c) (hℓ : ℓ < ℓ₀) :
    wcPar c ℓ₀ ℓ < -|wcPerp c ℓ₀ ℓ| ∧ 0 < wcPerp c ℓ₀ ℓ := by
  have haf := afTrajectory_regime hc (show -ℓ₀ < -ℓ by linarith)
  have hpar_eq : wcPar c ℓ₀ ℓ = -afPar c (-ℓ₀) (-ℓ) := by
    rw [wcPar_apply, afPar_apply, show 4 * c * (ℓ₀ - ℓ) = 4 * c * (-ℓ - -ℓ₀) by ring]
    ring
  have hperp_eq : wcPerp c ℓ₀ ℓ = afPerp c (-ℓ₀) (-ℓ) := by
    rw [wcPerp_apply, afPerp_apply, show 4 * c * (ℓ₀ - ℓ) = 4 * c * (-ℓ - -ℓ₀) by ring]
  rw [hpar_eq, hperp_eq]
  exact ⟨by linarith [haf.1], haf.2⟩

/-- IR limit ($\ell \to -\infty$) of the WC longitudinal coupling: $g_\parallel(\ell) \to -c$. -/
theorem wcPar_tendsto_atBot {c : ℝ} (hc : 0 < c) (ℓ₀ : ℝ) :
    Filter.Tendsto (wcPar c ℓ₀) Filter.atBot (nhds (-c)) := by
  have htanh := Real.tendsto_tanh_atTop.comp (tendsto_negLin_atBot (a := 4 * c) (b := ℓ₀)
    (by positivity))
  have hdiv := (tendsto_const_nhds (x := -c)).div htanh one_ne_zero
  rw [div_one] at hdiv
  exact hdiv.congr fun ℓ ↦ by
    change -c / Real.tanh (4 * c * (ℓ₀ - ℓ)) = wcPar c ℓ₀ ℓ
    exact (wcPar_eq_neg_div_tanh c ℓ₀ ℓ).symm

/-- IR limit ($\ell \to -\infty$) of the WC transverse coupling: $g_\perp(\ell) \to 0$. -/
theorem wcPerp_tendsto_atBot {c : ℝ} (hc : 0 < c) (ℓ₀ : ℝ) :
    Filter.Tendsto (wcPerp c ℓ₀) Filter.atBot (nhds 0) := by
  have hsinh := tendsto_sinh_atTop.comp (tendsto_negLin_atBot (a := 4 * c) (b := ℓ₀)
    (by positivity))
  exact (tendsto_const_nhds.div_atTop hsinh).congr fun ℓ ↦ (wcPerp_apply c ℓ₀ ℓ).symm

/-- Longitudinal coupling along a separatrix ($Q = 0$):
$g_\parallel(\ell) = 1 / (4(\ell - \ell_0))$. -/
@[expose] noncomputable def sepPar (ℓ₀ ℓ : ℝ) : ℝ :=
  1 / (4 * (ℓ - ℓ₀))

theorem sepPar_def (ℓ₀ ℓ : ℝ) : sepPar ℓ₀ ℓ = 1 / (4 * (ℓ - ℓ₀)) := rfl

@[simp, grind =]
theorem sepPar_apply (ℓ₀ ℓ : ℝ) : sepPar ℓ₀ ℓ = 1 / (4 * (ℓ - ℓ₀)) := rfl

/-- Transverse coupling along a separatrix: $g_\perp(\ell) = \varepsilon / (4(\ell - \ell_0))$
for $\varepsilon \in \{1, -1\}$. -/
@[expose] noncomputable def sepPerp (ε ℓ₀ ℓ : ℝ) : ℝ :=
  ε / (4 * (ℓ - ℓ₀))

theorem sepPerp_def (ε ℓ₀ ℓ : ℝ) : sepPerp ε ℓ₀ ℓ = ε / (4 * (ℓ - ℓ₀)) := rfl

@[simp, grind =]
theorem sepPerp_apply (ε ℓ₀ ℓ : ℝ) : sepPerp ε ℓ₀ ℓ = ε / (4 * (ℓ - ℓ₀)) := rfl

/-- Separatrix trajectory $(g_\parallel, g_\perp)$ along $g_\perp = \varepsilon g_\parallel$
for $\varepsilon \in \{1, -1\}$. -/
@[expose] noncomputable def separatrixTrajectory (ε ℓ₀ ℓ : ℝ) : ℝ × ℝ :=
  (sepPar ℓ₀ ℓ, sepPerp ε ℓ₀ ℓ)

theorem separatrixTrajectory_def (ε ℓ₀ ℓ : ℝ) :
    separatrixTrajectory ε ℓ₀ ℓ = (sepPar ℓ₀ ℓ, sepPerp ε ℓ₀ ℓ) := rfl

@[simp, grind =]
theorem separatrixTrajectory_apply (ε ℓ₀ ℓ : ℝ) :
    separatrixTrajectory ε ℓ₀ ℓ = (sepPar ℓ₀ ℓ, sepPerp ε ℓ₀ ℓ) := rfl

/-- For $\varepsilon \in \{1, -1\}$, the separatrix trajectory solves the BKT flow on
`{ℓ | ℓ ≠ ℓ₀}`. -/
theorem separatrixTrajectory_isBKTFlowOn {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (ℓ₀ : ℝ) :
    IsBKTFlowOn {ℓ : ℝ | ℓ ≠ ℓ₀} (sepPar ℓ₀) (sepPerp ε ℓ₀) := by
  intro ℓ hℓ
  have hne : 4 * (ℓ - ℓ₀) ≠ 0 := mul_ne_zero four_ne_zero (sub_ne_zero.mpr hℓ)
  have hu : HasDerivAt (fun x ↦ 4 * (x - ℓ₀)) 4 ℓ := by
    simpa using ((hasDerivAt_id ℓ).sub_const ℓ₀).const_mul 4
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨?_, ?_⟩
  · have hd := (hasDerivAt_const ℓ 1).div hu hne
    rw [bktBetaParallel_apply, sepPerp_apply]
    refine hd.congr_deriv ?_
    field_simp [hne]
    rw [hε2]
    ring
  · have hd := (hasDerivAt_const ℓ ε).div hu hne
    rw [bktBetaPerp_apply, sepPar_apply, sepPerp_apply]
    refine hd.congr_deriv ?_
    field_simp [hne]
    ring

/-- The separatrix trajectory satisfies $Q = g_\parallel^2 - g_\perp^2 = 0$. -/
theorem separatrixTrajectory_rgInvariant {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {ℓ₀ ℓ : ℝ} :
    rgInvariant (sepPar ℓ₀ ℓ) (sepPerp ε ℓ₀ ℓ) = 0 := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [rgInvariant_apply, sepPar_apply, sepPerp_apply, div_pow, div_pow, ← sub_div]
  have hnum : (1 : ℝ) ^ 2 - ε ^ 2 = 0 := by linarith
  rw [hnum, zero_div]

/-- Along the separatrix $\varepsilon \in \{1, -1\}$, $|g_\perp(\ell)| = |g_\parallel(\ell)|$. -/
theorem separatrixTrajectory_abs_eq {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (ℓ₀ ℓ : ℝ) :
    |sepPerp ε ℓ₀ ℓ| = |sepPar ℓ₀ ℓ| := by
  rw [sepPerp_apply, sepPar_apply, abs_div, abs_div]
  rcases hε with rfl | rfl <;> simp

/-! ### 4. Cyclic C regime ($Q = -h^2 / 16 < 0$) and minimal one-loop period -/

/-- Tangent branch of the one-loop cyclic longitudinal coupling:
$g_\parallel(\ell) = -\frac{h}{4} \tan[h(\ell - \ell_0)]$. -/
@[expose] noncomputable def oneLoopCyclicTan (h ℓ₀ ℓ : ℝ) : ℝ :=
  -(h / 4) * Real.tan (h * (ℓ - ℓ₀))

theorem oneLoopCyclicTan_def (h ℓ₀ ℓ : ℝ) :
    oneLoopCyclicTan h ℓ₀ ℓ = -(h / 4) * Real.tan (h * (ℓ - ℓ₀)) := rfl

@[simp, grind =]
theorem oneLoopCyclicTan_apply (h ℓ₀ ℓ : ℝ) :
    oneLoopCyclicTan h ℓ₀ ℓ = -(h / 4) * Real.tan (h * (ℓ - ℓ₀)) := rfl

/-- Secant branch of the one-loop cyclic transverse coupling:
$g_\perp(\ell) = \frac{h}{4} \sec[h(\ell - \ell_0)]$. -/
@[expose] noncomputable def oneLoopCyclicSec (h ℓ₀ ℓ : ℝ) : ℝ :=
  (h / 4) / Real.cos (h * (ℓ - ℓ₀))

theorem oneLoopCyclicSec_def (h ℓ₀ ℓ : ℝ) :
    oneLoopCyclicSec h ℓ₀ ℓ = (h / 4) / Real.cos (h * (ℓ - ℓ₀)) := rfl

@[simp, grind =]
theorem oneLoopCyclicSec_apply (h ℓ₀ ℓ : ℝ) :
    oneLoopCyclicSec h ℓ₀ ℓ = (h / 4) / Real.cos (h * (ℓ - ℓ₀)) := rfl

/-- Cotangent branch of the one-loop cyclic longitudinal coupling:
$g_\parallel(\ell) = \frac{h}{4} \cot[h(\ell - \ell_0)]$. -/
@[expose] noncomputable def oneLoopCyclicCot (h ℓ₀ ℓ : ℝ) : ℝ :=
  (h / 4) * (Real.cos (h * (ℓ - ℓ₀)) / Real.sin (h * (ℓ - ℓ₀)))

theorem oneLoopCyclicCot_def (h ℓ₀ ℓ : ℝ) :
    oneLoopCyclicCot h ℓ₀ ℓ =
      (h / 4) * (Real.cos (h * (ℓ - ℓ₀)) / Real.sin (h * (ℓ - ℓ₀))) := rfl

@[simp, grind =]
theorem oneLoopCyclicCot_apply (h ℓ₀ ℓ : ℝ) :
    oneLoopCyclicCot h ℓ₀ ℓ =
      (h / 4) * (Real.cos (h * (ℓ - ℓ₀)) / Real.sin (h * (ℓ - ℓ₀))) := rfl

/-- Cosecant branch of the one-loop cyclic transverse coupling:
$g_\perp(\ell) = \frac{h}{4} \csc[h(\ell - \ell_0)]$. -/
@[expose] noncomputable def oneLoopCyclicCsc (h ℓ₀ ℓ : ℝ) : ℝ :=
  (h / 4) / Real.sin (h * (ℓ - ℓ₀))

theorem oneLoopCyclicCsc_def (h ℓ₀ ℓ : ℝ) :
    oneLoopCyclicCsc h ℓ₀ ℓ = (h / 4) / Real.sin (h * (ℓ - ℓ₀)) := rfl

@[simp, grind =]
theorem oneLoopCyclicCsc_apply (h ℓ₀ ℓ : ℝ) :
    oneLoopCyclicCsc h ℓ₀ ℓ = (h / 4) / Real.sin (h * (ℓ - ℓ₀)) := rfl

/-- For `h ≠ 0`, the `cot` branch equals the `tan` branch with $\ell_0$ shifted by
$\pi / (2h)$. -/
theorem oneLoopCyclicCot_eq_tan_shift {h : ℝ} (hh : h ≠ 0) (ℓ₀ ℓ : ℝ) :
    oneLoopCyclicCot h ℓ₀ ℓ = oneLoopCyclicTan h (ℓ₀ + Real.pi / (2 * h)) ℓ := by
  have harg : h * (ℓ - (ℓ₀ + Real.pi / (2 * h))) = h * (ℓ - ℓ₀) - Real.pi / 2 := by
    field_simp [hh]; ring
  rw [oneLoopCyclicCot_apply, oneLoopCyclicTan_apply, harg, Real.tan_eq_sin_div_cos,
    Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]
  ring

/-- For `h ≠ 0`, the `csc` branch equals the `sec` branch with $\ell_0$ shifted by
$\pi / (2h)$. -/
theorem oneLoopCyclicCsc_eq_sec_shift {h : ℝ} (hh : h ≠ 0) (ℓ₀ ℓ : ℝ) :
    oneLoopCyclicCsc h ℓ₀ ℓ = oneLoopCyclicSec h (ℓ₀ + Real.pi / (2 * h)) ℓ := by
  have harg : h * (ℓ - (ℓ₀ + Real.pi / (2 * h))) = h * (ℓ - ℓ₀) - Real.pi / 2 := by
    field_simp [hh]; ring
  rw [oneLoopCyclicCsc_apply, oneLoopCyclicSec_apply, harg, Real.cos_sub_pi_div_two]

/-- The `(tan, sec)` cyclic branch solves the one-loop BKT flow on
`{ℓ | Real.cos (h * (ℓ - ℓ₀)) ≠ 0}`. -/
theorem oneLoopCyclicTan_isBKTFlowOn (h ℓ₀ : ℝ) :
    IsBKTFlowOn {ℓ : ℝ | Real.cos (h * (ℓ - ℓ₀)) ≠ 0}
      (oneLoopCyclicTan h ℓ₀) (oneLoopCyclicSec h ℓ₀) := by
  intro ℓ hcos
  have hu : HasDerivAt (fun x ↦ h * (x - ℓ₀)) h ℓ := by
    simpa using ((hasDerivAt_id ℓ).sub_const ℓ₀).const_mul h
  refine ⟨?_, ?_⟩
  · have htan := (Real.hasDerivAt_tan hcos).comp ℓ hu
    have hd := htan.const_mul (-(h / 4))
    rw [bktBetaParallel_apply, oneLoopCyclicSec_apply]
    refine hd.congr_deriv ?_
    field_simp [hcos]
  · have hden := (Real.hasDerivAt_cos (h * (ℓ - ℓ₀))).comp ℓ hu
    have hd := (hasDerivAt_const ℓ (h / 4)).div hden hcos
    rw [bktBetaPerp_apply, oneLoopCyclicTan_apply, oneLoopCyclicSec_apply,
      Real.tan_eq_sin_div_cos]
    refine hd.congr_deriv ?_
    dsimp only [Function.comp_apply]
    field_simp [hcos]
    ring

/-- The `(tan, sec)` cyclic branch has constant RG invariant $Q = -h^2 / 16$. -/
theorem oneLoopCyclicTan_rgInvariant {h ℓ₀ ℓ : ℝ}
    (hcos : Real.cos (h * (ℓ - ℓ₀)) ≠ 0) :
    rgInvariant (oneLoopCyclicTan h ℓ₀ ℓ) (oneLoopCyclicSec h ℓ₀ ℓ) = -(h ^ 2 / 16) := by
  have hcs := Real.cos_sq_add_sin_sq (h * (ℓ - ℓ₀))
  rw [rgInvariant_apply, oneLoopCyclicTan_apply, oneLoopCyclicSec_apply, Real.tan_eq_sin_div_cos]
  set c := Real.cos (h * (ℓ - ℓ₀))
  set s := Real.sin (h * (ℓ - ℓ₀))
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
  field_simp [hcos]
  rw [hs2]
  ring

/-- For `h ≠ 0` and $\cos(h(\ell - \ell_0)) \neq 0$, the `(tan, sec)` cyclic branch stays inside
the crossover regime $|g_\parallel| < |g_\perp|$. -/
theorem oneLoopCyclicTan_regime {h ℓ₀ ℓ : ℝ} (hh : h ≠ 0)
    (hcos : Real.cos (h * (ℓ - ℓ₀)) ≠ 0) :
    |oneLoopCyclicTan h ℓ₀ ℓ| < |oneLoopCyclicSec h ℓ₀ ℓ| := by
  rw [oneLoopCyclicTan_apply, oneLoopCyclicSec_apply, Real.tan_eq_sin_div_cos]
  have hsin_lt : |Real.sin (h * (ℓ - ℓ₀))| < 1 := by
    have hsq : Real.sin (h * (ℓ - ℓ₀)) ^ 2 < 1 := by
      have := Real.cos_sq_add_sin_sq (h * (ℓ - ℓ₀))
      nlinarith [sq_pos_of_ne_zero hcos]
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have hcoeff_pos : 0 < |h / 4| / |Real.cos (h * (ℓ - ℓ₀))| :=
    div_pos (abs_pos.mpr (div_ne_zero hh four_ne_zero)) (abs_pos.mpr hcos)
  have heq :
      |-(h / 4) * (Real.sin (h * (ℓ - ℓ₀)) / Real.cos (h * (ℓ - ℓ₀)))| =
        (|h / 4| / |Real.cos (h * (ℓ - ℓ₀))|) * |Real.sin (h * (ℓ - ℓ₀))| := by
    simp only [abs_mul, abs_neg, abs_div]
    ring
  have heq2 : |(h / 4) / Real.cos (h * (ℓ - ℓ₀))| = |h / 4| / |Real.cos (h * (ℓ - ℓ₀))| :=
    abs_div _ _
  rw [heq, heq2]
  exact mul_lt_of_lt_one_right hcoeff_pos hsin_lt

/-- The `(cot, csc)` cyclic branch solves the one-loop BKT flow on
`{ℓ | Real.sin (h * (ℓ - ℓ₀)) ≠ 0}`. -/
theorem oneLoopCyclicCot_isBKTFlowOn (h ℓ₀ : ℝ) :
    IsBKTFlowOn {ℓ : ℝ | Real.sin (h * (ℓ - ℓ₀)) ≠ 0}
      (oneLoopCyclicCot h ℓ₀) (oneLoopCyclicCsc h ℓ₀) := by
  intro ℓ hsin
  have hu : HasDerivAt (fun x ↦ h * (x - ℓ₀)) h ℓ := by
    simpa using ((hasDerivAt_id ℓ).sub_const ℓ₀).const_mul h
  have hnum := (Real.hasDerivAt_cos (h * (ℓ - ℓ₀))).comp ℓ hu
  have hden := (Real.hasDerivAt_sin (h * (ℓ - ℓ₀))).comp ℓ hu
  have hcs := Real.cos_sq_add_sin_sq (h * (ℓ - ℓ₀))
  refine ⟨?_, ?_⟩
  · have hd := (hnum.div hden hsin).const_mul (h / 4)
    rw [bktBetaParallel_apply, oneLoopCyclicCsc_apply]
    refine hd.congr_deriv ?_
    dsimp only [Function.comp_apply]
    set c := Real.cos (h * (ℓ - ℓ₀))
    set s := Real.sin (h * (ℓ - ℓ₀))
    have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
    field_simp [hsin]
    rw [hc2]
    ring
  · have hd := (hasDerivAt_const ℓ (h / 4)).div hden hsin
    rw [bktBetaPerp_apply, oneLoopCyclicCot_apply, oneLoopCyclicCsc_apply]
    refine hd.congr_deriv ?_
    dsimp only [Function.comp_apply]
    field_simp [hsin]
    ring

/-- The `(cot, csc)` cyclic branch has constant RG invariant $Q = -h^2 / 16$. -/
theorem oneLoopCyclicCot_rgInvariant {h ℓ₀ ℓ : ℝ}
    (hsin : Real.sin (h * (ℓ - ℓ₀)) ≠ 0) :
    rgInvariant (oneLoopCyclicCot h ℓ₀ ℓ) (oneLoopCyclicCsc h ℓ₀ ℓ) = -(h ^ 2 / 16) := by
  have hcs := Real.cos_sq_add_sin_sq (h * (ℓ - ℓ₀))
  rw [rgInvariant_apply, oneLoopCyclicCot_apply, oneLoopCyclicCsc_apply]
  set c := Real.cos (h * (ℓ - ℓ₀))
  set s := Real.sin (h * (ℓ - ℓ₀))
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
  field_simp [hsin]
  rw [hc2]
  ring

/-- For `h ≠ 0` and $\sin(h(\ell - \ell_0)) \neq 0$, the `(cot, csc)` cyclic branch stays inside
the crossover regime $|g_\parallel| < |g_\perp|$. -/
theorem oneLoopCyclicCot_regime {h ℓ₀ ℓ : ℝ} (hh : h ≠ 0)
    (hsin : Real.sin (h * (ℓ - ℓ₀)) ≠ 0) :
    |oneLoopCyclicCot h ℓ₀ ℓ| < |oneLoopCyclicCsc h ℓ₀ ℓ| := by
  have hcos : Real.cos (h * (ℓ - (ℓ₀ + Real.pi / (2 * h)))) ≠ 0 := by
    have harg : h * (ℓ - (ℓ₀ + Real.pi / (2 * h))) = h * (ℓ - ℓ₀) - Real.pi / 2 := by
      field_simp [hh]; ring
    rwa [harg, Real.cos_sub_pi_div_two]
  rw [oneLoopCyclicCot_eq_tan_shift hh, oneLoopCyclicCsc_eq_sec_shift hh]
  exact oneLoopCyclicTan_regime hh hcos

/-- The `tan` cyclic longitudinal coupling is periodic with period `oneLoopPeriod h = π / h`. -/
theorem oneLoopCyclicTan_periodic (h ℓ₀ : ℝ) :
    Function.Periodic (oneLoopCyclicTan h ℓ₀) (oneLoopPeriod h) := by
  intro ℓ
  by_cases hh : h = 0
  · subst hh; simp
  · rw [oneLoopCyclicTan_apply, oneLoopCyclicTan_apply, oneLoopPeriod_apply]
    have harg : h * (ℓ + Real.pi / h - ℓ₀) = h * (ℓ - ℓ₀) + Real.pi := by field_simp [hh]; ring
    rw [harg, Real.tan_add_pi]

/-- The `cot` cyclic longitudinal coupling is periodic with period `oneLoopPeriod h = π / h`. -/
theorem oneLoopCyclicCot_periodic (h ℓ₀ : ℝ) :
    Function.Periodic (oneLoopCyclicCot h ℓ₀) (oneLoopPeriod h) := by
  intro ℓ
  by_cases hh : h = 0
  · subst hh; simp
  · simp only [oneLoopCyclicCot_eq_tan_shift hh]
    exact oneLoopCyclicTan_periodic h (ℓ₀ + Real.pi / (2 * h)) ℓ

/-- The absolute value `|oneLoopCyclicSec h ℓ₀|` is periodic with period
`oneLoopPeriod h = π / h`. -/
theorem abs_oneLoopCyclicSec_periodic (h ℓ₀ : ℝ) :
    Function.Periodic (fun ℓ ↦ |oneLoopCyclicSec h ℓ₀ ℓ|) (oneLoopPeriod h) := by
  intro ℓ
  dsimp only
  by_cases hh : h = 0
  · subst hh; simp
  · rw [oneLoopCyclicSec_apply, oneLoopCyclicSec_apply, oneLoopPeriod_apply]
    have harg : h * (ℓ + Real.pi / h - ℓ₀) = h * (ℓ - ℓ₀) + Real.pi := by field_simp [hh]; ring
    rw [harg, Real.cos_add_pi, div_neg, abs_neg]

/-- The absolute value `|oneLoopCyclicCsc h ℓ₀|` is periodic with period
`oneLoopPeriod h = π / h`. -/
theorem abs_oneLoopCyclicCsc_periodic (h ℓ₀ : ℝ) :
    Function.Periodic (fun ℓ ↦ |oneLoopCyclicCsc h ℓ₀ ℓ|) (oneLoopPeriod h) := by
  intro ℓ
  dsimp only
  by_cases hh : h = 0
  · subst hh; simp
  · simp only [oneLoopCyclicCsc_eq_sec_shift hh]
    exact abs_oneLoopCyclicSec_periodic h (ℓ₀ + Real.pi / (2 * h)) ℓ

/-- The signed transverse coupling `oneLoopCyclicSec h ℓ₀` is periodic with period
`allOrdersPeriod h = 2 * π / h`. -/
theorem oneLoopCyclicSec_allOrdersPeriodic (h ℓ₀ : ℝ) :
    Function.Periodic (oneLoopCyclicSec h ℓ₀) (allOrdersPeriod h) := by
  intro ℓ
  by_cases hh : h = 0
  · subst hh; simp
  · rw [oneLoopCyclicSec_apply, oneLoopCyclicSec_apply, allOrdersPeriod_apply]
    have harg : h * (ℓ + 2 * Real.pi / h - ℓ₀) = h * (ℓ - ℓ₀) + 2 * Real.pi := by
      field_simp [hh]; ring
    rw [harg, Real.cos_add_two_pi]

/-- The signed transverse coupling `oneLoopCyclicCsc h ℓ₀` is periodic with period
`allOrdersPeriod h = 2 * π / h`. -/
theorem oneLoopCyclicCsc_allOrdersPeriodic (h ℓ₀ : ℝ) :
    Function.Periodic (oneLoopCyclicCsc h ℓ₀) (allOrdersPeriod h) := by
  intro ℓ
  by_cases hh : h = 0
  · subst hh; simp
  · simp only [oneLoopCyclicCsc_eq_sec_shift hh]
    exact oneLoopCyclicSec_allOrdersPeriodic h (ℓ₀ + Real.pi / (2 * h)) ℓ

/-- For `h > 0`, `Real.pi / h` is the least positive period of `oneLoopCyclicTan h ℓ₀`. -/
theorem oneLoopPeriod_minimal {h ℓ₀ T : ℝ} (hh : 0 < h) (hT : 0 < T)
    (hper : Function.Periodic (oneLoopCyclicTan h ℓ₀) T) :
    Real.pi / h ≤ T := by
  have hzero : oneLoopCyclicTan h ℓ₀ (ℓ₀ + T) = oneLoopCyclicTan h ℓ₀ ℓ₀ := hper ℓ₀
  have htan0 : Real.tan (h * T) = 0 := by
    simp only [oneLoopCyclicTan_apply, sub_self, Real.tan_zero, mul_zero,
      add_sub_cancel_left] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (neg_ne_zero.mpr (div_ne_zero hh.ne' four_ne_zero))
  have hcos_ne : Real.cos (h * T) ≠ 0 := by
    intro hcos0
    have hq := hper (ℓ₀ + Real.pi / (4 * h))
    have htan_q : Real.tan (Real.pi / 4 + h * T) = Real.tan (Real.pi / 4) := by
      have ha : h * (ℓ₀ + Real.pi / (4 * h) + T - ℓ₀) = Real.pi / 4 + h * T := by
        field_simp [hh.ne']; ring
      have hb : h * (ℓ₀ + Real.pi / (4 * h) - ℓ₀) = Real.pi / 4 := by
        field_simp [hh.ne']; ring
      simp only [oneLoopCyclicTan_apply, ha, hb] at hq
      exact mul_left_cancel₀ (neg_ne_zero.mpr (div_ne_zero hh.ne' four_ne_zero)) hq
    have hsin_ne : Real.sin (h * T) ≠ 0 := by
      rcases Real.cos_eq_zero_iff_sin_eq.mp hcos0 with hs | hs <;> simp [hs]
    have htan_neg : Real.tan (Real.pi / 4 + h * T) = -1 := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add, hcos0,
        Real.sin_pi_div_four, Real.cos_pi_div_four]
      have hsq2 : (√2 / 2 : ℝ) ≠ 0 := by positivity
      field_simp [hsq2, hsin_ne]
      ring
    rw [htan_neg, Real.tan_pi_div_four] at htan_q
    norm_num at htan_q
  have hsin0 : Real.sin (h * T) = 0 := by
    rw [Real.tan_eq_sin_div_cos, div_eq_zero_iff] at htan0
    exact htan0.resolve_right hcos_ne
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin0
  have hn_pos : (0 : ℝ) < n := by
    have hmul : 0 < h * T := mul_pos hh hT
    rw [← hn] at hmul
    exact pos_of_mul_pos_left hmul Real.pi_pos.le
  have hn_ge : (1 : ℝ) ≤ n := by
    have hn_int : 0 < n := Int.cast_pos.mp hn_pos
    exact_mod_cast (Int.add_one_le_of_lt hn_int : (1 : ℤ) ≤ n)
  have hpi_le : Real.pi ≤ h * T := by
    rw [← hn]
    exact le_mul_of_one_le_left Real.pi_pos.le hn_ge
  exact (div_le_iff₀ hh).mpr (by simpa [mul_comm] using hpi_le)

/-- For `h > 0`, `Real.pi / h` is the least positive period of `oneLoopCyclicCot h ℓ₀`. -/
theorem oneLoopCotPeriod_minimal {h ℓ₀ T : ℝ} (hh : 0 < h) (hT : 0 < T)
    (hper : Function.Periodic (oneLoopCyclicCot h ℓ₀) T) :
    Real.pi / h ≤ T := by
  have hper' : Function.Periodic (oneLoopCyclicTan h (ℓ₀ + Real.pi / (2 * h))) T := by
    intro ℓ
    rw [← oneLoopCyclicCot_eq_tan_shift hh.ne', ← oneLoopCyclicCot_eq_tan_shift hh.ne']
    exact hper ℓ
  exact oneLoopPeriod_minimal hh hT hper'

/-! ### 5. Continuous shifted-difference functional equation -/

/-- A continuous map `f : ℝ → F` into a Hausdorff topological `ℝ`-vector space whose shifted
differences `f (a + s) - f a` depend only on the increment `s` is affine:
`f t = t • α + β`. -/
theorem continuous_affine_of_diff_indep_module {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousSMul ℝ F] [ContinuousSub F] [T2Space F]
    {f : ℝ → F} (hf : Continuous f) (hdiff : ∃ ψ : ℝ → F, ∀ a s : ℝ, f (a + s) - f a = ψ s) :
    ∃ α β : F, ∀ t : ℝ, f t = t • α + β := by
  obtain ⟨ψ, hψ⟩ := hdiff
  let g : ℝ → F := fun t ↦ f t - f 0
  have hg_cont : Continuous g := hf.sub continuous_const
  have hg_eq : ∀ s : ℝ, g s = ψ s := fun s ↦ by simpa [g] using hψ 0 s
  have hg_add : ∀ x y : ℝ, g (x + y) = g x + g y := fun x y ↦ by
    have hxy := hψ x y
    rw [← hg_eq y] at hxy
    have hsum : f (x + y) - f 0 = (f (x + y) - f x) + (f x - f 0) := by abel
    simp only [g] at hxy ⊢
    rw [hsum, hxy]
    abel
  let φ : ℝ →+ F := AddMonoidHom.mk' g hg_add
  let L : ℝ →L[ℝ] F := φ.toRealLinearMap hg_cont
  refine ⟨L 1, f 0, fun t ↦ ?_⟩
  have hL : L t = t • L 1 := by
    calc
      L t = L (t • (1 : ℝ)) := by simp
      _ = t • L 1 := L.map_smul t 1
  have hgt : g t = L t := (AddMonoidHom.coe_toRealLinearMap φ hg_cont ▸ rfl)
  calc
    f t = g t + f 0 := by simp [g]
    _ = t • L 1 + f 0 := by rw [hgt, hL]

/-- Real specialization: a continuous function `f : ℝ → ℝ` whose shifted differences
`f (a + s) - f a` are independent of `a` is affine `f t = α * t + β`. -/
theorem continuous_affine_of_diff_indep {f : ℝ → ℝ} (hf : Continuous f)
    (hdiff : ∃ ψ : ℝ → ℝ, ∀ a s : ℝ, f (a + s) - f a = ψ s) :
    ∃ α β : ℝ, ∀ t : ℝ, f t = α * t + β := by
  obtain ⟨α, β, h⟩ := continuous_affine_of_diff_indep_module hf hdiff
  exact ⟨α, β, fun t ↦ by simpa [smul_eq_mul, mul_comm] using h t⟩

/-- Complex-valued specialization for `f : ℝ → ℂ`: `f t = α * (t : ℂ) + β`. -/
theorem continuous_affine_of_diff_indep_complex {f : ℝ → ℂ} (hf : Continuous f)
    (hdiff : ∃ ψ : ℝ → ℂ, ∀ a s : ℝ, f (a + s) - f a = ψ s) :
    ∃ α β : ℂ, ∀ t : ℝ, f t = α * (t : ℂ) + β := by
  obtain ⟨α, β, h⟩ := continuous_affine_of_diff_indep_module hf hdiff
  exact ⟨α, β, fun t ↦ by simpa [Complex.real_smul, mul_comm] using h t⟩

end Papers.arxiv_2609_34248
