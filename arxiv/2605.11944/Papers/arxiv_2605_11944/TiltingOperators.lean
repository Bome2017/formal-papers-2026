module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Debouchage, Xiaozhen Wang, Zhenjie
   Ren, Francois Buet-Golfouse, "Generative Transfer for Entropic Optimal Transport with Unknown
   Costs", arXiv:2605.11944, https://arxiv.org/abs/2605.11944. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2605.11944/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2605_11944.Assumptions

import PaperLib.Analysis.ODE.NagumoViability
import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz

/-!
# Conditional Tilting Operators, Zero-Flux Integration by Parts, and Weak Regressions

This module formalizes in Lean with standard axioms the basic analytical infrastructure for the
variational tilting characterization in `arXiv:2605.11944`: strictly positive couplings on
compact convex domains, forward and backward conditional tilting operators `T` and `S` with
Doeblin minorization and contraction, alternating least-squares normal equations, the zero-flux
divergence theorem and integration by parts for `C¹` and globally Lipschitz test functions, and
the score-free weak alternating regression identities.

## Main declarations

- `Papers.«arxiv-2605.11944».PositiveCouplingOn`,
  `Papers.«arxiv-2605.11944».ReferenceCoupling.toPositiveCouplingOn`,
  `Papers.«arxiv-2605.11944».condYGivenX`, `Papers.«arxiv-2605.11944».condXGivenY`,
  `Papers.«arxiv-2605.11944».tiltingOpT`, `Papers.«arxiv-2605.11944».tiltingOpS`,
  `Papers.«arxiv-2605.11944».integral_tiltingOp_duality`,
  `Papers.«arxiv-2605.11944».exists_doeblin_const`.
- `Papers.«arxiv-2605.11944».altLossA`, `Papers.«arxiv-2605.11944».altLossB`,
  `Papers.«arxiv-2605.11944».altLossA_eq_opt_add_sq`,
  `Papers.«arxiv-2605.11944».altLossB_eq_opt_add_sq`,
  `Papers.«arxiv-2605.11944».altLossA_minimal_iff_normal_eq`,
  `Papers.«arxiv-2605.11944».altLossB_minimal_iff_normal_eq`.
- `Papers.«arxiv-2605.11944».integral_divergence_eq_zero_of_tangent`,
  `Papers.«arxiv-2605.11944».integration_by_parts_c1`,
  `Papers.«arxiv-2605.11944».integration_by_parts_lipschitz`,
  `Papers.«arxiv-2605.11944».weakAltLossA`, `Papers.«arxiv-2605.11944».weakAltLossB`,
  `Papers.«arxiv-2605.11944».continuityRate`,
  `Papers.«arxiv-2605.11944».altLossA_eq_weakAltLossA_add_const`,
  `Papers.«arxiv-2605.11944».altLossB_eq_weakAltLossB_add_const`.

## Source correspondence

- `main.tex`: Section 4.2 (`\eqref{eq:energy-ab}`), Appendix D
  (`\label{def:tilting_operators}`, `\label{prop:alt_regression}`, `\eqref{eq:zeta-eta}`,
  `\label{lem:ipp}`, `\eqref{eq:weak-alt-updates}`, `\eqref{eq:app_dual_T_S}`).

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped Convolution ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_11944

/-! ### 1. Positive couplings, conditional tilting operators, and Doeblin minorization -/

/-- Continuous strictly positive joint probability coupling density `π` with continuous strictly
positive marginal densities `μ` and `ν` on `Ω : CompactStateSpace d`. -/
structure PositiveCouplingOn {d : ℕ} (Ω : CompactStateSpace d) where
  /-- Joint Lebesgue density `π(x, y)` on `Ω.carrier ×ˢ Ω.carrier`. -/
  π : Euclid d × Euclid d → ℝ
  /-- First marginal Lebesgue density `μ(x)` on `Ω.carrier`. -/
  μ : Euclid d → ℝ
  /-- Second marginal Lebesgue density `ν(y)` on `Ω.carrier`. -/
  ν : Euclid d → ℝ
  /-- Continuity of `π` on `Ω.carrier ×ˢ Ω.carrier`. -/
  π_cont : ContinuousOn π (Ω.carrier ×ˢ Ω.carrier)
  /-- Continuity of `μ` on `Ω.carrier`. -/
  μ_cont : ContinuousOn μ Ω.carrier
  /-- Continuity of `ν` on `Ω.carrier`. -/
  ν_cont : ContinuousOn ν Ω.carrier
  /-- Strict positivity of `π` on `Ω.carrier ×ˢ Ω.carrier`. -/
  π_pos : ∀ x ∈ Ω.carrier, ∀ y ∈ Ω.carrier, 0 < π (x, y)
  /-- Strict positivity of `μ` on `Ω.carrier`. -/
  μ_pos : ∀ x ∈ Ω.carrier, 0 < μ x
  /-- Strict positivity of `ν` on `Ω.carrier`. -/
  ν_pos : ∀ y ∈ Ω.carrier, 0 < ν y
  /-- First marginalization identity `∫ y in Ω.carrier, π(x, y) = μ(x)`. -/
  marginal_fst : ∀ x ∈ Ω.carrier, ∫ y in Ω.carrier, π (x, y) = μ x
  /-- Second marginalization identity `∫ x in Ω.carrier, π(x, y) = ν(y)`. -/
  marginal_snd : ∀ y ∈ Ω.carrier, ∫ x in Ω.carrier, π (x, y) = ν y
  /-- Unit total mass `∫ x in Ω.carrier, μ(x) = 1`. -/
  μ_mass_one : ∫ x in Ω.carrier, μ x = 1

/-- Canonical `PositiveCouplingOn` associated to a `ReferenceCoupling Ω`. -/
def ReferenceCoupling.toPositiveCouplingOn {d : ℕ} {Ω : CompactStateSpace d}
    (ref : ReferenceCoupling Ω) : PositiveCouplingOn Ω where
  π := ref.π0Density
  μ := ref.μ0Density
  ν := ref.ν0Density
  π_cont := by exact ref.continuousOn_π0
  μ_cont := by
    exact (Real.continuous_exp.comp ref.log_μ0_contDiff.continuous).continuousOn.congr
      fun x hx ↦ (Real.exp_log (ref.μ0_pos x hx)).symm
  ν_cont := by
    exact (Real.continuous_exp.comp ref.log_ν0_contDiff.continuous).continuousOn.congr
      fun y hy ↦ (Real.exp_log (ref.ν0_pos y hy)).symm
  π_pos := by exact ref.π0_pos
  μ_pos := by exact ref.μ0_pos
  ν_pos := by exact ref.ν0_pos
  marginal_fst := by exact ref.marginal_fst
  marginal_snd := by exact ref.marginal_snd
  μ_mass_one := by exact ref.μ0_mass_one

/-- Product restriction identity
`(volume : Measure (Euclid d × Euclid d)).restrict (Ω.carrier ×ˢ Ω.carrier) = Ω.vol.prod Ω.vol`. -/
lemma volume_restrict_prod_eq {d : ℕ} (Ω : CompactStateSpace d) :
    (volume : Measure (Euclid d × Euclid d)).restrict (Ω.carrier ×ˢ Ω.carrier) =
      Ω.vol.prod Ω.vol := by
  change (volume : Measure (Euclid d × Euclid d)).restrict (Ω.carrier ×ˢ Ω.carrier) =
    (volume.restrict Ω.carrier).prod (volume.restrict Ω.carrier)
  rw [Measure.prod_restrict, Measure.volume_eq_prod]

private lemma fstOn {d : ℕ} (Ω : CompactStateSpace d) {f : Euclid d → ℝ}
    (hf : ContinuousOn f Ω.carrier) :
    ContinuousOn (fun z : Euclid d × Euclid d ↦ f z.1) (Ω.carrier ×ˢ Ω.carrier) :=
  hf.comp continuousOn_fst fun _ hz ↦ hz.1
private lemma sndOn {d : ℕ} (Ω : CompactStateSpace d) {f : Euclid d → ℝ}
    (hf : ContinuousOn f Ω.carrier) :
    ContinuousOn (fun z : Euclid d × Euclid d ↦ f z.2) (Ω.carrier ×ˢ Ω.carrier) :=
  hf.comp continuousOn_snd fun _ hz ↦ hz.2
private lemma intOn_prod {d : ℕ} (Ω : CompactStateSpace d) {F : Euclid d × Euclid d → ℝ}
    (hF : ContinuousOn F (Ω.carrier ×ˢ Ω.carrier)) :
    IntegrableOn F (Ω.carrier ×ˢ Ω.carrier) volume :=
  hF.integrableOn_compact (Ω.isCompact.prod Ω.isCompact)

private lemma setIntegral_prod_swap {d : ℕ} (Ω : CompactStateSpace d)
    {F : Euclid d × Euclid d → ℝ} (hF : ContinuousOn F (Ω.carrier ×ˢ Ω.carrier)) :
    ∫ z in Ω.carrier ×ˢ Ω.carrier, F z.swap = ∫ z in Ω.carrier ×ˢ Ω.carrier, F z := by
  have hint : Integrable F (Ω.vol.prod Ω.vol) := by
    rw [← volume_restrict_prod_eq]; exact intOn_prod Ω hF
  have hint_sw : Integrable (fun z ↦ F z.swap) (Ω.vol.prod Ω.vol) := by
    rw [← volume_restrict_prod_eq]
    exact intOn_prod Ω (hF.comp continuous_swap.continuousOn fun _ hz ↦ ⟨hz.2, hz.1⟩)
  rw [volume_restrict_prod_eq, integral_prod_symm _ hint_sw]
  exact (integral_prod F hint).symm

/-- A nonnegative continuous function on a compact convex domain with nonempty interior whose set
integral is nonpositive vanishes everywhere on the domain. -/
lemma eqOn_zero_of_setIntegral_nonpos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {S : Set E} (hSc : IsCompact S) (hSconv : Convex ℝ S)
    (hSint : (interior S).Nonempty) {g : E → ℝ} (hg_cont : ContinuousOn g S)
    (hg_nn : ∀ x ∈ S, 0 ≤ g x) (hint : ∫ x in S, g x ∂μ ≤ 0) : ∀ x ∈ S, g x = 0 := by
  intro x₀ hx₀; by_contra hne
  have hpos : 0 < g x₀ := lt_of_le_of_ne (hg_nn x₀ hx₀) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hg_cont x₀ hx₀) (g x₀ / 2)
    (half_pos hpos)
  have hxcl : x₀ ∈ closure (interior S) := by
    rw [hSconv.closure_interior_eq_closure_of_nonempty_interior hSint]; exact subset_closure hx₀
  obtain ⟨y₁, hy₁_int, hy₁_dist⟩ := Metric.mem_closure_iff.mp hxcl δ hδ
  set U : Set E := Metric.ball x₀ δ ∩ interior S
  have hU_open : IsOpen U := Metric.isOpen_ball.inter isOpen_interior
  have hU_ne : U.Nonempty := ⟨y₁, by simpa [dist_comm] using hy₁_dist, hy₁_int⟩
  have hU_sub : U ⊆ S := inter_subset_right.trans interior_subset
  have hμU_fin : μ U < ⊤ := (measure_mono hU_sub).trans_lt hSc.measure_lt_top
  have hreal_pos : 0 < μ.real U :=
    ENNReal.toReal_pos (IsOpen.measure_pos μ hU_open hU_ne).ne' hμU_fin.ne
  have hint_g : IntegrableOn g S μ := hg_cont.integrableOn_compact hSc
  have h1 : (g x₀ / 2) * μ.real U ≤ ∫ y in U, g y ∂μ := by
    rw [show (g x₀ / 2) * μ.real U = ∫ _ in U, (g x₀ / 2) ∂μ by
      rw [setIntegral_const, smul_eq_mul, mul_comm]]
    exact setIntegral_mono_on (integrableOn_const hμU_fin.ne) (hint_g.mono_set hU_sub)
      hU_open.measurableSet fun y hy ↦ by
        have hd := hball (hU_sub hy) hy.1; rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
  have h2 : ∫ y in U, g y ∂μ ≤ ∫ y in S, g y ∂μ :=
    setIntegral_mono_set hint_g (ae_restrict_of_forall_mem hSc.isClosed.measurableSet hg_nn)
      (Eventually.of_forall hU_sub)
  linarith [mul_pos (half_pos hpos) hreal_pos]

namespace PositiveCouplingOn
variable {d : ℕ} {Ω : CompactStateSpace d} (C : PositiveCouplingOn Ω)
/-- Integrability of `C.π` on `Ω.vol.prod Ω.vol`. -/
theorem integrable_π : Integrable C.π (Ω.vol.prod Ω.vol) := by
  rw [← volume_restrict_prod_eq]; exact intOn_prod Ω C.π_cont
/-- Integrability of `C.μ` on `Ω.vol`. -/
theorem integrable_μ : Integrable C.μ Ω.vol := C.μ_cont.integrableOn_compact Ω.isCompact
/-- Integrability of `C.ν` on `Ω.vol`. -/
theorem integrable_ν : Integrable C.ν Ω.vol := C.ν_cont.integrableOn_compact Ω.isCompact
/-- Unit total mass of the second marginal density `C.ν` on `Ω.carrier`. -/
theorem ν_mass_one : ∫ y in Ω.carrier, C.ν y = 1 := by
  calc ∫ y in Ω.carrier, C.ν y
      = ∫ y in Ω.carrier, ∫ x in Ω.carrier, C.π (x, y) :=
        setIntegral_congr_fun Ω.measurableSet fun y hy ↦ (C.marginal_snd y hy).symm
    _ = ∫ x in Ω.carrier, ∫ y in Ω.carrier, C.π (x, y) :=
        (integral_prod_symm C.π C.integrable_π).symm.trans (integral_prod C.π C.integrable_π)
    _ = ∫ x in Ω.carrier, C.μ x := setIntegral_congr_fun Ω.measurableSet C.marginal_fst
    _ = 1 := C.μ_mass_one
/-- Unit total mass of the joint coupling density `C.π` on `Ω.carrier ×ˢ Ω.carrier`. -/
theorem π_mass_one : ∫ z in Ω.carrier ×ˢ Ω.carrier, C.π z = 1 := by
  rw [volume_restrict_prod_eq, integral_prod C.π C.integrable_π]
  exact (setIntegral_congr_fun Ω.measurableSet C.marginal_fst).trans C.μ_mass_one
/-- Transposed coupling `(x, y) ↦ C.π (y, x)` with swapped marginals `(C.ν, C.μ)`. -/
def symm : PositiveCouplingOn Ω where
  π z := C.π z.swap
  μ := C.ν
  ν := C.μ
  π_cont := by exact C.π_cont.comp continuous_swap.continuousOn fun _ hz ↦ ⟨hz.2, hz.1⟩
  μ_cont := by exact C.ν_cont
  ν_cont := by exact C.μ_cont
  π_pos := by exact fun x hx y hy ↦ C.π_pos y hy x hx
  μ_pos := by exact C.ν_pos
  ν_pos := by exact C.μ_pos
  marginal_fst := by exact C.marginal_snd
  marginal_snd := by exact C.marginal_fst
  μ_mass_one := by exact C.ν_mass_one
end PositiveCouplingOn

section TiltingOperators
variable {d : ℕ} {Ω : CompactStateSpace d} (C : PositiveCouplingOn Ω)

/-- Forward conditional Lebesgue density `π(y | x) = π(x, y) / μ(x)`. -/
def condYGivenX (x y : Euclid d) : ℝ := C.π (x, y) / C.μ x
/-- Unfolding identity for `condYGivenX`. -/
@[simp, grind =] theorem condYGivenX_def (x y : Euclid d) :
    condYGivenX C x y = C.π (x, y) / C.μ x := rfl
/-- Backward conditional Lebesgue density `π(x | y) = π(x, y) / ν(y)`. -/
def condXGivenY (x y : Euclid d) : ℝ := C.π (x, y) / C.ν y
/-- Unfolding identity for `condXGivenY`. -/
@[simp, grind =] theorem condXGivenY_def (x y : Euclid d) :
    condXGivenY C x y = C.π (x, y) / C.ν y := rfl
/-- Conditional expectation operator `(T b)(x) = ∫_{Ω} b(y) π(y | x) dy`. -/
def tiltingOpT (b : Euclid d → ℝ) (x : Euclid d) : ℝ := ∫ y in Ω.carrier, b y * condYGivenX C x y
/-- Unfolding identity for `tiltingOpT`. -/
theorem tiltingOpT_def (b : Euclid d → ℝ) (x : Euclid d) :
    tiltingOpT C b x = ∫ y in Ω.carrier, b y * condYGivenX C x y := rfl
/-- Conditional expectation operator `(S a)(y) = ∫_{Ω} a(x) π(x | y) dx`. -/
def tiltingOpS (a : Euclid d → ℝ) (y : Euclid d) : ℝ := ∫ x in Ω.carrier, a x * condXGivenY C x y
/-- Unfolding identity for `tiltingOpS`. -/
theorem tiltingOpS_def (a : Euclid d → ℝ) (y : Euclid d) :
    tiltingOpS C a y = ∫ x in Ω.carrier, a x * condXGivenY C x y := rfl
/-- Strict positivity of `condYGivenX C x y` for `x, y ∈ Ω.carrier`. -/
theorem condYGivenX_pos {x y : Euclid d} (hx : x ∈ Ω.carrier) (hy : y ∈ Ω.carrier) :
    0 < condYGivenX C x y := div_pos (C.π_pos x hx y hy) (C.μ_pos x hx)
/-- Strict positivity of `condXGivenY C x y` for `x, y ∈ Ω.carrier`. -/
theorem condXGivenY_pos {x y : Euclid d} (hx : x ∈ Ω.carrier) (hy : y ∈ Ω.carrier) :
    0 < condXGivenY C x y := div_pos (C.π_pos x hx y hy) (C.ν_pos y hy)
/-- Continuity of `(x, y) ↦ condYGivenX C x y` on `Ω.carrier ×ˢ Ω.carrier`. -/
theorem continuousOn_condYGivenX :
    ContinuousOn (fun z : Euclid d × Euclid d ↦ condYGivenX C z.1 z.2) (Ω.carrier ×ˢ Ω.carrier) :=
  C.π_cont.div (fstOn Ω C.μ_cont) fun _ hz ↦ (C.μ_pos _ hz.1).ne'
/-- Slice continuity of `y ↦ condYGivenX C x y` on `Ω.carrier` for `x ∈ Ω.carrier`. -/
theorem continuousOn_condYGivenX_snd {x : Euclid d} (hx : x ∈ Ω.carrier) :
    ContinuousOn (condYGivenX C x) Ω.carrier :=
  (continuousOn_condYGivenX C).comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨hx, hy⟩
/-- Unit integral of `y ↦ condYGivenX C x y` on `Ω.carrier` for `x ∈ Ω.carrier`. -/
theorem integral_condYGivenX_eq_one {x : Euclid d} (hx : x ∈ Ω.carrier) :
    ∫ y in Ω.carrier, condYGivenX C x y = 1 := by
  simp only [condYGivenX, div_eq_mul_inv]
  rw [integral_mul_const, C.marginal_fst x hx, mul_inv_cancel₀ (C.μ_pos x hx).ne']
/-- Unit integral of `x ↦ condXGivenY C x y` on `Ω.carrier` for `y ∈ Ω.carrier`. -/
theorem integral_condXGivenY_eq_one {y : Euclid d} (hy : y ∈ Ω.carrier) :
    ∫ x in Ω.carrier, condXGivenY C x y = 1 := integral_condYGivenX_eq_one C.symm hy
/-- `tiltingOpT` preserves constants on `Ω.carrier`. -/
@[simp] theorem tiltingOpT_const (c : ℝ) {x : Euclid d} (hx : x ∈ Ω.carrier) :
    tiltingOpT C (fun _ ↦ c) x = c := by
  rw [tiltingOpT, integral_const_mul, integral_condYGivenX_eq_one C hx, mul_one]
/-- `tiltingOpS` preserves constants on `Ω.carrier`. -/
@[simp] theorem tiltingOpS_const (c : ℝ) {y : Euclid d} (hy : y ∈ Ω.carrier) :
    tiltingOpS C (fun _ ↦ c) y = c := tiltingOpT_const C.symm c hy

/-- Integrability of `b * g` on `Ω.vol` for bounded measurable `b` and continuous `g`. -/
lemma integrable_mul_contOn {b g : Euclid d → ℝ}
    (hb_meas : AEStronglyMeasurable b Ω.vol) {M : ℝ} (hb_bdd : ∀ y ∈ Ω.carrier, |b y| ≤ M)
    (hg : ContinuousOn g Ω.carrier) : Integrable (fun y ↦ b y * g y) Ω.vol := by
  obtain ⟨K, hK⟩ := Ω.isCompact.exists_bound_of_continuousOn hg
  refine Integrable.of_bound (hb_meas.mul (hg.aestronglyMeasurable Ω.measurableSet))
    (max M 0 * max K 0) ?_
  filter_upwards [ae_restrict_mem Ω.measurableSet] with y hy
  have hKy : |g y| ≤ K := by rw [← Real.norm_eq_abs]; exact hK y hy
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((hb_bdd y hy).trans (le_max_left M 0)) (hKy.trans (le_max_left K 0))
    (abs_nonneg _) (le_max_right M 0)

private lemma continuousOn_tiltingOpT_of_bounded {b : Euclid d → ℝ}
    (hb_meas : AEStronglyMeasurable b Ω.vol) {M : ℝ} (hb_bdd : ∀ y ∈ Ω.carrier, |b y| ≤ M) :
    ContinuousOn (tiltingOpT C b) Ω.carrier := by
  obtain ⟨K, hK⟩ := (Ω.isCompact.prod Ω.isCompact).exists_bound_of_continuousOn
    (continuousOn_condYGivenX C)
  intro x₀ hx₀
  change Tendsto (fun x ↦ ∫ y, b y * condYGivenX C x y ∂Ω.vol) (𝓝[Ω.carrier] x₀)
    (𝓝 (∫ y, b y * condYGivenX C x₀ y ∂Ω.vol))
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max M 0 * max K 0) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact hb_meas.mul ((continuousOn_condYGivenX_snd C hx).aestronglyMeasurable Ω.measurableSet)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    filter_upwards [ae_restrict_mem Ω.measurableSet] with y hy
    have hKxy : |condYGivenX C x y| ≤ K := by rw [← Real.norm_eq_abs]; exact hK (x, y) ⟨hx, hy⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hb_bdd y hy).trans (le_max_left M 0)) (hKxy.trans (le_max_left K 0))
      (abs_nonneg _) (le_max_right M 0)
  · filter_upwards [ae_restrict_mem Ω.measurableSet] with y hy
    exact tendsto_const_nhds.mul (((continuousOn_condYGivenX C).comp
      (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, hy⟩) x₀ hx₀)

/-- `tiltingOpT C` maps continuous functions on `Ω.carrier` to continuous functions on
`Ω.carrier`. -/
theorem continuousOn_tiltingOpT {b : Euclid d → ℝ} (hb : ContinuousOn b Ω.carrier) :
    ContinuousOn (tiltingOpT C b) Ω.carrier := by
  obtain ⟨M, hM⟩ := Ω.isCompact.exists_bound_of_continuousOn hb
  exact continuousOn_tiltingOpT_of_bounded C (hb.aestronglyMeasurable Ω.measurableSet)
    fun y hy ↦ by rw [← Real.norm_eq_abs]; exact hM y hy
/-- `tiltingOpS C` maps continuous functions on `Ω.carrier` to continuous functions on
`Ω.carrier`. -/
theorem continuousOn_tiltingOpS {a : Euclid d → ℝ} (ha : ContinuousOn a Ω.carrier) :
    ContinuousOn (tiltingOpS C a) Ω.carrier := continuousOn_tiltingOpT C.symm ha

/-- Tower and Fubini duality identity for `tiltingOpT` and `tiltingOpS` on bounded measurable
functions. -/
theorem integral_tiltingOp_duality {a b : Euclid d → ℝ}
    (ha_meas : AEStronglyMeasurable a Ω.vol) (hb_meas : AEStronglyMeasurable b Ω.vol)
    {Ma Mb : ℝ} (ha_bdd : ∀ x ∈ Ω.carrier, |a x| ≤ Ma) (hb_bdd : ∀ y ∈ Ω.carrier, |b y| ≤ Mb) :
    (∫ x in Ω.carrier, a x * tiltingOpT C b x * C.μ x =
        ∫ z in Ω.carrier ×ˢ Ω.carrier, a z.1 * b z.2 * C.π z) ∧
      (∫ z in Ω.carrier ×ˢ Ω.carrier, a z.1 * b z.2 * C.π z =
        ∫ y in Ω.carrier, tiltingOpS C a y * b y * C.ν y) := by
  obtain ⟨Kπ, hKπ⟩ := (Ω.isCompact.prod Ω.isCompact).exists_bound_of_continuousOn C.π_cont
  have hprod_int : Integrable (fun z : Euclid d × Euclid d ↦ a z.1 * b z.2 * C.π z)
      (Ω.vol.prod Ω.vol) := by
    have hm1 : AEStronglyMeasurable (fun z : Euclid d × Euclid d ↦ a z.1) (Ω.vol.prod Ω.vol) :=
      ha_meas.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst (ν := Ω.vol))
    have hm2 : AEStronglyMeasurable (fun z : Euclid d × Euclid d ↦ b z.2) (Ω.vol.prod Ω.vol) :=
      hb_meas.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd (μ := Ω.vol))
    have hmπ : AEStronglyMeasurable C.π (Ω.vol.prod Ω.vol) := by
      rw [← volume_restrict_prod_eq]
      exact C.π_cont.aestronglyMeasurable (Ω.measurableSet.prod Ω.measurableSet)
    refine Integrable.of_bound ((hm1.mul hm2).mul hmπ) (max Ma 0 * max Mb 0 * max Kπ 0) ?_
    rw [← volume_restrict_prod_eq]
    filter_upwards [ae_restrict_mem (Ω.measurableSet.prod Ω.measurableSet)] with z hz
    have hKz : |C.π z| ≤ Kπ := by rw [← Real.norm_eq_abs]; exact hKπ z hz
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul ((ha_bdd z.1 hz.1).trans (le_max_left Ma 0))
        ((hb_bdd z.2 hz.2).trans (le_max_left Mb 0)) (abs_nonneg _) (le_max_right Ma 0))
      (hKz.trans (le_max_left Kπ 0)) (abs_nonneg _)
      (mul_nonneg (le_max_right Ma 0) (le_max_right Mb 0))
  refine ⟨?_, ?_⟩
  · rw [volume_restrict_prod_eq, integral_prod _ hprod_int]
    refine setIntegral_congr_fun Ω.measurableSet fun x hx ↦ ?_
    rw [tiltingOpT, ← integral_const_mul, ← integral_mul_const]
    exact setIntegral_congr_fun Ω.measurableSet fun y _ ↦ by
      simp only [condYGivenX]; field_simp [(C.μ_pos x hx).ne']
  · rw [volume_restrict_prod_eq, integral_prod_symm _ hprod_int]
    refine setIntegral_congr_fun Ω.measurableSet fun y hy ↦ ?_
    rw [tiltingOpS, ← integral_mul_const, ← integral_mul_const]
    exact setIntegral_congr_fun Ω.measurableSet fun x _ ↦ by
      simp only [condXGivenY]; field_simp [(C.ν_pos y hy).ne']

/-- Tower and Fubini duality identity for `tiltingOpT` and `tiltingOpS` on continuous functions. -/
theorem integral_tiltingOp_duality_continuousOn {a b : Euclid d → ℝ}
    (ha : ContinuousOn a Ω.carrier) (hb : ContinuousOn b Ω.carrier) :
    (∫ x in Ω.carrier, a x * tiltingOpT C b x * C.μ x =
        ∫ z in Ω.carrier ×ˢ Ω.carrier, a z.1 * b z.2 * C.π z) ∧
      (∫ z in Ω.carrier ×ˢ Ω.carrier, a z.1 * b z.2 * C.π z =
        ∫ y in Ω.carrier, tiltingOpS C a y * b y * C.ν y) := by
  obtain ⟨Ma, hMa⟩ := Ω.isCompact.exists_bound_of_continuousOn ha
  obtain ⟨Mb, hMb⟩ := Ω.isCompact.exists_bound_of_continuousOn hb
  exact integral_tiltingOp_duality C (ha.aestronglyMeasurable Ω.measurableSet)
    (hb.aestronglyMeasurable Ω.measurableSet)
    (fun x hx ↦ by rw [← Real.norm_eq_abs]; exact hMa x hx)
    (fun y hy ↦ by rw [← Real.norm_eq_abs]; exact hMb y hy)

/-- Marginal expectation preservation `∫ (T b) μ = ∫ b ν` for bounded measurable `b`. -/
theorem integral_tiltingOpT_mul_μ {b : Euclid d → ℝ}
    (hb_meas : AEStronglyMeasurable b Ω.vol) {Mb : ℝ} (hb_bdd : ∀ y ∈ Ω.carrier, |b y| ≤ Mb) :
    ∫ x in Ω.carrier, tiltingOpT C b x * C.μ x = ∫ y in Ω.carrier, b y * C.ν y := by
  have h := integral_tiltingOp_duality C (a := fun _ ↦ 1) aestronglyMeasurable_const hb_meas
    (Ma := 1) (fun _ _ ↦ by norm_num) hb_bdd
  exact (setIntegral_congr_fun Ω.measurableSet fun x _ ↦ by ring).trans
    ((h.1.trans h.2).trans (setIntegral_congr_fun Ω.measurableSet fun y hy ↦ by
      rw [tiltingOpS_const C 1 hy, one_mul]))
/-- Marginal expectation preservation `∫ (S a) ν = ∫ a μ` for bounded measurable `a`. -/
theorem integral_tiltingOpS_mul_ν {a : Euclid d → ℝ}
    (ha_meas : AEStronglyMeasurable a Ω.vol) {Ma : ℝ} (ha_bdd : ∀ x ∈ Ω.carrier, |a x| ≤ Ma) :
    ∫ y in Ω.carrier, tiltingOpS C a y * C.ν y = ∫ x in Ω.carrier, a x * C.μ x :=
  integral_tiltingOpT_mul_μ C.symm ha_meas ha_bdd

/-- Deflated conditional expectation bound `|(T b)(x) - α ∫ b ν| ≤ (1 - α) B` under Doeblin
minorization `α * ν(y) ≤ π(y | x)`. -/
lemma abs_deflated_tiltingOpT_le {α : ℝ}
    (hmin : ∀ x ∈ Ω.carrier, ∀ y ∈ Ω.carrier, α * C.ν y ≤ condYGivenX C x y)
    {b : Euclid d → ℝ} (hb_meas : AEStronglyMeasurable b Ω.vol)
    {B : ℝ} (hb_bdd : ∀ y ∈ Ω.carrier, |b y| ≤ B) {x : Euclid d}
    (hx : x ∈ Ω.carrier) :
    |tiltingOpT C b x - α * ∫ y in Ω.carrier, b y * C.ν y| ≤ (1 - α) * B := by
  have hint1 : IntegrableOn (fun y ↦ b y * condYGivenX C x y) Ω.carrier volume :=
    integrable_mul_contOn hb_meas hb_bdd (continuousOn_condYGivenX_snd C hx)
  have hint_ν : IntegrableOn (fun y ↦ b y * C.ν y) Ω.carrier volume :=
    integrable_mul_contOn hb_meas hb_bdd C.ν_cont
  have heq : (fun y ↦ b y * (condYGivenX C x y - α * C.ν y)) =
      fun y ↦ b y * condYGivenX C x y - α * (b y * C.ν y) := by ext y; ring
  have hsplit : tiltingOpT C b x - α * ∫ y in Ω.carrier, b y * C.ν y =
      ∫ y in Ω.carrier, b y * (condYGivenX C x y - α * C.ν y) := by
    rw [heq, integral_sub hint1 (hint_ν.const_mul α), integral_const_mul, tiltingOpT]
  have hrem_int : IntegrableOn (fun y ↦ condYGivenX C x y - α * C.ν y) Ω.carrier volume :=
    ((continuousOn_condYGivenX_snd C hx).integrableOn_compact Ω.isCompact).sub
      (C.integrable_ν.const_mul α)
  have hrem_mass : ∫ y in Ω.carrier, (condYGivenX C x y - α * C.ν y) = 1 - α := by
    rw [integral_sub ((continuousOn_condYGivenX_snd C hx).integrableOn_compact Ω.isCompact)
      (C.integrable_ν.const_mul α), integral_condYGivenX_eq_one C hx, integral_const_mul,
      C.ν_mass_one, mul_one]
  have hint_diff : IntegrableOn (fun y ↦ b y * (condYGivenX C x y - α * C.ν y))
      Ω.carrier volume := by rw [heq]; exact hint1.sub (hint_ν.const_mul α)
  rw [hsplit]
  calc |∫ y in Ω.carrier, b y * (condYGivenX C x y - α * C.ν y)|
      ≤ ∫ y in Ω.carrier, |b y * (condYGivenX C x y - α * C.ν y)| := abs_integral_le_integral_abs
    _ ≤ ∫ y in Ω.carrier, B * (condYGivenX C x y - α * C.ν y) :=
        setIntegral_mono_on hint_diff.abs (hrem_int.const_mul _) Ω.measurableSet fun y hy ↦ by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hmin x hx y hy))]
          exact mul_le_mul_of_nonneg_right (hb_bdd y hy) (sub_nonneg.mpr (hmin x hx y hy))
    _ = (1 - α) * B := by rw [integral_const_mul, hrem_mass, mul_comm]

/-- `L^∞` non-expansiveness of `tiltingOpT C` on bounded measurable functions on `Ω.carrier`. -/
theorem supNormOn_tiltingOpT_le {b : Euclid d → ℝ} (hb_meas : AEStronglyMeasurable b Ω.vol)
    {M : ℝ} (hb_bdd : ∀ y ∈ Ω.carrier, |b y| ≤ M) :
    supNormOn Ω.carrier (tiltingOpT C b) ≤ supNormOn Ω.carrier b := by
  have hbdd_set : BddAbove ((fun y ↦ ‖b y‖) '' Ω.carrier) :=
    ⟨M, fun _ ⟨y, hy, hr⟩ ↦ hr ▸ by dsimp only; rw [Real.norm_eq_abs]; exact hb_bdd y hy⟩
  refine supNormOn_le_of_forall_le (supNormOn_nonneg Ω.carrier b) fun x hx ↦ ?_
  have h := abs_deflated_tiltingOpT_le C (α := 0) (B := supNormOn Ω.carrier b)
    (fun u hu v hv ↦ by rw [zero_mul]; exact (condYGivenX_pos C hu hv).le) hb_meas
    (fun y hy ↦ by
      rw [← Real.norm_eq_abs]
      exact (le_csSup hbdd_set ⟨y, hy, rfl⟩).trans_eq (supNormOn_def Ω.carrier b).symm) hx
  rwa [zero_mul, sub_zero, sub_zero, one_mul, ← Real.norm_eq_abs] at h

/-- `L^∞` non-expansiveness of `tiltingOpS C` on bounded measurable functions on `Ω.carrier`. -/
theorem supNormOn_tiltingOpS_le {a : Euclid d → ℝ} (ha_meas : AEStronglyMeasurable a Ω.vol)
    {M : ℝ} (ha_bdd : ∀ x ∈ Ω.carrier, |a x| ≤ M) :
    supNormOn Ω.carrier (tiltingOpS C a) ≤ supNormOn Ω.carrier a :=
  supNormOn_tiltingOpT_le C.symm ha_meas ha_bdd

/-- Centered `L^∞` Doeblin contraction bound from a minorization constant `α ∈ (0, 1]`. -/
theorem supNormOn_tiltingOpT_le_of_minorization {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hmin : ∀ x ∈ Ω.carrier, ∀ y ∈ Ω.carrier, α * C.ν y ≤ condYGivenX C x y)
    {b : Euclid d → ℝ} (hb_meas : AEStronglyMeasurable b Ω.vol)
    {M : ℝ} (hb_bdd : ∀ y ∈ Ω.carrier, |b y| ≤ M)
    (hb_cent : ∫ y in Ω.carrier, b y * C.ν y = 0) :
    supNormOn Ω.carrier (tiltingOpT C b) ≤ (1 - α) * supNormOn Ω.carrier b ∧
      supNormOn Ω.carrier (tiltingOpS C (tiltingOpT C b)) ≤ (1 - α) * supNormOn Ω.carrier b := by
  have hbdd_set : BddAbove ((fun y ↦ ‖b y‖) '' Ω.carrier) :=
    ⟨M, fun _ ⟨y, hy, hr⟩ ↦ hr ▸ by dsimp only; rw [Real.norm_eq_abs]; exact hb_bdd y hy⟩
  have hT : supNormOn Ω.carrier (tiltingOpT C b) ≤ (1 - α) * supNormOn Ω.carrier b := by
    refine supNormOn_le_of_forall_le
      (mul_nonneg (sub_nonneg.mpr hα.2) (supNormOn_nonneg Ω.carrier b)) fun x hx ↦ ?_
    have h := abs_deflated_tiltingOpT_le C (B := supNormOn Ω.carrier b) hmin hb_meas
      (fun y hy ↦ by
        rw [← Real.norm_eq_abs]
        exact (le_csSup hbdd_set ⟨y, hy, rfl⟩).trans_eq (supNormOn_def Ω.carrier b).symm)
      hx
    rwa [hb_cent, mul_zero, sub_zero, ← Real.norm_eq_abs] at h
  refine ⟨hT, ?_⟩
  have hT_cont := continuousOn_tiltingOpT_of_bounded C hb_meas hb_bdd
  obtain ⟨MT, hMT⟩ := Ω.isCompact.exists_bound_of_continuousOn hT_cont
  exact (supNormOn_tiltingOpS_le C (hT_cont.aestronglyMeasurable Ω.measurableSet)
    fun x hx ↦ by rw [← Real.norm_eq_abs]; exact hMT x hx).trans hT

/-- **Doeblin minorization and centered contraction**: every `C : PositiveCouplingOn Ω` admits a
uniform minorization constant `α ∈ (0, 1]` satisfying `α ν(y) ≤ π(y | x)` and `α μ(x) ≤ π(x | y)`
on `Ω.carrier × Ω.carrier`, under which `tiltingOpT C` and `tiltingOpS C ∘ tiltingOpT C` contract
every `ν`-centered bounded measurable function by `(1 - α)`. -/
theorem exists_doeblin_const :
    ∃ α ∈ Set.Ioc (0 : ℝ) 1,
      (∀ x ∈ Ω.carrier, ∀ y ∈ Ω.carrier,
        α * C.ν y ≤ condYGivenX C x y ∧ α * C.μ x ≤ condXGivenY C x y) ∧
      ∀ (b : Euclid d → ℝ) (M : ℝ),
        AEStronglyMeasurable b Ω.vol → (∀ y ∈ Ω.carrier, |b y| ≤ M) →
        (∫ y in Ω.carrier, b y * C.ν y = 0) →
        supNormOn Ω.carrier (tiltingOpT C b) ≤ (1 - α) * supNormOn Ω.carrier b ∧
          supNormOn Ω.carrier (tiltingOpS C (tiltingOpT C b)) ≤
            (1 - α) * supNormOn Ω.carrier b := by
  have hr_cont : ContinuousOn (fun z : Euclid d × Euclid d ↦ C.π z / (C.μ z.1 * C.ν z.2))
      (Ω.carrier ×ˢ Ω.carrier) :=
    C.π_cont.div ((fstOn Ω C.μ_cont).mul (sndOn Ω C.ν_cont))
      fun z hz ↦ mul_ne_zero (C.μ_pos z.1 hz.1).ne' (C.ν_pos z.2 hz.2).ne'
  obtain ⟨z₀, hz₀, hmin_z₀⟩ := (Ω.isCompact.prod Ω.isCompact).exists_isMinOn
    (Ω.nonempty.prod Ω.nonempty) hr_cont
  set α : ℝ := C.π z₀ / (C.μ z₀.1 * C.ν z₀.2)
  have hα_pos : 0 < α := div_pos (C.π_pos z₀.1 hz₀.1 z₀.2 hz₀.2)
    (mul_pos (C.μ_pos z₀.1 hz₀.1) (C.ν_pos z₀.2 hz₀.2))
  have hmin : ∀ x ∈ Ω.carrier, ∀ y ∈ Ω.carrier,
      α * C.ν y ≤ condYGivenX C x y ∧ α * C.μ x ≤ condXGivenY C x y := fun x hx y hy ↦ by
    have hle := (le_div_iff₀ (mul_pos (C.μ_pos x hx) (C.ν_pos y hy))).mp
      (isMinOn_iff.mp hmin_z₀ (x, y) ⟨hx, hy⟩)
    exact ⟨(le_div_iff₀ (C.μ_pos x hx)).mpr (by linarith),
      (le_div_iff₀ (C.ν_pos y hy)).mpr (by linarith)⟩
  have hα_le_one : α ≤ 1 := by
    obtain ⟨x₀, hx₀⟩ := Ω.nonempty
    have h1 : ∫ y in Ω.carrier, α * C.ν y ≤ ∫ y in Ω.carrier, condYGivenX C x₀ y :=
      setIntegral_mono_on (C.integrable_ν.const_mul α)
        ((continuousOn_condYGivenX_snd C hx₀).integrableOn_compact Ω.isCompact)
        Ω.measurableSet fun y hy ↦ (hmin x₀ hx₀ y hy).1
    rwa [integral_const_mul, C.ν_mass_one, mul_one, integral_condYGivenX_eq_one C hx₀] at h1
  exact ⟨α, ⟨hα_pos, hα_le_one⟩, hmin, fun b M hbm hbb hbc ↦
    supNormOn_tiltingOpT_le_of_minorization C ⟨hα_pos, hα_le_one⟩
      (fun x hx y hy ↦ (hmin x hx y hy).1) hbm hbb hbc⟩

end TiltingOperators

/-! ### 2. Alternating least-squares regressions and normal equations -/

section AltRegression
variable {d : ℕ} {Ω : CompactStateSpace d} (C : PositiveCouplingOn Ω)

/-- Alternating least-squares objective for `a`:
`L_A(a) = ∫_{Ω×Ω} (a(x) + b(y) - ζ(x))² π(x, y) d(x, y)`. -/
def altLossA (b ζ a : Euclid d → ℝ) : ℝ :=
  ∫ z in Ω.carrier ×ˢ Ω.carrier, (a z.1 + b z.2 - ζ z.1) ^ 2 * C.π z
/-- Unfolding identity for `altLossA`. -/
theorem altLossA_def (b ζ a : Euclid d → ℝ) :
    altLossA C b ζ a = ∫ z in Ω.carrier ×ˢ Ω.carrier, (a z.1 + b z.2 - ζ z.1) ^ 2 * C.π z := rfl
/-- Alternating least-squares objective for `b`:
`L_B(b) = ∫_{Ω×Ω} (a(x) + b(y) - η(y))² π(x, y) d(x, y)`. -/
def altLossB (a η b : Euclid d → ℝ) : ℝ :=
  ∫ z in Ω.carrier ×ˢ Ω.carrier, (a z.1 + b z.2 - η z.2) ^ 2 * C.π z
/-- Unfolding identity for `altLossB`. -/
theorem altLossB_def (a η b : Euclid d → ℝ) :
    altLossB C a η b = ∫ z in Ω.carrier ×ˢ Ω.carrier, (a z.1 + b z.2 - η z.2) ^ 2 * C.π z := rfl

private lemma altLossB_eq_altLossA_symm {a η b : Euclid d → ℝ}
    (ha : ContinuousOn a Ω.carrier) (hb : ContinuousOn b Ω.carrier)
    (hη : ContinuousOn η Ω.carrier) : altLossB C a η b = altLossA C.symm a η b := by
  rw [altLossB, ← setIntegral_prod_swap Ω (F := fun z ↦ (a z.1 + b z.2 - η z.2) ^ 2 * C.π z)
    (((((fstOn Ω ha).add (sndOn Ω hb)).sub (sndOn Ω hη)).pow 2).mul C.π_cont), altLossA]
  exact setIntegral_congr_fun (Ω.measurableSet.prod Ω.measurableSet) fun z _ ↦ by
    simp only [PositiveCouplingOn.symm, Prod.fst_swap, Prod.snd_swap]; ring

/-- **Orthogonal Pythagorean decomposition for `altLossA`**: for continuous `a, b, ζ` on
`Ω.carrier`, setting `a_opt(x) = ζ(x) - (T b)(x)` decomposes `altLossA C b ζ a` into
`altLossA C b ζ a_opt + ∫ x in Ω.carrier, (a x - a_opt x)² μ(x)`. -/
theorem altLossA_eq_opt_add_sq {a b ζ : Euclid d → ℝ}
    (ha : ContinuousOn a Ω.carrier) (hb : ContinuousOn b Ω.carrier)
    (hζ : ContinuousOn ζ Ω.carrier) :
    altLossA C b ζ a =
      altLossA C b ζ (fun x ↦ ζ x - tiltingOpT C b x) +
        ∫ x in Ω.carrier, (a x - (ζ x - tiltingOpT C b x)) ^ 2 * C.μ x := by
  set a_opt : Euclid d → ℝ := fun x ↦ ζ x - tiltingOpT C b x
  set δ : Euclid d → ℝ := fun x ↦ a x - a_opt x
  have ha_opt : ContinuousOn a_opt Ω.carrier := hζ.sub (continuousOn_tiltingOpT C hb)
  have hδ : ContinuousOn δ Ω.carrier := ha.sub ha_opt
  have h1 := intOn_prod Ω (F := fun z ↦ (a_opt z.1 + b z.2 - ζ z.1) ^ 2 * C.π z)
    (((((fstOn Ω ha_opt).add (sndOn Ω hb)).sub (fstOn Ω hζ)).pow 2).mul C.π_cont)
  have h2 := intOn_prod Ω (F := fun z ↦ δ z.1 ^ 2 * C.π z) (((fstOn Ω hδ).pow 2).mul C.π_cont)
  have h3 := intOn_prod Ω (F := fun z ↦ 2 * (δ z.1 * (b z.2 - tiltingOpT C b z.1) * C.π z))
    (continuousOn_const.mul (((fstOn Ω hδ).mul
      ((sndOn Ω hb).sub (fstOn Ω (continuousOn_tiltingOpT C hb)))).mul C.π_cont))
  have h12 : IntegrableOn
      (fun z : Euclid d × Euclid d ↦
        (a_opt z.1 + b z.2 - ζ z.1) ^ 2 * C.π z + δ z.1 ^ 2 * C.π z)
      (Ω.carrier ×ˢ Ω.carrier) volume := h1.add h2
  have hsplit : ∫ z in Ω.carrier ×ˢ Ω.carrier, (a z.1 + b z.2 - ζ z.1) ^ 2 * C.π z =
      (∫ z in Ω.carrier ×ˢ Ω.carrier, (a_opt z.1 + b z.2 - ζ z.1) ^ 2 * C.π z) +
      (∫ z in Ω.carrier ×ˢ Ω.carrier, δ z.1 ^ 2 * C.π z) +
      ∫ z in Ω.carrier ×ˢ Ω.carrier, 2 * (δ z.1 * (b z.2 - tiltingOpT C b z.1) * C.π z) := by
    have hfun : (fun z : Euclid d × Euclid d ↦ (a z.1 + b z.2 - ζ z.1) ^ 2 * C.π z) =
        fun z ↦ ((a_opt z.1 + b z.2 - ζ z.1) ^ 2 * C.π z + δ z.1 ^ 2 * C.π z) +
          2 * (δ z.1 * (b z.2 - tiltingOpT C b z.1) * C.π z) := by
      ext z; simp only [δ, a_opt]; ring
    rw [hfun, integral_add h12 h3, integral_add h1 h2]
  have hsq : ∫ z in Ω.carrier ×ˢ Ω.carrier, δ z.1 ^ 2 * C.π z =
      ∫ x in Ω.carrier, δ x ^ 2 * C.μ x := by
    have hd := (integral_tiltingOp_duality_continuousOn C
      (a := fun x ↦ δ x ^ 2) (b := fun _ ↦ 1) (hδ.pow 2) continuousOn_const).1
    exact (setIntegral_congr_fun (Ω.measurableSet.prod Ω.measurableSet) fun z _ ↦ by ring).trans
      (hd.symm.trans (setIntegral_congr_fun Ω.measurableSet fun x hx ↦ by
        rw [tiltingOpT_const C 1 hx, mul_one]))
  have hcross :
      ∫ z in Ω.carrier ×ˢ Ω.carrier, δ z.1 * (b z.2 - tiltingOpT C b z.1) * C.π z = 0 := by
    have hc1 := intOn_prod Ω (F := fun z ↦ δ z.1 * b z.2 * C.π z)
      (((fstOn Ω hδ).mul (sndOn Ω hb)).mul C.π_cont)
    have hc2 := intOn_prod Ω (F := fun z ↦ (δ z.1 * tiltingOpT C b z.1) * (1 : ℝ) * C.π z)
      (((fstOn Ω (hδ.mul (continuousOn_tiltingOpT C hb))).mul continuousOn_const).mul C.π_cont)
    have hf : (fun z : Euclid d × Euclid d ↦ δ z.1 * (b z.2 - tiltingOpT C b z.1) * C.π z) =
        fun z ↦ δ z.1 * b z.2 * C.π z - (δ z.1 * tiltingOpT C b z.1) * (1 : ℝ) * C.π z := by
      ext z; ring
    rw [hf, integral_sub hc1 hc2, ← (integral_tiltingOp_duality_continuousOn C hδ hb).1,
      ← (integral_tiltingOp_duality_continuousOn C (a := fun x ↦ δ x * tiltingOpT C b x)
        (b := fun _ ↦ 1) (hδ.mul (continuousOn_tiltingOpT C hb)) continuousOn_const).1]
    have heq1 :
        ∫ x in Ω.carrier, δ x * tiltingOpT C b x * tiltingOpT C (fun _ ↦ 1) x * C.μ x =
        ∫ x in Ω.carrier, δ x * tiltingOpT C b x * C.μ x :=
      setIntegral_congr_fun Ω.measurableSet fun x hx ↦ by rw [tiltingOpT_const C 1 hx, mul_one]
    rw [heq1, sub_self]
  rw [altLossA, altLossA, hsplit, hsq, integral_const_mul, hcross, mul_zero, add_zero]

/-- **Orthogonal Pythagorean decomposition for `altLossB`**: for continuous `a, b, η` on
`Ω.carrier`, setting `b_opt(y) = η(y) - (S a)(y)` decomposes `altLossB C a η b` into
`altLossB C a η b_opt + ∫ y in Ω.carrier, (b y - b_opt y)² ν(y)`. -/
theorem altLossB_eq_opt_add_sq {a b η : Euclid d → ℝ}
    (ha : ContinuousOn a Ω.carrier) (hb : ContinuousOn b Ω.carrier)
    (hη : ContinuousOn η Ω.carrier) :
    altLossB C a η b =
      altLossB C a η (fun y ↦ η y - tiltingOpS C a y) +
        ∫ y in Ω.carrier, (b y - (η y - tiltingOpS C a y)) ^ 2 * C.ν y := by
  rw [altLossB_eq_altLossA_symm C ha hb hη,
    altLossB_eq_altLossA_symm C (b := fun y ↦ η y - tiltingOpS C a y) ha
      (hη.sub (continuousOn_tiltingOpS C ha)) hη]
  exact altLossA_eq_opt_add_sq C.symm hb ha hη

/-- **Equivalence between `altLossA` minimization and the first normal equation**. -/
theorem altLossA_minimal_iff_normal_eq {a_star b ζ : Euclid d → ℝ}
    (ha_star : ContinuousOn a_star Ω.carrier) (hb : ContinuousOn b Ω.carrier)
    (hζ : ContinuousOn ζ Ω.carrier) :
    (∀ a : Euclid d → ℝ, ContinuousOn a Ω.carrier → altLossA C b ζ a_star ≤ altLossA C b ζ a) ↔
      ∀ x ∈ Ω.carrier, a_star x + tiltingOpT C b x = ζ x := by
  set a_opt : Euclid d → ℝ := fun x ↦ ζ x - tiltingOpT C b x
  have ha_opt : ContinuousOn a_opt Ω.carrier := hζ.sub (continuousOn_tiltingOpT C hb)
  constructor
  · intro hmin x hx
    have hle := hmin a_opt ha_opt
    rw [altLossA_eq_opt_add_sq C ha_star hb hζ] at hle
    have hnonpos : ∫ z in Ω.carrier, (a_star z - a_opt z) ^ 2 * C.μ z ≤ 0 := by linarith
    have hzero := eqOn_zero_of_setIntegral_nonpos (μ := volume)
      Ω.isCompact Ω.convex Ω.interior_nonempty (((ha_star.sub ha_opt).pow 2).mul C.μ_cont)
      (fun z hz ↦ mul_nonneg (sq_nonneg _) (C.μ_pos z hz).le) hnonpos x hx
    have hsub : a_star x - a_opt x = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_right (C.μ_pos x hx).ne')
    dsimp only [a_opt] at hsub; linarith
  · intro heq a ha
    have heq_loss : altLossA C b ζ a_star = altLossA C b ζ a_opt :=
      setIntegral_congr_fun (Ω.measurableSet.prod Ω.measurableSet) fun z hz ↦ by
        rw [show a_star z.1 = a_opt z.1 by have := heq z.1 hz.1; dsimp only [a_opt]; linarith]
    rw [heq_loss, altLossA_eq_opt_add_sq C ha hb hζ]
    linarith [setIntegral_nonneg (μ := volume) Ω.measurableSet fun x hx ↦
      mul_nonneg (sq_nonneg (a x - a_opt x)) (C.μ_pos x hx).le]

/-- **Equivalence between `altLossB` minimization and the second normal equation**. -/
theorem altLossB_minimal_iff_normal_eq {a b_star η : Euclid d → ℝ}
    (ha : ContinuousOn a Ω.carrier) (hb_star : ContinuousOn b_star Ω.carrier)
    (hη : ContinuousOn η Ω.carrier) :
    (∀ b : Euclid d → ℝ, ContinuousOn b Ω.carrier → altLossB C a η b_star ≤ altLossB C a η b) ↔
      ∀ y ∈ Ω.carrier, b_star y + tiltingOpS C a y = η y := by
  have heq : (∀ b : Euclid d → ℝ, ContinuousOn b Ω.carrier →
      altLossB C a η b_star ≤ altLossB C a η b) ↔
      ∀ b : Euclid d → ℝ, ContinuousOn b Ω.carrier →
        altLossA C.symm a η b_star ≤ altLossA C.symm a η b :=
    forall_congr' fun b ↦ imp_congr_right fun hb ↦ by
      rw [altLossB_eq_altLossA_symm C ha hb_star hη, altLossB_eq_altLossA_symm C ha hb hη]
  rw [heq]; exact altLossA_minimal_iff_normal_eq C.symm hb_star ha hη

end AltRegression

/-! ### 3. Zero-flux divergence vanishing and integration by parts (`C¹` and Lipschitz) -/

private abbrev stdVec {d : ℕ} (i : Fin d) : Euclid d := EuclideanSpace.single i (1 : ℝ)
private lemma norm_stdVec_one {d : ℕ} (i : Fin d) : ‖stdVec i‖ = 1 := by
  simp [stdVec, EuclideanSpace.single, PiLp.norm_single]

/-- Continuity of `divergence u` for any `C¹` vector field `u : Euclid d → Euclid d`. -/
lemma continuous_divergence_of_c1 {d : ℕ} {u : Euclid d → Euclid d}
    (hu : ContDiff ℝ 1 u) : Continuous (divergence u) := by
  rw [funext (divergence_eq_sum_single u)]
  exact continuous_finsetSum _ fun i _ ↦
    continuous_const.inner ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const)

private lemma smul_real_mem_tangentConeAt {d : ℕ} {S : Set (Euclid d)} {x v : Euclid d}
    (hv : v ∈ tangentConeAt ℝ≥0 S x ∧ -v ∈ tangentConeAt ℝ≥0 S x) (c : ℝ) :
    c • v ∈ tangentConeAt ℝ≥0 S x ∧ -(c • v) ∈ tangentConeAt ℝ≥0 S x := by
  have haux (r : ℝ) : r • v ∈ tangentConeAt ℝ≥0 S x := by
    rcases le_or_gt 0 r with hr | hr
    · have h1 := ODE.smul_mem_tangentConeAt hv.1 (Real.toNNReal r)
      rwa [NNReal.smul_def, Real.coe_toNNReal r hr] at h1
    · have h1 := ODE.smul_mem_tangentConeAt hv.2 (Real.toNNReal (-r))
      rwa [NNReal.smul_def, Real.coe_toNNReal (-r) (by linarith), smul_neg, neg_smul, neg_neg] at h1
  exact ⟨haux c, by rw [← neg_smul]; exact haux (-c)⟩

private lemma hasDerivAt_matrix_det_at {d : ℕ} {M : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {A : Matrix (Fin d) (Fin d) ℝ} {s₀ : ℝ}
    (hderiv : ∀ i j : Fin d, HasDerivAt (fun s ↦ M s i j) (A i j) s₀) :
    HasDerivAt (fun s ↦ Matrix.det (M s))
      (∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) *
        ∑ j : Fin d, (∏ i ∈ Finset.univ.erase j, M s₀ (σ i) i) * A (σ j) j) s₀ := by
  have hfun : (fun s ↦ Matrix.det (M s)) = fun s ↦
      ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, M s (σ i) i := by
    ext s; rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  refine HasDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin d)))) fun σ _ ↦ ?_
  have hprod := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin d)))
    fun i _ ↦ hderiv (σ i) i
  simp only [smul_eq_mul] at hprod
  have hmul := (hasDerivAt_const s₀ (Equiv.Perm.sign σ : ℝ)).mul hprod
  rwa [zero_mul, zero_add] at hmul

private lemma perm_eq_one_of_forall_ne {d : ℕ} {σ : Equiv.Perm (Fin d)} (j : Fin d)
    (h : ∀ i : Fin d, i ≠ j → σ i = i) : σ = 1 := by
  refine Equiv.ext fun i ↦ ?_; simp only [Equiv.Perm.one_apply]
  by_cases hij : i = j
  · subst hij; by_contra hne; exact hne (σ.injective (h (σ i) hne))
  · exact h i hij

private lemma det_deriv_at_id_eq_trace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) *
      ∑ j : Fin d, (∏ i ∈ Finset.univ.erase j, (1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i) *
        A (σ j) j) = ∑ j : Fin d, A j j := by
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
  · have hsign : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin d)) : ℤ) : ℝ) = 1 := by simp
    rw [hsign, one_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hp : (∏ i ∈ Finset.univ.erase j,
        (1 : Matrix (Fin d) (Fin d) ℝ) ((1 : Equiv.Perm (Fin d)) i) i) = 1 :=
      Finset.prod_eq_one fun i _ ↦ Matrix.one_apply_eq i
    rw [hp, one_mul]; rfl
  · intro σ _ hσ1
    suffices hsum : (∑ j : Fin d,
        (∏ i ∈ Finset.univ.erase j, (1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i) * A (σ j) j) = 0 by
      rw [hsum, mul_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hex : ∃ i : Fin d, i ≠ j ∧ σ i ≠ i := by
      by_contra hall; push Not at hall; exact hσ1 (perm_eq_one_of_forall_ne j hall)
    obtain ⟨i₀, hi₀j, hσi₀⟩ := hex
    have hp0 : (∏ i ∈ Finset.univ.erase j, (1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi₀j, Finset.mem_univ i₀⟩)
        (Matrix.one_apply_ne hσi₀)
    rw [hp0, zero_mul]
  · intro h1; exact absurd (Finset.mem_univ _) h1

section AutoFlow
private def autoField {d : ℕ} (w' : Euclid d → Euclid d) : ℝ → Euclid d → Euclid d :=
  fun _ y ↦ w' y
private def autoFlow {d : ℕ} (w' : Euclid d → Euclid d) (s : ℝ) (x : Euclid d) : Euclid d :=
  ODE.nonautFlow (autoField w') (-2) 2 0 x s
private def autoFlowJacDet {d : ℕ} (w' : Euclid d → Euclid d) (s : ℝ) (x : Euclid d) : ℝ :=
  ((fderiv ℝ (autoFlow w' s) x).toLinearMap).det

private lemma autoField_cont {d : ℕ} {w' : Euclid d → Euclid d} (hw' : ContDiff ℝ 1 w') :
    ContinuousOn (uncurry (autoField w')) (Icc (-2 : ℝ) 2 ×ˢ univ) :=
  (hw'.continuous.comp continuous_snd).continuousOn
private lemma autoField_lip {d : ℕ} {L : ℝ≥0} {w' : Euclid d → Euclid d} (hL : LipschitzWith L w') :
    ∀ τ ∈ Icc (-2 : ℝ) 2, ∀ y z, ‖autoField w' τ y - autoField w' τ z‖ ≤ (L : ℝ) * ‖y - z‖ :=
  fun _ _ y z ↦ by
    dsimp only [autoField]; rw [← dist_eq_norm, ← dist_eq_norm]; exact hL.dist_le_mul y z

private lemma autoFlow_contDiff {d : ℕ} {L : ℝ≥0} {w' : Euclid d → Euclid d}
    (hw' : ContDiff ℝ 1 w') (hL : LipschitzWith L w') {s : ℝ} (hs : s ∈ Icc (-2 : ℝ) 2) :
    ContDiff ℝ 1 (autoFlow w' s) := by
  have h := ODE.contDiff_nonautFlow (n := 0) (by norm_num : (0 : ℝ) ∈ Icc (-2 : ℝ) 2) hs
    (fun _ _ ↦ by rw [WithTop.coe_zero, zero_add]; exact hw')
    (fun k hk ↦ ((hw'.continuous_iteratedFDeriv (by exact_mod_cast hk)).comp
      continuous_snd).continuousOn) (autoField_lip hL)
  rwa [WithTop.coe_zero, zero_add] at h

private def autoFlowPath {d : ℕ} {L : ℝ≥0} {w' : Euclid d → Euclid d}
    (hw' : ContDiff ℝ 1 w') (hL : LipschitzWith L w') (y : Euclid d) :
    C(Icc (-2 : ℝ) 2, Euclid d) :=
  ⟨fun t : Icc (-2 : ℝ) 2 ↦ autoFlow w' t y,
    (ODE.continuousOn_nonautFlow (by norm_num) (autoField_cont hw') (autoField_lip hL)
      y).comp_continuous (continuous_subtype_val (p := (· ∈ Icc (-2 : ℝ) 2))) fun t ↦ t.2⟩

private lemma autoFlowPath_contDiff {d : ℕ} {L : ℝ≥0} {w' : Euclid d → Euclid d}
    (hw' : ContDiff ℝ 1 w') (hL : LipschitzWith L w') :
    ContDiff ℝ 1 (autoFlowPath hw' hL) := by
  have h := ODE.contDiff_nonautFlow_path (n := 0) (by norm_num : (0 : ℝ) ∈ Icc (-2 : ℝ) 2)
    (autoField_cont hw') (fun _ _ ↦ by rw [WithTop.coe_zero, zero_add]; exact hw')
    (fun k hk ↦ ((hw'.continuous_iteratedFDeriv (by exact_mod_cast hk)).comp
      continuous_snd).continuousOn) (autoField_lip hL)
  rwa [WithTop.coe_zero, zero_add] at h

private lemma eval_fderiv_autoFlowPath {d : ℕ} {L : ℝ≥0} {w' : Euclid d → Euclid d}
    (hw' : ContDiff ℝ 1 w') (hL : LipschitzWith L w') (τ : Icc (-2 : ℝ) 2) (x v : Euclid d) :
    fderiv ℝ (autoFlow w' τ) x v = (fderiv ℝ (autoFlowPath hw' hL) x v) τ := by
  have hcomp : autoFlow w' τ =
      (ContinuousMap.evalCLM (R := ℝ) τ : C(Icc (-2 : ℝ) 2, Euclid d) →L[ℝ] Euclid d) ∘
        autoFlowPath hw' hL := rfl
  rw [hcomp, ((ContinuousMap.evalCLM (R := ℝ) τ).hasFDerivAt.comp x
    ((autoFlowPath_contDiff hw' hL).differentiable one_ne_zero x).hasFDerivAt).fderiv]; rfl

private lemma nonautFlow_auto_mem_carrier {d : ℕ} (Ω : CompactStateSpace d)
    {L : ℝ≥0} {w' : Euclid d → Euclid d} (hw' : ContDiff ℝ 1 w') (hL : LipschitzWith L w')
    (htan : ∀ x ∈ Ω.carrier, w' x ∈ tangentConeAt ℝ≥0 Ω.carrier x ∧
      -w' x ∈ tangentConeAt ℝ≥0 Ω.carrier x)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (-1 : ℝ) 1) (ht₂ : t₂ ∈ Icc (-1 : ℝ) 1)
    {x : Euclid d} (hx : x ∈ Ω.carrier) :
    ODE.nonautFlow (autoField w') (-2) 2 t₁ x t₂ ∈ Ω.carrier := by
  have ht₁' : t₁ ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
  rcases le_or_gt t₁ t₂ with hle | hlt
  · let γ : ℝ → Euclid d := fun r ↦ ODE.nonautFlow (autoField w') (-2) 2 t₁ x (t₁ + r)
    have hγ0 : γ 0 ∈ Ω.carrier := by
      dsimp only [γ]; rw [add_zero, ODE.nonautFlow_init _ ht₁']; exact hx
    have hγ_deriv : ∀ r ∈ Icc 0 (t₂ - t₁), HasDerivAt γ (w' (γ r)) r := fun r hr ↦ by
      have hd1 := ODE.hasDerivAt_nonautFlow (t := t₁ + r) ht₁' (autoField_cont hw')
        (autoField_lip hL) x ⟨by linarith [ht₁.1, hr.1], by linarith [ht₂.2, hr.2]⟩
      have hdc := hd1.scomp r ((hasDerivAt_id r).const_add t₁)
      rw [one_smul] at hdc; exact hdc
    have hmem := ODE.nagumo_viability Ω.isCompact.isClosed hL (fun y hy ↦ (htan y hy).1)
      hγ0 hγ_deriv (t₂ - t₁) ⟨sub_nonneg.mpr hle, le_rfl⟩
    dsimp only [γ] at hmem; rwa [add_sub_cancel] at hmem
  · let γ : ℝ → Euclid d := fun r ↦ ODE.nonautFlow (autoField w') (-2) 2 t₁ x (t₁ - r)
    have hγ0 : γ 0 ∈ Ω.carrier := by
      dsimp only [γ]; rw [sub_zero, ODE.nonautFlow_init _ ht₁']; exact hx
    have hγ_deriv : ∀ r ∈ Icc 0 (t₁ - t₂), HasDerivAt γ (-w' (γ r)) r := fun r hr ↦ by
      have hd1 := ODE.hasDerivAt_nonautFlow (t := t₁ - r) ht₁' (autoField_cont hw')
        (autoField_lip hL) x ⟨by linarith [ht₂.1, hr.2], by linarith [ht₁.2, hr.1]⟩
      have hd2 : HasDerivAt (fun s : ℝ ↦ t₁ - s) (-1 : ℝ) r := by
        have h0 := (hasDerivAt_const r t₁).sub (hasDerivAt_id r)
        rw [zero_sub] at h0; exact h0
      have hdc := hd1.scomp r hd2
      rw [neg_one_smul] at hdc; exact hdc
    have hmem := ODE.nagumo_viability Ω.isCompact.isClosed hL.neg (fun y hy ↦ (htan y hy).2)
      hγ0 hγ_deriv (t₁ - t₂) ⟨sub_nonneg.mpr hlt.le, le_rfl⟩
    dsimp only [γ] at hmem; rwa [sub_sub_cancel] at hmem

private lemma hasDerivAt_fderiv_autoFlow {d : ℕ} {L : ℝ≥0} {w' : Euclid d → Euclid d}
    (hw' : ContDiff ℝ 1 w') (hL : LipschitzWith L w') (x v : Euclid d) :
    ∀ s ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun r ↦ fderiv ℝ (autoFlow w' r) x v)
        (fderiv ℝ w' (autoFlow w' s x) (fderiv ℝ (autoFlow w' s) x v)) s := by
  let I2 : Set ℝ := Icc (-2 : ℝ) 2
  have ht₀ : (0 : ℝ) ∈ I2 := by simp [I2]
  have hab : (-2 : ℝ) ≤ 2 := by norm_num
  let P := autoFlowPath hw' hL
  let rhs : ℝ → Euclid d := fun τ ↦
    fderiv ℝ w' (autoFlow w' (projIcc (-2) 2 hab τ) x) ((fderiv ℝ P x v) (projIcc (-2) 2 hab τ))
  have hrhs_cont : Continuous rhs :=
    ((hw'.continuous_fderiv one_ne_zero).comp
      ((P x).continuous.comp (continuous_projIcc (h := hab)))).clm_apply
      ((fderiv ℝ P x v).continuous.comp (continuous_projIcc (h := hab)))
  have hline (h : ℝ) : HasDerivAt (fun u : ℝ ↦ x + u • v) v h := by
    have h1 := ((hasDerivAt_id h).smul_const v).const_add x; rwa [one_smul] at h1
  have hint_eq : ∀ r ∈ Icc (-1 : ℝ) 1,
      fderiv ℝ (autoFlow w' r) x v = v + ∫ τ in (0 : ℝ)..r, rhs τ := by
    intro r hr
    have hr' : r ∈ I2 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hlhs : HasDerivAt (fun h : ℝ ↦ autoFlow w' r (x + h • v))
        (fderiv ℝ (autoFlow w' r) x v) 0 := by
      have hd1 := ((autoFlow_contDiff hw' hL hr').differentiable one_ne_zero x).hasFDerivAt
      have hd1' : HasFDerivAt (autoFlow w' r) (fderiv ℝ (autoFlow w' r) x) (x + (0 : ℝ) • v) := by
        rwa [zero_smul, add_zero]
      exact hd1'.comp_hasDerivAt 0 (hline 0)
    set B : ℝ := (L : ℝ) * (Real.exp ((L : ℝ) * 2) * ‖v‖)
    have hpar := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := ℝ) (μ := volume) (a := 0) (b := r) (s := univ) (x₀ := 0)
      (F := fun h τ ↦ w' (autoFlow w' τ (x + h • v)))
      (F' := fun h τ ↦ fderiv ℝ w' (autoFlow w' τ (x + h • v))
        (fderiv ℝ (autoFlow w' τ) (x + h • v) v))
      (bound := fun _ ↦ B) univ_mem
      (Eventually.of_forall fun h ↦ ((hw'.continuous.comp_continuousOn
        (ODE.continuousOn_nonautFlow ht₀ (autoField_cont hw') (autoField_lip hL)
          (x + h • v))).mono
          (uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₀ hr'))).aestronglyMeasurable
          measurableSet_uIoc)
      (((hw'.continuous.comp_continuousOn
        (ODE.continuousOn_nonautFlow ht₀ (autoField_cont hw') (autoField_lip hL) _)).mono
        (uIcc_subset_Icc ht₀ hr')).intervalIntegrable)
      ((hrhs_cont.continuousOn.aestronglyMeasurable measurableSet_uIoc).congr
        (ae_restrict_of_forall_mem measurableSet_uIoc fun τ hτ ↦ by
          have hτ' : τ ∈ I2 := uIcc_subset_Icc ht₀ hr' (uIoc_subset_uIcc hτ)
          simp only [P, rhs, zero_smul, add_zero, projIcc_of_mem hab hτ',
            ← eval_fderiv_autoFlowPath hw' hL ⟨τ, hτ'⟩]))
      (Eventually.of_forall fun τ hτ h _ ↦ by
        have hτ2 : τ ∈ I2 := uIcc_subset_Icc ht₀ hr' (uIoc_subset_uIcc hτ)
        have hn2 : ‖fderiv ℝ (autoFlow w' τ) (x + h • v) v‖ ≤ Real.exp ((L : ℝ) * 2) * ‖v‖ :=
          ((fderiv ℝ (autoFlow w' τ) (x + h • v)).le_opNorm v).trans (mul_le_mul_of_nonneg_right
            ((ODE.norm_fderiv_nonautFlow_le ht₀ hτ2
                (autoField_cont hw') (autoField_lip hL) _).trans
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                (by rw [sub_zero, abs_le]; exact hτ2) (NNReal.coe_nonneg L)))) (norm_nonneg v))
        exact ((fderiv ℝ w' (autoFlow w' τ (x + h • v))).le_opNorm _).trans
          (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hL)
            hn2 (norm_nonneg _) (NNReal.coe_nonneg L)))
      intervalIntegrable_const
      (Eventually.of_forall fun τ hτ h _ ↦ by
        have hτ2 : τ ∈ I2 := uIcc_subset_Icc ht₀ hr' (uIoc_subset_uIcc hτ)
        have hd_in := (((autoFlow_contDiff hw' hL hτ2).differentiable one_ne_zero
          (x + h • v)).hasFDerivAt).comp_hasDerivAt h (hline h)
        exact ((hw'.differentiable one_ne_zero
          (autoFlow w' τ (x + h • v))).hasFDerivAt).comp_hasDerivAt h hd_in)).2
    have hfg : (fun h : ℝ ↦ autoFlow w' r (x + h • v)) =
        fun h : ℝ ↦ (x + h • v) + ∫ τ in (0 : ℝ)..r, w' (autoFlow w' τ (x + h • v)) :=
      funext fun h ↦ ODE.nonautFlow_eq_integral ht₀ (autoField_cont hw') (autoField_lip hL)
        (x + h • v) hr'
    have hrhs_der : HasDerivAt (fun h : ℝ ↦ autoFlow w' r (x + h • v))
        (v + ∫ τ in (0 : ℝ)..r, fderiv ℝ w' (autoFlow w' τ (x + (0 : ℝ) • v))
          (fderiv ℝ (autoFlow w' τ) (x + (0 : ℝ) • v) v)) 0 := by
      rw [hfg]; exact (hline 0).add hpar
    rw [hlhs.unique hrhs_der]
    refine congrArg (v + ·) (intervalIntegral.integral_congr fun τ hτ ↦ ?_)
    have hτ2 : τ ∈ I2 := uIcc_subset_Icc ht₀ hr' hτ
    simp only [P, rhs, zero_smul, add_zero, projIcc_of_mem hab hτ2,
      ← eval_fderiv_autoFlowPath hw' hL ⟨τ, hτ2⟩]
  intro s hs
  have hs2 : s ∈ I2 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hprim : HasDerivAt (fun r ↦ v + ∫ τ in (0 : ℝ)..r, rhs τ) (rhs s) s :=
    (hrhs_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add v
  have hprim' : HasDerivAt (fun r ↦ v + ∫ τ in (0 : ℝ)..r, rhs τ)
      (fderiv ℝ w' (autoFlow w' s x) (fderiv ℝ (autoFlow w' s) x v)) s := by
    simpa only [P, rhs, projIcc_of_mem hab hs2,
      ← eval_fderiv_autoFlowPath hw' hL ⟨s, hs2⟩] using hprim
  exact hprim'.congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2) hint_eq)

private lemma jacDet_autoFlow_props {d : ℕ} (Ω : CompactStateSpace d) {L : ℝ≥0}
    {w' : Euclid d → Euclid d} (hw' : ContDiff ℝ 1 w') (hL : LipschitzWith L w') :
    ∃ J' : ℝ → Euclid d → ℝ, ∃ B_det : ℝ, 0 ≤ B_det ∧
      (∀ x, autoFlowJacDet w' 0 x = 1) ∧
      (∀ x, J' 0 x = divergence w' x) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, Continuous (autoFlowJacDet w' s)) ∧
      (∀ s ∈ Ioo (-1 : ℝ) 1, ∀ x ∈ Ω.carrier,
        HasDerivAt (fun r ↦ autoFlowJacDet w' r x) (J' s x) s ∧ |J' s x| ≤ B_det) := by
  let I2 : Set ℝ := Icc (-2 : ℝ) 2
  have ht₀ : (0 : ℝ) ∈ I2 := by simp [I2]
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let M : ℝ → Euclid d → Matrix (Fin d) (Fin d) ℝ :=
    fun s x ↦ LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (autoFlow w' s) x).toLinearMap
  let M' : ℝ → Euclid d → Matrix (Fin d) (Fin d) ℝ :=
    fun s x i j ↦ ⟪stdVec i, fderiv ℝ w' (autoFlow w' s x)
      (fderiv ℝ (autoFlow w' s) x (stdVec j))⟫_ℝ
  have hJ_eq (s : ℝ) (x : Euclid d) : autoFlowJacDet w' s x = Matrix.det (M s x) :=
    (LinearMap.det_toMatrix b.toBasis (fderiv ℝ (autoFlow w' s) x).toLinearMap).symm
  have hM_apply (s : ℝ) (x : Euclid d) (i j : Fin d) :
      M s x i j = ⟪stdVec i, fderiv ℝ (autoFlow w' s) x (stdVec j)⟫_ℝ := by
    simp [M, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply, b,
      EuclideanSpace.basisFun_apply]
  have hΦ0 : autoFlow w' 0 = id := funext fun y ↦ ODE.nonautFlow_init (autoField w') ht₀ y
  have hM_zero (x : Euclid d) : M 0 x = 1 := by
    dsimp only [M]; rw [hΦ0, fderiv_id]; exact LinearMap.toMatrix_id (v₁ := b.toBasis)
  let J' : ℝ → Euclid d → ℝ := fun s x ↦
    ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) *
      ∑ j : Fin d, (∏ i ∈ Finset.univ.erase j, M s x (σ i) i) * M' s x (σ j) j
  have hP_c1 := autoFlowPath_contDiff hw' hL
  let P := autoFlowPath hw' hL
  have hJ'_cont : ContinuousOn (uncurry J') (Icc (-1 : ℝ) 1 ×ˢ Ω.carrier) := by
    have hab : (-2 : ℝ) ≤ 2 := by norm_num
    let subI : ℝ × Euclid d → I2 := fun p ↦ projIcc (-2) 2 hab p.1
    have hsubI : Continuous subI := (continuous_projIcc (h := hab)).comp continuous_fst
    have hflow_c : Continuous fun p : ℝ × Euclid d ↦ P p.2 (subI p) :=
      continuous_eval.comp ((hP_c1.continuous.comp continuous_snd).prodMk hsubI)
    have hdf_c (j : Fin d) : Continuous fun p : ℝ × Euclid d ↦
        (fderiv ℝ P p.2 (stdVec j)) (subI p) :=
      continuous_eval.comp ((((hP_c1.continuous_fderiv one_ne_zero).comp continuous_snd).clm_apply
        continuous_const).prodMk hsubI)
    have hg_cont : Continuous fun p : ℝ × Euclid d ↦
        ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) *
          ∑ j : Fin d, (∏ i ∈ Finset.univ.erase j,
            ⟪stdVec (σ i), (fderiv ℝ P p.2 (stdVec i)) (subI p)⟫_ℝ) *
              ⟪stdVec (σ j), fderiv ℝ w' (P p.2 (subI p))
                ((fderiv ℝ P p.2 (stdVec j)) (subI p))⟫_ℝ :=
      continuous_finsetSum _ fun σ _ ↦ continuous_const.mul <| continuous_finsetSum _ fun j _ ↦
        (continuous_finsetProd _ fun i _ ↦ continuous_const.inner (hdf_c i)).mul
          (continuous_const.inner (((hw'.continuous_fderiv one_ne_zero).comp hflow_c).clm_apply
            (hdf_c j)))
    refine hg_cont.continuousOn.congr fun p hp ↦ ?_
    have hp2 : p.1 ∈ I2 := ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    have hproj : subI p = ⟨p.1, hp2⟩ := Subtype.ext (by dsimp [subI]; rw [projIcc_of_mem hab hp2])
    dsimp only [uncurry, J', M']
    refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ <| Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hproj]
    have hp_eq : (∏ i ∈ Finset.univ.erase j, M p.1 p.2 (σ i) i) =
        ∏ i ∈ Finset.univ.erase j, ⟪stdVec (σ i), (fderiv ℝ P p.2 (stdVec i)) ⟨p.1, hp2⟩⟫_ℝ :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [hM_apply, eval_fderiv_autoFlowPath hw' hL ⟨p.1, hp2⟩]
    rw [hp_eq, ← eval_fderiv_autoFlowPath hw' hL ⟨p.1, hp2⟩]; rfl
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc.prod Ω.isCompact).exists_bound_of_continuousOn hJ'_cont
  refine ⟨J', max B₀ 0, le_max_right _ _, fun x ↦ by simp [hJ_eq, hM_zero x], ?_, ?_, ?_⟩
  · intro x
    have h1 : J' 0 x = ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) *
        ∑ j : Fin d, (∏ i ∈ Finset.univ.erase j,
          (1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i) * M' 0 x (σ j) j :=
      Finset.sum_congr rfl fun σ _ ↦ congrArg _ <| Finset.sum_congr rfl fun j _ ↦
        congrArg (· * _) <| Finset.prod_congr rfl fun i _ ↦ by rw [hM_zero x]
    rw [h1, det_deriv_at_id_eq_trace, divergence_eq_sum_single]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [M', hΦ0]
  · intro s hs
    have hs2 : s ∈ I2 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hΦs_c1 := autoFlow_contDiff hw' hL hs2
    rw [funext (hJ_eq s)]
    exact Continuous.matrix_det (continuous_matrix fun i j ↦ by
      simp only [hM_apply]
      exact continuous_const.inner ((hΦs_c1.continuous_fderiv one_ne_zero).clm_apply
        continuous_const))
  · intro s hs x hx
    refine ⟨?_, ?_⟩
    · have hdet : HasDerivAt (fun r ↦ Matrix.det (M r x)) (J' s x) s :=
        hasDerivAt_matrix_det_at (A := M' s x) fun i j ↦ by
          simp only [hM_apply]
          have hd := (hasDerivAt_const s (stdVec i)).inner ℝ
            (hasDerivAt_fderiv_autoFlow hw' hL x (stdVec j) s hs)
          rwa [inner_zero_left, add_zero] at hd
      exact hdet.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ hJ_eq r x)
    · have hb_le : |J' s x| ≤ B₀ := by
        rw [← Real.norm_eq_abs]; exact hB₀ (s, x) ⟨⟨hs.1.le, hs.2.le⟩, hx⟩
      exact hb_le.trans (le_max_left _ _)

/-- **Zero-flux divergence theorem on `CompactStateSpace d`**: if `w : Euclid d → Euclid d` is `C¹`
and satisfies forward and backward Bouligand tangency `±w(x) ∈ tangentConeAt ℝ≥0 Ω.carrier x` along
`frontier Ω.carrier`, then `∫ x in Ω.carrier, divergence w x = 0`. -/
theorem integral_divergence_eq_zero_of_tangent {d : ℕ} (Ω : CompactStateSpace d)
    {w : Euclid d → Euclid d} (hw : ContDiff ℝ 1 w)
    (htan : ∀ x ∈ frontier Ω.carrier,
      w x ∈ tangentConeAt ℝ≥0 Ω.carrier x ∧ -w x ∈ tangentConeAt ℝ≥0 Ω.carrier x) :
    ∫ x in Ω.carrier, divergence w x = 0 := by
  obtain ⟨χ, hχ_smooth, -, hχ_one, hχ_cpt, -⟩ :=
    Ω.isCompact.exists_contDiff_cutoff isOpen_univ (subset_univ Ω.carrier)
  let w' : Euclid d → Euclid d := fun x ↦ χ x • w x
  have hw'_c1 : ContDiff ℝ 1 w' := (hχ_smooth.of_le (by simp)).smul hw
  obtain ⟨L, hL⟩ := hw'_c1.lipschitzWith_of_hasCompactSupport hχ_cpt.smul_right one_ne_zero
  have hw'_nhds : ∀ x ∈ Ω.carrier, w' =ᶠ[𝓝 x] w := fun x hx ↦ by
    filter_upwards [isOpen_interior.mem_nhds (hχ_one hx)] with y hy
    have h1 : χ y = 1 := interior_subset hy
    simp [w', h1]
  have htan' : ∀ x ∈ Ω.carrier,
      w' x ∈ tangentConeAt ℝ≥0 Ω.carrier x ∧ -w' x ∈ tangentConeAt ℝ≥0 Ω.carrier x := by
    have hfr_pos : ∀ x ∈ frontier Ω.carrier, w' x ∈ tangentConeAt ℝ≥0 Ω.carrier x :=
      fun x hx ↦ by
        rw [(hw'_nhds x (Ω.isCompact.isClosed.frontier_subset hx)).self_of_nhds]
        exact (htan x hx).1
    have hfr_neg : ∀ x ∈ frontier Ω.carrier, -w' x ∈ tangentConeAt ℝ≥0 Ω.carrier x :=
      fun x hx ↦ by
        rw [(hw'_nhds x (Ω.isCompact.isClosed.frontier_subset hx)).self_of_nhds]
        exact (htan x hx).2
    exact fun x hx ↦
      ⟨(ODE.forall_mem_tangentConeAt_iff_frontier Ω.isCompact.isClosed w').mpr hfr_pos x hx,
        (ODE.forall_mem_tangentConeAt_iff_frontier Ω.isCompact.isClosed (-w')).mpr hfr_neg x hx⟩
  obtain ⟨J', B_det, hB_nn, hJ0, hJ'0, hJ_cont, hJ_db⟩ := jacDet_autoFlow_props Ω hw'_c1 hL
  set δ : ℝ := min (1 / 2) (1 / (2 * (B_det + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hball_ioo {s : ℝ} (hs : s ∈ ball (0 : ℝ) δ) : s ∈ Ioo (-1 : ℝ) 1 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    have h := hs.trans_le (min_le_left _ _)
    exact ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩
  have hJ_pos : ∀ s ∈ ball (0 : ℝ) δ, ∀ x ∈ Ω.carrier, 0 < autoFlowJacDet w' s x :=
      fun s hs x hx ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    have hs_sub : Icc (min 0 s) (max 0 s) ⊆ Ioo (-1 : ℝ) 1 := fun r hr ↦ by
      have habs : |r| ≤ |s| := by
        rcases le_total 0 s with h0s | hs0
        · rw [min_eq_left h0s, max_eq_right h0s] at hr
          rw [abs_of_nonneg hr.1, abs_of_nonneg h0s]; exact hr.2
        · rw [min_eq_right hs0, max_eq_left hs0] at hr
          rw [abs_of_nonpos hr.2, abs_of_nonpos hs0]; linarith [hr.1]
      have hlt := habs.trans_lt (hs.trans_le (min_le_left _ _))
      exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
    have hmvt : ‖autoFlowJacDet w' s x - autoFlowJacDet w' 0 x‖ ≤ B_det * ‖s - 0‖ :=
      (convex_Icc (min 0 s) (max 0 s)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r hr ↦ (hJ_db r (hs_sub hr) x hx).1.hasDerivWithinAt)
        (fun r hr ↦ by rw [Real.norm_eq_abs]; exact (hJ_db r (hs_sub hr) x hx).2)
        ⟨min_le_left 0 s, le_max_left 0 s⟩ ⟨min_le_right 0 s, le_max_right 0 s⟩
    rw [hJ0 x, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt
    have hs_b : |s| < 1 / (2 * (B_det + 1)) := hs.trans_le (min_le_right _ _)
    have hlt_half : B_det * |s| < 1 / 2 := by
      calc B_det * |s|
          ≤ (B_det + 1) * |s| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg s)
        _ < (B_det + 1) * (1 / (2 * (B_det + 1))) := mul_lt_mul_of_pos_left hs_b (by linarith)
        _ = 1 / 2 := by field_simp
    linarith [(abs_le.mp hmvt).1]
  have ht₀ : (0 : ℝ) ∈ Icc (-2 : ℝ) 2 := by norm_num
  have hint_const : ∀ s ∈ ball (0 : ℝ) δ,
      ∫ x, autoFlowJacDet w' s x ∂Ω.vol = ∫ _x, (1 : ℝ) ∂Ω.vol := by
    intro s hs
    have hs1 : s ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self (hball_ioo hs)
    have hs2 : s ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [hs1.1], by linarith [hs1.2]⟩
    have hΦs_c1 := autoFlow_contDiff hw'_c1 hL hs2
    have himg : autoFlow w' s '' Ω.carrier = Ω.carrier := Subset.antisymm
      (by rintro _ ⟨x, hx, rfl⟩
          exact nonautFlow_auto_mem_carrier Ω hw'_c1 hL htan'
            ⟨by norm_num, by norm_num⟩ hs1 hx)
      (fun y hy ↦ ⟨ODE.nonautFlow (autoField w') (-2) 2 s y 0,
        nonautFlow_auto_mem_carrier Ω hw'_c1 hL htan' hs1 ⟨by norm_num, by norm_num⟩ hy,
        ODE.nonautFlow_inv hs2 ht₀ (autoField_cont hw'_c1) (autoField_lip hL) y⟩)
    have hinj : InjOn (autoFlow w' s) Ω.carrier := fun x₁ _ x₂ _ heq ↦ by
      rw [← ODE.nonautFlow_inv ht₀ hs2 (autoField_cont hw'_c1) (autoField_lip hL) x₁,
        ← ODE.nonautFlow_inv ht₀ hs2 (autoField_cont hw'_c1) (autoField_lip hL) x₂]
      exact congrArg (fun z ↦ ODE.nonautFlow (autoField w') (-2) 2 s z 0) heq
    have hjac := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
      Ω.measurableSet
      (fun x _ ↦ (hΦs_c1.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
      hinj (fun _ : Euclid d ↦ (1 : ℝ))
    rw [himg] at hjac
    exact (setIntegral_congr_fun Ω.measurableSet fun x hx ↦ by
      change autoFlowJacDet w' s x = |autoFlowJacDet w' s x| • (1 : ℝ)
      rw [smul_eq_mul, mul_one, abs_of_pos (hJ_pos s hs x hx)]).trans hjac.symm
  have hpar := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Ω.vol) (x₀ := 0)
    (s := ball (0 : ℝ) δ) (F := autoFlowJacDet w') (F' := J') (bound := fun _ ↦ B_det)
    (Metric.ball_mem_nhds 0 hδ_pos)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun s hs ↦
      (hJ_cont s (Ioo_subset_Icc_self (hball_ioo hs))).aestronglyMeasurable)
    (by rw [funext hJ0]; exact integrable_const 1)
    (by rw [funext hJ'0]; exact (continuous_divergence_of_c1 hw'_c1).aestronglyMeasurable)
    ((ae_restrict_mem Ω.measurableSet).mono fun x hx s hs ↦ by
      rw [Real.norm_eq_abs]; exact (hJ_db s (hball_ioo hs) x hx).2)
    (integrable_const B_det)
    ((ae_restrict_mem Ω.measurableSet).mono fun x hx s hs ↦ (hJ_db s (hball_ioo hs) x hx).1)).2
  have hzero_deriv : HasDerivAt (fun s ↦ ∫ x, autoFlowJacDet w' s x ∂Ω.vol) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (∫ _x, (1 : ℝ) ∂Ω.vol)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) hint_const)
  calc ∫ x in Ω.carrier, divergence w x
      = ∫ x in Ω.carrier, divergence w' x := setIntegral_congr_fun Ω.measurableSet fun x hx ↦ by
        rw [divergence_def, divergence_def, (hw'_nhds x hx).fderiv_eq]
    _ = ∫ x, J' 0 x ∂Ω.vol := setIntegral_congr_fun Ω.measurableSet fun x _ ↦ (hJ'0 x).symm
    _ = 0 := hpar.unique hzero_deriv

end AutoFlow

/-- **Zero-flux integration by parts (`C¹` test function)**: for `C¹` density `ρ`, `C¹` vector
field `u` tangent to `frontier Ω.carrier`, and `C¹` test function `a`,
`∫ x in Ω.carrier, a x * (-divergence (ρ • u) x) = ∫ x in Ω.carrier, ⟪gradient a x, u x⟫_ℝ * ρ x`.
-/
theorem integration_by_parts_c1 {d : ℕ} (Ω : CompactStateSpace d)
    {ρ a : Euclid d → ℝ} {u : Euclid d → Euclid d}
    (hρ : ContDiff ℝ 1 ρ) (hu : ContDiff ℝ 1 u)
    (htan : ∀ x ∈ frontier Ω.carrier,
      u x ∈ tangentConeAt ℝ≥0 Ω.carrier x ∧ -u x ∈ tangentConeAt ℝ≥0 Ω.carrier x)
    (ha : ContDiff ℝ 1 a) :
    ∫ x in Ω.carrier, a x * (-divergence (fun z ↦ ρ z • u z) x) =
      ∫ x in Ω.carrier, ⟪gradient a x, u x⟫_ℝ * ρ x := by
  let w : Euclid d → Euclid d := fun z ↦ a z • (ρ z • u z)
  have htan_w : ∀ x ∈ frontier Ω.carrier,
      w x ∈ tangentConeAt ℝ≥0 Ω.carrier x ∧ -w x ∈ tangentConeAt ℝ≥0 Ω.carrier x := fun x hx ↦ by
    dsimp only [w]; rw [← mul_smul]; exact smul_real_mem_tangentConeAt (htan x hx) (a x * ρ x)
  have hzero := integral_divergence_eq_zero_of_tangent Ω (w := w) (ha.smul (hρ.smul hu)) htan_w
  have hleib (x : Euclid d) : divergence w x =
      a x * divergence (fun z ↦ ρ z • u z) x + ⟪gradient a x, u x⟫_ℝ * ρ x := by
    dsimp only [w]
    rw [divergence_smul (ρ := a) (u := fun z ↦ ρ z • u z) (ha.differentiable one_ne_zero x)
      ((hρ.smul hu).differentiable one_ne_zero x), inner_smul_right, mul_comm (ρ x)]
  have hint1 : IntegrableOn (fun x ↦ a x * divergence (fun z ↦ ρ z • u z) x) Ω.carrier volume :=
    (ha.continuous.mul (continuous_divergence_of_c1 (hρ.smul hu))).continuousOn.integrableOn_compact
      Ω.isCompact
  have hint2 : IntegrableOn (fun x ↦ ⟪gradient a x, u x⟫_ℝ * ρ x) Ω.carrier volume :=
    ((((InnerProductSpace.toDual ℝ (Euclid d)).symm.continuous.comp
      (ha.continuous_fderiv one_ne_zero)).inner hu.continuous).mul
        hρ.continuous).continuousOn.integrableOn_compact Ω.isCompact
  rw [funext hleib, integral_add hint1 hint2] at hzero
  have hneg : ∫ x in Ω.carrier, a x * (-divergence (fun z ↦ ρ z • u z) x) =
      -(∫ x in Ω.carrier, a x * divergence (fun z ↦ ρ z • u z) x) := by
    rw [← integral_neg]; exact setIntegral_congr_fun Ω.measurableSet fun x _ ↦ by ring
  rw [hneg]; linarith

/-- **Zero-flux integration by parts (`W^{1,∞}` / globally Lipschitz test function)**: for `C¹`
density `ρ`, `C¹` vector field `u` tangent to `frontier Ω.carrier`, and any globally Lipschitz
`a : Euclid d → ℝ`,
`∫ x in Ω.carrier, a x * (-divergence (ρ • u) x) = ∫ x in Ω.carrier, ⟪gradient a x, u x⟫_ℝ * ρ x`.
-/
theorem integration_by_parts_lipschitz {d : ℕ} (Ω : CompactStateSpace d)
    {ρ a : Euclid d → ℝ} {u : Euclid d → Euclid d} {K : ℝ≥0}
    (hρ : ContDiff ℝ 1 ρ) (hu : ContDiff ℝ 1 u)
    (htan : ∀ x ∈ frontier Ω.carrier,
      u x ∈ tangentConeAt ℝ≥0 Ω.carrier x ∧ -u x ∈ tangentConeAt ℝ≥0 Ω.carrier x)
    (ha : LipschitzWith K a) :
    ∫ x in Ω.carrier, a x * (-divergence (fun z ↦ ρ z • u z) x) =
      ∫ x in Ω.carrier, ⟪gradient a x, u x⟫_ℝ * ρ x := by
  let φ : ℕ → ContDiffBump (0 : Euclid d) := fun n ↦
    { rIn := 1 / (2 * (n + 1 : ℝ)), rOut := 1 / (n + 1 : ℝ),
      rIn_pos := by positivity,
      rIn_lt_rOut := div_lt_div_of_pos_left one_pos (by positivity) (by linarith) }
  have hrOut : Tendsto (fun n : ℕ ↦ (φ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hratio : ∀ᶠ n : ℕ in atTop, (φ n).rOut ≤ 2 * (φ n).rIn :=
    Eventually.of_forall fun n ↦ by dsimp [φ]; field_simp; rfl
  let a_moll : ℕ → Euclid d → ℝ := fun n ↦
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] a
  have ha_moll_smooth (n : ℕ) : ContDiff ℝ ∞ (a_moll n) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ n).contDiff_normed ha.continuous.locallyIntegrable
  have hc_div : Continuous fun x ↦ -divergence (fun z ↦ ρ z • u z) x :=
    (continuous_divergence_of_c1 (hρ.smul hu)).neg
  have hind_mul (f g : Euclid d → ℝ) :
      (fun x ↦ f x • Ω.carrier.indicator g x) = Ω.carrier.indicator fun x ↦ f x * g x := by
    ext x; by_cases hx : x ∈ Ω.carrier <;> simp [hx]
  let w₀ : Euclid d → ℝ := Ω.carrier.indicator fun x ↦ -divergence (fun z ↦ ρ z • u z) x
  have hw₀_int : Integrable w₀ volume := (integrable_indicator_iff Ω.measurableSet).mpr
    (hc_div.continuousOn.integrableOn_compact Ω.isCompact)
  have haw₀_int : Integrable (fun x ↦ a x • w₀ x) volume := by
    rw [hind_mul, integrable_indicator_iff Ω.measurableSet]
    exact (ha.continuous.mul hc_div).continuousOn.integrableOn_compact Ω.isCompact
  let wj : Fin d → Euclid d → ℝ := fun j ↦ Ω.carrier.indicator fun x ↦ ⟪stdVec j, u x⟫_ℝ * ρ x
  have hwj_int (j : Fin d) : Integrable (wj j) volume :=
    (integrable_indicator_iff Ω.measurableSet).mpr
      (((continuous_const.inner hu.continuous).mul
        hρ.continuous).continuousOn.integrableOn_compact Ω.isCompact)
  have ha_moll_diff (n : ℕ) (x : Euclid d) : |a_moll n x - a x| ≤ (K : ℝ) * (φ n).rOut := by
    have hconv : a_moll n x = ∫ y, (φ n).normed volume y * a (x - y) := by
      simp only [a_moll, MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply,
        smul_eq_mul]
    have ha_eq : a x = ∫ y, (φ n).normed volume y * a x := by
      rw [integral_mul_const, (φ n).integral_normed, one_mul]
    have hi1 : Integrable (fun y ↦ (φ n).normed volume y * a (x - y)) volume :=
      ((φ n).continuous_normed.mul
        (ha.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (φ n).hasCompactSupport_normed.mul_right
    have hi2 : Integrable (fun y ↦ (φ n).normed volume y * a x) volume :=
      ((φ n).continuous_normed.integrable_of_hasCompactSupport
        (φ n).hasCompactSupport_normed).mul_const (a x)
    rw [hconv, ha_eq, ← integral_sub hi1 hi2]
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono (hi1.sub hi2).abs
      (((φ n).continuous_normed.integrable_of_hasCompactSupport
        (φ n).hasCompactSupport_normed).mul_const ((K : ℝ) * (φ n).rOut)) fun y ↦ ?_).trans_eq
      (by rw [integral_mul_const, (φ n).integral_normed, one_mul])
    dsimp only [Pi.sub_apply]
    rw [← mul_sub, abs_mul, abs_of_nonneg ((φ n).nonneg_normed y)]
    by_cases hy : y ∈ Metric.ball (0 : Euclid d) (φ n).rOut
    · have hlip : |a (x - y) - a x| ≤ (K : ℝ) * ‖y‖ := by
        rw [← Real.norm_eq_abs]
        simpa only [dist_eq_norm, sub_sub_cancel_left, norm_neg] using
          ha.dist_le_mul (x - y) x
      have hyn : ‖y‖ ≤ (φ n).rOut := by
        rw [Metric.mem_ball, dist_zero_right] at hy
        exact hy.le
      exact mul_le_mul_of_nonneg_left
        (hlip.trans (mul_le_mul_of_nonneg_left hyn K.coe_nonneg)) ((φ n).nonneg_normed y)
    · have hy0 : (φ n).normed volume y = 0 := by
        have hle : (φ n).rOut ≤ dist y 0 := not_lt.mp (Metric.mem_ball.not.mp hy)
        have hzero : φ n y = 0 := (φ n).zero_of_le_dist hle
        simp [ContDiffBump.normed, hzero]
      simp [hy0]
  have ha_moll_tendsto (x : Euclid d) : Tendsto (fun n ↦ a_moll n x) atTop (𝓝 (a x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ha_moll_diff n x)
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := (K : ℝ))).mul hrOut)
  obtain ⟨Ma, hMa⟩ := Ω.isCompact.exists_bound_of_continuousOn ha.continuous.continuousOn
  have hlhs_tendsto : Tendsto
      (fun n ↦ ∫ x in Ω.carrier, a_moll n x * (-divergence (fun z ↦ ρ z • u z) x))
      atTop (𝓝 (∫ x in Ω.carrier, a x * (-divergence (fun z ↦ ρ z • u z) x))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ (max Ma 0 + K) * |-divergence (fun z ↦ ρ z • u z) x|)
      (fun n ↦ (((ha_moll_smooth n).continuous.mul hc_div).aestronglyMeasurable).restrict)
      ((hc_div.continuousOn.integrableOn_compact Ω.isCompact).abs.const_mul (max Ma 0 + K))
      (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem Ω.measurableSet] with x hx
      have hax : |a x| ≤ max Ma 0 :=
        le_trans (by simpa only [Real.norm_eq_abs] using hMa x hx) (le_max_left _ _)
      have hr1 : (φ n).rOut ≤ 1 := by
        dsimp only [φ]; exact div_le_one_of_le₀ (by linarith) (by positivity)
      have ham : |a_moll n x| ≤ max Ma 0 + K := by
        have h1 := abs_sub_abs_le_abs_sub (a_moll n x) (a x)
        have h2 := (ha_moll_diff n x).trans (mul_le_of_le_one_right K.coe_nonneg hr1)
        linarith
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ham (abs_nonneg _)
    · filter_upwards [ae_restrict_mem Ω.measurableSet] with x _
      exact (ha_moll_tendsto x).mul_const _
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hgrad_decomp {ψ : Euclid d → ℝ} {x : Euclid d} (hψ : DifferentiableAt ℝ ψ x) :
      ⟪gradient ψ x, u x⟫_ℝ * ρ x =
        ∑ j : Fin d, fderiv ℝ ψ x (stdVec j) • (⟪stdVec j, u x⟫_ℝ * ρ x) := by
    rw [← b.sum_inner_mul_inner (gradient ψ x) (u x), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.basisFun_apply (Fin d) ℝ j, inner_gradient_left, smul_eq_mul,
      real_inner_comm (u x) (stdVec j), mul_assoc]
  have hrhs_eq_n (n : ℕ) : (∫ x in Ω.carrier, ⟪gradient (a_moll n) x, u x⟫_ℝ * ρ x) =
      ∑ j : Fin d, ∫ x, fderiv ℝ (a_moll n) x (stdVec j) • wj j x := by
    have hterm_int (j : Fin d) (_ : j ∈ (Finset.univ : Finset (Fin d))) :
        IntegrableOn
          (fun x ↦ fderiv ℝ (a_moll n) x (stdVec j) • (⟪stdVec j, u x⟫_ℝ * ρ x))
          Ω.carrier volume :=
      ((((ha_moll_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const).smul
        ((continuous_const.inner hu.continuous).mul
          hρ.continuous)).continuousOn.integrableOn_compact Ω.isCompact
    rw [funext fun x ↦ hgrad_decomp ((ha_moll_smooth n).differentiable (by simp) x),
      integral_finsetSum Finset.univ hterm_int]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hind_mul, integral_indicator Ω.measurableSet]; rfl
  have hrhs_tendsto : Tendsto
      (fun n ↦ ∫ x in Ω.carrier, ⟪gradient (a_moll n) x, u x⟫_ℝ * ρ x)
      atTop (𝓝 (∑ j : Fin d, ∫ x, lineDeriv ℝ a x (stdVec j) • wj j x)) := by
    simp_rw [hrhs_eq_n]
    exact tendsto_finsetSum _ fun j _ ↦
      ha.tendsto_integral_fderiv_normed_convolution_apply_smul hrOut hratio (stdVec j) (hwj_int j)
  have hstep_n (n : ℕ) :=
    integration_by_parts_c1 Ω hρ hu htan ((ha_moll_smooth n).of_le (by simp))
  have hlim_eq : ∫ x in Ω.carrier, a x * (-divergence (fun z ↦ ρ z • u z) x) =
      ∑ j : Fin d, ∫ x, lineDeriv ℝ a x (stdVec j) • wj j x :=
    tendsto_nhds_unique hlhs_tendsto (by simpa only [← hstep_n] using hrhs_tendsto)
  have hline_int (j : Fin d) (_ : j ∈ (Finset.univ : Finset (Fin d))) :
      Integrable (fun x ↦ lineDeriv ℝ a x (stdVec j) • wj j x) volume := by
    refine Integrable.mono' ((hwj_int j).norm.const_mul ((K : ℝ) * 1))
      ((measurable_lineDeriv ha.continuous (v := stdVec j)).aestronglyMeasurable.smul
        (hwj_int j).aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right
      ((norm_lineDeriv_le_of_lipschitz ℝ ha).trans_eq (by rw [norm_stdVec_one])) (norm_nonneg _)
  rw [hlim_eq, ← integral_finsetSum Finset.univ hline_int]
  have hae : (fun x ↦ ∑ j : Fin d, lineDeriv ℝ a x (stdVec j) • wj j x) =ᵐ[volume]
      Ω.carrier.indicator fun x ↦ ⟪gradient a x, u x⟫_ℝ * ρ x := by
    filter_upwards [ha.ae_differentiableAt] with x hx
    by_cases hmem : x ∈ Ω.carrier
    · simp only [wj, indicator_of_mem hmem, hx.lineDeriv_eq_fderiv]; exact (hgrad_decomp hx).symm
    · simp [wj, indicator_of_notMem hmem]
  rw [integral_congr_ae hae, integral_indicator Ω.measurableSet]

section WeakAltLoss
variable {d : ℕ} {Ω : CompactStateSpace d} (C : PositiveCouplingOn Ω)

/-- Score-free weak alternating objective for `a`. -/
def weakAltLossA (u : Euclid d → Euclid d) (b a : Euclid d → ℝ) : ℝ :=
  (∫ z in Ω.carrier ×ˢ Ω.carrier, (a z.1 ^ 2 + 2 * a z.1 * b z.2) * C.π z) -
    2 * ∫ x in Ω.carrier, ⟪gradient a x, u x⟫_ℝ * C.μ x
/-- Unfolding identity for `weakAltLossA`. -/
theorem weakAltLossA_def (u : Euclid d → Euclid d) (b a : Euclid d → ℝ) :
    weakAltLossA C u b a =
      (∫ z in Ω.carrier ×ˢ Ω.carrier, (a z.1 ^ 2 + 2 * a z.1 * b z.2) * C.π z) -
        2 * ∫ x in Ω.carrier, ⟪gradient a x, u x⟫_ℝ * C.μ x := rfl
/-- Score-free weak alternating objective for `b`. -/
def weakAltLossB (v : Euclid d → Euclid d) (a b : Euclid d → ℝ) : ℝ :=
  (∫ z in Ω.carrier ×ˢ Ω.carrier, (b z.2 ^ 2 + 2 * a z.1 * b z.2) * C.π z) -
    2 * ∫ y in Ω.carrier, ⟪gradient b y, v y⟫_ℝ * C.ν y
/-- Unfolding identity for `weakAltLossB`. -/
theorem weakAltLossB_def (v : Euclid d → Euclid d) (a b : Euclid d → ℝ) :
    weakAltLossB C v a b =
      (∫ z in Ω.carrier ×ˢ Ω.carrier, (b z.2 ^ 2 + 2 * a z.1 * b z.2) * C.π z) -
        2 * ∫ y in Ω.carrier, ⟪gradient b y, v y⟫_ℝ * C.ν y := rfl
end WeakAltLoss

/-- Continuity-equation log-density source rate `-∇·(ρ u)(x) / ρ(x)`. -/
def continuityRate {d : ℕ} (ρ : Euclid d → ℝ) (u : Euclid d → Euclid d) (x : Euclid d) : ℝ :=
  -divergence (fun z ↦ ρ z • u z) x / ρ x
/-- Unfolding identity for `continuityRate`. -/
theorem continuityRate_def {d : ℕ} (ρ : Euclid d → ℝ) (u : Euclid d → Euclid d) (x : Euclid d) :
    continuityRate ρ u x = -divergence (fun z ↦ ρ z • u z) x / ρ x := rfl

/-- **Weak alternating regression identity (`weakAltLossA`)**: for `C¹` `C.μ`, tangent `C¹` `u`,
continuous `b`, and globally Lipschitz `a`, `altLossA` with `ζ = continuityRate C.μ u` differs
from `weakAltLossA C u b a` by a constant independent of `a`. -/
theorem altLossA_eq_weakAltLossA_add_const {d : ℕ} {Ω : CompactStateSpace d}
    (C : PositiveCouplingOn Ω) {u : Euclid d → Euclid d} {b a : Euclid d → ℝ} {K : ℝ≥0}
    (hμ : ContDiff ℝ 1 C.μ) (hu : ContDiff ℝ 1 u)
    (htan : ∀ x ∈ frontier Ω.carrier,
      u x ∈ tangentConeAt ℝ≥0 Ω.carrier x ∧ -u x ∈ tangentConeAt ℝ≥0 Ω.carrier x)
    (hb : ContinuousOn b Ω.carrier) (ha : LipschitzWith K a) :
    altLossA C b (continuityRate C.μ u) a =
      weakAltLossA C u b a +
        ∫ z in Ω.carrier ×ˢ Ω.carrier, (b z.2 - continuityRate C.μ u z.1) ^ 2 * C.π z := by
  set ζ := continuityRate C.μ u
  have hζ : ContinuousOn ζ Ω.carrier :=
    ((continuous_divergence_of_c1 (hμ.smul hu)).neg.continuousOn).div C.μ_cont
      fun x hx ↦ (C.μ_pos x hx).ne'
  have ha_on : ContinuousOn a Ω.carrier := ha.continuous.continuousOn
  have h1 := intOn_prod Ω (F := fun z ↦ (a z.1 ^ 2 + 2 * a z.1 * b z.2) * C.π z)
    ((((fstOn Ω ha_on).pow 2).add
      ((continuousOn_const.mul (fstOn Ω ha_on)).mul (sndOn Ω hb))).mul C.π_cont)
  have h2 := intOn_prod Ω (F := fun z ↦ 2 * (a z.1 * ζ z.1 * (1 : ℝ) * C.π z))
    (continuousOn_const.mul (((fstOn Ω (ha_on.mul hζ)).mul continuousOn_const).mul C.π_cont))
  have h3 := intOn_prod Ω (F := fun z ↦ (b z.2 - ζ z.1) ^ 2 * C.π z)
    ((((sndOn Ω hb).sub (fstOn Ω hζ)).pow 2).mul C.π_cont)
  have h12 : IntegrableOn (fun z : Euclid d × Euclid d ↦
      (a z.1 ^ 2 + 2 * a z.1 * b z.2) * C.π z - 2 * (a z.1 * ζ z.1 * (1 : ℝ) * C.π z))
      (Ω.carrier ×ˢ Ω.carrier) volume := h1.sub h2
  have hfun : (fun z : Euclid d × Euclid d ↦ (a z.1 + b z.2 - ζ z.1) ^ 2 * C.π z) =
      fun z ↦ ((a z.1 ^ 2 + 2 * a z.1 * b z.2) * C.π z - 2 * (a z.1 * ζ z.1 * 1 * C.π z)) +
        (b z.2 - ζ z.1) ^ 2 * C.π z := by ext z; ring
  have hipp : ∫ z in Ω.carrier ×ˢ Ω.carrier, a z.1 * ζ z.1 * (1 : ℝ) * C.π z =
      ∫ x in Ω.carrier, ⟪gradient a x, u x⟫_ℝ * C.μ x := by
    rw [← (integral_tiltingOp_duality_continuousOn C (a := fun x ↦ a x * ζ x) (b := fun _ ↦ 1)
      (ha_on.mul hζ) continuousOn_const).1]
    have hmul : ∫ x in Ω.carrier, a x * ζ x * tiltingOpT C (fun _ ↦ 1) x * C.μ x =
        ∫ x in Ω.carrier, a x * (-divergence (fun z ↦ C.μ z • u z) x) :=
      setIntegral_congr_fun Ω.measurableSet fun x hx ↦ by
        rw [tiltingOpT_const C 1 hx, mul_one]; simp only [ζ, continuityRate]
        field_simp [(C.μ_pos x hx).ne']
    rw [hmul]; exact integration_by_parts_lipschitz Ω hμ hu htan ha
  rw [altLossA, hfun, integral_add h12 h3, integral_sub h1 h2, integral_const_mul, hipp,
    weakAltLossA]

/-- **Weak alternating regression identity (`weakAltLossB`)**: for `C¹` `C.ν`, tangent `C¹` `v`,
continuous `a`, and globally Lipschitz `b`, `altLossB` with `η = continuityRate C.ν v` differs
from `weakAltLossB C v a b` by a constant independent of `b`. -/
theorem altLossB_eq_weakAltLossB_add_const {d : ℕ} {Ω : CompactStateSpace d}
    (C : PositiveCouplingOn Ω) {v : Euclid d → Euclid d} {a b : Euclid d → ℝ} {K : ℝ≥0}
    (hν : ContDiff ℝ 1 C.ν) (hv : ContDiff ℝ 1 v)
    (htan : ∀ y ∈ frontier Ω.carrier,
      v y ∈ tangentConeAt ℝ≥0 Ω.carrier y ∧ -v y ∈ tangentConeAt ℝ≥0 Ω.carrier y)
    (ha : ContinuousOn a Ω.carrier) (hb : LipschitzWith K b) :
    altLossB C a (continuityRate C.ν v) b =
      weakAltLossB C v a b +
        ∫ z in Ω.carrier ×ˢ Ω.carrier, (a z.1 - continuityRate C.ν v z.2) ^ 2 * C.π z := by
  set η := continuityRate C.ν v
  have hη : ContinuousOn η Ω.carrier :=
    ((continuous_divergence_of_c1 (hν.smul hv)).neg.continuousOn).div C.ν_cont
      fun y hy ↦ (C.ν_pos y hy).ne'
  rw [altLossB_eq_altLossA_symm C ha hb.continuous.continuousOn hη]
  have hsymm : altLossA C.symm a η b = weakAltLossA C.symm v a b +
      ∫ z in Ω.carrier ×ˢ Ω.carrier, (a z.2 - η z.1) ^ 2 * C.π z.swap :=
    altLossA_eq_weakAltLossA_add_const C.symm hν hv htan ha hb
  rw [hsymm]
  have hw_eq : weakAltLossA C.symm v a b = weakAltLossB C v a b := by
    rw [weakAltLossA, weakAltLossB,
      ← setIntegral_prod_swap Ω (F := fun z ↦ (b z.2 ^ 2 + 2 * a z.1 * b z.2) * C.π z)
        ((((sndOn Ω hb.continuous.continuousOn).pow 2).add
          ((continuousOn_const.mul (fstOn Ω ha)).mul (sndOn Ω hb.continuous.continuousOn))).mul
            C.π_cont)]
    refine congrArg (· - _) (setIntegral_congr_fun (Ω.measurableSet.prod Ω.measurableSet)
      fun z _ ↦ ?_)
    simp only [PositiveCouplingOn.symm, Prod.fst_swap, Prod.snd_swap]; ring
  have hc_eq : ∫ z in Ω.carrier ×ˢ Ω.carrier, (a z.2 - η z.1) ^ 2 * C.π z.swap =
      ∫ z in Ω.carrier ×ˢ Ω.carrier, (a z.1 - η z.2) ^ 2 * C.π z := by
    rw [← setIntegral_prod_swap Ω (F := fun z ↦ (a z.1 - η z.2) ^ 2 * C.π z)
      ((((fstOn Ω ha).sub (sndOn Ω hη)).pow 2).mul C.π_cont)]
    exact setIntegral_congr_fun (Ω.measurableSet.prod Ω.measurableSet) fun z _ ↦ by
      simp only [Prod.fst_swap, Prod.snd_swap]
  rw [hw_eq, hc_eq]

end Papers.arxiv_2605_11944
