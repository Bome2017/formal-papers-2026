module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Loureiro, Torbjørn Cunis,
   "Worst-Case Probability Bounds for Finite-Horizon Safety under Moment Uncertainty",
   arXiv:2608.20121, https://arxiv.org/abs/2608.20121. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20121.Ambiguity
public import Papers.arxiv_2608_20121.AmbiguityMomentSOS
public import Papers.arxiv_2608_20121.MomentSOS
public import Papers.arxiv_2608_20121.RationalMoments
public import Papers.arxiv_2608_20121.TimeVaryingMomentSOS

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Real
import Papers.arxiv_2608_20121.TimeVaryingDuality
import Papers.arxiv_2608_20121.TimeVaryingNoGap

/-!
# Numerical Examples: Academic System and Planar Object in Orbit

Formalization (in Lean with standard axioms) of Section 6 of
`sn-article.tex`:
- Section 6.1: 1D cubic system `ẋ = (1/2) x (1 - x^2)` on `[0, 1]`, closed-form
  trajectory, invariance, polynomial density, positive
  hitting probability, Moment–SOS convergence (`academic_tendsto_hierarchies`), and Case 2
  ambiguity duality/monotonicity (`academic_ambiguity_mono`).
- Section 6.2: state-time rescaling invariance, planar two-body acceleration, second-order
  Taylor polynomial with exact partial-derivative matching, scaled dynamics, compact Archimedean
  orbital sets, moment feasibility, Case 1 convergence (`orbit_tendsto_hierarchies`), Case 2
  ambiguity
  duality/monotonicity (`orbit_ambiguity_mono`), and Case 3 moving unsafe ball
  (`orbitMovingKGens`, `orbit_movingK_bounds`, `orbit_movingK_tendsto_hierarchies`).

## Formalization Notes

- In `\label{eq:second_order_approximation}` of `arXiv:2608.20121v1`, `-2.69576 \tilde{r}_1^2`
  uses subscript `1` for `\tilde{r}_x^2`; `orbitScaledPoly` uses `X (Fin.castSucc 0) ^ 2`.
- In Section 6.2 Case 1, `orbitK` intersects the disk with `orbitX` per `\label{ass:unsafe_set}`.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal
namespace Papers.arxiv_2608_20121
noncomputable section
open MvPolynomial

/-! ### 1. Section 6.1: Academic Example -/

/-- 1D cubic vector field `ẋ = 0.5 x (1 - x^2)` of `\label{eq:academic_example}`. -/
def academicField : ℝ → StateSpace 1 → StateSpace 1 := fun _ x ↦
  (1 / 2 : ℝ) • WithLp.toLp 2 (fun _ : Fin 1 ↦ x.ofLp 0 * (1 - x.ofLp 0 ^ 2))
/-- Pointwise evaluation formula for `academicField`. -/
@[simp, grind =] theorem academicField_apply (t : ℝ) (x : StateSpace 1) (i : Fin 1) :
    academicField t x i = (1 / 2 : ℝ) * (x.ofLp 0 * (1 - x.ofLp 0 ^ 2)) := by fin_cases i; rfl
/-- Polynomial representation of `academicField` in `MvPolynomial (Fin 2) ℝ`. -/
def academicFieldPoly : Fin 1 → MvPolynomial (Fin 2) ℝ :=
  fun _ ↦ C (1 / 2 : ℝ) * X (Fin.castSucc 0) * (1 - X (Fin.castSucc 0) ^ 2)
/-- Evaluation formula for `academicFieldPoly`. -/
@[simp, grind =] theorem academicFieldPoly_apply (i : Fin 1) : academicFieldPoly i =
    C (1 / 2 : ℝ) * X (Fin.castSucc 0) * (1 - X (Fin.castSucc 0) ^ 2) := by rfl
/-- `academicField` coincides with `polyVectorField academicFieldPoly` everywhere. -/
theorem academicField_eq_polyVectorField (t : ℝ) (x : StateSpace 1) :
    academicField t x = polyVectorField academicFieldPoly t x := by
  ext i; fin_cases i; simp [academicField_apply, polyVectorField_apply, evalXT_apply]; ring
/-- `academicField` is `IsSmoothOn` every subset of `ℝ × StateSpace 1`. -/
theorem isSmoothOn_academicField (S : Set (ℝ × StateSpace 1)) : IsSmoothOn S academicField :=
  (funext fun t ↦ funext fun x ↦ academicField_eq_polyVectorField t x) ▸
    isSmoothOn_polyVectorField academicFieldPoly S
/-- State constraint `X = [-2, 2]` for `\label{ex:1}`. -/
def academicX : Set (StateSpace 1) := {x | x.ofLp 0 ∈ Icc (-2) 2}
/-- Initial support `X₀ = [-0.5, 0.5]` for `\label{ex:1}`. -/
def academicX₀ : Set (StateSpace 1) := {x | x.ofLp 0 ∈ Icc (-1 / 2) (1 / 2)}
/-- Unsafe region `K = [0.5, 1]` for `\label{ex:1}`. -/
def academicK : Set (StateSpace 1) := {x | x.ofLp 0 ∈ Icc (1 / 2) 1}
/-- Membership characterization for `academicX`. -/
@[simp, grind =] theorem mem_academicX_iff {x : StateSpace 1} :
    x ∈ academicX ↔ x.ofLp 0 ∈ Icc (-2) 2 := Iff.rfl
/-- Membership characterization for `academicX₀`. -/
@[simp, grind =] theorem mem_academicX₀_iff {x : StateSpace 1} :
    x ∈ academicX₀ ↔ x.ofLp 0 ∈ Icc (-1 / 2) (1 / 2) := Iff.rfl
/-- Membership characterization for `academicK`. -/
@[simp, grind =] theorem mem_academicK_iff {x : StateSpace 1} :
    x ∈ academicK ↔ x.ofLp 0 ∈ Icc (1 / 2) 1 := Iff.rfl
/-- `academicX₀ ⊆ academicX` and `academicK ⊆ academicX`. -/
theorem academic_subsets : academicX₀ ⊆ academicX ∧ academicK ⊆ academicX :=
  ⟨fun _ h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun _ h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
private lemma box1_compact (a b : ℝ) : IsCompact {x : StateSpace 1 | x.ofLp 0 ∈ Icc a b} :=
  (show {x : StateSpace 1 | x.ofLp 0 ∈ Icc a b} = (EuclideanSpace.equiv (Fin 1) ℝ) ⁻¹'
      (Set.pi univ fun _ ↦ Icc a b) from by
    ext x; simp only [Set.mem_ofPred_eq, mem_Icc, mem_preimage, mem_univ_pi, Fin.forall_fin_one]
    rfl) ▸ (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
/-- Compactness of `academicX`, `academicX₀`, and `academicK`. -/
theorem isCompact_academicSets : IsCompact academicX ∧ IsCompact academicX₀ ∧
    IsCompact academicK := ⟨box1_compact (-2) 2, box1_compact _ _, box1_compact _ _⟩
private def box1Gens (a b : ℝ) : Fin 2 → MvPolynomial (Fin 1) ℝ := ![X 0 - C a, C b - X 0]
/-- Linear box generators for `T = [0, 1]`. -/
def academicTGens : Fin 2 → MvPolynomial (Fin 1) ℝ := box1Gens 0 1
/-- Linear box generators for `academicX`. -/
def academicXGens : Fin 2 → MvPolynomial (Fin 1) ℝ := box1Gens (-2) 2
/-- Linear box generators for `academicX₀`. -/
def academicX₀Gens : Fin 2 → MvPolynomial (Fin 1) ℝ := box1Gens (-1 / 2) (1 / 2)
/-- Linear box generators for `academicK`. -/
def academicKGens : Fin 2 → MvPolynomial (Fin 1) ℝ := box1Gens (1 / 2) 1
private lemma box1_arch (a b : ℝ) : (AddSubmonoid.quadraticModuleClosure
    (Set.range (box1Gens a b))).IsArchimedeanQuadraticModule :=
  Optimization.SumOfSquares.isArchimedeanQuadraticModule_of_box_bounds (σ := Fin 1)
    (a := fun _ ↦ a) (b := fun _ ↦ b) (fun i ↦ by fin_cases i; exact ⟨0, rfl⟩)
    (fun i ↦ by fin_cases i; exact ⟨1, rfl⟩)
private lemma box1_arch_xt (a b : ℝ) : (AddSubmonoid.quadraticModuleClosure
    (Set.range (xtGenerators academicTGens (box1Gens a b)))).IsArchimedeanQuadraticModule :=
  Optimization.SumOfSquares.isArchimedeanQuadraticModule_of_box_bounds (σ := Fin 2)
    (a := ![a, 0]) (b := ![b, 1])
    (fun i ↦ by fin_cases i <;> [exact ⟨Sum.inr 0, by simp [liftSpacePoly_def, box1Gens]⟩;
      exact ⟨Sum.inl 0, by simp [liftTimePoly_def, academicTGens, box1Gens]⟩])
    (fun i ↦ by fin_cases i <;> [exact ⟨Sum.inr 1, by simp [liftSpacePoly_def, box1Gens]⟩;
      exact ⟨Sum.inl 1, by simp [liftTimePoly_def, academicTGens, box1Gens]⟩])
/-- Semialgebraic descriptions and Archimedean quadratic modules for `\label{ex:1}`. -/
theorem academic_semialgebraic_archimedean : (academicX = semialgebraicSetSpace academicXGens) ∧
    (academicX₀ = semialgebraicSetSpace academicX₀Gens) ∧
    (academicK = semialgebraicSetSpace academicKGens) ∧
    (Icc 0 1 ×ˢ academicX = semialgebraicSetXT academicTGens academicXGens) ∧
    (Icc 0 1 ×ˢ academicK = semialgebraicSetXT academicTGens academicKGens) ∧
    (AddSubmonoid.quadraticModuleClosure (Set.range academicXGens)).IsArchimedeanQuadraticModule ∧
    (AddSubmonoid.quadraticModuleClosure
      (Set.range academicX₀Gens)).IsArchimedeanQuadraticModule ∧
    (AddSubmonoid.quadraticModuleClosure (Set.range academicKGens)).IsArchimedeanQuadraticModule ∧
    (AddSubmonoid.quadraticModuleClosure
      (Set.range (xtGenerators academicTGens academicXGens))).IsArchimedeanQuadraticModule ∧
    (AddSubmonoid.quadraticModuleClosure
      (Set.range (xtGenerators academicTGens academicKGens))).IsArchimedeanQuadraticModule :=
  ⟨by ext x; constructor <;> intro h <;> simp_all [box1Gens, academicXGens, Fin.forall_fin_two,
      sub_nonneg] <;> linarith,
    by ext x; simp [box1Gens, academicX₀Gens, Fin.forall_fin_two, sub_nonneg],
    by ext x; simp [box1Gens, academicKGens, Fin.forall_fin_two, sub_nonneg],
    by ext ⟨t, x⟩; constructor <;> intro h <;> simp_all [academicTGens, academicXGens, box1Gens,
      Fin.forall_fin_two, sub_nonneg] <;> linarith,
    by ext ⟨t, x⟩; simp [academicTGens, academicKGens, box1Gens, Fin.forall_fin_two, sub_nonneg],
    box1_arch (-2) 2, box1_arch _ _, box1_arch _ _, box1_arch_xt (-2) 2, box1_arch_xt _ _⟩
/-- Trajectory `x(t) = x₀ / √(x₀^2 + (1 - x₀^2) e^{-t})` for `\label{eq:academic_example}`. -/
def academicTrajectory (x₀ : StateSpace 1) (t : ℝ) : StateSpace 1 := WithLp.toLp 2 fun _ ↦
  x₀.ofLp 0 / Real.sqrt (x₀.ofLp 0 ^ 2 + (1 - x₀.ofLp 0 ^ 2) * Real.exp (-t))
/-- Coordinate evaluation formula for `academicTrajectory`. -/
@[simp, grind =] theorem academicTrajectory_apply (x₀ : StateSpace 1) (t : ℝ) (i : Fin 1) :
    academicTrajectory x₀ t i = x₀.ofLp 0 /
      Real.sqrt (x₀.ofLp 0 ^ 2 + (1 - x₀.ofLp 0 ^ 2) * Real.exp (-t)) := by fin_cases i; rfl
private lemma academic_denom_pos {a t : ℝ} (ha : a ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    0 < a ^ 2 + (1 - a ^ 2) * Real.exp (-t) := by
  have : a ^ 2 ≤ 1 / 4 := by nlinarith [ha.1, ha.2]
  have := Real.exp_pos (-t); nlinarith
/-- Every `x₀ ∈ academicX₀` generates an admissible trajectory in `academicX` on `[0, 1]`. -/
theorem isTrajectoryOn_academicTrajectory {x₀ : StateSpace 1} (hx₀ : x₀ ∈ academicX₀) :
    IsTrajectoryOn 1 academicX academicField x₀ (academicTrajectory x₀) := by
  set a : ℝ := x₀.ofLp 0; have ha : a ∈ Icc (-1 / 2 : ℝ) (1 / 2) := hx₀
  let g : ℝ → ℝ := fun t ↦ a ^ 2 + (1 - a ^ 2) * Real.exp (-t)
  have hg (t : ℝ) : 0 < g t := academic_denom_pos ha
  let emb : ℝ →L[ℝ] StateSpace 1 := (1 : ℝ →L[ℝ] ℝ).smulRight (WithLp.toLp 2 fun _ ↦ (1 : ℝ))
  have hd (t : ℝ) :
      HasDerivAt (academicTrajectory x₀) (academicField t (academicTrajectory x₀ t)) t := by
    have hsq := Real.sq_sqrt (hg t).le; have hsne := Real.sqrt_ne_zero'.mpr (hg t)
    have hu : HasDerivAt (fun s ↦ a / Real.sqrt (g s))
        ((1 / 2 : ℝ) * ((a / Real.sqrt (g t)) * (1 - (a / Real.sqrt (g t)) ^ 2))) t :=
      (((hasDerivAt_const t a).div ((Real.hasDerivAt_sqrt (hg t).ne').comp t
        (((hasDerivAt_neg t).exp.const_mul (1 - a ^ 2)).const_add (a ^ 2))) hsne).congr_deriv
        (by dsimp [g]; rw [div_pow, hsq]; field_simp [hsne, (hg t).ne']; rw [hsq]; ring))
    exact (show academicTrajectory x₀ = fun s ↦ emb (a / Real.sqrt (g s)) from by
      ext s i; fin_cases i; simp [emb, a, g]) ▸ (emb.hasFDerivAt.comp_hasDerivAt t hu).congr_deriv
      (by ext i; fin_cases i; simp [emb, academicField, a, g])
  have hm (t : ℝ) : -1 ≤ a / Real.sqrt (g t) ∧ a / Real.sqrt (g t) ≤ 1 := abs_le_of_sq_le_sq'
    (by rw [one_pow, div_pow, Real.sq_sqrt (hg t).le, div_le_one (hg t)]
        exact le_add_of_nonneg_right (mul_nonneg (by nlinarith [ha.1, ha.2])
          (Real.exp_pos (-t)).le)) zero_le_one
  exact ⟨(continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt).continuousOn,
    by ext i; fin_cases i; simp [academicTrajectory], fun t _ ↦ by
      change -2 ≤ a / Real.sqrt (g t) ∧ a / Real.sqrt (g t) ≤ 2
      exact ⟨by linarith [(hm t).1], by linarith [(hm t).2]⟩, fun t _ ↦ (hd t).hasDerivWithinAt⟩
/-- Forward invariance of `academicX` from `academicX₀` under `academicField`. -/
theorem isInvariantOn_academic : IsInvariantOn 1 academicX academicX₀ academicField :=
  fun _ hx₀ ↦ ⟨academicTrajectory _, isTrajectoryOn_academicTrajectory hx₀⟩
/-- `trajectory` coincides with `academicTrajectory` on `[0, 1]` for every `x₀ ∈ academicX₀`. -/
theorem trajectory_academic_eq {x₀ : StateSpace 1} (hx₀ : x₀ ∈ academicX₀) {t : ℝ}
    (ht : t ∈ Icc 0 1) : trajectory 1 academicX academicField x₀ t = academicTrajectory x₀ t :=
  trajectory_eq_of_isTrajectoryOn zero_le_one isCompact_academicSets.1
    (isSmoothOn_academicField _) (isTrajectoryOn_academicTrajectory hx₀) ht
/-- The boundary point `x₀ = 1 / 2` lies in `academicK` at `t = 0`, so it satisfies `hitsSet`. -/
theorem academic_endpoint_hits :
    hitsSet 1 academicX academicK academicField (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 / 2 : ℝ)) :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [trajectory_init]; exact ⟨le_rfl, by norm_num⟩⟩
/-- Prescribed moments `b₁ = 0`, `b₂ = 0.05` (`\label{ex:1}` Case 1). -/
def academicMoments (α : Fin 1 →₀ ℕ) : ℝ :=
  if α = Finsupp.single 0 1 then 0 else if α = Finsupp.single 0 2 then 1 / 20 else 0
/-- Evaluation formula for `academicMoments`. -/
@[simp, grind =] theorem academicMoments_apply (α : Fin 1 →₀ ℕ) : academicMoments α =
    if α = Finsupp.single 0 1 then 0 else if α = Finsupp.single 0 2 then 1 / 20 else 0 := by rfl
/-- Moment index set `{e₁, 2 e₁}` for `\label{ex:1}`. -/
def academicMomentIdx : Finset (Fin 1 →₀ ℕ) := {Finsupp.single 0 1, Finsupp.single 0 2}
/-- Density `-6 x^2 + 3/2` on `academicX₀`. -/
def academicPolyDensity (x : StateSpace 1) : ℝ :=
  if -1 / 2 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1 / 2 then -6 * x.ofLp 0 ^ 2 + 3 / 2 else 0
/-- Pointwise evaluation formula for `academicPolyDensity`. -/
@[simp, grind =] theorem academicPolyDensity_apply (x : StateSpace 1) : academicPolyDensity x =
    if -1 / 2 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1 / 2 then -6 * x.ofLp 0 ^ 2 + 3 / 2 else 0 := by rfl
/-- Initial probability measure induced by `academicPolyDensity`. -/
def academicPolyMeasure : Measure (StateSpace 1) :=
  (Measure.map (fun r : ℝ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ r) volume).withDensity
    fun x ↦ ENNReal.ofReal (academicPolyDensity x)
private lemma measurable_embed1 : Measurable (fun r : ℝ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ r) :=
  (by fun_prop : Continuous fun r : ℝ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ r).measurable
private lemma measurable_academicPolyDensity : Measurable academicPolyDensity :=
  Measurable.ite isCompact_academicSets.2.1.isClosed.measurableSet (by fun_prop) measurable_const
private lemma academicPolyDensity_nonneg (x : StateSpace 1) : 0 ≤ academicPolyDensity x := by
  rw [academicPolyDensity_apply]; split_ifs with hx <;> [nlinarith [hx.1, hx.2]; exact le_rfl]
private lemma academic_rho_integral (k : ℕ) :
    ∫ r, (Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun s ↦ (-6 * s ^ 2 + 3 / 2) * s ^ k) r ∂volume =
      (-6 / ((k : ℝ) + 3) * (1 / 2 : ℝ) ^ (k + 3) + 3 / 2 / ((k : ℝ) + 1) *
        (1 / 2 : ℝ) ^ (k + 1)) - (-6 / ((k : ℝ) + 3) * (-1 / 2 : ℝ) ^ (k + 3) +
        3 / 2 / ((k : ℝ) + 1) * (-1 / 2 : ℝ) ^ (k + 1)) := by
  have hd (x : ℝ) : HasDerivAt (fun s ↦ -6 / ((k : ℝ) + 3) * s ^ (k + 3) + 3 / 2 / ((k : ℝ) + 1) *
      s ^ (k + 1)) ((-6 * x ^ 2 + 3 / 2) * x ^ k) x := (((hasDerivAt_pow (k + 3) x).const_mul
    (-6 / ((k : ℝ) + 3))).add ((hasDerivAt_pow (k + 1) x).const_mul (3 / 2 / ((k : ℝ) + 1))))
    |>.congr_deriv (by push_cast; field_simp [show (k : ℝ) + 3 ≠ 0 by positivity,
      show (k : ℝ) + 1 ≠ 0 by positivity]; ring)
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
/-- `academicPolyMeasure` is a feasible initial distribution for `\label{ex:1}` Case 1. -/
theorem isFeasibleInitMeasure_academicPolyMeasure :
    IsFeasibleInitMeasure academicX₀ academicMomentIdx academicMoments academicPolyMeasure := by
  let ρ : ℝ → ℝ := fun r ↦ academicPolyDensity (WithLp.toLp 2 fun _ : Fin 1 ↦ r)
  have hρ_eq : ρ = (Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun s ↦ (-6 * s ^ 2 + 3 / 2) * s ^ 0) :=
    by ext r; simp [ρ, Set.indicator]
  have hρ_int : Integrable ρ volume := hρ_eq ▸ (Continuous.continuousOn
    (by fun_prop) |>.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hd : Measurable (fun x ↦ ENNReal.ofReal (academicPolyDensity x)) :=
    ENNReal.measurable_ofReal.comp measurable_academicPolyDensity
  have huniv : academicPolyMeasure Set.univ = 1 := by
    rw [academicPolyMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← Function.comp_def ENNReal.ofReal academicPolyDensity,
      lintegral_map (ENNReal.measurable_ofReal.comp measurable_academicPolyDensity)
        measurable_embed1]
    change ∫⁻ x, ENNReal.ofReal (ρ x) ∂volume = 1
    rw [← ofReal_integral_eq_lintegral_ofReal hρ_int
        (Filter.Eventually.of_forall fun _ ↦ academicPolyDensity_nonneg _),
      show (fun x ↦ ρ x) = _ from hρ_eq, academic_rho_integral 0]; norm_num
  refine ⟨⟨⟨by rw [huniv]; exact ENNReal.one_lt_top⟩, by
      have hc := isCompact_academicSets.2.1.isClosed.measurableSet.compl
      rw [academicPolyMeasure, withDensity_apply _ hc]
      exact setLIntegral_eq_zero hc fun x hx ↦ by
        have hn : ¬(-1 / 2 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1 / 2) := hx
        rw [academicPolyDensity_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hn,
          ENNReal.ofReal_zero]; rfl⟩, huniv, fun α hα ↦ ?_⟩
  have hmom (k : ℕ) : ∫ x, spaceMonomial (Finsupp.single 0 k) x ∂academicPolyMeasure =
      ∫ r, (Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun s ↦ (-6 * s ^ 2 + 3 / 2) * s ^ k) r
        ∂volume := by
    have hm_int : AEStronglyMeasurable (fun x ↦ (ENNReal.ofReal (academicPolyDensity x)).toReal •
        spaceMonomial (Finsupp.single 0 k) x)
        (Measure.map (fun r : ℝ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ r) volume) :=
      (hd.ennreal_toReal.smul (measurable_spaceMonomial _)).aestronglyMeasurable
    rw [academicPolyMeasure, integral_withDensity_eq_integral_toReal_smul hd
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      integral_map measurable_embed1.aemeasurable hm_int]
    congr 1; ext r; rw [ENNReal.toReal_ofReal (academicPolyDensity_nonneg _), smul_eq_mul,
      spaceMonomial_apply, Fin.prod_univ_one, Finsupp.single_eq_same, academicPolyDensity_apply]
    simp only [Set.indicator, mem_Icc]; split_ifs <;> simp
  simp only [academicMomentIdx, Finset.mem_insert, Finset.mem_singleton] at hα
  rcases hα with rfl | rfl <;> rw [hmom, academic_rho_integral]
  · simp; norm_num
  · simp [show Finsupp.single (0 : Fin 1) 2 ≠ Finsupp.single 0 1 from fun h ↦ by
      have := DFunLike.congr_fun h 0; simp at this]; norm_num
/-- `academicPolyMeasure` assigns strictly positive probability to hitting `academicK`. -/
theorem academicPolyMeasure_hittingProb_pos :
    0 < academicPolyMeasure.real {x₀ | hitsSet 1 academicX academicK academicField x₀} := by
  let S : Set (StateSpace 1) := {x₀ | hitsSet 1 academicX academicK academicField x₀}
  let J : Set ℝ := Icc (9 / 20 : ℝ) (19 / 40)
  have hS_meas : MeasurableSet S := measurableSet_setOf_hitsSet zero_le_one
    isCompact_academicSets.1 (isSmoothOn_academicField _) isCompact_academicSets.2.2.isClosed
  have hJ_sub : J ⊆ (fun r : ℝ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ r) ⁻¹' S := fun r hr ↦ by
    have hx₀ : (WithLp.toLp 2 fun _ : Fin 1 ↦ r) ∈ academicX₀ :=
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩; rw [trajectory_academic_eq hx₀ ⟨zero_le_one, le_rfl⟩]
    change academicTrajectory (WithLp.toLp 2 fun _ : Fin 1 ↦ r) 1 0 ∈ Icc (1 / 2 : ℝ) 1
    have hsq_p : 0 < Real.sqrt (r ^ 2 + (1 - r ^ 2) * Real.exp (-1)) :=
      Real.sqrt_pos.mpr (academic_denom_pos (t := 1) hx₀)
    have hexp : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.add_one_lt_exp one_ne_zero])
    have : (81 / 400 : ℝ) ≤ r ^ 2 := by nlinarith [hr.1]
    have : (1 - r ^ 2) * Real.exp (-1) ≤ 1 / 2 := by nlinarith [sq_nonneg r, Real.exp_pos (-1)]
    have hlo : Real.sqrt (r ^ 2 + (1 - r ^ 2) * Real.exp (-1)) ≤ 2 * r :=
      (Real.sqrt_le_left (by linarith [hr.1])).mpr (by nlinarith)
    rw [academicTrajectory_apply]
    exact ⟨(le_div_iff₀ hsq_p).mpr (by linarith), (div_le_one hsq_p).mpr (Real.le_sqrt_of_sq_le
      (le_add_of_nonneg_right (mul_nonneg (by nlinarith [hr.2]) (Real.exp_pos (-1)).le)))⟩
  have hS_pos : 0 < academicPolyMeasure S := by
    rw [academicPolyMeasure, withDensity_apply _ hS_meas, ← lintegral_indicator hS_meas,
      ← Function.comp_def ENNReal.ofReal academicPolyDensity, lintegral_map
        ((ENNReal.measurable_ofReal.comp measurable_academicPolyDensity).indicator hS_meas)
        measurable_embed1]
    refine (show 0 < ∫⁻ r, J.indicator (fun _ ↦ ENNReal.ofReal (1 / 10 : ℝ)) r ∂volume from by
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]; exact ENNReal.mul_pos
        (by norm_num) (by rw [Real.volume_Icc]; norm_num : (0 : ℝ≥0∞) < volume J).ne').trans_le
      (lintegral_mono fun r ↦ ?_)
    by_cases hr : r ∈ J
    · have : r ^ 2 ≤ (19 / 40 : ℝ) ^ 2 := by nlinarith [hr.1, hr.2]
      have hmem : (WithLp.toLp 2 fun _ : Fin 1 ↦ r) ∈ S := hJ_sub hr
      rw [Set.indicator_of_mem hr, Set.indicator_of_mem hmem, Function.comp_apply,
        academicPolyDensity_apply, ite_eq_left_iff.mpr fun hn ↦
          absurd ⟨by linarith [hr.1], by linarith [hr.2]⟩ hn]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [Set.indicator_of_notMem hr]; exact zero_le
  have := isFeasibleInitMeasure_academicPolyMeasure.isProbabilityMeasure
  exact ENNReal.toReal_pos hS_pos.ne' (measure_ne_top academicPolyMeasure S)
/-- Positivity of the worst-case hitting probability for `\label{ex:1}` Case 1. -/
theorem academic_worstCaseHittingProb_pos : 0 < worstCaseHittingProb 1
    academicX academicX₀ academicK academicField academicMomentIdx academicMoments :=
  academicPolyMeasure_hittingProb_pos.trans_le (le_csSup (worstCaseHittingSet_bddAbove 1
    academicX academicX₀ academicK academicField academicMomentIdx academicMoments)
    ⟨academicPolyMeasure, isFeasibleInitMeasure_academicPolyMeasure, rfl⟩)
private lemma academic_measureProgramSet_nonempty : (measureProgramSet 1
    academicX academicX₀ academicK academicField academicMomentIdx academicMoments).Nonempty :=
  (measureProgramSet_nonempty_iff_worstCaseHittingSet_nonempty zero_le_one
    isCompact_academicSets.1 (isSmoothOn_academicField _) isInvariantOn_academic
    isCompact_academicSets.2.2.isClosed).mpr
    ⟨_, ⟨academicPolyMeasure, isFeasibleInitMeasure_academicPolyMeasure, rfl⟩⟩
/-- Asymptotic convergence of the SOS and moment hierarchies for `\label{ex:1}`. -/
theorem academic_tendsto_hierarchies :
    let w := worstCaseHittingProb 1 academicX academicX₀ academicK academicField
      academicMomentIdx academicMoments
    Tendsto (fun d : ℕ ↦ sosProgramOpt d academicTGens academicXGens academicX₀Gens
        academicKGens academicFieldPoly academicMomentIdx academicMoments) atTop (𝓝 w) ∧
    Tendsto (fun d : ℕ ↦ momentProgramOpt d academicTGens academicXGens academicX₀Gens
        academicKGens academicFieldPoly academicMomentIdx academicMoments) atTop (𝓝 w) := by
  obtain ⟨hXs, hX₀s, hKs, htXs, htKs, hXa, hX₀a, hKa, htXa, htKa⟩ :=
    academic_semialgebraic_archimedean
  obtain ⟨hXc, hX₀c, hKc⟩ := isCompact_academicSets
  have hfp : ∀ z ∈ Icc 0 1 ×ˢ academicX, ∀ i : Fin 1, academicField z.1 z.2 i =
      evalXT (academicFieldPoly i) z := fun _ _ _ ↦ by
    rw [academicField_eq_polyVectorField, polyVectorField_apply]
  exact ⟨tendsto_sosProgramOpt_worstCaseHittingProb zero_le_one hXc hX₀c hKc academic_subsets.2
      htKs htXs hX₀s htKa htXa hX₀a (isSmoothOn_academicField _) isInvariantOn_academic hfp
      academic_measureProgramSet_nonempty,
    tendsto_momentProgramOpt_worstCaseHittingProb zero_le_one hXc hX₀c hKc academic_subsets.2
      hXs hKs htXs hX₀s hXa hKa htXa hX₀a (isSmoothOn_academicField _) isInvariantOn_academic hfp
      academic_measureProgramSet_nonempty⟩
/-- Lower moment ambiguity endpoint `b̄ - κ Δ` for `\label{ex:1}` Case 2. -/
def academicAmbLo (κ : ℝ) (α : Fin 1 →₀ ℕ) : ℝ := academicMoments α - κ *
  (if α = Finsupp.single 0 1 then 1 / 100 else if α = Finsupp.single 0 2 then 1 / 1000 else 0)
/-- Evaluation formula for `academicAmbLo`. -/
@[simp, grind =] theorem academicAmbLo_apply (κ : ℝ) (α : Fin 1 →₀ ℕ) : academicAmbLo κ α =
    academicMoments α - κ * (if α = Finsupp.single 0 1 then 1 / 100
      else if α = Finsupp.single 0 2 then 1 / 1000 else 0) := by rfl
/-- Upper moment ambiguity endpoint `b̄ + κ Δ` for `\label{ex:1}` Case 2. -/
def academicAmbHi (κ : ℝ) (α : Fin 1 →₀ ℕ) : ℝ := academicMoments α + κ *
  (if α = Finsupp.single 0 1 then 1 / 100 else if α = Finsupp.single 0 2 then 1 / 1000 else 0)
/-- Evaluation formula for `academicAmbHi`. -/
@[simp, grind =] theorem academicAmbHi_apply (κ : ℝ) (α : Fin 1 →₀ ℕ) : academicAmbHi κ α =
    academicMoments α + κ * (if α = Finsupp.single 0 1 then 1 / 100
      else if α = Finsupp.single 0 2 then 1 / 1000 else 0) := by rfl
private lemma ambiguity_duality_mono {n : ℕ} {X X₀ K : Set (StateSpace n)}
    (hX : IsCompact X) (hX₀ : IsCompact X₀) (hX₀X : X₀ ⊆ X) (hK : IsCompact K) (hKX : K ⊆ X)
    {f : ℝ → StateSpace n → StateSpace n} (hf : IsSmoothOn (Icc 0 1 ×ˢ X) f)
    (A : Finset (Fin n →₀ ℕ)) {b : (Fin n →₀ ℕ) → ℝ} (b_lo₁ b_hi₁ b_lo₂ b_hi₂ : (Fin n →₀ ℕ) → ℝ)
    (hne : (measureProgramSet 1 X X₀ K f A b).Nonempty)
    (hbox₁ : ∀ α ∈ A, b_lo₁ α ≤ b α ∧ b α ≤ b_hi₁ α)
    (hbox : ∀ α ∈ A, b_lo₂ α ≤ b_lo₁ α ∧ b_hi₁ α ≤ b_hi₂ α) :
    ambiguityMeasureOpt 1 X X₀ K f A b_lo₁ b_hi₁ =
      ambiguityFunctionalOpt 1 X X₀ K f A b_lo₁ b_hi₁ ∧
    ambiguityWorstCaseHittingProb 1 X X₀ K f A b_lo₁ b_hi₁ ≤
      ambiguityWorstCaseHittingProb 1 X X₀ K f A b_lo₂ b_hi₂ ∧
    ambiguityFunctionalOpt 1 X X₀ K f A b_lo₁ b_hi₁ ≤
      ambiguityFunctionalOpt 1 X X₀ K f A b_lo₂ b_hi₂ := by
  obtain ⟨_, hp_m⟩ := hne; obtain ⟨μ₀, μ, μ_T, μ_a, hmeas, _⟩ := mem_measureProgramSet_iff.mp hp_m
  exact ⟨ambiguityMeasureOpt_eq_ambiguityFunctionalOpt zero_le_one hX hX₀ hX₀X hK hKX hf
      ⟨_, mem_ambiguityMeasureSet_iff.mpr ⟨μ₀, μ, μ_T, μ_a,
        (isAmbiguityMeasureFeasible_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨b, hbox₁, hmeas⟩, rfl⟩⟩,
    ambiguityWorstCaseHittingProb_mono_box 1 X X₀ K f A hbox,
    ambiguityFunctionalOpt_mono_box 1 X X₀ K f A hbox⟩
/-- Zero-gap tightness and monotonicity under box ambiguity (`\label{ex:1}` Case 2) for
`0 ≤ κ₁ ≤ κ₂`. -/
theorem academic_ambiguity_mono {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ : κ₁ ≤ κ₂) :
    let P := ambiguityWorstCaseHittingProb 1 academicX academicX₀ academicK academicField
      academicMomentIdx
    let F := ambiguityFunctionalOpt 1 academicX academicX₀ academicK academicField
      academicMomentIdx
    P (academicAmbLo κ₁) (academicAmbHi κ₁) = F (academicAmbLo κ₁) (academicAmbHi κ₁) ∧
    P (academicAmbLo κ₁) (academicAmbHi κ₁) ≤ P (academicAmbLo κ₂) (academicAmbHi κ₂) ∧
    F (academicAmbLo κ₁) (academicAmbHi κ₁) ≤ F (academicAmbLo κ₂) (academicAmbHi κ₂) := by
  have hΔ : ∀ α : Fin 1 →₀ ℕ, (0 : ℝ) ≤ if α = Finsupp.single 0 1 then 1 / 100
      else if α = Finsupp.single 0 2 then 1 / 1000 else 0 := fun α ↦ by split_ifs <;> norm_num
  have hcp := isCompact_academicSets
  have hm := ambiguity_duality_mono hcp.1 hcp.2.1 academic_subsets.1 hcp.2.2 academic_subsets.2
    (isSmoothOn_academicField _) academicMomentIdx (academicAmbLo κ₁) (academicAmbHi κ₁)
    (academicAmbLo κ₂) (academicAmbHi κ₂) academic_measureProgramSet_nonempty
    (fun α _ ↦ ⟨by rw [academicAmbLo_apply]; linarith [mul_nonneg hκ₁ (hΔ α)],
      by rw [academicAmbHi_apply]; linarith [mul_nonneg hκ₁ (hΔ α)]⟩)
    (fun α _ ↦ by have := hΔ α; simp only [academicAmbLo_apply, academicAmbHi_apply]
                  exact ⟨by nlinarith, by nlinarith⟩)
  exact ⟨(ambiguityWorstCaseHittingProb_eq_ambiguityMeasureOpt zero_le_one hcp.1 hcp.2.1
    hcp.2.2.isClosed (isSmoothOn_academicField _) isInvariantOn_academic
    academicMomentIdx _ _).trans hm.1, hm.2⟩

/-! ### 2. Section 6.2: Object in Orbit -/

/-- Rescaled vector field `f̃(t̃, x̃)_i = (Tscale / Sx i) f(Tscale t̃, Sx ⊙ x̃)_i`. -/
def scaledField {n : ℕ} (Tscale : ℝ) (Sx : Fin n → ℝ)
    (f : ℝ → StateSpace n → StateSpace n) (t : ℝ) (x : StateSpace n) : StateSpace n :=
  WithLp.toLp 2 fun i ↦ (Tscale / Sx i) * f (Tscale * t) (WithLp.toLp 2 fun j ↦ Sx j * x.ofLp j) i
/-- Coordinate evaluation formula for `scaledField`. -/
@[simp, grind =] theorem scaledField_apply {n : ℕ} (Tscale : ℝ) (Sx : Fin n → ℝ)
    (f : ℝ → StateSpace n → StateSpace n) (t : ℝ) (x : StateSpace n) (i : Fin n) :
    scaledField Tscale Sx f t x i =
      (Tscale / Sx i) * f (Tscale * t) (WithLp.toLp 2 fun j ↦ Sx j * x.ofLp j) i := by rfl
/-- Rescaled trajectory `γ̃(t̃)_i = γ(Tscale t̃)_i / Sx i`. -/
def scaledTrajectory {n : ℕ} (Tscale : ℝ) (Sx : Fin n → ℝ) (γ : ℝ → StateSpace n)
    (t : ℝ) : StateSpace n := WithLp.toLp 2 fun i ↦ γ (Tscale * t) i / Sx i
/-- Coordinate evaluation formula for `scaledTrajectory`. -/
@[simp, grind =] theorem scaledTrajectory_apply {n : ℕ} (Tscale : ℝ) (Sx : Fin n → ℝ)
    (γ : ℝ → StateSpace n) (t : ℝ) (i : Fin n) :
    scaledTrajectory Tscale Sx γ t i = γ (Tscale * t) i / Sx i := by rfl

/-- State-time rescaling preserves admissible ODE trajectories. -/
theorem scaledTrajectory_isTrajectoryOn {n : ℕ} {Tscale T : ℝ} (hTs : 0 < Tscale) (_hT : 0 ≤ T)
    {Sx : Fin n → ℝ} (hSx : ∀ i, Sx i ≠ 0) {X : Set (StateSpace n)}
    {f : ℝ → StateSpace n → StateSpace n} {x₀ : StateSpace n} {γ : ℝ → StateSpace n}
    (hγ : IsTrajectoryOn (Tscale * T) X f x₀ γ) :
    IsTrajectoryOn T {x | (WithLp.toLp 2 fun j ↦ Sx j * x.ofLp j) ∈ X}
      (scaledField Tscale Sx f) (WithLp.toLp 2 fun i ↦ x₀.ofLp i / Sx i)
      (scaledTrajectory Tscale Sx γ) := by
  let L : StateSpace n →L[ℝ] StateSpace n := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ v.ofLp i / Sx i
      map_add' := fun u v ↦ by ext i; simp [add_div]
      map_smul' := fun c v ↦ by ext i; simp [mul_div_assoc] }
  have hmap : MapsTo (fun t : ℝ ↦ Tscale * t) (Icc 0 T) (Icc 0 (Tscale * T)) := fun t ht ↦
    ⟨mul_nonneg hTs.le ht.1, mul_le_mul_of_nonneg_left ht.2 hTs.le⟩
  have heq (t : ℝ) : (WithLp.toLp 2 fun j ↦ Sx j * (scaledTrajectory Tscale Sx γ t).ofLp j) =
      γ (Tscale * t) := by ext j; simp [scaledTrajectory_apply, mul_div_cancel₀ _ (hSx j)]
  refine ⟨L.continuous.comp_continuousOn
      (hγ.1.comp (continuous_const.mul continuous_id).continuousOn hmap),
    by ext i; simp [scaledTrajectory_apply, hγ.2.1], fun t ht ↦ by
      change (WithLp.toLp 2 fun j ↦ Sx j * (scaledTrajectory Tscale Sx γ t).ofLp j) ∈ X
      rw [heq]; exact hγ.2.2.1 _ (hmap ht), fun t ht ↦ ?_⟩
  have hm : HasDerivWithinAt (fun s : ℝ ↦ Tscale * s) Tscale (Icc 0 T) t :=
    ((hasDerivAt_id t).const_mul Tscale).hasDerivWithinAt.congr_deriv (by simp)
  exact (L.hasFDerivAt.comp_hasDerivWithinAt t ((hγ.2.2.2 (Tscale * t) (hmap ht)).scomp t hm
    hmap)).congr_deriv (by ext i; rw [scaledField_apply, heq]; dsimp [L]; ring)

/-- Planar two-body gravitational acceleration `-ϖ r ‖r‖₂⁻³`. -/
def twoBodyAccel (ϖ : ℝ) (r : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ -ϖ * (Real.sqrt (r 0 ^ 2 + r 1 ^ 2) ^ 3)⁻¹ * r i
/-- Evaluation formula for `twoBodyAccel`. -/
@[simp, grind =] theorem twoBodyAccel_apply (ϖ : ℝ) (r : Fin 2 → ℝ) (i : Fin 2) :
    twoBodyAccel ϖ r i = -ϖ * (Real.sqrt (r 0 ^ 2 + r 1 ^ 2) ^ 3)⁻¹ * r i := by rfl
/-- Planar two-body first-order ODE field. -/
def twoBodyField (ϖ : ℝ) (_ : ℝ) (x : StateSpace 4) : StateSpace 4 := WithLp.toLp 2
  ![x.ofLp 2, x.ofLp 3, twoBodyAccel ϖ ![x.ofLp 0, x.ofLp 1] 0,
    twoBodyAccel ϖ ![x.ofLp 0, x.ofLp 1] 1]
/-- Coordinate evaluation formula for `twoBodyField`. -/
@[simp, grind =] theorem twoBodyField_apply (ϖ t : ℝ) (x : StateSpace 4) (i : Fin 4) :
    twoBodyField ϖ t x i = ![x.ofLp 2, x.ofLp 3,
      twoBodyAccel ϖ ![x.ofLp 0, x.ofLp 1] 0, twoBodyAccel ϖ ![x.ofLp 0, x.ofLp 1] 1] i := by rfl
/-- 2nd-order Taylor poly of `twoBodyField ϖ` around `(r0, 0, 0, v0)`. -/
def twoBodyTaylorPoly (ϖ r0 : ℝ) : Fin 4 → MvPolynomial (Fin 5) ℝ :=
  ![X (Fin.castSucc 2), X (Fin.castSucc 3),
    C (-6 * ϖ / r0 ^ 2) + C (8 * ϖ / r0 ^ 3) * X (Fin.castSucc 0) -
      C (3 * ϖ / r0 ^ 4) * X (Fin.castSucc 0) ^ 2 +
      C (3 / 2 * ϖ / r0 ^ 4) * X (Fin.castSucc 1) ^ 2,
    C (-4 * ϖ / r0 ^ 3) * X (Fin.castSucc 1) +
      C (3 * ϖ / r0 ^ 4) * X (Fin.castSucc 0) * X (Fin.castSucc 1)]
private lemma inv_sqrt_cube_d {x y : ℝ} (hx : 0 < x) :
    HasDerivAt (fun s : ℝ ↦ (Real.sqrt (x ^ 2 + s ^ 2) ^ 3)⁻¹)
      (-3 * y * (Real.sqrt (x ^ 2 + y ^ 2) ^ 5)⁻¹) y := by
  have hρ : 0 < x ^ 2 + y ^ 2 := by positivity
  have hsne : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
  have hg : HasDerivAt (fun s ↦ Real.sqrt (x ^ 2 + s ^ 2)) (y / Real.sqrt (x ^ 2 + y ^ 2)) y :=
    ((Real.hasDerivAt_sqrt hρ.ne').comp y ((hasDerivAt_pow 2 y).const_add (x ^ 2))).congr_deriv
      (by simp [div_eq_mul_inv]; ring)
  refine ((hg.pow 3).inv (pow_ne_zero 3 hsne)).congr_deriv ?_
  dsimp only [Nat.cast_ofNat]
  exact (show -(3 * Real.sqrt (x ^ 2 + y ^ 2) ^ 2 * (y / Real.sqrt (x ^ 2 + y ^ 2))) /
    (Real.sqrt (x ^ 2 + y ^ 2) ^ 3) ^ 2 = -3 * y * (Real.sqrt (x ^ 2 + y ^ 2) ^ 5)⁻¹ by
      field_simp [hsne])
private lemma accel_y_d {ϖ x y : ℝ} (hx : 0 < x) : HasDerivAt (fun s ↦ twoBodyAccel ϖ ![x, s] 0)
    (3 * ϖ * x * y * (Real.sqrt (x ^ 2 + y ^ 2) ^ 5)⁻¹) y ∧
    HasDerivAt (fun s ↦ twoBodyAccel ϖ ![x, s] 1) (-ϖ * (Real.sqrt (x ^ 2 + y ^ 2) ^ 3)⁻¹ +
      3 * ϖ * y ^ 2 * (Real.sqrt (x ^ 2 + y ^ 2) ^ 5)⁻¹) y :=
  ⟨(show (fun s ↦ twoBodyAccel ϖ ![x, s] 0) = fun s ↦ (-ϖ * x) * (Real.sqrt (x ^ 2 + s ^ 2) ^ 3)⁻¹
    from by ext s; simp; ring) ▸ ((inv_sqrt_cube_d hx).const_mul _).congr_deriv (by ring),
  (show (fun s ↦ twoBodyAccel ϖ ![x, s] 1) = fun s ↦ (-ϖ * s) * (Real.sqrt (x ^ 2 + s ^ 2) ^ 3)⁻¹
    from by ext s; simp; ring) ▸
    (((hasDerivAt_id y).const_mul (-ϖ)).mul (inv_sqrt_cube_d hx)).congr_deriv (by simp; ring)⟩
private lemma deriv_quad {f : ℝ → ℝ} (a b c x : ℝ) (h : ∀ s, f s = a + b * s + c * s ^ 2) :
    deriv f x = b + 2 * c * x := (funext h) ▸ ((((hasDerivAt_id x).const_mul b).const_add a).add
  ((hasDerivAt_pow 2 x).const_mul c) |>.congr_deriv (by simp; ring)).deriv
private lemma deriv_on_Ioi {f g : ℝ → ℝ} {r0 : ℝ} (hr0 : 0 < r0)
    (h : ∀ x ∈ Ioi (0 : ℝ), f x = g x) : deriv f r0 = deriv g r0 :=
  (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hr0) h).deriv_eq
private lemma tb_deriv (ϖ r0 v0 t : ℝ) :
    (∀ x, deriv (fun x' ↦ evalXT (twoBodyTaylorPoly ϖ r0 2)
      (t, WithLp.toLp 2 ![x', 0, 0, v0])) x = 8 * ϖ / r0 ^ 3 - 6 * ϖ / r0 ^ 4 * x) ∧
    (∀ x y, deriv (fun y' ↦ evalXT (twoBodyTaylorPoly ϖ r0 2)
      (t, WithLp.toLp 2 ![x, y', 0, v0])) y = 3 * ϖ / r0 ^ 4 * y) ∧
    (∀ x y, deriv (fun y' ↦ evalXT (twoBodyTaylorPoly ϖ r0 3)
      (t, WithLp.toLp 2 ![x, y', 0, v0])) y = -4 * ϖ / r0 ^ 3 + 3 * ϖ / r0 ^ 4 * x) :=
  ⟨fun x ↦ by rw [deriv_quad (-6 * ϖ / r0 ^ 2) (8 * ϖ / r0 ^ 3) (-(3 * ϖ / r0 ^ 4)) x
      (fun s ↦ by simp [twoBodyTaylorPoly, evalXT_apply]; ring)]; ring,
   fun x y ↦ by rw [deriv_quad (-6 * ϖ / r0 ^ 2 + 8 * ϖ / r0 ^ 3 * x - 3 * ϖ / r0 ^ 4 * x ^ 2) 0
      (3 / 2 * ϖ / r0 ^ 4) y (fun s ↦ by simp [twoBodyTaylorPoly, evalXT_apply])]; ring,
   fun x y ↦ by rw [deriv_quad 0 (-4 * ϖ / r0 ^ 3 + 3 * ϖ / r0 ^ 4 * x) 0 y
      (fun s ↦ by simp [twoBodyTaylorPoly, evalXT_apply]; ring)]; ring⟩

/-- `twoBodyTaylorPoly ϖ r0` matches `twoBodyField ϖ` in value at `(r0, 0, 0, v0)` and in all
first and second partial derivatives at `(r0, 0)` for `0 < r0`. -/
theorem twoBodyTaylor_deriv_match {ϖ r0 : ℝ} (v0 t : ℝ) (hr0 : 0 < r0) :
    let z0 := WithLp.toLp 2 ![r0, 0, 0, v0]
    let p2 := fun x y ↦ evalXT (twoBodyTaylorPoly ϖ r0 2) (t, WithLp.toLp 2 ![x, y, 0, v0])
    let p3 := fun x y ↦ evalXT (twoBodyTaylorPoly ϖ r0 3) (t, WithLp.toLp 2 ![x, y, 0, v0])
    twoBodyField ϖ t z0 = polyVectorField (twoBodyTaylorPoly ϖ r0) t z0 ∧
    deriv (fun x ↦ twoBodyAccel ϖ ![x, 0] 0) r0 = deriv (fun x ↦ p2 x 0) r0 ∧
    deriv (fun x ↦ twoBodyAccel ϖ ![x, 0] 1) r0 = deriv (fun x ↦ p3 x 0) r0 ∧
    deriv (fun y ↦ twoBodyAccel ϖ ![r0, y] 0) 0 = deriv (fun y ↦ p2 r0 y) 0 ∧
    deriv (fun y ↦ twoBodyAccel ϖ ![r0, y] 1) 0 = deriv (fun y ↦ p3 r0 y) 0 ∧
    deriv (fun x ↦ deriv (fun x' ↦ twoBodyAccel ϖ ![x', 0] 0) x) r0 =
      deriv (fun x ↦ deriv (fun x' ↦ p2 x' 0) x) r0 ∧
    deriv (fun x ↦ deriv (fun x' ↦ twoBodyAccel ϖ ![x', 0] 1) x) r0 =
      deriv (fun x ↦ deriv (fun x' ↦ p3 x' 0) x) r0 ∧
    deriv (fun x ↦ deriv (fun y ↦ twoBodyAccel ϖ ![x, y] 0) 0) r0 =
      deriv (fun x ↦ deriv (fun y ↦ p2 x y) 0) r0 ∧
    deriv (fun x ↦ deriv (fun y ↦ twoBodyAccel ϖ ![x, y] 1) 0) r0 =
      deriv (fun x ↦ deriv (fun y ↦ p3 x y) 0) r0 ∧
    deriv (fun y ↦ deriv (fun y' ↦ twoBodyAccel ϖ ![r0, y'] 0) y) 0 =
      deriv (fun y ↦ deriv (fun y' ↦ p2 r0 y') y) 0 ∧
    deriv (fun y ↦ deriv (fun y' ↦ twoBodyAccel ϖ ![r0, y'] 1) y) 0 =
      deriv (fun y ↦ deriv (fun y' ↦ p3 r0 y') y) 0 := by
  obtain ⟨tdx, tdy2, tdy3⟩ := tb_deriv ϖ r0 v0 t
  have hdx0 : ∀ x ∈ Ioi (0 : ℝ), deriv (fun x' ↦ twoBodyAccel ϖ ![x', 0] 0) x =
      2 * ϖ * (x ^ 3)⁻¹ := fun x hx ↦ (deriv_on_Ioi hx fun x' hx' ↦ by
    simp [Real.sqrt_sq hx'.le]; field_simp [hx'.ne']).trans
      ((((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx.ne')).const_mul (-ϖ)).congr_deriv
        (by field_simp [hx.ne']; ring)).deriv
  have hdy0 : ∀ x ∈ Ioi (0 : ℝ), deriv (fun y ↦ twoBodyAccel ϖ ![x, y] 0) 0 = 0 :=
    fun x hx ↦ by simpa using (accel_y_d (ϖ := ϖ) (x := x) (y := 0) hx).1.deriv
  have hdy1 : ∀ x ∈ Ioi (0 : ℝ), deriv (fun y ↦ twoBodyAccel ϖ ![x, y] 1) 0 = -ϖ * (x ^ 3)⁻¹ :=
    fun x hx ↦ by simpa [Real.sqrt_sq hx.le] using (accel_y_d (x := x) (y := 0) hx).2.deriv
  have hpow3 (c : ℝ) : deriv (fun x ↦ c * (x ^ 3)⁻¹) r0 = -3 * c * (r0 ^ 4)⁻¹ :=
    ((((hasDerivAt_pow 3 r0).inv (pow_ne_zero 3 hr0.ne')).const_mul c).congr_deriv
      (by field_simp [hr0.ne']; ring)).deriv
  have hd5 : DifferentiableAt ℝ (fun y : ℝ ↦ (Real.sqrt (r0 ^ 2 + y ^ 2) ^ 5)⁻¹) 0 := by
    fun_prop (disch := positivity)
  have hd1 : HasDerivAt (fun y : ℝ ↦ -ϖ * (Real.sqrt (r0 ^ 2 + y ^ 2) ^ 3)⁻¹) 0 0 := by
    simpa using (inv_sqrt_cube_d (x := r0) (y := 0) hr0).const_mul (-ϖ)
  have hd2 : HasDerivAt (fun y : ℝ ↦ 3 * ϖ * y ^ 2 * (Real.sqrt (r0 ^ 2 + y ^ 2) ^ 5)⁻¹) 0 0 :=
    (((hasDerivAt_pow 2 (0 : ℝ)).const_mul _).mul hd5.hasDerivAt).congr_deriv (by simp)
  have hm : HasDerivAt (fun y : ℝ ↦ 3 * ϖ * r0 * y * (Real.sqrt (r0 ^ 2 + y ^ 2) ^ 5)⁻¹)
      (3 * ϖ * r0 * (r0 ^ 5)⁻¹) 0 := (((hasDerivAt_id (0 : ℝ)).const_mul _).mul
    hd5.hasDerivAt).congr_deriv (by simp [Real.sqrt_sq hr0.le])
  refine ⟨?_, by rw [hdx0 r0 hr0, tdx]; field_simp [hr0.ne']; ring,
    by simp [twoBodyTaylorPoly, evalXT_apply], by rw [hdy0 r0 hr0, tdy2]; ring,
    by rw [hdy1 r0 hr0, tdy3]; field_simp [hr0.ne']; ring,
    by rw [deriv_on_Ioi hr0 hdx0, hpow3 (2 * ϖ), deriv_quad (8 * ϖ / r0 ^ 3)
        (-(6 * ϖ / r0 ^ 4)) 0 r0 (fun x ↦ by rw [tdx]; ring)]; field_simp [hr0.ne']; ring,
    by simp [twoBodyTaylorPoly, evalXT_apply],
    by rw [deriv_on_Ioi hr0 hdy0, deriv_quad (f := fun x ↦ deriv (fun y' ↦
        evalXT (twoBodyTaylorPoly ϖ r0 2) (t, WithLp.toLp 2 ![x, y', 0, v0])) 0) 0 0 0 r0
        (fun x ↦ by rw [tdy2]; ring), deriv_const]; ring,
    by rw [deriv_on_Ioi hr0 hdy1, hpow3 (-ϖ), deriv_quad (-4 * ϖ / r0 ^ 3) (3 * ϖ / r0 ^ 4) 0 r0
        (fun x ↦ by rw [tdy3]; ring)]; field_simp [hr0.ne']; ring,
    by rw [funext fun y ↦ (accel_y_d (x := r0) (y := y) hr0).1.deriv, hm.deriv,
        deriv_quad 0 (3 * ϖ / r0 ^ 4) 0 0 (fun y ↦ by rw [tdy2]; ring)]
       field_simp [hr0.ne']; ring,
    by rw [funext fun y ↦ (accel_y_d (x := r0) (y := y) hr0).2.deriv,
        show (fun y ↦ -ϖ * (Real.sqrt (r0 ^ 2 + y ^ 2) ^ 3)⁻¹ + 3 * ϖ * y ^ 2 *
          (Real.sqrt (r0 ^ 2 + y ^ 2) ^ 5)⁻¹) = (fun y ↦ -ϖ * (Real.sqrt (r0 ^ 2 + y ^ 2) ^ 3)⁻¹)
          + (fun y ↦ 3 * ϖ * y ^ 2 * (Real.sqrt (r0 ^ 2 + y ^ 2) ^ 5)⁻¹) from rfl,
        (hd1.add hd2).deriv, deriv_quad (-4 * ϖ / r0 ^ 3 + 3 * ϖ / r0 ^ 4 * r0) 0 0 0
          (fun y ↦ by rw [tdy3]; ring)]; ring⟩
  · ext i; fin_cases i <;>
      simp [twoBodyField_apply, polyVectorField_apply, twoBodyTaylorPoly, evalXT_apply]
    simpa [Real.sqrt_sq hr0.le] using by field_simp [hr0.ne']; ring

/-- Scaled second-order orbital polynomial dynamics. -/
def orbitScaledPoly : Fin 4 → MvPolynomial (Fin 5) ℝ :=
  ![C (357143 / 1000000) * X (Fin.castSucc 2), C (833333 / 1000000) * X (Fin.castSucc 3),
    C (-512981 / 100000) + C (701205 / 100000) * X (Fin.castSucc 0) - C (269576 / 100000) *
      X (Fin.castSucc 0) ^ 2 + C (247569 / 1000000) * X (Fin.castSucc 1) ^ 2,
    C (-150258 / 100000) * X (Fin.castSucc 1) +
      C (115532 / 100000) * X (Fin.castSucc 0) * X (Fin.castSucc 1)]
/-- Scaled orbital polynomial vector field. -/
def orbitScaledPolyField : ℝ → StateSpace 4 → StateSpace 4 := polyVectorField orbitScaledPoly
/-- `orbitScaledPolyField` is smooth everywhere. -/
theorem isSmoothOn_orbitScaledPolyField (S : Set (ℝ × StateSpace 4)) :
    IsSmoothOn S orbitScaledPolyField := isSmoothOn_polyVectorField orbitScaledPoly S
/-- Mean scaled initial state `(0.9754, 0, 0, 1.08)` of `\label{ex:3}`. -/
def orbitCenterX₀ : StateSpace 4 := WithLp.toLp 2 ![9754 / 10000, 0, 0, 108 / 100]
/-- Scaled initial ball `X̃₀ = {x | ‖x - x₀‖^2 ≤ 0.1}`. -/
def orbitX₀ : Set (StateSpace 4) := {x | ‖x - orbitCenterX₀‖ ^ 2 ≤ 1 / 10}
/-- Scaled ambient state ball `X̃ = {x | ‖x‖^2 ≤ 4}`. -/
def orbitX : Set (StateSpace 4) := {x | ‖x‖ ^ 2 ≤ 4}
/-- Membership characterization for `orbitX₀`. -/
@[simp, grind =] theorem mem_orbitX₀_iff {x : StateSpace 4} :
    x ∈ orbitX₀ ↔ ‖x - orbitCenterX₀‖ ^ 2 ≤ 1 / 10 := Iff.rfl
/-- Membership characterization for `orbitX`. -/
@[simp, grind =] theorem mem_orbitX_iff {x : StateSpace 4} : x ∈ orbitX ↔ ‖x‖ ^ 2 ≤ 4 := Iff.rfl
/-- `orbitX₀ ⊆ orbitX`. -/
theorem orbitX₀_subset_orbitX : orbitX₀ ⊆ orbitX := fun x hx ↦ by
  have hc := (abs_le_of_sq_le_sq' (show ‖orbitCenterX₀‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 by
    rw [PiLp.norm_sq_eq_of_L2]; simp [orbitCenterX₀, Fin.sum_univ_four]; norm_num)
    (by norm_num)).2
  have hd := (abs_le_of_sq_le_sq' (by nlinarith [show ‖x - orbitCenterX₀‖ ^ 2 ≤ 1 / 10 from hx] :
    ‖x - orbitCenterX₀‖ ^ 2 ≤ (1 / 2) ^ 2) (by norm_num)).2
  have hx_le : ‖x‖ ≤ 2 := (norm_le_insert' x orbitCenterX₀).trans (by linarith)
  rw [mem_orbitX_iff]; nlinarith [norm_nonneg x]
/-- Center `r̃₁ = (0.81, 0.84)` of `K₁`. -/
def orbitR₁ : Fin 2 → ℝ := ![81 / 100, 84 / 100]
/-- Center `r̃₂ = (1, 0.6)` of `K₂`. -/
def orbitR₂ : Fin 2 → ℝ := ![1, 6 / 10]
/-- Center `r̃₃ = (0.4, 0.6)` of `K₃`. -/
def orbitR₃ : Fin 2 → ℝ := ![4 / 10, 6 / 10]
/-- Static positional unsafe ball `K` intersected with `orbitX`. -/
def orbitK (rCenter : Fin 2 → ℝ) : Set (StateSpace 4) :=
  {x | x ∈ orbitX ∧ (x.ofLp 0 - rCenter 0) ^ 2 + (x.ofLp 1 - rCenter 1) ^ 2 ≤ 1 / 100}
/-- Membership characterization for `orbitK`. -/
@[simp, grind =] theorem mem_orbitK_iff {rCenter : Fin 2 → ℝ} {x : StateSpace 4} :
    x ∈ orbitK rCenter ↔
      x ∈ orbitX ∧ (x.ofLp 0 - rCenter 0) ^ 2 + (x.ofLp 1 - rCenter 1) ^ 2 ≤ 1 / 100 := Iff.rfl
/-- `orbitK rCenter ⊆ orbitX`. -/
theorem orbitK_subset_orbitX (rCenter : Fin 2 → ℝ) : orbitK rCenter ⊆ orbitX := fun _ hx ↦ hx.1
/-- Time-varying unsafe ball `K_xt` of `\label{ex:3}` Case 3. -/
def orbitMovingK : Set (ℝ × StateSpace 4) := {z | z.1 ∈ Icc 0 1 ∧ z.2 ∈ orbitX ∧
  (z.2.ofLp 0 - (81 / 100 - (1 / 10) * z.1)) ^ 2 +
    (z.2.ofLp 1 - (84 / 100 - (1 / 10) * z.1)) ^ 2 ≤ 1 / 200}
/-- Membership characterization for `orbitMovingK`. -/
@[simp, grind =] theorem mem_orbitMovingK_iff {z : ℝ × StateSpace 4} :
    z ∈ orbitMovingK ↔ z.1 ∈ Icc 0 1 ∧ z.2 ∈ orbitX ∧
      (z.2.ofLp 0 - (81 / 100 - (1 / 10) * z.1)) ^ 2 +
        (z.2.ofLp 1 - (84 / 100 - (1 / 10) * z.1)) ^ 2 ≤ 1 / 200 := Iff.rfl

/-- Compactness of `orbitX`, `orbitX₀`, `orbitK rCenter`, and `orbitMovingK`. -/
theorem isCompact_orbitSets (rCenter : Fin 2 → ℝ) : IsCompact orbitX ∧ IsCompact orbitX₀ ∧
    IsCompact (orbitK rCenter) ∧ IsCompact orbitMovingK := by
  have hc (i : Fin 4) : Continuous fun x : StateSpace 4 ↦ x.ofLp i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hX : IsCompact orbitX := (show orbitX = Metric.closedBall (0 : StateSpace 4) 2 from by
    ext x; rw [mem_orbitX_iff, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun h ↦ (abs_le_of_sq_le_sq' (by nlinarith) (by norm_num)).2,
      fun h ↦ by nlinarith [norm_nonneg x]⟩) ▸ isCompact_closedBall 0 2
  refine ⟨hX, hX.of_isClosed_subset (isClosed_Iic.preimage
      ((continuous_id.sub continuous_const).norm.pow 2)) orbitX₀_subset_orbitX,
    hX.of_isClosed_subset (hX.isClosed.inter (isClosed_Iic.preimage ((((hc 0).sub
      continuous_const).pow 2).add (((hc 1).sub continuous_const).pow 2))))
      (orbitK_subset_orbitX rCenter),
    (isCompact_Icc.prod hX).of_isClosed_subset ((isClosed_Icc.preimage continuous_fst).inter
      ((hX.isClosed.preimage continuous_snd).inter (isClosed_Iic.preimage
        (((((hc 0).comp continuous_snd).sub (continuous_const.sub (continuous_const.mul
          continuous_fst))).pow 2).add ((((hc 1).comp continuous_snd).sub (continuous_const.sub
            (continuous_const.mul continuous_fst))).pow 2))))) fun _ hz ↦ ⟨hz.1, hz.2.1⟩⟩
/-- Time generator pair for `[0, 1]`. -/
def orbitTGens : Fin 2 → MvPolynomial (Fin 1) ℝ := academicTGens
/-- Quadratic ball generator for `orbitX`. -/
def orbitXGens : Fin 1 → MvPolynomial (Fin 4) ℝ := fun _ ↦ C 4 - ∑ i : Fin 4, X i ^ 2
/-- Quadratic ball generator for `orbitX₀`. -/
def orbitX₀Gens : Fin 1 → MvPolynomial (Fin 4) ℝ := fun _ ↦ C (1 / 10) -
  ∑ i : Fin 4, (X i - C (orbitCenterX₀.ofLp i)) ^ 2
/-- Semialgebraic generators for `orbitK rCenter`. -/
def orbitKGens (rCenter : Fin 2 → ℝ) : Fin 2 → MvPolynomial (Fin 4) ℝ := ![orbitXGens 0,
  C (1 / 100) - ((X 0 - C (rCenter 0)) ^ 2 + (X 1 - C (rCenter 1)) ^ 2)]
/-- Joint space-time semialgebraic generators for `orbitMovingK` (`\label{ex:3}` Case 3). -/
def orbitMovingKGens : Fin 4 → MvPolynomial (Fin 5) ℝ :=
  ![liftTimePoly 4 (orbitTGens 0), liftTimePoly 4 (orbitTGens 1),
    liftSpacePoly 4 (orbitXGens 0),
    C (1 / 200) - ((X (Fin.castSucc 0) - (C (81 / 100) - C (1 / 10) * X (Fin.last 4))) ^ 2 +
      (X (Fin.castSucc 1) - (C (84 / 100) - C (1 / 10) * X (Fin.last 4))) ^ 2)]
private lemma orbit4_arch {ι : Type*} {g : ι → MvPolynomial (Fin 4) ℝ}
    (j0 : ι) (hj : g j0 = orbitXGens 0) :
    (AddSubmonoid.quadraticModuleClosure (Set.range g)).IsArchimedeanQuadraticModule :=
  AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq.mpr
    ⟨AddSubmonoid.isQuadraticModule_quadraticModuleClosure _, 4,
      AddSubmonoid.subset_quadraticModuleClosure _
        ⟨j0, by rw [hj, orbitXGens, ← C_eq_natCast]; simp⟩⟩
private lemma archimedean_xt_orbit4 {ιX : Type*} {g : ιX → MvPolynomial (Fin 4) ℝ}
    (j0 : ιX) (hj : g j0 = orbitXGens 0) : (AddSubmonoid.quadraticModuleClosure
      (Set.range (xtGenerators orbitTGens g))).IsArchimedeanQuadraticModule := by
  let M := AddSubmonoid.quadraticModuleClosure (Set.range (xtGenerators orbitTGens g))
  have hM := AddSubmonoid.isQuadraticModule_quadraticModuleClosure
    (Set.range (xtGenerators orbitTGens g))
  refine AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq.mpr ⟨hM, 5, ?_⟩
  let τ : MvPolynomial (Fin 5) ℝ := X (Fin.last 4)
  have ht0 : τ ∈ M := AddSubmonoid.subset_quadraticModuleClosure _
    ⟨Sum.inl 0, by simp [orbitTGens, academicTGens, box1Gens, liftTimePoly_def, τ]⟩
  have ht1 : 1 - τ ∈ M := AddSubmonoid.subset_quadraticModuleClosure _
    ⟨Sum.inl 1, by simp [orbitTGens, academicTGens, box1Gens, liftTimePoly_def, τ]⟩
  have hX4 : ((4 : ℕ) : MvPolynomial (Fin 5) ℝ) - ∑ i : Fin 4, X (Fin.castSucc i) ^ 2 ∈ M :=
    AddSubmonoid.subset_quadraticModuleClosure _ ⟨Sum.inr j0, by
      rw [xtGenerators_inr, hj, orbitXGens, liftSpacePoly_def, map_sub, map_sum,
        ← C_eq_natCast]; simp⟩
  have ht_bd : 1 - τ ^ 2 ∈ M := (show 1 - τ ^ 2 = (1 - τ) + τ ^ 2 * (1 - τ) +
      (1 - τ) ^ 2 * τ by ring) ▸ M.add_mem (M.add_mem ht1 (hM.sq_mul_mem τ ht1))
    (hM.sq_mul_mem (1 - τ) ht0)
  rw [show ((5 : ℕ) : MvPolynomial (Fin 5) ℝ) - ∑ i : Fin 5, X i ^ 2 = (1 - τ ^ 2) +
      (((4 : ℕ) : MvPolynomial (Fin 5) ℝ) - ∑ i : Fin 4, X (Fin.castSucc i) ^ 2) from
    by rw [Fin.sum_univ_castSucc]; simp [τ]; ring]
  exact M.add_mem ht_bd hX4

/-- Semialgebraic descriptions and Archimedean quadratic modules for `\label{ex:3}`. -/
theorem orbit_semialgebraic_archimedean (rCenter : Fin 2 → ℝ) :
    (orbitX = semialgebraicSetSpace orbitXGens) ∧
    (orbitX₀ = semialgebraicSetSpace orbitX₀Gens) ∧
    (orbitK rCenter = semialgebraicSetSpace (orbitKGens rCenter)) ∧
    (Icc 0 1 ×ˢ orbitX = semialgebraicSetXT orbitTGens orbitXGens) ∧
    (Icc 0 1 ×ˢ orbitK rCenter = semialgebraicSetXT orbitTGens (orbitKGens rCenter)) ∧
    (AddSubmonoid.quadraticModuleClosure (Set.range orbitXGens)).IsArchimedeanQuadraticModule ∧
    (AddSubmonoid.quadraticModuleClosure
      (Set.range (orbitKGens rCenter))).IsArchimedeanQuadraticModule ∧
    (AddSubmonoid.quadraticModuleClosure
      (Set.range orbitX₀Gens)).IsArchimedeanQuadraticModule ∧
    (AddSubmonoid.quadraticModuleClosure
      (Set.range (xtGenerators orbitTGens orbitXGens))).IsArchimedeanQuadraticModule ∧
    (AddSubmonoid.quadraticModuleClosure
      (Set.range (xtGenerators orbitTGens (orbitKGens rCenter)))).IsArchimedeanQuadraticModule :=
  ⟨by ext; simp [PiLp.norm_sq_eq_of_L2, orbitXGens, sub_nonneg],
    by ext; simp [PiLp.norm_sq_eq_of_L2, orbitX₀Gens, sub_nonneg],
    by ext; simp [orbitKGens, PiLp.norm_sq_eq_of_L2, orbitXGens, sub_nonneg],
    by ext; simp [orbitTGens, academicTGens, box1Gens, orbitXGens, PiLp.norm_sq_eq_of_L2,
      sub_nonneg],
    by ext; simp [orbitTGens, academicTGens, box1Gens, orbitKGens, orbitXGens,
      PiLp.norm_sq_eq_of_L2, sub_nonneg], orbit4_arch 0 rfl, orbit4_arch 0 rfl, by
      let M := AddSubmonoid.quadraticModuleClosure (Set.range orbitX₀Gens)
      have hM := AddSubmonoid.isQuadraticModule_quadraticModuleClosure (Set.range orbitX₀Gens)
      refine AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq.mpr ⟨hM, 5, ?_⟩
      have hd_nn : (0 : ℝ) ≤ 5 - 2 / 10 - 2 * ∑ i : Fin 4, orbitCenterX₀.ofLp i ^ 2 := by
        simp [orbitCenterX₀, Fin.sum_univ_four]; norm_num
      have hC2 : (2 : MvPolynomial (Fin 4) ℝ) = C 2 := by
        rw [show (2 : MvPolynomial (Fin 4) ℝ) = ((2 : ℕ) : MvPolynomial (Fin 4) ℝ) from rfl,
          ← C_eq_natCast]; simp
      have h0 : orbitX₀Gens 0 ∈ M := AddSubmonoid.subset_quadraticModuleClosure _ ⟨0, rfl⟩
      rw [show ((5 : ℕ) : MvPolynomial (Fin 4) ℝ) - ∑ i : Fin 4, X i ^ 2 = (orbitX₀Gens 0 +
          orbitX₀Gens 0) + (∑ i : Fin 4, (X i - C (2 * orbitCenterX₀.ofLp i)) ^ 2) +
          C (Real.sqrt (5 - 2 / 10 - 2 * ∑ i : Fin 4, orbitCenterX₀.ofLp i ^ 2)) ^ 2 from by
        rw [← map_pow, Real.sq_sqrt hd_nn, ← C_eq_natCast, show C (σ := Fin 4)
            (5 - 2 / 10 - 2 * ∑ i : Fin 4, orbitCenterX₀.ofLp i ^ 2) = C 5 - C (1 / 10) -
            C (1 / 10) - 2 * ∑ i : Fin 4, C (orbitCenterX₀.ofLp i) ^ 2 from by
          rw [hC2]; simp only [← map_pow, ← map_sum, ← map_mul, ← map_sub]; congr 1; ring]
        simp only [orbitX₀Gens, Fin.sum_univ_four, C_mul, ← hC2, Nat.cast_ofNat]; ring]
      exact M.add_mem (M.add_mem (M.add_mem h0 h0) (M.sum_mem fun _ _ ↦ hM.sq_mem _))
        (hM.sq_mem _), archimedean_xt_orbit4 0 rfl, archimedean_xt_orbit4 0 rfl⟩

/-- Moment index set `{e₁, e₂, e₃, e₄, 2 e₁, 2 e₂}` of `(40)`. -/
def orbitMomentIdx : Finset (Fin 4 →₀ ℕ) := {Finsupp.single 0 1, Finsupp.single 1 1,
  Finsupp.single 2 1, Finsupp.single 3 1, Finsupp.single 0 2, Finsupp.single 1 2}
/-- Prescribed moments `(40)` for `\label{ex:3}`. -/
def orbitMoments (α : Fin 4 →₀ ℕ) : ℝ :=
  if α = Finsupp.single 0 1 then 9754 / 10000 else if α = Finsupp.single 1 1 then 0
  else if α = Finsupp.single 2 1 then 0 else if α = Finsupp.single 3 1 then 108 / 100
  else if α = Finsupp.single 0 2 then 10015 / 10000
  else if α = Finsupp.single 1 2 then 1 / 100 else 0
/-- Evaluation formula for `orbitMoments`. -/
@[simp, grind =] theorem orbitMoments_apply (α : Fin 4 →₀ ℕ) : orbitMoments α =
    (if α = Finsupp.single 0 1 then 9754 / 10000 else if α = Finsupp.single 1 1 then 0
    else if α = Finsupp.single 2 1 then 0 else if α = Finsupp.single 3 1 then 108 / 100
    else if α = Finsupp.single 0 2 then 10015 / 10000
    else if α = Finsupp.single 1 2 then 1 / 100 else 0) := by rfl
/-- Symmetric offset witnessing the orbital variance in `orbitInitMeasure`. -/
def orbitInitDelta : StateSpace 4 :=
  WithLp.toLp 2 ![Real.sqrt (10015 / 10000 - (9754 / 10000) ^ 2), Real.sqrt (1 / 100), 0, 0]
/-- Two-point initial probability measure matching all 6 moments of `\label{eq:hadamard}`. -/
def orbitInitMeasure : Measure (StateSpace 4) :=
  (1 / 2 : ℝ≥0) • Measure.dirac (orbitCenterX₀ + orbitInitDelta) +
    (1 / 2 : ℝ≥0) • Measure.dirac (orbitCenterX₀ - orbitInitDelta)

/-- `orbitInitMeasure` is a feasible initial distribution for `\label{ex:3}`. -/
theorem orbit_moments_feasible :
    IsFeasibleInitMeasure orbitX₀ orbitMomentIdx orbitMoments orbitInitMeasure := by
  have hc0 := Real.sq_sqrt (by norm_num : 0 ≤ 10015 / 10000 - (9754 / 10000 : ℝ) ^ 2)
  have hd_sq : ‖orbitInitDelta‖ ^ 2 ≤ 1 / 10 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [orbitInitDelta, Fin.sum_univ_four, hc0]; norm_num
  refine ⟨((supportedOn_dirac (by simpa [mem_orbitX₀_iff] using hd_sq)).smul _).add
      ((supportedOn_dirac (by simpa [mem_orbitX₀_iff, sub_eq_add_neg] using hd_sq)).smul _),
    by simp [orbitInitMeasure, ENNReal.inv_two_add_inv_two], fun α hα ↦ ?_⟩
  have hint (i : Fin 4) (k : ℕ) : ∫ x, spaceMonomial (Finsupp.single i k) x ∂orbitInitMeasure =
      (1 / 2 : ℝ) * (orbitCenterX₀.ofLp i + orbitInitDelta.ofLp i) ^ k +
        (1 / 2 : ℝ) * (orbitCenterX₀.ofLp i - orbitInitDelta.ofLp i) ^ k := by
    simp_rw [fun x : StateSpace 4 ↦ show spaceMonomial (Finsupp.single i k) x = x.ofLp i ^ k from
      by rw [spaceMonomial_apply, Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj])
        (by simp)]; simp]
    rw [orbitInitMeasure, integral_add_measure ((integrable_dirac (by simp)).smul_measure_nnreal)
        ((integrable_dirac (by simp)).smul_measure_nnreal), integral_smul_nnreal_measure,
      integral_smul_nnreal_measure, integral_dirac, integral_dirac]; simp [NNReal.smul_def]
  simp only [orbitMomentIdx, Finset.mem_insert, Finset.mem_singleton] at hα
  rcases hα with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hint] <;>
    simp only [orbitCenterX₀, orbitInitDelta, orbitMoments_apply, Finsupp.single_eq_single_iff,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_div,
      Fin.reduceEq, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, and_self, and_false,
      and_true, or_self, ↓reduceIte, zero_ne_one]
  · ring
  · ring
  · ring
  · ring
  · ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  · norm_num
private lemma orbit_zero_liouville {X' : Set (StateSpace 4)} (hX' : IsCompact X')
    (hX₀X' : orbitX₀ ⊆ X') :
    let μ_T : Measure (ℝ × StateSpace 4) := Measure.map (fun x ↦ ((0 : ℝ), x)) orbitInitMeasure
    SupportedOn (Icc 0 1 ×ˢ X') μ_T ∧
      IsWeakLiouville 1 X' orbitScaledPolyField orbitInitMeasure 0 μ_T := by
  intro μ_T; have := orbit_moments_feasible.1.isFiniteMeasure
  have hm : Measurable (fun x : StateSpace 4 ↦ ((0 : ℝ), x)) :=
    measurable_const.prodMk measurable_id
  have hμT_supp : SupportedOn (Icc 0 1 ×ˢ X') μ_T := supportedOn_map orbit_moments_feasible.1
    hm.aemeasurable (measurableSet_Icc.prod hX'.isClosed.measurableSet) fun _ hx ↦
      ⟨⟨le_rfl, zero_le_one⟩, hX₀X' hx⟩
  exact ⟨hμT_supp, fun v hv ↦ by
    rw [integral_map hm.aemeasurable (hμT_supp.integrable_of_continuousOn
      (isCompact_Icc.prod hX') hv.continuous.continuousOn).aestronglyMeasurable, sub_self,
      integral_zero_measure]⟩
private lemma orbit_measureProgramSet_nonempty (rCenter : Fin 2 → ℝ) :
    (measureProgramSet 1 orbitX orbitX₀ (orbitK rCenter) orbitScaledPolyField
      orbitMomentIdx orbitMoments).Nonempty := by
  obtain ⟨hμT, hl⟩ := orbit_zero_liouville (isCompact_orbitSets rCenter).1 orbitX₀_subset_orbitX
  exact ⟨0, mem_measureProgramSet_iff.mpr ⟨orbitInitMeasure, 0, _, 0,
    (isMeasureProgramFeasible_iff _ _ _ _ _ _ _ _ _ _ _).mpr ⟨orbit_moments_feasible,
      ⟨inferInstance, by simp⟩, hμT, ⟨inferInstance, by simp⟩, hl, Measure.zero_le _⟩, by simp⟩⟩
private lemma orbit_tvMeasureSet_nonempty {X' : Set (StateSpace 4)} (hX' : IsCompact X')
    (hX₀X' : orbitX₀ ⊆ X') : (timeVaryingMeasureSet 1 X' orbitX₀ orbitMovingK
      orbitScaledPolyField orbitMomentIdx orbitMoments).Nonempty := by
  obtain ⟨hμT, hl⟩ := orbit_zero_liouville hX' hX₀X'
  exact ⟨0, mem_timeVaryingMeasureSet_iff.mpr ⟨orbitInitMeasure, 0, _, 0,
    (isTimeVaryingMeasureFeasible_iff _ _ _ _ _ _ _ _ _ _ _).mpr ⟨orbit_moments_feasible,
      ⟨inferInstance, by simp⟩, hμT, ⟨inferInstance, by simp⟩, hl, Measure.zero_le _⟩, by simp⟩⟩
/-- Asymptotic convergence of the SOS and moment hierarchies for `\label{ex:3}` Case 1
(`K₁, K₂, K₃`). -/
theorem orbit_tendsto_hierarchies (rCenter : Fin 2 → ℝ) :
    let m := measureProgramOpt 1 orbitX orbitX₀ (orbitK rCenter) orbitScaledPolyField
      orbitMomentIdx orbitMoments
    Tendsto (fun d : ℕ ↦ sosProgramOpt d orbitTGens orbitXGens orbitX₀Gens (orbitKGens rCenter)
        orbitScaledPoly orbitMomentIdx orbitMoments) atTop (𝓝 m) ∧
    Tendsto (fun d : ℕ ↦ momentProgramOpt d orbitTGens orbitXGens orbitX₀Gens (orbitKGens rCenter)
        orbitScaledPoly orbitMomentIdx orbitMoments) atTop (𝓝 m) := by
  obtain ⟨hXc, hX₀c, hKc, _⟩ := isCompact_orbitSets rCenter
  obtain ⟨hXs, hX₀s, hKs, htXs, htKs, hXa, hKa, hX₀a, htXa, htKa⟩ :=
    orbit_semialgebraic_archimedean rCenter
  have hfp : ∀ z ∈ Icc 0 1 ×ˢ orbitX, ∀ i : Fin 4, orbitScaledPolyField z.1 z.2 i =
      evalXT (orbitScaledPoly i) z := fun _ _ _ ↦ by
    rw [orbitScaledPolyField, polyVectorField_apply]
  have hne := orbit_measureProgramSet_nonempty rCenter
  have hsm := isSmoothOn_orbitScaledPolyField (Icc 0 1 ×ˢ orbitX)
  exact ⟨(measureProgramOpt_eq_functionalProgramOpt zero_le_one hXc hX₀c orbitX₀_subset_orbitX hKc
      (orbitK_subset_orbitX rCenter) hsm hne).symm ▸ tendsto_sosProgramOpt zero_le_one hXc
      orbitX₀_subset_orbitX (orbitK_subset_orbitX rCenter) htKs htXs hX₀s htKa htXa hX₀a hsm hfp
      hne, tendsto_momentProgramOpt zero_le_one hXc hX₀c orbitX₀_subset_orbitX hKc
      (orbitK_subset_orbitX rCenter) hXs hKs htXs hX₀s hXa hKa htXa hX₀a hsm hfp hne⟩
/-- Lower moment ambiguity endpoint `b̄(1 - κ)` for `\label{ex:3}` Case 2. -/
def orbitAmbLo (κ : ℝ) (α : Fin 4 →₀ ℕ) : ℝ := orbitMoments α * (1 - κ)
/-- Evaluation formula for `orbitAmbLo`. -/
@[simp, grind =] theorem orbitAmbLo_apply (κ : ℝ) (α : Fin 4 →₀ ℕ) :
    orbitAmbLo κ α = orbitMoments α * (1 - κ) := by rfl
/-- Upper moment ambiguity endpoint `b̄(1 + κ)` for `\label{ex:3}` Case 2. -/
def orbitAmbHi (κ : ℝ) (α : Fin 4 →₀ ℕ) : ℝ := orbitMoments α * (1 + κ)
/-- Evaluation formula for `orbitAmbHi`. -/
@[simp, grind =] theorem orbitAmbHi_apply (κ : ℝ) (α : Fin 4 →₀ ℕ) :
    orbitAmbHi κ α = orbitMoments α * (1 + κ) := by rfl
/-- Strong duality between measure and functional ambiguity programs and box monotonicity for
`\label{ex:3}` Case 2 (`0 ≤ κ₁ ≤ κ₂`). -/
theorem orbit_ambiguity_mono {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ : κ₁ ≤ κ₂) :
    let M := ambiguityMeasureOpt 1 orbitX orbitX₀ (orbitK orbitR₁) orbitScaledPolyField
      orbitMomentIdx
    let P := ambiguityWorstCaseHittingProb 1 orbitX orbitX₀ (orbitK orbitR₁) orbitScaledPolyField
      orbitMomentIdx
    let F := ambiguityFunctionalOpt 1 orbitX orbitX₀ (orbitK orbitR₁) orbitScaledPolyField
      orbitMomentIdx
    M (orbitAmbLo κ₁) (orbitAmbHi κ₁) = F (orbitAmbLo κ₁) (orbitAmbHi κ₁) ∧
    P (orbitAmbLo κ₁) (orbitAmbHi κ₁) ≤ P (orbitAmbLo κ₂) (orbitAmbHi κ₂) ∧
    F (orbitAmbLo κ₁) (orbitAmbHi κ₁) ≤ F (orbitAmbLo κ₂) (orbitAmbHi κ₂) := by
  have hm_nn : ∀ α : Fin 4 →₀ ℕ, 0 ≤ orbitMoments α := fun α ↦ by
    rw [orbitMoments_apply]; split_ifs <;> norm_num
  have hcp := isCompact_orbitSets orbitR₁
  exact ambiguity_duality_mono hcp.1 hcp.2.1 orbitX₀_subset_orbitX hcp.2.2.1
    (orbitK_subset_orbitX orbitR₁) (isSmoothOn_orbitScaledPolyField _) orbitMomentIdx
    (orbitAmbLo κ₁) (orbitAmbHi κ₁) (orbitAmbLo κ₂) (orbitAmbHi κ₂)
    (orbit_measureProgramSet_nonempty orbitR₁)
    (fun α _ ↦ ⟨by rw [orbitAmbLo_apply]; nlinarith [hm_nn α],
      by rw [orbitAmbHi_apply]; nlinarith [hm_nn α]⟩)
    (fun α _ ↦ by have hm := hm_nn α; simp only [orbitAmbLo_apply, orbitAmbHi_apply]
                  exact ⟨by nlinarith, by nlinarith⟩)
/-- Unconditional weak duality and invariant-enclosure relaxation bounds for `orbitMovingK`
(`\label{ex:3}` Case 3). -/
theorem orbit_movingK_bounds {X' : Set (StateSpace 4)} (hX' : IsCompact X')
    (hX₀X' : orbitX₀ ⊆ X') (hinv : IsInvariantOn 1 X' orbitX₀ orbitScaledPolyField) :
    timeVaryingMeasureOpt 1 orbitX orbitX₀ orbitMovingK orbitScaledPolyField
        orbitMomentIdx orbitMoments ≤
      timeVaryingFunctionalOpt 1 orbitX orbitX₀ orbitMovingK orbitScaledPolyField
        orbitMomentIdx orbitMoments ∧
    timeVaryingWorstCaseHittingProb 1 X' orbitX₀ orbitMovingK orbitScaledPolyField
        orbitMomentIdx orbitMoments ≤
      timeVaryingMeasureOpt 1 X' orbitX₀ orbitMovingK orbitScaledPolyField
        orbitMomentIdx orbitMoments ∧
    timeVaryingMeasureOpt 1 X' orbitX₀ orbitMovingK orbitScaledPolyField
        orbitMomentIdx orbitMoments ≤
      timeVaryingFunctionalOpt 1 X' orbitX₀ orbitMovingK orbitScaledPolyField
        orbitMomentIdx orbitMoments :=
  ⟨timeVaryingMeasureOpt_le_timeVaryingFunctionalOpt (isCompact_orbitSets orbitR₁).1
      orbitX₀_subset_orbitX (isSmoothOn_orbitScaledPolyField _)
      (orbit_tvMeasureSet_nonempty (isCompact_orbitSets orbitR₁).1 orbitX₀_subset_orbitX),
    timeVaryingWorstCaseHittingProb_le_timeVaryingMeasureOpt zero_le_one hX'
      (isCompact_orbitSets orbitR₁).2.2.2 (isSmoothOn_orbitScaledPolyField _) hinv orbitMomentIdx
      orbitMoments,
    timeVaryingMeasureOpt_le_timeVaryingFunctionalOpt hX' hX₀X'
      (isSmoothOn_orbitScaledPolyField _) (orbit_tvMeasureSet_nonempty hX' hX₀X')⟩

/-- Asymptotic convergence of the time-varying SOS and moment hierarchies for `orbitMovingK`
(`\label{ex:3}` Case 3). -/
theorem orbit_movingK_tendsto_hierarchies :
    let m := timeVaryingMeasureOpt 1 orbitX orbitX₀ orbitMovingK orbitScaledPolyField
      orbitMomentIdx orbitMoments
    Tendsto (fun d : ℕ ↦ timeVaryingSOSOpt d orbitTGens orbitXGens orbitX₀Gens orbitMovingKGens
        orbitScaledPoly orbitMomentIdx orbitMoments) atTop (𝓝 m) ∧
    Tendsto (fun d : ℕ ↦ timeVaryingMomentOpt d orbitTGens orbitXGens orbitX₀Gens orbitMovingKGens
        orbitScaledPoly orbitMomentIdx orbitMoments) atTop (𝓝 m) := by
  obtain ⟨hXc, hX₀c, _, hKc⟩ := isCompact_orbitSets orbitR₁
  obtain ⟨_, hX₀s, _, htXs, _, _, _, hX₀a, htXa, _⟩ := orbit_semialgebraic_archimedean orbitR₁
  have hK_eq : orbitMovingK = semialgebraicSetJoint orbitMovingKGens := by
    have hsnoc1 (x : StateSpace 4) (t : ℝ) :
        Fin.snoc (α := fun _ : Fin 5 ↦ ℝ) x.ofLp t 1 = x.ofLp 1 := rfl
    have hsnoc4 (x : StateSpace 4) (t : ℝ) :
        Fin.snoc (α := fun _ : Fin 5 ↦ ℝ) x.ofLp t 4 = t := rfl
    ext ⟨t, x⟩
    simp only [mem_orbitMovingK_iff, mem_semialgebraicSetJoint_iff]
    constructor
    · rintro ⟨ht, hx, hd⟩ j
      fin_cases j
      · simp [orbitMovingKGens, orbitTGens, academicTGens, box1Gens, liftTimePoly_def,
          evalXT_apply, hsnoc4, ht.1]
      · simp [orbitMovingKGens, orbitTGens, academicTGens, box1Gens, liftTimePoly_def,
          evalXT_apply, hsnoc4, sub_nonneg, ht.2]
      · simpa [orbitMovingKGens, orbitXGens, liftSpacePoly_def, evalXT_apply,
          PiLp.norm_sq_eq_of_L2, sub_nonneg] using hx
      · simpa [orbitMovingKGens, evalXT_apply, hsnoc1, hsnoc4, sub_nonneg] using hd
    · intro h
      have h0 : 0 ≤ t := by
        simpa [orbitMovingKGens, orbitTGens, academicTGens, box1Gens, liftTimePoly_def,
          evalXT_apply, hsnoc4] using h 0
      have h1 : t ≤ 1 := by
        simpa [orbitMovingKGens, orbitTGens, academicTGens, box1Gens, liftTimePoly_def,
          evalXT_apply, hsnoc4, sub_nonneg] using h 1
      have h2 : x ∈ orbitX := by
        simpa [orbitMovingKGens, orbitXGens, liftSpacePoly_def, evalXT_apply,
          PiLp.norm_sq_eq_of_L2, sub_nonneg] using h 2
      have h3 : (x.ofLp 0 - (81 / 100 - 1 / 10 * t)) ^ 2 +
          (x.ofLp 1 - (84 / 100 - 1 / 10 * t)) ^ 2 ≤ 1 / 200 := by
        simpa [orbitMovingKGens, evalXT_apply, hsnoc1, hsnoc4, sub_nonneg] using h 3
      exact ⟨⟨h0, h1⟩, h2, h3⟩
  have hArchK : (AddSubmonoid.quadraticModuleClosure
      (Set.range orbitMovingKGens)).IsArchimedeanQuadraticModule := by
    obtain ⟨_, N, hN⟩ := AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq.mp htXa
    have hM := AddSubmonoid.isQuadraticModule_quadraticModuleClosure
      (Set.range orbitMovingKGens)
    refine AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq.mpr ⟨hM, N, ?_⟩
    have hsub : Set.range (xtGenerators orbitTGens orbitXGens) ⊆ Set.range orbitMovingKGens := by
      rintro _ ⟨i | j, rfl⟩
      · fin_cases i
        · exact ⟨0, by simp [orbitMovingKGens]⟩
        · exact ⟨1, by simp [orbitMovingKGens]⟩
      · fin_cases j
        exact ⟨2, by simp [orbitMovingKGens]⟩
    exact (AddSubmonoid.quadraticModuleClosure_le_iff hM).mpr
      (hsub.trans (AddSubmonoid.subset_quadraticModuleClosure _)) hN
  have hKTX : orbitMovingK ⊆ Icc 0 1 ×ˢ orbitX := fun _ hz ↦ ⟨hz.1, hz.2.1⟩
  have hfp : ∀ z ∈ Icc 0 1 ×ˢ orbitX, ∀ i : Fin 4, orbitScaledPolyField z.1 z.2 i =
      evalXT (orbitScaledPoly i) z := fun _ _ _ ↦ by
    rw [orbitScaledPolyField, polyVectorField_apply]
  have hne := orbit_tvMeasureSet_nonempty hXc orbitX₀_subset_orbitX
  have hsm := isSmoothOn_orbitScaledPolyField (Icc 0 1 ×ˢ orbitX)
  exact ⟨(timeVaryingMeasureOpt_eq_timeVaryingFunctionalOpt zero_le_one hXc hX₀c
      orbitX₀_subset_orbitX hKc hKTX hsm hne).symm ▸
      tendsto_timeVaryingSOSOpt zero_le_one hXc orbitX₀_subset_orbitX hKTX hK_eq htXs hX₀s
        hArchK htXa hX₀a hsm hfp hne,
    tendsto_timeVaryingMomentOpt zero_le_one hXc hX₀c orbitX₀_subset_orbitX hKc hKTX hK_eq htXs
      hX₀s hArchK htXa hX₀a hsm hfp hne⟩

end
end Papers.arxiv_2608_20121
