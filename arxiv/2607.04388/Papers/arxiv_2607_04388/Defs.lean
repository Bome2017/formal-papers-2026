module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishaq Aden-Ali, "Optimal Online Discrepancy
   Minimization in Linear Time", arXiv:2607.04388, https://arxiv.org/abs/2607.04388. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Core Definitions for Online Discrepancy Minimization via Gaussian Triplet Walk

Core mathematical objects for Ishaq Aden-Ali, *Optimal Online Discrepancy Minimization in Linear
Time* (`arXiv:2607.04388`), including:

- The canonical probability space `GaussianTripletSpace d T` and probability measure
  `gaussianTripletMeasure d T` supporting two independent standard Gaussian vectors
  `G, G' ~ N(0, I_d)` and `T` independent `Uniform(0, 1)` draws for `Three-Way-Coupling`.
- The $\ell_\infty$ norm `linfNorm` on `EuclideanSpace ℝ (Fin d)` via Mathlib's canonical
  `WithLp.ofLp` norm.
- The unit-cost real-RAM query signature `RealRAMOp` over `Cslib.FreeM` for structural $O(dT)$
  running-time proofs of Algorithms 1 and 2 (`alg:three-way-coupling`,
  `alg:online-gaussian-coupled-coloring`).
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace Papers.arxiv_2607_04388

/-! ## Canonical probability space and $\ell_\infty$ norm -/

/-- Sample space `ℝ^d × ℝ^d × (Fin T → ℝ)` carrying the initial Gaussian pair `(G, G')` and the
`T` uniform draws `(U_0, ..., U_{T-1})` used by `Gaussian-Triplet-Walk`. -/
abbrev GaussianTripletSpace (d T : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × (Fin T → ℝ)

/-- Canonical product probability measure on `GaussianTripletSpace d T`: two independent standard
Gaussians `N(0, I_d)` and `T` independent `Uniform(0, 1)` variables. -/
noncomputable def gaussianTripletMeasure (d T : ℕ) : Measure (GaussianTripletSpace d T) :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))).prod
    ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
      (Measure.pi fun _ : Fin T ↦ TauCeti.Probability.uniformMeasure 0 1))

/-- `gaussianTripletMeasure d T` is a probability measure. -/
instance instIsProbabilityMeasureGaussianTripletMeasure (d T : ℕ) :
    IsProbabilityMeasure (gaussianTripletMeasure d T) := by
  unfold gaussianTripletMeasure
  infer_instance

private lemma sfinite_gaussian_prod_pi (d T : ℕ) :
    SFinite ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
      (Measure.pi fun _ : Fin T ↦ TauCeti.Probability.uniformMeasure 0 1)) := by
  have : SigmaFinite ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
      (Measure.pi fun _ : Fin T ↦ TauCeti.Probability.uniformMeasure 0 1)) := inferInstance
  infer_instance

/-- Marginal law of the first standard Gaussian vector `G` under `gaussianTripletMeasure d T`. -/
theorem hasLaw_fst_gaussianTripletMeasure (d T : ℕ) :
    HasLaw (fun ω : GaussianTripletSpace d T ↦ ω.1)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (gaussianTripletMeasure d T) := by
  refine ⟨by fun_prop, ?_⟩
  unfold gaussianTripletMeasure
  have := sfinite_gaussian_prod_pi d T
  change Measure.map Prod.fst _ = _
  rw [Measure.map_fst_prod, measure_univ, one_smul]

/-- Marginal law of the second standard Gaussian vector `G'` under `gaussianTripletMeasure d T`. -/
theorem hasLaw_snd_fst_gaussianTripletMeasure (d T : ℕ) :
    HasLaw (fun ω : GaussianTripletSpace d T ↦ ω.2.1)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (gaussianTripletMeasure d T) := by
  refine ⟨by fun_prop, ?_⟩
  unfold gaussianTripletMeasure
  have := sfinite_gaussian_prod_pi d T
  have h1 : (fun ω : GaussianTripletSpace d T ↦ ω.2.1) = Prod.fst ∘ Prod.snd := rfl
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]

/-- Joint law of `(G, G')` under `gaussianTripletMeasure d T`. -/
theorem map_pair_gaussianTripletMeasure (d T : ℕ) :
    (gaussianTripletMeasure d T).map (fun ω : GaussianTripletSpace d T ↦ (ω.1, ω.2.1)) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  unfold gaussianTripletMeasure
  have := sfinite_gaussian_prod_pi d T
  have hcomp : (fun ω : GaussianTripletSpace d T ↦ (ω.1, ω.2.1)) =
      Prod.map id Prod.fst := rfl
  rw [hcomp, ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_id, Measure.map_fst_prod, measure_univ, one_smul]

/-- Product-measure projection law for the `t`-th uniform draw `U_t`. -/
theorem hasLaw_uniform_gaussianTripletMeasure (d T : ℕ) (t : Fin T) :
    HasLaw (fun ω : GaussianTripletSpace d T ↦ ω.2.2 t)
      (TauCeti.Probability.uniformMeasure 0 1) (gaussianTripletMeasure d T) := by
  refine ⟨by fun_prop, ?_⟩
  unfold gaussianTripletMeasure
  have := sfinite_gaussian_prod_pi d T
  have h1 : (fun ω : GaussianTripletSpace d T ↦ ω.2.2 t) =
      (Function.eval t) ∘ (Prod.snd ∘ Prod.snd) := rfl
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin T ↦
    TauCeti.Probability.uniformMeasure (0 : ℝ) 1) t).map_eq

/-- Tonelli iterated Lebesgue integral formula for `gaussianTripletMeasure d T`. -/
theorem lintegral_gaussianTripletMeasure {d T : ℕ}
    {f : GaussianTripletSpace d T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂gaussianTripletMeasure d T =
      ∫⁻ g1, ∫⁻ g2, ∫⁻ U, f (g1, g2, U)
        ∂(Measure.pi fun _ : Fin T ↦ TauCeti.Probability.uniformMeasure 0 1)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  unfold gaussianTripletMeasure
  have := sfinite_gaussian_prod_pi d T
  rw [lintegral_prod _ hf.aemeasurable]
  refine lintegral_congr fun g1 ↦ ?_
  have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin T → ℝ) ↦ f (g1, p)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  exact lintegral_prod _ hm1.aemeasurable

/-- The $\ell_\infty$ norm on `EuclideanSpace ℝ (Fin d)`, defined as the canonical `Pi` supremum
norm on `WithLp.ofLp x : Fin d → ℝ`. -/
noncomputable def linfNorm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖WithLp.ofLp x‖

/-- `linfNorm x` is nonnegative. -/
theorem linfNorm_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ linfNorm x :=
  norm_nonneg _

/-- `linfNorm` of `0` is `0`. -/
@[simp]
theorem linfNorm_zero {d : ℕ} : linfNorm (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [linfNorm]

/-- `linfNorm (WithLp.toLp 2 y)` equals `‖y‖` on `Fin d → ℝ`. -/
@[simp]
theorem linfNorm_toLp {d : ℕ} (y : Fin d → ℝ) :
    linfNorm (WithLp.toLp 2 y) = ‖y‖ := by
  unfold linfNorm
  rfl

/-- `linfNorm x` equals `‖WithLp.ofLp x‖`. -/
theorem linfNorm_eq_norm_ofLp {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    linfNorm x = ‖WithLp.ofLp x‖ := by
  unfold linfNorm
  rfl

/-- Each coordinate's absolute value is bounded by `linfNorm x`. -/
theorem abs_apply_le_linfNorm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    |x k| ≤ linfNorm x := by
  simpa [linfNorm, Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp x) k

/-- For `0 ≤ u`, `linfNorm x ≤ u` iff every coordinate satisfies `|x k| ≤ u`. -/
theorem linfNorm_le_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {u : ℝ} (hu : 0 ≤ u) :
    linfNorm x ≤ u ↔ ∀ k : Fin d, |x k| ≤ u := by
  simpa [linfNorm, Real.norm_eq_abs] using
    (pi_norm_le_iff_of_nonneg (x := WithLp.ofLp x) hu)

/-- For `0 ≤ u`, `u < linfNorm x` iff some coordinate satisfies `u < |x k|`. -/
theorem lt_linfNorm_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {u : ℝ} (hu : 0 ≤ u) :
    u < linfNorm x ↔ ∃ k : Fin d, u < |x k| := by
  rw [← not_le, linfNorm_le_iff hu]
  push Not
  rfl

/-- `linfNorm` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem continuous_linfNorm (d : ℕ) : Continuous (linfNorm (d := d)) := by
  unfold linfNorm
  exact continuous_norm.comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))

/-- `linfNorm` is Borel measurable on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem measurable_linfNorm (d : ℕ) : Measurable (linfNorm (d := d)) :=
  (continuous_linfNorm d).measurable

/-! ## Unit-cost real-RAM query signature over `Cslib.FreeM` -/

/-- Primitive real-RAM operations with Gaussian and Uniform sampling oracles, indexed by response
type for structural operation counting via `Cslib.FreeM.countQueries`. -/
inductive RealRAMOp : Type → Type where
  /-- Real addition `a + b`. -/
  | add (a b : ℝ) : RealRAMOp ℝ
  /-- Real subtraction `a - b`. -/
  | sub (a b : ℝ) : RealRAMOp ℝ
  /-- Real multiplication `a * b`. -/
  | mul (a b : ℝ) : RealRAMOp ℝ
  /-- Real division `a / b`. -/
  | div (a b : ℝ) : RealRAMOp ℝ
  /-- Real exponential `exp a`. -/
  | exp (a : ℝ) : RealRAMOp ℝ
  /-- Real square root `sqrt a`. -/
  | sqrt (a : ℝ) : RealRAMOp ℝ
  /-- Strict real comparison `a < b`. -/
  | lt (a b : ℝ) : RealRAMOp Bool
  /-- Sample coordinate `coord` of the initial Gaussian vector `G` (`false`) or `G'` (`true`). -/
  | sampleGaussian (which : Bool) (coord : ℕ) : RealRAMOp ℝ
  /-- Sample the uniform random variable `U_step` for time step `step`. -/
  | sampleUniform (step : ℕ) : RealRAMOp ℝ

namespace RealRAMOp

/-- Lift real addition into `Cslib.FreeM RealRAMOp`. -/
abbrev doAdd (a b : ℝ) : Cslib.FreeM RealRAMOp ℝ := Cslib.FreeM.lift (.add a b)

/-- Lift real subtraction into `Cslib.FreeM RealRAMOp`. -/
abbrev doSub (a b : ℝ) : Cslib.FreeM RealRAMOp ℝ := Cslib.FreeM.lift (.sub a b)

/-- Lift real multiplication into `Cslib.FreeM RealRAMOp`. -/
abbrev doMul (a b : ℝ) : Cslib.FreeM RealRAMOp ℝ := Cslib.FreeM.lift (.mul a b)

/-- Lift real division into `Cslib.FreeM RealRAMOp`. -/
abbrev doDiv (a b : ℝ) : Cslib.FreeM RealRAMOp ℝ := Cslib.FreeM.lift (.div a b)

/-- Lift real exponential into `Cslib.FreeM RealRAMOp`. -/
abbrev doExp (a : ℝ) : Cslib.FreeM RealRAMOp ℝ := Cslib.FreeM.lift (.exp a)

/-- Lift real square root into `Cslib.FreeM RealRAMOp`. -/
abbrev doSqrt (a : ℝ) : Cslib.FreeM RealRAMOp ℝ := Cslib.FreeM.lift (.sqrt a)

/-- Lift strict real comparison into `Cslib.FreeM RealRAMOp`. -/
abbrev doLt (a b : ℝ) : Cslib.FreeM RealRAMOp Bool := Cslib.FreeM.lift (.lt a b)

/-- Lift standard Gaussian coordinate sampling into `Cslib.FreeM RealRAMOp`. -/
abbrev doSampleGaussian (which : Bool) (coord : ℕ) : Cslib.FreeM RealRAMOp ℝ :=
  Cslib.FreeM.lift (.sampleGaussian which coord)

/-- Lift uniform sampling at step `step` into `Cslib.FreeM RealRAMOp`. -/
abbrev doSampleUniform (step : ℕ) : Cslib.FreeM RealRAMOp ℝ :=
  Cslib.FreeM.lift (.sampleUniform step)

/-- Compute `min a b` using a single comparison query. -/
@[expose] def doMin (a b : ℝ) : Cslib.FreeM RealRAMOp ℝ := do
  let h ← doLt a b
  return if h then a else b

/-- Compute `max a b` using a single comparison query. -/
@[expose] def doMax (a b : ℝ) : Cslib.FreeM RealRAMOp ℝ := do
  let h ← doLt a b
  return if h then b else a

/-- Honest real-RAM oracle driven by sample point `ω = (G, G', U) : GaussianTripletSpace d T`. -/
noncomputable def honest {d T : ℕ} (ω : GaussianTripletSpace d T) {ι : Type} :
    RealRAMOp ι → ι
  | .add a b => a + b
  | .sub a b => a - b
  | .mul a b => a * b
  | .div a b => a / b
  | .exp a => Real.exp a
  | .sqrt a => Real.sqrt a
  | .lt a b => by classical exact decide (a < b)
  | .sampleGaussian which coord =>
      if h : coord < d then
        if which then ω.2.1 ⟨coord, h⟩ else ω.1 ⟨coord, h⟩
      else 0
  | .sampleUniform step =>
      if h : step < T then ω.2.2 ⟨step, h⟩ else 0

/-- Honest evaluation of `.add`. -/
@[simp]
theorem honest_add {d T : ℕ} (ω : GaussianTripletSpace d T) (a b : ℝ) :
    honest ω (.add a b) = a + b := by
  rfl

/-- Honest evaluation of `.sub`. -/
@[simp]
theorem honest_sub {d T : ℕ} (ω : GaussianTripletSpace d T) (a b : ℝ) :
    honest ω (.sub a b) = a - b := by
  rfl

/-- Honest evaluation of `.mul`. -/
@[simp]
theorem honest_mul {d T : ℕ} (ω : GaussianTripletSpace d T) (a b : ℝ) :
    honest ω (.mul a b) = a * b := by
  rfl

/-- Honest evaluation of `.div`. -/
@[simp]
theorem honest_div {d T : ℕ} (ω : GaussianTripletSpace d T) (a b : ℝ) :
    honest ω (.div a b) = a / b := by
  rfl

/-- Honest evaluation of `.exp`. -/
@[simp]
theorem honest_exp {d T : ℕ} (ω : GaussianTripletSpace d T) (a : ℝ) :
    honest ω (.exp a) = Real.exp a := by
  rfl

/-- Honest evaluation of `.sqrt`. -/
@[simp]
theorem honest_sqrt {d T : ℕ} (ω : GaussianTripletSpace d T) (a : ℝ) :
    honest ω (.sqrt a) = Real.sqrt a := by
  rfl

/-- Honest evaluation of `.lt` equals `true` iff `a < b`. -/
@[simp]
theorem honest_lt_eq_true {d T : ℕ} (ω : GaussianTripletSpace d T) (a b : ℝ) :
    honest ω (.lt a b) = true ↔ a < b := by
  classical
  simp [honest]

/-- Honest evaluation of `.lt` equals `false` iff `¬(a < b)`. -/
@[simp]
theorem honest_lt_eq_false {d T : ℕ} (ω : GaussianTripletSpace d T) (a b : ℝ) :
    honest ω (.lt a b) = false ↔ ¬a < b := by
  classical
  simp [honest]

/-- Honest evaluation of `.sampleGaussian false` at an in-bounds coordinate. -/
@[simp]
theorem honest_sampleGaussian_false {d T : ℕ} (ω : GaussianTripletSpace d T)
    (k : Fin d) : honest ω (.sampleGaussian false k.1) = ω.1 k := by
  simp [honest, k.2]

/-- Honest evaluation of `.sampleGaussian true` at an in-bounds coordinate. -/
@[simp]
theorem honest_sampleGaussian_true {d T : ℕ} (ω : GaussianTripletSpace d T)
    (k : Fin d) : honest ω (.sampleGaussian true k.1) = ω.2.1 k := by
  simp [honest, k.2]

/-- Honest evaluation of `.sampleUniform` at an in-bounds step. -/
@[simp]
theorem honest_sampleUniform {d T : ℕ} (ω : GaussianTripletSpace d T)
    (t : Fin T) : honest ω (.sampleUniform t.1) = ω.2.2 t := by
  simp [honest, t.2]

/-- `doMin a b` evaluates to `min a b` under the honest oracle. -/
@[simp]
theorem eval_honest_doMin {d T : ℕ} (ω : GaussianTripletSpace d T) (a b : ℝ) :
    (doMin a b).eval (honest ω) = min a b := by
  classical
  simp only [doMin, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_lift, Cslib.FreeM.eval_pure, honest]
  by_cases h : a < b
  · simp [h, min_eq_left h.le]
  · simp [h, min_eq_right (le_of_not_gt h)]

/-- `doMax a b` evaluates to `max a b` under the honest oracle. -/
@[simp]
theorem eval_honest_doMax {d T : ℕ} (ω : GaussianTripletSpace d T) (a b : ℝ) :
    (doMax a b).eval (honest ω) = max a b := by
  classical
  simp only [doMax, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_lift, Cslib.FreeM.eval_pure, honest]
  by_cases h : a < b
  · simp [h, max_eq_right h.le]
  · simp [h, max_eq_left (le_of_not_gt h)]

/-- `doMin a b` makes exactly `1` query under any oracle. -/
@[simp]
theorem countQueries_doMin (oracle : {ι : Type} → RealRAMOp ι → ι) (a b : ℝ) :
    (doMin a b).countQueries oracle = 1 := by
  simp [doMin]

/-- `doMax a b` makes exactly `1` query under any oracle. -/
@[simp]
theorem countQueries_doMax (oracle : {ι : Type} → RealRAMOp ι → ι) (a b : ℝ) :
    (doMax a b).countQueries oracle = 1 := by
  simp [doMax]

end RealRAMOp

end Papers.arxiv_2607_04388
