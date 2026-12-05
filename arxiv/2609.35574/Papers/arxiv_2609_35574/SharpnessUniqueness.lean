module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Ford, "Quantitative Stability,
   Coercivity and Uniqueness of Optimal Transport Plans", arXiv:2609.35574,
   https://arxiv.org/abs/2609.35574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2609_35574.PlanDistance
public import Papers.arxiv_2609_35574.QuantitativeRegularity

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Sharpness of Quantitative Uniqueness and Same-Subgradient Plan Control

Formalizes Section 5.1 (`body.tex:862-1013`) of
`arXiv:2609.35574v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_35574.integral_infDist_support_le_planW_rpow`,
  `Papers.arxiv_2609_35574.mul_measureReal_rpow_le_planW`: support-distance lower bounds on
  `planW`.
- `Papers.arxiv_2609_35574.unitCube`, `Papers.arxiv_2609_35574.collapseMap`,
  `Papers.arxiv_2609_35574.uniqueSharpSource`, `Papers.arxiv_2609_35574.uniqueSharpTarget`,
  `Papers.arxiv_2609_35574.uniqueSharpMap₀` (`uniqueSharpMap₀_def`),
  `Papers.arxiv_2609_35574.uniqueSharpMap₁` (`uniqueSharpMap₁_def`),
  `Papers.arxiv_2609_35574.uniqueSharpPlan₀`, `Papers.arxiv_2609_35574.uniqueSharpPlan₁`:
  collapsing construction on $[-1, 1]^d$ and competing plans.
- `Papers.arxiv_2609_35574.isUpperAhlforsMeasure_exact_sharpRegMeasure`: exact
  $A(\beta_{d - 1} / 2^{d - 1}, \theta)$ regularity of `sharpRegMeasure d θ`.
- `Papers.arxiv_2609_35574.exists_sharpness_quantUnique`,
  `Papers.arxiv_2609_35574.not_exists_better_exponent_quantUnique`,
  `Papers.arxiv_2609_35574.not_exists_better_exponent_sameSubgrad`: Proposition 5.1 and
  exponent-optimality corollaries for Theorems 3.1 and 3.3.

## Source correspondence

- `body.tex` (`arXiv:2609.35574v1`, lines 862--1013).

## Formalization Notes

None.
-/

public section
noncomputable section
open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology Gradient
namespace Papers.arxiv_2609_35574

/-! ### 1. Support-Distance Lower Bounds on `planW` -/

/-- Support-distance integral bound on $W_q(\gamma_0, \gamma_1)^q$ under standard Lean axioms. -/
theorem integral_infDist_support_le_planW_rpow {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    [Fact (1 ≤ ENNReal.ofReal q)]
    {γ₀ γ₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure γ₀] [IsProbabilityMeasure γ₁]
    (hfin : TauCeti.wassersteinEDist (ENNReal.ofReal q)
      (γ₀.map (WithLp.toLp (ENNReal.ofReal q)))
      (γ₁.map (WithLp.toLp (ENNReal.ofReal q))) ≠ ⊤) :
    Integrable (fun z ↦ Metric.infDist (WithLp.toLp (ENNReal.ofReal q) z)
        (WithLp.toLp (ENNReal.ofReal q) '' γ₀.support) ^ q) γ₁ ∧
      ∫ z, Metric.infDist (WithLp.toLp (ENNReal.ofReal q) z)
        (WithLp.toLp (ENNReal.ofReal q) '' γ₀.support) ^ q ∂γ₁ ≤ planW q γ₀ γ₁ ^ q := by
  let p := ENNReal.ofReal q; have hq0 := zero_lt_one.trans_le hq
  let e := MeasurableEquiv.toLp p (Euc d × Euc d); let S₀ := WithLp.toLp p '' γ₀.support
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (ENNReal.one_le_ofReal.mpr hq)).ne'
  have _ := (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr ‹_›
  have _ := (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr ‹_›
  obtain ⟨π', hπ', hval⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist hp0
    ENNReal.ofReal_ne_top (γ₀.map e) (γ₁.map e) ⟨_, TauCeti.isCoupling_prod _ _⟩
  have hm1 : Measurable fun y : WithLp p (Euc d × Euc d) ↦ ENNReal.ofReal (infDist y S₀ ^ q) :=
    (measurable_id.infDist.pow_const q).ennreal_ofReal
  have hae : ∀ᵐ w ∂π', ENNReal.ofReal (infDist w.2 S₀ ^ q) ≤ edist w.1 w.2 ^ p.toReal := by
    refine (hπ'.measurePreserving_fst.quasiMeasurePreserving.ae ((ae_map_iff
      e.measurable.aemeasurable (e.measurableEmbedding.measurableSet_image.mpr
        Measure.isClosed_support.measurableSet)).mpr ((ae_iff.mpr
        Measure.measure_compl_support).mono fun z hz ↦ ⟨z, hz, rfl⟩))).mono fun w hw ↦ ?_
    rw [ENNReal.toReal_ofReal hq0.le, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hq0.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow infDist_nonneg
      (dist_comm w.2 w.1 ▸ infDist_le_dist_of_mem hw) hq0.le)
  have hlint : ∫⁻ z, ENNReal.ofReal (infDist (WithLp.toLp p z) S₀ ^ q) ∂γ₁ ≤
      ENNReal.ofReal (planW q γ₀ γ₁ ^ q) := by
    refine (lintegral_map hm1 e.measurable).symm.le.trans ?_
    rw [← hπ'.snd_eq, Measure.snd, lintegral_map hm1 measurable_snd]
    refine (lintegral_mono_ae hae).trans ?_
    rw [← TauCeti.eLpNorm_rpow_eq_lintegral hp0 ENNReal.ofReal_ne_top measurable_edist.aemeasurable,
      hval, ENNReal.toReal_ofReal hq0.le, planW_def]
    have he_eq : (⇑e) = WithLp.toLp p := rfl
    rw [he_eq, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq0.le,
      ENNReal.ofReal_toReal hfin]
  have hint : Integrable (fun z ↦ infDist (WithLp.toLp p z) S₀ ^ q) γ₁ :=
    ⟨((e.measurable.infDist (s := S₀)).pow_const q).aestronglyMeasurable, by
      simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (Real.rpow_nonneg infDist_nonneg q)] using
        hlint.trans_lt ENNReal.ofReal_lt_top⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (.of_forall fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg _)] at hlint
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff
    (Real.rpow_nonneg (planW_nonneg q γ₀ γ₁) q)).mp hlint⟩
/-- Pointwise-separation bound on `planW` under standard Lean axioms. -/
theorem mul_measureReal_rpow_le_planW {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {γ₀ γ₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure γ₀] [IsProbabilityMeasure γ₁]
    (hfin : TauCeti.wassersteinEDist (ENNReal.ofReal q)
      (γ₀.map (WithLp.toLp (ENNReal.ofReal q)))
      (γ₁.map (WithLp.toLp (ENNReal.ofReal q))) ≠ ⊤)
    {E : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E)
    {c : ℝ} (hc : 0 ≤ c)
    (hdist : ∀ w₁ ∈ E, ∀ w₀ ∈ γ₀.support, c ^ q ≤ ‖w₀.1 - w₁.1‖ ^ q + ‖w₀.2 - w₁.2‖ ^ q) :
    c * (γ₁.real E) ^ (1 / q) ≤ planW q γ₀ γ₁ := by
  let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  have hq0 := zero_lt_one.trans_le hq
  obtain ⟨hint, hint_le⟩ := integral_infDist_support_le_planW_rpow hq hfin
  have hne : γ₀.support.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by
    simpa [h] using Measure.measure_compl_support (μ := γ₀)
  have hpow : c ^ q * γ₁.real E ≤ planW q γ₀ γ₁ ^ q := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine (setIntegral_mono_on (integrableOn_const (measure_lt_top γ₁ E).ne) hint.integrableOn
      hE fun w₁ hw₁ ↦ Real.rpow_le_rpow hc ((le_infDist (hne.image _)).mpr ?_) hq0.le).trans
      ((setIntegral_le_integral hint
        (.of_forall fun _ ↦ Real.rpow_nonneg Metric.infDist_nonneg _)).trans hint_le)
    rintro _ ⟨w₀, hw₀, rfl⟩; refine (Real.rpow_le_rpow_iff hc dist_nonneg hq0).mp ?_
    rw [WithLp.prod_dist_eq_add (by rwa [ENNReal.toReal_ofReal hq0.le]), ENNReal.toReal_ofReal
      hq0.le, ← Real.rpow_mul (by positivity), one_div_mul_cancel hq0.ne', Real.rpow_one,
      WithLp.toLp_fst, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.toLp_snd, dist_comm w₁.1,
      dist_comm w₁.2, dist_eq_norm, dist_eq_norm]; exact hdist w₁ hw₁ w₀ hw₀
  refine (Real.rpow_le_rpow_iff (by positivity) (planW_nonneg _ _ _) hq0).mp ?_
  rwa [Real.mul_rpow hc (Real.rpow_nonneg measureReal_nonneg _), ← Real.rpow_mul measureReal_nonneg,
    one_div_mul_cancel hq0.ne', Real.rpow_one]

/-! ### 2. Explicit Collapsing Construction on $[-1, 1]^d$ -/

/-- The unit hypercube $[-1, 1]^d \subseteq \mathbb{R}^d$. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1}
/-- Definitional unfolding of `unitCube`. -/
theorem unitCube_def (d : ℕ) :
    unitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1} := by rfl
/-- Coordinate characterization of `unitCube`. -/
@[simp] theorem mem_unitCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl
/-- The origin belongs to `unitCube d`. -/
theorem zero_mem_unitCube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitCube d :=
  fun _ ↦ by norm_num
/-- `unitCube d` is nonempty. -/
theorem unitCube_nonempty (d : ℕ) : (unitCube d).Nonempty := ⟨0, zero_mem_unitCube d⟩
/-- `unitCube d` is convex. -/
theorem convex_unitCube (d : ℕ) : Convex ℝ (unitCube d) :=
  fun _ hx _ hy _ _ ha hb hab i ↦ (convex_Icc (-1 : ℝ) 1) (hx i) (hy i) ha hb hab
/-- `unitCube d` is compact. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  rw [show unitCube d = WithLp.toLp 2 '' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1) from
    Set.ext fun x ↦ ⟨fun hx ↦ ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩, fun ⟨_, hy, h⟩ i ↦ h ▸ hy i trivial⟩]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 fun _ ↦ ℝ)
/-- `unitCube d` is closed. -/
theorem isClosed_unitCube (d : ℕ) : IsClosed (unitCube d) := (isCompact_unitCube d).isClosed
/-- `unitCube d` is bounded. -/
theorem isBounded_unitCube (d : ℕ) : Bornology.IsBounded (unitCube d) :=
  (isCompact_unitCube d).isBounded
/-- Collapsing projection $P_\varepsilon(x)$ zeroes coordinate `0` when $|x_0| \le \varepsilon$. -/
def collapseMap {d : ℕ} [NeZero d] (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := if |x 0| ≤ ε then x - (x 0) • EuclideanSpace.single 0 1 else x
/-- Definitional unfolding of `collapseMap`. -/
theorem collapseMap_def {d : ℕ} [NeZero d] (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    collapseMap ε x = if |x 0| ≤ ε then x - (x 0) • EuclideanSpace.single 0 1 else x := by rfl
/-- At $\varepsilon = 0$, `collapseMap 0` is the identity map. -/
@[simp] theorem collapseMap_zero {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    collapseMap 0 x = x := by
  rw [collapseMap_def]; split_ifs with h; exacts [by simp [abs_nonpos_iff.mp h], rfl]
/-- Coordinate evaluation of `collapseMap` at index `0`. -/
@[simp] theorem collapseMap_apply_zero {d : ℕ} [NeZero d] (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    collapseMap ε x 0 = if |x 0| ≤ ε then 0 else x 0 := by rw [collapseMap_def]; split_ifs <;> simp
/-- Coordinate evaluation of `collapseMap` at index `i ≠ 0`. -/
theorem collapseMap_apply_of_ne {d : ℕ} [NeZero d] (ε : ℝ) (x : EuclideanSpace ℝ (Fin d))
    {i : Fin d} (hi : i ≠ 0) : collapseMap ε x i = x i := by
  rw [collapseMap_def]; split_ifs <;> simp [hi]
/-- Norm of the displacement `collapseMap ε x - x`. -/
theorem norm_collapseMap_sub {d : ℕ} [NeZero d] (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖collapseMap ε x - x‖ = if |x 0| ≤ ε then |x 0| else 0 := by
  rw [collapseMap_def]; split_ifs <;> simp [sub_sub_cancel_left, norm_smul, PiLp.norm_single]
/-- Measurability of `collapseMap ε`. -/
theorem measurable_collapseMap {d : ℕ} [NeZero d] (ε : ℝ) : Measurable (collapseMap (d := d) ε) :=
  Measurable.ite (isClosed_le (PiLp.continuous_apply 2 _ 0).abs continuous_const).measurableSet
    (measurable_id.sub ((PiLp.continuous_apply 2 _ 0).measurable.smul measurable_const))
    measurable_id
/-- `collapseMap ε` maps `unitCube d` into itself. -/
theorem mapsTo_collapseMap_unitCube {d : ℕ} [NeZero d] (ε : ℝ) :
    Set.MapsTo (collapseMap ε) (unitCube d) (unitCube d) := fun x hx i ↦ by
  rcases eq_or_ne i 0 with rfl | hi
  exacts [by rw [collapseMap_apply_zero]; split_ifs; exacts [by norm_num, hx 0],
    by rw [collapseMap_apply_of_ne ε x hi]; exact hx i]
/-- Collapsed source measure $\rho_\varepsilon = P_{\varepsilon\#}\tilde{\rho}$. -/
def uniqueSharpSource {d : ℕ} [NeZero d] (θ ε : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (sharpRegMeasure d θ).map (collapseMap ε)
/-- Definitional unfolding of `uniqueSharpSource`. -/
theorem uniqueSharpSource_def {d : ℕ} [NeZero d] (θ ε : ℝ) :
    uniqueSharpSource (d := d) θ ε = (sharpRegMeasure d θ).map (collapseMap ε) := by rfl
/-- At $\varepsilon = 0$, `uniqueSharpSource θ 0` equals `sharpRegMeasure d θ`. -/
@[simp] theorem uniqueSharpSource_zero {d : ℕ} [NeZero d] (θ : ℝ) :
    uniqueSharpSource (d := d) θ 0 = sharpRegMeasure d θ := by
  rw [uniqueSharpSource_def]; simp [show collapseMap (d := d) 0 = id from funext collapseMap_zero]
/-- `uniqueSharpSource θ ε` is supported on `unitCube d` under standard Lean axioms. -/
theorem isSupportedProbOn_uniqueSharpSource {d : ℕ} [NeZero d] {θ : ℝ} (hθ : 0 < θ) (ε : ℝ) :
    IsSupportedProbOn (unitCube d) (uniqueSharpSource (d := d) θ ε) :=
  (isSupportedProbOn_sharpRegMeasure (d := d) hθ).map (measurable_collapseMap ε).aemeasurable
    (mapsTo_collapseMap_unitCube ε) (isClosed_unitCube d).measurableSet
/-- Target atomic measure $\mu_\varepsilon$. -/
def uniqueSharpTarget {d : ℕ} [NeZero d] (θ ε : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ENNReal.ofReal ((1 - ε ^ θ) / 2) • (Measure.dirac (EuclideanSpace.single 0 1) +
    Measure.dirac (-EuclideanSpace.single 0 1)) + ENNReal.ofReal (ε ^ θ / 2) • (Measure.dirac
    ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) + Measure.dirac ((-(1 / 2 : ℝ)) •
    EuclideanSpace.single 0 1))
/-- Definitional unfolding of `uniqueSharpTarget`. -/
theorem uniqueSharpTarget_def {d : ℕ} [NeZero d] (θ ε : ℝ) : uniqueSharpTarget (d := d) θ ε =
    ENNReal.ofReal ((1 - ε ^ θ) / 2) • (Measure.dirac (EuclideanSpace.single 0 1) +
      Measure.dirac (-EuclideanSpace.single 0 1)) + ENNReal.ofReal (ε ^ θ / 2) • (Measure.dirac
      ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) + Measure.dirac ((-(1 / 2 : ℝ)) •
      EuclideanSpace.single 0 1)) := by rfl
/-- `uniqueSharpTarget θ ε` is supported on `unitCube d` under standard Lean axioms. -/
theorem isSupportedProbOn_uniqueSharpTarget {d : ℕ} [NeZero d] {θ : ℝ} (hθ : 0 < θ)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    IsSupportedProbOn (unitCube d) (uniqueSharpTarget (d := d) θ ε) := by
  have hm : ∀ s : ℝ, |s| ≤ 1 → s • (EuclideanSpace.single 0 (1 : ℝ) : Euc d) ∉ (unitCube d)ᶜ :=
    fun s hs h ↦ h fun i ↦ (eq_or_ne i 0).elim (fun h0 ↦ by simpa [h0] using abs_le.mp hs)
      (fun hi ↦ by simp [hi])
  refine isSupportedProbOn_iff.mpr ⟨⟨?_⟩, ?_⟩ <;> simp only [uniqueSharpTarget_def, add_apply,
    smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _
    (isClosed_unitCube d).measurableSet.compl, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    Set.indicator_of_notMem (by simpa using hm 1 (by norm_num) :
      (EuclideanSpace.single 0 (1 : ℝ) : Euc d) ∉ (unitCube d)ᶜ),
    Set.indicator_of_notMem (by simpa using hm (-1) (by norm_num) :
      -(EuclideanSpace.single 0 (1 : ℝ) : Euc d) ∉ (unitCube d)ᶜ),
    Set.indicator_of_notMem (hm (1 / 2) (by norm_num)),
    Set.indicator_of_notMem (hm (-(1 / 2)) (by norm_num)), add_zero, mul_zero]
  have hε0 := hε.1; have ha : 0 ≤ (1 - ε ^ θ) / 2 := by linarith [Real.rpow_le_one hε0 hε.2 hθ.le]
  rw [show (1 : ℝ≥0∞) + 1 = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul ha,
    ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hε0 θ) zero_le_two),
    ← ENNReal.ofReal_add (by linarith) (by positivity)]; norm_num
private def sharpMap {d : ℕ} [NeZero d] (c : ℝ) (x : Euc d) : Euc d :=
  (if x 0 ≠ 0 then Real.sign (x 0) else c * Real.sign (x 1)) • EuclideanSpace.single 0 1
/-- First competing optimal transport map $T_0^\varepsilon$. -/
def uniqueSharpMap₀ {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (if x 0 ≠ 0 then Real.sign (x 0) else (1 / 2 : ℝ) * Real.sign (x 1)) • EuclideanSpace.single 0 1
/-- Definitional unfolding of `uniqueSharpMap₀`. -/
theorem uniqueSharpMap₀_def {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    uniqueSharpMap₀ x = (if x 0 ≠ 0 then Real.sign (x 0) else (1 / 2 : ℝ) * Real.sign (x 1)) •
      EuclideanSpace.single 0 1 := by rfl
/-- Second competing optimal transport map $T_1^\varepsilon$. -/
def uniqueSharpMap₁ {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (if x 0 ≠ 0 then Real.sign (x 0) else -(1 / 2 : ℝ) * Real.sign (x 1)) •
    EuclideanSpace.single 0 1
/-- Definitional unfolding of `uniqueSharpMap₁`. -/
theorem uniqueSharpMap₁_def {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    uniqueSharpMap₁ x = (if x 0 ≠ 0 then Real.sign (x 0) else -(1 / 2 : ℝ) * Real.sign (x 1)) •
      EuclideanSpace.single 0 1 := by rfl
private lemma measurable_sharpMap {d : ℕ} [NeZero d] (c : ℝ) : Measurable (sharpMap (d := d) c) :=
  (Measurable.ite (isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const).measurableSet.compl
    (TauCeti.measurable_real_sign.comp (PiLp.continuous_apply 2 _ 0).measurable)
    (measurable_const.mul
      (TauCeti.measurable_real_sign.comp (PiLp.continuous_apply 2 _ 1).measurable))).smul_const _
/-- Measurability of `uniqueSharpMap₀`. -/
theorem measurable_uniqueSharpMap₀ {d : ℕ} [NeZero d] : Measurable (uniqueSharpMap₀ (d := d)) :=
  measurable_sharpMap (1 / 2)
/-- Measurability of `uniqueSharpMap₁`. -/
theorem measurable_uniqueSharpMap₁ {d : ℕ} [NeZero d] : Measurable (uniqueSharpMap₁ (d := d)) :=
  measurable_sharpMap (-(1 / 2))
/-- First competing optimal transport plan $\gamma_0^\varepsilon$. -/
def uniqueSharpPlan₀ {d : ℕ} [NeZero d] (θ ε : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  TauCeti.graphPlan uniqueSharpMap₀ (uniqueSharpSource θ ε)
/-- Definitional unfolding of `uniqueSharpPlan₀`. -/
theorem uniqueSharpPlan₀_def {d : ℕ} [NeZero d] (θ ε : ℝ) : uniqueSharpPlan₀ (d := d) θ ε =
    TauCeti.graphPlan uniqueSharpMap₀ (uniqueSharpSource θ ε) := by rfl
/-- Second competing optimal transport plan $\gamma_1^\varepsilon$. -/
def uniqueSharpPlan₁ {d : ℕ} [NeZero d] (θ ε : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  TauCeti.graphPlan uniqueSharpMap₁ (uniqueSharpSource θ ε)
/-- Definitional unfolding of `uniqueSharpPlan₁`. -/
theorem uniqueSharpPlan₁_def {d : ℕ} [NeZero d] (θ ε : ℝ) : uniqueSharpPlan₁ (d := d) θ ε =
    TauCeti.graphPlan uniqueSharpMap₁ (uniqueSharpSource θ ε) := by rfl

/-! ### 3. Measure Computations, Exact Ahlfors Bound, Optimality, and $W_r$ Bound -/

private lemma one_ne_zero_fin {d : ℕ} [NeZero d] (hd : 2 ≤ d) : (1 : Fin d) ≠ 0 :=
  Fin.ne_of_val_ne (by simp [Nat.mod_eq_of_lt (by omega : 1 < d)])
private lemma coordCont {d : ℕ} (i : Fin d) : Continuous fun x : Euc d ↦ x i :=
  PiLp.continuous_apply 2 _ i
private lemma coordZeroMeas {d : ℕ} (i : Fin d) : MeasurableSet {x : Euc d | x i = 0} :=
  (isClosed_eq (coordCont i) continuous_const).measurableSet
private lemma volume_half_Icc : ENNReal.ofReal (1 / 2) * volume (Set.Icc (-1 : ℝ) 1) = 1 := by
  rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]; norm_num
private lemma meas_rpow (a s : ℝ) : Measurable fun u : ℝ ↦ ENNReal.ofReal (a * u ^ s) :=
  ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const s))
private lemma preneg_Ioo (a b : ℝ) : Neg.neg ⁻¹' Set.Ioo a b = Set.Ioo (-b) (-a) :=
  Set.ext fun _ ↦ ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
private lemma lintegral_sharpRegMeasure_box_mul {d : ℕ} [NeZero d] {θ : ℝ} (hθ : 0 ≤ θ)
    {A : Fin d → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in {x : Euc d | ∀ i, x i ∈ A i}, g (x 0) ∂(sharpRegMeasure d θ) =
      (∫⁻ t in A 0 ∩ Set.Icc (-1) 1, g t * ENNReal.ofReal ((θ / 2) * |t| ^ (θ - 1))) *
      ∏ i ∈ Finset.univ.erase (0 : Fin d),
        (ENNReal.ofReal (1 / 2) * volume (A i ∩ Set.Icc (-1) 1)) := by
  let B : Set (Euc d) := {x | ∀ i, x i ∈ A i}
  have hB : MeasurableSet B :=
    (MeasurableSet.univ_pi' hA).preimage (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
  have hf₀ : Measurable fun x : Euc d ↦ ENNReal.ofReal ((θ / 2 ^ d) * |x 0| ^ (θ - 1)) :=
    (meas_rpow (θ / 2 ^ d) (θ - 1)).comp (coordCont 0).abs.measurable
  have hg₀ : Measurable fun x : Euc d ↦ g (x 0) := hg.comp (coordCont 0).measurable
  rw [sharpRegMeasure_def]
  change ∫⁻ x in B, (fun x ↦ g (x 0)) x ∂((volume.restrict (unitCube d)).withDensity _) = _
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hf₀ hg₀ hB, Measure.restrict_restrict hB,
    ← lintegral_indicator (hB.inter (isClosed_unitCube d).measurableSet),
    ← (PiLp.volume_preserving_toLp (ι := Fin d)).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  let f : Fin d → ℝ → ℝ≥0∞ := fun i t ↦ (A i ∩ Set.Icc (-1) 1).indicator (fun t ↦
    if i = 0 then g t * ENNReal.ofReal ((θ / 2) * |t| ^ (θ - 1)) else ENNReal.ofReal (1 / 2)) t
  have hf : ∀ i, Measurable (f i) := fun i ↦ Measurable.indicator (by
    by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte]
    exacts [hg.mul ((meas_rpow (θ / 2) _).comp continuous_abs.measurable), measurable_const])
    ((hA i).inter measurableSet_Icc)
  have hpow : (θ / 2) * (1 / 2) ^ (d - 1) = θ / 2 ^ d := by
    rw [one_div_pow, mul_one_div, div_div, ← pow_succ', Nat.sub_add_cancel (NeZero.pos d)]
  trans ∫⁻ y : Fin d → ℝ, ∏ i : Fin d, f i (y i) ∂(Measure.pi fun _ ↦ volume)
  · refine lintegral_congr fun y ↦ ?_; by_cases hy : ∀ i, y i ∈ A i ∩ Set.Icc (-1) 1
    · rw [Set.indicator_of_mem (⟨fun i ↦ (hy i).1, fun i ↦ (hy i).2⟩ : WithLp.toLp 2 y ∈
          B ∩ unitCube d), ← Finset.mul_prod_erase _ _ (Finset.mem_univ 0),
        Finset.prod_congr (g := fun _ ↦ ENNReal.ofReal (1 / 2)) rfl fun i hi ↦ by
          simp [f, hy i, Finset.ne_of_mem_erase hi], Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin, ← ENNReal.ofReal_pow
          (by positivity), show f 0 (y 0) = g (y 0) * ENNReal.ofReal ((θ / 2) * |y 0| ^ (θ - 1))
          by simp [f, hy 0]]; dsimp only [Pi.mul_apply]
      rw [mul_assoc (g (y 0)), ← ENNReal.ofReal_mul (by positivity), mul_right_comm, hpow, mul_comm]
    · push Not at hy; obtain ⟨i₀, hi₀⟩ := hy
      rw [Set.indicator_of_notMem (fun h ↦ hi₀ ⟨h.1 i₀, h.2 i₀⟩ :
          WithLp.toLp 2 y ∉ B ∩ unitCube d), eq_comm]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
  rw [TauCeti.lintegral_fintype_prod_eq_prod _ hf, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 0)]
  refine congrArg₂ (· * ·) (by simp [f, lintegral_indicator ((hA 0).inter measurableSet_Icc)])
    (Finset.prod_congr rfl fun i hi ↦ by
      dsimp [f]; simp only [Finset.ne_of_mem_erase hi, ↓reduceIte,
        lintegral_indicator ((hA i).inter measurableSet_Icc), setLIntegral_const])
private lemma lintegral_sharpRegMeasure_coord0 {d : ℕ} [NeZero d] {θ : ℝ} (hθ : 0 ≤ θ)
    {s : Set ℝ} (hs : MeasurableSet s) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in {x : Euc d | x 0 ∈ s}, g (x 0) ∂(sharpRegMeasure d θ) =
      ∫⁻ t in s ∩ Set.Icc (-1) 1, g t * ENNReal.ofReal ((θ / 2) * |t| ^ (θ - 1)) ∂volume := by
  rw [show {x : Euc d | x 0 ∈ s} = {x : Euc d | ∀ i, x i ∈ if i = 0 then s else Set.univ} from
      Set.ext fun x ↦ ⟨fun hx i ↦ by split_ifs with h; exacts [h ▸ hx, trivial], fun h ↦ by
        simpa using h 0⟩, lintegral_sharpRegMeasure_box_mul hθ (fun i ↦ by
      split_ifs; exacts [hs, MeasurableSet.univ]) hg, Finset.prod_eq_one fun i hi ↦ by
      simpa [Finset.ne_of_mem_erase hi] using volume_half_Icc, mul_one]; simp only [↓reduceIte]
private lemma lintegral_Ioc_rpow_eq {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ t in Set.Ioc a b, ENNReal.ofReal ((s / 2) * |t| ^ (s - 1)) ∂volume =
      ENNReal.ofReal ((b ^ s - a ^ s) / 2) := by
  rcases hab.eq_or_lt with rfl | _; · simp
  rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun t ↦ ENNReal.ofReal ((s / 2) * t ^ (s - 1)))
      fun t ht ↦ by simp [abs_of_pos (ha.trans_lt ht.1)], ← ofReal_integral_eq_lintegral_ofReal
      ((((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b) (by linarith : -1 < s - 1)).1)
        |>.mono_set (Set.Ioc_subset_Ioc ha le_rfl)).const_mul (s / 2)) ((ae_restrict_mem
        measurableSet_Ioc).mono fun _ ht ↦ mul_nonneg (by positivity) (Real.rpow_nonneg
        (ha.trans ht.1.le) _)), ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < s - 1)),
    sub_add_cancel]; congr 1; field_simp [hs.ne']
private lemma lintegral_neg_abs_set {f : ℝ → ℝ≥0∞} (hf : Measurable f) {s : Set ℝ}
    (hs : MeasurableSet s) : ∫⁻ t in s, f |t| ∂volume = ∫⁻ t in Neg.neg ⁻¹' s, f |t| ∂volume := by
  have hm : Measurable fun t : ℝ ↦ f |t| := hf.comp continuous_abs.measurable
  rw [← lintegral_indicator hs, ← lintegral_indicator (hs.preimage measurable_neg),
    ← (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp (hm.indicator hs)]
  exact lintegral_congr fun t ↦ by by_cases ht : -t ∈ s <;> simp [ht, abs_neg]
private lemma lintegral_Icc_abs_rpow_eq {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) :
    ∫⁻ t in Set.Icc (-r) r, ENNReal.ofReal ((s / 2) * |t| ^ (s - 1)) ∂volume =
      ENNReal.ofReal (r ^ s) := by
  rcases hr.eq_or_lt with rfl | hr0; · simp [Real.zero_rpow hs.ne']
  rw [← Set.Icc_union_Ioc_eq_Icc (neg_nonpos.mpr hr0.le) hr0.le, lintegral_union measurableSet_Ioc
      (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Icc (-r) 0) h2 ↦ h2.1.not_ge h1.2),
    lintegral_neg_abs_set (meas_rpow (s / 2) (s - 1)) measurableSet_Icc, show Neg.neg ⁻¹' Set.Icc
      (-r) 0 = Set.Icc 0 r from Set.ext fun _ ↦ ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    lintegral_Ioc_rpow_eq hs le_rfl hr0.le, Real.zero_rpow hs.ne', sub_zero,
    ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
private lemma lintegral_Ioo_abs_rpow_exact_le {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (c : ℝ)
    {r : ℝ} (hr : 0 < r) : ∫⁻ t in Set.Ioo (c - r) (c + r),
      ENNReal.ofReal ((θ / 2) * |t| ^ (θ - 1)) ∂volume ≤ ENNReal.ofReal (r ^ θ) := by
  wlog hc : 0 ≤ c generalizing c
  · rw [lintegral_neg_abs_set (meas_rpow (θ / 2) (θ - 1)) measurableSet_Ioo, preneg_Ioo,
      show -(c + r) = -c - r by ring, show -(c - r) = -c + r by ring]; exact this (-c) (by linarith)
  by_cases hcr : c ≤ r
  · have h0b : ∀ {b : ℝ}, 0 ≤ b → ∫⁻ t in Set.Ioo 0 b, ENNReal.ofReal ((θ / 2) * |t| ^ (θ - 1))
        ∂volume = ENNReal.ofReal (b ^ θ / 2) := fun hb ↦ by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, lintegral_Ioc_rpow_eq hθ le_rfl hb,
        Real.zero_rpow hθ.ne', sub_zero]
    have hconc := (Real.concaveOn_rpow hθ.le hθ1).2 (Set.mem_Ici.mpr (by linarith : 0 ≤ r - c))
      (Set.mem_Ici.mpr (by linarith : 0 ≤ c + r)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, show (1 / 2 : ℝ) * (r - c) + (1 / 2 : ℝ) * (c + r) = r by ring] at hconc
    refine ((lintegral_mono_set (t := Set.Ioo (c - r) 0 ∪ Set.Icc 0 (c + r)) fun (t : ℝ)
      (ht : t ∈ Set.Ioo (c - r) (c + r)) ↦ (lt_or_ge t 0).imp (⟨ht.1, ·⟩) (⟨·, ht.2.le⟩)).trans
      (lintegral_union_le _ (Set.Ioo (c - r) 0) _)).trans ?_
    rw [lintegral_neg_abs_set (meas_rpow (θ / 2) (θ - 1)) measurableSet_Ioo, preneg_Ioo, neg_zero,
      neg_sub, Measure.restrict_congr_set (Ioo_ae_eq_Ioc.trans Ioc_ae_eq_Icc).symm,
      h0b (by linarith), h0b (by linarith), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · push Not at hcr
    have h1 := Real.rpow_add_le_add_rpow (by linarith : 0 ≤ c - r) (by positivity : 0 ≤ 2 * r)
      hθ.le hθ1
    rw [show (c - r) + 2 * r = c + r by ring, Real.mul_rpow zero_le_two hr.le] at h1
    have h2 : (2 : ℝ) ^ θ * r ^ θ ≤ 2 * r ^ θ :=
      mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hθ1).trans_eq
          (Real.rpow_one 2)) (Real.rpow_nonneg hr.le θ)
    exact (lintegral_mono_set Set.Ioo_subset_Ioc_self).trans ((lintegral_Ioc_rpow_eq hθ
      (by linarith) (by linarith)).le.trans (ENNReal.ofReal_le_ofReal (by linarith)))
/-- Exact upper Ahlfors regularity for `sharpRegMeasure d θ` under standard Lean axioms. -/
theorem isUpperAhlforsMeasure_exact_sharpRegMeasure {d : ℕ} [NeZero d] {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    IsUpperAhlforsMeasure (unitBallVol (d - 1) / 2 ^ (d - 1)) θ (sharpRegMeasure d θ) := by
  have hbase := isUpperAhlforsMeasure_sharpRegMeasure (d := d) hθ hθ1
  refine isUpperAhlforsMeasure_iff.mpr ⟨hbase.isProbabilityMeasure, hbase.hasFiniteMoment,
    div_pos (unitBallVol_pos (d - 1)) (by positivity), hθ, hθ1, fun z η hη ↦ ?_⟩
  let e₀ : Euc d := EuclideanSpace.single 0 1; have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_in : ∀ v : Euc d, ⟪v, e₀⟫ = v 0 := fun v ↦ by simp [e₀, PiLp.inner_apply]
  let y_z : (ℝ ∙ e₀)ᗮ := (ℝ ∙ e₀)ᗮ.orthogonalProjectionOnto z
  have hy_z : (y_z : Euc d) + z 0 • e₀ = z := by
    rw [← he₀_in z, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℝ he₀ z,
      real_inner_comm e₀ z, sub_add_cancel]
  have hdim : Module.finrank ℝ (ℝ ∙ e₀)ᗮ = d - 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e₀)
    rw [finrank_span_singleton (fun h ↦ by simp [h] at he₀), finrank_euclideanSpace_fin] at h; omega
  have hvol_orth : (volume : Measure (ℝ ∙ e₀)ᗮ) (Metric.ball y_z η) =
      ENNReal.ofReal (η ^ (d - 1) * unitBallVol (d - 1)) := by
    let iso := (stdOrthonormalBasis ℝ (ℝ ∙ e₀)ᗮ).equiv (EuclideanSpace.basisFun (Fin (d - 1)) ℝ)
      (finCongr hdim)
    rw [Measure.addHaar_ball_center _ y_z η, show Metric.ball (0 : (ℝ ∙ e₀)ᗮ) η = iso ⁻¹'
        Metric.ball (0 : Euc (d - 1)) η from Set.ext fun _ ↦ by simp [Metric.mem_ball],
      iso.measurePreserving.measure_preimage measurableSet_ball.nullMeasurableSet,
      volume.addHaar_ball_of_pos _ hη, finrank_euclideanSpace_fin, ENNReal.ofReal_mul (pow_nonneg
        hη.le _), unitBallVol_def, measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  let g : Euc d → ℝ≥0∞ :=
    (Metric.ball z η).indicator fun x ↦ ENNReal.ofReal ((θ / 2 ^ d) * |x 0| ^ (θ - 1))
  let fW : (ℝ ∙ e₀)ᗮ → ℝ≥0∞ :=
    (Metric.ball y_z η).indicator fun _ ↦ ENNReal.ofReal (1 / 2 ^ (d - 1))
  let fT : ℝ → ℝ≥0∞ :=
    (Set.Ioo (z 0 - η) (z 0 + η)).indicator fun t ↦ ENNReal.ofReal ((θ / 2) * |t| ^ (θ - 1))
  have hslice_le : ∀ (w' : (ℝ ∙ e₀)ᗮ) (t : ℝ), g ((w' : Euc d) + t • e₀) ≤ fW w' * fT t := by
    intro w' t; by_cases hball : (w' : Euc d) + t • e₀ ∈ Metric.ball z η
    · have hc0 : ((w' : Euc d) + t • e₀) 0 = t := by
        rw [← he₀_in, inner_add_left, real_inner_smul_left,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp w'.2,
          real_inner_self_eq_norm_sq, he₀]; simp
      have hsq : ‖w' - y_z‖ ^ 2 + (t - z 0) ^ 2 < η ^ 2 := by
        rw [← TauCeti.norm_add_smul_sq e₀ he₀ (w' - y_z) (t - z 0), show ((w' - y_z :
            (ℝ ∙ e₀)ᗮ) : Euc d) + (t - z 0) • e₀ = (w' : Euc d) + t • e₀ - z by
            rw [Submodule.coe_sub, sub_smul, sub_add_sub_comm, hy_z]]
        exact pow_lt_pow_left₀ (by simpa [Metric.mem_ball, dist_eq_norm] using hball)
          (norm_nonneg _) two_ne_zero
      have hw' : w' ∈ Metric.ball y_z η := Metric.mem_ball.mpr (dist_eq_norm w' y_z ▸
        lt_of_pow_lt_pow_left₀ 2 hη.le (by nlinarith [sq_nonneg (t - z 0)]))
      have ht : t ∈ Set.Ioo (z 0 - η) (z 0 + η) := by
        have := abs_lt_of_sq_lt_sq' (by nlinarith [sq_nonneg ‖w' - y_z‖] :
          (t - z 0) ^ 2 < η ^ 2) hη.le; exact ⟨by linarith, by linarith⟩
      simp only [g, fW, fT, Set.indicator_of_mem hball, Set.indicator_of_mem hw',
        Set.indicator_of_mem ht, hc0]
      rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 2 ^ (d - 1))]
      exact le_of_eq (congrArg ENNReal.ofReal (by
        rw [show (2 : ℝ) ^ d = 2 ^ (d - 1) * 2 by
          rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos d)]]
        ring))
    · simp [g, Set.indicator_of_notMem hball]
  calc sharpRegMeasure d θ (Metric.ball z η)
    _ ≤ ∫⁻ x, g x ∂volume := by
        rw [sharpRegMeasure_def, withDensity_apply _ measurableSet_ball,
          Measure.restrict_restrict measurableSet_ball, ← unitCube_def,
          ← lintegral_indicator (measurableSet_ball.inter (isClosed_unitCube d).measurableSet)]
        exact lintegral_mono fun x ↦ by
          by_cases hb : x ∈ Metric.ball z η <;> by_cases hx : x ∈ unitCube d <;> simp [g, hb, hx]
    _ = ∫⁻ w' : (ℝ ∙ e₀)ᗮ, ∫⁻ t : ℝ, g ((w' : Euc d) + t • e₀) :=
        TauCeti.lintegral_eq_lintegral_lintegral_line e₀ he₀ (((meas_rpow (θ / 2 ^ d)
          (θ - 1)).comp (coordCont 0).abs.measurable).indicator measurableSet_ball).aemeasurable
    _ ≤ (∫⁻ w', fW w') * ∫⁻ t, fT t := (lintegral_mono fun w' ↦ (lintegral_mono
        (hslice_le w')).trans_eq (lintegral_const_mul (fW w') (((meas_rpow (θ / 2) _).comp
        continuous_abs.measurable).indicator measurableSet_Ioo))).trans_eq
        (lintegral_mul_const _ (measurable_const.indicator measurableSet_ball))
    _ ≤ ENNReal.ofReal (1 / 2 ^ (d - 1)) * ENNReal.ofReal (η ^ (d - 1) * unitBallVol (d - 1)) *
          ENNReal.ofReal (η ^ θ) := by
        dsimp [fW, fT]; rw [lintegral_indicator measurableSet_ball, setLIntegral_const, hvol_orth,
          lintegral_indicator measurableSet_Ioo]
        exact mul_le_mul_of_nonneg_left (lintegral_Ioo_abs_rpow_exact_le hθ hθ1 (z 0) hη)
          (by positivity)
    _ = ENNReal.ofReal ((unitBallVol (d - 1) / 2 ^ (d - 1)) * η ^ ((d : ℝ) - 1 + θ)) := by
        have := unitBallVol_nonneg (d - 1); rw [← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), Real.rpow_add hη, show (d : ℝ) - 1 =
            ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (NeZero.pos d)]; simp, Real.rpow_natCast]
        congr 1; ring
private lemma sharpRegMeasure_coord_eq_zero {d : ℕ} [NeZero d] {θ : ℝ} (hθ : 0 ≤ θ) (i : Fin d) :
    sharpRegMeasure d θ {x : Euc d | x i = 0} = 0 := by
  rw [show {x : Euc d | x i = 0} = {x : Euc d | ∀ j, x j ∈ if j = i then {0} else Set.univ} from
      Set.ext fun x ↦ ⟨fun hx j ↦ by split_ifs with h; exacts [h ▸ hx, trivial], fun h ↦ by
        simpa using h i⟩, ← setLIntegral_one, lintegral_sharpRegMeasure_box_mul hθ (fun j ↦ by
      split_ifs; exacts [measurableSet_singleton 0, MeasurableSet.univ]) (g := fun _ ↦ 1)
      measurable_const]
  simp only [one_mul]; by_cases hi0 : i = 0; · subst hi0; simp
  · exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_erase.mpr
      ⟨hi0, Finset.mem_univ i⟩) (by simp))
private lemma uniqueSharpSource_coord1_eq_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {θ : ℝ} (hθ : 0 ≤ θ) (ε : ℝ) : uniqueSharpSource (d := d) θ ε {x : Euc d | x 1 = 0} = 0 := by
  rw [uniqueSharpSource_def, Measure.map_apply (measurable_collapseMap ε) (coordZeroMeas 1),
    show collapseMap (d := d) ε ⁻¹' {x : Euc d | x 1 = 0} = {x : Euc d | x 1 = 0} by
      ext x; simp [collapseMap_apply_of_ne ε x (one_ne_zero_fin hd)]]
  exact sharpRegMeasure_coord_eq_zero hθ 1
private lemma uniqueSharpSource_zero_coord1 {d : ℕ} [NeZero d] (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) {t : Set ℝ} (ht : MeasurableSet t) :
    uniqueSharpSource (d := d) θ ε {x : Euc d | x 0 = 0 ∧ x 1 ∈ t} =
      ENNReal.ofReal (ε ^ θ / 2) * volume (t ∩ Set.Icc (-1) 1) := by
  have h10 := one_ne_zero_fin hd; have hε0 := hε.1
  let A : Fin d → Set ℝ := fun i ↦ if i = 0 then Set.Icc (-ε) ε else if i = 1 then t else Set.univ
  have hc0 : ∀ x : Euc d, collapseMap ε x 0 = 0 ↔ x 0 ∈ Set.Icc (-ε) ε := fun x ↦ by
    rw [collapseMap_apply_zero]; split_ifs with h; exacts [iff_of_true rfl (abs_le.mp h),
      iff_of_false (fun h0 ↦ h (by simpa [h0] using hε0)) (mt abs_le.mpr h)]
  have hpre : collapseMap (d := d) ε ⁻¹' {x : Euc d | x 0 = 0 ∧ x 1 ∈ t} =
      {x : Euc d | ∀ i, x i ∈ A i} := Set.ext fun x ↦ ⟨fun ⟨h0, h1⟩ i ↦ by
    dsimp [A]; split_ifs with ha hb
    exacts [ha ▸ (hc0 x).mp h0, hb ▸ by simpa [collapseMap_apply_of_ne ε x h10] using h1, trivial],
    fun h ↦ ⟨(hc0 x).mpr (by simpa [A] using h 0),
      by simpa [A, h10, collapseMap_apply_of_ne ε x h10] using h 1⟩⟩
  rw [uniqueSharpSource_def, Measure.map_apply (s := {x : Euc d | x 0 = 0 ∧ x 1 ∈ t})
      (measurable_collapseMap ε) ((coordZeroMeas 0).inter (ht.preimage (coordCont 1).measurable)),
    hpre, ← setLIntegral_one, lintegral_sharpRegMeasure_box_mul (d := d) (A := A) hθ.le (fun i ↦ by
      dsimp [A]; split_ifs; exacts [measurableSet_Icc, ht, MeasurableSet.univ]) (g := fun _ ↦ 1)
      measurable_const]
  simp only [one_mul]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ 1⟩),
    Finset.prod_eq_one (fun i hi ↦ by simpa [A, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
      (Finset.mem_erase.mp hi).1] using volume_half_Icc), mul_one,
    show A 0 = Set.Icc (-ε) ε by simp [A], show A 1 = t by simp [A, h10],
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc (by linarith [hε.2]) hε.2),
    lintegral_Icc_abs_rpow_eq hθ hε0, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; ring
private lemma uniqueSharpSource_region_measures {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {θ : ℝ} (hθ : 0 < θ) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    uniqueSharpSource (d := d) θ ε {x : Euc d | 0 < x 0} = ENNReal.ofReal ((1 - ε ^ θ) / 2) ∧
    uniqueSharpSource (d := d) θ ε {x : Euc d | x 0 < 0} = ENNReal.ofReal ((1 - ε ^ θ) / 2) ∧
    uniqueSharpSource (d := d) θ ε {x : Euc d | x 0 = 0 ∧ 0 < x 1} = ENNReal.ofReal (ε ^ θ / 2) ∧
    uniqueSharpSource (d := d) θ ε {x : Euc d | x 0 = 0 ∧ x 1 < 0} =
      ENNReal.ofReal (ε ^ θ / 2) := by
  have hmap : ∀ {P : Euc d → Prop} {s : Set ℝ}, MeasurableSet {x : Euc d | P x} →
      MeasurableSet s → collapseMap (d := d) ε ⁻¹' {x | P x} = {x | x 0 ∈ s} →
      uniqueSharpSource (d := d) θ ε {x | P x} =
        ∫⁻ t in s ∩ Set.Icc (-1) 1, ENNReal.ofReal ((θ / 2) * |t| ^ (θ - 1)) ∂volume := by
    intro P s hP hs hpre
    rw [uniqueSharpSource_def, Measure.map_apply (measurable_collapseMap ε) hP, hpre]
    simpa using lintegral_sharpRegMeasure_coord0 (d := d) hθ.le hs (g := fun _ ↦ 1) measurable_const
  have hIoc : ∫⁻ t in Set.Ioc ε 1, ENNReal.ofReal ((θ / 2) * |t| ^ (θ - 1)) ∂volume =
      ENNReal.ofReal ((1 - ε ^ θ) / 2) := by rw [lintegral_Ioc_rpow_eq hθ hε.1 hε.2, Real.one_rpow]
  have hIoi : ∀ {a : ℝ}, 0 ≤ a → Set.Ioi a ∩ Set.Icc (-1 : ℝ) 1 = Set.Ioc a 1 := fun ha ↦
    Set.ext fun _ ↦ ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith, h2⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmap (isOpen_lt continuous_const (coordCont 0)).measurableSet (measurableSet_Ioi (a := ε))
        (Set.ext fun x ↦ by
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi, collapseMap_apply_zero]
          split_ifs with h; exacts [⟨fun h0 ↦ absurd h0 (lt_irrefl 0), fun hlt ↦ by
            linarith [(abs_le.mp h).2]⟩, by push Not at h; exact ⟨fun hx ↦ by
              rwa [abs_of_pos hx] at h, hε.1.trans_lt⟩]), hIoi hε.1, hIoc]
  · rw [hmap (isOpen_lt (coordCont 0) continuous_const).measurableSet (measurableSet_Iio (a := -ε))
        (Set.ext fun x ↦ by
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Iio, collapseMap_apply_zero]
          split_ifs with h; exacts [⟨fun h0 ↦ absurd h0 (lt_irrefl 0), fun hlt ↦ by
            linarith [(abs_le.mp h).1]⟩, by push Not at h; exact ⟨fun hx ↦ by
              rw [abs_of_neg hx] at h; linarith, fun _ ↦ by linarith [hε.1]⟩]),
      lintegral_neg_abs_set (meas_rpow (θ / 2) (θ - 1)) (measurableSet_Iio.inter measurableSet_Icc),
      show Neg.neg ⁻¹' (Set.Iio (-ε) ∩ Set.Icc (-1 : ℝ) 1) = Set.Ioc ε 1 by
        ext; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioc]
        exact ⟨fun ⟨_, _, _⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith, by linarith [hε.1]⟩⟩, hIoc]
  · rw [show {x : Euc d | x 0 = 0 ∧ 0 < x 1} = {x : Euc d | x 0 = 0 ∧ x 1 ∈ Set.Ioi 0} from rfl,
      uniqueSharpSource_zero_coord1 hd hθ hε measurableSet_Ioi, hIoi le_rfl, Real.volume_Ioc]
    norm_num
  · rw [show {x : Euc d | x 0 = 0 ∧ x 1 < 0} = {x : Euc d | x 0 = 0 ∧ x 1 ∈ Set.Iio 0} from rfl,
      uniqueSharpSource_zero_coord1 hd hθ hε measurableSet_Iio,
      show Set.Iio (0 : ℝ) ∩ Set.Icc (-1) 1 = Set.Ico (-1) 0 by
        ext; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
        exact ⟨fun ⟨a, b, _⟩ ↦ ⟨b, a⟩, fun ⟨a, b⟩ ↦ ⟨b, a, by linarith⟩⟩, Real.volume_Ico]; norm_num
private lemma support_sharpPlan_aux {d : ℕ} [NeZero d] (θ ε c : ℝ) (hc : c = 1 / 2 ∨ c = -(1 / 2)) :
    (TauCeti.graphPlan (sharpMap (d := d) c) (uniqueSharpSource θ ε)).support ⊆ {z | z.2 ∈
      TauCeti.subdifferential (innerₗ (Euc d)) (fun u ↦ (sharpRegPotential d u : EReal)) z.1} := by
  have hcl : IsClosed {z : Euc d × Euc d | z.2 ∈ TauCeti.subdifferential (innerₗ (Euc d))
      (fun u ↦ (sharpRegPotential d u : EReal)) z.1} := by
    rw [show {z : Euc d × Euc d | z.2 ∈ TauCeti.subdifferential (innerₗ (Euc d))
        (fun u ↦ (sharpRegPotential d u : EReal)) z.1} = ⋂ u : Euc d, {z | |z.1 0| +
        ⟪u - z.1, z.2⟫ ≤ |u 0|} from Set.ext fun ⟨_, _⟩ ↦ by simp
        [TauCeti.mem_subdifferential_coe_iff (innerₗ (Euc d)), sharpRegPotential_apply,
        inner_sub_left]]
    exact isClosed_iInter fun u ↦ isClosed_le ((((coordCont 0).comp continuous_fst).abs).add
      ((continuous_const.sub continuous_fst).inner continuous_snd)) continuous_const
  refine Measure.support_subset_of_isClosed hcl (ae_iff.mp <| (TauCeti.ae_graphPlan_iff
    (measurable_sharpMap (d := d) c).aemeasurable hcl.measurableSet).mpr (.of_forall fun x ↦ ?_))
  rw [TauCeti.mem_subdifferential_coe_iff (innerₗ (Euc d))]; intro u
  let s : ℝ := if x 0 ≠ 0 then Real.sign (x 0) else c * Real.sign (x 1)
  have hs : |s| ≤ 1 ∧ s * x 0 = |x 0| := by
    rcases lt_trichotomy (x 0) 0 with hx0 | hx0 | hx0
    · simp [s, hx0.ne, Real.sign_of_neg hx0, abs_of_neg hx0]
    · refine ⟨?_, by simp [hx0]⟩; rcases hc with rfl | rfl <;>
        rcases Real.sign_apply_eq (x 1) with h | h | h <;> simp [s, hx0, h] <;> norm_num
    · simp [s, hx0.ne', Real.sign_of_pos hx0, abs_of_pos hx0]
  have he₀ : ∀ v : Euc d, ⟪v, s • (EuclideanSpace.single 0 (1 : ℝ) : Euc d)⟫ = s * v 0 :=
    fun v ↦ by simp [PiLp.inner_apply, mul_comm]
  simp only [sharpRegPotential_apply, innerₗ_apply_apply, sharpMap]
  change |x 0| + ⟪u - x, s • (EuclideanSpace.single 0 (1 : ℝ) : Euc d)⟫ ≤ |u 0|
  rw [inner_sub_left, he₀, he₀]; linarith [hs.2, (le_abs_self (s * u 0)).trans ((abs_mul s
    (u 0)).trans_le ((mul_le_mul_of_nonneg_right hs.1 (abs_nonneg _)).trans_eq (one_mul _)))]
private lemma hasLaw_sharpMap_aux {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {θ : ℝ} (hθ : 0 < θ) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) {c : ℝ}
    (hc : c = 1 / 2 ∨ c = -(1 / 2)) : ProbabilityTheory.HasLaw (sharpMap (d := d) c)
      (uniqueSharpTarget (d := d) θ ε) (uniqueSharpSource (d := d) θ ε) := by
  refine ⟨(measurable_sharpMap (d := d) c).aemeasurable, ?_⟩
  let e₀ : Euc d := EuclideanSpace.single 0 1
  obtain ⟨hμ₀, hμ₁, hμ₂, hμ₃⟩ := uniqueSharpSource_region_measures hd hθ hε
  ext s hs; rw [Measure.map_apply (measurable_sharpMap (d := d) c) hs]
  let A := sharpMap (d := d) c ⁻¹' s
  have hA : MeasurableSet A := hs.preimage (measurable_sharpMap _)
  have hm_pt : ∀ (B : Set (Euc d)) (y : Euc d), (∀ x ∈ B, sharpMap (d := d) c x = y) →
      uniqueSharpSource (d := d) θ ε (A ∩ B) = uniqueSharpSource (d := d) θ ε B * s.indicator 1 y :=
    fun B y hTy ↦ by
      by_cases hy : y ∈ s
      · rw [Set.indicator_of_mem hy, Pi.one_apply, mul_one,
          Set.inter_eq_right.mpr fun x hx ↦ by simpa [A, hTy x hx] using hy]
      · rw [Set.indicator_of_notMem hy, mul_zero,
          show A ∩ B = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun x ⟨h1, h2⟩ ↦
            hy (hTy x h2 ▸ h1),
          measure_empty]
  have hsplit : ∀ (B : Set (Euc d)), MeasurableSet B → ∀ (i : Fin d),
      uniqueSharpSource (d := d) θ ε (B \ {x | x i = 0}) =
        uniqueSharpSource (d := d) θ ε (B ∩ {x | 0 < x i}) +
        uniqueSharpSource (d := d) θ ε (B ∩ {x | x i < 0}) := fun B hB i ↦ by
    rw [show B \ {x | x i = 0} = B ∩ {x | 0 < x i} ∪ B ∩ {x | x i < 0} from Set.ext fun x ↦
      ⟨fun ⟨hx, h0⟩ ↦ (lt_or_gt_of_ne h0).elim (fun h ↦ Or.inr ⟨hx, h⟩) (fun h ↦ Or.inl ⟨hx, h⟩),
       fun h ↦ h.elim (fun ⟨hx, h⟩ ↦ ⟨hx, h.ne'⟩) (fun ⟨hx, h⟩ ↦ ⟨hx, h.ne⟩)⟩]
    exact measure_union (Set.disjoint_left.mpr fun z h1 h2 ↦
      not_lt_of_gt (show 0 < z i from h1.2) (show z i < 0 from h2.2))
      (hB.inter (isOpen_lt (coordCont i) continuous_const).measurableSet)
  have hzero0 : uniqueSharpSource (d := d) θ ε (A ∩ {x | x 0 = 0}) =
      uniqueSharpSource (d := d) θ ε (A ∩ {x | x 0 = 0 ∧ 0 < x 1}) +
        uniqueSharpSource (d := d) θ ε (A ∩ {x | x 0 = 0 ∧ x 1 < 0}) := by
    rw [← measure_inter_add_sdiff (A ∩ {x | x 0 = 0}) (coordZeroMeas 1), measure_mono_null
        Set.inter_subset_right (uniqueSharpSource_coord1_eq_zero hd hθ.le ε), zero_add,
      hsplit _ (hA.inter (coordZeroMeas 0)) 1, Set.inter_assoc, Set.inter_assoc]; rfl
  change uniqueSharpSource (d := d) θ ε A = _
  rw [← measure_inter_add_sdiff A (coordZeroMeas 0), hzero0, hsplit _ hA 0,
    hm_pt {x | 0 < x 0} e₀ (fun x (hx : 0 < x 0) ↦ by
      simp [sharpMap, e₀, hx.ne', Real.sign_of_pos hx]),
    hm_pt {x | x 0 < 0} (-e₀) (fun x (hx : x 0 < 0) ↦ by
      simp [sharpMap, e₀, hx.ne, Real.sign_of_neg hx]),
    hm_pt {x | x 0 = 0 ∧ 0 < x 1} (c • e₀) (fun x (hx : x 0 = 0 ∧ 0 < x 1) ↦ by
      simp [sharpMap, e₀, hx.1, Real.sign_of_pos hx.2]),
    hm_pt {x | x 0 = 0 ∧ x 1 < 0} ((-c) • e₀) (fun x (hx : x 0 = 0 ∧ x 1 < 0) ↦ by
      simp [sharpMap, e₀, hx.1, Real.sign_of_neg hx.2]),
    hμ₀, hμ₁, hμ₂, hμ₃, uniqueSharpTarget_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  rcases hc with rfl | rfl <;> [simp [e₀, neg_smul]; simp [e₀, neg_smul, neg_neg]] <;> ring
private lemma isQuadraticOptimalPlan_sharpPlan_aux {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {θ : ℝ} (hθ : 0 < θ) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) {c : ℝ}
    (hc : c = 1 / 2 ∨ c = -(1 / 2)) :
    IsQuadraticOptimalPlan (TauCeti.graphPlan (sharpMap (d := d) c) (uniqueSharpSource θ ε))
      (uniqueSharpSource (d := d) θ ε) (uniqueSharpTarget (d := d) θ ε) := by
  have hρ := isSupportedProbOn_uniqueSharpSource (d := d) hθ ε
  have hμ := isSupportedProbOn_uniqueSharpTarget (d := d) hθ hε
  have _ := hρ.isProbabilityMeasure; have _ := hμ.isProbabilityMeasure
  rw [isQuadraticOptimalPlan_iff]
  exact (TauCeti.isCoupling_graphPlan (hasLaw_sharpMap_aux hd hθ hε hc))
    |>.isOptimalCoupling_of_ae_mem_subdifferential (hρ.hasFiniteMoment (isBounded_unitCube d)
      2).memLp_id (hμ.hasFiniteMoment (isBounded_unitCube d) 2).memLp_id (mem_ae_iff.mpr
        (measure_mono_null (Set.compl_subset_compl.mpr (support_sharpPlan_aux θ ε c hc))
          Measure.measure_compl_support))
/-- Pushforward law of `uniqueSharpMap₀` under standard Lean axioms. -/
theorem hasLaw_uniqueSharpMap₀ {d : ℕ} [NeZero d] (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) : ProbabilityTheory.HasLaw (uniqueSharpMap₀ (d := d))
      (uniqueSharpTarget (d := d) θ ε) (uniqueSharpSource (d := d) θ ε) :=
  hasLaw_sharpMap_aux hd hθ hε (Or.inl rfl)
/-- Pushforward law of `uniqueSharpMap₁` under standard Lean axioms. -/
theorem hasLaw_uniqueSharpMap₁ {d : ℕ} [NeZero d] (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) : ProbabilityTheory.HasLaw (uniqueSharpMap₁ (d := d))
      (uniqueSharpTarget (d := d) θ ε) (uniqueSharpSource (d := d) θ ε) :=
  hasLaw_sharpMap_aux hd hθ hε (Or.inr rfl)
/-- Support of `uniqueSharpPlan₀ θ ε` lies in $\partial(|x_1|)$ under standard Lean axioms. -/
theorem support_uniqueSharpPlan₀_subset_subdifferential {d : ℕ} [NeZero d] (θ ε : ℝ) :
    (uniqueSharpPlan₀ (d := d) θ ε).support ⊆ {z | z.2 ∈ TauCeti.subdifferential
      (innerₗ (EuclideanSpace ℝ (Fin d))) (fun u ↦ (sharpRegPotential d u : EReal)) z.1} :=
  support_sharpPlan_aux θ ε (1 / 2) (Or.inl rfl)
/-- Support of `uniqueSharpPlan₁ θ ε` lies in $\partial(|x_1|)$ under standard Lean axioms. -/
theorem support_uniqueSharpPlan₁_subset_subdifferential {d : ℕ} [NeZero d] (θ ε : ℝ) :
    (uniqueSharpPlan₁ (d := d) θ ε).support ⊆ {z | z.2 ∈ TauCeti.subdifferential
      (innerₗ (EuclideanSpace ℝ (Fin d))) (fun u ↦ (sharpRegPotential d u : EReal)) z.1} :=
  support_sharpPlan_aux θ ε (-(1 / 2)) (Or.inr rfl)
/-- `uniqueSharpPlan₀ θ ε` is supported on `unitCube d ×ˢ unitCube d` under standard Lean axioms. -/
theorem isSupportedProbOn_uniqueSharpPlan₀ {d : ℕ} [NeZero d] (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) : IsSupportedProbOn (unitCube d ×ˢ unitCube d)
      (uniqueSharpPlan₀ (d := d) θ ε) :=
  (isSupportedProbOn_uniqueSharpSource (d := d) hθ ε).prod_of_isCoupling
    (TauCeti.isCoupling_graphPlan (hasLaw_uniqueSharpMap₀ hd hθ hε))
    (isSupportedProbOn_uniqueSharpTarget hθ hε)
/-- `uniqueSharpPlan₁ θ ε` is supported on `unitCube d ×ˢ unitCube d` under standard Lean axioms. -/
theorem isSupportedProbOn_uniqueSharpPlan₁ {d : ℕ} [NeZero d] (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) : IsSupportedProbOn (unitCube d ×ˢ unitCube d)
      (uniqueSharpPlan₁ (d := d) θ ε) :=
  (isSupportedProbOn_uniqueSharpSource (d := d) hθ ε).prod_of_isCoupling
    (TauCeti.isCoupling_graphPlan (hasLaw_uniqueSharpMap₁ hd hθ hε))
    (isSupportedProbOn_uniqueSharpTarget hθ hε)
/-- `uniqueSharpPlan₀ θ ε` is quadratic optimal under standard Lean axioms. -/
theorem isQuadraticOptimalPlan_uniqueSharpPlan₀ {d : ℕ} [NeZero d] (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) : IsQuadraticOptimalPlan (uniqueSharpPlan₀ (d := d) θ ε)
      (uniqueSharpSource (d := d) θ ε) (uniqueSharpTarget (d := d) θ ε) :=
  isQuadraticOptimalPlan_sharpPlan_aux hd hθ hε (Or.inl rfl)
/-- `uniqueSharpPlan₁ θ ε` is quadratic optimal under standard Lean axioms. -/
theorem isQuadraticOptimalPlan_uniqueSharpPlan₁ {d : ℕ} [NeZero d] (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) : IsQuadraticOptimalPlan (uniqueSharpPlan₁ (d := d) θ ε)
      (uniqueSharpSource (d := d) θ ε) (uniqueSharpTarget (d := d) θ ε) :=
  isQuadraticOptimalPlan_sharpPlan_aux hd hθ hε (Or.inr rfl)
private lemma integrable_norm_collapseMap_sub_rpow {d : ℕ} [NeZero d] {θ r₀ : ℝ} (hθ : 0 < θ)
    (hr₀ : 0 < r₀) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x : Euc d ↦ ‖collapseMap (d := d) ε x - x‖ ^ r₀) (sharpRegMeasure d θ) := by
  have _ := (isSupportedProbOn_sharpRegMeasure (d := d) hθ).isProbabilityMeasure
  refine Integrable.of_bound (((measurable_collapseMap ε).sub measurable_id).norm.pow_const
    r₀).aestronglyMeasurable (1 ^ r₀) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), norm_collapseMap_sub]; split_ifs with hx
  exacts [Real.rpow_le_rpow (abs_nonneg _) (hx.trans hε.2) hr₀.le, by simp [Real.zero_rpow hr₀.ne']]
/-- Exact displacement integral $\int \|P_\varepsilon(x) - x\|^{r_0}\,d\tilde{\rho}$ under
standard Lean axioms. -/
theorem integral_norm_collapseMap_sub_rpow {d : ℕ} [NeZero d] {θ : ℝ} (hθ : 0 < θ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x, ‖collapseMap (d := d) ε x - x‖ ^ r₀ ∂(sharpRegMeasure d θ) =
      (θ / (r₀ + θ)) * ε ^ (r₀ + θ) := by
  have hε0 := hε.1; let B : Set (Euc d) := {x | x 0 ∈ Set.Icc (-ε) ε}
  have hB : MeasurableSet B := measurableSet_Icc.preimage (coordCont 0).measurable
  have hm : Measurable fun t : ℝ ↦ ENNReal.ofReal (((r₀ + θ) / 2) * |t| ^ (r₀ + θ - 1)) :=
    (meas_rpow _ _).comp continuous_abs.measurable
  have hlint : ∫⁻ x, ENNReal.ofReal (‖collapseMap (d := d) ε x - x‖ ^ r₀) ∂(sharpRegMeasure d θ) =
      ENNReal.ofReal ((θ / (r₀ + θ)) * ε ^ (r₀ + θ)) := by
    rw [show (fun x : Euc d ↦ ENNReal.ofReal (‖collapseMap (d := d) ε x - x‖ ^ r₀)) =
        B.indicator fun x ↦ ENNReal.ofReal (|x 0| ^ r₀) by
      ext x; simp only [norm_collapseMap_sub]; by_cases hx : |x 0| ≤ ε
      · simp [B, hx, (abs_le.mp hx).1, (abs_le.mp hx).2]
      · simp [B, hx, mt abs_le.mpr hx, Real.zero_rpow hr₀.ne'],
      lintegral_indicator hB,
      lintegral_sharpRegMeasure_coord0 (d := d) hθ.le measurableSet_Icc
        (continuous_abs.measurable.pow_const r₀).ennreal_ofReal, Set.inter_eq_left.mpr
        (Set.Icc_subset_Icc (by linarith [hε.2]) hε.2), ENNReal.ofReal_mul (by positivity),
      ← lintegral_Icc_abs_rpow_eq (by positivity : 0 < r₀ + θ) hε0, ← lintegral_const_mul _ hm]
    refine lintegral_congr_ae (ae_restrict_of_ae
      ((ae_iff.mpr (by simp) : ∀ᵐ t : ℝ ∂volume, t ≠ 0).mono fun t ht ↦ ?_))
    dsimp only; rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [show |t| ^ r₀ * ((θ / 2) * |t| ^ (θ - 1)) = (θ / (r₀ + θ)) * (((r₀ + θ) / 2) *
      (|t| ^ r₀ * |t| ^ (θ - 1))) by field_simp [show r₀ + θ ≠ 0 by positivity],
      ← Real.rpow_add (abs_pos.mpr ht), add_sub_assoc]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_norm_collapseMap_sub_rpow hθ hr₀ hε)
    (.of_forall fun _ ↦ by positivity)] at hlint
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ by positivity)
    (by positivity)).mp hlint
private lemma measurable_collapsePair {d : ℕ} [NeZero d] (ε : ℝ) :
    Measurable fun x : Euc d ↦ (collapseMap ε x, x) :=
  (measurable_collapseMap ε).prodMk measurable_id
private lemma isCoupling_collapseMap {d : ℕ} [NeZero d] (θ ε : ℝ) :
    TauCeti.IsCoupling ((sharpRegMeasure d θ).map fun x ↦ (collapseMap ε x, x))
      (uniqueSharpSource (d := d) θ ε) (sharpRegMeasure d θ) :=
  ⟨by rw [Measure.fst, Measure.map_map measurable_fst (measurable_collapsePair ε)]; rfl,
   by rw [Measure.snd, Measure.map_map measurable_snd (measurable_collapsePair ε)]
      exact Measure.map_id⟩
/-- Finite-exponent $W_r$ bound under standard Lean axioms. -/
theorem marginalW_uniqueSharpSource_le {d : ℕ} [NeZero d] {θ : ℝ} (hθ : 0 < θ)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) {r : ℝ≥0∞} (hr : 1 ≤ r) (hr_top : r ≠ ⊤) :
    marginalW r (uniqueSharpSource (d := d) θ ε) (sharpRegMeasure d θ) ≤
      ε ^ ((r.toReal + θ) / r.toReal) := by
  have _ := (isSupportedProbOn_sharpRegMeasure (d := d) hθ).isProbabilityMeasure
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le hr).ne'; have hr_pos := ENNReal.toReal_pos hr₀ hr_top
  have hpow_le : TauCeti.wassersteinEDist r (uniqueSharpSource (d := d) θ ε)
      (sharpRegMeasure d θ) ^ r.toReal ≤ ENNReal.ofReal (ε ^ (r.toReal + θ)) := by
    refine (ENNReal.rpow_le_rpow (TauCeti.wassersteinEDist_le (isCoupling_collapseMap θ ε) r)
      hr_pos.le).trans ?_
    rw [TauCeti.eLpNorm_rpow_eq_lintegral hr₀ hr_top measurable_edist.aemeasurable, lintegral_map
        (measurable_edist.pow_const r.toReal) (measurable_collapsePair ε),
      show (fun x : Euc d ↦ edist (collapseMap ε x) x ^ r.toReal) = fun x ↦
        ENNReal.ofReal (‖collapseMap ε x - x‖ ^ r.toReal) by
          ext x; rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
            hr_pos.le], ← ofReal_integral_eq_lintegral_ofReal (integrable_norm_collapseMap_sub_rpow
        hθ hr_pos hε) (.of_forall fun _ ↦ by positivity),
      integral_norm_collapseMap_sub_rpow hθ hr_pos hε]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (Real.rpow_nonneg hε.1 _)
      (div_le_one_of_le₀ (by linarith) (by positivity)))
  rw [marginalW_def, ← ENNReal.toReal_ofReal (Real.rpow_nonneg hε.1 _)]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
  have h1 := ENNReal.rpow_le_rpow hpow_le (by positivity : 0 ≤ 1 / r.toReal)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hε.1 (r.toReal + θ)) (by positivity),
    ← Real.rpow_mul hε.1, mul_one_div] at h1
/-- Infinite-exponent bound $W_\infty(\rho_\varepsilon, \tilde{\rho}) \le \varepsilon$ under
standard Lean axioms. -/
theorem marginalW_top_uniqueSharpSource_le {d : ℕ} [NeZero d] {θ : ℝ} (hθ : 0 < θ)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    marginalW ⊤ (uniqueSharpSource (d := d) θ ε) (sharpRegMeasure d θ) ≤ ε := by
  have _ := (isSupportedProbOn_sharpRegMeasure (d := d) hθ).isProbabilityMeasure
  rw [marginalW_def]; nth_rw 2 [← ENNReal.toReal_ofReal hε.1]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ((TauCeti.wassersteinEDist_le
    (isCoupling_collapseMap θ ε) ⊤).trans ?_)
  rw [eLpNorm_exponent_top measurable_edist.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ((ae_map_iff (measurable_collapsePair ε).aemeasurable
    (measurableSet_le measurable_edist.eNorm measurable_const)).mpr (.of_forall fun x ↦ ?_))
  simp only [eNorm_eq_self, edist_dist, dist_eq_norm, norm_collapseMap_sub]
  exact ENNReal.ofReal_le_ofReal (by split_ifs with hx; exacts [hx, hε.1])

/-! ### 4. Plan Diameter Lower Bound, Proposition 5.1, and Exponent-Optimality Corollaries -/

private lemma planFin_cube {d : ℕ} {q : ℝ} (hq : 1 ≤ q) {γ₀ γ₁ : Measure (Euc d × Euc d)}
    (h₀ : IsSupportedProbOn (unitCube d ×ˢ unitCube d) γ₀)
    (h₁ : IsSupportedProbOn (unitCube d ×ˢ unitCube d) γ₁) :
    TauCeti.wassersteinEDist (ENNReal.ofReal q) (γ₀.map (WithLp.toLp (ENNReal.ofReal q)))
      (γ₁.map (WithLp.toLp (ENNReal.ofReal q))) ≠ ⊤ :=
  planWassersteinEDist_ne_top_of_isSupportedProbOn hq (isBounded_unitCube d) (isBounded_unitCube d)
    (isBounded_unitCube d) (isBounded_unitCube d) h₀ h₁
/-- Plan-distance bound $8^{-1}\varepsilon^{\theta/q} \le W_q(\gamma_0^\varepsilon,
\gamma_1^\varepsilon)$ under standard Lean axioms. -/
theorem planW_uniqueSharpPlan₀_uniqueSharpPlan₁_ge {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {θ : ℝ} (hθ : 0 < θ) {q : ℝ} (hq : 1 ≤ q) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (8 : ℝ)⁻¹ * ε ^ (θ / q) ≤
      planW q (uniqueSharpPlan₀ (d := d) θ ε) (uniqueSharpPlan₁ (d := d) θ ε) := by
  have hε0 := hε.1; have hsupp₀ := isSupportedProbOn_uniqueSharpPlan₀ hd hθ hε
  have hsupp₁ := isSupportedProbOn_uniqueSharpPlan₁ hd hθ hε; have _ := hsupp₀.isProbabilityMeasure
  have _ := hsupp₁.isProbabilityMeasure; let e₀ : Euc d := EuclideanSpace.single 0 1
  have hc1 := coordCont (d := d) 1
  let F₀ : Set (Euc d × Euc d) :=
    (Set.univ ×ˢ {e₀, -e₀, (1 / 2 : ℝ) • e₀}) ∪ ({x | x 1 ≤ 0} ×ˢ {-(1 / 2 : ℝ) • e₀})
  have hF₀ : IsClosed F₀ := (isClosed_univ.prod (Set.toFinite _).isClosed).union
    ((isClosed_Iic.preimage hc1).prod isClosed_singleton)
  have hne1 : ∀ᵐ x : Euc d ∂uniqueSharpSource θ ε, x 1 ≠ 0 :=
    ae_iff.mpr (by simpa using uniqueSharpSource_coord1_eq_zero hd hθ.le ε)
  have hsupp₀_F₀ : (uniqueSharpPlan₀ (d := d) θ ε).support ⊆ F₀ := by
    refine Measure.support_subset_of_isClosed hF₀ (ae_iff.mp <| (TauCeti.ae_graphPlan_iff
      (P := (· ∈ F₀)) measurable_uniqueSharpMap₀.aemeasurable hF₀.measurableSet).mpr ?_)
    filter_upwards [hne1] with x hx1; rcases lt_trichotomy (x 0) 0 with hx0 | hx0 | hx0
    · exact Or.inl ⟨trivial, by simp [uniqueSharpMap₀, e₀, hx0.ne, Real.sign_of_neg hx0]⟩
    · rcases hx1.lt_or_gt with h | h; exacts
        [Or.inr ⟨h.le, by simp [uniqueSharpMap₀, e₀, hx0, Real.sign_of_neg h]⟩,
         Or.inl ⟨trivial, by simp [uniqueSharpMap₀, e₀, hx0, Real.sign_of_pos h]⟩]
    · exact Or.inl ⟨trivial, by simp [uniqueSharpMap₀, e₀, hx0.ne', Real.sign_of_pos hx0]⟩
  let E : Set (Euc d × Euc d) :=
    {x : Euc d | x 0 = 0 ∧ x 1 ∈ Set.Icc (1 / 2 : ℝ) 1} ×ˢ {-(1 / 2 : ℝ) • e₀}
  have hE_src : MeasurableSet {x : Euc d | x 0 = 0 ∧ x 1 ∈ Set.Icc (1 / 2 : ℝ) 1} :=
    (coordZeroMeas 0).inter (measurableSet_Icc.preimage hc1.measurable)
  have hE_mass : (uniqueSharpPlan₁ (d := d) θ ε).real E = ε ^ θ / 4 := by
    rw [measureReal_def, uniqueSharpPlan₁_def, TauCeti.graphPlan_prod
        measurable_uniqueSharpMap₁.aemeasurable hE_src (measurableSet_singleton _),
      Set.inter_eq_left.mpr fun x hx ↦ by
        simp [uniqueSharpMap₁, e₀, hx.1, Real.sign_of_pos (by linarith [hx.2.1] : 0 < x 1)],
      uniqueSharpSource_zero_coord1 hd hθ hε measurableSet_Icc, Set.inter_eq_left.mpr
        (Set.Icc_subset_Icc (by norm_num) (by norm_num)), Real.volume_Icc,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]; ring
  have hdist : ∀ w₁ ∈ E, ∀ w₀ ∈ (uniqueSharpPlan₀ (d := d) θ ε).support,
      (1 / 2 : ℝ) ^ q ≤ ‖w₀.1 - w₁.1‖ ^ q + ‖w₀.2 - w₁.2‖ ^ q := fun w₁ hw₁ w₀ hw₀ ↦ by
    have hq0 : 0 ≤ q := zero_le_one.trans hq; have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have h2 : ∀ {s : ℝ}, 1 / 2 ≤ |s + 1 / 2| → w₀.2 = s • e₀ → (1 / 2 : ℝ) ^ q ≤
        ‖w₀.1 - w₁.1‖ ^ q + ‖w₀.2 - w₁.2‖ ^ q := fun {s} hs hweq ↦ by
      refine le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow (by norm_num) ?_ hq0)
      rwa [hweq, hw₁.2, show s • e₀ - -(1 / 2 : ℝ) • e₀ = (s + 1 / 2) • e₀ by module,
        norm_smul, he₀, Real.norm_eq_abs, mul_one]
    rcases hsupp₀_F₀ hw₀ with hw₀ | hw₀
    · rcases hw₀.2 with h | h | h; exacts [h2 (s := 1) (by norm_num) (by simpa using h),
        h2 (s := -1) (by norm_num) (by simpa using h), h2 (by norm_num) h]
    · have hw₀1 : w₀.1 1 ≤ 0 := hw₀.1
      have hw₁1 : (1 / 2 : ℝ) ≤ w₁.1 1 := hw₁.1.2.1
      have hcoord : w₁.1 1 - w₀.1 1 ≤ ‖w₀.1 - w₁.1‖ := (le_abs_self (w₁.1 1 - w₀.1 1)).trans
        (by simpa [abs_sub_comm, PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (w₀.1 - w₁.1) 1)
      exact le_add_of_le_of_nonneg
        (Real.rpow_le_rpow (by norm_num) (by linarith) hq0) (by positivity)
  have hplan := mul_measureReal_rpow_le_planW hq (planFin_cube hq hsupp₀ hsupp₁)
    (hE_src.prod (measurableSet_singleton _)) (by norm_num : (0 : ℝ) ≤ 1 / 2) hdist
  rw [hE_mass, show ε ^ θ / 4 = ε ^ θ * 4⁻¹ by ring, Real.mul_rpow (Real.rpow_nonneg hε0 _)
    (by norm_num), ← Real.rpow_mul hε0, mul_comm (ε ^ _), mul_one_div] at hplan
  have h4 : (1 / 4 : ℝ) ≤ (4⁻¹ : ℝ) ^ (1 / q) := by
    simpa [one_div] using Real.rpow_le_rpow_of_exponent_ge (x := (4⁻¹ : ℝ)) (by norm_num)
      (by norm_num) (div_le_one_of_le₀ hq (zero_le_one.trans hq))
  linarith [mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hε0 (θ / q))]
/-- Optimal-plan diameter lower bound under standard Lean axioms. -/
theorem optimalPlanDiam_uniqueSharp_ge {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {θ : ℝ} (hθ : 0 < θ) {q : ℝ} (hq : 1 ≤ q) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (8 : ℝ)⁻¹ * ε ^ (θ / q) ≤
      optimalPlanDiam q (uniqueSharpSource (d := d) θ ε) (uniqueSharpTarget (d := d) θ ε) :=
  (planW_uniqueSharpPlan₀_uniqueSharpPlan₁_ge hd hθ hq hε).trans (planW_le_optimalPlanDiam hq
    (isBounded_unitCube d) (isBounded_unitCube d) (isSupportedProbOn_uniqueSharpSource hθ ε)
    (isSupportedProbOn_uniqueSharpTarget hθ hε) (isQuadraticOptimalPlan_uniqueSharpPlan₀ hd hθ hε)
    (isQuadraticOptimalPlan_uniqueSharpPlan₁ hd hθ hε))
/-- Quantitative-uniqueness sharpness under standard Lean axioms. -/
theorem exists_sharpness_quantUnique {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ (M : ℝ) (ρ_tilde : Measure (EuclideanSpace ℝ (Fin d)))
      (ρ μ : ℝ → Measure (EuclideanSpace ℝ (Fin d))),
      0 < M ∧ IsSupportedProbOn (unitCube d) ρ_tilde ∧ IsUpperAhlforsMeasure M θ ρ_tilde ∧
      (∀ ε ∈ Set.Icc (0 : ℝ) 1,
        IsSupportedProbOn (unitCube d) (ρ ε) ∧ IsSupportedProbOn (unitCube d) (μ ε)) ∧
      (∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ (q : ℝ), 1 ≤ q →
        (8 : ℝ)⁻¹ * ε ^ (θ / q) ≤ optimalPlanDiam q (ρ ε) (μ ε)) ∧
      (∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ (r : ℝ≥0∞), 1 ≤ r →
        marginalW r (ρ ε) ρ_tilde ≤ if r = ⊤ then ε else ε ^ ((r.toReal + θ) / r.toReal)) := by
  let _ : NeZero d := ⟨by omega⟩
  refine ⟨unitBallVol (d - 1) / 2 ^ (d - 1), sharpRegMeasure d θ, uniqueSharpSource θ,
    uniqueSharpTarget θ, div_pos (unitBallVol_pos (d - 1)) (by positivity),
    isSupportedProbOn_sharpRegMeasure hθ, isUpperAhlforsMeasure_exact_sharpRegMeasure hθ hθ1,
    fun ε hε ↦ ⟨isSupportedProbOn_uniqueSharpSource hθ ε, isSupportedProbOn_uniqueSharpTarget hθ
      hε⟩, fun ε hε q hq ↦ optimalPlanDiam_uniqueSharp_ge hd hθ hq hε, fun ε hε r hr ↦ ?_⟩
  by_cases htop : r = ⊤; · subst htop; simpa using marginalW_top_uniqueSharpSource_le hθ hε
  · simp only [htop, ↓reduceIte]; exact marginalW_uniqueSharpSource_le hθ hε hr htop
/-- Triangle bound comparing `graphPlan (∇ |x_1|) ρ_tilde` with the competing plans under
standard Lean axioms. -/
theorem max_planW_graphPlan_sharpRegPotential_ge {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {θ : ℝ} (hθ : 0 < θ) {q : ℝ} (hq : 1 ≤ q) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (16 : ℝ)⁻¹ * ε ^ (θ / q) ≤
      max
        (planW q (TauCeti.graphPlan (∇ (sharpRegPotential d)) (sharpRegMeasure d θ))
          (uniqueSharpPlan₀ (d := d) θ ε))
        (planW q (TauCeti.graphPlan (∇ (sharpRegPotential d)) (sharpRegMeasure d θ))
          (uniqueSharpPlan₁ (d := d) θ ε)) := by
  let γ := TauCeti.graphPlan (∇ (sharpRegPotential d)) (sharpRegMeasure d θ)
  let e₀ : Euc d := EuclideanSpace.single (0 : Fin d) 1
  have hgrad_ne : ∀ x : Euc d, x 0 ≠ 0 → ∇ (sharpRegPotential d) x = Real.sign (x 0) • e₀ := by
    intro x hx0
    have hgrad : HasGradientAt (sharpRegPotential d) (Real.sign (x 0) • e₀) x := by
      refine (hasGradientAt_iff_hasFDerivAt.mpr
        ((InnerProductSpace.toDual ℝ (Euc d) (Real.sign (x 0) • e₀)).hasFDerivAt
          (x := x))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds x (abs_pos.mpr hx0)] with u hu
      have hdu : |u 0 - x 0| < |x 0| := (PiLp.norm_apply_le (u - x) 0).trans_lt
        (by simpa [Metric.mem_ball, dist_eq_norm] using hu)
      rcases lt_or_gt_of_ne hx0 with h | h
      · simp [sharpRegPotential_apply, Real.sign_of_neg h,
          abs_of_neg (by rw [abs_of_neg h] at hdu; linarith [(abs_lt.mp hdu).2] : u 0 < 0),
          PiLp.inner_apply, e₀]
      · simp [sharpRegPotential_apply, Real.sign_of_pos h,
          abs_of_pos (by rw [abs_of_pos h] at hdu; linarith [(abs_lt.mp hdu).1] : 0 < u 0),
          PiLp.inner_apply, e₀]
    exact hgrad.gradient
  have hne0 : ∀ᵐ x : Euc d ∂sharpRegMeasure d θ, x 0 ≠ 0 :=
    ae_iff.mpr (by simpa using sharpRegMeasure_coord_eq_zero (d := d) hθ.le 0)
  have hγ_supp : IsSupportedProbOn (unitCube d ×ˢ unitCube d) γ := by
    have hρ := isSupportedProbOn_sharpRegMeasure (d := d) hθ; have _ := hρ.isProbabilityMeasure
    refine hρ.prod_of_isCoupling (TauCeti.isCoupling_graphPlan
      ⟨(TauCeti.measurable_gradient _).aemeasurable, rfl⟩)
      (isSupportedProbOn_iff.mpr ⟨inferInstance, ?_⟩)
    rw [Measure.map_apply (TauCeti.measurable_gradient _) (isClosed_unitCube d).measurableSet.compl]
    change (sharpRegMeasure d θ) {x | ∇ (sharpRegPotential d) x ∉ unitCube d} = 0; rw [← ae_iff]
    filter_upwards [hne0] with x hx0; rw [hgrad_ne x hx0]; intro i
    rcases eq_or_ne i 0 with rfl | hi
    exacts [by rcases Real.sign_apply_eq (x 0) with h | h | h <;> simp [e₀, h], by simp [e₀, hi]]
  have _ := hγ_supp.isProbabilityMeasure
  have htri := planW_triangle hq (planFin_cube hq (isSupportedProbOn_uniqueSharpPlan₀ hd hθ hε)
    hγ_supp) (planFin_cube hq hγ_supp (isSupportedProbOn_uniqueSharpPlan₁ hd hθ hε))
  rw [planW_comm hq (uniqueSharpPlan₀ θ ε) γ] at htri
  linarith [planW_uniqueSharpPlan₀_uniqueSharpPlan₁_ge hd hθ hq hε,
    le_max_left (planW q γ (uniqueSharpPlan₀ θ ε)) (planW q γ (uniqueSharpPlan₁ θ ε)),
    le_max_right (planW q γ (uniqueSharpPlan₀ θ ε)) (planW q γ (uniqueSharpPlan₁ θ ε))]
private lemma not_exists_better_exponent_aux {d : ℕ} [NeZero d] {θ q α c₀ : ℝ}
    (hc₀ : 0 < c₀) (hθ : 0 < θ) (hq : 1 ≤ q) {r : ℝ≥0∞} (hr : 1 ≤ r) (hα : planExp q r θ < α) :
    ¬ ∃ C : ℝ, ∀ ε ∈ Set.Icc (0 : ℝ) 1, c₀ * ε ^ (θ / q) ≤
      C * marginalW r (uniqueSharpSource (d := d) θ ε) (sharpRegMeasure d θ) ^ α := by
  rintro ⟨C, hC⟩; have hq0 : 0 < q := zero_lt_one.trans_le hq
  let β : ℝ := if r = ⊤ then α else ((r.toReal + θ) / r.toReal) * α
  have hβ_gt : θ / q < β := by
    by_cases htop : r = ⊤; · simpa [β, htop, planExp_top] using hα
    · have hr0 : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr).ne' htop
      have hrt0 : 0 < r.toReal + θ := by positivity
      simp only [β, htop, ↓reduceIte]; rw [planExp_of_ne_top htop] at hα
      exact (show θ / q = ((r.toReal + θ) / r.toReal) * (r.toReal * θ / (q * (r.toReal + θ))) by
        field_simp [hr0.ne', hrt0.ne', hq0.ne']).trans_lt
        (mul_lt_mul_of_pos_left hα (by positivity))
  have hα0 : 0 < α := (planExp_pos hq0 hr hθ).trans hα
  let eps : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hC_nn : 0 ≤ C := by
    by_contra hneg; push Not at hneg
    have h1 := hC 1 (Set.right_mem_Icc.mpr zero_le_one)
    simp only [Real.one_rpow, mul_one] at h1
    linarith [h1, mul_nonpos_of_nonpos_of_nonneg hneg.le (Real.rpow_nonneg
      (marginalW_nonneg (d := d) r (uniqueSharpSource (d := d) θ 1) (sharpRegMeasure d θ)) α)]
  have hε_le : ∀ n : ℕ, c₀ ≤ C * eps n ^ (β - θ / q) := fun n ↦ by
    have he0 : 0 < eps n := by dsimp [eps]; positivity
    have hem : eps n ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨he0.le, div_le_one_of_le₀ (by linarith) (by positivity)⟩
    have hW_le : marginalW r (uniqueSharpSource (d := d) θ (eps n)) (sharpRegMeasure d θ) ^ α ≤
        eps n ^ β := by
      by_cases htop : r = ⊤
      · subst htop; simpa [β] using Real.rpow_le_rpow (marginalW_nonneg _ _ _)
          (marginalW_top_uniqueSharpSource_le (d := d) hθ hem) hα0.le
      · have h1 := Real.rpow_le_rpow (marginalW_nonneg _ _ _)
          (marginalW_uniqueSharpSource_le (d := d) hθ hem hr htop) hα0.le
        rw [← Real.rpow_mul he0.le] at h1; simpa [β, htop] using h1
    refine le_of_mul_le_mul_right ((hC (eps n) hem).trans ((mul_le_mul_of_nonneg_left hW_le
      hC_nn).trans_eq ?_)) (Real.rpow_pos_of_pos he0 _)
    rw [mul_assoc, ← Real.rpow_add he0, sub_add_cancel]
  have htend : Tendsto (fun n ↦ C * eps n ^ (β - θ / q)) atTop (𝓝 0) := by
    simpa [eps, Function.comp_def, Nat.cast_add, Nat.cast_ofNat, Real.zero_rpow
      (sub_pos.mpr hβ_gt).ne'] using ((Real.continuousAt_rpow_const 0 _
        (Or.inr (sub_pos.mpr hβ_gt).le)).tendsto.comp ((tendsto_const_div_atTop_nhds_zero_nat
          (1 : ℝ)).comp (tendsto_add_atTop_nat 2))).const_mul C
  linarith [ge_of_tendsto htend (Eventually.of_forall hε_le)]
/-- Exponent optimality for quantitative uniqueness under standard Lean axioms. -/
theorem not_exists_better_exponent_quantUnique {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {θ : ℝ} (hθ : 0 < θ) {q : ℝ} (hq : 1 ≤ q) {r : ℝ≥0∞} (hr : 1 ≤ r)
    {α : ℝ} (hα : planExp q r θ < α) :
    ¬ ∃ C : ℝ, ∀ ε ∈ Set.Icc (0 : ℝ) 1,
      optimalPlanDiam q (uniqueSharpSource (d := d) θ ε) (uniqueSharpTarget (d := d) θ ε) ≤
        C * marginalW r (uniqueSharpSource (d := d) θ ε) (sharpRegMeasure d θ) ^ α := fun ⟨C, hC⟩ ↦
  not_exists_better_exponent_aux (d := d) (by norm_num : (0 : ℝ) < 8⁻¹) hθ hq hr hα
    ⟨C, fun ε hε ↦ (optimalPlanDiam_uniqueSharp_ge hd hθ hq hε).trans (hC ε hε)⟩
/-- Exponent optimality for same-subgradient plan control under standard Lean axioms. -/
theorem not_exists_better_exponent_sameSubgrad {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {θ : ℝ} (hθ : 0 < θ) {q : ℝ} (hq : 1 ≤ q) {r : ℝ≥0∞} (hr : 1 ≤ r)
    {α : ℝ} (hα : planExp q r θ < α) :
    ¬ ∃ C : ℝ, ∀ γ₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      IsSupportedProbOn (unitCube d ×ˢ unitCube d) γ₁ →
      γ₁.support ⊆ {z | z.2 ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun u ↦ (sharpRegPotential d u : EReal)) z.1} →
      planW q (TauCeti.graphPlan (∇ (sharpRegPotential d)) (sharpRegMeasure d θ)) γ₁ ≤
        C * marginalW r (sharpRegMeasure d θ) γ₁.fst ^ α := by
  rintro ⟨C, hC⟩; refine not_exists_better_exponent_aux (d := d) (by norm_num : (0 : ℝ) < 16⁻¹) hθ
    hq hr hα ⟨C, fun ε hε ↦ ?_⟩
  have h0 := hC (uniqueSharpPlan₀ θ ε) (isSupportedProbOn_uniqueSharpPlan₀ hd hθ hε)
    (support_uniqueSharpPlan₀_subset_subdifferential θ ε)
  have h1 := hC (uniqueSharpPlan₁ θ ε) (isSupportedProbOn_uniqueSharpPlan₁ hd hθ hε)
    (support_uniqueSharpPlan₁_subset_subdifferential θ ε)
  rw [uniqueSharpPlan₀_def, TauCeti.fst_graphPlan measurable_uniqueSharpMap₀.aemeasurable,
    marginalW_comm] at h0
  rw [uniqueSharpPlan₁_def, TauCeti.fst_graphPlan measurable_uniqueSharpMap₁.aemeasurable,
    marginalW_comm] at h1
  exact (max_planW_graphPlan_sharpRegPotential_ge hd hθ hq hε).trans (max_le h0 h1)

end Papers.arxiv_2609_35574
