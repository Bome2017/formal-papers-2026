module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Berman, Tobias Blickhan, Benjamin
   Peherstorfer, "Stochastic Lifting for Generating Trajectories of Stochastic Physical
   Systems", arXiv:2605.29194 (v1), https://arxiv.org/abs/2605.29194. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2605_29194.Defs
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Analysis.InnerProductSpace.Kirszbraun
import PaperLib.Probability.FiltrationEnlargement.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Stochastic Lifting: One-to-Many Obstructions, MSE Collapse, Kirszbraun Extension, and Metrics

Formalization of Sections 2.2, 3.1, 3.3, 3.4, and Appendix D.5 of `arXiv:2605.29194v1`:

* **One-to-many obstructions (Section 2.2)**: impossibility of deterministic state-to-state
  interpolation on colliding states with distinct outcomes, inability of deterministic pushforwards
  of `δ_x` to match non-Dirac conditional transition laws, and Lipschitz-constant blowup `Δ / δ ≤ K`
  for nearby states with separated outcomes.
* **Population MSE collapse to conditional expectation (Sections 2.2 and 3.4)**: exact `L²`
  orthogonal decomposition of the population mean-squared error around `P[X_next | X_curr]`, both
  for unlabeled predictors `f(X_curr)` and for stochastically lifted predictors `F(X_curr, Ξ)` when
  `Ξ` is independent of `(X_curr, X_next)`, proving that population MSE minimizers collapse almost
  surely to `P[X_next | X_curr]` and ignore the stochastic label.
* **Almost-sure label uniqueness and zero empirical MSE (Sections 3.1 and 3.4)**: atomlessness of
  `stdGaussian (LabelSpace d)` (`d ≥ 1`) and `uniformSphereMeasure (LabelSpace d)` (`d ≥ 2`),
  almost-sure pairwise distinctness of i.i.d. labels and lifted training inputs even under identical
  physical states, and equivalence `empiricalMSELoss F xCurr xNext xi = 0 ↔ InterpolatesDataset`.
* **Minimal Lipschitz constant and Kirszbraun extension (Section 3.3)**: optimality of
  `discreteLipschitzConst` among global Lipschitz interpolants and existence of a range-preserving
  interpolant `F : LiftedSpace n d → StateSpace n` into `[0, 1]ⁿ` achieving `discreteLipschitzConst`
  (Federer 1996, Theorem 2.10.43).
* **Physics evaluation metrics (Appendix D.5)**: `(1 / √n)`-Lipschitz continuity of `integratedMass`
  and induced 2-Wasserstein / `WIM` contraction bounds, together with measurability and earliest
  threshold-crossing characterizations of `crossingTime`.

## Main declarations

* `Papers.arxiv_2605_29194.not_exists_deterministic_interpolator_of_collision`,
  `Papers.arxiv_2605_29194.dirac_map_ne_of_not_isDirac`,
  `Papers.arxiv_2605_29194.nextMarginal_dirac_ne_map_of_not_isDirac`,
  `Papers.arxiv_2605_29194.lipschitzConst_lower_bound_of_close_states`: one-to-many
  obstructions for deterministic state-space maps.
* `Papers.arxiv_2605_29194.populationMSE_unlabeled_decomp`,
  `Papers.arxiv_2605_29194.populationMSE_condExp_le_unlabeled`,
  `Papers.arxiv_2605_29194.condExp_lifted_ae_eq_condExp_state`,
  `Papers.arxiv_2605_29194.populationMSE_lifted_decomp`,
  `Papers.arxiv_2605_29194.populationMSE_lifted_eq_min_iff`: population MSE orthogonal
  decompositions and collapse to conditional expectation `P[X_next | X_curr]`.
* `Papers.arxiv_2605_29194.nullSingletonClass_stdGaussian_labelSpace`,
  `Papers.arxiv_2605_29194.nullSingletonClass_uniformSphereMeasure_labelSpace`,
  `Papers.arxiv_2605_29194.ae_pairwise_ne_lifted_of_iIndepFun`,
  `Papers.arxiv_2605_29194.ae_pairwise_ne_lifted_stdGaussian`,
  `Papers.arxiv_2605_29194.empiricalMSELoss_eq_zero_iff_interpolatesDataset`: almost-sure
  label uniqueness and zero empirical MSE equivalence.
* `Papers.arxiv_2605_29194.discreteLipschitzConst_le_of_lipschitzWith_interpolatesDataset`,
  `Papers.arxiv_2605_29194.exists_kirszbraun_interpolant`,
  `Papers.arxiv_2605_29194.exists_kirszbraun_interpolant_unitCube`,
  `Papers.arxiv_2605_29194.nonvacuity_kirszbraun_interpolant_collision`: minimal discrete
  Lipschitz constant optimality and Kirszbraun range-preserving extension into `[0, 1]ⁿ`.
* `Papers.arxiv_2605_29194.wasserstein2Dist_map_integratedMass_le`,
  `Papers.arxiv_2605_29194.wassersteinIntegratedMass_le`,
  `Papers.arxiv_2605_29194.measurable_crossingTime`: `WIM` contraction and `WCT`
  measurability.

## Source correspondence

* `main.tex` (`arXiv:2605.29194v1`):
  lines 144, 213–258, 289–299, 329–352, and 897–925.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_29194

open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace Pointwise

/-! ### Section 2.2: One-to-many obstructions for deterministic state-space maps -/

/-- If two transitions in a trajectory dataset share the same current state `xCurr i t = xCurr j s`
but realize distinct next states `xNext i t ≠ xNext j s`, no deterministic state-space map
`f : StateSpace n → StateSpace n` can simultaneously interpolate both transitions. -/
theorem not_exists_deterministic_interpolator_of_collision {M T n : ℕ}
    {xCurr xNext : Fin M → Fin T → StateSpace n} {i j : Fin M} {t s : Fin T}
    (hEq : xCurr i t = xCurr j s) (hNe : xNext i t ≠ xNext j s) :
    ¬ ∃ f : StateSpace n → StateSpace n,
      f (xCurr i t) = xNext i t ∧ f (xCurr j s) = xNext j s := by
  rintro ⟨f, hf₁, hf₂⟩
  exact hNe (hf₁.symm.trans ((congrArg f hEq).trans hf₂))

/-- Pushing forward a point mass `δ_x` through any deterministic map
`f : StateSpace n → StateSpace n` cannot reproduce a conditional transition law `μ` that does not
collapse to a single Dirac mass. -/
theorem dirac_map_ne_of_not_isDirac {n : ℕ} (x : StateSpace n) (μ : Measure (StateSpace n))
    (hμ : ∀ y : StateSpace n, μ ≠ Measure.dirac y) (f : StateSpace n → StateSpace n) :
    (Measure.dirac x).map f ≠ μ := by
  have hae : f =ᵐ[Measure.dirac x] fun _ : StateSpace n ↦ f x := by
    rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null (t := ({x} : Set (StateSpace n))ᶜ)
      (fun y hy ↦ Set.mem_compl_singleton_iff.mpr fun hxy ↦ hy (congrArg f hxy)) (by simp)
  intro hmap
  have hdirac : (Measure.dirac x).map f = Measure.dirac (f x) := by
    rw [Measure.map_congr hae, Measure.map_const, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, one_smul]
  exact hμ (f x) (hmap.symm.trans hdirac)

/-- Starting from a deterministic initial law `δ_x`, a non-degenerate Markov kernel `κ` produces a
next-step marginal `nextMarginal (Measure.dirac x) κ` that no deterministic transition map `f` can
match via pushforward. -/
theorem nextMarginal_dirac_ne_map_of_not_isDirac {n : ℕ} (x : StateSpace n)
    (κ : Kernel (StateSpace n) (StateSpace n))
    (hκ : ∀ y : StateSpace n, κ x ≠ Measure.dirac y) (f : StateSpace n → StateSpace n) :
    nextMarginal (Measure.dirac x) κ ≠ (Measure.dirac x).map f := by
  rw [nextMarginal_def, Measure.dirac_bind (Kernel.measurable κ)]
  exact (dirac_map_ne_of_not_isDirac x (κ x) hκ f).symm

/-- If two nearby states `0 < ‖x₁ - x₂‖ ≤ δ` are mapped by a `K`-Lipschitz function `f` to targets
separated by `Δ ≤ ‖y₁ - y₂‖`, then `Δ / δ ≤ K`, quantifying Lipschitz blowup as `δ → 0⁺`. -/
theorem lipschitzConst_lower_bound_of_close_states {n : ℕ} {f : StateSpace n → StateSpace n}
    {x₁ x₂ y₁ y₂ : StateSpace n} {δ Δ : ℝ} {K : ℝ≥0}
    (hf₁ : f x₁ = y₁) (hf₂ : f x₂ = y₂) (hpos : 0 < ‖x₁ - x₂‖) (hδ : ‖x₁ - x₂‖ ≤ δ)
    (hΔ : Δ ≤ ‖y₁ - y₂‖) (hLip : LipschitzWith K f) :
    Δ / δ ≤ (K : ℝ) := by
  have hδ_pos : 0 < δ := lt_of_lt_of_le hpos hδ
  rw [div_le_iff₀ hδ_pos]
  have hdist := hLip.dist_le_mul x₁ x₂
  rw [hf₁, hf₂, dist_eq_norm, dist_eq_norm] at hdist
  exact hΔ.trans (hdist.trans (mul_le_mul_of_nonneg_left hδ K.coe_nonneg))

/-! ### Sections 2.2 & 3.4: Population MSE orthogonal decomposition and collapse -/

private theorem l2_norm_sq_eq_integral {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    {n : ℕ} (u : Lp (StateSpace n) 2 P) :
    ‖u‖ ^ 2 = ∫ ω, ‖u ω‖ ^ 2 ∂P := by
  have hinner : ‖u‖ ^ 2 = ⟪u, u⟫_ℝ := (real_inner_self_eq_norm_sq u).symm
  rw [hinner, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact real_inner_self_eq_norm_sq (u ω)

/-- General `L²` Pythagorean decomposition around conditional expectation `P[Y | m]` for any
`m`-measurable square-integrable predictor `Z`. -/
private theorem mse_condExp_orthogonal_decomp {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) (P : Measure Ω) [IsFiniteMeasure P] {n : ℕ}
    {Y Z : Ω → StateSpace n} (hY : MemLp Y 2 P) (hZ_meas : AEStronglyMeasurable[m] Z P)
    (hZ : MemLp Z 2 P) :
    ∫ ω, ‖Z ω - Y ω‖ ^ 2 ∂P =
      ∫ ω, ‖P[Y | m] ω - Y ω‖ ^ 2 ∂P + ∫ ω, ‖Z ω - P[Y | m] ω‖ ^ 2 ∂P := by
  let yLp : Lp (StateSpace n) 2 P := hY.toLp Y
  let zLp : Lp (StateSpace n) 2 P := hZ.toLp Z
  let eLp : Lp (StateSpace n) 2 P := (condExpL2 (StateSpace n) ℝ hm yLp : Lp (StateSpace n) 2 P)
  have he_ae : (eLp : Ω → StateSpace n) =ᵐ[P] P[Y | m] := hY.condExpL2_ae_eq_condExp hm
  have hz_meas_lp : AEStronglyMeasurable[m] (zLp : Ω → StateSpace n) P :=
    hZ_meas.congr hZ.coeFn_toLp.symm
  have hdiff_meas : AEStronglyMeasurable[m] ((zLp - eLp : Lp (StateSpace n) 2 P) : Ω → _) P :=
    (hz_meas_lp.sub (aestronglyMeasurable_condExpL2 hm yLp)).congr (Lp.coeFn_sub zLp eLp).symm
  have horth : ⟪zLp - eLp, eLp - yLp⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_sub_left, sub_eq_zero]
    exact inner_condExpL2_eq_inner_fun hm yLp (zLp - eLp) hdiff_meas
  have hdecomp : zLp - yLp = (zLp - eLp) + (eLp - yLp) := by abel
  have hpyth : ‖zLp - yLp‖ ^ 2 = ‖eLp - yLp‖ ^ 2 + ‖zLp - eLp‖ ^ 2 := by
    rw [hdecomp, @norm_add_sq_real (Lp (StateSpace n) 2 P), horth, mul_zero, add_zero, add_comm]
  have hLHS : ‖zLp - yLp‖ ^ 2 = ∫ ω, ‖Z ω - Y ω‖ ^ 2 ∂P := by
    rw [l2_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub zLp yLp, hZ.coeFn_toLp, hY.coeFn_toLp] with ω hsub hz hy
    rw [hsub, Pi.sub_apply, hz, hy]
  have hRHS₁ : ‖eLp - yLp‖ ^ 2 = ∫ ω, ‖P[Y | m] ω - Y ω‖ ^ 2 ∂P := by
    rw [l2_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub eLp yLp, he_ae, hY.coeFn_toLp] with ω hsub he hy
    rw [hsub, Pi.sub_apply, he, hy]
  have hRHS₂ : ‖zLp - eLp‖ ^ 2 = ∫ ω, ‖Z ω - P[Y | m] ω‖ ^ 2 ∂P := by
    rw [l2_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub zLp eLp, hZ.coeFn_toLp, he_ae] with ω hsub hz he
    rw [hsub, Pi.sub_apply, hz, he]
  linarith

private theorem mse_condExp_eq_iff_ae_eq {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) (P : Measure Ω) [IsFiniteMeasure P] {n : ℕ}
    {Y Z : Ω → StateSpace n} (hY : MemLp Y 2 P) (hZ_meas : AEStronglyMeasurable[m] Z P)
    (hZ : MemLp Z 2 P) :
    ∫ ω, ‖Z ω - Y ω‖ ^ 2 ∂P = ∫ ω, ‖P[Y | m] ω - Y ω‖ ^ 2 ∂P ↔ Z =ᵐ[P] P[Y | m] := by
  rw [mse_condExp_orthogonal_decomp hm P hY hZ_meas hZ, add_eq_left]
  let zLp : Lp (StateSpace n) 2 P := hZ.toLp Z
  let eLp : Lp (StateSpace n) 2 P :=
    (condExpL2 (StateSpace n) ℝ hm (hY.toLp Y) : Lp (StateSpace n) 2 P)
  have he_ae : (eLp : Ω → StateSpace n) =ᵐ[P] P[Y | m] := hY.condExpL2_ae_eq_condExp hm
  have hRHS₂ : ∫ ω, ‖Z ω - P[Y | m] ω‖ ^ 2 ∂P = ‖zLp - eLp‖ ^ 2 := by
    rw [l2_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub zLp eLp, hZ.coeFn_toLp, he_ae] with ω hsub hz he
    rw [hsub, Pi.sub_apply, hz, he]
  rw [hRHS₂, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, Lp.ext_iff]
  exact ⟨fun h ↦ hZ.coeFn_toLp.symm.trans (h.trans he_ae),
    fun h ↦ hZ.coeFn_toLp.trans (h.trans he_ae.symm)⟩

/-- Unlabeled population MSE orthogonal decomposition: for any measurable deterministic predictor
`f : StateSpace n → StateSpace n` with `f ∘ X_curr ∈ L²(P)`, the population mean-squared error
decomposes into the irreducible conditional variance around `P[X_next | σ(X_curr)]` plus the
squared `L²` discrepancy `∫ ‖f(X_curr) - P[X_next | σ(X_curr)]‖²`. -/
theorem populationMSE_unlabeled_decomp {Ω : Type*} {m₀ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} {X_curr X_next : Ω → StateSpace n}
    (hX_curr : Measurable X_curr) (hX_next : MemLp X_next 2 P)
    {f : StateSpace n → StateSpace n} (hf : Measurable f)
    (hfLp : MemLp (fun ω ↦ f (X_curr ω)) 2 P) :
    ∫ ω, ‖f (X_curr ω) - X_next ω‖ ^ 2 ∂P =
      ∫ ω, ‖P[X_next | MeasurableSpace.comap X_curr inferInstance] ω - X_next ω‖ ^ 2 ∂P +
        ∫ ω, ‖f (X_curr ω) -
          P[X_next | MeasurableSpace.comap X_curr inferInstance] ω‖ ^ 2 ∂P := by
  have hf_meas : StronglyMeasurable[MeasurableSpace.comap X_curr inferInstance]
      (fun ω ↦ f (X_curr ω)) :=
    hf.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  exact mse_condExp_orthogonal_decomp hX_curr.comap_le P hX_next hf_meas.aestronglyMeasurable hfLp

/-- Conditional expectation `P[X_next | σ(X_curr)]` minimizes the unlabeled population MSE over all
square-integrable state predictors `f(X_curr)`. -/
theorem populationMSE_condExp_le_unlabeled {Ω : Type*} {m₀ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} {X_curr X_next : Ω → StateSpace n}
    (hX_curr : Measurable X_curr) (hX_next : MemLp X_next 2 P)
    {f : StateSpace n → StateSpace n} (hf : Measurable f)
    (hfLp : MemLp (fun ω ↦ f (X_curr ω)) 2 P) :
    ∫ ω, ‖P[X_next | MeasurableSpace.comap X_curr inferInstance] ω - X_next ω‖ ^ 2 ∂P ≤
      ∫ ω, ‖f (X_curr ω) - X_next ω‖ ^ 2 ∂P := by
  rw [populationMSE_unlabeled_decomp P hX_curr hX_next hf hfLp]
  have hnonneg : 0 ≤ ∫ ω,
      ‖f (X_curr ω) - P[X_next | MeasurableSpace.comap X_curr inferInstance] ω‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- An unlabeled predictor `f(X_curr)` achieves the minimum population MSE if and only if it equals
the conditional expectation `P[X_next | σ(X_curr)]` `P`-almost everywhere. -/
theorem populationMSE_unlabeled_eq_min_iff {Ω : Type*} {m₀ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} {X_curr X_next : Ω → StateSpace n}
    (hX_curr : Measurable X_curr) (hX_next : MemLp X_next 2 P)
    {f : StateSpace n → StateSpace n} (hf : Measurable f)
    (hfLp : MemLp (fun ω ↦ f (X_curr ω)) 2 P) :
    ∫ ω, ‖f (X_curr ω) - X_next ω‖ ^ 2 ∂P =
      ∫ ω, ‖P[X_next | MeasurableSpace.comap X_curr inferInstance] ω - X_next ω‖ ^ 2 ∂P ↔
        (fun ω ↦ f (X_curr ω)) =ᵐ[P]
          P[X_next | MeasurableSpace.comap X_curr inferInstance] := by
  have hf_meas : StronglyMeasurable[MeasurableSpace.comap X_curr inferInstance]
      (fun ω ↦ f (X_curr ω)) :=
    hf.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  exact mse_condExp_eq_iff_ae_eq hX_curr.comap_le P hX_next hf_meas.aestronglyMeasurable hfLp

private theorem comap_mkLifted_eq_sup {Ω : Type*} {n d : ℕ}
    (X_curr : Ω → StateSpace n) (Ξ : Ω → LabelSpace d) :
    MeasurableSpace.comap (fun ω ↦ mkLifted (X_curr ω) (Ξ ω)) inferInstance =
      MeasurableSpace.comap X_curr inferInstance ⊔
        MeasurableSpace.comap Ξ inferInstance := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · exact (measurable_uncurry_mkLifted.comp
      (((Measurable.of_comap_le le_rfl).mono le_sup_left le_rfl).prodMk
        ((Measurable.of_comap_le le_rfl).mono le_sup_right le_rfl))).comap_le
  · have h : X_curr = fstLifted ∘ fun ω ↦ mkLifted (X_curr ω) (Ξ ω) :=
      funext fun ω ↦ (fstLifted_mkLifted (X_curr ω) (Ξ ω)).symm
    conv_lhs => rw [h]
    exact (measurable_fstLifted.comp
      (Measurable.of_comap_le (f := fun ω ↦ mkLifted (X_curr ω) (Ξ ω)) le_rfl)).comap_le
  · have h : Ξ = sndLifted ∘ fun ω ↦ mkLifted (X_curr ω) (Ξ ω) :=
      funext fun ω ↦ (sndLifted_mkLifted (X_curr ω) (Ξ ω)).symm
    conv_lhs => rw [h]
    exact (measurable_sndLifted.comp
      (Measurable.of_comap_le (f := fun ω ↦ mkLifted (X_curr ω) (Ξ ω)) le_rfl)).comap_le

/-- Conditional expectation invariance under independent stochastic lifting: when the auxiliary
label `Ξ` is independent of the transition pair `(X_curr, X_next)`, conditioning `X_next` on the
lifted pair `(X_curr, Ξ)` agrees `P`-almost surely with conditioning on `X_curr` alone. -/
theorem condExp_lifted_ae_eq_condExp_state {Ω : Type*} {m₀ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {n d : ℕ} {X_curr X_next : Ω → StateSpace n}
    {Ξ : Ω → LabelSpace d} (hX_curr : Measurable X_curr) (hX_next_meas : Measurable X_next)
    (hΞ : Measurable Ξ) (hX_next_int : Integrable X_next P)
    (hIndep : IndepFun (fun ω ↦ (X_curr ω, X_next ω)) Ξ P) :
    P[X_next | MeasurableSpace.comap (fun ω ↦ mkLifted (X_curr ω) (Ξ ω)) inferInstance] =ᵐ[P]
      P[X_next | MeasurableSpace.comap X_curr inferInstance] := by
  rw [comap_mkLifted_eq_sup]
  let m₁ := MeasurableSpace.comap X_curr inferInstance
  let m₂ := MeasurableSpace.comap (fun ω ↦ (X_curr ω, X_next ω)) inferInstance
  let m₃ := MeasurableSpace.comap Ξ inferInstance
  have h₁₂ : m₁ ≤ m₂ :=
    (measurable_fst.comp
      (Measurable.of_comap_le (f := fun ω ↦ (X_curr ω, X_next ω)) le_rfl)).comap_le
  have h₂ : m₂ ≤ m₀ := (hX_curr.prodMk hX_next_meas).comap_le
  have h₃ : m₃ ≤ m₀ := hΞ.comap_le
  have hf_m₂ : StronglyMeasurable[m₂] X_next :=
    (measurable_snd.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  exact MeasureTheory.condExp_sup_eq_of_indep hIndep h₁₂ h₂ h₃ hf_m₂ hX_next_int

/-- Lifted population MSE collapse: even when training on stochastically labeled transitions
`(X_curr, X_next, Ξ)` with `Ξ` independent of `(X_curr, X_next)`, the population MSE of any
lifted map `F(X_curr, Ξ) ∈ L²(P)` decomposes around `P[X_next | σ(X_curr)]`. -/
theorem populationMSE_lifted_decomp {Ω : Type*} {m₀ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {n d : ℕ} {X_curr X_next : Ω → StateSpace n}
    {Ξ : Ω → LabelSpace d} (hX_curr : Measurable X_curr) (hX_next_meas : Measurable X_next)
    (hΞ : Measurable Ξ) (hX_next : MemLp X_next 2 P)
    (hIndep : IndepFun (fun ω ↦ (X_curr ω, X_next ω)) Ξ P)
    {F : LiftedSpace n d → StateSpace n} (hF : Measurable F)
    (hFLp : MemLp (fun ω ↦ F (mkLifted (X_curr ω) (Ξ ω))) 2 P) :
    ∫ ω, ‖F (mkLifted (X_curr ω) (Ξ ω)) - X_next ω‖ ^ 2 ∂P =
      ∫ ω, ‖P[X_next | MeasurableSpace.comap X_curr inferInstance] ω - X_next ω‖ ^ 2 ∂P +
        ∫ ω, ‖F (mkLifted (X_curr ω) (Ξ ω)) -
          P[X_next | MeasurableSpace.comap X_curr inferInstance] ω‖ ^ 2 ∂P := by
  let mLift := MeasurableSpace.comap (fun ω ↦ mkLifted (X_curr ω) (Ξ ω)) inferInstance
  let mX := MeasurableSpace.comap X_curr inferInstance
  have hmLift : mLift ≤ m₀ :=
    (measurable_uncurry_mkLifted.comp (hX_curr.prodMk hΞ)).comap_le
  have hF_meas : StronglyMeasurable[mLift] (fun ω ↦ F (mkLifted (X_curr ω) (Ξ ω))) :=
    hF.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  have hdecomp := mse_condExp_orthogonal_decomp hmLift P hX_next hF_meas.aestronglyMeasurable hFLp
  have hcond := condExp_lifted_ae_eq_condExp_state P hX_curr hX_next_meas hΞ
    (hX_next.integrable one_le_two) hIndep
  have hterm₁ : ∫ ω, ‖P[X_next | mLift] ω - X_next ω‖ ^ 2 ∂P =
      ∫ ω, ‖P[X_next | mX] ω - X_next ω‖ ^ 2 ∂P := by
    refine integral_congr_ae (hcond.mono fun ω hω ↦ ?_)
    dsimp only [mLift, mX]
    rw [hω]
  have hterm₂ : ∫ ω, ‖F (mkLifted (X_curr ω) (Ξ ω)) - P[X_next | mLift] ω‖ ^ 2 ∂P =
      ∫ ω, ‖F (mkLifted (X_curr ω) (Ξ ω)) - P[X_next | mX] ω‖ ^ 2 ∂P := by
    refine integral_congr_ae (hcond.mono fun ω hω ↦ ?_)
    dsimp only [mLift, mX]
    rw [hω]
  rw [hdecomp, hterm₁, hterm₂]

/-- Population MSE minimizer ignores independent stochastic labels: a square-integrable lifted map
`F(X_curr, Ξ)` attains the minimum population MSE if and only if
`F(X_curr, Ξ) =ᵐ[P] P[X_next | σ(X_curr)]`, collapsing to the conditional mean. -/
theorem populationMSE_lifted_eq_min_iff {Ω : Type*} {m₀ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {n d : ℕ} {X_curr X_next : Ω → StateSpace n}
    {Ξ : Ω → LabelSpace d} (hX_curr : Measurable X_curr) (hX_next_meas : Measurable X_next)
    (hΞ : Measurable Ξ) (hX_next : MemLp X_next 2 P)
    (hIndep : IndepFun (fun ω ↦ (X_curr ω, X_next ω)) Ξ P)
    {F : LiftedSpace n d → StateSpace n} (hF : Measurable F)
    (hFLp : MemLp (fun ω ↦ F (mkLifted (X_curr ω) (Ξ ω))) 2 P) :
    ∫ ω, ‖F (mkLifted (X_curr ω) (Ξ ω)) - X_next ω‖ ^ 2 ∂P =
      ∫ ω, ‖P[X_next | MeasurableSpace.comap X_curr inferInstance] ω - X_next ω‖ ^ 2 ∂P ↔
        (fun ω ↦ F (mkLifted (X_curr ω) (Ξ ω))) =ᵐ[P]
          P[X_next | MeasurableSpace.comap X_curr inferInstance] := by
  let mLift := MeasurableSpace.comap (fun ω ↦ mkLifted (X_curr ω) (Ξ ω)) inferInstance
  have hmLift : mLift ≤ m₀ :=
    (measurable_uncurry_mkLifted.comp (hX_curr.prodMk hΞ)).comap_le
  have hF_meas : StronglyMeasurable[mLift] (fun ω ↦ F (mkLifted (X_curr ω) (Ξ ω))) :=
    hF.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  have hcond := condExp_lifted_ae_eq_condExp_state P hX_curr hX_next_meas hΞ
    (hX_next.integrable one_le_two) hIndep
  have hterm₁ : ∫ ω, ‖P[X_next | mLift] ω - X_next ω‖ ^ 2 ∂P =
      ∫ ω, ‖P[X_next | MeasurableSpace.comap X_curr inferInstance] ω - X_next ω‖ ^ 2 ∂P := by
    refine integral_congr_ae (hcond.mono fun ω hω ↦ ?_)
    dsimp only [mLift]
    rw [hω]
  rw [← hterm₁, mse_condExp_eq_iff_ae_eq hmLift P hX_next hF_meas.aestronglyMeasurable hFLp]
  exact ⟨fun h ↦ h.trans hcond, fun h ↦ h.trans hcond.symm⟩

/-! ### Sections 3.1 & 3.4: Atomless label laws, almost-sure uniqueness, and zero empirical MSE -/

/-- The standard normal distribution `𝓝(0, I_d)` on `LabelSpace d` (`d ≥ 1`) has no atoms. -/
theorem nullSingletonClass_stdGaussian_labelSpace {d : ℕ} [NeZero d] :
    NullSingletonClass (ProbabilityTheory.stdGaussian (LabelSpace d)) := by
  refine ProbabilityTheory.IsGaussian.nullSingletonClass fun y hy ↦ ?_
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  let e : LabelSpace d := EuclideanSpace.single i₀ 1
  let L : StrongDual ℝ (LabelSpace d) := innerSL ℝ e
  have hvar₁ : Var[L; ProbabilityTheory.stdGaussian (LabelSpace d)] = ‖L‖ ^ 2 :=
    ProbabilityTheory.variance_dual_stdGaussian L
  have hnorm : ‖L‖ = 1 := by
    rw [innerSL_apply_norm]
    simp [e]
  rw [hnorm, one_pow] at hvar₁
  have hvar₂ : Var[L; Measure.dirac y] = 0 := ProbabilityTheory.variance_dirac y
  rw [hy] at hvar₁
  exact one_ne_zero (hvar₁.symm.trans hvar₂)

/-- For `d ≥ 2`, the uniform probability measure on the unit sphere `𝕊^{d-1} ⊆ LabelSpace d` has no
atoms. -/
theorem nullSingletonClass_uniformSphereMeasure_labelSpace {d : ℕ} (hd : 2 ≤ d) :
    NullSingletonClass (TauCeti.Probability.uniformSphereMeasure (LabelSpace d)) := by
  refine ⟨fun u ↦ ?_⟩
  rw [TauCeti.Probability.uniformSphereMeasure_def, smul_apply, smul_eq_mul,
    Measure.toSphere_apply' _ (measurableSet_singleton u)]
  let W : Submodule ℝ (LabelSpace d) := Submodule.span ℝ {(u : LabelSpace d)}
  have hu_ne : (u : LabelSpace d) ≠ 0 := ne_zero_of_mem_unit_sphere u
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    have hfin₁ : Module.finrank ℝ W = 1 := finrank_span_singleton hu_ne
    have hfin₂ : Module.finrank ℝ W = d := by
      rw [htop, finrank_top, finrank_euclideanSpace_fin]
    omega
  have hsub : Set.Ioo (0 : ℝ) 1 • ((↑) '' ({u} : Set (Metric.sphere (0 : LabelSpace d) 1))) ⊆
      (W : Set (LabelSpace d)) := by
    intro z hz
    rw [Set.mem_smul] at hz
    rcases hz with ⟨r, _, w, hw, rfl⟩
    rw [Set.mem_image] at hw
    rcases hw with ⟨v, hv, rfl⟩
    rw [Set.mem_singleton_iff] at hv
    subst hv
    exact W.smul_mem r (Submodule.subset_span (Set.mem_singleton _))
  have hvol : (volume : Measure (LabelSpace d))
      (Set.Ioo (0 : ℝ) 1 • ((↑) '' ({u} : Set (Metric.sphere (0 : LabelSpace d) 1)))) = 0 :=
    measure_mono_null hsub (Measure.addHaar_submodule volume W hW_ne_top)
  rw [hvol, mul_zero, mul_zero]

private theorem ae_ne_of_indepFun_hasLaw {Ω β : Type*} {m₀ : MeasurableSpace Ω}
    [TopologicalSpace β] [T2Space β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure β}
    [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {X Y : Ω → β} (hIndep : IndepFun X Y P) (hX : HasLaw X μ P) (hY : HasLaw Y ν P) :
    ∀ᵐ ω ∂P, X ω ≠ Y ω := by
  have hdiag : MeasurableSet {p : β × β | p.1 = p.2} := isClosed_diagonal.measurableSet
  have hpair_meas : AEMeasurable (fun ω ↦ (X ω, Y ω)) P :=
    hX.aemeasurable.prodMk hY.aemeasurable
  have hmap : P.map (fun ω ↦ (X ω, Y ω)) = μ.prod ν := by
    rw [hIndep.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hX.map_eq, hY.map_eq]
  have hset : {ω : Ω | ¬ X ω ≠ Y ω} = (fun ω ↦ (X ω, Y ω)) ⁻¹' {p : β × β | p.1 = p.2} := by
    ext ω
    simp
  rw [ae_iff, hset, ← Measure.map_apply_of_aemeasurable hpair_meas hdiag, hmap,
    Measure.prod_apply hdiag]
  have hslice : ∀ x : β, ν (Prod.mk x ⁻¹' {p : β × β | p.1 = p.2}) = 0 := by
    intro x
    have heq : Prod.mk x ⁻¹' {p : β × β | p.1 = p.2} = ({x} : Set β) := by
      ext y
      simp [eq_comm]
    rw [heq, measure_singleton]
  simp only [hslice, lintegral_zero]

/-- Almost-sure label uniqueness: if `xi : Fin M → Fin T → Ω → LabelSpace d` are mutually
independent random labels drawn from any atomless probability law `ν` on `LabelSpace d`, then
all `M × T` labels are pairwise distinct almost surely. -/
theorem ae_pairwise_ne_labels_of_iIndepFun {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {M T d : ℕ} {ν : Measure (LabelSpace d)}
    [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {xi : Fin M → Fin T → Ω → LabelSpace d}
    (hIndep : iIndepFun (fun u : Fin M × Fin T ↦ xi u.1 u.2) P)
    (hLaw : ∀ (i : Fin M) (t : Fin T), HasLaw (xi i t) ν P) :
    ∀ᵐ ω ∂P, Pairwise fun u v : Fin M × Fin T ↦ xi u.1 u.2 ω ≠ xi v.1 v.2 ω := by
  simp only [Pairwise, ae_all_iff]
  intro u v huv
  exact ae_ne_of_indepFun_hasLaw (hIndep.indepFun huv) (hLaw u.1 u.2) (hLaw v.1 v.2)

/-- Stochastic lifting resolves state collisions almost surely: for any physical states
`xCurr : Fin M → Fin T → StateSpace n` (even if all `xCurr i t` coincide), independent atomless
labels make all lifted inputs `(xCurr i t, xi i t ω)` pairwise distinct `P`-almost surely. -/
theorem ae_pairwise_ne_lifted_of_iIndepFun {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {M T n d : ℕ} (xCurr : Fin M → Fin T → StateSpace n)
    {ν : Measure (LabelSpace d)} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {xi : Fin M → Fin T → Ω → LabelSpace d}
    (hIndep : iIndepFun (fun u : Fin M × Fin T ↦ xi u.1 u.2) P)
    (hLaw : ∀ (i : Fin M) (t : Fin T), HasLaw (xi i t) ν P) :
    ∀ᵐ ω ∂P, Pairwise fun u v : Fin M × Fin T ↦
      mkLifted (xCurr u.1 u.2) (xi u.1 u.2 ω) ≠ mkLifted (xCurr v.1 v.2) (xi v.1 v.2 ω) := by
  filter_upwards [ae_pairwise_ne_labels_of_iIndepFun hIndep hLaw] with ω hω u v huv hEq
  exact hω huv (by simpa using congrArg sndLifted hEq)

/-- Specialization of almost-sure lifted-point uniqueness to standard Gaussian labels
`ξ_t^i ~ 𝓝(0, I_d)` (`d ≥ 1`). -/
theorem ae_pairwise_ne_lifted_stdGaussian {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {M T n d : ℕ} [NeZero d] (xCurr : Fin M → Fin T → StateSpace n)
    {xi : Fin M → Fin T → Ω → LabelSpace d}
    (hIndep : iIndepFun (fun u : Fin M × Fin T ↦ xi u.1 u.2) P)
    (hLaw : ∀ (i : Fin M) (t : Fin T),
      HasLaw (xi i t) (ProbabilityTheory.stdGaussian (LabelSpace d)) P) :
    ∀ᵐ ω ∂P, Pairwise fun u v : Fin M × Fin T ↦
      mkLifted (xCurr u.1 u.2) (xi u.1 u.2 ω) ≠ mkLifted (xCurr v.1 v.2) (xi v.1 v.2 ω) := by
  have := nullSingletonClass_stdGaussian_labelSpace (d := d)
  exact ae_pairwise_ne_lifted_of_iIndepFun xCurr hIndep hLaw

/-- Empirical MSE regression loss `L(F, D_ξ)` is always nonnegative. -/
theorem empiricalMSELoss_nonneg {M T n d : ℕ} (F : LiftedSpace n d → StateSpace n)
    (xCurr xNext : Fin M → Fin T → StateSpace n) (xi : Fin M → Fin T → LabelSpace d) :
    0 ≤ empiricalMSELoss F xCurr xNext xi := by
  rw [empiricalMSELoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Zero empirical MSE iff exact dataset interpolation: for a nonempty `M × T` dataset (`0 < M`,
`0 < T`), the empirical MSE loss `L(F, D_ξ)` vanishes if and only if `F` interpolates every
labeled transition `F(x_t^i, ξ_t^i) = x_{t+1}^i`. -/
theorem empiricalMSELoss_eq_zero_iff_interpolatesDataset {M T n d : ℕ} (hM : 0 < M) (hT : 0 < T)
    (F : LiftedSpace n d → StateSpace n) (xCurr xNext : Fin M → Fin T → StateSpace n)
    (xi : Fin M → Fin T → LabelSpace d) :
    empiricalMSELoss F xCurr xNext xi = 0 ↔ InterpolatesDataset F xCurr xNext xi := by
  have hMT_pos : (0 : ℝ) < ((M * T : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hM hT)
  rw [empiricalMSELoss_def, mul_eq_zero, or_iff_right (inv_ne_zero hMT_pos.ne'),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    interpolatesDataset_iff]
  refine ⟨fun h i t ↦ ?_, fun h i _ ↦ ?_⟩
  · have hit := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (h i (Finset.mem_univ i)) t (Finset.mem_univ t)
    rwa [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hit
  · refine Finset.sum_eq_zero fun t _ ↦ ?_
    simp [h i t]

/-! ### Section 3.3: Minimal Lipschitz constant and Kirszbraun range-preserving extension -/

/-- Every global `K`-Lipschitz map `F : LiftedSpace n d → StateSpace n` that interpolates the
labeled dataset `D_ξ` has Lipschitz constant at least `discreteLipschitzConst xCurr xNext xi`. -/
theorem discreteLipschitzConst_le_of_lipschitzWith_interpolatesDataset {M T n d : ℕ} {K : ℝ≥0}
    {F : LiftedSpace n d → StateSpace n} {xCurr xNext : Fin M → Fin T → StateSpace n}
    {xi : Fin M → Fin T → LabelSpace d} (hInt : InterpolatesDataset F xCurr xNext xi)
    (hLip : LipschitzWith K F) :
    discreteLipschitzConst xCurr xNext xi ≤ (K : ℝ) := by
  rw [discreteLipschitzConst_le_iff K.coe_nonneg]
  intro u v _
  rw [datasetPairQuotient_def, ← norm_mkLifted_sub]
  set den := ‖mkLifted (xCurr u.1 u.2) (xi u.1 u.2) - mkLifted (xCurr v.1 v.2) (xi v.1 v.2)‖
  by_cases hden : den = 0
  · rw [hden, div_zero]
    exact K.coe_nonneg
  · have hden_pos : 0 < den := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hden)
    rw [div_le_iff₀ hden_pos]
    have hdist := hLip.dist_le_mul
      (mkLifted (xCurr u.1 u.2) (xi u.1 u.2)) (mkLifted (xCurr v.1 v.2) (xi v.1 v.2))
    rw [(interpolatesDataset_iff.mp hInt) u.1 u.2, (interpolatesDataset_iff.mp hInt) v.1 v.2,
      dist_eq_norm, dist_eq_norm] at hdist
    exact hdist

private noncomputable def finiteDatasetMap {M T n d : ℕ}
    (xCurr xNext : Fin M → Fin T → StateSpace n) (xi : Fin M → Fin T → LabelSpace d)
    (z : LiftedSpace n d) : StateSpace n := by
  classical
  exact if h : ∃ u : Fin M × Fin T, mkLifted (xCurr u.1 u.2) (xi u.1 u.2) = z
    then xNext h.choose.1 h.choose.2
    else 0

private theorem finiteDatasetMap_apply_of_pairwise_ne {M T n d : ℕ}
    {xCurr xNext : Fin M → Fin T → StateSpace n} {xi : Fin M → Fin T → LabelSpace d}
    (hDistinct : Pairwise fun u v : Fin M × Fin T ↦
      mkLifted (xCurr u.1 u.2) (xi u.1 u.2) ≠ mkLifted (xCurr v.1 v.2) (xi v.1 v.2))
    (u : Fin M × Fin T) :
    finiteDatasetMap xCurr xNext xi (mkLifted (xCurr u.1 u.2) (xi u.1 u.2)) = xNext u.1 u.2 := by
  classical
  have hex : ∃ v : Fin M × Fin T,
      mkLifted (xCurr v.1 v.2) (xi v.1 v.2) = mkLifted (xCurr u.1 u.2) (xi u.1 u.2) := ⟨u, rfl⟩
  simp only [finiteDatasetMap, hex, ↓reduceDIte]
  have heq : hex.choose = u := by
    by_contra hne
    exact hDistinct hne hex.choose_spec
  rw [heq]

private theorem lipschitzOnWith_finiteDatasetMap {M T n d : ℕ}
    {xCurr xNext : Fin M → Fin T → StateSpace n} {xi : Fin M → Fin T → LabelSpace d}
    (hDistinct : Pairwise fun u v : Fin M × Fin T ↦
      mkLifted (xCurr u.1 u.2) (xi u.1 u.2) ≠ mkLifted (xCurr v.1 v.2) (xi v.1 v.2)) :
    LipschitzOnWith
      ⟨discreteLipschitzConst xCurr xNext xi, discreteLipschitzConst_nonneg xCurr xNext xi⟩
      (finiteDatasetMap xCurr xNext xi)
      (Set.range fun u : Fin M × Fin T ↦ mkLifted (xCurr u.1 u.2) (xi u.1 u.2)) := by
  refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
  rcases hz₁ with ⟨u, rfl⟩
  rcases hz₂ with ⟨v, rfl⟩
  rw [finiteDatasetMap_apply_of_pairwise_ne hDistinct u,
    finiteDatasetMap_apply_of_pairwise_ne hDistinct v]
  by_cases huv : u = v
  · subst huv
    simp
  · have hne := hDistinct huv
    have hpos : 0 < ‖mkLifted (xCurr u.1 u.2) (xi u.1 u.2) -
        mkLifted (xCurr v.1 v.2) (xi v.1 v.2)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hq := datasetPairQuotient_le_discreteLipschitzConst xCurr xNext xi huv
    rw [datasetPairQuotient_def, ← norm_mkLifted_sub, div_le_iff₀ hpos] at hq
    rw [dist_eq_norm, dist_eq_norm]
    exact hq

/-- Kirszbraun interpolant at the minimal discrete Lipschitz constant: whenever the lifted inputs
`(x_t^i, ξ_t^i)` are pairwise distinct, there exists a global map
`F : LiftedSpace n d → StateSpace n` interpolating `D_ξ` with Lipschitz constant
`discreteLipschitzConst xCurr xNext xi`. -/
theorem exists_kirszbraun_interpolant {M T n d : ℕ}
    {xCurr xNext : Fin M → Fin T → StateSpace n} {xi : Fin M → Fin T → LabelSpace d}
    (hDistinct : Pairwise fun u v : Fin M × Fin T ↦
      mkLifted (xCurr u.1 u.2) (xi u.1 u.2) ≠ mkLifted (xCurr v.1 v.2) (xi v.1 v.2)) :
    ∃ F : LiftedSpace n d → StateSpace n,
      InterpolatesDataset F xCurr xNext xi ∧
        LipschitzWith
          ⟨discreteLipschitzConst xCurr xNext xi, discreteLipschitzConst_nonneg xCurr xNext xi⟩
          F := by
  obtain ⟨F, hLip, hEqOn⟩ :=
    (lipschitzOnWith_finiteDatasetMap (xNext := xNext) hDistinct).exists_kirszbraun_extension
  refine ⟨F, interpolatesDataset_iff.mpr fun i t ↦ ?_, hLip⟩
  rw [hEqOn ⟨(i, t), rfl⟩]
  exact finiteDatasetMap_apply_of_pairwise_ne hDistinct (i, t)

/-- Range-preserving Kirszbraun interpolant on the normalized state cube `[0, 1]ⁿ`: for a nonempty
labeled dataset (`0 < M`, `0 < T`) with pairwise distinct lifted inputs and target states in
`unitCube n = [0, 1]ⁿ`, there exists a global interpolant `F : LiftedSpace n d → StateSpace n`
with range inside `unitCube n` and Lipschitz constant `discreteLipschitzConst xCurr xNext xi`. -/
theorem exists_kirszbraun_interpolant_unitCube {M T n d : ℕ} (hM : 0 < M) (hT : 0 < T)
    {xCurr xNext : Fin M → Fin T → StateSpace n} {xi : Fin M → Fin T → LabelSpace d}
    (hDistinct : Pairwise fun u v : Fin M × Fin T ↦
      mkLifted (xCurr u.1 u.2) (xi u.1 u.2) ≠ mkLifted (xCurr v.1 v.2) (xi v.1 v.2))
    (hCube : ∀ (i : Fin M) (t : Fin T), xNext i t ∈ unitCube n) :
    ∃ F : LiftedSpace n d → StateSpace n,
      InterpolatesDataset F xCurr xNext xi ∧
        Set.range F ⊆ unitCube n ∧
        LipschitzWith
          ⟨discreteLipschitzConst xCurr xNext xi, discreteLipschitzConst_nonneg xCurr xNext xi⟩
          F := by
  let u₀ : Fin M × Fin T := (⟨0, hM⟩, ⟨0, hT⟩)
  let S : Set (LiftedSpace n d) :=
    Set.range fun u : Fin M × Fin T ↦ mkLifted (xCurr u.1 u.2) (xi u.1 u.2)
  have hS_ne : S.Nonempty := ⟨mkLifted (xCurr u₀.1 u₀.2) (xi u₀.1 u₀.2), u₀, rfl⟩
  obtain ⟨F, hLip, hEqOn, hRange⟩ :=
    (lipschitzOnWith_finiteDatasetMap (xNext := xNext)
      hDistinct).exists_kirszbraun_extension_range_subset hS_ne
  have himg : finiteDatasetMap xCurr xNext xi '' S ⊆ unitCube n := by
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    rw [finiteDatasetMap_apply_of_pairwise_ne hDistinct u]
    exact hCube u.1 u.2
  have hclos : closure (convexHull ℝ (finiteDatasetMap xCurr xNext xi '' S)) ⊆ unitCube n :=
    closure_minimal ((convex_unitCube n).convexHull_subset_iff.mpr himg) (isClosed_unitCube n)
  refine ⟨F, interpolatesDataset_iff.mpr fun i t ↦ ?_, hRange.trans hclos, hLip⟩
  rw [hEqOn ⟨(i, t), rfl⟩]
  exact finiteDatasetMap_apply_of_pairwise_ne hDistinct (i, t)

/-! ### Appendix D.5: Physics evaluation metrics (`WIM` and `WCT`) -/

/-- Normalized `ℓ₁` integrated mass `m(x) = n⁻¹ ∑_k |x_k|` is nonnegative. -/
theorem integratedMass_nonneg {n : ℕ} (x : StateSpace n) : 0 ≤ integratedMass x := by
  rw [integratedMass_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Cauchy–Schwarz Lipschitz bound `|m(x) - m(y)| ≤ (1 / √n) ‖x - y‖₂` for `integratedMass`. -/
theorem abs_integratedMass_sub_le {n : ℕ} (hn : 0 < n) (x y : StateSpace n) :
    |integratedMass x - integratedMass y| ≤ (1 / √(n : ℝ)) * ‖x - y‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [integratedMass_def, integratedMass_def, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  have hsum_abs : |(∑ k : Fin n, |x k|) - (∑ k : Fin n, |y k|)| ≤ ∑ k : Fin n, |x k - y k| := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ ↦ abs_abs_sub_abs_le_abs_sub (x k) (y k))
  have hcs_sq : (∑ k : Fin n, |x k - y k|) ^ 2 ≤ (n : ℝ) * ‖x - y‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 : ℝ)) (fun k ↦ |x k - y k|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hcs
    have hnorm : ‖x - y‖ ^ 2 = ∑ k : Fin n, (x k - y k) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    rwa [← hnorm] at hcs
  have hcs_sqrt : ∑ k : Fin n, |x k - y k| ≤ √(n : ℝ) * ‖x - y‖ := by
    have hnn : 0 ≤ ∑ k : Fin n, |x k - y k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [← Real.sqrt_sq hnn, ← Real.sqrt_sq (norm_nonneg (x - y)), ← Real.sqrt_mul hn_pos.le]
    exact Real.sqrt_le_sqrt hcs_sq
  calc (n : ℝ)⁻¹ * |(∑ k : Fin n, |x k|) - (∑ k : Fin n, |y k|)|
      ≤ (n : ℝ)⁻¹ * (√(n : ℝ) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (hsum_abs.trans hcs_sqrt) (inv_nonneg.mpr hn_pos.le)
    _ = (1 / √(n : ℝ)) * ‖x - y‖ := by
        field_simp [hn_pos.ne', hsqrt_pos.ne']
        rw [Real.sq_sqrt hn_pos.le]

/-- `integratedMass` is `(1 / √n)`-Lipschitz on `StateSpace n` for `0 < n`. -/
theorem lipschitzWith_integratedMass {n : ℕ} (hn : 0 < n) :
    LipschitzWith ⟨1 / √(n : ℝ), by positivity⟩ (@integratedMass n) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  exact abs_integratedMass_sub_le hn x y

/-- `integratedMass` is Borel-measurable on `StateSpace n`. -/
theorem measurable_integratedMass {n : ℕ} : Measurable (@integratedMass n) := by
  by_cases hn : 0 < n
  · exact (lipschitzWith_integratedMass hn).continuous.measurable
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    have hconst : (@integratedMass 0) = fun _ ↦ 0 := by
      ext x
      simp [integratedMass_def]
    rw [hconst]
    exact measurable_const

/-- One-dimensional pushforward `W₂(m_# μ, m_# ν)` of `integratedMass` is bounded by
`(1 / √n) W₂(μ, ν)` for probability measures with finite second moments. -/
theorem wasserstein2Dist_map_integratedMass_le {n : ℕ} (hn : 0 < n)
    (μ ν : Measure (StateSpace n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    wasserstein2Dist (μ.map integratedMass) (ν.map integratedMass) ≤
      (1 / √(n : ℝ)) * wasserstein2Dist μ ν := by
  have hfin : TauCeti.wassersteinEDist 2 μ ν ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hμ).mp hν
  have hedist := TauCeti.wassersteinEDist_map_le_mul (p := 2) measurable_edist
    measurable_integratedMass (lipschitzWith_integratedMass hn) μ ν
  rw [wasserstein2Dist_def, wasserstein2Dist_def]
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) hedist
  rw [ENNReal.toReal_mul] at htoReal
  exact htoReal

/-- Time-averaged `wassersteinIntegratedMass` (`WIM`) is bounded by `(1 / √n)` times the
time-averaged state-space `W₂` error. -/
theorem wassersteinIntegratedMass_le {T n : ℕ} (hn : 0 < n)
    (hatRho tildeRho : Fin T → Measure (StateSpace n))
    [∀ t, IsProbabilityMeasure (hatRho t)] [∀ t, IsProbabilityMeasure (tildeRho t)]
    (hHat : ∀ t : Fin T, TauCeti.HasFiniteMoment 2 (hatRho t))
    (hTilde : ∀ t : Fin T, TauCeti.HasFiniteMoment 2 (tildeRho t)) :
    wassersteinIntegratedMass hatRho tildeRho ≤
      (1 / √(n : ℝ)) * ((T : ℝ)⁻¹ * ∑ t : Fin T, wasserstein2Dist (hatRho t) (tildeRho t)) := by
  rw [wassersteinIntegratedMass_def, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) T))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ ↦
    wasserstein2Dist_map_integratedMass_le hn (hatRho t) (tildeRho t) (hHat t) (hTilde t)

/-- `crossingTime B c u` is always nonnegative (`0 ≤ τ(u)`). -/
theorem crossingTime_nonneg {T n : ℕ} (B : Finset (Fin n)) (c : ℝ) (u : Fin T → StateSpace n) :
    0 ≤ crossingTime B c u := by
  rw [crossingTime_def]
  dsimp only
  split_ifs
  · exact Nat.cast_nonneg _
  · exact Nat.cast_nonneg _

/-- `crossingTime B c u` never exceeds the horizon `T` (`τ(u) ≤ T`). -/
theorem crossingTime_le_horizon {T n : ℕ} (B : Finset (Fin n)) (c : ℝ)
    (u : Fin T → StateSpace n) :
    crossingTime B c u ≤ (T : ℝ) := by
  rw [crossingTime_def]
  dsimp only
  split_ifs with h
  · exact Nat.cast_le.mpr (le_of_lt ((Finset.univ.filter _).min' h).isLt)
  · exact le_rfl

/-- `crossingTime B c u` equals the fallback horizon `T` if and only if no entry in `B` exceeds `c`
at any time `t ∈ Fin T`. -/
theorem crossingTime_eq_horizon_iff {T n : ℕ} (B : Finset (Fin n)) (c : ℝ)
    (u : Fin T → StateSpace n) :
    crossingTime B c u = (T : ℝ) ↔ ∀ (t : Fin T), ∀ k ∈ B, u t k ≤ c := by
  rw [crossingTime_def]
  dsimp only
  split_ifs with h
  · have hlt : ((((Finset.univ.filter fun t : Fin T ↦ ∃ k ∈ B, c < u t k).min' h).val : ℕ) : ℝ) <
        (T : ℝ) := Nat.cast_lt.mpr ((Finset.univ.filter _).min' h).isLt
    refine ⟨fun heq ↦ absurd heq hlt.ne, fun hall ↦ ?_⟩
    rcases h with ⟨t, ht⟩
    rw [Finset.mem_filter] at ht
    rcases ht.2 with ⟨k, hkB, hck⟩
    exact absurd (hall t k hkB) (not_le_of_gt hck)
  · refine ⟨fun _ t k hkB ↦ ?_, fun _ ↦ rfl⟩
    by_contra hnot
    exact h ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, k, hkB, lt_of_not_ge hnot⟩⟩

/-- For `t : Fin T`, `crossingTime B c u = t` if and only if `u` exceeds `c` on `B` at time `t`
and stays `≤ c` on `B` at all strictly earlier times `s < t`. -/
theorem crossingTime_eq_natCast_iff {T n : ℕ} (B : Finset (Fin n)) (c : ℝ)
    (u : Fin T → StateSpace n) (t : Fin T) :
    crossingTime B c u = (t.val : ℝ) ↔
      (∃ k ∈ B, c < u t k) ∧ ∀ s : Fin T, s < t → ∀ k ∈ B, u s k ≤ c := by
  rw [crossingTime_def]
  set crossed := Finset.univ.filter fun s : Fin T ↦ ∃ k ∈ B, c < u s k
  dsimp only
  split_ifs with h
  · rw [Nat.cast_inj, ← Fin.ext_iff]
    constructor
    · intro hmin
      have ht_mem : t ∈ crossed := hmin ▸ Finset.min'_mem crossed h
      refine ⟨(Finset.mem_filter.mp ht_mem).2, fun s hst k hkB ↦ ?_⟩
      by_contra hnot
      have hs_mem : s ∈ crossed :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ s, k, hkB, lt_of_not_ge hnot⟩
      have hle : t ≤ s := hmin ▸ Finset.min'_le crossed s hs_mem
      exact not_lt_of_ge hle hst
    · rintro ⟨ht_cross, hearlier⟩
      have ht_mem : t ∈ crossed := Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht_cross⟩
      refine le_antisymm (Finset.min'_le crossed t ht_mem) ?_
      by_contra hlt
      rw [not_le] at hlt
      have hm_mem := Finset.min'_mem crossed h
      rcases (Finset.mem_filter.mp hm_mem).2 with ⟨k, hkB, hck⟩
      exact not_lt_of_ge (hearlier (crossed.min' h) hlt k hkB) hck
  · constructor
    · intro heq
      exact absurd (Nat.cast_injective heq).symm t.isLt.ne
    · rintro ⟨ht_cross, _⟩
      exact absurd ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht_cross⟩⟩ h

/-- The discrete earliest crossing-time functional `crossingTime B c` is Borel-measurable on
trajectory space `Fin T → StateSpace n`, ensuring `wassersteinCrossingTime` pushforwards are
genuine probability pushforwards. -/
theorem measurable_crossingTime {T n : ℕ} (B : Finset (Fin n)) (c : ℝ) :
    Measurable (@crossingTime T n B c) := by
  classical
  let : MeasurableSpace (Finset (Fin T)) := ⊤
  have : DiscreteMeasurableSpace (Finset (Fin T)) := ⟨fun _ ↦ trivial⟩
  let crossedSet : (Fin T → StateSpace n) → Finset (Fin T) :=
    fun u ↦ Finset.univ.filter fun t : Fin T ↦ ∃ k ∈ B, c < u t k
  let decode : Finset (Fin T) → ℝ :=
    fun S ↦ if h : S.Nonempty then ((S.min' h).val : ℝ) else (T : ℝ)
  have hcomp : (@crossingTime T n B c) = decode ∘ crossedSet := by
    ext u
    exact crossingTime_def B c u
  rw [hcomp]
  refine measurable_of_countable decode |>.comp ?_
  refine measurable_to_countable' fun S ↦ ?_
  have hEvent (t : Fin T) : MeasurableSet {u : Fin T → StateSpace n | ∃ k ∈ B, c < u t k} := by
    have heq : {u : Fin T → StateSpace n | ∃ k ∈ B, c < u t k} =
        ⋃ k ∈ (B : Set (Fin n)), (fun u : Fin T → StateSpace n ↦ u t k) ⁻¹' Set.Ioi c := by
      ext u
      simp
    rw [heq]
    refine B.finite_toSet.measurableSet_biUnion fun k _ ↦ ?_
    exact isOpen_Ioi.measurableSet.preimage
      (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k).comp (continuous_apply t)).measurable)
  have hpre : crossedSet ⁻¹' {S} =
      (⋂ t ∈ S, {u : Fin T → StateSpace n | ∃ k ∈ B, c < u t k}) ∩
        (⋂ t ∈ Sᶜ, {u : Fin T → StateSpace n | ∃ k ∈ B, c < u t k}ᶜ) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.ext_iff, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl,
      Set.mem_compl_iff, Set.mem_ofPred_eq, crossedSet]
    exact ⟨fun h ↦ ⟨fun t ht ↦ (h t).mpr ht, fun t ht hct ↦ ht ((h t).mp hct)⟩,
      fun ⟨h₁, h₂⟩ t ↦ ⟨fun hct ↦ by_contra fun ht ↦ h₂ t ht hct, fun ht ↦ h₁ t ht⟩⟩
  rw [hpre]
  exact (S.finite_toSet.measurableSet_biInter fun t _ ↦ hEvent t).inter
    (Sᶜ.finite_toSet.measurableSet_biInter fun t _ ↦ (hEvent t).compl)

/-! ### Concrete non-vacuity witness: colliding states resolved by Kirszbraun lifting -/

/-- Concrete `n = 2, d = 3, M = 2, T = 1` colliding-state dataset in `[0, 1]²` where no
deterministic map `f : StateSpace 2 → StateSpace 2` exists, yet unit-sphere labels in `ℝ³` yield a
global Kirszbraun interpolant `F : LiftedSpace 2 3 → StateSpace 2` with zero empirical MSE, range
in `[0, 1]²`, and minimal Lipschitz constant `discreteLipschitzConst`. -/
theorem nonvacuity_kirszbraun_interpolant_collision :
    ∃ (xCurr xNext : Fin 2 → Fin 1 → StateSpace 2) (xi : Fin 2 → Fin 1 → LabelSpace 3)
      (F : LiftedSpace 2 3 → StateSpace 2),
      (∀ i t, xCurr i t ∈ unitCube 2 ∧ xNext i t ∈ unitCube 2 ∧ ‖xi i t‖ = 1) ∧
      (¬ ∃ f : StateSpace 2 → StateSpace 2,
        f (xCurr 0 0) = xNext 0 0 ∧ f (xCurr 1 0) = xNext 1 0) ∧
      empiricalMSELoss F xCurr xNext xi = 0 ∧
      Set.range F ⊆ unitCube 2 ∧
      0 < discreteLipschitzConst xCurr xNext xi ∧
      LipschitzWith
        ⟨discreteLipschitzConst xCurr xNext xi, discreteLipschitzConst_nonneg xCurr xNext xi⟩
        F := by
  let xCurr : Fin 2 → Fin 1 → StateSpace 2 := fun _ _ ↦ 0
  let xNext : Fin 2 → Fin 1 → StateSpace 2 :=
    fun i _ ↦ if i = 0 then 0 else EuclideanSpace.single 0 1
  let xi : Fin 2 → Fin 1 → LabelSpace 3 :=
    fun i _ ↦ if i = 0 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1
  have hDistinct : Pairwise fun u v : Fin 2 × Fin 1 ↦
      mkLifted (xCurr u.1 u.2) (xi u.1 u.2) ≠ mkLifted (xCurr v.1 v.2) (xi v.1 v.2) := by
    intro u v huv hEq
    have hxi := congrArg sndLifted hEq
    simp only [sndLifted_mkLifted] at hxi
    rcases u with ⟨i, ⟨t, ht⟩⟩
    rcases v with ⟨j, ⟨s, hs⟩⟩
    have ht0 : t = 0 := Nat.lt_one_iff.mp ht
    have hs0 : s = 0 := Nat.lt_one_iff.mp hs
    subst ht0 hs0
    fin_cases i <;> fin_cases j
    · exact huv rfl
    · have h0 := congrArg (fun w : LabelSpace 3 ↦ w 0) hxi
      simp [xi] at h0
    · have h0 := congrArg (fun w : LabelSpace 3 ↦ w 0) hxi
      simp [xi] at h0
    · exact huv rfl
  have hCubeNext : ∀ (i : Fin 2) (t : Fin 1), xNext i t ∈ unitCube 2 := by
    intro i _
    rw [mem_unitCube_iff]
    intro k
    fin_cases i <;> fin_cases k <;> simp [xNext]
  obtain ⟨F, hInt, hRange, hLip⟩ :=
    exists_kirszbraun_interpolant_unitCube Nat.zero_lt_two Nat.zero_lt_one hDistinct hCubeNext
  have hNeNext : xNext 0 0 ≠ xNext 1 0 := by
    intro hEq
    have h0 := congrArg (fun w : StateSpace 2 ↦ w 0) hEq
    simp [xNext] at h0
  refine ⟨xCurr, xNext, xi, F, ?_, ?_, ?_, hRange, ?_, hLip⟩
  · intro i t
    refine ⟨zero_mem_unitCube 2, hCubeNext i t, ?_⟩
    fin_cases i <;> simp [xi]
  · exact not_exists_deterministic_interpolator_of_collision (t := 0) (s := 0) rfl hNeNext
  · exact (empiricalMSELoss_eq_zero_iff_interpolatesDataset
      Nat.zero_lt_two Nat.zero_lt_one F xCurr xNext xi).mpr hInt
  · have huv : ((0 : Fin 2), (0 : Fin 1)) ≠ ((1 : Fin 2), (0 : Fin 1)) := by decide
    have hq_le := datasetPairQuotient_le_discreteLipschitzConst xCurr xNext xi huv
    have hq_pos : 0 < datasetPairQuotient xCurr xNext xi (0, 0) (1, 0) := by
      rw [datasetPairQuotient_def, ← norm_mkLifted_sub]
      exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hNeNext))
        (norm_pos_iff.mpr (sub_ne_zero.mpr (hDistinct huv)))
    exact lt_of_lt_of_le hq_pos hq_le

end Papers.arxiv_2605_29194
