module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Chertkov, "Mean-Field Path-Integral
   Diffusion: From Samples to Interacting Agents", arXiv:2605.00007 (v1),
   https://arxiv.org/abs/2605.00007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00007.Defs
public import PaperLib.Probability.HypoellipticDiffusion.CrossOrthogonality
public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.EuclideanCompactFormula
public import PaperLib.Probability.StochasticCalculus.MultiItoExpectation
import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.TimeMeasure

/-!
# Spacetime Itô Calculus and Stopped-Expectation Localization on Wiener Space

Formalizes spacetime $C^2$ embedding and exit-time localization on `MultiWienerSpace (Fin n)`
for multi-dimensional diffusions whose coordinates satisfy `IsMultiItoProcess`, yielding the
unbounded quadratic-growth expectation identity `ito_expectation_of_isMultiItoProcess`.

## Main declarations

* `Papers.«arxiv-2605.00007».eq_sum_basisFun`, `Papers.«arxiv-2605.00007».spacetimeVec`,
  `Papers.«arxiv-2605.00007».spacetimeVecCLM`, `Papers.«arxiv-2605.00007».spacetimeVecCLM_apply`,
  `Papers.«arxiv-2605.00007».spacetimeVec_zero`, `Papers.«arxiv-2605.00007».toLp_tail_spacetimeVec`,
  `Papers.«arxiv-2605.00007».spacetime_time_deriv_eq`,
  `Papers.«arxiv-2605.00007».spacetime_ito_drift_eq`: basis expansion, spacetime
  $(t, x) \in \mathbb{R}^{n+1}$ embedding, and identification of the $(n + 1)$-dimensional Itô
  drift operator with $\partial_t F + \langle \nabla F, \mu \rangle + \frac{1}{2}\Delta F$.
* `Papers.«arxiv-2605.00007».norm_le_sSup_Icc`, `Papers.«arxiv-2605.00007».memLp_norm_euclidean`,
  `Papers.«arxiv-2605.00007».integrable_quad_growth`,
  `Papers.«arxiv-2605.00007».measurable_uncurry_X`,
  `Papers.«arxiv-2605.00007».ito_drift_quad_bound`,
  `Papers.«arxiv-2605.00007».measurable_ito_drift_op`,
  `Papers.«arxiv-2605.00007».integrableOn_ito_drift_op`,
  `Papers.«arxiv-2605.00007».setIntegral_Ioc_split`: pathwise supremum bound, measurability,
  quadratic-growth dominance, and time-interval splitting helpers for multi-dimensional Itô
  processes.
* `Papers.«arxiv-2605.00007».ito_expectation_of_isMultiItoProcess`: spacetime $C^2$ Itô
  expectation identity on $[0, T]$ under quadratic growth bounds via hitting-time localization and
  dominated convergence.

## Source correspondence

* `mf_arXiv02_23_26.tex`, lines 640--726 and 966--990 (`\label{thm:linear-guidance}`,
  `\label{SI:eq:cost-J}`, `\label{SI:eq:hjb-mf}`) in `arXiv:2605.00007`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_00007

open MeasureTheory InnerProductSpace Filter ProbabilityTheory TauCeti TauCeti.PDE
open scoped RealInnerProductSpace Laplacian Gradient Topology NNReal ENNReal

section SpacetimeCalculus

/-- Expansion of a vector in `EuclideanSpace ℝ (Fin n)` in the standard orthonormal basis. -/
lemma eq_sum_basisFun {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    x = ∑ i : Fin n, x i • EuclideanSpace.basisFun (Fin n) ℝ i := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [EuclideanSpace.basisFun_repr]

/-- Embeds `(t, x) : ℝ × EuclideanSpace ℝ (Fin n)` into `EuclideanSpace ℝ (Fin (n + 1))`. -/
def spacetimeVec (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons t (fun i : Fin n ↦ x i))

/-- Euclidean norm bound `‖spacetimeVec n t x‖ ≤ (n + 1) * max |t| ‖x‖`. -/
lemma norm_spacetimeVec_le (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖spacetimeVec n t x‖ ≤ ((n : ℝ) + 1) * max |t| ‖x‖ := by
  let e' := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hrep : spacetimeVec n t x = t • e' 0 + ∑ i : Fin n, x i • e' i.succ := by
    ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp [spacetimeVec, e', EuclideanSpace.basisFun_apply]
    · simp [spacetimeVec, e', EuclideanSpace.basisFun_apply, Pi.single_apply]
  have h1 : ‖spacetimeVec n t x‖ ≤ |t| + ∑ i : Fin n, |x i| := by
    rw [hrep]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, e'.norm_eq_one 0, mul_one]
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, e'.norm_eq_one i.succ, mul_one]
  have h2 : ∑ i : Fin n, |x i| ≤ (n : ℝ) * max |t| ‖x‖ := by
    calc ∑ i : Fin n, |x i|
        ≤ ∑ _i : Fin n, max |t| ‖x‖ :=
          Finset.sum_le_sum fun i _ ↦ (PiLp.norm_apply_le x i).trans (le_max_right _ _)
      _ = (n : ℝ) * max |t| ‖x‖ := by simp
  linarith [le_max_left |t| ‖x‖]

/-- Continuous linear map embedding `ℝ × EuclideanSpace ℝ (Fin n)` into spacetime
`EuclideanSpace ℝ (Fin (n + 1))`. -/
noncomputable def spacetimeVecCLM (n : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ spacetimeVec n p.1 p.2
      map_add' := fun _ _ ↦ PiLp.ext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
      map_smul' := fun _ _ ↦ PiLp.ext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j }
    ((n : ℝ) + 1)
    (fun p ↦ by simpa [Prod.norm_def, Real.norm_eq_abs] using norm_spacetimeVec_le n p.1 p.2)

/-- Evaluation lemma for `spacetimeVecCLM`. -/
@[simp]
lemma spacetimeVecCLM_apply (n : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    spacetimeVecCLM n p = spacetimeVec n p.1 p.2 := by
  simp [spacetimeVecCLM]

/-- First coordinate of `spacetimeVec n t x` equals the time coordinate `t`. -/
lemma spacetimeVec_zero (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spacetimeVec n t x 0 = t := by
  simp [spacetimeVec]

/-- Tail coordinates of `spacetimeVec n t x` recover the spatial vector `x`. -/
lemma toLp_tail_spacetimeVec (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 (Fin.tail (spacetimeVec n t x)) = x := by
  ext i; simp [spacetimeVec]

/-- Identifies the directional derivative of the spacetime lift `Φ` along `(1, 0)` with
$\partial_t F(t, z)$. -/
lemma spacetime_time_deriv_eq {n : ℕ} {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : ContDiff ℝ 2
      (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ F (y 0) (WithLp.toLp 2 (Fin.tail y))))
    (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    ⟪gradient (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ F (y 0) (WithLp.toLp 2 (Fin.tail y)))
      (spacetimeVec n t z), spacetimeVec n 1 0⟫_ℝ = deriv (fun s ↦ F s z) t := by
  let Φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦ F (y 0) (WithLp.toLp 2 (Fin.tail y))
  let L := spacetimeVecCLM n
  have hcurve : HasDerivAt (fun s ↦ L (s, z)) (L (1, 0)) t := by
    have heq : (fun s ↦ L (s, z)) = fun s ↦ s • L (1, 0) + L (0, z) := by
      ext s j; refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp [L, spacetimeVecCLM, spacetimeVec]
    rw [heq]; simpa using ((hasDerivAt_id t).smul_const (L (1, 0))).add_const (L (0, z))
  have hcomp : HasDerivAt (fun s ↦ F s z) (fderiv ℝ Φ (L (t, z)) (L (1, 0))) t := by
    have heq : (fun s ↦ Φ (L (s, z))) = fun s ↦ F s z := funext fun s ↦ by
      dsimp only [Φ, L, spacetimeVecCLM, spacetimeVec]; congr 1
    rw [← heq]
    exact (((hΦ.differentiable (by norm_num) (L (t, z))).hasFDerivAt).comp_hasDerivAt t hcurve)
  rw [← toDual_apply_apply, toDual_gradient]
  exact hcomp.deriv.symm

/-- Identifies the $(n + 1)$-dimensional spacetime Itô drift generator of `Φ` with
$\partial_t F(t, x) + \langle \nabla F(t, x), \mu \rangle + \frac{1}{2}\Delta F(t, x)$. -/
lemma spacetime_ito_drift_eq {n : ℕ} {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : ContDiff ℝ 2
      (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ F (y 0) (WithLp.toLp 2 (Fin.tail y))))
    (t : ℝ) (x mu : EuclideanSpace ℝ (Fin n)) :
    let Φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
      fun y ↦ F (y 0) (WithLp.toLp 2 (Fin.tail y))
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    ⟪gradient Φ (spacetimeVec n t x), spacetimeVec n 1 mu⟫_ℝ +
        (1 / 2 : ℝ) * ∑ k : Fin n,
          fderiv ℝ (fderiv ℝ Φ) (spacetimeVec n t x)
            (spacetimeVec n 0 (e k)) (spacetimeVec n 0 (e k)) =
      deriv (fun s ↦ F s x) t + ⟪∇ (F t) x, mu⟫_ℝ + (1 / 2 : ℝ) * Δ (F t) x := by
  intro Φ e
  let L := spacetimeVecCLM n
  let ιₓ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    L.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))
  have hΦ_diff : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  have hFt_eq : F t = fun w ↦ Φ (L (t, w)) := funext fun w ↦ by
    dsimp only [Φ, L, spacetimeVecCLM, spacetimeVec]; congr 1
  have hFt_c2 : ContDiff ℝ 2 (F t) := by
    rw [hFt_eq]; exact hΦ.comp (L.contDiff.comp (contDiff_const.prodMk contDiff_id))
  have h_time : ⟪gradient Φ (L (t, x)), L (1, 0)⟫_ℝ = deriv (fun s ↦ F s x) t :=
    spacetime_time_deriv_eq hΦ t x
  have hcurve (z : EuclideanSpace ℝ (Fin n)) : HasFDerivAt (fun w ↦ L (t, w)) ιₓ z := by
    have heq : (fun w ↦ L (t, w)) = fun w ↦ L (t, 0) + ιₓ w := by
      ext w j; refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp [L, ιₓ, spacetimeVecCLM, spacetimeVec]
    rw [heq]; exact ιₓ.hasFDerivAt.const_add (L (t, 0))
  have h_space (z : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ (F t) z = (fderiv ℝ Φ (L (t, z))).comp ιₓ := by
    have h1 := ((hΦ_diff (L (t, z))).hasFDerivAt.comp z (hcurve z)).fderiv
    rw [show Φ ∘ (fun w ↦ L (t, w)) = F t from hFt_eq.symm] at h1
    exact h1
  have h_grad : ⟪gradient Φ (L (t, x)), L (1, mu)⟫_ℝ =
      deriv (fun s ↦ F s x) t + ⟪∇ (F t) x, mu⟫_ℝ := by
    have hsplit : L (1, mu) = L (1, 0) + ιₓ mu := by
      ext j; refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp [L, ιₓ, spacetimeVecCLM, spacetimeVec]
    rw [hsplit, inner_add_right, h_time]
    congr 1
    rw [← toDual_apply_apply, toDual_gradient, ← ContinuousLinearMap.comp_apply, ← h_space x,
      ← toDual_gradient, toDual_apply_apply]
  have h_lap : ∑ k : Fin n, fderiv ℝ (fderiv ℝ Φ) (L (t, x)) (L (0, e k)) (L (0, e k)) =
      Δ (F t) x := by
    have hdΦ1 : Differentiable ℝ (fderiv ℝ Φ) :=
      (hΦ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
    have hdFt1 : Differentiable ℝ (fderiv ℝ (F t)) :=
      (hFt_c2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
    have hterm (k : Fin n) :
        fderiv ℝ (fderiv ℝ Φ) (L (t, x)) (L (0, e k)) (L (0, e k)) =
          ⟪e k, fderiv ℝ (∇ (F t)) x (e k)⟫_ℝ := by
      let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ fderiv ℝ Φ (L (t, z)) (L (0, e k))
      have hg1 : HasFDerivAt g
          ((ContinuousLinearMap.apply ℝ ℝ (L (0, e k))).comp
            ((fderiv ℝ (fderiv ℝ Φ) (L (t, x))).comp ιₓ)) x :=
        (ContinuousLinearMap.apply ℝ ℝ (L (0, e k))).hasFDerivAt.comp x
          ((hdΦ1 (L (t, x))).hasFDerivAt.comp x (hcurve x))
      have hg2 : HasFDerivAt g
          ((ContinuousLinearMap.apply ℝ ℝ (e k)).comp (fderiv ℝ (fderiv ℝ (F t)) x)) x := by
        have heq : g = fun z ↦ fderiv ℝ (F t) z (e k) := funext fun z ↦ by
          dsimp only [g]; rw [h_space z]; rfl
        rw [heq]
        exact (ContinuousLinearMap.apply ℝ ℝ (e k)).hasFDerivAt.comp x (hdFt1 x).hasFDerivAt
      have hev := ContinuousLinearMap.ext_iff.mp (hg1.unique hg2) (e k)
      change fderiv ℝ (fderiv ℝ Φ) (L (t, x)) (ιₓ (e k)) (L (0, e k)) =
        fderiv ℝ (fderiv ℝ (F t)) x (e k) (e k) at hev
      rw [show ιₓ (e k) = L (0, e k) from rfl] at hev
      rw [hev, real_inner_comm, TauCeti.PDE.inner_fderiv_gradient_eq]
    simp_rw [hterm, ← pointwiseDiv_eq_sum_orthonormalBasis e (∇ (F t)) x,
      TauCeti.PDE.pointwiseDiv_gradient]
  change ⟪gradient Φ (L (t, x)), L (1, mu)⟫_ℝ +
      (1 / 2 : ℝ) * ∑ k : Fin n, fderiv ℝ (fderiv ℝ Φ) (L (t, x)) (L (0, e k)) (L (0, e k)) = _
  rw [h_grad, h_lap]

end SpacetimeCalculus

section StoppedExpectation

/-- Converts a set integral on `Set.Ioc 0 s` under `TauCeti.nnvolume` to an interval integral on
`0..s`. -/
lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral {g : ℝ → ℝ} {s : ℝ≥0} :
    ∫ r in Set.Ioc 0 s, g (r : ℝ) ∂nnvolume = ∫ r in (0 : ℝ)..(s : ℝ), g r := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  have hset := he.setIntegral_map (μ := nnvolume) g (Set.Ioc (0 : ℝ) (s : ℝ))
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (s : ℝ) = Set.Ioc 0 s := by ext r; simp
  rw [TauCeti.map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr (fun _ (hx : _ ∈ Set.Ioc (0 : ℝ) _) ↦ hx.1.le), hpre] at hset
  rw [intervalIntegral.integral_of_le s.coe_nonneg, hset]

private lemma itoIntegral_mul_zero_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H)
    {ξ : Ω → ℝ} (hξ_m : StronglyMeasurable[ℱ 0] ξ) (hξ_b : ∀ ω, |ξ ω| ≤ 1) (t : ℝ≥0) :
    hW.itoIntegral (fun u ω ↦ ξ ω * H u ω) t =ᵐ[P] fun ω ↦ ξ ω * hW.itoIntegral H t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H' : ℝ≥0 → Ω → ℝ := fun u ω ↦ ξ ω * H u ω
  have hξ_pred : IsStronglyPredictable ℱ (fun _ ω ↦ ξ ω) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ hξ_m.mono (ℱ.mono bot_le)) (fun _ ↦ continuous_const)
  have hH'_pred : IsStronglyPredictable ℱ H' := hξ_pred.mul hH.isStronglyPredictable
  have hH'_bi : BrownianIntegrable ℱ P H' := ⟨hH'_pred, fun T ↦
    ((hH.memLp T).const_mul 1).mono (hH'_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
      (.of_forall fun p ↦ by
        simp only [Function.uncurry, H', Real.norm_eq_abs, abs_mul, one_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hξ_b p.2))⟩
  let HIoc : ℝ≥0 → Ω → ℝ := fun u ω ↦ if 0 < u ∧ u ≤ t then H' u ω else 0
  have hHIoc_eq : Function.uncurry HIoc =
      (Set.Ioc 0 t ×ˢ Set.univ).indicator (Function.uncurry H') := by
    ext ⟨u, ω⟩; simp [HIoc, Set.indicator_apply, Set.mem_prod, Set.mem_Ioc]
  have hHIoc_pred : IsStronglyPredictable ℱ HIoc := by
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry HIoc)
    rw [hHIoc_eq]
    exact hH'_pred.indicator (measurableSet_predictable_Ioc_prod 0 t MeasurableSet.univ)
  have hHIoc_bi : BrownianIntegrable ℱ P HIoc := ⟨hHIoc_pred, fun T ↦ by
    rw [hHIoc_eq]
    exact (hH'_bi.memLp T).indicator (measurableSet_Ioc.prod MeasurableSet.univ).nullMeasurableSet⟩
  have hcongr :
      hW.itoIntegral HIoc ≡ᵐ[P] hW.itoIntegral (fun u ω ↦ if u ≤ t then H' u ω else 0) := by
    refine hW.itoIntegral_congr_indist hc hHIoc_bi (hH'_bi.ite_le_const t).isStronglyPredictable
      fun T ↦ ?_
    have hnull : ((TauCeti.Probability.timeMeasure T).prod P) ({0} ×ˢ (Set.univ : Set Ω)) = 0 := by
      rw [Measure.prod_prod, TauCeti.Probability.timeMeasure_singleton_zero, zero_mul]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨u, ω⟩ hp
    have hu0 : 0 < u := pos_iff_ne_zero.mpr fun h0 ↦ hp ⟨h0, trivial⟩
    simp [HIoc, hu0]
  filter_upwards [(hW.itoIntegral_indicator_Iic_indist hc hH'_bi t).ae_eq_eval t,
    hcongr.ae_eq_eval t,
    itoIntegral_mul_indicator_Ioc_ae_eq hW hc hH (bot_le : (0 : ℝ≥0) ≤ t) hξ_m hξ_b,
    hW.itoIntegral_zero_ae_eq hc hH] with ω h1 h2 h3 h0
  simp only [min_self] at h1
  simp only [Pi.zero_apply] at h0
  rw [← h1, ← h2]
  simpa [H', h0] using h3

private lemma isMultiLocalItoProcess_of_isMultiItoProcess {ι : Type*} [Fintype ι]
    {X : ℝ≥0 → MultiWienerSpace ι → ℝ} {X₀ : MultiWienerSpace ι → ℝ}
    {a : ℝ≥0 → MultiWienerSpace ι → ℝ} {b : ι → ℝ≥0 → MultiWienerSpace ι → ℝ}
    (hX : IsMultiItoProcess (multiWienerFiltration ι) (multiWienerCoord (κ := ι))
      (multiWienerMeasure ι) (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k) X X₀ a b) :
    IsMultiLocalItoProcess X X₀ a b := by
  have ha_int : ∀ᵐ ω ∂(multiWienerMeasure ι),
      ∀ T : ℝ≥0, IntegrableOn (fun s ↦ a s ω) (Set.Ioc 0 T) nnvolume :=
    (ae_integrableOn_and_continuous_integral_Ioc hX.brownianIntegrable_drift).mono fun _ h ↦ h.1
  have hb_loc (k : ι) : LocallyBrownianIntegrable (multiWienerFiltration ι) (multiWienerMeasure ι)
      (b k) := (hX.brownianIntegrable_diff k).locallyBrownianIntegrable
  refine ⟨hX.isStronglyPredictable_X, hX.ae_continuous_X,
    hX.brownianIntegrable_drift.isStronglyPredictable, ha_int, hb_loc, ?_⟩
  rw [indist_iff_forall_ae_eq hX.ae_continuous_X (by
    filter_upwards [ha_int, ae_continuous_multiWienerLocalItoIntegral hb_loc] with _ hi hcI
    exact (continuous_const.add (continuous_integral_Ioc_of_forall_integrable hi)).add hcI)]
  intro t
  filter_upwards [hX.ae_eq t,
    (multiWienerLocalItoIntegral_eq_multiItoIntegral hX.brownianIntegrable_diff).ae_eq_eval t]
    with ω h1 h2
  rw [h1, h2, multiItoIntegral_apply]

private lemma norm_stopped_truncated_le {n : ℕ}
    {X : ℝ≥0 → MultiWienerSpace (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) {R : ℝ} (hR : 0 < R) (T : ℝ≥0)
    (t : ℝ≥0) (ω : MultiWienerSpace (Fin n)) :
    let τ : MultiWienerSpace (Fin n) → WithTop ℝ≥0 :=
      (hittingAfter X {x : EuclideanSpace ℝ (Fin n) | R ≤ ‖x‖} 0) ⊓ (fun _ ↦ (T : WithTop ℝ≥0))
    let χ : MultiWienerSpace (Fin n) → ℝ := fun ω ↦ if ‖X 0 ω‖ < R then 1 else 0
    ‖χ ω • stoppedProcess X τ t ω‖ ≤ R := by
  intro τ χ
  by_cases h0 : ‖X 0 ω‖ < R
  · have hχ1 : χ ω = 1 := ite_eq_left_iff.mpr fun hc ↦ absurd h0 hc
    rw [hχ1, one_smul]
    let s : ℝ≥0 := if (t : WithTop ℝ≥0) ≤ τ ω then t else (τ ω).untopA
    have hs_eq : stoppedProcess X τ t ω = X s ω := by
      by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
      · simp only [s, ite_eq_left_iff.mpr (fun hc ↦ absurd hle hc), stoppedProcess_eq_of_le hle]
      · simp only [s, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hle),
          stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]
    have hs_le : (s : WithTop ℝ≥0) ≤ τ ω := by
      by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
      · simpa only [s, ite_eq_left_iff.mpr (fun hc ↦ absurd hle hc)] using hle
      · have hlt := lt_of_not_ge hle
        simp only [s, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hle)]
        cases hτ : τ ω with
        | top => exact le_top
        | coe u => rw [show (u : WithTop ℝ≥0).untopA = u from rfl]
    have hs_hit : (s : WithTop ℝ≥0) ≤
        hittingAfter X {x : EuclideanSpace ℝ (Fin n) | R ≤ ‖x‖} 0 ω := hs_le.trans inf_le_left
    rw [hs_eq]
    by_cases hs0 : s = 0
    · rw [hs0]; exact h0.le
    · have hs_pos : 0 < s := pos_iff_ne_zero.mpr hs0
      have hIco : ∀ u ∈ Set.Ico 0 s, ‖X u ω‖ ≤ R := fun u hu ↦ by
        by_contra hgt; push Not at hgt
        have hhit_le : hittingAfter X {x : EuclideanSpace ℝ (Fin n) | R ≤ ‖x‖} 0 ω ≤
            (u : WithTop ℝ≥0) :=
          hittingAfter_le_of_mem (u := X) (s := {x : EuclideanSpace ℝ (Fin n) | R ≤ ‖x‖})
            hu.1 hgt.le
        have hlt_wt : (u : WithTop ℝ≥0) < s := WithTop.coe_lt_coe.mpr hu.2
        have hlt2 : hittingAfter X {x : EuclideanSpace ℝ (Fin n) | R ≤ ‖x‖} 0 ω < s :=
          lt_of_le_of_lt hhit_le hlt_wt
        exact not_lt_of_ge hs_hit hlt2
      have hcl : IsClosed {u : ℝ≥0 | ‖X u ω‖ ≤ R} :=
        isClosed_le (continuous_norm.comp (hX_cont ω)) continuous_const
      have hmem : s ∈ closure (Set.Ico (0 : ℝ≥0) s) := by
        rw [closure_Ico hs_pos.ne'.symm]
        exact ⟨bot_le, le_rfl⟩
      exact hcl.closure_subset_iff.mpr hIco hmem
  · have hχ0 : χ ω = 0 := ite_eq_right_iff.mpr fun hc ↦ absurd hc h0
    rw [hχ0, zero_smul, norm_zero]; exact hR.le

/-- Pathwise bound on `‖X t ω‖` for `t ≤ T` by the sum of coordinate suprema over `[0, T]`. -/
theorem norm_le_sSup_Icc {n : ℕ}
    {X : ℝ≥0 → MultiWienerSpace (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) (T : ℝ≥0)
    {t : ℝ≥0} (ht : t ≤ T) (ω : MultiWienerSpace (Fin n)) :
    ‖X t ω‖ ≤ ∑ i : Fin n, sSup ((fun r ↦ |X r ω i|) '' Set.Icc 0 T) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hbdd (i : Fin n) : BddAbove ((fun r ↦ |X r ω i|) '' Set.Icc 0 T) :=
    isCompact_Icc.bddAbove_image
      (continuous_abs.comp ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp
        (hX_cont ω))).continuousOn
  calc ‖X t ω‖
      = ‖∑ i : Fin n, (X t ω i) • e i‖ := by rw [← eq_sum_basisFun (X t ω)]
    _ ≤ ∑ i : Fin n, ‖(X t ω i) • e i‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, |X t ω i| := Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, e.norm_eq_one i, mul_one]
    _ ≤ ∑ i : Fin n, sSup ((fun r ↦ |X r ω i|) '' Set.Icc 0 T) :=
        Finset.sum_le_sum fun i _ ↦ le_csSup (hbdd i) ⟨t, ⟨bot_le, ht⟩, rfl⟩

private lemma norm_stopped_truncated_le_sSup {n : ℕ}
    {X : ℝ≥0 → MultiWienerSpace (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) (R : ℝ) (T : ℝ≥0)
    (t : ℝ≥0) (ω : MultiWienerSpace (Fin n)) :
    let τ : MultiWienerSpace (Fin n) → WithTop ℝ≥0 :=
      (hittingAfter X {x : EuclideanSpace ℝ (Fin n) | R ≤ ‖x‖} 0) ⊓ (fun _ ↦ (T : WithTop ℝ≥0))
    let χ : MultiWienerSpace (Fin n) → ℝ := fun ω ↦ if ‖X 0 ω‖ < R then 1 else 0
    let M : MultiWienerSpace (Fin n) → ℝ :=
      fun ω ↦ ∑ i : Fin n, sSup ((fun r ↦ |X r ω i|) '' Set.Icc 0 T)
    ‖X (min t T) ω‖ ≤ M ω ∧ ‖χ ω • stoppedProcess X τ t ω‖ ≤ M ω := by
  intro τ χ M
  have hX_le {u : ℝ≥0} (hu : u ≤ T) : ‖X u ω‖ ≤ M ω := norm_le_sSup_Icc hX_cont T hu ω
  refine ⟨hX_le (min_le_right t T), ?_⟩
  by_cases h0 : ‖X 0 ω‖ < R
  · rw [show χ ω = 1 from ite_eq_left_iff.mpr fun hc ↦ absurd h0 hc, one_smul]
    by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · rw [stoppedProcess_eq_of_le hle]
      exact hX_le (WithTop.coe_le_coe.mp (hle.trans inf_le_right))
    · have hlt := lt_of_not_ge hle
      rw [stoppedProcess_eq_of_ge hlt.le]
      have hτ_le : ((τ ω).untopA : WithTop ℝ≥0) ≤ T := by
        cases hτ : τ ω with
        | top => exact absurd (hτ ▸ le_top : (t : WithTop ℝ≥0) ≤ τ ω) hle
        | coe u =>
          rw [show (u : WithTop ℝ≥0).untopA = u from rfl, ← hτ]
          exact inf_le_right
      exact hX_le (WithTop.coe_le_coe.mp hτ_le)
  · rw [show χ ω = 0 from ite_eq_right_iff.mpr fun hc ↦ absurd hc h0, zero_smul, norm_zero]
    exact (norm_nonneg (X 0 ω)).trans (hX_le bot_le)

/-- Every Euclidean coordinate `IsMultiItoProcess` has finite `L²` norm `ω ↦ ‖X s ω‖`. -/
lemma memLp_norm_euclidean {n : ℕ}
    {X : ℝ≥0 → MultiWienerSpace (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ : MultiWienerSpace (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a : ℝ≥0 → MultiWienerSpace (Fin n) → EuclideanSpace ℝ (Fin n)}
    {b : Fin n → Fin n → ℝ≥0 → MultiWienerSpace (Fin n) → ℝ}
    (hX_ito : ∀ i : Fin n, IsMultiItoProcess (multiWienerFiltration (Fin n))
      (multiWienerCoord (κ := Fin n)) (multiWienerMeasure (Fin n))
      (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
      (fun s ω ↦ X s ω i) (fun ω ↦ X₀ ω i)
      (fun s ω ↦ a s ω i) (b i)) (s : ℝ≥0) :
    MemLp (fun ω ↦ ‖X s ω‖) 2 (multiWienerMeasure (Fin n)) := by
  let P := multiWienerMeasure (Fin n)
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hsum : X s = fun ω ↦ ∑ i : Fin n, (X s ω i) • e i :=
    funext fun ω ↦ eq_sum_basisFun (X s ω)
  have haesm_X : AEStronglyMeasurable (X s) P := by
    rw [hsum]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      ((hX_ito i).memLp_X s).aestronglyMeasurable.smul_const (e i)
  have haesm : AEStronglyMeasurable (fun ω ↦ ‖X s ω‖) P :=
    continuous_norm.comp_aestronglyMeasurable haesm_X
  refine (memLp_finsetSum Finset.univ fun i _ ↦ ((hX_ito i).memLp_X s).abs).mono haesm
    (.of_forall fun ω ↦ ?_)
  change ‖‖X s ω‖‖ ≤ ‖∑ i : Fin n, |X s ω i|‖
  rw [Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  calc ‖X s ω‖
      = ‖∑ i : Fin n, (X s ω i) • e i‖ := by rw [← eq_sum_basisFun (X s ω)]
    _ ≤ ∑ i : Fin n, ‖(X s ω i) • e i‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, |X s ω i| := Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, e.norm_eq_one i, mul_one]

/-- Any `AEStronglyMeasurable` observable bounded by `C * (1 + ‖X s ω‖ ^ 2)` is integrable. -/
lemma integrable_quad_growth {n : ℕ}
    {X : ℝ≥0 → MultiWienerSpace (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ : MultiWienerSpace (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a : ℝ≥0 → MultiWienerSpace (Fin n) → EuclideanSpace ℝ (Fin n)}
    {b : Fin n → Fin n → ℝ≥0 → MultiWienerSpace (Fin n) → ℝ}
    (hX_ito : ∀ i : Fin n, IsMultiItoProcess (multiWienerFiltration (Fin n))
      (multiWienerCoord (κ := Fin n)) (multiWienerMeasure (Fin n))
      (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
      (fun s ω ↦ X s ω i) (fun ω ↦ X₀ ω i)
      (fun s ω ↦ a s ω i) (b i)) (s : ℝ≥0)
    {g : MultiWienerSpace (Fin n) →
      ℝ} (hg_meas : AEStronglyMeasurable g (multiWienerMeasure (Fin n)))
    {C : ℝ} (hg_le : ∀ ω, |g ω| ≤ C * (1 + ‖X s ω‖ ^ 2)) :
    Integrable g (multiWienerMeasure (Fin n)) :=
  (((integrable_const 1).add (memLp_norm_euclidean hX_ito s).integrable_sq).const_mul C).mono'
    hg_meas (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_le ω)

/-- Joint measurability of `(t, ω) ↦ X t ω` on `ℝ≥0 × MultiWienerSpace (Fin n)`. -/
lemma measurable_uncurry_X {n : ℕ}
    {X : ℝ≥0 → MultiWienerSpace (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ : MultiWienerSpace (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a : ℝ≥0 → MultiWienerSpace (Fin n) → EuclideanSpace ℝ (Fin n)}
    {b : Fin n → Fin n → ℝ≥0 → MultiWienerSpace (Fin n) → ℝ}
    (hX_ito : ∀ i : Fin n, IsMultiItoProcess (multiWienerFiltration (Fin n))
      (multiWienerCoord (κ := Fin n)) (multiWienerMeasure (Fin n))
      (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
      (fun s ω ↦ X s ω i) (fun ω ↦ X₀ ω i)
      (fun s ω ↦ a s ω i) (b i)) :
    Measurable (Function.uncurry X) := by
  let ℱ := multiWienerFiltration (Fin n)
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hsum : Function.uncurry X = fun p ↦ ∑ i : Fin n, (X p.1 p.2 i) • e i :=
    funext fun p ↦ eq_sum_basisFun (X p.1 p.2)
  rw [hsum]
  exact Finset.measurable_fun_sum Finset.univ fun i _ ↦
    ((hX_ito i).isStronglyPredictable_X.mono ℱ.predictable_le_prod).measurable.smul_const (e i)

/-- Quadratic growth bound for the Itô generator $\partial_t F + \langle \nabla F, \mu \rangle +
\frac{1}{2}\Delta F$ from bounds on $F, \partial_t F, \nabla F, \Delta F$, and $\mu$. -/
lemma ito_drift_quad_bound {n : ℕ} {C Cmu : ℝ} (hC : 0 ≤ C) (hCmu : 0 ≤ Cmu)
    {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {mu : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {s : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hF : |F s x| ≤ C * (1 + ‖x‖ ^ 2))
    (hFt : |deriv (fun r ↦ F r x) s| ≤ C * (1 + ‖x‖ ^ 2))
    (hFg : ‖∇ (F s) x‖ ≤ C * (1 + ‖x‖))
    (hFl : |Δ (F s) x| ≤ C * (1 + ‖x‖ ^ 2))
    (hmu : ‖mu s x‖ ≤ Cmu * (1 + ‖x‖)) :
    let K : ℝ := 2 * C + 2 * C * Cmu + 1
    0 ≤ K ∧ |F s x| ≤ K * (1 + ‖x‖ ^ 2) ∧ |deriv (fun r ↦ F r x) s| ≤ K * (1 + ‖x‖ ^ 2) ∧
      |deriv (fun r ↦ F r x) s + ⟪∇ (F s) x, mu s x⟫_ℝ + (1 / 2 : ℝ) * Δ (F s) x| ≤
        K * (1 + ‖x‖ ^ 2) := by
  intro K
  have hK : 0 ≤ K := by positivity
  have h1x : (1 + ‖x‖) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg (‖x‖ - 1)]
  have hin : |⟪∇ (F s) x, mu s x⟫_ℝ| ≤ 2 * C * Cmu * (1 + ‖x‖ ^ 2) :=
    (abs_real_inner_le_norm _ _).trans <| calc
      ‖∇ (F s) x‖ * ‖mu s x‖
        ≤ (C * (1 + ‖x‖)) * (Cmu * (1 + ‖x‖)) := mul_le_mul hFg hmu (norm_nonneg _) (by positivity)
      _ = C * Cmu * (1 + ‖x‖) ^ 2 := by ring
      _ ≤ C * Cmu * (2 * (1 + ‖x‖ ^ 2)) := mul_le_mul_of_nonneg_left h1x (by positivity)
      _ = 2 * C * Cmu * (1 + ‖x‖ ^ 2) := by ring
  have hCK : C ≤ K := by dsimp [K]; nlinarith [mul_nonneg hC hCmu]
  refine ⟨hK, hF.trans (mul_le_mul_of_nonneg_right hCK (by positivity)),
    hFt.trans (mul_le_mul_of_nonneg_right hCK (by positivity)), ?_⟩
  have htri : |deriv (fun r ↦ F r x) s + ⟪∇ (F s) x, mu s x⟫_ℝ + (1 / 2 : ℝ) * Δ (F s) x| ≤
      |deriv (fun r ↦ F r x) s| + |⟪∇ (F s) x, mu s x⟫_ℝ| + (1 / 2 : ℝ) * |Δ (F s) x| := by
    have h1 := abs_add_le (deriv (fun r ↦ F r x) s +
      ⟪∇ (F s) x, mu s x⟫_ℝ) ((1 / 2 : ℝ) * Δ (F s) x)
    have h2 := abs_add_le (deriv (fun r ↦ F r x) s) ⟪∇ (F s) x, mu s x⟫_ℝ
    have h3 : |(1 / 2 : ℝ) * Δ (F s) x| = (1 / 2 : ℝ) * |Δ (F s) x| := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
    linarith
  calc |deriv (fun r ↦ F r x) s + ⟪∇ (F s) x, mu s x⟫_ℝ + (1 / 2 : ℝ) * Δ (F s) x|
      ≤ |deriv (fun r ↦ F r x) s| + |⟪∇ (F s) x, mu s x⟫_ℝ| + (1 / 2 : ℝ) * |Δ (F s) x| := htri
    _ ≤ C * (1 + ‖x‖ ^ 2) + 2 * C * Cmu * (1 + ‖x‖ ^ 2) + (1 / 2 : ℝ) * (C * (1 + ‖x‖ ^ 2)) :=
        add_le_add (add_le_add hFt hin) (mul_le_mul_of_nonneg_left hFl (by norm_num))
    _ ≤ K * (1 + ‖x‖ ^ 2) := by dsimp [K]; nlinarith [mul_nonneg hC hCmu, sq_nonneg ‖x‖]

/-- Joint measurability of `(s, ω) ↦ (∂_t F + ⟨∇ F, μ⟩ + (1/2) Δ F)(s, X s ω)`. -/
lemma measurable_ito_drift_op {n : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : ℝ≥0 → MultiWienerSpace (Fin n) → EuclideanSpace ℝ (Fin n)}
    {mu : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiff ℝ 2
      (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ F (y 0) (WithLp.toLp 2 (Fin.tail y))))
    (hX_meas : Measurable (Function.uncurry X))
    (hmu_meas : Measurable (Function.uncurry mu)) :
    Measurable (fun p : ℝ≥0 × MultiWienerSpace (Fin n) ↦
      deriv (fun r ↦ F r (X p.1 p.2)) (p.1 : ℝ) +
        ⟪∇ (F (p.1 : ℝ)) (X p.1 p.2), mu (p.1 : ℝ) (X p.1 p.2)⟫_ℝ +
        (1 / 2 : ℝ) * Δ (F (p.1 : ℝ)) (X p.1 p.2)) := by
  let Φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦ F (y 0) (WithLp.toLp 2 (Fin.tail y))
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have heq : (fun p : ℝ≥0 × MultiWienerSpace (Fin n) ↦
        deriv (fun r ↦ F r (X p.1 p.2)) (p.1 : ℝ) +
          ⟪∇ (F (p.1 : ℝ)) (X p.1 p.2), mu (p.1 : ℝ) (X p.1 p.2)⟫_ℝ +
          (1 / 2 : ℝ) * Δ (F (p.1 : ℝ)) (X p.1 p.2)) =
      fun p : ℝ≥0 × MultiWienerSpace (Fin n) ↦
        ⟪gradient Φ (spacetimeVec n (p.1 : ℝ) (X p.1 p.2)),
          spacetimeVec n 1 (mu (p.1 : ℝ) (X p.1 p.2))⟫_ℝ +
        (1 / 2 : ℝ) * ∑ k : Fin n, fderiv ℝ (fderiv ℝ Φ) (spacetimeVec n (p.1 : ℝ) (X p.1 p.2))
          (spacetimeVec n 0 (e k)) (spacetimeVec n 0 (e k)) :=
    funext fun p ↦ (spacetime_ito_drift_eq hΦ (p.1 : ℝ) (X p.1 p.2) (mu (p.1 : ℝ) (X p.1 p.2))).symm
  rw [heq]
  have hY_meas : Measurable (fun p : ℝ≥0 × MultiWienerSpace (Fin n) ↦
      spacetimeVec n (p.1 : ℝ) (X p.1 p.2)) :=
    (spacetimeVecCLM n).continuous.measurable.comp
      ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk hX_meas)
  have hmuY_meas : Measurable (fun p : ℝ≥0 × MultiWienerSpace (Fin n) ↦
      spacetimeVec n 1 (mu (p.1 : ℝ) (X p.1 p.2))) :=
    (spacetimeVecCLM n).continuous.measurable.comp
      (measurable_const.prodMk (hmu_meas.comp
        ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk hX_meas)))
  have hgrad_cont : Continuous (gradient Φ) := (hΦ.gradient_right (m := 1) (by norm_num)).continuous
  have hhess_cont : Continuous (fderiv ℝ (fderiv ℝ Φ)) :=
    ((hΦ.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  refine Measurable.add
    (continuous_inner.measurable.comp ((hgrad_cont.measurable.comp hY_meas).prodMk hmuY_meas))
    (measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun k _ ↦ ?_))
  have h1 : Measurable (fun p : ℝ≥0 × MultiWienerSpace (Fin n) ↦
      fderiv ℝ (fderiv ℝ Φ) (spacetimeVec n (p.1 : ℝ) (X p.1 p.2)) (spacetimeVec n 0 (e k))) :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
      (spacetimeVec n 0 (e k))).continuous.measurable.comp (hhess_cont.measurable.comp hY_meas)
  exact (ContinuousLinearMap.apply ℝ ℝ (spacetimeVec n 0 (e k))).continuous.measurable.comp h1

/-- Integrability on `Set.Ioc 0 T` of `s ↦ ∫ ω, L s ω ∂P` for a jointly measurable process
`L` bounded by `K * (1 + ‖X s ω‖ ^ 2)`. -/
lemma integrableOn_ito_drift_op {n : ℕ}
    {X : ℝ≥0 → MultiWienerSpace (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ : MultiWienerSpace (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a : ℝ≥0 → MultiWienerSpace (Fin n) → EuclideanSpace ℝ (Fin n)}
    {b : Fin n → Fin n → ℝ≥0 → MultiWienerSpace (Fin n) → ℝ}
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    (hX_ito : ∀ i : Fin n, IsMultiItoProcess (multiWienerFiltration (Fin n))
      (multiWienerCoord (κ := Fin n)) (multiWienerMeasure (Fin n))
      (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
      (fun s ω ↦ X s ω i) (fun ω ↦ X₀ ω i) (fun s ω ↦ a s ω i) (b i))
    (T : ℝ≥0) {L : ℝ≥0 → MultiWienerSpace (Fin n) → ℝ}
    (hL_meas : Measurable (Function.uncurry L)) {K : ℝ} (hK : 0 ≤ K)
    (hL_bound : ∀ s ≤ T, ∀ ω, |L s ω| ≤ K * (1 + ‖X s ω‖ ^ 2)) :
    IntegrableOn (fun s ↦ ∫ ω, L s ω ∂(multiWienerMeasure (Fin n))) (Set.Ioc 0 T) nnvolume := by
  let P := multiWienerMeasure (Fin n)
  let M_X : MultiWienerSpace (Fin n) → ℝ :=
    fun ω ↦ ∑ j : Fin n, sSup ((fun r ↦ |X r ω j|) '' Set.Icc 0 T)
  have hcW (k : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t ↦ multiWienerCoord k t ω) :=
    .of_forall (continuous_multiWienerCoord k)
  have hdom_int : Integrable (fun ω ↦ K * (1 + (M_X ω) ^ 2)) P :=
    ((integrable_const 1).add (memLp_finsetSum Finset.univ fun j _ ↦
      (hX_ito j).memLp_sSup_abs_Icc hcW T).integrable_sq).const_mul K
  have hX_dom {s : ℝ≥0} (hs : s ≤ T) (ω : MultiWienerSpace (Fin n)) : ‖X s ω‖ ≤ M_X ω := by
    have h1 := (norm_stopped_truncated_le_sSup hX_cont 1 T s ω).1
    rwa [min_eq_left hs] at h1
  refine IntegrableOn.of_bound (by simp [nnvolume_Ioc])
    (hL_meas.stronglyMeasurable.integral_prod_right.aestronglyMeasurable.restrict)
    (∫ ω, K * (1 + (M_X ω) ^ 2) ∂P) ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (.of_forall fun _ ↦ abs_nonneg _) hdom_int (.of_forall fun ω ↦ ?_))
  refine (hL_bound s hs.2 ω).trans (mul_le_mul_of_nonneg_left ?_ hK)
  have hsq : ‖X s ω‖ ^ 2 ≤ (M_X ω) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (X s ω), hX_dom hs.2 ω]) (hX_dom hs.2 ω)
  linarith

/-- Splits a `TauCeti.nnvolume` set integral over `Set.Ioc 0 T₁` at `T₀ ≤ T₁`. -/
lemma setIntegral_Ioc_split {f : ℝ≥0 → ℝ} {T₀ T₁ : ℝ≥0} (hT₀₁ : T₀ ≤ T₁)
    (hf : IntegrableOn f (Set.Ioc 0 T₁) nnvolume) :
    (∫ s in Set.Ioc 0 T₁, f s ∂nnvolume) =
      (∫ s in Set.Ioc 0 T₀, f s ∂nnvolume) + ∫ s in Set.Ioc T₀ T₁, f s ∂nnvolume := by
  have hunion : Set.Ioc 0 T₀ ∪ Set.Ioc T₀ T₁ = Set.Ioc 0 T₁ := by
    ext x
    simp only [Set.mem_union, Set.mem_Ioc]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans hT₀₁⟩
      · exact ⟨(bot_le : (0 : ℝ≥0) ≤ T₀).trans_lt h1, h2⟩
    · rintro ⟨h1, h2⟩
      rcases le_or_gt x T₀ with hx | hx
      · exact Or.inl ⟨h1, hx⟩
      · exact Or.inr ⟨hx, h2⟩
  have hdisj : Disjoint (Set.Ioc 0 T₀) (Set.Ioc T₀ T₁) :=
    Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ not_lt_of_ge h1.2 h2.1
  rw [← hunion]
  exact setIntegral_union hdisj measurableSet_Ioc
    (hf.mono_set (Set.Ioc_subset_Ioc_right hT₀₁))
    (hf.mono_set (Set.Ioc_subset_Ioc_left (bot_le : (0 : ℝ≥0) ≤ T₀)))

/-- **Spacetime $C^2$ Itô expectation identity on `MultiWienerSpace (Fin n)`**: if $X$ solves
$\mathrm{d}X_t = \mu_t(X_t)\,\mathrm{d}t + \mathrm{d}W_t$ coordinatewise as `IsMultiItoProcess`
with locally bounded drift $\mu$, and $F$ is spacetime $C^2$ with quadratic growth bounds on
$[0, T]$, then
$$\mathbb{E}[F(T, X_T)] = \mathbb{E}[F(0, X_0)] + \int_0^T \mathbb{E}\!\left[
\partial_t F(s, X_s) + \langle \nabla F(s, X_s), \mu_s(X_s) \rangle +
\frac{1}{2}\Delta F(s, X_s)\right]\mathrm{d}s.$$ -/
theorem ito_expectation_of_isMultiItoProcess {n : ℕ}
    {X : ℝ≥0 → MultiWienerSpace (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X₀ : MultiWienerSpace (Fin n) → EuclideanSpace ℝ (Fin n)}
    {mu : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    (hX_ito : ∀ i : Fin n, IsMultiItoProcess (multiWienerFiltration (Fin n))
      (multiWienerCoord (κ := Fin n)) (multiWienerMeasure (Fin n))
      (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
      (fun s ω ↦ X s ω i) (fun ω ↦ X₀ ω i)
      (fun s ω ↦ mu (s : ℝ) (X s ω) i) (fun k _ _ ↦ if k = i then 1 else 0))
    (T : ℝ≥0)
    (hmu_bdd : ∀ R : ℝ, 0 < R → ∃ M : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ R → ‖mu s x‖ ≤ M)
    (F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hΦ : ContDiff ℝ 2
      (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ F (y 0) (WithLp.toLp 2 (Fin.tail y))))
    (hF_growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ x : EuclideanSpace ℝ (Fin n),
        |F s x| ≤ C * (1 + ‖x‖ ^ 2) ∧
        |deriv (fun r ↦ F r x) s| ≤ C * (1 + ‖x‖ ^ 2) ∧
        |deriv (fun r ↦ F r x) s + ⟪∇ (F s) x, mu s x⟫_ℝ + (1 / 2 : ℝ) * Δ (F s) x| ≤
          C * (1 + ‖x‖ ^ 2)) :
    let P := multiWienerMeasure (Fin n)
    (∫ ω, F (T : ℝ) (X T ω) ∂P) =
      (∫ ω, F 0 (X 0 ω) ∂P) +
        ∫ s in Set.Ioc 0 T, (∫ ω, (deriv (fun r ↦ F r (X s ω)) (s : ℝ) +
          ⟪∇ (F (s : ℝ)) (X s ω), mu (s : ℝ) (X s ω)⟫_ℝ +
          (1 / 2 : ℝ) * Δ (F (s : ℝ)) (X s ω)) ∂P) ∂nnvolume := by
  intro P
  obtain ⟨C, hC, hFg⟩ := hF_growth
  let ℱ := multiWienerFiltration (Fin n)
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let Φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦ F (y 0) (WithLp.toLp 2 (Fin.tail y))
  have hcW (k : Fin n) : ∀ᵐ ω ∂P, Continuous (fun t ↦ multiWienerCoord k t ω) :=
    .of_forall (continuous_multiWienerCoord k)
  have hX_sp : ∀ t, StronglyMeasurable[ℱ t] (X t) := fun t ↦ by
    rw [show X t = fun ω ↦ ∑ i : Fin n, (X t ω i) • e i from funext fun ω ↦ eq_sum_basisFun (X t ω)]
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      ((hX_ito i).isStronglyPredictable_X.stronglyAdapted t).smul_const (e i)
  have hX_adapt : Adapted ℱ X := fun t ↦ (hX_sp t).measurable
  have hX0_sm : StronglyMeasurable[ℱ 0] (X 0) := hX_sp 0
  have hX_loc (i : Fin n) := isMultiLocalItoProcess_of_isMultiItoProcess (hX_ito i)
  let τ (m : ℕ) : MultiWienerSpace (Fin n) → WithTop ℝ≥0 :=
    (hittingAfter X {x : EuclideanSpace ℝ (Fin n) | (m + 1 : ℝ) ≤ ‖x‖} 0) ⊓
      (fun _ ↦ (T : WithTop ℝ≥0))
  let χ (m : ℕ) (ω : MultiWienerSpace (Fin n)) : ℝ := if ‖X 0 ω‖ < (m + 1 : ℝ) then 1 else 0
  let Z (m : ℕ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin n)) : EuclideanSpace ℝ (Fin n) :=
    χ m ω • stoppedProcess X (τ m) t ω
  let Y (m : ℕ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
    spacetimeVec n (t : ℝ) (Z m t ω)
  let Y₀ (m : ℕ) (ω : MultiWienerSpace (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
    spacetimeVec n 0 (χ m ω • X 0 ω)
  let aY (m : ℕ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
    spacetimeVec n 1
      (if ‖X 0 ω‖ < (m + 1 : ℝ) ∧ (t : WithTop ℝ≥0) ≤ τ m ω then mu (t : ℝ) (X t ω) else 0)
  let bY (m : ℕ) (k : Fin n) (t : ℝ≥0) (ω : MultiWienerSpace (Fin n)) :
      EuclideanSpace ℝ (Fin (n + 1)) :=
    spacetimeVec n 0 (if ‖X 0 ω‖ < (m + 1 : ℝ) ∧ (t : WithTop ℝ≥0) ≤ τ m ω then e k else 0)
  let drift_m (m : ℕ) (t : ℝ≥0) (ω : MultiWienerSpace (Fin n)) : ℝ :=
    ⟪gradient Φ (Y m t ω), aY m t ω⟫_ℝ +
      (1 / 2 : ℝ) * ∑ k : Fin n, fderiv ℝ (fderiv ℝ Φ) (Y m t ω) (bY m k t ω) (bY m k t ω)
  have hΦY (m : ℕ) : IsBoundedMultiItoProcess
      (fun t ω ↦ Φ (Y m t ω)) (fun ω ↦ Φ (Y₀ m ω)) (drift_m m)
      (fun k t ω ↦ ⟪gradient Φ (Y m t ω), bY m k t ω⟫_ℝ) := by
    let R : ℝ := (m + 1 : ℝ)
    have hR : 0 < R := by positivity
    have hτR : IsStoppingTime ℱ (τ m) :=
      (hX_adapt.isStoppingTime_hittingAfter_of_isClosed hX_cont
        (isClosed_le continuous_const continuous_norm) 0).min (isStoppingTime_const ℱ T)
    have hχR_sm : StronglyMeasurable[ℱ 0] (χ m) :=
      StronglyMeasurable.ite (measurableSet_lt (continuous_norm.measurable.comp hX0_sm.measurable)
        measurable_const) stronglyMeasurable_const stronglyMeasurable_const
    have hχR_pred : IsStronglyPredictable ℱ (fun _ ω ↦ χ m ω) :=
      StronglyAdapted.isStronglyPredictable_of_continuous
        (fun _ ↦ hχR_sm.mono (ℱ.mono bot_le)) (fun _ ↦ continuous_const)
    have hχR_bdd : ∀ ω, |χ m ω| ≤ 1 := fun ω ↦ by dsimp only [χ]; split_ifs <;> norm_num
    have hZ_coord (i : Fin n) : IsBoundedMultiItoProcess
        (fun t ω ↦ Z m t ω i) (fun ω ↦ χ m ω * X 0 ω i)
        (fun t ω ↦ if ‖X 0 ω‖ < R ∧ (t : WithTop ℝ≥0) ≤ τ m ω then mu (t : ℝ) (X t ω) i else 0)
        (fun k t ω ↦
          if ‖X 0 ω‖ < R ∧ (t : WithTop ℝ≥0) ≤ τ m ω then (if k = i then 1 else 0) else 0) := by
      have hstop := (hX_loc i).stoppedProcess hτR
      have hZ_eq : (fun t ω ↦ Z m t ω i) =
          fun t ω ↦ χ m ω * stoppedProcess (fun s ω ↦ X s ω i) (τ m) t ω := by
        ext t ω
        have hsp : stoppedProcess X (τ m) t ω i =
            stoppedProcess (fun s ω ↦ X s ω i) (τ m) t ω := by
          by_cases hle : (t : WithTop ℝ≥0) ≤ τ m ω
          · simp [stoppedProcess_eq_of_le hle]
          · simp [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]
        simp [Z, hsp]
      have hdrift_eq : (fun (t : ℝ≥0) ω ↦
            if ‖X 0 ω‖ < R ∧ (t : WithTop ℝ≥0) ≤ τ m ω then mu (t : ℝ) (X t ω) i else 0) =
          fun (t : ℝ≥0) ω ↦
            χ m ω * (if (t : WithTop ℝ≥0) ≤ τ m ω then mu (t : ℝ) (X t ω) i else 0) := by
        ext t ω; dsimp only [χ, R]; split_ifs <;> simp_all
      have hdiff_eq (k : Fin n) : (fun (t : ℝ≥0) ω ↦
            if ‖X 0 ω‖ < R ∧ (t : WithTop ℝ≥0) ≤ τ m ω then (if k = i then (1 : ℝ) else 0) else 0) =
          fun (t : ℝ≥0) ω ↦
            χ m ω * (if (t : WithTop ℝ≥0) ≤ τ m ω then (if k = i then (1 : ℝ) else 0) else 0) := by
        ext t ω; dsimp only [χ, R]; split_ifs <;> simp_all
      rw [hZ_eq, hdrift_eq]
      have hdiff_eq' : (fun k (t : ℝ≥0) ω ↦
            if ‖X 0 ω‖ < R ∧ (t : WithTop ℝ≥0) ≤ τ m ω then (if k = i then (1 : ℝ) else 0) else 0) =
          fun k (t : ℝ≥0) ω ↦
            χ m ω * (if (t : WithTop ℝ≥0) ≤ τ m ω then (if k = i then (1 : ℝ) else 0) else 0) :=
        funext hdiff_eq
      rw [hdiff_eq']
      refine ⟨hχR_pred.mul hstop.isStronglyPredictable_X,
        hstop.ae_continuous_X.mono fun _ hc ↦ continuous_const.mul hc,
        fun _ ↦ ⟨R, fun t _ ω ↦ ?_⟩,
        hχR_pred.mul hstop.isStronglyPredictable_drift, fun _ ↦ ?_,
        fun k ↦ hχR_pred.mul (hstop.locallyBrownianIntegrable_diff k).isStronglyPredictable,
        fun _ ↦ ⟨1, fun k t _ ω ↦ ?_⟩, fun t ↦ ?_⟩
      · rw [← congrFun (congrFun hZ_eq t) ω]
        exact (PiLp.norm_apply_le (Z m t ω) i).trans
          (norm_stopped_truncated_le hX_cont hR T t ω)
      · obtain ⟨M, hM⟩ := hmu_bdd R hR
        refine ⟨max 0 M, fun t _ ω ↦ ?_⟩
        rw [← congrFun (congrFun hdrift_eq t) ω]
        by_cases hcond : ‖X 0 ω‖ < R ∧ (t : WithTop ℝ≥0) ≤ τ m ω
        · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hcond hc)]
          have hXt_le : ‖X t ω‖ ≤ R := by
            have h1 := norm_stopped_truncated_le hX_cont hR T t ω (X := X)
            dsimp only at h1
            have hχ1 : (if ‖X 0 ω‖ < R then (1 : ℝ) else 0) = 1 :=
              ite_eq_left_iff.mpr fun hc ↦ absurd hcond.1 hc
            have hτ_eq : (hittingAfter X {x | R ≤ ‖x‖} 0 ⊓ fun _ ↦ (T : WithTop ℝ≥0)) = τ m := rfl
            rw [hχ1, one_smul, hτ_eq, stoppedProcess_eq_of_le hcond.2] at h1
            exact h1
          have ht_le_T : t ≤ T := WithTop.coe_le_coe.mp (hcond.2.trans inf_le_right)
          exact ((PiLp.norm_apply_le (mu (t : ℝ) (X t ω)) i).trans
            (hM (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht_le_T⟩ (X t ω) hXt_le)).trans
            (le_max_right 0 M)
        · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hcond), abs_zero]; exact le_max_left 0 M
      · dsimp only [χ]; split_ifs <;> norm_num
      · have hb_bi (k : Fin n) : BrownianIntegrable ℱ P
            (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ m ω then (if k = i then (1 : ℝ) else 0) else 0) :=
          brownianIntegrable_of_local_bound
            (hstop.locallyBrownianIntegrable_diff k).isStronglyPredictable
            fun _ ↦ ⟨1, fun s _ ω ↦ by split_ifs <;> norm_num⟩
        have hdiff_bi (k : Fin n) : BrownianIntegrable ℱ P
            (fun s ω ↦ χ m ω * if (s : WithTop ℝ≥0) ≤ τ m ω then
              (if k = i then (1 : ℝ) else 0) else 0) :=
          brownianIntegrable_of_local_bound
            (hχR_pred.mul (hstop.locallyBrownianIntegrable_diff k).isStronglyPredictable)
            fun _ ↦ ⟨1, fun s _ ω ↦ by dsimp only [χ]; split_ifs <;> norm_num⟩
        have hmul_ito (k : Fin n) := itoIntegral_mul_zero_ae_eq
          (isFilteredPreBrownianReal_multiWienerCoord k) (hcW k) (hb_bi k) hχR_sm hχR_bdd t
        filter_upwards [hstop.eq_indist.ae_eq_eval t, (hX_loc i).zero_ae_eq,
          (multiWienerLocalItoIntegral_eq_multiItoIntegral hb_bi).ae_eq_eval t,
          (multiWienerLocalItoIntegral_eq_multiItoIntegral hdiff_bi).ae_eq_eval t,
          ae_all_iff.mpr hmul_ito, hstop.ae_integrableOn_drift.mono fun ω hω ↦ hω t] with
          ω hst h0 hmi1 hmi2 hmul _
        have hsum_ito : multiItoIntegral (fun k s ω' ↦
            χ m ω' * if (s : WithTop ℝ≥0) ≤ τ m ω' then (if k = i then (1 : ℝ) else 0) else 0)
            t ω =
            χ m ω * multiItoIntegral (fun k s ω' ↦
              if (s : WithTop ℝ≥0) ≤ τ m ω' then (if k = i then (1 : ℝ) else 0) else 0) t ω := by
          simp only [multiItoIntegral_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ hmul k
        have hint_mul : (∫ s in Set.Ioc 0 t,
            χ m ω * (if (s : WithTop ℝ≥0) ≤ τ m ω then mu (s : ℝ) (X s ω) i else 0) ∂nnvolume) =
            χ m ω * ∫ s in Set.Ioc 0 t,
              (if (s : WithTop ℝ≥0) ≤ τ m ω then mu (s : ℝ) (X s ω) i else 0) ∂nnvolume :=
          integral_const_mul _ _
        have h_rhs : χ m ω * (X 0 ω).ofLp i +
            (∫ s in Set.Ioc 0 t,
              χ m ω * if (s : WithTop ℝ≥0) ≤
                τ m ω then (mu (s : ℝ) (X s ω)).ofLp i else 0 ∂nnvolume) +
            multiItoIntegral (fun k s ω' ↦
              χ m ω' * if (s : WithTop ℝ≥0) ≤ τ m ω' then if k = i then (1 : ℝ) else 0 else 0)
              t ω =
            χ m ω * stoppedProcess (fun s ω ↦ (X s ω).ofLp i) (τ m) t ω := by
          rw [hsum_ito, ← hmi1, hint_mul, h0, hst]
          ring
        exact h_rhs.symm
    have hY_coord : ∀ j : Fin (n + 1), IsBoundedMultiItoProcess
        (fun t ω ↦ Y m t ω j) (fun ω ↦ Y₀ m ω j)
        (fun t ω ↦ aY m t ω j) (fun k t ω ↦ bY m k t ω j) := fun j ↦ by
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simpa [Y, Y₀, aY, bY, spacetimeVec] using
          isBoundedMultiItoProcess_deterministic (κ := Fin n) id (fun _ ↦ 1)
            (fun x ↦ hasDerivAt_id x) continuous_const
      · have hZi := hZ_coord i
        have ha_eq : (fun (t : ℝ≥0) ω ↦ (aY m t ω).ofLp i.succ) =
            fun (t : ℝ≥0) ω ↦ if ‖X 0 ω‖ < R ∧ (t : WithTop ℝ≥0) ≤ τ m ω then
              (mu (t : ℝ) (X t ω)).ofLp i else 0 := funext₂ fun (t : ℝ≥0) ω ↦ by
          dsimp only [aY, spacetimeVec, R]
          by_cases hcond : ‖X 0 ω‖ < (m : ℝ) + 1 ∧ (t : WithTop ℝ≥0) ≤ τ m ω
          · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hcond hc)]
            rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hcond hc)]
            rfl
          · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hcond)]
            rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hcond)]
            rfl
        have hb_eq : (fun k (t : ℝ≥0) ω ↦ (bY m k t ω).ofLp i.succ) =
            fun k (t : ℝ≥0) ω ↦ if ‖X 0 ω‖ < R ∧ (t : WithTop ℝ≥0) ≤ τ m ω then
              (if k = i then (1 : ℝ) else 0) else 0 := funext₃ fun k (t : ℝ≥0) ω ↦ by
          dsimp only [bY, spacetimeVec, R]
          by_cases hcond : ‖X 0 ω‖ < (m : ℝ) + 1 ∧ (t : WithTop ℝ≥0) ≤ τ m ω
          · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hcond hc)]
            rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hcond hc)]
            simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.single, eq_comm]
          · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hcond)]
            rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hcond)]
            rfl
        rw [ha_eq, hb_eq]
        simpa [Y, Y₀, spacetimeVec] using hZi
    exact IsBoundedMultiItoProcess.comp_contDiff_euclidean hY_coord hΦ
  have hΦY_ito (m : ℕ) : IsMultiItoProcess ℱ (multiWienerCoord (κ := Fin n)) P
      (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
      (fun t ω ↦ Φ (Y m t ω)) (fun ω ↦ Φ (Y₀ m ω)) (drift_m m)
      (fun k t ω ↦ ⟪gradient Φ (Y m t ω), bY m k t ω⟫_ℝ) := by
    have hsm : StronglyMeasurable[ℱ 0] (fun ω ↦ Φ (Y₀ m ω)) := by
      have hχ_sm : StronglyMeasurable[ℱ 0] (χ m) :=
        StronglyMeasurable.ite (measurableSet_lt (continuous_norm.measurable.comp hX0_sm.measurable)
          measurable_const) stronglyMeasurable_const stronglyMeasurable_const
      exact hΦ.continuous.comp_stronglyMeasurable
        ((spacetimeVecCLM n).continuous.comp_stronglyMeasurable
          (stronglyMeasurable_const.prodMk (hχ_sm.smul hX0_sm)))
    exact (hΦY m).isMultiItoProcess hsm
  let M_X : MultiWienerSpace (Fin n) → ℝ :=
    fun ω ↦ ∑ i : Fin n, sSup ((fun r ↦ |X r ω i|) '' Set.Icc 0 T)
  have hdom_int : Integrable (fun ω ↦ C * (1 + (M_X ω) ^ 2)) P :=
    ((integrable_const 1).add (memLp_finsetSum Finset.univ fun i _ ↦
      (hX_ito i).memLp_sSup_abs_Icc hcW T).integrable_sq).const_mul C
  have hZ_dom (m : ℕ) (s : ℝ≥0) (ω : MultiWienerSpace (Fin n)) : ‖Z m s ω‖ ≤ M_X ω :=
    (norm_stopped_truncated_le_sSup hX_cont (m + 1 : ℝ) T s ω).2
  have hX_dom {s : ℝ≥0} (hs : s ≤ T) (ω : MultiWienerSpace (Fin n)) : ‖X s ω‖ ≤ M_X ω := by
    have h1 := (norm_stopped_truncated_le_sSup hX_cont 1 T s ω).1; rwa [min_eq_left hs] at h1
  have hdrift_dom (m : ℕ) {s : ℝ≥0} (hs : s ≤ T) (ω : MultiWienerSpace (Fin n)) :
      ‖drift_m m s ω‖ ≤ C * (1 + (M_X ω) ^ 2) := by
    rw [Real.norm_eq_abs]
    have hs_cc : (s : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩
    by_cases hcond : ‖X 0 ω‖ < (m + 1 : ℝ) ∧ (s : WithTop ℝ≥0) ≤ τ m ω
    · have hZs : Z m s ω = X s ω := by
        simp [Z, χ, ite_eq_left_iff.mpr (fun hc ↦ absurd hcond.1 hc),
          stoppedProcess_eq_of_le hcond.2]
      have ha_eq : aY m s ω = spacetimeVec n 1 (mu (s : ℝ) (X s ω)) := by
        dsimp only [aY]; rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hcond hc)]
      have hb_eq (k : Fin n) : bY m k s ω = spacetimeVec n 0 (e k) := by
        dsimp only [bY]; rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hcond hc)]
      have hYs : Y m s ω = spacetimeVec n (s : ℝ) (X s ω) := by
        dsimp only [Y]; rw [hZs]
      have hdr : drift_m m s ω = deriv (fun r ↦ F r (X s ω)) (s : ℝ) +
          ⟪∇ (F (s : ℝ)) (X s ω), mu (s : ℝ) (X s ω)⟫_ℝ + (1 / 2 : ℝ) * Δ (F (s : ℝ)) (X s ω) := by
        dsimp only [drift_m]; rw [hYs, ha_eq]; simp_rw [hb_eq]
        exact spacetime_ito_drift_eq hΦ (s : ℝ) (X s ω) (mu (s : ℝ) (X s ω))
      rw [hdr]
      refine (hFg (s : ℝ) hs_cc (X s ω)).2.2.trans (mul_le_mul_of_nonneg_left ?_ hC)
      have hsq : ‖X s ω‖ ^ 2 ≤ (M_X ω) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (X s ω), hX_dom hs ω]) (hX_dom hs ω)
      linarith
    · have ha_eq : aY m s ω = spacetimeVec n 1 0 := by
        dsimp only [aY]; rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hcond)]
      have hb_eq (k : Fin n) : bY m k s ω = 0 := by
        dsimp only [bY]; rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hcond)]
        exact PiLp.ext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
      have hdr : drift_m m s ω = deriv (fun r ↦ F r (Z m s ω)) (s : ℝ) := by
        dsimp only [drift_m]; rw [ha_eq]; simp_rw [hb_eq]
        simp only [map_zero, Finset.sum_const_zero, mul_zero, add_zero]
        exact spacetime_time_deriv_eq hΦ (s : ℝ) (Z m s ω)
      rw [hdr]
      refine (hFg (s : ℝ) hs_cc (Z m s ω)).2.1.trans (mul_le_mul_of_nonneg_left ?_ hC)
      have hsq : ‖Z m s ω‖ ^ 2 ≤ (M_X ω) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (Z m s ω), hZ_dom m s ω]) (hZ_dom m s ω)
      linarith
  have hev_large (ω : MultiWienerSpace (Fin n)) :
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ‖X 0 ω‖ < (m + 1 : ℝ) ∧ (T : WithTop ℝ≥0) ≤ τ m ω := by
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (M_X ω)
    refine ⟨m₀, fun m hm ↦ ?_⟩
    have hBm : M_X ω < (m + 1 : ℝ) := lt_of_lt_of_le hm₀ (by exact_mod_cast Nat.le_succ_of_le hm)
    refine ⟨(hX_dom bot_le ω).trans_lt hBm, le_inf ?_ le_rfl⟩
    rw [← not_lt, hittingAfter_lt_iff]
    rintro ⟨u, hu, hhit⟩
    have hu_le_T : u ≤ T := hu.2.le
    exact not_lt_of_ge hhit ((hX_dom hu_le_T ω).trans_lt hBm)
  have hlim_T : Tendsto (fun m ↦ ∫ ω, Φ (Y m T ω) ∂P) atTop (𝓝 (∫ ω, F (T : ℝ) (X T ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ C * (1 + (M_X ω) ^ 2))
      (fun m ↦ ((hΦY_ito m).memLp_X T).integrable one_le_two |>.aestronglyMeasurable)
      hdom_int (fun m ↦ .of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ ?_)
    · rw [Real.norm_eq_abs]
      have hΦ_eq : Φ (Y m T ω) = F (T : ℝ) (Z m T ω) := by
        dsimp only [Φ, Y, spacetimeVec]; congr 1
      rw [hΦ_eq]
      refine (hFg (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩ (Z m T ω)).1.trans
        (mul_le_mul_of_nonneg_left ?_ hC)
      have hsq : ‖Z m T ω‖ ^ 2 ≤ (M_X ω) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (Z m T ω), hZ_dom m T ω]) (hZ_dom m T ω)
      linarith
    · obtain ⟨m₀, hm₀⟩ := hev_large ω
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m₀, fun m hm ↦ ?_⟩)
      obtain ⟨h0, hle⟩ := hm₀ m hm
      dsimp only [Φ, Y, Z, χ, spacetimeVec]
      rw [ite_eq_left_iff.mpr (fun hc ↦ absurd h0 hc), one_smul, stoppedProcess_eq_of_le hle]
      congr 1
  have hlim_0 : Tendsto (fun m ↦ ∫ ω, Φ (Y₀ m ω) ∂P) atTop (𝓝 (∫ ω, F 0 (X 0 ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ C * (1 + (M_X ω) ^ 2))
      (fun m ↦ (hΦY_ito m).memLp_init.integrable one_le_two |>.aestronglyMeasurable)
      hdom_int (fun m ↦ .of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ ?_)
    · rw [Real.norm_eq_abs]
      have hΦ0_eq : Φ (Y₀ m ω) = F 0 (χ m ω • X 0 ω) := by
        dsimp only [Φ, Y₀, spacetimeVec]; congr 1
      rw [hΦ0_eq]
      have hχX_le : ‖χ m ω • X 0 ω‖ ≤ M_X ω := by
        have h1 := hZ_dom m 0 ω
        have hsp0 : stoppedProcess X (τ m) 0 ω = X 0 ω :=
          stoppedProcess_eq_of_le (bot_le : (0 : WithTop ℝ≥0) ≤ τ m ω)
        change ‖χ m ω • stoppedProcess X (τ m) 0 ω‖ ≤ M_X ω at h1
        rwa [hsp0] at h1
      refine (hFg 0 ⟨le_rfl, T.coe_nonneg⟩ (χ m ω • X 0 ω)).1.trans
        (mul_le_mul_of_nonneg_left ?_ hC)
      have hsq : ‖χ m ω • X 0 ω‖ ^ 2 ≤ (M_X ω) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (χ m ω • X 0 ω), hχX_le]) hχX_le
      linarith
    · obtain ⟨m₀, hm₀⟩ := hev_large ω
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m₀, fun m hm ↦ ?_⟩)
      dsimp only [Φ, Y₀, χ, spacetimeVec]
      rw [ite_eq_left_iff.mpr (fun hc ↦ absurd (hm₀ m hm).1 hc), one_smul]
      congr 1
  let L_F (s : ℝ≥0) (ω : MultiWienerSpace (Fin n)) : ℝ :=
    deriv (fun r ↦ F r (X s ω)) (s : ℝ) +
      ⟪∇ (F (s : ℝ)) (X s ω), mu (s : ℝ) (X s ω)⟫_ℝ + (1 / 2 : ℝ) * Δ (F (s : ℝ)) (X s ω)
  have hlim_s (s : ℝ≥0) (hs : s ∈ Set.Ioc 0 T) :
      Tendsto (fun m ↦ ∫ ω, drift_m m s ω ∂P) atTop (𝓝 (∫ ω, L_F s ω ∂P)) := by
    have haesm (m : ℕ) : AEStronglyMeasurable (drift_m m s) P :=
      (((hΦY m).isStronglyPredictable_drift.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ C * (1 + (M_X ω) ^ 2))
      haesm hdom_int (fun m ↦ .of_forall (hdrift_dom m hs.2)) (.of_forall fun ω ↦ ?_)
    obtain ⟨m₀, hm₀⟩ := hev_large ω
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m₀, fun m hm ↦ ?_⟩)
    obtain ⟨h0, hle⟩ := hm₀ m hm
    have hsle : (s : WithTop ℝ≥0) ≤ τ m ω := (WithTop.coe_le_coe.mpr hs.2).trans hle
    have hZs : Z m s ω = X s ω := by
      simp [Z, χ, ite_eq_left_iff.mpr (fun hc ↦ absurd h0 hc), stoppedProcess_eq_of_le hsle]
    have ha_eq : aY m s ω = spacetimeVec n 1 (mu (s : ℝ) (X s ω)) := by
      dsimp only [aY]; rw [ite_eq_left_iff.mpr (fun hc ↦ absurd (And.intro h0 hsle) hc)]
    have hb_eq (k : Fin n) : bY m k s ω = spacetimeVec n 0 (e k) := by
      dsimp only [bY]; rw [ite_eq_left_iff.mpr (fun hc ↦ absurd (And.intro h0 hsle) hc)]
    have hYs : Y m s ω = spacetimeVec n (s : ℝ) (X s ω) := by
      dsimp only [Y]; rw [hZs]
    dsimp only [drift_m, L_F]; rw [hYs, ha_eq]; simp_rw [hb_eq]
    exact (spacetime_ito_drift_eq hΦ (s : ℝ) (X s ω) (mu (s : ℝ) (X s ω))).symm
  have hlim_int : Tendsto (fun m ↦ ∫ s in Set.Ioc 0 T, (∫ ω, drift_m m s ω ∂P) ∂nnvolume) atTop
      (𝓝 (∫ s in Set.Ioc 0 T, (∫ ω, L_F s ω ∂P) ∂nnvolume)) := by
    have haesm (m : ℕ) :
        AEStronglyMeasurable (fun s ↦ ∫ ω, drift_m m s ω ∂P) (nnvolume.restrict (Set.Ioc 0 T)) :=
      ((hΦY m).isStronglyPredictable_drift.mono
        ℱ.predictable_le_prod).integral_prod_right.aestronglyMeasurable.restrict
    have hdom_ioc : Integrable (fun _ : ℝ≥0 ↦ ∫ ω, C * (1 + (M_X ω) ^ 2) ∂P)
        (nnvolume.restrict (Set.Ioc 0 T)) := by
      have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T)) :=
        ⟨by simp [nnvolume_Ioc]⟩
      exact integrable_const _
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ∫ ω, C * (1 + (M_X ω) ^ 2) ∂P)
      haesm hdom_ioc
      (fun m ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
      ((ae_restrict_mem measurableSet_Ioc).mono hlim_s)
    rw [Real.norm_eq_abs]
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (.of_forall fun _ ↦ abs_nonneg _) hdom_int (.of_forall fun ω ↦ ?_))
    simpa [Real.norm_eq_abs] using hdrift_dom m hs.2 ω
  exact tendsto_nhds_unique hlim_T
    ((hlim_0.add hlim_int).congr fun m ↦ ((hΦY_ito m).integral_eq hcW T).symm)

end StoppedExpectation

end Papers.arxiv_2605_00007
