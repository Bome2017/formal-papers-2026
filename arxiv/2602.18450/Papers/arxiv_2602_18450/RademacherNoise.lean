module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Bugra Kilictas, "Asymptotic
   Semantic Collapse in Hierarchical Optimization", arXiv:2602.18450 (v1),
   https://arxiv.org/abs/2602.18450. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Papers.arxiv_2602_18450.Model

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.ProductMeasure
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Rademacher Martingale Noise and Constant-Step Counterexamples

Constructs genuine i.i.d. Rademacher martingale-difference noise processes on both the scalar
product probability space `ℕ → Bool` and the multi-agent Euclidean space `EuclideanSpace ℝ (Fin d)`
over `ℕ → Fin N → Fin d → Bool`, and establishes constant-step counterexamples for
Eq. (3) and Theorem 1 of Faruk Alpay and Bugra Kilictas, *Asymptotic
Semantic Collapse in Hierarchical Optimization* (`arXiv:2602.18450v1`).

## Main declarations

* `Papers.arxiv_2602_18450.radBoolMeasure`, `Papers.arxiv_2602_18450.radSign`,
  `Papers.arxiv_2602_18450.integral_radSign_eq_zero`,
  `Papers.arxiv_2602_18450.abs_radSign_eq_one`: fair-coin probability measure on `Bool` and
  unit Rademacher sign.
* `Papers.arxiv_2602_18450.RadSpace1`, `Papers.arxiv_2602_18450.radProb1`,
  `Papers.arxiv_2602_18450.radFiltration1`, `Papers.arxiv_2602_18450.radNoise1`,
  `Papers.arxiv_2602_18450.isMartingaleDifference_radNoise1`,
  `Papers.arxiv_2602_18450.memLp_radNoise1`,
  `Papers.arxiv_2602_18450.radNoise1_norm_sq`,
  `Papers.arxiv_2602_18450.condExp_radNoise1_norm_sq_le`: scalar i.i.d. Rademacher
  martingale-difference process.
* `Papers.arxiv_2602_18450.constant_step_geodesicLog_rademacher_not_tendsto`,
  `Papers.arxiv_2602_18450.radProb1_constant_step_geodesicLog_rademacher_tendsto_eq_zero`,
  `Papers.arxiv_2602_18450.constant_step_riemannian_rademacher_not_tendsto`,
  `Papers.arxiv_2602_18450.radProb1_constant_step_riemannian_rademacher_tendsto_eq_zero`:
  pathwise and zero-probability counterexamples showing non-convergence on `ℝ` under constant
  step sizes.
* `Papers.arxiv_2602_18450.RadAgentSpace`, `Papers.arxiv_2602_18450.radAgentProb`,
  `Papers.arxiv_2602_18450.radAgentFiltration`, `Papers.arxiv_2602_18450.radAgentNoise`,
  `Papers.arxiv_2602_18450.isMartingaleDifference_radAgentNoise`,
  `Papers.arxiv_2602_18450.memLp_radAgentNoise`,
  `Papers.arxiv_2602_18450.norm_sq_radAgentNoise`,
  `Papers.arxiv_2602_18450.condExp_radAgentNoise_norm_sq_le`,
  `Papers.arxiv_2602_18450.radAgentNoise_ne_zero`: multi-agent Euclidean Rademacher
  martingale-difference process with nonvanishing variance `σ^2 = d`.

## Formalization notes

* Section 3.1 (Theorem 1 and Eq. (3)) of `arXiv:2602.18450v1` writes a
  constant step size `α` with i.i.d. finite-variance noise `{ξ_i^{(t)}}`, whereas the proof
  (Eqs. (13) and (16)) switches to diminishing Robbins–Monro step sizes `α_t` (`∑ α_t = ∞`,
  `∑ α_t^2 < ∞`) multiplying the noise. `constant_step_geodesicLog_rademacher_not_tendsto` and
  `constant_step_riemannian_rademacher_not_tendsto` refute almost-sure convergence under constant
  `α` using the genuine Rademacher process `radNoise1`.
-/

public section

open Filter Manifold MeasureTheory Optimization ProbabilityTheory Real Set TauCeti TauCeti.Manifold
open scoped ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2602_18450

/-! ### 1. Fair-Coin Measure on `Bool` and Rademacher Sign -/

section FairCoin

/-- Fair-coin probability measure on `Bool`, assigning mass `1 / 2` to `true` and `false`. -/
def radBoolMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

/-- Definitional unfolding of `radBoolMeasure`. -/
theorem radBoolMeasure_def :
    radBoolMeasure = (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false := by
  rfl

/-- `radBoolMeasure` is a probability measure on `Bool`. -/
instance isProbabilityMeasure_radBoolMeasure : IsProbabilityMeasure radBoolMeasure where
  measure_univ := by
    rw [radBoolMeasure_def]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

/-- Integral of a real-valued function on `Bool` against `radBoolMeasure`. -/
theorem integral_radBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂radBoolMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [radBoolMeasure_def, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv, smul_eq_mul]

/-- Rademacher sign function mapping `true ↦ 1` and `false ↦ -1`. -/
@[expose]
def radSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Definitional unfolding of `radSign`. -/
theorem radSign_def (b : Bool) : radSign b = if b then 1 else -1 := rfl

/-- Evaluation of `radSign` at `true`. -/
@[simp, grind =]
theorem radSign_true : radSign true = 1 := rfl

/-- Evaluation of `radSign` at `false`. -/
@[simp, grind =]
theorem radSign_false : radSign false = -1 := rfl

/-- `radSign` is measurable on `Bool`. -/
private lemma measurable_radSign : Measurable radSign :=
  @Measurable.of_discrete Bool ℝ ⊤ _ _ _

/-- The Rademacher sign has zero mean under `radBoolMeasure`. -/
theorem integral_radSign_eq_zero : ∫ b, radSign b ∂radBoolMeasure = 0 := by
  rw [integral_radBoolMeasure]
  norm_num [radSign]

/-- Every Rademacher sign has absolute value `1`. -/
@[simp, grind =]
theorem abs_radSign_eq_one (b : Bool) : |radSign b| = 1 := by
  cases b <;> simp

/-- Every Rademacher sign has square `1`. -/
@[simp, grind =]
theorem radSign_sq (b : Bool) : radSign b ^ 2 = 1 := by
  cases b <;> norm_num

end FairCoin

/-! ### 2. Scalar i.i.d. Rademacher Martingale-Difference Process -/

section ScalarRademacher

/-- Infinite product sample space `ℕ → Bool` for scalar i.i.d. Rademacher signs. -/
abbrev RadSpace1 : Type :=
  ℕ → Bool

/-- Product probability measure of i.i.d. fair coins on `RadSpace1`. -/
def radProb1 : Measure RadSpace1 :=
  Measure.infinitePi fun _ : ℕ ↦ radBoolMeasure

/-- Definitional unfolding of `radProb1`. -/
private lemma radProb1_def : radProb1 = Measure.infinitePi fun _ : ℕ ↦ radBoolMeasure := by
  rfl

/-- `radProb1` is a probability measure on `RadSpace1`. -/
instance isProbabilityMeasure_radProb1 : IsProbabilityMeasure radProb1 := by
  rw [radProb1_def]
  infer_instance

/-- Canonical discrete-time filtration on `RadSpace1`: `ℱ_0 = ⊥` and `ℱ_{n+1} = Filtration.piLE n`
generated by coordinates `0, ..., n`. -/
def radFiltration1 : Filtration ℕ (inferInstance : MeasurableSpace RadSpace1) where
  seq
    | 0 => ⊥
    | n + 1 => Filtration.piLE n
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ k =>
      cases j with
      | zero => omega
      | succ m => exact Filtration.piLE.mono (Nat.succ_le_succ_iff.mp hij)
  le'
    | 0 => bot_le
    | k + 1 => Filtration.piLE.le k

private lemma radFiltration1_zero : radFiltration1 0 = ⊥ := rfl

private lemma radFiltration1_succ (k : ℕ) : radFiltration1 (k + 1) = Filtration.piLE k := rfl

/-- Scalar i.i.d. Rademacher process `radNoise1 n ω = radSign (ω n)`. -/
@[expose]
def radNoise1 (n : ℕ) (ω : RadSpace1) : ℝ :=
  radSign (ω n)

/-- Definitional unfolding of `radNoise1`. -/
theorem radNoise1_def (n : ℕ) (ω : RadSpace1) : radNoise1 n ω = radSign (ω n) := rfl

/-- `radNoise1 n` is measurable with respect to the ambient σ-algebra on `RadSpace1`. -/
private lemma measurable_radNoise1 (n : ℕ) : Measurable (radNoise1 n) :=
  measurable_radSign.comp (measurable_pi_apply n)

/-- `radNoise1 n` is strongly measurable with respect to `radFiltration1 (n + 1)`. -/
private lemma stronglyMeasurable_radNoise1_succ (n : ℕ) :
    StronglyMeasurable[radFiltration1 (n + 1)] (radNoise1 n) := by
  rw [radFiltration1_succ, Filtration.piLE_eq_comap_frestrictLe]
  have hcomp :
      radNoise1 n =
        (fun f : Finset.Iic n → Bool ↦ radSign (f ⟨n, Finset.mem_Iic.mpr le_rfl⟩)) ∘
        Preorder.frestrictLe n := rfl
  rw [hcomp]
  have hm :
      Measurable[MeasurableSpace.pi]
        (fun f : Finset.Iic n → Bool ↦ radSign (f ⟨n, Finset.mem_Iic.mpr le_rfl⟩)) :=
    measurable_radSign.comp (measurable_pi_apply (⟨n, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic n))
  exact (hm.comp (comap_measurable _)).stronglyMeasurable

/-- Pointwise squared norm of `radNoise1 n ω` equals `1`. -/
@[grind =]
theorem radNoise1_norm_sq (n : ℕ) (ω : RadSpace1) : ‖radNoise1 n ω‖ ^ 2 = 1 := by
  rw [radNoise1_def, Real.norm_eq_abs, abs_radSign_eq_one, one_pow]

/-- Each scalar Rademacher noise term `radNoise1 n` lies in `L^2(radProb1)`. -/
theorem memLp_radNoise1 (n : ℕ) : MemLp (radNoise1 n) 2 radProb1 := by
  refine MemLp.of_bound (measurable_radNoise1 n).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  rw [radNoise1_def, Real.norm_eq_abs, abs_radSign_eq_one]

/-- Each scalar Rademacher noise term `radNoise1 n` has zero expectation under `radProb1`. -/
private lemma integral_radNoise1_eq_zero (n : ℕ) : ∫ ω, radNoise1 n ω ∂radProb1 = 0 := by
  have hmp : MeasurePreserving (Function.eval n) radProb1 radBoolMeasure := by
    rw [radProb1_def]
    exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ radBoolMeasure) n
  have heq : radNoise1 n = fun ω ↦ radSign (Function.eval n ω) := rfl
  rw [heq, ← integral_map hmp.measurable.aemeasurable measurable_radSign.aestronglyMeasurable,
    hmp.map_eq]
  exact integral_radSign_eq_zero

/-- `radNoise1` is a martingale-difference sequence with respect to `radFiltration1` and
`radProb1`. -/
theorem isMartingaleDifference_radNoise1 :
    IsMartingaleDifference radNoise1 radFiltration1 radProb1 := by
  refine isMartingaleDifference_iff.mpr ⟨stronglyMeasurable_radNoise1_succ,
    fun n ↦ (memLp_radNoise1 n).integrable one_le_two, fun n ↦ ?_⟩
  cases n with
  | zero =>
    rw [radFiltration1_zero]
    change radProb1[radNoise1 0 | ⊥] =ᵐ[radProb1] 0
    rw [condExp_bot', integral_radNoise1_eq_zero, smul_zero]
    exact EventuallyEq.rfl
  | succ k =>
    rw [radFiltration1_succ, Filtration.piLE_eq_comap_frestrictLe]
    have hle₁ :
        MeasurableSpace.comap (fun ω : RadSpace1 ↦ ω (k + 1)) inferInstance ≤
          MeasurableSpace.pi :=
      (measurable_pi_apply (k + 1)).comap_le
    have hle₂ :
        MeasurableSpace.comap (Preorder.frestrictLe k : RadSpace1 → Finset.Iic k → Bool)
          MeasurableSpace.pi ≤ MeasurableSpace.pi :=
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1).comap_le
    have hm₁ :
        StronglyMeasurable[MeasurableSpace.comap (fun ω : RadSpace1 ↦ ω (k + 1)) inferInstance]
          (radNoise1 (k + 1)) :=
      (measurable_radSign.comp (comap_measurable _)).stronglyMeasurable
    have hind_all : iIndepFun (fun (j : ℕ) (ω : RadSpace1) ↦ ω j) radProb1 := by
      rw [radProb1_def]
      exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ radBoolMeasure)
        (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)
    have hdisj : Disjoint ({k + 1} : Set ℕ) (Set.Iic k) :=
      Set.disjoint_singleton_left.mpr (by simp)
    have hind_set := hind_all.indepFun_set ({k + 1} : Set ℕ) (Set.Iic k) hdisj
      (fun j ↦ measurable_pi_apply j)
    have hm_cast : Measurable (fun (f : Set.Iic k → Bool) (j : Finset.Iic k) ↦
        f ⟨j.1, Set.mem_Iic.mpr (Finset.mem_Iic.mp j.2)⟩) :=
      measurable_pi_iff.mpr fun j : Finset.Iic k ↦
        measurable_pi_apply (⟨j.1, Set.mem_Iic.mpr (Finset.mem_Iic.mp j.2)⟩ : Set.Iic k)
    have h1 : (fun ω : RadSpace1 ↦ ω (k + 1)) =
        (fun f : ({k + 1} : Set ℕ) → Bool ↦ f ⟨k + 1, Set.mem_singleton _⟩) ∘
          (fun ω (j : ({k + 1} : Set ℕ)) ↦ ω j.1) := rfl
    have h2 : (Preorder.frestrictLe k : RadSpace1 → Finset.Iic k → Bool) =
        (fun (f : Set.Iic k → Bool) (j : Finset.Iic k) ↦
          f ⟨j.1, Set.mem_Iic.mpr (Finset.mem_Iic.mp j.2)⟩) ∘
          (fun ω (j : Set.Iic k) ↦ ω j.1) := by
      ext ω j
      rfl
    have hind_fn : IndepFun (fun ω : RadSpace1 ↦ ω (k + 1))
        (Preorder.frestrictLe k : RadSpace1 → Finset.Iic k → Bool) radProb1 := by
      rw [h1, h2]
      exact hind_set.comp
        (measurable_pi_apply (⟨k + 1, Set.mem_singleton _⟩ : ({k + 1} : Set ℕ))) hm_cast
    have hind : Indep (MeasurableSpace.comap (fun ω : RadSpace1 ↦ ω (k + 1)) inferInstance)
        (MeasurableSpace.comap (Preorder.frestrictLe k : RadSpace1 → Finset.Iic k → Bool)
          MeasurableSpace.pi) radProb1 :=
      (IndepFun_iff_Indep _ _ _).mp hind_fn
    refine (condExp_indep_eq hle₁ hle₂ hm₁ hind).trans (ae_of_all _ fun _ ↦ ?_)
    exact integral_radNoise1_eq_zero (k + 1)

/-- Conditional second moment of `radNoise1 n` given `radFiltration1 n` is bounded by `1^2`. -/
theorem condExp_radNoise1_norm_sq_le (n : ℕ) :
    condExp (radFiltration1 n) radProb1 (fun ω ↦ ‖radNoise1 n ω‖ ^ 2) ≤ᵐ[radProb1]
      fun _ ↦ (1 : ℝ) ^ 2 := by
  have hconst : (fun ω : RadSpace1 ↦ ‖radNoise1 n ω‖ ^ 2) = fun _ ↦ (1 : ℝ) :=
    funext (radNoise1_norm_sq n)
  rw [hconst, condExp_const (radFiltration1.le n)]
  exact ae_of_all _ fun _ ↦ by norm_num

end ScalarRademacher

/-! ### 3. Constant-Step / Unscaled-Noise Counterexamples -/

section ConstantStepCounterexamples

/-- On `ℝ` (`𝓘(ℝ, ℝ)`), the minimizing Riemannian logarithm `riemannianMinLog 𝓘(ℝ, ℝ) ℝ p q`
equals `q - p`. -/
private lemma riemannianMinLog_real (p q : ℝ) :
    riemannianMinLog 𝓘(ℝ, ℝ) ℝ p q = q - p := by
  have hexp : riemannianExp 𝓘(ℝ, ℝ) ℝ p (riemannianMinLog 𝓘(ℝ, ℝ) ℝ p q) = q :=
    riemannianExp_riemannianMinLog p q
  rw [riemannianExp_model_space] at hexp
  have hlog : p + NormedSpace.fromTangentSpace p (riemannianMinLog 𝓘(ℝ, ℝ) ℝ p q) = q := hexp
  have hval : NormedSpace.fromTangentSpace p (riemannianMinLog 𝓘(ℝ, ℝ) ℝ p q) = q - p := by
    linarith
  exact hval

/-- On `ℝ` (`𝓘(ℝ, ℝ)`), the Riemannian gradient of `nodeLoss a` at `y` equals `2 * (y - a)`. -/
private lemma mgradient_nodeLoss_real (a y : ℝ) :
    mgradient 𝓘(ℝ, ℝ) (nodeLoss a) y = 2 * (y - a) := by
  have hloss : nodeLoss a = fun z : ℝ ↦ ‖z - a‖ ^ 2 := by
    ext z
    rw [nodeLoss_def, dist_comm, dist_eq_norm]
  have hd : HasFDerivAt (fun z : ℝ ↦ ‖z - a‖ ^ 2) ((2 : ℝ) • innerSL ℝ (y - a)) y := by
    have hsub : HasFDerivAt (fun z : ℝ ↦ z - a) (ContinuousLinearMap.id ℝ ℝ) y :=
      (hasFDerivAt_id y).sub_const a
    have hnsq := (hasStrictFDerivAt_norm_sq (y - a)).hasFDerivAt.comp y hsub
    convert hnsq using 1
    · rfl
    · rw [ContinuousLinearMap.comp_id]
      exact Nat.cast_smul_eq_nsmul ℝ 2 (innerSL ℝ (y - a))
  rw [hloss, mgradient_eq_gradient]
  change (InnerProductSpace.toDual ℝ ℝ).symm (fderiv ℝ (fun z : ℝ ↦ ‖z - a‖ ^ 2) y) = _
  rw [hd.fderiv]
  have hdual : (2 : ℝ) • innerSL ℝ (y - a) =
      (InnerProductSpace.toDual ℝ ℝ) ((2 : ℝ) • (y - a)) := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    rw [smul_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_eq_mul]
  rw [hdual, (InnerProductSpace.toDual ℝ ℝ).symm_apply_apply]
  change (2 : ℝ) * (y - a) = 2 * (y - a)
  rfl

/-- **Constant-step counterexample for `geodesicLogStochasticIter`
(Eq. (3))**: for every anchor `a : ℝ`, initial state `x₀ : ℝ`, constant step
size `α : ℝ`, and every sample path `ω : RadSpace1`, the unscaled geodesic-log iteration
`x_{n+1} = exp_{x_n}(α exp^{-1}_{x_n}(a) + radNoise1 n ω)` fails to converge to `a`. -/
theorem constant_step_geodesicLog_rademacher_not_tendsto (a x₀ α : ℝ) (ω : RadSpace1) :
    ¬ Tendsto (fun n ↦ geodesicLogStochasticIter 𝓘(ℝ, ℝ) a (fun _ ↦ α)
      (fun k _ ↦ radNoise1 k ω) x₀ n) atTop (𝓝 a) := by
  intro hlim
  let ξ : ℕ → (y : ℝ) → TangentSpace 𝓘(ℝ, ℝ) y := fun k _ ↦ radNoise1 k ω
  let x : ℕ → ℝ := geodesicLogStochasticIter 𝓘(ℝ, ℝ) a (fun _ ↦ α) ξ x₀
  have hstep : ∀ n : ℕ, radNoise1 n ω = x (n + 1) - x n - α * (a - x n) := fun n ↦ by
    have hs := geodesicLogStochasticIter_succ 𝓘(ℝ, ℝ) a (fun _ ↦ α) ξ x₀ n
    change x (n + 1) = geodesicLogStochasticStep 𝓘(ℝ, ℝ) a (x n) α (ξ n (x n)) at hs
    rw [geodesicLogStochasticStep_def, riemannianExp_model_space, riemannianMinLog_real] at hs
    have hs' : x (n + 1) = x n + (α * (a - x n) + radNoise1 n ω) := hs
    linarith
  have hlim_succ : Tendsto (fun n ↦ x (n + 1)) atTop (𝓝 a) :=
    (tendsto_add_atTop_iff_nat 1).mpr hlim
  have hnoise_lim : Tendsto (fun n ↦ radNoise1 n ω) atTop (𝓝 (0 : ℝ)) := by
    have hdiff : Tendsto (fun n ↦ x (n + 1) - x n - α * (a - x n)) atTop
        (𝓝 (a - a - α * (a - a))) :=
      (hlim_succ.sub hlim).sub ((tendsto_const_nhds.sub hlim).const_mul α)
    have hzero : a - a - α * (a - a) = 0 := by ring
    rw [hzero] at hdiff
    exact hdiff.congr fun n ↦ (hstep n).symm
  have habs_lim : Tendsto (fun n ↦ |radNoise1 n ω|) atTop (𝓝 (0 : ℝ)) := by
    simpa only [abs_zero] using hnoise_lim.abs
  have hconst_lim : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    habs_lim.congr fun n ↦ abs_radSign_eq_one (ω n)
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hconst_lim)

/-- Almost-everywhere consequence of `constant_step_geodesicLog_rademacher_not_tendsto`: the event
of convergence has probability `0` under `radProb1`. -/
theorem radProb1_constant_step_geodesicLog_rademacher_tendsto_eq_zero (a x₀ α : ℝ) :
    radProb1 {ω : RadSpace1 | Tendsto (fun n ↦ geodesicLogStochasticIter 𝓘(ℝ, ℝ) a (fun _ ↦ α)
      (fun k _ ↦ radNoise1 k ω) x₀ n) atTop (𝓝 a)} = 0 := by
  have hempty :
      {ω : RadSpace1 | Tendsto (fun n ↦ geodesicLogStochasticIter 𝓘(ℝ, ℝ) a (fun _ ↦ α)
        (fun k _ ↦ radNoise1 k ω) x₀ n) atTop (𝓝 a)} = ∅ := by
    ext ω
    simpa using constant_step_geodesicLog_rademacher_not_tendsto a x₀ α ω
  rw [hempty, measure_empty]

/-- **Constant-step counterexample for `riemannianStochasticIter`
(Theorem 1)**: for every anchor `a : ℝ`, initial state `x₀ : ℝ`, nonzero constant
step size `α ≠ 0`, and every sample path `ω : RadSpace1`, the Riemannian stochastic iteration
`x_{n+1} = exp_{x_n}(-α grad f_a(x_n) + α radNoise1 n ω)` fails to converge to `a`. -/
theorem constant_step_riemannian_rademacher_not_tendsto (a x₀ α : ℝ) (hα : α ≠ 0)
    (ω : RadSpace1) :
    ¬ Tendsto (fun n ↦ riemannianStochasticIter 𝓘(ℝ, ℝ) a (fun _ ↦ α)
      (fun k _ ↦ radNoise1 k ω) x₀ n) atTop (𝓝 a) := by
  intro hlim
  let ξ : ℕ → (y : ℝ) → TangentSpace 𝓘(ℝ, ℝ) y := fun k _ ↦ radNoise1 k ω
  let x : ℕ → ℝ := riemannianStochasticIter 𝓘(ℝ, ℝ) a (fun _ ↦ α) ξ x₀
  have hstep : ∀ n : ℕ, α * radNoise1 n ω = x (n + 1) - x n + 2 * α * (x n - a) := fun n ↦ by
    have hs := riemannianStochasticIter_succ 𝓘(ℝ, ℝ) a (fun _ ↦ α) ξ x₀ n
    change x (n + 1) = riemannianStochasticStep 𝓘(ℝ, ℝ) a (x n) α (ξ n (x n)) at hs
    rw [riemannianStochasticStep_def, riemannianExp_model_space, mgradient_nodeLoss_real] at hs
    have hs' : x (n + 1) = x n + (-α * (2 * (x n - a)) + α * radNoise1 n ω) := hs
    linarith
  have hlim_succ : Tendsto (fun n ↦ x (n + 1)) atTop (𝓝 a) :=
    (tendsto_add_atTop_iff_nat 1).mpr hlim
  have hmul_lim : Tendsto (fun n ↦ α * radNoise1 n ω) atTop (𝓝 (0 : ℝ)) := by
    have hdiff : Tendsto (fun n ↦ x (n + 1) - x n + 2 * α * (x n - a)) atTop
        (𝓝 (a - a + 2 * α * (a - a))) :=
      (hlim_succ.sub hlim).add ((hlim.sub tendsto_const_nhds).const_mul (2 * α))
    have hzero : a - a + 2 * α * (a - a) = 0 := by ring
    rw [hzero] at hdiff
    exact hdiff.congr fun n ↦ (hstep n).symm
  have habs_lim : Tendsto (fun n ↦ |α * radNoise1 n ω|) atTop (𝓝 (0 : ℝ)) := by
    simpa only [abs_zero] using hmul_lim.abs
  have hconst_lim : Tendsto (fun _ : ℕ ↦ |α|) atTop (𝓝 (0 : ℝ)) :=
    habs_lim.congr fun n ↦ by rw [abs_mul, radNoise1_def, abs_radSign_eq_one, mul_one]
  exact abs_ne_zero.mpr hα (tendsto_nhds_unique tendsto_const_nhds hconst_lim)

/-- Almost-everywhere consequence of `constant_step_riemannian_rademacher_not_tendsto`: the event
of convergence has probability `0` under `radProb1` whenever `α ≠ 0`. -/
theorem radProb1_constant_step_riemannian_rademacher_tendsto_eq_zero (a x₀ α : ℝ) (hα : α ≠ 0) :
    radProb1 {ω : RadSpace1 | Tendsto (fun n ↦ riemannianStochasticIter 𝓘(ℝ, ℝ) a (fun _ ↦ α)
      (fun k _ ↦ radNoise1 k ω) x₀ n) atTop (𝓝 a)} = 0 := by
  have hempty :
      {ω : RadSpace1 | Tendsto (fun n ↦ riemannianStochasticIter 𝓘(ℝ, ℝ) a (fun _ ↦ α)
        (fun k _ ↦ radNoise1 k ω) x₀ n) atTop (𝓝 a)} = ∅ := by
    ext ω
    simpa using constant_step_riemannian_rademacher_not_tendsto a x₀ α hα ω
  rw [hempty, measure_empty]

end ConstantStepCounterexamples

/-! ### 4. Multi-Agent Euclidean Rademacher Martingale-Difference Process -/

section MultiAgentRademacher

/-- Product sample space `ℕ → Fin N → Fin d → Bool` for `N` agents in `d` dimensions. -/
abbrev RadAgentSpace (N d : ℕ) : Type :=
  ℕ → Fin N → Fin d → Bool

/-- One-step joint Rademacher fair-coin measure across `N` agents and `d` coordinates. -/
private def radAgentStepProb (N d : ℕ) : Measure (Fin N → Fin d → Bool) :=
  Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin d ↦ radBoolMeasure

private instance isProbabilityMeasure_radAgentStepProb (N d : ℕ) :
    IsProbabilityMeasure (radAgentStepProb N d) := by
  dsimp [radAgentStepProb]
  infer_instance

/-- Product probability measure of i.i.d. multi-agent Rademacher blocks on `RadAgentSpace N d`. -/
def radAgentProb (N d : ℕ) : Measure (RadAgentSpace N d) :=
  Measure.infinitePi fun _ : ℕ ↦ radAgentStepProb N d

/-- Definitional unfolding of `radAgentProb`. -/
private lemma radAgentProb_def (N d : ℕ) :
    radAgentProb N d = Measure.infinitePi fun _ : ℕ ↦ radAgentStepProb N d := by
  rfl

/-- `radAgentProb N d` is a probability measure on `RadAgentSpace N d`. -/
instance isProbabilityMeasure_radAgentProb (N d : ℕ) :
    IsProbabilityMeasure (radAgentProb N d) := by
  rw [radAgentProb_def]
  infer_instance

/-- Canonical discrete-time filtration on `RadAgentSpace N d`: `ℱ_0 = ⊥` and
`ℱ_{n+1} = Filtration.piLE n`. -/
def radAgentFiltration (N d : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (RadAgentSpace N d)) where
  seq
    | 0 => ⊥
    | n + 1 => Filtration.piLE n
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ k =>
      cases j with
      | zero => omega
      | succ m => exact Filtration.piLE.mono (Nat.succ_le_succ_iff.mp hij)
  le'
    | 0 => bot_le
    | k + 1 => Filtration.piLE.le k

private lemma radAgentFiltration_zero (N d : ℕ) : radAgentFiltration N d 0 = ⊥ := rfl

private lemma radAgentFiltration_succ (N d k : ℕ) :
    radAgentFiltration N d (k + 1) = Filtration.piLE k := rfl

/-- Multi-agent Euclidean Rademacher vector process in `EuclideanSpace ℝ (Fin d)` with
`j`-th coordinate `radSign (ω n i j)`. -/
@[expose]
def radAgentNoise (N d : ℕ) (i : Fin N) (n : ℕ) (ω : RadAgentSpace N d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ radSign (ω n i j)

/-- Definitional unfolding of `radAgentNoise`. -/
theorem radAgentNoise_def (N d : ℕ) (i : Fin N) (n : ℕ) (ω : RadAgentSpace N d) :
    radAgentNoise N d i n ω = WithLp.toLp 2 (fun j : Fin d ↦ radSign (ω n i j)) := rfl

/-- Coordinate evaluation of `radAgentNoise`. -/
@[simp, grind =]
theorem radAgentNoise_apply (N d : ℕ) (i : Fin N) (n : ℕ) (ω : RadAgentSpace N d) (j : Fin d) :
    radAgentNoise N d i n ω j = radSign (ω n i j) := rfl

/-- Squared Euclidean norm of `radAgentNoise N d i n ω` equals the dimension `(d : ℝ)`. -/
@[simp, grind =]
theorem norm_sq_radAgentNoise (N d : ℕ) (i : Fin N) (n : ℕ) (ω : RadAgentSpace N d) :
    ‖radAgentNoise N d i n ω‖ ^ 2 = (d : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [radAgentNoise_apply, radSign_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- In dimension `1 ≤ d`, `radAgentNoise N d i n ω` is everywhere nonzero. -/
theorem radAgentNoise_ne_zero (N d : ℕ) (i : Fin N) (n : ℕ) (ω : RadAgentSpace N d)
    (hd : 1 ≤ d) : radAgentNoise N d i n ω ≠ 0 := by
  intro h0
  have hsq : ‖radAgentNoise N d i n ω‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
  rw [norm_sq_radAgentNoise] at hsq
  have hpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  linarith

private lemma measurable_radAgentStepVec (N d : ℕ) (i : Fin N) :
    Measurable fun u : Fin N → Fin d → Bool ↦
      WithLp.toLp 2 (fun j : Fin d ↦ radSign (u i j)) := by
  refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp ?_
  exact measurable_pi_iff.mpr fun j ↦
    measurable_radSign.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))

private lemma measurable_radAgentNoise (N d : ℕ) (i : Fin N) (n : ℕ) :
    Measurable (radAgentNoise N d i n) :=
  (measurable_radAgentStepVec N d i).comp (measurable_pi_apply n)

private lemma stronglyMeasurable_radAgentNoise_succ (N d : ℕ) (i : Fin N) (n : ℕ) :
    StronglyMeasurable[radAgentFiltration N d (n + 1)] (radAgentNoise N d i n) := by
  rw [radAgentFiltration_succ, Filtration.piLE_eq_comap_frestrictLe]
  have hcomp :
      radAgentNoise N d i n =
        (fun f : Finset.Iic n → Fin N → Fin d → Bool ↦
          WithLp.toLp 2 (fun j : Fin d ↦ radSign (f ⟨n, Finset.mem_Iic.mpr le_rfl⟩ i j))) ∘
        Preorder.frestrictLe n := rfl
  rw [hcomp]
  have hm :
      Measurable[MeasurableSpace.pi] (fun f : Finset.Iic n → Fin N → Fin d → Bool ↦
        WithLp.toLp 2 (fun j : Fin d ↦ radSign (f ⟨n, Finset.mem_Iic.mpr le_rfl⟩ i j))) :=
    (measurable_radAgentStepVec N d i).comp
      (measurable_pi_apply (⟨n, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic n))
  exact (hm.comp (comap_measurable _)).stronglyMeasurable

/-- Each multi-agent Rademacher noise vector `radAgentNoise N d i n` lies in
`L^2(radAgentProb N d)`. -/
theorem memLp_radAgentNoise (N d : ℕ) (i : Fin N) (n : ℕ) :
    MemLp (radAgentNoise N d i n) 2 (radAgentProb N d) := by
  refine MemLp.of_bound (measurable_radAgentNoise N d i n).aestronglyMeasurable
    (Real.sqrt (d : ℝ)) (ae_of_all _ fun ω ↦ ?_)
  have hsq : ‖radAgentNoise N d i n ω‖ ^ 2 ≤ (Real.sqrt (d : ℝ)) ^ 2 := by
    rw [norm_sq_radAgentNoise, Real.sq_sqrt (Nat.cast_nonneg d)]
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)

private lemma measurePreserving_radAgentCoord (N d : ℕ) (i : Fin N) (n : ℕ) (j : Fin d) :
    MeasurePreserving (fun ω : RadAgentSpace N d ↦ ω n i j) (radAgentProb N d) radBoolMeasure := by
  have h1 : MeasurePreserving (Function.eval n) (radAgentProb N d) (radAgentStepProb N d) := by
    rw [radAgentProb_def]
    exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ radAgentStepProb N d) n
  have h2 : MeasurePreserving (Function.eval i) (radAgentStepProb N d)
      (Measure.pi fun _ : Fin d ↦ radBoolMeasure) := by
    rw [radAgentStepProb]
    exact measurePreserving_eval (fun _ : Fin N ↦ Measure.pi fun _ : Fin d ↦ radBoolMeasure) i
  have h3 : MeasurePreserving (Function.eval j)
      (Measure.pi fun _ : Fin d ↦ radBoolMeasure) radBoolMeasure :=
    measurePreserving_eval (fun _ : Fin d ↦ radBoolMeasure) j
  exact (h3.comp h2).comp h1

private lemma integral_radAgentNoise_eq_zero (N d : ℕ) (i : Fin N) (n : ℕ) :
    ∫ ω, radAgentNoise N d i n ω ∂radAgentProb N d = 0 := by
  have hint : Integrable (radAgentNoise N d i n) (radAgentProb N d) :=
    (memLp_radAgentNoise N d i n).integrable one_le_two
  ext j
  let e_j : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  have hcomm := ContinuousLinearMap.integral_comp_comm (innerSL ℝ e_j) hint
  have hlhs : inner ℝ e_j (∫ ω, radAgentNoise N d i n ω ∂radAgentProb N d) =
      (∫ ω, radAgentNoise N d i n ω ∂radAgentProb N d) j := by
    simp [e_j, PiLp.inner_apply, PiLp.single_apply]
  have hrhs : ∫ ω, (innerSL ℝ e_j) (radAgentNoise N d i n ω) ∂radAgentProb N d = 0 := by
    have hpt : (fun ω : RadAgentSpace N d ↦ (innerSL ℝ e_j) (radAgentNoise N d i n ω)) =
        fun ω : RadAgentSpace N d ↦ radSign (ω n i j) := by
      ext ω
      simp [e_j, innerSL_apply_apply, PiLp.inner_apply, PiLp.single_apply]
    have hmp := measurePreserving_radAgentCoord N d i n j
    rw [hpt, ← integral_map hmp.measurable.aemeasurable measurable_radSign.aestronglyMeasurable,
      hmp.map_eq]
    exact integral_radSign_eq_zero
  rw [← hlhs, show inner ℝ e_j (∫ ω, radAgentNoise N d i n ω ∂radAgentProb N d) =
    (innerSL ℝ e_j) (∫ ω, radAgentNoise N d i n ω ∂radAgentProb N d) from rfl, ← hcomm]
  simpa only [PiLp.zero_apply] using hrhs

/-- For each agent `i : Fin N`, `radAgentNoise N d i` is a martingale-difference sequence with
respect to `radAgentFiltration N d` and `radAgentProb N d`. -/
theorem isMartingaleDifference_radAgentNoise (N d : ℕ) (i : Fin N) :
    IsMartingaleDifference (radAgentNoise N d i) (radAgentFiltration N d) (radAgentProb N d) := by
  refine isMartingaleDifference_iff.mpr ⟨stronglyMeasurable_radAgentNoise_succ N d i,
    fun n ↦ (memLp_radAgentNoise N d i n).integrable one_le_two, fun n ↦ ?_⟩
  cases n with
  | zero =>
    rw [radAgentFiltration_zero]
    change (radAgentProb N d)[radAgentNoise N d i 0 | ⊥] =ᵐ[radAgentProb N d] 0
    rw [condExp_bot', integral_radAgentNoise_eq_zero, smul_zero]
    exact EventuallyEq.rfl
  | succ k =>
    rw [radAgentFiltration_succ, Filtration.piLE_eq_comap_frestrictLe]
    have hle₁ :
        MeasurableSpace.comap (fun ω : RadAgentSpace N d ↦ ω (k + 1)) inferInstance ≤
          MeasurableSpace.pi :=
      (measurable_pi_apply (k + 1)).comap_le
    have hle₂ :
        MeasurableSpace.comap
          (Preorder.frestrictLe k : RadAgentSpace N d → Finset.Iic k → Fin N → Fin d → Bool)
          MeasurableSpace.pi ≤ MeasurableSpace.pi :=
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1).comap_le
    have hm₁ :
        StronglyMeasurable[MeasurableSpace.comap
          (fun ω : RadAgentSpace N d ↦ ω (k + 1)) inferInstance] (radAgentNoise N d i (k + 1)) :=
      ((measurable_radAgentStepVec N d i).comp (comap_measurable _)).stronglyMeasurable
    have hind_all :
        iIndepFun (fun (m : ℕ) (ω : RadAgentSpace N d) ↦ ω m) (radAgentProb N d) := by
      rw [radAgentProb_def]
      exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ radAgentStepProb N d)
        (X := fun _ (u : Fin N → Fin d → Bool) ↦ u) (fun _ ↦ measurable_id)
    have hdisj : Disjoint ({k + 1} : Set ℕ) (Set.Iic k) :=
      Set.disjoint_singleton_left.mpr (by simp)
    have hind_set := hind_all.indepFun_set ({k + 1} : Set ℕ) (Set.Iic k) hdisj
      (fun m ↦ measurable_pi_apply m)
    have hm_cast :
        Measurable (fun (f : Set.Iic k → Fin N → Fin d → Bool) (j : Finset.Iic k) ↦
          f ⟨j.1, Set.mem_Iic.mpr (Finset.mem_Iic.mp j.2)⟩) :=
      measurable_pi_iff.mpr fun j : Finset.Iic k ↦
        measurable_pi_apply (⟨j.1, Set.mem_Iic.mpr (Finset.mem_Iic.mp j.2)⟩ : Set.Iic k)
    have h1 : (fun ω : RadAgentSpace N d ↦ ω (k + 1)) =
        (fun f : ({k + 1} : Set ℕ) → Fin N → Fin d → Bool ↦
          f ⟨k + 1, Set.mem_singleton _⟩) ∘ (fun ω (j : ({k + 1} : Set ℕ)) ↦ ω j.1) := rfl
    have h2 :
        (Preorder.frestrictLe k : RadAgentSpace N d → Finset.Iic k → Fin N → Fin d → Bool) =
          (fun (f : Set.Iic k → Fin N → Fin d → Bool) (j : Finset.Iic k) ↦
            f ⟨j.1, Set.mem_Iic.mpr (Finset.mem_Iic.mp j.2)⟩) ∘
            (fun ω (j : Set.Iic k) ↦ ω j.1) := by
      ext ω j
      rfl
    have hind_fn : IndepFun (fun ω : RadAgentSpace N d ↦ ω (k + 1))
        (Preorder.frestrictLe k : RadAgentSpace N d → Finset.Iic k → Fin N → Fin d → Bool)
        (radAgentProb N d) := by
      rw [h1, h2]
      exact hind_set.comp
        (measurable_pi_apply (⟨k + 1, Set.mem_singleton _⟩ : ({k + 1} : Set ℕ))) hm_cast
    have hind :
        Indep (MeasurableSpace.comap (fun ω : RadAgentSpace N d ↦ ω (k + 1)) inferInstance)
          (MeasurableSpace.comap
            (Preorder.frestrictLe k : RadAgentSpace N d → Finset.Iic k → Fin N → Fin d → Bool)
            MeasurableSpace.pi) (radAgentProb N d) :=
      (IndepFun_iff_Indep _ _ _).mp hind_fn
    refine (condExp_indep_eq hle₁ hle₂ hm₁ hind).trans (ae_of_all _ fun _ ↦ ?_)
    exact integral_radAgentNoise_eq_zero N d i (k + 1)

/-- Conditional second moment of `radAgentNoise N d i n` given `radAgentFiltration N d n` is
bounded by `σ ^ 2` with `σ = Real.sqrt (d : ℝ)`. -/
theorem condExp_radAgentNoise_norm_sq_le (N d : ℕ) (i : Fin N) (n : ℕ) :
    condExp (radAgentFiltration N d n) (radAgentProb N d)
        (fun ω ↦ ‖radAgentNoise N d i n ω‖ ^ 2) ≤ᵐ[radAgentProb N d]
      fun _ ↦ (Real.sqrt (d : ℝ)) ^ 2 := by
  have hconst : (fun ω : RadAgentSpace N d ↦ ‖radAgentNoise N d i n ω‖ ^ 2) =
      fun _ ↦ (d : ℝ) :=
    funext (norm_sq_radAgentNoise N d i n)
  rw [hconst, condExp_const ((radAgentFiltration N d).le n)]
  exact ae_of_all _ fun _ ↦ by rw [Real.sq_sqrt (Nat.cast_nonneg d)]

end MultiAgentRademacher

end Papers.arxiv_2602_18450

end

