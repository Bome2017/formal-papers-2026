module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximillian Newman, "Rigidity of infinite
   exchangeable sequences with Gaussian marginals", arXiv:2606.18654,
   https://arxiv.org/abs/2606.18654. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_18654/README.md.
-/

public import PaperLib.Probability.Distributions.InfinitelyDivisible.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2606_18654.Defs
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Exchangeability.ConditionallyIID.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2606_18654.InfDivCumulant
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Exchangeability.ConditionallyIID.Construct
import TauCeti.Probability.Exchangeability.ConditionallyIID.Implications
import TauCeti.Probability.Exchangeability.ConditionallyIID.Map
import TauCeti.Probability.Process.IIDMixture.Basic

/-!
# Sharpness Counterexamples for Gaussian Exchangeable Rigidity

This module constructs and verifies on measure-theoretic probability spaces the three sharpness and
counterexample families from Section 1 of Maximillian Newman, *Rigidity of infinite exchangeable
sequences with Gaussian marginals* (`arXiv:2606.18654`), proved under standard Lean axioms:

1. **Rademacher-modulated Gaussian sequence**: $X_i = \varepsilon_i Z$ built from i.i.d. Rademacher
   signs (`TauCeti.Probability.rademacherMeasure`) and an independent factor
   $Z \sim \mathcal{N}(0, v)$, with directing measure
   $\eta = \frac{1}{2}\delta_{-Z} + \frac{1}{2}\delta_Z$. Each $X_i \sim \mathcal{N}(0, v)$, yet
   for $v \ne 0$ the representation $\delta_M * \mu$ fails and $X$ is not a Gaussian process.
2. **Finite cubic-sine perturbation**: for $K \in \mathbb{N}$ and $|\varepsilon|\binom{K}{3} \le 1$,
   reweighting $\gamma^{\otimes K}$ by $1 + \varepsilon \sum_{i < j < k} \sin(x_i x_j x_k)$ yields
   a permutation-exchangeable probability law on $\mathbb{R}^K$ with $I_{2 \times 2}$ bivariate
   Gaussian pairs, while for $\varepsilon \ne 0$ no distinct triple is jointly Gaussian.
3. **Random-variance infinitely divisible Gaussian mixture**: for $V \in (0, 1)$ and
   $M \mid V \sim \mathcal{N}(0, 1 - V)$, the conditionally i.i.d. sequence with directing measure
   $\eta = \delta_M * \gamma_V$ has standard normal 1D marginals and satisfies
   $\mathbb{E}[(X_0 - X_1)^2] = 2\,\mathbb{E}[V]$ and
   $\mathbb{E}[(X_0 - X_1)^4] = 12\,\mathbb{E}[V^2]$, forcing $V$ to be almost surely constant
   whenever $(X_0, X_1)$ is jointly Gaussian, and failing on
   $\frac{1}{2}\delta_{1/4} + \frac{1}{2}\delta_{3/4}$.

## Main declarations

* `rademacherGaussianMeasure`, `rademacherGaussianFactor`, `rademacherSign`,
  `rademacherGaussianProcess`, `rademacherGaussianDirecting`,
  `conditionallyIIDWith_rademacherGaussianProcess`, `hasLaw_rademacherGaussianProcess`,
  `not_exists_dirac_conv_gaussian_rademacherGaussianDirecting`,
  `not_isGaussianProcess_rademacherGaussianProcess`.
* `cubicSineSum`, `cubicSineSum_eq_sum_ordered_triples`, `perturbedGaussianMeasure`,
  `perturbedGaussianMeasure_eq_volume_withDensity`, `map_perm_perturbedGaussianMeasure`,
  `hasEquicorrGaussianLaw_pair_perturbedGaussianMeasure`,
  `not_hasGaussianLaw_triple_perturbedGaussianMeasure`,
  `exists_finite_exchangeable_pairwise_gaussian_no_triple_gaussian`.
* `randomVarMeasure`, `randomVarMean`, `randomVarProcess`, `randomVarDirecting`,
  `conditionallyIIDWith_randomVarProcess`, `isInfinitelyDivisible_randomVarDirecting`,
  `hasLaw_randomVarProcess`, `integral_sub_sq_randomVarProcess`,
  `integral_sub_pow_four_randomVarProcess`, `ae_eq_const_of_hasGaussianLaw_pair_randomVarProcess`,
  `twoPointVariance`, `not_hasGaussianLaw_pair_twoPointVariance`,
  `not_isGaussianProcess_twoPointVariance`.

## Source correspondence

* Section 1, Example 1.1, `\eqref{E: rademacher_example_measure}`
  (`main.tex`, lines 113–122): `rademacherGaussianProcess`,
  `rademacherGaussianDirecting`, `hasLaw_rademacherGaussianProcess`,
  `not_exists_dirac_conv_gaussian_rademacherGaussianDirecting`,
  `not_isGaussianProcess_rademacherGaussianProcess`.
* Section 1, Example 1.3 (, `main.tex`, lines 140–148):
  `cubicSineSum_eq_sum_ordered_triples`, `perturbedGaussianMeasure_eq_volume_withDensity`,
  `hasEquicorrGaussianLaw_pair_perturbedGaussianMeasure`,
  `not_hasGaussianLaw_triple_perturbedGaussianMeasure`,
  `exists_finite_exchangeable_pairwise_gaussian_no_triple_gaussian`.
* Section 1, Example 1.6 (`main.tex`, lines 162–173): `randomVarProcess`,
  `map_randomVarMean_eq_bind`, `isInfinitelyDivisible_randomVarDirecting`,
  `hasLaw_randomVarProcess`, `integral_sub_pow_four_randomVarProcess`,
  `ae_eq_const_of_hasGaussianLaw_pair_randomVarProcess`, `not_hasGaussianLaw_pair_twoPointVariance`.

## Formalization Notes

None.
-/

public section

open Complex Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open PaperLib.ProbabilityTheory TauCeti TauCeti.Probability WithLp
open scoped ComplexConjugate ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2606_18654

/-! ### Shared measure-theoretic helpers -/

private theorem dirac_singleton_of_ne {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {x y : α} (h : x ≠ y) : Measure.dirac x {y} = 0 := by
  rw [Measure.dirac_apply' x (measurableSet_singleton y),
    Set.indicator_of_notMem (by simpa using h)]

/-- An equal-weight mixture of two Dirac point masses is a probability measure. -/
theorem isProbabilityMeasure_half_dirac_add {α : Type*} [MeasurableSpace α] (a b : α) :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • Measure.dirac a + (2 : ℝ≥0∞)⁻¹ • Measure.dirac b) where
  measure_univ := by simp [ENNReal.inv_two_add_inv_two]

private theorem integral_half_dirac_add {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : α) (f : α → E) :
    ∫ x, f x ∂((2 : ℝ≥0∞)⁻¹ • Measure.dirac a + (2 : ℝ≥0∞)⁻¹ • Measure.dirac b) =
      (2⁻¹ : ℝ) • f a + (2⁻¹ : ℝ) • f b := by
  have h2 : (2 : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  have ha : Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac a) :=
    (integrable_dirac eNorm_lt_top).smul_measure h2
  have hb : Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac b) :=
    (integrable_dirac eNorm_lt_top).smul_measure h2
  rw [integral_add_measure ha hb, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]

private theorem hasGaussianLaw_pair_of_isGaussianProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hG : IsGaussianProcess X P) :
    HasGaussianLaw (fun ω ↦ (X 0 ω, X 1 ω)) P := by
  let I : Finset ℕ := {0, 1}
  let L : (I → ℝ) →L[ℝ] ℝ × ℝ := ContinuousLinearMap.prod
    (ContinuousLinearMap.proj (⟨0, by simp [I]⟩ : I))
    (ContinuousLinearMap.proj (⟨1, by simp [I]⟩ : I))
  simpa [L, Finset.restrict_def] using (hG.hasGaussianLaw I).map_fun L

/-! ### 1. Rademacher-modulated Gaussian sequence -/

section RademacherExample

private theorem rademacherMeasure_eq_inv_two_smul :
    rademacherMeasure =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1 : ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℝ) := by
  ext s hs
  rw [rademacherMeasure_eq]
  simp [ENNReal.smul_def]

private theorem rademacherMeasure_singleton_one : rademacherMeasure {1} = (2 : ℝ≥0∞)⁻¹ := by
  simp [rademacherMeasure_singleton]

private theorem rademacherMeasure_singleton_neg_one : rademacherMeasure {-1} = (2 : ℝ≥0∞)⁻¹ := by
  simp [rademacherMeasure_singleton]

private theorem rademacherMeasure_map_mul_const (z : ℝ) :
    rademacherMeasure.map (· * z) =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-z) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac z := by
  rw [rademacherMeasure_eq_inv_two_smul, Measure.map_add _ _ (measurable_mul_const z),
    Measure.map_smul, Measure.map_smul, Measure.map_dirac' (measurable_mul_const z),
    Measure.map_dirac' (measurable_mul_const z)]
  · simp
  all_goals fun_prop

/-- Sample space $\mathbb{R} \times \mathbb{N}^{\mathbb{R}}$ for a Gaussian factor and Rademacher
signs. -/
abbrev RademacherSample : Type := ℝ × (ℕ → ℝ)

/-- Product probability measure $\mathcal{N}(0, v) \otimes \rho_{\mathrm{Rad}}^{\otimes \mathbb{N}}$
on `RademacherSample`. -/
noncomputable def rademacherGaussianMeasure (v : ℝ≥0) : Measure RademacherSample :=
  (gaussianReal 0 v).prod (Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure)

/-- Definitional unfolding of `rademacherGaussianMeasure`. -/
theorem rademacherGaussianMeasure_def (v : ℝ≥0) : rademacherGaussianMeasure v =
    (gaussianReal 0 v).prod (Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure) := by rfl

/-- `rademacherGaussianMeasure v` is a probability measure for every $v \in \mathbb{R}_{\ge 0}$. -/
instance instIsProbabilityMeasureRademacherGaussianMeasure (v : ℝ≥0) :
    IsProbabilityMeasure (rademacherGaussianMeasure v) := by
  rw [rademacherGaussianMeasure_def]; infer_instance

/-- Common centered Gaussian factor $Z(\omega) = \omega_1$ on `RademacherSample`. -/
def rademacherGaussianFactor (ω : RademacherSample) : ℝ := ω.1

/-- Definitional unfolding of `rademacherGaussianFactor`. -/
theorem rademacherGaussianFactor_def : rademacherGaussianFactor = fun ω ↦ ω.1 := by rfl

@[simp, grind =]
theorem rademacherGaussianFactor_apply (ω : RademacherSample) :
    rademacherGaussianFactor ω = ω.1 := by rfl

/-- Coordinate Rademacher sign $\varepsilon_i(\omega) = \omega_{2, i}$ on `RademacherSample`. -/
def rademacherSign (i : ℕ) (ω : RademacherSample) : ℝ := ω.2 i

/-- Definitional unfolding of `rademacherSign`. -/
theorem rademacherSign_def (i : ℕ) : rademacherSign i = fun ω ↦ ω.2 i := by rfl

@[simp, grind =]
theorem rademacherSign_apply (i : ℕ) (ω : RademacherSample) : rademacherSign i ω = ω.2 i := by rfl

/-- Rademacher-modulated Gaussian sequence $X_i(\omega) = \varepsilon_i(\omega) Z(\omega)$. -/
def rademacherGaussianProcess (i : ℕ) (ω : RademacherSample) : ℝ :=
  rademacherSign i ω * rademacherGaussianFactor ω

/-- Definitional unfolding of `rademacherGaussianProcess`. -/
theorem rademacherGaussianProcess_def (i : ℕ) : rademacherGaussianProcess i =
    fun ω ↦ rademacherSign i ω * rademacherGaussianFactor ω := by rfl

@[simp, grind =]
theorem rademacherGaussianProcess_apply (i : ℕ) (ω : RademacherSample) :
    rademacherGaussianProcess i ω = ω.2 i * ω.1 := by rfl

/-- Directing measure $\frac{1}{2}\delta_{-Z(\omega)} + \frac{1}{2}\delta_{Z(\omega)}$. -/
noncomputable def rademacherGaussianDirecting (ω : RademacherSample) : ProbabilityMeasure ℝ :=
  ⟨(2 : ℝ≥0∞)⁻¹ • Measure.dirac (-rademacherGaussianFactor ω) +
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (rademacherGaussianFactor ω),
    isProbabilityMeasure_half_dirac_add (-rademacherGaussianFactor ω) (rademacherGaussianFactor ω)⟩

/-- Definitional unfolding of `rademacherGaussianDirecting`. -/
theorem rademacherGaussianDirecting_def (ω : RademacherSample) : rademacherGaussianDirecting ω =
    ⟨(2 : ℝ≥0∞)⁻¹ • Measure.dirac (-rademacherGaussianFactor ω) +
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac (rademacherGaussianFactor ω),
      isProbabilityMeasure_half_dirac_add (-rademacherGaussianFactor ω)
        (rademacherGaussianFactor ω)⟩ := by rfl

@[simp, grind =]
theorem coe_rademacherGaussianDirecting (ω : RademacherSample) :
    (rademacherGaussianDirecting ω : Measure ℝ) =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-ω.1) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac ω.1 := by rfl

/-- Under `rademacherGaussianMeasure v`, $Z$ has centered Gaussian law `gaussianReal 0 v`. -/
theorem hasLaw_rademacherGaussianFactor (v : ℝ≥0) :
    HasLaw rademacherGaussianFactor (gaussianReal 0 v) (rademacherGaussianMeasure v) where
  aemeasurable := by rw [rademacherGaussianFactor_def]; exact measurable_fst.aemeasurable
  map_eq := by
    rw [rademacherGaussianMeasure_def, rademacherGaussianFactor_def]; exact Measure.fst_prod

/-- Under `rademacherGaussianMeasure v`, each sign $\varepsilon_i$ has law `rademacherMeasure`. -/
theorem hasLaw_rademacherSign (v : ℝ≥0) (i : ℕ) :
    HasLaw (rademacherSign i) rademacherMeasure (rademacherGaussianMeasure v) where
  aemeasurable := by
    rw [rademacherSign_def]; exact ((measurable_pi_apply i).comp measurable_snd).aemeasurable
  map_eq := by
    rw [rademacherGaussianMeasure_def, show rademacherSign i = (· i) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply i) measurable_snd]
    simp only [Measure.map_snd_prod, measure_univ, one_smul]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ rademacherMeasure) i).map_eq

/-- Each sign $\varepsilon_i$ takes the values $1$ and $-1$ with probability $1 / 2$ each. -/
theorem prob_rademacherSign_eq_one_and_neg_one (v : ℝ≥0) (i : ℕ) :
    rademacherGaussianMeasure v {ω | rademacherSign i ω = 1} = (2 : ℝ≥0∞)⁻¹ ∧
      rademacherGaussianMeasure v {ω | rademacherSign i ω = -1} = (2 : ℝ≥0∞)⁻¹ := by
  have hLaw := hasLaw_rademacherSign v i
  have hm : Measurable (rademacherSign i) := by
    rw [rademacherSign_def]; exact (measurable_pi_apply i).comp measurable_snd
  rw [show {ω : RademacherSample | rademacherSign i ω = 1} = rademacherSign i ⁻¹' {1} from rfl,
    show {ω : RademacherSample | rademacherSign i ω = -1} = rademacherSign i ⁻¹' {-1} from rfl,
    ← Measure.map_apply hm (measurableSet_singleton 1),
    ← Measure.map_apply hm (measurableSet_singleton (-1)), hLaw.map_eq,
    rademacherMeasure_singleton_one, rademacherMeasure_singleton_neg_one]
  exact ⟨rfl, rfl⟩

/-- The Rademacher signs $(\varepsilon_i)_{i \in \mathbb{N}}$ are mutually independent. -/
theorem iIndepFun_rademacherSign (v : ℝ≥0) :
    iIndepFun rademacherSign (rademacherGaussianMeasure v) := by
  refine (iIndepFun_iff_hasLaw_Pi_infinitePi (hasLaw_rademacherSign v)
    measurable_snd.aemeasurable).mpr ⟨measurable_snd.aemeasurable, ?_⟩
  rw [rademacherGaussianMeasure_def]; exact Measure.snd_prod

/-- The Gaussian factor $Z$ is independent of the Rademacher sign sequence $(\varepsilon_i)$. -/
theorem indepFun_rademacherGaussianFactor_rademacherSign (v : ℝ≥0) :
    IndepFun rademacherGaussianFactor (fun ω i ↦ rademacherSign i ω)
      (rademacherGaussianMeasure v) := by
  have hsnd : HasLaw (fun ω : RademacherSample ↦ fun i ↦ rademacherSign i ω)
      (Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure) (rademacherGaussianMeasure v) :=
    ⟨measurable_snd.aemeasurable, by rw [rademacherGaussianMeasure_def]; exact Measure.snd_prod⟩
  exact (indepFun_iff_hasLaw_prodMk_prod (hasLaw_rademacherGaussianFactor v) hsnd).mpr
    ⟨aemeasurable_id, Measure.map_id⟩

/-- Under `rademacherGaussianMeasure v`, `rademacherGaussianProcess` is conditionally i.i.d. given
`rademacherGaussianDirecting`. -/
theorem conditionallyIIDWith_rademacherGaussianProcess (v : ℝ≥0) :
    ConditionallyIIDWith (rademacherGaussianMeasure v) rademacherGaussianProcess
      rademacherGaussianDirecting := by
  let P_fam : ℝ → ProbabilityMeasure ℝ := fun z ↦
    ⟨(2 : ℝ≥0∞)⁻¹ • Measure.dirac (-z) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac z,
      isProbabilityMeasure_half_dirac_add (-z) z⟩
  have h_uncurry : Measurable (Function.uncurry fun z r : ℝ ↦ r * z) :=
    measurable_snd.mul measurable_fst
  have hP_meas : Measurable P_fam := by
    refine (?_ : Measurable fun z : ℝ ↦ (P_fam z : Measure ℝ)).subtype_mk
    rw [show (fun z : ℝ ↦ (P_fam z : Measure ℝ)) = fun z ↦ rademacherMeasure.map (· * z) from
      funext fun z ↦ (rademacherMeasure_map_mul_const z).symm]
    exact TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry h_uncurry
  let φ : RademacherSample → ℝ × (ℕ → ℝ) := fun ω ↦ (ω.1, fun i ↦ ω.2 i * ω.1)
  have hφ : Measurable φ := measurable_fst.prodMk
    (measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp measurable_snd).mul measurable_fst)
  have hmap : (rademacherGaussianMeasure v).map φ = iidMixtureLaw (gaussianReal 0 v) P_fam := by
    rw [rademacherGaussianMeasure_def]
    exact Measure.map_prod_infinitePi_eq_iidMixtureLaw rademacherMeasure h_uncurry
      rademacherMeasure_map_mul_const
  exact ConditionallyIIDWith.of_map hφ (hmap.symm ▸ conditionallyIIDWith_iidMixtureLaw hP_meas)

/-- `rademacherGaussianProcess` is an infinite exchangeable sequence. -/
theorem exchangeable_rademacherGaussianProcess (v : ℝ≥0) :
    Exchangeable (rademacherGaussianMeasure v) rademacherGaussianProcess :=
  (conditionallyIIDWith_rademacherGaussianProcess v).exchangeable

/-- Every coordinate $X_i = \varepsilon_i Z$ has centered Gaussian marginal `gaussianReal 0 v`. -/
theorem hasLaw_rademacherGaussianProcess (v : ℝ≥0) (i : ℕ) :
    HasLaw (rademacherGaussianProcess i) (gaussianReal 0 v) (rademacherGaussianMeasure v) := by
  have hmeas : Measurable (rademacherGaussianProcess i) := by
    rw [rademacherGaussianProcess_def, rademacherSign_def, rademacherGaussianFactor_def]; fun_prop
  refine ⟨hmeas.aemeasurable, Measure.ext_of_charFun <| funext fun t ↦ ?_⟩
  rw [charFun_apply_real, integral_map hmeas.aemeasurable (by fun_prop)]
  have hinj : Function.Injective (fun _ : Fin 1 ↦ i) := fun a b _ ↦ Subsingleton.elim a b
  have hcs := conditionallyIIDWith_charFun_sum (conditionallyIIDWith_rademacherGaussianProcess v)
    hinj (fun _ : Fin 1 ↦ t)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Finset.prod_singleton] at hcs
  rw [show (fun ω : RademacherSample ↦
      Complex.exp ((t : ℂ) * (rademacherGaussianProcess i ω : ℂ) * Complex.I)) =
      fun ω ↦ Complex.exp (((t * rademacherGaussianProcess i ω : ℝ) : ℂ) * Complex.I) by
        ext ω; simp [Complex.ofReal_mul], hcs]
  have hchar_dir : ∀ ω : RademacherSample,
      charFun (rademacherGaussianDirecting ω : Measure ℝ) t =
        (2⁻¹ : ℂ) * Complex.exp (((-t) * ω.1 : ℝ) * Complex.I) +
          (2⁻¹ : ℂ) * Complex.exp ((t * ω.1 : ℝ) * Complex.I) := fun ω ↦ by
    rw [coe_rademacherGaussianDirecting, charFun_apply_real, integral_half_dirac_add]
    simp [Complex.real_smul, Complex.ofReal_mul, neg_mul, mul_neg]
  simp_rw [hchar_dir]
  have he (s : ℝ) : Integrable (fun ω : RademacherSample ↦
      (2⁻¹ : ℂ) * Complex.exp ((s * ω.1 : ℝ) * Complex.I)) (rademacherGaussianMeasure v) :=
    (Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun ω ↦ by simp [Complex.norm_exp])).const_mul _
  rw [integral_add (he (-t)) (he t), integral_const_mul, integral_const_mul]
  have hZ := hasLaw_rademacherGaussianFactor v
  have hZ_char (s : ℝ) : ∫ ω : RademacherSample, Complex.exp ((s * ω.1 : ℝ) * Complex.I)
      ∂(rademacherGaussianMeasure v) = charFun (gaussianReal 0 v) s := by
    rw [← hZ.map_eq, charFun_apply_real, integral_map hZ.aemeasurable (by fun_prop)]
    simp [Complex.ofReal_mul]
  rw [hZ_char (-t), hZ_char t, charFun_gaussianReal, charFun_gaussianReal,
    show Complex.exp ((-t : ℝ) * (0 : ℝ) * Complex.I - (v : ℝ) * (-t : ℝ) ^ 2 / 2) =
      Complex.exp ((t : ℝ) * (0 : ℝ) * Complex.I - (v : ℝ) * (t : ℝ) ^ 2 / 2) by
        congr 1; push_cast; ring]
  ring

private theorem inv_two_ne_zero_ennreal : (2 : ℝ≥0∞)⁻¹ ≠ 0 :=
  ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top

private theorem inv_two_ne_one_ennreal : (2 : ℝ≥0∞)⁻¹ ≠ 1 := fun h ↦ by
  have h2 := congrArg ((2 : ℝ≥0∞) * ·) h
  rw [ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, mul_one] at h2; norm_num at h2

private theorem gaussianReal_singleton_ne_inv_two (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianReal m v {x} ≠ (2 : ℝ≥0∞)⁻¹ := by
  by_cases hv : v = 0
  · subst hv; rw [gaussianReal_zero_var]
    by_cases hmx : m = x
    · subst hmx; simpa using inv_two_ne_one_ennreal.symm
    · rw [dirac_singleton_of_ne hmx]; exact inv_two_ne_zero_ennreal.symm
  · have := nullSingletonClass_gaussianReal (μ := m) hv
    rw [measure_singleton]; exact inv_two_ne_zero_ennreal.symm

private theorem ae_factor_ne_zero_of_ne_zero {v : ℝ≥0} (hv : v ≠ 0) :
    ∀ᵐ ω ∂rademacherGaussianMeasure v, rademacherGaussianFactor ω ≠ 0 := by
  rw [ae_iff]; push Not
  have hm : Measurable rademacherGaussianFactor := by
    rw [rademacherGaussianFactor_def]; exact measurable_fst
  rw [show {ω : RademacherSample | rademacherGaussianFactor ω = 0} =
      rademacherGaussianFactor ⁻¹' {0} from rfl,
    ← Measure.map_apply hm (measurableSet_singleton 0), (hasLaw_rademacherGaussianFactor v).map_eq]
  have := nullSingletonClass_gaussianReal (μ := 0) hv; exact measure_singleton 0

/-- For $v \ne 0$, $\eta = \frac{1}{2}\delta_{-Z} + \frac{1}{2}\delta_Z$ cannot almost surely equal
$\delta_M * \mu$ for any random variable $M$ and Gaussian measure $\mu$. -/
theorem not_ae_eq_dirac_conv_gaussian_rademacherGaussianDirecting {v : ℝ≥0} (hv : v ≠ 0)
    (M : RademacherSample → ℝ) (μ : Measure ℝ) [IsGaussian μ] :
    ¬ (∀ᵐ ω ∂rademacherGaussianMeasure v,
      (rademacherGaussianDirecting ω : Measure ℝ) = Measure.dirac (M ω) ∗ μ) := by
  intro hrepr
  obtain ⟨ω, hω_ne, hω_eq⟩ := ((ae_factor_ne_zero_of_ne_zero hv).and hrepr).exists
  have heval := congrArg (fun ν : Measure ℝ ↦ ν {ω.1}) hω_eq
  rw [coe_rademacherGaussianDirecting, IsGaussian.eq_gaussianReal μ inferInstance,
    dirac_conv_gaussianReal] at heval
  have hneg_ne : -ω.1 ≠ ω.1 := fun h ↦ hω_ne (by rw [rademacherGaussianFactor_apply]; linarith)
  rw [show ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (-ω.1) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac ω.1) {ω.1} =
      (2 : ℝ≥0∞)⁻¹ by simp [dirac_singleton_of_ne hneg_ne]] at heval
  exact gaussianReal_singleton_ne_inv_two _ _ _ heval.symm

/-- Existential negation of the Gaussian directing representation whenever $v \ne 0$. -/
theorem not_exists_dirac_conv_gaussian_rademacherGaussianDirecting {v : ℝ≥0} (hv : v ≠ 0) :
    ¬ ∃ (M : RademacherSample → ℝ) (μ : Measure ℝ),
      IsGaussian μ ∧ ∀ᵐ ω ∂rademacherGaussianMeasure v,
        (rademacherGaussianDirecting ω : Measure ℝ) = Measure.dirac (M ω) ∗ μ :=
  fun ⟨M, μ, _, hrepr⟩ ↦ not_ae_eq_dirac_conv_gaussian_rademacherGaussianDirecting hv M μ hrepr

/-- For $v \ne 0$, the pair $(X_0, X_1)$ of `rademacherGaussianProcess` is not jointly Gaussian. -/
theorem not_hasGaussianLaw_pair_rademacherGaussianProcess {v : ℝ≥0} (hv : v ≠ 0) :
    ¬ HasGaussianLaw
      (fun ω ↦ (rademacherGaussianProcess 0 ω, rademacherGaussianProcess 1 ω))
      (rademacherGaussianMeasure v) := by
  intro hpair
  let S : RademacherSample → ℝ :=
    fun ω ↦ rademacherGaussianProcess 0 ω + rademacherGaussianProcess 1 ω
  have hS_gauss : HasGaussianLaw S (rademacherGaussianMeasure v) := hpair.fun_add
  have hS_meas : Measurable S := by
    dsimp [S, rademacherGaussianProcess, rademacherSign, rademacherGaussianFactor]; fun_prop
  let P := rademacherGaussianMeasure v
  let A : Set RademacherSample := S ⁻¹' {0}
  let B : Set RademacherSample := Set.univ ×ˢ {s : ℕ → ℝ | s 0 + s 1 = 0}
  let N : Set RademacherSample := ({0} : Set ℝ) ×ˢ Set.univ
  have hB_sub : B ⊆ A := fun ⟨z, s⟩ ⟨_, hs⟩ ↦ by
    have hs0 : s 0 + s 1 = 0 := hs
    change s 0 * z + s 1 * z = 0
    calc s 0 * z + s 1 * z = (s 0 + s 1) * z := by ring
      _ = 0 := by rw [hs0, zero_mul]
  have hA_sub : A ⊆ B ∪ N := fun ⟨z, s⟩ hA ↦ by
    have hmul : (s 0 + s 1) * z = 0 := by have h0 : s 0 * z + s 1 * z = 0 := hA; linarith
    exact (mul_eq_zero.mp hmul).elim (fun hs ↦ Or.inl ⟨trivial, hs⟩)
      (fun hz ↦ Or.inr ⟨hz, trivial⟩)
  have hN_zero : P N = 0 := by
    dsimp [P, N]; rw [rademacherGaussianMeasure_def, Measure.prod_prod]
    have := nullSingletonClass_gaussianReal (μ := 0) hv; simp [measure_singleton]
  have hPB : P B = (2 : ℝ≥0∞)⁻¹ := by
    dsimp [P, B]; rw [rademacherGaussianMeasure_def, Measure.prod_prod, measure_univ, one_mul]
    let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 = 0}
    have hE_meas : MeasurableSet E :=
      measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
    rw [show {s : ℕ → ℝ | s 0 + s 1 = 0} = (fun s : ℕ → ℝ ↦ (s 0, s 1)) ⁻¹' E from rfl,
      ← Measure.map_apply ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) hE_meas,
      Measure.infinitePi_map_eval_prod (zero_ne_one : (0 : ℕ) ≠ 1), Measure.prod_apply hE_meas]
    have hsec_neg : Prod.mk (-1 : ℝ) ⁻¹' E = {1} := by
      ext y; simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor <;> intro h <;> linarith
    have hsec_pos : Prod.mk (1 : ℝ) ⁻¹' E = {-1} := by
      ext y; simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [rademacherMeasure_eq_inv_two_smul, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac' _ (measurable_measure_prodMk_left hE_meas),
      lintegral_dirac' _ (measurable_measure_prodMk_left hE_meas),
      ← rademacherMeasure_eq_inv_two_smul, hsec_neg, hsec_pos, rademacherMeasure_singleton_one,
      rademacherMeasure_singleton_neg_one, smul_eq_mul, ← mul_add, ENNReal.inv_two_add_inv_two,
      mul_one]
  have hPA : P A = (2 : ℝ≥0∞)⁻¹ := le_antisymm
    ((measure_mono hA_sub).trans ((measure_union_le B N).trans
      (by rw [hPB, hN_zero, add_zero])))
    (hPB ▸ measure_mono hB_sub)
  have hmapA : (P.map S) {0} = (2 : ℝ≥0∞)⁻¹ := by
    rw [Measure.map_apply hS_meas (measurableSet_singleton 0)]; exact hPA
  rw [hS_gauss.map_eq_gaussianReal] at hmapA
  exact gaussianReal_singleton_ne_inv_two _ _ _ hmapA

/-- For $v \ne 0$, `rademacherGaussianProcess` is not a Gaussian process. -/
theorem not_isGaussianProcess_rademacherGaussianProcess {v : ℝ≥0} (hv : v ≠ 0) :
    ¬ IsGaussianProcess rademacherGaussianProcess (rademacherGaussianMeasure v) :=
  fun hG ↦ not_hasGaussianLaw_pair_rademacherGaussianProcess hv
    (hasGaussianLaw_pair_of_isGaussianProcess hG)

end RademacherExample

/-! ### 2. Finite cubic-sine perturbation of the standard Gaussian product -/

section FinitePerturbationExample

/-- Sum of $\sin(x_i x_j x_k)$ over all $\binom{K}{3}$ unordered $3$-element subsets of `Fin K`. -/
noncomputable def cubicSineSum (K : ℕ) (x : Fin K → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard 3, Real.sin (∏ i ∈ S, x i)

/-- Definitional unfolding of `cubicSineSum`. -/
theorem cubicSineSum_def (K : ℕ) (x : Fin K → ℝ) :
    cubicSineSum K x =
      ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard 3, Real.sin (∏ i ∈ S, x i) := by rfl

@[simp, grind =]
theorem cubicSineSum_apply (K : ℕ) (x : Fin K → ℝ) : cubicSineSum K x =
    ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard 3, Real.sin (∏ i ∈ S, x i) := by rfl

private theorem card_pair_insert_eq_three {K : ℕ} {i j k : Fin K}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : ({i, j, k} : Finset (Fin K)).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hij, hik]),
    Finset.card_insert_of_notMem (by simp [hjk]), Finset.card_singleton]

private theorem prod_triple_eq_mul {K : ℕ} {i j k : Fin K}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : Fin K → ℝ) :
    ∏ r ∈ ({i, j, k} : Finset (Fin K)), x r = x i * x j * x k := by
  rw [Finset.prod_insert (by simp [hij, hik]), Finset.prod_insert (by simp [hjk]),
    Finset.prod_singleton, mul_assoc]

/-- `cubicSineSum K x` equals the ordered triple sum $\sum_{i < j < k} \sin(x_i x_j x_k)$. -/
theorem cubicSineSum_eq_sum_ordered_triples (K : ℕ) (x : Fin K → ℝ) :
    cubicSineSum K x = ∑ i : Fin K, ∑ j ∈ Finset.univ.filter (i < ·),
      ∑ k ∈ Finset.univ.filter (j < ·), Real.sin (x i * x j * x k) := by
  let T : Finset (Fin K × Fin K × Fin K) :=
    Finset.univ.filter fun p : Fin K × Fin K × Fin K ↦ p.1 < p.2.1 ∧ p.2.1 < p.2.2
  have hrhs : (∑ i : Fin K, ∑ j ∈ Finset.univ.filter (i < ·),
      ∑ k ∈ Finset.univ.filter (j < ·), Real.sin (x i * x j * x k)) =
        ∑ p ∈ T, Real.sin (x p.1 * x p.2.1 * x p.2.2) := by
    simp only [T, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j <;> simp [hij]
  rw [hrhs, cubicSineSum_def]; symm
  have hmin {a b c : Fin K} (hab : a < b) (hbc : b < c) :
      ∀ r ∈ ({a, b, c} : Finset (Fin K)), a ≤ r := fun r hr ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> omega
  have hmax {a b c : Fin K} (hab : a < b) (hbc : b < c) :
      ∀ r ∈ ({a, b, c} : Finset (Fin K)), r ≤ c := fun r hr ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> omega
  refine Finset.sum_bij (fun p _ ↦ ({p.1, p.2.1, p.2.2} : Finset (Fin K))) ?_ ?_ ?_ ?_
  · intro p hp; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, card_pair_insert_eq_three hp.1.ne (hp.1.trans hp.2).ne hp.2.ne⟩
  · intro ⟨i₁, j₁, k₁⟩ hp₁ ⟨i₂, j₂, k₂⟩ hp₂ heq
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have hi_eq : i₁ = i₂ := le_antisymm
      (hmin hp₁.1 hp₁.2 i₂ (by rw [heq]; simp)) (hmin hp₂.1 hp₂.2 i₁ (by rw [← heq]; simp))
    have hk_eq : k₁ = k₂ := le_antisymm
      (hmax hp₂.1 hp₂.2 k₁ (by rw [← heq]; simp)) (hmax hp₁.1 hp₁.2 k₂ (by rw [heq]; simp))
    have hj_mem : j₁ ∈ ({i₂, j₂, k₂} : Finset (Fin K)) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj_mem
    rcases hj_mem with h | h | h
    · exact False.elim ((hi_eq ▸ hp₁.1).ne' h)
    · simp [hi_eq, h, hk_eq]
    · exact False.elim ((hk_eq ▸ hp₁.2).ne h)
  · intro S hS; rw [Finset.mem_powersetCard] at hS
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    let i := S.min' hS_ne; have hi_mem : i ∈ S := S.min'_mem hS_ne
    let S₁ := S.erase i; have hS₁_card : S₁.card = 2 := by rw [card_erase_of_mem hi_mem, hS.2]
    have hS₁_ne : S₁.Nonempty := Finset.card_pos.mp (by omega)
    let j := S₁.min' hS₁_ne; have hj_mem₁ : j ∈ S₁ := S₁.min'_mem hS₁_ne
    let S₂ := S₁.erase j
    obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_erase_of_mem hj_mem₁, hS₁_card] : S₂.card = 1)
    have hk_mem₂ : k ∈ S₂ := by rw [hk_eq]; simp
    have hij : i < j := lt_of_le_of_ne
      (S.min'_le j (Finset.mem_erase.mp hj_mem₁).2) (Finset.mem_erase.mp hj_mem₁).1.symm
    have hjk : j < k := lt_of_le_of_ne
      (S₁.min'_le k (Finset.mem_erase.mp hk_mem₂).2) (Finset.mem_erase.mp hk_mem₂).1.symm
    refine ⟨(i, j, k), by simp [T, hij, hjk], ?_⟩
    rw [show ({i, j, k} : Finset (Fin K)) = insert i (insert j S₂) by rw [hk_eq],
      Finset.insert_erase hj_mem₁, Finset.insert_erase hi_mem]
  · intro p hp; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact prod_triple_eq_mul hp.1.ne (hp.1.trans hp.2).ne hp.2.ne x ▸ rfl

/-- Uniform bound $|\mathrm{cubicSineSum}\,K\,x| \le \binom{K}{3}$ for all $x \in \mathbb{R}^K$. -/
theorem abs_cubicSineSum_le (K : ℕ) (x : Fin K → ℝ) :
    |cubicSineSum K x| ≤ (Nat.choose K 3 : ℝ) := by
  rw [cubicSineSum_def]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun S _ ↦ Real.abs_sin_le_one _).trans (by simp [Finset.card_powersetCard]))

/-- For $|\varepsilon|\binom{K}{3} \le 1$, $1 + \varepsilon\,\mathrm{cubicSineSum}\,K\,x \ge 0$. -/
theorem one_add_mul_cubicSineSum_nonneg {K : ℕ} {ε : ℝ}
    (hε : |ε| * (Nat.choose K 3 : ℝ) ≤ 1) (x : Fin K → ℝ) :
    0 ≤ 1 + ε * cubicSineSum K x := by
  have habs : |ε * cubicSineSum K x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_cubicSineSum_le K x) (abs_nonneg ε)).trans hε
  linarith [(abs_le.mp habs).1]

/-- Standard Gaussian product measure $\gamma^{\otimes K}$ on `Fin K → ℝ`. -/
noncomputable def standardGaussianPi (K : ℕ) : Measure (Fin K → ℝ) :=
  Measure.pi fun _ : Fin K ↦ gaussianReal 0 1

/-- Definitional unfolding of `standardGaussianPi`. -/
theorem standardGaussianPi_def (K : ℕ) :
    standardGaussianPi K = Measure.pi fun _ : Fin K ↦ gaussianReal 0 1 := by rfl

/-- `standardGaussianPi K` is a probability measure for every $K \in \mathbb{N}$. -/
instance instIsProbabilityMeasureStandardGaussianPi (K : ℕ) :
    IsProbabilityMeasure (standardGaussianPi K) := by rw [standardGaussianPi_def]; infer_instance

/-- Perturbed Gaussian measure with weight $1 + \varepsilon \sum_{i < j < k} \sin(x_i x_j x_k)$. -/
noncomputable def perturbedGaussianMeasure (K : ℕ) (ε : ℝ) : Measure (Fin K → ℝ) :=
  (standardGaussianPi K).withDensity (fun x ↦ ENNReal.ofReal (1 + ε * cubicSineSum K x))

/-- Definitional unfolding of `perturbedGaussianMeasure`. -/
theorem perturbedGaussianMeasure_def (K : ℕ) (ε : ℝ) : perturbedGaussianMeasure K ε =
    (standardGaussianPi K).withDensity (fun x ↦ ENNReal.ofReal (1 + ε * cubicSineSum K x)) := by rfl

private theorem lintegral_volume_pi_fin_prod {m : ℕ} {f : Fin m → ℝ → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin m → ℝ, (∏ i : Fin m, f i (x i)) ∂(volume : Measure (Fin m → ℝ)) =
      ∏ i : Fin m, ∫⁻ t : ℝ, f i t ∂volume := by
  induction m with
  | zero => rw [volume_pi]; simp
  | succ m ih =>
    rw [volume_pi]
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ))
      0).symm
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have hcongr : (fun z : ℝ × (Fin m → ℝ) ↦ ∏ i : Fin (m + 1),
        f i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm z i)) =
        fun z : ℝ × (Fin m → ℝ) ↦ f 0 z.1 * ∏ i : Fin m, f i.succ (z.2 i) := by
      ext z; rw [Fin.prod_univ_succ]
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hprod_meas : Measurable fun y : Fin m → ℝ ↦ ∏ i : Fin m, f i.succ (y i) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ (hf i.succ).comp (measurable_pi_apply i)
    rw [hcongr, lintegral_prod_mul (hf 0).aemeasurable hprod_meas.aemeasurable,
      ← volume_pi, ih (fun i ↦ hf i.succ), Fin.prod_univ_succ]

/-- `standardGaussianPi K` has Lebesgue density $\prod_{i=1}^K p(x_i)$ where
$p = \mathrm{gaussianPDFReal}\,0\,1$. -/
theorem standardGaussianPi_eq_volume_withDensity (K : ℕ) :
    standardGaussianPi K =
      (volume : Measure (Fin K → ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (∏ i : Fin K, gaussianPDFReal 0 1 (x i))) := by
  rw [standardGaussianPi_def]
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator
      (fun x : Fin K → ℝ ↦ ENNReal.ofReal (∏ i : Fin K, gaussianPDFReal 0 1 (x i))) =
      fun x ↦ ∏ i : Fin K, (s i).indicator (gaussianPDF 0 1) (x i) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx, ENNReal.ofReal_prod_of_nonneg
        (fun i _ ↦ gaussianPDFReal_nonneg 0 1 (x i))]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [Set.indicator_of_mem (hx i (Set.mem_univ i)), gaussianPDF_def]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
      obtain ⟨i₀, hi₀⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  rw [hind, lintegral_volume_pi_fin_prod (fun i ↦ (measurable_gaussianPDF 0 1).indicator (hs i))]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [lintegral_indicator (hs i), ← gaussianReal_apply 0 one_ne_zero (s i)]

/-- Whenever $|\varepsilon| \binom{K}{3} \le 1$, `perturbedGaussianMeasure K ε` has Lebesgue density
$f(x) = \left(1 + \varepsilon \sum_{i < j < k} \sin(x_i x_j x_k)\right) \prod_{i=1}^K p(x_i)$. -/
theorem perturbedGaussianMeasure_eq_volume_withDensity {K : ℕ} {ε : ℝ}
    (hε : |ε| * (Nat.choose K 3 : ℝ) ≤ 1) :
    perturbedGaussianMeasure K ε =
      (volume : Measure (Fin K → ℝ)).withDensity (fun x ↦
        ENNReal.ofReal
          ((1 + ε * cubicSineSum K x) * ∏ i : Fin K, gaussianPDFReal 0 1 (x i))) := by
  have hp_meas : Measurable fun x : Fin K → ℝ ↦
      ENNReal.ofReal (∏ i : Fin K, gaussianPDFReal 0 1 (x i)) :=
    (Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i)).ennreal_ofReal
  have hw_meas : Measurable fun x : Fin K → ℝ ↦ ENNReal.ofReal (1 + ε * cubicSineSum K x) := by
    rw [funext (cubicSineSum_def K)]; fun_prop
  rw [perturbedGaussianMeasure_def, standardGaussianPi_eq_volume_withDensity K,
    ← withDensity_mul _ hp_meas hw_meas]
  congr 1; ext x
  rw [Pi.mul_apply, mul_comm, ENNReal.ofReal_mul (one_add_mul_cubicSineSum_nonneg hε x)]

private def flipCoord {K : ℕ} (m : Fin K) (x : Fin K → ℝ) : Fin K → ℝ :=
  Function.update x m (-x m)

private theorem measurable_flipCoord {K : ℕ} (m : Fin K) : Measurable (flipCoord m) :=
  measurable_pi_iff.mpr fun i ↦ by
    dsimp [flipCoord]
    by_cases him : i = m
    · subst him; simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne him]; fun_prop

private theorem measurePreserving_flipCoord (K : ℕ) (m : Fin K) :
    MeasurePreserving (flipCoord m) (standardGaussianPi K) (standardGaussianPi K) where
  measurable := measurable_flipCoord m
  map_eq := by
    rw [standardGaussianPi_def]
    let f : Fin K → ℝ → ℝ := fun i t ↦ if i = m then -t else t
    have hflip : flipCoord m = fun x i ↦ f i (x i) := by
      ext x i; by_cases him : i = m <;> simp [flipCoord, f, him]
    have hf_meas : ∀ i, AEMeasurable (f i) (gaussianReal 0 1) := fun i ↦ by
      dsimp [f]; by_cases him : i = m <;> simp only [him, ↓reduceIte] <;> fun_prop
    have hf_map : ∀ i, (gaussianReal 0 1).map (f i) = gaussianReal 0 1 := fun i ↦ by
      by_cases him : i = m
      · subst him; simpa [f] using gaussianReal_map_neg (μ := 0) (v := 1)
      · simp [f, him]
    have : ∀ i, SigmaFinite ((gaussianReal 0 1).map (f i)) := fun i ↦ by
      rw [hf_map i]; infer_instance
    rw [hflip, Measure.pi_map_pi hf_meas]
    simp_rw [hf_map]

private theorem sin_prod_flipCoord_of_mem {K : ℕ} {m : Fin K} {S : Finset (Fin K)}
    (hm : m ∈ S) (x : Fin K → ℝ) :
    Real.sin (∏ i ∈ S, flipCoord m x i) = -Real.sin (∏ i ∈ S, x i) := by
  have hprod : ∏ i ∈ S, flipCoord m x i = -(∏ i ∈ S, x i) := by
    rw [← Finset.mul_prod_erase S _ hm, ← Finset.mul_prod_erase S _ hm]
    have herase : ∏ i ∈ S.erase m, flipCoord m x i = ∏ i ∈ S.erase m, x i :=
      Finset.prod_congr rfl fun i hi ↦ by simp [flipCoord, (Finset.mem_erase.mp hi).1]
    rw [herase]; simp [flipCoord]
  rw [hprod, Real.sin_neg]

private theorem integral_mul_sin_prod_eq_zero_of_mem {K : ℕ} {m : Fin K} {S : Finset (Fin K)}
    (hm : m ∈ S) {g : (Fin K → ℝ) → ℝ} (hg_meas : Measurable g)
    (hg_inv : ∀ x, g (flipCoord m x) = g x) :
    ∫ x, g x * Real.sin (∏ i ∈ S, x i) ∂(standardGaussianPi K) = 0 := by
  let F : (Fin K → ℝ) → ℝ := fun x ↦ g x * Real.sin (∏ i ∈ S, x i)
  have hF_meas : Measurable F := hg_meas.mul
    (Real.continuous_sin.measurable.comp (Finset.measurable_prod S fun i _ ↦ measurable_pi_apply i))
  have hmp := measurePreserving_flipCoord K m
  have hI : ∫ x, F x ∂(standardGaussianPi K) = -∫ x, F x ∂(standardGaussianPi K) := by
    calc ∫ x, F x ∂(standardGaussianPi K)
        = ∫ y, F y ∂((standardGaussianPi K).map (flipCoord m)) := by rw [hmp.map_eq]
      _ = ∫ x, F (flipCoord m x) ∂(standardGaussianPi K) :=
          integral_map hmp.measurable.aemeasurable hF_meas.aestronglyMeasurable
      _ = ∫ x, -F x ∂(standardGaussianPi K) :=
          integral_congr_ae (ae_of_all _ fun x ↦ by
            dsimp [F]; rw [hg_inv x, sin_prod_flipCoord_of_mem hm x, mul_neg])
      _ = -∫ x, F x ∂(standardGaussianPi K) := integral_neg F
  linarith

private theorem integral_mul_one_add_cubicSineSum {K : ℕ} (ε : ℝ) {g : (Fin K → ℝ) → ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ 1) :
    ∫ x, g x * (1 + ε * cubicSineSum K x) ∂(standardGaussianPi K) =
      (∫ x, g x ∂(standardGaussianPi K)) +
        ε * ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard 3,
          ∫ x, g x * Real.sin (∏ i ∈ S, x i) ∂(standardGaussianPi K) := by
  have hg_int : Integrable g (standardGaussianPi K) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hg_bdd x)
  have hterm_int : ∀ S ∈ (Finset.univ : Finset (Fin K)).powersetCard 3,
      Integrable (fun x ↦ g x * Real.sin (∏ i ∈ S, x i)) (standardGaussianPi K) := fun S _ ↦ by
    have hsm : Measurable fun x : Fin K → ℝ ↦ g x * Real.sin (∏ i ∈ S, x i) := hg_meas.mul
      (Real.continuous_sin.measurable.comp
        (Finset.measurable_prod S fun i _ ↦ measurable_pi_apply i))
    refine Integrable.of_bound hsm.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [hg_bdd x, Real.abs_sin_le_one (∏ i ∈ S, x i), abs_nonneg (g x)]
  have hsum_int : Integrable (fun x ↦ ε * ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard 3,
      g x * Real.sin (∏ i ∈ S, x i)) (standardGaussianPi K) :=
    (integrable_finsetSum _ hterm_int).const_mul ε
  have hexp : (fun x ↦ g x * (1 + ε * cubicSineSum K x)) =
      fun x ↦ g x + ε * ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard 3,
        g x * Real.sin (∏ i ∈ S, x i) := by
    ext x; rw [cubicSineSum_def, mul_add, mul_one, ← mul_assoc, Finset.mul_sum]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ ↦ by ring
  rw [hexp, integral_add hg_int hsum_int, integral_const_mul, integral_finsetSum _ hterm_int]

private theorem map_perturbedGaussianMeasure_eq_of_card_le_two {K : ℕ} {ε : ℝ}
    (hε : |ε| * (Nat.choose K 3 : ℝ) ≤ 1) {α : Type*} [MeasurableSpace α]
    {π : (Fin K → ℝ) → α} (hπ : Measurable π) {A : Finset (Fin K)} (hA : A.card ≤ 2)
    (hπ_inv : ∀ x, ∀ m ∉ A, π (flipCoord m x) = π x) :
    (perturbedGaussianMeasure K ε).map π = (standardGaussianPi K).map π := by
  let w : (Fin K → ℝ) → ℝ := fun x ↦ 1 + ε * cubicSineSum K x
  have hw_meas : Measurable w := by dsimp [w]; rw [funext (cubicSineSum_def K)]; fun_prop
  have hw_nn : ∀ x, 0 ≤ w x := one_add_mul_cubicSineSum_nonneg hε
  have hw_bdd : ∀ x, |w x| ≤ 2 := fun x ↦ by
    have habs : |ε * cubicSineSum K x| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_cubicSineSum_le K x) (abs_nonneg ε)).trans hε
    rw [abs_of_nonneg (hw_nn x)]; linarith [(abs_le.mp habs).2]
  refine Measure.ext fun B hB ↦ ?_
  let E : Set (Fin K → ℝ) := π ⁻¹' B
  have hE : MeasurableSet E := hB.preimage hπ
  rw [Measure.map_apply hπ hB, Measure.map_apply hπ hB, perturbedGaussianMeasure_def,
    withDensity_apply _ hE]
  have hw_int : Integrable w ((standardGaussianPi K).restrict E) :=
    Integrable.of_bound hw_meas.aestronglyMeasurable 2
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hw_bdd x)
  rw [← ofReal_integral_eq_lintegral_ofReal hw_int (ae_of_all _ hw_nn), ← integral_indicator hE]
  let g : (Fin K → ℝ) → ℝ := E.indicator 1
  have hg_meas : Measurable g := measurable_const.indicator hE
  have hg_bdd : ∀ x, |g x| ≤ 1 := fun x ↦ by by_cases hx : x ∈ E <;> simp [g, hx]
  have hind_eq : E.indicator w = fun x ↦ g x * w x := by
    ext x; by_cases hx : x ∈ E <;> simp [g, hx]
  rw [hind_eq, integral_mul_one_add_cubicSineSum ε hg_meas hg_bdd]
  have hzero : ∀ S ∈ (Finset.univ : Finset (Fin K)).powersetCard 3,
      ∫ x, g x * Real.sin (∏ i ∈ S, x i) ∂(standardGaussianPi K) = 0 := fun S hS ↦ by
    rw [Finset.mem_powersetCard] at hS
    have hnot_sub : ¬ S ⊆ A := fun hsub ↦ by have := Finset.card_le_card hsub; omega
    obtain ⟨m, hmS, hmA⟩ := Finset.not_subset.mp hnot_sub
    refine integral_mul_sin_prod_eq_zero_of_mem hmS hg_meas fun x ↦ ?_
    have hmem_iff : flipCoord m x ∈ E ↔ x ∈ E := by
      change π (flipCoord m x) ∈ B ↔ π x ∈ B; rw [hπ_inv x m hmA]
    by_cases hx : x ∈ E
    · simp [g, hx, hmem_iff.mpr hx]
    · simp [g, hx, mt hmem_iff.mp hx]
  rw [Finset.sum_eq_zero hzero, mul_zero, add_zero]
  simp only [g, integral_indicator_one hE]
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- Whenever $|\varepsilon| \binom{K}{3} \le 1$, `perturbedGaussianMeasure K ε` is a probability
measure on `Fin K → ℝ`. -/
theorem isProbabilityMeasure_perturbedGaussianMeasure {K : ℕ} {ε : ℝ}
    (hε : |ε| * (Nat.choose K 3 : ℝ) ≤ 1) :
    IsProbabilityMeasure (perturbedGaussianMeasure K ε) where
  measure_univ := by
    have hmap := map_perturbedGaussianMeasure_eq_of_card_le_two hε
      (π := fun _ : Fin K → ℝ ↦ ()) measurable_const (A := ∅) (by simp) (fun _ _ _ ↦ rfl)
    simpa [Measure.map_apply measurable_const MeasurableSet.univ] using
      congrArg (fun ν : Measure Unit ↦ ν Set.univ) hmap

/-- Whenever $0 \le \varepsilon$ and $\varepsilon \le \binom{K}{3}^{-1}$, the bound
$|\varepsilon| \binom{K}{3} \le 1$ holds. -/
theorem abs_mul_choose_three_le_one_of_le_inv {K : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ ((Nat.choose K 3 : ℝ))⁻¹) :
    |ε| * (Nat.choose K 3 : ℝ) ≤ 1 := by
  rw [abs_of_nonneg hε0]
  by_cases hchoose : Nat.choose K 3 = 0
  · simp [hchoose]
  · have hpos : (0 : ℝ) < Nat.choose K 3 := by positivity
    exact (mul_le_mul_of_nonneg_right hε1 hpos.le).trans_eq (inv_mul_cancel₀ hpos.ne')

private theorem cubicSineSum_comp_perm (K : ℕ) (σ : Equiv.Perm (Fin K)) (x : Fin K → ℝ) :
    cubicSineSum K (fun i ↦ x (σ i)) = cubicSineSum K x := by
  rw [cubicSineSum_def, cubicSineSum_def]
  refine Finset.sum_bij (fun S _ ↦ S.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS; rw [Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.subset_univ _, (Finset.card_map _).trans hS.2⟩
  · intro S₁ _ S₂ _ heq; exact Finset.map_injective σ.toEmbedding heq
  · intro T hT; rw [Finset.mem_powersetCard] at hT
    exact ⟨T.map σ.symm.toEmbedding,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.card_map _).trans hT.2⟩,
      by ext i; simp⟩
  · intro S _; rw [Finset.prod_map]; rfl

/-- Finite exchangeability of `perturbedGaussianMeasure K ε` under coordinate permutations. -/
theorem map_perm_perturbedGaussianMeasure (K : ℕ) (ε : ℝ) (σ : Equiv.Perm (Fin K)) :
    (perturbedGaussianMeasure K ε).map (fun x i ↦ x (σ i)) = perturbedGaussianMeasure K ε := by
  let reidx : (Fin K → ℝ) → (Fin K → ℝ) := fun x i ↦ x (σ i)
  have hreidx_meas : Measurable reidx := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i)
  have hstd_inv : (standardGaussianPi K).map reidx = standardGaussianPi K := by
    rw [standardGaussianPi_def,
      show reidx = ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin K ↦ ℝ) σ.symm) by
        ext x i; simp [reidx, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]]
    exact (measurePreserving_piCongrLeft (fun _ : Fin K ↦ gaussianReal 0 1) σ.symm).map_eq
  let d : (Fin K → ℝ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (1 + ε * cubicSineSum K x)
  have hd_meas : Measurable d := by dsimp [d]; rw [funext (cubicSineSum_def K)]; fun_prop
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.map_apply hreidx_meas hB, perturbedGaussianMeasure_def,
    withDensity_apply _ (hB.preimage hreidx_meas), withDensity_apply _ hB,
    ← lintegral_indicator (hB.preimage hreidx_meas), ← lintegral_indicator hB]
  have hind : (reidx ⁻¹' B).indicator d = fun x ↦ B.indicator d (reidx x) := by
    ext x
    by_cases hx : reidx x ∈ B
    · have hx' : x ∈ reidx ⁻¹' B := hx
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx]
      dsimp only [d, reidx]; rw [cubicSineSum_comp_perm K σ x]
    · have hx' : x ∉ reidx ⁻¹' B := hx
      rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
  rw [hind, ← lintegral_map (hd_meas.indicator hB) hreidx_meas, hstd_inv]

/-- For $|\varepsilon|\binom{K}{3} \le 1$, each coordinate under `perturbedGaussianMeasure K ε`
has standard normal law `gaussianReal 0 1`. -/
theorem hasLaw_coord_perturbedGaussianMeasure {K : ℕ} {ε : ℝ}
    (hε : |ε| * (Nat.choose K 3 : ℝ) ≤ 1) (i : Fin K) :
    HasLaw (fun x : Fin K → ℝ ↦ x i) (gaussianReal 0 1) (perturbedGaussianMeasure K ε) where
  aemeasurable := (measurable_pi_apply i).aemeasurable
  map_eq := by
    have hmap := map_perturbedGaussianMeasure_eq_of_card_le_two hε (measurable_pi_apply i)
      (A := {i}) (by simp) fun x m hm ↦ by
        simp only [Finset.mem_singleton] at hm; simp [flipCoord, Ne.symm hm]
    rw [hmap, standardGaussianPi_def]
    exact (measurePreserving_eval (fun _ : Fin K ↦ gaussianReal 0 1) i).map_eq

/-- Every coordinate under `perturbedGaussianMeasure K ε` has expectation zero when
$|\varepsilon| \binom{K}{3} \le 1$. -/
theorem integral_coord_perturbedGaussianMeasure {K : ℕ} {ε : ℝ}
    (hε : |ε| * (Nat.choose K 3 : ℝ) ≤ 1) (i : Fin K) :
    ∫ x, x i ∂(perturbedGaussianMeasure K ε) = 0 := by
  rw [(hasLaw_coord_perturbedGaussianMeasure hε i).integral_eq, integral_id_gaussianReal]

private theorem hasEquicorrGaussianLaw_standardGaussianPi (K : ℕ) :
    HasEquicorrGaussianLaw (fun i (x : Fin K → ℝ) ↦ x i) 0 (standardGaussianPi K) := by
  rw [hasEquicorrGaussianLaw_iff_hasLaw_multivariateGaussian]
  refine ⟨posSemidef_equicorrMatrix ⟨le_rfl, zero_le_one⟩,
    ⟨(MeasurableEquiv.toLp 2 (Fin K → ℝ)).measurable.aemeasurable, ?_⟩⟩
  have hmat : equicorrMatrix K 0 = (1 : Matrix (Fin K) (Fin K) ℝ) := by
    ext i j; rw [equicorrMatrix_apply, Matrix.one_apply]
  rw [standardGaussianPi_def, hmat, multivariateGaussian_zero_one]; exact map_pi_eq_stdGaussian

/-- Whenever $|\varepsilon| \binom{K}{3} \le 1$ and $i \ne j$, $(x_i, x_j)$ under
`perturbedGaussianMeasure K ε` is centered bivariate Gaussian with covariance $I_{2 \times 2}$. -/
theorem hasEquicorrGaussianLaw_pair_perturbedGaussianMeasure {K : ℕ} {ε : ℝ}
    (hε : |ε| * (Nat.choose K 3 : ℝ) ≤ 1) {i j : Fin K} (hij : i ≠ j) :
    HasEquicorrGaussianLaw ![fun x : Fin K → ℝ ↦ x i, fun x : Fin K → ℝ ↦ x j] 0
      (perturbedGaussianMeasure K ε) := by
  let f : Fin 2 → Fin K := ![i, j]
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [f]
  have hstd_pair := (hasEquicorrGaussianLaw_standardGaussianPi K).comp_injective hf_inj
  rw [hasEquicorrGaussianLaw_iff_hasLaw_multivariateGaussian] at hstd_pair
  let π : (Fin K → ℝ) → EuclideanSpace ℝ (Fin 2) := fun x ↦ toLp 2 fun r : Fin 2 ↦ x (f r)
  have hπ_meas : Measurable π := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (f r))
  have hcard : ({i, j} : Finset (Fin K)).card ≤ 2 := (Finset.card_insert_le i {j}).trans (by simp)
  have hmap := map_perturbedGaussianMeasure_eq_of_card_le_two hε hπ_meas (A := {i, j}) hcard
    fun x m hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      ext r; fin_cases r <;> simp [π, f, flipCoord, Ne.symm hm.1, Ne.symm hm.2]
  have hpert : HasEquicorrGaussianLaw (fun r : Fin 2 ↦ fun x : Fin K → ℝ ↦ x (f r)) 0
      (perturbedGaussianMeasure K ε) :=
    hasEquicorrGaussianLaw_iff_hasLaw_multivariateGaussian.mpr
      ⟨hstd_pair.1, ⟨hπ_meas.aemeasurable, hmap.trans hstd_pair.2.map_eq⟩⟩
  have hfun : (![fun x : Fin K → ℝ ↦ x i, fun x : Fin K → ℝ ↦ x j] : Fin 2 → (Fin K → ℝ) → ℝ) =
      fun r x ↦ x (f r) := by ext r x; fin_cases r <;> rfl
  rwa [hfun]

private theorem map_neg_eq_self_of_hasGaussianLaw_fin_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → Fin 3 → ℝ} (hY : HasGaussianLaw Y P)
    (hmean : ∀ r : Fin 3, P[fun ω ↦ Y ω r] = 0) :
    P.map (fun ω ↦ -Y ω) = P.map Y := by
  have := hY.isProbabilityMeasure
  let Z : Ω → EuclideanSpace ℝ (Fin 3) := fun ω ↦ toLp 2 (Y ω)
  have hZ : HasGaussianLaw Z P := by
    simpa [Z] using (hY : HasGaussianLaw (fun ω r ↦ Y ω r) P).toLp_pi 2
  have hZ_neg : HasGaussianLaw (fun ω ↦ -Z ω) P := hZ.fun_neg
  have hZ_eq : P.map (fun ω ↦ -Z ω) = P.map Z := by
    refine Measure.ext_of_charFun <| funext fun t ↦ ?_
    rw [hZ_neg.charFun_map_eq t, hZ.charFun_map_eq t]
    have hinner_eq : ∀ ω, (⟪t, Z ω⟫ : ℝ) = ∑ r : Fin 3, t r * Y ω r := fun ω ↦ by
      simp [Z, PiLp.inner_apply, mul_comm]
    have hinner_neg : (fun ω ↦ (⟪t, -Z ω⟫ : ℝ)) = fun ω ↦ -⟪t, Z ω⟫ :=
      funext fun ω ↦ inner_neg_right t (Z ω)
    have hmZ : P[fun ω ↦ (⟪t, Z ω⟫ : ℝ)] = 0 := by
      simp_rw [hinner_eq]
      rw [integral_finsetSum Finset.univ fun r _ ↦ (hY.eval r).integrable.const_mul (t r)]
      simp [integral_const_mul, hmean]
    have hmZ_neg : P[fun ω ↦ (⟪t, -Z ω⟫ : ℝ)] = 0 := by rw [hinner_neg, integral_neg, hmZ, neg_zero]
    have hvar : Var[fun ω ↦ (⟪t, -Z ω⟫ : ℝ); P] = Var[fun ω ↦ (⟪t, Z ω⟫ : ℝ); P] := by
      rw [hinner_neg]; exact variance_fun_neg
    rw [hmZ_neg, hmZ, hvar]
  rw [show (fun ω ↦ -Y ω) = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ∘ (fun ω ↦ -Z ω) from rfl,
    show Y = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ∘ Z from rfl,
    ← AEMeasurable.map_map_of_aemeasurable
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable.aemeasurable hZ_neg.aemeasurable,
    ← AEMeasurable.map_map_of_aemeasurable
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable.aemeasurable hZ.aemeasurable, hZ_eq]

private theorem integral_sin_mul_sq_pos {K : ℕ} (i j k : Fin K) :
    0 < ∫ x, (Real.sin (x i * x j * x k)) ^ 2 ∂(standardGaussianPi K) := by
  have : Measure.IsOpenPosMeasure (gaussianReal 0 1) :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  rw [standardGaussianPi_def]
  let μ : Measure (Fin K → ℝ) := Measure.pi fun _ : Fin K ↦ gaussianReal 0 1
  let f : (Fin K → ℝ) → ℝ := fun x ↦ (Real.sin (x i * x j * x k)) ^ 2
  have hf_cont : Continuous f := by fun_prop
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf_cont.measurable.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact Real.sin_sq_le_one _)
  let x₀ : Fin K → ℝ := fun _ ↦ 1
  have hfx₀ : 0 < f x₀ := by
    dsimp [f, x₀]; rw [mul_one, mul_one]
    exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi]))
  let U : Set (Fin K → ℝ) := {x | f x₀ / 2 < f x}
  have hU_open : IsOpen U := isOpen_lt continuous_const hf_cont
  have hμU_real_pos : 0 < μ.real U := ENNReal.toReal_pos
    (hU_open.measure_ne_zero μ ⟨x₀, by dsimp [U]; linarith⟩) (measure_ne_top μ U)
  have hind_le : U.indicator (fun _ ↦ f x₀ / 2) ≤ f := fun x ↦ by
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]; exact le_of_lt hx
    · rw [Set.indicator_of_notMem hx]; exact sq_nonneg _
  have hind_int : Integrable (U.indicator fun _ : Fin K → ℝ ↦ f x₀ / 2) μ :=
    (integrable_const (f x₀ / 2)).indicator hU_open.measurableSet
  have hpos_low : 0 < ∫ x, U.indicator (fun _ ↦ f x₀ / 2) x ∂μ := by
    rw [integral_indicator_const _ hU_open.measurableSet, smul_eq_mul]; positivity
  exact hpos_low.trans_le (integral_mono hind_int hf_int hind_le)

/-- Whenever $|\varepsilon| \binom{K}{3} \le 1$ and $\varepsilon \ne 0$, no triple of pairwise
distinct coordinates $(x_i, x_j, x_k)$ is jointly Gaussian under `perturbedGaussianMeasure K ε`. -/
theorem not_hasGaussianLaw_triple_perturbedGaussianMeasure {K : ℕ} {ε : ℝ}
    (hε : |ε| * (Nat.choose K 3 : ℝ) ≤ 1) (hε_ne : ε ≠ 0)
    {i j k : Fin K} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ HasGaussianLaw (fun x : Fin K → ℝ ↦ ![x i, x j, x k]) (perturbedGaussianMeasure K ε) := by
  intro hG
  let P := perturbedGaussianMeasure K ε
  have : IsProbabilityMeasure P := isProbabilityMeasure_perturbedGaussianMeasure hε
  let Y : (Fin K → ℝ) → Fin 3 → ℝ := fun x ↦ ![x i, x j, x k]
  have hY_meas : Measurable Y := measurable_pi_iff.mpr fun r ↦ by
    fin_cases r <;> simpa [Y] using measurable_pi_apply _
  have hmean : ∀ r : Fin 3, P[fun x ↦ Y x r] = 0 := fun r ↦ by
    fin_cases r <;> exact integral_coord_perturbedGaussianMeasure hε _
  have hmap_neg : P.map (fun x ↦ -Y x) = P.map Y :=
    map_neg_eq_self_of_hasGaussianLaw_fin_three hG hmean
  let φ : (Fin 3 → ℝ) → ℝ := fun y ↦ Real.sin (y 0 * y 1 * y 2)
  have hφ_meas : Measurable φ := by fun_prop
  have hsin_zero : ∫ x, Real.sin (x i * x j * x k) ∂P = 0 := by
    change ∫ x, φ (Y x) ∂P = 0
    have hodd : ∀ x : Fin K → ℝ, φ (-Y x) = -φ (Y x) := fun x ↦ by
      dsimp [φ, Y]
      rw [show (-x i) * (-x j) * (-x k) = -(x i * x j * x k) by ring, Real.sin_neg]
    have heq : ∫ x, φ (Y x) ∂P = -∫ x, φ (Y x) ∂P := by
      calc ∫ x, φ (Y x) ∂P
          = ∫ y, φ y ∂(P.map Y) :=
              (integral_map hY_meas.aemeasurable hφ_meas.aestronglyMeasurable).symm
        _ = ∫ y, φ y ∂(P.map fun x ↦ -Y x) := by rw [hmap_neg]
        _ = ∫ x, φ (-Y x) ∂P := integral_map hY_meas.neg.aemeasurable hφ_meas.aestronglyMeasurable
        _ = ∫ x, -φ (Y x) ∂P := integral_congr_ae (ae_of_all _ hodd)
        _ = -∫ x, φ (Y x) ∂P := integral_neg _
    linarith
  let d : (Fin K → ℝ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (1 + ε * cubicSineSum K x)
  have hd_meas : Measurable d := by dsimp [d]; rw [funext (cubicSineSum_def K)]; fun_prop
  let g₀ : (Fin K → ℝ) → ℝ := fun x ↦ Real.sin (x i * x j * x k)
  have hg₀_meas : Measurable g₀ := by fun_prop
  have hg₀_bdd : ∀ x, |g₀ x| ≤ 1 := fun _ ↦ Real.abs_sin_le_one _
  have hsin_P : ∫ x, Real.sin (x i * x j * x k) ∂P =
      ∫ x, g₀ x * (1 + ε * cubicSineSum K x) ∂(standardGaussianPi K) := by
    dsimp [P]
    rw [perturbedGaussianMeasure_def, integral_withDensity_eq_integral_toReal_smul hd_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [d, g₀]
    rw [ENNReal.toReal_ofReal (one_add_mul_cubicSineSum_nonneg hε x), smul_eq_mul, mul_comm]
  let T₀ : Finset (Fin K) := {i, j, k}
  have hT₀_mem : T₀ ∈ (Finset.univ : Finset (Fin K)).powersetCard 3 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_pair_insert_eq_three hij hik hjk⟩
  have hg₀_eq_T₀ : ∀ x, g₀ x = Real.sin (∏ l ∈ T₀, x l) := fun x ↦ by
    dsimp [g₀, T₀]; rw [prod_triple_eq_mul hij hik hjk]
  have hint_g₀ : ∫ x, g₀ x ∂(standardGaussianPi K) = 0 := by
    rw [show g₀ = fun x : Fin K → ℝ ↦ (1 : ℝ) * Real.sin (∏ l ∈ T₀, x l) by
      ext x; rw [one_mul, hg₀_eq_T₀ x]]
    exact integral_mul_sin_prod_eq_zero_of_mem (m := i) (by simp [T₀]) measurable_const
      (fun _ ↦ rfl)
  have herase_zero : ∀ S ∈ ((Finset.univ : Finset (Fin K)).powersetCard 3).erase T₀,
      ∫ x, g₀ x * Real.sin (∏ l ∈ S, x l) ∂(standardGaussianPi K) = 0 := fun S hS ↦ by
    obtain ⟨hS_ne, hS_mem⟩ := Finset.mem_erase.mp hS
    rw [Finset.mem_powersetCard] at hS_mem
    have hnot_sub : ¬ S ⊆ T₀ := fun hsub ↦
      hS_ne (Finset.eq_of_subset_of_card_le hsub
        (by rw [card_pair_insert_eq_three hij hik hjk, hS_mem.2]))
    obtain ⟨m, hmS, hmT₀⟩ := Finset.not_subset.mp hnot_sub
    simp only [T₀, Finset.mem_insert, Finset.mem_singleton, not_or] at hmT₀
    refine integral_mul_sin_prod_eq_zero_of_mem hmS hg₀_meas fun x ↦ ?_
    simp [g₀, flipCoord, Ne.symm hmT₀.1, Ne.symm hmT₀.2.1, Ne.symm hmT₀.2.2]
  have hval : ∫ x, Real.sin (x i * x j * x k) ∂P =
      ε * ∫ x, (Real.sin (x i * x j * x k)) ^ 2 ∂(standardGaussianPi K) := by
    rw [hsin_P, integral_mul_one_add_cubicSineSum ε hg₀_meas hg₀_bdd, hint_g₀, zero_add,
      ← Finset.add_sum_erase _ _ hT₀_mem, Finset.sum_eq_zero herase_zero, add_zero]
    congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [g₀]; rw [← hg₀_eq_T₀ x]; dsimp only [g₀]; rw [sq]
  rw [hval] at hsin_zero
  exact mul_ne_zero hε_ne (integral_sin_mul_sq_pos i j k).ne' hsin_zero

/-- For every finite $K \in \mathbb{N}$, there exists a permutation-exchangeable probability law on
`Fin K → ℝ` with centered standard normal 1D marginals and $I_{2 \times 2}$ bivariate Gaussian
pairs such that no pairwise-distinct triple is jointly Gaussian. -/
theorem exists_finite_exchangeable_pairwise_gaussian_no_triple_gaussian (K : ℕ) :
    ∃ (P : Measure (Fin K → ℝ)),
      IsProbabilityMeasure P ∧
      (∀ σ : Equiv.Perm (Fin K), P.map (fun x i ↦ x (σ i)) = P) ∧
      (∀ i : Fin K, ∫ x, x i ∂P = 0) ∧
      (∀ i : Fin K, HasLaw (fun x ↦ x i) (gaussianReal 0 1) P) ∧
      (∀ i j : Fin K, i ≠ j → HasEquicorrGaussianLaw ![fun x ↦ x i, fun x ↦ x j] 0 P) ∧
      (∀ i j k : Fin K, i ≠ j → i ≠ k → j ≠ k →
        ¬ HasGaussianLaw (fun x ↦ ![x i, x j, x k]) P) := by
  by_cases hK : 3 ≤ K
  · have hc_pos : (0 : ℝ) < Nat.choose K 3 := by exact_mod_cast Nat.choose_pos hK
    let ε : ℝ := (2 * (Nat.choose K 3 : ℝ))⁻¹
    have hε_ne : ε ≠ 0 := by dsimp [ε]; positivity
    have hε_le : |ε| * (Nat.choose K 3 : ℝ) ≤ 1 := by
      dsimp [ε]; rw [abs_of_pos (by positivity)]
      have hhalf : (2 * (Nat.choose K 3 : ℝ))⁻¹ * (Nat.choose K 3 : ℝ) = 1 / 2 := by
        field_simp [hc_pos.ne']
      linarith
    exact ⟨perturbedGaussianMeasure K ε, isProbabilityMeasure_perturbedGaussianMeasure hε_le,
      map_perm_perturbedGaussianMeasure K ε, integral_coord_perturbedGaussianMeasure hε_le,
      hasLaw_coord_perturbedGaussianMeasure hε_le,
      fun i j hij ↦ hasEquicorrGaussianLaw_pair_perturbedGaussianMeasure hε_le hij,
      fun i j k hij hik hjk ↦
        not_hasGaussianLaw_triple_perturbedGaussianMeasure hε_le hε_ne hij hik hjk⟩
  · have hε0 : |(0 : ℝ)| * (Nat.choose K 3 : ℝ) ≤ 1 := by simp
    refine ⟨perturbedGaussianMeasure K 0, isProbabilityMeasure_perturbedGaussianMeasure hε0,
      map_perm_perturbedGaussianMeasure K 0, integral_coord_perturbedGaussianMeasure hε0,
      hasLaw_coord_perturbedGaussianMeasure hε0,
      fun i j hij ↦ hasEquicorrGaussianLaw_pair_perturbedGaussianMeasure hε0 hij,
      fun i j k hij hik hjk ↦ False.elim ?_⟩
    have hcard3 := card_pair_insert_eq_three hij hik hjk
    have hcardK : ({i, j, k} : Finset (Fin K)).card ≤ K := by
      simpa using Finset.card_le_univ ({i, j, k} : Finset (Fin K))
    omega

end FinitePerturbationExample

/-! ### 3. Random-variance infinitely divisible Gaussian mixture -/

section RandomVarianceExample

/-- Sample space $(\Omega_0 \times \mathbb{R}) \times \mathbb{N}^{\mathbb{R}}$ for random-variance
Gaussian mixtures. -/
abbrev RandomVarSample (Ω₀ : Type*) : Type _ := (Ω₀ × ℝ) × (ℕ → ℝ)

/-- Joint product measure $(P_0 \otimes \gamma) \otimes \gamma^{\otimes \mathbb{N}}$ on
`RandomVarSample Ω₀`. -/
noncomputable def randomVarMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) :
    Measure (RandomVarSample Ω₀) :=
  (P₀.prod (gaussianReal 0 1)).prod (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1)

/-- Definitional unfolding of `randomVarMeasure`. -/
theorem randomVarMeasure_def {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) :
    randomVarMeasure P₀ =
      (P₀.prod (gaussianReal 0 1)).prod (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) := by rfl

/-- `randomVarMeasure P₀` is a probability measure whenever `P₀` is a probability measure. -/
instance instIsProbabilityMeasureRandomVarMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] : IsProbabilityMeasure (randomVarMeasure P₀) := by
  rw [randomVarMeasure_def]; infer_instance

/-- Random conditional variance $V(\omega) = V(\omega_{1, 1})$ on `RandomVarSample Ω₀`. -/
def randomVarVariance {Ω₀ : Type*} (V : Ω₀ → ℝ) (ω : RandomVarSample Ω₀) : ℝ := V ω.1.1

/-- Definitional unfolding of `randomVarVariance`. -/
theorem randomVarVariance_def {Ω₀ : Type*} (V : Ω₀ → ℝ) : randomVarVariance V = fun ω ↦ V ω.1.1 :=
  by rfl

@[simp, grind =]
theorem randomVarVariance_apply {Ω₀ : Type*} (V : Ω₀ → ℝ) (ω : RandomVarSample Ω₀) :
    randomVarVariance V ω = V ω.1.1 := by rfl

/-- Random conditional mean $M(\omega) = \sqrt{1 - V(\omega_{1, 1})}\,\omega_{1, 2}$. -/
noncomputable def randomVarMean {Ω₀ : Type*} (V : Ω₀ → ℝ) (ω : RandomVarSample Ω₀) : ℝ :=
  Real.sqrt (1 - V ω.1.1) * ω.1.2

/-- Definitional unfolding of `randomVarMean`. -/
theorem randomVarMean_def {Ω₀ : Type*} (V : Ω₀ → ℝ) :
    randomVarMean V = fun ω ↦ Real.sqrt (1 - V ω.1.1) * ω.1.2 := by rfl

@[simp, grind =]
theorem randomVarMean_apply {Ω₀ : Type*} (V : Ω₀ → ℝ) (ω : RandomVarSample Ω₀) :
    randomVarMean V ω = Real.sqrt (1 - V ω.1.1) * ω.1.2 := by rfl

/-- Mixture sequence $X_n(\omega) = M(\omega) + \sqrt{V(\omega_{1, 1})}\,\omega_{2, n}$. -/
noncomputable def randomVarProcess {Ω₀ : Type*} (V : Ω₀ → ℝ) (n : ℕ)
    (ω : RandomVarSample Ω₀) : ℝ := randomVarMean V ω + Real.sqrt (V ω.1.1) * ω.2 n

/-- Definitional unfolding of `randomVarProcess`. -/
theorem randomVarProcess_def {Ω₀ : Type*} (V : Ω₀ → ℝ) (n : ℕ) :
    randomVarProcess V n = fun ω ↦ randomVarMean V ω + Real.sqrt (V ω.1.1) * ω.2 n := by rfl

@[simp, grind =]
theorem randomVarProcess_apply {Ω₀ : Type*} (V : Ω₀ → ℝ) (n : ℕ) (ω : RandomVarSample Ω₀) :
    randomVarProcess V n ω = randomVarMean V ω + Real.sqrt (V ω.1.1) * ω.2 n := by rfl

/-- Directing random probability measure $\eta(\omega) = \mathcal{N}(M(\omega), V(\omega))$. -/
noncomputable def randomVarDirecting {Ω₀ : Type*} (V : Ω₀ → ℝ) (ω : RandomVarSample Ω₀) :
    ProbabilityMeasure ℝ := ⟨gaussianReal (randomVarMean V ω) (V ω.1.1).toNNReal, inferInstance⟩

/-- Definitional unfolding of `randomVarDirecting`. -/
theorem randomVarDirecting_def {Ω₀ : Type*} (V : Ω₀ → ℝ) (ω : RandomVarSample Ω₀) :
    randomVarDirecting V ω =
      ⟨gaussianReal (randomVarMean V ω) (V ω.1.1).toNNReal, inferInstance⟩ := by rfl

@[simp, grind =]
theorem coe_randomVarDirecting {Ω₀ : Type*} (V : Ω₀ → ℝ) (ω : RandomVarSample Ω₀) :
    (randomVarDirecting V ω : Measure ℝ) =
      gaussianReal (randomVarMean V ω) (V ω.1.1).toNNReal := by rfl

/-- Convolution decomposition $\eta = \delta_M * \gamma_V$ of `randomVarDirecting`. -/
theorem randomVarDirecting_eq_dirac_conv_gaussianReal {Ω₀ : Type*} (V : Ω₀ → ℝ)
    (ω : RandomVarSample Ω₀) : (randomVarDirecting V ω : Measure ℝ) =
      Measure.dirac (randomVarMean V ω) ∗ gaussianReal 0 (randomVarVariance V ω).toNNReal := by simp

/-- Conditional on $\omega_0 \in \Omega_0$, `randomVarMean V` has centered Gaussian law
`gaussianReal 0 (1 - V ω₀).toNNReal`. -/
theorem map_randomVarMean_eq_bind {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    {V : Ω₀ → ℝ} (hV_meas : Measurable V) (hV_mem : ∀ ω₀, V ω₀ ∈ Set.Ioo (0 : ℝ) 1) :
    (randomVarMeasure P₀).map (fun ω ↦ (ω.1.1, randomVarMean V ω)) =
      P₀.bind fun ω₀ ↦ (Measure.dirac ω₀).prod (gaussianReal 0 (1 - V ω₀).toNNReal) := by
  let g : Ω₀ × ℝ → Ω₀ × ℝ := fun u ↦ (u.1, Real.sqrt (1 - V u.1) * u.2)
  have hg_meas : Measurable g := measurable_fst.prodMk
    ((Real.continuous_sqrt.measurable.comp
      (measurable_const.sub (hV_meas.comp measurable_fst))).mul measurable_snd)
  rw [show (fun ω : RandomVarSample Ω₀ ↦ (ω.1.1, randomVarMean V ω)) = g ∘ Prod.fst from rfl,
    randomVarMeasure_def, ← Measure.map_map hg_meas measurable_fst]
  simp only [Measure.map_fst_prod, measure_univ, one_smul]
  have hker_meas : Measurable fun ω₀ : Ω₀ ↦
      (Measure.dirac ω₀).prod (gaussianReal 0 (1 - V ω₀).toNNReal) := by
    let p_dirac : Ω₀ → FiniteMeasure Ω₀ := fun ω₀ ↦ ⟨Measure.dirac ω₀, inferInstance⟩
    let p_gauss : Ω₀ → FiniteMeasure ℝ :=
      fun ω₀ ↦ ⟨gaussianReal 0 (1 - V ω₀).toNNReal, inferInstance⟩
    have hd : Measurable p_dirac := Measure.measurable_dirac.subtype_mk
    have hg : Measurable p_gauss :=
      (measurable_gaussianReal.comp (measurable_const.prodMk
        (measurable_real_toNNReal.comp (measurable_const.sub hV_meas)))).subtype_mk
    exact FiniteMeasure.measurable_fun_prod.comp (hd.prodMk hg)
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hg_meas hs, Measure.prod_apply (hg_meas hs),
    Measure.bind_apply hs hker_meas.aemeasurable]
  refine lintegral_congr fun ω₀ ↦ ?_
  rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hs]
  have h1V_nn : 0 ≤ 1 - V ω₀ := sub_nonneg.mpr (hV_mem ω₀).2.le
  have hmap_ω₀ : (gaussianReal 0 1).map (Real.sqrt (1 - V ω₀) * ·) =
      gaussianReal 0 (1 - V ω₀).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1; ext; simp [Real.sq_sqrt h1V_nn, Real.coe_toNNReal _ h1V_nn]
  rw [← hmap_ω₀, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]; rfl

/-- Under `randomVarMeasure P₀`, `randomVarProcess V` is conditionally i.i.d. given
`randomVarDirecting V`. -/
theorem conditionallyIIDWith_randomVarProcess {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    {V : Ω₀ → ℝ} (hV_meas : Measurable V) (hV_mem : ∀ ω₀, V ω₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ConditionallyIIDWith (randomVarMeasure P₀) (randomVarProcess V) (randomVarDirecting V) := by
  let P_fam : Ω₀ × ℝ → ProbabilityMeasure ℝ :=
    fun u ↦ ⟨gaussianReal (Real.sqrt (1 - V u.1) * u.2) (V u.1).toNNReal, inferInstance⟩
  have hmean_meas : Measurable fun u : Ω₀ × ℝ ↦ Real.sqrt (1 - V u.1) * u.2 :=
    (Real.continuous_sqrt.measurable.comp
      (measurable_const.sub (hV_meas.comp measurable_fst))).mul measurable_snd
  have hP_meas : Measurable P_fam :=
    (measurable_gaussianReal.comp
      (hmean_meas.prodMk (measurable_real_toNNReal.comp (hV_meas.comp measurable_fst)))).subtype_mk
  let h : Ω₀ × ℝ → ℝ → ℝ := fun u z ↦ Real.sqrt (1 - V u.1) * u.2 + Real.sqrt (V u.1) * z
  have hh_meas : Measurable (Function.uncurry h) := (hmean_meas.comp measurable_fst).add
    ((Real.continuous_sqrt.measurable.comp
      (hV_meas.comp (measurable_fst.comp measurable_fst))).mul measurable_snd)
  have hh_law : ∀ u : Ω₀ × ℝ, (gaussianReal 0 1).map (h u) = P_fam u := fun u ↦ by
    rw [show h u = (Real.sqrt (1 - V u.1) * u.2 + ·) ∘ (Real.sqrt (V u.1) * ·) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add, mul_zero, zero_add, mul_one]
    have hV_nn : 0 ≤ V u.1 := (hV_mem u.1).1.le
    congr 1; ext; simp [Real.sq_sqrt hV_nn, Real.coe_toNNReal _ hV_nn]
  let φ : RandomVarSample Ω₀ → (Ω₀ × ℝ) × (ℕ → ℝ) := fun ω ↦ (ω.1, fun n ↦ h ω.1 (ω.2 n))
  have hφ : Measurable φ := measurable_fst.prodMk (measurable_pi_iff.mpr fun n ↦
    hh_meas.comp (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd)))
  have hmap : (randomVarMeasure P₀).map φ = iidMixtureLaw (P₀.prod (gaussianReal 0 1)) P_fam := by
    rw [randomVarMeasure_def]
    exact Measure.map_prod_infinitePi_eq_iidMixtureLaw (gaussianReal 0 1) hh_meas hh_law
  have hiid : ConditionallyIIDWith ((randomVarMeasure P₀).map φ)
      (fun n q ↦ q.2 n) (fun q ↦ P_fam q.1) := by
    rw [hmap]; exact conditionallyIIDWith_iidMixtureLaw hP_meas
  exact ConditionallyIIDWith.of_map hφ hiid

/-- `randomVarProcess V` is an infinite exchangeable sequence under `randomVarMeasure P₀`. -/
theorem exchangeable_randomVarProcess {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    {V : Ω₀ → ℝ} (hV_meas : Measurable V) (hV_mem : ∀ ω₀, V ω₀ ∈ Set.Ioo (0 : ℝ) 1) :
    Exchangeable (randomVarMeasure P₀) (randomVarProcess V) :=
  (conditionallyIIDWith_randomVarProcess P₀ hV_meas hV_mem).exchangeable

/-- Every fiber of `randomVarDirecting V` is an infinitely divisible probability measure. -/
theorem isInfinitelyDivisible_randomVarDirecting {Ω₀ : Type*} (V : Ω₀ → ℝ)
    (ω : RandomVarSample Ω₀) : IsInfinitelyDivisible (randomVarDirecting V ω : Measure ℝ) :=
  gaussianReal_isInfinitelyDivisible (randomVarMean V ω) (V ω.1.1).toNNReal

/-- Every coordinate $X_i$ of `randomVarProcess V` has standard normal marginal law. -/
theorem hasLaw_randomVarProcess {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {V : Ω₀ → ℝ} (hV_meas : Measurable V)
    (hV_mem : ∀ ω₀, V ω₀ ∈ Set.Ioo (0 : ℝ) 1) (i : ℕ) :
    HasLaw (randomVarProcess V i) (gaussianReal 0 1) (randomVarMeasure P₀) := by
  have hXi_meas : Measurable (randomVarProcess V i) := by
    rw [randomVarProcess_def, randomVarMean_def]
    exact ((Real.continuous_sqrt.measurable.comp
        (measurable_const.sub (hV_meas.comp (measurable_fst.comp measurable_fst)))).mul
        (measurable_snd.comp measurable_fst)).add
      ((Real.continuous_sqrt.measurable.comp
        (hV_meas.comp (measurable_fst.comp measurable_fst))).mul
        ((measurable_pi_apply i).comp measurable_snd))
  refine ⟨hXi_meas.aemeasurable, Measure.ext_of_charFun <| funext fun t ↦ ?_⟩
  rw [charFun_apply_real, integral_map hXi_meas.aemeasurable (by fun_prop)]
  have hinj : Function.Injective (fun _ : Fin 1 ↦ i) := fun a b _ ↦ Subsingleton.elim a b
  have hcs := conditionallyIIDWith_charFun_sum
    (conditionallyIIDWith_randomVarProcess P₀ hV_meas hV_mem) hinj (fun _ : Fin 1 ↦ t)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Finset.prod_singleton] at hcs
  rw [show (fun ω : RandomVarSample Ω₀ ↦
      Complex.exp ((t : ℂ) * (randomVarProcess V i ω : ℂ) * Complex.I)) =
      fun ω ↦ Complex.exp (((t * randomVarProcess V i ω : ℝ) : ℂ) * Complex.I) by
        ext ω; simp [Complex.ofReal_mul], hcs]
  let g : Ω₀ × ℝ → ℂ := fun u ↦ Complex.exp ((t * (Real.sqrt (1 - V u.1) * u.2) : ℝ) * Complex.I -
    (V u.1 : ℂ) * (t : ℂ) ^ 2 / 2)
  have hg_meas : Measurable g := by
    have hm1 : Measurable fun u : Ω₀ × ℝ ↦ V u.1 := hV_meas.comp measurable_fst
    have hm2 : Measurable fun u : Ω₀ × ℝ ↦ Real.sqrt (1 - V u.1) * u.2 :=
      (Real.continuous_sqrt.measurable.comp (measurable_const.sub hm1)).mul measurable_snd
    dsimp [g]; fun_prop
  rw [show (fun ω : RandomVarSample Ω₀ ↦ charFun (randomVarDirecting V ω : Measure ℝ) t) =
      fun ω ↦ g ω.1 by
        ext ω; rw [coe_randomVarDirecting, charFun_gaussianReal]
        simp [g, Real.coe_toNNReal _ (hV_mem ω.1.1).1.le, Complex.ofReal_mul],
    randomVarMeasure_def, integral_fun_fst g, probReal_univ, one_smul]
  have hg_int : Integrable g (P₀.prod (gaussianReal 0 1)) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun u ↦ by
      dsimp [g]; rw [sub_eq_add_neg, Complex.exp_add, norm_mul]
      have h1 : ‖Complex.exp (((t * (Real.sqrt (1 - V u.1) * u.2) : ℝ) : ℂ) * Complex.I)‖ = 1 := by
        simp [Complex.norm_exp]
      rw [h1, one_mul, Complex.norm_exp]
      have hre : (-((V u.1 : ℂ) * (t : ℂ) ^ 2 / 2)).re = -(V u.1 * t ^ 2 / 2) := by
        rw [show -((V u.1 : ℂ) * (t : ℂ) ^ 2 / 2) = ((-(V u.1 * t ^ 2 / 2) : ℝ) : ℂ) by
          push_cast; ring, Complex.ofReal_re]
      rw [hre, Real.exp_le_one_iff]
      have hV_nn : 0 ≤ V u.1 := (hV_mem u.1).1.le
      exact neg_nonpos.mpr (by positivity))
  rw [integral_prod g hg_int]
  have hinner : ∀ ω₀ : Ω₀, ∫ z : ℝ, g (ω₀, z) ∂(gaussianReal 0 1) =
      charFun (gaussianReal 0 1) t := fun ω₀ ↦ by
    have hsplit : ∀ z : ℝ, g (ω₀, z) = Complex.exp (-(V ω₀ : ℂ) * (t : ℂ) ^ 2 / 2) *
        Complex.exp (((t * Real.sqrt (1 - V ω₀)) * z : ℝ) * Complex.I) := fun z ↦ by
      dsimp [g]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [hsplit]; rw [integral_const_mul]
    rw [show ∫ z : ℝ, Complex.exp (((t * Real.sqrt (1 - V ω₀)) * z : ℝ) * Complex.I)
        ∂(gaussianReal 0 1) = charFun (gaussianReal 0 1) (t * Real.sqrt (1 - V ω₀)) by
          rw [charFun_apply_real]; simp [Complex.ofReal_mul],
      charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
    have hsq_sqrt : (Real.sqrt (1 - V ω₀)) ^ 2 = 1 - V ω₀ :=
      Real.sq_sqrt (sub_nonneg.mpr (hV_mem ω₀).2.le)
    congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
      one_mul, zero_sub]
    rw [show (((t * Real.sqrt (1 - V ω₀) : ℝ) : ℂ)) ^ 2 = (t : ℂ) ^ 2 * (1 - (V ω₀ : ℂ)) by
      rw [← Complex.ofReal_pow, mul_pow, hsq_sqrt]; push_cast; ring]; ring
  simp_rw [hinner]; rw [integral_const, probReal_univ, one_smul]

private theorem integral_infinitePi_sub_pow (m : ℕ) :
    ∫ z : ℕ → ℝ, (z 0 - z 1) ^ m ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) =
      ∫ p : ℝ × ℝ, (p.1 - p.2) ^ m ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hmap := Measure.infinitePi_map_eval_prod
    (P := fun _ : ℕ ↦ gaussianReal 0 1) (zero_ne_one : (0 : ℕ) ≠ 1)
  have hint := integral_map
    (μ := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1)
    (φ := fun z : ℕ → ℝ ↦ (z 0, z 1)) (f := fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ m)
    (((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).aemeasurable) (by fun_prop)
  rw [← hint, hmap]

/-- Second moment of $X_0 - X_1$ under `randomVarMeasure P₀`:
$\mathbb{E}[(X_0 - X_1)^2] = 2\,\mathbb{E}_{P_0}[V]$. -/
theorem integral_sub_sq_randomVarProcess {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {V : Ω₀ → ℝ} (hV_mem : ∀ ω₀, V ω₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ ω, (randomVarProcess V 0 ω - randomVarProcess V 1 ω) ^ 2 ∂(randomVarMeasure P₀) =
      2 * ∫ ω₀, V ω₀ ∂P₀ := by
  have hpt : ∀ ω : RandomVarSample Ω₀,
      (randomVarProcess V 0 ω - randomVarProcess V 1 ω) ^ 2 = V ω.1.1 * (ω.2 0 - ω.2 1) ^ 2 :=
    fun ω ↦ by
      rw [show randomVarProcess V 0 ω - randomVarProcess V 1 ω =
          Real.sqrt (V ω.1.1) * (ω.2 0 - ω.2 1) by simp [randomVarProcess_apply]; ring,
        mul_pow, Real.sq_sqrt (hV_mem ω.1.1).1.le]
  simp_rw [hpt]
  rw [randomVarMeasure_def, integral_prod_mul (fun u : Ω₀ × ℝ ↦ V u.1)
      (fun z : ℕ → ℝ ↦ (z 0 - z 1) ^ 2),
    integral_fun_fst V, probReal_univ, one_smul, integral_infinitePi_sub_pow 2,
    integral_prod_sub_sq_eq IsGaussian.hasGaussianLaw_id.memLp_two, variance_id_gaussianReal]
  norm_num; ring

/-- Fourth moment of $X_0 - X_1$ under `randomVarMeasure P₀`:
$\mathbb{E}[(X_0 - X_1)^4] = 12\,\mathbb{E}_{P_0}[V^2]$. -/
theorem integral_sub_pow_four_randomVarProcess {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {V : Ω₀ → ℝ} (hV_mem : ∀ ω₀, V ω₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ ω, (randomVarProcess V 0 ω - randomVarProcess V 1 ω) ^ 4 ∂(randomVarMeasure P₀) =
      12 * ∫ ω₀, (V ω₀) ^ 2 ∂P₀ := by
  have hpt : ∀ ω : RandomVarSample Ω₀,
      (randomVarProcess V 0 ω - randomVarProcess V 1 ω) ^ 4 =
        (V ω.1.1) ^ 2 * (ω.2 0 - ω.2 1) ^ 4 := fun ω ↦ by
    have hsub : randomVarProcess V 0 ω - randomVarProcess V 1 ω =
        Real.sqrt (V ω.1.1) * (ω.2 0 - ω.2 1) := by simp [randomVarProcess_apply]; ring
    calc (randomVarProcess V 0 ω - randomVarProcess V 1 ω) ^ 4
        = ((Real.sqrt (V ω.1.1)) ^ 2) ^ 2 * (ω.2 0 - ω.2 1) ^ 4 := by rw [hsub]; ring
      _ = (V ω.1.1) ^ 2 * (ω.2 0 - ω.2 1) ^ 4 := by rw [Real.sq_sqrt (hV_mem ω.1.1).1.le]
  simp_rw [hpt]
  have hlp4 : MemLp id 4 (gaussianReal 0 1) := IsGaussian.hasGaussianLaw_id.memLp (by norm_num)
  rw [randomVarMeasure_def, integral_prod_mul (fun u : Ω₀ × ℝ ↦ (V u.1) ^ 2)
      (fun z : ℕ → ℝ ↦ (z 0 - z 1) ^ 4),
    integral_fun_fst (fun ω₀ ↦ (V ω₀) ^ 2), probReal_univ, one_smul,
    integral_infinitePi_sub_pow 4, integral_prod_sub_pow_four_eq hlp4,
    variance_id_gaussianReal, fourthCumulant_gaussianReal]
  norm_num; ring

/-- If $(X_0, X_1)$ is jointly Gaussian under `randomVarMeasure P₀`, then its fourth-moment
Gaussian relation forces $12\,\mathbb{E}[V^2] = 3\,(2\,\mathbb{E}[V])^2$. -/
theorem fourth_moment_identity_of_hasGaussianLaw_pair {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {V : Ω₀ → ℝ} (hV_meas : Measurable V)
    (hV_mem : ∀ ω₀, V ω₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hpair : HasGaussianLaw
      (fun ω ↦ (randomVarProcess V 0 ω, randomVarProcess V 1 ω)) (randomVarMeasure P₀)) :
    12 * ∫ ω₀, (V ω₀) ^ 2 ∂P₀ = 3 * (2 * ∫ ω₀, V ω₀ ∂P₀) ^ 2 := by
  let P := randomVarMeasure P₀
  let D : RandomVarSample Ω₀ → ℝ := fun ω ↦ randomVarProcess V 0 ω - randomVarProcess V 1 ω
  have hD_gauss : HasGaussianLaw D P := hpair.fun_sub
  have h0 := hasLaw_randomVarProcess P₀ hV_meas hV_mem 0
  have h1 := hasLaw_randomVarProcess P₀ hV_meas hV_mem 1
  have hD_mean : ∫ x, x ∂(P.map D) = 0 := by
    rw [integral_map hD_gauss.aemeasurable (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x) _),
      integral_sub hpair.fst.integrable hpair.snd.integrable,
      h0.integral_eq, h1.integral_eq, integral_id_gaussianReal, sub_self]
  have : IsGaussian (P.map D) := hD_gauss.isGaussian_map
  have hk4_zero : fourthCumulant (P.map D) = 0 := fourthCumulant_of_isGaussian (P.map D)
  rw [fourthCumulant_of_integral_eq_zero hD_mean,
    integral_map hD_gauss.aemeasurable (by fun_prop),
    integral_map hD_gauss.aemeasurable (by fun_prop)] at hk4_zero
  dsimp only [D, P] at hk4_zero
  rw [integral_sub_pow_four_randomVarProcess P₀ hV_mem,
    integral_sub_sq_randomVarProcess P₀ hV_mem] at hk4_zero
  linarith

/-- Joint Gaussianity of $(X_0, X_1)$ under `randomVarMeasure P₀` forces $\mathrm{Var}_{P_0}(V) = 0$
and hence forces $V$ to be $P_0$-almost surely constant. -/
theorem ae_eq_const_of_hasGaussianLaw_pair_randomVarProcess {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {V : Ω₀ → ℝ} (hV_meas : Measurable V)
    (hV_mem : ∀ ω₀, V ω₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hpair : HasGaussianLaw
      (fun ω ↦ (randomVarProcess V 0 ω, randomVarProcess V 1 ω)) (randomVarMeasure P₀)) :
    Var[V; P₀] = 0 ∧ (V =ᵐ[P₀] fun _ ↦ P₀[V]) := by
  have hid := fourth_moment_identity_of_hasGaussianLaw_pair P₀ hV_meas hV_mem hpair
  have hV_lp2 : MemLp V 2 P₀ :=
    MemLp.of_bound hV_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω₀ ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (hV_mem ω₀).1]; exact (hV_mem ω₀).2.le)
  have hvar_eq : Var[V; P₀] = (∫ ω₀, (V ω₀) ^ 2 ∂P₀) - (∫ ω₀, V ω₀ ∂P₀) ^ 2 := by
    simpa [Pi.pow_apply] using variance_eq_sub hV_lp2
  have hvar0 : Var[V; P₀] = 0 := by linarith
  exact ⟨hvar0, ae_eq_integral_of_variance_eq_zero hV_lp2 hvar0⟩

/-- Whenever $V$ is not $P_0$-almost surely constant, $(X_0, X_1)$ is not jointly Gaussian. -/
theorem not_hasGaussianLaw_pair_of_not_ae_const {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {V : Ω₀ → ℝ} (hV_meas : Measurable V)
    (hV_mem : ∀ ω₀, V ω₀ ∈ Set.Ioo (0 : ℝ) 1) (hV_nonconst : ¬ (V =ᵐ[P₀] fun _ ↦ P₀[V])) :
    ¬ HasGaussianLaw
      (fun ω ↦ (randomVarProcess V 0 ω, randomVarProcess V 1 ω)) (randomVarMeasure P₀) :=
  fun hpair ↦ hV_nonconst
    (ae_eq_const_of_hasGaussianLaw_pair_randomVarProcess P₀ hV_meas hV_mem hpair).2

/-- Fair Bernoulli probability measure $\frac{1}{2}\delta_{\mathrm{false}} +
\frac{1}{2}\delta_{\mathrm{true}}$ on `Bool`. -/
noncomputable def bernoulliHalfMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true

/-- Definitional unfolding of `bernoulliHalfMeasure`. -/
theorem bernoulliHalfMeasure_def :
    bernoulliHalfMeasure =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true := by rfl

/-- `bernoulliHalfMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureBernoulliHalfMeasure :
    IsProbabilityMeasure bernoulliHalfMeasure := isProbabilityMeasure_half_dirac_add false true

/-- Concrete non-constant variance random variable taking values $1 / 4$ and $3 / 4$ in $(0, 1)$. -/
noncomputable def twoPointVariance (b : Bool) : ℝ := if b then 3 / 4 else 1 / 4

/-- Definitional unfolding of `twoPointVariance`. -/
theorem twoPointVariance_def (b : Bool) : twoPointVariance b = if b then 3 / 4 else 1 / 4 := by rfl

@[simp, grind =]
theorem twoPointVariance_apply (b : Bool) : twoPointVariance b = if b then 3 / 4 else 1 / 4 := by
  rfl

/-- `twoPointVariance` takes values strictly inside $(0, 1)$. -/
theorem twoPointVariance_mem_Ioo (b : Bool) : twoPointVariance b ∈ Set.Ioo (0 : ℝ) 1 := by
  cases b <;> (simp [twoPointVariance_apply]; norm_num)

/-- `twoPointVariance` is not almost surely constant under `bernoulliHalfMeasure`. -/
theorem not_ae_eq_const_twoPointVariance :
    ¬ (twoPointVariance =ᵐ[bernoulliHalfMeasure]
      fun _ ↦ bernoulliHalfMeasure[twoPointVariance]) := by
  have hmean : bernoulliHalfMeasure[twoPointVariance] = 1 / 2 := by
    rw [bernoulliHalfMeasure_def, integral_half_dirac_add]; simp [twoPointVariance_apply]; norm_num
  intro hae; rw [hmean, Filter.EventuallyEq, ae_iff] at hae
  have hset : {b : Bool | ¬ twoPointVariance b = 1 / 2} = Set.univ := by
    ext b; cases b <;> norm_num [twoPointVariance_apply]
  rw [hset, measure_univ] at hae; exact one_ne_zero hae

/-- Concrete sharpness witness for infinitely divisible directing measures: under
`randomVarMeasure bernoulliHalfMeasure`, `randomVarProcess twoPointVariance` is infinite
exchangeable with infinitely divisible directing measure $\delta_M * \gamma_V$ and standard
Gaussian one-dimensional marginals, yet $(X_0, X_1)$ is not jointly Gaussian. -/
theorem not_hasGaussianLaw_pair_twoPointVariance :
    Exchangeable (randomVarMeasure bernoulliHalfMeasure) (randomVarProcess twoPointVariance) ∧
      (∀ ω, IsInfinitelyDivisible (randomVarDirecting twoPointVariance ω : Measure ℝ)) ∧
      (∀ i, HasLaw (randomVarProcess twoPointVariance i) (gaussianReal 0 1)
        (randomVarMeasure bernoulliHalfMeasure)) ∧
      ¬ HasGaussianLaw
        (fun ω ↦ (randomVarProcess twoPointVariance 0 ω, randomVarProcess twoPointVariance 1 ω))
        (randomVarMeasure bernoulliHalfMeasure) :=
  ⟨exchangeable_randomVarProcess bernoulliHalfMeasure
      (measurable_of_countable twoPointVariance) twoPointVariance_mem_Ioo,
    isInfinitelyDivisible_randomVarDirecting twoPointVariance,
    hasLaw_randomVarProcess bernoulliHalfMeasure
      (measurable_of_countable twoPointVariance) twoPointVariance_mem_Ioo,
    not_hasGaussianLaw_pair_of_not_ae_const bernoulliHalfMeasure
      (measurable_of_countable twoPointVariance) twoPointVariance_mem_Ioo
      not_ae_eq_const_twoPointVariance⟩

/-- `randomVarProcess twoPointVariance` is not a Gaussian process under
`randomVarMeasure bernoulliHalfMeasure`. -/
theorem not_isGaussianProcess_twoPointVariance :
    ¬ IsGaussianProcess (randomVarProcess twoPointVariance)
      (randomVarMeasure bernoulliHalfMeasure) :=
  fun hG ↦ not_hasGaussianLaw_pair_twoPointVariance.2.2.2
    (hasGaussianLaw_pair_of_isGaussianProcess hG)

end RandomVarianceExample

end Papers.arxiv_2606_18654
