module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Enrique Aguilar, David Kohns,
   Eric Yanchenko, Shonosuke Sugasawa, Kaoru Irie, Aki Vehtari, and Paul-Christian Bürkner,
   "Proximal R2 Priors for Structured Variance Allocation", arXiv:2610.38879 (v1),
   https://arxiv.org/abs/2610.38879. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38879.ConstraintsAndPrior
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.BetaPrime.Basic
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Triangular-Array Prox-R2 Setup, Regularity Assumptions, and Prior-Mass Lower Bound

Formalizes the triangular-array regression posterior, regularity assumptions
`asmp:dimension`--`asmp:feasibility`, spectral/singular-value bridges, and the small-ball
prior-mass estimate `lem:prior-mass` of
*Proximal R2 Priors for Structured Variance Allocation* (`arXiv:2610.38879v1`, Section 4.2 and
Appendix C.2).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2610_38879

private lemma proxWeight_eq {H : Type*} [PseudoMetricSpace H] (E : Set H) (lam : ℝ) (η : H) :
    proxWeight E lam η = Real.exp (-(Metric.infDist η E) ^ 2 / (2 * lam)) := (rfl)

private lemma proxNormConst_eq {H : Type*} [PseudoMetricSpace H] [MeasurableSpace H]
    (μ : Measure H) (E : Set H) (lam : ℝ) :
    proxNormConst μ E lam = ∫ η, proxWeight E lam η ∂μ := (rfl)

private lemma proxConstrainedMeasure_eq {H : Type*} [PseudoMetricSpace H] [MeasurableSpace H]
    (μ : Measure H) (E : Set H) (lam : ℝ) :
    proxConstrainedMeasure μ E lam =
      ((ENNReal.ofReal (proxNormConst μ E lam))⁻¹ •
        μ.withDensity (fun η ↦ ENNReal.ofReal (proxWeight E lam η))) := (rfl)

private lemma smoothedGaussianPrior_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (E : Set (EuclideanSpace ℝ ι)) (lam : ℝ) :
    smoothedGaussianPrior μ S E lam =
      proxConstrainedMeasure (multivariateGaussian μ S) E lam := (rfl)

private lemma smoothedLogisticNormalPrior_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (E : Set (EuclideanSpace ℝ ι)) (lam : ℝ) :
    smoothedLogisticNormalPrior μ S E lam =
      (smoothedGaussianPrior μ S E lam).map softmax := (rfl)

private lemma empSecondMoment_eq {n : ℕ} {ι : Type*} (Z : Matrix (Fin n) ι ℝ) (j : ι) :
    empSecondMoment Z j = (n : ℝ)⁻¹ * ∑ i : Fin n, Z i j ^ 2 := (rfl)

private lemma proxR2BetaKernel_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σSq : ℝ) (ρ : ι → ℝ) (p : EuclideanSpace ℝ ι × ℝ) :
    proxR2BetaKernel σSq ρ p =
      normalScaleMixtureMeasure σSq (fun j ↦ p.1 j * p.2 / ρ j) := (rfl)

private lemma proxR2BetaPrior_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (E : Set (EuclideanSpace ℝ ι)) (lam : ℝ)
    (a b σSq : ℝ) (ρ : ι → ℝ) :
    proxR2BetaPrior μ S E lam a b σSq ρ =
      ((smoothedLogisticNormalPrior μ S E lam).prod
        (TauCeti.Probability.betaPrimeMeasure a b)).bind (proxR2BetaKernel σSq ρ) := (rfl)

section ArraySetupAndAssumptions

/-- Polyhedral feasible set `\{η : ∀ i, ⟪G i, η⟫ ≤ 0\}` induced by linear constraint vectors. -/
def linearConstraintSet {d m : ℕ} (G : Fin m → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {η | ∀ i : Fin m, ⟪G i, η⟫ ≤ 0}

/-- Membership characterization for `linearConstraintSet`. -/
theorem mem_linearConstraintSet {d m : ℕ} (G : Fin m → EuclideanSpace ℝ (Fin d))
    {η : EuclideanSpace ℝ (Fin d)} :
    η ∈ linearConstraintSet G ↔ ∀ i : Fin m, ⟪G i, η⟫ ≤ 0 := Iff.rfl

/-- `linearConstraintSet G` is closed. -/
theorem isClosed_linearConstraintSet {d m : ℕ} (G : Fin m → EuclideanSpace ℝ (Fin d)) :
    IsClosed (linearConstraintSet G) := by
  have heq : linearConstraintSet G = ⋂ i : Fin m, {η | ⟪G i, η⟫ ≤ 0} := by
    ext η; simp [mem_linearConstraintSet]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- `linearConstraintSet G` is convex. -/
theorem convex_linearConstraintSet {d m : ℕ} (G : Fin m → EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (linearConstraintSet G) := by
  intro x hx y hy a b ha hb _ i
  simp only [mem_linearConstraintSet] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx i))
    (mul_nonpos_of_nonneg_of_nonpos hb (hy i))

/-- Gaussian linear regression posterior `Q(· ∣ y)` for `y = Z β + ε`, `ε ~ Normal(0, σ² Iₙ)`. -/
def gaussianRegPosterior {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (σSq : ℝ) (Q : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  let lik : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun β ↦ ENNReal.ofReal (Real.exp (-‖y - Z.toEuclideanLin β‖ ^ 2 / (2 * σSq)))
  (∫⁻ β, lik β ∂Q)⁻¹ • Q.withDensity lik

/-- Definitional unfolding of `gaussianRegPosterior`. -/
theorem gaussianRegPosterior_def {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (σSq : ℝ) (Q : Measure (EuclideanSpace ℝ (Fin d))) :
    gaussianRegPosterior Z y σSq Q =
      (∫⁻ β, ENNReal.ofReal (Real.exp (-‖y - Z.toEuclideanLin β‖ ^ 2 / (2 * σSq))) ∂Q)⁻¹ •
        Q.withDensity
          (fun β ↦ ENNReal.ofReal (Real.exp (-‖y - Z.toEuclideanLin β‖ ^ 2 / (2 * σSq)))) :=
  (rfl)

/-- For any probability prior `Q` and `0 < σSq`, `gaussianRegPosterior Z y σSq Q` is a probability
measure. -/
theorem isProbabilityMeasure_gaussianRegPosterior {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {σSq : ℝ} (hσ : 0 < σSq)
    (Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (gaussianRegPosterior Z y σSq Q) := by
  let lik : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun β ↦ ENNReal.ofReal (Real.exp (-‖y - Z.toEuclideanLin β‖ ^ 2 / (2 * σSq)))
  have hmeas : Measurable lik := Measurable.ennreal_ofReal (Real.continuous_exp.measurable.comp
    (((continuous_const.sub Z.toEuclideanLin.continuous_of_finiteDimensional).norm.pow
      2).measurable.neg.div_const (2 * σSq)))
  have hle1 : ∀ β, lik β ≤ 1 := fun β ↦ ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by
    rw [neg_div]; exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))))
  have hne_top : ∫⁻ β, lik β ∂Q ≠ ⊤ := by
    have hle : ∫⁻ β, lik β ∂Q ≤ ∫⁻ _β, (1 : ℝ≥0∞) ∂Q := lintegral_mono hle1
    simp only [lintegral_const, measure_univ, mul_one] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hne_zero : ∫⁻ β, lik β ∂Q ≠ 0 := by
    have hsupp : Function.support lik = Set.univ := by
      ext β
      exact iff_of_true (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' (Set.mem_univ β)
    exact ((lintegral_pos_iff_support hmeas).mpr (by simp [hsupp])).ne'
  refine ⟨?_⟩
  rw [gaussianRegPosterior_def]
  change ((∫⁻ β, lik β ∂Q)⁻¹ • Q.withDensity lik) Set.univ = 1
  rw [smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact ENNReal.inv_mul_cancel hne_zero hne_top

/-- Posterior measure of a measurable set after cancelling any strictly positive constant `K`
across numerator and denominator. -/
theorem gaussianRegPosterior_real_eq_div {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {σSq : ℝ} (hσ : 0 < σSq)
    (Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure Q]
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (K : ℝ≥0∞)
    (hK0 : K ≠ 0) (hKtop : K ≠ ⊤) :
    (gaussianRegPosterior Z y σSq Q).real A =
      ((∫⁻ β in A, K * ENNReal.ofReal
          (Real.exp (-‖y - Z.toEuclideanLin β‖ ^ 2 / (2 * σSq))) ∂Q) /
        (∫⁻ β, K * ENNReal.ofReal
          (Real.exp (-‖y - Z.toEuclideanLin β‖ ^ 2 / (2 * σSq))) ∂Q)).toReal := by
  have _ : IsProbabilityMeasure (gaussianRegPosterior Z y σSq Q) :=
    isProbabilityMeasure_gaussianRegPosterior Z y hσ Q
  rw [gaussianRegPosterior_def, Measure.real, smul_apply, smul_eq_mul,
    withDensity_apply _ hA, mul_comm, ← div_eq_mul_inv,
    ← ENNReal.mul_div_mul_left _ _ hK0 hKtop,
    ← lintegral_const_mul' K _ hKtop, ← lintegral_const_mul' K _ hKtop]

/-- Triangular-array marginal Prox-R2 prior `Πₙ` (`eq:beta-marginal-prior`). -/
def proxR2ArrayPrior (d m : ℕ → ℕ) (Z : ∀ n, Matrix (Fin n) (Fin (d n)) ℝ)
    (μEta : ∀ n, EuclideanSpace ℝ (Fin (d n)))
    (SigmaEta : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ)
    (G : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin (d n)))
    (a b σSq : ℝ) (lam : ℕ → ℝ) (n : ℕ) : Measure (EuclideanSpace ℝ (Fin (d n))) :=
  proxR2BetaPrior (μEta n) (SigmaEta n) (linearConstraintSet (G n)) (lam n) a b σSq
    (empSecondMoment (Z n))

/-- Definitional unfolding of `proxR2ArrayPrior`. -/
theorem proxR2ArrayPrior_def (d m : ℕ → ℕ) (Z : ∀ n, Matrix (Fin n) (Fin (d n)) ℝ)
    (μEta : ∀ n, EuclideanSpace ℝ (Fin (d n)))
    (SigmaEta : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ)
    (G : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin (d n)))
    (a b σSq : ℝ) (lam : ℕ → ℝ) (n : ℕ) :
    proxR2ArrayPrior d m Z μEta SigmaEta G a b σSq lam n =
      proxR2BetaPrior (μEta n) (SigmaEta n) (linearConstraintSet (G n)) (lam n) a b σSq
        (empSecondMoment (Z n)) :=
  (rfl)

/-- `proxR2ArrayPrior` is a probability measure whenever `0 < a`, `0 < b`, and `0 < lam n`. -/
theorem isProbabilityMeasure_proxR2ArrayPrior (d m : ℕ → ℕ)
    (Z : ∀ n, Matrix (Fin n) (Fin (d n)) ℝ) (μEta : ∀ n, EuclideanSpace ℝ (Fin (d n)))
    (SigmaEta : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ)
    (G : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin (d n)))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (σSq : ℝ) {lam : ℕ → ℝ} (n : ℕ) (hlam : 0 < lam n) :
    IsProbabilityMeasure (proxR2ArrayPrior d m Z μEta SigmaEta G a b σSq lam n) := by
  have _ := isProbabilityMeasure_smoothedLogisticNormalPrior (μEta n) (SigmaEta n)
    (linearConstraintSet (G n)) hlam
  have _ := TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure ha hb
  have hkern : ∀ p : EuclideanSpace ℝ (Fin (d n)) × ℝ,
      IsProbabilityMeasure (proxR2BetaKernel σSq (empSecondMoment (Z n)) p) := fun p ↦ by
    rw [proxR2BetaKernel_eq]
    exact isProbabilityMeasure_normalScaleMixtureMeasure σSq _
  refine ⟨?_⟩
  rw [proxR2ArrayPrior_def, proxR2BetaPrior_eq, Measure.bind_apply MeasurableSet.univ
    (measurable_proxR2BetaKernel σSq (empSecondMoment (Z n))).aemeasurable]
  simp only [measure_univ, lintegral_const]
  exact one_mul 1

/-- Dimension assumption (`asmp:dimension`): `1 ≤ dₙ` eventually and `dₙ log n / n → 0`. -/
def DimAsmp (d : ℕ → ℕ) : Prop :=
  (∀ᶠ n in atTop, 1 ≤ d n) ∧
    Tendsto (fun n ↦ (d n : ℝ) * Real.log n / n) atTop (nhds 0)

/-- Definitional unfolding of `DimAsmp`. -/
theorem dimAsmp_def (d : ℕ → ℕ) :
    DimAsmp d ↔
      (∀ᶠ n in atTop, 1 ≤ d n) ∧
        Tendsto (fun n ↦ (d n : ℝ) * Real.log n / n) atTop (nhds 0) :=
  Iff.rfl

/-- Design conditioning assumption (`asmp:design`): uniform upper and lower Rayleigh bounds
`Λmin √n ‖v‖ ≤ ‖Zₙ v‖ ≤ Λmax √n ‖v‖` eventually in `n`, for `0 < Λmin ≤ Λmax`. -/
def DesignAsmp (d : ℕ → ℕ) (Z : ∀ n, Matrix (Fin n) (Fin (d n)) ℝ)
    (Λmin Λmax : ℝ) : Prop :=
  0 < Λmin ∧ Λmin ≤ Λmax ∧
    ∀ᶠ n in atTop, ∀ v : EuclideanSpace ℝ (Fin (d n)),
      Λmin * Real.sqrt n * ‖v‖ ≤ ‖(Z n).toEuclideanLin v‖ ∧
        ‖(Z n).toEuclideanLin v‖ ≤ Λmax * Real.sqrt n * ‖v‖

/-- Definitional unfolding of `DesignAsmp`. -/
theorem designAsmp_def (d : ℕ → ℕ) (Z : ∀ n, Matrix (Fin n) (Fin (d n)) ℝ) (Λmin Λmax : ℝ) :
    DesignAsmp d Z Λmin Λmax ↔
      0 < Λmin ∧ Λmin ≤ Λmax ∧
        ∀ᶠ n in atTop, ∀ v : EuclideanSpace ℝ (Fin (d n)),
          Λmin * Real.sqrt n * ‖v‖ ≤ ‖(Z n).toEuclideanLin v‖ ∧
            ‖(Z n).toEuclideanLin v‖ ≤ Λmax * Real.sqrt n * ‖v‖ :=
  Iff.rfl

/-- Bounded true parameter assumption (`asmp:truth`): `|β*_{nj}| ≤ M_β` uniformly in `n, j`. -/
def BoundedTruthAsmp (d : ℕ → ℕ) (βStar : ∀ n, EuclideanSpace ℝ (Fin (d n))) (Mβ : ℝ) : Prop :=
  ∀ n (j : Fin (d n)), |βStar n j| ≤ Mβ

/-- Definitional unfolding of `BoundedTruthAsmp`. -/
theorem boundedTruthAsmp_def (d : ℕ → ℕ) (βStar : ∀ n, EuclideanSpace ℝ (Fin (d n))) (Mβ : ℝ) :
    BoundedTruthAsmp d βStar Mβ ↔ ∀ n (j : Fin (d n)), |βStar n j| ≤ Mβ :=
  Iff.rfl

/-- Hyperparameter regularity assumption (`asmp:hyper`): fixed `a, b > 0`, uniformly bounded
latent mean `|μ_{η,nj}| ≤ M_μ`, and symmetric latent covariance `SigmaEta n` with Rayleigh
spectrum in `[σ_L², σ_U²]`. -/
def HyperAsmp (d : ℕ → ℕ) (μEta : ∀ n, EuclideanSpace ℝ (Fin (d n)))
    (SigmaEta : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ) (a b Mμ σL σU : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < σL ∧ σL ≤ σU ∧
    (∀ n (j : Fin (d n)), |μEta n j| ≤ Mμ) ∧
    (∀ n, (SigmaEta n).IsHermitian ∧
      ∀ v : EuclideanSpace ℝ (Fin (d n)),
        σL ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, (SigmaEta n).toEuclideanLin v⟫ ∧
          ⟪v, (SigmaEta n).toEuclideanLin v⟫ ≤ σU ^ 2 * ‖v‖ ^ 2)

/-- Definitional unfolding of `HyperAsmp`. -/
theorem hyperAsmp_def (d : ℕ → ℕ) (μEta : ∀ n, EuclideanSpace ℝ (Fin (d n)))
    (SigmaEta : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ) (a b Mμ σL σU : ℝ) :
    HyperAsmp d μEta SigmaEta a b Mμ σL σU ↔
      0 < a ∧ 0 < b ∧ 0 < σL ∧ σL ≤ σU ∧
        (∀ n (j : Fin (d n)), |μEta n j| ≤ Mμ) ∧
        (∀ n, (SigmaEta n).IsHermitian ∧
          ∀ v : EuclideanSpace ℝ (Fin (d n)),
            σL ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, (SigmaEta n).toEuclideanLin v⟫ ∧
              ⟪v, (SigmaEta n).toEuclideanLin v⟫ ≤ σU ^ 2 * ‖v‖ ^ 2) :=
  Iff.rfl

/-- Uniform strict feasibility assumption (`asmp:feasibility`): for every `n` there is `η*_n`
bounded in `ℓ∞` by `M_η` satisfying `⟪g_{ni}, η*_n⟫ ≤ -(1/2) ‖g_{ni}‖₁` for all constraints. -/
def StrictFeasibilityAsmp (d m : ℕ → ℕ)
    (G : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin (d n))) (Mη : ℝ) : Prop :=
  ∀ n, ∃ ηStar : EuclideanSpace ℝ (Fin (d n)),
    (∀ j : Fin (d n), |ηStar j| ≤ Mη) ∧
      ∀ i : Fin (m n), ⟪G n i, ηStar⟫ ≤ -(1 / 2 : ℝ) * ∑ j : Fin (d n), |G n i j|

/-- Definitional unfolding of `StrictFeasibilityAsmp`. -/
theorem strictFeasibilityAsmp_def (d m : ℕ → ℕ)
    (G : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin (d n))) (Mη : ℝ) :
    StrictFeasibilityAsmp d m G Mη ↔
      ∀ n, ∃ ηStar : EuclideanSpace ℝ (Fin (d n)),
        (∀ j : Fin (d n), |ηStar j| ≤ Mη) ∧
          ∀ i : Fin (m n), ⟪G n i, ηStar⟫ ≤ -(1 / 2 : ℝ) * ∑ j : Fin (d n), |G n i j| :=
  Iff.rfl

end ArraySetupAndAssumptions

section BridgesAndSpectralHelpers

/-- `DimAsmp d` implies `dₙ / n → 0`. -/
theorem tendsto_dim_div_atTop_of_dimAsmp {d : ℕ → ℕ} (hdim : DimAsmp d) :
    Tendsto (fun n ↦ (d n : ℝ) / n) atTop (nhds 0) := by
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) ?_ hdim.2
  filter_upwards [hlog, eventually_ge_atTop 1] with n hln hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  calc (d n : ℝ) / n = (d n : ℝ) * 1 / n := by simp
    _ ≤ (d n : ℝ) * Real.log n / n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hln (Nat.cast_nonneg _)) hn_pos.le

/-- `DimAsmp d` implies eventually `1 ≤ dₙ < n`, `1 ≤ log n`, and `log dₙ ≤ log n`. -/
theorem eventually_dim_lt_of_dimAsmp {d : ℕ → ℕ} (hdim : DimAsmp d) :
    ∀ᶠ n in atTop, 1 ≤ d n ∧ d n < n ∧ 1 ≤ Real.log (n : ℝ) ∧
      Real.log (d n : ℝ) ≤ Real.log (n : ℝ) := by
  have hlt1 : ∀ᶠ n in atTop, (d n : ℝ) * Real.log (n : ℝ) / (n : ℝ) < 1 :=
    hdim.2.eventually (gt_mem_nhds zero_lt_one)
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hdim.1, hlt1, hlog, eventually_ge_atTop 1] with n hd1 hlt hln hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hd_pos : (0 : ℝ) < d n := Nat.cast_pos.mpr hd1
  have hdn_real : (d n : ℝ) < n :=
    (le_mul_of_one_le_right hd_pos.le hln).trans_lt ((div_lt_one hn_pos).mp hlt)
  exact ⟨hd1, by exact_mod_cast hdn_real, hln, Real.log_le_log hd_pos hdn_real.le⟩

private lemma inner_adjoint_comp_self_eq_norm_sq {n d : ℕ} (Z : Matrix (Fin n) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (Z.toEuclideanLin.adjoint ∘ₗ Z.toEuclideanLin) v⟫ = ‖Z.toEuclideanLin v‖ ^ 2 := by
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

private lemma norm_sq_toEuclideanLin_eq_sum_singularValues {n d : ℕ}
    (Z : Matrix (Fin n) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖Z.toEuclideanLin v‖ ^ 2 =
      ∑ i : Fin d, Z.toEuclideanLin.singularValues i ^ 2 *
        ⟪Z.toEuclideanLin.isSymmetric_adjoint_comp_self.eigenvectorBasis
          finrank_euclideanSpace_fin i, v⟫ ^ 2 := by
  let T := Z.toEuclideanLin
  let hT := T.isSymmetric_adjoint_comp_self
  let b := hT.eigenvectorBasis finrank_euclideanSpace_fin
  have hv_eq : v = ∑ i : Fin d, ⟪b i, v⟫ • b i := (b.sum_repr' v).symm
  have happly : ∀ i : Fin d,
      (T.adjoint ∘ₗ T) (b i) = hT.eigenvalues finrank_euclideanSpace_fin i • b i :=
    fun i ↦ hT.apply_eigenvectorBasis finrank_euclideanSpace_fin i
  rw [← inner_adjoint_comp_self_eq_norm_sq Z v]
  change ⟪v, (T.adjoint ∘ₗ T) v⟫ = _
  conv_lhs => rw [hv_eq]
  rw [map_sum]
  simp_rw [map_smul, happly, smul_smul]
  rw [b.orthonormal.inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← T.sq_singularValues_fin finrank_euclideanSpace_fin i, RCLike.conj_to_real]
  dsimp only [T, hT, b]
  ring

private lemma norm_sq_eq_sum_repr_sq {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = ∑ i : Fin d, ⟪b i, v⟫ ^ 2 := by
  conv_lhs => rw [← b.sum_repr' v, ← real_inner_self_eq_norm_sq]
  rw [b.orthonormal.inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]

/-- Equivalence between Rayleigh/norm bounds on `Z.toEuclideanLin` and extreme singular-value
bounds when `1 ≤ d`. -/
theorem singularValues_iff_norm_bounds {n d : ℕ} (hd : 1 ≤ d) (Z : Matrix (Fin n) (Fin d) ℝ)
    {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) :
    (∀ v : EuclideanSpace ℝ (Fin d),
        c * ‖v‖ ≤ ‖Z.toEuclideanLin v‖ ∧ ‖Z.toEuclideanLin v‖ ≤ C * ‖v‖) ↔
      c ≤ Z.toEuclideanLin.singularValues (d - 1) ∧ Z.toEuclideanLin.singularValues 0 ≤ C := by
  let T := Z.toEuclideanLin
  let hT := T.isSymmetric_adjoint_comp_self
  let b := hT.eigenvectorBasis finrank_euclideanSpace_fin
  have hinner_basis : ∀ i k : Fin d, ⟪b i, b k⟫ = if i = k then 1 else 0 := fun i k ↦ by
    by_cases hik : i = k
    · subst hik; simp [b.norm_eq_one]
    · simp [hik, b.orthonormal.2 hik]
  constructor
  · intro hv
    have hnorm_sing : ∀ k : Fin d, ‖Z.toEuclideanLin (b k)‖ = T.singularValues k := fun k ↦ by
      have hsq : ‖Z.toEuclideanLin (b k)‖ ^ 2 = T.singularValues k ^ 2 := by
        rw [norm_sq_toEuclideanLin_eq_sum_singularValues Z (b k)]
        change ∑ i : Fin d, T.singularValues i ^ 2 * ⟪b i, b k⟫ ^ 2 = T.singularValues k ^ 2
        simp_rw [hinner_basis]
        simp
      exact (sq_eq_sq₀ (norm_nonneg _) (T.singularValues_nonneg k)).mp hsq
    have h0 := hv (b ⟨0, hd⟩)
    have hlast := hv (b ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩)
    simp only [b.norm_eq_one, mul_one, hnorm_sing] at h0 hlast
    exact ⟨hlast.1, h0.2⟩
  · rintro ⟨hmin, hmax⟩ v
    have hsq_lo : (c * ‖v‖) ^ 2 ≤ ‖T v‖ ^ 2 := by
      rw [mul_pow, norm_sq_eq_sum_repr_sq b v, Finset.mul_sum,
        norm_sq_toEuclideanLin_eq_sum_singularValues Z v]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hc (hmin.trans (T.singularValues_antitone (Nat.le_pred_of_lt i.isLt))) 2)
        (sq_nonneg _)
    have hsq_hi : ‖T v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
      rw [mul_pow, norm_sq_eq_sum_repr_sq b v, Finset.mul_sum,
        norm_sq_toEuclideanLin_eq_sum_singularValues Z v]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (T.singularValues_nonneg _)
          ((T.singularValues_antitone (Nat.zero_le (i : ℕ))).trans hmax) 2)
        (sq_nonneg _)
    exact ⟨(sq_le_sq₀ (mul_nonneg hc (norm_nonneg v)) (norm_nonneg _)).mp hsq_lo,
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg v))).mp hsq_hi⟩

/-- `DesignAsmp` implies extreme singular values of `Zₙ / √n` eventually lie in `[Λmin, Λmax]`. -/
theorem singularValues_mem_Icc_of_designAsmp {d : ℕ → ℕ}
    {Z : ∀ n, Matrix (Fin n) (Fin (d n)) ℝ} {Λmin Λmax : ℝ}
    (hdim : ∀ᶠ n in atTop, 1 ≤ d n) (hdes : DesignAsmp d Z Λmin Λmax) :
    ∀ᶠ (n : ℕ) in atTop,
      Λmin * Real.sqrt n ≤ (Z n).toEuclideanLin.singularValues (d n - 1) ∧
        (Z n).toEuclideanLin.singularValues 0 ≤ Λmax * Real.sqrt n := by
  filter_upwards [hdim, hdes.2.2] with n hd hv
  exact (singularValues_iff_norm_bounds hd (Z n)
    (mul_nonneg hdes.1.le (Real.sqrt_nonneg n))
    (mul_nonneg (hdes.1.le.trans hdes.2.1) (Real.sqrt_nonneg n))).mp hv

/-- Recover `DesignAsmp` from eventual singular-value bounds `[Λmin √n, Λmax √n]`. -/
theorem designAsmp_of_singularValues {d : ℕ → ℕ}
    {Z : ∀ n, Matrix (Fin n) (Fin (d n)) ℝ} {Λmin Λmax : ℝ}
    (hΛmin : 0 < Λmin) (hΛle : Λmin ≤ Λmax) (hdim : ∀ᶠ n in atTop, 1 ≤ d n)
    (hsing : ∀ᶠ (n : ℕ) in atTop,
      Λmin * Real.sqrt n ≤ (Z n).toEuclideanLin.singularValues (d n - 1) ∧
        (Z n).toEuclideanLin.singularValues 0 ≤ Λmax * Real.sqrt n) :
    DesignAsmp d Z Λmin Λmax := by
  refine ⟨hΛmin, hΛle, ?_⟩
  filter_upwards [hdim, hsing] with n hd hs
  exact (singularValues_iff_norm_bounds hd (Z n)
    (mul_nonneg hΛmin.le (Real.sqrt_nonneg n))
    (mul_nonneg (hΛmin.le.trans hΛle) (Real.sqrt_nonneg n))).mpr hs

/-- Recover `DesignAsmp` from `liminf`/`limsup` singular-value conditions (`asmp:design`)
together with eventual boundedness above of `Λ_{n,max} / √n`. -/
theorem designAsmp_of_liminf_limsup_singularValues {d : ℕ → ℕ}
    {Z : ∀ n, Matrix (Fin n) (Fin (d n)) ℝ} {Λmin Λmax : ℝ}
    (hΛmin : 0 < Λmin) (hΛle : Λmin ≤ Λmax) (hdim : ∀ᶠ n in atTop, 1 ≤ d n)
    (hbdd_hi : IsBoundedUnder (· ≤ ·) atTop
      (fun n ↦ (Z n).toEuclideanLin.singularValues 0 / Real.sqrt n))
    (hlo : Λmin < liminf (fun n ↦ (Z n).toEuclideanLin.singularValues (d n - 1) / Real.sqrt n)
      atTop)
    (hhi : limsup (fun n ↦ (Z n).toEuclideanLin.singularValues 0 / Real.sqrt n)
      atTop < Λmax) :
    DesignAsmp d Z Λmin Λmax := by
  have hbdd_lo : IsBoundedUnder (· ≥ ·) atTop
      (fun n ↦ (Z n).toEuclideanLin.singularValues (d n - 1) / Real.sqrt n) :=
    ⟨0, eventually_map.mpr <| Eventually.of_forall fun n ↦
      div_nonneg (LinearMap.singularValues_nonneg _ _) (Real.sqrt_nonneg n)⟩
  have hev_lo := eventually_lt_of_lt_liminf hlo hbdd_lo
  have hev_hi := eventually_lt_of_limsup_lt hhi hbdd_hi
  refine designAsmp_of_singularValues hΛmin hΛle hdim ?_
  filter_upwards [hev_lo, hev_hi, eventually_ge_atTop 1] with n h1 h2 hn1
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
  exact ⟨((lt_div_iff₀ hsqrt).mp h1).le, ((div_lt_iff₀ hsqrt).mp h2).le⟩

/-- Under `DesignAsmp`, `gramMatrix (Z n)` is eventually positive definite and has invertible
determinant. -/
theorem posDef_gramMatrix_of_designAsmp {d : ℕ → ℕ}
    {Z : ∀ n, Matrix (Fin n) (Fin (d n)) ℝ} {Λmin Λmax : ℝ}
    (hdes : DesignAsmp d Z Λmin Λmax) :
    ∀ᶠ n in atTop, (gramMatrix (Z n)).PosDef ∧ IsUnit (gramMatrix (Z n)).det := by
  filter_upwards [hdes.2.2, eventually_ge_atTop 1] with n hv hn1
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
  have hinj : Function.Injective (Z n).mulVec := by
    intro u v huv
    have hdiff : (Z n).toEuclideanLin (WithLp.toLp 2 (u - v)) = 0 := by
      apply WithLp.ofLp_injective 2
      simp [Matrix.toLpLin_apply, Matrix.mulVec_sub, huv]
    have hle := (hv (WithLp.toLp 2 (u - v))).1
    rw [hdiff, norm_zero] at hle
    have hnorm0 : ‖WithLp.toLp 2 (u - v)‖ = 0 := by
      have hpos : 0 < Λmin * Real.sqrt n := mul_pos hdes.1 hsqrt
      nlinarith [norm_nonneg (WithLp.toLp 2 (u - v))]
    ext j
    simpa [sub_eq_zero] using congrArg (fun w : EuclideanSpace ℝ (Fin (d n)) ↦ w j)
      (norm_eq_zero.mp hnorm0)
  exact ⟨(posDef_gramMatrix_iff_injective (Z n)).mpr hinj,
    (isUnit_det_gramMatrix_iff_injective (Z n)).mpr hinj⟩

/-- Under `DesignAsmp`, `empSecondMoment (Z n) j` eventually lies in `[Λmin², Λmax²]`. -/
theorem empSecondMoment_mem_Icc_of_designAsmp {d : ℕ → ℕ}
    {Z : ∀ n, Matrix (Fin n) (Fin (d n)) ℝ} {Λmin Λmax : ℝ}
    (hdes : DesignAsmp d Z Λmin Λmax) :
    ∀ᶠ n in atTop, ∀ j : Fin (d n),
      Λmin ^ 2 ≤ empSecondMoment (Z n) j ∧ empSecondMoment (Z n) j ≤ Λmax ^ 2 := by
  filter_upwards [hdes.2.2, eventually_ge_atTop 1] with n hv hn1 j
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hbnd := hv (EuclideanSpace.single j (1 : ℝ))
  have hsingle : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
    rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
  have hnorm_sq : ‖(Z n).toEuclideanLin (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 =
      (n : ℝ) * empSecondMoment (Z n) j := by
    rw [EuclideanSpace.real_norm_sq_eq, empSecondMoment_eq, ← mul_assoc,
      mul_inv_cancel₀ hn_pos.ne', one_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.toLpLin_apply, EuclideanSpace.single]
  simp only [hsingle, mul_one] at hbnd
  have hlo : (n : ℝ) * Λmin ^ 2 ≤ (n : ℝ) * empSecondMoment (Z n) j := by
    calc (n : ℝ) * Λmin ^ 2 = (Λmin * Real.sqrt n) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hn_pos.le, mul_comm]
      _ ≤ ‖(Z n).toEuclideanLin (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hdes.1.le (Real.sqrt_nonneg n)) hbnd.1 2
      _ = (n : ℝ) * empSecondMoment (Z n) j := hnorm_sq
  have hhi : (n : ℝ) * empSecondMoment (Z n) j ≤ (n : ℝ) * Λmax ^ 2 := by
    calc (n : ℝ) * empSecondMoment (Z n) j
        = ‖(Z n).toEuclideanLin (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 := hnorm_sq.symm
      _ ≤ (Λmax * Real.sqrt n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbnd.2 2
      _ = (n : ℝ) * Λmax ^ 2 := by rw [mul_pow, Real.sq_sqrt hn_pos.le, mul_comm]
  exact ⟨(mul_le_mul_iff_right₀ hn_pos).mp hlo, (mul_le_mul_iff_right₀ hn_pos).mp hhi⟩

/-- Construct `HyperAsmp` from eigenvalue bounds `[σL², σU²]` on symmetric matrices `SigmaEta n`.
-/
theorem hyperAsmp_of_eigenvalues {d : ℕ → ℕ} {μEta : ∀ n, EuclideanSpace ℝ (Fin (d n))}
    {SigmaEta : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ} {a b Mμ σL σU : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσL : 0 < σL) (hσ : σL ≤ σU)
    (hμ : ∀ n (j : Fin (d n)), |μEta n j| ≤ Mμ)
    (hherm : ∀ n, (SigmaEta n).IsHermitian)
    (heig : ∀ n (hSig : (SigmaEta n).IsHermitian) (i : Fin (d n)),
      σL ^ 2 ≤ hSig.eigenvalues i ∧ hSig.eigenvalues i ≤ σU ^ 2) :
    HyperAsmp d μEta SigmaEta a b Mμ σL σU := by
  refine ⟨ha, hb, hσL, hσ, hμ, fun n ↦ ⟨hherm n, fun v ↦ ?_⟩⟩
  let hSig := hherm n
  let bBasis := hSig.eigenvectorBasis
  have hquad : ⟪v, (SigmaEta n).toEuclideanLin v⟫ =
      ∑ i : Fin (d n), hSig.eigenvalues i * ⟪bBasis i, v⟫ ^ 2 := by
    conv_lhs => rw [← bBasis.sum_repr' v]
    rw [hSig.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [hquad, norm_sq_eq_sum_repr_sq bBasis v, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (heig n hSig i).1 (sq_nonneg _),
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (heig n hSig i).2 (sq_nonneg _)⟩

/-- Under `HyperAsmp`, all eigenvalues of `SigmaEta n` lie in `[σL², σU²]`. -/
theorem eigenvalues_mem_Icc_of_hyperAsmp {d : ℕ → ℕ} {μEta : ∀ n, EuclideanSpace ℝ (Fin (d n))}
    {SigmaEta : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ} {a b Mμ σL σU : ℝ}
    (hhyper : HyperAsmp d μEta SigmaEta a b Mμ σL σU) (n : ℕ) (hSig : (SigmaEta n).IsHermitian)
    (i : Fin (d n)) :
    σL ^ 2 ≤ hSig.eigenvalues i ∧ hSig.eigenvalues i ≤ σU ^ 2 := by
  have hray := (hhyper.2.2.2.2.2 n).2 (hSig.eigenvectorBasis i)
  have hnorm : ‖hSig.eigenvectorBasis i‖ = 1 := hSig.eigenvectorBasis.norm_eq_one i
  have hinner : ⟪hSig.eigenvectorBasis i, (SigmaEta n).toEuclideanLin (hSig.eigenvectorBasis i)⟫ =
      hSig.eigenvalues i := by
    rw [hSig.toEuclideanLin_eigenvectorBasis, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]
    simp
  rw [hnorm, one_pow, mul_one, mul_one, hinner] at hray
  exact hray

/-- Under `HyperAsmp`, every `SigmaEta n` is positive definite. -/
theorem posDef_of_hyperAsmp {d : ℕ → ℕ} {μEta : ∀ n, EuclideanSpace ℝ (Fin (d n))}
    {SigmaEta : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ} {a b Mμ σL σU : ℝ}
    (hhyper : HyperAsmp d μEta SigmaEta a b Mμ σL σU) (n : ℕ) : (SigmaEta n).PosDef := by
  have hSig := (hhyper.2.2.2.2.2 n).1
  rw [hSig.posDef_iff_eigenvalues_pos]
  exact fun i ↦ lt_of_lt_of_le (sq_pos_of_pos hhyper.2.2.1)
    (eigenvalues_mem_Icc_of_hyperAsmp hhyper n hSig i).1

/-- Under `HyperAsmp`, `0 < (SigmaEta n).det ≤ (σU²) ^ dₙ`. -/
theorem det_le_of_hyperAsmp {d : ℕ → ℕ} {μEta : ∀ n, EuclideanSpace ℝ (Fin (d n))}
    {SigmaEta : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ} {a b Mμ σL σU : ℝ}
    (hhyper : HyperAsmp d μEta SigmaEta a b Mμ σL σU) (n : ℕ) :
    0 < (SigmaEta n).det ∧ (SigmaEta n).det ≤ (σU ^ 2) ^ d n := by
  have hSig := (hhyper.2.2.2.2.2 n).1
  refine ⟨(posDef_of_hyperAsmp hhyper n).det_pos, ?_⟩
  rw [hSig.det_eq_prod_eigenvalues]
  calc ∏ i : Fin (d n), hSig.eigenvalues i
      ≤ ∏ _i : Fin (d n), σU ^ 2 :=
        Finset.prod_le_prod₀ (fun i _ ↦ (posDef_of_hyperAsmp hhyper n).eigenvalues_pos i |>.le)
          fun i _ ↦ (eigenvalues_mem_Icc_of_hyperAsmp hhyper n hSig i).2
    _ = (σU ^ 2) ^ d n := by simp

/-- Under `HyperAsmp`, `⟪x, (SigmaEta n)⁻¹ x⟫ ≤ (σL²)⁻¹ ‖x‖²` for all `x`. -/
theorem inner_inv_le_of_hyperAsmp {d : ℕ → ℕ} {μEta : ∀ n, EuclideanSpace ℝ (Fin (d n))}
    {SigmaEta : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ} {a b Mμ σL σU : ℝ}
    (hhyper : HyperAsmp d μEta SigmaEta a b Mμ σL σU) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (d n))) :
    ⟪x, (SigmaEta n)⁻¹.toEuclideanLin x⟫ ≤ (σL ^ 2)⁻¹ * ‖x‖ ^ 2 := by
  set S := SigmaEta n
  set y := S⁻¹.toEuclideanLin x
  have hdet : IsUnit S.det := isUnit_iff_ne_zero.mpr (posDef_of_hyperAsmp hhyper n).det_pos.ne'
  have hSy : S.toEuclideanLin y = x := by
    apply WithLp.ofLp_injective 2
    simp only [y, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  have hσL_sq : 0 < σL ^ 2 := sq_pos_of_pos hhyper.2.2.1
  have hray : σL ^ 2 * ‖y‖ ^ 2 ≤ ⟪y, x⟫ := by
    simpa only [S, hSy] using ((hhyper.2.2.2.2.2 n).2 y).1
  by_cases hy : ‖y‖ = 0
  · rw [show ⟪x, y⟫ = 0 by simp [norm_eq_zero.mp hy]]; positivity
  · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
    have hnorm_y : ‖y‖ ≤ (σL ^ 2)⁻¹ * ‖x‖ := by
      have hmul : ‖y‖ * (σL ^ 2 * ‖y‖) ≤ ‖y‖ * ‖x‖ := by
        calc ‖y‖ * (σL ^ 2 * ‖y‖) = σL ^ 2 * ‖y‖ ^ 2 := by ring
          _ ≤ ⟪y, x⟫ := hray
          _ ≤ ‖y‖ * ‖x‖ := real_inner_le_norm y x
      rw [inv_mul_eq_div, le_div_iff₀' hσL_sq]
      exact (mul_le_mul_iff_right₀ hy_pos).mp hmul
    calc ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      _ ≤ ‖x‖ * ((σL ^ 2)⁻¹ * ‖x‖) := mul_le_mul_of_nonneg_left hnorm_y (norm_nonneg x)
      _ = (σL ^ 2)⁻¹ * ‖x‖ ^ 2 := by ring

end BridgesAndSpectralHelpers

section PriorMassLemma

private lemma measurableSet_boxIoo {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ∀ j, |x j - c j| < r} := by
  rw [show {x : EuclideanSpace ℝ (Fin d) | ∀ j, |x j - c j| < r} =
      ⋂ j : Fin d, {x : EuclideanSpace ℝ (Fin d) | |x j - c j| < r} by ext x; simp]
  exact MeasurableSet.iInter fun j ↦ measurableSet_lt
    (continuous_abs.measurable.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.sub measurable_const))
    measurable_const

private lemma measurableSet_boxIcc {d : ℕ} (lo hi : Fin d → ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Set.Icc (lo j) (hi j)} := by
  rw [show {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Set.Icc (lo j) (hi j)} =
      ⋂ j : Fin d, {x : EuclideanSpace ℝ (Fin d) | x j ∈ Set.Icc (lo j) (hi j)} by ext x; simp]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable

private lemma volume_boxIoo {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    volume {x : EuclideanSpace ℝ (Fin d) | ∀ j, |x j - c j| < r} =
      ENNReal.ofReal ((2 * r) ^ d) := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ j, |x j - c j| < r}
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' B =
      Set.pi Set.univ fun j ↦ Set.Ioo (c j - r) (c j + r) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Ioo,
      abs_sub_lt_iff, B, true_implies]
    exact ⟨fun h j ↦ ⟨by linarith [(h j).2], by linarith [(h j).1]⟩,
      fun h j ↦ ⟨by linarith [(h j).2], by linarith [(h j).1]⟩⟩
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      (measurableSet_boxIoo c r).nullMeasurableSet, hpre, Real.volume_pi_Ioo]
  have hterm : ∀ j : Fin d, ENNReal.ofReal ((c j + r) - (c j - r)) = ENNReal.ofReal (2 * r) :=
    fun j ↦ by congr 1; ring
  simp_rw [hterm, Finset.prod_const, Finset.card_fin]
  exact (ENNReal.ofReal_pow (mul_nonneg zero_le_two hr) d).symm

private lemma volume_unitBoxIcc {d : ℕ} (ηStar : EuclideanSpace ℝ (Fin d)) :
    volume {η : EuclideanSpace ℝ (Fin d) |
      ∀ j, η j ∈ Set.Icc (ηStar j - 1 / 2) (ηStar j + 1 / 2)} = 1 := by
  let B : Set (EuclideanSpace ℝ (Fin d)) :=
    {η | ∀ j, η j ∈ Set.Icc (ηStar j - 1 / 2) (ηStar j + 1 / 2)}
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' B =
      Set.Icc (fun j ↦ ηStar j - 1 / 2) (fun j ↦ ηStar j + 1 / 2) := by
    ext η
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def, B]
    exact ⟨fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩, fun h j ↦ ⟨h.1 j, h.2 j⟩⟩
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      (measurableSet_boxIcc _ _).nullMeasurableSet, hpre, Real.volume_Icc_pi]
  have hterm : ∀ j : Fin d, ENNReal.ofReal ((ηStar j + 1 / 2) - (ηStar j - 1 / 2)) = 1 :=
    fun j ↦ by rw [show (ηStar j + 1 / 2) - (ηStar j - 1 / 2) = 1 by ring, ENNReal.ofReal_one]
  simp_rw [hterm]
  simp

private lemma condNormal_box_lower {d : ℕ} {σSq vL vU Mβ r : ℝ}
    (hvL : 0 < vL) (hvU : vL ≤ vU) (hr : 0 < r)
    {βStar φ : EuclideanSpace ℝ (Fin d)} {ρ : Fin d → ℝ} {ωSq : ℝ}
    (hβ : ∀ j, |βStar j| ≤ Mβ)
    (hv : ∀ j, vL ≤ σSq * (φ j * ωSq / ρ j) ∧ σSq * (φ j * ωSq / ρ j) ≤ vU) :
    ENNReal.ofReal
        ((2 * π * vU) ^ (-(d : ℝ) / 2) * (2 * r) ^ d *
          Real.exp (-(d : ℝ) * (Mβ + r) ^ 2 / (2 * vL))) ≤
      proxR2BetaKernel σSq ρ (φ, ωSq) {β | ∀ j, |β j - βStar j| < r} := by
  set v : Fin d → ℝ := fun j ↦ σSq * (φ j * ωSq / ρ j)
  set S : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal v
  have hv_pos : ∀ j, 0 < v j := fun j ↦ lt_of_lt_of_le hvL (hv j).1
  have hvU_pos : 0 < vU := lt_of_lt_of_le hvL hvU
  have hS_posDef : S.PosDef := Matrix.PosDef.diagonal hv_pos
  have hdet_le : S.det ≤ vU ^ d := by
    rw [Matrix.det_diagonal]
    calc ∏ j : Fin d, v j ≤ ∏ _j : Fin d, vU :=
          Finset.prod_le_prod₀ (fun j _ ↦ (hv_pos j).le) (fun j _ ↦ (hv j).2)
      _ = vU ^ d := by simp
  have hdet_rpow : vU ^ (-(d : ℝ) / 2) ≤ S.det ^ (-(1 : ℝ) / 2) := by
    have hpow := Real.rpow_le_rpow_of_nonpos (z := -(1 : ℝ) / 2) hS_posDef.det_pos hdet_le
      (by norm_num)
    rwa [← Real.rpow_natCast vU d, ← Real.rpow_mul hvU_pos.le,
      show (d : ℝ) * (-(1 : ℝ) / 2) = -(d : ℝ) / 2 by ring] at hpow
  have hpi_factor : (2 * π * vU) ^ (-(d : ℝ) / 2) =
      (2 * π) ^ (-(d : ℝ) / 2) * vU ^ (-(d : ℝ) / 2) :=
    Real.mul_rpow (by positivity) hvU_pos.le
  set B : Set (EuclideanSpace ℝ (Fin d)) := {β | ∀ j, |β j - βStar j| < r}
  have hpdf_le : ∀ β ∈ B,
      ENNReal.ofReal ((2 * π * vU) ^ (-(d : ℝ) / 2) *
        Real.exp (-(d : ℝ) * (Mβ + r) ^ 2 / (2 * vL))) ≤
      TauCeti.Probability.multivariateGaussianPDF 0 S β := fun β hβmem ↦ by
    rw [TauCeti.Probability.multivariateGaussianPDF_def]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin, hpi_factor]
    simp only [sub_zero]
    refine mul_le_mul (mul_le_mul_of_nonneg_left hdet_rpow (by positivity))
      ?_ (Real.exp_pos _).le (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg hS_posDef.det_pos.le _))
    rw [Real.exp_le_exp]
    have hinv_S : S⁻¹ = Matrix.diagonal (fun j ↦ (v j)⁻¹) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [show S = Matrix.diagonal v from rfl, Matrix.diagonal_mul_diagonal]
      ext j k
      simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hjk
      · exact mul_inv_cancel₀ (hv_pos j).ne'
      · rfl
    have hquad : ⟪β, S⁻¹.toEuclideanLin β⟫ ≤ (d : ℝ) * (Mβ + r) ^ 2 / vL := by
      rw [hinv_S]
      simp only [Matrix.toLpLin_apply, PiLp.inner_apply, Matrix.mulVec_diagonal,
        RCLike.inner_apply, conj_trivial]
      calc ∑ j : Fin d, (v j)⁻¹ * β j * β j
          = ∑ j : Fin d, (v j)⁻¹ * β j ^ 2 := Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ ∑ _j : Fin d, vL⁻¹ * (Mβ + r) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            have hβj : |β j| ≤ Mβ + r := by
              calc |β j| = |(β j - βStar j) + βStar j| := by ring_nf
                _ ≤ |β j - βStar j| + |βStar j| := abs_add_le _ _
                _ ≤ r + Mβ := add_le_add (hβmem j).le (hβ j)
                _ = Mβ + r := add_comm _ _
            have hsq : β j ^ 2 ≤ (Mβ + r) ^ 2 := by
              rw [← sq_abs (β j)]; exact pow_le_pow_left₀ (abs_nonneg _) hβj 2
            exact mul_le_mul (inv_anti₀ hvL (hv j).1) hsq (sq_nonneg _) (inv_nonneg.mpr hvL.le)
        _ = (d : ℝ) * (Mβ + r) ^ 2 / vL := by simp [div_eq_inv_mul, mul_left_comm]
    calc -(d : ℝ) * (Mβ + r) ^ 2 / (2 * vL)
        = -((d : ℝ) * (Mβ + r) ^ 2 / vL) / 2 := by ring
      _ ≤ -⟪β, S⁻¹.toEuclideanLin β⟫ / 2 := by linarith [hquad]
  rw [proxR2BetaKernel_eq, normalScaleMixtureMeasure_def, normalScaleMixtureCov_def,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS_posDef,
    withDensity_apply _ (measurableSet_boxIoo βStar r)]
  calc ENNReal.ofReal ((2 * π * vU) ^ (-(d : ℝ) / 2) * (2 * r) ^ d *
          Real.exp (-(d : ℝ) * (Mβ + r) ^ 2 / (2 * vL)))
      = ENNReal.ofReal ((2 * π * vU) ^ (-(d : ℝ) / 2) *
          Real.exp (-(d : ℝ) * (Mβ + r) ^ 2 / (2 * vL))) * ENNReal.ofReal ((2 * r) ^ d) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ = ∫⁻ _β in B, ENNReal.ofReal ((2 * π * vU) ^ (-(d : ℝ) / 2) *
          Real.exp (-(d : ℝ) * (Mβ + r) ^ 2 / (2 * vL))) ∂volume := by
          rw [setLIntegral_const, volume_boxIoo βStar hr.le]
    _ ≤ ∫⁻ β in B, TauCeti.Probability.multivariateGaussianPDF 0 S β ∂volume :=
          setLIntegral_mono' (measurableSet_boxIoo βStar r) hpdf_le

private lemma smoothedLogisticNormal_box_lower {d m : ℕ}
    (μEta : EuclideanSpace ℝ (Fin d)) (SigmaEta : Matrix (Fin d) (Fin d) ℝ)
    (G : Fin m → EuclideanSpace ℝ (Fin d)) {Mμ σL σU Mη lam : ℝ}
    (hσL : 0 < σL) (hσ : σL ≤ σU) (hlam : 0 < lam)
    (hμ : ∀ j : Fin d, |μEta j| ≤ Mμ)
    (hS : SigmaEta.PosDef) (hdet : SigmaEta.det ≤ (σU ^ 2) ^ d)
    (hinv : ∀ x : EuclideanSpace ℝ (Fin d),
      ⟪x, SigmaEta⁻¹.toEuclideanLin x⟫ ≤ (σL ^ 2)⁻¹ * ‖x‖ ^ 2)
    (ηStar : EuclideanSpace ℝ (Fin d)) (hη_bnd : ∀ j, |ηStar j| ≤ Mη)
    (hη_feas : ∀ i : Fin m, ⟪G i, ηStar⟫ ≤ -(1 / 2 : ℝ) * ∑ j : Fin d, |G i j|) :
    let c₀ := Real.exp (-2 * Mη - 1)
    let c₁ := Real.exp (2 * Mη + 1)
    let C₂ := max 0 ((1 / 2 : ℝ) * Real.log (2 * π * σU ^ 2) +
      (Mη + Mμ + 1 / 2) ^ 2 / (2 * σL ^ 2))
    ENNReal.ofReal (Real.exp (-C₂ * (d : ℝ))) ≤
      smoothedLogisticNormalPrior μEta SigmaEta (linearConstraintSet G) lam
        {φ | ∀ j, φ j ∈ Set.Icc (c₀ / (d : ℝ)) (c₁ / (d : ℝ))} := by
  intro c₀ c₁ C₂
  set E := linearConstraintSet G
  set B : Set (EuclideanSpace ℝ (Fin d)) :=
    {η | ∀ j, η j ∈ Set.Icc (ηStar j - 1 / 2) (ηStar j + 1 / 2)}
  set Sn : Set (EuclideanSpace ℝ (Fin d)) :=
    {φ | ∀ j, φ j ∈ Set.Icc (c₀ / (d : ℝ)) (c₁ / (d : ℝ))}
  have hdiff_half : ∀ η ∈ B, ∀ j, |η j - ηStar j| ≤ 1 / 2 := fun η hη j ↦
    abs_sub_le_iff.mpr ⟨by linarith [(hη j).2], by linarith [(hη j).1]⟩
  have hBn_sub_E : B ⊆ E := by
    intro η hη i
    have hinner_diff : ⟪G i, η - ηStar⟫ ≤ (1 / 2 : ℝ) * ∑ j : Fin d, |G i j| := by
      rw [PiLp.inner_apply]
      calc ∑ j : Fin d, ⟪G i j, (η - ηStar) j⟫
          = ∑ j : Fin d, G i j * (η j - ηStar j) :=
            Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]
        _ ≤ ∑ j : Fin d, |G i j| * |η j - ηStar j| :=
            Finset.sum_le_sum fun j _ ↦ by rw [← abs_mul]; exact le_abs_self _
        _ ≤ ∑ j : Fin d, |G i j| * (1 / 2 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hdiff_half η hη j) (abs_nonneg _)
        _ = (1 / 2 : ℝ) * ∑ j : Fin d, |G i j| := by rw [← Finset.sum_mul, mul_comm]
    calc ⟪G i, η⟫ = ⟪G i, ηStar⟫ + ⟪G i, η - ηStar⟫ := by rw [← inner_add_right, add_sub_cancel]
      _ ≤ -(1 / 2 : ℝ) * ∑ j : Fin d, |G i j| + (1 / 2 : ℝ) * ∑ j : Fin d, |G i j| :=
          add_le_add (hη_feas i) hinner_diff
      _ = 0 := by ring
  have hBn_sub_pre : B ⊆ softmax ⁻¹' Sn := by
    intro η hη j
    have hexp_coord : ∀ k : Fin d,
        Real.exp (-Mη - 1 / 2) ≤ Real.exp (η k) ∧ Real.exp (η k) ≤ Real.exp (Mη + 1 / 2) :=
      fun k ↦ by
        have hk_abs : |η k| ≤ Mη + 1 / 2 := by
          calc |η k| = |(η k - ηStar k) + ηStar k| := by ring_nf
            _ ≤ |η k - ηStar k| + |ηStar k| := abs_add_le _ _
            _ ≤ 1 / 2 + Mη := add_le_add (hdiff_half η hη k) (hη_bnd k)
            _ = Mη + 1 / 2 := add_comm _ _
        exact ⟨Real.exp_le_exp.mpr (by linarith [(abs_le.mp hk_abs).1]),
          Real.exp_le_exp.mpr (abs_le.mp hk_abs).2⟩
    have hsum_lo : (d : ℝ) * Real.exp (-Mη - 1 / 2) ≤ ∑ k : Fin d, Real.exp (η k) :=
      (by simp : (d : ℝ) * Real.exp (-Mη - 1 / 2) = ∑ _k : Fin d, Real.exp (-Mη - 1 / 2)).trans_le
        (Finset.sum_le_sum fun k _ ↦ (hexp_coord k).1)
    have hsum_hi : ∑ k : Fin d, Real.exp (η k) ≤ (d : ℝ) * Real.exp (Mη + 1 / 2) :=
      (Finset.sum_le_sum fun k _ ↦ (hexp_coord k).2).trans_eq (by simp)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Fin.pos j)
    have hsum_pos : 0 < ∑ k : Fin d, Real.exp (η k) :=
      lt_of_lt_of_le (mul_pos hd_pos (Real.exp_pos _)) hsum_lo
    simp only [Set.mem_Icc, softmax_apply]
    refine ⟨?_, ?_⟩
    · calc c₀ / (d : ℝ)
          = Real.exp (-Mη - 1 / 2) / ((d : ℝ) * Real.exp (Mη + 1 / 2)) := by
            rw [div_mul_eq_div_div, div_right_comm, ← Real.exp_sub]
            simp only [c₀]
            congr 2; ring
        _ ≤ Real.exp (η j) / ∑ k : Fin d, Real.exp (η k) :=
            div_le_div₀ (Real.exp_pos _).le (hexp_coord j).1 hsum_pos hsum_hi
    · calc Real.exp (η j) / ∑ k : Fin d, Real.exp (η k)
          ≤ Real.exp (Mη + 1 / 2) / ((d : ℝ) * Real.exp (-Mη - 1 / 2)) :=
            div_le_div₀ (Real.exp_pos _).le (hexp_coord j).2
              (mul_pos hd_pos (Real.exp_pos _)) hsum_lo
        _ = c₁ / (d : ℝ) := by
            rw [div_mul_eq_div_div, div_right_comm, ← Real.exp_sub]
            simp only [c₁]
            congr 2; ring
  have hgauss_B : ENNReal.ofReal (Real.exp (-C₂ * (d : ℝ))) ≤
      (multivariateGaussian μEta SigmaEta) B := by
    have hσU_pos : 0 < σU := lt_of_lt_of_le hσL hσ
    have hdet_rpow : (σU ^ 2) ^ (-(d : ℝ) / 2) ≤ SigmaEta.det ^ (-(1 : ℝ) / 2) := by
      have hpow := Real.rpow_le_rpow_of_nonpos (z := -(1 : ℝ) / 2) hS.det_pos hdet (by norm_num)
      rwa [← Real.rpow_natCast (σU ^ 2) d, ← Real.rpow_mul (by positivity),
        show (d : ℝ) * (-(1 : ℝ) / 2) = -(d : ℝ) / 2 by ring] at hpow
    have hconst_le : Real.exp (-C₂ * (d : ℝ)) ≤
        (2 * π * σU ^ 2) ^ (-(d : ℝ) / 2) *
          Real.exp (-(d : ℝ) * (Mη + Mμ + 1 / 2) ^ 2 / (2 * σL ^ 2)) := by
      have h2πσ : (2 * π * σU ^ 2) ^ (-(d : ℝ) / 2) =
          Real.exp (-((1 / 2 : ℝ) * Real.log (2 * π * σU ^ 2)) * (d : ℝ)) := by
        rw [Real.rpow_def_of_pos (by positivity)]; congr 1; ring
      rw [h2πσ, ← Real.exp_add, Real.exp_le_exp]
      have hC₂_ge : (1 / 2 : ℝ) * Real.log (2 * π * σU ^ 2) +
          (Mη + Mμ + 1 / 2) ^ 2 / (2 * σL ^ 2) ≤ C₂ := le_max_right _ _
      have hquad_eq : -(d : ℝ) * (Mη + Mμ + 1 / 2) ^ 2 / (2 * σL ^ 2) =
          -((Mη + Mμ + 1 / 2) ^ 2 / (2 * σL ^ 2)) * (d : ℝ) := by ring
      rw [hquad_eq]
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    have hpdf_B : ∀ η ∈ B, ENNReal.ofReal (Real.exp (-C₂ * (d : ℝ))) ≤
        TauCeti.Probability.multivariateGaussianPDF μEta SigmaEta η := fun η hη ↦ by
      rw [TauCeti.Probability.multivariateGaussianPDF_def]
      refine ENNReal.ofReal_le_ofReal (hconst_le.trans ?_)
      rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin,
        Real.mul_rpow (by positivity) (by positivity)]
      refine mul_le_mul (mul_le_mul_of_nonneg_left hdet_rpow (by positivity)) ?_
        (Real.exp_pos _).le (mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_nonneg hS.det_pos.le _))
      rw [Real.exp_le_exp]
      have hnorm_sq : ‖η - μEta‖ ^ 2 ≤ (d : ℝ) * (Mη + Mμ + 1 / 2) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc ∑ j : Fin d, (η j - μEta j) ^ 2
            ≤ ∑ _j : Fin d, (Mη + Mμ + 1 / 2) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              have hj_diff : |η j - μEta j| ≤ Mη + Mμ + 1 / 2 := by
                calc |η j - μEta j| = |(η j - ηStar j) + (ηStar j - μEta j)| := by ring_nf
                  _ ≤ |η j - ηStar j| + |ηStar j - μEta j| := abs_add_le _ _
                  _ ≤ |η j - ηStar j| + (|ηStar j| + |μEta j|) :=
                      add_le_add_right (abs_sub _ _) _
                  _ ≤ 1 / 2 + (Mη + Mμ) :=
                      add_le_add (hdiff_half η hη j) (add_le_add (hη_bnd j) (hμ j))
                  _ = Mη + Mμ + 1 / 2 := by ring
              rw [← sq_abs (η j - μEta j)]; exact pow_le_pow_left₀ (abs_nonneg _) hj_diff 2
          _ = (d : ℝ) * (Mη + Mμ + 1 / 2) ^ 2 := by simp
      have hquad := (hinv (η - μEta)).trans
        (mul_le_mul_of_nonneg_left hnorm_sq (inv_nonneg.mpr (sq_nonneg σL)))
      calc -(d : ℝ) * (Mη + Mμ + 1 / 2) ^ 2 / (2 * σL ^ 2)
          = -((σL ^ 2)⁻¹ * ((d : ℝ) * (Mη + Mμ + 1 / 2) ^ 2)) / 2 := by ring
        _ ≤ -⟪η - μEta, SigmaEta⁻¹.toEuclideanLin (η - μEta)⟫ / 2 := by linarith [hquad]
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS,
      withDensity_apply _ (measurableSet_boxIcc _ _)]
    calc ENNReal.ofReal (Real.exp (-C₂ * (d : ℝ)))
        = ∫⁻ _η in B, ENNReal.ofReal (Real.exp (-C₂ * (d : ℝ))) ∂volume := by
          rw [setLIntegral_const, volume_unitBoxIcc, mul_one]
      _ ≤ ∫⁻ η in B, TauCeti.Probability.multivariateGaussianPDF μEta SigmaEta η ∂volume :=
          setLIntegral_mono' (measurableSet_boxIcc _ _) hpdf_B
  have hZ := proxNormConst_pos_and_le_one (multivariateGaussian μEta SigmaEta) E hlam
  have hZinv :
      1 ≤ (ENNReal.ofReal (proxNormConst (multivariateGaussian μEta SigmaEta) E lam))⁻¹ := by
    rw [← one_div, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hZ.1).ne')
      (Or.inl ENNReal.ofReal_ne_top), one_mul]
    exact ENNReal.ofReal_le_one.mpr hZ.2
  have hsmooth_B : (multivariateGaussian μEta SigmaEta) B ≤
      (smoothedGaussianPrior μEta SigmaEta E lam) B := by
    rw [smoothedGaussianPrior_eq, proxConstrainedMeasure_eq, smul_apply, smul_eq_mul,
      withDensity_apply _ (measurableSet_boxIcc _ _)]
    have hlint_B : ∫⁻ η in B, ENNReal.ofReal (proxWeight E lam η)
        ∂(multivariateGaussian μEta SigmaEta) = (multivariateGaussian μEta SigmaEta) B := by
      calc ∫⁻ η in B, ENNReal.ofReal (proxWeight E lam η) ∂(multivariateGaussian μEta SigmaEta)
          = ∫⁻ _η in B, (1 : ℝ≥0∞) ∂(multivariateGaussian μEta SigmaEta) :=
            setLIntegral_congr_fun (measurableSet_boxIcc _ _) fun η hη ↦ by
              simp [proxWeight_eq, Metric.infDist_zero_of_mem (hBn_sub_E hη)]
        _ = (multivariateGaussian μEta SigmaEta) B := by simp
    rw [hlint_B]
    exact le_mul_of_one_le_left' hZinv
  rw [smoothedLogisticNormalPrior_eq,
    Measure.map_apply measurable_softmax (measurableSet_boxIcc _ _)]
  exact hgauss_B.trans (hsmooth_B.trans (measure_mono hBn_sub_pre))

private lemma betaPrime_interval_lower {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {d : ℕ}
    (hd : 1 ≤ d) :
    let K' := (2 : ℝ) ^ (-a - 2 * b - 1) / beta a b
    let C₃ := max 0 (-Real.log K')
    ENNReal.ofReal (Real.exp (-b * Real.log (d : ℝ) - C₃)) ≤
      TauCeti.Probability.betaPrimeMeasure a b (Set.Icc (d : ℝ) (2 * (d : ℝ))) := by
  intro K' C₃
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hbeta_pos : 0 < beta a b := beta_pos ha hb
  have hK'_pos : 0 < K' := div_pos (Real.rpow_pos_of_pos two_pos _) hbeta_pos
  have hconst_le : Real.exp (-b * Real.log (d : ℝ) - C₃) ≤ K' * (d : ℝ) ^ (-b) := by
    have hK'_ge : Real.exp (-C₃) ≤ K' := by
      rw [← Real.exp_log hK'_pos]
      exact Real.exp_le_exp.mpr (by linarith [le_max_right (0 : ℝ) (-Real.log K')])
    rw [Real.rpow_def_of_pos hd_pos, sub_eq_add_neg, Real.exp_add, mul_comm (Real.log _),
      mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_right hK'_ge (Real.exp_pos _).le
  have hpdf_lower : ∀ t ∈ Set.Icc (d : ℝ) (2 * (d : ℝ)),
      ENNReal.ofReal (K' * (d : ℝ) ^ (-b) / (d : ℝ)) ≤
        TauCeti.Probability.betaPrimePDF a b t := fun t ⟨ht_lo, ht_hi⟩ ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le hd_pos ht_lo
    rw [TauCeti.Probability.betaPrimePDF_eq_ofReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [TauCeti.Probability.betaPrimePDFReal_of_pos ha hb ht_pos]
    have h1d_le : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h1t : (2 * t) ^ (-a - b) ≤ (1 + t) ^ (-a - b) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have ht_pow : (2 * (d : ℝ)) ^ (-b - 1) ≤ t ^ (-b - 1) :=
      Real.rpow_le_rpow_of_nonpos ht_pos ht_hi (by linarith)
    have hfac1 : (2 : ℝ) ^ (-a - b) * t ^ (-b - 1) ≤ t ^ (a - 1) * (1 + t) ^ (-a - b) := by
      calc (2 : ℝ) ^ (-a - b) * t ^ (-b - 1)
          = (2 : ℝ) ^ (-a - b) * (t ^ (a - 1) * t ^ (-a - b)) := by
            rw [← Real.rpow_add ht_pos, show a - 1 + (-a - b) = -b - 1 by ring]
        _ = t ^ (a - 1) * (2 * t) ^ (-a - b) := by
            rw [Real.mul_rpow zero_le_two ht_pos.le]; ring
        _ ≤ t ^ (a - 1) * (1 + t) ^ (-a - b) :=
            mul_le_mul_of_nonneg_left h1t (Real.rpow_nonneg ht_pos.le _)
    have hd_pow : (d : ℝ) ^ (-b) / (d : ℝ) = (d : ℝ) ^ (-b - 1) := by
      rw [← Real.rpow_sub_one hd_pos.ne']
    have h2_pow : (2 : ℝ) ^ (-a - 2 * b - 1) = (2 : ℝ) ^ (-a - b) * (2 : ℝ) ^ (-b - 1) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    calc K' * (d : ℝ) ^ (-b) / (d : ℝ)
        = (2 : ℝ) ^ (-a - 2 * b - 1) * ((d : ℝ) ^ (-b) / (d : ℝ)) / beta a b := by
          simp only [K']; ring
      _ = (2 : ℝ) ^ (-a - b) * (2 * (d : ℝ)) ^ (-b - 1) / beta a b := by
          rw [hd_pow, h2_pow, Real.mul_rpow zero_le_two hd_pos.le]; ring
      _ ≤ (2 : ℝ) ^ (-a - b) * t ^ (-b - 1) / beta a b :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left ht_pow (Real.rpow_nonneg zero_le_two _)) hbeta_pos.le
      _ ≤ t ^ (a - 1) * (1 + t) ^ (-a - b) / beta a b :=
          div_le_div_of_nonneg_right hfac1 hbeta_pos.le
  rw [TauCeti.Probability.betaPrimeMeasure_eq_withDensity, withDensity_apply _ measurableSet_Icc]
  calc ENNReal.ofReal (Real.exp (-b * Real.log (d : ℝ) - C₃))
      ≤ ENNReal.ofReal (K' * (d : ℝ) ^ (-b)) := ENNReal.ofReal_le_ofReal hconst_le
    _ = ∫⁻ _t in Set.Icc (d : ℝ) (2 * (d : ℝ)),
          ENNReal.ofReal (K' * (d : ℝ) ^ (-b) / (d : ℝ)) ∂volume := by
        rw [setLIntegral_const, Real.volume_Icc, show 2 * (d : ℝ) - (d : ℝ) = (d : ℝ) by ring,
          ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hd_pos.ne']
    _ ≤ ∫⁻ t in Set.Icc (d : ℝ) (2 * (d : ℝ)), TauCeti.Probability.betaPrimePDF a b t ∂volume :=
        setLIntegral_mono' measurableSet_Icc hpdf_lower

/-- **Small-ball prior mass lower bound (`lem:prior-mass`)**: for every `Δ > 0`, there is a constant
`CΔ` independent of `n` and `lam` such that eventually in `n`, for every positive smoothing
sequence `lam`, `-log Πₙ(‖β - βₙ*‖ < Δ n^(-1/2)) ≤ CΔ dₙ log n`. -/
theorem proxR2ArrayPrior_smallBall_lower_bound
    {d m : ℕ → ℕ} {Z : ∀ n, Matrix (Fin n) (Fin (d n)) ℝ}
    {βStar μEta : ∀ n, EuclideanSpace ℝ (Fin (d n))}
    {SigmaEta : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ}
    {G : ∀ n, Fin (m n) → EuclideanSpace ℝ (Fin (d n))}
    {Λmin Λmax Mβ a b Mμ σL σU Mη σSq Δ : ℝ}
    (hdim : DimAsmp d) (hdes : DesignAsmp d Z Λmin Λmax)
    (htruth : BoundedTruthAsmp d βStar Mβ)
    (hhyper : HyperAsmp d μEta SigmaEta a b Mμ σL σU)
    (hfeas : StrictFeasibilityAsmp d m G Mη)
    (hσ : 0 < σSq) (hΔ : 0 < Δ) :
    ∃ CΔ : ℝ, ∀ᶠ n in atTop, ∀ lam : ℕ → ℝ, (∀ k, 0 < lam k) →
      0 < (proxR2ArrayPrior d m Z μEta SigmaEta G a b σSq lam n).real
          {β | ‖β - βStar n‖ < Δ * (n : ℝ) ^ (-(1 / 2 : ℝ))} ∧
        -Real.log ((proxR2ArrayPrior d m Z μEta SigmaEta G a b σSq lam n).real
          {β | ‖β - βStar n‖ < Δ * (n : ℝ) ^ (-(1 / 2 : ℝ))}) ≤
          CΔ * (d n : ℝ) * Real.log n := by
  have ha : 0 < a := hhyper.1
  have hb : 0 < b := hhyper.2.1
  have hσL : 0 < σL := hhyper.2.2.1
  have hσLU : σL ≤ σU := hhyper.2.2.2.1
  have hΛmin : 0 < Λmin := hdes.1
  have hΛle : Λmin ≤ Λmax := hdes.2.1
  have hΛmax : 0 < Λmax := lt_of_lt_of_le hΛmin hΛle
  have hMβ_nn : 0 ≤ Mβ := by
    obtain ⟨n₀, hn₀⟩ := (eventually_dim_lt_of_dimAsmp hdim).exists
    exact le_trans (abs_nonneg _) (htruth n₀ ⟨0, hn₀.1⟩)
  let c₀ : ℝ := Real.exp (-2 * Mη - 1)
  let c₁ : ℝ := Real.exp (2 * Mη + 1)
  let vL : ℝ := σSq * c₀ / Λmax ^ 2
  let vU : ℝ := 2 * σSq * c₁ / Λmin ^ 2
  have hvL_pos : 0 < vL := by positivity
  have hvL_le_vU : vL ≤ vU := by
    obtain ⟨n₀, hn₀⟩ := (eventually_dim_lt_of_dimAsmp hdim).exists
    obtain ⟨ηStar, hη_bnd, _⟩ := hfeas n₀
    have hMη_nn : 0 ≤ Mη := le_trans (abs_nonneg _) (hη_bnd ⟨0, hn₀.1⟩)
    have hc₀_le : c₀ ≤ c₁ := Real.exp_le_exp.mpr (by linarith)
    refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ hΛmin.le hΛle 2)
    nlinarith [hσ.le, hc₀_le, Real.exp_pos (-2 * Mη - 1)]
  let C₁ : ℝ := max 0 (|Real.log Δ| + Real.log (Real.sqrt (2 * π * vU) / 2) +
    (Mβ + 1) ^ 2 / (2 * vL))
  let C₂ : ℝ := max 0 ((1 / 2 : ℝ) * Real.log (2 * π * σU ^ 2) +
    (Mη + Mμ + 1 / 2) ^ 2 / (2 * σL ^ 2))
  let K' : ℝ := (2 : ℝ) ^ (-a - 2 * b - 1) / beta a b
  let C₃ : ℝ := max 0 (-Real.log K')
  refine ⟨1 + C₁ + C₂ + b + C₃, ?_⟩
  have hr_ev : ∀ᶠ n : ℕ in atTop, Δ ≤ Real.sqrt (n : ℝ) :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop Δ
  filter_upwards [eventually_dim_lt_of_dimAsmp hdim, empSecondMoment_mem_Icc_of_designAsmp hdes,
    hr_ev, eventually_ge_atTop 1] with n ⟨hd1, hdn, hlogn1, hlogd_le⟩ hρ_bnd hΔ_sqrt hn1
  intro lam hlam
  have hd_pos : (0 : ℝ) < d n := Nat.cast_pos.mpr hd1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let r : ℝ := Δ / Real.sqrt ((n : ℝ) * (d n : ℝ))
  have hr_pos : 0 < r := div_pos hΔ (Real.sqrt_pos.mpr (mul_pos hn_pos hd_pos))
  have hr_le_one : r ≤ 1 := (div_le_one (Real.sqrt_pos.mpr (mul_pos hn_pos hd_pos))).mpr
    (hΔ_sqrt.trans (Real.sqrt_le_sqrt (le_mul_of_one_le_right hn_pos.le
      (by exact_mod_cast hd1))))
  let Cn : Set (EuclideanSpace ℝ (Fin (d n))) := {β | ∀ j, |β j - βStar n j| < r}
  let ball : Set (EuclideanSpace ℝ (Fin (d n))) :=
    {β | ‖β - βStar n‖ < Δ * (n : ℝ) ^ (-(1 / 2 : ℝ))}
  have hCn_sub_ball : Cn ⊆ ball := fun β hβ ↦ by
    have hsq_lt : ‖β - βStar n‖ ^ 2 < (Δ * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ j : Fin (d n), (β j - βStar n j) ^ 2
          < ∑ _j : Fin (d n), r ^ 2 :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd1⟩, Finset.mem_univ _⟩ fun j _ ↦ by
              rw [← sq_abs (β j - βStar n j)]
              exact sq_lt_sq' (by linarith [abs_nonneg (β j - βStar n j), hβ j]) (hβ j)
        _ = (Δ * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, r, div_pow,
              Real.sq_sqrt (mul_pos hn_pos hd_pos).le, mul_pow]
            rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hn_pos.le,
              show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
            field_simp [hn_pos.ne', hd_pos.ne']
    exact (sq_lt_sq₀ (norm_nonneg _)
      (mul_pos hΔ (Real.rpow_pos_of_pos hn_pos _)).le).mp hsq_lt
  let Sn : Set (EuclideanSpace ℝ (Fin (d n))) :=
    {φ | ∀ j, φ j ∈ Set.Icc (c₀ / (d n : ℝ)) (c₁ / (d n : ℝ))}
  let In : Set ℝ := Set.Icc (d n : ℝ) (2 * (d n : ℝ))
  have hcond_step : ∀ p ∈ Sn ×ˢ In,
      ENNReal.ofReal (Real.exp (-((d n : ℝ) * (Real.log n + C₁)))) ≤
        proxR2BetaKernel σSq (empSecondMoment (Z n)) p Cn := fun ⟨φ, ωSq⟩ ⟨hφ, hω⟩ ↦ by
    have hv_bnd : ∀ j : Fin (d n),
        vL ≤ σSq * (φ j * ωSq / empSecondMoment (Z n) j) ∧
          σSq * (φ j * ωSq / empSecondMoment (Z n) j) ≤ vU := fun j ↦ by
      refine ⟨?_, ?_⟩
      · calc vL = σSq * ((c₀ / (d n : ℝ)) * (d n : ℝ) / Λmax ^ 2) := by
              simp only [vL]; field_simp [hd_pos.ne']
          _ ≤ σSq * (φ j * ωSq / empSecondMoment (Z n) j) :=
              mul_le_mul_of_nonneg_left (div_le_div₀
                (mul_nonneg ((div_nonneg (Real.exp_pos _).le hd_pos.le).trans (hφ j).1)
                  (hd_pos.le.trans hω.1))
                (mul_le_mul (hφ j).1 hω.1 hd_pos.le
                  ((div_nonneg (Real.exp_pos _).le hd_pos.le).trans (hφ j).1))
                (lt_of_lt_of_le (sq_pos_of_pos hΛmin) (hρ_bnd j).1) (hρ_bnd j).2) hσ.le
      · calc σSq * (φ j * ωSq / empSecondMoment (Z n) j)
            ≤ σSq * ((c₁ / (d n : ℝ)) * (2 * (d n : ℝ)) / Λmin ^ 2) :=
              mul_le_mul_of_nonneg_left (div_le_div₀
                (mul_nonneg (div_nonneg (Real.exp_pos _).le hd_pos.le)
                  (mul_nonneg zero_le_two hd_pos.le))
                (mul_le_mul (hφ j).2 hω.2 (hd_pos.le.trans hω.1)
                  (div_nonneg (Real.exp_pos _).le hd_pos.le))
                (sq_pos_of_pos hΛmin) (hρ_bnd j).1) hσ.le
          _ = vU := by simp only [vU]; field_simp [hd_pos.ne']
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (condNormal_box_lower hvL_pos hvL_le_vU hr_pos (htruth n) hv_bnd)
    have hvU_pos : 0 < vU := lt_of_lt_of_le hvL_pos hvL_le_vU
    have hsqrt_pos : 0 < Real.sqrt (2 * π * vU) := Real.sqrt_pos.mpr (by positivity)
    have hpow_exp : (2 * π * vU) ^ (-(d n : ℝ) / 2) * (2 * r) ^ d n =
        Real.exp (-((d n : ℝ) * (Real.log (1 / r) + Real.log (Real.sqrt (2 * π * vU) / 2)))) := by
      have h1 : (2 * π * vU) ^ (-(d n : ℝ) / 2) = (Real.sqrt (2 * π * vU))⁻¹ ^ d n := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), ← Real.rpow_natCast _ (d n),
          ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rw [h1, ← mul_pow, ← Real.rpow_natCast _ (d n),
        Real.rpow_def_of_pos (mul_pos (inv_pos.mpr hsqrt_pos) (by positivity))]
      congr 1
      have hlog_eq : Real.log ((Real.sqrt (2 * π * vU))⁻¹ * (2 * r)) =
          -(Real.log (1 / r) + Real.log (Real.sqrt (2 * π * vU) / 2)) := by
        rw [Real.log_mul (inv_pos.mpr hsqrt_pos).ne' (by positivity), Real.log_inv,
          Real.log_mul two_ne_zero hr_pos.ne', Real.log_div hsqrt_pos.ne' two_ne_zero,
          Real.log_div one_ne_zero hr_pos.ne', Real.log_one]
        ring
      rw [hlog_eq]; ring
    rw [hpow_exp, ← Real.exp_add, Real.exp_le_exp]
    have hlog_r : Real.log (1 / r) ≤ Real.log n + |Real.log Δ| := by
      rw [show 1 / r = Real.sqrt ((n : ℝ) * (d n : ℝ)) / Δ by simp only [r, one_div_div],
        Real.log_div (Real.sqrt_pos.mpr (mul_pos hn_pos hd_pos)).ne' hΔ.ne',
        Real.sqrt_eq_rpow, Real.log_rpow (mul_pos hn_pos hd_pos),
        Real.log_mul hn_pos.ne' hd_pos.ne']
      linarith [neg_le_abs (Real.log Δ)]
    have hsq_Mβ : (Mβ + r) ^ 2 / (2 * vL) ≤ (Mβ + 1) ^ 2 / (2 * vL) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity)
    have hC₁_ge : |Real.log Δ| + Real.log (Real.sqrt (2 * π * vU) / 2) +
        (Mβ + 1) ^ 2 / (2 * vL) ≤ C₁ := le_max_right _ _
    have hmul_le : (d n : ℝ) * (Real.log (1 / r) + Real.log (Real.sqrt (2 * π * vU) / 2) +
        (Mβ + r) ^ 2 / (2 * vL)) ≤ (d n : ℝ) * (Real.log n + C₁) :=
      mul_le_mul_of_nonneg_left (by linarith) hd_pos.le
    have hrhs : -((d n : ℝ) * (Real.log (1 / r) + Real.log (Real.sqrt (2 * π * vU) / 2))) +
        -(d n : ℝ) * (Mβ + r) ^ 2 / (2 * vL) =
        -((d n : ℝ) * (Real.log (1 / r) + Real.log (Real.sqrt (2 * π * vU) / 2) +
          (Mβ + r) ^ 2 / (2 * vL))) := by ring
    rw [hrhs]
    exact neg_le_neg hmul_le
  obtain ⟨ηStar, hη_bnd, hη_feas⟩ := hfeas n
  have hln_lower := smoothedLogisticNormal_box_lower (μEta n) (SigmaEta n) (G n) hσL hσLU
    (hlam n) (hhyper.2.2.2.2.1 n) (posDef_of_hyperAsmp hhyper n) (det_le_of_hyperAsmp hhyper n).2
    (inner_inv_le_of_hyperAsmp hhyper n) ηStar hη_bnd hη_feas
  have hbp_lower := betaPrime_interval_lower ha hb hd1
  have _ := isProbabilityMeasure_smoothedLogisticNormalPrior (μEta n) (SigmaEta n)
    (linearConstraintSet (G n)) (hlam n)
  have _ := TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure ha hb
  have hprod_lower :
      ENNReal.ofReal (Real.exp (-((1 + C₁ + C₂ + b + C₃) * (d n : ℝ) * Real.log n))) ≤
        proxR2ArrayPrior d m Z μEta SigmaEta G a b σSq lam n Cn := by
    rw [proxR2ArrayPrior_def, proxR2BetaPrior_eq,
      Measure.bind_apply (measurableSet_boxIoo (βStar n) r)
        (measurable_proxR2BetaKernel σSq (empSecondMoment (Z n))).aemeasurable]
    have hprod_step :
        ENNReal.ofReal (Real.exp (-((d n : ℝ) * (Real.log n + C₁)))) *
          (ENNReal.ofReal (Real.exp (-C₂ * (d n : ℝ))) *
            ENNReal.ofReal (Real.exp (-b * Real.log (d n : ℝ) - C₃))) ≤
        ∫⁻ p in Sn ×ˢ In, proxR2BetaKernel σSq (empSecondMoment (Z n)) p Cn
          ∂((smoothedLogisticNormalPrior (μEta n) (SigmaEta n) (linearConstraintSet (G n))
            (lam n)).prod (TauCeti.Probability.betaPrimeMeasure a b)) := by
      calc ENNReal.ofReal (Real.exp (-((d n : ℝ) * (Real.log n + C₁)))) *
              (ENNReal.ofReal (Real.exp (-C₂ * (d n : ℝ))) *
                ENNReal.ofReal (Real.exp (-b * Real.log (d n : ℝ) - C₃)))
          ≤ ENNReal.ofReal (Real.exp (-((d n : ℝ) * (Real.log n + C₁)))) *
              ((smoothedLogisticNormalPrior (μEta n) (SigmaEta n) (linearConstraintSet (G n))
                (lam n)).prod (TauCeti.Probability.betaPrimeMeasure a b)) (Sn ×ˢ In) := by
              rw [Measure.prod_prod]
              gcongr
        _ = ∫⁻ _p in Sn ×ˢ In,
              ENNReal.ofReal (Real.exp (-((d n : ℝ) * (Real.log n + C₁))))
              ∂((smoothedLogisticNormalPrior (μEta n) (SigmaEta n) (linearConstraintSet (G n))
                (lam n)).prod (TauCeti.Probability.betaPrimeMeasure a b)) := by
              rw [setLIntegral_const]
        _ ≤ ∫⁻ p in Sn ×ˢ In, proxR2BetaKernel σSq (empSecondMoment (Z n)) p Cn
              ∂((smoothedLogisticNormalPrior (μEta n) (SigmaEta n) (linearConstraintSet (G n))
                (lam n)).prod (TauCeti.Probability.betaPrimeMeasure a b)) :=
              setLIntegral_mono' ((measurableSet_boxIcc _ _).prod measurableSet_Icc) hcond_step
    have hprod_ofReal :
        ENNReal.ofReal (Real.exp (-((1 + C₁ + C₂ + b + C₃) * (d n : ℝ) * Real.log n))) ≤
          ENNReal.ofReal (Real.exp (-((d n : ℝ) * (Real.log n + C₁)))) *
            (ENNReal.ofReal (Real.exp (-C₂ * (d n : ℝ))) *
              ENNReal.ofReal (Real.exp (-b * Real.log (d n : ℝ) - C₃))) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hd_ge1 : (1 : ℝ) ≤ d n := by exact_mod_cast hd1
      have hd_le_dlogn : (d n : ℝ) ≤ (d n : ℝ) * Real.log n :=
        le_mul_of_one_le_right hd_pos.le hlogn1
      have hlogd_le_dlogn : Real.log (d n : ℝ) ≤ (d n : ℝ) * Real.log n :=
        hlogd_le.trans (le_mul_of_one_le_left (by linarith) hd_ge1)
      have h1_le_dlogn : 1 ≤ (d n : ℝ) * Real.log n := hd_ge1.trans hd_le_dlogn
      have hexp_bound : (d n : ℝ) * (Real.log n + C₁) + C₂ * (d n : ℝ) +
          b * Real.log (d n : ℝ) + C₃ ≤ (1 + C₁ + C₂ + b + C₃) * (d n : ℝ) * Real.log n := by
        have hC₁_nn : 0 ≤ C₁ := le_max_left _ _
        have hC₂_nn : 0 ≤ C₂ := le_max_left _ _
        have hterm1 := mul_le_mul_of_nonneg_left hd_le_dlogn hC₁_nn
        have hterm2 := mul_le_mul_of_nonneg_left hd_le_dlogn hC₂_nn
        have hterm3 := mul_le_mul_of_nonneg_left hlogd_le_dlogn hb.le
        have hterm4 := le_mul_of_one_le_right (le_max_left (0 : ℝ) (-Real.log K')) h1_le_dlogn
        nlinarith
      linarith
    exact hprod_ofReal.trans (hprod_step.trans (setLIntegral_le_lintegral _ _))
  have _ : IsProbabilityMeasure (proxR2ArrayPrior d m Z μEta SigmaEta G a b σSq lam n) :=
    isProbabilityMeasure_proxR2ArrayPrior d m Z μEta SigmaEta G ha hb σSq n (hlam n)
  have hball_real :
      Real.exp (-((1 + C₁ + C₂ + b + C₃) * (d n : ℝ) * Real.log n)) ≤
        (proxR2ArrayPrior d m Z μEta SigmaEta G a b σSq lam n).real ball := by
    rw [Measure.real, ← ENNReal.toReal_ofReal (Real.exp_pos _).le]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (hprod_lower.trans (measure_mono hCn_sub_ball))
  refine ⟨lt_of_lt_of_le (Real.exp_pos _) hball_real, ?_⟩
  have hlog_le := Real.log_le_log (Real.exp_pos _) hball_real
  rw [Real.log_exp] at hlog_le
  linarith

end PriorMassLemma

end Papers.arxiv_2610_38879
