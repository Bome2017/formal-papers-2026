module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilhem Repetto, Nojan Sheybani, Gabrielle
   De Micheli, Farinaz Koushanfar, "PAC to the Future: Zero-Knowledge Proofs of PAC Private
   Systems", arXiv:2602.11954, https://arxiv.org/abs/2602.11954. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2602_11954.Cholesky
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Kernel.Composition.Lemmas
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Kernel.Composition.ParallelComp

/-!
# PAC Privacy, Mutual Information, and Anisotropic Noise Determination (Sections 2.2 & 4.2)

Formalization of the $(\delta, \rho, D)$-PAC privacy game (Section 2.2, `main.tex:435-467`,
Figure 1 `fig:pac_game`), its mutual-information privacy guarantee via data processing and
Pinsker's inequality, exact equal-covariance Gaussian KL divergence, and Algorithm 3 (`algo:fh`,
`main.tex:652-688`, `main.tex:514-515`) for anisotropic Gaussian noise determination and its
`O(√(d / β))` expected `L²` noise bound (`main.tex:466`).

## Main definitions

- `Papers.arxiv_2602_11954.pacWinSet`, `pacGameLaw`, `pacWinProb`, `IsPACPrivate`:
  the $(\delta, \rho, D)$-PAC privacy game (`main.tex:453-463`).
- `Papers.arxiv_2602_11954.mutualInfo`: measure-theoretic mutual information
  `klDiv (D ⊗ₘ M) (D.prod (M ∘ₘ D))`.
- `Papers.arxiv_2602_11954.gaussianAdditiveKernel`: Markov kernel `x ↦ N(f x, S)`.
- `Papers.arxiv_2602_11954.anisotropicDiag`, `anisotropicCovariance`, `algoFhCovariance`:
  Algorithm 3 (`main.tex:652-688`) diagonal noise variance allocation.

## Main results

- `Papers.arxiv_2602_11954.pacWinProb_le_prior_add_sqrt_mi` &
  `isPACPrivate_of_mutualInfo_le`: bounding adversary success via mutual information
  (`main.tex:466`).
- `Papers.arxiv_2602_11954.klDiv_multivariateGaussian_same_cov`: exact KL divergence between
  equal-covariance multivariate Gaussians.
- `Papers.arxiv_2602_11954.anisotropicDiag_budget_eq` & `anisotropicDiag_trace_optimal`:
  exact MI budget saturation and Cauchy-Schwarz optimality of Algorithm 3 (`main.tex:673`).
- `Papers.arxiv_2602_11954.algoFh_mutualInfo_le_beta`: `MI(X; M(X) + B) ≤ β`
  (`main.tex:514-515`).
- `Papers.arxiv_2602_11954.integral_norm_anisotropic_le`: expected `L²` noise bound
  `E[‖B‖₂] ≤ √((∑ k, σ k) / 2) * √(d / β)` (`main.tex:466`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped Matrix ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_11954

section PACGame

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Binary reward function `ρ : X × X → {0, 1}` for the PAC privacy game (`main.tex:447`),
represented with codomain `Fin 2`. -/
abbrev RewardFn (α : Type*) := α → α → Fin 2

/-- Equality reward function `ρ(x, x') = 1 ↔ x = x'` (`main.tex:447`). -/
noncomputable def eqReward (α : Type*) : RewardFn α := by
  classical
  exact fun x x' ↦ if x = x' then 1 else 0

/-- Characterization of the equality reward function (`main.tex:447`). -/
theorem eqReward_eq_one_iff {α : Type*} (x x' : α) : eqReward α x x' = 1 ↔ x = x' := by
  classical
  simp [eqReward]

/-- Metric-ball reward function `ρ(x, x') = 1 ↔ dist x x' < ε` (`main.tex:447`). -/
noncomputable def metricBallReward {α : Type*} [PseudoMetricSpace α] (ε : ℝ) : RewardFn α := by
  classical
  exact fun x x' ↦ if dist x x' < ε then 1 else 0

/-- The winning event `{(x, x') | ρ x x' = 1}` in the PAC game (`main.tex:461`). -/
def pacWinSet (ρ : RewardFn X) : Set (X × X) :=
  {p : X × X | ρ p.1 p.2 = 1}

/-- Joint distribution of `(X, X̃)` in the PAC game (`fig:pac_game`, `main.tex:454-463`):
the user draws `X ~ D` and sends `Y ~ M(X)`, and the adversary outputs `X̃ ~ A(Y)`. -/
noncomputable def pacGameLaw (D : Measure X) (M : Kernel X Y) (A : Kernel Y X) :
    Measure (X × X) :=
  D ⊗ₘ (A ∘ₖ M)

instance isProbabilityMeasure_pacGameLaw (D : Measure X) [IsProbabilityMeasure D]
    (M : Kernel X Y) [IsMarkovKernel M] (A : Kernel Y X) [IsMarkovKernel A] :
    IsProbabilityMeasure (pacGameLaw D M A) := by
  rw [pacGameLaw]
  infer_instance

/-- Probability that adversary `A` wins the PAC game against mechanism `M` on prior `D`
and reward `ρ` (`main.tex:453-463`). -/
noncomputable def pacWinProb (D : Measure X) (M : Kernel X Y) (ρ : RewardFn X)
    (A : Kernel Y X) : ℝ :=
  (pacGameLaw D M A).real (pacWinSet ρ)

/-- A mechanism `M` is `(δ, ρ, D)`-PAC private (`main.tex:453`) if `δ ∈ (0, 1)` and no
Markov-kernel adversary `A` wins the PAC game with probability greater than `1 - δ`. -/
def IsPACPrivate (D : Measure X) (M : Kernel X Y) (ρ : RewardFn X) (δ : ℝ) : Prop :=
  0 < δ ∧ δ < 1 ∧ ∀ (A : Kernel Y X) [IsMarkovKernel A], pacWinProb D M ρ A ≤ 1 - δ

/-- Optimal prior guessing probability `sup_{x'} P_{X ~ D}(ρ(X, x') = 1)` achievable without
observing the mechanism output. -/
noncomputable def priorSuccessBound (D : Measure X) (ρ : RewardFn X) : ℝ :=
  sSup (Set.range fun x' : X ↦ D.real {x : X | ρ x x' = 1})

/-- Measure-theoretic mutual information `MI(X; Y) = D_KL(P_{X,Y} ‖ P_X ⊗ P_Y)` between input
`X ~ D` and mechanism output `Y ~ M(X)`. -/
noncomputable def mutualInfo (D : Measure X) (M : Kernel X Y) : ℝ≥0∞ :=
  klDiv (D ⊗ₘ M) (D.prod (M ∘ₘ D))

private theorem nonempty_of_isProbabilityMeasure (D : Measure X) [IsProbabilityMeasure D] :
    Nonempty X := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 : D Set.univ = 1 := measure_univ
  have h0 : (Set.univ : Set X) = ∅ := Set.eq_empty_of_isEmpty _
  rw [h0, measure_empty] at h1
  exact zero_ne_one h1

private theorem measureReal_le_one_of_prob (D : Measure X) [IsProbabilityMeasure D] (s : Set X) :
    D.real s ≤ 1 := by
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := D) (s := s))).trans_eq
    ENNReal.toReal_one

/-- The prior guessing bound is nonnegative for any probability distribution `D`. -/
theorem priorSuccessBound_nonneg (D : Measure X) [IsProbabilityMeasure D] (ρ : RewardFn X) :
    0 ≤ priorSuccessBound D ρ := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure D
  have hbdd : BddAbove (Set.range fun x' : X ↦ D.real {x : X | ρ x x' = 1}) :=
    ⟨1, by rintro _ ⟨x', rfl⟩; exact measureReal_le_one_of_prob D _⟩
  exact le_trans measureReal_nonneg (le_csSup hbdd ⟨x₀, rfl⟩)

/-- Upper bound criterion for `priorSuccessBound`: if every single guess `x'` succeeds with
probability at most `c`, then `priorSuccessBound D ρ ≤ c`. -/
theorem priorSuccessBound_le (D : Measure X) [IsProbabilityMeasure D] (ρ : RewardFn X) {c : ℝ}
    (hc : ∀ x' : X, D.real {x : X | ρ x x' = 1} ≤ c) :
    priorSuccessBound D ρ ≤ c := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure D
  exact csSup_le ⟨_, ⟨x₀, rfl⟩⟩ (by rintro _ ⟨x', rfl⟩; exact hc x')

/-- For any independent guess distribution `ν`, the winning probability under `D ⊗ ν` is at most
`priorSuccessBound D ρ`. -/
theorem measureReal_pacWinSet_prod_le (D : Measure X) [IsProbabilityMeasure D]
    (ν : Measure X) [IsProbabilityMeasure ν] (ρ : RewardFn X)
    (hρ : MeasurableSet (pacWinSet ρ)) :
    (D.prod ν).real (pacWinSet ρ) ≤ priorSuccessBound D ρ := by
  have hbdd : BddAbove (Set.range fun x' : X ↦ D.real {x : X | ρ x x' = 1}) :=
    ⟨1, by rintro _ ⟨x', rfl⟩; exact measureReal_le_one_of_prob D _⟩
  have hle : (D.prod ν) (pacWinSet ρ) ≤ ENNReal.ofReal (priorSuccessBound D ρ) := by
    rw [Measure.prod_apply_symm hρ]
    calc ∫⁻ x', D ((fun x ↦ (x, x')) ⁻¹' pacWinSet ρ) ∂ν
        ≤ ∫⁻ _, ENNReal.ofReal (priorSuccessBound D ρ) ∂ν := by
          refine lintegral_mono fun x' ↦ ?_
          have hmem : D.real {x : X | ρ x x' = 1} ≤ priorSuccessBound D ρ :=
            le_csSup hbdd ⟨x', rfl⟩
          have hset : ((fun x ↦ (x, x')) ⁻¹' pacWinSet ρ) = {x : X | ρ x x' = 1} := rfl
          rw [hset, ← ofReal_measureReal (measure_ne_top D _)]
          exact ENNReal.ofReal_le_ofReal hmem
      _ = ENNReal.ofReal (priorSuccessBound D ρ) := by simp
  calc (D.prod ν).real (pacWinSet ρ)
      = ((D.prod ν) (pacWinSet ρ)).toReal := rfl
    _ ≤ (ENNReal.ofReal (priorSuccessBound D ρ)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = priorSuccessBound D ρ :=
        ENNReal.toReal_ofReal (priorSuccessBound_nonneg D ρ)

/-- Data-processing + Pinsker bound on adversary success in the PAC game (`main.tex:453-466`):
any Markov-kernel adversary `A` wins with probability at most
`priorSuccessBound D ρ + √(MI(X; M(X)) / 2)`. -/
theorem pacWinProb_le_prior_add_sqrt_mi (D : Measure X) [IsProbabilityMeasure D]
    (M : Kernel X Y) [IsMarkovKernel M] (ρ : RewardFn X)
    (hρ : MeasurableSet (pacWinSet ρ)) (A : Kernel Y X) [IsMarkovKernel A]
    (hmi : mutualInfo D M ≠ ∞) :
    pacWinProb D M ρ A ≤ priorSuccessBound D ρ + Real.sqrt ((mutualInfo D M).toReal / 2) := by
  let K : Kernel (X × Y) (X × X) := Kernel.id ∥ₖ A
  have hK_joint : K ∘ₘ (D ⊗ₘ M) = pacGameLaw D M A :=
    Measure.parallelComp_comp_compProd
  have hK_prod : K ∘ₘ (D.prod (M ∘ₘ D)) = D.prod (A ∘ₘ (M ∘ₘ D)) := by
    rw [Measure.parallelComp_comp_prod]
    simp
  have hdpi : klDiv (pacGameLaw D M A) (D.prod (A ∘ₘ (M ∘ₘ D))) ≤ mutualInfo D M := by
    rw [← hK_joint, ← hK_prod]
    exact klDiv_comp_right_le (D ⊗ₘ M) (D.prod (M ∘ₘ D)) K
  have hpinsker :
      ENNReal.ofReal
        (2 * (pacWinProb D M ρ A - (D.prod (A ∘ₘ (M ∘ₘ D))).real (pacWinSet ρ)) ^ 2) ≤
      mutualInfo D M :=
    le_trans (TauCeti.two_mul_sq_measureReal_sub_le_klDiv hρ) hdpi
  have hsq : 2 * (pacWinProb D M ρ A - (D.prod (A ∘ₘ (M ∘ₘ D))).real (pacWinSet ρ)) ^ 2 ≤
      (mutualInfo D M).toReal := by
    have htr := ENNReal.toReal_mono hmi hpinsker
    rwa [ENNReal.toReal_ofReal (by positivity)] at htr
  have hdiff_sq :
      (pacWinProb D M ρ A - (D.prod (A ∘ₘ (M ∘ₘ D))).real (pacWinSet ρ)) ^ 2 ≤
        (mutualInfo D M).toReal / 2 := by linarith
  have hdiff : pacWinProb D M ρ A - (D.prod (A ∘ₘ (M ∘ₘ D))).real (pacWinSet ρ) ≤
      Real.sqrt ((mutualInfo D M).toReal / 2) :=
    le_trans (le_abs_self _) (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hdiff_sq)
  have hprod := measureReal_pacWinSet_prod_le D (A ∘ₘ (M ∘ₘ D)) ρ hρ
  linarith

/-- Sufficient mutual-information condition for `(δ, ρ, D)`-PAC privacy (`main.tex:466`):
if `MI(X; M(X)) ≤ β` and `priorSuccessBound D ρ + √(β / 2) ≤ 1 - δ`, then `M` is
`(δ, ρ, D)`-PAC private. -/
theorem isPACPrivate_of_mutualInfo_le (D : Measure X) [IsProbabilityMeasure D]
    (M : Kernel X Y) [IsMarkovKernel M] (ρ : RewardFn X)
    (hρ : MeasurableSet (pacWinSet ρ)) {β δ : ℝ} (hβ : 0 ≤ β) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hmi : mutualInfo D M ≤ ENNReal.ofReal β)
    (hgap : priorSuccessBound D ρ + Real.sqrt (β / 2) ≤ 1 - δ) :
    IsPACPrivate D M ρ δ := by
  refine ⟨hδ₀, hδ₁, fun A _ ↦ ?_⟩
  have hne : mutualInfo D M ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmi
  have htr : (mutualInfo D M).toReal ≤ β := by
    calc (mutualInfo D M).toReal
        ≤ (ENNReal.ofReal β).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmi
      _ = β := ENNReal.toReal_ofReal hβ
  have hsqrt : Real.sqrt ((mutualInfo D M).toReal / 2) ≤ Real.sqrt (β / 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hwin := pacWinProb_le_prior_add_sqrt_mi D M ρ hρ A hne
  linarith

private theorem prod_withDensity_snd (D : Measure X)
    (Q : Measure Y) [IsFiniteMeasure Q] {g : Y → ℝ≥0∞} (hg : Measurable g) :
    (D.prod Q).withDensity (fun p : X × Y ↦ g p.2) = D.prod (Q.withDensity g) := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.prod_apply hs, ← lintegral_indicator hs,
    lintegral_prod (f := s.indicator (fun p : X × Y ↦ g p.2))
      ((hg.comp measurable_snd).indicator hs).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [withDensity_apply _ (hs.preimage measurable_prodMk_left),
    ← lintegral_indicator (hs.preimage measurable_prodMk_left)]
  refine lintegral_congr fun y ↦ ?_
  by_cases hxy : (x, y) ∈ s <;> simp [hxy]

/-- Variational upper bound (golden formula) for mutual information: for any auxiliary
probability measure `Q` on `Y`, `MI(X; M(X)) ≤ D_KL(D ⊗ₘ M ‖ D ⊗ Q)`. -/
theorem mutualInfo_le_klDiv_prod (D : Measure X) [IsProbabilityMeasure D]
    (M : Kernel X Y) [IsMarkovKernel M] (Q : Measure Y) [IsProbabilityMeasure Q] :
    mutualInfo D M ≤ klDiv (D ⊗ₘ M) (D.prod Q) := by
  by_cases htop : klDiv (D ⊗ₘ M) (D.prod Q) = ∞
  · rw [htop]
    exact le_top
  let γ : Measure (X × Y) := D ⊗ₘ M
  let PY : Measure Y := M ∘ₘ D
  let prodLaw : Measure (X × Y) := D.prod PY
  let R : Measure (X × Y) := D.prod Q
  have hγR : γ ≪ R := (klDiv_ne_top_iff.mp htop).1
  have hγ_snd : γ.map Prod.snd = PY := Measure.snd_compProd D M
  have hprod_snd : prodLaw.map Prod.snd = PY := by simp [prodLaw]
  have hR_snd : R.map Prod.snd = Q := by simp [R]
  have hPYQ_kl : klDiv PY Q ≤ klDiv γ R := by
    rw [← hγ_snd, ← hR_snd]
    exact klDiv_map_le γ R measurable_snd
  have hPYQ_ne : klDiv PY Q ≠ ∞ := ne_top_of_le_ne_top htop hPYQ_kl
  obtain ⟨hPYQ, hPYQ_int⟩ := klDiv_ne_top_iff.mp hPYQ_ne
  have hprodR : prodLaw ≪ R := Measure.AbsolutelyContinuous.rfl.prod hPYQ
  -- Identify `llr prodLaw R` as `llr PY Q ∘ Prod.snd` almost everywhere under `R`.
  have hprod_eq : R.withDensity (fun p : X × Y ↦ PY.rnDeriv Q p.2) = prodLaw := by
    rw [prod_withDensity_snd D Q (Measure.measurable_rnDeriv PY Q),
      Measure.withDensity_rnDeriv_eq PY Q hPYQ]
  have hrn_eq : prodLaw.rnDeriv R =ᵐ[R] fun p : X × Y ↦ PY.rnDeriv Q p.2 := by
    rw [← hprod_eq]
    exact Measure.rnDeriv_withDensity R ((Measure.measurable_rnDeriv PY Q).comp measurable_snd)
  have hllr_R : llr prodLaw R =ᵐ[R] fun p : X × Y ↦ llr PY Q p.2 := by
    filter_upwards [hrn_eq] with p hp
    simp [llr_def, hp]
  have hllr_γ : llr prodLaw R =ᵐ[γ] fun p : X × Y ↦ llr PY Q p.2 := hγR.ae_eq hllr_R
  have hllr_prod : llr prodLaw R =ᵐ[prodLaw] fun p : X × Y ↦ llr PY Q p.2 :=
    hprodR.ae_eq hllr_R
  have h_int_γ : Integrable (llr prodLaw R) γ := by
    rw [integrable_congr hllr_γ]
    exact (integrable_map_measure (measurable_llr PY Q).aestronglyMeasurable
      measurable_snd.aemeasurable).mp (by rwa [hγ_snd])
  have h_int_prod : Integrable (llr prodLaw R) prodLaw := by
    rw [integrable_congr hllr_prod]
    exact (integrable_map_measure (measurable_llr PY Q).aestronglyMeasurable
      measurable_snd.aemeasurable).mp (by rwa [hprod_snd])
  have h_eq_int : ∫ p, llr prodLaw R p ∂γ = ∫ p, llr prodLaw R p ∂prodLaw := by
    rw [integral_congr_ae hllr_γ, integral_congr_ae hllr_prod,
      ← integral_map measurable_snd.aemeasurable (measurable_llr PY Q).aestronglyMeasurable,
      ← integral_map measurable_snd.aemeasurable (measurable_llr PY Q).aestronglyMeasurable,
      hγ_snd, hprod_snd]
  -- Show `γ ≪ prodLaw`.
  have hγprod : γ ≪ prodLaw := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hprods ↦ ?_
    let A : Set Y := {y : Y | PY.rnDeriv Q y = 0}
    have hA_meas : MeasurableSet A :=
      (Measure.measurable_rnDeriv PY Q) (measurableSet_singleton 0)
    have hPYA : PY A = 0 := by
      rw [← Measure.withDensity_rnDeriv_eq PY Q hPYQ, withDensity_apply _ hA_meas]
      have hzero : ∫⁻ y in A, PY.rnDeriv Q y ∂Q = ∫⁻ _ in A, (0 : ℝ≥0∞) ∂Q :=
        setLIntegral_congr_fun hA_meas (fun y hy ↦ hy)
      rw [hzero, lintegral_zero]
    have hγA : γ ((Set.univ : Set X) ×ˢ A) = 0 := by
      have : (Set.univ : Set X) ×ˢ A = Prod.snd ⁻¹' A := by ext ⟨x, y⟩; simp
      rw [this, ← Measure.map_apply measurable_snd hA_meas, hγ_snd, hPYA]
    have hprods' : ∫⁻ y, PY.rnDeriv Q y * D ((fun x ↦ (x, y)) ⁻¹' s) ∂Q = 0 := by
      rw [Measure.prod_apply_symm hs, ← Measure.withDensity_rnDeriv_eq PY Q hPYQ,
        lintegral_withDensity_eq_lintegral_mul₀ (Measure.measurable_rnDeriv PY Q).aemeasurable
          (measurable_measure_prodMk_right hs).aemeasurable] at hprods
      exact hprods
    have hae : ∀ᵐ y ∂Q, PY.rnDeriv Q y * D ((fun x ↦ (x, y)) ⁻¹' s) = 0 :=
      (lintegral_eq_zero_iff' ((Measure.measurable_rnDeriv PY Q).aemeasurable.mul
        (measurable_measure_prodMk_right hs).aemeasurable)).mp hprods'
    have hRdiff : R (s \ ((Set.univ : Set X) ×ˢ A)) = 0 := by
      rw [Measure.prod_apply_symm (hs.diff (MeasurableSet.univ.prod hA_meas))]
      refine (lintegral_eq_zero_iff'
        (measurable_measure_prodMk_right
          (hs.diff (MeasurableSet.univ.prod hA_meas))).aemeasurable).mpr ?_
      filter_upwards [hae] with y hy
      by_cases hyA : y ∈ A
      · have hemp : ((fun x ↦ (x, y)) ⁻¹' (s \ ((Set.univ : Set X) ×ˢ A))) = ∅ := by
          ext x
          simp [hyA]
        rw [hemp, measure_empty]
        rfl
      · have hpos : PY.rnDeriv Q y ≠ 0 := hyA
        have hD0 : D ((fun x ↦ (x, y)) ⁻¹' s) = 0 := (mul_eq_zero.mp hy).resolve_left hpos
        exact measure_mono_null (fun x hx ↦ hx.1) hD0
    have hγdiff : γ (s \ ((Set.univ : Set X) ×ˢ A)) = 0 := hγR hRdiff
    have hsub : s ⊆ (s \ ((Set.univ : Set X) ×ˢ A)) ∪ ((Set.univ : Set X) ×ˢ A) := by
      intro p hp
      by_cases hpA : p ∈ (Set.univ : Set X) ×ˢ A
      · exact Or.inr hpA
      · exact Or.inl ⟨hp, hpA⟩
    exact le_antisymm
      (le_trans (measure_mono hsub)
        (le_trans (measure_union_le _ _) (by rw [hγdiff, hγA, add_zero])))
      bot_le
  have hpyth := TauCeti.klDiv_eq_klDiv_add_klDiv hγprod hprodR h_int_γ h_int_prod h_eq_int
  change klDiv γ prodLaw ≤ klDiv γ R
  rw [hpyth]
  exact le_self_add

/-- Kernel-averaged variational upper bound on mutual information:
`MI(X; M(X)) ≤ ∫⁻ x, D_KL(M(x) ‖ Q) ∂D`. -/
theorem mutualInfo_le_lintegral_klDiv (D : Measure X) [IsProbabilityMeasure D]
    (M : Kernel X Y) [IsMarkovKernel M] (Q : Measure Y) [IsProbabilityMeasure Q]
    [MeasurableSpace.CountableOrCountablyGenerated X Y] :
    mutualInfo D M ≤ ∫⁻ x, klDiv (M x) Q ∂D := by
  calc mutualInfo D M
      ≤ klDiv (D ⊗ₘ M) (D.prod Q) := mutualInfo_le_klDiv_prod D M Q
    _ = klDiv (D ⊗ₘ M) (D ⊗ₘ Kernel.const X Q) := by rw [Measure.compProd_const]
    _ = ∫⁻ x, klDiv (M x) Q ∂D := TauCeti.klDiv_compProd_right

end PACGame

section GaussianMI

/-- Exact Kullback-Leibler divergence between two multivariate Gaussians with the same
positive-definite covariance matrix `S`:
`D_KL(N(m₁, S) ‖ N(m₂, S)) = ⟪m₁ - m₂, S⁻¹ (m₁ - m₂)⟫ / 2`. -/
theorem klDiv_multivariateGaussian_same_cov {d : ℕ}
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    klDiv (multivariateGaussian m₁ S) (multivariateGaussian m₂ S) =
      ENNReal.ofReal (⟪m₁ - m₂, S⁻¹.toEuclideanLin (m₁ - m₂)⟫ / 2) := by
  let μ₁ := multivariateGaussian m₁ S
  let μ₂ := multivariateGaussian m₂ S
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    ⟪x - m₁, S⁻¹.toEuclideanLin (m₁ - m₂)⟫ +
      ⟪m₁ - m₂, S⁻¹.toEuclideanLin (m₁ - m₂)⟫ / 2
  have hSinv_symm : S⁻¹.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.inv.isHermitian
  have hinner_symm : ∀ u v : EuclideanSpace ℝ (Fin d),
      ⟪v, S⁻¹.toEuclideanLin u⟫ = ⟪u, S⁻¹.toEuclideanLin v⟫ := fun u v ↦ by
    rw [← hSinv_symm v u, real_inner_comm]
  have hpdf_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      TauCeti.Probability.multivariateGaussianPDF m₁ S x =
        TauCeti.Probability.multivariateGaussianPDF m₂ S x *
          ENNReal.ofReal (Real.exp (g x)) := by
    intro x
    rw [TauCeti.Probability.multivariateGaussianPDF_def,
      TauCeti.Probability.multivariateGaussianPDF_def]
    dsimp only
    rw [← ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m₂ S x)]
    congr 1
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    rw [mul_assoc ((2 * π) ^ _ * S.det ^ _) (Real.exp _) (Real.exp _), ← Real.exp_add]
    congr 1
    apply congrArg Real.exp
    have hsplit : x - m₂ = (x - m₁) + (m₁ - m₂) := by abel
    rw [hsplit, map_add, inner_add_left, inner_add_right, inner_add_right,
      hinner_symm (x - m₁) (m₁ - m₂)]
    dsimp only [g]
    ring
  have hg_meas : Measurable g := by
    have hlin : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ⟪x - m₁, S⁻¹.toEuclideanLin (m₁ - m₂)⟫) :=
      ((continuous_id.sub continuous_const).inner continuous_const).measurable
    exact hlin.add measurable_const
  have hge_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (Real.exp (g x))) :=
    (Real.continuous_exp.measurable.comp hg_meas).ennreal_ofReal
  have hμ₁_eq : μ₁ = μ₂.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (g x))) := by
    dsimp only [μ₁, μ₂]
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m₁,
      TauCeti.Probability.multivariateGaussian_eq_withDensity hS m₂,
      ← withDensity_mul volume
        (TauCeti.Probability.measurable_multivariateGaussianPDF m₂ S) hge_meas]
    congr 1
    funext x
    exact hpdf_eq x
  have hac : μ₁ ≪ μ₂ := by
    rw [hμ₁_eq]
    exact withDensity_absolutelyContinuous _ _
  have hllr_μ₂ : llr μ₁ μ₂ =ᵐ[μ₂] g := by
    rw [hμ₁_eq]
    exact TauCeti.llr_withDensity_exp hg_meas.aemeasurable
  have hllr_μ₁ : llr μ₁ μ₂ =ᵐ[μ₁] g := hac.ae_eq hllr_μ₂
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (S⁻¹.toEuclideanLin (m₁ - m₂))
  have hg_eq : g = fun x ↦ L x + (-L m₁ + ⟪m₁ - m₂, S⁻¹.toEuclideanLin (m₁ - m₂)⟫ / 2) := by
    funext x
    simp only [g, L, InnerProductSpace.toDual_apply_apply, real_inner_comm (S⁻¹.toEuclideanLin _),
      inner_sub_right]
    ring
  have hL_int : Integrable L μ₁ :=
    L.integrable_comp (IsGaussian.integrable_id (μ := μ₁))
  have hg_int : Integrable g μ₁ := by
    rw [hg_eq]
    exact hL_int.add (integrable_const _)
  have hllr_int : Integrable (llr μ₁ μ₂) μ₁ := (integrable_congr hllr_μ₁).mpr hg_int
  rw [klDiv_of_ac_of_integrable hac hllr_int, probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_congr_ae hllr_μ₁, hg_eq, integral_add hL_int (integrable_const _), integral_const,
    probReal_univ, one_smul, L.integral_comp_id_comm (IsGaussian.integrable_id (μ := μ₁)),
    integral_id_multivariateGaussian]
  ring_nf

/-- Markov kernel of an additive Gaussian mechanism `x ↦ N(f x, S)` (`main.tex:465-466, 514-515`).
-/
noncomputable def gaussianAdditiveKernel {X : Type*} [MeasurableSpace X] {d : ℕ}
    (f : X → EuclideanSpace ℝ (Fin d)) (hf : Measurable f)
    (S : Matrix (Fin d) (Fin d) ℝ) : Kernel X (EuclideanSpace ℝ (Fin d)) where
  toFun x := multivariateGaussian (f x) S
  measurable' :=
    ProbabilityTheory.measurable_multivariateGaussian.comp (hf.prodMk measurable_const)

/-- Applying `gaussianAdditiveKernel f hf S` to `x` yields `multivariateGaussian (f x) S`. -/
@[simp]
theorem gaussianAdditiveKernel_apply {X : Type*} [MeasurableSpace X] {d : ℕ}
    (f : X → EuclideanSpace ℝ (Fin d)) (hf : Measurable f)
    (S : Matrix (Fin d) (Fin d) ℝ) (x : X) :
    gaussianAdditiveKernel f hf S x = multivariateGaussian (f x) S := by
  rw [gaussianAdditiveKernel]
  rfl

instance isMarkovKernel_gaussianAdditiveKernel {X : Type*} [MeasurableSpace X] {d : ℕ}
    (f : X → EuclideanSpace ℝ (Fin d)) (hf : Measurable f)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    IsMarkovKernel (gaussianAdditiveKernel f hf S) where
  isProbabilityMeasure x := by
    rw [gaussianAdditiveKernel_apply]
    infer_instance

/-- Upper bound on the mutual information of an additive Gaussian mechanism `M(X) + B` with
positive-definite covariance `S` relative to any center `μ`:
`MI(X; f(X) + B) ≤ (1 / 2) * E[⟪f(X) - μ, S⁻¹ (f(X) - μ)⟫]`. -/
theorem mutualInfo_gaussianAdditiveKernel_le {X : Type*} [MeasurableSpace X] {d : ℕ}
    (D : Measure X) [IsProbabilityMeasure D]
    (f : X → EuclideanSpace ℝ (Fin d)) (hf : Measurable f)
    (hmem : MemLp f 2 D) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (μ : EuclideanSpace ℝ (Fin d)) :
    mutualInfo D (gaussianAdditiveKernel f hf S) ≤
      ENNReal.ofReal ((∫ x, ⟪f x - μ, S⁻¹.toEuclideanLin (f x - μ)⟫ ∂D) / 2) := by
  have hstep := mutualInfo_le_lintegral_klDiv D (gaussianAdditiveKernel f hf S)
    (multivariateGaussian μ S)
  have hpos_lin : S⁻¹.toEuclideanLin.IsPositive :=
    Matrix.isPositive_toEuclideanLin_iff.mpr hS.inv.posSemidef
  have hnonneg : ∀ x : X, 0 ≤ ⟪f x - μ, S⁻¹.toEuclideanLin (f x - μ)⟫ / 2 := by
    intro x
    have hq : 0 ≤ ⟪f x - μ, S⁻¹.toEuclideanLin (f x - μ)⟫ := by
      rw [real_inner_comm]
      exact hpos_lin.inner_nonneg_left (f x - μ)
    linarith
  have hquad_int : Integrable (fun x ↦ ⟪f x - μ, S⁻¹.toEuclideanLin (f x - μ)⟫ / 2) D := by
    have hsub : MemLp (fun x ↦ f x - μ) 2 D := hmem.sub (memLp_const μ)
    have h1 := hsub.integrable_inner_toEuclideanLin S⁻¹
    have hcomm : (fun x ↦ ⟪f x - μ, S⁻¹.toEuclideanLin (f x - μ)⟫ / 2) =
        fun x ↦ ⟪S⁻¹.toEuclideanLin (f x - μ), f x - μ⟫ / 2 := by
      funext x
      rw [real_inner_comm]
    rw [hcomm]
    exact h1.div_const 2
  calc mutualInfo D (gaussianAdditiveKernel f hf S)
      ≤ ∫⁻ x, klDiv (multivariateGaussian (f x) S) (multivariateGaussian μ S) ∂D := by
        simpa only [gaussianAdditiveKernel_apply] using hstep
    _ = ∫⁻ x, ENNReal.ofReal (⟪f x - μ, S⁻¹.toEuclideanLin (f x - μ)⟫ / 2) ∂D := by
        refine lintegral_congr fun x ↦ klDiv_multivariateGaussian_same_cov (f x) μ hS
    _ = ENNReal.ofReal (∫ x, ⟪f x - μ, S⁻¹.toEuclideanLin (f x - μ)⟫ / 2 ∂D) :=
        (ofReal_integral_eq_lintegral_ofReal hquad_int (ae_of_all _ hnonneg)).symm
    _ = ENNReal.ofReal ((∫ x, ⟪f x - μ, S⁻¹.toEuclideanLin (f x - μ)⟫ ∂D) / 2) := by
        rw [integral_div]

end GaussianMI

section Algorithm3

/-- Empirical mean of `m` real samples (`main.tex:670`). -/
noncomputable def sampleMean {m : ℕ} (s : Fin m → ℝ) : ℝ :=
  (∑ j : Fin m, s j) / (m : ℝ)

/-- Empirical variance of `m` real samples (`main.tex:670`). -/
noncomputable def sampleVariance {m : ℕ} (s : Fin m → ℝ) : ℝ :=
  (∑ j : Fin m, (s j - sampleMean s) ^ 2) / (m : ℝ)

/-- Sample variance is always nonnegative. -/
theorem sampleVariance_nonneg {m : ℕ} (s : Fin m → ℝ) : 0 ≤ sampleVariance s := by
  unfold sampleVariance
  positivity

/-- Coordinate projection `S_i = {(A y_1)_i, ..., (A y_m)_i}` from Algorithm 3 (`main.tex:669`).
-/
noncomputable def projectedSamples {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (y : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin d) : Fin m → ℝ :=
  fun j ↦ (A.toEuclideanLin (y j)) i

/-- Algorithm 3 (`main.tex:673`) diagonal noise variance allocation:
`S[i] = √(σ_i) * (∑_{k=1}^d √(σ_k)) / (2 * β)`. -/
noncomputable def anisotropicDiag {d : ℕ} (σ : Fin d → ℝ) (β : ℝ) (i : Fin d) : ℝ :=
  Real.sqrt (σ i) * (∑ k : Fin d, Real.sqrt (σ k)) / (2 * β)

/-- Algorithm 3 (`main.tex:674`) diagonal covariance matrix `S` with `i`-th diagonal entry
`anisotropicDiag σ β i`. -/
noncomputable def anisotropicCovariance {d : ℕ} (σ : Fin d → ℝ) (β : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (anisotropicDiag σ β)

/-- Full Algorithm 3 (`algo:fh`, `main.tex:652-688`) covariance computation from mechanism samples
`y_1, ..., y_m`, basis matrix `A`, and mutual-information budget `β`. -/
noncomputable def algoFhCovariance {d m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  anisotropicCovariance (fun i ↦ sampleVariance (projectedSamples A y i)) β

/-- Every diagonal entry of `anisotropicDiag σ β` is nonnegative when `β > 0`. -/
theorem anisotropicDiag_nonneg {d : ℕ} (σ : Fin d → ℝ) {β : ℝ} (hβ : 0 < β) (i : Fin d) :
    0 ≤ anisotropicDiag σ β i := by
  unfold anisotropicDiag
  have hsum : 0 ≤ ∑ k : Fin d, Real.sqrt (σ k) :=
    Finset.sum_nonneg fun k _ ↦ Real.sqrt_nonneg _
  positivity

/-- Every diagonal entry of `anisotropicDiag σ β` is strictly positive when `σ i > 0` and `β > 0`.
-/
theorem anisotropicDiag_pos {d : ℕ} {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) {β : ℝ}
    (hβ : 0 < β) (i : Fin d) : 0 < anisotropicDiag σ β i := by
  unfold anisotropicDiag
  have hsq : 0 < Real.sqrt (σ i) := Real.sqrt_pos.mpr (hσ i)
  have hsum : 0 < ∑ k : Fin d, Real.sqrt (σ k) :=
    Finset.sum_pos' (fun k _ ↦ Real.sqrt_nonneg _) ⟨i, Finset.mem_univ i, hsq⟩
  positivity

/-- `anisotropicCovariance σ β` is positive semidefinite whenever `β > 0`. -/
theorem anisotropicCovariance_posSemidef {d : ℕ} (σ : Fin d → ℝ) {β : ℝ} (hβ : 0 < β) :
    (anisotropicCovariance σ β).PosSemidef :=
  Matrix.PosSemidef.diagonal (anisotropicDiag_nonneg σ hβ)

/-- `anisotropicCovariance σ β` is symmetric positive definite whenever all `σ i > 0` and `β > 0`.
-/
theorem anisotropicCovariance_posDef {d : ℕ} {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) {β : ℝ}
    (hβ : 0 < β) : (anisotropicCovariance σ β).PosDef :=
  Matrix.PosDef.diagonal (anisotropicDiag_pos hσ hβ)

/-- Trace of the Algorithm 3 diagonal covariance matrix (`main.tex:673-674`):
`Trace(S) = (∑ k, √(σ k))² / (2 * β)`. -/
theorem anisotropicCovariance_trace {d : ℕ} (σ : Fin d → ℝ) (β : ℝ) :
    Matrix.trace (anisotropicCovariance σ β) =
      (∑ k : Fin d, Real.sqrt (σ k)) ^ 2 / (2 * β) := by
  simp only [anisotropicCovariance, Matrix.trace_diagonal, anisotropicDiag, ← Finset.sum_div,
    ← Finset.sum_mul, sq]

/-- Exact MI-budget saturation of Algorithm 3 (`main.tex:673`): for `d > 0`, `σ i > 0`, and
`β > 0`, `(1 / 2) * ∑ i, σ i / S[i] = β`. -/
theorem anisotropicDiag_budget_eq {d : ℕ} [NeZero d] {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i)
    {β : ℝ} (hβ : 0 < β) :
    (∑ i : Fin d, σ i / anisotropicDiag σ β i) / 2 = β := by
  have hsum_pos : 0 < ∑ k : Fin d, Real.sqrt (σ k) :=
    Finset.sum_pos (fun k _ ↦ Real.sqrt_pos.mpr (hσ k)) Finset.univ_nonempty
  have hterm : ∀ i : Fin d,
      σ i / anisotropicDiag σ β i =
        2 * β * Real.sqrt (σ i) / (∑ k : Fin d, Real.sqrt (σ k)) := by
    intro i
    have hsq : Real.sqrt (σ i) ≠ 0 := (Real.sqrt_pos.mpr (hσ i)).ne'
    have hsum_ne : (∑ k : Fin d, Real.sqrt (σ k)) ≠ 0 := hsum_pos.ne'
    calc σ i / anisotropicDiag σ β i
        = (Real.sqrt (σ i) * Real.sqrt (σ i)) /
            (Real.sqrt (σ i) * (∑ k : Fin d, Real.sqrt (σ k)) / (2 * β)) := by
          rw [Real.mul_self_sqrt (hσ i).le, anisotropicDiag]
      _ = 2 * β * Real.sqrt (σ i) / (∑ k : Fin d, Real.sqrt (σ k)) := by
          field_simp [hsq, hsum_ne, hβ.ne']
  simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum]
  field_simp [hsum_pos.ne']

/-- Cauchy-Schwarz optimality of Algorithm 3 (`main.tex:673`): among all positive diagonal noise
variances `e` satisfying `(1 / 2) * ∑ i, σ i / e i ≤ β`, `anisotropicDiag σ β` minimizes total
noise variance `∑ i, e i`. -/
theorem anisotropicDiag_trace_optimal {d : ℕ} {σ e : Fin d → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (he : ∀ i, 0 < e i) {β : ℝ} (hβ : 0 < β)
    (hbudget : (∑ i : Fin d, σ i / e i) / 2 ≤ β) :
    ∑ i : Fin d, anisotropicDiag σ β i ≤ ∑ i : Fin d, e i := by
  have hcs : (∑ i : Fin d, Real.sqrt (σ i)) ^ 2 ≤
      (∑ i : Fin d, σ i / e i) * (∑ i : Fin d, e i) := by
    have hrew : ∀ i : Fin d,
        Real.sqrt (σ i) = Real.sqrt (σ i / e i) * Real.sqrt (e i) := by
      intro i
      rw [← Real.sqrt_mul (div_nonneg (hσ i) (he i).le), div_mul_cancel₀ _ (he i).ne']
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun i ↦ Real.sqrt (σ i / e i)) (fun i ↦ Real.sqrt (e i))
    have hlhs : ∑ i : Fin d, Real.sqrt (σ i / e i) * Real.sqrt (e i) =
        ∑ i : Fin d, Real.sqrt (σ i) := Finset.sum_congr rfl fun i _ ↦ (hrew i).symm
    have hr1 : ∑ i : Fin d, Real.sqrt (σ i / e i) ^ 2 = ∑ i : Fin d, σ i / e i :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (div_nonneg (hσ i) (he i).le)
    have hr2 : ∑ i : Fin d, Real.sqrt (e i) ^ 2 = ∑ i : Fin d, e i :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (he i).le
    rw [hlhs, hr1, hr2] at h
    exact h
  have hsum_e_nonneg : 0 ≤ ∑ i : Fin d, e i := Finset.sum_nonneg fun i _ ↦ (he i).le
  have h2β : ∑ i : Fin d, σ i / e i ≤ 2 * β := by linarith
  have hmul : (∑ i : Fin d, Real.sqrt (σ i)) ^ 2 ≤ (2 * β) * (∑ i : Fin d, e i) :=
    le_trans hcs (mul_le_mul_of_nonneg_right h2β hsum_e_nonneg)
  have htrace : ∑ i : Fin d, anisotropicDiag σ β i =
      (∑ k : Fin d, Real.sqrt (σ k)) ^ 2 / (2 * β) := by
    simpa [anisotropicCovariance, Matrix.trace_diagonal] using anisotropicCovariance_trace σ β
  rw [htrace, div_le_iff₀ (by positivity)]
  linarith

/-- **Algorithm 3 Mutual-Information Guarantee (`main.tex:514-515, 652-688`)**:
Given an orthogonal PCA basis `A` (`A * Aᵀ = 1`), a square-integrable mechanism `f` with positive
directional variances `σ i = Var[(A f(X))_i; D]`, and privacy budget `β > 0`, adding Gaussian noise
with covariance `Srot = Aᵀ * anisotropicCovariance σ β * A` satisfies
`MI(X; f(X) + B) ≤ β`. -/
theorem algoFh_mutualInfo_le_beta {X : Type*} [MeasurableSpace X] {d : ℕ} [NeZero d]
    (D : Measure X) [IsProbabilityMeasure D]
    (f : X → EuclideanSpace ℝ (Fin d)) (hf : Measurable f) (hmem : MemLp f 2 D)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A * Aᵀ = 1) {β : ℝ} (hβ : 0 < β)
    (hσ_pos : ∀ i : Fin d, 0 < Var[fun x ↦ (A.toEuclideanLin (f x)) i; D]) :
    let σ : Fin d → ℝ := fun i ↦ Var[fun x ↦ (A.toEuclideanLin (f x)) i; D]
    let Srot : Matrix (Fin d) (Fin d) ℝ := Aᵀ * anisotropicCovariance σ β * A
    Srot.PosDef ∧ mutualInfo D (gaussianAdditiveKernel f hf Srot) ≤ ENNReal.ofReal β := by
  intro σ Srot
  have hA_det : IsUnit A.det := by
    have hdet := congrArg Matrix.det hA
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
    exact isUnit_iff_ne_zero.mpr (fun h0 ↦ by rw [h0, zero_mul] at hdet; exact zero_ne_one hdet)
  have hA_inv : A⁻¹ = Aᵀ := by
    calc A⁻¹ = A⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = A⁻¹ * (A * Aᵀ) := by rw [hA]
      _ = (A⁻¹ * A) * Aᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = Aᵀ := by rw [Matrix.nonsing_inv_mul A hA_det, Matrix.one_mul]
  have hAtA : Aᵀ * A = 1 := by
    rw [← hA_inv]
    exact Matrix.nonsing_inv_mul A hA_det
  have hSdiag_pd : (anisotropicCovariance σ β).PosDef :=
    anisotropicCovariance_posDef hσ_pos hβ
  have hSrot_pd : Srot.PosDef := by
    have hinj : Function.Injective Aᵀ.vecMul := by
      have hAt_unit : IsUnit Aᵀ := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
        exact hA_det
      exact Matrix.vecMul_injective_of_isUnit hAt_unit
    simpa only [Srot, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      using hSdiag_pd.mul_mul_conjTranspose_same hinj
  refine ⟨hSrot_pd, ?_⟩
  let μ : EuclideanSpace ℝ (Fin d) := ∫ x, f x ∂D
  have hbound := mutualInfo_gaussianAdditiveKernel_le D f hf hmem hSrot_pd μ
  have hdiag_inv : (anisotropicCovariance σ β)⁻¹ =
      Matrix.diagonal (fun i ↦ (anisotropicDiag σ β i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [anisotropicCovariance, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq]
      exact mul_inv_cancel₀ (anisotropicDiag_pos hσ_pos hβ i).ne'
    · simp [anisotropicCovariance, hij]
  have hrot_inv : Srot⁻¹ = Aᵀ * (anisotropicCovariance σ β)⁻¹ * A := by
    refine Matrix.inv_eq_right_inv ?_
    calc Srot * (Aᵀ * (anisotropicCovariance σ β)⁻¹ * A)
        = Aᵀ * anisotropicCovariance σ β * (A * Aᵀ) *
            (anisotropicCovariance σ β)⁻¹ * A := by simp only [Srot, Matrix.mul_assoc]
      _ = Aᵀ * (anisotropicCovariance σ β * (anisotropicCovariance σ β)⁻¹) * A := by
          rw [hA, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Aᵀ * A := by
          rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSdiag_pd.det_pos.ne'),
            Matrix.mul_one]
      _ = 1 := hAtA
  let g : X → EuclideanSpace ℝ (Fin d) := fun x ↦ A.toEuclideanLin (f x)
  have hquad_eq : ∀ x : X,
      ⟪f x - μ, Srot⁻¹.toEuclideanLin (f x - μ)⟫ =
        ∑ i : Fin d, ((g x i - (A.toEuclideanLin μ) i) ^ 2) / anisotropicDiag σ β i := by
    intro x
    have hinner := Matrix.inner_toEuclideanLin_toEuclideanLin A
      (anisotropicCovariance σ β)⁻¹ (f x - μ)
    have hconj : Aᴴ = Aᵀ := Matrix.conjTranspose_eq_transpose_of_trivial A
    rw [hconj, ← hrot_inv] at hinner
    rw [← hinner, map_sub, hdiag_inv]
    have hdiag_eval := Matrix.re_inner_toEuclideanLin_diagonal_apply_self
      (fun i ↦ (anisotropicDiag σ β i)⁻¹) (g x - A.toEuclideanLin μ)
    rw [real_inner_comm]
    simp only [RCLike.re_to_real, Real.norm_eq_abs, sq_abs, PiLp.sub_apply,
      RCLike.ofReal_real_eq_id, id_eq] at hdiag_eval
    simpa only [g, div_eq_mul_inv] using hdiag_eval
  have hf_int : Integrable f D := hmem.integrable one_le_two
  have hg_mem : MemLp g 2 D := hmem.continuousLinearMap_comp A.toEuclideanLin.toContinuousLinearMap
  have hg_coord_mem : ∀ i : Fin d, MemLp (fun x ↦ g x i) 2 D := fun i ↦
    hg_mem.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hmean_coord : ∀ i : Fin d, ∫ x, g x i ∂D = (A.toEuclideanLin μ) i := by
    intro i
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      (EuclideanSpace.proj i).comp A.toEuclideanLin.toContinuousLinearMap
    simpa [L, g, μ] using L.integral_comp_comm hf_int
  have hvar_coord : ∀ i : Fin d,
      ∫ x, (g x i - (A.toEuclideanLin μ) i) ^ 2 ∂D = σ i := by
    intro i
    rw [← hmean_coord i, ← variance_eq_integral (hg_coord_mem i).aemeasurable]
  have hint_term : ∀ i : Fin d,
      Integrable (fun x ↦ (g x i - (A.toEuclideanLin μ) i) ^ 2 / anisotropicDiag σ β i) D := by
    intro i
    have hsub : MemLp (fun x ↦ g x i - (A.toEuclideanLin μ) i) 2 D :=
      (hg_coord_mem i).sub (memLp_const _)
    exact (hsub.integrable_sq).div_const _
  have htotal_int :
      (∫ x, ⟪f x - μ, Srot⁻¹.toEuclideanLin (f x - μ)⟫ ∂D) / 2 = β := by
    simp_rw [hquad_eq]
    rw [integral_finsetSum _ (fun i _ ↦ hint_term i)]
    simp_rw [integral_div, hvar_coord]
    exact anisotropicDiag_budget_eq hσ_pos hβ
  rwa [htotal_int] at hbound

/-- Expected squared Euclidean norm of a centered multivariate Gaussian vector equals the trace
of its covariance matrix: `E[‖B‖₂²] = Trace(S)`. -/
theorem integral_norm_sq_multivariateGaussian_zero {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) :
    ∫ b, ‖b‖ ^ 2 ∂(multivariateGaussian 0 S) = Matrix.trace S := by
  have hnorm_sq : ∀ b : EuclideanSpace ℝ (Fin d), ‖b‖ ^ 2 = ∑ i : Fin d, (b i) ^ 2 := by
    intro b
    simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.real_norm_sq_eq b
  simp_rw [hnorm_sq]
  have hint : ∀ i : Fin d, Integrable (fun b : EuclideanSpace ℝ (Fin d) ↦ (b i) ^ 2)
      (multivariateGaussian 0 S) := fun i ↦
    ((IsGaussian.memLp_two_id (μ := multivariateGaussian 0 S)).continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) i)).integrable_sq
  rw [integral_finsetSum _ (fun i _ ↦ hint i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmean := TauCeti.Probability.integral_eval_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) S i
  simp only [PiLp.zero_apply] at hmean
  have hvar := variance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin d))) hS i
  have hm_i : AEMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) (multivariateGaussian 0 S) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aemeasurable
  rw [variance_eq_integral hm_i, hmean] at hvar
  simpa [Matrix.diag] using hvar

/-- Expected Euclidean norm of a centered multivariate Gaussian vector is bounded by
`√(Trace(S))`. -/
theorem integral_norm_multivariateGaussian_zero_le {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) :
    ∫ b, ‖b‖ ∂(multivariateGaussian 0 S) ≤ Real.sqrt (Matrix.trace S) := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S
  let c : ℝ := ∫ b, ‖b‖ ∂μ
  have hmem : MemLp (fun b : EuclideanSpace ℝ (Fin d) ↦ ‖b‖) 2 μ :=
    (IsGaussian.memLp_two_id (μ := μ)).norm
  have hint1 : Integrable (fun b : EuclideanSpace ℝ (Fin d) ↦ ‖b‖) μ :=
    hmem.integrable one_le_two
  have hint2 : Integrable (fun b : EuclideanSpace ℝ (Fin d) ↦ ‖b‖ ^ 2) μ := hmem.integrable_sq
  have hvar_nonneg : 0 ≤ ∫ b, (‖b‖ - c) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexpand : (fun b : EuclideanSpace ℝ (Fin d) ↦ (‖b‖ - c) ^ 2) =
      fun b ↦ ‖b‖ ^ 2 - (2 * c) * ‖b‖ + c ^ 2 := by
    funext b; ring
  have hsub_int : Integrable (fun b : EuclideanSpace ℝ (Fin d) ↦ ‖b‖ ^ 2 - (2 * c) * ‖b‖) μ :=
    hint2.sub (hint1.const_mul (2 * c))
  rw [hexpand, integral_add hsub_int (integrable_const (c ^ 2)),
    integral_sub hint2 (hint1.const_mul (2 * c)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hvar_nonneg
  have hcs : c ^ 2 ≤ ∫ b, ‖b‖ ^ 2 ∂μ := by
    change 0 ≤ (∫ b, ‖b‖ ^ 2 ∂μ) - 2 * c * c + c ^ 2 at hvar_nonneg
    linarith
  rw [integral_norm_sq_multivariateGaussian_zero hS] at hcs
  exact Real.le_sqrt_of_sq_le hcs

/-- Expected `L²` noise magnitude scaling (`main.tex:466`): for
`B ~ N(0, anisotropicCovariance σ β)`,
`E[‖B‖₂] ≤ √((∑ k, σ k) / 2) * √(d / β)`. -/
theorem integral_norm_anisotropic_le {d : ℕ} {σ : Fin d → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) {β : ℝ} (hβ : 0 < β) :
    ∫ b, ‖b‖ ∂(multivariateGaussian 0 (anisotropicCovariance σ β)) ≤
      Real.sqrt ((∑ k : Fin d, σ k) / 2) * Real.sqrt ((d : ℝ) / β) := by
  have hpsd := anisotropicCovariance_posSemidef σ hβ
  have hbound := integral_norm_multivariateGaussian_zero_le hpsd
  rw [anisotropicCovariance_trace] at hbound
  have hsum_nonneg : 0 ≤ ∑ k : Fin d, σ k := Finset.sum_nonneg fun k _ ↦ hσ k
  have hcs : (∑ k : Fin d, Real.sqrt (σ k)) ^ 2 ≤ (d : ℝ) * (∑ k : Fin d, σ k) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun k ↦ Real.sqrt (σ k)) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    have hsq : ∑ k : Fin d, Real.sqrt (σ k) ^ 2 = ∑ k : Fin d, σ k :=
      Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hσ k)
    rw [hsq, mul_comm] at h
    exact h
  calc ∫ b, ‖b‖ ∂(multivariateGaussian 0 (anisotropicCovariance σ β))
      ≤ Real.sqrt ((∑ k : Fin d, Real.sqrt (σ k)) ^ 2 / (2 * β)) := hbound
    _ ≤ Real.sqrt (((d : ℝ) * (∑ k : Fin d, σ k)) / (2 * β)) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hcs (by positivity))
    _ = Real.sqrt (((∑ k : Fin d, σ k) / 2) * ((d : ℝ) / β)) := by congr 1; ring
    _ = Real.sqrt ((∑ k : Fin d, σ k) / 2) * Real.sqrt ((d : ℝ) / β) :=
        Real.sqrt_mul (by positivity) _

end Algorithm3

end Papers.arxiv_2602_11954
