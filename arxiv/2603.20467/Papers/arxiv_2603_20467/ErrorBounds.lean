module

/-
Source paper attribution (adapted work):
- Title: Goal-oriented learning of stochastic dynamical systems using error bounds on path-space
  observables
- Authors: Joanna Zou, Han Cheng Lie, Youssef Marzouk
- Copyright: Copyright (c) 2026 Joanna Zou, Han Cheng Lie, Youssef Marzouk (retained under
  CC BY 4.0)
- Source: https://arxiv.org/abs/2603.20467 (arXiv:2603.20467v2)
- License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- Disclaimer of Warranties: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0).
- Adaptation Notice: AI-generated Lean 4 formalization adapted from the source preprint.
  No endorsement by or affiliation with the original authors or copyright holders is implied.
-/

public import PaperLib.InformationTheory.KullbackLeibler.HellingerMomentBound
public import PaperLib.Probability.StochasticCalculus.GirsanovDifferentiation
public import PaperLib.Probability.StochasticCalculus.IndepGirsanov.Novikov
public import Papers.arxiv_2603_20467.Defs

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
import PaperLib.Statistics.Estimation.ScoreFunctionGradient
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Error Bounds, Novikov Criterion, and Girsanov KL Identity

This module formalizes Section 2.2–2.4, Lemma 3.1, Remark 3.2, and Appendix A.1 of
J. Zou, H. C. Lie, and Y. Marzouk, *Goal-oriented learning of stochastic dynamical systems using
error bounds on path-space observables* (`arXiv:2603.20467v2`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

Main results:
- Quadratic-form identity for the Moore–Penrose pseudoinverse and relative entropy rate;
- Ellipticity quadratic-variation bound, Novikov's criterion, and Girsanov martingale /
  probability measure verification;
- Path-space Girsanov Kullback–Leibler divergence identity (Definition 2.4);
- Banach-space Stuart Hellinger–moment bound (Appendix A.1) and Lemma 3.1 on infinite- and
  finite-horizon path spaces;
- Remark 3.2 comparisons: Csiszár–Kullback–Pinsker essential-supremum bound and `L^∞`, `L^exp ⊂ L²`
  inclusions;
- Non-degenerate witness on `InfinitePathSpace 1`.
-/

public section

namespace Papers.arxiv_2603_20467

open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal NNReal Matrix

/-! ### Section 2.2 & 2.4: Pseudoinverse Quadratic Form, Ellipticity, and Novikov's Criterion -/

/-- The squared Euclidean norm of `σ(y)⁺ v` equals the quadratic form `vᵀ Σ(y)⁺ v` for
`Σ(y) = σ(y) σ(y)ᵀ`. -/
theorem norm_pinv_mulVec_sq_eq_quadForm_sigmaPinverse {m n : ℕ}
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ) (y v : StateSpace m) :
    ∑ j : Fin n, ((σ y).pinv *ᵥ v.ofLp) j ^ 2 =
      dotProduct v.ofLp ((diffusionCov σ y).pinv *ᵥ v.ofLp) := by
  simpa only [diffusionCov_apply] using
    MeasureTheory.norm_pinv_mulVec_sq_eq_dotProduct (σ y) v.ofLp

/-- Equivalence between the Euclidean-norm and `Σ⁺`-quadratic-form expressions for the relative
entropy rate. -/
theorem relativeEntropyRate_eq_half_integral_quadForm {m n : ℕ}
    (b bTilde : StateSpace m → StateSpace m)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (piMeas : Measure (StateSpace m)) :
    relativeEntropyRate b bTilde σ piMeas =
      (1 / 2 : ℝ) * ∫ y, dotProduct (b y - bTilde y).ofLp
        ((diffusionCov σ y).pinv *ᵥ (b y - bTilde y).ofLp) ∂piMeas := by
  rw [relativeEntropyRate_def]
  congr 1
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  exact norm_pinv_mulVec_sq_eq_quadForm_sigmaPinverse σ y (b y - bTilde y)

/-- Under the ellipticity condition with constant `α > 0`, `‖σ(y)⁺ z‖₂² ≤ α⁻² ‖z‖²`. -/
theorem ellipticityCondition_sum_pinv_sq_le {m n : ℕ}
    {σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ} {α : ℝ}
    (hEll : EllipticityCondition σ α) (y z : StateSpace m) :
    ∑ j : Fin n, ((σ y).pinv *ᵥ z.ofLp) j ^ 2 ≤ α⁻¹ ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_pinv_mulVec_sq_eq_quadForm_sigmaPinverse]
  exact (((ellipticityCondition_iff σ α).mp hEll).2 y z).2

/-- Under the ellipticity condition and a uniform drift-difference bound `‖u(y)‖ ≤ M`, the
Girsanov quadratic variation satisfies `⟨M^u, M^u⟩_t(Y) ≤ α⁻² M² t` pointwise. -/
theorem girsanovQuadVar_le_of_ellipticity_bdd {Ω : Type*} {m n : ℕ}
    {σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ} {α : ℝ}
    {u : StateSpace m → StateSpace m} {M : ℝ}
    (hEll : EllipticityCondition σ α) (hu : ∀ y, ‖u y‖ ≤ M)
    (Y : ℝ≥0 → Ω → StateSpace m) (t : ℝ≥0) (ω : Ω) :
    girsanovQuadVar σ u Y t ω ≤ α⁻¹ ^ 2 * M ^ 2 * (t : ℝ) := by
  classical
  rw [girsanovQuadVar_def, multiItoQuadVar_apply]
  let S : Finset (Fin n) :=
    Finset.univ.filter fun j ↦
      IntegrableOn (fun s ↦ (girsanovIntegrand σ u Y j s ω) ^ 2) (Ioc 0 t) TauCeti.nnvolume
  have hsum :
      ∑ j : Fin n, itoQuadVar (girsanovIntegrand σ u Y j) t ω =
        ∑ j ∈ S, ∫ s in Ioc 0 t, (girsanovIntegrand σ u Y j s ω) ^ 2 ∂TauCeti.nnvolume := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_congr rfl fun j _ ↦ itoQuadVar_apply _ _ _
    · intro j _ hj
      rw [itoQuadVar_apply]
      have hnot : ¬ IntegrableOn (fun s ↦ (girsanovIntegrand σ u Y j s ω) ^ 2)
          (Ioc 0 t) TauCeti.nnvolume := by
        simpa [S] using hj
      exact integral_undef hnot
  rw [hsum, ← integral_finsetSum S fun j hj ↦ (Finset.mem_filter.mp hj).2]
  calc ∫ s in Ioc 0 t, ∑ j ∈ S, (girsanovIntegrand σ u Y j s ω) ^ 2 ∂TauCeti.nnvolume
      ≤ ∫ _ in Ioc 0 t, α⁻¹ ^ 2 * M ^ 2 ∂TauCeti.nnvolume := by
        refine setIntegral_mono_on
          (integrable_finsetSum S fun j hj ↦ (Finset.mem_filter.mp hj).2)
          (integrableOn_const (by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top))
          measurableSet_Ioc fun s _ ↦ ?_
        calc ∑ j ∈ S, (girsanovIntegrand σ u Y j s ω) ^ 2
            ≤ ∑ j : Fin n, (girsanovIntegrand σ u Y j s ω) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
          _ ≤ α⁻¹ ^ 2 * ‖u (Y s ω)‖ ^ 2 := by
              simpa only [girsanovIntegrand_apply] using
                ellipticityCondition_sum_pinv_sq_le hEll (Y s ω) (u (Y s ω))
          _ ≤ α⁻¹ ^ 2 * M ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hu _) 2) (sq_nonneg _)
    _ = α⁻¹ ^ 2 * M ^ 2 * (t : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, TauCeti.nnvolume_Ioc, tsub_zero,
          ENNReal.coe_toReal, mul_comm]

/-- Under ellipticity, uniform boundedness of `u`, and local Brownian integrability of
`(σ⁺ u)(Y)`, Novikov's criterion holds at any finite horizon `T`, the stopped Doléans–Dade
exponential `s ↦ ℰ_{min s T}(Y)` is a true martingale, and the Girsanov-tilted measure at time
`T` is a probability measure. -/
theorem novikov_and_martingale_of_ellipticity_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {m n : ℕ}
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ} {α : ℝ}
    {u : StateSpace m → StateSpace m} {M : ℝ}
    {Y : ℝ≥0 → Ω → StateSpace m}
    (hEll : EllipticityCondition σ α) (hu : ∀ y, ‖u y‖ ≤ M)
    (hH : ∀ j, TauCeti.LocallyBrownianIntegrable ℱ P (girsanovIntegrand σ u Y j))
    (T : ℝ≥0) :
    Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * girsanovQuadVar σ u Y T ω)) P ∧
      Martingale (fun s ↦ girsanovExp hB σ u Y (min s T)) ℱ P ∧
      IsProbabilityMeasure (girsanovMeasure P (girsanovExp hB σ u Y) T) := by
  have := hB.isProbabilityMeasure
  let K : Fin n → ℝ≥0 → Ω → ℝ := fun j s ω ↦ -girsanovIntegrand σ u Y j s ω
  have hK_lbi : ∀ j, TauCeti.LocallyBrownianIntegrable ℱ P (K j) := fun j ↦ by
    simpa only [K, neg_one_mul] using (hH j).const_mul (-1)
  have hqv_eq : multiItoQuadVar K = girsanovQuadVar σ u Y := by
    rw [girsanovQuadVar_def]
    have hmul := multiItoQuadVar_const_mul (-1 : ℝ) (girsanovIntegrand σ u Y)
    simpa only [K, neg_one_mul, neg_one_sq, one_mul] using hmul
  have hNov : Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * girsanovQuadVar σ u Y T ω)) P := by
    refine Integrable.of_bound ?_ (Real.exp ((1 / 2 : ℝ) * (α⁻¹ ^ 2 * M ^ 2 * (T : ℝ))))
      (.of_forall fun ω ↦ ?_)
    · rw [girsanovQuadVar_def]
      have hqv_sm : StronglyMeasurable (multiItoQuadVar (girsanovIntegrand σ u Y) T) :=
        ((isStronglyPredictable_multiItoQuadVar fun j ↦
          (hH j).isStronglyPredictable).stronglyAdapted T).mono (ℱ.le T)
      exact (Real.continuous_exp.comp_stronglyMeasurable
        (hqv_sm.const_mul _)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (girsanovQuadVar_le_of_ellipticity_bdd hEll hu Y T ω)
          (by norm_num))
  have hNovK : Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * multiItoQuadVar K T ω)) P := by
    simpa only [hqv_eq] using hNov
  have hMartK : Martingale (fun s ↦ indepStochasticExp hB K (min s T)) ℱ P :=
    hB.martingale_indepStochasticExp_min_of_novikov hc hK_lbi hNovK
  have hIntOne : ∫ ω, indepStochasticExp hB K T ω ∂P = 1 :=
    hB.integral_indepStochasticExp_eq_one_of_novikov hc hK_lbi hNovK
  have hZ_int : Integrable (indepStochasticExp hB K T) P := by
    simpa only [min_self] using hMartK.integrable T
  have hProbK : IsProbabilityMeasure (girsanovMeasure P (indepStochasticExp hB K) T) :=
    isProbabilityMeasure_girsanovMeasure hZ_int
      (.of_forall fun ω ↦ indepStochasticExp_nonneg hB K T ω) hIntOne
  refine ⟨hNov, ?_, ?_⟩
  · simpa only [girsanovExp_def] using hMartK
  · simpa only [girsanovExp_def] using hProbK

/-- **Path-space Girsanov KL divergence identity**: for Brownian-integrable coordinate drift
differences `(σ⁺ (b - b̃))(X)` whose Girsanov change of measure is a probability measure at time
`T`, the Kullback–Leibler divergence equals half the expectation of the quadratic variation. -/
theorem pathKLDivergence_girsanov_eq_half_expectation_quadVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {m n : ℕ}
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {b bTilde : StateSpace m → StateSpace m}
    {σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ}
    {X : ℝ≥0 → Ω → StateSpace m}
    (hH : ∀ j, TauCeti.BrownianIntegrable ℱ P (girsanovIntegrand σ (driftDiff b bTilde) X j))
    (T : ℝ≥0)
    [hQ : IsProbabilityMeasure
      (girsanovMeasure P (girsanovExp hB σ (driftDiff b bTilde) X) T)] :
    pathKLDivergence P (girsanovMeasure P (girsanovExp hB σ (driftDiff b bTilde) X) T) =
      ENNReal.ofReal ((1 / 2 : ℝ) * ∫ ω, girsanovQuadVar σ (driftDiff b bTilde) X T ω ∂P) := by
  have := hB.isProbabilityMeasure
  have : IsProbabilityMeasure (girsanovMeasure P
      (indepStochasticExp hB
        (fun j s ω ↦ -girsanovIntegrand σ (driftDiff b bTilde) X j s ω)) T) := by
    rwa [← girsanovExp_def]
  rw [girsanovExp_def, girsanovQuadVar_def]
  exact klDiv_indepGirsanov_eq hB hc hH T

/-! ### Appendix A.1 & Lemma 3.1: Stuart Hellinger Bound and Goal-Oriented Error Bounds -/

/-- **Stuart's Hellinger–moment bound** on a general measurable space with values in a real normed
space `E`: in the `hellingerSq` normalization (`hellingerSq = 2 D_H²`), the factor `2 D_H` equals
`√2 * √(hellingerSq μ ν)`. -/
theorem stuart_hellinger_bound {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → E} (hfμ : MemLp f 2 μ) (hfν : MemLp f 2 ν) :
    ‖∫ x, f x ∂μ - ∫ x, f x ∂ν‖ ≤
      Real.sqrt 2 * Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ + ∫ x, ‖f x‖ ^ 2 ∂ν) *
        Real.sqrt (hellingerSq μ ν) :=
  norm_integral_sub_le_sqrt_two_mul_sqrt_hellingerSq hfμ hfν

/-- **Goal-oriented error bound** on infinite-horizon path space: for square-integrable path
observables and finite KL divergence, the observable error is controlled by the second moments and
the Kullback–Leibler divergence. -/
theorem goalOriented_error_bound {m : ℕ}
    {P Q : Measure (InfinitePathSpace m)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : pathKLDivergence P Q ≠ ⊤)
    {φ : InfinitePathSpace m → ℝ}
    (hφP : MemLp φ 2 P) (hφQ : MemLp φ 2 Q) :
    |pathSpaceObservable P φ - pathSpaceObservable Q φ| ≤
      Real.sqrt (∫ Y, φ Y ^ 2 ∂P + ∫ Y, φ Y ^ 2 ∂Q) *
        Real.sqrt (2 * (pathKLDivergence P Q).toReal) := by
  rw [pathSpaceObservable_apply, pathSpaceObservable_apply]
  exact abs_integral_sub_le_sqrt_mul_klDiv hfin hφP hφQ

/-- Finite-horizon goal-oriented error bound on `C([0, T], ℝ^m)`. -/
theorem goalOriented_error_bound_finite {m : ℕ} {T : ℝ≥0}
    {P Q : Measure (FinitePathSpace m T)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : pathKLDivergence P Q ≠ ⊤)
    {φ : FinitePathSpace m T → ℝ}
    (hφP : MemLp φ 2 P) (hφQ : MemLp φ 2 Q) :
    |finitePathObservable P φ - finitePathObservable Q φ| ≤
      Real.sqrt (∫ Y, φ Y ^ 2 ∂P + ∫ Y, φ Y ^ 2 ∂Q) *
        Real.sqrt (2 * (pathKLDivergence P Q).toReal) := by
  rw [finitePathObservable_apply, finitePathObservable_apply]
  exact abs_integral_sub_le_sqrt_mul_klDiv hfin hφP hφQ

/-- Squared finite-horizon goal-oriented error bound on `C([0, T], ℝ^m)`:
`½ (E_P[φ] - E_Q[φ])² ≤ (E_P[φ²] + E_Q[φ²]) D_KL(P ‖ Q)`. -/
theorem goalOriented_sq_error_bound_finite {m : ℕ} {T : ℝ≥0}
    {P Q : Measure (FinitePathSpace m T)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : pathKLDivergence P Q ≠ ⊤)
    {φ : FinitePathSpace m T → ℝ}
    (hφP : MemLp φ 2 P) (hφQ : MemLp φ 2 Q) :
    (1 / 2 : ℝ) * (finitePathObservable P φ - finitePathObservable Q φ) ^ 2 ≤
      (∫ Y, φ Y ^ 2 ∂P + ∫ Y, φ Y ^ 2 ∂Q) * (pathKLDivergence P Q).toReal := by
  rw [finitePathObservable_apply, finitePathObservable_apply]
  simpa only [one_div_mul_eq_div] using half_sq_integral_sub_le_klDiv hfin hφP hφQ

/-! ### Remark 3.2: Csiszár–Kullback–Pinsker Bound and Function-Space Inclusions -/

/-- **Csiszár–Kullback–Pinsker essential-supremum observable bound** on infinite-horizon path
space: for probability measures `P, Q ≪ ξ` and `φ ∈ L^∞(ξ)`,
`|E_P[φ] - E_Q[φ]| ≤ ‖φ‖_{L^∞(ξ)} √(2 D_KL(P ‖ Q))`. -/
theorem ckp_essSup_observable_bound {m : ℕ}
    {P Q ξ : Measure (InfinitePathSpace m)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPξ : P ≪ ξ) (hQξ : Q ≪ ξ) (hfin : pathKLDivergence P Q ≠ ⊤)
    {φ : InfinitePathSpace m → ℝ} (hφ : MemLp φ ∞ ξ) :
    |pathSpaceObservable P φ - pathSpaceObservable Q φ| ≤
      (eLpNorm φ ∞ ξ).toReal * Real.sqrt (2 * (pathKLDivergence P Q).toReal) := by
  rw [pathSpaceObservable_apply, pathSpaceObservable_apply]
  exact abs_integral_sub_le_eLpNorm_top_mul_klDiv hPξ hQξ hfin hφ

/-- Essentially bounded path observables belong to `L²(P)` for any probability measure `P` on
infinite-horizon path space (`L^∞(P) ⊆ L²(P)`). -/
theorem memLp_two_of_memLp_top_path {m : ℕ}
    {P : Measure (InfinitePathSpace m)} [IsProbabilityMeasure P]
    {φ : InfinitePathSpace m → ℝ} (hφ : MemLp φ ∞ P) :
    MemLp φ 2 P :=
  hφ.mono_exponent le_top

/-- Path observables with two-sided exponential integrability belong to `L²(P)`
(`L^exp(P) ⊆ L²(P)`). -/
theorem memLp_two_of_expIntegrable_path {m : ℕ}
    {P : Measure (InfinitePathSpace m)}
    {φ : InfinitePathSpace m → ℝ} (hφ : AEStronglyMeasurable φ P)
    {lam : ℝ} (hlam : 0 < lam)
    (hexp_pos : Integrable (fun Y ↦ Real.exp (lam * φ Y)) P)
    (hexp_neg : Integrable (fun Y ↦ Real.exp (-lam * φ Y)) P) :
    MemLp φ 2 P :=
  memLp_two_of_expIntegrable_two_sided hφ hlam hexp_pos hexp_neg

/-! ### Non-Degenerate Witness on `InfinitePathSpace 1` -/

/-- Unconditional non-degenerate witness on `InfinitePathSpace 1`: there exist probability measures
`P, Q` supported on two distinct constant paths and a continuous observable `φ ∈ L²(P) ∩ L²(Q)`
with strictly positive finite KL divergence and strictly positive observable gap. -/
theorem exists_goalOriented_error_bound_witness :
    ∃ (P Q : Measure (InfinitePathSpace 1)) (φ : InfinitePathSpace 1 → ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      MemLp φ 2 P ∧ MemLp φ 2 Q ∧
      0 < pathKLDivergence P Q ∧ pathKLDivergence P Q ≠ ⊤ ∧
      0 < |pathSpaceObservable P φ - pathSpaceObservable Q φ| := by
  let x₀ : StateSpace 1 := 0
  let x₁ : StateSpace 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let c₀ : InfinitePathSpace 1 := ContinuousMap.const ℝ≥0 x₀
  let c₁ : InfinitePathSpace 1 := ContinuousMap.const ℝ≥0 x₁
  have hne : c₀ ≠ c₁ := by
    intro h
    have h0 := congrArg (fun Y : InfinitePathSpace 1 ↦ (Y 0).ofLp 0) h
    norm_num [c₀, c₁, x₀, x₁] at h0
  let P : Measure (InfinitePathSpace 1) := Measure.dirac c₀
  let Q : Measure (InfinitePathSpace 1) :=
    (2⁻¹ : ℝ≥0) • Measure.dirac c₀ + (2⁻¹ : ℝ≥0) • Measure.dirac c₁
  let φ : InfinitePathSpace 1 → ℝ := fun Y ↦ (Y 0).ofLp 0
  have hφ_cont : Continuous φ :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp (continuous_eval_const (0 : ℝ≥0))
  have hφ_meas : Measurable φ := hφ_cont.measurable
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hQ_prob : IsProbabilityMeasure Q := by
    constructor
    simp [Q, add_apply, smul_apply, ENNReal.inv_two_add_inv_two]
  have hφP : MemLp φ 2 P :=
    (memLp_two_iff_integrable_sq hφ_meas.aestronglyMeasurable).mpr
      (integrable_dirac (by simp))
  have hφQ : MemLp φ 2 Q := by
    refine (memLp_two_iff_integrable_sq hφ_meas.aestronglyMeasurable).mpr ?_
    refine Integrable.add_measure ?_ ?_
    · exact (integrable_dirac (by simp)).smul_measure (by norm_num)
    · exact (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hkl : pathKLDivergence P Q = ENNReal.ofReal (Real.log 2) :=
    klDiv_dirac_midpoint_of_ne hne
  have hkl_pos : 0 < pathKLDivergence P Q := by
    rw [hkl]
    exact ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)
  have hkl_ne_top : pathKLDivergence P Q ≠ ⊤ := by
    rw [hkl]
    exact ENNReal.ofReal_ne_top
  have hP_obs : pathSpaceObservable P φ = 0 := by
    rw [pathSpaceObservable_apply, integral_dirac]
    simp [φ, c₀, x₀]
  have hQ_obs : pathSpaceObservable Q φ = 1 / 2 := by
    have hQ0 : Integrable φ ((2⁻¹ : ℝ≥0) • Measure.dirac c₀) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
    have hQ1 : Integrable φ ((2⁻¹ : ℝ≥0) • Measure.dirac c₁) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
    rw [pathSpaceObservable_apply]
    dsimp only [Q]
    rw [integral_add_measure hQ0 hQ1, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      integral_dirac, integral_dirac]
    simp [φ, c₀, c₁, x₀, x₁, NNReal.smul_def]
  refine ⟨P, Q, φ, hP_prob, hQ_prob, hφP, hφQ, hkl_pos, hkl_ne_top, ?_⟩
  rw [hP_obs, hQ_obs]
  norm_num

end Papers.arxiv_2603_20467
