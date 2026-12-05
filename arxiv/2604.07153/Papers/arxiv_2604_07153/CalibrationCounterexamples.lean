module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrine Lacroix, Bertrand Michel, Franck
   Picard, Vincent Rivoirard, "Non-asymptotic two-sample kernel testing with the spectrally
   truncated normalized MMD", arXiv:2604.07153, https://arxiv.org/abs/2604.07153. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_07153.Counterexamples
public import Papers.arxiv_2604_07153.AsymptoticsAndCalibration
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Data.Nat.Choose.Central
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Calibration, Asymptotic, and Remark Counterexamples (`arXiv:2604.07153v1`)

Constructs genuine-carrier counterexamples under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) covering alternative-hypothesis kernel degeneracies,
data-driven quantile strictness at `T = 1`, Proposition 2 constant and `ρ` calibration failures,
and the Appendix E spectral-gap index typo:

* `counterexample_h1_ker_sigma_remark384`: Remark in Section 3.3 (lines 384–390) — even for a
  bounded characteristic kernel under `H₁` (`P_X ≠ P_Y`), if `μ_X - μ_Y ∈ ker Σ`, one can have
  `Σ = 0` and `D̂_T^2 = 0` a.s. for all `n, T > 0`.
* `counterexample_remark486_strict_upper_at_T1` and `counterexample_remark486_concrete_sample`:
  the strict upper inequality in the Remark at Section 4.2 (line 486) fails with equality at
  `T = 1` whenever `0 < λ̂_0 Δ̂_0`.
* `counterexample_prop2_c4_depends_on_T`: Proposition 2 eq. `(434)` (lines 431–437) requires `c₄`
  to depend on `T` as well as `α` through `δ = log (9 T / α)`.
* `counterexample_prop2_n_independent_rho`: Proposition 2 eq. `(440)` (lines 438–450) fails for
  every `n`-independent `ρ : ℕ → ℝ` at `c₄ = 310 √δ` across valid sample sizes `n`.
* `counterexample_zwald_blanchard_gap_index_typo`: Appendix E (line 1381) defines `δ_r < 0`.

## Main declarations

* `Papers.arxiv_2604_07153.counterexample_h1_ker_sigma_remark384`
* `Papers.arxiv_2604_07153.counterexample_remark486_strict_upper_at_T1`
* `Papers.arxiv_2604_07153.counterexample_remark486_concrete_sample`
* `Papers.arxiv_2604_07153.counterexample_prop2_c4_depends_on_T`
* `Papers.arxiv_2604_07153.counterexample_prop2_n_independent_rho`
* `Papers.arxiv_2604_07153.counterexample_zwald_blanchard_gap_index_typo`

## Source correspondence

* `KernelTesting_arxiv.tex` (`arXiv:2604.07153v1`), Section 3.3
  (lines 384–390), Section 4.1–4.2 (lines 431–489), and Appendix E (line 1381).
-/

public section

namespace Papers.arxiv_2604_07153

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open scoped RealInnerProductSpace BigOperators ENNReal NNReal

/-! ### 1. Section 3.3 Remark: `H₁` with `μ_X - μ_Y ∈ ker Σ` -/

section KerSigmaRemark

private lemma fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma opEigenvalue_zero_op {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (s : ℕ) :
    opEigenvalue (0 : TauCeti.HilbertSchmidtOp ℝ E E) s = 0 := by
  rw [opEigenvalue_def, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_zero]
  have hrank : ((0 : E →L[ℝ] E) : E →ₗ[ℝ] E).rank ≤ s := by
    change (0 : E →ₗ[ℝ] E).rank ≤ s
    rw [LinearMap.rank_zero]
    exact bot_le
  rw [ContinuousLinearMap.singularValue_eq_zero_of_rank_le hrank, NNReal.coe_zero]

private lemma isCharacteristicKernel_scaledFinRKHS_one :
    let _ : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) ℝ := scaledFinRKHS 2 1 zero_lt_one
    IsCharacteristicKernel (EuclideanSpace ℝ (Fin 2)) := by
  let _ : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) ℝ := scaledFinRKHS 2 1 zero_lt_one
  rw [isCharacteristicKernel_iff]
  intro P Q hP hQ _ _ hmean
  refine Measure.ext_of_singleton fun i ↦ ?_
  have hreal : P.real {i} = Q.real {i} := by
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    have hinner : ∀ (μ : Measure (Fin 2)) [IsProbabilityMeasure μ],
        ⟪e i, meanEmbedding (EuclideanSpace ℝ (Fin 2)) μ⟫_ℝ = μ.real {i} := by
      intro μ _
      have hint : Integrable (featureMap (EuclideanSpace ℝ (Fin 2))) μ :=
        integrable_featureMap _ μ (isBoundedKernel_scaledFinRKHS zero_lt_one)
          (stronglyMeasurable_scaledFinRKHS zero_lt_one)
      rw [meanEmbedding_def]
      change (innerSL ℝ (e i)) (∫ z, featureMap (EuclideanSpace ℝ (Fin 2)) z ∂μ) = μ.real {i}
      rw [← (innerSL ℝ (e i)).integral_comp_comm hint]
      change ∫ z, ⟪e i, featureMap (EuclideanSpace ℝ (Fin 2)) z⟫_ℝ ∂μ = μ.real {i}
      rw [MeasureTheory.integral_fintype Integrable.of_finite]
      have hcoord : ∀ j : Fin 2,
          μ.real {j} • ⟪e i, featureMap (EuclideanSpace ℝ (Fin 2)) j⟫_ℝ =
            if j = i then μ.real {i} else 0 := fun j ↦ by
        rw [featureMap_scaledFinRKHS zero_lt_one, Real.sqrt_one, one_smul]
        split_ifs with hji
        · subst hji
          rw [real_inner_self_eq_norm_sq, e.orthonormal.1 j, one_pow, smul_eq_mul, mul_one]
        · rw [e.orthonormal.2 (Ne.symm hji), smul_eq_mul, mul_zero]
      simp_rw [hcoord, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← hinner P, ← hinner Q, hmean]
  rw [← ENNReal.ofReal_toReal (measure_ne_top P {i}),
    ← ENNReal.ofReal_toReal (measure_ne_top Q {i})]
  exact congrArg ENNReal.ofReal hreal

private lemma covOp_dirac_eq_zero {Z : Type*} (H : Type*) [MeasurableSpace Z]
    [MeasurableSingletonClass Z] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H Z ℝ] (z₀ : Z) :
    covOp H (Measure.dirac z₀) = 0 := by
  have hmean : meanEmbedding H (Measure.dirac z₀) = featureMap H z₀ := by
    rw [meanEmbedding_def, integral_dirac]
  rw [covOp_def, integral_dirac, hmean, sub_self, outerSq_zero]

/-- Counterexample to Remark at Section 3.3 (lines 384–390): even when `k` is bounded and
characteristic and `P_X ≠ P_Y` (`μ_X ≠ μ_Y`), if `μ_X - μ_Y ∈ ker Σ` (here `Σ = 0` on
Dirac measures `P_X = δ_0`, `P_Y = δ_1`), all eigenvalues vanish (`HasSimpleEigenvalues` holds
vacuously) and `stNormalizedMMD H T p.1 p.2 = 0` almost surely for every `n, T > 0`. -/
theorem counterexample_h1_ker_sigma_remark384 :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H (Fin 2) ℝ) (P_X P_Y : Measure (Fin 2)),
      IsProbabilityMeasure P_X ∧ IsProbabilityMeasure P_Y ∧
      StronglyMeasurable (featureMap H) ∧ IsBoundedKernel H 1 ∧
      IsCharacteristicKernel H ∧ P_X ≠ P_Y ∧
      meanEmbedding H P_X ≠ meanEmbedding H P_Y ∧
      covOp H P_X = 0 ∧ covOp H P_Y = 0 ∧
      let C := withinGroupCovOp H (1 / 2) P_X P_Y
      IsSymmNonnegHS C ∧ HasSimpleEigenvalues C ∧
      (∀ s : ℕ, opEigenvalue C s = 0) ∧
      ⟪meanEmbedding H P_X - meanEmbedding H P_Y,
        C.toContinuousLinearMap (meanEmbedding H P_X - meanEmbedding H P_Y)⟫_ℝ = 0 ∧
      (∀ n T : ℕ, 0 < n → 0 < T →
        ∀ᵐ p ∂twoSampleMeasure P_X P_Y n n, stNormalizedMMD H T p.1 p.2 = 0) := by
  let _ : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) ℝ := scaledFinRKHS 2 1 zero_lt_one
  let P_X : Measure (Fin 2) := Measure.dirac 0
  let P_Y : Measure (Fin 2) := Measure.dirac 1
  have hsm := stronglyMeasurable_scaledFinRKHS (d := 2) zero_lt_one
  have hbd := isBoundedKernel_scaledFinRKHS (d := 2) zero_lt_one
  have hchar := isCharacteristicKernel_scaledFinRKHS_one
  have hne : P_X ≠ P_Y := fun h ↦ by
    have h0 := congrArg (fun μ : Measure (Fin 2) ↦ μ {0}) h
    simp [P_X, P_Y] at h0
  have hmeanX : meanEmbedding (EuclideanSpace ℝ (Fin 2)) P_X =
      featureMap (EuclideanSpace ℝ (Fin 2)) 0 := by
    rw [meanEmbedding_def, integral_dirac]
  have hmeanY : meanEmbedding (EuclideanSpace ℝ (Fin 2)) P_Y =
      featureMap (EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [meanEmbedding_def, integral_dirac]
  have hmean_ne : meanEmbedding (EuclideanSpace ℝ (Fin 2)) P_X ≠
      meanEmbedding (EuclideanSpace ℝ (Fin 2)) P_Y := by
    intro h
    rw [hmeanX, hmeanY, featureMap_scaledFinRKHS zero_lt_one,
      featureMap_scaledFinRKHS zero_lt_one, Real.sqrt_one, one_smul, one_smul] at h
    have he := congrArg (fun f ↦ ⟪EuclideanSpace.basisFun (Fin 2) ℝ 0, f⟫_ℝ) h
    rw [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0,
      one_pow, (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.2 (by decide)] at he
    norm_num at he
  have hcovX : covOp (EuclideanSpace ℝ (Fin 2)) P_X = 0 :=
    covOp_dirac_eq_zero (EuclideanSpace ℝ (Fin 2)) 0
  have hcovY : covOp (EuclideanSpace ℝ (Fin 2)) P_Y = 0 :=
    covOp_dirac_eq_zero (EuclideanSpace ℝ (Fin 2)) 1
  let C := withinGroupCovOp (EuclideanSpace ℝ (Fin 2)) (1 / 2) P_X P_Y
  have hC0 : C = 0 := by
    dsimp [C]
    rw [withinGroupCovOp_def, hcovX, hcovY, smul_zero, smul_zero, add_zero]
  have hsymm : IsSymmNonnegHS C :=
    isSymmNonnegHS_withinGroupCovOp (EuclideanSpace ℝ (Fin 2)) (by norm_num) (by norm_num)
      P_X P_Y hbd hsm
  have heig0 : ∀ s : ℕ, opEigenvalue C s = 0 := fun s ↦ by
    rw [hC0]; exact opEigenvalue_zero_op s
  have hsimple : HasSimpleEigenvalues C := by
    rw [hasSimpleEigenvalues_iff]; intro s hs
    exact absurd hs (by rw [heig0 s]; exact lt_irrefl 0)
  have hinner0 : ⟪meanEmbedding (EuclideanSpace ℝ (Fin 2)) P_X -
        meanEmbedding (EuclideanSpace ℝ (Fin 2)) P_Y,
      C.toContinuousLinearMap (meanEmbedding (EuclideanSpace ℝ (Fin 2)) P_X -
        meanEmbedding (EuclideanSpace ℝ (Fin 2)) P_Y)⟫_ℝ = 0 := by
    rw [hC0, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_zero, zero_apply,
      inner_zero_right]
  refine ⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance,
    scaledFinRKHS 2 1 zero_lt_one, P_X, P_Y, inferInstance, inferInstance, hsm, hbd, hchar,
    hne, hmean_ne, hcovX, hcovY, hsymm, hsimple, heig0, hinner0, fun n T hn hT ↦ ?_⟩
  let p₀ : (Fin n → Fin 2) × (Fin n → Fin 2) := (fun _ ↦ 0, fun _ ↦ 1)
  have hae : ∀ᵐ p ∂twoSampleMeasure P_X P_Y n n, p = p₀ := by
    rw [ae_iff]
    have hp₀_prod : ({p₀} : Set ((Fin n → Fin 2) × (Fin n → Fin 2))) =
        ({p₀.1} : Set (Fin n → Fin 2)) ×ˢ ({p₀.2} : Set (Fin n → Fin 2)) := by
      ext ⟨x, y⟩; simp [p₀, Prod.ext_iff]
    have h1 : twoSampleMeasure P_X P_Y n n {p₀} = 1 := by
      rw [twoSampleMeasure_def, hp₀_prod, Measure.prod_prod, sampleMeasure_def, sampleMeasure_def,
        Measure.pi_singleton, Measure.pi_singleton]
      simp [P_X, P_Y, p₀]
    have hc : twoSampleMeasure P_X P_Y n n ({p₀}ᶜ) = 0 := by
      rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _), measure_univ, h1,
        tsub_self]
    simpa [Set.compl_def, ne_eq] using hc
  filter_upwards [hae] with p hp
  rw [hp, stNormalizedMMD_balanced (EuclideanSpace ℝ (Fin 2)) hn T]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hconst_mean : ∀ z₀ : Fin 2,
      empiricalMeanEmbedding (EuclideanSpace ℝ (Fin 2)) (fun _ : Fin n ↦ z₀) =
        featureMap (EuclideanSpace ℝ (Fin 2)) z₀ := fun z₀ ↦ by
    rw [empiricalMeanEmbedding_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hnR, one_smul]
  have hconst_cov : ∀ z₀ : Fin 2,
      empiricalCovOp (EuclideanSpace ℝ (Fin 2)) (fun _ : Fin n ↦ z₀) = 0 := fun z₀ ↦ by
    rw [empiricalCovOp_def, hconst_mean z₀]
    simp [sub_self, outerSq_zero]
  have hCHat0 : empiricalWithinGroupCovOp (EuclideanSpace ℝ (Fin 2)) p₀.1 p₀.2 = 0 := by
    dsimp [p₀]
    rw [empiricalWithinGroupCovOp_def, hconst_cov 0, hconst_cov 1, smul_zero, add_zero]
  rw [hCHat0]
  simp [opEigenvalue_zero_op]

end KerSigmaRemark

/-! ### 2. Section 4.2 Remark: Equality in Strict Upper Bound at `T = 1` -/

section Remark486

/-- At `T = 1`, for every `n > 0`, `η ∈ (0, 1)`, `α : ℝ`, and every sample `(X, Y)` with
`0 < λ̂_0 Δ̂_0`, the empirical plug-in quantile `Q̂_{1-α}(1)` equals `(1 - η)⁻¹ q_{1-α}(χ^2(1))`
with strictly positive calibration denominator, falsifying the strict upper inequality in the
Remark at Section 4.2 (line 486). -/
theorem counterexample_remark486_strict_upper_at_T1
    {Z : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H Z ℝ] {n : ℕ} (hn : 0 < n) (α : ℝ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (X Y : Fin n → Z)
    (hpos : 0 < opEigenvalue (empiricalWithinGroupCovOp H X Y) 0 *
      spectralHalfGap (empiricalWithinGroupCovOp H X Y) 0) :
    let C := empiricalWithinGroupCovOp H X Y
    0 < calibratedRho η n 1 (opEigenvalue C) (spectralHalfGap C) ∧
    0 < 1 - calibratedRho η n 1 (opEigenvalue C) (spectralHalfGap C) /
      (√(n : ℝ) * opEigenvalue C 0 * spectralHalfGap C 0) ∧
    empiricalQuantile H 1 α
      (fun _ ↦ calibratedRho η n 1 (opEigenvalue C) (spectralHalfGap C)) X Y =
      (1 - η)⁻¹ * chiSqQuantile 1 α ∧
    ¬ empiricalQuantile H 1 α
        (fun _ ↦ calibratedRho η n 1 (opEigenvalue C) (spectralHalfGap C)) X Y <
      (1 - η)⁻¹ * chiSqQuantile 1 α := by
  let C := empiricalWithinGroupCovOp H X Y
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hrho : calibratedRho η n 1 (opEigenvalue C) (spectralHalfGap C) =
      η * √(n : ℝ) * (opEigenvalue C 0 * spectralHalfGap C 0) := by
    rw [calibratedRho_of_pos _ _ Nat.one_pos]
    simp
  have hrho_pos : 0 < calibratedRho η n 1 (opEigenvalue C) (spectralHalfGap C) := by
    rw [hrho]
    exact mul_pos (mul_pos hη0 hsqrt_pos) hpos
  have hdiv : calibratedRho η n 1 (opEigenvalue C) (spectralHalfGap C) /
      (√(n : ℝ) * opEigenvalue C 0 * spectralHalfGap C 0) = η := by
    rw [hrho]
    have hne : √(n : ℝ) * (opEigenvalue C 0 * spectralHalfGap C 0) ≠ 0 :=
      (mul_pos hsqrt_pos hpos).ne'
    calc
      η * √(n : ℝ) * (opEigenvalue C 0 * spectralHalfGap C 0) /
          (√(n : ℝ) * opEigenvalue C 0 * spectralHalfGap C 0) =
        η * ((√(n : ℝ) * (opEigenvalue C 0 * spectralHalfGap C 0)) /
          (√(n : ℝ) * (opEigenvalue C 0 * spectralHalfGap C 0))) := by ring
      _ = η := by rw [div_self hne, mul_one]
  have hden_pos : 0 < 1 - calibratedRho η n 1 (opEigenvalue C) (spectralHalfGap C) /
      (√(n : ℝ) * opEigenvalue C 0 * spectralHalfGap C 0) := by
    rw [hdiv]
    exact sub_pos.mpr hη1
  have heq : empiricalQuantile H 1 α
      (fun _ ↦ calibratedRho η n 1 (opEigenvalue C) (spectralHalfGap C)) X Y =
      (1 - η)⁻¹ * chiSqQuantile 1 α := by
    rw [empiricalQuantile_def, averagedQuantile_def]
    simp only [Nat.cast_one, inv_one, one_mul, Finset.range_one, Finset.sum_singleton]
    rw [hdiv, mul_comm]
  refine ⟨hrho_pos, hden_pos, heq, ?_⟩
  rw [heq]
  exact lt_irrefl _

private lemma fin2_empirical_avg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 0 < n) (X : Fin n → Fin 2) (g : Fin 2 → E) :
    let p : ℝ := ((Finset.univ.filter fun i : Fin n ↦ X i = 1).card : ℝ) / (n : ℝ)
    (n : ℝ)⁻¹ • ∑ i : Fin n, g (X i) = (1 - p) • g 0 + p • g 1 := by
  intro p
  let s1 : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ X i = 1
  let s0 : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ ¬ (X i = 1)
  have hsplit : ∑ i : Fin n, g (X i) = ∑ i ∈ s0, g (X i) + ∑ i ∈ s1, g (X i) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ X i = 1)
      (fun i ↦ g (X i))).symm
  have hs1 : ∑ i ∈ s1, g (X i) = s1.card • g 1 := by
    have hcongr : ∑ i ∈ s1, g (X i) = ∑ _i ∈ s1, g 1 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.sum_const]
  have hs0 : ∑ i ∈ s0, g (X i) = s0.card • g 0 := by
    have hcongr : ∑ i ∈ s0, g (X i) = ∑ _i ∈ s0, g 0 :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hne : X i ≠ 1 := (Finset.mem_filter.mp hi).2
        rcases fin_two_cases (X i) with h0 | h1
        · rw [h0]
        · exact absurd h1 hne
    rw [hcongr, Finset.sum_const]
  have hcards : s0.card + s1.card = n := by
    rw [add_comm]
    simpa [s0, s1] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i ↦ X i = 1)
  have hs0_cast : (s0.card : ℝ) = (n : ℝ) - (s1.card : ℝ) := by
    have h1 : (s0.card : ℝ) + (s1.card : ℝ) = (n : ℝ) := by exact_mod_cast hcards
    linarith
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [hsplit, hs0, hs1, smul_add, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, smul_smul, hs0_cast]
  congr 1
  · congr 1; dsimp [p, s1]; field_simp [hnR]
  · congr 1; dsimp [p, s1]; ring

private lemma empiricalCovOp_fin2_eq {n : ℕ} (hn : 0 < n) (X : Fin n → Fin 2) :
    let _ : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) ℝ := scaledFinRKHS 2 1 zero_lt_one
    let p : ℝ := ((Finset.univ.filter fun i : Fin n ↦ X i = 1).card : ℝ) / (n : ℝ)
    empiricalCovOp (EuclideanSpace ℝ (Fin 2)) X =
      (2 * p * (1 - p)) • outerSq (twoPointCovBasis 0) := by
  dsimp only
  let _ : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) ℝ := scaledFinRKHS 2 1 zero_lt_one
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let p : ℝ := ((Finset.univ.filter fun i : Fin n ↦ X i = 1).card : ℝ) / (n : ℝ)
  have hmean : empiricalMeanEmbedding (EuclideanSpace ℝ (Fin 2)) X =
      (1 - p) • e 0 + p • e 1 := by
    rw [empiricalMeanEmbedding_def,
      fin2_empirical_avg hn X (featureMap (EuclideanSpace ℝ (Fin 2))),
      featureMap_scaledFinRKHS zero_lt_one, featureMap_scaledFinRKHS zero_lt_one,
      Real.sqrt_one, one_smul, one_smul]
  have hmul : √2 * (1 / √2) = 1 := by
    rw [mul_one_div, div_self (Real.sqrt_ne_zero'.mpr (by norm_num))]
  have hd0 : featureMap (EuclideanSpace ℝ (Fin 2)) 0 -
        empiricalMeanEmbedding (EuclideanSpace ℝ (Fin 2)) X =
      (p * √2) • twoPointCovBasis 0 := by
    rw [featureMap_scaledFinRKHS zero_lt_one, Real.sqrt_one, one_smul, hmean,
      twoPointCovBasis_zero, smul_smul, mul_assoc, hmul]
    module
  have hd1 : featureMap (EuclideanSpace ℝ (Fin 2)) 1 -
        empiricalMeanEmbedding (EuclideanSpace ℝ (Fin 2)) X =
      -(((1 - p) * √2) • twoPointCovBasis 0) := by
    rw [featureMap_scaledFinRKHS zero_lt_one, Real.sqrt_one, one_smul, hmean,
      twoPointCovBasis_zero, smul_smul, mul_assoc, hmul]
    module
  rw [empiricalCovOp_def,
    fin2_empirical_avg hn X (fun z ↦ outerSq (featureMap (EuclideanSpace ℝ (Fin 2)) z -
      empiricalMeanEmbedding (EuclideanSpace ℝ (Fin 2)) X))]
  rw [hd0, hd1, outerSq_neg, outerSq_smul, outerSq_smul, mul_pow, mul_pow,
    Real.sq_sqrt zero_le_two, smul_smul, smul_smul, ← add_smul]
  congr 1; ring

/-- Concrete 2-point RKHS sample witnessing `counterexample_remark486_strict_upper_at_T1`
with `HasSimpleEigenvalues` and `IsBoundedKernel`. -/
theorem counterexample_remark486_concrete_sample (α : ℝ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H (Fin 2) ℝ) (X Y : Fin 2 → Fin 2),
      let C := empiricalWithinGroupCovOp H X Y
      IsBoundedKernel H 1 ∧
      IsSymmNonnegHS C ∧
      HasSimpleEigenvalues C ∧
      0 < opEigenvalue C 0 * spectralHalfGap C 0 ∧
      empiricalQuantile H 1 α
        (fun _ ↦ calibratedRho η 2 1 (opEigenvalue C) (spectralHalfGap C)) X Y =
        (1 - η)⁻¹ * chiSqQuantile 1 α ∧
      ¬ empiricalQuantile H 1 α
          (fun _ ↦ calibratedRho η 2 1 (opEigenvalue C) (spectralHalfGap C)) X Y <
        (1 - η)⁻¹ * chiSqQuantile 1 α := by
  let _ : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) ℝ := scaledFinRKHS 2 1 zero_lt_one
  let X : Fin 2 → Fin 2 := ![0, 1]
  let Y : Fin 2 → Fin 2 := ![0, 1]
  have hcard : (Finset.univ.filter fun i : Fin 2 ↦ X i = 1).card = 1 := by decide
  have hcovX : empiricalCovOp (EuclideanSpace ℝ (Fin 2)) X =
      (1 / 2 : ℝ) • outerSq (twoPointCovBasis 0) := by
    have h := empiricalCovOp_fin2_eq (by decide : 0 < 2) X
    rw [hcard] at h
    norm_num at h
    exact h
  have hC : empiricalWithinGroupCovOp (EuclideanSpace ℝ (Fin 2)) X Y =
      covOp (EuclideanSpace ℝ (Fin 2)) (twoPointWeightedMeasure (1 / 2)) := by
    rw [empiricalWithinGroupCovOp_balanced (EuclideanSpace ℝ (Fin 2)) (by decide : 0 < 2) X Y]
    change (1 / 2 : ℝ) • empiricalCovOp (EuclideanSpace ℝ (Fin 2)) X +
      (1 / 2 : ℝ) • empiricalCovOp (EuclideanSpace ℝ (Fin 2)) X = _
    rw [hcovX, smul_smul, ← add_smul,
      covOp_twoPointWeighted zero_lt_one (by norm_num) (by norm_num)]
    congr 1; norm_num
  obtain ⟨hsymm, hsimple, h0, _, hgap⟩ :=
    twoPointWeighted_spectral_data zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
  rw [← hC] at hsymm hsimple h0 hgap
  have hpos : 0 < opEigenvalue (empiricalWithinGroupCovOp (EuclideanSpace ℝ (Fin 2)) X Y) 0 *
      spectralHalfGap (empiricalWithinGroupCovOp (EuclideanSpace ℝ (Fin 2)) X Y) 0 := by
    rw [h0, hgap]; norm_num
  obtain ⟨_, _, heq, hnotlt⟩ := counterexample_remark486_strict_upper_at_T1
    (EuclideanSpace ℝ (Fin 2)) (by decide : 0 < 2) α hη0 hη1 X Y hpos
  exact ⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance,
    scaledFinRKHS 2 1 zero_lt_one, X, Y, isBoundedKernel_scaledFinRKHS zero_lt_one,
    hsymm, hsimple, hpos, heq, hnotlt⟩

end Remark486

/-! ### 3. Proposition 2 Constant `c₄` Dependence on `T` -/

section Prop2C4DependsOnT

private noncomputable def twoSignFeatureVec (T : ℕ) :
    Fin T × Bool → EuclideanSpace ℝ (Fin T)
  | (t, b) => (if b then (1 : ℝ) else -1) • EuclideanSpace.basisFun (Fin T) ℝ t

private lemma twoSignCoe_injective (T : ℕ) :
    Function.Injective
      (ContinuousLinearMap.pi fun p : Fin T × Bool ↦ innerSL ℝ (twoSignFeatureVec T p)) := by
  refine (injective_iff_map_eq_zero _).mpr fun f hf ↦ ?_
  refine PiLp.ext fun t ↦ ?_
  have ht : ⟪twoSignFeatureVec T (t, true), f⟫_ℝ = 0 := congrFun hf (t, true)
  simp only [twoSignFeatureVec, ite_true, one_smul, EuclideanSpace.basisFun_inner] at ht
  exact ht

@[instance_reducible]
private noncomputable def twoSignRKHS (T : ℕ) :
    RKHS ℝ (EuclideanSpace ℝ (Fin T)) (Fin T × Bool) ℝ where
  coeCLM := ContinuousLinearMap.pi fun p : Fin T × Bool ↦ innerSL ℝ (twoSignFeatureVec T p)
  coeCLM_injective := twoSignCoe_injective T

private lemma twoSign_featureMap_eq {T : ℕ} (p : Fin T × Bool) :
    let _ : RKHS ℝ (EuclideanSpace ℝ (Fin T)) (Fin T × Bool) ℝ := twoSignRKHS T
    featureMap (EuclideanSpace ℝ (Fin T)) p = twoSignFeatureVec T p := by
  let _ : RKHS ℝ (EuclideanSpace ℝ (Fin T)) (Fin T × Bool) ℝ := twoSignRKHS T
  refine ext_inner_left ℝ fun f ↦ ?_
  rw [inner_featureMap_right]
  change (ContinuousLinearMap.pi fun q ↦ innerSL ℝ (twoSignFeatureVec T q)) f p =
    ⟪f, twoSignFeatureVec T p⟫_ℝ
  rw [ContinuousLinearMap.pi_apply]
  simp [real_inner_comm]

private lemma sum_fin_sub_cast (T : ℕ) :
    ∑ t : Fin T, ((T : ℝ) - (t.1 : ℝ)) = (T : ℝ) * ((T : ℝ) + 1) / 2 := by
  induction T with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have hsub : ∑ t : Fin m, (((m + 1 : ℕ) : ℝ) - ((t.castSucc : Fin (m + 1)).1 : ℝ)) =
          (∑ t : Fin m, ((m : ℝ) - (t.1 : ℝ))) + (m : ℝ) := by
        have hstep : ∑ t : Fin m, (((m + 1 : ℕ) : ℝ) - ((t.castSucc : Fin (m + 1)).1 : ℝ)) =
            ∑ t : Fin m, (((m : ℝ) - (t.1 : ℝ)) + 1) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp only [Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
          ring
        rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
      simp only [Fin.val_last, Nat.cast_add, Nat.cast_one] at hsub ⊢
      rw [hsub, ih]
      ring

private noncomputable def linWeight (T : ℕ) (t : Fin T) : ℝ :=
  2 * ((T : ℝ) - (t.1 : ℝ)) / ((T : ℝ) * ((T : ℝ) + 1))

private noncomputable def twoSignMeasure (T : ℕ) : Measure (Fin T × Bool) :=
  ∑ t : Fin T, ENNReal.ofReal (linWeight T t / 2) •
    (Measure.dirac (t, true) + Measure.dirac (t, false))

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma linWeight_pos {T : ℕ} (t : Fin T) : 0 < linWeight T t := by
  have hT : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr t.pos
  have hnum : 0 < (T : ℝ) - (t.1 : ℝ) := by
    have : (t.1 : ℝ) < (T : ℝ) := by exact_mod_cast t.2
    linarith
  dsimp [linWeight]
  positivity

private lemma sum_linWeight {T : ℕ} (hT : 0 < T) : ∑ t : Fin T, linWeight T t = 1 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hD : (T : ℝ) * ((T : ℝ) + 1) ≠ 0 := by positivity
  simp only [linWeight, ← Finset.sum_div, ← Finset.mul_sum, sum_fin_sub_cast]
  field_simp [hD]

private lemma isProbabilityMeasure_twoSignMeasure {T : ℕ} (hT : 0 < T) :
    IsProbabilityMeasure (twoSignMeasure T) := by
  refine ⟨?_⟩
  rw [twoSignMeasure, finset_sum_measure_apply]
  have hterm : ∀ t : Fin T,
      (ENNReal.ofReal (linWeight T t / 2) •
        (Measure.dirac (t, true) + Measure.dirac (t, false))) Set.univ =
        ENNReal.ofReal (linWeight T t) := fun t ↦ by
    simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      one_add_one_eq_two]
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (div_nonneg (linWeight_pos t).le zero_le_two),
      div_mul_cancel₀ _ two_ne_zero]
  simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ (linWeight_pos t).le),
    sum_linWeight hT, ENNReal.ofReal_one]

private lemma twoSign_integral_eq {T : ℕ} (hT : 0 < T) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (g : Fin T × Bool → E) :
    ∫ p, g p ∂twoSignMeasure T =
      ∑ t : Fin T, (linWeight T t / 2) • (g (t, true) + g (t, false)) := by
  have hprob := isProbabilityMeasure_twoSignMeasure hT
  rw [MeasureTheory.integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t₀ _ ↦ ?_
  have hpt : ∀ b₀ : Bool, (twoSignMeasure T).real {(t₀, b₀)} = linWeight T t₀ / 2 := fun b₀ ↦ by
    rw [measureReal_def, twoSignMeasure, finset_sum_measure_apply]
    have hterm : ∀ t : Fin T,
        (ENNReal.ofReal (linWeight T t / 2) •
          (Measure.dirac (t, true) + Measure.dirac (t, false))) {(t₀, b₀)} =
          if t = t₀ then ENNReal.ofReal (linWeight T t₀ / 2) else 0 := fun t ↦ by
      simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
        Measure.dirac_apply' _ (MeasurableSet.singleton _), smul_eq_mul]
      by_cases htt : t = t₀
      · subst htt
        cases b₀ <;> simp
      · simp [htt]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ENNReal.toReal_ofReal (div_nonneg (linWeight_pos t₀).le zero_le_two)]
  rw [Fintype.sum_bool, hpt true, hpt false, smul_add]

private lemma twoSign_spectral_data {T : ℕ} (hT : 0 < T) :
    let _ : RKHS ℝ (EuclideanSpace ℝ (Fin T)) (Fin T × Bool) ℝ := twoSignRKHS T
    let C := covOp (EuclideanSpace ℝ (Fin T)) (twoSignMeasure T)
    IsSymmNonnegHS C ∧ HasSimpleEigenvalues C ∧
      (∀ t : ℕ, opEigenvalue C t =
        if h : t < T then linWeight T ⟨t, h⟩ else 0) ∧
      (∀ t < T, spectralHalfGap C t = 1 / ((T : ℝ) * ((T : ℝ) + 1))) := by
  dsimp only
  let _ : RKHS ℝ (EuclideanSpace ℝ (Fin T)) (Fin T × Bool) ℝ := twoSignRKHS T
  let e := EuclideanSpace.basisFun (Fin T) ℝ
  have hmean : meanEmbedding (EuclideanSpace ℝ (Fin T)) (twoSignMeasure T) = 0 := by
    rw [meanEmbedding_def, twoSign_integral_eq hT]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [twoSign_featureMap_eq, twoSign_featureMap_eq]
    simp [twoSignFeatureVec]
  have hcov : covOp (EuclideanSpace ℝ (Fin T)) (twoSignMeasure T) =
      ∑ t : Fin T, linWeight T t • outerSq (e t) := by
    rw [covOp_def, twoSign_integral_eq hT]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [twoSign_featureMap_eq, twoSign_featureMap_eq, hmean, sub_zero, sub_zero]
    simp only [twoSignFeatureVec, ite_true, Bool.false_eq_true, ite_false, one_smul, neg_smul,
      outerSq_neg, ← two_smul ℝ, smul_smul]
    congr 1; ring
  let C := covOp (EuclideanSpace ℝ (Fin T)) (twoSignMeasure T)
  have hsymm : IsSymmNonnegHS C := by
    rw [show C = ∑ t : Fin T, linWeight T t • outerSq (e t) from hcov]
    exact isSymmNonnegHS_sum_outerSq Finset.univ (linWeight T)
      (fun t _ ↦ (linWeight_pos t).le) e
  have hCb : ∀ t : Fin T, C.toContinuousLinearMap (e t) = linWeight T t • e t := fun t ↦ by
    rw [show C = ∑ i : Fin T, linWeight T i • outerSq (e i) from hcov, toContinuousLinearMap_sum,
      sum_apply]
    have horth := orthonormal_iff_ite.mp e.orthonormal
    have hterm : ∀ i : Fin T,
        (linWeight T i • outerSq (e i)).toContinuousLinearMap (e t) =
          if i = t then linWeight T t • e t else 0 := fun i ↦ by
      rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply,
        toContinuousLinearMap_outerSq_apply, horth i t]
      split_ifs with hit
      · subst hit; simp
      · simp
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hant : Antitone (linWeight T) := fun i j hij ↦ by
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hijR : (i.1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hij
    dsimp [linWeight]
    gcongr
  have heig : ∀ t : ℕ, opEigenvalue C t = if h : t < T then linWeight T ⟨t, h⟩ else 0 :=
    opEigenvalue_of_basis_antitone e.toHilbertBasis (fun t ↦ (linWeight_pos t).le) hant
      (fun t ↦ by rw [OrthonormalBasis.coe_toHilbertBasis]; exact hCb t)
  have hsimple : HasSimpleEigenvalues C := by
    rw [hasSimpleEigenvalues_iff]; intro t ht
    rcases lt_or_ge t T with htT | htT
    · by_cases ht1 : t + 1 < T
      · rw [heig (t + 1), dite_eq_left_of_eq_true (eq_true ht1), heig t,
          dite_eq_left_of_eq_true (eq_true htT)]
        have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
        dsimp [linWeight]
        have hlt : (T : ℝ) - ((t + 1 : ℕ) : ℝ) < (T : ℝ) - (t : ℝ) := by
          push_cast; linarith
        gcongr
      · rw [heig (t + 1), dite_eq_right_of_eq_false (eq_false ht1), heig t,
          dite_eq_left_of_eq_true (eq_true htT)]
        exact linWeight_pos ⟨t, htT⟩
    · exact absurd ht (by
        rw [heig t, dite_eq_right_of_eq_false (eq_false (Nat.not_lt.mpr htT))]
        exact lt_irrefl 0)
  have hdiff_eq : ∀ s : ℕ, s < T →
      opEigenvalue C s - opEigenvalue C (s + 1) = 2 / ((T : ℝ) * ((T : ℝ) + 1)) := by
    intro s hs
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hD : (T : ℝ) * ((T : ℝ) + 1) ≠ 0 := by positivity
    by_cases hs1 : s + 1 < T
    · rw [heig s, dite_eq_left_of_eq_true (eq_true hs), heig (s + 1),
        dite_eq_left_of_eq_true (eq_true hs1)]
      dsimp [linWeight]; field_simp [hD]; push_cast; ring
    · have hs_eq : s + 1 = T := by omega
      rw [heig s, dite_eq_left_of_eq_true (eq_true hs), heig (s + 1),
        dite_eq_right_of_eq_false (eq_false hs1), sub_zero]
      dsimp [linWeight]
      have hT_sub : (T : ℝ) - (s : ℝ) = 1 := by
        have : ((s + 1 : ℕ) : ℝ) = (T : ℝ) := by exact_mod_cast hs_eq
        push_cast at this; linarith
      rw [hT_sub, mul_one]
  have hgap : ∀ t < T, spectralHalfGap C t = 1 / ((T : ℝ) * ((T : ℝ) + 1)) := by
    intro t ht
    cases t with
    | zero =>
        rw [spectralHalfGap_def, spectralHalfGapFromSeq_zero, hdiff_eq 0 ht]; ring
    | succ k =>
        rw [spectralHalfGap_def, spectralHalfGapFromSeq_succ,
          hdiff_eq (k + 1) ht, hdiff_eq k (Nat.lt_of_succ_lt ht), min_self]; ring
  exact ⟨hsymm, hsimple, heig, hgap⟩

/-- Counterexample showing that `c₄` in Proposition 2 eq. `(434)` cannot be independent of `T`
when `δ = log (9 T / α)`: for any `c₄ > 0` and `α ∈ (0, 1)`, there exist `T > 0`, `n > 0`, a
bounded RKHS `H`, and a probability measure `P` satisfying `(A₃)` (`HasSimpleEigenvalues`),
`IsBoundedKernel`, `(SP1)`, and `c₄ M_k^2 / √n ≤ λ_t Δ_t` for all `t < T`, while `(SP2)` fails
(`¬ EigenvalueCondition`). -/
theorem counterexample_prop2_c4_depends_on_T
    {c₄ α : ℝ} (hc₄ : 0 < c₄) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ (T n : ℕ) (Z : Type) (_ : MeasurableSpace Z) (H : Type)
      (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H Z ℝ) (P : Measure Z),
      0 < T ∧ 0 < n ∧ IsProbabilityMeasure P ∧ StronglyMeasurable (featureMap H) ∧
      IsBoundedKernel H 1 ∧
      let C := covOp H P
      let δ := Real.log (9 * (T : ℝ) / α)
      IsSymmNonnegHS C ∧ HasSimpleEigenvalues C ∧
        SpectralGapCondition n T 1 δ (spectralHalfGap C) ∧
        (∀ t < T, c₄ * (1 : ℝ) ^ 2 / √(n : ℝ) ≤ opEigenvalue C t * spectralHalfGap C t) ∧
        ¬ EigenvalueCondition n T 1 δ (opEigenvalue C) (spectralHalfGap C) := by
  have hlog_inf : Tendsto (fun T : ℕ ↦ Real.log (9 * (T : ℝ) / α)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 9)).atTop_div_const
        hα0)
  have hsqrt_inf : Tendsto (fun T : ℕ ↦ 9 * √2 * √(Real.log (9 * (T : ℝ) / α))) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp hlog_inf).const_mul_atTop (by positivity)
  have hev : ∀ᶠ T : ℕ in atTop,
      4 ≤ T ∧ 1 ≤ Real.log (9 * (T : ℝ) / α) ∧
        c₄ ≤ 9 * √2 * √(Real.log (9 * (T : ℝ) / α)) :=
    (eventually_ge_atTop 4).and
      ((hlog_inf.eventually (eventually_ge_atTop (1 : ℝ))).and
        (hsqrt_inf.eventually (eventually_ge_atTop c₄)))
  obtain ⟨T, hT4, hδ1, hc₄_le⟩ := hev.exists
  have hT_pos : 0 < T := by omega
  obtain ⟨δ, hδ_eq⟩ : ∃ δ : ℝ, δ = Real.log (9 * (T : ℝ) / α) := ⟨_, rfl⟩
  rw [← hδ_eq] at hδ1 hc₄_le
  have hδ_pos : 0 < δ := by linarith
  have hsqrtδ_ge : 1 ≤ √δ := Real.le_sqrt_of_sq_le (by linarith : (1 : ℝ) ^ 2 ≤ δ)
  obtain ⟨D, hD_eq⟩ : ∃ D : ℝ, D = (T : ℝ) * ((T : ℝ) + 1) := ⟨_, rfl⟩
  have hTR : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT4
  have hD_ge : 20 ≤ D := by rw [hD_eq]; nlinarith
  have hD_pos : 0 < D := by linarith
  obtain ⟨u, hu_eq⟩ : ∃ u : ℝ, u = 6 * √2 * D ^ 2 * √δ := ⟨_, rfl⟩
  have hsqrt2_gt : (1.4 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2_lt : √2 < (1.42 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hu_ge : 3000 ≤ u := by
    have h1 : (6 * (1.4 : ℝ)) * (20 : ℝ) ^ 2 * 1 ≤ 6 * √2 * D ^ 2 * √δ := by gcongr
    linarith [hu_eq]
  obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, n = Nat.floor (u ^ 2) := ⟨Nat.floor (u ^ 2), rfl⟩
  have hu_sq_ge : (9000000 : ℝ) ≤ u ^ 2 := by nlinarith [hu_ge]
  have hn_ge2 : 2 ≤ n := by
    rw [hn_eq]
    refine Nat.le_floor ?_
    push_cast
    linarith
  have hn_pos : 0 < n := by omega
  have hn_le_u2 : (n : ℝ) ≤ u ^ 2 := by rw [hn_eq]; exact Nat.floor_le (by positivity)
  have hu2_lt_n1 : u ^ 2 < (n : ℝ) + 1 := by rw [hn_eq]; exact Nat.lt_floor_add_one (u ^ 2)
  have hsqrtn_le : √(n : ℝ) ≤ u := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, hn_le_u2⟩
  have hsqrtn_ge : (3 / 4 : ℝ) * u ≤ √(n : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [hu_ge, hu2_lt_n1]
  have hsqrtn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  let _ : RKHS ℝ (EuclideanSpace ℝ (Fin T)) (Fin T × Bool) ℝ := twoSignRKHS T
  have hsm : StronglyMeasurable (featureMap (EuclideanSpace ℝ (Fin T))) :=
    continuous_of_discreteTopology.stronglyMeasurable
  have hbd : IsBoundedKernel (EuclideanSpace ℝ (Fin T)) 1 := by
    refine (isBoundedKernel_iff _).mpr ⟨zero_le_one, fun p ↦ ?_⟩
    rw [← norm_featureMap_sq, twoSign_featureMap_eq]
    rcases p with ⟨t, b⟩
    dsimp [twoSignFeatureVec]
    rw [norm_smul, (EuclideanSpace.basisFun (Fin T) ℝ).orthonormal.1 t, mul_one]
    cases b <;> norm_num
  have hprob := isProbabilityMeasure_twoSignMeasure hT_pos
  obtain ⟨hsymm, hsimple, heig, hgap⟩ := twoSign_spectral_data hT_pos
  let C := covOp (EuclideanSpace ℝ (Fin T)) (twoSignMeasure T)
  have hgapD : ∀ t < T, spectralHalfGap C t = 1 / D := fun t ht ↦ by
    rw [hgap t ht, hD_eq]
  have hsp1 : SpectralGapCondition n T 1 δ (spectralHalfGap C) := by
    rw [spectralGapCondition_iff]
    intro t ht
    rw [hgapD t ht]
    have h12 : 12 * (1 : ℝ) / √(n : ℝ) ≤ 8 / (3 * √2 * D ^ 2 * √δ) := by
      have hdiv : 12 / √(n : ℝ) ≤ 12 / ((3 / 4 : ℝ) * u) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrtn_ge
      rw [mul_one]
      refine hdiv.trans_eq ?_
      rw [hu_eq]
      have hs2 : √2 ≠ 0 := by positivity
      have hsδ : √δ ≠ 0 := by positivity
      field_simp [hs2, hsδ, hD_pos.ne']
      norm_num
    have hfac : 1 + √(δ / 2) ≤ (1 + 1 / √2) * √δ := by
      rw [Real.sqrt_div hδ_pos.le 2]
      calc 1 + √δ / √2 ≤ √δ + √δ / √2 := by linarith [hsqrtδ_ge]
        _ = (1 + 1 / √2) * √δ := by ring
    have hprod_eq : (8 / (3 * √2 * D ^ 2 * √δ)) * ((1 + 1 / √2) * √δ) =
        (4 * √2 + 4) / (3 * D ^ 2) := by
      have hs2 : √2 ≠ 0 := by positivity
      have hsδ : √δ ≠ 0 := by positivity
      have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
      field_simp [hs2, hsδ, hD_pos.ne']
      nlinarith [hsq2]
    have hlt_D : (4 * √2 + 4) / (3 * D ^ 2) < 1 / D := by
      rw [div_lt_div_iff₀ (by positivity) hD_pos]
      nlinarith [hsqrt2_lt, hD_ge]
    calc (12 * (1 : ℝ) / √(n : ℝ)) * (1 + √(δ / 2))
        ≤ (8 / (3 * √2 * D ^ 2 * √δ)) * ((1 + 1 / √2) * √δ) :=
          mul_le_mul h12 hfac (by positivity) (by positivity)
      _ = (4 * √2 + 4) / (3 * D ^ 2) := hprod_eq
      _ < 1 / D := hlt_D
  have hcond_mul : ∀ t < T, c₄ * (1 : ℝ) ^ 2 / √(n : ℝ) ≤
      opEigenvalue C t * spectralHalfGap C t := fun t ht ↦ by
    have hleft : c₄ * (1 : ℝ) ^ 2 / √(n : ℝ) ≤ 2 / D ^ 2 := by
      have h9_pos : 0 < 9 * √2 * √δ := lt_of_lt_of_le hc₄ hc₄_le
      have h1 : c₄ * (1 : ℝ) ^ 2 / √(n : ℝ) ≤ (9 * √2 * √δ) / ((3 / 4 : ℝ) * u) :=
        div_le_div₀ h9_pos.le (by simpa using hc₄_le) (by positivity) hsqrtn_ge
      refine h1.trans_eq ?_
      rw [hu_eq]
      have hs2 : √2 ≠ 0 := by positivity
      have hsδ : √δ ≠ 0 := by positivity
      field_simp [hs2, hsδ, hD_pos.ne']
      norm_num
    have hlam_lb : 2 / D ≤ opEigenvalue C t := by
      rw [heig t, dite_eq_left_of_eq_true (eq_true ht)]
      dsimp [linWeight]
      rw [← hD_eq]
      have ht1 : (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast ht
      gcongr
      linarith
    have hright : 2 / D ^ 2 ≤ opEigenvalue C t * spectralHalfGap C t := by
      rw [hgapD t ht]
      calc 2 / D ^ 2 = (2 / D) * (1 / D) := by ring
        _ ≤ opEigenvalue C t * (1 / D) := by gcongr
    exact hleft.trans hright
  have hnot_sp2 : ¬ EigenvalueCondition n T 1 δ (opEigenvalue C) (spectralHalfGap C) := by
    rw [eigenvalueCondition_iff]
    push Not
    refine ⟨T - 1, Nat.sub_lt hT_pos Nat.one_pos, ?_⟩
    have ht : T - 1 < T := Nat.sub_lt hT_pos Nat.one_pos
    have hlam_eq : opEigenvalue C (T - 1) = 2 / D := by
      rw [heig (T - 1), dite_eq_left_of_eq_true (eq_true ht)]
      dsimp [linWeight]
      rw [← hD_eq]
      have hsub : (T : ℝ) - ((T - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
        ring
      rw [hsub, mul_one]
    have hk1_lb : 2 / D ≤ quantileTermK1 n 1 δ (spectralHalfGap C (T - 1)) := by
      rw [hgapD (T - 1) ht, quantileTermK1_def]
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
      have hratio : (1 / 2 : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ) :=
        (le_div_iff₀ (by linarith)).mpr (by linarith)
      have hsq : 1 ≤ 4 * (((n : ℝ) - 1) / (n : ℝ)) ^ 2 := by nlinarith
      have hmid : 1 / √(n : ℝ) ≤
          √2 * (1 + √(2 * δ)) / (n : ℝ) + (4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2 := by
        have hpos1 : 0 ≤ √2 * (1 + √(2 * δ)) / (n : ℝ) := by positivity
        calc 1 / √(n : ℝ) = (1 / √(n : ℝ)) * 1 := (mul_one _).symm
          _ ≤ (1 / √(n : ℝ)) * (4 * (((n : ℝ) - 1) / (n : ℝ)) ^ 2) := by gcongr
          _ = (4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2 := by ring
          _ ≤ _ := le_add_of_nonneg_left hpos1
      have ht1_nn : 0 ≤ 4 * (1 : ℝ) * (1 + 2 * (((n : ℝ) - 1) / (n : ℝ))) * √(δ / (n : ℝ)) := by
        have : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := by positivity
        positivity
      have ht3_nn : 0 ≤ (2 * (1 : ℝ) / (n : ℝ)) * (2 + √δ) ^ 2 := by positivity
      have hprod_lb : (24 * (1 : ℝ) ^ 2 / (1 / D)) * (1 / √(n : ℝ)) * √(δ / 2) ≤
          (24 * (1 : ℝ) ^ 2 / (1 / D)) *
            (√2 * (1 + √(2 * δ)) / (n : ℝ) + (4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2) *
            (1 + √(δ / 2)) := by
        have h1 : (1 / √(n : ℝ)) * √(δ / 2) ≤
            (√2 * (1 + √(2 * δ)) / (n : ℝ) + (4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2) *
              (1 + √(δ / 2)) :=
          mul_le_mul hmid (by linarith) (by positivity) (by positivity)
        calc (24 * (1 : ℝ) ^ 2 / (1 / D)) * (1 / √(n : ℝ)) * √(δ / 2)
            = (24 * (1 : ℝ) ^ 2 / (1 / D)) * ((1 / √(n : ℝ)) * √(δ / 2)) := by ring
          _ ≤ (24 * (1 : ℝ) ^ 2 / (1 / D)) *
                ((√2 * (1 + √(2 * δ)) / (n : ℝ) +
                  (4 / √(n : ℝ)) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2) * (1 + √(δ / 2))) := by gcongr
          _ = _ := by ring
      have hleft : 2 / D ≤ (24 * (1 : ℝ) ^ 2 / (1 / D)) * (1 / √(n : ℝ)) * √(δ / 2) := by
        have h2d : 2 / D = (24 * (1 : ℝ) ^ 2 / (1 / D)) * (1 / u) * √(δ / 2) := by
          rw [hu_eq, Real.sqrt_div hδ_pos.le 2]
          have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
          have hsδ : √δ ≠ 0 := by positivity
          calc 2 / D = (24 * D) * (1 / (6 * √2 * D ^ 2 * √δ)) * (√δ / √2) * (√2 * √2 / 2) := by
                field_simp [hsδ, hD_pos.ne']
                ring
            _ = (24 * (1 : ℝ) ^ 2 / (1 / D)) * (1 / (6 * √2 * D ^ 2 * √δ)) * (√δ / √2) := by
                rw [hsq2]; field_simp [hD_pos.ne']
        rw [h2d]
        have hinv_le : 1 / u ≤ 1 / √(n : ℝ) :=
          div_le_div_of_nonneg_left zero_le_one hsqrtn_pos hsqrtn_le
        gcongr
      linarith
    linarith [hlam_eq, hk1_lb]
  rw [hδ_eq] at hsp1 hnot_sp2
  exact ⟨T, n, Fin T × Bool, inferInstance, EuclideanSpace ℝ (Fin T), inferInstance,
    inferInstance, inferInstance, twoSignRKHS T, twoSignMeasure T, hT_pos, hn_pos, hprob,
    hsm, hbd, hsymm, hsimple, hsp1, hcond_mul, hnot_sp2⟩

end Prop2C4DependsOnT

/-! ### 4. Proposition 2 Eq. `(440)` Failure for `n`-Independent `ρ` -/

section Prop2NIndependentRho

private lemma chiSqQuantile_one_le_of_alpha :
    chiSqQuantile 1 (1 - 1 / 100000) ≤ (13 / 10 ^ 6) ^ 2 := by
  let α : ℝ := 1 - 1 / 100000
  let r : ℝ := 13 / 10 ^ 6
  rw [chiSqQuantile_def, Nat.cast_one,
    Measure.quantile_le_iff (TauCeti.Probability.chiSquaredMeasure 1) (by norm_num) (by norm_num),
    ← TauCeti.Probability.gaussianReal_map_sq,
    Measure.cdf_map _ _ (by fun_prop)]
  have hpre : (fun y : ℝ ↦ y ^ 2) ⁻¹' Set.Iic (r ^ 2) = Set.Icc (-r) r := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Icc]
    constructor
    · intro hy
      have hr : 0 ≤ r := by dsimp [r]; norm_num
      exact abs_le.mp (by rw [← Real.sqrt_sq hr]; exact Real.abs_le_sqrt hy)
    · intro hy
      exact sq_le_sq' hy.1 hy.2
  rw [hpre, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Icc (-r) r),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
      fun _ _ ↦ gaussianPDFReal_nonneg 0 1 _)]
  let c : ℝ := (√(2 * (3.15 : ℝ)))⁻¹ * (1 - r ^ 2 / 2)
  have hc_le : ∀ x ∈ Set.Icc (-r) r, c ≤ gaussianPDFReal 0 1 x := fun x hx ↦ by
    rw [gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    have hpi : √(2 * Real.pi) ≤ √(2 * (3.15 : ℝ)) :=
      Real.sqrt_le_sqrt (by linarith [Real.pi_lt_d2])
    have hinv : (√(2 * (3.15 : ℝ)))⁻¹ ≤ (√(2 * Real.pi))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)) hpi
    have hx_sq : x ^ 2 ≤ r ^ 2 := sq_le_sq' hx.1 hx.2
    have hexp : 1 - r ^ 2 / 2 ≤ Real.exp (-x ^ 2 / 2) := by
      have h1 : -r ^ 2 / 2 + 1 ≤ Real.exp (-r ^ 2 / 2) := Real.add_one_le_exp (-r ^ 2 / 2)
      have h2 : Real.exp (-r ^ 2 / 2) ≤ Real.exp (-x ^ 2 / 2) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hx_sq) zero_le_two)
      linarith
    have h2_nn : 0 ≤ 1 - r ^ 2 / 2 := by dsimp [r]; norm_num
    exact mul_le_mul hinv hexp h2_nn (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hint_c : IntegrableOn (fun _ : ℝ ↦ c) (Set.Icc (-r) r) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hint_g : IntegrableOn (gaussianPDFReal 0 1) (Set.Icc (-r) r) volume :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hmono : ∫ _ in Set.Icc (-r) r, c ≤ ∫ x in Set.Icc (-r) r, gaussianPDFReal 0 1 x :=
    setIntegral_mono_on hint_c hint_g measurableSet_Icc hc_le
  have hconst_int : ∫ _ in Set.Icc (-r) r, c = (2 * r) * c := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by dsimp [r]; norm_num)]
    ring
  rw [hconst_int] at hmono
  have hsqrt_lt : √(2 * (3.15 : ℝ)) < (2.52 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hinv_gt : (2.52 : ℝ)⁻¹ < (√(2 * (3.15 : ℝ)))⁻¹ :=
    inv_strictAnti₀ (Real.sqrt_pos.mpr (by norm_num)) hsqrt_lt
  have hnum : 1 - (1 - 1 / 100000) ≤ (2 * r) * ((2.52 : ℝ)⁻¹ * (1 - r ^ 2 / 2)) := by
    dsimp [r]; norm_num
  have hc_lb : (2.52 : ℝ)⁻¹ * (1 - r ^ 2 / 2) ≤ c := by
    dsimp [c]
    exact mul_le_mul_of_nonneg_right hinv_gt.le (by dsimp [r]; norm_num)
  have h2r_nn : 0 ≤ 2 * r := by dsimp [r]; norm_num
  exact hnum.trans ((mul_le_mul_of_nonneg_left hc_lb h2r_nn).trans hmono)

private lemma card_filter_count_eq_choose (n k : ℕ) :
    (Finset.univ.filter fun X : Fin n → Fin 2 ↦
      (Finset.univ.filter fun i : Fin n ↦ X i = 1).card = k).card = n.choose k := by
  let count : (Fin n → Fin 2) → ℕ := fun X ↦ (Finset.univ.filter fun i : Fin n ↦ X i = 1).card
  let A : Finset (Fin n → Fin 2) := Finset.univ.filter fun X ↦ count X = k
  let B : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  have hbij : A.card = B.card := by
    refine Finset.card_bij (fun X _ ↦ Finset.univ.filter fun i : Fin n ↦ X i = 1)
      (fun X hX ↦ ?_) (fun X₁ hX₁ X₂ hX₂ heq ↦ ?_) (fun s hs ↦ ?_)
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hX).2⟩
    · ext i
      have hi : (i ∈ Finset.univ.filter fun j : Fin n ↦ X₁ j = 1) ↔
          (i ∈ Finset.univ.filter fun j : Fin n ↦ X₂ j = 1) := by rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases fin_two_cases (X₁ i) with h1 | h1 <;>
        rcases fin_two_cases (X₂ i) with h2 | h2 <;> simp_all
    · refine ⟨fun i ↦ if i ∈ s then 1 else 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have heq : (Finset.univ.filter fun i : Fin n ↦ (if i ∈ s then (1 : Fin 2) else 0) = 1) =
            s := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with his <;> simp [his]
        dsimp only [count]
        rw [heq]
        exact (Finset.mem_powersetCard.mp hs).2
      · ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with his <;> simp [his]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_pair_same_count (n : ℕ) :
    (Finset.univ.filter fun p : (Fin n → Fin 2) × (Fin n → Fin 2) ↦
      (Finset.univ.filter fun i : Fin n ↦ p.1 i = 1).card =
        (Finset.univ.filter fun i : Fin n ↦ p.2 i = 1).card).card = n.centralBinom := by
  let count : (Fin n → Fin 2) → ℕ := fun X ↦ (Finset.univ.filter fun i : Fin n ↦ X i = 1).card
  let S : Finset ((Fin n → Fin 2) × (Fin n → Fin 2)) :=
    Finset.univ.filter fun p ↦ count p.1 = count p.2
  have hmaps : Set.MapsTo (fun p : (Fin n → Fin 2) × (Fin n → Fin 2) ↦ count p.1)
      (S : Set _) (Finset.range (n + 1) : Set ℕ) := fun p _ ↦ by
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hfib : S.card = ∑ k ∈ Finset.range (n + 1),
      (S.filter fun p ↦ count p.1 = k).card :=
    Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.range (n + 1)) hmaps
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (S.filter fun p ↦ count p.1 = k).card = n.choose k ^ 2 := fun k _ ↦ by
    let Ak : Finset (Fin n → Fin 2) := Finset.univ.filter fun X ↦ count X = k
    have heq : S.filter (fun p ↦ count p.1 = k) = Ak ×ˢ Ak := by
      ext ⟨X, Y⟩
      simp only [S, Ak, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
      constructor
      · rintro ⟨hxy, hxk⟩; exact ⟨hxk, hxy.symm.trans hxk⟩
      · rintro ⟨hxk, hyk⟩; exact ⟨hxk.trans hyk.symm, hxk⟩
    rw [heq, Finset.card_product, card_filter_count_eq_choose n k, sq]
  rw [hfib, Finset.sum_congr rfl hterm, Nat.sum_range_choose_sq,
    Nat.centralBinom_eq_two_mul_choose]

private lemma twoSampleMeasure_half_finset_real {n : ℕ}
    (S : Finset ((Fin n → Fin 2) × (Fin n → Fin 2))) :
    (twoSampleMeasure (twoPointWeightedMeasure (1 / 2))
      (twoPointWeightedMeasure (1 / 2)) n n).real (S : Set _) =
      (S.card : ℝ) * (1 / 4 : ℝ) ^ n := by
  let P := twoPointWeightedMeasure (1 / 2)
  have hprobP : IsProbabilityMeasure P :=
    isProbabilityMeasure_twoPointWeighted (by norm_num) (by norm_num)
  have hP : ∀ z : Fin 2, P {z} = (2 : ℝ≥0∞)⁻¹ := fun z ↦ by
    have h12 : ENNReal.ofReal (2⁻¹ : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    have hsub : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
    dsimp [P]
    rw [twoPointWeightedMeasure_def]
    fin_cases z <;> simp [Measure.dirac_apply' _ (MeasurableSet.singleton _), hsub, h12]
  have hpt : ∀ p : (Fin n → Fin 2) × (Fin n → Fin 2),
      (twoSampleMeasure P P n n).real {p} = (1 / 4 : ℝ) ^ n := fun p ↦ by
    have hprod : ({p} : Set ((Fin n → Fin 2) × (Fin n → Fin 2))) =
        ({p.1} : Set (Fin n → Fin 2)) ×ˢ ({p.2} : Set (Fin n → Fin 2)) := by
      ext ⟨x, y⟩
      simp [Prod.ext_iff]
    rw [measureReal_def, twoSampleMeasure_def, hprod, Measure.prod_prod,
      sampleMeasure_def, Measure.pi_singleton, Measure.pi_singleton]
    simp_rw [hP, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← mul_pow]
    norm_num
  rw [measureReal_def,
    ← MeasureTheory.sum_measure_singleton (μ := twoSampleMeasure P P n n) (s := S),
    ENNReal.toReal_sum (fun p _ ↦ measure_ne_top _ _)]
  simp_rw [← measureReal_def, hpt, Finset.sum_const, nsmul_eq_mul]

private lemma stNormalizedMMD_fin2_ge_two_div {n : ℕ} (hn : 0 < n) (X Y : Fin n → Fin 2)
    (hne : (Finset.univ.filter fun i : Fin n ↦ X i = 1).card ≠
      (Finset.univ.filter fun i : Fin n ↦ Y i = 1).card)
    (hnondeg : ¬ (((Finset.univ.filter fun i : Fin n ↦ X i = 1).card = 0 ∧
        (Finset.univ.filter fun i : Fin n ↦ Y i = 1).card = n) ∨
      ((Finset.univ.filter fun i : Fin n ↦ X i = 1).card = n ∧
        (Finset.univ.filter fun i : Fin n ↦ Y i = 1).card = 0))) :
    let _ : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) ℝ := scaledFinRKHS 2 1 zero_lt_one
    (2 : ℝ) / (n : ℝ) ≤ stNormalizedMMD (EuclideanSpace ℝ (Fin 2)) 1 X Y := by
  dsimp only
  let _ : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) ℝ := scaledFinRKHS 2 1 zero_lt_one
  let cX := (Finset.univ.filter fun i : Fin n ↦ X i = 1).card
  let cY := (Finset.univ.filter fun i : Fin n ↦ Y i = 1).card
  let pX : ℝ := (cX : ℝ) / (n : ℝ)
  let pY : ℝ := (cY : ℝ) / (n : ℝ)
  have hcX_le : cX ≤ n := (Finset.card_filter_le _ _).trans (by simp)
  have hcY_le : cY ≤ n := (Finset.card_filter_le _ _).trans (by simp)
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpX_01 : 0 ≤ pX ∧ pX ≤ 1 :=
    ⟨by positivity, (div_le_one hnR).mpr (by exact_mod_cast hcX_le)⟩
  have hpY_01 : 0 ≤ pY ∧ pY ≤ 1 :=
    ⟨by positivity, (div_le_one hnR).mpr (by exact_mod_cast hcY_le)⟩
  have hvar_X_nn : 0 ≤ pX * (1 - pX) := mul_nonneg hpX_01.1 (sub_nonneg.mpr hpX_01.2)
  have hvar_Y_nn : 0 ≤ pY * (1 - pY) := mul_nonneg hpY_01.1 (sub_nonneg.mpr hpY_01.2)
  have hv_pos : 0 < pX * (1 - pX) + pY * (1 - pY) := by
    have hnot : (0 < cX ∧ cX < n) ∨ (0 < cY ∧ cY < n) := by omega
    rcases hnot with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hpX0 : 0 < pX := div_pos (Nat.cast_pos.mpr h1) hnR
      have hpX1 : pX < 1 := (div_lt_one hnR).mpr (by exact_mod_cast h2)
      linarith [mul_pos hpX0 (sub_pos.mpr hpX1)]
    · have hpY0 : 0 < pY := div_pos (Nat.cast_pos.mpr h1) hnR
      have hpY1 : pY < 1 := (div_lt_one hnR).mpr (by exact_mod_cast h2)
      linarith [mul_pos hpY0 (sub_pos.mpr hpY1)]
  let vHat : ℝ := pX * (1 - pX) + pY * (1 - pY)
  have hv_le : vHat ≤ 1 / 2 := by
    have hx : pX * (1 - pX) ≤ 1 / 4 := by nlinarith [sq_nonneg (pX - 1 / 2)]
    have hy : pY * (1 - pY) ≤ 1 / 4 := by nlinarith [sq_nonneg (pY - 1 / 2)]
    linarith
  let C := empiricalWithinGroupCovOp (EuclideanSpace ℝ (Fin 2)) X Y
  have hC_eq : C = vHat • outerSq (twoPointCovBasis 0) := by
    dsimp [C]
    rw [empiricalWithinGroupCovOp_balanced (EuclideanSpace ℝ (Fin 2)) hn X Y,
      empiricalCovOp_fin2_eq hn X, empiricalCovOp_fin2_eq hn Y, smul_smul, smul_smul, ← add_smul]
    congr 1; dsimp [vHat, pX, pY]; ring
  have hCb : ∀ i : Fin 2, C.toContinuousLinearMap (twoPointCovBasis i) =
      (![vHat, 0] : Fin 2 → ℝ) i • twoPointCovBasis i := fun i ↦ by
    rw [hC_eq, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply,
      toContinuousLinearMap_outerSq_apply]
    fin_cases i <;> dsimp
    · rw [real_inner_self_eq_norm_sq, twoPointCovBasis.orthonormal.1 0, one_pow, one_smul]
    · rw [twoPointCovBasis.orthonormal.2 (by decide), zero_smul, smul_zero, zero_smul]
  have heig : ∀ t : ℕ, opEigenvalue C t =
      if h : t < 2 then (![vHat, 0] : Fin 2 → ℝ) ⟨t, h⟩ else 0 :=
    opEigenvalue_of_basis_antitone twoPointCovBasis
      (fun i ↦ by fin_cases i <;> [exact hv_pos.le; exact le_rfl])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all; linarith) hCb
  have heig0 : opEigenvalue C 0 = vHat := by simp [heig]
  have hCsymm : IsSymmNonnegHS C :=
    isSymmNonnegHS_empiricalWithinGroupCovOp (EuclideanSpace ℝ (Fin 2)) X Y
  obtain ⟨hf_norm, hf_eig⟩ := opEigenvec_spec hCsymm (by rw [heig0]; exact hv_pos)
  rw [heig0, hC_eq, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply,
    toContinuousLinearMap_outerSq_apply, smul_smul] at hf_eig
  have hf_eq : opEigenvec C 0 = ⟪twoPointCovBasis 0, opEigenvec C 0⟫_ℝ • twoPointCovBasis 0 := by
    have h := congrArg (fun x ↦ vHat⁻¹ • x) hf_eig.symm
    rw [← hC_eq, smul_smul, smul_smul, inv_mul_cancel₀ hv_pos.ne', one_smul, ← mul_assoc,
      inv_mul_cancel₀ hv_pos.ne', one_mul] at h
    exact h
  have hf_coeff_sq : ⟪twoPointCovBasis 0, opEigenvec C 0⟫_ℝ ^ 2 = 1 := by
    have h1 := hf_norm
    rw [hf_eq, norm_smul, twoPointCovBasis.orthonormal.1 0, mul_one, Real.norm_eq_abs] at h1
    rw [← sq_abs, h1, one_pow]
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hdiff_mean : empiricalMeanEmbedding (EuclideanSpace ℝ (Fin 2)) X -
        empiricalMeanEmbedding (EuclideanSpace ℝ (Fin 2)) Y =
      -(√2 * (pX - pY)) • twoPointCovBasis 0 := by
    rw [empiricalMeanEmbedding_def, empiricalMeanEmbedding_def,
      fin2_empirical_avg hn X (featureMap (EuclideanSpace ℝ (Fin 2))),
      fin2_empirical_avg hn Y (featureMap (EuclideanSpace ℝ (Fin 2))),
      featureMap_scaledFinRKHS zero_lt_one, featureMap_scaledFinRKHS zero_lt_one,
      Real.sqrt_one, one_smul, one_smul, twoPointCovBasis_zero, smul_smul]
    have hmul : -(√2 * (pX - pY)) * (1 / √2) = -(pX - pY) := by
      have : √2 ≠ 0 := by positivity
      field_simp [this]
    rw [hmul]
    module
  have hinner_sq : ⟪opEigenvec C 0, empiricalMeanEmbedding (EuclideanSpace ℝ (Fin 2)) X -
        empiricalMeanEmbedding (EuclideanSpace ℝ (Fin 2)) Y⟫_ℝ ^ 2 = 2 * (pX - pY) ^ 2 := by
    rw [hdiff_mean, inner_smul_right, mul_pow, neg_sq, mul_pow, Real.sq_sqrt zero_le_two,
      real_inner_comm, hf_coeff_sq, mul_one]
  have hp_diff_sq : (1 : ℝ) / (n : ℝ) ^ 2 ≤ (pX - pY) ^ 2 := by
    have hdiff_abs : (1 : ℝ) ≤ |(cX : ℝ) - (cY : ℝ)| := by
      have hneR : (cX : ℝ) ≠ (cY : ℝ) := by exact_mod_cast hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : cX + 1 ≤ cY := hlt
        have : (cX : ℝ) + 1 ≤ (cY : ℝ) := by exact_mod_cast this
        rw [abs_of_neg (by linarith)]; linarith
      · have : cY + 1 ≤ cX := hgt
        have : (cY : ℝ) + 1 ≤ (cX : ℝ) := by exact_mod_cast this
        rw [abs_of_pos (by linarith)]; linarith
    have hsq1 : (1 : ℝ) ≤ ((cX : ℝ) - (cY : ℝ)) ^ 2 := by
      rw [← sq_abs ((cX : ℝ) - (cY : ℝ))]
      nlinarith
    dsimp [pX, pY]
    rw [← sub_div, div_pow]
    exact div_le_div_of_nonneg_right hsq1 (sq_nonneg _)
  rw [stNormalizedMMD_balanced (EuclideanSpace ℝ (Fin 2)) hn 1 X Y]
  simp only [Finset.range_one, Finset.sum_singleton]
  change (2 : ℝ) / (n : ℝ) ≤ ((n : ℝ) / 2) *
    (⟪opEigenvec C 0, empiricalMeanEmbedding (EuclideanSpace ℝ (Fin 2)) X -
      empiricalMeanEmbedding (EuclideanSpace ℝ (Fin 2)) Y⟫_ℝ ^ 2 / opEigenvalue C 0)
  rw [heig0, hinner_sq]
  have hdiv_le : 2 * ((1 : ℝ) / (n : ℝ) ^ 2) / (1 / 2 : ℝ) ≤ 2 * (pX - pY) ^ 2 / vHat :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hp_diff_sq zero_le_two) hv_pos hv_le
  have hmul_le := mul_le_mul_of_nonneg_left hdiv_le (by positivity : 0 ≤ (n : ℝ) / 2)
  refine (le_of_eq ?_).trans hmul_le
  field_simp [hnR.ne']

private lemma prop2_n_independent_rho_at (n₀ n₁ : ℕ) (hn₀_eq : (n₀ : ℝ) = 5000 ^ 2)
    (hn₁_eq : (n₁ : ℝ) = 100000 ^ 2) (hn₁_ge10 : 10 ≤ n₁) :
    ∃ (T : ℕ) (α : ℝ) (H : Type) (_ : NormedAddCommGroup H)
      (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H) (_ : RKHS ℝ H (Fin 2) ℝ)
      (P : Measure (Fin 2)),
      0 < T ∧ 0 < α ∧ α < 1 ∧
      IsProbabilityMeasure P ∧ StronglyMeasurable (featureMap H) ∧ IsBoundedKernel H 1 ∧
      let C := covOp H P
      let δ := Real.log (9 * (T : ℝ) / α)
      let lam := opEigenvalue C
      let Δ := spectralHalfGap C
      IsSymmNonnegHS C ∧ HasSimpleEigenvalues C ∧ (∀ t < T, 0 < Δ t) ∧
      (∃ m₀ m₁ : ℕ, 0 < m₀ ∧ m₀ < m₁ ∧
        SpectralGapCondition m₀ T 1 δ Δ ∧
        (∀ t < T, (310 * √δ) * (1 : ℝ) ^ 2 / √(m₀ : ℝ) ≤ lam t * Δ t) ∧
        SpectralGapCondition m₁ T 1 δ Δ ∧
        (∀ t < T, (310 * √δ) * (1 : ℝ) ^ 2 / √(m₁ : ℝ) ≤ lam t * Δ t)) ∧
      ∀ ρ : ℕ → ℝ,
        ¬ (∀ n : ℕ, 0 < n →
            SpectralGapCondition n T 1 δ Δ →
            (∀ t < T, (310 * √δ) * (1 : ℝ) ^ 2 / √(n : ℝ) ≤ lam t * Δ t) →
            (∀ t < T, 0 < 1 - ρ t / (√(n : ℝ) * lam t * Δ t)) ∧
            (twoSampleMeasure P P n n).real
              {p | maxCalibratedQuantile n T α ρ lam Δ <
                stNormalizedMMD H T p.1 p.2} ≤ α) := by
  let _ : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) ℝ := scaledFinRKHS 2 1 zero_lt_one
  let α : ℝ := 1 - 1 / 100000
  let P : Measure (Fin 2) := twoPointWeightedMeasure (1 / 2)
  let C := covOp (EuclideanSpace ℝ (Fin 2)) P
  let δ : ℝ := Real.log (9 * ((1 : ℕ) : ℝ) / α)
  let lam := opEigenvalue C
  let Δ := spectralHalfGap C
  have hα0 : 0 < α := by dsimp [α]; norm_num
  have hα1 : α < 1 := by dsimp [α]; norm_num
  have hprob : IsProbabilityMeasure P :=
    isProbabilityMeasure_twoPointWeighted (by norm_num) (by norm_num)
  have hsm := stronglyMeasurable_scaledFinRKHS (d := 2) zero_lt_one
  have hbd := isBoundedKernel_scaledFinRKHS (d := 2) zero_lt_one
  obtain ⟨hsymm, hsimple, hlam0, _, hΔ0⟩ :=
    twoPointWeighted_spectral_data zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
  have hlam_val : lam 0 = 1 / 2 := by dsimp [lam, C, P]; rw [hlam0]; norm_num
  have hΔ_val : Δ 0 = 1 / 4 := by dsimp [Δ, C, P]; rw [hΔ0]; norm_num
  have hΔ_pos : ∀ t < 1, 0 < Δ t := fun t ht ↦ by
    obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
    linarith [hΔ_val]
  have hδ_pos : 0 < δ := by dsimp [δ, α]; exact Real.log_pos (by norm_num)
  have hδ_lt3 : δ < 3 := by
    have hexp : (10 : ℝ) < Real.exp 3 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have harg : 9 * ((1 : ℕ) : ℝ) / α < 10 := by dsimp [α]; norm_num
    dsimp [δ]
    exact (Real.log_lt_iff_lt_exp (by positivity)).mpr (harg.trans hexp)
  have hsqrtδ_lt2 : √δ < 2 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hn₀_pos : 0 < n₀ := by
    exact_mod_cast (by rw [hn₀_eq]; norm_num : (0 : ℝ) < (n₀ : ℝ))
  have hn₁_pos : 0 < n₁ := by omega
  have hn₀_lt_n₁ : n₀ < n₁ := by
    exact_mod_cast (by rw [hn₀_eq, hn₁_eq]; norm_num : (n₀ : ℝ) < (n₁ : ℝ))
  have hsqrtn₀ : √(n₀ : ℝ) = 5000 := by
    rw [hn₀_eq, Real.sqrt_sq (by norm_num)]
  have hsqrtn₁ : √(n₁ : ℝ) = 100000 := by
    rw [hn₁_eq, Real.sqrt_sq (by norm_num)]
  have hsp1_n₀ : SpectralGapCondition n₀ 1 1 δ Δ := by
    rw [spectralGapCondition_iff]; intro t ht
    obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
    have hsqrt_d2 : √(δ / 2) < 2 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    rw [hsqrtn₀, hΔ_val]
    nlinarith
  have h434_n₀ : ∀ t < 1, (310 * √δ) * (1 : ℝ) ^ 2 / √(n₀ : ℝ) ≤ lam t * Δ t := fun t ht ↦ by
    obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
    rw [hsqrtn₀, hlam_val, hΔ_val]
    nlinarith [hsqrtδ_lt2]
  have hsp1_n₁ : SpectralGapCondition n₁ 1 1 δ Δ := by
    rw [spectralGapCondition_iff]; intro t ht
    have h0 := (spectralGapCondition_iff.mp hsp1_n₀) t ht
    have hle : √(n₀ : ℝ) ≤ √(n₁ : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hn₀_lt_n₁.le)
    have hdiv : 12 * (1 : ℝ) / √(n₁ : ℝ) ≤ 12 * (1 : ℝ) / √(n₀ : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by rw [hsqrtn₀]; norm_num) hle
    have hmul := mul_le_mul_of_nonneg_right hdiv (by positivity : 0 ≤ 1 + √(δ / 2))
    linarith
  have h434_n₁ : ∀ t < 1, (310 * √δ) * (1 : ℝ) ^ 2 / √(n₁ : ℝ) ≤ lam t * Δ t := fun t ht ↦ by
    have h0 := h434_n₀ t ht
    have hle : √(n₀ : ℝ) ≤ √(n₁ : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hn₀_lt_n₁.le)
    have hdiv : (310 * √δ) * (1 : ℝ) ^ 2 / √(n₁ : ℝ) ≤ (310 * √δ) * (1 : ℝ) ^ 2 / √(n₀ : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by rw [hsqrtn₀]; norm_num) hle
    exact hdiv.trans h0
  refine ⟨1, α, EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance,
    scaledFinRKHS 2 1 zero_lt_one, P, Nat.one_pos, hα0, hα1, hprob, hsm, hbd, hsymm, hsimple,
    hΔ_pos, ⟨n₀, n₁, hn₀_pos, hn₀_lt_n₁, hsp1_n₀, h434_n₀, hsp1_n₁, h434_n₁⟩, ?_⟩
  intro ρ hvalid
  have hden₀ := (hvalid n₀ hn₀_pos hsp1_n₀ h434_n₀).1 0 Nat.one_pos
  change 0 < 1 - ρ 0 / (√(n₀ : ℝ) * lam 0 * Δ 0) at hden₀
  rw [hsqrtn₀, hlam_val, hΔ_val] at hden₀
  have hρ_lt : ρ 0 < 625 := by linarith
  have hq_ub : maxCalibratedQuantile n₁ 1 α ρ lam Δ < 2 / (n₁ : ℝ) := by
    rw [maxCalibratedQuantile_of_pos n₁ Nat.one_pos]
    simp only [Finset.range_one, Finset.sup'_singleton]
    have hinv_lt : (1 - ρ 0 / (√(n₁ : ℝ) * lam 0 * Δ 0))⁻¹ < 20 / 19 := by
      rw [hsqrtn₁, hlam_val, hΔ_val]
      have hden1 : (19 / 20 : ℝ) < 1 - ρ 0 / (100000 * (1 / 2) * (1 / 4)) := by linarith
      exact (inv_lt_inv₀ (by linarith) (by norm_num)).mpr hden1 |>.trans_eq (by norm_num)
    have hchi_pos : 0 < chiSqQuantile 1 α := by
      rw [chiSqQuantile_def, Nat.cast_one]
      exact chiSquaredMeasure_quantile_pos zero_lt_one (sub_pos.mpr hα1) (sub_lt_self 1 hα0)
    have hchi_le : chiSqQuantile 1 α ≤ (13 / 10 ^ 6) ^ 2 := chiSqQuantile_one_le_of_alpha
    have hprod_lt : chiSqQuantile 1 α * (1 - ρ 0 / (√(n₁ : ℝ) * lam 0 * Δ 0))⁻¹ <
        (13 / 10 ^ 6) ^ 2 * (20 / 19) := by
      calc chiSqQuantile 1 α * (1 - ρ 0 / (√(n₁ : ℝ) * lam 0 * Δ 0))⁻¹
          < chiSqQuantile 1 α * (20 / 19) := mul_lt_mul_of_pos_left hinv_lt hchi_pos
        _ ≤ (13 / 10 ^ 6) ^ 2 * (20 / 19) := by gcongr
    have hnum_lt : (13 / 10 ^ 6 : ℝ) ^ 2 * (20 / 19) < 2 / (n₁ : ℝ) := by
      rw [hn₁_eq]; norm_num
    exact hprod_lt.trans hnum_lt
  let count : (Fin n₁ → Fin 2) → ℕ := fun X ↦ (Finset.univ.filter fun i : Fin n₁ ↦ X i = 1).card
  let S₁ : Finset ((Fin n₁ → Fin 2) × (Fin n₁ → Fin 2)) :=
    Finset.univ.filter fun p ↦ count p.1 = count p.2
  let S₂ : Finset ((Fin n₁ → Fin 2) × (Fin n₁ → Fin 2)) :=
    {(fun _ ↦ 0, fun _ ↦ 1), (fun _ ↦ 1, fun _ ↦ 0)}
  have hS₁_prob : (twoSampleMeasure P P n₁ n₁).real (S₁ : Set _) ≤ 71 / 10 ^ 7 := by
    rw [twoSampleMeasure_half_finset_real S₁, show S₁.card = n₁.centralBinom from
      card_pair_same_count n₁]
    have hcb := Nat.centralBinom_mul_sqrt_le_four_pow n₁
    have h4pow_pos : (0 : ℝ) < (4 : ℝ) ^ n₁ := by positivity
    have hcb_div : (n₁.centralBinom : ℝ) * (1 / 4 : ℝ) ^ n₁ ≤ 1 / √(2 * (n₁ : ℝ) + 1) := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ h4pow_pos
        (Real.sqrt_pos.mpr (by positivity)), one_mul]
      exact hcb
    have hsqrt_lb : 141000 < √(2 * (n₁ : ℝ) + 1) := by
      refine Real.lt_sqrt_of_sq_lt ?_
      rw [hn₁_eq]; norm_num
    have hdiv_lt : 1 / √(2 * (n₁ : ℝ) + 1) < 71 / 10 ^ 7 := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      nlinarith [hsqrt_lb]
    exact hcb_div.trans hdiv_lt.le
  have hS₂_prob : (twoSampleMeasure P P n₁ n₁).real (S₂ : Set _) ≤ 2 / 10 ^ 6 := by
    rw [twoSampleMeasure_half_finset_real S₂]
    have hcard_le : (S₂.card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
    have hpow_le : (1 / 4 : ℝ) ^ n₁ ≤ (1 / 4 : ℝ) ^ 10 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn₁_ge10
    have hpow_lt : (1 / 4 : ℝ) ^ 10 ≤ 1 / 10 ^ 6 := by norm_num
    exact (mul_le_mul hcard_le (hpow_le.trans hpow_lt) (by positivity) (by positivity)).trans
      (by norm_num)
  let Good : Set ((Fin n₁ → Fin 2) × (Fin n₁ → Fin 2)) :=
    {p | maxCalibratedQuantile n₁ 1 α ρ lam Δ <
      stNormalizedMMD (EuclideanSpace ℝ (Fin 2)) 1 p.1 p.2}
  have hcompl_sub : Goodᶜ ⊆ (S₁ : Set _) ∪ (S₂ : Set _) := by
    intro ⟨X, Y⟩ hp
    change ¬ (maxCalibratedQuantile n₁ 1 α ρ lam Δ <
      stNormalizedMMD (EuclideanSpace ℝ (Fin 2)) 1 X Y) at hp
    by_cases h1 : count X = count Y
    · left; simpa [S₁, count] using h1
    · right
      have hdeg : (count X = 0 ∧ count Y = n₁) ∨ (count X = n₁ ∧ count Y = 0) := by
        by_contra hnondeg
        have hge := stNormalizedMMD_fin2_ge_two_div hn₁_pos X Y h1 hnondeg
        exact hp (hq_ub.trans_le hge)
      have hzero : ∀ Z : Fin n₁ → Fin 2, count Z = 0 → Z = fun _ ↦ 0 := fun Z hZ ↦ by
        funext i
        have hi : i ∉ Finset.univ.filter fun j : Fin n₁ ↦ Z j = 1 := by
          rw [Finset.card_eq_zero.mp hZ]; simp
        have hne1 : Z i ≠ 1 := by simpa using hi
        rcases fin_two_cases (Z i) with h0 | h1
        · exact h0
        · exact absurd h1 hne1
      have hone : ∀ Z : Fin n₁ → Fin 2, count Z = n₁ → Z = fun _ ↦ 1 := fun Z hZ ↦ by
        funext i
        have hfull : (Finset.univ.filter fun j : Fin n₁ ↦ Z j = 1) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hZ)
        have hi : i ∈ Finset.univ.filter fun j : Fin n₁ ↦ Z j = 1 := by
          rw [hfull]; exact Finset.mem_univ i
        exact (Finset.mem_filter.mp hi).2
      rcases hdeg with ⟨hX0, hYn⟩ | ⟨hXn, hY0⟩
      · simp [S₂, hzero X hX0, hone Y hYn]
      · simp [S₂, hone X hXn, hzero Y hY0]
  have hcompl_lt : (twoSampleMeasure P P n₁ n₁).real Goodᶜ < 1 - α := by
    have hm1 := measureReal_mono hcompl_sub (μ := twoSampleMeasure P P n₁ n₁)
    have hm2 := measureReal_union_le (S₁ : Set _) (S₂ : Set _) (μ := twoSampleMeasure P P n₁ n₁)
    have hm3 : (twoSampleMeasure P P n₁ n₁).real (S₁ : Set _) +
          (twoSampleMeasure P P n₁ n₁).real (S₂ : Set _) ≤ 71 / 10 ^ 7 + 2 / 10 ^ 6 :=
      add_le_add hS₁_prob hS₂_prob
    have hsum : (71 / 10 ^ 7 : ℝ) + 2 / 10 ^ 6 < 1 - α := by dsimp [α]; norm_num
    exact ((hm1.trans hm2).trans hm3).trans_lt hsum
  have hgood_meas : MeasurableSet Good := MeasurableSet.of_discrete
  have hgood_eq : (twoSampleMeasure P P n₁ n₁).real Goodᶜ =
      1 - (twoSampleMeasure P P n₁ n₁).real Good := by
    rw [measureReal_compl hgood_meas, measureReal_def, measure_univ, ENNReal.toReal_one]
  have hα_lt : α < (twoSampleMeasure P P n₁ n₁).real Good := by linarith [hcompl_lt, hgood_eq]
  have hbound₁ := (hvalid n₁ hn₁_pos hsp1_n₁ h434_n₁).2
  exact absurd hbound₁ (not_le_of_gt hα_lt)

/-- Counterexample showing that Proposition 2 eq. `(440)` fails uniformly across valid `n` for
every `n`-independent `ρ : ℕ → ℝ` at `c₄ = 310 √δ`: for `T = 1`, `α = 1 - 1 / 100000`, the
unit 2-point RKHS, and `P = (1/2)(δ_0 + δ_1)`, both `(SP1)` and `(434)` hold at
`n₀ = 25_000_000` and `n₁ = 10_000_000_000`, yet no `ρ : ℕ → ℝ` satisfies both denominator
positivity and the level-`α` bound `(440)` for all valid `n`. -/
theorem counterexample_prop2_n_independent_rho :
    ∃ (T : ℕ) (α : ℝ) (H : Type) (_ : NormedAddCommGroup H)
      (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H) (_ : RKHS ℝ H (Fin 2) ℝ)
      (P : Measure (Fin 2)),
      0 < T ∧ 0 < α ∧ α < 1 ∧
      IsProbabilityMeasure P ∧ StronglyMeasurable (featureMap H) ∧ IsBoundedKernel H 1 ∧
      let C := covOp H P
      let δ := Real.log (9 * (T : ℝ) / α)
      let lam := opEigenvalue C
      let Δ := spectralHalfGap C
      IsSymmNonnegHS C ∧ HasSimpleEigenvalues C ∧ (∀ t < T, 0 < Δ t) ∧
      (∃ n₀ n₁ : ℕ, 0 < n₀ ∧ n₀ < n₁ ∧
        SpectralGapCondition n₀ T 1 δ Δ ∧
        (∀ t < T, (310 * √δ) * (1 : ℝ) ^ 2 / √(n₀ : ℝ) ≤ lam t * Δ t) ∧
        SpectralGapCondition n₁ T 1 δ Δ ∧
        (∀ t < T, (310 * √δ) * (1 : ℝ) ^ 2 / √(n₁ : ℝ) ≤ lam t * Δ t)) ∧
      ∀ ρ : ℕ → ℝ,
        ¬ (∀ n : ℕ, 0 < n →
            SpectralGapCondition n T 1 δ Δ →
            (∀ t < T, (310 * √δ) * (1 : ℝ) ^ 2 / √(n : ℝ) ≤ lam t * Δ t) →
            (∀ t < T, 0 < 1 - ρ t / (√(n : ℝ) * lam t * Δ t)) ∧
            (twoSampleMeasure P P n n).real
              {p | maxCalibratedQuantile n T α ρ lam Δ <
                stNormalizedMMD H T p.1 p.2} ≤ α) :=
  prop2_n_independent_rho_at 25000000 10000000000 (by norm_num) (by norm_num) (by norm_num)

end Prop2NIndependentRho

/-! ### 5. Appendix E `Zwald_Blanchard_Theo` Gap Index Typo -/

section ZwaldBlanchardIndexTypo

/-- Counterexample showing that the literal line-1381 gap expression in Theorem
`Zwald_Blanchard_Theo`, `δ_r = (1 / 2) min(α_r - α_{r-1}, α_{r-1} - α_{r-2})`, is strictly
negative for any strictly decreasing sequence `α_0 > α_1 > α_2`, so no Hilbert–Schmidt
perturbation `B` can satisfy `‖B‖ < δ_r / 2`. -/
theorem counterexample_zwald_blanchard_gap_index_typo
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (α : ℕ → ℝ) (h01 : α 1 < α 0) (h12 : α 2 < α 1)
    (B : TauCeti.HilbertSchmidtOp ℝ H H) :
    let δr := (1 / 2 : ℝ) * min (α 2 - α 1) (α 1 - α 0)
    δr < 0 ∧ ¬ (‖B‖ < δr / 2) := by
  intro δr
  have havg : min (α 2 - α 1) (α 1 - α 0) ≤ ((α 2 - α 1) + (α 1 - α 0)) / 2 := by
    linarith [min_le_left (α 2 - α 1) (α 1 - α 0), min_le_right (α 2 - α 1) (α 1 - α 0)]
  have hmin : min (α 2 - α 1) (α 1 - α 0) < 0 :=
    lt_of_le_of_lt havg (div_neg_of_neg_of_pos (add_neg (sub_neg.mpr h12) (sub_neg.mpr h01))
      zero_lt_two)
  have hδr : δr < 0 := mul_neg_of_pos_of_neg (by norm_num) hmin
  refine ⟨hδr, ?_⟩
  have hhalf : δr / 2 < 0 := by linarith
  linarith [norm_nonneg B]

end ZwaldBlanchardIndexTypo

end Papers.arxiv_2604_07153
