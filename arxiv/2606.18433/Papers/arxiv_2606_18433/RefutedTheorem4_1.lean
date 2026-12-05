module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Elhachemy, "On a class of
   Reflected Mean-Field Stochastic Differential Equations with jumps", arXiv:2606.18433v1,
   https://arxiv.org/abs/2606.18433v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18433.BrownianSkorokhodExample
public import Papers.arxiv_2606_18433.PureJumpBallExample

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Refutation of Theorem 4.1 (`\label{prop estim X}`) (`arXiv:2606.18433`)

Formalizes standard-Lean-axiom refutations of Theorem 4.1 (`\label{prop estim X}`, parts (i)–(iv))
of Mohammed Elhachemy, *On a class of Reflected Mean-Field Stochastic Differential Equations with
jumps* (`arXiv:2606.18433`), together with joint non-vacuity witnesses.

## Main declarations

* `Papers.«arxiv-2606.18433».not_theorem4_1_part_i`: refutes Theorem 4.1(i) via mean-field drift
  `μ(x', x) = x'` with two initial data coinciding on `{ω | ω.1 < 1/2} ∈ ℱ₀`.
* `Papers.«arxiv-2606.18433».not_theorem4_1_part_ii`: refutes Theorem 4.1(ii) even for `t' = t`
  and continuous `A, A'`.
* `Papers.«arxiv-2606.18433».not_theorem4_1_part_iii`: refutes Theorem 4.1(iii) (`O(θ²)`) via the
  pure-jump continuous-`A` (`A ≡ 0`) solution `pureJumpBallX` on convex `Metric.ball 0 1 ⊂ ℝ²`.
* `Papers.«arxiv-2606.18433».not_theorem4_1_part_iv`: refutes Theorem 4.1(iv) (`O(θ²)`) for genuine
  continuous-`A` solutions (`IsContReflectedMFSDEJumpSolution`) via `brownianSkorokhodX` and
  `brownianSkorokhodA` on convex `Metric.ball 0 1 ⊂ ℝ¹`.
* `Papers.«arxiv-2606.18433».not_theorem4_1`: combined refutation of Theorem 4.1(i)–(iv).
* `Papers.«arxiv-2606.18433».exists_nonempty_theorem4_1_witnesses`: joint non-vacuity witness for
  the Theorem 4.1 counterexample objects.

## Source correspondence

* `MF_SDEJ_280626.tex`: Section 4 (`\label{prop estim X}`,
  lines 301–313).

## Formalization notes

See `README.md#formalization-notes` for full documentation of the refuted claims.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2606_18433

/-! ### 1. Refutation of Theorem 4.1 (`\label{prop estim X}`) -/

section Theorem4_1

private lemma integral_indicator_unitVecE1 (lam : Measure (NonZeroEuclidean 1)) [SigmaFinite lam] :
    ∫ ω : CanonicalOmega 2 1,
        (canonicalHalfEventᶜ).indicator (fun _ ↦ unitVecE1) ω ∂(canonicalMeasure 2 1 lam) =
      (1 / 2 : ℝ) • unitVecE1 := by
  rw [integral_indicator measurableSet_ambient_canonicalHalfEvent.compl, setIntegral_const,
    Measure.real, canonicalMeasure_canonicalHalfEvent_compl lam,
    ENNReal.toReal_ofReal (by norm_num)]

/-- **Refutation of Theorem 4.1(i) (`\label{prop estim X}`)**:
due to the mean-field expectation `𝔼'[μ(r, (X_r^{0,ζ})', X_r^{0,ζ})]` with `μ(x', x) = x'`,
two initial conditions `ζ, ζ'` coinciding on `{ω | ω.1 < 1/2} ∈ ℱ₀` still produce diverging paths
`X_s^{0,ζ} ≠ X_s^{0,ζ'}` on `{ω | ω.1 < 1/2}`. -/
theorem not_theorem4_1_part_i :
    ¬ (∀ {d k : ℕ} {T : ℝ≥0} {Ω : Type} {ℱ₀ mΩ : MeasurableSpace Ω}
        {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {W : Fin d → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
        {lam : Measure (NonZeroEuclidean k)}
        (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam)
        {G : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {c₀ C₀ : ℝ}
        (_ : IsSmoothDefiningDomain G φ) (_ : SatisfiesBoundaryCond G φ c₀)
        (_ : SatisfiesConvexBoundaryCond G φ)
        {μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)}
        {σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          Matrix (Fin d) (Fin d) ℝ}
        {γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          NonZeroEuclidean k → EuclideanSpace ℝ (Fin d)}
        {ρ : NonZeroEuclidean k → ℝ}
        (_ : SatisfiesCoeffH1 T μ σ γ) (_ : SatisfiesCoeffH2 T C₀ μ σ)
        (_ : SatisfiesCoeffH3 T lam ρ γ) (_ : SatisfiesCoeffH4 T C₀ μ σ γ)
        {t : ℝ≥0} (_ : t ≤ T) {ζ ζ' : Ω → EuclideanSpace ℝ (Fin d)}
        {X X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {A A' : ℝ≥0 → Ω → ℝ}
        (_ : IsContReflectedMFSDEJumpSolution hF G φ μ σ γ t ζ X A)
        (_ : IsContReflectedMFSDEJumpSolution hF G φ μ σ γ t ζ' X' A'),
        ∃ C : ℝ, 0 < C ∧
          P[fun ω ↦ sSup ((fun s ↦ ‖X s ω - X' s ω‖ ^ 4) '' Set.Icc t T) | ℱ t] ≤ᵐ[P]
            fun ω ↦ C * ‖ζ ω - ζ' ω‖ ^ 4) := by
  classical
  intro hall
  let hF := isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide)
    one_pos diracLevyMeasure diracLevyMeasure_isLevyIntensity
  let P := canonicalMeasure 2 1 diracLevyMeasure
  let ℱ := canonicalFiltration 2 1 diracLevyMeasure
  let G := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 3
  let φ := ballDefiningFn 2 3
  have hG : IsSmoothDefiningDomain G φ :=
    isSmoothDefiningDomain_ball (d := 2) (by decide) (by norm_num)
  obtain ⟨c₀, hc₀⟩ := exists_satisfiesBoundaryCond_of_isSmoothDefiningDomain hG
  have hConv : SatisfiesConvexBoundaryCond G φ :=
    satisfiesConvexBoundaryCond_ball (d := 2) (by decide) (by norm_num)
  let μ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ x' _ ↦ x'
  let σ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ _ _ ↦ 0
  let γ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → NonZeroEuclidean 1 → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ _ _ _ ↦ 0
  have hH1 : SatisfiesCoeffH1 1 μ σ γ := satisfiesCoeffH1_iff.mpr
    ⟨measurable_fst.comp (measurable_snd.comp measurable_snd), measurable_const, measurable_const,
      fun _ _ _ _ ↦ ⟨continuousOn_const, continuousOn_const, continuousOn_const⟩⟩
  have hH2 : SatisfiesCoeffH2 1 1 μ σ :=
    satisfiesCoeffH2_iff.mpr ⟨one_pos, fun _ _ _ x₁ x₁' x₂ x₂' ↦ by
      dsimp [μ, σ]
      simp only [sub_self, norm_zero, add_zero, one_mul]
      linarith [norm_nonneg (x₁ - x₂)]⟩
  have hH3 : SatisfiesCoeffH3 1 diracLevyMeasure (fun _ ↦ 0) γ :=
    satisfiesCoeffH3_iff.mpr ⟨fun _ ↦ le_rfl, by simp, fun _ _ _ _ _ _ _ _ ↦ by simp [γ]⟩
  have hH4 : SatisfiesCoeffH4 1 1 μ σ γ := satisfiesCoeffH4_iff.mpr ⟨one_pos, fun _ _ _ x x' e ↦ by
    dsimp [μ, σ, γ]
    simp only [norm_zero, add_zero, one_mul]
    exact ⟨by linarith [norm_nonneg x], by positivity⟩⟩
  let ζ : CanonicalOmega 2 1 → EuclideanSpace ℝ (Fin 2) :=
    (canonicalHalfEventᶜ).indicator (fun _ ↦ unitVecE1)
  let ζ' : CanonicalOmega 2 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  have hζ_m : StronglyMeasurable[ℱ 0] ζ :=
    stronglyMeasurable_const.indicator
      (measurableSet_filtration_canonicalHalfEvent diracLevyMeasure hF 0).compl
  have hζ_L2 : MemLp ζ 2 P :=
    (memLp_const unitVecE1).indicator
      measurableSet_ambient_canonicalHalfEvent.compl.nullMeasurableSet
  have hζ_G : ∀ᵐ ω ∂P, ζ ω ∈ closure G := ae_of_all P fun ω ↦ by
    rw [closure_ball 0 (by norm_num), mem_closedBall_zero_iff]
    by_cases hω : ω ∈ canonicalHalfEventᶜ <;> simp [ζ, hω]
  let c : ℝ → ℝ := fun s ↦ (Real.exp s - 1) / 2
  have hc_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ c s := fun s hs ↦ by
    have : 1 ≤ Real.exp s := Real.one_le_exp hs.1
    dsimp [c]; linarith
  have hc_lt1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, c s < 1 := fun s hs ↦ by
    have h1 : Real.exp s ≤ Real.exp 1 := Real.exp_le_exp.mpr hs.2
    have h2 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    dsimp [c]; linarith
  let X : ℝ≥0 → CanonicalOmega 2 1 → EuclideanSpace ℝ (Fin 2) := fun s ω ↦
    ζ ω + c (s : ℝ) • unitVecE1
  let A : ℝ≥0 → CanonicalOmega 2 1 → ℝ := fun _ _ ↦ 0
  have hX_sup_eq : (fun ω ↦ sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc (0 : ℝ≥0) 1)) =
      fun ω ↦ if ω ∈ canonicalHalfEventᶜ then 1 + c 1 else c 1 := by
    ext ω
    have hne : ((fun s ↦ ‖X s ω‖) '' Set.Icc (0 : ℝ≥0) 1).Nonempty :=
      ⟨‖X 0 ω‖, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hX_le : ∀ s ∈ Set.Icc (0 : ℝ≥0) 1, ‖X s ω‖ ≤ 2 := fun s hs ↦ by
      have hs' : (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨NNReal.coe_nonneg s, NNReal.coe_le_coe.mpr hs.2⟩
      have hζ_norm : ‖ζ ω‖ ≤ 1 := by by_cases hω : ω ∈ canonicalHalfEventᶜ <;> simp [ζ, hω]
      have hc_norm : ‖c (s : ℝ) • unitVecE1‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (hc_nonneg _ hs'), norm_unitVecE1, mul_one]
        exact (hc_lt1 _ hs').le
      exact (norm_add_le _ _).trans (by linarith)
    have hbdd : BddAbove ((fun s ↦ ‖X s ω‖) '' Set.Icc (0 : ℝ≥0) 1) :=
      ⟨2, by rintro _ ⟨s, hs, rfl⟩; exact hX_le s hs⟩
    have hnorm_s : ∀ s ∈ Set.Icc (0 : ℝ≥0) 1,
        ‖X s ω‖ = if ω ∈ canonicalHalfEventᶜ then 1 + c (s : ℝ) else c (s : ℝ) := fun s hs ↦ by
      have hs' : (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨NNReal.coe_nonneg s, NNReal.coe_le_coe.mpr hs.2⟩
      by_cases hω : ω ∈ canonicalHalfEventᶜ
      · have h1 : ζ ω = unitVecE1 := Set.indicator_of_mem hω _
        simp only [X, h1, hω, ↓reduceIte]
        rw [show unitVecE1 + c (s : ℝ) • unitVecE1 = (1 + c (s : ℝ)) • unitVecE1 by module,
          norm_smul, norm_unitVecE1, mul_one, Real.norm_of_nonneg (by linarith [hc_nonneg _ hs'])]
      · have h0 : ζ ω = 0 := Set.indicator_of_notMem hω _
        simp only [X, h0, hω, ↓reduceIte, zero_add, norm_smul, norm_unitVecE1, mul_one,
          Real.norm_of_nonneg (hc_nonneg _ hs')]
    refine le_antisymm (csSup_le hne ?_) ?_
    · rintro _ ⟨s, hs, rfl⟩
      dsimp only
      rw [hnorm_s s hs]
      have hs1 : (s : ℝ) ≤ 1 := by simpa using NNReal.coe_le_coe.mpr hs.2
      have hcs : c (s : ℝ) ≤ c 1 := by
        dsimp [c]; linarith [Real.exp_le_exp.mpr hs1]
      split_ifs <;> linarith
    · refine le_trans ?_ (le_csSup hbdd ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
      dsimp only
      rw [hnorm_s 1 ⟨zero_le_one, le_rfl⟩]
      simp
  have hsol : IsContReflectedMFSDEJumpSolution hF G φ μ σ γ 0 ζ X A := by
    refine (isContReflectedMFSDEJumpSolution_iff hF).mpr
      ⟨?_, ae_of_all P fun _ ↦ continuousOn_const⟩
    have hadapt_X : StronglyAdapted ℱ X := fun s ↦
      (hζ_m.mono (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ s))).add stronglyMeasurable_const
    have hcad_X : ∀ᵐ ω ∂P, IsCadlag (fun s ↦ X s ω) := ae_of_all P fun ω ↦
      (continuous_const.add
        ((Real.continuous_exp.sub continuous_const |>.div_const 2 |>.comp
          NNReal.continuous_coe).smul continuous_const)).isCadlag
    have hX_G : ∀ᵐ ω ∂P, ∀ s ∈ Set.Icc (0 : ℝ≥0) 1, X s ω ∈ closure G :=
      ae_of_all P fun ω s hs ↦ by
        rw [closure_ball 0 (by norm_num), mem_closedBall_zero_iff]
        have hs' : (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨NNReal.coe_nonneg s, NNReal.coe_le_coe.mpr hs.2⟩
        have hζ_norm : ‖ζ ω‖ ≤ 1 := by by_cases hω : ω ∈ canonicalHalfEventᶜ <;> simp [ζ, hω]
        have hc_norm : ‖c (s : ℝ) • unitVecE1‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (hc_nonneg _ hs'), norm_unitVecE1, mul_one]
          exact (hc_lt1 _ hs').le
        exact (norm_add_le _ _).trans (by linarith)
    have hX_L4 : MemLp (fun ω ↦ sSup ((fun s ↦ ‖X s ω‖) '' Set.Icc (0 : ℝ≥0) 1)) 4 P := by
      rw [hX_sup_eq]
      refine (((memLp_const (1 + c 1)).indicator
        measurableSet_ambient_canonicalHalfEvent.compl.nullMeasurableSet).add
        ((memLp_const (c 1)).indicator
          measurableSet_ambient_canonicalHalfEvent.nullMeasurableSet)).ae_eq
        (ae_of_all P fun ω ↦ ?_)
      by_cases hω : ω ∈ canonicalHalfEvent <;> simp [Set.indicator, hω]
    have hdrift_eq : ∀ s : ℝ≥0,
        ∫ r in Set.Ioc (0 : ℝ) (s : ℝ),
          partialExpectation P (fun ω' _ ↦ X r.toNNReal ω') default ∂volume =
        c (s : ℝ) • unitVecE1 := fun s ↦ by
      have hpe : ∀ r : ℝ,
          partialExpectation P (fun ω' _ ↦ X r.toNNReal ω') default =
          ((1 / 2 : ℝ) + c (r.toNNReal : ℝ)) • unitVecE1 := fun r ↦ by
        rw [partialExpectation_def]
        have hint_ζ : Integrable ζ P := hζ_L2.integrable one_le_two
        simp_rw [X]
        rw [integral_add hint_ζ (integrable_const _), integral_indicator_unitVecE1 diracLevyMeasure,
          integral_const]
        have huniv : P.real Set.univ = 1 := by simp [P, Measure.real]
        rw [huniv, one_smul, add_smul]
      have hcongr : ∫ r in Set.Ioc (0 : ℝ) (s : ℝ),
            partialExpectation P (fun ω' _ ↦ X r.toNNReal ω') default ∂volume =
          ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), ((1 / 2 : ℝ) + c r) • unitVecE1 ∂volume := by
        refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
        rw [hpe r, Real.coe_toNNReal r hr.1.le]
      rw [hcongr, ← intervalIntegral.integral_of_le (NNReal.coe_nonneg s),
        intervalIntegral.integral_smul_const]
      have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) (s : ℝ), HasDerivAt c (1 / 2 + c r) r := fun r _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ (Real.exp x - 1) / 2) (Real.exp r / 2) r :=
          ((Real.hasDerivAt_exp r).sub_const 1).div_const 2
        refine h1.congr_deriv ?_
        dsimp [c]; ring
      have hcont : Continuous (fun r : ℝ ↦ 1 / 2 + c r) :=
        continuous_const.add ((Real.continuous_exp.sub continuous_const).div_const 2)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable 0 (s : ℝ))]
      have hc0 : c 0 = 0 := by simp [c]
      rw [hc0, sub_zero]
    have hμA0 : ∀ s ∈ Set.Icc (0 : ℝ≥0) 1,
        (stieltjesOfSegment (fun _ : ℝ≥0 ↦ (0 : ℝ)) 0 1).measure
          (Set.Ioc ((0 : ℝ≥0) : ℝ) (s : ℝ)) = 0 := fun s hs ↦ by
      rw [stieltjesOfSegment_measure_Ioc zero_le_one rfl (fun _ _ _ _ _ ↦ le_rfl)
        (fun _ _ ↦ continuousWithinAt_const) hs.1 hs.2, ENNReal.ofReal_zero]
    refine (isCadlagReflectedMFSDEJumpSolution_iff hF).mpr
      ⟨zero_le_one, hζ_m, hζ_L2, hζ_G, hadapt_X, fun _ ↦ stronglyMeasurable_const, hcad_X, hX_G,
        hX_L4, ae_of_all P fun _ ↦
          ⟨rfl, fun _ _ _ _ _ ↦ le_rfl, Continuous.isCadlag continuous_const⟩,
        ae_of_all P fun _ s hs ↦ by
          dsimp only [A]
          exact (setIntegral_measure_zero _ (hμA0 s hs)).symm,
        0, 0, ?_, ?_, ?_⟩
    · simpa [σ] using zero_itoIntegral_spec hF
    · simpa [γ] using isCompensated_zero_vector_of_frame hF
    · refine ae_of_all P fun ω s hs ↦ ⟨?_, ?_, ?_⟩
      · have hconst : (fun r : ℝ ↦ partialExpectation P (fun ω' _ ↦ X r.toNNReal ω') ω) =
            fun r ↦ ((1 / 2 : ℝ) + c (r.toNNReal : ℝ)) • unitVecE1 := by
          ext r
          rw [partialExpectation_def]
          have hint_ζ : Integrable ζ P := hζ_L2.integrable one_le_two
          simp_rw [X]
          rw [integral_add hint_ζ (integrable_const _),
            integral_indicator_unitVecE1 diracLevyMeasure, integral_const]
          have huniv : P.real Set.univ = 1 := by simp [P, Measure.real]
          rw [huniv, one_smul, add_smul]
        rw [hconst]
        exact (((continuous_const.add ((Real.continuous_exp.sub continuous_const).div_const 2
          |>.comp (NNReal.continuous_coe.comp continuous_real_toNNReal))).smul
          continuous_const).integrableOn_Ioc)
      · rw [IntegrableOn, Measure.restrict_eq_zero.mpr (hμA0 s hs)]
        exact integrable_zero_measure
      · have hpe_eq : (fun r : ℝ ↦ partialExpectation P (fun ω' _ ↦ X r.toNNReal ω') ω) =
            fun r ↦ partialExpectation P (fun ω' _ ↦ X r.toNNReal ω') default :=
          funext fun r ↦ by simp only [partialExpectation_def]
        rw [hpe_eq, NNReal.coe_zero, hdrift_eq s, ← NNReal.coe_zero,
          setIntegral_measure_zero _ (hμA0 s hs)]
        simp [X]
  have hsol' : IsContReflectedMFSDEJumpSolution hF G φ μ σ γ 0 ζ' (fun _ _ ↦ 0) A := by
    have hμA0 : ∀ s ∈ Set.Icc (0 : ℝ≥0) 1,
        (stieltjesOfSegment (fun _ : ℝ≥0 ↦ (0 : ℝ)) 0 1).measure
          (Set.Ioc ((0 : ℝ≥0) : ℝ) (s : ℝ)) = 0 := fun s hs ↦ by
      rw [stieltjesOfSegment_measure_Ioc zero_le_one rfl (fun _ _ _ _ _ ↦ le_rfl)
        (fun _ _ ↦ continuousWithinAt_const) hs.1 hs.2, ENNReal.ofReal_zero]
    refine (isContReflectedMFSDEJumpSolution_iff hF).mpr
      ⟨?_, ae_of_all P fun _ ↦ continuousOn_const⟩
    refine (isCadlagReflectedMFSDEJumpSolution_iff hF).mpr
      ⟨zero_le_one, stronglyMeasurable_const, MemLp.zero',
        ae_of_all P fun _ ↦ ball2_zero_mem_closure 3 (by norm_num),
        fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const,
        ae_of_all P fun _ ↦ Continuous.isCadlag continuous_const,
        ae_of_all P fun _ _ _ ↦ ball2_zero_mem_closure 3 (by norm_num),
        by simp,
        ae_of_all P fun _ ↦ ⟨rfl, fun _ _ _ _ _ ↦ le_rfl, Continuous.isCadlag continuous_const⟩,
        ae_of_all P fun _ s hs ↦ by
          dsimp only [A]
          exact (setIntegral_measure_zero _ (hμA0 s hs)).symm,
        0, 0, ?_, ?_, ?_⟩
    · simpa [σ] using zero_itoIntegral_spec hF
    · simpa [γ] using isCompensated_zero_vector_of_frame hF
    · refine ae_of_all P fun ω s hs ↦ ?_
      have hmr : (stieltjesOfSegment (fun _ : ℝ≥0 ↦ (0 : ℝ)) 0 1).measure.restrict
          (Set.Ioc ((0 : ℝ≥0) : ℝ) (s : ℝ)) = 0 :=
        Measure.restrict_eq_zero.mpr (hμA0 s hs)
      simp only [μ, partialExpectation_const_left, A]
      refine ⟨integrableOn_zero, ?_, ?_⟩
      · rw [IntegrableOn, hmr]
        exact integrable_zero_measure
      · rw [integral_zero, show (∫ r in Set.Ioc ((0 : ℝ≥0) : ℝ) (s : ℝ),
          gradient φ 0 ∂(stieltjesOfSegment (fun u ↦ 0) 0 1).measure) = 0 from
          setIntegral_measure_zero _ (hμA0 s hs)]
        simp [ζ']
  obtain ⟨C, _, hbound⟩ := hall hF hG hc₀ hConv hH1 hH2 hH3 hH4 (zero_le_one : (0 : ℝ≥0) ≤ 1)
    hsol hsol'
  have hsup_eq : (fun ω ↦ sSup ((fun s ↦ ‖X s ω - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 4) ''
        Set.Icc (0 : ℝ≥0) 1)) =
      fun ω ↦ if ω ∈ canonicalHalfEventᶜ then (1 + c 1) ^ 4 else c 1 ^ 4 := by
    ext ω
    have heq : (fun s ↦ ‖X s ω - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 4) = fun s ↦ ‖X s ω‖ ^ 4 := by
      ext s; simp
    rw [heq]
    have hne : ((fun s ↦ ‖X s ω‖ ^ 4) '' Set.Icc (0 : ℝ≥0) 1).Nonempty :=
      ⟨‖X 0 ω‖ ^ 4, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hX_le : ∀ s ∈ Set.Icc (0 : ℝ≥0) 1, ‖X s ω‖ ^ 4 ≤ 16 := fun s hs ↦ by
      have hs' : (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨NNReal.coe_nonneg s, NNReal.coe_le_coe.mpr hs.2⟩
      have hζ_norm : ‖ζ ω‖ ≤ 1 := by by_cases hω : ω ∈ canonicalHalfEventᶜ <;> simp [ζ, hω]
      have hc_norm : ‖c (s : ℝ) • unitVecE1‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (hc_nonneg _ hs'), norm_unitVecE1, mul_one]
        exact (hc_lt1 _ hs').le
      have hnorm : ‖X s ω‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
      calc ‖X s ω‖ ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hnorm 4
        _ = 16 := by norm_num
    have hbdd : BddAbove ((fun s ↦ ‖X s ω‖ ^ 4) '' Set.Icc (0 : ℝ≥0) 1) :=
      ⟨16, by rintro _ ⟨s, hs, rfl⟩; exact hX_le s hs⟩
    have hnorm_s : ∀ s ∈ Set.Icc (0 : ℝ≥0) 1,
        ‖X s ω‖ ^ 4 =
          if ω ∈ canonicalHalfEventᶜ then (1 + c (s : ℝ)) ^ 4 else c (s : ℝ) ^ 4 := fun s hs ↦ by
      have hs' : (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨NNReal.coe_nonneg s, NNReal.coe_le_coe.mpr hs.2⟩
      by_cases hω : ω ∈ canonicalHalfEventᶜ
      · have h1 : ζ ω = unitVecE1 := Set.indicator_of_mem hω _
        simp only [X, h1, hω, ↓reduceIte]
        rw [show unitVecE1 + c (s : ℝ) • unitVecE1 = (1 + c (s : ℝ)) • unitVecE1 by module,
          norm_smul, norm_unitVecE1, mul_one, Real.norm_of_nonneg (by linarith [hc_nonneg _ hs'])]
      · have h0 : ζ ω = 0 := Set.indicator_of_notMem hω _
        simp only [X, h0, hω, ↓reduceIte, zero_add, norm_smul, norm_unitVecE1, mul_one,
          Real.norm_of_nonneg (hc_nonneg _ hs')]
    refine le_antisymm (csSup_le hne ?_) ?_
    · rintro _ ⟨s, hs, rfl⟩
      dsimp only
      rw [hnorm_s s hs]
      have hs1 : (s : ℝ) ≤ 1 := by simpa using NNReal.coe_le_coe.mpr hs.2
      have hcs : c (s : ℝ) ≤ c 1 := by
        dsimp [c]; linarith [Real.exp_le_exp.mpr hs1]
      have hc_nn : 0 ≤ c (s : ℝ) := hc_nonneg _ ⟨NNReal.coe_nonneg s, NNReal.coe_le_coe.mpr hs.2⟩
      split_ifs
      · exact pow_le_pow_left₀ (by linarith) (by linarith) 4
      · exact pow_le_pow_left₀ hc_nn hcs 4
    · refine le_trans ?_ (le_csSup hbdd ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
      dsimp only
      rw [hnorm_s 1 ⟨zero_le_one, le_rfl⟩]
      simp
  have hint_sup : Integrable
      (fun ω ↦ sSup ((fun s ↦ ‖X s ω - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 4) ''
        Set.Icc (0 : ℝ≥0) 1)) P := by
    rw [hsup_eq]
    refine ((((memLp_const ((1 + c 1) ^ 4)).indicator
      measurableSet_ambient_canonicalHalfEvent.compl.nullMeasurableSet).add
      ((memLp_const (c 1 ^ 4)).indicator
        measurableSet_ambient_canonicalHalfEvent.nullMeasurableSet)).integrable
      one_le_two).congr (ae_of_all P fun ω ↦ ?_)
    by_cases hω : ω ∈ canonicalHalfEvent <;> simp [Set.indicator, hω]
  have hint_rhs : Integrable (fun ω ↦ C * ‖ζ ω - ζ' ω‖ ^ 4) P := by
    refine (((memLp_const (C * 1)).indicator
      measurableSet_ambient_canonicalHalfEvent.compl.nullMeasurableSet).integrable
      one_le_two).congr (ae_of_all P fun ω ↦ ?_)
    by_cases hω : ω ∈ canonicalHalfEventᶜ <;> simp [ζ, ζ', hω]
  have hle_set : ∫ ω in canonicalHalfEvent,
      P[fun ω ↦ sSup ((fun s ↦ ‖X s ω - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 4) ''
        Set.Icc (0 : ℝ≥0) 1) | ℱ 0] ω ∂P ≤
      ∫ ω in canonicalHalfEvent, C * ‖ζ ω - ζ' ω‖ ^ 4 ∂P :=
    setIntegral_mono_ae (integrable_condExp.integrableOn) hint_rhs.integrableOn hbound
  rw [setIntegral_condExp (ℱ.le 0) hint_sup
    (measurableSet_filtration_canonicalHalfEvent diracLevyMeasure hF 0)] at hle_set
  have hlhs : ∫ ω in canonicalHalfEvent,
      sSup ((fun s ↦ ‖X s ω - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 4) ''
        Set.Icc (0 : ℝ≥0) 1) ∂P = (1 / 2 : ℝ) * c 1 ^ 4 := by
    rw [hsup_eq]
    have hcongr : Set.EqOn
        (fun ω ↦ if ω ∈ canonicalHalfEventᶜ then (1 + c 1) ^ 4 else c 1 ^ 4)
        (fun _ ↦ c 1 ^ 4) canonicalHalfEvent := fun ω hω ↦ by
      simp [Set.mem_compl_iff, hω]
    rw [setIntegral_congr_fun measurableSet_ambient_canonicalHalfEvent hcongr,
      setIntegral_const, smul_eq_mul, Measure.real, canonicalMeasure_canonicalHalfEvent,
      ENNReal.toReal_ofReal (by norm_num)]
  have hrhs : ∫ ω in canonicalHalfEvent, C * ‖ζ ω - ζ' ω‖ ^ 4 ∂P = 0 := by
    have hcongr : Set.EqOn (fun ω ↦ C * ‖ζ ω - ζ' ω‖ ^ 4) (fun _ ↦ 0) canonicalHalfEvent :=
      fun ω hω ↦ by simp [ζ, ζ', hω]
    rw [setIntegral_congr_fun measurableSet_ambient_canonicalHalfEvent hcongr, integral_zero]
  rw [hlhs, hrhs] at hle_set
  have hc1_pos : 0 < c 1 := by
    have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    dsimp [c]; linarith
  linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (pow_pos hc1_pos 4)]

/-- **Refutation of Theorem 4.1(ii) (`\label{prop estim X}`)**:
under mean-field drift `μ(x', x) = x'`, two initial conditions `ζ, ζ'` coinciding on the
`ℱ₀`-measurable set `{ω | ω.1 < 1/2}` produce continuous local times `A = 0` and `A'_s = s`,
refuting `𝔼[sup_s |A_s^{t,ζ} - A_s^{t,ζ'}|^4 | ℱ_t] ≤ C |ζ - ζ'|^4` even on `Metric.ball 0 1`
and with continuous `A, A'`. -/
theorem not_theorem4_1_part_ii :
    ¬ (∀ {d k : ℕ} {T : ℝ≥0} {Ω : Type} {ℱ₀ mΩ : MeasurableSpace Ω}
        {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {W : Fin d → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
        {lam : Measure (NonZeroEuclidean k)}
        (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam)
        {G : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {c₀ C₀ : ℝ}
        (_ : IsSmoothDefiningDomain G φ) (_ : SatisfiesBoundaryCond G φ c₀)
        (_ : SatisfiesConvexBoundaryCond G φ)
        {μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)}
        {σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          Matrix (Fin d) (Fin d) ℝ}
        {γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          NonZeroEuclidean k → EuclideanSpace ℝ (Fin d)}
        {ρ : NonZeroEuclidean k → ℝ}
        (_ : SatisfiesCoeffH1 T μ σ γ) (_ : SatisfiesCoeffH2 T C₀ μ σ)
        (_ : SatisfiesCoeffH3 T lam ρ γ) (_ : SatisfiesCoeffH4 T C₀ μ σ γ)
        {t : ℝ≥0} (_ : t ≤ T) {ζ ζ' : Ω → EuclideanSpace ℝ (Fin d)}
        {X X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {A A' : ℝ≥0 → Ω → ℝ}
        (_ : IsContReflectedMFSDEJumpSolution hF G φ μ σ γ t ζ X A)
        (_ : IsContReflectedMFSDEJumpSolution hF G φ μ σ γ t ζ' X' A'),
        ∃ C : ℝ, 0 < C ∧
          P[fun ω ↦ sSup ((fun s ↦ |A s ω - A' s ω| ^ 4) '' Set.Icc t T) | ℱ t] ≤ᵐ[P]
            fun ω ↦ C * ‖ζ ω - ζ' ω‖ ^ 4) := by
  classical
  intro hall
  let hF := isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide)
    one_pos diracLevyMeasure diracLevyMeasure_isLevyIntensity
  let P := canonicalMeasure 2 1 diracLevyMeasure
  let ℱ := canonicalFiltration 2 1 diracLevyMeasure
  let G := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  let φ := ballDefiningFn 2 1
  have hG : IsSmoothDefiningDomain G φ := isSmoothDefiningDomain_ball (d := 2) (by decide) one_pos
  obtain ⟨c₀, hc₀⟩ := exists_satisfiesBoundaryCond_of_isSmoothDefiningDomain hG
  have hConv : SatisfiesConvexBoundaryCond G φ :=
    satisfiesConvexBoundaryCond_ball (d := 2) (by decide) one_pos
  let μ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ x' _ ↦ x'
  let σ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ _ _ ↦ 0
  let γ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → NonZeroEuclidean 1 → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ _ _ _ ↦ 0
  have hH1 : SatisfiesCoeffH1 1 μ σ γ := satisfiesCoeffH1_iff.mpr
    ⟨measurable_fst.comp (measurable_snd.comp measurable_snd), measurable_const, measurable_const,
      fun _ _ _ _ ↦ ⟨continuousOn_const, continuousOn_const, continuousOn_const⟩⟩
  have hH2 : SatisfiesCoeffH2 1 1 μ σ :=
    satisfiesCoeffH2_iff.mpr ⟨one_pos, fun _ _ _ x₁ x₁' x₂ x₂' ↦ by
      dsimp [μ, σ]
      simp only [sub_self, norm_zero, add_zero, one_mul]
      linarith [norm_nonneg (x₁ - x₂)]⟩
  have hH3 : SatisfiesCoeffH3 1 diracLevyMeasure (fun _ ↦ 0) γ :=
    satisfiesCoeffH3_iff.mpr ⟨fun _ ↦ le_rfl, by simp, fun _ _ _ _ _ _ _ _ ↦ by simp [γ]⟩
  have hH4 : SatisfiesCoeffH4 1 1 μ σ γ := satisfiesCoeffH4_iff.mpr ⟨one_pos, fun _ _ _ x x' e ↦ by
    dsimp [μ, σ, γ]
    simp only [norm_zero, add_zero, one_mul]
    exact ⟨by linarith [norm_nonneg x], by positivity⟩⟩
  let ζ : CanonicalOmega 2 1 → EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ if ω ∈ canonicalHalfEvent then unitVecE1 else -unitVecE1
  let ζ' : CanonicalOmega 2 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ unitVecE1
  have hζ_eq : ζ = canonicalHalfEvent.indicator (fun _ ↦ unitVecE1) +
      (canonicalHalfEventᶜ).indicator (fun _ ↦ -unitVecE1) := by
    ext ω
    by_cases hω : ω ∈ canonicalHalfEvent <;> simp [ζ, hω]
  have hζ_m : StronglyMeasurable[ℱ 0] ζ := by
    rw [hζ_eq]
    have hE := measurableSet_filtration_canonicalHalfEvent diracLevyMeasure hF 0
    exact (stronglyMeasurable_const.indicator hE).add (stronglyMeasurable_const.indicator hE.compl)
  have hζ_L2 : MemLp ζ 2 P := by
    rw [hζ_eq]
    exact ((memLp_const unitVecE1).indicator
      measurableSet_ambient_canonicalHalfEvent.nullMeasurableSet).add
      ((memLp_const (-unitVecE1)).indicator
        measurableSet_ambient_canonicalHalfEvent.compl.nullMeasurableSet)
  have hζ_G : ∀ᵐ ω ∂P, ζ ω ∈ closure G := ae_of_all P fun ω ↦ by
    rw [closure_ball 0 one_ne_zero, mem_closedBall_zero_iff]
    by_cases hω : ω ∈ canonicalHalfEvent <;> simp [ζ, hω]
  have hζ_int0 : ∫ ω, ζ ω ∂P = 0 := by
    have hadd : ∫ ω, (canonicalHalfEvent.indicator (fun _ ↦ unitVecE1) ω +
        (canonicalHalfEventᶜ).indicator (fun _ ↦ -unitVecE1) ω) ∂P =
        ∫ ω, canonicalHalfEvent.indicator (fun _ ↦ unitVecE1) ω ∂P +
          ∫ ω, (canonicalHalfEventᶜ).indicator (fun _ ↦ -unitVecE1) ω ∂P :=
      integral_add
        ((memLp_const unitVecE1).indicator
          measurableSet_ambient_canonicalHalfEvent.nullMeasurableSet |>.integrable one_le_two)
        ((memLp_const (-unitVecE1)).indicator
          measurableSet_ambient_canonicalHalfEvent.compl.nullMeasurableSet |>.integrable one_le_two)
    rw [hζ_eq]
    dsimp only [Pi.add_apply]
    rw [hadd,
      integral_indicator measurableSet_ambient_canonicalHalfEvent,
      integral_indicator measurableSet_ambient_canonicalHalfEvent.compl,
      setIntegral_const, setIntegral_const, Measure.real, Measure.real,
      canonicalMeasure_canonicalHalfEvent diracLevyMeasure,
      canonicalMeasure_canonicalHalfEvent_compl diracLevyMeasure,
      ENNReal.toReal_ofReal (by norm_num)]
    module
  let A : ℝ≥0 → CanonicalOmega 2 1 → ℝ := fun _ _ ↦ 0
  have hsol : IsContReflectedMFSDEJumpSolution hF G φ μ σ γ 0 ζ (fun _ ω ↦ ζ ω) A := by
    refine (isContReflectedMFSDEJumpSolution_iff hF).mpr
      ⟨?_, ae_of_all P fun _ ↦ continuousOn_const⟩
    have hX_L4 : MemLp (fun ω ↦ sSup ((fun _ : ℝ≥0 ↦ ‖ζ ω‖) '' Set.Icc (0 : ℝ≥0) 1)) 4 P := by
      have heq : (fun ω ↦ sSup ((fun _ : ℝ≥0 ↦ ‖ζ ω‖) '' Set.Icc (0 : ℝ≥0) 1)) = fun _ ↦ 1 := by
        ext ω
        have hnorm : ‖ζ ω‖ = 1 := by by_cases hω : ω ∈ canonicalHalfEvent <;> simp [ζ, hω]
        simp_rw [hnorm]
        have hset : ((fun _ : ℝ≥0 ↦ (1 : ℝ)) '' Set.Icc (0 : ℝ≥0) 1) = {1} := by
          ext y
          simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
          constructor
          · rintro ⟨_, _, rfl⟩; rfl
          · rintro rfl; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
        rw [hset, csSup_singleton]
      rw [heq]
      exact memLp_const _
    have hμA0 : ∀ s ∈ Set.Icc (0 : ℝ≥0) 1,
        (stieltjesOfSegment (fun _ : ℝ≥0 ↦ (0 : ℝ)) 0 1).measure
          (Set.Ioc ((0 : ℝ≥0) : ℝ) (s : ℝ)) = 0 := fun s hs ↦ by
      rw [stieltjesOfSegment_measure_Ioc zero_le_one rfl (fun _ _ _ _ _ ↦ le_rfl)
        (fun _ _ ↦ continuousWithinAt_const) hs.1 hs.2, ENNReal.ofReal_zero]
    refine (isCadlagReflectedMFSDEJumpSolution_iff hF).mpr
      ⟨zero_le_one, hζ_m, hζ_L2, hζ_G, fun s ↦ hζ_m.mono (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ s)),
        fun _ ↦ stronglyMeasurable_const, ae_of_all P fun _ ↦ Continuous.isCadlag continuous_const,
        ae_of_all P fun ω _ _ ↦ by
          rw [closure_ball 0 one_ne_zero, mem_closedBall_zero_iff]
          by_cases hω : ω ∈ canonicalHalfEvent <;> simp [ζ, hω],
        hX_L4, ae_of_all P fun _ ↦
          ⟨rfl, fun _ _ _ _ _ ↦ le_rfl, Continuous.isCadlag continuous_const⟩,
        ae_of_all P fun _ s hs ↦ by
          dsimp only [A]
          exact (setIntegral_measure_zero _ (hμA0 s hs)).symm,
        0, 0, ?_, ?_, ?_⟩
    · simpa [σ] using zero_itoIntegral_spec hF
    · simpa [γ] using isCompensated_zero_vector_of_frame hF
    · refine ae_of_all P fun ω s hs ↦ ?_
      have hmr : (stieltjesOfSegment (fun _ : ℝ≥0 ↦ (0 : ℝ)) 0 1).measure.restrict
          (Set.Ioc ((0 : ℝ≥0) : ℝ) (s : ℝ)) = 0 :=
        Measure.restrict_eq_zero.mpr (hμA0 s hs)
      have hζ_int0' : ∫ ω, ζ ω ∂canonicalMeasure 2 1 diracLevyMeasure = 0 := hζ_int0
      dsimp only [A]
      simp only [μ, partialExpectation_def, hζ_int0']
      refine ⟨integrableOn_zero, ?_, ?_⟩
      · rw [IntegrableOn, hmr]
        exact integrable_zero_measure
      · rw [integral_zero, show (∫ r in Set.Ioc ((0 : ℝ≥0) : ℝ) (s : ℝ),
          gradient φ (ζ ω) ∂(stieltjesOfSegment (fun u ↦ 0) 0 1).measure) = 0 from
          setIntegral_measure_zero _ (hμA0 s hs)]
        simp only [Pi.zero_apply]
        module
  let A' : ℝ≥0 → CanonicalOmega 2 1 → ℝ := fun s _ ↦ ((min (1 : ℝ≥0) s : ℝ≥0) : ℝ)
  have hA'_mono : MonotoneOn (fun s : ℝ≥0 ↦ ((min (1 : ℝ≥0) s : ℝ≥0) : ℝ)) (Set.Icc 0 1) :=
    fun _ _ _ _ h ↦ NNReal.coe_le_coe.mpr (min_le_min le_rfl h)
  have hA'_cont : Continuous (fun s : ℝ≥0 ↦ ((min (1 : ℝ≥0) s : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.comp (continuous_const.min continuous_id)
  have hA'_rc : ∀ s ∈ Set.Ico (0 : ℝ≥0) 1,
      ContinuousWithinAt (fun u : ℝ≥0 ↦ ((min (1 : ℝ≥0) u : ℝ≥0) : ℝ)) (Set.Ici s) s :=
    fun s _ ↦ hA'_cont.continuousWithinAt
  have hsol' : IsContReflectedMFSDEJumpSolution hF G φ μ σ γ 0 ζ' (fun _ _ ↦ unitVecE1) A' := by
    refine (isContReflectedMFSDEJumpSolution_iff hF).mpr
      ⟨?_, ae_of_all P fun _ ↦ hA'_cont.continuousOn⟩
    have hX'_L4 : MemLp (fun _ : CanonicalOmega 2 1 ↦
        sSup ((fun _ : ℝ≥0 ↦ ‖unitVecE1‖) '' Set.Icc (0 : ℝ≥0) 1)) 4 P := by
      simp_rw [norm_unitVecE1]
      have hset : ((fun _ : ℝ≥0 ↦ (1 : ℝ)) '' Set.Icc (0 : ℝ≥0) 1) = {1} := by
        ext y; simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, _, rfl⟩; rfl
        · rintro rfl; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      rw [hset, csSup_singleton]
      exact memLp_const _
    refine (isCadlagReflectedMFSDEJumpSolution_iff hF).mpr
      ⟨zero_le_one, stronglyMeasurable_const, memLp_const _,
        ae_of_all P fun _ ↦ unitVecE1_mem_closure_ball1,
        fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const,
        ae_of_all P fun _ ↦ Continuous.isCadlag continuous_const,
        ae_of_all P fun _ _ _ ↦ unitVecE1_mem_closure_ball1,
        hX'_L4,
        ae_of_all P fun _ ↦ ⟨by simp [A'], hA'_mono, hA'_cont.isCadlag⟩,
        ae_of_all P fun ω s hs ↦ ?_,
        0, 0, ?_, ?_, ?_⟩
    · have hind : (frontier G).indicator (fun _ ↦ (1 : ℝ)) unitVecE1 = 1 :=
        Set.indicator_of_mem unitVecE1_mem_frontier_ball1 _
      simp_rw [hind]
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real,
        stieltjesOfSegment_measure_Ioc zero_le_one (by simp) hA'_mono hA'_rc hs.1 hs.2,
        ENNReal.toReal_ofReal (by positivity)]
    · simpa [σ] using zero_itoIntegral_spec hF
    · simpa [γ] using isCompensated_zero_vector_of_frame hF
    · refine ae_of_all P fun ω s hs ↦ ?_
      have hμ_meas : (stieltjesOfSegment (fun u ↦ A' u ω) 0 1).measure
          (Set.Ioc ((0 : ℝ≥0) : ℝ) (s : ℝ)) = ENNReal.ofReal (s : ℝ) := by
        rw [stieltjesOfSegment_measure_Ioc zero_le_one (by simp) hA'_mono hA'_rc hs.1 hs.2]
        simp [min_eq_right hs.2]
      have hfin : (stieltjesOfSegment (fun u ↦ A' u ω) 0 1).measure
          (Set.Ioc ((0 : ℝ≥0) : ℝ) (s : ℝ)) ≠ ⊤ := by
        rw [hμ_meas]; exact ENNReal.ofReal_ne_top
      simp only [μ, partialExpectation_const_left]
      refine ⟨integrableOn_const (by simp), integrableOn_const hfin, ?_⟩
      have hgrad : gradient φ unitVecE1 = -unitVecE1 := by
        rw [gradient_ballDefiningFn_of_norm_eq one_ne_zero norm_unitVecE1]
        simp
      simp_rw [hgrad]
      rw [setIntegral_const, setIntegral_const, Measure.real, Measure.real, hμ_meas,
        ENNReal.toReal_ofReal (NNReal.coe_nonneg s), Real.volume_Ioc, NNReal.coe_zero, sub_zero,
        ENNReal.toReal_ofReal (NNReal.coe_nonneg s)]
      simp only [Pi.zero_apply]
      module
  obtain ⟨C, _, hbound⟩ := hall hF hG hc₀ hConv hH1 hH2 hH3 hH4 (zero_le_one : (0 : ℝ≥0) ≤ 1)
    hsol hsol'
  have hsup_eq : (fun ω ↦ sSup ((fun s ↦ |A s ω - A' s ω| ^ 4) '' Set.Icc (0 : ℝ≥0) 1)) =
      fun _ ↦ 1 := by
    ext ω
    have hne : ((fun s ↦ |A s ω - A' s ω| ^ 4) '' Set.Icc (0 : ℝ≥0) 1).Nonempty :=
      ⟨|A 0 ω - A' 0 ω| ^ 4, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hle1 : ∀ s ∈ Set.Icc (0 : ℝ≥0) 1, |A s ω - A' s ω| ^ 4 ≤ 1 := fun s hs ↦ by
      have hs' : (s : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hs.2
      simp only [A, A', min_eq_right hs.2, zero_sub, abs_neg, abs_of_nonneg (NNReal.coe_nonneg s)]
      exact pow_le_one₀ (NNReal.coe_nonneg s) hs'
    refine le_antisymm (csSup_le hne fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ hle1 s hs) ?_
    have h1_mem : (1 : ℝ) ∈ (fun s ↦ |A s ω - A' s ω| ^ 4) '' Set.Icc (0 : ℝ≥0) 1 :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [A, A']⟩
    exact le_csSup ⟨1, by rintro _ ⟨s, hs, rfl⟩; exact hle1 s hs⟩ h1_mem
  have hint_sup : Integrable
      (fun ω ↦ sSup ((fun s ↦ |A s ω - A' s ω| ^ 4) '' Set.Icc (0 : ℝ≥0) 1)) P := by
    rw [hsup_eq]
    exact integrable_const 1
  have hint_rhs : Integrable (fun ω ↦ C * ‖ζ ω - ζ' ω‖ ^ 4) P := by
    refine (((memLp_const (C * 16)).indicator
      measurableSet_ambient_canonicalHalfEvent.compl.nullMeasurableSet).integrable
      one_le_two).congr (ae_of_all P fun ω ↦ ?_)
    by_cases hω : ω ∈ canonicalHalfEvent
    · simp [ζ, ζ', hω]
    · have hnorm : ‖-unitVecE1 - unitVecE1‖ = 2 := by
        rw [show -unitVecE1 - unitVecE1 = (-2 : ℝ) • unitVecE1 by module, norm_smul,
          Real.norm_eq_abs, norm_unitVecE1]
        norm_num
      simp only [ζ, ζ', hω, ↓reduceIte, hnorm, Set.indicator_of_mem (Set.mem_compl hω)]
      ring
  have hle_set : ∫ ω in canonicalHalfEvent,
      P[fun ω ↦ sSup ((fun s ↦ |A s ω - A' s ω| ^ 4) '' Set.Icc (0 : ℝ≥0) 1) | ℱ 0] ω ∂P ≤
      ∫ ω in canonicalHalfEvent, C * ‖ζ ω - ζ' ω‖ ^ 4 ∂P :=
    setIntegral_mono_ae (integrable_condExp.integrableOn) hint_rhs.integrableOn hbound
  rw [setIntegral_condExp (ℱ.le 0) hint_sup
    (measurableSet_filtration_canonicalHalfEvent diracLevyMeasure hF 0)] at hle_set
  have hlhs : ∫ ω in canonicalHalfEvent,
      sSup ((fun s ↦ |A s ω - A' s ω| ^ 4) '' Set.Icc (0 : ℝ≥0) 1) ∂P = 1 / 2 := by
    rw [hsup_eq, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      canonicalMeasure_canonicalHalfEvent, ENNReal.toReal_ofReal (by norm_num)]
  have hrhs : ∫ ω in canonicalHalfEvent, C * ‖ζ ω - ζ' ω‖ ^ 4 ∂P = 0 := by
    have hcongr : Set.EqOn (fun ω ↦ C * ‖ζ ω - ζ' ω‖ ^ 4) (fun _ ↦ 0) canonicalHalfEvent :=
      fun ω hω ↦ by simp [ζ, ζ', hω]
    rw [setIntegral_congr_fun measurableSet_ambient_canonicalHalfEvent hcongr, integral_zero]
  rw [hlhs, hrhs] at hle_set
  norm_num at hle_set

/-- **Refutation of Theorem 4.1(iii) (`\label{prop estim X}`)**:
on the convex ball `Metric.ball 0 1 ⊂ ℝ²` with `ζ = 0`, `μ(r, x', x) = (1/2) (e₁ - x)`, `σ = 0`,
`γ(r, x', x, e) = (1/2) (e₁ - x)`, `λ = δ_{e₀}`, the pure-jump process `pureJumpBallX` with
continuous local time `A ≡ 0` satisfies `IsContReflectedMFSDEJumpSolution`, yet has
`𝔼[sup_{s ∈ [0, θ]} ‖X_s - ζ‖² | ℱ₀] ≥ (1/4)(1 - e^{-θ}) ≰ C θ²` for small `θ > 0`. -/
theorem not_theorem4_1_part_iii :
    ¬ (∀ {d k : ℕ} {T : ℝ≥0} {Ω : Type} {ℱ₀ mΩ : MeasurableSpace Ω}
        {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {W : Fin d → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
        {lam : Measure (NonZeroEuclidean k)}
        (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam)
        {G : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {c₀ C₀ : ℝ}
        (_ : IsSmoothDefiningDomain G φ) (_ : SatisfiesBoundaryCond G φ c₀)
        (_ : Convex ℝ G) (_ : SatisfiesConvexBoundaryCond G φ)
        {μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)}
        {σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          Matrix (Fin d) (Fin d) ℝ}
        {γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          NonZeroEuclidean k → EuclideanSpace ℝ (Fin d)}
        {ρ : NonZeroEuclidean k → ℝ}
        (_ : SatisfiesCoeffH1 T μ σ γ) (_ : SatisfiesCoeffH2 T C₀ μ σ)
        (_ : SatisfiesCoeffH3 T lam ρ γ) (_ : SatisfiesCoeffH4 T C₀ μ σ γ)
        {t : ℝ≥0} (_ : t ≤ T) {ζ : Ω → EuclideanSpace ℝ (Fin d)}
        {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {A : ℝ≥0 → Ω → ℝ}
        (_ : IsContReflectedMFSDEJumpSolution hF G φ μ σ γ t ζ X A),
        ∃ C : ℝ, 0 < C ∧ ∀ θ : ℝ≥0, θ ≤ T - t →
          P[fun ω ↦ sSup ((fun s ↦ ‖X s ω - ζ ω‖ ^ 2) '' Set.Icc t (t + θ)) | ℱ t] ≤ᵐ[P]
            fun _ ↦ C * (θ : ℝ) ^ 2) := by
  intro hall
  let hF := isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide)
    one_pos diracLevyMeasure diracLevyMeasure_isLevyIntensity
  let G := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  let φ := ballDefiningFn 2 1
  have hG : IsSmoothDefiningDomain G φ := isSmoothDefiningDomain_ball (d := 2) (by decide) one_pos
  obtain ⟨c₀, hc₀⟩ := exists_satisfiesBoundaryCond_of_isSmoothDefiningDomain hG
  have hConv_G : Convex ℝ G := convex_ball 0 1
  have hConv : SatisfiesConvexBoundaryCond G φ :=
    satisfiesConvexBoundaryCond_ball (d := 2) (by decide) one_pos
  let μ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ _ x ↦ (1 / 2 : ℝ) • (unitVecE1 - x)
  let σ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ _ _ ↦ 0
  let γ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → NonZeroEuclidean 1 → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ _ x _ ↦ (1 / 2 : ℝ) • (unitVecE1 - x)
  have hm_f : Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • (unitVecE1 - y)) :=
    by fun_prop
  have hH1 : SatisfiesCoeffH1 1 μ σ γ := satisfiesCoeffH1_iff.mpr
    ⟨hm_f.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)), measurable_const,
      hm_f.comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))),
      fun _ _ _ _ ↦ ⟨continuousOn_const, continuousOn_const, continuousOn_const⟩⟩
  have hH2 : SatisfiesCoeffH2 1 1 μ σ :=
    satisfiesCoeffH2_iff.mpr ⟨one_pos, fun _ _ _ x₁ x₁' x₂ x₂' ↦ by
      dsimp [μ, σ]
      rw [show (1 / 2 : ℝ) • (unitVecE1 - x₁) - (1 / 2 : ℝ) • (unitVecE1 - x₂) =
          (1 / 2 : ℝ) • (x₂ - x₁) by module,
        norm_smul, Real.norm_of_nonneg (by norm_num), norm_sub_rev, sub_self, norm_zero, add_zero,
        one_mul]
      linarith [norm_nonneg (x₁' - x₂'), norm_nonneg (x₁ - x₂)]⟩
  have hH3 : SatisfiesCoeffH3 1 diracLevyMeasure (fun _ ↦ (1 / 2 : ℝ)) γ :=
    satisfiesCoeffH3_iff.mpr ⟨fun _ ↦ by norm_num, integrable_const _,
      fun _ _ _ x₁ x₁' x₂ x₂' _ ↦ by
        dsimp [γ]
        rw [show (1 / 2 : ℝ) • (unitVecE1 - x₁) - (1 / 2 : ℝ) • (unitVecE1 - x₂) =
            (1 / 2 : ℝ) • (x₂ - x₁) by module,
          norm_smul, Real.norm_of_nonneg (by norm_num), norm_sub_rev]
        linarith [norm_nonneg (x₁' - x₂')]⟩
  have hH4 : SatisfiesCoeffH4 1 1 μ σ γ :=
    satisfiesCoeffH4_iff.mpr ⟨one_pos, fun _ _ _ x x' e ↦ by
      dsimp [μ, σ, γ]
      have hsub : ‖(1 / 2 : ℝ) • (unitVecE1 - x)‖ ≤ (1 / 2 : ℝ) * (1 + ‖x‖) := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left
          ((norm_sub_le unitVecE1 x).trans_eq (by rw [norm_unitVecE1])) (by norm_num)
      rw [norm_zero, add_zero, one_mul]
      exact ⟨by linarith [norm_nonneg x, norm_nonneg x'],
        by linarith [norm_nonneg x, norm_nonneg x', norm_nonneg e.1]⟩⟩
  obtain ⟨C, hC_pos, hbound⟩ := hall hF hG hc₀ hConv_G hConv hH1 hH2 hH3 hH4
    (zero_le_one : (0 : ℝ≥0) ≤ 1) pureJumpBall_isContSolution
  exact pureJumpBall_not_theta_sq C hC_pos hbound

/-- **Refutation of Theorem 4.1(iv) (`\label{prop estim X}`)**:
even for genuine continuous-`A` reflected solutions (`IsContReflectedMFSDEJumpSolution`) on
the convex 1D ball `Metric.ball 0 1 ⊂ ℝ¹`, the Brownian Skorokhod construction
`(brownianSkorokhodX, brownianSkorokhodA)` with `ζ = e₁ ∈ ∂B(0, 1)`, `μ = 0`, `γ = 0`, and
continuous adapted diffusion `σ_r = (2 - 8 M_r)₊ ∧ 1` satisfies `𝔼[A_θ² | ℱ₀] ≥ θ/4` for
small `θ > 0`, contradicting `𝔼[|A_{t+θ}|² | ℱ_t] ≤ C θ²`. -/
theorem not_theorem4_1_part_iv :
    ¬ (∀ {d k : ℕ} {T : ℝ≥0} {Ω : Type} {ℱ₀ mΩ : MeasurableSpace Ω}
        {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {W : Fin d → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
        {lam : Measure (NonZeroEuclidean k)}
        (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam)
        {G : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {c₀ C₀ : ℝ}
        (_ : IsSmoothDefiningDomain G φ) (_ : SatisfiesBoundaryCond G φ c₀)
        (_ : Convex ℝ G) (_ : SatisfiesConvexBoundaryCond G φ)
        {μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)}
        {σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          Matrix (Fin d) (Fin d) ℝ}
        {γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          NonZeroEuclidean k → EuclideanSpace ℝ (Fin d)}
        {ρ : NonZeroEuclidean k → ℝ}
        (_ : SatisfiesCoeffH1 T μ σ γ) (_ : SatisfiesCoeffH2 T C₀ μ σ)
        (_ : SatisfiesCoeffH3 T lam ρ γ) (_ : SatisfiesCoeffH4 T C₀ μ σ γ)
        {t : ℝ≥0} (_ : t ≤ T) {ζ : Ω → EuclideanSpace ℝ (Fin d)}
        {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {A : ℝ≥0 → Ω → ℝ}
        (_ : IsContReflectedMFSDEJumpSolution hF G φ μ σ γ t ζ X A),
        ∃ C : ℝ, 0 < C ∧ ∀ θ : ℝ≥0, θ ≤ T - t →
          P[fun ω ↦ (A (t + θ) ω) ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ C * (θ : ℝ) ^ 2) := by
  intro hall
  let hF := isReflectedMFSDEFrame_canonical (d := 1) (k := 1) (T := 1) one_pos one_pos one_pos
    diracLevyMeasure diracLevyMeasure_isLevyIntensity
  let G := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1
  let φ := ballDefiningFn 1 1
  have hG : IsSmoothDefiningDomain G φ := isSmoothDefiningDomain_ball (d := 1) one_pos one_pos
  obtain ⟨c₀, hc₀⟩ := exists_satisfiesBoundaryCond_of_isSmoothDefiningDomain hG
  have hConv_G : Convex ℝ G := convex_ball 0 1
  have hConv : SatisfiesConvexBoundaryCond G φ :=
    satisfiesConvexBoundaryCond_ball (d := 1) one_pos one_pos
  rcases brownianSkorokhod_coeffs_satisfy with ⟨hH1, hH2, hH3, hH4⟩
  obtain ⟨C, hC_pos, hbound⟩ := hall hF hG hc₀ hConv_G hConv hH1 hH2 hH3 hH4
    (zero_le_one : (0 : ℝ≥0) ≤ 1) brownianSkorokhod_isContSolution
  exact brownianSkorokhod_not_theta_sq C hC_pos hbound

/-- **Full refutation of Theorem 4.1 (`\label{prop estim X}`)**:
combines the failures of parts `(i)`, `(ii)`, `(iii)`, and `(iv)`. -/
theorem not_theorem4_1 :
    (¬ (∀ {d k : ℕ} {T : ℝ≥0} {Ω : Type} {ℱ₀ mΩ : MeasurableSpace Ω}
        {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {W : Fin d → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
        {lam : Measure (NonZeroEuclidean k)}
        (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam)
        {G : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {c₀ C₀ : ℝ}
        (_ : IsSmoothDefiningDomain G φ) (_ : SatisfiesBoundaryCond G φ c₀)
        (_ : SatisfiesConvexBoundaryCond G φ)
        {μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)}
        {σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          Matrix (Fin d) (Fin d) ℝ}
        {γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          NonZeroEuclidean k → EuclideanSpace ℝ (Fin d)}
        {ρ : NonZeroEuclidean k → ℝ}
        (_ : SatisfiesCoeffH1 T μ σ γ) (_ : SatisfiesCoeffH2 T C₀ μ σ)
        (_ : SatisfiesCoeffH3 T lam ρ γ) (_ : SatisfiesCoeffH4 T C₀ μ σ γ)
        {t : ℝ≥0} (_ : t ≤ T) {ζ ζ' : Ω → EuclideanSpace ℝ (Fin d)}
        {X X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {A A' : ℝ≥0 → Ω → ℝ}
        (_ : IsContReflectedMFSDEJumpSolution hF G φ μ σ γ t ζ X A)
        (_ : IsContReflectedMFSDEJumpSolution hF G φ μ σ γ t ζ' X' A'),
        ∃ C : ℝ, 0 < C ∧
          P[fun ω ↦ sSup ((fun s ↦ ‖X s ω - X' s ω‖ ^ 4) '' Set.Icc t T) | ℱ t] ≤ᵐ[P]
            fun ω ↦ C * ‖ζ ω - ζ' ω‖ ^ 4)) ∧
    (¬ (∀ {d k : ℕ} {T : ℝ≥0} {Ω : Type} {ℱ₀ mΩ : MeasurableSpace Ω}
        {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {W : Fin d → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
        {lam : Measure (NonZeroEuclidean k)}
        (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam)
        {G : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {c₀ C₀ : ℝ}
        (_ : IsSmoothDefiningDomain G φ) (_ : SatisfiesBoundaryCond G φ c₀)
        (_ : SatisfiesConvexBoundaryCond G φ)
        {μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)}
        {σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          Matrix (Fin d) (Fin d) ℝ}
        {γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          NonZeroEuclidean k → EuclideanSpace ℝ (Fin d)}
        {ρ : NonZeroEuclidean k → ℝ}
        (_ : SatisfiesCoeffH1 T μ σ γ) (_ : SatisfiesCoeffH2 T C₀ μ σ)
        (_ : SatisfiesCoeffH3 T lam ρ γ) (_ : SatisfiesCoeffH4 T C₀ μ σ γ)
        {t : ℝ≥0} (_ : t ≤ T) {ζ ζ' : Ω → EuclideanSpace ℝ (Fin d)}
        {X X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {A A' : ℝ≥0 → Ω → ℝ}
        (_ : IsContReflectedMFSDEJumpSolution hF G φ μ σ γ t ζ X A)
        (_ : IsContReflectedMFSDEJumpSolution hF G φ μ σ γ t ζ' X' A'),
        ∃ C : ℝ, 0 < C ∧
          P[fun ω ↦ sSup ((fun s ↦ |A s ω - A' s ω| ^ 4) '' Set.Icc t T) | ℱ t] ≤ᵐ[P]
            fun ω ↦ C * ‖ζ ω - ζ' ω‖ ^ 4)) ∧
    (¬ (∀ {d k : ℕ} {T : ℝ≥0} {Ω : Type} {ℱ₀ mΩ : MeasurableSpace Ω}
        {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {W : Fin d → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
        {lam : Measure (NonZeroEuclidean k)}
        (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam)
        {G : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {c₀ C₀ : ℝ}
        (_ : IsSmoothDefiningDomain G φ) (_ : SatisfiesBoundaryCond G φ c₀)
        (_ : Convex ℝ G) (_ : SatisfiesConvexBoundaryCond G φ)
        {μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)}
        {σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          Matrix (Fin d) (Fin d) ℝ}
        {γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          NonZeroEuclidean k → EuclideanSpace ℝ (Fin d)}
        {ρ : NonZeroEuclidean k → ℝ}
        (_ : SatisfiesCoeffH1 T μ σ γ) (_ : SatisfiesCoeffH2 T C₀ μ σ)
        (_ : SatisfiesCoeffH3 T lam ρ γ) (_ : SatisfiesCoeffH4 T C₀ μ σ γ)
        {t : ℝ≥0} (_ : t ≤ T) {ζ : Ω → EuclideanSpace ℝ (Fin d)}
        {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {A : ℝ≥0 → Ω → ℝ}
        (_ : IsContReflectedMFSDEJumpSolution hF G φ μ σ γ t ζ X A),
        ∃ C : ℝ, 0 < C ∧ ∀ θ : ℝ≥0, θ ≤ T - t →
          P[fun ω ↦ sSup ((fun s ↦ ‖X s ω - ζ ω‖ ^ 2) '' Set.Icc t (t + θ)) | ℱ t] ≤ᵐ[P]
            fun _ ↦ C * (θ : ℝ) ^ 2)) ∧
    (¬ (∀ {d k : ℕ} {T : ℝ≥0} {Ω : Type} {ℱ₀ mΩ : MeasurableSpace Ω}
        {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {W : Fin d → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
        {lam : Measure (NonZeroEuclidean k)}
        (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam)
        {G : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {c₀ C₀ : ℝ}
        (_ : IsSmoothDefiningDomain G φ) (_ : SatisfiesBoundaryCond G φ c₀)
        (_ : Convex ℝ G) (_ : SatisfiesConvexBoundaryCond G φ)
        {μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)}
        {σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          Matrix (Fin d) (Fin d) ℝ}
        {γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          NonZeroEuclidean k → EuclideanSpace ℝ (Fin d)}
        {ρ : NonZeroEuclidean k → ℝ}
        (_ : SatisfiesCoeffH1 T μ σ γ) (_ : SatisfiesCoeffH2 T C₀ μ σ)
        (_ : SatisfiesCoeffH3 T lam ρ γ) (_ : SatisfiesCoeffH4 T C₀ μ σ γ)
        {t : ℝ≥0} (_ : t ≤ T) {ζ : Ω → EuclideanSpace ℝ (Fin d)}
        {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {A : ℝ≥0 → Ω → ℝ}
        (_ : IsContReflectedMFSDEJumpSolution hF G φ μ σ γ t ζ X A),
        ∃ C : ℝ, 0 < C ∧ ∀ θ : ℝ≥0, θ ≤ T - t →
          P[fun ω ↦ (A (t + θ) ω) ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ C * (θ : ℝ) ^ 2)) :=
  ⟨not_theorem4_1_part_i, not_theorem4_1_part_ii, not_theorem4_1_part_iii,
    not_theorem4_1_part_iv⟩

end Theorem4_1

/-! ### 4. Joint Non-Vacuity for Theorem 4.1 Counterexample Hypotheses -/

section NonVacuity

/-- Joint non-vacuity witness showing that the mean-field drift `μ(x', x) = x'` setup in the
Theorem 4.1(i)/(ii) counterexamples simultaneously satisfies all standing Section 2 and Section 4
hypotheses. -/
theorem exists_nonempty_theorem4_1_witnesses :
    ∃ (c₀ : ℝ),
      IsReflectedMFSDEFrame 2 1 1 (canonicalInitSigma 2 1 diracLevyMeasure)
        (canonicalFiltration 2 1 diracLevyMeasure) (canonicalMeasure 2 1 diracLevyMeasure)
        (canonicalBrownian 2 1) (canonicalPoisson 2 1) diracLevyMeasure ∧
      IsSmoothDefiningDomain (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (ballDefiningFn 2 1) ∧
      SatisfiesBoundaryCond (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (ballDefiningFn 2 1) c₀ ∧
      SatisfiesConvexBoundaryCond (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (ballDefiningFn 2 1) ∧
      SatisfiesCoeffH1 1
        (fun (_ : CanonicalOmega 2 1 × CanonicalOmega 2 1) _ x' _ ↦ x')
        (fun _ _ _ _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ _ _ _ (_ : NonZeroEuclidean 1) ↦ (0 : EuclideanSpace ℝ (Fin 2))) ∧
      SatisfiesCoeffH2 1 1
        (fun (_ : CanonicalOmega 2 1 × CanonicalOmega 2 1) _ x' _ ↦ x')
        (fun _ _ _ _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      SatisfiesCoeffH3 1 diracLevyMeasure (fun _ ↦ 0)
        (fun (_ : CanonicalOmega 2 1 × CanonicalOmega 2 1) _ _ _ (_ : NonZeroEuclidean 1) ↦
          (0 : EuclideanSpace ℝ (Fin 2))) ∧
      SatisfiesCoeffH4 1 1
        (fun (_ : CanonicalOmega 2 1 × CanonicalOmega 2 1) _ x' _ ↦ x')
        (fun _ _ _ _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ _ _ _ (_ : NonZeroEuclidean 1) ↦ (0 : EuclideanSpace ℝ (Fin 2))) := by
  have hG : IsSmoothDefiningDomain (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (ballDefiningFn 2 1) := isSmoothDefiningDomain_ball (d := 2) (by decide) one_pos
  obtain ⟨c₀, hc₀⟩ := exists_satisfiesBoundaryCond_of_isSmoothDefiningDomain hG
  refine ⟨c₀,
    isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide) one_pos
      diracLevyMeasure diracLevyMeasure_isLevyIntensity,
    hG, hc₀, satisfiesConvexBoundaryCond_ball (d := 2) (by decide) one_pos,
    satisfiesCoeffH1_iff.mpr
      ⟨measurable_fst.comp (measurable_snd.comp measurable_snd), measurable_const, measurable_const,
        fun _ _ _ _ ↦ ⟨continuousOn_const, continuousOn_const, continuousOn_const⟩⟩,
    satisfiesCoeffH2_iff.mpr ⟨one_pos, fun _ _ _ x₁ x₁' x₂ x₂' ↦ by
      simp only [sub_self, norm_zero, add_zero, one_mul]
      linarith [norm_nonneg (x₁ - x₂)]⟩,
    satisfiesCoeffH3_iff.mpr ⟨fun _ ↦ le_rfl, by simp, fun _ _ _ _ _ _ _ _ ↦ by simp⟩,
    satisfiesCoeffH4_iff.mpr ⟨one_pos, fun _ _ _ x x' e ↦ ⟨by
      simp only [norm_zero, add_zero, one_mul]
      linarith [norm_nonneg x], by
      rw [norm_zero]
      linarith [norm_nonneg x, norm_nonneg x', norm_nonneg e.1]⟩⟩⟩

end NonVacuity

end Papers.arxiv_2606_18433
