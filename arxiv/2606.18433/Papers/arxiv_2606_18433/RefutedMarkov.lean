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

public import Papers.arxiv_2606_18433.LinearJumpBallExample

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Refutation of Section 5 Markov Property and Decoupled Existence (`arXiv:2606.18433`)

Formalizes standard-Lean-axiom refutations of the Section 5 Markov property (Proposition 1) and
decoupled continuous-`A` existence claim (`\eqref{008}`, line 396) of Mohammed Elhachemy, *On a
class of Reflected Mean-Field Stochastic Differential Equations with jumps* (`arXiv:2606.18433`):

* `Papers.«arxiv-2606.18433».not_sec5_prop1`: refutes Section 5 Proposition 1 (Markov property
  identity `𝔼(g(X_s^{t,ζ}) | ℱ_t) = 𝔼(g(X_s^{s, X_s^{t,ζ}}))`, lines 378–383).
* `Papers.«arxiv-2606.18433».cadlag_ball1_drift3_jump3`: explicit càdlàg solution on `ball 0 1`
  with constant `μ = 3 e₁, σ = 0, γ = 3 e₁`.
* `Papers.«arxiv-2606.18433».not_sec5_decoupled_existence`: refutes the Section 5 line 396 claim
  that the decoupled equation `\eqref{008}` admits a continuous-`A` solution given a convex domain
  and a continuous-`A₀` solution `(X₀, A₀)` of `\eqref{eq.01}`.

## Source correspondence

* `MF_SDEJ_280626.tex`: Section 5 (`\label{sec5}`, Proposition 1
  at lines 378–383, `\eqref{008}` at lines 386–397).

## Formalization notes

See `README.md#formalization-notes` for full documentation of the refuted claims.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2606_18433

/-! ### 1. Refutation of Section 5 Proposition 1 (Markov Property Identity) -/

section Sec5Prop1

/-- **Refutation of Section 5 Proposition 1 (lines 378–383)**:
with `μ = 0, σ = 0, γ = 0` on `Metric.ball 0 2`, `t = 0 < s = 1 = T`, `ζ = 1_E • e₁` for an
`ℱ₀`-measurable set `E` of probability `1/2`, and `g(x) = min 1 ‖x‖`, the left-hand side
`𝔼[g(X_1^{0,ζ}) | ℱ₀] = g(ζ)` is non-constant (`1` on `E`, `0` on `Eᶜ`), whereas the right-hand
side `𝔼[g(X_1^{1, X_1^{0,ζ}})]` is the deterministic constant `1/2`. -/
theorem not_sec5_prop1 :
    ¬ (∀ {d k : ℕ} {T : ℝ≥0} {Ω : Type} {ℱ₀ mΩ : MeasurableSpace Ω}
        {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {W : Fin d → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
        {lam : Measure (NonZeroEuclidean k)}
        (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam)
        {G : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {c₀ C : ℝ}
        (_ : IsSmoothDefiningDomain G φ) (_ : SatisfiesBoundaryCond G φ c₀)
        {μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)}
        {σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          Matrix (Fin d) (Fin d) ℝ}
        {γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          NonZeroEuclidean k → EuclideanSpace ℝ (Fin d)}
        {ρ : NonZeroEuclidean k → ℝ}
        (_ : SatisfiesCoeffH1 T μ σ γ) (_ : SatisfiesCoeffH2 T C μ σ)
        (_ : SatisfiesCoeffH3 T lam ρ γ) (_ : SatisfiesCoeffH4 T C μ σ γ)
        {g : EuclideanSpace ℝ (Fin d) → ℝ} (_ : Measurable g) (_ : ∃ M : ℝ, ∀ x, |g x| ≤ M)
        {t s : ℝ≥0} (_ : t ≤ s) (_ : s ≤ T) {ζ : Ω → EuclideanSpace ℝ (Fin d)}
        (_ : StronglyMeasurable[ℱ t] ζ) (_ : MemLp ζ 2 P) (_ : ∀ᵐ ω ∂P, ζ ω ∈ closure G)
        {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {A : ℝ≥0 → Ω → ℝ}
        (_ : IsContReflectedMFSDEJumpSolution hF G φ μ σ γ t ζ X A)
        {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {B : ℝ≥0 → Ω → ℝ}
        (_ : IsContReflectedMFSDEJumpSolution hF G φ μ σ γ s (X s) Y B),
        P[fun ω ↦ g (X s ω) | ℱ t] =ᵐ[P] fun _ ↦ ∫ ω, g (Y s ω) ∂P) := by
  intro hall
  let hF := isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide)
    one_pos diracLevyMeasure diracLevyMeasure_isLevyIntensity
  let P := canonicalMeasure 2 1 diracLevyMeasure
  let ℱ := canonicalFiltration 2 1 diracLevyMeasure
  let G := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2
  let φ := ballDefiningFn 2 2
  have hG : IsSmoothDefiningDomain G φ :=
    isSmoothDefiningDomain_ball (d := 2) (by decide) (by norm_num)
  obtain ⟨c₀, hc₀⟩ := exists_satisfiesBoundaryCond_of_isSmoothDefiningDomain hG
  let μ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ _ _ ↦ 0
  let σ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ _ _ ↦ 0
  let γ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → NonZeroEuclidean 1 → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ _ _ _ ↦ 0
  have hH1 : SatisfiesCoeffH1 1 μ σ γ :=
    measurable_const_H1 1 0 0 (fun _ ↦ 0) measurable_const
  have hH2 : SatisfiesCoeffH2 1 1 μ σ := satisfiesCoeffH2_iff.mpr
    ⟨one_pos, fun _ _ _ x₁ x₁' x₂ x₂' ↦ by
      dsimp [μ, σ]
      simp only [sub_self, norm_zero, add_zero]
      positivity⟩
  have hH3 : SatisfiesCoeffH3 1 diracLevyMeasure (fun _ ↦ 0) γ :=
    satisfiesCoeffH3_iff.mpr ⟨fun _ ↦ le_rfl, by simp, fun _ _ _ _ _ _ _ _ ↦ by simp [γ]⟩
  have hH4 : SatisfiesCoeffH4 1 1 μ σ γ := satisfiesCoeffH4_iff.mpr
    ⟨one_pos, fun _ _ _ x x' e ↦ by
      simp only [μ, σ, γ, norm_zero, add_zero]
      exact ⟨by positivity, by positivity⟩⟩
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ min 1 ‖x‖
  have hg_meas : Measurable g := (continuous_const.min continuous_norm).measurable
  have hg_bdd : ∃ M : ℝ, ∀ x, |g x| ≤ M := ⟨1, fun x ↦ by
    dsimp only [g]
    rw [abs_of_nonneg (le_min zero_le_one (norm_nonneg x))]
    exact min_le_left _ _⟩
  let ζ : CanonicalOmega 2 1 → EuclideanSpace ℝ (Fin 2) :=
    canonicalHalfEvent.indicator (fun _ ↦ unitVecE1)
  have hζ_m0 : StronglyMeasurable[ℱ 0] ζ :=
    stronglyMeasurable_const.indicator
      (measurableSet_filtration_canonicalHalfEvent diracLevyMeasure hF 0)
  have hζ_m1 : StronglyMeasurable[ℱ 1] ζ := hζ_m0.mono (ℱ.mono (bot_le : (0 : ℝ≥0) ≤ 1))
  have hζ_L2 : MemLp ζ 2 P :=
    (memLp_const unitVecE1).indicator measurableSet_ambient_canonicalHalfEvent.nullMeasurableSet
  have hζ_G : ∀ᵐ ω ∂P, ζ ω ∈ closure G := ae_of_all P fun ω ↦ by
    rw [closure_ball 0 (by norm_num), mem_closedBall_zero_iff]
    by_cases hω : ω ∈ canonicalHalfEvent <;> simp [ζ, hω]
  let X : ℝ≥0 → CanonicalOmega 2 1 → EuclideanSpace ℝ (Fin 2) := fun _ ω ↦ ζ ω
  let A : ℝ≥0 → CanonicalOmega 2 1 → ℝ := fun _ _ ↦ 0
  have hX_L4 : MemLp (fun ω ↦ sSup ((fun _ : ℝ≥0 ↦ ‖ζ ω‖) '' Set.Icc (0 : ℝ≥0) 1)) 4 P := by
    have heq : (fun ω ↦ sSup ((fun _ : ℝ≥0 ↦ ‖ζ ω‖) '' Set.Icc (0 : ℝ≥0) 1)) =
        canonicalHalfEvent.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      have hset : ((fun _ : ℝ≥0 ↦ ‖ζ ω‖) '' Set.Icc (0 : ℝ≥0) 1) = {‖ζ ω‖} := by
        ext y
        simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, h.symm⟩⟩
      rw [hset, csSup_singleton]
      by_cases hω : ω ∈ canonicalHalfEvent <;> simp [ζ, hω]
    rw [heq]
    exact (memLp_const (1 : ℝ)).indicator measurableSet_ambient_canonicalHalfEvent.nullMeasurableSet
  have hsol0 : IsContReflectedMFSDEJumpSolution hF G φ μ σ γ 0 ζ X A := by
    have hμA0 : ∀ s ∈ Set.Icc (0 : ℝ≥0) 1,
        (stieltjesOfSegment (fun _ : ℝ≥0 ↦ (0 : ℝ)) 0 1).measure
          (Set.Ioc ((0 : ℝ≥0) : ℝ) (s : ℝ)) = 0 := fun s hs ↦ by
      rw [stieltjesOfSegment_measure_Ioc zero_le_one rfl (fun _ _ _ _ _ ↦ le_rfl)
        (fun _ _ ↦ continuousWithinAt_const) hs.1 hs.2, ENNReal.ofReal_zero]
    refine (isContReflectedMFSDEJumpSolution_iff hF).mpr
      ⟨?_, ae_of_all P fun _ ↦ continuousOn_const⟩
    refine (isCadlagReflectedMFSDEJumpSolution_iff hF).mpr
      ⟨zero_le_one, hζ_m0, hζ_L2, hζ_G,
        fun s ↦ hζ_m0.mono (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ s)),
        fun _ ↦ stronglyMeasurable_const,
        ae_of_all P fun _ ↦ Continuous.isCadlag continuous_const,
        ae_of_all P fun ω _ _ ↦ by
          rw [closure_ball 0 (by norm_num), mem_closedBall_zero_iff]
          by_cases hω : ω ∈ canonicalHalfEvent <;> simp [X, ζ, hω],
        hX_L4,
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
      simp only [μ, partialExpectation_const_left, X, A]
      refine ⟨integrableOn_zero, ?_, ?_⟩
      · rw [IntegrableOn, hmr]
        exact integrable_zero_measure
      · rw [integral_zero, show (∫ r in Set.Ioc ((0 : ℝ≥0) : ℝ) (s : ℝ),
          gradient φ (ζ ω) ∂(stieltjesOfSegment (fun u ↦ 0) 0 1).measure) = 0 from
          setIntegral_measure_zero _ (hμA0 s hs)]
        module
  have hX1_L4 : MemLp (fun ω ↦ sSup ((fun _ : ℝ≥0 ↦ ‖ζ ω‖) '' Set.Icc (1 : ℝ≥0) 1)) 4 P := by
    have heq : (fun ω ↦ sSup ((fun _ : ℝ≥0 ↦ ‖ζ ω‖) '' Set.Icc (1 : ℝ≥0) 1)) =
        canonicalHalfEvent.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      have hset : ((fun _ : ℝ≥0 ↦ ‖ζ ω‖) '' Set.Icc (1 : ℝ≥0) 1) = {‖ζ ω‖} := by
        ext y
        simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨1, ⟨le_rfl, le_rfl⟩, h.symm⟩⟩
      rw [hset, csSup_singleton]
      by_cases hω : ω ∈ canonicalHalfEvent <;> simp [ζ, hω]
    rw [heq]
    exact (memLp_const (1 : ℝ)).indicator measurableSet_ambient_canonicalHalfEvent.nullMeasurableSet
  have hsol1 : IsContReflectedMFSDEJumpSolution hF G φ μ σ γ 1 (X 1) X A := by
    have hμA1 : (stieltjesOfSegment (fun _ : ℝ≥0 ↦ (0 : ℝ)) 1 1).measure
        (Set.Ioc ((1 : ℝ≥0) : ℝ) ((1 : ℝ≥0) : ℝ)) = 0 := by
      rw [stieltjesOfSegment_measure_Ioc le_rfl rfl (fun _ _ _ _ _ ↦ le_rfl)
        (fun _ _ ↦ continuousWithinAt_const) le_rfl le_rfl, ENNReal.ofReal_zero]
    refine (isContReflectedMFSDEJumpSolution_iff hF).mpr
      ⟨?_, ae_of_all P fun _ ↦ continuousOn_const⟩
    refine (isCadlagReflectedMFSDEJumpSolution_iff hF).mpr
      ⟨le_rfl, hζ_m1, hζ_L2, hζ_G,
        fun s ↦ hζ_m0.mono (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ s)),
        fun _ ↦ stronglyMeasurable_const,
        ae_of_all P fun _ ↦ Continuous.isCadlag continuous_const,
        ae_of_all P fun ω _ _ ↦ by
          rw [closure_ball 0 (by norm_num), mem_closedBall_zero_iff]
          by_cases hω : ω ∈ canonicalHalfEvent <;> simp [X, ζ, hω],
        hX1_L4,
        ae_of_all P fun _ ↦ ⟨rfl, fun _ _ _ _ _ ↦ le_rfl, Continuous.isCadlag continuous_const⟩,
        ae_of_all P fun _ s hs ↦ by
          have hs1 : s = 1 := le_antisymm hs.2 hs.1
          dsimp only [A]
          rw [hs1]
          exact (setIntegral_measure_zero _ hμA1).symm,
        0, 0, ?_, ?_, ?_⟩
    · simpa [σ] using zero_itoIntegral_spec hF
    · simpa [γ] using isCompensated_zero_vector_of_frame hF
    · refine ae_of_all P fun ω s hs ↦ ?_
      have hs1 : s = 1 := le_antisymm hs.2 hs.1
      have hmr : (stieltjesOfSegment (fun _ : ℝ≥0 ↦ (0 : ℝ)) 1 1).measure.restrict
          (Set.Ioc ((1 : ℝ≥0) : ℝ) (s : ℝ)) = 0 := by
        rw [hs1]
        exact Measure.restrict_eq_zero.mpr hμA1
      simp only [μ, partialExpectation_const_left, X, A]
      refine ⟨integrableOn_zero, ?_, ?_⟩
      · rw [IntegrableOn, hmr]
        exact integrable_zero_measure
      · rw [hs1, integral_zero,
          show (∫ r in Set.Ioc ((1 : ℝ≥0) : ℝ) ((1 : ℝ≥0) : ℝ),
            gradient φ (ζ ω) ∂(stieltjesOfSegment (fun u ↦ 0) 1 1).measure) = 0 from
            setIntegral_measure_zero _ hμA1]
        module
  have hmarkov := hall hF hG hc₀ hH1 hH2 hH3 hH4 hg_meas hg_bdd
    (zero_le_one : (0 : ℝ≥0) ≤ 1) le_rfl hζ_m0 hζ_L2 hζ_G hsol0 hsol1
  have hg_ind : (fun ω ↦ g (X 1 ω)) = canonicalHalfEvent.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases hω : ω ∈ canonicalHalfEvent <;> simp [g, X, ζ, hω]
  have hint_g : Integrable (fun ω ↦ g (X 1 ω)) P := by
    rw [hg_ind]
    exact ((memLp_const (1 : ℝ)).indicator
      measurableSet_ambient_canonicalHalfEvent.nullMeasurableSet).integrable one_le_two
  have hint_eq : ∫ ω in canonicalHalfEvent, P[fun ω ↦ g (X 1 ω) | ℱ 0] ω ∂P =
      ∫ ω in canonicalHalfEvent, (fun _ ↦ ∫ ω', g (X 1 ω') ∂P) ω ∂P :=
    setIntegral_congr_ae measurableSet_ambient_canonicalHalfEvent (hmarkov.mono fun _ h _ ↦ h)
  rw [setIntegral_condExp (ℱ.le 0) hint_g
    (measurableSet_filtration_canonicalHalfEvent diracLevyMeasure hF 0)] at hint_eq
  have hlhs : ∫ ω in canonicalHalfEvent, g (X 1 ω) ∂P = 1 / 2 := by
    rw [hg_ind]
    have hcongr : Set.EqOn (canonicalHalfEvent.indicator (fun _ ↦ (1 : ℝ))) (fun _ ↦ 1)
        canonicalHalfEvent := fun _ hω ↦ Set.indicator_of_mem hω _
    rw [setIntegral_congr_fun measurableSet_ambient_canonicalHalfEvent hcongr,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real, canonicalMeasure_canonicalHalfEvent,
      ENNReal.toReal_ofReal (by norm_num)]
  have hconst_int : ∫ ω', g (X 1 ω') ∂P = 1 / 2 := by
    rw [hg_ind, integral_indicator measurableSet_ambient_canonicalHalfEvent, setIntegral_const,
      smul_eq_mul, mul_one, Measure.real, canonicalMeasure_canonicalHalfEvent,
      ENNReal.toReal_ofReal (by norm_num)]
  have hrhs : ∫ ω in canonicalHalfEvent, (fun _ ↦ ∫ ω', g (X 1 ω') ∂P) ω ∂P = 1 / 4 := by
    rw [hconst_int, setIntegral_const, smul_eq_mul, Measure.real,
      canonicalMeasure_canonicalHalfEvent, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rw [hlhs, hrhs] at hint_eq
  norm_num at hint_eq

end Sec5Prop1

/-! ### 2. Càdlàg Witness on `ball 0 1` and Refutation of Section 5 `\eqref{008}` -/

section DecoupledExistence

/-- Explicit càdlàg reflected solution on `Metric.ball 0 1` with constant `μ = 3 e₁`, `σ = 0`,
`γ = 3 e₁`, `X_s ≡ e₁`, and pure-jump reflection `A_s = 3 N((0, min 1 s] × E)`. -/
theorem cadlag_ball1_drift3_jump3 :
    IsCadlagReflectedMFSDEJumpSolution
      (isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide)
        one_pos diracLevyMeasure diracLevyMeasure_isLevyIntensity)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (ballDefiningFn 2 1)
      (fun _ _ _ _ ↦ (3 : ℝ) • unitVecE1)
      (fun _ _ _ _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ _ _ _ _ ↦ (3 : ℝ) • unitVecE1)
      0 (fun _ ↦ unitVecE1) (fun _ _ ↦ unitVecE1)
      (fun s ω ↦ (3 : ℝ) * (canonicalPoisson 2 1 ω (Set.Ioc 0 (min 1 s) ×ˢ Set.univ)).toReal) := by
  let hF := isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide)
    one_pos diracLevyMeasure diracLevyMeasure_isLevyIntensity
  let P := canonicalMeasure 2 1 diracLevyMeasure
  let N := canonicalPoisson 2 1
  let ℱ := canonicalFiltration 2 1 diracLevyMeasure
  let G := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  let φ := ballDefiningFn 2 1
  let v3 : EuclideanSpace ℝ (Fin 2) := (3 : ℝ) • unitVecE1
  let A : ℝ≥0 → CanonicalOmega 2 1 → ℝ := fun s ω ↦
    (3 : ℝ) * (N ω (Set.Ioc 0 (min 1 s) ×ˢ Set.univ)).toReal
  let I_comp : ℝ≥0 → CanonicalOmega 2 1 → ℝ :=
    finitePoissonIntegral N diracLevyMeasure (fun _ ↦ (3 : ℝ)) 0 1
  have hI_comp : IsCompensatedPoissonIntegral ℱ N diracLevyMeasure P
      (fun r _ _ ↦ if (0 : ℝ≥0) < r ∧ r ≤ 1 then (3 : ℝ) else 0) I_comp :=
    isCompensatedPoissonIntegral_const_finite hF.isPoissonRandomMeasure hF.measurable_N_Ioc
      hF.indep_restrict_Ioi (fun t _ hs hP ↦ hF.measurableSet_of_null t hs hP)
      (le_of_lt one_pos) (3 : ℝ)
  have hA_eq_I : ∀ s ω, A s ω = I_comp s ω + (3 : ℝ) * ((min (1 : ℝ≥0) s : ℝ≥0) : ℝ) := fun s ω ↦ by
    have hI : I_comp s ω =
        (3 : ℝ) * (N ω (Set.Ioc 0 (min 1 s) ×ˢ Set.univ)).toReal -
          (3 : ℝ) * ((min (1 : ℝ≥0) s : ℝ≥0) : ℝ) := by
      dsimp only [I_comp]
      rw [finitePoissonIntegral_def, setIntegral_const, smul_eq_mul, integral_const, smul_eq_mul,
        Measure.real, Measure.real, diracLevyMeasure_univ_toReal,
        min_eq_left (zero_le : (0 : ℝ≥0) ≤ s),
        NNReal.coe_min, NNReal.coe_one, NNReal.coe_zero, min_eq_left (NNReal.coe_nonneg s),
        sub_zero]
      ring
    linarith [hI]
  have hA_cad : ∀ᵐ ω ∂P, IsCadlag (fun s ↦ A s ω) := by
    have hcad := (isCompensatedPoissonIntegral_iff.mp hI_comp).2.1
    filter_upwards [hcad] with ω hω
    have hcont : Continuous (fun s : ℝ≥0 ↦ (3 : ℝ) * ((min (1 : ℝ≥0) s : ℝ≥0) : ℝ)) :=
      continuous_const.mul (NNReal.continuous_coe.comp
        (continuous_const.min (continuous_id : Continuous fun s : ℝ≥0 ↦ s)))
    simpa only [funext fun s ↦ hA_eq_I s ω] using hω.continuous_comp₂ hcont.isCadlag continuous_add
  have hN1_fin : ∀ᵐ ω ∂P, N ω (Set.Ioc 0 1 ×ˢ Set.univ) < ⊤ :=
    hF.isPoissonRandomMeasure.ae_lt_top (measurableSet_Ioc.prod MeasurableSet.univ) (by
      rw [Measure.prod_prod, nnvolume_Ioc, tsub_zero, ENNReal.coe_one, one_mul]
      exact measure_lt_top diracLevyMeasure _)
  have hA_mono_ae : ∀ᵐ ω ∂P, A 0 ω = 0 ∧ MonotoneOn (fun s ↦ A s ω) (Set.Icc 0 1) ∧
      IsCadlag (fun s ↦ A s ω) := by
    filter_upwards [hN1_fin, hA_cad] with ω hfin hcad
    refine ⟨by simp [A], fun s₁ hs₁ s₂ hs₂ hle ↦ ?_, hcad⟩
    dsimp only [A]
    have hfin2 : N ω (Set.Ioc 0 (min 1 s₂) ×ˢ Set.univ) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (Set.prod_mono
        (Set.Ioc_subset_Ioc_right (min_le_left _ _)) Subset.rfl)) hfin).ne
    refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin2 ?_) (by norm_num)
    exact measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right (by
      rw [min_eq_right hs₁.2, min_eq_right hs₂.2]; exact hle)) Subset.rfl)
  let I_N : ℝ≥0 → CanonicalOmega 2 1 → EuclideanSpace ℝ (Fin 2) := fun s ω ↦
    (N ω (Set.Ioc (min 0 s) (min 1 s) ×ˢ Set.univ)).toReal • v3 -
      (((min 1 s : ℝ) - (min 0 s : ℝ)) * (diracLevyMeasure Set.univ).toReal) • v3
  have hI_N : IsVecCompensatedPoissonIntegral ℱ N diracLevyMeasure P
      (fun r _ _ ↦ if (0 : ℝ≥0) < r ∧ r ≤ 1 then v3 else 0) I_N :=
    isVecCompensatedPoissonIntegral_const_finite hF.isPoissonRandomMeasure hF.measurable_N_Ioc
      hF.indep_restrict_Ioi (fun t _ hs hP ↦ hF.measurableSet_of_null t hs hP)
      (le_of_lt one_pos) v3
  have hadapt_A : StronglyAdapted ℱ A := fun s ↦ by
    have hm : Measurable[ℱ (min 1 s)] (fun ω ↦ N ω (Set.Ioc 0 (min 1 s) ×ˢ Set.univ)) :=
      hF.measurable_N_Ioc (min 1 s) Set.univ MeasurableSet.univ
    exact stronglyMeasurable_const.mul
      ((hm.mono (ℱ.mono (min_le_right 1 s)) le_rfl).ennreal_toReal.stronglyMeasurable)
  have hX_L4 : MemLp (fun _ : CanonicalOmega 2 1 ↦
      sSup ((fun _ : ℝ≥0 ↦ ‖unitVecE1‖) '' Set.Icc (0 : ℝ≥0) 1)) 4 P := by
    simp_rw [norm_unitVecE1]
    have hset : ((fun _ : ℝ≥0 ↦ (1 : ℝ)) '' Set.Icc (0 : ℝ≥0) 1) = {1} := by
      ext y; simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, h.symm⟩⟩
    rw [hset, csSup_singleton]
    exact memLp_const _
  refine (isCadlagReflectedMFSDEJumpSolution_iff hF).mpr
    ⟨zero_le_one, stronglyMeasurable_const, memLp_const _,
      ae_of_all P fun _ ↦ unitVecE1_mem_closure_ball1,
      fun _ ↦ stronglyMeasurable_const, hadapt_A,
      ae_of_all P fun _ ↦ Continuous.isCadlag continuous_const,
      ae_of_all P fun _ _ _ ↦ unitVecE1_mem_closure_ball1,
      hX_L4, hA_mono_ae, ?_, 0, I_N, ?_, ?_, ?_⟩
  · filter_upwards [hA_mono_ae] with ω ⟨hA0, hmono, hcad⟩ s hs
    have hrc : ∀ u ∈ Set.Ico (0 : ℝ≥0) 1,
        ContinuousWithinAt (fun r ↦ A r ω) (Set.Ici u) u :=
      fun u _ ↦ continuousWithinAt_Ioi_iff_Ici.mp (hcad.1 u)
    have hind : (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).indicator
        (fun _ ↦ (1 : ℝ)) unitVecE1 = 1 :=
      Set.indicator_of_mem unitVecE1_mem_frontier_ball1 _
    have hA_meas : (stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure
        (Set.Ioc ((0 : ℝ≥0) : ℝ) (s : ℝ)) = ENNReal.ofReal (A s ω) :=
      stieltjesOfSegment_measure_Ioc zero_le_one hA0 hmono hrc hs.1 hs.2
    dsimp only [A, N] at hA_meas
    simp_rw [hind]
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, hA_meas,
      ENNReal.toReal_ofReal (by positivity)]
  · simpa using zero_itoIntegral_spec hF
  · simpa [v3, partialExpectation_const_left] using hI_N
  · filter_upwards [hA_mono_ae] with ω ⟨hA0, hmono, hcad⟩ s hs
    have hrc : ∀ u ∈ Set.Ico (0 : ℝ≥0) 1,
        ContinuousWithinAt (fun r ↦ A r ω) (Set.Ici u) u :=
      fun u _ ↦ continuousWithinAt_Ioi_iff_Ici.mp (hcad.1 u)
    have hμ_meas : (stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure
        (Set.Ioc ((0 : ℝ≥0) : ℝ) (s : ℝ)) = ENNReal.ofReal (A s ω) :=
      stieltjesOfSegment_measure_Ioc zero_le_one hA0 hmono hrc hs.1 hs.2
    have hfin : (stieltjesOfSegment (fun u ↦ A u ω) 0 1).measure
        (Set.Ioc ((0 : ℝ≥0) : ℝ) (s : ℝ)) ≠ ⊤ := by
      rw [hμ_meas]; exact ENNReal.ofReal_ne_top
    dsimp only [A, N] at hμ_meas hfin
    simp only [partialExpectation_const_left]
    refine ⟨integrableOn_const (by simp), integrableOn_const hfin, ?_⟩
    have hgrad : gradient (ballDefiningFn 2 1) unitVecE1 = -unitVecE1 := by
      rw [gradient_ballDefiningFn_of_norm_eq one_ne_zero norm_unitVecE1]
      simp
    simp_rw [hgrad]
    rw [setIntegral_const, setIntegral_const, Measure.real, Measure.real, hμ_meas,
      ENNReal.toReal_ofReal (by positivity), Real.volume_Ioc, NNReal.coe_zero, sub_zero,
      ENNReal.toReal_ofReal (NNReal.coe_nonneg s)]
    have hIN0 : I_N 0 ω = 0 := by simp [I_N]
    have hINs : I_N s ω = (A s ω) • unitVecE1 - (s : ℝ) • v3 := by
      dsimp only [I_N, A, v3]
      have h0s : (0 : ℝ≥0) ≤ s := zero_le
      have hs1_r : (s : ℝ) ≤ 1 := hs.2
      rw [min_eq_left h0s, min_eq_right hs.2, min_eq_right hs1_r,
        diracLevyMeasure_univ_toReal, min_eq_left (NNReal.coe_nonneg s), sub_zero, mul_one]
      module
    rw [hIN0, hINs, sub_zero]
    dsimp only [v3]
    simp only [Pi.zero_apply]
    module

/-- **Refutation of Section 5, line 396 (`\eqref{008}` continuous-`A` existence)**:
even under all Section 2 hypotheses, convex `Metric.ball 0 1`, `SatisfiesConvexBoundaryCond`, and a
valid **continuous-`A₀`** solution `(X₀, A₀) = (0, 0)` of `\eqref{eq.01}` starting at `x₀ = 0`, the
decoupled equation `\eqref{008}` with `μ(x', x) = 3 (x - x')`, `σ = 0`, `γ(x', x, e) = 3 (x - x')`,
and `ζ = (4 / 5) e₁ ∈ B(0, 1)` admits no continuous-`A` solution. -/
theorem not_sec5_decoupled_existence :
    ¬ (∀ {d k : ℕ} {T : ℝ≥0} {Ω : Type} {ℱ₀ mΩ : MeasurableSpace Ω}
        {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {W : Fin d → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
        {lam : Measure (NonZeroEuclidean k)}
        (hF : IsReflectedMFSDEFrame d k T ℱ₀ ℱ P W N lam)
        {G : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {c₀ C : ℝ}
        (_ : IsSmoothDefiningDomain G φ) (_ : SatisfiesBoundaryCond G φ c₀)
        (_ : Convex ℝ G) (_ : SatisfiesConvexBoundaryCond G φ)
        {μ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)}
        {σ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          Matrix (Fin d) (Fin d) ℝ}
        {γ : Ω × Ω → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          NonZeroEuclidean k → EuclideanSpace ℝ (Fin d)}
        {ρ : NonZeroEuclidean k → ℝ}
        (_ : SatisfiesCoeffH1 T μ σ γ) (_ : SatisfiesCoeffH2 T C μ σ)
        (_ : SatisfiesCoeffH3 T lam ρ γ) (_ : SatisfiesCoeffH4 T C μ σ γ)
        {x₀ : EuclideanSpace ℝ (Fin d)} (_ : x₀ ∈ closure G)
        {X₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {A₀ : ℝ≥0 → Ω → ℝ}
        (_ : IsContReflectedMFSDEJumpSolution hF G φ μ σ γ 0 (fun _ ↦ x₀) X₀ A₀)
        {t : ℝ≥0} (_ : t ≤ T) {ζ : Ω → EuclideanSpace ℝ (Fin d)}
        (_ : StronglyMeasurable[ℱ t] ζ) (_ : MemLp ζ 2 P) (_ : ∀ᵐ ω ∂P, ζ ω ∈ closure G),
        ∃ X A, IsDecoupledReflectedSDESolution hF G φ μ σ γ X₀ t ζ X A) := by
  intro hall
  let hF := isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide)
    one_pos diracLevyMeasure diracLevyMeasure_isLevyIntensity
  let P := canonicalMeasure 2 1 diracLevyMeasure
  let G := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  let φ := ballDefiningFn 2 1
  have hG : IsSmoothDefiningDomain G φ := isSmoothDefiningDomain_ball (d := 2) (by decide) one_pos
  obtain ⟨c₀, hc₀⟩ := exists_satisfiesBoundaryCond_of_isSmoothDefiningDomain hG
  have hConv_G : Convex ℝ G := convex_ball 0 1
  have hConv : SatisfiesConvexBoundaryCond G φ :=
    satisfiesConvexBoundaryCond_ball (d := 2) (by decide) one_pos
  let μ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ x' x ↦ (3 : ℝ) • (x - x')
  let σ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ _ _ ↦ 0
  let γ : CanonicalOmega 2 1 × CanonicalOmega 2 1 → ℝ → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → NonZeroEuclidean 1 → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ x' x _ ↦ (3 : ℝ) • (x - x')
  have hm_lin : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (3 : ℝ) • (p.2 - p.1)) :=
    by fun_prop
  have hH1 : SatisfiesCoeffH1 1 μ σ γ := satisfiesCoeffH1_iff.mpr
    ⟨hm_lin.comp (measurable_snd.comp measurable_snd), measurable_const,
      hm_lin.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd) |>.comp
        (measurable_snd.comp measurable_snd)),
      fun _ _ _ _ ↦ ⟨continuousOn_const, continuousOn_const, continuousOn_const⟩⟩
  have hH2 : SatisfiesCoeffH2 1 3 μ σ := satisfiesCoeffH2_iff.mpr
    ⟨by norm_num, fun _ _ _ x₁ x₁' x₂ x₂' ↦ by
      dsimp [μ, σ]
      rw [show (3 : ℝ) • (x₁ - x₁') - (3 : ℝ) • (x₂ - x₂') =
          (3 : ℝ) • ((x₁ - x₂) - (x₁' - x₂')) by module,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), sub_self, norm_zero, add_zero]
      have htri := norm_sub_le (x₁ - x₂) (x₁' - x₂')
      linarith⟩
  have hH3 : SatisfiesCoeffH3 1 diracLevyMeasure (fun _ ↦ 3) γ := satisfiesCoeffH3_iff.mpr
    ⟨fun _ ↦ by norm_num, integrable_const _, fun _ _ _ x₁ x₁' x₂ x₂' _ ↦ by
      dsimp [γ]
      rw [show (3 : ℝ) • (x₁ - x₁') - (3 : ℝ) • (x₂ - x₂') =
          (3 : ℝ) • ((x₁ - x₂) - (x₁' - x₂')) by module,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      have htri := norm_sub_le (x₁ - x₂) (x₁' - x₂')
      linarith⟩
  have hH4 : SatisfiesCoeffH4 1 3 μ σ γ := satisfiesCoeffH4_iff.mpr
    ⟨by norm_num, fun _ _ _ x x' e ↦ by
      dsimp only [μ, σ, γ]
      rw [norm_zero, add_zero, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      have htri : ‖x - x'‖ ≤ ‖x‖ + ‖x'‖ := norm_sub_le x x'
      have he : 0 ≤ ‖e.1‖ := norm_nonneg e.1
      constructor <;> linarith⟩
  have hX₀_sol : IsContReflectedMFSDEJumpSolution hF G φ μ σ γ 0
      (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
    have hμA0 : ∀ s ∈ Set.Icc (0 : ℝ≥0) 1,
        (stieltjesOfSegment (fun _ : ℝ≥0 ↦ (0 : ℝ)) 0 1).measure
          (Set.Ioc ((0 : ℝ≥0) : ℝ) (s : ℝ)) = 0 := fun s hs ↦ by
      rw [stieltjesOfSegment_measure_Ioc zero_le_one rfl (fun _ _ _ _ _ ↦ le_rfl)
        (fun _ _ ↦ continuousWithinAt_const) hs.1 hs.2, ENNReal.ofReal_zero]
    refine (isContReflectedMFSDEJumpSolution_iff hF).mpr
      ⟨?_, ae_of_all P fun _ ↦ continuousOn_const⟩
    refine (isCadlagReflectedMFSDEJumpSolution_iff hF).mpr
      ⟨zero_le_one, stronglyMeasurable_const, MemLp.zero',
        ae_of_all P fun _ ↦ ball2_zero_mem_closure 1 one_pos,
        fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const,
        ae_of_all P fun _ ↦ Continuous.isCadlag continuous_const,
        ae_of_all P fun _ _ _ ↦ ball2_zero_mem_closure 1 one_pos,
        by
          have heq : (fun _ : CanonicalOmega 2 1 ↦
              sSup ((fun _ : ℝ≥0 ↦ ‖(0 : EuclideanSpace ℝ (Fin 2))‖) '' Set.Icc 0 1)) =
              fun _ ↦ 0 := by
            ext ω
            have hset : ((fun _ : ℝ≥0 ↦ ‖(0 : EuclideanSpace ℝ (Fin 2))‖) ''
                Set.Icc (0 : ℝ≥0) 1) = {0} := by
              ext y
              simp only [norm_zero, Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
              exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, h.symm⟩⟩
            rw [hset, csSup_singleton]
          rw [heq]; exact MemLp.zero',
        ae_of_all P fun _ ↦ ⟨rfl, fun _ _ _ _ _ ↦ le_rfl, Continuous.isCadlag continuous_const⟩,
        ae_of_all P fun _ s hs ↦ (setIntegral_measure_zero _ (hμA0 s hs)).symm,
        0, 0, ?_, ?_, ?_⟩
    · simpa [σ] using zero_itoIntegral_spec hF
    · have hll0 : ∀ (r : ℝ≥0) (ω : CanonicalOmega 2 1),
          leftLimProcess (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2))) r ω = 0 := fun r ω ↦ by
        rcases eq_or_lt_of_le (bot_le : 0 ≤ r) with h0 | hr0
        · rw [← h0, leftLimProcess_bot]
        · have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hr0⟩
          rw [leftLimProcess_apply]
          exact leftLim_eq_of_tendsto tendsto_const_nhds
      simpa [γ, hll0] using isCompensated_zero_vector_of_frame hF
    · refine ae_of_all P fun ω s hs ↦ ?_
      have hmr : (stieltjesOfSegment (fun _ : ℝ≥0 ↦ (0 : ℝ)) 0 1).measure.restrict
          (Set.Ioc ((0 : ℝ≥0) : ℝ) (s : ℝ)) = 0 := Measure.restrict_eq_zero.mpr (hμA0 s hs)
      simp only [μ, sub_self, smul_zero, partialExpectation_const_left]
      refine ⟨integrableOn_zero, ?_, ?_⟩
      · rw [IntegrableOn, hmr]; exact integrable_zero_measure
      · rw [integral_zero, setIntegral_measure_zero _ (hμA0 s hs)]
        module
  have hζ_cl : (4 / 5 : ℝ) • unitVecE1 ∈ closure G := by
    rw [closure_ball 0 one_ne_zero, mem_closedBall_zero_iff, norm_smul,
      Real.norm_of_nonneg (by norm_num), norm_unitVecE1, mul_one]
    norm_num
  obtain ⟨X, A, hsol⟩ := hall hF hG hc₀ hConv_G hConv hH1 hH2 hH3 hH4
    (ball2_zero_mem_closure 1 one_pos) hX₀_sol (zero_le_one : (0 : ℝ≥0) ≤ 1)
    stronglyMeasurable_const (memLp_const _) (ae_of_all _ fun _ ↦ hζ_cl)
  have hdec := (isDecoupledReflectedSDESolution_iff hF).mp hsol
  dsimp only [hF, G, φ] at hdec
  simp only [μ, σ, γ, sub_zero] at hdec
  exact no_cont_A_ball1_lin_3 ⟨X, A, hdec⟩

end DecoupledExistence

end Papers.arxiv_2606_18433
