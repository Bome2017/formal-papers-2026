module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yitzchak Shmalo, "Finite-state
   counterexamples to Ross's second queueing conjecture", arXiv:2609.25084 (v1),
   https://arxiv.org/abs/2609.25084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25084.PalmWaiting
public import Papers.arxiv_2609_25084.PositiveAndReversibleGenerators
public import TauCeti.Analysis.Bochner.BochnerTheorem

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Service-Law Spectral Multiplier and Universal Second-Order Criterion

Formalizes Section 3 (`\label{lem:service}`) and Section 6 (`\label{lem:servicefilter}`,
`\label{thm:servicecriterion}`) of Shmalo (`arXiv:2609.25084v1`):

- `serviceSpectralMultiplier` (`\eqref{eq:Hintro}`): `H_B(s) = 𝔼[(1 - cos(s B)) / s²]` (`s ≠ 0`),
  `H_B(0) = b₂ / 2`, its continuity, bounds `0 ≤ H_B(s) ≤ b₂ / 2`, cosine-transform identity
  `H_B(s) = ∫₀^∞ k_B(u) cos(s u) du`, and Bochner spectral representation
  `A_B(c) = a² b₁ b₂ / 2 + b₁ ∫ H_B(c ω) μ(dω)` (`\label{lem:servicefilter}`,
  `\eqref{eq:spectral}`, `\eqref{eq:servicefilter}`).
- `perturbing_unit_service` (`\label{lem:service}`, `\eqref{eq:kernelmass}`,
  `\eqref{eq:servicegap}`): `k_B(u) - (1 - u)_+ ≥ 0`, `∫₀^∞ (k_B(u) - (1 - u)_+) du = Var(B) / 2`,
  and `|A_B(c₂) - A_B(c₁) - A_1(c₂) + A_1(c₁)| ≤ L_C Var(B) / 2`.
- `universal_second_order_service_criterion` (`\label{thm:servicecriterion}`): equivalence between
  `H_B` being nonincreasing on `[0, ∞)`, `A_B` being nonincreasing on `(0, ∞)` for all bounded
  nonnegative mean-square-continuous stationary environments of positive mean, and `A_B` being
  nonincreasing for all strictly positive finite-state Markov chains with positive off-diagonal
  transition rates, plus an explicit finite-state workload reversal when `H_B` fails to be
  nonincreasing.
-/

public section

noncomputable section

open ComplexConjugate Filter Function MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal NNReal ProbabilityTheory Topology Interval Matrix

namespace Papers.arxiv_2609_25084

/-! ### 1. Service spectral multiplier (`\label{lem:servicefilter}`) -/

section ServiceMultiplier

/-- Service spectral multiplier `H_B(s) = 𝔼[(1 - cos(s B)) / s²]` for `s ≠ 0` and
`H_B(0) = b₂ / 2` (`\eqref{eq:Hintro}`). -/
@[expose] def serviceSpectralMultiplier (ν_B : Measure ℝ) (s : ℝ) : ℝ :=
  if s = 0 then (∫ b, b ^ 2 ∂ν_B) / 2 else (∫ b, (1 - Real.cos (s * b)) ∂ν_B) / s ^ 2

theorem serviceSpectralMultiplier_zero (ν_B : Measure ℝ) :
    serviceSpectralMultiplier ν_B 0 = (∫ b, b ^ 2 ∂ν_B) / 2 := by
  simp [serviceSpectralMultiplier]

theorem serviceSpectralMultiplier_neg (ν_B : Measure ℝ) (s : ℝ) :
    serviceSpectralMultiplier ν_B (-s) = serviceSpectralMultiplier ν_B s := by
  by_cases hs : s = 0
  · subst hs; simp
  · have hns : -s ≠ 0 := neg_ne_zero.mpr hs
    simp [serviceSpectralMultiplier, hs, hns, Real.cos_neg]

private lemma intervalIntegral_sub_mul_cos {b s : ℝ} (hs : s ≠ 0) :
    (∫ u in (0 : ℝ)..b, (b - u) * Real.cos (s * u)) = (1 - Real.cos (s * b)) / s ^ 2 := by
  let G : ℝ → ℝ := fun u ↦ (b - u) * Real.sin (s * u) / s - Real.cos (s * u) / s ^ 2
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) b, HasDerivAt G ((b - u) * Real.cos (s * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ b - x) (-1) u := (hasDerivAt_id u).const_sub b
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (s * x)) (Real.cos (s * u) * s) u :=
      (((Real.hasDerivAt_sin (s * u)).comp u ((hasDerivAt_id u).const_mul s))).congr_deriv
        (by ring)
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.cos (s * x)) (-Real.sin (s * u) * s) u :=
      (((Real.hasDerivAt_cos (s * u)).comp u ((hasDerivAt_id u).const_mul s))).congr_deriv
        (by ring)
    have htot := ((h1.mul h2).div_const s).sub (h3.div_const (s ^ 2))
    refine htot.congr_deriv ?_
    field_simp [hs]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 b)]
  dsimp [G]
  simp only [sub_self, zero_mul, zero_div, mul_zero, Real.sin_zero, Real.cos_zero]
  field_simp [hs]
  ring

private lemma setIntegral_Ioi_max_zero_sub_mul_cos {b s : ℝ} (hb : 0 ≤ b) :
    (∫ u in Set.Ioi (0 : ℝ), max 0 (b - u) * Real.cos (s * u)) =
      if s = 0 then b ^ 2 / 2 else (1 - Real.cos (s * b)) / s ^ 2 := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 b ∪ Set.Ioi b := (Set.Ioc_union_Ioi_eq_Ioi hb).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) b) (Set.Ioi b) := Set.Ioc_disjoint_Ioi_same
  have hint1 : IntegrableOn (fun u : ℝ ↦ max 0 (b - u) * Real.cos (s * u)) (Set.Ioc 0 b) :=
    (by fun_prop : Continuous fun u : ℝ ↦ max 0 (b - u) * Real.cos (s * u)).integrableOn_Ioc
  have hint2 : IntegrableOn (fun u : ℝ ↦ max 0 (b - u) * Real.cos (s * u)) (Set.Ioi b) := by
    refine (integrableOn_zero (μ := volume) (s := Set.Ioi b)).congr_fun (fun u hu ↦ ?_)
      measurableSet_Ioi
    rw [max_eq_left (sub_nonpos.mpr (Set.mem_Ioi.mp hu).le), zero_mul]
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
  have hzero : (∫ u in Set.Ioi b, max 0 (b - u) * Real.cos (s * u)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
    rw [max_eq_left (sub_nonpos.mpr (Set.mem_Ioi.mp hu).le), zero_mul]
  rw [hzero, add_zero, ← intervalIntegral.integral_of_le hb]
  have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) b,
      max 0 (b - u) * Real.cos (s * u) = (b - u) * Real.cos (s * u) := by
    intro u hu
    rw [Set.uIcc_of_le hb] at hu
    rw [max_eq_right (sub_nonneg.mpr hu.2)]
  rw [intervalIntegral.integral_congr hcongr]
  by_cases hs : s = 0
  · subst hs
    simp only [↓reduceIte, zero_mul, Real.cos_zero, mul_one]
    rw [intervalIntegral.integral_sub (f := fun _ ↦ b) (g := fun u ↦ u)
      (continuous_const.intervalIntegrable 0 b) (continuous_id.intervalIntegrable 0 b),
      intervalIntegral.integral_const, integral_id]
    simp only [sub_zero, smul_eq_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    ring
  · simp only [hs, ↓reduceIte]
    exact intervalIntegral_sub_mul_cos hs

/-- Service spectral multiplier cosine-transform identity (`\label{lem:servicefilter}`,
`\eqref{eq:servicefilter}`): `H_B(s) = ∫₀^∞ k_B(u) cos(s u) du` for all `s : ℝ`. -/
theorem serviceFilter_cosine_eq {ν_B : Measure ℝ} [IsProbabilityMeasure ν_B]
    (hB_nn : ∀ᵐ b ∂ν_B, 0 ≤ b) (hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B) (s : ℝ) :
    serviceSpectralMultiplier ν_B s =
      ∫ u in Set.Ioi (0 : ℝ), serviceResidualKernel ν_B u * Real.cos (s * u) := by
  let μ_u : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hm_prod : Measurable (Function.uncurry fun (b u : ℝ) ↦ max 0 (b - u) * Real.cos (s * u)) :=
    (measurable_const.max (measurable_fst.sub measurable_snd)).mul
      (Real.measurable_cos.comp (measurable_const.mul measurable_snd))
  have hm_dom : Measurable (Function.uncurry fun (b u : ℝ) ↦ max 0 (b - u)) :=
    measurable_const.max (measurable_fst.sub measurable_snd)
  have hint_dom : Integrable (Function.uncurry fun (b u : ℝ) ↦ max 0 (b - u)) (ν_B.prod μ_u) := by
    rw [integrable_prod_iff hm_dom.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun b ↦ ?_, ?_⟩
    · change IntegrableOn (fun y : ℝ ↦ max 0 (b - y)) (Set.Ioi 0) volume
      by_cases hb : 0 ≤ b
      · have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 b ∪ Set.Ioi b :=
          (Set.Ioc_union_Ioi_eq_Ioi hb).symm
        rw [hunion]
        refine IntegrableOn.union
          (by fun_prop : Continuous fun u : ℝ ↦ max 0 (b - u)).integrableOn_Ioc
          ((integrableOn_zero (μ := volume) (s := Set.Ioi b)).congr_fun
            (fun u hu ↦ (max_eq_left (sub_nonpos.mpr (Set.mem_Ioi.mp hu).le)).symm)
            measurableSet_Ioi)
      · have hb_lt : b < 0 := not_le.mp hb
        refine (integrableOn_zero (μ := volume) (s := Set.Ioi 0)).congr_fun (fun u hu ↦ ?_)
          measurableSet_Ioi
        have hu_pos : 0 < u := Set.mem_Ioi.mp hu
        exact (max_eq_left (by linarith)).symm
    · change Integrable (fun b : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ), ‖max 0 (b - u)‖) ν_B
      have hm_int : Measurable (fun b : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ), ‖max 0 (b - u)‖) :=
        (hm_dom.norm.stronglyMeasurable.integral_prod_right' (ν := μ_u)).measurable
      refine (hb₂_int.div_const 2).mono' hm_int.aestronglyMeasurable ?_
      filter_upwards [hB_nn] with b hb
      have h1 := setIntegral_Ioi_max_zero_sub_mul_cos (s := 0) hb
      simp only [zero_mul, Real.cos_zero, mul_one, ↓reduceIte] at h1
      have heq : (∫ u in Set.Ioi (0 : ℝ), ‖max 0 (b - u)‖) =
          ∫ u in Set.Ioi (0 : ℝ), max 0 (b - u) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      have hnn : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), max 0 (b - u) :=
        setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ le_max_left _ _
      rw [heq, Real.norm_eq_abs, abs_of_nonneg hnn, h1]
  have hint_prod : Integrable
      (Function.uncurry fun (b u : ℝ) ↦ max 0 (b - u) * Real.cos (s * u)) (ν_B.prod μ_u) := by
    refine hint_dom.mono' hm_prod.aestronglyMeasurable (Eventually.of_forall fun ⟨b, u⟩ ↦ ?_)
    dsimp [Function.uncurry]
    rw [abs_mul, abs_of_nonneg (le_max_left _ _)]
    exact mul_le_of_le_one_right (le_max_left _ _) (Real.abs_cos_le_one _)
  have hswap := integral_integral_swap hint_prod
  dsimp [Function.uncurry, μ_u] at hswap
  have h_lhs : (∫ b, ∫ u in Set.Ioi (0 : ℝ), max 0 (b - u) * Real.cos (s * u) ∂volume ∂ν_B) =
      serviceSpectralMultiplier ν_B s := by
    have hae_b : (fun b : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ), max 0 (b - u) * Real.cos (s * u)) =ᵐ[ν_B]
        fun b ↦ if s = 0 then b ^ 2 / 2 else (1 - Real.cos (s * b)) / s ^ 2 :=
      hB_nn.mono fun _ hb ↦ setIntegral_Ioi_max_zero_sub_mul_cos hb
    refine (integral_congr_ae (μ := ν_B) hae_b).trans ?_
    by_cases hs : s = 0
    · subst hs
      simp only [↓reduceIte, serviceSpectralMultiplier_zero, integral_div]
    · simp only [hs, ↓reduceIte, serviceSpectralMultiplier, integral_div]
  have h_rhs : (∫ u in Set.Ioi (0 : ℝ), ∫ b, max 0 (b - u) * Real.cos (s * u) ∂ν_B) =
      ∫ u in Set.Ioi (0 : ℝ), serviceResidualKernel ν_B u * Real.cos (s * u) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [integral_mul_const, serviceResidualKernel_apply]
  rw [← h_lhs, hswap]
  exact h_rhs

theorem serviceSpectralMultiplier_bounds {ν_B : Measure ℝ} [IsProbabilityMeasure ν_B]
    (hB_nn : ∀ᵐ b ∂ν_B, 0 ≤ b) (hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B) (s : ℝ) :
    0 ≤ serviceSpectralMultiplier ν_B s ∧
      serviceSpectralMultiplier ν_B s ≤ (∫ b, b ^ 2 ∂ν_B) / 2 := by
  have hb₁_int : Integrable (fun b : ℝ ↦ b) ν_B := integrable_sq_imp_integrable_id hb₂_int
  have hk_int := integrableOn_serviceResidualKernel hB_nn hb₂_int
  refine ⟨?_, ?_⟩
  · by_cases hs : s = 0
    · subst hs
      rw [serviceSpectralMultiplier_zero]
      exact div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)
    · simp only [serviceSpectralMultiplier, hs, ↓reduceIte]
      exact div_nonneg (integral_nonneg fun b ↦ sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg s)
  · rw [serviceFilter_cosine_eq hB_nn hb₂_int s, ← integral_serviceResidualKernel_eq hB_nn hb₂_int]
    refine setIntegral_mono_on (hk_int.mono'
      (((measurable_serviceResidualKernel ν_B).mul
        (Real.measurable_cos.comp (measurable_const.mul measurable_id))).aestronglyMeasurable)
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (serviceResidualKernel_nonneg _ _)]
        exact mul_le_of_le_one_right (serviceResidualKernel_nonneg _ _) (Real.abs_cos_le_one _)))
      hk_int measurableSet_Ioi fun u _ ↦ ?_
    exact mul_le_of_le_one_right (serviceResidualKernel_nonneg _ _) (Real.cos_le_one _)

theorem continuous_serviceSpectralMultiplier {ν_B : Measure ℝ} [IsProbabilityMeasure ν_B]
    (hB_nn : ∀ᵐ b ∂ν_B, 0 ≤ b) (hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B) :
    Continuous (serviceSpectralMultiplier ν_B) := by
  have hb₁_int : Integrable (fun b : ℝ ↦ b) ν_B := integrable_sq_imp_integrable_id hb₂_int
  have hk_int := integrableOn_serviceResidualKernel hB_nn hb₂_int
  have heq : serviceSpectralMultiplier ν_B =
      fun s ↦ ∫ u in Set.Ioi (0 : ℝ), serviceResidualKernel ν_B u * Real.cos (s * u) :=
    funext (serviceFilter_cosine_eq hB_nn hb₂_int)
  rw [heq]
  refine MeasureTheory.continuous_of_dominated
    (fun s ↦ ((measurable_serviceResidualKernel ν_B).mul
      (Real.measurable_cos.comp (measurable_const.mul measurable_id))).aestronglyMeasurable)
    (fun s ↦ Eventually.of_forall fun u ↦ ?_) hk_int
    (Eventually.of_forall fun u ↦ by fun_prop)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (serviceResidualKernel_nonneg _ _)]
  exact mul_le_of_le_one_right (serviceResidualKernel_nonneg _ _) (Real.abs_cos_le_one _)

/-- Perturbing unit service (`\label{lem:service}`, `\eqref{eq:kernelmass}`,
`\eqref{eq:servicegap}`): when `𝔼[B] = 1` and `𝔼[B²] < ∞`, `h_B(u) = k_B(u) - (1 - u)_+ ≥ 0`,
`∫₀^∞ h_B(u) du = Var(B) / 2`, and the change in second-order coefficient is bounded by
`L_C Var(B) / 2`. -/
theorem perturbing_unit_service {ν_B : Measure ℝ} [IsProbabilityMeasure ν_B]
    (hB_nn : ∀ᵐ b ∂ν_B, 0 ≤ b) (hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B)
    (hb₁ : (∫ b, b ∂ν_B) = 1) :
    (∀ u : ℝ, 0 ≤ serviceResidualKernel ν_B u - max 0 (1 - u)) ∧
    (∫ u in Set.Ioi (0 : ℝ), (serviceResidualKernel ν_B u - max 0 (1 - u))) =
      Var[id; ν_B] / 2 ∧
    (∀ {Ω_F : Type*} [MeasurableSpace Ω_F] (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
      {M : ℝ} {F : ℝ → Ω_F → ℝ}, Measurable (Function.uncurry F) →
      (∀ t ω, 0 ≤ F t ω) → (∀ t ω, F t ω ≤ M) → {C₀ L_C : ℝ} →
      (∀ t : ℝ, (∫ ω₁, F 0 ω₁ * F t ω₁ ∂P_F) ∈ Set.Icc C₀ (C₀ + L_C)) →
      ∀ {c₁ c₂ : ℝ}, 0 < c₁ → 0 < c₂ →
        |secondOrderCoeff P_F ν_B F c₂ - secondOrderCoeff P_F ν_B F c₁ -
          (secondOrderCoeff P_F (Measure.dirac 1) F c₂ -
            secondOrderCoeff P_F (Measure.dirac 1) F c₁)| ≤ L_C * (Var[id; ν_B] / 2)) := by
  have hb₁_int : Integrable (fun b : ℝ ↦ b) ν_B := integrable_sq_imp_integrable_id hb₂_int
  have hk_int := integrableOn_serviceResidualKernel hB_nn hb₂_int
  have hnonneg : ∀ u : ℝ, 0 ≤ serviceResidualKernel ν_B u - max 0 (1 - u) := by
    intro u
    rw [sub_nonneg, serviceResidualKernel_apply]
    have hconv : ConvexOn ℝ Set.univ (fun b : ℝ ↦ max 0 (b - u)) :=
      (convexOn_const 0 convex_univ).sup
        ((convexOn_id convex_univ).sub (concaveOn_const u convex_univ))
    have hcont : Continuous (fun b : ℝ ↦ max 0 (b - u)) := by fun_prop
    have hint : Integrable (fun b : ℝ ↦ max 0 (b - u)) ν_B := integrable_max_zero_sub hb₁_int u
    have hj := ConvexOn.map_integral_le hconv hcont.continuousOn isClosed_univ
      (Eventually.of_forall fun _ ↦ Set.mem_univ _) hb₁_int hint
    simpa [hb₁] using hj
  have hB_nn_unit : ∀ᵐ b ∂(Measure.dirac (1 : ℝ)), 0 ≤ b :=
    (ae_dirac_iff measurableSet_Ici).mpr zero_le_one
  have hb₂_unit : Integrable (fun b : ℝ ↦ b ^ 2) (Measure.dirac 1) :=
    integrable_dirac (by norm_num)
  have hk_unit_int := integrableOn_serviceResidualKernel hB_nn_unit hb₂_unit
  have hk_unit_eq : serviceResidualKernel (Measure.dirac 1) = fun u : ℝ ↦ max 0 (1 - u) := by
    ext u; rw [serviceResidualKernel_apply, integral_dirac]
  have hk1_int : IntegrableOn (fun u : ℝ ↦ max 0 (1 - u)) (Set.Ioi 0) volume := by
    simpa [hk_unit_eq] using hk_unit_int
  have hmass_unit : (∫ u in Set.Ioi (0 : ℝ), max 0 (1 - u)) = 1 / 2 := by
    have h := integral_serviceResidualKernel_eq hB_nn_unit hb₂_unit
    rw [hk_unit_eq, integral_dirac] at h
    simpa using h
  have hvar_eq : Var[id; ν_B] = (∫ b, b ^ 2 ∂ν_B) - 1 := by
    rw [ProbabilityTheory.variance_eq_sub
      (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable |>.mpr hb₂_int)]
    dsimp only [Pi.pow_apply, id_eq]
    rw [hb₁]
    simp
  have hmass : (∫ u in Set.Ioi (0 : ℝ), (serviceResidualKernel ν_B u - max 0 (1 - u))) =
      Var[id; ν_B] / 2 := by
    rw [integral_sub hk_int hk1_int, integral_serviceResidualKernel_eq hB_nn hb₂_int,
      hmass_unit, hvar_eq]
    ring
  refine ⟨hnonneg, hmass, ?_⟩
  intro Ω_F _ P_F _ M F hF_meas hF_nonneg hF_le C₀ L_C hC_rng c₁ c₂ _ _
  have hC_meas (c : ℝ) : Measurable (fun u : ℝ ↦ ∫ ω₁, F 0 ω₁ * F (-c * u) ω₁ ∂P_F) := by
    have hm_prod : Measurable
        (Function.uncurry fun (u : ℝ) (ω₁ : Ω_F) ↦ F 0 ω₁ * F (-c * u) ω₁) :=
      (hF_meas.comp (measurable_const.prodMk measurable_snd)).mul
        (hF_meas.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd))
    exact hm_prod.stronglyMeasurable.integral_prod_right'.measurable
  have hdiff_eq :
      secondOrderCoeff P_F ν_B F c₂ - secondOrderCoeff P_F ν_B F c₁ -
        (secondOrderCoeff P_F (Measure.dirac 1) F c₂ -
          secondOrderCoeff P_F (Measure.dirac 1) F c₁) =
      ∫ u in Set.Ioi (0 : ℝ), (serviceResidualKernel ν_B u - max 0 (1 - u)) *
        ((∫ ω₁, F 0 ω₁ * F (-c₂ * u) ω₁ ∂P_F) - ∫ ω₁, F 0 ω₁ * F (-c₁ * u) ω₁ ∂P_F) := by
    have hint_c (ν : Measure ℝ) [IsProbabilityMeasure ν]
        (hk : IntegrableOn (serviceResidualKernel ν) (Set.Ioi 0) volume)
        (hk_nn : ∀ u, 0 ≤ serviceResidualKernel ν u) (c : ℝ) :
        IntegrableOn
          (fun u : ℝ ↦ serviceResidualKernel ν u * ∫ ω₁, F 0 ω₁ * F (-c * u) ω₁ ∂P_F)
          (Set.Ioi 0) volume := by
      refine (hk.const_mul (M ^ 2)).mono'
        (((measurable_serviceResidualKernel ν).mul (hC_meas c)).aestronglyMeasurable)
        (Eventually.of_forall fun u ↦ ?_)
      have hC_nn : 0 ≤ ∫ ω₁, F 0 ω₁ * F (-c * u) ω₁ ∂P_F :=
        integral_nonneg fun ω₁ ↦ mul_nonneg (hF_nonneg _ _) (hF_nonneg _ _)
      have hC_le : (∫ ω₁, F 0 ω₁ * F (-c * u) ω₁ ∂P_F) ≤ M ^ 2 := by
        calc (∫ ω₁, F 0 ω₁ * F (-c * u) ω₁ ∂P_F)
            ≤ ∫ _ : Ω_F, M ^ 2 ∂P_F := by
              refine integral_mono_of_nonneg
                (Eventually.of_forall fun ω₁ ↦ mul_nonneg (hF_nonneg _ _) (hF_nonneg _ _))
                (integrable_const _) (Eventually.of_forall fun ω₁ ↦ ?_)
              nlinarith [hF_nonneg 0 ω₁, hF_le 0 ω₁, hF_nonneg (-c * u) ω₁, hF_le (-c * u) ω₁]
          _ = M ^ 2 := by simp
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk_nn u), abs_of_nonneg hC_nn, mul_comm]
      exact mul_le_mul_of_nonneg_right hC_le (hk_nn u)
    have hA1 : secondOrderCoeff P_F ν_B F c₂ =
        ∫ u in Set.Ioi (0 : ℝ), serviceResidualKernel ν_B u *
          ∫ ω₁, F 0 ω₁ * F (-c₂ * u) ω₁ ∂P_F := by
      rw [secondOrderCoeff_def]; dsimp only; rw [hb₁, one_mul]
    have hA2 : secondOrderCoeff P_F ν_B F c₁ =
        ∫ u in Set.Ioi (0 : ℝ), serviceResidualKernel ν_B u *
          ∫ ω₁, F 0 ω₁ * F (-c₁ * u) ω₁ ∂P_F := by
      rw [secondOrderCoeff_def]; dsimp only; rw [hb₁, one_mul]
    have hA3 : secondOrderCoeff P_F (Measure.dirac 1) F c₂ =
        ∫ u in Set.Ioi (0 : ℝ), max 0 (1 - u) *
          ∫ ω₁, F 0 ω₁ * F (-c₂ * u) ω₁ ∂P_F := by
      rw [secondOrderCoeff_def]; dsimp only; rw [integral_dirac, one_mul, hk_unit_eq]
    have hA4 : secondOrderCoeff P_F (Measure.dirac 1) F c₁ =
        ∫ u in Set.Ioi (0 : ℝ), max 0 (1 - u) *
          ∫ ω₁, F 0 ω₁ * F (-c₁ * u) ω₁ ∂P_F := by
      rw [secondOrderCoeff_def]; dsimp only; rw [integral_dirac, one_mul, hk_unit_eq]
    rw [hA1, hA2, hA3, hA4]
    have i1 := hint_c ν_B hk_int (serviceResidualKernel_nonneg ν_B) c₂
    have i2 := hint_c ν_B hk_int (serviceResidualKernel_nonneg ν_B) c₁
    have i3 := hint_c (Measure.dirac 1) hk_unit_int
      (serviceResidualKernel_nonneg (Measure.dirac 1)) c₂
    have i4 := hint_c (Measure.dirac 1) hk_unit_int
      (serviceResidualKernel_nonneg (Measure.dirac 1)) c₁
    simp only [hk_unit_eq] at i3 i4
    rw [← integral_sub i1 i2, ← integral_sub i3 i4]
    change (∫ u in Set.Ioi (0 : ℝ),
        ((fun u ↦ serviceResidualKernel ν_B u * ∫ ω₁, F 0 ω₁ * F (-c₂ * u) ω₁ ∂P_F) -
          fun u ↦ serviceResidualKernel ν_B u * ∫ ω₁, F 0 ω₁ * F (-c₁ * u) ω₁ ∂P_F) u) -
      (∫ u in Set.Ioi (0 : ℝ),
        ((fun u ↦ max 0 (1 - u) * ∫ ω₁, F 0 ω₁ * F (-c₂ * u) ω₁ ∂P_F) -
          fun u ↦ max 0 (1 - u) * ∫ ω₁, F 0 ω₁ * F (-c₁ * u) ω₁ ∂P_F) u) = _
    rw [← integral_sub (i1.sub i2) (i3.sub i4)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp only [Pi.sub_apply]
    ring
  rw [hdiff_eq]
  have hL_nn : 0 ≤ L_C := by
    have h0 := hC_rng 0
    linarith [h0.1, h0.2]
  have hdom_int : IntegrableOn
      (fun u : ℝ ↦ (serviceResidualKernel ν_B u - max 0 (1 - u)) * L_C) (Set.Ioi 0) volume :=
    (hk_int.sub hk1_int).mul_const L_C
  calc |∫ u in Set.Ioi (0 : ℝ), (serviceResidualKernel ν_B u - max 0 (1 - u)) *
          ((∫ ω₁, F 0 ω₁ * F (-c₂ * u) ω₁ ∂P_F) - ∫ ω₁, F 0 ω₁ * F (-c₁ * u) ω₁ ∂P_F)|
      ≤ ∫ u in Set.Ioi (0 : ℝ), ‖(serviceResidualKernel ν_B u - max 0 (1 - u)) *
          ((∫ ω₁, F 0 ω₁ * F (-c₂ * u) ω₁ ∂P_F) - ∫ ω₁, F 0 ω₁ * F (-c₁ * u) ω₁ ∂P_F)‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
    _ ≤ ∫ u in Set.Ioi (0 : ℝ), (serviceResidualKernel ν_B u - max 0 (1 - u)) * L_C := by
        refine setIntegral_mono_on ?_ hdom_int measurableSet_Ioi fun u _ ↦ ?_
        · refine hdom_int.mono'
            ((((measurable_serviceResidualKernel ν_B).sub
              (measurable_const.max (measurable_const.sub measurable_id))).mul
              ((hC_meas c₂).sub (hC_meas c₁))).norm.aestronglyMeasurable)
            (Eventually.of_forall fun u ↦ ?_)
          have h1 := hC_rng (-c₂ * u)
          have h2 := hC_rng (-c₁ * u)
          have habs : |(∫ ω₁, F 0 ω₁ * F (-c₂ * u) ω₁ ∂P_F) -
              ∫ ω₁, F 0 ω₁ * F (-c₁ * u) ω₁ ∂P_F| ≤ L_C :=
            abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
          rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnonneg u)]
          exact mul_le_mul_of_nonneg_left habs (hnonneg u)
        · have h1 := hC_rng (-c₂ * u)
          have h2 := hC_rng (-c₁ * u)
          have habs : |(∫ ω₁, F 0 ω₁ * F (-c₂ * u) ω₁ ∂P_F) -
              ∫ ω₁, F 0 ω₁ * F (-c₁ * u) ω₁ ∂P_F| ≤ L_C :=
            abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnonneg u)]
          exact mul_le_mul_of_nonneg_left habs (hnonneg u)
    _ = (∫ u in Set.Ioi (0 : ℝ), (serviceResidualKernel ν_B u - max 0 (1 - u))) * L_C :=
        integral_mul_const _ _
    _ = L_C * (Var[id; ν_B] / 2) := by rw [hmass]; ring

end ServiceMultiplier

/-! ### 2. Bochner spectral representation and service criterion (`\label{thm:servicecriterion}`) -/

section ServiceCriterion

/-- Bochner spectral representation (`\eqref{eq:spectral}`) and second-order coefficient
identity (`\label{lem:servicefilter}`, `\eqref{eq:servicefilter}`) for any bounded stationary
mean-square-continuous process `F`. -/
theorem serviceFilter_spectral_eq {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    (hB_nn : ∀ᵐ b ∂ν_B, 0 ≤ b) (hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B)
    {M : ℝ}
    {F : ℝ → Ω_F → ℝ} (hF_stat : IsStationaryProcess P_F F)
    (hF_msc : IsMeanSquareContinuous P_F F)
    (hF_nonneg : ∀ t ω, 0 ≤ F t ω) (hF_le : ∀ t ω, F t ω ≤ M) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      (∀ t : ℝ, cov[fun ω ↦ F 0 ω, fun ω ↦ F t ω; P_F] = ∫ ω, Real.cos (ω * t) ∂μ) ∧
      (∀ c : ℝ, secondOrderCoeff P_F ν_B F c =
        ((∫ ω₁, F 0 ω₁ ∂P_F) ^ 2 * (∫ b, b ∂ν_B) * (∫ b, b ^ 2 ∂ν_B)) / 2 +
          (∫ b, b ∂ν_B) * ∫ ω, serviceSpectralMultiplier ν_B (c * ω) ∂μ) := by
  let a : ℝ := ∫ ω₁, F 0 ω₁ ∂P_F
  let b₁ : ℝ := ∫ b, b ∂ν_B
  let b₂ : ℝ := ∫ b, b ^ 2 ∂ν_B
  have hb₁_int : Integrable (fun b : ℝ ↦ b) ν_B := integrable_sq_imp_integrable_id hb₂_int
  have hk_int := integrableOn_serviceResidualKernel hB_nn hb₂_int
  let K : ℝ → ℝ := fun t ↦ cov[fun ω ↦ F 0 ω, fun ω ↦ F t ω; P_F]
  have hK_cont : Continuous K :=
    hF_stat.continuous_covariance_of_bounded hF_msc (fun t ω ↦ by
      rw [abs_of_nonneg (hF_nonneg t ω)]; exact hF_le t ω)
  have hmem (t : ℝ) : MemLp (fun ω ↦ F t ω) 2 P_F :=
    MemLp.of_bound (hF_stat.measurable_eval t).aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hF_nonneg t ω)]; exact hF_le t ω)
  have hint_prod_F (s t : ℝ) : Integrable (fun ω ↦ (F s ω - a) * (F t ω - a)) P_F :=
    ((hmem s).sub (memLp_const a)).integrable_mul ((hmem t).sub (memLp_const a))
  have hK_pd : TauCeti.IsPositiveDefiniteSub (fun t : ℝ ↦ (K t : ℂ)) := by
    rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
    intro n c v
    have hcov_pair (i j : Fin n) :
        (K (v i - v j) : ℂ) =
          ∫ ω, ((F (v i) ω - a : ℝ) : ℂ) * ((F (v j) ω - a : ℝ) : ℂ) ∂P_F := by
      have h1 : K (v i - v j) = cov[fun ω ↦ F (v j) ω, fun ω ↦ F (v i) ω; P_F] := by
        dsimp [K]
        rw [hF_stat.covariance_eq (v j) (v i)]
      have h2 : cov[fun ω ↦ F (v j) ω, fun ω ↦ F (v i) ω; P_F] =
          ∫ ω, (F (v i) ω - a) * (F (v j) ω - a) ∂P_F := by
        rw [ProbabilityTheory.covariance_comm,
          ProbabilityTheory.covariance_eq_sub (hmem (v i)) (hmem (v j))]
        dsimp [Pi.mul_apply]
        have hmi : (∫ ω, F (v i) ω ∂P_F) = a := hF_stat.integral_eq (v i)
        have hmj : (∫ ω, F (v j) ω ∂P_F) = a := hF_stat.integral_eq (v j)
        have hexp :
            (∫ ω, (F (v i) ω - a) * (F (v j) ω - a) ∂P_F) =
            (∫ ω, F (v i) ω * F (v j) ω ∂P_F) - a * (∫ ω, F (v j) ω ∂P_F) -
              (∫ ω, F (v i) ω ∂P_F) * a + a * a := by
          have hint1 : Integrable (fun ω ↦ F (v i) ω * F (v j) ω) P_F :=
            (hmem (v i)).integrable_mul (hmem (v j))
          have hint2 : Integrable (fun ω ↦ a * F (v j) ω) P_F :=
            ((hmem (v j)).integrable (by norm_num)).const_mul a
          have hint3 : Integrable (fun ω ↦ F (v i) ω * a) P_F :=
            ((hmem (v i)).integrable (by norm_num)).mul_const a
          have hrew : (fun ω ↦ (F (v i) ω - a) * (F (v j) ω - a)) =
              fun ω ↦ F (v i) ω * F (v j) ω - a * F (v j) ω - F (v i) ω * a + a * a := by
            ext ω; ring
          rw [hrew]
          have h12 : Integrable (fun ω ↦ F (v i) ω * F (v j) ω - a * F (v j) ω) P_F :=
            hint1.sub hint2
          have h123 : Integrable
              (fun ω ↦ F (v i) ω * F (v j) ω - a * F (v j) ω - F (v i) ω * a) P_F :=
            h12.sub hint3
          rw [integral_add h123 (integrable_const (a * a)),
            integral_sub h12 hint3, integral_sub hint1 hint2,
            integral_const_mul, integral_mul_const, integral_const]
          simp
        rw [hexp, hmi, hmj]
        ring
      rw [h1, h2]
      have hof := (Complex.ofRealCLM.integral_comp_comm (hint_prod_F (v i) (v j))).symm
      dsimp [Complex.ofRealCLM] at hof
      rw [hof]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      push_cast; ring
    have hint_finset {ι : Type} (s : Finset ι) (g : ι → Ω_F → ℂ) :
        (∀ x ∈ s, Integrable (g x) P_F) → Integrable (fun ω ↦ ∑ x ∈ s, g x ω) P_F := by
      classical
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert x s hx ih =>
        intro hg
        simp_rw [Finset.sum_insert hx]
        exact (hg x (Finset.mem_insert_self x s)).add
          (ih fun y hy ↦ hg y (Finset.mem_insert_of_mem hy))
    have hint_sum {ι : Type} (s : Finset ι) (g : ι → Ω_F → ℂ)
        (hg : ∀ x ∈ s, Integrable (g x) P_F) :
        (∑ x ∈ s, ∫ ω, g x ω ∂P_F) = ∫ ω, ∑ x ∈ s, g x ω ∂P_F := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        have hg_s : ∀ y ∈ s, Integrable (g y) P_F := fun y hy ↦ hg y (Finset.mem_insert_of_mem hy)
        rw [Finset.sum_insert hx, ih hg_s,
          ← integral_add (hg x (Finset.mem_insert_self x s)) (hint_finset s g hg_s)]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        dsimp only
        rw [Finset.sum_insert hx]
    have hsum_eq :
        (∑ i : Fin n, ∑ j : Fin n, c i * conj (c j) * (K (v i - v j) : ℂ)) =
        ((∫ ω, Complex.normSq (∑ i : Fin n, c i * ((F (v i) ω - a : ℝ) : ℂ)) ∂P_F : ℝ) : ℂ) := by
      have hterm (i j : Fin n) :
          c i * conj (c j) * (K (v i - v j) : ℂ) =
          ∫ ω, (c i * ((F (v i) ω - a : ℝ) : ℂ)) *
            conj (c j * ((F (v j) ω - a : ℝ) : ℂ)) ∂P_F := by
        rw [hcov_pair i j, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        simp only [map_mul, Complex.conj_ofReal]
        ring
      simp_rw [hterm]
      have hint_ij (i j : Fin n) :
          Integrable (fun ω ↦ (c i * ((F (v i) ω - a : ℝ) : ℂ)) *
            conj (c j * ((F (v j) ω - a : ℝ) : ℂ))) P_F := by
        have h_const : Integrable (fun ω ↦ (c i * conj (c j)) *
            (((F (v i) ω - a) * (F (v j) ω - a) : ℝ) : ℂ)) P_F :=
          (hint_prod_F (v i) (v j)).ofReal.const_mul (c i * conj (c j))
        refine h_const.congr (Eventually.of_forall fun ω ↦ ?_)
        simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
        ring
      have hinner_sum (i : Fin n) :
          (∑ j : Fin n, ∫ ω, (c i * ((F (v i) ω - a : ℝ) : ℂ)) *
            conj (c j * ((F (v j) ω - a : ℝ) : ℂ)) ∂P_F) =
          ∫ ω, ∑ j : Fin n, (c i * ((F (v i) ω - a : ℝ) : ℂ)) *
            conj (c j * ((F (v j) ω - a : ℝ) : ℂ)) ∂P_F :=
        hint_sum Finset.univ _ fun j _ ↦ hint_ij i j
      simp_rw [hinner_sum]
      rw [hint_sum Finset.univ _ fun i _ ↦ hint_finset Finset.univ _ fun j _ ↦ hint_ij i j]
      have hnorm_eq :
          (fun ω ↦ Complex.normSq (∑ i : Fin n, c i * ((F (v i) ω - a : ℝ) : ℂ))) =
          fun ω ↦ (∑ i : Fin n, ∑ j : Fin n,
            (c i * ((F (v i) ω - a : ℝ) : ℂ)) *
              conj (c j * ((F (v j) ω - a : ℝ) : ℂ))).re := by
        ext ω
        have hc := congrArg Complex.re
          (Complex.normSq_eq_conj_mul_self
            (z := ∑ i : Fin n, c i * ((F (v i) ω - a : ℝ) : ℂ)))
        dsimp only [Complex.ofReal_re] at hc
        rw [hc, mul_comm, map_sum, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
      have hint_tot : Integrable (fun ω ↦ ∑ i : Fin n, ∑ j : Fin n,
          (c i * ((F (v i) ω - a : ℝ) : ℂ)) *
            conj (c j * ((F (v j) ω - a : ℝ) : ℂ))) P_F :=
        hint_finset Finset.univ _ fun i _ ↦ hint_finset Finset.univ _ fun j _ ↦ hint_ij i j
      have hre_int :
          (∫ ω, Complex.normSq (∑ i : Fin n, c i * ((F (v i) ω - a : ℝ) : ℂ)) ∂P_F) =
          (∫ ω, ∑ i : Fin n, ∑ j : Fin n,
            (c i * ((F (v i) ω - a : ℝ) : ℂ)) *
              conj (c j * ((F (v j) ω - a : ℝ) : ℂ)) ∂P_F).re := by
        rw [hnorm_eq]
        exact Complex.reCLM.integral_comp_comm hint_tot
      have him_zero : ∀ ω : Ω_F, (∑ i : Fin n, ∑ j : Fin n,
          (c i * ((F (v i) ω - a : ℝ) : ℂ)) *
            conj (c j * ((F (v j) ω - a : ℝ) : ℂ))).im = 0 := by
        intro ω
        have hc := congrArg Complex.im
          (Complex.normSq_eq_conj_mul_self
            (z := ∑ i : Fin n, c i * ((F (v i) ω - a : ℝ) : ℂ)))
        dsimp only [Complex.ofReal_im] at hc
        rw [hc, mul_comm, map_sum, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
      have him_int : (∫ ω, ∑ i : Fin n, ∑ j : Fin n,
          (c i * ((F (v i) ω - a : ℝ) : ℂ)) *
            conj (c j * ((F (v j) ω - a : ℝ) : ℂ)) ∂P_F).im = 0 := by
        have hcomm := Complex.imCLM.integral_comp_comm hint_tot
        dsimp [Complex.imCLM] at hcomm
        rw [← hcomm]
        simp_rw [him_zero]
        simp
      apply Complex.ext
      · exact hre_int.symm
      · exact him_int
    rw [hsum_eq]
    exact Complex.zero_le_real.mpr (integral_nonneg fun _ ↦ Complex.normSq_nonneg _)
  obtain ⟨μ₀, _, hrep₀⟩ := TauCeti.exists_isFiniteMeasure_integral_fourierAtom_eq
    (fun t : ℝ ↦ (K t : ℂ)) (Complex.continuous_ofReal.comp hK_cont) hK_pd
  let μ : Measure ℝ := μ₀.map (fun q : ℝ ↦ 2 * Real.pi * q)
  have hm_scale : Measurable (fun q : ℝ ↦ 2 * Real.pi * q) := measurable_const.mul measurable_id
  have hfin_μ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map μ₀ (fun q : ℝ ↦ 2 * Real.pi * q)
  have hK_cos (t : ℝ) : K t = ∫ ω, Real.cos (ω * t) ∂μ := by
    have hre := congrArg Complex.re (hrep₀ t)
    dsimp only [Complex.ofReal_re] at hre
    have hre_int : (∫ q, TauCeti.fourierAtom t q ∂μ₀).re =
        ∫ q, (TauCeti.fourierAtom t q).re ∂μ₀ :=
      (Complex.reCLM.integral_comp_comm (TauCeti.integrable_fourierAtom μ₀ t)).symm
    rw [hre_int] at hre
    have hcos_q (q : ℝ) : (TauCeti.fourierAtom t q).re = Real.cos ((2 * Real.pi * q) * t) := by
      rw [TauCeti.fourierAtom_apply, RCLike.inner_apply, conj_trivial]
      have harg : -2 * ((Real.pi : ℝ) : ℂ) * Complex.I * ((t * q : ℝ) : ℂ) =
          ((-2 * Real.pi * q * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
      have harg2 : -2 * Real.pi * q * t = -((2 * Real.pi * q) * t) := by ring
      rw [harg2, Real.cos_neg]
    simp_rw [hcos_q] at hre
    rw [hre, integral_map hm_scale.aemeasurable (by fun_prop)]
  refine ⟨μ, hfin_μ, hK_cos, ?_⟩
  intro c
  have hK_even (u : ℝ) : K (-c * u) = K (c * u) := by
    rw [hK_cos (-c * u), hK_cos (c * u)]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    have harg : ω * (-c * u) = -(ω * (c * u)) := by ring
    rw [harg, Real.cos_neg]
  have hcorr (u : ℝ) : (∫ ω₁, F 0 ω₁ * F (-c * u) ω₁ ∂P_F) =
      a ^ 2 + ∫ ω, Real.cos ((c * ω) * u) ∂μ := by
    have hcov_u := ProbabilityTheory.covariance_eq_sub (hmem 0) (hmem (-c * u))
    dsimp [Pi.mul_apply] at hcov_u
    have hmean_u : (∫ ω₁, F (-c * u) ω₁ ∂P_F) = a := hF_stat.integral_eq (-c * u)
    have hK_u : K (-c * u) = (∫ ω₁, F 0 ω₁ * F (-c * u) ω₁ ∂P_F) - a * a := by
      dsimp [K, a] at hcov_u ⊢
      rw [hmean_u] at hcov_u
      linarith
    have hcos_comm : (∫ ω, Real.cos (ω * (c * u)) ∂μ) =
        ∫ ω, Real.cos ((c * ω) * u) ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      ring_nf
    rw [hK_even u, hK_cos (c * u), hcos_comm] at hK_u
    linarith
  rw [secondOrderCoeff_def]
  simp_rw [hcorr, mul_add]
  let μ_u : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hint1 : IntegrableOn (fun u : ℝ ↦ serviceResidualKernel ν_B u * a ^ 2) (Set.Ioi 0) volume :=
    hk_int.mul_const (a ^ 2)
  have hm_prod : Measurable
      (Function.uncurry fun (u ω : ℝ) ↦ serviceResidualKernel ν_B u * Real.cos ((c * ω) * u)) :=
    ((measurable_serviceResidualKernel ν_B).comp measurable_fst).mul
      (Real.measurable_cos.comp
        ((measurable_const.mul measurable_snd).mul measurable_fst))
  have hint_prod : Integrable
      (Function.uncurry fun (u ω : ℝ) ↦ serviceResidualKernel ν_B u * Real.cos ((c * ω) * u))
      (μ_u.prod μ) := by
    have hdom : Integrable
        (Function.uncurry fun (u _ : ℝ) ↦ serviceResidualKernel ν_B u) (μ_u.prod μ) := by
      simpa [Function.uncurry_def] using hk_int.comp_fst μ
    refine hdom.mono' hm_prod.aestronglyMeasurable (Eventually.of_forall fun ⟨u, ω⟩ ↦ ?_)
    dsimp [Function.uncurry]
    rw [abs_mul, abs_of_nonneg (serviceResidualKernel_nonneg _ _)]
    exact mul_le_of_le_one_right (serviceResidualKernel_nonneg _ _) (Real.abs_cos_le_one _)
  have hint2 : IntegrableOn
      (fun u : ℝ ↦ serviceResidualKernel ν_B u * ∫ ω, Real.cos ((c * ω) * u) ∂μ)
      (Set.Ioi 0) volume := by
    have h1 := hint_prod.integral_prod_left
    refine h1.congr (Eventually.of_forall fun u ↦ ?_)
    dsimp [Function.uncurry]
    rw [integral_const_mul]
  rw [integral_add hint1 hint2, integral_mul_const, integral_serviceResidualKernel_eq hB_nn hb₂_int]
  have hswap := integral_integral_swap hint_prod
  dsimp [Function.uncurry, μ_u] at hswap
  have h_lhs_swap :
      (∫ u in Set.Ioi (0 : ℝ), ∫ ω, serviceResidualKernel ν_B u * Real.cos ((c * ω) * u) ∂μ) =
      ∫ u in Set.Ioi (0 : ℝ), serviceResidualKernel ν_B u * ∫ ω, Real.cos ((c * ω) * u) ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [integral_const_mul]
  have h_rhs_swap :
      (∫ ω, ∫ u in Set.Ioi (0 : ℝ),
        serviceResidualKernel ν_B u * Real.cos ((c * ω) * u) ∂volume ∂μ) =
      ∫ ω, serviceSpectralMultiplier ν_B (c * ω) ∂μ := by
    refine integral_congr_ae (μ := μ) (Eventually.of_forall fun ω ↦ ?_)
    exact (serviceFilter_cosine_eq hB_nn hb₂_int (c * ω)).symm
  rw [← h_lhs_swap, hswap, h_rhs_swap]
  dsimp [a, b₁, b₂]
  ring

/-- Universal second-order service criterion (`\label{thm:servicecriterion}`): for a nonnegative
service distribution with `0 < 𝔼[B]` and `𝔼[B²] < ∞`, nonincreasing `H_B` on `[0, ∞)` is
equivalent to nonincreasing `A_B` on `(0, ∞)` for every bounded nonnegative mean-square-continuous
stationary environment of positive mean, and also for every finite-state continuous-time Markov
chain with strictly positive intensity and positive off-diagonal transition rates; when this fails,
such a finite-state environment exhibits a strict workload reversal `w_ε(c₁) < w_ε(c₂)` for some
`0 < c₁ < c₂` and all sufficiently small `ε > 0`. -/
theorem universal_second_order_service_criterion
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    (hB_nn : ∀ᵐ b ∂ν_B, 0 ≤ b)
    (hb₁_pos : 0 < ∫ b, b ∂ν_B)
    (hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B) :
    (AntitoneOn (serviceSpectralMultiplier ν_B) (Set.Ici 0) ↔
      ∀ (Ω_F : Type) [MeasurableSpace Ω_F] (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
        (M : ℝ) (F : ℝ → Ω_F → ℝ),
        0 < M → IsStationaryProcess P_F F → IsMeanSquareContinuous P_F F →
        (∀ t ω, 0 ≤ F t ω) → (∀ t ω, F t ω ≤ M) → (0 < ∫ ω₁, F 0 ω₁ ∂P_F) →
        AntitoneOn (secondOrderCoeff P_F ν_B F) (Set.Ioi 0)) ∧
    ((∀ (Ω_F : Type) [MeasurableSpace Ω_F] (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
        (M : ℝ) (F : ℝ → Ω_F → ℝ),
        0 < M → IsStationaryProcess P_F F → IsMeanSquareContinuous P_F F →
        (∀ t ω, 0 ≤ F t ω) → (∀ t ω, F t ω ≤ M) → (0 < ∫ ω₁, F 0 ω₁ ∂P_F) →
        AntitoneOn (secondOrderCoeff P_F ν_B F) (Set.Ioi 0)) ↔
      ∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ) (f : Fin n → ℝ),
        1 ≤ n → Q.IsMarkovGenerator → (∀ i j, i ≠ j → 0 < Q i j) →
        IsProbDist π → π ᵥ* Q = 0 → Function.Injective f → (∀ x, 0 < f x) →
        AntitoneOn
          (secondOrderCoeff (ctmcPathMeasure Q π) ν_B (fun t ω ↦ f (ctmcProcess t ω)))
          (Set.Ioi 0)) ∧
    (¬ AntitoneOn (serviceSpectralMultiplier ν_B) (Set.Ici 0) →
      ∃ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ) (f : Fin n → ℝ)
        (M c₁ c₂ ε₀ : ℝ),
        1 ≤ n ∧ Q.IsMarkovGenerator ∧ (∀ i j, i ≠ j → 0 < Q i j) ∧
        IsProbDist π ∧ π ᵥ* Q = 0 ∧ Function.Injective f ∧
        (∀ x, 0 < f x) ∧ (∀ x, f x ≤ M) ∧
        0 < M ∧ 0 < c₁ ∧ c₁ < c₂ ∧ 0 < ε₀ ∧
        ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
          ε * M * (∫ b, b ∂ν_B) < 1 ∧
          meanWorkload (ctmcPathMeasure Q π) ν_B (fun t ω ↦ f (ctmcProcess t ω)) M ε c₁ <
            meanWorkload (ctmcPathMeasure Q π) ν_B (fun t ω ↦ f (ctmcProcess t ω)) M ε c₂) := by
  have hb₁_int : Integrable (fun b : ℝ ↦ b) ν_B := integrable_sq_imp_integrable_id hb₂_int
  have hk_int := integrableOn_serviceResidualKernel hB_nn hb₂_int
  let b₁ : ℝ := ∫ b, b ∂ν_B
  let b₂ : ℝ := ∫ b, b ^ 2 ∂ν_B
  have h_i_to_ii : AntitoneOn (serviceSpectralMultiplier ν_B) (Set.Ici 0) →
      ∀ (Ω_F : Type) [MeasurableSpace Ω_F] (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
        (M : ℝ) (F : ℝ → Ω_F → ℝ),
        0 < M → IsStationaryProcess P_F F → IsMeanSquareContinuous P_F F →
        (∀ t ω, 0 ≤ F t ω) → (∀ t ω, F t ω ≤ M) → (0 < ∫ ω₁, F 0 ω₁ ∂P_F) →
        AntitoneOn (secondOrderCoeff P_F ν_B F) (Set.Ioi 0) := by
    intro hH_anti Ω_F _ P_F _ M F _ hF_stat hF_msc hF_nonneg hF_le _
    obtain ⟨μ, _, _, hspec⟩ :=
      serviceFilter_spectral_eq P_F ν_B hB_nn hb₂_int hF_stat hF_msc hF_nonneg hF_le
    intro c₁ hc₁ c₂ hc₂ hc₁₂
    rw [hspec c₁, hspec c₂]
    have hH_le (ω : ℝ) :
        serviceSpectralMultiplier ν_B (c₂ * ω) ≤ serviceSpectralMultiplier ν_B (c₁ * ω) := by
      have habs : |c₁ * ω| ≤ |c₂ * ω| := by
        rw [abs_mul, abs_mul, abs_of_pos (Set.mem_Ioi.mp hc₁), abs_of_pos (Set.mem_Ioi.mp hc₂)]
        exact mul_le_mul_of_nonneg_right hc₁₂ (abs_nonneg ω)
      have hev1 : serviceSpectralMultiplier ν_B (c₁ * ω) =
          serviceSpectralMultiplier ν_B |c₁ * ω| := by
        rcases le_total 0 (c₁ * ω) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, serviceSpectralMultiplier_neg]
      have hev2 : serviceSpectralMultiplier ν_B (c₂ * ω) =
          serviceSpectralMultiplier ν_B |c₂ * ω| := by
        rcases le_total 0 (c₂ * ω) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, serviceSpectralMultiplier_neg]
      rw [hev1, hev2]
      exact hH_anti (abs_nonneg _) (abs_nonneg _) habs
    have hint_H (c : ℝ) : Integrable (fun ω : ℝ ↦ serviceSpectralMultiplier ν_B (c * ω)) μ := by
      refine Integrable.of_bound
        ((continuous_serviceSpectralMultiplier hB_nn hb₂_int).comp
          (continuous_const.mul continuous_id)).aestronglyMeasurable
        (b₂ / 2) (Eventually.of_forall fun ω ↦ ?_)
      have hb := serviceSpectralMultiplier_bounds hB_nn hb₂_int (c * ω)
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact hb.2
    have hmono_int := integral_mono (hint_H c₂) (hint_H c₁) hH_le
    gcongr
  have h_ii_to_iii :
      (∀ (Ω_F : Type) [MeasurableSpace Ω_F] (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
        (M : ℝ) (F : ℝ → Ω_F → ℝ),
        0 < M → IsStationaryProcess P_F F → IsMeanSquareContinuous P_F F →
        (∀ t ω, 0 ≤ F t ω) → (∀ t ω, F t ω ≤ M) → (0 < ∫ ω₁, F 0 ω₁ ∂P_F) →
        AntitoneOn (secondOrderCoeff P_F ν_B F) (Set.Ioi 0)) →
      ∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ) (f : Fin n → ℝ),
        1 ≤ n → Q.IsMarkovGenerator → (∀ i j, i ≠ j → 0 < Q i j) →
        IsProbDist π → π ᵥ* Q = 0 → Function.Injective f → (∀ x, 0 < f x) →
        AntitoneOn
          (secondOrderCoeff (ctmcPathMeasure Q π) ν_B (fun t ω ↦ f (ctmcProcess t ω)))
          (Set.Ioi 0) := by
    intro hii n Q π f hn hQ _ hπ_prob hπ_stat _ hf_pos
    have _ : NeZero n := ⟨by omega⟩
    have _ := isProbabilityMeasure_ctmcPathMeasure hQ hπ_prob hπ_stat
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty f
    have hM_pos : 0 < M := lt_of_lt_of_le (hf_pos 0)
      (Finset.le_sup' f (Finset.mem_univ (0 : Fin n)))
    have ha_pos : 0 < ∫ ω₁, f (ctmcProcess 0 ω₁) ∂(ctmcPathMeasure Q π) := by
      rw [integral_ctmcProcess hQ hπ_prob hπ_stat f 0]
      obtain ⟨x₀, hx₀⟩ := hπ_prob.exists_pos
      exact lt_of_lt_of_le (mul_pos hx₀ (hf_pos x₀))
        (Finset.single_le_sum (fun x _ ↦ mul_nonneg (hπ_prob.nonneg x) (hf_pos x).le)
          (Finset.mem_univ x₀))
    exact hii (ℚ → Fin n) (ctmcPathMeasure Q π) M (fun t ω ↦ f (ctmcProcess t ω))
      hM_pos
      (isStationaryProcess_ctmcProcess hQ hπ_prob hπ_stat f)
      (isMeanSquareContinuous_ctmcProcess hQ hπ_prob hπ_stat f)
      (fun t ω ↦ (hf_pos _).le)
      (fun t ω ↦ Finset.le_sup' f (Finset.mem_univ _))
      ha_pos
  have h_fail : ¬ AntitoneOn (serviceSpectralMultiplier ν_B) (Set.Ici 0) →
      ∃ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ) (f : Fin n → ℝ)
        (M c₁ c₂ ε₀ : ℝ),
        1 ≤ n ∧ Q.IsMarkovGenerator ∧ (∀ i j, i ≠ j → 0 < Q i j) ∧
        IsProbDist π ∧ π ᵥ* Q = 0 ∧ Function.Injective f ∧
        (∀ x, 0 < f x) ∧ (∀ x, f x ≤ M) ∧
        0 < M ∧ 0 < c₁ ∧ c₁ < c₂ ∧ 0 < ε₀ ∧
        secondOrderCoeff (ctmcPathMeasure Q π) ν_B (fun t ω ↦ f (ctmcProcess t ω)) c₁ <
          secondOrderCoeff (ctmcPathMeasure Q π) ν_B (fun t ω ↦ f (ctmcProcess t ω)) c₂ ∧
        ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
          ε * M * (∫ b, b ∂ν_B) < 1 ∧
          meanWorkload (ctmcPathMeasure Q π) ν_B (fun t ω ↦ f (ctmcProcess t ω)) M ε c₁ <
            meanWorkload (ctmcPathMeasure Q π) ν_B (fun t ω ↦ f (ctmcProcess t ω)) M ε c₂ := by
    intro hnot
    unfold AntitoneOn at hnot
    push Not at hnot
    obtain ⟨s₁, hs₁0, s₂, hs₂0, hs₁₂_le, hH_gt⟩ := hnot
    have hs₁₂ : s₁ < s₂ := lt_of_le_of_ne hs₁₂_le (by rintro rfl; exact lt_irrefl _ hH_gt)
    have hs₁_pos : 0 < s₁ := by
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hs₁0) with h0 | hpos
      · subst h0
        have hb := (serviceSpectralMultiplier_bounds hB_nn hb₂_int s₂).2
        rw [serviceSpectralMultiplier_zero] at hH_gt
        linarith
      · exact hpos
    have hs₂_pos : 0 < s₂ := lt_trans hs₁_pos hs₁₂
    let m_of (k : ℕ) : ℕ := k + 5
    let d_of (k : ℕ) : ℝ := cyclicDamping (m_of k) (1 / ((m_of k : ℕ) : ℝ))
    have hd_nonneg (k : ℕ) : 0 ≤ d_of k := by
      dsimp [d_of, m_of]
      rw [cyclicDamping_apply]
      have hm_ge : (5 : ℝ) ≤ ((k + 5 : ℕ) : ℝ) := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        push_cast; linarith
      have hx0 : 0 ≤ Real.pi / ((k + 5 : ℕ) : ℝ) := by positivity
      have hx1 : Real.pi / ((k + 5 : ℕ) : ℝ) ≤ Real.pi / 2 := by
        refine div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
      have htan := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hx0 hx1
      positivity
    have hd_tendsto : Tendsto d_of atTop (𝓝 0) := by
      have hupper (k : ℕ) : d_of k ≤ 8 / ((k + 5 : ℕ) : ℝ) :=
        (cyclicDamping_inv_lt (m := k + 5) (by omega)).le
      have htop_lim : Tendsto (fun k : ℕ ↦ 8 / ((k + 5 : ℕ) : ℝ)) atTop (𝓝 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
        simpa [Nat.cast_add] using h1.atTop_add (tendsto_const_nhds (x := (5 : ℝ)))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop_lim hd_nonneg hupper
    have hcoeff_m (k : ℕ) (c : ℝ) (hc : 0 < c) :
        secondOrderCoeff
          (ctmcPathMeasure (cyclicGenerator (m_of k) (1 / ((m_of k : ℕ) : ℝ)))
            (uniformZMod (m_of k)))
          ν_B (fun t ω ↦ cyclicObservable (m_of k) (ctmcProcess t ω)) c =
        2 * b₁ * b₂ + (b₁ / 2) *
          ∫ u in Set.Ioi (0 : ℝ),
            serviceResidualKernel ν_B u * Real.exp (-d_of k * c * u) * Real.cos (c * u) := by
      have hm3 : 3 ≤ m_of k := by dsimp [m_of]; omega
      have hη : 0 ≤ (1 / ((m_of k : ℕ) : ℝ)) := by positivity
      rw [secondOrderCoeff_def]; dsimp only
      have hcorr (u : ℝ) (hu : u ∈ Set.Ioi (0 : ℝ)) :
          (∫ ω₁, cyclicObservable (m_of k) (ctmcProcess 0 ω₁) *
            cyclicObservable (m_of k) (ctmcProcess (-c * u) ω₁)
            ∂(ctmcPathMeasure (cyclicGenerator (m_of k) (1 / ((m_of k : ℕ) : ℝ)))
              (uniformZMod (m_of k)))) =
          4 + (1 / 2 : ℝ) * Real.exp (-d_of k * c * u) * Real.cos (c * u) := by
        rw [integral_mul_cyclicObservable hm3 hη (-c * u)]
        have habs : |-c * u| = c * u := by
          have hneg : -c * u ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Set.mem_Ioi.mp hu).le
          rw [abs_of_nonpos hneg]; ring
        have hcos : Real.cos (-c * u) = Real.cos (c * u) := by
          have harg : -c * u = -(c * u) := by ring
          rw [harg, Real.cos_neg]
        rw [habs, hcos]
        have hd_eq : cyclicDamping (m_of k) (1 / ((m_of k : ℕ) : ℝ)) = d_of k := rfl
        rw [hd_eq]
        congr 1; congr 1; congr 1; congr 1
        ring
      have hcongr : Set.EqOn
          (fun u : ℝ ↦ serviceResidualKernel ν_B u *
            ∫ ω₁, cyclicObservable (m_of k) (ctmcProcess 0 ω₁) *
              cyclicObservable (m_of k) (ctmcProcess (-c * u) ω₁)
              ∂(ctmcPathMeasure (cyclicGenerator (m_of k) (1 / ((m_of k : ℕ) : ℝ)))
                (uniformZMod (m_of k))))
          (fun u : ℝ ↦ serviceResidualKernel ν_B u * 4 +
            (1 / 2 : ℝ) * (serviceResidualKernel ν_B u *
              Real.exp (-d_of k * c * u) * Real.cos (c * u)))
          (Set.Ioi 0) := by
        intro u hu
        dsimp only
        rw [hcorr u hu]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
      have hint1 :
          IntegrableOn (fun u : ℝ ↦ serviceResidualKernel ν_B u * 4) (Set.Ioi 0) volume :=
        hk_int.mul_const 4
      have hint2 : IntegrableOn
          (fun u : ℝ ↦ (1 / 2 : ℝ) *
            (serviceResidualKernel ν_B u * Real.exp (-d_of k * c * u) * Real.cos (c * u)))
          (Set.Ioi 0) volume := by
        refine (hk_int.const_mul (1 / 2 : ℝ)).mono'
          ((measurable_const.mul (((measurable_serviceResidualKernel ν_B).mul
            (Real.measurable_exp.comp (measurable_const.mul measurable_id))).mul
            (Real.measurable_cos.comp
              (measurable_const.mul measurable_id)))).aestronglyMeasurable)
          ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hexp_le : Real.exp (-d_of k * c * u) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hd_nonneg k)) hc.le)
            (Set.mem_Ioi.mp hu).le)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
          abs_of_nonneg (serviceResidualKernel_nonneg _ _), abs_of_pos (Real.exp_pos _)]
        have hstep1 :
            serviceResidualKernel ν_B u * Real.exp (-d_of k * c * u) * |Real.cos (c * u)| ≤
            serviceResidualKernel ν_B u * 1 := by
          calc serviceResidualKernel ν_B u * Real.exp (-d_of k * c * u) * |Real.cos (c * u)|
              ≤ serviceResidualKernel ν_B u * Real.exp (-d_of k * c * u) * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
                  (mul_nonneg (serviceResidualKernel_nonneg _ _) (Real.exp_nonneg _))
            _ ≤ serviceResidualKernel ν_B u * 1 * 1 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hexp_le (serviceResidualKernel_nonneg _ _))
                  zero_le_one
            _ = serviceResidualKernel ν_B u * 1 := by ring
        linarith
      rw [integral_add hint1 hint2, integral_mul_const, integral_const_mul,
        integral_serviceResidualKernel_eq hB_nn hb₂_int]
      dsimp [b₁, b₂]
      ring
    have hcoeff_tendsto (c : ℝ) (hc : 0 < c) :
        Tendsto (fun k : ℕ ↦
          secondOrderCoeff
            (ctmcPathMeasure (cyclicGenerator (m_of k) (1 / ((m_of k : ℕ) : ℝ)))
              (uniformZMod (m_of k)))
            ν_B (fun t ω ↦ cyclicObservable (m_of k) (ctmcProcess t ω)) c)
          atTop
          (𝓝 (2 * b₁ * b₂ + (b₁ / 2) * serviceSpectralMultiplier ν_B c)) := by
      simp_rw [hcoeff_m _ c hc]
      refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
      rw [serviceFilter_cosine_eq hB_nn hb₂_int c]
      refine tendsto_integral_of_dominated_convergence
        (serviceResidualKernel ν_B)
        (fun k ↦ (((measurable_serviceResidualKernel ν_B).mul
          (Real.measurable_exp.comp (measurable_const.mul measurable_id))).mul
          (Real.measurable_cos.comp
            (measurable_const.mul measurable_id))).aestronglyMeasurable)
        hk_int ?_ ?_
      · intro k
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hexp_le : Real.exp (-d_of k * c * u) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hd_nonneg k)) hc.le)
            (Set.mem_Ioi.mp hu).le)
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (serviceResidualKernel_nonneg _ _), abs_of_pos (Real.exp_pos _)]
        calc serviceResidualKernel ν_B u * Real.exp (-d_of k * c * u) * |Real.cos (c * u)|
            ≤ serviceResidualKernel ν_B u * Real.exp (-d_of k * c * u) * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
                (mul_nonneg (serviceResidualKernel_nonneg _ _) (Real.exp_nonneg _))
          _ ≤ serviceResidualKernel ν_B u * 1 * 1 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_le (serviceResidualKernel_nonneg _ _))
                zero_le_one
          _ = serviceResidualKernel ν_B u := by ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
        have hexp_lim : Tendsto (fun k : ℕ ↦ Real.exp (-d_of k * c * u)) atTop (𝓝 1) := by
          rw [← Real.exp_zero]
          refine Real.continuous_exp.continuousAt.tendsto.comp ?_
          have h1 : Tendsto (fun k : ℕ ↦ -d_of k * c * u) atTop (𝓝 (-0 * c * u)) :=
            ((hd_tendsto.neg.mul tendsto_const_nhds).mul tendsto_const_nhds)
          simpa using h1
        simpa using (tendsto_const_nhds.mul hexp_lim).mul tendsto_const_nhds
    have hdiff_tendsto :
        Tendsto (fun k : ℕ ↦
          secondOrderCoeff
            (ctmcPathMeasure (cyclicGenerator (m_of k) (1 / ((m_of k : ℕ) : ℝ)))
              (uniformZMod (m_of k)))
            ν_B (fun t ω ↦ cyclicObservable (m_of k) (ctmcProcess t ω)) s₂ -
          secondOrderCoeff
            (ctmcPathMeasure (cyclicGenerator (m_of k) (1 / ((m_of k : ℕ) : ℝ)))
              (uniformZMod (m_of k)))
            ν_B (fun t ω ↦ cyclicObservable (m_of k) (ctmcProcess t ω)) s₁)
          atTop
          (𝓝 ((b₁ / 2) *
            (serviceSpectralMultiplier ν_B s₂ - serviceSpectralMultiplier ν_B s₁))) := by
      have hlim_eq :
          (2 * b₁ * b₂ + (b₁ / 2) * serviceSpectralMultiplier ν_B s₂) -
            (2 * b₁ * b₂ + (b₁ / 2) * serviceSpectralMultiplier ν_B s₁) =
          (b₁ / 2) * (serviceSpectralMultiplier ν_B s₂ - serviceSpectralMultiplier ν_B s₁) := by
        ring
      rw [← hlim_eq]
      exact (hcoeff_tendsto s₂ hs₂_pos).sub (hcoeff_tendsto s₁ hs₁_pos)
    have hlim_pos :
        0 < (b₁ / 2) * (serviceSpectralMultiplier ν_B s₂ - serviceSpectralMultiplier ν_B s₁) :=
      mul_pos (half_pos hb₁_pos) (sub_pos.mpr hH_gt)
    obtain ⟨k, hk⟩ := ((tendsto_order.mp hdiff_tendsto).1 0 hlim_pos).exists
    let n : ℕ := m_of k
    have hm3 : 3 ≤ n := by dsimp [n, m_of]; omega
    let η : ℝ := 1 / (n : ℝ)
    have hη_pos : 0 < η := by dsimp [η, n, m_of]; positivity
    let Q : Matrix (Fin n) (Fin n) ℝ := cyclicGenerator n η
    let π : Fin n → ℝ := uniformZMod n
    let f : Fin n → ℝ := cyclicObservable n
    have hQ : Q.IsMarkovGenerator := isMarkovGenerator_cyclicGenerator hm3 hη_pos.le
    have hQ_pos : ∀ i j : Fin n, i ≠ j → 0 < Q i j :=
      fun _ _ hij ↦ pos_offDiag_cyclicGenerator hm3 hη_pos hij
    have hπ_prob : IsProbDist π := isProbDist_uniformZMod (m := n) (by omega)
    have hπ_stat : π ᵥ* Q = 0 := vecMul_cyclicGenerator_uniform hm3 η
    have _ := isProbabilityMeasure_ctmcPathMeasure hQ hπ_prob hπ_stat
    have hf_inj : Function.Injective f := injective_cyclicObservable hm3
    have hf_pos : ∀ x : Fin n, 0 < f x := fun x ↦ by
      linarith [(cyclicObservable_mem_Ioo hm3 x).1]
    have hf_le : ∀ x : Fin n, f x ≤ 3 := fun x ↦ (cyclicObservable_mem_Ioo hm3 x).2.le
    let Δ : ℝ :=
      secondOrderCoeff (ctmcPathMeasure Q π) ν_B (fun t ω ↦ f (ctmcProcess t ω)) s₂ -
      secondOrderCoeff (ctmcPathMeasure Q π) ν_B (fun t ω ↦ f (ctmcProcess t ω)) s₁
    have hΔ_pos : 0 < Δ := hk
    let ε₀ : ℝ := (2 * Δ) / (3 ^ 3 * b₁ ^ 2 * b₂ + 2 * Δ * 3 * b₁)
    have hb₂_pos : 0 < b₂ := by
      have hb₁_sq : b₁ ^ 2 ≤ b₂ := by
        have hvar := ProbabilityTheory.variance_nonneg id ν_B
        rw [ProbabilityTheory.variance_eq_sub
          (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable |>.mpr hb₂_int)] at hvar
        dsimp only [Pi.pow_apply, id_eq] at hvar
        dsimp [b₁, b₂]
        linarith
      nlinarith [sq_pos_of_pos hb₁_pos]
    have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
    refine ⟨n, Q, π, f, 3, s₁, s₂, ε₀, by omega, hQ, hQ_pos, hπ_prob, hπ_stat, hf_inj,
      hf_pos, hf_le, by norm_num, hs₁_pos, hs₁₂, hε₀_pos, sub_pos.mp hΔ_pos, ?_⟩
    intro ε hε_pos hε_lt
    have hstab : ε * 3 * b₁ < 1 := by
      have hε₀_le : ε₀ < 1 / (3 * b₁) := by
        dsimp [ε₀]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_pos_of_pos hb₁_pos, hb₂_pos]
      have hlt : ε < 1 / (3 * b₁) := lt_trans hε_lt hε₀_le
      rw [lt_div_iff₀ (by positivity)] at hlt
      linarith
    refine ⟨hstab, ?_⟩
    exact (signTest (ctmcPathMeasure Q π) ν_B hB_nn hb₂_int hb₁_pos hε_pos.le (by norm_num)
      hstab (isStationaryProcess_ctmcProcess hQ hπ_prob hπ_stat f)
      (fun t ω ↦ (hf_pos _).le) (fun t ω ↦ hf_le _) s₁ s₂).2 hΔ_pos hε_pos hε_lt
  have h_iii_to_i :
      (∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ) (f : Fin n → ℝ),
        1 ≤ n → Q.IsMarkovGenerator → (∀ i j, i ≠ j → 0 < Q i j) →
        IsProbDist π → π ᵥ* Q = 0 → Function.Injective f → (∀ x, 0 < f x) →
        AntitoneOn
          (secondOrderCoeff (ctmcPathMeasure Q π) ν_B (fun t ω ↦ f (ctmcProcess t ω)))
          (Set.Ioi 0)) →
      AntitoneOn (serviceSpectralMultiplier ν_B) (Set.Ici 0) := by
    intro hiii
    by_contra hnot
    obtain ⟨n, Q, π, f, _, c₁, c₂, _, hn, hQ, hQ_pos, hπ_prob, hπ_stat, hf_inj,
      hf_pos, _, _, hc₁, hc₁₂, _, hcoeff_lt, _⟩ := h_fail hnot
    have hanti := hiii n Q π f hn hQ hQ_pos hπ_prob hπ_stat hf_inj hf_pos
    exact not_le_of_gt hcoeff_lt (hanti hc₁ (lt_trans hc₁ hc₁₂) hc₁₂.le)
  refine ⟨⟨h_i_to_ii, fun hii ↦ h_iii_to_i (h_ii_to_iii hii)⟩,
    ⟨h_ii_to_iii, fun hiii ↦ h_i_to_ii (h_iii_to_i hiii)⟩, ?_⟩
  intro hnot
  obtain ⟨n, Q, π, f, M, c₁, c₂, ε₀, hn, hQ, hQ_pos, hπ_prob, hπ_stat, hf_inj,
    hf_pos, hf_le, hM, hc₁, hc₁₂, hε₀, _, hrev⟩ := h_fail hnot
  exact ⟨n, Q, π, f, M, c₁, c₂, ε₀, hn, hQ, hQ_pos, hπ_prob, hπ_stat, hf_inj,
    hf_pos, hf_le, hM, hc₁, hc₁₂, hε₀, hrev⟩

end ServiceCriterion

end Papers.arxiv_2609_25084
