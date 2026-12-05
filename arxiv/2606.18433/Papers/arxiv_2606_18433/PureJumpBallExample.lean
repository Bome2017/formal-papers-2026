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

public import Papers.arxiv_2606_18433.RefutedTheorem3_1

import PaperLib.Probability.Independence.BorelCantelli
import PaperLib.Probability.StochasticProcess.Optional.Cadlag
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Pure-Jump Ball Counterexample for Theorem 4.1(iii) (`arXiv:2606.18433`)

Constructs an explicit continuous-`A` (`A ≡ 0`) reflected jump SDE solution on the convex unit
ball `Metric.ball 0 1 ⊂ ℝ²` with `ζ = 0`, `μ(r, x', x) = (1/2) (e₁ - x)`, `σ = 0`,
`γ(r, x', x, e) = (1/2) (e₁ - x)`, `λ = δ_{e₀}`, and `X_s = (1 - 2^{-N_s}) e₁`, showing
that `𝔼[sup_{s ∈ [0, θ]} ‖X_s - ζ‖² | ℱ₀] ≥ (1/4) (1 - e^{-θ})`, which refutes the `O(θ²)`
bound of Theorem 4.1(iii) (`\label{prop estim X}`, `MF_SDEJ_280626.tex:308`).

## Main declarations

* `Papers.«arxiv-2606.18433».pureJumpBallX`: the bounded pure-jump solution path inside
  `Metric.ball 0 1`.
* `Papers.«arxiv-2606.18433».pureJumpBallX_mem_ball`: uniform containment in `Metric.ball 0 1`.
* `Papers.«arxiv-2606.18433».pureJumpBall_isContSolution`: verification of
  `IsContReflectedMFSDEJumpSolution` on `Metric.ball 0 1` with `A ≡ 0`.
* `Papers.«arxiv-2606.18433».pureJumpBall_not_theta_sq`: refutation of the `O(θ²)` conditional
  second-moment estimate of Theorem 4.1(iii).

## Source correspondence

* `MF_SDEJ_280626.tex`: Section 4, Theorem 4.1(iii)
  (`\label{prop estim X}`, lines 306–308).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2606_18433

section PureJumpBall

/-- Pathwise jump count on `(0, min 1 s]` on `CanonicalOmega 2 1`, clamped to `0` on the null
infinite-count event so that `s ↦ pureJumpCount s ω` is monotone everywhere. -/
private def pureJumpCount (s : ℝ≥0) (ω : CanonicalOmega 2 1) : ℕ :=
  if canonicalPoisson 2 1 ω (Set.Ioc 0 1 ×ˢ Set.univ) < ⊤ then
    ⌊(canonicalPoisson 2 1 ω (Set.Ioc 0 (min 1 s) ×ˢ Set.univ)).toNNReal⌋₊
  else 0

/-- Scalar radial coordinate `1 - 2^{-N_s}` in `[0, 1)` on `CanonicalOmega 2 1`. -/
private def pureJumpCoord (s : ℝ≥0) (ω : CanonicalOmega 2 1) : ℝ :=
  1 - (1 / 2 : ℝ) ^ pureJumpCount s ω

/-- Explicit pure-jump process `X_s = (1 - 2^{-N_s}) e₁` inside `Metric.ball 0 1`. -/
def pureJumpBallX (s : ℝ≥0) (ω : CanonicalOmega 2 1) : EuclideanSpace ℝ (Fin 2) :=
  pureJumpCoord s ω • unitVecE1

private lemma pureJumpCount_zero (ω : CanonicalOmega 2 1) : pureJumpCount 0 ω = 0 := by
  simp [pureJumpCount]

private lemma pureJumpCoord_zero (ω : CanonicalOmega 2 1) : pureJumpCoord 0 ω = 0 := by
  simp [pureJumpCoord, pureJumpCount_zero]

private lemma pureJumpCount_min_one (s : ℝ≥0) (ω : CanonicalOmega 2 1) :
    pureJumpCount (min 1 s) ω = pureJumpCount s ω := by
  rw [pureJumpCount, pureJumpCount, ← min_assoc, min_self]

private lemma pureJumpCoord_min_one (s : ℝ≥0) (ω : CanonicalOmega 2 1) :
    pureJumpCoord (min 1 s) ω = pureJumpCoord s ω := by
  simp [pureJumpCoord, pureJumpCount_min_one]

private lemma pureJumpCount_mono (ω : CanonicalOmega 2 1) :
    Monotone (fun s : ℝ≥0 ↦ pureJumpCount s ω) := by
  intro s₁ s₂ hs
  dsimp only [pureJumpCount]
  split_ifs with hfin
  · have hfin₂ : canonicalPoisson 2 1 ω (Set.Ioc 0 (min 1 s₂) ×ˢ Set.univ) < ⊤ :=
      lt_of_le_of_lt (measure_mono (Set.prod_mono
        (Set.Ioc_subset_Ioc_right (min_le_left _ _)) Subset.rfl)) hfin
    have hle : canonicalPoisson 2 1 ω (Set.Ioc 0 (min 1 s₁) ×ˢ Set.univ) ≤
        canonicalPoisson 2 1 ω (Set.Ioc 0 (min 1 s₂) ×ˢ Set.univ) :=
      measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right (min_le_min le_rfl hs)) Subset.rfl)
    exact Nat.floor_mono (ENNReal.toNNReal_mono hfin₂.ne hle)
  · exact le_rfl

private lemma pureJumpCoord_mono (ω : CanonicalOmega 2 1) :
    Monotone (fun s : ℝ≥0 ↦ pureJumpCoord s ω) := fun s₁ s₂ hs ↦ by
  dsimp only [pureJumpCoord]
  have hle : (1 / 2 : ℝ) ^ pureJumpCount s₂ ω ≤ (1 / 2 : ℝ) ^ pureJumpCount s₁ ω :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (pureJumpCount_mono ω hs)
  linarith

private lemma pureJumpCoord_nonneg (s : ℝ≥0) (ω : CanonicalOmega 2 1) :
    0 ≤ pureJumpCoord s ω := by
  dsimp [pureJumpCoord]
  have h1 : (1 / 2 : ℝ) ^ pureJumpCount s ω ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

private lemma pureJumpCoord_lt_one (s : ℝ≥0) (ω : CanonicalOmega 2 1) :
    pureJumpCoord s ω < 1 := by
  dsimp [pureJumpCoord]
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ pureJumpCount s ω := by positivity
  linarith

lemma pureJumpBallX_mem_ball (s : ℝ≥0) (ω : CanonicalOmega 2 1) :
    pureJumpBallX s ω ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_ball_zero_iff, pureJumpBallX, norm_smul,
    Real.norm_of_nonneg (pureJumpCoord_nonneg s ω), norm_unitVecE1, mul_one]
  exact pureJumpCoord_lt_one s ω

private lemma poissonMeasure_ge_two_le (r : ℝ≥0) :
    (poissonMeasure r).real {n : ℕ | 2 ≤ n} ≤ (r : ℝ) ^ 2 / 2 := by
  let f : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 2 - (n : ℝ)
  have hf_nn : 0 ≤ f := fun n ↦ by
    dsimp [f]
    rcases n with _ | k
    · norm_num
    · have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      nlinarith
  have hf_ge : ∀ n ∈ {n : ℕ | 2 ≤ n}, (2 : ℝ) ≤ f n := fun n hn ↦ by
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [f]; nlinarith
  have hint_sq : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (poissonMeasure r) := by
    simpa [Real.rpow_two] using integrable_natCast_rpow_poissonMeasure r (p := 2) (by norm_num)
  have hint_id : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
    simpa using integrable_natCast_rpow_poissonMeasure r (p := 1) (by norm_num)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hf_nn) (hint_sq.sub hint_id) 2
  have hmeas_le : (poissonMeasure r).real {n : ℕ | 2 ≤ n} ≤
      (poissonMeasure r).real {n : ℕ | (2 : ℝ) ≤ f n} :=
    measureReal_mono fun n hn ↦ hf_ge n hn
  have hlaw : HasLaw (Nat.cast : ℕ → ℝ) Po(ℝ, r) (poissonMeasure r) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hsq_eq : ∫ n : ℕ, (n : ℝ) ^ 2 ∂poissonMeasure r = (r : ℝ) ^ 2 + r := by
    rw [← integral_map hlaw.aemeasurable (continuous_pow 2).measurable.aestronglyMeasurable,
      hlaw.map_eq, integral_sq_map_cast_poissonMeasure r]
  have hint_val : ∫ n : ℕ, f n ∂poissonMeasure r = (r : ℝ) ^ 2 := by
    rw [integral_sub hint_sq hint_id, hsq_eq, integral_natCast_poissonMeasure r]; ring
  have h2 : 2 * (poissonMeasure r).real {n : ℕ | 2 ≤ n} ≤ (r : ℝ) ^ 2 := by
    calc 2 * (poissonMeasure r).real {n : ℕ | 2 ≤ n}
        ≤ 2 * (poissonMeasure r).real {n : ℕ | (2 : ℝ) ≤ f n} := by gcongr
      _ ≤ ∫ n : ℕ, f n ∂poissonMeasure r := hmarkov
      _ = (r : ℝ) ^ 2 := hint_val
  linarith

private lemma ae_natCast_eq_real_and_isCadlag_of_frame :
    let P := canonicalMeasure 2 1 diracLevyMeasure
    let N := canonicalPoisson 2 1
    ∀ᵐ ω ∂P,
      N ω (Set.Ioc 0 1 ×ˢ Set.univ) < ⊤ ∧
      IsCadlag (fun s ↦ (N ω (Set.Ioc 0 (min 1 s) ×ˢ Set.univ)).toReal) ∧
      ∀ s : ℝ≥0, (pureJumpCount s ω : ℝ) = (N ω (Set.Ioc 0 (min 1 s) ×ˢ Set.univ)).toReal := by
  let hF := isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide)
    one_pos diracLevyMeasure diracLevyMeasure_isLevyIntensity
  let P := canonicalMeasure 2 1 diracLevyMeasure
  let N := canonicalPoisson 2 1
  have hΛ_fin : ∀ r : ℝ≥0,
      (nnvolume.prod diracLevyMeasure) (Set.Ioc 0 r ×ˢ Set.univ) < ⊤ := fun r ↦ by
    rw [Measure.prod_prod, nnvolume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top diracLevyMeasure _)
  have hN1_fin : ∀ᵐ ω ∂P, N ω (Set.Ioc 0 1 ×ˢ Set.univ) < ⊤ :=
    hF.isPoissonRandomMeasure.ae_lt_top (measurableSet_Ioc.prod MeasurableSet.univ) (hΛ_fin 1)
  have hI_comp : IsCompensatedPoissonIntegral (canonicalFiltration 2 1 diracLevyMeasure) N
      diracLevyMeasure P (fun r _ _ ↦ if (0 : ℝ≥0) < r ∧ r ≤ 1 then (1 : ℝ) else 0)
      (finitePoissonIntegral N diracLevyMeasure (fun _ ↦ 1) 0 1) :=
    isCompensatedPoissonIntegral_const_finite hF.isPoissonRandomMeasure hF.measurable_N_Ioc
      hF.indep_restrict_Ioi (fun t _ hs hP ↦ hF.measurableSet_of_null t hs hP)
      (le_of_lt one_pos) 1
  have hN_cad : ∀ᵐ ω ∂P, IsCadlag (fun s ↦ (N ω (Set.Ioc 0 (min 1 s) ×ˢ Set.univ)).toReal) := by
    filter_upwards [(isCompensatedPoissonIntegral_iff.mp hI_comp).2.1] with ω hω
    have heq : (fun s : ℝ≥0 ↦ (N ω (Set.Ioc 0 (min 1 s) ×ˢ Set.univ)).toReal) =
        fun s ↦ finitePoissonIntegral N diracLevyMeasure (fun _ ↦ 1) 0 1 s ω +
          ((min (1 : ℝ≥0) s : ℝ≥0) : ℝ) := by
      ext s
      rw [finitePoissonIntegral_def, setIntegral_const, smul_eq_mul, mul_one, integral_const,
        smul_eq_mul, mul_one, Measure.real, Measure.real, diracLevyMeasure_univ_toReal,
        min_eq_left (by positivity : (0 : ℝ≥0) ≤ s), NNReal.coe_min, NNReal.coe_one,
        NNReal.coe_zero, min_eq_left (NNReal.coe_nonneg s), sub_zero, mul_one]
      ring
    have hcont : Continuous (fun s : ℝ≥0 ↦ ((min (1 : ℝ≥0) s : ℝ≥0) : ℝ)) :=
      NNReal.continuous_coe.comp (continuous_const.min continuous_id)
    rw [heq]
    exact hω.continuous_comp₂ hcont.isCadlag continuous_add
  have hq_nat : ∀ᵐ ω ∂P, ∀ q : ℚ,
      ∃ m : ℕ, N ω (Set.Ioc 0 (min 1 (q : ℝ).toNNReal) ×ˢ Set.univ) = (m : ℝ≥0∞) := by
    rw [ae_all_iff]
    intro q
    exact hF.isPoissonRandomMeasure.ae_exists_eq_natCast
      (measurableSet_Ioc.prod MeasurableSet.univ) (hΛ_fin (min 1 (q : ℝ).toNNReal))
  filter_upwards [hN1_fin, hN_cad, hq_nat] with ω hfin hcad hq
  refine ⟨hfin, hcad, fun s ↦ ?_⟩
  have hlim : ∃ m : ℕ, (N ω (Set.Ioc 0 (min 1 s) ×ˢ Set.univ)).toReal = (m : ℝ) := by
    have hrat : ∀ k : ℕ, ∃ q : ℚ, (s : ℝ) < (q : ℝ) ∧ (q : ℝ) < (s : ℝ) + 1 / ((k : ℝ) + 1) :=
      fun k ↦ exists_rat_btwn (lt_add_of_pos_right (s : ℝ) (by positivity))
    choose u hu1 hu2 using hrat
    have hu_mem : ∀ k, s < (u k : ℝ).toNNReal := fun k ↦
      NNReal.coe_lt_coe.mp
        (by rw [Real.coe_toNNReal _ (s.coe_nonneg.trans (hu1 k).le)]; exact hu1 k)
    have hu_tend : Tendsto (fun k ↦ (u k : ℝ).toNNReal) atTop (𝓝 s) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
      refine ⟨K, fun k hk ↦ ?_⟩
      rw [NNReal.dist_eq, Real.coe_toNNReal _ (s.coe_nonneg.trans (hu1 k).le),
        abs_of_nonneg (sub_nonneg.mpr (hu1 k).le)]
      have hk' : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
      linarith [hu2 k]
    have htend_Ioi : Tendsto (fun k ↦ (u k : ℝ).toNNReal) atTop (𝓝[>] s) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu_tend, Eventually.of_forall hu_mem⟩
    have htend_val : Tendsto
        (fun k ↦ (N ω (Set.Ioc 0 (min 1 (u k : ℝ).toNNReal) ×ˢ Set.univ)).toReal)
        atTop (𝓝 (N ω (Set.Ioc 0 (min 1 s) ×ˢ Set.univ)).toReal) :=
      (hcad.isRightContinuous s).tendsto.comp htend_Ioi
    choose m hm using fun k ↦ hq (u k)
    have hm_real : ∀ k,
        (N ω (Set.Ioc 0 (min 1 (u k : ℝ).toNNReal) ×ˢ Set.univ)).toReal = (m k : ℝ) :=
      fun k ↦ by rw [hm k, ENNReal.toReal_natCast]
    simp_rw [hm_real] at htend_val
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend_val (1 / 2) (by norm_num)
    refine ⟨m K, ?_⟩
    by_contra hne
    have hK_lt := hK K le_rfl
    rw [Real.dist_eq] at hK_lt
    have heq_m : ∀ k ≥ K, m k = m K := fun k hk ↦ by
      have hk_lt := hK k hk
      rw [Real.dist_eq] at hk_lt
      have hdist : |(m k : ℝ) - (m K : ℝ)| < 1 := by
        calc |(m k : ℝ) - (m K : ℝ)|
            ≤ |(m k : ℝ) - (N ω (Set.Ioc 0 (min 1 s) ×ˢ Set.univ)).toReal| +
                |(m K : ℝ) - (N ω (Set.Ioc 0 (min 1 s) ×ˢ Set.univ)).toReal| := by
              simpa [abs_sub_comm] using abs_sub_le (m k : ℝ)
                (N ω (Set.Ioc 0 (min 1 s) ×ˢ Set.univ)).toReal (m K : ℝ)
          _ < 1 / 2 + 1 / 2 := add_lt_add hk_lt hK_lt
          _ = 1 := by norm_num
      have hzi : |(m k : ℤ) - (m K : ℤ)| < 1 := by exact_mod_cast hdist
      have hzd : (m k : ℤ) - (m K : ℤ) = 0 := Int.abs_lt_one_iff.mp hzi
      omega
    have hev : ∀ᶠ k in atTop, (m K : ℝ) = (m k : ℝ) :=
      eventually_atTop.mpr ⟨K, fun k hk ↦ by rw [heq_m k hk]⟩
    exact absurd (tendsto_nhds_unique htend_val (tendsto_const_nhds.congr' hev)) hne
  rcases hlim with ⟨m, hm⟩
  have hfin_s : N ω (Set.Ioc 0 (min 1 s) ×ˢ Set.univ) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (Set.prod_mono
      (Set.Ioc_subset_Ioc_right (min_le_left _ _)) Subset.rfl)) hfin).ne
  have hnn_m : (N ω (Set.Ioc 0 (min 1 s) ×ˢ Set.univ)).toNNReal = (m : ℝ≥0) := by
    rw [← ENNReal.coe_inj, ENNReal.coe_toNNReal hfin_s, ← ENNReal.ofReal_toReal hfin_s, hm]
    simp
  dsimp only [pureJumpCount, N] at hfin hnn_m hm ⊢
  simp only [hfin, ↓reduceIte, hnn_m, Nat.floor_natCast, hm]

private lemma tendsto_leftLim_ofLp_zero {X : ℝ≥0 → EuclideanSpace ℝ (Fin 2)}
    (hX : IsCadlag X) (r : ℝ≥0) :
    (Function.leftLim X r).ofLp 0 = Function.leftLim (fun s ↦ (X s).ofLp 0) r := by
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ r) with rfl | hr
  · rw [leftLim_eq_of_isBot isBot_bot, leftLim_eq_of_isBot isBot_bot]
  · have hlim := hX.tendsto_nhdsLT_leftLim r
    have hproj : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) :=
      PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0
    have hcomp : Tendsto (fun s ↦ (X s).ofLp 0) (𝓝[<] r) (𝓝 ((Function.leftLim X r).ofLp 0)) :=
      (hproj.tendsto _).comp hlim
    have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hr⟩
    exact (leftLim_eq_of_tendsto hcomp).symm

private lemma measurable_pureJumpCount (s : ℝ≥0) :
    Measurable (pureJumpCount s) := by
  let hF := isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide)
    one_pos diracLevyMeasure diracLevyMeasure_isLevyIntensity
  have hm1 : Measurable (fun ω ↦ canonicalPoisson 2 1 ω (Set.Ioc 0 1 ×ˢ Set.univ)) :=
    (hF.measurable_N_Ioc 1 Set.univ MeasurableSet.univ).mono
      ((canonicalFiltration 2 1 diracLevyMeasure).le 1) le_rfl
  have hm2 : Measurable (fun ω ↦ canonicalPoisson 2 1 ω (Set.Ioc 0 (min 1 s) ×ˢ Set.univ)) :=
    (hF.measurable_N_Ioc (min 1 s) Set.univ MeasurableSet.univ).mono
      ((canonicalFiltration 2 1 diracLevyMeasure).le (min 1 s)) le_rfl
  exact Measurable.ite (measurableSet_lt hm1 measurable_const)
    (Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp hm2)) measurable_const

private lemma stronglyMeasurable_filtration_pureJumpCount (s : ℝ≥0) :
    StronglyMeasurable[canonicalFiltration 2 1 diracLevyMeasure s] (pureJumpCount s) := by
  let hF := isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide)
    one_pos diracLevyMeasure diracLevyMeasure_isLevyIntensity
  let P := canonicalMeasure 2 1 diracLevyMeasure
  let ℱ := canonicalFiltration 2 1 diracLevyMeasure
  have hm1 : Measurable (fun ω ↦ canonicalPoisson 2 1 ω (Set.Ioc 0 1 ×ˢ Set.univ)) :=
    (hF.measurable_N_Ioc 1 Set.univ MeasurableSet.univ).mono (ℱ.le 1) le_rfl
  have hfin_null : P {ω | ¬ canonicalPoisson 2 1 ω (Set.Ioc 0 1 ×ˢ Set.univ) < ⊤} = 0 := by
    rw [← ae_iff]
    exact hF.isPoissonRandomMeasure.ae_lt_top (measurableSet_Ioc.prod MeasurableSet.univ) (by
      rw [Measure.prod_prod, nnvolume_Ioc, tsub_zero, ENNReal.coe_one, one_mul]
      exact measure_lt_top diracLevyMeasure _)
  have hfin_filt : MeasurableSet[ℱ s]
      {ω | canonicalPoisson 2 1 ω (Set.Ioc 0 1 ×ˢ Set.univ) < ⊤} := by
    rw [← MeasurableSet.compl_iff]
    exact hF.measurableSet_of_null s (measurableSet_lt hm1 measurable_const).compl hfin_null
  have hm2 : Measurable[ℱ s]
      (fun ω ↦ canonicalPoisson 2 1 ω (Set.Ioc 0 (min 1 s) ×ˢ Set.univ)) :=
    (hF.measurable_N_Ioc (min 1 s) Set.univ MeasurableSet.univ).mono
      (ℱ.mono (min_le_right 1 s)) le_rfl
  exact (Measurable.ite hfin_filt
    (Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp hm2))
    measurable_const).stronglyMeasurable

private lemma pureJump_dyadic_pts_partition {u : ℝ≥0} (hu : 0 < u) (m : ℕ) :
    let pts : ℕ → ℝ≥0 := fun j ↦ ((j : ℝ≥0) / (2 : ℝ≥0) ^ m) * u
    pts 0 = 0 ∧ pts (2 ^ m) = u ∧
    (∀ j, pts j ≤ pts (j + 1)) ∧
    ∀ r : ℝ≥0, r ∈ Set.Ioc 0 u →
      ∃! j : ℕ, j < 2 ^ m ∧ r ∈ Set.Ioc (pts j) (pts (j + 1)) := by
  intro pts
  refine ⟨by simp [pts], by simp [pts], fun j ↦ ?_, fun r hr ↦ ?_⟩
  · dsimp only [pts]; gcongr; exact Nat.le_succ j
  · have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hupos : (0 : ℝ) < (u : ℝ) := hu
    let x : ℝ := (r : ℝ) * (2 : ℝ) ^ m / (u : ℝ)
    have hx_pos : 0 < x := by dsimp [x]; exact div_pos (mul_pos hr.1 h2pos) hupos
    have hx_le : x ≤ (2 : ℝ) ^ m := by
      dsimp [x]; rw [div_le_iff₀ hupos]
      calc (r : ℝ) * (2 : ℝ) ^ m ≤ (u : ℝ) * (2 : ℝ) ^ m := by gcongr; exact hr.2
        _ = (2 : ℝ) ^ m * (u : ℝ) := by ring
    let j : ℕ := Nat.ceil x - 1
    have hj_add : j + 1 = Nat.ceil x := Nat.sub_add_cancel (Nat.ceil_pos.mpr hx_pos)
    have hj_lt : j < 2 ^ m := by
      have hceil_le : Nat.ceil x ≤ 2 ^ m := Nat.ceil_le.mpr (by exact_mod_cast hx_le)
      omega
    have hj_lo : (j : ℝ) < x := by
      by_contra hle; exact absurd (Nat.ceil_le.mpr (le_of_not_gt hle)) (by omega)
    have hj_hi : x ≤ (j + 1 : ℕ) := by rw [hj_add]; exact Nat.le_ceil x
    have hr_mem : r ∈ Set.Ioc (pts j) (pts (j + 1)) := by
      rw [Set.mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe]
      dsimp only [pts]; push_cast
      constructor
      · rw [div_mul_eq_mul_div, div_lt_iff₀ h2pos]
        have := (lt_div_iff₀ hupos).mp hj_lo
        linarith
      · rw [div_mul_eq_mul_div, le_div_iff₀ h2pos]
        have := (div_le_iff₀ hupos).mp hj_hi
        push_cast at this; linarith
    refine ⟨j, ⟨hj_lt, hr_mem⟩, fun j' ⟨_, hj'_mem⟩ ↦ ?_⟩
    rw [Set.mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe] at hj'_mem
    dsimp only [pts] at hj'_mem; push_cast at hj'_mem
    have h1 : (j' : ℝ) / (2 : ℝ) ^ m * (u : ℝ) < (r : ℝ) := hj'_mem.1
    have h2 : (r : ℝ) ≤ ((j' : ℝ) + 1) / (2 : ℝ) ^ m * (u : ℝ) := hj'_mem.2
    rw [div_mul_eq_mul_div, div_lt_iff₀ h2pos] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ h2pos] at h2
    have hceil_eq : Nat.ceil x = j' + 1 := Nat.ceil_eq_iff (Nat.succ_ne_zero j') |>.mpr
      ⟨by dsimp [x]; rw [lt_div_iff₀ hupos]; linarith,
       by dsimp [x]; rw [div_le_iff₀ hupos]; push_cast; linarith⟩
    omega

private lemma pureJump_step_eval_unique {u : ℝ≥0} (hu : 0 < u) (m : ℕ) (g : ℝ≥0 → ℝ)
    {r : ℝ≥0} (hr : r ∈ Set.Ioc 0 u) :
    let pts : ℕ → ℝ≥0 := fun j ↦ ((j : ℝ≥0) / (2 : ℝ≥0) ^ m) * u
    ∃ j₀ : ℕ, j₀ < 2 ^ m ∧ r ∈ Set.Ioc (pts j₀) (pts (j₀ + 1)) ∧
      (∑ j ∈ Finset.range (2 ^ m),
        (Set.Ioc (pts j) (pts (j + 1))).indicator (fun _ ↦ g (pts j)) r) = g (pts j₀) := by
  intro pts
  rcases (pureJump_dyadic_pts_partition hu m).2.2.2 r hr with ⟨j₀, ⟨hj₀_lt, hj₀_mem⟩, hj₀_uniq⟩
  refine ⟨j₀, hj₀_lt, hj₀_mem, ?_⟩
  rw [Finset.sum_eq_single j₀ (fun j hj hne ↦ by
    have hnot : r ∉ Set.Ioc (pts j) (pts (j + 1)) := fun hmem ↦
      hne (hj₀_uniq j ⟨Finset.mem_range.mp hj, hmem⟩)
    exact Set.indicator_of_notMem hnot _) (fun hnot ↦ absurd (Finset.mem_range.mpr hj₀_lt) hnot)]
  exact Set.indicator_of_mem hj₀_mem _

private lemma integrable_step_sum_eq {u : ℝ≥0} (hu : 0 < u) (m : ℕ) (g : ℝ≥0 → ℝ) :
    let pts : ℕ → ℝ≥0 := fun j ↦ ((j : ℝ≥0) / (2 : ℝ≥0) ^ m) * u
    ∑ j ∈ Finset.range (2 ^ m), g (pts j) * ((pts (j + 1) : ℝ) - (pts j : ℝ)) =
      ∫ r in Set.Ioc (0 : ℝ) (u : ℝ),
        ∑ j ∈ Finset.range (2 ^ m),
          (Set.Ioc (pts j : ℝ) (pts (j + 1) : ℝ)).indicator (fun _ ↦ g (pts j)) r := by
  intro pts
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))) := ⟨by simp⟩
  have hmeas_sum : ∀ j ∈ Finset.range (2 ^ m),
      IntegrableOn (fun r ↦ (Set.Ioc (pts j : ℝ) (pts (j + 1) : ℝ)).indicator
        (fun _ ↦ g (pts j)) r) (Set.Ioc (0 : ℝ) (u : ℝ)) volume := fun j _ ↦
    ((integrableOn_const (C := g (pts j)) (hs := by simp)).integrable_indicator
      measurableSet_Ioc).integrableOn
  rw [integral_finsetSum _ hmeas_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < 2 ^ m := Finset.mem_range.mp hj
  have hpts_mono := (pureJump_dyadic_pts_partition hu m).2.2.1
  have hsub : Set.Ioc (pts j : ℝ) (pts (j + 1) : ℝ) ⊆ Set.Ioc (0 : ℝ) (u : ℝ) := by
    refine Set.Ioc_subset_Ioc (NNReal.coe_nonneg _) ?_
    have hpts_end : pts (j + 1) ≤ u := by
      rw [← (pureJump_dyadic_pts_partition hu m).2.1]
      dsimp only [pts]; gcongr; exact hj_lt
    exact NNReal.coe_le_coe.mpr hpts_end
  rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub,
    setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hpts_mono j))), mul_comm]

private lemma ae_isCadlag_pureJumpBall :
    ∀ᵐ ω ∂(canonicalMeasure 2 1 diracLevyMeasure),
      IsCadlag (fun s ↦ pureJumpCoord s ω) ∧ IsCadlag (fun s ↦ pureJumpBallX s ω) := by
  filter_upwards [ae_natCast_eq_real_and_isCadlag_of_frame] with ω ⟨_, hcadN, hnat⟩
  have heq_count : (fun s : ℝ≥0 ↦ (pureJumpCount s ω : ℝ)) =
      fun s ↦ (canonicalPoisson 2 1 ω (Set.Ioc 0 (min 1 s) ×ˢ Set.univ)).toReal :=
    funext hnat
  have hcad_count : IsCadlag (fun s : ℝ≥0 ↦ (pureJumpCount s ω : ℝ)) := heq_count ▸ hcadN
  have hcont_pow : Continuous (fun x : ℝ ↦ (1 : ℝ) - (1 / 2 : ℝ) ^ x) :=
    continuous_const.sub (continuous_const.rpow continuous_id (fun _ ↦ Or.inl (by norm_num)))
  have heq_coord : (fun s : ℝ≥0 ↦ pureJumpCoord s ω) =
      fun s ↦ (1 : ℝ) - (1 / 2 : ℝ) ^ (pureJumpCount s ω : ℝ) := by
    ext s; simp [pureJumpCoord, Real.rpow_natCast]
  have hcad_coord : IsCadlag (fun s ↦ pureJumpCoord s ω) :=
    heq_coord ▸ hcad_count.continuous_comp hcont_pow
  exact ⟨hcad_coord, hcad_coord.continuous_comp (continuous_id.smul continuous_const)⟩

private lemma list_sum_map_range (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      ih, Finset.sum_range_succ]

private lemma pureJump_N_add (ω : CanonicalOmega 2 1) {a b : ℝ≥0} (hab : a ≤ b) (hb1 : b ≤ 1)
    (hfin : canonicalPoisson 2 1 ω (Set.Ioc 0 1 ×ˢ Set.univ) < ⊤) :
    canonicalPoisson 2 1 ω (Set.Ioc 0 b ×ˢ Set.univ) =
      canonicalPoisson 2 1 ω (Set.Ioc 0 a ×ˢ Set.univ) +
        canonicalPoisson 2 1 ω (Set.Ioc a b ×ˢ Set.univ) ∧
    (canonicalPoisson 2 1 ω (Set.Ioc a b ×ˢ Set.univ)).toReal =
      (canonicalPoisson 2 1 ω (Set.Ioc 0 b ×ˢ Set.univ)).toReal -
        (canonicalPoisson 2 1 ω (Set.Ioc 0 a ×ˢ Set.univ)).toReal := by
  have hfin_b : canonicalPoisson 2 1 ω (Set.Ioc 0 b ×ˢ Set.univ) < ⊤ :=
    lt_of_le_of_lt (measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right hb1) Subset.rfl)) hfin
  have hfin_a : canonicalPoisson 2 1 ω (Set.Ioc 0 a ×ˢ Set.univ) < ⊤ :=
    lt_of_le_of_lt (measure_mono (Set.prod_mono
      (Set.Ioc_subset_Ioc_right (hab.trans hb1)) Subset.rfl)) hfin
  have hunion : Set.Ioc 0 b ×ˢ (Set.univ : Set (NonZeroEuclidean 1)) =
      (Set.Ioc 0 a ×ˢ Set.univ) ∪ (Set.Ioc a b ×ˢ Set.univ) := by
    rw [← Set.union_prod, Set.Ioc_union_Ioc_eq_Ioc (by positivity : (0 : ℝ≥0) ≤ a) hab]
  have hdisj : Disjoint (Set.Ioc 0 a ×ˢ (Set.univ : Set (NonZeroEuclidean 1)))
      (Set.Ioc a b ×ˢ Set.univ) :=
    Set.disjoint_left.mpr fun ⟨r, _⟩ h1 h2 ↦ absurd (h1.1.2.trans_lt h2.1.1) (lt_irrefl r)
  have hadd : canonicalPoisson 2 1 ω (Set.Ioc 0 b ×ˢ Set.univ) =
      canonicalPoisson 2 1 ω (Set.Ioc 0 a ×ˢ Set.univ) +
        canonicalPoisson 2 1 ω (Set.Ioc a b ×ˢ Set.univ) := by
    rw [hunion, measure_union hdisj (measurableSet_Ioc.prod MeasurableSet.univ)]
  have hfin_d : canonicalPoisson 2 1 ω (Set.Ioc a b ×ˢ Set.univ) < ⊤ :=
    lt_of_le_of_lt (by rw [hadd]; exact le_add_self) hfin_b
  have hadd_r := congr_arg ENNReal.toReal hadd
  rw [ENNReal.toReal_add hfin_a.ne hfin_d.ne] at hadd_r
  exact ⟨hadd, by linarith⟩

private lemma pureJump_delta_sum_le_univ (ω : CanonicalOmega 2 1) {u : ℝ≥0} (hu : 0 < u)
    (hu1 : u ≤ 1) (hfin : canonicalPoisson 2 1 ω (Set.Ioc 0 1 ×ˢ Set.univ) < ⊤) (m : ℕ) :
    let pts : ℕ → ℝ≥0 := fun j ↦ ((j : ℝ≥0) / (2 : ℝ≥0) ^ m) * u
    ∑ j ∈ Finset.range (2 ^ m),
      (canonicalPoisson 2 1 ω (Set.Ioc (pts j) (pts (j + 1)) ×ˢ Set.univ)).toReal =
      (canonicalPoisson 2 1 ω (Set.Ioc 0 u ×ˢ Set.univ)).toReal := by
  intro pts
  have hpts_mono := (pureJump_dyadic_pts_partition hu m).2.2.1
  have hpts_0 : pts 0 = 0 := by simp [pts]
  have hpts_u : pts (2 ^ m) = u := by simp [pts]
  have hsub_eq : ∀ j ∈ Finset.range (2 ^ m),
      (canonicalPoisson 2 1 ω (Set.Ioc (pts j) (pts (j + 1)) ×ˢ Set.univ)).toReal =
        (canonicalPoisson 2 1 ω (Set.Ioc 0 (pts (j + 1)) ×ˢ Set.univ)).toReal -
          (canonicalPoisson 2 1 ω (Set.Ioc 0 (pts j) ×ˢ Set.univ)).toReal := fun j hj ↦ by
    have hj_le : j + 1 ≤ 2 ^ m := Finset.mem_range.mp hj
    have hb_le : pts (j + 1) ≤ u := by
      rw [← hpts_u]; dsimp only [pts]; gcongr
    exact (pureJump_N_add ω (hpts_mono j) (hb_le.trans hu1) hfin).2
  rw [Finset.sum_congr rfl hsub_eq,
    Finset.sum_range_sub (fun j ↦ (canonicalPoisson 2 1 ω (Set.Ioc 0 (pts j) ×ˢ Set.univ)).toReal),
    hpts_0, hpts_u]
  simp

private lemma integral_g_Ioc_le (ω : CanonicalOmega 2 1) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    let g : ℝ≥0 → CanonicalOmega 2 1 → ℝ := fun r ω ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ pureJumpCount r ω
    IntegrableOn (fun r : ℝ ↦ g r.toNNReal ω) (Set.Ioc 0 y) volume ∧
    |∫ r in Set.Ioc x y, g r.toNNReal ω| ≤ (1 / 2 : ℝ) * (y - x) := by
  intro g
  have hg_bound : ∀ r, 0 ≤ g r ω ∧ g r ω ≤ 1 / 2 := fun r ↦ by
    have h1 : (1 / 2 : ℝ) ^ pureJumpCount r ω ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨by dsimp [g]; positivity, by dsimp [g]; linarith⟩
  have hg_antitone : Antitone (fun r : ℝ ↦ g r.toNNReal ω) := fun r₁ r₂ hr ↦ by
    dsimp [g]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (pureJumpCount_mono ω (Real.toNNReal_le_toNNReal hr))) (by norm_num)
  have hint_0y : IntegrableOn (fun r : ℝ ↦ g r.toNNReal ω) (Set.Ioc 0 y) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 y)) := ⟨by simp⟩
    exact Integrable.of_bound hg_antitone.measurable.aestronglyMeasurable (1 / 2)
      (ae_of_all _ fun r ↦ by rw [Real.norm_of_nonneg (hg_bound _).1]; exact (hg_bound _).2)
  have hint_xy : IntegrableOn (fun r : ℝ ↦ g r.toNNReal ω) (Set.Ioc x y) volume :=
    hint_0y.mono_set (Set.Ioc_subset_Ioc_left hx)
  refine ⟨hint_0y, ?_⟩
  calc |∫ r in Set.Ioc x y, g r.toNNReal ω|
      ≤ ∫ r in Set.Ioc x y, ‖g r.toNNReal ω‖ := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun r : ℝ ↦ g r.toNNReal ω)
    _ ≤ ∫ _ in Set.Ioc x y, (1 / 2 : ℝ) := by
        refine setIntegral_mono_on hint_xy.norm (integrableOn_const (by simp))
          measurableSet_Ioc fun r _ ↦ ?_
        rw [Real.norm_of_nonneg (hg_bound _).1]; exact (hg_bound _).2
    _ = (1 / 2 : ℝ) * (y - x) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hxy), mul_comm]

private lemma tendsto_eLpNorm_two_of_ae_bound {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {f : ℕ → α → ℝ} {target dom : α → ℝ}
    (hf : ∀ m, MemLp (f m) 2 μ) (htarget : MemLp target 2 μ) (hdom : Integrable dom μ)
    (hbound : ∀ m, ∀ᵐ x ∂μ, ‖(f m x - target x) ^ 2‖ ≤ dom x)
    (hpt : ∀ᵐ x ∂μ, Tendsto (fun m ↦ f m x) atTop (𝓝 (target x))) :
    Tendsto (fun m ↦ eLpNorm (fun x ↦ f m x - target x) 2 μ) atTop (𝓝 0) := by
  have htend_sq : Tendsto (fun m ↦ ∫ x, (f m x - target x) ^ 2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence dom
      (fun m ↦ ((hf m).sub htarget).aestronglyMeasurable.pow 2) hdom hbound
      (hpt.mono fun _ hx ↦ by simpa using (hx.sub tendsto_const_nhds).pow 2)
    simpa only [Pi.sub_apply, Pi.pow_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, integral_zero] using h
  have hnorm_eq : ∀ m, eLpNorm (fun x ↦ f m x - target x) 2 μ =
      ENNReal.ofReal (Real.sqrt (∫ x, (f m x - target x) ^ 2 ∂μ)) := fun m ↦ by
    have heq_sq := ((hf m).sub htarget).eLpNorm_eq_integral_rpow_norm two_ne_zero (by norm_num)
    change eLpNorm (f m - target) 2 μ = _
    rw [heq_sq, Real.sqrt_eq_rpow]
    norm_num
  simp_rw [hnorm_eq]
  exact (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).tendsto 0 |>.comp htend_sq |>.congr
    (fun _ ↦ rfl) |>.mono_right (by simp)

private lemma isCompensated_pureJump :
    let P := canonicalMeasure 2 1 diracLevyMeasure
    let N := canonicalPoisson 2 1
    let ℱ := canonicalFiltration 2 1 diracLevyMeasure
    let I₀ : ℝ≥0 → CanonicalOmega 2 1 → ℝ := fun s ω ↦
      pureJumpCoord s ω -
        ∫ r in Set.Ioc (0 : ℝ) ((min (1 : ℝ≥0) s : ℝ≥0) : ℝ),
          (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ pureJumpCount r.toNNReal ω
    IsCompensatedPoissonIntegral ℱ N diracLevyMeasure P
      (fun r _ ω ↦ if (0 : ℝ≥0) < r ∧ r ≤ 1 then
        (1 / 2 : ℝ) * (1 - Function.leftLim (fun u ↦ pureJumpCoord u ω) r) else 0) I₀ := by
  let g : ℝ≥0 → CanonicalOmega 2 1 → ℝ := fun r ω ↦
    (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ pureJumpCount r ω
  let I₀ : ℝ≥0 → CanonicalOmega 2 1 → ℝ := fun s ω ↦
    pureJumpCoord s ω -
      ∫ r in Set.Ioc (0 : ℝ) ((min (1 : ℝ≥0) s : ℝ≥0) : ℝ), g r.toNNReal ω
  let ℱ := canonicalFiltration 2 1 diracLevyMeasure
  let P := canonicalMeasure 2 1 diracLevyMeasure
  let N := canonicalPoisson 2 1
  let hF := isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide)
    one_pos diracLevyMeasure diracLevyMeasure_isLevyIntensity
  have hg_bound : ∀ r ω, 0 ≤ g r ω ∧ g r ω ≤ 1 / 2 := fun r ω ↦ by
    have h1 : (1 / 2 : ℝ) ^ pureJumpCount r ω ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨by dsimp [g]; positivity, by dsimp [g]; linarith⟩
  have hg_antitone : ∀ ω, Antitone (fun r : ℝ ↦ g r.toNNReal ω) := fun ω r₁ r₂ hr ↦ by
    dsimp [g]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (pureJumpCount_mono ω (Real.toNNReal_le_toNNReal hr))) (by norm_num)
  have hriemann_pt : ∀ (u : ℝ≥0) (hu : 0 < u) (ω : CanonicalOmega 2 1),
      let pts : ℕ → ℕ → ℝ≥0 := fun m j ↦ ((j : ℝ≥0) / (2 : ℝ≥0) ^ m) * u
      Tendsto (fun m ↦ ∑ j ∈ Finset.range (2 ^ m),
        g (pts m j) ω * ((pts m (j + 1) : ℝ) - (pts m j : ℝ))) atTop
        (𝓝 (∫ r in Set.Ioc (0 : ℝ) (u : ℝ), g r.toNNReal ω)) := by
    intro u hu ω pts
    let step : ℕ → ℝ → ℝ := fun m r ↦
      ∑ j ∈ Finset.range (2 ^ m),
        (Set.Ioc (pts m j : ℝ) (pts m (j + 1) : ℝ)).indicator (fun _ ↦ g (pts m j) ω) r
    have hF_eq : ∀ m, ∑ j ∈ Finset.range (2 ^ m),
        g (pts m j) ω * ((pts m (j + 1) : ℝ) - (pts m j : ℝ)) =
        ∫ r in Set.Ioc (0 : ℝ) (u : ℝ), step m r := fun m ↦
      integrable_step_sum_eq hu m (fun r ↦ g r ω)
    simp_rw [hF_eq]
    have hIoc_null : (volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ)))
        {r : ℝ | ¬ ContinuousAt (fun x : ℝ ↦ g x.toNNReal ω) r} = 0 :=
      le_antisymm ((Measure.restrict_le_self _).trans_eq
        (((hg_antitone ω).countable_not_continuousAt).measure_zero (μ := volume)))
        zero_le
    have hcont_ae : ∀ᵐ r ∂(volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))),
        ContinuousAt (fun x : ℝ ↦ g x.toNNReal ω) r := ae_iff.mpr hIoc_null
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))) := ⟨by simp⟩
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ (Finset.measurable_sum _ fun j _ ↦
        measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable)
      (integrable_const _) (fun m ↦ ae_of_all _ fun r ↦ ?_) ?_
    · by_cases hr : r ∈ Set.Ioc (0 : ℝ) (u : ℝ)
      · have hr_nn : r.toNNReal ∈ Set.Ioc 0 u := by
          rw [Set.mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal r hr.1.le]
          exact hr
        rcases pureJump_step_eval_unique hu m (fun x ↦ g x ω) hr_nn with
          ⟨j₀, _, _, hstep_nn⟩
        have hstep_r : step m r = g (pts m j₀) ω := by
          dsimp only [step]
          have hcongr : ∀ j,
              (Set.Ioc (pts m j : ℝ) (pts m (j + 1) : ℝ)).indicator (fun _ ↦ g (pts m j) ω) r =
              (Set.Ioc (pts m j) (pts m (j + 1))).indicator
                (fun _ ↦ g (pts m j) ω) r.toNNReal := fun j ↦ by
            by_cases hmem : r ∈ Set.Ioc (pts m j : ℝ) (pts m (j + 1) : ℝ)
            · have hmem' : r.toNNReal ∈ Set.Ioc (pts m j) (pts m (j + 1)) := by
                rw [Set.mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe,
                  Real.coe_toNNReal r hr.1.le]
                exact hmem
              simp [hmem, hmem']
            · have hmem' : r.toNNReal ∉ Set.Ioc (pts m j) (pts m (j + 1)) := fun hm ↦ hmem <| by
                rw [← Real.coe_toNNReal r hr.1.le]; exact hm
              simp [hmem, hmem']
          simp_rw [hcongr]
          exact hstep_nn
        rw [hstep_r, Real.norm_of_nonneg (hg_bound _ _).1]
        exact (hg_bound _ _).2.trans (by norm_num)
      · have hstep0 : step m r = 0 := Finset.sum_eq_zero fun j hj ↦ by
          have hsub : Set.Ioc (pts m j : ℝ) (pts m (j + 1) : ℝ) ⊆ Set.Ioc (0 : ℝ) (u : ℝ) := by
            refine Set.Ioc_subset_Ioc (NNReal.coe_nonneg _) ?_
            rw [← (pureJump_dyadic_pts_partition hu m).2.1]
            exact NNReal.coe_le_coe.mpr (by dsimp [pts]; gcongr; exact Finset.mem_range.mp hj)
          exact Set.indicator_of_notMem (fun hmem ↦ hr (hsub hmem)) _
        simp [hstep0]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc, hcont_ae] with r hr hcont
      have hpick : ∀ m, ∃ j : ℕ, j < 2 ^ m ∧
          r ∈ Set.Ioc (pts m j : ℝ) (pts m (j + 1) : ℝ) ∧ step m r = g (pts m j) ω := by
        intro m
        have hr_nn : r.toNNReal ∈ Set.Ioc 0 u := by
          rw [Set.mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal r hr.1.le]
          exact hr
        rcases pureJump_step_eval_unique hu m (fun x ↦ g x ω) hr_nn with
          ⟨j₀, hj₀_lt, hj₀_mem, hstep_nn⟩
        have hj₀_mem' : r ∈ Set.Ioc (pts m j₀ : ℝ) (pts m (j₀ + 1) : ℝ) := by
          rw [← Real.coe_toNNReal r hr.1.le]; exact hj₀_mem
        refine ⟨j₀, hj₀_lt, hj₀_mem', ?_⟩
        dsimp only [step]
        have hcongr : ∀ j,
            (Set.Ioc (pts m j : ℝ) (pts m (j + 1) : ℝ)).indicator (fun _ ↦ g (pts m j) ω) r =
            (Set.Ioc (pts m j) (pts m (j + 1))).indicator
              (fun _ ↦ g (pts m j) ω) r.toNNReal := fun j ↦ by
          by_cases hmem : r ∈ Set.Ioc (pts m j : ℝ) (pts m (j + 1) : ℝ)
          · have hmem' : r.toNNReal ∈ Set.Ioc (pts m j) (pts m (j + 1)) := by
              rw [Set.mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe,
                Real.coe_toNNReal r hr.1.le]
              exact hmem
            simp [hmem, hmem']
          · have hmem' : r.toNNReal ∉ Set.Ioc (pts m j) (pts m (j + 1)) := fun hm ↦ hmem <| by
              rw [← Real.coe_toNNReal r hr.1.le]; exact hm
            simp [hmem, hmem']
        simp_rw [hcongr]
        exact hstep_nn
      choose jm hjm_lt hjm_mem hjm_eq using hpick
      have htend_pt : Tendsto (fun m ↦ (pts m (jm m) : ℝ)) atTop (𝓝 r) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hε (NNReal.coe_pos.mpr hu))
          (by norm_num : (1 / 2 : ℝ) < 1)
        refine ⟨M, fun m hm ↦ ?_⟩
        have hmem := hjm_mem m
        have hdiff : (pts m (jm m + 1) : ℝ) - (pts m (jm m) : ℝ) = (u : ℝ) * (1 / 2 : ℝ) ^ m := by
          dsimp only [pts]; push_cast; rw [one_div, inv_pow]; ring
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hmem.1), neg_sub]
        have h2 : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ M :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
        have h3 : (u : ℝ) * (1 / 2 : ℝ) ^ M < ε := by
          rw [mul_comm]; exact (lt_div_iff₀ (NNReal.coe_pos.mpr hu)).mp hM
        linarith [hmem.2, mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg u)]
      have htend_g : Tendsto (fun m ↦ g (pts m (jm m) : ℝ).toNNReal ω) atTop
          (𝓝 (g r.toNNReal ω)) := hcont.tendsto.comp htend_pt
      simpa only [hjm_eq, Real.toNNReal_coe] using htend_g
  have hmeas_I : ∀ s : ℝ≥0, Measurable (I₀ s) := fun s ↦ by
    have hm_coord : Measurable (pureJumpCoord s) :=
      measurable_const.sub (measurable_const.pow (measurable_pureJumpCount s))
    refine hm_coord.sub ?_
    let u := min 1 s
    by_cases hu : u = 0
    · simp [u, hu]
    · have hu_pos : 0 < u := pos_iff_ne_zero.mpr hu
      let pts : ℕ → ℕ → ℝ≥0 := fun m j ↦ ((j : ℝ≥0) / (2 : ℝ≥0) ^ m) * u
      let F : ℕ → CanonicalOmega 2 1 → ℝ := fun m ω ↦
        ∑ j ∈ Finset.range (2 ^ m), g (pts m j) ω * ((pts m (j + 1) : ℝ) - (pts m j : ℝ))
      have hF_meas : ∀ m, Measurable (F m) := fun m ↦
        Finset.measurable_sum _ fun j _ ↦
          (measurable_const.mul (measurable_const.pow (measurable_pureJumpCount (pts m j)))).mul
            measurable_const
      exact measurable_of_tendsto_metrizable hF_meas
        (tendsto_pi_nhds.mpr fun ω ↦ hriemann_pt u hu_pos ω)
  have hcad_I : ∀ᵐ ω ∂P, IsCadlag (fun s ↦ I₀ s ω) := by
    filter_upwards [ae_isCadlag_pureJumpBall] with ω ⟨hcad_c, _⟩
    have hcont_int : Continuous (fun s : ℝ≥0 ↦
        ∫ r in Set.Ioc (0 : ℝ) ((min (1 : ℝ≥0) s : ℝ≥0) : ℝ), g r.toNNReal ω) := by
      rw [Metric.continuous_iff]
      intro s ε hε
      refine ⟨2 * ε, by positivity, fun s' hs' ↦ ?_⟩
      let a : ℝ := ((min (1 : ℝ≥0) s : ℝ≥0) : ℝ)
      let b : ℝ := ((min (1 : ℝ≥0) s' : ℝ≥0) : ℝ)
      have hba : |b - a| ≤ dist s' s := by
        have h1 : |min (1 : ℝ) (s' : ℝ) - min (1 : ℝ) (s : ℝ)| ≤ |(s' : ℝ) - (s : ℝ)| := by
          rcases le_total (s' : ℝ) 1 with h1' | h1' <;>
            rcases le_total (s : ℝ) 1 with h2' | h2'
          · simp [min_eq_right h1', min_eq_right h2']
          · rw [min_eq_right h1', min_eq_left h2', abs_of_nonpos (by linarith),
              abs_of_nonpos (by linarith)]
            linarith
          · rw [min_eq_left h1', min_eq_right h2', abs_of_nonneg (by linarith),
              abs_of_nonneg (by linarith)]
            linarith
          · rw [min_eq_left h1', min_eq_left h2', sub_self, abs_zero]
            exact abs_nonneg _
        simpa [a, b, NNReal.coe_min, NNReal.coe_one, NNReal.dist_eq, Real.dist_eq] using h1
      have hdist_le : dist
          (∫ r in Set.Ioc 0 b, g r.toNNReal ω) (∫ r in Set.Ioc 0 a, g r.toNNReal ω) ≤
          (1 / 2 : ℝ) * |b - a| := by
        rw [Real.dist_eq]
        rcases le_total a b with hab | hba'
        · have hdiff : (∫ r in Set.Ioc 0 b, g r.toNNReal ω) -
              (∫ r in Set.Ioc 0 a, g r.toNNReal ω) = ∫ r in Set.Ioc a b, g r.toNNReal ω := by
            have ha0 : (0 : ℝ) ≤ a := NNReal.coe_nonneg _
            have h1 : IntegrableOn (fun r : ℝ ↦ g r.toNNReal ω) (Set.Ioc 0 b) volume :=
              (integral_g_Ioc_le ω (le_rfl : (0 : ℝ) ≤ 0) (ha0.trans hab)).1
            have h0 : IntegrableOn (fun r : ℝ ↦ g r.toNNReal ω) (Set.Ioc 0 a) volume :=
              (integral_g_Ioc_le ω (le_rfl : (0 : ℝ) ≤ 0) ha0).1
            have hdisj : Disjoint (Set.Ioc 0 a) (Set.Ioc a b) :=
              Set.disjoint_left.mpr fun r h1 h2 ↦ absurd (h1.2.trans_lt h2.1) (lt_irrefl r)
            have hunion := setIntegral_union hdisj measurableSet_Ioc h0
              (h1.mono_set (Set.Ioc_subset_Ioc_left ha0))
            rw [Set.Ioc_union_Ioc_eq_Ioc ha0 hab] at hunion; linarith
          rw [abs_of_nonneg (sub_nonneg.mpr hab), hdiff]
          exact (integral_g_Ioc_le ω (NNReal.coe_nonneg _) hab).2
        · have hdiff : (∫ r in Set.Ioc 0 a, g r.toNNReal ω) -
              (∫ r in Set.Ioc 0 b, g r.toNNReal ω) = ∫ r in Set.Ioc b a, g r.toNNReal ω := by
            have hb0 : (0 : ℝ) ≤ b := NNReal.coe_nonneg _
            have h1 : IntegrableOn (fun r : ℝ ↦ g r.toNNReal ω) (Set.Ioc 0 a) volume :=
              (integral_g_Ioc_le ω (le_rfl : (0 : ℝ) ≤ 0) (hb0.trans hba')).1
            have h0 : IntegrableOn (fun r : ℝ ↦ g r.toNNReal ω) (Set.Ioc 0 b) volume :=
              (integral_g_Ioc_le ω (le_rfl : (0 : ℝ) ≤ 0) hb0).1
            have hdisj : Disjoint (Set.Ioc 0 b) (Set.Ioc b a) :=
              Set.disjoint_left.mpr fun r h1 h2 ↦ absurd (h1.2.trans_lt h2.1) (lt_irrefl r)
            have hunion := setIntegral_union hdisj measurableSet_Ioc h0
              (h1.mono_set (Set.Ioc_subset_Ioc_left hb0))
            rw [Set.Ioc_union_Ioc_eq_Ioc hb0 hba'] at hunion; linarith
          rw [abs_sub_comm, abs_sub_comm b a, abs_of_nonneg (sub_nonneg.mpr hba'), hdiff]
          exact (integral_g_Ioc_le ω (NNReal.coe_nonneg _) hba').2
      linarith
    exact hcad_c.sub hcont_int.isCadlag
  have hL_I : ∀ s : ℝ≥0, MemLp (I₀ s) 2 P := fun s ↦ by
    refine MemLp.of_bound (hmeas_I s).aestronglyMeasurable 2 (ae_of_all P fun ω ↦ ?_)
    have h1 : |pureJumpCoord s ω| ≤ 1 := by
      rw [abs_of_nonneg (pureJumpCoord_nonneg s ω)]; exact (pureJumpCoord_lt_one s ω).le
    have h2 : |∫ r in Set.Ioc (0 : ℝ) ((min (1 : ℝ≥0) s : ℝ≥0) : ℝ), g r.toNNReal ω| ≤ 1 := by
      have hmin : ((min (1 : ℝ≥0) s : ℝ≥0) : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr (min_le_left _ _)
      linarith [(integral_g_Ioc_le ω (le_rfl : (0 : ℝ) ≤ 0) (NNReal.coe_nonneg (min 1 s))).2]
    have := abs_sub (pureJumpCoord s ω)
      (∫ r in Set.Ioc (0 : ℝ) ((min (1 : ℝ≥0) s : ℝ≥0) : ℝ), g r.toNNReal ω)
    rw [Real.norm_eq_abs]; linarith
  have hzero_I : ∀ᵐ ω ∂P, I₀ 0 ω = 0 := ae_of_all P fun ω ↦ by
    simp [I₀, pureJumpCoord_zero]
  refine IsCompensatedPoissonIntegral.of_seq hF.isPoissonRandomMeasure hF.measurable_N_Ioc
    hF.indep_restrict_Ioi (fun t _ hs hP ↦ hF.measurableSet_of_null t hs hP)
    hmeas_I hcad_I hL_I hzero_I ?_
  intro t
  let u : ℝ≥0 := min 1 t
  by_cases hu0 : u = 0
  · have ht0 : t = 0 := by
      by_contra ht_ne
      exact (lt_min one_pos (pos_iff_ne_zero.mpr ht_ne)).ne' hu0
    subst ht0
    refine ⟨fun _ ↦ [], fun _ _ hmem ↦ by simp at hmem, ?_, ?_⟩
    · simp
    · simp [simplePoissonGain_def, pureJumpCoord_zero]
  · have hu : 0 < u := pos_iff_ne_zero.mpr hu0
    let pts : ℕ → ℕ → ℝ≥0 := fun m j ↦ ((j : ℝ≥0) / (2 : ℝ≥0) ^ m) * u
    let terms : ℕ → List (SimplePoissonTerm 1 (CanonicalOmega 2 1)) := fun m ↦
      (List.range (2 ^ m)).map fun j ↦
        ⟨pts m j, pts m (j + 1), Set.univ, fun ω ↦ g (pts m j) ω⟩
    have hvalid : ∀ m, ∀ term ∈ terms m, IsValidSimplePoissonTerm ℱ diracLevyMeasure P term := by
      intro m term hmem
      rcases List.mem_map.mp hmem with ⟨j, _, rfl⟩
      refine isValidSimplePoissonTerm_iff.mpr
        ⟨(pureJump_dyadic_pts_partition hu m).2.2.1 j, MeasurableSet.univ,
          measure_lt_top diracLevyMeasure _, ?_, ?_⟩
      · exact stronglyMeasurable_const.mul
          ((measurable_const.pow measurable_id).stronglyMeasurable.comp_measurable
            (stronglyMeasurable_filtration_pureJumpCount (pts m j)).measurable)
      · refine MemLp.of_bound
          ((measurable_const.mul (measurable_const.pow
            (measurable_pureJumpCount (pts m j)))).aestronglyMeasurable) (1 / 2)
          (ae_of_all P fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (hg_bound _ _).1]; exact (hg_bound _ _).2
    let μt := ((nnvolume.restrict (Set.Ioc 0 t)).prod diracLevyMeasure).prod P
    have heval_eq : ∀ m r e ω,
        simplePoissonEval (terms m) r e ω =
          if r ∈ Set.Ioc 0 u then
            ∑ j ∈ Finset.range (2 ^ m),
              (Set.Ioc (pts m j) (pts m (j + 1))).indicator (fun _ ↦ g (pts m j) ω) r
          else 0 := by
      intro m r e ω
      simp only [simplePoissonEval_def, terms, List.map_map, Function.comp_def]
      rw [list_sum_map_range (2 ^ m) _]
      have hterm_eq : ∀ j,
          (Set.Ioc (pts m j) (pts m (j + 1)) ×ˢ (Set.univ : Set (NonZeroEuclidean 1))).indicator
            (fun _ ↦ g (pts m j) ω) (r, e) =
          (Set.Ioc (pts m j) (pts m (j + 1))).indicator (fun _ ↦ g (pts m j) ω) r := fun j ↦ by
        by_cases hr : r ∈ Set.Ioc (pts m j) (pts m (j + 1)) <;> simp [hr]
      simp_rw [hterm_eq]
      split_ifs with hru
      · rfl
      · refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hsub : Set.Ioc (pts m j) (pts m (j + 1)) ⊆ Set.Ioc 0 u := by
          refine Set.Ioc_subset_Ioc (bot_le : (0 : ℝ≥0) ≤ _) ?_
          rw [← (pureJump_dyadic_pts_partition hu m).2.1]
          dsimp only [pts]; gcongr; exact Finset.mem_range.mp hj
        exact Set.indicator_of_notMem (fun hmem ↦ hru (hsub hmem)) _
    have heval_bound : ∀ m r e ω, |simplePoissonEval (terms m) r e ω| ≤ 1 / 2 := fun m r e ω ↦ by
      rw [heval_eq]
      split_ifs with hru
      · rcases pureJump_step_eval_unique hu m (fun x ↦ g x ω) hru with ⟨j₀, _, _, hsum_eq⟩
        rw [hsum_eq, abs_of_nonneg (hg_bound _ _).1]
        exact (hg_bound _ _).2
      · norm_num
    let H_target : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 → ℝ := fun p ↦
      if (0 : ℝ≥0) < p.1.1 ∧ p.1.1 ≤ 1 then
        (1 / 2 : ℝ) * (1 - Function.leftLim (fun s ↦ pureJumpCoord s p.2) p.1.1) else 0
    have hae_eval_tend : ∀ᵐ p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 ∂μt,
        Tendsto (fun m ↦ simplePoissonEval (terms m) p.1.1 p.1.2 p.2) atTop (𝓝 (H_target p)) := by
      have hIoc_t : ∀ᵐ p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 ∂μt,
          p.1.1 ∈ Set.Ioc 0 t := by
        rw [ae_iff]
        have hset : {p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 |
              ¬ p.1.1 ∈ Set.Ioc 0 t} =
            ((Set.Ioc 0 t)ᶜ ×ˢ (Set.univ : Set (NonZeroEuclidean 1))) ×ˢ
              (Set.univ : Set (CanonicalOmega 2 1)) := by ext ⟨⟨r, e⟩, ω⟩; simp
        rw [hset, Measure.prod_prod, Measure.prod_prod,
          Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self,
          measure_empty, zero_mul, zero_mul]
      have hcad_ω : ∀ᵐ p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 ∂μt,
          IsCadlag (fun s ↦ pureJumpCoord s p.2) := by
        rw [ae_iff]
        have hset : {p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 |
              ¬ IsCadlag (fun s ↦ pureJumpCoord s p.2)} =
            ((Set.univ : Set (ℝ≥0 × NonZeroEuclidean 1))) ×ˢ
              {ω | ¬ IsCadlag (fun s ↦ pureJumpCoord s ω)} := by ext ⟨⟨r, e⟩, ω⟩; simp
        have hnull_ω : P {ω | ¬ IsCadlag (fun s ↦ pureJumpCoord s ω)} = 0 := by
          rw [← ae_iff]; exact ae_isCadlag_pureJumpBall.mono fun _ h ↦ h.1
        rw [hset, Measure.prod_prod, hnull_ω, mul_zero]
      filter_upwards [hIoc_t, hcad_ω] with ⟨⟨r, e⟩, ω⟩ hr_t hcad_ω
      by_cases hru : r ∈ Set.Ioc 0 u
      · have hr1 : (0 : ℝ≥0) < r ∧ r ≤ 1 := ⟨hru.1, hru.2.trans (min_le_left _ _)⟩
        simp only [H_target, hr1, and_self, ↓reduceIte]
        have hpick : ∀ m, ∃ j : ℕ, j < 2 ^ m ∧ r ∈ Set.Ioc (pts m j) (pts m (j + 1)) ∧
            simplePoissonEval (terms m) r e ω = g (pts m j) ω := fun m ↦ by
          rcases pureJump_step_eval_unique hu m (fun x ↦ g x ω) hru with ⟨j₀, hj₀_lt, hj₀_mem, hsum⟩
          exact ⟨j₀, hj₀_lt, hj₀_mem, by rw [heval_eq]; simp only [hru, ↓reduceIte]; exact hsum⟩
        choose jm hjm_lt hjm_mem hjm_eq using hpick
        have htend_lt : Tendsto (fun m ↦ pts m (jm m)) atTop (𝓝[<] r) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m ↦ (hjm_mem m).1⟩
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hε (NNReal.coe_pos.mpr hu))
            (by norm_num : (1 / 2 : ℝ) < 1)
          refine ⟨M, fun m hm ↦ ?_⟩
          have hmem := hjm_mem m
          have hdiff : (pts m (jm m + 1) : ℝ) - (pts m (jm m) : ℝ) = (u : ℝ) * (1 / 2 : ℝ) ^ m := by
            dsimp only [pts]; push_cast; rw [one_div, inv_pow]; ring
          rw [NNReal.dist_eq, abs_of_neg (sub_neg.mpr (NNReal.coe_lt_coe.mpr hmem.1)), neg_sub]
          have h2 : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ M :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
          have h3 : (u : ℝ) * (1 / 2 : ℝ) ^ M < ε := by
            rw [mul_comm]; exact (lt_div_iff₀ (NNReal.coe_pos.mpr hu)).mp hM
          linarith [NNReal.coe_le_coe.mpr hmem.2,
            mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg u)]
        have htend_c : Tendsto (fun m ↦ pureJumpCoord (pts m (jm m)) ω) atTop
            (𝓝 (Function.leftLim (fun s ↦ pureJumpCoord s ω) r)) :=
          (hcad_ω.tendsto_nhdsLT_leftLim r).comp htend_lt
        have hg_eq : ∀ m, simplePoissonEval (terms m) r e ω =
            (1 / 2 : ℝ) * (1 - pureJumpCoord (pts m (jm m)) ω) := fun m ↦ by
          rw [hjm_eq m]; dsimp [g, pureJumpCoord]; ring
        simp_rw [hg_eq]
        exact tendsto_const_nhds.mul (tendsto_const_nhds.sub htend_c)
      · have hr1 : ¬ ((0 : ℝ≥0) < r ∧ r ≤ 1) := fun ⟨h0, h1⟩ ↦ hru ⟨h0, le_min h1 hr_t.2⟩
        simp only [H_target, hr1, ↓reduceIte]
        have heq0 : ∀ m, simplePoissonEval (terms m) r e ω = 0 := fun m ↦ by
          rw [heval_eq]; simp [hru]
        simp [heq0]
    have htend_eval : Tendsto (fun m ↦ eLpNorm (fun p : (ℝ≥0 × NonZeroEuclidean 1) ×
          CanonicalOmega 2 1 ↦ simplePoissonEval (terms m) p.1.1 p.1.2 p.2 - H_target p)
          2 μt) atTop (𝓝 0) := by
      have : IsFiniteMeasure μt := by
        dsimp only [μt]
        have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t)) := ⟨by simp⟩
        infer_instance
      have hmem_eval : ∀ m, MemLp
          (fun p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 ↦
            simplePoissonEval (terms m) p.1.1 p.1.2 p.2) 2 μt := fun m ↦
        memLp_simplePoissonEval t (terms m) (hvalid m)
      have hmeas_H : AEStronglyMeasurable H_target μt :=
        aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ (hmem_eval m).aestronglyMeasurable)
          hae_eval_tend
      have hae_H_bound : ∀ᵐ p ∂μt, |H_target p| ≤ 1 / 2 := by
        filter_upwards [hae_eval_tend] with ⟨⟨r, e⟩, ω⟩ hp
        exact le_of_tendsto (continuous_abs.tendsto _ |>.comp hp)
          (Eventually.of_forall fun m ↦ heval_bound m r e ω)
      have hmem_H : MemLp H_target 2 μt :=
        MemLp.of_bound hmeas_H (1 / 2) (by simpa [Real.norm_eq_abs] using hae_H_bound)
      refine tendsto_eLpNorm_two_of_ae_bound hmem_eval hmem_H (integrable_const (1 : ℝ))
        (fun m ↦ hae_H_bound.mono fun ⟨⟨r, e⟩, ω⟩ hH ↦ ?_) hae_eval_tend
      have hsub : |simplePoissonEval (terms m) r e ω - H_target ((r, e), ω)| ≤ 1 := by
        linarith [abs_sub (simplePoissonEval (terms m) r e ω) (H_target ((r, e), ω)),
          heval_bound m r e ω]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hsq1 : |simplePoissonEval (terms m) r e ω - H_target ((r, e), ω)| ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hsub 2
      simpa [sq_abs] using hsq1
    have hgain_expand : ∀ m ω,
        simplePoissonGain N diracLevyMeasure (terms m) t ω =
          (∑ j ∈ Finset.range (2 ^ m), g (pts m j) ω *
            (N ω (Set.Ioc (pts m j) (pts m (j + 1)) ×ˢ Set.univ)).toReal) -
          ∑ j ∈ Finset.range (2 ^ m), g (pts m j) ω * ((pts m (j + 1) : ℝ) - (pts m j : ℝ)) := by
      intro m ω
      simp only [simplePoissonGain_def, terms, List.map_map, Function.comp_def]
      rw [list_sum_map_range (2 ^ m) _]
      have hterm_eq : ∀ j ∈ Finset.range (2 ^ m),
          g (pts m j) ω *
            ((N ω (Set.Ioc (min (pts m j) t) (min (pts m (j + 1)) t) ×ˢ Set.univ)).toReal -
              (((min (pts m (j + 1)) t : ℝ≥0) : ℝ) - ((min (pts m j) t : ℝ≥0) : ℝ)) *
                (diracLevyMeasure Set.univ).toReal) =
          g (pts m j) ω * (N ω (Set.Ioc (pts m j) (pts m (j + 1)) ×ˢ Set.univ)).toReal -
            g (pts m j) ω * ((pts m (j + 1) : ℝ) - (pts m j : ℝ)) := by
        intro j hj
        have hj_le : j + 1 ≤ 2 ^ m := Finset.mem_range.mp hj
        have hpts_le : pts m (j + 1) ≤ t := by
          have h1 : pts m (j + 1) ≤ u := by
            rw [← (pureJump_dyadic_pts_partition hu m).2.1]; dsimp only [pts]; gcongr
          exact h1.trans (min_le_right 1 t)
        have ha_min : min (pts m j) t = pts m j :=
          min_eq_left (((pureJump_dyadic_pts_partition hu m).2.2.1 j).trans hpts_le)
        have hb_min : min (pts m (j + 1)) t = pts m (j + 1) := min_eq_left hpts_le
        rw [ha_min, hb_min, diracLevyMeasure_univ_toReal, mul_one]
        ring
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_sub_distrib]
    let badEvent : ℕ → Set (CanonicalOmega 2 1) := fun m ↦
      ⋃ j ∈ Finset.range (2 ^ m),
        {ω : CanonicalOmega 2 1 |
          2 ≤ ⌊(N ω (Set.Ioc (pts m j) (pts m (j + 1)) ×ˢ Set.univ)).toNNReal⌋₊}
    have hbad_null : ∀ᵐ ω ∂P, ∃ M, ∀ m ≥ M, ω ∉ badEvent m := by
      have hbad_sum : Summable (fun m ↦ P.real (badEvent m)) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_)
          summable_geometric_two
        have hsub : P.real (badEvent m) ≤ ∑ j ∈ Finset.range (2 ^ m),
            P.real {ω : CanonicalOmega 2 1 |
              2 ≤ ⌊(N ω (Set.Ioc (pts m j) (pts m (j + 1)) ×ˢ Set.univ)).toNNReal⌋₊} :=
          measureReal_biUnion_finset_le _ _
        have hterm : ∀ j ∈ Finset.range (2 ^ m),
            P.real {ω : CanonicalOmega 2 1 |
              2 ≤ ⌊(N ω (Set.Ioc (pts m j) (pts m (j + 1)) ×ˢ Set.univ)).toNNReal⌋₊} ≤
              ((1 / 2 : ℝ) ^ m) ^ 2 := fun j _ ↦ by
          have hΛ_ij : (nnvolume.prod diracLevyMeasure)
              (Set.Ioc (pts m j) (pts m (j + 1)) ×ˢ Set.univ) < ⊤ := by
            rw [Measure.prod_prod, nnvolume_Ioc]
            exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top diracLevyMeasure _)
          have hlaw := hF.isPoissonRandomMeasure.hasLaw_natFloor
            (measurableSet_Ioc.prod MeasurableSet.univ) hΛ_ij
          let r_len : ℝ≥0 :=
            ((nnvolume.prod diracLevyMeasure)
              (Set.Ioc (pts m j) (pts m (j + 1)) ×ˢ Set.univ)).toNNReal
          have hr_eq : (r_len : ℝ) = (u : ℝ) / (2 : ℝ) ^ m := by
            dsimp only [r_len]
            rw [Measure.prod_prod, nnvolume_Ioc, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]
            simp only [diracLevyMeasure_univ, ENNReal.toNNReal_one, mul_one]
            rw [NNReal.coe_sub ((pureJump_dyadic_pts_partition hu m).2.2.1 j)]
            dsimp only [pts]; push_cast; ring
          have hr_le : (r_len : ℝ) ≤ (1 / 2 : ℝ) ^ m := by
            rw [hr_eq, one_div, inv_pow, ← one_div]
            exact div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr (min_le_left 1 t))
              (by positivity)
          have hmeas_set : MeasurableSet ({n : ℕ | 2 ≤ n} : Set ℕ) :=
            measurableSet_le measurable_const measurable_id
          have heq_m : P.real {ω : CanonicalOmega 2 1 |
                2 ≤ ⌊(N ω (Set.Ioc (pts m j) (pts m (j + 1)) ×ˢ Set.univ)).toNNReal⌋₊} =
              (poissonMeasure r_len).real {n : ℕ | 2 ≤ n} := by
            have hpre : {ω : CanonicalOmega 2 1 |
                  2 ≤ ⌊(N ω (Set.Ioc (pts m j) (pts m (j + 1)) ×ˢ Set.univ)).toNNReal⌋₊} =
                (fun ω ↦ ⌊(canonicalPoisson 2 1 ω
                  (Set.Ioc (pts m j) (pts m (j + 1)) ×ˢ Set.univ)).toNNReal⌋₊) ⁻¹'
                  {n : ℕ | 2 ≤ n} := rfl
            rw [Measure.real, Measure.real, hpre]
            dsimp only [P]
            rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hmeas_set, hlaw.map_eq]
          rw [heq_m]
          calc (poissonMeasure r_len).real {n : ℕ | 2 ≤ n}
              ≤ (r_len : ℝ) ^ 2 / 2 := poissonMeasure_ge_two_le r_len
            _ ≤ (r_len : ℝ) ^ 2 := by linarith [sq_nonneg (r_len : ℝ)]
            _ ≤ ((1 / 2 : ℝ) ^ m) ^ 2 := pow_le_pow_left₀ (NNReal.coe_nonneg _) hr_le 2
        calc P.real (badEvent m)
            ≤ ∑ _j ∈ Finset.range (2 ^ m), ((1 / 2 : ℝ) ^ m) ^ 2 :=
              hsub.trans (Finset.sum_le_sum hterm)
          _ = (2 : ℝ) ^ m * ((1 / 2 : ℝ) ^ m) ^ 2 := by simp
          _ = ((2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ m := by ring
          _ = (1 / 2 : ℝ) ^ m := by rw [← mul_pow]; norm_num
      have hlim_zero := measure_limsup_eq_zero_of_summable_measureReal hbad_sum
      have hae_not_mem : ∀ᵐ ω ∂P, ω ∉ limsup badEvent atTop := ae_iff.mpr (by simpa using hlim_zero)
      filter_upwards [hae_not_mem] with ω hω
      rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
      change ω ∉ ⋂ n, ⋃ i, ⋃ (_ : i ≥ n), badEvent i at hω
      simp only [Set.mem_iInter, Set.mem_iUnion, not_forall, not_exists] at hω
      exact hω
    have hnat_sub : ∀ᵐ ω ∂P, ∀ (m j : ℕ),
        (⌊(N ω (Set.Ioc (pts m j) (pts m (j + 1)) ×ˢ Set.univ)).toNNReal⌋₊ : ℝ≥0∞) =
          N ω (Set.Ioc (pts m j) (pts m (j + 1)) ×ˢ Set.univ) := by
      rw [ae_all_iff]; intro m; rw [ae_all_iff]; intro j
      have hΛ_ij : (nnvolume.prod diracLevyMeasure)
          (Set.Ioc (pts m j) (pts m (j + 1)) ×ˢ Set.univ) < ⊤ := by
        rw [Measure.prod_prod, nnvolume_Ioc]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top diracLevyMeasure _)
      exact hF.isPoissonRandomMeasure.ae_natCast_natFloor_eq
        (measurableSet_Ioc.prod MeasurableSet.univ) hΛ_ij
    have hae_gain_tend : ∀ᵐ ω ∂P,
        Tendsto (fun m ↦ simplePoissonGain N diracLevyMeasure (terms m) t ω)
          atTop (𝓝 (I₀ t ω)) := by
      filter_upwards [ae_natCast_eq_real_and_isCadlag_of_frame, hbad_null, hnat_sub] with
        ω ⟨hfin, _, hnat⟩ hnot_bad hsub_nat
      rcases hnot_bad with ⟨M, hM⟩
      have htel : ∀ m ≥ M,
          ∑ j ∈ Finset.range (2 ^ m), g (pts m j) ω *
            (N ω (Set.Ioc (pts m j) (pts m (j + 1)) ×ˢ Set.univ)).toReal =
          pureJumpCoord t ω := by
        intro m hm
        have hnot_bad_m := hM m hm
        simp only [badEvent, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le]
          at hnot_bad_m
        have hterm_tel : ∀ j ∈ Finset.range (2 ^ m),
            g (pts m j) ω * (N ω (Set.Ioc (pts m j) (pts m (j + 1)) ×ˢ Set.univ)).toReal =
              pureJumpCoord (pts m (j + 1)) ω - pureJumpCoord (pts m j) ω := by
          intro j hj
          have hj_lt : j < 2 ^ m := Finset.mem_range.mp hj
          let k_sub : ℕ := ⌊(N ω (Set.Ioc (pts m j) (pts m (j + 1)) ×ˢ Set.univ)).toNNReal⌋₊
          have hk_lt2 : k_sub < 2 := hnot_bad_m j hj
          have hN_sub_eq : (N ω (Set.Ioc (pts m j) (pts m (j + 1)) ×ˢ Set.univ)).toReal =
              (k_sub : ℝ) := by rw [← hsub_nat m j, ENNReal.toReal_natCast]
          have hpts_le : pts m (j + 1) ≤ 1 := by
            have h1 : pts m (j + 1) ≤ u := by
              rw [← (pureJump_dyadic_pts_partition hu m).2.1]
              dsimp only [pts]
              gcongr
              exact hj_lt
            exact h1.trans (min_le_left 1 t)
          have hpts_le0 : pts m j ≤ 1 :=
            ((pureJump_dyadic_pts_partition hu m).2.2.1 j).trans hpts_le
          have hN_add : (N ω (Set.Ioc (pts m j) (pts m (j + 1)) ×ˢ Set.univ)).toReal =
              (pureJumpCount (pts m (j + 1)) ω : ℝ) - (pureJumpCount (pts m j) ω : ℝ) := by
            rw [hnat (pts m (j + 1)), hnat (pts m j), min_eq_right hpts_le, min_eq_right hpts_le0]
            exact (pureJump_N_add ω
              ((pureJump_dyadic_pts_partition hu m).2.2.1 j) hpts_le hfin).2
          have hcount_add :
              pureJumpCount (pts m (j + 1)) ω = pureJumpCount (pts m j) ω + k_sub := by
            have hreal_eq : (pureJumpCount (pts m (j + 1)) ω : ℝ) =
                (pureJumpCount (pts m j) ω : ℝ) + (k_sub : ℝ) := by linarith
            exact_mod_cast hreal_eq
          rw [hN_sub_eq]
          have hcases : k_sub = 0 ∨ k_sub = 1 := by omega
          rcases hcases with hk0 | hk1
          · rw [hk0] at hcount_add ⊢; simp [pureJumpCoord, hcount_add]
          · rw [hk1] at hcount_add ⊢
            dsimp only [g, pureJumpCoord]; rw [hcount_add, pow_add, pow_one]; ring
        have hpts0 : pts m 0 = 0 := (pureJump_dyadic_pts_partition hu m).1
        have hptsu : pts m (2 ^ m) = u := (pureJump_dyadic_pts_partition hu m).2.1
        rw [Finset.sum_congr rfl hterm_tel,
          Finset.sum_range_sub (fun j ↦ pureJumpCoord (pts m j) ω),
          hpts0, hptsu, pureJumpCoord_zero, sub_zero, pureJumpCoord_min_one]
      have h1 : Tendsto (fun m ↦ ∑ j ∈ Finset.range (2 ^ m), g (pts m j) ω *
            (N ω (Set.Ioc (pts m j) (pts m (j + 1)) ×ˢ Set.univ)).toReal) atTop
          (𝓝 (pureJumpCoord t ω)) :=
        tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M, fun m hm ↦ (htel m hm).symm⟩)
      simp_rw [hgain_expand _ ω]
      exact h1.sub (hriemann_pt u hu ω)
    have htend_gain : Tendsto (fun m ↦
        eLpNorm (fun ω ↦ simplePoissonGain N diracLevyMeasure (terms m) t ω - I₀ t ω) 2 P)
        atTop (𝓝 0) := by
      have hmem_gain :
          ∀ m, MemLp (fun ω ↦ simplePoissonGain N diracLevyMeasure (terms m) t ω) 2 P :=
        fun m ↦ memLp_simplePoissonGain hF.isPoissonRandomMeasure hF.indep_restrict_Ioi
          t (terms m) (hvalid m)
      let N₁ : CanonicalOmega 2 1 → ℝ := fun ω ↦ (N ω (Set.Ioc 0 1 ×ˢ Set.univ)).toReal
      have hΛ1 : (nnvolume.prod diracLevyMeasure) (Set.Ioc (0 : ℝ≥0) 1 ×ˢ Set.univ) < ⊤ := by
        rw [Measure.prod_prod, nnvolume_Ioc]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top diracLevyMeasure _)
      have hnat_law : HasLaw (Nat.cast : ℕ → ℝ) Po(ℝ, 1) (poissonMeasure 1) :=
        ⟨Measurable.of_discrete.aemeasurable, rfl⟩
      have h1_law := hF.isPoissonRandomMeasure.hasLaw_natFloor
        (measurableSet_Ioc.prod MeasurableSet.univ) hΛ1
      have hΛ_eq : ((nnvolume.prod diracLevyMeasure) (Set.Ioc (0 : ℝ≥0) 1 ×ˢ Set.univ)).toNNReal =
          1 := by simp [Measure.prod_prod, nnvolume_Ioc, diracLevyMeasure_univ]
      rw [hΛ_eq] at h1_law
      have hlaw_N1 : HasLaw (fun ω ↦ ((⌊(N ω (Set.Ioc 0 1 ×ˢ Set.univ)).toNNReal⌋₊ : ℕ) : ℝ))
          Po(ℝ, 1) P := hnat_law.comp h1_law
      have hmem_N1 : MemLp N₁ 2 P := by
        have hae_eq : (fun ω ↦ ((⌊(N ω (Set.Ioc 0 1 ×ˢ Set.univ)).toNNReal⌋₊ : ℕ) : ℝ)) =ᵐ[P]
            N₁ := by
          filter_upwards [hF.isPoissonRandomMeasure.ae_natCast_natFloor_eq
            (measurableSet_Ioc.prod MeasurableSet.univ) hΛ1] with ω hω
          dsimp [N₁]; conv_rhs => rw [← hω, ENNReal.toReal_natCast]
        have hmem_nat : MemLp (fun ω ↦ ((⌊(N ω (Set.Ioc 0 1 ×ˢ Set.univ)).toNNReal⌋₊ : ℕ) : ℝ))
            2 P :=
          (memLp_map_measure_iff aestronglyMeasurable_id hlaw_N1.aemeasurable).mp
            (by simpa [hlaw_N1.map_eq] using memLp_id_map_cast_poissonMeasure 1 2)
        exact hmem_nat.ae_eq hae_eq
      have hdom_int : Integrable (fun ω ↦ ((1 / 2 : ℝ) * N₁ ω + 3) ^ 2) P := by
        have hm : MemLp (fun ω ↦ (1 / 2 : ℝ) * N₁ ω + 3) 2 P :=
          (hmem_N1.const_mul (1 / 2)).add (memLp_const 3)
        exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
      refine tendsto_eLpNorm_two_of_ae_bound hmem_gain (hL_I t) hdom_int (fun m ↦ ?_) hae_gain_tend
      filter_upwards [ae_natCast_eq_real_and_isCadlag_of_frame] with ω ⟨hfin, _, _⟩
      have hsum_N : ∑ j ∈ Finset.range (2 ^ m), g (pts m j) ω *
            (N ω (Set.Ioc (pts m j) (pts m (j + 1)) ×ˢ Set.univ)).toReal ≤ (1 / 2 : ℝ) * N₁ ω := by
        calc ∑ j ∈ Finset.range (2 ^ m), g (pts m j) ω *
                (N ω (Set.Ioc (pts m j) (pts m (j + 1)) ×ˢ Set.univ)).toReal
            ≤ ∑ j ∈ Finset.range (2 ^ m), (1 / 2 : ℝ) *
                (N ω (Set.Ioc (pts m j) (pts m (j + 1)) ×ˢ Set.univ)).toReal :=
              Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_right (hg_bound _ _).2 ENNReal.toReal_nonneg
          _ = (1 / 2 : ℝ) * ∑ j ∈ Finset.range (2 ^ m),
                (N ω (Set.Ioc (pts m j) (pts m (j + 1)) ×ˢ Set.univ)).toReal := by
              rw [Finset.mul_sum]
          _ = (1 / 2 : ℝ) * (N ω (Set.Ioc 0 u ×ˢ Set.univ)).toReal := by
              rw [pureJump_delta_sum_le_univ ω hu (min_le_left 1 t) hfin m]
          _ ≤ (1 / 2 : ℝ) * N₁ ω := by
              refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin.ne ?_) (by norm_num)
              exact measure_mono (Set.prod_mono
                (Set.Ioc_subset_Ioc_right (min_le_left 1 t)) Subset.rfl)
      have hsum_dt : ∑ j ∈ Finset.range (2 ^ m),
            g (pts m j) ω * ((pts m (j + 1) : ℝ) - (pts m j : ℝ)) ≤ 1 := by
        have hpts_mono := (pureJump_dyadic_pts_partition hu m).2.2.1
        have hpts0 : pts m 0 = 0 := by simp [pts]
        have hptsu : pts m (2 ^ m) = u := by simp [pts]
        calc ∑ j ∈ Finset.range (2 ^ m),
                g (pts m j) ω * ((pts m (j + 1) : ℝ) - (pts m j : ℝ))
            ≤ ∑ j ∈ Finset.range (2 ^ m),
                (1 / 2 : ℝ) * ((pts m (j + 1) : ℝ) - (pts m j : ℝ)) :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hg_bound _ _).2
                (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hpts_mono j)))
          _ = (1 / 2 : ℝ) * ∑ j ∈ Finset.range (2 ^ m),
                ((pts m (j + 1) : ℝ) - (pts m j : ℝ)) := by rw [Finset.mul_sum]
          _ = (1 / 2 : ℝ) * ((u : ℝ) - 0) := by
              rw [Finset.sum_range_sub (fun j ↦ (pts m j : ℝ)), hpts0, hptsu, NNReal.coe_zero]
          _ ≤ 1 := by have hu1 : (u : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr (min_le_left 1 t); linarith
      have hsum_N_nn : 0 ≤ ∑ j ∈ Finset.range (2 ^ m), g (pts m j) ω *
          (N ω (Set.Ioc (pts m j) (pts m (j + 1)) ×ˢ Set.univ)).toReal :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hg_bound _ _).1 ENNReal.toReal_nonneg
      have hsum_dt_nn : 0 ≤ ∑ j ∈ Finset.range (2 ^ m),
          g (pts m j) ω * ((pts m (j + 1) : ℝ) - (pts m j : ℝ)) :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hg_bound _ _).1
          (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ((pureJump_dyadic_pts_partition hu m).2.2.1 j)))
      have hgain_le :
          |simplePoissonGain N diracLevyMeasure (terms m) t ω| ≤ (1 / 2 : ℝ) * N₁ ω + 1 := by
        rw [hgain_expand m ω, abs_le]; constructor <;> linarith
      have hI₀_le : |I₀ t ω| ≤ 2 := by
        have h1 : |pureJumpCoord t ω| ≤ 1 := by
          rw [abs_of_nonneg (pureJumpCoord_nonneg t ω)]; exact (pureJumpCoord_lt_one t ω).le
        have hmin : ((min (1 : ℝ≥0) t : ℝ≥0) : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr (min_le_left _ _)
        have h2 :=
          (integral_g_Ioc_le ω (le_rfl : (0 : ℝ) ≤ 0) (NNReal.coe_nonneg (min (1 : ℝ≥0) t))).2
        exact (abs_sub _ _).trans (by linarith)
      have hdiff_le : |simplePoissonGain N diracLevyMeasure (terms m) t ω - I₀ t ω| ≤
          (1 / 2 : ℝ) * N₁ ω + 3 := (abs_sub _ _).trans (by linarith)
      have hN1_nn : 0 ≤ N₁ ω := ENNReal.toReal_nonneg
      have hsq_le : |simplePoissonGain N diracLevyMeasure (terms m) t ω - I₀ t ω| ^ 2 ≤
          ((1 / 2 : ℝ) * N₁ ω + 3) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa [sq_abs] using hsq_le
    exact ⟨terms, hvalid, htend_eval, htend_gain⟩

private lemma isCompensatedPoissonIntegral_congr_ae_H {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
    {lam : Measure (NonZeroEuclidean k)} {P : Measure Ω}
    {H₁ H₂ : ℝ≥0 → NonZeroEuclidean k → Ω → ℝ} {I : ℝ≥0 → Ω → ℝ}
    (hH₁ : IsCompensatedPoissonIntegral ℱ N lam P H₁ I)
    (hae : ∀ t : ℝ≥0,
      (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦ H₁ p.1.1 p.1.2 p.2) =ᵐ[((nnvolume.restrict
        (Set.Ioc 0 t)).prod lam).prod P]
      (fun p : (ℝ≥0 × NonZeroEuclidean k) × Ω ↦ H₂ p.1.1 p.1.2 p.2)) :
    IsCompensatedPoissonIntegral ℱ N lam P H₂ I := by
  rcases isCompensatedPoissonIntegral_iff.mp hH₁ with ⟨hmart, hcad, hL, hzero, h1, h2⟩
  refine isCompensatedPoissonIntegral_iff.mpr
    ⟨hmart, hcad, hL, hzero, fun t ↦ ?_, fun t terms hv ht ↦ ?_⟩
  · rcases h1 t with ⟨terms, hv, ht⟩
    exact ⟨terms, hv, ht.congr fun m ↦ eLpNorm_congr_ae (EventuallyEq.rfl.sub (hae t))⟩
  · exact h2 t terms hv (ht.congr fun m ↦ eLpNorm_congr_ae (EventuallyEq.rfl.sub (hae t).symm))

/-- Verification that `(pureJumpBallX, 0)` is a continuous-`A` solution on convex
`Metric.ball 0 1` with `ζ = 0`, `μ(r, x', x) = (1/2) (e₁ - x)`, `σ = 0`, and
`γ(r, x', x, e) = (1/2) (e₁ - x)`. -/
theorem pureJumpBall_isContSolution :
    IsContReflectedMFSDEJumpSolution
      (isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide)
        one_pos diracLevyMeasure diracLevyMeasure_isLevyIntensity)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (ballDefiningFn 2 1)
      (fun _ _ _ x ↦ (1 / 2 : ℝ) • (unitVecE1 - x))
      (fun _ _ _ _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ _ _ x _ ↦ (1 / 2 : ℝ) • (unitVecE1 - x))
      0 (fun _ ↦ 0) pureJumpBallX (fun _ _ ↦ 0) := by
  let G := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  let φ := ballDefiningFn 2 1
  let hF := isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide)
    one_pos diracLevyMeasure diracLevyMeasure_isLevyIntensity
  let P := canonicalMeasure 2 1 diracLevyMeasure
  let N := canonicalPoisson 2 1
  let ℱ := canonicalFiltration 2 1 diracLevyMeasure
  let g : ℝ≥0 → CanonicalOmega 2 1 → ℝ := fun r ω ↦
    (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ pureJumpCount r ω
  let I₀ : ℝ≥0 → CanonicalOmega 2 1 → ℝ := fun s ω ↦
    pureJumpCoord s ω -
      ∫ r in Set.Ioc (0 : ℝ) ((min (1 : ℝ≥0) s : ℝ≥0) : ℝ), g r.toNNReal ω
  let I_N : ℝ≥0 → CanonicalOmega 2 1 → EuclideanSpace ℝ (Fin 2) := fun s ω ↦
    I₀ s ω • unitVecE1
  have hadapt_X : StronglyAdapted ℱ pureJumpBallX := fun s ↦ by
    have hcoord_m : StronglyMeasurable[ℱ s] (pureJumpCoord s) :=
      stronglyMeasurable_const.sub
        ((measurable_const.pow measurable_id).stronglyMeasurable.comp_measurable
          (stronglyMeasurable_filtration_pureJumpCount s).measurable)
    exact hcoord_m.smul stronglyMeasurable_const
  have hX_L4 : MemLp (fun ω ↦ sSup ((fun s ↦ ‖pureJumpBallX s ω‖) '' Set.Icc (0 : ℝ≥0) 1)) 4 P := by
    have heq : (fun ω ↦ sSup ((fun s ↦ ‖pureJumpBallX s ω‖) '' Set.Icc (0 : ℝ≥0) 1)) =
        fun ω ↦ pureJumpCoord 1 ω := by
      ext ω
      have hnorm : ∀ s, ‖pureJumpBallX s ω‖ = pureJumpCoord s ω := fun s ↦ by
        rw [pureJumpBallX, norm_smul, Real.norm_of_nonneg (pureJumpCoord_nonneg s ω),
          norm_unitVecE1, mul_one]
      simp_rw [hnorm]
      have hne : (Set.Icc (0 : ℝ≥0) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
      have hbdd : BddAbove ((fun s ↦ pureJumpCoord s ω) '' Set.Icc (0 : ℝ≥0) 1) :=
        ⟨pureJumpCoord 1 ω, by rintro _ ⟨s, hs, rfl⟩; exact pureJumpCoord_mono ω hs.2⟩
      exact le_antisymm
        (csSup_le (hne.image _) (by rintro _ ⟨s, hs, rfl⟩; exact pureJumpCoord_mono ω hs.2))
        (le_csSup hbdd ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
    rw [heq]
    have hm : Measurable (pureJumpCoord 1) :=
      measurable_const.sub (measurable_const.pow (measurable_pureJumpCount 1))
    exact MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all P fun ω ↦ by
      rw [Real.norm_of_nonneg (pureJumpCoord_nonneg 1 ω)]
      exact (pureJumpCoord_lt_one 1 ω).le)
  have hμA0 : ∀ s ∈ Set.Icc (0 : ℝ≥0) 1,
      (stieltjesOfSegment (fun _ : ℝ≥0 ↦ (0 : ℝ)) 0 1).measure
        (Set.Ioc ((0 : ℝ≥0) : ℝ) (s : ℝ)) = 0 := fun s hs ↦ by
    rw [stieltjesOfSegment_measure_Ioc zero_le_one rfl (fun _ _ _ _ _ ↦ le_rfl)
      (fun _ _ ↦ continuousWithinAt_const) hs.1 hs.2, ENNReal.ofReal_zero]
  have hI_vec : IsVecCompensatedPoissonIntegral ℱ N diracLevyMeasure P
      (fun r e ω ↦ if (0 : ℝ≥0) < r ∧ r ≤ 1 then
        partialExpectation P (fun _ ω₀ ↦
          (1 / 2 : ℝ) • (unitVecE1 - leftLimProcess pureJumpBallX r ω₀)) ω else 0) I_N := by
    have hcad_p_all : ∀ t : ℝ≥0,
        ∀ᵐ p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1
          ∂(((nnvolume.restrict (Set.Ioc 0 t)).prod diracLevyMeasure).prod P),
          IsCadlag (fun s ↦ pureJumpBallX s p.2) := fun t ↦ by
      rw [ae_iff]
      have hset : {p : (ℝ≥0 × NonZeroEuclidean 1) × CanonicalOmega 2 1 |
            ¬ IsCadlag (fun s ↦ pureJumpBallX s p.2)} =
          (Set.univ : Set (ℝ≥0 × NonZeroEuclidean 1)) ×ˢ
            {ω | ¬ IsCadlag (fun s ↦ pureJumpBallX s ω)} := by ext ⟨⟨r, e⟩, ω⟩; simp
      have hnull : P {ω | ¬ IsCadlag (fun s ↦ pureJumpBallX s ω)} = 0 := by
        rw [← ae_iff]; exact ae_isCadlag_pureJumpBall.mono fun _ h ↦ h.2
      rw [hset, Measure.prod_prod, hnull, mul_zero]
    rw [isVecCompensatedPoissonIntegral_iff]
    intro i
    fin_cases i
    · have hI0_eq : (fun s ω ↦ (I_N s ω).ofLp 0) = I₀ := by
        ext s ω; simp [I_N, unitVecE1_ofLp_zero]
      change IsCompensatedPoissonIntegral ℱ N diracLevyMeasure P
        (fun r e ω ↦ (if (0 : ℝ≥0) < r ∧ r ≤ 1 then
          partialExpectation P (fun _ ω₀ ↦
            (1 / 2 : ℝ) • (unitVecE1 - leftLimProcess pureJumpBallX r ω₀)) ω else 0).ofLp 0)
        (fun s ω ↦ (I_N s ω).ofLp 0)
      rw [hI0_eq]
      refine isCompensatedPoissonIntegral_congr_ae_H isCompensated_pureJump fun t ↦ ?_
      filter_upwards [hcad_p_all t] with ⟨⟨r, e⟩, ω⟩ hcad
      dsimp only
      split_ifs
      · simp only [partialExpectation_const_left, PiLp.smul_apply, smul_eq_mul,
          PiLp.sub_apply, unitVecE1_ofLp_zero]
        rw [leftLimProcess_apply, tendsto_leftLim_ofLp_zero hcad r]
        have hcoord : (fun s ↦ (pureJumpBallX s ω).ofLp 0) = fun s ↦ pureJumpCoord s ω := by
          ext s; simp [pureJumpBallX, unitVecE1_ofLp_zero]
        rw [hcoord]
      · rfl
    · have hI1 : (fun s ω ↦ (I_N s ω).ofLp 1) = fun _ _ ↦ 0 := by
        ext s ω; simp [I_N, unitVecE1_ofLp_one]
      change IsCompensatedPoissonIntegral ℱ N diracLevyMeasure P
        (fun r e ω ↦ (if (0 : ℝ≥0) < r ∧ r ≤ 1 then
          partialExpectation P (fun _ ω₀ ↦
            (1 / 2 : ℝ) • (unitVecE1 - leftLimProcess pureJumpBallX r ω₀)) ω else 0).ofLp 1)
        (fun s ω ↦ (I_N s ω).ofLp 1)
      rw [hI1]
      refine isCompensatedPoissonIntegral_congr_ae_H
        (isCompensatedPoissonIntegral_zero hF.isPoissonRandomMeasure hF.measurable_N_Ioc
          hF.indep_restrict_Ioi) fun t ↦ ?_
      filter_upwards [hcad_p_all t] with ⟨⟨r, e⟩, ω⟩ hcad
      dsimp only
      split_ifs with hr
      · simp only [partialExpectation_const_left, PiLp.smul_apply, smul_eq_mul,
          PiLp.sub_apply, unitVecE1_ofLp_one, zero_sub]
        have hzero_p : (fun s ↦ (pureJumpBallX s ω).ofLp 1) = fun _ ↦ 0 := by
          ext s; simp [pureJumpBallX, unitVecE1_ofLp_one]
        have hlim : Tendsto (fun s ↦ (pureJumpBallX s ω).ofLp 1) (𝓝[<] r)
            (𝓝 ((Function.leftLim (fun s ↦ pureJumpBallX s ω) r).ofLp 1)) :=
          ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).tendsto _).comp
            (hcad.tendsto_nhdsLT_leftLim r)
        have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hr.1⟩
        have hlim' : Tendsto (fun s ↦ (pureJumpBallX s ω).ofLp 1) (𝓝[<] r) (𝓝 0) := by
          simp [hzero_p]
        have hlim0 : (Function.leftLim (fun s ↦ pureJumpBallX s ω) r).ofLp 1 = 0 :=
          tendsto_nhds_unique hlim hlim'
        rw [leftLimProcess_apply, hlim0]
        norm_num
      · simp
  refine (isContReflectedMFSDEJumpSolution_iff hF).mpr
    ⟨?_, ae_of_all P fun _ ↦ continuousOn_const⟩
  refine (isCadlagReflectedMFSDEJumpSolution_iff hF).mpr
    ⟨zero_le_one, stronglyMeasurable_const, MemLp.zero',
      ae_of_all P fun _ ↦ ball2_zero_mem_closure 1 one_pos,
      hadapt_X, fun _ ↦ stronglyMeasurable_const,
      ae_isCadlag_pureJumpBall.mono (fun _ h ↦ h.2),
      ae_of_all P fun ω s _ ↦ subset_closure (pureJumpBallX_mem_ball s ω),
      hX_L4,
      ae_of_all P fun _ ↦ ⟨rfl, fun _ _ _ _ _ ↦ le_rfl, Continuous.isCadlag continuous_const⟩,
      ae_of_all P fun _ s hs ↦ (setIntegral_measure_zero _ (hμA0 s hs)).symm,
      0, I_N, ?_, ?_, ?_⟩
  · intro i j
    dsimp only
    simp only [partialExpectation_const_left, Matrix.zero_apply, ite_self]
    exact zero_itoIntegral_spec hF i j
  · simpa only using hI_vec
  · refine ae_of_all P fun ω s hs ↦ ?_
    have hpe : ∀ r : ℝ,
        (1 / 2 : ℝ) • (unitVecE1 - pureJumpBallX r.toNNReal ω) = g r.toNNReal ω • unitVecE1 :=
      fun r ↦ by
        dsimp only [pureJumpBallX, g, pureJumpCoord]
        rw [show unitVecE1 - (1 - (1 / 2 : ℝ) ^ pureJumpCount r.toNNReal ω) • unitVecE1 =
          (1 / 2 : ℝ) ^ pureJumpCount r.toNNReal ω • unitVecE1 by module, smul_smul]
    dsimp only
    simp only [partialExpectation_const_left, hpe]
    have hg_intOn : IntegrableOn (fun r : ℝ ↦ g r.toNNReal ω) (Set.Ioc 0 (s : ℝ)) volume :=
      (integral_g_Ioc_le ω (le_rfl : (0 : ℝ) ≤ 0) (NNReal.coe_nonneg s)).1
    have hmr : (stieltjesOfSegment (fun _ : ℝ≥0 ↦ (0 : ℝ)) 0 1).measure.restrict
        (Set.Ioc ((0 : ℝ≥0) : ℝ) (s : ℝ)) = 0 := Measure.restrict_eq_zero.mpr (hμA0 s hs)
    refine ⟨hg_intOn.smul_const unitVecE1, ?_, ?_⟩
    · rw [IntegrableOn, hmr]; exact integrable_zero_measure
    · rw [integral_smul_const, show (∫ r in Set.Ioc ((0 : ℝ≥0) : ℝ) (s : ℝ),
          gradient φ (pureJumpBallX r.toNNReal ω)
          ∂(stieltjesOfSegment (fun _ : ℝ≥0 ↦ (0 : ℝ)) 0 1).measure) = 0 from
          setIntegral_measure_zero _ (hμA0 s hs),
        show I_N 0 ω = 0 from by simp [I_N, I₀, pureJumpCoord_zero]]
      have hs1 : min 1 s = s := min_eq_right hs.2
      dsimp only [I_N, I₀, pureJumpBallX]
      rw [hs1, sub_zero, add_zero, zero_add]
      module

private lemma one_sub_exp_neg_ge_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have h1x : 0 < 1 + x := by linarith
  have hexp : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos x) h1x]
    linarith [Real.add_one_le_exp x]
  have hdiv : 1 / (1 + x) ≤ 1 - x / 2 := by
    rw [div_le_iff₀ h1x]
    nlinarith
  linarith

/-- Lower bound `𝔼[sup_{s ∈ [0, θ]} ‖X_s - 0‖²] ≥ (1/4)(1 - e^{-θ})` refuting the `O(θ²)`
bound of Theorem 4.1(iii) (`\label{prop estim X}`). -/
theorem pureJumpBall_not_theta_sq (C : ℝ) (_ : 0 < C) :
    ¬ (∀ θ : ℝ≥0, θ ≤ 1 - 0 →
      (canonicalMeasure 2 1 diracLevyMeasure)[fun ω ↦
        sSup ((fun s ↦ ‖pureJumpBallX s ω - 0‖ ^ 2) '' Set.Icc 0 (0 + θ)) |
        canonicalFiltration 2 1 diracLevyMeasure 0] ≤ᵐ[canonicalMeasure 2 1 diracLevyMeasure]
      fun _ ↦ C * (θ : ℝ) ^ 2) := by
  intro hbound
  let C₁ : ℝ := max C 1
  have hC1_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let θ_real : ℝ := min 1 (1 / (16 * C₁))
  have hθ_pos : 0 < θ_real := lt_min one_pos (by positivity)
  let θ : ℝ≥0 := ⟨θ_real, hθ_pos.le⟩
  let N := canonicalPoisson 2 1
  let P := canonicalMeasure 2 1 diracLevyMeasure
  let ℱ := canonicalFiltration 2 1 diracLevyMeasure
  let hF := isReflectedMFSDEFrame_canonical (d := 2) (k := 1) (T := 1) (by decide) (by decide)
    one_pos diracLevyMeasure diracLevyMeasure_isLevyIntensity
  have hθ_le1 : θ ≤ 1 := min_le_left _ _
  have hθ_le_sub : θ ≤ 1 - 0 := by simpa using hθ_le1
  have hbound_θ := hbound θ hθ_le_sub
  have hsup_eq : (fun ω ↦ sSup ((fun s ↦ ‖pureJumpBallX s ω - 0‖ ^ 2) '' Set.Icc 0 (0 + θ))) =
      fun ω ↦ pureJumpCoord θ ω ^ 2 := by
    ext ω
    have hnorm_sq : ∀ s, ‖pureJumpBallX s ω - 0‖ ^ 2 = pureJumpCoord s ω ^ 2 := fun s ↦ by
      rw [sub_zero, pureJumpBallX, norm_smul, Real.norm_of_nonneg (pureJumpCoord_nonneg s ω),
        norm_unitVecE1, mul_one]
    simp_rw [hnorm_sq, zero_add]
    have hne : (Set.Icc (0 : ℝ≥0) θ).Nonempty := ⟨0, le_rfl, bot_le⟩
    have hmono_sq : ∀ s ∈ Set.Icc (0 : ℝ≥0) θ, pureJumpCoord s ω ^ 2 ≤ pureJumpCoord θ ω ^ 2 :=
      fun s hs ↦ pow_le_pow_left₀ (pureJumpCoord_nonneg s ω) (pureJumpCoord_mono ω hs.2) 2
    have hbdd : BddAbove ((fun s ↦ pureJumpCoord s ω ^ 2) '' Set.Icc (0 : ℝ≥0) θ) :=
      ⟨pureJumpCoord θ ω ^ 2, by rintro _ ⟨s, hs, rfl⟩; exact hmono_sq s hs⟩
    exact le_antisymm
      (csSup_le (hne.image _) (by rintro _ ⟨s, hs, rfl⟩; exact hmono_sq s hs))
      (le_csSup hbdd ⟨θ, ⟨bot_le, le_rfl⟩, rfl⟩)
  have hint_sup : Integrable
      (fun ω ↦ sSup ((fun s ↦ ‖pureJumpBallX s ω - 0‖ ^ 2) '' Set.Icc 0 (0 + θ))) P := by
    rw [hsup_eq]
    refine Integrable.of_bound ?_ 1 (ae_of_all P fun ω ↦ ?_)
    · have hm : Measurable (pureJumpCoord θ) :=
        measurable_const.sub (measurable_const.pow (measurable_pureJumpCount θ))
      exact (hm.pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (pureJumpCoord_nonneg θ ω) (pureJumpCoord_lt_one θ ω).le
  have hint_le : ∫ ω, pureJumpCoord θ ω ^ 2 ∂P ≤ C * (θ : ℝ) ^ 2 := by
    have h1 := integral_condExp (ℱ.le 0)
      (f := fun ω ↦ sSup ((fun s ↦ ‖pureJumpBallX s ω - 0‖ ^ 2) '' Set.Icc 0 (0 + θ))) (μ := P)
    have h2 : ∫ ω, P[fun ω ↦ sSup ((fun s ↦ ‖pureJumpBallX s ω - 0‖ ^ 2) ''
          Set.Icc 0 (0 + θ)) | ℱ 0] ω ∂P ≤ ∫ _ : CanonicalOmega 2 1, C * (θ : ℝ) ^ 2 ∂P :=
      integral_mono_ae integrable_condExp (integrable_const _) hbound_θ
    rw [h1, hsup_eq] at h2
    have hconst : ∫ _ : CanonicalOmega 2 1, C * (θ : ℝ) ^ 2 ∂P = C * (θ : ℝ) ^ 2 := by
      simp [P, integral_const]
    exact h2.trans_eq hconst
  let E : Set (CanonicalOmega 2 1) :=
    {ω | 1 ≤ ⌊(N ω (Set.Ioc 0 θ ×ˢ Set.univ)).toNNReal⌋₊}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const (Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp
      ((hF.measurable_N_Ioc θ Set.univ MeasurableSet.univ).mono (ℱ.le θ) le_rfl)))
  have hE_ind : ∀ᵐ ω ∂P, E.indicator (fun _ ↦ (1 / 4 : ℝ)) ω ≤ pureJumpCoord θ ω ^ 2 := by
    filter_upwards [ae_natCast_eq_real_and_isCadlag_of_frame] with ω ⟨hfin, _, _⟩
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      have hcount_eq : pureJumpCount θ ω =
          ⌊(N ω (Set.Ioc 0 θ ×ˢ Set.univ)).toNNReal⌋₊ := by
        dsimp only [N]; simp [pureJumpCount, hfin, min_eq_right hθ_le1]
      have hge1 : 1 ≤ pureJumpCount θ ω := hcount_eq ▸ hω
      have hpow : (1 / 2 : ℝ) ^ pureJumpCount θ ω ≤ 1 / 2 :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hcount_eq ▸ hω)).trans_eq (pow_one _)
      have hc : (1 / 2 : ℝ) ≤ pureJumpCoord θ ω := by dsimp [pureJumpCoord]; linarith
      nlinarith
    · rw [Set.indicator_of_notMem hω]; exact sq_nonneg _
  have hint_sq : Integrable (fun ω ↦ pureJumpCoord θ ω ^ 2) P := hsup_eq ▸ hint_sup
  have hΛ_θ : (nnvolume.prod diracLevyMeasure) (Set.Ioc 0 θ ×ˢ Set.univ) < ⊤ := by
    rw [Measure.prod_prod, nnvolume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top diracLevyMeasure _)
  have hlaw := hF.isPoissonRandomMeasure.hasLaw_natFloor
    (measurableSet_Ioc.prod MeasurableSet.univ) hΛ_θ
  have hΛθ_eq : ((nnvolume.prod diracLevyMeasure) (Set.Ioc (0 : ℝ≥0) θ ×ˢ Set.univ)).toNNReal =
      θ := by simp [Measure.prod_prod, nnvolume_Ioc, diracLevyMeasure_univ]
  rw [hΛθ_eq] at hlaw
  have hE_prob : P.real E = 1 - Real.exp (-(θ : ℝ)) := by
    have hEc : Eᶜ = (fun ω ↦ ⌊(N ω (Set.Ioc 0 θ ×ˢ Set.univ)).toNNReal⌋₊) ⁻¹' {0} := by
      ext ω; simp [E, Nat.one_le_iff_ne_zero]
    have hEc_real : P.real (Eᶜ) = Real.exp (-(θ : ℝ)) := by
      rw [hEc, Measure.real,
        ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0),
        hlaw.map_eq, ← Measure.real, poissonMeasure_real_singleton_zero θ]
    have hsum := measureReal_add_measureReal_compl (μ := P) hE_meas
    have huniv : P.real Set.univ = 1 := by simp [P, Measure.real]
    linarith
  have hlower : (1 / 4 : ℝ) * (1 - Real.exp (-(θ : ℝ))) ≤ ∫ ω, pureJumpCoord θ ω ^ 2 ∂P := by
    have h1 := integral_mono_ae ((integrable_const (1 / 4 : ℝ)).indicator hE_meas) hint_sq hE_ind
    rwa [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_comm, hE_prob] at h1
  have hexp_ge := one_sub_exp_neg_ge_half hθ_pos.le (by exact_mod_cast hθ_le1)
  have hθ_coe : (θ : ℝ) ≤ 1 / (16 * C₁) := min_le_right _ _
  have hC_le : C * (θ : ℝ) ^ 2 ≤ C₁ * (θ : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have hC1_le : C₁ * (θ : ℝ) ^ 2 ≤ (θ : ℝ) / 16 := by
    have h1 : C₁ * (θ : ℝ) ≤ 1 / 16 :=
      (mul_le_mul_of_nonneg_left hθ_coe hC1_pos.le).trans_eq (by field_simp [hC1_pos.ne'])
    nlinarith [θ.coe_nonneg]
  change (θ : ℝ) / 2 ≤ 1 - Real.exp (-(θ : ℝ)) at hexp_ge
  linarith [show (0 : ℝ) < (θ : ℝ) from hθ_pos]

end PureJumpBall

end Papers.arxiv_2606_18433
