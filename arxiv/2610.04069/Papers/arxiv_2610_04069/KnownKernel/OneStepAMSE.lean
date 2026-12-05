module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Romain Azaïs, Benoît Henry, Henri Péchoux,
"Mean squared error reduction of (plug-in) look-ahead estimators for Markov chains",
arXiv:2610.04069 (v1), https://arxiv.org/abs/2610.04069. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv-2610.04069/README.md.
-/

public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import Papers.arxiv_2610_04069.KnownKernel.CLTAndSummability

import PaperLib.Probability.CoveringHittingTimes.TailBounds
import PaperLib.Probability.MarkovChain.PositiveRecurrence
import PaperLib.Probability.MonteCarlo.Ergodicity
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Known-Kernel Look-Ahead Estimators: One-Step AMSE Reduction (Theorem 2.1, Part 1)

Formalizes Theorem 2.1, part 1 (`thm:monotone-amse`), of Section 2
(`sec-theory-known-kernel.tex`, lines 155–162) and its proof in Appendix 1
(`appendix1.tex`, lines 226–402) in `arXiv:2610.04069v1`:

* **Uniform boundedness of hitting times and centered Green function bridge**:
  `uniform_meanHittingTime_le`, `greenFn`, `greenFn_def`, `summable_greenFn`,
  `abs_greenFn_le_of_tvDist`, `exists_abs_greenFn_le`, and `greenFn_sub_eq_mul_meanHittingTime`.
* **Adjoint, Green function, and hitting-time decomposition**:
  `asymptoticVarPt_zero_sub_one_eq_hittingTime`, `adjoint_meanHittingTime_eq`,
  `asymptoticVarPt_zero_sub_one_eq_triple_tsum`, and `tsum_asymptoticVarPt_zero_sub_one_eq`.
* **Commute-time lower bound and one-step AMSE reduction**:
  `meanReturnTime_le_commuteTime_of_ne`, `one_le_weighted_commuteTime_of_ne`,
  `thm_2_1_one_step_amse`, and `asymptoticMSE_one_le_zero`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_04069

/-! ### 1. Uniform Hitting-Time Bounds and Centered Green Function Bridge -/

section UniformHittingAndGreen

variable {𝒳 : Type*} [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳]

private lemma tsum_singleton_measure (μ : Measure 𝒳) : ∑' x : 𝒳, μ {x} = μ univ := by
  conv_rhs => rw [← Measure.sum_smul_dirac μ]
  rw [Measure.sum_apply _ MeasurableSet.univ]
  exact (tsum_congr fun _ ↦ by simp).symm

private lemma summable_singleton_real' (μ : Measure 𝒳) [IsFiniteMeasure μ] :
    Summable fun x : 𝒳 ↦ μ.real {x} := by
  have h := ENNReal.summable_toReal (f := fun x : 𝒳 ↦ μ {x})
    (by rw [tsum_singleton_measure]; exact measure_ne_top μ univ)
  simpa only [Measure.real] using h

private lemma tsum_singleton_real_eq_one (μ : Measure 𝒳) [IsProbabilityMeasure μ] :
    ∑' x : 𝒳, μ.real {x} = 1 := by
  have h := ENNReal.tsum_toReal_eq (fun x : 𝒳 ↦ measure_ne_top μ {x})
  rw [tsum_singleton_measure, measure_univ, ENNReal.toReal_one] at h
  simpa only [Measure.real] using h.symm

omit [Countable 𝒳] in
/-- **Uniform finiteness and boundedness of mean hitting times**: under uniform ergodicity and
irreducibility with respect to counting measure, `P.meanHittingTime y x` is uniformly bounded over
all starting states `y : 𝒳` for every fixed target state `x : 𝒳`. -/
theorem uniform_meanHittingTime_le {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    [P.IsIrreducible Measure.count] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π) (x : 𝒳) :
    ∃ M : ℝ, ∀ y : 𝒳, P.meanHittingTime y x ≠ ⊤ ∧ (P.meanHittingTime y x).toReal ≤ M := by
  have hx_pos_en : 0 < π {x} := hπ.apply_singleton_pos_of_isIrreducible x
  have hx_pos : 0 < π.real {x} := ENNReal.toReal_pos hx_pos_en.ne' (measure_ne_top π {x})
  obtain ⟨C, _, ρ, hρ0, hρ1, htv⟩ := isUniformlyErgodic_iff_forall_dirac.mp hP
  have hlim : Tendsto (fun n : ℕ ↦ C * ρ ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C
  obtain ⟨N, hN⟩ := (tendsto_order.mp hlim).2 (π.real {x}) hx_pos |>.exists
  have hlow : ∀ y : 𝒳, ENNReal.ofReal (π.real {x} / 2) ≤ (P ^ N) y {x} := by
    intro y
    have hdiff : |((P ^ N) y).real {x} - π.real {x}| ≤ C * ρ ^ N / 2 :=
      (abs_measureReal_sub_le_tvDist_div_two (by simp) (measurableSet_singleton x)).trans
        (div_le_div_of_nonneg_right (htv N y) zero_le_two)
    have hreal : π.real {x} / 2 ≤ ((P ^ N) y).real {x} := by
      linarith [(abs_sub_le_iff.mp hdiff).2]
    calc ENNReal.ofReal (π.real {x} / 2)
        ≤ ENNReal.ofReal (((P ^ N) y).real {x}) := ENNReal.ofReal_le_ofReal hreal
      _ = (P ^ N) y {x} := ENNReal.ofReal_toReal (measure_ne_top _ _)
  have htail_le : P.maxHittingTail {x} (N + 1) ≤ 1 - ENNReal.ofReal (π.real {x} / 2) := by
    rw [Kernel.maxHittingTail_def]
    refine iSup_le fun y ↦ ?_
    have hsub : {ω : ℕ → 𝒳 |
          ((N + 1 : ℕ) : WithTop ℕ) ≤ hittingAfter (fun k ω ↦ ω k) {x} 0 ω} ⊆
        (fun ω : ℕ → 𝒳 ↦ ω N) ⁻¹' ({x} : Set 𝒳)ᶜ := fun ω hω hmem ↦ by
      have hhit : hittingAfter (fun k ω ↦ ω k) {x} 0 ω ≤ (N : WithTop ℕ) :=
        hittingAfter_le_of_mem (Nat.zero_le N) hmem
      have hle : N + 1 ≤ N := WithTop.coe_le_coe.mp (hω.trans hhit)
      omega
    calc markovChainLaw (Measure.dirac y) P
          {ω | ((N + 1 : ℕ) : WithTop ℕ) ≤ hittingAfter (fun k ω ↦ ω k) {x} 0 ω}
        ≤ markovChainLaw (Measure.dirac y) P ((fun ω : ℕ → 𝒳 ↦ ω N) ⁻¹' ({x} : Set 𝒳)ᶜ) :=
          measure_mono hsub
      _ = ((markovChainLaw (Measure.dirac y) P).map fun ω ↦ ω N) ({x} : Set 𝒳)ᶜ :=
          (Measure.map_apply (measurable_pi_apply N) (measurableSet_singleton x).compl).symm
      _ = ((P ^ N) y) ({x} : Set 𝒳)ᶜ := by
          rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (P ^ N).measurable]
      _ = 1 - (P ^ N) y {x} := prob_compl_eq_one_sub (measurableSet_singleton x)
      _ ≤ 1 - ENNReal.ofReal (π.real {x} / 2) := tsub_le_tsub_left (hlow y) 1
  have hlt_one : P.maxHittingTail {x} (N + 1) < 1 :=
    htail_le.trans_lt (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
      (ENNReal.ofReal_pos.mpr (half_pos hx_pos)).ne')
  have hsup_lt : (⨆ y : 𝒳, P.meanSetHittingTime {x} y) < ⊤ :=
    P.iSup_meanSetHittingTime_lt_top_of_maxHittingTail_lt_one (measurableSet_singleton x)
      (Nat.succ_pos N) hlt_one
  refine ⟨(⨆ y : 𝒳, P.meanSetHittingTime {x} y).toReal, fun y ↦ ?_⟩
  have hle_sup : P.meanHittingTime y x ≤ ⨆ z : 𝒳, P.meanSetHittingTime {x} z := by
    rw [Kernel.meanHittingTime_def]
    exact le_iSup (P.meanSetHittingTime {x}) y
  exact ⟨(hle_sup.trans_lt hsup_lt).ne, ENNReal.toReal_mono hsup_lt.ne hle_sup⟩

omit [Countable 𝒳] in
/-- **Centered Green function** `G(x | y) = ∑_{i=0}^∞ (P^i(x | y) - π(x))`. -/
def greenFn (P : Kernel 𝒳 𝒳) (π : Measure 𝒳) (x y : 𝒳) : ℝ :=
  ∑' i : ℕ, (lookAheadContrib P i x y - π.real {x})

omit [Countable 𝒳] [MeasurableSingletonClass 𝒳] in
/-- Definitional unfolding of `greenFn`. -/
theorem greenFn_def (P : Kernel 𝒳 𝒳) (π : Measure 𝒳) (x y : 𝒳) :
    greenFn P π x y = ∑' i : ℕ, (lookAheadContrib P i x y - π.real {x}) := by rfl

omit [Countable 𝒳] in
/-- Summability of the series defining `greenFn P π x y` under uniform ergodicity. -/
theorem summable_greenFn {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π) (x y : 𝒳) :
    Summable fun i : ℕ ↦ lookAheadContrib P i x y - π.real {x} := by
  obtain ⟨C, _, ρ, hρ0, hρ1, htv⟩ := isUniformlyErgodic_iff_forall_dirac.mp hP
  refine ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (C / 2)).of_norm_bounded fun i ↦ ?_
  rw [Real.norm_eq_abs, lookAheadContrib_def]
  exact (abs_measureReal_sub_le_tvDist_div_two (by simp) (measurableSet_singleton x)).trans
    (by linarith [htv i y])

omit [Countable 𝒳] in
/-- Uniform geometric bound `|greenFn P π x y| ≤ C / (1 - ρ)` from an explicit total-variation
convergence bound `tvDist ((P ^ n) y) π ≤ C * ρ ^ n`. -/
theorem abs_greenFn_le_of_tvDist {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] {C ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (htv : ∀ (n : ℕ) (y : 𝒳), tvDist ((P ^ n) y) π ≤ C * ρ ^ n) (x y : 𝒳) :
    |greenFn P π x y| ≤ C / (1 - ρ) := by
  have hterm (i : ℕ) : |lookAheadContrib P i x y - π.real {x}| ≤ C * ρ ^ i := by
    rw [lookAheadContrib_def]
    exact (abs_measureReal_sub_le_tvDist (measurableSet_singleton x)).trans (htv i y)
  have hgeom : Summable fun i : ℕ ↦ C * ρ ^ i := (summable_geometric_of_lt_one hρ0 hρ1).mul_left C
  have hs : Summable fun i : ℕ ↦ lookAheadContrib P i x y - π.real {x} :=
    hgeom.of_norm_bounded fun i ↦ by simpa only [Real.norm_eq_abs] using hterm i
  calc |greenFn P π x y|
      = ‖∑' i : ℕ, (lookAheadContrib P i x y - π.real {x})‖ := by rw [greenFn_def, Real.norm_eq_abs]
    _ ≤ ∑' i : ℕ, ‖lookAheadContrib P i x y - π.real {x}‖ := norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' i : ℕ, C * ρ ^ i :=
        hs.norm.tsum_le_tsum (fun i ↦ by simpa only [Real.norm_eq_abs] using hterm i) hgeom
    _ = C / (1 - ρ) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]

omit [Countable 𝒳] in
/-- Existence of a uniform bound `B ≥ 0` on `|greenFn P π x y|` across all `x, y : 𝒳`. -/
theorem exists_abs_greenFn_le {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π) :
    ∃ B ≥ (0 : ℝ), ∀ x y : 𝒳, |greenFn P π x y| ≤ B := by
  obtain ⟨C, hC, ρ, hρ0, hρ1, htv⟩ := isUniformlyErgodic_iff_forall_dirac.mp hP
  exact ⟨C / (1 - ρ), div_nonneg hC.le (sub_pos.mpr hρ1).le,
    fun x y ↦ abs_greenFn_le_of_tvDist hρ0 hρ1 htv x y⟩

omit [Countable 𝒳] in
private lemma greenFn_eq_poissonSolution_indicator (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) (x y : 𝒳) :
    greenFn P π x y = P.poissonSolution π (({x} : Set 𝒳).indicator 1) y := by
  rw [greenFn_def, Kernel.poissonSolution_apply]
  refine tsum_congr fun i ↦ ?_
  have hmeas : Measurable (({x} : Set 𝒳).indicator (1 : 𝒳 → ℝ)) :=
    measurable_const.indicator (measurableSet_singleton x)
  have hint : Integrable (({x} : Set 𝒳).indicator (1 : 𝒳 → ℝ)) ((P ^ i) y) :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (.of_forall fun z ↦ by
      by_cases hz : z = x <;> simp [hz])
  rw [Kernel.integralOp_apply, integral_sub hint (integrable_const _),
    integral_indicator_one (measurableSet_singleton x),
    integral_indicator_one (measurableSet_singleton x),
    integral_const, probReal_univ, one_smul, lookAheadContrib_def]

private lemma mul_meanHittingTime_sub_integralOp {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    [P.IsIrreducible Measure.count] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π) (x z : 𝒳) :
    let u : 𝒳 → ℝ := fun t ↦ π.real {x} * (P.meanHittingTime t x).toReal
    u z - P.integralOp u z = π.real {x} - ({x} : Set 𝒳).indicator (1 : 𝒳 → ℝ) z := by
  intro u
  obtain ⟨M, hM⟩ := uniform_meanHittingTime_le hP hπ x
  have hmean_int :
      ∫ t, (P.meanHittingTime t x).toReal ∂(P z) = (∫⁻ t, P.meanHittingTime t x ∂(P z)).toReal := by
    have h_int : Integrable (fun t : 𝒳 ↦ (P.meanHittingTime t x).toReal) (P z) :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (max M 0)
        (.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact (hM t).2.trans (le_max_left M 0))
    have h_ofReal := ofReal_integral_eq_lintegral_ofReal h_int
      (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    have h_congr : ∫⁻ t, ENNReal.ofReal (P.meanHittingTime t x).toReal ∂(P z) =
        ∫⁻ t, P.meanHittingTime t x ∂(P z) :=
      lintegral_congr fun t ↦ ENNReal.ofReal_toReal (hM t).1
    rw [h_congr] at h_ofReal
    have hto := congrArg ENNReal.toReal h_ofReal
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)] at hto
  have hlint_ne_top : (∫⁻ t, P.meanHittingTime t x ∂(P z)) ≠ ⊤ := by
    have hle : ∫⁻ t, P.meanHittingTime t x ∂(P z) ≤ ENNReal.ofReal (max M 0) := by
      calc ∫⁻ t, P.meanHittingTime t x ∂(P z)
          ≤ ∫⁻ _ : 𝒳, ENNReal.ofReal (max M 0) ∂(P z) := lintegral_mono fun t ↦ by
            rw [← ENNReal.ofReal_toReal (hM t).1]
            exact ENNReal.ofReal_le_ofReal ((hM t).2.trans (le_max_left M 0))
        _ = ENNReal.ofReal (max M 0) := by simp
    exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hPu : P.integralOp u z = π.real {x} * (∫⁻ t, P.meanHittingTime t x ∂(P z)).toReal := by
    rw [Kernel.integralOp_apply]
    dsimp only [u]
    rw [integral_const_mul, hmean_int]
  by_cases hzx : z = x
  · subst hzx
    have hux : u z = 0 := by simp [u]
    have hx_pos : 0 < π.real {z} :=
      ENNReal.toReal_pos (hπ.apply_singleton_pos_of_isIrreducible z).ne' (measure_ne_top π {z})
    have hret := P.meanReturnTime_eq_one_add_lintegral_meanHittingTime z
    rw [hπ.meanReturnTime_eq_inv_apply_singleton z] at hret
    have hret_real := congrArg ENNReal.toReal hret
    rw [ENNReal.toReal_inv, ENNReal.toReal_add ENNReal.one_ne_top hlint_ne_top,
      ENNReal.toReal_one] at hret_real
    change (π.real {z})⁻¹ = _ at hret_real
    have hl_eq : (∫⁻ t, P.meanHittingTime t z ∂(P z)).toReal = (π.real {z})⁻¹ - 1 := by linarith
    rw [hux, hPu, hl_eq, Set.indicator_of_mem (Set.mem_singleton z), Pi.one_apply, mul_sub,
      mul_inv_cancel₀ hx_pos.ne', mul_one]
    ring
  · have hhit := P.meanSetHittingTime_eq_one_add_lintegral (measurableSet_singleton x)
      (Set.mem_singleton_iff.not.mpr hzx)
    simp_rw [← Kernel.meanHittingTime_def] at hhit
    have hhit_real := congrArg ENNReal.toReal hhit
    rw [ENNReal.toReal_add ENNReal.one_ne_top hlint_ne_top, ENNReal.toReal_one] at hhit_real
    rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hzx), sub_zero, hPu]
    dsimp only [u]
    rw [hhit_real]
    ring

/-- **Green function / hitting-time bridge**: for all states `x, y : 𝒳`,
`G(x | x) - G(x | y) = π(x) * m_{y → x}`. -/
theorem greenFn_sub_eq_mul_meanHittingTime {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    [P.IsIrreducible Measure.count] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π) (x y : 𝒳) :
    greenFn P π x x - greenFn P π x y = π.real {x} * (P.meanHittingTime y x).toReal := by
  obtain ⟨M, hM⟩ := uniform_meanHittingTime_le hP hπ x
  obtain ⟨B, hB0, hB⟩ := exists_abs_greenFn_le hP
  obtain ⟨n₀, ε, ν, hn₀, hε, _, hD⟩ := hP.exists_isDoeblinMinorized
  let u : 𝒳 → ℝ := fun z ↦ π.real {x} * (P.meanHittingTime z x).toReal
  let v : 𝒳 → ℝ := fun z ↦ -greenFn P π x z
  have hu_bdd (z : 𝒳) : |u z| ≤ π.real {x} * max M 0 := by
    rw [abs_mul, abs_of_nonneg measureReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left ((hM z).2.trans (le_max_left M 0)) measureReal_nonneg
  have hv_bdd (z : 𝒳) : |v z| ≤ B := by simpa only [v, abs_neg] using hB x z
  have hv_pois (z : 𝒳) :
      v z - P.integralOp v z = π.real {x} - ({x} : Set 𝒳).indicator (1 : 𝒳 → ℝ) z := by
    let fx : 𝒳 → ℝ := ({x} : Set 𝒳).indicator 1
    have hfx_meas : Measurable fx := measurable_const.indicator (measurableSet_singleton x)
    have hpois := Kernel.poissonSolution_sub_integralOp hD hn₀ hε hπ hfx_meas (M := 1)
      (fun t ↦ by by_cases ht : t = x <;> simp [fx, ht]) z
    rw [integral_indicator_one (measurableSet_singleton x)] at hpois
    have hvg : v z = -P.poissonSolution π fx z := by
      dsimp only [v]
      rw [greenFn_eq_poissonSolution_indicator]
    have hPvg : P.integralOp v z = -P.integralOp (P.poissonSolution π fx) z := by
      rw [Kernel.integralOp_apply, Kernel.integralOp_apply, ← integral_neg]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [v]
      rw [greenFn_eq_poissonSolution_indicator]
    rw [hvg, hPvg]
    linarith
  let w : 𝒳 → ℝ := fun z ↦ u z - v z
  let Mw : ℝ := π.real {x} * max M 0 + B
  have hMw : 0 ≤ Mw := add_nonneg (mul_nonneg measureReal_nonneg (le_max_right M 0)) hB0
  have hw_meas : Measurable w := measurable_of_countable w
  have hw_bdd (z : 𝒳) : |w z| ≤ Mw := (abs_sub _ _).trans (add_le_add (hu_bdd z) (hv_bdd z))
  have hw_harm (z : 𝒳) : w z = P.integralOp w z := by
    have hu_int : Integrable u (P z) :=
      Integrable.of_bound (measurable_of_countable u).aestronglyMeasurable _
        (.of_forall fun t ↦ by simpa only [Real.norm_eq_abs] using hu_bdd t)
    have hv_int : Integrable v (P z) :=
      Integrable.of_bound (measurable_of_countable v).aestronglyMeasurable B
        (.of_forall fun t ↦ by simpa only [Real.norm_eq_abs] using hv_bdd t)
    have hsub : P.integralOp w z = P.integralOp u z - P.integralOp v z :=
      Kernel.integralOp_sub hu_int hv_int
    dsimp only [w]
    linarith [mul_meanHittingTime_sub_integralOp hP hπ x z, hv_pois z]
  have hw_pow (n : ℕ) (z : 𝒳) : w z = (P ^ n).integralOp w z := by
    induction n generalizing z with
    | zero => exact (Kernel.integralOp_pow_zero P hw_meas z).symm
    | succ n ih =>
      rw [Kernel.integralOp_pow_succ P hw_meas hw_bdd n z]
      have heq : (P ^ n).integralOp w = w := funext fun t ↦ (ih t).symm
      rw [heq, ← hw_harm z]
  obtain ⟨C, _, ρ, hρ0, hρ1, htv⟩ := isUniformlyErgodic_iff_forall_dirac.mp hP
  have hlim : Tendsto (fun n : ℕ ↦ Mw * (C * ρ ^ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C).const_mul Mw
  have hw_const (z : 𝒳) : w z = ∫ t, w t ∂π := by
    have hbd (n : ℕ) : |w z - ∫ t, w t ∂π| ≤ Mw * (C * ρ ^ n) := by
      rw [hw_pow n z, Kernel.integralOp_apply]
      exact (abs_integral_sub_integral_le_mul_tvDist hw_meas hw_bdd).trans
        (mul_le_mul_of_nonneg_left (htv n z) hMw)
    have hle0 : |w z - ∫ t, w t ∂π| ≤ 0 := ge_of_tendsto hlim (.of_forall fun n ↦ hbd n)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
  have hxy : w y = w x := (hw_const y).trans (hw_const x).symm
  dsimp only [w, u, v] at hxy
  rw [P.meanHittingTime_self x, ENNReal.toReal_zero, mul_zero, zero_sub, sub_neg_eq_add] at hxy
  linarith

end UniformHittingAndGreen

/-! ### 2. Adjoint / Green / Hitting-Time Algebraic Decomposition -/

section AlgebraicDecomposition

variable {𝒳 : Type*} [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳]

omit [Countable 𝒳] in
private lemma lookAheadContrib_zero_self (P : Kernel 𝒳 𝒳) (x : 𝒳) :
    lookAheadContrib P 0 x x = 1 := by
  rw [lookAheadContrib_def, pow_zero, Kernel.one_def, Kernel.id_apply, Measure.real,
    Measure.dirac_apply' x (measurableSet_singleton x), Set.indicator_of_mem (Set.mem_singleton x),
    Pi.one_apply, ENNReal.toReal_one]

omit [Countable 𝒳] in
private lemma lookAheadContrib_zero_of_ne (P : Kernel 𝒳 𝒳) {x y : 𝒳} (hyx : y ≠ x) :
    lookAheadContrib P 0 x y = 0 := by
  rw [lookAheadContrib_def, pow_zero, Kernel.one_def, Kernel.id_apply, Measure.real,
    Measure.dirac_apply' y (measurableSet_singleton x),
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hyx), ENNReal.toReal_zero]

private lemma summable_pi_mul_lookAheadContrib {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (k : ℕ) (x : 𝒳) {φ : 𝒳 → ℝ} {B : ℝ}
    (hφ : ∀ y : 𝒳, |φ y| ≤ B) :
    Summable fun y : 𝒳 ↦ π.real {y} * lookAheadContrib P k x y * φ y := by
  refine ((summable_singleton_real' π).mul_right (max B 0)).of_norm_bounded fun y ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
    abs_of_nonneg (lookAheadContrib_nonneg P k x y)]
  exact mul_le_mul (mul_le_of_le_one_right measureReal_nonneg (lookAheadContrib_le_one P k x y))
    ((hφ y).trans (le_max_left B 0)) (abs_nonneg _) measureReal_nonneg

private lemma tsum_pi_mul_lookAheadContrib {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) (k : ℕ) (x : 𝒳) :
    ∑' y : 𝒳, π.real {y} * lookAheadContrib P k x y = π.real {x} := by
  have h1 := integral_lookAheadContrib_eq hπ k x
  have hint : Integrable (lookAheadContrib P k x) π :=
    Integrable.of_bound (measurable_lookAheadContrib P k x).aestronglyMeasurable 1
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (lookAheadContrib_nonneg P k x y)]
        exact lookAheadContrib_le_one P k x y)
  rw [integral_countable hint] at h1
  simpa only [smul_eq_mul] using h1

omit [Countable 𝒳] in
private lemma tsum_shift_greenFn_diff {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π) (x y : 𝒳) :
    ∑' i : ℕ, (lookAheadContrib P (i + 1) x x - lookAheadContrib P (i + 2) x y) =
      (greenFn P π x x - greenFn P π x y) -
        (lookAheadContrib P 0 x x - lookAheadContrib P 0 x y) +
        (lookAheadContrib P 1 x y - π.real {x}) := by
  have hsx := summable_greenFn hP x x
  have hsy := summable_greenFn hP x y
  have hsx1 : Summable fun i : ℕ ↦ lookAheadContrib P (i + 1) x x - π.real {x} :=
    hsx.comp_injective Nat.succ_injective
  have hsy2 : Summable fun i : ℕ ↦ lookAheadContrib P (i + 2) x y - π.real {x} :=
    hsy.comp_injective fun _ _ h ↦ by omega
  have hgx1 : ∑' i : ℕ, (lookAheadContrib P (i + 1) x x - π.real {x}) =
      greenFn P π x x - (lookAheadContrib P 0 x x - π.real {x}) := by
    rw [greenFn_def, hsx.tsum_eq_zero_add]
    ring
  have hgy1 : ∑' i : ℕ, (lookAheadContrib P (i + 1) x y - π.real {x}) =
      greenFn P π x y - (lookAheadContrib P 0 x y - π.real {x}) := by
    rw [greenFn_def, hsy.tsum_eq_zero_add]
    ring
  have hgy2 : ∑' i : ℕ, (lookAheadContrib P (i + 2) x y - π.real {x}) =
      greenFn P π x y - (lookAheadContrib P 0 x y - π.real {x}) -
        (lookAheadContrib P 1 x y - π.real {x}) := by
    have hs1 : Summable fun i : ℕ ↦ lookAheadContrib P (i + 1) x y - π.real {x} :=
      hsy.comp_injective Nat.succ_injective
    rw [hs1.tsum_eq_zero_add] at hgy1
    linarith
  have hrew : (fun i : ℕ ↦ lookAheadContrib P (i + 1) x x - lookAheadContrib P (i + 2) x y) =
      fun i : ℕ ↦ (lookAheadContrib P (i + 1) x x - π.real {x}) -
        (lookAheadContrib P (i + 2) x y - π.real {x}) := by
    ext i; ring
  rw [hrew, hsx1.tsum_sub hsy2, hgx1, hgy2]
  ring

private lemma t2_lag_diff {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) (x : 𝒳) (i : ℕ) :
    ptLagCov P π 0 (i + 1) x - ptLagCov P π 1 (i + 1) x =
      ∑' y : 𝒳, π.real {y} * lookAheadContrib P 1 x y *
        (lookAheadContrib P (i + 1) x x - lookAheadContrib P (i + 2) x y) := by
  have hp0 : ptLagCov P π 0 (i + 1) x =
      π.real {x} * lookAheadContrib P (i + 1) x x - π.real {x} ^ 2 := by
    rw [ptLagCov_eq_tsum_sub hπ 0 (i + 1) x, add_zero,
      tsum_eq_single x fun y hy ↦ by rw [lookAheadContrib_zero_of_ne P hy, mul_zero, zero_mul]]
    rw [lookAheadContrib_zero_self, mul_one]
  have hp1 : ptLagCov P π 1 (i + 1) x =
      (∑' y : 𝒳, π.real {y} * lookAheadContrib P 1 x y * lookAheadContrib P (i + 2) x y) -
        π.real {x} ^ 2 := by
    rw [ptLagCov_eq_tsum_sub hπ 1 (i + 1) x, show i + 1 + 1 = i + 2 by omega]
  have hsA : Summable fun y : 𝒳 ↦
      π.real {y} * lookAheadContrib P 1 x y * lookAheadContrib P (i + 1) x x :=
    summable_pi_mul_lookAheadContrib 1 x (B := 1) fun _ ↦ by
      rw [abs_of_nonneg (lookAheadContrib_nonneg _ _ _ _)]; exact lookAheadContrib_le_one _ _ _ _
  have hsB : Summable fun y : 𝒳 ↦
      π.real {y} * lookAheadContrib P 1 x y * lookAheadContrib P (i + 2) x y :=
    summable_pi_mul_lookAheadContrib 1 x (B := 1) fun _ ↦ by
      rw [abs_of_nonneg (lookAheadContrib_nonneg _ _ _ _)]; exact lookAheadContrib_le_one _ _ _ _
  have hA : ∑' y : 𝒳, π.real {y} * lookAheadContrib P 1 x y * lookAheadContrib P (i + 1) x x =
      π.real {x} * lookAheadContrib P (i + 1) x x := by
    rw [tsum_mul_right, tsum_pi_mul_lookAheadContrib hπ 1 x]
  rw [hp0, hp1, sub_sub_sub_cancel_right, ← hA, ← hsA.tsum_sub hsB]
  exact tsum_congr fun y ↦ (mul_sub _ _ _).symm

private lemma t2_tsum_comm {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    [P.IsIrreducible Measure.count] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π) (x : 𝒳) :
    ∑' i : ℕ, ∑' y : 𝒳, π.real {y} * lookAheadContrib P 1 x y *
        (lookAheadContrib P (i + 1) x x - lookAheadContrib P (i + 2) x y) =
      ∑' y : 𝒳, π.real {y} * lookAheadContrib P 1 x y *
        ((π.real {x} * (P.meanHittingTime y x).toReal) -
          (lookAheadContrib P 0 x x - lookAheadContrib P 0 x y) +
          (lookAheadContrib P 1 x y - π.real {x})) := by
  obtain ⟨C, hC, ρ, hρ0, hρ1, htv⟩ := isUniformlyErgodic_iff_forall_dirac.mp hP
  let F : ℕ → 𝒳 → ℝ := fun i y ↦
    π.real {y} * lookAheadContrib P 1 x y *
      (lookAheadContrib P (i + 1) x x - lookAheadContrib P (i + 2) x y)
  have hF_bd (i : ℕ) (y : 𝒳) : |F i y| ≤ π.real {y} * (2 * C * ρ ^ (i + 1)) := by
    have hdiff_bd : |lookAheadContrib P (i + 1) x x - lookAheadContrib P (i + 2) x y| ≤
        2 * C * ρ ^ (i + 1) := by
      have h1 : |lookAheadContrib P (i + 1) x x - π.real {x}| ≤ C * ρ ^ (i + 1) := by
        rw [lookAheadContrib_def]
        exact (abs_measureReal_sub_le_tvDist (measurableSet_singleton x)).trans (htv (i + 1) x)
      have h2 : |lookAheadContrib P (i + 2) x y - π.real {x}| ≤ C * ρ ^ (i + 2) := by
        rw [lookAheadContrib_def]
        exact (abs_measureReal_sub_le_tvDist (measurableSet_singleton x)).trans (htv (i + 2) y)
      have h3 : C * ρ ^ (i + 2) ≤ C * ρ ^ (i + 1) := by
        rw [pow_succ ρ (i + 1)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (pow_nonneg hρ0 (i + 1)) hρ1.le) hC.le
      calc |lookAheadContrib P (i + 1) x x - lookAheadContrib P (i + 2) x y|
          = |(lookAheadContrib P (i + 1) x x - π.real {x}) -
              (lookAheadContrib P (i + 2) x y - π.real {x})| := by ring_nf
        _ ≤ |lookAheadContrib P (i + 1) x x - π.real {x}| +
              |lookAheadContrib P (i + 2) x y - π.real {x}| := abs_sub _ _
        _ ≤ 2 * C * ρ ^ (i + 1) := by linarith
    rw [abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
      abs_of_nonneg (lookAheadContrib_nonneg P 1 x y)]
    exact mul_le_mul (mul_le_of_le_one_right measureReal_nonneg (lookAheadContrib_le_one P 1 x y))
      hdiff_bd (abs_nonneg _) measureReal_nonneg
  have hF_abs_row (i : ℕ) : Summable fun y : 𝒳 ↦ |F i y| :=
    ((summable_singleton_real' π).mul_right (2 * C * ρ ^ (i + 1))).of_nonneg_of_le
      (fun _ ↦ abs_nonneg _) (hF_bd i)
  have hF_abs_outer : Summable fun i : ℕ ↦ ∑' y : 𝒳, |F i y| := by
    have hgeom : Summable fun i : ℕ ↦ 2 * C * ρ ^ (i + 1) :=
      ((summable_geometric_of_lt_one hρ0 hρ1).comp_injective Nat.succ_injective).mul_left (2 * C)
    refine hgeom.of_nonneg_of_le (fun i ↦ tsum_nonneg fun _ ↦ abs_nonneg _) fun i ↦ ?_
    refine ((hF_abs_row i).tsum_le_tsum (hF_bd i)
      ((summable_singleton_real' π).mul_right _)).trans_eq ?_
    rw [tsum_mul_right, tsum_singleton_real_eq_one π, one_mul]
  have hF_abs_prod : Summable fun p : ℕ × 𝒳 ↦ |F p.1 p.2| :=
    (summable_prod_of_nonneg (f := fun p : ℕ × 𝒳 ↦ |F p.1 p.2|)
      (fun _ ↦ abs_nonneg _)).mpr ⟨hF_abs_row, hF_abs_outer⟩
  have hF_prod : Summable (Function.uncurry F) := hF_abs_prod.of_abs
  have hcomm : (∑' i : ℕ, ∑' y : 𝒳, F i y) = ∑' y : 𝒳, ∑' i : ℕ, F i y :=
    (hF_prod.tsum_comm' (fun i ↦ hF_prod.prod_factor i)
      (fun y ↦ hF_prod.prod_symm.prod_factor y)).symm
  calc (∑' i : ℕ, ∑' y : 𝒳, π.real {y} * lookAheadContrib P 1 x y *
          (lookAheadContrib P (i + 1) x x - lookAheadContrib P (i + 2) x y))
      = ∑' i : ℕ, ∑' y : 𝒳, F i y := rfl
    _ = ∑' y : 𝒳, ∑' i : ℕ, F i y := hcomm
    _ = ∑' y : 𝒳, π.real {y} * lookAheadContrib P 1 x y *
          ((π.real {x} * (P.meanHittingTime y x).toReal) -
            (lookAheadContrib P 0 x x - lookAheadContrib P 0 x y) +
            (lookAheadContrib P 1 x y - π.real {x})) := by
        refine tsum_congr fun y ↦ ?_
        dsimp only [F]
        rw [tsum_mul_left, tsum_shift_greenFn_diff hP x y,
          greenFn_sub_eq_mul_meanHittingTime hP hπ x y]

private lemma t2_sum_eq_hittingTime {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    [P.IsIrreducible Measure.count] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π) (x : 𝒳) :
    ∑' i : ℕ, (ptLagCov P π 0 (i + 1) x - ptLagCov P π 1 (i + 1) x) =
      (∑' y : 𝒳, π.real {y} * π.real {x} * lookAheadContrib P 1 x y *
          (P.meanHittingTime y x).toReal) -
        (π.real {x} - π.real {x} * lookAheadContrib P 1 x x) +
        ((∑' y : 𝒳, π.real {y} * lookAheadContrib P 1 x y ^ 2) - π.real {x} ^ 2) := by
  simp_rw [t2_lag_diff hπ x]
  rw [t2_tsum_comm hP hπ x]
  obtain ⟨M, hM⟩ := uniform_meanHittingTime_le hP hπ x
  have hs1 : Summable fun y : 𝒳 ↦
      π.real {y} * lookAheadContrib P 1 x y * (π.real {x} * (P.meanHittingTime y x).toReal) :=
    summable_pi_mul_lookAheadContrib 1 x (B := π.real {x} * max M 0) fun y ↦ by
      rw [abs_of_nonneg (mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg)]
      exact mul_le_mul_of_nonneg_left ((hM y).2.trans (le_max_left M 0)) measureReal_nonneg
  have hs2 : Summable fun y : 𝒳 ↦
      π.real {y} * lookAheadContrib P 1 x y *
        (lookAheadContrib P 0 x x - lookAheadContrib P 0 x y) :=
    summable_pi_mul_lookAheadContrib 1 x (B := 2) fun y ↦
      (abs_sub _ _).trans (by
        rw [abs_of_nonneg (lookAheadContrib_nonneg _ _ _ _),
          abs_of_nonneg (lookAheadContrib_nonneg _ _ _ _)]
        linarith [lookAheadContrib_le_one P 0 x x, lookAheadContrib_le_one P 0 x y])
  have hs3 : Summable fun y : 𝒳 ↦
      π.real {y} * lookAheadContrib P 1 x y * (lookAheadContrib P 1 x y - π.real {x}) :=
    summable_pi_mul_lookAheadContrib 1 x (B := 2) fun y ↦
      (abs_sub _ _).trans (by
        rw [abs_of_nonneg (lookAheadContrib_nonneg _ _ _ _), abs_of_nonneg measureReal_nonneg]
        linarith [lookAheadContrib_le_one P 1 x y, (measureReal_le_one : π.real {x} ≤ 1)])
  have hsplit : (fun y : 𝒳 ↦ π.real {y} * lookAheadContrib P 1 x y *
        (π.real {x} * (P.meanHittingTime y x).toReal -
          (lookAheadContrib P 0 x x - lookAheadContrib P 0 x y) +
          (lookAheadContrib P 1 x y - π.real {x}))) =
      fun y : 𝒳 ↦
        (π.real {y} * lookAheadContrib P 1 x y * (π.real {x} * (P.meanHittingTime y x).toReal) -
          π.real {y} * lookAheadContrib P 1 x y *
            (lookAheadContrib P 0 x x - lookAheadContrib P 0 x y)) +
          π.real {y} * lookAheadContrib P 1 x y * (lookAheadContrib P 1 x y - π.real {x}) := by
    ext y; ring
  rw [hsplit, (hs1.sub hs2).tsum_add hs3, hs1.tsum_sub hs2]
  have ht1 : (∑' y : 𝒳, π.real {y} * lookAheadContrib P 1 x y *
        (π.real {x} * (P.meanHittingTime y x).toReal)) =
      ∑' y : 𝒳, π.real {y} * π.real {x} * lookAheadContrib P 1 x y *
        (P.meanHittingTime y x).toReal := tsum_congr fun y ↦ by ring
  have ht2 : (∑' y : 𝒳, π.real {y} * lookAheadContrib P 1 x y *
        (lookAheadContrib P 0 x x - lookAheadContrib P 0 x y)) =
      π.real {x} - π.real {x} * lookAheadContrib P 1 x x := by
    have hs2a : Summable fun y : 𝒳 ↦
        π.real {y} * lookAheadContrib P 1 x y * lookAheadContrib P 0 x x :=
      summable_pi_mul_lookAheadContrib 1 x (B := 1) fun _ ↦ by
        rw [abs_of_nonneg (lookAheadContrib_nonneg _ _ _ _)]; exact lookAheadContrib_le_one _ _ _ _
    have hs2b : Summable fun y : 𝒳 ↦
        π.real {y} * lookAheadContrib P 1 x y * lookAheadContrib P 0 x y :=
      summable_pi_mul_lookAheadContrib 1 x (B := 1) fun _ ↦ by
        rw [abs_of_nonneg (lookAheadContrib_nonneg _ _ _ _)]; exact lookAheadContrib_le_one _ _ _ _
    simp_rw [mul_sub]
    rw [hs2a.tsum_sub hs2b, tsum_mul_right, tsum_pi_mul_lookAheadContrib hπ 1 x]
    have h0x : lookAheadContrib P 0 x x = 1 := lookAheadContrib_zero_self P x
    have h0b : ∑' y : 𝒳, π.real {y} * lookAheadContrib P 1 x y * lookAheadContrib P 0 x y =
        π.real {x} * lookAheadContrib P 1 x x := by
      rw [tsum_eq_single x fun y hy ↦ by rw [lookAheadContrib_zero_of_ne P hy, mul_zero],
        lookAheadContrib_zero_self, mul_one]
    rw [h0x, mul_one, h0b]
  have ht3 : (∑' y : 𝒳, π.real {y} * lookAheadContrib P 1 x y *
        (lookAheadContrib P 1 x y - π.real {x})) =
      (∑' y : 𝒳, π.real {y} * lookAheadContrib P 1 x y ^ 2) - π.real {x} ^ 2 := by
    have hs3a : Summable fun y : 𝒳 ↦ π.real {y} * lookAheadContrib P 1 x y ^ 2 :=
      (summable_pi_mul_lookAheadContrib 1 x (φ := fun y ↦ lookAheadContrib P 1 x y) (B := 1)
        fun y ↦ by
          rw [abs_of_nonneg (lookAheadContrib_nonneg P 1 x y)]
          exact lookAheadContrib_le_one P 1 x y).congr fun y ↦ by ring
    have hs3b : Summable fun y : 𝒳 ↦ π.real {y} * lookAheadContrib P 1 x y * π.real {x} :=
      summable_pi_mul_lookAheadContrib 1 x (B := 1) fun _ ↦ by
        rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    have hsub3 : (fun y : 𝒳 ↦
          π.real {y} * lookAheadContrib P 1 x y * (lookAheadContrib P 1 x y - π.real {x})) =
        fun y : 𝒳 ↦ π.real {y} * lookAheadContrib P 1 x y ^ 2 -
          π.real {y} * lookAheadContrib P 1 x y * π.real {x} := by ext y; ring
    rw [hsub3, hs3a.tsum_sub hs3b, tsum_mul_right, tsum_pi_mul_lookAheadContrib hπ 1 x, sq]
  rw [ht1, ht2, ht3]

/-- **Pointwise variance difference via hitting times**: for every state `x : 𝒳`,
`σ₀²(x) - σ₁²(x) = ∑_y π(y) P(x|y)² - π(x) + 2 π(x) P(x|x) - 2 π(x)²`
`+ 2 ∑_y π(y) π(x) P(x|y) m_{y → x}`. -/
theorem asymptoticVarPt_zero_sub_one_eq_hittingTime {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    [P.IsIrreducible Measure.count] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π) (x : 𝒳) :
    asymptoticVarPt P π 0 x - asymptoticVarPt P π 1 x =
      (∑' y : 𝒳, π.real {y} * lookAheadContrib P 1 x y ^ 2) - π.real {x} +
        2 * π.real {x} * lookAheadContrib P 1 x x - 2 * π.real {x} ^ 2 +
        2 * ∑' y : 𝒳, π.real {y} * π.real {x} * lookAheadContrib P 1 x y *
          (P.meanHittingTime y x).toReal := by
  have h0 : ∑' y : 𝒳, π.real {y} * lookAheadContrib P 0 x y ^ 2 = π.real {x} := by
    rw [tsum_eq_single x fun y hy ↦ by
      rw [lookAheadContrib_zero_of_ne P hy, zero_pow two_ne_zero, mul_zero],
      lookAheadContrib_zero_self, one_pow, mul_one]
  have hsub_sum :
      (∑' i : ℕ, ptLagCov P π 0 (i + 1) x) - ∑' i : ℕ, ptLagCov P π 1 (i + 1) x =
        ∑' i : ℕ, (ptLagCov P π 0 (i + 1) x - ptLagCov P π 1 (i + 1) x) :=
    ((summable_ptLagCov_nat_apply hP 0 x).tsum_sub (summable_ptLagCov_nat_apply hP 1 x)).symm
  calc asymptoticVarPt P π 0 x - asymptoticVarPt P π 1 x
      = (ptLagCov P π 0 0 x - ptLagCov P π 1 0 x) +
          2 * ((∑' i : ℕ, ptLagCov P π 0 (i + 1) x) - ∑' i : ℕ, ptLagCov P π 1 (i + 1) x) := by
        rw [asymptoticVarPt_eq_ptLagCov hπ 0 x, asymptoticVarPt_eq_ptLagCov hπ 1 x]; ring
    _ = (π.real {x} - ∑' y : 𝒳, π.real {y} * lookAheadContrib P 1 x y ^ 2) +
          2 * ∑' i : ℕ, (ptLagCov P π 0 (i + 1) x - ptLagCov P π 1 (i + 1) x) := by
        rw [ptLagCov_zero hπ 0 x, ptLagCov_zero hπ 1 x, h0, hsub_sum]; ring
    _ = (∑' y : 𝒳, π.real {y} * lookAheadContrib P 1 x y ^ 2) - π.real {x} +
          2 * π.real {x} * lookAheadContrib P 1 x x - 2 * π.real {x} ^ 2 +
          2 * ∑' y : 𝒳, π.real {y} * π.real {x} * lookAheadContrib P 1 x y *
            (P.meanHittingTime y x).toReal := by
        rw [t2_sum_eq_hittingTime hP hπ x]; ring

private lemma summable_triple_lookAheadContrib {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] :
    Summable (fun t : (𝒳 × 𝒳) × 𝒳 ↦
      π.real {t.2} * lookAheadContrib P 1 t.1.1 t.2 * lookAheadContrib P 1 t.1.2 t.2) ∧
      ∑' t : (𝒳 × 𝒳) × 𝒳,
        π.real {t.2} * lookAheadContrib P 1 t.1.1 t.2 * lookAheadContrib P 1 t.1.2 t.2 = 1 := by
  let g : 𝒳 → 𝒳 × 𝒳 → ℝ := fun z p ↦
    π.real {z} * lookAheadContrib P 1 p.1 z * lookAheadContrib P 1 p.2 z
  have hg_nn : ∀ t : 𝒳 × (𝒳 × 𝒳), 0 ≤ g t.1 t.2 := fun t ↦
    mul_nonneg (mul_nonneg measureReal_nonneg (lookAheadContrib_nonneg _ _ _ _))
      (lookAheadContrib_nonneg _ _ _ _)
  have hrow (z : 𝒳) (x : 𝒳) : Summable fun y : 𝒳 ↦ g z (x, y) := by
    have h := (summable_singleton_real' (P z)).mul_left (π.real {z} * lookAheadContrib P 1 x z)
    exact h.congr fun y ↦ by dsimp only [g]; simp_rw [lookAheadContrib_def, pow_one]
  have hrow_tsum (z : 𝒳) (x : 𝒳) :
      ∑' y : 𝒳, g z (x, y) = π.real {z} * lookAheadContrib P 1 x z := by
    have h := tsum_singleton_real_eq_one (P z)
    calc ∑' y : 𝒳, g z (x, y)
        = ∑' y : 𝒳, (π.real {z} * lookAheadContrib P 1 x z) * ((P z).real {y}) :=
          tsum_congr fun y ↦ by dsimp only [g]; simp_rw [lookAheadContrib_def, pow_one]
      _ = (π.real {z} * lookAheadContrib P 1 x z) * ∑' y : 𝒳, (P z).real {y} := tsum_mul_left
      _ = π.real {z} * lookAheadContrib P 1 x z := by rw [h, mul_one]
  have hz_outer (z : 𝒳) : Summable fun x : 𝒳 ↦ ∑' y : 𝒳, g z (x, y) := by
    simp_rw [hrow_tsum]
    exact ((summable_singleton_real' (P z)).mul_left (π.real {z})).congr fun x ↦ by
      rw [lookAheadContrib_def, pow_one]
  have hz_prod (z : 𝒳) : Summable (g z) :=
    (summable_prod_of_nonneg (fun p ↦ hg_nn (z, p))).mpr ⟨hrow z, hz_outer z⟩
  have hz_tsum (z : 𝒳) : ∑' p : 𝒳 × 𝒳, g z p = π.real {z} := by
    rw [(hz_prod z).tsum_prod]
    simp_rw [hrow_tsum]
    calc ∑' x : 𝒳, π.real {z} * lookAheadContrib P 1 x z
        = π.real {z} * ∑' x : 𝒳, (P z).real {x} := by
          rw [← tsum_mul_left]
          exact tsum_congr fun x ↦ by rw [lookAheadContrib_def, pow_one]
      _ = π.real {z} := by rw [tsum_singleton_real_eq_one (P z), mul_one]
  have houter : Summable fun z : 𝒳 ↦ ∑' p : 𝒳 × 𝒳, g z p := by
    simp_rw [hz_tsum]
    exact summable_singleton_real' π
  have hprod : Summable (Function.uncurry g) :=
    (summable_prod_of_nonneg hg_nn).mpr ⟨hz_prod, houter⟩
  have hsum_val : ∑' t : 𝒳 × (𝒳 × 𝒳), g t.1 t.2 = 1 := by
    change ∑' t : 𝒳 × (𝒳 × 𝒳), Function.uncurry g t = 1
    rw [hprod.tsum_prod]
    simp_rw [Function.uncurry_apply_pair, hz_tsum]
    exact tsum_singleton_real_eq_one π
  have hswap := hprod.prod_symm
  refine ⟨hswap.congr fun t ↦ rfl, ?_⟩
  rw [← hsum_val]
  exact (Equiv.prodComm (𝒳 × 𝒳) 𝒳).tsum_eq (Function.uncurry g)

/-- **Adjoint identity for hitting times**: for every state `x : 𝒳`,
`∑_y π(y) π(x) P(x|y) m_{y → x} = π(x)² - π(x) P(x|x) + ∑_{y, z} π(x) π(z) P(x|z) P(y|z) m_{y → x}`.
-/
theorem adjoint_meanHittingTime_eq {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    [P.IsIrreducible Measure.count] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π) (x : 𝒳) :
    ∑' y : 𝒳, π.real {y} * π.real {x} * lookAheadContrib P 1 x y *
        (P.meanHittingTime y x).toReal =
      π.real {x} ^ 2 - π.real {x} * lookAheadContrib P 1 x x +
        ∑' y : 𝒳, ∑' z : 𝒳, π.real {z} * lookAheadContrib P 1 x z * lookAheadContrib P 1 y z *
          (π.real {x} * (P.meanHittingTime y x).toReal) := by
  obtain ⟨M, hM⟩ := uniform_meanHittingTime_le hP hπ x
  let u : 𝒳 → ℝ := fun z ↦ π.real {x} * (P.meanHittingTime z x).toReal
  have hu_bd (z : 𝒳) : |u z| ≤ π.real {x} * max M 0 := by
    rw [abs_mul, abs_of_nonneg measureReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left ((hM z).2.trans (le_max_left M 0)) measureReal_nonneg
  have hPu (y : 𝒳) : P.integralOp u y = ∑' z : 𝒳, lookAheadContrib P 1 z y * u z := by
    have hint : Integrable u (P y) :=
      Integrable.of_bound (measurable_of_countable u).aestronglyMeasurable (π.real {x} * max M 0)
        (.of_forall fun z ↦ by simpa only [Real.norm_eq_abs] using hu_bd z)
    rw [Kernel.integralOp_apply, integral_countable hint]
    refine tsum_congr fun z ↦ ?_
    rw [smul_eq_mul, lookAheadContrib_def, pow_one]
  let F : 𝒳 → 𝒳 → ℝ := fun y z ↦
    π.real {y} * lookAheadContrib P 1 x y * lookAheadContrib P 1 z y * u z
  have hF_bd (p : 𝒳 × 𝒳) : |F p.1 p.2| ≤
      (π.real {p.1} * lookAheadContrib P 1 x p.1 * lookAheadContrib P 1 p.2 p.1) *
        (π.real {x} * max M 0) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg measureReal_nonneg
      (lookAheadContrib_nonneg _ _ _ _)) (lookAheadContrib_nonneg _ _ _ _))]
    exact mul_le_mul_of_nonneg_left (hu_bd p.2)
      (mul_nonneg (mul_nonneg measureReal_nonneg (lookAheadContrib_nonneg _ _ _ _))
        (lookAheadContrib_nonneg _ _ _ _))
  have hbase_prod : Summable fun p : 𝒳 × 𝒳 ↦
      π.real {p.1} * lookAheadContrib P 1 x p.1 * lookAheadContrib P 1 p.2 p.1 := by
    have hnn : ∀ p : 𝒳 × 𝒳, 0 ≤ π.real {p.1} * lookAheadContrib P 1 x p.1 *
        lookAheadContrib P 1 p.2 p.1 := fun p ↦
      mul_nonneg (mul_nonneg measureReal_nonneg (lookAheadContrib_nonneg _ _ _ _))
        (lookAheadContrib_nonneg _ _ _ _)
    refine (summable_prod_of_nonneg hnn).mpr ⟨fun y ↦ ?_, ?_⟩
    · exact ((summable_singleton_real' (P y)).mul_left
        (π.real {y} * lookAheadContrib P 1 x y)).congr fun z ↦ by
        simp_rw [lookAheadContrib_def, pow_one]
    · refine (summable_singleton_real' π).of_nonneg_of_le
        (fun y ↦ tsum_nonneg fun z ↦ hnn (y, z)) fun y ↦ ?_
      calc ∑' z : 𝒳, π.real {y} * lookAheadContrib P 1 x y * lookAheadContrib P 1 z y
          = π.real {y} * lookAheadContrib P 1 x y * ∑' z : 𝒳, (P y).real {z} := by
            rw [← tsum_mul_left]
            exact tsum_congr fun z ↦ by simp_rw [lookAheadContrib_def, pow_one]
        _ ≤ π.real {y} := by
            rw [tsum_singleton_real_eq_one (P y), mul_one]
            exact mul_le_of_le_one_right measureReal_nonneg (lookAheadContrib_le_one _ _ _ _)
  have hF_prod : Summable (Function.uncurry F) :=
    (hbase_prod.mul_right (π.real {x} * max M 0)).of_norm_bounded fun ⟨y, z⟩ ↦ by
      simpa only [Real.norm_eq_abs, Function.uncurry_apply_pair] using hF_bd (y, z)
  have hinner_id (y : 𝒳) :
      π.real {y} * lookAheadContrib P 1 x y * P.integralOp u y = ∑' z : 𝒳, F y z := by
    rw [hPu y, ← tsum_mul_left]
    exact tsum_congr fun z ↦ by dsimp only [F]; ring
  have hswap : ∑' y : 𝒳, π.real {y} * lookAheadContrib P 1 x y * P.integralOp u y =
      ∑' z : 𝒳, ∑' y : 𝒳,
        π.real {y} * lookAheadContrib P 1 x y * lookAheadContrib P 1 z y * u z := by
    simp_rw [hinner_id]
    exact (hF_prod.tsum_comm' (fun y ↦ hF_prod.prod_factor y)
      (fun z ↦ hF_prod.prod_symm.prod_factor z)).symm
  have heq_y (y : 𝒳) :
      π.real {y} * lookAheadContrib P 1 x y * u y -
          π.real {y} * lookAheadContrib P 1 x y * P.integralOp u y =
        π.real {y} * lookAheadContrib P 1 x y * (u y - P.integralOp u y) := by ring
  have hu_eq (y : 𝒳) :
      u y - P.integralOp u y = π.real {x} - ({x} : Set 𝒳).indicator (1 : 𝒳 → ℝ) y :=
    mul_meanHittingTime_sub_integralOp hP hπ x y
  have hs_lhs1 : Summable fun y : 𝒳 ↦ π.real {y} * lookAheadContrib P 1 x y * u y :=
    summable_pi_mul_lookAheadContrib 1 x (B := π.real {x} * max M 0) hu_bd
  have hs_lhs2 : Summable fun y : 𝒳 ↦ π.real {y} * lookAheadContrib P 1 x y * P.integralOp u y :=
    summable_pi_mul_lookAheadContrib 1 x (B := π.real {x} * max M 0) fun y ↦
      P.abs_integralOp_le (mul_nonneg measureReal_nonneg (le_max_right M 0)) hu_bd y
  have hs_rhs1 : Summable fun y : 𝒳 ↦ π.real {y} * lookAheadContrib P 1 x y * π.real {x} :=
    summable_pi_mul_lookAheadContrib 1 x (B := 1) fun _ ↦ by
      rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have hs_rhs2 : Summable fun y : 𝒳 ↦
      π.real {y} * lookAheadContrib P 1 x y * (({x} : Set 𝒳).indicator (1 : 𝒳 → ℝ) y) :=
    summable_pi_mul_lookAheadContrib 1 x (B := 1) fun t ↦ by by_cases ht : t = x <;> simp [ht]
  have hdiff_eq : (∑' y : 𝒳, π.real {y} * lookAheadContrib P 1 x y * u y) -
        ∑' y : 𝒳, π.real {y} * lookAheadContrib P 1 x y * P.integralOp u y =
      π.real {x} ^ 2 - π.real {x} * lookAheadContrib P 1 x x := by
    rw [← hs_lhs1.tsum_sub hs_lhs2]
    simp_rw [heq_y, hu_eq, mul_sub]
    rw [hs_rhs1.tsum_sub hs_rhs2, tsum_mul_right, tsum_pi_mul_lookAheadContrib hπ 1 x,
      tsum_eq_single x fun y hy ↦ by simp [Set.mem_singleton_iff.not.mpr hy],
      Set.indicator_of_mem (Set.mem_singleton x), Pi.one_apply, mul_one, sq, mul_comm (π.real {x})]
  have hrew_l : ∑' y : 𝒳, π.real {y} * lookAheadContrib P 1 x y * u y =
      ∑' y : 𝒳, π.real {y} * π.real {x} * lookAheadContrib P 1 x y *
        (P.meanHittingTime y x).toReal := tsum_congr fun y ↦ by dsimp only [u]; ring
  have hrew_r :
      (∑' z : 𝒳, ∑' y : 𝒳,
          π.real {y} * lookAheadContrib P 1 x y * lookAheadContrib P 1 z y * u z) =
        ∑' y : 𝒳, ∑' z : 𝒳, π.real {z} * lookAheadContrib P 1 x z * lookAheadContrib P 1 y z *
          (π.real {x} * (P.meanHittingTime y x).toReal) :=
    tsum_congr fun z ↦ tsum_congr fun y ↦ by dsimp only [u]
  rw [← hrew_l, ← hrew_r]
  linarith [hdiff_eq, hswap]

/-- **Pointwise variance difference in triple-sum form**:
`σ₀²(x) - σ₁²(x) = ∑_z π(z) P(x|z)² - π(x) + 2 ∑_{y, z} π(z) P(x|z) P(y|z) π(x) m_{y → x}`. -/
theorem asymptoticVarPt_zero_sub_one_eq_triple_tsum {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    [P.IsIrreducible Measure.count] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π) (x : 𝒳) :
    asymptoticVarPt P π 0 x - asymptoticVarPt P π 1 x =
      (∑' z : 𝒳, π.real {z} * lookAheadContrib P 1 x z ^ 2) - π.real {x} +
        2 * ∑' y : 𝒳, ∑' z : 𝒳, π.real {z} * lookAheadContrib P 1 x z * lookAheadContrib P 1 y z *
          (π.real {x} * (P.meanHittingTime y x).toReal) := by
  rw [asymptoticVarPt_zero_sub_one_eq_hittingTime hP hπ x, adjoint_meanHittingTime_eq hP hπ x]
  ring

private lemma tsum_prod_eq_diag_add_offDiag {α : Type*} {f : α × α → ℝ} (hf : Summable f) :
    ∑' p : α × α, f p =
      (∑' x : α, f (x, x)) + ∑' p : {p : α × α // p.1 ≠ p.2}, f p.1 := by
  let s : Set (α × α) := {p | p.1 = p.2}
  have hsplit := hf.tsum_subtype_add_tsum_subtype_compl s
  have heq_diag : (∑' p : s, f p.1) = ∑' x : α, f (x, x) := by
    let e : α ≃ s :=
      { toFun := fun x ↦ ⟨(x, x), rfl⟩
        invFun := fun p ↦ p.1.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by cases hab; rfl }
    exact (e.tsum_eq fun p ↦ f p.1).symm
  have heq_off : (∑' p : ↑sᶜ, f p.1) = ∑' p : {p : α × α // p.1 ≠ p.2}, f p.1 := rfl
  rw [← hsplit, heq_diag, heq_off]

/-- **Global one-step AMSE difference identity**:
`∑_x σ₀²(x) - ∑_x σ₁²(x) = ∑_{x ≠ y} ∑_z π(z) P(x|z) P(y|z) (π(x) m_{y → x} + π(y) m_{x → y} - 1)`.
-/
theorem tsum_asymptoticVarPt_zero_sub_one_eq {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    [P.IsIrreducible Measure.count] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π) :
    (∑' x : 𝒳, asymptoticVarPt P π 0 x) - ∑' x : 𝒳, asymptoticVarPt P π 1 x =
      ∑' p : {p : 𝒳 × 𝒳 // p.1 ≠ p.2}, ∑' z : 𝒳,
        π.real {z} * lookAheadContrib P 1 p.1.1 z * lookAheadContrib P 1 p.1.2 z *
          (π.real {p.1.1} * (P.meanHittingTime p.1.2 p.1.1).toReal +
            π.real {p.1.2} * (P.meanHittingTime p.1.1 p.1.2).toReal - 1) := by
  have hsum0 := summable_asymptoticVarPt hP hπ 0
  have hsum1 := summable_asymptoticVarPt hP hπ 1
  obtain ⟨B, _, hB⟩ := exists_abs_greenFn_le hP
  have hu_unif (x y : 𝒳) : 0 ≤ π.real {x} * (P.meanHittingTime y x).toReal ∧
      π.real {x} * (P.meanHittingTime y x).toReal ≤ 2 * B := by
    refine ⟨mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg, ?_⟩
    rw [← greenFn_sub_eq_mul_meanHittingTime hP hπ x y]
    calc greenFn P π x x - greenFn P π x y
        ≤ |greenFn P π x x - greenFn P π x y| := le_abs_self _
      _ ≤ |greenFn P π x x| + |greenFn P π x y| := abs_sub _ _
      _ ≤ 2 * B := by linarith [hB x x, hB x y]
  obtain ⟨hbase_prod, hbase_sum⟩ := summable_triple_lookAheadContrib (P := P) (π := π)
  let base : (𝒳 × 𝒳) × 𝒳 → ℝ := fun t ↦
    π.real {t.2} * lookAheadContrib P 1 t.1.1 t.2 * lookAheadContrib P 1 t.1.2 t.2
  let M_term : (𝒳 × 𝒳) × 𝒳 → ℝ := fun t ↦
    base t * (π.real {t.1.1} * (P.meanHittingTime t.1.2 t.1.1).toReal)
  have hM_prod : Summable M_term :=
    (hbase_prod.mul_right (2 * B)).of_nonneg_of_le
      (fun t ↦ mul_nonneg (mul_nonneg (mul_nonneg measureReal_nonneg
        (lookAheadContrib_nonneg _ _ _ _)) (lookAheadContrib_nonneg _ _ _ _))
        (hu_unif t.1.1 t.1.2).1)
      (fun t ↦ mul_le_mul_of_nonneg_left (hu_unif t.1.1 t.1.2).2
        (mul_nonneg (mul_nonneg measureReal_nonneg (lookAheadContrib_nonneg _ _ _ _))
          (lookAheadContrib_nonneg _ _ _ _)))
  have hbase_p : Summable fun p : 𝒳 × 𝒳 ↦ ∑' z : 𝒳, base (p, z) := hbase_prod.prod
  have hM_p : Summable fun p : 𝒳 × 𝒳 ↦ ∑' z : 𝒳, M_term (p, z) := hM_prod.prod
  have hM_x : Summable fun x : 𝒳 ↦ ∑' y : 𝒳, ∑' z : 𝒳, M_term ((x, y), z) := hM_p.prod
  have hsq_x : Summable fun x : 𝒳 ↦ ∑' z : 𝒳, π.real {z} * lookAheadContrib P 1 x z ^ 2 := by
    have hdiag_sub : Summable fun x : 𝒳 ↦ ∑' z : 𝒳, base ((x, x), z) :=
      hbase_p.comp_injective fun _ _ h ↦ by injection h
    refine hdiag_sub.congr fun x ↦ tsum_congr fun z ↦ ?_
    dsimp only [base]; ring
  have hpi_x : Summable fun x : 𝒳 ↦ π.real {x} := summable_singleton_real' π
  have hdiff_tsum :
      (∑' x : 𝒳, asymptoticVarPt P π 0 x) - ∑' x : 𝒳, asymptoticVarPt P π 1 x =
        ((∑' x : 𝒳, ∑' z : 𝒳, π.real {z} * lookAheadContrib P 1 x z ^ 2) - 1) +
          2 * ∑' p : 𝒳 × 𝒳, ∑' z : 𝒳, M_term (p, z) := by
    rw [← hsum0.tsum_sub hsum1]
    simp_rw [asymptoticVarPt_zero_sub_one_eq_triple_tsum hP hπ]
    have hM_rew (x : 𝒳) :
        (∑' y : 𝒳, ∑' z : 𝒳, π.real {z} * lookAheadContrib P 1 x z * lookAheadContrib P 1 y z *
            (π.real {x} * (P.meanHittingTime y x).toReal)) =
          ∑' y : 𝒳, ∑' z : 𝒳, M_term ((x, y), z) := rfl
    simp_rw [hM_rew]
    rw [(hsq_x.sub hpi_x).tsum_add (hM_x.mul_left 2), hsq_x.tsum_sub hpi_x,
      tsum_singleton_real_eq_one π, tsum_mul_left, ← hM_p.tsum_prod]
  have hbase_split :
      (∑' x : 𝒳, ∑' z : 𝒳, π.real {z} * lookAheadContrib P 1 x z ^ 2) - 1 =
        - ∑' p : {p : 𝒳 × 𝒳 // p.1 ≠ p.2}, ∑' z : 𝒳, base (p.1, z) := by
    have h1 : (1 : ℝ) = ∑' p : 𝒳 × 𝒳, ∑' z : 𝒳, base (p, z) := by
      rw [← hbase_prod.tsum_prod, ← hbase_sum]
    have hsp := tsum_prod_eq_diag_add_offDiag hbase_p
    have hdiag_eq : (∑' x : 𝒳, ∑' z : 𝒳, base ((x, x), z)) =
        ∑' x : 𝒳, ∑' z : 𝒳, π.real {z} * lookAheadContrib P 1 x z ^ 2 :=
      tsum_congr fun x ↦ tsum_congr fun z ↦ by dsimp only [base]; ring
    linarith [h1, hsp, hdiag_eq]
  have hM_split :
      ∑' p : 𝒳 × 𝒳, ∑' z : 𝒳, M_term (p, z) =
        ∑' p : {p : 𝒳 × 𝒳 // p.1 ≠ p.2}, ∑' z : 𝒳, M_term (p.1, z) := by
    have hsp := tsum_prod_eq_diag_add_offDiag hM_p
    have hdiag0 : (∑' x : 𝒳, ∑' z : 𝒳, M_term ((x, x), z)) = 0 := by
      have hzero (x : 𝒳) : ∑' z : 𝒳, M_term ((x, x), z) = 0 := by simp [M_term]
      simp [hzero]
    linarith [hsp, hdiag0]
  let e_swap : {p : 𝒳 × 𝒳 // p.1 ≠ p.2} ≃ {p : 𝒳 × 𝒳 // p.1 ≠ p.2} :=
    { toFun := fun p ↦ ⟨p.1.swap, p.2.symm⟩
      invFun := fun p ↦ ⟨p.1.swap, p.2.symm⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hM_swap :
      ∑' p : {p : 𝒳 × 𝒳 // p.1 ≠ p.2}, ∑' z : 𝒳, M_term (p.1, z) =
        ∑' p : {p : 𝒳 × 𝒳 // p.1 ≠ p.2}, ∑' z : 𝒳, M_term (p.1.swap, z) :=
    (e_swap.tsum_eq fun p ↦ ∑' z : 𝒳, M_term (p.1, z)).symm
  have hbase_off : Summable fun p : {p : 𝒳 × 𝒳 // p.1 ≠ p.2} ↦ ∑' z : 𝒳, base (p.1, z) :=
    hbase_p.subtype _
  have hM_off : Summable fun p : {p : 𝒳 × 𝒳 // p.1 ≠ p.2} ↦ ∑' z : 𝒳, M_term (p.1, z) :=
    hM_p.subtype _
  have hM_swap_off :
      Summable fun p : {p : 𝒳 × 𝒳 // p.1 ≠ p.2} ↦ ∑' z : 𝒳, M_term (p.1.swap, z) :=
    e_swap.summable_iff.mpr hM_off
  rw [hdiff_tsum, hbase_split, hM_split]
  calc - (∑' p : {p : 𝒳 × 𝒳 // p.1 ≠ p.2}, ∑' z : 𝒳, base (p.1, z)) +
        2 * ∑' p : {p : 𝒳 × 𝒳 // p.1 ≠ p.2}, ∑' z : 𝒳, M_term (p.1, z)
      = (∑' p : {p : 𝒳 × 𝒳 // p.1 ≠ p.2}, ∑' z : 𝒳, M_term (p.1, z)) +
          (∑' p : {p : 𝒳 × 𝒳 // p.1 ≠ p.2}, ∑' z : 𝒳, M_term (p.1.swap, z)) -
          ∑' p : {p : 𝒳 × 𝒳 // p.1 ≠ p.2}, ∑' z : 𝒳, base (p.1, z) := by
        rw [← hM_swap]; ring
    _ = ∑' p : {p : 𝒳 × 𝒳 // p.1 ≠ p.2},
          ((∑' z : 𝒳, M_term (p.1, z)) + (∑' z : 𝒳, M_term (p.1.swap, z)) -
            ∑' z : 𝒳, base (p.1, z)) := by
        rw [← hM_off.tsum_add hM_swap_off, ← (hM_off.add hM_swap_off).tsum_sub hbase_off]
    _ = ∑' p : {p : 𝒳 × 𝒳 // p.1 ≠ p.2}, ∑' z : 𝒳,
          π.real {z} * lookAheadContrib P 1 p.1.1 z * lookAheadContrib P 1 p.1.2 z *
            (π.real {p.1.1} * (P.meanHittingTime p.1.2 p.1.1).toReal +
              π.real {p.1.2} * (P.meanHittingTime p.1.1 p.1.2).toReal - 1) := by
        refine tsum_congr fun p ↦ ?_
        have hz1 := hM_prod.prod_factor p.1
        have hz2 := hM_prod.prod_factor p.1.swap
        have hzb := hbase_prod.prod_factor p.1
        rw [← hz1.tsum_add hz2, ← (hz1.add hz2).tsum_sub hzb]
        refine tsum_congr fun z ↦ ?_
        dsimp only [M_term, base, Prod.swap]
        ring

end AlgebraicDecomposition

/-! ### 3. Commute-Time Lower Bound and Theorem 2.1 (Part 1) -/

section CommuteTimeAndTheorem2_1

section CommuteInequality

variable {𝒳 : Type*} [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]

/-- **Commute-time lower bound**: for any two distinct states `x ≠ y` of a Markov kernel `P`,
`P.meanReturnTime x ≤ P.commuteTime x y`. -/
theorem meanReturnTime_le_commuteTime_of_ne {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {x y : 𝒳} (hxy : x ≠ y) :
    P.meanReturnTime x ≤ P.commuteTime x y := by
  rw [P.meanReturnTime_eq_one_add_lintegral_meanHittingTime x, Kernel.commuteTime_def]
  nth_rw 1 [Kernel.meanHittingTime_def]
  rw [P.meanSetHittingTime_eq_one_add_lintegral (measurableSet_singleton y)
    (Set.mem_singleton_iff.not.mpr hxy), add_assoc]
  simp_rw [← Kernel.meanHittingTime_def]
  refine add_le_add_right ?_ 1
  calc ∫⁻ z : 𝒳, P.meanHittingTime z x ∂(P x)
      ≤ ∫⁻ z : 𝒳, (P.meanHittingTime z y + P.meanHittingTime y x) ∂(P x) :=
        lintegral_mono fun z ↦ P.meanHittingTime_triangle z y x
    _ = (∫⁻ z : 𝒳, P.meanHittingTime z y ∂(P x)) + P.meanHittingTime y x := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

end CommuteInequality

section Theorem2_1

variable {𝒳 : Type*} [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳]

omit [Countable 𝒳] in
/-- **Weighted commute-time lower bound**: for distinct states `x ≠ y` under uniform ergodicity
and irreducibility with respect to counting measure, `1 ≤ π(x) m_{y → x} + π(y) m_{x → y}`. -/
theorem one_le_weighted_commuteTime_of_ne {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    [P.IsIrreducible Measure.count] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π) {x y : 𝒳} (hxy : x ≠ y) :
    1 ≤ π.real {x} * (P.meanHittingTime y x).toReal +
      π.real {y} * (P.meanHittingTime x y).toReal := by
  obtain ⟨_, hMx⟩ := uniform_meanHittingTime_le hP hπ x
  obtain ⟨_, hMy⟩ := uniform_meanHittingTime_le hP hπ y
  have hx_pos : 0 < π.real {x} :=
    ENNReal.toReal_pos (hπ.apply_singleton_pos_of_isIrreducible x).ne' (measure_ne_top π {x})
  have hy_pos : 0 < π.real {y} :=
    ENNReal.toReal_pos (hπ.apply_singleton_pos_of_isIrreducible y).ne' (measure_ne_top π {y})
  have hcomm_ne : P.commuteTime x y ≠ ⊤ := by
    rw [Kernel.commuteTime_def]
    exact ENNReal.add_ne_top.mpr ⟨(hMy x).1, (hMx y).1⟩
  have hcomm_real :
      (P.commuteTime x y).toReal =
        (P.meanHittingTime x y).toReal + (P.meanHittingTime y x).toReal := by
    rw [Kernel.commuteTime_def, ENNReal.toReal_add (hMy x).1 (hMx y).1]
  have h1 : (π.real {x})⁻¹ ≤ (P.meanHittingTime y x).toReal + (P.meanHittingTime x y).toReal := by
    have hle := meanReturnTime_le_commuteTime_of_ne (P := P) hxy
    rw [hπ.meanReturnTime_eq_inv_apply_singleton x] at hle
    have hr := ENNReal.toReal_mono hcomm_ne hle
    rw [ENNReal.toReal_inv, hcomm_real, add_comm] at hr
    exact hr
  have h2 : (π.real {y})⁻¹ ≤ (P.meanHittingTime y x).toReal + (P.meanHittingTime x y).toReal := by
    have hle := meanReturnTime_le_commuteTime_of_ne (P := P) hxy.symm
    rw [hπ.meanReturnTime_eq_inv_apply_singleton y, P.commuteTime_symm y x] at hle
    have hr := ENNReal.toReal_mono hcomm_ne hle
    rw [ENNReal.toReal_inv, hcomm_real, add_comm] at hr
    exact hr
  rcases le_total (π.real {x}) (π.real {y}) with hxy_le | hyx_le
  · have hmul := mul_le_mul_of_nonneg_left h1 hx_pos.le
    rw [mul_inv_cancel₀ hx_pos.ne', mul_add] at hmul
    have hxy_nn : 0 ≤ (P.meanHittingTime x y).toReal := ENNReal.toReal_nonneg
    linarith [mul_le_mul_of_nonneg_right hxy_le hxy_nn]
  · have hmul := mul_le_mul_of_nonneg_left h2 hy_pos.le
    rw [mul_inv_cancel₀ hy_pos.ne', mul_add] at hmul
    have hyx_nn : 0 ≤ (P.meanHittingTime y x).toReal := ENNReal.toReal_nonneg
    linarith [mul_le_mul_of_nonneg_right hyx_le hyx_nn]

/-- **One-step AMSE reduction (asymptotic variance form)**: in the general
(not necessarily reversible) uniformly ergodic irreducible setting, the one-step look-ahead
estimator achieves total pointwise asymptotic variance at most that of the empirical estimator,
`∑_x σ₁²(x) ≤ ∑_x σ₀²(x)`. -/
theorem thm_2_1_one_step_amse {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    [P.IsIrreducible Measure.count] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π) :
    ∑' x : 𝒳, asymptoticVarPt P π 1 x ≤ ∑' x : 𝒳, asymptoticVarPt P π 0 x := by
  have hnonneg :
      0 ≤ (∑' x : 𝒳, asymptoticVarPt P π 0 x) - ∑' x : 𝒳, asymptoticVarPt P π 1 x := by
    rw [tsum_asymptoticVarPt_zero_sub_one_eq hP hπ]
    refine tsum_nonneg fun p ↦ tsum_nonneg fun z ↦ ?_
    refine mul_nonneg (mul_nonneg (mul_nonneg measureReal_nonneg
      (lookAheadContrib_nonneg _ _ _ _)) (lookAheadContrib_nonneg _ _ _ _)) ?_
    exact sub_nonneg.mpr (one_le_weighted_commuteTime_of_ne hP hπ p.2)
  linarith

/-- **One-step AMSE reduction (asymptotic MSE form)**: under a stationary Markovian observation
scheme `IsMarkovScheme X π P Q`, uniform ergodicity, and irreducibility, the one-step look-ahead
estimator achieves asymptotic MSE at most that of the empirical estimator. -/
theorem asymptoticMSE_one_le_zero {Ω : Type*} [MeasurableSpace Ω] {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] [P.IsIrreducible Measure.count] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsMarkovScheme X π P Q) :
    asymptoticMSE (fun n x ↦ lookAheadEst P X 1 n x) π Q ≤
      asymptoticMSE (fun n x ↦ lookAheadEst P X 0 n x) π Q := by
  rw [asymptoticMSE_lookAheadEst_eq_of_isMarkovScheme hP hπ hX 1,
    asymptoticMSE_lookAheadEst_eq_of_isMarkovScheme hP hπ hX 0]
  exact ENNReal.ofReal_le_ofReal (thm_2_1_one_step_amse hP hπ)

end Theorem2_1

end CommuteTimeAndTheorem2_1

end Papers.arxiv_2610_04069

end
