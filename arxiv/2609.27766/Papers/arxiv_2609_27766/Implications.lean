module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Forré, "Type-II Error Bounds for
   Test Supermartingales from Lower-Tail Hypotheses", arXiv:2609.27766 (v1),
   https://arxiv.org/abs/2609.27766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27766.RungFive
public import Papers.arxiv_2609_27766.RungFour
public import Papers.arxiv_2609_27766.RungFourPrime
public import Papers.arxiv_2609_27766.RungOne
public import Papers.arxiv_2609_27766.RungThree
public import Papers.arxiv_2609_27766.RungTwo
public import Papers.arxiv_2609_27766.RungTwoDoublePrime

import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.ConditionalLExpectation
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Implications Between the Rung Hypotheses

This module formalizes all positive implications in Appendix A.11 (`app:implications`:
`lem:implications`(a)–(f)) of Patrick Forré, *Type-II Error Bounds for Test Supermartingales from
Lower-Tail Hypotheses* (`arXiv:2609.27766v1`). Non-implication counterexamples (`rem:notachain`,
`lem:implications`(c),(f),(g)), intended-domain non-vacuity witnesses, and source-repair
counterexamples are formalized separately in `Counterexamples.lean`.

## Main results (`lem:implications`(a)–(f))

* **(a) Bounded log-increments (`hyp:bounded`)**:
  - `isSubGaussianHyp_of_isBoundedLogHyp`: `IsBoundedLogHyp` implies `IsSubGaussianHyp` with
    `σSq_n = (lHi_n - lLo_n)^2 / 4`.
  - `isFreedmanHyp_of_isBoundedLogHyp`: `IsBoundedLogHyp` (with `lLo_n ≤ c_n` a.s.) implies
    `IsFreedmanHyp` with `b_n = lHi_n - lLo_n` and `w_n = (lHi_n - lLo_n)^2`.
  - `isFreedmanHyp_of_isBoundedLogHyp_slack`: with `0 < c_n - lLo_n` everywhere, `IsBoundedLogHyp`
    implies `IsFreedmanHyp` with the tighter floor `b_n = c_n - lLo_n` and
    `w_n = (lHi_n - lLo_n)^2`.
* **(b) Wealth floor and conditional variance (`hyp:freedman`)**:
  - `isSubGaussianHyp_of_isFreedmanHyp`: `IsFreedmanHyp` implies `IsSubGaussianHyp` with
    `σSq_n = max (e * w_n) (2 * b_n^2)`.
  - `isCrashTwoHyp_of_isFreedmanHyp`: `IsFreedmanHyp` implies `IsCrashTwoHyp` for every `a > 0`
    with `K_n = exp (a * b_n)` and `w_{0,n} = w_n`.
  - `isCrashHyp_of_isFreedmanHyp`: `IsFreedmanHyp` implies `IsCrashHyp` at `p = 2` for every
    `a > 0` with `K_n = exp (a * b_n)` and `M_{2,n} = w_n`.
  - `isCramerHyp_of_isFreedmanHyp`: `IsFreedmanHyp` implies `IsCramerHyp` for every `s₀ > 0`
    with `ρ_n = exp (-s₀ * c_n + s₀ * b_n)`.
  - `isCrashTwoHyp_of_isBoundedLogHyp`: composing (a) and (b), `IsBoundedLogHyp` implies
    `IsCrashTwoHyp` for every `a > 0` with `K_n = exp (a * (lHi_n - lLo_n))` and
    `w_{0,n} = (lHi_n - lLo_n)^2`.
* **(c) Conditionally sub-Gaussian lower tail (`hyp:subgauss`)**:
  - `isCramerHyp_of_isSubGaussianHyp`: `IsSubGaussianHyp` implies `IsCramerHyp` for every
    `s₀ > 0` with `ρ_n = exp (-s₀ * c_n + σSq_n * s₀^2 / 2)`.
  - `isCrashTail_of_isSubGaussianHyp`: `IsSubGaussianHyp` implies `IsCrashTail` for every `a > 0`
    with `K_n = exp (a^2 * σSq_n / 2)`.
* **(d) Crash tail and winning-side moment (`hyp:crash`)**:
  - `isCramerHyp_of_isCrashHyp`: `IsCrashHyp` implies `IsCramerHyp` for every `s₀ ∈ (0, a)` with
    `ρ_n = exp (-s₀ * c_n + (rung2Majorant a p K M n s₀).toReal)`.
* **(e) Crash tail and two-sided second moment (`hyp:crash2`)**:
  - `isCrashHyp_of_isCrashTwoHyp`: `IsCrashTwoHyp` implies `IsCrashHyp` with `p = 2` and
    `M_{2,n} = w_{0,n}`.
  - `isBernsteinMomentsHyp_of_isCrashTwoHyp`: `IsCrashTwoHyp` implies `IsBernsteinMomentsHyp`
    with `τ = 1 / a` and `w_n = max w_{0,n} (2 * K_n / a^2)`.
* **(f) Bounded tilted variance (`hyp:tiltvar`)**:
  - `isSubGaussianHyp_of_isTiltedVarianceHyp`: `IsTiltedVarianceHyp` at `sMax = ⊤` implies
    `IsSubGaussianHyp` with `σSq_n = v_n`.
  - `isTiltedVarianceHyp_of_isBoundedLogHyp`: `IsBoundedLogHyp` implies `IsTiltedVarianceHyp` at
    `sMax = ⊤` with `v_n = (lHi_n - lLo_n)^2 / 4` (via Popoviciu's inequality on each tilted
    conditional law).

All theorems are proved under standard Lean axioms.

## Source correspondence

* `t2tsmg-ladder-arxiv-v1.tex` (`arXiv:2609.27766v1`):
  Appendix A.11 (`\label{app:implications}`, `\label{lem:implications}`(a)–(f)).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2609_27766

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-! ### Private analytic and measure-theoretic helpers -/

/-- Elementary exponential remainder bound: `exp z - z - 1 ≤ z^2 * exp z / 2` for all `z ≥ 0`. -/
private lemma exp_sub_sub_one_le_sq_mul_exp_div_two {z : ℝ} (hz : 0 ≤ z) :
    Real.exp z - z - 1 ≤ z ^ 2 * Real.exp z / 2 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 * Real.exp x / 2 - (Real.exp x - x - 1)
  let g : ℝ → ℝ := fun x ↦ (x ^ 2 / 2 + x - 1) * Real.exp x + 1
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (g x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * Real.exp t / 2)
        ((2 * x * Real.exp x + x ^ 2 * Real.exp x) / 2) x := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
        simpa [pow_one] using hasDerivAt_pow 2 x
      exact (hsq.mul (Real.hasDerivAt_exp x)).div_const 2
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp t - t - 1) (Real.exp x - 1) x := by
      simpa using ((Real.hasDerivAt_exp x).sub (hasDerivAt_id x)).sub_const 1
    convert h1.sub h2 using 1
    dsimp [g]; ring
  have hg_deriv : ∀ x : ℝ, HasDerivAt g ((x ^ 2 / 2 + 2 * x) * Real.exp x) x := fun x ↦ by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 + t - 1) (x + 1) x := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
        have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
          simpa [pow_one] using hasDerivAt_pow 2 x
        convert h2.div_const 2 using 1; ring
      simpa using (hsq.add (hasDerivAt_id x)).sub_const 1
    have hmul := hp.mul (Real.hasDerivAt_exp x)
    convert hmul.add_const 1 using 1
    ring
  have hg_mono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hg_deriv x).deriv]
        have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        positivity)
  have hf_mono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hf_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hf_deriv x).deriv]
        have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        have h0 : g 0 ≤ g x := hg_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hx0 hx0
        simpa [g] using h0)
  have h0 : f 0 ≤ f z := hf_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hz hz
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.exp_zero,
    mul_one, zero_div, sub_zero, sub_self] at h0
  linarith

/-- Raising a positive `ENNReal.ofReal (Real.exp x)` to a real power `t` yields
`ENNReal.ofReal (Real.exp (t * x))`. -/
private lemma ofReal_exp_rpow (x t : ℝ) :
    (ENNReal.ofReal (Real.exp x)) ^ t = ENNReal.ofReal (Real.exp (t * x)) := by
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos x), ← Real.exp_mul, mul_comm]

/-- Extracting a conditional negative-moment bound `P₁⁻[E_n^{-s} | ℱ_n] ≤ exp(-s c_n + ψ_n)` from
an anchored conditional CGF bound `φ_n(s) ≤ ψ_n`. -/
private lemma condLExp_rpow_neg_le_of_anchoredCondCGF_le {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    {n : ℕ} {s : ℝ} {ψ : Ω → ℝ}
    (hE : Measurable (E n)) (hc_m : Measurable[ℱ n] (c n))
    (hcgf : ∀ᵐ ω ∂P₁, anchoredCondCGF P₁ ℱ E c n s ω ≤ (ψ ω : EReal)) :
    P₁⁻[fun ω ↦ E n ω ^ (-s) | ℱ n] ≤ᵐ[P₁]
      fun ω ↦ ENNReal.ofReal (Real.exp (-s * c n ω + ψ ω)) := by
  have hpull := anchoredCondMGF_ae_eq_mul_condLExp P₁ hc_m hE s
  filter_upwards [hpull, hcgf] with ω hpullω hcgfω
  rw [anchoredCondCGF_def] at hcgfω
  have hmgf : anchoredCondMGF P₁ ℱ E c n s ω ≤ ENNReal.ofReal (Real.exp (ψ ω)) := by
    have h := EReal.expOrderIso.monotone hcgfω
    simpa [EReal.expOrderIso_apply, ENNReal.exp_log, EReal.exp_coe] using h
  rw [hpullω] at hmgf
  have hmul := mul_le_mul_right hmgf (ENNReal.ofReal (Real.exp (-s * c n ω)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    show -s * c n ω + s * c n ω = 0 by ring, Real.exp_zero, ENNReal.ofReal_one, one_mul,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add] at hmul
  exact hmul

/-- Any conditional exponential crash tail forces `0 < E n` `P₁`-a.s. -/
private lemma IsCrashTail.ae_pos {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {a : ℝ} {K : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable (E n)) (hcrash : IsCrashTail E c a K ℱ P₁) (n : ℕ) :
    ∀ᵐ ω ∂P₁, 0 < E n ω := by
  have ha : 0 < a := hcrash.a_pos
  have hnull_M : ∀ M : ℕ, P₁ ({ω | K n ω ≤ (M : ℝ)} ∩ {ω | E n ω = 0}) = 0 := by
    intro M
    let A : Set Ω := {ω | K n ω ≤ (M : ℝ)}
    have hA_m : MeasurableSet[ℱ n] A := measurableSet_le (hcrash.measurable_K n) measurable_const
    have hA_amb : MeasurableSet A := ℱ.le n A hA_m
    have hE0_m : MeasurableSet {ω | E n ω = 0} := (hE n) (measurableSet_singleton 0)
    have hle_m : ∀ m : ℕ, P₁ (A ∩ {ω | E n ω = 0}) ≤
        ENNReal.ofReal ((M : ℝ) * Real.exp (-a * (m : ℝ))) := fun m ↦ by
      let B : Set Ω := {ω | logIncrement E n ω ≤ ((c n ω - (m : ℝ) : ℝ) : EReal)}
      have hsub : A ∩ {ω | E n ω = 0} ⊆ A ∩ B := by
        intro ω ⟨hωA, hω0⟩
        refine ⟨hωA, ?_⟩
        dsimp [B]
        rw [logIncrement_def, hω0, ENNReal.log_zero]
        exact bot_le
      calc
        P₁ (A ∩ {ω | E n ω = 0})
            = ∫⁻ ω in A, ({ω' | E n ω' = 0}).indicator (1 : Ω → ℝ≥0∞) ω ∂P₁ := by
              rw [lintegral_indicator_one hE0_m, Measure.restrict_apply hE0_m, Set.inter_comm]
        _ ≤ ∫⁻ ω in A, B.indicator (1 : Ω → ℝ≥0∞) ω ∂P₁ := by
              refine setLIntegral_mono' hA_amb fun ω hωA ↦ ?_
              by_cases h0 : E n ω = 0
              · have hB : ω ∈ B := (hsub ⟨hωA, h0⟩).2
                simp [h0, hB]
              · simp [h0]
        _ = ∫⁻ ω in A, P₁⁻[B.indicator (1 : Ω → ℝ≥0∞) | ℱ n] ω ∂P₁ :=
              (setLIntegral_condLExp (hm := ℱ.le n) P₁ _ hA_m).symm
        _ ≤ ∫⁻ ω in A, ENNReal.ofReal (K n ω * Real.exp (-a * (m : ℝ))) ∂P₁ :=
              setLIntegral_mono_ae' hA_amb
                ((hcrash.tail_le n (Nat.cast_nonneg m)).mono fun _ hω _ ↦ hω)
        _ ≤ ∫⁻ _ in A, ENNReal.ofReal ((M : ℝ) * Real.exp (-a * (m : ℝ))) ∂P₁ :=
              setLIntegral_mono' hA_amb fun ω hωA ↦
                ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hωA (Real.exp_pos _).le)
        _ = ENNReal.ofReal ((M : ℝ) * Real.exp (-a * (m : ℝ))) * P₁ A := by
              rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal ((M : ℝ) * Real.exp (-a * (m : ℝ))) * 1 :=
              mul_le_mul_right (prob_le_one (μ := P₁)) _
        _ = ENNReal.ofReal ((M : ℝ) * Real.exp (-a * (m : ℝ))) := mul_one _
    have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((M : ℝ) * Real.exp (-a * (m : ℝ))))
        atTop (𝓝 0) := by
      have hreal : Tendsto (fun m : ℕ ↦ (M : ℝ) * Real.exp (-a * (m : ℝ))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun m : ℕ ↦ -a * (m : ℝ)) atTop atBot :=
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)).comp tendsto_natCast_atTop_atTop
        simpa using (tendsto_exp_atBot.comp h1).const_mul (M : ℝ)
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle_m)) zero_le
  have hzero : P₁ {ω | E n ω = 0} = 0 := by
    have hcov : {ω | E n ω = 0} ⊆ ⋃ M : ℕ, ({ω | K n ω ≤ (M : ℝ)} ∩ {ω | E n ω = 0}) := by
      intro ω hω
      obtain ⟨M, hM⟩ := exists_nat_ge (K n ω)
      exact mem_iUnion.mpr ⟨M, hM, hω⟩
    exact measure_mono_null hcov (measure_iUnion_null hnull_M)
  rw [ae_iff]
  convert hzero using 2
  ext ω
  simp [pos_iff_ne_zero]

/-- **Popoviciu's inequality** in `ENNReal`: any probability measure `μ` on `ℝ` supported on
`[a, b]` (`a ≤ b`) has `evariance id μ ≤ ENNReal.ofReal ((b - a)^2 / 4)`. -/
private lemma evariance_id_le_of_ae_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a ≤ b) (hsupp : ∀ᵐ y ∂μ, y ∈ Icc a b) :
    ProbabilityTheory.evariance id μ ≤ ENNReal.ofReal ((b - a) ^ 2 / 4) := by
  have hint : Integrable (id : ℝ → ℝ) μ := by
    refine Integrable.of_bound aestronglyMeasurable_id (max |a| |b|) ?_
    filter_upwards [hsupp] with y ⟨hay, hyb⟩
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · exact le_trans (neg_le_neg (le_max_left |a| |b|)) (le_trans (neg_abs_le a) hay)
    · exact le_trans hyb (le_trans (le_abs_self b) (le_max_right |a| |b|))
  let m : ℝ := (a + b) / 2
  have hmean : μ[fun y : ℝ ↦ y - m] = μ[id] - m := by
    change ∫ y, (id y - m) ∂μ = _
    rw [integral_sub hint (integrable_const m)]
    simp [integral_const]
  have hshift : ProbabilityTheory.evariance id μ =
      ProbabilityTheory.evariance (fun y : ℝ ↦ y - m) μ := by
    rw [ProbabilityTheory.evariance_eq_lintegral_ofReal,
      ProbabilityTheory.evariance_eq_lintegral_ofReal, hmean]
    congr 1 with y
    change ENNReal.ofReal ((y - μ[id]) ^ 2) = ENNReal.ofReal (((y - m) - (μ[id] - m)) ^ 2)
    congr 2
    ring
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ y - m) μ :=
    aestronglyMeasurable_id.sub aestronglyMeasurable_const
  rw [hshift, ProbabilityTheory.evariance_def' hmeas]
  calc
    (∫⁻ y, ‖y - m‖ₑ ^ 2 ∂μ) - ENNReal.ofReal ((μ[fun y : ℝ ↦ y - m]) ^ 2)
        ≤ ∫⁻ y, ‖y - m‖ₑ ^ 2 ∂μ := tsub_le_self
    _ ≤ ∫⁻ _, ENNReal.ofReal ((b - a) ^ 2 / 4) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hsupp] with y ⟨hay, hyb⟩
        have hdist : |y - m| ≤ (b - a) / 2 := by
          rw [abs_le]
          constructor <;> dsimp [m] <;> linarith
        have hr_nn : 0 ≤ (b - a) / 2 := by linarith
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : |y - m| ^ 2 ≤ ((b - a) / 2) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hdist 2
        linarith [show ((b - a) / 2) ^ 2 = (b - a) ^ 2 / 4 by ring]
    _ = ENNReal.ofReal ((b - a) ^ 2 / 4) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- Under `IsBoundedLogHyp`, the regular conditional distribution `condLogLaw E ℱ P₁ n ω` is
supported on `[lLo n ω, lHi n ω]` for `P₁`-a.e. `ω`. -/
private lemma ae_condLogLaw_mem_Icc_of_isBoundedLogHyp {E : ℕ → Ω → ℝ≥0∞}
    {lLo lHi : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hbdd : IsBoundedLogHyp E lLo lHi ℱ P₁) (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (n : ℕ) :
    ∀ᵐ ω ∂P₁, ∀ᵐ y ∂(condLogLaw E ℱ P₁ n ω), y ∈ Icc (lLo n ω) (lHi n ω) := by
  obtain ⟨hlo_m, hhi_m, _, _⟩ := isBoundedLogHyp_iff.mp hbdd
  have hm : ℱ n ≤ mΩ := ℱ.le n
  have hL : Measurable (logIncrementReal E n) :=
    (measurable_logIncrementReal hE n).mono (ℱ.le (n + 1)) le_rfl
  have hid : @Measurable Ω Ω mΩ (ℱ n) id := measurable_id'' hm
  let S : Set (Ω × ℝ) := {p | p.2 ∉ Icc (lLo n p.1) (lHi n p.1)}
  have hS_m : @MeasurableSet (Ω × ℝ) ((ℱ n).prod inferInstance) S := by
    let _ : MeasurableSpace (Ω × ℝ) := (ℱ n).prod inferInstance
    have h1 : Measurable (fun p : Ω × ℝ ↦ lLo n p.1) :=
      (hlo_m n).comp (@measurable_fst Ω ℝ (ℱ n) inferInstance)
    have h2 : Measurable (fun p : Ω × ℝ ↦ lHi n p.1) :=
      (hhi_m n).comp (@measurable_fst Ω ℝ (ℱ n) inferInstance)
    have h3 : Measurable (Prod.snd : Ω × ℝ → ℝ) :=
      @measurable_snd Ω ℝ (ℱ n) inferInstance
    have hEq : S = ({p : Ω × ℝ | lLo n p.1 ≤ p.2} ∩ {p : Ω × ℝ | p.2 ≤ lHi n p.1})ᶜ := by
      ext p; simp only [S, mem_ofPred_eq, mem_Icc, mem_compl_iff, mem_inter_iff]
    rw [hEq]
    exact ((measurableSet_le h1 h3).inter (measurableSet_le h3 h2)).compl
  let f : Ω × ℝ → ℝ≥0∞ := S.indicator 1
  have hf_m : @Measurable (Ω × ℝ) ℝ≥0∞ ((ℱ n).prod inferInstance) inferInstance f :=
    measurable_const.indicator hS_m
  have hkern_m : Measurable[ℱ n]
      (fun ω ↦ ∫⁻ y, f (ω, y) ∂(condLogLaw E ℱ P₁ n ω)) :=
    hf_m.lintegral_kernel_prod_right'
  have hcomp : ((P₁.trim hm) ⊗ₘ condLogLaw E ℱ P₁ n) =
      @Measure.map Ω (Ω × ℝ) mΩ ((ℱ n).prod inferInstance)
        (fun ω ↦ (id ω, logIncrementReal E n ω)) P₁ := by
    rw [trim_eq_map hm, condLogLaw_def]
    exact compProd_map_condDistrib (mβ := ℱ n)
      (@Measurable.aemeasurable Ω Ω mΩ (ℱ n) id P₁ hid) hL.aemeasurable
  have hint_zero : ∫⁻ ω, ∫⁻ y, f (ω, y) ∂(condLogLaw E ℱ P₁ n ω) ∂(P₁.trim hm) = 0 := by
    calc
      ∫⁻ ω, ∫⁻ y, f (ω, y) ∂(condLogLaw E ℱ P₁ n ω) ∂(P₁.trim hm)
          = ∫⁻ p, f p ∂((P₁.trim hm) ⊗ₘ condLogLaw E ℱ P₁ n) :=
            (Measure.lintegral_compProd (mα := ℱ n) (μ := P₁.trim hm)
              (κ := condLogLaw E ℱ P₁ n) hf_m).symm
      _ = ∫⁻ p, f p ∂(@Measure.map Ω (Ω × ℝ) mΩ ((ℱ n).prod inferInstance)
            (fun ω ↦ (id ω, logIncrementReal E n ω)) P₁) := by rw [hcomp]
      _ = ∫⁻ ω, f (ω, logIncrementReal E n ω) ∂P₁ :=
            @lintegral_map Ω (Ω × ℝ) mΩ ((ℱ n).prod inferInstance) P₁ f
              (fun ω ↦ (id ω, logIncrementReal E n ω)) hf_m (hid.prodMk hL)
      _ = ∫⁻ _, (0 : ℝ≥0∞) ∂P₁ := by
            refine lintegral_congr_ae ?_
            filter_upwards [hbdd.ae_logIncrementReal_mem_Icc n] with ω ⟨_, hmem⟩
            have hnot : (ω, logIncrementReal E n ω) ∉ S := fun h ↦ h hmem
            exact Set.indicator_of_notMem hnot _
      _ = 0 := lintegral_zero
  have hae_trim : ∀ᵐ ω ∂(P₁.trim hm), ∫⁻ y, f (ω, y) ∂(condLogLaw E ℱ P₁ n ω) = 0 :=
    (@lintegral_eq_zero_iff Ω (ℱ n) (P₁.trim hm) _ hkern_m).mp hint_zero
  filter_upwards [ae_of_ae_trim hm hae_trim] with ω hω
  rw [ae_iff]
  have hslice : (fun y : ℝ ↦ f (ω, y)) =
      (Icc (lLo n ω) (lHi n ω))ᶜ.indicator (1 : ℝ → ℝ≥0∞) := by
    ext y
    dsimp only [f]
    by_cases hy : y ∈ Icc (lLo n ω) (lHi n ω)
    · have h1 : (ω, y) ∉ S := fun h ↦ h hy
      have h2 : y ∉ (Icc (lLo n ω) (lHi n ω))ᶜ := fun h ↦ h hy
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · have h1 : (ω, y) ∈ S := hy
      have h2 : y ∈ (Icc (lLo n ω) (lHi n ω))ᶜ := hy
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]; rfl
  have hω' : ∫⁻ y, (Icc (lLo n ω) (lHi n ω))ᶜ.indicator (1 : ℝ → ℝ≥0∞) y
      ∂(condLogLaw E ℱ P₁ n ω) = 0 := by
    simpa only [hslice] using hω
  rw [lintegral_indicator_one measurableSet_Icc.compl] at hω'
  exact hω'

/-! ### Part (a): Implications from Rung 5 (`hyp:bounded`) -/

section PartA

/-- **`lem:implications`(a), part 1**: bounded log-increments (`hyp:bounded`) imply the
conditionally sub-Gaussian hypothesis (`hyp:subgauss`) with `σSq_n = (lHi_n - lLo_n)^2 / 4`. -/
theorem isSubGaussianHyp_of_isBoundedLogHyp {E : ℕ → Ω → ℝ≥0∞} {c lLo lHi : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hbdd : IsBoundedLogHyp E lLo lHi ℱ P₁) (hE : ∀ n, Measurable[ℱ (n + 1)] (E n))
    (hc : IsDriftCertificate E c ℱ P₁) :
    IsSubGaussianHyp E c (fun n ω ↦ (lHi n ω - lLo n ω) ^ 2 / 4) ℱ P₁ := by
  obtain ⟨hlo_m, hhi_m, _, _⟩ := isBoundedLogHyp_iff.mp hbdd
  have hmaj := isMajorant_rung5Quad hbdd hE hc
  refine isSubGaussianHyp_iff.mpr ⟨fun n ↦ (((hhi_m n).sub (hlo_m n)).pow_const 2).div_const 4,
    fun _ _ ↦ by positivity, fun n s hs0 ↦ ?_⟩
  filter_upwards [(isMajorant_iff.mp hmaj).2.2.2 n s hs0 ENNReal.ofReal_lt_top] with ω hω
  rw [rung5QuadMajorant_def, boundedRange_def, EReal.coe_ennreal_ofReal,
    max_eq_left (by positivity : (0 : ℝ) ≤ (lHi n ω - lLo n ω) ^ 2 * s ^ 2 / 8)] at hω
  convert hω using 2
  ring

/-- **`lem:implications`(a), part 2**: bounded log-increments (`hyp:bounded`, with `lLo_n ≤ c_n`
a.s.) imply Freedman's hypothesis (`hyp:freedman`) with `b_n = lHi_n - lLo_n` and
`w_n = (lHi_n - lLo_n)^2`. -/
theorem isFreedmanHyp_of_isBoundedLogHyp {E : ℕ → Ω → ℝ≥0∞} {c lLo lHi : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hbdd : IsBoundedLogHyp E lLo lHi ℱ P₁) (hE : ∀ n, Measurable[ℱ (n + 1)] (E n))
    (hc : IsDriftCertificate E c ℱ P₁) (hlo_c : ∀ n, ∀ᵐ ω ∂P₁, lLo n ω ≤ c n ω) :
    IsFreedmanHyp E c (fun n ω ↦ lHi n ω - lLo n ω)
      (fun n ω ↦ (lHi n ω - lLo n ω) ^ 2) ℱ P₁ := by
  obtain ⟨hlo_m, hhi_m, hlt, hE_bd⟩ := isBoundedLogHyp_iff.mp hbdd
  refine isFreedmanHyp_iff.mpr ⟨fun n ↦ (hhi_m n).sub (hlo_m n),
    fun n ↦ ((hhi_m n).sub (hlo_m n)).pow_const 2,
    fun n ω ↦ sub_pos.mpr (hlt n ω), fun _ _ ↦ sq_nonneg _, fun n ↦ ?_, fun n ↦ ?_⟩
  · filter_upwards [hE_bd n, hbdd.ae_le_upper hE hc n] with ω ⟨hloE, _⟩ ⟨hc_hi, _⟩
    have hle : c n ω - (lHi n ω - lLo n ω) ≤ lLo n ω := by linarith
    exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hle)).trans hloE
  · have hpt : (fun ω ↦ ENNReal.ofReal ((logIncrementReal E n ω - c n ω) ^ 2)) ≤ᵐ[P₁]
        fun ω ↦ ENNReal.ofReal ((lHi n ω - lLo n ω) ^ 2) := by
      filter_upwards [hbdd.ae_logIncrementReal_mem_Icc n, hbdd.ae_le_upper hE hc n, hlo_c n] with
        ω ⟨_, hloL, hLhi⟩ ⟨hc_hi, _⟩ hlo_cω
      refine ENNReal.ofReal_le_ofReal ?_
      have habs : |logIncrementReal E n ω - c n ω| ≤ lHi n ω - lLo n ω := by
        rw [abs_le]; constructor <;> linarith
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hr2_m : Measurable[ℱ n] (fun ω ↦ ENNReal.ofReal ((lHi n ω - lLo n ω) ^ 2)) :=
      ENNReal.measurable_ofReal.comp (((hhi_m n).sub (hlo_m n)).pow_const 2)
    filter_upwards [condLExp_mono (mΩ := ℱ n) hpt] with ω hω
    rwa [condLExp_eq_self (ℱ.le n) P₁ hr2_m] at hω

/-- **`lem:implications`(a), part 3**: when the downward gap `d_n = c_n - lLo_n` is strictly
positive everywhere, bounded log-increments (`hyp:bounded`) imply Freedman's hypothesis
(`hyp:freedman`) with the tighter floor `b_n = c_n - lLo_n` and `w_n = (lHi_n - lLo_n)^2`. -/
theorem isFreedmanHyp_of_isBoundedLogHyp_slack {E : ℕ → Ω → ℝ≥0∞} {c lLo lHi : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hbdd : IsBoundedLogHyp E lLo lHi ℱ P₁) (hE : ∀ n, Measurable[ℱ (n + 1)] (E n))
    (hc : IsDriftCertificate E c ℱ P₁) (hd_pos : ∀ n ω, 0 < c n ω - lLo n ω) :
    IsFreedmanHyp E c (fun n ω ↦ c n ω - lLo n ω)
      (fun n ω ↦ (lHi n ω - lLo n ω) ^ 2) ℱ P₁ := by
  obtain ⟨hlo_m, hhi_m, _, hE_bd⟩ := isBoundedLogHyp_iff.mp hbdd
  have hlo_c : ∀ n, ∀ᵐ ω ∂P₁, lLo n ω ≤ c n ω := fun n ↦
    ae_of_all P₁ fun ω ↦ le_of_lt (sub_pos.mp (hd_pos n ω))
  have hF_full := isFreedmanHyp_of_isBoundedLogHyp hbdd hE hc hlo_c
  refine isFreedmanHyp_iff.mpr ⟨fun n ↦ (hc.measurable_pred n).sub (hlo_m n),
    fun n ↦ ((hhi_m n).sub (hlo_m n)).pow_const 2, hd_pos, fun _ _ ↦ sq_nonneg _, fun n ↦ ?_,
    (isFreedmanHyp_iff.mp hF_full).2.2.2.2.2⟩
  filter_upwards [hE_bd n] with ω ⟨hloE, _⟩
  simpa [sub_sub_cancel] using hloE

end PartA

/-! ### Part (b): Implications from Rung 3 (`hyp:freedman`) and composition with (a) -/

section PartB

/-- **`lem:implications`(b), part 1**: Freedman's hypothesis (`hyp:freedman`) implies the
conditionally sub-Gaussian hypothesis (`hyp:subgauss`) with
`σSq_n = max (Real.exp 1 * w_n) (2 * b_n^2)`. -/
theorem isSubGaussianHyp_of_isFreedmanHyp {E : ℕ → Ω → ℝ≥0∞} {c b w : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : IsDriftCertificate E c ℱ P₁) (hF : IsFreedmanHyp E c b w ℱ P₁) :
    IsSubGaussianHyp E c (fun n ω ↦ max (Real.exp 1 * w n ω) (2 * b n ω ^ 2)) ℱ P₁ := by
  obtain ⟨hb_m, hw_m, hb_pos, hw_nn, hfloor, _⟩ := isFreedmanHyp_iff.mp hF
  have hmaj := isMajorant_rung3 hE hE_lt hc hF
  refine isSubGaussianHyp_iff.mpr ⟨fun n ↦
      (measurable_const.mul (hw_m n)).max (measurable_const.mul ((hb_m n).pow_const 2)),
    fun n ω ↦ le_trans (by positivity) (le_max_right _ _), fun n s hs0 ↦ ?_⟩
  have hfl_pt : (fun ω ↦ ENNReal.ofReal (Real.exp (s * c n ω)) * E n ω ^ (-s)) ≤ᵐ[P₁]
      fun ω ↦ ENNReal.ofReal (Real.exp (s * b n ω)) := by
    filter_upwards [hfloor n] with ω hflω
    have hpow : E n ω ^ (-s) ≤ ENNReal.ofReal (Real.exp (-s * (c n ω - b n ω))) := by
      rw [← ofReal_exp_rpow]
      exact ENNReal.rpow_le_rpow_of_nonpos hflω (neg_nonpos.mpr hs0)
    calc
      ENNReal.ofReal (Real.exp (s * c n ω)) * E n ω ^ (-s)
          ≤ ENNReal.ofReal (Real.exp (s * c n ω)) *
              ENNReal.ofReal (Real.exp (-s * (c n ω - b n ω))) := mul_le_mul_right hpow _
      _ = ENNReal.ofReal (Real.exp (s * b n ω)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 2; ring
  have hsb_m : Measurable[ℱ n] (fun ω ↦ ENNReal.ofReal (Real.exp (s * b n ω))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (hb_m n)))
  have hcgf_fl : ∀ᵐ ω ∂P₁, anchoredCondCGF P₁ ℱ E c n s ω ≤ ((s * b n ω : ℝ) : EReal) := by
    filter_upwards [condLExp_mono (mΩ := ℱ n) hfl_pt] with ω hω
    rw [condLExp_eq_self (ℱ.le n) P₁ hsb_m] at hω
    rw [anchoredCondCGF_def, anchoredCondMGF_def]
    have hlog := ENNReal.logOrderIso.monotone hω
    simpa [ENNReal.logOrderIso_apply, ENNReal.log_ofReal_of_pos (Real.exp_pos _),
      Real.log_exp] using hlog
  filter_upwards [(isMajorant_iff.mp hmaj).2.2.2 n s hs0 ENNReal.ofReal_lt_top, hcgf_fl] with
      ω hmajω hflω
  have hb0 : 0 < b n ω := hb_pos n ω
  have hw0 : 0 ≤ w n ω := hw_nn n ω
  set z : ℝ := s * b n ω
  have hz0 : 0 ≤ z := mul_nonneg hs0 hb0.le
  rcases le_or_gt z 1 with hz1 | hz1
  · have hexp_rem : Real.exp z - z - 1 ≤ z ^ 2 * Real.exp 1 / 2 := by
      have h1 := exp_sub_sub_one_le_sq_mul_exp_div_two hz0
      have h2 : Real.exp z ≤ Real.exp 1 := Real.exp_le_exp.mpr hz1
      nlinarith [sq_nonneg z]
    have hrem_nn : 0 ≤ Real.exp z - z - 1 := by linarith [Real.add_one_le_exp z]
    have hr3_nn : 0 ≤ w n ω / b n ω ^ 2 * (Real.exp z - z - 1) :=
      mul_nonneg (div_nonneg hw0 (sq_nonneg _)) hrem_nn
    rw [rung3Majorant_def, EReal.coe_ennreal_ofReal, max_eq_left hr3_nn] at hmajω
    refine hmajω.trans (EReal.coe_le_coe_iff.mpr ?_)
    have hstep : w n ω / b n ω ^ 2 * (Real.exp z - z - 1) ≤ Real.exp 1 * w n ω * s ^ 2 / 2 := by
      calc
        w n ω / b n ω ^ 2 * (Real.exp z - z - 1)
            ≤ w n ω / b n ω ^ 2 * (z ^ 2 * Real.exp 1 / 2) :=
              mul_le_mul_of_nonneg_left hexp_rem (div_nonneg hw0 (sq_nonneg _))
        _ = Real.exp 1 * w n ω * s ^ 2 / 2 := by
              dsimp [z]; field_simp [hb0.ne']
    have hmax : Real.exp 1 * w n ω * s ^ 2 / 2 ≤
        max (Real.exp 1 * w n ω) (2 * b n ω ^ 2) * s ^ 2 / 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg s)) zero_le_two
    exact hstep.trans hmax
  · refine hflω.trans (EReal.coe_le_coe_iff.mpr ?_)
    have hstep : z ≤ 2 * b n ω ^ 2 * s ^ 2 / 2 := by
      have hsq : z ≤ z ^ 2 := by nlinarith
      linarith [show 2 * b n ω ^ 2 * s ^ 2 / 2 = z ^ 2 by dsimp [z]; ring]
    have hmax : 2 * b n ω ^ 2 * s ^ 2 / 2 ≤
        max (Real.exp 1 * w n ω) (2 * b n ω ^ 2) * s ^ 2 / 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg s)) zero_le_two
    exact hstep.trans hmax

/-- **`lem:implications`(b), part 4**: Freedman's hypothesis (`hyp:freedman`) implies the Rung
`2''` hypothesis (`hyp:crash2`) for every `a > 0`, with `K_n = exp (a * b_n)` and `w_{0,n} = w_n`.
-/
theorem isCrashTwoHyp_of_isFreedmanHyp {E : ℕ → Ω → ℝ≥0∞} {c b w : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hF : IsFreedmanHyp E c b w ℱ P₁) {a : ℝ} (ha : 0 < a) :
    IsCrashTwoHyp E c a (fun n ω ↦ Real.exp (a * b n ω)) w ℱ P₁ := by
  obtain ⟨hb_m, hw_m, _, hw_nn, hfloor, hw_bd⟩ := isFreedmanHyp_iff.mp hF
  refine isCrashTwoHyp_iff.mpr ⟨isCrashTail_iff.mpr ⟨ha,
    fun n ↦ Real.measurable_exp.comp (measurable_const.mul (hb_m n)),
    fun _ _ ↦ (Real.exp_pos _).le, fun n x _ ↦ ?_⟩, hw_m, hw_nn, hw_bd⟩
  let B : Set Ω := {ω | logIncrement E n ω ≤ ((c n ω - x : ℝ) : EReal)}
  have hpt : B.indicator (1 : Ω → ℝ≥0∞)
      ≤ᵐ[P₁] fun ω ↦ ENNReal.ofReal (Real.exp (a * b n ω) * Real.exp (-a * x)) := by
    filter_upwards [hfloor n] with ω hflω
    by_cases hmem : ω ∈ B
    · have hlog : ((c n ω - b n ω : ℝ) : EReal) ≤ logIncrement E n ω := by
        have h := ENNReal.logOrderIso.monotone hflω
        simpa [ENNReal.logOrderIso_apply, ENNReal.log_ofReal_of_pos (Real.exp_pos _),
          Real.log_exp, logIncrement_def] using h
      have hxb : x ≤ b n ω := by
        have hle := EReal.coe_le_coe_iff.mp (hlog.trans hmem)
        linarith
      rw [Set.indicator_of_mem hmem, Pi.one_apply, ← ENNReal.ofReal_one, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by nlinarith))
    · rw [Set.indicator_of_notMem hmem]; exact zero_le
  have hK_m : Measurable[ℱ n]
      (fun ω ↦ ENNReal.ofReal (Real.exp (a * b n ω) * Real.exp (-a * x))) :=
    ENNReal.measurable_ofReal.comp
      ((Real.measurable_exp.comp (measurable_const.mul (hb_m n))).mul measurable_const)
  filter_upwards [condLExp_mono (mΩ := ℱ n) hpt] with ω hω
  rwa [condLExp_eq_self (ℱ.le n) P₁ hK_m] at hω

/-- **`lem:implications`(e), part 1**: Rung `2''` (`hyp:crash2`) implies Rung `2` (`hyp:crash`)
with `p = 2` and `M_{2,n} = w_{0,n}`. -/
theorem isCrashHyp_of_isCrashTwoHyp {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {a : ℝ}
    {K w0 : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω}
    (hC2 : IsCrashTwoHyp E c a K w0 ℱ P₁) :
    IsCrashHyp E c a 2 K w0 ℱ P₁ := by
  obtain ⟨hcrash, hw0_m, hw0_nn, hw0_bd⟩ := isCrashTwoHyp_iff.mp hC2
  refine isCrashHyp_iff.mpr ⟨by norm_num, by norm_num, hcrash, hw0_m, hw0_nn, fun n ↦ ?_⟩
  have hpt : (fun ω ↦ ENNReal.ofReal ((max (logIncrementReal E n ω - c n ω) 0) ^ (2 : ℝ))) ≤ᵐ[P₁]
      fun ω ↦ ENNReal.ofReal ((logIncrementReal E n ω - c n ω) ^ 2) := by
    refine ae_of_all P₁ fun ω ↦ ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_two]
    rcases le_total (logIncrementReal E n ω - c n ω) 0 with hle | hge
    · rw [max_eq_right hle, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [max_eq_left hge]
  exact (condLExp_mono (mΩ := ℱ n) hpt).trans (hw0_bd n)

/-- **`lem:implications`(b), part 2**: Freedman's hypothesis (`hyp:freedman`) implies the Rung `2`
hypothesis (`hyp:crash`) for every `a > 0`, with `p = 2`, `K_n = exp (a * b_n)`, and
`M_{2,n} = w_n`. -/
theorem isCrashHyp_of_isFreedmanHyp {E : ℕ → Ω → ℝ≥0∞} {c b w : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hF : IsFreedmanHyp E c b w ℱ P₁) {a : ℝ} (ha : 0 < a) :
    IsCrashHyp E c a 2 (fun n ω ↦ Real.exp (a * b n ω)) w ℱ P₁ :=
  isCrashHyp_of_isCrashTwoHyp (isCrashTwoHyp_of_isFreedmanHyp hF ha)

/-- **`lem:implications`(b), part 3**: Freedman's hypothesis (`hyp:freedman`) implies Cramér's
condition (`hyp:cramer`) for every `s₀ > 0`, with `ρ_n = exp (-s₀ * c_n + s₀ * b_n)`. -/
theorem isCramerHyp_of_isFreedmanHyp {E : ℕ → Ω → ℝ≥0∞} {c b w : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hc_m : ∀ n, Measurable[ℱ n] (c n)) (hF : IsFreedmanHyp E c b w ℱ P₁)
    {s₀ : ℝ} (hs₀ : 0 < s₀) :
    IsCramerHyp E s₀ (fun n ω ↦ Real.exp (-s₀ * c n ω + s₀ * b n ω)) ℱ P₁ := by
  obtain ⟨hb_m, _, _, _, hfloor, _⟩ := isFreedmanHyp_iff.mp hF
  refine isCramerHyp_iff.mpr ⟨hs₀, fun n ↦
      Real.measurable_exp.comp ((measurable_const.mul (hc_m n)).add
        (measurable_const.mul (hb_m n))),
    fun _ _ ↦ Real.exp_pos _, fun n ↦ ?_⟩
  have hpt : (fun ω ↦ E n ω ^ (-s₀)) ≤ᵐ[P₁]
      fun ω ↦ ENNReal.ofReal (Real.exp (-s₀ * c n ω + s₀ * b n ω)) := by
    filter_upwards [hfloor n] with ω hflω
    have hpow := ENNReal.rpow_le_rpow_of_nonpos hflω (neg_nonpos.mpr hs₀.le)
    rw [ofReal_exp_rpow] at hpow
    convert hpow using 3
    ring
  have hρ_m : Measurable[ℱ n]
      (fun ω ↦ ENNReal.ofReal (Real.exp (-s₀ * c n ω + s₀ * b n ω))) :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ((measurable_const.mul (hc_m n)).add
        (measurable_const.mul (hb_m n))))
  filter_upwards [condLExp_mono (mΩ := ℱ n) hpt] with ω hω
  rwa [condLExp_eq_self (ℱ.le n) P₁ hρ_m] at hω

/-- **`lem:implications`(b), part 5 (composition with (a))**: bounded log-increments
(`hyp:bounded`, with `lLo_n ≤ c_n` a.s.) imply Rung `2''` (`hyp:crash2`) for every `a > 0`,
with `K_n = exp (a * (lHi_n - lLo_n))` and `w_{0,n} = (lHi_n - lLo_n)^2`. -/
theorem isCrashTwoHyp_of_isBoundedLogHyp {E : ℕ → Ω → ℝ≥0∞} {c lLo lHi : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hbdd : IsBoundedLogHyp E lLo lHi ℱ P₁) (hE : ∀ n, Measurable[ℱ (n + 1)] (E n))
    (hc : IsDriftCertificate E c ℱ P₁) (hlo_c : ∀ n, ∀ᵐ ω ∂P₁, lLo n ω ≤ c n ω)
    {a : ℝ} (ha : 0 < a) :
    IsCrashTwoHyp E c a (fun n ω ↦ Real.exp (a * (lHi n ω - lLo n ω)))
      (fun n ω ↦ (lHi n ω - lLo n ω) ^ 2) ℱ P₁ :=
  isCrashTwoHyp_of_isFreedmanHyp (isFreedmanHyp_of_isBoundedLogHyp hbdd hE hc hlo_c) ha

end PartB

/-! ### Part (c): Implications from Rung 4 (`hyp:subgauss`) -/

section PartC

/-- **`lem:implications`(c), part 1**: conditionally sub-Gaussian lower tails (`hyp:subgauss`)
imply Cramér's condition (`hyp:cramer`) for every `s₀ > 0`, with
`ρ_n = exp (-s₀ * c_n + σSq_n * s₀^2 / 2)`. -/
theorem isCramerHyp_of_isSubGaussianHyp {E : ℕ → Ω → ℝ≥0∞} {c σSq : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable (E n)) (hc_m : ∀ n, Measurable[ℱ n] (c n))
    (hSG : IsSubGaussianHyp E c σSq ℱ P₁) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    IsCramerHyp E s₀ (fun n ω ↦ Real.exp (-s₀ * c n ω + σSq n ω * s₀ ^ 2 / 2)) ℱ P₁ := by
  obtain ⟨hσ_m, _, hbd⟩ := isSubGaussianHyp_iff.mp hSG
  refine isCramerHyp_iff.mpr ⟨hs₀, fun n ↦
      Real.measurable_exp.comp ((measurable_const.mul (hc_m n)).add
        (((hσ_m n).mul_const (s₀ ^ 2)).div_const 2)),
    fun _ _ ↦ Real.exp_pos _, fun n ↦
      condLExp_rpow_neg_le_of_anchoredCondCGF_le (hE n) (hc_m n) (hbd n s₀ hs₀.le)⟩

/-- **`lem:implications`(c), part 2**: conditionally sub-Gaussian lower tails (`hyp:subgauss`)
imply the crash-tail half (`eq:h2`) of `hyp:crash` for every `a > 0`, with
`K_n = exp (a^2 * σSq_n / 2)` (via conditional Markov at tilt `a`). -/
theorem isCrashTail_of_isSubGaussianHyp {E : ℕ → Ω → ℝ≥0∞} {c σSq : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω}
    (hE : ∀ n, Measurable (E n)) (hc_m : ∀ n, Measurable[ℱ n] (c n))
    (hSG : IsSubGaussianHyp E c σSq ℱ P₁) {a : ℝ} (ha : 0 < a) :
    IsCrashTail E c a (fun n ω ↦ Real.exp (a ^ 2 * σSq n ω / 2)) ℱ P₁ := by
  obtain ⟨hσ_m, _, hbd⟩ := isSubGaussianHyp_iff.mp hSG
  refine isCrashTail_iff.mpr ⟨ha,
    fun n ↦ Real.measurable_exp.comp ((measurable_const.mul (hσ_m n)).div_const 2),
    fun _ _ ↦ (Real.exp_pos _).le, fun n x _ ↦ ?_⟩
  let B : Set Ω := {ω | logIncrement E n ω ≤ ((c n ω - x : ℝ) : EReal)}
  have hpt : B.indicator (1 : Ω → ℝ≥0∞) ≤ᵐ[P₁]
      fun ω ↦ ENNReal.ofReal (Real.exp (-a * x)) *
        (ENNReal.ofReal (Real.exp (a * c n ω)) * E n ω ^ (-a)) := by
    refine ae_of_all P₁ fun ω ↦ ?_
    by_cases hmem : ω ∈ B
    · simp only [Set.indicator_of_mem hmem, Pi.one_apply]
      have hE_le : E n ω ≤ ENNReal.ofReal (Real.exp (c n ω - x)) := by
        have hmem' : ENNReal.log (E n ω) ≤ ((c n ω - x : ℝ) : EReal) := by
          simpa only [B, mem_ofPred_eq, logIncrement_def] using hmem
        have h := EReal.expOrderIso.monotone hmem'
        simpa only [EReal.expOrderIso_apply, ENNReal.exp_log, EReal.exp_coe] using h
      have hpow : ENNReal.ofReal (Real.exp (-a * (c n ω - x))) ≤ E n ω ^ (-a) := by
        rw [← ofReal_exp_rpow]
        exact ENNReal.rpow_le_rpow_of_nonpos hE_le (neg_nonpos.mpr ha.le)
      calc
        (1 : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-a * x)) *
            (ENNReal.ofReal (Real.exp (a * c n ω)) *
              ENNReal.ofReal (Real.exp (-a * (c n ω - x)))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← Real.exp_add, ← Real.exp_add,
            show -a * x + (a * c n ω + -a * (c n ω - x)) = 0 by ring, Real.exp_zero,
            ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal (Real.exp (-a * x)) *
            (ENNReal.ofReal (Real.exp (a * c n ω)) * E n ω ^ (-a)) :=
          mul_le_mul_right (mul_le_mul_right hpow _) _
    · rw [Set.indicator_of_notMem hmem]; exact zero_le
  have hF_m : Measurable (fun ω ↦ ENNReal.ofReal (Real.exp (a * c n ω)) * E n ω ^ (-a)) :=
    (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul ((hc_m n).mono (ℱ.le n) le_rfl)))).mul
      ((hE n).pow_const (-a))
  have hsm := condLExp_smul (P := P₁) (mΩ := ℱ n)
    (fun ω ↦ ENNReal.ofReal (Real.exp (a * c n ω)) * E n ω ^ (-a)) hF_m.aemeasurable
    (ENNReal.ofReal (Real.exp (-a * x)))
  filter_upwards [condLExp_mono (mΩ := ℱ n) hpt, hsm, hbd n a ha.le] with ω hmono hsmω hcgfω
  rw [anchoredCondCGF_def] at hcgfω
  have hmgf : anchoredCondMGF P₁ ℱ E c n a ω ≤ ENNReal.ofReal (Real.exp (σSq n ω * a ^ 2 / 2)) := by
    have h := EReal.expOrderIso.monotone hcgfω
    simpa [EReal.expOrderIso_apply, ENNReal.exp_log, EReal.exp_coe] using h
  have hsm' : P₁⁻[fun ω' ↦ ENNReal.ofReal (Real.exp (-a * x)) *
        (ENNReal.ofReal (Real.exp (a * c n ω')) * E n ω' ^ (-a)) | ℱ n] ω =
      ENNReal.ofReal (Real.exp (-a * x)) * anchoredCondMGF P₁ ℱ E c n a ω := by
    have hsm_fun : (ENNReal.ofReal (Real.exp (-a * x)) •
          fun ω' ↦ ENNReal.ofReal (Real.exp (a * c n ω')) * E n ω' ^ (-a)) =
        fun ω' ↦ ENNReal.ofReal (Real.exp (-a * x)) *
          (ENNReal.ofReal (Real.exp (a * c n ω')) * E n ω' ^ (-a)) := by
      ext ω'; rfl
    rw [← hsm_fun, hsmω, anchoredCondMGF_def]; rfl
  calc
    P₁⁻[B.indicator (1 : Ω → ℝ≥0∞) | ℱ n] ω
        ≤ P₁⁻[fun ω' ↦ ENNReal.ofReal (Real.exp (-a * x)) *
            (ENNReal.ofReal (Real.exp (a * c n ω')) * E n ω' ^ (-a)) | ℱ n] ω := hmono
    _ = ENNReal.ofReal (Real.exp (-a * x)) * anchoredCondMGF P₁ ℱ E c n a ω := hsm'
    _ ≤ ENNReal.ofReal (Real.exp (-a * x)) *
          ENNReal.ofReal (Real.exp (σSq n ω * a ^ 2 / 2)) := mul_le_mul_right hmgf _
    _ = ENNReal.ofReal (Real.exp (a ^ 2 * σSq n ω / 2) * Real.exp (-a * x)) := by
          rw [mul_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1; congr 1; congr 1; ring

end PartC

/-! ### Part (d): Implication from Rung 2 (`hyp:crash`) to Rung 1 (`hyp:cramer`) -/

section PartD

/-- **`lem:implications`(d)**: Rung `2` (`hyp:crash`) implies Cramér's condition (`hyp:cramer`)
for every `s₀ ∈ (0, a)`, with `ρ_n = exp (-s₀ * c_n + (rung2Majorant a p K M n s₀).toReal)`. -/
theorem isCramerHyp_of_isCrashHyp {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {a p : ℝ}
    {K M : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : IsDriftCertificate E c ℱ P₁) (hC : IsCrashHyp E c a p K M ℱ P₁)
    {s₀ : ℝ} (hs₀_pos : 0 < s₀) (hs₀_lt : s₀ < a) :
    IsCramerHyp E s₀
      (fun n ω ↦ Real.exp (-s₀ * c n ω + (rung2Majorant a p K M n s₀ ω).toReal)) ℱ P₁ := by
  have ha : 0 < a := lt_trans hs₀_pos hs₀_lt
  have hs₀_enn : ENNReal.ofReal s₀ < ENNReal.ofReal a :=
    (ENNReal.ofReal_lt_ofReal_iff ha).mpr hs₀_lt
  have hmaj := isMajorant_rung2 hE hE_lt hc hC
  refine isCramerHyp_iff.mpr ⟨hs₀_pos, fun n ↦
      Real.measurable_exp.comp ((measurable_const.mul (hc.measurable_pred n)).add
        (ENNReal.measurable_toReal.comp
          ((isMajorant_iff.mp hmaj).2.1 n s₀ hs₀_pos.le hs₀_enn))),
    fun _ _ ↦ Real.exp_pos _, fun n ↦ ?_⟩
  refine condLExp_rpow_neg_le_of_anchoredCondCGF_le (hE n) (hc.measurable_pred n) ?_
  filter_upwards [(isMajorant_iff.mp hmaj).2.2.2 n s₀ hs₀_pos.le hs₀_enn] with ω hω
  have hne : rung2Majorant a p K M n s₀ ω ≠ ⊤ := by
    rw [rung2Majorant_def]; exact ENNReal.ofReal_ne_top
  rw [← EReal.coe_ennreal_toReal hne] at hω
  exact hω

end PartD

/-! ### Part (e): Implication from Rung `2''` (`hyp:crash2`) to Bernstein moments (`rem:rung3prime`)
-/

section PartE

/-- **`lem:implications`(e), part 2**: Rung `2''` (`hyp:crash2`) implies the Bernstein conditional
moment condition (`rem:rung3prime`) with `τ = 1 / a` and
`w_n = max w_{0,n} (2 * K_n / a^2)`. -/
theorem isBernsteinMomentsHyp_of_isCrashTwoHyp {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {a : ℝ}
    {K w0 : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable (E n)) (hc_m : ∀ n, Measurable[ℱ n] (c n))
    (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤) (hC2 : IsCrashTwoHyp E c a K w0 ℱ P₁) :
    IsBernsteinMomentsHyp E c (fun n ω ↦ max (w0 n ω) (2 * K n ω / a ^ 2)) (1 / a) ℱ P₁ := by
  obtain ⟨hcrash, hw0_m, hw0_nn, hw0_bd⟩ := isCrashTwoHyp_iff.mp hC2
  have ha : 0 < a := hcrash.a_pos
  have hE_pos : ∀ n, ∀ᵐ ω ∂P₁, 0 < E n ω := fun n ↦ hcrash.ae_pos hE n
  refine isBernsteinMomentsHyp_iff.mpr ⟨one_div_pos.mpr ha,
    fun n ↦ (hw0_m n).max ((measurable_const.mul (hcrash.measurable_K n)).div_const (a ^ 2)),
    fun n ω ↦ le_trans (hw0_nn n ω) (le_max_left _ _), fun n ↦ ?_, fun n k hk ↦ ?_⟩
  · filter_upwards [hw0_bd n] with ω hω
    exact hω.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · let g : ℝ → ℝ := fun x ↦ (k : ℝ) * x ^ (k - 1)
    have hg_cont : Continuous g := by fun_prop
    have hg_nn : ∀ x > 0, 0 ≤ g x := fun x hx ↦
      mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hx.le _)
    have hg_int : ∀ y > 0, IntervalIntegrable g volume 0 y := fun y _ ↦
      hg_cont.intervalIntegrable 0 y
    have hg_exp : IntegrableOn (fun x : ℝ ↦ g x * Real.exp (-a * x)) (Ioi 0) volume := by
      have h0 : IntegrableOn (fun x : ℝ ↦ (k : ℝ) * (x ^ (k - 1) * Real.exp (-(a * x))))
          (Ioi 0) volume :=
        (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (k - 1) ha).const_mul (k : ℝ)
      refine h0.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      dsimp [g]; rw [neg_mul]; ring
    have hg_val : ∫ x in Ioi (0 : ℝ), g x * Real.exp (-a * x) = (k.factorial : ℝ) / a ^ k := by
      have hEq : (fun x : ℝ ↦ g x * Real.exp (-a * x)) =
          fun x : ℝ ↦ (k : ℝ) * (x ^ (k - 1) * Real.exp (-(a * x))) := by
        ext x; dsimp [g]; rw [neg_mul]; ring
      rw [hEq, integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi (k - 1) ha]
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
      have hfac : (k : ℝ) * ((k - 1).factorial : ℝ) = (k.factorial : ℝ) := by
        have hnat : k * (k - 1).factorial = k.factorial := by
          conv_rhs => rw [← hk1, Nat.factorial_succ, hk1]
        exact_mod_cast hnat
      rw [hk1, ← mul_div_assoc, hfac]
    have hlc := condLExp_layercake_le_of_crashTail hE hc_m hE_pos hE_lt hcrash n
      hg_cont.measurable hg_nn hg_int hg_exp
    have hint_pow : ∀ y : ℝ, 0 ≤ y → ∫ x in (0 : ℝ)..y, g x = y ^ k := fun y _ ↦ by
      have hderiv : ∀ x ∈ uIcc (0 : ℝ) y, HasDerivAt (fun t : ℝ ↦ t ^ k) (g x) x := fun x _ ↦ by
        simpa [g] using hasDerivAt_pow k x
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable 0 y),
        zero_pow (by omega : k ≠ 0), sub_zero]
    have hcongr : P₁⁻[fun ω ↦ logExcessNeg E c n ω ^ k | ℱ n] =ᵐ[P₁]
        P₁⁻[fun ω ↦ ENNReal.ofReal
          (∫ x in (0 : ℝ)..(max (c n ω - logIncrementReal E n ω) 0), g x) | ℱ n] := by
      refine condLExp_congr_ae ?_
      filter_upwards [hE_pos n, hE_lt n] with ω hpos hlt
      rw [logExcessNeg_of_pos_lt_top hpos hlt, hint_pow _ (le_max_right _ _)]
      rcases le_total (c n ω - logIncrementReal E n ω) 0 with hle | hge
      · rw [ENNReal.ofReal_of_nonpos hle, max_eq_right hle, zero_pow (by omega : k ≠ 0),
          zero_pow (by omega : k ≠ 0), ENNReal.ofReal_zero]
      · rw [max_eq_left hge, ← ENNReal.ofReal_pow hge]
    filter_upwards [hcongr, hlc] with ω hEq hlcω
    rw [hEq]
    refine hlcω.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hg_val]
    have hident : K n ω * ((k.factorial : ℝ) / a ^ k) =
        (k.factorial : ℝ) / 2 * (2 * K n ω / a ^ 2) * (1 / a) ^ (k - 2) := by
      have hk2 : a ^ k = a ^ 2 * a ^ (k - 2) := by
        rw [← pow_add, show 2 + (k - 2) = k by omega]
      rw [hk2, one_div_pow]
      field_simp [ha.ne']
    rw [hident]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      (by positivity)

end PartE

/-! ### Part (f): Implications involving Rung `4'` (`hyp:tiltvar`) -/

section PartF

/-- **`lem:implications`(f), part 1**: bounded tilted variance (`hyp:tiltvar`) with `sMax = ⊤`
implies the conditionally sub-Gaussian hypothesis (`hyp:subgauss`) with `σSq_n = v_n`. -/
theorem isSubGaussianHyp_of_isTiltedVarianceHyp {E : ℕ → Ω → ℝ≥0∞} {c v : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n, Measurable[ℱ (n + 1)] (E n)) (hE_lt : ∀ n, ∀ᵐ ω ∂P₁, E n ω < ⊤)
    (hc : IsDriftCertificate E c ℱ P₁) (hTV : IsTiltedVarianceHyp E c ⊤ v ℱ P₁) :
    IsSubGaussianHyp E c v ℱ P₁ := by
  obtain ⟨_, hv_m, hv_nn, _, _⟩ := isTiltedVarianceHyp_iff.mp hTV
  have hmaj := isMajorant_rung4p hE hE_lt hc hTV
  refine isSubGaussianHyp_iff.mpr ⟨hv_m, hv_nn, fun n s hs0 ↦ ?_⟩
  filter_upwards [(isMajorant_iff.mp hmaj).2.2.2 n s hs0 ENNReal.ofReal_lt_top] with ω hω
  have hnn : 0 ≤ v n ω * s ^ 2 / 2 :=
    div_nonneg (mul_nonneg (hv_nn n ω) (sq_nonneg s)) zero_le_two
  rwa [rung4PrimeMajorant_def, EReal.coe_ennreal_ofReal, max_eq_left hnn] at hω

/-- **`lem:implications`(f), part 2**: bounded log-increments (`hyp:bounded`) imply bounded tilted
variance (`hyp:tiltvar`) with `sMax = ⊤` and `v_n = (lHi_n - lLo_n)^2 / 4`, because every tilted
conditional law `Q_{n,s}` stays supported on `[lLo_n, lHi_n]` and therefore has variance at most
`(lHi_n - lLo_n)^2 / 4` by Popoviciu's inequality. -/
theorem isTiltedVarianceHyp_of_isBoundedLogHyp {E : ℕ → Ω → ℝ≥0∞} {c lLo lHi : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hbdd : IsBoundedLogHyp E lLo lHi ℱ P₁) (hE : ∀ n, Measurable[ℱ (n + 1)] (E n))
    (hc_m : ∀ n, Measurable[ℱ n] (c n)) :
    IsTiltedVarianceHyp E c ⊤ (fun n ω ↦ (lHi n ω - lLo n ω) ^ 2 / 4) ℱ P₁ := by
  obtain ⟨hlo_m, hhi_m, hlt, hE_bd⟩ := isBoundedLogHyp_iff.mp hbdd
  refine isTiltedVarianceHyp_iff.mpr ⟨ENNReal.zero_lt_top,
    fun n ↦ (((hhi_m n).sub (hlo_m n)).pow_const 2).div_const 4,
    fun _ _ ↦ by positivity, fun n s hs0 _ ↦ ?_, fun n s hs0 _ ↦ ?_⟩
  · have hpt : (fun ω ↦ ENNReal.ofReal (Real.exp (s * c n ω)) * E n ω ^ (-s)) ≤ᵐ[P₁]
        fun ω ↦ ENNReal.ofReal (Real.exp (s * (c n ω - lLo n ω))) := by
      filter_upwards [hE_bd n] with ω ⟨hloE, _⟩
      have hpow : E n ω ^ (-s) ≤ ENNReal.ofReal (Real.exp (-s * lLo n ω)) := by
        rw [← ofReal_exp_rpow]
        exact ENNReal.rpow_le_rpow_of_nonpos hloE (neg_nonpos.mpr hs0)
      calc
        ENNReal.ofReal (Real.exp (s * c n ω)) * E n ω ^ (-s)
            ≤ ENNReal.ofReal (Real.exp (s * c n ω)) *
                ENNReal.ofReal (Real.exp (-s * lLo n ω)) := mul_le_mul_right hpow _
        _ = ENNReal.ofReal (Real.exp (s * (c n ω - lLo n ω))) := by
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
              congr 2; ring
    have hb_m : Measurable[ℱ n] (fun ω ↦ ENNReal.ofReal (Real.exp (s * (c n ω - lLo n ω)))) :=
      ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_const.mul ((hc_m n).sub (hlo_m n))))
    filter_upwards [condLExp_mono (mΩ := ℱ n) hpt] with ω hω
    rw [condLExp_eq_self (ℱ.le n) P₁ hb_m] at hω
    rw [anchoredCondMGF_def]
    exact hω.trans_lt ENNReal.ofReal_lt_top
  · filter_upwards [ae_condLogLaw_mem_Icc_of_isBoundedLogHyp hbdd hE n] with ω hsupp
    have htilt_eq : tiltedCondLogLaw E ℱ P₁ n s ω =
        (condLogLaw E ℱ P₁ n ω).tilted (fun y ↦ -s * y) := by
      simpa only [sub_zero] using tiltedCondLogLaw_eq_tilted_sub E (fun _ _ ↦ 0) ℱ P₁ n s ω
    rw [htilt_eq]
    have hint_exp : Integrable (fun y : ℝ ↦ Real.exp (-s * y)) (condLogLaw E ℱ P₁ n ω) := by
      refine Integrable.of_bound
        (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
        (Real.exp (-s * lLo n ω)) ?_
      filter_upwards [hsupp] with y ⟨hlo, _⟩
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hprob : IsProbabilityMeasure ((condLogLaw E ℱ P₁ n ω).tilted (fun y ↦ -s * y)) :=
      isProbabilityMeasure_tilted hint_exp
    have hsupp_tilt : ∀ᵐ y ∂((condLogLaw E ℱ P₁ n ω).tilted (fun y ↦ -s * y)),
        y ∈ Icc (lLo n ω) (lHi n ω) :=
      (tilted_absolutelyContinuous (condLogLaw E ℱ P₁ n ω) (fun y ↦ -s * y)) hsupp
    exact evariance_id_le_of_ae_mem_Icc (hlt n ω).le hsupp_tilt

end PartF

end Papers.arxiv_2609_27766
