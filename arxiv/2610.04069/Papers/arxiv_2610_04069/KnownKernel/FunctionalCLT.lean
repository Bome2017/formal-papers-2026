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

public import Papers.arxiv_2610_04069.KnownKernel.MixingAndCov

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Gaussian.Continuity

/-!
# Known-Kernel Look-Ahead Estimators: Functional Central Limit Theorem

Formalizes Proposition 2.9 (`prop:clt-functional`) of Section 2 (`sec-theory-known-kernel.tex`)
and Appendix 1 (`appendix1.tex`) in `arXiv:2610.04069v1`:

* `asymptoticVarFun` and `asymptoticVarFun_def`: series formula for `σ_k^2(f)`.
* `summable_asymptoticVarFun_series`: absolute geometric summability for every `f ∈ L²(π)`.
* `asymptoticVarFun_eq_asymptoticVariance`: equality with `P.asymptoticVariance` for bounded `f`.
* `asymptoticVarFun_nonneg`: nonnegativity for every `f ∈ L²(π)` by bounded `L²(π)` truncation.
* `prop_2_9_clt_functional`: `√n (\hat{π}_n^k(f) - π(f)) →_d 𝓝(0, σ_k^2(f))` for all `f ∈ L²(π)`
  without boundedness hypotheses, including degenerate `σ_k^2(f) = 0`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_04069

private lemma abs_integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {a b : α → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    |∫ x, a x * b x ∂μ| ≤
      Real.sqrt (∫ x, a x ^ 2 ∂μ) * Real.sqrt (∫ x, b x ^ 2 ∂μ) := by
  have hinner (u v : α → ℝ) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
      inner ℝ (hu.toLp u) (hv.toLp v) = ∫ x, u x * v x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
    rw [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]
  have hnorm (u : α → ℝ) (hu : MemLp u 2 μ) :
      ‖hu.toLp u‖ = Real.sqrt (∫ x, u x ^ 2 ∂μ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, hinner u u hu hu]
    simp_rw [sq]
  simpa only [hinner a b ha hb, hnorm a ha, hnorm b hb] using
    abs_real_inner_le_norm (ha.toLp a) (hb.toLp b)

private lemma integral_sub_mean_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : MemLp g 2 μ) :
    ∫ x, (g x - ∫ z, g z ∂μ) ^ 2 ∂μ ≤ ∫ x, g x ^ 2 ∂μ := by
  rw [← variance_eq_integral hg.aemeasurable, variance_eq_sub hg]
  exact sub_le_self _ (sq_nonneg _)

private lemma sqrt_pow_of_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    Real.sqrt (r ^ n) = (Real.sqrt r) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hr n), ih, pow_succ]

section Proposition2_9

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳]
  [MeasurableSpace Ω]

private lemma integral_sq_integralOp_centered_le {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {f : 𝒳 → ℝ} (hf : MemLp f 2 π) (k : ℕ) :
    ∫ y, ((P ^ k).integralOp f y - ∫ w, f w ∂π) ^ 2 ∂π ≤ ∫ z, f z ^ 2 ∂π := by
  calc ∫ y, ((P ^ k).integralOp f y - ∫ w, f w ∂π) ^ 2 ∂π
      = ∫ y, ((P ^ k).integralOp f y - ∫ w, (P ^ k).integralOp f w ∂π) ^ 2 ∂π := by
        rw [integral_integralOp_pow_eq hπ hf k]
    _ ≤ ∫ y, ((P ^ k).integralOp f y) ^ 2 ∂π :=
        integral_sub_mean_sq_le (memLp_integralOp_pow hπ hf k)
    _ ≤ ∫ z, f z ^ 2 ∂π := integral_sq_integralOp_pow_le hπ hf k

/-- Asymptotic variance `σ_k^2(f)` of `lookAheadFunEst P X k n f` under stationary `P`. -/
def asymptoticVarFun (P : Kernel 𝒳 𝒳) (π : Measure 𝒳) (k : ℕ) (f : 𝒳 → ℝ) : ℝ :=
  (∑' y : 𝒳, π.real {y} * ((P ^ k).integralOp f y) ^ 2) - (∫ y, f y ∂π) ^ 2 +
    2 * ∑' i : ℕ,
      ((∑' y : 𝒳, ∑' z : 𝒳,
        π.real {y} * ((P ^ (i + 1)) y).real {z} *
          (P ^ k).integralOp f y * (P ^ k).integralOp f z) - (∫ y, f y ∂π) ^ 2)

omit [Countable 𝒳] [MeasurableSingletonClass 𝒳] in
/-- Definitional unfolding of `asymptoticVarFun`. -/
theorem asymptoticVarFun_def (P : Kernel 𝒳 𝒳) (π : Measure 𝒳) (k : ℕ) (f : 𝒳 → ℝ) :
    asymptoticVarFun P π k f =
      (∑' y : 𝒳, π.real {y} * ((P ^ k).integralOp f y) ^ 2) - (∫ y, f y ∂π) ^ 2 +
        2 * ∑' i : ℕ,
          ((∑' y : 𝒳, ∑' z : 𝒳,
            π.real {y} * ((P ^ (i + 1)) y).real {z} *
              (P ^ k).integralOp f y * (P ^ k).integralOp f z) - (∫ y, f y ∂π) ^ 2) := by
  rfl

private def funLagCov (P : Kernel 𝒳 𝒳) (π : Measure 𝒳) (k i : ℕ) (f : 𝒳 → ℝ) : ℝ :=
  (∑' y : 𝒳, ∑' z : 𝒳,
    π.real {y} * ((P ^ i) y).real {z} *
      (P ^ k).integralOp f y * (P ^ k).integralOp f z) - (∫ y, f y ∂π) ^ 2

private lemma funLagCov_eq_integral_centered {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {f : 𝒳 → ℝ} (hf : MemLp f 2 π) (k i : ℕ) :
    funLagCov P π k i f =
      ∫ y, ((P ^ k).integralOp f y - ∫ w, f w ∂π) *
        ((P ^ i).integralOp ((P ^ k).integralOp f) y - ∫ w, f w ∂π) ∂π := by
  let g : 𝒳 → ℝ := (P ^ k).integralOp f
  have hg_mem : MemLp g 2 π := memLp_integralOp_pow hπ hf k
  have hPig_mem : MemLp ((P ^ i).integralOp g) 2 π := memLp_integralOp_pow hπ hg_mem i
  have hcan : IsMarkovScheme (fun m (ω : ℕ → 𝒳) ↦ ω (m - 1)) π P (markovChainLaw π P) := by
    rw [isMarkovScheme_iff]; exact ProbabilityTheory.HasLaw.id
  have hcov_tsum :=
    (cov_lookAheadContrib_fun_eq_tsum_of_le hπ hcan hf k k (i := 1) (j := i + 1)
      le_rfl (Nat.le_add_left 1 i)).2
  have hcov_int :=
    cov_lookAheadContrib_fun_eq_integral_of_le hπ hcan hf k k (i := 1) (j := i + 1)
      le_rfl (Nat.le_add_left 1 i)
  rw [show i + 1 - 1 = i by omega] at hcov_tsum hcov_int
  have htsum_eq : funLagCov P π k i f =
      ∫ y, g y * (P ^ (k + i)).integralOp f y ∂π - (∫ w, f w ∂π) ^ 2 := by
    change _ = _ at hcov_tsum; rw [funLagCov, ← hcov_tsum, hcov_int]
  have hae := ae_integralOp_pow_add_eq hπ hf i k
  have hg_mean : ∫ y, g y ∂π = ∫ w, f w ∂π := integral_integralOp_pow_eq hπ hf k
  have hPig_mean : ∫ y, (P ^ i).integralOp g y ∂π = ∫ w, f w ∂π := by
    rw [integral_integralOp_pow_eq hπ hg_mem i, hg_mean]
  have hint1 : Integrable (fun y ↦ g y * (P ^ i).integralOp g y) π :=
    hg_mem.integrable_mul hPig_mem
  have hint2 : Integrable g π := hg_mem.integrable one_le_two
  have hint3 : Integrable ((P ^ i).integralOp g) π := hPig_mem.integrable one_le_two
  have hint_eq : ∫ y, g y * (P ^ (k + i)).integralOp f y ∂π =
      ∫ y, g y * (P ^ i).integralOp g y ∂π :=
    integral_congr_ae (hae.mono fun y hy ↦ by
      change g y * (P ^ (k + i)).integralOp f y = g y * (P ^ i).integralOp g y
      rw [hy])
  rw [htsum_eq, hint_eq]
  have hsub1 : Integrable (fun y ↦ g y * (P ^ i).integralOp g y -
      (∫ w, f w ∂π) * (P ^ i).integralOp g y) π := hint1.sub (hint3.const_mul _)
  have hsub2 : Integrable (fun y ↦ g y * (P ^ i).integralOp g y -
      (∫ w, f w ∂π) * (P ^ i).integralOp g y - (∫ w, f w ∂π) * g y) π :=
    hsub1.sub (hint2.const_mul _)
  have hrhs : ∫ y, (g y - ∫ w, f w ∂π) * ((P ^ i).integralOp g y - ∫ w, f w ∂π) ∂π =
      ∫ y, g y * (P ^ i).integralOp g y ∂π -
        (∫ w, f w ∂π) * ∫ y, (P ^ i).integralOp g y ∂π -
        (∫ w, f w ∂π) * ∫ y, g y ∂π +
        (∫ w, f w ∂π) ^ 2 := by
    rw [show (fun y ↦ (g y - ∫ w, f w ∂π) * ((P ^ i).integralOp g y - ∫ w, f w ∂π)) =
        fun y ↦ (g y * (P ^ i).integralOp g y - (∫ w, f w ∂π) * (P ^ i).integralOp g y -
          (∫ w, f w ∂π) * g y) + (∫ w, f w ∂π) ^ 2 by ext y; ring]
    rw [integral_add hsub2 (integrable_const _), integral_sub hsub1 (hint2.const_mul _),
      integral_sub hint1 (hint3.const_mul _), integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul]
  rw [hrhs, hg_mean, hPig_mean]
  ring

private lemma abs_funLagCov_le_of_tvDist {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {C ρ : ℝ} (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ)
    (htv : ∀ (n : ℕ) (x : 𝒳), tvDist ((P ^ n) x) π ≤ C * ρ ^ n)
    {f : 𝒳 → ℝ} (hf : MemLp f 2 π) (k i : ℕ) :
    |funLagCov P π k i f| ≤
      Real.sqrt (2 * C) * (Real.sqrt ρ) ^ i * ∫ z, (f z - ∫ w, f w ∂π) ^ 2 ∂π := by
  rw [funLagCov_eq_integral_centered hπ hf k i]
  let g : 𝒳 → ℝ := (P ^ k).integralOp f
  have hg_mem : MemLp g 2 π := memLp_integralOp_pow hπ hf k
  let u : 𝒳 → ℝ := fun y ↦ g y - ∫ w, f w ∂π
  let v : 𝒳 → ℝ := fun y ↦ (P ^ i).integralOp g y - ∫ w, f w ∂π
  have hu_le : ∫ y, u y ^ 2 ∂π ≤ ∫ z, (f z - ∫ w, f w ∂π) ^ 2 ∂π := by
    let f₀ : 𝒳 → ℝ := fun z ↦ f z - ∫ w, f w ∂π
    have hae : ∀ᵐ y ∂π, u y ^ 2 = ((P ^ k).integralOp f₀ y) ^ 2 := by
      filter_upwards [ae_memLp_pow_apply hπ hf k] with y hy
      have hop : (P ^ k).integralOp f₀ y = g y - ∫ w, f w ∂π := by
        dsimp only [g, f₀]
        rw [Kernel.integralOp_apply, Kernel.integralOp_apply,
          integral_sub (hy.integrable one_le_two) (integrable_const _)]
        simp [probReal_univ]
      rw [hop]
    rw [integral_congr_ae hae]
    exact integral_sq_integralOp_pow_le hπ (hf.sub (memLp_const _)) k
  have hg_mean : ∫ w, g w ∂π = ∫ w, f w ∂π := integral_integralOp_pow_eq hπ hf k
  have hv_le : ∫ y, v y ^ 2 ∂π ≤ 2 * C * ρ ^ i * ∫ z, (f z - ∫ w, f w ∂π) ^ 2 ∂π := by
    have h1 := integral_sq_integralOp_pow_sub_le_centered_of_tvDist hπ hC hρ0 htv hg_mem i
    have hrew : ∫ y, ((P ^ i).integralOp g y - ∫ z, g z ∂π) ^ 2 ∂π = ∫ y, v y ^ 2 ∂π := by
      simp_rw [v, hg_mean]
    have hrew2 : ∫ z, (g z - ∫ w, g w ∂π) ^ 2 ∂π = ∫ y, u y ^ 2 ∂π := by
      simp_rw [u, hg_mean]
    rw [hrew, hrew2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hu_le (mul_nonneg (by positivity) (pow_nonneg hρ0 i)))
  set V : ℝ := ∫ z, (f z - ∫ w, f w ∂π) ^ 2 ∂π
  have hV0 : 0 ≤ V := integral_nonneg fun _ ↦ sq_nonneg _
  calc |∫ y, u y * v y ∂π|
      ≤ Real.sqrt (∫ y, u y ^ 2 ∂π) * Real.sqrt (∫ y, v y ^ 2 ∂π) :=
        abs_integral_mul_le_sqrt_mul_sqrt (hg_mem.sub (memLp_const _))
          ((memLp_integralOp_pow hπ hg_mem i).sub (memLp_const _))
    _ ≤ Real.sqrt V * Real.sqrt (2 * C * ρ ^ i * V) :=
        mul_le_mul (Real.sqrt_le_sqrt hu_le) (Real.sqrt_le_sqrt hv_le)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 * C) * (Real.sqrt ρ) ^ i * V := by
        rw [Real.sqrt_mul (mul_nonneg (by positivity) (pow_nonneg hρ0 i)),
          Real.sqrt_mul (by positivity), sqrt_pow_of_nonneg hρ0 i]
        calc Real.sqrt V * (Real.sqrt (2 * C) * Real.sqrt ρ ^ i * Real.sqrt V)
            = Real.sqrt (2 * C) * Real.sqrt ρ ^ i * (Real.sqrt V * Real.sqrt V) := by ring
          _ = Real.sqrt (2 * C) * Real.sqrt ρ ^ i * V := by rw [Real.mul_self_sqrt hV0]

/-- Summability of the lag-covariance series defining `asymptoticVarFun P π k f` for every
`f ∈ L²(π)` under uniform ergodicity. -/
theorem summable_asymptoticVarFun_series {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π)
    (hπ : P.Invariant π) {f : 𝒳 → ℝ} (hf : MemLp f 2 π) (k : ℕ) :
    Summable fun i : ℕ ↦
      (∑' y : 𝒳, ∑' z : 𝒳,
        π.real {y} * ((P ^ (i + 1)) y).real {z} *
          (P ^ k).integralOp f y * (P ^ k).integralOp f z) - (∫ y, f y ∂π) ^ 2 := by
  obtain ⟨C, hC, ρ, hρ0, hρ1, htv⟩ := isUniformlyErgodic_iff_forall_dirac.mp hP
  have hsqrt_lt : Real.sqrt ρ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hρ1)
  have hgeom : Summable fun i : ℕ ↦
      Real.sqrt (2 * C) * (Real.sqrt ρ) ^ (i + 1) * ∫ z, (f z - ∫ w, f w ∂π) ^ 2 ∂π :=
    (((summable_geometric_of_lt_one (Real.sqrt_nonneg ρ) hsqrt_lt).comp_injective
      Nat.succ_injective).mul_left (Real.sqrt (2 * C))).mul_right _
  refine Summable.of_norm_bounded hgeom fun i ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_funLagCov_le_of_tvDist hπ hC.le hρ0 htv hf k (i + 1)

/-- For bounded observables `f`, `asymptoticVarFun P π k f` coincides with
`P.asymptoticVariance π ((P ^ k).integralOp f)` from `DoeblinCLT`. -/
theorem asymptoticVarFun_eq_asymptoticVariance {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π)
    (hπ : P.Invariant π) {f : 𝒳 → ℝ} {M : ℝ} (hf_bdd : ∀ y, |f y| ≤ M) (k : ℕ) :
    asymptoticVarFun P π k f = P.asymptoticVariance π ((P ^ k).integralOp f) := by
  obtain ⟨n₀, ε, ν, hn₀, hε, _, hD⟩ := hP.exists_isDoeblinMinorized
  have hf_meas : Measurable f := measurable_of_countable f
  have hf_mem : MemLp f 2 π := MemLp.of_bound hf_meas.aestronglyMeasurable (max M 0)
    (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using (hf_bdd y).trans (le_max_left M 0))
  let h : 𝒳 → ℝ := (P ^ k).integralOp f
  have hh_meas : Measurable h := (P ^ k).measurable_integralOp hf_meas
  have hh_bdd : ∀ y, |h y| ≤ max M 0 :=
    (P ^ k).abs_integralOp_le (le_max_right M 0) fun y ↦ (hf_bdd y).trans (le_max_left M 0)
  have hmean : ∫ z, h z ∂π = ∫ z, f z ∂π := integral_integralOp_pow_eq hπ hf_mem k
  let h₀ : 𝒳 → ℝ := fun y ↦ h y - ∫ z, f z ∂π
  have hh₀_meas : Measurable h₀ := hh_meas.sub measurable_const
  let M₀ : ℝ := max M 0 + |∫ z, f z ∂π|
  have hh₀_bdd : ∀ y, |h₀ y| ≤ M₀ := fun y ↦ (abs_sub _ _).trans (add_le_add (hh_bdd y) le_rfl)
  let g : 𝒳 → ℝ := P.poissonSolution π h
  have hg_meas : Measurable g := Kernel.measurable_poissonSolution hD hn₀ hε hπ hh_meas hh_bdd
  obtain ⟨B, hB0, hg_bdd⟩ := Kernel.exists_abs_poissonSolution_le hD hn₀ hε hπ hh_meas hh_bdd
  change ∀ x, |g x| ≤ B at hg_bdd
  have hsub_int : ∫ x, g x ^ 2 ∂π - ∫ x, P.integralOp g x ^ 2 ∂π =
      ∫ x, (h₀ x ^ 2 + 2 * h₀ x * P.integralOp g x) ∂π := by
    have hg_sq : Integrable (fun x ↦ g x ^ 2) π :=
      (MemLp.of_bound hg_meas.aestronglyMeasurable B (.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using hg_bdd x)).integrable_sq
    have hPg_sq : Integrable (fun x ↦ P.integralOp g x ^ 2) π :=
      (MemLp.of_bound (P.measurable_integralOp hg_meas).aestronglyMeasurable B (.of_forall fun x ↦
        by simpa [Real.norm_eq_abs] using P.abs_integralOp_le hB0 hg_bdd x)).integrable_sq
    rw [← integral_sub hg_sq hPg_sq]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hpois := Kernel.poissonSolution_sub_integralOp hD hn₀ hε hπ hh_meas hh_bdd x
    change g x - P.integralOp g x = h x - ∫ z, h z ∂π at hpois
    rw [hmean] at hpois
    have hgx : g x = h₀ x + P.integralOp g x := by dsimp only [h₀]; linarith
    rw [hgx]; ring
  have hh₀_sq_int : Integrable (fun x ↦ h₀ x ^ 2) π :=
    (MemLp.of_bound hh₀_meas.aestronglyMeasurable M₀ (.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using hh₀_bdd x)).integrable_sq
  have hcross_int : Integrable (fun x ↦ 2 * h₀ x * P.integralOp g x) π :=
    Integrable.of_bound
      ((measurable_const.mul hh₀_meas).mul (P.measurable_integralOp hg_meas)).aestronglyMeasurable
      (2 * M₀ * B) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg zero_le_two]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hh₀_bdd x) zero_le_two)
          (P.abs_integralOp_le hB0 hg_bdd x) (abs_nonneg _) (by positivity))
  obtain ⟨C, hC0, r, hr0, hr1, hgeom⟩ :=
    Kernel.exists_geom_bound_integralOp_pow_sub_integral hD hn₀ hε hπ hh_meas hh_bdd
  have hPg_series (x : 𝒳) :
      P.integralOp g x = ∑' i : ℕ, (P ^ (i + 1)).integralOp h₀ x := by
    have hterm (i : ℕ) : Integrable (fun y ↦ (P ^ i).integralOp h₀ y) (P x) :=
      Integrable.of_bound ((P ^ i).measurable_integralOp hh₀_meas).aestronglyMeasurable C
        (.of_forall fun y ↦ by
          simpa only [Real.norm_eq_abs, h₀, ← hmean] using
            (hgeom i y).trans (mul_le_of_le_one_right hC0 (pow_le_one₀ hr0 hr1.le)))
    have hsum_norm : Summable fun i : ℕ ↦ ∫ y, ‖(P ^ i).integralOp h₀ y‖ ∂(P x) :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun i ↦ (integral_mono (hterm i).norm (integrable_const (C * r ^ i)) fun y ↦ by
          simpa only [Real.norm_eq_abs, h₀, ← hmean] using hgeom i y).trans_eq
          (by simp [probReal_univ]))
        ((summable_geometric_of_lt_one hr0 hr1).mul_left C)
    rw [Kernel.integralOp_apply]
    simp_rw [g, Kernel.poissonSolution_def, hmean]
    rw [integral_tsum (fun i ↦ (hterm i).aestronglyMeasurable) (by
      simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hterm _)]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        hsum_norm]
      exact ENNReal.ofReal_ne_top)]
    refine tsum_congr fun i ↦ ?_
    rw [← Kernel.integralOp_apply, ← Kernel.integralOp_pow_succ P hh₀_meas hh₀_bdd i x]
  have hterm_pi (i : ℕ) : Integrable (fun x ↦ h₀ x * (P ^ (i + 1)).integralOp h₀ x) π :=
    Integrable.of_bound
      (hh₀_meas.mul ((P ^ (i + 1)).measurable_integralOp hh₀_meas)).aestronglyMeasurable
      (M₀ * C * r ^ (i + 1)) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_assoc]
        exact mul_le_mul (hh₀_bdd x)
          (by simpa only [h₀, ← hmean] using hgeom (i + 1) x) (abs_nonneg _) (by positivity))
  have hcross_tsum : ∫ x, h₀ x * P.integralOp g x ∂π =
      ∑' i : ℕ, ∫ x, h₀ x * (P ^ (i + 1)).integralOp h₀ x ∂π := by
    simp_rw [hPg_series, ← tsum_mul_left]
    have hsum_norm : Summable fun i : ℕ ↦
        ∫ x, ‖h₀ x * (P ^ (i + 1)).integralOp h₀ x‖ ∂π :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun i ↦ (integral_mono (hterm_pi i).norm (integrable_const (M₀ * C * r ^ (i + 1)))
          fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, mul_assoc]
            exact mul_le_mul (hh₀_bdd x)
              (by simpa only [h₀, ← hmean] using hgeom (i + 1) x)
              (abs_nonneg _) (by positivity)).trans_eq (by simp [probReal_univ]))
        (((summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective).mul_left
          (M₀ * C))
    exact integral_tsum (fun i ↦ (hterm_pi i).aestronglyMeasurable) (by
      simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hterm_pi _)]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        hsum_norm]
      exact ENNReal.ofReal_ne_top)
  have hzero_term : ∫ x, h₀ x ^ 2 ∂π =
      (∑' y : 𝒳, π.real {y} * h y ^ 2) - (∫ y, f y ∂π) ^ 2 := by
    have hh_mem : MemLp h 2 π := memLp_integralOp_pow hπ hf_mem k
    have h1 : ∫ x, h₀ x ^ 2 ∂π = Var[h; π] := by
      rw [variance_eq_integral hh_mem.aemeasurable]; simp [h₀, hmean]
    rw [h1, variance_eq_sub hh_mem, hmean]
    simp_rw [Pi.pow_apply]
    rw [integral_countable hh_mem.integrable_sq]
    simp_rw [smul_eq_mul]
  have hlag_term (i : ℕ) : ∫ x, h₀ x * (P ^ (i + 1)).integralOp h₀ x ∂π =
      funLagCov P π k (i + 1) f := by
    rw [funLagCov_eq_integral_centered hπ hf_mem k (i + 1)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hop_sub : (P ^ (i + 1)).integralOp h₀ x =
        (P ^ (i + 1)).integralOp h x - ∫ w, f w ∂π := by
      rw [Kernel.integralOp_apply, Kernel.integralOp_apply,
        integral_sub (Integrable.of_bound hh_meas.aestronglyMeasurable (max M 0)
          (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hh_bdd y))
          (integrable_const _), integral_const, probReal_univ, one_smul]
    dsimp only [h₀]
    rw [hop_sub]
  rw [Kernel.asymptoticVariance_eq_sub hD hn₀ hε hπ hh_meas hh_bdd, hsub_int,
    integral_add hh₀_sq_int hcross_int, hzero_term,
    show (fun x ↦ 2 * h₀ x * P.integralOp g x) = fun x ↦ 2 * (h₀ x * P.integralOp g x) by
      ext x; ring,
    integral_const_mul, hcross_tsum]
  simp_rw [hlag_term]
  rfl

private def truncFun (M : ℕ) (f : 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  max (-(M : ℝ)) (min (M : ℝ) (f x))

omit [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳] in
private lemma abs_truncFun_le (M : ℕ) (f : 𝒳 → ℝ) (x : 𝒳) : |truncFun M f x| ≤ (M : ℝ) := by
  dsimp only [truncFun]
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

omit [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳] in
private lemma abs_truncFun_le_abs (M : ℕ) (f : 𝒳 → ℝ) (x : 𝒳) : |truncFun M f x| ≤ |f x| := by
  dsimp only [truncFun]
  rcases le_total (f x) (M : ℝ) with hle | hge
  · rw [min_eq_right hle]
    rcases le_total (-(M : ℝ)) (f x) with hle2 | hge2
    · rw [max_eq_right hle2]
    · rw [max_eq_left hge2, abs_neg, abs_of_nonneg (Nat.cast_nonneg M), abs_of_nonpos (by linarith)]
      linarith
  · rw [min_eq_left hge, max_eq_right (by linarith), abs_of_nonneg (Nat.cast_nonneg M),
      abs_of_nonneg (by linarith)]
    exact hge

private lemma memLp_truncFun {π : Measure 𝒳} (M : ℕ) (f : 𝒳 → ℝ) [IsFiniteMeasure π] :
    MemLp (truncFun M f) 2 π :=
  MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable M
    (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using abs_truncFun_le M f x)

omit [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳] in
private lemma sq_sub_truncFun_le (M : ℕ) (f : 𝒳 → ℝ) (x : 𝒳) :
    (f x - truncFun M f x) ^ 2 ≤ f x ^ 2 := by
  dsimp only [truncFun]
  have h1 : |f x - max (-(M : ℝ)) (min (M : ℝ) (f x))| ≤ |f x| := by
    rcases le_total (f x) (M : ℝ) with hle | hge
    · rw [min_eq_right hle]
      rcases le_total (-(M : ℝ)) (f x) with hle2 | hge2
      · rw [max_eq_right hle2, sub_self, abs_zero]; exact abs_nonneg _
      · rw [max_eq_left hge2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_left hge, max_eq_right (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
  rw [← sq_abs (f x - _), ← sq_abs (f x)]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

private lemma tendsto_integral_sq_sub_truncFun {π : Measure 𝒳} {f : 𝒳 → ℝ} (hf : MemLp f 2 π) :
    Tendsto (fun M : ℕ ↦ ∫ x, (f x - truncFun M f x) ^ 2 ∂π) atTop (𝓝 0) := by
  have hf_meas : Measurable f := measurable_of_countable f
  have hbound (M : ℕ) : ∀ᵐ x ∂π, ‖(f x - truncFun M f x) ^ 2‖ ≤ f x ^ 2 := .of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact sq_sub_truncFun_le M f x
  have hlim : ∀ᵐ x ∂π, Tendsto (fun M : ℕ ↦ (f x - truncFun M f x) ^ 2) atTop (𝓝 0) :=
    .of_forall fun x ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge |f x|
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr' (eventually_atTop.mpr ⟨N, fun M hM ↦ ?_⟩)
      have hNM : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hbd := abs_le.mp (hN.trans hNM)
      have htrunc : truncFun M f x = f x := by
        dsimp only [truncFun]; rw [min_eq_right hbd.2, max_eq_right hbd.1]
      dsimp only; rw [htrunc, sub_self]; ring
  simpa only [integral_zero, Pi.sub_apply] using tendsto_integral_of_dominated_convergence
    (fun x ↦ f x ^ 2)
    (fun M ↦ ((hf_meas.sub (measurable_of_countable _)).pow_const 2).aestronglyMeasurable)
    hf.integrable_sq hbound hlim

private lemma asymptoticVarFun_sub_le {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π)
    (hπ : P.Invariant π) (k : ℕ) :
    ∃ K₀ ≥ (0 : ℝ), ∀ {f g : 𝒳 → ℝ}, MemLp f 2 π → MemLp g 2 π →
      |asymptoticVarFun P π k f - asymptoticVarFun P π k g| ≤
        K₀ * Real.sqrt (∫ x, (f x - g x) ^ 2 ∂π) *
          (Real.sqrt (∫ x, f x ^ 2 ∂π) + Real.sqrt (∫ x, g x ^ 2 ∂π)) := by
  obtain ⟨C, hC, ρ, hρ0, hρ1, htv⟩ := isUniformlyErgodic_iff_forall_dirac.mp hP
  have hsqrt_lt : Real.sqrt ρ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hρ1)
  have hsqrt_nn : 0 ≤ Real.sqrt ρ := Real.sqrt_nonneg ρ
  refine ⟨1 + 2 * Real.sqrt (2 * C) * (1 - Real.sqrt ρ)⁻¹, by positivity, fun {f g} hf hg ↦ ?_⟩
  let α : 𝒳 → ℝ := fun y ↦ (P ^ k).integralOp f y - ∫ w, f w ∂π
  let β : 𝒳 → ℝ := fun y ↦ (P ^ k).integralOp g y - ∫ w, g w ∂π
  let δ : 𝒳 → ℝ := fun y ↦ α y - β y
  have hα_mem : MemLp α 2 π := (memLp_integralOp_pow hπ hf k).sub (memLp_const _)
  have hβ_mem : MemLp β 2 π := (memLp_integralOp_pow hπ hg k).sub (memLp_const _)
  have hδ_mem : MemLp δ 2 π := hα_mem.sub hβ_mem
  have hmean_zero {φ : 𝒳 → ℝ} (hφ : MemLp φ 2 π) :
      ∫ y, ((P ^ k).integralOp φ y - ∫ w, φ w ∂π) ∂π = 0 := by
    rw [integral_sub ((memLp_integralOp_pow hπ hφ k).integrable one_le_two) (integrable_const _),
      integral_integralOp_pow_eq hπ hφ k, integral_const, probReal_univ, one_smul, sub_self]
  have hα_mean : ∫ y, α y ∂π = 0 := hmean_zero hf
  have hβ_mean : ∫ y, β y ∂π = 0 := hmean_zero hg
  have hδ_mean : ∫ y, δ y ∂π = 0 := by
    rw [show δ = fun y ↦ α y - β y from rfl,
      integral_sub (hα_mem.integrable one_le_two) (hβ_mem.integrable one_le_two),
      hα_mean, hβ_mean, sub_zero]
  have hα_sq_le : ∫ y, α y ^ 2 ∂π ≤ ∫ z, f z ^ 2 ∂π := integral_sq_integralOp_centered_le hπ hf k
  have hβ_sq_le : ∫ y, β y ^ 2 ∂π ≤ ∫ z, g z ^ 2 ∂π := integral_sq_integralOp_centered_le hπ hg k
  have hδ_sq_le : ∫ y, δ y ^ 2 ∂π ≤ ∫ z, (f z - g z) ^ 2 ∂π := by
    have hae : ∀ᵐ y ∂π, δ y ^ 2 =
        ((P ^ k).integralOp (fun z ↦ f z - g z) y - ∫ w, (f w - g w) ∂π) ^ 2 := by
      filter_upwards [ae_memLp_pow_apply hπ hf k, ae_memLp_pow_apply hπ hg k] with y hyf hyg
      have hop : (P ^ k).integralOp (fun z ↦ f z - g z) y =
          (P ^ k).integralOp f y - (P ^ k).integralOp g y := by
        rw [Kernel.integralOp_apply, Kernel.integralOp_apply, Kernel.integralOp_apply,
          integral_sub (hyf.integrable one_le_two) (hyg.integrable one_le_two)]
      rw [hop, integral_sub (hf.integrable one_le_two) (hg.integrable one_le_two)]
      dsimp only [δ, α, β]; ring_nf
    rw [integral_congr_ae hae]
    exact integral_sq_integralOp_centered_le hπ (hf.sub hg) k
  let D : ℝ := Real.sqrt (∫ z, (f z - g z) ^ 2 ∂π) *
    (Real.sqrt (∫ z, f z ^ 2 ∂π) + Real.sqrt (∫ z, g z ^ 2 ∂π))
  have hcov_diff (m : ℕ) {B : ℝ} (hB0 : 0 ≤ B)
      (hL2_op : ∀ {ψ : 𝒳 → ℝ}, MemLp ψ 2 π → ∫ y, ψ y ∂π = 0 →
        ∫ y, ((P ^ m).integralOp ψ y) ^ 2 ∂π ≤ B ^ 2 * ∫ z, ψ z ^ 2 ∂π) :
      |funLagCov P π k m f - funLagCov P π k m g| ≤ B * D := by
    rw [funLagCov_eq_integral_centered hπ hf k m, funLagCov_eq_integral_centered hπ hg k m]
    have hae_op {φ : 𝒳 → ℝ} (hφ : MemLp φ 2 π) :
        ∀ᵐ y ∂π, (P ^ m).integralOp ((P ^ k).integralOp φ) y - ∫ w, φ w ∂π =
          (P ^ m).integralOp (fun z ↦ (P ^ k).integralOp φ z - ∫ w, φ w ∂π) y := by
      filter_upwards [ae_memLp_pow_apply hπ (memLp_integralOp_pow hπ hφ k) m] with y hy
      rw [Kernel.integralOp_apply, Kernel.integralOp_apply,
        integral_sub (hy.integrable one_le_two) (integrable_const _), integral_const,
        probReal_univ, one_smul]
    have hae_Pmd : ∀ᵐ y ∂π,
        (P ^ m).integralOp δ y = (P ^ m).integralOp α y - (P ^ m).integralOp β y := by
      filter_upwards [ae_memLp_pow_apply hπ (memLp_integralOp_pow hπ hf k) m,
        ae_memLp_pow_apply hπ (memLp_integralOp_pow hπ hg k) m] with y hyf hyg
      have hα_int : Integrable α ((P ^ m) y) :=
        ((hyf.integrable one_le_two).sub (integrable_const (∫ w, f w ∂π))).congr
          (.of_forall fun _ ↦ rfl)
      have hβ_int : Integrable β ((P ^ m) y) :=
        ((hyg.integrable one_le_two).sub (integrable_const (∫ w, g w ∂π))).congr
          (.of_forall fun _ ↦ rfl)
      rw [Kernel.integralOp_apply, Kernel.integralOp_apply, Kernel.integralOp_apply]
      exact integral_sub hα_int hβ_int
    have hPmα_mem := memLp_integralOp_pow hπ hα_mem m
    have hPmβ_mem := memLp_integralOp_pow hπ hβ_mem m
    have hPmδ_mem := memLp_integralOp_pow hπ hδ_mem m
    have hid : ∫ y, α y * ((P ^ m).integralOp ((P ^ k).integralOp f) y - ∫ w, f w ∂π) ∂π -
        ∫ y, β y * ((P ^ m).integralOp ((P ^ k).integralOp g) y - ∫ w, g w ∂π) ∂π =
        ∫ y, δ y * (P ^ m).integralOp α y ∂π + ∫ y, β y * (P ^ m).integralOp δ y ∂π := by
      have hae_f := hae_op hf
      have hae_g := hae_op hg
      have hid1 : ∫ y, α y * ((P ^ m).integralOp ((P ^ k).integralOp f) y - ∫ w, f w ∂π) ∂π =
          ∫ y, α y * (P ^ m).integralOp α y ∂π :=
        integral_congr_ae (hae_f.mono fun y hy ↦ congrArg (α y * ·) hy)
      have hid2 : ∫ y, β y * ((P ^ m).integralOp ((P ^ k).integralOp g) y - ∫ w, g w ∂π) ∂π =
          ∫ y, β y * (P ^ m).integralOp β y ∂π :=
        integral_congr_ae (hae_g.mono fun y hy ↦ congrArg (β y * ·) hy)
      rw [hid1, hid2]
      have h1 : Integrable (fun y ↦ α y * (P ^ m).integralOp α y) π :=
        hα_mem.integrable_mul hPmα_mem
      have h2 : Integrable (fun y ↦ β y * (P ^ m).integralOp β y) π :=
        hβ_mem.integrable_mul hPmβ_mem
      have h3 : Integrable (fun y ↦ δ y * (P ^ m).integralOp α y) π :=
        hδ_mem.integrable_mul hPmα_mem
      have h4 : Integrable (fun y ↦ β y * (P ^ m).integralOp δ y) π :=
        hβ_mem.integrable_mul hPmδ_mem
      rw [← integral_sub h1 h2, ← integral_add h3 h4]
      refine integral_congr_ae (hae_Pmd.mono fun y hy ↦ ?_)
      dsimp only [δ] at hy ⊢; rw [hy]; ring
    have hPmα_sq : ∫ y, ((P ^ m).integralOp α y) ^ 2 ∂π ≤ B ^ 2 * ∫ z, f z ^ 2 ∂π :=
      (hL2_op hα_mem hα_mean).trans (mul_le_mul_of_nonneg_left hα_sq_le (sq_nonneg _))
    have hPmδ_sq : ∫ y, ((P ^ m).integralOp δ y) ^ 2 ∂π ≤ B ^ 2 * ∫ z, (f z - g z) ^ 2 ∂π :=
      (hL2_op hδ_mem hδ_mean).trans (mul_le_mul_of_nonneg_left hδ_sq_le (sq_nonneg _))
    have hsqrt_B2 : Real.sqrt (B ^ 2) = B := Real.sqrt_sq hB0
    have h1 : |∫ y, δ y * (P ^ m).integralOp α y ∂π| ≤
        B * Real.sqrt (∫ z, (f z - g z) ^ 2 ∂π) * Real.sqrt (∫ z, f z ^ 2 ∂π) := by
      calc |∫ y, δ y * (P ^ m).integralOp α y ∂π|
          ≤ Real.sqrt (∫ y, δ y ^ 2 ∂π) * Real.sqrt (∫ y, ((P ^ m).integralOp α y) ^ 2 ∂π) :=
            abs_integral_mul_le_sqrt_mul_sqrt hδ_mem hPmα_mem
        _ ≤ Real.sqrt (∫ z, (f z - g z) ^ 2 ∂π) * Real.sqrt (B ^ 2 * ∫ z, f z ^ 2 ∂π) :=
            mul_le_mul (Real.sqrt_le_sqrt hδ_sq_le) (Real.sqrt_le_sqrt hPmα_sq)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = B * Real.sqrt (∫ z, (f z - g z) ^ 2 ∂π) * Real.sqrt (∫ z, f z ^ 2 ∂π) := by
            rw [Real.sqrt_mul (sq_nonneg _), hsqrt_B2]; ring
    have h2 : |∫ y, β y * (P ^ m).integralOp δ y ∂π| ≤
        B * Real.sqrt (∫ z, (f z - g z) ^ 2 ∂π) * Real.sqrt (∫ z, g z ^ 2 ∂π) := by
      calc |∫ y, β y * (P ^ m).integralOp δ y ∂π|
          ≤ Real.sqrt (∫ y, β y ^ 2 ∂π) * Real.sqrt (∫ y, ((P ^ m).integralOp δ y) ^ 2 ∂π) :=
            abs_integral_mul_le_sqrt_mul_sqrt hβ_mem hPmδ_mem
        _ ≤ Real.sqrt (∫ z, g z ^ 2 ∂π) * Real.sqrt (B ^ 2 * ∫ z, (f z - g z) ^ 2 ∂π) :=
            mul_le_mul (Real.sqrt_le_sqrt hβ_sq_le) (Real.sqrt_le_sqrt hPmδ_sq)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = B * Real.sqrt (∫ z, (f z - g z) ^ 2 ∂π) * Real.sqrt (∫ z, g z ^ 2 ∂π) := by
            rw [Real.sqrt_mul (sq_nonneg _), hsqrt_B2]; ring
    change |∫ y, α y * _ ∂π - ∫ y, β y * _ ∂π| ≤ B * D
    rw [hid]
    calc |∫ y, δ y * (P ^ m).integralOp α y ∂π + ∫ y, β y * (P ^ m).integralOp δ y ∂π|
        ≤ |∫ y, δ y * (P ^ m).integralOp α y ∂π| + |∫ y, β y * (P ^ m).integralOp δ y ∂π| :=
          abs_add_le _ _
      _ ≤ B * D := by dsimp only [D]; linarith
  have hlag_diff (i : ℕ) :
      |funLagCov P π k (i + 1) f - funLagCov P π k (i + 1) g| ≤
        Real.sqrt (2 * C) * (Real.sqrt ρ) ^ (i + 1) * D := by
    refine hcov_diff (i + 1) (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hsqrt_nn _))
      fun {ψ} hψ hψ_mean ↦ ?_
    have h1 := integral_sq_integralOp_pow_sub_le_of_tvDist hπ hC.le hρ0 htv hψ (i + 1)
    simp_rw [hψ_mean, sub_zero] at h1
    refine h1.trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (i + 1) 2, pow_mul,
      Real.sq_sqrt hρ0]
  have hzero_diff : |funLagCov P π k 0 f - funLagCov P π k 0 g| ≤ 1 * D := by
    refine hcov_diff 0 zero_le_one fun {ψ} hψ _ ↦ ?_
    simpa only [one_pow, one_mul] using integral_sq_integralOp_pow_le hπ hψ 0
  have hD0 : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _)
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hsum_f : Summable fun i : ℕ ↦ funLagCov P π k (i + 1) f :=
    summable_asymptoticVarFun_series hP hπ hf k
  have hsum_g : Summable fun i : ℕ ↦ funLagCov P π k (i + 1) g :=
    summable_asymptoticVarFun_series hP hπ hg k
  have hsum_bd : Summable fun i : ℕ ↦ Real.sqrt (2 * C) * (Real.sqrt ρ) ^ (i + 1) * D :=
    ((summable_geometric_of_lt_one hsqrt_nn hsqrt_lt).comp_injective Nat.succ_injective
      |>.mul_left (Real.sqrt (2 * C))).mul_right D
  have htsum_diff : |∑' i : ℕ, funLagCov P π k (i + 1) f - ∑' i : ℕ, funLagCov P π k (i + 1) g| ≤
      Real.sqrt (2 * C) * (1 - Real.sqrt ρ)⁻¹ * D := by
    rw [← hsum_f.tsum_sub hsum_g, ← Real.norm_eq_abs]
    have hnorm := (hsum_f.sub hsum_g).norm
    calc ‖∑' i : ℕ, (funLagCov P π k (i + 1) f - funLagCov P π k (i + 1) g)‖
        ≤ ∑' i : ℕ, ‖funLagCov P π k (i + 1) f - funLagCov P π k (i + 1) g‖ :=
          norm_tsum_le_tsum_norm hnorm
      _ ≤ ∑' i : ℕ, Real.sqrt (2 * C) * (Real.sqrt ρ) ^ (i + 1) * D :=
          hnorm.tsum_le_tsum (fun i ↦ by simpa only [Real.norm_eq_abs] using hlag_diff i) hsum_bd
      _ ≤ ∑' i : ℕ, Real.sqrt (2 * C) * (Real.sqrt ρ) ^ i * D := by
          refine hsum_bd.tsum_le_tsum (fun i ↦ ?_)
            (((summable_geometric_of_lt_one hsqrt_nn hsqrt_lt).mul_left _).mul_right D)
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) hD0
          rw [pow_succ']
          exact mul_le_of_le_one_left (pow_nonneg hsqrt_nn i) hsqrt_lt.le
      _ = Real.sqrt (2 * C) * (1 - Real.sqrt ρ)⁻¹ * D := by
          rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one hsqrt_nn hsqrt_lt]
  have hasym_eq (φ : 𝒳 → ℝ) : asymptoticVarFun P π k φ =
      funLagCov P π k 0 φ + 2 * ∑' i : ℕ, funLagCov P π k (i + 1) φ := by
    rw [asymptoticVarFun_def, funLagCov]
    simp only [pow_zero, Kernel.one_def, Kernel.id_apply]
    have h0 : ∑' y : 𝒳, ∑' z : 𝒳,
        π.real {y} * (Measure.dirac y).real {z} *
          (P ^ k).integralOp φ y * (P ^ k).integralOp φ z =
        ∑' y : 𝒳, π.real {y} * ((P ^ k).integralOp φ y) ^ 2 := by
      refine tsum_congr fun y ↦ ?_
      rw [tsum_eq_single y fun z hz ↦ by simp [hz.symm]]
      simp [sq]; ring
    rw [h0]; rfl
  rw [hasym_eq f, hasym_eq g]
  have hcomb : |(funLagCov P π k 0 f + 2 * ∑' i : ℕ, funLagCov P π k (i + 1) f) -
      (funLagCov P π k 0 g + 2 * ∑' i : ℕ, funLagCov P π k (i + 1) g)| ≤
      |funLagCov P π k 0 f - funLagCov P π k 0 g| +
        2 * |∑' i : ℕ, funLagCov P π k (i + 1) f - ∑' i : ℕ, funLagCov P π k (i + 1) g| := by
    rw [show (funLagCov P π k 0 f + 2 * ∑' i : ℕ, funLagCov P π k (i + 1) f) -
        (funLagCov P π k 0 g + 2 * ∑' i : ℕ, funLagCov P π k (i + 1) g) =
        (funLagCov P π k 0 f - funLagCov P π k 0 g) +
          2 * (∑' i : ℕ, funLagCov P π k (i + 1) f - ∑' i : ℕ, funLagCov P π k (i + 1) g) by
      ring]
    have h2_abs : |(2 : ℝ)| = 2 := abs_of_nonneg zero_le_two
    calc |funLagCov P π k 0 f - funLagCov P π k 0 g +
            2 * (∑' i : ℕ, funLagCov P π k (i + 1) f - ∑' i : ℕ, funLagCov P π k (i + 1) g)|
        ≤ |funLagCov P π k 0 f - funLagCov P π k 0 g| +
            |2 * (∑' i : ℕ, funLagCov P π k (i + 1) f - ∑' i : ℕ, funLagCov P π k (i + 1) g)| :=
          abs_add_le _ _
      _ = _ := by rw [abs_mul, h2_abs]
  calc _ ≤ 1 * D + 2 * (Real.sqrt (2 * C) * (1 - Real.sqrt ρ)⁻¹ * D) := by linarith
    _ = (1 + 2 * Real.sqrt (2 * C) * (1 - Real.sqrt ρ)⁻¹) *
          Real.sqrt (∫ z, (f z - g z) ^ 2 ∂π) *
          (Real.sqrt (∫ z, f z ^ 2 ∂π) + Real.sqrt (∫ z, g z ^ 2 ∂π)) := by
        dsimp only [D]; ring

private lemma tendsto_asymptoticVarFun_truncFun {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π)
    (hπ : P.Invariant π) {f : 𝒳 → ℝ} (hf : MemLp f 2 π) (k : ℕ) :
    Tendsto (fun M : ℕ ↦ asymptoticVarFun P π k (truncFun M f)) atTop
      (𝓝 (asymptoticVarFun P π k f)) := by
  obtain ⟨K₀, hK₀, hdiff⟩ := asymptoticVarFun_sub_le hP hπ k
  have hf_sq : Integrable (fun x ↦ f x ^ 2) π := hf.integrable_sq
  have hbd (M : ℕ) : |asymptoticVarFun P π k (truncFun M f) - asymptoticVarFun P π k f| ≤
      K₀ * (2 * Real.sqrt (∫ x, f x ^ 2 ∂π)) * Real.sqrt (∫ x, (f x - truncFun M f x) ^ 2 ∂π) := by
    rw [abs_sub_comm]
    have hle_trunc : ∫ x, (truncFun M f x) ^ 2 ∂π ≤ ∫ x, f x ^ 2 ∂π :=
      integral_mono (memLp_truncFun M f).integrable_sq hf_sq fun x ↦ by
        rw [← sq_abs (truncFun M f x), ← sq_abs (f x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncFun_le_abs M f x) 2
    have h1 := hdiff hf (memLp_truncFun M f)
    have h2 : Real.sqrt (∫ x, f x ^ 2 ∂π) + Real.sqrt (∫ x, (truncFun M f x) ^ 2 ∂π) ≤
        2 * Real.sqrt (∫ x, f x ^ 2 ∂π) := by linarith [Real.sqrt_le_sqrt hle_trunc]
    refine h1.trans ?_
    calc K₀ * Real.sqrt (∫ x, (f x - truncFun M f x) ^ 2 ∂π) *
          (Real.sqrt (∫ x, f x ^ 2 ∂π) + Real.sqrt (∫ x, (truncFun M f x) ^ 2 ∂π))
        ≤ K₀ * Real.sqrt (∫ x, (f x - truncFun M f x) ^ 2 ∂π) *
            (2 * Real.sqrt (∫ x, f x ^ 2 ∂π)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hK₀ (Real.sqrt_nonneg _))
      _ = _ := by ring
  have hlim_rhs : Tendsto (fun M : ℕ ↦
      K₀ * (2 * Real.sqrt (∫ x, f x ^ 2 ∂π)) *
        Real.sqrt (∫ x, (f x - truncFun M f x) ^ 2 ∂π)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero, Function.comp_def] using
      ((Real.continuous_sqrt.tendsto 0).comp (tendsto_integral_sq_sub_truncFun hf)).const_mul _
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ by simpa only [Real.norm_eq_abs] using hbd M)
      hlim_rhs

/-- Nonnegativity of `asymptoticVarFun P π k f` for every `f ∈ L²(π)` under uniform ergodicity. -/
theorem asymptoticVarFun_nonneg {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π)
    (hπ : P.Invariant π) {f : 𝒳 → ℝ} (hf : MemLp f 2 π) (k : ℕ) :
    0 ≤ asymptoticVarFun P π k f := by
  have hnn (M : ℕ) : 0 ≤ asymptoticVarFun P π k (truncFun M f) := by
    rw [asymptoticVarFun_eq_asymptoticVariance hP hπ (abs_truncFun_le M f) k]
    exact Kernel.asymptoticVariance_nonneg P π _
  exact ge_of_tendsto (tendsto_asymptoticVarFun_truncFun hP hπ hf k) (.of_forall hnn)

private lemma sum_pow_succ_le_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (S : Finset ℕ)
    (φ : ℕ → ℕ) (hφ_inj : Set.InjOn φ S) (ψ : ℕ → ℕ) (hψ : ∀ j ∈ S, ψ j = φ j + 1) :
    ∑ j ∈ S, r ^ ψ j ≤ r * (1 - r)⁻¹ := by
  have hs : Summable fun d : ℕ ↦ r ^ (d + 1) :=
    (summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective
  calc ∑ j ∈ S, r ^ ψ j = ∑ j ∈ S, r ^ (φ j + 1) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hψ j hj]
    _ = ∑ d ∈ S.image φ, r ^ (d + 1) :=
        (Finset.sum_image (f := fun d ↦ r ^ (d + 1)) hφ_inj).symm
    _ ≤ ∑' d : ℕ, r ^ (d + 1) := hs.sum_le_tsum _ fun _ _ ↦ pow_nonneg hr0 _
    _ = r * (1 - r)⁻¹ := by
        simp_rw [pow_succ']
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]

private lemma l2_bound_lookAheadFunEst {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π)
    (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳} {Q : Measure Ω} (hX : IsMarkovScheme X π P Q)
    (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {h : 𝒳 → ℝ}, MemLp h 2 π → ∀ n : ℕ,
      ∫ ω, (Real.sqrt (n : ℝ) * (lookAheadFunEst P X k n h ω - ∫ y, h y ∂π)) ^ 2 ∂Q ≤
        K * ∫ z, h z ^ 2 ∂π := by
  have : IsProbabilityMeasure Q := hX.isProbabilityMeasure
  obtain ⟨C, hC, ρ, hρ0, hρ1, htv⟩ := isUniformlyErgodic_iff_forall_dirac.mp hP
  have hsqrt_lt : Real.sqrt ρ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hρ1)
  have hsqrt_nn : 0 ≤ Real.sqrt ρ := Real.sqrt_nonneg ρ
  let K : ℝ := 1 + 2 * Real.sqrt (2 * C) * Real.sqrt ρ * (1 - Real.sqrt ρ)⁻¹
  refine ⟨K, by positivity, fun {h} hh n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, integral_zero]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let g : 𝒳 → ℝ := (P ^ k).integralOp h
  have hg_mem : MemLp g 2 π := memLp_integralOp_pow hπ hh k
  have hg_mean : ∫ y, g y ∂π = ∫ y, h y ∂π := integral_integralOp_pow_eq hπ hh k
  have hYi_mem (i : ℕ) (hi : 1 ≤ i) : MemLp (fun ω ↦ g (X i ω)) 2 Q :=
    (hX.hasLaw_stationary hπ hi).memLp_comp hg_mem
  have hYi_mean (i : ℕ) (hi : 1 ≤ i) : ∫ ω, g (X i ω) ∂Q = ∫ y, h y ∂π := by
    have hcomp := (hX.hasLaw_stationary hπ hi).integral_comp
      (f := g) ((P ^ k).measurable_integralOp (measurable_of_countable h)).aestronglyMeasurable
    exact hcomp.trans hg_mean
  have hest_mem : MemLp (lookAheadFunEst P X k n h) 2 Q := by
    have hsum : MemLp (fun ω ↦ ∑ i ∈ Finset.Icc 1 n, g (X i ω)) 2 Q := by
      rw [show (fun ω ↦ ∑ i ∈ Finset.Icc 1 n, g (X i ω)) =
          ∑ i ∈ Finset.Icc 1 n, fun ω ↦ g (X i ω) by ext ω; simp]
      exact memLp_finsetSum' _ fun i hi ↦ hYi_mem i (Finset.mem_Icc.mp hi).1
    rw [lookAheadFunEst_eq]
    exact hsum.const_mul (n : ℝ)⁻¹
  have hest_mean : ∫ ω, lookAheadFunEst P X k n h ω ∂Q = ∫ y, h y ∂π := by
    simp_rw [lookAheadFunEst_def, integral_const_mul]
    rw [integral_finsetSum _ fun i hi ↦ (hYi_mem i (Finset.mem_Icc.mp hi).1).integrable one_le_two,
      Finset.sum_congr rfl fun i hi ↦ hYi_mean i (Finset.mem_Icc.mp hi).1,
      Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hvar_eq : ∫ ω, (Real.sqrt (n : ℝ) * (lookAheadFunEst P X k n h ω - ∫ y, h y ∂π)) ^ 2 ∂Q =
      (n : ℝ) * Var[lookAheadFunEst P X k n h; Q] := by
    simp_rw [mul_pow, Real.sq_sqrt hn_pos.le, integral_const_mul]
    rw [variance_eq_integral hest_mem.aemeasurable, hest_mean]
  have hvar_expand : Var[lookAheadFunEst P X k n h; Q] =
      ((n : ℝ) ^ 2)⁻¹ * ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
        cov[fun ω ↦ g (X i ω), fun ω ↦ g (X j ω); Q] := by
    rw [lookAheadFunEst_eq, variance_const_mul,
      show (fun ω ↦ ∑ i ∈ Finset.Icc 1 n, g (X i ω)) =
          ∑ i ∈ Finset.Icc 1 n, fun ω ↦ g (X i ω) by ext ω; simp,
      variance_sum' fun i hi ↦ hYi_mem i (Finset.mem_Icc.mp hi).1, inv_pow]
  have hrow_bd : ∀ i ∈ Finset.Icc 1 n,
      ∑ j ∈ Finset.Icc 1 n, cov[fun ω ↦ g (X i ω), fun ω ↦ g (X j ω); Q] ≤
        K * ∫ z, h z ^ 2 ∂π := by
    intro i hi
    have hi1 := (Finset.mem_Icc.mp hi).1
    have hcov_bd (j : ℕ) (hj1 : 1 ≤ j) :
        cov[fun ω ↦ g (X i ω), fun ω ↦ g (X j ω); Q] ≤
          Real.sqrt (2 * C) * (Real.sqrt ρ) ^ (max i j - min i j) * ∫ z, h z ^ 2 ∂π := by
      have hc1 : cov[fun ω ↦ g (X i ω), fun ω ↦ g (X j ω); Q] =
          if i ≤ j then funLagCov P π k (j - i) h else funLagCov P π k (i - j) h :=
        cov_lookAheadContrib_fun_eq_of_isMarkovScheme hπ hX hh k k hi1 hj1
      have hcentered_le := integral_sub_mean_sq_le hh
      by_cases hij : i ≤ j
      · simp only [hij, ↓reduceIte] at hc1
        rw [hc1, max_eq_right hij, min_eq_left hij]
        exact (le_abs_self _).trans
          ((abs_funLagCov_le_of_tvDist hπ hC.le hρ0 htv hh k (j - i)).trans
            (mul_le_mul_of_nonneg_left hcentered_le (by positivity)))
      · have hji := le_of_not_ge hij
        simp only [hij, ↓reduceIte] at hc1
        rw [hc1, max_eq_left hji, min_eq_right hji]
        exact (le_abs_self _).trans
          ((abs_funLagCov_le_of_tvDist hπ hC.le hρ0 htv hh k (i - j)).trans
            (mul_le_mul_of_nonneg_left hcentered_le (by positivity)))
    have hdiag : cov[fun ω ↦ g (X i ω), fun ω ↦ g (X i ω); Q] ≤ ∫ z, h z ^ 2 ∂π := by
      rw [covariance_self (hYi_mem i hi1).aestronglyMeasurable.aemeasurable,
        variance_eq_sub (hYi_mem i hi1), hYi_mean i hi1]
      have hint_sq : ∫ ω, (fun ω ↦ g (X i ω)) ω ^ 2 ∂Q = ∫ y, g y ^ 2 ∂π :=
        (hX.hasLaw_stationary hπ hi1).integral_comp (f := fun y ↦ g y ^ 2)
          (((P ^ k).measurable_integralOp (measurable_of_countable h)).pow_const
            2).aestronglyMeasurable
      simp_rw [Pi.pow_apply, hint_sq]
      exact (sub_le_self _ (sq_nonneg _)).trans (integral_sq_integralOp_pow_le hπ hh k)
    have hsplit : ∑ j ∈ Finset.Icc 1 n, cov[fun ω ↦ g (X i ω), fun ω ↦ g (X j ω); Q] =
        cov[fun ω ↦ g (X i ω), fun ω ↦ g (X i ω); Q] +
          ∑ j ∈ (Finset.Icc 1 n).filter (fun j ↦ i < j),
            cov[fun ω ↦ g (X i ω), fun ω ↦ g (X j ω); Q] +
          ∑ j ∈ (Finset.Icc 1 n).filter (fun j ↦ j < i),
            cov[fun ω ↦ g (X i ω), fun ω ↦ g (X j ω); Q] := by
      have hi_mem := Finset.mem_Icc.mp hi
      have hdisj : Disjoint ({i} : Finset ℕ)
          (((Finset.Icc 1 n).filter (fun j ↦ i < j)) ∪
            ((Finset.Icc 1 n).filter (fun j ↦ j < i))) := by
        rw [Finset.disjoint_singleton_left, Finset.mem_union]
        rintro (hm | hm) <;> simp only [Finset.mem_filter] at hm <;> omega
      have hdisj2 : Disjoint ((Finset.Icc 1 n).filter (fun j ↦ i < j))
          ((Finset.Icc 1 n).filter (fun j ↦ j < i)) := by
        rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
      have hunion : Finset.Icc 1 n = insert i
          (((Finset.Icc 1 n).filter (fun j ↦ i < j)) ∪
            ((Finset.Icc 1 n).filter (fun j ↦ j < i))) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
        omega
      conv_lhs => rw [hunion, Finset.sum_insert (Finset.disjoint_singleton_left.mp hdisj),
        Finset.sum_union hdisj2]
      ring
    have hside (S : Finset ℕ) (φ : ℕ → ℕ) (hφ_inj : Set.InjOn φ S)
        (hbd : ∀ j ∈ S, cov[fun ω ↦ g (X i ω), fun ω ↦ g (X j ω); Q] ≤
          Real.sqrt (2 * C) * (Real.sqrt ρ) ^ (φ j + 1) * ∫ z, h z ^ 2 ∂π) :
        ∑ j ∈ S, cov[fun ω ↦ g (X i ω), fun ω ↦ g (X j ω); Q] ≤
          Real.sqrt (2 * C) * Real.sqrt ρ * (1 - Real.sqrt ρ)⁻¹ * ∫ z, h z ^ 2 ∂π := by
      calc ∑ j ∈ S, cov[fun ω ↦ g (X i ω), fun ω ↦ g (X j ω); Q]
          ≤ ∑ j ∈ S, Real.sqrt (2 * C) * (Real.sqrt ρ) ^ (φ j + 1) * ∫ z, h z ^ 2 ∂π :=
            Finset.sum_le_sum hbd
        _ = Real.sqrt (2 * C) * (∑ j ∈ S, (Real.sqrt ρ) ^ (φ j + 1)) * ∫ z, h z ^ 2 ∂π := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ Real.sqrt (2 * C) * (Real.sqrt ρ * (1 - Real.sqrt ρ)⁻¹) * ∫ z, h z ^ 2 ∂π := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
              (integral_nonneg fun _ ↦ sq_nonneg _)
            exact sum_pow_succ_le_geom hsqrt_nn hsqrt_lt S φ hφ_inj (fun j ↦ φ j + 1) fun _ _ ↦ rfl
        _ = _ := by ring
    have hsum_gt := hside ((Finset.Icc 1 n).filter (fun j ↦ i < j)) (fun j ↦ j - (i + 1))
      (fun a ha b hb hab ↦ by
        dsimp only at hab
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega)
      fun j hj ↦ by
        have hj1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
        have hlt := (Finset.mem_filter.mp hj).2
        have h1 := hcov_bd j hj1
        rw [max_eq_right hlt.le, min_eq_left hlt.le, show j - i = j - (i + 1) + 1 by omega] at h1
        exact h1
    have hsum_lt := hside ((Finset.Icc 1 n).filter (fun j ↦ j < i)) (fun j ↦ i - (j + 1))
      (fun a ha b hb hab ↦ by
        dsimp only at hab
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega)
      fun j hj ↦ by
        have hj1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
        have hlt := (Finset.mem_filter.mp hj).2
        have h1 := hcov_bd j hj1
        rw [max_eq_left hlt.le, min_eq_right hlt.le, show i - j = i - (j + 1) + 1 by omega] at h1
        exact h1
    rw [hsplit]
    calc cov[fun ω ↦ g (X i ω), fun ω ↦ g (X i ω); Q] + _ + _
        ≤ ∫ z, h z ^ 2 ∂π +
            Real.sqrt (2 * C) * Real.sqrt ρ * (1 - Real.sqrt ρ)⁻¹ * ∫ z, h z ^ 2 ∂π +
            Real.sqrt (2 * C) * Real.sqrt ρ * (1 - Real.sqrt ρ)⁻¹ * ∫ z, h z ^ 2 ∂π := by
          linarith
      _ = K * ∫ z, h z ^ 2 ∂π := by dsimp only [K]; ring
  rw [hvar_eq, hvar_expand]
  have hsum_le : ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
      cov[fun ω ↦ g (X i ω), fun ω ↦ g (X j ω); Q] ≤ (n : ℝ) * (K * ∫ z, h z ^ 2 ∂π) := by
    refine (Finset.sum_le_sum fun i hi ↦ hrow_bd i hi).trans_eq ?_
    rw [Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul]
  calc (n : ℝ) * (((n : ℝ) ^ 2)⁻¹ * ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
        cov[fun ω ↦ g (X i ω), fun ω ↦ g (X j ω); Q])
      ≤ (n : ℝ) * (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * (K * ∫ z, h z ^ 2 ∂π))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity)) hn_pos.le
    _ = K * ∫ z, h z ^ 2 ∂π := by field_simp [hn_pos.ne']

/-- **Proposition 2.9 (`prop:clt-functional`)**: under uniform ergodicity and stationary
`IsMarkovScheme X π P Q`, for every `f ∈ L²(π)` (without boundedness hypotheses),
`√n (\hat{π}_n^k(f) - π(f))` converges in distribution to `𝓝(0, σ_k^2(f))`. -/
theorem prop_2_9_clt_functional {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π)
    {X : ℕ → Ω → 𝒳} {Q : Measure Ω} (hX : IsMarkovScheme X π P Q) (k : ℕ)
    {f : 𝒳 → ℝ} (hf : MemLp f 2 π)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨asymptoticVarFun P π k f,
      asymptoticVarFun_nonneg hP hπ hf k⟩) P') :
    (@TendstoInDistribution ℕ ℝ Ω' (fun _ ↦ Ω) (fun _ ↦ inferInstance) inferInstance inferInstance
      inferInstance inferInstance
      (fun (n : ℕ) (ω : Ω) ↦ Real.sqrt (n : ℝ) * (lookAheadFunEst P X k n f ω - ∫ y, f y ∂π))
      atTop Z (fun _ ↦ Q) (fun _ ↦ hX.isProbabilityMeasure) P' inferInstance) := by
  have : IsProbabilityMeasure Q := hX.isProbabilityMeasure
  let Y (φ : 𝒳 → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
    Real.sqrt (n : ℝ) * (lookAheadFunEst P X k n φ ω - ∫ y, φ y ∂π)
  have hY_meas (φ : 𝒳 → ℝ) (n : ℕ) : AEMeasurable (Y φ n) Q := by
    dsimp only [Y]
    simp_rw [lookAheadFunEst_eq]
    have hX_meas : ∀ i ∈ Finset.Icc 1 n,
        AEMeasurable (fun ω ↦ (P ^ k).integralOp φ (X i ω)) Q := fun i hi ↦
      ((P ^ k).measurable_integralOp (measurable_of_countable φ)).aemeasurable.comp_aemeasurable
        (hX.hasLaw_of_one_le (Finset.mem_Icc.mp hi).1).aemeasurable
    exact (((Finset.aemeasurable_fun_sum _ hX_meas).const_mul _).sub
      aemeasurable_const).const_mul _
  refine ⟨hY_meas f, hZ.aemeasurable, (tendsto_iff_forall_lipschitz_integral_tendsto).mpr ?_⟩
  rintro F ⟨C_F, hF_bdd⟩ ⟨L, hF_lip⟩
  simp only [ProbabilityMeasure.coe_mk]
  change Tendsto (fun n ↦ ∫ x, F x ∂(Q.map (Y f n))) atTop (𝓝 (∫ x, F x ∂(P'.map Z)))
  have hmap (n : ℕ) : ∫ x, F x ∂(Q.map (Y f n)) = ∫ ω, F (Y f n ω) ∂Q :=
    integral_map (hY_meas f n) hF_lip.continuous.aestronglyMeasurable
  simp_rw [hmap]
  have hZ_eq : ∫ x, F x ∂(P'.map Z) = ∫ x, F x ∂(gaussianReal 0 ⟨asymptoticVarFun P π k f,
      asymptoticVarFun_nonneg hP hπ hf k⟩) := by rw [hZ.map_eq]
  rw [hZ_eq]
  obtain ⟨n₀, ε₀, ν, hn₀, hε₀, _, hD⟩ := hP.exists_isDoeblinMinorized
  obtain ⟨K_mix, hK_mix, hL2⟩ := l2_bound_lookAheadFunEst hP hπ hX k
  let v : ℝ≥0 := ⟨asymptoticVarFun P π k f, asymptoticVarFun_nonneg hP hπ hf k⟩
  let v_trunc : ℕ → ℝ≥0 := fun M ↦
    ⟨asymptoticVarFun P π k (truncFun M f),
      asymptoticVarFun_nonneg hP hπ (memLp_truncFun M f) k⟩
  let F' : BoundedContinuousFunction ℝ ℝ :=
  { toFun := F
    continuous_toFun := hF_lip.continuous
    map_bounded' := ⟨C_F, hF_bdd⟩ }
  have hcont_g : Continuous (fun t : ℝ≥0 ↦ (gaussianReal 0 t).toProbabilityMeasure) :=
    Continuous.gaussianReal continuous_const continuous_id
  have hv_lim : Tendsto v_trunc atTop (𝓝 v) :=
    tendsto_subtype_rng.mpr (tendsto_asymptoticVarFun_truncFun hP hπ hf k)
  have htermC_lim : Tendsto (fun M ↦ ∫ x, F x ∂(gaussianReal 0 (v_trunc M)))
      atTop (𝓝 (∫ x, F x ∂(gaussianReal 0 v))) := by
    have hprob := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      ((hcont_g.tendsto v).comp hv_lim)) F'
    simpa only [F', Function.comp_apply, Measure.coe_toProbabilityMeasure,
      BoundedContinuousFunction.coe_mk] using hprob
  have htermA_lim : Tendsto (fun M ↦ (L : ℝ) *
      Real.sqrt (K_mix * ∫ x, (f x - truncFun M f x) ^ 2 ∂π)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun M ↦ K_mix * ∫ x, (f x - truncFun M f x) ^ 2 ∂π) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_integral_sq_sub_truncFun hf).const_mul K_mix
    simpa only [Function.comp_def, mul_zero, Real.sqrt_zero] using
      (((Real.continuous_sqrt.tendsto 0).comp hmul).const_mul (L : ℝ))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp htermA_lim (ε / 3) (by positivity)
  obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp htermC_lim (ε / 3) (by positivity)
  let M : ℕ := max M₁ M₂
  have htermA_M : (L : ℝ) * Real.sqrt (K_mix * ∫ x, (f x - truncFun M f x) ^ 2 ∂π) < ε / 3 := by
    have h1 := hM₁ M (le_max_left M₁ M₂)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg L)
      (Real.sqrt_nonneg _))] at h1
  have htermC_M : |∫ x, F x ∂(gaussianReal 0 (v_trunc M)) - ∫ x, F x ∂(gaussianReal 0 v)| <
      ε / 3 := by simpa only [Real.dist_eq] using hM₂ M (le_max_right M₁ M₂)
  let fM : 𝒳 → ℝ := truncFun M f
  let hM : 𝒳 → ℝ := (P ^ k).integralOp fM
  have hhM_meas : Measurable hM := (P ^ k).measurable_integralOp (measurable_of_countable fM)
  have hhM_bdd : ∀ y, |hM y| ≤ (M : ℝ) :=
    (P ^ k).abs_integralOp_le (Nat.cast_nonneg M) (abs_truncFun_le M f)
  have hvar_eq : (v_trunc M : ℝ≥0) =
      ⟨P.asymptoticVariance π hM, P.asymptoticVariance_nonneg π hM⟩ :=
    Subtype.ext (asymptoticVarFun_eq_asymptoticVariance hP hπ (abs_truncFun_le M f) k)
  have hclt_M := Kernel.tendstoInDistribution_cesaro_of_isDoeblinMinorized (μ₀ := π) hD hn₀ hε₀
    hπ hhM_meas hhM_bdd (Z := (id : ℝ → ℝ)) (P' := gaussianReal 0 (v_trunc M))
    (by rw [hvar_eq]; exact ProbabilityTheory.HasLaw.id)
  have htermB_lim : Tendsto (fun n ↦ ∫ ω, F (Y fM n ω) ∂Q) atTop
      (𝓝 (∫ x, F x ∂(gaussianReal 0 (v_trunc M)))) := by
    have h1 := ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hclt_M.forall_aemeasurable hclt_M.aemeasurable_limit).mp hclt_M) F'
    simp only [F', BoundedContinuousFunction.coe_mk, id_eq] at h1
    have hid (n : ℕ) : ∫ ω, F (Y fM n ω) ∂Q =
        ∫ xseq, F (((n : ℝ)⁻¹).sqrt * ∑ m ∈ Finset.range n, (hM (xseq m) - ∫ z, hM z ∂π))
          ∂(markovChainLaw π P) := by
      have hlaw := isMarkovScheme_iff.mp hX
      have hrew (ω : ℕ → 𝒳) : ((n : ℝ)⁻¹).sqrt * ∑ m ∈ Finset.range n, (hM (ω m) - ∫ z, hM z ∂π) =
          Real.sqrt (n : ℝ) *
            ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, hM (ω (i - 1)) - ∫ z, fM z ∂π) := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hmean : ∫ z, hM z ∂π = ∫ z, fM z ∂π :=
          integral_integralOp_pow_eq hπ (memLp_truncFun M f) k
        have hsum_eq : ∑ m ∈ Finset.range n, hM (ω m) =
            ∑ i ∈ Finset.Icc 1 n, hM (ω (i - 1)) := by
          rw [Finset.range_eq_Ico, show Finset.Icc 1 n = Finset.Ico 1 (n + 1) by
            ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
          simpa using Finset.sum_Ico_add' (fun i ↦ hM (ω (i - 1))) 0 n 1
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          hmean, hsum_eq]
        have h1 : ((n : ℝ)⁻¹).sqrt = Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ := by
          rw [Real.sqrt_inv]
          calc (Real.sqrt (n : ℝ))⁻¹
              = (Real.sqrt (n : ℝ))⁻¹ * ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (n : ℝ)⁻¹) := by
                rw [Real.mul_self_sqrt hn_pos.le, mul_inv_cancel₀ hn_pos.ne', mul_one]
            _ = Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ := by
                rw [← mul_assoc ((Real.sqrt (n : ℝ))⁻¹), ← mul_assoc ((Real.sqrt (n : ℝ))⁻¹),
                  inv_mul_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne', one_mul]
        rw [h1]
        have hinv_n : (n : ℝ)⁻¹ * (n : ℝ) = 1 := inv_mul_cancel₀ hn_pos.ne'
        calc Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ *
              (∑ i ∈ Finset.Icc 1 n, hM (ω (i - 1)) - (n : ℝ) * ∫ z, fM z ∂π)
            = Real.sqrt (n : ℝ) *
                ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, hM (ω (i - 1)) -
                  ((n : ℝ)⁻¹ * (n : ℝ)) * ∫ z, fM z ∂π) := by ring
          _ = Real.sqrt (n : ℝ) *
                ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, hM (ω (i - 1)) - ∫ z, fM z ∂π) := by
              rw [hinv_n, one_mul]
      have hmeas_g : Measurable fun xseq : ℕ → 𝒳 ↦
          F (((n : ℝ)⁻¹).sqrt * ∑ m ∈ Finset.range n, (hM (xseq m) - ∫ z, hM z ∂π)) :=
        hF_lip.continuous.measurable.comp <| measurable_const.mul <| Finset.measurable_sum _
          fun m _ ↦ (hhM_meas.comp (measurable_pi_apply m)).sub measurable_const
      rw [← hlaw.integral_comp hmeas_g.aestronglyMeasurable]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only [Function.comp_def, Y]
      rw [lookAheadFunEst_def, hrew (fun m ↦ X (m + 1) ω)]
      refine congrArg F (congrArg (Real.sqrt (n : ℝ) * ·)
        (congrArg (· - ∫ z, fM z ∂π) (congrArg ((n : ℝ)⁻¹ * ·)
          (Finset.sum_congr rfl fun i hi ↦ ?_))))
      dsimp only [hM]
      rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1]
    simpa only [hid, id_eq] using h1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htermB_lim (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have htermB_n : |∫ ω, F (Y fM n ω) ∂Q - ∫ x, F x ∂(gaussianReal 0 (v_trunc M))| < ε / 3 := by
    simpa only [Real.dist_eq] using hN n hn
  have hF_int (φ : 𝒳 → ℝ) : Integrable (fun ω ↦ F (Y φ n ω)) Q :=
    Integrable.of_bound
      (hF_lip.continuous.measurable.comp_aemeasurable (hY_meas φ n)).aestronglyMeasurable
      (|F 0| + C_F) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        calc |F (Y φ n ω)|
            = |(F (Y φ n ω) - F 0) + F 0| := by ring_nf
          _ ≤ |F (Y φ n ω) - F 0| + |F 0| := abs_add_le _ _
          _ ≤ C_F + |F 0| := add_le_add (by simpa [Real.dist_eq] using hF_bdd _ 0) le_rfl
          _ = |F 0| + C_F := add_comm _ _)
  have hae_diff : ∀ᵐ ω ∂Q, Y f n ω - Y fM n ω = Y (fun z ↦ f z - fM z) n ω := by
    have hae_pi : ∀ᵐ y ∂π, (P ^ k).integralOp (fun z ↦ f z - fM z) y =
        (P ^ k).integralOp f y - (P ^ k).integralOp fM y := by
      filter_upwards [ae_memLp_pow_apply hπ hf k] with y hy
      rw [Kernel.integralOp_apply, Kernel.integralOp_apply, Kernel.integralOp_apply,
        integral_sub (hy.integrable one_le_two) (Integrable.of_bound
          (measurable_of_countable fM).aestronglyMeasurable M
          (.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using abs_truncFun_le M f z))]
    have hae_all : ∀ᵐ ω ∂Q, ∀ i ∈ Finset.Icc 1 n,
        (P ^ k).integralOp (fun z ↦ f z - fM z) (X i ω) =
          (P ^ k).integralOp f (X i ω) - (P ^ k).integralOp fM (X i ω) :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun i hi ↦
        ae_of_ae_map (hX.hasLaw_stationary hπ (Finset.mem_Icc.mp hi).1).aemeasurable
          (by rwa [(hX.hasLaw_stationary hπ (Finset.mem_Icc.mp hi).1).map_eq])
    filter_upwards [hae_all] with ω hω
    simp only [Y, lookAheadFunEst_def]
    rw [Finset.sum_congr rfl hω, Finset.sum_sub_distrib,
      integral_sub (hf.integrable one_le_two) ((memLp_truncFun M f).integrable one_le_two)]
    ring
  have hdiff_mem : MemLp (fun ω ↦ Y f n ω - Y fM n ω) 2 Q := by
    have hY_mem (φ : 𝒳 → ℝ) (hφ : MemLp φ 2 π) : MemLp (Y φ n) 2 Q := by
      have hsum : MemLp (fun ω ↦ ∑ i ∈ Finset.Icc 1 n, (P ^ k).integralOp φ (X i ω)) 2 Q := by
        rw [show (fun ω ↦ ∑ i ∈ Finset.Icc 1 n, (P ^ k).integralOp φ (X i ω)) =
            ∑ i ∈ Finset.Icc 1 n, fun ω ↦ (P ^ k).integralOp φ (X i ω) by ext ω; simp]
        exact memLp_finsetSum' _ fun i hi ↦
          (hX.hasLaw_stationary hπ (Finset.mem_Icc.mp hi).1).memLp_comp
            (memLp_integralOp_pow hπ hφ k)
      dsimp only [Y]; simp_rw [lookAheadFunEst_eq]
      exact ((hsum.const_mul (n : ℝ)⁻¹).sub (memLp_const _)).const_mul _
    exact (hY_mem f hf).sub (hY_mem fM (memLp_truncFun M f))
  have htermA_n : |∫ ω, F (Y f n ω) ∂Q - ∫ ω, F (Y fM n ω) ∂Q| < ε / 3 := by
    have hcs := abs_integral_mul_le_sqrt_mul_sqrt hdiff_mem.abs (memLp_const (1 : ℝ))
    have hsq_1 : ∫ _ : Ω, (1 : ℝ) ^ 2 ∂Q = 1 := by simp [probReal_univ]
    have hL2_sub : ∫ ω, |Y f n ω - Y fM n ω| ^ 2 ∂Q ≤
        K_mix * ∫ x, (f x - fM x) ^ 2 ∂π := by
      have heq : ∫ ω, |Y f n ω - Y fM n ω| ^ 2 ∂Q = ∫ ω, (Y (fun z ↦ f z - fM z) n ω) ^ 2 ∂Q :=
        integral_congr_ae (hae_diff.mono fun ω hω ↦ by dsimp only; rw [sq_abs, hω])
      rw [heq]
      exact hL2 (hf.sub (memLp_truncFun M f)) n
    have h1 : |∫ ω, F (Y f n ω) ∂Q - ∫ ω, F (Y fM n ω) ∂Q| ≤
        (L : ℝ) * Real.sqrt (K_mix * ∫ x, (f x - fM x) ^ 2 ∂π) := by
      calc |∫ ω, F (Y f n ω) ∂Q - ∫ ω, F (Y fM n ω) ∂Q|
          = |∫ ω, (F (Y f n ω) - F (Y fM n ω)) ∂Q| := by rw [integral_sub (hF_int f) (hF_int fM)]
        _ ≤ ∫ ω, |F (Y f n ω) - F (Y fM n ω)| ∂Q := abs_integral_le_integral_abs
        _ ≤ ∫ ω, (L : ℝ) * |Y f n ω - Y fM n ω| ∂Q :=
            integral_mono ((hF_int f).sub (hF_int fM)).abs
              (hdiff_mem.abs.integrable one_le_two |>.const_mul _) fun ω ↦ by
              simpa only [Real.dist_eq, NNReal.coe_mul, NNReal.val_eq_coe] using
                hF_lip.dist_le_mul (Y f n ω) (Y fM n ω)
        _ = (L : ℝ) * ∫ ω, |Y f n ω - Y fM n ω| * 1 ∂Q := by
            simp only [mul_one, integral_const_mul]
        _ ≤ (L : ℝ) * (Real.sqrt (∫ ω, |Y f n ω - Y fM n ω| ^ 2 ∂Q) *
              Real.sqrt (∫ _ : Ω, (1 : ℝ) ^ 2 ∂Q)) :=
            mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hcs) (NNReal.coe_nonneg L)
        _ ≤ (L : ℝ) * Real.sqrt (K_mix * ∫ x, (f x - fM x) ^ 2 ∂π) := by
            rw [hsq_1, Real.sqrt_one, mul_one]
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hL2_sub) (NNReal.coe_nonneg L)
    exact h1.trans_lt htermA_M
  rw [Real.dist_eq]
  calc |∫ ω, F (Y f n ω) ∂Q - ∫ x, F x ∂(gaussianReal 0 v)|
      = |(∫ ω, F (Y f n ω) ∂Q - ∫ ω, F (Y fM n ω) ∂Q) +
          (∫ ω, F (Y fM n ω) ∂Q - ∫ x, F x ∂(gaussianReal 0 (v_trunc M))) +
          (∫ x, F x ∂(gaussianReal 0 (v_trunc M)) - ∫ x, F x ∂(gaussianReal 0 v))| := by
        congr 1; ring
    _ ≤ |∫ ω, F (Y f n ω) ∂Q - ∫ ω, F (Y fM n ω) ∂Q| +
          |∫ ω, F (Y fM n ω) ∂Q - ∫ x, F x ∂(gaussianReal 0 (v_trunc M))| +
          |∫ x, F x ∂(gaussianReal 0 (v_trunc M)) - ∫ x, F x ∂(gaussianReal 0 v)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add htermA_n htermB_n) htermC_M
    _ = ε := by ring

end Proposition2_9

end Papers.arxiv_2610_04069
