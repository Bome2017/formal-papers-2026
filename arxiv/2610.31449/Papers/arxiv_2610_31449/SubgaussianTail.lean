module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Juškevičius and Matas Šileikis,
   "Concentration inequalities for vector-valued martingales", arXiv:2610.31449,
   https://arxiv.org/abs/2610.31449. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.RademacherComparison
public import PaperLib.Probability.GaussianTail.CubicInversion
public import PaperLib.Probability.Martingale.KallenbergSztencel
public import Papers.arxiv_2610_31449.Moments

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Probability.Independence.InfinitePi

/-!
# Subgaussian Tail Comparison for Vector-Valued Martingales

This module formalizes Section 4's Kallenberg–Sztencel reduction, Pinelis comparison, Bentkus–
Kalosha–van Zuijlen cubic inversion, and main subgaussian tail inequality
(`\label{thm:subgaussian_tail}`) of Juškevičius and Šileikis, *Concentration inequalities for
vector-valued martingales* (`arXiv:2610.31449`, staged source dated `2026-10-22`, licensed under
CC BY 4.0):

1. **Kallenberg–Sztencel planar reduction** (`\label{lem:KS}`):
   `VectorMartingale.exists_planar_martingale_identDistrib_norm` reduces any discrete-time
   martingale taking values in an arbitrary real Hilbert space $E$ over horizon $n$ to an
   $\mathbb{R}^2$-valued martingale preserving initial vanishing, joint norm distributions,
   joint increment-norm distributions, and almost-sure increment bounds.
2. **Pinelis Rademacher-to-Gaussian comparison** (`\label{lem:comparison}`):
   `VectorMartingale.integral_rademacher_le_gaussianReal` and its unconditional lower-integral
   counterpart `VectorMartingale.lintegral_rademacher_le_gaussianReal` compare
   $\sum_{k<n} a_k \xi_k$ against a centered Gaussian $\mathcal{N}(0, v)$ with
   $v = \sum_{k<n} a_k^2$ for every $C^2$ test function with convex second derivative.
3. **Gaussian cubic inversion** (`\label{lem:inversion_Gaussian}`):
   `VectorMartingale.sInf_integral_posPart_sub_cube_div_le_gaussianReal` establishes
   $\inf_{h < x} \mathbb{E}[(Z - h)_+^3] / (x - h)^3 \le \frac{2e^3}{9} P(Z \ge x)$ for every
   real Gaussian variable $Z \sim \mathcal{N}(m, v)$ and $x \in \mathbb{R}$.
4. **Subgaussian tail bound** (`\label{thm:subgaussian_tail}`):
   `VectorMartingale.measureReal_norm_ge_le_subgaussian_tail` proves that for any real
   Hilbert-space martingale $(M_k)$ with $M_0 = 0$ a.s. and $\|M_{k+1} - M_k\| \le a_k$ a.s.
   for $k < n$, every $x \ge 0$ satisfies
   $$
     P(\|M_n\| \ge x) \le \frac{2 e^3}{9} P'(|Z| \ge x)
   $$
   for any centered Gaussian $Z \sim \mathcal{N}(0, v)$ with $v = \sum_{k<n} a_k^2$ (uniformly for
   both $v > 0$ and $v = 0$).
5. **Non-vacuity witness**:
   `VectorMartingale.exists_nontrivial_subgaussian_tail_witness_finThree` exhibits an explicit
   2-step martingale in `EuclideanSpace ℝ (Fin 3)` with linearly independent orthogonal second
   increments, satisfying all hypotheses jointly with nontrivial tail probabilities strictly
   between $0$ and $1$.

## Main declarations

* `VectorMartingale.exists_planar_martingale_identDistrib_norm`
* `VectorMartingale.integral_rademacher_le_gaussianReal`
* `VectorMartingale.lintegral_rademacher_le_gaussianReal`
* `VectorMartingale.sInf_integral_posPart_sub_cube_div_le_gaussianReal`
* `VectorMartingale.measureReal_norm_ge_le_subgaussian_tail`
* `VectorMartingale.exists_nontrivial_subgaussian_tail_witness_finThree`

## Source correspondence

Read against `main__3_.tex`:
* `\label{lem:KS}`: `VectorMartingale.exists_planar_martingale_identDistrib_norm`
* `\label{lem:comparison}`: `VectorMartingale.integral_rademacher_le_gaussianReal`,
  `VectorMartingale.lintegral_rademacher_le_gaussianReal`
* `\label{lem:inversion_Gaussian}`:
  `VectorMartingale.sInf_integral_posPart_sub_cube_div_le_gaussianReal`
* `\label{thm:subgaussian_tail}`: `VectorMartingale.measureReal_norm_ge_le_subgaussian_tail`

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2610_31449

namespace VectorMartingale

/-! ### Reduction, Rademacher comparison, and Gaussian cubic inversion lemmas -/

section TechnicalLemmas

universe u

/-- **Kallenberg–Sztencel planar reduction (`lem:KS`)**: for any discrete-time martingale `M`
taking values in an arbitrary real Hilbert space `E` and any horizon `n : ℕ`, there exists a
filtered probability space `(Ω', mΩ', P', ℱ')` in the same universe as `Ω` and a planar martingale
`N : ℕ → Ω' → EuclideanSpace ℝ (Fin 2)` preserving initial vanishing, the joint law of
`(‖M k‖)_{k ≤ n}`, the joint law of increment norms `(‖M (k + 1) - M k‖)_{k < n}`, almost-sure
increment-norm envelopes, and the marginal law of `‖M n‖`. -/
theorem exists_planar_martingale_identDistrib_norm {E : Type*} {Ω : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E} (hM : Martingale M ℱ P) (n : ℕ) :
    ∃ (Ω' : Type u) (mΩ' : MeasurableSpace Ω') (P' : @Measure Ω' mΩ')
      (ℱ' : Filtration ℕ mΩ') (N : ℕ → Ω' → EuclideanSpace ℝ (Fin 2)),
      @IsProbabilityMeasure Ω' mΩ' P' ∧
      Martingale N ℱ' P' ∧
      ((∀ ω, M 0 ω = 0) → ∀ p, N 0 p = 0) ∧
      @ProbabilityTheory.IdentDistrib Ω' Ω (Fin (n + 1) → ℝ) mΩ' mΩ _
        (fun p (k : Fin (n + 1)) ↦ ‖N k p‖) (fun ω (k : Fin (n + 1)) ↦ ‖M k ω‖) P' P ∧
      @ProbabilityTheory.IdentDistrib Ω' Ω (Fin n → ℝ) mΩ' mΩ _
        (fun p (k : Fin n) ↦ ‖N (k + 1) p - N k p‖)
        (fun ω (k : Fin n) ↦ ‖M (k + 1) ω - M k ω‖) P' P ∧
      (∀ a : ℕ → ℝ, (∀ k < n, ∀ᵐ ω ∂P, ‖M (k + 1) ω - M k ω‖ ≤ a k) →
        ∀ k < n, ∀ᵐ p ∂P', ‖N (k + 1) p - N k p‖ ≤ a k) ∧
      @ProbabilityTheory.IdentDistrib Ω' Ω ℝ mΩ' mΩ _
        (fun p ↦ ‖N n p‖) (fun ω ↦ ‖M n ω‖) P' P ∧
      (M 0 =ᵐ[P] 0 → N 0 =ᵐ[P'] 0) :=
  MeasureTheory.exists_martingale_finTwo_identDistrib_norm hM n

/-- **Pinelis Rademacher-to-Gaussian comparison (`lem:comparison`)**: for any `n : ℕ`, weights
`a : ℕ → ℝ`, mutually independent Rademacher sequence `ξ : ℕ → Ω → ℝ` for `k < n`, centered
Gaussian variable `Z` with law `gaussianReal 0 v` (`v = ∑ k ∈ Finset.range n, a k ^ 2`), and any
`f : ℝ → ℝ` with `ContDiff ℝ 2 f`, convex second derivative `iteratedDeriv 2 f`, and integrable
`f ∘ Z`, `∫ ω, f (∑ k ∈ Finset.range n, a k * ξ k ω) ∂P ≤ ∫ ω', f (Z ω') ∂P'`. -/
theorem integral_rademacher_le_gaussianReal
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    (n : ℕ) (a : ℕ → ℝ) {ξ : ℕ → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hξ : ∀ k < n, HasLaw (ξ k) TauCeti.Probability.rademacherMeasure P)
    {v : ℝ≥0} (hv : (v : ℝ) = ∑ k ∈ Finset.range n, a k ^ 2)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 v) P')
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ (iteratedDeriv 2 f))
    (hint : Integrable (fun ω' ↦ f (Z ω')) P') :
    ∫ ω, f (∑ k ∈ Finset.range n, a k * ξ k ω) ∂P ≤ ∫ ω', f (Z ω') ∂P' :=
  ProbabilityTheory.integral_range_rademacher_le_gaussianReal_of_convex_secondDeriv
    n a hindep hξ hv hZ hf hconv hint

/-- **Lower-integral Pinelis Rademacher-to-Gaussian comparison (`lem:comparison`)**: for every
nonnegative `f : ℝ → ℝ` with `ContDiff ℝ 2 f` and `ConvexOn ℝ Set.univ (iteratedDeriv 2 f)`,
the `lintegral` comparison holds unconditionally without an integrability hypothesis on `f ∘ Z`. -/
theorem lintegral_rademacher_le_gaussianReal
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    (n : ℕ) (a : ℕ → ℝ) {ξ : ℕ → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hξ : ∀ k < n, HasLaw (ξ k) TauCeti.Probability.rademacherMeasure P)
    {v : ℝ≥0} (hv : (v : ℝ) = ∑ k ∈ Finset.range n, a k ^ 2)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 v) P')
    {f : ℝ → ℝ} (hf_nonneg : ∀ t : ℝ, 0 ≤ f t)
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ (iteratedDeriv 2 f)) :
    ∫⁻ ω, ENNReal.ofReal (f (∑ k ∈ Finset.range n, a k * ξ k ω)) ∂P ≤
      ∫⁻ ω', ENNReal.ofReal (f (Z ω')) ∂P' :=
  ProbabilityTheory.lintegral_range_rademacher_le_gaussianReal_of_convex_secondDeriv
    n a hindep hξ hv hZ hf_nonneg hf hconv

/-- **Gaussian cubic inversion (`lem:inversion_Gaussian`)**: for any real Gaussian variable `Z`
with law `gaussianReal m v` (`m : ℝ`, `v : ℝ≥0`) and any `x : ℝ`,
`sInf ((fun h ↦ (∫ ω, max (Z ω - h) 0 ^ 3 ∂P) / (x - h) ^ 3) '' Set.Iio x)` is at most
`(2 * Real.exp 3 / 9) * P.real {ω | x ≤ Z ω}`. -/
theorem sInf_integral_posPart_sub_cube_div_le_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hZ : HasLaw Z (gaussianReal m v) P) (x : ℝ) :
    sInf ((fun h ↦ (∫ ω, max (Z ω - h) 0 ^ 3 ∂P) / (x - h) ^ 3) '' Set.Iio x) ≤
      (2 * Real.exp 3 / 9) * P.real {ω | x ≤ Z ω} :=
  ProbabilityTheory.sInf_integral_posPart_sub_cube_div_le_gaussianReal hZ x

end TechnicalLemmas

/-! ### Subgaussian tail inequality (`thm:subgaussian_tail`) -/

section SubgaussianTail

private lemma convexOn_rademacherSymmetricCubic (h : ℝ) :
    ConvexOn ℝ Set.univ (rademacherSymmetricCubic h) := by
  have hf : ContDiff ℝ 2 (rademacherSymmetricCubic h) := contDiff_rademacherSymmetricCubic h
  have hf' : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) (rademacherSymmetricCubic h) := hf
  rw [Nat.cast_add, Nat.cast_one] at hf'
  have hdiff1 : Differentiable ℝ (rademacherSymmetricCubic h) := hf.differentiable (by norm_num)
  have hdiff2 : Differentiable ℝ (deriv (rademacherSymmetricCubic h)) :=
    (contDiff_succ_iff_deriv.mp hf').2.2.differentiable one_ne_zero
  refine convexOn_univ_of_deriv2_nonneg hdiff1 hdiff2 fun t ↦ ?_
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
    show deriv (deriv (rademacherSymmetricCubic h)) t =
      iteratedDeriv 2 (rademacherSymmetricCubic h) t by simp [iteratedDeriv_succ'],
    iteratedDeriv_two_rademacherSymmetricCubic h t]
  positivity

private lemma integrable_rademacherSymmetricCubic_norm_martingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hM : Martingale M ℱ P) (hM0 : M 0 =ᵐ[P] 0) (n : ℕ) (a : ℕ → ℝ)
    (hX_bdd : ∀ k < n, ∀ᵐ ω ∂P, ‖M (k + 1) ω - M k ω‖ ≤ a k) (h : ℝ) :
    Integrable (fun ω ↦ rademacherSymmetricCubic h ‖M n ω‖) P := by
  let R : ℝ := max (∑ k ∈ Finset.range n, a k) 0
  have hcont : Continuous (rademacherSymmetricCubic h) :=
    (contDiff_rademacherSymmetricCubic h).continuous
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).bddAbove_image hcont.norm.continuousOn
  have hMn_sm : StronglyMeasurable (M n) := (hM.stronglyMeasurable n).mono (ℱ.le n)
  refine Integrable.of_bound
    ((hcont.comp continuous_norm).comp_stronglyMeasurable hMn_sm).aestronglyMeasurable C ?_
  filter_upwards [norm_martingale_le_sum_ae M hM0 n a hX_bdd] with ω hω
  exact hC ⟨‖M n ω‖, ⟨norm_nonneg _, hω.trans (le_max_left _ _)⟩, rfl⟩

private lemma integrable_rademacherSymmetricCubic_gaussianReal
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {Z : Ω' → ℝ} {v : ℝ≥0}
    (hZ : HasLaw Z (gaussianReal 0 v) P') (h : ℝ) :
    Integrable (fun ω' ↦ rademacherSymmetricCubic h (Z ω')) P' := by
  have hnegZ : HasLaw (-Z) (gaussianReal 0 v) P' := by
    simpa only [neg_zero] using gaussianReal_neg hZ
  have h1 : Integrable (fun ω' ↦ max (Z ω' - h) 0 ^ 3) P' :=
    integrable_posPart_sub_pow_three_of_hasLaw_gaussianReal hZ h
  have h2 : Integrable (fun ω' ↦ max (-Z ω' - h) 0 ^ 3) P' :=
    integrable_posPart_sub_pow_three_of_hasLaw_gaussianReal hnegZ h
  have hsum : Integrable (fun ω' ↦ max (Z ω' - h) 0 ^ 3 + max (-Z ω' - h) 0 ^ 3) P' :=
    h1.fun_add h2
  simpa only [rademacherSymmetricCubic_apply] using hsum

/-- **Subgaussian tail comparison (`thm:subgaussian_tail`)**: for any discrete-time martingale `M`
taking values in a real Hilbert space `E` with `M 0 =ᵐ[P] 0` and almost-sure increment norm bounds
`‖M (k + 1) - M k‖ ≤ a k` for `k < n`, any centered Gaussian random variable `Z` with law
`gaussianReal 0 v` where `(v : ℝ) = ∑ k ∈ Finset.range n, a k ^ 2`, and every `x ≥ 0`,
`P.real {ω | x ≤ ‖M n ω‖} ≤ (2 * Real.exp 3 / 9) * P'.real {ω' | x ≤ |Z ω'|}`. -/
theorem measureReal_norm_ge_le_subgaussian_tail
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E} (hM : Martingale M ℱ P) (hM0 : M 0 =ᵐ[P] 0)
    (n : ℕ) (a : ℕ → ℝ) (hX_bdd : ∀ k < n, ∀ᵐ ω ∂P, ‖M (k + 1) ω - M k ω‖ ≤ a k)
    {v : ℝ≥0} (hv : (v : ℝ) = ∑ k ∈ Finset.range n, a k ^ 2)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 v) P') {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | x ≤ ‖M n ω‖} ≤ (2 * Real.exp 3 / 9) * P'.real {ω' | x ≤ |Z ω'|} := by
  obtain ⟨Ω₁, mΩ₁, P₁, ℱ₁, N, hP₁, hN, _, _, _, hN_bdd, hN_dist, hN0_imp⟩ :=
    exists_planar_martingale_identDistrib_norm hM n
  have hN0 : N 0 =ᵐ[P₁] 0 := hN0_imp hM0
  have hN_bdd' : ∀ k < n, ∀ᵐ p ∂P₁, ‖N (k + 1) p - N k p‖ ≤ a k := hN_bdd a hX_bdd
  have htail_eq : P.real {ω | x ≤ ‖M n ω‖} = P₁.real {p | x ≤ ‖N n p‖} := by
    have hm : P₁ ((fun p ↦ ‖N n p‖) ⁻¹' Set.Ici x) = P ((fun ω ↦ ‖M n ω‖) ⁻¹' Set.Ici x) :=
      hN_dist.measure_mem_eq measurableSet_Ici
    change P₁ {p | x ≤ ‖N n p‖} = P {ω | x ≤ ‖M n ω‖} at hm
    rw [measureReal_def, measureReal_def, hm]
  obtain ⟨h, hh, hinv⟩ := exists_lt_integral_even_cubic_div_le_gaussianReal hZ hx
  have hxh_pos : 0 < (x - h) ^ 3 := pow_pos (sub_pos.mpr hh) 3
  let f : ℝ → ℝ := rademacherSymmetricCubic h
  have hf_even : Function.Even f := even_rademacherSymmetricCubic h
  have hf_cd : ContDiff ℝ 2 f := contDiff_rademacherSymmetricCubic h
  have hf_conv : ConvexOn ℝ Set.univ f := convexOn_rademacherSymmetricCubic h
  have hf_conv2 : ConvexOn ℝ Set.univ (iteratedDeriv 2 f) :=
    convexOn_iteratedDeriv_two_rademacherSymmetricCubic h
  have hN_int : Integrable (fun p ↦ f ‖N n p‖) P₁ :=
    integrable_rademacherSymmetricCubic_norm_martingale hN hN0 n a hN_bdd' h
  have hS_meas : MeasurableSet {p : Ω₁ | x ≤ ‖N n p‖} :=
    measurableSet_le measurable_const ((hN.stronglyMeasurable n).mono (ℱ₁.le n)).norm.measurable
  have hmarkov : P₁.real {p | x ≤ ‖N n p‖} ≤ (∫ p, f ‖N n p‖ ∂P₁) / (x - h) ^ 3 := by
    have hmul : (x - h) ^ 3 * P₁.real {p | x ≤ ‖N n p‖} ≤ ∫ p, f ‖N n p‖ ∂P₁ := by
      have h1 : (x - h) ^ 3 * P₁.real {p | x ≤ ‖N n p‖} =
          ∫ _ in {p : Ω₁ | x ≤ ‖N n p‖}, (x - h) ^ 3 ∂P₁ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      have h2 : ∫ _ in {p : Ω₁ | x ≤ ‖N n p‖}, (x - h) ^ 3 ∂P₁ ≤
          ∫ p in {p : Ω₁ | x ≤ ‖N n p‖}, f ‖N n p‖ ∂P₁ := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P₁ _))
          hN_int.integrableOn hS_meas fun p hp ↦ ?_
        have hle : x - h ≤ ‖N n p‖ - h := sub_le_sub_right hp h
        have hpow : (x - h) ^ 3 ≤ max (‖N n p‖ - h) 0 ^ 3 := by
          rw [max_eq_left ((sub_pos.mpr hh).le.trans hle)]
          exact pow_le_pow_left₀ (sub_nonneg.mpr hh.le) hle 3
        rw [show f ‖N n p‖ = max (‖N n p‖ - h) 0 ^ 3 + max (-‖N n p‖ - h) 0 ^ 3 from
          rademacherSymmetricCubic_apply h ‖N n p‖]
        exact hpow.trans (le_add_of_nonneg_right (pow_nonneg (le_max_right _ _) 3))
      have h3 : ∫ p in {p : Ω₁ | x ≤ ‖N n p‖}, f ‖N n p‖ ∂P₁ ≤ ∫ p, f ‖N n p‖ ∂P₁ :=
        setIntegral_le_integral hN_int (ae_of_all _ fun p ↦ rademacherSymmetricCubic_nonneg h _)
      linarith
    exact (le_div_iff₀' hxh_pos).mpr hmul
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  let ξ : ℕ → (ℕ → ℝ) → ℝ := fun k ω₀ ↦ ω₀ k
  have hξ_indep : iIndepFun ξ P₀ :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hξ_law : ∀ k, HasLaw (ξ k) TauCeti.Probability.rademacherMeasure P₀ := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  have hmom : ∫ p, f ‖N n p‖ ∂P₁ ≤ ∫ ω₀, f (∑ k ∈ Finset.range n, a k * ξ k ω₀) ∂P₀ :=
    integral_norm_martingale_le_rademacher hN hN0 n a hN_bdd' hf_even hf_cd hf_conv hf_conv2
      hξ_indep (fun k _ ↦ hξ_law k)
  have hZ_int : Integrable (fun ω' ↦ f (Z ω')) P' :=
    integrable_rademacherSymmetricCubic_gaussianReal hZ h
  have hcomp : ∫ ω₀, f (∑ k ∈ Finset.range n, a k * ξ k ω₀) ∂P₀ ≤ ∫ ω', f (Z ω') ∂P' :=
    integral_rademacher_le_gaussianReal n a hξ_indep (fun k _ ↦ hξ_law k) hv hZ hf_cd hf_conv2
      hZ_int
  have hdiv_le : (∫ p, f ‖N n p‖ ∂P₁) / (x - h) ^ 3 ≤
      (∫ ω', f (Z ω') ∂P') / (x - h) ^ 3 :=
    div_le_div_of_nonneg_right (hmom.trans hcomp) hxh_pos.le
  have hinv' : (∫ ω', f (Z ω') ∂P') / (x - h) ^ 3 ≤
      (2 * Real.exp 3 / 9) * P'.real {ω' | x ≤ |Z ω'|} := by
    simpa only [f, rademacherSymmetricCubic_apply] using hinv
  rw [htail_eq]
  exact hmarkov.trans (hdiv_le.trans hinv')

end SubgaussianTail

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` -/

section Witness

private noncomputable def fin3WitnessCoin : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private instance instIsProbabilityMeasureFin3WitnessCoin :
    IsProbabilityMeasure fin3WitnessCoin := by
  rw [fin3WitnessCoin]
  infer_instance

private noncomputable def fin3WitnessUnif : Measure (Fin 3) :=
  (1 / 3 : ℝ≥0∞) • Measure.count

private instance instIsProbabilityMeasureFin3WitnessUnif :
    IsProbabilityMeasure fin3WitnessUnif := by
  refine ⟨?_⟩
  rw [fin3WitnessUnif]
  simp only [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]
  norm_num [one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private noncomputable def fin3WitnessBaseMeasure : Measure (Bool × Fin 3) :=
  fin3WitnessCoin.prod fin3WitnessUnif

private instance instIsProbabilityMeasureFin3Witness :
    IsProbabilityMeasure fin3WitnessBaseMeasure := by
  rw [fin3WitnessBaseMeasure]
  infer_instance

private def fin3WitnessFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (Bool × Fin 3)) where
  seq k :=
    if k = 0 then ⊥
    else if k = 1 then MeasurableSpace.comap Prod.fst inferInstance
    else inferInstance
  mono' := by
    intro i j hij; dsimp only; split_ifs with hi0 hi1 hj0 hj1
    all_goals first
      | exact le_rfl
      | exact bot_le
      | exact (measurable_fst : Measurable (Prod.fst : Bool × Fin 3 → Bool)).comap_le
      | omega
  le' k := by
    split_ifs
    · exact bot_le
    · exact (measurable_fst : Measurable (Prod.fst : Bool × Fin 3 → Bool)).comap_le
    · exact le_rfl

private noncomputable def fin3WitnessVec (j : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  match j with
  | 0 => !₂[0, 1, 0]
  | 1 => !₂[0, -1, 2]
  | 2 => !₂[0, 0, -2]

private noncomputable def fin3WitnessMartingale :
    ℕ → (Bool × Fin 3) → EuclideanSpace ℝ (Fin 3)
  | 0 => fun _ ↦ 0
  | 1 => fun p ↦ if p.1 then !₂[1, 0, 0] else !₂[-1, 0, 0]
  | _ + 2 => fun p ↦ (if p.1 then !₂[1, 0, 0] else !₂[-1, 0, 0]) + fin3WitnessVec p.2

private lemma fin3WitnessVec_sum_zero :
    fin3WitnessVec 0 + fin3WitnessVec 1 + fin3WitnessVec 2 = 0 := by
  ext i; fin_cases i <;> simp [fin3WitnessVec]

private lemma fin3WitnessMartingale_martingale :
    Martingale fin3WitnessMartingale fin3WitnessFiltration fin3WitnessBaseMeasure := by
  classical
  have hadp : StronglyAdapted fin3WitnessFiltration fin3WitnessMartingale := fun k ↦ by
    rcases k with _ | _ | k
    · change StronglyMeasurable[⊥] (fun _ : Bool × Fin 3 ↦ (0 : EuclideanSpace ℝ (Fin 3)))
      exact stronglyMeasurable_zero
    · change StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance]
        (fun p : Bool × Fin 3 ↦ if p.1 then !₂[1, 0, 0] else !₂[-1, 0, 0])
      exact StronglyMeasurable.ite
        ((measurable_iff_comap_le.mpr le_rfl) (measurableSet_singleton true))
        stronglyMeasurable_const stronglyMeasurable_const
    · change StronglyMeasurable[inferInstance] (fin3WitnessMartingale (k + 2))
      exact StronglyMeasurable.of_discrete
  have hint : ∀ k, Integrable (fin3WitnessMartingale k) fin3WitnessBaseMeasure := fun k ↦ by
    refine Integrable.of_bound ((hadp k).mono (fin3WitnessFiltration.le k)).aestronglyMeasurable 4
      (.of_forall fun p ↦ ?_)
    rcases k with _ | _ | k
    · simp [fin3WitnessMartingale]
    · rcases p with ⟨_ | _, _⟩ <;>
        simp [fin3WitnessMartingale, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    · have h1 : ‖if p.1 then (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) else !₂[-1, 0, 0]‖ ≤ 1 := by
        cases p.1 <;> simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      have h2 : ‖fin3WitnessVec p.2‖ ≤ 3 := by
        rcases p with ⟨_, j⟩; fin_cases j
        · simp [fin3WitnessVec, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        · simp only [fin3WitnessVec, EuclideanSpace.norm_eq, Fin.sum_univ_three]
          exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        · simp [fin3WitnessVec, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num
      exact (norm_add_le _ _).trans (by linarith)
  have hstep : ∀ k, ∀ B, MeasurableSet[fin3WitnessFiltration k] B →
      ∫ p in B, fin3WitnessMartingale k p ∂fin3WitnessBaseMeasure =
        ∫ p in B, fin3WitnessMartingale (k + 1) p ∂fin3WitnessBaseMeasure := by
    intro k B hB
    rcases k with _ | _ | k
    · change MeasurableSet[⊥] B at hB
      rcases MeasurableSpace.measurableSet_bot_iff.mp hB with rfl | rfl
      · simp
      · simp only [Measure.restrict_univ, fin3WitnessMartingale, integral_zero]
        symm
        have h1 : Integrable (fun p : Bool × Fin 3 ↦
            if p.1 then (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) else !₂[-1, 0, 0])
            (fin3WitnessCoin.prod fin3WitnessUnif) := by
          simpa only [fin3WitnessBaseMeasure, fin3WitnessMartingale] using hint 1
        rw [fin3WitnessBaseMeasure]
        change ∫ p : Bool × Fin 3,
          (if p.1 then (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) else !₂[-1, 0, 0])
          ∂(fin3WitnessCoin.prod fin3WitnessUnif) = 0
        rw [integral_prod _ h1]
        simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
          fin3WitnessCoin, ProbabilityTheory.integral_bernoulliMeasure]
        ext i; fin_cases i <;> simp; norm_num
    · change MeasurableSet[MeasurableSpace.comap Prod.fst inferInstance] B at hB
      rcases hB with ⟨S, hS, rfl⟩
      refine Eq.symm (sub_eq_zero.mp ?_)
      rw [← integral_sub (hint 2).integrableOn (hint 1).integrableOn]
      have hdiff : (fun p : Bool × Fin 3 ↦
          fin3WitnessMartingale 2 p - fin3WitnessMartingale 1 p) = fun p ↦ fin3WitnessVec p.2 := by
        ext p i; simp [fin3WitnessMartingale]
      rw [hdiff, ← integral_indicator (measurable_fst hS)]
      rw [show ((Prod.fst ⁻¹' S).indicator fun p : Bool × Fin 3 ↦ fin3WitnessVec p.2) =
          fun p ↦ (if p.1 ∈ S then (1 : ℝ) else 0) • fin3WitnessVec p.2 from by
        ext p i; by_cases hp : p.1 ∈ S <;> simp [hp]]
      dsimp only
      rw [fin3WitnessBaseMeasure,
        integral_prod_smul (fun b : Bool ↦ if b ∈ S then (1 : ℝ) else 0) fin3WitnessVec]
      have hsum : ∫ j : Fin 3, fin3WitnessVec j ∂fin3WitnessUnif = 0 := by
        rw [fin3WitnessUnif, integral_smul_measure, integral_fintype]
        · simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
            Fin.sum_univ_three]
          rw [fin3WitnessVec_sum_zero, smul_zero]
        · exact Integrable.of_finite
      rw [hsum, smul_zero]
    · rfl
  refine ⟨hadp, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (fin3WitnessFiltration.le s) (hint t)
    (fun A _ _ ↦ (hint s).integrableOn) ?_ (hadp s).aestronglyMeasurable).symm
  intro A hA _
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ m hm ih => exact ih.trans (hstep m A (fin3WitnessFiltration.mono hm A hA))

/-- **Non-vacuity witness on `EuclideanSpace ℝ (Fin 3)`**: there exists a concrete 2-step
3-dimensional martingale `M` whose second increments span the 2-dimensional orthogonal complement
of `M 1`, satisfying all hypotheses of `measureReal_norm_ge_le_subgaussian_tail` at `x = 2` with
nontrivial tail probabilities `0 < P.real {ω | 2 ≤ ‖M 2 ω‖} < 1` and
`0 < P'.real {ω' | 2 ≤ |Z ω'|} < 1`. -/
theorem exists_nontrivial_subgaussian_tail_witness_finThree :
    ∃ (Ω Ω' : Type) (mΩ : MeasurableSpace Ω) (mΩ' : MeasurableSpace Ω')
      (P : @Measure Ω mΩ) (P' : @Measure Ω' mΩ')
      (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → EuclideanSpace ℝ (Fin 3))
      (a : ℕ → ℝ) (v : ℝ≥0) (Z : Ω' → ℝ),
      @IsProbabilityMeasure Ω mΩ P ∧
      Martingale M ℱ P ∧
      M 0 =ᵐ[P] 0 ∧
      (∀ k < 2, ∀ᵐ ω ∂P, ‖M (k + 1) ω - M k ω‖ ≤ a k) ∧
      (v : ℝ) = ∑ k ∈ Finset.range 2, a k ^ 2 ∧
      @HasLaw Ω' ℝ mΩ' _ Z (gaussianReal 0 v) P' ∧
      (∃ ω₀ ω₁ ω₂ : Ω,
        M 2 ω₀ - M 1 ω₀ ≠ M 2 ω₁ - M 1 ω₁ ∧
        M 2 ω₁ - M 1 ω₁ ≠ M 2 ω₂ - M 1 ω₂ ∧
        M 2 ω₀ - M 1 ω₀ ≠ M 2 ω₂ - M 1 ω₂ ∧
        LinearIndependent ℝ ![M 2 ω₀ - M 1 ω₀, M 2 ω₂ - M 1 ω₂]) ∧
      0 < P.real {ω | 2 ≤ ‖M 2 ω‖} ∧
      P.real {ω | 2 ≤ ‖M 2 ω‖} < 1 ∧
      0 < P'.real {ω' | 2 ≤ |Z ω'|} ∧
      P'.real {ω' | 2 ≤ |Z ω'|} < 1 ∧
      P.real {ω | 2 ≤ ‖M 2 ω‖} ≤ (2 * Real.exp 3 / 9) * P'.real {ω' | 2 ≤ |Z ω'|} := by
  let a : ℕ → ℝ := fun k ↦ if k = 0 then 1 else Real.sqrt 5
  have hM0 : fin3WitnessMartingale 0 =ᵐ[fin3WitnessBaseMeasure] 0 := ae_of_all _ fun _ ↦ rfl
  have hX_bdd : ∀ k < 2, ∀ᵐ ω ∂fin3WitnessBaseMeasure,
      ‖fin3WitnessMartingale (k + 1) ω - fin3WitnessMartingale k ω‖ ≤ a k := by
    intro k hk
    refine ae_of_all _ fun ⟨b, j⟩ ↦ ?_
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · simp only [a, ↓reduceIte, fin3WitnessMartingale, sub_zero]
      cases b <;> simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    · simp only [a, one_ne_zero, ↓reduceIte]
      rw [show fin3WitnessMartingale 2 (b, j) - fin3WitnessMartingale 1 (b, j) =
          fin3WitnessVec j by simp [fin3WitnessMartingale]]
      fin_cases j
      · simp only [fin3WitnessVec, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        norm_num
      · simp only [fin3WitnessVec, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        norm_num
      · simp only [fin3WitnessVec, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        norm_num
  have hv : ((6 : ℝ≥0) : ℝ) = ∑ k ∈ Finset.range 2, a k ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [a, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have hZ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 6) (gaussianReal 0 6) := HasLaw.id
  have hM_set : {p : Bool × Fin 3 | 2 ≤ ‖fin3WitnessMartingale 2 p‖} =
      Set.univ ×ˢ ({1, 2} : Set (Fin 3)) := by
    ext ⟨b, j⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, Set.mem_insert_iff,
      Set.mem_singleton_iff, true_and]
    fin_cases j
    · have hlt : ‖fin3WitnessMartingale 2 (b, 0)‖ < 2 := by
        have hsq : ‖fin3WitnessMartingale 2 (b, 0)‖ ^ 2 = 2 := by
          cases b <;> simp [fin3WitnessMartingale, fin3WitnessVec, EuclideanSpace.real_norm_sq_eq,
            Fin.sum_univ_three] <;> norm_num
        nlinarith [norm_nonneg (fin3WitnessMartingale 2 (b, 0))]
      simp [hlt.not_ge]
    · have hge : 2 ≤ ‖fin3WitnessMartingale 2 (b, 1)‖ := by
        have hsq : ‖fin3WitnessMartingale 2 (b, 1)‖ ^ 2 = 6 := by
          cases b <;> simp [fin3WitnessMartingale, fin3WitnessVec, EuclideanSpace.real_norm_sq_eq,
            Fin.sum_univ_three] <;> norm_num
        nlinarith [norm_nonneg (fin3WitnessMartingale 2 (b, 1))]
      simp [hge]
    · have hge : 2 ≤ ‖fin3WitnessMartingale 2 (b, 2)‖ := by
        have hsq : ‖fin3WitnessMartingale 2 (b, 2)‖ ^ 2 = 5 := by
          cases b <;> simp [fin3WitnessMartingale, fin3WitnessVec, EuclideanSpace.real_norm_sq_eq,
            Fin.sum_univ_three] <;> norm_num
        nlinarith [norm_nonneg (fin3WitnessMartingale 2 (b, 2))]
      simp [hge]
  have hM_prob : fin3WitnessBaseMeasure.real {p | 2 ≤ ‖fin3WitnessMartingale 2 p‖} = 2 / 3 := by
    have hcompl : ({1, 2} : Set (Fin 3)) = ({0} : Set (Fin 3))ᶜ := by
      ext j; fin_cases j <;> decide
    have h0 : fin3WitnessUnif.real ({0} : Set (Fin 3)) = 1 / 3 := by
      rw [measureReal_def, fin3WitnessUnif, smul_apply, smul_eq_mul, Measure.count_singleton,
        mul_one]
      simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    rw [hM_set, measureReal_def, fin3WitnessBaseMeasure, Measure.prod_prod, measure_univ, one_mul,
      ← measureReal_def, hcompl, measureReal_compl (measurableSet_singleton (0 : Fin 3)),
      probReal_univ, h0]
    norm_num
  have hZ_prob : (gaussianReal 0 6).real {y : ℝ | 2 ≤ |y|} = 2 * gaussianQ (2 / Real.sqrt 6) := by
    let s : ℝ := Real.sqrt 6
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
    let Z₀ : ℝ → ℝ := fun y ↦ id y / s
    have hZ₀ : HasLaw Z₀ (gaussianReal 0 1) (gaussianReal 0 6) := by
      have hdiv := gaussianReal_div_const (HasLaw.id (μ := gaussianReal 0 6)) s
      have hvar : (6 : ℝ≥0) / NNReal.mk (s ^ 2) (sq_nonneg s) = 1 := by
        apply NNReal.eq
        simp [s, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      simpa only [zero_div, hvar] using hdiv
    have hneg : HasLaw (fun y : ℝ ↦ -y) (gaussianReal 0 6) (gaussianReal 0 6) :=
      ⟨measurable_neg.aemeasurable, by simpa using gaussianReal_map_neg (μ := 0) (v := 6)⟩
    have hunion : {y : ℝ | 2 ≤ |y|} = Set.Ici 2 ∪ Set.Iic (-2) := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ici, Set.mem_Iic, le_abs']
      exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) Or.inl,
        fun h ↦ h.elim Or.inr (fun h1 ↦ Or.inl (by linarith))⟩
    have hdisj : Disjoint (Set.Ici (2 : ℝ)) (Set.Iic (-2)) := by
      rw [Set.disjoint_iff]
      intro y ⟨hy1, hy2⟩
      rw [Set.mem_Ici] at hy1
      rw [Set.mem_Iic] at hy2
      linarith
    have hneg_eq :
        (gaussianReal 0 6).real (Set.Iic (-2)) = (gaussianReal 0 6).real (Set.Ici 2) := by
      change (gaussianReal 0 6).real {y : ℝ | y ≤ -2} = (gaussianReal 0 6).real {y : ℝ | 2 ≤ y}
      rw [← hneg.measureReal_eq (p := fun y : ℝ ↦ y ≤ -2) measurableSet_Iic,
        ← (HasLaw.id (μ := gaussianReal 0 6)).measureReal_eq (p := fun y : ℝ ↦ 2 ≤ y)
          measurableSet_Ici]
      congr 1
      ext y
      simp only [Set.mem_ofPred_eq, id_eq]
      exact neg_le_neg_iff
    have hIci_eq : (gaussianReal 0 6).real (Set.Ici 2) = gaussianQ (2 / s) := by
      have hset : {y : ℝ | 2 ≤ y} = {y : ℝ | 2 / s ≤ Z₀ y} := by
        ext y
        simp only [Set.mem_ofPred_eq, Z₀, id_eq]
        exact (div_le_div_iff_of_pos_right hs_pos).symm
      change (gaussianReal 0 6).real {y : ℝ | 2 ≤ y} = gaussianQ (2 / s)
      rw [hset, hZ₀.measureReal_eq (p := fun y : ℝ ↦ 2 / s ≤ y) measurableSet_Ici]
      have hnull : NullSingletonClass (gaussianReal 0 1) :=
        nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
      change (gaussianReal 0 1).real (Set.Ici (2 / s)) = gaussianQ (2 / s)
      have hsing : (gaussianReal 0 1) {2 / s} = 0 := hnull.measure_singleton (2 / s)
      have hle1 : (gaussianReal 0 1) (Set.Ioi (2 / s)) ≤ (gaussianReal 0 1) (Set.Ici (2 / s)) :=
        measure_mono Set.Ioi_subset_Ici_self
      have hle2 : (gaussianReal 0 1) (Set.Ici (2 / s)) ≤ (gaussianReal 0 1) (Set.Ioi (2 / s)) := by
        calc (gaussianReal 0 1) (Set.Ici (2 / s))
            ≤ (gaussianReal 0 1) (Set.Ioi (2 / s) ∪ {2 / s}) :=
              measure_mono fun y (hy : 2 / s ≤ y) ↦ by
                rcases lt_or_eq_of_le hy with h | rfl <;> simp [*]
          _ ≤ (gaussianReal 0 1) (Set.Ioi (2 / s)) + (gaussianReal 0 1) {2 / s} :=
              measure_union_le _ _
          _ = (gaussianReal 0 1) (Set.Ioi (2 / s)) := by rw [hsing, add_zero]
      rw [measureReal_def, le_antisymm hle2 hle1, ← measureReal_def, gaussianQ_eq_measureReal_Ioi]
    rw [hunion, measureReal_union hdisj measurableSet_Iic, hneg_eq, hIci_eq, two_mul]
  refine ⟨Bool × Fin 3, ℝ, inferInstance, inferInstance, fin3WitnessBaseMeasure,
    gaussianReal 0 6, fin3WitnessFiltration, fin3WitnessMartingale, a, 6, id,
    inferInstance, fin3WitnessMartingale_martingale, hM0, hX_bdd, hv, hZ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(true, 0), (true, 1), (true, 2), ?_, ?_, ?_, ?_⟩
    · intro h; have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) h
      simp [fin3WitnessMartingale, fin3WitnessVec] at h1; norm_num at h1
    · intro h; have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) h
      simp [fin3WitnessMartingale, fin3WitnessVec] at h1
    · intro h; have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) h
      simp [fin3WitnessMartingale, fin3WitnessVec] at h1
    · rw [Fintype.linearIndependent_iff]
      intro c hc i
      rw [Fin.sum_univ_two, show fin3WitnessMartingale 2 (true, 0) -
          fin3WitnessMartingale 1 (true, 0) = fin3WitnessVec 0 from by simp [fin3WitnessMartingale],
        show fin3WitnessMartingale 2 (true, 2) - fin3WitnessMartingale 1 (true, 2) =
          fin3WitnessVec 2 from by simp [fin3WitnessMartingale]] at hc
      have hc1 : c 0 = 0 := by
        have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hc
        simpa [fin3WitnessVec] using h
      have hc2 : c 1 = 0 := by
        have h := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) hc
        have h' : -2 * c 1 = 0 := by simpa [fin3WitnessVec] using h
        linarith
      fin_cases i <;> [exact hc1; exact hc2]
  · rw [hM_prob]; norm_num
  · rw [hM_prob]; norm_num
  · change 0 < (gaussianReal 0 6).real {y : ℝ | 2 ≤ |y|}
    rw [hZ_prob]
    exact mul_pos (by norm_num) (gaussianQ_pos _)
  · change (gaussianReal 0 6).real {y : ℝ | 2 ≤ |y|} < 1
    rw [hZ_prob]
    have hlt : gaussianQ (2 / Real.sqrt 6) < gaussianQ 0 :=
      strictAnti_gaussianQ (div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))
    rw [gaussianQ_zero] at hlt
    linarith
  · exact measureReal_norm_ge_le_subgaussian_tail fin3WitnessMartingale_martingale hM0 2 a hX_bdd
      hv hZ (by norm_num)

end Witness

end VectorMartingale

end Papers.arxiv_2610_31449

end
