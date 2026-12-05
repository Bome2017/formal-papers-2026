module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Wästlund, "Moment generating
   functions in combinatorial optimization: Bipartite matching", arXiv:2602.07563 (v1),
   https://arxiv.org/abs/2602.07563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2602_07563.Marcinkiewicz

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Janson's Higher-Cumulant CLT and the Comparison Variable $S_n$

This module formalizes in Lean with standard Lean axioms Janson's (1988) higher-cumulant central
limit theorem (building on Marcinkiewicz's theorem from `Papers.arxiv_2602_07563.Marcinkiewicz`)
together with the exponential comparison variable $S_n$ from Johan Wästlund, *Moment generating
functions in combinatorial optimization: Bipartite matching* (`arXiv:2602.07563v1`).

## Main declarations

* `Papers.arxiv_2602_07563.janson_higher_cumulant_clt`: Janson's (1988) higher-cumulant
  central limit theorem.
* `Papers.arxiv_2602_07563.expSumRV`, `Papers.arxiv_2602_07563.expSumMeasure`,
  `Papers.arxiv_2602_07563.isProbabilityMeasure_expSumMeasure`,
  `Papers.arxiv_2602_07563.zero_mem_interior_integrableExpSet_expSumRV`,
  `Papers.arxiv_2602_07563.mgf_expSumRV`, `Papers.arxiv_2602_07563.cumulant_expSumRV`:
  the comparison variable $S_n$ (sum of $n$ independent mean-$1/n$ exponential random variables),
  its moment generating function $(1 - t / n)^{-n}$, and its cumulants $(p - 1)! / n^{p - 1}$.

## Source correspondence

* Section 1.4 (`Moments1.tex`, lines 5417–5420): `expSumRV`, `expSumMeasure`, `mgf_expSumRV`,
  `cumulant_expSumRV`.
* Section 4.2 (`Moments1.tex`, lines 6191–6224): `janson_higher_cumulant_clt` (`\cite{Janson88}`).
-/

public section

open scoped Polynomial Topology NNReal ENNReal
open Filter MeasureTheory ProbabilityTheory Complex

namespace Papers.arxiv_2602_07563

/-! ### 1. Janson's (1988) Higher-Cumulant Central Limit Theorem -/

private theorem tendsto_finset_sum_clt {ι α β : Type*} [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {a : ι → β}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private def momentsFromCumulants (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * momentsFromCumulants c (k - j) * c (j + 1)

private theorem moment_eq_momentsFromCumulants {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hZ : (0 : ℝ) ∈ interior (integrableExpSet Z μ)) :
    ∀ k : ℕ, moment Z k μ = momentsFromCumulants (fun p ↦ cumulant Z p μ) k
  | 0 => by simp [momentsFromCumulants, moment]
  | k + 1 => by
    rw [moment_succ_eq_sum_moment_mul_cumulant hZ k, momentsFromCumulants]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [moment_eq_momentsFromCumulants hZ (k - j)]

private theorem poly_iteratedDeriv_eval_zero (P : ℝ[X]) :
    ∀ n : ℕ, iteratedDeriv n (fun t : ℝ ↦ P.eval t) 0 = (n.factorial : ℝ) * P.coeff n
  | 0 => by simp [Polynomial.coeff_zero_eq_eval_zero]
  | n + 1 => by
    have hd : deriv (fun t : ℝ ↦ P.eval t) = fun t : ℝ ↦ P.derivative.eval t :=
      funext fun t ↦ (P.hasDerivAt t).deriv
    rw [iteratedDeriv_succ', hd, poly_iteratedDeriv_eval_zero P.derivative n,
      Polynomial.coeff_derivative, Nat.factorial_succ]
    push_cast
    ring

private theorem momentsFromCumulants_eq_iteratedDeriv_exp (P : ℝ[X]) (hP0 : P.eval 0 = 0)
    (c : ℕ → ℝ) (hc : ∀ p, 1 ≤ p → c p = (p.factorial : ℝ) * P.coeff p) :
    ∀ k : ℕ, momentsFromCumulants c k = iteratedDeriv k (fun t : ℝ ↦ Real.exp (P.eval t)) 0
  | 0 => by simp [momentsFromCumulants, hP0]
  | k + 1 => by
    have hP_cd : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun t : ℝ ↦ P.eval t) := by
      have h : (fun t : ℝ ↦ P.eval t) = fun t : ℝ ↦ P.aeval t := funext fun t ↦ by simp
      rw [h]
      exact P.contDiff_aeval (⊤ : WithTop ℕ∞)
    have hPd_cd : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun t : ℝ ↦ P.derivative.eval t) := by
      have h : (fun t : ℝ ↦ P.derivative.eval t) = fun t : ℝ ↦ P.derivative.aeval t :=
        funext fun t ↦ by simp
      rw [h]
      exact P.derivative.contDiff_aeval (⊤ : WithTop ℕ∞)
    have hf_cd : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun t : ℝ ↦ Real.exp (P.eval t)) :=
      Real.contDiff_exp.comp hP_cd
    have hderiv_f : deriv (fun t : ℝ ↦ Real.exp (P.eval t)) =
        (fun t : ℝ ↦ Real.exp (P.eval t)) * (fun t : ℝ ↦ P.derivative.eval t) := by
      ext t
      exact (P.hasDerivAt t).exp.deriv
    have hderiv_P : (fun t : ℝ ↦ P.derivative.eval t) = deriv (fun t : ℝ ↦ P.eval t) := by
      ext t; exact (P.hasDerivAt t).deriv.symm
    rw [iteratedDeriv_succ', hderiv_f,
      iteratedDeriv_mul (hf_cd.contDiffAt.of_le le_top) (hPd_cd.contDiffAt.of_le le_top)]
    rw [← Finset.sum_range_reflect]
    rw [momentsFromCumulants]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : k + 1 - 1 - j = k - j := by omega
    have hsub2 : k - (k - j) = j := Nat.sub_sub_self hjle
    rw [hsub, hsub2, Nat.choose_symm hjle,
      ← momentsFromCumulants_eq_iteratedDeriv_exp P hP0 c hc (k - j)]
    have hderiv_poly : iteratedDeriv j (fun t : ℝ ↦ P.derivative.eval t) 0 = c (j + 1) := by
      rw [hderiv_P, ← iteratedDeriv_succ', poly_iteratedDeriv_eval_zero, ← hc (j + 1) (by omega)]
    rw [hderiv_poly]

private theorem tendsto_momentsFromCumulants {c : ℕ → ℕ → ℝ} {c₀ : ℕ → ℝ}
    (hc : ∀ p, 1 ≤ p → Tendsto (fun n ↦ c n p) atTop (𝓝 (c₀ p))) :
    ∀ k : ℕ, Tendsto (fun n ↦ momentsFromCumulants (c n) k) atTop
      (𝓝 (momentsFromCumulants c₀ k))
  | 0 => by simp [momentsFromCumulants]
  | k + 1 => by
    simp only [momentsFromCumulants]
    refine tendsto_finset_sum_clt _ fun j _ ↦ ?_
    exact ((tendsto_momentsFromCumulants hc (k - j)).const_mul _).mul (hc (j + 1) (by omega))

private theorem bdd_momentsFromCumulants {c : ℕ → ℕ → ℝ}
    (hc : ∀ p, 1 ≤ p → ∃ B : ℝ, ∀ n, |c n p| ≤ B) :
    ∀ k : ℕ, ∃ M : ℝ, ∀ n, |momentsFromCumulants (c n) k| ≤ M
  | 0 => ⟨1, fun _ ↦ by simp [momentsFromCumulants]⟩
  | k + 1 => by
    choose M_prev hM_prev using fun j : Fin (k + 1) ↦
      bdd_momentsFromCumulants hc (k - j.1)
    choose B_c hB_c using fun j : Fin (k + 1) ↦ hc (j.1 + 1) (by omega)
    refine ⟨∑ j : Fin (k + 1), (k.choose j.1 : ℝ) * max (M_prev j) 0 * max (B_c j) 0, fun n ↦ ?_⟩
    simp only [momentsFromCumulants]
    calc |∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * momentsFromCumulants (c n) (k - j) * c n (j + 1)|
        ≤ ∑ j ∈ Finset.range (k + 1),
            |(k.choose j : ℝ) * momentsFromCumulants (c n) (k - j) * c n (j + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin (k + 1),
            |(k.choose j.1 : ℝ) * momentsFromCumulants (c n) (k - j.1) * c n (j.1 + 1)| :=
          (Fin.sum_univ_eq_sum_range _ (k + 1)).symm
      _ ≤ ∑ j : Fin (k + 1), (k.choose j.1 : ℝ) * max (M_prev j) 0 * max (B_c j) 0 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have h1 : |momentsFromCumulants (c n) (k - j.1)| ≤ max (M_prev j) 0 :=
            (hM_prev j n).trans (le_max_left _ _)
          have h2 : |c n (j.1 + 1)| ≤ max (B_c j) 0 := (hB_c j n).trans (le_max_left _ _)
          gcongr

private theorem isTightMeasureSet_of_bdd_second_moment {μ : ℕ → ProbabilityMeasure ℝ}
    {M : ℝ} (hM : 0 ≤ M)
    (hint : ∀ n, Integrable (fun x : ℝ ↦ x ^ 2) (μ n : Measure ℝ))
    (hbdd : ∀ n, (∫ x, x ^ 2 ∂(μ n : Measure ℝ)) ≤ M) :
    IsTightMeasureSet {((μ n : ProbabilityMeasure ℝ) : Measure ℝ) | n : ℕ} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact ⟨Set.Icc (-1) 1, isCompact_Icc, fun _ _ ↦ le_top⟩
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  set R : ℝ := Real.sqrt ((M + 1) / ε.toReal)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = (M + 1) / ε.toReal := Real.sq_sqrt (by positivity)
  refine ⟨Set.Icc (-R) R, isCompact_Icc, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hsub : (Set.Icc (-R) R)ᶜ ⊆
      {x : ℝ | ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal (x ^ 2)} := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
    simp only [Set.mem_ofPred_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases hx with hlt | hgt
    · nlinarith
    · nlinarith
  have hmarkov := mul_meas_ge_le_lintegral₀
    (by fun_prop : Measurable fun x : ℝ ↦ ENNReal.ofReal (x ^ 2)).aemeasurable
    (ENNReal.ofReal (R ^ 2)) (μ := (μ n : Measure ℝ))
  have hlint : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(μ n : Measure ℝ) ≤ ENNReal.ofReal M := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (ae_of_all _ fun x ↦ sq_nonneg x)]
    exact ENNReal.ofReal_le_ofReal (hbdd n)
  have hle1 : ENNReal.ofReal (R ^ 2) * (μ n : Measure ℝ) (Set.Icc (-R) R)ᶜ ≤ ENNReal.ofReal M :=
    (mul_le_mul_right (measure_mono hsub) _).trans (hmarkov.trans hlint)
  have hR2_pos : 0 < ENNReal.ofReal (R ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos hR_pos)
  calc (μ n : Measure ℝ) (Set.Icc (-R) R)ᶜ
      ≤ ENNReal.ofReal M / ENNReal.ofReal (R ^ 2) :=
        ENNReal.le_div_iff_mul_le (Or.inl hR2_pos.ne') (Or.inl ENNReal.ofReal_ne_top) |>.mpr
          (by rwa [mul_comm])
    _ = ENNReal.ofReal (M / R ^ 2) := (ENNReal.ofReal_div_of_pos (sq_pos_of_pos hR_pos)).symm
    _ ≤ ENNReal.ofReal ε.toReal := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hR_sq, div_div_eq_mul_div, div_le_iff₀ (by positivity : 0 < M + 1)]
        nlinarith
    _ = ε := ENNReal.ofReal_toReal hε_top

private theorem exists_subseq_tendsto_of_bdd_second_moment {μ : ℕ → ProbabilityMeasure ℝ}
    {M : ℝ} (hM : 0 ≤ M)
    (hint : ∀ n, Integrable (fun x : ℝ ↦ x ^ 2) (μ n : Measure ℝ))
    (hbdd : ∀ n, (∫ x, x ^ 2 ∂(μ n : Measure ℝ)) ≤ M) :
    ∃ (ψ : ℕ → ℕ) (ν : ProbabilityMeasure ℝ), StrictMono ψ ∧ Tendsto (μ ∘ ψ) atTop (𝓝 ν) := by
  have htight : IsTightMeasureSet
      {((ν : ProbabilityMeasure ℝ) : Measure ℝ) | ν ∈ Set.range μ} := by
    have heq : {((ν : ProbabilityMeasure ℝ) : Measure ℝ) | ν ∈ Set.range μ} =
        {((μ n : ProbabilityMeasure ℝ) : Measure ℝ) | n : ℕ} := by
      ext m; simp
    rw [heq]
    exact isTightMeasureSet_of_bdd_second_moment hM hint hbdd
  have hcomp : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet htight
  rcases hcomp.isSeqCompact (fun n ↦ subset_closure (Set.mem_range_self n)) with
    ⟨ν, _, ψ, hψ_mono, hψ_tend⟩
  exact ⟨ψ, ν, hψ_mono, hψ_tend⟩

private def truncAbsPowBCF (k : ℕ) (R : ℝ) (hR : 0 ≤ R) : BoundedContinuousFunction ℝ ℝ where
  toFun x := (min R |x|) ^ k
  continuous_toFun := by fun_prop
  map_bounded' := ⟨2 * R ^ k, fun x y ↦ by
    rw [Real.dist_eq]
    have hx : 0 ≤ (min R |x|) ^ k := pow_nonneg (le_min hR (abs_nonneg x)) k
    have hx_le : (min R |x|) ^ k ≤ R ^ k :=
      pow_le_pow_left₀ (le_min hR (abs_nonneg x)) (min_le_left R |x|) k
    have hy : 0 ≤ (min R |y|) ^ k := pow_nonneg (le_min hR (abs_nonneg y)) k
    have hy_le : (min R |y|) ^ k ≤ R ^ k :=
      pow_le_pow_left₀ (le_min hR (abs_nonneg y)) (min_le_left R |y|) k
    exact abs_le.mpr ⟨by linarith, by linarith⟩⟩

private def truncPowBCF (k : ℕ) (R : ℝ) (hR : 0 ≤ R) : BoundedContinuousFunction ℝ ℝ where
  toFun x := (max (-R) (min R x)) ^ k
  continuous_toFun := by fun_prop
  map_bounded' := ⟨2 * R ^ k, fun x y ↦ by
    rw [Real.dist_eq]
    have habs : ∀ z : ℝ, |max (-R) (min R z)| ≤ R := fun z ↦
      abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hx : |(max (-R) (min R x)) ^ k| ≤ R ^ k := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (habs x) k
    have hy : |(max (-R) (min R y)) ^ k| ≤ R ^ k := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (habs y) k
    calc |(max (-R) (min R x)) ^ k - (max (-R) (min R y)) ^ k|
        ≤ |(max (-R) (min R x)) ^ k| + |(max (-R) (min R y)) ^ k| := abs_sub _ _
      _ ≤ R ^ k + R ^ k := add_le_add hx hy
      _ = 2 * R ^ k := by ring⟩

private theorem abs_pow_sub_truncPowBCF_le (k : ℕ) {R : ℝ} (hR : 0 < R) (x : ℝ) :
    |x ^ k - truncPowBCF k R hR.le x| ≤ 2 * |x| ^ (k + 1) / R := by
  change |x ^ k - (max (-R) (min R x)) ^ k| ≤ 2 * |x| ^ (k + 1) / R
  by_cases hx : |x| ≤ R
  · have h1 : min R x = x := min_eq_right (abs_le.mp hx).2
    have h2 : max (-R) x = x := max_eq_right (abs_le.mp hx).1
    rw [h1, h2, sub_self, abs_zero]
    positivity
  · push Not at hx
    have habs_tr : |max (-R) (min R x)| ≤ R :=
      abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have htr_le : |(max (-R) (min R x)) ^ k| ≤ |x| ^ k := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (habs_tr.trans hx.le) k
    calc |x ^ k - (max (-R) (min R x)) ^ k|
        ≤ |x ^ k| + |(max (-R) (min R x)) ^ k| := abs_sub _ _
      _ ≤ |x| ^ k + |x| ^ k := by rw [abs_pow]; gcongr
      _ = 2 * |x| ^ k * (R / R) := by rw [div_self hR.ne']; ring
      _ ≤ 2 * |x| ^ k * (|x| / R) := by gcongr
      _ = 2 * |x| ^ (k + 1) / R := by rw [pow_succ]; ring

private theorem tendsto_moments_of_tendsto_probabilityMeasure {μ : ℕ → ProbabilityMeasure ℝ}
    {ν : ProbabilityMeasure ℝ} (hμ : Tendsto μ atTop (𝓝 ν))
    (hint : ∀ k n, Integrable (fun x : ℝ ↦ x ^ k) (μ n : Measure ℝ))
    (hbdd : ∀ k : ℕ, ∃ M : ℝ, ∀ n, |∫ x, x ^ k ∂(μ n : Measure ℝ)| ≤ M) :
    ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) ∧
      Tendsto (fun n ↦ ∫ x, x ^ k ∂(μ n : Measure ℝ)) atTop
        (𝓝 (∫ x, x ^ k ∂(ν : Measure ℝ))) := by
  have habs_bdd : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      (∀ n, Integrable (fun x : ℝ ↦ |x| ^ k) (μ n : Measure ℝ) ∧
        (∫ x, |x| ^ k ∂(μ n : Measure ℝ)) ≤ C) ∧
      (Integrable (fun x : ℝ ↦ |x| ^ k) (ν : Measure ℝ) ∧
        (∫ x, |x| ^ k ∂(ν : Measure ℝ)) ≤ C) := by
    intro k
    rcases hbdd (2 * k) with ⟨M2, hM2⟩
    set C : ℝ := 1 + max M2 0
    have hC_nonneg : 0 ≤ C := by positivity
    have hpow_le : ∀ x : ℝ, |x| ^ k ≤ 1 + x ^ (2 * k) := fun x ↦ by
      by_cases hx : |x| ≤ 1
      · have h1 : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
        have h2 : 0 ≤ x ^ (2 * k) := by rw [pow_mul]; positivity
        linarith
      · push Not at hx
        have h1 : |x| ^ k ≤ |x| ^ (2 * k) := pow_le_pow_right₀ hx.le (by omega)
        have h2 : |x| ^ (2 * k) = x ^ (2 * k) := by rw [pow_mul, pow_mul, sq_abs]
        linarith
    have hμ_abs : ∀ n, Integrable (fun x : ℝ ↦ |x| ^ k) (μ n : Measure ℝ) ∧
        (∫ x, |x| ^ k ∂(μ n : Measure ℝ)) ≤ C := fun n ↦ by
      have hdom : Integrable (fun x : ℝ ↦ (1 : ℝ) + x ^ (2 * k)) (μ n : Measure ℝ) :=
        (integrable_const (1 : ℝ)).add (hint (2 * k) n)
      have hi : Integrable (fun x : ℝ ↦ |x| ^ k) (μ n : Measure ℝ) :=
        hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpow_le x)
      refine ⟨hi, ?_⟩
      calc ∫ x, |x| ^ k ∂(μ n : Measure ℝ)
          ≤ ∫ x, (1 + x ^ (2 * k)) ∂(μ n : Measure ℝ) :=
            integral_mono hi hdom hpow_le
        _ = 1 + ∫ x, x ^ (2 * k) ∂(μ n : Measure ℝ) := by
            rw [integral_add (integrable_const 1) (hint (2 * k) n), integral_const]
            simp
        _ ≤ 1 + max M2 0 := by
            have hle := (le_abs_self _).trans ((hM2 n).trans (le_max_left M2 0))
            linarith
    have hν_trunc : ∀ R : ℕ,
        (∫ x, truncAbsPowBCF k R (Nat.cast_nonneg R) x ∂(ν : Measure ℝ)) ≤ C := by
      intro R
      have htend := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ)
        (truncAbsPowBCF k R (Nat.cast_nonneg R))
      refine le_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ?_)
      have hle_pt : ∀ x : ℝ, truncAbsPowBCF k R (Nat.cast_nonneg R) x ≤ |x| ^ k := fun x ↦
        pow_le_pow_left₀ (le_min (Nat.cast_nonneg R) (abs_nonneg x)) (min_le_right _ _) k
      exact (integral_mono (BoundedContinuousFunction.integrable _ _) (hμ_abs n).1 hle_pt).trans
        (hμ_abs n).2
    have hlint_ν : ∫⁻ x, ENNReal.ofReal (|x| ^ k) ∂(ν : Measure ℝ) ≤ ENNReal.ofReal C := by
      have hmono : Monotone fun R : ℕ ↦ fun x : ℝ ↦
          ENNReal.ofReal (truncAbsPowBCF k R (Nat.cast_nonneg R) x) := fun R₁ R₂ hle x ↦ by
        refine ENNReal.ofReal_le_ofReal ?_
        exact pow_le_pow_left₀ (le_min (Nat.cast_nonneg R₁) (abs_nonneg x))
          (min_le_min_right |x| (Nat.cast_le.mpr hle)) k
      have hsup : (fun x : ℝ ↦ ENNReal.ofReal (|x| ^ k)) =
          fun x : ℝ ↦ ⨆ R : ℕ, ENNReal.ofReal (truncAbsPowBCF k R (Nat.cast_nonneg R) x) := by
        ext x
        apply le_antisymm
        · rcases exists_nat_ge |x| with ⟨R, hR⟩
          refine le_iSup_of_le R ?_
          change ENNReal.ofReal (|x| ^ k) ≤ ENNReal.ofReal ((min (R : ℝ) |x|) ^ k)
          rw [min_eq_right hR]
        · refine iSup_le fun R ↦ ENNReal.ofReal_le_ofReal ?_
          exact pow_le_pow_left₀ (le_min (Nat.cast_nonneg R) (abs_nonneg x)) (min_le_right _ _) k
      rw [hsup, lintegral_iSup (fun R ↦ (by fun_prop : Measurable _)) hmono]
      refine iSup_le fun R ↦ ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (BoundedContinuousFunction.integrable _ _)
        (ae_of_all _ fun x ↦ pow_nonneg (le_min (Nat.cast_nonneg R) (abs_nonneg x)) k)]
      exact ENNReal.ofReal_le_ofReal (hν_trunc R)
    have hν_int : Integrable (fun x : ℝ ↦ |x| ^ k) (ν : Measure ℝ) := by
      refine ⟨(by fun_prop : Continuous _).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ by positivity)]
      exact hlint_ν.trans_lt ENNReal.ofReal_lt_top
    have hν_le : (∫ x, |x| ^ k ∂(ν : Measure ℝ)) ≤ C := by
      rw [← ENNReal.ofReal_le_ofReal_iff hC_nonneg,
        ofReal_integral_eq_lintegral_ofReal hν_int (ae_of_all _ fun x ↦ by positivity)]
      exact hlint_ν
    exact ⟨C, hC_nonneg, hμ_abs, hν_int, hν_le⟩
  intro k
  rcases habs_bdd k with ⟨Ck, _, _, hν_abs_k, _⟩
  rcases habs_bdd (k + 1) with ⟨C, hC_nonneg, hμ_k1, hν_k1_int, hν_k1_le⟩
  have hν_int : Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) :=
    hν_abs_k.mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_pow])
  refine ⟨hν_int, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  set R : ℝ := max 1 (6 * (C + 1) / ε)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htail : 2 * C / R < ε / 3 := by
    have hR_ge : 6 * (C + 1) / ε ≤ R := le_max_right _ _
    have h1 : 2 * C < 2 * (C + 1) := by linarith
    have h2 : 2 * (C + 1) / R ≤ ε / 3 := by
      rw [div_le_iff₀ hR_pos]
      have h3 : 6 * (C + 1) ≤ R * ε := (div_le_iff₀ hε).mp hR_ge
      linarith
    exact (div_lt_div_of_pos_right h1 hR_pos).trans_le h2
  have htr_tend := Metric.tendsto_atTop.mp
    ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ)
      (truncPowBCF k R hR_pos.le)) (ε / 3) (by positivity)
  rcases htr_tend with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hdiff_μ : |∫ x, x ^ k ∂(μ n : Measure ℝ) -
      ∫ x, truncPowBCF k R hR_pos.le x ∂(μ n : Measure ℝ)| ≤ 2 * C / R := by
    rw [← integral_sub (hint k n) (BoundedContinuousFunction.integrable _ _)]
    calc |∫ x, (x ^ k - truncPowBCF k R hR_pos.le x) ∂(μ n : Measure ℝ)|
        ≤ ∫ x, |x ^ k - truncPowBCF k R hR_pos.le x| ∂(μ n : Measure ℝ) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, (2 * |x| ^ (k + 1) / R) ∂(μ n : Measure ℝ) :=
          integral_mono ((hint k n).sub (BoundedContinuousFunction.integrable _ _)).abs
            (((hμ_k1 n).1.const_mul 2).div_const R) (abs_pow_sub_truncPowBCF_le k hR_pos)
      _ = 2 * (∫ x, |x| ^ (k + 1) ∂(μ n : Measure ℝ)) / R := by
          rw [integral_div, integral_const_mul]
      _ ≤ 2 * C / R := by gcongr; exact (hμ_k1 n).2
  have hdiff_ν : |∫ x, x ^ k ∂(ν : Measure ℝ) -
      ∫ x, truncPowBCF k R hR_pos.le x ∂(ν : Measure ℝ)| ≤ 2 * C / R := by
    rw [← integral_sub hν_int (BoundedContinuousFunction.integrable _ _)]
    calc |∫ x, (x ^ k - truncPowBCF k R hR_pos.le x) ∂(ν : Measure ℝ)|
        ≤ ∫ x, |x ^ k - truncPowBCF k R hR_pos.le x| ∂(ν : Measure ℝ) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, (2 * |x| ^ (k + 1) / R) ∂(ν : Measure ℝ) :=
          integral_mono (hν_int.sub (BoundedContinuousFunction.integrable _ _)).abs
            ((hν_k1_int.const_mul 2).div_const R) (abs_pow_sub_truncPowBCF_le k hR_pos)
      _ = 2 * (∫ x, |x| ^ (k + 1) ∂(ν : Measure ℝ)) / R := by
          rw [integral_div, integral_const_mul]
      _ ≤ 2 * C / R := by gcongr
  have hmid : |∫ x, truncPowBCF k R hR_pos.le x ∂(μ n : Measure ℝ) -
      ∫ x, truncPowBCF k R hR_pos.le x ∂(ν : Measure ℝ)| < ε / 3 := by
    simpa [Real.dist_eq] using hN n hn
  have htri : |∫ x, x ^ k ∂(μ n : Measure ℝ) - ∫ x, x ^ k ∂(ν : Measure ℝ)| ≤
      |∫ x, x ^ k ∂(μ n : Measure ℝ) - ∫ x, truncPowBCF k R hR_pos.le x ∂(μ n : Measure ℝ)| +
      |∫ x, truncPowBCF k R hR_pos.le x ∂(μ n : Measure ℝ) -
        ∫ x, truncPowBCF k R hR_pos.le x ∂(ν : Measure ℝ)| +
      |∫ x, x ^ k ∂(ν : Measure ℝ) - ∫ x, truncPowBCF k R hR_pos.le x ∂(ν : Measure ℝ)| := by
    have hsplit : ∫ x, x ^ k ∂(μ n : Measure ℝ) - ∫ x, x ^ k ∂(ν : Measure ℝ) =
        (∫ x, x ^ k ∂(μ n : Measure ℝ) - ∫ x, truncPowBCF k R hR_pos.le x ∂(μ n : Measure ℝ)) +
        (∫ x, truncPowBCF k R hR_pos.le x ∂(μ n : Measure ℝ) -
          ∫ x, truncPowBCF k R hR_pos.le x ∂(ν : Measure ℝ)) -
        (∫ x, x ^ k ∂(ν : Measure ℝ) - ∫ x, truncPowBCF k R hR_pos.le x ∂(ν : Measure ℝ)) := by
      ring
    rw [hsplit]
    exact (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
  linarith

private noncomputable def jansonScale (κ : ℕ → ℝ) (m : ℕ) : ℝ :=
  (insert (1 : ℝ) ((Finset.Ico 3 m).image fun p ↦ |κ p| ^ ((p : ℝ)⁻¹))).max'
    (Finset.insert_nonempty _ _)

private theorem one_le_jansonScale (κ : ℕ → ℝ) (m : ℕ) : 1 ≤ jansonScale κ m := by
  unfold jansonScale
  exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

private theorem abs_div_jansonScale_pow_le_one (κ : ℕ → ℝ) {m p : ℕ} (hp3 : 3 ≤ p) (hpm : p < m) :
    |κ p| / (jansonScale κ m) ^ p ≤ 1 := by
  have hs_pos : 0 < jansonScale κ m := lt_of_lt_of_le zero_lt_one (one_le_jansonScale κ m)
  have hle : |κ p| ^ ((p : ℝ)⁻¹) ≤ jansonScale κ m := by
    unfold jansonScale
    refine Finset.le_max' _ _ (Finset.mem_insert_of_mem ?_)
    exact Finset.mem_image.mpr ⟨p, Finset.mem_Ico.mpr ⟨hp3, hpm⟩, rfl⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hpow : |κ p| ≤ (jansonScale κ m) ^ p := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hle hp_pos.le
    rw [← Real.rpow_mul (abs_nonneg _), inv_mul_cancel₀ hp_pos.ne', Real.rpow_one,
      Real.rpow_natCast] at h1
    exact h1
  exact (div_le_one (pow_pos hs_pos p)).mpr hpow

private theorem exists_eq_one_of_one_lt_jansonScale (κ : ℕ → ℝ) (m : ℕ)
    (hs : 1 < jansonScale κ m) :
    ∃ p ∈ Finset.Ico 3 m, |κ p| / (jansonScale κ m) ^ p = 1 := by
  have hmem := Finset.max'_mem
    (insert (1 : ℝ) ((Finset.Ico 3 m).image fun p ↦ |κ p| ^ ((p : ℝ)⁻¹)))
    (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.mp hmem with h1 | himg
  · exact absurd h1 hs.ne'
  · rcases Finset.mem_image.mp himg with ⟨p, hp, hEq⟩
    refine ⟨p, hp, ?_⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      have := (Finset.mem_Ico.mp hp).1
      exact_mod_cast (by omega : 0 < p)
    have hpow : |κ p| = (jansonScale κ m) ^ p := by
      have h1 : (|κ p| ^ ((p : ℝ)⁻¹)) ^ (p : ℝ) = (jansonScale κ m) ^ (p : ℝ) := by
        unfold jansonScale
        rw [hEq]
      rw [← Real.rpow_mul (abs_nonneg _), inv_mul_cancel₀ hp_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at h1
      exact h1
    rw [hpow, div_self (pow_ne_zero p (lt_trans zero_lt_one hs).ne')]

/-- Janson's (1988) higher-cumulant central limit theorem: if a sequence of real random variables
has finite exponential moments near `0`, its first two cumulants converge to `μ` and `v ≥ 0`, and
all cumulants of order `p ≥ m` (for some `m ≥ 3`) converge to `0`, then all cumulants of order
`p ≥ 3` converge to `0` and the sequence converges in distribution to `gaussianReal μ v`. -/
theorem janson_higher_cumulant_clt
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Ω n → ℝ} (hX_meas : ∀ n, Measurable (X n))
    (hX_exp : ∀ n, (0 : ℝ) ∈ interior (integrableExpSet (X n) (P n)))
    {μ : ℝ} {v : ℝ≥0}
    (hκ1 : Tendsto (fun n ↦ cumulant (X n) 1 (P n)) atTop (𝓝 μ))
    (hκ2 : Tendsto (fun n ↦ cumulant (X n) 2 (P n)) atTop (𝓝 (v : ℝ)))
    {m : ℕ} (hm : 3 ≤ m)
    (hκm : ∀ p, m ≤ p → Tendsto (fun n ↦ cumulant (X n) p (P n)) atTop (𝓝 0)) :
    (∀ p, 3 ≤ p → Tendsto (fun n ↦ cumulant (X n) p (P n)) atTop (𝓝 0)) ∧
      TendstoInDistribution X atTop id P (gaussianReal μ v) := by
  classical
  set s : ℕ → ℝ := fun n ↦ jansonScale (fun p ↦ cumulant (X n) p (P n)) m
  have hs_ge1 : ∀ n, 1 ≤ s n := fun n ↦ one_le_jansonScale _ m
  have hs_pos : ∀ n, 0 < s n := fun n ↦ lt_of_lt_of_le zero_lt_one (hs_ge1 n)
  let Y : ∀ n, Ω n → ℝ := fun n ω ↦ (s n)⁻¹ * (X n ω - cumulant (X n) 1 (P n))
  have hY_meas : ∀ n, Measurable (Y n) := fun n ↦
    measurable_const.mul ((hX_meas n).sub measurable_const)
  have hY_exp : ∀ n, (0 : ℝ) ∈ interior (integrableExpSet (Y n) (P n)) := fun n ↦ by
    have h1 : (0 : ℝ) ∈ interior
        (integrableExpSet (fun ω ↦ X n ω + (-cumulant (X n) 1 (P n))) (P n)) :=
      zero_mem_interior_integrableExpSet_add_const (hX_exp n) (-cumulant (X n) 1 (P n))
    simpa only [Y, sub_eq_add_neg] using zero_mem_interior_integrableExpSet_const_mul h1 (s n)⁻¹
  have hY_κ1 : ∀ n, cumulant (Y n) 1 (P n) = 0 := fun n ↦ by
    have h1 : (0 : ℝ) ∈ interior
        (integrableExpSet (fun ω ↦ X n ω + (-cumulant (X n) 1 (P n))) (P n)) :=
      zero_mem_interior_integrableExpSet_add_const (hX_exp n) (-cumulant (X n) 1 (P n))
    simp only [Y, sub_eq_add_neg]
    rw [cumulant_const_mul h1, cumulant_add_const_one (hX_exp n)]
    ring
  have hY_κge2 : ∀ n p, 2 ≤ p → cumulant (Y n) p (P n) =
      cumulant (X n) p (P n) / (s n) ^ p := fun n p hp ↦ by
    have h1 : (0 : ℝ) ∈ interior
        (integrableExpSet (fun ω ↦ X n ω - cumulant (X n) 1 (P n)) (P n)) := by
      simpa only [sub_eq_add_neg] using
        zero_mem_interior_integrableExpSet_add_const (hX_exp n) (-cumulant (X n) 1 (P n))
    rw [cumulant_const_mul h1, cumulant_sub_const_of_two_le (hX_exp n) _ hp, inv_pow,
      inv_mul_eq_div]
  have hY_κm : ∀ p, m ≤ p → Tendsto (fun n ↦ cumulant (Y n) p (P n)) atTop (𝓝 0) := by
    intro p hp
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using (hκm p hp).norm)
    rw [hY_κge2 n p (by omega), Real.norm_eq_abs, abs_div,
      abs_of_pos (pow_pos (hs_pos n) p)]
    exact div_le_self (abs_nonneg _) (one_le_pow₀ (hs_ge1 n))
  have hκ2_bdd : ∃ B2 : ℝ, ∀ n, |cumulant (X n) 2 (P n)| ≤ B2 := by
    rcases (Metric.tendsto_atTop.mp hκ2 1 zero_lt_one) with ⟨N, hN⟩
    have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    set B := max ((v : ℝ) + 1)
      ((Finset.range (N + 1)).sup' hne fun i ↦ |cumulant (X i) 2 (P i)|)
    refine ⟨B, fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · have h1 := hN n hn
      rw [Real.dist_eq] at h1
      have h2 : |cumulant (X n) 2 (P n)| ≤ (v : ℝ) + 1 := by
        have hv0 : (0 : ℝ) ≤ (v : ℝ) := v.coe_nonneg
        exact abs_le.mpr ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
      exact h2.trans (le_max_left _ _)
    · have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      exact (Finset.le_sup' (fun i ↦ |cumulant (X i) 2 (P i)|) hmem).trans (le_max_right _ _)
  have hY_κ_bdd : ∀ p, 1 ≤ p → ∃ B : ℝ, ∀ n, |cumulant (Y n) p (P n)| ≤ B := by
    intro p hp
    by_cases hp1 : p = 1
    · subst hp1; exact ⟨0, fun n ↦ by simp [hY_κ1 n]⟩
    · by_cases hp2 : p = 2
      · subst hp2
        rcases hκ2_bdd with ⟨B2, hB2⟩
        refine ⟨B2, fun n ↦ ?_⟩
        rw [hY_κge2 n 2 le_rfl, abs_div, abs_of_pos (pow_pos (hs_pos n) 2)]
        exact (div_le_self (abs_nonneg _) (one_le_pow₀ (hs_ge1 n))).trans (hB2 n)
      · by_cases hpm : p < m
        · refine ⟨1, fun n ↦ ?_⟩
          rw [hY_κge2 n p (by omega), abs_div, abs_of_pos (pow_pos (hs_pos n) p)]
          exact abs_div_jansonScale_pow_le_one (fun q ↦ cumulant (X n) q (P n)) (by omega) hpm
        · rcases (Metric.tendsto_atTop.mp (hY_κm p (by omega)) 1 zero_lt_one) with ⟨N, hN⟩
          have hne : (Finset.range (N + 1)).Nonempty :=
            ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
          refine ⟨max 1 ((Finset.range (N + 1)).sup' hne
            fun i ↦ |cumulant (Y i) p (P i)|), fun n ↦ ?_⟩
          by_cases hn : N ≤ n
          · have h1 := hN n hn
            rw [Real.dist_eq, sub_zero] at h1
            exact h1.le.trans (le_max_left _ _)
          · exact (Finset.le_sup' (fun i ↦ |cumulant (Y i) p (P i)|)
              (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  -- Step A: cumulant (Y n) p (P n) → 0 for all 3 ≤ p < m
  have hY_tend_zero : ∀ p, 3 ≤ p → p < m →
      Tendsto (fun n ↦ cumulant (Y n) p (P n)) atTop (𝓝 0) := by
    intro p₀ hp₀3 hp₀m
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    rcases hnot with ⟨ε, hε, hbad⟩
    have hex : ∀ k : ℕ, ∃ n, k ≤ n ∧ ε ≤ |cumulant (Y n) p₀ (P n)| := fun k ↦ by
      rcases hbad k with ⟨n, hn, hge⟩
      exact ⟨n, hn, by simpa [Real.dist_eq] using hge⟩
    let φ : ℕ → ℕ := Nat.rec (hex 0).choose fun _ prev ↦ (hex (prev + 1)).choose
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
      change φ k < (hex (φ k + 1)).choose
      exact Nat.lt_of_succ_le (hex (φ k + 1)).choose_spec.1
    have hφ_ge : ∀ k, ε ≤ |cumulant (Y (φ k)) p₀ (P (φ k))| := fun k ↦ by
      cases k with
      | zero => exact (hex 0).choose_spec.2
      | succ k => exact (hex (φ k + 1)).choose_spec.2
    have hY_law : ∀ k, IsProbabilityMeasure ((P (φ k)).map (Y (φ k))) := fun k ↦
      (Measure.isProbabilityMeasure_map_iff (hY_meas (φ k)).aemeasurable).mpr inferInstance
    let μY : ℕ → ProbabilityMeasure ℝ := fun k ↦ ⟨(P (φ k)).map (Y (φ k)), hY_law k⟩
    have hY_int : ∀ j k, Integrable (fun x : ℝ ↦ x ^ j) (μY k : Measure ℝ) := fun j k ↦ by
      change Integrable (fun x : ℝ ↦ x ^ j) ((P (φ k)).map (Y (φ k)))
      rw [integrable_map_measure (by fun_prop : Continuous _).aestronglyMeasurable
        (hY_meas (φ k)).aemeasurable]
      exact integrable_pow_of_zero_mem_interior_integrableExpSet (hY_exp (φ k)) j
    have hY_mom_eq : ∀ j k, (∫ x, x ^ j ∂(μY k : Measure ℝ)) =
        momentsFromCumulants (fun p ↦ cumulant (Y (φ k)) p (P (φ k))) j := fun j k ↦ by
      change (∫ x, x ^ j ∂((P (φ k)).map (Y (φ k)))) = _
      rw [integral_map (hY_meas (φ k)).aemeasurable
        (by fun_prop : Continuous _).aestronglyMeasurable]
      exact moment_eq_momentsFromCumulants (hY_exp (φ k)) j
    have hY_mom_bdd : ∀ j, ∃ M : ℝ, ∀ k, |∫ x, x ^ j ∂(μY k : Measure ℝ)| ≤ M := by
      intro j
      rcases bdd_momentsFromCumulants (c := fun k p ↦ cumulant (Y (φ k)) p (P (φ k)))
        (fun p hp ↦ let ⟨B, hB⟩ := hY_κ_bdd p hp; ⟨B, fun k ↦ hB (φ k)⟩) j with ⟨M, hM⟩
      exact ⟨M, fun k ↦ by rw [hY_mom_eq j k]; exact hM k⟩
    rcases hY_mom_bdd 2 with ⟨M2, hM2⟩
    rcases exists_subseq_tendsto_of_bdd_second_moment (le_max_right M2 0) (hY_int 2)
      (fun k ↦ (le_abs_self _).trans ((hM2 k).trans (le_max_left M2 0))) with
      ⟨ψ₁, ν, hψ₁_mono, hψ₁_tend⟩
    have hex_fin : ∀ p : Fin m, ∃ B : ℝ, ∀ n, |cumulant (Y n) p.1 (P n)| ≤ B := fun p ↦ by
      by_cases hp0 : p.1 = 0
      · exact ⟨0, fun n ↦ by simp [hp0, cumulant_zero_right]⟩
      · exact hY_κ_bdd p.1 (by omega)
    choose Bfin hBfin using hex_fin
    let box : Set (Fin m → ℝ) :=
      Set.pi Set.univ fun p ↦ Set.Icc (-max (Bfin p) 0) (max (Bfin p) 0)
    have hbox_comp : IsCompact box := isCompact_univ_pi fun p ↦ isCompact_Icc
    let vec : ℕ → (Fin m → ℝ) := fun j p ↦ cumulant (Y (φ (ψ₁ j))) p.1 (P (φ (ψ₁ j)))
    have hvec_mem : ∀ j, vec j ∈ box := fun j p _ ↦ by
      have h1 : |vec j p| ≤ max (Bfin p) 0 := (hBfin p (φ (ψ₁ j))).trans (le_max_left _ _)
      exact abs_le.mp h1
    rcases hbox_comp.isSeqCompact hvec_mem with ⟨cfin, _, ψ₂, hψ₂_mono, hψ₂_tend⟩
    let ψ : ℕ → ℕ := fun j ↦ φ (ψ₁ (ψ₂ j))
    have hψ_mono : StrictMono ψ := hφ_mono.comp (hψ₁_mono.comp hψ₂_mono)
    have hμ_sub : Tendsto (fun j ↦ μY (ψ₁ (ψ₂ j))) atTop (𝓝 ν) :=
      hψ₁_tend.comp hψ₂_mono.tendsto_atTop
    let c₀ : ℕ → ℝ := fun p ↦ if h : p < m then cfin ⟨p, h⟩ else 0
    have hc_tend : ∀ p, 1 ≤ p →
        Tendsto (fun j ↦ cumulant (Y (ψ j)) p (P (ψ j))) atTop (𝓝 (c₀ p)) := by
      intro p hp
      by_cases hpm : p < m
      · simp only [c₀, hpm, ↓reduceDIte]
        exact (continuous_apply ⟨p, hpm⟩).continuousAt.tendsto.comp hψ₂_tend
      · simp only [c₀, hpm, ↓reduceDIte]
        exact (hY_κm p (by omega)).comp hψ_mono.tendsto_atTop
    have hmom_sub := tendsto_moments_of_tendsto_probabilityMeasure hμ_sub
      (fun j k ↦ hY_int j (ψ₁ (ψ₂ k)))
      (fun j ↦ let ⟨M, hM⟩ := hY_mom_bdd j; ⟨M, fun k ↦ hM (ψ₁ (ψ₂ k))⟩)
    let Qpoly : ℝ[X] :=
      ∑ p ∈ Finset.Ico 1 m, Polynomial.C (c₀ p / (p.factorial : ℝ)) * Polynomial.X ^ p
    have hQ0 : Qpoly.eval 0 = 0 := by
      change Polynomial.evalRingHom (0 : ℝ) Qpoly = 0
      simp only [Qpoly, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp1 : 1 ≤ p := (Finset.mem_Ico.mp hp).1
      rw [zero_pow (by omega), mul_zero]
    have hQcoeff : ∀ p, 1 ≤ p → c₀ p = (p.factorial : ℝ) * Qpoly.coeff p := by
      intro p hp
      have hcoeff : Qpoly.coeff p =
          ∑ q ∈ Finset.Ico 1 m,
            (Polynomial.C (c₀ q / (q.factorial : ℝ)) * Polynomial.X ^ q).coeff p := by
        simp [Qpoly]
      rw [hcoeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq (Finset.Ico 1 m) p]
      by_cases hpm : p < m
      · have hmem : p ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨hp, hpm⟩
        simp only [hmem, ↓reduceIte]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)]
      · have hnotmem : p ∉ Finset.Ico 1 m := by simp [Finset.mem_Ico, hpm]
        simp only [hnotmem, ↓reduceIte, mul_zero, c₀, hpm, ↓reduceDIte]
    have hν_mom : ∀ k : ℕ, (∫ x, x ^ k ∂(ν : Measure ℝ)) =
        iteratedDeriv k (fun t : ℝ ↦ Real.exp (Qpoly.eval t)) 0 := by
      intro k
      have ht1 := (hmom_sub k).2
      have ht2 : Tendsto (fun j ↦ ∫ x, x ^ k ∂(μY (ψ₁ (ψ₂ j)) : Measure ℝ)) atTop
          (𝓝 (momentsFromCumulants c₀ k)) := by
        simpa only [hY_mom_eq k] using
          tendsto_momentsFromCumulants (c := fun j p ↦ cumulant (Y (ψ j)) p (P (ψ j))) hc_tend k
      rw [tendsto_nhds_unique ht1 ht2,
        momentsFromCumulants_eq_iteratedDeriv_exp Qpoly hQ0 c₀ hQcoeff k]
    have hdeg_Q : Qpoly.natDegree ≤ 2 :=
      marcinkiewicz_poly_cgf (ν : Measure ℝ) Qpoly hQ0 (fun k ↦ (hmom_sub k).1) hν_mom
    have hc_p₀_zero : c₀ p₀ = 0 := by
      rw [hQcoeff p₀ (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    have hlim_ge : ε ≤ |c₀ p₀| :=
      ge_of_tendsto (hc_tend p₀ (by omega)).abs
        (Filter.Eventually.of_forall fun j ↦ hφ_ge (ψ₁ (ψ₂ j)))
    rw [hc_p₀_zero, abs_zero] at hlim_ge
    linarith
  -- Step B: eventually s n = 1, hence cumulant (X n) p (P n) → 0 for all p ≥ 3
  have hs_ev_one : ∀ᶠ n in atTop, s n = 1 := by
    have hall : ∀ᶠ n in atTop, ∀ p ∈ Finset.Ico 3 m, |cumulant (Y n) p (P n)| < 1 := by
      rw [Filter.eventually_all_finset]
      intro p hp
      rcases Finset.mem_Ico.mp hp with ⟨hp3, hpm⟩
      have h1 := (hY_tend_zero p hp3 hpm).abs
      rw [abs_zero] at h1
      exact h1.eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [hall] with n hn
    by_contra hne
    have hgt : 1 < s n := lt_of_le_of_ne (hs_ge1 n) (Ne.symm hne)
    rcases exists_eq_one_of_one_lt_jansonScale (fun p ↦ cumulant (X n) p (P n)) m hgt with
      ⟨p, hp, hEq⟩
    have hlt := hn p hp
    rw [hY_κge2 n p (by have := (Finset.mem_Ico.mp hp).1; omega), abs_div,
      abs_of_pos (pow_pos (hs_pos n) p)] at hlt
    linarith
  have hX_κ_zero : ∀ p, 3 ≤ p → Tendsto (fun n ↦ cumulant (X n) p (P n)) atTop (𝓝 0) := by
    intro p hp
    by_cases hpm : p < m
    · refine (hY_tend_zero p hp hpm).congr' ?_
      filter_upwards [hs_ev_one] with n hn
      rw [hY_κge2 n p (by omega), hn, one_pow, div_one]
    · exact hκm p (by omega)
  refine ⟨hX_κ_zero, ?_⟩
  -- Step C: TendstoInDistribution X atTop id P (gaussianReal μ v)
  have hX_law : ∀ n, IsProbabilityMeasure ((P n).map (X n)) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff (hX_meas n).aemeasurable).mpr inferInstance
  let μX : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨(P n).map (X n), hX_law n⟩
  let μLim : ProbabilityMeasure ℝ := ⟨gaussianReal μ v, inferInstance⟩
  let cGauss : ℕ → ℝ := fun p ↦ if p = 1 then μ else if p = 2 then (v : ℝ) else 0
  have hX_κ_all : ∀ p, 1 ≤ p →
      Tendsto (fun n ↦ cumulant (X n) p (P n)) atTop (𝓝 (cGauss p)) := by
    intro p hp
    by_cases hp1 : p = 1
    · subst hp1; simpa [cGauss] using hκ1
    · by_cases hp2 : p = 2
      · subst hp2; simpa [cGauss] using hκ2
      · have hp3 : 3 ≤ p := by omega
        simpa [cGauss, hp1, hp2] using hX_κ_zero p hp3
  have hX_int : ∀ k n, Integrable (fun x : ℝ ↦ x ^ k) (μX n : Measure ℝ) := fun k n ↦ by
    change Integrable (fun x : ℝ ↦ x ^ k) ((P n).map (X n))
    rw [integrable_map_measure (by fun_prop : Continuous _).aestronglyMeasurable
      (hX_meas n).aemeasurable]
    exact integrable_pow_of_zero_mem_interior_integrableExpSet (hX_exp n) k
  have hX_mom_eq : ∀ k n, (∫ x, x ^ k ∂(μX n : Measure ℝ)) =
      momentsFromCumulants (fun p ↦ cumulant (X n) p (P n)) k := fun k n ↦ by
    change (∫ x, x ^ k ∂((P n).map (X n))) = _
    rw [integral_map (hX_meas n).aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable]
    exact moment_eq_momentsFromCumulants (hX_exp n) k
  have hX_mom_tend : ∀ k, Tendsto (fun n ↦ ∫ x, x ^ k ∂(μX n : Measure ℝ)) atTop
      (𝓝 (momentsFromCumulants cGauss k)) := fun k ↦ by
    simpa only [hX_mom_eq k] using
      tendsto_momentsFromCumulants (c := fun n p ↦ cumulant (X n) p (P n)) hX_κ_all k
  have hX_mom_bdd : ∀ k, ∃ M : ℝ, ∀ n, |∫ x, x ^ k ∂(μX n : Measure ℝ)| ≤ M := by
    intro k
    rcases (Metric.tendsto_atTop.mp (hX_mom_tend k) 1 zero_lt_one) with ⟨N, hN⟩
    have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    refine ⟨max (|momentsFromCumulants cGauss k| + 1)
      ((Finset.range (N + 1)).sup' hne
        fun i ↦ |∫ x, x ^ k ∂(μX i : Measure ℝ)|), fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · have h1 := hN n hn
      rw [Real.dist_eq] at h1
      have h2 : |∫ x, x ^ k ∂(μX n : Measure ℝ)| ≤ |momentsFromCumulants cGauss k| + 1 := by
        linarith [abs_sub_abs_le_abs_sub (∫ x, x ^ k ∂(μX n : Measure ℝ))
          (momentsFromCumulants cGauss k)]
      exact h2.trans (le_max_left _ _)
    · exact (Finset.le_sup' (fun i ↦ |∫ x, x ^ k ∂(μX i : Measure ℝ)|)
        (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  have hμX_tend : Tendsto μX atTop (𝓝 μLim) := by
    refine tendsto_of_subseq_tendsto fun φ hφ_tend ↦ ?_
    rcases hX_mom_bdd 2 with ⟨M2, hM2⟩
    rcases exists_subseq_tendsto_of_bdd_second_moment (le_max_right M2 0)
      (fun j ↦ hX_int 2 (φ j))
      (fun j ↦ (le_abs_self _).trans ((hM2 (φ j)).trans (le_max_left M2 0))) with
      ⟨ψ, ν, hψ_mono, hψ_tend⟩
    have hmom_sub := tendsto_moments_of_tendsto_probabilityMeasure hψ_tend
      (fun k j ↦ hX_int k (φ (ψ j)))
      (fun k ↦ let ⟨M, hM⟩ := hX_mom_bdd k; ⟨M, fun j ↦ hM (φ (ψ j))⟩)
    let Pgauss : ℝ[X] :=
      Polynomial.C μ * Polynomial.X + Polynomial.C ((v : ℝ) / 2) * Polynomial.X ^ 2
    have hPg0 : Pgauss.eval 0 = 0 := by simp [Pgauss]
    have hPgcoeff : ∀ p, 1 ≤ p → cGauss p = (p.factorial : ℝ) * Pgauss.coeff p := by
      intro p hp
      match p with
      | 1 => simp [cGauss, Pgauss]
      | 2 => simp [cGauss, Pgauss]; ring
      | k + 3 =>
        have hdeg : Pgauss.natDegree ≤ 2 := by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · exact (Polynomial.natDegree_C_mul_le μ Polynomial.X).trans (by simp)
          · exact Polynomial.natDegree_C_mul_X_pow_le ((v : ℝ) / 2) 2
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
        simp [cGauss]
    have hν_mom : ∀ k, (∫ x, x ^ k ∂(ν : Measure ℝ)) =
        iteratedDeriv k (fun t : ℝ ↦ Real.exp (Pgauss.eval t)) 0 := by
      intro k
      have ht1 := (hmom_sub k).2
      have ht2 := (hX_mom_tend k).comp (hφ_tend.comp hψ_mono.tendsto_atTop)
      rw [tendsto_nhds_unique ht1 ht2,
        momentsFromCumulants_eq_iteratedDeriv_exp Pgauss hPg0 cGauss hPgcoeff k]
    have hν_eq_meas := (measure_eq_gaussianReal_of_poly_cgf (ν : Measure ℝ) Pgauss hPg0
      (fun k ↦ (hmom_sub k).1) hν_mom).2
    have hPg1 : Pgauss.coeff 1 = μ := by simp [Pgauss]
    have hPg2 : 2 * Pgauss.coeff 2 = (v : ℝ) := by simp [Pgauss]; ring
    rw [hPg1, hPg2, Real.toNNReal_coe] at hν_eq_meas
    have hν_eq : ν = μLim := Subtype.ext hν_eq_meas
    exact ⟨ψ, hν_eq ▸ hψ_tend⟩
  refine TendstoInDistribution.of_tendsto_charFun (fun n ↦ (hX_meas n).aemeasurable)
    aemeasurable_id fun t ↦ ?_
  have hcf := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hμX_tend) t
  simpa only [μX, μLim, ProbabilityMeasure.coe_mk, Measure.map_id] using hcf

/-! ### 2. Comparison Variable $S_n$ (Sum of $n$ Independent Mean-$1/n$ Exponentials) -/

/-- The comparison random variable $S_n = \sum_{i=1}^n E_i$ on $\mathbb{R}^n$. -/
def expSumRV (n : ℕ) (ω : Fin n → ℝ) : ℝ := ∑ i : Fin n, ω i

/-- Definitional unfolding of `expSumRV`. -/
theorem expSumRV_def (n : ℕ) : expSumRV n = fun ω : Fin n → ℝ ↦ ∑ i : Fin n, ω i := by rfl

/-- Evaluation of `expSumRV`. -/
@[simp]
theorem expSumRV_apply (n : ℕ) (ω : Fin n → ℝ) : expSumRV n ω = ∑ i : Fin n, ω i := by rfl

/-- The product probability measure on $\mathbb{R}^n$ of $n$ independent exponential distributions
with rate $n$ (mean $1/n$). -/
noncomputable def expSumMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ expMeasure (n : ℝ)

/-- Definitional unfolding of `expSumMeasure`. -/
theorem expSumMeasure_def (n : ℕ) :
    expSumMeasure n = Measure.pi fun _ : Fin n ↦ expMeasure (n : ℝ) := by rfl

/-- For `n ≥ 1`, `expSumMeasure n` is a probability measure. -/
theorem isProbabilityMeasure_expSumMeasure {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (expSumMeasure n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have := isProbabilityMeasure_expMeasure hn_pos
  rw [expSumMeasure_def]
  infer_instance

private theorem iIndepFun_coord_expSumMeasure {n : ℕ} (hn : 1 ≤ n) :
    iIndepFun (fun i : Fin n ↦ fun ω : Fin n → ℝ ↦ ω i) (expSumMeasure n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have := isProbabilityMeasure_expMeasure hn_pos
  rw [expSumMeasure_def]
  exact iIndepFun_pi fun _ ↦ aemeasurable_id

private theorem zero_mem_interior_integrableExpSet_coord {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (0 : ℝ) ∈ interior (integrableExpSet (fun ω : Fin n → ℝ ↦ ω i) (expSumMeasure n)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have := isProbabilityMeasure_expMeasure hn_pos
  have hmp : MeasurePreserving (fun ω : Fin n → ℝ ↦ ω i) (expSumMeasure n)
      (expMeasure (n : ℝ)) := by
    rw [expSumMeasure_def]
    exact measurePreserving_eval _ i
  have hset : integrableExpSet (fun ω : Fin n → ℝ ↦ ω i) (expSumMeasure n) = Set.Iio (n : ℝ) := by
    ext t
    simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_Iio]
    rw [← TauCeti.Probability.integrable_exp_mul_expMeasure_iff hn_pos, ← hmp.map_eq,
      integrable_map_measure
        (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (t * x)).aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable]
    rfl
  rw [hset, isOpen_Iio.interior_eq]
  exact hn_pos

/-- For `n ≥ 1`, `0` lies in the interior of the integrable exponential set of `expSumRV n`. -/
theorem zero_mem_interior_integrableExpSet_expSumRV {n : ℕ} (hn : 1 ≤ n) :
    (0 : ℝ) ∈ interior (integrableExpSet (expSumRV n) (expSumMeasure n)) := by
  have := isProbabilityMeasure_expSumMeasure hn
  have hsum : expSumRV n = ∑ i ∈ (Finset.univ : Finset (Fin n)), fun ω : Fin n → ℝ ↦ ω i := by
    ext ω; simp [expSumRV_apply]
  rw [hsum]
  exact (iIndepFun_coord_expSumMeasure hn).zero_mem_interior_integrableExpSet_sum
    fun i _ ↦ zero_mem_interior_integrableExpSet_coord hn i

/-- Moment generating function of the comparison variable $S_n$ (`Moments1.tex`, Section 1.4):
for `n ≥ 1` and `t < n`, `mgf (expSumRV n) (expSumMeasure n) t = (1 - t / n)⁻¹ ^ n`. -/
theorem mgf_expSumRV {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t < (n : ℝ)) :
    mgf (expSumRV n) (expSumMeasure n) t = (1 - t / (n : ℝ))⁻¹ ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have := isProbabilityMeasure_expMeasure hn_pos
  have := isProbabilityMeasure_expSumMeasure hn
  have hsum : expSumRV n = ∑ i ∈ (Finset.univ : Finset (Fin n)), fun ω : Fin n → ℝ ↦ ω i := by
    ext ω; simp [expSumRV_apply]
  rw [hsum, (iIndepFun_coord_expSumMeasure hn).mgf_sum (fun i ↦ measurable_pi_apply i)]
  have hcoord : ∀ i : Fin n, mgf (fun ω : Fin n → ℝ ↦ ω i) (expSumMeasure n) t =
      (1 - t / (n : ℝ))⁻¹ := by
    intro i
    have hmp : MeasurePreserving (fun ω : Fin n → ℝ ↦ ω i) (expSumMeasure n)
        (expMeasure (n : ℝ)) := by
      rw [expSumMeasure_def]
      exact measurePreserving_eval _ i
    have hmgf_eq : mgf (fun ω : Fin n → ℝ ↦ ω i) (expSumMeasure n) t =
        mgf id (expMeasure (n : ℝ)) t := by
      rw [← hmp.map_eq, mgf_id_map (measurable_pi_apply i).aemeasurable]
    rw [hmgf_eq, TauCeti.Probability.mgf_id_expMeasure hn_pos ht]
    field_simp [hn_pos.ne', (sub_pos.mpr ht).ne']
  simp_rw [hcoord]
  simp

/-- Cumulants of the comparison variable $S_n$ (`Moments1.tex`, Section 1.4): for `n ≥ 1` and
`p ≥ 1`, `cumulant (expSumRV n) p (expSumMeasure n) = (p - 1)! / n ^ (p - 1)`. -/
theorem cumulant_expSumRV {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    cumulant (expSumRV n) p (expSumMeasure n) =
      ((p - 1).factorial : ℝ) / (n : ℝ) ^ (p - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have := isProbabilityMeasure_expSumMeasure hn
  set Q : ℂ[X] := (1 - Polynomial.C ((n : ℂ)⁻¹) * Polynomial.X) ^ n
  have hQ0 : Q.eval 0 = 1 := by simp [Q]
  have hmgf : ∀ᶠ t in 𝓝 (0 : ℝ),
      (mgf (expSumRV n) (expSumMeasure n) t : ℂ) =
        (1 : ℂ[X]).eval (t : ℂ) / Q.eval (t : ℂ) := by
    filter_upwards [isOpen_Iio.mem_nhds hn_pos] with t ht
    rw [mgf_expSumRV hn ht]
    simp only [Q, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, one_div]
    push_cast
    rw [inv_pow, div_eq_mul_inv, mul_comm]
  have hQroots : Q.roots = Multiset.replicate n (n : ℂ) := by
    have hfac : (1 : ℂ[X]) - Polynomial.C ((n : ℂ)⁻¹) * Polynomial.X =
        Polynomial.C (-(n : ℂ)⁻¹) * (Polynomial.X - Polynomial.C (n : ℂ)) := by
      have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_sub, ← Polynomial.C_mul, neg_mul, inv_mul_cancel₀ hne, map_neg, map_neg, map_one]
      ring
    have hQeq : Q =
        Polynomial.C ((-(n : ℂ)⁻¹) ^ n) * (Polynomial.X - Polynomial.C (n : ℂ)) ^ n := by
      simp only [Q, hfac, mul_pow, ← map_pow]
    have hc_ne : (-(n : ℂ)⁻¹) ^ n ≠ 0 :=
      pow_ne_zero n (neg_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))))
    rw [hQeq, Polynomial.roots_C_mul _ hc_ne, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
      Multiset.nsmul_singleton]
  have hcum := cumulant_eq_sum_inv_pow_roots_re
    (zero_mem_interior_integrableExpSet_expSumRV hn) (by simp : (1 : ℂ[X]).eval 0 = 1) hQ0 hmgf hp
  rw [hQroots, Polynomial.roots_one] at hcum
  simp only [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul,
    Multiset.empty_eq_zero, Multiset.map_zero, Multiset.sum_zero, Complex.zero_re, sub_zero] at hcum
  rw [hcum]
  have hre : ((n : ℂ) * (n : ℂ)⁻¹ ^ p).re = (n : ℝ) * (n : ℝ)⁻¹ ^ p := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre]
  have hpow : (n : ℝ) ^ p = (n : ℝ) * (n : ℝ) ^ (p - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hp]
  rw [inv_pow, hpow]
  field_simp [hn_pos.ne']

end Papers.arxiv_2602_07563
