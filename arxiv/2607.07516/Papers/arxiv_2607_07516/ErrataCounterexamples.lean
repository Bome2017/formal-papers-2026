module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitan Greenshtein, Ya'acov Ritov,
   "Empirical Bayes Estimation of the Mean of a Function of the Latent Variable with
   Applications to the Treatment of Nonresponse", arXiv:2607.07516v1,
   https://arxiv.org/abs/2607.07516v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07516.CompleteCaseAndUniqueness

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Count

/-!
# Mathematical Counterexamples for Source Discrepancies

Self-contained, compiling counterexamples on canonical measure-theoretic and real-analytic
carriers demonstrating the five mathematical discrepancies documented in
`Papers/arxiv-2607.07516/README.md` for `ConsistentVerII2.tex`.

## Main declarations

- **Section 4.1 log-likelihood display discrepancy**:
  `Papers.«arxiv-2607.07516».erratum_logLik_display_formula_ne`.
- **Section 4.3 subgeometric convergence rate exponent sign**:
  `Papers.«arxiv-2607.07516».erratum_subgeom_rate_exponent_sign`.
- **Section 4.4 pointwise vs. uniform approximation counterexample**:
  `Papers.«arxiv-2607.07516».hTail`, `Papers.«arxiv-2607.07516».hmTail`,
  `Papers.«arxiv-2607.07516».G₀`, `Papers.«arxiv-2607.07516».Gseq`,
  `Papers.«arxiv-2607.07516».erratum_assumption1_pointwise_nonuniform_counterexample`.
- **Section 4.4 zero-truncated binomial & Poisson discrepancies**:
  `Papers.«arxiv-2607.07516».erratum_truncated_binomial_denom_sign`,
  `Papers.«arxiv-2607.07516».erratum_truncated_poisson_target_power`.
- **Section 4.4–4.5 Laguerre integrability (cutoff $\mathbf{1}_{\lambda > \gamma} \lambda^{-1}
  e^{\lambda - \gamma\lambda - \gamma\lambda^2}$) & constrained M-step sum**:
  `Papers.«arxiv-2607.07516».erratum_laguerre_unregularized_not_integrable`,
  `Papers.«arxiv-2607.07516».erratum_truncated_employment_product_vs_quotient`,
  `Papers.«arxiv-2607.07516».erratum_constrained_mstep_unshifted_sum_ne_one`.

## Source correspondence

From `ConsistentVerII2.tex`:
- **Section 4.1** (lines 367–369): $\log(\sum_{i=1}^n \log f_G(Y_i))$ and
  $\log(\sum_{i=1}^n f_G(Y_i))$ vs. $\ell_n(G) = \sum_{i=1}^n \log f_G(Y_i)$.
- **Section 4.3** (Theorem 1, line 461): $n^{1/3} \to \infty$ vs. $(\log n / n)^{1/3} \to 0$.
- **Section 4.4** (Assumption 1 & Theorem 2, lines 554–570; lines 589, 613, 644): pointwise
  approximation $h_m(G) \to \eta(G)$ without uniformity, truncated binomial/Poisson signs and
  target functionals, and square-integrability of the Laguerre expansion target vs. its cutoff
  $\mathbf{1}_{\lambda > \gamma} \lambda^{-1} e^{\lambda - \gamma\lambda - \gamma\lambda^2}$.
- **Section 4.5** (lines 740, 760): unshifted constrained EM M-step denominator vs. shifted M-step
  under an active constraint.

## Formalization notes

All five items formalized here are documented in `Papers/arxiv-2607.07516/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_07516

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Section 4.1: Sample log-likelihood display formula -/

/-- Counterexample for Section 4.1 (lines 367–369): for `n = 2`, `f _ _ = Real.exp 1`,
`G = Measure.dirac ()`, and `Y = id`, the true sample log-likelihood `sampleLogLik f Y G = 2`
differs from both `Real.log (∑ i, Real.log (mixtureDensity f G (Y i))) = Real.log 2` and
`Real.log (∑ i, mixtureDensity f G (Y i)) = 1 + Real.log 2`, and all three values are pairwise
distinct. -/
theorem erratum_logLik_display_formula_ne :
    let f : Unit → Fin 2 → ℝ := fun _ _ ↦ Real.exp 1
    let G : Measure Unit := Measure.dirac ()
    let Y : Fin 2 → Fin 2 := id
    sampleLogLik f Y G = 2 ∧
      Real.log (∑ i : Fin 2, Real.log (mixtureDensity f G (Y i))) = Real.log 2 ∧
      Real.log (∑ i : Fin 2, mixtureDensity f G (Y i)) = 1 + Real.log 2 ∧
      sampleLogLik f Y G ≠ Real.log (∑ i : Fin 2, Real.log (mixtureDensity f G (Y i))) ∧
      sampleLogLik f Y G ≠ Real.log (∑ i : Fin 2, mixtureDensity f G (Y i)) ∧
      Real.log (∑ i : Fin 2, Real.log (mixtureDensity f G (Y i))) ≠
        Real.log (∑ i : Fin 2, mixtureDensity f G (Y i)) := by
  intro f G Y
  have hdens : ∀ i : Fin 2, mixtureDensity f G (Y i) = Real.exp 1 := fun i ↦ by
    simp [f, G, Y]
  have h1 : sampleLogLik f Y G = 2 := by
    simp only [sampleLogLik_apply, hdens, Real.log_exp, Fin.sum_univ_two]
    norm_num
  have h2 : Real.log (∑ i : Fin 2, Real.log (mixtureDensity f G (Y i))) = Real.log 2 := by
    simp only [hdens, Real.log_exp, Fin.sum_univ_two]
    norm_num
  have h3 : Real.log (∑ i : Fin 2, mixtureDensity f G (Y i)) = 1 + Real.log 2 := by
    simp only [hdens, Fin.sum_univ_two, ← two_mul]
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero 1), Real.log_exp]
    ring
  have hlog2_lt : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · rw [h1, h2]; linarith
  · rw [h1, h3]; linarith
  · rw [h2, h3]; linarith

/-! ### 2. Section 4.3 (Theorem 1): Subgeometric convergence rate exponent sign -/

/-- Counterexample for Section 4.3 (Theorem 1, line 461): the printed expression `n^{1/3}`
diverges to `+∞` as `n → ∞`, whereas the sharp subgeometric total-variation convergence rate
`(log n / n)^{1/3}` converges to `0`. -/
theorem erratum_subgeom_rate_exponent_sign :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
  constructor
  · exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 3)).comp
      tendsto_natCast_atTop_atTop
  · have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
    have hrp := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)).tendsto 0
    rw [Real.zero_rpow (by norm_num)] at hrp
    exact hrp.comp hlog

/-! ### 3. Section 4.4 (Assumption 1 & Theorem 2): Pointwise vs. uniform approximation -/

private def tailTerm (p : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else min 1 ((2 : ℝ) ^ j * p j)

private lemma tailTerm_le_one (p : ℕ → ℝ) (j : ℕ) : tailTerm p j ≤ 1 := by
  dsimp only [tailTerm]
  split_ifs
  · exact zero_le_one
  · exact min_le_left _ _

/-- Tail-sensitive functional $\eta(p) = \sup_{j \ge 1} \min(1, 2^j p(j))$ on sequences
`p : ℕ → ℝ`. -/
@[expose] def hTail (p : ℕ → ℝ) : ℝ :=
  ⨆ j : ℕ, if j = 0 then 0 else min 1 ((2 : ℝ) ^ j * p j)

@[simp]
lemma hTail_apply (p : ℕ → ℝ) :
    hTail p = ⨆ j : ℕ, if j = 0 then 0 else min 1 ((2 : ℝ) ^ j * p j) := rfl

/-- Finite-prefix continuous approximation $h_m(v) = \max_{i < m} \mathbf{1}_{i \ge 1}
\min(1, 2^i v_i)$ to `hTail`. -/
@[expose] def hmTail (m : ℕ) (v : Fin m → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin m)).fold max (0 : ℝ) fun i : Fin m ↦
    if (i : ℕ) = 0 then 0 else min 1 ((2 : ℝ) ^ (i : ℕ) * v i)

@[simp]
lemma hmTail_apply (m : ℕ) (v : Fin m → ℝ) :
    hmTail m v = (Finset.univ : Finset (Fin m)).fold max (0 : ℝ) fun i : Fin m ↦
      if (i : ℕ) = 0 then 0 else min 1 ((2 : ℝ) ^ (i : ℕ) * v i) := rfl

/-- Point-mass probability measure $\delta_0$ at `0` on `ℕ`. -/
@[expose] def G₀ : Measure ℕ := Measure.dirac 0

@[simp]
lemma G₀_apply (s : Set ℕ) : G₀ s = Measure.dirac 0 s := rfl

/-- Sequence of two-point probability measures $(1 - 2^{-(n+1)}) \delta_0 + 2^{-(n+1)} \delta_{n+1}$
on `ℕ`. -/
@[expose] def Gseq (n : ℕ) : Measure ℕ :=
  ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ (n + 1)) • Measure.dirac 0 +
    ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) • Measure.dirac (n + 1)

@[simp]
lemma Gseq_apply (n : ℕ) (s : Set ℕ) :
    Gseq n s = ((ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ (n + 1)) • Measure.dirac 0 +
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) • Measure.dirac (n + 1) : Measure ℕ)) s := rfl

private lemma isProbabilityMeasure_Gseq (n : ℕ) : IsProbabilityMeasure (Gseq n) := by
  have hb_nn : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
  have hb_le : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ha_nn : 0 ≤ 1 - (1 / 2 : ℝ) ^ (n + 1) := sub_nonneg.mpr hb_le
  refine ⟨?_⟩
  simp only [Gseq_apply, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add ha_nn hb_nn]
  norm_num

private lemma continuous_hmTail (m : ℕ) : Continuous (hmTail m) := by
  have hterm : ∀ i : Fin m, Continuous fun v : Fin m → ℝ ↦
      if (i : ℕ) = 0 then 0 else min 1 ((2 : ℝ) ^ (i : ℕ) * v i) := fun i ↦ by
    by_cases hi : (i : ℕ) = 0
    · simp only [hi, ↓reduceIte]; exact continuous_const
    · simp only [hi, ↓reduceIte]
      exact continuous_const.min (continuous_const.mul (continuous_apply i))
  change Continuous fun v : Fin m → ℝ ↦
    (Finset.univ : Finset (Fin m)).fold max (0 : ℝ) fun i : Fin m ↦
      if (i : ℕ) = 0 then 0 else min 1 ((2 : ℝ) ^ (i : ℕ) * v i)
  refine Finset.induction_on (Finset.univ : Finset (Fin m)) continuous_const fun a s ha ih ↦ ?_
  have hfold : (fun v : Fin m → ℝ ↦ Finset.fold max (0 : ℝ)
      (fun i : Fin m ↦ if (i : ℕ) = 0 then 0 else min 1 ((2 : ℝ) ^ (i : ℕ) * v i))
      (insert a s)) = fun v : Fin m → ℝ ↦
        max (if (a : ℕ) = 0 then 0 else min 1 ((2 : ℝ) ^ (a : ℕ) * v a))
          (Finset.fold max (0 : ℝ)
            (fun i : Fin m ↦ if (i : ℕ) = 0 then 0 else min 1 ((2 : ℝ) ^ (i : ℕ) * v i)) s) := by
    ext v
    exact Finset.fold_insert ha
  rw [hfold]
  exact (hterm a).max ih

private lemma hTail_bddAbove (p : ℕ → ℝ) : BddAbove (Set.range (tailTerm p)) :=
  ⟨1, by rintro _ ⟨j, rfl⟩; exact tailTerm_le_one p j⟩

private lemma hTail_nonneg (p : ℕ → ℝ) : 0 ≤ hTail p := by
  change 0 ≤ ⨆ j, tailTerm p j
  calc (0 : ℝ) = tailTerm p 0 := rfl
    _ ≤ ⨆ j, tailTerm p j := le_ciSup (hTail_bddAbove p) 0

private lemma hTail_le_one (p : ℕ → ℝ) : hTail p ≤ 1 := by
  change ⨆ j, tailTerm p j ≤ 1
  exact ciSup_le fun j ↦ tailTerm_le_one p j

private lemma tendsto_hmTail_hTail (p : ℕ → ℝ) :
    Tendsto (fun m ↦ hmTail m (fun i : Fin m ↦ p i.1)) atTop (nhds (hTail p)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt : hTail p - ε < ⨆ j : ℕ, tailTerm p j := by
    change hTail p - ε < hTail p; linarith
  rcases exists_lt_of_lt_ciSup hlt with ⟨k, hk⟩
  refine ⟨k + 1, fun m hm ↦ ?_⟩
  have hle_sup : hmTail m (fun i : Fin m ↦ p i.1) ≤ hTail p := by
    simp only [hmTail_apply]
    rw [Finset.fold_max_le]
    refine ⟨hTail_nonneg p, fun i _ ↦ ?_⟩
    exact le_ciSup (hTail_bddAbove p) i.1
  have hge_k : tailTerm p k ≤ hmTail m (fun i : Fin m ↦ p i.1) := by
    have hkm : k < m := Nat.lt_of_succ_le hm
    simp only [hmTail_apply]
    exact (Finset.le_fold_max _).mpr (Or.inr ⟨⟨k, hkm⟩, Finset.mem_univ _, le_rfl⟩)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma G₀_real_singleton (j : ℕ) : G₀.real {j} = if j = 0 then 1 else 0 := by
  simp only [G₀_apply, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton j)]
  by_cases hj : j = 0
  · subst hj; simp
  · have hne : (0 : ℕ) ≠ j := Ne.symm hj
    simp [hj, hne]

private lemma Gseq_real_singleton (n j : ℕ) :
    (Gseq n).real {j} =
      (if j = 0 then 1 - (1 / 2 : ℝ) ^ (n + 1) else 0) +
        (if j = n + 1 then (1 / 2 : ℝ) ^ (n + 1) else 0) := by
  have hb_nn : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
  have hb_le : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ha_nn : 0 ≤ 1 - (1 / 2 : ℝ) ^ (n + 1) := sub_nonneg.mpr hb_le
  simp only [Gseq_apply, measureReal_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha_nn,
    ENNReal.toReal_ofReal hb_nn, Measure.dirac_apply' _ (measurableSet_singleton j)]
  by_cases hj0 : j = 0
  · subst hj0; simp
  · by_cases hjn : j = n + 1
    · subst hjn; simp
    · have hne0 : (0 : ℕ) ≠ j := Ne.symm hj0
      have hnen : n + 1 ≠ j := Ne.symm hjn
      simp [hj0, hjn, hne0, hnen]

/-- Counterexample for Section 4.4 (Assumption 1 & Theorem 2, lines 554–570): `hTail` and `hmTail`
satisfy Assumption 1(ii) pointwise for every probability measure `G'` on `ℕ`, and `Gseq n`
converges finite-dimensionally to `G₀` (`(Gseq n).real {j} → G₀.real {j}` for all `j`), yet
`hTail (fun j ↦ (Gseq n).real {j}) = 1` for every `n` while `hTail (fun j ↦ G₀.real {j}) = 0`. -/
theorem erratum_assumption1_pointwise_nonuniform_counterexample :
    (∀ n, IsProbabilityMeasure (Gseq n)) ∧
      (∀ m, Continuous (hmTail m)) ∧
      (∀ (G' : Measure ℕ) [IsProbabilityMeasure G'],
        Tendsto (fun m ↦ hmTail m (fun i : Fin m ↦ G'.real {i.1})) atTop
          (nhds (hTail (fun j ↦ G'.real {j})))) ∧
      (∀ j : ℕ, Tendsto (fun n ↦ (Gseq n).real {j}) atTop (nhds (G₀.real {j}))) ∧
      hTail (fun j ↦ G₀.real {j}) = 0 ∧
      (∀ n, hTail (fun j ↦ (Gseq n).real {j}) = 1) := by
  refine ⟨isProbabilityMeasure_Gseq, continuous_hmTail, ?_, ?_, ?_, ?_⟩
  · intro G' _
    exact tendsto_hmTail_hTail fun j ↦ G'.real {j}
  · intro j
    by_cases hj : j = 0
    · subst hj
      simp only [Gseq_real_singleton, G₀_real_singleton, ↓reduceIte]
      have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      simpa using tendsto_const_nhds.sub hlim
    · simp only [Gseq_real_singleton, G₀_real_singleton, hj, ↓reduceIte, zero_add]
      refine tendsto_atTop_of_eventually_const (i₀ := j) fun n hn ↦ ?_
      have hne : j ≠ n + 1 := by omega
      simp [hne]
  · apply le_antisymm _ (hTail_nonneg _)
    change ⨆ j : ℕ, tailTerm (fun k ↦ G₀.real {k}) j ≤ 0
    refine ciSup_le fun j ↦ ?_
    dsimp only [tailTerm]
    by_cases hj : j = 0
    · simp [hj]
    · simp [hj, G₀_real_singleton]
  · intro n
    apply le_antisymm (hTail_le_one _)
    have hterm_n1 : tailTerm (fun j ↦ (Gseq n).real {j}) (n + 1) = 1 := by
      dsimp only [tailTerm]
      have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
      simp only [hne, ↓reduceIte, Gseq_real_singleton, zero_add]
      have hprod : (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) = 1 := by
        rw [← mul_pow]; norm_num
      rw [hprod, min_self]
    calc (1 : ℝ) = tailTerm (fun j ↦ (Gseq n).real {j}) (n + 1) := hterm_n1.symm
      _ ≤ ⨆ j : ℕ, tailTerm (fun k ↦ (Gseq n).real {k}) j :=
        le_ciSup (hTail_bddAbove _) (n + 1)

/-! ### 4. Section 4.4: Zero-truncated binomial & Poisson discrepancies -/

/-- Counterexample for Section 4.4 (line 589): for `K = 2` and `p = 1 / 2`, the zero-truncated
binomial denominator `1 - (1 - p)^K` equals `3 / 4`, whereas the alternating binomial sum
`∑ m ∈ Finset.Icc 1 K, (-1)^m * choose K m * p^m` equals `-(3 / 4)` (opposite sign). -/
theorem erratum_truncated_binomial_denom_sign :
    let K : ℕ := 2
    let p : ℝ := 1 / 2
    1 - (1 - p) ^ K = 3 / 4 ∧
      (∑ m ∈ Finset.Icc 1 K, (-1 : ℝ) ^ m * (Nat.choose K m : ℝ) * p ^ m) = -(3 / 4) ∧
      1 - (1 - p) ^ K ≠ ∑ m ∈ Finset.Icc 1 K, (-1 : ℝ) ^ m * (Nat.choose K m : ℝ) * p ^ m := by
  intro K p
  have h1 : 1 - (1 - p) ^ K = 3 / 4 := by norm_num [K, p]
  have h2 : (∑ m ∈ Finset.Icc 1 K, (-1 : ℝ) ^ m * (Nat.choose K m : ℝ) * p ^ m) = -(3 / 4) := by
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    simp only [K, p, hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-- Counterexample for Section 4.4 (line 613): for the probability measure `G = Measure.dirac 2`
supported on `(1, ∞)`, the zero-truncated Poisson target functional
`(∫ λ, λ⁻¹ * exp(-λ) ∂G) / (1 - ∫ λ, exp(-λ) ∂G)` differs from the printed expression
`(∫ λ, exp(-λ) ∂G) / (1 - ∫ λ, exp(-λ) ∂G)`, and any polynomial sequence approximating
`λ ↦ λ⁻¹ * exp(-λ)` at `λ = 2` produces linear combinations of the zero-truncated Poisson moments
that converge to the `λ⁻¹ * exp(-λ)` functional rather than the `exp(-λ)` functional. -/
theorem erratum_truncated_poisson_target_power :
    let G : Measure ℝ := Measure.dirac (2 : ℝ)
    IsProbabilityMeasure G ∧
      G (Set.Ioi (1 : ℝ))ᶜ = 0 ∧
      (∫ lam, lam⁻¹ * Real.exp (-lam) ∂G) / (1 - ∫ lam, Real.exp (-lam) ∂G) ≠
        (∫ lam, Real.exp (-lam) ∂G) / (1 - ∫ lam, Real.exp (-lam) ∂G) ∧
      ∀ (M : ℕ → ℕ) (α : ℕ → ℕ → ℝ),
        Tendsto (fun r : ℕ ↦
          |(∑ j ∈ Finset.Icc 1 (M r), α r j * (2 : ℝ) ^ j - (2 : ℝ)⁻¹) * Real.exp (-2)|)
          atTop (𝓝 0) →
        Tendsto (fun r : ℕ ↦
          ∑ j ∈ Finset.Icc 1 (M r), α r j *
            ((∫ lam, lam ^ j * Real.exp (-lam) ∂G) / (1 - ∫ lam, Real.exp (-lam) ∂G)))
          atTop (𝓝 ((∫ lam, lam⁻¹ * Real.exp (-lam) ∂G) / (1 - ∫ lam, Real.exp (-lam) ∂G))) := by
  intro G
  have hD_pos : 0 < 1 - Real.exp (-2) := by
    have hlt : Real.exp (-2) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    rw [Real.exp_zero] at hlt
    linarith
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · simp [G]
  · simp only [G, integral_dirac]
    intro h
    have h1 : (2 : ℝ)⁻¹ * Real.exp (-2) = Real.exp (-2) := by
      have := congrArg (· * (1 - Real.exp (-2))) h
      rwa [div_mul_cancel₀ _ hD_pos.ne', div_mul_cancel₀ _ hD_pos.ne'] at this
    have h2 : (2 : ℝ)⁻¹ = 1 := mul_right_cancel₀ (Real.exp_ne_zero (-2)) (h1.trans (one_mul _).symm)
    norm_num at h2
  · intro M α hα
    simp only [G, integral_dirac]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun r : ℕ ↦
        |(∑ j ∈ Finset.Icc 1 (M r), α r j * (2 : ℝ) ^ j - (2 : ℝ)⁻¹) * Real.exp (-2)| /
          (1 - Real.exp (-2))) atTop (𝓝 0) := by
      simpa using hα.div_const (1 - Real.exp (-2))
    refine hlim.congr fun r ↦ ?_
    have hsum :
        (∑ j ∈ Finset.Icc 1 (M r), α r j * ((2 : ℝ) ^ j * Real.exp (-2) / (1 - Real.exp (-2)))) =
          ((∑ j ∈ Finset.Icc 1 (M r), α r j * (2 : ℝ) ^ j) * Real.exp (-2)) /
            (1 - Real.exp (-2)) := by
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [Real.norm_eq_abs, hsum, ← sub_div, ← sub_mul, abs_div, abs_of_pos hD_pos]

/-! ### 5. Section 4.4–4.5: Laguerre integrability & constrained M-step sum -/

/-- Counterexample for Section 4.4 (Example 8, line 644): for any `γ > 0`, the unregularized
Laguerre target `λ ↦ (λ⁻¹ * exp(λ - γ λ - γ λ²))² * exp(-λ)` fails to be integrable on `(0, ∞)`
due to the `λ⁻²` singularity at `0`, whereas the faithful cutoff function
`λ ↦ if γ < λ then λ⁻¹ * exp(λ - γ λ - γ λ²) else 0` is nonnegative and bounded above by
`γ⁻¹ * exp((1 - γ)² / (4 γ))` on all of `ℝ`. -/
theorem erratum_laguerre_unregularized_not_integrable {γ : ℝ} (hγ : 0 < γ) :
    ¬ IntegrableOn
        (fun lam : ℝ ↦ (lam⁻¹ * Real.exp (lam - γ * lam - γ * lam ^ 2)) ^ 2 * Real.exp (-lam))
        (Set.Ioi (0 : ℝ)) ∧
      ∀ lam : ℝ,
        0 ≤ (if γ < lam then lam⁻¹ * Real.exp (lam - γ * lam - γ * lam ^ 2) else 0) ∧
          (if γ < lam then lam⁻¹ * Real.exp (lam - γ * lam - γ * lam ^ 2) else 0) ≤
            γ⁻¹ * Real.exp ((1 - γ) ^ 2 / (4 * γ)) := by
  constructor
  · intro hint
    have hint_Ioc : IntegrableOn
        (fun lam : ℝ ↦ (lam⁻¹ * Real.exp (lam - γ * lam - γ * lam ^ 2)) ^ 2 * Real.exp (-lam))
        (Set.Ioc (0 : ℝ) 1) := hint.mono_set Set.Ioc_subset_Ioi_self
    let c : ℝ := (Real.exp (-2 * γ)) ^ 2 * Real.exp (-1)
    have hc_pos : 0 < c := by positivity
    have h_rpow_eq : ∀ lam : ℝ, 0 ≤ lam → lam ^ (-2 : ℝ) = (lam⁻¹) ^ 2 := fun lam hl ↦ by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hl, Real.rpow_natCast, inv_pow]
    have h_not_Ioi : ¬ IntegrableOn (fun lam : ℝ ↦ (lam⁻¹) ^ 2) (Set.Ioi (0 : ℝ)) := by
      intro h0
      have h0' : IntegrableOn (fun lam : ℝ ↦ lam ^ (-2 : ℝ)) (Set.Ioi (0 : ℝ)) :=
        h0.congr_fun (fun lam hl ↦ (h_rpow_eq lam hl.le).symm) measurableSet_Ioi
      exact not_integrableOn_Ioi_rpow (-2) h0'
    have h_Ioi1 : IntegrableOn (fun lam : ℝ ↦ (lam⁻¹) ^ 2) (Set.Ioi (1 : ℝ)) := by
      have h1 : IntegrableOn (fun lam : ℝ ↦ lam ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
        (integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by norm_num)
      exact h1.congr_fun (fun lam hl ↦ h_rpow_eq lam (zero_le_one.trans hl.le)) measurableSet_Ioi
    have hnot_inv2 : ¬ IntegrableOn (fun lam : ℝ ↦ (lam⁻¹) ^ 2) (Set.Ioc (0 : ℝ) 1) := by
      intro hIoc
      have h0 : IntegrableOn (fun lam : ℝ ↦ (lam⁻¹) ^ 2) (Set.Ioi (0 : ℝ)) := by
        rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
        exact hIoc.union h_Ioi1
      exact h_not_Ioi h0
    have hnot_cinv2 : ¬ IntegrableOn (fun lam : ℝ ↦ c * (lam⁻¹) ^ 2) (Set.Ioc (0 : ℝ) 1) := by
      intro hcinv
      have hinv : IntegrableOn (fun lam : ℝ ↦ (lam⁻¹) ^ 2) (Set.Ioc (0 : ℝ) 1) :=
        IntegrableOn.congr_fun (hcinv.const_mul c⁻¹)
          (fun lam _ ↦ by field_simp [hc_pos.ne']) measurableSet_Ioc
      exact hnot_inv2 hinv
    have hcinv2_int : IntegrableOn (fun lam : ℝ ↦ c * (lam⁻¹) ^ 2) (Set.Ioc (0 : ℝ) 1) := by
      refine hint_Ioc.mono' (measurable_const.mul (measurable_inv.pow_const 2)).aestronglyMeasurable
        ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine ae_of_all _ fun lam hlam ↦ ?_
      rcases hlam with ⟨hl0, hl1⟩
      have hexp1 : Real.exp (-2 * γ) ≤ Real.exp (lam - γ * lam - γ * lam ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : lam ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have hexp2 : Real.exp (-1) ≤ Real.exp (-lam) := Real.exp_le_exp.mpr (by linarith)
      have hsq_exp : (Real.exp (-2 * γ)) ^ 2 ≤
          (Real.exp (lam - γ * lam - γ * lam ^ 2)) ^ 2 := by
        nlinarith [Real.exp_pos (-2 * γ)]
      rw [Real.norm_of_nonneg (mul_nonneg hc_pos.le (sq_nonneg _))]
      calc c * (lam⁻¹) ^ 2
          = (Real.exp (-2 * γ)) ^ 2 * Real.exp (-1) * (lam⁻¹) ^ 2 := rfl
        _ ≤ (Real.exp (lam - γ * lam - γ * lam ^ 2)) ^ 2 * Real.exp (-lam) * (lam⁻¹) ^ 2 := by
            gcongr
        _ = (lam⁻¹ * Real.exp (lam - γ * lam - γ * lam ^ 2)) ^ 2 * Real.exp (-lam) := by ring
    exact hnot_cinv2 hcinv2_int
  · intro lam
    split_ifs with h
    · have hlam_pos : 0 < lam := hγ.trans h
      refine ⟨by positivity, ?_⟩
      have hinv : lam⁻¹ ≤ γ⁻¹ := (inv_le_inv₀ hlam_pos hγ).mpr h.le
      have hexp_arg : lam - γ * lam - γ * lam ^ 2 ≤ (1 - γ) ^ 2 / (4 * γ) := by
        have hsq : 0 ≤ ((1 - γ) - 2 * γ * lam) ^ 2 / (4 * γ) := by positivity
        have hident :
            (1 - γ) ^ 2 / (4 * γ) - (lam - γ * lam - γ * lam ^ 2) =
              ((1 - γ) - 2 * γ * lam) ^ 2 / (4 * γ) := by
          field_simp [hγ.ne']
          ring
        linarith
      have hexp :
          Real.exp (lam - γ * lam - γ * lam ^ 2) ≤ Real.exp ((1 - γ) ^ 2 / (4 * γ)) :=
        Real.exp_le_exp.mpr hexp_arg
      exact mul_le_mul hinv hexp (Real.exp_pos _).le (inv_nonneg.mpr hγ.le)
    · exact ⟨le_rfl, by positivity⟩

/-- Counterexample for Section 4.4 (Example 9, line 683): for every `ηG ≠ 0` and `p₀ ∈ (0, 1)`,
the printed product `(ηG / (1 - p₀)) * (1 + p₀ / (1 - p₀))` never equals `ηG`, whereas the
repaired quotient `(ηG / (1 - p₀)) / (1 + p₀ / (1 - p₀))` equals `ηG`. -/
theorem erratum_truncated_employment_product_vs_quotient {ηG p₀ : ℝ}
    (hη : ηG ≠ 0) (hp₀_pos : 0 < p₀) (hp₀_lt : p₀ < 1) :
    (ηG / (1 - p₀)) * (1 + p₀ / (1 - p₀)) ≠ ηG ∧
      (ηG / (1 - p₀)) / (1 + p₀ / (1 - p₀)) = ηG := by
  have h1p : 0 < 1 - p₀ := sub_pos.mpr hp₀_lt
  have hfac : 1 + p₀ / (1 - p₀) = 1 / (1 - p₀) := by
    field_simp [h1p.ne']
    ring
  constructor
  · intro h
    rw [hfac] at h
    have hmul : ηG / (1 - p₀) ^ 2 = ηG := by
      rw [div_mul_div_comm, mul_one, ← sq] at h
      exact h
    have hsq : (1 - p₀) ^ 2 = 1 := by
      have := (div_eq_iff (pow_ne_zero 2 h1p.ne')).mp hmul
      exact mul_left_cancel₀ hη (by linarith)
    nlinarith
  · rw [hfac]
    field_simp [h1p.ne']

/-- Counterexample for Section 4.5 (lines 740, 760): for `m = 2`, `M = ![1, 1]`, `n = 2`,
`η = ![0, 1]`, and the active constraint `v = 1 / 4`, no real multiplier `γ` allows the unshifted
formula `g_a = M_a / (n + γ η_a)` to satisfy both normalization `∑ a, g_a = 1` and the constraint
`∑ a, η_a g_a = v`, whereas the shifted formula `g_a = M_a / (n + γ (η_a - v))` satisfies both at
`γ = 8 / 3` (yielding `g = ![3 / 4, 1 / 4]`). -/
theorem erratum_constrained_mstep_unshifted_sum_ne_one :
    let M : Fin 2 → ℝ := ![1, 1]
    let n : ℕ := 2
    let η : Fin 2 → ℝ := ![0, 1]
    let v : ℝ := 1 / 4
    (∀ γ : ℝ, ¬ ((∑ a : Fin 2, M a / ((n : ℝ) + γ * η a)) = 1 ∧
        (∑ a : Fin 2, η a * (M a / ((n : ℝ) + γ * η a))) = v)) ∧
      let γ : ℝ := 8 / 3
      let g : Fin 2 → ℝ := fun a ↦ M a / ((n : ℝ) + γ * (η a - v))
      (∑ a : Fin 2, g a) = 1 ∧ (∑ a : Fin 2, η a * g a) = v := by
  intro M n η v
  refine ⟨?_, ?_, ?_⟩
  · intro γ ⟨hsum, hcon⟩
    simp only [M, n, η, v, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Nat.cast_ofNat, mul_zero, add_zero, zero_mul, one_mul] at hsum hcon
    linarith
  · simp only [M, n, η, v, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  · simp only [M, n, η, v, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num

end Papers.arxiv_2607_07516
