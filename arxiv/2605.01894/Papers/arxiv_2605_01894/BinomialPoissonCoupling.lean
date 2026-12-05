module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rinaldo B. Schinazi, "Poisson approximation
   by coupling", arXiv:2605.01894, https://arxiv.org/abs/2605.01894. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01894.BernoulliPoissonCoupling
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Multi-Trial Coupling of Binomial and Poisson Random Variables

Formalizes Section 3 of Rinaldo B. Schinazi, *Poisson approximation by coupling*
(`arXiv:2605.01894`). Given `n` independent uniform random variables `(U_i)_{i < n}` on `(0, 1)`
and `p ∈ (0, 1)`, applying the single-trial quantile coupling coordinatewise yields i.i.d.
sequences `(B_i)_{i < n}` of `Bernoulli(p)` variables and `(L_i)_{i < n}` of `Poisson(p)`
variables whose sums `B = ∑ i, B_i` and `L = ∑ i, L_i` have distributions `Binomial(n, p)` and
`Poisson(n p)` respectively, satisfying `𝔼 |L - B| ≤ n p ^ 2`.

## Main definitions

- `Papers.arxiv_2605_01894.iidUniformMeasure`: `n`-fold product of `unitUniformMeasure` on
  `Fin n → ℝ`.
- `Papers.arxiv_2605_01894.coupledBernoulliSeq`: sequence `(B_i)_{i < n}` of coupled
  `Bernoulli(p)` random variables.
- `Papers.arxiv_2605_01894.coupledPoissonSeq`: sequence `(L_i)_{i < n}` of coupled
  `Poisson(p)` random variables.
- `Papers.arxiv_2605_01894.coupledBinomialSum`: sum `∑ i : Fin n, B_i`.
- `Papers.arxiv_2605_01894.coupledPoissonSum`: sum `∑ i : Fin n, L_i`.

## Main results

- `Papers.arxiv_2605_01894.iIndepFun_coupledBernoulliSeq`: mutual independence of `(B_i)`.
- `Papers.arxiv_2605_01894.iIndepFun_coupledPoissonSeq`: mutual independence of `(L_i)`.
- `Papers.arxiv_2605_01894.hasLaw_coupledBinomialSum`: `coupledBinomialSum n p` has law
  `Bin(n, p)` under `iidUniformMeasure n`.
- `Papers.arxiv_2605_01894.hasLaw_coupledPoissonSum`: `coupledPoissonSum n p` has law
  `Po(n • p)` under `iidUniformMeasure n`.
- `Papers.arxiv_2605_01894.integral_abs_coupledPoissonSum_sub_coupledBinomialSum_le`:
  multi-trial `L¹` coupling bound `𝔼 |L - B| ≤ n p ^ 2`.

## Source correspondence

- Section 3 (`arXiv:2605.01894`, `main.tex`, lines 109–122).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal Nat unitInterval

namespace Papers.arxiv_2605_01894

/-! ### Product Space of i.i.d. Uniform Random Variables -/

/-- The `n`-fold product of `unitUniformMeasure` on `Fin n → ℝ`. -/
@[expose] noncomputable def iidUniformMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ unitUniformMeasure)

lemma iidUniformMeasure_def (n : ℕ) :
    iidUniformMeasure n = Measure.pi (fun _ : Fin n ↦ unitUniformMeasure) := rfl

instance isProbabilityMeasure_iidUniformMeasure (n : ℕ) :
    IsProbabilityMeasure (iidUniformMeasure n) := by
  rw [iidUniformMeasure]
  infer_instance

/-- The `i`-th coupled `Bernoulli(p)` random variable on `Fin n → ℝ`. -/
@[expose] noncomputable def coupledBernoulliSeq (n : ℕ) (p : ℝ) (i : Fin n) (ω : Fin n → ℝ) : ℕ :=
  coupledBernoulli p (ω i)

lemma coupledBernoulliSeq_def (n : ℕ) (p : ℝ) (i : Fin n) (ω : Fin n → ℝ) :
    coupledBernoulliSeq n p i ω = coupledBernoulli p (ω i) := rfl

@[fun_prop]
theorem measurable_coupledBernoulliSeq (n : ℕ) (p : ℝ) (i : Fin n) :
    Measurable (coupledBernoulliSeq n p i) :=
  (measurable_coupledBernoulli p).comp (measurable_pi_apply i)

/-- The `i`-th coupled `Poisson(p)` random variable on `Fin n → ℝ`. -/
@[expose] noncomputable def coupledPoissonSeq (n : ℕ) (p : ℝ) (i : Fin n) (ω : Fin n → ℝ) : ℕ :=
  coupledPoisson p (ω i)

lemma coupledPoissonSeq_def (n : ℕ) (p : ℝ) (i : Fin n) (ω : Fin n → ℝ) :
    coupledPoissonSeq n p i ω = coupledPoisson p (ω i) := rfl

@[fun_prop]
theorem measurable_coupledPoissonSeq (n : ℕ) (p : ℝ) (i : Fin n) :
    Measurable (coupledPoissonSeq n p i) :=
  (measurable_coupledPoisson p).comp (measurable_pi_apply i)

/-- Sum `B = ∑_{i < n} B_i` of the coupled Bernoulli sequence. -/
@[expose] noncomputable def coupledBinomialSum (n : ℕ) (p : ℝ) (ω : Fin n → ℝ) : ℕ :=
  ∑ i : Fin n, coupledBernoulliSeq n p i ω

lemma coupledBinomialSum_def (n : ℕ) (p : ℝ) (ω : Fin n → ℝ) :
    coupledBinomialSum n p ω = ∑ i : Fin n, coupledBernoulliSeq n p i ω := rfl

@[fun_prop]
theorem measurable_coupledBinomialSum (n : ℕ) (p : ℝ) :
    Measurable (coupledBinomialSum n p) :=
  Finset.measurable_sum Finset.univ fun i _ ↦ measurable_coupledBernoulliSeq n p i

/-- Sum `L = ∑_{i < n} L_i` of the coupled Poisson sequence. -/
@[expose] noncomputable def coupledPoissonSum (n : ℕ) (p : ℝ) (ω : Fin n → ℝ) : ℕ :=
  ∑ i : Fin n, coupledPoissonSeq n p i ω

lemma coupledPoissonSum_def (n : ℕ) (p : ℝ) (ω : Fin n → ℝ) :
    coupledPoissonSum n p ω = ∑ i : Fin n, coupledPoissonSeq n p i ω := rfl

@[fun_prop]
theorem measurable_coupledPoissonSum (n : ℕ) (p : ℝ) :
    Measurable (coupledPoissonSum n p) :=
  Finset.measurable_sum Finset.univ fun i _ ↦ measurable_coupledPoissonSeq n p i

/-! ### Mutual Independence and Coordinate Marginal Laws -/

/-- The sequence `(B_i)_{i < n}` is mutually independent under `iidUniformMeasure n`. -/
theorem iIndepFun_coupledBernoulliSeq (n : ℕ) (p : ℝ) :
    iIndepFun (coupledBernoulliSeq n p) (iidUniformMeasure n) :=
  iIndepFun_pi fun _ ↦ (measurable_coupledBernoulli p).aemeasurable

/-- The sequence `(L_i)_{i < n}` is mutually independent under `iidUniformMeasure n`. -/
theorem iIndepFun_coupledPoissonSeq (n : ℕ) (p : ℝ) :
    iIndepFun (coupledPoissonSeq n p) (iidUniformMeasure n) :=
  iIndepFun_pi fun _ ↦ (measurable_coupledPoisson p).aemeasurable

/-- Each coordinate `B_i` has law `Ber(1, 0, p)` under `iidUniformMeasure n`. -/
theorem hasLaw_coupledBernoulliSeq {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (n : ℕ) (i : Fin n) :
    HasLaw (coupledBernoulliSeq n p i) (ProbabilityTheory.bernoulliMeasure 1 0 p)
      (iidUniformMeasure n) := by
  have heval : MeasurePreserving (Function.eval i) (iidUniformMeasure n) unitUniformMeasure :=
    measurePreserving_eval (fun _ : Fin n ↦ unitUniformMeasure) i
  refine ⟨(measurable_coupledBernoulliSeq n p i).aemeasurable, ?_⟩
  have hcomp : coupledBernoulliSeq n p i = coupledBernoulli p ∘ Function.eval i := rfl
  rw [hcomp, ← Measure.map_map (measurable_coupledBernoulli p) (measurable_pi_apply i),
    heval.map_eq, (hasLaw_coupledBernoulli hp0 hp1).map_eq]

/-- Each coordinate `L_i` has law `Po(p)` under `iidUniformMeasure n`. -/
theorem hasLaw_coupledPoissonSeq {p : ℝ≥0} (hp0 : 0 < p) (n : ℕ) (i : Fin n) :
    HasLaw (coupledPoissonSeq n p i) (ProbabilityTheory.poissonMeasure p)
      (iidUniformMeasure n) := by
  have heval : MeasurePreserving (Function.eval i) (iidUniformMeasure n) unitUniformMeasure :=
    measurePreserving_eval (fun _ : Fin n ↦ unitUniformMeasure) i
  refine ⟨(measurable_coupledPoissonSeq n p i).aemeasurable, ?_⟩
  have hcomp : coupledPoissonSeq n p i = coupledPoisson p ∘ Function.eval i := rfl
  rw [hcomp, ← Measure.map_map (measurable_coupledPoisson p) (measurable_pi_apply i),
    heval.map_eq, (hasLaw_coupledPoisson hp0).map_eq]

/-! ### Distributions of Sums of Independent Bernoulli and Poisson Variables -/

/-- Convolution of `Bin(k, p)` with `Ber(1, 0, p)` equals `Bin(k + 1, p)`. -/
theorem binomial_conv_bernoulliMeasure (k : ℕ) (p : unitInterval) :
    ProbabilityTheory.binomial k p ∗ ProbabilityTheory.bernoulliMeasure 1 0 p =
      ProbabilityTheory.binomial (k + 1) p := by
  refine Measure.ext_of_singleton fun m ↦ ?_
  rw [Measure.conv,
    Measure.map_apply (f := fun x : ℕ × ℕ ↦ x.1 + x.2)
      (measurable_fst.add measurable_snd) (measurableSet_singleton m),
    Measure.prod_apply_symm (s := (fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {m})
      ((measurable_fst.add measurable_snd) (measurableSet_singleton m)),
    bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
  cases m with
  | zero =>
    have hpre1 : (fun x : ℕ ↦ (x, (1 : ℕ))) ⁻¹'
        ((fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {0}) = ∅ := by
      ext x; simp
    have hpre0 : (fun x : ℕ ↦ (x, (0 : ℕ))) ⁻¹'
        ((fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {0}) = {0} := by
      ext x; simp
    rw [hpre1, hpre0, measure_empty, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
      mul_zero, zero_add, binomial_singleton, binomial_singleton, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp [pow_succ']
  | succ j =>
    have hpre1 : (fun x : ℕ ↦ (x, (1 : ℕ))) ⁻¹'
        ((fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {j + 1}) = {j} := by
      ext x; simp
    have hpre0 : (fun x : ℕ ↦ (x, (0 : ℕ))) ⁻¹'
        ((fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {j + 1}) = {j + 1} := by
      ext x; simp
    rw [hpre1, hpre0, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
      binomial_singleton, binomial_singleton, binomial_singleton, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    rw [← ENNReal.ofReal_add (mul_nonneg p.2.1 binomial_nonneg)
        (mul_nonneg (sub_nonneg.mpr p.2.2) binomial_nonneg)]
    congr 1
    by_cases hjk : j + 1 ≤ k
    · have hsub : k - (j + 1) + 1 = k - j := by omega
      rw [Nat.choose_succ_succ]
      push_cast
      rw [pow_succ (p : ℝ) j, ← hsub, pow_succ (1 - (p : ℝ)) (k - (j + 1))]
      ring
    · have hklt : k < j + 1 := not_le.mp hjk
      have hch1 : k.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt hklt
      by_cases hjk' : j = k
      · subst hjk'
        simp [pow_succ']
      · have hklt' : k < j := by omega
        have hch0 : k.choose j = 0 := Nat.choose_eq_zero_of_lt hklt'
        have hch2 : (k + 1).choose (j + 1) = 0 :=
          Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hklt')
        simp [hch0, hch1, hch2]

/-- The sum of independent `Bin(k, p)` and `Ber(1, 0, p)` random variables has law
`Bin(k + 1, p)`. -/
theorem IndepFun.hasLaw_add_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {k : ℕ} {p : unitInterval} {X Y : Ω → ℕ}
    (hXY : IndepFun X Y P) (hX : HasLaw X (ProbabilityTheory.binomial k p) P)
    (hY : HasLaw Y (ProbabilityTheory.bernoulliMeasure 1 0 p) P) :
    HasLaw (X + Y) (ProbabilityTheory.binomial (k + 1) p) P := by
  rw [← binomial_conv_bernoulliMeasure]
  exact hXY.hasLaw_add hX hY

/-- `coupledBinomialSum n p` follows `Bin(n, p)` under `iidUniformMeasure n`. -/
theorem hasLaw_coupledBinomialSum {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (n : ℕ) :
    HasLaw (coupledBinomialSum n p) (ProbabilityTheory.binomial n p) (iidUniformMeasure n) := by
  classical
  suffices h : ∀ s : Finset (Fin n),
      HasLaw (∑ j ∈ s, coupledBernoulliSeq n p j)
        (ProbabilityTheory.binomial s.card p) (iidUniformMeasure n) by
    convert h Finset.univ using 2
    · ext ω
      simp [coupledBinomialSum]
    · simp
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, binomial_zero]
    refine ⟨aemeasurable_const, ?_⟩
    change Measure.map (fun _ ↦ (0 : ℕ)) (iidUniformMeasure n) = Measure.dirac 0
    rw [Measure.map_const]
    simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, add_comm, Finset.card_insert_of_notMem hi]
    have hind : IndepFun (∑ j ∈ s, coupledBernoulliSeq n p j)
        (coupledBernoulliSeq n p i) (iidUniformMeasure n) :=
      (iIndepFun_coupledBernoulliSeq n p).indepFun_finsetSum_of_notMem
        (measurable_coupledBernoulliSeq n p) hi
    exact IndepFun.hasLaw_add_binomial hind ih (hasLaw_coupledBernoulliSeq hp0 hp1 n i)

private lemma poissonMeasure_zero :
    ProbabilityTheory.poissonMeasure 0 = Measure.dirac 0 := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [poissonMeasure_singleton]
  cases k with
  | zero => simp
  | succ m => simp

/-- `coupledPoissonSum n p` follows `Po(n • p)` under `iidUniformMeasure n`. -/
theorem hasLaw_coupledPoissonSum {p : ℝ≥0} (hp0 : 0 < p) (n : ℕ) :
    HasLaw (coupledPoissonSum n p) (ProbabilityTheory.poissonMeasure (n • p))
      (iidUniformMeasure n) := by
  classical
  suffices h : ∀ s : Finset (Fin n),
      HasLaw (∑ j ∈ s, coupledPoissonSeq n p j)
        (ProbabilityTheory.poissonMeasure (s.card • p)) (iidUniformMeasure n) by
    convert h Finset.univ using 2
    · ext ω
      simp [coupledPoissonSum]
    · simp
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, zero_nsmul, poissonMeasure_zero]
    refine ⟨aemeasurable_const, ?_⟩
    change Measure.map (fun _ ↦ (0 : ℕ)) (iidUniformMeasure n) = Measure.dirac 0
    rw [Measure.map_const]
    simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, add_comm, Finset.card_insert_of_notMem hi, succ_nsmul]
    have hind : IndepFun (∑ j ∈ s, coupledPoissonSeq n p j)
        (coupledPoissonSeq n p i) (iidUniformMeasure n) :=
      (iIndepFun_coupledPoissonSeq n p).indepFun_finsetSum_of_notMem
        (measurable_coupledPoissonSeq n p) hi
    exact IndepFun.hasLaw_add_poissonMeasure hind ih (hasLaw_coupledPoissonSeq hp0 n i)

/-! ### Multi-Trial `L¹` Coupling Bound -/

/-- Integrability of `|L - B|` on `(Fin n → ℝ, iidUniformMeasure n)`. -/
theorem integrable_abs_coupledPoissonSum_sub_coupledBinomialSum {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (n : ℕ) :
    Integrable
      (fun ω ↦ |(coupledPoissonSum n (p : ℝ) ω : ℝ) - (coupledBinomialSum n (p : ℝ) ω : ℝ)|)
      (iidUniformMeasure n) := by
  let pNN : ℝ≥0 := unitInterval.toNNReal p
  have hpNN : 0 < pNN := hp0
  let d : ℝ → ℝ := fun u ↦ |(coupledPoisson (p : ℝ) u : ℝ) - (coupledBernoulli (p : ℝ) u : ℝ)|
  have hd_meas : Measurable d := by
    have h1 : Measurable (fun u ↦ (coupledPoisson (p : ℝ) u : ℝ)) :=
      Measurable.of_discrete.comp (measurable_coupledPoisson (p : ℝ))
    have h2 : Measurable (fun u ↦ (coupledBernoulli (p : ℝ) u : ℝ)) :=
      Measurable.of_discrete.comp (measurable_coupledBernoulli (p : ℝ))
    simpa only [d, ← Real.norm_eq_abs] using (h1.fun_sub h2).norm
  have hd_int : Integrable d unitUniformMeasure :=
    ((integrable_coe_coupledPoisson (p := pNN) hpNN).sub
      (integrable_coe_coupledBernoulli (p : ℝ))).abs
  have hcoord_int : ∀ i : Fin n, Integrable (fun ω ↦ d (ω i)) (iidUniformMeasure n) := by
    intro i
    have heval : MeasurePreserving (Function.eval i) (iidUniformMeasure n) unitUniformMeasure :=
      measurePreserving_eval (fun _ : Fin n ↦ unitUniformMeasure) i
    have hcomp : (fun ω : Fin n → ℝ ↦ d (ω i)) = d ∘ Function.eval i := rfl
    rw [hcomp, ← integrable_map_measure hd_meas.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable, heval.map_eq]
    exact hd_int
  have hsum_int : ∀ s : Finset (Fin n),
      Integrable (fun ω ↦ ∑ i ∈ s, d (ω i)) (iidUniformMeasure n) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hcoord_int i).fun_add ih
  have h1 : Measurable (fun ω ↦ (coupledPoissonSum n (p : ℝ) ω : ℝ)) :=
    Measurable.of_discrete.comp (measurable_coupledPoissonSum n (p : ℝ))
  have h2 : Measurable (fun ω ↦ (coupledBinomialSum n (p : ℝ) ω : ℝ)) :=
    Measurable.of_discrete.comp (measurable_coupledBinomialSum n (p : ℝ))
  have hmeas_sum : Measurable
      (fun ω ↦ |(coupledPoissonSum n (p : ℝ) ω : ℝ) - (coupledBinomialSum n (p : ℝ) ω : ℝ)|) := by
    simpa only [← Real.norm_eq_abs] using (h1.fun_sub h2).norm
  refine (hsum_int Finset.univ).mono' hmeas_sum.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs, coupledPoissonSum, coupledBinomialSum,
    Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Section 3 `L¹` bound of `arXiv:2605.01894`:
`𝔼 |L - B| ≤ n p ^ 2` for `L = ∑_{i < n} L_i` and `B = ∑_{i < n} B_i`. -/
theorem integral_abs_coupledPoissonSum_sub_coupledBinomialSum_le {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (n : ℕ) :
    ∫ ω, |(coupledPoissonSum n (p : ℝ) ω : ℝ) - (coupledBinomialSum n (p : ℝ) ω : ℝ)|
      ∂(iidUniformMeasure n) ≤ (n : ℝ) * (p : ℝ) ^ 2 := by
  let pNN : ℝ≥0 := unitInterval.toNNReal p
  have hpNN : 0 < pNN := hp0
  let d : ℝ → ℝ := fun u ↦ |(coupledPoisson (p : ℝ) u : ℝ) - (coupledBernoulli (p : ℝ) u : ℝ)|
  have hd_meas : Measurable d := by
    have h1 : Measurable (fun u ↦ (coupledPoisson (p : ℝ) u : ℝ)) :=
      Measurable.of_discrete.comp (measurable_coupledPoisson (p : ℝ))
    have h2 : Measurable (fun u ↦ (coupledBernoulli (p : ℝ) u : ℝ)) :=
      Measurable.of_discrete.comp (measurable_coupledBernoulli (p : ℝ))
    simpa only [d, ← Real.norm_eq_abs] using (h1.fun_sub h2).norm
  have hd_int : Integrable d unitUniformMeasure :=
    ((integrable_coe_coupledPoisson (p := pNN) hpNN).sub
      (integrable_coe_coupledBernoulli (p : ℝ))).abs
  have hcoord_int : ∀ i : Fin n, Integrable (fun ω ↦ d (ω i)) (iidUniformMeasure n) := by
    intro i
    have heval : MeasurePreserving (Function.eval i) (iidUniformMeasure n) unitUniformMeasure :=
      measurePreserving_eval (fun _ : Fin n ↦ unitUniformMeasure) i
    have hcomp : (fun ω : Fin n → ℝ ↦ d (ω i)) = d ∘ Function.eval i := rfl
    rw [hcomp, ← integrable_map_measure hd_meas.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable, heval.map_eq]
    exact hd_int
  have hsum_int : ∀ s : Finset (Fin n),
      Integrable (fun ω ↦ ∑ i ∈ s, d (ω i)) (iidUniformMeasure n) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hcoord_int i).fun_add ih
  have hsum_eq : ∀ s : Finset (Fin n),
      ∫ ω, ∑ i ∈ s, d (ω i) ∂(iidUniformMeasure n) =
        ∑ i ∈ s, ∫ ω, d (ω i) ∂(iidUniformMeasure n) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [integral_add (hcoord_int i) (hsum_int s), ih]
  have hpoint : ∀ ω : Fin n → ℝ,
      |(coupledPoissonSum n (p : ℝ) ω : ℝ) - (coupledBinomialSum n (p : ℝ) ω : ℝ)| ≤
        ∑ i : Fin n, d (ω i) := by
    intro ω
    rw [coupledPoissonSum, coupledBinomialSum, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have hmono : ∫ ω, |(coupledPoissonSum n (p : ℝ) ω : ℝ) - (coupledBinomialSum n (p : ℝ) ω : ℝ)|
      ∂(iidUniformMeasure n) ≤ ∫ ω, ∑ i : Fin n, d (ω i) ∂(iidUniformMeasure n) :=
    integral_mono (integrable_abs_coupledPoissonSum_sub_coupledBinomialSum hp0 n)
      (hsum_int Finset.univ) hpoint
  rw [hsum_eq Finset.univ] at hmono
  have hcoord_eq : ∀ i : Fin n,
      ∫ ω, d (ω i) ∂(iidUniformMeasure n) = ∫ u, d u ∂unitUniformMeasure := by
    intro i
    have heval : MeasurePreserving (Function.eval i) (iidUniformMeasure n) unitUniformMeasure :=
      measurePreserving_eval (fun _ : Fin n ↦ unitUniformMeasure) i
    rw [← integral_map (measurable_pi_apply i).aemeasurable hd_meas.aestronglyMeasurable,
      heval.map_eq]
  simp_rw [hcoord_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left
    (integral_abs_coupledPoisson_sub_coupledBernoulli_le_sq hp0 hp1) (Nat.cast_nonneg n))

end Papers.arxiv_2605_01894
