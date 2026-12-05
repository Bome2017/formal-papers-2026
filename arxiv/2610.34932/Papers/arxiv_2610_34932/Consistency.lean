module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saparya Suresh, Sudheesh K. Kattumannil,
   Sujit Ghosh, "A new categorical correlation measure", arXiv:2610.34932 (v1),
   https://arxiv.org/abs/2610.34932v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34932.Defs

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Moments.Chebyshev

/-!
# Kernel Regularity, Expectations, and Weak Consistency for $\widehat{\mathrm{CM}}$

Kernel symmetry, measurability, $L^2(\mu^{\otimes 2})$ integrability, population expectations, and
weak consistency of $\widehat{U}$, $\widehat{U}_k$, $\widehat{p}_k$, $\widehat{\mathrm{CM}}^*$, and
$\widehat{\mathrm{CM}}$ from Section 3 of Suresh, Kattumannil, and Ghosh (`arXiv:2610.34932v1`),
proved under standard Lean axioms.

## Main declarations

- `isSymmetricKernel_uKernel`, `isSymmetricKernel_uSubKernel`, `isSymmetricKernel_cmKernelOracle`,
  `memLp_two_uKernel`, `memLp_two_uSubKernel`, `memLp_two_cmKernelOracle`, `uStatMean_uKernel`,
  `uStatMean_uSubKernel`, `uStatMean_cmKernelOracle`: kernel regularity and expectations.
- `tendsto_measureReal_abs_uHat_sub_ge`, `tendsto_measureReal_abs_uSubHat_sub_ge`,
  `tendsto_measureReal_abs_pHat_sub_ge`, `tendsto_measureReal_abs_cmHatOracle_sub_ge`,
  `tendsto_measureReal_abs_cmHat_sub_ge`: consistency in probability of $\widehat{U}$,
  $\widehat{U}_k$, $\widehat{p}_k$, $\widehat{\mathrm{CM}}^*$, and $\widehat{\mathrm{CM}}$.
- `cmHatOracle_eq_orderedUStatistic`, `sum_catProb_eq_one`, `sum_pHat_eq_one`,
  `measurable_catInd`, `measurable_uKernel`, `measurable_uSubKernel`, `measurable_uHat`,
  `measurable_uSubHat`, `measurable_pHat`, `measurable_cmHat`, and probability-convergence algebraic
  combinators shared with downstream asymptotic modules.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_34932

/-! ### 1. Kernel Symmetry, Measurability, $L^2$ Integrability, and Expectations -/

section KernelProperties

private lemma perm_fin_two_cases (e : Equiv.Perm (Fin 2)) :
    (e 0 = 0 ∧ e 1 = 1) ∨ (e 0 = 1 ∧ e 1 = 0) := by
  have h2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
  rcases h2 (e 0) with h0 | h0 <;> rcases h2 (e 1) with h1 | h1 <;> simp_all

private lemma catWeight_symm {R : ℕ} (p : Fin R → ℝ) (y₁ y₂ : Fin R) :
    catWeight p y₁ y₂ = catWeight p y₂ y₁ := by
  simp only [catWeight_def, and_comm]

/-- The Gini mean difference kernel `uKernel` is symmetric. -/
theorem isSymmetricKernel_uKernel {R : ℕ} : IsSymmetricKernel (@uKernel R) := by
  intro e z
  rcases perm_fin_two_cases e with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    simp [uKernel_def, h0, h1, abs_sub_comm]

/-- Each category-restricted kernel `uSubKernel k` is symmetric. -/
theorem isSymmetricKernel_uSubKernel {R : ℕ} (k : Fin R) : IsSymmetricKernel (@uSubKernel R k) := by
  intro e z
  rcases perm_fin_two_cases e with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    simp [uSubKernel_def, h0, h1, abs_sub_comm, and_comm]

/-- The oracle categorical covariance kernel `cmKernelOracle p` is symmetric. -/
theorem isSymmetricKernel_cmKernelOracle {R : ℕ} (p : Fin R → ℝ) :
    IsSymmetricKernel (@cmKernelOracle R p) := by
  intro e z
  rcases perm_fin_two_cases e with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    simp [cmKernelOracle_def, h0, h1, abs_sub_comm, catWeight_symm]

/-- Measurability of the category indicator $w \mapsto \mathbf{1}\{w.2 = k\}$ on
$\mathbb{R} \times \mathrm{Fin}\,R$. -/
lemma measurable_catInd {R : ℕ} (k : Fin R) :
    Measurable (fun w : ℝ × Fin R ↦ if w.2 = k then (1 : ℝ) else 0) :=
  Measurable.ite (measurable_snd (measurableSet_singleton k)) measurable_const measurable_const

/-- Measurability of the Gini mean difference kernel `uKernel`. -/
lemma measurable_uKernel {R : ℕ} : Measurable (@uKernel R) := by
  have heq : (@uKernel R) = fun z ↦ ‖(z 0).1 - (z 1).1‖ := by
    ext z; rw [uKernel_def, Real.norm_eq_abs]
  rw [heq]
  exact ((measurable_fst.comp (measurable_pi_apply (0 : Fin 2))).sub
    (measurable_fst.comp (measurable_pi_apply (1 : Fin 2)))).norm

/-- Measurability of the category-restricted kernel `uSubKernel k`. -/
lemma measurable_uSubKernel {R : ℕ} (k : Fin R) : Measurable (@uSubKernel R k) := by
  have hind : Measurable (fun z : Fin 2 → ℝ × Fin R ↦
      if (z 0).2 = k ∧ (z 1).2 = k then (1 : ℝ) else 0) :=
    Measurable.ite
      (((measurable_snd.comp (measurable_pi_apply (0 : Fin 2))) (measurableSet_singleton k)).inter
        ((measurable_snd.comp (measurable_pi_apply (1 : Fin 2))) (measurableSet_singleton k)))
      measurable_const measurable_const
  have heq : (@uSubKernel R k) = fun z ↦
      uKernel z * if (z 0).2 = k ∧ (z 1).2 = k then 1 else 0 := by
    ext z; rw [uSubKernel_def, uKernel_def]
  rw [heq]
  exact measurable_uKernel.mul hind

/-- If the continuous coordinate $X$ belongs to $L^2(\mu)$, then `uKernel` lies in
$L^2(\mu^{\otimes 2})$. -/
theorem memLp_two_uKernel {R : ℕ} (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) :
    MemLp (@uKernel R) 2 (Measure.pi fun _ : Fin 2 ↦ μ) := by
  have h0 : MemLp (fun z : Fin 2 → ℝ × Fin R ↦ (z 0).1) 2 (Measure.pi fun _ : Fin 2 ↦ μ) :=
    hX.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 0)
  have h1 : MemLp (fun z : Fin 2 → ℝ × Fin R ↦ (z 1).1) 2 (Measure.pi fun _ : Fin 2 ↦ μ) :=
    hX.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 1)
  have heq : (@uKernel R) = fun z ↦ ‖(z 0).1 - (z 1).1‖ := by
    ext z; rw [uKernel_def, Real.norm_eq_abs]
  rw [heq]
  exact (h0.sub h1).norm

private lemma memLp_two_mul_of_bdd {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 ν) (hg_meas : Measurable g) {C : ℝ} (hC : ∀ ω, |g ω| ≤ C) :
    MemLp (fun ω ↦ f ω * g ω) 2 ν := by
  have haes : AEStronglyMeasurable (fun ω ↦ f ω * g ω) ν :=
    hf.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq haes).mpr <|
    (hf.integrable_sq.const_mul (C ^ 2)).mono' (haes.pow 2) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_comm (C ^ 2)]
  exact mul_le_mul_of_nonneg_left
    (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC ω) 2) (sq_nonneg _)

/-- If the continuous coordinate $X$ belongs to $L^2(\mu)$, then `uSubKernel k` lies in
$L^2(\mu^{\otimes 2})$ for every category `k : Fin R`. -/
theorem memLp_two_uSubKernel {R : ℕ} (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) (k : Fin R) :
    MemLp (@uSubKernel R k) 2 (Measure.pi fun _ : Fin 2 ↦ μ) := by
  have heq : (@uSubKernel R k) = fun z ↦
      uKernel z * if (z 0).2 = k ∧ (z 1).2 = k then (1 : ℝ) else 0 := by
    ext z; rw [uSubKernel_def, uKernel_def]
  rw [heq]
  exact memLp_two_mul_of_bdd (memLp_two_uKernel μ hX)
    (Measurable.ite
      (((measurable_snd.comp (measurable_pi_apply (0 : Fin 2))) (measurableSet_singleton k)).inter
        ((measurable_snd.comp (measurable_pi_apply (1 : Fin 2))) (measurableSet_singleton k)))
      measurable_const measurable_const)
    (C := 1) fun z ↦ by split_ifs <;> norm_num

/-- If the continuous coordinate $X$ belongs to $L^2(\mu)$, then `cmKernelOracle p` lies in
$L^2(\mu^{\otimes 2})$ for any weight vector `p : Fin R → ℝ`. -/
theorem memLp_two_cmKernelOracle {R : ℕ} (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) (p : Fin R → ℝ) :
    MemLp (@cmKernelOracle R p) 2 (Measure.pi fun _ : Fin 2 ↦ μ) := by
  have heq : (@cmKernelOracle R p) = fun z ↦ uKernel z * catWeight p (z 0).2 (z 1).2 := by
    ext z; rw [cmKernelOracle_def, uKernel_def]
  rw [heq]
  have hcat_meas : Measurable (fun z : Fin 2 → ℝ × Fin R ↦ catWeight p (z 0).2 (z 1).2) :=
    (measurable_of_finite (fun q : Fin R × Fin R ↦ catWeight p q.1 q.2)).comp
      ((measurable_snd.comp (measurable_pi_apply (0 : Fin 2))).prodMk
        (measurable_snd.comp (measurable_pi_apply (1 : Fin 2))))
  refine memLp_two_mul_of_bdd (memLp_two_uKernel μ hX) hcat_meas
    (C := 1 + ∑ k : Fin R, |(p k)⁻¹|) fun z ↦ ?_
  rw [catWeight_def]
  refine (abs_sub _ _).trans (add_le_add (by norm_num) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

/-- Population expectation of `uKernel` under $\mu^{\otimes 2}$. -/
theorem uStatMean_uKernel {R : ℕ} (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ] :
    uStatMean μ (@uKernel R) =
      ∫ z : (ℝ × Fin R) × (ℝ × Fin R), |z.1.1 - z.2.1| ∂(μ.prod μ) := by
  rw [uStatMean_def]; simp_rw [uKernel_def]
  exact (measurePreserving_finTwoArrow μ).integral_comp'
    (g := fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦ |z.1.1 - z.2.1|)

/-- Population expectation of `uSubKernel k` under $\mu^{\otimes 2}$. -/
theorem uStatMean_uSubKernel {R : ℕ} (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (k : Fin R) :
    uStatMean μ (@uSubKernel R k) =
      ∫ z : (ℝ × Fin R) × (ℝ × Fin R),
        |z.1.1 - z.2.1| * (if z.1.2 = k ∧ z.2.2 = k then 1 else 0) ∂(μ.prod μ) := by
  rw [uStatMean_def]; simp_rw [uSubKernel_def]
  exact (measurePreserving_finTwoArrow μ).integral_comp'
    (g := fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦
      |z.1.1 - z.2.1| * (if z.1.2 = k ∧ z.2.2 = k then 1 else 0))

/-- Population expectation of `cmKernelOracle p` equals `cmUnivariateWithProbs p μ`. -/
theorem uStatMean_cmKernelOracleWithProbs {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (p : Fin R → ℝ) :
    uStatMean μ (@cmKernelOracle R p) = cmUnivariateWithProbs p μ := by
  rw [uStatMean_def, cmUnivariateWithProbs_def]; simp_rw [cmKernelOracle_def]
  exact (measurePreserving_finTwoArrow μ).integral_comp'
    (g := fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦ |z.1.1 - z.2.1| * catWeight p z.1.2 z.2.2)

/-- Population expectation of `cmKernelOracle (catProb μ)` equals `cmUnivariate μ`. -/
theorem uStatMean_cmKernelOracle {R : ℕ} (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ] :
    uStatMean μ (@cmKernelOracle R (catProb μ)) = cmUnivariate μ :=
  uStatMean_cmKernelOracleWithProbs μ (catProb μ)

/-- Algebraic decomposition $\mathrm{CM}_p(\mu) = U - \sum_{k=1}^R U_k / p_k$ (Eq. `(6)`). -/
theorem cmUnivariateWithProbs_eq_sub_sum {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) (p : Fin R → ℝ) :
    cmUnivariateWithProbs p μ =
      uStatMean μ uKernel - ∑ k : Fin R, uStatMean μ (uSubKernel k) / p k := by
  rw [← uStatMean_cmKernelOracleWithProbs μ p]
  simp_rw [uStatMean_def]
  have hpt (z : Fin 2 → ℝ × Fin R) :
      cmKernelOracle p z = uKernel z - ∑ k : Fin R, (p k)⁻¹ * uSubKernel k z := by
    simp only [cmKernelOracle_def, catWeight_def, uKernel_def, uSubKernel_def, mul_sub, mul_one,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  simp_rw [hpt]
  have hint0 : Integrable (@uKernel R) (Measure.pi fun _ : Fin 2 ↦ μ) :=
    (memLp_two_uKernel μ hX).integrable one_le_two
  have hintk (k : Fin R) :
      Integrable (fun z ↦ (p k)⁻¹ * uSubKernel k z) (Measure.pi fun _ : Fin 2 ↦ μ) :=
    ((memLp_two_uSubKernel μ hX k).integrable one_le_two).const_mul _
  rw [integral_sub hint0 (integrable_finsetSum Finset.univ fun k _ ↦ hintk k),
    integral_finsetSum Finset.univ fun k _ ↦ hintk k]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul]
  ring

/-- Algebraic decomposition $\mathrm{CM}(\mu) = U - \sum_{k=1}^R U_k / p_k$ (Eq. `(6)`). -/
theorem cmUnivariate_eq_sub_sum {R : ℕ} (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) :
    cmUnivariate μ =
      uStatMean μ uKernel - ∑ k : Fin R, uStatMean μ (uSubKernel k) / catProb μ k :=
  cmUnivariateWithProbs_eq_sub_sum μ hX (catProb μ)

end KernelProperties

/-! ### 2. Shared Measurability, Sum Identities, and Convergence-in-Probability Helpers -/

section SharedHelpers

/-- Divergence $\sqrt{n} \to \infty$ as $n \to \infty$. -/
lemma tendsto_sqrt_natCast_atTop : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨⌈max b 0 ^ 2⌉₊, fun n hn ↦ ?_⟩
  have hle : max b 0 ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  calc b ≤ max b 0 := le_max_left b 0
    _ = √(max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
    _ ≤ √(n : ℝ) := Real.sqrt_le_sqrt hle

/-- General weak consistency $U_n(h) \xrightarrow{p} \theta$ for any symmetric $L^2$ kernel. -/
lemma tendsto_measureReal_abs_orderedUStatistic_sub_ge {r : ℕ} {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin (r + 1) → α) → ℝ} (hh_sym : IsSymmetricKernel h)
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin (r + 1) ↦ μ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → α | ε ≤ |orderedUStatistic h x - uStatMean μ h|})
      atTop (𝓝 0) := by
  simpa only [Real.norm_eq_abs, smul_eq_mul] using
    tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
      tendsto_sqrt_natCast_atTop (tendstoInDistribution_orderedUStatistic μ hh_sym hh2) hε

/-- Integrability of the category indicator $w \mapsto \mathbf{1}\{w.2 = k\}$ under any
probability measure $\mu$. -/
lemma integrable_catInd {R : ℕ} (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ] (k : Fin R) :
    Integrable (fun w : ℝ × Fin R ↦ if w.2 = k then (1 : ℝ) else 0) μ := by
  have hS : MeasurableSet {w : ℝ × Fin R | w.2 = k} :=
    measurable_snd (measurableSet_singleton k)
  have heq : (fun w : ℝ × Fin R ↦ if w.2 = k then (1 : ℝ) else 0) =
      {w : ℝ × Fin R | w.2 = k}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext w; simp [Set.indicator_apply]
  rw [heq]
  exact (integrableOn_const (hs := measure_ne_top μ _)).integrable_indicator hS

/-- Expectation $\int \mathbf{1}\{w.2 = k\}\,\mathrm{d}\mu(w) = p_k$. -/
lemma integral_catInd {R : ℕ} (μ : Measure (ℝ × Fin R)) (k : Fin R) :
    ∫ w : ℝ × Fin R, (if w.2 = k then (1 : ℝ) else 0) ∂μ = catProb μ k := by
  have hS : MeasurableSet {w : ℝ × Fin R | w.2 = k} :=
    measurable_snd (measurableSet_singleton k)
  have heq : (fun w : ℝ × Fin R ↦ if w.2 = k then (1 : ℝ) else 0) =
      {w : ℝ × Fin R | w.2 = k}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext w; simp [Set.indicator_apply]
  rw [heq, integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one, catProb_def]

/-- Exact representation of the oracle estimator $\widehat{\mathrm{CM}}^*$ as a single degree-$2$
complete $U$-statistic with kernel `cmKernelOracle p`. -/
theorem cmHatOracle_eq_orderedUStatistic {n R : ℕ} (p : Fin R → ℝ) (z : Fin n → ℝ × Fin R) :
    cmHatOracle p z = orderedUStatistic (cmKernelOracle p) z := by
  rw [cmHatOracle_def, uHat_def]
  simp_rw [uSubHat_def, orderedUStatistic_def, smul_eq_mul, div_eq_mul_inv]
  have hsum : (∑ k : Fin R,
      (((Fintype.card (Fin 2 ↪ Fin n) : ℕ) : ℝ)⁻¹ *
        ∑ e : Fin 2 ↪ Fin n, uSubKernel k (z ∘ e)) * (p k)⁻¹) =
      ((Fintype.card (Fin 2 ↪ Fin n) : ℕ) : ℝ)⁻¹ *
        ∑ e : Fin 2 ↪ Fin n, ∑ k : Fin R, uSubKernel k (z ∘ e) * (p k)⁻¹ := by
    simp_rw [mul_assoc (((Fintype.card (Fin 2 ↪ Fin n) : ℕ) : ℝ)⁻¹), ← Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hsum, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [cmKernelOracle_def, catWeight_def, uKernel_def, uSubKernel_def, mul_sub, mul_one,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

/-- The population category probabilities `catProb μ k` sum to $1$ for any probability measure
$\mu$. -/
theorem sum_catProb_eq_one {R : ℕ} (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ] :
    ∑ k : Fin R, catProb μ k = 1 := by
  have huniv : (⋃ k ∈ (Finset.univ : Finset (Fin R)), {w : ℝ × Fin R | w.2 = k}) = Set.univ := by
    ext w; simp
  have hdisj : ((Finset.univ : Finset (Fin R)) : Set (Fin R)).PairwiseDisjoint
      (fun k : Fin R ↦ {w : ℝ × Fin R | w.2 = k}) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro w (h1 : w.2 = k₁) (h2 : w.2 = k₂)
    exact hne (h1.symm.trans h2)
  have hmeas : ∀ k ∈ (Finset.univ : Finset (Fin R)),
      MeasurableSet {w : ℝ × Fin R | w.2 = k} := fun k _ ↦
    measurable_snd (measurableSet_singleton k)
  simp only [catProb_def, Measure.real]
  rw [← ENNReal.toReal_sum (fun k _ ↦ measure_ne_top μ _),
    ← measure_biUnion_finset hdisj hmeas, huniv, measure_univ, ENNReal.toReal_one]

/-- The empirical category proportions `pHat k z` sum to $1$ whenever $1 \le n$. -/
theorem sum_pHat_eq_one {n R : ℕ} (hn : 1 ≤ n) (z : Fin n → ℝ × Fin R) :
    ∑ k : Fin R, pHat k z = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [pHat_def, ← Finset.mul_sum]; rw [Finset.sum_comm]; simp [hn_ne]

/-- Measurability of the Gini mean difference estimator `uHat`. -/
lemma measurable_uHat {n R : ℕ} : Measurable (fun z : Fin n → ℝ × Fin R ↦ uHat z) := by
  simp only [uHat_def, orderedUStatistic_def, smul_eq_mul]
  exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun e _ ↦
    measurable_uKernel.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e j)))

/-- Measurability of the category $U$-statistic estimator `uSubHat k`. -/
lemma measurable_uSubHat {n R : ℕ} (k : Fin R) :
    Measurable (fun z : Fin n → ℝ × Fin R ↦ uSubHat k z) := by
  simp only [uSubHat_def, orderedUStatistic_def, smul_eq_mul]
  exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun e _ ↦
    (measurable_uSubKernel k).comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e j)))

/-- Measurability of the empirical category proportion `pHat k`. -/
lemma measurable_pHat {n R : ℕ} (k : Fin R) :
    Measurable (fun z : Fin n → ℝ × Fin R ↦ pHat k z) := by
  simp only [pHat_def]
  exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun i _ ↦
    (measurable_catInd k).comp (measurable_pi_apply i))

/-- Measurability of the plug-in estimator `cmHat`. -/
lemma measurable_cmHat {n R : ℕ} : Measurable (fun z : Fin n → ℝ × Fin R ↦ cmHat z) := by
  have heq : (fun z : Fin n → ℝ × Fin R ↦ cmHat z) =
      fun z ↦ uHat z - ∑ k : Fin R, uSubHat k z / pHat k z := by
    ext z; rw [cmHat_def]
  rw [heq]
  exact measurable_uHat.sub (Finset.measurable_fun_sum Finset.univ fun k _ ↦
    (measurable_uSubHat k).div (measurable_pHat k))

/-- Sum of sequences converging in probability to $0$ converges in probability to $0$. -/
lemma tendsto_measureReal_abs_add_ge {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {X Y : (n : ℕ) → Ω n → ℝ}
    (hX : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |X n ω|}) atTop (𝓝 0))
    (hY : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |Y n ω|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ |X n ω + Y n ω|}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε)))
  have hsub : {ω | ε ≤ |X n ω + Y n ω|} ⊆
      {ω | ε / 2 ≤ |X n ω|} ∪ {ω | ε / 2 ≤ |Y n ω|} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra! hlt
    exact not_le_of_gt ((abs_add_le _ _).trans_lt (by linarith [hlt.1, hlt.2])) hω
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Finite sum of sequences converging in probability to $0$ converges in probability to $0$. -/
lemma tendsto_measureReal_abs_finsetSum_ge {ι : Type*} (s : Finset ι)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsFiniteMeasure (P n)] {X : ι → (n : ℕ) → Ω n → ℝ}
    (hX : ∀ k ∈ s, ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |X k n ω|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ |∑ k ∈ s, X k n ω|}) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty =>
    simp only [Finset.sum_empty, abs_zero]
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hemp : {ω : Ω n | ε ≤ (0 : ℝ)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h ↦ not_le_of_gt hε h
    rw [hemp, measureReal_empty]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact tendsto_measureReal_abs_add_ge
      (hX a (Finset.mem_insert_self a s))
      (fun δ hδ ↦ ih (fun k hk ↦ hX k (Finset.mem_insert_of_mem hk)) hδ) hε

/-- Product of sequences converging in probability to constants $a, b$ converges in probability
to $a b$. -/
lemma tendsto_measureReal_abs_mul_tendsto_zero {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {A B : (n : ℕ) → Ω n → ℝ} {a b : ℝ}
    (hA : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |A n ω - a|}) atTop (𝓝 0))
    (hB : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |B n ω - b|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ |A n ω * B n ω - a * b|}) atTop (𝓝 0) := by
  let δ₁ : ℝ := min 1 (ε / (3 * (|b| + 1)))
  let δ₂ : ℝ := ε / (3 * (|a| + 1))
  have hδ₁ : 0 < δ₁ := lt_min zero_lt_one (by positivity)
  have hδ₂ : 0 < δ₂ := by positivity
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa using (hA δ₁ hδ₁).add (hB δ₂ hδ₂))
  have hsub : {ω | ε ≤ |A n ω * B n ω - a * b|} ⊆
      {ω | δ₁ ≤ |A n ω - a|} ∪ {ω | δ₂ ≤ |B n ω - b|} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra! hlt
    have hA_lt2 : |A n ω - a| < ε / (3 * (|b| + 1)) := hlt.1.trans_le (min_le_right _ _)
    have hA_bdd : |A n ω| ≤ |a| + 1 := by
      linarith [abs_sub_abs_le_abs_sub (A n ω) a, hlt.1.trans_le (min_le_left _ _)]
    have h1 : |A n ω| * |B n ω - b| < ε / 3 := by
      calc |A n ω| * |B n ω - b|
          ≤ (|a| + 1) * |B n ω - b| := mul_le_mul_of_nonneg_right hA_bdd (abs_nonneg _)
        _ < (|a| + 1) * δ₂ := mul_lt_mul_of_pos_left hlt.2 (by positivity)
        _ = ε / 3 := by dsimp [δ₂]; field_simp [(by positivity : (0 : ℝ) < |a| + 1).ne']
    have h2 : |b| * |A n ω - a| < ε / 3 := by
      calc |b| * |A n ω - a|
          ≤ (|b| + 1) * |A n ω - a| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (|b| + 1) * (ε / (3 * (|b| + 1))) :=
            mul_lt_mul_of_pos_left hA_lt2 (by positivity)
        _ = ε / 3 := by field_simp [(by positivity : (0 : ℝ) < |b| + 1).ne']
    have habs : |A n ω * B n ω - a * b| < ε := by
      rw [show A n ω * B n ω - a * b = A n ω * (B n ω - b) + b * (A n ω - a) by ring]
      exact (abs_add_le _ _).trans_lt (by rw [abs_mul, abs_mul]; linarith)
    exact not_le_of_gt habs hω
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Continuous mapping in probability for $x \mapsto x^{-1}$ around $c > 0$. -/
lemma tendsto_measureReal_abs_inv_sub_ge {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {S : (n : ℕ) → Ω n → ℝ} {c : ℝ} (hc : 0 < c)
    (hS : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |S n ω - c|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ |(S n ω)⁻¹ - c⁻¹|}) atTop (𝓝 0) := by
  let δ : ℝ := min (c / 2) (ε * c ^ 2 / 2)
  have hδ : 0 < δ := lt_min (half_pos hc) (by positivity)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hS δ hδ)
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra! hlt
  have hS_pos : c / 2 < S n ω := by linarith [(abs_lt.mp (hlt.trans_le (min_le_left _ _))).1]
  have hprod_pos : 0 < S n ω * c := mul_pos (by linarith) hc
  have hprod_ge : c ^ 2 / 2 ≤ S n ω * c := by nlinarith
  have hid : (S n ω)⁻¹ - c⁻¹ = -(S n ω - c) / (S n ω * c) := by
    field_simp [(by linarith : S n ω ≠ 0), hc.ne']; ring
  have habs : |(S n ω)⁻¹ - c⁻¹| < ε := by
    have hlt2 := hlt.trans_le (min_le_right _ _)
    rw [hid, abs_div, abs_neg, abs_of_pos hprod_pos, div_lt_iff₀ hprod_pos]
    nlinarith
  exact not_le_of_gt habs hω

end SharedHelpers

/-! ### 3. Weak Consistency of $\widehat{U}$, $\widehat{U}_k$, $\widehat{p}_k$,
$\widehat{\mathrm{CM}}^*$, and $\widehat{\mathrm{CM}}$ -/

section Consistency

/-- Weak consistency $\widehat{U} \xrightarrow{p} U$ of the Gini mean difference estimator. -/
theorem tendsto_measureReal_abs_uHat_sub_ge {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
        {z : Fin n → ℝ × Fin R | ε ≤ |uHat z - uStatMean μ uKernel|})
      atTop (𝓝 0) := by
  simp_rw [uHat_def]
  exact tendsto_measureReal_abs_orderedUStatistic_sub_ge μ isSymmetricKernel_uKernel
    (memLp_two_uKernel μ hX) hε

/-- Weak consistency $\widehat{U}_k \xrightarrow{p} U_k$ of each category $U$-statistic. -/
theorem tendsto_measureReal_abs_uSubHat_sub_ge {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ)
    (k : Fin R) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
        {z : Fin n → ℝ × Fin R | ε ≤ |uSubHat k z - uStatMean μ (uSubKernel k)|})
      atTop (𝓝 0) := by
  simp_rw [uSubHat_def]
  exact tendsto_measureReal_abs_orderedUStatistic_sub_ge μ (isSymmetricKernel_uSubKernel k)
    (memLp_two_uSubKernel μ hX k) hε

/-- Weak consistency $\widehat{p}_k \xrightarrow{p} p_k$ of the empirical category proportions. -/
theorem tendsto_measureReal_abs_pHat_sub_ge {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (k : Fin R) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
        {z : Fin n → ℝ × Fin R | ε ≤ |pHat k z - catProb μ k|})
      atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [pHat_def, integral_catInd μ k] using
    tendsto_measureReal_abs_avg_sub_ge_pi μ (integrable_catInd μ k) hε

/-- Weak consistency $\widehat{\mathrm{CM}}^* \xrightarrow{p} \mathrm{CM}$ of the oracle
$U$-statistic estimator. -/
theorem tendsto_measureReal_abs_cmHatOracle_sub_ge {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
        {z : Fin n → ℝ × Fin R | ε ≤ |cmHatOracle (catProb μ) z - cmUnivariate μ|})
      atTop (𝓝 0) := by
  simp_rw [cmHatOracle_eq_orderedUStatistic, ← uStatMean_cmKernelOracle μ]
  exact tendsto_measureReal_abs_orderedUStatistic_sub_ge μ
    (isSymmetricKernel_cmKernelOracle (catProb μ)) (memLp_two_cmKernelOracle μ hX (catProb μ)) hε

/-- Weak consistency $\widehat{\mathrm{CM}} \xrightarrow{p} \mathrm{CM}$ of the plug-in estimator
when every category probability $p_k > 0$. -/
theorem tendsto_measureReal_abs_cmHat_sub_ge {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ)
    (hp : ∀ k : Fin R, 0 < catProb μ k) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
        {z : Fin n → ℝ × Fin R | ε ≤ |cmHat z - cmUnivariate μ|})
      atTop (𝓝 0) := by
  have hdiff (n : ℕ) (z : Fin n → ℝ × Fin R) :
      cmHat z - cmUnivariate μ =
        (cmHatOracle (catProb μ) z - cmUnivariate μ) +
          ∑ k : Fin R, uSubHat k z * ((catProb μ k)⁻¹ - (pHat k z)⁻¹) := by
    simp only [cmHat_def, cmHatOracle_def, div_eq_mul_inv, Finset.sum_sub_distrib, mul_sub]
    ring
  simp_rw [hdiff]
  refine tendsto_measureReal_abs_add_ge
    (fun δ hδ ↦ tendsto_measureReal_abs_cmHatOracle_sub_ge μ hX hδ)
    (fun δ hδ ↦ tendsto_measureReal_abs_finsetSum_ge Finset.univ (fun k _ η hη ↦ ?_) hδ) hε
  simpa only [sub_zero, mul_zero] using
    tendsto_measureReal_abs_mul_tendsto_zero (a := uStatMean μ (uSubKernel k)) (b := 0)
      (fun γ hγ ↦ tendsto_measureReal_abs_uSubHat_sub_ge μ hX k hγ)
      (fun γ hγ ↦ by
        simpa only [sub_zero, abs_sub_comm] using
          tendsto_measureReal_abs_inv_sub_ge (hp k)
            (fun τ hτ ↦ tendsto_measureReal_abs_pHat_sub_ge μ k hτ) hγ) hη

end Consistency

end Papers.arxiv_2610_34932
