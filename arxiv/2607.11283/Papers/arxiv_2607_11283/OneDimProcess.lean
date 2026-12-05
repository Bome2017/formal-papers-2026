module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Labouriau, "Markov Properties of
   $k$-Record Processes via Order Statistics", arXiv:2607.11283v2,
   https://arxiv.org/abs/2607.11283. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11283.ConditionalOrderStats
public import Papers.arxiv_2607_11283.VectorProcess
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Cdf
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import all Papers.arxiv_2607_11283.Defs

/-!
# The One-Dimensional Process $U_n$: Transition Kernel $Q_k$ and Markov Property

This module formalizes Theorem 3.6 (`\label{thm:transition-kernel-Un}`,
`\label{eq:transition-kernel-Un}`), Remark 3.7 (`\label{rem:kernel-special-case-k1Markov}`), and
Remark 3.8 (`\label{rem:kernel-special-case-k1}`) of Section 3.2
(`\label{subsec:one-dimensional-process}`) of Rodrigo Labouriau,
*Markov Properties of $k$-Record Processes via Order Statistics* (`arXiv:2607.11283v2`):

1. **Theorem 3.6 (`\label{thm:transition-kernel-Un}`, `\label{eq:transition-kernel-Un}`)**:
   the transition kernel $Q_k$ (`runningOrderStatKernel`), its Markov-kernel instance
   `isMarkovKernel_runningOrderStatKernel`, the explicit evaluations on Borel sets, singletons,
   open rays (`\label{eq:tail-kernel-Un}`), and half-open intervals, and the Markov property of
   $(U_n)_{n \ge k}$ with respect to its natural filtration $(\mathcal{G}_n)_{n \ge k}$
   (`hasLaw_runningKthOrderStat_markovChainLaw` and `isMarkovChain_runningKthOrderStat`).
2. **Remark 3.7 (`\label{rem:kernel-special-case-k1Markov}`) and
   Remark 3.8 (`\label{rem:kernel-special-case-k1}`)**:
   the conditional tail probability of $U_{n+1}$ given the full observation $\sigma$-algebra
   $\mathcal{F}_n$ (`condExp_runningKthOrderStat_Ioi_obsSigma`), explicit non-Markovianity of
   $(U_{k+m})_{m \ge 0}$ with respect to $(\mathcal{F}_{k+m})_{m \ge 0}$ for all $k \ge 2$
   (`not_isMarkovChain_runningKthOrderStat_obsFiltrationShift`), and the $k = 1$
   running-maximum specialization `runningOrderStatKernel_one_apply`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Function
open PaperLib.ProbabilityTheory (sortTuple sortTuple_apply measurable_sortTuple)
open scoped ENNReal Topology Finset

namespace Papers.arxiv_2607_11283

/-! ### 1. Transition Kernel $Q_k$ of $(U_n)_{n \ge k}$ (Theorem 3.6) -/

/-- **Theorem 3.6 (`\label{thm:transition-kernel-Un}`, `\label{eq:transition-kernel-Un}`)**:
The transition kernel $Q_k$ of the one-dimensional running order-statistic process
$(U_n)_{n \ge k}$ associated with a distribution $\mu$ on $\mathbb{R}$:
$$Q_k(x, A) = F(x)\,\delta_x(A) +
  \int_{A \cap (x, \infty)} k \frac{(1 - F(y))^{k-1}}{(1 - F(x))^{k-1}}\,dF(y).$$ -/
noncomputable def runningOrderStatKernel (μ : Measure ℝ) (k : ℕ) : Kernel ℝ ℝ where
  toFun x :=
    ENNReal.ofReal (cdf μ x) • Measure.dirac x +
      (μ.restrict (Set.Ioi x)).withDensity (fun y ↦
        ENNReal.ofReal ((k : ℝ) * (1 - cdf μ y) ^ (k - 1) / (1 - cdf μ x) ^ (k - 1)))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have h1 : Measurable fun x : ℝ ↦ (ENNReal.ofReal (cdf μ x) • Measure.dirac x) A := by
      have heq : (fun x : ℝ ↦ (ENNReal.ofReal (cdf μ x) • Measure.dirac x) A) =
          fun x : ℝ ↦ ENNReal.ofReal (cdf μ x) * A.indicator 1 x := by
        funext x
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' x hA]
      rw [heq]
      exact ((monotone_cdf μ).measurable.ennreal_ofReal).mul (measurable_const.indicator hA)
    have h2 : Measurable fun x : ℝ ↦
        ((μ.restrict (Set.Ioi x)).withDensity (fun y ↦
          ENNReal.ofReal ((k : ℝ) * (1 - cdf μ y) ^ (k - 1) / (1 - cdf μ x) ^ (k - 1)))) A := by
      let g : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((k : ℝ) * (1 - cdf μ y) ^ (k - 1))
      have hg : Measurable g :=
        (measurable_const.mul
          ((measurable_const.sub (monotone_cdf μ).measurable).pow_const (k - 1))).ennreal_ofReal
      have hanti : Antitone (fun x : ℝ ↦ ∫⁻ y in A ∩ Set.Ioi x, g y ∂μ) := fun x₁ x₂ hx ↦
        lintegral_mono_set (Set.inter_subset_inter_right A (Set.Ioi_subset_Ioi hx))
      have hfactor : (fun x : ℝ ↦
          ((μ.restrict (Set.Ioi x)).withDensity (fun y ↦
            ENNReal.ofReal ((k : ℝ) * (1 - cdf μ y) ^ (k - 1) / (1 - cdf μ x) ^ (k - 1)))) A) =
          fun x : ℝ ↦ ENNReal.ofReal (((1 - cdf μ x) ^ (k - 1))⁻¹) *
            ∫⁻ y in A ∩ Set.Ioi x, g y ∂μ := by
        funext x
        rw [withDensity_apply _ hA, Measure.restrict_restrict hA, ← lintegral_const_mul _ hg]
        refine lintegral_congr fun y ↦ ?_
        have hpos : 0 ≤ ((1 - cdf μ x) ^ (k - 1))⁻¹ :=
          inv_nonneg.mpr (pow_nonneg (sub_nonneg.mpr (cdf_le_one μ x)) (k - 1))
        rw [div_eq_inv_mul, ENNReal.ofReal_mul hpos]
      rw [hfactor]
      exact (((measurable_const.sub (monotone_cdf μ).measurable).pow_const
        (k - 1)).inv.ennreal_ofReal).mul hanti.measurable
    exact h1.add h2

theorem runningOrderStatKernel_def (μ : Measure ℝ) (k : ℕ) :
    (runningOrderStatKernel μ k : ℝ → Measure ℝ) = fun x ↦
      ENNReal.ofReal (cdf μ x) • Measure.dirac x +
        (μ.restrict (Set.Ioi x)).withDensity (fun y ↦
          ENNReal.ofReal ((k : ℝ) * (1 - cdf μ y) ^ (k - 1) / (1 - cdf μ x) ^ (k - 1))) := by
  rfl

@[simp]
theorem runningOrderStatKernel_apply (μ : Measure ℝ) (k : ℕ) (x : ℝ) :
    runningOrderStatKernel μ k x =
      ENNReal.ofReal (cdf μ x) • Measure.dirac x +
        (μ.restrict (Set.Ioi x)).withDensity (fun y ↦
          ENNReal.ofReal ((k : ℝ) * (1 - cdf μ y) ^ (k - 1) / (1 - cdf μ x) ^ (k - 1))) := by
  rfl

theorem runningOrderStatKernel_apply_measurableSet (μ : Measure ℝ) (k : ℕ) (x : ℝ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    runningOrderStatKernel μ k x A =
      ENNReal.ofReal (cdf μ x) * Measure.dirac x A +
        ∫⁻ y in A ∩ Set.Ioi x,
          ENNReal.ofReal ((k : ℝ) * (1 - cdf μ y) ^ (k - 1) / (1 - cdf μ x) ^ (k - 1)) ∂μ := by
  rw [runningOrderStatKernel_apply, FunLike.coe_add, Pi.add_apply, smul_apply,
    smul_eq_mul, withDensity_apply _ hA, Measure.restrict_restrict hA]

private lemma setIntegral_volume_Ioc_one_sub_pow (k : ℕ)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ u in Set.Ioc a b, (k : ℝ) * (1 - u) ^ (k - 1) = (1 - a) ^ k - (1 - b) ^ k := by
  rw [← intervalIntegral.integral_of_le hab]
  let F : ℝ → ℝ := fun u ↦ -(1 - u) ^ k
  let f : ℝ → ℝ := fun u ↦ (k : ℝ) * (1 - u) ^ (k - 1)
  have hderiv (u : ℝ) : HasDerivAt F (f u) u := by
    have h1 : HasDerivAt (fun z : ℝ ↦ 1 - z) (0 - 1) u :=
      (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
    have h2 : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ k)
        ((k : ℝ) * (1 - u) ^ (k - 1) * (0 - 1)) u := h1.pow k
    have h3 : HasDerivAt F (-((k : ℝ) * (1 - u) ^ (k - 1) * (0 - 1))) u := h2.neg
    have hfeq : -((k : ℝ) * (1 - u) ^ (k - 1) * (0 - 1)) = f u := by
      dsimp [f]; ring
    rwa [hfeq] at h3
  have hint : IntervalIntegrable f volume a b :=
    (by fun_prop : Continuous f).intervalIntegrable a b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u) hint
  dsimp [F, f] at hftc ⊢
  linarith

private lemma ae_eq_set_Ioc_preimage_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (x y : ℝ) :
    (Set.Ioc x y : Set ℝ) =ᵐ[μ] (cdf μ) ⁻¹' Set.Ioc (cdf μ x) (cdf μ y) := by
  have hx0 : ∀ᵐ z ∂μ, ¬ (x < z ∧ cdf μ x = cdf μ z) :=
    compl_mem_ae_iff.mpr (Measure.measure_plateau_eq_zero (ν := μ) (y := x))
  have hy0 : ∀ᵐ z ∂μ, ¬ (y < z ∧ cdf μ y = cdf μ z) :=
    compl_mem_ae_iff.mpr (Measure.measure_plateau_eq_zero (ν := μ) (y := y))
  filter_upwards [hx0, hy0] with z hxz hyz
  refine ⟨?_, ?_⟩
  · rintro ⟨h1, h2⟩
    refine ⟨lt_of_le_of_ne (monotone_cdf μ h1.le) fun heq ↦ hxz ⟨h1, heq⟩,
      monotone_cdf μ h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra hle
      exact not_le_of_gt h1 (monotone_cdf μ (not_lt.mp hle))
    · by_contra hlt
      have hgt : y < z := not_le.mp hlt
      exact hyz ⟨hgt, le_antisymm (monotone_cdf μ hgt.le) h2⟩

private lemma ae_eq_set_Ioi_preimage_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    (Set.Ioi x : Set ℝ) =ᵐ[μ] (cdf μ) ⁻¹' Set.Ioc (cdf μ x) 1 := by
  have hx0 : ∀ᵐ z ∂μ, ¬ (x < z ∧ cdf μ x = cdf μ z) :=
    compl_mem_ae_iff.mpr (Measure.measure_plateau_eq_zero (ν := μ) (y := x))
  filter_upwards [hx0] with z hxz
  refine ⟨?_, ?_⟩
  · intro h1
    exact ⟨lt_of_le_of_ne (monotone_cdf μ h1.le) fun heq ↦ hxz ⟨h1, heq⟩, cdf_le_one μ z⟩
  · rintro ⟨h1, _⟩
    by_contra hle
    exact not_le_of_gt h1 (monotone_cdf μ (not_lt.mp hle))

private lemma setIntegral_preimage_cdf_Ioc_one_sub_pow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) (k : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ t in (cdf μ) ⁻¹' Set.Ioc a b, (k : ℝ) * (1 - cdf μ t) ^ (k - 1) ∂μ =
      (1 - a) ^ k - (1 - b) ^ k := by
  let _ : NullSingletonClass μ :=
    ⟨fun z ↦ (Measure.continuousAt_cdf_iff μ z).mp hcont.continuousAt⟩
  let g : ℝ → ℝ := fun u ↦ (k : ℝ) * (1 - u) ^ (k - 1)
  have hg_cont : Continuous g := by fun_prop
  have hmap := setIntegral_map measurableSet_Ioc hg_cont.aestronglyMeasurable
    hcont.measurable.aemeasurable (μ := μ) (s := Set.Ioc a b)
  rw [Measure.cdf_map_eq_volume_restrict μ, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb))] at hmap
  dsimp [g] at hmap
  rw [← hmap, setIntegral_volume_Ioc_one_sub_pow k hab]

/-- Stieltjes integral identity on $(x, y]$ (Theorem 3.6 proof, lines 511–518):
for a probability measure $\mu$ on $\mathbb{R}$ with continuous CDF $F = \text{cdf }\mu$,
$k \in \mathbb{N}$, and $x \le y$,
$$\int_{(x, y]} k (1 - F(t))^{k-1}\,dF(t) = (1 - F(x))^k - (1 - F(y))^k.$$ -/
theorem setIntegral_Ioc_one_sub_cdf_pow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) (k : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    ∫ t in Set.Ioc x y, (k : ℝ) * (1 - cdf μ t) ^ (k - 1) ∂μ =
      (1 - cdf μ x) ^ k - (1 - cdf μ y) ^ k := by
  rw [setIntegral_congr_set (ae_eq_set_Ioc_preimage_cdf μ x y)]
  exact setIntegral_preimage_cdf_Ioc_one_sub_pow μ hcont k
    (cdf_nonneg μ x) (monotone_cdf μ hxy) (cdf_le_one μ y)

/-- Stieltjes integral identity on $(x, \infty)$ (Theorem 3.6 proof, lines 448–450 and 511–518):
for a probability measure $\mu$ on $\mathbb{R}$ with continuous CDF $F = \text{cdf }\mu$,
$k \ge 1$, and $x \in \mathbb{R}$,
$$\int_{(x, \infty)} k (1 - F(t))^{k-1}\,dF(t) = (1 - F(x))^k.$$ -/
theorem setIntegral_Ioi_one_sub_cdf_pow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    ∫ t in Set.Ioi x, (k : ℝ) * (1 - cdf μ t) ^ (k - 1) ∂μ =
      (1 - cdf μ x) ^ k := by
  rw [setIntegral_congr_set (ae_eq_set_Ioi_preimage_cdf μ x),
    setIntegral_preimage_cdf_Ioc_one_sub_pow μ hcont k
      (cdf_nonneg μ x) (cdf_le_one μ x) le_rfl,
    sub_self, zero_pow (by omega), sub_zero]

private lemma integrable_kernel_density (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (k : ℕ) (x : ℝ) :
    Integrable (fun y : ℝ ↦ (k : ℝ) * (1 - cdf μ y) ^ (k - 1) / (1 - cdf μ x) ^ (k - 1)) μ := by
  have hmeas : Measurable (fun y : ℝ ↦
      (k : ℝ) * (1 - cdf μ y) ^ (k - 1) / (1 - cdf μ x) ^ (k - 1)) :=
    ((measurable_const.mul ((measurable_const.sub (monotone_cdf μ).measurable).pow_const
      (k - 1))).div measurable_const)
  refine ⟨hmeas.aestronglyMeasurable,
    .of_bounded (C := (k : ℝ) / |(1 - cdf μ x) ^ (k - 1)|) (Eventually.of_forall fun y ↦ ?_)⟩
  have h0 : 0 ≤ 1 - cdf μ y := sub_nonneg.mpr (cdf_le_one μ y)
  have h1 : 1 - cdf μ y ≤ 1 := sub_le_self 1 (cdf_nonneg μ y)
  have hpow : (1 - cdf μ y) ^ (k - 1) ≤ 1 := pow_le_one₀ h0 h1
  have hpow_nonneg : 0 ≤ (1 - cdf μ y) ^ (k - 1) := pow_nonneg h0 (k - 1)
  rw [Real.norm_eq_abs, abs_div, abs_mul, Nat.abs_cast, abs_of_nonneg hpow_nonneg]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg k) hpow) (abs_nonneg _)

theorem setLIntegral_kernel_density_eq_ofReal_setIntegral
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) (x : ℝ) (S : Set ℝ) :
    ∫⁻ y in S,
        ENNReal.ofReal ((k : ℝ) * (1 - cdf μ y) ^ (k - 1) / (1 - cdf μ x) ^ (k - 1)) ∂μ =
      ENNReal.ofReal
        (∫ y in S, (k : ℝ) * (1 - cdf μ y) ^ (k - 1) / (1 - cdf μ x) ^ (k - 1) ∂μ) := by
  have hnonneg : ∀ y : ℝ,
      0 ≤ (k : ℝ) * (1 - cdf μ y) ^ (k - 1) / (1 - cdf μ x) ^ (k - 1) := fun y ↦
    div_nonneg
      (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (sub_nonneg.mpr (cdf_le_one μ y)) _))
      (pow_nonneg (sub_nonneg.mpr (cdf_le_one μ x)) _)
  exact (ofReal_integral_eq_lintegral_ofReal
    (integrable_kernel_density μ k x).integrableOn
    (Eventually.of_forall hnonneg)).symm

/-- For a probability measure $\mu$ on $\mathbb{R}$ with continuous CDF and $k \ge 1$, the
transition kernel $Q_k = \text{runningOrderStatKernel }\mu\, k$ is a Markov kernel
(Theorem 3.6). -/
theorem isMarkovKernel_runningOrderStatKernel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {k : ℕ} (hk : 1 ≤ k) :
    IsMarkovKernel (runningOrderStatKernel μ k) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [runningOrderStatKernel_apply_measurableSet μ k x MeasurableSet.univ,
    Measure.dirac_apply' x MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
    Set.univ_inter]
  by_cases hx : cdf μ x < 1
  · rw [setLIntegral_kernel_density_eq_ofReal_setIntegral μ k x (Set.Ioi x),
      integral_div, setIntegral_Ioi_one_sub_cdf_pow μ hcont hk x]
    have hpos : 0 < 1 - cdf μ x := sub_pos.mpr hx
    have hpow_eq : (1 - cdf μ x) ^ k / (1 - cdf μ x) ^ (k - 1) = 1 - cdf μ x := by
      have hk_eq : (1 - cdf μ x) ^ k = (1 - cdf μ x) ^ (k - 1) * (1 - cdf μ x) := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      rw [hk_eq, mul_div_cancel_left₀ _ (pow_ne_zero (k - 1) hpos.ne')]
    rw [hpow_eq, ← ENNReal.ofReal_add (cdf_nonneg μ x) hpos.le, add_sub_cancel,
      ENNReal.ofReal_one]
  · have hcdf1 : cdf μ x = 1 := le_antisymm (cdf_le_one μ x) (not_lt.mp hx)
    have hIoi0 : μ (Set.Ioi x) = 0 := measure_Ioi_eq_zero_of_not_cdf_lt_one hx
    have hrest0 : μ.restrict (Set.Ioi x) = 0 := Measure.restrict_eq_zero.mpr hIoi0
    rw [hcdf1, ENNReal.ofReal_one, hrest0, lintegral_zero_measure, add_zero]

/-- **Equation (2) (`\label{eq:transition-kernel-Un}`)** in real-valued form:
for $k \ge 1$, $x \in \mathbb{R}$ with $F(x) = \text{cdf }\mu(x) < 1$, and any Borel set
$A \subseteq \mathbb{R}$,
$$Q_k(x, A) = F(x)\,\delta_x(A) +
  \int_{A \cap (x, \infty)} k \frac{(1 - F(y))^{k-1}}{(1 - F(x))^{k-1}}\,dF(y).$$ -/
theorem runningOrderStatKernel_real_apply (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : cdf μ x < 1) {A : Set ℝ} (hA : MeasurableSet A) :
    (runningOrderStatKernel μ k x).real A =
      cdf μ x * (Measure.dirac x).real A +
        ∫ y in A ∩ Set.Ioi x,
          (k : ℝ) * (1 - cdf μ y) ^ (k - 1) / (1 - cdf μ x) ^ (k - 1) ∂μ := by
  have hk_pos : (0 : ℝ) ≤ k := (Nat.cast_pos.mpr hk).le
  have hx_pos : 0 ≤ 1 - cdf μ x := (sub_pos.mpr hx).le
  have hint_nonneg :
      0 ≤ ∫ y in A ∩ Set.Ioi x,
        (k : ℝ) * (1 - cdf μ y) ^ (k - 1) / (1 - cdf μ x) ^ (k - 1) ∂μ :=
    setIntegral_nonneg (hA.inter measurableSet_Ioi) fun y _ ↦
      div_nonneg
        (mul_nonneg hk_pos (pow_nonneg (sub_nonneg.mpr (cdf_le_one μ y)) _))
        (pow_nonneg hx_pos _)
  rw [measureReal_def, runningOrderStatKernel_apply_measurableSet μ k x hA,
    setLIntegral_kernel_density_eq_ofReal_setIntegral μ k x (A ∩ Set.Ioi x),
    ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (cdf_nonneg μ x),
    ENNReal.toReal_ofReal hint_nonneg, measureReal_def]

/-- Atom of $Q_k(x, \cdot)$ at $x$ (Theorem 3.6 proof, lines 505–508):
$Q_k(x, \{x\}) = F(x)$. -/
theorem runningOrderStatKernel_singleton_self (μ : Measure ℝ) (k : ℕ) (x : ℝ) :
    (runningOrderStatKernel μ k x).real {x} = cdf μ x := by
  have hemp : ({x} : Set ℝ) ∩ Set.Ioi x = ∅ := by
    ext y
    simp
  rw [measureReal_def, runningOrderStatKernel_apply_measurableSet μ k x (measurableSet_singleton x),
    hemp, Measure.restrict_empty, lintegral_zero_measure, add_zero,
    Measure.dirac_apply' x (measurableSet_singleton x),
    Set.indicator_of_mem (Set.mem_singleton x), Pi.one_apply, mul_one,
    ENNReal.toReal_ofReal (cdf_nonneg μ x)]

/-- Total mass of $Q_k(x, \cdot)$ strictly above $x$ (Theorem 3.6 proof, lines 500–503):
for $F(x) < 1$ and $k \ge 1$, $Q_k(x, (x, \infty)) = 1 - F(x)$. -/
theorem runningOrderStatKernel_Ioi_self (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : cdf μ x < 1) :
    (runningOrderStatKernel μ k x).real (Set.Ioi x) = 1 - cdf μ x := by
  rw [runningOrderStatKernel_real_apply μ hk hx measurableSet_Ioi, Set.inter_self,
    measureReal_def, Measure.dirac_apply' x measurableSet_Ioi,
    Set.indicator_of_notMem (Set.notMem_Ioi.mpr le_rfl), ENNReal.toReal_zero, mul_zero,
    zero_add, integral_div, setIntegral_Ioi_one_sub_cdf_pow μ hcont hk x]
  have hpos : 0 < 1 - cdf μ x := sub_pos.mpr hx
  have hk_eq : (1 - cdf μ x) ^ k = (1 - cdf μ x) ^ (k - 1) * (1 - cdf μ x) := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [hk_eq, mul_div_cancel_left₀ _ (pow_ne_zero (k - 1) hpos.ne')]

/-- **Equation (3) (`\label{eq:tail-kernel-Un}`)**:
for $x < y$ with $F(x) < 1$ and $k \ge 1$,
$$Q_k(x, (y, \infty)) = \frac{(1 - F(y))^k}{(1 - F(x))^{k-1}}.$$ -/
theorem runningOrderStatKernel_Ioi_of_lt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {k : ℕ} (hk : 1 ≤ k) {x y : ℝ}
    (hx : cdf μ x < 1) (hxy : x < y) :
    (runningOrderStatKernel μ k x).real (Set.Ioi y) =
      (1 - cdf μ y) ^ k / (1 - cdf μ x) ^ (k - 1) := by
  have hinter : Set.Ioi y ∩ Set.Ioi x = Set.Ioi y :=
    Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hxy.le)
  rw [runningOrderStatKernel_real_apply μ hk hx measurableSet_Ioi, hinter,
    measureReal_def, Measure.dirac_apply' x measurableSet_Ioi,
    Set.indicator_of_notMem (Set.notMem_Ioi.mpr hxy.le), ENNReal.toReal_zero, mul_zero,
    zero_add, integral_div, setIntegral_Ioi_one_sub_cdf_pow μ hcont hk y]

/-- Evaluation of $Q_k(x, (x, y])$ for $k \ge 1$ and $x < y$ with $F(x) < 1$
(Theorem 3.6 proof, lines 510–518):
$$Q_k(x, (x, y]) = \frac{(1 - F(x))^k - (1 - F(y))^k}{(1 - F(x))^{k-1}}.$$ -/
theorem runningOrderStatKernel_Ioc_of_lt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {k : ℕ} (hk : 1 ≤ k) {x y : ℝ}
    (hx : cdf μ x < 1) (hxy : x < y) :
    (runningOrderStatKernel μ k x).real (Set.Ioc x y) =
      ((1 - cdf μ x) ^ k - (1 - cdf μ y) ^ k) / (1 - cdf μ x) ^ (k - 1) := by
  have hinter : Set.Ioc x y ∩ Set.Ioi x = Set.Ioc x y :=
    Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self
  rw [runningOrderStatKernel_real_apply μ hk hx measurableSet_Ioc, hinter,
    measureReal_def, Measure.dirac_apply' x measurableSet_Ioc,
    Set.indicator_of_notMem (fun h : x ∈ Set.Ioc x y ↦ lt_irrefl x h.1),
    ENNReal.toReal_zero, mul_zero, zero_add, integral_div,
    setIntegral_Ioc_one_sub_cdf_pow μ hcont k hxy.le]

/-- **Remark 3.8 (`\label{rem:kernel-special-case-k1}`)**:
For $k = 1$, the transition kernel $Q_1$ of the running maximum process simplifies to
$Q_1(x, A) = F(x)\,\delta_x(A) + \mu(A \cap (x, \infty))$. -/
theorem runningOrderStatKernel_one_apply (μ : Measure ℝ) (x : ℝ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    runningOrderStatKernel μ 1 x A =
      ENNReal.ofReal (cdf μ x) * Measure.dirac x A + μ (A ∩ Set.Ioi x) := by
  rw [runningOrderStatKernel_apply_measurableSet μ 1 x hA]
  congr 1
  simp only [Nat.sub_self, pow_zero, Nat.cast_one, mul_one, div_one, ENNReal.ofReal_one,
    setLIntegral_one]

/-! ### 2. Markov Property of $(U_n)_{n \ge k}$ in Its Natural Filtration (Theorem 3.6) -/

private lemma sortTuple_preimage_pi_Ioi (r : ℕ) (y : ℝ) :
    sortTuple r ⁻¹' {v : Fin r → ℝ | ∀ i : Fin r, y < v i} =
      Set.univ.pi fun _ : Fin r ↦ Set.Ioi y := by
  ext w
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ioi,
    sortTuple_apply]
  refine ⟨fun h i ↦ (h ⟨0, Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i)⟩).trans_le
    ((TauCeti.orderStatistic_le_iff _ w (w i)).mpr
      (Finset.card_pos.mpr ⟨i, by simp⟩)), fun h j ↦ not_le.mp fun hle ↦ ?_⟩
  obtain ⟨l, hl⟩ := Finset.card_pos.mp
    (Nat.zero_lt_of_lt ((TauCeti.orderStatistic_le_iff j w y).mp hle))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
  exact not_lt_of_ge hl (h l)

private lemma sortedCond_Ioi_mul_measure_Ioi_eq_kernel_Ioi (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ)) {k : ℕ} (hk : 1 ≤ k)
    {x y : ℝ} (hxy : x ≤ y) :
    ((Measure.pi fun _ : Fin (k - 1) ↦ cond μ (Set.Ioi x)).map (sortTuple (k - 1)))
        {v : Fin (k - 1) → ℝ | ∀ i : Fin (k - 1), y < v i} * μ (Set.Ioi y) =
      runningOrderStatKernel μ k x (Set.Ioi y) := by
  have hinter : Set.Ioi y ∩ Set.Ioi x = Set.Ioi y :=
    Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hxy)
  have hrhs : runningOrderStatKernel μ k x (Set.Ioi y) =
      ENNReal.ofReal ((1 - cdf μ y) ^ k / (1 - cdf μ x) ^ (k - 1)) := by
    rw [runningOrderStatKernel_apply_measurableSet μ k x measurableSet_Ioi,
      Measure.dirac_apply' x measurableSet_Ioi,
      Set.indicator_of_notMem (Set.notMem_Ioi.mpr hxy), mul_zero, zero_add, hinter,
      setLIntegral_kernel_density_eq_ofReal_setIntegral μ k x (Set.Ioi y),
      integral_div, setIntegral_Ioi_one_sub_cdf_pow μ hcont hk y]
  rw [hrhs]
  by_cases hy : cdf μ y < 1
  · have hx : cdf μ x < 1 := (monotone_cdf μ hxy).trans_lt hy
    let _ : IsProbabilityMeasure (cond μ (Set.Ioi x)) := isProbabilityMeasure_cond_Ioi hx
    have hS : MeasurableSet {v : Fin (k - 1) → ℝ | ∀ i : Fin (k - 1), y < v i} := by
      rw [show {v : Fin (k - 1) → ℝ | ∀ i : Fin (k - 1), y < v i} =
        Set.univ.pi fun _ : Fin (k - 1) ↦ Set.Ioi y by ext v; simp]
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
    rw [Measure.map_apply (measurable_sortTuple (k - 1)) hS, sortTuple_preimage_pi_Ioi,
      Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      cond_apply measurableSet_Ioi, Set.inter_comm (Set.Ioi x), hinter]
    have hIoi (z : ℝ) : μ (Set.Ioi z) = ENNReal.ofReal (1 - cdf μ z) := by
      rw [← ofReal_measureReal, Measure.measureReal_Ioi_eq_one_sub_cdf]
    have hx_pos : 0 < 1 - cdf μ x := sub_pos.mpr hx
    have hy_nonneg : 0 ≤ 1 - cdf μ y := sub_nonneg.mpr (cdf_le_one μ y)
    rw [hIoi x, hIoi y, ← ENNReal.ofReal_inv_of_pos hx_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hx_pos.le), ← div_eq_inv_mul,
      ← ENNReal.ofReal_pow (div_nonneg hy_nonneg hx_pos.le),
      ← ENNReal.ofReal_mul (pow_nonneg (div_nonneg hy_nonneg hx_pos.le) _),
      div_pow, div_mul_eq_mul_div, ← pow_succ, Nat.sub_add_cancel hk]
  · have hy1 : cdf μ y = 1 := le_antisymm (cdf_le_one μ y) (not_lt.mp hy)
    rw [measure_Ioi_eq_zero_of_not_cdf_lt_one hy, mul_zero, hy1, sub_self,
      zero_pow (by omega), zero_div, ENNReal.ofReal_zero]

private lemma runningOrderStatKernel_Ioi_eq_one_of_lt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {k : ℕ} (hk : 1 ≤ k) {x y : ℝ} (hyx : y < x) :
    runningOrderStatKernel μ k x (Set.Ioi y) = 1 := by
  let _ : IsMarkovKernel (runningOrderStatKernel μ k) :=
    isMarkovKernel_runningOrderStatKernel μ hcont hk
  have hinter : Set.Ioi y ∩ Set.Ioi x = Set.univ ∩ Set.Ioi x := by
    rw [Set.univ_inter, Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hyx.le)]
  have hdirac : Measure.dirac x (Set.Ioi y) = Measure.dirac x Set.univ := by
    rw [Measure.dirac_apply' x measurableSet_Ioi, Measure.dirac_apply' x MeasurableSet.univ,
      Set.indicator_of_mem hyx, Set.indicator_univ]
  rw [runningOrderStatKernel_apply_measurableSet μ k x measurableSet_Ioi, hdirac, hinter,
    ← runningOrderStatKernel_apply_measurableSet μ k x MeasurableSet.univ, measure_univ]

private lemma measure_inter_runningKthOrderStat_add_one_gt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {E : Set Ω}
    (hE : MeasurableSet[MeasurableSpace.comap
      (fun ω (i : Fin (n - k + 1)) ↦ runningKthOrderStat X k (k + i.1) ω) inferInstance] E)
    (y : ℝ) :
    P (E ∩ {ω | y < runningKthOrderStat X k (n + 1) ω}) =
      ∫⁻ ω in E, runningOrderStatKernel (P.map (X 0)) k
        (runningKthOrderStat X k n ω) (Set.Ioi y) ∂P := by
  let μ : Measure ℝ := P.map (X 0)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  let hist : Ω → Fin (n - k + 1) → ℝ := fun ω i ↦ runningKthOrderStat X k (k + i.1) ω
  have hhist_meas : Measurable hist :=
    measurable_pi_iff.mpr fun i ↦ measurable_runningKthOrderStat hmeas k (k + i.1)
  have hlast (ω : Ω) : hist ω ⟨n - k, by omega⟩ = runningKthOrderStat X k n ω := by
    dsimp [hist]; rw [Nat.add_sub_of_le hkn]
  obtain ⟨H, hH, rfl⟩ := hE
  let H_gt : Set (Fin (n - k + 1) → ℝ) := H ∩ {w | y < w ⟨n - k, by omega⟩}
  let H_le : Set (Fin (n - k + 1) → ℝ) := H ∩ {w | w ⟨n - k, by omega⟩ ≤ y}
  have hH_gt : MeasurableSet H_gt :=
    hH.inter (measurableSet_Ioi.preimage (measurable_pi_apply _))
  have hH_le : MeasurableSet H_le :=
    hH.inter (measurableSet_Iic.preimage (measurable_pi_apply _))
  let E_gt : Set Ω := hist ⁻¹' H_gt
  let E_le : Set Ω := hist ⁻¹' H_le
  have hE_gt_meas : MeasurableSet E_gt := hH_gt.preimage hhist_meas
  have hE_le_meas : MeasurableSet E_le := hH_le.preimage hhist_meas
  have hdisj : Disjoint E_gt E_le :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦
      not_lt_of_ge (show hist ω ⟨n - k, by omega⟩ ≤ y from h2.2)
        (show y < hist ω ⟨n - k, by omega⟩ from h1.2)
  have hunion : E_gt ∪ E_le = hist ⁻¹' H := by
    ext ω; simp only [E_gt, E_le, H_gt, H_le, Set.mem_union, Set.mem_preimage, Set.mem_inter_iff,
      Set.mem_ofPred_eq]; exact ⟨fun h ↦ h.elim And.left And.left,
        fun h ↦ (lt_or_ge y (hist ω ⟨n - k, by omega⟩)).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
  have hgt_eq : P (E_gt ∩ {ω | y < runningKthOrderStat X k (n + 1) ω}) =
      ∫⁻ ω in E_gt, runningOrderStatKernel μ k (runningKthOrderStat X k n ω) (Set.Ioi y) ∂P := by
    have hinter : E_gt ∩ {ω | y < runningKthOrderStat X k (n + 1) ω} = E_gt :=
      Set.inter_eq_left.mpr fun ω hω ↦ by
        have hlt : y < runningKthOrderStat X k n ω := by rw [← hlast ω]; exact hω.2
        exact hlt.trans_le (runningKthOrderStat_le_add_one X hk hkn ω)
    rw [hinter, ← setLIntegral_one E_gt]
    refine setLIntegral_congr_fun hE_gt_meas fun ω hω ↦ ?_
    have hlt : y < runningKthOrderStat X k n ω := by rw [← hlast ω]; exact hω.2
    exact (runningOrderStatKernel_Ioi_eq_one_of_lt μ hcont hk hlt).symm
  have hle_eq : P (E_le ∩ {ω | y < runningKthOrderStat X k (n + 1) ω}) =
      ∫⁻ ω in E_le, runningOrderStatKernel μ k (runningKthOrderStat X k n ω) (Set.Ioi y) ∂P := by
    let S_y : Set (Fin (k - 1) → ℝ) := {v | ∀ i : Fin (k - 1), y < v i}
    have hS_y : MeasurableSet S_y := by
      rw [show S_y = Set.univ.pi fun _ : Fin (k - 1) ↦ Set.Ioi y by ext v; simp [S_y]]
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
    let F_le : Set Ω := E_le ∩
      {ω | (runningKthOrderStat X k n ω, strictlyUpperOrderStatVec X k n ω) ∈ Set.univ ×ˢ S_y}
    have hsplit : E_le ∩ {ω | y < runningKthOrderStat X k (n + 1) ω} =
        F_le ∩ (X n ⁻¹' Set.Ioi y) := by
      ext ω
      simp only [F_le, E_le, H_le, S_y, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
        Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ioi, hlast ω]
      refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ?_, fun ⟨⟨⟨h1, h2⟩, h4⟩, h3⟩ ↦
        ⟨⟨h1, h2⟩, (lt_runningKthOrderStat_add_one_iff X hk hkn h2).mpr ⟨h3, h4⟩⟩⟩
      have hiff := (lt_runningKthOrderStat_add_one_iff X hk hkn h2).mp h3
      exact ⟨⟨⟨h1, h2⟩, hiff.2⟩, hiff.1⟩
    let histUpFromPrefix : (Fin n → ℝ) → (Fin (n - k + 1) → ℝ) × (Fin (k - 1) → ℝ) :=
      fun w ↦ (fun i : Fin (n - k + 1) ↦
        TauCeti.orderStatistic ⟨i.1, by omega⟩
          (fun j : Fin (k + i.1) ↦ w ⟨j.1, by omega⟩),
        fun l : Fin (k - 1) ↦ TauCeti.orderStatistic ⟨n - k + 1 + l.1, by omega⟩ w)
    have hhistUp_meas : Measurable histUpFromPrefix :=
      (measurable_pi_iff.mpr fun i : Fin (n - k + 1) ↦ (TauCeti.measurable_orderStatistic _).comp
        (measurable_pi_iff.mpr fun j : Fin (k + i.1) ↦
          measurable_pi_apply (⟨j.1, by omega⟩ : Fin n))).prodMk
      (measurable_pi_iff.mpr fun _ ↦ TauCeti.measurable_orderStatistic _)
    have hF_pre : F_le = (fun ω (j : Fin n) ↦ X j ω) ⁻¹'
        (histUpFromPrefix ⁻¹' (H_le ×ˢ S_y)) := by
      ext ω
      simp only [F_le, E_le, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
        Set.mem_prod, Set.mem_univ, true_and]
      have h1 : hist ω = (histUpFromPrefix (fun j : Fin n ↦ X j ω)).1 := by
        funext i
        have hi : i.1 < n - k + 1 := i.isLt
        dsimp [hist, histUpFromPrefix]
        rw [runningKthOrderStat_eq_orderStatistic X hk (Nat.le_add_right k i.1) ω]
        exact congrArg (fun idx ↦ TauCeti.orderStatistic idx _) (Fin.ext (by dsimp; omega))
      have h2 : strictlyUpperOrderStatVec X k n ω =
          (histUpFromPrefix (fun j : Fin n ↦ X j ω)).2 :=
        funext fun l ↦ strictlyUpperOrderStatVec_eq_orderStatistic X hk hkn ω l
      rw [h1, h2]
    have hind : P (F_le ∩ (X n ⁻¹' Set.Ioi y)) = P F_le * P (X n ⁻¹' Set.Ioi y) := by
      rw [hF_pre]
      exact (hindep.indepFun_prefix hmeas n).measure_inter_preimage_eq_mul _ _
        ((hH_le.prod hS_y).preimage hhistUp_meas) measurableSet_Ioi
    have hXn : P (X n ⁻¹' Set.Ioi y) = μ (Set.Ioi y) := by
      rw [← Measure.map_apply (hmeas n) measurableSet_Ioi, (hident n).map_eq]
    let _ : NullSingletonClass μ :=
      ⟨fun z ↦ (Measure.continuousAt_cdf_iff μ z).mp hcont.continuousAt⟩
    have hslice_meas : Measurable (fun ω : Ω ↦
        ((Measure.pi fun _ : Fin (k - 1) ↦
          cond (P.map (X 0)) (Set.Ioi (runningKthOrderStat X k n ω))).map (sortTuple (k - 1)))
          {v : Fin (k - 1) → ℝ | (runningKthOrderStat X k n ω, v) ∈ Set.univ ×ˢ S_y}) :=
      (measurable_sortedCondSlice μ (k - 1)
        (MeasurableSet.univ.prod hS_y)).comp (measurable_runningKthOrderStat hmeas k n)
    rw [hsplit, hind, hXn,
      measure_runningOrderStatHistory_and_strictlyUpper_eq_lintegral
        hindep hident hmeas hcont hk hkn ⟨H_le, hH_le, rfl⟩ (MeasurableSet.univ.prod hS_y),
      ← lintegral_mul_const _ hslice_meas]
    refine setLIntegral_congr_fun hE_le_meas fun ω hω ↦ ?_
    have hle_ω : runningKthOrderStat X k n ω ≤ y := by rw [← hlast ω]; exact hω.2
    simpa only [Set.mem_prod, Set.mem_univ, true_and, Set.ofPred_mem_eq, S_y] using
      sortedCond_Ioi_mul_measure_Ioi_eq_kernel_Ioi μ hcont hk hle_ω
  have hunion_inter : (hist ⁻¹' H) ∩ {ω | y < runningKthOrderStat X k (n + 1) ω} =
      (E_gt ∩ {ω | y < runningKthOrderStat X k (n + 1) ω}) ∪
        (E_le ∩ {ω | y < runningKthOrderStat X k (n + 1) ω}) := by
    rw [← hunion, Set.union_inter_distrib_right]
  have hgt_set_meas : MeasurableSet {ω | y < runningKthOrderStat X k (n + 1) ω} :=
    measurableSet_lt measurable_const (measurable_runningKthOrderStat hmeas k (n + 1))
  change P ((hist ⁻¹' H) ∩ {ω | y < runningKthOrderStat X k (n + 1) ω}) =
    ∫⁻ ω in hist ⁻¹' H, runningOrderStatKernel μ k (runningKthOrderStat X k n ω) (Set.Ioi y) ∂P
  rw [hunion_inter, measure_union (hdisj.mono Set.inter_subset_left Set.inter_subset_left)
    (hE_le_meas.inter hgt_set_meas),
    ← hunion, lintegral_union hE_le_meas hdisj, hgt_eq, hle_eq]

private lemma measure_inter_runningKthOrderStat_add_one_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {E : Set Ω}
    (hE : MeasurableSet[MeasurableSpace.comap
      (fun ω (i : Fin (n - k + 1)) ↦ runningKthOrderStat X k (k + i.1) ω) inferInstance] E)
    (y : ℝ) :
    P (E ∩ {ω | runningKthOrderStat X k (n + 1) ω ≤ y}) =
      ∫⁻ ω in E, runningOrderStatKernel (P.map (X 0)) k
        (runningKthOrderStat X k n ω) (Set.Iic y) ∂P := by
  let μ : Measure ℝ := P.map (X 0)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  let _ : IsMarkovKernel (runningOrderStatKernel μ k) :=
    isMarkovKernel_runningOrderStatKernel μ hcont hk
  have hE_meas : MeasurableSet E :=
    (Measurable.comap_le (measurable_pi_iff.mpr fun i : Fin (n - k + 1) ↦
      measurable_runningKthOrderStat hmeas k (k + i.1))) E hE
  have hU0 : Measurable (runningKthOrderStat X k n) := measurable_runningKthOrderStat hmeas k n
  have hU1 : Measurable (runningKthOrderStat X k (n + 1)) :=
    measurable_runningKthOrderStat hmeas k (n + 1)
  have hlhs : P (E ∩ {ω | runningKthOrderStat X k (n + 1) ω ≤ y}) +
      P (E ∩ {ω | y < runningKthOrderStat X k (n + 1) ω}) = P E := by
    have hdisj_y : Disjoint (E ∩ {ω | runningKthOrderStat X k (n + 1) ω ≤ y})
        (E ∩ {ω | y < runningKthOrderStat X k (n + 1) ω}) :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦
        not_lt_of_ge (show runningKthOrderStat X k (n + 1) ω ≤ y from h1.2)
          (show y < runningKthOrderStat X k (n + 1) ω from h2.2)
    rw [← measure_union hdisj_y (hE_meas.inter (measurableSet_lt measurable_const hU1))]
    congr 1; ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun h ↦ (le_or_gt (runningKthOrderStat X k (n + 1) ω) y).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
  have hrhs :
      (∫⁻ ω in E, runningOrderStatKernel μ k (runningKthOrderStat X k n ω) (Set.Iic y) ∂P) +
        (∫⁻ ω in E, runningOrderStatKernel μ k (runningKthOrderStat X k n ω) (Set.Ioi y) ∂P) =
      P E := by
    have hmeas_Iic : Measurable (fun ω ↦
        runningOrderStatKernel μ k (runningKthOrderStat X k n ω) (Set.Iic y)) :=
      (Kernel.measurable_coe _ measurableSet_Iic).comp hU0
    rw [← lintegral_add_left hmeas_Iic]
    have hsum (ω : Ω) :
        runningOrderStatKernel μ k (runningKthOrderStat X k n ω) (Set.Iic y) +
          runningOrderStatKernel μ k (runningKthOrderStat X k n ω) (Set.Ioi y) = 1 := by
      have hdisj_real : Disjoint (Set.Iic y) (Set.Ioi y) :=
        Set.disjoint_left.mpr fun z (h1 : z ≤ y) (h2 : y < z) ↦ not_lt_of_ge h1 h2
      rw [← measure_union hdisj_real measurableSet_Ioi, Set.Iic_union_Ioi, measure_univ]
    simp_rw [hsum, setLIntegral_one]
  rw [measure_inter_runningKthOrderStat_add_one_gt hindep hident hmeas hcont hk hkn hE y] at hlhs
  have hfin :
      (∫⁻ ω in E, runningOrderStatKernel μ k (runningKthOrderStat X k n ω) (Set.Ioi y) ∂P) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top P E) (by rw [← hrhs]; exact le_add_self)
  exact (ENNReal.add_left_inj hfin).mp (hlhs.trans hrhs.symm)

private lemma map_runningKthOrderStat_prefix_succ_eq_compProd
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    P.map (fun ω ↦ ((fun i : Fin (m + 1) ↦ runningKthOrderStat X k (k + i.1) ω),
        runningKthOrderStat X k (k + (m + 1)) ω)) =
      TauCeti.Probability.prefixLaw P (fun m ω ↦ runningKthOrderStat X k (k + m) ω) (m + 1) ⊗ₘ
        (runningOrderStatKernel (P.map (X 0)) k).comap
          (fun w : Fin (m + 1) → ℝ ↦ w (Fin.last m)) (measurable_pi_apply (Fin.last m)) := by
  let μ : Measure ℝ := P.map (X 0)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  let _ : IsMarkovKernel (runningOrderStatKernel μ k) :=
    isMarkovKernel_runningOrderStatKernel μ hcont hk
  let Y : ℕ → Ω → ℝ := fun r ω ↦ runningKthOrderStat X k (k + r) ω
  have hY (r : ℕ) : Measurable (Y r) := measurable_runningKthOrderStat hmeas k (k + r)
  have hpre : Measurable fun ω (i : Fin (m + 1)) ↦ Y i ω := measurable_pi_iff.mpr fun i ↦ hY i
  refine Measure.ext_prod fun {A C} hA hC ↦ ?_
  let E : Set Ω := (fun ω (i : Fin (m + 1)) ↦ Y i ω) ⁻¹' A
  have hE_meas : MeasurableSet E := hA.preimage hpre
  have hE_comap : MeasurableSet[MeasurableSpace.comap
      (fun ω (i : Fin ((k + m) - k + 1)) ↦ runningKthOrderStat X k (k + i.1) ω) inferInstance]
      E := by
    let castW : (Fin ((k + m) - k + 1) → ℝ) → (Fin (m + 1) → ℝ) :=
      fun w i ↦ w ⟨i.1, by omega⟩
    have hcastW : Measurable castW := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    exact ⟨castW ⁻¹' A, hA.preimage hcastW, rfl⟩
  let ν₁ : Measure ℝ := (P.restrict E).map (Y (m + 1))
  let ν₂ : Measure ℝ := ((P.restrict E).map (Y m)).bind (runningOrderStatKernel μ k)
  have hν₁ {S : Set ℝ} (hS : MeasurableSet S) : ν₁ S = P (E ∩ (Y (m + 1) ⁻¹' S)) := by
    rw [Measure.map_apply (hY (m + 1)) hS, Measure.restrict_apply (hS.preimage (hY (m + 1))),
      Set.inter_comm]
  have hν₂ {S : Set ℝ} (hS : MeasurableSet S) :
      ν₂ S = ∫⁻ ω in E, runningOrderStatKernel μ k (Y m ω) S ∂P := by
    rw [Measure.bind_apply hS (Kernel.aemeasurable _),
      lintegral_map (Kernel.measurable_coe _ hS) (hY m)]
  have hν_eq : ν₁ = ν₂ := Measure.ext_of_Iic ν₁ ν₂ fun y ↦ by
    rw [hν₁ measurableSet_Iic, hν₂ measurableSet_Iic]
    have hle := measure_inter_runningKthOrderStat_add_one_le hindep hident hmeas hcont hk
      (Nat.le_add_right k m) hE_comap y
    have hset : Y (m + 1) ⁻¹' Set.Iic y = {ω | runningKthOrderStat X k (k + m + 1) ω ≤ y} := by
      ext ω
      simp only [Y, Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, Nat.add_assoc]
    rw [hset]
    exact hle
  rw [Measure.map_apply (hpre.prodMk (hY (m + 1))) (hA.prod hC),
    TauCeti.Probability.prefixLaw_compProd_apply_prod (runningOrderStatKernel μ k) hY m hA hC,
    show (fun ω ↦ ((fun i : Fin (m + 1) ↦ Y i ω), Y (m + 1) ω)) ⁻¹' (A ×ˢ C) =
      E ∩ (Y (m + 1) ⁻¹' C) from rfl,
    ← hν₁ hC, ← hν₂ hC, hν_eq]

/-- **Theorem 3.6 (`\label{thm:transition-kernel-Un}`, path-law form)**:
For i.i.d. observations $X_0, X_1, \dots$ with continuous common distribution function
$F = \text{cdf }(P.\text{map }(X_0))$ and $k \ge 1$, the shifted process
$m \mapsto U_{k+m} = X_{m+1:k+m}$ has the homogeneous Markov-chain path law with initial law
$P.\text{map }(U_k)$ and transition kernel
$Q_k = \text{runningOrderStatKernel }(P.\text{map }(X_0))\, k$. -/
theorem hasLaw_runningKthOrderStat_markovChainLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {k : ℕ} (hk : 1 ≤ k) :
    have : IsProbabilityMeasure (P.map (X 0)) :=
      (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
    have : IsMarkovKernel (runningOrderStatKernel (P.map (X 0)) k) :=
      isMarkovKernel_runningOrderStatKernel (P.map (X 0)) hcont hk
    HasLaw (fun ω m ↦ runningKthOrderStat X k (k + m) ω)
      (TauCeti.Probability.markovChainLaw (P.map (runningKthOrderStat X k k))
        (runningOrderStatKernel (P.map (X 0)) k)) P := by
  let _ : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  let _ : IsMarkovKernel (runningOrderStatKernel (P.map (X 0)) k) :=
    isMarkovKernel_runningOrderStatKernel (P.map (X 0)) hcont hk
  let _ : IsProbabilityMeasure (P.map (runningKthOrderStat X k k)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_runningKthOrderStat hmeas k k).aemeasurable).mpr inferInstance
  rw [TauCeti.Probability.hasLaw_markovChainLaw_iff
    (P.map (runningKthOrderStat X k k)) (runningOrderStatKernel (P.map (X 0)) k)
    (fun m ↦ (measurable_runningKthOrderStat hmeas k (k + m)).aemeasurable)]
  exact ⟨by simp, fun m ↦
    map_runningKthOrderStat_prefix_succ_eq_compProd hindep hident hmeas hcont hk m⟩

/-- **Theorem 3.6 (`\label{thm:transition-kernel-Un}`, filtered Markov-chain form)**:
The process $(U_{k+m})_{m \ge 0}$ is a homogeneous Markov chain with transition kernel
$Q_k = \text{runningOrderStatKernel }(P.\text{map }(X_0))\, k$ with respect to its natural
filtration. -/
theorem isMarkovChain_runningKthOrderStat
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {k : ℕ} (hk : 1 ≤ k) :
    have : IsProbabilityMeasure (P.map (X 0)) :=
      (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
    have : IsMarkovKernel (runningOrderStatKernel (P.map (X 0)) k) :=
      isMarkovKernel_runningOrderStatKernel (P.map (X 0)) hcont hk
    TauCeti.Probability.IsMarkovChain
      (Filtration.natural (fun m ↦ runningKthOrderStat X k (k + m))
        (fun m ↦ (measurable_runningKthOrderStat hmeas k (k + m)).stronglyMeasurable))
      (fun m ↦ runningKthOrderStat X k (k + m))
      (runningOrderStatKernel (P.map (X 0)) k) P := by
  let _ : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  let _ : IsMarkovKernel (runningOrderStatKernel (P.map (X 0)) k) :=
    isMarkovKernel_runningOrderStatKernel (P.map (X 0)) hcont hk
  let Y : ℕ → Ω → ℝ := fun m ω ↦ runningKthOrderStat X k (k + m) ω
  have hY_sm (m : ℕ) : StronglyMeasurable (Y m) :=
    (measurable_runningKthOrderStat hmeas k (k + m)).stronglyMeasurable
  have hY (m : ℕ) : Measurable (Y m) := (hY_sm m).measurable
  have hℱ := Filtration.natural_eq_comap_prefix Y hY_sm
  have hpre (m : ℕ) : Measurable (fun ω (i : Fin (m + 1)) ↦ Y i ω) :=
    Measurable.of_eval fun i ↦ hY i
  refine ⟨Filtration.adapted_of_eq_comap_prefix hℱ, fun m f hf hb ↦ ?_⟩
  obtain ⟨C, hC⟩ := hb
  have hi : Integrable (fun ω ↦ f (Y (m + 1) ω)) P :=
    ⟨(hf.comp (hY (m + 1))).aestronglyMeasurable,
      .of_bounded (Eventually.of_forall fun ω ↦ hC (Y (m + 1) ω))⟩
  rw [hℱ m]
  have hd := condExp_ae_eq_integral_condDistrib (hpre m) (hY (m + 1)).aemeasurable
    hf.stronglyMeasurable hi
  have heq := condDistrib_ae_eq_of_measure_eq_compProd (hpre m).aemeasurable
    (hY (m + 1)).aemeasurable (by
      simpa only [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def] using
        map_runningKthOrderStat_prefix_succ_eq_compProd hindep hident hmeas hcont hk m)
  filter_upwards [hd, ae_of_ae_map (hpre m).aemeasurable heq] with ω hω hκ
  simpa only [hκ, Kernel.comap_apply, Fin.val_last] using hω

/-- **Remark 3.7 (`\label{rem:kernel-special-case-k1Markov}`)**:
Conditionally on the full observation $\sigma$-algebra $\mathcal{F}_n = \sigma(X_1, \dots, X_n)$,
for $1 \le k \le n$ and $y \ge U_n(\omega)$, the conditional probability that $U_{n+1} > y$ depends
on the strictly upper order statistics $(X_{n-k+2:n}, \dots, X_{n:n})$ via
$$\mathbb{P}(U_{n+1} > y \mid \mathcal{F}_n)(\omega) =
  (1 - F(y))\,\mathbf{1}_{\{X_{n-k+2:n}(\omega) > y, \dots, X_{n:n}(\omega) > y\}}.$$ -/
theorem condExp_runningKthOrderStat_Ioi_obsSigma
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (y : ℝ) :
    ∀ᵐ ω ∂P, runningKthOrderStat X k n ω ≤ y →
      P[(runningKthOrderStat X k (n + 1) ⁻¹' Set.Ioi y).indicator (fun _ ↦ (1 : ℝ)) |
        obsSigma X n] ω =
      (1 - cdf (P.map (X 0)) y) *
        {z : Fin (k - 1) → ℝ | ∀ i : Fin (k - 1), y < z i}.indicator (fun _ ↦ (1 : ℝ))
          (strictlyUpperOrderStatVec X k n ω) := by
  let _ : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  let f : (Fin k → ℝ) × ℝ → ℝ :=
    fun p ↦ (Set.Ioi y).indicator (fun _ ↦ (1 : ℝ)) (updateUpperVec k p ⟨0, hk⟩)
  have hf_meas : Measurable f :=
    (measurable_const.indicator measurableSet_Ioi).comp
      ((measurable_pi_apply _).comp (measurable_updateUpperVec k))
  have hf_eq : (fun ω ↦ f (upperOrderStatVec X k n ω, X n ω)) =
      (runningKthOrderStat X k (n + 1) ⁻¹' Set.Ioi y).indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω
    dsimp [f]
    rw [← upperOrderStatVec_add_one X hkn ω, upperOrderStatVec_zero X hk ω]
    rfl
  have hint : Integrable (fun ω ↦ f (upperOrderStatVec X k n ω, X n ω)) P := by
    rw [hf_eq]
    exact (integrable_const (1 : ℝ)).indicator
      (measurableSet_Ioi.preimage (measurable_runningKthOrderStat hmeas k (n + 1)))
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (obsSigma_le hmeas n) (measurable_obsSigma_upperOrderStatVec X k n) (hmeas n)
    (indep_obs_obsSigma hindep hmeas n) hf_meas.stronglyMeasurable hint
  rw [hf_eq] at hce
  filter_upwards [hce] with ω hω hle
  rw [hω, (hident n).map_eq]
  have hle' : upperOrderStatVec X k n ω ⟨0, hk⟩ ≤ y := by
    simpa only [upperOrderStatVec_zero X hk ω] using hle
  have hprod (x : ℝ) : f (upperOrderStatVec X k n ω, x) =
      {z : Fin (k - 1) → ℝ | ∀ i : Fin (k - 1), y < z i}.indicator (fun _ ↦ (1 : ℝ))
        (strictlyUpperOrderStatVec X k n ω) *
      (Set.Ioi y).indicator (fun _ ↦ (1 : ℝ)) x := by
    dsimp [f]
    have hiff : updateUpperVec k (upperOrderStatVec X k n ω, x) ⟨0, hk⟩ ∈ Set.Ioi y ↔
        (∀ i : Fin (k - 1), y < strictlyUpperOrderStatVec X k n ω i) ∧ x ∈ Set.Ioi y := by
      rw [Set.mem_Ioi, lt_updateUpperVec_zero_iff hk hle', and_comm]
      simp_rw [strictlyUpperOrderStatVec_eq_upperOrderStatVec_succ X hk hkn ω, Set.mem_Ioi]
    by_cases h1 : ∀ i : Fin (k - 1), y < strictlyUpperOrderStatVec X k n ω i <;>
      by_cases h2 : x ∈ Set.Ioi y
    · rw [Set.indicator_of_mem (hiff.mpr ⟨h1, h2⟩), Set.indicator_of_mem h1,
        Set.indicator_of_mem h2, mul_one]
    · rw [Set.indicator_of_notMem (fun h ↦ h2 (hiff.mp h).2), Set.indicator_of_notMem h2, mul_zero]
    · rw [Set.indicator_of_notMem (fun h ↦ h1 (hiff.mp h).1), Set.indicator_of_notMem h1, zero_mul]
    · rw [Set.indicator_of_notMem (fun h ↦ h1 (hiff.mp h).1), Set.indicator_of_notMem h1, zero_mul]
  simp_rw [hprod]
  rw [integral_const_mul, integral_indicator_const (1 : ℝ) measurableSet_Ioi, smul_eq_mul,
    mul_one, Measure.measureReal_Ioi_eq_one_sub_cdf, mul_comm]

/-- **Remark 3.7 (`\label{rem:kernel-special-case-k1Markov}`, non-Markovianity w.r.t.
$\mathcal{F}_n$)**: For every $k \ge 2$, on the canonical i.i.d. $\text{Uniform}(0, 1)$ coordinate
sequence $X_n(\omega) = \omega_n$, the running order-statistic process $(U_{k+m})_{m \ge 0}$ is not
a Markov chain with respect to the full observation filtration $(\mathcal{F}_{k+m})_{m \ge 0}$,
where $\mathcal{F}_n = \sigma(X_1, \dots, X_n)$. -/
theorem not_isMarkovChain_runningKthOrderStat_obsFiltrationShift {k : ℕ} (hk : 2 ≤ k) :
    let P : Measure (ℕ → ℝ) :=
      Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1
    let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
    ∀ (κ : Kernel ℝ ℝ) [IsMarkovKernel κ],
      ¬ TauCeti.Probability.IsMarkovChain
          (obsFiltrationShift X (fun j ↦ measurable_pi_apply j) k)
          (fun m ↦ runningKthOrderStat X k (k + m)) κ P := by
  dsimp only
  intro κ _ hMC
  let μ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  have hmeas : ∀ j, Measurable (X j) := fun j ↦ measurable_pi_apply j
  have hindep : iIndepFun X P := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)
  let f : ℝ → ℝ := (Set.Ioi (1 / 2 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
  let φ : ℝ → ℝ := fun u ↦ ∫ z, f z ∂κ u
  have hf : Measurable f := measurable_const.indicator measurableSet_Ioi
  have hf_bd (z : ℝ) : ‖f z‖ ≤ 1 := by
    dsimp [f]
    rw [Set.indicator_apply]
    split_ifs <;> norm_num
  have hb : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C := ⟨1, hf_bd⟩
  have hφ_meas : Measurable φ := hf.stronglyMeasurable.integral_kernel.measurable
  have hφ_bd (u : ℝ) : ‖φ u‖ ≤ 1 := by
    simpa [φ] using norm_integral_le_of_norm_le_const (μ := κ u) (Eventually.of_forall hf_bd)
  have hcond := hMC.condExp_eq 0 f hf hb
  simp only [Nat.add_zero, obsFiltrationShift_apply] at hcond
  let U0 : (ℕ → ℝ) → ℝ := runningKthOrderStat X k k
  let U1 : (ℕ → ℝ) → ℝ := runningKthOrderStat X k (k + 1)
  have hU1_int : Integrable (fun ω ↦ f (U1 ω)) P :=
    ⟨(hf.comp (measurable_runningKthOrderStat hmeas k (k + 1))).aestronglyMeasurable,
      .of_bounded (C := 1) (Eventually.of_forall fun ω ↦ hf_bd (U1 ω))⟩
  let A0 : Set ℝ := Set.Ioo (0 : ℝ) (1 / 4)
  let B1 : Set ℝ := Set.Ioo (1 / 4 : ℝ) (1 / 2)
  let B2 : Set ℝ := Set.Ioo (1 / 2 : ℝ) 1
  let S1 : Set (ℕ → ℝ) := {ω | ω 0 ∈ A0 ∧ ∀ i : Fin (k - 1), ω (i.1 + 1) ∈ B1}
  let S2 : Set (ℕ → ℝ) := {ω | ω 0 ∈ A0 ∧ ∀ i : Fin (k - 1), ω (i.1 + 1) ∈ B2}
  have hS_obs (I : Set ℝ) (hI : MeasurableSet I) :
      MeasurableSet[obsSigma X k] {ω | ω 0 ∈ A0 ∧ ∀ i : Fin (k - 1), ω (i.1 + 1) ∈ I} := by
    have hprefix : Measurable[obsSigma X k] (fun ω (j : Fin k) ↦ X j ω) :=
      comap_measurable _
    have hpre : {ω : ℕ → ℝ | ω 0 ∈ A0 ∧ ∀ i : Fin (k - 1), ω (i.1 + 1) ∈ I} =
        (fun ω (j : Fin k) ↦ X j ω) ⁻¹'
          ({v : Fin k → ℝ | v ⟨0, by omega⟩ ∈ A0} ∩
            ⋂ i : Fin (k - 1), (fun v : Fin k → ℝ ↦ v ⟨i.1 + 1, by omega⟩) ⁻¹' I) := by
      ext ω
      simp [X]
    rw [hpre]
    exact ((measurableSet_Ioo.preimage (measurable_pi_apply _)).inter
      (MeasurableSet.iInter fun i ↦ hI.preimage (measurable_pi_apply _))).preimage hprefix
  have hS1_obs : MeasurableSet[obsSigma X k] S1 := hS_obs B1 measurableSet_Ioo
  have hS2_obs : MeasurableSet[obsSigma X k] S2 := hS_obs B2 measurableSet_Ioo
  have hS1_meas : MeasurableSet S1 := (obsSigma_le hmeas k) _ hS1_obs
  have hS2_meas : MeasurableSet S2 := (obsSigma_le hmeas k) _ hS2_obs
  have hU0_eq_of (I : Set ℝ) (hI : ∀ y ∈ I, (1 / 4 : ℝ) < y)
      {ω : ℕ → ℝ} (hω : ω 0 ∈ A0 ∧ ∀ i : Fin (k - 1), ω (i.1 + 1) ∈ I) :
      U0 ω = ω 0 := by
    dsimp [U0]
    rw [runningKthOrderStat_eq_orderStatistic X (by omega : 1 ≤ k) le_rfl ω]
    have : NeZero k := ⟨by omega⟩
    simp only [Nat.sub_self]
    change TauCeti.orderStatistic (0 : Fin k) (fun j : Fin k ↦ ω j.1) = ω 0
    rw [TauCeti.orderStatistic_zero]
    refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ (0 : Fin k)))
      (Finset.le_inf' _ _ fun j _ ↦ ?_)
    by_cases hj : j.1 = 0
    · rw [hj]
    · have hj_mem := hω.2 ⟨j.1 - 1, by omega⟩
      simp only [show j.1 - 1 + 1 = j.1 by omega] at hj_mem
      exact (hω.1.2.trans (hI _ hj_mem)).le
  have hU1_le_S1 {ω : ℕ → ℝ} (hω : ω ∈ S1) : U1 ω ≤ 1 / 2 := by
    dsimp [U1]
    rw [runningKthOrderStat_eq_orderStatistic X (by omega : 1 ≤ k) (by omega : k ≤ k + 1) ω]
    have hk1 : k + 1 - k = 1 := by omega
    rw [show (⟨k + 1 - k, by omega⟩ : Fin (k + 1)) = ⟨1, by omega⟩ from Fin.ext hk1,
      TauCeti.orderStatistic_le_iff]
    change 1 < #{j : Fin (k + 1) | ω j.1 ≤ 1 / 2}
    have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (k + 1))) ⊆
        Finset.univ.filter (fun j : Fin (k + 1) ↦ ω j.1 ≤ 1 / 2) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hj with rfl | rfl
      · exact hω.1.2.le.trans (by norm_num)
      · exact (hω.2 ⟨0, by omega⟩).2.le
    have hcard : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (k + 1))).card = 2 :=
      Finset.card_pair (by intro h; have := congrArg Fin.val h; norm_num at this)
    have hle := Finset.card_le_card hsub
    omega
  have hsplit :
      IndepFun (fun ω (i : ({0} : Set ℕ)) ↦ ω i.1)
        (fun ω (j : Set.Ico 1 k) ↦ ω j.1) P :=
    hindep.indepFun_set {0} (Set.Ico 1 k) (Set.disjoint_singleton_left.2 (by simp)) hmeas
  let g0 : (ℕ → ℝ) → ℝ := fun ω ↦ A0.indicator φ (ω 0)
  have hg0_meas : Measurable g0 :=
    (hφ_meas.indicator measurableSet_Ioo).comp (measurable_pi_apply 0)
  have hg_indep (I : Set ℝ) (hI : MeasurableSet I) :
      IndepFun g0
        (fun ω ↦ {ω : ℕ → ℝ | ∀ i : Fin (k - 1), ω (i.1 + 1) ∈ I}.indicator (fun _ ↦ (1 : ℝ)) ω)
        P := by
    let φ0 : (↥({0} : Set ℕ) → ℝ) → ℝ := fun v ↦ A0.indicator φ (v ⟨0, Set.mem_singleton 0⟩)
    let ψI : (↥(Set.Ico 1 k) → ℝ) → ℝ := fun v ↦
      {v : ↥(Set.Ico 1 k) → ℝ |
        ∀ i : Fin (k - 1), v ⟨i.1 + 1, by simp only [Set.mem_Ico]; omega⟩ ∈ I}.indicator
        (fun _ ↦ (1 : ℝ)) v
    have hψI_set : {v : ↥(Set.Ico 1 k) → ℝ |
        ∀ i : Fin (k - 1), v ⟨i.1 + 1, by simp only [Set.mem_Ico]; omega⟩ ∈ I} =
        ⋂ i : Fin (k - 1),
          (fun v : ↥(Set.Ico 1 k) → ℝ ↦
            v ⟨i.1 + 1, by simp only [Set.mem_Ico]; omega⟩) ⁻¹' I := by
      ext v
      simp
    have hφ0_m : Measurable φ0 :=
      (hφ_meas.indicator measurableSet_Ioo).comp (measurable_pi_apply _)
    have hψI_m : Measurable ψI := by
      dsimp [ψI]
      rw [hψI_set]
      exact measurable_const.indicator
        (MeasurableSet.iInter fun i ↦ hI.preimage (measurable_pi_apply _))
    exact hsplit.comp hφ0_m hψI_m
  have hset_int_split (I : Set ℝ) (hI : MeasurableSet I)
      (hI_lo : ∀ y ∈ I, (1 / 4 : ℝ) < y) :
      ∫ ω in {ω : ℕ → ℝ | ω 0 ∈ A0 ∧ ∀ i : Fin (k - 1), ω (i.1 + 1) ∈ I},
          φ (U0 ω) ∂P =
        (∫ ω, g0 ω ∂P) *
          P.real {ω : ℕ → ℝ | ∀ i : Fin (k - 1), ω (i.1 + 1) ∈ I} := by
    let E : Set (ℕ → ℝ) := {ω | ω 0 ∈ A0 ∧ ∀ i : Fin (k - 1), ω (i.1 + 1) ∈ I}
    let EI : Set (ℕ → ℝ) := {ω | ∀ i : Fin (k - 1), ω (i.1 + 1) ∈ I}
    have hE_m : MeasurableSet E := (obsSigma_le hmeas k) _ (hS_obs I hI)
    have hEI_set : EI = ⋂ i : Fin (k - 1), (fun ω : ℕ → ℝ ↦ ω (i.1 + 1)) ⁻¹' I := by
      ext ω
      simp [EI]
    have hEI_m : MeasurableSet EI := by
      rw [hEI_set]
      exact MeasurableSet.iInter fun i ↦ hI.preimage (measurable_pi_apply (i.1 + 1))
    have hcongr : Set.EqOn (fun ω ↦ φ (U0 ω)) g0 E := fun ω hω ↦ by
      dsimp only [g0]
      rw [hU0_eq_of I hI_lo hω, Set.indicator_of_mem hω.1]
    have hmul_eq : E.indicator g0 = fun ω ↦ g0 ω * EI.indicator (fun _ ↦ (1 : ℝ)) ω := by
      funext ω
      by_cases h0 : ω 0 ∈ A0 <;> by_cases h1 : ω ∈ EI
      · have hE : ω ∈ E := ⟨h0, h1⟩
        rw [Set.indicator_of_mem hE, Set.indicator_of_mem h1, mul_one]
      · have hE : ω ∉ E := fun h ↦ h1 h.2
        rw [Set.indicator_of_notMem hE, Set.indicator_of_notMem h1, mul_zero]
      · have hE : ω ∉ E := fun h ↦ h0 h.1
        dsimp only [g0]
        rw [Set.indicator_of_notMem hE, Set.indicator_of_mem h1,
          Set.indicator_of_notMem h0, zero_mul]
      · have hE : ω ∉ E := fun h ↦ h0 h.1
        rw [Set.indicator_of_notMem hE, Set.indicator_of_notMem h1, mul_zero]
    rw [setIntegral_congr_fun hE_m hcongr, ← integral_indicator hE_m, hmul_eq,
      IndepFun.integral_fun_mul_eq_mul_integral (hg_indep I hI) hg0_meas.aestronglyMeasurable
        (measurable_const.indicator hEI_m).aestronglyMeasurable,
      integral_indicator_const (1 : ℝ) hEI_m, smul_eq_mul, mul_one]
  have hS1_lhs : ∫ ω in S1, φ (U0 ω) ∂P = ∫ ω in S1, f (U1 ω) ∂P := by
    calc ∫ ω in S1, φ (U0 ω) ∂P
        = ∫ ω in S1, P[fun ω ↦ f (U1 ω) | obsSigma X k] ω ∂P :=
          setIntegral_congr_ae hS1_meas (hcond.mono fun ω hω _ ↦ hω.symm)
      _ = ∫ ω in S1, f (U1 ω) ∂P := setIntegral_condExp (obsSigma_le hmeas k) hU1_int hS1_obs
  have hS1_rhs : ∫ ω in S1, f (U1 ω) ∂P = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ ?_
    exact Set.indicator_of_notMem (Set.notMem_Ioi.mpr (hU1_le_S1 hω)) _
  have hμ_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
      0 < μ (Set.Ioo a b) := by
    have hinter : Set.Ioo a b ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioo a b :=
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc ha hb))
    rw [TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one, inv_one, one_mul, ENNReal.ofReal_pos]
    linarith
  have hB1_pos : 0 < P.real {ω : ℕ → ℝ | ∀ i : Fin (k - 1), ω (i.1 + 1) ∈ B1} := by
    have hpi : {ω : ℕ → ℝ | ∀ i : Fin (k - 1), ω (i.1 + 1) ∈ B1} =
        (Finset.Ico 1 k : Set ℕ).pi (fun _ ↦ B1) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_Ico]
      exact ⟨fun h j ⟨hj1, hjk⟩ ↦ by simpa [show j - 1 + 1 = j by omega] using h ⟨j - 1, by omega⟩,
        fun h i ↦ h (i.1 + 1) ⟨by omega, by omega⟩⟩
    rw [measureReal_def, hpi, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_Ioo)]
    refine ENNReal.toReal_pos ?_ (ENNReal.prod_lt_top fun _ _ ↦ measure_lt_top _ _).ne
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      (hμ_Ioo (by norm_num) (by norm_num) (by norm_num)).ne'
  have hg0_zero : ∫ ω, g0 ω ∂P = 0 := by
    have hmul : (∫ ω, g0 ω ∂P) *
        P.real {ω : ℕ → ℝ | ∀ i : Fin (k - 1), ω (i.1 + 1) ∈ B1} = 0 := by
      rw [← hset_int_split B1 measurableSet_Ioo (fun _ hy ↦ hy.1), hS1_lhs, hS1_rhs]
    exact (mul_eq_zero.mp hmul).resolve_right hB1_pos.ne'
  have hS2_zero : ∫ ω in S2, f (U1 ω) ∂P = 0 := by
    have hS2_eq : ∫ ω in S2, φ (U0 ω) ∂P = ∫ ω in S2, f (U1 ω) ∂P := by
      calc ∫ ω in S2, φ (U0 ω) ∂P
          = ∫ ω in S2, P[fun ω ↦ f (U1 ω) | obsSigma X k] ω ∂P :=
            setIntegral_congr_ae hS2_meas (hcond.mono fun ω hω _ ↦ hω.symm)
        _ = ∫ ω in S2, f (U1 ω) ∂P := setIntegral_condExp (obsSigma_le hmeas k) hU1_int hS2_obs
    rw [← hS2_eq, hset_int_split B2 measurableSet_Ioo (fun _ hy ↦ by linarith [hy.1]),
      hg0_zero, zero_mul]
  let T : Set (ℕ → ℝ) := S2 ∩ {ω | ω k ∈ B2}
  have hT_sub : T ⊆ S2 := Set.inter_subset_left
  have hT_pi : T = (Finset.range (k + 1) : Set ℕ).pi (fun j ↦ if j = 0 then A0 else B2) := by
    ext ω
    simp only [T, S2, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe,
      Finset.mem_range]
    have hk0 : k ≠ 0 := by omega
    constructor
    · rintro ⟨⟨h0, h1⟩, hk2⟩ j hj
      by_cases hj0 : j = 0
      · simpa [hj0] using h0
      · by_cases hjk : j = k
        · simpa [hj0, hjk, hk0] using hk2
        · simpa [hj0, show j - 1 + 1 = j by omega] using h1 ⟨j - 1, by omega⟩
    · intro h
      refine ⟨⟨by simpa using h 0 (by omega), fun i ↦ ?_⟩, ?_⟩
      · have hi0 : i.1 + 1 ≠ 0 := by omega
        simpa [hi0] using h (i.1 + 1) (by omega)
      · simpa [hk0] using h k (by omega)
  have hT_meas : MeasurableSet T := hS2_meas.inter (measurableSet_Ioo.preimage (hmeas k))
  have hT_pos : 0 < P.real T := by
    rw [measureReal_def, hT_pi,
      Measure.infinitePi_pi _ (fun j _ ↦ by split_ifs <;> exact measurableSet_Ioo)]
    refine ENNReal.toReal_pos ?_ (ENNReal.prod_lt_top fun _ _ ↦ measure_lt_top _ _).ne
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    split_ifs
    · exact (hμ_Ioo le_rfl (by norm_num) (by norm_num)).ne'
    · exact (hμ_Ioo (by norm_num) (by norm_num) le_rfl).ne'
  have hU1_gt_T {ω : ℕ → ℝ} (hω : ω ∈ T) : 1 / 2 < U1 ω := by
    dsimp [U1]
    rw [runningKthOrderStat_eq_orderStatistic X (by omega : 1 ≤ k) (by omega : k ≤ k + 1) ω]
    have hk1 : k + 1 - k = 1 := by omega
    rw [show (⟨k + 1 - k, by omega⟩ : Fin (k + 1)) = ⟨1, by omega⟩ from Fin.ext hk1]
    by_contra hle
    have hle' := (TauCeti.orderStatistic_le_iff (⟨1, by omega⟩ : Fin (k + 1))
      (fun j : Fin (k + 1) ↦ ω j.1) (1 / 2)).mp (not_lt.mp hle)
    have hsub : Finset.univ.filter (fun j : Fin (k + 1) ↦ ω j.1 ≤ 1 / 2) ⊆
        ({⟨0, by omega⟩} : Finset (Fin (k + 1))) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_singleton]
      by_contra hne
      have hj0 : j.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      by_cases hjk : j.1 = k
      · exact not_le_of_gt (by simpa [hjk] using hω.2.1) hj
      · have hj_mem := hω.1.2 ⟨j.1 - 1, by omega⟩
        simp only [show j.1 - 1 + 1 = j.1 by omega] at hj_mem
        exact not_le_of_gt hj_mem.1 hj
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hcard
    change 1 < #{j : Fin (k + 1) | ω j.1 ≤ 1 / 2} at hle'
    omega
  have hT_int : ∫ ω in T, f (U1 ω) ∂P = P.real T := by
    rw [setIntegral_congr_fun hT_meas (fun ω hω ↦ Set.indicator_of_mem (hU1_gt_T hω) _),
      setIntegral_const, smul_eq_mul, mul_one]
  have hf_nonneg : ∀ ω, 0 ≤ f (U1 ω) := fun ω ↦ by
    dsimp [f]
    rw [Set.indicator_apply]
    split_ifs <;> norm_num
  have hle : ∫ ω in T, f (U1 ω) ∂P ≤ ∫ ω in S2, f (U1 ω) ∂P :=
    setIntegral_mono_set hU1_int.integrableOn (Eventually.of_forall hf_nonneg)
      (Eventually.of_forall fun _ h ↦ hT_sub h)
  linarith [hT_pos, hT_int, hS2_zero]

end Papers.arxiv_2607_11283
