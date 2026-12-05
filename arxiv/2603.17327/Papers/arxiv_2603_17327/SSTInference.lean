module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreelakshmi N, Saparya Suresh, Sudheesh K.
   Kattumannil, "Empirical Likelihood Inference for Sen and Sen--Shorrocks--Thon Indices",
   arXiv:2603.17327 (v1), https://arxiv.org/abs/2603.17327. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.UStatisticMoment
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.CDF

import TauCeti.MeasureTheory.Constructions.Pi
/-!
# Inference for the Sen--Shorrocks--Thon (SST) Poverty Index

This module formalizes the population Sen--Shorrocks--Thon (SST) poverty index
$S_h = 2\int_0^z (1 - x/z)(1 - F(x))\,dF(x)$, its representation as the expectation of the
symmetric degree-$2$ kernel
$\psi_3(x_1, x_2) = (1 - \min(x_1, x_2)/z)\mathbf{1}_{\min(x_1, x_2) \le z}$,
the unbiased $U$-statistic estimator $\widehat{S}_h$, its order-statistic formula, consistency in
probability, and repaired asymptotic normality (Theorem 6). Profile empirical likelihood and
jackknife empirical likelihood Wilks theorems (Theorems 7 and 8) are formalized in
`Papers.«arxiv-2603.17327».SSTELInference`.

## Main declarations

- `sstIndex`, `sstKernel`, `sstEstimator`: population SST index, symmetric degree-$2$ kernel
  $\psi_3$, and unbiased $U$-statistic estimator $\widehat{S}_h$.
- `sstKernel_mean_eq_sstIndex`, `integral_sstEstimator_eq`: unbiasedness
  $\mathbb{E}[\psi_3(X_1, X_2)] = S_h$ and $\mathbb{E}[\widehat{S}_h] = S_h$.
- `sstEstimator_eq_orderStats`: order-statistic formula
  $\widehat{S}_h = \frac{2}{n(n-1)z}\sum_{i=1}^q (n - i)(z - X_{(i)})$.
- `tendsto_prob_abs_sstEstimator_sub_ge`: consistency $\widehat{S}_h \xrightarrow{p} S_h$.
- `sstProj1`, `sstAsympVar`, `tendstoInDistribution_sstEstimator_normal`: repaired Theorem 6
  $\sqrt{n}(\widehat{S}_h - S_h) \xrightarrow{d} \mathcal{N}(0, 4\sigma_2^2)$.

## Source correspondence

Corresponds to `Final_04_March.tex`, Section 3
(Subsection 3.1), Theorem 6, and the Appendix Proof of Theorem 6.

## Formalization notes

See `README.md#formalization-notes` (Item 3) and `Papers/arxiv-2603.17327/Counterexamples.lean`:
in Theorem 6 (`Final_04_March.tex` lines 448--454), the main-text variance formula duplicates
$F(X)$ and $X/z$ inside the $I(X \le z)$ branch and omits the upper integration limit $z$ in
the $I(X > z)$ branch; `sstProj1` formalizes the exact first-order projection
$g_2(x) = \mathbb{E}[\psi_3(x, X_2)]$ derived in the Appendix proof (lines 1605--1617).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_17327

/-! ### 1. Population SST Index, Symmetric Kernel, and Unbiased U-Statistic Estimator -/

section SSTDefinitions

/-- The population Sen--Shorrocks--Thon (SST) poverty index (Eq. (17)):
$S_h = 2\int_{(0, z]} (1 - x/z)(1 - F(x))\,dF(x)$. -/
def sstIndex (μ : Measure ℝ) (z : ℝ) : ℝ :=
  2 * ∫ x in Set.Ioc 0 z, (1 - x / z) * (1 - cdf μ x) ∂μ

/-- Symmetric degree-$2$ kernel $\psi_3$ for the SST index (Eq. (20)):
$\psi_3(x_1, x_2) = (1 - \min(x_1, x_2)/z)\mathbf{1}_{\min(x_1, x_2) \le z}$. -/
def sstKernel (z : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  if min (y 0) (y 1) ≤ z then 1 - min (y 0) (y 1) / z else 0

/-- Unbiased degree-$2$ $U$-statistic estimator $\widehat{S}_h$ for the SST index (Eq. (21)). -/
def sstEstimator (z : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  empiricalUStat 2 (sstKernel z) x

lemma sstIndex_def (μ : Measure ℝ) (z : ℝ) :
    sstIndex μ z = 2 * ∫ x in Set.Ioc 0 z, (1 - x / z) * (1 - cdf μ x) ∂μ := rfl

lemma sstKernel_def (z : ℝ) (y : Fin 2 → ℝ) :
    sstKernel z y = if min (y 0) (y 1) ≤ z then 1 - min (y 0) (y 1) / z else 0 := rfl

lemma sstEstimator_def (z : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    sstEstimator z x = empiricalUStat 2 (sstKernel z) x := rfl

/-- Decomposition $\psi_3(x_1, x_2) = \mathbf{1}_{\min(x_1, x_2) \le z} -
\frac{1}{z}\min(x_1, x_2)\mathbf{1}_{\min(x_1, x_2) \le z}$ (Eq. (20)). -/
lemma sstKernel_eq_sub (z : ℝ) (y : Fin 2 → ℝ) :
    sstKernel z y =
      (if min (y 0) (y 1) ≤ z then (1 : ℝ) else 0) -
        (1 / z) * (if min (y 0) (y 1) ≤ z then min (y 0) (y 1) else 0) := by
  rw [sstKernel_def]
  split_ifs <;> ring

private lemma sst_perm_fin2_cases (e : Equiv.Perm (Fin 2)) :
    (e 0 = 0 ∧ e 1 = 1) ∨ (e 0 = 1 ∧ e 1 = 0) := by
  have h2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
  rcases h2 (e 0) with h0 | h0 <;> rcases h2 (e 1) with h1 | h1 <;> simp_all

/-- Symmetry of the degree-$2$ SST kernel `sstKernel z`. -/
theorem isSymmetricKernel_sstKernel (z : ℝ) : IsSymmetricKernel (sstKernel z) := by
  intro e y
  rcases sst_perm_fin2_cases e with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp [sstKernel_def, h0, h1]
  · simp [sstKernel_def, h0, h1, min_comm]

/-- Borel measurability of `sstKernel z`. -/
@[fun_prop]
theorem measurable_sstKernel (z : ℝ) : Measurable (sstKernel z) := by
  unfold sstKernel
  have hmin : Measurable fun y : Fin 2 → ℝ ↦ min (y 0) (y 1) :=
    (measurable_pi_apply 0).min (measurable_pi_apply 1)
  exact Measurable.ite (measurableSet_le hmin measurable_const)
    (measurable_const.sub (hmin.div_const z)) measurable_const

/-- Pointwise bounds $0 \le \psi_3(y) \le 1$ on $[0, \infty)^2$ for $z > 0$. -/
theorem sstKernel_bounds {z : ℝ} (hz : 0 < z) {y : Fin 2 → ℝ} (hy0 : 0 ≤ y 0) (hy1 : 0 ≤ y 1) :
    0 ≤ sstKernel z y ∧ sstKernel z y ≤ 1 := by
  rw [sstKernel_def]
  split_ifs with hmin
  · have h0 : 0 ≤ min (y 0) (y 1) := le_min hy0 hy1
    have hdiv0 : 0 ≤ min (y 0) (y 1) / z := div_nonneg h0 hz.le
    have hdiv1 : min (y 0) (y 1) / z ≤ 1 := (div_le_one hz).mpr hmin
    exact ⟨by linarith, by linarith⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Uniform bound $|\psi_3(y)| \le 1$ on $[0, \infty)^2$ for $z > 0$. -/
theorem abs_sstKernel_le {z : ℝ} (hz : 0 < z) {y : Fin 2 → ℝ} (hy0 : 0 ≤ y 0) (hy1 : 0 ≤ y 1) :
    |sstKernel z y| ≤ 1 := by
  obtain ⟨h0, h1⟩ := sstKernel_bounds hz hy0 hy1
  rw [abs_of_nonneg h0]
  exact h1

/-- **Expectation identity** (Eqs. (18)--(19)): for any atomless probability measure $\mu$ on
$\mathbb{R}$ supported on $(0, \infty)$ and $z > 0$,
$\mathbb{E}[\psi_3(X_1, X_2)] = S_h$. -/
theorem sstKernel_mean_eq_sstIndex (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hpos : μ (Set.Iic 0) = 0) {z : ℝ} (hz : 0 < z) :
    ∫ y : Fin 2 → ℝ, sstKernel z y ∂(Measure.pi fun _ : Fin 2 ↦ μ) = sstIndex μ z := by
  let π2 := Measure.pi fun _ : Fin 2 ↦ μ
  have h0_ae : ∀ᵐ a ∂μ, 0 < a := by
    rw [ae_iff]; simpa [not_lt, Set.Iic_def] using hpos
  have h0_nn : ∀ᵐ a ∂μ, 0 ≤ a := h0_ae.mono fun _ h ↦ h.le
  have hmp := measurePreserving_finTwoArrow μ
  have hcomp_eq : sstKernel z =
      (fun p : ℝ × ℝ ↦ if min p.1 p.2 ≤ z then 1 - min p.1 p.2 / z else 0) ∘
        MeasurableEquiv.finTwoArrow := rfl
  rw [hcomp_eq]
  dsimp only [Function.comp_apply]
  rw [hmp.integral_comp' (g := fun p : ℝ × ℝ ↦
    if min p.1 p.2 ≤ z then 1 - min p.1 p.2 / z else 0)]
  have h_ae_split :
      (fun p : ℝ × ℝ ↦ if min p.1 p.2 ≤ z then 1 - min p.1 p.2 / z else 0) =ᵐ[μ.prod μ]
      fun p : ℝ × ℝ ↦
        (if p.1 < p.2 ∧ p.1 ≤ z then 1 - p.1 / z else 0) +
          (if p.2 < p.1 ∧ p.2 ≤ z then 1 - p.2 / z else 0) := by
    have hne : ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2 := by
      rw [ae_iff]
      have hdiag : {p : ℝ × ℝ | ¬ p.1 ≠ p.2} = {p : ℝ × ℝ | p.1 = p.2} := by ext; simp
      rw [hdiag, Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
      have hsec : ∀ x : ℝ, μ (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
        intro x
        have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
          ext y; simp [eq_comm]
        rw [hpre, measure_singleton]
      simp
    filter_upwards [hne] with p hp
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · have hmin : min p.1 p.2 = p.1 := min_eq_left hlt.le
      have hnot : ¬ (p.2 < p.1 ∧ p.2 ≤ z) := fun h ↦ lt_asymm hlt h.1
      by_cases h1z : p.1 ≤ z <;> simp [hmin, hlt, h1z, hnot]
    · exact absurd heq hp
    · have hmin : min p.1 p.2 = p.2 := min_eq_right hgt.le
      have hnot : ¬ (p.1 < p.2 ∧ p.1 ≤ z) := fun h ↦ lt_asymm hgt h.1
      by_cases h2z : p.2 ≤ z <;> simp [hmin, hgt, h2z, hnot]
  rw [integral_congr_ae h_ae_split]
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦
      if p.1 < p.2 ∧ p.1 ≤ z then 1 - p.1 / z else 0) (μ.prod μ) := by
    have h0_fst : ∀ᵐ p ∂(μ.prod μ), 0 ≤ p.1 := by
      rw [ae_iff]
      have hsub : {p : ℝ × ℝ | ¬ 0 ≤ p.1} ⊆ {x : ℝ | ¬ 0 ≤ x} ×ˢ Set.univ :=
        fun p hp ↦ ⟨hp, trivial⟩
      have h0 : μ {x : ℝ | ¬ 0 ≤ x} = 0 := ae_iff.mp h0_nn
      exact measure_mono_null hsub (by rw [Measure.prod_prod, h0, zero_mul])
    refine Integrable.of_bound
      ((((measurable_const (a := (1 : ℝ))).sub (measurable_fst.div_const z)).indicator
        ((measurableSet_lt measurable_fst measurable_snd).inter
          (measurableSet_le measurable_fst (measurable_const (a := z))))).aestronglyMeasurable.congr
        (ae_of_all _ fun p : ℝ × ℝ ↦ by
          by_cases h : p.1 < p.2 ∧ p.1 ≤ z <;> simp [h]))
      1 ?_
    filter_upwards [h0_fst] with p hp
    split_ifs with h
    · have hdiv0 : 0 ≤ p.1 / z := div_nonneg hp hz.le
      have hdiv1 : p.1 / z ≤ 1 := (div_le_one hz).mpr h.2
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    · norm_num
  have hint_swap : Integrable (fun p : ℝ × ℝ ↦
      if p.2 < p.1 ∧ p.2 ≤ z then 1 - p.2 / z else 0) (μ.prod μ) :=
    ((Measure.measurePreserving_swap (μ := μ) (ν := μ)).integrable_comp
      hint_prod.aestronglyMeasurable).mpr hint_prod
  rw [integral_add hint_prod hint_swap,
    integral_prod _ hint_prod, integral_prod_symm _ hint_swap,
    ← two_mul, sstIndex_def]
  congr 1
  have hinner (x : ℝ) :
      ∫ y, (if x < y ∧ x ≤ z then 1 - x / z else 0) ∂μ =
        if x ≤ z then (1 - x / z) * (1 - cdf μ x) else 0 := by
    by_cases hxz : x ≤ z
    · simp only [hxz, and_true, ↓reduceIte]
      have h_ind : (fun y : ℝ ↦ if x < y then 1 - x / z else 0) =
          (Set.Ioi x).indicator (fun _ ↦ 1 - x / z) := by
        funext y; simp [Set.indicator_apply, Set.mem_Ioi]
      rw [h_ind, integral_indicator measurableSet_Ioi, integral_const,
        Measure.real, Measure.restrict_apply_univ, ← Measure.real,
        Measure.measureReal_Ioi_eq_one_sub_cdf μ x, smul_eq_mul, mul_comm]
    · simp only [hxz, and_false, ↓reduceIte, integral_zero]
  simp_rw [hinner]
  have h_ae_ioc : (fun x : ℝ ↦ if x ≤ z then (1 - x / z) * (1 - cdf μ x) else 0) =ᵐ[μ]
      (Set.Ioc 0 z).indicator (fun x ↦ (1 - x / z) * (1 - cdf μ x)) := by
    filter_upwards [h0_ae] with x hx
    by_cases hxz : x ≤ z <;> simp [hx, hxz, Set.mem_Ioc]
  rw [integral_congr_ae h_ae_ioc, integral_indicator measurableSet_Ioc]

/-- **Unbiasedness of $\widehat{S}_h$** (Eq. (21)): for any atomless probability measure $\mu$ on
$\mathbb{R}$ supported on $(0, \infty)$, $z > 0$, and $n \ge 2$,
$\mathbb{E}[\widehat{S}_h] = S_h$. -/
theorem integral_sstEstimator_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hpos : μ (Set.Iic 0) = 0) {z : ℝ} (hz : 0 < z)
    {n : ℕ} (hn : 2 ≤ n) :
    ∫ x : Fin n → ℝ, sstEstimator z x ∂(Measure.pi fun _ : Fin n ↦ μ) = sstIndex μ z := by
  let πn := Measure.pi fun _ : Fin n ↦ μ
  let π2 := Measure.pi fun _ : Fin 2 ↦ μ
  have h0_nn : ∀ᵐ a ∂μ, 0 ≤ a := by
    rw [ae_iff]
    exact measure_mono_null (fun a (ha : ¬ 0 ≤ a) ↦ by simp only [Set.mem_Iic]; linarith) hpos
  have hint_e (e : Fin 2 ↪o Fin n) : Integrable (fun x : Fin n → ℝ ↦ sstKernel z (x ∘ e)) πn := by
    have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) e.toEmbedding
    have h1 : Integrable (sstKernel z) π2 := by
      refine Integrable.of_bound (measurable_sstKernel z).aestronglyMeasurable 1 ?_
      have hae0 : ∀ᵐ y ∂π2, 0 ≤ y 0 :=
        (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 0).quasiMeasurePreserving.ae h0_nn
      have hae1 : ∀ᵐ y ∂π2, 0 ≤ y 1 :=
        (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 1).quasiMeasurePreserving.ae h0_nn
      filter_upwards [hae0, hae1] with y h0 h1
      exact abs_sstKernel_le hz h0 h1
    exact (hmp.integrable_comp h1.aestronglyMeasurable).mpr h1
  simp_rw [sstEstimator_def]
  rw [integral_empiricalUStat_eq (d := 2) (hdn := hn) hint_e]
  · intro e
    have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) e.toEmbedding
    have hmap_eq : Measure.map (fun x : Fin n → ℝ ↦ x ∘ e) πn = π2 := hmp.map_eq
    have hmeas_proj : Measurable (fun x : Fin n → ℝ ↦ x ∘ e) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i)
    change ∫ x : Fin n → ℝ, sstKernel z (x ∘ e) ∂πn = sstIndex μ z
    rw [← sstKernel_mean_eq_sstIndex μ hpos hz]
    change _ = ∫ y : Fin 2 → ℝ, sstKernel z y ∂π2
    rw [← hmap_eq,
      integral_map hmeas_proj.aemeasurable (measurable_sstKernel z).aestronglyMeasurable]

/-! ### 2. Order-Statistic Simplification and Consistency of $\widehat{S}_h$ -/

/-- **Order-statistic formula for $\widehat{S}_h$** (Eq. (23), `\label{sstpract}`):
when $n \ge 2$, $q \le n$, and the sorted order statistics $X_{(0)} \le \dots \le X_{(n-1)}$
satisfy $X_{(i)} \le z$ for $i < q$ and $z < X_{(i)}$ for $q \le i$,
$\widehat{S}_h = \frac{2}{n(n-1)z}\sum_{i=1}^q (n - i)(z - X_{(i)})$. -/
theorem sstEstimator_eq_orderStats {n q : ℕ} (hn : 2 ≤ n) (hqn : q ≤ n)
    {z : ℝ} (hz : z ≠ 0) (x : Fin n → ℝ)
    (hpoor : ∀ (i : Fin n), i.1 < q → (x ∘ Tuple.sort x) i ≤ z)
    (hnonpoor : ∀ (i : Fin n), q ≤ i.1 → z < (x ∘ Tuple.sort x) i) :
    sstEstimator z x =
      (2 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * z)) *
        ∑ i : Fin q, ((n - 1 - i.1 : ℕ) : ℝ) *
          (z - (x ∘ Tuple.sort x) ⟨i.1, lt_of_lt_of_le i.2 hqn⟩) := by
  let xOrd : Fin n → ℝ := x ∘ Tuple.sort x
  have hperm_eq : empiricalUStat 2 (sstKernel z) x = empiricalUStat 2 (sstKernel z) xOrd := by
    rw [empiricalUStat_eq_orderedUStatistic (isSymmetricKernel_sstKernel z),
      empiricalUStat_eq_orderedUStatistic (isSymmetricKernel_sstKernel z)]
    dsimp [xOrd]
    rw [orderedUStatistic_def, orderedUStatistic_def, smul_eq_mul, smul_eq_mul]
    congr 1
    let Φ : (Fin 2 ↪ Fin n) ≃ (Fin 2 ↪ Fin n) :=
      { toFun := fun e ↦ e.trans (Tuple.sort x).toEmbedding
        invFun := fun e ↦ e.trans (Tuple.sort x).symm.toEmbedding
        left_inv := fun e ↦ DFunLike.ext _ _ fun i ↦ by simp
        right_inv := fun e ↦ DFunLike.ext _ _ fun i ↦ by simp }
    exact (Fintype.sum_equiv Φ (fun e ↦ sstKernel z (x ∘ (Tuple.sort x) ∘ e))
      (fun e ↦ sstKernel z (x ∘ e)) (fun _ ↦ rfl)).symm
  rw [sstEstimator_def, hperm_eq, empiricalUStat_def]
  have hch : (((n.choose 2 : ℕ) : ℝ)) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 := by
    have : n.choose 2 * 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
    have hcast : (((n.choose 2 : ℕ) : ℝ)) * 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast this
    linarith
  have hsum : ∑ e : Fin 2 ↪o Fin n, sstKernel z (xOrd ∘ e) =
      (1 / z) * ∑ i : Fin q, ((n - 1 - i.1 : ℕ) : ℝ) *
        (z - xOrd ⟨i.1, lt_of_lt_of_le i.2 hqn⟩) := by
    have hterm (e : Fin 2 ↪o Fin n) :
        sstKernel z (xOrd ∘ e) =
          if (e 0).1 < q then (1 / z) * (z - xOrd (e 0)) else 0 := by
      have he01 : e 0 < e 1 := e.strictMono (by decide : (0 : Fin 2) < 1)
      have hmono : xOrd (e 0) ≤ xOrd (e 1) := Tuple.monotone_sort x he01.le
      have hmin : min (xOrd (e 0)) (xOrd (e 1)) = xOrd (e 0) := min_eq_left hmono
      simp only [sstKernel_def, Function.comp_apply, hmin]
      by_cases h0q : (e 0).1 < q
      · have hle : xOrd (e 0) ≤ z := hpoor (e 0) h0q
        simp only [h0q, hle, ↓reduceIte]
        field_simp [hz]
      · have hgt : z < xOrd (e 0) := hnonpoor (e 0) (not_lt.mp h0q)
        simp [h0q, not_le.mpr hgt]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    let P := Finset.univ.filter fun e : Fin 2 ↪o Fin n ↦ (e 0).1 < q
    let S := Finset.univ.filter fun p : Fin q × Fin n ↦ p.1.1 < p.2.1
    have hbi : ∑ e ∈ P, (1 / z) * (z - xOrd (e 0)) =
        ∑ p ∈ S, (1 / z) * (z - xOrd ⟨p.1.1, lt_of_lt_of_le p.1.2 hqn⟩) := by
      refine Finset.sum_bij
        (fun (e : Fin 2 ↪o Fin n) (he : e ∈ P) ↦
          ((⟨(e 0).1, (Finset.mem_filter.mp he).2⟩ : Fin q), e 1))
        (fun e he ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
          exact e.strictMono (by decide : (0 : Fin 2) < 1))
        (fun e₁ _ e₂ _ hEq ↦ DFunLike.ext _ _ fun a ↦ by
          fin_cases a
          · exact Fin.ext (congrArg (fun p : Fin q × Fin n ↦ p.1.1) hEq)
          · exact congrArg Prod.snd hEq)
        (fun p hp ↦ by
          have hp_lt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2
          let e : Fin 2 ↪o Fin n := OrderEmbedding.ofStrictMono
            ![⟨p.1.1, lt_of_lt_of_le p.1.2 hqn⟩, p.2]
            (fun a b hab ↦ by
              fin_cases a <;> fin_cases b <;>
                first | exact absurd hab (by decide) | exact hp_lt)
          refine ⟨e, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
            exact p.1.2
          · ext <;> rfl)
        (fun _ _ ↦ by simp only [Fin.eta])
    rw [hbi, ← Finset.mul_sum]
    congr 1
    have hfib : S = Finset.univ.biUnion fun i : Fin q ↦
        (Finset.univ.filter fun j : Fin n ↦ i.1 < j.1).image fun j ↦ (i, j) := by
      ext ⟨i, j⟩
      simp [S]
    rw [hfib, Finset.sum_biUnion (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, hEq⟩
      exact hij (Prod.ext_iff.mp hEq).1.symm)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_image (fun _ _ _ _ hEq ↦ (Prod.ext_iff.mp hEq).2)]
    dsimp only
    rw [Finset.sum_const (b := z - xOrd ⟨i.1, lt_of_lt_of_le i.2 hqn⟩), nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter fun j : Fin n ↦ i.1 < j.1).card = n - 1 - i.1 := by
      let i' : Fin n := ⟨i.1, lt_of_lt_of_le i.2 hqn⟩
      have heq_set : (Finset.univ.filter fun j : Fin n ↦ i.1 < j.1) = Finset.Ioi i' := by
        ext j; simp [Fin.lt_def, i']
      rw [heq_set, Fin.card_Ioi]
    exact_mod_cast hcard
  rw [hch, hsum]
  dsimp only [xOrd]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne, hn1_ne, hz]

/-- **Consistency of $\widehat{S}_h$** (Section 3.1, line 439): for any atomless probability
measure $\mu$ on $\mathbb{R}$ supported on $(0, \infty)$ and $z > 0$,
$\mathbb{P}(|\widehat{S}_h - S_h| \ge \varepsilon) \to 0$ for every $\varepsilon > 0$. -/
theorem tendsto_prob_abs_sstEstimator_sub_ge (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hpos : μ (Set.Iic 0) = 0) {z : ℝ} (hz : 0 < z)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦
      (Measure.pi fun _ : Fin n ↦ μ).real
        {x : Fin n → ℝ | ε ≤ |sstEstimator z x - sstIndex μ z|}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have h0_nn : ∀ᵐ a ∂μ, 0 ≤ a := by
    rw [ae_iff]
    exact measure_mono_null (fun a (ha : ¬ 0 ≤ a) ↦ by simp only [Set.mem_Iic]; linarith) hpos
  have htend0 : Tendsto (fun n : ℕ ↦ (4 / ε ^ 2) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    rw [← mul_zero (4 / ε ^ 2)]
    exact tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 2, htend0.eventually (gt_mem_nhds hη)] with n hn hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let πn := Measure.pi fun _ : Fin n ↦ μ
  have hmem2 (e : Fin 2 ↪o Fin n) :
      MemLp (fun x : Fin n → ℝ ↦ sstKernel z (x ∘ e)) 2 πn := by
    refine memLp_of_bounded (a := -1) (b := 1) ?_
      ((measurable_sstKernel z).comp
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i))).aestronglyMeasurable 2
    have hae0 : ∀ᵐ x ∂πn, 0 ≤ x (e 0) :=
      (measurePreserving_eval (fun _ : Fin n ↦ μ) (e 0)).quasiMeasurePreserving.ae h0_nn
    have hae1 : ∀ᵐ x ∂πn, 0 ≤ x (e 1) :=
      (measurePreserving_eval (fun _ : Fin n ↦ μ) (e 1)).quasiMeasurePreserving.ae h0_nn
    filter_upwards [hae0, hae1] with x h0 h1
    exact abs_le.mp (abs_sstKernel_le hz h0 h1)
  have hvar := variance_empiricalUStat_le (d := 2) (n := n) (hd := by decide) (hdn := by omega)
    measurable_pi_apply (iIndepFun_pi (μ := fun _ : Fin n ↦ μ)
      (X := fun _ (a : ℝ) ↦ a) (fun _ ↦ aemeasurable_id))
    (measurable_sstKernel z) hmem2 (V := 1) fun e ↦ by
      change Var[fun x ↦ sstKernel z (x ∘ e); πn] ≤ 1
      rw [variance_eq_sub (hmem2 e)]
      dsimp only [Pi.pow_apply]
      have hsq_le : ∫ x, (sstKernel z (x ∘ e)) ^ 2 ∂πn ≤ 1 := by
        calc ∫ x, (sstKernel z (x ∘ e)) ^ 2 ∂πn ≤ ∫ _, (1 : ℝ) ∂πn := by
              refine integral_mono_ae (hmem2 e).integrable_sq (integrable_const _) ?_
              have hae0 : ∀ᵐ x ∂πn, 0 ≤ x (e 0) :=
                (measurePreserving_eval (fun _ : Fin n ↦ μ) (e 0)).quasiMeasurePreserving.ae h0_nn
              have hae1 : ∀ᵐ x ∂πn, 0 ≤ x (e 1) :=
                (measurePreserving_eval (fun _ : Fin n ↦ μ) (e 1)).quasiMeasurePreserving.ae h0_nn
              filter_upwards [hae0, hae1] with x h0 h1
              have := pow_le_pow_left₀ (abs_nonneg _)
                (abs_sstKernel_le hz (y := x ∘ e) h0 h1) 2
              rwa [sq_abs, one_pow] at this
          _ = 1 := by simp
      linarith [sq_nonneg (∫ x, sstKernel z (x ∘ e) ∂πn)]
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq
    (hX := memLp_empiricalUStat (X := fun i (x : Fin n → ℝ) ↦ x i) hmem2) (hc := hε)
  have hmean_u : (∫ x : Fin n → ℝ, empiricalUStat 2 (sstKernel z) (fun i ↦ x i) ∂πn) =
      sstIndex μ z := by
    simpa only [sstEstimator_def] using integral_sstEstimator_eq μ hpos hz hn
  rw [hmean_u] at hcheb
  have hcheb_real :
      πn.real {x : Fin n → ℝ | ε ≤ |sstEstimator z x - sstIndex μ z|} ≤
        Var[fun ω : Fin n → ℝ ↦ empiricalUStat 2 (sstKernel z) fun i ↦ ω i; πn] / ε ^ 2 := by
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg ε)))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hbound : (((2 : ℕ) : ℝ) ^ 2 / (n : ℝ) * 1) / ε ^ 2 = (4 / ε ^ 2) * (n : ℝ)⁻¹ := by
    push_cast
    field_simp [hn_pos.ne']
    norm_num
  exact (hcheb_real.trans (div_le_div_of_nonneg_right hvar (by positivity))).trans_lt
    (by rwa [hbound])

end SSTDefinitions

/-! ### 3. Repaired Asymptotic Normality for the SST Estimator (Theorem 6) -/

section SSTAsymptoticNormality

/-- First-order projection $g_2(x) = \mathbb{E}[\psi_3(x, X_2)]$ of the SST kernel
(Appendix Proof of Theorem 6, lines 1605--1610):
$$g_2(x) = \begin{cases}
1 - \frac{1}{z}\big(x(1 - F(x)) + \int_{(0, x]} y\,dF(y)\big), & x \le z,\\
F(z) - \frac{1}{z}\int_{(0, z]} y\,dF(y), & x > z.
\end{cases}$$ -/
def sstProj1 (μ : Measure ℝ) (z x : ℝ) : ℝ :=
  if x ≤ z then
    1 - (1 / z) * (x * (1 - cdf μ x) + ∫ y in Set.Ioc 0 x, y ∂μ)
  else
    cdf μ z - (1 / z) * ∫ y in Set.Ioc 0 z, y ∂μ

/-- Asymptotic variance $\sigma_{\mathrm{SST}}^2 = 4\sigma_2^2 = 4\mathrm{Var}(g_2(X))$
of $\sqrt{n}(\widehat{S}_h - S_h)$ (Appendix Proof of Theorem 6, line 1612). -/
def sstAsympVar (μ : Measure ℝ) (z : ℝ) : ℝ :=
  4 * Var[sstProj1 μ z; μ]

lemma sstProj1_def (μ : Measure ℝ) (z x : ℝ) :
    sstProj1 μ z x =
      if x ≤ z then
        1 - (1 / z) * (x * (1 - cdf μ x) + ∫ y in Set.Ioc 0 x, y ∂μ)
      else
        cdf μ z - (1 / z) * ∫ y in Set.Ioc 0 z, y ∂μ := rfl

lemma sstAsympVar_def (μ : Measure ℝ) (z : ℝ) :
    sstAsympVar μ z = 4 * Var[sstProj1 μ z; μ] := rfl

private lemma ae_abs_sstKernel_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0_nn : ∀ᵐ a ∂μ, 0 ≤ a) {z : ℝ} (hz : 0 < z) :
    ∀ᵐ y ∂(Measure.pi fun _ : Fin 2 ↦ μ), |sstKernel z y| ≤ 1 := by
  have hae0 : ∀ᵐ y ∂(Measure.pi fun _ : Fin 2 ↦ μ), 0 ≤ y 0 :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 0).quasiMeasurePreserving.ae h0_nn
  have hae1 : ∀ᵐ y ∂(Measure.pi fun _ : Fin 2 ↦ μ), 0 ≤ y 1 :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 1).quasiMeasurePreserving.ae h0_nn
  filter_upwards [hae0, hae1] with y h0 h1
  exact abs_sstKernel_le hz h0 h1

/-- Exact identification
`uStatProj1 μ (sstKernel z) x = sstProj1 μ z x - sstIndex μ z`
for every $x > 0$ under any atomless probability measure $\mu$ supported on $(0, \infty)$. -/
theorem uStatProj1_sstKernel_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hpos : μ (Set.Iic 0) = 0) {z x : ℝ} (hz : 0 < z) (_hx : 0 < x) :
    uStatProj1 μ (sstKernel z) x = sstProj1 μ z x - sstIndex μ z := by
  have h0_ae : ∀ᵐ y ∂μ, 0 < y := by
    rw [ae_iff]; simpa [not_lt, Set.Iic_def] using hpos
  have hmean_eq : uStatMean μ (sstKernel z) = sstIndex μ z := by
    rw [uStatMean_def]
    exact sstKernel_mean_eq_sstIndex μ hpos hz
  rw [uStatProj1_eq_integral_finCons, hmean_eq]
  congr 1
  have hcons (u : Fin 1 → ℝ) :
      sstKernel z (Fin.cons x u) = sstKernel z ![MeasurableEquiv.funUnique (Fin 1) ℝ u, x] := by
    have heq : Fin.cons x u = ![u 0, x] ∘ Equiv.swap 0 1 := by
      funext i; fin_cases i <;> rfl
    rw [heq, isSymmetricKernel_sstKernel z (Equiv.swap 0 1)]
    rfl
  simp_rw [hcons]
  have hint_eq := (measurePreserving_funUnique μ (Fin 1)).integral_comp'
    (g := fun y : ℝ ↦ sstKernel z ![y, x])
  erw [hint_eq, sstProj1_def]
  have hker_upd (y : ℝ) :
      sstKernel z ![y, x] = if min y x ≤ z then 1 - min y x / z else 0 := by
    simp [sstKernel_def]
  simp_rw [hker_upd]
  by_cases hxz : x ≤ z
  · simp only [hxz, ↓reduceIte]
    have hmin_le : ∀ y : ℝ, min y x ≤ z := fun y ↦ (min_le_right y x).trans hxz
    simp only [hmin_le, ↓reduceIte]
    have hae_piece :
        (fun y : ℝ ↦ 1 - min y x / z) =ᵐ[μ]
          fun y : ℝ ↦ (1 : ℝ) - (1 / z) *
            ((Set.Ioc 0 x).indicator (fun t ↦ t) y + (Set.Ioi x).indicator (fun _ ↦ x) y) := by
      filter_upwards [h0_ae] with y hy0
      by_cases hyx : y ≤ x
      · have hmin : min y x = y := min_eq_left hyx
        simp only [hmin, Set.indicator_apply, Set.mem_Ioc, Set.mem_Ioi, hy0, hyx, and_self,
          not_lt.mpr hyx, ↓reduceIte, add_zero]
        ring
      · have hgt : x < y := not_le.mp hyx
        have hmin : min y x = x := min_eq_right hgt.le
        simp only [hmin, Set.indicator_apply, Set.mem_Ioc, Set.mem_Ioi, hyx, and_false, hgt,
          ↓reduceIte, zero_add]
        ring
    have hint1 : Integrable ((Set.Ioc 0 x).indicator fun t : ℝ ↦ t) μ := by
      refine IntegrableOn.integrable_indicator ?_ measurableSet_Ioc
      refine IntegrableOn.of_bound (measure_lt_top _ _) aestronglyMeasurable_id x ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [Real.norm_eq_abs, abs_of_pos hy.1]; exact hy.2
    have hint2 : Integrable ((Set.Ioi x).indicator fun _ : ℝ ↦ x) μ :=
      IntegrableOn.integrable_indicator integrableOn_const measurableSet_Ioi
    rw [integral_congr_ae hae_piece,
      integral_sub (integrable_const (1 : ℝ))
        ((hint1.add hint2).const_mul (1 / z) |>.congr (ae_of_all _ fun a ↦ by simp)),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_add hint1 hint2,
      integral_indicator measurableSet_Ioc,
      integral_indicator measurableSet_Ioi,
      integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
      Measure.measureReal_Ioi_eq_one_sub_cdf μ x,
      smul_eq_mul, mul_comm (1 - cdf μ x) x, add_comm]
  · simp only [hxz, ↓reduceIte]
    have hgt_z : z < x := not_le.mp hxz
    have hae_piece :
        (fun y : ℝ ↦ if min y x ≤ z then 1 - min y x / z else 0) =ᵐ[μ]
          fun y : ℝ ↦ (Set.Ioc 0 z).indicator (fun _ ↦ (1 : ℝ)) y -
            (1 / z) * (Set.Ioc 0 z).indicator (fun t ↦ t) y := by
      filter_upwards [h0_ae] with y hy0
      by_cases hyz : y ≤ z
      · have hmin : min y x = y := min_eq_left (hyz.trans hgt_z.le)
        simp only [hmin, hyz, hy0, Set.indicator_apply, Set.mem_Ioc, and_self, ↓reduceIte]
        ring
      · have hgt : z < y := not_le.mp hyz
        have hmin_gt : ¬ min y x ≤ z := not_le.mpr (lt_min hgt hgt_z)
        simp [hmin_gt, hyz, Set.mem_Ioc]
    have hint1 : Integrable ((Set.Ioc 0 z).indicator fun _ : ℝ ↦ (1 : ℝ)) μ :=
      IntegrableOn.integrable_indicator integrableOn_const measurableSet_Ioc
    have hint2 : Integrable ((Set.Ioc 0 z).indicator fun t : ℝ ↦ t) μ := by
      refine IntegrableOn.integrable_indicator ?_ measurableSet_Ioc
      refine IntegrableOn.of_bound (measure_lt_top _ _) aestronglyMeasurable_id z ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [Real.norm_eq_abs, abs_of_pos hy.1]; exact hy.2
    have hcdf0 : cdf μ 0 = 0 := by
      rw [cdf_eq_real, Measure.real, hpos, ENNReal.toReal_zero]
    rw [integral_congr_ae hae_piece,
      integral_sub hint1 (hint2.const_mul (1 / z)),
      integral_const_mul,
      integral_indicator measurableSet_Ioc,
      integral_indicator measurableSet_Ioc,
      integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
      smul_eq_mul, mul_one,
      Measure.measureReal_Ioc_eq_cdf_sub μ hz.le, hcdf0, sub_zero]

/-- Borel measurability of the first-order Hoeffding projection `sstProj1 μ z`. -/
lemma measurable_sstProj1 (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℝ) :
    Measurable (sstProj1 μ z) := by
  have hmeas_int : Measurable (fun x : ℝ ↦ ∫ y in Set.Ioc 0 x, y ∂μ) := by
    have hset_eq : (fun x : ℝ ↦ ∫ y in Set.Ioc 0 x, y ∂μ) =
        fun x : ℝ ↦ ∫ y : ℝ, (Set.Ioc 0 x).indicator (fun w ↦ w) y ∂μ := by
      funext x; rw [integral_indicator measurableSet_Ioc]
    rw [hset_eq]
    have hprod_meas : Measurable (fun p : ℝ × ℝ ↦ (Set.Ioc 0 p.1).indicator (fun w ↦ w) p.2) :=
      measurable_snd.indicator ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst))
    exact hprod_meas.stronglyMeasurable.integral_prod_right'.measurable
  unfold sstProj1
  exact Measurable.ite measurableSet_Iic
    (measurable_const.sub ((measurable_id.mul
      (measurable_const.sub (monotone_cdf μ).measurable)).add hmeas_int |>.const_mul _))
    measurable_const

/-- **Theorem 6 (Repaired asymptotic normality of $\widehat{S}_h$)**: for any atomless
probability measure $\mu$ on $\mathbb{R}$ supported on $(0, \infty)$ and $z > 0$ with
$\sigma_2^2 = \mathrm{Var}(g_2(X)) > 0$,
$$\sqrt{n}(\widehat{S}_h - S_h) \xrightarrow{d} \mathcal{N}(0, 4\sigma_2^2).$$ -/
theorem tendstoInDistribution_sstEstimator_normal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hpos : μ (Set.Iic 0) = 0) {z : ℝ} (hz : 0 < z)
    (hvar_pos : 0 < Var[sstProj1 μ z; μ]) :
    have : IsProbabilityMeasure
      (gaussianReal 0 ⟨sstAsympVar μ z, mul_nonneg (by norm_num) (variance_nonneg _ _)⟩) :=
      ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 _
    TendstoInDistribution
      (fun n (x : Fin n → ℝ) ↦ Real.sqrt n * (sstEstimator z x - sstIndex μ z))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (gaussianReal 0 ⟨sstAsympVar μ z, mul_nonneg (by norm_num) (variance_nonneg _ _)⟩) := by
  have : IsProbabilityMeasure
    (gaussianReal 0 ⟨sstAsympVar μ z, mul_nonneg (by norm_num) (variance_nonneg _ _)⟩) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 _
  have h0_ae : ∀ᵐ a ∂μ, 0 < a := by
    rw [ae_iff]; simpa [not_lt, Set.Iic_def] using hpos
  have h0_nn : ∀ᵐ a ∂μ, 0 ≤ a := h0_ae.mono fun _ h ↦ h.le
  have hmem2 : MemLp (sstKernel z) 2 (Measure.pi fun _ : Fin 2 ↦ μ) :=
    memLp_of_bounded (a := -1) (b := 1)
      ((ae_abs_sstKernel_le h0_nn hz).mono fun _ h ↦ abs_le.mp h)
      (measurable_sstKernel z).aestronglyMeasurable 2
  have hproj_ae : uStatProj1 μ (sstKernel z) =ᵐ[μ]
      fun x : ℝ ↦ sstProj1 μ z x - sstIndex μ z := by
    filter_upwards [h0_ae] with x hx
    exact uStatProj1_sstKernel_eq μ hpos hz hx
  have hvar_eq : Var[uStatProj1 μ (sstKernel z); μ] = Var[sstProj1 μ z; μ] := by
    rw [variance_congr hproj_ae, variance_sub_const]
    exact (measurable_sstProj1 μ z).aestronglyMeasurable
  have hclt := tendstoInDistribution_orderedUStatistic (r := 1) μ
    (isSymmetricKernel_sstKernel z) hmem2
  have hmean_eq : uStatMean μ (sstKernel z) = sstIndex μ z := by
    rw [uStatMean_def]
    exact sstKernel_mean_eq_sstIndex μ hpos hz
  simp_rw [← empiricalUStat_eq_orderedUStatistic (isSymmetricKernel_sstKernel z),
    ← sstEstimator_def, hmean_eq] at hclt
  have hvar_nn : 0 ≤ 4 * Var[sstProj1 μ z; μ] := mul_nonneg (by norm_num) hvar_pos.le
  have hv_eq : NNReal.mk (((1 + 1 : ℝ) ^ 2) * Var[uStatProj1 μ (sstKernel z); μ])
      (mul_nonneg (sq_nonneg _) (variance_nonneg _ _)) =
      ⟨sstAsympVar μ z, hvar_nn⟩ := by
    apply Subtype.ext
    change ((1 + 1 : ℝ) ^ 2) * Var[uStatProj1 μ (sstKernel z); μ] = sstAsympVar μ z
    rw [sstAsympVar_def, hvar_eq]
    norm_num
  have hpm_eq :
      (⟨(gaussianReal 0 (NNReal.mk (((1 + 1 : ℝ) ^ 2) * Var[uStatProj1 μ (sstKernel z); μ])
        (mul_nonneg (sq_nonneg _) (variance_nonneg _ _)))).map (id : ℝ → ℝ),
        by infer_instance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 ⟨sstAsympVar μ z, hvar_nn⟩).map (id : ℝ → ℝ),
        by infer_instance⟩ := by
    apply Subtype.ext
    exact congrArg (fun v : ℝ≥0 ↦ (gaussianReal 0 v).map (id : ℝ → ℝ)) hv_eq
  refine ⟨hclt.forall_aemeasurable, by fun_prop, ?_⟩
  have hclt_t := hclt.tendsto
  simp only [Nat.cast_one] at hclt_t
  exact hpm_eq ▸ hclt_t

end SSTAsymptoticNormality


end Papers.arxiv_2603_17327
