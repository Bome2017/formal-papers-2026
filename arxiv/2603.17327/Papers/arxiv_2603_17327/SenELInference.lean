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

public import Papers.arxiv_2603_17327.SenInference
public import Papers.arxiv_2603_17327.JackknifeEL
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Probability.Moments.Chebyshev

/-!
# Profile Empirical Likelihood and JEL Inference for the Sen Index

This module formalizes Sections 2.2 and 2.3 (Theorems 4 and 5) of Sreelakshmi, Suresh, and
Kattumannil (2026) for the Sen poverty index $S$:

- **Section 2.2 (Profile empirical likelihood, Theorem 4, repaired)**: establishes the exact
  pairwise coupling identity
  $$n^{-1}\sum_{i=1}^n \widehat{K}_n(X_i, S) = \frac{2(n-1)}{n} U_{1,n} - z S U_{2,n}$$
  (`avg_senEmpiricalELScoreFn_eq_of_injective`) and proves $-2\log L(S) \xrightarrow{d}
  (\sigma_3^2 / \sigma_4^2) \chi^2_1$ (`tendstoInDistribution_senProfileEL_scaled_chiSquared`).
- **Section 2.3 (Jackknife empirical likelihood, Theorem 5)**: proves $-2\log R_{\mathrm{JEL}}(S)
  \xrightarrow{d} \chi^2_1$ via Jing--Yuan--Zhou's JEL theorem applied to the symmetric kernel
  $\psi_1(x, y) - \frac{z S}{2} \psi_2(x, y)$ (`tendstoInDistribution_senJEL_chiSquared`).

## Formalization notes

See `README.md#formalization-notes` (Item 2) and `Counterexamples.lean` for the profile EL
Wilks limit in Theorem 4 of `arXiv:2603.17327v1`.
-/

@[expose] public section

namespace Papers.arxiv_2603_17327

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

private lemma ae_nonneg_of_Iic_zero' {μ : Measure ℝ} (hpos : μ (Set.Iic 0) = 0) :
    ∀ᵐ a ∂μ, 0 ≤ a := by
  have h0 : ∀ᵐ a ∂μ, 0 < a := by rw [ae_iff]; simpa [not_lt, Set.Iic_def] using hpos
  filter_upwards [h0] with a ha using ha.le

private lemma ae_nonneg_pi2' {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos_ae : ∀ᵐ a ∂μ, 0 ≤ a) :
    ∀ᵐ y ∂(Measure.pi fun _ : Fin 2 ↦ μ), 0 ≤ y 0 ∧ 0 ≤ y 1 := by
  have hae0 : ∀ᵐ y ∂(Measure.pi fun _ : Fin 2 ↦ μ), 0 ≤ y 0 :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 0).quasiMeasurePreserving.ae hpos_ae
  have hae1 : ∀ᵐ y ∂(Measure.pi fun _ : Fin 2 ↦ μ), 0 ≤ y 1 :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ μ) 1).quasiMeasurePreserving.ae hpos_ae
  filter_upwards [hae0, hae1] with y h0 h1 using ⟨h0, h1⟩

private lemma senDelta1_nonneg_of_ae' (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ a ∂μ, 0 ≤ a) {z : ℝ} (_hz : 0 ≤ z) : 0 ≤ senDelta1 μ z := by
  rw [senDelta1_def]
  refine integral_nonneg_of_ae ?_
  have h0_fst : ∀ᵐ p ∂(μ.prod μ), 0 ≤ p.1 := by
    rw [ae_iff]
    have hsub : {p : ℝ × ℝ | ¬ 0 ≤ p.1} ⊆ {a : ℝ | ¬ 0 ≤ a} ×ˢ Set.univ :=
      fun p hp ↦ ⟨hp, trivial⟩
    refine measure_mono_null hsub ?_
    rw [Measure.prod_prod, ae_iff.mp hpos, zero_mul]
  filter_upwards [h0_fst] with p hp
  split_ifs with h1
  · exact sub_nonneg.mpr (h1.1.le.trans h1.2)
  · exact le_rfl

private lemma integral_senKernel1_eq_senDelta1' (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ a ∂μ, 0 ≤ a) {z : ℝ} (hz : 0 ≤ z) :
    ∫ y : Fin 2 → ℝ, senKernel1 z y ∂(Measure.pi fun _ : Fin 2 ↦ μ) = senDelta1 μ z := by
  have h1 := (integral_senUStat1_and_senUStat2 μ hpos hz (by omega : 2 ≤ 2)).1
  have h2 : senUStat1 z = senKernel1 z := by
    funext y
    rw [senUStat1_def, empiricalUStat_def]
    let e0 : Fin 2 ↪o Fin 2 := RelEmbedding.refl (· ≤ ·)
    have huniq : ∀ e : Fin 2 ↪o Fin 2, e = e0 := fun e ↦ by
      ext i; fin_cases i
      · have hlt := e.strictMono (by decide : (0 : Fin 2) < 1); change (e 0).1 = 0; omega
      · have hlt := e.strictMono (by decide : (0 : Fin 2) < 1); change (e 1).1 = 1; omega
    rw [Fintype.sum_eq_single e0 (fun e he ↦ absurd (huniq e) he)]
    simp [e0]
  rwa [h2] at h1

private lemma integral_senKernel2_eq_senDelta2' (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ a ∂μ, 0 ≤ a) {z : ℝ} (hz : 0 ≤ z) :
    ∫ y : Fin 2 → ℝ, senKernel2 z y ∂(Measure.pi fun _ : Fin 2 ↦ μ) = senDelta2 μ z := by
  have h1 := (integral_senUStat1_and_senUStat2 μ hpos hz (by omega : 2 ≤ 2)).2
  have h2 : senUStat2 z = senKernel2 z := by
    funext y
    rw [senUStat2_def, empiricalUStat_def]
    let e0 : Fin 2 ↪o Fin 2 := RelEmbedding.refl (· ≤ ·)
    have huniq : ∀ e : Fin 2 ↪o Fin 2, e = e0 := fun e ↦ by
      ext i; fin_cases i
      · have hlt := e.strictMono (by decide : (0 : Fin 2) < 1); change (e 0).1 = 0; omega
      · have hlt := e.strictMono (by decide : (0 : Fin 2) < 1); change (e 1).1 = 1; omega
    rw [Fintype.sum_eq_single e0 (fun e he ↦ absurd (huniq e) he)]
    simp [e0]
  rwa [h2] at h1

private lemma senDelta1_le_z_mul_senDelta2_of_ae' (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ a ∂μ, 0 ≤ a) {z : ℝ} (hz : 0 ≤ z) :
    senDelta1 μ z ≤ z * senDelta2 μ z := by
  have h1 := integral_senKernel1_eq_senDelta1' μ hpos hz
  have h2 := integral_senKernel2_eq_senDelta2' μ hpos hz
  rw [← h1, ← h2, ← integral_const_mul]
  refine integral_mono_ae ?_ ?_ ?_
  · refine Integrable.of_bound (measurable_senKernel1 z).aestronglyMeasurable z ?_
    filter_upwards [ae_nonneg_pi2' hpos] with y hy using abs_senKernel1_le hz hy.1 hy.2
  · refine (Integrable.of_bound (measurable_senKernel2 z).aestronglyMeasurable 1 ?_).const_mul z
    exact ae_of_all _ fun y ↦ abs_senKernel2_le z y
  · filter_upwards [ae_nonneg_pi2' hpos] with y hy
    exact (senKernel1_nonneg_and_le_mul_senKernel2 hz hy.1 hy.2).2

private lemma abs_senDelta1_le' (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ a ∂μ, 0 ≤ a) {z : ℝ} (hz : 0 ≤ z) :
    |senDelta1 μ z| ≤ z := by
  have h0 := senDelta1_nonneg_of_ae' μ hpos hz
  have h1 := senDelta1_le_z_mul_senDelta2_of_ae' μ hpos hz
  have h2 : senDelta2 μ z ≤ 1 := by rw [senDelta2_def]; exact cdf_le_one μ z
  rw [abs_of_nonneg h0]; nlinarith

private lemma abs_senDelta2_le' (μ : Measure ℝ) (z : ℝ) :
    |senDelta2 μ z| ≤ 1 := by
  rw [senDelta2_def, abs_of_nonneg (cdf_nonneg μ z)]; exact cdf_le_one μ z

private lemma memLp_senKernel1' (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos_ae : ∀ᵐ a ∂μ, 0 ≤ a) {z : ℝ} (hz : 0 ≤ z) :
    MemLp (senKernel1 z) 2 (Measure.pi fun _ : Fin 2 ↦ μ) :=
  memLp_of_bounded (a := -z) (b := z)
    ((ae_nonneg_pi2' hpos_ae).mono fun _ hy ↦
      Set.mem_Icc.mpr (abs_le.mp (abs_senKernel1_le hz hy.1 hy.2)))
    (measurable_senKernel1 z).aestronglyMeasurable 2

private lemma memLp_senKernel2' (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℝ) :
    MemLp (senKernel2 z) 2 (Measure.pi fun _ : Fin 2 ↦ μ) :=
  memLp_of_bounded (a := -1) (b := 1)
    (ae_of_all _ fun y ↦ Set.mem_Icc.mpr (abs_le.mp (abs_senKernel2_le z y)))
    (measurable_senKernel2 z).aestronglyMeasurable 2

private lemma integral_finCons_fin2' (μ : Measure ℝ)
    (f : (Fin 2 → ℝ) → ℝ) (x : ℝ) :
    ∫ u : Fin 1 → ℝ, f (Fin.cons x u) ∂(Measure.pi fun _ : Fin 1 ↦ μ) =
      ∫ y : ℝ, f ![x, y] ∂μ := by
  have hcons (u : Fin 1 → ℝ) :
      f (Fin.cons x u) = f ![x, MeasurableEquiv.funUnique (Fin 1) ℝ u] := by
    congr 1; funext i; fin_cases i <;> rfl
  simp_rw [hcons]
  exact (measurePreserving_funUnique μ (Fin 1)).integral_comp' (g := fun y : ℝ ↦ f ![x, y])

private lemma integrable_senKernel1_sub_delta1' (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos_ae : ∀ᵐ a ∂μ, 0 ≤ a) {z : ℝ} (hz : 0 < z) (x : ℝ) :
    Integrable (fun y : ℝ ↦ senKernel1 z ![x, y] - senDelta1 μ z) μ := by
  refine (Integrable.of_bound
    ((measurable_senKernel1 z).comp (measurable_pi_iff.mpr fun i ↦ by
      fin_cases i
      · exact measurable_const
      · exact measurable_id)).aestronglyMeasurable (z + |x|) ?_).sub
    (integrable_const (senDelta1 μ z))
  filter_upwards [hpos_ae] with y hy0
  rw [Real.norm_eq_abs]
  change |senKernel1 z ![x, y]| ≤ z + |x|
  rw [senKernel1_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hb1 : |(if x < y ∧ y ≤ z then z - x else 0)| ≤ z + |x| := by
    split_ifs with h1
    · rw [abs_of_nonneg (by linarith [h1.1, h1.2])]; linarith [le_abs_self x, neg_le_abs x]
    · rw [abs_zero]; exact add_nonneg hz.le (abs_nonneg x)
  have hb2 : |(if y < x ∧ x ≤ z then z - y else 0)| ≤ z + |x| := by
    split_ifs with h2
    · rw [abs_of_nonneg (by linarith [hy0, h2.2])]; linarith [abs_nonneg x]
    · rw [abs_zero]; exact add_nonneg hz.le (abs_nonneg x)
  calc |((if x < y ∧ y ≤ z then z - x else 0) + (if y < x ∧ x ≤ z then z - y else 0)) / 2|
      = |(if x < y ∧ y ≤ z then z - x else 0) + (if y < x ∧ x ≤ z then z - y else 0)| / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ ((z + |x|) + (z + |x|)) / 2 := by
        gcongr; exact (abs_add_le _ _).trans (add_le_add hb1 hb2)
    _ = z + |x| := by ring

private lemma integrable_senKernel2_sub_delta2' (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (z x : ℝ) :
    Integrable (fun y : ℝ ↦ senKernel2 z ![x, y] - senDelta2 μ z) μ :=
  (Integrable.of_bound
    ((measurable_senKernel2 z).comp (measurable_pi_iff.mpr fun i ↦ by
      fin_cases i
      · exact measurable_const
      · exact measurable_id)).aestronglyMeasurable 1
    (ae_of_all _ fun y ↦ abs_senKernel2_le z ![x, y])).sub (integrable_const (senDelta2 μ z))

private lemma integral_senKernel1_sub_delta1' (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hpos : μ (Set.Iic 0) = 0)
    (hpos_ae : ∀ᵐ a ∂μ, 0 ≤ a) {z : ℝ} (hz : 0 < z) (x : ℝ) :
    ∫ y : ℝ, (senKernel1 z ![x, y] - senDelta1 μ z) ∂μ = senCenteredProj1 μ z x := by
  have hint1 := integrable_senKernel1_sub_delta1' μ hpos_ae hz x
  have h1 := uStatProj1_senKernel1_eq μ hpos hz x
  rw [uStatProj1_eq_integral_finCons, uStatMean_def,
    integral_senKernel1_eq_senDelta1' μ hpos_ae hz.le, integral_finCons_fin2'] at h1
  rw [integral_sub ((hint1.add (integrable_const (senDelta1 μ z))).congr
    (ae_of_all _ fun y ↦ by simp)) (integrable_const (senDelta1 μ z)),
    integral_const, probReal_univ, one_smul, h1, senCenteredProj1_def]

private lemma integral_senKernel2_sub_delta2' (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos_ae : ∀ᵐ a ∂μ, 0 ≤ a) {z : ℝ} (hz : 0 < z) (x : ℝ) :
    ∫ y : ℝ, (senKernel2 z ![x, y] - senDelta2 μ z) ∂μ = senCenteredProj2 μ z x := by
  have hint2 := integrable_senKernel2_sub_delta2' μ z x
  have h2 := uStatProj1_senKernel2_eq μ hpos_ae hz.le x
  rw [uStatProj1_eq_integral_finCons, uStatMean_def,
    integral_senKernel2_eq_senDelta2' μ hpos_ae hz.le, integral_finCons_fin2'] at h2
  rw [integral_sub ((hint2.add (integrable_const (senDelta2 μ z))).congr
    (ae_of_all _ fun y ↦ by simp)) (integrable_const (senDelta2 μ z)),
    integral_const, probReal_univ, one_smul, h2, senCenteredProj2_def]

/-! ### 1. Profile Empirical Likelihood for the Sen Index (Repaired Theorem 4) -/

section SenProfileEL

/-- Population estimating function $K(x, S) = (2(z - x)(F(z) - F(x)) - z S)\mathbf{1}_{x \le z}$
for the Sen index $S$. -/
noncomputable def senELScoreFn (μ : Measure ℝ) (z S x : ℝ) : ℝ :=
  if x ≤ z then 2 * (z - x) * (cdf μ z - cdf μ x) - z * S else 0

lemma senELScoreFn_def (μ : Measure ℝ) (z S x : ℝ) :
    senELScoreFn μ z S x =
      if x ≤ z then 2 * (z - x) * (cdf μ z - cdf μ x) - z * S else 0 := rfl

/-- Empirical plug-in estimating function
$\widehat{K}_n(X_i, S) = (2(z - X_i)(F_n(z) - F_n(X_i)) - z S)\mathbf{1}_{X_i \le z}$
evaluated at sample point $i$. -/
noncomputable def senEmpiricalELScoreFn {n : ℕ} (z S : ℝ)
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  have : NeZero n := ⟨(Fin.pos i).ne'⟩
  if x i ≤ z then
    2 * (z - x i) * (empiricalCdfOfFintype x z - empiricalCdfOfFintype x (x i)) - z * S
  else 0

/-- Repaired numerator asymptotic variance
$\sigma_3^2 = \mathrm{Var}\big((4 g_1(X) - z S)\mathbf{1}_{X \le z}\big)$
for the profile EL statistic of the Sen index. -/
noncomputable def senELNumVar (μ : Measure ℝ) (z : ℝ) : ℝ :=
  Var[fun x : ℝ ↦ if x ≤ z then 4 * senProj1 μ z x - z * senIndexRatio μ z else 0; μ]

lemma senELNumVar_def (μ : Measure ℝ) (z : ℝ) :
    senELNumVar μ z =
      Var[fun x : ℝ ↦ if x ≤ z then 4 * senProj1 μ z x - z * senIndexRatio μ z else 0; μ] := rfl

/-- Denominator limit $\sigma_4^2 = \mathbb{E}[K(X, S)^2]$ for the profile EL statistic of the
Sen index. -/
noncomputable def senELDenomMoment (μ : Measure ℝ) (z : ℝ) : ℝ :=
  ∫ x : ℝ, (senELScoreFn μ z (senIndexRatio μ z) x) ^ 2 ∂μ

lemma senELDenomMoment_def (μ : Measure ℝ) (z : ℝ) :
    senELDenomMoment μ z = ∫ x : ℝ, (senELScoreFn μ z (senIndexRatio μ z) x) ^ 2 ∂μ := rfl

/-- **Exact pairwise coupling identity** for $\widehat{K}_n(X_i, S)$: whenever $n \ge 2$ and
$X_0, \dots, X_{n-1}$ are pairwise distinct,
$$n^{-1} \sum_{i=0}^{n-1} \widehat{K}_n(X_i, S) =
  \frac{2(n - 1)}{n} U_{1,n} - z S U_{2,n}.$$ -/
theorem avg_senEmpiricalELScoreFn_eq_of_injective {n : ℕ} (hn : 2 ≤ n) (z S : ℝ)
    (x : Fin n → ℝ) :
    ((n : ℝ)⁻¹) * ∑ i : Fin n, senEmpiricalELScoreFn z S x i =
      (2 * ((n - 1 : ℕ) : ℝ) / (n : ℝ)) * senUStat1 z x - z * S * senUStat2 z x := by
  have : NeZero n := ⟨by omega⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcdf_diff (i : Fin n) (hiz : x i ≤ z) :
      empiricalCdfOfFintype x z - empiricalCdfOfFintype x (x i) =
        ((n : ℝ)⁻¹) * ∑ j : Fin n, if x i < x j ∧ x j ≤ z then (1 : ℝ) else 0 := by
    simp only [empiricalCdfOfFintype_apply, Fintype.card_fin, ← mul_sub,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
    by_cases h1 : x j ≤ z <;> by_cases h2 : x j ≤ x i
    · have : ¬ (x i < x j ∧ x j ≤ z) := fun h ↦ not_lt.mpr h2 h.1
      simp [h1, h2]
    · have : x i < x j ∧ x j ≤ z := ⟨not_le.mp h2, h1⟩
      simp [h1, h2, this]
    · exact absurd (h2.trans hiz) h1
    · have : ¬ (x i < x j ∧ x j ≤ z) := fun h ↦ h1 h.2
      simp [h1, h2]
  have hsum_k : ∑ i : Fin n, senEmpiricalELScoreFn z S x i =
      (2 * ((n : ℝ)⁻¹)) *
          ∑ i : Fin n, ∑ j : Fin n, (if x i < x j ∧ x j ≤ z then z - x i else 0) -
        z * S * ∑ i : Fin n, (if x i ≤ z then (1 : ℝ) else 0) := by
    have hterm (i : Fin n) :
        senEmpiricalELScoreFn z S x i =
          (2 * ((n : ℝ)⁻¹)) *
              ∑ j : Fin n, (if x i < x j ∧ x j ≤ z then z - x i else 0) -
            z * S * (if x i ≤ z then (1 : ℝ) else 0) := by
      dsimp only [senEmpiricalELScoreFn]
      by_cases hiz : x i ≤ z
      · rw [hcdf_diff i hiz]
        simp only [hiz, ↓reduceIte]
        have hs : ∑ j : Fin n, (z - x i) * (((n : ℝ)⁻¹) *
            if x i < x j ∧ x j ≤ z then (1 : ℝ) else 0) =
            ((n : ℝ)⁻¹) * ∑ j : Fin n, (if x i < x j ∧ x j ≤ z then z - x i else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
        simp only [← Finset.mul_sum] at hs
        linear_combination 2 * hs
      · simp only [hiz, ↓reduceIte]
        have hs : ∑ j : Fin n, (if x i < x j ∧ x j ≤ z then z - x i else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hnot : ¬ (x i < x j ∧ x j ≤ z) := fun h ↦ hiz (h.1.le.trans h.2)
          simp [hnot]
        rw [hs]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hpair_sum :
      ∑ i : Fin n, ∑ j : Fin n, (if x i < x j ∧ x j ≤ z then z - x i else 0) =
        2 * ∑ e : Fin 2 ↪o Fin n, senKernel1 z (x ∘ e) := by
    have hdiag :
        ∑ i : Fin n, ∑ j : Fin n, (if x i < x j ∧ x j ≤ z then z - x i else 0) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
          (if x p.1 < x p.2 ∧ x p.2 ≤ z then z - x p.1 else 0) := by
      rw [← Fintype.sum_prod_type', Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p.1 = p.2 <;> simp [hp]
    rw [hdiag]
    have hsplit_ord :
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2) =
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) ∪
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2)
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1) := by
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact lt_asymm h1.2 h2.2
    rw [hsplit_ord, Finset.sum_union hdisj]
    have hswap :
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1),
          (if x p.1 < x p.2 ∧ x p.2 ≤ z then z - x p.1 else 0) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (if x p.2 < x p.1 ∧ x p.1 ≤ z then z - x p.2 else 0) := by
      refine Finset.sum_bij (fun p _ ↦ Prod.swap p)
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
        (fun _ _ _ _ hEq ↦ Prod.swap_injective hEq)
        (fun p hp ↦ ⟨Prod.swap p, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp,
          Prod.swap_swap p⟩)
        (fun _ _ ↦ rfl)
    rw [hswap, ← Finset.sum_add_distrib]
    have hbi :
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          ((if x p.1 < x p.2 ∧ x p.2 ≤ z then z - x p.1 else 0) +
           (if x p.2 < x p.1 ∧ x p.1 ≤ z then z - x p.2 else 0)) =
        ∑ e : Fin 2 ↪o Fin n, 2 * senKernel1 z (x ∘ e) := by
      refine Finset.sum_bij
        (fun (p : Fin n × Fin n)
            (hp : p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)) ↦
          let hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          OrderEmbedding.ofStrictMono ![p.1, p.2] (fun a b hab ↦ by
            fin_cases a <;> fin_cases b <;>
              first | exact absurd hab (by decide) | exact hlt))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ _ p₂ _ hEq ↦ Prod.ext
          (DFunLike.congr_fun hEq 0) (DFunLike.congr_fun hEq 1))
        (fun e _ ↦ ⟨(e 0, e 1),
          Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, e.strictMono (by decide : (0 : Fin 2) < 1)⟩,
          DFunLike.ext _ _ fun a ↦ by fin_cases a <;> rfl⟩)
        (fun _ _ ↦ by
          simp only [senKernel1_def, Function.comp_apply]
          exact (mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)).symm)
    rw [hbi, ← Finset.mul_sum]
  have hsingle_sum :
      ∑ i : Fin n, (if x i ≤ z then (1 : ℝ) else 0) =
        (n : ℝ) * senUStat2 z x := by
    rw [senUStat2_def, empiricalUStat_def]
    have hch : (((n.choose 2 : ℕ) : ℝ)) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 := by
      have : n.choose 2 * 2 = n * (n - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
      have hcast : (((n.choose 2 : ℕ) : ℝ)) * 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast this
      linarith
    have hsum2 : ∑ e : Fin 2 ↪o Fin n, senKernel2 z (x ∘ e) =
        (((n - 1 : ℕ) : ℝ) / 2) * ∑ i : Fin n, (if x i ≤ z then (1 : ℝ) else 0) := by
      simp_rw [senKernel2_def, Function.comp_apply, ← Finset.sum_div, Finset.sum_add_distrib]
      have hcount :
          (∑ e : Fin 2 ↪o Fin n, if x (e 0) ≤ z then (1 : ℝ) else 0) +
            (∑ e : Fin 2 ↪o Fin n, if x (e 1) ≤ z then (1 : ℝ) else 0) =
          ∑ k : Fin n, (if x k ≤ z then (1 : ℝ) else 0) *
            ((Finset.univ.filter fun e : Fin 2 ↪o Fin n ↦ k ∈ Finset.univ.image e).card : ℝ) := by
        have h_each (e : Fin 2 ↪o Fin n) :
            (if x (e 0) ≤ z then (1 : ℝ) else 0) + (if x (e 1) ≤ z then (1 : ℝ) else 0) =
            ∑ k : Fin n, (if x k ≤ z then (1 : ℝ) else 0) *
              (if k ∈ Finset.univ.image e then (1 : ℝ) else 0) := by
          have himg : Finset.univ.image e = {e 0, e 1} := by
            ext k; simp [Fin.exists_fin_two, eq_comm]
          have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
          rw [himg, ← Finset.add_sum_erase _ _ (Finset.mem_univ (e 0)),
            ← Finset.add_sum_erase _ _
              (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ (e 1)⟩)]
          have hrest : ∑ k ∈ (Finset.univ.erase (e 0)).erase (e 1),
              (if x k ≤ z then (1 : ℝ) else 0) *
                (if k ∈ ({e 0, e 1} : Finset (Fin n)) then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            rw [Finset.mem_erase, Finset.mem_erase] at hk
            simp [hk.1, hk.2.1]
          rw [hrest]
          simp [hne, hne.symm]
        rw [← Finset.sum_add_distrib]
        simp_rw [h_each]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_sum, Finset.sum_boole]
      rw [hcount]
      have hcard_mem (k : Fin n) :
          (Finset.univ.filter fun e : Fin 2 ↪o Fin n ↦ k ∈ Finset.univ.image e).card = n - 1 := by
        simpa [Nat.choose_one_right] using
          card_orderEmbedding_mem_range (d := 2) (n := n) (by decide : 1 ≤ 2) k
      simp_rw [hcard_mem, ← Finset.sum_mul]
      ring
    rw [hch, hsum2]
    have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne, hn1_ne]
  have hU1_sum : ∑ e : Fin 2 ↪o Fin n, senKernel1 z (x ∘ e) =
      ((n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2) * senUStat1 z x := by
    rw [senUStat1_def, empiricalUStat_def]
    have hch : (((n.choose 2 : ℕ) : ℝ)) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 := by
      have : n.choose 2 * 2 = n * (n - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
      have hcast : (((n.choose 2 : ℕ) : ℝ)) * 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast this
      linarith
    rw [hch]
    have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne, hn1_ne]
  rw [hsum_k, hpair_sum, hU1_sum, hsingle_sum]
  have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne, hn1_ne]

private lemma tendsto_measureReal_ge_of_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}
    (hZ_meas : ∀ n, Measurable (Z n))
    (hZ_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ P.real {ω | δ ≤ Z n ω}) atTop (𝓝 0) := by
  let B : ℕ → Set Ω := fun n ↦ ⋃ k ≥ n, {ω | δ ≤ Z k ω}
  have hB_meas (n : ℕ) : MeasurableSet (B n) :=
    MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_le measurable_const (hZ_meas k)
  have hB_anti : Antitone B := by
    intro m n hmn ω hω
    simp only [B, Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
    obtain ⟨k, hk, hzk⟩ := hω
    exact ⟨k, hmn.trans hk, hzk⟩
  have hinter_sub : (⋂ n, B n) ⊆ {ω | ¬ Tendsto (fun n ↦ Z n ω) atTop (𝓝 0)} := by
    intro ω hω ht
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp ht) δ hδ)
    have hωN := Set.mem_iInter.mp hω N
    simp only [B, Set.mem_iUnion, Set.mem_ofPred_eq] at hωN
    obtain ⟨k, hk, hzk⟩ := hωN
    have hlt := hN k hk
    rw [Real.dist_eq, sub_zero] at hlt
    linarith [(le_abs_self (Z k ω)).trans_lt hlt]
  have hinter_null : P (⋂ n, B n) = 0 :=
    measure_mono_null hinter_sub (ae_iff.mp hZ_ae)
  have hB_tendsto : Tendsto (fun n ↦ P (B n)) atTop (𝓝 0) :=
    hinter_null ▸ tendsto_measure_iInter_atTop
      (fun n ↦ (hB_meas n).nullMeasurableSet) hB_anti ⟨0, measure_ne_top P _⟩
  have hB_real : Tendsto (fun n ↦ P.real (B n)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_real
    (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_mono ?_
  exact Set.subset_iUnion_of_subset n (Set.subset_iUnion_of_subset le_rfl Set.Subset.rfl)

private lemma tendsto_prob_ksDist_ge (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun (n : ℕ) ↦
      (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
        {x : Fin (n + 1) → ℝ | δ ≤
          sSup (Set.range fun t : ℝ ↦ |empiricalCdfOfFintype x t - cdf μ t|)})
      atTop (𝓝 0) := by
  have hind_inf : iIndepFun (fun i (ω : ℕ → ℝ) ↦ ω i) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
    iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : ℝ → ℝ)) (fun _ ↦ measurable_id)
  have hgc_ae := tendsto_sSup_abs_empiricalCdf_sub_cdf_ae
    (fun i : ℕ ↦ measurable_pi_apply i)
    (fun i : ℕ ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i).map_eq)
    (fun _ _ hij ↦ hind_inf.indepFun hij)
  have hks_meas (m : ℕ) [NeZero m] :
      Measurable (fun x : Fin m → ℝ ↦
        sSup (Set.range fun t : ℝ ↦ |empiricalCdfOfFintype x t - cdf μ t|)) := by
    have hfun : (fun x : Fin m → ℝ ↦
        sSup (Set.range fun t : ℝ ↦ |empiricalCdfOfFintype x t - cdf μ t|)) =
        fun x : Fin m → ℝ ↦
          kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) μ := by
      funext x; rw [kolmogorovSmirnovDist_def]; rfl
    rw [hfun]
    exact measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype μ
  have h0 : Tendsto (fun k : ℕ ↦
      (Measure.infinitePi fun _ : ℕ ↦ μ).real
        {ω : ℕ → ℝ | δ ≤
          sSup (Set.range fun t : ℝ ↦
            |empiricalCdf (fun i ↦ ω i) k t - cdf μ t|)}) atTop (𝓝 0) :=
    tendsto_measureReal_ge_of_tendsto_ae (Measure.infinitePi fun _ : ℕ ↦ μ)
      (fun k ↦ by
        have h_eq : (fun ω : ℕ → ℝ ↦
            sSup (Set.range fun t : ℝ ↦
              |empiricalCdf (fun i ↦ ω i) k t - cdf μ t|)) =
            fun ω : ℕ → ℝ ↦
              sSup (Set.range fun t : ℝ ↦
                |empiricalCdfOfFintype (fun i : Fin (k + 1) ↦ ω i.1) t - cdf μ t|) := by
          funext ω
          simp only [empiricalCdf_eq_empiricalCdfOfFintype]
        rw [h_eq]
        exact (hks_meas (k + 1)).comp
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1))
      hgc_ae hδ
  have h_eq_fn : (fun n : ℕ ↦
      (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
        {x : Fin (n + 1) → ℝ | δ ≤
          sSup (Set.range fun t : ℝ ↦ |empiricalCdfOfFintype x t - cdf μ t|)}) =
      (fun k : ℕ ↦
        (Measure.infinitePi fun _ : ℕ ↦ μ).real
          {ω : ℕ → ℝ | δ ≤
            sSup (Set.range fun t : ℝ ↦
              |empiricalCdf (fun i ↦ ω i) k t - cdf μ t|)}) := by
    funext n
    have hind_fin : iIndepFun (fun (i : Fin (n + 1)) (ω : ℕ → ℝ) ↦ ω i.1)
        (Measure.infinitePi fun _ : ℕ ↦ μ) :=
      hind_inf.precomp (g := fun i : Fin (n + 1) ↦ i.1) (fun _ _ h ↦ Fin.ext h)
    have hmap_fin : (Measure.infinitePi fun _ : ℕ ↦ μ).map
        (fun (ω : ℕ → ℝ) (i : Fin (n + 1)) ↦ ω i.1) = Measure.pi fun _ : Fin (n + 1) ↦ μ := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map
        (fun i : Fin (n + 1) ↦ (measurable_pi_apply i.1).aemeasurable)).1 hind_fin]
      congr 1; funext i; exact Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μ) i.1
    have hmp : MeasurePreserving (fun (ω : ℕ → ℝ) (i : Fin (n + 1)) ↦ ω i.1)
        (Measure.infinitePi fun _ : ℕ ↦ μ) (Measure.pi fun _ : Fin (n + 1) ↦ μ) :=
      ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1, hmap_fin⟩
    have hpre : (fun (ω : ℕ → ℝ) (i : Fin (n + 1)) ↦ ω i.1) ⁻¹'
        {x : Fin (n + 1) → ℝ | δ ≤
          sSup (Set.range fun t : ℝ ↦ |empiricalCdfOfFintype x t - cdf μ t|)} =
        {ω : ℕ → ℝ | δ ≤
          sSup (Set.range fun t : ℝ ↦
            |empiricalCdf (fun i ↦ ω i) n t - cdf μ t|)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, empiricalCdf_eq_empiricalCdfOfFintype]
    rw [← hpre, hmp.measureReal_preimage
      ((measurableSet_le measurable_const (hks_meas (n + 1))).nullMeasurableSet)]
  rw [h_eq_fn]
  exact h0

private lemma tendsto_prob_senEmpScore_sq_sub_ge
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) {z S : ℝ} (hz : 0 < z) (hS_nn : 0 ≤ S)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun (n : ℕ) ↦
      (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
        {x : Fin (n + 1) → ℝ | ε ≤
          |((n + 1 : ℕ) : ℝ)⁻¹ *
            ∑ i : Fin (n + 1), (senEmpiricalELScoreFn z S x i) ^ 2 -
            ∫ a : ℝ, (senELScoreFn μ z S a) ^ 2 ∂μ|})
      atTop (𝓝 0) := by
  have hpos_ae := ae_nonneg_of_Iic_zero' hpos
  let C := 2 * z + z * S
  have hC_pos : 0 < C := by positivity
  have hscore_meas : Measurable (senELScoreFn μ z S) := by
    unfold senELScoreFn
    have h1 : Measurable (fun x : ℝ ↦ z - x) := measurable_const.sub measurable_id
    have h2 : Measurable (fun x : ℝ ↦ cdf μ z - cdf μ x) :=
      measurable_const.sub (monotone_cdf μ).measurable
    have h3 : Measurable (fun x : ℝ ↦ 2 * (z - x) * (cdf μ z - cdf μ x) - z * S) :=
      ((h1.const_mul 2).mul h2).sub measurable_const
    exact Measurable.ite measurableSet_Iic h3 measurable_const
  have hscore_ae_bdd : ∀ᵐ a ∂μ, |senELScoreFn μ z S a| ≤ C := by
    filter_upwards [hpos_ae] with a ha0
    unfold senELScoreFn
    split_ifs with haz
    · have h1 := cdf_nonneg μ a
      have h2 : cdf μ a ≤ cdf μ z := (monotone_cdf μ) haz
      have h3 : cdf μ z ≤ 1 := cdf_le_one μ z
      rw [abs_le]; constructor <;> nlinarith
    · simp [hC_pos.le]
  have hsq_mem2 : MemLp (fun a : ℝ ↦ (senELScoreFn μ z S a) ^ 2) 2 μ :=
    memLp_of_bounded (a := 0) (b := C ^ 2)
      (by
        filter_upwards [hscore_ae_bdd] with a ha
        refine Set.mem_Icc.mpr ⟨sq_nonneg _, ?_⟩
        have h2 : |senELScoreFn μ z S a| ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
        rwa [sq_abs] at h2)
      (hscore_meas.pow_const 2).aestronglyMeasurable 2
  let m2 := ∫ a : ℝ, (senELScoreFn μ z S a) ^ 2 ∂μ
  let V0 := Var[fun a : ℝ ↦ (senELScoreFn μ z S a) ^ 2; μ]
  let δ_gc := ε / (16 * C * z + 1)
  have hδ_gc_pos : 0 < δ_gc := by positivity
  have hgc_prob := tendsto_prob_ksDist_ge μ hδ_gc_pos
  rw [Metric.tendsto_nhds] at hgc_prob ⊢
  intro η hη
  have hgc_ev := hgc_prob (η / 2) (half_pos hη)
  have hwlln_ev : ∀ᶠ n in atTop,
      (V0 / (ε / 2) ^ 2) * (((n + 1 : ℕ) : ℝ)⁻¹) < η / 2 := by
    have ht0 := (tendsto_const_nhds (x := V0 / (ε / 2) ^ 2)).mul
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1))
    rw [mul_zero] at ht0
    exact ht0.eventually (gt_mem_nhds (half_pos hη))
  filter_upwards [hwlln_ev, hgc_ev] with n hlt h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h2 ⊢
  let πn := Measure.pi fun _ : Fin (n + 1) ↦ μ
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have h1 : πn.real {x : Fin (n + 1) → ℝ | ε / 2 ≤
      |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (senELScoreFn μ z S (x i)) ^ 2 - m2|} < η / 2 := by
    have hvar_sum : Var[fun x : Fin (n + 1) → ℝ ↦
        ∑ i : Fin (n + 1), (senELScoreFn μ z S (x i)) ^ 2; πn] = ((n + 1 : ℕ) : ℝ) * V0 := by
      have hfun : (fun x : Fin (n + 1) → ℝ ↦
          ∑ i : Fin (n + 1), (senELScoreFn μ z S (x i)) ^ 2) =
          ∑ i : Fin (n + 1), fun x : Fin (n + 1) → ℝ ↦ (senELScoreFn μ z S (x i)) ^ 2 := by
        ext x; simp
      rw [hfun, variance_sum_pi (fun _ : Fin (n + 1) ↦ hsq_mem2), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmean_sum : ∫ x : Fin (n + 1) → ℝ,
        ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (senELScoreFn μ z S (x i)) ^ 2 ∂πn = m2 := by
      dsimp only [πn]
      rw [integral_const_mul,
        integral_finsetSum (f := fun i (x : Fin (n + 1) → ℝ) ↦ (senELScoreFn μ z S (x i)) ^ 2)
          Finset.univ fun i _ ↦ MemLp.integrable one_le_two
            (hsq_mem2.comp_measurePreserving (measurePreserving_eval _ i))]
      have heval (i : Fin (n + 1)) :
          ∫ x : Fin (n + 1) → ℝ, (senELScoreFn μ z S (x i)) ^ 2
            ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) = m2 := by
        have hmp := measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ) i
        have h1' : ∫ x : Fin (n + 1) → ℝ, (senELScoreFn μ z S (x i)) ^ 2
            ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) =
            ∫ a : ℝ, (senELScoreFn μ z S a) ^ 2
              ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ).map (Function.eval i) :=
          (integral_map hmp.measurable.aemeasurable
            (by rw [hmp.map_eq]; exact (hscore_meas.pow_const 2).aestronglyMeasurable)).symm
        rw [h1', hmp.map_eq]
      simp_rw [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    have hcheb_enn := ProbabilityTheory.meas_ge_le_variance_div_sq
      (X := fun x : Fin (n + 1) → ℝ ↦
        ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (senELScoreFn μ z S (x i)) ^ 2)
      ((memLp_finsetSum Finset.univ fun i _ ↦
        hsq_mem2.comp_measurePreserving (measurePreserving_eval _ i)).const_mul _)
      (half_pos hε)
    have hcheb : πn.real {x : Fin (n + 1) → ℝ | ε / 2 ≤
        |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (senELScoreFn μ z S (x i)) ^ 2 - m2|} ≤
        Var[fun x : Fin (n + 1) → ℝ ↦
          ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (senELScoreFn μ z S (x i)) ^ 2; πn] /
          (ε / 2) ^ 2 := by
      rw [← hmean_sum]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb_enn).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
    rw [variance_const_mul, hvar_sum] at hcheb
    have hlim_eq : ((((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 * (((n + 1 : ℕ) : ℝ) * V0)) / (ε / 2) ^ 2 =
        (V0 / (ε / 2) ^ 2) * (((n + 1 : ℕ) : ℝ)⁻¹) := by
      field_simp [hn_pos.ne']
    rw [hlim_eq] at hcheb
    exact hcheb.trans_lt hlt
  have hae_pos : ∀ᵐ x ∂πn, ∀ i : Fin (n + 1), 0 ≤ x i := by
    rw [ae_all_iff]; intro i
    exact (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ) i).quasiMeasurePreserving.ae hpos_ae
  have hunion :
      {x : Fin (n + 1) → ℝ | ε ≤
        |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (senEmpiricalELScoreFn z S x i) ^ 2 - m2|} ⊆
      {x : Fin (n + 1) → ℝ | ε / 2 ≤
        |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (senELScoreFn μ z S (x i)) ^ 2 - m2|} ∪
      {x : Fin (n + 1) → ℝ | δ_gc ≤
        sSup (Set.range fun t : ℝ ↦ |empiricalCdfOfFintype x t - cdf μ t|)} ∪
      {x : Fin (n + 1) → ℝ | ¬ ∀ i : Fin (n + 1), 0 ≤ x i} := by
    intro x hx
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hx ⊢
    by_contra! hnot
    obtain ⟨⟨h1', h2'⟩, hxpos⟩ := hnot
    have hsup_bdd : BddAbove (Set.range fun t : ℝ ↦ |empiricalCdfOfFintype x t - cdf μ t|) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨t, rfl⟩
      have ha1 := empiricalCdfOfFintype_nonneg x t
      have ha2 := empiricalCdfOfFintype_le_one x t
      have ha3 := cdf_nonneg μ t
      have ha4 := cdf_le_one μ t
      rw [abs_le]; constructor <;> linarith
    have hsq : ∀ u v : ℝ, |u| ≤ C → |v| ≤ C → |u - v| ≤ 4 * z * δ_gc →
        |u ^ 2 - v ^ 2| < ε / 2 := by
      intro u v hu hv huv
      have huv_sum : |u + v| ≤ 2 * C := (abs_add_le u v).trans (by linarith)
      have hprod : |u - v| * |u + v| ≤ (4 * z * δ_gc) * (2 * C) :=
        mul_le_mul huv huv_sum (abs_nonneg _) (by positivity)
      have hlt_eps : (4 * z * δ_gc) * (2 * C) < ε / 2 := by
        dsimp [δ_gc]
        have hden_pos : 0 < 16 * C * z + 1 := by positivity
        rw [show (4 * z * (ε / (16 * C * z + 1))) * (2 * C) =
          ε * (8 * C * z) / (16 * C * z + 1) by ring, div_lt_div_iff₀ hden_pos (by norm_num)]
        nlinarith [mul_pos hC_pos hz]
      rw [show u ^ 2 - v ^ 2 = (u - v) * (u + v) by ring, abs_mul]
      linarith
    have hterm_diff (i : Fin (n + 1)) :
        |(senEmpiricalELScoreFn z S x i) ^ 2 - (senELScoreFn μ z S (x i)) ^ 2| < ε / 2 := by
      unfold senEmpiricalELScoreFn senELScoreFn
      by_cases hiz : x i ≤ z
      · simp only [hiz, ↓reduceIte]
        have ha_bdd : |2 * (z - x i) * (empiricalCdfOfFintype x z -
            empiricalCdfOfFintype x (x i)) - z * S| ≤ C := by
          have ha1 := empiricalCdfOfFintype_nonneg x (x i)
          have ha2 := empiricalCdfOfFintype_le_one x z
          have ha3 := (empiricalCdfOfFintype x).mono hiz
          rw [abs_le]; constructor <;> nlinarith [hxpos i]
        have hb_bdd : |2 * (z - x i) * (cdf μ z - cdf μ (x i)) - z * S| ≤ C := by
          have hb1 := cdf_nonneg μ (x i)
          have hb2 := cdf_le_one μ z
          have hb3 := (monotone_cdf μ) hiz
          rw [abs_le]; constructor <;> nlinarith [hxpos i]
        have hdz : |empiricalCdfOfFintype x z - cdf μ z| ≤ δ_gc :=
          (le_csSup hsup_bdd ⟨z, rfl⟩).trans h2'.le
        have hdxi : |empiricalCdfOfFintype x (x i) - cdf μ (x i)| ≤ δ_gc :=
          (le_csSup hsup_bdd ⟨x i, rfl⟩).trans h2'.le
        have hsub_le : |(empiricalCdfOfFintype x z - cdf μ z) -
            (empiricalCdfOfFintype x (x i) - cdf μ (x i))| ≤ 2 * δ_gc :=
          (abs_sub _ _).trans (by linarith)
        have hlin_diff :
            |(2 * (z - x i) * (empiricalCdfOfFintype x z - empiricalCdfOfFintype x (x i)) -
              z * S) - (2 * (z - x i) * (cdf μ z - cdf μ (x i)) - z * S)| ≤ 4 * z * δ_gc := by
          have heq :
              (2 * (z - x i) * (empiricalCdfOfFintype x z - empiricalCdfOfFintype x (x i)) -
                z * S) - (2 * (z - x i) * (cdf μ z - cdf μ (x i)) - z * S) =
              2 * (z - x i) * ((empiricalCdfOfFintype x z - cdf μ z) -
                (empiricalCdfOfFintype x (x i) - cdf μ (x i))) := by ring
          rw [heq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg (by linarith)]
          nlinarith [hxpos i]
        exact hsq _ _ ha_bdd hb_bdd hlin_diff
      · simp [hiz, half_pos hε]
    have havg_diff :
        |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (senEmpiricalELScoreFn z S x i) ^ 2 -
          ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (senELScoreFn μ z S (x i)) ^ 2| < ε / 2 := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
      calc ((n + 1 : ℕ) : ℝ)⁻¹ *
              |∑ i : Fin (n + 1),
                ((senEmpiricalELScoreFn z S x i) ^ 2 - (senELScoreFn μ z S (x i)) ^ 2)|
            ≤ ((n + 1 : ℕ) : ℝ)⁻¹ *
                ∑ i : Fin (n + 1),
                  |(senEmpiricalELScoreFn z S x i) ^ 2 - (senELScoreFn μ z S (x i)) ^ 2| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ < ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ _ : Fin (n + 1), (ε / 2) :=
              mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty
                Finset.univ_nonempty fun i _ ↦ hterm_diff i) (inv_pos.mpr hn_pos)
        _ = ε / 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    linarith [abs_sub_le
      (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (senEmpiricalELScoreFn z S x i) ^ 2)
      (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (senELScoreFn μ z S (x i)) ^ 2) m2]
  have hnull_neg : πn.real {x : Fin (n + 1) → ℝ | ¬ ∀ i : Fin (n + 1), 0 ≤ x i} = 0 := by
    rw [Measure.real, ENNReal.toReal_eq_zero_iff]; left
    rw [ae_iff] at hae_pos; exact hae_pos
  have hu1 := measureReal_union_le (μ := πn)
    ({x : Fin (n + 1) → ℝ | ε / 2 ≤
      |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (senELScoreFn μ z S (x i)) ^ 2 - m2|} ∪
    {x : Fin (n + 1) → ℝ | δ_gc ≤
      sSup (Set.range fun t : ℝ ↦ |empiricalCdfOfFintype x t - cdf μ t|)})
    {x : Fin (n + 1) → ℝ | ¬ ∀ i : Fin (n + 1), 0 ≤ x i}
  have hu2 := measureReal_union_le (μ := πn)
    {x : Fin (n + 1) → ℝ | ε / 2 ≤
      |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (senELScoreFn μ z S (x i)) ^ 2 - m2|}
    {x : Fin (n + 1) → ℝ | δ_gc ≤
      sSup (Set.range fun t : ℝ ↦ |empiricalCdfOfFintype x t - cdf μ t|)}
  have hmono := measureReal_mono (μ := πn) hunion
  dsimp only [πn, m2] at hmono h1 hu1 hu2 ⊢
  linarith

private lemma tendsto_prob_max_senEmpScore_ge
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) {z S : ℝ} (hz : 0 < z) (hS_nn : 0 ≤ S)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun (n : ℕ) ↦
      (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
        {x : Fin (n + 1) → ℝ | ∃ i : Fin (n + 1),
          ε * Real.sqrt (n + 1 : ℕ) ≤ |senEmpiricalELScoreFn z S x i|})
      atTop (𝓝 0) := by
  have hpos_ae := ae_nonneg_of_Iic_zero' hpos
  let C := 2 * z + z * S
  rw [Metric.tendsto_nhds]
  intro η hη
  have hsqrt_tendsto :
      Tendsto (fun n : ℕ ↦ ε * Real.sqrt (n + 1 : ℕ)) atTop atTop :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).comp
      (tendsto_add_atTop_nat 1)).const_mul_atTop hε
  filter_upwards [hsqrt_tendsto.eventually_gt_atTop C] with n hC
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let πn := Measure.pi fun _ : Fin (n + 1) ↦ μ
  have hae_pos : ∀ᵐ x ∂πn, ∀ i : Fin (n + 1), 0 ≤ x i := by
    rw [ae_all_iff]; intro i
    exact (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ) i).quasiMeasurePreserving.ae hpos_ae
  have hsub : {x : Fin (n + 1) → ℝ | ∃ i : Fin (n + 1),
      ε * Real.sqrt (n + 1 : ℕ) ≤ |senEmpiricalELScoreFn z S x i|} ⊆
      {x : Fin (n + 1) → ℝ | ¬ ∀ i : Fin (n + 1), 0 ≤ x i} := by
    intro x ⟨i, hi⟩ hxpos
    have hWi : |senEmpiricalELScoreFn z S x i| ≤ C := by
      unfold senEmpiricalELScoreFn
      split_ifs with hiz
      · have h1 := empiricalCdfOfFintype_nonneg x (x i)
        have h2 := empiricalCdfOfFintype_le_one x z
        have h3 := (empiricalCdfOfFintype x).mono hiz
        rw [abs_le]; constructor <;> nlinarith [hxpos i]
      · simp [show 0 ≤ C by positivity]
    linarith
  have hzero : πn.real {x : Fin (n + 1) → ℝ | ∃ i : Fin (n + 1),
      ε * Real.sqrt (n + 1 : ℕ) ≤ |senEmpiricalELScoreFn z S x i|} = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    calc πn.real {x : Fin (n + 1) → ℝ | ∃ i : Fin (n + 1),
            ε * Real.sqrt (n + 1 : ℕ) ≤ |senEmpiricalELScoreFn z S x i|}
          ≤ πn.real {x : Fin (n + 1) → ℝ | ¬ ∀ i : Fin (n + 1), 0 ≤ x i} :=
            measureReal_mono hsub
      _ = 0 := by
          rw [Measure.real, ENNReal.toReal_eq_zero_iff]; left
          rw [ae_iff] at hae_pos; exact hae_pos
  rw [hzero]; exact hη

/-- **Theorem 4 (Repaired profile EL Wilks theorem for the Sen index, `\label{thm:el}`)**:
for an atomless probability measure $\mu$ on $\mathbb{R}$ supported on $(0, \infty)$ with
$z > 0$, $F(z) > 0$, $\sigma_3^2 = \mathrm{senELNumVar}\,\mu\,z > 0$, and
$\sigma_4^2 = \mathrm{senELDenomMoment}\,\mu\,z > 0$,
$$-2\log L(S) \xrightarrow{d} \frac{\sigma_3^2}{\sigma_4^2} \chi^2_1.$$ -/
theorem tendstoInDistribution_senProfileEL_scaled_chiSquared
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hpos : μ (Set.Iic 0) = 0) {z : ℝ} (hz : 0 < z) (hFz : 0 < cdf μ z)
    (hs3_pos : 0 < senELNumVar μ z) (hs4_pos : 0 < senELDenomMoment μ z) :
    have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin (n + 1) → ℝ) ↦
        elLogRatio (senEmpiricalELScoreFn z (senIndexRatio μ z) x))
      atTop (fun t : ℝ ↦ (senELNumVar μ z / senELDenomMoment μ z) * t)
      (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ)
      (TauCeti.Probability.chiSquaredMeasure 1) := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hpos_ae := ae_nonneg_of_Iic_zero' hpos
  let S := senIndexRatio μ z
  let Fz := cdf μ z
  have hFz_pos : 0 < Fz := hFz
  have hS_nn : 0 ≤ S := by
    dsimp [S]; rw [senIndexRatio_def]
    exact mul_nonneg (div_nonneg zero_le_two hz.le)
      (div_nonneg (senDelta1_nonneg_of_ae' μ hpos_ae hz.le) (by rw [senDelta2_def]; exact hFz.le))
  have hS_le : S ≤ 2 := by
    dsimp [S]; rw [senIndexRatio_def]
    have hD2_pos : 0 < senDelta2 μ z := by rw [senDelta2_def]; exact hFz
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos hz hD2_pos)]
    have := senDelta1_le_z_mul_senDelta2_of_ae' μ hpos_ae hz.le
    nlinarith
  let W (n : ℕ) (x : Fin n → ℝ) (i : Fin n) : ℝ := senEmpiricalELScoreFn z S x i
  have hW_meas (n : ℕ) (i : Fin n) :
      AEMeasurable (fun x : Fin n → ℝ ↦ W n x i)
        (Measure.pi fun _ : Fin n ↦ μ) := by
    have hn_pos : 0 < n := Fin.pos i
    have : NeZero n := ⟨hn_pos.ne'⟩
    dsimp only [W]
    unfold senEmpiricalELScoreFn
    have hecdf_meas (t : ℝ) :
        Measurable (fun x : Fin n → ℝ ↦ empiricalCdfOfFintype x t) := by
      simp_rw [empiricalCdfOfFintype_apply]
      exact (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.indicator
          (measurableSet_le (measurable_pi_apply j) measurable_const)).const_mul _
    have hecdf_xi :
        Measurable (fun x : Fin n → ℝ ↦ empiricalCdfOfFintype x (x i)) := by
      simp_rw [empiricalCdfOfFintype_apply]
      exact (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.indicator
          (measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i))).const_mul _
    have h1 : Measurable (fun x : Fin n → ℝ ↦ z - x i) :=
      measurable_const.sub (measurable_pi_apply i)
    have h2 : Measurable (fun x : Fin n → ℝ ↦
        empiricalCdfOfFintype x z - empiricalCdfOfFintype x (x i)) :=
      (hecdf_meas z).sub hecdf_xi
    have h3 : Measurable (fun x : Fin n → ℝ ↦
        2 * (z - x i) * (empiricalCdfOfFintype x z - empiricalCdfOfFintype x (x i)) - z * S) :=
      ((h1.const_mul 2).mul h2).sub measurable_const
    exact (Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
      h3 measurable_const).aemeasurable
  let τ₁ := √(senELNumVar μ z)
  let τ₂ := √(senELDenomMoment μ z)
  have hτ₁_pos : 0 < τ₁ := Real.sqrt_pos.mpr hs3_pos
  have hτ₂_pos : 0 < τ₂ := Real.sqrt_pos.mpr hs4_pos
  have hτ₁_sq : τ₁ ^ 2 = senELNumVar μ z := Real.sq_sqrt hs3_pos.le
  have hτ₂_sq : τ₂ ^ 2 = senELDenomMoment μ z := Real.sq_sqrt hs4_pos.le
  have hratio_eq : (fun t : ℝ ↦ (τ₁ ^ 2 / τ₂ ^ 2) * t) =
      (fun t : ℝ ↦ (senELNumVar μ z / senELDenomMoment μ z) * t) := by
    rw [hτ₁_sq, hτ₂_sq]
  rw [← hratio_eq]
  have hmain : TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → ℝ) ↦ elLogRatio (W n x))
      atTop (fun t : ℝ ↦ (τ₁ ^ 2 / τ₂ ^ 2) * t)
      (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (TauCeti.Probability.chiSquaredMeasure 1) := by
    refine tendstoInDistribution_elLogRatio_scaled_chiSquared (W := W) hW_meas hτ₁_pos hτ₂_pos
      ?_ ?_ ?_
    · -- Numerator CLT: `√n * (n⁻¹ ∑_i K̂(X_i, S)) → N(0, σ_3^2)`
      let hNum (y : Fin 2 → ℝ) : ℝ :=
        2 * (senKernel1 z y - senDelta1 μ z) - z * S * (senKernel2 z y - senDelta2 μ z)
      have hhNum_meas : Measurable hNum :=
        (((measurable_senKernel1 z).sub measurable_const).const_mul 2).sub
          (((measurable_senKernel2 z).sub measurable_const).const_mul (z * S))
      have hhNum_sym : IsSymmetricKernel hNum := by
        intro σ y; dsimp [hNum]
        rw [isSymmetricKernel_senKernel1 z σ y, isSymmetricKernel_senKernel2 z σ y]
      have hhNum_mem2 : MemLp hNum 2 (Measure.pi fun _ : Fin 2 ↦ μ) := by
        refine memLp_of_bounded (a := -(4 * z + 2 * z * S)) (b := 4 * z + 2 * z * S) ?_
          hhNum_meas.aestronglyMeasurable 2
        have hD1_abs : |senDelta1 μ z| ≤ z := abs_senDelta1_le' μ hpos_ae hz.le
        have hD2_abs : |senDelta2 μ z| ≤ 1 := abs_senDelta2_le' μ z
        filter_upwards [ae_nonneg_pi2' hpos_ae] with y hy
        have hk1 := abs_senKernel1_le hz.le hy.1 hy.2
        have hk2 := abs_senKernel2_le z y
        dsimp [hNum]
        have hd1 : |senKernel1 z y - senDelta1 μ z| ≤ 2 * z :=
          (abs_sub _ _).trans (by linarith)
        have hd2 : |senKernel2 z y - senDelta2 μ z| ≤ 2 :=
          (abs_sub _ _).trans (by linarith)
        have htot := abs_sub (2 * (senKernel1 z y - senDelta1 μ z))
          (z * S * (senKernel2 z y - senDelta2 μ z))
        have hzs_nn : 0 ≤ z * S := mul_nonneg hz.le hS_nn
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg hzs_nn] at htot
        exact Set.mem_Icc.mpr (abs_le.mp (by nlinarith))
      have hhNum_mean : uStatMean μ hNum = 0 := by
        rw [uStatMean_def]
        have hint1 := (memLp_senKernel1' μ hpos_ae hz.le).integrable one_le_two
        have hint2 := (memLp_senKernel2' μ z).integrable one_le_two
        have hi1 : Integrable (fun y : Fin 2 → ℝ ↦ 2 * (senKernel1 z y - senDelta1 μ z))
            (Measure.pi fun _ : Fin 2 ↦ μ) :=
          (hint1.sub (integrable_const (senDelta1 μ z))).const_mul 2
        have hi2 : Integrable (fun y : Fin 2 → ℝ ↦ z * S * (senKernel2 z y - senDelta2 μ z))
            (Measure.pi fun _ : Fin 2 ↦ μ) :=
          (hint2.sub (integrable_const (senDelta2 μ z))).const_mul (z * S)
        change ∫ y : Fin 2 → ℝ,
            (2 * (senKernel1 z y - senDelta1 μ z) - z * S * (senKernel2 z y - senDelta2 μ z))
            ∂(Measure.pi fun _ : Fin 2 ↦ μ) = 0
        rw [integral_sub hi1 hi2, integral_const_mul, integral_const_mul,
          integral_sub hint1 (integrable_const (senDelta1 μ z)),
          integral_sub hint2 (integrable_const (senDelta2 μ z)),
          integral_const, integral_const, probReal_univ, one_smul,
          integral_senKernel1_eq_senDelta1' μ hpos_ae hz.le,
          integral_senKernel2_eq_senDelta2' μ hpos_ae hz.le]
        ring
      have hproj_num : uStatProj1 μ hNum =
          fun x : ℝ ↦ (1 / 2) * ((if x ≤ z then 4 * senProj1 μ z x - z * S else 0) -
            2 * senDelta1 μ z) := by
        funext x
        rw [uStatProj1_eq_integral_finCons, hhNum_mean, sub_zero, integral_finCons_fin2']
        dsimp [hNum]
        have hint1 := integrable_senKernel1_sub_delta1' μ hpos_ae hz x
        have hint2 := integrable_senKernel2_sub_delta2' μ z x
        rw [integral_sub (hint1.const_mul 2) (hint2.const_mul (z * S)), integral_const_mul,
          integral_const_mul, integral_senKernel1_sub_delta1' μ hpos hpos_ae hz x,
          integral_senKernel2_sub_delta2' μ hpos_ae hz x]
        have hS_cancel : z * S * Fz = 2 * senDelta1 μ z := by
          dsimp [S, Fz]; rw [senIndexRatio_def, senDelta2_def]; field_simp [hz.ne', hFz_pos.ne']
        rw [senCenteredProj1_def, senCenteredProj2_def, senProj1_def, senProj2_def, senDelta2_def]
        split_ifs <;> linarith
      have hclt_u := tendstoInDistribution_orderedUStatistic (r := 1) μ hhNum_sym hhNum_mem2
      simp_rw [← empiricalUStat_eq_orderedUStatistic hhNum_sym, hhNum_mean, sub_zero] at hclt_u
      simp only [Nat.cast_one] at hclt_u
      have hv_eq : NNReal.mk (((1 + 1 : ℝ) ^ 2) * Var[uStatProj1 μ hNum; μ])
          (mul_nonneg (sq_nonneg _) (variance_nonneg _ _)) = ⟨τ₁ ^ 2, sq_nonneg τ₁⟩ := by
        apply Subtype.ext
        change ((1 + 1 : ℝ) ^ 2) * Var[uStatProj1 μ hNum; μ] = τ₁ ^ 2
        rw [hproj_num, variance_const_mul, variance_sub_const, hτ₁_sq, senELNumVar]
        · dsimp only [S]; ring
        · have heq : (fun x : ℝ ↦ if x ≤ z then 4 * senProj1 μ z x - z * S else 0) =
              fun x : ℝ ↦ 2 * uStatProj1 μ hNum x + 2 * senDelta1 μ z := by
            funext x; rw [congrFun hproj_num x]; ring
          rw [heq]
          exact ((memLp_two_uStatProj1 μ hhNum_mem2).aestronglyMeasurable.const_mul 2).add
            aestronglyMeasurable_const
      have : IsProbabilityMeasure (gaussianReal (0 : ℝ) ⟨τ₁ ^ 2, sq_nonneg τ₁⟩) :=
        ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩
      have hpm_eq :
          (⟨(gaussianReal 0 (NNReal.mk (((1 + 1 : ℝ) ^ 2) * Var[uStatProj1 μ hNum; μ])
            (mul_nonneg (sq_nonneg _) (variance_nonneg _ _)))).map (id : ℝ → ℝ),
            by infer_instance⟩ : ProbabilityMeasure ℝ) =
          ⟨(gaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩).map (id : ℝ → ℝ),
            by infer_instance⟩ := by
        apply Subtype.ext
        exact congrArg (fun v : ℝ≥0 ↦ (gaussianReal 0 v).map (id : ℝ → ℝ)) hv_eq
      have hclt_u1 : TendstoInDistribution
          (fun (n : ℕ) (x : Fin n → ℝ) ↦ √(n : ℝ) * empiricalUStat 2 hNum x)
          atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
          (gaussianReal (0 : ℝ) ⟨τ₁ ^ 2, sq_nonneg τ₁⟩) := by
        refine ⟨hclt_u.forall_aemeasurable, by fun_prop, ?_⟩
        exact hpm_eq ▸ hclt_u.tendsto
      refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt_u1
        (fun n ↦ ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
          hW_meas n i).const_mul _).const_mul _)
        fun ε hε ↦ ?_
      rw [Metric.tendsto_nhds]
      intro η hη
      have hsqrt_t : Tendsto (fun n : ℕ ↦ ε * √(n : ℝ)) atTop atTop :=
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hε
      filter_upwards [eventually_ge_atTop 2, hsqrt_t.eventually_gt_atTop (4 * z)] with n hn h4z
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      have : NeZero n := ⟨by omega⟩
      dsimp only [W]
      let πn := Measure.pi fun _ : Fin n ↦ μ
      have hae_pos : ∀ᵐ x ∂πn, ∀ i : Fin n, 0 ≤ x i := by
        rw [ae_all_iff]; intro i
        exact (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.ae hpos_ae
      have hemp_null : πn.real
          {x : Fin n → ℝ | ε ≤ dist
            (√(n : ℝ) * (((n : ℝ)⁻¹) * ∑ i : Fin n, senEmpiricalELScoreFn z S x i))
            (√(n : ℝ) * empiricalUStat 2 hNum x)} = 0 := by
        have hae_lt : ∀ᵐ x ∂πn, dist
            (√(n : ℝ) * (((n : ℝ)⁻¹) * ∑ i : Fin n, senEmpiricalELScoreFn z S x i))
            (√(n : ℝ) * empiricalUStat 2 hNum x) < ε := by
          filter_upwards [hae_pos] with x hxpos
          have havg := avg_senEmpiricalELScoreFn_eq_of_injective hn z S x
          have hU_num : empiricalUStat 2 hNum x =
              2 * (senUStat1 z x - senDelta1 μ z) - z * S * (senUStat2 z x - senDelta2 μ z) := by
            have hch_ne : ((n.choose 2 : ℕ) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
            rw [senUStat1_def, senUStat2_def, empiricalUStat_def, empiricalUStat_def,
              empiricalUStat_def]
            dsimp only [hNum]
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, card_orderEmbedding_fin, nsmul_eq_mul]
            field_simp [hch_ne]
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
          have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
          have hS_cancel : z * S * senDelta2 μ z = 2 * senDelta1 μ z := by
            dsimp [S]; rw [senIndexRatio_def, senDelta2_def]; field_simp [hz.ne', hFz_pos.ne']
          have hdiff : √(n : ℝ) * (((n : ℝ)⁻¹) * ∑ i : Fin n, senEmpiricalELScoreFn z S x i) -
              √(n : ℝ) * empiricalUStat 2 hNum x =
              (-2 * senUStat1 z x) / √(n : ℝ) := by
            rw [havg, hU_num]
            have hm1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
              simpa using Nat.cast_sub (by omega : 1 ≤ n)
            rw [hm1_cast]
            have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
            field_simp [hn_pos.ne', hsqn_pos.ne']
            linear_combination -2 * senUStat1 z x * hsq -
              √(n : ℝ) ^ 2 * (n : ℝ) * hS_cancel
          rw [Real.dist_eq, hdiff, abs_div, abs_of_pos hsqn_pos, div_lt_iff₀ hsqn_pos]
          have hU1_nn : 0 ≤ senUStat1 z x := by
            rw [senUStat1_def, empiricalUStat_def]
            refine mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ ↦ ?_)
            simp only [senKernel1_def, Function.comp_apply]
            split_ifs <;> linarith [hxpos (e 0), hxpos (e 1)]
          have hU1_le : senUStat1 z x ≤ z := by
            rw [senUStat1_def, empiricalUStat_def]
            have hch_ne : ((n.choose 2 : ℕ) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
            calc (((n.choose 2 : ℕ) : ℝ)⁻¹) * ∑ e : Fin 2 ↪o Fin n, senKernel1 z (x ∘ e)
                  ≤ (((n.choose 2 : ℕ) : ℝ)⁻¹) * ∑ _ : Fin 2 ↪o Fin n, z :=
                    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦
                      (le_abs_self _).trans (abs_senKernel1_le hz.le (hxpos (e 0)) (hxpos (e 1))))
                      (by positivity)
                _ = z := by
                    simp [Finset.sum_const, Finset.card_univ, card_orderEmbedding_fin, nsmul_eq_mul,
                      inv_mul_cancel_left₀ hch_ne]
          have hnum_le : |-2 * senUStat1 z x| ≤ 4 * z := by
            rw [abs_le]; constructor <;> linarith
          linarith
        rw [Measure.real, ENNReal.toReal_eq_zero_iff]
        left
        rw [ae_iff] at hae_lt
        exact measure_mono_null (fun _ hx ↦ not_lt.mpr hx) hae_lt
      rw [hemp_null]; exact hη
    · -- Denominator convergence in probability
      intro ε hε
      rw [hτ₂_sq, senELDenomMoment_def]
      have hs := tendsto_prob_senEmpScore_sq_sub_ge μ hpos hz hS_nn hε
      rw [Metric.tendsto_nhds] at hs ⊢
      intro η hη
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hs η hη)
      refine eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact hN m (by omega)
    · -- Maximum score vanishing
      intro ε hε
      have hs := tendsto_prob_max_senEmpScore_ge μ hpos hz hS_nn hε
      rw [Metric.tendsto_nhds] at hs ⊢
      intro η hη
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hs η hη)
      refine eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact hN m (by omega)
  exact ⟨fun n ↦ hmain.forall_aemeasurable (n + 1), by fun_prop,
    hmain.tendsto.comp (tendsto_add_atTop_nat 1)⟩

end SenProfileEL

/-! ### 2. Jackknife Empirical Likelihood for the Sen Index (Theorem 5) -/

section SenJEL

/-- Clamped symmetric degree-$2$ JEL kernel for the Sen index $S$:
$$h_{\mathrm{Sen}}(z, S; x, y) = \psi_1(\max(0, x), \max(0, y)) -
  \frac{z S}{2}\psi_2(\max(0, x), \max(0, y)),$$
which agrees $\mu^{\otimes 2}$-a.e. with $\psi_1(x, y) - \frac{z S}{2}\psi_2(x, y)$ on
$[0, \infty)^2$ and is globally bounded. -/
noncomputable def senJELKernel (z S : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  senKernel1 z ![max 0 (y 0), max 0 (y 1)] -
    (z * S / 2) * senKernel2 z ![max 0 (y 0), max 0 (y 1)]

lemma senJELKernel_def (z S : ℝ) (y : Fin 2 → ℝ) :
    senJELKernel z S y =
      senKernel1 z ![max 0 (y 0), max 0 (y 1)] -
        (z * S / 2) * senKernel2 z ![max 0 (y 0), max 0 (y 1)] := rfl

/-- Delete-one jackknife pseudo-values $\widehat{V}_k = \widehat{U}_k - \frac{z S}{2}\widehat{W}_k$
for the Sen index estimating equation (Eq. (17)). -/
noncomputable def senJELPseudoValues {n : ℕ} (z S : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  uStat2PseudoValues (senJELKernel z S) x

lemma senJELPseudoValues_def {n : ℕ} (z S : ℝ) (x : Fin n → ℝ) :
    senJELPseudoValues z S x = uStat2PseudoValues (senJELKernel z S) x := rfl

/-- **Theorem 5 (Jackknife empirical likelihood Wilks theorem for the Sen index,
`\label{thm:senjel}`)**:
for any probability measure $\mu$ on $\mathbb{R}$ supported on $[0, \infty)$ with $z > 0$,
$F(z) > 0$, and non-degenerate first-order projection
$\mathrm{Var}(\mathbb{E}[h_{\mathrm{Sen}}(z, S; X_1, X_2) \mid X_1]) > 0$,
$$-2\log R_{\mathrm{JEL}}(S) \xrightarrow{d} \chi^2_1.$$ -/
theorem tendstoInDistribution_senJEL_chiSquared
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ a ∂μ, 0 ≤ a) {z : ℝ} (hz : 0 < z) (hFz : 0 < cdf μ z)
    (hvar_pos : 0 < Var[uStatProj1 μ (senJELKernel z (senIndexRatio μ z)); μ]) :
    have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → ℝ) ↦ elLogRatio (senJELPseudoValues z (senIndexRatio μ z) x))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (TauCeti.Probability.chiSquaredMeasure 1) := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let S := senIndexRatio μ z
  have hS_nn : 0 ≤ S := by
    dsimp [S]; rw [senIndexRatio_def]
    exact mul_nonneg (div_nonneg zero_le_two hz.le)
      (div_nonneg (senDelta1_nonneg_of_ae' μ hpos hz.le) (by rw [senDelta2_def]; exact hFz.le))
  have hS_le : S ≤ 2 := by
    dsimp [S]; rw [senIndexRatio_def]
    have hD2_pos : 0 < senDelta2 μ z := by rw [senDelta2_def]; exact hFz
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos hz hD2_pos)]
    have := senDelta1_le_z_mul_senDelta2_of_ae' μ hpos hz.le
    nlinarith
  have hh_meas : Measurable (senJELKernel z S) := by
    unfold senJELKernel
    have hclamp : Measurable (fun y : Fin 2 → ℝ ↦ ![max 0 (y 0), max 0 (y 1)]) :=
      measurable_pi_iff.mpr fun i ↦ by
        fin_cases i
        · exact measurable_const.max (measurable_pi_apply 0)
        · exact measurable_const.max (measurable_pi_apply 1)
    exact ((measurable_senKernel1 z).comp hclamp).sub
      (((measurable_senKernel2 z).comp hclamp).const_mul _)
  have hh_sym : IsSymmetricKernel (senJELKernel z S) := by
    intro σ y
    have hperm_vec : ![max 0 (y (σ 0)), max 0 (y (σ 1))] =
        ![max 0 (y 0), max 0 (y 1)] ∘ σ := by
      funext i
      fin_cases i
      · obtain ⟨j, hj⟩ : ∃ j, σ 0 = j := ⟨σ 0, rfl⟩
        fin_cases j <;> simp [hj]
      · obtain ⟨j, hj⟩ : ∃ j, σ 1 = j := ⟨σ 1, rfl⟩
        fin_cases j <;> simp [hj]
    dsimp [senJELKernel]
    rw [hperm_vec, isSymmetricKernel_senKernel1 z σ, isSymmetricKernel_senKernel2 z σ]
  let M := 2 * z + 1
  have hM_pos : 0 < M := by positivity
  have hM : ∀ y : Fin 2 → ℝ, |senJELKernel z S y| ≤ M := by
    intro y
    unfold senJELKernel
    have hk1 := abs_senKernel1_le (y := ![max 0 (y 0), max 0 (y 1)])
      hz.le (le_max_left 0 (y 0)) (le_max_left 0 (y 1))
    have hk2 := abs_senKernel2_le z ![max 0 (y 0), max 0 (y 1)]
    have htot := abs_sub (senKernel1 z ![max 0 (y 0), max 0 (y 1)])
      ((z * S / 2) * senKernel2 z ![max 0 (y 0), max 0 (y 1)])
    have hzs_nn : 0 ≤ z * S / 2 := div_nonneg (mul_nonneg hz.le hS_nn) zero_le_two
    rw [abs_mul, abs_of_nonneg hzs_nn] at htot
    have hzs_le : z * S / 2 ≤ z := by nlinarith
    dsimp [M]; nlinarith
  have hmean : uStatMean μ (senJELKernel z S) = 0 := by
    rw [uStatMean_def]
    have hae_eq : senJELKernel z S =ᵐ[Measure.pi fun _ : Fin 2 ↦ μ]
        fun y : Fin 2 → ℝ ↦ senKernel1 z y - (z * S / 2) * senKernel2 z y := by
      filter_upwards [ae_nonneg_pi2' hpos] with y hy
      have hy_vec : ![max 0 (y 0), max 0 (y 1)] = y := by
        funext i; fin_cases i <;> simp [max_eq_right hy.1, max_eq_right hy.2]
      simp [senJELKernel, hy_vec]
    rw [integral_congr_ae hae_eq,
      integral_sub ((memLp_senKernel1' μ hpos hz.le).integrable one_le_two)
        (((memLp_senKernel2' μ z).integrable one_le_two).const_mul _),
      integral_const_mul, integral_senKernel1_eq_senDelta1' μ hpos hz.le,
      integral_senKernel2_eq_senDelta2' μ hpos hz.le]
    dsimp [S]
    rw [senIndexRatio_def, senDelta2_def]
    field_simp [hz.ne', hFz.ne']
    ring
  exact tendstoInDistribution_jelLogRatio_uStat2_chiSquared
    μ hh_meas hh_sym hM_pos hM hmean hvar_pos

end SenJEL

end Papers.arxiv_2603_17327
