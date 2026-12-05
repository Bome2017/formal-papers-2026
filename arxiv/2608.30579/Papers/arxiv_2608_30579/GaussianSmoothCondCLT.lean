module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang,
"A Finite-Entropy Criterion for the Entropic Conditional Central Limit Theorem",
arXiv:2608.30579 (v1), https://arxiv.org/abs/2608.30579.
Original paper copyright (c) 2026 Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the original
authors or copyright holders is implied. See Papers/arxiv-2608.30579/README.md.
-/

public import Papers.arxiv_2608_30579.NormSumKernels

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Normed.Ring.ProdSubProd

/-!
# Smoothed Conditional Entropy Central Limit Theorem

Proof of the Gaussian-smoothed conditional relative-entropy and conditional differential-entropy
central limit theorems (Eq. (4.20) of `arXiv:2608.30579v1`) via an $L^1$ weak law of large
numbers, `LindebergFeller` characteristic-function bounds, and compactness of
`closedSmoothedTailClass`.

## Main declarations

- `Papers.«arxiv-2608.30579».νPi` (`νPi_def`): product probability measure on `Fin n → 𝓨`.
- `Papers.«arxiv-2608.30579».smoothedPiNormSumKernel`: Gaussian smoothing by $\mathcal{N}(0, t)$
  of the normalized-sum Markov kernel `piNormSumKernel`.
- `Papers.«arxiv-2608.30579».tendsto_condGaussianKLDiv_smoothedPiNormSumKernel_zero`: vanishing
  conditional Gaussian relative entropy along the smoothed normalized sums.
- `Papers.«arxiv-2608.30579».tendsto_condDiffEntropy_smoothedPiNormSumKernel`: smoothed
  conditional differential-entropy CLT (Eq. (4.20)).

## Source correspondence

- `finite_entropy_cclt_arxiv.tex` (`arXiv:2608.30579v1`):
  - Section 4 (`\label{sec:proof}`), Eq. (`\label{4.20}`).

## Formalization notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_30579

/-! ### Product measures and Gaussian-smoothed normalized-sum kernels -/

section PiNormSumKernel

/-- Product measure `Measure.pi fun _ : Fin n ↦ ν` on `Fin n → 𝓨`. -/
@[expose] noncomputable def νPi {𝓨 : Type*} [MeasurableSpace 𝓨] (ν : Measure 𝓨) (n : ℕ) :
    Measure (Fin n → 𝓨) :=
  Measure.pi fun _ : Fin n ↦ ν

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».νPi`. -/
lemma νPi_def {𝓨 : Type*} [MeasurableSpace 𝓨] (ν : Measure 𝓨) (n : ℕ) :
    νPi ν n = Measure.pi fun _ : Fin n ↦ ν := rfl

/-- `νPi ν n` is a probability measure whenever `ν` is a probability measure. -/
instance isProbabilityMeasure_νPi {𝓨 : Type*} [MeasurableSpace 𝓨] (ν : Measure 𝓨)
    [IsProbabilityMeasure ν] (n : ℕ) : IsProbabilityMeasure (νPi ν n) := by
  rw [νPi_def]; infer_instance

/-- Gaussian-smoothed normalized-sum kernel sending `y : Fin n → 𝓨` to
`piNormSumKernel κ n y ∗ gaussianReal 0 t.toNNReal`. -/
@[expose] noncomputable def smoothedPiNormSumKernel {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) (n : ℕ) (t : ℝ) : Kernel (Fin n → 𝓨) ℝ :=
  (Kernel.prod (piNormSumKernel κ n)
    (Kernel.const (Fin n → 𝓨) (gaussianReal 0 t.toNNReal))).map (fun p : ℝ × ℝ ↦ p.1 + p.2)

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».smoothedPiNormSumKernel`. -/
lemma smoothedPiNormSumKernel_def {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ) (n : ℕ)
    (t : ℝ) :
    smoothedPiNormSumKernel κ n t =
      (Kernel.prod (piNormSumKernel κ n)
        (Kernel.const (Fin n → 𝓨) (gaussianReal 0 t.toNNReal))).map
        (fun p : ℝ × ℝ ↦ p.1 + p.2) := rfl

/-- `smoothedPiNormSumKernel κ n t` is a Markov kernel whenever `κ` is a Markov kernel. -/
instance isMarkovKernel_smoothedPiNormSumKernel {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] (n : ℕ) (t : ℝ) :
    IsMarkovKernel (smoothedPiNormSumKernel κ n t) := by
  refine ⟨fun y ↦ ?_⟩
  rw [smoothedPiNormSumKernel_def, Kernel.map_apply _ measurable_add, Kernel.prod_apply]
  infer_instance

/-- Pointwise law `smoothedPiNormSumKernel κ n t y = (piNormSumKernel κ n y) ∗ 𝒩(0, t)`. -/
theorem smoothedPiNormSumKernel_apply {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    [IsMarkovKernel κ] (n : ℕ) (t : ℝ) (y : Fin n → 𝓨) :
    smoothedPiNormSumKernel κ n t y = (piNormSumKernel κ n y) ∗ gaussianReal 0 t.toNNReal := by
  rw [smoothedPiNormSumKernel_def, Kernel.map_apply _ measurable_add, Kernel.prod_apply,
    Kernel.const_apply]
  rfl

end PiNormSumKernel

/-! ### Weak law of large numbers in $L^1$ -/

section WeakLawL1

private lemma integrable_eval_pi {α : Type*} [MeasurableSpace α] {n : ℕ}
    (μ : Fin n → Measure α) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin n)
    {g : α → ℝ} (hg : Integrable g (μ i)) :
    Integrable (fun y ↦ g (y i)) (Measure.pi μ) :=
  (measurePreserving_eval μ i).integrable_comp_of_integrable hg

private lemma integral_eval_pi {α : Type*} [MeasurableSpace α] {n : ℕ}
    (μ : Fin n → Measure α) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin n)
    {g : α → ℝ} (hg : AEStronglyMeasurable g (μ i)) :
    ∫ y, g (y i) ∂(Measure.pi μ) = ∫ z, g z ∂(μ i) := by
  have hmp := measurePreserving_eval μ i
  rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable (hmp.map_eq.symm ▸ hg)]

private lemma abs_le_add_sq_div {δ : ℝ} (hδ : 0 < δ) (u : ℝ) : |u| ≤ δ + u ^ 2 / (4 * δ) := by
  have hsq : 0 ≤ (|u| - 2 * δ) ^ 2 := sq_nonneg _
  rw [sub_sq, sq_abs] at hsq
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith

private lemma tendsto_setIntegral_gt_zero {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {h : α → ℝ} (hm : Measurable h) (hnn : ∀ z, 0 ≤ h z)
    (hint : Integrable h ν) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun n : ℕ ↦ ∫ z in {z : α | r n < h z}, h z ∂ν) atTop (𝓝 0) := by
  let F : ℕ → α → ℝ := fun n z ↦ ({w : α | r n < h w}).indicator h z
  have hS_m (n : ℕ) : MeasurableSet {w : α | r n < h w} := measurableSet_lt measurable_const hm
  have hlim := tendsto_integral_of_dominated_convergence (μ := ν) (F := F) h
    (fun n ↦ (hm.indicator (hS_m n)).aestronglyMeasurable) hint
    (fun n ↦ ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun w _ ↦ hnn w) _)]
      by_cases hz : r n < h z <;> simp [hz, hnn z])
    (ae_of_all _ fun z ↦ by
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
      filter_upwards [hr.eventually_ge_atTop (h z)] with n hn
      exact (Set.indicator_of_notMem (not_lt.mpr hn) _).symm)
  simpa only [F, integral_indicator (hS_m _), integral_zero] using hlim

private lemma tendsto_integral_abs_pi_avg_sub_mean_zero {𝓨 : Type*} [MeasurableSpace 𝓨]
    {ν : Measure 𝓨} [IsProbabilityMeasure ν] {f : 𝓨 → ℝ} (hint : Integrable f ν) :
    Tendsto (fun n : ℕ ↦
      ∫ y : Fin (n + 1) → 𝓨,
        |((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), f (y i) - ∫ z, f z ∂ν| ∂(νPi ν (n + 1)))
      atTop (𝓝 0) := by
  let g : 𝓨 → ℝ := fun z ↦ f z - ∫ w, f w ∂ν
  have hg_int : Integrable g ν := hint.sub (integrable_const _)
  have hg_mean : ∫ z, g z ∂ν = 0 := by
    rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  let gm : 𝓨 → ℝ := hg_int.aestronglyMeasurable.mk g
  have hgm_m : Measurable gm := hg_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgm_ae : g =ᵐ[ν] gm := hg_int.aestronglyMeasurable.ae_eq_mk
  have hgm_int : Integrable gm ν := hg_int.congr hgm_ae
  have hgm_mean : ∫ z, gm z ∂ν = 0 := (integral_congr_ae hgm_ae).symm.trans hg_mean
  have hae_avg (n : ℕ) :
      (fun y : Fin (n + 1) → 𝓨 ↦
        |((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), f (y i) - ∫ z, f z ∂ν|) =ᵐ[νPi ν (n + 1)]
      fun y ↦ |((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), gm (y i)| := by
    have hcoord : ∀ i : Fin (n + 1),
        (fun y : Fin (n + 1) → 𝓨 ↦ g (y i)) =ᵐ[νPi ν (n + 1)] fun y ↦ gm (y i) :=
      fun i ↦ (measurePreserving_eval (fun _ : Fin (n + 1) ↦ ν) i).quasiMeasurePreserving.ae
        hgm_ae
    filter_upwards [ae_all_iff.mpr hcoord] with y hy
    have hsum_eq : ∑ i : Fin (n + 1), (f (y i) - ∫ z, f z ∂ν) =
        (∑ i : Fin (n + 1), f (y i)) - (n + 1 : ℝ) * ∫ z, f z ∂ν := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [show ((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), f (y i) - ∫ z, f z ∂ν =
        ((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), g (y i) by
      dsimp only [g]; rw [hsum_eq, mul_sub, inv_mul_cancel_left₀ (by positivity)]]
    congr 2; exact Finset.sum_congr rfl fun i _ ↦ hy i
  have htail_lim := tendsto_setIntegral_gt_zero ν (continuous_abs.measurable.comp hgm_m)
    (fun _ ↦ abs_nonneg _) hgm_int.abs tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htail_lim (ε / 4) (by positivity)
  have htail_K : ∫ z in {z : 𝓨 | (K : ℝ) < |gm z|}, |gm z| ∂ν < ε / 4 :=
    (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hK K le_rfl)
  let M : ℝ := (K : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  let S : Set 𝓨 := {z : 𝓨 | |gm z| ≤ M}
  have hS_m : MeasurableSet S :=
    measurableSet_le (continuous_abs.measurable.comp hgm_m) measurable_const
  let trunc : 𝓨 → ℝ := S.indicator gm
  have htrunc_bd (z : 𝓨) : |trunc z| ≤ M := by
    dsimp only [trunc]; by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]; exact hz
    · rw [Set.indicator_of_notMem hz, abs_zero]; exact hM_pos.le
  have htrunc_int : Integrable trunc ν := hgm_int.indicator hS_m
  let g₁ : 𝓨 → ℝ := fun z ↦ trunc z - ∫ w, trunc w ∂ν
  let g₂ : 𝓨 → ℝ := fun z ↦ gm z - g₁ z
  have hg₁_m : Measurable g₁ := (hgm_m.indicator hS_m).sub measurable_const
  have hg₁_bd (z : 𝓨) : |g₁ z| ≤ 2 * M := by
    have hm_le : |∫ w, trunc w ∂ν| ≤ M :=
      abs_integral_le_integral_abs.trans ((integral_mono htrunc_int.abs (integrable_const M)
        htrunc_bd).trans_eq (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]))
    exact (abs_sub _ _).trans (by linarith [htrunc_bd z])
  have hg₁_memLp : MemLp g₁ 2 ν := MemLp.of_bound hg₁_m.aestronglyMeasurable (2 * M)
    (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hg₁_bd z)
  have hg₁_mean : ∫ z, g₁ z ∂ν = 0 := by
    rw [integral_sub htrunc_int (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  have hg₁_var_le : Var[g₁; ν] ≤ (2 * M) ^ 2 := by
    rw [variance_eq_integral hg₁_m.aemeasurable]; simp only [hg₁_mean, sub_zero]
    exact (integral_mono hg₁_memLp.integrable_sq (integrable_const ((2 * M) ^ 2)) fun z ↦ by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg₁_bd z) 2).trans_eq
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
  have hg₂_int : Integrable g₂ ν := hgm_int.sub (hg₁_memLp.integrable one_le_two)
  have hg₂_bd : ∫ z, |g₂ z| ∂ν < ε / 2 := by
    have hsplit_mean : ∫ w, trunc w ∂ν = - ∫ w, Sᶜ.indicator gm w ∂ν := by
      have hsum : trunc + Sᶜ.indicator gm = gm := by
        ext z; by_cases hz : z ∈ S <;> simp [trunc, hz]
      have hint_sum := integral_add htrunc_int (hgm_int.indicator hS_m.compl)
      rw [← Pi.add_def, hsum, hgm_mean] at hint_sum; linarith
    have hg₂_le_pt (z : 𝓨) : |g₂ z| ≤ |Sᶜ.indicator gm z| + ∫ w in Sᶜ, |gm w| ∂ν := by
      have hg₂_eq : g₂ z = Sᶜ.indicator gm z + ∫ w, trunc w ∂ν := by
        by_cases hz : z ∈ S <;> simp [g₂, g₁, trunc, hz]
      rw [hg₂_eq, hsplit_mean]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_neg, ← integral_indicator hS_m.compl]
      refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae (ae_of_all _ fun w ↦ ?_))
      by_cases hw : w ∈ Sᶜ <;> simp [hw]
    have hcomp_le : ∫ z in Sᶜ, |gm z| ∂ν ≤ ∫ z in {z : 𝓨 | (K : ℝ) < |gm z|}, |gm z| ∂ν :=
      setIntegral_mono_set hgm_int.abs.integrableOn (ae_of_all _ fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun z hz ↦ by
          change ¬(|gm z| ≤ M) at hz; change (K : ℝ) < |gm z|; linarith [not_le.mp hz])
    have h1 : ∫ z, |g₂ z| ∂ν ≤ (∫ z, |Sᶜ.indicator gm z| ∂ν) + ∫ w in Sᶜ, |gm w| ∂ν :=
      (integral_mono hg₂_int.abs ((hgm_int.indicator hS_m.compl).abs.add
        (integrable_const _)) hg₂_le_pt).trans_eq
        (by rw [integral_add' (hgm_int.indicator hS_m.compl).abs (integrable_const _),
          integral_const, probReal_univ, smul_eq_mul, one_mul])
    have h2 : ∫ z, |Sᶜ.indicator gm z| ∂ν = ∫ z in Sᶜ, |gm z| ∂ν := by
      rw [← integral_indicator hS_m.compl]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by by_cases hz : z ∈ Sᶜ <;> simp [hz])
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * M) ^ 2 / (ε * (ε / 4)))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _),
    integral_congr_ae (hae_avg n)]
  let A₁ : (Fin (n + 1) → 𝓨) → ℝ := fun y ↦ ((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), g₁ (y i)
  let A₂ : (Fin (n + 1) → 𝓨) → ℝ := fun y ↦ ((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), g₂ (y i)
  have hA₁_int : Integrable A₁ (νPi ν (n + 1)) :=
    (integrable_finsetSum _ fun i _ ↦
      integrable_eval_pi _ i (hg₁_memLp.integrable one_le_two)).const_mul _
  have hA₂_int : Integrable A₂ (νPi ν (n + 1)) :=
    (integrable_finsetSum _ fun i _ ↦ integrable_eval_pi _ i hg₂_int).const_mul _
  have hA₁_memLp : MemLp A₁ 2 (νPi ν (n + 1)) :=
    (memLp_finsetSum Finset.univ fun i _ ↦ hg₁_memLp.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin (n + 1) ↦ ν) i)).const_mul _
  have hA₁_mean : ∫ y, A₁ y ∂(νPi ν (n + 1)) = 0 := by
    dsimp only [A₁]
    rw [νPi_def, integral_const_mul, integral_finsetSum _ fun i _ ↦
      integrable_eval_pi _ i (hg₁_memLp.integrable one_le_two)]
    simp_rw [fun i : Fin (n + 1) ↦
      integral_eval_pi (fun _ : Fin (n + 1) ↦ ν) i hg₁_memLp.aestronglyMeasurable, hg₁_mean]
    simp
  have hA₁_sq : ∫ y, A₁ y ^ 2 ∂(νPi ν (n + 1)) ≤ (2 * M) ^ 2 / (n + 1 : ℝ) := by
    have hv : Var[A₁; νPi ν (n + 1)] = ∫ y, A₁ y ^ 2 ∂(νPi ν (n + 1)) := by
      rw [variance_eq_integral hA₁_memLp.aemeasurable]; simp [hA₁_mean]
    have hvar_eq : Var[A₁; νPi ν (n + 1)] = Var[g₁; ν] / (n + 1 : ℝ) := by
      dsimp only [A₁]; rw [variance_const_mul, νPi_def]
      have hsum_fn : (fun y : Fin (n + 1) → 𝓨 ↦ ∑ i : Fin (n + 1), g₁ (y i)) =
          ∑ i : Fin (n + 1), fun y ↦ g₁ (y i) := by ext y; simp
      rw [hsum_fn, variance_sum_pi (X := fun _ : Fin (n + 1) ↦ g₁) (fun _ ↦ hg₁_memLp),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]
      field_simp [(by positivity : (0 : ℝ) < (n + 1 : ℝ)).ne']
    exact (hv.symm.trans hvar_eq).symm ▸ div_le_div_of_nonneg_right hg₁_var_le (by positivity)
  have hA₁_abs : ∫ y, |A₁ y| ∂(νPi ν (n + 1)) < ε / 2 := by
    have hle := (integral_mono hA₁_int.abs
      ((integrable_const (ε / 4)).add (hA₁_memLp.integrable_sq.div_const (4 * (ε / 4))))
      (fun y ↦ abs_le_add_sq_div (by positivity) (A₁ y))).trans_eq
      (by rw [integral_add' (integrable_const _) (hA₁_memLp.integrable_sq.div_const _),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div])
    have hn_gt : (2 * M) ^ 2 / (ε * (ε / 4)) < (n + 1 : ℝ) := by
      linarith [show (N : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn]
    have hdiv_lt : (2 * M) ^ 2 / (n + 1 : ℝ) / (4 * (ε / 4)) < ε / 4 := by
      rw [div_lt_iff₀ (by positivity)] at hn_gt
      rw [show 4 * (ε / 4) = ε by ring, div_lt_iff₀ hε, div_lt_iff₀ (by positivity)]; linarith
    have hle2 := div_le_div_of_nonneg_right hA₁_sq (show 0 ≤ 4 * (ε / 4) by positivity)
    linarith
  have hA₂_abs : ∫ y, |A₂ y| ∂(νPi ν (n + 1)) < ε / 2 := by
    have hpt (y : Fin (n + 1) → 𝓨) :
        |A₂ y| ≤ ((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), |g₂ (y i)| := by
      dsimp only [A₂]; rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    have hle := integral_mono hA₂_int.abs ((integrable_finsetSum _ fun i _ ↦
      integrable_eval_pi _ i hg₂_int.abs).const_mul _) hpt
    rw [νPi_def, integral_const_mul, integral_finsetSum _ fun i _ ↦
      integrable_eval_pi _ i hg₂_int.abs] at hle
    simp_rw [fun i : Fin (n + 1) ↦
      integral_eval_pi (fun _ : Fin (n + 1) ↦ ν) i hg₂_int.abs.aestronglyMeasurable,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one] at hle
    rw [inv_mul_cancel_left₀ (by positivity)] at hle
    exact hle.trans_lt hg₂_bd
  have hgm_split (y : Fin (n + 1) → 𝓨) :
      |((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), gm (y i)| ≤ |A₁ y| + |A₂ y| := by
    rw [show ((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), gm (y i) = A₁ y + A₂ y by
      dsimp only [A₁, A₂, g₂]; rw [← mul_add, ← Finset.sum_add_distrib]; congr 2; ext i; ring]
    exact abs_add_le _ _
  have hgm_abs_int : Integrable (fun y ↦
      |((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), gm (y i)|) (νPi ν (n + 1)) :=
    ((integrable_finsetSum _ fun i _ ↦ integrable_eval_pi _ i hgm_int).const_mul _).abs
  have htot := (integral_mono hgm_abs_int (hA₁_int.abs.add hA₂_int.abs) hgm_split).trans_eq
    (integral_add' hA₁_int.abs hA₂_int.abs)
  linarith

private lemma tendsto_integral_abs_piAvg_variance_sub_condVariance {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) {ν : Measure 𝓨} [IsProbabilityMeasure ν]
    (hvar_int : Integrable (fun y ↦ Var[id; κ y]) ν) :
    Tendsto (fun n : ℕ ↦ ∫ y : Fin (n + 1) → 𝓨,
      |((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), Var[id; κ (y i)] - condVariance κ ν|
        ∂(νPi ν (n + 1))) atTop (𝓝 0) := by
  have h := tendsto_integral_abs_pi_avg_sub_mean_zero (f := fun z ↦ Var[id; κ z]) hvar_int
  simpa only [← condVariance_def] using h

end WeakLawL1

/-! ### Characteristic-function convergence in $L^1$ -/

section CharFunConvergence

private lemma charFun_map_sub_const (μ : Measure ℝ) (c u : ℝ) :
    charFun (μ.map (· - c)) u = Complex.exp (-((u : ℂ) * (c : ℂ) * Complex.I)) * charFun μ u := by
  rw [charFun_apply_real, charFun_apply_real,
    integral_map (measurable_sub_const c).aemeasurable (by fun_prop), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [show (u : ℂ) * ((x - c : ℝ) : ℂ) * Complex.I =
      (u : ℂ) * (x : ℂ) * Complex.I + -((u : ℂ) * (c : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add, mul_comm]

private lemma norm_exp_neg_ofReal_le_one {r : ℝ} (hr : 0 ≤ r) :
    ‖Complex.exp (-((r : ℂ)))‖ ≤ 1 := by
  rw [show Complex.exp (-((r : ℂ))) = ((Real.exp (-r) : ℝ) : ℂ) by
    rw [← Complex.ofReal_neg, Complex.ofReal_exp],
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact neg_nonpos.mpr hr

private lemma norm_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖Complex.exp (-(a : ℂ)) - Complex.exp (-(b : ℂ))‖ ≤ |a - b| := by
  rw [show Complex.exp (-(a : ℂ)) - Complex.exp (-(b : ℂ)) =
      ((Real.exp (-a) - Real.exp (-b) : ℝ) : ℂ) by
    rw [Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_neg], Complex.norm_real, Real.norm_eq_abs]
  have hbound : ∀ x ∈ Set.Ici (0 : ℝ), ‖-Real.exp (-x)‖ ≤ (1 : ℝ) := fun x hx ↦ by
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr hx
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) (Set.Ici 0) x :=
    fun x _ ↦ ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv
      (by ring) |>.hasDerivWithinAt
  simpa [Real.norm_eq_abs] using (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound hb ha

private lemma piNormSumKernel_memLp_id_two {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    [IsMarkovKernel κ] {n : ℕ} {y : Fin n → 𝓨} (hy : ∀ i : Fin n, MemLp id 2 (κ (y i))) :
    MemLp id 2 (piNormSumKernel κ n y) := by
  rw [piNormSumKernel_apply, memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
  exact (memLp_finsetSum Finset.univ fun i _ ↦
    (hy i).comp_measurePreserving (measurePreserving_eval (fun i ↦ κ (y i)) i)).const_mul _

private lemma integral_id_piNormSumKernel {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    [IsMarkovKernel κ] {n : ℕ} {y : Fin n → 𝓨} (hy : ∀ i : Fin n, MemLp id 2 (κ (y i))) :
    ∫ x, x ∂(piNormSumKernel κ n y) = (Real.sqrt n)⁻¹ * ∑ i : Fin n, ∫ z, z ∂(κ (y i)) := by
  change ∫ x, id x ∂(piNormSumKernel κ n y) = _
  rw [piNormSumKernel_apply, integral_map (by fun_prop) aestronglyMeasurable_id]
  simp only [id_eq]
  have hint_coord (i : Fin n) :
      Integrable (fun x : Fin n → ℝ ↦ x i) (Measure.pi fun j ↦ κ (y j)) :=
    integrable_eval_pi (fun j ↦ κ (y j)) i ((hy i).integrable one_le_two)
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_coord i]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦
    integral_eval_pi (fun j ↦ κ (y j)) i aestronglyMeasurable_id)

private lemma variance_id_piNormSumKernel {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    [IsMarkovKernel κ] {n : ℕ} {y : Fin n → 𝓨} (hy : ∀ i : Fin n, MemLp id 2 (κ (y i))) :
    Var[id; piNormSumKernel κ n y] = (n : ℝ)⁻¹ * ∑ i : Fin n, Var[id; κ (y i)] := by
  rw [piNormSumKernel_apply, variance_id_map (by fun_prop), variance_const_mul,
    show (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i) = ∑ i : Fin n, fun x ↦ id (x i) by ext; simp,
    variance_sum_pi (X := fun _ : Fin n ↦ id) hy, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

private lemma variance_id_piNormSumKernel_succ {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] {n : ℕ} {y : Fin (n + 1) → 𝓨}
    (hy : ∀ i : Fin (n + 1), MemLp id 2 (κ (y i))) :
    Var[id; piNormSumKernel κ (n + 1) y] =
      ((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), Var[id; κ (y i)] := by
  simpa only [Nat.cast_add, Nat.cast_one] using variance_id_piNormSumKernel κ hy

private lemma charFun_centered_piNormSumKernel_eq_prod {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] {n : ℕ} {y : Fin n → 𝓨}
    (hy : ∀ i : Fin n, MemLp id 2 (κ (y i))) (u : ℝ) :
    charFun ((piNormSumKernel κ n y).map (· - ∫ x, x ∂(piNormSumKernel κ n y))) u =
      ∏ i : Fin n,
        charFun ((κ (y i)).map (· - ∫ z, z ∂(κ (y i)))) ((Real.sqrt n)⁻¹ * u) := by
  let m : Fin n → ℝ := fun i ↦ ∫ z, z ∂(κ (y i))
  have hm_eq := integral_id_piNormSumKernel κ hy
  have hmap_eq : (piNormSumKernel κ n y).map (· - ∫ x, x ∂(piNormSumKernel κ n y)) =
      (Measure.pi fun i : Fin n ↦ (κ (y i)).map (· - m i)).map
        (fun x : Fin n → ℝ ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, x i) := by
    have _ (i : Fin n) : IsProbabilityMeasure ((κ (y i)).map (· - m i)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_sub_const _).aemeasurable).mpr inferInstance
    conv_lhs => arg 2; rw [piNormSumKernel_apply]
    rw [Measure.map_map (measurable_sub_const _) (by fun_prop)]
    conv_rhs =>
      rw [← Measure.pi_map_pi (fun i ↦ (measurable_sub_const (m i)).aemeasurable),
        Measure.map_map
          ((Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).const_mul _)
          (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).sub_const _)]
    congr 1; ext x; dsimp only [Function.comp_def]; rw [hm_eq, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [hmap_eq, charFun_map_mul_comp
      (Finset.aemeasurable_fun_sum _ fun _ _ ↦ (measurable_pi_apply _).aemeasurable),
    charFun_map_sum_pi_eq_prod]
  simp only [Finset.prod_apply, m]

private lemma integrable_piAvg_variance {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    {ν : Measure 𝓨} [IsProbabilityMeasure ν]
    (hvar_int : Integrable (fun y ↦ Var[id; κ y]) ν) (n : ℕ) :
    Integrable (fun y : Fin (n + 1) → 𝓨 ↦
      ((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), Var[id; κ (y i)]) (νPi ν (n + 1)) := by
  rw [νPi_def]; exact (integrable_finsetSum _ fun i _ ↦ integrable_eval_pi _ i hvar_int).const_mul _

private lemma ae_memLp_id_two_pi {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ)
    {ν : Measure 𝓨} [IsProbabilityMeasure ν] (h2 : ∀ᵐ z ∂ν, MemLp id 2 (κ z)) (n : ℕ) :
    ∀ᵐ y : Fin n → 𝓨 ∂(νPi ν n), ∀ i : Fin n, MemLp id 2 (κ (y i)) :=
  ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ ν) i).quasiMeasurePreserving.ae h2

private lemma measurable_charFun_centered_kernel {𝓨 : Type*} [MeasurableSpace 𝓨]
    (η : Kernel 𝓨 ℝ) (u : ℝ) :
    Measurable (fun y ↦ charFun ((η y).map (· - ∫ x, x ∂(η y))) u) := by
  have hcf : Measurable (fun y ↦ charFun (η y) u) := by
    rw [show (fun y ↦ charFun (η y) u) =
        fun y ↦ ∫ x, Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I) ∂(η y) from
      funext fun y ↦ charFun_apply_real u]
    exact ((by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)).stronglyMeasurable.integral_kernel).measurable
  rw [show (fun y ↦ charFun ((η y).map (· - ∫ x, x ∂(η y))) u) =
      fun y ↦ Complex.exp (-((u : ℂ) * ((∫ x, x ∂(η y) : ℝ) : ℂ) * Complex.I)) *
        charFun (η y) u from funext fun y ↦ charFun_map_sub_const (η y) _ u]
  exact (Complex.continuous_exp.measurable.comp
    (((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (measurable_condMean η))).mul measurable_const).neg)).mul hcf

private lemma integrable_centered_charFun_sub_exp {α : Type*} [MeasurableSpace α]
    (η : Kernel α ℝ) [IsMarkovKernel η] (μ : Measure α) [IsFiniteMeasure μ]
    {z : ℂ} (hz : ‖z‖ ≤ 1) (u : ℝ) :
    Integrable (fun y : α ↦ ‖charFun ((η y).map (· - ∫ x, x ∂(η y))) u - z‖) μ := by
  refine (integrable_const (2 : ℝ)).mono'
    ((measurable_charFun_centered_kernel η u).sub measurable_const).norm.aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have _ : IsProbabilityMeasure ((η y).map (· - ∫ x, x ∂(η y))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sub_const _).aemeasurable).mpr inferInstance
  linarith [norm_sub_le (charFun ((η y).map (· - ∫ x, x ∂(η y))) u) z,
    norm_charFun_le_one (μ := (η y).map (· - ∫ x, x ∂(η y))) u]

private lemma norm_charFun_smoothed_sub_exp_le {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] {n : ℕ} {y : Fin (n + 1) → 𝓨}
    (hy : ∀ i : Fin (n + 1), MemLp id 2 (κ (y i))) {t s2 : ℝ} (ht : 0 < t) (hs2 : 0 ≤ s2)
    (u : ℝ) :
    ‖charFun ((smoothedPiNormSumKernel κ (n + 1) t y).map
        (· - ∫ x, x ∂(smoothedPiNormSumKernel κ (n + 1) t y))) u -
        Complex.exp (-((s2 + t) * u ^ 2 / 2))‖ ≤
      ‖charFun ((piNormSumKernel κ (n + 1) y).map
          (· - ∫ x, x ∂(piNormSumKernel κ (n + 1) y))) u -
          Complex.exp (-((u ^ 2 * (((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), Var[id; κ (y i)]) / 2 :
            ℝ) : ℂ))‖ +
        (u ^ 2 / 2) * |((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), Var[id; κ (y i)] - s2| := by
  let V : ℝ := ((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), Var[id; κ (y i)]
  have h2_0 : MemLp id 2 (piNormSumKernel κ (n + 1) y) := piNormSumKernel_memLp_id_two κ hy
  have hm_eq : ∫ x, x ∂(smoothedPiNormSumKernel κ (n + 1) t y) =
      ∫ x, x ∂(piNormSumKernel κ (n + 1) y) := by
    rw [smoothedPiNormSumKernel_apply]; exact integral_id_conv_gaussianReal_eq h2_0 t.toNNReal
  have hcf_s : charFun ((smoothedPiNormSumKernel κ (n + 1) t y).map
        (· - ∫ x, x ∂(smoothedPiNormSumKernel κ (n + 1) t y))) u =
      charFun ((piNormSumKernel κ (n + 1) y).map
        (· - ∫ x, x ∂(piNormSumKernel κ (n + 1) y))) u *
        Complex.exp (-((t : ℂ) * (u : ℂ) ^ 2 / 2)) := by
    rw [hm_eq, smoothedPiNormSumKernel_apply, charFun_map_sub_const, charFun_conv,
      charFun_gaussianReal, charFun_map_sub_const]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Real.coe_toNNReal t ht.le]
    ring
  have hexp_s2 : Complex.exp (-((s2 + t) * u ^ 2 / 2)) =
      Complex.exp (-((s2 * u ^ 2 / 2 : ℝ) : ℂ)) * Complex.exp (-((t : ℂ) * (u : ℂ) ^ 2 / 2)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp_V : Complex.exp (-(((V + t) * u ^ 2 / 2 : ℝ) : ℂ)) =
      Complex.exp (-((u ^ 2 * V / 2 : ℝ) : ℂ)) * Complex.exp (-((t : ℂ) * (u : ℂ) ^ 2 / 2)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hnorm_gt : ‖Complex.exp (-((t : ℂ) * (u : ℂ) ^ 2 / 2))‖ ≤ 1 := by
    rw [show -((t : ℂ) * (u : ℂ) ^ 2 / 2) = -(((t * u ^ 2 / 2 : ℝ) : ℂ)) by push_cast; ring]
    exact norm_exp_neg_ofReal_le_one (by positivity)
  have hterm1 : ‖charFun ((smoothedPiNormSumKernel κ (n + 1) t y).map
        (· - ∫ x, x ∂(smoothedPiNormSumKernel κ (n + 1) t y))) u -
      Complex.exp (-(((V + t) * u ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      ‖charFun ((piNormSumKernel κ (n + 1) y).map
        (· - ∫ x, x ∂(piNormSumKernel κ (n + 1) y))) u -
        Complex.exp (-((u ^ 2 * V / 2 : ℝ) : ℂ))‖ := by
    rw [hcf_s, hexp_V, ← sub_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hnorm_gt
  have hterm2 : ‖Complex.exp (-(((V + t) * u ^ 2 / 2 : ℝ) : ℂ)) -
      Complex.exp (-((s2 + t) * u ^ 2 / 2))‖ ≤ (u ^ 2 / 2) * |V - s2| := by
    rw [hexp_V, hexp_s2, ← sub_mul, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) hnorm_gt).trans ?_
    have hV_nn : 0 ≤ V :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ variance_nonneg _ _)
    have h1 := norm_exp_neg_sub_exp_neg_le
      (show 0 ≤ u ^ 2 * V / 2 by positivity) (show 0 ≤ s2 * u ^ 2 / 2 by positivity)
    refine h1.trans_eq ?_
    rw [show u ^ 2 * V / 2 - s2 * u ^ 2 / 2 = (u ^ 2 / 2) * (V - s2) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ u ^ 2 / 2)]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hterm1 hterm2)

private lemma norm_charFun_piNormSumKernel_sub_exp_le_of_good {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] {n : ℕ} {y : Fin (n + 1) → 𝓨}
    (hy : ∀ i : Fin (n + 1), MemLp id 2 (κ (y i))) {ε δ : ℝ} (hε : 0 < ε)
    (hyG : ∀ i : Fin (n + 1), Var[id; κ (y i)] ≤ δ * (n + 1 : ℝ)) (u : ℝ) :
    ‖charFun ((piNormSumKernel κ (n + 1) y).map
        (· - ∫ x, x ∂(piNormSumKernel κ (n + 1) y))) u -
        Complex.exp (-((u ^ 2 * (((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), Var[id; κ (y i)]) / 2 :
          ℝ) : ℂ))‖ ≤
      (|u| ^ 3 * ε / 6 + u ^ 4 * δ / 8) *
        (((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), Var[id; κ (y i)]) +
        u ^ 2 * ((n + 1 : ℝ))⁻¹ *
          ∑ i : Fin (n + 1), tailSecondMoment (κ (y i)) (ε * Real.sqrt (n + 1 : ℝ)) := by
  let V : ℝ := ((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), Var[id; κ (y i)]
  let R_n : ℝ := ε * Real.sqrt (n + 1 : ℝ)
  have hR_n_pos : 0 < R_n := mul_pos hε (Real.sqrt_pos.mpr (by positivity))
  let u_n : ℝ := (Real.sqrt (n + 1 : ℝ))⁻¹ * u
  let ν_i : Fin (n + 1) → Measure ℝ := fun i ↦ (κ (y i)).map (· - ∫ z, z ∂(κ (y i)))
  have hexp_prod : Complex.exp (-((u ^ 2 * V / 2 : ℝ) : ℂ)) =
      ∏ i : Fin (n + 1), Complex.exp (-(u_n ^ 2 * Var[id; κ (y i)] / 2)) := by
    rw [← Complex.exp_sum]; congr 1
    have harg : (∑ i : Fin (n + 1), -(u_n ^ 2 * Var[id; κ (y i)] / 2)) = -(u ^ 2 * V / 2) := by
      dsimp only [u_n, V]
      rw [Finset.sum_neg_distrib, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
      simp_rw [show ∀ x : ℝ, (((n + 1 : ℝ))⁻¹ * u ^ 2 * x / 2) =
          (u ^ 2 / 2) * (((n + 1 : ℝ))⁻¹ * x) by intro x; ring]
      rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    rw [← Complex.ofReal_neg, ← harg]; push_cast; rfl
  have hnorm_prod_le : ‖charFun ((piNormSumKernel κ (n + 1) y).map
        (· - ∫ x, x ∂(piNormSumKernel κ (n + 1) y))) u -
      Complex.exp (-((u ^ 2 * V / 2 : ℝ) : ℂ))‖ ≤
      ∑ i : Fin (n + 1),
        ‖charFun (ν_i i) u_n - Complex.exp (-(u_n ^ 2 * Var[id; κ (y i)] / 2))‖ := by
    rw [charFun_centered_piNormSumKernel_eq_prod κ hy u, hexp_prod]
    simp only [Nat.cast_add, Nat.cast_one]
    refine TauCeti.norm_prod_sub_prod_le_sum_norm_sub Finset.univ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
    · have _ : IsProbabilityMeasure (ν_i i) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_sub_const _).aemeasurable).mpr
          inferInstance
      exact norm_charFun_le_one (μ := ν_i i) u_n
    · rw [show -(u_n ^ 2 * (Var[id; κ (y i)] : ℂ) / 2) =
          -((u_n ^ 2 * Var[id; κ (y i)] / 2 : ℝ) : ℂ) by push_cast; ring]
      exact norm_exp_neg_ofReal_le_one (by positivity [variance_nonneg id (κ (y i))])
  have hterm_le (i : Fin (n + 1)) :
      ‖charFun (ν_i i) u_n - Complex.exp (-(u_n ^ 2 * Var[id; κ (y i)] / 2))‖ ≤
        (|u| ^ 3 * ε / 6 + u ^ 4 * δ / 8) * (((n + 1 : ℝ))⁻¹ * Var[id; κ (y i)]) +
          u ^ 2 * ((n + 1 : ℝ))⁻¹ * tailSecondMoment (κ (y i)) R_n := by
    let f_i : ℝ → ℝ := fun x ↦ x - ∫ z, z ∂(κ (y i))
    have hf_i : MemLp f_i 2 (κ (y i)) := (hy i).sub (memLp_const _)
    have hm_zero : ∫ x, f_i x ∂(κ (y i)) = 0 := by
      rw [show f_i = fun x ↦ id x - ∫ z, z ∂(κ (y i)) from rfl,
        integral_sub ((hy i).integrable one_le_two) (integrable_const _),
        integral_const, probReal_univ, one_smul]
      simp only [id_eq, sub_self]
    have hvar_eq : ∫ x, f_i x ^ 2 ∂(κ (y i)) = Var[id; κ (y i)] := by
      rw [variance_eq_integral (hy i).aemeasurable]; rfl
    have hcf_i := norm_charFun_map_sub_exp_le hf_i hm_zero u_n hR_n_pos
    rw [hvar_eq] at hcf_i
    have h1_eq : |u_n| ^ 3 * R_n * Var[id; κ (y i)] / 6 =
        (|u| ^ 3 * ε / 6) * (((n + 1 : ℝ))⁻¹ * Var[id; κ (y i)]) := by
      dsimp only [u_n, R_n]; rw [abs_mul, abs_of_nonneg (by positivity), mul_pow]
      have hsqrt_pos : 0 < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
      field_simp [hsqrt_pos.ne']; rw [Real.sq_sqrt (by positivity)]
    have h2_le : u_n ^ 2 * ∫ x in {x | R_n < |f_i x|}, f_i x ^ 2 ∂(κ (y i)) ≤
        u ^ 2 * ((n + 1 : ℝ))⁻¹ * tailSecondMoment (κ (y i)) R_n := by
      dsimp only [u_n]; rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), tailSecondMoment_def]
      have hsub : {x | R_n < |f_i x|} ⊆ {x | R_n ≤ |f_i x|} := fun x hx ↦ by
        change R_n < |f_i x| at hx; change R_n ≤ |f_i x|; exact hx.le
      have hset := setIntegral_mono_set hf_i.integrable_sq.integrableOn
        (ae_of_all _ fun _ ↦ sq_nonneg _) hsub.eventuallySubset
      exact (mul_le_mul_of_nonneg_left hset (by positivity)).trans_eq (by ring)
    have h3_le : u_n ^ 4 * Var[id; κ (y i)] ^ 2 / 8 ≤
        (u ^ 4 * δ / 8) * (((n + 1 : ℝ))⁻¹ * Var[id; κ (y i)]) := by
      dsimp only [u_n]
      rw [mul_pow, inv_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
      have hvi : ((n + 1 : ℝ))⁻¹ * Var[id; κ (y i)] ≤ δ :=
        (inv_mul_le_iff₀ (by positivity)).mpr ((hyG i).trans_eq (mul_comm _ _))
      have hsq_le : ((n + 1 : ℝ))⁻¹ ^ 2 * Var[id; κ (y i)] ^ 2 ≤
          δ * (((n + 1 : ℝ))⁻¹ * Var[id; κ (y i)]) := by
        rw [show ((n + 1 : ℝ))⁻¹ ^ 2 * Var[id; κ (y i)] ^ 2 =
          (((n + 1 : ℝ))⁻¹ * Var[id; κ (y i)]) * (((n + 1 : ℝ))⁻¹ * Var[id; κ (y i)]) by ring]
        exact mul_le_mul_of_nonneg_right hvi (mul_nonneg (by positivity) (variance_nonneg _ _))
      rw [show ((n + 1 : ℝ) ^ 2)⁻¹ * u ^ (2 * 2) * Var[id; κ (y i)] ^ 2 / 8 =
          (u ^ 4 / 8) * (((n + 1 : ℝ))⁻¹ ^ 2 * Var[id; κ (y i)] ^ 2) by rw [inv_pow]; ring]
      exact (mul_le_mul_of_nonneg_left hsq_le (by positivity)).trans_eq (by ring)
    exact hcf_i.trans (by linarith)
  calc ‖charFun ((piNormSumKernel κ (n + 1) y).map
        (· - ∫ x, x ∂(piNormSumKernel κ (n + 1) y))) u -
      Complex.exp (-((u ^ 2 * V / 2 : ℝ) : ℂ))‖
    _ ≤ ∑ i : Fin (n + 1),
          ‖charFun (ν_i i) u_n - Complex.exp (-(u_n ^ 2 * Var[id; κ (y i)] / 2))‖ := hnorm_prod_le
    _ ≤ ∑ i : Fin (n + 1),
          ((|u| ^ 3 * ε / 6 + u ^ 4 * δ / 8) * (((n + 1 : ℝ))⁻¹ * Var[id; κ (y i)]) +
            u ^ 2 * ((n + 1 : ℝ))⁻¹ * tailSecondMoment (κ (y i)) R_n) :=
        Finset.sum_le_sum fun i _ ↦ hterm_le i
    _ = (|u| ^ 3 * ε / 6 + u ^ 4 * δ / 8) * V +
          u ^ 2 * ((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), tailSecondMoment (κ (y i)) R_n := by
        dsimp only [V]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma tendsto_integral_norm_charFun_sub_exp_zero {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] {ν : Measure 𝓨} [IsProbabilityMeasure ν]
    (h2 : ∀ᵐ z ∂ν, MemLp id 2 (κ z)) (hvar_int : Integrable (fun y ↦ Var[id; κ y]) ν)
    {t : ℝ} (ht : 0 < t) (u : ℝ) :
    Tendsto (fun n : ℕ ↦
      ∫ y : Fin (n + 1) → 𝓨,
        ‖charFun ((smoothedPiNormSumKernel κ (n + 1) t y).map
          (· - ∫ x, x ∂(smoothedPiNormSumKernel κ (n + 1) t y))) u -
          Complex.exp (-((condVariance κ ν + t) * u ^ 2 / 2))‖ ∂(νPi ν (n + 1)))
      atTop (𝓝 0) := by
  let s2 : ℝ := condVariance κ ν
  have hs2_nn : 0 ≤ s2 := integral_nonneg fun _ ↦ variance_nonneg _ _
  have hwlln := tendsto_integral_abs_piAvg_variance_sub_condVariance κ hvar_int
  have hpi_var_int (n : ℕ) : ∫ y : Fin (n + 1) → 𝓨,
      ((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), Var[id; κ (y i)] ∂(νPi ν (n + 1)) = s2 := by
    rw [νPi_def, integral_const_mul, integral_finsetSum _ fun i _ ↦ integrable_eval_pi _ i hvar_int]
    simp_rw [fun i : Fin (n + 1) ↦
      integral_eval_pi (fun _ : Fin (n + 1) ↦ ν) i hvar_int.aestronglyMeasurable,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    rw [inv_mul_cancel_left₀ (by positivity)]; rfl
  rw [Metric.tendsto_atTop]
  intro η hη
  let ε : ℝ := η / (8 * (|u| ^ 3 * (s2 + 1) / 6 + 1))
  have hε_pos : 0 < ε := by positivity
  let δ : ℝ := η / (8 * (u ^ 4 * (s2 + 1) / 8 + 1))
  have hδ_pos : 0 < δ := by positivity
  have hcondTail_lim : Tendsto (fun n : ℕ ↦
      condTailSecondMoment κ ν (ε * Real.sqrt (n + 1 : ℝ))) atTop (𝓝 0) := by
    have harg : Tendsto (fun n : ℕ ↦ ε * Real.sqrt (n + 1 : ℝ)) atTop atTop :=
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨⌈max b 0⌉₊ ^ 2, fun n hn ↦
        (le_max_left b 0).trans ((Nat.le_ceil _).trans (Real.le_sqrt_of_sq_le (by
          exact_mod_cast hn.trans (Nat.le_succ n))))⟩).const_mul_atTop hε_pos
    have hae_pt : ∀ᵐ z ∂ν, Tendsto (fun n : ℕ ↦
        tailSecondMoment (κ z) (ε * Real.sqrt (n + 1 : ℝ))) atTop (𝓝 0) := by
      filter_upwards [h2] with z hz; exact (tendsto_tailSecondMoment_atTop_zero hz).comp harg
    have hdom : ∀ n : ℕ, ∀ᵐ z ∂ν,
        ‖tailSecondMoment (κ z) (ε * Real.sqrt (n + 1 : ℝ))‖ ≤ Var[id; κ z] := fun n ↦ by
      filter_upwards [h2] with z hz
      rw [Real.norm_of_nonneg (tailSecondMoment_nonneg _ _), ← tailSecondMoment_of_nonpos
        (μ := κ z) (R := 0) le_rfl]
      exact antitone_tailSecondMoment hz (by positivity)
    simpa only [condTailSecondMoment_def, integral_zero] using
      tendsto_integral_of_dominated_convergence (fun z ↦ Var[id; κ z])
        (fun n ↦ (measurable_condTailSecondMoment κ _).aestronglyMeasurable) hvar_int hdom hae_pt
  have hvar_tail_lim : Tendsto (fun n : ℕ ↦
      ∫ z in {z : 𝓨 | δ * (n + 1 : ℝ) < Var[id; κ z]}, Var[id; κ z] ∂ν) atTop (𝓝 0) :=
    tendsto_setIntegral_gt_zero ν (measurable_condVariance κ)
      (fun _ ↦ variance_nonneg _ _) hvar_int (tendsto_atTop_atTop.mpr fun b ↦
        ⟨⌈max (b / δ) 0⌉₊, fun n hn ↦ by
          have hb : b ≤ (n : ℝ) * δ := (div_le_iff₀ hδ_pos).mp
            ((le_max_left _ 0).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)))
          nlinarith⟩)
  have hev := (Metric.tendsto_nhds.mp hwlln (η / (2 * (u ^ 2 + 1))) (by positivity)).and
    ((Metric.tendsto_nhds.mp hcondTail_lim (η / (8 * (u ^ 2 + 1))) (by positivity)).and
      (Metric.tendsto_nhds.mp hvar_tail_lim (δ * η / 16) (by positivity)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hw_n, ht_n_d, hv_n⟩ := hN n hn
  have hw_n' : ∫ y : Fin (n + 1) → 𝓨,
      |((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), Var[id; κ (y i)] - s2| ∂(νPi ν (n + 1)) <
      η / (2 * (u ^ 2 + 1)) := (le_abs_self _).trans_lt (by simpa [Real.dist_eq, s2] using hw_n)
  have ht_n : condTailSecondMoment κ ν (ε * Real.sqrt (n + 1 : ℝ)) < η / (8 * (u ^ 2 + 1)) :=
    (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using ht_n_d)
  have hv_n' : ∫ z in {z : 𝓨 | δ * (n + 1 : ℝ) < Var[id; κ z]}, Var[id; κ z] ∂ν < δ * η / 16 :=
    (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hv_n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  let κ_s := smoothedPiNormSumKernel κ (n + 1) t
  let κ₀ := piNormSumKernel κ (n + 1)
  let V : (Fin (n + 1) → 𝓨) → ℝ := fun y ↦ ((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), Var[id; κ (y i)]
  let Δ₀ : (Fin (n + 1) → 𝓨) → ℝ := fun y ↦
    ‖charFun ((κ₀ y).map (· - ∫ x, x ∂(κ₀ y))) u - Complex.exp (-((u ^ 2 * V y / 2 : ℝ) : ℂ))‖
  have hV_m : Measurable V := (Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_condVariance κ).comp (measurable_pi_apply i)).const_mul _
  have hΔ₀_m : Measurable Δ₀ :=
    ((measurable_charFun_centered_kernel κ₀ u).sub (Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp
        ((hV_m.const_mul (u ^ 2)).div_const 2)).neg))).norm
  have hΔ₀_bd (y : Fin (n + 1) → 𝓨) : Δ₀ y ≤ 2 := by
    have _ : IsProbabilityMeasure ((κ₀ y).map (· - ∫ x, x ∂(κ₀ y))) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_sub_const _).aemeasurable).mpr inferInstance
    have hV_nn : 0 ≤ V y :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ variance_nonneg _ _)
    have h2' : ‖Complex.exp (-((u ^ 2 * V y / 2 : ℝ) : ℂ))‖ ≤ 1 :=
      norm_exp_neg_ofReal_le_one (by positivity)
    linarith [norm_sub_le (charFun ((κ₀ y).map (· - ∫ x, x ∂(κ₀ y))) u)
      (Complex.exp (-((u ^ 2 * V y / 2 : ℝ) : ℂ))),
      norm_charFun_le_one (μ := (κ₀ y).map (· - ∫ x, x ∂(κ₀ y))) u, h2']
  have hΔ₀_int : Integrable Δ₀ (νPi ν (n + 1)) :=
    (integrable_const (2 : ℝ)).mono' hΔ₀_m.aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hΔ₀_bd y)
  have hz_lim_bd : ‖Complex.exp (-((s2 + t) * u ^ 2 / 2))‖ ≤ 1 := by
    rw [show -(((s2 : ℂ) + t) * u ^ 2 / 2) = -(((s2 + t) * u ^ 2 / 2 : ℝ) : ℂ) by
      push_cast; ring]
    exact norm_exp_neg_ofReal_le_one (by positivity)
  have hcf_tot_int := integrable_centered_charFun_sub_exp κ_s (νPi ν (n + 1)) hz_lim_bd u
  have hae_split : ∀ᵐ y : Fin (n + 1) → 𝓨 ∂(νPi ν (n + 1)),
      ‖charFun ((κ_s y).map (· - ∫ x, x ∂(κ_s y))) u -
        Complex.exp (-((s2 + t) * u ^ 2 / 2))‖ ≤ Δ₀ y + (u ^ 2 / 2) * |V y - s2| := by
    filter_upwards [ae_memLp_id_two_pi κ h2 (n + 1)] with y hy
    exact norm_charFun_smoothed_sub_exp_le κ hy ht hs2_nn u
  have hint_Vdiff : Integrable (fun y : Fin (n + 1) → 𝓨 ↦ (u ^ 2 / 2) * |V y - s2|)
      (νPi ν (n + 1)) :=
    ((integrable_piAvg_variance κ hvar_int n).sub (integrable_const s2)).abs.const_mul _
  have hsplit_le : ∫ y, ‖charFun ((κ_s y).map (· - ∫ x, x ∂(κ_s y))) u -
      Complex.exp (-((s2 + t) * u ^ 2 / 2))‖ ∂(νPi ν (n + 1)) ≤
      (∫ y, Δ₀ y ∂(νPi ν (n + 1))) + (u ^ 2 / 2) * ∫ y, |V y - s2| ∂(νPi ν (n + 1)) := by
    refine (integral_mono_ae hcf_tot_int (hΔ₀_int.add hint_Vdiff) hae_split).trans_eq ?_
    rw [integral_add' hΔ₀_int hint_Vdiff, integral_const_mul]
  let G : Set (Fin (n + 1) → 𝓨) :=
    {y | ∀ i : Fin (n + 1), Var[id; κ (y i)] ≤ δ * (n + 1 : ℝ)}
  have hG_m : MeasurableSet G := by
    have heq : G =
        ⋂ i : Fin (n + 1), {y : Fin (n + 1) → 𝓨 | Var[id; κ (y i)] ≤ δ * (n + 1 : ℝ)} := by
      ext y; simp [G]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le ((measurable_condVariance κ).comp (measurable_pi_apply i)) measurable_const
  have hG_compl_prob : (νPi ν (n + 1)).real Gᶜ ≤
      δ⁻¹ * ∫ z in {z : 𝓨 | δ * (n + 1 : ℝ) < Var[id; κ z]}, Var[id; κ z] ∂ν := by
    let S_v : Set 𝓨 := {z : 𝓨 | δ * (n + 1 : ℝ) < Var[id; κ z]}
    have hS_v_m : MeasurableSet S_v := measurableSet_lt measurable_const (measurable_condVariance κ)
    have hG_compl_sub : Gᶜ ⊆ ⋃ i : Fin (n + 1), {y : Fin (n + 1) → 𝓨 |
        δ * (n + 1 : ℝ) < Var[id; κ (y i)]} := fun y hy ↦ by
      simp only [G, mem_compl_iff, mem_ofPred_eq, not_forall, not_le, mem_iUnion] at hy ⊢; exact hy
    have hmarkov : (n + 1 : ℝ) * ν.real S_v ≤ δ⁻¹ * ∫ z in S_v, Var[id; κ z] ∂ν := by
      have hm : (δ * (n + 1 : ℝ)) * ν.real S_v ≤ ∫ z in S_v, Var[id; κ z] ∂ν :=
        (by rw [setIntegral_const, smul_eq_mul, mul_comm] :
          (δ * (n + 1 : ℝ)) * ν.real S_v = ∫ _ in S_v, δ * (n + 1 : ℝ) ∂ν).trans_le
          (setIntegral_mono_on (integrable_const _).integrableOn hvar_int.integrableOn hS_v_m
            fun _ hz ↦ le_of_lt hz)
      rw [← mul_le_mul_iff_of_pos_left hδ_pos]
      calc δ * ((n + 1 : ℝ) * ν.real S_v) = (δ * (n + 1 : ℝ)) * ν.real S_v := by ring
        _ ≤ ∫ z in S_v, Var[id; κ z] ∂ν := hm
        _ = δ * (δ⁻¹ * ∫ z in S_v, Var[id; κ z] ∂ν) := by field_simp [hδ_pos.ne']
    have hunion := (measureReal_mono (μ := νPi ν (n + 1)) hG_compl_sub).trans
      (measureReal_iUnion_fintype_le (μ := νPi ν (n + 1)) fun i ↦
        {y : Fin (n + 1) → 𝓨 | δ * (n + 1 : ℝ) < Var[id; κ (y i)]})
    have heval (i : Fin (n + 1)) : (νPi ν (n + 1)).real
        {y : Fin (n + 1) → 𝓨 | δ * (n + 1 : ℝ) < Var[id; κ (y i)]} = ν.real S_v := by
      change (νPi ν (n + 1)).real ((Function.eval i) ⁻¹' S_v) = ν.real S_v
      rw [νPi_def, ← (measurePreserving_eval (fun _ : Fin (n + 1) ↦ ν) i).measureReal_preimage
        hS_v_m.nullMeasurableSet]
    simp_rw [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one] at hunion
    exact hunion.trans hmarkov
  have hint_Gc : ∫ y in Gᶜ, Δ₀ y ∂(νPi ν (n + 1)) < η / 8 := by
    calc ∫ y in Gᶜ, Δ₀ y ∂(νPi ν (n + 1))
      _ ≤ ∫ _ in Gᶜ, (2 : ℝ) ∂(νPi ν (n + 1)) :=
          setIntegral_mono_on hΔ₀_int.integrableOn (integrable_const 2).integrableOn hG_m.compl
            fun y _ ↦ hΔ₀_bd y
      _ = 2 * (νPi ν (n + 1)).real Gᶜ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * (δ⁻¹ * ∫ z in {z : 𝓨 | δ * (n + 1 : ℝ) < Var[id; κ z]}, Var[id; κ z] ∂ν) :=
          mul_le_mul_of_nonneg_left hG_compl_prob zero_le_two
      _ < 2 * (δ⁻¹ * (δ * η / 16)) := by gcongr
      _ = η / 8 := by field_simp [hδ_pos.ne']; norm_num
  have hae_on_G : ∀ᵐ y : Fin (n + 1) → 𝓨 ∂(νPi ν (n + 1)), y ∈ G →
      Δ₀ y ≤ (|u| ^ 3 * ε / 6 + u ^ 4 * δ / 8) * V y +
        u ^ 2 * ((n + 1 : ℝ))⁻¹ *
          ∑ i : Fin (n + 1), tailSecondMoment (κ (y i)) (ε * Real.sqrt (n + 1 : ℝ)) := by
    filter_upwards [ae_memLp_id_two_pi κ h2 (n + 1)] with y hy hyG
    exact norm_charFun_piNormSumKernel_sub_exp_le_of_good κ hy hε_pos hyG u
  have hint_tail_pi : Integrable (fun y : Fin (n + 1) → 𝓨 ↦
      u ^ 2 * ((n + 1 : ℝ))⁻¹ *
        ∑ i : Fin (n + 1), tailSecondMoment (κ (y i)) (ε * Real.sqrt (n + 1 : ℝ)))
      (νPi ν (n + 1)) := by
    rw [νPi_def]
    exact (integrable_finsetSum _ fun i _ ↦ integrable_eval_pi _ i
      (integrable_tailSecondMoment_of_integrable_variance κ hvar_int _)).const_mul _
  have hint_rhs_G : Integrable (fun y : Fin (n + 1) → 𝓨 ↦
      (|u| ^ 3 * ε / 6 + u ^ 4 * δ / 8) * V y +
        u ^ 2 * ((n + 1 : ℝ))⁻¹ *
          ∑ i : Fin (n + 1), tailSecondMoment (κ (y i)) (ε * Real.sqrt (n + 1 : ℝ)))
      (νPi ν (n + 1)) :=
    ((integrable_piAvg_variance κ hvar_int n).const_mul _).add hint_tail_pi
  have hint_G : ∫ y in G, Δ₀ y ∂(νPi ν (n + 1)) < 3 * η / 8 := by
    have h1 := setIntegral_mono_ae_restrict hΔ₀_int.integrableOn hint_rhs_G.integrableOn
      ((ae_restrict_iff' hG_m).mpr hae_on_G)
    have h2 := setIntegral_le_integral (s := G) hint_rhs_G (ae_of_all _ fun y ↦ add_nonneg
      (mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ variance_nonneg _ _)))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ tailSecondMoment_nonneg _ _)))
    have h3 : ∫ y, ((|u| ^ 3 * ε / 6 + u ^ 4 * δ / 8) * V y +
          u ^ 2 * ((n + 1 : ℝ))⁻¹ *
            ∑ i : Fin (n + 1), tailSecondMoment (κ (y i)) (ε * Real.sqrt (n + 1 : ℝ)))
          ∂(νPi ν (n + 1)) =
        (|u| ^ 3 * ε / 6 + u ^ 4 * δ / 8) * s2 +
          u ^ 2 * condTailSecondMoment κ ν (ε * Real.sqrt (n + 1 : ℝ)) := by
      rw [integral_add ((integrable_piAvg_variance κ hvar_int n).const_mul _) hint_tail_pi,
        integral_const_mul, hpi_var_int n, νPi_def, integral_const_mul,
        integral_finsetSum _ fun i _ ↦ integrable_eval_pi _ i
          (integrable_tailSecondMoment_of_integrable_variance κ hvar_int _),
        Finset.sum_congr rfl fun i _ ↦ integral_eval_pi (fun _ : Fin (n + 1) ↦ ν) i
          (measurable_condTailSecondMoment κ (ε * Real.sqrt (n + 1 : ℝ))).aestronglyMeasurable,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one, mul_assoc, inv_mul_cancel_left₀ (by positivity)]; rfl
    have hε_bd : |u| ^ 3 * ε / 6 * s2 < η / 8 := by
      have hle1 : |u| ^ 3 * s2 / 6 ≤ |u| ^ 3 * (s2 + 1) / 6 + 1 := by
        linarith [pow_nonneg (abs_nonneg u) 3]
      have hmul : ε * (|u| ^ 3 * (s2 + 1) / 6 + 1) = η / 8 := by dsimp only [ε]; field_simp
      nlinarith
    have hδ_bd : u ^ 4 * δ / 8 * s2 < η / 8 := by
      have hle1 : u ^ 4 * s2 / 8 ≤ u ^ 4 * (s2 + 1) / 8 + 1 := by
        linarith [show 0 ≤ u ^ 4 by positivity]
      have hmul : δ * (u ^ 4 * (s2 + 1) / 8 + 1) = η / 8 := by dsimp only [δ]; field_simp
      nlinarith
    have ht_bd : u ^ 2 * condTailSecondMoment κ ν (ε * Real.sqrt (n + 1 : ℝ)) < η / 8 := by
      have h1' : (u ^ 2 + 1) * (η / (8 * (u ^ 2 + 1))) = η / 8 := by field_simp
      have hct_nn : 0 ≤ condTailSecondMoment κ ν (ε * Real.sqrt (n + 1 : ℝ)) :=
        integral_nonneg fun z ↦ tailSecondMoment_nonneg (κ z) (ε * Real.sqrt (n + 1 : ℝ))
      nlinarith [sq_nonneg u]
    linarith [h1.trans h2, h3]
  have hΔ_tot : ∫ y, Δ₀ y ∂(νPi ν (n + 1)) < η / 2 := by
    rw [← integral_add_compl hG_m hΔ₀_int]; linarith
  have hwlln_bd : (u ^ 2 / 2) * ∫ y, |V y - s2| ∂(νPi ν (n + 1)) < η / 2 := by
    have h1' : (u ^ 2 + 1) * (η / (2 * (u ^ 2 + 1))) = η / 2 := by field_simp
    nlinarith [sq_nonneg u, integral_nonneg (μ := νPi ν (n + 1)) fun y ↦ abs_nonneg (V y - s2)]
  linarith

end CharFunConvergence

/-! ### Smoothed conditional relative-entropy and differential-entropy CLTs -/

section SmoothedCondEntropyCLT

private lemma lipschitz_charFun_measureOfL1_weightedL1 (p q : WeightedL1) (u : ℝ) :
    ‖charFun (measureOfL1 (weightedL1ToL1 p)) u -
      charFun (measureOfL1 (weightedL1ToL1 q)) u‖ ≤ ‖p - q‖ := by
  let u₁ := weightedL1ToL1 p
  let u₂ := weightedL1ToL1 q
  let φ : ℝ → ℂ := fun x ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)
  have hnorm_φ (x : ℝ) : ‖φ x‖ = 1 := by
    dsimp only [φ]
    rw [show (u : ℂ) * (x : ℂ) * Complex.I = ((u * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hchar (w : Lp ℝ 1 (volume : Measure ℝ)) :
      charFun (measureOfL1 w) u = ∫ x, (max (w x) 0 : ℝ) • φ x := by
    rw [charFun_apply_real, measureOfL1_def,
      integral_withDensity_eq_integral_toReal_smul₀
        ((Lp.aestronglyMeasurable w).aemeasurable.ennreal_ofReal)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [ENNReal.toReal_ofReal'])
  have hint (w : Lp ℝ 1 (volume : Measure ℝ)) :
      Integrable (fun x : ℝ ↦ (max (w x) 0 : ℝ) • φ x) volume := by
    refine (L1.integrable_coeFn w).norm.mono'
      (((Lp.aestronglyMeasurable w).sup aestronglyMeasurable_const).smul
        ((by fun_prop : Continuous φ).aestronglyMeasurable)) (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, hnorm_φ, mul_one, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
      Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _)
  rw [hchar u₁, hchar u₂, ← integral_sub (hint u₁) (hint u₂)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hsub_pt (x : ℝ) : ‖(max (u₁ x) 0 : ℝ) • φ x - (max (u₂ x) 0 : ℝ) • φ x‖ ≤ ‖u₁ x - u₂ x‖ := by
    rw [← sub_smul, norm_smul, hnorm_φ, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total (u₁ x) 0 with h1 | h1 <;> rcases le_total (u₂ x) 0 with h2 | h2
    · simp [h1, h2]
    · rw [max_eq_right h1, max_eq_left h2, zero_sub, abs_neg, abs_of_nonneg h2,
        abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left h1, max_eq_right h2, sub_zero, abs_of_nonneg h1,
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left h1, max_eq_left h2]
  have hae_sub : (fun x : ℝ ↦ ‖(max (u₁ x) 0 : ℝ) • φ x - (max (u₂ x) 0 : ℝ) • φ x‖) ≤ᵐ[volume]
      fun x ↦ ‖(u₁ - u₂ : Lp ℝ 1 (volume : Measure ℝ)) x‖ := by
    filter_upwards [Lp.coeFn_sub u₁ u₂] with x hx
    rw [hx, Pi.sub_apply]; exact hsub_pt x
  refine (integral_mono_ae ((hint u₁).sub (hint u₂)).norm (L1.integrable_coeFn (u₁ - u₂)).norm
    hae_sub).trans ?_
  rw [← L1.norm_eq_integral_norm]
  exact (congrArg norm (map_sub weightedL1ToL1 p q).symm).trans_le (norm_weightedL1ToL1_le (p - q))

private lemma varOfWeightedL1_eq_variance_of_ae_eq {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    {a : ℝ} (ha : 0 < a) (h2 : MemLp id 2 P₀) (hm : ∫ x, x ∂P₀ = 0) {p : WeightedL1}
    (hae : (p : ℝ → ℝ) =ᵐ[volume] gaussianSmoothedPDF P₀ a) :
    varOfWeightedL1 p = Var[id; P₀ ∗ gaussianReal 0 a.toNNReal] := by
  have hm_conv : ∫ x, x ∂(P₀ ∗ gaussianReal 0 a.toNNReal) = 0 :=
    (integral_id_conv_gaussianReal_eq h2 a.toNNReal).trans hm
  have hmeas_pdf : Measurable (gaussianSmoothedPDF P₀ a) :=
    (continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_gaussianSmoothedPDF P₀ ha y).continuousAt).measurable
  have hvar_eq : Var[id; P₀ ∗ gaussianReal 0 a.toNNReal] =
      ∫ y, y ^ 2 ∂(P₀ ∗ gaussianReal 0 a.toNNReal) := by
    rw [variance_eq_integral measurable_id.aemeasurable]; simp [hm_conv]
  rw [varOfWeightedL1_def, integral_congr_ae (hae.mono fun y hy ↦ congrArg (y ^ 2 * ·) hy),
    hvar_eq, conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ha,
    integral_withDensity_eq_integral_toReal_smul hmeas_pdf.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    simp only [ENNReal.toReal_ofReal (gaussianSmoothedPDF_pos P₀ ha y).le, smul_eq_mul, mul_comm])

private lemma varOfWeightedL1_pos_on_closedSmoothedTailClass {a : ℝ} (ha : 0 < a) {l : ℝ → ℝ}
    (hl : Tendsto l atTop (𝓝 0)) {p : WeightedL1} (hp : p ∈ closedSmoothedTailClass a l) :
    0 < varOfWeightedL1 p := by
  obtain ⟨P₀, hprob, h2, hm, _, hae⟩ :=
    mem_smoothedTailClass_iff.mp (closedSmoothedTailClass_eq_smoothedTailClass ha hl ▸ hp)
  let _ := hprob
  rw [varOfWeightedL1_eq_variance_of_ae_eq ha h2 hm hae, variance_id_conv_gaussianReal_eq h2 ha]
  linarith [variance_nonneg id P₀]

private lemma continuousOn_weightedL1KLGap_local {a : ℝ} (ha : 0 < a) {l : ℝ → ℝ}
    (hl : Tendsto l atTop (𝓝 0)) :
    ContinuousOn weightedL1KLGap (closedSmoothedTailClass a l) := by
  refine ContinuousOn.sub (ContinuousOn.const_mul (ContinuousOn.log
    (ContinuousOn.mul continuousOn_const continuous_varOfWeightedL1.continuousOn) fun p hp ↦
      (mul_pos (by positivity) (varOfWeightedL1_pos_on_closedSmoothedTailClass ha hl hp)).ne') 2⁻¹)
    (continuousOn_diffEntropyOfWeightedL1 ha hl)

private lemma weightedL1KLGap_eq_zero_of_charFun_eq {a s2 : ℝ} (ha : 0 < a) (hs2 : 0 ≤ s2)
    {l : ℝ → ℝ} (hl : Tendsto l atTop (𝓝 0)) {p : WeightedL1}
    (hp : p ∈ closedSmoothedTailClass a l)
    (hcf : ∀ u : ℝ, charFun (measureOfL1 (weightedL1ToL1 p)) u =
      Complex.exp (-((s2 + a) * u ^ 2 / 2))) :
    weightedL1KLGap p = 0 := by
  obtain ⟨P₀, hprob, h2, hm, _, hae⟩ :=
    mem_smoothedTailClass_iff.mp (closedSmoothedTailClass_eq_smoothedTailClass ha hl ▸ hp)
  let _ := hprob
  have hm_eq := measureOfL1_smoothedPDF hae ha
  have _ : IsProbabilityMeasure (measureOfL1 (weightedL1ToL1 p)) := by rw [hm_eq]; infer_instance
  have hg_cf (u : ℝ) : charFun (gaussianReal 0 (s2 + a).toNNReal) u =
      Complex.exp (-((s2 + a) * u ^ 2 / 2)) := by
    rw [charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
      Real.coe_toNNReal _ (by linarith : 0 ≤ s2 + a)]
    congr 1; push_cast; ring
  have hmeas_eq := Measure.ext_of_charFun (funext fun u ↦ (hcf u).trans (hg_cf u).symm)
  have hvar_p : varOfWeightedL1 p = s2 + a := by
    rw [varOfWeightedL1_eq_variance_of_ae_eq ha h2 hm hae, ← hm_eq, hmeas_eq,
      variance_id_gaussianReal, Real.coe_toNNReal _ (by linarith)]
  have hent_p : diffEntropyOfWeightedL1 p =
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (s2 + a)) := by
    rw [diffEntropyOfWeightedL1_def, hmeas_eq,
      diffEntropy_gaussianReal 0 (Real.toNNReal_pos.mpr (by linarith)).ne',
      EReal.toReal_coe, Real.coe_toNNReal _ (by linarith)]
  rw [weightedL1KLGap_def, hvar_p, hent_p, sub_self]

private lemma exists_finset_charFun_modulus_klGap {a s2 : ℝ} (ha : 0 < a) (hs2 : 0 ≤ s2)
    {l : ℝ → ℝ} (hl : Tendsto l atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset ℝ) (δ : ℝ), 0 < δ ∧
      ∀ p ∈ closedSmoothedTailClass a l,
        (∀ u ∈ F, ‖charFun (measureOfL1 (weightedL1ToL1 p)) u -
          Complex.exp (-((s2 + a) * u ^ 2 / 2))‖ < δ) →
        weightedL1KLGap p < ε := by
  let K := closedSmoothedTailClass a l
  let K_bad : Set K := {x : K | ε ≤ weightedL1KLGap x.1}
  have hK_bad_comp : IsCompact K_bad :=
    (isCompact_iff_isCompact_univ.mp (isCompact_closedSmoothedTailClass ha hl)).of_isClosed_subset
      (isClosed_Ici.preimage (continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_weightedL1KLGap_local ha hl))) (subset_univ _)
  let Z : ℝ × ℕ → Set K := fun p ↦ {x : K |
    ‖charFun (measureOfL1 (weightedL1ToL1 x.1)) p.1 - Complex.exp (-((s2 + a) * p.1 ^ 2 / 2))‖ ≤
      ((p.2 + 1 : ℝ))⁻¹}
  have hZ_closed (i : ℝ × ℕ) : IsClosed (Z i) := by
    have hcont : Continuous (fun w : WeightedL1 ↦
        ‖charFun (measureOfL1 (weightedL1ToL1 w)) i.1 - Complex.exp (-((s2 + a) * i.1 ^ 2 / 2))‖) :=
      Metric.continuous_iff.mpr fun p γ hγ ↦ ⟨γ, hγ, fun {q} hq ↦ by
        have htri := abs_norm_sub_norm_le
          (charFun (measureOfL1 (weightedL1ToL1 q)) i.1 - Complex.exp (-((s2 + a) * i.1 ^ 2 / 2)))
          (charFun (measureOfL1 (weightedL1ToL1 p)) i.1 - Complex.exp (-((s2 + a) * i.1 ^ 2 / 2)))
        rw [sub_sub_sub_cancel_right] at htri
        rw [Real.dist_eq]
        exact htri.trans_lt ((lipschitz_charFun_measureOfL1_weightedL1 q p i.1).trans_lt
          (by simpa [dist_eq_norm] using hq))⟩
    exact isClosed_Iic.preimage (hcont.comp continuous_subtype_val)
  have h_empty : Disjoint K_bad (⋂ i : ℝ × ℕ, Z i) := by
    rw [Set.disjoint_iff_inter_eq_empty]; ext x
    simp only [mem_inter_iff, mem_iInter, mem_empty_iff_false, iff_false, not_and]
    intro hx_bad hx_Z
    have hcf (u : ℝ) : charFun (measureOfL1 (weightedL1ToL1 x.1)) u =
        Complex.exp (-((s2 + a) * u ^ 2 / 2)) := by
      by_contra hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      have hx_n := hx_Z (u, n); simp only [Z, mem_ofPred_eq] at hx_n; rw [one_div] at hn; linarith
    have hkl := weightedL1KLGap_eq_zero_of_charFun_eq ha hs2 hl x.2 hcf
    linarith [show ε ≤ weightedL1KLGap x.1 from hx_bad]
  obtain ⟨S, hS⟩ := hK_bad_comp.elim_finite_subfamily_closed Z hZ_closed h_empty
  refine ⟨S.image Prod.fst, (((S.sup Prod.snd : ℕ) : ℝ) + 1)⁻¹, by positivity, fun p hp hcf ↦ ?_⟩
  by_contra hnot; push Not at hnot
  have hx_mem : (⟨p, hp⟩ : K) ∈ ⋂ i ∈ S, Z i := mem_iInter₂.mpr fun ⟨u, n⟩ hin ↦
    (hcf u (Finset.mem_image.mpr ⟨⟨u, n⟩, hin, rfl⟩)).le.trans (inv_anti₀ (by positivity)
      (by linarith [show (n : ℝ) ≤ (S.sup Prod.snd : ℕ) from
        Nat.cast_le.mpr (Finset.le_sup (f := Prod.snd) hin)]))
  exact Set.disjoint_left.mp hS hnot hx_mem

private lemma integrable_condGaussianKLDiv_smoothedPiNormSumKernel {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] {ν : Measure 𝓨} [IsProbabilityMeasure ν]
    (h2 : ∀ᵐ z ∂ν, MemLp id 2 (κ z)) (hvar_int : Integrable (fun y ↦ Var[id; κ y]) ν)
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Integrable (fun y : Fin (n + 1) → 𝓨 ↦
      (klDiv (smoothedPiNormSumKernel κ (n + 1) t y)
        (gaussianReal (∫ x, x ∂(smoothedPiNormSumKernel κ (n + 1) t y))
          (Var[id; smoothedPiNormSumKernel κ (n + 1) t y]).toNNReal)).toReal)
      (νPi ν (n + 1)) := by
  let κ₀ := piNormSumKernel κ (n + 1)
  let κ_s := smoothedPiNormSumKernel κ (n + 1) t
  have h2_pi := ae_memLp_id_two_pi κ h2 (n + 1)
  have h2_0 : ∀ᵐ y ∂(νPi ν (n + 1)), MemLp id 2 (κ₀ y) :=
    h2_pi.mono fun _ hy ↦ piNormSumKernel_memLp_id_two κ hy
  have h2_s := ae_memLp_id_two_of_ae_conv_gaussianReal κ₀ κ_s
    (ae_of_all _ (smoothedPiNormSumKernel_apply κ (n + 1) t)) h2_0
  have hae_gap := ae_klDiv_gaussianReal_eq_entropy_gap κ₀ κ_s ht
    (ae_of_all _ (smoothedPiNormSumKernel_apply κ (n + 1) t)) h2_0
  have hmeas : AEStronglyMeasurable (fun y : Fin (n + 1) → 𝓨 ↦
      (klDiv (κ_s y) (gaussianReal (∫ x, x ∂(κ_s y)) (Var[id; κ_s y]).toNNReal)).toReal)
      (νPi ν (n + 1)) :=
    (((Real.measurable_log.comp (measurable_const.mul
      (measurable_condVariance κ_s))).const_mul 2⁻¹).aestronglyMeasurable.sub
      (aemeasurable_diffEntropy_kernel κ_s h2_s).ereal_toReal.aestronglyMeasurable).congr hae_gap
  have hae_le : ∀ᵐ y ∂(νPi ν (n + 1)),
      ‖(klDiv (κ_s y) (gaussianReal (∫ x, x ∂(κ_s y)) (Var[id; κ_s y]).toNNReal)).toReal‖ ≤
        (((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), Var[id; κ (y i)]) / (2 * t) := by
    filter_upwards [h2_pi, h2_0] with y hy hy₀
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have hkl := klDiv_conv_gaussianReal_add_le hy₀ ht
    rw [← integral_id_conv_gaussianReal_eq hy₀ t.toNNReal,
      ← variance_id_conv_gaussianReal_eq hy₀ ht, ← smoothedPiNormSumKernel_apply] at hkl
    have hreal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (by positivity)))
    rwa [variance_id_piNormSumKernel_succ κ hy] at hreal
  exact ((integrable_piAvg_variance κ hvar_int n).div_const (2 * t)).mono' hmeas hae_le

private lemma abs_half_log_add_sub_le {t x y : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (x + t)) -
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (y + t))| ≤ (2 * t)⁻¹ * |x - y| := by
  have hpos (a : ℝ) (ha : 0 ≤ a) : 0 < a + t := by linarith
  have hdiff (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      Real.log (2 * Real.pi * Real.exp 1 * (a + t)) -
        Real.log (2 * Real.pi * Real.exp 1 * (b + t)) = Real.log ((a + t) / (b + t)) := by
    rw [Real.log_mul (by positivity) (hpos a ha).ne',
      Real.log_mul (by positivity) (hpos b hb).ne',
      Real.log_div (hpos a ha).ne' (hpos b hb).ne']; ring
  have hlog_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      Real.log ((a + t) / (b + t)) ≤ |a - b| / t := by
    refine (Real.log_le_sub_one_of_pos (div_pos (hpos a ha) (hpos b hb))).trans ?_
    rw [div_sub_one (hpos b hb).ne', show a + t - (b + t) = a - b by ring]
    exact (div_le_div_of_nonneg_right (le_abs_self _) (hpos b hb).le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) ht (by linarith [hpos b hb]))
  have h1 := (hdiff x y hx hy).trans_le (hlog_le x y hx hy)
  have h2 := (hdiff y x hy hx).trans_le ((hlog_le y x hy hx).trans_eq (by rw [abs_sub_comm]))
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
  exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    (by positivity)).trans_eq (by ring)

private lemma integrable_half_log_piAvg_variance {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] {ν : Measure 𝓨} [IsProbabilityMeasure ν]
    (hvar_int : Integrable (fun y ↦ Var[id; κ y]) ν) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Integrable (fun y : Fin (n + 1) → 𝓨 ↦
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
        (((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), Var[id; κ (y i)] + t)))
      (νPi ν (n + 1)) := by
  let V : (Fin (n + 1) → 𝓨) → ℝ := fun y ↦ ((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), Var[id; κ (y i)]
  have hV_nn (y : Fin (n + 1) → 𝓨) : 0 ≤ V y :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ variance_nonneg _ _)
  have hm : Measurable (fun y : Fin (n + 1) → 𝓨 ↦
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (V y + t))) :=
    measurable_const.mul (Real.measurable_log.comp (measurable_const.mul
      (((Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_condVariance κ).comp (measurable_pi_apply i)).const_mul _).add
        measurable_const)))
  refine (((integrable_piAvg_variance κ hvar_int n).const_mul (2 * t)⁻¹).add
    (integrable_const |2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * t)|)).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  have hlip := abs_half_log_add_sub_le ht (hV_nn y) le_rfl
  rw [zero_add, sub_zero, abs_of_nonneg (hV_nn y)] at hlip
  rw [Real.norm_eq_abs, Pi.add_apply]
  linarith [abs_sub_abs_le_abs_sub
    (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (V y + t)))
    (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * t))]

private lemma condGaussianKLDiv_smoothedPiNormSumKernel_lt_of_bounds {𝓨 : Type*}
    [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] {ν : Measure 𝓨}
    [IsProbabilityMeasure ν] (h2 : ∀ᵐ z ∂ν, MemLp id 2 (κ z))
    (hvar_int : Integrable (fun y ↦ Var[id; κ y]) ν) {t : ℝ} (ht : 0 < t) {ε α δ_cf : ℝ}
    (hε : 0 < ε) (hα_bd : α ≤ ε * t / (2 * (condVariance κ ν + 1))) {l_α : ℝ → ℝ}
    {F : Finset ℝ}
    (hmod : ∀ p ∈ closedSmoothedTailClass t l_α,
      (∀ u ∈ F, ‖charFun (measureOfL1 (weightedL1ToL1 p)) u -
        Complex.exp (-((condVariance κ ν + t) * u ^ 2 / 2))‖ < δ_cf) →
      weightedL1KLGap p < ε / 4)
    {n : ℕ} {U : Set (Fin (n + 1) → 𝓨)} (hU_m : MeasurableSet U)
    (hU_sub : U ⊆ {y | ∀ R > 0, tailSecondMoment (smoothedPiNormSumKernel κ (n + 1) t y) R ≤ l_α R})
    (hU_compl : (νPi ν (n + 1)).real Uᶜ ≤ α / 2)
    (hw_lt : ∫ y : Fin (n + 1) → 𝓨,
      |((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), Var[id; κ (y i)] - condVariance κ ν|
        ∂(νPi ν (n + 1)) < ε * t / 2)
    (hcf_lt : ∑ u ∈ F, (νPi ν (n + 1)).real
      {y : Fin (n + 1) → 𝓨 | δ_cf ≤ ‖charFun ((smoothedPiNormSumKernel κ (n + 1) t y).map
        (· - ∫ x, x ∂(smoothedPiNormSumKernel κ (n + 1) t y))) u -
        Complex.exp (-((condVariance κ ν + t) * u ^ 2 / 2))‖} < α / 2) :
    condGaussianKLDiv (smoothedPiNormSumKernel κ (n + 1) t) (νPi ν (n + 1)) < ε := by
  let s2 : ℝ := condVariance κ ν
  have hs2_nn : 0 ≤ s2 := integral_nonneg fun _ ↦ variance_nonneg _ _
  let κ_s := smoothedPiNormSumKernel κ (n + 1) t
  let κ₀ := piNormSumKernel κ (n + 1)
  let V : (Fin (n + 1) → 𝓨) → ℝ := fun y ↦ ((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), Var[id; κ (y i)]
  let B_cf : ℝ → Set (Fin (n + 1) → 𝓨) := fun u ↦
    {y | δ_cf ≤ ‖charFun ((κ_s y).map (· - ∫ x, x ∂(κ_s y))) u -
      Complex.exp (-((s2 + t) * u ^ 2 / 2))‖}
  let B_tot : Set (Fin (n + 1) → 𝓨) := Uᶜ ∪ ⋃ u ∈ F, B_cf u
  have hB_tot_m : MeasurableSet B_tot := hU_m.compl.union (Finset.measurableSet_biUnion F fun u _ ↦
    measurableSet_le measurable_const
      ((measurable_charFun_centered_kernel κ_s u).sub measurable_const).norm)
  have hB_tot_prob : (νPi ν (n + 1)).real B_tot ≤ α :=
    (measureReal_union_le Uᶜ (⋃ u ∈ F, B_cf u)).trans (by
      linarith [measureReal_biUnion_finset_le (μ := νPi ν (n + 1)) F B_cf])
  have h2_pi := ae_memLp_id_two_pi κ h2 (n + 1)
  have h2_0 : ∀ᵐ y ∂(νPi ν (n + 1)), MemLp id 2 (κ₀ y) :=
    h2_pi.mono fun _ hy ↦ piNormSumKernel_memLp_id_two κ hy
  have hae_gap := ae_klDiv_gaussianReal_eq_entropy_gap κ₀ κ_s ht
    (ae_of_all _ (smoothedPiNormSumKernel_apply κ (n + 1) t)) h2_0
  let klFun : (Fin (n + 1) → 𝓨) → ℝ := fun y ↦
    (klDiv (κ_s y) (gaussianReal (∫ x, x ∂(κ_s y)) (Var[id; κ_s y]).toNNReal)).toReal
  have hkl_int : Integrable klFun (νPi ν (n + 1)) :=
    integrable_condGaussianKLDiv_smoothedPiNormSumKernel κ h2 hvar_int ht n
  have hae_good : ∀ᵐ y ∂(νPi ν (n + 1)), y ∈ B_totᶜ → klFun y ≤ ε / 4 := by
    filter_upwards [h2_pi, h2_0, hae_gap] with y hy hy₀ hgap hyB
    have hyU : y ∈ U := by by_contra hnot; exact hyB (Or.inl hnot)
    have hyF : ∀ u ∈ F, ‖charFun ((κ_s y).map (· - ∫ x, x ∂(κ_s y))) u -
        Complex.exp (-((s2 + t) * u ^ 2 / 2))‖ < δ_cf := fun u hu ↦ by
      by_contra hnot; push Not at hnot; exact hyB (Or.inr (mem_biUnion hu hnot))
    let p := centeredSmoothedWeightedL1 hy₀ ht
    have hp_mem : p ∈ closedSmoothedTailClass t l_α :=
      centeredSmoothedWeightedL1_mem_closedSmoothedTailClass hy₀ ht fun R hR ↦ by
        rw [← smoothedPiNormSumKernel_apply]; exact hU_sub hyU R hR
    have hm_p : measureOfL1 (weightedL1ToL1 p) = (κ_s y).map (· - ∫ x, x ∂(κ_s y)) := by
      rw [measureOfL1_centeredSmoothedWeightedL1 hy₀ ht, ← smoothedPiNormSumKernel_apply,
        ← integral_id_conv_gaussianReal_eq hy₀ t.toNNReal, ← smoothedPiNormSumKernel_apply]
    have hlt_gap := hmod p hp_mem fun u hu ↦ by rw [hm_p]; exact hyF u hu
    have hkl_eq := (centeredSmoothedWeightedL1_mem_and_klGap hy₀ ht
      (smoothedPiNormSumKernel_apply κ (n + 1) t y) (fun R hR ↦ hU_sub hyU R hR) hgap).2
    dsimp only [klFun]; rw [← hkl_eq]; exact hlt_gap.le
  have hint_good : ∫ y in B_totᶜ, klFun y ∂(νPi ν (n + 1)) ≤ ε / 4 := by
    have hprob1 : (νPi ν (n + 1)).real B_totᶜ ≤ 1 := by
      simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    calc ∫ y in B_totᶜ, klFun y ∂(νPi ν (n + 1))
      _ ≤ ∫ _ in B_totᶜ, (ε / 4) ∂(νPi ν (n + 1)) :=
          setIntegral_mono_ae_restrict hkl_int.integrableOn (integrable_const _).integrableOn
            ((ae_restrict_iff' hB_tot_m.compl).mpr hae_good)
      _ = (νPi ν (n + 1)).real B_totᶜ * (ε / 4) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right hprob1 (by positivity)
      _ = ε / 4 := one_mul _
  have hint_bad : ∫ y in B_tot, klFun y ∂(νPi ν (n + 1)) < 3 * ε / 4 := by
    have hae_kl_V : ∀ᵐ y ∂(νPi ν (n + 1)), klFun y ≤ (2 * t)⁻¹ * |V y - s2| + (2 * t)⁻¹ * s2 := by
      filter_upwards [h2_pi, h2_0] with y hy hy₀
      have hkl := klDiv_conv_gaussianReal_add_le hy₀ ht
      rw [← integral_id_conv_gaussianReal_eq hy₀ t.toNNReal,
        ← variance_id_conv_gaussianReal_eq hy₀ ht, ← smoothedPiNormSumKernel_apply] at hkl
      have hreal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (by positivity)))
      rw [variance_id_piNormSumKernel_succ κ hy] at hreal
      calc klFun y ≤ V y / (2 * t) := hreal
        _ ≤ (2 * t)⁻¹ * (|V y - s2| + s2) :=
            (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left
              (by linarith [le_abs_self (V y - s2)]) (by positivity))
        _ = (2 * t)⁻¹ * |V y - s2| + (2 * t)⁻¹ * s2 := by ring
    have hint_diff : Integrable (fun y : Fin (n + 1) → 𝓨 ↦ (2 * t)⁻¹ * |V y - s2|)
        (νPi ν (n + 1)) :=
      ((integrable_piAvg_variance κ hvar_int n).sub (integrable_const s2)).abs.const_mul _
    have h1 : ∫ y in B_tot, klFun y ∂(νPi ν (n + 1)) ≤
        (2 * t)⁻¹ * ∫ y in B_tot, |V y - s2| ∂(νPi ν (n + 1)) +
          (2 * t)⁻¹ * s2 * (νPi ν (n + 1)).real B_tot := by
      refine (setIntegral_mono_ae_restrict hkl_int.integrableOn
        (hint_diff.add (integrable_const _)).integrableOn
        (ae_restrict_of_ae hae_kl_V)).trans_eq ?_
      rw [integral_add' hint_diff.integrableOn (integrable_const _).integrableOn,
        integral_const_mul, setIntegral_const, smul_eq_mul]; ring
    have h2' := setIntegral_le_integral (μ := νPi ν (n + 1)) (s := B_tot)
      ((integrable_piAvg_variance κ hvar_int n).sub (integrable_const s2)).abs
      (ae_of_all _ fun _ ↦ abs_nonneg _)
    have h_wlln_part : (2 * t)⁻¹ * ∫ y in B_tot, |V y - s2| ∂(νPi ν (n + 1)) < ε / 4 := by
      calc (2 * t)⁻¹ * ∫ y in B_tot, |V y - s2| ∂(νPi ν (n + 1))
        _ ≤ (2 * t)⁻¹ * ∫ y, |V y - s2| ∂(νPi ν (n + 1)) :=
            mul_le_mul_of_nonneg_left h2' (by positivity)
        _ < (2 * t)⁻¹ * (ε * t / 2) := mul_lt_mul_of_pos_left hw_lt (by positivity)
        _ = ε / 4 := by field_simp [ht.ne']; norm_num
    have h_prob_part : (2 * t)⁻¹ * s2 * (νPi ν (n + 1)).real B_tot < ε / 2 := by
      have hpos : 0 < s2 + 1 := by positivity
      calc (2 * t)⁻¹ * s2 * (νPi ν (n + 1)).real B_tot
        _ ≤ (2 * t)⁻¹ * (s2 + 1) * (ε * t / (2 * (s2 + 1))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
              (hB_tot_prob.trans hα_bd) measureReal_nonneg (by positivity)
        _ = ε / 4 := by field_simp [ht.ne', hpos.ne']; norm_num
        _ < ε / 2 := by linarith
    linarith
  rw [condGaussianKLDiv_def]
  change ∫ y, klFun y ∂(νPi ν (n + 1)) < ε
  rw [← integral_add_compl hB_tot_m hkl_int]; linarith

/-- Smoothed conditional Gaussian relative-entropy CLT: if `κ` has finite conditional second
moment and the normalized sums satisfy a uniform tail second-moment envelope, then
`condGaussianKLDiv (smoothedPiNormSumKernel κ (n + 1) t) (νPi ν (n + 1)) → 0`. -/
theorem tendsto_condGaussianKLDiv_smoothedPiNormSumKernel_zero
    {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ]
    {ν : Measure 𝓨} [IsProbabilityMeasure ν]
    (h2 : ∀ᵐ y ∂ν, MemLp id 2 (κ y))
    (hvar_int : Integrable (fun y ↦ Var[id; κ y]) ν)
    {t : ℝ} (ht : 0 < t) {l : ℝ → ℝ} (hl_lim : Tendsto l atTop (𝓝 0))
    (htail : ∀ n : ℕ, 1 ≤ n → ∀ R : ℝ, 0 ≤ R →
      condTailSecondMoment (smoothedPiNormSumKernel κ n t) (νPi ν n) R ≤ l R) :
    Tendsto (fun n : ℕ ↦
      condGaussianKLDiv (smoothedPiNormSumKernel κ (n + 1) t) (νPi ν (n + 1))) atTop (𝓝 0) := by
  let s2 : ℝ := condVariance κ ν
  have hs2_nn : 0 ≤ s2 := integral_nonneg fun _ ↦ variance_nonneg _ _
  rw [Metric.tendsto_atTop]
  intro ε hε
  let α : ℝ := min 1 (ε * t / (2 * (s2 + 1)))
  have hα_pos : 0 < α := by positivity
  have hvar_s_int (n : ℕ) :
      Integrable (fun y : Fin (n + 1) → 𝓨 ↦
        Var[id; smoothedPiNormSumKernel κ (n + 1) t y]) (νPi ν (n + 1)) := by
    have h2_0 : ∀ᵐ y ∂(νPi ν (n + 1)), MemLp id 2 (piNormSumKernel κ (n + 1) y) :=
      (ae_memLp_id_two_pi κ h2 (n + 1)).mono fun _ hy ↦ piNormSumKernel_memLp_id_two κ hy
    have hae : (fun y : Fin (n + 1) → 𝓨 ↦ Var[id; smoothedPiNormSumKernel κ (n + 1) t y]) =ᵐ[
          νPi ν (n + 1)]
        fun y ↦ ((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), Var[id; κ (y i)] + t := by
      filter_upwards [ae_memLp_id_two_pi κ h2 (n + 1), h2_0] with y hy hy₀
      rw [smoothedPiNormSumKernel_apply, variance_id_conv_gaussianReal_eq hy₀ ht,
        variance_id_piNormSumKernel_succ κ hy]
    exact ((integrable_piAvg_variance κ hvar_int n).add (integrable_const t)).congr hae.symm
  obtain ⟨l_α, _, hl_α_lim, hU_α⟩ := exists_antitone_tail_envelope_and_prob_compl_le
    (fun n ↦ smoothedPiNormSumKernel κ (n + 1) t) (fun n ↦ νPi ν (n + 1)) hl_lim
    (fun n R _ ↦ integrable_tailSecondMoment_of_integrable_variance
      (smoothedPiNormSumKernel κ (n + 1) t) (hvar_s_int n) R)
    (fun n R hR ↦ htail (n + 1) (Nat.le_add_left 1 n) R hR) (half_pos hα_pos)
  obtain ⟨F, δ_cf, hδ_cf_pos, hmod⟩ :=
    exists_finset_charFun_modulus_klGap ht hs2_nn hl_α_lim (show 0 < ε / 4 by positivity)
  have hwlln := tendsto_integral_abs_piAvg_variance_sub_condVariance κ hvar_int
  have hcf_conv (u : ℝ) : Tendsto (fun n : ℕ ↦
      (νPi ν (n + 1)).real {y : Fin (n + 1) → 𝓨 |
        δ_cf ≤ ‖charFun ((smoothedPiNormSumKernel κ (n + 1) t y).map
          (· - ∫ x, x ∂(smoothedPiNormSumKernel κ (n + 1) t y))) u -
          Complex.exp (-((s2 + t) * u ^ 2 / 2))‖}) atTop (𝓝 0) := by
    have hint_lim := tendsto_integral_norm_charFun_sub_exp_zero κ h2 hvar_int ht u
    have hz_lim_bd : ‖Complex.exp (-((s2 + t) * u ^ 2 / 2))‖ ≤ 1 := by
      rw [show -(((s2 : ℂ) + t) * u ^ 2 / 2) = -(((s2 + t) * u ^ 2 / 2 : ℝ) : ℂ) by
        push_cast; ring]
      exact norm_exp_neg_ofReal_le_one (by positivity)
    have hmarkov (n : ℕ) : (νPi ν (n + 1)).real {y : Fin (n + 1) → 𝓨 |
          δ_cf ≤ ‖charFun ((smoothedPiNormSumKernel κ (n + 1) t y).map
            (· - ∫ x, x ∂(smoothedPiNormSumKernel κ (n + 1) t y))) u -
            Complex.exp (-((s2 + t) * u ^ 2 / 2))‖} ≤
        δ_cf⁻¹ * ∫ y : Fin (n + 1) → 𝓨,
          ‖charFun ((smoothedPiNormSumKernel κ (n + 1) t y).map
            (· - ∫ x, x ∂(smoothedPiNormSumKernel κ (n + 1) t y))) u -
            Complex.exp (-((s2 + t) * u ^ 2 / 2))‖ ∂(νPi ν (n + 1)) := by
      have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (integrable_centered_charFun_sub_exp (smoothedPiNormSumKernel κ (n + 1) t)
          (νPi ν (n + 1)) hz_lim_bd u) δ_cf
      rw [← le_div_iff₀' hδ_cf_pos] at hm; exact hm.trans_eq (div_eq_inv_mul _ _)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) hmarkov ?_
    simpa only [mul_zero] using hint_lim.const_mul δ_cf⁻¹
  have hsum_cf : Tendsto (fun n : ℕ ↦ ∑ u ∈ F, (νPi ν (n + 1)).real
      {y : Fin (n + 1) → 𝓨 | δ_cf ≤ ‖charFun ((smoothedPiNormSumKernel κ (n + 1) t y).map
        (· - ∫ x, x ∂(smoothedPiNormSumKernel κ (n + 1) t y))) u -
        Complex.exp (-((s2 + t) * u ^ 2 / 2))‖}) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum F fun u _ ↦ hcf_conv u
  have hev := (Metric.tendsto_nhds.mp hwlln (ε * t / 2) (by positivity)).and
    (Metric.tendsto_nhds.mp hsum_cf (α / 2) (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hw_n, hcf_n⟩ := hN n hn
  have hw_lt : ∫ y : Fin (n + 1) → 𝓨,
      |((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), Var[id; κ (y i)] - s2| ∂(νPi ν (n + 1)) <
      ε * t / 2 := (le_abs_self _).trans_lt (by simpa [Real.dist_eq, s2] using hw_n)
  have hcf_lt : ∑ u ∈ F, (νPi ν (n + 1)).real
      {y : Fin (n + 1) → 𝓨 | δ_cf ≤ ‖charFun ((smoothedPiNormSumKernel κ (n + 1) t y).map
        (· - ∫ x, x ∂(smoothedPiNormSumKernel κ (n + 1) t y))) u -
        Complex.exp (-((s2 + t) * u ^ 2 / 2))‖} < α / 2 :=
    (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hcf_n)
  obtain ⟨U, hU_m, hU_sub, hU_compl⟩ := hU_α n
  have htot := condGaussianKLDiv_smoothedPiNormSumKernel_lt_of_bounds κ h2 hvar_int ht hε
    (min_le_right _ _) hmod hU_m hU_sub hU_compl hw_lt hcf_lt
  rw [condGaussianKLDiv_def, Real.dist_eq, sub_zero,
    abs_of_nonneg (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)]
  rwa [← condGaussianKLDiv_def]

private lemma condDiffEntropy_smoothedPiNormSumKernel_eq_sub {𝓨 : Type*} [MeasurableSpace 𝓨]
    (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ] {ν : Measure 𝓨} [IsProbabilityMeasure ν]
    (h2 : ∀ᵐ y ∂ν, MemLp id 2 (κ y)) (hvar_int : Integrable (fun y ↦ Var[id; κ y]) ν)
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (condDiffEntropy (smoothedPiNormSumKernel κ (n + 1) t) (νPi ν (n + 1))).toReal =
      (∫ y : Fin (n + 1) → 𝓨,
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
          (((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), Var[id; κ (y i)] + t)) ∂(νPi ν (n + 1))) -
        condGaussianKLDiv (smoothedPiNormSumKernel κ (n + 1) t) (νPi ν (n + 1)) := by
  let κ₀ := piNormSumKernel κ (n + 1)
  let κ_s := smoothedPiNormSumKernel κ (n + 1) t
  let V : (Fin (n + 1) → 𝓨) → ℝ := fun y ↦ ((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), Var[id; κ (y i)]
  have h2_pi := ae_memLp_id_two_pi κ h2 (n + 1)
  have h2_0 : ∀ᵐ y ∂(νPi ν (n + 1)), MemLp id 2 (κ₀ y) :=
    h2_pi.mono fun _ hy ↦ piNormSumKernel_memLp_id_two κ hy
  have hae_fin : ∀ᵐ y ∂(νPi ν (n + 1)),
      diffEntropy (κ_s y) =
        ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (V y + t)) -
          (klDiv (κ_s y) (gaussianReal (∫ x, x ∂(κ_s y)) (Var[id; κ_s y]).toNNReal)).toReal :
          ℝ) : EReal) := by
    filter_upwards [h2_pi, h2_0] with y hy hy₀
    have hkl_ne : klDiv (κ₀ y ∗ gaussianReal 0 t.toNNReal)
        (gaussianReal (∫ x, x ∂(κ₀ y)) (Var[id; κ₀ y] + t).toNNReal) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (klDiv_conv_gaussianReal_add_le hy₀ ht)
    have heq_e := diffEntropy_conv_gaussianReal_eq_gaussian_sub_klDiv hy₀ ht
    rw [← EReal.coe_ennreal_toReal hkl_ne, ← EReal.coe_sub] at heq_e
    dsimp only [κ_s, V]
    rw [smoothedPiNormSumKernel_apply, integral_id_conv_gaussianReal_eq hy₀ t.toNNReal,
      variance_id_conv_gaussianReal_eq hy₀ ht, ← variance_id_piNormSumKernel_succ κ hy]
    exact heq_e
  have hlog_int := integrable_half_log_piAvg_variance κ hvar_int ht n
  have hkl_int := integrable_condGaussianKLDiv_smoothedPiNormSumKernel κ h2 hvar_int ht n
  have hint_sub : Integrable (fun y : Fin (n + 1) → 𝓨 ↦
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (V y + t)) -
        (klDiv (κ_s y) (gaussianReal (∫ x, x ∂(κ_s y)) (Var[id; κ_s y]).toNNReal)).toReal)
      (νPi ν (n + 1)) := hlog_int.sub hkl_int
  have hcond_eq : condDiffEntropy κ_s (νPi ν (n + 1)) =
      ((∫ y, (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (V y + t)) -
        (klDiv (κ_s y) (gaussianReal (∫ x, x ∂(κ_s y)) (Var[id; κ_s y]).toNNReal)).toReal)
        ∂(νPi ν (n + 1)) : ℝ) : EReal) := by
    rw [condDiffEntropy_def, erealExpect_congr_ae hae_fin, erealExpect_coe_of_integrable hint_sub]
  rw [hcond_eq, EReal.toReal_coe, integral_sub hlog_int hkl_int, condGaussianKLDiv_def]

/-- Smoothed conditional differential-entropy CLT (Eq. (4.20) of `arXiv:2608.30579v1`):
for any sequence `φ : ℕ → ℕ` with `∀ k, 1 ≤ φ k` and `φ k → ∞`,
`(condDiffEntropy (smoothedPiNormSumKernel κ (φ k) t) (νPi ν (φ k))).toReal` converges to
`2⁻¹ * Real.log (2 * π * e * (condVariance κ ν + t))`. -/
theorem tendsto_condDiffEntropy_smoothedPiNormSumKernel
    {𝓨 : Type*} [MeasurableSpace 𝓨] (κ : Kernel 𝓨 ℝ) [IsMarkovKernel κ]
    {ν : Measure 𝓨} [IsProbabilityMeasure ν]
    (h2 : ∀ᵐ y ∂ν, MemLp id 2 (κ y))
    (hvar_int : Integrable (fun y ↦ Var[id; κ y]) ν)
    {t : ℝ} (ht : 0 < t) {l : ℝ → ℝ} (hl_lim : Tendsto l atTop (𝓝 0))
    (htail : ∀ n : ℕ, 1 ≤ n → ∀ R : ℝ, 0 ≤ R →
      condTailSecondMoment (smoothedPiNormSumKernel κ n t) (νPi ν n) R ≤ l R)
    {φ : ℕ → ℕ} (hφ_pos : ∀ k, 1 ≤ φ k) (hφ_tendsto : Tendsto φ atTop atTop) :
    Tendsto (fun k : ℕ ↦
      (condDiffEntropy (smoothedPiNormSumKernel κ (φ k) t) (νPi ν (φ k))).toReal)
      atTop (𝓝 (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (condVariance κ ν + t)))) := by
  let m : ℕ → ℕ := fun k ↦ φ k - 1
  have hm_eq (k : ℕ) : φ k = m k + 1 := (Nat.sub_add_cancel (hφ_pos k)).symm
  have hm_lim : Tendsto m atTop atTop := by
    rw [tendsto_atTop_atTop] at hφ_tendsto ⊢
    intro b; obtain ⟨K, hK⟩ := hφ_tendsto (b + 1)
    exact ⟨K, fun k hk ↦ Nat.le_sub_of_add_le (hK k hk)⟩
  have hkl_lim :=
    (tendsto_condGaussianKLDiv_smoothedPiNormSumKernel_zero κ h2 hvar_int ht hl_lim htail).comp
      hm_lim
  let s2 : ℝ := condVariance κ ν
  have hs2_nn : 0 ≤ s2 := integral_nonneg fun _ ↦ variance_nonneg _ _
  have hwlln0 := tendsto_integral_abs_piAvg_variance_sub_condVariance κ hvar_int
  have hlog_lim : Tendsto (fun n : ℕ ↦
      ∫ y : Fin (n + 1) → 𝓨,
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
          (((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), Var[id; κ (y i)] + t)) ∂(νPi ν (n + 1)))
      atTop (𝓝 (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (s2 + t)))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hwlln0 (2 * t * ε) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    let V : (Fin (n + 1) → 𝓨) → ℝ :=
      fun y ↦ ((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), Var[id; κ (y i)]
    have hlog_int := integrable_half_log_piAvg_variance κ hvar_int ht n
    have hw_lt : ∫ y : Fin (n + 1) → 𝓨, |V y - s2| ∂(νPi ν (n + 1)) < 2 * t * ε :=
      (le_abs_self _).trans_lt (by simpa [Real.dist_eq, s2] using hN n hn)
    have hconst : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (s2 + t)) =
        ∫ _ : Fin (n + 1) → 𝓨, 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (s2 + t))
          ∂(νPi ν (n + 1)) := by rw [integral_const, probReal_univ, one_smul]
    rw [Real.dist_eq, hconst, ← integral_sub hlog_int (integrable_const _)]
    have hint_rhs : Integrable (fun y : Fin (n + 1) → 𝓨 ↦ (2 * t)⁻¹ * |V y - s2|)
        (νPi ν (n + 1)) :=
      ((integrable_piAvg_variance κ hvar_int n).sub (integrable_const s2)).abs.const_mul _
    calc |∫ y, (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (V y + t)) -
            2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (s2 + t))) ∂(νPi ν (n + 1))|
      _ ≤ ∫ y, |2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (V y + t)) -
            2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (s2 + t))| ∂(νPi ν (n + 1)) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y, (2 * t)⁻¹ * |V y - s2| ∂(νPi ν (n + 1)) :=
          integral_mono (hlog_int.sub (integrable_const _)).abs hint_rhs fun y ↦
            abs_half_log_add_sub_le ht
              (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ variance_nonneg _ _))
              hs2_nn
      _ = (2 * t)⁻¹ * ∫ y, |V y - s2| ∂(νPi ν (n + 1)) := integral_const_mul _ _
      _ < (2 * t)⁻¹ * (2 * t * ε) := mul_lt_mul_of_pos_left hw_lt (by positivity)
      _ = ε := by field_simp [ht.ne']
  have heq (k : ℕ) :
      (condDiffEntropy (smoothedPiNormSumKernel κ (φ k) t) (νPi ν (φ k))).toReal =
        (∫ y : Fin (m k + 1) → 𝓨,
          2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
            (((m k + 1 : ℝ))⁻¹ * ∑ i : Fin (m k + 1), Var[id; κ (y i)] + t))
            ∂(νPi ν (m k + 1))) -
          condGaussianKLDiv (smoothedPiNormSumKernel κ (m k + 1) t) (νPi ν (m k + 1)) := by
    rw [hm_eq k]
    exact condDiffEntropy_smoothedPiNormSumKernel_eq_sub κ h2 hvar_int ht (m k)
  simp_rw [heq]
  simpa only [Function.comp_def, s2, sub_zero] using (hlog_lim.comp hm_lim).sub hkl_lim

end SmoothedCondEntropyCLT

end Papers.arxiv_2608_30579
