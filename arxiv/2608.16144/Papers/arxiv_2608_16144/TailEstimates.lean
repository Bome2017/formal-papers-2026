module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Fu, Jiange Li, "Central limit theorem
   in Rényi divergence for lattice random variables", arXiv:2608.16144,
   https://arxiv.org/abs/2608.16144. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_16144/README.md.
-/

public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2608_16144.Basic
public import Papers.arxiv_2608_16144.DivergenceBridges
public import Papers.arxiv_2608_16144.EnhancedSubGaussian

import PaperLib.Analysis.Fourier.LatticeFourier.SequenceCircle
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Papers.arxiv_2608_16144.ShiftedInversion
import Papers.arxiv_2608_16144.SubGaussian

/-!
# Pointwise Tail Estimates for Lattice Normalized Sums

Formalizes the Section 5 contraction remark and Section 6 moderate-and-large deviation bounds from
Zhen Fu and Jiange Li, *"Central limit theorem in Rényi divergence for lattice random variables"*
(`arXiv:2608.16144`), verified under standard Lean axioms:

* `Papers.arxiv_2608_16144.latticeLpNorm_anti` and
  `Papers.arxiv_2608_16144.latticeGaussSmooth_contraction_le`: contractive embedding
  $\ell^\alpha(\mathbb{Z}) \hookrightarrow \ell^\gamma(\mathbb{Z})$ ($1 \le \alpha \le \gamma$)
  and $\ell^\alpha \to \ell^\gamma$ contraction of $T_{n,t}$ ($1 < \alpha \le \gamma$).
* `Papers.arxiv_2608_16144.tailModConstant` and
  `Papers.arxiv_2608_16144.prop_moderate_large_deviation`: explicit prefactor and pointwise
  upper bound on $p_{n,k}$ for $n \ge \max\{2, \beta\} n_0$ (`prop:moderate-large deviation`).
* `Papers.arxiv_2608_16144.coro_large_deviation`: exponential decay in the large-deviation
  regime $|x_{n,k}| \ge x_0 \sqrt{n}$ (`coro:large deviation`).

## Source correspondence

* Section 5 remark (lines 1209--1211) and Section 6 (`sec:tail estimates`, lines 1319--1598) of
  `Renyi_CLT.tex` (`arXiv:2608.16144`).

## Formalization Notes

None.
-/

public section
noncomputable section

open Complex Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open PaperLib.MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_16144

/-! ### 1. Section 5 Contraction Remark (`ℓ^α ↪ ℓ^γ` and `T_{n,t}` Contraction) -/

/-- Monotonicity of discrete `ℓ^p(ℤ)` norms (`Renyi_CLT.tex` Section 5 remark): for `1 ≤ α ≤ γ`,
`ℓ^α(ℤ)` embeds contractively into `ℓ^γ(ℤ)` with `latticeLpNorm γ f ≤ latticeLpNorm α f`. -/
theorem latticeLpNorm_anti {α γ : ℝ} (hα : 1 ≤ α) (hαγ : α ≤ γ) {f : ℤ → ℝ}
    (hf : Summable fun k : ℤ ↦ |f k| ^ α) :
    Summable (fun k : ℤ ↦ |f k| ^ γ) ∧ latticeLpNorm γ f ≤ latticeLpNorm α f := by
  rcases eq_or_lt_of_le hαγ with rfl | hlt
  · exact ⟨hf, le_rfl⟩
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have hγ_pos : 0 < γ := hα_pos.trans hlt
  let N : ℝ := latticeLpNorm α f
  have hN_nn : 0 ≤ N := latticeLpNorm_nonneg α f
  have hfk_le : ∀ k : ℤ, |f k| ≤ N := fun k ↦ by
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg (f k)) α)
      (hf.le_tsum k fun j _ ↦ Real.rpow_nonneg (abs_nonneg (f j)) α)
      (div_nonneg zero_le_one hα_pos.le)
    rwa [← Real.rpow_mul (abs_nonneg (f k)), mul_one_div_cancel hα_pos.ne', Real.rpow_one,
      ← latticeLpNorm_def] at hr
  have hpoint : ∀ k : ℤ, |f k| ^ γ ≤ N ^ (γ - α) * |f k| ^ α := fun k ↦ by
    rw [show |f k| ^ γ = |f k| ^ (γ - α) * |f k| ^ α by
      rw [← Real.rpow_add' (abs_nonneg _) (by linarith : γ - α + α ≠ 0), sub_add_cancel]]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) (hfk_le k) (sub_pos.mpr hlt).le)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hsum_γ : Summable fun k : ℤ ↦ |f k| ^ γ :=
    Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hpoint (hf.mul_left _)
  have hN_pow : N ^ α = ∑' k : ℤ, |f k| ^ α := by
    dsimp only [N]; rw [latticeLpNorm_def,
      ← Real.rpow_mul (tsum_nonneg fun k ↦ Real.rpow_nonneg (abs_nonneg (f k)) α),
      one_div_mul_cancel hα_pos.ne', Real.rpow_one]
  have htsum_γ : ∑' k : ℤ, |f k| ^ γ ≤ N ^ γ :=
    (hsum_γ.tsum_le_tsum hpoint (hf.mul_left _)).trans_eq (by
      rw [tsum_mul_left, ← hN_pow, ← Real.rpow_add' hN_nn (by linarith : γ - α + α ≠ 0),
        sub_add_cancel])
  refine ⟨hsum_γ, ?_⟩; rw [latticeLpNorm_def]
  exact (Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) htsum_γ
    (div_nonneg zero_le_one hγ_pos.le)).trans_eq
    (by rw [← Real.rpow_mul hN_nn, mul_one_div_cancel hγ_pos.ne', Real.rpow_one])

/-- Discrete Gaussian smoothing contraction from `ℓ^α(ℤ)` to `ℓ^γ(ℤ)` (`Renyi_CLT.tex` Section 5
remark): for `1 < α ≤ γ`, `0 < h`, `0 < n`, and `0 < t`, `T_{n,t}` maps `ℓ^α(ℤ)` into `ℓ^γ(ℤ)`
with `latticeLpNorm γ (latticeGaussSmooth h n t f) ≤ latticeLpNorm α f`. -/
theorem latticeGaussSmooth_contraction_le {α γ : ℝ} (hα : 1 < α) (hαγ : α ≤ γ)
    {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {f : ℤ → ℝ} (hf : Summable fun k : ℤ ↦ |f k| ^ α) :
    Summable (fun k : ℤ ↦ |latticeGaussSmooth h n t f k| ^ γ) ∧
      latticeLpNorm γ (latticeGaussSmooth h n t f) ≤ latticeLpNorm α f := by
  obtain ⟨hT_sum, hT_le⟩ := (prop_Gaussian_smooth hα rfl hh hn ht hf).1
  obtain ⟨hγ_sum, hγ_le⟩ := latticeLpNorm_anti hα.le hαγ hT_sum
  exact ⟨hγ_sum, hγ_le.trans hT_le⟩

/-! ### 2. Explicit Moderate-Deviation Constant and Analytic Helpers -/

/-- Explicit prefactor `C` in `prop:moderate-large deviation` (`Renyi_CLT.tex` lines 1332--1336). -/
def tailModConstant (α β h : ℝ) (n₀ : ℕ) (A : ℝ) : ℝ :=
  if α ≤ 2 then (latticeSpanN h n₀ / Real.sqrt (2 * Real.pi)) * A ^ (1 / (α - 1))
  else (latticeSpanN h n₀ / Real.sqrt (2 * Real.pi)) * A ^ (2 / α) *
    (Real.sqrt (β * (α - 2) / (2 * α)) +
      2 * latticeSpanN h n₀ / Real.sqrt (2 * Real.pi)) ^ ((α - 2) / α)

/-- Definitional unfolding of `tailModConstant`. -/
theorem tailModConstant_def (α β h : ℝ) (n₀ : ℕ) (A : ℝ) :
    tailModConstant α β h n₀ A =
      if α ≤ 2 then (latticeSpanN h n₀ / Real.sqrt (2 * Real.pi)) * A ^ (1 / (α - 1))
      else (latticeSpanN h n₀ / Real.sqrt (2 * Real.pi)) * A ^ (2 / α) *
        (Real.sqrt (β * (α - 2) / (2 * α)) +
          2 * latticeSpanN h n₀ / Real.sqrt (2 * Real.pi)) ^ ((α - 2) / α) := by rfl

/-- Formula for `tailModConstant` in the sub-quadratic / quadratic regime `α ≤ 2`. -/
theorem tailModConstant_of_le_two {α : ℝ} (hα : α ≤ 2) (β h : ℝ) (n₀ : ℕ) (A : ℝ) :
    tailModConstant α β h n₀ A =
      (latticeSpanN h n₀ / Real.sqrt (2 * Real.pi)) * A ^ (1 / (α - 1)) := by
  rw [tailModConstant_def]; simp [hα]

/-- Formula for `tailModConstant` in the super-quadratic regime `2 < α`. -/
theorem tailModConstant_of_two_lt {α : ℝ} (hα : 2 < α) (β h : ℝ) (n₀ : ℕ) (A : ℝ) :
    tailModConstant α β h n₀ A =
      (latticeSpanN h n₀ / Real.sqrt (2 * Real.pi)) * A ^ (2 / α) *
        (Real.sqrt (β * (α - 2) / (2 * α)) +
          2 * latticeSpanN h n₀ / Real.sqrt (2 * Real.pi)) ^ ((α - 2) / α) := by
  rw [tailModConstant_def]; simp [not_le.mpr hα]

/-- Strict positivity of `tailModConstant` when `1 < α`, `β = α / (α - 1)`, `0 < h`, `1 ≤ n₀`,
and `0 < A`. -/
theorem tailModConstant_pos {α β h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1)) (hh : 0 < h)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {A : ℝ} (hA : 0 < A) :
    0 < tailModConstant α β h n₀ A := by
  have hδ : 0 < latticeSpanN h n₀ := latticeSpanN_pos hh hn₀
  have h2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hβ_pos : 0 < β := by rw [hβ]; exact div_pos (zero_lt_one.trans hα) (sub_pos.mpr hα)
  rw [tailModConstant_def]; split_ifs with hα2
  · exact mul_pos (div_pos hδ h2pi) (Real.rpow_pos_of_pos hA _)
  · have hsq_pos : 0 < Real.sqrt (β * (α - 2) / (2 * α)) :=
      Real.sqrt_pos.mpr (div_pos (mul_pos hβ_pos (sub_pos.mpr (lt_of_not_ge hα2)))
        (by positivity))
    exact mul_pos (mul_pos (div_pos hδ h2pi) (Real.rpow_pos_of_pos hA _))
      (Real.rpow_pos_of_pos (add_pos hsq_pos (div_pos (by positivity) h2pi)) _)

private lemma sumMass_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (a h : ℝ) (n : ℕ) (k : ℤ) : 0 ≤ sumMass P X a h n k := by
  rw [sumMass_def]; exact measureReal_nonneg

private lemma exp_and_summable_of_renyiDiv_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α a h : ℝ} (hα : 1 < α) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hlat : IsLatticeLaw μ a h)
    (h_div : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
      (quantizedGaussianMeasure a h n₀) < ⊤) :
    (∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ) ∧
      (Summable fun j : ℤ ↦
        (sumMass P X a h n₀ j) ^ α / (quantizedGaussianWeight a h n₀ j) ^ (α - 1)) ∧
      0 < renyiSumA P X a h n₀ α := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure (normalizedSumLaw P X n₀) :=
    isProbabilityMeasure_normalizedSumLaw hX n₀
  have hlat_n₀ := isLatticeLaw_normalizedSumLaw hX h_law hlat hn₀
  have hint_P := integrable_exp_mul_of_renyiDiv_lt_top hα hn₀ h_indep hX h_law hlat h_div
  have hint : ∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ := fun t ↦ by
    rw [← h_law 0]; exact (integrable_map_measure (by fun_prop : Continuous fun x : ℝ ↦
      Real.exp (t * x)).aestronglyMeasurable (hX 0)).mpr (hint_P t)
  have hs : Summable fun j : ℤ ↦
      (sumMass P X a h n₀ j) ^ α / (quantizedGaussianWeight a h n₀ j) ^ (α - 1) := by
    simpa only [sumMass_def] using
      (renyiDiv_lt_top_iff_summable hlat.pos_span hn₀ hlat_n₀ hα).mp h_div
  exact ⟨hint, hs, latticeRenyiSumA_pos_of_summable hlat.pos_span hn₀ hlat_n₀ hα hs⟩

private lemma summable_exp_neg_sq_lattice (a₀ : ℝ) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    Summable fun j : ℤ ↦ Real.exp (-c * (a₀ + (j : ℝ) * δ) ^ 2) := by
  let s : ℝ := Real.sqrt (2 * c)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  refine ((summable_quantizedGaussianWeight (a := s * a₀) (h := s * δ)
    (mul_pos hs_pos hδ) one_pos).mul_left (Real.sqrt (2 * Real.pi) / (s * δ))).congr fun j ↦ ?_
  rw [quantizedGaussianWeight_def, latticeSpanN_one, latticePoint_one, stdGaussianPDF_eq,
    show -((s * a₀ + (j : ℝ) * (s * δ)) ^ 2 / 2) = -c * (a₀ + (j : ℝ) * δ) ^ 2 by
      rw [show s * a₀ + (j : ℝ) * (s * δ) = s * (a₀ + (j : ℝ) * δ) by ring, mul_pow]
      dsimp only [s]; rw [Real.sq_sqrt (by positivity)]; ring]
  field_simp [(mul_pos hs_pos hδ).ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']

/-- Unimodal Gaussian Riemann-sum comparison (`Renyi_CLT.tex` line 1511). -/
private lemma mul_tsum_exp_neg_sq_shift_le (a₀ : ℝ) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    δ * ∑' j : ℤ, Real.exp (-c * (a₀ + (j : ℝ) * δ) ^ 2) ≤
      Real.sqrt (Real.pi / c) + 2 * δ := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-c * x ^ 2)
  let y : ℤ → ℝ := fun j ↦ a₀ + (j : ℝ) * δ
  have hg_int : Integrable g volume := integrable_exp_neg_mul_sq hc
  have hy_mono : ∀ {i j : ℤ}, i ≤ j → y i ≤ y j := fun {i j} hij ↦ by
    have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    dsimp only [y]; nlinarith
  have hy_strict : ∀ {i j : ℤ}, i < j → y i < y j := fun {i j} hij ↦ by
    have : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    dsimp only [y]; nlinarith
  let k₀ : ℤ := ⌊-a₀ / δ⌋
  have hk₀_le : y k₀ ≤ 0 := by
    have := (le_div_iff₀ hδ).mp (Int.floor_le (-a₀ / δ)); dsimp only [y]; linarith
  have hk₀1_gt : 0 < y (k₀ + 1) := by
    have := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (-a₀ / δ))
    dsimp only [y]; push_cast; linarith
  let E : ℤ → Set ℝ := fun j ↦
    if j ≤ k₀ - 1 then Set.Ioc (y j) (y (j + 1))
    else if k₀ + 2 ≤ j then Set.Ioc (y (j - 1)) (y j) else ∅
  have hE_meas : ∀ j : ℤ, MeasurableSet (E j) := fun j ↦ by
    dsimp only [E]; split_ifs <;> simp [measurableSet_Ioc]
  have hE_disj_lt : ∀ {i j : ℤ}, i < j → Disjoint (E i) (E j) := by
    intro i j hij; dsimp only [E]; split_ifs <;> try simp only [disjoint_empty, empty_disjoint]
    · exact Set.disjoint_left.mpr fun x h1 h2 ↦ by
        linarith [h1.2, h2.1, hy_mono (by omega : i + 1 ≤ j)]
    · exact Set.disjoint_left.mpr fun x h1 h2 ↦ by
        linarith [h1.2, h2.1, hy_strict (by omega : i + 1 < j - 1)]
    · omega
    · exact Set.disjoint_left.mpr fun x h1 h2 ↦ by
        linarith [h1.2, h2.1, hy_mono (by omega : i ≤ j - 1)]
  have hE_disj : Pairwise fun i j ↦ Disjoint (E i) (E j) := fun _ _ hij ↦
    (lt_or_gt_of_ne hij).elim hE_disj_lt fun hgt ↦ (hE_disj_lt hgt).symm
  have hterm_out : ∀ j : ℤ, ¬ (j = k₀ ∨ j = k₀ + 1) → δ * g (y j) ≤ ∫ x in E j, g x := by
    intro j hj; by_cases hj1 : j ≤ k₀ - 1
    · have hlen : volume.real (Set.Ioc (y j) (y (j + 1))) = δ := by
        rw [Real.volume_real_Ioc_of_le (hy_mono (by omega))]; dsimp only [y]; push_cast; ring
      rw [show E j = Set.Ioc (y j) (y (j + 1)) by dsimp only [E]; simp [hj1],
        ← show ∫ _ in Set.Ioc (y j) (y (j + 1)), g (y j) = δ * g (y j) by
          rw [setIntegral_const, hlen, smul_eq_mul]]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hg_int.integrableOn measurableSet_Ioc fun x hx ↦ Real.exp_le_exp.mpr ?_
      have hx0 : x ≤ 0 := hx.2.trans ((hy_mono (by omega : j + 1 ≤ k₀)).trans hk₀_le)
      have hsq : x ^ 2 ≤ (y j) ^ 2 := by nlinarith [hx.1, hx0]
      nlinarith [hc, hsq]
    · have hj2 : k₀ + 2 ≤ j := by omega
      have hlen : volume.real (Set.Ioc (y (j - 1)) (y j)) = δ := by
        rw [Real.volume_real_Ioc_of_le (hy_mono (by omega))]; dsimp only [y]; push_cast; ring
      rw [show E j = Set.Ioc (y (j - 1)) (y j) by dsimp only [E]; simp [hj1, hj2],
        ← show ∫ _ in Set.Ioc (y (j - 1)) (y j), g (y j) = δ * g (y j) by
          rw [setIntegral_const, hlen, smul_eq_mul]]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hg_int.integrableOn measurableSet_Ioc fun x hx ↦ Real.exp_le_exp.mpr ?_
      have hx0 : 0 < x :=
        lt_of_lt_of_le hk₀1_gt ((hy_mono (by omega : k₀ + 1 ≤ j - 1)).trans hx.1.le)
      have hsq : x ^ 2 ≤ (y j) ^ 2 := by nlinarith [hx.2, hx0]
      nlinarith [hc, hsq]
  rw [← tsum_mul_left]
  refine ((summable_exp_neg_sq_lattice a₀ hδ hc).mul_left δ).tsum_le_of_sum_le fun s ↦ ?_
  rw [← Finset.sum_filter_add_sum_filter_not s (fun j ↦ j = k₀ ∨ j = k₀ + 1), add_comm]
  refine add_le_add ?_ ?_
  · refine (Finset.sum_le_sum fun j hj ↦ hterm_out j (Finset.mem_filter.mp hj).2).trans ?_
    rw [← integral_biUnion_finset _ (fun j _ ↦ hE_meas j) (hE_disj.set_pairwise _)
      (fun j _ ↦ hg_int.integrableOn), ← integral_gaussian c]
    exact setIntegral_le_integral hg_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  · have hsub : s.filter (fun j ↦ j = k₀ ∨ j = k₀ + 1) ⊆ ({k₀, k₀ + 1} : Finset ℤ) :=
      fun _ hj ↦ by simpa using (Finset.mem_filter.mp hj).2
    refine ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right hδ.le
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (y j)])))).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (({k₀, k₀ + 1} : Finset ℤ).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
    nlinarith

/-- Complex MGF power identity and lattice Fourier series representation of `S_{n₀}`. -/
private lemma complexMGF_pow_eq_latticeSeqFourier {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α β a h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1))
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hlat : IsLatticeLaw μ a h)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (h_div : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
      (quantizedGaussianMeasure a h n₀) < ⊤) (y' : ℝ) :
    let f_seq : ℤ → ℂ := fun j ↦
      ((Real.exp (-y' * latticePoint a h n₀ j) * sumMass P X a h n₀ j : ℝ) : ℂ)
    (Summable fun j : ℤ ↦ ‖f_seq j‖) ∧
      ∀ s : ℝ,
        (complexMGF id μ ((Complex.I * (s : ℂ) - (y' : ℂ)) / (Real.sqrt n₀ : ℂ))) ^ n₀ =
          latticeSeqFourier ((n₀ : ℝ) * a / Real.sqrt n₀) (latticeSpanN h n₀) f_seq s := by
  intro f_seq
  have : IsProbabilityMeasure μ :=
    h_law 0 ▸ (Measure.isProbabilityMeasure_map_iff (hX 0)).mpr inferInstance
  let ν : Measure ℝ := normalizedSumLaw P X n₀
  have : IsProbabilityMeasure ν := isProbabilityMeasure_normalizedSumLaw hX n₀
  let a₀ : ℝ := (n₀ : ℝ) * a / Real.sqrt n₀
  let δ₀ : ℝ := latticeSpanN h n₀
  have hlat_ν : IsLatticeLaw ν a₀ δ₀ := isLatticeLaw_normalizedSumLaw hX h_law hlat hn₀
  have hδ₀_pos : 0 < δ₀ := latticeSpanN_pos hlat.pos_span hn₀
  have hβ_pos : 0 < β := by rw [hβ]; exact div_pos (zero_lt_one.trans hα) (sub_pos.mpr hα)
  have hpi_map : P.map (fun ω (i : Fin n₀) ↦ X i.1 ω) = Measure.pi (fun _ : Fin n₀ ↦ μ) := by
    rw [(h_indep.precomp (@Fin.val_injective n₀)).map_fun_eq_pi_map fun i : Fin n₀ ↦ hX i.1]
    congr 1; funext i; exact h_law i.1
  have hSn_meas : AEMeasurable (normalizedSum X n₀) P := by
    rw [show normalizedSum X n₀ = fun ω ↦ (∑ i ∈ Finset.range n₀, X i ω) / Real.sqrt n₀ from
      funext (normalizedSum_def X n₀)]
    exact (Finset.aemeasurable_fun_sum _ fun i _ ↦ hX i).div_const _
  have hint_sq_ν : Integrable (fun x : ℝ ↦ Real.exp ((1 / (4 * β)) * x ^ 2)) ν := by
    rw [show ν = P.map (normalizedSum X n₀) from normalizedSumLaw_def P X n₀]
    exact (integrable_map_measure (by fun_prop : Continuous fun x : ℝ ↦
      Real.exp ((1 / (4 * β)) * x ^ 2)).aestronglyMeasurable hSn_meas).mpr
      (integrable_exp_mul_sq_normalizedSum_of_renyiDiv_lt_top hα hβ hn₀ h_indep hX h_law hlat
        h_div (by rw [one_div_lt_one_div (by positivity) (by positivity)]; linarith) hn₀)
  have hint_real_ν : Integrable (fun x : ℝ ↦ Real.exp (-y' * x)) ν := by
    refine Integrable.mono' (hint_sq_ν.const_mul (Real.exp (β * y' ^ 2))) (by fun_prop)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (x + 2 * β * y') ^ 2 / (4 * β) := by positivity
    linarith [show β * y' ^ 2 + 1 / (4 * β) * x ^ 2 - -y' * x =
      (x + 2 * β * y') ^ 2 / (4 * β) by field_simp [hβ_pos.ne']; ring]
  let g_lat : ℤ → ℝ := fun j ↦ a₀ + (j : ℝ) * δ₀
  have hinj : Function.Injective g_lat := fun _ _ hk ↦
    Int.cast_injective (mul_right_cancel₀ hδ₀_pos.ne' (add_left_cancel hk))
  have hdisj : Pairwise fun j₁ j₂ ↦ Disjoint ({g_lat j₁} : Set ℝ) ({g_lat j₂} : Set ℝ) :=
    fun _ _ hne ↦ Set.disjoint_singleton.mpr (hinj.ne hne)
  have hf_norm_sum : Summable fun j : ℤ ↦ ‖f_seq j‖ :=
    (MeasureTheory.hasSum_integral_iUnion (fun _ ↦ measurableSet_singleton _) hdisj
      hint_real_ν.integrableOn).summable.congr fun j ↦ by
      rw [MeasureTheory.integral_singleton, smul_eq_mul]; dsimp only [f_seq, g_lat]
      rw [Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (Real.exp_pos _).le (sumMass_nonneg P X a h n₀ j)),
        ← latticePoint_eq_add, ← sumMass_def, mul_comm]
  refine ⟨hf_norm_sum, fun s ↦ ?_⟩
  let w : ℂ := Complex.I * (s : ℂ) - (y' : ℂ)
  let gc : ℝ → ℂ := fun x ↦ Complex.exp (w * (x : ℂ))
  have hgc_int : Integrable gc ν :=
    Integrable.mono' hint_real_ν (by fun_prop) (ae_of_all _ fun x ↦ by
      dsimp only [gc, w]; rw [Complex.norm_exp]; exact (congrArg Real.exp (by simp [sub_mul])).le)
  have hpow_eq : (complexMGF id μ (w / (Real.sqrt n₀ : ℂ))) ^ n₀ = ∫ x : ℝ, gc x ∂ν := by
    let φ : (Fin n₀ → ℝ) → ℂ := fun v ↦ ∏ i : Fin n₀, Complex.exp ((w / (Real.sqrt n₀ : ℂ)) * v i)
    have hcomp : ∀ ω, gc (normalizedSum X n₀ ω) = φ (fun i : Fin n₀ ↦ X i.1 ω) := fun ω ↦ by
      dsimp only [gc, φ]
      rw [normalizedSum_def, ← Fin.sum_univ_eq_sum_range (fun j ↦ X j ω) n₀, ← Complex.exp_sum]
      congr 1; push_cast
      rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [show ν = P.map (normalizedSum X n₀) from normalizedSumLaw_def P X n₀,
      integral_map hSn_meas (by fun_prop : Continuous gc).aestronglyMeasurable]
    simp_rw [hcomp]
    rw [← integral_map (AEMeasurable.of_eval fun i : Fin n₀ ↦ hX i.1)
        (by fun_prop : Continuous φ).aestronglyMeasurable, hpi_map]
    dsimp only [φ]
    rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin n₀) (x : ℝ) ↦
      Complex.exp ((w / (Real.sqrt n₀ : ℂ)) * (x : ℂ))), Finset.prod_const, Finset.card_fin]
    rfl
  rw [hpow_eq]
  have hsum_iUnion := MeasureTheory.integral_iUnion (fun _ ↦ measurableSet_singleton _) hdisj
    hgc_int.integrableOn
  rw [← Set.range_eq_iUnion] at hsum_iUnion
  have hadd := MeasureTheory.integral_add_compl (Set.countable_range g_lat).measurableSet hgc_int
  rw [show ∫ x in (Set.range g_lat)ᶜ, gc x ∂ν = 0 by
    simp [g_lat, Measure.restrict_eq_zero.mpr ((isLatticeLaw_iff _ _ _).mp hlat_ν).2],
    add_zero] at hadd
  rw [← hadd, hsum_iUnion, latticeSeqFourier_def]
  refine tsum_congr fun j ↦ ?_
  rw [MeasureTheory.integral_singleton, Complex.real_smul]; dsimp only [f_seq, gc, w, g_lat]
  rw [← latticePoint_eq_add, ← sumMass_def,
    show (Complex.I * (s : ℂ) - (y' : ℂ)) * (latticePoint a h n₀ j : ℂ) =
      ((-y' * latticePoint a h n₀ j : ℝ) : ℂ) +
        Complex.I * (s : ℂ) * (latticePoint a h n₀ j : ℂ) by push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp]
  push_cast; ring

/-- Unified frequency-integral bound covering Case 1 (`2 < α`, Plancherel + Hölder) and Case 2
(`1 < α ≤ 2`, Hausdorff–Young) in `prop_moderate_large_deviation`. -/
private lemma fourier_moment_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β a h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1))
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {X : ℕ → Ω → ℝ} (hlat : IsLatticeLaw (P.map (X 0)) a h)
    (hs : Summable fun j : ℤ ↦
      (sumMass P X a h n₀ j) ^ α / (quantizedGaussianWeight a h n₀ j) ^ (α - 1))
    (hA_pos : 0 < renyiSumA P X a h n₀ α) (y' : ℝ)
    (hf_sum : Summable fun j : ℤ ↦
      ‖((Real.exp (-y' * latticePoint a h n₀ j) * sumMass P X a h n₀ j : ℝ) : ℂ)‖) :
    let a₀ : ℝ := (n₀ : ℝ) * a / Real.sqrt n₀
    let δ₀ : ℝ := latticeSpanN h n₀
    let r : ℝ := max 2 β
    let f_seq : ℤ → ℂ := fun j ↦
      ((Real.exp (-y' * latticePoint a h n₀ j) * sumMass P X a h n₀ j : ℝ) : ℂ)
    (δ₀ / (2 * Real.pi)) *
        ∫ s in (-Real.pi / δ₀)..(Real.pi / δ₀), ‖latticeSeqFourier a₀ δ₀ f_seq s‖ ^ r ≤
      tailModConstant α β h n₀ (renyiSumA P X a h n₀ α) * Real.exp (r * β * y' ^ 2 / 2) := by
  intro a₀ δ₀ r f_seq
  have hh : 0 < h := hlat.pos_span
  have hδ₀ : 0 < δ₀ := latticeSpanN_pos hh hn₀
  have h2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hβ_pos : 0 < β := by rw [hβ]; exact div_pos hα_pos hα1
  have hf_norm : ∀ j : ℤ, ‖f_seq j‖ =
      Real.exp (-y' * latticePoint a h n₀ j) * sumMass P X a h n₀ j := fun j ↦ by
    dsimp only [f_seq]; rw [Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (sumMass_nonneg P X a h n₀ j))]
  by_cases hα2 : α ≤ 2
  · have hr_eq : r = β := max_eq_right (by rw [hβ, le_div_iff₀ hα1]; linarith)
    have hpq : Real.HolderConjugate α β :=
      Real.holderConjugate_iff.mpr ⟨hα, by rw [hβ]; field_simp [hα_pos.ne', hα1.ne']; ring⟩
    have hhy := hausdorffYoung_latticeSeqFourier_intervalIntegral a₀ hδ₀ hpq hα2 hf_sum
    let K : ℝ := (δ₀ / Real.sqrt (2 * Real.pi)) ^ (α - 1) *
      Real.exp (α ^ 2 * y' ^ 2 / (2 * (α - 1)))
    have hK_pos : 0 < K := mul_pos (Real.rpow_pos_of_pos (div_pos hδ₀ h2pi) _) (Real.exp_pos _)
    have hterm_le : ∀ j : ℤ, ‖f_seq j‖ ^ α ≤
        K * ((sumMass P X a h n₀ j) ^ α / (quantizedGaussianWeight a h n₀ j) ^ (α - 1)) := by
      intro j; let xj := latticePoint a h n₀ j
      have hqj_pos : 0 < quantizedGaussianWeight a h n₀ j := quantizedGaussianWeight_pos hh hn₀ j
      rw [show ‖f_seq j‖ ^ α =
          (Real.exp (-α * y' * xj) * (quantizedGaussianWeight a h n₀ j) ^ (α - 1)) *
            ((sumMass P X a h n₀ j) ^ α / (quantizedGaussianWeight a h n₀ j) ^ (α - 1)) by
        rw [hf_norm j, Real.mul_rpow (Real.exp_pos _).le (sumMass_nonneg P X a h n₀ j),
          ← Real.exp_mul, show -y' * xj * α = -α * y' * xj by ring]
        field_simp [(Real.rpow_pos_of_pos hqj_pos _).ne']]
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg
        (Real.rpow_nonneg (sumMass_nonneg P X a h n₀ j) _) (Real.rpow_pos_of_pos hqj_pos _).le)
      have hq_pow : (quantizedGaussianWeight a h n₀ j) ^ (α - 1) =
          (δ₀ / Real.sqrt (2 * Real.pi)) ^ (α - 1) * Real.exp (-((α - 1) / 2) * xj ^ 2) := by
        rw [quantizedGaussianWeight_def, stdGaussianPDF_eq, ← mul_assoc, ← div_eq_mul_inv,
          Real.mul_rpow (div_pos hδ₀ h2pi).le (Real.exp_pos _).le, ← Real.exp_mul]
        congr 2; ring
      rw [hq_pow, ← mul_assoc, mul_comm (Real.exp _) ((δ₀ / Real.sqrt (2 * Real.pi)) ^ (α - 1)),
        mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (Real.rpow_pos_of_pos (div_pos hδ₀ h2pi) _).le
      have hsq : 0 ≤ ((α - 1) / 2) * (xj + α * y' / (α - 1)) ^ 2 := by positivity
      linarith [show α ^ 2 * y' ^ 2 / (2 * (α - 1)) - (-α * y' * xj + -((α - 1) / 2) * xj ^ 2) =
        ((α - 1) / 2) * (xj + α * y' / (α - 1)) ^ 2 by field_simp [hα1.ne']; ring]
    have hsum_fα : Summable fun j : ℤ ↦ ‖f_seq j‖ ^ α :=
      Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hterm_le (hs.mul_left K)
    have htsum_le : ∑' j : ℤ, ‖f_seq j‖ ^ α ≤ K * renyiSumA P X a h n₀ α :=
      (hsum_fα.tsum_le_tsum hterm_le (hs.mul_left K)).trans_eq
        (by rw [tsum_mul_left, renyiSumA_def])
    rw [hr_eq, tailModConstant_of_le_two hα2]
    refine hhy.trans ((Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      htsum_le (div_nonneg hβ_pos.le hα_pos.le)).trans_eq ?_)
    rw [show β / α = 1 / (α - 1) by rw [hβ]; field_simp [hα_pos.ne', hα1.ne'],
      Real.mul_rpow hK_pos.le hA_pos.le]; dsimp only [K]
    rw [Real.mul_rpow (Real.rpow_pos_of_pos (div_pos hδ₀ h2pi) _).le (Real.exp_pos _).le,
      ← Real.rpow_mul (div_pos hδ₀ h2pi).le, mul_one_div_cancel hα1.ne', Real.rpow_one,
      ← Real.exp_mul, show α ^ 2 * y' ^ 2 / (2 * (α - 1)) * (1 / (α - 1)) = β * β * y' ^ 2 / 2 by
        rw [hβ]; field_simp [hα1.ne']]
    ring
  · have hα_gt2 : 2 < α := lt_of_not_ge hα2
    have hα2_pos : 0 < α - 2 := sub_pos.mpr hα_gt2
    have hr_eq : r = 2 := max_eq_left (by rw [hβ, div_lt_iff₀ hα1]; linarith : β < 2).le
    have hplanch : (δ₀ / (2 * Real.pi)) *
        ∫ s in (-Real.pi / δ₀)..(Real.pi / δ₀), ‖latticeSeqFourier a₀ δ₀ f_seq s‖ ^ (2 : ℝ) =
        ∑' j : ℤ, ‖f_seq j‖ ^ 2 := by
      simpa only [Real.rpow_two] using
        tsum_norm_sq_eq_latticeSeqFourier_intervalIntegral a₀ hδ₀ hf_sum
    have hpq : Real.HolderConjugate (α / (α - 2)) (α / 2) :=
      Real.holderConjugate_iff.mpr ⟨(one_lt_div hα2_pos).mpr (by linarith),
        by field_simp [hα_pos.ne', hα2_pos.ne']; ring⟩
    let u : ℤ → ℝ := fun j ↦
      Real.exp (-2 * y' * latticePoint a h n₀ j) * (quantizedGaussianWeight a h n₀ j) ^ (2 / β)
    let v : ℤ → ℝ := fun j ↦
      (sumMass P X a h n₀ j) ^ 2 / (quantizedGaussianWeight a h n₀ j) ^ (2 / β)
    have hu_nn : ∀ j : ℤ, 0 ≤ u j := fun j ↦
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (quantizedGaussianWeight_pos hh hn₀ j).le _)
    have hv_nn : ∀ j : ℤ, 0 ≤ v j := fun j ↦
      div_nonneg (sq_nonneg _) (Real.rpow_pos_of_pos (quantizedGaussianWeight_pos hh hn₀ j) _).le
    have huv_eq : ∀ j : ℤ, ‖f_seq j‖ ^ 2 = u j * v j := fun j ↦ by
      have hqj_pos : 0 < quantizedGaussianWeight a h n₀ j := quantizedGaussianWeight_pos hh hn₀ j
      rw [hf_norm j, mul_pow, ← Real.exp_nat_mul]; dsimp only [u, v]
      rw [show ((2 : ℕ) : ℝ) * (-y' * latticePoint a h n₀ j) =
        -2 * y' * latticePoint a h n₀ j by push_cast; ring]
      field_simp [(Real.rpow_pos_of_pos hqj_pos _).ne']
    have hv_pow : ∀ j : ℤ, v j ^ (α / 2) =
        (sumMass P X a h n₀ j) ^ α / (quantizedGaussianWeight a h n₀ j) ^ (α - 1) := fun j ↦ by
      have hqj_pos : 0 < quantizedGaussianWeight a h n₀ j := quantizedGaussianWeight_pos hh hn₀ j
      dsimp only [v]; rw [Real.div_rpow (sq_nonneg _) (Real.rpow_pos_of_pos hqj_pos _).le,
        ← Real.rpow_natCast (sumMass P X a h n₀ j) 2,
        ← Real.rpow_mul (sumMass_nonneg P X a h n₀ j), ← Real.rpow_mul hqj_pos.le]
      congr 2; · push_cast; ring
      · rw [hβ]; field_simp [hα_pos.ne', hα1.ne']
    have hv_sum : Summable fun j : ℤ ↦ v j ^ (α / 2) := hs.congr fun j ↦ (hv_pow j).symm
    let c : ℝ := α / (β * (α - 2))
    have hc_pos : 0 < c := div_pos hα_pos (mul_pos hβ_pos hα2_pos)
    have hexp_const : 2 * α / (β * (α - 2)) = α / (α - 2) + 1 := by
      rw [hβ]; field_simp [hα_pos.ne', hα1.ne', hα2_pos.ne']; ring
    have hu_pow : ∀ j : ℤ, u j ^ (α / (α - 2)) =
        (δ₀ / Real.sqrt (2 * Real.pi)) ^ (α / (α - 2)) * (δ₀ / Real.sqrt (2 * Real.pi)) *
          Real.exp (α * β * y' ^ 2 / (α - 2)) *
          Real.exp (-c * ((a₀ + β * y') + (j : ℝ) * δ₀) ^ 2) := fun j ↦ by
      let xj := latticePoint a h n₀ j; dsimp only [u]
      rw [Real.mul_rpow (Real.exp_pos _).le
          (Real.rpow_nonneg (quantizedGaussianWeight_pos hh hn₀ j).le _),
        ← Real.exp_mul, ← Real.rpow_mul (quantizedGaussianWeight_pos hh hn₀ j).le,
        div_mul_div_comm, quantizedGaussianWeight_def, stdGaussianPDF_eq, ← mul_assoc,
        ← div_eq_mul_inv, Real.mul_rpow (div_pos hδ₀ h2pi).le (Real.exp_pos _).le,
        ← Real.exp_mul, hexp_const, Real.rpow_add (div_pos hδ₀ h2pi), Real.rpow_one,
        show (a₀ + β * y') + (j : ℝ) * δ₀ = xj + β * y' by
          dsimp only [xj]; rw [latticePoint_eq_add]; ring]
      have hexp_prod : Real.exp (-2 * y' * xj * (α / (α - 2))) *
          Real.exp (-(xj ^ 2 / 2) * (α / (α - 2) + 1)) =
          Real.exp (α * β * y' ^ 2 / (α - 2)) * Real.exp (-c * (xj + β * y') ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; dsimp only [c]; rw [← hexp_const]; field_simp [hβ_pos.ne', hα2_pos.ne']; ring
      rw [mul_left_comm (Real.exp _), hexp_prod]; ring
    have hu_sum : Summable fun j : ℤ ↦ u j ^ (α / (α - 2)) := by
      simp_rw [hu_pow]; exact (summable_exp_neg_sq_lattice (a₀ + β * y') hδ₀ hc_pos).mul_left _
    have hhold := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hpq hu_nn hv_nn hu_sum hv_sum
    let B : ℝ := Real.sqrt (β * (α - 2) / (2 * α)) + 2 * δ₀ / Real.sqrt (2 * Real.pi)
    have hB_pos : 0 < B := by dsimp only [B]; positivity
    have hu_tsum_le : ∑' j : ℤ, u j ^ (α / (α - 2)) ≤
        (δ₀ / Real.sqrt (2 * Real.pi)) ^ (α / (α - 2)) * B *
          Real.exp (α * β * y' ^ 2 / (α - 2)) := by
      simp_rw [hu_pow]; rw [tsum_mul_left]
      have hgauss := mul_tsum_exp_neg_sq_shift_le (a₀ + β * y') hδ₀ hc_pos
      have hscale : (δ₀ / Real.sqrt (2 * Real.pi)) *
          ∑' j : ℤ, Real.exp (-c * ((a₀ + β * y') + (j : ℝ) * δ₀) ^ 2) ≤ B := by
        have h2 : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (Real.pi / c) + 2 * δ₀) = B := by
          dsimp only [B]; rw [mul_add, ← div_eq_inv_mul, ← div_eq_inv_mul,
            ← Real.sqrt_div (by positivity : 0 ≤ Real.pi / c)]
          congr 2; dsimp only [c]; field_simp [Real.pi_pos.ne', hα_pos.ne', hβ_pos.ne', hα2_pos.ne']
        rw [show (δ₀ / Real.sqrt (2 * Real.pi)) *
            ∑' j : ℤ, Real.exp (-c * ((a₀ + β * y') + (j : ℝ) * δ₀) ^ 2) =
            (Real.sqrt (2 * Real.pi))⁻¹ *
              (δ₀ * ∑' j : ℤ, Real.exp (-c * ((a₀ + β * y') + (j : ℝ) * δ₀) ^ 2)) by ring, ← h2]
        exact mul_le_mul_of_nonneg_left hgauss (inv_nonneg.mpr h2pi.le)
      have hmul := mul_le_mul_of_nonneg_left hscale
        (mul_nonneg (Real.rpow_pos_of_pos (div_pos hδ₀ h2pi) (α / (α - 2))).le
          (Real.exp_pos (α * β * y' ^ 2 / (α - 2))).le)
      linarith
    rw [hr_eq, hplanch, tailModConstant_of_two_lt hα_gt2]; simp_rw [huv_eq]; refine hhold.trans ?_
    simp_rw [hv_pow]; rw [← renyiSumA_def, one_div_div α 2]
    refine (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (tsum_nonneg fun j ↦ Real.rpow_nonneg (hu_nn j) _)
        hu_tsum_le (by positivity : 0 ≤ 1 / (α / (α - 2))))
      (Real.rpow_pos_of_pos hA_pos _).le).trans_eq ?_
    rw [one_div_div α (α - 2),
      Real.mul_rpow (mul_pos (Real.rpow_pos_of_pos (div_pos hδ₀ h2pi) _) hB_pos).le
        (Real.exp_pos _).le,
      Real.mul_rpow (Real.rpow_pos_of_pos (div_pos hδ₀ h2pi) _).le hB_pos.le,
      ← Real.rpow_mul (div_pos hδ₀ h2pi).le,
      div_mul_div_cancel₀ hα2_pos.ne', div_self hα_pos.ne', Real.rpow_one, ← Real.exp_mul,
      show α * β * y' ^ 2 / (α - 2) * ((α - 2) / α) = 2 * β * y' ^ 2 / 2 by
        field_simp [hα_pos.ne', hα2_pos.ne']]
    dsimp only [B]; ring

/-! ### 3. Moderate and Large Deviation Estimates (`prop:moderate-large deviation`,
`coro:large deviation`) -/

/-- **Moderate-and-large deviation estimate (`prop:moderate-large deviation`)**:
if `1 < α`, `β = α / (α - 1)`, `1 ≤ n₀`, and i.i.d. lattice random variables `X` with law `μ`
supported on `a + ℤ * h` satisfy `D_α(S_{n₀} ‖ Z_{n₀}) < ∞`, then for every integer `n` with
`max 2 β * n₀ ≤ n` and every `k : ℤ`,
`p_{n,k} ≤ C * exp(-x_{n,k}^2 / (2β)) * ψ(x_{n,k} / (β √n)) ^ (n - max 2 β * n₀)`. -/
theorem prop_moderate_large_deviation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β a h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1)) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hlat : IsLatticeLaw μ a h)
    (h_div : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
      (quantizedGaussianMeasure a h n₀) < ⊤)
    {n : ℕ} (hn : max 2 β * (n₀ : ℝ) ≤ (n : ℝ)) (k : ℤ) :
    sumMass P X a h n k ≤
      tailModConstant α β h n₀ (renyiSumA P X a h n₀ α) *
        Real.exp (-(latticePoint a h n k) ^ 2 / (2 * β)) *
        (mgf id μ (latticePoint a h n k / (β * Real.sqrt n)) *
          Real.exp (-β * (latticePoint a h n k / (β * Real.sqrt n)) ^ 2 / 2)) ^
          ((n : ℝ) - max 2 β * (n₀ : ℝ)) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure μ :=
    h_law 0 ▸ (Measure.isProbabilityMeasure_map_iff (hX 0)).mpr inferInstance
  obtain ⟨hint, hs, hA_pos⟩ :=
    exp_and_summable_of_renyiDiv_lt_top hα hn₀ h_indep hX h_law hlat h_div
  have hh : 0 < h := hlat.pos_span
  have hβ_pos : 0 < β := by rw [hβ]; exact div_pos (zero_lt_one.trans hα) (sub_pos.mpr hα)
  let r : ℝ := max 2 β
  have hr_pos : 0 < r := lt_of_lt_of_le two_pos (le_max_left 2 β)
  have hn1 : 1 ≤ n := by
    have hn₀_r : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by nlinarith [le_max_left 2 β]
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (n : ℝ))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqn₀_pos : 0 < Real.sqrt n₀ := Real.sqrt_pos.mpr hn₀_pos
  let xnk : ℝ := latticePoint a h n k
  let y : ℝ := -xnk / β
  let t₀ : ℝ := xnk / (β * Real.sqrt n)
  have hy_div : -y / Real.sqrt n = t₀ := by
    dsimp only [y, t₀]; field_simp [hβ_pos.ne', hsqn_pos.ne']
  let δn : ℝ := latticeSpanN h n
  let δ₀ : ℝ := latticeSpanN h n₀
  have hδn_pos : 0 < δn := latticeSpanN_pos hh hn1
  have hle_int_n : -Real.pi / δn ≤ Real.pi / δn :=
    div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hδn_pos.le
  have hmass_le1 : sumMass P X a h n k ≤
      Real.exp (y * xnk) * (δn / (2 * Real.pi)) *
        ∫ u in (-Real.pi / δn)..(Real.pi / δn),
          ‖complexMGF id μ ((Complex.I * (u : ℂ) - (y : ℂ)) / (Real.sqrt n : ℂ))‖ ^ n := by
    have hnorm := congrArg norm
      (sumMass_eq_shifted_fourier_integral h_indep hX h_law hlat hint hn1 k y)
    rw [Complex.norm_real, Real.norm_of_nonneg (sumMass_nonneg P X a h n k), norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (div_nonneg hδn_pos.le (by positivity))] at hnorm
    rw [hnorm]; refine mul_le_mul_of_nonneg_left
      ((intervalIntegral.norm_integral_le_integral_norm hle_int_n).trans_eq ?_)
      (mul_nonneg (Real.exp_pos _).le (div_nonneg hδn_pos.le (by positivity)))
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [norm_mul, show -Complex.I * (u : ℂ) * (xnk : ℂ) = ((-u * xnk : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow]
  have hsub_nn : 0 ≤ (n : ℝ) - r * (n₀ : ℝ) := sub_nonneg.mpr hn
  have hmgf_pos : 0 < mgf id μ t₀ := mgf_pos' (NeZero.ne μ) (hint t₀)
  let Φ : ℝ → ℝ := fun u ↦ ‖complexMGF id μ ((Complex.I * (u : ℂ) - (y : ℂ)) / (Real.sqrt n : ℂ))‖
  have hΦ_cont : Continuous Φ :=
    ((differentiable_complexMGF_id hint).continuous.comp (by fun_prop)).norm
  have hΦ_split : ∀ u : ℝ,
      Φ u ^ n ≤ (mgf id μ t₀) ^ ((n : ℝ) - r * (n₀ : ℝ)) * ((Φ u ^ n₀) ^ r) := fun u ↦ by
    have hΦ_le : Φ u ≤ mgf id μ t₀ := by
      dsimp only [Φ]
      rw [show (Complex.I * (u : ℂ) - (y : ℂ)) / (Real.sqrt n : ℂ) =
        (t₀ : ℂ) + ((u / Real.sqrt n : ℝ) : ℂ) * Complex.I by rw [← hy_div]; push_cast; ring]
      simpa using norm_complexMGF_le_mgf (X := id) (μ := μ)
        (z := (t₀ : ℂ) + ((u / Real.sqrt n : ℝ) : ℂ) * Complex.I)
    rcases eq_or_lt_of_le (show 0 ≤ Φ u from norm_nonneg _) with h0 | hpos
    · rw [← h0, zero_pow (by omega : n ≠ 0), zero_pow (by omega : n₀ ≠ 0),
        Real.zero_rpow hr_pos.ne', mul_zero]
    · rw [show Φ u ^ n = Φ u ^ ((n : ℝ) - r * (n₀ : ℝ)) * ((Φ u ^ n₀) ^ r) by
        rw [← Real.rpow_natCast (Φ u) n, ← Real.rpow_natCast (Φ u) n₀,
          ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]; congr 1; ring]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le hΦ_le hsub_nn)
        (Real.rpow_nonneg (pow_nonneg hpos.le n₀) r)
  have hint2 : IntervalIntegrable
      (fun u ↦ (mgf id μ t₀) ^ ((n : ℝ) - r * (n₀ : ℝ)) * ((Φ u ^ n₀) ^ r))
      volume (-Real.pi / δn) (Real.pi / δn) :=
    (((hΦ_cont.pow n₀).rpow_const fun _ ↦ Or.inr hr_pos.le).const_mul _).intervalIntegrable _ _
  have hmass_le2 : sumMass P X a h n k ≤
      Real.exp (y * xnk) * (mgf id μ t₀) ^ ((n : ℝ) - r * (n₀ : ℝ)) *
        ((δn / (2 * Real.pi)) * ∫ u in (-Real.pi / δn)..(Real.pi / δn), (Φ u ^ n₀) ^ r) := by
    have hmono := intervalIntegral.integral_mono_on hle_int_n
      ((hΦ_cont.pow n).intervalIntegrable _ _) hint2 fun u _ ↦ hΦ_split u
    rw [intervalIntegral.integral_const_mul] at hmono
    refine hmass_le1.trans ((mul_le_mul_of_nonneg_left hmono
      (mul_nonneg (Real.exp_pos _).le (div_nonneg hδn_pos.le (by positivity)))).trans_eq ?_)
    ring
  let scale : ℝ := Real.sqrt n / Real.sqrt n₀
  have hscale_pos : 0 < scale := div_pos hsqn_pos hsqn₀_pos
  let y' : ℝ := y * (Real.sqrt n₀ / Real.sqrt n)
  let a₀ : ℝ := (n₀ : ℝ) * a / Real.sqrt n₀
  let f_seq : ℤ → ℂ := fun j ↦
    ((Real.exp (-y' * latticePoint a h n₀ j) * sumMass P X a h n₀ j : ℝ) : ℂ)
  obtain ⟨hf_sum, hf_eq⟩ :=
    complexMGF_pow_eq_latticeSeqFourier hα hβ h_indep hX h_law hlat hn₀ h_div y'
  have hchange : (δn / (2 * Real.pi)) *
      (∫ u in (-Real.pi / δn)..(Real.pi / δn), (Φ u ^ n₀) ^ r) =
      (δ₀ / (2 * Real.pi)) *
        ∫ s in (-Real.pi / δ₀)..(Real.pi / δ₀), ‖latticeSeqFourier a₀ δ₀ f_seq s‖ ^ r := by
    have hcomp := intervalIntegral.integral_comp_mul_left (fun u ↦ (Φ u ^ n₀) ^ r)
      hscale_pos.ne' (a := -Real.pi / δ₀) (b := Real.pi / δ₀)
    simp only [smul_eq_mul] at hcomp
    have ha_lim : scale * (-Real.pi / δ₀) = -Real.pi / δn := by
      dsimp only [scale, δ₀, δn]; rw [latticeSpanN_def, latticeSpanN_def]
      field_simp [hh.ne', hsqn_pos.ne', hsqn₀_pos.ne']
    have hb_lim : scale * (Real.pi / δ₀) = Real.pi / δn := by
      dsimp only [scale, δ₀, δn]; rw [latticeSpanN_def, latticeSpanN_def]
      field_simp [hh.ne', hsqn_pos.ne', hsqn₀_pos.ne']
    rw [ha_lim, hb_lim] at hcomp
    rw [show ∫ u in (-Real.pi / δn)..(Real.pi / δn), (Φ u ^ n₀) ^ r =
        scale * ∫ s in (-Real.pi / δ₀)..(Real.pi / δ₀), (Φ (scale * s) ^ n₀) ^ r by
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hscale_pos.ne', one_mul],
      ← mul_assoc, show (δn / (2 * Real.pi)) * scale = δ₀ / (2 * Real.pi) by
        dsimp only [scale, δ₀, δn]; rw [latticeSpanN_def, latticeSpanN_def]
        field_simp [hsqn_pos.ne', hsqn₀_pos.ne']]
    congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_; dsimp only [Φ]
    rw [show (Complex.I * ((scale * s : ℝ) : ℂ) - (y : ℂ)) / (Real.sqrt n : ℂ) =
        (Complex.I * (s : ℂ) - (y' : ℂ)) / (Real.sqrt n₀ : ℂ) by
      dsimp only [scale, y']; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hsqn_pos.ne',
        Complex.ofReal_ne_zero.mpr hsqn₀_pos.ne'], ← norm_pow, hf_eq s]
  have hfour := fourier_moment_bound hα hβ hn₀ (h_law 0 ▸ hlat) hs hA_pos y' hf_sum
  rw [hchange] at hmass_le2
  refine (hmass_le2.trans (mul_le_mul_of_nonneg_left hfour
    (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hmgf_pos _).le))).trans_eq ?_
  let ψ_t₀ : ℝ := mgf id μ t₀ * Real.exp (-β * t₀ ^ 2 / 2)
  have hmgf_rewrite : (mgf id μ t₀) ^ ((n : ℝ) - r * (n₀ : ℝ)) =
      ψ_t₀ ^ ((n : ℝ) - r * (n₀ : ℝ)) * Real.exp (((n : ℝ) - r * (n₀ : ℝ)) * β * t₀ ^ 2 / 2) := by
    rw [show mgf id μ t₀ = ψ_t₀ * Real.exp (β * t₀ ^ 2 / 2) by
      dsimp only [ψ_t₀]; rw [mul_assoc, ← Real.exp_add,
        show -β * t₀ ^ 2 / 2 + β * t₀ ^ 2 / 2 = 0 by ring, Real.exp_zero, mul_one],
      Real.mul_rpow (mul_pos hmgf_pos (Real.exp_pos _)).le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; ring
  have hexp_combine : Real.exp (y * xnk) * Real.exp (((n : ℝ) - r * (n₀ : ℝ)) * β * t₀ ^ 2 / 2) *
      Real.exp (r * β * y' ^ 2 / 2) = Real.exp (-xnk ^ 2 / (2 * β)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [y, t₀, y']
    field_simp [hβ_pos.ne', hsqn_pos.ne']
    rw [Real.sq_sqrt hn_pos.le, Real.sq_sqrt hn₀_pos.le]; ring
  rw [hmgf_rewrite, ← hexp_combine]; ring

/-- **Large-deviation upper bound (`coro:large deviation`)**:
under `1 < α`, `β = α / (α - 1)`, `1 ≤ n₀`, i.i.d. `X` with lattice law `μ` on `a + ℤ * h`,
and `D_α(S_{n₀} ‖ Z_{n₀}) < ∞`, there exist `x₀ > 0` and `ρ ∈ (0, 1)` such that for all
sufficiently large `n` and all `k : ℤ` with `x₀ * √n ≤ |x_{n,k}|`,
`p_{n,k} ≤ ρ ^ n * exp(-x_{n,k}^2 / (2β)) * ψ(x_{n,k} / (β √n)) ^ (n / 2)`. -/
theorem coro_large_deviation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β a h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1)) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hlat : IsLatticeLaw μ a h)
    (h_div : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
      (quantizedGaussianMeasure a h n₀) < ⊤) :
    ∃ x₀ > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ,
      x₀ * Real.sqrt n ≤ |latticePoint a h n k| →
        sumMass P X a h n k ≤
          ρ ^ n * Real.exp (-(latticePoint a h n k) ^ 2 / (2 * β)) *
            (mgf id μ (latticePoint a h n k / (β * Real.sqrt n)) *
              Real.exp (-β * (latticePoint a h n k / (β * Real.sqrt n)) ^ 2 / 2)) ^
              ((n : ℝ) / 2) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure μ :=
    h_law 0 ▸ (Measure.isProbabilityMeasure_map_iff (hX 0)).mpr inferInstance
  obtain ⟨hint, _, hA_pos⟩ := exp_and_summable_of_renyiDiv_lt_top hα hn₀ h_indep hX h_law hlat h_div
  have hβ_pos : 0 < β := by rw [hβ]; exact div_pos (zero_lt_one.trans hα) (sub_pos.mpr hα)
  let ψ : ℝ → ℝ := fun t ↦ mgf id μ t * Real.exp (-β * t ^ 2 / 2)
  have hψ_lim : Tendsto ψ (cocompact ℝ) (𝓝 0) :=
    ((prop_subGaussian_large_t hα hβ hn₀ h_indep hX h_law hlat h_div).2).congr fun t ↦ by
      dsimp only [ψ]; rw [← h_law 0, mgf_id_map (hX 0)]
  rw [cocompact_eq_atBot_atTop, tendsto_sup] at hψ_lim
  obtain ⟨R₁, hR₁⟩ := eventually_atBot.mp
    (hψ_lim.1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp
    (hψ_lim.2.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  let t₀ : ℝ := max 1 (max (-R₁) R₂)
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hψ_le_quarter : ∀ t : ℝ, t₀ ≤ |t| → ψ t ≤ 1 / 4 := fun t ht ↦ by
    rcases le_total 0 t with ht_nn | ht_np
    · rw [abs_of_nonneg ht_nn] at ht
      exact (hR₂ t (((le_max_right (-R₁) R₂).trans (le_max_right 1 _)).trans ht)).le
    · rw [abs_of_nonpos ht_np] at ht
      have hle : -R₁ ≤ -t := ((le_max_left (-R₁) R₂).trans (le_max_right 1 _)).trans ht
      exact (hR₁ t (by linarith)).le
  let x₀ : ℝ := β * t₀
  refine ⟨x₀, mul_pos hβ_pos ht₀_pos, 3 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
  let nβ : ℝ := max 2 β * (n₀ : ℝ)
  let C : ℝ := tailModConstant α β h n₀ (renyiSumA P X a h n₀ α)
  have hC_pos : 0 < C := tailModConstant_pos hα hβ hlat.pos_span hn₀ hA_pos
  have hgeom_lim : Tendsto (fun n : ℕ ↦ C * (4 : ℝ) ^ nβ * (2 / 3 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num :
      (2 / 3 : ℝ) < 1)).const_mul (C * (4 : ℝ) ^ nβ)
  filter_upwards [eventually_ge_atTop (Nat.ceil (2 * nβ) + 1),
    hgeom_lim.eventually (Iio_mem_nhds zero_lt_one)] with n hn_ceil hn_geom k hk
  have hnβ_pos : 0 < nβ := mul_pos (lt_of_lt_of_le two_pos (le_max_left 2 β)) (Nat.cast_pos.mpr hn₀)
  have hn_2nβ : 2 * nβ ≤ (n : ℝ) := by
    have h2 : (Nat.ceil (2 * nβ) : ℝ) < (n : ℝ) := by exact_mod_cast hn_ceil
    linarith [Nat.le_ceil (2 * nβ)]
  have hn_pos : (0 : ℝ) < n := by linarith
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  let t : ℝ := latticePoint a h n k / (β * Real.sqrt n)
  have ht_ge : t₀ ≤ |t| := by
    dsimp only [t]
    rw [abs_div, abs_of_pos (mul_pos hβ_pos hsqn_pos), le_div_iff₀ (mul_pos hβ_pos hsqn_pos)]
    linarith [show x₀ * Real.sqrt n = t₀ * (β * Real.sqrt n) by dsimp only [x₀]; ring]
  have hψ_pos : 0 < ψ t := mul_pos (mgf_pos' (NeZero.ne μ) (hint t)) (Real.exp_pos _)
  have hC_decay : C * (1 / 4 : ℝ) ^ ((n : ℝ) / 2 - nβ) ≤ (3 / 4 : ℝ) ^ n := by
    rw [show (1 / 4 : ℝ) ^ ((n : ℝ) / 2 - nβ) = (4 : ℝ) ^ nβ * (1 / 2 : ℝ) ^ n by
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 4),
          show (1 / 4 : ℝ) ^ (-nβ) = ((4 : ℝ)⁻¹) ^ (-nβ) by norm_num,
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
          neg_neg, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
          ← Real.rpow_natCast (1 / 2 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
          show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by push_cast; ring,
          Real.rpow_natCast, mul_comm],
      show C * ((4 : ℝ) ^ nβ * (1 / 2 : ℝ) ^ n) =
        (C * (4 : ℝ) ^ nβ * (2 / 3 : ℝ) ^ n) * (3 / 4 : ℝ) ^ n by
        rw [mul_assoc (C * (4 : ℝ) ^ nβ), ← mul_pow]; ring_nf]
    exact mul_le_of_le_one_left (pow_nonneg (by norm_num) n) hn_geom.le
  refine (prop_moderate_large_deviation hα hβ hn₀ h_indep hX h_law hlat h_div
    (by linarith) k).trans ?_
  change C * Real.exp (-(latticePoint a h n k) ^ 2 / (2 * β)) * ψ t ^ ((n : ℝ) - nβ) ≤
    (3 / 4 : ℝ) ^ n * Real.exp (-(latticePoint a h n k) ^ 2 / (2 * β)) * ψ t ^ ((n : ℝ) / 2)
  rw [show ψ t ^ ((n : ℝ) - nβ) = ψ t ^ ((n : ℝ) / 2 - nβ) * ψ t ^ ((n : ℝ) / 2) by
    rw [← Real.rpow_add hψ_pos]; congr 1; ring]
  have hpow_le : ψ t ^ ((n : ℝ) / 2 - nβ) ≤ (1 / 4 : ℝ) ^ ((n : ℝ) / 2 - nβ) :=
    Real.rpow_le_rpow hψ_pos.le (hψ_le_quarter t ht_ge) (by linarith)
  have hbd := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hpow_le hC_pos.le).trans hC_decay)
    (mul_nonneg (Real.exp_pos (-(latticePoint a h n k) ^ 2 / (2 * β))).le
      (Real.rpow_pos_of_pos hψ_pos ((n : ℝ) / 2)).le)
  linarith

end Papers.arxiv_2608_16144
