module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asger Waagepetersen, Asbjørn Risom, Niels
   Richard Hansen, Anton Rask Lundborg, "Outcome-adapted Automatic Debiased Machine Learning",
   arXiv:2607.03351 (v1), https://arxiv.org/abs/2607.03351v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03351.UniformNotations
public import Papers.arxiv_2607_03351.UniformWLLN
public import PaperLib.Probability.Cdf.QuantileConvergence

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.KatzPetrov
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Uniform Central Limit Theorem, Slutsky Theorems, and Quantile Coverage

This module formalizes the uniform central limit theorem (via Katz–Petrov Berry–Esseen bounds),
uniform Slutsky theorems, and uniform standard normal quantile coverage (Shah–Peters 2020) used in
Appendix A.3 of *Outcome-adapted Automatic Debiased Machine Learning* (`arXiv:2607.03351v1`), all
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_03351.tendstoInDistGaussianUnifOn_finset_sum_of_rpow_bound`,
  `Papers.arxiv_2607_03351.tendstoInDistGaussianUnifOn_finset_avg_of_const_var`,
  `Papers.arxiv_2607_03351.tendstoInDistGaussianUnifIdx_finset_avg`: uniform central limit
  theorem for $(2+\delta)$-moment arrays ($\delta > 0$) via Katz–Petrov Berry–Esseen bounds.
- `Papers.arxiv_2607_03351.tendstoInDistGaussianUnifOn_add`,
  `Papers.arxiv_2607_03351.tendstoInDistGaussianUnifOn_div_of_tendsto_one`,
  `Papers.arxiv_2607_03351.tendstoInDistGaussianUnifOn_mul_of_tendsto_one`,
  `Papers.arxiv_2607_03351.tendstoInDistGaussianUnifDep_add`,
  `Papers.arxiv_2607_03351.tendstoInDistGaussianUnifDep_div_of_tendsto_one`,
  `Papers.arxiv_2607_03351.tendsto_unif_gaussian_quantile_coverage_on`,
  `Papers.arxiv_2607_03351.tendsto_unif_gaussian_quantile_coverage_dep`: uniform Slutsky
  theorems and uniform standard normal quantile coverage.

## Source correspondence

- Uniform CLT, Uniform Slutsky, and quantile coverage (used in Appendix A.3):
  `tendstoInDistGaussianUnifOn_finset_avg_of_const_var`,
  `tendstoInDistGaussianUnifOn_add`, `tendstoInDistGaussianUnifOn_div_of_tendsto_one`,
  `tendsto_unif_gaussian_quantile_coverage_on`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal Topology

namespace Papers.arxiv_2607_03351

/-! ### 7. Uniform Central Limit Theorem (Shah–Peters 2020) -/

section UniformCLT

private lemma abs_rpow_two_add_min_le {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |x| ^ (2 + min δ 1) ≤ 1 + |x| ^ (2 + δ) := by
  have hz : 0 ≤ 2 + min δ 1 := by linarith [lt_min hδ zero_lt_one]
  rcases le_or_gt |x| 1 with hle | hgt
  · have hr1 := Real.rpow_le_one (abs_nonneg x) hle hz
    linarith [Real.rpow_nonneg (abs_nonneg x) (2 + δ)]
  · have hr2 := Real.rpow_le_rpow_of_exponent_le (y := 2 + min δ 1) (z := 2 + δ)
      hgt.le (by linarith [min_le_left δ 1])
    linarith

private lemma bddAbove_range_abs_measureReal_sub_cdf {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ) :
    BddAbove (Set.range fun t : ℝ ↦ |P.real {ω | f ω ≤ t} - cdf (gaussianReal 0 1) t|) :=
  ⟨1, by
    rintro _ ⟨t, rfl⟩
    exact abs_sub_le_iff.mpr
      ⟨by linarith [measureReal_le_one (μ := P) (s := {ω | f ω ≤ t}),
          cdf_nonneg (gaussianReal 0 1) t],
       by linarith [cdf_le_one (gaussianReal 0 1) t,
          measureReal_nonneg (μ := P) (s := {ω | f ω ≤ t})]⟩⟩

/-- Uniform central limit theorem (non-i.i.d. standardized sum form) for independent mean-zero
arrays with uniformly bounded $(2+\delta)$-th moment ($\delta > 0$) and variance bounded away from
zero, proved via the Katz–Petrov Berry–Esseen inequality. -/
theorem tendstoInDistGaussianUnifOn_finset_sum_of_rpow_bound {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {ι : Type*} {S : Set ι} {P : (n : ℕ) → ι → Measure (Ω n)}
    (hprob : ∀ n, ∀ θ ∈ S, IsProbabilityMeasure (P n θ))
    {κ : ℕ → Type*} {I₂ : (n : ℕ) → Finset (κ n)}
    (hI : Tendsto (fun n ↦ (I₂ n).card) atTop atTop)
    {W : (n : ℕ) → ι → κ n → Ω n → ℝ}
    (hW : ∀ n, ∀ θ ∈ S, ∀ i ∈ I₂ n, AEMeasurable (W n θ i) (P n θ))
    (hind : ∀ n, ∀ θ ∈ S, iIndepFun ((I₂ n).restrict (W n θ)) (P n θ))
    (hmean : ∀ n, ∀ θ ∈ S, ∀ i ∈ I₂ n, ∫ ω, W n θ i ω ∂(P n θ) = 0)
    {δ c M : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (hint : ∀ n, ∀ θ ∈ S, ∀ i ∈ I₂ n, Integrable (fun ω ↦ |W n θ i ω| ^ (2 + δ)) (P n θ))
    (hvar_lb : ∀ n, ∀ θ ∈ S, ∀ i ∈ I₂ n, c ≤ ∫ ω, W n θ i ω ^ 2 ∂(P n θ))
    (hM : ∀ n, ∀ θ ∈ S, ∀ i ∈ I₂ n, ∫ ω, |W n θ i ω| ^ (2 + δ) ∂(P n θ) ≤ M) :
    TendstoInDistGaussianUnifOn S P
      (fun n θ ω ↦
        (√(∑ i ∈ I₂ n, ∫ ω', W n θ i ω' ^ 2 ∂(P n θ)))⁻¹ * ∑ i ∈ I₂ n, W n θ i ω) := by
  rw [tendstoInDistGaussianUnifOn_iff hprob]
  intro ε hε
  let δ' : ℝ := min δ 1
  have hδ'0 : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'1 : δ' ≤ 1 := min_le_right δ 1
  let M' : ℝ := 1 + max M 0
  have hM'_pos : 0 < M' := by positivity
  let C : ℝ := 96 * M' / c ^ ((2 + δ') / 2)
  have hcard_real : Tendsto (fun n ↦ ((I₂ n).card : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hI
  have hrpow_top : Tendsto (fun m : ℝ ↦ m ^ (δ' / 2)) atTop atTop :=
    tendsto_rpow_atTop (half_pos hδ'0)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hI.eventually_ge_atTop 1)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((hrpow_top.comp hcard_real).eventually_gt_atTop (C / ε))
  refine ⟨max N₁ N₂, fun n hn θ hθ t ↦ ?_⟩
  have := hprob n θ hθ
  have hcard_pos : (0 : ℝ) < (I₂ n).card := by
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
    exact Nat.cast_pos.mpr (by omega)
  let m : ℝ := (I₂ n).card
  have hint' : ∀ i ∈ I₂ n, Integrable (fun ω ↦ |W n θ i ω| ^ (2 + δ')) (P n θ) := fun i hi ↦ by
    have hpow_meas : Measurable (fun u : ℝ ↦ |u| ^ (2 + δ')) :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable
    exact ((integrable_const (1 : ℝ)).add (hint n θ hθ i hi)).mono'
      (hpow_meas.comp_aemeasurable (hW n θ hθ i hi)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact abs_rpow_two_add_min_le hδ (W n θ i ω))
  have hM' : ∀ i ∈ I₂ n, ∫ ω, |W n θ i ω| ^ (2 + δ') ∂(P n θ) ≤ M' := fun i hi ↦ by
    calc ∫ ω, |W n θ i ω| ^ (2 + δ') ∂(P n θ)
        ≤ ∫ ω, (1 + |W n θ i ω| ^ (2 + δ)) ∂(P n θ) :=
          integral_mono (hint' i hi) ((integrable_const 1).add (hint n θ hθ i hi))
            (fun ω ↦ abs_rpow_two_add_min_le hδ (W n θ i ω))
      _ = 1 + ∫ ω, |W n θ i ω| ^ (2 + δ) ∂(P n θ) := by
          rw [integral_add (integrable_const 1) (hint n θ hθ i hi), integral_const,
            probReal_univ, one_smul]
      _ ≤ 1 + max M 0 := by linarith [hM n θ hθ i hi, le_max_left M 0]
  let B : ℝ := ∑ i ∈ I₂ n, ∫ ω, W n θ i ω ^ 2 ∂(P n θ)
  have hB_ge : m * c ≤ B := by
    calc m * c = ∑ _ ∈ I₂ n, c := by simp [m, nsmul_eq_mul]
      _ ≤ B := Finset.sum_le_sum fun i hi ↦ hvar_lb n θ hθ i hi
  have hB_pos : 0 < B := lt_of_lt_of_le (mul_pos hcard_pos hc) hB_ge
  have hkp := sSup_abs_measureReal_finset_sum_le_sub_cdf_gaussianReal_le_rpow_div
    (I₂ n) hδ'0 hδ'1 (hW n θ hθ) (hind n θ hθ) hint' (hmean n θ hθ) hB_pos
  have hpt_le : |(P n θ).real {ω | (√B)⁻¹ * ∑ i ∈ I₂ n, W n θ i ω ≤ t} -
      cdf (gaussianReal 0 1) t| ≤
      96 * (∑ i ∈ I₂ n, ∫ ω, |W n θ i ω| ^ (2 + δ') ∂(P n θ)) / (√B) ^ (2 + δ') :=
    (le_csSup (bddAbove_range_abs_measureReal_sub_cdf (P n θ) _) ⟨t, rfl⟩).trans hkp
  have hnum_le : 96 * ∑ i ∈ I₂ n, ∫ ω, |W n θ i ω| ^ (2 + δ') ∂(P n θ) ≤ 96 * (m * M') :=
    mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum hM').trans_eq (by simp [m, nsmul_eq_mul])) (by norm_num)
  have hden_ge : (√(m * c)) ^ (2 + δ') ≤ (√B) ^ (2 + δ') :=
    Real.rpow_le_rpow (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hB_ge) (by linarith)
  have hden_eq : (√(m * c)) ^ (2 + δ') = m * m ^ (δ' / 2) * c ^ ((2 + δ') / 2) := by
    rw [Real.sqrt_mul hcard_pos.le, Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hcard_pos.le, ← Real.rpow_mul hc.le,
      show (1 / 2 : ℝ) * (2 + δ') = 1 + δ' / 2 by ring, Real.rpow_add hcard_pos, Real.rpow_one,
      show (1 + δ' / 2 : ℝ) = (2 + δ') / 2 by ring]
  have hden_pos : 0 < (√(m * c)) ^ (2 + δ') := by rw [hden_eq]; positivity
  have hm_rpow := hN₂ n (le_trans (le_max_right _ _) hn)
  dsimp only [Function.comp_def] at hm_rpow
  change C / ε < m ^ (δ' / 2) at hm_rpow
  have hm_pos_rpow : 0 < m ^ (δ' / 2) := Real.rpow_pos_of_pos hcard_pos _
  calc |(P n θ).real {ω | (√B)⁻¹ * ∑ i ∈ I₂ n, W n θ i ω ≤ t} - cdf (gaussianReal 0 1) t|
      ≤ 96 * (m * M') / (√(m * c)) ^ (2 + δ') :=
        hpt_le.trans (div_le_div₀ (by positivity) hnum_le hden_pos hden_ge)
    _ = C / m ^ (δ' / 2) := by
        have hm_ne : m ≠ 0 := hcard_pos.ne'
        rw [hden_eq]; dsimp [C]
        field_simp [hm_ne, hm_pos_rpow.ne', (Real.rpow_pos_of_pos hc _).ne']
    _ < ε := (div_lt_iff₀ hm_pos_rpow).mpr (by linarith [(div_lt_iff₀ hε).mp hm_rpow])

/-- Uniform central limit theorem (sample-average Studentized form) for independent mean-zero
arrays with equal second moment `V n θ ≥ c > 0` and uniformly bounded $(2+\delta)$-th moment
($\delta > 0$). -/
theorem tendstoInDistGaussianUnifOn_finset_avg_of_const_var {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {ι : Type*} {S : Set ι} {P : (n : ℕ) → ι → Measure (Ω n)}
    (hprob : ∀ n, ∀ θ ∈ S, IsProbabilityMeasure (P n θ))
    {κ : ℕ → Type*} {I₂ : (n : ℕ) → Finset (κ n)}
    (hI : Tendsto (fun n ↦ (I₂ n).card) atTop atTop)
    {W : (n : ℕ) → ι → κ n → Ω n → ℝ} {V : ℕ → ι → ℝ}
    (hW : ∀ n, ∀ θ ∈ S, ∀ i ∈ I₂ n, AEMeasurable (W n θ i) (P n θ))
    (hind : ∀ n, ∀ θ ∈ S, iIndepFun ((I₂ n).restrict (W n θ)) (P n θ))
    (hmean : ∀ n, ∀ θ ∈ S, ∀ i ∈ I₂ n, ∫ ω, W n θ i ω ∂(P n θ) = 0)
    {δ c M : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (hint : ∀ n, ∀ θ ∈ S, ∀ i ∈ I₂ n, Integrable (fun ω ↦ |W n θ i ω| ^ (2 + δ)) (P n θ))
    (hvar_eq : ∀ n, ∀ θ ∈ S, ∀ i ∈ I₂ n, ∫ ω, W n θ i ω ^ 2 ∂(P n θ) = V n θ)
    (hV_lb : ∀ n, ∀ θ ∈ S, c ≤ V n θ)
    (hM : ∀ n, ∀ θ ∈ S, ∀ i ∈ I₂ n, ∫ ω, |W n θ i ω| ^ (2 + δ) ∂(P n θ) ≤ M) :
    TendstoInDistGaussianUnifOn S P
      (fun n θ ω ↦ (√(V n θ / ((I₂ n).card : ℝ)))⁻¹ *
        (((I₂ n).card : ℝ)⁻¹ * ∑ i ∈ I₂ n, W n θ i ω)) := by
  have hbase := tendstoInDistGaussianUnifOn_finset_sum_of_rpow_bound hprob hI hW hind hmean
    hδ hc hint (fun n θ hθ i hi ↦ (hV_lb n θ hθ).trans_eq (hvar_eq n θ hθ i hi).symm) hM
  rw [tendstoInDistGaussianUnifOn_iff hprob] at hbase ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hbase ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hI.eventually_ge_atTop 1)
  refine ⟨max N₀ N₁, fun n hn θ hθ t ↦ ?_⟩
  have hcard_pos : (0 : ℝ) < (I₂ n).card := by
    have h1 := hN₁ n (le_trans (le_max_right _ _) hn)
    exact Nat.cast_pos.mpr (by omega)
  have hV_pos : 0 < V n θ := hc.trans_le (hV_lb n θ hθ)
  have hB_eq : ∑ i ∈ I₂ n, ∫ ω', W n θ i ω' ^ 2 ∂(P n θ) = ((I₂ n).card : ℝ) * V n θ := by
    rw [Finset.sum_congr rfl (fun i hi ↦ hvar_eq n θ hθ i hi), Finset.sum_const, nsmul_eq_mul]
  have hscale : (√(V n θ / ((I₂ n).card : ℝ)))⁻¹ * ((I₂ n).card : ℝ)⁻¹ =
      (√(∑ i ∈ I₂ n, ∫ ω', W n θ i ω' ^ 2 ∂(P n θ)))⁻¹ := by
    rw [hB_eq, Real.sqrt_div hV_pos.le, Real.sqrt_mul hcard_pos.le]
    have hs1 : √(V n θ) ≠ 0 := (Real.sqrt_pos.mpr hV_pos).ne'
    have hs2 : √((I₂ n).card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hcard_pos).ne'
    have hsq : √((I₂ n).card : ℝ) * √((I₂ n).card : ℝ) = ((I₂ n).card : ℝ) :=
      Real.mul_self_sqrt hcard_pos.le
    calc (√(V n θ) / √((I₂ n).card : ℝ))⁻¹ * ((I₂ n).card : ℝ)⁻¹
        = √((I₂ n).card : ℝ) / (√(V n θ) * ((I₂ n).card : ℝ)) := by
          rw [inv_div]; field_simp [hs1, hs2, hcard_pos.ne']
      _ = √((I₂ n).card : ℝ) / (√(V n θ) * (√((I₂ n).card : ℝ) * √((I₂ n).card : ℝ))) := by
          rw [hsq]
      _ = (√((I₂ n).card : ℝ) * √(V n θ))⁻¹ := by
          field_simp [hs1, hs2]
  simpa only [← mul_assoc, hscale] using hN₀ n (le_trans (le_max_left _ _) hn) θ hθ t

/-- Joint fixed-space uniform central limit theorem over `(P, h) ∈ calP ×ˢ calH` via
Katz–Petrov Berry–Esseen bounds. -/
theorem tendstoInDistGaussianUnifIdx_finset_avg {Ω H : Type*} [MeasurableSpace Ω]
    {calP : Set (Measure Ω)} (hprob : ∀ P ∈ calP, IsProbabilityMeasure P) {calH : Set H}
    {κ : ℕ → Type*} {I₂ : (n : ℕ) → Finset (κ n)}
    (hI : Tendsto (fun n ↦ (I₂ n).card) atTop atTop)
    {W : (n : ℕ) → Measure Ω → H → κ n → Ω → ℝ} {V : Measure Ω → H → ℝ}
    (hW : ∀ n, ∀ P ∈ calP, ∀ h ∈ calH, ∀ i ∈ I₂ n, AEMeasurable (W n P h i) P)
    (hind : ∀ n, ∀ P ∈ calP, ∀ h ∈ calH, iIndepFun ((I₂ n).restrict (W n P h)) P)
    (hmean : ∀ n, ∀ P ∈ calP, ∀ h ∈ calH, ∀ i ∈ I₂ n, ∫ ω, W n P h i ω ∂P = 0)
    {δ c M : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (hint : ∀ n, ∀ P ∈ calP, ∀ h ∈ calH, ∀ i ∈ I₂ n,
      Integrable (fun ω ↦ |W n P h i ω| ^ (2 + δ)) P)
    (hvar_eq : ∀ n, ∀ P ∈ calP, ∀ h ∈ calH, ∀ i ∈ I₂ n, ∫ ω, W n P h i ω ^ 2 ∂P = V P h)
    (hV_lb : ∀ P ∈ calP, ∀ h ∈ calH, c ≤ V P h)
    (hM : ∀ n, ∀ P ∈ calP, ∀ h ∈ calH, ∀ i ∈ I₂ n, ∫ ω, |W n P h i ω| ^ (2 + δ) ∂P ≤ M) :
    TendstoInDistGaussianUnifIdx calP calH
      (fun P h n ω ↦ (√(V P h / ((I₂ n).card : ℝ)))⁻¹ *
        (((I₂ n).card : ℝ)⁻¹ * ∑ i ∈ I₂ n, W n P h i ω)) :=
  tendstoInDistGaussianUnifOn_finset_avg_of_const_var (S := calP ×ˢ calH)
    (fun _ ph hph ↦ hprob ph.1 hph.1) hI (V := fun _ ph ↦ V ph.1 ph.2)
    (fun n ph hph i hi ↦ hW n ph.1 hph.1 ph.2 hph.2 i hi)
    (fun n ph hph ↦ hind n ph.1 hph.1 ph.2 hph.2)
    (fun n ph hph i hi ↦ hmean n ph.1 hph.1 ph.2 hph.2 i hi)
    hδ hc
    (fun n ph hph i hi ↦ hint n ph.1 hph.1 ph.2 hph.2 i hi)
    (fun n ph hph i hi ↦ hvar_eq n ph.1 hph.1 ph.2 hph.2 i hi)
    (fun _ ph hph ↦ hV_lb ph.1 hph.1 ph.2 hph.2)
    (fun n ph hph i hi ↦ hM n ph.1 hph.1 ph.2 hph.2 i hi)

end UniformCLT

/-! ### 8. Uniform Slutsky and Uniform Normal Quantile Coverage -/

section UniformSlutskyAndCoverage

/-- Uniform additive Slutsky theorem: if `T_n \stackrel{d/\mathcal{P}}{\to} \mathcal{N}(0, 1)`
and `R_n = o_{\mathcal{P}}(1)`, then `T_n + R_n \stackrel{d/\mathcal{P}}{\to} \mathcal{N}(0, 1)`.
-/
theorem tendstoInDistGaussianUnifOn_add {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ι : Type*} {S : Set ι} {P : (n : ℕ) → ι → Measure (Ω n)}
    (hprob : ∀ n, ∀ θ ∈ S, IsProbabilityMeasure (P n θ))
    {T R : (n : ℕ) → ι → Ω n → ℝ}
    (hT : TendstoInDistGaussianUnifOn S P T)
    (hR : TendstoInProbUnifOn S P R (fun _ ↦ 1)) :
    TendstoInDistGaussianUnifOn S P (fun n θ ω ↦ T n θ ω + R n θ ω) := by
  rw [tendstoInDistGaussianUnifOn_iff hprob] at hT ⊢
  rw [tendstoInProbUnifOn_one_iff hprob] at hR
  intro ε hε
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨N₁, hN₁⟩ := hT (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hR δ hδ (ε / 4) (by positivity)
  refine ⟨max N₁ N₂, fun n hn θ hθ t ↦ ?_⟩
  have := hprob n θ hθ
  have hsub_up : {ω | T n θ ω + R n θ ω ≤ t} ⊆
      {ω | T n θ ω ≤ t + δ} ∪ {ω | δ < |R n θ ω|} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    by_contra! hnot
    linarith [(abs_le.mp hnot.2).1]
  have hsub_lo : {ω | T n θ ω ≤ t - δ} ⊆
      {ω | T n θ ω + R n θ ω ≤ t} ∪ {ω | δ < |R n θ ω|} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    by_contra! hnot
    linarith [(abs_le.mp hnot.2).2]
  have hR_lt := hN₂ n (le_trans (le_max_right _ _) hn) θ hθ
  have hT_up := hN₁ n (le_trans (le_max_left _ _) hn) θ hθ (t + δ)
  have hT_lo := hN₁ n (le_trans (le_max_left _ _) hn) θ hθ (t - δ)
  have hlip_le : (√(2 * π * (1 : ℝ)))⁻¹ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 2 * π * 1 := by linarith [Real.pi_gt_three]
    exact inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by linarith))
  have hphi_up : |cdf (gaussianReal 0 1) (t + δ) - cdf (gaussianReal 0 1) t| ≤ δ := by
    refine (abs_cdf_gaussianReal_sub_le 0 one_ne_zero (t + δ) t).trans ?_
    simp only [NNReal.coe_one, add_sub_cancel_left, abs_of_pos hδ]
    exact mul_le_of_le_one_left hδ.le hlip_le
  have hphi_lo : |cdf (gaussianReal 0 1) (t - δ) - cdf (gaussianReal 0 1) t| ≤ δ := by
    refine (abs_cdf_gaussianReal_sub_le 0 one_ne_zero (t - δ) t).trans ?_
    simp only [NNReal.coe_one, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
    exact mul_le_of_le_one_left hδ.le hlip_le
  have hδ_eq : δ = ε / 4 := rfl
  have h1 : (P n θ).real {ω | T n θ ω + R n θ ω ≤ t} - cdf (gaussianReal 0 1) t < ε := by
    have hm := (measureReal_mono (μ := P n θ) hsub_up).trans (measureReal_union_le _ _)
    linarith [hδ_eq, (abs_lt.mp hT_up).2, (abs_le.mp hphi_up).2]
  have h2 : cdf (gaussianReal 0 1) t - (P n θ).real {ω | T n θ ω + R n θ ω ≤ t} < ε := by
    have hm := (measureReal_mono (μ := P n θ) hsub_lo).trans (measureReal_union_le _ _)
    linarith [hδ_eq, (abs_lt.mp hT_lo).1, (abs_le.mp hphi_lo).1]
  exact abs_lt.mpr ⟨by linarith, h1⟩

/-- Uniform additive Slutsky theorem for parameter-dependent fixed-space families. -/
theorem tendstoInDistGaussianUnifDep_add {Ω : Type*} [MeasurableSpace Ω]
    {calP : Set (Measure Ω)} (hprob : ∀ P ∈ calP, IsProbabilityMeasure P)
    {T R : Measure Ω → ℕ → Ω → ℝ}
    (hT : TendstoInDistGaussianUnifDep calP T)
    (hR : TendstoInProbUnifDep calP R (fun _ ↦ 1)) :
    TendstoInDistGaussianUnifDep calP (fun P n ω ↦ T P n ω + R P n ω) :=
  tendstoInDistGaussianUnifOn_add (fun _ P hP ↦ hprob P hP) hT hR

private lemma exists_scale_gaussian_cdf_close {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ t : ℝ,
      |cdf (gaussianReal 0 1) ((1 + δ) * t) - cdf (gaussianReal 0 1) t| < ε ∧
        |cdf (gaussianReal 0 1) ((1 - δ) * t) - cdf (gaussianReal 0 1) t| < ε := by
  have hbot := (tendsto_cdf_atBot (gaussianReal 0 1)).eventually (gt_mem_nhds (half_pos hε))
  have htop := (tendsto_cdf_atTop (gaussianReal 0 1)).eventually
    (lt_mem_nhds (by linarith : 1 - ε / 2 < 1))
  obtain ⟨K₁, hK₁⟩ := eventually_atBot.mp hbot
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp htop
  let K : ℝ := max 1 (max (-K₁) K₂)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ : ℝ := min (1 / 4) (ε / (4 * K))
  have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩
  refine ⟨δ, hδ_mem, fun t ↦ ?_⟩
  have hlip_le : (√(2 * π * (1 : ℝ)))⁻¹ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 2 * π * 1 := by linarith [Real.pi_gt_three]
    exact inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by linarith))
  have h_scale (s : ℝ) (hs_lo : 1 / 2 ≤ s) (hs_diff : |s - 1| ≤ δ) :
      |cdf (gaussianReal 0 1) (s * t) - cdf (gaussianReal 0 1) t| < ε := by
    rcases le_or_gt |t| (2 * K) with hle | hgt
    · have hdist : |s * t - t| ≤ δ * (2 * K) := by
        rw [show s * t - t = (s - 1) * t by ring, abs_mul]
        exact mul_le_mul hs_diff hle (abs_nonneg _) (hδ_mem.1.le)
      have hδK : δ * (2 * K) ≤ ε / 2 := by
        calc δ * (2 * K) ≤ (ε / (4 * K)) * (2 * K) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = ε / 2 := by field_simp [hK_pos.ne']; ring
      refine (abs_cdf_gaussianReal_sub_le 0 one_ne_zero (s * t) t).trans_lt ?_
      simp only [NNReal.coe_one]
      exact (mul_le_of_le_one_left (abs_nonneg _) hlip_le).trans_lt
        ((hdist.trans hδK).trans_lt (half_lt_self hε))
    · rcases le_total 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0] at hgt
        have htK : K ≤ t := by linarith
        have hstK : K ≤ s * t := by nlinarith
        have h1 := hK₂ t ((le_max_right (-K₁) K₂).trans (le_max_right 1 _)|>.trans htK)
        have h2 := hK₂ (s * t) ((le_max_right (-K₁) K₂).trans (le_max_right 1 _)|>.trans hstK)
        exact abs_sub_lt_iff.mpr
          ⟨by linarith [cdf_le_one (gaussianReal 0 1) (s * t)],
           by linarith [cdf_le_one (gaussianReal 0 1) t]⟩
      · rw [abs_of_nonpos ht0] at hgt
        have htK : t ≤ -K := by linarith
        have hstK : s * t ≤ -K := by nlinarith
        have h1_le : t ≤ K₁ := by
          linarith [le_max_left (-K₁) K₂, le_max_right (1 : ℝ) (max (-K₁) K₂)]
        have h2_le : s * t ≤ K₁ := by
          linarith [le_max_left (-K₁) K₂, le_max_right (1 : ℝ) (max (-K₁) K₂)]
        have h1 := hK₁ t h1_le
        have h2 := hK₁ (s * t) h2_le
        exact abs_sub_lt_iff.mpr
          ⟨by linarith [cdf_nonneg (gaussianReal 0 1) t],
           by linarith [cdf_nonneg (gaussianReal 0 1) (s * t)]⟩
  refine ⟨h_scale (1 + δ) (by linarith [hδ_mem.1]) ?_,
    h_scale (1 - δ) (by linarith [hδ_mem.2]) ?_⟩
  · rw [add_sub_cancel_left, abs_of_pos hδ_mem.1]
  · rw [show (1 - δ) - 1 = -δ by ring, abs_neg, abs_of_pos hδ_mem.1]

/-- Uniform division Slutsky theorem: if `T_n \stackrel{d/\mathcal{P}}{\to} \mathcal{N}(0, 1)`
and `S_n - 1 = o_{\mathcal{P}}(1)`, then
`T_n / S_n \stackrel{d/\mathcal{P}}{\to} \mathcal{N}(0, 1)`. -/
theorem tendstoInDistGaussianUnifOn_div_of_tendsto_one {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {ι : Type*} {S : Set ι} {P : (n : ℕ) → ι → Measure (Ω n)}
    (hprob : ∀ n, ∀ θ ∈ S, IsProbabilityMeasure (P n θ))
    {T S' : (n : ℕ) → ι → Ω n → ℝ}
    (hT : TendstoInDistGaussianUnifOn S P T)
    (hS : TendstoInProbUnifOn S P (fun n θ ω ↦ S' n θ ω - 1) (fun _ ↦ 1)) :
    TendstoInDistGaussianUnifOn S P (fun n θ ω ↦ T n θ ω / S' n θ ω) := by
  rw [tendstoInDistGaussianUnifOn_iff hprob] at hT ⊢
  rw [tendstoInProbUnifOn_one_iff hprob] at hS
  intro ε hε
  obtain ⟨δ, hδ_mem, hδ_cdf⟩ := exists_scale_gaussian_cdf_close (ε := ε / 3) (by positivity)
  have hδ_pos : 0 < δ := hδ_mem.1
  have h1δ_pos : 0 < 1 - δ := by linarith [hδ_mem.2]
  have h1δ_plus_pos : 0 < 1 + δ := by linarith [hδ_mem.1]
  obtain ⟨N₁, hN₁⟩ := hT (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hS δ hδ_pos (ε / 3) (by positivity)
  refine ⟨max N₁ N₂, fun n hn θ hθ t ↦ ?_⟩
  have := hprob n θ hθ
  have hS_lt := hN₂ n (le_trans (le_max_right _ _) hn) θ hθ
  have hT_bound (x : ℝ) :
      |(P n θ).real {ω | T n θ ω ≤ x} - cdf (gaussianReal 0 1) x| < ε / 3 :=
    hN₁ n (le_trans (le_max_left _ _) hn) θ hθ x
  let a_up : ℝ := if 0 ≤ t then (1 + δ) * t else (1 - δ) * t
  let a_lo : ℝ := if 0 ≤ t then (1 - δ) * t else (1 + δ) * t
  have hsub_up : {ω | T n θ ω / S' n θ ω ≤ t} ⊆
      {ω | T n θ ω ≤ a_up} ∪ {ω | δ < |S' n θ ω - 1|} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    by_contra! hnot
    obtain ⟨hS_lo, hS_hi⟩ := abs_le.mp hnot.2
    have hS_pos : 0 < S' n θ ω := by linarith
    have hT_le : T n θ ω ≤ S' n θ ω * t := by
      rw [mul_comm]; exact (div_le_iff₀ hS_pos).mp hω
    dsimp [a_up] at hnot
    split_ifs at hnot with ht
    · linarith [hT_le, mul_le_mul_of_nonneg_right (by linarith : S' n θ ω ≤ 1 + δ) ht]
    · have ht_lt : t < 0 := not_le.mp ht
      have hmul : S' n θ ω * t ≤ (1 - δ) * t :=
        mul_le_mul_of_nonpos_right (by linarith : 1 - δ ≤ S' n θ ω) ht_lt.le
      linarith
  have hsub_lo : {ω | T n θ ω ≤ a_lo} ⊆
      {ω | T n θ ω / S' n θ ω ≤ t} ∪ {ω | δ < |S' n θ ω - 1|} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    by_contra! hnot
    obtain ⟨hS_lo, hS_hi⟩ := abs_le.mp hnot.2
    have hS_pos : 0 < S' n θ ω := by linarith
    have hlt_mul : S' n θ ω * t < T n θ ω := by
      rw [mul_comm]; exact (lt_div_iff₀ hS_pos).mp hnot.1
    dsimp [a_lo] at hω
    split_ifs at hω with ht
    · have hmul : (1 - δ) * t ≤ S' n θ ω * t :=
        mul_le_mul_of_nonneg_right (by linarith : 1 - δ ≤ S' n θ ω) ht
      linarith
    · have ht_lt : t < 0 := not_le.mp ht
      have hmul : (1 + δ) * t ≤ S' n θ ω * t :=
        mul_le_mul_of_nonpos_right (by linarith : S' n θ ω ≤ 1 + δ) ht_lt.le
      linarith
  have ha_up_cdf : |cdf (gaussianReal 0 1) a_up - cdf (gaussianReal 0 1) t| < ε / 3 := by
    dsimp [a_up]; split_ifs
    · exact (hδ_cdf t).1
    · exact (hδ_cdf t).2
  have ha_lo_cdf : |cdf (gaussianReal 0 1) a_lo - cdf (gaussianReal 0 1) t| < ε / 3 := by
    dsimp [a_lo]; split_ifs
    · exact (hδ_cdf t).2
    · exact (hδ_cdf t).1
  have h1 : (P n θ).real {ω | T n θ ω / S' n θ ω ≤ t} - cdf (gaussianReal 0 1) t < ε := by
    have hm := (measureReal_mono (μ := P n θ) hsub_up).trans (measureReal_union_le _ _)
    linarith [(abs_lt.mp (hT_bound a_up)).2, (abs_lt.mp ha_up_cdf).2]
  have h2 : cdf (gaussianReal 0 1) t - (P n θ).real {ω | T n θ ω / S' n θ ω ≤ t} < ε := by
    have hm := (measureReal_mono (μ := P n θ) hsub_lo).trans (measureReal_union_le _ _)
    linarith [(abs_lt.mp (hT_bound a_lo)).1, (abs_lt.mp ha_lo_cdf).1]
  exact abs_lt.mpr ⟨by linarith, h1⟩

/-- Uniform multiplicative Slutsky theorem: if
`T_n \stackrel{d/\mathcal{P}}{\to} \mathcal{N}(0, 1)` and `S_n - 1 = o_{\mathcal{P}}(1)`, then
`S_n * T_n \stackrel{d/\mathcal{P}}{\to} \mathcal{N}(0, 1)`. -/
theorem tendstoInDistGaussianUnifOn_mul_of_tendsto_one {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {ι : Type*} {S : Set ι} {P : (n : ℕ) → ι → Measure (Ω n)}
    (hprob : ∀ n, ∀ θ ∈ S, IsProbabilityMeasure (P n θ))
    {T S' : (n : ℕ) → ι → Ω n → ℝ}
    (hT : TendstoInDistGaussianUnifOn S P T)
    (hS : TendstoInProbUnifOn S P (fun n θ ω ↦ S' n θ ω - 1) (fun _ ↦ 1)) :
    TendstoInDistGaussianUnifOn S P (fun n θ ω ↦ S' n θ ω * T n θ ω) := by
  let S_inv : (n : ℕ) → ι → Ω n → ℝ := fun n θ ω ↦ (S' n θ ω)⁻¹
  have hS_inv : TendstoInProbUnifOn S P (fun n θ ω ↦ S_inv n θ ω - 1) (fun _ ↦ 1) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x⁻¹) 1 := continuousAt_inv₀ one_ne_zero
    simpa only [inv_one] using tendstoInProbUnifOn_comp_sub_of_continuousAt hprob hcont hS
  have hdiv := tendstoInDistGaussianUnifOn_div_of_tendsto_one hprob hT hS_inv
  rw [tendstoInDistGaussianUnifOn_iff hprob] at hdiv ⊢
  rw [tendstoInProbUnifOn_one_iff hprob] at hS
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hdiv (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hS (1 / 2) (by norm_num) (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn θ hθ t ↦ ?_⟩
  have := hprob n θ hθ
  let E₁ : Set (Ω n) := {ω | S' n θ ω * T n θ ω ≤ t}
  let E₂ : Set (Ω n) := {ω | T n θ ω / S_inv n θ ω ≤ t}
  let B : Set (Ω n) := {ω | (1 / 2 : ℝ) < |S' n θ ω - 1|}
  have h12 : E₁ ⊆ E₂ ∪ B := by
    intro ω hω
    by_cases hωB : ω ∈ B
    · exact Or.inr hωB
    · refine Or.inl ?_
      dsimp [B] at hωB
      have hS_pos : S' n θ ω ≠ 0 := by linarith [(abs_le.mp (not_lt.mp hωB)).1]
      dsimp [E₂, S_inv]; rw [div_inv_eq_mul, mul_comm]; exact hω
  have h21 : E₂ ⊆ E₁ ∪ B := by
    intro ω hω
    by_cases hωB : ω ∈ B
    · exact Or.inr hωB
    · refine Or.inl ?_
      dsimp [E₂, S_inv] at hω; rw [div_inv_eq_mul, mul_comm] at hω; exact hω
  have hB_lt := hN₂ n (le_trans (le_max_right _ _) hn) θ hθ
  have hT_lt := hN₁ n (le_trans (le_max_left _ _) hn) θ hθ t
  have hm1 := (measureReal_mono (μ := P n θ) h12).trans (measureReal_union_le _ _)
  have hm2 := (measureReal_mono (μ := P n θ) h21).trans (measureReal_union_le _ _)
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hT_lt).1], by linarith [(abs_lt.mp hT_lt).2]⟩

/-- Uniform division Slutsky theorem for parameter-dependent fixed-space families. -/
theorem tendstoInDistGaussianUnifDep_div_of_tendsto_one {Ω : Type*} [MeasurableSpace Ω]
    {calP : Set (Measure Ω)} (hprob : ∀ P ∈ calP, IsProbabilityMeasure P)
    {T S' : Measure Ω → ℕ → Ω → ℝ}
    (hT : TendstoInDistGaussianUnifDep calP T)
    (hS : TendstoInProbUnifDep calP (fun P n ω ↦ S' P n ω - 1) (fun _ ↦ 1)) :
    TendstoInDistGaussianUnifDep calP (fun P n ω ↦ T P n ω / S' P n ω) :=
  tendstoInDistGaussianUnifOn_div_of_tendsto_one (fun _ P hP ↦ hprob P hP) hT hS

/-- Uniform standard normal quantile coverage: if
`Z_n \stackrel{d/\mathcal{P}}{\to} \mathcal{N}(0, 1)`, each `Z_n` is measurable, and `t ∈ (0, 1)`
with `q = stdNormalQuantile (1 - t / 2)`, then
`sup_{θ ∈ S} |(P n θ).real {-q ≤ Z n θ ω ∧ Z n θ ω ≤ q} - (1 - t)| → 0`. -/
theorem tendsto_unif_gaussian_quantile_coverage_on {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {ι : Type*} {S : Set ι} {P : (n : ℕ) → ι → Measure (Ω n)}
    (hprob : ∀ n, ∀ θ ∈ S, IsProbabilityMeasure (P n θ))
    {Z : (n : ℕ) → ι → Ω n → ℝ}
    (hZ_meas : ∀ n, ∀ θ ∈ S, AEMeasurable (Z n θ) (P n θ))
    (hZ : TendstoInDistGaussianUnifOn S P Z) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let q : ℝ := stdNormalQuantile (1 - t / 2)
    Tendsto
      (fun n ↦ sSup ((fun θ : ι ↦
        |(P n θ).real {ω | -q ≤ Z n θ ω ∧ Z n θ ω ≤ q} - (1 - t)|) '' S))
      atTop (𝓝 0) := by
  intro q
  have hq_cdf : cdf (gaussianReal 0 1) q = 1 - t / 2 :=
    cdf_gaussianReal_stdNormalQuantile (by linarith) (by linarith)
  have hnq_cdf : cdf (gaussianReal 0 1) (-q) = t / 2 := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg, hq_cdf]; ring
  have hq_pos : 0 < q := by
    have hmed : stdNormalQuantile (1 / 2) = 0 := stdNormalQuantile_one_half
    rw [← hmed]
    exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩
      ⟨by linarith, by linarith⟩ (by linarith)
  rw [tendstoInDistGaussianUnifOn_iff hprob] at hZ
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := hZ (ε / 4) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsnn : 0 ≤ sSup ((fun θ : ι ↦
      |(P n θ).real {ω | -q ≤ Z n θ ω ∧ Z n θ ω ≤ q} - (1 - t)|) '' S) :=
    Real.sSup_nonneg <| by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsnn]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [hε]
  · have h_pt (θ : ι) (hθ : θ ∈ S) :
        |(P n θ).real {ω | -q ≤ Z n θ ω ∧ Z n θ ω ≤ q} - (1 - t)| ≤ 3 * ε / 4 := by
      have := hprob n θ hθ
      let Z' : Ω n → ℝ := (hZ_meas n θ hθ).mk (Z n θ)
      have hZ'_meas : Measurable Z' := (hZ_meas n θ hθ).measurable_mk
      have hZ'_ae : Z n θ =ᵐ[P n θ] Z' := (hZ_meas n θ hθ).ae_eq_mk
      have h_eq_Icc : (P n θ).real {ω | -q ≤ Z n θ ω ∧ Z n θ ω ≤ q} =
          (P n θ).real {ω | -q ≤ Z' ω ∧ Z' ω ≤ q} := by
        refine measureReal_congr ?_
        filter_upwards [hZ'_ae] with ω hω
        simp [hω]
      have h_eq_lt : (P n θ).real {ω | Z n θ ω < -q} = (P n θ).real {ω | Z' ω < -q} := by
        refine measureReal_congr ?_
        filter_upwards [hZ'_ae] with ω hω
        simp [hω]
      have hsdiff : {ω | -q ≤ Z' ω ∧ Z' ω ≤ q} = {ω | Z' ω ≤ q} \ {ω | Z' ω < -q} := by
        ext ω; simp only [mem_ofPred_eq, Set.mem_sdiff, not_lt, and_comm]
      have hsub_lt : {ω | Z' ω < -q} ⊆ {ω | Z' ω ≤ q} := fun ω (hω : Z' ω < -q) ↦
        show Z' ω ≤ q from by linarith
      have h_meas_lt : MeasurableSet {ω | Z' ω < -q} := hZ'_meas measurableSet_Iio
      have hdiff_real : (P n θ).real {ω | -q ≤ Z n θ ω ∧ Z n θ ω ≤ q} =
          (P n θ).real {ω | Z n θ ω ≤ q} - (P n θ).real {ω | Z n θ ω < -q} := by
        rw [h_eq_Icc, hsdiff, measureReal_sdiff hsub_lt h_meas_lt, ← h_eq_lt]
        congr 1
        refine measureReal_congr ?_
        filter_upwards [hZ'_ae] with ω hω
        simp [hω]
      have h1 : |(P n θ).real {ω | Z n θ ω ≤ q} - cdf (gaussianReal 0 1) q| < ε / 4 :=
        hN n hn θ hθ q
      have h2 : |(P n θ).real {ω | Z n θ ω ≤ -q} - cdf (gaussianReal 0 1) (-q)| < ε / 4 :=
        hN n hn θ hθ (-q)
      have h3 : |(P n θ).real {ω | Z n θ ω ≤ -q - δ} -
          cdf (gaussianReal 0 1) (-q - δ)| < ε / 4 := hN n hn θ hθ (-q - δ)
      have hlip_le : (√(2 * π * (1 : ℝ)))⁻¹ ≤ 1 := by
        have h1' : (1 : ℝ) ≤ 2 * π * 1 := by linarith [Real.pi_gt_three]
        exact inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by linarith))
      have hphi_nq : |cdf (gaussianReal 0 1) (-q - δ) - cdf (gaussianReal 0 1) (-q)| ≤ δ := by
        refine (abs_cdf_gaussianReal_sub_le 0 one_ne_zero (-q - δ) (-q)).trans ?_
        simp only [NNReal.coe_one, show (-q - δ) - -q = -δ by ring, abs_neg, abs_of_pos hδ]
        exact mul_le_of_le_one_left hδ.le hlip_le
      have hmono1 : (P n θ).real {ω | Z n θ ω ≤ -q - δ} ≤ (P n θ).real {ω | Z n θ ω < -q} :=
        measureReal_mono fun ω (hω : Z n θ ω ≤ -q - δ) ↦ show Z n θ ω < -q from by linarith
      have hmono2 : (P n θ).real {ω | Z n θ ω < -q} ≤ (P n θ).real {ω | Z n θ ω ≤ -q} :=
        measureReal_mono fun ω (hω : Z n θ ω < -q) ↦ hω.le
      have hδ_eq : δ = ε / 4 := rfl
      have hlt_diff : |(P n θ).real {ω | Z n θ ω < -q} - cdf (gaussianReal 0 1) (-q)| < ε / 2 :=
        abs_lt.mpr
          ⟨by linarith [hmono1, hδ_eq, (abs_lt.mp h3).1, (abs_le.mp hphi_nq).1],
           by linarith [hmono2, (abs_lt.mp h2).2]⟩
      rw [hdiff_real, show 1 - t = cdf (gaussianReal 0 1) q - cdf (gaussianReal 0 1) (-q) by
        rw [hq_cdf, hnq_cdf]; ring]
      have htri : |((P n θ).real {ω | Z n θ ω ≤ q} - (P n θ).real {ω | Z n θ ω < -q}) -
          (cdf (gaussianReal 0 1) q - cdf (gaussianReal 0 1) (-q))| ≤
          |(P n θ).real {ω | Z n θ ω ≤ q} - cdf (gaussianReal 0 1) q| +
            |(P n θ).real {ω | Z n θ ω < -q} - cdf (gaussianReal 0 1) (-q)| := by
        rw [show ((P n θ).real {ω | Z n θ ω ≤ q} - (P n θ).real {ω | Z n θ ω < -q}) -
            (cdf (gaussianReal 0 1) q - cdf (gaussianReal 0 1) (-q)) =
            ((P n θ).real {ω | Z n θ ω ≤ q} - cdf (gaussianReal 0 1) q) -
              ((P n θ).real {ω | Z n θ ω < -q} - cdf (gaussianReal 0 1) (-q)) by ring]
        exact abs_sub _ _
      linarith
    have hsup_le : sSup ((fun θ : ι ↦
        |(P n θ).real {ω | -q ≤ Z n θ ω ∧ Z n θ ω ≤ q} - (1 - t)|) '' S) ≤ 3 * ε / 4 :=
      csSup_le (hS.image _) <| by rintro _ ⟨θ, hθ, rfl⟩; exact h_pt θ hθ
    linarith

/-- Uniform standard normal quantile coverage for parameter-dependent fixed-space families. -/
theorem tendsto_unif_gaussian_quantile_coverage_dep {Ω : Type*} [MeasurableSpace Ω]
    {calP : Set (Measure Ω)} (hprob : ∀ P ∈ calP, IsProbabilityMeasure P)
    {Z : Measure Ω → ℕ → Ω → ℝ}
    (hZ_meas : ∀ n, ∀ P ∈ calP, AEMeasurable (Z P n) P)
    (hZ : TendstoInDistGaussianUnifDep calP Z) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let q : ℝ := stdNormalQuantile (1 - t / 2)
    Tendsto
      (fun n ↦ sSup ((fun P : Measure Ω ↦
        |P.real {ω | -q ≤ Z P n ω ∧ Z P n ω ≤ q} - (1 - t)|) '' calP))
      atTop (𝓝 0) :=
  tendsto_unif_gaussian_quantile_coverage_on (fun _ P hP ↦ hprob P hP) hZ_meas hZ ht0 ht1

end UniformSlutskyAndCoverage

end Papers.arxiv_2607_03351
