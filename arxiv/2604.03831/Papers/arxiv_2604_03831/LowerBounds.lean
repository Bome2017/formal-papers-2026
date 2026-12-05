module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravindran Kannan, Kijun Shin, David
   Woodruff, "SVD Provably Denoises Nearest Neighbor Data", arXiv:2604.03831,
   https://arxiv.org/abs/2604.03831. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Information-Theoretic Lower Bounds (Section 3: Lemmas 3.1 and 3.2)

Exact Gaussian KL divergence formulas, Pinsker total-variation bounds, and hypothesis-testing
impossibility theorems for Section 3 of *SVD Provably Denoises Nearest Neighbor Data*
(`arXiv:2604.03831`):

* `klDiv_gaussianReal`: exact KL divergence between two 1D real Gaussians
  `D_KL(N(μ₁, v₁) ‖ N(μ₂, v₂)) = (1 / 2) * (log (v₂ / v₁) + (v₁ + (μ₁ - μ₂)^2) / v₂ - 1)`.
* `klDiv_pi_gaussianReal`: exact KL divergence between product isotropic `k`-dimensional
  Gaussians `N(m₁, v₁ I_k)` and `N(m₂, v₂ I_k)`.
* **Lemma 3.1** (`lemma:k-impossibility`, `main.tex:354-357`, proof `main.tex:490-506`):
  exact joint KL divergence `D_KL(R₁ ‖ R₂) = 1 / (2 * (k * σ^4 + σ^2)) ≤ 1 / (2 * k * σ^4)`,
  finite-`k` test accuracy upper bound `1 / 2 + 1 / (4 * σ^2 * √k)`, and asymptotic
  indistinguishability as `σ(k) * k^(1/4) → ∞` (`lemma_k_impossibility`,
  `lemma_k_impossibility_tendsto`).
* **Lemma 3.2** (`lemma:eps-impossibility`, `main.tex:364-367`, proof `main.tex:509-514`):
  exact 1D reduction and total-variation bound `d_TV(P₁, P₂) ≤ ε / (2 σ)` (with Mathlib's
  `tvDist = 2 * d_TV`), finite-sample pair-testing accuracy upper bound
  `1 / 2 + ε / (2 * √2 * σ)`, and asymptotic indistinguishability as `ε / σ → 0`
  (`lemma_eps_impossibility`, `lemma_eps_impossibility_tendsto`).
-/

public section

namespace Papers.arxiv_2604_03831

open MeasureTheory ProbabilityTheory InformationTheory Filter Real Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: Exact KL Divergence of 1D and Product Isotropic Gaussians -/

private theorem rnDeriv_gaussianReal_ae (μ₁ μ₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    (gaussianReal μ₁ v₁).rnDeriv (gaussianReal μ₂ v₂) =ᵐ[gaussianReal μ₁ v₁]
      fun x ↦ ENNReal.ofReal (gaussianPDFReal μ₁ v₁ x / gaussianPDFReal μ₂ v₂ x) := by
  have h1 : gaussianReal μ₁ v₁ = volume.withDensity (gaussianPDF μ₁ v₁) :=
    gaussianReal_of_var_ne_zero μ₁ hv₁
  have h2 : gaussianReal μ₂ v₂ = volume.withDensity (gaussianPDF μ₂ v₂) :=
    gaussianReal_of_var_ne_zero μ₂ hv₂
  have hpos₂ : ∀ᵐ x ∂volume, gaussianPDF μ₂ v₂ x ≠ 0 :=
    ae_of_all _ fun x ↦ (gaussianPDF_pos μ₂ hv₂ x).ne'
  have htop₂ : ∀ᵐ x ∂volume, gaussianPDF μ₂ v₂ x ≠ ∞ :=
    ae_of_all _ fun _ ↦ gaussianPDF_lt_top.ne
  have hrn_right := Measure.rnDeriv_withDensity_right (gaussianReal μ₁ v₁) volume
    (measurable_gaussianPDF μ₂ v₂).aemeasurable hpos₂ htop₂
  have hrn_left : (gaussianReal μ₁ v₁).rnDeriv volume =ᵐ[volume] gaussianPDF μ₁ v₁ := by
    rw [h1]
    exact Measure.rnDeriv_withDensity volume (measurable_gaussianPDF μ₁ v₁)
  have hrn_vol : (gaussianReal μ₁ v₁).rnDeriv (gaussianReal μ₂ v₂) =ᵐ[volume]
      fun x ↦ (gaussianPDF μ₂ v₂ x)⁻¹ * gaussianPDF μ₁ v₁ x := by
    rw [h2]
    filter_upwards [hrn_right, hrn_left] with x hrx hlx
    rw [hrx, hlx]
  filter_upwards [(gaussianReal_absolutelyContinuous μ₁ hv₁) hrn_vol] with x hx
  rw [hx, gaussianPDF, gaussianPDF,
    ENNReal.ofReal_div_of_pos (gaussianPDFReal_pos μ₂ v₂ x hv₂), div_eq_mul_inv, mul_comm]

private theorem llr_gaussianReal_ae (μ₁ μ₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    llr (gaussianReal μ₁ v₁) (gaussianReal μ₂ v₂) =ᵐ[gaussianReal μ₁ v₁]
      fun x ↦ Real.log ((v₂ : ℝ) / (v₁ : ℝ)) / 2 +
        (x - μ₂) ^ 2 / (2 * (v₂ : ℝ)) - (x - μ₁) ^ 2 / (2 * (v₁ : ℝ)) := by
  have hv₁p : (0 : ℝ) < (v₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂p : (0 : ℝ) < (v₂ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  filter_upwards [rnDeriv_gaussianReal_ae μ₁ μ₂ hv₁ hv₂] with x hx
  simp only [llr, hx]
  have hpos : 0 < gaussianPDFReal μ₁ v₁ x / gaussianPDFReal μ₂ v₂ x :=
    div_pos (gaussianPDFReal_pos μ₁ v₁ x hv₁) (gaussianPDFReal_pos μ₂ v₂ x hv₂)
  rw [ENNReal.toReal_ofReal hpos.le, Real.log_div (gaussianPDFReal_pos μ₁ v₁ x hv₁).ne'
    (gaussianPDFReal_pos μ₂ v₂ x hv₂).ne']
  unfold gaussianPDFReal
  have hc₁ : 0 < (√(2 * π * (v₁ : ℝ)))⁻¹ := by positivity
  have hc₂ : 0 < (√(2 * π * (v₂ : ℝ)))⁻¹ := by positivity
  rw [Real.log_mul hc₁.ne' (Real.exp_pos _).ne', Real.log_mul hc₂.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, Real.log_inv, Real.log_inv,
    Real.log_sqrt (by positivity), Real.log_sqrt (by positivity)]
  have hlog : Real.log (2 * π * (v₂ : ℝ)) - Real.log (2 * π * (v₁ : ℝ)) =
      Real.log ((v₂ : ℝ) / (v₁ : ℝ)) := by
    rw [Real.log_mul (by positivity) hv₂p.ne', Real.log_mul (by positivity) hv₁p.ne',
      Real.log_div hv₂p.ne' hv₁p.ne']
    ring
  simp only [neg_div]
  linarith

private theorem integrable_sub_sq_gaussianReal (μ c : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ (x - c) ^ 2) (gaussianReal μ v) := by
  have h2 : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal μ v) := IsGaussian.memLp_two_id
  have hc : MemLp (fun _ : ℝ ↦ c) 2 (gaussianReal μ v) := memLp_const c
  exact (h2.sub hc).integrable_sq

private theorem integral_sub_sq_gaussianReal (μ c : ℝ) (v : ℝ≥0) :
    ∫ x, (x - c) ^ 2 ∂(gaussianReal μ v) = (v : ℝ) + (μ - c) ^ 2 := by
  have hvar : variance id (gaussianReal μ v) = (v : ℝ) := variance_id_gaussianReal
  have hmean : ∫ x, x ∂(gaussianReal μ v) = μ := integral_id_gaussianReal
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal μ v) := IsGaussian.memLp_two_id
  have hsq : ∫ x, (x - μ) ^ 2 ∂(gaussianReal μ v) = (v : ℝ) := by
    rw [← hvar, variance_eq_integral hmem.aemeasurable]
    simp [hmean]
  have hid0 : Integrable (fun x : ℝ ↦ x) (gaussianReal μ v) :=
    IsGaussian.integrable_id (μ := gaussianReal μ v)
  have hid : Integrable (fun x : ℝ ↦ x - μ) (gaussianReal μ v) :=
    hid0.sub (integrable_const μ)
  have hexp : (fun x : ℝ ↦ (x - c) ^ 2) =
      fun x ↦ (x - μ) ^ 2 + 2 * (μ - c) * (x - μ) + (μ - c) ^ 2 := by
    ext x; ring
  have h12 : Integrable (fun x : ℝ ↦ (x - μ) ^ 2 + 2 * (μ - c) * (x - μ))
      (gaussianReal μ v) :=
    (integrable_sub_sq_gaussianReal μ μ v).add (hid.const_mul _)
  rw [hexp, integral_add h12 (integrable_const _),
    integral_add (integrable_sub_sq_gaussianReal μ μ v) (hid.const_mul _),
    integral_const_mul, integral_sub hid0 (integrable_const μ),
    integral_const, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, one_mul, one_mul,
    hmean, hsq]
  ring

/-- Exact closed form for the KL divergence between two nondegenerate 1D real Gaussian measures:
`klDiv (gaussianReal μ₁ v₁) (gaussianReal μ₂ v₂) =
  ENNReal.ofReal ((log (v₂ / v₁) + (v₁ + (μ₁ - μ₂)^2) / v₂ - 1) / 2)`. -/
theorem klDiv_gaussianReal (μ₁ μ₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    klDiv (gaussianReal μ₁ v₁) (gaussianReal μ₂ v₂) =
      ENNReal.ofReal ((Real.log ((v₂ : ℝ) / (v₁ : ℝ)) +
        ((v₁ : ℝ) + (μ₁ - μ₂) ^ 2) / (v₂ : ℝ) - 1) / 2) := by
  have hv₁p : (0 : ℝ) < (v₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂p : (0 : ℝ) < (v₂ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  have hac : gaussianReal μ₁ v₁ ≪ gaussianReal μ₂ v₂ :=
    (gaussianReal_absolutelyContinuous μ₁ hv₁).trans (gaussianReal_absolutelyContinuous' μ₂ hv₂)
  have h12 : Integrable (fun x : ℝ ↦ Real.log ((v₂ : ℝ) / (v₁ : ℝ)) / 2 +
      (x - μ₂) ^ 2 / (2 * (v₂ : ℝ))) (gaussianReal μ₁ v₁) :=
    (integrable_const _).add ((integrable_sub_sq_gaussianReal μ₁ μ₂ v₁).div_const _)
  have h3 : Integrable (fun x : ℝ ↦ (x - μ₁) ^ 2 / (2 * (v₁ : ℝ))) (gaussianReal μ₁ v₁) :=
    (integrable_sub_sq_gaussianReal μ₁ μ₁ v₁).div_const _
  have hfun_int : Integrable (fun x : ℝ ↦ Real.log ((v₂ : ℝ) / (v₁ : ℝ)) / 2 +
      (x - μ₂) ^ 2 / (2 * (v₂ : ℝ)) - (x - μ₁) ^ 2 / (2 * (v₁ : ℝ))) (gaussianReal μ₁ v₁) :=
    h12.sub h3
  have hllr_int : Integrable (llr (gaussianReal μ₁ v₁) (gaussianReal μ₂ v₂))
      (gaussianReal μ₁ v₁) :=
    hfun_int.congr (llr_gaussianReal_ae μ₁ μ₂ hv₁ hv₂).symm
  rw [klDiv_of_ac_of_integrable hac hllr_int, probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_congr_ae (llr_gaussianReal_ae μ₁ μ₂ hv₁ hv₂),
    integral_sub h12 h3,
    integral_add (integrable_const _) ((integrable_sub_sq_gaussianReal μ₁ μ₂ v₁).div_const _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div, integral_div,
    integral_sub_sq_gaussianReal, integral_sub_sq_gaussianReal]
  congr 1
  field_simp [hv₁p.ne', hv₂p.ne']
  ring

/-- Helper: KL divergence is invariant under measurable equivalences. -/
private theorem klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- Additivity of KL divergence on finite product probability measures `Measure.pi`. -/
theorem klDiv_pi_fin {k : ℕ} (μ ν : Fin k → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i : Fin k, klDiv (μ i) (ν i) := by
  induction k with
  | zero =>
    have hsub : Measure.pi μ = Measure.pi ν := by
      ext s _
      let x0 : Fin 0 → ℝ := Fin.elim0
      by_cases h0 : x0 ∈ s
      · have hs : s = Set.univ := Set.eq_univ_of_forall fun x ↦ by
          rwa [Subsingleton.elim x x0]
        simp [hs]
      · have hs : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
          h0 (by rwa [← Subsingleton.elim x x0])
        simp [hs]
    rw [hsub, klDiv_self]
    simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp_μ : (Measure.pi μ).map e = (μ 0).prod (Measure.pi fun i : Fin n ↦ μ i.succ) :=
      (measurePreserving_piFinSuccAbove μ 0).map_eq
    have hmp_ν : (Measure.pi ν).map e = (ν 0).prod (Measure.pi fun i : Fin n ↦ ν i.succ) :=
      (measurePreserving_piFinSuccAbove ν 0).map_eq
    rw [← klDiv_map_measurableEquiv (Measure.pi μ) (Measure.pi ν) e, hmp_μ, hmp_ν,
      TauCeti.klDiv_prod_prod, ih (fun i ↦ μ i.succ) (fun i ↦ ν i.succ), Fin.sum_univ_succ]

/-- Exact KL divergence between two isotropic `k`-dimensional Gaussian product measures
`N(m₁, v₁ I_k)` and `N(m₂, v₂ I_k)`. -/
theorem klDiv_pi_gaussianReal {k : ℕ} (m₁ m₂ : Fin k → ℝ) {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    klDiv (Measure.pi fun i : Fin k ↦ gaussianReal (m₁ i) v₁)
      (Measure.pi fun i : Fin k ↦ gaussianReal (m₂ i) v₂) =
      ENNReal.ofReal ((k : ℝ) * (Real.log ((v₂ : ℝ) / (v₁ : ℝ)) + (v₁ : ℝ) / (v₂ : ℝ) - 1) / 2 +
        (∑ i : Fin k, (m₁ i - m₂ i) ^ 2) / (2 * (v₂ : ℝ))) := by
  have hv₁p : (0 : ℝ) < (v₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂p : (0 : ℝ) < (v₂ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  rw [klDiv_pi_fin]
  have hterm : ∀ i : Fin k,
      klDiv (gaussianReal (m₁ i) v₁) (gaussianReal (m₂ i) v₂) =
        ENNReal.ofReal ((Real.log ((v₂ : ℝ) / (v₁ : ℝ)) +
          ((v₁ : ℝ) + (m₁ i - m₂ i) ^ 2) / (v₂ : ℝ) - 1) / 2) :=
    fun i ↦ klDiv_gaussianReal (m₁ i) (m₂ i) hv₁ hv₂
  simp_rw [hterm]
  have hnn : ∀ i : Fin k,
      0 ≤ (Real.log ((v₂ : ℝ) / (v₁ : ℝ)) +
        ((v₁ : ℝ) + (m₁ i - m₂ i) ^ 2) / (v₂ : ℝ) - 1) / 2 := by
    intro i
    have hlog : Real.log ((v₁ : ℝ) / (v₂ : ℝ)) ≤ (v₁ : ℝ) / (v₂ : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hv₁p hv₂p)
    have hneg : Real.log ((v₁ : ℝ) / (v₂ : ℝ)) = -Real.log ((v₂ : ℝ) / (v₁ : ℝ)) := by
      rw [Real.log_div hv₁p.ne' hv₂p.ne', Real.log_div hv₂p.ne' hv₁p.ne']
      ring
    have hsq : 0 ≤ (m₁ i - m₂ i) ^ 2 / (v₂ : ℝ) := by positivity
    have hadd : ((v₁ : ℝ) + (m₁ i - m₂ i) ^ 2) / (v₂ : ℝ) =
        (v₁ : ℝ) / (v₂ : ℝ) + (m₁ i - m₂ i) ^ 2 / (v₂ : ℝ) := add_div _ _ _
    linarith
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hnn i)]
  congr 1
  have hsplit : ∀ i : Fin k,
      (Real.log ((v₂ : ℝ) / (v₁ : ℝ)) + ((v₁ : ℝ) + (m₁ i - m₂ i) ^ 2) / (v₂ : ℝ) - 1) / 2 =
        (Real.log ((v₂ : ℝ) / (v₁ : ℝ)) + (v₁ : ℝ) / (v₂ : ℝ) - 1) / 2 +
        (m₁ i - m₂ i) ^ 2 / (2 * (v₂ : ℝ)) := by
    intro i; field_simp [hv₂p.ne']; ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_div]
  ring

/-- Generic binary hypothesis-testing accuracy upper bound from Pinsker's inequality:
for any two probability measures `R₁, R₂` with `klDiv R₁ R₂ ≤ ENNReal.ofReal D` (`0 ≤ D`),
every measurable decision region `S` satisfies
`(R₁.real S + R₂.real Sᶜ) / 2 ≤ 1 / 2 + √(D / 8)` and `|R₁.real S - R₂.real S| ≤ √(D / 2)`. -/
theorem hypothesis_test_accuracy_le_of_klDiv {α : Type*} [MeasurableSpace α]
    (R₁ R₂ : Measure α) [IsProbabilityMeasure R₁] [IsProbabilityMeasure R₂]
    {D : ℝ} (hD : 0 ≤ D) (hkl : klDiv R₁ R₂ ≤ ENNReal.ofReal D)
    {S : Set α} (hS : MeasurableSet S) :
    |R₁.real S - R₂.real S| ≤ √(D / 2) ∧
      (R₁.real S + R₂.real Sᶜ) / 2 ≤ 1 / 2 + √(D / 8) := by
  have hpin := (TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := R₁) (ν := R₂) hS).trans hkl
  have hsq : 2 * (R₁.real S - R₂.real S) ^ 2 ≤ D :=
    (ENNReal.ofReal_le_ofReal_iff hD).mp hpin
  have habs : |R₁.real S - R₂.real S| ≤ √(D / 2) := by
    have h1 : (R₁.real S - R₂.real S) ^ 2 ≤ D / 2 := by linarith
    have h2 : √((R₁.real S - R₂.real S) ^ 2) ≤ √(D / 2) := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq_eq_abs] at h2
  have hcomp : R₂.real Sᶜ = 1 - R₂.real S := by
    rw [probReal_compl_eq_one_sub hS]
  have hsqrt : √(D / 2) / 2 = √(D / 8) := by
    symm
    rw [show D / 8 = (D / 2) / 4 by ring, Real.sqrt_div (by positivity),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨habs, ?_⟩
  rw [hcomp, ← hsqrt]
  have hdiff : R₁.real S - R₂.real S ≤ √(D / 2) := (le_abs_self _).trans habs
  linarith

/-! ### Section 2: Lemma 3.1 (Dependence on Subspace Dimension `k`) -/

/-- The `k`-dimensional isotropic Gaussian law `N(0, σ^2 I_k)` on `Fin k → ℝ`. -/
noncomputable def isoGaussian (k : ℕ) (v : ℝ≥0) : Measure (Fin k → ℝ) :=
  Measure.pi fun _ : Fin k ↦ gaussianReal 0 v

instance isProbabilityMeasure_isoGaussian (k : ℕ) (v : ℝ≥0) :
    IsProbabilityMeasure (isoGaussian k v) := by
  unfold isoGaussian; infer_instance

/-- **Lemma 3.1** (`lemma:k-impossibility`, `main.tex:354-357`, proof `main.tex:490-506`):
for `k ≥ 1`, `σ > 0`, `P₁ = N(0, σ^2 I_k)`, `P₂ = N(0, (σ^2 + 1/k) I_k)`, and swapped joint
distributions `R₁ = P₁ ⊗ P₂`, `R₂ = P₂ ⊗ P₁`:
1. Exact KL divergence: `klDiv R₁ R₂ = ENNReal.ofReal (1 / (2 * (k * σ^4 + σ^2)))` and
   `klDiv R₁ R₂ ≤ ENNReal.ofReal (1 / (2 * k * σ^4))`.
2. Total-variation distance bound: `tvDist R₁ R₂ / 2 ≤ 1 / (2 * σ^2 * √k)`.
3. Testing impossibility: for every measurable test `S ⊆ (Fin k → ℝ) × (Fin k → ℝ)`,
   the symmetric success probability satisfies
   `(R₁.real S + R₂.real Sᶜ) / 2 ≤ 1 / 2 + 1 / (4 * σ^2 * √k)`. -/
theorem lemma_k_impossibility {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) :
    let v₁ : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    let v₂ : ℝ≥0 := ⟨σ ^ 2 + (k : ℝ)⁻¹, by positivity⟩
    let R₁ := (isoGaussian k v₁).prod (isoGaussian k v₂)
    let R₂ := (isoGaussian k v₂).prod (isoGaussian k v₁)
    klDiv R₁ R₂ = ENNReal.ofReal (1 / (2 * ((k : ℝ) * σ ^ 4 + σ ^ 2))) ∧
    klDiv R₁ R₂ ≤ ENNReal.ofReal (1 / (2 * (k : ℝ) * σ ^ 4)) ∧
    tvDist R₁ R₂ / 2 ≤ 1 / (2 * σ ^ 2 * √(k : ℝ)) ∧
    ∀ {S : Set ((Fin k → ℝ) × (Fin k → ℝ))}, MeasurableSet S →
      (R₁.real S + R₂.real Sᶜ) / 2 ≤ 1 / 2 + 1 / (4 * σ ^ 2 * √(k : ℝ)) := by
  intro v₁ v₂ R₁ R₂
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hv₁ : v₁ ≠ 0 := by
    intro h
    have : (v₁ : ℝ) = 0 := congrArg NNReal.toReal h
    change σ ^ 2 = 0 at this
    nlinarith
  have hv₂ : v₂ ≠ 0 := by
    intro h
    have : (v₂ : ℝ) = 0 := congrArg NNReal.toReal h
    change σ ^ 2 + (k : ℝ)⁻¹ = 0 at this
    have : 0 < (k : ℝ)⁻¹ := inv_pos.mpr hk_pos
    nlinarith
  have hkl12 : klDiv (isoGaussian k v₁) (isoGaussian k v₂) =
      ENNReal.ofReal ((k : ℝ) * (Real.log ((v₂ : ℝ) / (v₁ : ℝ)) +
        (v₁ : ℝ) / (v₂ : ℝ) - 1) / 2) := by
    simpa [isoGaussian] using klDiv_pi_gaussianReal (k := k) (fun _ ↦ 0) (fun _ ↦ 0) hv₁ hv₂
  have hkl21 : klDiv (isoGaussian k v₂) (isoGaussian k v₁) =
      ENNReal.ofReal ((k : ℝ) * (Real.log ((v₁ : ℝ) / (v₂ : ℝ)) +
        (v₂ : ℝ) / (v₁ : ℝ) - 1) / 2) := by
    simpa [isoGaussian] using klDiv_pi_gaussianReal (k := k) (fun _ ↦ 0) (fun _ ↦ 0) hv₂ hv₁
  have hv₁p : (0 : ℝ) < (v₁ : ℝ) := by change 0 < σ ^ 2; positivity
  have hv₂p : (0 : ℝ) < (v₂ : ℝ) := by change 0 < σ ^ 2 + (k : ℝ)⁻¹; positivity
  have hnn12 : 0 ≤ (k : ℝ) * (Real.log ((v₂ : ℝ) / (v₁ : ℝ)) + (v₁ : ℝ) / (v₂ : ℝ) - 1) / 2 := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hv₁p hv₂p)
    have hneg : Real.log ((v₁ : ℝ) / (v₂ : ℝ)) = -Real.log ((v₂ : ℝ) / (v₁ : ℝ)) := by
      rw [Real.log_div hv₁p.ne' hv₂p.ne', Real.log_div hv₂p.ne' hv₁p.ne']; ring
    have hinner : 0 ≤ Real.log ((v₂ : ℝ) / (v₁ : ℝ)) + (v₁ : ℝ) / (v₂ : ℝ) - 1 := by linarith
    positivity
  have hnn21 : 0 ≤ (k : ℝ) * (Real.log ((v₁ : ℝ) / (v₂ : ℝ)) + (v₂ : ℝ) / (v₁ : ℝ) - 1) / 2 := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hv₂p hv₁p)
    have hneg : Real.log ((v₂ : ℝ) / (v₁ : ℝ)) = -Real.log ((v₁ : ℝ) / (v₂ : ℝ)) := by
      rw [Real.log_div hv₂p.ne' hv₁p.ne', Real.log_div hv₁p.ne' hv₂p.ne']; ring
    have hinner : 0 ≤ Real.log ((v₁ : ℝ) / (v₂ : ℝ)) + (v₂ : ℝ) / (v₁ : ℝ) - 1 := by linarith
    positivity
  have hkl_exact : klDiv R₁ R₂ = ENNReal.ofReal (1 / (2 * ((k : ℝ) * σ ^ 4 + σ ^ 2))) := by
    rw [show R₁ = (isoGaussian k v₁).prod (isoGaussian k v₂) from rfl,
      show R₂ = (isoGaussian k v₂).prod (isoGaussian k v₁) from rfl,
      TauCeti.klDiv_prod_prod, hkl12, hkl21, ← ENNReal.ofReal_add hnn12 hnn21]
    congr 1
    have hlog_cancel : Real.log ((v₂ : ℝ) / (v₁ : ℝ)) + Real.log ((v₁ : ℝ) / (v₂ : ℝ)) = 0 := by
      rw [Real.log_div hv₂p.ne' hv₁p.ne', Real.log_div hv₁p.ne' hv₂p.ne']; ring
    have hsum : (k : ℝ) * (Real.log ((v₂ : ℝ) / (v₁ : ℝ)) + (v₁ : ℝ) / (v₂ : ℝ) - 1) / 2 +
        (k : ℝ) * (Real.log ((v₁ : ℝ) / (v₂ : ℝ)) + (v₂ : ℝ) / (v₁ : ℝ) - 1) / 2 =
        (k : ℝ) * ((v₁ : ℝ) / (v₂ : ℝ) + (v₂ : ℝ) / (v₁ : ℝ) - 2) / 2 := by
      linear_combination (k : ℝ) / 2 * hlog_cancel
    rw [hsum]
    change (k : ℝ) * (σ ^ 2 / (σ ^ 2 + (k : ℝ)⁻¹) + (σ ^ 2 + (k : ℝ)⁻¹) / σ ^ 2 - 2) / 2 =
      1 / (2 * ((k : ℝ) * σ ^ 4 + σ ^ 2))
    have hden : σ ^ 2 + (k : ℝ)⁻¹ ≠ 0 := by positivity
    have hden2 : (k : ℝ) * σ ^ 4 + σ ^ 2 ≠ 0 := by positivity
    field_simp [hσ.ne', hk_pos.ne', hden, hden2]
    ring
  have hkl_le : klDiv R₁ R₂ ≤ ENNReal.ofReal (1 / (2 * (k : ℝ) * σ ^ 4)) := by
    rw [hkl_exact]
    refine ENNReal.ofReal_le_ofReal ?_
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith [sq_nonneg σ]
  have htv : tvDist R₁ R₂ / 2 ≤ 1 / (2 * σ ^ 2 * √(k : ℝ)) := by
    have hpin := (TauCeti.etvDist_sq_le_two_mul_klDiv (μ := R₁) (ν := R₂)).trans
      (mul_le_mul_of_nonneg_left hkl_le (by positivity))
    have hmul : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / (2 * (k : ℝ) * σ ^ 4)) =
        ENNReal.ofReal (1 / ((k : ℝ) * σ ^ 4)) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; field_simp [hk_pos.ne', hσ.ne']
    rw [hmul] at hpin
    have hsq : tvDist R₁ R₂ ^ 2 ≤ 1 / ((k : ℝ) * σ ^ 4) := by
      have h1 : (etvDist R₁ R₂ ^ 2).toReal ≤ (ENNReal.ofReal (1 / ((k : ℝ) * σ ^ 4))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hpin
      rw [ENNReal.toReal_pow, ← tvDist, ENNReal.toReal_ofReal (by positivity)] at h1
      exact h1
    have htv_nn : 0 ≤ tvDist R₁ R₂ := ENNReal.toReal_nonneg
    have hrhs_sq : (2 * (1 / (2 * σ ^ 2 * √(k : ℝ)))) ^ 2 = 1 / ((k : ℝ) * σ ^ 4) := by
      rw [show 2 * (1 / (2 * σ ^ 2 * √(k : ℝ))) = 1 / (σ ^ 2 * √(k : ℝ)) by
        field_simp [hσ.ne', (Real.sqrt_pos.mpr hk_pos).ne']]
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hk_pos.le]
      ring
    have hrhs_nn : 0 ≤ 2 * (1 / (2 * σ ^ 2 * √(k : ℝ))) := by positivity
    have hle2 : tvDist R₁ R₂ ≤ 2 * (1 / (2 * σ ^ 2 * √(k : ℝ))) := by nlinarith
    linarith
  refine ⟨hkl_exact, hkl_le, htv, fun hS ↦ ?_⟩
  have hacc := (hypothesis_test_accuracy_le_of_klDiv R₁ R₂ (by positivity) hkl_le hS).2
  have hsqrt : √(1 / (2 * (k : ℝ) * σ ^ 4) / 8) = 1 / (4 * σ ^ 2 * √(k : ℝ)) := by
    rw [show 1 / (2 * (k : ℝ) * σ ^ 4) / 8 = 1 / (16 * σ ^ 4 * (k : ℝ)) by ring,
      Real.sqrt_div zero_le_one, Real.sqrt_one,
      show 16 * σ ^ 4 * (k : ℝ) = (4 * σ ^ 2) ^ 2 * (k : ℝ) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rwa [hsqrt] at hacc

/-- **Asymptotic form of Lemma 3.1** (`lemma:k-impossibility`, `main.tex:355`):
if `σ(k) ∈ ω(1 / k^{1/4})`, i.e., `σ k * (k : ℝ) ^ (1 / 4 : ℝ) → ∞` as `k → ∞` (with `σ k > 0`),
then the worst-case optimal distinguishing probability over all measurable tests converges to
random guessing `1 / 2` (equivalently `tvDist R₁ R₂ → 0`). -/
theorem lemma_k_impossibility_tendsto {σ : ℕ → ℝ}
    (hσ_pos : ∀ k, 0 < σ k)
    (hω : Tendsto (fun k : ℕ ↦ σ k * (k : ℝ) ^ (1 / 4 : ℝ)) atTop atTop) :
    Tendsto (fun k : ℕ ↦
      let v₁ : ℝ≥0 := ⟨(σ k) ^ 2, sq_nonneg _⟩
      let v₂ : ℝ≥0 := ⟨(σ k) ^ 2 + (k : ℝ)⁻¹, by positivity⟩
      tvDist ((isoGaussian k v₁).prod (isoGaussian k v₂))
        ((isoGaussian k v₂).prod (isoGaussian k v₁)) / 2) atTop (𝓝 0) := by
  have hsq : Tendsto (fun k : ℕ ↦ (σ k * (k : ℝ) ^ (1 / 4 : ℝ)) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hω
  have hden : Tendsto (fun k : ℕ ↦ 2 * (σ k) ^ 2 * √(k : ℝ)) atTop atTop := by
    have heq : ∀ᶠ k : ℕ in atTop,
        2 * (σ k) ^ 2 * √(k : ℝ) = 2 * (σ k * (k : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hk0]
      norm_num
      rw [Real.sqrt_eq_rpow]
      ring
    exact (hsq.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).congr' (heq.mono fun _ h ↦ h.symm)
  have hbound : Tendsto (fun k : ℕ ↦ 1 / (2 * (σ k) ^ 2 * √(k : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  refine squeeze_zero' (Eventually.of_forall fun k ↦ div_nonneg ENNReal.toReal_nonneg (by norm_num))
    ?_ hbound
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (lemma_k_impossibility hk (hσ_pos k)).2.2.1

/-! ### Section 3: Lemma 3.2 (Dependence on Distance Gap `ε`) -/

/-- The `k`-dimensional shifted isotropic Gaussian `N(c • e₁, σ^2 I_k)` on `Fin k → ℝ`
(putting mean `c` in coordinate `0` and `0` in all other coordinates). -/
noncomputable def shiftedE1Gaussian (k : ℕ) (c : ℝ) (v : ℝ≥0) : Measure (Fin k → ℝ) :=
  Measure.pi fun i : Fin k ↦ gaussianReal (if i.1 = 0 then c else 0) v

instance isProbabilityMeasure_shiftedE1Gaussian (k : ℕ) (c : ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (shiftedE1Gaussian k c v) := by
  unfold shiftedE1Gaussian; infer_instance

/-- **Lemma 3.2** (`lemma:eps-impossibility`, `main.tex:364-367`, proof `main.tex:509-514`):
for `k ≥ 1`, `ε ≥ 0`, `σ > 0`, `P₁ = N(e₁, σ^2 I_k)`, `P₂ = N((1 + ε) e₁, σ^2 I_k)`, and swapped
joint distributions `R₁ = P₁ ⊗ P₂`, `R₂ = P₂ ⊗ P₁`:
1. Exact single-sample KL divergence `D_KL(P₁ ‖ P₂) = ε^2 / (2 σ^2)` (reduces strictly to the
   first coordinate, matching `main.tex:511`).
2. Single-sample total-variation bound `d_TV(P₁, P₂) = tvDist P₁ P₂ / 2 ≤ ε / (2 σ)` (matching
   `main.tex:512`).
3. Pair-distinguishing KL divergence `D_KL(R₁ ‖ R₂) = ε^2 / σ^2`, pair TV bound
   `tvDist R₁ R₂ / 2 ≤ ε / (√2 * σ)`, and testing accuracy upper bound
   `(R₁.real S + R₂.real Sᶜ) / 2 ≤ 1 / 2 + ε / (2 * √2 * σ)` for every measurable test `S`. -/
theorem lemma_eps_impossibility {k : ℕ} (hk : 1 ≤ k) {ε σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 < σ) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    let P₁ := shiftedE1Gaussian k 1 v
    let P₂ := shiftedE1Gaussian k (1 + ε) v
    let R₁ := P₁.prod P₂
    let R₂ := P₂.prod P₁
    klDiv P₁ P₂ = ENNReal.ofReal (ε ^ 2 / (2 * σ ^ 2)) ∧
    tvDist P₁ P₂ / 2 ≤ ε / (2 * σ) ∧
    klDiv R₁ R₂ = ENNReal.ofReal (ε ^ 2 / σ ^ 2) ∧
    tvDist R₁ R₂ / 2 ≤ ε / (√2 * σ) ∧
    ∀ {S : Set ((Fin k → ℝ) × (Fin k → ℝ))}, MeasurableSet S →
      (R₁.real S + R₂.real Sᶜ) / 2 ≤ 1 / 2 + ε / (2 * √2 * σ) := by
  intro v P₁ P₂ R₁ R₂
  have hv : v ≠ 0 := by
    intro h
    have : (v : ℝ) = 0 := congrArg NNReal.toReal h
    change σ ^ 2 = 0 at this
    nlinarith
  have hsum_sq : (∑ i : Fin k, ((if i.1 = 0 then (1 : ℝ) else 0) -
      (if i.1 = 0 then 1 + ε else 0)) ^ 2) = ε ^ 2 := by
    have hterm : ∀ i : Fin k,
        ((if i.1 = 0 then (1 : ℝ) else 0) - (if i.1 = 0 then 1 + ε else 0)) ^ 2 =
          if i = ⟨0, by omega⟩ then ε ^ 2 else 0 := by
      intro i
      by_cases hi : i.1 = 0
      · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi
        simp [hieq]
      · have hine : i ≠ ⟨0, by omega⟩ := fun h ↦ hi (congrArg Fin.val h)
        simp [hi, hine]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum_sq_rev : (∑ i : Fin k, ((if i.1 = 0 then 1 + ε else 0) -
      (if i.1 = 0 then (1 : ℝ) else 0)) ^ 2) = ε ^ 2 := by
    have hterm : ∀ i : Fin k,
        ((if i.1 = 0 then 1 + ε else 0) - (if i.1 = 0 then (1 : ℝ) else 0)) ^ 2 =
          ((if i.1 = 0 then (1 : ℝ) else 0) - (if i.1 = 0 then 1 + ε else 0)) ^ 2 :=
      fun i ↦ by ring
    simp_rw [hterm]
    exact hsum_sq
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  have hkl12 : klDiv P₁ P₂ = ENNReal.ofReal (ε ^ 2 / (2 * σ ^ 2)) := by
    have h := klDiv_pi_gaussianReal (k := k)
      (fun i : Fin k ↦ if i.1 = 0 then (1 : ℝ) else 0)
      (fun i : Fin k ↦ if i.1 = 0 then 1 + ε else 0) hv hv
    rw [div_self (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)).ne', Real.log_one, hv_coe] at h
    simpa [P₁, P₂, shiftedE1Gaussian, hsum_sq] using h
  have hkl21 : klDiv P₂ P₁ = ENNReal.ofReal (ε ^ 2 / (2 * σ ^ 2)) := by
    have h := klDiv_pi_gaussianReal (k := k)
      (fun i : Fin k ↦ if i.1 = 0 then 1 + ε else 0)
      (fun i : Fin k ↦ if i.1 = 0 then (1 : ℝ) else 0) hv hv
    rw [div_self (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)).ne', Real.log_one, hv_coe] at h
    simpa [P₁, P₂, shiftedE1Gaussian, hsum_sq_rev] using h
  have hklR : klDiv R₁ R₂ = ENNReal.ofReal (ε ^ 2 / σ ^ 2) := by
    rw [show R₁ = P₁.prod P₂ from rfl, show R₂ = P₂.prod P₁ from rfl,
      TauCeti.klDiv_prod_prod, hkl12, hkl21, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have htv_single : tvDist P₁ P₂ / 2 ≤ ε / (2 * σ) := by
    have hpin := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := P₁) (ν := P₂)
    rw [hkl12, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)] at hpin
    have hsq : tvDist P₁ P₂ ^ 2 ≤ (ε / σ) ^ 2 := by
      have h1 : (etvDist P₁ P₂ ^ 2).toReal ≤
          (ENNReal.ofReal (2 * (ε ^ 2 / (2 * σ ^ 2)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hpin
      rw [ENNReal.toReal_pow, ← tvDist, ENNReal.toReal_ofReal (by positivity)] at h1
      calc tvDist P₁ P₂ ^ 2 ≤ 2 * (ε ^ 2 / (2 * σ ^ 2)) := h1
        _ = (ε / σ) ^ 2 := by field_simp [hσ.ne']
    have htv_nn : 0 ≤ tvDist P₁ P₂ := ENNReal.toReal_nonneg
    have hrhs_nn : 0 ≤ ε / σ := by positivity
    have hle : tvDist P₁ P₂ ≤ ε / σ := by nlinarith
    calc tvDist P₁ P₂ / 2 ≤ (ε / σ) / 2 := by linarith
      _ = ε / (2 * σ) := by ring
  have htv_pair : tvDist R₁ R₂ / 2 ≤ ε / (√2 * σ) := by
    have hpin := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := R₁) (ν := R₂)
    rw [hklR, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)] at hpin
    have hsq : tvDist R₁ R₂ ^ 2 ≤ (2 * (ε / (√2 * σ))) ^ 2 := by
      have h1 : (etvDist R₁ R₂ ^ 2).toReal ≤
          (ENNReal.ofReal (2 * (ε ^ 2 / σ ^ 2))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hpin
      rw [ENNReal.toReal_pow, ← tvDist, ENNReal.toReal_ofReal (by positivity)] at h1
      calc tvDist R₁ R₂ ^ 2 ≤ 2 * (ε ^ 2 / σ ^ 2) := h1
        _ = (2 * (ε / (√2 * σ))) ^ 2 := by
            rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            field_simp [hσ.ne']
    have htv_nn : 0 ≤ tvDist R₁ R₂ := ENNReal.toReal_nonneg
    have hrhs_nn : 0 ≤ 2 * (ε / (√2 * σ)) := by positivity
    have hle : tvDist R₁ R₂ ≤ 2 * (ε / (√2 * σ)) := by nlinarith
    linarith
  refine ⟨hkl12, htv_single, hklR, htv_pair, fun hS ↦ ?_⟩
  have hacc := (hypothesis_test_accuracy_le_of_klDiv R₁ R₂ (by positivity) hklR.le hS).2
  have hsqrt : √(ε ^ 2 / σ ^ 2 / 8) = ε / (2 * √2 * σ) := by
    rw [show ε ^ 2 / σ ^ 2 / 8 = (ε / (2 * √2 * σ)) ^ 2 by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring, Real.sqrt_sq (by positivity)]
  rwa [hsqrt] at hacc

/-- **Asymptotic form of Lemma 3.2** (`lemma:eps-impossibility`, `main.tex:365`):
if `σ ∈ ω(ε)`, i.e., `ε / σ → 0` (along any filter `l` with `0 ≤ ε` and `0 < σ`), then
the total-variation distance between the paired distributions `R₁` and `R₂` converges to `0`. -/
theorem lemma_eps_impossibility_tendsto {ι : Type*} {l : Filter ι} {k : ℕ} (hk : 1 ≤ k)
    {ε σ : ι → ℝ} (hε : ∀ i, 0 ≤ ε i) (hσ : ∀ i, 0 < σ i)
    (hω : Tendsto (fun i ↦ ε i / σ i) l (𝓝 0)) :
    Tendsto (fun i ↦
      let v : ℝ≥0 := ⟨(σ i) ^ 2, sq_nonneg _⟩
      let P₁ := shiftedE1Gaussian k 1 v
      let P₂ := shiftedE1Gaussian k (1 + ε i) v
      tvDist (P₁.prod P₂) (P₂.prod P₁) / 2) l (𝓝 0) := by
  have hbound : Tendsto (fun i ↦ ε i / (√2 * σ i)) l (𝓝 0) := by
    have h1 : (fun i ↦ ε i / (√2 * σ i)) = fun i ↦ (ε i / σ i) / √2 := by
      ext i; ring
    rw [h1]
    simpa using hω.div_const √2
  refine squeeze_zero (fun i ↦ div_nonneg ENNReal.toReal_nonneg (by norm_num)) (fun i ↦ ?_) hbound
  exact (lemma_eps_impossibility hk (hε i) (hσ i)).2.2.2.1

end Papers.arxiv_2604_03831
