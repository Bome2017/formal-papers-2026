module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Hore, Rina Foygel Barber,
   "Distribution-free certificate of similarity between distributions with blurred total
   variation distance", arXiv:2602.05862 (v3), https://arxiv.org/abs/2602.05862. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05862.Empirical
public import Papers.arxiv_2602_05862.TVProperties
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Empirical Convergence and Expected Empirical Bounds for Blurred TV

Formalizes `lem:dtvh_via_coupling` (1-Wasserstein coupling bound),
`thm:blurred_TV_convergence_with_rate` (with moment corollary),
`thm:blurred_TV_convergence_asymptotic`, `prop:E_inequality`, and `lem:bounding_TV_bw_emp_and_orig`
(`main.tex`, `arXiv:2602.05862v3`).

## Main declarations

- `Papers.«arxiv-2602.05862».lem_dtvh_via_coupling`,
  `Papers.«arxiv-2602.05862».lem_dtvh_via_coupling_ennreal`
- `Papers.«arxiv-2602.05862».blurredTvDist_emp_integral_le`,
  `Papers.«arxiv-2602.05862».thm_blurred_TV_convergence_with_rate`,
  `Papers.«arxiv-2602.05862».blurredTvDist_emp_integral_le_of_moment`
- `Papers.«arxiv-2602.05862».thm_blurred_TV_convergence_asymptotic`
- `Papers.«arxiv-2602.05862».blurredTvDist_le_integral_emp`,
  `Papers.«arxiv-2602.05862».integral_blurredTvDist_emp_le_split`,
  `Papers.«arxiv-2602.05862».integral_blurredTvDist_emp_antitone`,
  `Papers.«arxiv-2602.05862».integral_blurredTvDist_split_le_emp`,
  `Papers.«arxiv-2602.05862».lem_bounding_TV_bw_emp_and_orig`,
  `Papers.«arxiv-2602.05862».integral_blurredTvDist_emp_le_add_split`,
  `Papers.«arxiv-2602.05862».prop_E_inequality`

## Source correspondence

- `main.tex` (`arXiv:2602.05862v3`):
  - `lem:dtvh_via_coupling`: `lem_dtvh_via_coupling`, `lem_dtvh_via_coupling_ennreal`.
  - `\label{thm:blurred_TV_convergence_with_rate}`: `thm_blurred_TV_convergence_with_rate`,
    `blurredTvDist_emp_integral_le_of_moment`.
  - `\label{thm:blurred_TV_convergence_asymptotic}`: `thm_blurred_TV_convergence_asymptotic`.
  - `\label{prop:E_inequality}`: `blurredTvDist_le_integral_emp`,
    `integral_blurredTvDist_emp_le_add_split`, `prop_E_inequality`.
  - `\label{lem:bounding_TV_bw_emp_and_orig}` (`\eqref{eq:dtvh_dec_in_n}`):
    `integral_blurredTvDist_emp_le_split`, `integral_blurredTvDist_emp_antitone`,
    `integral_blurredTvDist_split_le_emp`, `lem_bounding_TV_bw_emp_and_orig`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_05862

section CommonHelpers

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma integrable_of_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) (C : ℝ)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C <| Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]; exact (hb x).2

private lemma integrable_blurredTvDist_of_m {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {d : ℕ} {μ₁ μ₂ : α → Measure (Euc d)}
    (h₁ : ∀ a, IsProbabilityMeasure (μ₁ a)) (h₂ : ∀ a, IsProbabilityMeasure (μ₂ a))
    {ψ : Euc d → ℝ} (hψ : IsKernel d ψ) {h : ℝ}
    (hm : Measurable fun a ↦ blurredTvDist (μ₁ a) (μ₂ a) ψ h) :
    Integrable (fun a ↦ blurredTvDist (μ₁ a) (μ₂ a) ψ h) ν :=
  integrable_of_bdd ν hm 1 fun a ↦
    have := h₁ a; have := h₂ a; ⟨blurredTvDist_nonneg, blurredTvDist_le_one _ _ hψ h⟩

private lemma integrable_blurredTvDist_emp_right {d n : ℕ} (hn : 1 ≤ n)
    (P Q : Measure (Euc d)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ψ : Euc d → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    Integrable (fun x : Fin n → Euc d ↦ blurredTvDist (empMeasure x) Q ψ h) (iidLaw n P) :=
  integrable_blurredTvDist_of_m (iidLaw n P) (isProbabilityMeasure_empMeasure hn)
    (fun _ ↦ inferInstance) hψ (measurable_blurredTvDist_emp_measure hn Q hψ hh)

private lemma integrable_blurredTvDist_emp_pair {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (P Q : Measure (Euc d)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ψ : Euc d → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    Integrable (fun p : (Fin n → Euc d) × (Fin m → Euc d) ↦
        blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h) (twoSampleLaw n m P Q) :=
  integrable_blurredTvDist_of_m (twoSampleLaw n m P Q)
    (fun p ↦ isProbabilityMeasure_empMeasure hn p.1)
    (fun p ↦ isProbabilityMeasure_empMeasure hm p.2) hψ (measurable_blurredTvDist_emp hn hm hψ hh)

private lemma mp_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} {μ : Measure α} {ν : Measure β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : Measurable g) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable]

private lemma integral_const_add_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (c : ℝ) {f : α → ℝ} (hf : Integrable f μ) :
    ∫ x, (c + f x) ∂μ = c + ∫ x, f x ∂μ := by
  rw [integral_add (integrable_const c) hf, integral_const, probReal_univ, smul_eq_mul, one_mul]

end CommonHelpers

/-! ### 1. Coupling Bound via 1-Wasserstein Distance (`lem:dtvh_via_coupling`) -/

section CouplingBound

private lemma probTvDist_dirac_scaled_eq {d : ℕ} {ψ : Euc d → ℝ} (hψ : IsKernel d ψ) {h : ℝ}
    (hh : 0 < h) (x y : Euc d) :
    probTvDist (Measure.dirac x ∗ scaledKernelMeasure ψ h)
        (Measure.dirac y ∗ scaledKernelMeasure ψ h) =
      probTvDist (Measure.dirac (h⁻¹ • x) ∗ kernelMeasure ψ)
        (Measure.dirac (h⁻¹ • y) ∗ kernelMeasure ψ) := by
  have := hψ.isProbabilityMeasure_kernelMeasure
  have := hψ.isProbabilityMeasure_scaledKernelMeasure h
  let e : Euc d ≃ᵐ Euc d := ⟨⟨(h⁻¹ • ·), (h • ·), fun _ ↦ by simp [hh.ne'],
    fun _ ↦ by simp [hh.ne']⟩, (continuous_const_smul h⁻¹).measurable,
    (continuous_const_smul h).measurable⟩
  have hk_map : (scaledKernelMeasure ψ h).map e = kernelMeasure ψ := by
    rw [scaledKernelMeasure_def, Measure.map_map e.measurable (continuous_const_smul h).measurable]
    convert Measure.map_id using 2; ext z; simp [e, hh.ne']
  have hmap (a : Euc d) : (Measure.dirac a ∗ scaledKernelMeasure ψ h).map e =
      Measure.dirac (e a) ∗ kernelMeasure ψ := by
    rw [Measure.dirac_conv, Measure.dirac_conv,
      Measure.map_map e.measurable (measurable_const_add a), ← hk_map,
      Measure.map_map (measurable_const_add (e a)) e.measurable]
    congr 1; ext z; simp [e, smul_add]
  rw [← probTvDist_map_eq_of_measurableEquiv e, hmap x, hmap y]; rfl

/-- Coupling upper bound for blurred TV in terms of 1-Wasserstein distance
(`lem:dtvh_via_coupling`). -/
theorem lem_dtvh_via_coupling {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ (P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))),
      [IsProbabilityMeasure P₀] → [IsProbabilityMeasure P₁] →
        TauCeti.wassersteinEDist 1 P₀ P₁ ≠ ⊤ →
          blurredTvDist P₀ P₁ ψ h ≤ ε + (TauCeti.wassersteinEDist 1 P₀ P₁).toReal / r := by
  obtain ⟨r₀, hr₀, hball⟩ := exists_pos_forall_norm_sub_le_probTvDist_dirac_conv hψ hε
  refine ⟨h * r₀, mul_pos hh hr₀, fun P₀ P₁ _ _ hw ↦ ?_⟩
  let E := Euc d; have hr_pos := mul_pos hh hr₀
  have := hψ.isProbabilityMeasure_kernelMeasure
  have := hψ.isProbabilityMeasure_scaledKernelMeasure h
  obtain ⟨π, hπ, hπ_eq⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    one_ne_zero ENNReal.one_ne_top P₀ P₁ ⟨P₀.prod P₁, ⟨Measure.fst_prod, Measure.snd_prod⟩⟩
  have hpi_prob : IsProbabilityMeasure π :=
    ⟨by simpa [hπ.fst_eq] using (Measure.fst_apply (ρ := π) MeasurableSet.univ).symm⟩
  have haesm : AEStronglyMeasurable (fun z : E × E ↦ z.1 - z.2) π :=
    (continuous_fst.sub continuous_snd).aestronglyMeasurable
  have hlint : ∫⁻ z : E × E, ‖z.1 - z.2‖ₑ ∂π = TauCeti.wassersteinEDist 1 P₀ P₁ := by
    rw [← eLpNorm_one_eq_lintegral_eNorm haesm, eLpNorm_sub_eq_eLpNorm_edist, hπ_eq]
  have hint_n : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖) π :=
    ⟨haesm.norm, by simp_rw [HasFiniteIntegral, eNorm_norm, hlint]; exact hw.lt_top⟩
  have hint_eq : ∫ z : E × E, ‖z.1 - z.2‖ ∂π = (TauCeti.wassersteinEDist 1 P₀ P₁).toReal := by
    have hof := ofReal_integral_eq_lintegral_ofReal hint_n
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
    simp_rw [ofReal_norm, hlint] at hof
    rw [← hof, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  let φ : E × E → ℝ := fun p ↦ probTvDist (Measure.dirac p.1 ∗ scaledKernelMeasure ψ h)
    (Measure.dirac p.2 ∗ scaledKernelMeasure ψ h)
  have hφ_m : Measurable φ := by
    have hfn : φ = fun p ↦
        probTvDist (Measure.dirac (h⁻¹ • (p.1 - p.2)) ∗ kernelMeasure ψ) (kernelMeasure ψ) := by
      ext p; dsimp only [φ]
      rw [probTvDist_dirac_scaled_eq hψ hh, probTvDist_dirac_conv_dirac_conv, smul_sub]
    exact hfn ▸ ((continuous_probTvDist_dirac_conv_self hψ).comp
      ((continuous_const_smul h⁻¹).comp (continuous_fst.sub continuous_snd))).measurable
  have hφ_int := integrable_of_bdd π hφ_m 1 fun _ ↦ ⟨probTvDist_nonneg _ _, probTvDist_le_one _ _⟩
  have hpt (p : E × E) : φ p ≤ ε + ‖p.1 - p.2‖ / (h * r₀) := by
    by_cases hle : ‖p.1 - p.2‖ ≤ h * r₀
    · have hsc : ‖h⁻¹ • p.1 - h⁻¹ • p.2‖ ≤ r₀ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le), inv_mul_le_iff₀ hh]
        exact hle
      dsimp only [φ]; rw [probTvDist_dirac_scaled_eq hψ hh]
      linarith [hball _ _ hsc, div_nonneg (norm_nonneg (p.1 - p.2)) hr_pos.le]
    · have : 1 ≤ ‖p.1 - p.2‖ / (h * r₀) := (one_le_div hr_pos).2 (not_le.1 hle).le
      linarith [probTvDist_le_one (Measure.dirac p.1 ∗ scaledKernelMeasure ψ h)
        (Measure.dirac p.2 ∗ scaledKernelMeasure ψ h)]
  refine ((blurredTvDist_of_pos P₀ P₁ ψ hh).symm ▸
    probTvDist_conv_le_integral_coupling P₀ P₁ _ π hπ.fst_eq hπ.snd_eq hφ_int).trans ?_
  have hsum_int : Integrable (fun p : E × E ↦ ε + ‖p.1 - p.2‖ / (h * r₀)) π :=
    (integrable_const ε).add (hint_n.div_const _)
  exact (integral_mono hφ_int hsum_int hpt).trans_eq
    (by rw [integral_const_add_prob π ε (hint_n.div_const _), integral_div, hint_eq])

/-- `ℝ≥0∞`-valued coupling upper bound for blurred TV (`\label{lem:dtvh_via_coupling}`). -/
theorem lem_dtvh_via_coupling_ennreal {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ (P₀ P₁ : Measure (EuclideanSpace ℝ (Fin d))),
      [IsProbabilityMeasure P₀] → [IsProbabilityMeasure P₁] →
        ENNReal.ofReal (blurredTvDist P₀ P₁ ψ h) ≤
          ENNReal.ofReal ε + TauCeti.wassersteinEDist 1 P₀ P₁ / ENNReal.ofReal r := by
  obtain ⟨r, hr, hbound⟩ := lem_dtvh_via_coupling hψ hh hε
  refine ⟨r, hr, fun P₀ P₁ _ _ ↦ ?_⟩
  by_cases hw : TauCeti.wassersteinEDist 1 P₀ P₁ = ⊤
  · rw [hw, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, add_top]; exact le_top
  · exact (ENNReal.ofReal_le_ofReal (hbound P₀ P₁ hw)).trans_eq (by
      rw [ENNReal.ofReal_add hε.le (div_nonneg ENNReal.toReal_nonneg hr.le),
        ENNReal.ofReal_div_of_pos hr, ENNReal.ofReal_toReal hw])

end CouplingBound

/-! ### 2. Quantitative Empirical Convergence (`thm:blurred_TV_convergence_with_rate`) -/

section QuantitativeConvergence

private lemma scaledKernel_bounds {d : ℕ} {ψ : Euc d → ℝ} (hψ : IsKernel d ψ) {B : ℝ}
    (hB : ∀ x, ψ x ≤ B) {h : ℝ} (hh : 0 < h) (u : Euc d) :
    0 ≤ scaledKernel d ψ h u ∧ scaledKernel d ψ h u ≤ B / h ^ d := by
  rw [scaledKernel_def]; have hinv : 0 ≤ h⁻¹ ^ d := pow_nonneg (inv_pos.2 hh).le d
  exact ⟨mul_nonneg hinv (hψ.nonneg _), (mul_le_mul_of_nonneg_left (hB _) hinv).trans_eq
    (by rw [inv_pow, mul_comm, div_eq_mul_inv])⟩

private lemma blurredDensity_le_div {d : ℕ} (R : Measure (Euc d)) [IsProbabilityMeasure R]
    {ψ : Euc d → ℝ} (hψ : IsKernel d ψ) {B : ℝ} (hB : ∀ x, ψ x ≤ B) {h : ℝ} (hh : 0 < h)
    (z : Euc d) : blurredDensity R ψ h z ≤ B / h ^ d := by
  have hint := integrable_of_bdd R
    ((isKernel_scaledKernel hψ hh).measurable.comp (measurable_const.sub measurable_id))
    (B / h ^ d) fun x ↦ scaledKernel_bounds hψ hB hh (z - x)
  rw [blurredDensity_def]
  exact (integral_mono hint (integrable_const _)
    fun x ↦ (scaledKernel_bounds hψ hB hh (z - x)).2).trans_eq (by simp)

private lemma sq_integral_le_integral_sq_prob {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {f : α → ℝ} (hf : Integrable f ν)
    (hf2 : Integrable (fun x ↦ f x ^ 2) ν) : (∫ x, f x ∂ν) ^ 2 ≤ ∫ x, f x ^ 2 ∂ν := by
  set c : ℝ := ∫ x, f x ∂ν; have h1 := integral_sub hf2 (hf.const_mul (2 * c))
  have h2 := integral_add (hf2.sub (hf.const_mul (2 * c))) (integrable_const (c ^ 2))
  dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2
  have hnn : 0 ≤ ∫ x, (f x ^ 2 - 2 * c * f x + c ^ 2) ∂ν :=
    integral_nonneg fun x ↦ (sq_nonneg (f x - c)).trans_eq (by ring)
  rw [h2, h1, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hnn
  change 0 ≤ (∫ x, f x ^ 2 ∂ν) - 2 * c * c + c ^ 2 at hnn; linarith

private lemma emp_blurredDensity_sub_sq_integral_le {d n : ℕ} (hn : 1 ≤ n) (P : Measure (Euc d))
    [IsProbabilityMeasure P] {ψ : Euc d → ℝ} (hψ : IsKernel d ψ) {B : ℝ} (hB : ∀ x, ψ x ≤ B)
    {h : ℝ} (hh : 0 < h) (z : Euc d) :
    ∫ x : Fin n → Euc d,
        (blurredDensity (empMeasure x) ψ h z - blurredDensity P ψ h z) ^ 2 ∂iidLaw n P ≤
      (B / h ^ d) ^ 2 / (n : ℝ) := by
  let g : Euc d → ℝ := fun u ↦ scaledKernel d ψ h (z - u)
  have hg_b (u : Euc d) := scaledKernel_bounds hψ hB hh (z - u)
  have hg_m : Measurable g :=
    (isKernel_scaledKernel hψ hh).measurable.comp (measurable_const.sub measurable_id)
  set μ : ℝ := ∫ u, g u ∂P; have hμ_eq : blurredDensity P ψ h z = μ := blurredDensity_def P ψ h z
  let Y : Euc d → ℝ := fun u ↦ g u - μ; have hY_m : Measurable Y := hg_m.sub measurable_const
  have hY_b (u : Euc d) : |Y u| ≤ B / h ^ d :=
    have : μ ≤ B / h ^ d := hμ_eq ▸ blurredDensity_le_div P hψ hB hh z
    have : 0 ≤ μ := integral_nonneg fun v ↦ (hg_b v).1
    abs_le.2 ⟨by linarith [(hg_b u).1], by linarith [(hg_b u).2]⟩
  have hY_mean : ∫ u, Y u ∂P = 0 := by
    rw [integral_sub (integrable_of_bdd P hg_m (B / h ^ d) hg_b) (integrable_const μ),
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hsq (x : Fin n → Euc d) :
      (blurredDensity (empMeasure x) ψ h z - blurredDensity P ψ h z) ^ 2 =
        (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, Y (x i) * Y (x j) := by
    have hd : blurredDensity (empMeasure x) ψ h z - blurredDensity P ψ h z =
        (n : ℝ)⁻¹ * ∑ i : Fin n, Y (x i) := by
      rw [blurredDensity_empMeasure, hμ_eq]
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn_ne]; rfl
    rw [hd, mul_pow, sq (∑ i : Fin n, Y (x i)), Finset.sum_mul_sum]
  have hpi (i j : Fin n) : Integrable (fun x : Fin n → Euc d ↦ Y (x i) * Y (x j)) (iidLaw n P) :=
    Integrable.of_bound ((hY_m.comp (measurable_pi_apply i)).mul
      (hY_m.comp (measurable_pi_apply j))).aestronglyMeasurable ((B / h ^ d) ^ 2) <|
      Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (hY_b _) (hY_b _) (abs_nonneg _) ((hg_b 0).1.trans (hg_b 0).2)
  have htm (i : Fin n) : (∫ x : Fin n → Euc d, ∑ j : Fin n, Y (x i) * Y (x j) ∂iidLaw n P) =
      ∫ u, Y u ^ 2 ∂P := by
    rw [integral_finsetSum _ fun j _ ↦ hpi i j, Finset.sum_eq_single i (fun j _ hji ↦ by
      have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ P) hji.symm
      rw [← iidLaw_def] at hmp
      have h := mp_integral hmp (g := fun q : Euc d × Euc d ↦ Y q.1 * Y q.2)
        ((hY_m.comp measurable_fst).mul (hY_m.comp measurable_snd))
      rwa [integral_prod_mul, hY_mean, mul_zero] at h) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ P) i; rw [← iidLaw_def] at hmp
    simpa [sq] using mp_integral hmp (hY_m.mul hY_m)
  have hvar : ∫ x : Fin n → Euc d, (blurredDensity (empMeasure x) ψ h z -
      blurredDensity P ψ h z) ^ 2 ∂iidLaw n P = (n : ℝ)⁻¹ * ∫ u, Y u ^ 2 ∂P := by
    simp_rw [hsq, integral_const_mul]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hpi i j]
    simp_rw [htm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]
  have hY2_b (u : Euc d) : 0 ≤ Y u ^ 2 ∧ Y u ^ 2 ≤ (B / h ^ d) ^ 2 :=
    ⟨sq_nonneg _, by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hY_b u) 2⟩
  rw [hvar, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((integral_mono (integrable_of_bdd P (hY_m.pow_const 2) _ hY2_b)
    (integrable_const _) fun u ↦ (hY2_b u).2).trans_eq (by simp)) (inv_nonneg.2 (Nat.cast_nonneg n))

/-- Quantitative convergence bound for empirical blurred total variation over any finite-volume
measurable set `A`. -/
theorem blurredTvDist_emp_integral_le {d n : ℕ} (hn : 1 ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {B : ℝ} (hB : ∀ x, ψ x ≤ B)
    {h : ℝ} (hh : 0 < h) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (hA_vol : volume A ≠ ⊤) :
    ∫ x : Fin n → EuclideanSpace ℝ (Fin d), blurredTvDist (empMeasure x) P ψ h ∂iidLaw n P ≤
      B * (volume A).toReal / h ^ d / √(n : ℝ) + (P ∗ scaledKernelMeasure ψ h).real Aᶜ := by
  let E := Euc d; let Pn := Fin n → E; have hk := isKernel_scaledKernel hψ hh
  let F : Pn → E → ℝ := fun x z ↦
    max (blurredDensity P ψ h z - blurredDensity (empMeasure x) ψ h z) 0
  have hF_nn (x : Pn) (z : E) : 0 ≤ F x z := le_max_right _ _
  have hF_P (x : Pn) (z : E) : F x z ≤ blurredDensity P ψ h z :=
    max_le (sub_le_self _ (blurredDensity_nonneg _ hψ hh z)) (blurredDensity_nonneg P hψ hh z)
  have hM_nn : 0 ≤ B / h ^ d :=
    (scaledKernel_bounds hψ hB hh 0).1.trans (scaledKernel_bounds hψ hB hh 0).2
  have hF_M (x : Pn) (z : E) : F x z ≤ B / h ^ d :=
    (hF_P x z).trans (blurredDensity_le_div P hψ hB hh z)
  have hbd_j : Measurable fun q : Pn × E ↦ blurredDensity (empMeasure q.1) ψ h q.2 := by
    simp_rw [blurredDensity_empMeasure]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      hk.measurable.comp (measurable_snd.sub ((measurable_pi_apply i).comp measurable_fst)))
  have hF_j : Measurable (Function.uncurry F) :=
    (((measurable_blurredDensity P hψ hh).comp measurable_snd).sub hbd_j).max measurable_const
  have : IsFiniteMeasure (volume.restrict A) := ⟨by simp [hA_vol.lt_top]⟩
  have hF_pi : Integrable (Function.uncurry F) ((iidLaw n P).prod (volume.restrict A)) :=
    Integrable.of_bound hF_j.aestronglyMeasurable (B / h ^ d) (Eventually.of_forall fun q ↦ by
      dsimp only [Function.uncurry]; rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn q.1 q.2)]
      exact hF_M q.1 q.2)
  have hblur (x : Pn) : blurredTvDist (empMeasure x) P ψ h ≤
      (P ∗ scaledKernelMeasure ψ h).real Aᶜ + ∫ z in A, F x z := by
    have := isProbabilityMeasure_empMeasure hn x
    have hF_xi : Integrable (F x) volume :=
      ((integrable_blurredDensity P hψ hh).sub (integrable_blurredDensity _ hψ hh)).pos_part
    have hset : (P ∗ scaledKernelMeasure ψ h).real Aᶜ = ∫ z in Aᶜ, blurredDensity P ψ h z := by
      rw [conv_scaledKernelMeasure_eq_withDensity P hψ hh, measureReal_def,
        withDensity_apply _ hA.compl, ← ofReal_integral_eq_lintegral_ofReal
          (integrable_blurredDensity P hψ hh).integrableOn
          (Eventually.of_forall fun z ↦ blurredDensity_nonneg P hψ hh z),
        ENNReal.toReal_ofReal
          (setIntegral_nonneg hA.compl fun z _ ↦ blurredDensity_nonneg P hψ hh z)]
    rw [blurredTvDist_comm, blurredTvDist_eq_integral_posPart P (empMeasure x) hψ hh,
      ← integral_add_compl hA hF_xi, hset, add_comm]
    exact add_le_add (setIntegral_mono_on hF_xi.integrableOn
      (integrable_blurredDensity P hψ hh).integrableOn hA.compl fun z _ ↦ hF_P x z) le_rfl
  have hinner (z : E) : ∫ x : Pn, F x z ∂iidLaw n P ≤ B / h ^ d / √(n : ℝ) := by
    have hFzm : Measurable fun x : Pn ↦ F x z := hF_j.comp measurable_prodMk_right
    have hFz_i := integrable_of_bdd (iidLaw n P) hFzm (B / h ^ d) fun x ↦ ⟨hF_nn x z, hF_M x z⟩
    have hFz2_i := integrable_of_bdd (iidLaw n P) (hFzm.pow_const 2) ((B / h ^ d) ^ 2)
      fun x ↦ ⟨sq_nonneg _, pow_le_pow_left₀ (hF_nn x z) (hF_M x z) 2⟩
    have hdiff_i : Integrable (fun x : Pn ↦
        (blurredDensity (empMeasure x) ψ h z - blurredDensity P ψ h z) ^ 2) (iidLaw n P) :=
      integrable_of_bdd _ (((hbd_j.comp measurable_prodMk_right).sub measurable_const).pow_const 2)
        ((B / h ^ d) ^ 2) fun x ↦ by
          have := isProbabilityMeasure_empMeasure hn x; refine ⟨sq_nonneg _, ?_⟩
          rw [sq_le_sq, abs_of_nonneg hM_nn, abs_le]
          exact ⟨by linarith [blurredDensity_nonneg (empMeasure x) hψ hh z,
              blurredDensity_le_div P hψ hB hh z],
            by linarith [blurredDensity_le_div (empMeasure x) hψ hB hh z,
              blurredDensity_nonneg P hψ hh z]⟩
    have hsq : (∫ x : Pn, F x z ∂iidLaw n P) ^ 2 ≤ (B / h ^ d) ^ 2 / (n : ℝ) :=
      (sq_integral_le_integral_sq_prob _ hFz_i hFz2_i).trans
        ((integral_mono hFz2_i hdiff_i fun x ↦ by
          have hle : F x z ≤ |blurredDensity (empMeasure x) ψ h z - blurredDensity P ψ h z| := by
            dsimp only [F]; rw [abs_sub_comm]; exact max_le (le_abs_self _) (abs_nonneg _)
          exact (pow_le_pow_left₀ (hF_nn x z) hle 2).trans_eq (sq_abs _)).trans
          (emp_blurredDensity_sub_sq_integral_le hn P hψ hB hh z))
    exact le_of_sq_le_sq (by simpa [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)] using hsq)
      (div_nonneg hM_nn (Real.sqrt_nonneg n))
  have hinter_A : (∫ x : Pn, (∫ z in A, F x z) ∂iidLaw n P) ≤
      B * (volume A).toReal / h ^ d / √(n : ℝ) := by
    rw [integral_integral_swap hF_pi]
    exact (integral_mono hF_pi.integral_prod_right (integrable_const _) hinner).trans_eq
      (by rw [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul]; ring)
  have hmono := (integral_mono (integrable_blurredTvDist_emp_right hn P P hψ hh)
    ((integrable_const _).add hF_pi.integral_prod_left) hblur).trans_eq
    (integral_const_add_prob (iidLaw n P) _ hF_pi.integral_prod_left)
  dsimp only [Function.uncurry] at hmono; linarith

/-- Quantitative convergence theorem for empirical blurred TV
(`\label{thm:blurred_TV_convergence_with_rate}`). -/
theorem thm_blurred_TV_convergence_with_rate {d n : ℕ} (hn : 1 ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {B : ℝ} (hB : ∀ x, ψ x ≤ B)
    {h : ℝ} (hh : 0 < h) :
    ∫ x : Fin n → EuclideanSpace ℝ (Fin d), blurredTvDist (empMeasure x) P ψ h ∂iidLaw n P ≤
      sInf { r : ℝ | ∃ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A ∧ volume A ≠ ⊤ ∧
        r = B * (volume A).toReal / h ^ d / √(n : ℝ) +
          (P ∗ scaledKernelMeasure ψ h).real Aᶜ } :=
  le_csInf ⟨(P ∗ scaledKernelMeasure ψ h).real (∅ : Set _)ᶜ, ∅, .empty, by simp, by simp⟩
    fun _ ⟨_, hA, hA_vol, hr⟩ ↦ hr ▸ blurredTvDist_emp_integral_le hn P hψ hB hh hA hA_vol

/-- Moment-rate corollary of `thm:blurred_TV_convergence_with_rate`. -/
theorem blurredTvDist_emp_integral_le_of_moment {d n : ℕ} (hn : 1 ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {B : ℝ} (hB : ∀ x, ψ x ≤ B)
    {h q Mq : ℝ} (hh : 0 < h) (hq : 0 < q) (hMq : 0 ≤ Mq)
    (hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ q) (P ∗ scaledKernelMeasure ψ h))
    (hmom :
      (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ q ∂(P ∗ scaledKernelMeasure ψ h)) ^ (1 / q) ≤ Mq) :
    ∫ x : Fin n → EuclideanSpace ℝ (Fin d), blurredTvDist (empMeasure x) P ψ h ∂iidLaw n P ≤
      (n : ℝ) ^ (-(q / (2 * ((d : ℝ) + q)))) * 2 * Mq ^ ((d : ℝ) * q / ((d : ℝ) + q)) *
        (B * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal / h ^ d) ^
          (q / ((d : ℝ) + q)) := by
  let E := Euc d; have := hψ.isProbabilityMeasure_scaledKernelMeasure h
  have hB_pos : 0 < B := by_contra fun hB0 ↦ by
    have hψ0 : ∀ x, ψ x = 0 := fun x ↦ le_antisymm ((hB x).trans (not_lt.1 hB0)) (hψ.nonneg x)
    linarith [hψ.integral_eq_one, show ∫ x, ψ x = 0 by simp [hψ0]]
  by_cases hd : d = 0
  · subst hd
    have hz (x : Fin n → Euc 0) : blurredTvDist (empMeasure x) P ψ h = 0 := by
      have := isProbabilityMeasure_empMeasure hn x
      suffices empMeasure x = P by rw [this, blurredTvDist_self]
      ext s _; by_cases h0 : (0 : Euc 0) ∈ s
      · have hs : s = univ := eq_univ_iff_forall.2 fun y ↦ Subsingleton.elim y 0 ▸ h0; simp [hs]
      · have hs : s = ∅ := eq_empty_iff_forall_notMem.2 fun y hy ↦ h0 (Subsingleton.elim y 0 ▸ hy)
        simp [hs]
    simp_rw [hz, integral_zero]; positivity
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    have : Nontrivial E := ⟨⟨0, EuclideanSpace.single ⟨0, hd_pos⟩ 1, fun heq ↦ by
      have h0 := congrArg (fun v : E ↦ v ⟨0, hd_pos⟩) heq; simp [EuclideanSpace.single] at h0⟩⟩
    rcases eq_or_lt_of_le hMq with rfl | hMq_pos
    · exfalso; let μ := P ∗ scaledKernelMeasure ψ h
      have hq_nn (z : E) : 0 ≤ ‖z‖ ^ q := Real.rpow_nonneg (norm_nonneg z) q
      have hint0 : ∫ z : E, ‖z‖ ^ q ∂μ = 0 := by_contra fun hne ↦ by
        have hpos := Real.rpow_pos_of_pos (lt_of_le_of_ne (integral_nonneg hq_nn) (Ne.symm hne))
          (1 / q)
        linarith
      have hcompl0 : μ ({0} : Set E)ᶜ = 0 := by
        change μ {z : E | ¬ z = 0} = 0; rw [← ae_iff]
        filter_upwards [(integral_eq_zero_iff_of_nonneg hq_nn hint).1 hint0] with z hz
        by_contra hzn; exact (Real.rpow_pos_of_pos (norm_pos_iff.2 hzn) q).ne' hz
      have hμ0 : μ {0} = 0 := by
        dsimp only [μ]; rw [conv_scaledKernelMeasure_eq_withDensity P hψ hh]
        exact (withDensity_absolutelyContinuous _ _) (by simp)
      have h1 : μ ({0} : Set E)ᶜ = 1 := by
        simp [measure_compl (measurableSet_singleton (0 : E)) (measure_ne_top _ _), hμ0]
      exact one_ne_zero (h1.symm.trans hcompl0)
    · let V1 : ℝ := (volume (Metric.ball (0 : E) 1)).toReal
      have hV1_top : volume (Metric.ball (0 : E) 1) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
      have hV1_pos : 0 < V1 := ENNReal.toReal_pos
        (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.2 zero_lt_one)).ne' hV1_top
      let C : ℝ := B * V1 / h ^ d; have hC_pos : 0 < C := by positivity
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hdq_pos : 0 < (d : ℝ) + q := by positivity
      let α : ℝ := q / ((d : ℝ) + q); let r : ℝ := (Mq ^ q * √(n : ℝ) / C) ^ (1 / ((d : ℝ) + q))
      have hr_pos : 0 < r := by positivity
      let A : Set E := Metric.ball 0 r
      have hvol_A : volume A = ENNReal.ofReal (r ^ d) * volume (Metric.ball (0 : E) 1) := by
        dsimp only [A]
        rw [Measure.addHaar_ball (volume : Measure E) 0 hr_pos.le, finrank_euclideanSpace_fin]
      have hA_vol : volume A ≠ ⊤ := hvol_A ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV1_top
      have hmom_q : ∫ z : E, ‖z‖ ^ q ∂(P ∗ scaledKernelMeasure ψ h) ≤ Mq ^ q := by
        have hnn : 0 ≤ ∫ z : E, ‖z‖ ^ q ∂(P ∗ scaledKernelMeasure ψ h) :=
          integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg z) q
        have hrp := Real.rpow_le_rpow (Real.rpow_nonneg hnn (1 / q)) hmom hq.le
        rwa [← Real.rpow_mul hnn, one_div_mul_cancel hq.ne', Real.rpow_one] at hrp
      have htail : (P ∗ scaledKernelMeasure ψ h).real Aᶜ ≤ Mq ^ q / r ^ q := by
        have hsub : (P ∗ scaledKernelMeasure ψ h).real Aᶜ * r ^ q ≤
            ∫ z in Aᶜ, ‖z‖ ^ q ∂(P ∗ scaledKernelMeasure ψ h) := by
          simpa [setIntegral_const, smul_eq_mul] using setIntegral_mono_on
            (integrableOn_const (hs := measure_ne_top _ _)) hint.integrableOn
            measurableSet_ball.compl fun z hz ↦
              Real.rpow_le_rpow hr_pos.le (by simpa [A, dist_zero_right] using hz) hq.le
        have hle_all := setIntegral_le_integral (s := Aᶜ) hint
          (Eventually.of_forall fun z ↦ Real.rpow_nonneg (norm_nonneg z) q)
        exact (le_div_iff₀ (Real.rpow_pos_of_pos hr_pos q)).2 (by linarith)
      have hbase' : ∫ x : Fin n → E, blurredTvDist (empMeasure x) P ψ h ∂iidLaw n P ≤
          C * r ^ (d : ℝ) / √(n : ℝ) + Mq ^ q / r ^ q := by
        have h1 := (blurredTvDist_emp_integral_le hn P hψ hB hh measurableSet_ball hA_vol).trans
          (add_le_add (by rw [hvol_A, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (pow_nonneg hr_pos.le d)]) htail)
        convert h1 using 2; dsimp only [C]; rw [Real.rpow_natCast]; ring
      have hrs : r ^ (d : ℝ) * r ^ q = Mq ^ q * √(n : ℝ) / C := by
        rw [← Real.rpow_add hr_pos]; dsimp only [r]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hdq_pos.ne', Real.rpow_one]
      have hbal : C * r ^ (d : ℝ) / √(n : ℝ) = Mq ^ q / r ^ q := by
        rw [div_eq_div_iff (Real.sqrt_pos.2 hn_pos).ne' (Real.rpow_pos_of_pos hr_pos q).ne',
          mul_assoc, hrs, mul_div_cancel₀ _ hC_pos.ne']
      have hrq : r ^ q = Mq ^ (q * α) * (n : ℝ) ^ (α / 2) / C ^ α := by
        dsimp only [r, α]
        rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div,
          Real.div_rpow (by positivity) hC_pos.le,
          Real.mul_rpow (by positivity) (Real.sqrt_nonneg n), ← Real.rpow_mul hMq_pos.le,
          Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n)]
        congr 2; ring
      have hterm : Mq ^ q / r ^ q = (n : ℝ) ^ (-(α / 2)) * Mq ^ ((d : ℝ) * α) * C ^ α := by
        rw [hrq, div_div_eq_mul_div, div_eq_mul_inv, mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n),
          show Mq ^ q * C ^ α * ((Mq ^ (q * α))⁻¹ * (n : ℝ) ^ (-(α / 2))) =
            (n : ℝ) ^ (-(α / 2)) * (Mq ^ q / Mq ^ (q * α)) * C ^ α by ring,
          ← Real.rpow_sub hMq_pos, show q - q * α = (d : ℝ) * α by
            dsimp only [α]; field_simp [hdq_pos.ne']; ring]
      exact hbase'.trans_eq (by
        rw [hbal, hterm]; dsimp only [α, C]
        rw [show -(q / ((d : ℝ) + q) / 2) = -(q / (2 * ((d : ℝ) + q))) by field_simp [hdq_pos.ne'],
          show (d : ℝ) * (q / ((d : ℝ) + q)) = (d : ℝ) * q / ((d : ℝ) + q) by ring]; ring)

end QuantitativeConvergence

/-! ### 3. Asymptotic Empirical Convergence (`thm:blurred_TV_convergence_asymptotic`) -/

section AsymptoticConvergence

/-- Asymptotic convergence of empirical blurred TV to zero
(`\label{thm:blurred_TV_convergence_asymptotic}`). -/
theorem thm_blurred_TV_convergence_asymptotic {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ ↦
        ∫ x : Fin n → EuclideanSpace ℝ (Fin d), blurredTvDist (empMeasure x) P ψ h ∂iidLaw n P)
      atTop (𝓝 0) := by
  let E := Euc d; rw [Metric.tendsto_nhds]; intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  let ψ_cut : ℕ → E → ℝ := fun k z ↦ min (ψ z) (k : ℝ)
  have hcm (k : ℕ) : Measurable (ψ_cut k) := hψ.measurable.min measurable_const
  have hcn (k : ℕ) (z : E) : 0 ≤ ψ_cut k z := le_min (hψ.nonneg z) (Nat.cast_nonneg k)
  have hcl (k : ℕ) (z : E) : ψ_cut k z ≤ ψ z := min_le_left _ _
  have hint_t : Tendsto (fun k : ℕ ↦ ∫ z : E, ψ_cut k z) atTop (𝓝 1) := by
    rw [← hψ.integral_eq_one]
    refine tendsto_integral_of_dominated_convergence ψ (fun k ↦ (hcm k).aestronglyMeasurable)
      hψ.integrable (fun k ↦ Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hcn k z)]; exact hcl k z)
      (Eventually.of_forall fun z ↦ tendsto_nhds_of_eventually_eq <|
        let ⟨K, hK⟩ := exists_nat_ge (ψ z)
        eventually_atTop.2 ⟨K, fun k hk ↦ min_eq_left (hK.trans (Nat.cast_le.2 hk))⟩)
  have hlt1 : 1 - min (ε / 4) (1 / 2) < 1 := by
    linarith [lt_min hε4 (by norm_num : (0 : ℝ) < 1 / 2)]
  obtain ⟨k, hk_gt⟩ := (hint_t.eventually (lt_mem_nhds hlt1)).exists
  let c : ℝ := ∫ z : E, ψ_cut k z
  have hc_pos : 0 < c := by linarith [min_le_right (ε / 4) (1 / 2)]
  have hc_int : Integrable (ψ_cut k) := hψ.integrable.mono' (hcm k).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hcn k z)]; exact hcl k z)
  have hc_le : c ≤ 1 := (integral_mono hc_int hψ.integrable (hcl k)).trans_eq hψ.integral_eq_one
  let ψt : E → ℝ := fun z ↦ c⁻¹ * ψ_cut k z
  have hψt : IsKernel d ψt := ⟨measurable_const.mul (hcm k),
    fun z ↦ mul_nonneg (inv_nonneg.2 hc_pos.le) (hcn k z),
    by dsimp only [ψt]; rw [integral_const_mul]; exact inv_mul_cancel₀ hc_pos.ne'⟩
  have htv_ker : probTvDist (kernelMeasure ψ) (kernelMeasure ψt) < ε / 4 := by
    rw [kernelMeasure_def, kernelMeasure_def, probTvDist_withDensity_eq_integral_posPart volume
      hψ.integrable hψt.integrable hψ.nonneg hψt.nonneg
      (by rw [hψ.integral_eq_one, hψt.integral_eq_one])]
    have hle_pt (z : E) : ψ_cut k z ≤ ψt z := by
      simpa [ψt] using mul_le_mul_of_nonneg_right ((one_le_inv₀ hc_pos).2 hc_le) (hcn k z)
    have hm : ∫ z : E, max (ψ z - ψt z) 0 ≤ ∫ z : E, (ψ z - ψ_cut k z) :=
      integral_mono (hψ.integrable.sub hψt.integrable).pos_part (hψ.integrable.sub hc_int)
        fun z ↦ max_le (sub_le_sub_left (hle_pt z) (ψ z)) (sub_nonneg.2 (hcl k z))
    rw [integral_sub hψ.integrable hc_int, hψ.integral_eq_one] at hm
    linarith [min_le_left (ε / 4) (1 / 2)]
  have := hψ.isProbabilityMeasure_kernelMeasure; have := hψt.isProbabilityMeasure_kernelMeasure
  have := hψ.isProbabilityMeasure_scaledKernelMeasure h
  have := hψt.isProbabilityMeasure_scaledKernelMeasure h
  have hscaled_tv : probTvDist (scaledKernelMeasure ψ h) (scaledKernelMeasure ψt h) < ε / 4 := by
    rw [scaledKernelMeasure_def, scaledKernelMeasure_def]
    exact (probTvDist_map_le (continuous_const_smul h).measurable _ _).trans_lt htv_ker
  let μt := P ∗ scaledKernelMeasure ψt h; let ballSeq : ℕ → Set E := fun m ↦ Metric.ball 0 (m : ℝ)
  have hμt_t : Tendsto (fun m : ℕ ↦ μt.real (ballSeq m)ᶜ) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun m : ℕ ↦ μt (ballSeq m)) atTop (𝓝 1) := by
      have ht := tendsto_measure_iUnion_atTop (μ := μt) (s := ballSeq)
        fun _ _ hab ↦ Metric.ball_subset_ball (Nat.cast_le.2 hab)
      have hu : (⋃ m : ℕ, ballSeq m) = univ := eq_univ_iff_forall.2 fun z ↦
        mem_iUnion.2 (by simpa [ballSeq, dist_zero_right] using exists_nat_gt ‖z‖)
      rwa [hu, measure_univ] at ht
    have hcp (m : ℕ) : μt.real (ballSeq m)ᶜ = 1 - (μt (ballSeq m)).toReal := by
      rw [measureReal_compl measurableSet_ball, probReal_univ, measureReal_def]
    simp_rw [hcp]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (((ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto).comp ht1)
  obtain ⟨M, hM_lt⟩ := (hμt_t.eventually (gt_mem_nhds hε4)).exists
  let A : Set E := ballSeq M; have hA_vol : volume A ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hdiv_t : Tendsto (fun n : ℕ ↦
      (c⁻¹ * (k : ℝ)) * (volume A).toReal / h ^ d / √(n : ℝ)) atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow] using tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hdiv_t.eventually (gt_mem_nhds hε4))
  refine eventually_atTop.2 ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hdiff (x : Fin n → E) :
      blurredTvDist (empMeasure x) P ψ h ≤ ε / 2 + blurredTvDist (empMeasure x) P ψt h := by
    have := isProbabilityMeasure_empMeasure hn1 x
    rw [blurredTvDist_of_pos _ _ ψ hh, blurredTvDist_of_pos _ _ ψt hh]
    have h2 := probTvDist_triangle (empMeasure x ∗ scaledKernelMeasure ψt h)
      (P ∗ scaledKernelMeasure ψt h) (P ∗ scaledKernelMeasure ψ h)
    rw [probTvDist_comm (P ∗ scaledKernelMeasure ψt h)] at h2
    linarith [probTvDist_triangle (empMeasure x ∗ scaledKernelMeasure ψ h)
        (empMeasure x ∗ scaledKernelMeasure ψt h) (P ∗ scaledKernelMeasure ψ h),
      probTvDist_conv_left_le (empMeasure x) (scaledKernelMeasure ψ h) (scaledKernelMeasure ψt h),
      probTvDist_conv_left_le P (scaledKernelMeasure ψ h) (scaledKernelMeasure ψt h)]
  have hri := integrable_blurredTvDist_emp_right hn1 P P hψt hh
  have hint_le := (integral_mono (integrable_blurredTvDist_emp_right hn1 P P hψ hh)
    ((integrable_const _).add hri) hdiff).trans_eq (integral_const_add_prob _ _ hri)
  have hr_rate := blurredTvDist_emp_integral_le hn1 P hψt
    (fun z ↦ mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_nonneg.2 hc_pos.le))
    hh measurableSet_ball hA_vol
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ blurredTvDist_nonneg)]
  linarith [hN₀ n (le_trans (le_max_left N₀ 1) hn)]

end AsymptoticConvergence

/-! ### 4. Expected Empirical Bounds (`prop:E_inequality`) -/

section ExpectedBounds

private lemma dirac_conv_real_eq {d : ℕ} (ρ : Measure (Euc d)) [IsProbabilityMeasure ρ]
    {A : Set (Euc d)} (hA : MeasurableSet A) (x : Euc d) :
    (Measure.dirac x ∗ ρ).real A = ∫ y, A.indicator (1 : Euc d → ℝ) (x + y) ∂ρ := by
  rw [Measure.dirac_conv, ← integral_indicator_one hA, integral_map
    (measurable_const_add x).aemeasurable (measurable_one.indicator hA).aestronglyMeasurable]

private lemma conv_real_eq_integral {d : ℕ} (μ ρ : Measure (Euc d)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ρ] {A : Set (Euc d)} (hA : MeasurableSet A) :
    (μ ∗ ρ).real A = ∫ x : Euc d, (Measure.dirac x ∗ ρ).real A ∂μ := by
  have hj : Integrable (fun q : Euc d × Euc d ↦ A.indicator (1 : Euc d → ℝ) (q.1 + q.2))
      (μ.prod ρ) := integrable_of_bdd _
    (((measurable_one : Measurable (1 : Euc d → ℝ)).indicator hA).comp measurable_add) 1
    fun q ↦ by by_cases hq : q.1 + q.2 ∈ A <;> simp [hq]
  rw [Measure.conv, ← integral_indicator_one hA, integral_map measurable_add.aemeasurable
    (measurable_one.indicator hA).aestronglyMeasurable, integral_prod _ hj]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ (dirac_conv_real_eq ρ hA x).symm)

private lemma measurable_dirac_conv_real {d : ℕ} (ρ : Measure (Euc d)) [IsProbabilityMeasure ρ]
    {A : Set (Euc d)} (hA : MeasurableSet A) :
    Measurable fun x : Euc d ↦ (Measure.dirac x ∗ ρ).real A := by
  have hj : StronglyMeasurable
      (Function.uncurry fun x y : Euc d ↦ A.indicator (1 : Euc d → ℝ) (x + y)) :=
    (((measurable_one : Measurable (1 : Euc d → ℝ)).indicator hA).comp
      measurable_add).stronglyMeasurable
  simpa only [dirac_conv_real_eq ρ hA] using (hj.integral_prod_right (ν := ρ)).measurable

private lemma emp_conv_real_eq {d n : ℕ} (hn : 1 ≤ n) (ρ : Measure (Euc d))
    [IsProbabilityMeasure ρ] {A : Set (Euc d)} (hA : MeasurableSet A) (x : Fin n → Euc d) :
    (empMeasure x ∗ ρ).real A = (n : ℝ)⁻¹ * ∑ i : Fin n, (Measure.dirac (x i) ∗ ρ).real A := by
  have := isProbabilityMeasure_empMeasure hn x
  rw [conv_real_eq_integral _ ρ hA, integral_empMeasure]

private lemma measurable_emp_conv_real {d n : ℕ} (hn : 1 ≤ n) (ρ : Measure (Euc d))
    [IsProbabilityMeasure ρ] {A : Set (Euc d)} (hA : MeasurableSet A) :
    Measurable fun x : Fin n → Euc d ↦ (empMeasure x ∗ ρ).real A := by
  have h1 : Measurable fun x : Fin n → Euc d ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n, (Measure.dirac (x i) ∗ ρ).real A :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_dirac_conv_real ρ hA).comp (measurable_pi_apply i))
  convert h1 using 1; ext x; exact emp_conv_real_eq hn ρ hA x

private lemma integral_empMeasure_conv_real {d n : ℕ} (hn : 1 ≤ n) (P : Measure (Euc d))
    [IsProbabilityMeasure P] {ψ : Euc d → ℝ} (hψ : IsKernel d ψ) (h : ℝ) {A : Set (Euc d)}
    (hA : MeasurableSet A) :
    ∫ x : Fin n → Euc d, (empMeasure x ∗ scaledKernelMeasure ψ h).real A ∂iidLaw n P =
      (P ∗ scaledKernelMeasure ψ h).real A := by
  have := hψ.isProbabilityMeasure_scaledKernelMeasure h
  have hm := measurable_dirac_conv_real (scaledKernelMeasure ψ h) hA
  have hint (i : Fin n) : Integrable (fun x : Fin n → Euc d ↦
      (Measure.dirac (x i) ∗ scaledKernelMeasure ψ h).real A) (iidLaw n P) :=
    integrable_of_bdd _ (hm.comp (measurable_pi_apply i)) 1
      fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
  have hev (i : Fin n) : ∫ x : Fin n → Euc d,
      (Measure.dirac (x i) ∗ scaledKernelMeasure ψ h).real A ∂iidLaw n P =
        ∫ z, (Measure.dirac z ∗ scaledKernelMeasure ψ h).real A ∂P := by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ P) i; rw [← iidLaw_def] at hmp
    exact mp_integral hmp hm
  simp_rw [emp_conv_real_eq hn (scaledKernelMeasure ψ h) hA]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint i]
  simp_rw [hev]; rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (by omega))]
  exact (conv_real_eq_integral P _ hA).symm

/-- Jensen lower bound: `\dtv^h(P, Q) \le \mathbb{E}[\dtv^h(\widehat{P}_n, \widehat{Q}_m)]`
(`\label{prop:E_inequality}`). -/
theorem blurredTvDist_le_integral_emp {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    blurredTvDist P Q ψ h ≤
      ∫ p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)),
        blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h ∂twoSampleLaw n m P Q := by
  let E := Euc d; let ρ := scaledKernelMeasure ψ h; let Pn := Fin n → E; let Pm := Fin m → E
  have := hψ.isProbabilityMeasure_scaledKernelMeasure h; rw [blurredTvDist_of_pos P Q ψ hh]
  refine probTvDist_le_of_forall_sub_le (integral_nonneg fun _ ↦ blurredTvDist_nonneg) fun A hA ↦ ?_
  have hm1 := measurable_emp_conv_real hn ρ hA; have hm2 := measurable_emp_conv_real hm ρ hA
  have hg1 : Integrable (fun p : Pn × Pm ↦ (empMeasure p.1 ∗ ρ).real A)
      (twoSampleLaw n m P Q) := integrable_of_bdd _ (hm1.comp measurable_fst) 1 fun p ↦
    have := isProbabilityMeasure_empMeasure hn p.1; ⟨measureReal_nonneg, measureReal_le_one⟩
  have hg2 : Integrable (fun p : Pn × Pm ↦ (empMeasure p.2 ∗ ρ).real A)
      (twoSampleLaw n m P Q) := integrable_of_bdd _ (hm2.comp measurable_snd) 1 fun p ↦
    have := isProbabilityMeasure_empMeasure hm p.2; ⟨measureReal_nonneg, measureReal_le_one⟩
  have h1 : ∫ p : Pn × Pm, (empMeasure p.1 ∗ ρ).real A ∂twoSampleLaw n m P Q = (P ∗ ρ).real A := by
    rw [mp_integral (⟨measurable_fst, by simp [twoSampleLaw_def]⟩ :
      MeasurePreserving Prod.fst (twoSampleLaw n m P Q) (iidLaw n P)) hm1,
      integral_empMeasure_conv_real hn P hψ h hA]
  have h2 : ∫ p : Pn × Pm, (empMeasure p.2 ∗ ρ).real A ∂twoSampleLaw n m P Q = (Q ∗ ρ).real A := by
    rw [mp_integral (⟨measurable_snd, by simp [twoSampleLaw_def]⟩ :
      MeasurePreserving Prod.snd (twoSampleLaw n m P Q) (iidLaw m Q)) hm2,
      integral_empMeasure_conv_real hm Q hψ h hA]
  rw [← h1, ← h2, ← integral_sub hg1 hg2]
  refine integral_mono (hg1.sub hg2) (integrable_blurredTvDist_emp_pair hn hm P Q hψ hh) fun p ↦ ?_
  have := isProbabilityMeasure_empMeasure hn p.1; have := isProbabilityMeasure_empMeasure hm p.2
  rw [blurredTvDist_of_pos _ _ _ hh]; exact measureReal_sub_le_probTvDist _ _ hA

private lemma perm_avg_eval_eq {n : ℕ} (hn : 1 ≤ n) (i₀ : Fin n) (g : Fin n → ℝ) :
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), g (σ i₀) =
      (n : ℝ)⁻¹ * ∑ l : Fin n, g l := by
  let fib (l : Fin n) := Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i₀ = l
  let C : ℕ := (fib i₀).card
  have hfib (l : Fin n) : (fib l).card = C := Finset.card_bij (fun σ _ ↦ Equiv.swap i₀ l * σ)
    (fun σ hσ ↦ by
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      simp [Equiv.Perm.coe_mul, hσ])
    (fun _ _ _ _ h ↦ mul_left_cancel h)
    (fun σ' hσ' ↦ ⟨Equiv.swap i₀ l * σ', by
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hσ' ⊢
      simp [Equiv.Perm.coe_mul, hσ'], by simp⟩)
  have hsum : ∑ σ : Equiv.Perm (Fin n), g (σ i₀) = (C : ℝ) * ∑ l : Fin n, g l := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin n) ↦ σ i₀)
      (fun _ _ ↦ Finset.mem_univ _), Finset.sum_congr rfl (g := fun l ↦ (C : ℝ) * g l)
      fun l _ ↦ by rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.1 hσ).2],
        Finset.sum_const, nsmul_eq_mul, hfib l], ← Finset.mul_sum]
  have hcard : Fintype.card (Equiv.Perm (Fin n)) = C * n := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (t := (Finset.univ : Finset (Fin n)))
      (f := fun σ : Equiv.Perm (Fin n) ↦ σ i₀) fun _ _ ↦ Finset.mem_univ _
    rw [Finset.card_univ] at h1
    rw [h1, Finset.sum_congr rfl fun l _ ↦ hfib l, Finset.sum_const, Finset.card_fin,
      smul_eq_mul, mul_comm]
  have hC : (0 : ℝ) < C := Nat.cast_pos.2 (Nat.pos_of_mul_pos_right (hcard ▸ Fintype.card_pos))
  rw [hsum, hcard, Nat.cast_mul]; field_simp [hC.ne', (Nat.cast_pos.2 hn).ne']

private lemma measurePreserving_splitEmp {E : Type*} [MeasurableSpace E] {n : ℕ}
    (P : Measure E) [IsProbabilityMeasure P] :
    MeasurePreserving (fun x : Fin n → E ↦
        ((fun i : Fin (n / 2) ↦ x ⟨i.1, lt_of_lt_of_le i.2 (Nat.div_le_self n 2)⟩),
         (fun j : Fin (n - n / 2) ↦
           x ⟨n / 2 + j.1, by have := j.2; have := Nat.div_le_self n 2; omega⟩)))
      (iidLaw n P) ((iidLaw (n / 2) P).prod (iidLaw (n - n / 2) P)) := by
  let e : Fin (n / 2) ⊕ Fin (n - n / 2) ≃ Fin n :=
    { toFun := Sum.elim (fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 (Nat.div_le_self n 2)⟩)
        (fun j ↦ ⟨n / 2 + j.1, by have := j.2; have := Nat.div_le_self n 2; omega⟩)
      invFun := fun k ↦ if h : k.1 < n / 2 then Sum.inl ⟨k.1, h⟩
        else Sum.inr ⟨k.1 - n / 2, by have := k.2; omega⟩
      left_inv := fun s ↦ by rcases s with i | j; · { simp [i.2] }; · { simp }
      right_inv := fun k ↦ by
        by_cases hk : k.1 < n / 2
        · simp [hk]
        · simp only [hk, ↓reduceDIte, Sum.elim_inr, Fin.ext_iff]; omega }
  have h1 := (measurePreserving_piCongrLeft (fun _ : Fin n ↦ P) e).symm
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ E) e)
  rw [iidLaw_def, iidLaw_def, iidLaw_def]
  convert (measurePreserving_sumPiEquivProdPi
    (fun _ : Fin (n / 2) ⊕ Fin (n - n / 2) ↦ P)).comp h1 using 1
  funext x; exact Prod.ext rfl rfl

/-- Sample-splitting upper bound on expected one-sample empirical blurred TV
(`\label{prop:E_inequality}`). -/
theorem integral_blurredTvDist_emp_le_split {d n : ℕ} (hn : 2 ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    ∫ x : Fin n → EuclideanSpace ℝ (Fin d), blurredTvDist (empMeasure x) P ψ h ∂iidLaw n P ≤
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h ∂iidLaw n P := by
  let E := Euc d; let ρ := scaledKernelMeasure ψ h; let Perm := Equiv.Perm (Fin n)
  let Pn := Fin n → E; let P1 := Fin (n / 2) → E; let P2 := Fin (n - n / 2) → E
  have := hψ.isProbabilityMeasure_scaledKernelMeasure h
  have hn1 : 1 ≤ n := by omega
  have hhalf : 1 ≤ n / 2 := Nat.div_pos hn two_pos
  have hrem : 1 ≤ n - n / 2 := by omega
  let idx2 (i : Fin (n - n / 2)) : Fin n :=
    ⟨n / 2 + i.1, by have := i.2; have := Nat.div_le_self n 2; omega⟩
  let permCard : ℕ := Fintype.card Perm
  have hperm_pos : (0 : ℝ) < permCard := Nat.cast_pos.2 Fintype.card_pos
  have hpm (σ : Perm) : Measurable fun q : Pn × P1 ↦
      blurredTvDist (splitEmpMeasure2 (q.1 ∘ σ)) (empMeasure q.2) ψ h := by
    simp_rw [splitEmpMeasure2_def]
    have hm : Measurable fun q : Pn × P1 ↦
        ((fun i : Fin (n - n / 2) ↦ (q.1 ∘ σ) (idx2 i)), q.2) :=
      (Measurable.of_eval fun i ↦ (measurable_pi_apply (σ (idx2 i))).comp measurable_fst).prodMk
        measurable_snd
    exact (measurable_blurredTvDist_emp hrem hhalf hψ hh).comp hm
  have hout (σ : Perm) : Integrable (fun x : Pn ↦ ∫ x' : P1,
      blurredTvDist (splitEmpMeasure2 (x ∘ σ)) (empMeasure x') ψ h ∂iidLaw (n / 2) P)
      (iidLaw n P) := Integrable.integral_prod_left <| integrable_blurredTvDist_of_m _
    (fun q ↦ isProbabilityMeasure_splitEmpMeasure2 hn (q.1 ∘ σ))
    (fun q ↦ isProbabilityMeasure_empMeasure hhalf q.2) hψ (hpm σ)
  have hpt (x : Pn) : blurredTvDist (empMeasure x) P ψ h ≤ (permCard : ℝ)⁻¹ *
      ∑ σ : Perm, ∫ x' : P1,
        blurredTvDist (splitEmpMeasure2 (x ∘ σ)) (empMeasure x') ψ h ∂iidLaw (n / 2) P := by
    have := isProbabilityMeasure_empMeasure hn1 x; rw [blurredTvDist_of_pos _ _ ψ hh]
    refine probTvDist_le_of_forall_sub_le (mul_nonneg (inv_nonneg.2 hperm_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ blurredTvDist_nonneg)) fun A hA ↦ ?_
    let fA : E → ℝ := fun z ↦ (Measure.dirac z ∗ ρ).real A
    have hsplit : (permCard : ℝ)⁻¹ * ∑ σ : Perm,
        (splitEmpMeasure2 (x ∘ σ) ∗ ρ).real A = (empMeasure x ∗ ρ).real A := by
      have hs2 (σ : Perm) : (splitEmpMeasure2 (x ∘ σ) ∗ ρ).real A =
          ((n - n / 2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - n / 2), fA (x (σ (idx2 i))) := by
        rw [splitEmpMeasure2_def, emp_conv_real_eq hrem ρ hA]; rfl
      simp_rw [hs2, Finset.mul_sum]; rw [Finset.sum_comm]
      have htm (i : Fin (n - n / 2)) : ∑ σ : Perm, (permCard : ℝ)⁻¹ *
          (((n - n / 2 : ℕ) : ℝ)⁻¹ * fA (x (σ (idx2 i)))) =
            ((n - n / 2 : ℕ) : ℝ)⁻¹ * (empMeasure x ∗ ρ).real A := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm,
          perm_avg_eval_eq hn1 _ (fun l ↦ fA (x l)), emp_conv_real_eq hn1 ρ hA]
      rw [Finset.sum_congr rfl fun i _ ↦ htm i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by omega)), one_mul]
    have hg2 := integrable_of_bdd (iidLaw (n / 2) P) (measurable_emp_conv_real hhalf ρ hA) 1
      fun x' ↦ have := isProbabilityMeasure_empMeasure hhalf x';
        ⟨measureReal_nonneg, measureReal_le_one⟩
    have hle (σ : Perm) : (splitEmpMeasure2 (x ∘ σ) ∗ ρ).real A - (P ∗ ρ).real A ≤
        ∫ x' : P1,
          blurredTvDist (splitEmpMeasure2 (x ∘ σ)) (empMeasure x') ψ h ∂iidLaw (n / 2) P := by
      have hin := integrable_blurredTvDist_of_m (iidLaw (n / 2) P)
        (fun _ ↦ isProbabilityMeasure_splitEmpMeasure2 hn (x ∘ σ))
        (isProbabilityMeasure_empMeasure hhalf) hψ ((hpm σ).comp measurable_prodMk_left)
      rw [show (splitEmpMeasure2 (x ∘ σ) ∗ ρ).real A =
          ∫ _x' : P1, (splitEmpMeasure2 (x ∘ σ) ∗ ρ).real A ∂iidLaw (n / 2) P by
            rw [integral_const, probReal_univ, smul_eq_mul, one_mul],
        ← integral_empMeasure_conv_real hhalf P hψ h hA, ← integral_sub (integrable_const _) hg2]
      refine integral_mono ((integrable_const _).sub hg2) hin fun x' ↦ ?_
      have := isProbabilityMeasure_splitEmpMeasure2 hn (x ∘ σ)
      have := isProbabilityMeasure_empMeasure hhalf x'
      rw [blurredTvDist_of_pos _ _ _ hh]; exact measureReal_sub_le_probTvDist _ _ hA
    calc (empMeasure x ∗ ρ).real A - (P ∗ ρ).real A
        = (permCard : ℝ)⁻¹ * ∑ σ : Perm,
            ((splitEmpMeasure2 (x ∘ σ) ∗ ρ).real A - (P ∗ ρ).real A) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
            hsplit, inv_mul_cancel_left₀ hperm_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hle σ)
            (inv_nonneg.2 hperm_pos.le)
  have hprod_m := measurable_blurredTvDist_emp hhalf hrem hψ hh
  have heq (σ : Perm) : (∫ x : Pn, ∫ x' : P1, blurredTvDist (splitEmpMeasure2 (x ∘ σ))
        (empMeasure x') ψ h ∂iidLaw (n / 2) P ∂iidLaw n P) =
      ∫ x : Pn, blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h ∂iidLaw n P := by
    have hperm_mp : MeasurePreserving (fun x : Pn ↦ x ∘ σ) (iidLaw n P) (iidLaw n P) := by
      rw [iidLaw_def]; exact (measurePreserving_piCongrLeft (fun _ : Fin n ↦ P) σ).symm
        (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ E) σ)
    let G : P2 → ℝ := fun y ↦
      ∫ x' : P1, blurredTvDist (empMeasure x') (empMeasure y) ψ h ∂iidLaw (n / 2) P
    have : SFinite (iidLaw (n / 2) P) := by rw [iidLaw_def]; infer_instance
    have : SFinite (iidLaw (n - n / 2) P) := by rw [iidLaw_def]; infer_instance
    have hs : StronglyMeasurable (Function.uncurry fun (y : P2) (x' : P1) ↦
        blurredTvDist (empMeasure x') (empMeasure y) ψ h) :=
      (hprod_m.comp (measurable_snd.prodMk measurable_fst)).stronglyMeasurable
    have hG_m : Measurable G := (hs.integral_prod_right (ν := iidLaw (n / 2) P)).measurable
    have hsp_mp := measurePreserving_splitEmp P (n := n)
    have hemp2_mp : MeasurePreserving (fun x : Pn ↦ fun j : Fin (n - n / 2) ↦ x (idx2 j))
        (iidLaw n P) (iidLaw (n - n / 2) P) :=
      (⟨measurable_snd, by simp⟩ : MeasurePreserving Prod.snd
        ((iidLaw (n / 2) P).prod (iidLaw (n - n / 2) P)) (iidLaw (n - n / 2) P)).comp hsp_mp
    have hpi := (twoSampleLaw_def (n / 2) (n - n / 2) P P) ▸
      integrable_blurredTvDist_emp_pair hhalf hrem P P hψ hh
    calc _ = ∫ y : P2, G y ∂iidLaw (n - n / 2) P := by
            simp_rw [blurredTvDist_comm (splitEmpMeasure2 _) (empMeasure _), splitEmpMeasure2_def]
            exact (mp_integral hperm_mp (hG_m.comp (Measurable.of_eval fun i ↦
              measurable_pi_apply (idx2 i)))).trans (mp_integral hemp2_mp hG_m)
      _ = ∫ p : P1 × P2, blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h
            ∂((iidLaw (n / 2) P).prod (iidLaw (n - n / 2) P)) := (integral_prod_symm _ hpi).symm
      _ = _ := by simpa only [splitEmpMeasure1_def, splitEmpMeasure2_def] using
            (mp_integral hsp_mp hprod_m).symm
  calc ∫ x : Pn, blurredTvDist (empMeasure x) P ψ h ∂iidLaw n P
      ≤ ∫ x : Pn, ((permCard : ℝ)⁻¹ * ∑ σ : Perm, ∫ x' : P1,
          blurredTvDist (splitEmpMeasure2 (x ∘ σ)) (empMeasure x') ψ h ∂iidLaw (n / 2) P)
          ∂iidLaw n P :=
        integral_mono (integrable_blurredTvDist_emp_right hn1 P P hψ hh)
          ((integrable_finsetSum _ fun σ _ ↦ hout σ).const_mul _) hpt
    _ = (permCard : ℝ)⁻¹ * ∑ σ : Perm, ∫ x : Pn, ∫ x' : P1,
          blurredTvDist (splitEmpMeasure2 (x ∘ σ)) (empMeasure x') ψ h ∂iidLaw (n / 2) P
          ∂iidLaw n P := by rw [integral_const_mul, integral_finsetSum _ fun σ _ ↦ hout σ]
    _ = _ := by simp_rw [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                dsimp only [permCard]; rw [inv_mul_cancel_left₀ hperm_pos.ne']

/-- Sample-size monotonicity of expected empirical blurred TV
(`\eqref{eq:dtvh_dec_in_n}` in `\label{lem:bounding_TV_bw_emp_and_orig}`). -/
theorem integral_blurredTvDist_emp_antitone {d a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    ∫ x : Fin a → EuclideanSpace ℝ (Fin d), blurredTvDist (empMeasure x) P ψ h ∂iidLaw a P ≤
      ∫ x : Fin b → EuclideanSpace ℝ (Fin d),
        blurredTvDist (empMeasure x) P ψ h ∂iidLaw b P := by
  let E := Euc d; let ρ := scaledKernelMeasure ψ h; let Perm := Equiv.Perm (Fin a)
  let Pa := Fin a → E; let Pb := Fin b → E
  have := hψ.isProbabilityMeasure_scaledKernelMeasure h
  have ha1 : 1 ≤ a := hb.trans hba
  let idx (i : Fin b) : Fin a := ⟨i.1, lt_of_lt_of_le i.2 hba⟩
  let subSample (σ : Perm) (x : Pa) : Pb := fun i ↦ x (σ (idx i))
  let permCard : ℕ := Fintype.card Perm
  have hperm_pos : (0 : ℝ) < permCard := Nat.cast_pos.2 Fintype.card_pos
  have hsub_m (σ : Perm) :
      Measurable fun x : Pa ↦ blurredTvDist (empMeasure (subSample σ x)) P ψ h :=
    (measurable_blurredTvDist_emp_measure hb P hψ hh).comp
      (Measurable.of_eval fun i ↦ measurable_pi_apply (σ (idx i)))
  have hsub_int (σ : Perm) :
      Integrable (fun x : Pa ↦ blurredTvDist (empMeasure (subSample σ x)) P ψ h) (iidLaw a P) :=
    integrable_blurredTvDist_of_m (iidLaw a P)
      (fun x ↦ isProbabilityMeasure_empMeasure hb (subSample σ x))
      (fun _ ↦ inferInstance) hψ (hsub_m σ)
  have hpt (x : Pa) : blurredTvDist (empMeasure x) P ψ h ≤
      (permCard : ℝ)⁻¹ * ∑ σ : Perm, blurredTvDist (empMeasure (subSample σ x)) P ψ h := by
    have := isProbabilityMeasure_empMeasure ha1 x; rw [blurredTvDist_of_pos _ _ ψ hh]
    refine probTvDist_le_of_forall_sub_le (mul_nonneg (inv_nonneg.2 hperm_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ blurredTvDist_nonneg)) fun A hA ↦ ?_
    let fA : E → ℝ := fun z ↦ (Measure.dirac z ∗ ρ).real A
    have hsplit : (permCard : ℝ)⁻¹ * ∑ σ : Perm,
        (empMeasure (subSample σ x) ∗ ρ).real A = (empMeasure x ∗ ρ).real A := by
      have hs (σ : Perm) : (empMeasure (subSample σ x) ∗ ρ).real A =
          (b : ℝ)⁻¹ * ∑ i : Fin b, fA (x (σ (idx i))) :=
        emp_conv_real_eq hb ρ hA _
      simp_rw [hs, Finset.mul_sum]; rw [Finset.sum_comm]
      have htm (i : Fin b) : ∑ σ : Perm, (permCard : ℝ)⁻¹ *
          ((b : ℝ)⁻¹ * fA (x (σ (idx i)))) = (b : ℝ)⁻¹ * (empMeasure x ∗ ρ).real A := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm,
          perm_avg_eval_eq ha1 (idx i) (fun l ↦ fA (x l)), emp_conv_real_eq ha1 ρ hA]
      rw [Finset.sum_congr rfl fun i _ ↦ htm i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by omega)), one_mul]
    have hle (σ : Perm) : (empMeasure (subSample σ x) ∗ ρ).real A - (P ∗ ρ).real A ≤
        blurredTvDist (empMeasure (subSample σ x)) P ψ h := by
      have := isProbabilityMeasure_empMeasure hb (subSample σ x)
      rw [blurredTvDist_of_pos _ _ ψ hh]; exact measureReal_sub_le_probTvDist _ _ hA
    calc (empMeasure x ∗ ρ).real A - (P ∗ ρ).real A
        = (permCard : ℝ)⁻¹ * ∑ σ : Perm,
            ((empMeasure (subSample σ x) ∗ ρ).real A - (P ∗ ρ).real A) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
            hsplit, inv_mul_cancel_left₀ hperm_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hle σ)
            (inv_nonneg.2 hperm_pos.le)
  have heq (σ : Perm) :
      (∫ x : Pa, blurredTvDist (empMeasure (subSample σ x)) P ψ h ∂iidLaw a P) =
        ∫ y : Pb, blurredTvDist (empMeasure y) P ψ h ∂iidLaw b P := by
    let e : Fin b ↪ Fin a := ⟨fun i ↦ σ (idx i), fun i j hij ↦
      Fin.ext (Fin.mk.inj (σ.injective hij))⟩
    have hmp : MeasurePreserving (subSample σ) (iidLaw a P) (iidLaw b P) := by
      rw [iidLaw_def, iidLaw_def]
      exact TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin a ↦ P) e
    exact mp_integral hmp (measurable_blurredTvDist_emp_measure hb P hψ hh)
  calc ∫ x : Pa, blurredTvDist (empMeasure x) P ψ h ∂iidLaw a P
      ≤ ∫ x : Pa, ((permCard : ℝ)⁻¹ *
          ∑ σ : Perm, blurredTvDist (empMeasure (subSample σ x)) P ψ h) ∂iidLaw a P :=
        integral_mono (integrable_blurredTvDist_emp_right ha1 P P hψ hh)
          ((integrable_finsetSum _ fun σ _ ↦ hsub_int σ).const_mul _) hpt
    _ = (permCard : ℝ)⁻¹ * ∑ σ : Perm,
          ∫ x : Pa, blurredTvDist (empMeasure (subSample σ x)) P ψ h ∂iidLaw a P := by
        rw [integral_const_mul, integral_finsetSum _ fun σ _ ↦ hsub_int σ]
    _ = _ := by
        simp_rw [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [permCard]; rw [inv_mul_cancel_left₀ hperm_pos.ne']

/-- Reverse sample-splitting lower bound on expected empirical blurred TV
(`\label{lem:bounding_TV_bw_emp_and_orig}`). -/
theorem integral_blurredTvDist_split_le_emp {d n : ℕ} (hn : 2 ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    (1 / 4 : ℝ) * (∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h ∂iidLaw n P) -
      1 / (4 * (n : ℝ)) ≤
        ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
          blurredTvDist (empMeasure x) P ψ h ∂iidLaw n P := by
  let E := Euc d; let ρ := scaledKernelMeasure ψ h
  let n₁ := n / 2; let n₂ := n - n / 2
  let Pn := Fin n → E; let P1 := Fin n₁ → E; let P2 := Fin n₂ → E
  have := hψ.isProbabilityMeasure_scaledKernelMeasure h
  have hn1 : 1 ≤ n := by omega
  have h1 : 1 ≤ n₁ := Nat.div_pos hn two_pos
  have h2 : 1 ≤ n₂ := by omega
  have h12 : n₁ ≤ n₂ := by omega
  have hsum_n : n₁ + n₂ = n := Nat.add_sub_of_le (Nat.div_le_self n 2)
  let S : ℝ := ∫ x : Pn, blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h ∂iidLaw n P
  let E1 : ℝ := ∫ x₁ : P1, blurredTvDist (empMeasure x₁) P ψ h ∂iidLaw n₁ P
  let E2 : ℝ := ∫ x₂ : P2, blurredTvDist (empMeasure x₂) P ψ h ∂iidLaw n₂ P
  let En : ℝ := ∫ x : Pn, blurredTvDist (empMeasure x) P ψ h ∂iidLaw n P
  have hsp_mp := measurePreserving_splitEmp P (n := n)
  have hS_eq : S = ∫ p : P1 × P2, blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h
      ∂((iidLaw n₁ P).prod (iidLaw n₂ P)) := by
    simpa only [S, splitEmpMeasure1_def, splitEmpMeasure2_def] using
      mp_integral hsp_mp (measurable_blurredTvDist_emp h1 h2 hψ hh)
  have hS_le_2E1 : S ≤ 2 * E1 := by
    have hm1 := measurable_blurredTvDist_emp_measure h1 P hψ hh
    have hm2 := measurable_blurredTvDist_emp_measure h2 P hψ hh
    have hP1 := integrable_blurredTvDist_of_m ((iidLaw n₁ P).prod (iidLaw n₂ P))
      (fun p ↦ isProbabilityMeasure_empMeasure h1 p.1) (fun _ ↦ inferInstance) hψ
      (hm1.comp measurable_fst)
    have hP2 := integrable_blurredTvDist_of_m ((iidLaw n₁ P).prod (iidLaw n₂ P))
      (fun p ↦ isProbabilityMeasure_empMeasure h2 p.2) (fun _ ↦ inferInstance) hψ
      (hm2.comp measurable_snd)
    have hprod_int : Integrable (fun p : P1 × P2 ↦
        blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h)
        ((iidLaw n₁ P).prod (iidLaw n₂ P)) :=
      (twoSampleLaw_def n₁ n₂ P P) ▸ integrable_blurredTvDist_emp_pair h1 h2 P P hψ hh
    have htri (p : P1 × P2) : blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h ≤
        blurredTvDist (empMeasure p.1) P ψ h + blurredTvDist (empMeasure p.2) P ψ h := by
      have := isProbabilityMeasure_empMeasure h1 p.1
      have := isProbabilityMeasure_empMeasure h2 p.2
      rw [blurredTvDist_comm (empMeasure p.2) P]
      exact blurredTvDist_triangle (empMeasure p.1) P (empMeasure p.2) hψ h
    have hsum_int : S ≤ E1 + E2 := by
      rw [hS_eq]
      calc ∫ p : P1 × P2, blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h
            ∂((iidLaw n₁ P).prod (iidLaw n₂ P))
          ≤ ∫ p : P1 × P2, (blurredTvDist (empMeasure p.1) P ψ h +
              blurredTvDist (empMeasure p.2) P ψ h) ∂((iidLaw n₁ P).prod (iidLaw n₂ P)) :=
            integral_mono hprod_int (hP1.add hP2) htri
        _ = E1 + E2 := by
            rw [integral_add hP1 hP2,
              mp_integral (⟨measurable_fst, by simp⟩ :
                MeasurePreserving Prod.fst ((iidLaw n₁ P).prod (iidLaw n₂ P)) (iidLaw n₁ P)) hm1,
              mp_integral (⟨measurable_snd, by simp⟩ :
                MeasurePreserving Prod.snd ((iidLaw n₁ P).prod (iidLaw n₂ P)) (iidLaw n₂ P)) hm2]
    linarith [integral_blurredTvDist_emp_antitone h1 h12 P hψ hh]
  let join (x₁ : P1) (x₂ : P2) : Pn :=
    fun k ↦ if hk : k.1 < n₁ then x₁ ⟨k.1, hk⟩ else x₂ ⟨k.1 - n₁, by have := k.2; omega⟩
  have hjoin_m : Measurable fun p : P1 × P2 ↦ join p.1 p.2 :=
    Measurable.of_eval fun k ↦ by
      by_cases hk : k.1 < n₁
      · simp only [join, hk, ↓reduceDIte]
        exact (measurable_pi_apply (⟨k.1, hk⟩ : Fin n₁)).comp
          (measurable_fst : Measurable (Prod.fst : P1 × P2 → P1))
      · simp only [join, hk, ↓reduceDIte]
        exact (measurable_pi_apply (⟨k.1 - n₁, by have := k.2; omega⟩ : Fin n₂)).comp
          (measurable_snd : Measurable (Prod.snd : P1 × P2 → P2))
  have hjoin_sec_m (x₁ : P1) : Measurable (join x₁) := hjoin_m.comp measurable_prodMk_left
  let e : Fin n₁ ⊕ Fin n₂ ≃ Fin n :=
    { toFun := Sum.elim (fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 (Nat.div_le_self n 2)⟩)
        (fun j ↦ ⟨n₁ + j.1, by have := j.2; have := Nat.div_le_self n 2; omega⟩)
      invFun := fun k ↦ if hk : k.1 < n₁ then Sum.inl ⟨k.1, hk⟩
        else Sum.inr ⟨k.1 - n₁, by have := k.2; omega⟩
      left_inv := fun s ↦ by rcases s with i | j; · { simp [i.2] }; · { simp }
      right_inv := fun k ↦ by
        by_cases hk : k.1 < n₁
        · simp [hk]
        · simp only [hk, ↓reduceDIte, Sum.elim_inr, Fin.ext_iff]; omega }
  have hpt_x1 (x₁ : P1) : ((n₁ : ℝ) / (n : ℝ)) * blurredTvDist (empMeasure x₁) P ψ h ≤
      ∫ x₂ : P2, blurredTvDist (empMeasure (join x₁ x₂)) P ψ h ∂iidLaw n₂ P := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hn1_ne : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hn2_ne : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hratio_pos : 0 < (n₁ : ℝ) / (n : ℝ) := by positivity
    have hsec_m : Measurable fun x₂ : P2 ↦ blurredTvDist (empMeasure (join x₁ x₂)) P ψ h :=
      (measurable_blurredTvDist_emp_measure hn1 P hψ hh).comp (hjoin_sec_m x₁)
    have hsec_int :
        Integrable (fun x₂ : P2 ↦ blurredTvDist (empMeasure (join x₁ x₂)) P ψ h) (iidLaw n₂ P) :=
      integrable_blurredTvDist_of_m (iidLaw n₂ P)
        (fun x₂ ↦ isProbabilityMeasure_empMeasure hn1 (join x₁ x₂))
        (fun _ ↦ inferInstance) hψ hsec_m
    have hrhs_nn : 0 ≤ ((n : ℝ) / (n₁ : ℝ)) *
        ∫ x₂ : P2, blurredTvDist (empMeasure (join x₁ x₂)) P ψ h ∂iidLaw n₂ P :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ blurredTvDist_nonneg)
    have := isProbabilityMeasure_empMeasure h1 x₁
    rw [← le_div_iff₀' hratio_pos, div_eq_mul_inv, inv_div, mul_comm,
      blurredTvDist_of_pos _ _ ψ hh]
    refine probTvDist_le_of_forall_sub_le hrhs_nn fun A hA ↦ ?_
    let fA : E → ℝ := fun z ↦ (Measure.dirac z ∗ ρ).real A
    have hconv_join (x₂ : P2) : (empMeasure (join x₁ x₂) ∗ ρ).real A =
        ((n₁ : ℝ) / (n : ℝ)) * (empMeasure x₁ ∗ ρ).real A +
          ((n₂ : ℝ) / (n : ℝ)) * (empMeasure x₂ ∗ ρ).real A := by
      have hsum_eq : ∑ k : Fin n, fA (join x₁ x₂ k) =
          (∑ i : Fin n₁, fA (x₁ i)) + ∑ j : Fin n₂, fA (x₂ j) := by
        rw [← Equiv.sum_comp e (fun k ↦ fA (join x₁ x₂ k)), Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [e, join, i.2]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [e, join]
      rw [emp_conv_real_eq hn1 ρ hA, emp_conv_real_eq h1 ρ hA, emp_conv_real_eq h2 ρ hA]
      dsimp only [fA] at hsum_eq; rw [hsum_eq]; field_simp [hn_ne, hn1_ne, hn2_ne]
    have hj_int :
        Integrable (fun x₂ : P2 ↦ (empMeasure (join x₁ x₂) ∗ ρ).real A) (iidLaw n₂ P) :=
      integrable_of_bdd (iidLaw n₂ P) ((measurable_emp_conv_real hn1 ρ hA).comp (hjoin_sec_m x₁))
        1 fun x₂ ↦ have := isProbabilityMeasure_empMeasure hn1 (join x₁ x₂);
          ⟨measureReal_nonneg, measureReal_le_one⟩
    have hx2_int : Integrable (fun x₂ : P2 ↦ (empMeasure x₂ ∗ ρ).real A) (iidLaw n₂ P) :=
      integrable_of_bdd (iidLaw n₂ P) (measurable_emp_conv_real h2 ρ hA) 1 fun x₂ ↦
        have := isProbabilityMeasure_empMeasure h2 x₂; ⟨measureReal_nonneg, measureReal_le_one⟩
    have hint_sub : ∫ x₂ : P2, ((empMeasure (join x₁ x₂) ∗ ρ).real A - (P ∗ ρ).real A)
          ∂iidLaw n₂ P =
        ((n₁ : ℝ) / (n : ℝ)) * ((empMeasure x₁ ∗ ρ).real A - (P ∗ ρ).real A) := by
      have h1_int : ∫ x₂ : P2, (empMeasure (join x₁ x₂) ∗ ρ).real A ∂iidLaw n₂ P =
          ((n₁ : ℝ) / (n : ℝ)) * (empMeasure x₁ ∗ ρ).real A +
            ((n₂ : ℝ) / (n : ℝ)) * (P ∗ ρ).real A := by
        simp_rw [hconv_join]
        rw [integral_const_add_prob (iidLaw n₂ P) _ (hx2_int.const_mul _), integral_const_mul,
          integral_empMeasure_conv_real h2 P hψ h hA]
      rw [integral_sub hj_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
        one_mul, h1_int]
      have hsum_r : (n₁ : ℝ) + (n₂ : ℝ) = (n : ℝ) := by exact_mod_cast hsum_n
      have h1sum : ((n₁ : ℝ) / (n : ℝ)) + ((n₂ : ℝ) / (n : ℝ)) = 1 := by
        rw [← add_div, hsum_r, div_self hn_ne]
      calc (n₁ : ℝ) / (n : ℝ) * (empMeasure x₁ ∗ ρ).real A +
            (n₂ : ℝ) / (n : ℝ) * (P ∗ ρ).real A - (P ∗ ρ).real A
          = (n₁ : ℝ) / (n : ℝ) * (empMeasure x₁ ∗ ρ).real A +
              ((n₂ : ℝ) / (n : ℝ) - 1) * (P ∗ ρ).real A := by ring
        _ = (n₁ : ℝ) / (n : ℝ) * (empMeasure x₁ ∗ ρ).real A +
              (-((n₁ : ℝ) / (n : ℝ))) * (P ∗ ρ).real A := by
            rw [show (n₂ : ℝ) / (n : ℝ) - 1 = -((n₁ : ℝ) / (n : ℝ)) by linarith]
        _ = (n₁ : ℝ) / (n : ℝ) * ((empMeasure x₁ ∗ ρ).real A - (P ∗ ρ).real A) := by ring
    have hle_int : ((n₁ : ℝ) / (n : ℝ)) * ((empMeasure x₁ ∗ ρ).real A - (P ∗ ρ).real A) ≤
        ∫ x₂ : P2, blurredTvDist (empMeasure (join x₁ x₂)) P ψ h ∂iidLaw n₂ P := by
      rw [← hint_sub]
      refine integral_mono (hj_int.sub (integrable_const _)) hsec_int fun x₂ ↦ ?_
      have := isProbabilityMeasure_empMeasure hn1 (join x₁ x₂)
      rw [blurredTvDist_of_pos _ _ ψ hh]; exact measureReal_sub_le_probTvDist _ _ hA
    rw [← le_div_iff₀' hratio_pos, div_eq_mul_inv, inv_div, mul_comm] at hle_int
    exact hle_int
  have hEn_ge : ((n₁ : ℝ) / (n : ℝ)) * E1 ≤ En := by
    have hGm : Measurable fun p : P1 × P2 ↦ blurredTvDist (empMeasure (join p.1 p.2)) P ψ h :=
      (measurable_blurredTvDist_emp_measure hn1 P hψ hh).comp hjoin_m
    have hG_int : Integrable (fun p : P1 × P2 ↦ blurredTvDist (empMeasure (join p.1 p.2)) P ψ h)
        ((iidLaw n₁ P).prod (iidLaw n₂ P)) :=
      integrable_blurredTvDist_of_m ((iidLaw n₁ P).prod (iidLaw n₂ P))
        (fun p ↦ isProbabilityMeasure_empMeasure hn1 (join p.1 p.2))
        (fun _ ↦ inferInstance) hψ hGm
    have hEn_eq : En = ∫ x₁ : P1,
        (∫ x₂ : P2, blurredTvDist (empMeasure (join x₁ x₂)) P ψ h ∂iidLaw n₂ P) ∂iidLaw n₁ P := by
      have hjoin_sp (x : Pn) :
          join (fun i : Fin (n / 2) ↦ x ⟨i.1, lt_of_lt_of_le i.2 (Nat.div_le_self n 2)⟩)
              (fun j : Fin (n - n / 2) ↦
                x ⟨n / 2 + j.1, by have := j.2; have := Nat.div_le_self n 2; omega⟩) = x := by
        funext k; dsimp only [join]; split_ifs with hk
        · rfl
        · congr 1; exact Fin.ext (by dsimp only; omega)
      calc En
          = ∫ x : Pn, blurredTvDist (empMeasure (join
              (fun i : Fin (n / 2) ↦ x ⟨i.1, lt_of_lt_of_le i.2 (Nat.div_le_self n 2)⟩)
              (fun j : Fin (n - n / 2) ↦
                x ⟨n / 2 + j.1, by have := j.2; have := Nat.div_le_self n 2; omega⟩))) P ψ h
              ∂iidLaw n P :=
            integral_congr_ae (Eventually.of_forall fun x ↦ congrArg
              (fun z ↦ blurredTvDist (empMeasure z) P ψ h) (hjoin_sp x).symm)
        _ = ∫ p : P1 × P2, blurredTvDist (empMeasure (join p.1 p.2)) P ψ h
              ∂((iidLaw n₁ P).prod (iidLaw n₂ P)) := mp_integral hsp_mp hGm
        _ = ∫ x₁ : P1, (∫ x₂ : P2, blurredTvDist (empMeasure (join x₁ x₂)) P ψ h ∂iidLaw n₂ P)
              ∂iidLaw n₁ P := integral_prod _ hG_int
    rw [hEn_eq, ← integral_const_mul]
    exact integral_mono ((integrable_blurredTvDist_emp_right h1 P P hψ hh).const_mul _)
      hG_int.integral_prod_left hpt_x1
  have hS_nn : 0 ≤ S := integral_nonneg fun _ ↦ blurredTvDist_nonneg
  have hS_le_one : S ≤ 1 :=
    (integral_mono (integrable_blurredTvDist_of_m (iidLaw n P)
      (fun x ↦ isProbabilityMeasure_splitEmpMeasure1 hn x)
      (fun x ↦ isProbabilityMeasure_splitEmpMeasure2 hn x)
      hψ (measurable_blurredTvDist_splitEmp hn hψ hh)) (integrable_const 1) fun x ↦
        have := isProbabilityMeasure_splitEmpMeasure1 hn x
        have := isProbabilityMeasure_splitEmpMeasure2 hn x
        blurredTvDist_le_one _ _ hψ h).trans_eq (by simp)
  have hmid : ((n₁ : ℝ) / (2 * (n : ℝ))) * S ≤ En := by
    have h1n : 0 ≤ (n₁ : ℝ) / (n : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left (show S / 2 ≤ E1 by linarith) h1n
    have heq_l : ((n₁ : ℝ) / (n : ℝ)) * (S / 2) = ((n₁ : ℝ) / (2 * (n : ℝ))) * S := by ring
    linarith
  have hcoeff : 1 / 4 - 1 / (4 * (n : ℝ)) ≤ (n₁ : ℝ) / (2 * (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hnat : n - 1 ≤ 2 * n₁ := by dsimp only [n₁]; omega
    have hreal : (n : ℝ) - 1 ≤ 2 * (n₁ : ℝ) := by
      have : ((n - 1 : ℕ) : ℝ) ≤ ((2 * n₁ : ℕ) : ℝ) := Nat.cast_le.2 hnat
      rwa [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at this
    have h14 : (1 / 4 : ℝ) - 1 / (4 * (n : ℝ)) = ((n : ℝ) - 1) / (4 * (n : ℝ)) := by
      field_simp [hn_pos.ne']
    have hrhs : (n₁ : ℝ) / (2 * (n : ℝ)) = (2 * (n₁ : ℝ)) / (4 * (n : ℝ)) := by
      field_simp [hn_pos.ne']; ring
    rw [h14, hrhs]
    exact div_le_div_of_nonneg_right hreal (by positivity)
  have hS_prod := mul_le_mul_of_nonneg_right hcoeff hS_nn
  have hS_tail : (1 / (4 * (n : ℝ))) * S ≤ 1 / (4 * (n : ℝ)) :=
    mul_le_of_le_one_right (by positivity) hS_le_one
  linarith

/-- Two-sided sample-splitting bound on expected one-sample empirical blurred TV
(`\label{lem:bounding_TV_bw_emp_and_orig}`). -/
theorem lem_bounding_TV_bw_emp_and_orig {d n : ℕ} (hn : 2 ≤ n)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    (1 / 4 : ℝ) * (∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h ∂iidLaw n P) -
      1 / (4 * (n : ℝ)) ≤
        ∫ x : Fin n → EuclideanSpace ℝ (Fin d), blurredTvDist (empMeasure x) P ψ h ∂iidLaw n P ∧
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d), blurredTvDist (empMeasure x) P ψ h ∂iidLaw n P ≤
        ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
          blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h ∂iidLaw n P :=
  ⟨integral_blurredTvDist_split_le_emp hn P hψ hh,
    integral_blurredTvDist_emp_le_split hn P hψ hh⟩

/-- Explicit `2 ≤ n`, `2 ≤ m` upper bound on expected empirical blurred TV via half-split
variability (`\label{prop:E_inequality}`). -/
theorem integral_blurredTvDist_emp_le_add_split_of_two_le {d n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    ∫ p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)),
        blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h ∂twoSampleLaw n m P Q ≤
      blurredTvDist P Q ψ h +
        ((∫ x : Fin n → EuclideanSpace ℝ (Fin d),
            blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h ∂iidLaw n P) +
         (∫ y : Fin m → EuclideanSpace ℝ (Fin d),
            blurredTvDist (splitEmpMeasure1 y) (splitEmpMeasure2 y) ψ h ∂iidLaw m Q)) := by
  let E := Euc d; let Pn := Fin n → E; let Pm := Fin m → E
  have hn1 : 1 ≤ n := by omega
  have hm1 : 1 ≤ m := by omega
  have hmP := measurable_blurredTvDist_emp_measure hn1 P hψ hh
  have hmQ := measurable_blurredTvDist_emp_measure hm1 Q hψ hh
  have hP_int := integrable_blurredTvDist_of_m (twoSampleLaw n m P Q)
    (fun p ↦ isProbabilityMeasure_empMeasure hn1 p.1) (fun _ ↦ inferInstance) hψ
    (hmP.comp measurable_fst)
  have hQ_int := integrable_blurredTvDist_of_m (twoSampleLaw n m P Q)
    (fun p ↦ isProbabilityMeasure_empMeasure hm1 p.2) (fun _ ↦ inferInstance) hψ
    (hmQ.comp measurable_snd)
  have htri (p : Pn × Pm) : blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h ≤
      blurredTvDist P Q ψ h +
        (blurredTvDist (empMeasure p.1) P ψ h + blurredTvDist (empMeasure p.2) Q ψ h) := by
    have := isProbabilityMeasure_empMeasure hn1 p.1; have := isProbabilityMeasure_empMeasure hm1 p.2
    have h2 := blurredTvDist_triangle P Q (empMeasure p.2) hψ h
    rw [blurredTvDist_comm Q (empMeasure p.2)] at h2
    linarith [blurredTvDist_triangle (empMeasure p.1) P (empMeasure p.2) hψ h]
  have hadd1 := integral_const_add_prob (twoSampleLaw n m P Q) (blurredTvDist P Q ψ h)
    (hP_int.add hQ_int)
  dsimp only [Pi.add_apply] at hadd1
  calc ∫ p : Pn × Pm, blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h ∂twoSampleLaw n m P Q
      ≤ ∫ p : Pn × Pm, (blurredTvDist P Q ψ h +
          (blurredTvDist (empMeasure p.1) P ψ h + blurredTvDist (empMeasure p.2) Q ψ h))
          ∂twoSampleLaw n m P Q :=
        integral_mono (integrable_blurredTvDist_emp_pair hn1 hm1 P Q hψ hh)
          ((integrable_const _).add (hP_int.add hQ_int)) htri
    _ = blurredTvDist P Q ψ h +
          ((∫ x : Pn, blurredTvDist (empMeasure x) P ψ h ∂iidLaw n P) +
           (∫ y : Pm, blurredTvDist (empMeasure y) Q ψ h ∂iidLaw m Q)) := by
        rw [hadd1, integral_add hP_int hQ_int,
          mp_integral (⟨measurable_fst, by simp [twoSampleLaw_def]⟩ :
            MeasurePreserving Prod.fst (twoSampleLaw n m P Q) (iidLaw n P)) hmP,
          mp_integral (⟨measurable_snd, by simp [twoSampleLaw_def]⟩ :
            MeasurePreserving Prod.snd (twoSampleLaw n m P Q) (iidLaw m Q)) hmQ]
    _ ≤ _ := add_le_add le_rfl (add_le_add (integral_blurredTvDist_emp_le_split hn P hψ hh)
          (integral_blurredTvDist_emp_le_split hm Q hψ hh))

/-- Combined upper bound on expected empirical blurred TV including the `min n m = 1` fallback
(`\label{prop:E_inequality}`). -/
theorem integral_blurredTvDist_emp_le_add_split {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    ∫ p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)),
        blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h ∂twoSampleLaw n m P Q ≤
      blurredTvDist P Q ψ h +
        if 2 ≤ n ∧ 2 ≤ m then
          (∫ x : Fin n → EuclideanSpace ℝ (Fin d),
              blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h ∂iidLaw n P) +
          (∫ y : Fin m → EuclideanSpace ℝ (Fin d),
              blurredTvDist (splitEmpMeasure1 y) (splitEmpMeasure2 y) ψ h ∂iidLaw m Q)
        else 1 := by
  split_ifs with h2
  · exact integral_blurredTvDist_emp_le_add_split_of_two_le h2.1 h2.2 P Q hψ hh
  · have hle1 : ∫ p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)),
        blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h ∂twoSampleLaw n m P Q ≤ 1 :=
      (integral_mono (integrable_blurredTvDist_emp_pair hn hm P Q hψ hh) (integrable_const _)
        fun p ↦ have := isProbabilityMeasure_empMeasure hn p.1;
          have := isProbabilityMeasure_empMeasure hm p.2; blurredTvDist_le_one _ _ hψ h).trans_eq
        (by simp)
    linarith [blurredTvDist_nonneg (P := P) (Q := Q) (ψ := ψ) (h := h)]

/-- Two-sided expectation inequality for empirical blurred TV (`\label{prop:E_inequality}`). -/
theorem prop_E_inequality {d n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    let Δ := if 2 ≤ n ∧ 2 ≤ m then
        (∫ x : Fin n → EuclideanSpace ℝ (Fin d),
            blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h ∂iidLaw n P) +
        (∫ y : Fin m → EuclideanSpace ℝ (Fin d),
            blurredTvDist (splitEmpMeasure1 y) (splitEmpMeasure2 y) ψ h ∂iidLaw m Q)
      else 1
    (∫ p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)),
        blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h ∂twoSampleLaw n m P Q) - Δ ≤
      blurredTvDist P Q ψ h ∧
    blurredTvDist P Q ψ h ≤
      ∫ p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)),
        blurredTvDist (empMeasure p.1) (empMeasure p.2) ψ h ∂twoSampleLaw n m P Q := by
  dsimp only
  exact ⟨by linarith [integral_blurredTvDist_emp_le_add_split hn hm P Q hψ hh],
    blurredTvDist_le_integral_emp hn hm P Q hψ hh⟩

end ExpectedBounds

end Papers.arxiv_2602_05862
