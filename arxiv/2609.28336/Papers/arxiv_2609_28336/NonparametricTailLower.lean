module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Ma, Kabir A. Verchand, Chao Gao,
   Richard J. Samworth, "Adaptive confidence intervals with missing data", arXiv:2609.28336v1,
   https://arxiv.org/abs/2609.28336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.OrliczSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2609_28336.Basic
public import Papers.arxiv_2609_28336.ConfidenceIntervals
public import Papers.arxiv_2609_28336.GaussianLowerHelpers
public import Papers.arxiv_2609_28336.NonparametricClasses

import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Nonparametric Tail-Condition Minimax Lower Bounds

This module formalizes the nonparametric minimax confidence-interval length lower bounds for
bounded, sub-Gaussian, finite-variance, and general Orlicz distribution families in
Ma, Verchand, Gao, and Samworth (`arXiv:2609.28336v1`, Section 3.1.1, Section 3.1.3, Appendix D,
and Appendix E). All lower bounds are established first for randomized confidence intervals
(`minimaxLengthNonparamRand` over `ciClassNonparamRand`) and then transferred directly to
deterministic confidence intervals (`minimaxLengthNonparam` over `ciClassNonparam`).

## Main declarations

- `le_minimaxLengthNonparamRand_of_two_hypotheses`,
  `minimaxLengthNonparamRand_le_minimaxLengthNonparam`: two-hypothesis testing reduction and
  randomized-to-deterministic transfer for general nonparametric coverage/length class pairs.
- `prop_bounded_lb_rand`, `prop_bounded_lb`, `prop_bounded_lb_liminf`: minimax lower bound
  `max ((1 / 10) * (b - a) / √n) ((b - a) * (ε₁ + ε₂))` and asymptotic constant lower bound for
  bounded distributions (`pBdAll a b`).
- `orliczClass`, `orliczClassAll`, `aOrlicz`, `prop_tail_adapt_rand`, `prop_tail_adapt`,
  `prop_tail_adapt_left_rand`, `prop_tail_adapt_left`: general Orlicz tail-adaptation impossibility
  lower bound (`prop:tail-adapt`).
- `aOrlicz_powerYoung_two`, `le_aOrlicz_expYoung_sq`, `lemma_a1_a2`: explicit evaluation and
  lower bound of the two-point Orlicz modulus for `powerYoung 2` and
  `fun t : ℝ≥0 ↦ expYoung (t ^ 2)` (`lemma:a1-a2`).
- `prop_sub_gaussian_lb_rand`, `prop_sub_gaussian_lb`, `prop_sub_gaussian_lb_rand_eq_top`,
  `prop_sub_gaussian_lb_eq_top`: minimax lower bound for sub-Gaussian distributions `pSgAll σ_max`
  on `ε₁ + ε₂ < 1` and `= ⊤` at `ε₁ + ε₂ = 1` (`prop:sub-gaussian-lb`).
- `prop_finite_variance_lb_rand`, `prop_finite_variance_lb`, `prop_finite_variance_lb_pFv_rand`,
  `prop_finite_variance_lb_pFv`, `prop_finite_variance_lb_liminf`, and their `*_eq_top` boundary
  theorems: tail-adaptation impossibility and minimax lower bounds for finite-variance
  distributions (`thm:finite-variance-lb`).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

/-! ### Nonparametric Two-Hypothesis Testing Reduction -/

section NonparamTesting

/-- Randomized-to-deterministic transfer for nonparametric minimax quantile length with possibly
distinct coverage class `PSetCov` and length-evaluation class `PSetLen`. -/
lemma minimaxLengthNonparamRand_le_minimaxLengthNonparam {n : ℕ} {α : ℝ}
    {PSetCov PSetLen : Set (Measure ℝ)} {E : Set (ℝ × ℝ)} (ε₁ ε₂ : ℝ) :
    minimaxLengthNonparamRand n α PSetLen (ciClassNonparamRand n α PSetCov E) ε₁ ε₂ ≤
      minimaxLengthNonparam n α PSetLen (ciClassNonparam n α PSetCov E) ε₁ ε₂ := by
  rw [minimaxLengthNonparamRand_def, minimaxLengthNonparam_def]
  refine le_iInf₂ fun r ⟨hr, hinf⟩ ↦ iInf₂_le r ⟨hr, ?_⟩
  refine le_trans ?_ hinf
  refine le_iInf₂ fun ci hci ↦
    (iInf₂_le ci.toRand (toRand_mem_ciClassNonparamRand hci)).trans ?_
  refine iSup₂_mono fun P _ ↦ iSup_mono fun hPprob ↦ iSup₂_mono fun M hM ↦ ?_
  have : IsProbabilityMeasure M := realisableModel.isProbabilityMeasure hM
  rw [ci.toRand_lenGeProb M r]

/-- Two-hypothesis testing lower bound on `minimaxLengthNonparamRand` for arbitrary coverage class
`PSetCov` and length-evaluation class `PSetLen`. -/
lemma le_minimaxLengthNonparamRand_of_two_hypotheses {n : ℕ} {α r₀ δ : ℝ}
    (hr₀ : 0 < r₀) (hα0 : 0 < α)
    {PSetCov PSetLen : Set (Measure ℝ)} {E : Set (ℝ × ℝ)}
    {ε₁' ε₂' ε₁ ε₂ : ℝ} (hε' : (ε₁', ε₂') ∈ E) (hε : (ε₁, ε₂) ∈ E)
    {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₁_cov : P₁ ∈ PSetCov) (hP₂_cov : P₂ ∈ PSetCov) (hP₂_len : P₂ ∈ PSetLen)
    (hsep : r₀ ≤ |(∫ x, x ∂P₂) - (∫ x, x ∂P₁)|)
    {M₁ M₂ : Measure RStar}
    (hM₁ : M₁ ∈ realisableModel P₁ ε₁' ε₂')
    (hM₂ : M₂ ∈ realisableModel P₂ ε₁ ε₂)
    (hgap : α < 1 - 2 * α - δ)
    (htv : ∀ B : Set (Fin n → RStar), MeasurableSet B →
      |(Measure.pi fun _ : Fin n ↦ M₁).real B - (Measure.pi fun _ : Fin n ↦ M₂).real B| ≤ δ) :
    ENNReal.ofReal r₀ ≤
      minimaxLengthNonparamRand n α PSetLen (ciClassNonparamRand n α PSetCov E) ε₁ ε₂ := by
  have : IsProbabilityMeasure M₁ := realisableModel.isProbabilityMeasure hM₁
  have : IsProbabilityMeasure M₂ := realisableModel.isProbabilityMeasure hM₂
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (htv ∅ MeasurableSet.empty)
  have hα1 : α ≤ 1 := by linarith
  rw [minimaxLengthNonparamRand_def]
  refine le_iInf₂ fun r ⟨_, hinf⟩ ↦ ?_
  by_contra hlt
  push Not at hlt
  have hrr₀ : r ≤ r₀ := (ENNReal.ofReal_lt_ofReal_iff hr₀).mp hlt |>.le
  have hci_lb : ENNReal.ofReal (1 - 2 * α - δ) ≤
      ⨅ ci ∈ ciClassNonparamRand n α PSetCov E, ⨆ P ∈ PSetLen, ⨆ (_ : IsProbabilityMeasure P),
        ⨆ M ∈ realisableModel P ε₁ ε₂,
          ci.jointMeasure M {p | ENNReal.ofReal r ≤ ci.length p.1 p.2} := by
    refine le_iInf₂ fun ci hci ↦ ?_
    have : IsProbabilityMeasure (ci.jointMeasure M₂) := by
      rw [RandConfidenceInterval.jointMeasure_def]; infer_instance
    rw [mem_ciClassNonparamRand_iff] at hci
    have hmiscov : ∀ {P' : Measure ℝ} [IsProbabilityMeasure P'] {εa εb : ℝ} {M' : Measure RStar},
        [IsProbabilityMeasure M'] → P' ∈ PSetCov → (εa, εb) ∈ E →
        M' ∈ realisableModel P' εa εb →
        ci.jointMeasure M' {p | (∫ x, x ∂P') ∉ ci.set p.1 p.2} ≤ ENNReal.ofReal α := by
      intro P' hP' εa εb M' _ hP'mem hεab hM'
      have : IsProbabilityMeasure (ci.jointMeasure M') := by
        rw [RandConfidenceInterval.jointMeasure_def]; infer_instance
      have hcov := hci P' hP'mem hP' εa εb hεab M' hM'
      have hcompl : {p : ci.Aux × (Fin n → RStar) | (∫ x, x ∂P') ∉ ci.set p.1 p.2} =
          {p | (∫ x, x ∂P') ∈ ci.set p.1 p.2}ᶜ := rfl
      rw [hcompl, prob_compl_eq_one_sub (ci.measurableSet_mem_prod _)]
      exact (tsub_le_tsub_left hcov 1).trans_eq
        (by rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr hα1), sub_sub_cancel])
    have hlen := randCI_lenGe_of_two_hypotheses ci (hrr₀.trans hsep) hα0.le hα0.le
      (hmiscov hP₁_cov hε' hM₁) (hmiscov hP₂_cov hε hM₂) htv
    have hlen_enn : ENNReal.ofReal (1 - 2 * α - δ) ≤
        ci.jointMeasure M₂ {p | ENNReal.ofReal r ≤ ci.length p.1 p.2} := by
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact hlen_enn.trans
      (le_iSup_of_le P₂ (le_iSup_of_le hP₂_len
        (le_iSup_of_le inferInstance (le_iSup₂_of_le M₂ hM₂ le_rfl))))
  have hcontra := hci_lb.trans hinf
  have hstrict : ENNReal.ofReal α < ENNReal.ofReal (1 - 2 * α - δ) :=
    ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr hgap
  exact (hcontra.trans_lt hstrict).false

private lemma le_minimaxLengthNonparamRand_of_same_obs {n : ℕ} {α r₀ : ℝ}
    (hr₀ : 0 < r₀) (hα0 : 0 < α) (hα14 : α ≤ 1 / 4)
    {PSetCov PSetLen : Set (Measure ℝ)} {E : Set (ℝ × ℝ)}
    {ε₁' ε₂' ε₁ ε₂ : ℝ} (hε' : (ε₁', ε₂') ∈ E) (hε : (ε₁, ε₂) ∈ E)
    {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₁_cov : P₁ ∈ PSetCov) (hP₂_cov : P₂ ∈ PSetCov) (hP₂_len : P₂ ∈ PSetLen)
    (hsep : r₀ ≤ |(∫ x, x ∂P₂) - (∫ x, x ∂P₁)|)
    {M : Measure RStar}
    (hM₁ : M ∈ realisableModel P₁ ε₁' ε₂')
    (hM₂ : M ∈ realisableModel P₂ ε₁ ε₂) :
    ENNReal.ofReal r₀ ≤
      minimaxLengthNonparamRand n α PSetLen (ciClassNonparamRand n α PSetCov E) ε₁ ε₂ :=
  le_minimaxLengthNonparamRand_of_two_hypotheses hr₀ hα0 hε' hε hP₁_cov hP₂_cov hP₂_len hsep
    hM₁ hM₂ (δ := 0) (by linarith) (fun _ _ ↦ by simp)

private lemma dirac_star_mem_realisableModel {P : Measure ℝ} [IsProbabilityMeasure P]
    {ε₁ ε₂ : ℝ} (hε : (ε₁, ε₂) ∈ epsFull) (hsum : ε₁ + ε₂ = 1) :
    Measure.dirac RStar.star ∈ realisableModel P ε₁ ε₂ := by
  rw [mem_epsFull_iff] at hε
  rw [realisableModel_def]
  refine ⟨hε.1, hε.2.1, hε.2.2, Measure.dirac RStar.star, dirac_star_mem_mnar P, ?_⟩
  have h0 : 1 - ε₁ - ε₂ = 0 := by linarith
  rw [h0, ENNReal.ofReal_zero, zero_smul, zero_add, ← add_smul,
    ← ENNReal.ofReal_add hε.1 hε.2.1, hsum, ENNReal.ofReal_one, one_smul]

end NonparamTesting

/-! ### Discrete Two-Point Distributions and Realisable Missing-Data Mixtures -/

section TwoPointHelpers

private def twoPoint (p a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac a + ENNReal.ofReal p • Measure.dirac b

private def obsOrStar (p a : ℝ) : Measure RStar :=
  ENNReal.ofReal (1 - p) • Measure.dirac (RStar.ofReal a) +
    ENNReal.ofReal p • Measure.dirac RStar.star

private lemma isProbabilityMeasure_twoPoint {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : ℝ) :
    IsProbabilityMeasure (twoPoint p a b) := ⟨by
  simp only [twoPoint, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]⟩

private lemma integrable_twoPoint (f : ℝ → ℝ) (p a b : ℝ) :
    Integrable f (twoPoint p a b) :=
  ((integrable_dirac (a := a) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (a := b) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top)

private lemma integral_twoPoint (f : ℝ → ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : ℝ) :
    ∫ x, f x ∂twoPoint p a b = (1 - p) * f a + p * f b := by
  have h1 : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac a) :=
    (integrable_dirac (a := a) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal p • Measure.dirac b) :=
    (integrable_dirac (a := b) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [twoPoint, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
    ENNReal.toReal_ofReal hp0, smul_eq_mul, smul_eq_mul]

private lemma lintegral_twoPoint (g : ℝ → ℝ≥0∞) (p a b : ℝ) :
    ∫⁻ x, g x ∂twoPoint p a b = ENNReal.ofReal (1 - p) * g a + ENNReal.ofReal p * g b := by
  rw [twoPoint, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac]
  rfl

private lemma twoPoint_mem_pBd {p a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hab : a ≤ b) :
    twoPoint p a b ∈ pBd ((1 - p) * a + p * b) a b := by
  rw [mem_pBd_iff]
  have : IsProbabilityMeasure (twoPoint p a b) := isProbabilityMeasure_twoPoint hp0 hp1 a b
  refine ⟨inferInstance, ?_, ?_⟩
  · have hmeas : MeasurableSet (Set.Icc a b)ᶜ := measurableSet_Icc.compl
    have ha : a ∉ (Set.Icc a b)ᶜ := fun h ↦ h ⟨le_rfl, hab⟩
    have hb : b ∉ (Set.Icc a b)ᶜ := fun h ↦ h ⟨hab, le_rfl⟩
    simp [twoPoint, Measure.dirac_apply' _ hmeas, ha, hb]
  · simpa using integral_twoPoint id hp0 hp1 a b

private lemma dirac_mem_pBd {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    Measure.dirac x ∈ pBd x a b := by
  rw [mem_pBd_iff]
  refine ⟨inferInstance, ?_, by simp⟩
  have hmeas : MeasurableSet (Set.Icc a b)ᶜ := measurableSet_Icc.compl
  have hnot : x ∉ (Set.Icc a b)ᶜ := fun h ↦ h hx
  simp [Measure.dirac_apply' _ hmeas, hnot]

private lemma measurable_decide_eq_const (a : ℝ) :
    Measurable (fun x : ℝ ↦ decide (x = a)) := by
  intro s _
  classical
  have hpre : (fun x : ℝ ↦ decide (x = a)) ⁻¹' s =
      (if true ∈ s then {a} else ∅) ∪ (if false ∈ s then ({a} : Set ℝ)ᶜ else ∅) := by
    ext x
    by_cases hx : x = a
    · subst hx
      by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp [ht, hf]
    · by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp [hx, ht, hf]
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · split_ifs
    · exact measurableSet_singleton a
    · exact MeasurableSet.empty
  · split_ifs
    · exact (measurableSet_singleton a).compl
    · exact MeasurableSet.empty

private lemma obsOrStar_mem_realisableModel_twoPoint {p a b : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hab : a ≠ b) :
    obsOrStar p a ∈ realisableModel (twoPoint p a b) 0 1 := by
  have : IsProbabilityMeasure (twoPoint p a b) := isProbabilityMeasure_twoPoint hp0 hp1 a b
  have hΩ : Measurable (fun x : ℝ ↦ decide (x = a)) := measurable_decide_eq_const a
  have hmnar := mem_mnar_of_rv (μ₀ := twoPoint p a b) (X := id)
    (Ω := fun x ↦ decide (x = a)) measurable_id hΩ Measure.map_id
  have hmap_eq : (twoPoint p a b).map (fun x ↦ ostar (id x) (decide (x = a))) = obsOrStar p a := by
    have hf : Measurable (fun x : ℝ ↦ ostar (id x) (decide (x = a))) :=
      measurable_ostar_uncurry.comp (measurable_id.prodMk hΩ)
    have hfa : ostar (id a) (decide (a = a)) = RStar.ofReal a := by simp
    have hfb : ostar (id b) (decide (b = a)) = RStar.star := by simp [hab.symm]
    rw [twoPoint, Measure.map_add _ _ hf, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' hf a, Measure.map_dirac' hf b, hfa, hfb, obsOrStar]
    <;> exact hf.aemeasurable
  rw [hmap_eq] at hmnar
  rw [realisableModel_def]
  refine ⟨le_rfl, zero_le_one, by norm_num, obsOrStar p a, hmnar, ?_⟩
  simp

private lemma obsOrStar_mem_realisableModel_dirac {ε₁ ε₂ : ℝ} (hε : (ε₁, ε₂) ∈ epsFull) (a : ℝ) :
    obsOrStar (ε₁ + ε₂) a ∈ realisableModel (Measure.dirac a) ε₁ ε₂ := by
  rw [mem_epsFull_iff] at hε
  rw [realisableModel_def]
  refine ⟨hε.1, hε.2.1, hε.2.2, Measure.dirac RStar.star, dirac_star_mem_mnar (Measure.dirac a), ?_⟩
  rw [Measure.map_dirac' RStar.measurable_ofReal a, add_assoc, ← add_smul,
    ← ENNReal.ofReal_add hε.1 hε.2.1, obsOrStar, sub_sub]

private lemma mcar_twoPoint_klDiv_le {a b d c : ℝ} (hab : a < b)
    (hd0 : 0 < d) (hd4 : d ≤ 1 / 4) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    klDiv
      (ENNReal.ofReal (1 - c) • (twoPoint (1 / 2 + d) a b).map RStar.ofReal +
        ENNReal.ofReal c • Measure.dirac RStar.star)
      (ENNReal.ofReal (1 - c) • (twoPoint (1 / 2 - d) a b).map RStar.ofReal +
        ENNReal.ofReal c • Measure.dirac RStar.star) ≤
      ENNReal.ofReal (16 * d ^ 2) := by
  let p₁ : ℝ := 1 / 2 - d
  let q₁ : ℝ := 1 / 2 + d
  have hp₁_pos : 0 < p₁ := by dsimp [p₁]; linarith
  have hq₁_pos : 0 < q₁ := by dsimp [q₁]; linarith
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
  let M₁ : Measure RStar :=
    ENNReal.ofReal (1 - c) • (twoPoint q₁ a b).map RStar.ofReal +
      ENNReal.ofReal c • Measure.dirac RStar.star
  let M₂ : Measure RStar :=
    ENNReal.ofReal (1 - c) • (twoPoint p₁ a b).map RStar.ofReal +
      ENNReal.ofReal c • Measure.dirac RStar.star
  change klDiv M₁ M₂ ≤ _
  have hM₁_eq : M₁ = ENNReal.ofReal ((1 - c) * p₁) • Measure.dirac (RStar.ofReal a) +
      ENNReal.ofReal ((1 - c) * q₁) • Measure.dirac (RStar.ofReal b) +
      ENNReal.ofReal c • Measure.dirac RStar.star := by
    have h1q : 1 - q₁ = p₁ := by dsimp [p₁, q₁]; ring
    dsimp [M₁, twoPoint]
    rw [Measure.map_add _ _ RStar.measurable_ofReal, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' RStar.measurable_ofReal a, Measure.map_dirac' RStar.measurable_ofReal b,
      smul_add, smul_smul, smul_smul, h1q, ← ENNReal.ofReal_mul h1c_pos.le,
      ← ENNReal.ofReal_mul h1c_pos.le]
    <;> exact RStar.measurable_ofReal.aemeasurable
  have hM₂_eq : M₂ = ENNReal.ofReal ((1 - c) * q₁) • Measure.dirac (RStar.ofReal a) +
      ENNReal.ofReal ((1 - c) * p₁) • Measure.dirac (RStar.ofReal b) +
      ENNReal.ofReal c • Measure.dirac RStar.star := by
    have h1p : 1 - p₁ = q₁ := by dsimp [p₁, q₁]; ring
    dsimp [M₂, twoPoint]
    rw [Measure.map_add _ _ RStar.measurable_ofReal, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' RStar.measurable_ofReal a, Measure.map_dirac' RStar.measurable_ofReal b,
      smul_add, smul_smul, smul_smul, h1p, ← ENNReal.ofReal_mul h1c_pos.le,
      ← ENNReal.ofReal_mul h1c_pos.le]
    <;> exact RStar.measurable_ofReal.aemeasurable
  have : IsProbabilityMeasure M₁ := ⟨by
    rw [hM₁_eq]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (mul_nonneg h1c_pos.le hp₁_pos.le) (mul_nonneg h1c_pos.le hq₁_pos.le),
      ← ENNReal.ofReal_add (by positivity) hc0]
    have htot : (1 - c) * p₁ + (1 - c) * q₁ + c = 1 := by dsimp [p₁, q₁]; ring
    rw [htot, ENNReal.ofReal_one]⟩
  have : IsProbabilityMeasure M₂ := ⟨by
    rw [hM₂_eq]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (mul_nonneg h1c_pos.le hq₁_pos.le) (mul_nonneg h1c_pos.le hp₁_pos.le),
      ← ENNReal.ofReal_add (by positivity) hc0]
    have htot : (1 - c) * q₁ + (1 - c) * p₁ + c = 1 := by dsimp [p₁, q₁]; ring
    rw [htot, ENNReal.ofReal_one]⟩
  have hab_ne : RStar.ofReal a ≠ RStar.ofReal b := fun h ↦ hab.ne (RStar.ofReal_injective h)
  let g : RStar → ℝ≥0∞ := fun z ↦
    if z = RStar.ofReal a then ENNReal.ofReal (p₁ / q₁)
    else if z = RStar.ofReal b then ENNReal.ofReal (q₁ / p₁)
    else 1
  have hg_meas : Measurable g := by
    have hma : MeasurableSet ({RStar.ofReal a} : Set RStar) := measurableSet_singleton _
    have hmb : MeasurableSet ({RStar.ofReal b} : Set RStar) := measurableSet_singleton _
    exact Measurable.ite hma measurable_const (Measurable.ite hmb measurable_const measurable_const)
  have hga : g (RStar.ofReal a) = ENNReal.ofReal (p₁ / q₁) := by simp [g]
  have hgb : g (RStar.ofReal b) = ENNReal.ofReal (q₁ / p₁) := by simp [g, hab_ne.symm]
  have hgs : g RStar.star = 1 := by simp [g]
  have hM₁_wd : M₁ = M₂.withDensity g := by
    refine Measure.ext fun S hS ↦ ?_
    rw [withDensity_apply g hS, ← lintegral_indicator hS, hM₂_eq, hM₁_eq]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hS, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac' _ (hg_meas.indicator hS)]
    have hta : ENNReal.ofReal ((1 - c) * q₁) * ENNReal.ofReal (p₁ / q₁) =
        ENNReal.ofReal ((1 - c) * p₁) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg h1c_pos.le hq₁_pos.le)]
      congr 1; field_simp [hq₁_pos.ne']
    have htb : ENNReal.ofReal ((1 - c) * p₁) * ENNReal.ofReal (q₁ / p₁) =
        ENNReal.ofReal ((1 - c) * q₁) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg h1c_pos.le hp₁_pos.le)]
      congr 1; field_simp [hp₁_pos.ne']
    by_cases haS : RStar.ofReal a ∈ S <;> by_cases hbS : RStar.ofReal b ∈ S <;>
      by_cases hsS : RStar.star ∈ S <;>
      simp [haS, hbS, hsS, hga, hgb, hgs, hta, htb]
  have hac : M₁ ≪ M₂ := hM₁_wd ▸ withDensity_absolutelyContinuous M₂ g
  have hrn : M₁.rnDeriv M₂ =ᵐ[M₂] g := by
    rw [hM₁_wd]; exact Measure.rnDeriv_withDensity M₂ hg_meas
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  have hcongr : (fun z ↦ ENNReal.ofReal (klFun (M₁.rnDeriv M₂ z).toReal)) =ᵐ[M₂]
      fun z ↦ ENNReal.ofReal (klFun (g z).toReal) :=
    hrn.mono fun z hz ↦ by dsimp only; rw [hz]
  rw [lintegral_congr_ae hcongr, hM₂_eq]
  simp only [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul, lintegral_dirac,
    hga, hgb, hgs, ENNReal.toReal_one, klFun_one, ENNReal.ofReal_zero, mul_zero, add_zero,
    ENNReal.toReal_ofReal (div_nonneg hp₁_pos.le hq₁_pos.le),
    ENNReal.toReal_ofReal (div_nonneg hq₁_pos.le hp₁_pos.le),
    ← ENNReal.ofReal_mul (mul_nonneg h1c_pos.le hq₁_pos.le),
    ← ENNReal.ofReal_mul (mul_nonneg h1c_pos.le hp₁_pos.le),
    ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg h1c_pos.le hq₁_pos.le)
      (klFun_nonneg (div_nonneg hp₁_pos.le hq₁_pos.le)))
      (mul_nonneg (mul_nonneg h1c_pos.le hp₁_pos.le)
        (klFun_nonneg (div_nonneg hq₁_pos.le hp₁_pos.le)))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hkl_sum :
      (1 - c) * q₁ * klFun (p₁ / q₁) + (1 - c) * p₁ * klFun (q₁ / p₁) =
        (1 - c) * (2 * d * Real.log (q₁ / p₁)) := by
    rw [klFun_apply, klFun_apply]
    have hlog_swap : Real.log (p₁ / q₁) = -Real.log (q₁ / p₁) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog_swap]
    have hq_sub : q₁ - p₁ = 2 * d := by dsimp [p₁, q₁]; ring
    have hmul : q₁ * (p₁ / q₁ * -Real.log (q₁ / p₁) + 1 - p₁ / q₁) +
        p₁ * (q₁ / p₁ * Real.log (q₁ / p₁) + 1 - q₁ / p₁) =
        (q₁ - p₁) * Real.log (q₁ / p₁) := by
      field_simp [hp₁_pos.ne', hq₁_pos.ne']
      ring
    calc
      (1 - c) * q₁ * (p₁ / q₁ * -Real.log (q₁ / p₁) + 1 - p₁ / q₁) +
          (1 - c) * p₁ * (q₁ / p₁ * Real.log (q₁ / p₁) + 1 - q₁ / p₁)
        = (1 - c) * (q₁ * (p₁ / q₁ * -Real.log (q₁ / p₁) + 1 - p₁ / q₁) +
            p₁ * (q₁ / p₁ * Real.log (q₁ / p₁) + 1 - q₁ / p₁)) := by ring
      _ = (1 - c) * ((q₁ - p₁) * Real.log (q₁ / p₁)) := by rw [hmul]
      _ = (1 - c) * (2 * d * Real.log (q₁ / p₁)) := by rw [hq_sub]
  rw [hkl_sum]
  have hlog_le : Real.log (q₁ / p₁) ≤ 8 * d := by
    have h1 : Real.log (q₁ / p₁) ≤ q₁ / p₁ - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hq₁_pos hp₁_pos)
    have h2 : q₁ / p₁ - 1 = 2 * d / p₁ := by
      have hdiff : q₁ - p₁ = 2 * d := by dsimp [p₁, q₁]; ring
      field_simp [hp₁_pos.ne']; linarith
    have hp₁_ge : (1 / 4 : ℝ) ≤ p₁ := by dsimp [p₁]; linarith
    have h3 : 2 * d / p₁ ≤ 2 * d / (1 / 4 : ℝ) :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) hp₁_ge
    linarith
  have hlog_nn : 0 ≤ Real.log (q₁ / p₁) :=
    Real.log_nonneg ((one_le_div hp₁_pos).mpr (by dsimp [p₁, q₁]; linarith))
  have h1c_le : 1 - c ≤ 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hlog_le (by linarith : 0 ≤ 2 * d)]

end TwoPointHelpers

/-! ### Bounded Nonparametric Lower Bound (`arXiv:2609.28336v1`, Sec 3.1.1 & App D.1) -/

section BoundedLower

private lemma prop_bounded_lb_contamination_rand {n : ℕ} {a b ε₁ ε₂ α : ℝ} (hab : a < b)
    (hε : (ε₁, ε₂) ∈ epsFull) (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    ENNReal.ofReal ((b - a) * (ε₁ + ε₂)) ≤
      minimaxLengthNonparamRand n α (pBdAll a b)
        (ciClassNonparamRand n α (pBdAll a b) epsFull) ε₁ ε₂ := by
  have hε' := mem_epsFull_iff.mp hε
  by_cases hsum0 : ε₁ + ε₂ = 0
  · simp [hsum0]
  · have hsum_pos : 0 < ε₁ + ε₂ := lt_of_le_of_ne (add_nonneg hε'.1 hε'.2.1) (Ne.symm hsum0)
    let p : ℝ := ε₁ + ε₂
    let P₁ : Measure ℝ := twoPoint p a b
    let P₂ : Measure ℝ := Measure.dirac a
    have : IsProbabilityMeasure P₁ := isProbabilityMeasure_twoPoint hsum_pos.le hε'.2.2 a b
    have hθ₁ : (1 - p) * a + p * b ∈ Set.Icc a b := ⟨by nlinarith, by nlinarith⟩
    have hP₁_mem : P₁ ∈ pBdAll a b :=
      mem_pBdAll_iff.mpr ⟨(1 - p) * a + p * b, hθ₁, twoPoint_mem_pBd hsum_pos.le hε'.2.2 hab.le⟩
    have hP₂_mem : P₂ ∈ pBdAll a b :=
      mem_pBdAll_iff.mpr ⟨a, ⟨le_rfl, hab.le⟩, dirac_mem_pBd ⟨le_rfl, hab.le⟩⟩
    have hmean₁ : ∫ x, x ∂P₁ = (1 - p) * a + p * b := by
      simpa using integral_twoPoint id hsum_pos.le hε'.2.2 a b
    have hmean₂ : ∫ x, x ∂P₂ = a := by simp [P₂]
    have hsep : (b - a) * p ≤ |(∫ x, x ∂P₂) - (∫ x, x ∂P₁)| := by
      rw [hmean₁, hmean₂, show a - ((1 - p) * a + p * b) = -((b - a) * p) by ring, abs_neg,
        abs_of_pos (mul_pos (sub_pos.mpr hab) hsum_pos)]
    exact le_minimaxLengthNonparamRand_of_same_obs (mul_pos (sub_pos.mpr hab) hsum_pos)
      hα0 hα14 (by simp : ((0 : ℝ), (1 : ℝ)) ∈ epsFull) hε hP₁_mem hP₂_mem hP₂_mem hsep
      (obsOrStar_mem_realisableModel_twoPoint hsum_pos.le hε'.2.2 hab.ne)
      (obsOrStar_mem_realisableModel_dirac hε a)

/-- Proposition (Appendix D.1, `arXiv:2609.28336v1`): randomized minimax confidence-interval
length lower bound for bounded distributions `pBdAll a b`. -/
theorem prop_bounded_lb_rand {n : ℕ} (hn : 1 ≤ n) {a b ε₁ ε₂ α : ℝ} (hab : a < b)
    (hε : (ε₁, ε₂) ∈ epsFull) (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    ENNReal.ofReal (max ((1 / 10 : ℝ) * (b - a) / Real.sqrt n) ((b - a) * (ε₁ + ε₂))) ≤
      minimaxLengthNonparamRand n α (pBdAll a b)
        (ciClassNonparamRand n α (pBdAll a b) epsFull) ε₁ ε₂ := by
  have hcont := prop_bounded_lb_contamination_rand (n := n) hab hε hα0 hα14
  have hε' := mem_epsFull_iff.mp hε
  rw [ENNReal.ofReal_max, max_le_iff]
  refine ⟨?_, hcont⟩
  by_cases hhalf : 1 / 2 ≤ ε₁ + ε₂
  · refine (ENNReal.ofReal_le_ofReal ?_).trans hcont
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    have hdiv : (1 / 10 : ℝ) * (b - a) / Real.sqrt n ≤ (1 / 10 : ℝ) * (b - a) :=
      div_le_self (by nlinarith) hsqrt1
    nlinarith
  · push Not at hhalf
    have hn_pos : (0 : ℝ) < n := by positivity
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    let d : ℝ := 1 / (20 * Real.sqrt n)
    have hd_pos : 0 < d := by dsimp [d]; positivity
    have hd_le : d ≤ 1 / 20 := by
      dsimp [d]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hq_ge0 : 0 ≤ 1 / 2 + d := by linarith
    have hq_le1 : 1 / 2 + d ≤ 1 := by linarith
    have hp_ge0 : 0 ≤ 1 / 2 - d := by linarith
    have hp_le1 : 1 / 2 - d ≤ 1 := by linarith
    let P₁ : Measure ℝ := twoPoint (1 / 2 + d) a b
    let P₂ : Measure ℝ := twoPoint (1 / 2 - d) a b
    have : IsProbabilityMeasure P₁ := isProbabilityMeasure_twoPoint hq_ge0 hq_le1 a b
    have : IsProbabilityMeasure P₂ := isProbabilityMeasure_twoPoint hp_ge0 hp_le1 a b
    have hP₁_mem : P₁ ∈ pBdAll a b := by
      refine mem_pBdAll_iff.mpr ⟨(1 - (1 / 2 + d)) * a + (1 / 2 + d) * b, ?_,
        twoPoint_mem_pBd hq_ge0 hq_le1 hab.le⟩
      exact ⟨by nlinarith, by nlinarith⟩
    have hP₂_mem : P₂ ∈ pBdAll a b := by
      refine mem_pBdAll_iff.mpr ⟨(1 - (1 / 2 - d)) * a + (1 / 2 - d) * b, ?_,
        twoPoint_mem_pBd hp_ge0 hp_le1 hab.le⟩
      exact ⟨by nlinarith, by nlinarith⟩
    let c : ℝ := ε₁ + ε₂
    have hc0 : 0 ≤ c := add_nonneg hε'.1 hε'.2.1
    have hc1 : c < 1 := by dsimp [c]; linarith
    let M₁ : Measure RStar :=
      ENNReal.ofReal (1 - c) • P₁.map RStar.ofReal + ENNReal.ofReal c • Measure.dirac RStar.star
    let M₂ : Measure RStar :=
      ENNReal.ofReal (1 - c) • P₂.map RStar.ofReal + ENNReal.ofReal c • Measure.dirac RStar.star
    have hM_mem : ∀ (P : Measure ℝ) [IsProbabilityMeasure P],
        ENNReal.ofReal (1 - c) • P.map RStar.ofReal + ENNReal.ofReal c • Measure.dirac RStar.star ∈
          realisableModel P ε₁ ε₂ := fun P _ ↦ by
      refine mcar_subset_realisableModel hε'.1 hε'.2.1 hε'.2.2 ?_
      rw [realisableModel_def]
      refine ⟨hc0, le_rfl, by simpa using hε'.2.2, P.map RStar.ofReal, self_mem_mnar P, ?_⟩
      simp [c]
    have hM₁ : M₁ ∈ realisableModel P₁ ε₁ ε₂ := hM_mem P₁
    have hM₂ : M₂ ∈ realisableModel P₂ ε₁ ε₂ := hM_mem P₂
    have : IsProbabilityMeasure M₁ := realisableModel.isProbabilityMeasure hM₁
    have : IsProbabilityMeasure M₂ := realisableModel.isProbabilityMeasure hM₂
    have hkl : klDiv M₁ M₂ ≤ ENNReal.ofReal (1 / (25 * (n : ℝ))) := by
      refine (mcar_twoPoint_klDiv_le hab hd_pos (by linarith) hc0 hc1).trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have hd_sq : 16 * d ^ 2 = 1 / (25 * (n : ℝ)) := by
        dsimp [d]
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hn_pos.le]
        ring
      exact hd_sq.le
    have hsep : (1 / 10 : ℝ) * (b - a) / Real.sqrt n ≤ |(∫ x, x ∂P₂) - (∫ x, x ∂P₁)| := by
      have hm1 : ∫ x, x ∂P₁ = (1 - (1 / 2 + d)) * a + (1 / 2 + d) * b :=
        integral_twoPoint id hq_ge0 hq_le1 a b
      have hm2 : ∫ x, x ∂P₂ = (1 - (1 / 2 - d)) * a + (1 / 2 - d) * b :=
        integral_twoPoint id hp_ge0 hp_le1 a b
      rw [hm1, hm2,
        show ((1 - (1 / 2 - d)) * a + (1 / 2 - d) * b) -
            ((1 - (1 / 2 + d)) * a + (1 / 2 + d) * b) = -(2 * d * (b - a)) by ring,
        abs_neg, abs_of_pos (by positivity)]
      dsimp [d]
      have heq : 2 * (1 / (20 * Real.sqrt n)) * (b - a) = (1 / 10 : ℝ) * (b - a) / Real.sqrt n := by
        ring
      exact heq.ge
    have htv : ∀ B : Set (Fin n → RStar), MeasurableSet B →
        |(Measure.pi fun _ : Fin n ↦ M₁).real B - (Measure.pi fun _ : Fin n ↦ M₂).real B| ≤
          (1 / 7 : ℝ) := fun B hB ↦ by
      refine (abs_measureReal_pi_sub_le_of_klDiv_left n (by positivity) hkl hB).trans ?_
      have hval : (n : ℝ) * (1 / (25 * (n : ℝ))) / 2 = 1 / 50 := by
        field_simp [hn_pos.ne']
        norm_num
      rw [hval]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact le_minimaxLengthNonparamRand_of_two_hypotheses (by positivity) hα0 hε hε
      hP₁_mem hP₂_mem hP₂_mem hsep hM₁ hM₂ (by linarith) htv

/-- Proposition (Appendix D.1, `arXiv:2609.28336v1`): deterministic minimax confidence-interval
length lower bound for bounded distributions `pBdAll a b`. -/
theorem prop_bounded_lb {n : ℕ} (hn : 1 ≤ n) {a b ε₁ ε₂ α : ℝ} (hab : a < b)
    (hε : (ε₁, ε₂) ∈ epsFull) (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    ENNReal.ofReal (max ((1 / 10 : ℝ) * (b - a) / Real.sqrt n) ((b - a) * (ε₁ + ε₂))) ≤
      minimaxLengthNonparam n α (pBdAll a b)
        (ciClassNonparam n α (pBdAll a b) epsFull) ε₁ ε₂ :=
  (prop_bounded_lb_rand hn hab hε hα0 hα14).trans (minimaxLengthNonparamRand_le ε₁ ε₂)

/-- Asymptotic constant-sharp lower bound (Section 3.1.1, `arXiv:2609.28336v1`):
$\liminf_{n \to \infty} L_{n,\epsilon_1,\epsilon_2}(
\widehat{\mathcal{CI}}(\mathcal{P}_{\mathrm{BD}}, \mathcal{E}))
\ge (b - a)(\epsilon_1 + \epsilon_2)$. -/
theorem prop_bounded_lb_liminf {a b ε₁ ε₂ α : ℝ} (hab : a < b)
    (hε : (ε₁, ε₂) ∈ epsFull) (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    ENNReal.ofReal ((b - a) * (ε₁ + ε₂)) ≤
      Filter.liminf (fun n : ℕ ↦
        minimaxLengthNonparam n α (pBdAll a b)
          (ciClassNonparam n α (pBdAll a b) epsFull) ε₁ ε₂) Filter.atTop := by
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (ENNReal.ofReal_le_ofReal (le_max_right _ _)).trans
    (prop_bounded_lb hn hab hε hα0 hα14)

end BoundedLower

/-! ### General Orlicz Tail-Adaptation Impossibility (`prop:tail-adapt`, App E) -/

section TailAdaptation

/-- Orlicz distribution class $\mathcal{P}_\psi(\theta, \sigma)$: probability measures `P` on `ℝ`
with integrable identity, mean `θ`, and $\int \psi(|x - \theta| / \sigma) \,\mathrm{d}P \le 1$. -/
def orliczClass (ψ : ℝ≥0 → ℝ≥0∞) (θ σ : ℝ) : Set (Measure ℝ) :=
  {P | IsProbabilityMeasure P ∧ Integrable id P ∧ (∫ x, x ∂P) = θ ∧
    ∫⁻ x, ψ ‖(x - θ) / σ‖₊ ∂P ≤ 1}

/-- Union of `orliczClass ψ θ σ` over all real means `θ : ℝ`. -/
def orliczClassAll (ψ : ℝ≥0 → ℝ≥0∞) (σ : ℝ) : Set (Measure ℝ) :=
  ⋃ θ : ℝ, orliczClass ψ θ σ

/-- Two-point Orlicz contamination modulus $a_\psi(\sigma, \epsilon_1, \epsilon_2)$
(`prop:tail-adapt`, Appendix E of `arXiv:2609.28336v1`). -/
def aOrlicz (ψ : ℝ≥0 → ℝ≥0∞) (σ ε₁ ε₂ : ℝ) : ℝ :=
  sSup {a : ℝ | 0 ≤ a ∧
    ENNReal.ofReal (1 - ε₁ - ε₂) * ψ ‖a / σ‖₊ +
      ENNReal.ofReal (ε₁ + ε₂) * ψ ‖((1 - ε₁ - ε₂) / (ε₁ + ε₂)) * (a / σ)‖₊ ≤ 1}

lemma orliczClass_def (ψ : ℝ≥0 → ℝ≥0∞) (θ σ : ℝ) :
    orliczClass ψ θ σ =
      {P | IsProbabilityMeasure P ∧ Integrable id P ∧ (∫ x, x ∂P) = θ ∧
        ∫⁻ x, ψ ‖(x - θ) / σ‖₊ ∂P ≤ 1} := by
  unfold orliczClass; rfl

@[simp]
lemma mem_orliczClass_iff {ψ : ℝ≥0 → ℝ≥0∞} {θ σ : ℝ} {P : Measure ℝ} :
    P ∈ orliczClass ψ θ σ ↔
      IsProbabilityMeasure P ∧ Integrable id P ∧ (∫ x, x ∂P) = θ ∧
        ∫⁻ x, ψ ‖(x - θ) / σ‖₊ ∂P ≤ 1 := by
  rw [orliczClass_def]; rfl

lemma orliczClassAll_def (ψ : ℝ≥0 → ℝ≥0∞) (σ : ℝ) :
    orliczClassAll ψ σ = ⋃ θ : ℝ, orliczClass ψ θ σ := by
  unfold orliczClassAll; rfl

@[simp]
lemma mem_orliczClassAll_iff {ψ : ℝ≥0 → ℝ≥0∞} {σ : ℝ} {P : Measure ℝ} :
    P ∈ orliczClassAll ψ σ ↔ ∃ θ : ℝ, P ∈ orliczClass ψ θ σ := by
  simp only [orliczClassAll_def, Set.mem_iUnion]

lemma aOrlicz_def (ψ : ℝ≥0 → ℝ≥0∞) (σ ε₁ ε₂ : ℝ) :
    aOrlicz ψ σ ε₁ ε₂ =
      sSup {a : ℝ | 0 ≤ a ∧
        ENNReal.ofReal (1 - ε₁ - ε₂) * ψ ‖a / σ‖₊ +
          ENNReal.ofReal (ε₁ + ε₂) * ψ ‖((1 - ε₁ - ε₂) / (ε₁ + ε₂)) * (a / σ)‖₊ ≤ 1} := by
  unfold aOrlicz; rfl

private lemma dirac_mem_orliczClass {ψ : ℝ≥0 → ℝ≥0∞} (hψ0 : ψ 0 = 0) (a σ : ℝ) :
    Measure.dirac a ∈ orliczClass ψ a σ := by
  rw [mem_orliczClass_iff]
  refine ⟨inferInstance, integrable_dirac (by simp), by simp, ?_⟩
  rw [lintegral_dirac]
  simp [hψ0]

private lemma aOrlicz_le_minimaxLengthNonparamRand {n : ℕ}
    {ψ₁ ψ₂ : ℝ≥0 → ℝ≥0∞} (hψ₂0 : ψ₂ 0 = 0)
    {σ₁ σ₂ σ ε₁ ε₂ α : ℝ} (hε : (ε₁, ε₂) ∈ epsFull)
    (hε_pos : 0 < ε₁ + ε₂) (hε_lt : ε₁ + ε₂ < 1) (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    ENNReal.ofReal (aOrlicz ψ₁ σ₁ ε₁ ε₂) ≤
      minimaxLengthNonparamRand n α (orliczClassAll ψ₂ σ)
        (ciClassNonparamRand n α (orliczClassAll ψ₁ σ₁ ∪ orliczClassAll ψ₂ σ₂) epsFull) ε₁ ε₂ := by
  let L := minimaxLengthNonparamRand n α (orliczClassAll ψ₂ σ)
    (ciClassNonparamRand n α (orliczClassAll ψ₁ σ₁ ∪ orliczClassAll ψ₂ σ₂) epsFull) ε₁ ε₂
  change ENNReal.ofReal (aOrlicz ψ₁ σ₁ ε₁ ε₂) ≤ L
  let S : Set ℝ := {a : ℝ | 0 ≤ a ∧
    ENNReal.ofReal (1 - ε₁ - ε₂) * ψ₁ ‖a / σ₁‖₊ +
      ENNReal.ofReal (ε₁ + ε₂) * ψ₁ ‖((1 - ε₁ - ε₂) / (ε₁ + ε₂)) * (a / σ₁)‖₊ ≤ 1}
  change ENNReal.ofReal (sSup S) ≤ L
  by_cases htop : L = ⊤
  · rw [htop]; exact le_top
  · by_cases hpos : 0 < sSup S
    · rw [ENNReal.ofReal_le_iff_le_toReal htop]
      refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
      let c : ℝ := max (sSup S / 2) (sSup S - δ / 2)
      have hc_pos : 0 < c := lt_of_lt_of_le (half_pos hpos) (le_max_left _ _)
      have hc_lt : c < sSup S := max_lt (half_lt_self hpos) (by linarith)
      have hS_ne : S.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Real.sSup_empty] at hpos
        exact lt_irrefl 0 hpos
      rcases exists_lt_of_lt_csSup hS_ne hc_lt with ⟨a, haS, hca⟩
      have ha_pos : 0 < a := hc_pos.trans hca
      let p : ℝ := ε₁ + ε₂
      have hp0 : 0 ≤ p := hε_pos.le
      have hp1 : p ≤ 1 := hε_lt.le
      let b : ℝ := -((1 - p) / p) * a
      have hb_neg : b < 0 := by
        dsimp [b]
        have h1p : 0 < 1 - p := sub_pos.mpr hε_lt
        nlinarith [div_pos h1p hε_pos]
      have hab_ne : a ≠ b := by linarith
      let P₁ : Measure ℝ := twoPoint p a b
      let P₂ : Measure ℝ := Measure.dirac a
      have : IsProbabilityMeasure P₁ := isProbabilityMeasure_twoPoint hp0 hp1 a b
      have hp_ne : p ≠ 0 := hε_pos.ne'
      have hmean₁ : ∫ x, x ∂P₁ = 0 := by
        have h := integral_twoPoint id hp0 hp1 a b
        dsimp [P₁, b] at h ⊢
        rw [h]
        field_simp [hp_ne]
        ring
      have hP₁_orlicz : P₁ ∈ orliczClass ψ₁ 0 σ₁ := by
        rw [mem_orliczClass_iff]
        refine ⟨inferInstance, integrable_twoPoint id p a b, hmean₁, ?_⟩
        rw [lintegral_twoPoint]
        have hb_norm : ‖(b - 0) / σ₁‖₊ = ‖((1 - ε₁ - ε₂) / (ε₁ + ε₂)) * (a / σ₁)‖₊ := by
          have hsub : (b - 0) / σ₁ = -(((1 - ε₁ - ε₂) / (ε₁ + ε₂)) * (a / σ₁)) := by
            dsimp [b, p]; ring
          rw [hsub, nnNorm_neg]
        have ha_norm : ‖(a - 0) / σ₁‖₊ = ‖a / σ₁‖₊ := by simp
        rw [ha_norm, hb_norm, show 1 - p = 1 - ε₁ - ε₂ by dsimp [p]; ring]
        exact haS.2
      have hP₁_cov : P₁ ∈ orliczClassAll ψ₁ σ₁ ∪ orliczClassAll ψ₂ σ₂ :=
        Or.inl (mem_orliczClassAll_iff.mpr ⟨0, hP₁_orlicz⟩)
      have hP₂_len : P₂ ∈ orliczClassAll ψ₂ σ :=
        mem_orliczClassAll_iff.mpr ⟨a, dirac_mem_orliczClass hψ₂0 a σ⟩
      have hP₂_cov : P₂ ∈ orliczClassAll ψ₁ σ₁ ∪ orliczClassAll ψ₂ σ₂ :=
        Or.inr (mem_orliczClassAll_iff.mpr ⟨a, dirac_mem_orliczClass hψ₂0 a σ₂⟩)
      have hsep : a ≤ |(∫ x, x ∂P₂) - (∫ x, x ∂P₁)| := by
        rw [hmean₁, show ∫ x, x ∂P₂ = a by simp [P₂], sub_zero, abs_of_pos ha_pos]
      have hL_ge : ENNReal.ofReal a ≤ L :=
        le_minimaxLengthNonparamRand_of_same_obs ha_pos hα0 hα14
          (by simp : ((0 : ℝ), (1 : ℝ)) ∈ epsFull) hε hP₁_cov hP₂_cov hP₂_len hsep
          (obsOrStar_mem_realisableModel_twoPoint hp0 hp1 hab_ne)
          (obsOrStar_mem_realisableModel_dirac hε a)
      have ha_le : a ≤ L.toReal := (ENNReal.ofReal_le_iff_le_toReal htop).mp hL_ge
      have hcs : sSup S - δ / 2 ≤ c := le_max_right _ _
      linarith
    · rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hpos)]
      exact bot_le

/-- Proposition E.1 (`prop:tail-adapt`, `arXiv:2609.28336v1`, randomized version for `j = 2`):
any randomized confidence interval valid on `orliczClassAll ψ₁ σ₁ ∪ orliczClassAll ψ₂ σ₂` has
minimax length over `orliczClassAll ψ₂ σ` at least `max (aOrlicz ψ₁ σ₁ ε₁ ε₂) (aOrlicz ψ₂ σ₂ ε₁ ε₂)`
for `0 < ε₁ + ε₂ < 1`. -/
theorem prop_tail_adapt_rand {n : ℕ} {ψ₁ ψ₂ : ℝ≥0 → ℝ≥0∞}
    (_hψ₁0 : ψ₁ 0 = 0) (hψ₂0 : ψ₂ 0 = 0)
    {σ₁ σ₂ σ ε₁ ε₂ α : ℝ} (_hσ₁ : 0 < σ₁) (_hσ₂ : 0 < σ₂) (_hσ : 0 < σ) (_hσ_le : σ ≤ σ₂)
    (hε : (ε₁, ε₂) ∈ epsFull) (hε_pos : 0 < ε₁ + ε₂) (hε_lt : ε₁ + ε₂ < 1)
    (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    ENNReal.ofReal (max (aOrlicz ψ₁ σ₁ ε₁ ε₂) (aOrlicz ψ₂ σ₂ ε₁ ε₂)) ≤
      minimaxLengthNonparamRand n α (orliczClassAll ψ₂ σ)
        (ciClassNonparamRand n α (orliczClassAll ψ₁ σ₁ ∪ orliczClassAll ψ₂ σ₂) epsFull) ε₁ ε₂ := by
  rw [ENNReal.ofReal_max, max_le_iff]
  refine ⟨aOrlicz_le_minimaxLengthNonparamRand hψ₂0 hε hε_pos hε_lt hα0 hα14, ?_⟩
  have hsub : orliczClassAll ψ₂ σ₂ ∪ orliczClassAll ψ₂ σ₂ ⊆
      orliczClassAll ψ₁ σ₁ ∪ orliczClassAll ψ₂ σ₂ := by
    rw [Set.union_self]; exact Set.subset_union_right
  have hci_sub : ciClassNonparamRand n α (orliczClassAll ψ₁ σ₁ ∪ orliczClassAll ψ₂ σ₂) epsFull ⊆
      ciClassNonparamRand n α (orliczClassAll ψ₂ σ₂ ∪ orliczClassAll ψ₂ σ₂) epsFull := by
    intro ci hci
    rw [mem_ciClassNonparamRand_iff] at hci ⊢
    exact fun P hP hprob εa εb hεab M hM ↦ hci P (hsub hP) hprob εa εb hεab M hM
  exact (aOrlicz_le_minimaxLengthNonparamRand hψ₂0 hε hε_pos hε_lt hα0 hα14).trans
    (minimaxLengthNonparamRand_mono_class hci_sub ε₁ ε₂)

/-- Proposition E.1 (`prop:tail-adapt`, `arXiv:2609.28336v1`, deterministic version for `j = 2`). -/
theorem prop_tail_adapt {n : ℕ} {ψ₁ ψ₂ : ℝ≥0 → ℝ≥0∞}
    (hψ₁0 : ψ₁ 0 = 0) (hψ₂0 : ψ₂ 0 = 0)
    {σ₁ σ₂ σ ε₁ ε₂ α : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hσ : 0 < σ) (hσ_le : σ ≤ σ₂)
    (hε : (ε₁, ε₂) ∈ epsFull) (hε_pos : 0 < ε₁ + ε₂) (hε_lt : ε₁ + ε₂ < 1)
    (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    ENNReal.ofReal (max (aOrlicz ψ₁ σ₁ ε₁ ε₂) (aOrlicz ψ₂ σ₂ ε₁ ε₂)) ≤
      minimaxLengthNonparam n α (orliczClassAll ψ₂ σ)
        (ciClassNonparam n α (orliczClassAll ψ₁ σ₁ ∪ orliczClassAll ψ₂ σ₂) epsFull) ε₁ ε₂ :=
  (prop_tail_adapt_rand hψ₁0 hψ₂0 hσ₁ hσ₂ hσ hσ_le hε hε_pos hε_lt hα0 hα14).trans
    (minimaxLengthNonparamRand_le_minimaxLengthNonparam ε₁ ε₂)

/-- Symmetric counterpart of `prop_tail_adapt_rand` for `j = 1` (`orliczClassAll ψ₁ σ`). -/
theorem prop_tail_adapt_left_rand {n : ℕ} {ψ₁ ψ₂ : ℝ≥0 → ℝ≥0∞}
    (hψ₁0 : ψ₁ 0 = 0) (hψ₂0 : ψ₂ 0 = 0)
    {σ₁ σ₂ σ ε₁ ε₂ α : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hσ : 0 < σ) (hσ_le : σ ≤ σ₁)
    (hε : (ε₁, ε₂) ∈ epsFull) (hε_pos : 0 < ε₁ + ε₂) (hε_lt : ε₁ + ε₂ < 1)
    (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    ENNReal.ofReal (max (aOrlicz ψ₁ σ₁ ε₁ ε₂) (aOrlicz ψ₂ σ₂ ε₁ ε₂)) ≤
      minimaxLengthNonparamRand n α (orliczClassAll ψ₁ σ)
        (ciClassNonparamRand n α (orliczClassAll ψ₁ σ₁ ∪ orliczClassAll ψ₂ σ₂) epsFull) ε₁ ε₂ := by
  rw [max_comm, Set.union_comm]
  exact prop_tail_adapt_rand hψ₂0 hψ₁0 hσ₂ hσ₁ hσ hσ_le hε hε_pos hε_lt hα0 hα14

/-- Symmetric counterpart of `prop_tail_adapt` for `j = 1` (`orliczClassAll ψ₁ σ`). -/
theorem prop_tail_adapt_left {n : ℕ} {ψ₁ ψ₂ : ℝ≥0 → ℝ≥0∞}
    (hψ₁0 : ψ₁ 0 = 0) (hψ₂0 : ψ₂ 0 = 0)
    {σ₁ σ₂ σ ε₁ ε₂ α : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hσ : 0 < σ) (hσ_le : σ ≤ σ₁)
    (hε : (ε₁, ε₂) ∈ epsFull) (hε_pos : 0 < ε₁ + ε₂) (hε_lt : ε₁ + ε₂ < 1)
    (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    ENNReal.ofReal (max (aOrlicz ψ₁ σ₁ ε₁ ε₂) (aOrlicz ψ₂ σ₂ ε₁ ε₂)) ≤
      minimaxLengthNonparam n α (orliczClassAll ψ₁ σ)
        (ciClassNonparam n α (orliczClassAll ψ₁ σ₁ ∪ orliczClassAll ψ₂ σ₂) epsFull) ε₁ ε₂ :=
  (prop_tail_adapt_left_rand hψ₁0 hψ₂0 hσ₁ hσ₂ hσ hσ_le hε hε_pos hε_lt hα0 hα14).trans
    (minimaxLengthNonparamRand_le_minimaxLengthNonparam ε₁ ε₂)

/-- Boundary case `ε₁ + ε₂ = 1` of `prop_tail_adapt_rand`: when complete missingness is permitted,
the randomized minimax length over `orliczClassAll ψ₂ σ` is `⊤`. -/
theorem prop_tail_adapt_eq_top_of_sum_eq_one {n : ℕ} {ψ₁ ψ₂ : ℝ≥0 → ℝ≥0∞}
    (hψ₂0 : ψ₂ 0 = 0) {σ₁ σ₂ σ ε₁ ε₂ α : ℝ}
    (hε : (ε₁, ε₂) ∈ epsFull) (hsum : ε₁ + ε₂ = 1) (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    minimaxLengthNonparamRand n α (orliczClassAll ψ₂ σ)
      (ciClassNonparamRand n α (orliczClassAll ψ₁ σ₁ ∪ orliczClassAll ψ₂ σ₂) epsFull)
      ε₁ ε₂ = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  lift c to ℝ≥0 using hc.ne_top
  let r : ℝ := (c : ℝ) + 1
  have hr_pos : 0 < r := by dsimp [r]; positivity
  let P₁ : Measure ℝ := Measure.dirac 0
  let P₂ : Measure ℝ := Measure.dirac r
  have hP₁_cov : P₁ ∈ orliczClassAll ψ₁ σ₁ ∪ orliczClassAll ψ₂ σ₂ :=
    Or.inr (mem_orliczClassAll_iff.mpr ⟨0, dirac_mem_orliczClass hψ₂0 0 σ₂⟩)
  have hP₂_cov : P₂ ∈ orliczClassAll ψ₁ σ₁ ∪ orliczClassAll ψ₂ σ₂ :=
    Or.inr (mem_orliczClassAll_iff.mpr ⟨r, dirac_mem_orliczClass hψ₂0 r σ₂⟩)
  have hP₂_len : P₂ ∈ orliczClassAll ψ₂ σ :=
    mem_orliczClassAll_iff.mpr ⟨r, dirac_mem_orliczClass hψ₂0 r σ⟩
  have hsep : r ≤ |(∫ x, x ∂P₂) - (∫ x, x ∂P₁)| := by
    simp [P₁, P₂, abs_of_pos hr_pos]
  have hge := le_minimaxLengthNonparamRand_of_same_obs (n := n) hr_pos hα0 hα14 hε hε
    hP₁_cov hP₂_cov hP₂_len hsep
    (dirac_star_mem_realisableModel hε hsum)
    (dirac_star_mem_realisableModel hε hsum)
  calc
    (c : ℝ≥0∞) = ENNReal.ofReal (c : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (by dsimp [r]; linarith)
    _ ≤ _ := hge

end TailAdaptation

/-! ### Orlicz Class Identifications and `lemma_a1_a2` (`arXiv:2609.28336v1`, App E) -/

section LemmaA1A2

private lemma powerYoung_two_nnnorm (x : ℝ) :
    powerYoung 2 ‖x‖₊ = ENNReal.ofReal (x ^ 2) := by
  rw [powerYoung_apply, ENNReal.rpow_two, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
    Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]

private lemma expYoung_sq_nnnorm (x : ℝ) :
    expYoung (‖x‖₊ ^ 2) = ENNReal.ofReal (Real.exp (x ^ 2) - 1) := by
  rw [expYoung_apply]
  simp only [NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs]

private lemma expYoung_sq_zero : expYoung ((0 : ℝ≥0) ^ 2) = 0 := by
  rw [zero_pow two_ne_zero]
  exact isYoungFunction_expYoung.map_zero

private lemma orliczClass_powerYoung_two_eq_pFv {θ σ : ℝ} (hσ : 0 < σ) :
    orliczClass (powerYoung 2) θ σ = pFv θ σ := by
  ext P
  rw [mem_orliczClass_iff, mem_pFv_iff]
  constructor
  · rintro ⟨hprob, hint, hmean, hmod⟩
    have hpt : (fun x : ℝ ↦ powerYoung 2 ‖(x - θ) / σ‖₊) =
        fun x ↦ ENNReal.ofReal (((x - θ) / σ) ^ 2) := by
      ext x; exact powerYoung_two_nnnorm ((x - θ) / σ)
    rw [hpt] at hmod
    have hlt_top : ∫⁻ x, ENNReal.ofReal (((x - θ) / σ) ^ 2) ∂P < ⊤ :=
      hmod.trans_lt ENNReal.one_lt_top
    have hmeas_div : Measurable (fun x : ℝ ↦ ((x - θ) / σ) ^ 2) :=
      ((measurable_id.sub_const θ).div_const σ).pow_const 2
    have hint_div : Integrable (fun x : ℝ ↦ ((x - θ) / σ) ^ 2) P :=
      ⟨hmeas_div.aestronglyMeasurable, by
        simpa only [HasFiniteIntegral, Real.eNorm_of_nonneg (sq_nonneg _)] using hlt_top⟩
    have hint_sq : Integrable (fun x : ℝ ↦ (x - θ) ^ 2) P := by
      have heq : (fun x : ℝ ↦ (x - θ) ^ 2) = fun x ↦ σ ^ 2 * ((x - θ) / σ) ^ 2 := by
        ext x; rw [div_pow]; field_simp [hσ.ne']
      rw [heq]
      exact hint_div.const_mul (σ ^ 2)
    have hmeas_sub : Measurable (fun x : ℝ ↦ x - θ) := measurable_id.sub_const θ
    have hmemLp_sub : MemLp (fun x : ℝ ↦ x - θ) 2 P := by
      rw [memLp_two_iff_integrable_sq hmeas_sub.aestronglyMeasurable]
      simpa [Real.norm_eq_abs, sq_abs] using hint_sq
    have hmemLp : MemLp id 2 P := by
      have hid : (id : ℝ → ℝ) = (fun x ↦ x - θ) + fun _ ↦ θ := by ext x; simp
      rw [hid]; exact hmemLp_sub.add (memLp_const θ)
    have hvar : ∫ x, (x - θ) ^ 2 ∂P ≤ σ ^ 2 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_div (ae_of_all _ fun _ ↦ sq_nonneg _)] at hmod
      have h1 : ∫ x, ((x - θ) / σ) ^ 2 ∂P ≤ 1 :=
        (ENNReal.ofReal_le_one).mp hmod
      have h2 : ∫ x, ((x - θ) / σ) ^ 2 ∂P = (∫ x, (x - θ) ^ 2 ∂P) / σ ^ 2 := by
        simp_rw [div_pow, integral_div]
      rw [h2] at h1
      exact (div_le_one (pow_pos hσ 2)).mp h1
    exact ⟨hprob, hmemLp, hmean, hvar⟩
  · rintro ⟨hprob, hmemLp, hmean, hvar⟩
    refine ⟨hprob, hmemLp.integrable one_le_two, hmean, ?_⟩
    have hpt : (fun x : ℝ ↦ powerYoung 2 ‖(x - θ) / σ‖₊) =
        fun x ↦ ENNReal.ofReal (((x - θ) / σ) ^ 2) := by
      ext x; exact powerYoung_two_nnnorm ((x - θ) / σ)
    rw [hpt]
    have hmemLp_sub : MemLp (fun x : ℝ ↦ x - θ) 2 P := hmemLp.sub (memLp_const θ)
    have hint_sq : Integrable (fun x : ℝ ↦ (x - θ) ^ 2) P := by
      rw [memLp_two_iff_integrable_sq hmemLp_sub.aestronglyMeasurable] at hmemLp_sub
      simpa [Real.norm_eq_abs, sq_abs] using hmemLp_sub
    have hint_div : Integrable (fun x : ℝ ↦ ((x - θ) / σ) ^ 2) P := by
      simp_rw [div_pow]; exact hint_sq.div_const (σ ^ 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_div (ae_of_all _ fun _ ↦ sq_nonneg _)]
    have h2 : ∫ x, ((x - θ) / σ) ^ 2 ∂P = (∫ x, (x - θ) ^ 2 ∂P) / σ ^ 2 := by
      simp_rw [div_pow, integral_div]
    rw [h2]
    exact ENNReal.ofReal_le_one.mpr ((div_le_one (pow_pos hσ 2)).mpr hvar)

private lemma orliczClassAll_powerYoung_two_eq_pFvAll {σ : ℝ} (hσ : 0 < σ) :
    orliczClassAll (powerYoung 2) σ = pFvAll σ := by
  ext P
  simp only [mem_orliczClassAll_iff, mem_pFvAll_iff, orliczClass_powerYoung_two_eq_pFv hσ]

private lemma orliczClass_expYoung_sq_eq_pSg {θ σ : ℝ} :
    orliczClass (fun t : ℝ≥0 ↦ expYoung (t ^ 2)) θ σ = pSg θ σ := by
  ext P
  rw [mem_orliczClass_iff, mem_pSg_iff]
  have hpt : (fun x : ℝ ↦ expYoung (‖(x - θ) / σ‖₊ ^ 2)) =
      fun x ↦ ENNReal.ofReal (Real.exp (((x - θ) / σ) ^ 2) - 1) := by
    ext x; exact expYoung_sq_nnnorm ((x - θ) / σ)
  have hnn : ∀ x : ℝ, 0 ≤ Real.exp (((x - θ) / σ) ^ 2) - 1 := fun x ↦
    sub_nonneg.mpr (Real.one_le_exp (sq_nonneg _))
  constructor
  · rintro ⟨hprob, hint, hmean, hmod⟩
    rw [hpt] at hmod
    have hmeas : Measurable (fun x : ℝ ↦ Real.exp (((x - θ) / σ) ^ 2) - 1) :=
      (((measurable_id.sub_const θ).div_const σ).pow_const 2).exp.sub_const 1
    have hint_sub : Integrable (fun x : ℝ ↦ Real.exp (((x - θ) / σ) ^ 2) - 1) P :=
      ⟨hmeas.aestronglyMeasurable, by
        have heq : (fun x : ℝ ↦ ‖Real.exp (((x - θ) / σ) ^ 2) - 1‖ₑ) =
            fun x ↦ ENNReal.ofReal (Real.exp (((x - θ) / σ) ^ 2) - 1) := by
          ext x; exact Real.eNorm_of_nonneg (hnn x)
        rw [HasFiniteIntegral, heq]
        exact hmod.trans_lt ENNReal.one_lt_top⟩
    have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (((x - θ) / σ) ^ 2)) P := by
      have heq : (fun x : ℝ ↦ Real.exp (((x - θ) / σ) ^ 2)) =
          (fun x ↦ Real.exp (((x - θ) / σ) ^ 2) - 1) + fun _ ↦ 1 := by ext x; simp
      rw [heq]; exact hint_sub.add (integrable_const 1)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sub (ae_of_all _ hnn)] at hmod
    have hle1 : ∫ x, (Real.exp (((x - θ) / σ) ^ 2) - 1) ∂P ≤ 1 := ENNReal.ofReal_le_one.mp hmod
    rw [integral_sub hint_exp (integrable_const 1), integral_const, probReal_univ, one_smul] at hle1
    exact ⟨hprob, hint, hmean, hint_exp, by linarith⟩
  · rintro ⟨hprob, hint, hmean, hint_exp, hle2⟩
    refine ⟨hprob, hint, hmean, ?_⟩
    rw [hpt]
    have hint_sub : Integrable (fun x : ℝ ↦ Real.exp (((x - θ) / σ) ^ 2) - 1) P :=
      hint_exp.sub (integrable_const 1)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sub (ae_of_all _ hnn),
      integral_sub hint_exp (integrable_const 1), integral_const, probReal_univ, one_smul]
    exact ENNReal.ofReal_le_one.mpr (by linarith)

private lemma orliczClassAll_expYoung_sq_eq_pSgAll (σ : ℝ) :
    orliczClassAll (fun t : ℝ≥0 ↦ expYoung (t ^ 2)) σ = pSgAll σ := by
  ext P
  simp only [mem_orliczClassAll_iff, mem_pSgAll_iff, orliczClass_expYoung_sq_eq_pSg]

/-- Part 1 of Lemma E.1 (`lemma:a1-a2`, `arXiv:2609.28336v1`): exact formula for the quadratic
Orlicz modulus `aOrlicz (powerYoung 2) σ₁ ε₁ ε₂`. -/
lemma aOrlicz_powerYoung_two {σ₁ ε₁ ε₂ : ℝ} (hσ₁ : 0 < σ₁)
    (hε_pos : 0 < ε₁ + ε₂) (hε_lt : ε₁ + ε₂ < 1) :
    aOrlicz (powerYoung 2) σ₁ ε₁ ε₂ = σ₁ * Real.sqrt ((ε₁ + ε₂) / (1 - ε₁ - ε₂)) := by
  let p : ℝ := ε₁ + ε₂
  have hp_ne : p ≠ 0 := hε_pos.ne'
  have h1p : 0 < 1 - p := sub_pos.mpr hε_lt
  have h1p_eq : 1 - ε₁ - ε₂ = 1 - p := by dsimp [p]; ring
  let M : ℝ := σ₁ * Real.sqrt (p / (1 - p))
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  rw [aOrlicz_def]
  have hset : {a : ℝ | 0 ≤ a ∧
      ENNReal.ofReal (1 - ε₁ - ε₂) * powerYoung 2 ‖a / σ₁‖₊ +
        ENNReal.ofReal (ε₁ + ε₂) *
          powerYoung 2 ‖((1 - ε₁ - ε₂) / (ε₁ + ε₂)) * (a / σ₁)‖₊ ≤ 1} = Set.Icc 0 M := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, powerYoung_two_nnnorm, h1p_eq]
    refine and_congr_right fun ha ↦ ?_
    rw [← ENNReal.ofReal_mul h1p.le, ← ENNReal.ofReal_mul hε_pos.le,
      ← ENNReal.ofReal_add (mul_nonneg h1p.le (sq_nonneg _)) (mul_nonneg hε_pos.le (sq_nonneg _)),
      ENNReal.ofReal_le_one]
    have halg : (1 - p) * (a / σ₁) ^ 2 + p * ((1 - p) / p * (a / σ₁)) ^ 2 =
        a ^ 2 / (σ₁ ^ 2 * (p / (1 - p))) := by
      field_simp [hp_ne, h1p.ne', hσ₁.ne']
      ring
    rw [halg, div_le_one (by positivity)]
    have hMsq : M ^ 2 = σ₁ ^ 2 * (p / (1 - p)) := by
      dsimp [M]; rw [mul_pow, Real.sq_sqrt (div_nonneg hε_pos.le h1p.le)]
    rw [← hMsq]
    exact ⟨fun h ↦ (sq_le_sq₀ ha hM_nn).mp h, fun h ↦ (sq_le_sq₀ ha hM_nn).mpr h⟩
  rw [hset, csSup_Icc hM_nn, h1p_eq]

/-- Part 2 of Lemma E.1 (`lemma:a1-a2`, `arXiv:2609.28336v1`): lower bound for the sub-Gaussian
Orlicz modulus `aOrlicz (fun t : ℝ≥0 ↦ expYoung (t ^ 2)) σ₂ ε₁ ε₂`. -/
lemma le_aOrlicz_expYoung_sq {σ₂ ε₁ ε₂ : ℝ} (hσ₂ : 0 < σ₂)
    (hε_pos : 0 < ε₁ + ε₂) (hε_lt : ε₁ + ε₂ < 1) :
    σ₂ * min (Real.sqrt (Real.log (1 / (1 - ε₁ - ε₂))))
        ((ε₁ + ε₂) / (1 - ε₁ - ε₂) * Real.sqrt (Real.log (1 / (ε₁ + ε₂)))) ≤
      aOrlicz (fun t : ℝ≥0 ↦ expYoung (t ^ 2)) σ₂ ε₁ ε₂ := by
  let p : ℝ := ε₁ + ε₂
  have hp_nn : 0 ≤ p := hε_pos.le
  have hp_ne : p ≠ 0 := hε_pos.ne'
  have h1p : 0 < 1 - p := sub_pos.mpr hε_lt
  have h1p_eq : 1 - ε₁ - ε₂ = 1 - p := by dsimp [p]; ring
  let S : Set ℝ := {a : ℝ | 0 ≤ a ∧
    ENNReal.ofReal (1 - ε₁ - ε₂) * expYoung (‖a / σ₂‖₊ ^ 2) +
      ENNReal.ofReal (ε₁ + ε₂) *
        expYoung (‖((1 - ε₁ - ε₂) / (ε₁ + ε₂)) * (a / σ₂)‖₊ ^ 2) ≤ 1}
  rw [aOrlicz_def]
  change _ ≤ sSup S
  have hbdd : BddAbove S := by
    refine ⟨σ₂ / Real.sqrt (1 - p), fun a haS ↦ ?_⟩
    have h1 : ENNReal.ofReal (1 - p) * expYoung (‖a / σ₂‖₊ ^ 2) ≤ 1 := by
      rw [← h1p_eq]
      exact le_trans le_self_add haS.2
    rw [expYoung_sq_nnnorm, ← ENNReal.ofReal_mul h1p.le, ENNReal.ofReal_le_one] at h1
    have hexp : (a / σ₂) ^ 2 ≤ Real.exp ((a / σ₂) ^ 2) - 1 := by
      linarith [Real.add_one_le_exp ((a / σ₂) ^ 2)]
    have hsq : (1 - p) * (a / σ₂) ^ 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_left hexp h1p.le).trans h1
    have ha_sq : a ^ 2 ≤ (σ₂ / Real.sqrt (1 - p)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt h1p.le, le_div_iff₀ h1p]
      rw [div_pow] at hsq
      have hsq' : (1 - p) * a ^ 2 ≤ σ₂ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hsq (pow_nonneg hσ₂.le 2)
        rw [one_mul, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hσ₂.ne')] at hmul
        exact hmul
      linarith
    exact (sq_le_sq₀ haS.1 (by positivity)).mp ha_sq
  refine le_csSup hbdd ?_
  let a₀ : ℝ := σ₂ * min (Real.sqrt (Real.log (1 / (1 - p))))
    (p / (1 - p) * Real.sqrt (Real.log (1 / p)))
  have hlog1 : 0 ≤ Real.log (1 / (1 - p)) :=
    Real.log_nonneg ((one_le_div h1p).mpr (by linarith))
  have hlog2 : 0 ≤ Real.log (1 / p) :=
    Real.log_nonneg ((one_le_div hε_pos).mpr (by linarith))
  have ha₀_nn : 0 ≤ a₀ := by dsimp [a₀]; positivity
  have hdiv_le1 : a₀ / σ₂ ≤ Real.sqrt (Real.log (1 / (1 - p))) := by
    dsimp [a₀]; rw [mul_div_cancel_left₀ _ hσ₂.ne']; exact min_le_left _ _
  have hdiv_le2 : (1 - p) / p * (a₀ / σ₂) ≤ Real.sqrt (Real.log (1 / p)) := by
    have hle : a₀ / σ₂ ≤ p / (1 - p) * Real.sqrt (Real.log (1 / p)) := by
      dsimp [a₀]; rw [mul_div_cancel_left₀ _ hσ₂.ne']; exact min_le_right _ _
    calc
      (1 - p) / p * (a₀ / σ₂)
        ≤ (1 - p) / p * (p / (1 - p) * Real.sqrt (Real.log (1 / p))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = Real.sqrt (Real.log (1 / p)) := by field_simp [h1p.ne', hp_ne]
  have hterm1 : (1 - p) * (Real.exp ((a₀ / σ₂) ^ 2) - 1) ≤ p := by
    have hsq : (a₀ / σ₂) ^ 2 ≤ Real.log (1 / (1 - p)) := by
      calc
        (a₀ / σ₂) ^ 2 ≤ (Real.sqrt (Real.log (1 / (1 - p)))) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg ha₀_nn hσ₂.le) hdiv_le1 2
        _ = Real.log (1 / (1 - p)) := Real.sq_sqrt hlog1
    have hexp : Real.exp ((a₀ / σ₂) ^ 2) ≤ 1 / (1 - p) :=
      (Real.exp_le_exp.mpr hsq).trans_eq (Real.exp_log (div_pos one_pos h1p))
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hexp 1) h1p.le
    refine hmul.trans_eq ?_
    field_simp [h1p.ne']
    ring
  have hterm2 : p * (Real.exp (((1 - p) / p * (a₀ / σ₂)) ^ 2) - 1) ≤ 1 - p := by
    have hsq : ((1 - p) / p * (a₀ / σ₂)) ^ 2 ≤ Real.log (1 / p) := by
      calc
        ((1 - p) / p * (a₀ / σ₂)) ^ 2 ≤ (Real.sqrt (Real.log (1 / p))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hdiv_le2 2
        _ = Real.log (1 / p) := Real.sq_sqrt hlog2
    have hexp : Real.exp (((1 - p) / p * (a₀ / σ₂)) ^ 2) ≤ 1 / p :=
      (Real.exp_le_exp.mpr hsq).trans_eq (Real.exp_log (div_pos one_pos hε_pos))
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hexp 1) hp_nn
    refine hmul.trans_eq ?_
    field_simp [hp_ne]
  refine ⟨by rwa [h1p_eq], ?_⟩
  simp only [expYoung_sq_nnnorm, h1p_eq]
  change ENNReal.ofReal (1 - p) * ENNReal.ofReal (Real.exp ((a₀ / σ₂) ^ 2) - 1) +
      ENNReal.ofReal p * ENNReal.ofReal (Real.exp (((1 - p) / p * (a₀ / σ₂)) ^ 2) - 1) ≤ 1
  rw [← ENNReal.ofReal_mul h1p.le, ← ENNReal.ofReal_mul hε_pos.le,
    ← ENNReal.ofReal_add (mul_nonneg h1p.le (sub_nonneg.mpr (Real.one_le_exp (sq_nonneg _))))
      (mul_nonneg hε_pos.le (sub_nonneg.mpr (Real.one_le_exp (sq_nonneg _)))),
    ENNReal.ofReal_le_one]
  linarith

/-- Lemma E.1 (`lemma:a1-a2`, `arXiv:2609.28336v1`): combined evaluation of `aOrlicz` for
`powerYoung 2` and lower bound for `fun t : ℝ≥0 ↦ expYoung (t ^ 2)`. -/
lemma lemma_a1_a2 {σ₁ σ₂ ε₁ ε₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hε_pos : 0 < ε₁ + ε₂) (hε_lt : ε₁ + ε₂ < 1) :
    aOrlicz (powerYoung 2) σ₁ ε₁ ε₂ = σ₁ * Real.sqrt ((ε₁ + ε₂) / (1 - ε₁ - ε₂)) ∧
      σ₂ * min (Real.sqrt (Real.log (1 / (1 - ε₁ - ε₂))))
          ((ε₁ + ε₂) / (1 - ε₁ - ε₂) * Real.sqrt (Real.log (1 / (ε₁ + ε₂)))) ≤
        aOrlicz (fun t : ℝ≥0 ↦ expYoung (t ^ 2)) σ₂ ε₁ ε₂ :=
  ⟨aOrlicz_powerYoung_two hσ₁ hε_pos hε_lt, le_aOrlicz_expYoung_sq hσ₂ hε_pos hε_lt⟩

end LemmaA1A2

/-! ### Sub-Gaussian and Finite-Variance Minimax Lower Bounds -/

section SubGaussianAndFiniteVarianceLower

private lemma parametric_pSg_lb_rand {n : ℕ} (hn : 1 ≤ n) {σ ε₁ ε₂ α : ℝ} (hσ : 0 < σ)
    {PSetCov : Set (Measure ℝ)} (hsub : pSgAll σ ⊆ PSetCov)
    (hε : (ε₁, ε₂) ∈ epsFull) (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    ENNReal.ofReal ((1 / 32 : ℝ) * σ / Real.sqrt n) ≤
      minimaxLengthNonparamRand n α (pSgAll σ)
        (ciClassNonparamRand n α PSetCov epsFull) ε₁ ε₂ := by
  have hε' := mem_epsFull_iff.mp hε
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  let s : ℝ := σ / 2
  have hs_pos : 0 < s := half_pos hσ
  by_cases hsum1 : ε₁ + ε₂ = 1
  · let r₀ : ℝ := (1 / 32 : ℝ) * σ / Real.sqrt n
    have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
    let P₁ : Measure ℝ := normalDist 0 s
    let P₂ : Measure ℝ := normalDist r₀ s
    have hP₁_len : P₁ ∈ pSgAll σ := mem_pSgAll_iff.mpr ⟨0, normalDist_mem_pSg 0 hσ⟩
    have hP₂_len : P₂ ∈ pSgAll σ := mem_pSgAll_iff.mpr ⟨r₀, normalDist_mem_pSg r₀ hσ⟩
    have hmean₁ : ∫ x, x ∂P₁ = 0 := by
      dsimp [P₁]; rw [normalDist_def]; exact integral_id_gaussianReal
    have hmean₂ : ∫ x, x ∂P₂ = r₀ := by
      dsimp [P₂]; rw [normalDist_def]; exact integral_id_gaussianReal
    have hsep : r₀ ≤ |(∫ x, x ∂P₂) - (∫ x, x ∂P₁)| := by
      rw [hmean₁, hmean₂, sub_zero, abs_of_pos hr₀]
    exact le_minimaxLengthNonparamRand_of_same_obs hr₀ hα0 hα14 hε hε
      (hsub hP₁_len) (hsub hP₂_len) hP₂_len hsep
      (dirac_star_mem_realisableModel hε hsum1)
      (dirac_star_mem_realisableModel hε hsum1)
  · have hc0 : 0 ≤ ε₁ + ε₂ := add_nonneg hε'.1 hε'.2.1
    have hc1 : ε₁ + ε₂ < 1 := lt_of_le_of_ne hε'.2.2 hsum1
    let c : ℝ := ε₁ + ε₂
    let a : ℝ := (1 / 64 : ℝ) * σ / Real.sqrt n
    have ha_pos : 0 < a := by dsimp [a]; positivity
    let P₁ : Measure ℝ := normalDist (-a) s
    let P₂ : Measure ℝ := normalDist a s
    have hP₁_len : P₁ ∈ pSgAll σ := mem_pSgAll_iff.mpr ⟨-a, normalDist_mem_pSg (-a) hσ⟩
    have hP₂_len : P₂ ∈ pSgAll σ := mem_pSgAll_iff.mpr ⟨a, normalDist_mem_pSg a hσ⟩
    have hmean₁ : ∫ x, x ∂P₁ = -a := by
      dsimp [P₁]; rw [normalDist_def]; exact integral_id_gaussianReal
    have hmean₂ : ∫ x, x ∂P₂ = a := by
      dsimp [P₂]; rw [normalDist_def]; exact integral_id_gaussianReal
    have hsep : (1 / 32 : ℝ) * σ / Real.sqrt n ≤ |(∫ x, x ∂P₂) - (∫ x, x ∂P₁)| := by
      rw [hmean₁, hmean₂, sub_neg_eq_add, abs_of_pos (by linarith)]
      have heq : a + a = (1 / 32 : ℝ) * σ / Real.sqrt n := by dsimp [a]; ring
      exact heq.ge
    let v : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
    have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 hs_pos.ne')
    let M₁ : Measure RStar :=
      measureOfDensity volume (fun x ↦ (1 - c) * gaussianPDFReal (-a) v x) c
    let M₂ : Measure RStar :=
      measureOfDensity volume (fun x ↦ (1 - c) * gaussianPDFReal a v x) c
    have hM_mem : ∀ θ : ℝ,
        measureOfDensity volume (fun x ↦ (1 - c) * gaussianPDFReal θ v x) c ∈
          realisableModel (normalDist θ s) ε₁ ε₂ := fun θ ↦ by
      refine mem_realisableModel_normalDist_of_density hs_pos
        ((integrable_gaussianPDFReal θ v).const_mul (1 - c))
        (fun x ↦ mul_nonneg (sub_nonneg.mpr hε'.2.2) (gaussianPDFReal_nonneg θ v x))
        hc0 ?_ hε'.1 hε'.2.1 hε'.2.2 fun x ↦ ?_
      · rw [integral_const_mul, integral_gaussianPDFReal_eq_one θ hv, mul_one, sub_add_cancel]
      · refine ⟨le_of_eq (by dsimp [c]; ring), ?_⟩
        exact mul_le_mul_of_nonneg_right (by dsimp [c]; linarith) (gaussianPDFReal_nonneg θ v x)
    have hM₁ : M₁ ∈ realisableModel P₁ ε₁ ε₂ := hM_mem (-a)
    have hM₂ : M₂ ∈ realisableModel P₂ ε₁ ε₂ := hM_mem a
    have : IsProbabilityMeasure M₁ := realisableModel.isProbabilityMeasure hM₁
    have : IsProbabilityMeasure M₂ := realisableModel.isProbabilityMeasure hM₂
    have hkl : klDiv M₁ M₂ ≤ ENNReal.ofReal (1 / (512 * (n : ℝ))) := by
      refine (mcar_klDiv_le hs_pos hc0 hc1).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1c_le : 1 - c ≤ 1 := by linarith
      have hnonneg : 0 ≤ 2 * a ^ 2 / s ^ 2 := by positivity
      calc
        (1 - c) * 2 * a ^ 2 / s ^ 2 = (1 - c) * (2 * a ^ 2 / s ^ 2) := by ring
        _ ≤ 1 * (2 * a ^ 2 / s ^ 2) := mul_le_mul_of_nonneg_right h1c_le hnonneg
        _ = 1 / (512 * (n : ℝ)) := by
            dsimp [a, s]
            rw [div_pow, Real.sq_sqrt hn_pos.le]
            field_simp [hσ.ne', hn_pos.ne']
            ring
    have htv : ∀ B : Set (Fin n → RStar), MeasurableSet B →
        |(Measure.pi fun _ : Fin n ↦ M₁).real B - (Measure.pi fun _ : Fin n ↦ M₂).real B| ≤
          (1 / 32 : ℝ) := fun B hB ↦ by
      refine (abs_measureReal_pi_sub_le_of_klDiv_left n (by positivity) hkl hB).trans ?_
      have hval : (n : ℝ) * (1 / (512 * (n : ℝ))) / 2 = (1 / 32 : ℝ) ^ 2 := by
        field_simp [hn_pos.ne']
        norm_num
      rw [hval, Real.sqrt_sq (by norm_num)]
    exact le_minimaxLengthNonparamRand_of_two_hypotheses (by positivity) hα0 hε hε
      (hsub hP₁_len) (hsub hP₂_len) hP₂_len hsep hM₁ hM₂ (by linarith) htv

/-- Proposition D.2 (`prop:sub-gaussian-lb`, `arXiv:2609.28336v1`, randomized version):
minimax confidence-interval length lower bound for sub-Gaussian distributions `pSgAll σ_max` on
the nondegenerate contamination domain `ε₁ + ε₂ < 1` (see `prop_sub_gaussian_lb_rand_eq_top` when
`ε₁ + ε₂ = 1`). -/
theorem prop_sub_gaussian_lb_rand {n : ℕ} (hn : 1 ≤ n) {σ_max ε₁ ε₂ α : ℝ} (hσ_max : 0 < σ_max)
    (hε : (ε₁, ε₂) ∈ epsFull) (hε_lt : ε₁ + ε₂ < 1) (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    ENNReal.ofReal (max ((1 / 32 : ℝ) * σ_max / Real.sqrt n)
      (σ_max * min (Real.sqrt (Real.log (1 / (1 - ε₁ - ε₂))))
        ((ε₁ + ε₂) / (1 - ε₁ - ε₂) * Real.sqrt (Real.log (1 / (ε₁ + ε₂)))))) ≤
      minimaxLengthNonparamRand n α (pSgAll σ_max)
        (ciClassNonparamRand n α (pSgAll σ_max) epsFull) ε₁ ε₂ := by
  have hε' := mem_epsFull_iff.mp hε
  have hparam := parametric_pSg_lb_rand hn hσ_max Subset.rfl hε hα0 hα14
  rw [ENNReal.ofReal_max, max_le_iff]
  refine ⟨hparam, ?_⟩
  by_cases hsum0 : ε₁ + ε₂ = 0
  · have hzero : σ_max * min (Real.sqrt (Real.log (1 / (1 - ε₁ - ε₂))))
        ((ε₁ + ε₂) / (1 - ε₁ - ε₂) * Real.sqrt (Real.log (1 / (ε₁ + ε₂)))) = 0 := by
      have h1 : 1 - ε₁ - ε₂ = 1 := by linarith
      rw [hsum0, h1]
      simp
    rw [hzero, ENNReal.ofReal_zero]
    exact bot_le
  · have hε_pos : 0 < ε₁ + ε₂ := lt_of_le_of_ne (add_nonneg hε'.1 hε'.2.1) (Ne.symm hsum0)
    have hta := prop_tail_adapt_rand (n := n)
      (ψ₁ := fun t : ℝ≥0 ↦ expYoung (t ^ 2)) (ψ₂ := fun t : ℝ≥0 ↦ expYoung (t ^ 2))
      expYoung_sq_zero expYoung_sq_zero hσ_max hσ_max hσ_max le_rfl hε hε_pos hε_lt hα0 hα14
    rw [Set.union_self, max_self, orliczClassAll_expYoung_sq_eq_pSgAll] at hta
    exact (ENNReal.ofReal_le_ofReal (le_aOrlicz_expYoung_sq hσ_max hε_pos hε_lt)).trans hta

/-- Boundary case `ε₁ + ε₂ = 1` of `prop_sub_gaussian_lb_rand`: the randomized minimax length
over `pSgAll σ_max` is `⊤`. -/
theorem prop_sub_gaussian_lb_rand_eq_top {n : ℕ} {σ_max ε₁ ε₂ α : ℝ}
    (hε : (ε₁, ε₂) ∈ epsFull) (hsum1 : ε₁ + ε₂ = 1) (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    minimaxLengthNonparamRand n α (pSgAll σ_max)
      (ciClassNonparamRand n α (pSgAll σ_max) epsFull) ε₁ ε₂ = ⊤ := by
  have htop := prop_tail_adapt_eq_top_of_sum_eq_one (n := n)
    (ψ₁ := fun t : ℝ≥0 ↦ expYoung (t ^ 2)) (ψ₂ := fun t : ℝ≥0 ↦ expYoung (t ^ 2))
    (σ₁ := σ_max) (σ₂ := σ_max) (σ := σ_max) expYoung_sq_zero hε hsum1 hα0 hα14
  simpa only [Set.union_self, orliczClassAll_expYoung_sq_eq_pSgAll] using htop

/-- Proposition D.2 (`prop:sub-gaussian-lb`, `arXiv:2609.28336v1`, deterministic version):
minimax confidence-interval length lower bound for sub-Gaussian distributions `pSgAll σ_max` on
`ε₁ + ε₂ < 1`. -/
theorem prop_sub_gaussian_lb {n : ℕ} (hn : 1 ≤ n) {σ_max ε₁ ε₂ α : ℝ} (hσ_max : 0 < σ_max)
    (hε : (ε₁, ε₂) ∈ epsFull) (hε_lt : ε₁ + ε₂ < 1) (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    ENNReal.ofReal (max ((1 / 32 : ℝ) * σ_max / Real.sqrt n)
      (σ_max * min (Real.sqrt (Real.log (1 / (1 - ε₁ - ε₂))))
        ((ε₁ + ε₂) / (1 - ε₁ - ε₂) * Real.sqrt (Real.log (1 / (ε₁ + ε₂)))))) ≤
      minimaxLengthNonparam n α (pSgAll σ_max)
        (ciClassNonparam n α (pSgAll σ_max) epsFull) ε₁ ε₂ :=
  (prop_sub_gaussian_lb_rand hn hσ_max hε hε_lt hα0 hα14).trans
    (minimaxLengthNonparamRand_le ε₁ ε₂)

/-- Boundary case `ε₁ + ε₂ = 1` of `prop_sub_gaussian_lb`: the minimax length over
`pSgAll σ_max` is `⊤`. -/
theorem prop_sub_gaussian_lb_eq_top {n : ℕ} {σ_max ε₁ ε₂ α : ℝ}
    (hε : (ε₁, ε₂) ∈ epsFull) (hsum1 : ε₁ + ε₂ = 1) (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    minimaxLengthNonparam n α (pSgAll σ_max)
      (ciClassNonparam n α (pSgAll σ_max) epsFull) ε₁ ε₂ = ⊤ :=
  top_le_iff.mp ((prop_sub_gaussian_lb_rand_eq_top hε hsum1 hα0 hα14).symm.trans_le
    (minimaxLengthNonparamRand_le ε₁ ε₂))

/-- Proposition 3.1 (`thm:finite-variance-lb`, `arXiv:2609.28336v1`, randomized version):
for `ε₁ + ε₂ < 1`, any randomized confidence interval valid over `pFvAll σ_max` has minimax
length restricted to `pSgAll σ` (`0 < σ ≤ σ_max`) at least
`max ((1 / 32) * σ / √n) (σ_max * √((ε₁ + ε₂) / (1 - ε₁ - ε₂)))` (and `= ⊤` at `ε₁ + ε₂ = 1`,
see `prop_finite_variance_lb_rand_eq_top`). -/
theorem prop_finite_variance_lb_rand {n : ℕ} (hn : 1 ≤ n) {σ σ_max ε₁ ε₂ α : ℝ}
    (hσ : 0 < σ) (hσ_le : σ ≤ σ_max) (hε : (ε₁, ε₂) ∈ epsFull) (hε_lt : ε₁ + ε₂ < 1)
    (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    ENNReal.ofReal (max ((1 / 32 : ℝ) * σ / Real.sqrt n)
      (σ_max * Real.sqrt ((ε₁ + ε₂) / (1 - ε₁ - ε₂)))) ≤
      minimaxLengthNonparamRand n α (pSgAll σ)
        (ciClassNonparamRand n α (pFvAll σ_max) epsFull) ε₁ ε₂ := by
  have hε' := mem_epsFull_iff.mp hε
  have hσ_max : 0 < σ_max := hσ.trans_le hσ_le
  have hsub : pSgAll σ ⊆ pFvAll σ_max := fun P hP ↦ by
    rw [mem_pSgAll_iff] at hP
    rcases hP with ⟨θ, hPθ⟩
    exact mem_pFvAll_iff.mpr ⟨θ, pSg_subset_pFv hσ_max (pSg_mono_scale hσ hσ_le hPθ)⟩
  have hparam := parametric_pSg_lb_rand hn hσ hsub hε hα0 hα14
  rw [ENNReal.ofReal_max, max_le_iff]
  refine ⟨hparam, ?_⟩
  have hunion : orliczClassAll (powerYoung 2) σ_max ∪
      orliczClassAll (fun t : ℝ≥0 ↦ expYoung (t ^ 2)) σ_max = pFvAll σ_max := by
    rw [orliczClassAll_powerYoung_two_eq_pFvAll hσ_max,
      orliczClassAll_expYoung_sq_eq_pSgAll σ_max,
      Set.union_eq_left.mpr (pSgAll_subset_pFvAll hσ_max)]
  by_cases hsum0 : ε₁ + ε₂ = 0
  · rw [hsum0, zero_div, Real.sqrt_zero, mul_zero, ENNReal.ofReal_zero]
    exact bot_le
  · have hε_pos : 0 < ε₁ + ε₂ := lt_of_le_of_ne (add_nonneg hε'.1 hε'.2.1) (Ne.symm hsum0)
    have hta := prop_tail_adapt_rand (n := n)
      (ψ₁ := powerYoung 2) (ψ₂ := fun t : ℝ≥0 ↦ expYoung (t ^ 2))
      (isYoungFunction_powerYoung (p := 2) (by norm_num)).map_zero expYoung_sq_zero
      hσ_max hσ_max hσ hσ_le hε hε_pos hε_lt hα0 hα14
    rw [hunion, orliczClassAll_expYoung_sq_eq_pSgAll σ] at hta
    refine (ENNReal.ofReal_le_ofReal ?_).trans hta
    rw [← aOrlicz_powerYoung_two hσ_max hε_pos hε_lt]
    exact le_max_left _ _

/-- Boundary case `ε₁ + ε₂ = 1` of `prop_finite_variance_lb_rand`: the randomized minimax length
equals `⊤`. -/
theorem prop_finite_variance_lb_rand_eq_top {n : ℕ} {σ σ_max ε₁ ε₂ α : ℝ}
    (hσ_max : 0 < σ_max) (hε : (ε₁, ε₂) ∈ epsFull) (hsum1 : ε₁ + ε₂ = 1)
    (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    minimaxLengthNonparamRand n α (pSgAll σ)
      (ciClassNonparamRand n α (pFvAll σ_max) epsFull) ε₁ ε₂ = ⊤ := by
  have hunion : orliczClassAll (powerYoung 2) σ_max ∪
      orliczClassAll (fun t : ℝ≥0 ↦ expYoung (t ^ 2)) σ_max = pFvAll σ_max := by
    rw [orliczClassAll_powerYoung_two_eq_pFvAll hσ_max,
      orliczClassAll_expYoung_sq_eq_pSgAll σ_max,
      Set.union_eq_left.mpr (pSgAll_subset_pFvAll hσ_max)]
  have htop := prop_tail_adapt_eq_top_of_sum_eq_one (n := n)
    (ψ₁ := powerYoung 2) (ψ₂ := fun t : ℝ≥0 ↦ expYoung (t ^ 2))
    (σ₁ := σ_max) (σ₂ := σ_max) (σ := σ) expYoung_sq_zero hε hsum1 hα0 hα14
  simpa only [hunion, orliczClassAll_expYoung_sq_eq_pSgAll σ] using htop

/-- Proposition 3.1 (`thm:finite-variance-lb`, `arXiv:2609.28336v1`, deterministic version):
impossibility of adapting from finite-variance to sub-Gaussian tails on `ε₁ + ε₂ < 1`. -/
theorem prop_finite_variance_lb {n : ℕ} (hn : 1 ≤ n) {σ σ_max ε₁ ε₂ α : ℝ}
    (hσ : 0 < σ) (hσ_le : σ ≤ σ_max) (hε : (ε₁, ε₂) ∈ epsFull) (hε_lt : ε₁ + ε₂ < 1)
    (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    ENNReal.ofReal (max ((1 / 32 : ℝ) * σ / Real.sqrt n)
      (σ_max * Real.sqrt ((ε₁ + ε₂) / (1 - ε₁ - ε₂)))) ≤
      minimaxLengthNonparam n α (pSgAll σ)
        (ciClassNonparam n α (pFvAll σ_max) epsFull) ε₁ ε₂ :=
  (prop_finite_variance_lb_rand hn hσ hσ_le hε hε_lt hα0 hα14).trans
    (minimaxLengthNonparamRand_le_minimaxLengthNonparam ε₁ ε₂)

/-- Boundary case `ε₁ + ε₂ = 1` of `prop_finite_variance_lb`: the minimax length equals `⊤`. -/
theorem prop_finite_variance_lb_eq_top {n : ℕ} {σ σ_max ε₁ ε₂ α : ℝ}
    (hσ_max : 0 < σ_max) (hε : (ε₁, ε₂) ∈ epsFull) (hsum1 : ε₁ + ε₂ = 1)
    (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    minimaxLengthNonparam n α (pSgAll σ)
      (ciClassNonparam n α (pFvAll σ_max) epsFull) ε₁ ε₂ = ⊤ :=
  top_le_iff.mp ((prop_finite_variance_lb_rand_eq_top hσ_max hε hsum1 hα0 hα14).symm.trans_le
    (minimaxLengthNonparamRand_le_minimaxLengthNonparam ε₁ ε₂))

/-- Immediate randomized minimax lower bound on `pFvAll σ_max` for `ε₁ + ε₂ < 1`, deduced from
`prop_finite_variance_lb_rand` via `pSgAll σ_max ⊆ pFvAll σ_max`. -/
theorem prop_finite_variance_lb_pFv_rand {n : ℕ} (hn : 1 ≤ n) {σ_max ε₁ ε₂ α : ℝ}
    (hσ_max : 0 < σ_max) (hε : (ε₁, ε₂) ∈ epsFull) (hε_lt : ε₁ + ε₂ < 1)
    (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    ENNReal.ofReal (max ((1 / 32 : ℝ) * σ_max / Real.sqrt n)
      (σ_max * Real.sqrt ((ε₁ + ε₂) / (1 - ε₁ - ε₂)))) ≤
      minimaxLengthNonparamRand n α (pFvAll σ_max)
        (ciClassNonparamRand n α (pFvAll σ_max) epsFull) ε₁ ε₂ :=
  (prop_finite_variance_lb_rand hn hσ_max le_rfl hε hε_lt hα0 hα14).trans
    (minimaxLengthNonparamRand_mono_model (pSgAll_subset_pFvAll hσ_max) _ ε₁ ε₂)

/-- Boundary case `ε₁ + ε₂ = 1` of `prop_finite_variance_lb_pFv_rand`: the randomized minimax
length equals `⊤`. -/
theorem prop_finite_variance_lb_pFv_rand_eq_top {n : ℕ} {σ_max ε₁ ε₂ α : ℝ}
    (hσ_max : 0 < σ_max) (hε : (ε₁, ε₂) ∈ epsFull) (hsum1 : ε₁ + ε₂ = 1)
    (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    minimaxLengthNonparamRand n α (pFvAll σ_max)
      (ciClassNonparamRand n α (pFvAll σ_max) epsFull) ε₁ ε₂ = ⊤ :=
  top_le_iff.mp ((prop_finite_variance_lb_rand_eq_top hσ_max hε hsum1 hα0 hα14).symm.trans_le
    (minimaxLengthNonparamRand_mono_model (pSgAll_subset_pFvAll hσ_max) _ ε₁ ε₂))

/-- Immediate deterministic minimax lower bound on `pFvAll σ_max` for `ε₁ + ε₂ < 1`, deduced from
`prop_finite_variance_lb` via `pSgAll σ_max ⊆ pFvAll σ_max`. -/
theorem prop_finite_variance_lb_pFv {n : ℕ} (hn : 1 ≤ n) {σ_max ε₁ ε₂ α : ℝ}
    (hσ_max : 0 < σ_max) (hε : (ε₁, ε₂) ∈ epsFull) (hε_lt : ε₁ + ε₂ < 1)
    (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    ENNReal.ofReal (max ((1 / 32 : ℝ) * σ_max / Real.sqrt n)
      (σ_max * Real.sqrt ((ε₁ + ε₂) / (1 - ε₁ - ε₂)))) ≤
      minimaxLengthNonparam n α (pFvAll σ_max)
        (ciClassNonparam n α (pFvAll σ_max) epsFull) ε₁ ε₂ :=
  (prop_finite_variance_lb_pFv_rand hn hσ_max hε hε_lt hα0 hα14).trans
    (minimaxLengthNonparamRand_le ε₁ ε₂)

/-- Boundary case `ε₁ + ε₂ = 1` of `prop_finite_variance_lb_pFv`: the minimax length equals `⊤`. -/
theorem prop_finite_variance_lb_pFv_eq_top {n : ℕ} {σ_max ε₁ ε₂ α : ℝ}
    (hσ_max : 0 < σ_max) (hε : (ε₁, ε₂) ∈ epsFull) (hsum1 : ε₁ + ε₂ = 1)
    (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    minimaxLengthNonparam n α (pFvAll σ_max)
      (ciClassNonparam n α (pFvAll σ_max) epsFull) ε₁ ε₂ = ⊤ :=
  top_le_iff.mp ((prop_finite_variance_lb_pFv_rand_eq_top hσ_max hε hsum1 hα0 hα14).symm.trans_le
    (minimaxLengthNonparamRand_le ε₁ ε₂))

/-- Asymptotic constant-sharp lower bound (Section 3.1.1, `arXiv:2609.28336v1`): for fixed
$\epsilon_+ < 1$,
$\liminf_{n \to \infty} L_{n,\epsilon_1,\epsilon_2}(
\widehat{\mathcal{CI}}(\mathcal{P}_{\mathrm{FV}}, \mathcal{E}))
\ge \sigma_{\max}\sqrt{\epsilon_+ / (1 - \epsilon_+)}$. -/
theorem prop_finite_variance_lb_liminf {σ_max ε₁ ε₂ α : ℝ} (hσ_max : 0 < σ_max)
    (hε : (ε₁, ε₂) ∈ epsFull) (hε_lt : ε₁ + ε₂ < 1) (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    ENNReal.ofReal (σ_max * Real.sqrt ((ε₁ + ε₂) / (1 - ε₁ - ε₂))) ≤
      Filter.liminf (fun n : ℕ ↦
        minimaxLengthNonparam n α (pFvAll σ_max)
          (ciClassNonparam n α (pFvAll σ_max) epsFull) ε₁ ε₂) Filter.atTop := by
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (ENNReal.ofReal_le_ofReal (le_max_right _ _)).trans
    (prop_finite_variance_lb_pFv hn hσ_max hε hε_lt hα0 hα14)

end SubGaussianAndFiniteVarianceLower

end Papers.arxiv_2609_28336
