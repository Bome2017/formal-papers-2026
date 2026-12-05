module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Bec, Thomas Le Corre, Aurélien
   Garivier, "On Minimum Divergence for Distribution Reconstruction", arXiv:2610.21872,
   https://arxiv.org/abs/2610.21872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Divergence.Bregman.Scalar
public import Papers.arxiv_2610_21872.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Exponential Families, KL Pythagorean Projection, and Bregman Comparison

Finite-space characterizations, Kullback–Leibler Pythagorean projection identity, uniqueness of
moment-matching reconstructions, entropy-adaptedness of Kullback–Leibler and affine-equivalent
generators, translation invariance, and comparison with Bregman projections from Section 2 and
Appendix A of Justin Bec, Thomas Le Corre, and Aurélien Garivier, *On Minimum Divergence for
Distribution Reconstruction* (`arXiv:2610.21872`).

## Main declarations

* Finite-space characterizations and bridges:
  `isMomentEquivalent_fintype_iff`, `momentEq_iff_forall_mem_finiteMomentSpan`,
  `isInFExpFamily_fullSupport`, `isInFExpFamily_klGen_iff`.
* Kullback–Leibler Pythagorean identity and projection bound:
  `klDiv_pythagorean`, `klDiv_le_of_isInExpFamily`.
* Uniqueness, KL sufficiency, equivalence, and translation invariance:
  `eq_of_isInFExpFamily_of_momentEq`, `isEntropyAdapted_klGen`,
  `isEntropyAdapted_const_mul_add_sub_one`, `isEntropyAdapted_of_isKLEquivalent`,
  `isEntropyAdapted_translateMomentFamily`.
* Appendix A Bregman comparison:
  `finiteBregmanDiv`, `finiteBregmanDiv_three_point`, `finiteBregmanDiv_pythagorean`,
  `finiteBregmanDiv_le_of_dualAffine`, `klDiv_sq_le_of_isInExpFamily`,
  `toReal_klDiv_sq_le_of_isInExpFamily`, `toReal_klDiv_bool_bernoulli`,
  `not_hessian_independent_klDiv_sq`.

## Source correspondence

* `preprint.tex`: Section 2.2 (`\label{lem:pyth}`, lines 237–291), Section 2.3 (`\label{rem:equiv}`,
  lines 326–367), Section 4 (`\label{rem:finite}`, lines 698–722),
  and Appendix A (`\label{s:AppA}`, lines 1349–1492).

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory PaperLib.InformationTheory Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_2610_21872

/-! ### 1. Finite-space characterizations and bridges -/

section FiniteBridges

/-- On a finite subset $X \subset \mathbb{R}$, moment equivalence `IsMomentEquivalent T μ ν`
reduces to equality of finite moment sums for $0 \le j \le k$. -/
theorem isMomentEquivalent_fintype_iff {k : ℕ} {T : Fin (k + 1) → ℝ → ℝ} {X : Finset ℝ}
    {μ ν : Measure ↥X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsMomentEquivalent T μ ν ↔
      ∀ j : Fin (k + 1),
        ∑ x : ↥X, μ.real {x} * T j x.1 = ∑ x : ↥X, ν.real {x} * T j x.1 := by
  rw [isMomentEquivalent_iff]
  refine forall_congr' fun j ↦ ?_
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨Integrable.of_finite, Integrable.of_finite, h⟩⟩

/-- Equality of $\mathcal{T}$-moments on a finite set $X \subset \mathbb{R}$ is equivalent to
agreement of expectations across the entire restricted span $S_X = \mathrm{span}(T^0|_X, \dots,
T^k|_X)$. -/
theorem momentEq_iff_forall_mem_finiteMomentSpan {k : ℕ} {T : Fin (k + 1) → ℝ → ℝ}
    {X : Finset ℝ} {μ ν : Measure ↥X} :
    (∀ g ∈ finiteMomentSpan T X, ∑ x : ↥X, μ.real {x} * g x = ∑ x : ↥X, ν.real {x} * g x) ↔
      ∀ j : Fin (k + 1),
        ∑ x : ↥X, μ.real {x} * T j x.1 = ∑ x : ↥X, ν.real {x} * T j x.1 := by
  refine ⟨fun h j ↦ h _ (restrict_mem_finiteMomentSpan (moment_mem_momentSpan T j) X),
    fun h g hg ↦ ?_⟩
  obtain ⟨θ, rfl⟩ := mem_finiteMomentSpan_iff.mp hg
  have hsum (ρ : Measure ↥X) :
      (∑ x : ↥X, ρ.real {x} * ∑ j : Fin (k + 1), θ j * T j x.1) =
        ∑ j : Fin (k + 1), θ j * ∑ x : ↥X, ρ.real {x} * T j x.1 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsum μ, hsum ν]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h j]

/-- Every member $\nu \in \mathcal{E}_f$ with respect to a full-support finite probability measure
$\lambda$ has full support on $X$, because $(f')^{-1}(y) > 0$ for all $y \in f'((0, \infty))$. -/
theorem isInFExpFamily_fullSupport {k : ℕ} {f : ℝ → ℝ} {T : Fin (k + 1) → ℝ → ℝ}
    {X : Finset ℝ} {lam ν : Measure ↥X} [IsProbabilityMeasure lam]
    (hlam : IsFullSupportFintype lam) (hν : IsInFExpFamily f T X lam ν) :
    IsFullSupportFintype ν := by
  obtain ⟨_, θ, hmem, hdens⟩ := isInFExpFamily_iff.mp hν
  rw [isFullSupportFintype_iff]
  intro x
  have hlam_pos : 0 < lam.real {x} :=
    ENNReal.toReal_pos (isFullSupportFintype_iff.mp hlam x) (measure_ne_top lam {x})
  have hdens_pos : 0 < fExpFamilyDensity f T θ x.1 := by
    rw [fExpFamilyDensity_def]
    exact invFDeriv_pos (hmem x)
  have hν_pos : 0 < ν.real {x} := by
    rw [hdens x]
    exact mul_pos hlam_pos hdens_pos
  intro h0
  simp [Measure.real, h0] at hν_pos

/-- For the Kullback–Leibler generator `klGen`, membership in the generalized family
$\mathcal{E}_{\mathrm{klGen}}$ on a finite space $X \subset \mathbb{R}$ coincides with
membership in the classical exponential family $\mathcal{E}_{\mathrm{KL}}$. -/
theorem isInFExpFamily_klGen_iff {k : ℕ} {T : Fin (k + 1) → ℝ → ℝ} {X : Finset ℝ}
    {lam ν : Measure ↥X} [IsProbabilityMeasure lam] :
    IsInFExpFamily klGen T X lam ν ↔ IsInExpFamily T lam ν := by
  rw [isInFExpFamily_iff, isInExpFamily_iff]
  refine and_congr_right fun hprob ↦ exists_congr fun θ ↦ ?_
  have hrange : ∀ x : ↥X, ∑ j : Fin (k + 1), θ j * T j x.1 ∈ fDerivRange klGen := fun _ ↦ by
    rw [fDerivRange_klGen]
    exact Set.mem_univ _
  simp only [hrange, fExpFamilyDensity_def, invFDeriv_klGen, ← expFamilyDensity_def]
  constructor
  · rintro ⟨_, hdens⟩
    refine Measure.ext_of_singleton fun x ↦ ?_
    rw [withDensity_apply _ (measurableSet_singleton x), MeasureTheory.lintegral_singleton]
    have hnn : 0 ≤ expFamilyDensity T θ x.1 := (expFamilyDensity_pos T θ x.1).le
    rw [← ofReal_measureReal (μ := ν) (s := {x}), hdens x, ENNReal.ofReal_mul (by positivity),
      ofReal_measureReal, mul_comm]
  · intro heq
    refine ⟨fun _ ↦ trivial, fun x ↦ ?_⟩
    have hx := congrArg (fun μ : Measure ↥X ↦ μ {x}) heq
    rw [withDensity_apply _ (measurableSet_singleton x), MeasureTheory.lintegral_singleton] at hx
    have hnn : 0 ≤ expFamilyDensity T θ x.1 := (expFamilyDensity_pos T θ x.1).le
    rw [← ofReal_measureReal (μ := lam) (s := {x}), ← ENNReal.ofReal_mul hnn, mul_comm] at hx
    rw [measureReal_def, hx]
    exact ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg hnn)

end FiniteBridges

/-! ### 2. Kullback–Leibler Pythagorean identity and projection bound -/

section KLPythagorean

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma measurable_expFamilyDensity_subtype {k : ℕ} {X : Set ℝ} {T : Fin (k + 1) → ℝ → ℝ}
    (hT : ∀ j : Fin (k + 1), Measurable (fun x : ↥X ↦ T j x.1)) (θ : Fin (k + 1) → ℝ) :
    Measurable (fun x : ↥X ↦ expFamilyDensity T θ x.1) := by
  have hsum : Measurable (fun x : ↥X ↦ ∑ j : Fin (k + 1), θ j * T j x.1) :=
    Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hT j)
  have heq : (fun x : ↥X ↦ expFamilyDensity T θ x.1) =
      fun x : ↥X ↦ Real.exp (∑ j : Fin (k + 1), θ j * T j x.1) :=
    funext fun x ↦ expFamilyDensity_def T θ x.1
  rw [heq]
  exact Real.measurable_exp.comp hsum

private lemma ac_of_withDensity_expFamilyDensity {k : ℕ} {X : Set ℝ} {T : Fin (k + 1) → ℝ → ℝ}
    (hT : ∀ j : Fin (k + 1), Measurable (fun x : ↥X ↦ T j x.1)) (lam : Measure ↥X)
    (θ : Fin (k + 1) → ℝ) :
    lam ≪ lam.withDensity (fun x : ↥X ↦ ENNReal.ofReal (expFamilyDensity T θ x.1)) := by
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 ↦ ?_
  rw [withDensity_apply _ hS] at h0
  have hmeas : Measurable (fun x : ↥X ↦ ENNReal.ofReal (expFamilyDensity T θ x.1)) :=
    (measurable_expFamilyDensity_subtype hT θ).ennreal_ofReal
  have hae := (lintegral_eq_zero_iff hmeas).mp h0
  by_contra hlamS
  have hne : NeZero (lam.restrict S) :=
    ⟨fun h ↦ hlamS (by simpa [Measure.restrict_apply_univ] using h)⟩
  obtain ⟨x, hx⟩ := hae.exists
  exact (ENNReal.ofReal_pos.mpr (expFamilyDensity_pos T θ x.1)).ne' hx

/-- **Lemma 1**: Pythagorean identity for
Kullback–Leibler projection onto the exponential family $\mathcal{E}_{\mathrm{KL}}$. -/
theorem klDiv_pythagorean {k : ℕ} {X : Set ℝ} {T : Fin (k + 1) → ℝ → ℝ}
    (hT : ∀ j : Fin (k + 1), Measurable (fun x : ↥X ↦ T j x.1))
    {lam ν₀ ν_bar ν_θ : Measure ↥X}
    [IsProbabilityMeasure lam] [IsProbabilityMeasure ν₀]
    (hbar : IsInExpFamily T lam ν_bar) (hθ : IsInExpFamily T lam ν_θ)
    (hmom : IsMomentEquivalent T ν_bar ν₀) :
    klDiv ν₀ ν_θ = klDiv ν₀ ν_bar + klDiv ν_bar ν_θ := by
  rw [isMomentEquivalent_iff] at hmom
  obtain ⟨hprob_bar, θ_bar, hbar_eq⟩ := isInExpFamily_iff.mp hbar
  obtain ⟨hprob_θ, θ, hθ_eq⟩ := isInExpFamily_iff.mp hθ
  let _ : IsProbabilityMeasure ν_bar := hprob_bar
  let _ : IsProbabilityMeasure ν_θ := hprob_θ
  have hbar_ac_lam : ν_bar ≪ lam := hbar_eq ▸ withDensity_absolutelyContinuous lam _
  have hθ_ac_lam : ν_θ ≪ lam := hθ_eq ▸ withDensity_absolutelyContinuous lam _
  have hlam_ac_bar : lam ≪ ν_bar := hbar_eq ▸ ac_of_withDensity_expFamilyDensity hT lam θ_bar
  have hlam_ac_θ : lam ≪ ν_θ := hθ_eq ▸ ac_of_withDensity_expFamilyDensity hT lam θ
  have hbar_ac_θ : ν_bar ≪ ν_θ := hbar_ac_lam.trans hlam_ac_θ
  have hθ_ac_bar : ν_θ ≪ ν_bar := hθ_ac_lam.trans hlam_ac_bar
  by_cases hν₀_bar : ν₀ ≪ ν_bar
  · have hmeas_bar : AEMeasurable (fun x : ↥X ↦ ∑ j : Fin (k + 1), θ_bar j * T j x.1) lam :=
      (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hT j)).aemeasurable
    have hmeas_θ : AEMeasurable (fun x : ↥X ↦ ∑ j : Fin (k + 1), θ j * T j x.1) lam :=
      (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hT j)).aemeasurable
    have hbar_eq' : ν_bar =
        lam.withDensity
          (fun x : ↥X ↦ ENNReal.ofReal (Real.exp (∑ j : Fin (k + 1), θ_bar j * T j x.1))) := by
      simpa only [expFamilyDensity_def] using hbar_eq
    have hθ_eq' : ν_θ =
        lam.withDensity
          (fun x : ↥X ↦ ENNReal.ofReal (Real.exp (∑ j : Fin (k + 1), θ j * T j x.1))) := by
      simpa only [expFamilyDensity_def] using hθ_eq
    have hllr_bar : llr ν_bar lam =ᵐ[lam] fun x : ↥X ↦ ∑ j : Fin (k + 1), θ_bar j * T j x.1 := by
      rw [hbar_eq']
      exact TauCeti.llr_withDensity_exp hmeas_bar
    have hllr_θ : llr ν_θ lam =ᵐ[lam] fun x : ↥X ↦ ∑ j : Fin (k + 1), θ j * T j x.1 := by
      rw [hθ_eq']
      exact TauCeti.llr_withDensity_exp hmeas_θ
    have hchain := TauCeti.llr_add_llr hbar_ac_θ hbar_ac_lam
    have hllr_diff_bar :
        llr ν_bar ν_θ =ᵐ[ν_bar] fun x : ↥X ↦ ∑ j : Fin (k + 1), (θ_bar j - θ j) * T j x.1 := by
      filter_upwards [hchain, hbar_ac_lam.ae_le hllr_bar, hbar_ac_lam.ae_le hllr_θ] with x hx h1 h2
      dsimp only [Pi.add_apply] at hx h1 h2
      rw [h1, h2] at hx
      have hdiff : llr ν_bar ν_θ x =
          (∑ j : Fin (k + 1), θ_bar j * T j x.1) - ∑ j : Fin (k + 1), θ j * T j x.1 :=
        eq_sub_of_add_eq hx
      rw [hdiff, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hllr_diff_ν₀ :
        llr ν_bar ν_θ =ᵐ[ν₀] fun x : ↥X ↦ ∑ j : Fin (k + 1), (θ_bar j - θ j) * T j x.1 :=
      hν₀_bar.ae_le hllr_diff_bar
    have hint_diff_bar :
        Integrable (fun x : ↥X ↦ ∑ j : Fin (k + 1), (θ_bar j - θ j) * T j x.1) ν_bar :=
      integrable_finset_sum_fun _ fun j _ ↦ (hmom j).1.const_mul _
    have hint_diff_ν₀ :
        Integrable (fun x : ↥X ↦ ∑ j : Fin (k + 1), (θ_bar j - θ j) * T j x.1) ν₀ :=
      integrable_finset_sum_fun _ fun j _ ↦ (hmom j).2.1.const_mul _
    have hint_llr_bar : Integrable (llr ν_bar ν_θ) ν_bar :=
      hint_diff_bar.congr hllr_diff_bar.symm
    have hint_llr_ν₀ : Integrable (llr ν_bar ν_θ) ν₀ :=
      hint_diff_ν₀.congr hllr_diff_ν₀.symm
    have heq_int : ∫ x : ↥X, llr ν_bar ν_θ x ∂ν₀ = ∫ x : ↥X, llr ν_bar ν_θ x ∂ν_bar := by
      rw [integral_congr_ae hllr_diff_ν₀, integral_congr_ae hllr_diff_bar,
        integral_finset_sum_fun _ fun j _ ↦ (hmom j).2.1.const_mul _,
        integral_finset_sum_fun _ fun j _ ↦ (hmom j).1.const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, integral_const_mul, (hmom j).2.2]
    exact TauCeti.klDiv_eq_klDiv_add_klDiv hν₀_bar hbar_ac_θ hint_llr_ν₀ hint_llr_bar heq_int
  · have hν₀_θ : ¬ ν₀ ≪ ν_θ := fun h ↦ hν₀_bar (h.trans hθ_ac_bar)
    rw [klDiv_of_not_ac hν₀_θ, klDiv_of_not_ac hν₀_bar, top_add]

/-- **Projection inequality**: the moment-matching point
$\nu_{\bar\theta} \in \mathcal{E}_{\mathrm{KL}} \cap M^{\mathcal{T}}_{\nu_0}$ minimizes
$\mathrm{KL}(\nu_0, \cdot)$ over $\mathcal{E}_{\mathrm{KL}}$. -/
theorem klDiv_le_of_isInExpFamily {k : ℕ} {X : Set ℝ} {T : Fin (k + 1) → ℝ → ℝ}
    (hT : ∀ j : Fin (k + 1), Measurable (fun x : ↥X ↦ T j x.1))
    {lam ν₀ ν_bar ν_θ : Measure ↥X}
    [IsProbabilityMeasure lam] [IsProbabilityMeasure ν₀]
    (hbar : IsInExpFamily T lam ν_bar) (hθ : IsInExpFamily T lam ν_θ)
    (hmom : IsMomentEquivalent T ν_bar ν₀) :
    klDiv ν₀ ν_bar ≤ klDiv ν₀ ν_θ := by
  rw [klDiv_pythagorean hT hbar hθ hmom]
  exact le_self_add

end KLPythagorean

/-! ### 3. Uniqueness, KL sufficiency, equivalence, and translation invariance -/

section UniquenessAndInvariance

/-- **Uniqueness of the moment-matching point in $\mathcal{E}_f$**: for a $C^2$ generator $f$
and full-support finite reference measure $\lambda$, at most one member of $\mathcal{E}_f$ can
match a given $\mathcal{T}$-moment vector. -/
theorem eq_of_isInFExpFamily_of_momentEq {k : ℕ} {f : ℝ → ℝ} (hf : IsC2FDivergenceGenerator f)
    {T : Fin (k + 1) → ℝ → ℝ} {X : Finset ℝ} {lam ν₁ ν₂ : Measure ↥X}
    [IsProbabilityMeasure lam] (hlam : IsFullSupportFintype lam)
    (h₁ : IsInFExpFamily f T X lam ν₁) (h₂ : IsInFExpFamily f T X lam ν₂)
    (hmom : ∀ j : Fin (k + 1),
      ∑ x : ↥X, ν₁.real {x} * T j x.1 = ∑ x : ↥X, ν₂.real {x} * T j x.1) :
    ν₁ = ν₂ := by
  obtain ⟨_, θ₁, hmem₁, hdens₁⟩ := isInFExpFamily_iff.mp h₁
  obtain ⟨_, θ₂, hmem₂, hdens₂⟩ := isInFExpFamily_iff.mp h₂
  let u₁ : ↥X → ℝ := fun x ↦ ∑ j : Fin (k + 1), θ₁ j * T j x.1
  let u₂ : ↥X → ℝ := fun x ↦ ∑ j : Fin (k + 1), θ₂ j * T j x.1
  let d₁ : ↥X → ℝ := fun x ↦ fExpFamilyDensity f T θ₁ x.1
  let d₂ : ↥X → ℝ := fun x ↦ fExpFamilyDensity f T θ₂ x.1
  have hd₁_pos (x : ↥X) : 0 < d₁ x := by
    rw [show d₁ x = invFDeriv f (u₁ x) from fExpFamilyDensity_def f T θ₁ x.1]
    exact invFDeriv_pos (hmem₁ x)
  have hd₂_pos (x : ↥X) : 0 < d₂ x := by
    rw [show d₂ x = invFDeriv f (u₂ x) from fExpFamilyDensity_def f T θ₂ x.1]
    exact invFDeriv_pos (hmem₂ x)
  have hderiv₁ (x : ↥X) : deriv f (d₁ x) = u₁ x := by
    rw [show d₁ x = invFDeriv f (u₁ x) from fExpFamilyDensity_def f T θ₁ x.1]
    exact deriv_invFDeriv (hmem₁ x)
  have hderiv₂ (x : ↥X) : deriv f (d₂ x) = u₂ x := by
    rw [show d₂ x = invFDeriv f (u₂ x) from fExpFamilyDensity_def f T θ₂ x.1]
    exact deriv_invFDeriv (hmem₂ x)
  have hsum_zero : ∑ x : ↥X, (ν₁.real {x} - ν₂.real {x}) * (u₁ x - u₂ x) = 0 := by
    have hexp (x : ↥X) : (ν₁.real {x} - ν₂.real {x}) * (u₁ x - u₂ x) =
        ∑ j : Fin (k + 1), (θ₁ j - θ₂ j) * (ν₁.real {x} * T j x.1 - ν₂.real {x} * T j x.1) := by
      dsimp [u₁, u₂]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hmom j, sub_self, mul_zero]
  have hterm_eq (x : ↥X) : (ν₁.real {x} - ν₂.real {x}) * (u₁ x - u₂ x) =
      lam.real {x} * ((d₁ x - d₂ x) * (deriv f (d₁ x) - deriv f (d₂ x))) := by
    rw [hdens₁ x, hdens₂ x, hderiv₁ x, hderiv₂ x]
    dsimp [d₁, d₂]
    ring
  have hterm_nonneg (x : ↥X) :
      0 ≤ lam.real {x} * ((d₁ x - d₂ x) * (deriv f (d₁ x) - deriv f (d₂ x))) := by
    have hlam_pos : 0 < lam.real {x} :=
      ENNReal.toReal_pos (isFullSupportFintype_iff.mp hlam x) (measure_ne_top lam {x})
    refine mul_nonneg hlam_pos.le ?_
    rcases lt_trichotomy (d₁ x) (d₂ x) with hlt | heq | hgt
    · have hdlt := hf.strictMonoOn_deriv (hd₁_pos x) (hd₂_pos x) hlt
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le) (sub_nonpos.mpr hdlt.le)
    · simp [heq]
    · have hdgt := hf.strictMonoOn_deriv (hd₂_pos x) (hd₁_pos x) hgt
      exact mul_nonneg (sub_nonneg.mpr hgt.le) (sub_nonneg.mpr hdgt.le)
  simp_rw [hterm_eq] at hsum_zero
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hterm_nonneg x).mp hsum_zero
  refine Measure.ext_of_singleton fun x ↦ ?_
  have hlam_pos : 0 < lam.real {x} :=
    ENNReal.toReal_pos (isFullSupportFintype_iff.mp hlam x) (measure_ne_top lam {x})
  have hprod0 := (mul_eq_zero.mp (hall x (Finset.mem_univ x))).resolve_left hlam_pos.ne'
  have hd_eq : d₁ x = d₂ x := by
    rcases mul_eq_zero.mp hprod0 with hsub | hdsub
    · exact sub_eq_zero.mp hsub
    · exact hf.strictMonoOn_deriv.injOn (hd₁_pos x) (hd₂_pos x) (sub_eq_zero.mp hdsub)
  rw [← ofReal_measureReal (μ := ν₁) (s := {x}), ← ofReal_measureReal (μ := ν₂) (s := {x}),
    hdens₁ x, hdens₂ x]
  dsimp [d₁, d₂] at hd_eq
  rw [hd_eq]

/-- **Kullback–Leibler is $\mathcal{T}$-entropy-adapted** for every family $\mathcal{T}$. -/
theorem isEntropyAdapted_klGen {k : ℕ} (T : Fin (k + 1) → ℝ → ℝ) :
    IsEntropyAdapted klGen T := by
  rw [isEntropyAdapted_def]
  intro X lam ν ν_bar _ _ _ _ _ hbar hmom_bar μ ν_θ _ _ _ hmom_μ hθ
  rw [fDiv_klGen_eq_klDiv μ ν_bar, fDiv_klGen_eq_klDiv μ ν_θ]
  have hbar_exp : IsInExpFamily T lam ν_bar := isInFExpFamily_klGen_iff.mp hbar
  have hθ_exp : IsInExpFamily T lam ν_θ := isInFExpFamily_klGen_iff.mp hθ
  have hmom_eq : IsMomentEquivalent T ν_bar μ :=
    isMomentEquivalent_fintype_iff.mpr fun j ↦ (hmom_bar j).trans (hmom_μ j).symm
  exact klDiv_le_of_isInExpFamily (fun _ ↦ Measurable.of_discrete) hbar_exp hθ_exp hmom_eq

private lemma deriv_const_mul_add_sub_one_of_pos {f : ℝ → ℝ} (hf : IsC2FDivergenceGenerator f)
    {A : ℝ} (B : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (fun t ↦ A * f t + B * (t - 1)) x = A * deriv f x + B := by
  have hd1 : HasDerivAt (fun t ↦ A * f t) (A * deriv f x) x :=
    (hf.differentiableAt_of_pos hx).hasDerivAt.const_mul A
  have hd2 : HasDerivAt (fun t ↦ B * (t - 1)) B x := by
    simpa using ((hasDerivAt_id x).sub_const (1 : ℝ)).const_mul B
  exact ((hd1.add hd2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).deriv

private lemma mem_fDerivRange_const_mul_add_sub_one_iff {f : ℝ → ℝ}
    (hf : IsC2FDivergenceGenerator f) {A : ℝ} (hA : 0 < A) (B y : ℝ) :
    y ∈ fDerivRange (fun t ↦ A * f t + B * (t - 1)) ↔ (y - B) / A ∈ fDerivRange f := by
  simp only [mem_fDerivRange_iff]
  refine exists_congr fun x ↦ and_congr_right fun hx ↦ ?_
  rw [deriv_const_mul_add_sub_one_of_pos hf B hx]
  constructor
  · intro h
    rw [← h]
    field_simp [hA.ne']
    ring
  · intro h
    have hmul := congrArg (fun z ↦ A * z + B) h
    rw [mul_div_cancel₀ _ hA.ne'] at hmul
    linarith

private lemma invFDeriv_const_mul_add_sub_one {f : ℝ → ℝ} (hf : IsC2FDivergenceGenerator f)
    {A : ℝ} (hA : 0 < A) (B y : ℝ)
    (hy : y ∈ fDerivRange (fun t ↦ A * f t + B * (t - 1))) :
    invFDeriv (fun t ↦ A * f t + B * (t - 1)) y = invFDeriv f ((y - B) / A) := by
  have hy' : (y - B) / A ∈ fDerivRange f :=
    (mem_fDerivRange_const_mul_add_sub_one_iff hf hA B y).mp hy
  have hx_pos : 0 < invFDeriv f ((y - B) / A) := invFDeriv_pos hy'
  have hderiv : deriv (fun t ↦ A * f t + B * (t - 1)) (invFDeriv f ((y - B) / A)) = y := by
    rw [deriv_const_mul_add_sub_one_of_pos hf B hx_pos, deriv_invFDeriv hy',
      mul_div_cancel₀ _ hA.ne']
    ring
  have hinv := invFDeriv_deriv (hf.const_mul_add_sub_one hA B) hx_pos
  rwa [hderiv] at hinv

private lemma isInFExpFamily_const_mul_add_sub_one_iff {k : ℕ} {f : ℝ → ℝ}
    (hf : IsC2FDivergenceGenerator f) {A : ℝ} (hA : 0 < A) (B : ℝ)
    {T : Fin (k + 1) → ℝ → ℝ} (hT0 : ∀ x, T 0 x = 1) {X : Finset ℝ} {lam ν : Measure ↥X} :
    IsInFExpFamily (fun t ↦ A * f t + B * (t - 1)) T X lam ν ↔ IsInFExpFamily f T X lam ν := by
  let g : ℝ → ℝ := fun t ↦ A * f t + B * (t - 1)
  rw [isInFExpFamily_iff, isInFExpFamily_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨θ, hmem, hdens⟩
    let η : Fin (k + 1) → ℝ := Fin.cons ((θ 0 - B) / A) (fun j : Fin k ↦ θ j.succ / A)
    have hη_sum (x : ℝ) : (∑ i : Fin (k + 1), η i * T i x) =
        ((∑ i : Fin (k + 1), θ i * T i x) - B) / A := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [η, Fin.cons_zero, Fin.cons_succ, hT0 x, mul_one]
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      field_simp [hA.ne']
      ring
    refine ⟨η, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [hη_sum x.1]
      exact (mem_fDerivRange_const_mul_add_sub_one_iff hf hA B _).mp (hmem x)
    · rw [hdens x, fExpFamilyDensity_def, fExpFamilyDensity_def, hη_sum x.1,
        invFDeriv_const_mul_add_sub_one hf hA B _ (hmem x)]
  · rintro ⟨η, hmem, hdens⟩
    let θ : Fin (k + 1) → ℝ := Fin.cons (A * η 0 + B) (fun j : Fin k ↦ A * η j.succ)
    have hθ_sum (x : ℝ) :
        ((∑ i : Fin (k + 1), θ i * T i x) - B) / A = ∑ i : Fin (k + 1), η i * T i x := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [θ, Fin.cons_zero, Fin.cons_succ, hT0 x, mul_one]
      have hmul : ∑ j : Fin k, A * η j.succ * T j.succ x =
          A * ∑ j : Fin k, η j.succ * T j.succ x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hmul]
      field_simp [hA.ne']
      ring
    have hmem_θ (x : ↥X) : ∑ i : Fin (k + 1), θ i * T i x.1 ∈ fDerivRange g := by
      rw [mem_fDerivRange_const_mul_add_sub_one_iff hf hA B, hθ_sum x.1]
      exact hmem x
    refine ⟨θ, hmem_θ, fun x ↦ ?_⟩
    rw [hdens x, fExpFamilyDensity_def, fExpFamilyDensity_def,
      invFDeriv_const_mul_add_sub_one hf hA B _ (hmem_θ x), hθ_sum x.1]

/-- **Generator equivalence invariance**: when $T^0 \equiv 1$, positive
scaling and affine perturbation $g(x) = A f(x) + B (x - 1)$ ($A > 0$) preserves
$\mathcal{T}$-entropy-adaptedness. -/
theorem isEntropyAdapted_const_mul_add_sub_one {k : ℕ} {f : ℝ → ℝ}
    (hf : IsC2FDivergenceGenerator f) {A : ℝ} (hA : 0 < A) (B : ℝ)
    {T : Fin (k + 1) → ℝ → ℝ} (hT0 : ∀ x, T 0 x = 1) :
    IsEntropyAdapted (fun x ↦ A * f x + B * (x - 1)) T ↔ IsEntropyAdapted f T := by
  have hA_ne : ENNReal.ofReal A ≠ 0 := (ENNReal.ofReal_pos.mpr hA).ne'
  rw [isEntropyAdapted_def, isEntropyAdapted_def]
  refine forall_congr' fun X ↦ forall_congr' fun lam ↦ forall_congr' fun ν ↦
    forall_congr' fun ν_bar ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [isInFExpFamily_const_mul_add_sub_one_iff hf hA B hT0]
  refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    forall_congr' fun μ ↦ forall_congr' fun ν_θ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [isInFExpFamily_const_mul_add_sub_one_iff hf hA B hT0]
  refine imp_congr_right fun _ ↦ ?_
  rw [fDiv_const_mul_add_sub_one hf.convexOn hf.apply_one hA B μ ν_bar,
    fDiv_const_mul_add_sub_one hf.convexOn hf.apply_one hA B μ ν_θ]
  refine ⟨fun h ↦ ?_, fun h ↦ mul_le_mul_right h _⟩
  have hinv := mul_le_mul_right h (ENNReal.ofReal A)⁻¹
  rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hA_ne ENNReal.ofReal_ne_top,
    one_mul, one_mul] at hinv

private lemma isEntropyAdapted_congr_Ioi {k : ℕ} {f g : ℝ → ℝ} (hfg : ∀ x > 0, f x = g x)
    (T : Fin (k + 1) → ℝ → ℝ) :
    IsEntropyAdapted f T ↔ IsEntropyAdapted g T := by
  have hderiv : ∀ x > 0, deriv f x = deriv g x := fun x hx ↦ by
    have hev : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) hfg
    exact hev.deriv_eq
  have hrange : fDerivRange f = fDerivRange g := by
    ext y
    simp only [mem_fDerivRange_iff]
    exact exists_congr fun x ↦ and_congr_right fun hx ↦ by rw [hderiv x hx]
  have hinv (y : ℝ) : invFDeriv f y = invFDeriv g y := by
    classical
    rw [invFDeriv_def, invFDeriv_def]
    simp only [Function.invFunOn]
    have hex : (∃ a ∈ Set.Ioi (0 : ℝ), deriv f a = y) ↔
        (∃ a ∈ Set.Ioi (0 : ℝ), deriv g a = y) :=
      exists_congr fun a ↦ and_congr_right fun ha ↦ by rw [hderiv a ha]
    by_cases h1 : ∃ a ∈ Set.Ioi (0 : ℝ), deriv f a = y
    · have h2 : ∃ a ∈ Set.Ioi (0 : ℝ), deriv g a = y := hex.mp h1
      simp only [h1, h2, ↓reduceDIte]
      congr 1
      exact funext fun a ↦ propext (and_congr_right fun ha ↦ by rw [hderiv a ha])
    · have h2 : ¬ ∃ a ∈ Set.Ioi (0 : ℝ), deriv g a = y := mt hex.mpr h1
      simp only [h1, h2, ↓reduceDIte]
  have hexp (X : Finset ℝ) (lam ν : Measure ↥X) :
      IsInFExpFamily f T X lam ν ↔ IsInFExpFamily g T X lam ν := by
    rw [isInFExpFamily_iff, isInFExpFamily_iff]
    simp only [hrange, fExpFamilyDensity_def, hinv]
  rw [isEntropyAdapted_def, isEntropyAdapted_def]
  refine forall_congr' fun X ↦ forall_congr' fun lam ↦ forall_congr' fun ν ↦
    forall_congr' fun ν_bar ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [hexp X lam ν_bar]
  refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    forall_congr' fun μ ↦ forall_congr' fun ν_θ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [hexp X lam ν_θ]
  refine imp_congr_right fun _ ↦ ?_
  rw [fDiv_congr_Ioi hfg μ ν_bar, fDiv_congr_Ioi hfg μ ν_θ]

/-- **Sufficiency in Theorem 1**: every $C^2$ generator $f$ that is equivalent to
Kullback–Leibler (`IsKLEquivalent f`) is $\mathcal{T}$-entropy-adapted whenever $T^0 \equiv 1$. -/
theorem isEntropyAdapted_of_isKLEquivalent {k : ℕ} {f : ℝ → ℝ} (hf : IsC2FDivergenceGenerator f)
    {T : Fin (k + 1) → ℝ → ℝ} (hT0 : ∀ x, T 0 x = 1) (hkl : IsKLEquivalent f) :
    IsEntropyAdapted f T := by
  obtain ⟨A, hA, B, hAB⟩ := (isKLEquivalent_iff_exists_affine hf.isFDivergenceGenerator).mp hkl
  have hadapt : IsEntropyAdapted (fun x ↦ A * klGen x + B * (x - 1)) T :=
    (isEntropyAdapted_const_mul_add_sub_one isC2FDivergenceGenerator_klGen hA B hT0).mpr
      (isEntropyAdapted_klGen T)
  exact (isEntropyAdapted_congr_Ioi hAB T).mpr hadapt

private lemma sum_measureReal_univ {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] (ρ : Measure α) [IsProbabilityMeasure ρ] :
    ∑ x : α, ρ.real {x} = 1 := by
  have h : ∑ x ∈ (Finset.univ : Finset α), ρ {x} = ρ (Finset.univ : Finset α) :=
    sum_measure_singleton
  simp only [Finset.coe_univ, measure_univ] at h
  rw [show ∑ x : α, ρ.real {x} = (∑ x : α, ρ {x}).toReal by
    rw [ENNReal.toReal_sum fun x _ ↦ measure_ne_top ρ {x}]; rfl, h, ENNReal.toReal_one]

private lemma momentEq_translateMomentFamily_iff {k : ℕ} {T : Fin (k + 1) → ℝ → ℝ}
    (c : Fin k → ℝ) {X : Finset ℝ} {ρ₁ ρ₂ : Measure ↥X}
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] :
    (∀ j : Fin (k + 1),
      ∑ x : ↥X, ρ₁.real {x} * translateMomentFamily T c j x.1 =
        ∑ x : ↥X, ρ₂.real {x} * translateMomentFamily T c j x.1) ↔
      ∀ j : Fin (k + 1),
        ∑ x : ↥X, ρ₁.real {x} * T j x.1 = ∑ x : ↥X, ρ₂.real {x} * T j x.1 := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp only [translateMomentFamily_zero, translateMomentFamily_succ, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, sum_measureReal_univ ρ₁, sum_measureReal_univ ρ₂,
    one_mul, sub_left_inj]

private lemma isInFExpFamily_translateMomentFamily_iff {k : ℕ} {f : ℝ → ℝ}
    {T : Fin (k + 1) → ℝ → ℝ} (hT0 : ∀ x, T 0 x = 1) (c : Fin k → ℝ)
    {X : Finset ℝ} {lam ν : Measure ↥X} :
    IsInFExpFamily f (translateMomentFamily T c) X lam ν ↔ IsInFExpFamily f T X lam ν := by
  rw [isInFExpFamily_iff, isInFExpFamily_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨θ, hmem, hdens⟩
    let θ' : Fin (k + 1) → ℝ :=
      Fin.cons (θ 0 - ∑ j : Fin k, θ j.succ * c j) (fun j : Fin k ↦ θ j.succ)
    have hsum (x : ℝ) :
        ∑ i : Fin (k + 1), θ i * translateMomentFamily T c i x =
          ∑ i : Fin (k + 1), θ' i * T i x := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [θ', Fin.cons_zero, Fin.cons_succ, translateMomentFamily_zero,
        translateMomentFamily_succ, hT0 x, mul_one, mul_sub, Finset.sum_sub_distrib]
      ring
    refine ⟨θ', fun x ↦ by rw [← hsum x.1]; exact hmem x, fun x ↦ ?_⟩
    rw [hdens x, fExpFamilyDensity_def, fExpFamilyDensity_def, hsum x.1]
  · rintro ⟨θ, hmem, hdens⟩
    let θ' : Fin (k + 1) → ℝ :=
      Fin.cons (θ 0 + ∑ j : Fin k, θ j.succ * c j) (fun j : Fin k ↦ θ j.succ)
    have hsum (x : ℝ) :
        ∑ i : Fin (k + 1), θ' i * translateMomentFamily T c i x =
          ∑ i : Fin (k + 1), θ i * T i x := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [θ', Fin.cons_zero, Fin.cons_succ, translateMomentFamily_zero,
        translateMomentFamily_succ, hT0 x, mul_one, mul_sub, Finset.sum_sub_distrib]
      ring
    refine ⟨θ', fun x ↦ by rw [hsum x.1]; exact hmem x, fun x ↦ ?_⟩
    rw [hdens x, fExpFamilyDensity_def, fExpFamilyDensity_def, hsum x.1]

/-- **Translation invariance**: when $T^0 \equiv 1$, translating the
non-initial moment functions by $c \in \mathbb{R}^k$ preserves $\mathcal{T}$-entropy-adaptedness. -/
theorem isEntropyAdapted_translateMomentFamily {k : ℕ} {f : ℝ → ℝ}
    {T : Fin (k + 1) → ℝ → ℝ} (hT0 : ∀ x, T 0 x = 1) (c : Fin k → ℝ) :
    IsEntropyAdapted f (translateMomentFamily T c) ↔ IsEntropyAdapted f T := by
  rw [isEntropyAdapted_def, isEntropyAdapted_def]
  refine forall_congr' fun X ↦ forall_congr' fun lam ↦ forall_congr' fun ν ↦
    forall_congr' fun ν_bar ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [isInFExpFamily_translateMomentFamily_iff hT0 c, momentEq_translateMomentFamily_iff c]
  refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    forall_congr' fun μ ↦ forall_congr' fun ν_θ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [momentEq_translateMomentFamily_iff c, isInFExpFamily_translateMomentFamily_iff hT0 c]

end UniquenessAndInvariance

/-! ### 4. Appendix A: Bregman projection and non-Bregman property of $\mathrm{KL}^2$ -/

section BregmanComparison

/-- Weighted finite-space Bregman divergence $B_{F_f}(p, q) = \sum_{x \in X} \lambda(x)
B_f(p(x), q(x))$ induced by the integral functional $F_f(p) = \sum_{x \in X} \lambda(x) f(p(x))$. -/
@[expose] noncomputable def finiteBregmanDiv (f : ℝ → ℝ) (X : Finset ℝ) (lam p q : ↥X → ℝ) : ℝ :=
  ∑ x : ↥X, lam x * scalarBregmanDivReal f (p x) (q x)

theorem finiteBregmanDiv_def (f : ℝ → ℝ) (X : Finset ℝ) (lam p q : ↥X → ℝ) :
    finiteBregmanDiv f X lam p q = ∑ x : ↥X, lam x * scalarBregmanDivReal f (p x) (q x) := rfl

@[simp, grind =] theorem finiteBregmanDiv_apply (f : ℝ → ℝ) (X : Finset ℝ) (lam p q : ↥X → ℝ) :
    finiteBregmanDiv f X lam p q = ∑ x : ↥X, lam x * scalarBregmanDivReal f (p x) (q x) := rfl

/-- Three-point identity for `finiteBregmanDiv` on strictly positive densities. -/
theorem finiteBregmanDiv_three_point (f : ℝ → ℝ) (X : Finset ℝ) (lam p q r : ↥X → ℝ)
    (hq : ∀ x : ↥X, 0 < q x) (hr : ∀ x : ↥X, 0 < r x) :
    finiteBregmanDiv f X lam p r =
      finiteBregmanDiv f X lam p q + finiteBregmanDiv f X lam q r +
        ∑ x : ↥X, lam x * ((p x - q x) * (deriv f (q x) - deriv f (r x))) := by
  simp only [finiteBregmanDiv_def,
    fun x : ↥X ↦ scalarBregmanDivReal_three_point f (p x) (hq x) (hr x),
    mul_add, Finset.sum_add_distrib]

/-- **Bregman Pythagorean identity**: for every $C^2$ generator $f$, the
integral Bregman divergence $B_{F_f}$ satisfies the Pythagorean identity whenever $p_{\bar\theta}$
and $p_\theta$ are dual-affine in $\mathcal{T}$ and $p_{\bar\theta}$ matches the moments of $p$. -/
theorem finiteBregmanDiv_pythagorean {k : ℕ} (f : ℝ → ℝ) {T : Fin (k + 1) → ℝ → ℝ}
    (X : Finset ℝ) (lam p p_bar p_θ : ↥X → ℝ) (θ_bar θ : Fin (k + 1) → ℝ)
    (hp_bar : ∀ x : ↥X, 0 < p_bar x) (hp_θ : ∀ x : ↥X, 0 < p_θ x)
    (hdual_bar : ∀ x : ↥X, deriv f (p_bar x) = ∑ j : Fin (k + 1), θ_bar j * T j x.1)
    (hdual_θ : ∀ x : ↥X, deriv f (p_θ x) = ∑ j : Fin (k + 1), θ j * T j x.1)
    (hmom : ∀ j : Fin (k + 1),
      ∑ x : ↥X, lam x * p x * T j x.1 = ∑ x : ↥X, lam x * p_bar x * T j x.1) :
    finiteBregmanDiv f X lam p p_θ =
      finiteBregmanDiv f X lam p p_bar + finiteBregmanDiv f X lam p_bar p_θ := by
  rw [finiteBregmanDiv_three_point f X lam p p_bar p_θ hp_bar hp_θ]
  have horth :
      ∑ x : ↥X, lam x * ((p x - p_bar x) * (deriv f (p_bar x) - deriv f (p_θ x))) = 0 := by
    have hpt (x : ↥X) :
        lam x * ((p x - p_bar x) * (deriv f (p_bar x) - deriv f (p_θ x))) =
          ∑ j : Fin (k + 1),
            (θ_bar j - θ j) * (lam x * p x * T j x.1 - lam x * p_bar x * T j x.1) := by
      rw [hdual_bar x, hdual_θ x, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hmom j, sub_self, mul_zero]
  rw [horth, add_zero]

/-- **Bregman projection inequality**: for every $C^2$ generator $f$, the
integral Bregman divergence $B_{F_f}$ satisfies $B_{F_f}(p, p_{\bar\theta}) \le
B_{F_f}(p, p_\theta)$ along the dual-affine family. -/
theorem finiteBregmanDiv_le_of_dualAffine {k : ℕ} {f : ℝ → ℝ} (hf : IsC2FDivergenceGenerator f)
    {T : Fin (k + 1) → ℝ → ℝ} (X : Finset ℝ) (lam p p_bar p_θ : ↥X → ℝ)
    (θ_bar θ : Fin (k + 1) → ℝ)
    (hlam : ∀ x : ↥X, 0 ≤ lam x)
    (hp_bar : ∀ x : ↥X, 0 < p_bar x) (hp_θ : ∀ x : ↥X, 0 < p_θ x)
    (hdual_bar : ∀ x : ↥X, deriv f (p_bar x) = ∑ j : Fin (k + 1), θ_bar j * T j x.1)
    (hdual_θ : ∀ x : ↥X, deriv f (p_θ x) = ∑ j : Fin (k + 1), θ j * T j x.1)
    (hmom : ∀ j : Fin (k + 1),
      ∑ x : ↥X, lam x * p x * T j x.1 = ∑ x : ↥X, lam x * p_bar x * T j x.1) :
    finiteBregmanDiv f X lam p p_bar ≤ finiteBregmanDiv f X lam p p_θ := by
  rw [finiteBregmanDiv_pythagorean f X lam p p_bar p_θ θ_bar θ hp_bar hp_θ hdual_bar hdual_θ hmom]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hlam x) ?_)
  rw [scalarBregmanDivReal_of_pos f (p_bar x) (hp_θ x)]
  rcases lt_trichotomy (p_bar x) (p_θ x) with hlt | heq | hgt
  · have hsl := hf.convexOn.slope_le_deriv (hp_bar x) (hp_θ x) hlt
      (hf.differentiableAt_of_pos (hp_θ x))
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hsl
    linarith
  · simp [heq]
  · have hsl := hf.convexOn.deriv_le_slope (hp_θ x) (hp_bar x) hgt
      (hf.differentiableAt_of_pos (hp_θ x))
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at hsl
    linarith

/-- Squared Kullback–Leibler divergence $\mathrm{KL}^2$ inherits the exponential-family projection
inequality directly from `klDiv_le_of_isInExpFamily`. -/
theorem klDiv_sq_le_of_isInExpFamily {k : ℕ} {X : Set ℝ} {T : Fin (k + 1) → ℝ → ℝ}
    (hT : ∀ j : Fin (k + 1), Measurable (fun x : ↥X ↦ T j x.1))
    {lam ν₀ ν_bar ν_θ : Measure ↥X}
    [IsProbabilityMeasure lam] [IsProbabilityMeasure ν₀]
    (hbar : IsInExpFamily T lam ν_bar) (hθ : IsInExpFamily T lam ν_θ)
    (hmom : IsMomentEquivalent T ν_bar ν₀) :
    klDiv ν₀ ν_bar ^ 2 ≤ klDiv ν₀ ν_θ ^ 2 := by
  have h := klDiv_le_of_isInExpFamily hT hbar hθ hmom
  rw [sq, sq]
  exact mul_le_mul' h h

/-- Real-valued squared Kullback–Leibler projection inequality whenever $\mathrm{KL}(\nu_0,
\nu_\theta) < \infty$. -/
theorem toReal_klDiv_sq_le_of_isInExpFamily {k : ℕ} {X : Set ℝ} {T : Fin (k + 1) → ℝ → ℝ}
    (hT : ∀ j : Fin (k + 1), Measurable (fun x : ↥X ↦ T j x.1))
    {lam ν₀ ν_bar ν_θ : Measure ↥X}
    [IsProbabilityMeasure lam] [IsProbabilityMeasure ν₀]
    (hbar : IsInExpFamily T lam ν_bar) (hθ : IsInExpFamily T lam ν_θ)
    (hmom : IsMomentEquivalent T ν_bar ν₀)
    (hfin : klDiv ν₀ ν_θ ≠ ⊤) :
    (klDiv ν₀ ν_bar).toReal ^ 2 ≤ (klDiv ν₀ ν_θ).toReal ^ 2 := by
  have h := klDiv_le_of_isInExpFamily hT hbar hθ hmom
  have hreal : (klDiv ν₀ ν_bar).toReal ≤ (klDiv ν₀ ν_θ).toReal :=
    ENNReal.toReal_mono hfin h
  exact sq_le_sq.mpr (by
    rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]
    exact hreal)

/-- Evaluation of `(klDiv μ_u ν_q).toReal` on `Bool` for Bernoulli distributions $(u, 1 - u)$
and $(q, 1 - q)$ with $u, q \in (0, 1)$, written relative to the uniform distribution
$(1/2, 1/2)$. -/
theorem toReal_klDiv_bool_bernoulli {u q : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    let μ : Measure Bool :=
      ENNReal.ofReal u • Measure.dirac true + ENNReal.ofReal (1 - u) • Measure.dirac false
    let ν : Measure Bool :=
      ENNReal.ofReal q • Measure.dirac true + ENNReal.ofReal (1 - q) • Measure.dirac false
    (klDiv μ ν).toReal =
      u * Real.log (2 * u) + (1 - u) * Real.log (2 * (1 - u)) -
        u * Real.log (2 * q) - (1 - u) * Real.log (2 * (1 - q)) := by
  intro μ ν
  have hu1' : 0 < 1 - u := sub_pos.mpr hu1
  have hq1' : 0 < 1 - q := sub_pos.mpr hq1
  have hprob (a : ℝ) (ha0 : 0 < a) (ha1 : 0 < 1 - a) :
      IsProbabilityMeasure
        (ENNReal.ofReal a • Measure.dirac true + ENNReal.ofReal (1 - a) • Measure.dirac false) := by
    refine ⟨?_⟩
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ha0.le ha1.le, add_sub_cancel, ENNReal.ofReal_one]
  let _ : IsProbabilityMeasure μ := hprob u hu0 hu1'
  let _ : IsProbabilityMeasure ν := hprob q hq0 hq1'
  have hμ_true : μ.real {true} = u := by
    simp [μ, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton true),
      ENNReal.toReal_ofReal hu0.le]
  have hμ_false : μ.real {false} = 1 - u := by
    simp [μ, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton false),
      ENNReal.toReal_ofReal hu1'.le]
  have hν_true : ν.real {true} = q := by
    simp [ν, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton true),
      ENNReal.toReal_ofReal hq0.le]
  have hν_false : ν.real {false} = 1 - q := by
    simp [ν, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton false),
      ENNReal.toReal_ofReal hq1'.le]
  have hν_full : ∀ x : Bool, ν {x} ≠ 0 := by
    intro x; cases x
    · simp [ν, Measure.dirac_apply' _ (measurableSet_singleton false),
        (ENNReal.ofReal_pos.mpr hq1').ne']
    · simp [ν, Measure.dirac_apply' _ (measurableSet_singleton true),
        (ENNReal.ofReal_pos.mpr hq0).ne']
  have hnonneg : 0 ≤ ∑ x : Bool, μ.real {x} * Real.log (μ.real {x} / ν.real {x}) := by
    rw [Fintype.sum_bool]
    change 0 ≤ μ.real {true} * Real.log (μ.real {true} / ν.real {true}) +
      μ.real {false} * Real.log (μ.real {false} / ν.real {false})
    rw [hμ_true, hμ_false, hν_true, hν_false,
      ← inv_div q u, Real.log_inv, ← inv_div (1 - q) (1 - u), Real.log_inv]
    have h1 := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hq0 hu0)) hu0.le
    have h2 := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hq1' hu1')) hu1'.le
    rw [mul_sub, mul_div_cancel₀ _ hu0.ne', mul_one] at h1
    rw [mul_sub, mul_div_cancel₀ _ hu1'.ne', mul_one] at h2
    linarith
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_full, probReal_univ, probReal_univ,
    add_sub_cancel_right, ENNReal.toReal_ofReal hnonneg, Fintype.sum_bool]
  change μ.real {true} * Real.log (μ.real {true} / ν.real {true}) +
    μ.real {false} * Real.log (μ.real {false} / ν.real {false}) = _
  rw [hμ_true, hμ_false, hν_true, hν_false,
    Real.log_div hu0.ne' hq0.ne', Real.log_div hu1'.ne' hq1'.ne',
    Real.log_mul two_ne_zero hu0.ne', Real.log_mul two_ne_zero hu1'.ne',
    Real.log_mul two_ne_zero hq0.ne', Real.log_mul two_ne_zero hq1'.ne']
  ring

private noncomputable def boolKLSq (q u : ℝ) : ℝ :=
  (u * Real.log (2 * u) + (1 - u) * Real.log (2 * (1 - u)) -
    u * Real.log (2 * q) - (1 - u) * Real.log (2 * (1 - q))) ^ 2

private lemma hasDerivAt_boolKLSq (q : ℝ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (boolKLSq q)
      (2 * (u * Real.log (2 * u) + (1 - u) * Real.log (2 * (1 - u)) -
          u * Real.log (2 * q) - (1 - u) * Real.log (2 * (1 - q))) *
        (Real.log (2 * u) - Real.log (2 * (1 - u)) -
          Real.log (2 * q) + Real.log (2 * (1 - q)))) u := by
  have h2u : 2 * u ≠ 0 := mul_ne_zero two_ne_zero hu0.ne'
  have h2u1 : 2 * (1 - u) ≠ 0 := mul_ne_zero two_ne_zero (sub_pos.mpr hu1).ne'
  have hd1 : HasDerivAt (fun t : ℝ ↦ t * Real.log (2 * t)) (Real.log (2 * u) + 1) u := by
    have hlog := (Real.hasDerivAt_log h2u).comp u ((hasDerivAt_id u).const_mul (2 : ℝ))
    have hmul := (hasDerivAt_id u).mul hlog
    refine hmul.congr_deriv ?_
    dsimp only [Function.comp_apply, id]
    field_simp [h2u]
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log (2 * (1 - t)))
      (-Real.log (2 * (1 - u)) - 1) u := by
    have h1sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have h2sub : HasDerivAt (fun t : ℝ ↦ 2 * (1 - t)) (-2) u := by
      simpa using h1sub.const_mul (2 : ℝ)
    have hlog := (Real.hasDerivAt_log h2u1).comp u h2sub
    have hmul := h1sub.mul hlog
    refine hmul.congr_deriv ?_
    dsimp only [Function.comp_apply]
    field_simp [h2u1]
    ring
  have hd3 : HasDerivAt (fun t : ℝ ↦ t * Real.log (2 * q)) (Real.log (2 * q)) u := by
    simpa using (hasDerivAt_id u).mul_const (Real.log (2 * q))
  have hd4 : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log (2 * (1 - q)))
      (-Real.log (2 * (1 - q))) u := by
    have h1sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    simpa using h1sub.mul_const (Real.log (2 * (1 - q)))
  have hK := ((hd1.add hd2).sub hd3).sub hd4
  have hsq := hK.pow 2
  refine (hsq.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  dsimp only [Pi.add_apply, Pi.sub_apply]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

private lemma second_deriv_boolKLSq_half (q : ℝ) :
    deriv (fun p ↦ deriv (boolKLSq q) p) (1 / 2) =
      2 * (Real.log (2 * (1 - q)) - Real.log (2 * q)) ^ 2 -
        4 * (Real.log (2 * q) + Real.log (2 * (1 - q))) := by
  have hev : deriv (boolKLSq q) =ᶠ[𝓝 (1 / 2 : ℝ)]
      fun t ↦ 2 * (t * Real.log (2 * t) + (1 - t) * Real.log (2 * (1 - t)) -
          t * Real.log (2 * q) - (1 - t) * Real.log (2 * (1 - q))) *
        (Real.log (2 * t) - Real.log (2 * (1 - t)) -
          Real.log (2 * q) + Real.log (2 * (1 - q))) := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 (1 / 2 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hmem] with t ht using (hasDerivAt_boolKLSq q ht.1 ht.2).deriv
  rw [hev.deriv_eq]
  have h2u : 2 * (1 / 2 : ℝ) ≠ 0 := by norm_num
  have h2u1 : 2 * (1 - (1 / 2 : ℝ)) ≠ 0 := by norm_num
  have hd1 : HasDerivAt (fun t : ℝ ↦ t * Real.log (2 * t)) (Real.log 1 + 1) (1 / 2) := by
    have hlog :=
      (Real.hasDerivAt_log h2u).comp (1 / 2 : ℝ) ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2)
    have hmul := (hasDerivAt_id (1 / 2 : ℝ)).mul hlog
    refine hmul.congr_deriv ?_
    dsimp only [Function.comp_apply, id]
    norm_num
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log (2 * (1 - t)))
      (-Real.log 1 - 1) (1 / 2) := by
    have h1sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_sub (1 : ℝ)
    have h2sub : HasDerivAt (fun t : ℝ ↦ 2 * (1 - t)) (-2) (1 / 2) := by
      simpa using h1sub.const_mul (2 : ℝ)
    have hlog := (Real.hasDerivAt_log h2u1).comp (1 / 2 : ℝ) h2sub
    have hmul := h1sub.mul hlog
    refine hmul.congr_deriv ?_
    norm_num
  have hd3 : HasDerivAt (fun t : ℝ ↦ t * Real.log (2 * q)) (Real.log (2 * q)) (1 / 2) := by
    simpa using (hasDerivAt_id (1 / 2 : ℝ)).mul_const (Real.log (2 * q))
  have hd4 : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log (2 * (1 - q)))
      (-Real.log (2 * (1 - q))) (1 / 2) := by
    have h1sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_sub (1 : ℝ)
    simpa using h1sub.mul_const (Real.log (2 * (1 - q)))
  have hK := ((hd1.add hd2).sub hd3).sub hd4
  have hlog_u : HasDerivAt (fun t : ℝ ↦ Real.log (2 * t)) 2 (1 / 2) := by
    have h :=
      (Real.hasDerivAt_log h2u).comp (1 / 2 : ℝ) ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2)
    refine h.congr_deriv ?_
    norm_num
  have hlog_1u : HasDerivAt (fun t : ℝ ↦ Real.log (2 * (1 - t))) (-2) (1 / 2) := by
    have h1sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_sub (1 : ℝ)
    have h2sub : HasDerivAt (fun t : ℝ ↦ 2 * (1 - t)) (-2) (1 / 2) := by
      simpa using h1sub.const_mul (2 : ℝ)
    have h := (Real.hasDerivAt_log h2u1).comp (1 / 2 : ℝ) h2sub
    refine h.congr_deriv ?_
    norm_num
  have hKp : HasDerivAt
      (fun t : ℝ ↦ Real.log (2 * t) - Real.log (2 * (1 - t)) -
        Real.log (2 * q) + Real.log (2 * (1 - q))) 4 (1 / 2) := by
    have h := ((hlog_u.sub hlog_1u).sub_const (Real.log (2 * q))).add_const (Real.log (2 * (1 - q)))
    refine h.congr_deriv ?_
    norm_num
  have hprod : HasDerivAt
      (fun t : ℝ ↦ 2 * (t * Real.log (2 * t) + (1 - t) * Real.log (2 * (1 - t)) -
          t * Real.log (2 * q) - (1 - t) * Real.log (2 * (1 - q))) *
        (Real.log (2 * t) - Real.log (2 * (1 - t)) -
          Real.log (2 * q) + Real.log (2 * (1 - q))))
      (2 * (Real.log 1 + 1 + (-Real.log 1 - 1) - Real.log (2 * q) - -Real.log (2 * (1 - q))) *
          (Real.log (2 * (1 / 2)) - Real.log (2 * (1 - 1 / 2)) -
            Real.log (2 * q) + Real.log (2 * (1 - q))) +
        2 * ((1 / 2 : ℝ) * Real.log (2 * (1 / 2)) +
            (1 - 1 / 2) * Real.log (2 * (1 - 1 / 2)) -
            (1 / 2) * Real.log (2 * q) - (1 - 1 / 2) * Real.log (2 * (1 - q))) * 4)
      (1 / 2) :=
    ((hK.const_mul 2).mul hKp).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [hprod.deriv]
  norm_num [Real.log_one]
  ring

/-- **Non-Bregman property of $\mathrm{KL}^2$**: on `Bool` with uniform
reference measure $(1/2, 1/2)$, the second partial derivative of $\mathrm{KL}((u, 1-u), (q, 1-q))^2$
at $u = 1/2$ depends strictly on $q$ (differing between $q = 1/2$ and $q = 1/4$), whereas the
Hessian of any Bregman divergence $B_F(p, q)$ with respect to $p$ equals $\nabla^2 F(p)$ and is
independent of $q$. -/
theorem not_hessian_independent_klDiv_sq :
    deriv (fun p ↦ deriv (fun u ↦
      (u * Real.log (2 * u) + (1 - u) * Real.log (2 * (1 - u)) -
        u * Real.log (2 * (1 / 2 : ℝ)) - (1 - u) * Real.log (2 * (1 - (1 / 2 : ℝ)))) ^ 2) p)
      (1 / 2) ≠
    deriv (fun p ↦ deriv (fun u ↦
      (u * Real.log (2 * u) + (1 - u) * Real.log (2 * (1 - u)) -
        u * Real.log (2 * (1 / 4 : ℝ)) - (1 - u) * Real.log (2 * (1 - (1 / 4 : ℝ)))) ^ 2) p)
      (1 / 2) := by
  change deriv (fun p ↦ deriv (boolKLSq (1 / 2)) p) (1 / 2) ≠
    deriv (fun p ↦ deriv (boolKLSq (1 / 4)) p) (1 / 2)
  rw [second_deriv_boolKLSq_half (1 / 2), second_deriv_boolKLSq_half (1 / 4)]
  have h1 : 2 * (Real.log (2 * (1 - (1 / 2 : ℝ))) - Real.log (2 * (1 / 2 : ℝ))) ^ 2 -
      4 * (Real.log (2 * (1 / 2 : ℝ)) + Real.log (2 * (1 - (1 / 2 : ℝ)))) = 0 := by
    norm_num [Real.log_one]
  have hlog_half : Real.log (2 * (1 / 4 : ℝ)) = -Real.log 2 := by
    rw [show (2 * (1 / 4 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hlog_three_halves : Real.log (2 * (1 - (1 / 4 : ℝ))) = Real.log 3 - Real.log 2 := by
    rw [show (2 * (1 - (1 / 4 : ℝ))) = (3 : ℝ) / 2 by norm_num,
      Real.log_div (by norm_num) two_ne_zero]
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at hlt
    linarith
  have h2_pos : 0 < 2 * (Real.log (2 * (1 - (1 / 4 : ℝ))) - Real.log (2 * (1 / 4 : ℝ))) ^ 2 -
      4 * (Real.log (2 * (1 / 4 : ℝ)) + Real.log (2 * (1 - (1 / 4 : ℝ)))) := by
    rw [hlog_half, hlog_three_halves]
    have hsq : 0 ≤ (Real.log 3 - 1) ^ 2 := sq_nonneg _
    nlinarith
  linarith

end BregmanComparison

end Papers.arxiv_2610_21872
