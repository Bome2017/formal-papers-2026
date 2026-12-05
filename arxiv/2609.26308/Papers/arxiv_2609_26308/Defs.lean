module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Payman Eskandari, "On two families of
   period integrals related to Catalan's constant", arXiv:2609.26308,
   https://arxiv.org/abs/2609.26308v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Beta

import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Motivic and Hypergeometric Setup, Convergence Criteria, and Gamma Factors

This module sets up the motivic simplex $\Delta$, the polynomials $f, g, h$, the motivic
integrand/integral families, the unit square $[0, 1]^2$, and the hypergeometric integrand/integral
families, establishing their sharp convergence criteria and Gamma-factor identities.

## Main declarations

* `Papers.arxiv_2609_26308.motivicSimplex`, `Papers.arxiv_2609_26308.motivicSimplexInterior`:
  the 2-simplex $\Delta$ and its open interior $\Delta^\circ$, with measurability, compactness,
  convexity, swap symmetries, and a.e. equivalence.
* `Papers.arxiv_2609_26308.motivicF`, `Papers.arxiv_2609_26308.motivicG`,
  `Papers.arxiv_2609_26308.motivicH`: $f = x^2 y^2$, $g = 1 - x^2 - y^2$, and
  $h = \prod_{\delta,\delta'\in\{\pm 1\}}(1 - \delta x - \delta' y) = g^2 - 4f$, with positivity,
  partition bounds, and integrability of $g^{-1}$ on $\Delta$.
* `Papers.arxiv_2609_26308.origMotivicIntegrand`,
  `Papers.arxiv_2609_26308.origMotivicIntegral`,
  `Papers.arxiv_2609_26308.integrableOn_origMotivicIntegrand_iff`: the 3-parameter motivic family
  and its sharp convergence criterion $\ell \ge 0,\; m \ge 0,\; k \le 2\ell + 2m$.
* `Papers.arxiv_2609_26308.motivicIntegrand`, `Papers.arxiv_2609_26308.motivicIntegral`,
  `Papers.arxiv_2609_26308.integrableOn_motivicIntegrand_iff`: the reparametrized motivic family
  $I_\varepsilon(s, m, n)$ and its sharp convergence criterion $m \ge 0,\; n \ge 0,\; s + n \ge 0$.
* `Papers.arxiv_2609_26308.unitSquare`, `Papers.arxiv_2609_26308.unitSquareInterior`:
  $[0, 1]^2$ and $(0, 1)^2$.

## Source correspondence

* `main-v1.tex`: Sections 1, 2, and 3.1 (`\label{eq1}`, and
  `\label{eq: h=g^2-4f}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_26308

open MeasureTheory Set

/-! ### Helper inequalities and measure-theoretic lemmas -/

/-- Pointwise lower bound for an integer power on a positive closed interval `[a, b]`. -/
lemma min_zpow_le_zpow {a x b : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) (m : ℤ) :
    min (a ^ m) (b ^ m) ≤ x ^ m := by
  have hx : 0 < x := lt_of_lt_of_le ha hax
  rcases le_or_gt 0 m with hm | hm
  · lift m to ℕ using hm with n
    simpa only [zpow_natCast] using min_le_of_left_le (pow_le_pow_left₀ ha.le hax n)
  · have hm' : 0 ≤ -m := by omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hm'
    have hmn : m = -(n : ℤ) := by omega
    have hinv : (b ^ n)⁻¹ ≤ (x ^ n)⁻¹ := inv_anti₀ (pow_pos hx n) (pow_le_pow_left₀ hx.le hxb n)
    have h1 : x ^ m = (x ^ n)⁻¹ := by rw [hmn, zpow_neg, zpow_natCast]
    have h2 : b ^ m = (b ^ n)⁻¹ := by rw [hmn, zpow_neg, zpow_natCast]
    rw [h1, h2]
    exact min_le_of_right_le hinv

/-- Pointwise lower bound for a real power on a positive closed interval `[a, b]`. -/
lemma min_rpow_le_rpow {a x b : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) (r : ℝ) :
    min (a ^ r) (b ^ r) ≤ x ^ r := by
  have hx : 0 < x := lt_of_lt_of_le ha hax
  rcases le_or_gt 0 r with hr | hr
  · exact min_le_of_left_le (Real.rpow_le_rpow ha.le hax hr)
  · exact min_le_of_right_le (Real.rpow_le_rpow_of_nonpos hx hxb hr.le)

private lemma zpow_le_one_of_pos_of_le_one_of_nonneg {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    {m : ℤ} (hm : 0 ≤ m) : a ^ m ≤ 1 := by
  lift m to ℕ using hm with n
  simpa only [zpow_natCast] using pow_le_one₀ ha0.le ha1

private lemma zpow_ge_zpow_of_pos_of_le_one {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    {m n : ℤ} (hmn : m ≤ n) : a ^ n ≤ a ^ m := by
  have hle : a ^ (n - m) ≤ 1 := zpow_le_one_of_pos_of_le_one_of_nonneg ha0 ha1 (by omega)
  have hpos : 0 ≤ a ^ m := zpow_nonneg ha0.le m
  calc a ^ n = a ^ (m + (n - m)) := by ring_nf
    _ = a ^ m * a ^ (n - m) := zpow_add₀ ha0.ne' m (n - m)
    _ ≤ a ^ m * 1 := mul_le_mul_of_nonneg_left hle hpos
    _ = a ^ m := mul_one _

/-- `x ^ r` fails to be integrable on `(0, b)` whenever `0 < b` and `r ≤ -1`. -/
lemma not_integrableOn_Ioo_rpow_of_le {b r : ℝ} (hb : 0 < b) (hr : r ≤ -1) :
    ¬ IntegrableOn (fun x : ℝ ↦ x ^ r) (Set.Ioo (0 : ℝ) b) := by
  intro h
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hb] at h
  linarith

/-- `(1 - x) ^ r` fails to be integrable on `(a, 1)` whenever `a < 1` and `r ≤ -1`. -/
lemma not_integrableOn_one_sub_rpow_of_le {a r : ℝ} (ha : a < 1) (hr : r ≤ -1) :
    ¬ IntegrableOn (fun x : ℝ ↦ (1 - x) ^ r) (Set.Ioo a 1) := by
  intro h
  have hint : IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ r) volume a 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).2 h
  have hcomp : IntervalIntegrable (fun u : ℝ ↦ u ^ r) volume 0 (1 - a) := by
    simpa only [sub_self, sub_sub_cancel] using (hint.comp_sub_left 1).symm
  exact not_integrableOn_Ioo_rpow_of_le (sub_pos.2 ha) hr
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.2 ha).le).1 hcomp)

private lemma integrable_const_mul_iff_Ioo {c : ℝ} (hc : c ≠ 0) {s : Set ℝ} {f : ℝ → ℝ}
    (h : IntegrableOn (fun x ↦ c * f x) s) : IntegrableOn f s :=
  (integrable_const_mul_iff (isUnit_iff_ne_zero.2 hc) f).1 h

/-- Comparison criterion for non-negative measurable integrands on `ℝ × ℝ`. -/
lemma integrableOn_mono_nonneg {f g : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hf : IntegrableOn f s) (hg_meas : AEStronglyMeasurable g (volume.restrict s))
    (hbound : ∀ᵐ p ∂volume.restrict s, 0 ≤ g p ∧ g p ≤ f p) :
    IntegrableOn g s := by
  refine hf.mono' hg_meas ?_
  filter_upwards [hbound] with p ⟨hg0, hgf⟩
  rw [Real.norm_of_nonneg hg0]
  exact hgf

private lemma exists_slice_integrable_of_integrable_prod {f : ℝ × ℝ → ℝ}
    (hf : Integrable f volume) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Set.Ioo a b, Integrable (fun y : ℝ ↦ f (x, y)) volume := by
  have hprod : Integrable f (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  have hright := ((integrable_prod_iff hprod.aestronglyMeasurable).1 hprod).1
  have hne : volume (Set.Ioo a b ∩ {x : ℝ | Integrable (fun y : ℝ ↦ f (x, y)) volume}) ≠ 0 := by
    intro hzero
    have hsub : Set.Ioo a b ⊆ {x : ℝ | ¬ Integrable (fun y : ℝ ↦ f (x, y)) volume} ∪
        (Set.Ioo a b ∩ {x : ℝ | Integrable (fun y : ℝ ↦ f (x, y)) volume}) := fun x hx ↦
      by_cases (fun hi : Integrable (fun y : ℝ ↦ f (x, y)) volume ↦ Or.inr ⟨hx, hi⟩) Or.inl
    have hvol : volume (Set.Ioo a b) = 0 :=
      measure_mono_null hsub (measure_union_null (ae_iff.1 hright) hzero)
    exact (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (sub_pos.2 hab) :
      0 < volume (Set.Ioo a b)).ne' hvol
  have hne' : (Set.Ioo a b ∩ {x : ℝ | Integrable (fun y : ℝ ↦ f (x, y)) volume}).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro he
    rw [he, measure_empty] at hne
    exact hne rfl
  rcases hne' with ⟨x, hx⟩
  exact ⟨x, hx.1, hx.2⟩

private lemma exists_ae_slice_integrable_prod {f : ℝ × ℝ → ℝ} (hf : Integrable f volume) :
    ∀ᵐ x : ℝ ∂volume, Integrable (fun y : ℝ ↦ f (x, y)) volume := by
  have hprod : Integrable f (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  exact ((integrable_prod_iff hprod.aestronglyMeasurable).1 hprod).1

private lemma integrable_integral_norm_prod {f : ℝ × ℝ → ℝ} (hf : Integrable f volume) :
    Integrable (fun x : ℝ ↦ ∫ y : ℝ, ‖f (x, y)‖ ∂volume) volume := by
  have hprod : Integrable f (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  exact ((integrable_prod_iff hprod.aestronglyMeasurable).1 hprod).2

private lemma volume_Ioo_ne_zero {a b : ℝ} (hab : a < b) : volume (Set.Ioo a b) ≠ 0 := by
  rw [Real.volume_Ioo]
  exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'

/-- Integrability on `s ×ˢ t` of a nonzero-scaled function of the first coordinate passes to `s`
when `volume t ≠ 0`. -/
lemma integrableOn_fst_of_prod {c : ℝ} (hc : c ≠ 0) {s t : Set ℝ}
    (ht : volume t ≠ 0) (f : ℝ → ℝ)
    (h : IntegrableOn (fun p : ℝ × ℝ ↦ c * f p.1) (s ×ˢ t)) : IntegrableOn f s := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  exact integrable_const_mul_iff_Ioo hc
    (h.of_comp_fst (by simpa [Measure.restrict_eq_zero] using ht))

/-- Integrability on `s ×ˢ t` of a nonzero-scaled function of the second coordinate passes to `t`
when `volume s ≠ 0`. -/
lemma integrableOn_snd_of_prod {c : ℝ} (hc : c ≠ 0) {s t : Set ℝ}
    (hs : volume s ≠ 0) (f : ℝ → ℝ)
    (h : IntegrableOn (fun p : ℝ × ℝ ↦ c * f p.2) (s ×ˢ t)) : IntegrableOn f t := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  exact integrable_const_mul_iff_Ioo hc
    (h.of_comp_snd (by simpa [Measure.restrict_eq_zero] using hs))

/-- `x ^ α * (1 - x) ^ γ` is integrable on `(0, 1)` whenever `-1 < α` and `-1 < γ`. -/
lemma beta_Ioo_integrableOn (α γ : ℝ) (hα : -1 < α) (hγ : -1 < γ) :
    IntegrableOn (fun x : ℝ ↦ x ^ α * (1 - x) ^ γ) (Set.Ioo (0 : ℝ) 1) := by
  have hb := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := α + 1) (b := γ + 1).2
    ⟨by linarith, by linarith⟩
  simpa only [add_sub_cancel_right] using hb

/-! ### Motivic simplex and polynomials -/

/-- The standard 2-simplex `Δ = {(x, y) ∈ ℝ² | 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ 1 - x - y}`. -/
@[expose] def motivicSimplex : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 ≤ 1 - p.1 - p.2}

/-- The open interior `Δ° = {(x, y) ∈ ℝ² | 0 < x ∧ 0 < y ∧ x + y < 1}` of `motivicSimplex`. -/
@[expose] def motivicSimplexInterior : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

lemma motivicSimplex_def :
    motivicSimplex = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 ≤ 1 - p.1 - p.2} := rfl

lemma motivicSimplexInterior_def :
    motivicSimplexInterior = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1} := rfl

@[simp, grind =]
lemma mem_motivicSimplex_iff (p : ℝ × ℝ) :
    p ∈ motivicSimplex ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 ≤ 1 - p.1 - p.2 := Iff.rfl

@[simp, grind =]
lemma mem_motivicSimplexInterior_iff (p : ℝ × ℝ) :
    p ∈ motivicSimplexInterior ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1 := Iff.rfl

lemma motivicSimplexInterior_subset_motivicSimplex :
    motivicSimplexInterior ⊆ motivicSimplex := by
  intro p hp
  rw [mem_motivicSimplexInterior_iff] at hp
  rw [mem_motivicSimplex_iff]
  exact ⟨hp.1.le, hp.2.1.le, by linarith [hp.2.2]⟩

lemma motivicSimplexInterior_subset_Ioo_prod :
    motivicSimplexInterior ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
  intro p hp
  rw [mem_motivicSimplexInterior_iff] at hp
  exact ⟨⟨hp.1, by linarith⟩, ⟨hp.2.1, by linarith⟩⟩

lemma motivicSimplex_subset_Icc_prod :
    motivicSimplex ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  intro p hp
  rw [mem_motivicSimplex_iff] at hp
  exact ⟨⟨hp.1, by linarith⟩, ⟨hp.2.1, by linarith⟩⟩

lemma measurableSet_motivicSimplex : MeasurableSet motivicSimplex := by
  have h1 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1} := measurableSet_le measurable_const measurable_fst
  have h2 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2} := measurableSet_le measurable_const measurable_snd
  have h3 : MeasurableSet {p : ℝ × ℝ | 0 ≤ 1 - p.1 - p.2} :=
    measurableSet_le measurable_const ((measurable_const.sub measurable_fst).sub measurable_snd)
  simpa only [motivicSimplex_def, Set.ofPred_and] using h1.inter (h2.inter h3)

lemma measurableSet_motivicSimplexInterior : MeasurableSet motivicSimplexInterior := by
  have h1 : MeasurableSet {p : ℝ × ℝ | 0 < p.1} := measurableSet_lt measurable_const measurable_fst
  have h2 : MeasurableSet {p : ℝ × ℝ | 0 < p.2} := measurableSet_lt measurable_const measurable_snd
  have h3 : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 < 1} :=
    measurableSet_lt (measurable_fst.add measurable_snd) measurable_const
  simpa only [motivicSimplexInterior_def, Set.ofPred_and] using h1.inter (h2.inter h3)

private lemma isClosed_motivicSimplex : IsClosed motivicSimplex := by
  have h1 : IsClosed {p : ℝ × ℝ | 0 ≤ p.1} := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} := isClosed_le continuous_const continuous_snd
  have h3 : IsClosed {p : ℝ × ℝ | 0 ≤ 1 - p.1 - p.2} :=
    isClosed_le continuous_const ((continuous_const.sub continuous_fst).sub continuous_snd)
  simpa only [motivicSimplex_def, Set.ofPred_and] using h1.inter (h2.inter h3)

/-- The 2-simplex `motivicSimplex` is compact. -/
theorem isCompact_motivicSimplex : IsCompact motivicSimplex :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_motivicSimplex
    motivicSimplex_subset_Icc_prod

/-- The 2-simplex `motivicSimplex` is convex. -/
theorem convex_motivicSimplex : Convex ℝ motivicSimplex := by
  have h1 : Convex ℝ {p : ℝ × ℝ | (0 : ℝ) ≤ p.1} :=
    convex_halfSpace_ge ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ 0
  have h2 : Convex ℝ {p : ℝ × ℝ | (0 : ℝ) ≤ p.2} :=
    convex_halfSpace_ge ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ 0
  have h3 : Convex ℝ {p : ℝ × ℝ | p.1 + p.2 ≤ (1 : ℝ)} :=
    convex_halfSpace_le ⟨fun _ _ ↦ by simp; ring, fun _ _ ↦ by simp; ring⟩ 1
  have heq : motivicSimplex =
      {p : ℝ × ℝ | (0 : ℝ) ≤ p.1} ∩ ({p : ℝ × ℝ | (0 : ℝ) ≤ p.2} ∩
        {p : ℝ × ℝ | p.1 + p.2 ≤ (1 : ℝ)}) := by
    ext p
    simp only [mem_motivicSimplex_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor <;> intro h <;> exact ⟨h.1, h.2.1, by linarith [h.2.2]⟩
  rw [heq]
  exact h1.inter (h2.inter h3)

@[grind =]
lemma swap_mem_motivicSimplex_iff (p : ℝ × ℝ) :
    p.swap ∈ motivicSimplex ↔ p ∈ motivicSimplex := by
  simp only [mem_motivicSimplex_iff, Prod.fst_swap, Prod.snd_swap]
  constructor <;> intro h <;> refine ⟨h.2.1, h.1, by linarith [h.2.2]⟩

@[grind =]
lemma swap_mem_motivicSimplexInterior_iff (p : ℝ × ℝ) :
    p.swap ∈ motivicSimplexInterior ↔ p ∈ motivicSimplexInterior := by
  simp only [mem_motivicSimplexInterior_iff, Prod.fst_swap, Prod.snd_swap, add_comm]
  exact ⟨fun h ↦ ⟨h.2.1, h.1, h.2.2⟩, fun h ↦ ⟨h.2.1, h.1, h.2.2⟩⟩

lemma motivicSimplexInterior_ae_eq_motivicSimplex :
    motivicSimplexInterior =ᵐ[volume] motivicSimplex := by
  refine ae_eq_set.2 ⟨?_, ?_⟩
  · rw [sdiff_eq_empty.2 motivicSimplexInterior_subset_motivicSimplex, measure_empty]
  · have hsub : motivicSimplex \ motivicSimplexInterior ⊆
        {p : ℝ × ℝ | p.1 = 0} ∪ {p : ℝ × ℝ | p.2 = 0} ∪ {p : ℝ × ℝ | p.1 + p.2 = 1} := by
      intro p ⟨hp, hp0⟩
      rw [mem_motivicSimplex_iff] at hp
      rw [mem_motivicSimplexInterior_iff] at hp0
      by_cases h1 : p.1 = 0
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : p.2 = 0
        · exact Or.inl (Or.inr h2)
        · right
          have h1p : 0 < p.1 := lt_of_le_of_ne hp.1 (Ne.symm h1)
          have h2p : 0 < p.2 := lt_of_le_of_ne hp.2.1 (Ne.symm h2)
          by_contra hne
          exact hp0 ⟨h1p, h2p, lt_of_le_of_ne (by linarith [hp.2.2]) hne⟩
    refine measure_mono_null hsub (measure_union_null (measure_union_null ?_ ?_) ?_)
    · have hm : MeasurableSet {p : ℝ × ℝ | p.1 = 0} :=
        measurableSet_eq_fun measurable_fst measurable_const
      rw [Measure.volume_eq_prod, Measure.prod_apply hm]
      refine lintegral_eq_zero_of_ae_eq_zero (ae_iff.2 ?_)
      have hnull : {x : ℝ | volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = 0}) ≠ 0} ⊆
          ({0} : Set ℝ) := by
        intro x hx
        by_contra hne
        have hne' : x ≠ 0 := fun h0 ↦ hne (Set.mem_singleton_iff.2 h0)
        have hmt : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = 0} = ∅ := by ext y; simp [hne']
        rw [Set.mem_ofPred_eq, hmt, measure_empty] at hx
        exact hx rfl
      exact measure_mono_null hnull (measure_singleton (0 : ℝ))
    · have hm : MeasurableSet {p : ℝ × ℝ | p.2 = 0} :=
        measurableSet_eq_fun measurable_snd measurable_const
      rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
      filter_upwards with x
      have hset : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = 0} = {(0 : ℝ)} := by ext y; simp
      rw [hset]; exact measure_singleton (0 : ℝ)
    · have hm : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 = 1} :=
        measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
      rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
      filter_upwards with x
      have hset : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = 1} = {1 - x} := by
        ext y; simp [eq_sub_iff_add_eq']
      rw [hset]; exact measure_singleton (1 - x)

/-- The polynomial `f(x, y) = x^2 * y^2` appearing in the motivic family. -/
@[expose] def motivicF (p : ℝ × ℝ) : ℝ := p.1 ^ 2 * p.2 ^ 2

/-- The polynomial `g(x, y) = 1 - x^2 - y^2` appearing in the motivic family. -/
@[expose] def motivicG (p : ℝ × ℝ) : ℝ := 1 - p.1 ^ 2 - p.2 ^ 2

/-- The 4-factor polynomial `h(x, y) = ∏ δ ∈ {1, -1}, ∏ δ' ∈ {1, -1}, (1 - δ x - δ' y)`. -/
@[expose] def motivicH (p : ℝ × ℝ) : ℝ :=
  ∏ δ ∈ ({1, -1} : Finset ℤ), ∏ δ' ∈ ({1, -1} : Finset ℤ), (1 - (δ : ℝ) * p.1 - (δ' : ℝ) * p.2)

lemma motivicF_def (p : ℝ × ℝ) : motivicF p = p.1 ^ 2 * p.2 ^ 2 := rfl

lemma motivicG_def (p : ℝ × ℝ) : motivicG p = 1 - p.1 ^ 2 - p.2 ^ 2 := rfl

lemma motivicH_def (p : ℝ × ℝ) :
    motivicH p = ∏ δ ∈ ({1, -1} : Finset ℤ), ∏ δ' ∈ ({1, -1} : Finset ℤ),
      (1 - (δ : ℝ) * p.1 - (δ' : ℝ) * p.2) := rfl

/-- Explicit expansion of `motivicH` into its four linear factors. -/
theorem motivicH_eq_four_factors (p : ℝ × ℝ) :
    motivicH p = (1 - p.1 - p.2) * (1 - p.1 + p.2) * (1 + p.1 - p.2) * (1 + p.1 + p.2) := by
  rw [motivicH_def]
  simp only [Finset.prod_pair (by decide : (1 : ℤ) ≠ -1), Int.cast_one, Int.cast_neg,
    one_mul, neg_mul, sub_neg_eq_add]
  ring

/-- The fundamental algebraic identity `h = g^2 - 4f`. -/
theorem motivicH_eq_motivicG_sq_sub_four_motivicF (p : ℝ × ℝ) :
    motivicH p = motivicG p ^ 2 - 4 * motivicF p := by
  rw [motivicH_eq_four_factors, motivicG_def, motivicF_def]; ring

@[simp, grind =]
lemma motivicF_swap (p : ℝ × ℝ) : motivicF p.swap = motivicF p := by
  simp only [motivicF_def, Prod.fst_swap, Prod.snd_swap, mul_comm]

@[simp, grind =]
lemma motivicG_swap (p : ℝ × ℝ) : motivicG p.swap = motivicG p := by
  simp only [motivicG_def, Prod.fst_swap, Prod.snd_swap]; ring

@[simp, grind =]
lemma motivicH_swap (p : ℝ × ℝ) : motivicH p.swap = motivicH p := by
  simp only [motivicH_eq_motivicG_sq_sub_four_motivicF, motivicG_swap, motivicF_swap]

lemma motivicF_nonneg {p : ℝ × ℝ} : 0 ≤ motivicF p := by rw [motivicF_def]; positivity

lemma motivicF_pos {p : ℝ × ℝ} (hp : p ∈ motivicSimplexInterior) : 0 < motivicF p := by
  rw [mem_motivicSimplexInterior_iff] at hp; rw [motivicF_def]
  exact mul_pos (pow_pos hp.1 2) (pow_pos hp.2.1 2)

lemma motivicG_pos {p : ℝ × ℝ} (hp : p ∈ motivicSimplexInterior) : 0 < motivicG p := by
  rw [mem_motivicSimplexInterior_iff] at hp; rw [motivicG_def]
  have hsq : p.1 ^ 2 + p.2 ^ 2 < (p.1 + p.2) ^ 2 := by nlinarith [hp.1, hp.2.1]
  have hle : (p.1 + p.2) ^ 2 < 1 := by nlinarith [hp.1, hp.2.1, hp.2.2]
  linarith

lemma motivicH_pos {p : ℝ × ℝ} (hp : p ∈ motivicSimplexInterior) : 0 < motivicH p := by
  rw [mem_motivicSimplexInterior_iff] at hp; rw [motivicH_eq_four_factors]
  have h1 : 0 < 1 - p.1 - p.2 := by linarith [hp.2.2]
  have h2 : 0 < 1 - p.1 + p.2 := by linarith [hp.1, hp.2.1, hp.2.2]
  have h3 : 0 < 1 + p.1 - p.2 := by linarith [hp.1, hp.2.1, hp.2.2]
  have h4 : 0 < 1 + p.1 + p.2 := by linarith [hp.1, hp.2.1]
  positivity

lemma motivicG_le_one {p : ℝ × ℝ} : motivicG p ≤ 1 := by
  rw [motivicG_def]; nlinarith [sq_nonneg p.1, sq_nonneg p.2]

lemma motivicF_le_one {p : ℝ × ℝ} (hp : p ∈ motivicSimplex) : motivicF p ≤ 1 := by
  rw [mem_motivicSimplex_iff] at hp; rw [motivicF_def]
  have h1 : p.1 ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2.1, hp.2.2]
  have h2 : p.2 ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2.1, hp.2.2]
  nlinarith [sq_nonneg p.1, sq_nonneg p.2]

lemma motivicH_le_one {p : ℝ × ℝ} (hp : p ∈ motivicSimplex) : motivicH p ≤ 1 := by
  rw [motivicH_eq_motivicG_sq_sub_four_motivicF]
  have hG0 : 0 ≤ motivicG p := by
    rw [mem_motivicSimplex_iff] at hp; rw [motivicG_def]; nlinarith [hp.1, hp.2.1, hp.2.2]
  have hG1 : motivicG p ≤ 1 := motivicG_le_one
  have hF0 : 0 ≤ motivicF p := motivicF_nonneg
  nlinarith

lemma four_mul_motivicF_div_motivicG_sq_add_motivicH_div_motivicG_sq
    {p : ℝ × ℝ} (hp : p ∈ motivicSimplexInterior) :
    4 * motivicF p / motivicG p ^ 2 + motivicH p / motivicG p ^ 2 = 1 := by
  have hG : motivicG p ≠ 0 := (motivicG_pos hp).ne'
  rw [motivicH_eq_motivicG_sq_sub_four_motivicF]; field_simp; ring

lemma four_mul_motivicF_div_motivicG_sq_le_one
    {p : ℝ × ℝ} (hp : p ∈ motivicSimplexInterior) :
    4 * motivicF p / motivicG p ^ 2 ≤ 1 := by
  have hG : 0 < motivicG p ^ 2 := pow_pos (motivicG_pos hp) 2
  have hH : 0 ≤ motivicH p / motivicG p ^ 2 := div_nonneg (motivicH_pos hp).le hG.le
  linarith [four_mul_motivicF_div_motivicG_sq_add_motivicH_div_motivicG_sq hp]

lemma motivicH_div_motivicG_sq_le_one
    {p : ℝ × ℝ} (hp : p ∈ motivicSimplexInterior) :
    motivicH p / motivicG p ^ 2 ≤ 1 := by
  have hG : 0 < motivicG p ^ 2 := pow_pos (motivicG_pos hp) 2
  have hF : 0 ≤ 4 * motivicF p / motivicG p ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) motivicF_nonneg) hG.le
  linarith [four_mul_motivicF_div_motivicG_sq_add_motivicH_div_motivicG_sq hp]

/-- The reciprocal `g⁻¹ = (1 - x^2 - y^2)⁻¹` is integrable on `motivicSimplex`. -/
theorem integrableOn_inv_motivicG :
    IntegrableOn (fun p ↦ (motivicG p)⁻¹) motivicSimplex := by
  rw [IntegrableOn, ← Measure.restrict_congr_set motivicSimplexInterior_ae_eq_motivicSimplex]
  have hbeta := beta_Ioo_integrableOn (-1 / 2) (-1 / 2) (by norm_num) (by norm_num)
  have hprod : IntegrableOn
      (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * ((p.1 ^ (-1 / 2 : ℝ) * (1 - p.1) ^ (-1 / 2 : ℝ)) *
        (p.2 ^ (-1 / 2 : ℝ) * (1 - p.2) ^ (-1 / 2 : ℝ))))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (hbeta.mul_prod hbeta).const_mul (1 / 2)
  refine (hprod.mono_set motivicSimplexInterior_subset_Ioo_prod).mono' ?_ ?_
  · exact ((continuous_const.sub (continuous_fst.pow 2)).sub
      (continuous_snd.pow 2)).measurable.inv.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_motivicSimplexInterior] with p hp
    have hp' := hp; rw [mem_motivicSimplexInterior_iff] at hp
    have hGpos : 0 < motivicG p := motivicG_pos hp'
    have hx1 : 0 < 1 - p.1 := by linarith
    have hy1 : 0 < 1 - p.2 := by linarith
    have hg1 : 2 * p.1 * (1 - p.1) < motivicG p := by
      rw [motivicG_def]; have hsq : p.2 ^ 2 < (1 - p.1) ^ 2 := by nlinarith [hp.2.1, hp.2.2]
      linarith
    have hg2 : 2 * p.2 * (1 - p.2) < motivicG p := by
      rw [motivicG_def]; have hsq : p.1 ^ 2 < (1 - p.2) ^ 2 := by nlinarith [hp.1, hp.2.2]
      linarith
    have hsq_prod : 4 * (p.1 * (1 - p.1)) * (p.2 * (1 - p.2)) ≤ motivicG p ^ 2 := by
      have hp1 : 0 < 2 * p.1 * (1 - p.1) := mul_pos (mul_pos two_pos hp.1) hx1
      have hp2 : 0 < 2 * p.2 * (1 - p.2) := mul_pos (mul_pos two_pos hp.2.1) hy1
      nlinarith
    have hsqrt : 2 * Real.sqrt (p.1 * (1 - p.1)) * Real.sqrt (p.2 * (1 - p.2)) ≤ motivicG p := by
      have hle : (2 * Real.sqrt (p.1 * (1 - p.1)) * Real.sqrt (p.2 * (1 - p.2))) ^ 2 ≤
          motivicG p ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hp.1.le hx1.le),
          Real.sq_sqrt (mul_nonneg hp.2.1.le hy1.le)]
        linarith
      exact le_of_sq_le_sq hle hGpos.le
    have hpow_x : (Real.sqrt (p.1 * (1 - p.1)))⁻¹ =
        p.1 ^ (-1 / 2 : ℝ) * (1 - p.1) ^ (-1 / 2 : ℝ) := by
      rw [Real.sqrt_mul hp.1.le, mul_inv, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_neg hp.1.le, ← Real.rpow_neg hx1.le]; norm_num
    have hpow_y : (Real.sqrt (p.2 * (1 - p.2)))⁻¹ =
        p.2 ^ (-1 / 2 : ℝ) * (1 - p.2) ^ (-1 / 2 : ℝ) := by
      rw [Real.sqrt_mul hp.2.1.le, mul_inv, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_neg hp.2.1.le, ← Real.rpow_neg hy1.le]; norm_num
    rw [Real.norm_of_nonneg (inv_nonneg.2 hGpos.le)]
    have hsqrt_pos : 0 < 2 * Real.sqrt (p.1 * (1 - p.1)) * Real.sqrt (p.2 * (1 - p.2)) :=
      mul_pos (mul_pos two_pos (Real.sqrt_pos.2 (mul_pos hp.1 hx1)))
        (Real.sqrt_pos.2 (mul_pos hp.2.1 hy1))
    calc (motivicG p)⁻¹
        ≤ (2 * Real.sqrt (p.1 * (1 - p.1)) * Real.sqrt (p.2 * (1 - p.2)))⁻¹ :=
          inv_anti₀ hsqrt_pos hsqrt
      _ = (1 / 2 : ℝ) * ((p.1 ^ (-1 / 2 : ℝ) * (1 - p.1) ^ (-1 / 2 : ℝ)) *
            (p.2 ^ (-1 / 2 : ℝ) * (1 - p.2) ^ (-1 / 2 : ℝ))) := by
          rw [← hpow_x, ← hpow_y]; ring

/-! ### Motivic family and sharp convergence -/

/-- The 3-parameter motivic integrand `f^l * h^m / g^(k + 1)`. -/
@[expose] noncomputable def origMotivicIntegrand (l m k : ℤ) (p : ℝ × ℝ) : ℝ :=
  motivicF p ^ l * motivicH p ^ m / motivicG p ^ (k + 1)

/-- The 3-parameter motivic integral `∫ p in Δ, f(p)^l * h(p)^m / g(p)^(k + 1)`. -/
@[expose] noncomputable def origMotivicIntegral (l m k : ℤ) : ℝ :=
  ∫ p in motivicSimplex, origMotivicIntegrand l m k p

lemma origMotivicIntegrand_def (l m k : ℤ) (p : ℝ × ℝ) :
    origMotivicIntegrand l m k p = motivicF p ^ l * motivicH p ^ m / motivicG p ^ (k + 1) := rfl

lemma origMotivicIntegral_def (l m k : ℤ) :
    origMotivicIntegral l m k = ∫ p in motivicSimplex, origMotivicIntegrand l m k p := rfl

private lemma measurable_motivicF : Measurable motivicF :=
  (measurable_fst.pow_const 2).mul (measurable_snd.pow_const 2)

private lemma measurable_motivicG : Measurable motivicG :=
  (measurable_const.sub (measurable_fst.pow_const 2)).sub (measurable_snd.pow_const 2)

private lemma measurable_motivicH : Measurable motivicH := by
  have heq : motivicH = fun p ↦ motivicG p ^ 2 - 4 * motivicF p :=
    funext motivicH_eq_motivicG_sq_sub_four_motivicF
  rw [heq]
  exact (measurable_motivicG.pow_const 2).sub (measurable_const.mul measurable_motivicF)

private lemma aestronglyMeasurable_origMotivicIntegrand (l m k : ℤ) :
    AEStronglyMeasurable (origMotivicIntegrand l m k)
      (volume.restrict motivicSimplexInterior) :=
  (((measurable_motivicF.pow_const l).mul (measurable_motivicH.pow_const m)).div
    (measurable_motivicG.pow_const (k + 1))).aestronglyMeasurable

private lemma origMotivicIntegrand_nonneg {l m k : ℤ} {p : ℝ × ℝ}
    (hp : p ∈ motivicSimplexInterior) : 0 ≤ origMotivicIntegrand l m k p := by
  rw [origMotivicIntegrand_def]
  exact div_nonneg (mul_nonneg (zpow_nonneg motivicF_nonneg l)
    (zpow_nonneg (motivicH_pos hp).le m)) (zpow_nonneg (motivicG_pos hp).le (k + 1))

private lemma not_integrableOn_origMotivicIntegrand_of_neg_l {l m k : ℤ} (hl : l < 0) :
    ¬ IntegrableOn (origMotivicIntegrand l m k) motivicSimplex := by
  intro hint
  have hsub : Set.Ioo (0 : ℝ) (1 / 4) ×ˢ Set.Ioo (1 / 4 : ℝ) (1 / 2) ⊆ motivicSimplexInterior := by
    intro p hp; rw [mem_motivicSimplexInterior_iff]
    exact ⟨hp.1.1, by linarith [hp.2.1], by linarith [hp.1.2, hp.2.2]⟩
  let c : ℝ := min ((1 / 4 : ℝ) ^ (2 * l)) ((1 / 2 : ℝ) ^ (2 * l)) *
    min ((1 / 16 : ℝ) ^ m) ((1 : ℝ) ^ m) * min ((1 / 2 : ℝ) ^ (-(k + 1))) ((1 : ℝ) ^ (-(k + 1)))
  have hc_pos : 0 < c := by positivity
  have hpow : IntegrableOn (fun p : ℝ × ℝ ↦ c * p.1 ^ (2 * l))
      (Set.Ioo (0 : ℝ) (1 / 4) ×ˢ Set.Ioo (1 / 4 : ℝ) (1 / 2)) := by
    refine integrableOn_mono_nonneg
      (hint.mono_set (hsub.trans motivicSimplexInterior_subset_motivicSimplex))
      (measurable_const.mul (measurable_fst.pow_const (2 * l))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    have hp_int : p ∈ motivicSimplexInterior := hsub hp
    refine ⟨mul_nonneg hc_pos.le (zpow_nonneg hp.1.1.le _), ?_⟩
    have hH_ge : (1 / 16 : ℝ) ≤ motivicH p := by
      rw [motivicH_eq_four_factors]
      have h12 : (1 / 4 : ℝ) ≤ (1 - p.1 - p.2) * (1 - p.1 + p.2) := by
        nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
      have h34 : (1 / 2 : ℝ) ≤ (1 + p.1 - p.2) * (1 + p.1 + p.2) := by
        nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
      nlinarith
    have hG_ge : (1 / 2 : ℝ) ≤ motivicG p := by
      rw [motivicG_def]; nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
    have hf_eq : motivicF p ^ l = p.1 ^ (2 * l) * p.2 ^ (2 * l) := by
      rw [motivicF_def, mul_zpow]
      congr 1 <;> rw [← zpow_natCast, ← zpow_mul] <;> ring_nf
    have hy_lb := min_zpow_le_zpow (by norm_num) hp.2.1.le hp.2.2.le (2 * l)
    have hH_lb := min_zpow_le_zpow (by norm_num) hH_ge
      (motivicH_le_one (motivicSimplexInterior_subset_motivicSimplex hp_int)) m
    have hG_lb := min_zpow_le_zpow (by norm_num) hG_ge motivicG_le_one (-(k + 1))
    rw [origMotivicIntegrand_def, div_eq_mul_inv, ← zpow_neg, hf_eq]
    have h1 : 0 ≤ p.1 ^ (2 * l) := zpow_nonneg hp.1.1.le _
    have h2 : 0 ≤ min ((1 / 4 : ℝ) ^ (2 * l)) ((1 / 2 : ℝ) ^ (2 * l)) := by positivity
    have h3 : 0 ≤ min ((1 / 16 : ℝ) ^ m) ((1 : ℝ) ^ m) := by positivity
    have h4 : 0 ≤ motivicH p ^ m := zpow_nonneg (motivicH_pos hp_int).le _
    have h5 : 0 ≤ min ((1 / 2 : ℝ) ^ (-(k + 1))) ((1 : ℝ) ^ (-(k + 1))) := by positivity
    have hprod_ge : 0 ≤ p.1 ^ (2 * l) * p.2 ^ (2 * l) :=
      mul_nonneg h1 (zpow_nonneg (by linarith [hp.2.1]) _)
    have hprod_ge' : 0 ≤ p.1 ^ (2 * l) * p.2 ^ (2 * l) * motivicH p ^ m :=
      mul_nonneg hprod_ge h4
    calc c * p.1 ^ (2 * l)
        = p.1 ^ (2 * l) * min ((1 / 4 : ℝ) ^ (2 * l)) ((1 / 2 : ℝ) ^ (2 * l)) *
            min ((1 / 16 : ℝ) ^ m) ((1 : ℝ) ^ m) *
            min ((1 / 2 : ℝ) ^ (-(k + 1))) ((1 : ℝ) ^ (-(k + 1))) := by simp only [c]; ring
      _ ≤ p.1 ^ (2 * l) * p.2 ^ (2 * l) * motivicH p ^ m * motivicG p ^ (-(k + 1)) := by gcongr
  have hfst := integrableOn_fst_of_prod hc_pos.ne'
    (volume_Ioo_ne_zero (by norm_num : (1 / 4 : ℝ) < 1 / 2)) (fun x : ℝ ↦ x ^ (2 * l)) hpow
  have h2l : ((2 * l : ℤ) : ℝ) ≤ -1 := by
    have : 2 * l ≤ -2 := by omega
    exact_mod_cast (by omega : 2 * l ≤ -1)
  exact not_integrableOn_Ioo_rpow_of_le (by norm_num) h2l
    (hfst.congr_fun (fun x _ ↦ (Real.rpow_intCast x (2 * l)).symm) measurableSet_Ioo)

private lemma not_integrableOn_origMotivicIntegrand_of_neg_m {l m k : ℤ} (hm : m < 0) :
    ¬ IntegrableOn (origMotivicIntegrand l m k) motivicSimplex := by
  intro hint
  have hint_ind : Integrable
      (motivicSimplexInterior.indicator (origMotivicIntegrand l m k)) volume :=
    (integrable_indicator_iff measurableSet_motivicSimplexInterior).2
      (hint.mono_set motivicSimplexInterior_subset_motivicSimplex)
  obtain ⟨x, hx, hslice⟩ := exists_slice_integrable_of_integrable_prod hint_ind
    (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  have hy_sub : Set.Ioo ((1 - x) / 2) (1 - x) ⊆ {y : ℝ | (x, y) ∈ motivicSimplexInterior} := by
    intro y hy; rw [Set.mem_ofPred_eq, mem_motivicSimplexInterior_iff]
    exact ⟨by linarith [hx.1], by linarith [hx.2, hy.1], by linarith [hy.2]⟩
  have hslice_sub : IntegrableOn (fun y : ℝ ↦ origMotivicIntegrand l m k (x, y))
      (Set.Ioo ((1 - x) / 2) (1 - x)) := by
    refine (hslice.integrableOn (s := Set.Ioo ((1 - x) / 2) (1 - x))).congr_fun
      (fun y hy ↦ ?_) measurableSet_Ioo
    have hmem : (x, y) ∈ motivicSimplexInterior := hy_sub hy
    exact Set.indicator_of_mem hmem (origMotivicIntegrand l m k)
  let c : ℝ := min ((1 / 256 : ℝ) ^ l) ((1 : ℝ) ^ l) *
    min ((3 / 8 : ℝ) ^ m) ((8 : ℝ) ^ m) * min ((1 / 4 : ℝ) ^ (-(k + 1))) ((1 : ℝ) ^ (-(k + 1)))
  have hc_pos : 0 < c := by positivity
  have hinv : IntegrableOn (fun y : ℝ ↦ c * (1 - x - y)⁻¹) (Set.Ioo ((1 - x) / 2) (1 - x)) := by
    refine hslice_sub.mono' (measurable_const.mul
        ((measurable_const.sub measurable_id).inv)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hp_int : (x, y) ∈ motivicSimplexInterior := hy_sub hy
    have hx14 : 1 / 4 < x := hx.1
    have hx12 : x < 1 / 2 := hx.2
    have hy14 : 1 / 4 < y := by linarith [hy.1, hx12]
    have hd_pos : 0 < 1 - x - y := by linarith [hy.2]
    have hd_lt1 : 1 - x - y < 1 := by linarith [hx14, hy14]
    have hF_ge : (1 / 256 : ℝ) ≤ motivicF (x, y) := by
      rw [motivicF_def]
      have hx2 : (1 / 16 : ℝ) ≤ x ^ 2 := by nlinarith
      have hy2 : (1 / 16 : ℝ) ≤ y ^ 2 := by nlinarith
      nlinarith
    have hG_ge : (1 / 4 : ℝ) ≤ motivicG (x, y) := by
      rw [motivicG_def]
      have hsq : y ^ 2 ≤ (1 - x) ^ 2 := by nlinarith [hy.2, hy14]
      have h2x : (1 / 4 : ℝ) ≤ 2 * x * (1 - x) := by nlinarith
      linarith
    let P : ℝ := (1 - x + y) * (1 + x - y) * (1 + x + y)
    have hP_ge : (3 / 8 : ℝ) ≤ P := by
      have h12 : (3 / 8 : ℝ) ≤ (1 - x + y) * (1 + x - y) := by
        nlinarith [hx12, hy14, hy.2]
      dsimp [P]; nlinarith [hx14, hy14]
    have hP_le : P ≤ 8 := by
      have h12 : (1 - x + y) * (1 + x - y) ≤ 4 := by
        nlinarith [hx14, hx12, hy14, hy.2]
      dsimp [P]; nlinarith [hx14, hx12, hy14, hy.2]
    have hH_eq : motivicH (x, y) ^ m = (1 - x - y) ^ m * P ^ m := by
      rw [motivicH_eq_four_factors, show (1 - x - y) * (1 - x + y) * (1 + x - y) * (1 + x + y) =
        (1 - x - y) * P by dsimp [P]; ring, mul_zpow]
    have hd_lb : (1 - x - y)⁻¹ ≤ (1 - x - y) ^ m := by
      rw [← zpow_neg_one]; exact zpow_ge_zpow_of_pos_of_le_one hd_pos hd_lt1.le (by omega)
    have hF_lb := min_zpow_le_zpow (by norm_num) hF_ge
      (motivicF_le_one (motivicSimplexInterior_subset_motivicSimplex hp_int)) l
    have hP_lb := min_zpow_le_zpow (by norm_num) hP_ge hP_le m
    have hG_lb := min_zpow_le_zpow (by norm_num) hG_ge motivicG_le_one (-(k + 1))
    rw [Real.norm_of_nonneg (mul_nonneg hc_pos.le (inv_nonneg.2 hd_pos.le)),
      origMotivicIntegrand_def, div_eq_mul_inv, ← zpow_neg, hH_eq]
    have h1 : 0 ≤ (1 - x - y)⁻¹ := inv_nonneg.2 hd_pos.le
    have h2 : 0 ≤ min ((1 / 256 : ℝ) ^ l) ((1 : ℝ) ^ l) := by positivity
    have h3 : 0 ≤ min ((3 / 8 : ℝ) ^ m) ((8 : ℝ) ^ m) := by positivity
    have h4 : 0 ≤ P ^ m := zpow_nonneg (by linarith) _
    have h5 : 0 ≤ min ((1 / 4 : ℝ) ^ (-(k + 1))) ((1 : ℝ) ^ (-(k + 1))) := by positivity
    have hF0 : 0 ≤ motivicF (x, y) ^ l := zpow_nonneg motivicF_nonneg _
    have h_mF : 0 ≤ (1 - x - y) ^ m * motivicF (x, y) ^ l :=
      mul_nonneg (zpow_nonneg hd_pos.le _) hF0
    have h_mFP : 0 ≤ (1 - x - y) ^ m * motivicF (x, y) ^ l * P ^ m := mul_nonneg h_mF h4
    calc c * (1 - x - y)⁻¹
        = (1 - x - y)⁻¹ * min ((1 / 256 : ℝ) ^ l) ((1 : ℝ) ^ l) *
            min ((3 / 8 : ℝ) ^ m) ((8 : ℝ) ^ m) *
            min ((1 / 4 : ℝ) ^ (-(k + 1))) ((1 : ℝ) ^ (-(k + 1))) := by simp only [c]; ring
      _ ≤ (1 - x - y) ^ m * motivicF (x, y) ^ l * P ^ m * motivicG (x, y) ^ (-(k + 1)) := by gcongr
      _ = motivicF (x, y) ^ l * ((1 - x - y) ^ m * P ^ m) * motivicG (x, y) ^ (-(k + 1)) := by ring
  have hinv_only : IntegrableOn (fun y : ℝ ↦ (1 - x - y)⁻¹) (Set.Ioo ((1 - x) / 2) (1 - x)) :=
    integrable_const_mul_iff_Ioo hc_pos.ne' hinv
  have hint_iv : IntervalIntegrable (fun y : ℝ ↦ (1 - x - y)⁻¹) volume ((1 - x) / 2) (1 - x) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [hx.2])).2 hinv_only
  have hcomp : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume 0 ((1 - x) / 2) := by
    simpa only [sub_self, sub_sub_cancel, show (1 - x) - (1 - x) / 2 = (1 - x) / 2 by ring]
      using (hint_iv.comp_sub_left (1 - x)).symm
  rw [intervalIntegrable_inv_iff] at hcomp
  rcases hcomp with h0 | hmem
  · linarith [hx.2]
  · exact hmem Set.left_mem_uIcc

private lemma not_integrableOn_origMotivicIntegrand_of_large_k {l m k : ℤ}
    (hl : 0 ≤ l) (hm : 0 ≤ m) (hk : 2 * l + 2 * m < k) :
    ¬ IntegrableOn (origMotivicIntegrand l m k) motivicSimplex := by
  intro hint
  have hint_ind : Integrable
      (motivicSimplexInterior.indicator (origMotivicIntegrand l m k)) volume :=
    (integrable_indicator_iff measurableSet_motivicSimplexInterior).2
      (hint.mono_set motivicSimplexInterior_subset_motivicSimplex)
  have hae := exists_ae_slice_integrable_prod hint_ind
  have hint_x := integrable_integral_norm_prod hint_ind
  let C : ℝ := (9 / 256 : ℝ) ^ l * (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ (-(k + 1))
  have hC_pos : 0 < C := by positivity
  have hint_inv : IntegrableOn (fun x : ℝ ↦ (C / 4) * (1 - x)⁻¹) (Set.Ioo (3 / 4 : ℝ) 1) := by
    refine hint_x.integrableOn.mono'
      (measurable_const.mul ((measurable_const.sub measurable_id).inv)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae] with x hx hslice
    let d : ℝ := 1 - x
    have hd_pos : 0 < d := by dsimp [d]; linarith [hx.2]
    have hd_lt : d < 1 / 4 := by dsimp [d]; linarith [hx.1]
    let S : Set ℝ := Set.Ioo (d / 4) (d / 2)
    have hS_sub : S ⊆ {y : ℝ | (x, y) ∈ motivicSimplexInterior} := fun y hy ↦ by
      rw [Set.mem_ofPred_eq, mem_motivicSimplexInterior_iff]
      exact ⟨by linarith [hx.1], by linarith [hy.1], by dsimp [d] at *; linarith [hy.2]⟩
    have hbound : ∀ y ∈ S, C * d ^ (-2 : ℤ) ≤
        ‖motivicSimplexInterior.indicator (origMotivicIntegrand l m k) (x, y)‖ := by
      intro y hy
      have hp_int : (x, y) ∈ motivicSimplexInterior := hS_sub hy
      rw [Set.indicator_of_mem hp_int, Real.norm_of_nonneg (origMotivicIntegrand_nonneg hp_int),
        origMotivicIntegrand_def, div_eq_mul_inv, ← zpow_neg]
      have hF_ge : (9 / 256 : ℝ) * d ^ 2 ≤ motivicF (x, y) := by
        rw [motivicF_def]
        have h1 : (9 / 16 : ℝ) ≤ x ^ 2 := by nlinarith [hx.1]
        have h2 : d ^ 2 / 16 ≤ y ^ 2 := by nlinarith [hy.1]
        nlinarith
      have hF_pow : (9 / 256 : ℝ) ^ l * d ^ (2 * l) ≤ motivicF (x, y) ^ l := by
        lift l to ℕ using hl with nl
        simp only [show 2 * (nl : ℤ) = ((2 * nl : ℕ) : ℤ) by omega, zpow_natCast]
        calc (9 / 256 : ℝ) ^ nl * d ^ (2 * nl) = ((9 / 256 : ℝ) * d ^ 2) ^ nl := by
              rw [mul_pow, ← pow_mul]
          _ ≤ motivicF (x, y) ^ nl := pow_le_pow_left₀ (by positivity) hF_ge nl
      have hH_ge : (1 / 2 : ℝ) * d ^ 2 ≤ motivicH (x, y) := by
        rw [motivicH_eq_four_factors]
        have h12 : d ^ 2 / 2 ≤ (1 - x - y) * (1 - x + y) := by
          dsimp [d]; nlinarith [hy.1, hy.2]
        have h34 : 1 ≤ (1 + x - y) * (1 + x + y) := by
          dsimp [d] at *; nlinarith [hx.1, hy.1, hy.2]
        nlinarith
      have hH_pow : (1 / 2 : ℝ) ^ m * d ^ (2 * m) ≤ motivicH (x, y) ^ m := by
        lift m to ℕ using hm with nm
        simp only [show 2 * (nm : ℤ) = ((2 * nm : ℕ) : ℤ) by omega, zpow_natCast]
        calc (1 / 2 : ℝ) ^ nm * d ^ (2 * nm) = ((1 / 2 : ℝ) * d ^ 2) ^ nm := by
              rw [mul_pow, ← pow_mul]
          _ ≤ motivicH (x, y) ^ nm := pow_le_pow_left₀ (by positivity) hH_ge nm
      have hG_pos : 0 < motivicG (x, y) := motivicG_pos hp_int
      have hG_le : motivicG (x, y) ≤ 2 * d := by
        rw [motivicG_def]; dsimp [d]; nlinarith [hx.1, hx.2, sq_nonneg y]
      have hG_pow : (2 : ℝ) ^ (-(k + 1)) * d ^ (-(k + 1)) ≤ motivicG (x, y) ^ (-(k + 1)) := by
        have hkpos : 0 ≤ k + 1 := by omega
        have hpow : motivicG (x, y) ^ (k + 1) ≤ (2 * d) ^ (k + 1) := by
          lift k + 1 to ℕ using hkpos with nk
          simpa only [zpow_natCast] using pow_le_pow_left₀ hG_pos.le hG_le nk
        rw [← mul_zpow, zpow_neg, zpow_neg]
        exact inv_anti₀ (zpow_pos hG_pos _) hpow
      have hd_pow : d ^ (-2 : ℤ) ≤ d ^ (2 * l + 2 * m - (k + 1)) :=
        zpow_ge_zpow_of_pos_of_le_one hd_pos (by linarith) (by omega)
      have hprod1 : (9 / 256 : ℝ) ^ l * d ^ (2 * l) * ((1 / 2 : ℝ) ^ m * d ^ (2 * m)) *
          ((2 : ℝ) ^ (-(k + 1)) * d ^ (-(k + 1))) ≤
          motivicF (x, y) ^ l * motivicH (x, y) ^ m * motivicG (x, y) ^ (-(k + 1)) := by
        have ha1 : 0 ≤ (9 / 256 : ℝ) ^ l * d ^ (2 * l) := by positivity
        have ha2 : 0 ≤ (1 / 2 : ℝ) ^ m * d ^ (2 * m) := by positivity
        have ha3 : 0 ≤ (2 : ℝ) ^ (-(k + 1)) * d ^ (-(k + 1)) := by positivity
        have hb1 : 0 ≤ motivicF (x, y) ^ l := zpow_nonneg motivicF_nonneg _
        have hb2 : 0 ≤ motivicH (x, y) ^ m := zpow_nonneg (motivicH_pos hp_int).le _
        exact mul_le_mul (mul_le_mul hF_pow hH_pow ha2 hb1) hG_pow ha3 (mul_nonneg hb1 hb2)
      have hcombine : (9 / 256 : ℝ) ^ l * d ^ (2 * l) * ((1 / 2 : ℝ) ^ m * d ^ (2 * m)) *
          ((2 : ℝ) ^ (-(k + 1)) * d ^ (-(k + 1))) = C * d ^ (2 * l + 2 * m - (k + 1)) := by
        dsimp [C]
        rw [show (2 * l + 2 * m - (k + 1) : ℤ) = 2 * l + 2 * m + (-(k + 1)) by ring,
          zpow_add₀ hd_pos.ne', zpow_add₀ hd_pos.ne']
        ring
      calc C * d ^ (-2 : ℤ) ≤ C * d ^ (2 * l + 2 * m - (k + 1)) := by gcongr
        _ = _ := hcombine.symm
        _ ≤ _ := hprod1
    have hge := setIntegral_ge_of_const_le_real measurableSet_Ioo (by simp [Real.volume_Ioo])
      hbound hslice.norm.integrableOn
    have hle := setIntegral_le_integral (s := S) hslice.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
    have hvol_real : volume.real S = d / 4 := by
      rw [Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
    have hcalc : C * d ^ (-2 : ℤ) * (d / 4) = (C / 4) * d⁻¹ := by
      rw [show (-2 : ℤ) = (-1 : ℤ) + (-1 : ℤ) by ring, zpow_add₀ hd_pos.ne', zpow_neg_one]
      field_simp
    rw [hvol_real, hcalc] at hge
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (inv_nonneg.2 hd_pos.le))]
    exact hge.trans hle
  have hinv_only : IntegrableOn (fun x : ℝ ↦ (1 - x)⁻¹) (Set.Ioo (3 / 4 : ℝ) 1) :=
    integrable_const_mul_iff_Ioo (by positivity) hint_inv
  have hrpow : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (-1 : ℝ)) (Set.Ioo (3 / 4 : ℝ) 1) :=
    hinv_only.congr_fun (fun x _ ↦ (Real.rpow_neg_one (1 - x)).symm) measurableSet_Ioo
  exact not_integrableOn_one_sub_rpow_of_le (by norm_num : (3 / 4 : ℝ) < 1) le_rfl hrpow

/-- Sharp convergence condition for the 3-parameter motivic family:
`f^l * h^m / g^(k + 1)` is integrable on `Δ` if and only if `0 ≤ l`, `0 ≤ m`, and
`k ≤ 2 * l + 2 * m`. -/
theorem integrableOn_origMotivicIntegrand_iff (l m k : ℤ) :
    IntegrableOn (origMotivicIntegrand l m k) motivicSimplex ↔
      0 ≤ l ∧ 0 ≤ m ∧ k ≤ 2 * l + 2 * m := by
  constructor
  · intro hint
    by_contra hneg
    by_cases hl : 0 ≤ l
    · by_cases hm : 0 ≤ m
      · exact not_integrableOn_origMotivicIntegrand_of_large_k hl hm (by omega) hint
      · exact not_integrableOn_origMotivicIntegrand_of_neg_m (by omega) hint
    · exact not_integrableOn_origMotivicIntegrand_of_neg_l (by omega) hint
  · rintro ⟨hl, hm, hk⟩
    rw [IntegrableOn, ← Measure.restrict_congr_set motivicSimplexInterior_ae_eq_motivicSimplex]
    refine integrableOn_mono_nonneg
      (integrableOn_inv_motivicG.mono_set motivicSimplexInterior_subset_motivicSimplex)
      (aestronglyMeasurable_origMotivicIntegrand l m k) ?_
    filter_upwards [ae_restrict_mem measurableSet_motivicSimplexInterior] with p hp
    refine ⟨origMotivicIntegrand_nonneg hp, ?_⟩
    have hGpos : 0 < motivicG p := motivicG_pos hp
    have hFG : motivicF p / motivicG p ^ 2 ≤ 1 := by
      have h4 := four_mul_motivicF_div_motivicG_sq_le_one hp
      have hFG0 : 0 ≤ motivicF p / motivicG p ^ 2 :=
        div_nonneg motivicF_nonneg (pow_nonneg hGpos.le 2)
      have h4_eq : 4 * motivicF p / motivicG p ^ 2 = 4 * (motivicF p / motivicG p ^ 2) := by ring
      linarith
    have hFG_pow : (motivicF p / motivicG p ^ 2) ^ l ≤ 1 :=
      zpow_le_one_of_pos_of_le_one_of_nonneg (div_pos (motivicF_pos hp) (pow_pos hGpos 2)) hFG hl
    have hHG_pow : (motivicH p / motivicG p ^ 2) ^ m ≤ 1 :=
      zpow_le_one_of_pos_of_le_one_of_nonneg (div_pos (motivicH_pos hp) (pow_pos hGpos 2))
        (motivicH_div_motivicG_sq_le_one hp) hm
    have hG_pow : motivicG p ^ (2 * l + 2 * m - k) ≤ 1 :=
      zpow_le_one_of_pos_of_le_one_of_nonneg hGpos motivicG_le_one (by omega)
    have hid : origMotivicIntegrand l m k p =
        (motivicF p / motivicG p ^ 2) ^ l * (motivicH p / motivicG p ^ 2) ^ m *
          motivicG p ^ (2 * l + 2 * m - k) * (motivicG p)⁻¹ := by
      rw [origMotivicIntegrand_def, div_zpow, div_zpow, ← zpow_natCast (motivicG p) 2,
        ← zpow_mul, ← zpow_mul]
      have hz : motivicG p ^ (-(2 * l)) * motivicG p ^ (-(2 * m)) *
          (motivicG p ^ (2 * l + 2 * m - k) * (motivicG p)⁻¹) =
          motivicG p ^ (-(k + 1)) := by
        rw [← zpow_neg_one (motivicG p), ← zpow_add₀ hGpos.ne', ← zpow_add₀ hGpos.ne',
          ← zpow_add₀ hGpos.ne']
        congr 1; ring
      calc motivicF p ^ l * motivicH p ^ m / motivicG p ^ (k + 1)
          = motivicF p ^ l * motivicH p ^ m * motivicG p ^ (-(k + 1)) := by
            rw [div_eq_mul_inv, zpow_neg]
        _ = motivicF p ^ l * motivicH p ^ m * (motivicG p ^ (-(2 * l)) *
              motivicG p ^ (-(2 * m)) * (motivicG p ^ (2 * l + 2 * m - k) *
              (motivicG p)⁻¹)) := by rw [hz]
        _ = (motivicF p ^ l / motivicG p ^ (2 * l)) * (motivicH p ^ m / motivicG p ^ (2 * m)) *
              motivicG p ^ (2 * l + 2 * m - k) * (motivicG p)⁻¹ := by
            rw [div_eq_mul_inv, div_eq_mul_inv, ← zpow_neg, ← zpow_neg]; ring
    rw [hid]
    have hp1 : 0 ≤ (motivicF p / motivicG p ^ 2) ^ l :=
      zpow_nonneg (div_nonneg motivicF_nonneg (pow_nonneg hGpos.le 2)) _
    have hp2 : 0 ≤ (motivicH p / motivicG p ^ 2) ^ m :=
      zpow_nonneg (div_nonneg (motivicH_pos hp).le (pow_nonneg hGpos.le 2)) _
    have hp3 : 0 ≤ motivicG p ^ (2 * l + 2 * m - k) := zpow_nonneg hGpos.le _
    have hle1 : (motivicF p / motivicG p ^ 2) ^ l * (motivicH p / motivicG p ^ 2) ^ m ≤ 1 := by
      nlinarith
    have hle2 : (motivicF p / motivicG p ^ 2) ^ l * (motivicH p / motivicG p ^ 2) ^ m *
        motivicG p ^ (2 * l + 2 * m - k) ≤ 1 := by nlinarith
    have hGinv0 : 0 ≤ (motivicG p)⁻¹ := inv_nonneg.2 hGpos.le
    calc (motivicF p / motivicG p ^ 2) ^ l * (motivicH p / motivicG p ^ 2) ^ m *
          motivicG p ^ (2 * l + 2 * m - k) * (motivicG p)⁻¹
        ≤ 1 * (motivicG p)⁻¹ := mul_le_mul_of_nonneg_right hle2 hGinv0
      _ = (motivicG p)⁻¹ := one_mul _

/-- The reparametrized motivic integrand `(4f/g^2)^s * (h/g^2)^m * f^n / g^ε`. -/
@[expose] noncomputable def motivicIntegrand (ε s m n : ℤ) (p : ℝ × ℝ) : ℝ :=
  (4 * motivicF p / motivicG p ^ 2) ^ s * (motivicH p / motivicG p ^ 2) ^ m *
    motivicF p ^ n / motivicG p ^ ε

/-- The reparametrized motivic integral `I_ε(s, m, n)`. -/
@[expose] noncomputable def motivicIntegral (ε s m n : ℤ) : ℝ :=
  ∫ p in motivicSimplex, motivicIntegrand ε s m n p

lemma motivicIntegrand_def (ε s m n : ℤ) (p : ℝ × ℝ) :
    motivicIntegrand ε s m n p =
      (4 * motivicF p / motivicG p ^ 2) ^ s * (motivicH p / motivicG p ^ 2) ^ m *
        motivicF p ^ n / motivicG p ^ ε := rfl

lemma motivicIntegral_def (ε s m n : ℤ) :
    motivicIntegral ε s m n = ∫ p in motivicSimplex, motivicIntegrand ε s m n p := rfl

lemma motivicIntegrand_eq_zpow_mul_origMotivicIntegrand (ε s m n : ℤ)
    {p : ℝ × ℝ} (hp : p ∈ motivicSimplexInterior) :
    motivicIntegrand ε s m n p =
      (4 : ℝ) ^ s * origMotivicIntegrand (s + n) m (2 * s + 2 * m + ε - 1) p := by
  have hF : motivicF p ≠ 0 := (motivicF_pos hp).ne'
  have hG : motivicG p ≠ 0 := (motivicG_pos hp).ne'
  rw [motivicIntegrand_def, origMotivicIntegrand_def, div_zpow, mul_zpow, div_zpow,
    ← zpow_natCast (motivicG p) 2, ← zpow_mul, ← zpow_mul]
  have hF_add : motivicF p ^ s * motivicF p ^ n = motivicF p ^ (s + n) :=
    (zpow_add₀ hF s n).symm
  have hG_exp : motivicG p ^ (2 * s) * motivicG p ^ (2 * m) * motivicG p ^ ε =
      motivicG p ^ (2 * s + 2 * m + ε - 1 + 1) := by
    rw [← zpow_add₀ hG, ← zpow_add₀ hG]; congr 1; ring
  calc (4 : ℝ) ^ s * motivicF p ^ s / motivicG p ^ (2 * s) *
        (motivicH p ^ m / motivicG p ^ (2 * m)) * motivicF p ^ n / motivicG p ^ ε
      = (4 : ℝ) ^ s * ((motivicF p ^ s * motivicF p ^ n) * motivicH p ^ m /
          (motivicG p ^ (2 * s) * motivicG p ^ (2 * m) * motivicG p ^ ε)) := by ring
    _ = (4 : ℝ) ^ s * (motivicF p ^ (s + n) * motivicH p ^ m /
          motivicG p ^ (2 * s + 2 * m + ε - 1 + 1)) := by rw [hF_add, hG_exp]

lemma motivicIntegral_eq_zpow_mul_origMotivicIntegral (ε s m n : ℤ) :
    motivicIntegral ε s m n =
      (4 : ℝ) ^ s * origMotivicIntegral (s + n) m (2 * s + 2 * m + ε - 1) := by
  rw [motivicIntegral_def, origMotivicIntegral_def, ← integral_const_mul,
    setIntegral_congr_set motivicSimplexInterior_ae_eq_motivicSimplex.symm,
    setIntegral_congr_set motivicSimplexInterior_ae_eq_motivicSimplex.symm]
  refine setIntegral_congr_fun measurableSet_motivicSimplexInterior fun p hp ↦ ?_
  exact motivicIntegrand_eq_zpow_mul_origMotivicIntegrand ε s m n hp

lemma motivicIntegral_eq_zpow_mul_integral (ε s m n : ℤ) :
    motivicIntegral ε s m n = (4 : ℝ) ^ s * ∫ p in motivicSimplex,
      motivicF p ^ (s + n) * motivicH p ^ m / motivicG p ^ (2 * s + 2 * m + ε) := by
  rw [motivicIntegral_eq_zpow_mul_origMotivicIntegral, origMotivicIntegral_def]
  congr 2; ext p; rw [origMotivicIntegrand_def, sub_add_cancel]

/-- Convergence criterion for the reparametrized motivic family `I_ε(s, m, n)`:
for `ε ∈ {0, 1}`, `motivicIntegrand ε s m n` is integrable on `Δ` iff `0 ≤ m`, `0 ≤ n`, and
`0 ≤ s + n`. -/
theorem integrableOn_motivicIntegrand_iff {ε : ℤ} (hε : ε = 0 ∨ ε = 1) (s m n : ℤ) :
    IntegrableOn (motivicIntegrand ε s m n) motivicSimplex ↔ 0 ≤ m ∧ 0 ≤ n ∧ 0 ≤ s + n := by
  have hcongr : IntegrableOn (motivicIntegrand ε s m n) motivicSimplex ↔
      IntegrableOn (fun p ↦ (4 : ℝ) ^ s *
        origMotivicIntegrand (s + n) m (2 * s + 2 * m + ε - 1) p) motivicSimplex := by
    rw [IntegrableOn, IntegrableOn,
      ← Measure.restrict_congr_set motivicSimplexInterior_ae_eq_motivicSimplex]
    refine integrableOn_congr_fun (fun p hp ↦ ?_) measurableSet_motivicSimplexInterior
    exact motivicIntegrand_eq_zpow_mul_origMotivicIntegrand ε s m n hp
  have hunit : IsUnit ((4 : ℝ) ^ s) := isUnit_iff_ne_zero.2 (zpow_ne_zero s (by norm_num))
  rw [hcongr, IntegrableOn, integrable_const_mul_iff hunit, ← IntegrableOn,
    integrableOn_origMotivicIntegrand_iff]
  rcases hε with rfl | rfl <;> omega

/-! ### Unit square -/

/-- The closed unit square `[0, 1]^2` in `ℝ × ℝ`. -/
@[expose] def unitSquare : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

/-- The open unit square `(0, 1)^2` in `ℝ × ℝ`. -/
@[expose] def unitSquareInterior : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1

lemma unitSquare_def : unitSquare = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := rfl

lemma unitSquareInterior_def :
    unitSquareInterior = Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := rfl

lemma measurableSet_unitSquare : MeasurableSet unitSquare :=
  measurableSet_Icc.prod measurableSet_Icc

lemma measurableSet_unitSquareInterior : MeasurableSet unitSquareInterior :=
  measurableSet_Ioo.prod measurableSet_Ioo

lemma unitSquareInterior_subset_unitSquare : unitSquareInterior ⊆ unitSquare :=
  Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self

lemma unitSquareInterior_ae_eq_unitSquare : unitSquareInterior =ᵐ[volume] unitSquare := by
  rw [unitSquareInterior_def, unitSquare_def, Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc

end Papers.arxiv_2609_26308
