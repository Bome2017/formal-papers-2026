module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Blecher, Ikhan Choi, "A solution
   to Haagerup's problem: Normality of weights is commutatively determined", arXiv:2610.35774,
   https://arxiv.org/abs/2610.35774. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_35774.Defs

import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection
import PaperLib.Analysis.VonNeumannAlgebra.Weights
import Mathlib.Analysis.CStarAlgebra.Commutative.PosPart
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass
import Papers.arxiv_2610_35774.CStarClosability

/-!
# Commutative Detection for Weights on $C^*$-Algebras and Spectral Recovery

This module proves the $C^*$-algebraic theorem (`Theorem: C*`) and its corollaries from Blecher
and Choi (*A solution to Haagerup's problem: Normality of weights is commutatively determined*,
`arXiv:2610.35774`):

* `Papers.«arxiv-2610.35774».weightGNSMap_closed_of_preservesCommutativeNormSums`: norm
  closedness of the semi-cyclic GNS map $\Lambda_\varphi$ when $\varphi$ preserves norm convergent
  positive sums on commutative $C^*$-subalgebras.
* `Papers.«arxiv-2610.35774».isNormLowerSemicontinuous_of_preservesCommutativeNormSums`:
  `(1) ⇒ (3)` of `Theorem: C*`.
* `Papers.«arxiv-2610.35774».theorem_cstar_tfae`: `Theorem: C*` establishing the equivalence of
  commutative norm positive-sum preservation, global norm positive-sum preservation, norm lower
  semicontinuity, and being a pointwise supremum of positive linear functionals.
* `Papers.«arxiv-2610.35774».cor_commutative_lsc`: $C^*$-algebraic Haagerup's second problem
  (`Corollary: cor:commutative-lsc`).
* `Papers.«arxiv-2610.35774».cor_spectral_recovery_lsc_cstar` and
  `Papers.«arxiv-2610.35774».cor_spectral_recovery_lsc_vna`: spectral truncation recovery and
  `(FS_c)` characterizations of norm lower semicontinuity (`Corollary: cor:spectral-recovery-lsc`).

## Source correspondence

* `cnw.tex` (`arXiv:2610.35774`):
  * Section 1 (`Theorem: C*`, lines 44–53): `theorem_cstar_tfae`.
  * Section 2 (lines 141–145, 205–289): `weightGNSMap_closed_of_preservesCommutativeNormSums`,
    `isNormLowerSemicontinuous_of_preservesCommutativeNormSums`.
  * Section 2 (`cor:commutative-lsc`, lines 290–292): `cor_commutative_lsc`.
  * Section 2 (`cor:spectral-recovery-lsc`, lines 296–351): `cor_spectral_recovery_lsc_cstar`,
    `cor_spectral_recovery_lsc_vna`.
-/

public section

universe u

open Filter Set Topology
open scoped ComplexOrder ComplexStarModule CStarAlgebra ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2610_35774

/-! ### Functional Calculus Intertwining and Weight GNS Helpers -/

section Helpers

private lemma pow_mul_star_self_mul {B : Type*} [Ring B] [StarRing B] (y : B) :
    ∀ k : ℕ, (y * star y) ^ k * y = y * (star y * y) ^ k
  | 0 => by simp
  | k + 1 => by
    calc (y * star y) ^ (k + 1) * y
        = (y * star y) ^ k * (y * star y) * y := by rw [pow_succ]
      _ = ((y * star y) ^ k * y) * (star y * y) := by simp only [mul_assoc]
      _ = y * ((star y * y) ^ k * (star y * y)) := by
          rw [pow_mul_star_self_mul y k, mul_assoc]
      _ = y * (star y * y) ^ (k + 1) := by rw [← pow_succ]

private lemma aeval_mul_star_self_mul {B : Type*} [Ring B] [StarRing B] [Algebra ℝ B]
    (y : B) (p : Polynomial ℝ) :
    Polynomial.aeval (y * star y) p * y = y * Polynomial.aeval (star y * y) p := by
  simp only [Polynomial.aeval_eq_sum_range, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_mul_assoc, pow_mul_star_self_mul y k, ← mul_smul_comm]

private lemma spectrum_mul_star_self_subset {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (y : B) :
    spectrum ℝ (y * star y) ⊆ Set.Icc 0 (‖y‖ ^ 2) := by
  intro t ht
  rcases subsingleton_or_nontrivial B with _ | _
  · exact False.elim (spectrum.notMem_iff.mpr ⟨⟨algebraMap ℝ B t - y * star y, 0,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩ ht)
  refine ⟨spectrum_nonneg_of_nonneg (mul_star_self_nonneg y) ht, ?_⟩
  have hn := (Real.le_norm_self t).trans (spectrum.norm_le_norm_of_mem ht)
  rwa [CStarRing.norm_self_mul_star, ← sq] at hn

private lemma spectrum_star_mul_self_subset {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (y : B) :
    spectrum ℝ (star y * y) ⊆ Set.Icc 0 (‖y‖ ^ 2) := by
  intro t ht
  rcases subsingleton_or_nontrivial B with _ | _
  · exact False.elim (spectrum.notMem_iff.mpr ⟨⟨algebraMap ℝ B t - star y * y, 0,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩ ht)
  refine ⟨spectrum_nonneg_of_nonneg (star_mul_self_nonneg y) ht, ?_⟩
  have hn := (Real.le_norm_self t).trans (spectrum.norm_le_norm_of_mem ht)
  rwa [CStarRing.norm_star_mul_self, ← sq] at hn

private lemma cfc_mul_star_self_mul {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (f : ℝ → ℝ) (hf : Continuous f) (y : B) :
    cfc f (y * star y) * y = y * cfc f (star y * y) := by
  rw [← sub_eq_zero, ← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
  rw [zero_add]
  let δ : ℝ := ε / (2 * (‖y‖ + 1))
  have hδ : 0 < δ := by positivity
  let fC : C(Set.Icc (0 : ℝ) (‖y‖ ^ 2), ℝ) := ⟨fun t ↦ f t.1, hf.comp continuous_subtype_val⟩
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 (‖y‖ ^ 2) fC δ hδ
  have hp_bd : ∀ t ∈ Set.Icc (0 : ℝ) (‖y‖ ^ 2), |f t - p.eval t| ≤ δ := fun t ht ↦ by
    have hlt := (ContinuousMap.norm_lt_iff _ hδ).mp hp ⟨t, ht⟩
    rw [ContinuousMap.sub_apply, Polynomial.toContinuousMapOn_apply] at hlt
    rw [abs_sub_comm]
    exact hlt.le
  have hL_sa : IsSelfAdjoint (y * star y) := (mul_star_self_nonneg y).isSelfAdjoint
  have hR_sa : IsSelfAdjoint (star y * y) := (star_mul_self_nonneg y).isSelfAdjoint
  have hnormL : ‖cfc f (y * star y) - cfc p.eval (y * star y)‖ ≤ δ := by
    rw [← cfc_sub f p.eval (y * star y) hf.continuousOn p.continuous.continuousOn]
    refine norm_cfc_le hδ.le fun t ht ↦ ?_
    simpa [Real.norm_eq_abs] using hp_bd t (spectrum_mul_star_self_subset y ht)
  have hnormR : ‖cfc p.eval (star y * y) - cfc f (star y * y)‖ ≤ δ := by
    rw [← cfc_sub p.eval f (star y * y) p.continuous.continuousOn hf.continuousOn]
    refine norm_cfc_le hδ.le fun t ht ↦ ?_
    simpa [Real.norm_eq_abs, abs_sub_comm] using hp_bd t (spectrum_star_mul_self_subset y ht)
  have hpoly : cfc p.eval (y * star y) * y = y * cfc p.eval (star y * y) := by
    rw [cfc_polynomial p (y * star y) hL_sa, cfc_polynomial p (star y * y) hR_sa]
    exact aeval_mul_star_self_mul y p
  calc
    ‖cfc f (y * star y) * y - y * cfc f (star y * y)‖
        = ‖(cfc f (y * star y) - cfc p.eval (y * star y)) * y +
            y * (cfc p.eval (star y * y) - cfc f (star y * y))‖ := by
          rw [sub_mul, mul_sub, hpoly]; abel_nf
    _ ≤ ‖(cfc f (y * star y) - cfc p.eval (y * star y)) * y‖ +
          ‖y * (cfc p.eval (star y * y) - cfc f (star y * y))‖ := norm_add_le _ _
    _ ≤ ‖cfc f (y * star y) - cfc p.eval (y * star y)‖ * ‖y‖ +
          ‖y‖ * ‖cfc p.eval (star y * y) - cfc f (star y * y)‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ δ * ‖y‖ + ‖y‖ * δ := by gcongr
    _ ≤ ε := by
        have hpos : ‖y‖ + 1 ≠ 0 := by positivity
        have h2 : δ * ‖y‖ + ‖y‖ * δ = ε * (‖y‖ / (‖y‖ + 1)) := by
          dsimp [δ]; field_simp [hpos]; ring
        rw [h2]
        exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).mpr (by linarith))

private lemma cfcₙ_mul_star_self_mul {A : Type*} [NonUnitalCStarAlgebra A]
    (f : ℝ → ℝ) (hf : Continuous f) (hf0 : f 0 = 0) (y : A) :
    cfcₙ f (y * star y) * y = y * cfcₙ f (star y * y) := by
  apply Unitization.inr_injective (R := ℂ)
  rw [Unitization.inr_mul, Unitization.inr_mul,
    Unitization.real_cfcₙ_eq_cfc_inr _ f hf0, Unitization.real_cfcₙ_eq_cfc_inr _ f hf0,
    Unitization.inr_mul, Unitization.inr_mul, Unitization.inr_star]
  exact cfc_mul_star_self_mul f hf (y : A⁺¹)

private lemma mem_weightLeftIdeal_of_mem_weightDomain {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {φ : A → ℝ≥0∞} (hφ : CStarAlgebra.IsWeight A φ)
    {x : A} (hx : x ∈ CStarAlgebra.weightDomain A φ hφ) :
    x ∈ CStarAlgebra.weightLeftIdeal A φ hφ := by
  have hle : (CStarAlgebra.weightDomain A φ hφ).toSubmodule ≤
      CStarAlgebra.weightLeftIdeal A φ hφ := by
    rw [CStarAlgebra.weightDomain_toSubmodule]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, b, ha, _, rfl⟩
    exact CStarAlgebra.mul_mem_weightLeftIdeal hφ (star b) ha
  exact hle hx

private lemma norm_weightGNSRep_apply_le {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : A → ℝ≥0∞} (hφ : CStarAlgebra.IsWeight A φ) (a : A)
    (ξ : CStarAlgebra.WeightGNSSpace A φ hφ) :
    ‖CStarAlgebra.weightGNSRep A φ hφ a ξ‖ ≤ ‖a‖ * ‖ξ‖ := by
  let π := CStarAlgebra.weightGNSRep A φ hφ
  let Λ := CStarAlgebra.weightGNSMap A φ hφ
  refine (CStarAlgebra.denseRange_weightGNSMap hφ).induction_on ξ
    (isClosed_le (π a).continuous.norm (continuous_const.mul continuous_norm)) fun x ↦ ?_
  rw [CStarAlgebra.weightGNSRep_apply_weightGNSMap,
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg a) (norm_nonneg _)), mul_pow,
    CStarAlgebra.norm_sq_weightGNSMap hφ, CStarAlgebra.norm_sq_weightGNSMap hφ]
  have hfin : ENNReal.ofReal (‖a‖ ^ 2) * φ (star x.1 * x.1) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (CStarAlgebra.mem_weightLeftIdeal_iff.mp x.2).ne
  have hto := ENNReal.toReal_mono hfin (CStarAlgebra.le_norm_sq_mul_weightLeftIdeal hφ a x.1)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at hto

private lemma norm_weightGNSMap_mul_le {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : A → ℝ≥0∞} (hφ : CStarAlgebra.IsWeight A φ) (b : A)
    (e : CStarAlgebra.weightLeftIdeal A φ hφ) :
    ‖CStarAlgebra.weightGNSMap A φ hφ ⟨b * e.1, CStarAlgebra.mul_mem_weightLeftIdeal hφ b e.2⟩‖ ≤
      ‖b‖ * ‖CStarAlgebra.weightGNSMap A φ hφ e‖ := by
  rw [← CStarAlgebra.weightGNSRep_apply_weightGNSMap hφ b e]
  exact norm_weightGNSRep_apply_le hφ b _

private lemma weightGNSRep_nonneg {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : A → ℝ≥0∞} (hφ : CStarAlgebra.IsWeight A φ)
    {a : A} (ha : 0 ≤ a) :
    0 ≤ CStarAlgebra.weightGNSRep A φ hφ a := by
  let π := CStarAlgebra.weightGNSRep A φ hφ
  have hsq : star (CFC.sqrt a) * CFC.sqrt a = a := by
    rw [(CFC.sqrt_nonneg a).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self a ha]
  rw [← hsq, map_mul, map_star]
  exact star_mul_self_nonneg _

private lemma starLift_weightGNSRep_nonneg {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : A → ℝ≥0∞} (hφ : CStarAlgebra.IsWeight A φ)
    {z : A⁺¹} (hz : 0 ≤ z) :
    0 ≤ Unitization.starLift (CStarAlgebra.weightGNSRep A φ hφ) z := by
  have hsq : star (CFC.sqrt z) * CFC.sqrt z = z := by
    rw [(CFC.sqrt_nonneg z).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self z hz]
  rw [← hsq, map_mul, map_star]
  exact star_mul_self_nonneg _

private lemma weightGNSRep_mono {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : A → ℝ≥0∞} (hφ : CStarAlgebra.IsWeight A φ)
    {a b : A} (hab : a ≤ b) :
    CStarAlgebra.weightGNSRep A φ hφ a ≤ CStarAlgebra.weightGNSRep A φ hφ b := by
  rw [← sub_nonneg, ← map_sub]
  exact weightGNSRep_nonneg hφ (sub_nonneg.mpr hab)

private lemma fFn_anti_delta {δ₁ δ₂ t : ℝ} (h1 : 0 < δ₁) (h12 : δ₁ ≤ δ₂) (ht : 0 ≤ t) :
    fFn δ₂ t ≤ fFn δ₁ t :=
  max_le_max_left 0 (min_le_min_right 1 (div_le_div_of_nonneg_left ht h1 h12))

end Helpers

/-! ### Closedness of $\Lambda_\varphi$ and $(1) \Rightarrow (3)$ in Theorem C* -/

section Closedness

open CStarAlgebra (weightLeftIdeal weightDomain weightGNSMap weightGNSRep WeightGNSSpace
  mem_weightLeftIdeal_iff norm_sq_weightGNSMap mem_weightDomain_of_nonneg_of_lt_top
  lt_top_of_mem_weightDomain_of_nonneg)

private lemma one_sub_fFn_sq_mul_le {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    (1 - fFn δ t) ^ 2 * t ≤ δ := by
  rcases le_total t δ with hle | hge
  · have h1 : (1 - fFn δ t) ^ 2 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr (fFn_le_one δ t))
      (sub_le_self 1 (fFn_nonneg δ t))
    exact (mul_le_of_le_one_left ht h1).trans hle
  · rw [fFn_eq_one hδ hge, sub_self, zero_pow two_ne_zero, zero_mul]
    exact hδ.le

private lemma exists_closed_step {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : A → ℝ≥0∞} (hφ : CStarAlgebra.IsWeight A φ)
    (hcomm : PreservesCommutativeNormSums A φ)
    {a : ℕ → A} (ha : ∀ m, a m ∈ weightLeftIdeal A φ hφ) {x : A} (ha_lim : Tendsto a atTop (𝓝 x))
    {ξ : WeightGNSSpace A φ hφ}
    (hξ_lim : Tendsto (fun m ↦ weightGNSMap A φ hφ ⟨a m, ha m⟩) atTop (𝓝 ξ))
    (n : ℕ) (hPrev ePrev : weightDomain A φ hφ) (he0 : 0 ≤ ePrev.1) (he1 : (ePrev.1 : A⁺¹) ≤ 1)
    (hhe : hPrev.1 * ePrev.1 = hPrev.1) :
    ∃ (hNext eNext : weightDomain A φ hφ),
      0 ≤ hNext.1 ∧ 0 ≤ eNext.1 ∧ (eNext.1 : A⁺¹) ≤ 1 ∧ hNext.1 * eNext.1 = hNext.1 ∧
        hPrev.1 * hNext.1 = hPrev.1 ∧
        ∃ hxh : x * hNext.1 ∈ weightLeftIdeal A φ hφ,
          ‖x - x * hNext.1‖ + ‖ξ - weightGNSMap A φ hφ ⟨x * hNext.1, hxh⟩‖ <
            (2 : ℝ)⁻¹ ^ (n + 1) := by
  let N := weightLeftIdeal A φ hφ
  let Mφ := weightDomain A φ hφ
  let Λ := weightGNSMap A φ hφ
  let π := weightGNSRep A φ hφ
  let π₁ := Unitization.starLift π
  have heN : ePrev.1 ∈ N := mem_weightLeftIdeal_of_mem_weightDomain hφ ePrev.2
  have hxeN : x * ePrev.1 ∈ N := CStarAlgebra.mul_mem_weightLeftIdeal hφ x heN
  let y : A := x - x * ePrev.1
  let η : WeightGNSSpace A φ hφ := ξ - Λ ⟨x * ePrev.1, hxeN⟩
  let b : ℕ → A := fun m ↦ a m - a m * ePrev.1
  have hb_mem (m : ℕ) : b m ∈ N :=
    N.sub_mem (ha m) (CStarAlgebra.mul_mem_weightLeftIdeal hφ (a m) heN)
  have hb_lim : Tendsto b atTop (𝓝 y) := by
    simpa [b, y] using ha_lim.sub (ha_lim.mul tendsto_const_nhds)
  have hΛb_lim : Tendsto (fun m ↦ Λ ⟨b m, hb_mem m⟩) atTop (𝓝 η) := by
    have hdiff_lim : Tendsto (fun m ↦ Λ ⟨a m, ha m⟩ - Λ ⟨x * ePrev.1, hxeN⟩ -
        Λ ⟨(a m - x) * ePrev.1, CStarAlgebra.mul_mem_weightLeftIdeal hφ (a m - x) heN⟩)
        atTop (𝓝 η) := by
      have h0 : Tendsto (fun m ↦ ‖Λ ⟨(a m - x) * ePrev.1,
          CStarAlgebra.mul_mem_weightLeftIdeal hφ (a m - x) heN⟩‖) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun m ↦ norm_weightGNSMap_mul_le hφ (a m - x) ⟨ePrev.1, heN⟩)
          (by
            simpa using Tendsto.mul_const (‖Λ ⟨ePrev.1, heN⟩‖)
              (tendsto_iff_norm_sub_tendsto_zero.mp ha_lim))
      simpa [η] using
        (hξ_lim.sub tendsto_const_nhds).sub (tendsto_zero_iff_norm_tendsto_zero.mpr h0)
    refine hdiff_lim.congr fun m ↦ ?_
    rw [← map_sub, ← map_sub]
    congr 1; ext; dsimp [b]; noncomm_ring
  let Mtop : VonNeumannAlgebra (WeightGNSSpace A φ hφ) := ⊤
  let δSeq : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ (k + 1)
  have hδSeq_pos (k : ℕ) : 0 < δSeq k := by positivity
  let fY : ℕ → A := fun k ↦ cfcₙ (fFn (δSeq k)) (y * star y)
  let P : ℕ → Mtop := fun k ↦ ⟨π (fY k), VonNeumannAlgebra.mem_top⟩
  have hP_nonneg (k : ℕ) : 0 ≤ P k := by
    change 0 ≤ π (fY k)
    exact weightGNSRep_nonneg hφ (cfcₙ_fFn_nonneg _ _)
  have hP_le_one (k : ℕ) : P k ≤ 1 := by
    change π (fY k) ≤ 1
    have hπ₁ : π (fY k) = π₁ (fY k : A⁺¹) :=
      (DFunLike.congr_fun (Unitization.starLift.left_inv π) (fY k)).symm
    rw [← sub_nonneg, ← map_one π₁, hπ₁, ← map_sub π₁]
    exact starLift_weightGNSRep_nonneg hφ (sub_nonneg.mpr (cfcₙ_fFn_le_one _ _))
  have hP_mono : Monotone P := fun k₁ k₂ hk ↦ by
    change π (fY k₁) ≤ π (fY k₂)
    refine weightGNSRep_mono hφ (cfcₙ_mono (fun t ht ↦ ?_) (continuous_fFn _).continuousOn
      (continuous_fFn _).continuousOn (fFn_zero _) (fFn_zero _))
    exact fFn_anti_delta (hδSeq_pos k₂) (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.add_le_add_right hk 1)) (quasispectrum_nonneg_of_nonneg _ (mul_star_self_nonneg y) t ht)
  have hP_sa (k : ℕ) : IsSelfAdjoint (P k) := by
    have h0 : (0 : WeightGNSSpace A φ hφ →L[ℂ] WeightGNSSpace A φ hφ) ≤ (P k : _ →L[ℂ] _) :=
      Subtype.coe_le_coe.mpr (hP_nonneg k)
    exact Subtype.ext (ContinuousLinearMap.nonneg_iff_isPositive.mp h0).isSelfAdjoint.star_eq
  obtain ⟨lam, hlam_lub, _⟩ := VonNeumannAlgebra.exists_isLUB_range_of_monotone P hP_sa hP_mono
    ⟨1, by rintro _ ⟨k, rfl⟩; exact hP_le_one k⟩
  have hP_sot : Tendsto (fun k ↦ (P k : WeightGNSSpace A φ hφ →L[ℂ] WeightGNSSpace A φ hφ) η)
      atTop (𝓝 ((lam : WeightGNSSpace A φ hφ →L[ℂ] WeightGNSSpace A φ hφ) η)) := by
    have hdir : DirectedOn (· ≤ ·) (Set.range P) := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact ⟨P (max i j), ⟨max i j, rfl⟩, hP_mono (le_max_left i j), hP_mono (le_max_right i j)⟩
    have hsot := VonNeumannAlgebra.tendsto_sot_of_isLUB_directedOn (Set.range_nonempty P)
      (by rintro _ ⟨k, rfl⟩; exact hP_sa k) hdir hlam_lub
    let _ : Nonempty ↥(Set.range P) := ⟨⟨P 0, 0, rfl⟩⟩
    let _ : IsDirected ↥(Set.range P) (· ≤ ·) := ⟨fun u v ↦ by
      obtain ⟨w, hw, hu, hv⟩ := hdir u.1 u.2 v.1 v.2
      exact ⟨⟨w, hw⟩, hu, hv⟩⟩
    have hidx : Tendsto (fun k : ℕ ↦ (⟨P k, k, rfl⟩ : ↥(Set.range P))) atTop atTop := by
      rw [tendsto_atTop_atTop]
      rintro ⟨_, k, rfl⟩
      exact ⟨k, fun j hkj ↦ hP_mono hkj⟩
    have hcomp := (PointwiseConvergenceCLM.isEmbedding_coeFn (RingHom.id ℂ)
      (WeightGNSSpace A φ hφ) (WeightGNSSpace A φ hφ)).tendsto_nhds_iff.mp (hsot.comp hidx)
    exact (tendsto_pi_nhds.mp hcomp) η
  have h_fy_y_lim : Tendsto (fun k ↦ ‖y - fY k * y‖) atTop (𝓝 0) := by
    have hbd (k : ℕ) : ‖y - fY k * y‖ ^ 2 ≤ δSeq k := by
      rw [← Unitization.norm_inr (𝕜 := ℂ), sq, ← CStarRing.norm_self_mul_star]
      have hid : ((y - fY k * y : A) : A⁺¹) * star ((y - fY k * y : A) : A⁺¹) =
          cfc (fun t : ℝ ↦ (1 - fFn (δSeq k) t) ^ 2 * t) ((y * star y : A) : A⁺¹) := by
        have h1 : ((y - fY k * y : A) : A⁺¹) =
            cfc (fun t : ℝ ↦ 1 - fFn (δSeq k) t) ((y * star y : A) : A⁺¹) * (y : A⁺¹) := by
          rw [Unitization.inr_sub, Unitization.inr_mul, Unitization.real_cfcₙ_eq_cfc_inr _ _
              (fFn_zero _), cfc_sub (fun _ ↦ (1 : ℝ)) (fFn (δSeq k)) _ continuousOn_const
              (continuous_fFn _).continuousOn, cfc_const_one ℝ _
              (Unitization.isSelfAdjoint_inr.mpr (mul_star_self_nonneg y).isSelfAdjoint)]
          noncomm_ring
        have hcs : Continuous (fun t : ℝ ↦ 1 - fFn (δSeq k) t) :=
          continuous_const.sub (continuous_fFn _)
        have hcfc_sa :
            IsSelfAdjoint (cfc (fun t : ℝ ↦ 1 - fFn (δSeq k) t) ((y * star y : A) : A⁺¹)) :=
          IsSelfAdjoint.cfc
        rw [h1, star_mul, hcfc_sa.star_eq, mul_assoc, ← mul_assoc (y : A⁺¹), ← Unitization.inr_star,
          ← Unitization.inr_mul, ← mul_assoc]
        nth_rw 2 [← cfc_id ℝ ((y * star y : A) : A⁺¹)
          (Unitization.isSelfAdjoint_inr.mpr (mul_star_self_nonneg y).isSelfAdjoint)]
        rw [← cfc_mul (fun t : ℝ ↦ 1 - fFn (δSeq k) t) id _ hcs.continuousOn continuousOn_id,
          ← cfc_mul (fun t : ℝ ↦ (1 - fFn (δSeq k) t) * id t)
            (fun t : ℝ ↦ 1 - fFn (δSeq k) t) _ (hcs.mul continuous_id).continuousOn
            hcs.continuousOn]
        refine cfc_congr fun t _ ↦ by dsimp; ring
      rw [hid]
      refine norm_cfc_le (hδSeq_pos k).le fun t ht ↦ ?_
      have ht_nn :=
        spectrum_nonneg_of_nonneg (Unitization.inr_nonneg _ (mul_star_self_nonneg y)) ht
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) ht_nn)]
      exact one_sub_fFn_sq_mul_le (hδSeq_pos k) ht_nn
    have hpow : Tendsto (fun k ↦ Real.sqrt (δSeq k)) atTop (𝓝 0) := by
      simpa [Function.comp_def, δSeq] using Real.continuous_sqrt.continuousAt.tendsto.comp
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).comp
          (tendsto_add_atTop_nat 1))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hpow
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (hbd k)
  have hsub_exist : ∀ k : ℕ, ∃ m : ℕ, ‖a m - x‖ < (2 : ℝ)⁻¹ ^ k ∧
      ‖Λ ⟨a m, ha m⟩ - ξ‖ < (2 : ℝ)⁻¹ ^ k := fun k ↦
    (((tendsto_iff_norm_sub_tendsto_zero.mp ha_lim).eventually
        (Iio_mem_nhds (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k))).and
      ((tendsto_iff_norm_sub_tendsto_zero.mp hξ_lim).eventually
        (Iio_mem_nhds (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k)))).exists
  choose mSeq hm_a hm_ξ using hsub_exist
  let d : ℕ → A := fun k ↦ (a (mSeq k) - x * ePrev.1) - fY k * (a (mSeq k) - x * ePrev.1)
  have hd_mem (k : ℕ) : d k ∈ N :=
    N.sub_mem (N.sub_mem (ha (mSeq k)) hxeN) (CStarAlgebra.mul_mem_weightLeftIdeal hφ _
      (N.sub_mem (ha (mSeq k)) hxeN))
  have hd_lim : Tendsto d atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd (k : ℕ) : ‖d k‖ ≤ (2 : ℝ)⁻¹ ^ k + ‖y - fY k * y‖ := by
      have hid : ((d k : A) : A⁺¹) = (1 - (fY k : A⁺¹)) * ((a (mSeq k) - x : A) : A⁺¹) +
          ((y - fY k * y : A) : A⁺¹) := by
        simp only [d, y, Unitization.inr_sub, Unitization.inr_mul]
        noncomm_ring
      have h1f_norm : ‖1 - (fY k : A⁺¹)‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _
        (sub_nonneg.mpr (cfcₙ_fFn_le_one _ _))).mpr
        (sub_le_self 1 (Unitization.inr_nonneg _ (cfcₙ_fFn_nonneg _ _)))
      rw [← Unitization.norm_inr (𝕜 := ℂ), hid]
      refine (norm_add_le _ _).trans (add_le_add ?_ (Unitization.norm_inr _).le)
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h1f_norm).trans
        (by rw [Unitization.norm_inr]; exact (hm_a k).le))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).add h_fy_y_lim
  have hΛd_lim : Tendsto (fun k ↦ Λ ⟨d k, hd_mem k⟩) atTop
      (𝓝 (η - (lam : WeightGNSSpace A φ hφ →L[ℂ] WeightGNSSpace A φ hφ) η)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbd (k : ℕ) : ‖Λ ⟨d k, hd_mem k⟩ -
        (η - (lam : WeightGNSSpace A φ hφ →L[ℂ] WeightGNSSpace A φ hφ) η)‖ ≤
        (2 : ℝ)⁻¹ ^ k + ‖(P k : WeightGNSSpace A φ hφ →L[ℂ] WeightGNSSpace A φ hφ) η -
          (lam : WeightGNSSpace A φ hφ →L[ℂ] WeightGNSSpace A φ hφ) η‖ := by
      let Pk : WeightGNSSpace A φ hφ →L[ℂ] WeightGNSSpace A φ hφ := P k
      let lamOp : WeightGNSSpace A φ hφ →L[ℂ] WeightGNSSpace A φ hφ := lam
      have hΛd : Λ ⟨d k, hd_mem k⟩ =
          (1 - Pk) (Λ ⟨a (mSeq k), ha (mSeq k)⟩ - ξ) + (η - Pk η) := by
        let u : N := ⟨a (mSeq k) - x * ePrev.1, N.sub_mem (ha (mSeq k)) hxeN⟩
        have hid : Λ ⟨d k, hd_mem k⟩ = Λ u - Pk (Λ u) := by
          dsimp [Pk, P]
          have hd_eq : (⟨d k, hd_mem k⟩ : N) =
              u - ⟨fY k * u.1, CStarAlgebra.mul_mem_weightLeftIdeal hφ (fY k) u.2⟩ := rfl
          rw [hd_eq, map_sub]
          congr 1
          exact (CStarAlgebra.weightGNSRep_apply_weightGNSMap hφ (fY k) u).symm
        have hΛsub : Λ u = (Λ ⟨a (mSeq k), ha (mSeq k)⟩ - ξ) + η := by
          rw [show u = ⟨a (mSeq k), ha (mSeq k)⟩ - ⟨x * ePrev.1, hxeN⟩ from rfl, map_sub]
          dsimp [η]; abel
        rw [hid, hΛsub, map_add Pk, sub_apply, one_apply_eq_self]
        abel
      have h1P_norm : ‖1 - Pk‖ ≤ 1 :=
        (CStarAlgebra.norm_le_one_iff_of_nonneg _ (sub_nonneg.mpr
          (Subtype.coe_le_coe.mpr (hP_le_one k)))).mpr
          (sub_le_self 1 (Subtype.coe_le_coe.mpr (hP_nonneg k)))
      have hid2 : Λ ⟨d k, hd_mem k⟩ - (η - lamOp η) =
          (1 - Pk) (Λ ⟨a (mSeq k), ha (mSeq k)⟩ - ξ) + (lamOp η - Pk η) := by
        rw [hΛd]; abel
      rw [hid2]
      refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_sub_rev]))
      exact ((1 - Pk).le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) h1P_norm).trans (hm_ξ k).le)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).add (tendsto_iff_norm_sub_tendsto_zero.mp hP_sot)
  have hlam_η : (lam : WeightGNSSpace A φ hφ →L[ℂ] WeightGNSSpace A φ hφ) η = η := by
    have h0 := weightGNSMap_closable_of_preservesCommutativeNormSums hφ hcomm hd_mem hd_lim hΛd_lim
    exact (sub_eq_zero.mp h0).symm
  rw [hlam_η] at hP_sot
  let ε : ℝ := (6 + 2 * ‖Λ ⟨ePrev.1, heN⟩‖)⁻¹ * (2 : ℝ)⁻¹ ^ (n + 1)
  have hden_pos : 0 < 6 + 2 * ‖Λ ⟨ePrev.1, heN⟩‖ := by positivity
  have hε : 0 < ε := mul_pos (inv_pos.mpr hden_pos) (by positivity)
  obtain ⟨k₁, hk₁_y, hk₁_η⟩ :=
    ((h_fy_y_lim.eventually (Iio_mem_nhds hε)).and
      ((tendsto_iff_norm_sub_tendsto_zero.mp hP_sot).eventually (Iio_mem_nhds hε))).exists
  let δ₁ : ℝ := δSeq k₁
  have hδ₁ : 0 < δ₁ := hδSeq_pos k₁
  let w0 : A := fY k₁
  let w_inr : ℕ → A⁺¹ := fun m ↦
    (y : A⁺¹) * cfc (graveFFn δ₁) (star (b m : A⁺¹) * (b m : A⁺¹)) * (star (b m) : A⁺¹)
  have hw_fst (m : ℕ) : (w_inr m).fst = 0 := by simp [w_inr]
  let wA : ℕ → A := fun m ↦ (w_inr m).snd
  have hwA_inr (m : ℕ) : (wA m : A⁺¹) = w_inr m :=
    Unitization.ext (by simp [hw_fst m]) rfl
  have hw0_inr : (w0 : A⁺¹) =
      (y : A⁺¹) * cfc (graveFFn δ₁) (star (y : A⁺¹) * (y : A⁺¹)) * (star y : A⁺¹) := by
    have hmul := cfc_mul_star_self_mul (graveFFn δ₁) (continuous_graveFFn hδ₁) (y : A⁺¹)
    rw [← hmul, mul_assoc, ← Unitization.inr_star, ← Unitization.inr_mul]
    have hsa : IsSelfAdjoint ((y * star y : A) : A⁺¹) :=
      Unitization.isSelfAdjoint_inr.mpr (mul_star_self_nonneg y).isSelfAdjoint
    nth_rw 2 [← cfc_id ℝ ((y * star y : A) : A⁺¹) hsa]
    rw [(cfc_commute_cfc (graveFFn δ₁) id ((y * star y : A) : A⁺¹)).eq, cfc_id ℝ _ hsa]
    exact (inr_mul_cfc_graveFFn (mul_star_self_nonneg y) hδ₁).symm
  have hwA_lim : Tendsto wA atTop (𝓝 w0) := by
    have hbd_spec : ∀ᶠ m in atTop,
        spectrum ℝ (star (b m : A⁺¹) * (b m : A⁺¹)) ⊆ Set.Icc 0 ((‖y‖ + 1) ^ 2) := by
      filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hb_lim).eventually
        (Iio_mem_nhds zero_lt_one)] with m hm
      have hbn : ‖(b m : A⁺¹)‖ ≤ ‖y‖ + 1 := by
        rw [Unitization.norm_inr]
        linarith [norm_sub_norm_le (b m) y]
      exact (spectrum_star_mul_self_subset (b m : A⁺¹)).trans
        (Set.Icc_subset_Icc_right (pow_le_pow_left₀ (norm_nonneg _) hbn 2))
    have hbi : Tendsto (fun m ↦ (b m : A⁺¹)) atTop (𝓝 (y : A⁺¹)) :=
      Unitization.isometry_inr.continuous.continuousAt.tendsto.comp hb_lim
    have hbm_sq : Tendsto (fun m ↦ star (b m : A⁺¹) * (b m : A⁺¹)) atTop
        (𝓝 (star (y : A⁺¹) * (y : A⁺¹))) := hbi.star.mul hbi
    have hcfc_lim : Tendsto (fun m ↦ cfc (graveFFn δ₁) (star (b m : A⁺¹) * (b m : A⁺¹))) atTop
        (𝓝 (cfc (graveFFn δ₁) (star (y : A⁺¹) * (y : A⁺¹)))) :=
      Filter.Tendsto.cfc isCompact_Icc (graveFFn δ₁) hbm_sq hbd_spec
        (Eventually.of_forall fun _ ↦ (star_mul_self_nonneg _).isSelfAdjoint)
        ((spectrum_star_mul_self_subset (y : A⁺¹)).trans
          (Set.Icc_subset_Icc_right (pow_le_pow_left₀ (norm_nonneg _)
            (by rw [Unitization.norm_inr]; linarith) 2)))
        (star_mul_self_nonneg _).isSelfAdjoint (continuous_graveFFn hδ₁).continuousOn
    have hw_lim : Tendsto w_inr atTop (𝓝 (w0 : A⁺¹)) := by
      rw [hw0_inr]
      have hbi_star : Tendsto (fun m ↦ (star (b m) : A⁺¹)) atTop (𝓝 (star y : A⁺¹)) := by
        simpa only [Unitization.inr_star] using hbi.star
      exact (tendsto_const_nhds.mul hcfc_lim).mul hbi_star
    rw [tendsto_iff_norm_sub_tendsto_zero] at hw_lim ⊢
    refine hw_lim.congr fun m ↦ ?_
    rw [← Unitization.norm_inr (𝕜 := ℂ) (wA m - w0), Unitization.inr_sub, hwA_inr m]
  have hf_lim : Tendsto (fun m ↦ cfcₙ (fFn δ₁) (star (b m) * b m)) atTop
      (𝓝 (cfcₙ (fFn δ₁) (star y * y))) := by
    have hbm_sq : Tendsto (fun m ↦ star (b m) * b m) atTop (𝓝 (star y * y)) :=
      hb_lim.star.mul hb_lim
    have hbd_q : ∀ᶠ m in atTop,
        quasispectrum ℝ (star (b m) * b m) ⊆ Set.Icc 0 ((‖y‖ + 1) ^ 2) := by
      filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hb_lim).eventually
        (Iio_mem_nhds zero_lt_one)] with m hm
      intro t ht
      rw [Unitization.quasispectrum_eq_spectrum_inr' ℝ ℂ, Unitization.inr_mul,
        Unitization.inr_star] at ht
      have hbn : ‖(b m : A⁺¹)‖ ≤ ‖y‖ + 1 := by
        rw [Unitization.norm_inr]; linarith [norm_sub_norm_le (b m) y]
      exact ((spectrum_star_mul_self_subset (b m : A⁺¹)).trans
        (Set.Icc_subset_Icc_right (pow_le_pow_left₀ (norm_nonneg _) hbn 2))) ht
    refine Filter.Tendsto.cfcₙ isCompact_Icc (fFn δ₁) hbm_sq hbd_q
      (Eventually.of_forall fun _ ↦ (star_mul_self_nonneg _).isSelfAdjoint) (fun t ht ↦ ?_)
      (star_mul_self_nonneg _).isSelfAdjoint (continuous_fFn δ₁).continuousOn (fFn_zero δ₁)
    rw [Unitization.quasispectrum_eq_spectrum_inr' ℝ ℂ, Unitization.inr_mul,
      Unitization.inr_star] at ht
    exact ((spectrum_star_mul_self_subset (y : A⁺¹)).trans
      (Set.Icc_subset_Icc_right (pow_le_pow_left₀ (norm_nonneg _)
        (by rw [Unitization.norm_inr]; linarith) 2))) ht
  have hwb_eq (m : ℕ) : wA m * b m = y * cfcₙ (fFn δ₁) (star (b m) * b m) := by
    apply Unitization.inr_injective (R := ℂ)
    rw [Unitization.inr_mul, hwA_inr m, Unitization.inr_mul, mul_assoc, mul_assoc]
    congr 1
    rw [← Unitization.inr_star, ← Unitization.inr_mul]
    have hsa : IsSelfAdjoint ((star (b m) * b m : A) : A⁺¹) :=
      Unitization.isSelfAdjoint_inr.mpr (star_mul_self_nonneg (b m)).isSelfAdjoint
    nth_rw 2 [← cfc_id ℝ ((star (b m) * b m : A) : A⁺¹) hsa]
    rw [(cfc_commute_cfc (graveFFn δ₁) id ((star (b m) * b m : A) : A⁺¹)).eq, cfc_id ℝ _ hsa]
    exact inr_mul_cfc_graveFFn (star_mul_self_nonneg _) hδ₁
  have hyf_lim : Tendsto (fun m ↦ ‖y - y * cfcₙ (fFn δ₁) (star (b m) * b m)‖) atTop
      (𝓝 ‖y - w0 * y‖) := by
    have ht :=
      ((tendsto_const_nhds (x := y)).sub ((tendsto_const_nhds (x := y)).mul hf_lim)).norm
    have heq : y * cfcₙ (fFn δ₁) (star y * y) = w0 * y :=
      (cfcₙ_mul_star_self_mul (fFn δ₁) (continuous_fFn δ₁) (fFn_zero δ₁) y).symm
    rwa [heq] at ht
  have hΛ_lim : Tendsto (fun m ↦ ‖η - π (wA m) (Λ ⟨b m, hb_mem m⟩)‖) atTop
      (𝓝 ‖η - π w0 η‖) := by
    have h1 : Tendsto (fun m ↦ π (wA m) (Λ ⟨b m, hb_mem m⟩) - π w0 η) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbd (m : ℕ) : ‖π (wA m) (Λ ⟨b m, hb_mem m⟩) - π w0 η‖ ≤
          ‖wA m‖ * ‖Λ ⟨b m, hb_mem m⟩ - η‖ + ‖wA m - w0‖ * ‖η‖ := by
        rw [show π (wA m) (Λ ⟨b m, hb_mem m⟩) - π w0 η =
            π (wA m) (Λ ⟨b m, hb_mem m⟩ - η) + π (wA m - w0) η by
          rw [map_sub (π (wA m)), map_sub π, sub_apply]; abel]
        exact (norm_add_le _ _).trans
          (add_le_add (norm_weightGNSRep_apply_le hφ _ _) (norm_weightGNSRep_apply_le hφ _ _))
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_
      have hnorm_w : Tendsto (fun m ↦ ‖wA m‖) atTop (𝓝 ‖w0‖) := hwA_lim.norm
      have hdiff_w : Tendsto (fun m ↦ ‖wA m - w0‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hwA_lim
      have hdiff_Λ : Tendsto (fun m ↦ ‖Λ ⟨b m, hb_mem m⟩ - η‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hΛb_lim
      simpa using (hnorm_w.mul hdiff_Λ).add (hdiff_w.mul tendsto_const_nhds)
    have h2 : Tendsto (fun m ↦ η - π (wA m) (Λ ⟨b m, hb_mem m⟩)) atTop (𝓝 (η - π w0 η)) := by
      simpa using (tendsto_const_nhds.sub (h1.add tendsto_const_nhds)).congr fun m ↦ by abel
    exact h2.norm
  have hk₁_y' : ‖y - w0 * y‖ < 2 * ε := by linarith
  have hk₁_η' : ‖η - π w0 η‖ < 2 * ε := by
    rw [norm_sub_rev] at hk₁_η; exact hk₁_η.trans (by linarith)
  obtain ⟨m, hm1, hm2⟩ :=
    ((hyf_lim.eventually (gt_mem_nhds hk₁_y')).and
      (hΛ_lim.eventually (gt_mem_nhds hk₁_η'))).exists
  let fNext : A := cfcₙ (fFn δ₁) (star (b m) * b m)
  have hfNext_0 : 0 ≤ fNext := cfcₙ_fFn_nonneg δ₁ _
  have hfNext_1 : (fNext : A⁺¹) ≤ 1 := cfcₙ_fFn_le_one δ₁ _
  have hfNext_mem : fNext ∈ Mφ := mem_weightDomain_of_nonneg_of_lt_top hφ hfNext_0 <| by
    have hle := cfcₙ_fFn_le_inv_smul hδ₁ (star_mul_self_nonneg (b m))
    exact (hφ.mono hfNext_0 hle).trans_lt ((hφ.smul_real (inv_nonneg.mpr hδ₁.le)
      (star_mul_self_nonneg (b m))).symm ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (mem_weightLeftIdeal_iff.mp (hb_mem m)))
  have hyf_mem : y * fNext ∈ N := by
    rw [← hwb_eq m]
    exact CStarAlgebra.mul_mem_weightLeftIdeal hφ (wA m) (hb_mem m)
  have hΛ_yf : Λ ⟨y * fNext, hyf_mem⟩ = π (wA m) (Λ ⟨b m, hb_mem m⟩) := by
    have h1 : (⟨y * fNext, hyf_mem⟩ : N) =
        ⟨wA m * b m, CStarAlgebra.mul_mem_weightLeftIdeal hφ (wA m) (hb_mem m)⟩ :=
      Subtype.ext (hwb_eq m).symm
    rw [h1]
    exact (CStarAlgebra.weightGNSRep_apply_weightGNSMap hφ (wA m) ⟨b m, hb_mem m⟩).symm
  rw [← hΛ_yf] at hm2
  let gNext : A := (2 : ℂ) • ePrev.1 + fNext - ePrev.1 * ePrev.1 - ePrev.1 * fNext -
    fNext * ePrev.1 + ePrev.1 * fNext * ePrev.1
  have hgNext_mem : gNext ∈ Mφ := by
    refine Mφ.add_mem (Mφ.sub_mem (Mφ.sub_mem (Mφ.sub_mem (Mφ.add_mem (Mφ.smul_mem 2 ePrev.2)
      hfNext_mem) (Mφ.mul_mem ePrev.2 ePrev.2)) (Mφ.mul_mem ePrev.2 hfNext_mem))
      (Mφ.mul_mem hfNext_mem ePrev.2)) (Mφ.mul_mem (Mφ.mul_mem ePrev.2 hfNext_mem) ePrev.2)
  have hgNext_inr : (gNext : A⁺¹) = 1 - (1 - (ePrev.1 : A⁺¹)) * (1 - (fNext : A⁺¹)) *
      (1 - (ePrev.1 : A⁺¹)) := by
    simp only [gNext, Unitization.inr_add, Unitization.inr_sub, Unitization.inr_mul, two_smul]
    noncomm_ring
  have h1e_sa : IsSelfAdjoint (1 - (ePrev.1 : A⁺¹)) :=
    (IsSelfAdjoint.one A⁺¹).sub (Unitization.isSelfAdjoint_inr.mpr he0.isSelfAdjoint)
  have hgNext_0 : 0 ≤ gNext := by
    rw [← Unitization.inr_le_inr_iff, Unitization.inr_zero, hgNext_inr, sub_nonneg]
    have hle_sq : (1 - (ePrev.1 : A⁺¹)) * (1 - (fNext : A⁺¹)) * (1 - (ePrev.1 : A⁺¹)) ≤
        (1 - (ePrev.1 : A⁺¹)) * 1 * (1 - (ePrev.1 : A⁺¹)) :=
      h1e_sa.conjugate_le_conjugate (sub_le_self 1 (Unitization.inr_nonneg fNext hfNext_0))
    have hsq_1 : (1 - (ePrev.1 : A⁺¹)) * 1 * (1 - (ePrev.1 : A⁺¹)) ≤ 1 := by
      rw [mul_one, ← sub_nonneg]
      have hid : (1 : A⁺¹) - (1 - (ePrev.1 : A⁺¹)) * (1 - (ePrev.1 : A⁺¹)) =
          (ePrev.1 : A⁺¹) * (1 + (1 - (ePrev.1 : A⁺¹))) := by noncomm_ring
      rw [hid]
      refine (Commute.add_right (Commute.one_right _)
        ((Commute.one_right _).sub_right (Commute.refl _))).mul_nonneg
        (Unitization.inr_nonneg _ he0) (add_nonneg zero_le_one (sub_nonneg.mpr he1))
    exact hle_sq.trans hsq_1
  have hgNext_1 : (gNext : A⁺¹) ≤ 1 := by
    rw [hgNext_inr, sub_le_self_iff]
    simpa [h1e_sa.star_eq] using
      star_left_conjugate_nonneg (sub_nonneg.mpr hfNext_1) (1 - (ePrev.1 : A⁺¹))
  have hgNext_N : gNext ∈ N := mem_weightLeftIdeal_of_mem_weightDomain hφ hgNext_mem
  have hxg_N : x * gNext ∈ N := CStarAlgebra.mul_mem_weightLeftIdeal hφ x hgNext_N
  have h_h_g : hPrev.1 * gNext = hPrev.1 := by
    apply Unitization.inr_injective (R := ℂ)
    have h0 : (hPrev.1 : A⁺¹) * (1 - (ePrev.1 : A⁺¹)) = 0 := by
      rw [mul_sub, mul_one, ← Unitization.inr_mul, hhe, sub_self]
    rw [Unitization.inr_mul, hgNext_inr, mul_sub, mul_one]
    simp only [← mul_assoc, h0, zero_mul, sub_zero]
  have hxg_norm : ‖x - x * gNext‖ < 2 * ε := by
    have hid :
        ((x - x * gNext : A) : A⁺¹) = ((y - y * fNext : A) : A⁺¹) * (1 - (ePrev.1 : A⁺¹)) := by
      rw [Unitization.inr_sub, Unitization.inr_mul, hgNext_inr]
      simp only [y, Unitization.inr_sub, Unitization.inr_mul]
      noncomm_ring
    have h1e_norm : ‖1 - (ePrev.1 : A⁺¹)‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _
      (sub_nonneg.mpr he1)).mpr (sub_le_self 1 (Unitization.inr_nonneg _ he0))
    rw [← Unitization.norm_inr (𝕜 := ℂ), hid]
    exact (norm_mul_le _ _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) h1e_norm).trans_lt
      (by rwa [Unitization.norm_inr]))
  have hΛxg_norm : ‖ξ - Λ ⟨x * gNext, hxg_N⟩‖ < 2 * ε * (1 + ‖Λ ⟨ePrev.1, heN⟩‖) := by
    have hsub_eq : x * gNext - x * ePrev.1 = y * fNext + (y - y * fNext) * ePrev.1 := by
      apply Unitization.inr_injective (R := ℂ)
      simp only [y, Unitization.inr_add, Unitization.inr_sub, Unitization.inr_mul, hgNext_inr]
      noncomm_ring
    let d1 : N := ⟨(y - y * fNext) * ePrev.1, CStarAlgebra.mul_mem_weightLeftIdeal hφ _ heN⟩
    have hΛ_eq : ξ - Λ ⟨x * gNext, hxg_N⟩ = (η - Λ ⟨y * fNext, hyf_mem⟩) - Λ d1 := by
      have h1 : Λ ⟨x * gNext, hxg_N⟩ - Λ ⟨x * ePrev.1, hxeN⟩ =
          Λ ⟨y * fNext, hyf_mem⟩ + Λ d1 := by
        rw [← map_sub, ← map_add]
        congr 1
        exact Subtype.ext hsub_eq
      dsimp [η]
      rw [eq_add_of_sub_eq h1]
      abel
    have hd1_norm : ‖Λ d1‖ ≤ ‖y - y * fNext‖ * ‖Λ ⟨ePrev.1, heN⟩‖ :=
      norm_weightGNSMap_mul_le hφ (y - y * fNext) ⟨ePrev.1, heN⟩
    calc
      ‖ξ - Λ ⟨x * gNext, hxg_N⟩‖ ≤ ‖η - Λ ⟨y * fNext, hyf_mem⟩‖ + ‖Λ d1‖ := by
          rw [hΛ_eq]; exact norm_sub_le _ _
      _ < 2 * ε + 2 * ε * ‖Λ ⟨ePrev.1, heN⟩‖ := by
          have := mul_le_mul_of_nonneg_right hm1.le (norm_nonneg (Λ ⟨ePrev.1, heN⟩))
          linarith
      _ = 2 * ε * (1 + ‖Λ ⟨ePrev.1, heN⟩‖) := by ring
  have hlim_g : Tendsto (fun k ↦ δSeq k * ‖x‖ + Real.sqrt (δSeq k * (φ gNext).toReal) * ‖x‖)
      atTop (𝓝 0) := by
    have hδ0 : Tendsto δSeq atTop (𝓝 0) := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, mul_zero, zero_mul, add_zero, Real.sqrt_zero] using
      (hδ0.mul tendsto_const_nhds).add
        ((Real.continuous_sqrt.continuousAt.tendsto.comp
          (hδ0.mul tendsto_const_nhds)).mul tendsto_const_nhds)
  obtain ⟨k₂, hk₂⟩ := (hlim_g.eventually (Iio_mem_nhds hε)).exists
  let δ₂ : ℝ := δSeq k₂
  have hδ₂_pos : 0 < δ₂ := hδSeq_pos k₂
  have hδ₂_lt : δ₂ < 1 := by
    calc
      δ₂ = (2 : ℝ)⁻¹ ^ (k₂ + 1) := rfl
      _ ≤ (2 : ℝ)⁻¹ ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ < 1 := by norm_num
  let hNext : A := cfcₙ (hFn δ₂) gNext
  let eNext : A := cfcₙ (fFn δ₂) gNext
  have hhNext_0 : 0 ≤ hNext := cfcₙ_hFn_nonneg δ₂ gNext
  have heNext_0 : 0 ≤ eNext := cfcₙ_fFn_nonneg δ₂ gNext
  have heNext_1 : (eNext : A⁺¹) ≤ 1 := cfcₙ_fFn_le_one δ₂ gNext
  have hsub_bds := sub_cfcₙ_hFn_bounds hgNext_0 hgNext_1 hδ₂_pos.le hδ₂_lt
  have hφ_g_fin : φ gNext < ⊤ := lt_top_of_mem_weightDomain_of_nonneg hφ hgNext_mem hgNext_0
  have hhNext_mem : hNext ∈ Mφ := mem_weightDomain_of_nonneg_of_lt_top hφ hhNext_0
    ((hφ.mono hhNext_0 (sub_nonneg.mp hsub_bds.1)).trans_lt hφ_g_fin)
  have heNext_mem : eNext ∈ Mφ := mem_weightDomain_of_nonneg_of_lt_top hφ heNext_0
    ((hφ.mono heNext_0 (cfcₙ_fFn_le_inv_smul hδ₂_pos hgNext_0)).trans_lt
      ((hφ.smul_real (inv_nonneg.mpr hδ₂_pos.le) hgNext_0).symm ▸
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ_g_fin))
  have hhNext_N : hNext ∈ N := mem_weightLeftIdeal_of_mem_weightDomain hφ hhNext_mem
  have hxh : x * hNext ∈ N := CStarAlgebra.mul_mem_weightLeftIdeal hφ x hhNext_N
  have hnorm_xh : ‖x * gNext - x * hNext‖ ≤ δ₂ * ‖x‖ := by
    have hn : ‖gNext - hNext‖ ≤ δ₂ := by
      rw [← Unitization.norm_inr (𝕜 := ℂ),
        CStarAlgebra.norm_le_iff_le_algebraMap _ hδ₂_pos.le (Unitization.inr_nonneg _ hsub_bds.1)]
      exact hsub_bds.2.1
    calc
      ‖x * gNext - x * hNext‖ = ‖x * (gNext - hNext)‖ := by rw [← mul_sub]
      _ ≤ ‖x‖ * ‖gNext - hNext‖ := norm_mul_le _ _
      _ ≤ ‖x‖ * δ₂ := mul_le_mul_of_nonneg_left hn (norm_nonneg x)
      _ = δ₂ * ‖x‖ := mul_comm _ _
  have hΛ_xh : ‖Λ ⟨x * gNext, hxg_N⟩ - Λ ⟨x * hNext, hxh⟩‖ ≤
      Real.sqrt (δ₂ * (φ gNext).toReal) * ‖x‖ := by
    rw [← map_sub, show (⟨x * gNext, hxg_N⟩ : N) - ⟨x * hNext, hxh⟩ =
      ⟨x * (gNext - hNext), CStarAlgebra.mul_mem_weightLeftIdeal hφ x (N.sub_mem hgNext_N hhNext_N)⟩
      from Subtype.ext (mul_sub _ _ _).symm]
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)), mul_pow,
      Real.sq_sqrt (mul_nonneg hδ₂_pos.le ENNReal.toReal_nonneg),
      CStarAlgebra.norm_sq_weightGNSMap hφ]
    have hφ_sub : φ (star (gNext - hNext) * (gNext - hNext)) ≤ ENNReal.ofReal δ₂ * φ gNext := by
      have hnn : 0 ≤ (gNext - hNext) * (gNext - hNext) := by
        have h0 := star_mul_self_nonneg (gNext - hNext)
        rwa [hsub_bds.1.isSelfAdjoint.star_eq] at h0
      rw [hsub_bds.1.isSelfAdjoint.star_eq, ← hφ.smul_real hδ₂_pos.le hgNext_0]
      exact hφ.mono hnn hsub_bds.2.2
    have hfin1 : ENNReal.ofReal (‖x‖ ^ 2) * φ (star (gNext - hNext) * (gNext - hNext)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (mem_weightLeftIdeal_iff.mp
        (N.sub_mem hgNext_N hhNext_N)).ne
    have hfin2 : ENNReal.ofReal (‖x‖ ^ 2) * (ENNReal.ofReal δ₂ * φ gNext) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ_g_fin.ne)
    have hle := ENNReal.toReal_mono hfin2
      ((CStarAlgebra.le_norm_sq_mul_weightLeftIdeal hφ x (gNext - hNext)).trans
        (mul_le_mul_of_nonneg_left hφ_sub (by positivity)))
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_ofReal hδ₂_pos.le] at hle
    exact hle.trans_eq (by ring)
  refine ⟨⟨hNext, hhNext_mem⟩, ⟨eNext, heNext_mem⟩, hhNext_0, heNext_0, heNext_1,
    cfcₙ_hFn_mul_cfcₙ_fFn hδ₂_pos hδ₂_lt gNext,
    mul_cfcₙ_hFn_eq_of_mul_eq hgNext_0 hgNext_1 hδ₂_pos.le hδ₂_lt h_h_g, hxh, ?_⟩
  have h1 : ‖x - x * hNext‖ < 2 * ε + δ₂ * ‖x‖ :=
    (norm_sub_le_norm_sub_add_norm_sub x (x * gNext) (x * hNext)).trans_lt
      (add_lt_add_of_lt_of_le hxg_norm hnorm_xh)
  have h2 : ‖ξ - Λ ⟨x * hNext, hxh⟩‖ < 2 * ε * (1 + ‖Λ ⟨ePrev.1, heN⟩‖) +
      Real.sqrt (δ₂ * (φ gNext).toReal) * ‖x‖ :=
    (norm_sub_le_norm_sub_add_norm_sub ξ (Λ ⟨x * gNext, hxg_N⟩) (Λ ⟨x * hNext, hxh⟩)).trans_lt
      (add_lt_add_of_lt_of_le hΛxg_norm hΛ_xh)
  have htot : (6 + 2 * ‖Λ ⟨ePrev.1, heN⟩‖) * ε = (2 : ℝ)⁻¹ ^ (n + 1) := by
    dsimp [ε]; field_simp [hden_pos.ne']
  linarith [hk₂]

/-- **Norm closedness of $\Lambda_\varphi$** (`cnw.tex:205-287`): if `φ` is a weight on `A : Type u`
preserving norm convergent positive sums on commutative $C^*$-subalgebras, and `(a m)` in
`weightLeftIdeal A φ hφ` satisfies `a m → x` in norm and `Λ_φ(a m) → ξ` in `WeightGNSSpace A φ hφ`,
then `x ∈ weightLeftIdeal A φ hφ` and `ξ = Λ_φ(x)`. -/
theorem weightGNSMap_closed_of_preservesCommutativeNormSums
    {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {φ : A → ℝ≥0∞} (hφ : CStarAlgebra.IsWeight A φ)
    (hcomm : PreservesCommutativeNormSums A φ)
    {a : ℕ → A} (ha : ∀ m, a m ∈ CStarAlgebra.weightLeftIdeal A φ hφ)
    {x : A} (ha_lim : Tendsto a atTop (𝓝 x))
    {ξ : CStarAlgebra.WeightGNSSpace A φ hφ}
    (hξ_lim : Tendsto (fun m ↦ CStarAlgebra.weightGNSMap A φ hφ ⟨a m, ha m⟩) atTop (𝓝 ξ)) :
    ∃ hx : x ∈ CStarAlgebra.weightLeftIdeal A φ hφ,
      ξ = CStarAlgebra.weightGNSMap A φ hφ ⟨x, hx⟩ := by
  classical
  let N := weightLeftIdeal A φ hφ
  let Mφ := weightDomain A φ hφ
  let Λ := weightGNSMap A φ hφ
  let State := {p : Mφ × Mφ // 0 ≤ p.1.1 ∧ 0 ≤ p.2.1 ∧ (p.2.1 : A⁺¹) ≤ 1 ∧ p.1.1 * p.2.1 = p.1.1}
  let stepFn (n : ℕ) (st : State) :=
    exists_closed_step hφ hcomm ha ha_lim hξ_lim n st.1.1 st.1.2 st.2.2.1 st.2.2.2.1 st.2.2.2.2
  let seq : ℕ → State := Nat.rec ⟨(0, 0), le_rfl, le_rfl, by simp, by simp⟩ fun n prev ↦
    let h := stepFn n prev
    ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec.1,
      h.choose_spec.choose_spec.2.1, h.choose_spec.choose_spec.2.2.1,
      h.choose_spec.choose_spec.2.2.2.1⟩
  let hSeq : ℕ → Mφ := fun n ↦ (seq n).1.1
  have hh0 (n : ℕ) : 0 ≤ (hSeq n).1 := (seq n).2.1
  have hh_next (n : ℕ) : (hSeq n).1 * (hSeq (n + 1)).1 = (hSeq n).1 :=
    (stepFn n (seq n)).choose_spec.choose_spec.2.2.2.2.1
  have hxh_mem (n : ℕ) : x * (hSeq n).1 ∈ N :=
    CStarAlgebra.mul_mem_weightLeftIdeal hφ x
      (mem_weightLeftIdeal_of_mem_weightDomain hφ (hSeq n).2)
  have hxh_bd (n : ℕ) (hn : 1 ≤ n) :
      ‖x - x * (hSeq n).1‖ + ‖ξ - Λ ⟨x * (hSeq n).1, hxh_mem n⟩‖ < (2 : ℝ)⁻¹ ^ n := by
    cases n with
    | zero => omega
    | succ k =>
      obtain ⟨hmem, hlt⟩ := (stepFn k (seq k)).choose_spec.choose_spec.2.2.2.2.2
      exact hlt
  have hh_mul {m n : ℕ} (hmn : m < n) : (hSeq m).1 * (hSeq n).1 = (hSeq m).1 := by
    induction n with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
      · rw [← ih hlt, mul_assoc, hh_next k, ih hlt]
      · exact hh_next m
  let c : ℕ → N := fun n ↦ ⟨x * (hSeq n).1, hxh_mem n⟩
  have hc0 : c 0 = 0 := Subtype.ext (by change x * (0 : A) = 0; simp)
  have hc_orth {j k : ℕ} (hjk : j + 1 < k) :
      (c (j + 1) - c j).1 * star (c (k + 1) - c k).1 = 0 := by
    have hs1 : star (hSeq (k + 1)).1 = (hSeq (k + 1)).1 := (hh0 (k + 1)).isSelfAdjoint.star_eq
    have hs2 : star (hSeq k).1 = (hSeq k).1 := (hh0 k).isSelfAdjoint.star_eq
    have heq : (c (j + 1) - c j).1 * star (c (k + 1) - c k).1 =
        x * (((hSeq (j + 1)).1 - (hSeq j).1) * ((hSeq (k + 1)).1 - (hSeq k).1)) * star x := by
      dsimp [c]
      rw [sub_mul, star_sub, star_mul, star_mul, hs1, hs2]
      noncomm_ring
    have hprod : ((hSeq (j + 1)).1 - (hSeq j).1) * ((hSeq (k + 1)).1 - (hSeq k).1) = 0 := by
      rw [sub_mul, mul_sub, mul_sub, hh_mul (by omega : j + 1 < k + 1), hh_mul hjk,
        hh_mul (by omega : j < k + 1), hh_mul (by omega : j < k)]
      simp
    rw [heq, hprod, mul_zero, zero_mul]
  let d₁ : ℕ → N := fun k ↦ c (2 * k + 2) - c (2 * k + 1)
  let d₂ : ℕ → N := fun k ↦ c (2 * k + 1) - c (2 * k)
  have hd_orth k m n (hmn : m ≠ n) : (c (2 * m + k + 1) - c (2 * m + k)).1 *
      star (c (2 * n + k + 1) - c (2 * n + k)).1 = 0 := by
    rcases ne_iff_lt_or_gt.mp hmn with hlt | hgt
    · exact hc_orth (by omega)
    · simpa [star_mul] using congrArg star (hc_orth (by omega : 2 * n + k + 1 < 2 * m + k))
  have hd_step k : Summable (fun n ↦ ‖(c (2 * n + k + 1) - c (2 * n + k)).1‖ +
      ‖Λ (c (2 * n + k + 1) - c (2 * n + k))‖) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun n ↦ ?_) ((summable_geometric_of_lt_one (by norm_num)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_left 2)
    let j := 2 * (n + 1) + k
    change ‖(c (j + 1) - c j).1‖ + ‖Λ (c (j + 1) - c j)‖ ≤ 2 * (2 : ℝ)⁻¹ ^ n
    have h1 : ‖(c (j + 1) - c j).1‖ ≤ ‖x - (c (j + 1)).1‖ + ‖x - (c j).1‖ := by
      calc ‖(c (j + 1) - c j).1‖
          = ‖(x - (c j).1) - (x - (c (j + 1)).1)‖ := by
              rw [Submodule.coe_sub]; congr 1; abel
        _ ≤ ‖x - (c j).1‖ + ‖x - (c (j + 1)).1‖ := norm_sub_le _ _
        _ = ‖x - (c (j + 1)).1‖ + ‖x - (c j).1‖ := add_comm _ _
    have h2 : ‖Λ (c (j + 1) - c j)‖ ≤ ‖ξ - Λ (c (j + 1))‖ + ‖ξ - Λ (c j)‖ := by
      calc ‖Λ (c (j + 1) - c j)‖
          = ‖(ξ - Λ (c j)) - (ξ - Λ (c (j + 1)))‖ := by
              rw [map_sub]; congr 1; abel
        _ ≤ ‖ξ - Λ (c j)‖ + ‖ξ - Λ (c (j + 1))‖ := norm_sub_le _ _
        _ = ‖ξ - Λ (c (j + 1))‖ + ‖ξ - Λ (c j)‖ := add_comm _ _
    linarith [h1, h2, hxh_bd (j + 1) (by omega), hxh_bd j (by omega),
      pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (by omega : n ≤ j + 1),
      pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (by omega : n ≤ j)]
  obtain ⟨hs₁, hhas₁, htsum₁⟩ := right_orthogonal_series_mem_weightLeftIdeal hφ hcomm
    (fun n ↦ (d₁ n).2) (fun m n ↦ hd_orth 1 m n) (hd_step 1)
  obtain ⟨hs₂, hhas₂, htsum₂⟩ := right_orthogonal_series_mem_weightLeftIdeal hφ hcomm
    (fun n ↦ (d₂ n).2) (fun m n ↦ hd_orth 0 m n) (hd_step 0)
  have hsum_d k := Summable.of_norm <| (hd_step k).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun _ ↦ le_add_of_nonneg_right (norm_nonneg _)
  have hsum_eq {E : Type u} [NormedAddCommGroup E] (f : ℕ → E) (hf0 : f 0 = 0) {L : E}
      (hf_bd : ∀ M, 1 ≤ M → ‖f (2 * M) - L‖ ≤ (2 : ℝ)⁻¹ ^ (2 * M))
      (h1 : Summable fun n ↦ f (2 * n + 2) - f (2 * n + 1))
      (h2 : Summable fun n ↦ f (2 * n + 1) - f (2 * n)) :
      (∑' n, (f (2 * n + 2) - f (2 * n + 1))) + (∑' n, (f (2 * n + 1) - f (2 * n))) = L := by
    have ht := h1.hasSum.tendsto_sum_nat.add h2.hasSum.tendsto_sum_nat
    simp_rw [← Finset.sum_add_distrib, show ∀ n, (f (2 * n + 2) - f (2 * n + 1)) +
      (f (2 * n + 1) - f (2 * n)) = f (2 * (n + 1)) - f (2 * n) from fun n ↦ (by
        simp only [Nat.mul_add, mul_one]; abel), Finset.sum_range_sub (fun n ↦ f (2 * n)),
      mul_zero, hf0, sub_zero] at ht
    exact tendsto_nhds_unique ht (tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.mpr ⟨1, hf_bd⟩)
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)))
  have hsum_x : ∑' n, (d₁ n).1 + ∑' n, (d₂ n).1 = x := hsum_eq (fun n ↦ (c n).1)
    (by rw [hc0]; rfl) (fun M hM ↦ (norm_sub_rev x (c (2 * M)).1).symm ▸
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hxh_bd (2 * M) (by omega)).le)
    (hsum_d 1) (hsum_d 0)
  have hx_mem : x ∈ N := hsum_x ▸ N.add_mem hs₁ hs₂
  have hsum_ξ : ∑' n, Λ (d₁ n) + ∑' n, Λ (d₂ n) = ξ := by
    simpa only [d₁, d₂, Λ, Subtype.coe_eta, map_sub] using hsum_eq (fun n ↦ Λ (c n))
      (by rw [hc0, map_zero]) (fun M hM ↦ (norm_sub_rev ξ (Λ (c (2 * M)))).symm ▸
        (le_add_of_nonneg_left (norm_nonneg _)).trans (hxh_bd (2 * M) (by omega)).le)
      (by simpa only [d₁, Λ, Subtype.coe_eta, map_sub] using hhas₁.summable)
      (by simpa only [d₂, Λ, Subtype.coe_eta, map_sub] using hhas₂.summable)
  refine ⟨hx_mem, hsum_ξ.symm.trans ?_⟩
  rw [← htsum₁, ← htsum₂, ← map_add]
  congr 1; exact Subtype.ext hsum_x

/-- **Theorem C* `(1) ⇒ (3)`** (`cnw.tex:141-145`): if `φ` is a weight on `A : Type u` preserving
norm convergent positive sums on commutative $C^*$-subalgebras, then `φ` is norm lower
semicontinuous on `A₊`. -/
theorem isNormLowerSemicontinuous_of_preservesCommutativeNormSums
    {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {φ : A → ℝ≥0∞} (hφ : CStarAlgebra.IsWeight A φ)
    (hcomm : PreservesCommutativeNormSums A φ) :
    CStarAlgebra.IsNormLowerSemicontinuous A φ := by
  refine CStarAlgebra.isNormLowerSemicontinuous_of_isClosed_graph_weightGNSMap hφ ?_
  refine IsSeqClosed.isClosed fun {pSeq} {p} hp_mem hp_lim ↦ ?_
  choose a hx_eq using hp_mem
  have ha_lim : Tendsto (fun m ↦ (a m).1) atTop (𝓝 p.1) :=
    (continuous_fst.continuousAt.tendsto.comp hp_lim).congr fun m ↦ congrArg Prod.fst (hx_eq m)
  have hξ_lim : Tendsto (fun m ↦ CStarAlgebra.weightGNSMap A φ hφ ⟨(a m).1, (a m).2⟩) atTop
      (𝓝 p.2) :=
    (continuous_snd.continuousAt.tendsto.comp hp_lim).congr fun m ↦ congrArg Prod.snd (hx_eq m)
  obtain ⟨hx, hξ⟩ := weightGNSMap_closed_of_preservesCommutativeNormSums hφ hcomm
    (fun m ↦ (a m).2) ha_lim hξ_lim
  exact ⟨⟨p.1, hx⟩, Prod.ext rfl hξ⟩

end Closedness

/-! ### Theorem C* and Corollaries -/

section TheoremAndCorollaries

/-- **`Theorem: C*`** (`cnw.tex:44-53`): for any weight `φ` on a possibly non-unital $C^*$-algebra
`A : Type u`, the following are equivalent:
1. `φ` preserves norm convergent positive sums on commutative $C^*$-subalgebras;
2. `φ` preserves norm convergent positive sums globally;
3. `φ` is norm lower semicontinuous on `A₊`;
4. `φ` is the pointwise supremum on `A₊` of dominated positive linear functionals. -/
theorem theorem_cstar_tfae {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : A → ℝ≥0∞} (hφ : CStarAlgebra.IsWeight A φ) :
    [ PreservesCommutativeNormSums A φ,
      PreservesNormSums A φ,
      CStarAlgebra.IsNormLowerSemicontinuous A φ,
      IsSupOfPositiveLinearMaps A φ ].TFAE := by
  tfae_have 1 → 3 := isNormLowerSemicontinuous_of_preservesCommutativeNormSums hφ
  tfae_have 3 ↔ 4 := CStarAlgebra.isNormLowerSemicontinuous_iff_eq_iSup_positiveLinearMap hφ
  tfae_have 3 → 2 := by
    classical
    intro hlsc ι f s hf hs hsum
    have hle_part (F : Finset ι) : ∑ i ∈ F, f i ≤ s := by
      rw [← sub_nonneg]
      have htend : Tendsto (fun G : Finset ι ↦ ∑ i ∈ G, f i - ∑ i ∈ F, f i) atTop
          (𝓝 (s - ∑ i ∈ F, f i)) := Tendsto.sub hsum tendsto_const_nhds
      refine CStarAlgebra.isClosed_nonneg.mem_of_tendsto htend ?_
      filter_upwards [eventually_ge_atTop F] with G hFG
      rw [← Finset.sum_sdiff hFG, add_sub_cancel_right]
      exact Finset.sum_nonneg fun i _ ↦ hf i
    refine le_antisymm ?_ ?_
    · have hlim := hlsc.le_liminf (fun F : Finset ι ↦ ∑ i ∈ F, f i) s
        (fun F ↦ Finset.sum_nonneg fun i _ ↦ hf i) hs hsum
      refine hlim.trans (liminf_le_of_frequently_le (Frequently.of_forall fun F ↦ ?_))
      rw [hφ.map_sum F f fun i _ ↦ hf i]
      exact sum_le_tsum F
    · rw [tsum_eq_iSup_sum]
      refine iSup_le fun F ↦ ?_
      rw [← hφ.map_sum F f fun i _ ↦ hf i]
      exact hφ.mono (Finset.sum_nonneg fun i _ ↦ hf i) (hle_part F)
  tfae_have 2 → 1 := PreservesNormSums.preservesCommutativeNormSums
  tfae_finish

/-- **$C^*$-algebraic Haagerup's second problem** (`Corollary: cor:commutative-lsc`,
`cnw.tex:290-292`): a weight on `A : Type u` whose restriction to every closed commutative
$C^*$-subalgebra `C ≤ A` is norm lower semicontinuous is globally norm lower semicontinuous. -/
theorem cor_commutative_lsc {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : A → ℝ≥0∞} (hφ : CStarAlgebra.IsWeight A φ)
    (hcomm_lsc : ∀ (C : NonUnitalStarSubalgebra ℂ A) [IsClosed (C : Set A)] [IsMulCommutative C],
      CStarAlgebra.IsNormLowerSemicontinuous C (fun c : C ↦ φ c)) :
    CStarAlgebra.IsNormLowerSemicontinuous A φ := by
  refine isNormLowerSemicontinuous_of_preservesCommutativeNormSums hφ fun C _ _ ↦ ?_
  have hφC : CStarAlgebra.IsWeight C (fun c : C ↦ φ c) :=
    ⟨hφ.map_zero,
      fun {x y} hx hy ↦ hφ.map_add (Subtype.coe_le_coe.mpr hx) (Subtype.coe_le_coe.mpr hy),
      fun r {x} hx ↦ by
        simpa [NonUnitalStarSubalgebra.coe_smul] using
          hφ.map_smul r (Subtype.coe_le_coe.mpr hx)⟩
  have hiff :
      CStarAlgebra.IsNormLowerSemicontinuous C (fun c : C ↦ φ c) ↔
        PreservesNormSums C (fun c : C ↦ φ c) :=
    (theorem_cstar_tfae hφC).out 3 2
  intro ι f s hf hs hsum
  exact hiff.mp (hcomm_lsc C) f s hf hs hsum

/-- **Spectral recovery and lower semicontinuity on $C^*$-algebras**
(`Corollary: cor:spectral-recovery-lsc`, `cnw.tex:296-336`): a weight `φ` on `A : Type u` is
norm lower semicontinuous on `A₊` if and only if `φ a = ⨆ ε > 0, φ ((a - ε)₊)` for all
`a ≥ 0`. -/
theorem cor_spectral_recovery_lsc_cstar {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : A → ℝ≥0∞} (hφ : CStarAlgebra.IsWeight A φ) :
    CStarAlgebra.IsNormLowerSemicontinuous A φ ↔
      ∀ a : A, 0 ≤ a →
        φ a = ⨆ (ε : {ε : ℝ // 0 < ε}), φ (cfcₙ (fun t : ℝ ↦ (t - ε.1)⁺) a) := by
  refine ⟨fun hlsc a ha ↦ hlsc.eq_iSup_posPart_sub hφ ha, fun hrec ↦ cor_commutative_lsc hφ ?_⟩
  intro C _ _
  have hφC : CStarAlgebra.IsWeight C (fun c : C ↦ φ c) :=
    ⟨hφ.map_zero,
      fun {x y} hx hy ↦ hφ.map_add (Subtype.coe_le_coe.mpr hx) (Subtype.coe_le_coe.mpr hy),
      fun r {x} hx ↦ by
        simpa [NonUnitalStarSubalgebra.coe_smul] using
          hφ.map_smul r (Subtype.coe_le_coe.mpr hx)⟩
  open scoped IsMulCommutative in
  refine (CStarAlgebra.isNormLowerSemicontinuous_iff_eq_iSup_posPart_sub hφC).mpr fun c hc ↦ ?_
  rw [hrec c (Subtype.coe_le_coe.mpr hc)]
  refine iSup_congr fun ε ↦ congrArg φ ?_
  let ι : C →⋆ₙₐ[ℂ] A := NonUnitalStarSubalgebraClass.subtype C
  exact (ι.map_cfcₙ (fun t : ℝ ↦ (t - ε.1)⁺) c (continuous_posPart.comp
    (continuous_sub_right ε.1)).continuousOn (by simp [ε.2.le]) continuous_subtype_val).symm

private lemma spectrum_finSum_proj_finite {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N : ℕ} (q : Fin N → H →L[ℂ] H)
    (hq_proj : ∀ k, IsStarProjection (q k)) (hq_orth : ∀ i j, i ≠ j → q i * q j = 0)
    (hq_sum : ∑ k : Fin N, q k = 1) (c : Fin N → ℝ) :
    (spectrum ℝ (∑ k : Fin N, (c k : ℂ) • q k)).Finite := by
  refine (Set.finite_range c).subset fun μ hμ ↦ ?_
  by_contra hnot
  have hne : ∀ k : Fin N, μ - c k ≠ 0 := fun k hk ↦ hnot ⟨k, (sub_eq_zero.mp hk).symm⟩
  let T : H →L[ℂ] H := ∑ k : Fin N, (c k : ℂ) • q k
  let R : H →L[ℂ] H := ∑ k : Fin N, ((μ - c k)⁻¹ : ℂ) • q k
  have halg : algebraMap ℝ (H →L[ℂ] H) μ - T = ∑ k : Fin N, ((μ - c k : ℝ) : ℂ) • q k := by
    rw [Algebra.algebraMap_eq_smul_one, ← hq_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.coe_smul, ← sub_smul, ← Complex.ofReal_sub]
  have hmulL : (algebraMap ℝ (H →L[ℂ] H) μ - T) * R = 1 := by
    rw [halg, Finset.sum_mul_sum]
    simp_rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    calc
      ∑ i : Fin N, ∑ j : Fin N, (((μ - c i : ℝ) : ℂ) * ((μ - c j)⁻¹ : ℂ)) • (q i * q j)
          = ∑ i : Fin N, (((μ - c i : ℝ) : ℂ) * ((μ - c i)⁻¹ : ℂ)) • (q i * q i) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single i
              (fun j _ hji ↦ by rw [hq_orth i j hji.symm, smul_zero])
              (fun hi ↦ absurd (Finset.mem_univ i) hi)
      _ = ∑ i : Fin N, (1 : ℂ) • q i := Finset.sum_congr rfl fun i _ ↦ by
            rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
              mul_inv_cancel₀ (hne i), Complex.ofReal_one, (hq_proj i).isIdempotentElem.eq]
      _ = 1 := by simpa only [one_smul] using hq_sum
  have hmulR : R * (algebraMap ℝ (H →L[ℂ] H) μ - T) = 1 := by
    rw [halg, Finset.sum_mul_sum]
    simp_rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    calc
      ∑ i : Fin N, ∑ j : Fin N, (((μ - c i)⁻¹ : ℂ) * ((μ - c j : ℝ) : ℂ)) • (q i * q j)
          = ∑ i : Fin N, (((μ - c i)⁻¹ : ℂ) * ((μ - c i : ℝ) : ℂ)) • (q i * q i) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single i
              (fun j _ hji ↦ by rw [hq_orth i j hji.symm, smul_zero])
              (fun hi ↦ absurd (Finset.mem_univ i) hi)
      _ = ∑ i : Fin N, (1 : ℂ) • q i := Finset.sum_congr rfl fun i _ ↦ by
            rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
              inv_mul_cancel₀ (hne i), Complex.ofReal_one, (hq_proj i).isIdempotentElem.eq]
      _ = 1 := by simpa only [one_smul] using hq_sum
  exact spectrum.notMem_iff.mpr ⟨⟨algebraMap ℝ (H →L[ℂ] H) μ - T, R, hmulL, hmulR⟩, rfl⟩ hμ

private lemma spectralProjGt_mem_adjoin {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {a : M} (ha : 0 ≤ a)
    (r : ℝ) :
    (VonNeumannAlgebra.spectralProjGt a ha r : H →L[ℂ] H) ∈
      VonNeumannAlgebra.adjoin {(1 : H →L[ℂ] H), (a : H →L[ℂ] H)} := by
  let aCLM : H →L[ℂ] H := a
  have haCLM : 0 ≤ aCLM := Subtype.coe_le_coe.mpr ha
  let _ : IsStarNormal aCLM := haCLM.isSelfAdjoint.isStarNormal
  rw [adjoin_one_insert_eq, VonNeumannAlgebra.spectralProjGt_def]
  refine sub_mem (VonNeumannAlgebra.adjoin _).one_mem ?_
  rw [← (VonNeumannAlgebra.adjoin {aCLM}).commutant_commutant,
    VonNeumannAlgebra.mem_commutant_iff]
  intro y hy
  rw [VonNeumannAlgebra.spectralProjLe_def]
  exact ((aCLM.forall_commute_spectralPVM_proj_iff y).mpr
    (VonNeumannAlgebra.mem_commutant_iff.mp hy aCLM
      (VonNeumannAlgebra.subset_adjoin {aCLM} rfl)).symm
    (VonNeumannAlgebra.spectralSetLe aCLM r)
    (VonNeumannAlgebra.measurableSet_spectralSetLe aCLM r)).eq

private noncomputable def spectralStep {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} (a : M) (ha : 0 ≤ a)
    (C : ℝ) (N : ℕ) : M :=
  ((C / ((N + 2 : ℕ) : ℝ) : ℝ) : ℂ) •
    ∑ k ∈ Finset.Ico 1 (N + 2), VonNeumannAlgebra.spectralProjGt a ha
      ((k : ℝ) * C / ((N + 2 : ℕ) : ℝ))

private lemma spectralStep_props {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {a : M} (ha : 0 ≤ a)
    {C : ℝ} (hC : 0 < C) (hle : a ≤ (C : ℂ) • (1 : M)) (N : ℕ) :
    0 ≤ spectralStep a ha C N ∧ spectralStep a ha C N ≤ a ∧
      (spectralStep a ha C N : H →L[ℂ] H) ∈
        VonNeumannAlgebra.adjoin {(1 : H →L[ℂ] H), (a : H →L[ℂ] H)} ∧
      (spectrum ℝ (spectralStep a ha C N : H →L[ℂ] H)).Finite := by
  let aCLM : H →L[ℂ] H := a
  have haCLM : 0 ≤ aCLM := Subtype.coe_le_coe.mpr ha
  let _ : IsStarNormal aCLM := haCLM.isSelfAdjoint.isStarNormal
  let m : ℕ := N + 2
  have hm_pos : 0 < m := by omega
  let step : ℝ := C / (m : ℝ)
  have hstep_pos : 0 < step := div_pos hC (Nat.cast_pos.mpr hm_pos)
  have hs0 : 0 ≤ spectralStep a ha C N := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico 1 m,
        VonNeumannAlgebra.spectralProjGt a ha ((k : ℝ) * C / (m : ℝ)) :=
      Finset.sum_nonneg fun k _ ↦
        (VonNeumannAlgebra.isStarProjection_spectralProjGt a ha _).nonneg
    refine Subtype.coe_le_coe.mp ?_
    change (0 : H →L[ℂ] H) ≤ M.toStarSubalgebra.subtype (((step : ℝ) : ℂ) •
      ∑ k ∈ Finset.Ico 1 m, VonNeumannAlgebra.spectralProjGt a ha ((k : ℝ) * C / (m : ℝ)))
    rw [map_smul, Complex.coe_smul]
    exact smul_nonneg hstep_pos.le (Subtype.coe_le_coe.mpr hsum_nn)
  have hsand := VonNeumannAlgebra.spectral_sandwich ha hC hle hm_pos
  have hs_coe : (spectralStep a ha C N : H →L[ℂ] H) = (step : ℂ) • ∑ k ∈ Finset.Ico 1 m,
      (VonNeumannAlgebra.spectralProjGt a ha ((k : ℝ) * C / (m : ℝ)) : H →L[ℂ] H) := by
    change M.toStarSubalgebra.subtype (((step : ℝ) : ℂ) • ∑ k ∈ Finset.Ico 1 m,
      VonNeumannAlgebra.spectralProjGt a ha ((k : ℝ) * C / (m : ℝ))) = _
    rw [map_smul, map_sum]
    rfl
  have hs_adj : (spectralStep a ha C N : H →L[ℂ] H) ∈
      VonNeumannAlgebra.adjoin {(1 : H →L[ℂ] H), aCLM} := by
    rw [hs_coe]
    exact Subalgebra.smul_mem _
      (Subalgebra.sum_mem _ fun k _ ↦ spectralProjGt_mem_adjoin ha _) _
  have hsr : SpectrumRestricts aCLM Complex.reCLM := haCLM.isSelfAdjoint.spectrumRestricts
  have hz0 : ∀ z : spectrum ℂ aCLM, 0 ≤ (z : ℂ).re := fun z ↦ by
    rcases (hsr.algebraMap_image.symm ▸ z.2 :
      (z : ℂ) ∈ algebraMap ℝ ℂ '' spectrum ℝ aCLM) with ⟨r, hr, hrz⟩
    exact (by rw [← hrz]; simp : (z : ℂ).re = r) ▸ spectrum_nonneg_of_nonneg haCLM hr
  let U : ℕ → Set (spectrum ℂ aCLM) := fun k ↦
    {z : spectrum ℂ aCLM | k ≠ 0 ∧ (k < m → (z : ℂ).re ≤ (k : ℝ) * step)}
  have hU_meas (k : ℕ) : MeasurableSet (U k) := by
    by_cases hk0 : k = 0
    · rw [show U k = ∅ by ext z; simp [U, hk0]]
      exact MeasurableSet.empty
    · by_cases hkm : k < m
      · rw [show U k = (fun z : spectrum ℂ aCLM ↦ (z : ℂ).re) ⁻¹' Set.Iic ((k : ℝ) * step) by
          ext z; simp [U, hk0, hkm]]
        exact (isClosed_Iic.preimage
          (Complex.continuous_re.comp continuous_subtype_val)).measurableSet
      · rw [show U k = Set.univ by ext z; simp [U, hk0, hkm]]
        exact MeasurableSet.univ
  have hU_mono : Monotone U := fun j k hjk z hz ↦
    ⟨by have := hz.1; omega, fun hkm ↦
      (hz.2 (lt_of_le_of_lt hjk hkm)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) hstep_pos.le)⟩
  let S : Fin m → Set (spectrum ℂ aCLM) := fun k ↦ U (k.1 + 1) \ U k.1
  have hS_meas (k : Fin m) : MeasurableSet (S k) := (hU_meas _).diff (hU_meas _)
  let q : Fin m → H →L[ℂ] H := fun k ↦ aCLM.spectralPVM.proj (S k) (hS_meas k)
  have hq_proj (k : Fin m) : IsStarProjection (q k) :=
    aCLM.spectralPVM.isStarProjection_proj _ _
  have hq_orth (i j : Fin m) (hij : i ≠ j) : q i * q j = 0 := by
    refine aCLM.spectralPVM.proj_mul_eq_zero_of_disjoint (hS_meas i) (hS_meas j) ?_
    rw [Set.disjoint_left]
    intro z hzi hzj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact hzj.2 (hU_mono hlt hzi.1)
    · exact hzi.2 (hU_mono hlt hzj.1)
  have hU_proj (k : ℕ) (hk : k ≤ m) :
      aCLM.spectralPVM.proj (U k) (hU_meas k) = ∑ i : Fin m, if i.1 < k then q i else 0 := by
    induction k with
    | zero =>
      simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]
      exact (aCLM.spectralPVM.proj_congr (by ext z; simp [U]) (hU_meas 0)
        MeasurableSet.empty).trans aCLM.spectralPVM.proj_empty
    | succ k ih =>
      have hk' : k ≤ m := Nat.le_of_succ_le hk
      have hUk : U (k + 1) = U k ∪ S ⟨k, hk⟩ := by
        ext z; simp only [S, Set.mem_union, Set.mem_sdiff]
        exact ⟨fun hz ↦ if hzk : z ∈ U k then Or.inl hzk else Or.inr ⟨hz, hzk⟩,
          fun h ↦ h.elim (fun hz ↦ hU_mono (Nat.le_succ k) hz) And.left⟩
      have hdisj : Disjoint (U k) (S ⟨k, hk⟩) := disjoint_sdiff_self_right
      have hsum_step : (∑ i : Fin m, if i.1 < k then q i else 0) + q ⟨k, hk⟩ =
          ∑ i : Fin m, if i.1 < k + 1 then q i else 0 := by
        have hq_ite : q ⟨k, hk⟩ = ∑ i : Fin m, if i.1 = k then q i else 0 := by
          rw [← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.1 = k) = {⟨k, hk⟩} := by
            ext i; simp [Fin.ext_iff]
          rw [hfilt, Finset.sum_singleton]
        rw [hq_ite, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hik : i.1 = k
        · simp [hik]
        · have hiff : i.1 < k + 1 ↔ i.1 < k := by omega
          simp [hik, hiff]
      rw [aCLM.spectralPVM.proj_congr hUk (hU_meas (k + 1)) ((hU_meas k).union (hS_meas _)),
        aCLM.spectralPVM.proj_union (hU_meas k) (hS_meas _) hdisj, ih hk', hsum_step]
  have hq_sum : ∑ k : Fin m, q k = 1 := by
    have hUm : U m = Set.univ := by ext z; simp [U, show m ≠ 0 by omega]
    have h := hU_proj m le_rfl
    rw [aCLM.spectralPVM.proj_congr hUm (hU_meas m) MeasurableSet.univ,
      aCLM.spectralPVM.proj_univ, ← ContinuousLinearMap.one_def] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
  have hs_eq : (spectralStep a ha C N : H →L[ℂ] H) =
      ∑ k : Fin m, (((k.1 : ℝ) * step : ℝ) : ℂ) • q k := by
    have hterm (j : ℕ) (hj : j ∈ Finset.Ico 1 m) :
        (VonNeumannAlgebra.spectralProjGt a ha ((j : ℝ) * step) : H →L[ℂ] H) =
          ∑ k : Fin m, if j ≤ k.1 then q k else 0 := by
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjm : j < m := (Finset.mem_Ico.mp hj).2
      have hUj : U j = VonNeumannAlgebra.spectralSetLe aCLM ((j : ℝ) * step) := by
        ext z
        change (j ≠ 0 ∧ (j < m → (z : ℂ).re ≤ (j : ℝ) * step)) ↔
          (0 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ (j : ℝ) * step)
        exact ⟨fun h ↦ ⟨hz0 z, h.2 hjm⟩, fun h ↦ ⟨by omega, fun _ ↦ h.2⟩⟩
      rw [VonNeumannAlgebra.spectralProjGt_def, AddSubgroupClass.coe_sub,
        OneMemClass.coe_one, VonNeumannAlgebra.spectralProjLe_def,
        ← aCLM.spectralPVM.proj_congr hUj (hU_meas j)
          (VonNeumannAlgebra.measurableSet_spectralSetLe aCLM _),
        hU_proj j hjm.le, ← hq_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkj : j ≤ k.1 <;> simp [hkj, show k.1 < j ↔ ¬j ≤ k.1 from not_le.symm]
    have hsum_gt : ∑ j ∈ Finset.Ico 1 m,
        (VonNeumannAlgebra.spectralProjGt a ha ((j : ℝ) * step) : H →L[ℂ] H) =
        ∑ k : Fin m, ((k.1 : ℕ) : ℂ) • q k := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfilt : (Finset.Ico 1 m).filter (fun j : ℕ ↦ j ≤ k.1) = Finset.Ico 1 (k.1 + 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Ico,
        show k.1 + 1 - 1 = k.1 by omega, Nat.cast_smul_eq_nsmul]
    have hproj_rw : (∑ j ∈ Finset.Ico 1 m,
        (VonNeumannAlgebra.spectralProjGt a ha ((j : ℝ) * C / (m : ℝ)) : H →L[ℂ] H)) =
        ∑ j ∈ Finset.Ico 1 m,
          (VonNeumannAlgebra.spectralProjGt a ha ((j : ℝ) * step) : H →L[ℂ] H) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 3; exact mul_div_assoc (j : ℝ) C (m : ℝ)
    rw [hs_coe, hproj_rw, hsum_gt, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_comm step]
  have hs_fin : (spectrum ℝ (spectralStep a ha C N : H →L[ℂ] H)).Finite := by
    rw [hs_eq]
    exact spectrum_finSum_proj_finite q hq_proj hq_orth hq_sum (fun k : Fin m ↦ (k.1 : ℝ) * step)
  exact ⟨hs0, hsand.1, hs_adj, hs_fin⟩

private lemma spectralStep_norm_sub_le {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {a : M} (ha : 0 ≤ a)
    {C : ℝ} (hC : 0 < C) (hle : a ≤ (C : ℂ) • (1 : M)) (N : ℕ) :
    ‖spectralStep a ha C N - a‖ ≤ C / ((N + 2 : ℕ) : ℝ) := by
  let m : ℕ := N + 2
  have hm_pos : 0 < m := by omega
  have hsand := VonNeumannAlgebra.spectral_sandwich ha hC hle hm_pos
  have h0a : 0 ≤ a - spectralStep a ha C N := sub_nonneg.mpr hsand.1
  have ha_le : a - spectralStep a ha C N ≤ ((C / (m : ℝ) : ℝ) : ℂ) • (1 : M) := by
    have hsplit : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0not : (0 : ℕ) ∉ Finset.Ico 1 m := by simp
    have hsum_eq : (((C / (m : ℝ) : ℝ) : ℂ) • ∑ k ∈ Finset.range m,
        VonNeumannAlgebra.spectralProjGt a ha ((k : ℝ) * C / (m : ℝ))) =
        spectralStep a ha C N +
          ((C / (m : ℝ) : ℝ) : ℂ) • VonNeumannAlgebra.spectralProjGt a ha 0 := by
      rw [hsplit, Finset.sum_insert h0not, smul_add, add_comm]
      simp [spectralStep, m]
    have hp1 : VonNeumannAlgebra.spectralProjGt a ha 0 ≤ (1 : M) := by
      rw [← sub_nonneg]
      exact (VonNeumannAlgebra.isStarProjection_spectralProjGt a ha 0).one_sub.nonneg
    have hsm : ((C / (m : ℝ) : ℝ) : ℂ) • VonNeumannAlgebra.spectralProjGt a ha 0 ≤
        ((C / (m : ℝ) : ℝ) : ℂ) • (1 : M) := by
      refine Subtype.coe_le_coe.mp ?_
      change M.toStarSubalgebra.subtype (((C / (m : ℝ) : ℝ) : ℂ) • _) ≤
        M.toStarSubalgebra.subtype (((C / (m : ℝ) : ℝ) : ℂ) • (1 : M))
      rw [map_smul, map_smul, Complex.coe_smul, Complex.coe_smul]
      exact smul_le_smul_of_nonneg_left (Subtype.coe_le_coe.mpr hp1)
        (div_nonneg hC.le (Nat.cast_nonneg m))
    have hle' := sub_le_sub_right
      ((hsand.2.trans_eq hsum_eq).trans (add_le_add le_rfl hsm)) (spectralStep a ha C N)
    rwa [add_sub_cancel_left] at hle'
  rw [norm_sub_rev, CStarAlgebra.norm_le_iff_le_algebraMap _
    (div_nonneg hC.le (Nat.cast_nonneg m)) h0a]
  rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]
  exact ha_le

private lemma le_iSup_posPart_sub_of_finite_spectrum {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {φ : M → ℝ≥0∞}
    (hφ : CStarAlgebra.IsWeight M φ) {a s : M} (ha : 0 ≤ a) (hs_nonneg : 0 ≤ s) (hsa : s ≤ a)
    (hs_adj : (s : H →L[ℂ] H) ∈ VonNeumannAlgebra.adjoin {(1 : H →L[ℂ] H), (a : H →L[ℂ] H)})
    (hs_fin : (spectrum ℝ (s : H →L[ℂ] H)).Finite) :
    φ s ≤ ⨆ (ε : {ε : ℝ // 0 < ε}), φ (cfcₙ (fun t : ℝ ↦ (t - ε.1)⁺) a) := by
  rcases eq_or_ne s 0 with rfl | hsne
  · simp [hφ.map_zero]
  have hspec_eq : spectrum ℝ (s : H →L[ℂ] H) = spectrum ℝ s :=
    hs_nonneg.isSelfAdjoint.map_spectrum_real M.toStarSubalgebra.subtype Subtype.coe_injective
  have hs_nontriv : Nontrivial M := ⟨⟨s, 0, hsne⟩⟩
  have hspec_fin : (spectrum ℝ s \ {0}).Finite := (hspec_eq ▸ hs_fin).subset Set.sdiff_subset
  have hspec_ne : (spectrum ℝ s \ {0}).Nonempty :=
    ⟨‖s‖, CStarAlgebra.norm_mem_spectrum_of_nonneg s hs_nonneg, norm_ne_zero_iff.mpr hsne⟩
  have hne' : hspec_fin.toFinset.Nonempty := by
    obtain ⟨t, ht⟩ := hspec_ne
    exact ⟨t, hspec_fin.mem_toFinset.mpr ht⟩
  let μ₀ : ℝ := hspec_fin.toFinset.min' hne'
  have hμ₀_mem : μ₀ ∈ spectrum ℝ s \ {0} :=
    hspec_fin.mem_toFinset.mp (Finset.min'_mem _ hne')
  have hμ₀_min : ∀ t ∈ spectrum ℝ s \ {0}, μ₀ ≤ t := fun t ht ↦
    Finset.min'_le _ _ (hspec_fin.mem_toFinset.mpr ht)
  have hμ₀_pos : 0 < μ₀ :=
    lt_of_le_of_ne (spectrum_nonneg_of_nonneg hs_nonneg hμ₀_mem.1) (Ne.symm hμ₀_mem.2)
  have hcomm_sa : Commute s a := by
    apply Subtype.ext
    have hs_adj' : (s : H →L[ℂ] H) ∈ VonNeumannAlgebra.adjoin {(a : H →L[ℂ] H)} := by
      rw [← adjoin_one_insert_eq]; exact hs_adj
    have ha_comm :
        (a : H →L[ℂ] H) ∈ (VonNeumannAlgebra.adjoin {(a : H →L[ℂ] H)}).commutant := by
      rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant_adjoin, Set.mem_centralizer_iff]
      rintro z (rfl | hz)
      · rfl
      · rw [Set.mem_star, Set.mem_singleton_iff] at hz
        rw [← star_star z, hz, (Subtype.coe_le_coe.mpr ha).isSelfAdjoint.star_eq]
    rw [← (VonNeumannAlgebra.adjoin {(a : H →L[ℂ] H)}).commutant_commutant,
      VonNeumannAlgebra.mem_commutant_iff] at hs_adj'
    exact (hs_adj' _ ha_comm).symm
  have hbound : ∀ ε : ℝ, 0 < ε → ε < μ₀ →
      ENNReal.ofReal (1 - ε / μ₀) * φ s ≤
        ⨆ (e : {e : ℝ // 0 < e}), φ (cfcₙ (fun t : ℝ ↦ (t - e.1)⁺) a) := by
    intro ε hε hεμ
    have h1ε_nn : 0 ≤ 1 - ε / μ₀ := sub_nonneg.mpr ((div_le_one hμ₀_pos).mpr hεμ.le)
    have hs_le_pos : (1 - ε / μ₀) • s ≤ cfcₙ (fun t : ℝ ↦ (t - ε)⁺) s := by
      nth_rw 1 [← cfcₙ_id ℝ s hs_nonneg.isSelfAdjoint,
        ← cfcₙ_const_mul (1 - ε / μ₀) id s continuousOn_id rfl]
      refine cfcₙ_mono (fun t ht ↦ ?_) (continuous_const.mul continuous_id).continuousOn
        (continuous_posPart.comp (continuous_sub_right ε)).continuousOn (by simp)
        (by simp [hε.le])
      rw [quasispectrum_eq_spectrum_union_zero] at ht
      rcases ht with ht | rfl
      · by_cases ht0 : t = 0
        · subst ht0; simp [hε.le]
        · have hμ₀_le : μ₀ ≤ t := hμ₀_min t ⟨ht, ht0⟩
          have ht_pos : 0 < t := hμ₀_pos.trans_le hμ₀_le
          have hεt : ε < t := hεμ.trans_le hμ₀_le
          rw [posPart_eq_self.mpr (sub_nonneg.mpr hεt.le)]
          have hfrac : 1 - ε / μ₀ ≤ 1 - ε / t :=
            sub_le_sub_left (div_le_div_of_nonneg_left hε.le hμ₀_pos hμ₀_le) 1
          calc
            (1 - ε / μ₀) * id t ≤ (1 - ε / t) * t :=
              mul_le_mul_of_nonneg_right hfrac ht_pos.le
            _ = t - ε := by field_simp [ht_pos.ne']
      · simp [hε.le]
    have hpos_mono : cfcₙ (fun t : ℝ ↦ (t - ε)⁺) s ≤ cfcₙ (fun t : ℝ ↦ (t - ε)⁺) a := by
      have hpm := CStarAlgebra.Commute.posPart_mono
        ((hcomm_sa.sub_left (Algebra.commute_algebraMap_left ε a)).sub_right
          (Algebra.commute_algebraMap_right ε (s - algebraMap ℝ M ε)))
        (sub_le_sub_right hsa _)
        (hs_nonneg.isSelfAdjoint.sub (IsSelfAdjoint.algebraMap M (star_trivial ε)))
        (ha.isSelfAdjoint.sub (IsSelfAdjoint.algebraMap M (star_trivial ε)))
      have heq (x : M) (hx : IsSelfAdjoint x) :
          (x - algebraMap ℝ M ε)⁺ = cfcₙ (fun t : ℝ ↦ (t - ε)⁺) x := by
        rw [CFC.posPart_def,
          cfcₙ_eq_cfc (by fun_prop) (show (0 : ℝ)⁺ = 0 from max_eq_right le_rfl),
          cfcₙ_eq_cfc (by fun_prop) (posPart_eq_zero.mpr (by linarith))]
        have hsub : cfc (fun t : ℝ ↦ t - ε) x = x - algebraMap ℝ M ε := by
          rw [cfc_sub (fun t : ℝ ↦ t) (fun _ ↦ ε) x continuousOn_id continuousOn_const,
            cfc_id' ℝ x hx, cfc_const ε x hx]
        rw [← hsub, ← cfc_comp (·⁺ : ℝ → ℝ) (fun t : ℝ ↦ t - ε) x hx
          continuous_posPart.continuousOn (continuous_sub_right ε).continuousOn]
        rfl
      rwa [heq s hs_nonneg.isSelfAdjoint, heq a ha.isSelfAdjoint] at hpm
    calc
      ENNReal.ofReal (1 - ε / μ₀) * φ s = φ ((1 - ε / μ₀) • s) :=
        (hφ.smul_real h1ε_nn hs_nonneg).symm
      _ ≤ φ (cfcₙ (fun t : ℝ ↦ (t - ε)⁺) a) :=
        hφ.mono (smul_nonneg h1ε_nn hs_nonneg) (hs_le_pos.trans hpos_mono)
      _ ≤ ⨆ (e : {e : ℝ // 0 < e}), φ (cfcₙ (fun t : ℝ ↦ (t - e.1)⁺) a) :=
        le_iSup (fun e : {e : ℝ // 0 < e} ↦ φ (cfcₙ (fun t : ℝ ↦ (t - e.1)⁺) a)) ⟨ε, hε⟩
  have htend : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (1 - ε / μ₀) * φ s) (𝓝[>] 0) (𝓝 (φ s)) := by
    have hlin : Tendsto (fun ε : ℝ ↦ 1 - ε / μ₀) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun ε : ℝ ↦ 1 - ε / μ₀) :=
        continuous_const.sub (continuous_id.div_const μ₀)
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (1 - ε / μ₀)) (𝓝[>] 0) (𝓝 1) := by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlin
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inl one_ne_zero)
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hμ₀_pos] with ε hε hε_lt
  exact hbound ε hε hε_lt.2

/-- **Spectral recovery and `(FS_c)` on von Neumann algebras**
(`Corollary: cor:spectral-recovery-lsc`, `cnw.tex:296-351`): for a weight `φ` on a concrete von
Neumann algebra `M`, norm lower semicontinuity, spectral truncation recovery
`φ a = ⨆ ε > 0, φ ((a - ε)₊)`, and the spectral finite-spectrum recovery property `(FS_c)`
(`HasSpectralFiniteRecovery M φ`) are equivalent. -/
theorem cor_spectral_recovery_lsc_vna {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) {φ : M → ℝ≥0∞}
    (hφ : CStarAlgebra.IsWeight M φ) :
    [ CStarAlgebra.IsNormLowerSemicontinuous M φ,
      ∀ a : M, 0 ≤ a →
        φ a = ⨆ (ε : {ε : ℝ // 0 < ε}), φ (cfcₙ (fun t : ℝ ↦ (t - ε.1)⁺) a),
      HasSpectralFiniteRecovery M φ ].TFAE := by
  tfae_have 1 ↔ 2 := cor_spectral_recovery_lsc_cstar hφ
  tfae_have 1 → 3 := by
    intro hlsc a ha
    refine le_antisymm ?_ (iSup_le fun s ↦ hφ.mono s.2.1 s.2.2.1)
    let aCLM : H →L[ℂ] H := a
    have haCLM : 0 ≤ aCLM := Subtype.coe_le_coe.mpr ha
    let C : ℝ := ‖aCLM‖ + 1
    have hC : 0 < C := by positivity
    have hle : a ≤ (C : ℂ) • (1 : M) := Subtype.coe_le_coe.mp <| by
      have h1 := haCLM.isSelfAdjoint.le_algebraMap_norm_self
      have h2 := algebraMap_mono (H →L[ℂ] H) (show ‖aCLM‖ ≤ C by linarith)
      simpa [Algebra.algebraMap_eq_smul_one, Complex.real_smul] using h1.trans h2
    let sSeq : ℕ → M := spectralStep a ha C
    have hs_props (N : ℕ) := spectralStep_props ha hC hle N
    have hs_lim : Tendsto sSeq atTop (𝓝 a) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hdiv : Tendsto (fun N : ℕ ↦ C / ((N + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
        simp_rw [Nat.cast_add, Nat.cast_ofNat]
        exact tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun N ↦ spectralStep_norm_sub_le ha hC hle N) hdiv
    have hlim_le := hlsc.le_liminf sSeq a (fun N ↦ (hs_props N).1) ha hs_lim
    refine hlim_le.trans (liminf_le_of_frequently_le (Frequently.of_forall fun N ↦ ?_))
    exact le_iSup (fun s : {s : M // 0 ≤ s ∧ s ≤ a ∧
      (s : H →L[ℂ] H) ∈ VonNeumannAlgebra.adjoin {(1 : H →L[ℂ] H), aCLM} ∧
      (spectrum ℝ (s : H →L[ℂ] H)).Finite} ↦ φ s.1)
      ⟨sSeq N, (hs_props N).1, (hs_props N).2.1, (hs_props N).2.2.1, (hs_props N).2.2.2⟩
  tfae_have 3 → 2 := by
    intro hfs a ha
    refine le_antisymm ?_ (iSup_le fun ε ↦ ?_)
    · rw [hfs a ha]
      exact iSup_le fun s ↦ le_iSup_posPart_sub_of_finite_spectrum hφ ha
        s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
    · have hnn : 0 ≤ cfcₙ (fun t : ℝ ↦ (t - ε.1)⁺) a := cfcₙ_nonneg fun _ _ ↦ posPart_nonneg _
      have hle' : cfcₙ (fun t : ℝ ↦ (t - ε.1)⁺) a ≤ a := by
        nth_rw 2 [← cfcₙ_id ℝ a ha.isSelfAdjoint]
        refine cfcₙ_mono (fun t ht ↦ ?_) (continuous_posPart.comp
          (continuous_sub_right ε.1)).continuousOn continuousOn_id (by simp [ε.2.le]) rfl
        rw [posPart_def]
        exact max_le (sub_le_self t ε.2.le) (quasispectrum_nonneg_of_nonneg a ha t ht)
      exact hφ.mono hnn hle'
  tfae_finish

end TheoremAndCorollaries

end Papers.arxiv_2610_35774
