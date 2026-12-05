module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenwen Zhang, Qi Liu, "On Surjective
   Max-Phase Isometries of Schatten p-Classes (0<p<1)", arXiv:2610.13271v1,
   https://arxiv.org/abs/2610.13271v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13271.StandardIsometries
public import Papers.arxiv_2610_13271.RankOneSignLifting

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rank-One Rigidity for Surjective Max-Phase Isometries

This module proves rank-one rigidity (`prop:rankone-rigidity`, `eq:rankone-sign`) for surjective
max-phase isometries on `SchattenClass p H` (`0 < p < 1`) over any complete complex Hilbert
space `H` of dimension at least two, in Lean with standard Lean axioms.

## Main declarations

* `prop_rankone_rigidity`: every surjective max-phase isometry `f` on `SchattenClass p H`
  (`0 < p < 1`, `2 ≤ Module.rank ℂ H`) agrees up to a pointwise sign on every complex rank-one
  line `{z • toSchatten hp0 e | z : ℂ}` (`e ∈ Umin H`) with a standard real-linear Schatten
  isometry `T`, which is either complex-linear or conjugate-linear.
* `prop_rankone_rigidity_mkRankOne`: formulation of `prop_rankone_rigidity` for `mkRankOne hp0 ξ η`
  on pairs of unit vectors `ξ η : H`.
* `prop_rankone_rigidity_ofHasFiniteRange`: formulation of `prop_rankone_rigidity` directly for
  elements `e : SchattenClass p H` satisfying `e.op ∈ Umin H`.

## Source correspondence

* Proposition 2.8 (`prop:rankone-rigidity`) and equation (`eq:rankone-sign`):
  `prop_rankone_rigidity`, `prop_rankone_rigidity_mkRankOne`,
  `prop_rankone_rigidity_ofHasFiniteRange`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set Topology InnerProductSpace
open scoped BigOperators ComplexOrder ENNReal NNReal InnerProduct InnerProductSpace

namespace Papers.arxiv_2610_13271

/-! ### Section 1: Geodesic Arcs and Canonical Paths on the Unit Sphere -/

section PathHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def normVec (v : H) : H :=
  (‖v‖⁻¹ : ℝ) • v

private lemma normVec_norm {v : H} (hv : v ≠ 0) : ‖normVec v‖ = 1 := by
  simp [normVec, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private lemma normVec_of_norm_eq_one {v : H} (hv : ‖v‖ = 1) : normVec v = v := by
  simp [normVec, hv]

private lemma normVec_mem_span {S : Submodule ℝ H} {v : H} (hv : v ∈ S) : normVec v ∈ S :=
  S.smul_mem _ hv

private lemma continuousOn_normVec {X : Type*} [TopologicalSpace X] {s : Set X} {γ : X → H}
    (hγ : ContinuousOn γ s) (hne : ∀ x ∈ s, γ x ≠ 0) :
    ContinuousOn (fun x ↦ normVec (γ x)) s :=
  ((continuous_norm.comp_continuousOn hγ).inv₀ fun x hx ↦ norm_ne_zero_iff.mpr (hne x hx)).smul hγ

private def arc (a b : H) (t : ℝ) : H :=
  normVec ((1 - t) • a + t • b)

private lemma arc_seg_ne_zero {a b : H} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hne : b ≠ -a)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (1 - t) • a + t • b ≠ 0 := by
  intro h0
  have heq : (1 - t) • a = (-t) • b := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h0
  have hnorm := congrArg norm heq
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2), norm_neg,
    Real.norm_of_nonneg ht.1, ha, hb, mul_one, mul_one] at hnorm
  have ht_half : t = 1 / 2 := by linarith
  rw [ht_half] at h0
  have hadd : (1 / 2 : ℝ) • (a + b) = 0 := by
    rw [smul_add]
    convert h0 using 2; norm_num
  have hsum0 : a + b = 0 := (smul_eq_zero.mp hadd).resolve_left (by norm_num)
  exact hne (eq_neg_of_add_eq_zero_right hsum0)

private lemma arc_continuousOn {a b : H} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hne : b ≠ -a) :
    ContinuousOn (arc a b) (Icc (0 : ℝ) 1) := by
  refine continuousOn_normVec ?_ (fun t ht ↦ arc_seg_ne_zero ha hb hne ht)
  fun_prop

private lemma arc_norm {a b : H} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hne : b ≠ -a)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖arc a b t‖ = 1 :=
  normVec_norm (arc_seg_ne_zero ha hb hne ht)

private lemma arc_zero {a b : H} (ha : ‖a‖ = 1) : arc a b 0 = a := by
  simp [arc, normVec_of_norm_eq_one ha]

private lemma arc_one {a b : H} (hb : ‖b‖ = 1) : arc a b 1 = b := by
  simp [arc, normVec_of_norm_eq_one hb]

private lemma arc_mem_span (a b : H) (t : ℝ) :
    arc a b t ∈ Submodule.span ℝ ({a, b} : Set H) := by
  refine normVec_mem_span (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
    (Submodule.smul_mem _ _ ?_))
  · exact Submodule.subset_span (by simp)
  · exact Submodule.subset_span (by simp)

private lemma ne_neg_of_norm_sub_lt {a b : H} (ha : ‖a‖ = 1) (h : ‖a - b‖ < 1 / 12) :
    b ≠ -a := by
  rintro rfl
  rw [sub_neg_eq_add, ← two_smul ℝ a, norm_smul, Real.norm_of_nonneg (by positivity), ha] at h
  norm_num at h

private lemma norm_arc_sub_lt {a b : H} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : ‖a - b‖ < 1 / 12)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖arc a b t - a‖ < 1 / 6 := by
  let v : H := (1 - t) • a + t • b
  have hne : b ≠ -a := ne_neg_of_norm_sub_lt ha h
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (arc_seg_ne_zero ha hb hne ht)
  have hva_le : ‖v - a‖ ≤ ‖a - b‖ := by
    rw [show v - a = t • (b - a) by simp only [v]; module, norm_smul,
      Real.norm_of_nonneg ht.1, norm_sub_rev]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hnorm_diff : |1 - ‖v‖| ≤ ‖v - a‖ := by
    rw [← ha, abs_sub_comm]
    exact abs_norm_sub_norm_le v a
  have hnv : ‖normVec v - v‖ = |1 - ‖v‖| := by
    have hsub : normVec v - v = (‖v‖⁻¹ - 1) • v := by simp only [normVec, sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs,
      show ‖v‖⁻¹ - 1 = (1 - ‖v‖) * ‖v‖⁻¹ by field_simp [hv_pos.ne'], abs_mul,
      abs_of_pos (inv_pos.mpr hv_pos), mul_assoc, inv_mul_cancel₀ hv_pos.ne', mul_one]
  calc ‖arc a b t - a‖ = ‖normVec v - a‖ := rfl
    _ ≤ ‖normVec v - v‖ + ‖v - a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * ‖a - b‖ := by linarith
    _ < 1 / 6 := by linarith

private def canonicalPath (u₀ u₁ a : H) (t : ℝ) : H := by
  classical
  exact (if a = -u₀ then
    if t ≤ 1 / 2 then arc u₀ u₁ (2 * t) else arc u₁ (-u₀) (2 * t - 1)
  else
    arc u₀ a t)

private lemma canonicalPath_zero {u₀ u₁ a : H} (hu₀ : ‖u₀‖ = 1) :
    canonicalPath u₀ u₁ a 0 = u₀ := by
  classical
  rw [canonicalPath]
  split_ifs with h1 h2
  · rw [mul_zero, arc_zero hu₀]
  · norm_num at h2
  · exact arc_zero hu₀

private lemma canonicalPath_one {u₀ u₁ a : H} (ha : ‖a‖ = 1) :
    canonicalPath u₀ u₁ a 1 = a := by
  classical
  by_cases h : a = -u₀
  · have hneg : ‖-u₀‖ = 1 := by rwa [← h]
    rw [canonicalPath, ite_eq_left h, ite_eq_right (by norm_num)]
    norm_num
    rw [arc_one hneg, h]
  · rw [canonicalPath, ite_eq_right h, arc_one ha]

private lemma canonicalPath_norm {u₀ u₁ a : H} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    (horth : ⟪u₀, u₁⟫_ℂ = 0) (ha : ‖a‖ = 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖canonicalPath u₀ u₁ a t‖ = 1 := by
  classical
  have hu₁_ne : u₁ ≠ -u₀ := by
    intro heq
    rw [heq, inner_neg_right, inner_self_eq_norm_sq_to_K, hu₀] at horth
    norm_num at horth
  have hneg_ne : -u₀ ≠ -u₁ := by
    intro heq
    rw [← neg_inj.mp heq, inner_self_eq_norm_sq_to_K, hu₀] at horth
    norm_num at horth
  rw [canonicalPath]
  split_ifs with h ht2
  · exact arc_norm hu₀ hu₁ hu₁_ne ⟨by linarith [ht.1], by linarith⟩
  · exact arc_norm hu₁ (by simp [hu₀]) hneg_ne ⟨by linarith, by linarith [ht.2]⟩
  · exact arc_norm hu₀ ha h ht

private lemma canonicalPath_continuousOn {u₀ u₁ a : H} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    (horth : ⟪u₀, u₁⟫_ℂ = 0) (ha : ‖a‖ = 1) :
    ContinuousOn (canonicalPath u₀ u₁ a) (Icc (0 : ℝ) 1) := by
  classical
  have hu₁_ne : u₁ ≠ -u₀ := by
    intro heq
    rw [heq, inner_neg_right, inner_self_eq_norm_sq_to_K, hu₀] at horth
    norm_num at horth
  have hneg_ne : -u₀ ≠ -u₁ := by
    intro heq
    rw [← neg_inj.mp heq, inner_self_eq_norm_sq_to_K, hu₀] at horth
    norm_num at horth
  by_cases h : a = -u₀
  · have hcover : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
      (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [hcover]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · have h1 : ContinuousOn (fun t : ℝ ↦ arc u₀ u₁ (2 * t)) (Icc 0 (1 / 2)) :=
        (arc_continuousOn hu₀ hu₁ hu₁_ne).comp (by fun_prop) fun t ht ↦
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine h1.congr fun t ht ↦ ?_
      rw [canonicalPath, ite_eq_left h, ite_eq_left ht.2]
    · have h2 : ContinuousOn (fun t : ℝ ↦ arc u₁ (-u₀) (2 * t - 1)) (Icc (1 / 2) 1) :=
        (arc_continuousOn hu₁ (by simp [hu₀]) hneg_ne).comp (by fun_prop) fun t ht ↦
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine h2.congr fun t ht ↦ ?_
      rw [canonicalPath, ite_eq_left h]
      split_ifs with ht2
      · have hteq : t = 1 / 2 := le_antisymm ht2 ht.1
        subst hteq
        norm_num
        rw [arc_one hu₁, arc_zero hu₁]
      · rfl
  · refine (arc_continuousOn hu₀ ha h).congr fun t _ ↦ ?_
    rw [canonicalPath, ite_eq_right h]

private def spanAlt (u₀ u₁ a : H) : H := by
  classical exact if a = -u₀ then u₁ else a

private lemma canonicalPath_mem_span (u₀ u₁ a : H) (t : ℝ) :
    canonicalPath u₀ u₁ a t ∈ Submodule.span ℝ ({u₀, spanAlt u₀ u₁ a} : Set H) := by
  classical
  by_cases h : a = -u₀
  · rw [canonicalPath, ite_eq_left h, spanAlt, ite_eq_left h]
    split_ifs
    · exact arc_mem_span u₀ u₁ (2 * t)
    · have hle : Submodule.span ℝ ({u₁, -u₀} : Set H) ≤ Submodule.span ℝ ({u₀, u₁} : Set H) := by
        rw [Submodule.span_le]
        rintro x (rfl | rfl)
        · exact Submodule.subset_span (by simp)
        · exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
      exact hle (arc_mem_span u₁ (-u₀) (2 * t - 1))
  · rw [canonicalPath, ite_eq_right h, spanAlt, ite_eq_right h]
    exact arc_mem_span u₀ a t

private lemma mem_span_canonicalPath_three (u₀ u₁ a b : H) :
    a ∈ Submodule.span ℝ ({u₀, spanAlt u₀ u₁ a, spanAlt u₀ u₁ b} : Set H) := by
  classical
  by_cases h : a = -u₀
  · rw [h]
    exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
  · rw [spanAlt, ite_eq_right h]
    exact Submodule.subset_span (by simp)

private def pairPath (u₀ u₁ ξ η : H) (t : ℝ) : H × H :=
  (canonicalPath u₀ u₁ ξ t, canonicalPath u₀ u₁ η t)

private lemma pairPath_continuousOn {u₀ u₁ ξ η : H} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    (horth : ⟪u₀, u₁⟫_ℂ = 0) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    ContinuousOn (pairPath u₀ u₁ ξ η) (Icc (0 : ℝ) 1) :=
  (canonicalPath_continuousOn hu₀ hu₁ horth hξ).prodMk
    (canonicalPath_continuousOn hu₀ hu₁ horth hη)

private lemma pairPath_unit {u₀ u₁ ξ η : H} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    (horth : ⟪u₀, u₁⟫_ℂ = 0) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(pairPath u₀ u₁ ξ η t).1‖ = 1 ∧ ‖(pairPath u₀ u₁ ξ η t).2‖ = 1 :=
  ⟨canonicalPath_norm hu₀ hu₁ horth hξ ht, canonicalPath_norm hu₀ hu₁ horth hη ht⟩

private def bridgeLoop (u₀ u₁ ξ η ζ θ : H) (t : ℝ) : H × H := by
  classical exact
    if t ≤ 1 / 3 then
      pairPath u₀ u₁ ξ η (3 * t)
    else if t ≤ 2 / 3 then
      (arc ξ ζ (3 * t - 1), arc η θ (3 * t - 1))
    else
      pairPath u₀ u₁ ζ θ (3 - 3 * t)

private lemma bridgeLoop_zero {u₀ u₁ ξ η ζ θ : H} (hu₀ : ‖u₀‖ = 1) :
    bridgeLoop u₀ u₁ ξ η ζ θ 0 = (u₀, u₀) := by
  classical
  rw [bridgeLoop, ite_eq_left (by norm_num), mul_zero]
  simp [pairPath, canonicalPath_zero hu₀]

private lemma bridgeLoop_one {u₀ u₁ ξ η ζ θ : H} (hu₀ : ‖u₀‖ = 1) :
    bridgeLoop u₀ u₁ ξ η ζ θ 1 = (u₀, u₀) := by
  classical
  rw [bridgeLoop, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
  norm_num
  simp [pairPath, canonicalPath_zero hu₀]

private lemma bridgeLoop_mid_eq {u₀ u₁ ξ η ζ θ : H} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1)
    {t : ℝ} (ht : t ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    bridgeLoop u₀ u₁ ξ η ζ θ t = (arc ξ ζ (3 * t - 1), arc η θ (3 * t - 1)) := by
  classical
  rw [bridgeLoop]
  split_ifs with h1 h2
  · have hteq : t = 1 / 3 := le_antisymm h1 ht.1
    subst hteq
    norm_num
    simp [pairPath, canonicalPath_one hξ, canonicalPath_one hη, arc_zero hξ, arc_zero hη]
  · rfl
  · exact absurd ht.2 h2

private lemma bridgeLoop_right_eq {u₀ u₁ ξ η ζ θ : H} (hζ : ‖ζ‖ = 1) (hθ : ‖θ‖ = 1)
    {t : ℝ} (ht : t ∈ Icc (2 / 3 : ℝ) 1) :
    bridgeLoop u₀ u₁ ξ η ζ θ t = pairPath u₀ u₁ ζ θ (3 - 3 * t) := by
  classical
  rw [bridgeLoop, ite_eq_right (by linarith [ht.1])]
  split_ifs with h2
  · have hteq : t = 2 / 3 := le_antisymm h2 ht.1
    subst hteq
    norm_num
    simp [pairPath, arc_one hζ, arc_one hθ, canonicalPath_one hζ, canonicalPath_one hθ]
  · rfl

private lemma bridgeLoop_continuousOn {u₀ u₁ ξ η ζ θ : H} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    (horth : ⟪u₀, u₁⟫_ℂ = 0) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) (hζ : ‖ζ‖ = 1) (hθ : ‖θ‖ = 1)
    (hξζ : ‖ξ - ζ‖ < 1 / 12) (hηθ : ‖η - θ‖ < 1 / 12) :
    ContinuousOn (bridgeLoop u₀ u₁ ξ η ζ θ) (Icc (0 : ℝ) 1) := by
  classical
  have hcover : Icc (0 : ℝ) 1 = Icc 0 (1 / 3) ∪ (Icc (1 / 3) (2 / 3) ∪ Icc (2 / 3) 1) := by
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  rw [hcover]
  refine ContinuousOn.union_of_isClosed ?_
    (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc) isClosed_Icc
    (isClosed_Icc.union isClosed_Icc)
  · have hc : ContinuousOn (fun t : ℝ ↦ pairPath u₀ u₁ ξ η (3 * t)) (Icc 0 (1 / 3)) :=
      (pairPath_continuousOn hu₀ hu₁ horth hξ hη).comp (by fun_prop) fun t ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hc.congr fun t ht ↦ by rw [bridgeLoop, ite_eq_left ht.2]
  · have hc1 : ContinuousOn (fun t : ℝ ↦ arc ξ ζ (3 * t - 1)) (Icc (1 / 3) (2 / 3)) :=
      (arc_continuousOn hξ hζ (ne_neg_of_norm_sub_lt hξ hξζ)).comp (by fun_prop) fun t ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hc2 : ContinuousOn (fun t : ℝ ↦ arc η θ (3 * t - 1)) (Icc (1 / 3) (2 / 3)) :=
      (arc_continuousOn hη hθ (ne_neg_of_norm_sub_lt hη hηθ)).comp (by fun_prop) fun t ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (hc1.prodMk hc2).congr fun t ht ↦ bridgeLoop_mid_eq hξ hη ht
  · have hc : ContinuousOn (fun t : ℝ ↦ pairPath u₀ u₁ ζ θ (3 - 3 * t)) (Icc (2 / 3) 1) :=
      (pairPath_continuousOn hu₀ hu₁ horth hζ hθ).comp (by fun_prop) fun t ht ↦
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact hc.congr fun t ht ↦ bridgeLoop_right_eq hζ hθ ht

private lemma bridgeLoop_unit {u₀ u₁ ξ η ζ θ : H} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    (horth : ⟪u₀, u₁⟫_ℂ = 0) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) (hζ : ‖ζ‖ = 1) (hθ : ‖θ‖ = 1)
    (hξζ : ‖ξ - ζ‖ < 1 / 12) (hηθ : ‖η - θ‖ < 1 / 12)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(bridgeLoop u₀ u₁ ξ η ζ θ t).1‖ = 1 ∧ ‖(bridgeLoop u₀ u₁ ξ η ζ θ t).2‖ = 1 := by
  classical
  rw [bridgeLoop]
  split_ifs with h1 h2
  · exact pairPath_unit hu₀ hu₁ horth hξ hη ⟨by linarith [ht.1], by linarith⟩
  · have hs : 3 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    exact ⟨arc_norm hξ hζ (ne_neg_of_norm_sub_lt hξ hξζ) hs,
      arc_norm hη hθ (ne_neg_of_norm_sub_lt hη hηθ) hs⟩
  · exact pairPath_unit hu₀ hu₁ horth hζ hθ ⟨by linarith [ht.2], by linarith⟩

private lemma bridgeLoop_mem_span (u₀ u₁ ξ η ζ θ : H) (t : ℝ) :
    (bridgeLoop u₀ u₁ ξ η ζ θ t).1 ∈
        Submodule.span ℝ ({u₀, spanAlt u₀ u₁ ξ, spanAlt u₀ u₁ ζ} : Set H) ∧
      (bridgeLoop u₀ u₁ ξ η ζ θ t).2 ∈
        Submodule.span ℝ ({u₀, spanAlt u₀ u₁ η, spanAlt u₀ u₁ θ} : Set H) := by
  classical
  have harc {S : Submodule ℝ H} {a b : H} (ha : a ∈ S) (hb : b ∈ S) (s : ℝ) :
      arc a b s ∈ S := by
    have hle : Submodule.span ℝ ({a, b} : Set H) ≤ S := by
      rw [Submodule.span_le]
      rintro x (rfl | rfl) <;> assumption
    exact hle (arc_mem_span a b s)
  have hL1 : Submodule.span ℝ ({u₀, spanAlt u₀ u₁ ξ} : Set H) ≤
      Submodule.span ℝ ({u₀, spanAlt u₀ u₁ ξ, spanAlt u₀ u₁ ζ} : Set H) :=
    Submodule.span_mono fun x hx ↦ by
      simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto
  have hR1 : Submodule.span ℝ ({u₀, spanAlt u₀ u₁ ζ} : Set H) ≤
      Submodule.span ℝ ({u₀, spanAlt u₀ u₁ ξ, spanAlt u₀ u₁ ζ} : Set H) :=
    Submodule.span_mono fun x hx ↦ by
      simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto
  have hL2 : Submodule.span ℝ ({u₀, spanAlt u₀ u₁ η} : Set H) ≤
      Submodule.span ℝ ({u₀, spanAlt u₀ u₁ η, spanAlt u₀ u₁ θ} : Set H) :=
    Submodule.span_mono fun x hx ↦ by
      simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto
  have hR2 : Submodule.span ℝ ({u₀, spanAlt u₀ u₁ θ} : Set H) ≤
      Submodule.span ℝ ({u₀, spanAlt u₀ u₁ η, spanAlt u₀ u₁ θ} : Set H) :=
    Submodule.span_mono fun x hx ↦ by
      simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto
  simp only [bridgeLoop, pairPath]
  split_ifs
  · exact ⟨hL1 (canonicalPath_mem_span u₀ u₁ ξ _), hL2 (canonicalPath_mem_span u₀ u₁ η _)⟩
  · refine ⟨harc (mem_span_canonicalPath_three u₀ u₁ ξ ζ) ?_ _,
      harc (mem_span_canonicalPath_three u₀ u₁ η θ) ?_ _⟩
    · have hswap : Submodule.span ℝ ({u₀, spanAlt u₀ u₁ ζ, spanAlt u₀ u₁ ξ} : Set H) =
          Submodule.span ℝ ({u₀, spanAlt u₀ u₁ ξ, spanAlt u₀ u₁ ζ} : Set H) := by
        congr 1; exact Set.ext fun x ↦ by simp [or_comm]
      rw [← hswap]
      exact mem_span_canonicalPath_three u₀ u₁ ζ ξ
    · have hswap : Submodule.span ℝ ({u₀, spanAlt u₀ u₁ θ, spanAlt u₀ u₁ η} : Set H) =
          Submodule.span ℝ ({u₀, spanAlt u₀ u₁ η, spanAlt u₀ u₁ θ} : Set H) := by
        congr 1; exact Set.ext fun x ↦ by simp [or_comm]
      rw [← hswap]
      exact mem_span_canonicalPath_three u₀ u₁ θ η
  · exact ⟨hR1 (canonicalPath_mem_span u₀ u₁ ζ _), hR2 (canonicalPath_mem_span u₀ u₁ θ _)⟩

private lemma subinterval_div_mul {a b r : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hr : r < a * b) :
    r / b < a ∧
      Icc ((r : ℝ) / ((a : ℝ) * b)) (((r : ℝ) + 1) / ((a : ℝ) * b)) ⊆
        Icc (((r / b : ℕ) : ℝ) / a) ((((r / b : ℕ) : ℝ) + 1) / a) := by
  have hdiv : r / b < a := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  refine ⟨hdiv, fun t ht ↦ ?_⟩
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hab_pos : (0 : ℝ) < (a : ℝ) * b := mul_pos ha_pos hb_pos
  have h1 : (r / b) * b ≤ r := Nat.div_mul_le_self r b
  have h2 : r + 1 ≤ (r / b + 1) * b := by
    have := Nat.lt_mul_div_succ r (by omega : 0 < b)
    linarith
  have hlo : ((r / b : ℕ) : ℝ) / a ≤ (r : ℝ) / ((a : ℝ) * b) := by
    rw [show ((r / b : ℕ) : ℝ) / a = (((r / b : ℕ) : ℝ) * b) / ((a : ℝ) * b) by
      field_simp [ha_pos.ne', hb_pos.ne']]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h1) hab_pos.le
  have hhi : ((r : ℝ) + 1) / ((a : ℝ) * b) ≤ (((r / b : ℕ) : ℝ) + 1) / a := by
    rw [show (((r / b : ℕ) : ℝ) + 1) / a = ((((r / b : ℕ) : ℝ) + 1) * b) / ((a : ℝ) * b) by
      field_simp [ha_pos.ne', hb_pos.ne']]
    refine div_le_div_of_nonneg_right ?_ hab_pos.le
    exact_mod_cast h2
  exact ⟨hlo.trans ht.1, ht.2.trans hhi⟩

end PathHelpers

/-! ### Section 2: Continuous Curve Lifting, Projective Invariance, and Well-Definedness -/

section CurveLifting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma liftRange_congr {fU : (H →L[ℂ] H) → (H →L[ℂ] H)} {g₁ g₂ : ℕ → H →L[ℂ] H}
    {w : H →L[ℂ] H} {N : ℕ} (h : ∀ k ≤ N, g₁ k = g₂ k) :
    liftRange fU g₁ w N = liftRange fU g₂ w N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [liftRange_succ, liftRange_succ, ih (fun k hk ↦ h k (Nat.le_succ_of_le hk)),
      h (N + 1) (le_refl _)]

private def liftCurve (fU : (H →L[ℂ] H) → (H →L[ℂ] H)) (w₀ : H →L[ℂ] H)
    {γ : ℝ → H × H} (hγ : ContinuousOn γ (Icc (0 : ℝ) 1))
    (hγ_unit : ∀ t ∈ Icc (0 : ℝ) 1, ‖(γ t).1‖ = 1 ∧ ‖(γ t).2‖ = 1) : H →L[ℂ] H :=
  let N := Classical.choose (exists_nat_rankOne_diam_lt hγ hγ_unit)
  liftRange fU (fun k ↦ rankOne ℂ (γ ((k : ℝ) / N)).1 (γ ((k : ℝ) / N)).2) w₀ N

private lemma liftCurve_eq_of_diam {fU : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hfU_mem : ∀ e ∈ Umin H, fU e ∈ Umin H)
    (hfU_pair : ∀ e ∈ Umin H, ∀ v ∈ Umin H,
      (hsDist (fU e) (fU v) = hsDist e v ∧ hsDist (fU e) (-fU v) = hsDist e (-v)) ∨
      (hsDist (fU e) (fU v) = hsDist e (-v) ∧ hsDist (fU e) (-fU v) = hsDist e v))
    {w₀ : H →L[ℂ] H} {γ : ℝ → H × H} (hγ : ContinuousOn γ (Icc (0 : ℝ) 1))
    (hγ_unit : ∀ t ∈ Icc (0 : ℝ) 1, ‖(γ t).1‖ = 1 ∧ ‖(γ t).2‖ = 1)
    (hw₀ : w₀ = fU (rankOne ℂ (γ 0).1 (γ 0).2) ∨ w₀ = -fU (rankOne ℂ (γ 0).1 (γ 0).2))
    {N : ℕ} (hN : 1 ≤ N)
    (hdiam : ∀ k < N, ∀ t₁ ∈ Icc ((k : ℝ) / N) ((k + 1 : ℝ) / N),
      ∀ t₂ ∈ Icc ((k : ℝ) / N) ((k + 1 : ℝ) / N),
        hsDist (rankOne ℂ (γ t₁).1 (γ t₁).2) (rankOne ℂ (γ t₂).1 (γ t₂).2) < 1 / 2) :
    liftCurve fU w₀ hγ hγ_unit =
      liftRange fU (fun k ↦ rankOne ℂ (γ ((k : ℝ) / N)).1 (γ ((k : ℝ) / N)).2) w₀ N := by
  have hspec := Classical.choose_spec (exists_nat_rankOne_diam_lt hγ hγ_unit)
  exact liftRange_subdiv_eq hfU_mem hfU_pair hγ_unit hspec.1 hN hspec.2 hdiam hw₀

private lemma liftCurve_mem {fU : (H →L[ℂ] H) → (H →L[ℂ] H)} {w₀ : H →L[ℂ] H}
    {γ : ℝ → H × H} (hγ : ContinuousOn γ (Icc (0 : ℝ) 1))
    (hγ_unit : ∀ t ∈ Icc (0 : ℝ) 1, ‖(γ t).1‖ = 1 ∧ ‖(γ t).2‖ = 1)
    (hw₀ : w₀ = fU (rankOne ℂ (γ 0).1 (γ 0).2) ∨ w₀ = -fU (rankOne ℂ (γ 0).1 (γ 0).2)) :
    liftCurve fU w₀ hγ hγ_unit = fU (rankOne ℂ (γ 1).1 (γ 1).2) ∨
      liftCurve fU w₀ hγ hγ_unit = -fU (rankOne ℂ (γ 1).1 (γ 1).2) := by
  let N := Classical.choose (exists_nat_rankOne_diam_lt hγ hγ_unit)
  have hN_ne : (N : ℝ) ≠ 0 := by
    have hN1 : 1 ≤ N := (Classical.choose_spec (exists_nat_rankOne_diam_lt hγ hγ_unit)).1
    exact_mod_cast Nat.ne_of_gt hN1
  let g : ℕ → H →L[ℂ] H := fun k ↦ rankOne ℂ (γ ((k : ℝ) / N)).1 (γ ((k : ℝ) / N)).2
  have hg0 : g 0 = rankOne ℂ (γ 0).1 (γ 0).2 := by simp [g]
  have hgN : g N = rankOne ℂ (γ 1).1 (γ 1).2 := by simp [g, div_self hN_ne]
  have hmem := liftRange_mem (fU := fU) (g := g) (by rwa [hg0]) N
  rwa [hgN] at hmem

private def g_S (u₀ u₁ : H) (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (horth : ⟪u₀, u₁⟫_ℂ = 0)
    (fU : (H →L[ℂ] H) → (H →L[ℂ] H)) (w₀ : H →L[ℂ] H)
    (ξ η : H) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) : H →L[ℂ] H :=
  liftCurve fU w₀ (pairPath_continuousOn hu₀ hu₁ horth hξ hη)
    (fun _ ht ↦ pairPath_unit hu₀ hu₁ horth hξ hη ht)

private lemma g_S_mem {u₀ u₁ : H} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (horth : ⟪u₀, u₁⟫_ℂ = 0)
    {fU : (H →L[ℂ] H) → (H →L[ℂ] H)} {w₀ : H →L[ℂ] H}
    (hw₀ : w₀ = fU (rankOne ℂ u₀ u₀) ∨ w₀ = -fU (rankOne ℂ u₀ u₀))
    {ξ η : H} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    g_S u₀ u₁ hu₀ hu₁ horth fU w₀ ξ η hξ hη = fU (rankOne ℂ ξ η) ∨
      g_S u₀ u₁ hu₀ hu₁ horth fU w₀ ξ η hξ hη = -fU (rankOne ℂ ξ η) := by
  have h0 : pairPath u₀ u₁ ξ η 0 = (u₀, u₀) := by simp [pairPath, canonicalPath_zero hu₀]
  have h1 : pairPath u₀ u₁ ξ η 1 = (ξ, η) := by
    simp [pairPath, canonicalPath_one hξ, canonicalPath_one hη]
  simpa [g_S, h1] using liftCurve_mem (pairPath_continuousOn hu₀ hu₁ horth hξ hη)
    (fun _ ht ↦ pairPath_unit hu₀ hu₁ horth hξ hη ht) (by simpa [h0] using hw₀)

private lemma g_S_step {u₀ u₁ : H} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (horth : ⟪u₀, u₁⟫_ℂ = 0)
    (hrank : 2 ≤ Module.rank ℂ H) {fU : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hfU_mem : ∀ e ∈ Umin H, fU e ∈ Umin H)
    (hfU_pair : ∀ e ∈ Umin H, ∀ v ∈ Umin H,
      (hsDist (fU e) (fU v) = hsDist e v ∧ hsDist (fU e) (-fU v) = hsDist e (-v)) ∨
      (hsDist (fU e) (fU v) = hsDist e (-v) ∧ hsDist (fU e) (-fU v) = hsDist e v))
    {w₀ : H →L[ℂ] H} (hw₀ : w₀ = fU (rankOne ℂ u₀ u₀) ∨ w₀ = -fU (rankOne ℂ u₀ u₀))
    {ξ η ζ θ : H} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) (hζ : ‖ζ‖ = 1) (hθ : ‖θ‖ = 1)
    (hξζ : ‖ξ - ζ‖ < 1 / 12) (hηθ : ‖η - θ‖ < 1 / 12) :
    g_S u₀ u₁ hu₀ hu₁ horth fU w₀ ζ θ hζ hθ =
      liftStep fU (g_S u₀ u₁ hu₀ hu₁ horth fU w₀ ξ η hξ hη) (rankOne ℂ ζ θ) ∧
    hsDist (g_S u₀ u₁ hu₀ hu₁ horth fU w₀ ξ η hξ hη)
        (g_S u₀ u₁ hu₀ hu₁ horth fU w₀ ζ θ hζ hθ) ≤ ‖ξ - ζ‖ + ‖η - θ‖ := by
  classical
  let γ₁ := pairPath u₀ u₁ ξ η
  let γ₂ := pairPath u₀ u₁ ζ θ
  let γ_mid : ℝ → H × H := fun t ↦ (arc ξ ζ t, arc η θ t)
  have hγ₁ := pairPath_continuousOn hu₀ hu₁ horth hξ hη
  have hγ₁_u : ∀ t ∈ Icc (0 : ℝ) 1, ‖(γ₁ t).1‖ = 1 ∧ ‖(γ₁ t).2‖ = 1 :=
    fun _ ht ↦ pairPath_unit hu₀ hu₁ horth hξ hη ht
  have hγ₂ := pairPath_continuousOn hu₀ hu₁ horth hζ hθ
  have hγ₂_u : ∀ t ∈ Icc (0 : ℝ) 1, ‖(γ₂ t).1‖ = 1 ∧ ‖(γ₂ t).2‖ = 1 :=
    fun _ ht ↦ pairPath_unit hu₀ hu₁ horth hζ hθ ht
  have hγ_mid : ContinuousOn γ_mid (Icc (0 : ℝ) 1) :=
    (arc_continuousOn hξ hζ (ne_neg_of_norm_sub_lt hξ hξζ)).prodMk
      (arc_continuousOn hη hθ (ne_neg_of_norm_sub_lt hη hηθ))
  have hγ_mid_u : ∀ t ∈ Icc (0 : ℝ) 1, ‖(γ_mid t).1‖ = 1 ∧ ‖(γ_mid t).2‖ = 1 := fun _ ht ↦
    ⟨arc_norm hξ hζ (ne_neg_of_norm_sub_lt hξ hξζ) ht,
      arc_norm hη hθ (ne_neg_of_norm_sub_lt hη hηθ) ht⟩
  obtain ⟨M₁, hM₁, hdiam₁⟩ := exists_nat_rankOne_diam_lt hγ₁ hγ₁_u
  obtain ⟨M₂, hM₂, hdiam₂⟩ := exists_nat_rankOne_diam_lt hγ_mid hγ_mid_u
  obtain ⟨M₃, hM₃, hdiam₃⟩ := exists_nat_rankOne_diam_lt hγ₂ hγ₂_u
  let M := M₁ * (M₂ * M₃)
  have hM : 1 ≤ M := Nat.mul_pos hM₁ (Nat.mul_pos hM₂ hM₃)
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have mesh_refine {γ : ℝ → H × H} {A K : ℕ} (hA : 1 ≤ A) (hK : 1 ≤ K) (hM_eq : M = A * K)
      (hdiam : ∀ j < A, ∀ t₁ ∈ Icc ((j : ℝ) / A) ((j + 1 : ℝ) / A),
        ∀ t₂ ∈ Icc ((j : ℝ) / A) ((j + 1 : ℝ) / A),
          hsDist (rankOne ℂ (γ t₁).1 (γ t₁).2) (rankOne ℂ (γ t₂).1 (γ t₂).2) < 1 / 2)
      {k : ℕ} (hk : k < M) {t₁ t₂ : ℝ}
      (ht₁ : t₁ ∈ Icc ((k : ℝ) / M) ((k + 1 : ℝ) / M))
      (ht₂ : t₂ ∈ Icc ((k : ℝ) / M) ((k + 1 : ℝ) / M)) :
      hsDist (rankOne ℂ (γ t₁).1 (γ t₁).2) (rankOne ℂ (γ t₂).1 (γ t₂).2) < 1 / 2 := by
    have hMK : (M : ℝ) = (A : ℝ) * K := by exact_mod_cast hM_eq
    rw [hM_eq] at hk
    rw [hMK] at ht₁ ht₂
    obtain ⟨hj, hsub⟩ := subinterval_div_mul hA hK hk
    exact hdiam (k / K) hj t₁ (hsub ht₁) t₂ (hsub ht₂)
  have hM_diam₁ : ∀ k < M, ∀ t₁ ∈ Icc ((k : ℝ) / M) ((k + 1 : ℝ) / M),
      ∀ t₂ ∈ Icc ((k : ℝ) / M) ((k + 1 : ℝ) / M),
        hsDist (rankOne ℂ (γ₁ t₁).1 (γ₁ t₁).2) (rankOne ℂ (γ₁ t₂).1 (γ₁ t₂).2) < 1 / 2 :=
    fun _ hk _ ht₁ _ ht₂ ↦ mesh_refine hM₁ (Nat.mul_pos hM₂ hM₃) rfl hdiam₁ hk ht₁ ht₂
  have hM_diam₂ : ∀ k < M, ∀ t₁ ∈ Icc ((k : ℝ) / M) ((k + 1 : ℝ) / M),
      ∀ t₂ ∈ Icc ((k : ℝ) / M) ((k + 1 : ℝ) / M),
        hsDist (rankOne ℂ (γ_mid t₁).1 (γ_mid t₁).2)
          (rankOne ℂ (γ_mid t₂).1 (γ_mid t₂).2) < 1 / 2 :=
    fun _ hk _ ht₁ _ ht₂ ↦
      mesh_refine hM₂ (Nat.mul_pos hM₁ hM₃) (by dsimp [M]; ring) hdiam₂ hk ht₁ ht₂
  have hM_diam₃ : ∀ k < M, ∀ t₁ ∈ Icc ((k : ℝ) / M) ((k + 1 : ℝ) / M),
      ∀ t₂ ∈ Icc ((k : ℝ) / M) ((k + 1 : ℝ) / M),
        hsDist (rankOne ℂ (γ₂ t₁).1 (γ₂ t₁).2) (rankOne ℂ (γ₂ t₂).1 (γ₂ t₂).2) < 1 / 2 :=
    fun _ hk _ ht₁ _ ht₂ ↦
      mesh_refine hM₃ (Nat.mul_pos hM₁ hM₂) (by dsimp [M]; ring) hdiam₃ hk ht₁ ht₂
  let L := bridgeLoop u₀ u₁ ξ η ζ θ
  have hL_cont := bridgeLoop_continuousOn hu₀ hu₁ horth hξ hη hζ hθ hξζ hηθ
  have hL_unit : ∀ t ∈ Icc (0 : ℝ) 1, ‖(L t).1‖ = 1 ∧ ‖(L t).2‖ = 1 := fun _ ht ↦
    bridgeLoop_unit hu₀ hu₁ horth hξ hη hζ hθ hξζ hηθ ht
  have h3M_pos : (0 : ℝ) < ((3 * M : ℕ) : ℝ) := by positivity
  have hL_diam : ∀ k < 3 * M, ∀ t₁ ∈ Icc ((k : ℝ) / ((3 * M : ℕ) : ℝ))
        ((k + 1 : ℝ) / ((3 * M : ℕ) : ℝ)),
      ∀ t₂ ∈ Icc ((k : ℝ) / ((3 * M : ℕ) : ℝ)) ((k + 1 : ℝ) / ((3 * M : ℕ) : ℝ)),
        hsDist (rankOne ℂ (L t₁).1 (L t₁).2) (rankOne ℂ (L t₂).1 (L t₂).2) < 1 / 2 := by
    intro k hk t₁ ht₁ t₂ ht₂
    have map_3t {t : ℝ} (ht : t ∈ Icc ((k : ℝ) / ((3 * M : ℕ) : ℝ))
        ((k + 1 : ℝ) / ((3 * M : ℕ) : ℝ))) : 3 * t ∈ Icc ((k : ℝ) / M) ((k + 1 : ℝ) / M) := by
      have h3 : (3 : ℝ) * ((k : ℝ) / ((3 * M : ℕ) : ℝ)) = (k : ℝ) / M := by push_cast; ring
      have h3' : (3 : ℝ) * ((k + 1 : ℝ) / ((3 * M : ℕ) : ℝ)) = (k + 1 : ℝ) / M := by
        push_cast; ring
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    by_cases hk1 : k < M
    · have t_le {t : ℝ} (ht : t ∈ Icc ((k : ℝ) / ((3 * M : ℕ) : ℝ))
          ((k + 1 : ℝ) / ((3 * M : ℕ) : ℝ))) : t ≤ 1 / 3 :=
        ht.2.trans ((div_le_iff₀ h3M_pos).mpr (by
          push_cast; linarith [show (k + 1 : ℝ) ≤ M by exact_mod_cast hk1]))
      have hL1 : L t₁ = γ₁ (3 * t₁) := by dsimp [L, γ₁]; rw [bridgeLoop, ite_eq_left (t_le ht₁)]
      have hL2 : L t₂ = γ₁ (3 * t₂) := by dsimp [L, γ₁]; rw [bridgeLoop, ite_eq_left (t_le ht₂)]
      rw [hL1, hL2]
      exact hM_diam₁ k hk1 (3 * t₁) (map_3t ht₁) (3 * t₂) (map_3t ht₂)
    · by_cases hk2 : k < 2 * M
      · have t_mid {t : ℝ} (ht : t ∈ Icc ((k : ℝ) / ((3 * M : ℕ) : ℝ))
            ((k + 1 : ℝ) / ((3 * M : ℕ) : ℝ))) : t ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
          refine ⟨le_trans ?_ ht.1, ht.2.trans ?_⟩
          · rw [le_div_iff₀ h3M_pos]; push_cast
            linarith [show (M : ℝ) ≤ k by exact_mod_cast (by omega : M ≤ k)]
          · rw [div_le_iff₀ h3M_pos]; push_cast
            linarith [show (k + 1 : ℝ) ≤ 2 * M by exact_mod_cast hk2]
        have map_mid {t : ℝ} (hm : 3 * t ∈ Icc ((k : ℝ) / M) ((k + 1 : ℝ) / M)) :
            3 * t - 1 ∈ Icc (((k - M : ℕ) : ℝ) / M) (((k - M : ℕ) + 1 : ℝ) / M) := by
          rw [Nat.cast_sub (by omega : M ≤ k)]
          have hsub1 : ((k : ℝ) - M) / M = (k : ℝ) / M - 1 := by field_simp [hM_pos.ne']
          have hsub2 : ((k : ℝ) - M + 1) / M = (k + 1 : ℝ) / M - 1 := by
            field_simp [hM_pos.ne']; ring
          exact ⟨by linarith [hm.1, hsub1], by linarith [hm.2, hsub2]⟩
        rw [show L t₁ = γ_mid (3 * t₁ - 1) from bridgeLoop_mid_eq hξ hη (t_mid ht₁),
          show L t₂ = γ_mid (3 * t₂ - 1) from bridgeLoop_mid_eq hξ hη (t_mid ht₂)]
        exact hM_diam₂ (k - M) (by omega) (3 * t₁ - 1) (map_mid (map_3t ht₁))
          (3 * t₂ - 1) (map_mid (map_3t ht₂))
      · have t_right {t : ℝ} (ht : t ∈ Icc ((k : ℝ) / ((3 * M : ℕ) : ℝ))
            ((k + 1 : ℝ) / ((3 * M : ℕ) : ℝ))) : t ∈ Icc (2 / 3 : ℝ) 1 := by
          refine ⟨le_trans ?_ ht.1, ht.2.trans ((div_le_one h3M_pos).mpr
            (by exact_mod_cast (show k + 1 ≤ 3 * M by omega)))⟩
          rw [le_div_iff₀ h3M_pos]; push_cast
          linarith [show (2 * M : ℝ) ≤ k by exact_mod_cast (by omega : 2 * M ≤ k)]
        have map_rev {t : ℝ} (hm : 3 * t ∈ Icc ((k : ℝ) / M) ((k + 1 : ℝ) / M)) :
            3 - 3 * t ∈ Icc (((3 * M - (k + 1) : ℕ) : ℝ) / M)
              (((3 * M - (k + 1) : ℕ) + 1 : ℝ) / M) := by
          have hcast : ((3 * M - (k + 1) : ℕ) : ℝ) = 3 * (M : ℝ) - (k + 1) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [hcast]
          have hsub1 : (3 * (M : ℝ) - (k + 1)) / M = 3 - (k + 1 : ℝ) / M := by
            field_simp [hM_pos.ne']
          have hsub2 : (3 * (M : ℝ) - (k + 1) + 1) / M = 3 - (k : ℝ) / M := by
            field_simp [hM_pos.ne']; ring
          exact ⟨by linarith [hm.2, hsub1], by linarith [hm.1, hsub2]⟩
        rw [show L t₁ = γ₂ (3 - 3 * t₁) from bridgeLoop_right_eq hζ hθ (t_right ht₁),
          show L t₂ = γ₂ (3 - 3 * t₂) from bridgeLoop_right_eq hζ hθ (t_right ht₂)]
        exact hM_diam₃ (3 * M - (k + 1)) (by omega) (3 - 3 * t₁) (map_rev (map_3t ht₁))
          (3 - 3 * t₂) (map_rev (map_3t ht₂))
  let ξ' := spanAlt u₀ u₁ ξ
  let ζ' := spanAlt u₀ u₁ ζ
  let η' := spanAlt u₀ u₁ η
  let θ' := spanAlt u₀ u₁ θ
  obtain ⟨p₁, hp₁_norm, hp₁_orth⟩ := exists_unit_real_orth_three hrank u₀ ξ' ζ'
  obtain ⟨p₂, hp₂_norm, hp₂_orth⟩ := exists_unit_real_orth_three hrank u₀ η' θ'
  let P : ℝ × ℝ → H × H := fun x ↦
    (normVec ((1 - x.1) • (L x.2).1 + x.1 • p₁),
      normVec ((1 - x.1) • (L x.2).2 + x.1 • p₂))
  have hP_ne1 : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (1 - x.1) • (L x.2).1 + x.1 • p₁ ≠ 0 := fun x hx ↦
    one_sub_smul_add_smul_orth_ne_zero (hL_unit x.2 hx.2).1 hp₁_norm
      (hp₁_orth _ (bridgeLoop_mem_span u₀ u₁ ξ η ζ θ x.2).1) hx.1
  have hP_ne2 : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (1 - x.1) • (L x.2).2 + x.1 • p₂ ≠ 0 := fun x hx ↦
    one_sub_smul_add_smul_orth_ne_zero (hL_unit x.2 hx.2).2 hp₂_norm
      (hp₂_orth _ (bridgeLoop_mem_span u₀ u₁ ξ η ζ θ x.2).2) hx.1
  have hP_cont : ContinuousOn P (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    have hL1 : ContinuousOn (fun x : ℝ × ℝ ↦ (L x.2).1) (Icc 0 1 ×ˢ Icc 0 1) :=
      (continuous_fst.comp_continuousOn hL_cont).comp continuousOn_snd fun _ hx ↦ hx.2
    have hL2 : ContinuousOn (fun x : ℝ × ℝ ↦ (L x.2).2) (Icc 0 1 ×ˢ Icc 0 1) :=
      (continuous_snd.comp_continuousOn hL_cont).comp continuousOn_snd fun _ hx ↦ hx.2
    have hc1 : ContinuousOn (fun x : ℝ × ℝ ↦ (1 - x.1) • (L x.2).1 + x.1 • p₁)
        (Icc 0 1 ×ˢ Icc 0 1) :=
      ((continuousOn_const.sub continuousOn_fst).smul hL1).add
        (continuousOn_fst.smul continuousOn_const)
    have hc2 : ContinuousOn (fun x : ℝ × ℝ ↦ (1 - x.1) • (L x.2).2 + x.1 • p₂)
        (Icc 0 1 ×ˢ Icc 0 1) :=
      ((continuousOn_const.sub continuousOn_fst).smul hL2).add
        (continuousOn_fst.smul continuousOn_const)
    exact (continuousOn_normVec hc1 hP_ne1).prodMk (continuousOn_normVec hc2 hP_ne2)
  have hP_unit : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖(P x).1‖ = 1 ∧ ‖(P x).2‖ = 1 :=
    fun x hx ↦ ⟨normVec_norm (hP_ne1 x hx), normVec_norm (hP_ne2 x hx)⟩
  have hP_loop : ∀ s ∈ Icc (0 : ℝ) 1, P (s, 0) = P (s, 1) := fun s _ ↦ by
    simp [P, L, bridgeLoop_zero hu₀, bridgeLoop_one hu₀]
  have hP_top : ∀ t ∈ Icc (0 : ℝ) 1, P (1, t) = P (1, 0) := fun t _ ↦ by simp [P]
  have hP_bot (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : P (0, t) = L t := by
    ext <;> simp [P, normVec_of_norm_eq_one (hL_unit t ht).1,
      normVec_of_norm_eq_one (hL_unit t ht).2]
  have hP_diam : ∀ k < 3 * M, ∀ t₁ ∈ Icc ((k : ℝ) / ((3 * M : ℕ) : ℝ))
        ((k + 1 : ℝ) / ((3 * M : ℕ) : ℝ)),
      ∀ t₂ ∈ Icc ((k : ℝ) / ((3 * M : ℕ) : ℝ)) ((k + 1 : ℝ) / ((3 * M : ℕ) : ℝ)),
        hsDist (rankOne ℂ (P (0, t₁)).1 (P (0, t₁)).2)
          (rankOne ℂ (P (0, t₂)).1 (P (0, t₂)).2) < 1 / 2 := by
    intro k hk t₁ ht₁ t₂ ht₂
    have sub_icc {t : ℝ} (ht : t ∈ Icc ((k : ℝ) / ((3 * M : ℕ) : ℝ))
        ((k + 1 : ℝ) / ((3 * M : ℕ) : ℝ))) : t ∈ Icc (0 : ℝ) 1 :=
      ⟨le_trans (div_nonneg (Nat.cast_nonneg k) h3M_pos.le) ht.1,
        ht.2.trans ((div_le_one h3M_pos).mpr (by exact_mod_cast hk))⟩
    rw [hP_bot t₁ (sub_icc ht₁), hP_bot t₂ (sub_icc ht₂)]
    exact hL_diam k hk t₁ ht₁ t₂ ht₂
  have hw₀_bot : w₀ = fU (rankOne ℂ (P (0, 0)).1 (P (0, 0)).2) ∨
      w₀ = -fU (rankOne ℂ (P (0, 0)).1 (P (0, 0)).2) := by
    simpa [hP_bot 0 (by simp), L, bridgeLoop_zero hu₀] using hw₀
  have hhom := liftRange_homotopy_eq_self hfU_mem hfU_pair hP_cont hP_unit hP_loop hP_top
    (by omega : 1 ≤ 3 * M) hP_diam hw₀_bot
  let gL : ℕ → H →L[ℂ] H := fun k ↦
    rankOne ℂ (L ((k : ℝ) / ((3 * M : ℕ) : ℝ))).1 (L ((k : ℝ) / ((3 * M : ℕ) : ℝ))).2
  have hL_loop : liftRange fU gL w₀ (3 * M) = w₀ := by
    refine Eq.trans (liftRange_congr fun k hk ↦ ?_) hhom
    rw [hP_bot _ ⟨by positivity, (div_le_one h3M_pos).mpr (by exact_mod_cast hk)⟩]
  let g₁ : ℕ → H →L[ℂ] H := fun k ↦
    rankOne ℂ (γ₁ ((k : ℝ) / M)).1 (γ₁ ((k : ℝ) / M)).2
  let g_mid : ℕ → H →L[ℂ] H := fun k ↦
    rankOne ℂ (γ_mid ((k : ℝ) / M)).1 (γ_mid ((k : ℝ) / M)).2
  let g₂ : ℕ → H →L[ℂ] H := fun k ↦
    rankOne ℂ (γ₂ ((k : ℝ) / M)).1 (γ₂ ((k : ℝ) / M)).2
  have hL_seg1 : ∀ k ≤ M, gL k = g₁ k := by
    intro k hk
    have hle : (k : ℝ) / ((3 * M : ℕ) : ℝ) ≤ 1 / 3 := by
      rw [div_le_iff₀ h3M_pos]; push_cast
      linarith [show (k : ℝ) ≤ M by exact_mod_cast hk]
    have h3 : 3 * ((k : ℝ) / ((3 * M : ℕ) : ℝ)) = (k : ℝ) / M := by push_cast; ring
    simp only [gL, g₁, L, γ₁]
    rw [bridgeLoop, ite_eq_left hle, h3]
  have hL_seg2 : ∀ i ≤ M, gL (M + i) = g_mid i := by
    intro i hi
    have hlo : (1 / 3 : ℝ) ≤ ((M + i : ℕ) : ℝ) / ((3 * M : ℕ) : ℝ) := by
      rw [le_div_iff₀ h3M_pos]; push_cast; linarith [show (0 : ℝ) ≤ i by positivity]
    have hhi : ((M + i : ℕ) : ℝ) / ((3 * M : ℕ) : ℝ) ≤ 2 / 3 := by
      rw [div_le_iff₀ h3M_pos]; push_cast; linarith [show (i : ℝ) ≤ M by exact_mod_cast hi]
    have h3 : 3 * (((M + i : ℕ) : ℝ) / ((3 * M : ℕ) : ℝ)) - 1 = (i : ℝ) / M := by
      push_cast; field_simp [hM_pos.ne']; ring
    simp only [gL, g_mid, L]
    rw [bridgeLoop_mid_eq hξ hη ⟨hlo, hhi⟩, h3]
  have hL_seg3 : ∀ i ≤ M, gL (2 * M + i) = g₂ (M - i) := by
    intro i hi
    have hlo : (2 / 3 : ℝ) ≤ ((2 * M + i : ℕ) : ℝ) / ((3 * M : ℕ) : ℝ) := by
      rw [le_div_iff₀ h3M_pos]; push_cast; linarith [show (0 : ℝ) ≤ i by positivity]
    have hhi : ((2 * M + i : ℕ) : ℝ) / ((3 * M : ℕ) : ℝ) ≤ 1 :=
      (div_le_one h3M_pos).mpr (by exact_mod_cast (show 2 * M + i ≤ 3 * M by omega))
    have h3 : 3 - 3 * (((2 * M + i : ℕ) : ℝ) / ((3 * M : ℕ) : ℝ)) =
        ((M - i : ℕ) : ℝ) / M := by
      rw [Nat.cast_sub hi]; push_cast; field_simp [hM_pos.ne']; ring
    simp only [gL, g₂, L]
    rw [bridgeLoop_right_eq hζ hθ ⟨hlo, hhi⟩, h3]
  have hw₁_eq : liftRange fU gL w₀ M = g_S u₀ u₁ hu₀ hu₁ horth fU w₀ ξ η hξ hη := by
    rw [liftRange_congr hL_seg1]
    have hw₀' : w₀ = fU (rankOne ℂ (γ₁ 0).1 (γ₁ 0).2) ∨
        w₀ = -fU (rankOne ℂ (γ₁ 0).1 (γ₁ 0).2) := by
      simpa [γ₁, pairPath, canonicalPath_zero hu₀] using hw₀
    exact (liftCurve_eq_of_diam hfU_mem hfU_pair hγ₁ hγ₁_u hw₀' hM hM_diam₁).symm
  set w₁ := g_S u₀ u₁ hu₀ hu₁ horth fU w₀ ξ η hξ hη
  have hw₁_mem : w₁ = fU (g_mid 0) ∨ w₁ = -fU (g_mid 0) := by
    simpa [g_mid, γ_mid, arc_zero hξ, arc_zero hη] using g_S_mem hu₀ hu₁ horth hw₀ hξ hη
  have hmid_lift : ∀ j, 1 ≤ j → j ≤ M →
      liftRange fU g_mid w₁ j = liftStep fU w₁ (g_mid j) := by
    intro j hj1 hjM
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · simp
      · rw [liftRange_succ, ih hj_pos (Nat.le_of_lt hjM)]
        have hj_icc : (j : ℝ) / M ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast (Nat.le_of_lt hjM))⟩
        have hj1_icc : ((j + 1 : ℕ) : ℝ) / M ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hjM)⟩
        have hg_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
            rankOne ℂ (γ_mid t).1 (γ_mid t).2 ∈ Umin H :=
          mem_Umin_iff.mpr ⟨_, _, (hγ_mid_u t ht).1, (hγ_mid_u t ht).2, rfl⟩
        have hdist0 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
            hsDist (g_mid 0) (rankOne ℂ (γ_mid t).1 (γ_mid t).2) < 1 / 2 := by
          rw [show g_mid 0 = rankOne ℂ ξ η by simp [g_mid, γ_mid, arc_zero hξ, arc_zero hη]]
          have hle := hsDist_rankOne_le (ξ := ξ) (η := η) (ζ := (γ_mid t).1) (θ := (γ_mid t).2)
            hη (hγ_mid_u t ht).1
          have h1 := norm_arc_sub_lt hξ hζ hξζ ht
          have h2 := norm_arc_sub_lt hη hθ hηθ ht
          rw [norm_sub_rev] at h1 h2
          dsimp [γ_mid] at hle
          linarith
        have hj_step : hsDist (g_mid j) (g_mid (j + 1)) < 1 / 2 := by
          have hleft : (j : ℝ) / M ∈ Icc ((j : ℝ) / M) ((j + 1 : ℝ) / M) :=
            ⟨le_refl _, div_le_div_of_nonneg_right (by linarith) hM_pos.le⟩
          have hright : ((j + 1 : ℕ) : ℝ) / M ∈ Icc ((j : ℝ) / M) ((j + 1 : ℝ) / M) := by
            push_cast; exact ⟨div_le_div_of_nonneg_right (by linarith) hM_pos.le, le_refl _⟩
          exact hM_diam₂ j hjM _ hleft _ hright
        exact liftStep_triangle hfU_mem hfU_pair (hg_mem (by simp)) (hg_mem hj_icc)
          (hg_mem hj1_icc) hw₁_mem (hdist0 hj_icc) hj_step
          (lt_trans (hdist0 hj1_icc) (by norm_num))
  have hw₂_eq : liftRange fU (fun i ↦ gL (M + i)) w₁ M = liftStep fU w₁ (rankOne ℂ ζ θ) := by
    rw [liftRange_congr hL_seg2, hmid_lift M hM (le_refl M)]
    simp [g_mid, γ_mid, div_self hM_pos.ne', arc_one hζ, arc_one hθ]
  set w₂ := liftStep fU w₁ (rankOne ℂ ζ θ)
  have hloop_split : liftRange fU (fun i ↦ g₂ (M - i)) w₂ M = w₀ := by
    have h2M : ∀ k, 2 * M + k = (M + M) + k := fun k ↦ by omega
    simp_rw [← liftRange_congr hL_seg3, h2M]
    rw [← hw₂_eq, ← hw₁_eq, ← liftRange_add, ← liftRange_add]
    simpa [show M + M + M = 3 * M by omega] using hL_loop
  set v := g_S u₀ u₁ hu₀ hu₁ horth fU w₀ ζ θ hζ hθ
  have hv_eq : v = liftRange fU g₂ w₀ M := by
    have hw₀' : w₀ = fU (rankOne ℂ (γ₂ 0).1 (γ₂ 0).2) ∨
        w₀ = -fU (rankOne ℂ (γ₂ 0).1 (γ₂ 0).2) := by
      simpa [γ₂, pairPath, canonicalPath_zero hu₀] using hw₀
    exact liftCurve_eq_of_diam hfU_mem hfU_pair hγ₂ hγ₂_u hw₀' hM hM_diam₃
  have hg₂_mem : ∀ i ≤ M, g₂ i ∈ Umin H := fun i hi ↦ by
    have hi_icc : (i : ℝ) / M ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hi)⟩
    exact mem_Umin_iff.mpr ⟨_, _, (hγ₂_u _ hi_icc).1, (hγ₂_u _ hi_icc).2, rfl⟩
  have hg₂_step : ∀ i < M, hsDist (g₂ i) (g₂ (i + 1)) < 1 := fun i hi ↦ by
    have hleft : (i : ℝ) / M ∈ Icc ((i : ℝ) / M) ((i + 1 : ℝ) / M) :=
      ⟨le_refl _, div_le_div_of_nonneg_right (by linarith) hM_pos.le⟩
    have hright : ((i + 1 : ℕ) : ℝ) / M ∈ Icc ((i : ℝ) / M) ((i + 1 : ℝ) / M) := by
      push_cast; exact ⟨div_le_div_of_nonneg_right (by linarith) hM_pos.le, le_refl _⟩
    exact lt_trans (hM_diam₃ i hi _ hleft _ hright) (by norm_num)
  have hv_mem : v = fU (rankOne ℂ ζ θ) ∨ v = -fU (rankOne ℂ ζ θ) :=
    g_S_mem hu₀ hu₁ horth hw₀ hζ hθ
  have hw₂_mem : w₂ = fU (rankOne ℂ ζ θ) ∨ w₂ = -fU (rankOne ℂ ζ θ) :=
    liftStep_mem fU w₁ (rankOne ℂ ζ θ)
  have hv_eq_w₂ : v = w₂ := by
    by_contra hne
    have hw₂_neg : w₂ = -v := by
      rcases hv_mem with hv1 | hv1 <;> rcases hw₂_mem with hw1 | hw1
      · exact absurd (hv1.trans hw1.symm) hne
      · simp [hv1, hw1]
      · simp [hv1, hw1]
      · exact absurd (hv1.trans hw1.symm) hne
    have hg₂_rev_mem : ∀ i ≤ M, g₂ (M - i) ∈ Umin H := fun i _ ↦ hg₂_mem (M - i) (Nat.sub_le M i)
    have hg₂_rev_step : ∀ i < M, hsDist (g₂ (M - i)) (g₂ (M - (i + 1))) < 1 := by
      intro i hi
      rw [hsDist_symm]
      have hsucc : M - (i + 1) + 1 = M - i := by omega
      rw [← hsucc]
      exact hg₂_step (M - (i + 1)) (by omega)
    have hg₂_M : g₂ (M - 0) = rankOne ℂ ζ θ := by
      simp [g₂, γ₂, div_self hM_pos.ne', pairPath, canonicalPath_one hζ, canonicalPath_one hθ]
    have hv_rev : liftRange fU (fun i ↦ g₂ (M - i)) v M = w₀ := by
      rw [hv_eq]
      exact liftRange_reverse hfU_mem hfU_pair hg₂_mem
        (by simpa [g₂, γ₂, pairPath, canonicalPath_zero hu₀] using hw₀) hg₂_step
    have hw₀_neg : w₀ = -w₀ := by
      calc w₀ = liftRange fU (fun i ↦ g₂ (M - i)) (-v) M := by rw [← hw₂_neg, hloop_split]
        _ = -liftRange fU (fun i ↦ g₂ (M - i)) v M :=
          liftRange_neg hfU_mem hfU_pair hg₂_rev_mem (by rwa [hg₂_M]) hg₂_rev_step
        _ = -w₀ := by rw [hv_rev]
    have hw₀_Umin : w₀ ∈ Umin H := by
      rcases hw₀ with rfl | rfl
      · exact hfU_mem _ (mem_Umin_iff.mpr ⟨u₀, u₀, hu₀, hu₀, rfl⟩)
      · exact neg_mem_Umin (hfU_mem _ (mem_Umin_iff.mpr ⟨u₀, u₀, hu₀, hu₀, rfl⟩))
    have h2 := hsDist_neg_self hw₀_Umin
    nth_rw 1 [← hw₀_neg] at h2
    rw [hsDist_self] at h2
    norm_num at h2
  refine ⟨hv_eq_w₂, ?_⟩
  rw [hv_eq_w₂]
  have hξ_mem : rankOne ℂ ξ η ∈ Umin H := mem_Umin_iff.mpr ⟨ξ, η, hξ, hη, rfl⟩
  have hζ_mem : rankOne ℂ ζ θ ∈ Umin H := mem_Umin_iff.mpr ⟨ζ, θ, hζ, hθ, rfl⟩
  have hw₁_Umin : w₁ = fU (rankOne ℂ ξ η) ∨ w₁ = -fU (rankOne ℂ ξ η) :=
    g_S_mem hu₀ hu₁ horth hw₀ hξ hη
  have hdist_small : hsDist (rankOne ℂ ξ η) (rankOne ℂ ζ θ) < 1 := by
    have hle := hsDist_rankOne_le (ξ := ξ) (η := η) (ζ := ζ) (θ := θ) hη hζ
    linarith
  rw [hsDist_liftStep hfU_pair hξ_mem hζ_mem hw₁_Umin hdist_small]
  exact hsDist_rankOne_le hη hζ

private lemma norm_exp_ofReal_mul_I_sub_one_le (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |t| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have htrig := Real.sin_sq_add_cos_sq t
    have hhalf := Real.sin_sq_add_cos_sq (t / 2)
    have hcos2 : Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 := by
      simpa [two_mul] using Real.cos_two_mul' (t / 2)
    have hsin_le : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
      simpa [← sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (@Real.abs_sin_le_abs (t / 2)) 2
    rw [sq_abs]
    nlinarith
  nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - 1), abs_nonneg t]

private lemma g_S_unit_smul {u₀ u₁ : H} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (horth : ⟪u₀, u₁⟫_ℂ = 0)
    (hrank : 2 ≤ Module.rank ℂ H) {fU : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hfU_mem : ∀ e ∈ Umin H, fU e ∈ Umin H)
    (hfU_pair : ∀ e ∈ Umin H, ∀ v ∈ Umin H,
      (hsDist (fU e) (fU v) = hsDist e v ∧ hsDist (fU e) (-fU v) = hsDist e (-v)) ∨
      (hsDist (fU e) (fU v) = hsDist e (-v) ∧ hsDist (fU e) (-fU v) = hsDist e v))
    {w₀ : H →L[ℂ] H} (hw₀ : w₀ = fU (rankOne ℂ u₀ u₀) ∨ w₀ = -fU (rankOne ℂ u₀ u₀))
    {ξ η : H} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) {lam : ℂ} (hlam : ‖lam‖ = 1) :
    g_S u₀ u₁ hu₀ hu₁ horth fU w₀ (lam • ξ) (lam • η)
        (by simp [norm_smul, hlam, hξ]) (by simp [norm_smul, hlam, hη]) =
      g_S u₀ u₁ hu₀ hu₁ horth fU w₀ ξ η hξ hη := by
  let θ : ℝ := Complex.arg lam
  have hlam_eq : Complex.exp ((θ : ℂ) * Complex.I) = lam := by
    simpa [θ, hlam] using Complex.norm_mul_exp_arg_mul_I lam
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (max 1 (12 * |θ|))
  have hK : 1 ≤ K := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hK_gt).le
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hstep_norm : |θ| / K < 1 / 12 := by
    have h1 : 12 * |θ| < K := lt_of_le_of_lt (le_max_right _ _) hK_gt
    rw [div_lt_iff₀ hK_pos]; linarith
  let lamK : ℕ → ℂ := fun k ↦ Complex.exp ((((k : ℝ) / K * θ : ℝ) : ℂ) * Complex.I)
  have hlamK_norm (k : ℕ) : ‖lamK k‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hrankOne_smul (k : ℕ) :
      rankOne ℂ (lamK k • ξ) (lamK k • η) = rankOne ℂ ξ η := by
    ext x
    simp only [rankOne_apply, inner_smul_left, smul_smul]
    have hmul : lamK k * starRingEnd ℂ (lamK k) = 1 := by
      rw [mul_comm, Complex.conj_mul', hlamK_norm k]; simp
    rw [mul_right_comm, mul_comm _ (lamK k), hmul, one_mul]
  have hind : ∀ k : ℕ,
      g_S u₀ u₁ hu₀ hu₁ horth fU w₀ (lamK k • ξ) (lamK k • η)
          (by simp [norm_smul, hlamK_norm k, hξ])
          (by simp [norm_smul, hlamK_norm k, hη]) =
        g_S u₀ u₁ hu₀ hu₁ horth fU w₀ ξ η hξ hη := by
    intro k
    induction k with
    | zero =>
      have h0 : lamK 0 = 1 := by simp [lamK]
      simp_rw [h0, one_smul]
    | succ k ih =>
      have hdiff_c : lamK (k + 1) - lamK k =
          lamK k * (Complex.exp (((θ / K : ℝ) : ℂ) * Complex.I) - 1) := by
        dsimp [lamK]
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 2; push_cast; ring
      have hdiff_lt : ‖lamK (k + 1) - lamK k‖ < 1 / 12 := by
        rw [hdiff_c, norm_mul, hlamK_norm k, one_mul]
        have hle := norm_exp_ofReal_mul_I_sub_one_le (θ / K)
        rw [abs_div, abs_of_pos hK_pos] at hle
        exact hle.trans_lt hstep_norm
      have hξ_step : ‖lamK k • ξ - lamK (k + 1) • ξ‖ < 1 / 12 := by
        rwa [← sub_smul, norm_smul, hξ, mul_one, norm_sub_rev]
      have hη_step : ‖lamK k • η - lamK (k + 1) • η‖ < 1 / 12 := by
        rwa [← sub_smul, norm_smul, hη, mul_one, norm_sub_rev]
      have hgs := (g_S_step hu₀ hu₁ horth hrank hfU_mem hfU_pair hw₀
        (by simp [norm_smul, hlamK_norm k, hξ]) (by simp [norm_smul, hlamK_norm k, hη])
        (by simp [norm_smul, hlamK_norm (k + 1), hξ])
        (by simp [norm_smul, hlamK_norm (k + 1), hη]) hξ_step hη_step).1
      rw [hgs, ih, hrankOne_smul (k + 1)]
      rcases g_S_mem hu₀ hu₁ horth hw₀ hξ hη with h | h
      · rw [h, liftStep_def, ite_eq_left (by simp)]
      · have h2 : hsDist (-fU (rankOne ℂ ξ η)) (fU (rankOne ℂ ξ η)) = 2 := by
          rw [hsDist_neg_left,
            hsDist_neg_self (hfU_mem _ (mem_Umin_iff.mpr ⟨ξ, η, hξ, hη, rfl⟩))]
        rw [h, liftStep_def, ite_eq_right (by linarith)]
  have hK_eq : lamK K = lam := by
    have hdiv : (K : ℝ) / K * θ = θ := by field_simp [hK_pos.ne']
    dsimp only [lamK]
    rwa [hdiv]
  simpa [hK_eq] using hind K

private lemma g_S_eq_of_rankOne_eq {u₀ u₁ : H} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    (horth : ⟪u₀, u₁⟫_ℂ = 0) (hrank : 2 ≤ Module.rank ℂ H) {fU : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hfU_mem : ∀ e ∈ Umin H, fU e ∈ Umin H)
    (hfU_pair : ∀ e ∈ Umin H, ∀ v ∈ Umin H,
      (hsDist (fU e) (fU v) = hsDist e v ∧ hsDist (fU e) (-fU v) = hsDist e (-v)) ∨
      (hsDist (fU e) (fU v) = hsDist e (-v) ∧ hsDist (fU e) (-fU v) = hsDist e v))
    {w₀ : H →L[ℂ] H} (hw₀ : w₀ = fU (rankOne ℂ u₀ u₀) ∨ w₀ = -fU (rankOne ℂ u₀ u₀))
    {ξ₁ η₁ ξ₂ η₂ : H} (hξ₁ : ‖ξ₁‖ = 1) (hη₁ : ‖η₁‖ = 1) (hξ₂ : ‖ξ₂‖ = 1) (hη₂ : ‖η₂‖ = 1)
    (heq : rankOne ℂ ξ₁ η₁ = rankOne ℂ ξ₂ η₂) :
    g_S u₀ u₁ hu₀ hu₁ horth fU w₀ ξ₁ η₁ hξ₁ hη₁ =
      g_S u₀ u₁ hu₀ hu₁ horth fU w₀ ξ₂ η₂ hξ₂ hη₂ := by
  have hξ_eq : ξ₁ = ⟪η₂, η₁⟫_ℂ • ξ₂ := by
    have h := DFunLike.congr_fun heq η₁
    simpa [rankOne_apply, inner_self_eq_norm_sq_to_K, hη₁] using h
  set lam : ℂ := ⟪η₂, η₁⟫_ℂ
  have hlam : ‖lam‖ = 1 := by
    have hn := congrArg norm hξ_eq
    rw [norm_smul, hξ₁, hξ₂, mul_one] at hn
    exact hn.symm
  have hη_eq : η₁ = lam • η₂ := by
    have hadj := DFunLike.congr_fun (congrArg ContinuousLinearMap.adjoint heq) ξ₂
    simp only [InnerProductSpace.adjoint_rankOne, rankOne_apply, hξ_eq, inner_smul_left,
      inner_self_eq_norm_sq_to_K, hξ₂] at hadj
    simp only [Complex.coe_algebraMap, one_pow, Complex.ofReal_one, mul_one, one_smul] at hadj
    have hmul : lam * starRingEnd ℂ lam = 1 := by
      rw [mul_comm, Complex.conj_mul', hlam]; simp
    have h1 := congrArg (lam • ·) hadj
    simpa [smul_smul, hmul] using h1
  have hcongr : ∀ {ξ₁' η₁' ξ₂' η₂' : H} (hξ₁' : ‖ξ₁'‖ = 1) (hη₁' : ‖η₁'‖ = 1)
      (hξ₂' : ‖ξ₂'‖ = 1) (hη₂' : ‖η₂'‖ = 1), ξ₁' = ξ₂' → η₁' = η₂' →
      g_S u₀ u₁ hu₀ hu₁ horth fU w₀ ξ₁' η₁' hξ₁' hη₁' =
        g_S u₀ u₁ hu₀ hu₁ horth fU w₀ ξ₂' η₂' hξ₂' hη₂' := by
    rintro _ _ _ _ _ _ _ _ rfl rfl; rfl
  exact (hcongr hξ₁ hη₁ (by simp [norm_smul, hlam, hξ₂]) (by simp [norm_smul, hlam, hη₂])
    hξ_eq hη_eq).trans (g_S_unit_smul hu₀ hu₁ horth hrank hfU_mem hfU_pair hw₀ hξ₂ hη₂ hlam)

private def gOp (u₀ u₁ : H) (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (horth : ⟪u₀, u₁⟫_ℂ = 0)
    (fU : (H →L[ℂ] H) → (H →L[ℂ] H)) (w₀ : H →L[ℂ] H) (e : H →L[ℂ] H) : H →L[ℂ] H := by
  classical
  exact (if he : e ∈ Umin H then
    let h := mem_Umin_iff.mp he
    let ξ := Classical.choose h
    let η := Classical.choose (Classical.choose_spec h)
    let hspec := Classical.choose_spec (Classical.choose_spec h)
    g_S u₀ u₁ hu₀ hu₁ horth fU w₀ ξ η hspec.1 hspec.2.1
  else
    fU e)

private lemma gOp_rankOne {u₀ u₁ : H} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (horth : ⟪u₀, u₁⟫_ℂ = 0)
    (hrank : 2 ≤ Module.rank ℂ H) {fU : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hfU_mem : ∀ e ∈ Umin H, fU e ∈ Umin H)
    (hfU_pair : ∀ e ∈ Umin H, ∀ v ∈ Umin H,
      (hsDist (fU e) (fU v) = hsDist e v ∧ hsDist (fU e) (-fU v) = hsDist e (-v)) ∨
      (hsDist (fU e) (fU v) = hsDist e (-v) ∧ hsDist (fU e) (-fU v) = hsDist e v))
    {w₀ : H →L[ℂ] H} (hw₀ : w₀ = fU (rankOne ℂ u₀ u₀) ∨ w₀ = -fU (rankOne ℂ u₀ u₀))
    {ξ η : H} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    gOp u₀ u₁ hu₀ hu₁ horth fU w₀ (rankOne ℂ ξ η) =
      g_S u₀ u₁ hu₀ hu₁ horth fU w₀ ξ η hξ hη := by
  classical
  have he : rankOne ℂ ξ η ∈ Umin H := mem_Umin_iff.mpr ⟨ξ, η, hξ, hη, rfl⟩
  rw [gOp, dite_eq_left he]
  have hspec := Classical.choose_spec (Classical.choose_spec (mem_Umin_iff.mp he))
  exact g_S_eq_of_rankOne_eq hu₀ hu₁ horth hrank hfU_mem hfU_pair hw₀ hspec.1 hspec.2.1 hξ hη
    hspec.2.2.symm

private lemma gOp_mem {u₀ u₁ : H} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (horth : ⟪u₀, u₁⟫_ℂ = 0)
    {fU : (H →L[ℂ] H) → (H →L[ℂ] H)} {w₀ : H →L[ℂ] H}
    (hw₀ : w₀ = fU (rankOne ℂ u₀ u₀) ∨ w₀ = -fU (rankOne ℂ u₀ u₀))
    {e : H →L[ℂ] H} (he : e ∈ Umin H) :
    gOp u₀ u₁ hu₀ hu₁ horth fU w₀ e = fU e ∨ gOp u₀ u₁ hu₀ hu₁ horth fU w₀ e = -fU e := by
  classical
  rw [gOp, dite_eq_left he]
  have hspec := Classical.choose_spec (Classical.choose_spec (mem_Umin_iff.mp he))
  rcases g_S_mem hu₀ hu₁ horth hw₀ hspec.1 hspec.2.1 with h | h
  · left; exact h.trans (congrArg fU hspec.2.2.symm)
  · right; exact h.trans (congrArg (fun x ↦ -fU x) hspec.2.2.symm)

private lemma gOp_mapsTo {u₀ u₁ : H} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (horth : ⟪u₀, u₁⟫_ℂ = 0)
    {fU : (H →L[ℂ] H) → (H →L[ℂ] H)} (hfU_mem : ∀ e ∈ Umin H, fU e ∈ Umin H) {w₀ : H →L[ℂ] H}
    (hw₀ : w₀ = fU (rankOne ℂ u₀ u₀) ∨ w₀ = -fU (rankOne ℂ u₀ u₀)) :
    Set.MapsTo (gOp u₀ u₁ hu₀ hu₁ horth fU w₀) (Umin H) (Umin H) := by
  intro e he
  rcases gOp_mem hu₀ hu₁ horth hw₀ he with h | h
  · rw [h]; exact hfU_mem e he
  · rw [h]; exact neg_mem_Umin (hfU_mem e he)

end CurveLifting

/-! ### Section 3: Non-vanishing Trace Continuity, Surjectivity, and Rigidity -/

section OrientationSign

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def nonorthWeight (a b : H) : ℝ := by
  classical exact if (⟪a, b⟫_ℂ).im = 0 then 1 else 0

private def nonorthArc (a b : H) (t : ℝ) : H :=
  normVec ((1 - t) • a + t • b + (nonorthWeight a b * t * (1 - t)) • (Complex.I • a))

private lemma inner_nonorthArc_seg_ne_zero {a b : H} (ha : ‖a‖ = 1) (hab : ⟪a, b⟫_ℂ ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ⟪a, (1 - t) • a + t • b + (nonorthWeight a b * t * (1 - t)) • (Complex.I • a)⟫_ℂ ≠ 0 := by
  classical
  have hid : ⟪a, (1 - t) • a + t • b +
      (nonorthWeight a b * t * (1 - t)) • (Complex.I • a)⟫_ℂ =
      ((1 - t : ℝ) : ℂ) + (t : ℂ) * ⟪a, b⟫_ℂ +
        ((nonorthWeight a b * t * (1 - t) : ℝ) : ℂ) * Complex.I := by
    rw [inner_add_right, inner_add_right, ← Complex.coe_smul, ← Complex.coe_smul,
      ← Complex.coe_smul, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_self_eq_norm_sq_to_K, ha]
    simp
  rw [hid]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · simpa using hab
  have him : (((1 - t : ℝ) : ℂ) + (t : ℂ) * ⟪a, b⟫_ℂ +
      ((nonorthWeight a b * t * (1 - t) : ℝ) : ℂ) * Complex.I).im =
      t * (⟪a, b⟫_ℂ).im + nonorthWeight a b * t * (1 - t) := by
    simp [Complex.add_im, Complex.mul_im]
  intro h0
  have him0 := congrArg Complex.im h0
  rw [him, Complex.zero_im] at him0
  by_cases him_z : (⟪a, b⟫_ℂ).im = 0
  · have hr : nonorthWeight a b = 1 := by rw [nonorthWeight, ite_eq_left him_z]
    rw [hr, him_z] at him0
    nlinarith [mul_pos ht_pos (sub_pos.mpr ht_lt)]
  · have hr : nonorthWeight a b = 0 := by rw [nonorthWeight, ite_eq_right him_z]
    rw [hr] at him0
    have hmul : t * (⟪a, b⟫_ℂ).im = 0 := by linarith
    exact (mul_ne_zero ht_pos.ne' him_z) hmul

private lemma nonorthArc_seg_ne_zero {a b : H} (ha : ‖a‖ = 1) (hab : ⟪a, b⟫_ℂ ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • a + t • b + (nonorthWeight a b * t * (1 - t)) • (Complex.I • a) ≠ 0 := by
  intro h0
  apply inner_nonorthArc_seg_ne_zero ha hab ht
  rw [h0, inner_zero_right]

private lemma nonorthArc_continuousOn {a b : H} (ha : ‖a‖ = 1) (hab : ⟪a, b⟫_ℂ ≠ 0) :
    ContinuousOn (nonorthArc a b) (Icc (0 : ℝ) 1) := by
  refine continuousOn_normVec ?_ (fun t ht ↦ nonorthArc_seg_ne_zero ha hab ht)
  fun_prop

private lemma nonorthArc_norm {a b : H} (ha : ‖a‖ = 1) (hab : ⟪a, b⟫_ℂ ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖nonorthArc a b t‖ = 1 :=
  normVec_norm (nonorthArc_seg_ne_zero ha hab ht)

private lemma nonorthArc_zero {a b : H} (ha : ‖a‖ = 1) : nonorthArc a b 0 = a := by
  simp [nonorthArc, normVec_of_norm_eq_one ha]

private lemma nonorthArc_one {a b : H} (hb : ‖b‖ = 1) : nonorthArc a b 1 = b := by
  simp [nonorthArc, normVec_of_norm_eq_one hb]

private lemma inner_nonorthArc_ne_zero {a b : H} (ha : ‖a‖ = 1) (hab : ⟪a, b⟫_ℂ ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ⟪a, nonorthArc a b t⟫_ℂ ≠ 0 := by
  have hne := nonorthArc_seg_ne_zero ha hab ht
  rw [nonorthArc, normVec, ← Complex.coe_smul, inner_smul_right]
  refine mul_ne_zero ?_ (inner_nonorthArc_seg_ne_zero ha hab ht)
  exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hne))

private lemma rankOneZ_neg_left [CompleteSpace H] (e v : H →L[ℂ] H) :
    rankOneZ (-e) v = -rankOneZ e v := by
  rw [rankOneZ_def, rankOneZ_def, map_neg, ContinuousLinearMap.neg_comp,
    ContinuousLinearMap.operatorTrace_neg]

private lemma rankOneZ_neg_right [CompleteSpace H] (e v : H →L[ℂ] H) :
    rankOneZ e (-v) = -rankOneZ e v := by
  rw [rankOneZ_def, rankOneZ_def, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.operatorTrace_neg]

private lemma rankOneZ_self_eq_one [CompleteSpace H] {e : H →L[ℂ] H} (he : e ∈ Umin H) :
    rankOneZ e e = 1 := by
  obtain ⟨ξ, η, hξ, hη, rfl⟩ := mem_Umin_iff.mp he
  rw [rankOneZ_rankOne, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hξ, hη]
  norm_num

private lemma gOp_rankOneZ [CompleteSpace H] {u₀ u₁ : H} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    (horth : ⟪u₀, u₁⟫_ℂ = 0) (hrank : 2 ≤ Module.rank ℂ H)
    {fU : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hfU_mem : ∀ e ∈ Umin H, fU e ∈ Umin H)
    (hfU_pair : ∀ e ∈ Umin H, ∀ v ∈ Umin H,
      (hsDist (fU e) (fU v) = hsDist e v ∧ hsDist (fU e) (-fU v) = hsDist e (-v)) ∨
      (hsDist (fU e) (fU v) = hsDist e (-v) ∧ hsDist (fU e) (-fU v) = hsDist e v))
    {w₀ : H →L[ℂ] H} (hw₀ : w₀ = fU (rankOne ℂ u₀ u₀) ∨ w₀ = -fU (rankOne ℂ u₀ u₀))
    (σ : Bool)
    (hZ_dich : ∀ e ∈ Umin H, ∀ v ∈ Umin H,
      rankOneZ (fU e) (fU v) = conjBool σ (rankOneZ e v) ∨
        rankOneZ (fU e) (fU v) = -conjBool σ (rankOneZ e v))
    {e v : H →L[ℂ] H} (he : e ∈ Umin H) (hv : v ∈ Umin H) :
    rankOneZ (gOp u₀ u₁ hu₀ hu₁ horth fU w₀ e) (gOp u₀ u₁ hu₀ hu₁ horth fU w₀ v) =
      conjBool σ (rankOneZ e v) := by
  let g := gOp u₀ u₁ hu₀ hu₁ horth fU w₀
  have hg_maps : Set.MapsTo g (Umin H) (Umin H) := gOp_mapsTo hu₀ hu₁ horth hfU_mem hw₀
  have hg_dich (u : H →L[ℂ] H) (hu : u ∈ Umin H) :
      rankOneZ (g e) (g u) = conjBool σ (rankOneZ e u) ∨
        rankOneZ (g e) (g u) = -conjBool σ (rankOneZ e u) := by
    rcases gOp_mem (fU := fU) hu₀ hu₁ horth hw₀ he with hge | hge <;>
      rcases gOp_mem (fU := fU) hu₀ hu₁ horth hw₀ hu with hgu | hgu <;>
      rcases hZ_dich e he u hu with hz | hz
    · exact Or.inl (by simp [g, hge, hgu, hz])
    · exact Or.inr (by simp [g, hge, hgu, hz])
    · exact Or.inr (by simp [g, hge, hgu, rankOneZ_neg_right, hz])
    · exact Or.inl (by simp [g, hge, hgu, rankOneZ_neg_right, hz])
    · exact Or.inr (by simp [g, hge, hgu, rankOneZ_neg_left, hz])
    · exact Or.inl (by simp [g, hge, hgu, rankOneZ_neg_left, hz])
    · exact Or.inl (by simp [g, hge, hgu, rankOneZ_neg_left, rankOneZ_neg_right, hz])
    · exact Or.inr (by simp [g, hge, hgu, rankOneZ_neg_left, rankOneZ_neg_right, hz])
  by_cases hz0 : rankOneZ e v = 0
  · have hcz : conjBool σ (rankOneZ e v) = 0 := (conjBool_eq_zero_iff σ _).mpr hz0
    rcases hg_dich v hv with h | h <;> [rw [h, hcz]; rw [h, hcz, neg_zero]]
  obtain ⟨ξ, η, hξ, hη, rfl⟩ := mem_Umin_iff.mp he
  obtain ⟨ζ, θ, hζ, hθ, rfl⟩ := mem_Umin_iff.mp hv
  rw [rankOneZ_rankOne] at hz0
  have hξζ : ⟪ξ, ζ⟫_ℂ ≠ 0 := left_ne_zero_of_mul hz0
  have hθη : ⟪θ, η⟫_ℂ ≠ 0 := right_ne_zero_of_mul hz0
  have hηθ : ⟪η, θ⟫_ℂ ≠ 0 := by
    intro h0
    apply hθη
    rw [← inner_conj_symm, h0, map_zero]
  let γ₁ : ℝ → H := nonorthArc ξ ζ
  let γ₂ : ℝ → H := nonorthArc η θ
  let u : ℝ → H →L[ℂ] H := fun t ↦ rankOne ℂ (γ₁ t) (γ₂ t)
  have hu_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : u t ∈ Umin H :=
    mem_Umin_iff.mpr ⟨γ₁ t, γ₂ t, nonorthArc_norm hξ hξζ ht, nonorthArc_norm hη hηθ ht, rfl⟩
  have hu0 : u 0 = rankOne ℂ ξ η := by
    simp [u, γ₁, γ₂, nonorthArc_zero hξ, nonorthArc_zero hη]
  have hu1 : u 1 = rankOne ℂ ζ θ := by
    simp [u, γ₁, γ₂, nonorthArc_one hζ, nonorthArc_one hθ]
  have hzu_ne {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : rankOneZ (rankOne ℂ ξ η) (u t) ≠ 0 := by
    rw [show u t = rankOne ℂ (γ₁ t) (γ₂ t) from rfl, rankOneZ_rankOne]
    refine mul_ne_zero (inner_nonorthArc_ne_zero hξ hξζ ht) ?_
    rw [← inner_conj_symm]
    exact star_ne_zero.mpr (inner_nonorthArc_ne_zero hη hηθ ht)
  have hc_ne {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      conjBool σ (rankOneZ (rankOne ℂ ξ η) (u t)) ≠ 0 :=
    (conjBool_eq_zero_iff σ (rankOneZ (rankOne ℂ ξ η) (u t))).not.mpr (hzu_ne ht)
  let ψ : ℝ → ℝ := fun t ↦
    (rankOneZ (g (rankOne ℂ ξ η)) (g (u t)) /
      conjBool σ (rankOneZ (rankOne ℂ ξ η) (u t))).re
  have hψ_val {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ψ t = 1 ∨ ψ t = -1 := by
    rcases hg_dich (u t) (hu_mem ht) with h | h
    · left; simp [ψ, h, div_self (hc_ne ht)]
    · right; simp [ψ, h, neg_div, div_self (hc_ne ht)]
  have hψ_0 : ψ 0 = 1 := by
    have hz1 : rankOneZ (g (rankOne ℂ ξ η)) (g (u 0)) = 1 := by
      rw [hu0]
      exact rankOneZ_self_eq_one (hg_maps he)
    have hz2 : conjBool σ (rankOneZ (rankOne ℂ ξ η) (u 0)) = 1 := by
      rw [hu0, rankOneZ_self_eq_one he]
      cases σ <;> simp
    simp [ψ, hz1, hz2]
  have hnum_cont :
      ContinuousOn (fun t ↦ rankOneZ (g (rankOne ℂ ξ η)) (g (u t))) (Icc 0 1) := by
    intro t₀ ht₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hc1 := (nonorthArc_continuousOn hξ hξζ).continuousWithinAt ht₀
    have hc2 := (nonorthArc_continuousOn hη hηθ).continuousWithinAt ht₀
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp hc1
      (min (ε / 2) (1 / 12)) (lt_min (half_pos hε) (by norm_num))
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp hc2
      (min (ε / 2) (1 / 12)) (lt_min (half_pos hε) (by norm_num))
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun {t} ht hdt ↦ ?_⟩
    have hd1 : ‖γ₁ t₀ - γ₁ t‖ < min (ε / 2) (1 / 12) := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact hδ₁ ht (lt_of_lt_of_le hdt (min_le_left _ _))
    have hd2 : ‖γ₂ t₀ - γ₂ t‖ < min (ε / 2) (1 / 12) := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact hδ₂ ht (lt_of_lt_of_le hdt (min_le_right _ _))
    have hstep := (g_S_step hu₀ hu₁ horth hrank hfU_mem hfU_pair hw₀
      (nonorthArc_norm hξ hξζ ht₀) (nonorthArc_norm hη hηθ ht₀)
      (nonorthArc_norm hξ hξζ ht) (nonorthArc_norm hη hηθ ht)
      (lt_of_lt_of_le hd1 (min_le_right _ _)) (lt_of_lt_of_le hd2 (min_le_right _ _))).2
    have hle_dist : dist (rankOneZ (g (rankOne ℂ ξ η)) (g (u t)))
        (rankOneZ (g (rankOne ℂ ξ η)) (g (u t₀))) ≤ hsDist (g (u t₀)) (g (u t)) := by
      rw [dist_eq_norm, norm_sub_rev]
      exact norm_rankOneZ_sub_le_hsDist
        (hg_maps he) (hg_maps (hu_mem ht₀)) (hg_maps (hu_mem ht))
    have hg_t₀ : g (u t₀) = g_S u₀ u₁ hu₀ hu₁ horth fU w₀ (γ₁ t₀) (γ₂ t₀)
        (nonorthArc_norm hξ hξζ ht₀) (nonorthArc_norm hη hηθ ht₀) :=
      gOp_rankOne hu₀ hu₁ horth hrank hfU_mem hfU_pair hw₀
        (nonorthArc_norm hξ hξζ ht₀) (nonorthArc_norm hη hηθ ht₀)
    have hg_t : g (u t) = g_S u₀ u₁ hu₀ hu₁ horth fU w₀ (γ₁ t) (γ₂ t)
        (nonorthArc_norm hξ hξζ ht) (nonorthArc_norm hη hηθ ht) :=
      gOp_rankOne hu₀ hu₁ horth hrank hfU_mem hfU_pair hw₀
        (nonorthArc_norm hξ hξζ ht) (nonorthArc_norm hη hηθ ht)
    calc dist (rankOneZ (g (rankOne ℂ ξ η)) (g (u t)))
          (rankOneZ (g (rankOne ℂ ξ η)) (g (u t₀)))
        ≤ hsDist (g (u t₀)) (g (u t)) := hle_dist
      _ ≤ ‖γ₁ t₀ - γ₁ t‖ + ‖γ₂ t₀ - γ₂ t‖ := by rw [hg_t₀, hg_t]; exact hstep
      _ < ε / 2 + ε / 2 := add_lt_add (lt_of_lt_of_le hd1 (min_le_left _ _))
          (lt_of_lt_of_le hd2 (min_le_left _ _))
      _ = ε := add_halves ε
  have hden_cont : ContinuousOn (fun t ↦ conjBool σ (rankOneZ (rankOne ℂ ξ η) (u t)))
      (Icc 0 1) := by
    have hz_cont : ContinuousOn (fun t ↦ ⟪ξ, γ₁ t⟫_ℂ * ⟪γ₂ t, η⟫_ℂ) (Icc 0 1) :=
      (continuousOn_const.inner (nonorthArc_continuousOn hξ hξζ)).mul
        ((nonorthArc_continuousOn hη hηθ).inner continuousOn_const)
    have hraw : ContinuousOn (fun t ↦ rankOneZ (rankOne ℂ ξ η) (u t)) (Icc 0 1) :=
      hz_cont.congr fun t _ ↦ by dsimp only [u]; rw [rankOneZ_rankOne]
    cases σ
    · exact (Complex.continuous_conj.comp_continuousOn hraw).congr fun t _ ↦ by simp
    · exact hraw.congr fun t _ ↦ by simp
  have hψ_cont : ContinuousOn ψ (Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn (hnum_cont.div hden_cont fun t ht ↦ hc_ne ht)
  have hψ_1 : ψ 1 = 1 := by
    by_contra hne1
    have hneg1 : ψ 1 = -1 := (hψ_val (by simp)).resolve_left hne1
    have him := intermediate_value_Icc' (a := (0 : ℝ)) (b := 1) zero_le_one hψ_cont
    have h0_mem : (0 : ℝ) ∈ Icc (ψ 1) (ψ 0) := by
      rw [hψ_0, hneg1]; exact ⟨by norm_num, by norm_num⟩
    obtain ⟨t, ht, hψt⟩ := him h0_mem
    rcases hψ_val ht with h | h <;> linarith
  rcases hg_dich (rankOne ℂ ζ θ) hv with h | h
  · exact h
  · exfalso
    have hc1 : conjBool σ (rankOneZ (rankOne ℂ ξ η) (rankOne ℂ ζ θ)) ≠ 0 := by
      simpa [hu1] using hc_ne (t := 1) (by simp)
    have hneg1 : ψ 1 = -1 := by
      simp only [ψ, hu1, h, neg_div, div_self hc1, Complex.neg_re, Complex.one_re]
    linarith

private lemma gOp_surjOn [CompleteSpace H] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {u₀ u₁ : H} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (horth : ⟪u₀, u₁⟫_ℂ = 0)
    (hrank : 2 ≤ Module.rank ℂ H) {f : SchattenClass p H → SchattenClass p H}
    (hf : IsMaxPhaseIsometry p f) (hsurj : Function.Surjective f) (σ : Bool)
    (hact : ∀ e ∈ Umin H, ∃ δ : ℂ → ℝ,
      (∀ z, δ z = 1 ∨ δ z = -1) ∧ (∀ z, δ (-z) = δ z) ∧ δ 1 = 1 ∧
        ∀ z : ℂ, f (z • toSchatten hp0 e) = (δ z : ℂ) • (conjBool σ z • f (toSchatten hp0 e)))
    {w₀ : H →L[ℂ] H}
    (hw₀ : w₀ = (f (toSchatten hp0 (rankOne ℂ u₀ u₀))).op ∨
      w₀ = -(f (toSchatten hp0 (rankOne ℂ u₀ u₀))).op) :
    Set.SurjOn (gOp u₀ u₁ hu₀ hu₁ horth (fun e ↦ (f (toSchatten hp0 e)).op) w₀)
      (Umin H) (Umin H) := by
  let fU : (H →L[ℂ] H) → (H →L[ℂ] H) := fun e ↦ (f (toSchatten hp0 e)).op
  let g := gOp u₀ u₁ hu₀ hu₁ horth fU w₀
  have hfU_mem : ∀ e ∈ Umin H, fU e ∈ Umin H := fun e he ↦ fU_mem_Umin hp0 hp1 hf hsurj he
  have hfU_pair : ∀ e ∈ Umin H, ∀ v ∈ Umin H,
      (hsDist (fU e) (fU v) = hsDist e v ∧ hsDist (fU e) (-fU v) = hsDist e (-v)) ∨
      (hsDist (fU e) (fU v) = hsDist e (-v) ∧ hsDist (fU e) (-fU v) = hsDist e v) := by
    intro e he v hv
    obtain ⟨δ, hδ_val, _, _, hδ_act⟩ := hact e he
    exact hsDist_fU_pair_dichotomy hp0 hp1 hf hsurj σ he hv
      (rankOne_profile_eq_of_isMaxPhaseIsometry hp0 hp1 hf hsurj he hv hδ_val hδ_act).2.2
  have hZ_dich : ∀ e ∈ Umin H, ∀ v ∈ Umin H,
      rankOneZ (fU e) (fU v) = conjBool σ (rankOneZ e v) ∨
        rankOneZ (fU e) (fU v) = -conjBool σ (rankOneZ e v) := by
    intro e he v hv
    obtain ⟨δ, hδ_val, _, _, hδ_act⟩ := hact e he
    exact (rankOne_profile_eq_of_isMaxPhaseIsometry hp0 hp1 hf hsurj he hv hδ_val hδ_act).2.2
  intro w hw
  obtain ⟨B, hB⟩ := hsurj (toSchatten hp0 w)
  have he : B.op ∈ Umin H := by
    rw [Umin_def, Set.mem_ofPred_eq,
      ← hf.isPartialIsometry_and_rank_one_iff hp0 hp1 hsurj B, hB,
      op_toSchatten hp0 (hasFiniteRange_of_mem_Umin hw)]
    simpa [Umin_def] using hw
  set e := B.op
  have heS : toSchatten hp0 e = B :=
    SchattenClass.ext (op_toSchatten hp0 (hasFiniteRange_of_mem_Umin he))
  have hfU_e : fU e = w := by
    simp only [fU, heS, hB, op_toSchatten hp0 (hasFiniteRange_of_mem_Umin hw)]
  rcases gOp_mem (fU := fU) hu₀ hu₁ horth hw₀ he with h | h
  · exact ⟨e, he, h.trans hfU_e⟩
  · have hneg_e : -e ∈ Umin H := neg_mem_Umin he
    have hfU_neg : fU (-e) = -w := by
      obtain ⟨δ, _, hδ_even, hδ1, hδ_act⟩ := hact e he
      have hδm1 : δ (-1) = 1 := (hδ_even 1).trans hδ1
      have hto : toSchatten hp0 (-e) = (-1 : ℂ) • toSchatten hp0 e := by
        rw [← neg_one_smul ℂ e, toSchatten_smul hp0 (-1) (hasFiniteRange_of_mem_Umin he)]
      have hcm1 : conjBool σ (-1 : ℂ) = -1 := by cases σ <;> simp
      rw [← hfU_e]
      dsimp only [fU]
      rw [hto, hδ_act (-1), hδm1, hcm1, Complex.ofReal_one, one_smul, neg_one_smul,
        SchattenClass.op_neg]
    rcases gOp_mem (fU := fU) hu₀ hu₁ horth hw₀ hneg_e with h' | h'
    · exfalso
      have hg_neg : g (-e) = g e := by
        dsimp only [g]
        rw [h', hfU_neg, ← hfU_e, ← h]
      dsimp only [g] at hg_neg
      have hZ := gOp_rankOneZ hu₀ hu₁ horth hrank hfU_mem hfU_pair hw₀ σ hZ_dich he hneg_e
      rw [hg_neg, rankOneZ_self_eq_one (gOp_mapsTo hu₀ hu₁ horth hfU_mem hw₀ he),
        rankOneZ_neg_right, rankOneZ_self_eq_one he] at hZ
      have hcm1 : conjBool σ (-1 : ℂ) = -1 := by cases σ <;> simp
      rw [hcm1] at hZ
      norm_num at hZ
    · exact ⟨-e, hneg_e, by rw [h', hfU_neg, neg_neg]⟩

end OrientationSign

/-! ### Section 4: Proposition 2.8 (`prop:rankone-rigidity`) -/

section RankOneRigidity

/-- **Proposition 2.8** (`prop:rankone-rigidity`, `eq:rankone-sign`): for `0 < p < 1` and a
complete complex Hilbert space `H` with `2 ≤ Module.rank ℂ H`, every surjective max-phase
isometry `f` on `SchattenClass p H` agrees up to a pointwise sign `±1` on every complex rank-one
line `{z • toSchatten hp0 e | z : ℂ}` (`e ∈ Umin H`) with a standard real-linear Schatten
isometry `T`, which is either complex-linear or conjugate-linear. -/
theorem prop_rankone_rigidity {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hrank : 2 ≤ Module.rank ℂ H)
    {f : SchattenClass p H → SchattenClass p H}
    (hf : IsMaxPhaseIsometry p f) (hsurj : Function.Surjective f) :
    ∃ T : SchattenClass p H → SchattenClass p H,
      IsStandardSchattenIsometry T ∧
      ((∀ (c : ℂ) (A : SchattenClass p H), T (c • A) = c • T A) ∨
        (∀ (c : ℂ) (A : SchattenClass p H), T (c • A) = star c • T A)) ∧
      ∀ (z : ℂ) (e : H →L[ℂ] H), e ∈ Umin H →
        f (z • toSchatten hp0 e) = T (z • toSchatten hp0 e) ∨
          f (z • toSchatten hp0 e) = -T (z • toSchatten hp0 e) := by
  obtain ⟨σ, hact⟩ := sigma_const_of_isMaxPhaseIsometry hp0 hp1 hrank hf hsurj
  let fU : (H →L[ℂ] H) → (H →L[ℂ] H) := fun e ↦ (f (toSchatten hp0 e)).op
  have hfU_mem : ∀ e ∈ Umin H, fU e ∈ Umin H := fun e he ↦ fU_mem_Umin hp0 hp1 hf hsurj he
  have hfU_pair : ∀ e ∈ Umin H, ∀ v ∈ Umin H,
      (hsDist (fU e) (fU v) = hsDist e v ∧ hsDist (fU e) (-fU v) = hsDist e (-v)) ∨
      (hsDist (fU e) (fU v) = hsDist e (-v) ∧ hsDist (fU e) (-fU v) = hsDist e v) := by
    intro e he v hv
    obtain ⟨δ, hδ_val, _, _, hδ_act⟩ := hact e he
    exact hsDist_fU_pair_dichotomy hp0 hp1 hf hsurj σ he hv
      (rankOne_profile_eq_of_isMaxPhaseIsometry hp0 hp1 hf hsurj he hv hδ_val hδ_act).2.2
  have hZ_dich : ∀ e ∈ Umin H, ∀ v ∈ Umin H,
      rankOneZ (fU e) (fU v) = conjBool σ (rankOneZ e v) ∨
        rankOneZ (fU e) (fU v) = -conjBool σ (rankOneZ e v) := by
    intro e he v hv
    obtain ⟨δ, hδ_val, _, _, hδ_act⟩ := hact e he
    exact (rankOne_profile_eq_of_isMaxPhaseIsometry hp0 hp1 hf hsurj he hv hδ_val hδ_act).2.2
  obtain ⟨u₀_raw, hu₀_ne, _⟩ := exists_nonzero_orth_of_rank_ge_two hrank 0
  let u₀ : H := (‖u₀_raw‖⁻¹ : ℂ) • u₀_raw
  have hu₀ : ‖u₀‖ = 1 := by
    simp [u₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀_ne)]
  obtain ⟨u₁_raw, hu₁_ne, hu₀₁_raw⟩ := exists_nonzero_orth_of_rank_ge_two hrank u₀
  let u₁ : H := (‖u₁_raw‖⁻¹ : ℂ) • u₁_raw
  have hu₁ : ‖u₁‖ = 1 := by
    simp [u₁, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₁_ne)]
  have hu₀₁ : ⟪u₀, u₁⟫_ℂ = 0 := by simp [u₁, inner_smul_right, hu₀₁_raw]
  let w₀ : H →L[ℂ] H := fU (rankOne ℂ u₀ u₀)
  have hw₀ : w₀ = fU (rankOne ℂ u₀ u₀) ∨ w₀ = -fU (rankOne ℂ u₀ u₀) := Or.inl rfl
  let g := gOp u₀ u₁ hu₀ hu₁ hu₀₁ fU w₀
  have hg_maps : Set.MapsTo g (Umin H) (Umin H) := gOp_mapsTo hu₀ hu₁ hu₀₁ hfU_mem hw₀
  have hg_surj : Set.SurjOn g (Umin H) (Umin H) :=
    gOp_surjOn hp0 hp1 hu₀ hu₁ hu₀₁ hrank hf hsurj σ hact hw₀
  have hg_tr : ∀ e ∈ Umin H, ∀ v ∈ Umin H, rankOneZ (g e) (g v) = conjBool σ (rankOneZ e v) :=
    fun e he v hv ↦ gOp_rankOneZ hu₀ hu₁ hu₀₁ hrank hfU_mem hfU_pair hw₀ σ hZ_dich he hv
  have conclude (T : SchattenClass p H → SchattenClass p H)
      (hT_std : IsStandardSchattenIsometry T)
      (hT_smul : ∀ (c : ℂ) (A : SchattenClass p H), T (c • A) = conjBool σ c • T A)
      (hT_op : ∀ e ∈ Umin H, (T (toSchatten hp0 e)).op = g e) :
      ∃ T : SchattenClass p H → SchattenClass p H,
        IsStandardSchattenIsometry T ∧
        ((∀ (c : ℂ) (A : SchattenClass p H), T (c • A) = c • T A) ∨
          (∀ (c : ℂ) (A : SchattenClass p H), T (c • A) = star c • T A)) ∧
        ∀ (z : ℂ) (e : H →L[ℂ] H), e ∈ Umin H →
          f (z • toSchatten hp0 e) = T (z • toSchatten hp0 e) ∨
            f (z • toSchatten hp0 e) = -T (z • toSchatten hp0 e) := by
    refine ⟨T, hT_std, hT_std.complexLinear_or_conjugateLinear, fun z e he ↦ ?_⟩
    obtain ⟨δ, hδ_val, _, _, hδ_act⟩ := hact e he
    have hTe_eq : T (toSchatten hp0 e) = f (toSchatten hp0 e) ∨
        T (toSchatten hp0 e) = -f (toSchatten hp0 e) := by
      rcases gOp_mem (fU := fU) hu₀ hu₁ hu₀₁ hw₀ he with hge | hge
      · left
        dsimp only [g] at hT_op
        exact SchattenClass.ext ((hT_op e he).trans hge)
      · right
        dsimp only [g] at hT_op
        exact SchattenClass.ext (by rw [SchattenClass.op_neg, hT_op e he, hge])
    rw [hδ_act z, hT_smul z (toSchatten hp0 e)]
    rcases hδ_val z with h1 | h1 <;> rcases hTe_eq with hT | hT
    · left; simp [h1, hT]
    · right; simp [h1, hT]
    · right; simp [h1, hT]
    · left; simp [h1, hT]
  cases hσ : σ
  · have hg_tr' : ∀ e ∈ Umin H, ∀ v ∈ Umin H, rankOneZ (g e) (g v) = star (rankOneZ e v) := by
      intro e he v hv; simpa [hσ] using hg_tr e he v hv
    rcases exists_unitary_or_antiunitary_of_trace_rankOne_eq_star hrank hg_maps hg_surj hg_tr' with
      ⟨U, V, _, hform⟩ | ⟨U, V, _, hform⟩
    · refine conclude (stdAntiunitaryMap p U V)
        (isStandardSchattenIsometry_iff.mpr (Or.inr (Or.inr (Or.inl ⟨U, V, rfl⟩))))
        (fun c A ↦ by simp [hσ, stdAntiunitaryMap_smul]) fun e he ↦ ?_
      rw [op_stdAntiunitaryMap, op_toSchatten hp0 (hasFiniteRange_of_mem_Umin he),
        antiComp_eq_comp, ← hform e he]
    · refine conclude (stdUnitaryAdjMap p U V)
        (isStandardSchattenIsometry_iff.mpr (Or.inr (Or.inr (Or.inr ⟨U, V, rfl⟩))))
        (fun c A ↦ by simp [hσ, stdUnitaryAdjMap_smul]) fun e he ↦ ?_
      rw [op_stdUnitaryAdjMap, op_toSchatten hp0 (hasFiniteRange_of_mem_Umin he), ← hform e he]
  · have hg_tr' : ∀ e ∈ Umin H, ∀ v ∈ Umin H, rankOneZ (g e) (g v) = rankOneZ e v := by
      intro e he v hv; simpa [hσ] using hg_tr e he v hv
    rcases exists_unitary_or_antiunitary_of_trace_rankOne_eq hrank hg_maps hg_surj hg_tr' with
      ⟨U, V, _, hform⟩ | ⟨U, V, _, hform⟩
    · refine conclude (stdUnitaryMap p U V)
        (isStandardSchattenIsometry_iff.mpr (Or.inl ⟨U, V, rfl⟩))
        (fun c A ↦ by simp [hσ, stdUnitaryMap_smul]) fun e he ↦ ?_
      rw [op_stdUnitaryMap, op_toSchatten hp0 (hasFiniteRange_of_mem_Umin he), ← hform e he]
    · refine conclude (stdAntiunitaryAdjMap p U V)
        (isStandardSchattenIsometry_iff.mpr (Or.inr (Or.inl ⟨U, V, rfl⟩)))
        (fun c A ↦ by simp [hσ, stdAntiunitaryAdjMap_smul]) fun e he ↦ ?_
      rw [op_stdAntiunitaryAdjMap, op_toSchatten hp0 (hasFiniteRange_of_mem_Umin he),
        antiComp_eq_comp, ← hform e he]

/-- Corollary of `prop_rankone_rigidity` stated directly for `mkRankOne hp0 ξ η` on pairs of
unit vectors `ξ, η : H`. -/
theorem prop_rankone_rigidity_mkRankOne {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hrank : 2 ≤ Module.rank ℂ H)
    {f : SchattenClass p H → SchattenClass p H}
    (hf : IsMaxPhaseIsometry p f) (hsurj : Function.Surjective f) :
    ∃ T : SchattenClass p H → SchattenClass p H,
      IsStandardSchattenIsometry T ∧
      ((∀ (c : ℂ) (A : SchattenClass p H), T (c • A) = c • T A) ∨
        (∀ (c : ℂ) (A : SchattenClass p H), T (c • A) = star c • T A)) ∧
      ∀ (z : ℂ) (ξ η : H), ‖ξ‖ = 1 → ‖η‖ = 1 →
        f (z • mkRankOne hp0 ξ η) = T (z • mkRankOne hp0 ξ η) ∨
          f (z • mkRankOne hp0 ξ η) = -T (z • mkRankOne hp0 ξ η) := by
  obtain ⟨T, hT_std, hT_lin, hT_act⟩ := prop_rankone_rigidity hp0 hp1 hrank hf hsurj
  refine ⟨T, hT_std, hT_lin, fun z ξ η hξ hη ↦ ?_⟩
  rw [← toSchatten_rankOne hp0 ξ η]
  exact hT_act z (rankOne ℂ ξ η) (mem_Umin_iff.mpr ⟨ξ, η, hξ, hη, rfl⟩)

/-- Corollary of `prop_rankone_rigidity` stated directly for elements `e : SchattenClass p H`
satisfying `e.op ∈ Umin H`. -/
theorem prop_rankone_rigidity_ofHasFiniteRange {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hrank : 2 ≤ Module.rank ℂ H)
    {f : SchattenClass p H → SchattenClass p H}
    (hf : IsMaxPhaseIsometry p f) (hsurj : Function.Surjective f) :
    ∃ T : SchattenClass p H → SchattenClass p H,
      IsStandardSchattenIsometry T ∧
      ((∀ (c : ℂ) (A : SchattenClass p H), T (c • A) = c • T A) ∨
        (∀ (c : ℂ) (A : SchattenClass p H), T (c • A) = star c • T A)) ∧
      ∀ (z : ℂ) (e : SchattenClass p H), e.op ∈ Umin H →
        f (z • e) = T (z • e) ∨ f (z • e) = -T (z • e) := by
  obtain ⟨T, hT_std, hT_lin, hT_act⟩ := prop_rankone_rigidity hp0 hp1 hrank hf hsurj
  refine ⟨T, hT_std, hT_lin, fun z e he ↦ ?_⟩
  have he_eq : toSchatten hp0 e.op = e :=
    SchattenClass.ext (op_toSchatten hp0 (hasFiniteRange_of_mem_Umin he))
  simpa [he_eq] using hT_act z e.op he

end RankOneRigidity

end Papers.arxiv_2610_13271
