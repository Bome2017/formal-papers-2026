module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigoriy Yakovlev, "Mathematical
   Billiards", arXiv:2608.07603, https://arxiv.org/abs/2608.07603. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_07603/README.md.
-/

public import Papers.arxiv_2608_07603.StringConstruction

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Graves' Confocal Ellipses Theorem (Corollary 2)

Formalizes Corollary 2 (Graves' confocal ellipses theorem) of Grigoriy Yakovlev,
*"Mathematical Billiards"* (`arXiv:2608.07603`, Section 2, line 261):

- Any outer confocal ellipse `ellipseSet a₁ b₁` (`a₁ > a₂`, `b₁ > b₂`,
  `a₁^2 - b₁^2 = a₂^2 - b₂^2`) encloses `ellipseClosedConvexSmoothCurve ha₂ hb₂` and is obtained
  from it by the string construction `stringBilliardTable L` for some `L > perimeter`.
- Conversely, for every string length `L > perimeter`, the string-construction billiard table of
  `ellipseClosedConvexSmoothCurve ha₂ hb₂` is a strictly larger confocal ellipse
  `ellipseSet a₁ b₁` (`a₂ < a₁`, `b₂ < b₁`, `a₁^2 - b₁^2 = a₂^2 - b₂^2`), proved by the
  Intermediate Value Theorem on confocal coordinates combined with `lemma2_global_uniqueness`.
- Covers both standard (`0 < b₂ ≤ a₂`) and arbitrary (`0 < a₂, 0 < b₂`) axis-aligned ellipses,
  together with the non-degenerate witness `exists_ellipse_string_billiard_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_07603

open Set

/-! ### Enclosing Disjointness and General Confocal Caustic Property -/

private lemma strict_ellipse_bound_of_mem_region {a₁ b₁ a₂ b₂ : ℝ} (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha : a₂ < a₁) (hb : b₂ < b₁) {q : ℝ × ℝ}
    (hq : q ∈ (ellipseClosedConvexSmoothCurve ha₂ hb₂).region) :
    q.1 ^ 2 / a₁ ^ 2 + q.2 ^ 2 / b₁ ^ 2 < 1 := by
  rw [ellipseClosedConvexSmoothCurve_region, mem_ofPred_eq] at hq
  have ha₁ : 0 < a₁ := lt_trans ha₂ ha
  have hb₁ : 0 < b₁ := lt_trans hb₂ hb
  have ha_sq : a₂ ^ 2 < a₁ ^ 2 := sq_lt_sq' (by linarith) ha
  have hb_sq : b₂ ^ 2 < b₁ ^ 2 := sq_lt_sq' (by linarith) hb
  by_cases hq1 : q.1 = 0
  · by_cases hq2 : q.2 = 0
    · simp [hq1, hq2]
    · have h2 : q.2 ^ 2 / b₁ ^ 2 < q.2 ^ 2 / b₂ ^ 2 :=
        div_lt_div_of_pos_left (sq_pos_of_ne_zero hq2) (sq_pos_of_pos hb₂) hb_sq
      rw [hq1, zero_pow two_ne_zero, zero_div, zero_add] at hq ⊢
      exact lt_of_lt_of_le h2 hq
  · have h1 : q.1 ^ 2 / a₁ ^ 2 < q.1 ^ 2 / a₂ ^ 2 :=
      div_lt_div_of_pos_left (sq_pos_of_ne_zero hq1) (sq_pos_of_pos ha₂) ha_sq
    have h2 : q.2 ^ 2 / b₁ ^ 2 ≤ q.2 ^ 2 / b₂ ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg q.2) (sq_pos_of_pos hb₂) hb_sq.le
    linarith

/-- Any strictly larger axis-aligned ellipse `ellipseParam a₁ b₁` (`a₂ < a₁`, `b₂ < b₁`) has
tangent lines disjoint from the enclosed ellipse region
`(ellipseClosedConvexSmoothCurve ha₂ hb₂).region`. -/
theorem ellipse_enclosing_det_ne_zero {a₁ b₁ a₂ b₂ : ℝ} (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha : a₂ < a₁) (hb : b₂ < b₁) (t : ℝ) {q : ℝ × ℝ}
    (hq : q ∈ (ellipseClosedConvexSmoothCurve ha₂ hb₂).region) :
    Dynamics.planarDet (deriv (ellipseParam a₁ b₁) t) (q - ellipseParam a₁ b₁ t) ≠ 0 := by
  have ha₁ : 0 < a₁ := lt_trans ha₂ ha
  have hb₁ : 0 < b₁ := lt_trans hb₂ hb
  let γ₁ := ellipseClosedConvexSmoothCurve ha₁ hb₁
  have hlt := strict_ellipse_bound_of_mem_region ha₂ hb₂ ha hb hq
  have hq₁ : q ∈ γ₁.region := by
    rw [ellipseClosedConvexSmoothCurve_region, mem_ofPred_eq]
    exact hlt.le
  intro hdet
  have hdet' : Dynamics.planarDet (deriv γ₁.curve t) (q - γ₁.curve t) = 0 := hdet
  rw [γ₁.planarDet_deriv_sub_region_eq_zero_iff
    (ellipseClosedConvexSmoothCurve_isPositivelyOriented ha₁ hb₁) t hq₁] at hdet'
  have hmem : q ∈ ellipseSet a₁ b₁ := by
    rw [← range_ellipseParam ha₁.ne' hb₁.ne']
    exact ⟨t, hdet'.symm⟩
  rw [mem_ellipseSet_iff] at hmem
  linarith

private def swapProd (p : ℝ × ℝ) : ℝ × ℝ := (p.2, p.1)

private lemma swapProd_swapProd (p : ℝ × ℝ) : swapProd (swapProd p) = p := rfl

private lemma swapProd_ne_zero_iff {p : ℝ × ℝ} : swapProd p ≠ 0 ↔ p ≠ 0 := by
  simp [swapProd, Prod.ext_iff, and_comm]

private lemma swapProd_ellipseParam (a b t : ℝ) :
    ellipseParam a b (Real.pi / 2 - t) = swapProd (ellipseParam b a t) := by
  simp [ellipseParam_def, swapProd, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]

private lemma deriv_ellipseParam_swap (a b t : ℝ) :
    deriv (ellipseParam a b) (Real.pi / 2 - t) = -swapProd (deriv (ellipseParam b a) t) := by
  rw [(hasDerivAt_ellipseParam a b _).deriv, (hasDerivAt_ellipseParam b a t).deriv]
  simp [swapProd, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]

private lemma planarDet_swapProd (u v : ℝ × ℝ) :
    Dynamics.planarDet (swapProd u) (swapProd v) = -Dynamics.planarDet u v := by
  simp only [Dynamics.planarDet_apply, swapProd]
  ring

private lemma planarNormRefl_swapProd (τ v : ℝ × ℝ) :
    Dynamics.planarNormRefl (swapProd τ) (swapProd v) =
      swapProd (Dynamics.planarNormRefl τ v) := by
  ext <;> simp only [Dynamics.planarNormRefl_fst, Dynamics.planarNormRefl_snd,
    Dynamics.planarReflVec_fst, Dynamics.planarReflVec_snd, Dynamics.planarDot_apply,
    Dynamics.planarNormSq_apply, swapProd] <;> ring

private lemma planarNormRefl_neg_left (τ v : ℝ × ℝ) :
    Dynamics.planarNormRefl (-τ) v = Dynamics.planarNormRefl τ v := by
  simpa [neg_one_smul] using planarNormRefl_smul_left (c := -1) (by norm_num) τ v

private lemma isTangentToCurve_ellipse_swap_iff (a b : ℝ) (P v : ℝ × ℝ) :
    IsTangentToCurve (ellipseParam a b) Set.univ P v ↔
      IsTangentToCurve (ellipseParam b a) Set.univ (swapProd P) (swapProd v) := by
  have h1 : ∀ a' b' P' v', IsTangentToCurve (ellipseParam a' b') Set.univ P' v' →
      IsTangentToCurve (ellipseParam b' a') Set.univ (swapProd P') (swapProd v') := by
    intro a' b' P' v' ⟨hv, t, _, _, hreg, ⟨k, hk⟩, hdet⟩
    have hd := deriv_ellipseParam_swap b' a' t
    have hreg' : deriv (ellipseParam b' a') (Real.pi / 2 - t) ≠ 0 := fun h0 ↦
      hreg (by_contra fun hn ↦ swapProd_ne_zero_iff.mpr hn (by simpa [h0] using hd.symm))
    refine ⟨swapProd_ne_zero_iff.mpr hv, Real.pi / 2 - t, Set.mem_univ _,
      (hasDerivAt_ellipseParam b' a' _).differentiableAt, hreg', ⟨k, ?_⟩, ?_⟩
    · rw [swapProd_ellipseParam, hk]
      simp [swapProd]
    · have hdet' : Dynamics.planarDet (deriv (ellipseParam b' a') (Real.pi / 2 - t))
          (swapProd v') = -Dynamics.planarDet (swapProd (deriv (ellipseParam a' b') t))
            (swapProd v') := by
        rw [hd]
        simp only [Dynamics.planarDet_apply, Prod.fst_neg, Prod.snd_neg]
        ring
      rw [hdet', planarDet_swapProd, neg_neg, hdet]
  exact ⟨h1 a b P v, fun h ↦ by
    simpa [swapProd_swapProd] using h1 b a (swapProd P) (swapProd v) h⟩

/-- General confocal ellipse caustic property valid for arbitrary positive semiaxes
`a₁, b₁, a₂, b₂` with `a₂ < a₁`, `b₂ < b₁`, and `a₁^2 - b₁^2 = a₂^2 - b₂^2` (without requiring
`b₂ ≤ a₂`). -/
theorem isCausticForCurve_ellipse_general {a₁ b₁ a₂ b₂ : ℝ} (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha : a₂ < a₁) (hb : b₂ < b₁) (hconf : a₁ ^ 2 - b₁ ^ 2 = a₂ ^ 2 - b₂ ^ 2) :
    IsCausticForCurve (ellipseParam a₁ b₁) (ellipseParam a₂ b₂) Set.univ Set.univ := by
  have ha₁ : 0 < a₁ := lt_trans ha₂ ha
  have hb₁ : 0 < b₁ := lt_trans hb₂ hb
  rcases le_or_gt b₂ a₂ with hba₂ | hab₂
  · have hba₁ : b₁ ≤ a₁ := by nlinarith
    exact isCausticForCurve_ellipse ⟨hb₁, hba₁, hb₂, hba₂, hconf⟩
  · have hab₁ : a₁ < b₁ := by nlinarith
    have hcs := isCausticForCurve_ellipse ⟨ha₁, hab₁.le, ha₂, hab₂.le, by linarith⟩
    intro u _ _ hreg
    refine ⟨hreg, fun v₁ hv₁ ↦ ?_⟩
    have hd := deriv_ellipseParam_swap b₁ a₁ u
    have hc := hcs (Real.pi / 2 - u) (Set.mem_univ _)
      (hasDerivAt_ellipseParam b₁ a₁ _).differentiableAt (fun h0 ↦
        hreg (by_contra fun hn ↦ swapProd_ne_zero_iff.mpr hn (by simpa [h0] using hd.symm)))
    rw [isTangentToCurve_ellipse_swap_iff] at hv₁ ⊢
    have hP : swapProd (ellipseParam a₁ b₁ u) = ellipseParam b₁ a₁ (Real.pi / 2 - u) :=
      (swapProd_ellipseParam b₁ a₁ u).symm
    rw [hP] at hv₁ ⊢
    have hrefl_eq : swapProd (Dynamics.planarNormRefl (deriv (ellipseParam a₁ b₁) u) v₁) =
        Dynamics.planarNormRefl (deriv (ellipseParam b₁ a₁) (Real.pi / 2 - u)) (swapProd v₁) := by
      rw [hd, planarNormRefl_neg_left, planarNormRefl_swapProd]
    rw [hrefl_eq]
    exact hc.2 (swapProd v₁) hv₁

/-! ### Graves' Confocal Ellipses Theorem (Corollary 2) -/

private lemma ivt_confocal_parameter {a₂ b₂ : ℝ} (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    {P : ℝ × ℝ} (hP : P ∉ (ellipseClosedConvexSmoothCurve ha₂ hb₂).region) :
    ∃ lam : ℝ, 0 < lam ∧ P.1 ^ 2 / (a₂ ^ 2 + lam) + P.2 ^ 2 / (b₂ ^ 2 + lam) = 1 := by
  rw [ellipseClosedConvexSmoothCurve_region, mem_ofPred_eq, not_le] at hP
  let φ : ℝ → ℝ := fun lam ↦ P.1 ^ 2 / (a₂ ^ 2 + lam) + P.2 ^ 2 / (b₂ ^ 2 + lam)
  let Λ : ℝ := 3 * (P.1 ^ 2 + P.2 ^ 2) + 1
  have hΛ : 0 < Λ := by positivity
  have hcont : ContinuousOn φ (Icc 0 Λ) := by
    intro lam hlam
    have ha_pos : a₂ ^ 2 + lam ≠ 0 := (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha₂) hlam.1).ne'
    have hb_pos : b₂ ^ 2 + lam ≠ 0 := (add_pos_of_pos_of_nonneg (sq_pos_of_pos hb₂) hlam.1).ne'
    exact ((continuousAt_const.div (continuousAt_const.add continuousAt_id) ha_pos).add
      (continuousAt_const.div (continuousAt_const.add continuousAt_id) hb_pos)).continuousWithinAt
  have hφ0 : 1 < φ 0 := by simpa [φ] using hP
  have hφΛ : φ Λ < 1 := by
    have ha_den : 0 < a₂ ^ 2 + Λ := by positivity
    have hb_den : 0 < b₂ ^ 2 + Λ := by positivity
    have h1 : P.1 ^ 2 / (a₂ ^ 2 + Λ) < 1 / 3 := by
      rw [div_lt_div_iff₀ ha_den (by norm_num)]; nlinarith [sq_pos_of_pos ha₂, sq_nonneg P.2]
    have h2 : P.2 ^ 2 / (b₂ ^ 2 + Λ) < 1 / 3 := by
      rw [div_lt_div_iff₀ hb_den (by norm_num)]; nlinarith [sq_pos_of_pos hb₂, sq_nonneg P.1]
    linarith
  obtain ⟨lam, hlam_Icc, hlam_eq⟩ :=
    intermediate_value_Icc' hΛ.le hcont ⟨hφΛ.le, hφ0.le⟩
  refine ⟨lam, lt_of_le_of_ne hlam_Icc.1 fun h0 ↦ ?_, hlam_eq⟩
  rw [← h0] at hlam_eq
  linarith

/-- **Corollary 2 (Graves' confocal ellipses, general positive semiaxes)**:
for any inner ellipse `γ₂ = ellipseClosedConvexSmoothCurve ha₂ hb₂` (`0 < a₂`, `0 < b₂`):

1. Every strictly larger confocal ellipse `ellipseSet a₁ b₁` (`a₂ < a₁`, `b₂ < b₁`,
   `a₁^2 - b₁^2 = a₂^2 - b₂^2`) equals `Set.range (γ₂.stringBilliardTable L)` for a unique
   string length `L > γ₂.perimeter`.
2. Conversely, for every `L > γ₂.perimeter`, `Set.range (γ₂.stringBilliardTable L)` equals
   `ellipseSet a₁ b₁` for some strictly larger confocal ellipse (`a₂ < a₁`, `b₂ < b₁`,
   `a₁^2 - b₁^2 = a₂^2 - b₂^2`). -/
theorem graves_confocal_ellipses_general {a₂ b₂ : ℝ} (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    let γ₂ := ellipseClosedConvexSmoothCurve ha₂ hb₂
    (∀ {a₁ b₁ : ℝ}, a₂ < a₁ → b₂ < b₁ → a₁ ^ 2 - b₁ ^ 2 = a₂ ^ 2 - b₂ ^ 2 →
      ∃! L : ℝ, γ₂.perimeter < L ∧ Set.range (γ₂.stringBilliardTable L) = ellipseSet a₁ b₁) ∧
    (∀ {L : ℝ}, γ₂.perimeter < L →
      ∃ a₁ b₁ : ℝ, a₂ < a₁ ∧ b₂ < b₁ ∧ a₁ ^ 2 - b₁ ^ 2 = a₂ ^ 2 - b₂ ^ 2 ∧
        Set.range (γ₂.stringBilliardTable L) = ellipseSet a₁ b₁) := by
  intro γ₂
  have hpos₂ := ellipseClosedConvexSmoothCurve_isPositivelyOriented ha₂ hb₂
  have horient : γ₂.orient = γ₂ := γ₂.orient_eq_self hpos₂
  have hverify : ∀ {a₁ b₁ : ℝ}, a₂ < a₁ → b₂ < b₁ → a₁ ^ 2 - b₁ ^ 2 = a₂ ^ 2 - b₂ ^ 2 →
      let Γ := ellipseParam a₁ b₁
      Function.Periodic Γ (2 * Real.pi) ∧ ContDiff ℝ 1 Γ ∧ (∀ u : ℝ, deriv Γ u ≠ 0) ∧
        IsCausticForCurve Γ γ₂.curve Set.univ Set.univ ∧
        (∀ u : ℝ, ∀ q ∈ γ₂.region, Dynamics.planarDet (deriv Γ u) (q - Γ u) ≠ 0) ∧
        Set.range Γ = ellipseSet a₁ b₁ := by
    intro a₁ b₁ ha hb hconf Γ
    have ha₁ : 0 < a₁ := lt_trans ha₂ ha
    have hb₁ : 0 < b₁ := lt_trans hb₂ hb
    let γ₁ := ellipseClosedConvexSmoothCurve ha₁ hb₁
    refine ⟨γ₁.periodic, γ₁.contDiff.of_le (by simp), γ₁.regular,
      isCausticForCurve_ellipse_general ha₂ hb₂ ha hb hconf,
      fun u q hq ↦ ellipse_enclosing_det_ne_zero ha₂ hb₂ ha hb u hq,
      range_ellipseParam ha₁.ne' hb₁.ne'⟩
  refine ⟨fun {a₁ b₁} ha hb hconf ↦ ?_, fun {L} hL ↦ ?_⟩
  · obtain ⟨hper, hcd, hreg, hcaus, hdisj, hrange⟩ := hverify ha hb hconf
    obtain ⟨L, ⟨hL, hEq⟩, huniq⟩ := (corollary1_string_construction_pos γ₂ hpos₂).2
      (by positivity : (0 : ℝ) < 2 * Real.pi) hper hcd hreg hcaus hdisj
    refine ⟨L, ⟨hL, hEq.symm.trans hrange⟩, fun L' ⟨hL', hEq'⟩ ↦ ?_⟩
    exact huniq L' ⟨hL', hrange.trans hEq'.symm⟩
  · let P₀ := γ₂.stringBilliardTable L 0
    have hP₀ : P₀ ∉ γ₂.region := γ₂.stringBilliardTable_notMem_region hpos₂ hL 0
    obtain ⟨lam, hlam, hlam_eq⟩ := ivt_confocal_parameter ha₂ hb₂ hP₀
    let a₁ := Real.sqrt (a₂ ^ 2 + lam)
    let b₁ := Real.sqrt (b₂ ^ 2 + lam)
    have ha₁_sq : a₁ ^ 2 = a₂ ^ 2 + lam := Real.sq_sqrt (by positivity)
    have hb₁_sq : b₁ ^ 2 = b₂ ^ 2 + lam := Real.sq_sqrt (by positivity)
    have ha₁_gt : a₂ < a₁ := by nlinarith [Real.sqrt_nonneg (a₂ ^ 2 + lam)]
    have hb₁_gt : b₂ < b₁ := by nlinarith [Real.sqrt_nonneg (b₂ ^ 2 + lam)]
    have hconf : a₁ ^ 2 - b₁ ^ 2 = a₂ ^ 2 - b₂ ^ 2 := by linarith
    obtain ⟨hper, hcd, hreg, hcaus, hdisj, hrange⟩ := hverify ha₁_gt hb₁_gt hconf
    have hP₀_mem : P₀ ∈ Set.range (ellipseParam a₁ b₁) := by
      rw [hrange, mem_ellipseSet_iff, ha₁_sq, hb₁_sq]
      exact hlam_eq
    have huniq := (lemma2_global_uniqueness γ₂ hP₀).2 (by positivity : (0 : ℝ) < 2 * Real.pi)
      hper hcd hreg hcaus hdisj hP₀_mem
    have hlen : γ₂.stringLengthAt P₀ = L := γ₂.stringLengthAt_stringBilliardTable hpos₂ hL 0
    rw [horient, hlen] at huniq
    exact ⟨a₁, b₁, ha₁_gt, hb₁_gt, hconf, huniq.symm.trans hrange⟩

/-- **Corollary 2 (Graves' confocal ellipses)**: for any inner ellipse with semiaxes
`0 < b₂ ≤ a₂`:

1. Every strictly larger confocal outer ellipse `AreConfocalEllipses a₁ b₁ a₂ b₂` (`a₂ < a₁`)
   equals `Set.range (γ₂.stringBilliardTable L)` for a unique `L > γ₂.perimeter`.
2. Conversely, for every string length `L > γ₂.perimeter`, `Set.range (γ₂.stringBilliardTable L)`
   equals `ellipseSet a₁ b₁` for some outer confocal ellipse `AreConfocalEllipses a₁ b₁ a₂ b₂`
   with `a₂ < a₁`. -/
theorem corollary2_graves_confocal_ellipses {a₂ b₂ : ℝ} (hb₂ : 0 < b₂) (hba₂ : b₂ ≤ a₂) :
    let ha₂ : 0 < a₂ := lt_of_lt_of_le hb₂ hba₂
    let γ₂ := ellipseClosedConvexSmoothCurve ha₂ hb₂
    (∀ {a₁ b₁ : ℝ}, AreConfocalEllipses a₁ b₁ a₂ b₂ → a₂ < a₁ →
      ∃ L : ℝ, γ₂.perimeter < L ∧ Set.range (γ₂.stringBilliardTable L) = ellipseSet a₁ b₁) ∧
    (∀ {L : ℝ}, γ₂.perimeter < L →
      ∃ a₁ b₁ : ℝ, AreConfocalEllipses a₁ b₁ a₂ b₂ ∧ a₂ < a₁ ∧
        Set.range (γ₂.stringBilliardTable L) = ellipseSet a₁ b₁) := by
  intro ha₂ γ₂
  obtain ⟨hfwd, hbwd⟩ := graves_confocal_ellipses_general ha₂ hb₂
  refine ⟨fun {a₁ b₁} hconf ha₁ ↦ ?_, fun {L} hL ↦ ?_⟩
  · have hb₁ : b₂ < b₁ := by
      rcases hconf with ⟨hb₁_pos, _, _, _, hcf⟩
      nlinarith
    obtain ⟨L, hL_prop, -⟩ := hfwd ha₁ hb₁ hconf.2.2.2.2
    exact ⟨L, hL_prop⟩
  · obtain ⟨a₁, b₁, ha₁, hb₁, hconf, hrange⟩ := hbwd hL
    have hb₁_pos : 0 < b₁ := lt_trans hb₂ hb₁
    have ha₁_pos : 0 < a₁ := lt_trans ha₂ ha₁
    have hba₁ : b₁ ≤ a₁ := by nlinarith
    exact ⟨a₁, b₁, ⟨hb₁_pos, hba₁, hb₂, hba₂, hconf⟩, ha₁, hrange⟩

/-- Concrete rational witness for Graves' confocal ellipses theorem (`a₂ = 15/2`, `b₂ = 3`,
`a₁ = 17/2`, `b₁ = 5`), exhibiting a genuine `L > γ₂.perimeter` with
`Set.range (γ₂.stringBilliardTable L) = ellipseSet (17 / 2) 5`, `(17 / 2, 0)` on the table, and
`(0, 0)` outside the table. -/
lemma exists_ellipse_string_billiard_witness :
    let ha₂ : (0 : ℝ) < 15 / 2 := by norm_num
    let hb₂ : (0 : ℝ) < 3 := by norm_num
    let γ₂ := ellipseClosedConvexSmoothCurve ha₂ hb₂
    ∃ L : ℝ, γ₂.perimeter < L ∧
      Set.range (γ₂.stringBilliardTable L) = ellipseSet (17 / 2) 5 ∧
      ((17 / 2 : ℝ), (0 : ℝ)) ∈ Set.range (γ₂.stringBilliardTable L) ∧
      ((0 : ℝ), (0 : ℝ)) ∉ Set.range (γ₂.stringBilliardTable L) := by
  intro ha₂ hb₂ γ₂
  obtain ⟨L, hL, hrange⟩ := (corollary2_graves_confocal_ellipses hb₂ (by norm_num)).1
    exists_confocal_billiard_witness.1 (by norm_num : (15 / 2 : ℝ) < 17 / 2)
  refine ⟨L, hL, hrange, ?_, ?_⟩
  · rw [hrange, mem_ellipseSet_iff]
    norm_num
  · rw [hrange, mem_ellipseSet_iff]
    norm_num

end Papers.arxiv_2608_07603
