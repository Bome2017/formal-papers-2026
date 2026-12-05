module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigoriy Yakovlev, "Mathematical
   Billiards", arXiv:2608.07603, https://arxiv.org/abs/2608.07603. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_07603/README.md.
-/

public import Papers.arxiv_2608_07603.NephroidBilliardLevelSet
public import Papers.arxiv_2608_07603.NephroidCaustic
public import TauCeti.Analysis.Analytic.Inverse

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Nephroid String Construction and Smoothness of String-Level Curves

Formalizes the strict monotonicity of partial derivatives of the nephroid string length and the
local and global real-analytic `C^∞` string-construction billiard curves in Grigoriy Yakovlev,
*"Mathematical Billiards"* (`arXiv:2608.07603`, lines 126, 155, 161–205, 300–304):

- Exact partial derivatives `hasDerivAt_nephroidStringLength_partial` (`∂L/∂t₁ < 0` and
  `∂L/∂t₂ > 0`) on `nephroidUpperDomain`.
- Local real-analytic string-construction arc `exists_analytic_nephroidString_arc`.
- Global parameter domain `nephroidStringDomain` and global billiard curve
  `nephroidStringBilliardTable` with `nephroidStringBilliardTable_spec`.

## Main declarations

- `Papers.arxiv_2608_07603.hasDerivAt_nephroidStringLength_partial`,
  `Papers.arxiv_2608_07603.exists_analytic_nephroidString_arc`,
  `Papers.arxiv_2608_07603.nephroidStringDomain`,
  `Papers.arxiv_2608_07603.nephroidStringParamAt`,
  `Papers.arxiv_2608_07603.nephroidStringBilliardTable`,
  `Papers.arxiv_2608_07603.nephroidStringBilliardTable_spec`.

## Source correspondence

Formalizes `main.tex`, lines 126, 155, 161–205, and 300–304.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_07603

open Filter Set Topology
open scoped ContDiff

/-! ### 1. Nephroid string construction and strict monotonicity of partial derivatives -/

section StringConstruction

private lemma planarDot_nephroidUnitTangent (t₁ t₂ : ℝ) :
    Dynamics.planarDot (nephroidUnitTangent t₁) (nephroidUnitTangent t₂) =
      Real.cos (2 * (t₂ - t₁)) := by
  simp only [Dynamics.planarDot_apply, nephroidUnitTangent_fst, nephroidUnitTangent_snd,
    mul_neg, neg_mul, neg_neg]
  rw [show 2 * (t₂ - t₁) = 2 * t₂ - 2 * t₁ by ring, Real.cos_sub]
  ring

/-- **Exact partial derivatives of `nephroidStringLength`** on `nephroidUpperDomain`:
`∂L/∂t₁ < 0` and `∂L/∂t₂ > 0`. -/
theorem hasDerivAt_nephroidStringLength_partial {t₁ t₂ : ℝ}
    (hq : (t₁, t₂) ∈ nephroidUpperDomain) :
    let d₁ := 2 * nephroidSignedSeg₁ t₁ t₂ * (Real.cos (2 * (t₂ - t₁)) - 1) /
      Real.sin (2 * (t₂ - t₁))
    let d₂ := 2 * nephroidSignedSeg₂ t₁ t₂ * (1 - Real.cos (2 * (t₂ - t₁))) /
      Real.sin (2 * (t₂ - t₁))
    HasDerivAt (fun s ↦ nephroidStringLength s t₂) d₁ t₁ ∧ d₁ < 0 ∧
      HasDerivAt (fun s ↦ nephroidStringLength t₁ s) d₂ t₂ ∧ 0 < d₂ := by
  intro d₁ d₂
  have hP := nephroidTangentPoint_mem_nephroidExteriorUpper hq
  have hinv := nephroidUpperInv_nephroidTangentPoint hq
  obtain ⟨L, hL1, hL2, hF_fd⟩ := hasFDerivAt_nephroidTangentPoint hq
  have hL_fd := hasFDerivAt_nephroidStringLengthAt hP
  rw [hinv] at hL_fd
  have hcomp := hL_fd.comp (t₁, t₂) hF_fd
  have hev : (fun q : ℝ × ℝ ↦ nephroidStringLengthAt (nephroidTangentPoint q.1 q.2)) =ᶠ[𝓝 (t₁, t₂)]
      fun q : ℝ × ℝ ↦ nephroidStringLength q.1 q.2 := by
    filter_upwards [isOpen_nephroidUpperDomain.mem_nhds hq] with q hq'
    exact nephroidStringLengthAt_nephroidTangentPoint hq'
  have hstr_fd := hcomp.congr_of_eventuallyEq hev.symm
  have hsin_pos : 0 < Real.sin (2 * (t₂ - t₁)) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hq.2.1]) (by linarith [hq.2.2.2])
  have hcos_lt : Real.cos (2 * (t₂ - t₁)) < 1 := by
    simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by linarith [hq.2.1], by linarith [hq.2.2.2]⟩ (by linarith [hq.2.1])
  have hr1 := nephroidSignedSeg₁_pos hq
  have hr2 := nephroidSignedSeg₂_pos hq
  have hd₁_neg : d₁ < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hcos_lt)) hsin_pos
  have hd₂_pos : 0 < d₂ := div_pos (mul_pos (by positivity) (sub_pos.mpr hcos_lt)) hsin_pos
  have hd₁ : HasDerivAt (fun s ↦ nephroidStringLength s t₂) d₁ t₁ := by
    have hc := hstr_fd.comp_hasDerivAt t₁
      (hasDerivAt_prodMk (hasDerivAt_id' t₁) (hasDerivAt_const t₁ t₂))
    refine hc.congr_deriv ?_
    simp only [ContinuousLinearMap.coe_comp, Function.comp_def, ContinuousLinearEquiv.coe_coe,
      hL1, add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    have hdot1 : Dynamics.planarDot
        (nephroidUnitTangent t₁ - nephroidUnitTangent t₂) (nephroidUnitTangent t₂) =
        Real.cos (2 * (t₂ - t₁)) - 1 := by
      have h12 := planarDot_nephroidUnitTangent t₁ t₂
      have h22 : Dynamics.planarDot (nephroidUnitTangent t₂) (nephroidUnitTangent t₂) = 1 :=
        (Dynamics.planarDot_self _).trans (planarNormSq_nephroidUnitTangent t₂)
      simp only [Dynamics.planarDot_apply, Prod.fst_sub, Prod.snd_sub] at h12 h22 ⊢
      linarith
    simp only [Dynamics.planarDot_apply, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at hdot1 ⊢
    dsimp only [d₁]
    linear_combination (2 * nephroidSignedSeg₁ t₁ t₂ / Real.sin (2 * (t₂ - t₁))) * hdot1
  have hd₂ : HasDerivAt (fun s ↦ nephroidStringLength t₁ s) d₂ t₂ := by
    have hc := hstr_fd.comp_hasDerivAt t₂
      (hasDerivAt_prodMk (hasDerivAt_const t₂ t₁) (hasDerivAt_id' t₂))
    refine hc.congr_deriv ?_
    simp only [ContinuousLinearMap.coe_comp, Function.comp_def, ContinuousLinearEquiv.coe_coe,
      hL2, add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    have hdot2 : Dynamics.planarDot
        (nephroidUnitTangent t₁ - nephroidUnitTangent t₂) (nephroidUnitTangent t₁) =
        1 - Real.cos (2 * (t₂ - t₁)) := by
      have h12 := planarDot_nephroidUnitTangent t₁ t₂
      have h11 : Dynamics.planarDot (nephroidUnitTangent t₁) (nephroidUnitTangent t₁) = 1 :=
        (Dynamics.planarDot_self _).trans (planarNormSq_nephroidUnitTangent t₁)
      simp only [Dynamics.planarDot_apply, Prod.fst_sub, Prod.snd_sub] at h12 h11 ⊢
      linarith
    simp only [Dynamics.planarDot_apply, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at hdot2 ⊢
    dsimp only [d₂]
    linear_combination (2 * nephroidSignedSeg₂ t₁ t₂ / Real.sin (2 * (t₂ - t₁))) * hdot2
  exact ⟨hd₁, hd₁_neg, hd₂, hd₂_pos⟩

/-- **Local nephroid string construction**: through any point `nephroidTangentPoint t₁₀ t₂₀`
with `(t₁₀, t₂₀) ∈ nephroidUpperDomain` and string length `L₀ = nephroidStringLength t₁₀ t₂₀`,
there exists `δ > 0` and a real-analytic function `t₂ : ℝ → ℝ` on `I = Set.Ioo (t₁₀ - δ) (t₁₀ + δ)`
such that `Γ_str t₁ := nephroidTangentPoint t₁ (t₂ t₁)` is real-analytic, smooth, regular,
preserves the string length `L₀`, and has `nephroidHalfClosedCurve` (and `nephroidParam`) as an
enclosing caustic. -/
theorem exists_analytic_nephroidString_arc {t₁₀ t₂₀ : ℝ}
    (hq₀ : (t₁₀, t₂₀) ∈ nephroidUpperDomain) :
    ∃ (δ : ℝ) (t₂ : ℝ → ℝ), 0 < δ ∧ t₂ t₁₀ = t₂₀ ∧
      AnalyticOnNhd ℝ t₂ (Set.Ioo (t₁₀ - δ) (t₁₀ + δ)) ∧
      let Γ_str : ℝ → ℝ × ℝ := fun t₁ ↦ nephroidTangentPoint t₁ (t₂ t₁)
      let I := Set.Ioo (t₁₀ - δ) (t₁₀ + δ)
      Γ_str t₁₀ = nephroidTangentPoint t₁₀ t₂₀ ∧
        (∀ t₁ ∈ I, (t₁, t₂ t₁) ∈ nephroidUpperDomain) ∧
        (∀ t₁ ∈ I, Γ_str t₁ ∈ nephroidExteriorUpper) ∧
        (∀ t₁ ∈ I, nephroidStringLengthAt (Γ_str t₁) = nephroidStringLength t₁₀ t₂₀) ∧
        AnalyticOnNhd ℝ Γ_str I ∧ ContDiffOn ℝ ∞ Γ_str I ∧
        (∀ t₁ ∈ I, deriv Γ_str t₁ ≠ 0) ∧
        IsCausticForCurve Γ_str nephroidHalfClosedCurve I Set.univ ∧
        IsCausticForCurve Γ_str nephroidParam I (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) ∧
        (∀ t₁ ∈ I, ∀ q ∈ nephroidHalfRegion,
          Dynamics.planarDet (deriv Γ_str t₁) (q - Γ_str t₁) ≠ 0) := by
  let L₀ := nephroidStringLength t₁₀ t₂₀
  let f : ℝ × ℝ → ℝ := fun q ↦ nephroidStringLength q.1 q.2 - L₀
  have hf_an : AnalyticAt ℝ f (t₁₀, t₂₀) :=
    (analyticOnNhd_nephroidStringLength (t₁₀, t₂₀) hq₀).sub analyticAt_const
  obtain ⟨_, _, hder₂, hpos₂⟩ := hasDerivAt_nephroidStringLength_partial hq₀
  have hder_ne : deriv (fun z ↦ f (t₁₀, z)) t₂₀ ≠ 0 := by
    rw [show (fun z ↦ f (t₁₀, z)) = fun z ↦ nephroidStringLength t₁₀ z - L₀ from rfl,
      (hder₂.sub_const L₀).deriv]
    exact hpos₂.ne'
  obtain ⟨t₂, ht₂_an, ht₂_val, ht₂_ev, _⟩ :=
    hf_an.exists_analyticAt_eventually_eq_zero_iff (sub_self L₀) hder_ne
  have hnhd : ∀ᶠ t₁ in 𝓝 t₁₀,
      AnalyticAt ℝ t₂ t₁ ∧ (t₁, t₂ t₁) ∈ nephroidUpperDomain ∧
        nephroidStringLength t₁ (t₂ t₁) = L₀ := by
    have hcont : ContinuousAt (fun t₁ : ℝ ↦ (t₁, t₂ t₁)) t₁₀ :=
      continuousAt_id.prodMk ht₂_an.continuousAt
    have hdom := hcont.preimage_mem_nhds
      (by simpa [ht₂_val] using isOpen_nephroidUpperDomain.mem_nhds hq₀)
    filter_upwards [(isOpen_analyticAt ℝ t₂).mem_nhds ht₂_an, hdom, ht₂_ev] with t₁ h1 h2 h3
    exact ⟨h1, h2, sub_eq_zero.mp h3⟩
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp hnhd
  let I : Set ℝ := Set.Ioo (t₁₀ - δ) (t₁₀ + δ)
  let Γ_str : ℝ → ℝ × ℝ := fun t₁ ↦ nephroidTangentPoint t₁ (t₂ t₁)
  have ht₂_I : AnalyticOnNhd ℝ t₂ I := fun t₁ ht₁ ↦
    (hδ_ball (by rw [Real.ball_eq_Ioo]; exact ht₁)).1
  have hdom_I : ∀ t₁ ∈ I, (t₁, t₂ t₁) ∈ nephroidUpperDomain := fun t₁ ht₁ ↦
    (hδ_ball (by rw [Real.ball_eq_Ioo]; exact ht₁)).2.1
  have hlen_I : ∀ t₁ ∈ I, nephroidStringLength t₁ (t₂ t₁) = L₀ := fun t₁ ht₁ ↦
    (hδ_ball (by rw [Real.ball_eq_Ioo]; exact ht₁)).2.2
  have hΓ_ext : ∀ t₁ ∈ I, Γ_str t₁ ∈ nephroidExteriorUpper := fun t₁ ht₁ ↦
    nephroidTangentPoint_mem_nephroidExteriorUpper (hdom_I t₁ ht₁)
  have hΓ_len : ∀ t₁ ∈ I, nephroidStringLengthAt (Γ_str t₁) = L₀ := fun t₁ ht₁ ↦
    (nephroidStringLengthAt_nephroidTangentPoint (hdom_I t₁ ht₁)).trans (hlen_I t₁ ht₁)
  have hΓ_an : AnalyticOnNhd ℝ Γ_str I := fun t₁ ht₁ ↦ by
    have hpair : AnalyticAt ℝ (fun s : ℝ ↦ (s, t₂ s)) t₁ := analyticAt_id.prod (ht₂_I t₁ ht₁)
    exact (analyticOnNhd_nephroidTangentPoint (t₁, t₂ t₁) (hdom_I t₁ ht₁)).comp
      (f := fun s : ℝ ↦ (s, t₂ s)) hpair
  have hΓ_cd : ContDiffOn ℝ ∞ Γ_str I := hΓ_an.contDiffOn (uniqueDiffOn_Ioo _ _)
  have hΓ_reg : ∀ t₁ ∈ I, deriv Γ_str t₁ ≠ 0 := fun t₁ ht₁ ↦ by
    obtain ⟨L, _, _, hF_fd⟩ := hasFDerivAt_nephroidTangentPoint (hdom_I t₁ ht₁)
    have ht₂_d := (ht₂_I t₁ ht₁).differentiableAt.hasDerivAt
    have hcomp := hF_fd.comp_hasDerivAt t₁ (hasDerivAt_prodMk (hasDerivAt_id' t₁) ht₂_d)
    rw [show Γ_str = (fun q : ℝ × ℝ ↦ nephroidTangentPoint q.1 q.2) ∘ fun s ↦ (s, t₂ s) from
      rfl, hcomp.deriv]
    exact fun h0 ↦ by
      have hinj := L.injective (h0.trans (map_zero L).symm)
      have hfst := congrArg Prod.fst hinj
      norm_num at hfst
  have hΓ_enc_all : ∀ t₁ ∈ I,
      IsBilliardCausticAt nephroidHalfClosedCurve Set.univ (Γ_str t₁) (deriv Γ_str t₁) ∧
        ∀ q ∈ nephroidHalfRegion, Dynamics.planarDet (deriv Γ_str t₁) (q - Γ_str t₁) ≠ 0 :=
    fun t₁ ht₁ ↦ by
      refine (isBilliardCausticAt_nephroid_enclosing_iff (hΓ_ext t₁ ht₁) (deriv Γ_str t₁)).mpr
        ⟨hΓ_reg t₁ ht₁, ?_⟩
      have hev : (fun s ↦ nephroidStringLengthAt (Γ_str s)) =ᶠ[𝓝 t₁] fun _ ↦ L₀ := by
        filter_upwards [(isOpen_Ioo (a := t₁₀ - δ) (b := t₁₀ + δ)).mem_nhds ht₁] with s hs
        exact hΓ_len s hs
      have h0 : HasDerivAt (fun s ↦ nephroidStringLengthAt (Γ_str s)) 0 t₁ :=
        (hasDerivAt_const t₁ L₀).congr_of_eventuallyEq hev
      have hc := (hasFDerivAt_nephroidStringLengthAt (hΓ_ext t₁ ht₁)).comp_hasDerivAt t₁
        (hΓ_an t₁ ht₁).differentiableAt.hasDerivAt
      have heq := hc.unique h0
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, Dynamics.planarDot_apply] at heq ⊢
      linarith
  have hΓ_caus : IsCausticForCurve Γ_str nephroidHalfClosedCurve I Set.univ :=
    fun t₁ ht₁ _ _ ↦ (hΓ_enc_all t₁ ht₁).1
  refine ⟨δ, t₂, hδ, ht₂_val, ht₂_I, by simp [ht₂_val], hdom_I, hΓ_ext, hΓ_len, hΓ_an,
    hΓ_cd, hΓ_reg, hΓ_caus, (isCausticForCurve_nephroidParam_iff hΓ_ext).mpr hΓ_caus,
    fun t₁ ht₁ ↦ (hΓ_enc_all t₁ ht₁).2⟩

/-- Global string-construction parameter domain for string length `L`. -/
@[expose] def nephroidStringDomain (L : ℝ) : Set ℝ :=
  {t₁ : ℝ | ∃ t₂ : ℝ, (t₁, t₂) ∈ nephroidUpperDomain ∧ nephroidStringLength t₁ t₂ = L}

/-- Definitional expansion of `nephroidStringDomain`. -/
lemma nephroidStringDomain_def (L : ℝ) :
    nephroidStringDomain L =
      {t₁ : ℝ | ∃ t₂ : ℝ, (t₁, t₂) ∈ nephroidUpperDomain ∧ nephroidStringLength t₁ t₂ = L} := rfl

/-- Membership characterization for `nephroidStringDomain`. -/
@[simp, grind =]
lemma mem_nephroidStringDomain_iff {L t₁ : ℝ} :
    t₁ ∈ nephroidStringDomain L ↔
      ∃ t₂ : ℝ, (t₁, t₂) ∈ nephroidUpperDomain ∧ nephroidStringLength t₁ t₂ = L := Iff.rfl

private lemma nephroidStringLength_strictMonoOn_snd (t₁ : ℝ) :
    StrictMonoOn (fun t₂ ↦ nephroidStringLength t₁ t₂)
      {t₂ : ℝ | (t₁, t₂) ∈ nephroidUpperDomain} := by
  have heq : {t₂ : ℝ | (t₁, t₂) ∈ nephroidUpperDomain} =
      if -Real.pi / 2 < t₁ then Set.Ioo t₁ (min (Real.pi / 2) (t₁ + Real.pi / 2)) else ∅ := by
    split_ifs with ht₁
    · ext t₂; simp only [Set.mem_ofPred_eq, mem_nephroidUpperDomain_iff, Set.mem_Ioo, lt_min_iff]
      constructor
      · rintro ⟨_, h1, h2, h3⟩; exact ⟨h1, h2, by linarith⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨ht₁, h1, h2, by linarith⟩
    · ext t₂; simp only [Set.mem_ofPred_eq, mem_nephroidUpperDomain_iff, Set.mem_empty_iff_false,
        iff_false]
      exact fun h ↦ ht₁ h.1
  rw [heq]
  split_ifs with ht₁
  · refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun t₂ ht₂ ↦ ?_) (fun t₂ ht₂ ↦ ?_)
    · have hq : (t₁, t₂) ∈ nephroidUpperDomain :=
        ⟨ht₁, ht₂.1, lt_of_lt_of_le ht₂.2 (min_le_left _ _),
          by linarith [lt_of_lt_of_le ht₂.2 (min_le_right _ _)]⟩
      exact (hasDerivAt_nephroidStringLength_partial hq).2.2.1.continuousAt.continuousWithinAt
    · rw [interior_Ioo] at ht₂
      have hq : (t₁, t₂) ∈ nephroidUpperDomain :=
        ⟨ht₁, ht₂.1, lt_of_lt_of_le ht₂.2 (min_le_left _ _),
          by linarith [lt_of_lt_of_le ht₂.2 (min_le_right _ _)]⟩
      have h := hasDerivAt_nephroidStringLength_partial hq
      rw [h.2.2.1.deriv]; exact h.2.2.2
  · intro x hx; exact False.elim hx

/-- Unique second parameter `t₂` assigned to `t₁ ∈ nephroidStringDomain L`. -/
noncomputable def nephroidStringParamAt (L t₁ : ℝ) : ℝ :=
  @dite ℝ (t₁ ∈ nephroidStringDomain L) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Global string-construction billiard curve for constant string length `L`. -/
@[expose] noncomputable def nephroidStringBilliardTable (L t₁ : ℝ) : ℝ × ℝ :=
  nephroidTangentPoint t₁ (nephroidStringParamAt L t₁)

/-- Definitional formula for `nephroidStringBilliardTable`. -/
lemma nephroidStringBilliardTable_def (L t₁ : ℝ) :
    nephroidStringBilliardTable L t₁ = nephroidTangentPoint t₁ (nephroidStringParamAt L t₁) :=
  rfl

private lemma nephroidStringParamAt_def (L t₁ : ℝ) :
    nephroidStringParamAt L t₁ =
      @dite ℝ (t₁ ∈ nephroidStringDomain L) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

private lemma nephroidStringParamAt_spec {L t₁ : ℝ} (h : t₁ ∈ nephroidStringDomain L) :
    (t₁, nephroidStringParamAt L t₁) ∈ nephroidUpperDomain ∧
      nephroidStringLength t₁ (nephroidStringParamAt L t₁) = L := by
  rw [nephroidStringParamAt_def, dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec h

private lemma nephroidStringParamAt_unique {L t₁ t₂ : ℝ}
    (hq : (t₁, t₂) ∈ nephroidUpperDomain) (hL : nephroidStringLength t₁ t₂ = L) :
    nephroidStringParamAt L t₁ = t₂ := by
  have hsp := nephroidStringParamAt_spec ⟨t₂, hq, hL⟩
  exact (nephroidStringLength_strictMonoOn_snd t₁).injOn hsp.1 hq (hsp.2.trans hL.symm)

/-- For every `L : ℝ`, `nephroidStringDomain L` is open and `nephroidStringBilliardTable L` is
real-analytic, `C^∞` smooth, regular, has constant string length `L`, and has
`nephroidHalfClosedCurve` as an enclosing caustic on `nephroidStringDomain L`. -/
theorem nephroidStringBilliardTable_spec (L : ℝ) :
    IsOpen (nephroidStringDomain L) ∧
      AnalyticOnNhd ℝ (nephroidStringBilliardTable L) (nephroidStringDomain L) ∧
      ContDiffOn ℝ ∞ (nephroidStringBilliardTable L) (nephroidStringDomain L) ∧
      (∀ t₁ ∈ nephroidStringDomain L, nephroidStringBilliardTable L t₁ ∈ nephroidExteriorUpper) ∧
      (∀ t₁ ∈ nephroidStringDomain L,
        nephroidStringLengthAt (nephroidStringBilliardTable L t₁) = L) ∧
      (∀ t₁ ∈ nephroidStringDomain L, deriv (nephroidStringBilliardTable L) t₁ ≠ 0) ∧
      IsCausticForCurve (nephroidStringBilliardTable L) nephroidHalfClosedCurve
        (nephroidStringDomain L) Set.univ ∧
      (∀ t₁ ∈ nephroidStringDomain L, ∀ q ∈ nephroidHalfRegion,
        Dynamics.planarDet (deriv (nephroidStringBilliardTable L) t₁)
          (q - nephroidStringBilliardTable L t₁) ≠ 0) := by
  have hloc : ∀ t₁₀ ∈ nephroidStringDomain L, ∃ δ > 0,
      Set.Ioo (t₁₀ - δ) (t₁₀ + δ) ⊆ nephroidStringDomain L ∧
      AnalyticOnNhd ℝ (nephroidStringBilliardTable L) (Set.Ioo (t₁₀ - δ) (t₁₀ + δ)) ∧
      (∀ t₁ ∈ Set.Ioo (t₁₀ - δ) (t₁₀ + δ),
        nephroidStringBilliardTable L t₁ ∈ nephroidExteriorUpper ∧
        nephroidStringLengthAt (nephroidStringBilliardTable L t₁) = L ∧
        deriv (nephroidStringBilliardTable L) t₁ ≠ 0 ∧
        IsBilliardCausticAt nephroidHalfClosedCurve Set.univ
          (nephroidStringBilliardTable L t₁) (deriv (nephroidStringBilliardTable L) t₁) ∧
        ∀ q ∈ nephroidHalfRegion, Dynamics.planarDet (deriv (nephroidStringBilliardTable L) t₁)
          (q - nephroidStringBilliardTable L t₁) ≠ 0) := fun t₁₀ ht₁₀ ↦ by
    obtain ⟨hq₀, hL₀⟩ := nephroidStringParamAt_spec ht₁₀
    obtain ⟨δ, t₂, hδ, _, _, _, hdom, hΓ_ext, hΓ_len, hΓ_an, _, hΓ_reg, hΓ_caus, _, hΓ_enc⟩ :=
      exists_analytic_nephroidString_arc hq₀
    have heq_I : Set.EqOn (nephroidStringBilliardTable L)
        (fun t₁ ↦ nephroidTangentPoint t₁ (t₂ t₁)) (Set.Ioo (t₁₀ - δ) (t₁₀ + δ)) :=
      fun t₁ ht₁ ↦ by
        have hlen := (nephroidStringLengthAt_nephroidTangentPoint (hdom t₁ ht₁)).symm.trans
          ((hΓ_len t₁ ht₁).trans hL₀)
        rw [nephroidStringBilliardTable_def, nephroidStringParamAt_unique (hdom t₁ ht₁) hlen]
    refine ⟨δ, hδ, fun t₁ ht₁ ↦ ⟨t₂ t₁, hdom t₁ ht₁,
        (nephroidStringLengthAt_nephroidTangentPoint (hdom t₁ ht₁)).symm.trans
          ((hΓ_len t₁ ht₁).trans hL₀)⟩,
      fun t₁ ht₁ ↦ (hΓ_an t₁ ht₁).congr
        (eventually_of_mem ((isOpen_Ioo (a := t₁₀ - δ) (b := t₁₀ + δ)).mem_nhds ht₁) heq_I.symm),
      fun t₁ ht₁ ↦ ?_⟩
    have hev : nephroidStringBilliardTable L =ᶠ[𝓝 t₁]
        fun s ↦ nephroidTangentPoint s (t₂ s) :=
      eventually_of_mem ((isOpen_Ioo (a := t₁₀ - δ) (b := t₁₀ + δ)).mem_nhds ht₁) heq_I
    have hderiv_eq := hev.deriv_eq
    have hpt_eq := heq_I ht₁
    refine ⟨hpt_eq ▸ hΓ_ext t₁ ht₁, by rw [hpt_eq, hΓ_len t₁ ht₁, hL₀],
      hderiv_eq ▸ hΓ_reg t₁ ht₁, ?_, ?_⟩
    · rw [hpt_eq, hderiv_eq]
      exact hΓ_caus t₁ ht₁ (hΓ_an t₁ ht₁).differentiableAt (hΓ_reg t₁ ht₁)
    · simpa only [hpt_eq, hderiv_eq] using hΓ_enc t₁ ht₁
  have hopen : IsOpen (nephroidStringDomain L) := isOpen_iff_forall_mem_open.mpr fun t₁₀ ht₁₀ ↦ by
    obtain ⟨δ, hδ, hsub, _⟩ := hloc t₁₀ ht₁₀
    exact ⟨Set.Ioo (t₁₀ - δ) (t₁₀ + δ), hsub, isOpen_Ioo,
      ⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩⟩
  have han : AnalyticOnNhd ℝ (nephroidStringBilliardTable L) (nephroidStringDomain L) :=
    fun t₁ ht₁ ↦ by
      obtain ⟨δ, hδ, _, han, _⟩ := hloc t₁ ht₁
      exact han t₁ ⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩
  refine ⟨hopen, han, han.contDiffOn hopen.uniqueDiffOn,
    fun t₁ ht₁ ↦ ?_, fun t₁ ht₁ ↦ ?_, fun t₁ ht₁ ↦ ?_, fun t₁ ht₁ _ _ ↦ ?_, fun t₁ ht₁ ↦ ?_⟩
  all_goals obtain ⟨δ, hδ, _, _, hp⟩ := hloc t₁ ht₁
  all_goals have hp₀ := hp t₁ ⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩
  · exact hp₀.1
  · exact hp₀.2.1
  · exact hp₀.2.2.1
  · exact hp₀.2.2.2.1
  · exact hp₀.2.2.2.2

end StringConstruction

end Papers.arxiv_2608_07603

end
