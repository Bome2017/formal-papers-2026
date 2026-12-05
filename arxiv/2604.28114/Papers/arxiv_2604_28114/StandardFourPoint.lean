module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djordje Bogdanović, Marija Dimitrijević
   Ćirić, Stefan Djordjević, Richard J. Szabo, "BV quantization of $ϕ^3$-theory on $λ$-Minkowski
   space: Tree-level correlation functions", arXiv:2604.28114 (v1),
   https://arxiv.org/abs/2604.28114. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_28114.StandardThreePointAxial

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Standard Plane-Wave 4-Point Tree-Level Correlation Function & Axial Kinematics

Formalization of the 4-point plane-wave correlator and axial kinematics in Section 3.1 of
`arXiv:2604.28114v1` (`L472–721`), using standard Lean axioms:

1. **Standard 4-point correlation function (`\label{G4def}`, `\label{G4TreeTypical}`,
   `\label{DDSDSstandardS}`, `\label{DDSDSstandardT}`, `\label{DDSDSstandardU}`)**:
   `stdG4Integrand`, `stdG4OrdSmeared`, vertex-pair reversal `stdG4OrdSmeared_rev`,
   repaired channel correlator `stdG4ChannelSmeared`, full `S₄`-invariant 4-point correlator
   `stdG4Smeared` (`= (1/4) ∑_{σ ∈ S₄}` via `stdHPT4_perm_partition`), and `λ = 0` reduction
   `stdG4Smeared_zero_param`.
2. **Axial 4-point kinematics & orientation (`\label{eq:deltaU}` L696–721)**:
   `stdG4_axial_conservation_and_orientation`.
-/

public section

noncomputable section

open MeasureTheory Complex Real Filter Set
open scoped BigOperators Real SchwartzMap InnerProductSpace

namespace Papers.arxiv_2604_28114

/-! ### 1. Standard 4-point integrand, smeared correlator, and vertex-pair reversal -/

/-- Momentum-space 4-point integrand at `(p₁, p₂, p₄)` with solved `p₃ = (-p₄) +_⋆ (-p₁) +_⋆
(-p₂)` (`\label{DDSDSstandardS}` L490–492). -/
def stdG4Integrand (lam m eps : ℝ) (heps : 0 < eps)
    (ψ₁ ψ₂ ψ₃ ψ₄ : 𝓢(Minkowski4, ℂ)) (p₁ p₂ p₄ : Minkowski4) : ℂ :=
  let p₃ := starAdd lam (-p₄) (starAdd lam (-p₁) (-p₂))
  ψ₁ p₁ * ψ₂ p₂ * ψ₃ p₃ * ψ₄ p₄ *
    feynmanProp m eps heps p₁ * feynmanProp m eps heps p₂ *
    feynmanProp m eps heps p₃ * feynmanProp m eps heps p₄ *
    feynmanProp m eps heps (starAdd lam (-p₁) (-p₂))

theorem stdG4Integrand_def (lam m eps : ℝ) (heps : 0 < eps)
    (ψ₁ ψ₂ ψ₃ ψ₄ : 𝓢(Minkowski4, ℂ)) (p₁ p₂ p₄ : Minkowski4) :
    stdG4Integrand lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄ p₁ p₂ p₄ =
      let p₃ := starAdd lam (-p₄) (starAdd lam (-p₁) (-p₂))
      ψ₁ p₁ * ψ₂ p₂ * ψ₃ p₃ * ψ₄ p₄ *
        feynmanProp m eps heps p₁ * feynmanProp m eps heps p₂ *
        feynmanProp m eps heps p₃ * feynmanProp m eps heps p₄ *
        feynmanProp m eps heps (starAdd lam (-p₁) (-p₂)) := by rfl

/-- Ordered smeared standard plane-wave tree-level 1PI 4-point correlator corresponding to one
Wick-contraction class (`\label{DDSDSstandardS}` L490–492). -/
def stdG4OrdSmeared (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (ψ₁ ψ₂ ψ₃ ψ₄ : 𝓢(Minkowski4, ℂ)) : ℂ :=
  (-Complex.I * hbar) ^ 3 * (g / 6 : ℂ) ^ 2 * ((2 * Real.pi : ℝ) ^ 12 : ℂ)⁻¹ *
    ∫ p₁, ∫ p₂, ∫ p₄, stdG4Integrand lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄ p₁ p₂ p₄

/-- Unfolding identity for `stdG4OrdSmeared`. -/
theorem stdG4OrdSmeared_def (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (ψ₁ ψ₂ ψ₃ ψ₄ : 𝓢(Minkowski4, ℂ)) :
    stdG4OrdSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ ψ₄ =
      (-Complex.I * hbar) ^ 3 * (g / 6 : ℂ) ^ 2 * ((2 * Real.pi : ℝ) ^ 12 : ℂ)⁻¹ *
        ∫ p₁, ∫ p₂, ∫ p₄,
          let p₃ := starAdd lam (-p₄) (starAdd lam (-p₁) (-p₂))
          ψ₁ p₁ * ψ₂ p₂ * ψ₃ p₃ * ψ₄ p₄ *
            feynmanProp m eps heps p₁ * feynmanProp m eps heps p₂ *
            feynmanProp m eps heps p₃ * feynmanProp m eps heps p₄ *
            feynmanProp m eps heps (starAdd lam (-p₁) (-p₂)) := by rfl

theorem continuous_stdG4Integrand (lam m eps : ℝ) (heps : 0 < eps)
    (ψ₁ ψ₂ ψ₃ ψ₄ : 𝓢(Minkowski4, ℂ)) :
    Continuous (fun x : Minkowski4 × (Minkowski4 × Minkowski4) ↦
      stdG4Integrand lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄ x.1 x.2.1 x.2.2) := by
  have _ := continuous_starAdd_pair lam
  have hfp := continuous_feynmanProp m eps heps
  have hp12 : Continuous (fun x : Minkowski4 × (Minkowski4 × Minkowski4) ↦
      starAdd lam (-x.1) (-x.2.1)) :=
    (continuous_starAdd_pair lam).comp (continuous_fst.neg.prodMk continuous_snd.fst.neg)
  have hp3 : Continuous (fun x : Minkowski4 × (Minkowski4 × Minkowski4) ↦
      starAdd lam (-x.2.2) (starAdd lam (-x.1) (-x.2.1))) :=
    (continuous_starAdd_pair lam).comp (continuous_snd.snd.neg.prodMk hp12)
  have h1 : Continuous (fun x : Minkowski4 × (Minkowski4 × Minkowski4) ↦ ψ₁ x.1) :=
    ψ₁.continuous.comp continuous_fst
  have h2 : Continuous (fun x : Minkowski4 × (Minkowski4 × Minkowski4) ↦ ψ₂ x.2.1) :=
    ψ₂.continuous.comp continuous_snd.fst
  have h3 : Continuous (fun x : Minkowski4 × (Minkowski4 × Minkowski4) ↦
      ψ₃ (starAdd lam (-x.2.2) (starAdd lam (-x.1) (-x.2.1)))) := ψ₃.continuous.comp hp3
  have h4 : Continuous (fun x : Minkowski4 × (Minkowski4 × Minkowski4) ↦ ψ₄ x.2.2) :=
    ψ₄.continuous.comp continuous_snd.snd
  have g1 : Continuous (fun x : Minkowski4 × (Minkowski4 × Minkowski4) ↦
      feynmanProp m eps heps x.1) := hfp.comp continuous_fst
  have g2 : Continuous (fun x : Minkowski4 × (Minkowski4 × Minkowski4) ↦
      feynmanProp m eps heps x.2.1) := hfp.comp continuous_snd.fst
  have g3 : Continuous (fun x : Minkowski4 × (Minkowski4 × Minkowski4) ↦
      feynmanProp m eps heps (starAdd lam (-x.2.2) (starAdd lam (-x.1) (-x.2.1)))) :=
    hfp.comp hp3
  have g4 : Continuous (fun x : Minkowski4 × (Minkowski4 × Minkowski4) ↦
      feynmanProp m eps heps x.2.2) := hfp.comp continuous_snd.snd
  have g12 : Continuous (fun x : Minkowski4 × (Minkowski4 × Minkowski4) ↦
      feynmanProp m eps heps (starAdd lam (-x.1) (-x.2.1))) := hfp.comp hp12
  exact (((((((h1.mul h2).mul h3).mul h4).mul g1).mul g2).mul g3).mul g4).mul g12

theorem norm_stdG4Integrand_le (lam m eps : ℝ) (heps : 0 < eps)
    (ψ₁ ψ₂ ψ₃ ψ₄ : 𝓢(Minkowski4, ℂ)) (p₁ p₂ p₄ : Minkowski4) :
    ‖stdG4Integrand lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄ p₁ p₂ p₄‖ ≤
      SchwartzMap.seminorm ℂ 0 0 ψ₃ * eps⁻¹ ^ 5 *
        (‖ψ₁ p₁‖ * (‖ψ₂ p₂‖ * ‖ψ₄ p₄‖)) := by
  dsimp only [stdG4Integrand]
  have hb3 : ‖ψ₃ (starAdd lam (-p₄) (starAdd lam (-p₁) (-p₂)))‖ ≤
      SchwartzMap.seminorm ℂ 0 0 ψ₃ := ψ₃.norm_le_seminorm ℂ _
  have g1 := norm_feynmanProp_le m heps p₁
  have g2 := norm_feynmanProp_le m heps p₂
  have g3 := norm_feynmanProp_le m heps (starAdd lam (-p₄) (starAdd lam (-p₁) (-p₂)))
  have g4 := norm_feynmanProp_le m heps p₄
  have g12 := norm_feynmanProp_le m heps (starAdd lam (-p₁) (-p₂))
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
  calc ‖ψ₁ p₁‖ * ‖ψ₂ p₂‖ * ‖ψ₃ _‖ * ‖ψ₄ p₄‖ * ‖feynmanProp m eps heps p₁‖ *
        ‖feynmanProp m eps heps p₂‖ * ‖feynmanProp m eps heps _‖ *
        ‖feynmanProp m eps heps p₄‖ * ‖feynmanProp m eps heps _‖
      ≤ ‖ψ₁ p₁‖ * ‖ψ₂ p₂‖ * SchwartzMap.seminorm ℂ 0 0 ψ₃ * ‖ψ₄ p₄‖ *
          eps⁻¹ * eps⁻¹ * eps⁻¹ * eps⁻¹ * eps⁻¹ := by gcongr
    _ = SchwartzMap.seminorm ℂ 0 0 ψ₃ * eps⁻¹ ^ 5 * (‖ψ₁ p₁‖ * (‖ψ₂ p₂‖ * ‖ψ₄ p₄‖)) := by ring

theorem integrable_stdG4Integrand_prod (lam m eps : ℝ) (heps : 0 < eps)
    (ψ₁ ψ₂ ψ₃ ψ₄ : 𝓢(Minkowski4, ℂ)) :
    Integrable (fun x : Minkowski4 × (Minkowski4 × Minkowski4) ↦
      stdG4Integrand lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄ x.1 x.2.1 x.2.2)
      (volume.prod (volume.prod volume)) := by
  refine (((ψ₁.integrable (μ := volume)).norm.mul_prod
    ((ψ₂.integrable (μ := volume)).norm.mul_prod (ψ₄.integrable (μ := volume)).norm)).const_mul
    (SchwartzMap.seminorm ℂ 0 0 ψ₃ * eps⁻¹ ^ 5)).mono'
    (continuous_stdG4Integrand lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ⟨p₁, p₂, p₄⟩ ↦
      norm_stdG4Integrand_le lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄ p₁ p₂ p₄)

theorem integrable_stdG4Integrand_p24 (lam m eps : ℝ) (heps : 0 < eps)
    (ψ₁ ψ₂ ψ₃ ψ₄ : 𝓢(Minkowski4, ℂ)) (p₁ : Minkowski4) :
    Integrable (Function.uncurry fun p₂ p₄ : Minkowski4 ↦
      stdG4Integrand lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄ p₁ p₂ p₄) (volume.prod volume) := by
  have hcont : Continuous (fun z : Minkowski4 × Minkowski4 ↦
      stdG4Integrand lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄ p₁ z.1 z.2) :=
    (continuous_stdG4Integrand lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄).comp
      (continuous_const.prodMk continuous_id)
  refine (((ψ₂.integrable (μ := volume)).norm.mul_prod
    (ψ₄.integrable (μ := volume)).norm).const_mul
    (SchwartzMap.seminorm ℂ 0 0 ψ₃ * eps⁻¹ ^ 5 * ‖ψ₁ p₁‖)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ⟨p₂, p₄⟩ ↦ by
      dsimp only [Function.uncurry]
      calc ‖stdG4Integrand lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄ p₁ p₂ p₄‖
          ≤ SchwartzMap.seminorm ℂ 0 0 ψ₃ * eps⁻¹ ^ 5 * (‖ψ₁ p₁‖ * (‖ψ₂ p₂‖ * ‖ψ₄ p₄‖)) :=
            norm_stdG4Integrand_le lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄ p₁ p₂ p₄
        _ = SchwartzMap.seminorm ℂ 0 0 ψ₃ * eps⁻¹ ^ 5 * ‖ψ₁ p₁‖ *
              (‖ψ₂ p₂‖ * ‖ψ₄ p₄‖) := by ring)

theorem integrable_stdG4Integrand_p12_outer (lam m eps : ℝ) (heps : 0 < eps)
    (ψ₁ ψ₂ ψ₃ ψ₄ : 𝓢(Minkowski4, ℂ)) :
    Integrable (Function.uncurry fun p₁ p₂ : Minkowski4 ↦
      ∫ p₄ : Minkowski4, stdG4Integrand lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄ p₁ p₂ p₄)
      (volume.prod volume) := by
  let e : (Minkowski4 × Minkowski4) × Minkowski4 ≃ᵐ Minkowski4 × (Minkowski4 × Minkowski4) :=
    MeasurableEquiv.prodAssoc
  have hmp : MeasurePreserving e
      ((volume.prod volume).prod volume) (volume.prod (volume.prod volume)) :=
    ⟨e.measurable, Measure.prodAssoc_prod⟩
  have hint := (hmp.integrable_comp_emb e.measurableEmbedding).mpr
    (integrable_stdG4Integrand_prod lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄)
  exact hint.integral_prod_left

private lemma integral_stdG4_pull_p1_in (lam m eps : ℝ) (heps : 0 < eps)
    (ψ₁ ψ₂ ψ₃ ψ₄ : 𝓢(Minkowski4, ℂ)) :
    (∫ p₁, ∫ p₂, ∫ p₄, stdG4Integrand lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄ p₁ p₂ p₄) =
      ∫ p₂, ∫ p₄, ∫ p₁, stdG4Integrand lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄ p₁ p₂ p₄ := by
  have h3 := integrable_stdG4Integrand_prod lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄
  have hL : (∫ p₁, ∫ p₂, ∫ p₄, stdG4Integrand lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄ p₁ p₂ p₄) =
      ∫ x : Minkowski4 × (Minkowski4 × Minkowski4),
        stdG4Integrand lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄ x.1 x.2.1 x.2.2
        ∂(volume.prod (volume.prod volume)) := by
    rw [integral_prod (fun x : Minkowski4 × (Minkowski4 × Minkowski4) ↦
      stdG4Integrand lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄ x.1 x.2.1 x.2.2) h3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p₁ ↦ ?_)
    exact (integral_prod (fun z : Minkowski4 × Minkowski4 ↦
      stdG4Integrand lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄ p₁ z.1 z.2)
      (integrable_stdG4Integrand_p24 lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄ p₁)).symm
  have hR : (∫ z : Minkowski4 × Minkowski4, ∫ p₁,
        stdG4Integrand lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄ p₁ z.1 z.2 ∂volume
        ∂(volume.prod volume)) =
      ∫ p₂, ∫ p₄, ∫ p₁, stdG4Integrand lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄ p₁ p₂ p₄ :=
    integral_prod (fun z : Minkowski4 × Minkowski4 ↦
      ∫ p₁, stdG4Integrand lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄ p₁ z.1 z.2) h3.integral_prod_right
  rw [hL, integral_prod_symm (fun x : Minkowski4 × (Minkowski4 × Minkowski4) ↦
    stdG4Integrand lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄ x.1 x.2.1 x.2.2) h3, hR]

/-- Exact vertex-pair reversal invariance of `stdG4OrdSmeared`: swapping `(ψ₁, ψ₂)` with
`(ψ₃, ψ₄)` leaves the smeared 4-point ordering invariant (`F a b c d = F c d a b`). -/
theorem stdG4OrdSmeared_rev (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (ψ₁ ψ₂ ψ₃ ψ₄ : 𝓢(Minkowski4, ℂ)) :
    stdG4OrdSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ ψ₄ =
      stdG4OrdSmeared lam g m eps heps hbar ψ₃ ψ₄ ψ₁ ψ₂ := by
  rw [stdG4OrdSmeared, stdG4OrdSmeared]
  congr 1
  rw [integral_stdG4_pull_p1_in lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄,
    integral_stdG4_pull_p1_in lam m eps heps ψ₃ ψ₄ ψ₁ ψ₂]
  have h3' := integrable_stdG4Integrand_prod lam m eps heps ψ₃ ψ₄ ψ₁ ψ₂
  conv_rhs =>
    rw [integral_integral_swap
      (f := fun p₂ p₄ ↦ ∫ p₁, stdG4Integrand lam m eps heps ψ₃ ψ₄ ψ₁ ψ₂ p₁ p₂ p₄)
      h3'.integral_prod_right]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p₂ ↦
    integral_congr_ae (Filter.Eventually.of_forall fun p₄ ↦ ?_))
  dsimp only
  let negEquiv : Minkowski4 ≃ᵐ Minkowski4 :=
    { toFun := Neg.neg, invFun := Neg.neg, left_inv := neg_neg, right_inv := neg_neg,
      measurable_toFun := measurable_neg, measurable_invFun := measurable_neg }
  have hmp1 : MeasurePreserving (starAddEquiv lam (-p₄)) volume volume :=
    measurePreserving_starAddEquiv lam (-p₄)
  have hmp2 : MeasurePreserving negEquiv volume volume :=
    Measure.measurePreserving_neg volume
  have hmp3 : MeasurePreserving (starAddEquiv lam p₂) volume volume :=
    measurePreserving_starAddEquiv lam p₂
  rw [← hmp1.integral_comp' (fun p₃ ↦ stdG4Integrand lam m eps heps ψ₃ ψ₄ ψ₁ ψ₂ p₃ p₄ p₂),
    ← hmp2.integral_comp' (fun q ↦ stdG4Integrand lam m eps heps ψ₃ ψ₄ ψ₁ ψ₂
      (starAddEquiv lam (-p₄) q) p₄ p₂),
    ← hmp3.integral_comp' (fun p₁ ↦ stdG4Integrand lam m eps heps ψ₃ ψ₄ ψ₁ ψ₂
      (starAddEquiv lam (-p₄) (negEquiv p₁)) p₄ p₂)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p₁ ↦ ?_)
  have hneg : ∀ x : Minkowski4, negEquiv x = -x := fun _ ↦ rfl
  simp only [starAddEquiv_apply, hneg, stdG4Integrand]
  set p₃ := starAdd lam (-p₄) (starAdd lam (-p₁) (-p₂))
  have hp3 : starAdd lam (-p₄) (-(starAdd lam p₂ p₁)) = p₃ := by
    rw [neg_starAdd_rev]
  have hp34 : starAdd lam (-p₃) (-p₄) = starAdd lam p₂ p₁ := by
    calc starAdd lam (-p₃) (-p₄)
        = starAdd lam (starAdd lam (starAdd lam p₂ p₁) p₄) (-p₄) := by
          dsimp only [p₃]; rw [neg_starAdd_rev, neg_starAdd_rev, neg_neg, neg_neg, neg_neg]
      _ = starAdd lam (starAdd lam p₂ p₁) (starAdd lam p₄ (-p₄)) := starAdd_assoc _ _ _ _
      _ = starAdd lam p₂ p₁ := by
          rw [(starAdd_eq_zero_iff lam p₄ (-p₄)).mpr (add_neg_cancel p₄), starAdd_zero]
  have hp1 : starAdd lam (-p₂) (starAdd lam (-p₃) (-p₄)) = p₁ := by
    rw [hp34, ← starAdd_assoc, (starAdd_eq_zero_iff lam (-p₂) p₂).mpr (neg_add_cancel p₂),
      zero_starAdd]
  have hprop : feynmanProp m eps heps (starAdd lam (-p₃) (-p₄)) =
      feynmanProp m eps heps (starAdd lam (-p₁) (-p₂)) := by
    rw [hp34, ← neg_starAdd_rev, feynmanProp_neg]
  rw [hp3, hp1, hprop]
  ring

/-! ### 2. Channel and full `S₄` correlators, HPT average, and `λ = 0` limit -/

/-- Repaired smeared single-channel 4-point standard plane-wave correlator averaging the four
distinct internal-momentum and momentum-conservation orderings (`\label{DDSDSstandardS}`
repaired). -/
def stdG4ChannelSmeared (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (ψ₁ ψ₂ ψ₃ ψ₄ : 𝓢(Minkowski4, ℂ)) : ℂ :=
  (2 : ℂ)⁻¹ * (stdG4OrdSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ ψ₄ +
    stdG4OrdSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₄ ψ₃ +
    stdG4OrdSmeared lam g m eps heps hbar ψ₂ ψ₁ ψ₃ ψ₄ +
    stdG4OrdSmeared lam g m eps heps hbar ψ₂ ψ₁ ψ₄ ψ₃)

theorem stdG4ChannelSmeared_def (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (ψ₁ ψ₂ ψ₃ ψ₄ : 𝓢(Minkowski4, ℂ)) :
    stdG4ChannelSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ ψ₄ =
      (2 : ℂ)⁻¹ * (stdG4OrdSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ ψ₄ +
        stdG4OrdSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₄ ψ₃ +
        stdG4OrdSmeared lam g m eps heps hbar ψ₂ ψ₁ ψ₃ ψ₄ +
        stdG4OrdSmeared lam g m eps heps hbar ψ₂ ψ₁ ψ₄ ψ₃) := by rfl

/-- Repaired full `S₄`-invariant standard plane-wave tree-level 1PI 4-point correlator (`s + t + u`
channels summed over all `24` HPT Wick contractions divided by `4`). -/
def stdG4Smeared (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (ψ₁ ψ₂ ψ₃ ψ₄ : 𝓢(Minkowski4, ℂ)) : ℂ :=
  stdG4ChannelSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ ψ₄ +
    stdG4ChannelSmeared lam g m eps heps hbar ψ₁ ψ₃ ψ₂ ψ₄ +
    stdG4ChannelSmeared lam g m eps heps hbar ψ₁ ψ₄ ψ₂ ψ₃

theorem stdG4Smeared_def (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (ψ₁ ψ₂ ψ₃ ψ₄ : 𝓢(Minkowski4, ℂ)) :
    stdG4Smeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ ψ₄ =
      stdG4ChannelSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ ψ₄ +
        stdG4ChannelSmeared lam g m eps heps hbar ψ₁ ψ₃ ψ₂ ψ₄ +
        stdG4ChannelSmeared lam g m eps heps hbar ψ₁ ψ₄ ψ₂ ψ₃ := by rfl

/-- Literal paper single-channel 4-point formula from `\label{DDSDSstandardS}`,
`\label{DDSDSstandardT}`, `\label{DDSDSstandardU}` (`L490–493`, `L556–558`, `L620–622`), omitting
the `ψ₁ ↔ ψ₂` vertex-ordering terms. -/
def stdG4PaperChannelSmeared (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (ψ₁ ψ₂ ψ₃ ψ₄ : 𝓢(Minkowski4, ℂ)) : ℂ :=
  stdG4OrdSmeared lam g m eps heps hbar ψ₂ ψ₁ ψ₃ ψ₄ +
    stdG4OrdSmeared lam g m eps heps hbar ψ₂ ψ₁ ψ₄ ψ₃

theorem stdG4PaperChannelSmeared_def (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (ψ₁ ψ₂ ψ₃ ψ₄ : 𝓢(Minkowski4, ℂ)) :
    stdG4PaperChannelSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ ψ₄ =
      stdG4OrdSmeared lam g m eps heps hbar ψ₂ ψ₁ ψ₃ ψ₄ +
        stdG4OrdSmeared lam g m eps heps hbar ψ₂ ψ₁ ψ₄ ψ₃ := by rfl

/-- Literal paper `s + t + u` 4-point correlator summing `stdG4PaperChannelSmeared` over the
three channels `(12|34)`, `(13|24)`, `(14|23)`. -/
def stdG4PaperSmeared (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (ψ₁ ψ₂ ψ₃ ψ₄ : 𝓢(Minkowski4, ℂ)) : ℂ :=
  stdG4PaperChannelSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ ψ₄ +
    stdG4PaperChannelSmeared lam g m eps heps hbar ψ₁ ψ₃ ψ₂ ψ₄ +
    stdG4PaperChannelSmeared lam g m eps heps hbar ψ₁ ψ₄ ψ₂ ψ₃

theorem stdG4PaperSmeared_def (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (ψ₁ ψ₂ ψ₃ ψ₄ : 𝓢(Minkowski4, ℂ)) :
    stdG4PaperSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ ψ₄ =
      stdG4PaperChannelSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ ψ₄ +
        stdG4PaperChannelSmeared lam g m eps heps hbar ψ₁ ψ₃ ψ₂ ψ₄ +
        stdG4PaperChannelSmeared lam g m eps heps hbar ψ₁ ψ₄ ψ₂ ψ₃ := by rfl

/-- HPT `S₄` Wick-contraction average identity via `stdHPT4_perm_partition`. -/
theorem stdG4Smeared_eq_hpt_average (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (ψ : Fin 4 → 𝓢(Minkowski4, ℂ)) :
    (4 : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin 4),
        stdG4OrdSmeared lam g m eps heps hbar (ψ (σ 0)) (ψ (σ 1)) (ψ (σ 2)) (ψ (σ 3)) =
      stdG4Smeared lam g m eps heps hbar (ψ 0) (ψ 1) (ψ 2) (ψ 3) := by
  let F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ := fun a b c d ↦
    stdG4OrdSmeared lam g m eps heps hbar (ψ a) (ψ b) (ψ c) (ψ d)
  have hpart := stdHPT4_perm_partition F (fun a b c d ↦
    stdG4OrdSmeared_rev lam g m eps heps hbar (ψ a) (ψ b) (ψ c) (ψ d))
  change (4 : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin 4), F (σ 0) (σ 1) (σ 2) (σ 3) = _
  rw [hpart, stdG4Smeared_def, stdG4ChannelSmeared_def, stdG4ChannelSmeared_def,
    stdG4ChannelSmeared_def]
  dsimp only [F]
  ring

/-- Full `S₄` permutation invariance of the repaired standard 4-point correlator `stdG4Smeared`. -/
theorem stdG4Smeared_perm (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (ψ : Fin 4 → 𝓢(Minkowski4, ℂ)) (σ : Equiv.Perm (Fin 4)) :
    stdG4Smeared lam g m eps heps hbar (ψ (σ 0)) (ψ (σ 1)) (ψ (σ 2)) (ψ (σ 3)) =
      stdG4Smeared lam g m eps heps hbar (ψ 0) (ψ 1) (ψ 2) (ψ 3) := by
  change stdG4Smeared lam g m eps heps hbar ((ψ ∘ σ) 0) ((ψ ∘ σ) 1) ((ψ ∘ σ) 2) ((ψ ∘ σ) 3) = _
  rw [← stdG4Smeared_eq_hpt_average lam g m eps heps hbar (ψ ∘ σ),
    ← stdG4Smeared_eq_hpt_average lam g m eps heps hbar ψ]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft σ)
    (fun τ ↦ stdG4OrdSmeared lam g m eps heps hbar
      (ψ (σ (τ 0))) (ψ (σ (τ 1))) (ψ (σ (τ 2))) (ψ (σ (τ 3))))
    (fun τ ↦ stdG4OrdSmeared lam g m eps heps hbar (ψ (τ 0)) (ψ (τ 1)) (ψ (τ 2)) (ψ (τ 3)))
    (fun _ ↦ rfl)

/-- Commutative (`λ = 0`) limit: all four orderings within each channel coincide, so
`stdG4ChannelSmeared` and `stdG4Smeared` match `stdG4PaperChannelSmeared` and
`stdG4PaperSmeared`. -/
theorem stdG4Smeared_zero_param (g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (ψ₁ ψ₂ ψ₃ ψ₄ : 𝓢(Minkowski4, ℂ)) :
    stdG4ChannelSmeared 0 g m eps heps hbar ψ₁ ψ₂ ψ₃ ψ₄ =
      stdG4PaperChannelSmeared 0 g m eps heps hbar ψ₁ ψ₂ ψ₃ ψ₄ ∧
    stdG4Smeared 0 g m eps heps hbar ψ₁ ψ₂ ψ₃ ψ₄ =
      stdG4PaperSmeared 0 g m eps heps hbar ψ₁ ψ₂ ψ₃ ψ₄ := by
  have h12 : ∀ a b c d : 𝓢(Minkowski4, ℂ),
      stdG4OrdSmeared 0 g m eps heps hbar b a c d =
        stdG4OrdSmeared 0 g m eps heps hbar a b c d := by
    intro a b c d
    rw [stdG4OrdSmeared, stdG4OrdSmeared]
    congr 1
    rw [integral_integral_swap (integrable_stdG4Integrand_p12_outer 0 m eps heps b a c d)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p₁ ↦
      integral_congr_ae (Filter.Eventually.of_forall fun p₂ ↦
        integral_congr_ae (Filter.Eventually.of_forall fun p₄ ↦ ?_)))
    dsimp only [stdG4Integrand]
    rw [starAdd_zero_param, starAdd_zero_param, add_comm (-p₂) (-p₁),
      ← starAdd_zero_param (-p₁) (-p₂), ← starAdd_zero_param]
    ring
  have h34 : ∀ a b c d : 𝓢(Minkowski4, ℂ),
      stdG4OrdSmeared 0 g m eps heps hbar a b d c =
        stdG4OrdSmeared 0 g m eps heps hbar a b c d := by
    intro a b c d
    rw [stdG4OrdSmeared_rev 0 g m eps heps hbar a b d c, h12 c d a b,
      ← stdG4OrdSmeared_rev 0 g m eps heps hbar a b c d]
  have hchan : ∀ a b c d : 𝓢(Minkowski4, ℂ),
      stdG4ChannelSmeared 0 g m eps heps hbar a b c d =
        stdG4PaperChannelSmeared 0 g m eps heps hbar a b c d := fun a b c d ↦ by
    rw [stdG4ChannelSmeared_def, stdG4PaperChannelSmeared_def, h12 a b c d, h12 a b d c,
      h34 a b c d]
    ring
  refine ⟨hchan ψ₁ ψ₂ ψ₃ ψ₄, ?_⟩
  rw [stdG4Smeared_def, stdG4PaperSmeared_def, hchan ψ₁ ψ₂ ψ₃ ψ₄, hchan ψ₁ ψ₃ ψ₂ ψ₄,
    hchan ψ₁ ψ₄ ψ₂ ψ₃]

/-! ### 3. Axial four-point kinematics & orientation (`\label{eq:deltaU}` L696–721) -/

/-- Axial four-point momentum conservation, rotated transverse momentum law (`α₃ = α₄`),
`stdG4Integrand` & `stdHPT4ChannelFactor` reduction, left/right-handed orientation reversal
between the two channel orderings, and `λ = 0` antiparallel reduction (`\label{eq:deltaU}`
L696–721). -/
theorem stdG4_axial_conservation_and_orientation (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (E₁ p₁z E₂ p₂z : ℝ) :
    (∀ p₃ p₄ : Minkowski4,
      starAdd lam (starAdd lam (starAdd lam (-p₄) (-p₃)) (-axialMomentum E₂ p₂z))
          (-axialMomentum E₁ p₁z) = 0 ↔
        p₄ 0 = -(E₁ + E₂ + p₃ 0) ∧ p₄ 3 = -(p₁z + p₂z + p₃ 3) ∧
        p₄ 1 = -(p₃ 1 * Real.cos (lam / 2 * (p₁z + p₂z)) -
          p₃ 2 * Real.sin (lam / 2 * (p₁z + p₂z))) ∧
        p₄ 2 = -(p₃ 1 * Real.sin (lam / 2 * (p₁z + p₂z)) +
          p₃ 2 * Real.cos (lam / 2 * (p₁z + p₂z)))) ∧
    (∀ p₄ : Minkowski4,
      starAdd lam (-p₄) (starAdd lam (-axialMomentum E₁ p₁z) (-axialMomentum E₂ p₂z)) =
        axialRotNeg lam (E₁ + E₂) (p₁z + p₂z) p₄ ∧
      (axialRotNeg lam (E₁ + E₂) (p₁z + p₂z) p₄) 1 ^ 2 +
        (axialRotNeg lam (E₁ + E₂) (p₁z + p₂z) p₄) 2 ^ 2 = p₄ 1 ^ 2 + p₄ 2 ^ 2) ∧
    (∀ (ψ₁ ψ₂ ψ₃ ψ₄ : 𝓢(Minkowski4, ℂ)) (p₄ : Minkowski4),
      stdG4Integrand lam m eps heps ψ₁ ψ₂ ψ₃ ψ₄
          (axialMomentum E₁ p₁z) (axialMomentum E₂ p₂z) p₄ =
        ψ₁ (axialMomentum E₁ p₁z) * ψ₂ (axialMomentum E₂ p₂z) *
          ψ₃ (axialRotNeg lam (E₁ + E₂) (p₁z + p₂z) p₄) * ψ₄ p₄ *
          feynmanProp m eps heps (axialMomentum E₁ p₁z) *
          feynmanProp m eps heps (axialMomentum E₂ p₂z) *
          feynmanProp m eps heps (axialRotNeg lam (E₁ + E₂) (p₁z + p₂z) p₄) *
          feynmanProp m eps heps p₄ *
          feynmanProp m eps heps (axialMomentum (E₁ + E₂) (p₁z + p₂z))) ∧
    (∀ p₃ p₄ : Minkowski4,
      stdHPT4ChannelFactor lam g m eps heps hbar
          (axialMomentum E₁ p₁z) (axialMomentum E₂ p₂z) p₃ p₄ =
        (-Complex.I * hbar) ^ 3 * (g / 6 : ℂ) ^ 2 *
          feynmanProp m eps heps (axialMomentum E₁ p₁z) *
          feynmanProp m eps heps (axialMomentum E₂ p₂z) *
          feynmanProp m eps heps p₃ * feynmanProp m eps heps p₄ *
          feynmanProp m eps heps (axialMomentum (E₁ + E₂) (p₁z + p₂z))) ∧
    (∀ {p₃ p₄ p₄' : Minkowski4},
      starAdd lam (starAdd lam (starAdd lam (-p₄) (-p₃)) (-axialMomentum E₂ p₂z))
        (-axialMomentum E₁ p₁z) = 0 →
      starAdd lam (starAdd lam (starAdd lam (-p₃) (-p₄')) (-axialMomentum E₂ p₂z))
        (-axialMomentum E₁ p₁z) = 0 →
      transverseDet p₃ p₄' = -transverseDet p₃ p₄ ∧
      (Real.sin (lam / 2 * (p₁z + p₂z)) ≠ 0 → (p₃ 1 ≠ 0 ∨ p₃ 2 ≠ 0) →
        transverseDet p₃ p₄ * transverseDet p₃ p₄' < 0)) ∧
    (∀ p₃ : Minkowski4,
      axialRotNeg 0 (E₁ + E₂) (p₁z + p₂z) p₃ =
        WithLp.toLp 2 ![-(E₁ + E₂ + p₃ 0), -p₃ 1, -p₃ 2, -(p₁z + p₂z + p₃ 3)]) := by
  have h12 : starAdd lam (-axialMomentum E₁ p₁z) (-axialMomentum E₂ p₂z) =
      axialMomentum (-(E₁ + E₂)) (-(p₁z + p₂z)) := by
    simp only [neg_axialMomentum, starAdd_def, axialMomentum_apply_three, lambdaRot_axialMomentum,
      axialMomentum_add]
    congr 1 <;> ring
  have hp12_prop : feynmanProp m eps heps
      (starAdd lam (-axialMomentum E₁ p₁z) (-axialMomentum E₂ p₂z)) =
      feynmanProp m eps heps (axialMomentum (E₁ + E₂) (p₁z + p₂z)) := by
    rw [h12, ← neg_axialMomentum, feynmanProp_neg]
  have hrot_eq : ∀ p₄ : Minkowski4,
      starAdd lam (-p₄) (starAdd lam (-axialMomentum E₁ p₁z) (-axialMomentum E₂ p₂z)) =
        axialRotNeg lam (E₁ + E₂) (p₁z + p₂z) p₄ := fun p₄ ↦ by
    have h0 := (starAdd_four_neg_axial_eq_zero_iff_eq_axialRotNeg lam E₁ p₁z E₂ p₂z p₄
      (axialRotNeg lam (E₁ + E₂) (p₁z + p₂z) p₄)).mpr rfl
    have h12' : starAdd lam (-axialMomentum E₂ p₂z) (-axialMomentum E₁ p₁z) =
        axialMomentum (-(E₁ + E₂)) (-(p₁z + p₂z)) := by
      simp only [neg_axialMomentum, starAdd_def, axialMomentum_apply_three,
        lambdaRot_axialMomentum, axialMomentum_add]
      congr 1 <;> ring
    rw [starAdd_assoc, starAdd_assoc, h12', starAdd_eq_zero_iff, neg_add_eq_zero] at h0
    rw [h12]
    exact h0.symm
  refine ⟨starAdd_four_neg_axial_eq_zero_iff lam E₁ p₁z E₂ p₂z, fun p₄ ↦
      ⟨hrot_eq p₄, axialRot_transverse_norm_sq lam (E₁ + E₂) (p₁z + p₂z) p₄⟩,
    fun ψ₁ ψ₂ ψ₃ ψ₄ p₄ ↦ ?_,
    fun p₃ p₄ ↦ stdHPT4ChannelFactor_axial_eq lam g m eps heps hbar E₁ p₁z E₂ p₂z p₃ p₄,
    fun h₁ h₂ ↦ ⟨(axialRot_determinant_and_orientation lam E₁ p₁z E₂ p₂z h₁ h₂).2.2.1,
      (axialRot_determinant_and_orientation lam E₁ p₁z E₂ p₂z h₁ h₂).2.2.2⟩,
    fun p₃ ↦ ?_⟩
  · rw [stdG4Integrand_def, hrot_eq p₄, hp12_prop]
  · ext i; fin_cases i <;> simp [axialRotNeg_def]

end Papers.arxiv_2604_28114

end
