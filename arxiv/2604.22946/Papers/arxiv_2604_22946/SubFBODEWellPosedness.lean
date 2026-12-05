module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gokce Dayanikli, "Modeling
   Epidemic Spread with Strategic Vaccination and Socialization: a Mean Field Game Analysis",
   arXiv:2604.22946, https://arxiv.org/abs/2604.22946. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22946.SubFBODEOperators

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Sub-FBODE Well-Posedness and Continuous Dependence on Vaccination Switching Times

Constructs the unique Carathéodory solution `(u^{t₁}, p^{t₁})` of the sub-FBODE with exogenously
fixed vaccination jump-time vector `t₁ : Fin K → ℝ` via the Banach fixed-point theorem on
`SimplexFlowSpace G` under `IsShortTimeContraction G`, proves a priori simplex invariance and value
bounds for arbitrary sub-FBODE solutions yielding uniqueness on `[0, G.horizon]`, and establishes
uniform-norm Lipschitz (hence continuous) dependence of `t₁ ↦ u^{t₁}(S)` in
`C([0, G.horizon], EuclideanSpace ℝ (Fin K))`.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2604_22946`:

- **Canonical sub-FBODE solution**: `subFBODESolFlow`, `subFBODESolP`, `subFBODESolU`,
  `subFBODESolP_mem_simplex`, `subFBODESolU_S_mem_Icc`, `isSubFBODESolution_subFBODESol`.
- **A priori bounds and uniqueness (Lemma 2.6)**: `uIR_eq_of_isSubFBODESolution`,
  `simplex_of_isSubFBODESolution`, `uS_mem_Icc_of_isSubFBODESolution`, `subFBODESol_unique`,
  `existsUnique_subFBODESolution`.
- **Continuous dependence on switching times (Lemma 2.7)**: `subFBODESolFlow_dist_le`,
  `subFBODESolU_S_dist_le`, `subFBODESolUSPath`, `subFBODESolUSPath_apply`,
  `continuous_subFBODESolUSPath`, `continuousOn_subFBODESolUSPath`.

## Source correspondence

Anchored to `main_bb_arxiv.tex` (`arXiv:2604.22946`):
- Lemma 2.6 (`\label{lemma:sub_wellposedness}`, lines 424–427 & 783–861):
  `existsUnique_subFBODESolution`.
- Lemma 2.7 (`\label{lemma:sub_continuity}`, lines 431–438 & 863–1039):
  `subFBODESolUSPath`, `continuous_subFBODESolUSPath`, `continuousOn_subFBODESolUSPath`.

## Formalization Notes

None.
-/

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

public section

namespace Papers.arxiv_2604_22946

/-! ### Canonical Banach Fixed-Point Solution of the Sub-FBODE -/

section SubFBODESolution

/-- Unique Banach fixed point `p^{t₁} ∈ SimplexFlowSpace G` of `subFBODEFixedPtMap G t₁` under
`IsShortTimeContraction G`. -/
noncomputable def subFBODESolFlow {K : ℕ} (G : MultiPopSIR K) (hG : IsShortTimeContraction G)
    (t₁ : Fin K → ℝ) : SimplexFlowSpace G :=
  (contractingWith_subFBODEFixedPtMap G hG t₁).fixedPoint (subFBODEFixedPtMap G t₁)

/-- `subFBODESolFlow G hG t₁` is a fixed point of `subFBODEFixedPtMap G t₁`. -/
theorem isFixedPt_subFBODESolFlow {K : ℕ} (G : MultiPopSIR K) (hG : IsShortTimeContraction G)
    (t₁ : Fin K → ℝ) :
    Function.IsFixedPt (subFBODEFixedPtMap G t₁) (subFBODESolFlow G hG t₁) :=
  (contractingWith_subFBODEFixedPtMap G hG t₁).fixedPoint_isFixedPt

/-- Canonical density trajectory `p^{t₁}` of the sub-FBODE, extended continuously from
`subFBODESolFlow G hG t₁` to `ℝ`. -/
noncomputable def subFBODESolP {K : ℕ} (G : MultiPopSIR K) (hG : IsShortTimeContraction G)
    (t₁ : Fin K → ℝ) (k : Fin K) (t : ℝ) : EuclideanSpace ℝ EpidemicState :=
  Set.IccExtend G.horizon_pos.le (subFBODESolFlow G hG t₁).1 t k

/-- Canonical value-function trajectory `u^{t₁}` of the sub-FBODE. -/
noncomputable def subFBODESolU {K : ℕ} (G : MultiPopSIR K) (hG : IsShortTimeContraction G)
    (t₁ : Fin K → ℝ) : Fin K → EpidemicState → ℝ → ℝ :=
  subFBODEBackU G t₁ (subFBODESolFlow G hG t₁)

/-- Unfolding lemma for `subFBODESolP`. -/
theorem subFBODESolP_def {K : ℕ} (G : MultiPopSIR K) (hG : IsShortTimeContraction G)
    (t₁ : Fin K → ℝ) (k : Fin K) (t : ℝ) :
    subFBODESolP G hG t₁ k t = Set.IccExtend G.horizon_pos.le (subFBODESolFlow G hG t₁).1 t k := by
  dsimp only [subFBODESolP]

/-- Unfolding lemma for `subFBODESolU`. -/
theorem subFBODESolU_def {K : ℕ} (G : MultiPopSIR K) (hG : IsShortTimeContraction G)
    (t₁ : Fin K → ℝ) :
    subFBODESolU G hG t₁ = subFBODEBackU G t₁ (subFBODESolFlow G hG t₁) := by
  dsimp only [subFBODESolU]

/-- Infected component of `subFBODESolU`. -/
@[simp] theorem subFBODESolU_I {K : ℕ} (G : MultiPopSIR K) (hG : IsShortTimeContraction G)
    (t₁ : Fin K → ℝ) (k : Fin K) :
    subFBODESolU G hG t₁ k .I = subFBODEValI G k := by
  dsimp only [subFBODESolU]; rfl

/-- Recovered component of `subFBODESolU`. -/
@[simp] theorem subFBODESolU_R {K : ℕ} (G : MultiPopSIR K) (hG : IsShortTimeContraction G)
    (t₁ : Fin K → ℝ) (k : Fin K) :
    subFBODESolU G hG t₁ k .R = fun _ ↦ 0 := by
  dsimp only [subFBODESolU]; rfl

/-- Simplex membership of `subFBODESolP G hG t₁ k t` for all `t ∈ [0, G.horizon]`. -/
theorem subFBODESolP_mem_simplex {K : ℕ} (G : MultiPopSIR K) (hG : IsShortTimeContraction G)
    (t₁ : Fin K → ℝ) (k : Fin K) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) G.horizon) :
    subFBODESolP G hG t₁ k t ∈ epidemicSimplex := by
  rw [subFBODESolP_def, Set.IccExtend_of_mem G.horizon_pos.le _ ht]
  exact (subFBODESolFlow G hG t₁).2 ⟨t, ht⟩ k

/-- Continuity of `subFBODESolU G hG t₁ k .S` on `[0, G.horizon]`. -/
theorem subFBODESolU_S_continuousOn {K : ℕ} (G : MultiPopSIR K) (hG : IsShortTimeContraction G)
    (t₁ : Fin K → ℝ) (k : Fin K) :
    ContinuousOn (subFBODESolU G hG t₁ k .S) (Set.Icc (0 : ℝ) G.horizon) :=
  subFBODEBackU_S_continuousOn G t₁ (subFBODESolFlow G hG t₁) k

/-- Absolute continuity of `subFBODESolU G hG t₁ k .S` on `[0, G.horizon]`. -/
theorem subFBODESolU_S_ac {K : ℕ} (G : MultiPopSIR K) (hG : IsShortTimeContraction G)
    (t₁ : Fin K → ℝ) (k : Fin K) :
    AbsolutelyContinuousOnInterval (subFBODESolU G hG t₁ k .S) 0 G.horizon :=
  subFBODEBackU_S_ac G t₁ (subFBODESolFlow G hG t₁) k

/-- Terminal value `subFBODESolU G hG t₁ k .S G.horizon = 0`. -/
theorem subFBODESolU_S_terminal {K : ℕ} (G : MultiPopSIR K) (hG : IsShortTimeContraction G)
    (t₁ : Fin K → ℝ) (k : Fin K) :
    subFBODESolU G hG t₁ k .S G.horizon = 0 :=
  subFBODEBackU_S_terminal G t₁ (subFBODESolFlow G hG t₁) k

/-- Value-function range `subFBODESolU G hG t₁ k .S t ∈ [0, subFBODEValueBound G]` on
`[0, G.horizon]`. -/
theorem subFBODESolU_S_mem_Icc {K : ℕ} (G : MultiPopSIR K) (hG : IsShortTimeContraction G)
    (t₁ : Fin K → ℝ) (k : Fin K) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) G.horizon) :
    subFBODESolU G hG t₁ k .S t ∈ Set.Icc (0 : ℝ) (subFBODEValueBound G) :=
  subFBODEBackU_S_mem_Icc G t₁ (subFBODESolFlow G hG t₁) k ht

private lemma subFBODESolP_eq_fwdP {K : ℕ} (G : MultiPopSIR K) (hG : IsShortTimeContraction G)
    (t₁ : Fin K → ℝ) (k : Fin K) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) G.horizon) :
    subFBODESolP G hG t₁ k t = subFBODEFwdP G t₁ (subFBODESolFlow G hG t₁) k t := by
  have hfix : subFBODEFixedPtMap G t₁ (subFBODESolFlow G hG t₁) = subFBODESolFlow G hG t₁ :=
    isFixedPt_subFBODESolFlow G hG t₁
  rw [subFBODESolP_def, Set.IccExtend_of_mem G.horizon_pos.le _ ht]
  exact (congrArg (fun p : SimplexFlowSpace G ↦ p.1 ⟨t, ht⟩ k) hfix.symm).trans
    (subFBODEFixedPtMap_apply G t₁ (subFBODESolFlow G hG t₁) ⟨t, ht⟩ k)

/-- The canonical pair `(subFBODESolU G hG t₁, subFBODESolP G hG t₁)` is a Carathéodory solution
of `IsSubFBODESolution G t₁`. -/
theorem isSubFBODESolution_subFBODESol {K : ℕ} (G : MultiPopSIR K) (hG : IsShortTimeContraction G)
    (t₁ : Fin K → ℝ) :
    IsSubFBODESolution G t₁ (subFBODESolU G hG t₁) (subFBODESolP G hG t₁) := by
  set pFix := subFBODESolFlow G hG t₁
  have hZ_eq : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      meanFieldAggregate G (fun l ↦ G.guideline l .I) (subFBODESolP G hG t₁) t k =
        aggOfFlow G pFix k t := fun k t _ ↦ by
    rw [aggOfFlow_apply]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hα_eq : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      clampedOptAlpha G k
          (fun k' s ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I)
            (subFBODESolP G hG t₁) s k')
          (subFBODESolU G hG t₁) t =
        subFBODEAlphaS G t₁ pFix k t := by
    intro k t ht
    rw [subFBODEAlphaS_apply, alphaOf_apply,
      clampU_eq_self G (subFBODEBackU_S_mem_Icc G t₁ pFix k ht)]
    change (Set.projIcc 0 1 zero_le_one (G.guideline k .S t + G.transmissionRate k *
      meanFieldAggregate G (fun l ↦ G.guideline l .I) (subFBODESolP G hG t₁) t k *
      (subFBODESolU G hG t₁ k .S t - subFBODESolU G hG t₁ k .I t) / (2 * G.socialCost k)) : ℝ) =
      clampUnit (G.guideline k .S t + G.transmissionRate k * aggOfFlow G pFix k t *
        (subFBODEBackU G t₁ pFix k .S t - subFBODEValI G k t) / (2 * G.socialCost k))
    rw [clampUnit_apply, hZ_eq k t ht, subFBODESolU_I]
    rfl
  have hz_m (k : Fin K) := aesm_aggOfFlow G pFix k
  have hz_mem (k : Fin K) := aggOfFlow_mem_Icc G pFix k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k e; cases e
    · exact subFBODESolU_S_ac G hG t₁ k
    · exact ac_subFBODEValI G k
    · exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  · intro k
    refine (Matrix.absolutelyContinuousOnInterval_markovFlow
      (isLocallyIntegrableGenerator_subFBODE G t₁ pFix k) (G.initDist k) G.horizon_pos.le).congr
      fun t ht ↦ ?_
    rw [Set.uIcc_of_le G.horizon_pos.le] at ht
    exact (subFBODESolP_eq_fwdP G hG t₁ k ht).symm
  · intro k e; cases e
    · exact subFBODESolU_S_terminal G hG t₁ k
    · exact subFBODEValI_terminal G k
    · rfl
  · intro k
    rw [subFBODESolP_eq_fwdP G hG t₁ k (Set.left_mem_Icc.mpr G.horizon_pos.le), subFBODEFwdP_apply]
    exact Matrix.markovFlow_zero _ _
  · intro k
    have hp_eq : Set.EqOn (subFBODESolP G hG t₁ k) (subFBODEFwdP G t₁ pFix k)
        (Set.Icc 0 G.horizon) := fun t ht ↦ subFBODESolP_eq_fwdP G hG t₁ k ht
    have hderiv_fwd := Matrix.ae_hasDerivAt_markovFlow
      (isLocallyIntegrableGenerator_subFBODE G t₁ pFix k) (G.initDist k) G.horizon_pos.le
    have hgen_ae := agentGenerator_ae_eq G k (hz_m k) (fun s hs ↦ (hz_mem k s hs).1)
      { social := fun _ ↦ subFBODEAlphaS G t₁ pFix k,
        social_measurable := fun _ ↦
          (continuousOn_subFBODEAlphaS G t₁ pFix k).aestronglyMeasurable measurableSet_Icc,
        social_mem_Icc := fun _ t _ ↦ subFBODEAlphaS_mem_Icc G t₁ pFix k t,
        vaccine := nuSub t₁ k,
        vaccine_measurable := (measurable_nuSub t₁ k).aestronglyMeasurable,
        vaccine_mem_Icc := fun t _ ↦ nuSub_mem_Icc t₁ k t }
    have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    have hneT : ∀ᵐ t : ℝ, t ≠ G.horizon := by simp [ae_iff, measure_singleton]
    filter_upwards [hderiv_fwd, hgen_ae, ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae hne0, ae_restrict_of_ae hneT] with t hdt hgt ht ht0 htT
    have hdt' : HasDerivAt (subFBODESolP G hG t₁ k)
        (subFBODEFwdField G k (aggOfFlow G pFix k) (subFBODEAlphaS G t₁ pFix k) (nuSub t₁ k) t
          (subFBODEFwdP G t₁ pFix k t)) t := by
      refine (hdt.congr_deriv ?_).congr_of_eventuallyEq ?_
      · ext i
        have hQ : repGenerator G k (aggOfFlow G pFix k) (subFBODEAlphaS G t₁ pFix k)
            (nuSub t₁ k) t =
            epidemicMatrix (G.transmissionRate k) (subFBODEAlphaS G t₁ pFix k t)
              (G.vaccineEfficacy k) (nuSub t₁ k t) (G.recoveryRate k) (aggOfFlow G pFix k t) := hgt
        have h1 := eq_sub_of_add_eq' (Finset.add_sum_erase Finset.univ (fun j : EpidemicState ↦
          subFBODEFwdP G t₁ pFix k t j *
            epidemicMatrix (G.transmissionRate k) (subFBODEAlphaS G t₁ pFix k t)
              (G.vaccineEfficacy k) (nuSub t₁ k t) (G.recoveryRate k)
              (aggOfFlow G pFix k t) j i) (Finset.mem_univ i))
        have h2 := eq_sub_of_add_eq' (Finset.add_sum_erase Finset.univ (fun j : EpidemicState ↦
          epidemicMatrix (G.transmissionRate k) (subFBODEAlphaS G t₁ pFix k t)
            (G.vaccineEfficacy k) (nuSub t₁ k t) (G.recoveryRate k)
            (aggOfFlow G pFix k t) i j) (Finset.mem_univ i))
        dsimp only
        rw [← subFBODEFwdP_apply, hQ, h1, h2]
        cases i <;> simp <;> ring
      · filter_upwards [Ioo_mem_nhds (ht.1.lt_of_ne' ht0) (ht.2.lt_of_ne htT)] with s hs
        exact hp_eq (Ioo_subset_Icc_self hs)
    have hp_t := subFBODESolP_eq_fwdP G hG t₁ k ht
    have hcoord (e : EpidemicState) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := EpidemicState) e).hasFDerivAt.comp_hasDerivAt t hdt'
    refine ⟨(hcoord .S).congr_deriv ?_, (hcoord .I).congr_deriv ?_, (hcoord .R).congr_deriv ?_⟩
    · change subFBODEFwdField G k (aggOfFlow G pFix k) (subFBODEAlphaS G t₁ pFix k)
          (nuSub t₁ k) t (subFBODEFwdP G t₁ pFix k t) .S = _
      rw [subFBODEFwdField_apply_S, hZ_eq k t ht, hα_eq k t ht, hp_t, nuSub_apply]; ring
    · change subFBODEFwdField G k (aggOfFlow G pFix k) (subFBODEAlphaS G t₁ pFix k)
          (nuSub t₁ k) t (subFBODEFwdP G t₁ pFix k t) .I = _
      rw [subFBODEFwdField_apply_I, hZ_eq k t ht, hα_eq k t ht, hp_t]
    · change subFBODEFwdField G k (aggOfFlow G pFix k) (subFBODEAlphaS G t₁ pFix k)
          (nuSub t₁ k) t (subFBODEFwdP G t₁ pFix k t) .R = _
      rw [subFBODEFwdField_apply_R, hp_t, nuSub_apply]
  · intro k
    filter_upwards [subFBODEBackU_S_ae_hasDerivAt G t₁ pFix k,
      ae_restrict_mem measurableSet_Icc] with t hdt ht
    refine ⟨hdt.congr_deriv ?_, hasDerivAt_subFBODEValI G k t, hasDerivAt_const t (0 : ℝ)⟩
    rw [backRHS_apply, clampU_eq_self G (subFBODEBackU_S_mem_Icc G t₁ pFix k ht),
      ← subFBODEAlphaS_apply G t₁ pFix k t, hZ_eq k t ht, hα_eq k t ht, nuSub_apply,
      subFBODESolU_I, subFBODESolU_R, subFBODESolU_def]
    change G.transmissionRate k * subFBODEAlphaS G t₁ pFix k t * aggOfFlow G pFix k t *
        (subFBODESolU G hG t₁ k .S t - subFBODEValI G k t) +
        G.vaccineEfficacy k * (if t < t₁ k then (1 : ℝ) else 0) * subFBODESolU G hG t₁ k .S t -
        G.socialCost k * (G.guideline k .S t - subFBODEAlphaS G t₁ pFix k t) ^ 2 -
        G.vaccineCost k * (if t < t₁ k then (1 : ℝ) else 0) =
      G.transmissionRate k * subFBODEAlphaS G t₁ pFix k t * aggOfFlow G pFix k t *
        (subFBODESolU G hG t₁ k .S t - subFBODEValI G k t) +
        G.vaccineEfficacy k * (if t < t₁ k then (1 : ℝ) else 0) *
          (subFBODESolU G hG t₁ k .S t - 0) -
        G.socialCost k * (G.guideline k .S t - subFBODEAlphaS G t₁ pFix k t) ^ 2 -
        G.vaccineCost k * (if t < t₁ k then (1 : ℝ) else 0)
    ring

end SubFBODESolution

/-! ### A Priori Bounds and Uniqueness for Arbitrary Sub-FBODE Solutions -/

section SubFBODEUniqueness

/-- Along any solution `(u, p)` of `IsSubFBODESolution G t₁`, the recovered value vanishes and the
infected value matches the closed form `subFBODEValI G k` on `[0, G.horizon]`. -/
theorem uIR_eq_of_isSubFBODESolution {K : ℕ} {G : MultiPopSIR K} {t₁ : Fin K → ℝ}
    {u : Fin K → EpidemicState → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsSubFBODESolution G t₁ u p) (k : Fin K) :
    (∀ t ∈ Set.Icc (0 : ℝ) G.horizon, u k .R t = 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) G.horizon, u k .I t = subFBODEValI G k t) := by
  obtain ⟨hu_ac, -, hu_T, -, -, hdu⟩ := hsol
  have hR_eq : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, u k .R t = 0 := by
    have hcarR : ODE.IsCaratheodoryLipschitzOn (fun _ _ : ℝ ↦ (0 : ℝ)) 0 G.horizon (fun _ ↦ 0) :=
      ⟨G.horizon_pos.le, integrableOn_const (hs := measure_Icc_lt_top.ne),
        Eventually.of_forall fun _ ↦ le_rfl, fun _ ↦ aestronglyMeasurable_const,
        integrableOn_zero, Eventually.of_forall fun _ _ _ ↦ by simp⟩
    have hback :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
        G.horizon_pos.le integrableOn_zero).mp ⟨hu_ac k .R, (hdu k).mono fun _ h ↦ h.2.2⟩
    intro t ht
    have h0 := hcarR.eqOn_backwardSol_of_eq_sub_intervalIntegral (p_b := 0)
      (by simpa only [Set.uIcc_of_le G.horizon_pos.le] using (hu_ac k .R).continuousOn)
      (fun r hr ↦ by rw [hu_T k .R] at hback; exact hback r hr) ht
    have hzero := hcarR.eqOn_backwardSol_of_eq_sub_intervalIntegral (p := fun _ ↦ 0) (p_b := 0)
      continuousOn_const (fun _ _ ↦ by simp) ht
    exact h0.trans hzero.symm
  have hI_eq : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, u k .I t = subFBODEValI G k t := by
    have hcarI : ODE.IsCaratheodoryLipschitzOn
        (fun _ (x : ℝ) ↦ G.recoveryRate k * x - G.infectionCost k) 0 G.horizon
        (fun _ ↦ G.recoveryRate k) :=
      ⟨G.horizon_pos.le, integrableOn_const (hs := measure_Icc_lt_top.ne),
        Eventually.of_forall fun _ ↦ (G.recoveryRate_pos k).le,
        fun _ ↦ aestronglyMeasurable_const, integrableOn_const (hs := measure_Icc_lt_top.ne),
        Eventually.of_forall fun _ x y ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs,
            show (G.recoveryRate k * x - G.infectionCost k) -
              (G.recoveryRate k * y - G.infectionCost k) = G.recoveryRate k * (x - y) by ring,
            abs_mul, abs_of_pos (G.recoveryRate_pos k)]⟩
    have hduI : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon),
        HasDerivAt (u k .I) (G.recoveryRate k * u k .I t - G.infectionCost k) t := by
      filter_upwards [(hdu k).mono fun _ h ↦ h.2.1,
        ae_restrict_mem measurableSet_Icc] with t hdt ht
      simpa only [hR_eq t ht, sub_zero] using hdt
    have huI_cont : ContinuousOn (u k .I) (Set.Icc 0 G.horizon) := by
      simpa only [Set.uIcc_of_le G.horizon_pos.le] using (hu_ac k .I).continuousOn
    have hback :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
        G.horizon_pos.le (hcarI.integrableOn_comp huI_cont)).mp ⟨hu_ac k .I, hduI⟩
    have heq1 := hcarI.eqOn_backwardSol_of_eq_sub_intervalIntegral (p_b := 0) huI_cont
      (fun r hr ↦ by rw [hu_T k .I] at hback; exact hback r hr)
    have hback2 :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
        G.horizon_pos.le (hcarI.integrableOn_comp (continuous_subFBODEValI G k).continuousOn)).mp
      ⟨ac_subFBODEValI G k, Eventually.of_forall fun t ↦ by
        simpa only [sub_zero] using hasDerivAt_subFBODEValI G k t⟩
    have heq2 := hcarI.eqOn_backwardSol_of_eq_sub_intervalIntegral (p_b := 0)
      (continuous_subFBODEValI G k).continuousOn
      (fun r hr ↦ by rw [subFBODEValI_terminal G k] at hback2; exact hback2 r hr)
    intro t ht; exact (heq1 ht).trans (heq2 ht).symm
  exact ⟨hR_eq, hI_eq⟩

/-- A priori simplex invariance: along any solution `(u, p)` of `IsSubFBODESolution G t₁`, the
state distribution `p k t` remains in `epidemicSimplex` for all `k` and `t ∈ [0, G.horizon]`. -/
theorem simplex_of_isSubFBODESolution {K : ℕ} {G : MultiPopSIR K} {t₁ : Fin K → ℝ}
    {u : Fin K → EpidemicState → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsSubFBODESolution G t₁ u p) :
    ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, p k t ∈ epidemicSimplex := by
  obtain ⟨hu_ac, hp_ac, -, hp_0, hdp, -⟩ := hsol
  let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
  let αS : Fin K → ℝ → ℝ := fun k t ↦ clampedOptAlpha G k Z u t
  let ν : Fin K → ℝ → ℝ := fun k t ↦ if t < t₁ k then 1 else 0
  have hp_cont (k : Fin K) : ContinuousOn (p k) (Set.Icc 0 G.horizon) := by
    simpa only [Set.uIcc_of_le G.horizon_pos.le] using (hp_ac k).continuousOn
  have hZ_cont (k : Fin K) : ContinuousOn (Z k) (Set.Icc 0 G.horizon) := by
    change ContinuousOn (fun t ↦ ∑ l : Fin K, G.connectivity k l * G.guideline l .I t *
        p l t .I * G.groupMass l) (Set.Icc 0 G.horizon)
    refine continuousOn_finsetSum _ fun l _ ↦ ?_
    have hpI : ContinuousOn (fun t ↦ p l t .I) (Set.Icc 0 G.horizon) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := EpidemicState) .I).continuous.comp_continuousOn
        (hp_cont l)
    exact ((continuousOn_const.mul (G.guideline_continuousOn l .I)).mul hpI).mul continuousOn_const
  have hα_cont (k : Fin K) : ContinuousOn (αS k) (Set.Icc 0 G.horizon) := by
    refine lipschitzWith_one_clampUnit.continuous.comp_continuousOn ?_
    have huS : ContinuousOn (u k .S) (Set.Icc 0 G.horizon) := by
      simpa only [Set.uIcc_of_le G.horizon_pos.le] using (hu_ac k .S).continuousOn
    have huI : ContinuousOn (u k .I) (Set.Icc 0 G.horizon) := by
      simpa only [Set.uIcc_of_le G.horizon_pos.le] using (hu_ac k .I).continuousOn
    exact (G.guideline_continuousOn k .S).add
      (((continuousOn_const.mul (hZ_cont k)).mul (huS.sub huI)).div_const (2 * G.socialCost k))
  have hS_nn : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ p k t .S := by
    intro k t ht
    let r : ℝ → ℝ := fun s ↦ G.transmissionRate k * αS k s * Z k s + G.vaccineEfficacy k * ν k s
    have hν_int : IntegrableOn (fun s ↦ G.vaccineEfficacy k * ν k s) (Set.Icc 0 G.horizon) :=
      (integrableOn_const (C := G.maxVaccineEfficacy) (hs := measure_Icc_lt_top.ne)).mono'
        ((measurable_nuSub t₁ k).aestronglyMeasurable.const_mul (G.vaccineEfficacy k))
        (Eventually.of_forall fun s ↦ by
          have := nuSub_mem_Icc t₁ k s
          change ‖G.vaccineEfficacy k * nuSub t₁ k s‖ ≤ G.maxVaccineEfficacy
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (G.vaccineEfficacy_pos k), abs_of_nonneg this.1]
          exact (mul_le_of_le_one_right (G.vaccineEfficacy_pos k).le this.2).trans
            (G.vaccineEfficacy_le_max k))
    have hr_int : IntegrableOn r (Set.Icc 0 G.horizon) :=
      (((continuousOn_const.mul (hα_cont k)).mul (hZ_cont k)).integrableOn_Icc).add hν_int
    have hr_i : IntervalIntegrable r volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hr_int.mono_set (Set.Icc_subset_Icc_right ht.2))
    have hpS_ac : AbsolutelyContinuousOnInterval (fun s ↦ p k s .S) 0 G.horizon :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := EpidemicState)
        .S).lipschitzWith.comp_absolutelyContinuousOnInterval (hp_ac k)
    let ψ : ℝ → ℝ := fun s ↦ p k s .S * Real.exp (∫ τ in (0 : ℝ)..s, r τ)
    have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 t :=
      (hpS_ac.mono (by rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le G.horizon_pos.le]
                       exact Set.Icc_subset_Icc_right ht.2)).mul
        ((hr_i.absolutelyContinuousOnInterval_intervalIntegral'
          left_mem_uIcc).comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt)
    have hψ_deriv : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t), HasDerivAt ψ 0 s := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hdp k),
        hr_i.ae_hasDerivAt_integral] with s hsP hsr hst
      have hsb : s ∈ Set.Icc 0 G.horizon := ⟨hst.1, hst.2.trans ht.2⟩
      refine ((hsP hsb).1.mul
        (((hsr (Set.uIcc_of_le ht.1 ▸ hst) 0 left_mem_uIcc).exp).congr_deriv
          (mul_comm _ _))).congr_deriv ?_
      dsimp only [r]; ring
    have hconst := hψ_ac.integral_deriv_eq_sub
    have h0 : ∫ s in (0 : ℝ)..t, deriv ψ s = 0 := by
      trans (∫ _ in (0 : ℝ)..t, (0 : ℝ))
      · refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hψ_deriv] with s hs hmem
        rw [Set.uIoc_of_le ht.1] at hmem
        exact (hs (Set.Ioc_subset_Icc_self hmem)).deriv
      · exact intervalIntegral.integral_zero
    have hψ0 : 0 ≤ ψ 0 := by
      simp only [ψ, intervalIntegral.integral_same, Real.exp_zero, mul_one, hp_0 k]
      exact (G.initDist_mem_simplex k).1 .S
    have hψt : 0 ≤ ψ t := by rw [h0] at hconst; linarith
    exact nonneg_of_mul_nonneg_left hψt (Real.exp_pos _)
  have hI_nn : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ p k t .I := by
    have hS_bdd : ∃ MS, 0 ≤ MS ∧ ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, p k t .S ≤ MS := by
      have hp1 (k : Fin K) : ∃ M, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, p k t .S ≤ M := by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := EpidemicState) .S).continuous.comp_continuousOn
            (hp_cont k))
        exact ⟨M, fun t ht ↦ (le_abs_self _).trans <| by
          have h1 := hM t ht; rw [Real.norm_eq_abs] at h1; exact h1⟩
      choose Mk hMk using hp1
      let _ : Nonempty (Fin K) := G.nonempty_groups
      exact ⟨max (Finset.univ.sup' Finset.univ_nonempty Mk) 0, le_max_right _ _, fun k t ht ↦
        (hMk k t ht).trans ((Finset.le_sup' Mk (Finset.mem_univ k)).trans (le_max_left _ _))⟩
    obtain ⟨MS, hMS_nn, hMS⟩ := hS_bdd
    let C : ℝ := Real.exp (G.maxRecoveryRate * G.horizon) *
      G.maxTransmissionRate * MS * G.maxAggregateBound * (K : ℝ)
    let q : Fin K → ℝ → ℝ := fun k s ↦ Real.exp (G.recoveryRate k * s) * p k s .I
    let neg : Fin K → ℝ → ℝ := fun k s ↦ max 0 (-q k s)
    let E : ℝ → ℝ := fun s ↦ ∑ k, neg k s
    have hneg_cont (k : Fin K) : ContinuousOn (neg k) (Set.Icc 0 G.horizon) :=
      ContinuousOn.sup continuousOn_const
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := EpidemicState) .I).continuous.comp_continuousOn
            (hp_cont k)))).neg
    have hE_cont : ContinuousOn E (Set.Icc 0 G.horizon) :=
      continuousOn_finsetSum _ fun k _ ↦ hneg_cont k
    have hE_le : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, E t ≤ 0 + ∫ s in (0 : ℝ)..t, C * E s := by
      intro t ht
      have hrhs_cont (k : Fin K) : ContinuousOn (fun s ↦ Real.exp (G.recoveryRate k * s) *
          (G.transmissionRate k * αS k s * p k s .S *
            ∑ l, G.connectivity k l * G.guideline l .I s * neg l s * G.groupMass l))
          (Set.Icc 0 t) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (((continuousOn_const.mul (hα_cont k)).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) (ι := EpidemicState) .S).continuous.comp_continuousOn
              (hp_cont k))).mul (continuousOn_finsetSum _ fun l _ ↦
            ((continuousOn_const.mul (G.guideline_continuousOn l .I)).mul
              (hneg_cont l)).mul continuousOn_const))).mono (Set.Icc_subset_Icc_right ht.2)
      have hcoord (k : Fin K) : neg k t ≤
          ∫ s in (0 : ℝ)..t, Real.exp (G.recoveryRate k * s) *
            (G.transmissionRate k * αS k s * p k s .S *
              ∑ l, G.connectivity k l * G.guideline l .I s * neg l s * G.groupMass l) := by
        have hq0 : 0 ≤ q k 0 := by
          simp only [q, mul_zero, Real.exp_zero, one_mul, hp_0 k]
          exact (G.initDist_mem_simplex k).1 .I
        have hq_ac : AbsolutelyContinuousOnInterval (q k) 0 t := by
          have hcd : ContDiff ℝ 1 (fun s : ℝ ↦ Real.exp (G.recoveryRate k * s)) :=
            ContDiff.exp (ContDiff.mul contDiff_const contDiff_id)
          have hpI_ac := (EuclideanSpace.proj (𝕜 := ℝ) (ι := EpidemicState)
            .I).lipschitzWith.comp_absolutelyContinuousOnInterval (hp_ac k)
          exact ((hcd.contDiffOn.absolutelyContinuousOnInterval).mul hpI_ac).mono
            (by rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le G.horizon_pos.le]
                exact Set.Icc_subset_Icc_right ht.2)
        have hneg_le : -q k t ≤ ∫ s in (0 : ℝ)..t, (-deriv (q k) s) := by
          rw [intervalIntegral.integral_neg, hq_ac.integral_deriv_eq_sub]; linarith
        have h1 : -q k t ≤ ∫ s in (0 : ℝ)..t, Real.exp (G.recoveryRate k * s) *
            (G.transmissionRate k * αS k s * p k s .S *
              ∑ l, G.connectivity k l * G.guideline l .I s * neg l s * G.groupMass l) := by
          refine hneg_le.trans (intervalIntegral.integral_mono_ae_restrict ht.1
            hq_ac.intervalIntegrable_deriv.neg ((hrhs_cont k).intervalIntegrable_of_Icc ht.1) ?_)
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right ht.2)
            (hdp k), ae_restrict_mem measurableSet_Icc] with s hds hs
          have hs_Icc : s ∈ Set.Icc 0 G.horizon := ⟨hs.1, hs.2.trans ht.2⟩
          have hdq : HasDerivAt (q k)
              (Real.exp (G.recoveryRate k * s) *
                (G.transmissionRate k * αS k s * Z k s * p k s .S)) s := by
            have hexp : HasDerivAt (fun r ↦ Real.exp (G.recoveryRate k * r))
                (G.recoveryRate k * Real.exp (G.recoveryRate k * s)) s := by
              have h1 := ((hasDerivAt_id' s).const_mul (G.recoveryRate k)).exp
              exact h1.congr_deriv (by simp; ring)
            refine (hexp.mul hds.2.1).congr_deriv ?_; ring
          rw [hdq.deriv]
          have hZ_neg : -(Z k s) ≤ ∑ l, G.connectivity k l * G.guideline l .I s *
              (Real.exp (-G.recoveryRate l * s) * neg l s) * G.groupMass l := by
            change -(∑ l, G.connectivity k l * G.guideline l .I s * p l s .I * G.groupMass l) ≤ _
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_le_sum fun l _ ↦ ?_
            have hcoef_nn : 0 ≤ G.connectivity k l * G.guideline l .I s * G.groupMass l :=
              mul_nonneg (mul_nonneg (G.connectivity_mem_Icc k l).1
                (G.guideline_mem_Ioc l .I s hs_Icc).1.le) (G.groupMass_pos l).le
            have hle_p : -p l s .I ≤ Real.exp (-G.recoveryRate l * s) * neg l s := by
              have hq_eq : -p l s .I = Real.exp (-G.recoveryRate l * s) * (-q l s) := by
                dsimp only [q]
                have hexp0 :
                    Real.exp (-G.recoveryRate l * s) * Real.exp (G.recoveryRate l * s) = 1 := by
                  rw [← Real.exp_add, show -G.recoveryRate l * s + G.recoveryRate l * s = 0 by ring,
                    Real.exp_zero]
                calc -p l s .I = -(1 * p l s .I) := by ring
                  _ = -(Real.exp (-G.recoveryRate l * s) * Real.exp (G.recoveryRate l * s) *
                        p l s .I) := by rw [hexp0]
                  _ = Real.exp (-G.recoveryRate l * s) *
                        -(Real.exp (G.recoveryRate l * s) * p l s .I) := by ring
              rw [hq_eq]
              exact mul_le_mul_of_nonneg_left (le_max_right 0 (-q l s)) (Real.exp_nonneg _)
            have := mul_le_mul_of_nonneg_left hle_p hcoef_nn
            linarith
          have hZ_neg2 : ∑ l, G.connectivity k l * G.guideline l .I s *
              (Real.exp (-G.recoveryRate l * s) * neg l s) * G.groupMass l ≤
              ∑ l, G.connectivity k l * G.guideline l .I s * neg l s * G.groupMass l := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            have hexp_le : Real.exp (-G.recoveryRate l * s) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
                (neg_nonpos.mpr (G.recoveryRate_pos l).le) hs.1)
            have hcoef_nn : 0 ≤ G.connectivity k l * G.guideline l .I s * G.groupMass l :=
              mul_nonneg (mul_nonneg (G.connectivity_mem_Icc k l).1
                (G.guideline_mem_Ioc l .I s hs_Icc).1.le) (G.groupMass_pos l).le
            have hmul := mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_left (le_max_left 0 (-q l s)) hexp_le) hcoef_nn
            linarith
          have hpre_nn : 0 ≤ Real.exp (G.recoveryRate k * s) *
              (G.transmissionRate k * αS k s * p k s .S) :=
            mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg (G.transmissionRate_pos k).le
              (clampedOptAlpha_mem_Icc G k Z u s).1) (hS_nn k s hs_Icc))
          have hmain := mul_le_mul_of_nonneg_left (hZ_neg.trans hZ_neg2) hpre_nn
          linarith [show -(Real.exp (G.recoveryRate k * s) *
              (G.transmissionRate k * αS k s * Z k s * p k s .S)) =
              (Real.exp (G.recoveryRate k * s) * (G.transmissionRate k * αS k s * p k s .S)) *
                (-(Z k s)) by ring,
            show Real.exp (G.recoveryRate k * s) * (G.transmissionRate k * αS k s * p k s .S) *
              (∑ l, G.connectivity k l * G.guideline l .I s * neg l s * G.groupMass l) =
              Real.exp (G.recoveryRate k * s) * (G.transmissionRate k * αS k s * p k s .S *
              (∑ l, G.connectivity k l * G.guideline l .I s * neg l s * G.groupMass l)) by ring]
        refine max_le (intervalIntegral.integral_nonneg ht.1 fun s hs ↦ ?_) h1
        have hs_Icc : s ∈ Set.Icc 0 G.horizon := ⟨hs.1, hs.2.trans ht.2⟩
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg (mul_nonneg
          (G.transmissionRate_pos k).le (clampedOptAlpha_mem_Icc G k Z u s).1)
          (hS_nn k s hs_Icc)) (Finset.sum_nonneg fun l _ ↦ mul_nonneg (mul_nonneg
            (mul_nonneg (G.connectivity_mem_Icc k l).1
              (G.guideline_mem_Ioc l .I s hs_Icc).1.le) (le_max_left _ _))
            (G.groupMass_pos l).le))
      have hint_sum := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hcoord k
      rw [← intervalIntegral.integral_finsetSum fun k _ ↦
          (hrhs_cont k).intervalIntegrable_of_Icc ht.1] at hint_sum
      refine hint_sum.trans ?_
      rw [zero_add]
      refine intervalIntegral.integral_mono_on ht.1
        ((continuousOn_finsetSum Finset.univ fun k _ ↦ hrhs_cont k).intervalIntegrable_of_Icc ht.1)
        ((continuousOn_const.mul (hE_cont.mono (Set.Icc_subset_Icc_right ht.2)))
          |>.intervalIntegrable_of_Icc ht.1)
        fun s hs ↦ ?_
      have hs_Icc : s ∈ Set.Icc 0 G.horizon := ⟨hs.1, hs.2.trans ht.2⟩
      have hterm_le (k : Fin K) : Real.exp (G.recoveryRate k * s) *
          (G.transmissionRate k * αS k s * p k s .S *
            ∑ l, G.connectivity k l * G.guideline l .I s * neg l s * G.groupMass l) ≤
          Real.exp (G.maxRecoveryRate * G.horizon) * G.maxTransmissionRate * MS *
            G.maxAggregateBound * E s := by
        have hexp : Real.exp (G.recoveryRate k * s) ≤ Real.exp (G.maxRecoveryRate * G.horizon) :=
          Real.exp_le_exp.mpr (mul_le_mul (G.recoveryRate_le_max k) hs_Icc.2 hs.1
            G.maxRecoveryRate_pos.le)
        have hβ : G.transmissionRate k * αS k s ≤ G.maxTransmissionRate :=
          (mul_le_of_le_one_right (G.transmissionRate_pos k).le
            (clampedOptAlpha_mem_Icc G k Z u s).2).trans (G.transmissionRate_le_max k)
        have hβ_nn : 0 ≤ G.transmissionRate k * αS k s :=
          mul_nonneg (G.transmissionRate_pos k).le (clampedOptAlpha_mem_Icc G k Z u s).1
        have hsum_neg : ∑ l, G.connectivity k l * G.guideline l .I s * neg l s * G.groupMass l ≤
            G.maxAggregateBound * E s := by
          calc ∑ l, G.connectivity k l * G.guideline l .I s * neg l s * G.groupMass l
            _ ≤ ∑ l, (G.connectivity k l * G.groupMass l) * E s := by
                refine Finset.sum_le_sum fun l _ ↦ ?_
                have hneg_le : neg l s ≤ E s :=
                  Finset.single_le_sum (fun j _ ↦ le_max_left 0 (-q j s)) (Finset.mem_univ l)
                have h1 : G.connectivity k l * G.guideline l .I s ≤ G.connectivity k l :=
                  mul_le_of_le_one_right (G.connectivity_mem_Icc k l).1
                    (G.guideline_mem_Ioc l .I s hs_Icc).2
                have h2 := mul_le_mul h1 hneg_le (le_max_left _ _) (G.connectivity_mem_Icc k l).1
                have := mul_le_mul_of_nonneg_right h2 (G.groupMass_pos l).le
                linarith
            _ = (∑ l, G.connectivity k l * G.groupMass l) * E s := by rw [Finset.sum_mul]
            _ ≤ G.maxAggregateBound * E s :=
                mul_le_mul_of_nonneg_right (G.sum_connectivity_mul_le_maxAggregateBound k)
                  (Finset.sum_nonneg fun j _ ↦ le_max_left _ _)
        have hpre1 : Real.exp (G.recoveryRate k * s) * (G.transmissionRate k * αS k s * p k s .S) ≤
            Real.exp (G.maxRecoveryRate * G.horizon) * (G.maxTransmissionRate * MS) :=
          mul_le_mul hexp (mul_le_mul hβ (hMS k s hs_Icc) (hS_nn k s hs_Icc)
            G.maxTransmissionRate_pos.le) (mul_nonneg hβ_nn (hS_nn k s hs_Icc))
            (Real.exp_pos _).le
        have hprod := mul_le_mul hpre1 hsum_neg
          (Finset.sum_nonneg fun l _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
            (G.connectivity_mem_Icc k l).1 (G.guideline_mem_Ioc l .I s hs_Icc).1.le)
            (le_max_left _ _)) (G.groupMass_pos l).le)
          (mul_nonneg (Real.exp_pos _).le (mul_nonneg G.maxTransmissionRate_pos.le hMS_nn))
        linarith
      calc (∑ k : Fin K, Real.exp (G.recoveryRate k * s) *
              (G.transmissionRate k * αS k s * p k s .S *
                ∑ l, G.connectivity k l * G.guideline l .I s * neg l s * G.groupMass l))
        _ ≤ ∑ _k : Fin K, (Real.exp (G.maxRecoveryRate * G.horizon) *
              G.maxTransmissionRate * MS * G.maxAggregateBound * E s) :=
            Finset.sum_le_sum fun k _ ↦ hterm_le k
        _ = C * E s := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp only [C]; ring
    have hC_nn : 0 ≤ C := by
      have := Real.exp_pos (G.maxRecoveryRate * G.horizon)
      have := G.maxTransmissionRate_pos.le; have := G.maxAggregateBound_nonneg
      dsimp only [C]; positivity
    have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hE_cont
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ hC_nn) hE_le
    intro k t ht
    have hEt0 : E t ≤ 0 := by simpa only [zero_mul] using hgr t ht
    have hnegt0 : neg k t ≤ 0 :=
      (Finset.single_le_sum (fun j _ ↦ le_max_left 0 (-q j t)) (Finset.mem_univ k)).trans hEt0
    exact nonneg_of_mul_nonneg_right (neg_nonpos.mp ((le_max_right 0 (-q k t)).trans hnegt0))
      (Real.exp_pos _)
  have hp_coord_ac (k : Fin K) (e : EpidemicState) :=
    (EuclideanSpace.proj (𝕜 := ℝ) e).lipschitzWith.comp_absolutelyContinuousOnInterval (hp_ac k)
  have hR_nn : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ p k t .R := fun k t ht ↦ by
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 G.horizon :=
      Set.uIcc_subset_uIcc left_mem_uIcc (Set.uIcc_of_le G.horizon_pos.le ▸ ht)
    have hsub_ioc : Set.uIoc 0 t ⊆ Set.uIoc 0 G.horizon := by
      rw [Set.uIoc_of_le ht.1, Set.uIoc_of_le G.horizon_pos.le]
      exact Set.Ioc_subset_Ioc_right ht.2
    have hftc := ((hp_coord_ac k .R).mono hsub).integral_eq_sub_of_ae_hasDerivAt (by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hdp k)] with s hs hmem
      have hm := hsub_ioc hmem; rw [Set.uIoc_of_le G.horizon_pos.le] at hm
      exact (hs (Set.Ioc_subset_Icc_self hm)).2.2)
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t,
        (G.recoveryRate k * p k s .I + G.vaccineEfficacy k * ν k s * p k s .S) :=
      intervalIntegral.integral_nonneg ht.1 fun s hs ↦
        have hs_T : s ∈ Set.Icc (0 : ℝ) G.horizon := ⟨hs.1, hs.2.trans ht.2⟩
        add_nonneg (mul_nonneg (G.recoveryRate_pos k).le (hI_nn k s hs_T))
          (mul_nonneg (mul_nonneg (G.vaccineEfficacy_pos k).le (nuSub_mem_Icc t₁ k s).1)
            (hS_nn k s hs_T))
    change ∫ s in (0 : ℝ)..t, _ = p k t .R - p k 0 .R at hftc
    linarith [show 0 ≤ p k 0 .R from hp_0 k ▸ (G.initDist_mem_simplex k).1 .R]
  have hsum_one : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, ∑ e : EpidemicState, p k t e = 1 := by
    intro k
    let S_fun : ℝ → ℝ := fun t ↦ ∑ e : EpidemicState, p k t e
    have hS_ac : AbsolutelyContinuousOnInterval S_fun 0 G.horizon :=
      (((hp_coord_ac k .S).add (hp_coord_ac k .I)).add (hp_coord_ac k .R)).congr fun t _ ↦ by
        simp only [S_fun, sum_epidemicState]; rfl
    obtain ⟨C, hC⟩ := hS_ac.const_of_ae_hasDerivAt_zero (by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hdp k)] with t hdt ht
      have ht' := hdt (Set.uIcc_of_le G.horizon_pos.le ▸ ht)
      exact ((ht'.1.add ht'.2.1).add ht'.2.2).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp only [S_fun, sum_epidemicState]; rfl)
        |>.congr_deriv (by ring))
    intro t ht
    have h0 : S_fun 0 = 1 := by
      dsimp only [S_fun]; rw [hp_0 k]; exact (G.initDist_mem_simplex k).2
    exact (hC t (Set.uIcc_of_le G.horizon_pos.le ▸ ht)).trans
      ((hC 0 left_mem_uIcc).symm.trans h0)
  exact fun k t ht ↦
    ⟨fun e ↦ by cases e <;> [exact hS_nn k t ht; exact hI_nn k t ht; exact hR_nn k t ht],
      hsum_one k t ht⟩

/-- A priori susceptible value-function bounds: along any solution `(u, p)` of
`IsSubFBODESolution G t₁`, `u k .S t ∈ [0, subFBODEValueBound G]` for all `k` and
`t ∈ [0, G.horizon]`. -/
theorem uS_mem_Icc_of_isSubFBODESolution {K : ℕ} {G : MultiPopSIR K} {t₁ : Fin K → ℝ}
    {u : Fin K → EpidemicState → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsSubFBODESolution G t₁ u p) :
    ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, u k .S t ∈ Set.Icc (0 : ℝ) (subFBODEValueBound G) := by
  have hp_simp := simplex_of_isSubFBODESolution hsol
  have hu_IR := uIR_eq_of_isSubFBODESolution hsol
  obtain ⟨hu_ac, hp_ac, hu_T, -, -, hdu⟩ := hsol
  let Z : Fin K → ℝ → ℝ := fun l t ↦ meanFieldAggregate G (fun j ↦ G.guideline j .I) p t l
  have hp_cont (l : Fin K) : ContinuousOn (p l) (Set.Icc 0 G.horizon) := by
    simpa only [Set.uIcc_of_le G.horizon_pos.le] using (hp_ac l).continuousOn
  have hZ_cont (k : Fin K) : ContinuousOn (Z k) (Set.Icc 0 G.horizon) := by
    change ContinuousOn (fun t ↦ ∑ l : Fin K, G.connectivity k l * G.guideline l .I t *
        p l t .I * G.groupMass l) (Set.Icc 0 G.horizon)
    refine continuousOn_finsetSum _ fun l _ ↦ ?_
    have hpI := (EuclideanSpace.proj (𝕜 := ℝ) (ι := EpidemicState)
      .I).continuous.comp_continuousOn (hp_cont l)
    exact ((continuousOn_const.mul (G.guideline_continuousOn l .I)).mul hpI).mul continuousOn_const
  have hZ_mem (k : Fin K) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) G.horizon) :
      Z k s ∈ Set.Icc (0 : ℝ) G.maxAggregateBound :=
    ⟨meanFieldAggregate_nonneg G (fun l ↦ (G.guideline_mem_Ioc l .I s hs).1.le)
        (fun l ↦ (hp_simp l s hs).1 .I) k,
      meanFieldAggregate_le_maxAggregateBound G
        (fun l ↦ ⟨(G.guideline_mem_Ioc l .I s hs).1.le, (G.guideline_mem_Ioc l .I s hs).2⟩)
        (fun l ↦ ⟨(hp_simp l s hs).1 .I, ODE.coord_le_of_mem_massSimplex (hp_simp l s hs) .I⟩) k⟩
  intro k
  have huS_cont : ContinuousOn (u k .S) (Set.Icc 0 G.horizon) := by
    simpa only [Set.uIcc_of_le G.horizon_pos.le] using (hu_ac k .S).continuousOn
  have huI_cont : ContinuousOn (u k .I) (Set.Icc 0 G.horizon) := by
    simpa only [Set.uIcc_of_le G.horizon_pos.le] using (hu_ac k .I).continuousOn
  have huR_cont : ContinuousOn (u k .R) (Set.Icc 0 G.horizon) := by
    simpa only [Set.uIcc_of_le G.horizon_pos.le] using (hu_ac k .R).continuousOn
  let rhs : ℝ → ℝ := fun s ↦
    G.transmissionRate k * clampedOptAlpha G k Z u s * Z k s * (u k .S s - u k .I s) +
      G.vaccineEfficacy k * nuSub t₁ k s * (u k .S s - u k .R s) -
      G.socialCost k * (G.guideline k .S s - clampedOptAlpha G k Z u s) ^ 2 -
      G.vaccineCost k * nuSub t₁ k s
  have hα_cont : ContinuousOn (fun s ↦ clampedOptAlpha G k Z u s) (Set.Icc 0 G.horizon) :=
    lipschitzWith_one_clampUnit.continuous.comp_continuousOn <|
      (G.guideline_continuousOn k .S).add <|
        ((continuousOn_const.mul (hZ_cont k)).mul (huS_cont.sub huI_cont)).div_const _
  have hrhs_int : IntegrableOn rhs (Set.Icc 0 G.horizon) := by
    have h1 : IntegrableOn (fun s ↦ G.transmissionRate k * clampedOptAlpha G k Z u s * Z k s *
        (u k .S s - u k .I s)) (Set.Icc 0 G.horizon) volume :=
      (((continuousOn_const.mul hα_cont).mul (hZ_cont k)).mul
        (huS_cont.sub huI_cont)).integrableOn_Icc
    have hν_int : IntegrableOn (nuSub t₁ k) (Set.Icc 0 G.horizon) :=
      (integrableOn_const (C := 1) (hs := measure_Icc_lt_top.ne)).mono'
        (measurable_nuSub t₁ k).aestronglyMeasurable (Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (nuSub_mem_Icc t₁ k s).1]
          exact (nuSub_mem_Icc t₁ k s).2)
    have h2 : IntegrableOn (fun s ↦ G.vaccineEfficacy k * nuSub t₁ k s * (u k .S s - u k .R s))
        (Set.Icc 0 G.horizon) := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (huS_cont.sub huR_cont)
      refine (integrableOn_const (C := G.vaccineEfficacy k * max M 0)
        (hs := measure_Icc_lt_top.ne)).mono'
        (((measurable_nuSub t₁ k).aestronglyMeasurable.const_mul _).mul
          ((huS_cont.sub huR_cont).aestronglyMeasurable measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (G.vaccineEfficacy_pos k),
        abs_of_nonneg (nuSub_mem_Icc t₁ k s).1]
      exact mul_le_mul (mul_le_of_le_one_right (G.vaccineEfficacy_pos k).le
          (nuSub_mem_Icc t₁ k s).2)
        ((show |u k .S s - u k .R s| ≤ M by
            have h1 := hM s hs; rw [Real.norm_eq_abs] at h1; exact h1).trans (le_max_left M 0))
        (abs_nonneg _) (G.vaccineEfficacy_pos k).le
    have h3 : IntegrableOn (fun s ↦
        G.socialCost k * (G.guideline k .S s - clampedOptAlpha G k Z u s) ^ 2)
        (Set.Icc 0 G.horizon) volume :=
      (continuousOn_const.mul (((G.guideline_continuousOn k .S).sub hα_cont).pow 2))
        |>.integrableOn_Icc
    exact ((h1.add h2).sub h3).sub (hν_int.const_mul (G.vaccineCost k))
  have hback : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, u k .S t = 0 - ∫ s in t..G.horizon, rhs s := by
    have h0 :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
        G.horizon_pos.le hrhs_int).mp ⟨hu_ac k .S, (hdu k).mono fun _ h ↦ h.1⟩
    intro t ht; rw [hu_T k .S] at h0; exact h0 t ht
  have h_nn : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ u k .S t := by
    intro t ht; by_contra hlt; push Not at hlt
    let S₀ : Set ℝ := Set.Icc t G.horizon ∩ u k .S ⁻¹' {0}
    have hS₀_closed : IsClosed S₀ :=
      (huS_cont.mono (Set.Icc_subset_Icc_left ht.1)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton
    have hS₀_bdd : BddBelow S₀ := ⟨t, fun _ hs ↦ hs.1.1⟩
    set τ : ℝ := sInf S₀
    have hτ_mem : τ ∈ S₀ := hS₀_closed.csInf_mem ⟨G.horizon, ⟨ht.2, le_rfl⟩, hu_T k .S⟩ hS₀_bdd
    have htτ : t ≤ τ := hτ_mem.1.1; have hτT : τ ≤ G.horizon := hτ_mem.1.2
    have hneg : ∀ s ∈ Set.Ico t τ, u k .S s < 0 := fun s hs ↦ by_contra fun hge ↦ by
      obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc hs.1
        (huS_cont.mono (Set.Icc_subset_Icc ht.1 (hs.2.le.trans hτT))) ⟨hlt.le, not_lt.mp hge⟩
      have := csInf_le hS₀_bdd ⟨⟨hr_mem.1, hr_mem.2.trans (hs.2.le.trans hτT)⟩, hr0⟩
      linarith [hr_mem.2, hs.2]
    have h_ii : IntervalIntegrable rhs volume t τ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le htτ).mpr
        (hrhs_int.mono_set (Set.Icc_subset_Icc ht.1 hτT))
    have hdiff_eq : u k .S τ - u k .S t = ∫ s in t..τ, rhs s := by
      have h1 := hback t ht; have h2 := hback τ ⟨ht.1.trans htτ, hτT⟩
      have hsp := intervalIntegral.integral_add_adjacent_intervals h_ii
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hτT).mpr
          (hrhs_int.mono_set (Set.Icc_subset_Icc (ht.1.trans htτ) le_rfl)))
      linarith
    have hint_nonpos : ∫ s in t..τ, rhs s ≤ 0 := by
      rw [← intervalIntegral.integral_zero (a := t) (b := τ)]
      refine intervalIntegral.integral_mono_ae_restrict htτ h_ii intervalIntegrable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hu_le : u k .S s ≤ 0 :=
        (lt_or_eq_of_le hs.2).elim (fun h ↦ (hneg s ⟨hs.1, h⟩).le) (fun h ↦ h ▸ hτ_mem.2.le)
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) G.horizon := ⟨ht.1.trans hs.1, hs.2.trans hτT⟩
      have h1 := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (G.transmissionRate_pos k).le
          (clampedOptAlpha_mem_Icc G k Z u s).1) (hZ_mem k s hs_Icc).1)
        (show u k .S s - u k .I s ≤ 0 by
          rw [(hu_IR k).2 s hs_Icc]; linarith [subFBODEValI_nonneg G k hs_Icc.2])
      have h2 := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (G.vaccineEfficacy_pos k).le (nuSub_mem_Icc t₁ k s).1)
        (show u k .S s - u k .R s ≤ 0 by rw [(hu_IR k).1 s hs_Icc, sub_zero]; exact hu_le)
      have h3 : 0 ≤ G.socialCost k * (G.guideline k .S s - clampedOptAlpha G k Z u s) ^ 2 :=
        mul_nonneg (G.socialCost_pos k).le (sq_nonneg _)
      have h4 : 0 ≤ G.vaccineCost k * nuSub t₁ k s :=
        mul_nonneg (G.vaccineCost_pos k).le (nuSub_mem_Icc t₁ k s).1
      dsimp only [rhs]; linarith
    have hτ0 : u k .S τ = 0 := hτ_mem.2
    linarith
  have h_le : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, u k .S t ≤ subFBODEValueBound G := by
    intro t ht
    have h_ii : IntervalIntegrable (fun s ↦ -rhs s) volume t G.horizon :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hrhs_int.mono_set (Set.Icc_subset_Icc_left ht.1))).neg
    let B : ℝ := G.maxCostCoeff +
      G.maxTransmissionRate * G.maxAggregateBound * G.maxCostCoeff * G.horizon
    have hu_neg : u k .S t = ∫ s in t..G.horizon, -rhs s := by
      rw [intervalIntegral.integral_neg, ← zero_sub, ← hback t ht]
    have hint_le : ∫ s in t..G.horizon, -rhs s ≤ ∫ _ in t..G.horizon, B := by
      refine intervalIntegral.integral_mono_ae_restrict ht.2 h_ii intervalIntegrable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) G.horizon := ⟨ht.1.trans hs.1, hs.2⟩
      have hz := hZ_mem k s hs_Icc; have hlam := G.guideline_mem_Ioc k .S s hs_Icc
      have hν := nuSub_mem_Icc t₁ k s; have huS_nn := h_nn s hs_Icc
      set b := G.transmissionRate k * Z k s * (u k .I s - u k .S s)
      have hquad := quad_clamp_le_guideline (a := G.socialCost k) (b := b)
        (lam := G.guideline k .S s) (G.socialCost_pos k) ⟨hlam.1.le, hlam.2⟩
      rw [show clampUnit (G.guideline k .S s - b / (2 * G.socialCost k)) =
          clampedOptAlpha G k Z u s by
        rw [clampUnit_apply]
        refine congrArg Subtype.val (congrArg (Set.projIcc (0 : ℝ) 1 zero_le_one) ?_)
        change _ = G.guideline k .S s +
          G.transmissionRate k * Z k s * (u k .S s - u k .I s) / (2 * G.socialCost k)
        dsimp only [b]; ring] at hquad
      have h0 : 0 ≤ G.maxTransmissionRate * G.maxAggregateBound * G.maxCostCoeff * G.horizon := by
        have := G.maxTransmissionRate_pos.le; have := G.maxAggregateBound_nonneg
        have := G.maxCostCoeff_pos.le; have := G.horizon_pos.le; positivity
      have hquad_bound : b * G.guideline k .S s ≤
          G.maxTransmissionRate * G.maxAggregateBound * G.maxCostCoeff * G.horizon := by
        rcases le_total b 0 with hb0 | hb0
        · linarith [mul_nonpos_of_nonpos_of_nonneg hb0 hlam.1.le]
        · refine (mul_le_of_le_one_right hb0 hlam.2).trans ?_
          have hdiff_le : u k .I s - u k .S s ≤ G.maxCostCoeff * G.horizon := by
            rw [(hu_IR k).2 s hs_Icc]
            linarith [mul_le_mul_of_nonneg_right (G.infectionCost_le_maxCostCoeff k)
                G.horizon_pos.le, subFBODEValI_le G k hs_Icc]
          have hβz := mul_le_mul (G.transmissionRate_le_max k) hz.2 hz.1
            G.maxTransmissionRate_pos.le
          rcases le_total (u k .I s - u k .S s) 0 with hle | hge
          · linarith [mul_nonpos_of_nonneg_of_nonpos
              (mul_nonneg (G.transmissionRate_pos k).le hz.1) hle]
          · exact (mul_le_mul hβz hdiff_le hge
              (mul_nonneg G.maxTransmissionRate_pos.le G.maxAggregateBound_nonneg)).trans_eq
                (by ring)
      have hκν : 0 ≤ G.vaccineEfficacy k * nuSub t₁ k s * (u k .S s - u k .R s) := by
        rw [(hu_IR k).1 s hs_Icc, sub_zero]
        exact mul_nonneg (mul_nonneg (G.vaccineEfficacy_pos k).le hν.1) huS_nn
      have hcν : G.vaccineCost k * nuSub t₁ k s ≤ G.maxCostCoeff :=
        (mul_le_of_le_one_right (G.vaccineCost_pos k).le hν.2).trans
          (G.vaccineCost_le_maxCostCoeff k)
      rw [show -rhs s =
          (G.socialCost k * (G.guideline k .S s - clampedOptAlpha G k Z u s) ^ 2 +
            b * clampedOptAlpha G k Z u s) +
          G.vaccineCost k * nuSub t₁ k s -
          G.vaccineEfficacy k * nuSub t₁ k s * (u k .S s - u k .R s) by
        dsimp only [rhs, b]; ring]
      dsimp only [B]; linarith
    have hconst : ∫ _ in t..G.horizon, B = (G.horizon - t) * B := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hB_nn : 0 ≤ B := by
      have := G.maxCostCoeff_pos.le; have := G.maxTransmissionRate_pos.le
      have := G.maxAggregateBound_nonneg; have := G.horizon_pos.le; dsimp only [B]; positivity
    calc u k .S t ≤ (G.horizon - t) * B := by linarith
      _ ≤ G.horizon * B := mul_le_mul_of_nonneg_right (sub_le_self _ ht.1) hB_nn
      _ = subFBODEValueBound G := (subFBODEValueBound_def G).symm
  exact fun t ht ↦ ⟨h_nn t ht, h_le t ht⟩

/-- Uniqueness of solutions to `IsSubFBODESolution G t₁` on `[0, G.horizon]` under
`IsShortTimeContraction G`. -/
theorem subFBODESol_unique {K : ℕ} (G : MultiPopSIR K) (hG : IsShortTimeContraction G)
    (t₁ : Fin K → ℝ) {u : Fin K → EpidemicState → ℝ → ℝ}
    {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsSubFBODESolution G t₁ u p) :
    (∀ k e, Set.EqOn (u k e) (subFBODESolU G hG t₁ k e) (Set.Icc 0 G.horizon)) ∧
    (∀ k, Set.EqOn (p k) (subFBODESolP G hG t₁ k) (Set.Icc 0 G.horizon)) := by
  have hp_simp := simplex_of_isSubFBODESolution hsol
  have hu_IR := uIR_eq_of_isSubFBODESolution hsol
  have huS_mem := uS_mem_Icc_of_isSubFBODESolution hsol
  obtain ⟨hu_ac, hp_ac, hu_T, hp_0, hdp, hdu⟩ := hsol
  let p_flow : SimplexFlowSpace G :=
    ⟨⟨fun t k ↦ p k t.1,
      continuous_pi fun k ↦
        (show ContinuousOn (p k) (Set.Icc 0 G.horizon) by
          simpa only [Set.uIcc_of_le G.horizon_pos.le] using (hp_ac k).continuousOn).domRestrict⟩,
      fun t k ↦ hp_simp k t.1 t.2⟩
  have hZ_eq : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k = aggOfFlow G p_flow k t := by
    intro k t ht
    rw [aggOfFlow_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change G.connectivity k l * G.guideline l .I t * p l t .I * G.groupMass l =
      G.connectivity k l * G.guideline l .I t *
        Set.IccExtend G.horizon_pos.le p_flow.1 t l .I * G.groupMass l
    rw [Set.IccExtend_of_mem G.horizon_pos.le _ ht]
    rfl
  have huS_eq_back : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      u k .S t = subFBODEBackU G t₁ p_flow k .S t := by
    intro k
    have huS_cont : ContinuousOn (u k .S) (Set.Icc 0 G.horizon) := by
      simpa only [Set.uIcc_of_le G.horizon_pos.le] using (hu_ac k .S).continuousOn
    have hf_u := isCaratheodoryLipschitzOn_backRHS G k t₁ (aesm_aggOfFlow G p_flow k)
      (aggOfFlow_mem_Icc G p_flow k)
    have hduS_ae : ∀ᵐ s ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon),
        HasDerivAt (u k .S) (backRHS G k t₁ (aggOfFlow G p_flow k) s (u k .S s)) s := by
      filter_upwards [(hdu k).mono fun _ h ↦ h.1, ae_restrict_mem measurableSet_Icc] with s hds hs
      refine hds.congr_deriv ?_
      have hα_s : clampedOptAlpha G k
          (fun l r ↦ meanFieldAggregate G (fun j ↦ G.guideline j .I) p r l) u s =
          alphaOf G k (aggOfFlow G p_flow k) s (u k .S s) := by
        rw [alphaOf_apply, clampU_eq_self G (huS_mem k s hs), clampUnit_apply]
        change (Set.projIcc 0 1 zero_le_one (G.guideline k .S s + G.transmissionRate k *
            meanFieldAggregate G (fun j ↦ G.guideline j .I) p s k *
            (u k .S s - u k .I s) / (2 * G.socialCost k)) : ℝ) = _
        rw [hZ_eq k s hs, (hu_IR k).2 s hs]
      rw [backRHS_apply, clampU_eq_self G (huS_mem k s hs), hα_s, hZ_eq k s hs,
        (hu_IR k).1 s hs, (hu_IR k).2 s hs, nuSub_apply, sub_zero]
    have hback :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
        G.horizon_pos.le (hf_u.integrableOn_comp huS_cont)).mp ⟨hu_ac k .S, hduS_ae⟩
    exact fun t ht ↦ subFBODEBackU_S_eqOn_of_eq_sub_intervalIntegral G t₁ p_flow k huS_cont
      (fun r hr ↦ by rw [hu_T k .S] at hback; exact hback r hr) ht
  have hα_eq : ∀ k, ∀ s ∈ Set.Icc (0 : ℝ) G.horizon,
      clampedOptAlpha G k (fun l r ↦ meanFieldAggregate G (fun j ↦ G.guideline j .I) p r l) u s =
        subFBODEAlphaS G t₁ p_flow k s := by
    intro k s hs
    rw [subFBODEAlphaS_apply, alphaOf_apply, ← huS_eq_back k s hs,
      clampU_eq_self G (huS_mem k s hs), clampUnit_apply]
    change (Set.projIcc 0 1 zero_le_one (G.guideline k .S s + G.transmissionRate k *
        meanFieldAggregate G (fun j ↦ G.guideline j .I) p s k *
        (u k .S s - u k .I s) / (2 * G.socialCost k)) : ℝ) = _
    rw [hZ_eq k s hs, (hu_IR k).2 s hs]
  have hp_fix : Function.IsFixedPt (subFBODEFixedPtMap G t₁) p_flow := by
    apply Subtype.ext; apply ContinuousMap.ext; intro t; funext k
    rw [subFBODEFixedPtMap_apply G t₁ p_flow t k]
    change subFBODEFwdP G t₁ p_flow k t.1 = p k t.1
    have hgen := isLocallyIntegrableGenerator_subFBODE G t₁ p_flow k
    have hfwd := isCaratheodoryLipschitzOn_subFBODEFwdField G k (aesm_aggOfFlow G p_flow k)
      (aggOfFlow_mem_Icc G p_flow k)
      ((continuousOn_subFBODEAlphaS G t₁ p_flow k).aestronglyMeasurable measurableSet_Icc)
      (fun s _ ↦ subFBODEAlphaS_mem_Icc G t₁ p_flow k s)
      (measurable_nuSub t₁ k).aestronglyMeasurable (fun s _ ↦ nuSub_mem_Icc t₁ k s)
    have hp_cont : ContinuousOn (p k) (Set.Icc 0 G.horizon) := by
      simpa only [Set.uIcc_of_le G.horizon_pos.le] using (hp_ac k).continuousOn
    have hfwdP_cont : ContinuousOn (subFBODEFwdP G t₁ p_flow k) (Set.Icc 0 G.horizon) :=
      Matrix.continuousOn_markovFlow hgen (G.initDist k) G.horizon_pos.le
    have hdp_ae : ∀ᵐ s ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon),
        HasDerivAt (p k) (subFBODEFwdField G k (aggOfFlow G p_flow k)
          (subFBODEAlphaS G t₁ p_flow k) (nuSub t₁ k) s (p k s)) s := by
      filter_upwards [hdp k, ae_restrict_mem measurableSet_Icc] with s hds hs
      have hsum := ((hds.1.smul_const (EuclideanSpace.single EpidemicState.S (1 : ℝ))).add
        (hds.2.1.smul_const (EuclideanSpace.single EpidemicState.I (1 : ℝ)))).add
        (hds.2.2.smul_const (EuclideanSpace.single EpidemicState.R (1 : ℝ)))
      refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
      · ext e; cases e <;> simp
      · ext e; cases e <;>
          simp [subFBODEFwdField_apply_S, subFBODEFwdField_apply_I, subFBODEFwdField_apply_R,
            hZ_eq k s hs, hα_eq k s hs, nuSub_apply]
        split_ifs <;> ring
    have hp_int :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        G.horizon_pos.le (hfwd.integrableOn_comp hp_cont)).mp ⟨hp_ac k, hdp_ae⟩
    have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral hfwd hfwdP_cont hp_cont
      (hfwd.integrableOn_comp hp_cont)
      (fun r hr ↦ by
        rw [subFBODEFwdP_apply, subFBODEFwdP_apply, Matrix.markovFlow_zero]
        exact markovFlow_repGenerator_eq_add_integral G k hgen (aesm_aggOfFlow G p_flow k)
          (fun s hs ↦ (aggOfFlow_mem_Icc G p_flow k s hs).1)
          ((continuousOn_subFBODEAlphaS G t₁ p_flow k).aestronglyMeasurable measurableSet_Icc)
          (fun s _ ↦ subFBODEAlphaS_mem_Icc G t₁ p_flow k s)
          (measurable_nuSub t₁ k).aestronglyMeasurable (fun s _ ↦ nuSub_mem_Icc t₁ k s) hr)
      (fun r hr ↦ hp_int r hr) t.1 t.2
    rw [subFBODEFwdP_apply, subFBODEFwdP_apply, Matrix.markovFlow_zero, hp_0 k] at hgr
    simp only [sub_self, norm_zero, intervalIntegral.integral_zero, add_zero, zero_mul] at hgr
    rw [subFBODEFwdP_apply]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)
  have hflow_eq : p_flow = subFBODESolFlow G hG t₁ :=
    (contractingWith_subFBODEFixedPtMap G hG t₁).fixedPoint_unique hp_fix
  have hp_eq : ∀ k, Set.EqOn (p k) (subFBODESolP G hG t₁ k) (Set.Icc 0 G.horizon) := by
    intro k t ht
    rw [subFBODESolP_def, Set.IccExtend_of_mem G.horizon_pos.le _ ht, ← hflow_eq]
    rfl
  refine ⟨fun k e t ht ↦ ?_, hp_eq⟩
  cases e
  · rw [huS_eq_back k t ht, hflow_eq, subFBODESolU_def]
  · rw [(hu_IR k).2 t ht, subFBODESolU_I]
  · rw [(hu_IR k).1 t ht, subFBODESolU_R]

/-- Under `IsShortTimeContraction G`, for every vaccination switching-time vector `t₁ : Fin K → ℝ`,
the sub-FBODE admits a unique Carathéodory solution `(u, p)` on `[0, G.horizon]`. -/
theorem existsUnique_subFBODESolution {K : ℕ} (G : MultiPopSIR K) (hG : IsShortTimeContraction G)
    (t₁ : Fin K → ℝ) :
    ∃ u : Fin K → EpidemicState → ℝ → ℝ,
      ∃ p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState,
        IsSubFBODESolution G t₁ u p ∧
        ∀ u' p', IsSubFBODESolution G t₁ u' p' →
          (∀ k e, Set.EqOn (u' k e) (u k e) (Set.Icc 0 G.horizon)) ∧
          (∀ k, Set.EqOn (p' k) (p k) (Set.Icc 0 G.horizon)) :=
  ⟨subFBODESolU G hG t₁, subFBODESolP G hG t₁, isSubFBODESolution_subFBODESol G hG t₁,
    fun _ _ h ↦ subFBODESol_unique G hG t₁ h⟩

end SubFBODEUniqueness

/-! ### Continuous Dependence of `u^{t₁}(S)` on `t₁` (Lemma 2.7) -/

section SubFBODEContinuity

/-- Explicit Lipschitz dependence of the unique sub-FBODE density flow `subFBODESolFlow G hG t₁`
on the vaccination jump-time vector `t₁ : Fin K → ℝ`. -/
theorem subFBODESolFlow_dist_le {K : ℕ} (G : MultiPopSIR K) (hG : IsShortTimeContraction G)
    (t₁ t₂ : Fin K → ℝ) :
    dist (subFBODESolFlow G hG t₁) (subFBODESolFlow G hG t₂) ≤
      (subFBODEJumpLip G / (1 - subFBODEContractionCoeff G)) * dist t₁ t₂ := by
  have hc_lt : subFBODEContractionCoeff G < 1 := isShortTimeContraction_iff.mp hG
  have h1c : 0 < 1 - subFBODEContractionCoeff G := sub_pos.mpr hc_lt
  have hgen := dist_subFBODEFixedPtMap_general_le G t₁ t₂
    (subFBODESolFlow G hG t₁) (subFBODESolFlow G hG t₂)
  rw [(isFixedPt_subFBODESolFlow G hG t₁).eq, (isFixedPt_subFBODESolFlow G hG t₂).eq] at hgen
  rw [div_mul_eq_mul_div, le_div_iff₀ h1c]
  linarith

/-- Explicit uniform Lipschitz dependence of `subFBODESolU G hG t₁ k .S t` on the vaccination
jump-time vector `t₁ : Fin K → ℝ`. -/
theorem subFBODESolU_S_dist_le {K : ℕ} (G : MultiPopSIR K) (hG : IsShortTimeContraction G)
    (t₁ t₂ : Fin K → ℝ) (k : Fin K) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) G.horizon) :
    |subFBODESolU G hG t₁ k .S t - subFBODESolU G hG t₂ k .S t| ≤
      ((subFBODEPertU G * (G.horizon *
          (G.maxAggregateBound * (subFBODEJumpLip G / (1 - subFBODEContractionCoeff G)))) +
        (G.maxVaccineEfficacy * subFBODEValueBound G + G.maxCostCoeff)) *
          Real.exp (subFBODELipU G * G.horizon)) * dist t₁ t₂ := by
  have h0 := subFBODEBackU_S_dist_le G t₁ t₂
    (subFBODESolFlow G hG t₁) (subFBODESolFlow G hG t₂) k t ht
  have hp := subFBODESolFlow_dist_le G hG t₁ t₂
  have htk : |t₁ k - t₂ k| ≤ dist t₁ t₂ := by
    rw [← Real.dist_eq]; exact dist_le_pi_dist t₁ t₂ k
  have hCν_nn : 0 ≤ G.maxVaccineEfficacy * subFBODEValueBound G + G.maxCostCoeff :=
    add_nonneg (mul_nonneg G.maxVaccineEfficacy_pos.le (subFBODEValueBound_pos G).le)
      G.maxCostCoeff_pos.le
  have h1 : subFBODEPertU G * (G.horizon * (G.maxAggregateBound *
        dist (subFBODESolFlow G hG t₁) (subFBODESolFlow G hG t₂))) ≤
      subFBODEPertU G * (G.horizon * (G.maxAggregateBound *
        ((subFBODEJumpLip G / (1 - subFBODEContractionCoeff G)) * dist t₁ t₂))) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp G.maxAggregateBound_nonneg)
        G.horizon_pos.le) (subFBODEPertU_nonneg G)
  have h2 := mul_le_mul_of_nonneg_left htk hCν_nn
  refine h0.trans ((mul_le_mul_of_nonneg_right (add_le_add h1 h2) (Real.exp_nonneg _)).trans_eq ?_)
  ring

/-- The susceptible value-function path `u^{t₁}(S) ∈ C([0, G.horizon], EuclideanSpace ℝ (Fin K))`
associated to the unique sub-FBODE solution for jump-time vector `t₁`. -/
noncomputable def subFBODESolUSPath {K : ℕ} (G : MultiPopSIR K) (hG : IsShortTimeContraction G)
    (t₁ : Fin K → ℝ) : C(Set.Icc (0 : ℝ) G.horizon, EuclideanSpace ℝ (Fin K)) :=
  ⟨fun t ↦ WithLp.toLp 2 (fun k ↦ subFBODESolU G hG t₁ k .S t.1),
    (EuclideanSpace.equiv (Fin K) ℝ).symm.continuous.comp <|
      continuous_pi fun k ↦ (subFBODESolU_S_continuousOn G hG t₁ k).domRestrict⟩

/-- Evaluation lemma for `subFBODESolUSPath`. -/
@[simp] theorem subFBODESolUSPath_apply {K : ℕ} (G : MultiPopSIR K) (hG : IsShortTimeContraction G)
    (t₁ : Fin K → ℝ) (t : Set.Icc (0 : ℝ) G.horizon) (k : Fin K) :
    (subFBODESolUSPath G hG t₁ t).ofLp k = subFBODESolU G hG t₁ k .S t.1 := by
  dsimp only [subFBODESolUSPath]; rfl

/-- The map `t₁ ↦ u^{t₁}(S) ∈ C([0, G.horizon], EuclideanSpace ℝ (Fin K))` is globally Lipschitz
(hence continuous) with respect to the supremum norm on `Fin K → ℝ` and the uniform Euclidean norm
on `C([0, G.horizon], EuclideanSpace ℝ (Fin K))`. -/
theorem continuous_subFBODESolUSPath {K : ℕ} (G : MultiPopSIR K) (hG : IsShortTimeContraction G) :
    Continuous (subFBODESolUSPath G hG) := by
  let M : ℝ := (subFBODEPertU G * (G.horizon *
      (G.maxAggregateBound * (subFBODEJumpLip G / (1 - subFBODEContractionCoeff G)))) +
    (G.maxVaccineEfficacy * subFBODEValueBound G + G.maxCostCoeff)) *
      Real.exp (subFBODELipU G * G.horizon)
  have h1c : 0 < 1 - subFBODEContractionCoeff G :=
    sub_pos.mpr (isShortTimeContraction_iff.mp hG)
  have hM_nn : 0 ≤ M := by
    have := subFBODEPertU_nonneg G; have := G.horizon_pos.le
    have := G.maxAggregateBound_nonneg; have := subFBODEJumpLip_nonneg G
    have := G.maxVaccineEfficacy_pos.le; have := (subFBODEValueBound_pos G).le
    have := G.maxCostCoeff_pos.le
    dsimp only [M]; positivity
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (Real.sqrt K * M)) fun t₁ t₂ ↦ ?_)
    |>.continuous
  rw [Real.coe_toNNReal _ (mul_nonneg (Real.sqrt_nonneg _) hM_nn)]
  rw [ContinuousMap.dist_le (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hM_nn) dist_nonneg)]
  intro t
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have hsq : ∑ k : Fin K, ‖(subFBODESolUSPath G hG t₁ t - subFBODESolUSPath G hG t₂ t).ofLp k‖ ^ 2 ≤
      (Real.sqrt K * M * dist t₁ t₂) ^ 2 := by
    calc ∑ k : Fin K, ‖(subFBODESolUSPath G hG t₁ t - subFBODESolUSPath G hG t₂ t).ofLp k‖ ^ 2
      _ ≤ ∑ _k : Fin K, (M * dist t₁ t₂) ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [PiLp.sub_apply, subFBODESolUSPath_apply, subFBODESolUSPath_apply, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (subFBODESolU_S_dist_le G hG t₁ t₂ k t.2) 2
      _ = (K : ℝ) * (M * dist t₁ t₂) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (Real.sqrt K * M * dist t₁ t₂) ^ 2 := by
          have hsqK : Real.sqrt K ^ 2 = (K : ℝ) := Real.sq_sqrt (Nat.cast_nonneg K)
          calc (K : ℝ) * (M * dist t₁ t₂) ^ 2
            _ = Real.sqrt K ^ 2 * (M * dist t₁ t₂) ^ 2 := by rw [hsqK]
            _ = (Real.sqrt K * M * dist t₁ t₂) ^ 2 := by ring
  calc Real.sqrt (∑ k : Fin K,
          ‖(subFBODESolUSPath G hG t₁ t - subFBODESolUSPath G hG t₂ t).ofLp k‖ ^ 2)
    _ ≤ Real.sqrt ((Real.sqrt K * M * dist t₁ t₂) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt K * M * dist t₁ t₂ :=
        Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hM_nn) dist_nonneg)

/-- Continuity of `subFBODESolUSPath G hG` restricted to the compact box `[0, G.horizon]^K`. -/
theorem continuousOn_subFBODESolUSPath {K : ℕ} (G : MultiPopSIR K) (hG : IsShortTimeContraction G) :
    ContinuousOn (subFBODESolUSPath G hG)
      (Set.pi Set.univ fun _ : Fin K ↦ Set.Icc (0 : ℝ) G.horizon) :=
  (continuous_subFBODESolUSPath G hG).continuousOn

end SubFBODEContinuity

end Papers.arxiv_2604_22946
