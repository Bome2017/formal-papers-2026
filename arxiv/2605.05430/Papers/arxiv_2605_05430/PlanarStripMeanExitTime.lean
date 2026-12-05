module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "Dirichlet problems and exit distributions for the telegraph process and its planar
   extensions", arXiv:2605.05430, https://arxiv.org/abs/2605.05430. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05430.PlanarStripDirichlet

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Planar Strip Mean First Exit Times (Theorem 7)

Exact closed-form conditional and unconditional mean first exit times for the planar finite-velocity
orthogonal random motion in an infinite horizontal strip `ℝ × [0, L]`, together with transfers to
arbitrary `IsPlanarOrthogonalProcess` realizations and `uncondPlanarProb`, formalizing Theorem 7
(`L662–718`) of Marchione and Orsingher (`arXiv:2605.05430`) under standard Lean axioms.

## Main declarations

* `planarStripMeanExitTime_one_upper`, `planarStripMeanExitTime_three_lower`,
  `planarStripMeanExitTime_zero_eq`, `planarStripMeanExitTime_two_eq`,
  `hasDerivAt_planarStripMeanExitTime_one`, `hasDerivAt_planarStripMeanExitTime_three`.
* `planarStripMeanExitTime_one`, `planarStripMeanExitTime_three`,
  `planarStripMeanExitTime_zero`, `planarStripMeanExitTime_two`,
  `planarStripMeanExitTimeUncond_eq`,
  `IsPlanarOrthogonalProcess.integral_strip_exitTime_eq_one`,
  `IsPlanarOrthogonalProcess.integral_strip_exitTime_eq_three`,
  `IsPlanarOrthogonalProcess.integral_strip_exitTime_eq_zero`,
  `IsPlanarOrthogonalProcess.integral_strip_exitTime_eq_two`,
  `integral_uncondPlanar_strip_exitTime_eq_closed`.

## Source correspondence

Formalizes Section 4 (`L662–718`) of `arXiv:2605.05430`:
* `\label{bivhjdsysalg}`, `\label{bivhjdsysredu}`, `\label{tashsi}`:
  `planarStripMeanExitTime_zero_eq`, `planarStripMeanExitTime_two_eq`,
  `hasDerivAt_planarStripMeanExitTime_one`, `hasDerivAt_planarStripMeanExitTime_three`,
  `planarStripMeanExitTime_one_upper`, `planarStripMeanExitTime_three_lower`.
* `\label{got1bbb}`, `\label{got2bbb}`, `\label{got3bbb}`, `\label{got4bbb}`, `\label{introdu:h}`:
  `planarStripMeanExitTime_one`, `planarStripMeanExitTime_three`,
  `planarStripMeanExitTime_zero`, `planarStripMeanExitTime_two`,
  `planarStripMeanExitTimeUncond_eq`,
  `IsPlanarOrthogonalProcess.integral_strip_exitTime_eq_one`,
  `IsPlanarOrthogonalProcess.integral_strip_exitTime_eq_three`,
  `IsPlanarOrthogonalProcess.integral_strip_exitTime_eq_zero`,
  `IsPlanarOrthogonalProcess.integral_strip_exitTime_eq_two`,
  `integral_uncondPlanar_strip_exitTime_eq_closed`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_05430

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Mean First Exit Times from the Horizontal Strip (Theorem 7) -/

section PlanarStripMeanExitTimeTheorems

/-- Upper-boundary condition `h₁(x, L) = 0` (`\label{tashsi}`). -/
theorem planarStripMeanExitTime_one_upper {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) :
    planarStripMeanExitTime L c lam 1 x L = 0 := by
  rw [planarStripMeanExitTime_independent_x L c lam 1 x 0 L, planarStripMeanExitTime_apply]
  have hae : (fun z : PlanarWalkSpace ↦
      (((canonicalPlanarStripExitTime L c lam 0 L 1 z).untopD 0 : ℝ≥0) : ℝ)) =ᵐ[planarWalkProb]
        0 := by
    filter_upwards [ae_walk_interarrivals_pos_and_tendsto hlam] with z ⟨hpos, _⟩
    have hhead : Real.toNNReal ((L - L) / c) < planarInterarrivals lam z.1 0 := by
      simpa using hpos 0
    have hτ := (stripExitPos_eq_of_direct_up (x := 0) hc hL.le le_rfl hhead).1
    rw [hτ, WithTop.untopD_coe, Real.coe_toNNReal _ (by rw [sub_self, zero_div]), sub_self,
      zero_div]
    rfl
  rw [integral_congr_ae hae]; simp

/-- Lower-boundary condition `h₃(x, 0) = 0` (`\label{tashsi}`). -/
theorem planarStripMeanExitTime_three_lower {L c lam : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) :
    planarStripMeanExitTime L c lam 3 x 0 = 0 := by
  rw [planarStripMeanExitTime_independent_x L c lam 3 x 0 0, planarStripMeanExitTime_apply]
  have hae : (fun z : PlanarWalkSpace ↦
      (((canonicalPlanarStripExitTime L c lam 0 0 3 z).untopD 0 : ℝ≥0) : ℝ)) =ᵐ[planarWalkProb]
        0 := by
    filter_upwards [ae_walk_interarrivals_pos_and_tendsto hlam] with z ⟨hpos, _⟩
    have hτ := (stripExitPos_eq_of_direct_down_zero (L := L) (x := 0) hc (hpos 0)).1
    rw [hτ, ← WithTop.coe_zero, WithTop.untopD_coe, NNReal.coe_zero]
    rfl
  rw [integral_congr_ae hae]; simp

private lemma integrable_meanExitTime_kernel {G : ℝ≥0 → Bool → PlanarWalkSpace → ℝ}
    (hGm : Measurable fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦ G q.1.1 q.1.2 q.2)
    (hG_nn : ∀ u b z', 0 ≤ G u b z') (B : ℝ)
    (hrow : ∀ u b, Integrable (fun z' ↦ G u b z') planarWalkProb ∧
      ∫ z', G u b z' ∂planarWalkProb ≤ B) :
    Integrable (fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦ G q.1.1 q.1.2 q.2)
      (((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod planarWalkProb) := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  have : IsProbabilityMeasure equiprobBoolProb := isProbabilityMeasure_equiprobBoolProb
  rw [integrable_prod_iff hGm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun ⟨u, b⟩ ↦ (hrow u b).1,
    Integrable.of_bound hGm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable B
      (Eventually.of_forall fun ⟨u, b⟩ ↦ ?_)⟩
  dsimp only
  simp_rw [Real.norm_of_nonneg (hG_nn u b _)]
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (hG_nn u b))]
  exact (hrow u b).2

private def truncExitKernel (L c lam T : ℝ) (j₀ : Fin 4) (fy : ℝ≥0 → ℝ)
    (u : ℝ≥0) (b : Bool) (z' : PlanarWalkSpace) : ℝ :=
  if (u : ℝ) / lam ≤ T then
    (u : ℝ) / lam + (((canonicalPlanarStripExitTime L c lam 0 (fy u)
      (j₀ + if b then 1 else 3) z').untopD 0 : ℝ≥0) : ℝ)
  else T

private lemma integrable_truncExitKernel {L c lam T M : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T)
    (hM_nn : 0 ≤ M) (j₀ : Fin 4) {fy : ℝ≥0 → ℝ} (hfy : Measurable fy)
    (hunif : ∀ (j₁ : Fin 4) (x y : ℝ), y ∈ Set.Icc 0 L →
      Integrable (fun z ↦ (((canonicalPlanarStripExitTime L c lam x y j₁ z).untopD 0 : ℝ≥0) : ℝ))
          planarWalkProb ∧
        ∫ z, (((canonicalPlanarStripExitTime L c lam x y j₁ z).untopD 0 : ℝ≥0) : ℝ)
          ∂planarWalkProb ≤ M)
    (hfy_mem : ∀ u : ℝ≥0, (u : ℝ) / lam ≤ T → fy u ∈ Set.Icc 0 L) :
    Integrable (fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦
        truncExitKernel L c lam T j₀ fy q.1.1 q.1.2 q.2)
      (((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod planarWalkProb) := by
  have hGm : Measurable fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦
      truncExitKernel L c lam T j₀ fy q.1.1 q.1.2 q.2 := by
    let A : Set ((ℝ≥0 × Bool) × PlanarWalkSpace) := {q | (q.1.1 : ℝ) / lam ≤ T}
    have hAm : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
    have hq1 : Measurable fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦ (q.1.1 : ℝ) / lam := by
      fun_prop
    have hq2 : Measurable fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦
        (((canonicalPlanarStripExitTime L c lam 0 (fy q.1.1)
          (j₀ + if q.1.2 then 1 else 3) q.2).untopD 0 : ℝ≥0) : ℝ) :=
      ((measurable_canonicalPlanarStripExitTime_cond j₀ measurable_const
        (hfy.comp (measurable_fst.comp measurable_fst))).untopD 0).coe_nnreal_real
    exact Measurable.ite hAm (hq1.add hq2) measurable_const
  refine integrable_meanExitTime_kernel hGm (fun u b z' ↦ by
    dsimp only [truncExitKernel]; split_ifs <;> positivity) (T + M) fun u b ↦ ?_
  have : IsProbabilityMeasure planarWalkProb := inferInstance
  by_cases hu : (u : ℝ) / lam ≤ T
  · have hyu := hfy_mem u hu
    have hf : (fun z' ↦ truncExitKernel L c lam T j₀ fy u b z') = fun z' ↦ (u : ℝ) / lam +
        (((canonicalPlanarStripExitTime L c lam 0 (fy u)
          (j₀ + if b then 1 else 3) z').untopD 0 : ℝ≥0) : ℝ) := by
      ext z'; simp only [truncExitKernel, hu, ↓reduceIte]
    rw [hf]
    refine ⟨(integrable_const _).add (hunif _ _ _ hyu).1, ?_⟩
    rw [integral_add (integrable_const _) (hunif _ _ _ hyu).1, integral_const,
      probReal_univ, one_smul, ← planarStripMeanExitTime_apply]
    have hle := (hunif (j₀ + if b then 1 else 3) 0 (fy u) hyu).2
    rw [← planarStripMeanExitTime_apply] at hle
    linarith
  · have hf : (fun z' ↦ truncExitKernel L c lam T j₀ fy u b z') = fun _ ↦ T := by
      ext z'; simp only [truncExitKernel, hu, ↓reduceIte]
    rw [hf]; refine ⟨integrable_const _, ?_⟩
    rw [integral_const, probReal_univ, one_smul]; linarith

private lemma ae_shift_stripExitTime_lt_top_of_trunc {L c lam T : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (j₀ : Fin 4) {fy : ℝ≥0 → ℝ} (hfy : Measurable fy)
    (hfy_mem : ∀ u : ℝ≥0, (u : ℝ) / lam ≤ T → fy u ∈ Set.Icc 0 L) :
    ∀ᵐ z ∂planarWalkProb,
      ((z.1 0 : ℝ≥0) : ℝ) / lam ≤ T →
      canonicalPlanarStripExitTime L c lam 0 (fy (z.1 0))
        (j₀ + if z.2 0 then 1 else 3) (planarWalkShift z) < ⊤ := by
  have hae_fin : ∀ᵐ q ∂(((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod
      planarWalkProb),
      ((q.1.1 : ℝ) / lam ≤ T →
      canonicalPlanarStripExitTime L c lam 0 (fy q.1.1)
        (j₀ + if q.1.2 then 1 else 3) q.2 < ⊤) := by
    have hms_fin : MeasurableSet {q : (ℝ≥0 × Bool) × PlanarWalkSpace |
        (q.1.1 : ℝ) / lam ≤ T →
        canonicalPlanarStripExitTime L c lam 0 (fy q.1.1)
          (j₀ + if q.1.2 then 1 else 3) q.2 < ⊤} := by
      have hPm : MeasurableSet {u : ℝ≥0 | (u : ℝ) / lam ≤ T} :=
        measurableSet_le (by fun_prop) measurable_const
      have heq : {q : (ℝ≥0 × Bool) × PlanarWalkSpace |
          (q.1.1 : ℝ) / lam ≤ T →
          canonicalPlanarStripExitTime L c lam 0 (fy q.1.1)
            (j₀ + if q.1.2 then 1 else 3) q.2 < ⊤} =
          {q : (ℝ≥0 × Bool) × PlanarWalkSpace | (q.1.1 : ℝ) / lam ≤ T}ᶜ ∪
          {q : (ℝ≥0 × Bool) × PlanarWalkSpace |
            canonicalPlanarStripExitTime L c lam 0 (fy q.1.1)
              (j₀ + if q.1.2 then 1 else 3) q.2 < ⊤} := by
        ext q; simp [imp_iff_not_or]
      rw [heq]
      exact (hPm.preimage (measurable_fst.comp measurable_fst)).compl.union
        (measurableSet_lt (measurable_canonicalPlanarStripExitTime_cond j₀
          measurable_const (hfy.comp (measurable_fst.comp measurable_fst))) measurable_const)
    rw [Measure.ae_prod_iff_ae_ae hms_fin]
    refine Eventually.of_forall fun ⟨u, b⟩ ↦ ?_
    dsimp only
    by_cases hu : (u : ℝ) / lam ≤ T
    · filter_upwards [ae_canonicalPlanarStripExitTime_lt_top hL hc hlam
        (j₀ + if b then 1 else 3) 0 (hfy_mem u hu)] with z' hz' _
      exact hz'
    · exact Eventually.of_forall fun _ h ↦ absurd h hu
  have hpre := measurePreserving_planarWalkSplit.quasiMeasurePreserving.ae hae_fin
  filter_upwards [hpre] with z hz hle
  have hs1 : (planarWalkSplit z).1.1 = z.1 0 := rfl
  have hs2 : (planarWalkSplit z).1.2 = z.2 0 := rfl
  have hs3 : (planarWalkSplit z).2 = planarWalkShift z := rfl
  rw [hs1, hs2, hs3] at hz
  exact hz hle

private lemma planarStripMeanExitTime_horiz_eq {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) {j₀ : Fin 4} (hj : j₀ = 0 ∨ j₀ = 2) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripMeanExitTime L c lam j₀ 0 y =
      (planarStripMeanExitTime L c lam 1 0 y + planarStripMeanExitTime L c lam 3 0 y) / 2 +
        1 / lam := by
  obtain ⟨M, _, hunif⟩ := integrable_canonicalPlanarStripExitTime_and_uniform_bound hL hc hlam
  let fx : ℝ≥0 → ℝ := fun u ↦ 0 + c * (planarOrthoDir j₀).1 * ((u : ℝ) / lam)
  let fy : ℝ≥0 → ℝ := fun u ↦ y + c * (planarOrthoDir j₀).2 * ((u : ℝ) / lam)
  have hfxm : Measurable fx := by fun_prop
  have hfym : Measurable fy := by fun_prop
  let G₂ : ℝ≥0 → Bool → PlanarWalkSpace → ℝ := fun u b z' ↦
    (((canonicalPlanarStripExitTime L c lam (fx u) (fy u)
      (j₀ + if b then 1 else 3) z').untopD 0 : ℝ≥0) : ℝ)
  let G : ℝ≥0 → Bool → PlanarWalkSpace → ℝ := fun u b z' ↦ (u : ℝ) / lam + G₂ u b z'
  have hGint : Integrable (fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦ G q.1.1 q.1.2 q.2)
      (((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod planarWalkProb) := by
    have h1 : Integrable (fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦ (q.1.1 : ℝ) / lam)
        (((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod planarWalkProb) :=
      ((integrable_nnrealExp_div lam).comp_fst equiprobBoolProb).comp_fst planarWalkProb
    have hm2 : Measurable fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦ G₂ q.1.1 q.1.2 q.2 :=
      ((measurable_canonicalPlanarStripExitTime_cond j₀
        (hfxm.comp (measurable_fst.comp measurable_fst))
        (hfym.comp (measurable_fst.comp measurable_fst))).untopD 0).coe_nnreal_real
    have h2 : Integrable (fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦ G₂ q.1.1 q.1.2 q.2)
        (((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod planarWalkProb) :=
      integrable_meanExitTime_kernel (G := G₂) hm2 (fun _ _ _ ↦ NNReal.coe_nonneg _) M
        fun u b ↦ by
          have hy_eq : fy u = y := by rcases hj with rfl | rfl <;> simp [fy]
          dsimp only [G₂]; rw [hy_eq]; exact hunif _ _ y hy
    exact h1.add h2
  have hshift_fin : ∀ᵐ z ∂planarWalkProb,
      canonicalPlanarStripExitTime L c lam
        (fx (z.1 0)) (fy (z.1 0)) (j₀ + if z.2 0 then 1 else 3) (planarWalkShift z) < ⊤ := by
    have hae_fin : ∀ᵐ q ∂(((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod
        planarWalkProb),
        canonicalPlanarStripExitTime L c lam
          (fx q.1.1) (fy q.1.1) (j₀ + if q.1.2 then 1 else 3) q.2 < ⊤ := by
      have hms_fin : MeasurableSet {q : (ℝ≥0 × Bool) × PlanarWalkSpace |
          canonicalPlanarStripExitTime L c lam
            (fx q.1.1) (fy q.1.1) (j₀ + if q.1.2 then 1 else 3) q.2 < ⊤} :=
        measurableSet_lt (measurable_canonicalPlanarStripExitTime_cond j₀
          (hfxm.comp (measurable_fst.comp measurable_fst))
          (hfym.comp (measurable_fst.comp measurable_fst))) measurable_const
      rw [Measure.ae_prod_iff_ae_ae hms_fin]
      refine Eventually.of_forall fun ⟨u, b⟩ ↦ ?_
      dsimp only
      have hy_eq : fy u = y := by rcases hj with rfl | rfl <;> simp [fy]
      rw [hy_eq]
      exact ae_canonicalPlanarStripExitTime_lt_top hL hc hlam (j₀ + if b then 1 else 3) (fx u) hy
    have hpre := measurePreserving_planarWalkSplit.quasiMeasurePreserving.ae hae_fin
    filter_upwards [hpre] with z hz
    have hs1 : (planarWalkSplit z).1.1 = z.1 0 := rfl
    have hs2 : (planarWalkSplit z).1.2 = z.2 0 := rfl
    have hs3 : (planarWalkSplit z).2 = planarWalkShift z := rfl
    rw [hs1, hs2, hs3] at hz
    exact hz
  have hae : (fun z : PlanarWalkSpace ↦
      (((canonicalPlanarStripExitTime L c lam 0 y j₀ z).untopD 0 : ℝ≥0) : ℝ)) =ᵐ[planarWalkProb]
      fun z ↦ G (z.1 0) (z.2 0) (planarWalkShift z) := by
    filter_upwards [ae_walk_interarrivals_pos_and_tendsto hlam, hshift_fin] with z ⟨_, htend⟩ hfin
    have hs₀_eq : (planarInterarrivals lam z.1 0 : ℝ) = ((z.1 0 : ℝ≥0) : ℝ) / lam := by
      simp [planarInterarrivals_apply, NNReal.coe_div, Real.coe_toNNReal _ hlam.le]
    have hstay : ∀ t : ℝ≥0, t ≤ planarInterarrivals lam z.1 0 →
        planarOrthoPos 0 y c lam j₀ t z ∈ horizontalStrip L := by
      intro t ht; rw [mem_horizontalStrip, planarOrthoPos_apply, planarPosOfSeq_of_le_head ht]
      rcases hj with rfl | rfl <;> simpa using hy
    have hfin' : canonicalPlanarStripExitTime L c lam
        (0 + c * (planarOrthoDir j₀).1 * (planarInterarrivals lam z.1 0 : ℝ))
        (y + c * (planarOrthoDir j₀).2 * (planarInterarrivals lam z.1 0 : ℝ))
        (j₀ + if z.2 0 then 1 else 3) (planarWalkShift z) < ⊤ := by
      rw [hs₀_eq]; exact hfin
    have hτ := (stripExit_untop_and_pos_of_stay htend hstay hfin').1
    dsimp only [G, G₂, fx, fy]
    rw [hτ, hs₀_eq]
  rw [planarStripMeanExitTime_apply, integral_congr_ae hae, integral_planarWalkProb_split hGint]
  have hinner (u : ℝ≥0) :
      ((∫ z', G u true z' ∂planarWalkProb + ∫ z', G u false z' ∂planarWalkProb) / 2) =
        (u : ℝ) / lam +
          (planarStripMeanExitTime L c lam 1 0 y + planarStripMeanExitTime L c lam 3 0 y) / 2 := by
    have : IsProbabilityMeasure planarWalkProb := inferInstance
    have hy_eq : fy u = y := by rcases hj with rfl | rfl <;> simp [fy]
    have hev (b : Bool) : ∫ z', G u b z' ∂planarWalkProb =
        (u : ℝ) / lam + planarStripMeanExitTime L c lam (j₀ + if b then 1 else 3) 0 y := by
      have hf : (fun z' ↦ G u b z') = fun z' ↦ (u : ℝ) / lam +
          (((canonicalPlanarStripExitTime L c lam (fx u) y
            (j₀ + if b then 1 else 3) z').untopD 0 : ℝ≥0) : ℝ) := by
        ext z'; dsimp only [G, G₂]; rw [hy_eq]
      rw [hf, integral_add (integrable_const _) (hunif _ _ y hy).1, integral_const,
        probReal_univ, one_smul, ← planarStripMeanExitTime_apply,
        planarStripMeanExitTime_independent_x L c lam _ (fx u) 0 y]
    rw [hev true, hev false]
    rcases hj with rfl | rfl
    · norm_num; ring
    · norm_num [add_comm]; ring
  simp_rw [hinner]
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  have hmean : ∫ u : ℝ≥0, (u : ℝ) / lam ∂TauCeti.Probability.nnrealExpMeasure 1 = 1 / lam := by
    have hφ : Topology.IsClosedEmbedding (fun u : ℝ≥0 ↦ (u : ℝ) / lam) := by
      have hdiv : Topology.IsClosedEmbedding (fun x : ℝ ↦ x * lam⁻¹) :=
        (Homeomorph.mulRight₀ lam⁻¹ (inv_ne_zero hlam.ne')).isClosedEmbedding
      have hdiv' : Topology.IsClosedEmbedding (fun x : ℝ ↦ x / lam) := by
        simpa only [div_eq_mul_inv] using hdiv
      exact hdiv'.comp isClosed_Ici.isClosedEmbedding_subtypeVal
    rw [← hφ.integral_map (fun x : ℝ ↦ x), (hasLaw_nnrealExp_div hlam).map_eq,
      TauCeti.Probability.integral_id_expMeasure hlam, one_div]
  rw [integral_add (integrable_nnrealExp_div lam) (integrable_const _), hmean, integral_const,
    probReal_univ, one_smul]
  ring

/-- Algebraic relation `h₀(x, y) = (h₁(x, y) + h₃(x, y)) / 2 + 1 / λ` (`\label{bivhjdsysalg}`). -/
theorem planarStripMeanExitTime_zero_eq {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripMeanExitTime L c lam 0 x y =
      (planarStripMeanExitTime L c lam 1 x y + planarStripMeanExitTime L c lam 3 x y) / 2 +
        1 / lam := by
  rw [planarStripMeanExitTime_independent_x L c lam 0 x 0 y,
    planarStripMeanExitTime_independent_x L c lam 1 x 0 y,
    planarStripMeanExitTime_independent_x L c lam 3 x 0 y]
  exact planarStripMeanExitTime_horiz_eq hL hc hlam (Or.inl rfl) hy

/-- Algebraic relation `h₂(x, y) = (h₁(x, y) + h₃(x, y)) / 2 + 1 / λ` (`\label{bivhjdsysalg}`). -/
theorem planarStripMeanExitTime_two_eq {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripMeanExitTime L c lam 2 x y =
      (planarStripMeanExitTime L c lam 1 x y + planarStripMeanExitTime L c lam 3 x y) / 2 +
        1 / lam := by
  rw [planarStripMeanExitTime_independent_x L c lam 2 x 0 y,
    planarStripMeanExitTime_independent_x L c lam 1 x 0 y,
    planarStripMeanExitTime_independent_x L c lam 3 x 0 y]
  exact planarStripMeanExitTime_horiz_eq hL hc hlam (Or.inr rfl) hy

private lemma planarStripMeanExitTime_one_eq_integral {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripMeanExitTime L c lam 1 0 y =
      ∫ w in y..L, ((lam / c) * Real.exp (-(lam / c) * (w - y))) *
        ((planarStripMeanExitTime L c lam 1 0 w + planarStripMeanExitTime L c lam 3 0 w) / 2 +
          2 / lam) := by
  obtain ⟨M, hM_nn, hunif⟩ := integrable_canonicalPlanarStripExitTime_and_uniform_bound hL hc hlam
  let T : ℝ := (L - y) / c
  have hT : 0 ≤ T := div_nonneg (sub_nonneg.mpr hy.2) hc.le
  let fy : ℝ≥0 → ℝ := fun u ↦ y + c * ((u : ℝ) / lam)
  have hfym : Measurable fy := by fun_prop
  have hfy_mem (u : ℝ≥0) (hu : (u : ℝ) / lam ≤ T) : fy u ∈ Set.Icc 0 L :=
    ⟨by have := hy.1; dsimp only [fy]; positivity,
      by dsimp only [fy]; linarith [(le_div_iff₀' hc).mp hu]⟩
  let G := truncExitKernel L c lam T 1 fy
  have hGint : Integrable (fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦ G q.1.1 q.1.2 q.2)
      (((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod planarWalkProb) :=
    integrable_truncExitKernel hlam hT hM_nn 1 hfym hunif hfy_mem
  have hshift_fin := ae_shift_stripExitTime_lt_top_of_trunc hL hc hlam 1 hfym hfy_mem
  have hae : (fun z : PlanarWalkSpace ↦
      (((canonicalPlanarStripExitTime L c lam 0 y 1 z).untopD 0 : ℝ≥0) : ℝ)) =ᵐ[planarWalkProb]
      fun z ↦ G (z.1 0) (z.2 0) (planarWalkShift z) := by
    filter_upwards [ae_walk_interarrivals_pos_and_tendsto hlam, hshift_fin] with z ⟨_, htend⟩ hfin
    by_cases hu : ((z.1 0 : ℝ≥0) : ℝ) / lam ≤ T
    · have hs₀_eq : (planarInterarrivals lam z.1 0 : ℝ) = ((z.1 0 : ℝ≥0) : ℝ) / lam := by
        simp [planarInterarrivals_apply, NNReal.coe_div, Real.coe_toNNReal _ hlam.le]
      have hstay : ∀ t : ℝ≥0, t ≤ planarInterarrivals lam z.1 0 →
          planarOrthoPos 0 y c lam 1 t z ∈ horizontalStrip L := by
        intro t ht; rw [mem_horizontalStrip, planarOrthoPos_apply, planarPosOfSeq_of_le_head ht,
          planarOrthoDir_one]
        have ht_le : (t : ℝ) ≤ T := (NNReal.coe_le_coe.mpr ht).trans (hs₀_eq ▸ hu)
        dsimp only; simp only [mul_one]
        exact ⟨by have := hy.1; positivity, by linarith [(le_div_iff₀' hc).mp ht_le]⟩
      have hx_eq : 0 + c * (planarOrthoDir 1).1 * (planarInterarrivals lam z.1 0 : ℝ) = 0 := by
        simp [planarOrthoDir_one]
      have hy_eq : y + c * (planarOrthoDir 1).2 * (planarInterarrivals lam z.1 0 : ℝ) =
          fy (z.1 0) := by
        rw [hs₀_eq]; simp [fy, planarOrthoDir_one]
      have hfin' : canonicalPlanarStripExitTime L c lam
          (0 + c * (planarOrthoDir 1).1 * (planarInterarrivals lam z.1 0 : ℝ))
          (y + c * (planarOrthoDir 1).2 * (planarInterarrivals lam z.1 0 : ℝ))
          (1 + if z.2 0 then 1 else 3) (planarWalkShift z) < ⊤ := by
        rw [hx_eq, hy_eq]; exact hfin hu
      have hτ := (stripExit_untop_and_pos_of_stay htend hstay hfin').1
      simp only [G, truncExitKernel, hu, ↓reduceIte]
      rw [hτ, hx_eq, hy_eq, hs₀_eq]
    · push Not at hu
      have hhead : Real.toNNReal T < planarInterarrivals lam z.1 0 := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hT, planarInterarrivals_apply,
          NNReal.coe_div, Real.coe_toNNReal _ hlam.le]
        exact hu
      have hτ := (stripExitPos_eq_of_direct_up (x := 0) hc hy.1 hy.2 hhead).1
      dsimp only [G, truncExitKernel]
      rw [ite_eq_right (not_le.mpr hu), hτ, WithTop.untopD_coe]
      exact Real.coe_toNNReal _ hT
  rw [planarStripMeanExitTime_apply, integral_congr_ae hae, integral_planarWalkProb_split hGint]
  let g : ℝ → ℝ := fun s ↦
    (planarStripMeanExitTime L c lam 1 0 (y + c * s) +
      planarStripMeanExitTime L c lam 3 0 (y + c * s)) / 2 + 1 / lam
  have hinner (u : ℝ≥0) :
      ((∫ z', G u true z' ∂planarWalkProb + ∫ z', G u false z' ∂planarWalkProb) / 2) =
        if (u : ℝ) / lam ≤ T then (u : ℝ) / lam + g ((u : ℝ) / lam) else T := by
    have : IsProbabilityMeasure planarWalkProb := inferInstance
    by_cases hu : (u : ℝ) / lam ≤ T
    · have hyu := hfy_mem u hu
      have hev (b : Bool) : ∫ z', G u b z' ∂planarWalkProb =
          (u : ℝ) / lam + planarStripMeanExitTime L c lam (1 + if b then 1 else 3) 0 (fy u) := by
        have hf : (fun z' ↦ G u b z') = fun z' ↦ (u : ℝ) / lam +
            (((canonicalPlanarStripExitTime L c lam 0 (fy u)
              (1 + if b then 1 else 3) z').untopD 0 : ℝ≥0) : ℝ) := by
          ext z'; simp only [G, truncExitKernel, hu, ↓reduceIte]
        rw [hf, integral_add (integrable_const _) (hunif _ _ _ hyu).1, integral_const,
          probReal_univ, one_smul, ← planarStripMeanExitTime_apply]
      simp only [hu, ↓reduceIte, g]
      rw [hev true, hev false]
      have h0 := planarStripMeanExitTime_zero_eq hL hc hlam 0 hyu
      have h2 := planarStripMeanExitTime_two_eq hL hc hlam 0 hyu
      have h13 : (1 : Fin 4) + (if true then 1 else 3) = 2 := by decide
      have h10 : (1 : Fin 4) + (if false then 1 else 3) = 0 := by decide
      rw [h13, h10, h2, h0]; dsimp only [fy]; ring
    · have hev (b : Bool) : ∫ z', G u b z' ∂planarWalkProb = T := by
        have hf : (fun z' ↦ G u b z') = fun _ ↦ T := by
          ext z'; dsimp only [G, truncExitKernel]; exact ite_eq_right hu
        rw [hf, integral_const, probReal_univ, one_smul]
      rw [hev true, hev false, ite_eq_right hu]; ring
  simp_rw [hinner]
  have hgm : Measurable g :=
    ((((measurable_planarStripMeanExitTime_y L c lam 1 0).comp (by fun_prop)).add
      ((measurable_planarStripMeanExitTime_y L c lam 3 0).comp (by fun_prop))).div_const 2).add
      measurable_const
  rw [integral_nnrealExp_div_trunc_eq hlam hT g hgm (M + 1 / lam) (fun s hs ↦ by
    have hys : y + c * s ∈ Set.Icc 0 L :=
      ⟨by have := hy.1; have := hs.1; positivity, by linarith [(le_div_iff₀' hc).mp hs.2]⟩
    dsimp only [g]
    rw [abs_of_nonneg (by
      have h1 := planarStripMeanExitTime_nonneg L c lam 1 0 (y + c * s)
      have h3 := planarStripMeanExitTime_nonneg L c lam 3 0 (y + c * s)
      linarith [show 0 ≤ 1 / lam by positivity])]
    have h1b := (hunif 1 0 (y + c * s) hys).2
    have h3b := (hunif 3 0 (y + c * s) hys).2
    rw [← planarStripMeanExitTime_apply] at h1b h3b
    linarith)]
  have hadd2 : ∀ s : ℝ, g s + 1 / lam =
      (planarStripMeanExitTime L c lam 1 0 (y + c * s) +
        planarStripMeanExitTime L c lam 3 0 (y + c * s)) / 2 + 2 / lam := by
    intro s; dsimp only [g]; ring
  simp_rw [hadd2]; dsimp only [T]
  exact integral_exp_shift_up hc (fun w ↦
    (planarStripMeanExitTime L c lam 1 0 w + planarStripMeanExitTime L c lam 3 0 w) / 2 + 2 / lam)

private lemma planarStripMeanExitTime_three_eq_integral {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripMeanExitTime L c lam 3 0 y =
      0 * Real.exp (-(lam / c) * y) +
        ∫ w in (0 : ℝ)..y, ((lam / c) * Real.exp (-(lam / c) * (y - w))) *
          ((planarStripMeanExitTime L c lam 1 0 w + planarStripMeanExitTime L c lam 3 0 w) / 2 +
            2 / lam) := by
  obtain ⟨M, hM_nn, hunif⟩ := integrable_canonicalPlanarStripExitTime_and_uniform_bound hL hc hlam
  let T : ℝ := y / c
  have hT : 0 ≤ T := div_nonneg hy.1 hc.le
  let fy : ℝ≥0 → ℝ := fun u ↦ y - c * ((u : ℝ) / lam)
  have hfym : Measurable fy := by fun_prop
  have hfy_mem (u : ℝ≥0) (hu : (u : ℝ) / lam ≤ T) : fy u ∈ Set.Icc 0 L := by
    have : 0 ≤ c * ((u : ℝ) / lam) := by positivity
    exact ⟨by dsimp only [fy]; linarith [(le_div_iff₀' hc).mp hu],
      by dsimp only [fy]; linarith [hy.2]⟩
  let G := truncExitKernel L c lam T 3 fy
  have hGint : Integrable (fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦ G q.1.1 q.1.2 q.2)
      (((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod planarWalkProb) :=
    integrable_truncExitKernel hlam hT hM_nn 3 hfym hunif hfy_mem
  have hshift_fin := ae_shift_stripExitTime_lt_top_of_trunc hL hc hlam 3 hfym hfy_mem
  have hae : (fun z : PlanarWalkSpace ↦
      (((canonicalPlanarStripExitTime L c lam 0 y 3 z).untopD 0 : ℝ≥0) : ℝ)) =ᵐ[planarWalkProb]
      fun z ↦ G (z.1 0) (z.2 0) (planarWalkShift z) := by
    filter_upwards [ae_walk_interarrivals_pos_and_tendsto hlam, hshift_fin] with
      z ⟨hpos, htend⟩ hfin
    by_cases hu : ((z.1 0 : ℝ≥0) : ℝ) / lam ≤ T
    · have hs₀_eq : (planarInterarrivals lam z.1 0 : ℝ) = ((z.1 0 : ℝ≥0) : ℝ) / lam := by
        simp [planarInterarrivals_apply, NNReal.coe_div, Real.coe_toNNReal _ hlam.le]
      have hstay : ∀ t : ℝ≥0, t ≤ planarInterarrivals lam z.1 0 →
          planarOrthoPos 0 y c lam 3 t z ∈ horizontalStrip L := by
        intro t ht; rw [mem_horizontalStrip, planarOrthoPos_apply, planarPosOfSeq_of_le_head ht,
          planarOrthoDir_three]
        have ht_le : (t : ℝ) ≤ T := (NNReal.coe_le_coe.mpr ht).trans (hs₀_eq ▸ hu)
        dsimp only; simp only [mul_neg, mul_one]
        exact ⟨by linarith [(le_div_iff₀' hc).mp ht_le],
          by have := hy.2; linarith [mul_nonneg hc.le (NNReal.coe_nonneg t)]⟩
      have hx_eq : 0 + c * (planarOrthoDir 3).1 * (planarInterarrivals lam z.1 0 : ℝ) = 0 := by
        simp [planarOrthoDir_three]
      have hy_eq : y + c * (planarOrthoDir 3).2 * (planarInterarrivals lam z.1 0 : ℝ) =
          fy (z.1 0) := by
        rw [hs₀_eq]; simp [fy, planarOrthoDir_three]; ring
      have hfin' : canonicalPlanarStripExitTime L c lam
          (0 + c * (planarOrthoDir 3).1 * (planarInterarrivals lam z.1 0 : ℝ))
          (y + c * (planarOrthoDir 3).2 * (planarInterarrivals lam z.1 0 : ℝ))
          (3 + if z.2 0 then 1 else 3) (planarWalkShift z) < ⊤ := by
        rw [hx_eq, hy_eq]; exact hfin hu
      have hτ := (stripExit_untop_and_pos_of_stay htend hstay hfin').1
      simp only [G, truncExitKernel, hu, ↓reduceIte]
      rw [hτ, hx_eq, hy_eq, hs₀_eq]
    · push Not at hu
      rcases hy.1.eq_or_lt with rfl | hy0_pos
      · have hτ := (stripExitPos_eq_of_direct_down_zero (L := L) (x := 0) hc (hpos 0)).1
        dsimp only [G, truncExitKernel]
        rw [ite_eq_right (not_le.mpr hu), hτ, ← WithTop.coe_zero, WithTop.untopD_coe,
          NNReal.coe_zero]
        dsimp only [T]; ring
      · have hhead : Real.toNNReal T < planarInterarrivals lam z.1 0 := by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hT, planarInterarrivals_apply,
            NNReal.coe_div, Real.coe_toNNReal _ hlam.le]
          exact hu
        have hτ := (stripExitPos_eq_of_direct_down (x := 0) hc hy0_pos hy.2 hhead).1
        dsimp only [G, truncExitKernel]
        rw [ite_eq_right (not_le.mpr hu), hτ, WithTop.untopD_coe]
        exact Real.coe_toNNReal _ hT
  rw [planarStripMeanExitTime_apply, integral_congr_ae hae, integral_planarWalkProb_split hGint]
  let g : ℝ → ℝ := fun s ↦
    (planarStripMeanExitTime L c lam 1 0 (y - c * s) +
      planarStripMeanExitTime L c lam 3 0 (y - c * s)) / 2 + 1 / lam
  have hinner (u : ℝ≥0) :
      ((∫ z', G u true z' ∂planarWalkProb + ∫ z', G u false z' ∂planarWalkProb) / 2) =
        if (u : ℝ) / lam ≤ T then (u : ℝ) / lam + g ((u : ℝ) / lam) else T := by
    have : IsProbabilityMeasure planarWalkProb := inferInstance
    by_cases hu : (u : ℝ) / lam ≤ T
    · have hyu := hfy_mem u hu
      have hev (b : Bool) : ∫ z', G u b z' ∂planarWalkProb =
          (u : ℝ) / lam + planarStripMeanExitTime L c lam (3 + if b then 1 else 3) 0 (fy u) := by
        have hf : (fun z' ↦ G u b z') = fun z' ↦ (u : ℝ) / lam +
            (((canonicalPlanarStripExitTime L c lam 0 (fy u)
              (3 + if b then 1 else 3) z').untopD 0 : ℝ≥0) : ℝ) := by
          ext z'; simp only [G, truncExitKernel, hu, ↓reduceIte]
        rw [hf, integral_add (integrable_const _) (hunif _ _ _ hyu).1, integral_const,
          probReal_univ, one_smul, ← planarStripMeanExitTime_apply]
      simp only [hu, ↓reduceIte, g]
      rw [hev true, hev false]
      have h0 := planarStripMeanExitTime_zero_eq hL hc hlam 0 hyu
      have h2 := planarStripMeanExitTime_two_eq hL hc hlam 0 hyu
      have h30 : (3 : Fin 4) + (if true then 1 else 3) = 0 := by decide
      have h32 : (3 : Fin 4) + (if false then 1 else 3) = 2 := by decide
      rw [h30, h32, h0, h2]; dsimp only [fy]; ring
    · have hev (b : Bool) : ∫ z', G u b z' ∂planarWalkProb = T := by
        have hf : (fun z' ↦ G u b z') = fun _ ↦ T := by
          ext z'; dsimp only [G, truncExitKernel]; exact ite_eq_right hu
        rw [hf, integral_const, probReal_univ, one_smul]
      rw [hev true, hev false, ite_eq_right hu]; ring
  simp_rw [hinner]
  have hgm : Measurable g :=
    ((((measurable_planarStripMeanExitTime_y L c lam 1 0).comp (by fun_prop)).add
      ((measurable_planarStripMeanExitTime_y L c lam 3 0).comp (by fun_prop))).div_const 2).add
      measurable_const
  rw [integral_nnrealExp_div_trunc_eq hlam hT g hgm (M + 1 / lam) (fun s hs ↦ by
    have hys : y - c * s ∈ Set.Icc 0 L := by
      have : 0 ≤ c * s := by have := hs.1; positivity
      exact ⟨by linarith [(le_div_iff₀' hc).mp hs.2], by linarith [hy.2]⟩
    dsimp only [g]
    rw [abs_of_nonneg (by
      have h1 := planarStripMeanExitTime_nonneg L c lam 1 0 (y - c * s)
      have h3 := planarStripMeanExitTime_nonneg L c lam 3 0 (y - c * s)
      linarith [show 0 ≤ 1 / lam by positivity])]
    have h1b := (hunif 1 0 (y - c * s) hys).2
    have h3b := (hunif 3 0 (y - c * s) hys).2
    rw [← planarStripMeanExitTime_apply] at h1b h3b
    linarith)]
  have hadd2 : ∀ s : ℝ, g s + 1 / lam =
      (planarStripMeanExitTime L c lam 1 0 (y - c * s) +
        planarStripMeanExitTime L c lam 3 0 (y - c * s)) / 2 + 2 / lam := by
    intro s; dsimp only [g]; ring
  simp_rw [hadd2]; dsimp only [T]
  rw [integral_exp_shift_down hc (fun w ↦
    (planarStripMeanExitTime L c lam 1 0 w + planarStripMeanExitTime L c lam 3 0 w) / 2 + 2 / lam),
    zero_mul, zero_add]

private lemma planarStripMeanExitTime_volterra_continuous {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) :
    ContinuousOn (fun v ↦ planarStripMeanExitTime L c lam 1 0 v) (Set.Icc 0 L) ∧
      ContinuousOn (fun v ↦ planarStripMeanExitTime L c lam 3 0 v) (Set.Icc 0 L) := by
  obtain ⟨M, _, hunif⟩ := integrable_canonicalPlanarStripExitTime_and_uniform_bound hL hc hlam
  exact continuousOn_coupled_volterra_system (L := L) (k := lam / c) (a := 0) (b := 2 / lam)
    (B := M) (measurable_planarStripMeanExitTime_y L c lam 1 0)
    (measurable_planarStripMeanExitTime_y L c lam 3 0)
    (fun v hv ↦ by
      rw [abs_of_nonneg (planarStripMeanExitTime_nonneg _ _ _ _ _ _)]
      exact (hunif 1 0 v hv).2)
    (fun v hv ↦ by
      rw [abs_of_nonneg (planarStripMeanExitTime_nonneg _ _ _ _ _ _)]
      exact (hunif 3 0 v hv).2)
    (fun v hv ↦ planarStripMeanExitTime_one_eq_integral hL hc hlam hv)
    (fun v hv ↦ planarStripMeanExitTime_three_eq_integral hL hc hlam hv)

private lemma planarStripMeanExitTime_volterra_deriv {L c lam y : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (hy : y ∈ Set.Ioo 0 L) :
    HasDerivAt (fun y' : ℝ ↦ planarStripMeanExitTime L c lam 1 0 y')
        ((lam / c) * (planarStripMeanExitTime L c lam 1 0 y -
          planarStripMeanExitTime L c lam 3 0 y) / 2 - (lam / c) * (2 / lam)) y ∧
      HasDerivAt (fun y' : ℝ ↦ planarStripMeanExitTime L c lam 3 0 y')
        ((lam / c) * (planarStripMeanExitTime L c lam 1 0 y -
          planarStripMeanExitTime L c lam 3 0 y) / 2 + (lam / c) * (2 / lam)) y := by
  obtain ⟨M, _, hunif⟩ := integrable_canonicalPlanarStripExitTime_and_uniform_bound hL hc hlam
  exact hasDerivAt_coupled_volterra_system (L := L) (k := lam / c) (a := 0) (b := 2 / lam)
    (B := M) hy (measurable_planarStripMeanExitTime_y L c lam 1 0)
    (measurable_planarStripMeanExitTime_y L c lam 3 0)
    (fun v hv ↦ by
      rw [abs_of_nonneg (planarStripMeanExitTime_nonneg _ _ _ _ _ _)]
      exact (hunif 1 0 v hv).2)
    (fun v hv ↦ by
      rw [abs_of_nonneg (planarStripMeanExitTime_nonneg _ _ _ _ _ _)]
      exact (hunif 3 0 v hv).2)
    (fun v hv ↦ planarStripMeanExitTime_one_eq_integral hL hc hlam hv)
    (fun v hv ↦ planarStripMeanExitTime_three_eq_integral hL hc hlam hv)

/-- First equation of the reduced ODE system (`\label{bivhjdsysredu}`, L694) for the mean strip
exit time: `∂_y h₁(x, y) = (λ / (2 c)) * (h₁(x, y) - h₃(x, y)) - 2 / c`. -/
theorem hasDerivAt_planarStripMeanExitTime_one {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) :
    HasDerivAt (fun y' : ℝ ↦ planarStripMeanExitTime L c lam 1 x y')
      ((lam / (2 * c)) * (planarStripMeanExitTime L c lam 1 x y -
        planarStripMeanExitTime L c lam 3 x y) - 2 / c) y := by
  have hfun (j₀ : Fin 4) : (fun y' : ℝ ↦ planarStripMeanExitTime L c lam j₀ x y') =
      fun y' : ℝ ↦ planarStripMeanExitTime L c lam j₀ 0 y' :=
    funext fun y' ↦ planarStripMeanExitTime_independent_x L c lam j₀ x 0 y'
  rw [hfun 1, planarStripMeanExitTime_independent_x L c lam 1 x 0 y,
    planarStripMeanExitTime_independent_x L c lam 3 x 0 y]
  refine (planarStripMeanExitTime_volterra_deriv hL hc hlam hy).1.congr_deriv ?_
  field_simp [hc.ne', hlam.ne']

/-- Second equation of the reduced ODE system (`\label{bivhjdsysredu}`, L695) for the mean strip
exit time: `∂_y h₃(x, y) = (λ / (2 c)) * (h₁(x, y) - h₃(x, y)) + 2 / c`. -/
theorem hasDerivAt_planarStripMeanExitTime_three {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) :
    HasDerivAt (fun y' : ℝ ↦ planarStripMeanExitTime L c lam 3 x y')
      ((lam / (2 * c)) * (planarStripMeanExitTime L c lam 1 x y -
        planarStripMeanExitTime L c lam 3 x y) + 2 / c) y := by
  have hfun (j₀ : Fin 4) : (fun y' : ℝ ↦ planarStripMeanExitTime L c lam j₀ x y') =
      fun y' : ℝ ↦ planarStripMeanExitTime L c lam j₀ 0 y' :=
    funext fun y' ↦ planarStripMeanExitTime_independent_x L c lam j₀ x 0 y'
  rw [hfun 3, planarStripMeanExitTime_independent_x L c lam 1 x 0 y,
    planarStripMeanExitTime_independent_x L c lam 3 x 0 y]
  refine (planarStripMeanExitTime_volterra_deriv hL hc hlam hy).2.congr_deriv ?_
  field_simp [hc.ne', hlam.ne']

private lemma planarStripMeanExitTime_one_and_three {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripMeanExitTime L c lam 1 x y = lam * y * (L - y) / c ^ 2 + 2 * (L - y) / c ∧
      planarStripMeanExitTime L c lam 3 x y = lam * y * (L - y) / c ^ 2 + 2 * y / c := by
  let f₁ : ℝ → ℝ := fun y' ↦ planarStripMeanExitTime L c lam 1 x y'
  let f₃ : ℝ → ℝ := fun y' ↦ planarStripMeanExitTime L c lam 3 x y'
  let g₁ : ℝ → ℝ := fun y' ↦ lam * y' * (L - y') / c ^ 2 + 2 * (L - y') / c
  let g₃ : ℝ → ℝ := fun y' ↦ lam * y' * (L - y') / c ^ 2 + 2 * y' / c
  obtain ⟨hf₁c0, hf₃c0⟩ := planarStripMeanExitTime_volterra_continuous hL hc hlam
  have hf₁c : ContinuousOn f₁ (Set.Icc 0 L) :=
    hf₁c0.congr fun v _ ↦ planarStripMeanExitTime_independent_x L c lam 1 x 0 v
  have hf₃c : ContinuousOn f₃ (Set.Icc 0 L) :=
    hf₃c0.congr fun v _ ↦ planarStripMeanExitTime_independent_x L c lam 3 x 0 v
  have hg₁c : ContinuousOn g₁ (Set.Icc 0 L) := by fun_prop
  have hg₃c : ContinuousOn g₃ (Set.Icc 0 L) := by fun_prop
  have hquad (u : ℝ) : HasDerivAt (fun t : ℝ ↦ lam * t * (L - t) / c ^ 2)
      (lam * (L - 2 * u) / c ^ 2) u := by
    have hLsub : HasDerivAt (fun t : ℝ ↦ L - t) (-1) u := (hasDerivAt_id u).const_sub L
    have hlt : HasDerivAt (fun t : ℝ ↦ lam * t) lam u := by
      simpa using (hasDerivAt_id u).const_mul lam
    have hmul : HasDerivAt (fun t : ℝ ↦ (lam * t) * (L - t))
        (lam * (L - u) + (lam * u) * (-1)) u := hlt.mul hLsub
    convert hmul.div_const (c ^ 2) using 1; ring
  have hdg₁ (u : ℝ) (_ : u ∈ Set.Ioo 0 L) :
      HasDerivAt g₁ ((lam / (2 * c)) * (g₁ u - g₃ u) - 2 / c) u := by
    have hLsub : HasDerivAt (fun t : ℝ ↦ L - t) (-1) u := (hasDerivAt_id u).const_sub L
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * (L - t) / c) (-2 / c) u := by
      convert (hLsub.const_mul 2).div_const c using 1; ring
    convert (hquad u).add hlin using 1; dsimp only [g₁, g₃]; field_simp [hc.ne']; ring
  have hdg₃ (u : ℝ) (_ : u ∈ Set.Ioo 0 L) :
      HasDerivAt g₃ ((lam / (2 * c)) * (g₁ u - g₃ u) + 2 / c) u := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t / c) (2 / c) u := by
      simpa using ((hasDerivAt_id u).const_mul 2).div_const c
    convert (hquad u).add hlin using 1; dsimp only [g₁, g₃]; field_simp [hc.ne']; ring
  exact eqOn_Icc_of_coupled_ode_bvp hL (by positivity) hf₁c hf₃c hg₁c hg₃c
    (by dsimp only [f₁, g₁]; rw [planarStripMeanExitTime_one_upper hL hc hlam x]; simp)
    (by dsimp only [f₃, g₃]; rw [planarStripMeanExitTime_three_lower hc hlam x]; simp)
    (fun u hu ↦ hasDerivAt_planarStripMeanExitTime_one hL hc hlam x hu)
    hdg₁
    (fun u hu ↦ hasDerivAt_planarStripMeanExitTime_three hL hc hlam x hu)
    hdg₃ y hy

/-- Exact conditional mean strip exit time `h₁(x, y) = λ y (L - y) / c² + 2 (L - y) / c` for
initial upward direction `d₁` (`Theorem 7`, `\label{got1bbb}`). -/
theorem planarStripMeanExitTime_one {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripMeanExitTime L c lam 1 x y = lam * y * (L - y) / c ^ 2 + 2 * (L - y) / c :=
  (planarStripMeanExitTime_one_and_three hL hc hlam x hy).1

/-- Exact conditional mean strip exit time `h₃(x, y) = λ y (L - y) / c² + 2 y / c` for initial
downward direction `d₃` (`Theorem 7`, `\label{got2bbb}`). -/
theorem planarStripMeanExitTime_three {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripMeanExitTime L c lam 3 x y = lam * y * (L - y) / c ^ 2 + 2 * y / c :=
  (planarStripMeanExitTime_one_and_three hL hc hlam x hy).2

/-- Exact conditional mean strip exit time `h₀(x, y) = λ y (L - y) / c² + (λ L + c) / (λ c)` for
initial rightward direction `d₀` (`Theorem 7`, `\label{got3bbb}`). -/
theorem planarStripMeanExitTime_zero {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripMeanExitTime L c lam 0 x y =
      lam * y * (L - y) / c ^ 2 + (lam * L + c) / (lam * c) := by
  rw [planarStripMeanExitTime_zero_eq hL hc hlam x hy,
    planarStripMeanExitTime_one hL hc hlam x hy, planarStripMeanExitTime_three hL hc hlam x hy]
  field_simp [hc.ne', hlam.ne']; ring

/-- Exact conditional mean strip exit time `h₂(x, y) = λ y (L - y) / c² + (λ L + c) / (λ c)` for
initial leftward direction `d₂` (`Theorem 7`, `\label{got3bbb}`). -/
theorem planarStripMeanExitTime_two {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripMeanExitTime L c lam 2 x y =
      lam * y * (L - y) / c ^ 2 + (lam * L + c) / (lam * c) := by
  rw [planarStripMeanExitTime_two_eq hL hc hlam x hy,
    planarStripMeanExitTime_one hL hc hlam x hy, planarStripMeanExitTime_three hL hc hlam x hy]
  field_simp [hc.ne', hlam.ne']; ring

/-- Exact unconditional mean strip exit time `h(x, y) = λ y (L - y) / c² + (2 λ L + c) / (2 λ c)`
from `horizontalStrip L` (`Theorem 7`, `\label{got4bbb}`, `\label{introdu:h}`). -/
theorem planarStripMeanExitTimeUncond_eq {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripMeanExitTimeUncond L c lam x y =
      lam * y * (L - y) / c ^ 2 + (2 * lam * L + c) / (2 * lam * c) := by
  rw [planarStripMeanExitTimeUncond_apply, planarStripMeanExitTime_zero hL hc hlam x hy,
    planarStripMeanExitTime_one hL hc hlam x hy, planarStripMeanExitTime_two hL hc hlam x hy,
    planarStripMeanExitTime_three hL hc hlam x hy]
  field_simp [hc.ne', hlam.ne']; ring

/-- Closed-form conditional mean strip exit time for any `IsPlanarOrthogonalProcess` starting in
direction `d₁` (`Theorem 7`, `\label{got1bbb}`). -/
theorem IsPlanarOrthogonalProcess.integral_strip_exitTime_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 4} {N : ℝ≥0 → Ω → ℕ}
    {x y c lam L : ℝ} (h : IsPlanarOrthogonalProcess P X Y D N x y 1 c lam)
    (hL : 0 < L) (hy : y ∈ Set.Icc 0 L) :
    ∫ ω, (((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
      (horizontalStrip L) ω).untopD 0 : ℝ≥0) : ℝ) ∂P =
      lam * y * (L - y) / c ^ 2 + 2 * (L - y) / c :=
  (h.integral_strip_exitTime_eq L).trans (planarStripMeanExitTime_one hL h.2.1 h.2.2.1 x hy)

/-- Closed-form conditional mean strip exit time for any `IsPlanarOrthogonalProcess` starting in
direction `d₃` (`Theorem 7`, `\label{got2bbb}`). -/
theorem IsPlanarOrthogonalProcess.integral_strip_exitTime_eq_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 4} {N : ℝ≥0 → Ω → ℕ}
    {x y c lam L : ℝ} (h : IsPlanarOrthogonalProcess P X Y D N x y 3 c lam)
    (hL : 0 < L) (hy : y ∈ Set.Icc 0 L) :
    ∫ ω, (((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
      (horizontalStrip L) ω).untopD 0 : ℝ≥0) : ℝ) ∂P =
      lam * y * (L - y) / c ^ 2 + 2 * y / c :=
  (h.integral_strip_exitTime_eq L).trans (planarStripMeanExitTime_three hL h.2.1 h.2.2.1 x hy)

/-- Closed-form conditional mean strip exit time for any `IsPlanarOrthogonalProcess` starting in
direction `d₀` (`Theorem 7`, `\label{got3bbb}`). -/
theorem IsPlanarOrthogonalProcess.integral_strip_exitTime_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 4} {N : ℝ≥0 → Ω → ℕ}
    {x y c lam L : ℝ} (h : IsPlanarOrthogonalProcess P X Y D N x y 0 c lam)
    (hL : 0 < L) (hy : y ∈ Set.Icc 0 L) :
    ∫ ω, (((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
      (horizontalStrip L) ω).untopD 0 : ℝ≥0) : ℝ) ∂P =
      lam * y * (L - y) / c ^ 2 + (lam * L + c) / (lam * c) :=
  (h.integral_strip_exitTime_eq L).trans (planarStripMeanExitTime_zero hL h.2.1 h.2.2.1 x hy)

/-- Closed-form conditional mean strip exit time for any `IsPlanarOrthogonalProcess` starting in
direction `d₂` (`Theorem 7`, `\label{got3bbb}`). -/
theorem IsPlanarOrthogonalProcess.integral_strip_exitTime_eq_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 4} {N : ℝ≥0 → Ω → ℕ}
    {x y c lam L : ℝ} (h : IsPlanarOrthogonalProcess P X Y D N x y 2 c lam)
    (hL : 0 < L) (hy : y ∈ Set.Icc 0 L) :
    ∫ ω, (((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
      (horizontalStrip L) ω).untopD 0 : ℝ≥0) : ℝ) ∂P =
      lam * y * (L - y) / c ^ 2 + (lam * L + c) / (lam * c) :=
  (h.integral_strip_exitTime_eq L).trans (planarStripMeanExitTime_two hL h.2.1 h.2.2.1 x hy)

/-- Closed-form unconditional mean strip exit time under `uncondPlanarProb`
(`Theorem 7`, `\label{got4bbb}`, `\label{introdu:h}`). -/
theorem integral_uncondPlanar_strip_exitTime_eq_closed {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    ∫ q, (((canonicalUncondPlanarStripExitTime L c lam x y q).untopD 0 : ℝ≥0) : ℝ)
      ∂uncondPlanarProb = lam * y * (L - y) / c ^ 2 + (2 * lam * L + c) / (2 * lam * c) :=
  (integral_uncondPlanar_strip_exitTime_eq L c lam x y fun j₀ ↦
    integrable_canonicalPlanarStripExitTime hL hc hlam j₀ x hy).trans
    (planarStripMeanExitTimeUncond_eq hL hc hlam x hy)

end PlanarStripMeanExitTimeTheorems

end Papers.arxiv_2605_05430

end
