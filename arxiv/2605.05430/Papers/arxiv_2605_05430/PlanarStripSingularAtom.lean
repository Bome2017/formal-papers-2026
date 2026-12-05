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

public import Papers.arxiv_2605_05430.PlanarStripCharFun

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Singular Atom and Continuous Component Decomposition for `j₀ = 3`

Proves the exact point-mass formula `ℙ(X(τ) = x, Y(τ) = 0 | X(0)=x, Y(0)=y, D(0)=d₃) = exp(-λy/c)`
and `ℙ(X(τ) = x | ...) = exp(-λy/c)` (`\label{spve}`), showing that hitting any prescribed abscissa
after at least one direction change (`T₀ ≤ y/c`) has probability zero; defines the continuous
component exit measure `planarStripLowerExitContMeasure` (`u₃*`) conditioned on `N(y/c) > 0`; and
derives the measure decomposition (`\label{singularexplicit}`), its Fourier transform
decomposition (`\label{singularexplicitfourier}`), and `stripFourierU3Cont`
(`\label{singularexplicitfouriercontinuous}`).

## Main declarations

* `planarStripExitPos_eq_of_direct_down`, `planarStripDirectDownProb_eq_exp`,
  `planarStripLowerAtomProb_eq_exp`, `planarStripExitX_atomProb_eq_exp`,
  `IsPlanarOrthogonalProcess.probReal_strip_lower_atom_eq_exp`,
  `IsPlanarOrthogonalProcess.probReal_strip_exitX_atom_eq_exp`.
* `planarStripLowerExitContMeasure`, `planarStripLowerExitContMeasure_shift`,
  `planarStripLowerExitContMeasure_singleton`, `planarStripLowerExitContMeasure_univ`,
  `planarStripLowerExitMeasure_three_eq_add`.
* `planarStripLowerContCharFun`, `planarStripLowerCharFun_three_eq_add`,
  `stripFourierU3Cont`, `stripFourierU3_eq_singular_add_cont`,
  `planarStripLowerContCharFun_eq`, `stripFourierU3Cont_neg`,
  `continuous_stripFourierU3Cont_alpha`.

## Source correspondence

Formalizes Section 4 (`L558–575`) of `arXiv:2605.05430`:
* `\label{spve}`: `planarStripLowerAtomProb_eq_exp`, `planarStripExitX_atomProb_eq_exp`,
  `IsPlanarOrthogonalProcess.probReal_strip_lower_atom_eq_exp`,
  `IsPlanarOrthogonalProcess.probReal_strip_exitX_atom_eq_exp`.
* `\label{singularexplicit}`: `planarStripLowerExitContMeasure`,
  `planarStripLowerExitMeasure_three_eq_add`.
* `\label{singularexplicitfourier}`, `\label{singularexplicitfouriercontinuous}`:
  `stripFourierU3Cont`, `stripFourierU3_eq_singular_add_cont`, `planarStripLowerContCharFun_eq`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_05430

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Singular Atom at `z = x` for Initial Downward Motion (`\label{spve}`) -/

section SingularAtomDecomposition

/-- If the process starts at `(x, y)` with `0 < y ≤ L` in downward direction `d₃` and its first
waiting time exceeds `y / c`, it exits the strip directly at `(x, 0)` (`\label{spve}`). -/
theorem planarStripExitPos_eq_of_direct_down {L c lam x y : ℝ} (hc : 0 < c)
    (hy0 : 0 < y) (hyL : y ≤ L) {z : PlanarWalkSpace}
    (hhead : Real.toNNReal (y / c) < planarInterarrivals lam z.1 0) :
    planarStripExitPos L c lam x y 3 z = (x, 0) :=
  (stripExitPos_eq_of_direct_down hc hy0 hyL hhead).2

/-- Probability of no direction change before `t* = y / c`:
`ℙ(T₀ > y / c) = exp(-λ y / c)` (`\label{spve}`). -/
theorem planarStripDirectDownProb_eq_exp {c lam y : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hy0 : 0 ≤ y) :
    planarWalkProb.real {z : PlanarWalkSpace |
        Real.toNNReal (y / c) < planarInterarrivals lam z.1 0} =
      Real.exp (-(lam * y) / c) := by
  let S : Set ((ℝ≥0 × Bool) × PlanarWalkSpace) := {q | y / c < (q.1.1 : ℝ) / lam}
  have hSm : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  have hpre : {z : PlanarWalkSpace | Real.toNNReal (y / c) < planarInterarrivals lam z.1 0} =
      planarWalkSplit ⁻¹' S := by
    ext z
    simp only [S, mem_preimage, mem_ofPred_eq, ← NNReal.coe_lt_coe,
      Real.coe_toNNReal _ (div_nonneg hy0 hc.le), planarInterarrivals_apply,
      NNReal.coe_div, Real.coe_toNNReal _ hlam.le]
    rfl
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  have : IsProbabilityMeasure equiprobBoolProb := isProbabilityMeasure_equiprobBoolProb
  let μprod : Measure ((ℝ≥0 × Bool) × PlanarWalkSpace) :=
    ((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod planarWalkProb
  have hmeas_prod : μprod.real S =
      (TauCeti.Probability.nnrealExpMeasure 1).real {u : ℝ≥0 | y / c < (u : ℝ) / lam} := by
    have hS_eq : S = ({u : ℝ≥0 | y / c < (u : ℝ) / lam} ×ˢ Set.univ) ×ˢ Set.univ := by
      ext q; simp [S]
    rw [hS_eq, measureReal_def, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
      measure_univ, mul_one, ← measureReal_def]
  rw [hpre, ← map_measureReal_apply measurable_planarWalkSplit hSm, map_planarWalkSplit]
  change μprod.real S = _
  rw [hmeas_prod, probReal_nnrealExp_div_gt hlam (div_nonneg hy0 hc.le)]
  congr 1; ring

private lemma nnrealExpMeasure_coe_eq_zero (r : ℝ) :
    TauCeti.Probability.nnrealExpMeasure 1 {u : ℝ≥0 | (u : ℝ) = r} = 0 := by
  have hm : MeasurableSet {u : ℝ≥0 | (u : ℝ) = r} :=
    measurableSet_eq_fun measurable_coe_nnreal_real measurable_const
  rw [TauCeti.Probability.nnrealExpMeasure_def, Measure.map_apply measurable_real_toNNReal hm]
  rcases lt_trichotomy r 0 with hr_lt | rfl | hr_pos
  · have hemp : Real.toNNReal ⁻¹' {u : ℝ≥0 | (u : ℝ) = r} = ∅ := by
      ext x; simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact (hr_lt.trans_le (NNReal.coe_nonneg _)).ne'
    rw [hemp, measure_empty]
  · have hsub : Real.toNNReal ⁻¹' {u : ℝ≥0 | (u : ℝ) = 0} ⊆ {x : ℝ | ¬ 0 < x} := by
      intro x hx; simp only [mem_preimage, mem_ofPred_eq] at hx ⊢
      intro hpos; rw [Real.coe_toNNReal x hpos.le] at hx; exact hpos.ne' hx
    exact measure_mono_null hsub (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1))
  · have hsub : Real.toNNReal ⁻¹' {u : ℝ≥0 | (u : ℝ) = r} ⊆ {r} := by
      intro x hx; simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff] at hx ⊢
      have hx_pos : 0 < x := by
        by_contra hle; push Not at hle
        rw [Real.toNNReal_of_nonpos hle, NNReal.coe_zero] at hx
        exact hr_pos.ne hx
      rwa [Real.coe_toNNReal x hx_pos.le] at hx
    exact measure_mono_null hsub (measure_singleton r)

private lemma planarStripExitPos_add_x_aux (L c lam x y : ℝ) (j₀ : Fin 4) (z : PlanarWalkSpace) :
    planarStripExitPos L c lam x y j₀ z =
      (x + (planarStripExitPos L c lam 0 y j₀ z).1,
        (planarStripExitPos L c lam 0 y j₀ z).2) := by
  have hpos := planarPosOfSeq_add_x 0 y x c j₀ (planarInterarrivals lam z.1) z.2
    ((canonicalPlanarStripExitTime L c lam 0 y j₀ z).untopD 0)
  rw [zero_add] at hpos
  simp only [planarStripExitPos_apply, planarOrthoPos_apply,
    canonicalPlanarStripExitTime_independent_x L c lam x 0 y j₀]
  exact hpos

private lemma ae_shift_stripExitTime_lt_top_horiz {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) {j₁ : Fin 4} (_hj₁ : j₁ = 0 ∨ j₁ = 2) (x : ℝ) {y : ℝ}
    (hy : y ∈ Set.Icc 0 L) :
    ∀ᵐ z ∂planarWalkProb,
      canonicalPlanarStripExitTime L c lam
        (x + c * (planarOrthoDir j₁).1 * (planarInterarrivals lam z.1 0 : ℝ)) y
        (j₁ + if z.2 0 then 1 else 3) (planarWalkShift z) < ⊤ := by
  let fx : ℝ≥0 → ℝ := fun u ↦ x + c * (planarOrthoDir j₁).1 * ((u : ℝ) / lam)
  have hfxm : Measurable fx := by fun_prop
  let Q : Set ((ℝ≥0 × Bool) × PlanarWalkSpace) :=
    {q | ¬ (canonicalPlanarStripExitTime L c lam
      (fx q.1.1) y (j₁ + if q.1.2 then 1 else 3) q.2 < ⊤)}
  have hQm : MeasurableSet Q :=
    (measurableSet_lt (measurable_canonicalPlanarStripExitTime_cond j₁
      (hfxm.comp (measurable_fst.comp measurable_fst)) measurable_const) measurable_const).compl
  have hae_fin : ∀ᵐ q ∂(((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod
      planarWalkProb),
      canonicalPlanarStripExitTime L c lam
        (fx q.1.1) y (j₁ + if q.1.2 then 1 else 3) q.2 < ⊤ := by
    rw [ae_iff]
    change (((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod
      planarWalkProb) Q = 0
    rw [Measure.prod_apply hQm]
    refine lintegral_eq_zero_iff' (measurable_measure_prodMk_left hQm).aemeasurable |>.mpr
      (Eventually.of_forall fun p ↦ ?_)
    have hslice : Prod.mk p ⁻¹' Q =
        {z' : PlanarWalkSpace |
          ¬ (canonicalPlanarStripExitTime L c lam
            (fx p.1) y (j₁ + if p.2 then 1 else 3) z' < ⊤)} := rfl
    dsimp only
    rw [hslice]
    exact ae_iff.mp (ae_canonicalPlanarStripExitTime_lt_top hL hc hlam _ (fx p.1) hy)
  have hpre := measurePreserving_planarWalkSplit.quasiMeasurePreserving.ae hae_fin
  filter_upwards [hpre] with z hz
  have hs0 : (planarInterarrivals lam z.1 0 : ℝ) = ((z.1 0 : ℝ≥0) : ℝ) / lam := by
    simp [planarInterarrivals_apply, NNReal.coe_div, Real.coe_toNNReal _ hlam.le]
  have h1 : (planarWalkSplit z).1.1 = z.1 0 := rfl
  have h2 : (planarWalkSplit z).1.2 = z.2 0 := rfl
  have h3 : (planarWalkSplit z).2 = planarWalkShift z := rfl
  rw [h1, h2, h3] at hz
  rw [hs0]; exact hz

private lemma planarWalkProb_stripExit_x_eq_zero_of_horiz {L c lam : ℝ} (hL : 0 < L)
    (hc : 0 < c) (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L)
    {j₁ : Fin 4} (hj₁ : j₁ = 0 ∨ j₁ = 2) (z₀ : ℝ) :
    planarWalkProb {z : PlanarWalkSpace | (planarStripExitPos L c lam x y j₁ z).1 = z₀} = 0 := by
  let fx : ℝ≥0 → ℝ := fun u ↦ x + c * (planarOrthoDir j₁).1 * ((u : ℝ) / lam)
  let S : Set PlanarWalkSpace := {z | (planarStripExitPos L c lam x y j₁ z).1 = z₀}
  let G : Set ((ℝ≥0 × Bool) × PlanarWalkSpace) :=
    {q | fx q.1.1 + (planarStripExitPos L c lam 0 y (j₁ + if q.1.2 then 1 else 3) q.2).1 = z₀}
  have hfxm : Measurable fx := by fun_prop
  have hGm : MeasurableSet G := by
    have hm_pos := measurable_planarStripExitPos_cond (L := L) (c := c) (lam := lam) j₁
      (measurable_const (a := (0 : ℝ))) (measurable_const (a := y))
    exact measurableSet_eq_fun ((hfxm.comp (measurable_fst.comp measurable_fst)).add
      (measurable_fst.comp hm_pos)) measurable_const
  have hae_sub : ∀ᵐ z ∂planarWalkProb, z ∈ S → planarWalkSplit z ∈ G := by
    filter_upwards [ae_walk_interarrivals_pos_and_tendsto hlam,
      ae_shift_stripExitTime_lt_top_horiz hL hc hlam hj₁ x hy] with z ⟨_, htend⟩ hfin hzS
    have hstay : ∀ t : ℝ≥0, t ≤ planarInterarrivals lam z.1 0 →
        planarOrthoPos x y c lam j₁ t z ∈ horizontalStrip L := by
      intro t ht; rw [mem_horizontalStrip, planarOrthoPos_apply, planarPosOfSeq_of_le_head ht]
      rcases hj₁ with rfl | rfl <;> simpa using hy
    have hs0 : (planarInterarrivals lam z.1 0 : ℝ) = ((z.1 0 : ℝ≥0) : ℝ) / lam := by
      simp [planarInterarrivals_apply, NNReal.coe_div, Real.coe_toNNReal _ hlam.le]
    have hy_eq : y + c * (planarOrthoDir j₁).2 * (planarInterarrivals lam z.1 0 : ℝ) = y := by
      rcases hj₁ with rfl | rfl <;> simp
    have hfin' : canonicalPlanarStripExitTime L c lam
        (x + c * (planarOrthoDir j₁).1 * (planarInterarrivals lam z.1 0 : ℝ))
        (y + c * (planarOrthoDir j₁).2 * (planarInterarrivals lam z.1 0 : ℝ))
        (j₁ + if z.2 0 then 1 else 3) (planarWalkShift z) < ⊤ := by
      rw [hy_eq]; exact hfin
    have hpos := (stripExit_untop_and_pos_of_stay htend hstay hfin').2
    rw [hy_eq] at hpos
    have hadd := planarStripExitPos_add_x_aux L c lam
      (x + c * (planarOrthoDir j₁).1 * (planarInterarrivals lam z.1 0 : ℝ)) y
      (j₁ + if z.2 0 then 1 else 3) (planarWalkShift z)
    have hx1 : (planarStripExitPos L c lam x y j₁ z).1 = z₀ := hzS
    rw [hpos, hadd, hs0] at hx1
    change fx (planarWalkSplit z).1.1 +
      (planarStripExitPos L c lam 0 y
        (j₁ + if (planarWalkSplit z).1.2 then 1 else 3) (planarWalkSplit z).2).1 = z₀
    exact hx1
  have hle : planarWalkProb S ≤
      (((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod planarWalkProb) G := by
    have hpre : planarWalkProb S ≤ planarWalkProb (planarWalkSplit ⁻¹' G) := by
      have hsub_ae : S \ (planarWalkSplit ⁻¹' G) =ᵐ[planarWalkProb] (∅ : Set PlanarWalkSpace) := by
        rw [Filter.eventuallyEqSet_empty]
        filter_upwards [hae_sub] with z hz hmem
        exact hmem.2 (hz hmem.1)
      have hle_diff : planarWalkProb S ≤ planarWalkProb (S \ (planarWalkSplit ⁻¹' G)) +
          planarWalkProb (planarWalkSplit ⁻¹' G) := by
        calc planarWalkProb S
            ≤ planarWalkProb ((S \ (planarWalkSplit ⁻¹' G)) ∪ (planarWalkSplit ⁻¹' G)) :=
              measure_mono fun z hz ↦ by
                by_cases h : z ∈ planarWalkSplit ⁻¹' G <;> [right; left] <;> simp_all
          _ ≤ _ := measure_union_le _ _
      rwa [measure_congr hsub_ae, measure_empty, zero_add] at hle_diff
    rwa [← Measure.map_apply measurable_planarWalkSplit hGm, map_planarWalkSplit] at hpre
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  have : IsProbabilityMeasure equiprobBoolProb := isProbabilityMeasure_equiprobBoolProb
  have hzero :
      (((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod
        planarWalkProb) G = 0 := by
    rw [Measure.prod_apply_symm hGm]
    refine lintegral_eq_zero_iff' ?_ |>.mpr (Eventually.of_forall fun z' ↦ ?_)
    · exact (measurable_measure_prodMk_right hGm).aemeasurable
    · have hGz' : MeasurableSet ((fun p : ℝ≥0 × Bool ↦ (p, z')) ⁻¹' G) :=
        hGm.preimage measurable_prodMk_right
      dsimp only
      rw [Measure.prod_apply_symm hGz']
      refine lintegral_eq_zero_iff' ?_ |>.mpr (Eventually.of_forall fun b ↦ ?_)
      · exact (measurable_measure_prodMk_right hGz').aemeasurable
      · let d₁ : ℝ := (planarOrthoDir j₁).1
        have hd₁_ne : d₁ ≠ 0 := by
          rcases hj₁ with rfl | rfl <;> simp [d₁]
        let C : ℝ := (planarStripExitPos L c lam 0 y (j₁ + if b then 1 else 3) z').1
        have hslice_eq :
            Prod.mk b ⁻¹' (Prod.swap ⁻¹' ((fun p : ℝ≥0 × Bool ↦ (p, z')) ⁻¹' G)) =
              {u : ℝ≥0 | (u : ℝ) = (z₀ - x - C) / (c * d₁ / lam)} := by
          ext u
          simp only [mem_preimage, Prod.swap_prod_mk, G, mem_ofPred_eq, fx]
          change x + c * d₁ * ((u : ℝ) / lam) + C = z₀ ↔
            (u : ℝ) = (z₀ - x - C) / (c * d₁ / lam)
          constructor <;> intro h
          · rw [← h]; field_simp [hc.ne', hd₁_ne, hlam.ne']; ring
          · rw [h]; field_simp [hc.ne', hd₁_ne, hlam.ne']; ring
        have hpre_eq : (fun u : ℝ≥0 ↦ (u, b)) ⁻¹' ((fun p : ℝ≥0 × Bool ↦ (p, z')) ⁻¹' G) =
            {u : ℝ≥0 | (u : ℝ) = (z₀ - x - C) / (c * d₁ / lam)} := by
          ext u; simpa using congrArg (u ∈ ·) hslice_eq
        change TauCeti.Probability.nnrealExpMeasure 1
          ((fun u : ℝ≥0 ↦ (u, b)) ⁻¹' ((fun p : ℝ≥0 × Bool ↦ (p, z')) ⁻¹' G)) = 0
        rw [hpre_eq]
        exact nnrealExpMeasure_coe_eq_zero _
  exact le_antisymm (hle.trans_eq hzero) bot_le

private lemma ae_shift_stripExitTime_lt_top_down {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x y : ℝ) (hyL : y ≤ L) :
    ∀ᵐ z ∂planarWalkProb,
      (z.1 0 : ℝ) / lam < y / c →
      canonicalPlanarStripExitTime L c lam x (y - c * ((z.1 0 : ℝ) / lam))
        ((3 : Fin 4) + if z.2 0 then 1 else 3) (planarWalkShift z) < ⊤ := by
  let fy : ℝ≥0 → ℝ := fun u ↦ y - c * ((u : ℝ) / lam)
  have hfym : Measurable fy := by fun_prop
  let Q : Set ((ℝ≥0 × Bool) × PlanarWalkSpace) :=
    {q | (q.1.1 : ℝ) / lam < y / c} ∩
      {q | canonicalPlanarStripExitTime L c lam x (fy q.1.1)
        ((3 : Fin 4) + if q.1.2 then 1 else 3) q.2 < ⊤}ᶜ
  have hQm : MeasurableSet Q :=
    (measurableSet_lt (by fun_prop : Measurable fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦
      (q.1.1 : ℝ) / lam) measurable_const).inter
      ((measurableSet_lt (measurable_canonicalPlanarStripExitTime_cond 3
        measurable_const (hfym.comp (measurable_fst.comp measurable_fst))) measurable_const).compl)
  have hae_fin : ∀ᵐ q ∂(((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod
      planarWalkProb),
      (q.1.1 : ℝ) / lam < y / c →
      canonicalPlanarStripExitTime L c lam x (fy q.1.1)
        ((3 : Fin 4) + if q.1.2 then 1 else 3) q.2 < ⊤ := by
    have hmem_ae : ∀ᵐ q ∂(((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod
        planarWalkProb), q ∉ Q := by
      rw [ae_iff]
      simp only [not_not, Set.ofPred_mem_eq]
      rw [Measure.prod_apply hQm]
      refine lintegral_eq_zero_iff' (measurable_measure_prodMk_left hQm).aemeasurable |>.mpr
        (Eventually.of_forall fun p ↦ ?_)
      dsimp only
      change planarWalkProb (Prod.mk p ⁻¹' Q) = 0
      by_cases hp : (p.1 : ℝ) / lam < y / c
      · have hyu : fy p.1 ∈ Set.Icc 0 L := by
          dsimp only [fy]
          have hnn : 0 ≤ c * ((p.1 : ℝ) / lam) := by positivity
          exact ⟨by linarith [(lt_div_iff₀' hc).mp hp], by linarith⟩
        have hslice : Prod.mk p ⁻¹' Q =
            {z' : PlanarWalkSpace |
              ¬ (canonicalPlanarStripExitTime L c lam x (fy p.1)
                ((3 : Fin 4) + if p.2 then 1 else 3) z' < ⊤)} := by
          ext z'; simp [Q, hp]
        rw [hslice]
        exact ae_iff.mp (ae_canonicalPlanarStripExitTime_lt_top hL hc hlam _ x hyu)
      · have hemp : Prod.mk p ⁻¹' Q = ∅ := by
          ext z'; simp [Q, hp]
        rw [hemp, measure_empty]
    filter_upwards [hmem_ae] with q hq hlt
    exact by_contra fun hn ↦ hq ⟨hlt, hn⟩
  have hpre := measurePreserving_planarWalkSplit.quasiMeasurePreserving.ae hae_fin
  filter_upwards [hpre] with z hz
  have h1 : (planarWalkSplit z).1.1 = z.1 0 := rfl
  have h2 : (planarWalkSplit z).1.2 = z.2 0 := rfl
  have h3 : (planarWalkSplit z).2 = planarWalkShift z := rfl
  rw [h1, h2, h3] at hz
  exact hz

private lemma planarWalkProb_stripExit_x_eq_and_head_le_eq_zero {L c lam : ℝ} (hL : 0 < L)
    (hc : 0 < c) (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) (z₀ : ℝ) :
    planarWalkProb {z : PlanarWalkSpace | (planarStripExitPos L c lam x y 3 z).1 = z₀ ∧
        planarInterarrivals lam z.1 0 ≤ Real.toNNReal (y / c)} = 0 := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  have : IsProbabilityMeasure equiprobBoolProb := isProbabilityMeasure_equiprobBoolProb
  have hhead_eq_zero :
      planarWalkProb {z : PlanarWalkSpace |
          planarInterarrivals lam z.1 0 = Real.toNNReal (y / c)} = 0 := by
    let S_eq : Set ((ℝ≥0 × Bool) × PlanarWalkSpace) :=
      ({u : ℝ≥0 | (u : ℝ) = lam * (y / c)} ×ˢ Set.univ) ×ˢ Set.univ
    have hSm : MeasurableSet S_eq :=
      ((measurableSet_eq_fun measurable_coe_nnreal_real measurable_const).prod
        MeasurableSet.univ).prod MeasurableSet.univ
    have hpre : {z : PlanarWalkSpace | planarInterarrivals lam z.1 0 = Real.toNNReal (y / c)} =
        planarWalkSplit ⁻¹' S_eq := by
      ext z
      simp only [S_eq, mem_preimage, mem_prod, mem_univ, and_true, mem_ofPred_eq,
        ← NNReal.coe_inj, planarInterarrivals_apply, NNReal.coe_div,
        Real.coe_toNNReal _ hlam.le, Real.coe_toNNReal _ (div_nonneg hy0.le hc.le)]
      rw [div_eq_iff hlam.ne', mul_comm]
      rfl
    rw [hpre, ← Measure.map_apply measurable_planarWalkSplit hSm, map_planarWalkSplit,
      Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, measure_univ, mul_one]
    exact nnrealExpMeasure_coe_eq_zero _
  let S_lt : Set PlanarWalkSpace := {z | (planarStripExitPos L c lam x y 3 z).1 = z₀ ∧
    planarInterarrivals lam z.1 0 < Real.toNNReal (y / c)}
  let fy : ℝ≥0 → ℝ := fun u ↦ y - c * ((u : ℝ) / lam)
  let G_lt : Set ((ℝ≥0 × Bool) × PlanarWalkSpace) :=
    {q | (q.1.1 : ℝ) / lam < y / c ∧
      (planarStripExitPos L c lam x (fy q.1.1) ((3 : Fin 4) + if q.1.2 then 1 else 3) q.2).1 = z₀}
  have hfym : Measurable fy := by fun_prop
  have hGm : MeasurableSet G_lt := by
    have hm_pos := measurable_planarStripExitPos_cond (L := L) (c := c) (lam := lam) 3
      (measurable_const (a := x)) (hfym.comp (measurable_fst.comp measurable_fst))
    exact (measurableSet_lt (by fun_prop : Measurable fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦
      (q.1.1 : ℝ) / lam) measurable_const).inter
      (measurableSet_eq_fun (measurable_fst.comp hm_pos) measurable_const)
  have hae_sub : ∀ᵐ z ∂planarWalkProb, z ∈ S_lt → planarWalkSplit z ∈ G_lt := by
    filter_upwards [ae_walk_interarrivals_pos_and_tendsto hlam,
      ae_shift_stripExitTime_lt_top_down hL hc hlam x y hyL] with z ⟨_, htend⟩ hfin hzS
    have hs0 : (planarInterarrivals lam z.1 0 : ℝ) = ((z.1 0 : ℝ≥0) : ℝ) / lam := by
      simp [planarInterarrivals_apply, NNReal.coe_div, Real.coe_toNNReal _ hlam.le]
    have hlt_real : (z.1 0 : ℝ) / lam < y / c := by
      have hlt := NNReal.coe_lt_coe.mpr hzS.2
      rwa [hs0, Real.coe_toNNReal _ (div_nonneg hy0.le hc.le)] at hlt
    have hstay : ∀ t : ℝ≥0, t ≤ planarInterarrivals lam z.1 0 →
        planarOrthoPos x y c lam 3 t z ∈ horizontalStrip L := by
      intro t ht; rw [mem_horizontalStrip, planarOrthoPos_apply, planarPosOfSeq_of_le_head ht,
        planarOrthoDir_three]
      have ht_le : (t : ℝ) < y / c := (NNReal.coe_le_coe.mpr ht).trans_lt (hs0 ▸ hlt_real)
      dsimp only; simp only [mul_neg, mul_one]
      exact ⟨by linarith [(lt_div_iff₀' hc).mp ht_le], by
        linarith [mul_nonneg hc.le (NNReal.coe_nonneg t)]⟩
    have hx_eq : x + c * (planarOrthoDir 3).1 * (planarInterarrivals lam z.1 0 : ℝ) = x := by
      simp [planarOrthoDir_three]
    have hy_eq : y + c * (planarOrthoDir 3).2 * (planarInterarrivals lam z.1 0 : ℝ) =
        fy (z.1 0) := by
      rw [hs0]; simp [fy, planarOrthoDir_three]; ring
    have hfin' : canonicalPlanarStripExitTime L c lam
        (x + c * (planarOrthoDir 3).1 * (planarInterarrivals lam z.1 0 : ℝ))
        (y + c * (planarOrthoDir 3).2 * (planarInterarrivals lam z.1 0 : ℝ))
        ((3 : Fin 4) + if z.2 0 then 1 else 3) (planarWalkShift z) < ⊤ := by
      rw [hx_eq, hy_eq]; exact hfin hlt_real
    have hpos := (stripExit_untop_and_pos_of_stay htend hstay hfin').2
    rw [hx_eq, hy_eq] at hpos
    refine ⟨hlt_real, ?_⟩
    have hx1 : (planarStripExitPos L c lam x y 3 z).1 = z₀ := hzS.1
    rw [hpos] at hx1
    change (planarStripExitPos L c lam x (fy (planarWalkSplit z).1.1)
      ((3 : Fin 4) + if (planarWalkSplit z).1.2 then 1 else 3) (planarWalkSplit z).2).1 = z₀
    exact hx1
  have hlt_le : planarWalkProb S_lt ≤
      (((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod
        planarWalkProb) G_lt := by
    have hpre : planarWalkProb S_lt ≤ planarWalkProb (planarWalkSplit ⁻¹' G_lt) := by
      have hsub_ae : S_lt \ (planarWalkSplit ⁻¹' G_lt) =ᵐ[planarWalkProb]
          (∅ : Set PlanarWalkSpace) := by
        rw [Filter.eventuallyEqSet_empty]
        filter_upwards [hae_sub] with z hz hmem
        exact hmem.2 (hz hmem.1)
      have hle_diff : planarWalkProb S_lt ≤ planarWalkProb (S_lt \ (planarWalkSplit ⁻¹' G_lt)) +
          planarWalkProb (planarWalkSplit ⁻¹' G_lt) := by
        calc planarWalkProb S_lt
            ≤ planarWalkProb
                ((S_lt \ (planarWalkSplit ⁻¹' G_lt)) ∪ (planarWalkSplit ⁻¹' G_lt)) :=
              measure_mono fun z hz ↦ by
                by_cases h : z ∈ planarWalkSplit ⁻¹' G_lt <;> [right; left] <;> simp_all
          _ ≤ _ := measure_union_le _ _
      rwa [measure_congr hsub_ae, measure_empty, zero_add] at hle_diff
    rwa [← Measure.map_apply measurable_planarWalkSplit hGm, map_planarWalkSplit] at hpre
  have hGlt_zero :
      (((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod planarWalkProb)
        G_lt = 0 := by
    rw [Measure.prod_apply hGm]
    refine lintegral_eq_zero_iff' ?_ |>.mpr (Eventually.of_forall fun p ↦ ?_)
    · exact (measurable_measure_prodMk_left hGm).aemeasurable
    · dsimp only
      change planarWalkProb (Prod.mk p ⁻¹' G_lt) = 0
      by_cases hp : (p.1 : ℝ) / lam < y / c
      · have hyu : fy p.1 ∈ Set.Icc 0 L := by
          dsimp only [fy]
          have hnn : 0 ≤ c * ((p.1 : ℝ) / lam) := by positivity
          exact ⟨by linarith [(lt_div_iff₀' hc).mp hp], by linarith⟩
        have hj1 : ((3 : Fin 4) + if p.2 then 1 else 3) = 0 ∨
            ((3 : Fin 4) + if p.2 then 1 else 3) = 2 := by
          cases p.2 <;> simp
        have hslice_eq : Prod.mk p ⁻¹' G_lt =
            {z' : PlanarWalkSpace |
              (planarStripExitPos L c lam x (fy p.1)
                ((3 : Fin 4) + if p.2 then 1 else 3) z').1 = z₀} := by
          ext z'; simp [G_lt, hp]
        rw [hslice_eq]
        exact planarWalkProb_stripExit_x_eq_zero_of_horiz hL hc hlam x hyu hj1 z₀
      · have hemp : Prod.mk p ⁻¹' G_lt = ∅ := by
          ext z'; simp [G_lt, hp]
        rw [hemp, measure_empty]
  have hSlt_zero : planarWalkProb S_lt = 0 := le_antisymm (hlt_le.trans_eq hGlt_zero) bot_le
  have hsub : {z : PlanarWalkSpace | (planarStripExitPos L c lam x y 3 z).1 = z₀ ∧
      planarInterarrivals lam z.1 0 ≤ Real.toNNReal (y / c)} ⊆
      S_lt ∪ {z : PlanarWalkSpace | planarInterarrivals lam z.1 0 = Real.toNNReal (y / c)} := by
    intro z ⟨hx, hle⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · left; exact ⟨hx, hlt⟩
    · right; exact heq
  exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by
    rw [hSlt_zero, hhead_eq_zero, zero_add]))) bot_le

private lemma planarStripLowerAtomProb_both_eq_exp {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarWalkProb.real {z : PlanarWalkSpace | planarStripExitPos L c lam x y 3 z = (x, 0)} =
        Real.exp (-(lam * y) / c) ∧
      planarWalkProb.real {z : PlanarWalkSpace | (planarStripExitPos L c lam x y 3 z).1 = x} =
        Real.exp (-(lam * y) / c) := by
  rcases hy.1.eq_or_lt with rfl | hy0
  · have hae : ∀ᵐ z ∂planarWalkProb, planarStripExitPos L c lam x 0 3 z = (x, 0) := by
      filter_upwards [ae_walk_interarrivals_pos_and_tendsto hlam] with z ⟨hpos, _⟩
      exact (stripExitPos_eq_of_direct_down_zero (L := L) (x := x) hc (hpos 0)).2
    have h1 : planarWalkProb {z | planarStripExitPos L c lam x 0 3 z = (x, 0)} = 1 := by
      have hae' : {z | planarStripExitPos L c lam x 0 3 z = (x, 0)} =ᵐ[planarWalkProb]
          (Set.univ : Set PlanarWalkSpace) := by
        rw [Filter.eventuallyEqSet_univ]; exact hae
      rw [measure_congr hae', measure_univ]
    have h2 : planarWalkProb {z | (planarStripExitPos L c lam x 0 3 z).1 = x} = 1 := by
      have hae' : {z | (planarStripExitPos L c lam x 0 3 z).1 = x} =ᵐ[planarWalkProb]
          (Set.univ : Set PlanarWalkSpace) := by
        rw [Filter.eventuallyEqSet_univ]
        filter_upwards [hae] with z hz
        simp [hz]
      rw [measure_congr hae', measure_univ]
    simp [measureReal_def, h1, h2]
  · let A : Set PlanarWalkSpace :=
      {z | Real.toNNReal (y / c) < planarInterarrivals lam z.1 0}
    let B₁ : Set PlanarWalkSpace :=
      {z | planarStripExitPos L c lam x y 3 z = (x, 0)}
    let B₂ : Set PlanarWalkSpace :=
      {z | (planarStripExitPos L c lam x y 3 z).1 = x}
    have hAB₁ : A ⊆ B₁ := fun z hz ↦ planarStripExitPos_eq_of_direct_down hc hy0 hy.2 hz
    have hB₁₂ : B₁ ⊆ B₂ := fun z hz ↦ congrArg Prod.fst hz
    have hnull : planarWalkProb (B₂ \ A) = 0 := by
      refine le_antisymm ?_ bot_le
      calc planarWalkProb (B₂ \ A)
          ≤ planarWalkProb {z | (planarStripExitPos L c lam x y 3 z).1 = x ∧
              planarInterarrivals lam z.1 0 ≤ Real.toNNReal (y / c)} :=
            measure_mono fun z ⟨h1, h2⟩ ↦ ⟨h1, not_lt.mp h2⟩
        _ = 0 := planarWalkProb_stripExit_x_eq_and_head_le_eq_zero hL hc hlam x hy0 hy.2 x
    have hB₂_le : planarWalkProb.real B₂ ≤ planarWalkProb.real A := by
      have hsub : B₂ ⊆ A ∪ (B₂ \ A) := fun z hz ↦ by
        by_cases h : z ∈ A <;> [left; right] <;> simp_all
      calc planarWalkProb.real B₂
          ≤ planarWalkProb.real (A ∪ (B₂ \ A)) := measureReal_mono hsub
        _ ≤ planarWalkProb.real A + planarWalkProb.real (B₂ \ A) := measureReal_union_le _ _
        _ = planarWalkProb.real A := by simp [measureReal_def, hnull]
    have hA_eq : planarWalkProb.real A = Real.exp (-(lam * y) / c) :=
      planarStripDirectDownProb_eq_exp hc hlam hy0.le
    have hA_le_1 : planarWalkProb.real A ≤ planarWalkProb.real B₁ := measureReal_mono hAB₁
    have h1_le_2 : planarWalkProb.real B₁ ≤ planarWalkProb.real B₂ := measureReal_mono hB₁₂
    exact ⟨by linarith, by linarith⟩

/-- Exact singular atom probability at `(x, 0)` for initial downward direction `d₃`
(`\label{spve}`): `ℙ(X(τ) = x, Y(τ) = 0 | X(0) = x, Y(0) = y, D(0) = d₃) = exp(-λ y / c)`. -/
theorem planarStripLowerAtomProb_eq_exp {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarWalkProb.real {z : PlanarWalkSpace | planarStripExitPos L c lam x y 3 z = (x, 0)} =
      Real.exp (-(lam * y) / c) :=
  (planarStripLowerAtomProb_both_eq_exp hL hc hlam x hy).1

/-- Exact singular atom probability on `{X(τ) = x}` for initial downward direction `d₃`
(`\label{spve}`): `ℙ(X(τ) = x | X(0) = x, Y(0) = y, D(0) = d₃) = exp(-λ y / c)`. -/
theorem planarStripExitX_atomProb_eq_exp {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarWalkProb.real {z : PlanarWalkSpace | (planarStripExitPos L c lam x y 3 z).1 = x} =
      Real.exp (-(lam * y) / c) :=
  (planarStripLowerAtomProb_both_eq_exp hL hc hlam x hy).2

/-- Singular atom probability at `(x, 0)` transferred to any `IsPlanarOrthogonalProcess` starting
at `(x, y)` in direction `d₃` (`\label{spve}`). -/
theorem IsPlanarOrthogonalProcess.probReal_strip_lower_atom_eq_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 4} {N : ℝ≥0 → Ω → ℕ}
    {x y c lam L : ℝ} (h : IsPlanarOrthogonalProcess P X Y D N x y 3 c lam)
    (hL : 0 < L) (hy : y ∈ Set.Icc 0 L) :
    P.real {ω |
      (X ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω)) (horizontalStrip L) ω).untopD 0) ω,
       Y ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω)) (horizontalStrip L) ω).untopD 0) ω) =
        (x, 0)} =
      Real.exp (-(lam * y) / c) := by
  have hm : MeasurableSet ({(x, 0)} : Set (ℝ × ℝ)) := measurableSet_singleton _
  simpa using (h.probReal_strip_exitPos_mem_eq L hm).trans
    (planarStripLowerAtomProb_eq_exp hL h.2.1 h.2.2.1 x hy)

/-- Singular atom probability on `{X(τ) = x}` transferred to any `IsPlanarOrthogonalProcess`
starting at `(x, y)` in direction `d₃` (`\label{spve}`). -/
theorem IsPlanarOrthogonalProcess.probReal_strip_exitX_atom_eq_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 4} {N : ℝ≥0 → Ω → ℕ}
    {x y c lam L : ℝ} (h : IsPlanarOrthogonalProcess P X Y D N x y 3 c lam)
    (hL : 0 < L) (hy : y ∈ Set.Icc 0 L) :
    P.real {ω |
      X ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω)) (horizontalStrip L) ω).untopD 0) ω = x} =
      Real.exp (-(lam * y) / c) := by
  have hm : MeasurableSet ({x} ×ˢ (Set.univ : Set ℝ)) :=
    (measurableSet_singleton x).prod MeasurableSet.univ
  have h1 := h.probReal_strip_exitPos_mem_eq L hm
  have h2 := planarStripExitX_atomProb_eq_exp hL h.2.1 h.2.2.1 x hy
  have hset1 : {ω |
      (X ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω)) (horizontalStrip L) ω).untopD 0) ω,
       Y ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω)) (horizontalStrip L) ω).untopD 0) ω) ∈
        {x} ×ˢ (Set.univ : Set ℝ)} =
      {ω |
        X ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω)) (horizontalStrip L) ω).untopD 0) ω =
          x} := by
    ext ω; simp
  have hset2 : {z : PlanarWalkSpace | planarStripExitPos L c lam x y 3 z ∈
        {x} ×ˢ (Set.univ : Set ℝ)} =
      {z : PlanarWalkSpace | (planarStripExitPos L c lam x y 3 z).1 = x} := by
    ext z; simp
  rw [hset1, hset2] at h1
  exact h1.trans h2

end SingularAtomDecomposition

/-! ### 2. Continuous Component Measure `u₃*` and Fourier Decomposition -/

section ContinuousComponentDecomposition

/-- Event `N(y / c) > 0` (`T₀ ≤ y / c`) that at least one change of direction occurs before the
direct vertical arrival time `t* = y / c` (`L566`). -/
@[expose] noncomputable def planarStripTurnBeforeDirectSet (c lam y : ℝ) : Set PlanarWalkSpace :=
  {z | planarInterarrivals lam z.1 0 ≤ Real.toNNReal (y / c)}

private lemma measurableSet_turnBeforeDirect (c lam y : ℝ) :
    MeasurableSet (planarStripTurnBeforeDirectSet c lam y) :=
  measurableSet_le (measurable_planarInterarrivals lam 0 |>.comp measurable_fst) measurable_const

/-- Conditional lower-boundary exit measure `u₃*(x, y; dz)` given `N(y / c) > 0` (`T₀ ≤ y / c`)
for initial downward direction `d₃` (`L566`, `\label{singularexplicit}`). -/
@[expose] noncomputable def planarStripLowerExitContMeasure (L c lam x y : ℝ) : Measure ℝ :=
  ((planarWalkProb[|planarStripTurnBeforeDirectSet c lam y]).restrict
      {z | (planarStripExitPos L c lam x y 3 z).2 = 0}).map
    fun z ↦ (planarStripExitPos L c lam x y 3 z).1

theorem planarStripLowerExitContMeasure_def (L c lam x y : ℝ) :
    planarStripLowerExitContMeasure L c lam x y =
      ((planarWalkProb[|planarStripTurnBeforeDirectSet c lam y]).restrict
          {z | (planarStripExitPos L c lam x y 3 z).2 = 0}).map
        fun z ↦ (planarStripExitPos L c lam x y 3 z).1 := rfl

instance instIsFiniteMeasurePlanarStripLowerExitContMeasure (L c lam x y : ℝ) :
    IsFiniteMeasure (planarStripLowerExitContMeasure L c lam x y) := by
  rw [planarStripLowerExitContMeasure_def]
  infer_instance

private lemma planarWalkProb_turnBeforeDirect_compl {c lam y : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hy0 : 0 ≤ y) :
    planarWalkProb (planarStripTurnBeforeDirectSet c lam y)ᶜ =
      ENNReal.ofReal (Real.exp (-(lam * y) / c)) := by
  have heq : (planarStripTurnBeforeDirectSet c lam y)ᶜ =
      {z : PlanarWalkSpace | Real.toNNReal (y / c) < planarInterarrivals lam z.1 0} := by
    ext z; simp [planarStripTurnBeforeDirectSet, not_le]
  rw [heq, ← ofReal_measureReal, planarStripDirectDownProb_eq_exp hc hlam hy0]

private lemma planarWalkProb_turnBeforeDirect {c lam y : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hy0 : 0 ≤ y) :
    planarWalkProb (planarStripTurnBeforeDirectSet c lam y) =
      ENNReal.ofReal (1 - Real.exp (-(lam * y) / c)) := by
  have hmc := (measurableSet_turnBeforeDirect c lam y).compl
  have hcompl := measure_compl hmc (measure_ne_top planarWalkProb _)
  rw [compl_compl, measure_univ, planarWalkProb_turnBeforeDirect_compl hc hlam hy0] at hcompl
  rw [hcompl, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_nonneg _)]

theorem planarStripLowerExitContMeasure_shift (L c lam x y : ℝ) :
    planarStripLowerExitContMeasure L c lam x y =
      (planarStripLowerExitContMeasure L c lam 0 y).map (· + x) := by
  have hS : {z : PlanarWalkSpace | (planarStripExitPos L c lam x y 3 z).2 = 0} =
      {z : PlanarWalkSpace | (planarStripExitPos L c lam 0 y 3 z).2 = 0} := by
    ext z; simp only [Set.mem_ofPred_eq]; rw [planarStripExitPos_add_x_aux]
  have hm0 : Measurable fun z : PlanarWalkSpace ↦ (planarStripExitPos L c lam 0 y 3 z).1 :=
    measurable_fst.comp (measurable_planarStripExitPos L c lam 0 y 3)
  have hfun : (fun z : PlanarWalkSpace ↦ (planarStripExitPos L c lam x y 3 z).1) =
      (· + x) ∘ fun z : PlanarWalkSpace ↦ (planarStripExitPos L c lam 0 y 3 z).1 := by
    ext z; simp only [Function.comp_apply]; rw [planarStripExitPos_add_x_aux]; dsimp only; ring
  rw [planarStripLowerExitContMeasure_def, planarStripLowerExitContMeasure_def, hS, hfun,
    Measure.map_map (by fun_prop : Measurable (· + x)) hm0]

/-- The continuous component measure `u₃*` has zero atoms for `0 < y ≤ L` (`L565`). -/
theorem planarStripLowerExitContMeasure_singleton {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) (z₀ : ℝ) :
    planarStripLowerExitContMeasure L c lam x y {z₀} = 0 := by
  have hm1 : Measurable fun z : PlanarWalkSpace ↦ (planarStripExitPos L c lam x y 3 z).1 :=
    measurable_fst.comp (measurable_planarStripExitPos L c lam x y 3)
  rw [planarStripLowerExitContMeasure_def,
    Measure.map_apply hm1 (measurableSet_singleton z₀),
    Measure.restrict_apply (hm1 (measurableSet_singleton z₀)),
    ProbabilityTheory.cond_apply (measurableSet_turnBeforeDirect c lam y)]
  have hsub : planarStripTurnBeforeDirectSet c lam y ∩
      ((fun z ↦ (planarStripExitPos L c lam x y 3 z).1) ⁻¹' {z₀} ∩
        {z | (planarStripExitPos L c lam x y 3 z).2 = 0}) ⊆
      {z | (planarStripExitPos L c lam x y 3 z).1 = z₀ ∧
        planarInterarrivals lam z.1 0 ≤ Real.toNNReal (y / c)} := by
    intro z ⟨h3, h1, _⟩; exact ⟨h1, h3⟩
  have hzero : planarWalkProb (planarStripTurnBeforeDirectSet c lam y ∩
      ((fun z ↦ (planarStripExitPos L c lam x y 3 z).1) ⁻¹' {z₀} ∩
        {z | (planarStripExitPos L c lam x y 3 z).2 = 0})) = 0 :=
    measure_mono_null hsub
      (planarWalkProb_stripExit_x_eq_and_head_le_eq_zero hL hc hlam x hy0 hyL z₀)
  rw [hzero, mul_zero]

/-- Singular + continuous measure decomposition (`\label{singularexplicit}`, L571):
for `0 < y ≤ L`, `u₃(x, y; ·) = exp(-λy/c) δ_x + (1 - exp(-λy/c)) u₃*(x, y; ·)`. -/
theorem planarStripLowerExitMeasure_three_eq_add {L c lam : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) :
    planarStripLowerExitMeasure L c lam x y 3 =
      ENNReal.ofReal (Real.exp (-(lam * y) / c)) • Measure.dirac x +
        ENNReal.ofReal (1 - Real.exp (-(lam * y) / c)) •
          planarStripLowerExitContMeasure L c lam x y := by
  let A : Set PlanarWalkSpace := planarStripTurnBeforeDirectSet c lam y
  let S : Set PlanarWalkSpace := {z | (planarStripExitPos L c lam x y 3 z).2 = 0}
  let φ : PlanarWalkSpace → ℝ := fun z ↦ (planarStripExitPos L c lam x y 3 z).1
  have hAm : MeasurableSet A := measurableSet_turnBeforeDirect c lam y
  have hSm : MeasurableSet S :=
    (measurable_snd.comp (measurable_planarStripExitPos L c lam x y 3)) (measurableSet_singleton 0)
  have hφm : Measurable φ := measurable_fst.comp (measurable_planarStripExitPos L c lam x y 3)
  have hA_pos : planarWalkProb A ≠ 0 := by
    rw [planarWalkProb_turnBeforeDirect hc hlam hy0.le, ne_eq, ENNReal.ofReal_eq_zero, not_le,
      sub_pos, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hlam hy0)) hc
  have hS_split : S = (S ∩ Aᶜ) ∪ (S ∩ A) := by
    ext z; simp only [mem_union, mem_inter_iff, mem_compl_iff]; tauto
  have hdisj : Disjoint (S ∩ Aᶜ) (S ∩ A) :=
    disjoint_iff.mpr (by ext z; simp; tauto)
  have hdirac : (planarWalkProb.restrict (S ∩ Aᶜ)).map φ =
      ENNReal.ofReal (Real.exp (-(lam * y) / c)) • Measure.dirac x := by
    ext B hB
    have hSAc : S ∩ Aᶜ = Aᶜ := by
      refine Set.inter_eq_right.mpr fun z hz ↦ ?_
      have hpos := planarStripExitPos_eq_of_direct_down (L := L) (x := x) hc hy0 hyL
        (by simpa [A, planarStripTurnBeforeDirectSet] using hz)
      simp [S, hpos]
    rw [Measure.map_apply hφm hB, Measure.restrict_apply (hφm hB), hSAc,
      Set.inter_comm _ Aᶜ, smul_apply, Measure.dirac_apply' _ hB, smul_eq_mul]
    by_cases hx : x ∈ B
    · have hpre : Aᶜ ∩ φ ⁻¹' B = Aᶜ := by
        ext z
        simp only [mem_inter_iff, mem_preimage, and_iff_left_iff_imp]
        intro hz
        have hpos := planarStripExitPos_eq_of_direct_down (L := L) (x := x) hc hy0 hyL
          (by simpa [A, planarStripTurnBeforeDirectSet] using hz)
        simpa [φ, hpos] using hx
      rw [hpre, Set.indicator_of_mem hx, Pi.one_apply, mul_one,
        planarWalkProb_turnBeforeDirect_compl hc hlam hy0.le]
    · have hpre : Aᶜ ∩ φ ⁻¹' B = ∅ := by
        ext z
        simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false]
        rintro ⟨hz, hzB⟩
        have hpos := planarStripExitPos_eq_of_direct_down (L := L) (x := x) hc hy0 hyL
          (by simpa [A, planarStripTurnBeforeDirectSet] using hz)
        exact hx (by simpa [φ, hpos] using hzB)
      rw [hpre, measure_empty, Set.indicator_of_notMem hx, mul_zero]
  have hcont : (planarWalkProb.restrict (S ∩ A)).map φ =
      ENNReal.ofReal (1 - Real.exp (-(lam * y) / c)) •
        planarStripLowerExitContMeasure L c lam x y := by
    have hSA : planarWalkProb.restrict (S ∩ A) =
        ENNReal.ofReal (1 - Real.exp (-(lam * y) / c)) •
          ((planarWalkProb[|A]).restrict S) := by
      ext E hE
      rw [Measure.restrict_apply hE, smul_apply, Measure.restrict_apply hE, smul_eq_mul,
        ProbabilityTheory.cond_apply hAm,
        ← planarWalkProb_turnBeforeDirect hc hlam hy0.le,
        ← mul_assoc, ENNReal.mul_inv_cancel hA_pos (measure_ne_top planarWalkProb A), one_mul]
      congr 1; ext z; simp only [mem_inter_iff]; tauto
    rw [hSA, Measure.map_smul _ hφm.aemeasurable, planarStripLowerExitContMeasure_def]
  rw [planarStripLowerExitMeasure_def]
  change (planarWalkProb.restrict S).map φ = _
  rw [hS_split, Measure.restrict_union hdisj (hSm.inter hAm), Measure.map_add _ _ hφm,
    hdirac, hcont]

theorem planarStripLowerExitContMeasure_univ {L c lam : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) :
    (planarStripLowerExitContMeasure L c lam x y).real Set.univ =
      (planarStripLowerProb L c lam 3 x y - Real.exp (-(lam * y) / c)) /
        (1 - Real.exp (-(lam * y) / c)) := by
  have h1m : 0 < 1 - Real.exp (-(lam * y) / c) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hlam hy0)) hc
  have hdecomp := congrArg (fun μ : Measure ℝ ↦ μ.real Set.univ)
    (planarStripLowerExitMeasure_three_eq_add hc hlam x hy0 hyL)
  rw [planarStripLowerExitMeasure_univ] at hdecomp
  change planarStripLowerProb L c lam 3 x y =
    ((ENNReal.ofReal (Real.exp (-(lam * y) / c)) • Measure.dirac x +
      ENNReal.ofReal (1 - Real.exp (-(lam * y) / c)) •
        planarStripLowerExitContMeasure L c lam x y) Set.univ).toReal at hdecomp
  rw [add_apply, smul_apply, smul_apply, measure_univ, smul_eq_mul, smul_eq_mul, mul_one,
    ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_ofReal (Real.exp_nonneg _),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal h1m.le] at hdecomp
  change planarStripLowerProb L c lam 3 x y =
    Real.exp (-(lam * y) / c) +
      (1 - Real.exp (-(lam * y) / c)) *
        (planarStripLowerExitContMeasure L c lam x y).real Set.univ at hdecomp
  exact (eq_div_iff h1m.ne').mpr (by linarith)

/-- Centered characteristic function of the continuous component exit measure `u₃*(0, y; dz)`:
`φ₃*(α, y) = ∫ e^{-i α w} u₃*(0, y; dw)` (`L572`). -/
@[expose] noncomputable def planarStripLowerContCharFun (L c lam α y : ℝ) : ℂ :=
  ∫ w : ℝ, Complex.exp (-Complex.I * α * w) ∂(planarStripLowerExitContMeasure L c lam 0 y)

theorem planarStripLowerContCharFun_def (L c lam α y : ℝ) :
    planarStripLowerContCharFun L c lam α y =
      ∫ w : ℝ, Complex.exp (-Complex.I * α * w)
        ∂(planarStripLowerExitContMeasure L c lam 0 y) := rfl

/-- Fourier decomposition of `φ₃` into singular atom + continuous component
(`\label{singularexplicitfourier}`, L573). -/
theorem planarStripLowerCharFun_three_eq_add {L c lam : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (α : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) :
    planarStripLowerCharFun L c lam α y 3 =
      ((Real.exp (-(lam * y) / c) : ℝ) : ℂ) +
        ((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ) *
          planarStripLowerContCharFun L c lam α y := by
  have h1m : 0 ≤ 1 - Real.exp (-(lam * y) / c) := by
    rw [sub_nonneg, Real.exp_le_one_iff]
    exact (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hlam hy0)) hc).le
  let f : ℝ → ℂ := fun w ↦ Complex.exp (-Complex.I * α * w)
  have hf_bound : ∀ w : ℝ, ‖f w‖ ≤ 1 := fun w ↦ by
    simp [f, Complex.norm_exp]
  have hint_dirac : Integrable f
      (ENNReal.ofReal (Real.exp (-(lam * y) / c)) • Measure.dirac (0 : ℝ)) :=
    (Integrable.of_bound (by fun_prop : Continuous f).aestronglyMeasurable 1
      (Eventually.of_forall hf_bound)).smul_measure ENNReal.ofReal_ne_top
  have hint_cont : Integrable f
      (ENNReal.ofReal (1 - Real.exp (-(lam * y) / c)) •
        planarStripLowerExitContMeasure L c lam 0 y) :=
    (Integrable.of_bound (by fun_prop : Continuous f).aestronglyMeasurable 1
      (Eventually.of_forall hf_bound)).smul_measure ENNReal.ofReal_ne_top
  rw [planarStripLowerCharFun_eq_integral_exitMeasure,
    planarStripLowerExitMeasure_three_eq_add hc hlam 0 hy0 hyL]
  change ∫ w, f w ∂(_ + _) = _
  rw [integral_add_measure hint_dirac hint_cont, integral_smul_measure, integral_smul_measure,
    integral_dirac, ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal h1m,
    Complex.real_smul, Complex.real_smul]
  simp [f, planarStripLowerContCharFun_def]

/-- Explicit Fourier transform `ũ₃*(α, y; z)` of the continuous component `u₃*(x, y; z)`
(`\label{singularexplicitfouriercontinuous}`, L574), valid for all `α : ℝ` via the continuous
extension of `stripFourierU3` at `α = 0`. -/
@[expose] noncomputable def stripFourierU3Cont (L c lam α y z : ℝ) : ℂ :=
  (stripFourierU3 L c lam α y z -
      ((Real.exp (-(lam * y) / c) : ℝ) : ℂ) * Complex.exp (Complex.I * α * z)) /
    ((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ)

theorem stripFourierU3Cont_def (L c lam α y z : ℝ) :
    stripFourierU3Cont L c lam α y z =
      (stripFourierU3 L c lam α y z -
          ((Real.exp (-(lam * y) / c) : ℝ) : ℂ) * Complex.exp (Complex.I * α * z)) /
        ((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ) := rfl

/-- Fourier decomposition `\label{singularexplicitfourier}` (L573) in terms of `stripFourierU3`
and `stripFourierU3Cont` for `0 < y`. -/
theorem stripFourierU3_eq_singular_add_cont {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (L α : ℝ) {y : ℝ} (hy0 : 0 < y) (z : ℝ) :
    stripFourierU3 L c lam α y z =
      Complex.exp (((-(lam * y) / c : ℝ) : ℂ) + Complex.I * α * z) +
        ((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ) * stripFourierU3Cont L c lam α y z := by
  have h1m_real : 1 - Real.exp (-(lam * y) / c) ≠ 0 := by
    rw [ne_eq, sub_eq_zero, eq_comm, Real.exp_eq_one_iff]
    exact (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hlam hy0)) hc).ne
  have h1m : ((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr h1m_real
  rw [stripFourierU3Cont_def, Complex.exp_add, ← Complex.ofReal_exp, mul_div_cancel₀ _ h1m]
  ring

/-- Identification of the continuous-component exit characteristic function with `ũ₃*` for ALL
`α : ℝ` (`\label{singularexplicitfouriercontinuous}`, L574). -/
theorem planarStripLowerContCharFun_eq {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (α z : ℝ) {y : ℝ} (hy0 : 0 < y) (hyL : y ≤ L) :
    Complex.exp (Complex.I * α * z) * planarStripLowerContCharFun L c lam α y =
      stripFourierU3Cont L c lam α y z := by
  have h1m_real : 1 - Real.exp (-(lam * y) / c) ≠ 0 := by
    rw [ne_eq, sub_eq_zero, eq_comm, Real.exp_eq_one_iff]
    exact (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hlam hy0)) hc).ne
  have h1m : ((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr h1m_real
  have h1 := planarStripLowerCharFun_three_eq hL hc hlam α z ⟨hy0.le, hyL⟩
  rw [planarStripLowerCharFun_three_eq_add hc hlam α hy0 hyL, mul_add] at h1
  calc Complex.exp (Complex.I * α * z) * planarStripLowerContCharFun L c lam α y
      = (((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * α * z) * planarStripLowerContCharFun L c lam α y)) /
          ((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ) :=
        (mul_div_cancel_left₀ _ h1m).symm
    _ = ((Complex.exp (Complex.I * α * z) * ((Real.exp (-(lam * y) / c) : ℝ) : ℂ) +
          Complex.exp (Complex.I * α * z) *
            (((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ) *
              planarStripLowerContCharFun L c lam α y)) -
          ((Real.exp (-(lam * y) / c) : ℝ) : ℂ) * Complex.exp (Complex.I * α * z)) /
          ((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ) := by congr 1; ring
    _ = stripFourierU3Cont L c lam α y z := by
      rw [h1]; rfl

theorem stripFourierU3Cont_neg (L c lam α y z : ℝ) :
    stripFourierU3Cont L c lam (-α) y z = star (stripFourierU3Cont L c lam α y z) := by
  rw [stripFourierU3Cont_def, stripFourierU3Cont_def, star_div₀, star_sub, star_mul,
    ← stripFourierU3_neg]
  have hexp : star (Complex.exp (Complex.I * α * z)) = Complex.exp (Complex.I * (-α : ℝ) * z) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]; ring
  have hre1 : star (((Real.exp (-(lam * y) / c) : ℝ) : ℂ)) =
      ((Real.exp (-(lam * y) / c) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hre2 : star (((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ)) =
      ((1 - Real.exp (-(lam * y) / c) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [hexp, hre1, hre2, mul_comm (Complex.exp _)]

theorem continuous_stripFourierU3Cont_alpha {L c lam y : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (hy : y ∈ Set.Icc 0 L) (z : ℝ) :
    Continuous fun α : ℝ ↦ stripFourierU3Cont L c lam α y z := by
  simp_rw [stripFourierU3Cont_def]
  exact ((continuous_stripFourierU3_alpha hL hc hlam hy z).sub
    (continuous_const.mul (by fun_prop : Continuous fun α : ℝ ↦
      Complex.exp (Complex.I * α * z)))).div_const _

end ContinuousComponentDecomposition

end Papers.arxiv_2605_05430

end
