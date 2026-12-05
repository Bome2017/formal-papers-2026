module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sheldy Ombrosi and Guillermo Rey,
"Improved weighted bounds for the strong maximal function", arXiv:2609.17246v1,
https://arxiv.org/abs/2609.17246. Original paper copyright (c) 2026 Sheldy Ombrosi and
Guillermo Rey, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.StrongMaximal.BlockTransfer
public import PaperLib.Analysis.StrongMaximal.DyadicGrid
public import PaperLib.Analysis.StrongMaximal.SliceReverseHolder
public import PaperLib.Analysis.StrongMaximal.SliceTransfer
public import PaperLib.Analysis.StrongMaximal.StrongWeight
public import Papers.arxiv_2609_17246.DyadicTwoDimStrong

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Characteristic-Independent 1D Buckley Bound and Iterated-Pair Strong Maximal Bound

This module establishes the two inductive ingredients for Corollaries 2.8 and 2.9 of
Ombrosi–Rey (`arXiv:2609.17246v1`, Section 2):

1. **Characteristic-independent 1D Buckley upper bound (`buckleyDyadicUpperBound1D`)**:
   bounding `buckleyDyadicBound1D p K` uniformly over `1 ≤ K` by a positive constant depending
   only on `1 < p`.
2. **Iterated-pair dyadic strong-type bound (`eLpNorm_iteratedPairDyadicMaximal_withDensity_le`)**:
   iterating `eLpNorm_dyadicStrongMaximal_two_le` across `⌊d / 2⌋` coordinate pairs together
   with the one-dimensional Buckley bound when `d` is odd, with exponent
   `α(d, p) = d / (p - 1) - ⌊d / 2⌋ / (2p(p - 1))`.

## Main declarations

* `Papers.arxiv_2609_17246.buckleyDyadicUpperBound1D`,
  `Papers.arxiv_2609_17246.eLpNorm_dyadicMaximal1D_withDensity_le_const`: uniform one-dimensional
  Buckley bound.
* `Papers.arxiv_2609_17246.strongAllDimsExponent`,
  `Papers.arxiv_2609_17246.weakAllDimsExponent`: the improved exponents `α` and `β`.
* `Papers.arxiv_2609_17246.iteratedPairStrongConst`,
  `Papers.arxiv_2609_17246.eLpNorm_iteratedPairDyadicMaximal_withDensity_le`: strong-type `(p, p)`
  bound for `iteratedPairDyadicMaximal`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_17246

section SliceHelpers

theorem ae_of_ae_withDensity_all {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ≥0∞} (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x)
    {P : α → Prop} (hP : ∀ᵐ x ∂(μ.withDensity w), P x) : ∀ᵐ x ∂μ, P x := by
  let S := toMeasurable (μ.withDensity w) {x | ¬ P x}
  have hS_pos : ∀ {T : Set α}, MeasurableSet T → 0 < μ T → 0 < (μ.withDensity w) T := by
    intro T hTm hT0
    rw [withDensity_apply _ hTm, lintegral_congr_ae (ae_restrict_of_ae hw_meas.ae_eq_mk),
      lintegral_pos_iff_support hw_meas.measurable_mk]
    have hae : ∀ᵐ y ∂μ.restrict T, y ∈ Function.support (hw_meas.mk w) := by
      filter_upwards [ae_restrict_of_ae hw_pos, ae_restrict_of_ae hw_meas.ae_eq_mk] with y hy hmk
      exact Function.mem_support.mpr (hmk ▸ hy.ne')
    by_contra hle
    have huniv : (μ.restrict T) univ = 0 := by
      rw [← union_compl_self (Function.support (hw_meas.mk w))]
      exact measure_union_null (nonpos_iff_eq_zero.mp (not_lt.mp hle)) (ae_iff.mp hae)
    rw [Measure.restrict_apply_univ] at huniv
    exact hT0.ne' huniv
  have hS_μ : μ S = 0 := by
    by_contra h0
    exact (hS_pos (measurableSet_toMeasurable _ _) (pos_iff_ne_zero.mpr h0)).ne'
      (by rw [measure_toMeasurable]; exact ae_iff.mp hP)
  exact (ae_iff.mpr (measure_mono_null (subset_toMeasurable _ _) hS_μ)).mono fun _ h ↦ h

private lemma measurable_comp_idx_all {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι] {m : α → ι} (hm : Measurable m)
    {ψ : ι → α → ℝ≥0∞} (hψ : ∀ k, Measurable (ψ k)) :
    Measurable fun x ↦ ψ (m x) x := by
  have heq : (fun x ↦ ψ (m x) x) = fun x ↦ ∑' k : ι, (m ⁻¹' {k}).indicator (ψ k) x := by
    ext x
    rw [tsum_eq_single (m x)]
    · simp
    · intro k hk
      simp [Ne.symm hk]
  rw [heq]
  exact Measurable.tsum fun k ↦ (hψ k).indicator (hm (measurableSet_singleton k))

private lemma measurable_iteratedPairDyadicMaximal_param_all {α : Type*} [MeasurableSpace α] :
    ∀ {d : ℕ} (𝒟 : Fin d → DyadicGrid) {g : α × (Fin d → ℝ) → ℝ≥0∞},
      Measurable g → Measurable fun p : α × (Fin d → ℝ) ↦
        iteratedPairDyadicMaximal 𝒟 (fun y ↦ g (p.1, y)) p.2
  | 0, _, _, hg => by
    simp only [iteratedPairDyadicMaximal_zero]
    exact hg
  | 1, 𝒟, g, hg => by
    simp only [iteratedPairDyadicMaximal_one, dyadicStrongMaximal_def]
    refine Measurable.iSup (ι := Fin 1 → ℤ) fun k ↦ ?_
    have hm : Measurable fun p : α × (Fin 1 → ℝ) ↦
        fun i : Fin 1 ↦ (𝒟 i).index (k i) (p.2 i) := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      refine (measurable_to_countable' fun m ↦ ?_).comp
        ((measurable_pi_apply i).comp measurable_snd)
      rw [show (𝒟 i).index (k i) ⁻¹' {m} = (𝒟 i).interval (k i) m from
        Set.ext fun _ ↦ (𝒟 i).mem_interval_iff.symm]
      exact (𝒟 i).measurableSet_interval (k i) m
    refine measurable_comp_idx_all
      (ψ := fun m (p : α × (Fin 1 → ℝ)) ↦ ⨍⁻ y in dyadicRect 𝒟 k m, ‖g (p.1, y)‖ₑ ∂volume)
      hm fun m ↦ ?_
    simp only [setLAverage_eq, ENNReal.div_eq_inv_mul]
    refine Measurable.const_mul ?_ _
    exact Measurable.lintegral_prod_right'
      (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  | d + 2, 𝒟, g, hg => by
    simp only [iteratedPairDyadicMaximal_succ_succ]
    have hcomp_eq : (fun r : (α × (Fin 2 → ℝ)) × (Fin d → ℝ) ↦
        g (r.1.1, Fin.cons (r.1.2 0) (Fin.cons (r.1.2 1) r.2))) =
        fun r ↦ g (r.1.1, (piFinTwoProdEquiv d).symm (r.1.2, r.2)) := by
      ext r
      rw [piFinTwoProdEquiv_symm_apply]
    have hcomp : Measurable fun r : (α × (Fin 2 → ℝ)) × (Fin d → ℝ) ↦
        g (r.1.1, Fin.cons (r.1.2 0) (Fin.cons (r.1.2 1) r.2)) := by
      rw [hcomp_eq]
      exact hg.comp ((measurable_fst.comp measurable_fst).prodMk
        ((piFinTwoProdEquiv d).symm.measurable.comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hinner : Measurable fun q : α × (Fin 2 → ℝ) × (Fin d → ℝ) ↦
        iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
          (fun y : Fin d → ℝ ↦ g (q.1, Fin.cons (q.2.1 0) (Fin.cons (q.2.1 1) y))) q.2.2 :=
      (measurable_iteratedPairDyadicMaximal_param_all (Fin.tail (Fin.tail 𝒟)) hcomp).comp
        ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd))
    simp only [dyadicStrongMaximal_def]
    refine Measurable.iSup (ι := Fin 2 → ℤ) fun k ↦ ?_
    have hm : Measurable fun p : α × (Fin (d + 2) → ℝ) ↦
        fun a : Fin 2 ↦ (![𝒟 0, 𝒟 1] a).index (k a) (![p.2 0, p.2 1] a) := by
      refine measurable_pi_iff.mpr fun a ↦ ?_
      fin_cases a
      · simp only [Matrix.cons_val_zero, Fin.zero_eta]
        refine (measurable_to_countable' fun m ↦ ?_).comp
          ((measurable_pi_apply (0 : Fin (d + 2))).comp measurable_snd)
        rw [show (𝒟 0).index (k 0) ⁻¹' {m} = (𝒟 0).interval (k 0) m from
          Set.ext fun _ ↦ (𝒟 0).mem_interval_iff.symm]
        exact (𝒟 0).measurableSet_interval (k 0) m
      · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_one]
        refine (measurable_to_countable' fun m ↦ ?_).comp
          ((measurable_pi_apply (1 : Fin (d + 2))).comp measurable_snd)
        rw [show (𝒟 1).index (k 1) ⁻¹' {m} = (𝒟 1).interval (k 1) m from
          Set.ext fun _ ↦ (𝒟 1).mem_interval_iff.symm]
        exact (𝒟 1).measurableSet_interval (k 1) m
    refine measurable_comp_idx_all
      (ψ := fun m (p : α × (Fin (d + 2) → ℝ)) ↦
        ⨍⁻ z in dyadicRect ![𝒟 0, 𝒟 1] k m,
          ‖iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
            (fun y : Fin d → ℝ ↦ g (p.1, Fin.cons (z 0) (Fin.cons (z 1) y)))
            (Fin.tail (Fin.tail p.2))‖ₑ ∂volume) hm fun m ↦ ?_
    simp only [setLAverage_eq, ENNReal.div_eq_inv_mul]
    refine Measurable.const_mul ?_ _
    have hjoint_eq : (fun q : (α × (Fin (d + 2) → ℝ)) × (Fin 2 → ℝ) ↦
        iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
          (fun y : Fin d → ℝ ↦ g (q.1.1, Fin.cons (q.2 0) (Fin.cons (q.2 1) y)))
          (Fin.tail (Fin.tail q.1.2))) =
        fun q ↦ iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
          (fun y : Fin d → ℝ ↦ g (q.1.1, Fin.cons (q.2 0) (Fin.cons (q.2 1) y)))
          ((piFinTwoProdEquiv d (q.1.2)).2) := by
      ext q
      rw [piFinTwoProdEquiv_apply]
    have hjoint : Measurable fun q : (α × (Fin (d + 2) → ℝ)) × (Fin 2 → ℝ) ↦
        iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
          (fun y : Fin d → ℝ ↦ g (q.1.1, Fin.cons (q.2 0) (Fin.cons (q.2 1) y)))
          (Fin.tail (Fin.tail q.1.2)) := by
      rw [hjoint_eq]
      exact hinner.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk
          ((measurable_snd.comp (piFinTwoProdEquiv d).measurable).comp
            (measurable_snd.comp measurable_fst))))
    exact Measurable.lintegral_prod_right' hjoint

private lemma ae_ae_slice_piFinTwoProd {d : ℕ} {P : (Fin (d + 2) → ℝ) → Prop}
    (hP : ∀ᵐ x : Fin (d + 2) → ℝ ∂volume, P x) :
    ∀ᵐ y : Fin d → ℝ ∂volume, ∀ᵐ z : Fin 2 → ℝ ∂volume,
      P (Fin.cons (z 0) (Fin.cons (z 1) y)) := by
  let e := piFinTwoProdEquiv d
  have he : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinTwoProdEquiv d).symm
  have h1 : ∀ᵐ q : (Fin d → ℝ) × (Fin 2 → ℝ) ∂(volume.prod volume),
      P ((MeasurableEquiv.prodComm.trans e.symm) q) :=
    (Measure.measurePreserving_swap.trans he).quasiMeasurePreserving.ae hP
  have h1' : ∀ᵐ q : (Fin d → ℝ) × (Fin 2 → ℝ) ∂(volume.prod volume),
      P (Fin.cons (q.2 0) (Fin.cons (q.2 1) q.1)) := by
    filter_upwards [h1] with q hq
    have hq_eq : (MeasurableEquiv.prodComm.trans e.symm) q =
        Fin.cons (q.2 0) (Fin.cons (q.2 1) q.1) :=
      piFinTwoProdEquiv_symm_apply d (q.2, q.1)
    rwa [hq_eq] at hq
  exact Measure.ae_ae_of_ae_prod h1'

theorem ae_slice_two_cons {d : ℕ} (𝒟 : Fin (d + 2) → DyadicGrid) {p : ℝ} (hp : 1 < p)
    {w : (Fin (d + 2) → ℝ) → ℝ≥0∞} (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w) :
    ∀ᵐ y : Fin d → ℝ ∂volume,
      let w_y : (Fin 2 → ℝ) → ℝ≥0∞ := fun z ↦ w (Fin.cons (z 0) (Fin.cons (z 1) y))
      dyadicStrongMuckenhouptConst ![𝒟 0, 𝒟 1] p w_y ≤ dyadicStrongMuckenhouptConst 𝒟 p w ∧
        IsDyadicStrongMuckenhouptWeight ![𝒟 0, 𝒟 1] p w_y := by
  filter_upwards [ae_ae_slice_piFinTwoProd (hw.ae_slice_two hp (Fin.zero_ne_one (n := d)))] with
    y hy
  obtain ⟨z₀, hz₀⟩ := hy.exists
  have hupd : ∀ z : Fin 2 → ℝ,
      Function.update (Function.update (Fin.cons (z₀ 0) (Fin.cons (z₀ 1) y)) 0 (z 0)) 1 (z 1) =
        Fin.cons (α := fun _ ↦ ℝ) (z 0) (Fin.cons (α := fun _ ↦ ℝ) (z 1) y) := by
    intro z; ext r
    refine Fin.cases ?_ (fun j ↦ ?_) r
    · simp
    · refine Fin.cases ?_ (fun k ↦ ?_) j
      · simp
      · rw [Function.update_of_ne (by simp [Fin.ext_iff]),
          Function.update_of_ne (by simp [Fin.ext_iff])]; rfl
  simpa only [hupd] using hz₀

private lemma dyadicStrongMuckenhouptConst_reindex {d m : ℕ} (σ : Fin d ≃ Fin m)
    (𝒟₁ : Fin m → DyadicGrid) (p : ℝ) (w₁ : (Fin m → ℝ) → ℝ≥0∞) :
    dyadicStrongMuckenhouptConst (fun a ↦ 𝒟₁ (σ a)) p (fun y ↦ w₁ (fun b ↦ y (σ.symm b))) =
      dyadicStrongMuckenhouptConst 𝒟₁ p w₁ := by
  let e : (Fin d → ℝ) ≃ᵐ (Fin m → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ) σ
  have he : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin m ↦ ℝ) σ
  have hpi : ∀ (y : Fin d → ℝ) (b : Fin m), e y b = y (σ.symm b) := by
    intro y b
    conv_lhs => rw [← σ.apply_symm_apply b]
    dsimp [e]
    rw [MeasurableEquiv.coe_piCongrLeft]
    exact Equiv.piCongrLeft_apply_apply (fun _ : Fin m ↦ ℝ) σ y (σ.symm b)
  have hpre : ∀ (k' m' : Fin m → ℤ),
      e ⁻¹' dyadicRect 𝒟₁ k' m' =
        dyadicRect (fun a ↦ 𝒟₁ (σ a)) (fun a ↦ k' (σ a)) (fun a ↦ m' (σ a)) := by
    intro k' m'
    ext y
    simp only [mem_preimage, mem_dyadicRect_iff]
    refine ⟨fun h a ↦ ?_, fun h b ↦ ?_⟩
    · simpa [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply] using h (σ a)
    · have ha := h (σ.symm b)
      rw [σ.apply_symm_apply] at ha
      rwa [hpi]
  have havg : ∀ (k' m' : Fin m → ℤ) (g : (Fin m → ℝ) → ℝ≥0∞),
      (⨍⁻ y in dyadicRect (fun a ↦ 𝒟₁ (σ a)) (fun a ↦ k' (σ a)) (fun a ↦ m' (σ a)),
          g (e y) ∂volume) =
        ⨍⁻ x in dyadicRect 𝒟₁ k' m', g x ∂volume := by
    intro k' m' g
    have hvol : volume (dyadicRect (fun a ↦ 𝒟₁ (σ a)) (fun a ↦ k' (σ a)) (fun a ↦ m' (σ a))) =
        volume (dyadicRect 𝒟₁ k' m') := by
      rw [← hpre k' m', he.measure_preimage (measurableSet_dyadicRect 𝒟₁ k' m').nullMeasurableSet]
    simp only [setLAverage_eq, hvol]
    congr 1
    rw [← hpre k' m', he.setLIntegral_comp_preimage_emb e.measurableEmbedding g]
  have hrect_eq : ∀ k' m' : Fin m → ℤ,
      (⨍⁻ y in dyadicRect (fun a ↦ 𝒟₁ (σ a)) (fun a ↦ k' (σ a)) (fun a ↦ m' (σ a)),
          (fun z ↦ w₁ (fun b ↦ z (σ.symm b))) y ∂volume) *
        (⨍⁻ y in dyadicRect (fun a ↦ 𝒟₁ (σ a)) (fun a ↦ k' (σ a)) (fun a ↦ m' (σ a)),
          (fun z ↦ w₁ (fun b ↦ z (σ.symm b))) y ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1) =
      (⨍⁻ x in dyadicRect 𝒟₁ k' m', w₁ x ∂volume) *
        (⨍⁻ x in dyadicRect 𝒟₁ k' m', w₁ x ^ (-(1 / (p - 1))) ∂volume) ^ (p - 1) := by
    intro k' m'
    have h1 := havg k' m' w₁
    have h2 := havg k' m' (fun x ↦ w₁ x ^ (-(1 / (p - 1))))
    have he1 : (fun y ↦ w₁ (e y)) = fun y ↦ w₁ (fun b ↦ y (σ.symm b)) := by
      ext y; congr 1; ext b; exact hpi y b
    have he2 : (fun y ↦ w₁ (e y) ^ (-(1 / (p - 1)))) =
        fun y ↦ w₁ (fun b ↦ y (σ.symm b)) ^ (-(1 / (p - 1))) := by
      ext y; congr 2; ext b; exact hpi y b
    rw [he1] at h1
    rw [he2] at h2
    rw [h1, h2]
  refine le_antisymm ?_ ?_
  · refine dyadicStrongMuckenhouptConst_le_iff.mpr fun k m₀ ↦ ?_
    have hk : (fun a ↦ (k ∘ σ.symm) (σ a)) = k := by ext a; simp
    have hm : (fun a ↦ (m₀ ∘ σ.symm) (σ a)) = m₀ := by ext a; simp
    have hr := hrect_eq (k ∘ σ.symm) (m₀ ∘ σ.symm)
    rw [hk, hm] at hr
    rw [hr]
    exact mul_rpow_setLAverage_dyadicRect_le 𝒟₁ p w₁ _ _
  · refine dyadicStrongMuckenhouptConst_le_iff.mpr fun k' m' ↦ ?_
    rw [← hrect_eq k' m']
    exact mul_rpow_setLAverage_dyadicRect_le (fun a ↦ 𝒟₁ (σ a)) p _ _ _

theorem ae_slice_tail_cons {d : ℕ} (𝒟 : Fin (d + 2) → DyadicGrid) {p : ℝ} (hp : 1 < p)
    {w : (Fin (d + 2) → ℝ) → ℝ≥0∞} (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w) :
    ∀ᵐ z : Fin 2 → ℝ ∂volume,
      let w_z : (Fin d → ℝ) → ℝ≥0∞ := fun y ↦ w (Fin.cons (z 0) (Fin.cons (z 1) y))
      dyadicStrongMuckenhouptConst (Fin.tail (Fin.tail 𝒟)) p w_z ≤
          dyadicStrongMuckenhouptConst 𝒟 p w ∧
        IsDyadicStrongMuckenhouptWeight (Fin.tail (Fin.tail 𝒟)) p w_z := by
  let P : Fin (d + 2) → Prop := fun k ↦ 2 ≤ (k : ℕ)
  let e_tail : {k : Fin (d + 2) // P k} ≃ Fin d :=
    { toFun := fun a ↦ ⟨(a.1 : ℕ) - 2, by omega⟩
      invFun := fun j ↦ ⟨j.succ.succ, by simp [P]⟩
      left_inv := fun a ↦ by ext; simp; have := a.2; dsimp [P] at this; omega
      right_inv := fun j ↦ by ext; simp }
  let e_head : {k : Fin (d + 2) // ¬ P k} ≃ Fin 2 :=
    { toFun := fun a ↦ ⟨(a.1 : ℕ), by have := a.2; dsimp [P] at this; omega⟩
      invFun := fun b ↦ ⟨⟨(b : ℕ), by omega⟩, by simp [P]; omega⟩
      left_inv := fun a ↦ by ext; simp
      right_inv := fun b ↦ by ext; simp }
  let e₁ := Fintype.equivFin {k : Fin (d + 2) // P k}
  let σ : Fin d ≃ Fin (Fintype.card {k : Fin (d + 2) // P k}) :=
    e_tail.symm.trans e₁
  let ePerm : (Fin 2 → ℝ) ≃ᵐ ({k : Fin (d + 2) // ¬ P k} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : {k : Fin (d + 2) // ¬ P k} ↦ ℝ) e_head.symm
  have hePerm : MeasurePreserving ePerm volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : {k : Fin (d + 2) // ¬ P k} ↦ ℝ) e_head.symm
  filter_upwards [hePerm.quasiMeasurePreserving.ae (hw.ae_restrict_piSubtype hp P)] with z hz
  set 𝒟₁ : Fin (Fintype.card {k : Fin (d + 2) // P k}) → DyadicGrid :=
    fun a ↦ 𝒟 (e₁.symm a).1
  set w_y : (Fin (Fintype.card {k : Fin (d + 2) // P k}) → ℝ) → ℝ≥0∞ := fun y ↦
    w ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (d + 2) ↦ ℝ) P).symm
      (y ∘ e₁, ePerm z))
  have hgrid : (fun a : Fin d ↦ 𝒟₁ (σ a)) = Fin.tail (Fin.tail 𝒟) := by
    ext a
    simp [𝒟₁, σ, e_tail, e₁, Fin.tail]
  have hfn : (fun y : Fin d → ℝ ↦ w_y (fun b ↦ y (σ.symm b))) =
      fun y : Fin d → ℝ ↦ w (Fin.cons (z 0) (Fin.cons (z 1) y)) := by
    ext y
    dsimp [w_y]
    congr 1
    ext k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
      dsimp only
      rw [dite_eq_right (fun h ↦ by simp [P] at h)]
      have h0 : (⟨(0 : Fin (d + 2)), by simp [P]⟩ : {k : Fin (d + 2) // ¬ P k}) =
          e_head.symm (0 : Fin 2) := by
        ext; simp [e_head]
      rw [h0]
      dsimp [ePerm]
      rw [MeasurableEquiv.coe_piCongrLeft]
      exact Equiv.piCongrLeft_apply_apply
        (fun _ : {k : Fin (d + 2) // ¬ P k} ↦ ℝ) e_head.symm z (0 : Fin 2)
    · refine Fin.cases ?_ (fun r ↦ ?_) j
      · rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
        dsimp only
        rw [dite_eq_right (fun h ↦ by simp [P] at h)]
        have h1 : (⟨Fin.succ (0 : Fin (d + 1)), by simp [P]⟩ : {k : Fin (d + 2) // ¬ P k}) =
            e_head.symm (1 : Fin 2) := by
          ext; simp [e_head]
        rw [h1]
        dsimp [ePerm]
        rw [MeasurableEquiv.coe_piCongrLeft]
        exact Equiv.piCongrLeft_apply_apply
          (fun _ : {k : Fin (d + 2) // ¬ P k} ↦ ℝ) e_head.symm z (1 : Fin 2)
      · rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
        dsimp only
        rw [dite_eq_left (by simp [P])]
        have hσ : σ.symm (e₁ ⟨r.succ.succ, by simp [P]⟩) = r := by
          simp [σ, e_tail]
        simp [Function.comp_apply, hσ]
  dsimp only
  let eReindex : (Fin d → ℝ) ≃ᵐ (Fin (Fintype.card {k : Fin (d + 2) // P k}) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card {k : Fin (d + 2) // P k}) ↦ ℝ) σ
  have heReindex : MeasurePreserving eReindex volume volume :=
    volume_measurePreserving_piCongrLeft
      (fun _ : Fin (Fintype.card {k : Fin (d + 2) // P k}) ↦ ℝ) σ
  have hconst_eq : dyadicStrongMuckenhouptConst (fun a ↦ 𝒟₁ (σ a)) p
      (fun y ↦ w_y (fun b ↦ y (σ.symm b))) = dyadicStrongMuckenhouptConst 𝒟₁ p w_y :=
    dyadicStrongMuckenhouptConst_reindex σ 𝒟₁ p w_y
  have heRe : ∀ y : Fin d → ℝ, (fun b ↦ y (σ.symm b)) = eReindex y := by
    intro y; ext b
    conv_rhs => rw [← σ.apply_symm_apply b]
    dsimp [eReindex]
    rw [MeasurableEquiv.coe_piCongrLeft]
    exact (Equiv.piCongrLeft_apply_apply
      (fun _ : Fin (Fintype.card {k : Fin (d + 2) // P k}) ↦ ℝ) σ y (σ.symm b)).symm
  rw [← hfn, ← hgrid]
  refine ⟨hconst_eq ▸ hz.1, ?_⟩
  refine ⟨?_, ?_, hconst_eq ▸ hz.2.2.2⟩
  · have hcomp_eq : (fun y ↦ w_y (fun b ↦ y (σ.symm b))) = w_y ∘ eReindex := by
      ext y; simp [heRe]
    rw [hcomp_eq]
    exact hz.2.1.comp_quasiMeasurePreserving heReindex.quasiMeasurePreserving
  · have hpos_eq : (fun y ↦ 0 < w_y (fun b ↦ y (σ.symm b)) ∧ w_y (fun b ↦ y (σ.symm b)) < ∞) =
        fun y ↦ 0 < w_y (eReindex y) ∧ w_y (eReindex y) < ∞ := by
      ext y; simp [heRe]
    rw [hpos_eq]
    exact heReindex.quasiMeasurePreserving.ae hz.2.2.1

end SliceHelpers

/-! ### 1. Characteristic-Independent 1D Buckley Upper Bound -/

section BuckleyUpper

/-- Characteristic-independent prefactor `C_buckley(p) > 0` for the one-dimensional dyadic
strong-type `(p, p)` bound (`1 < p`), bounding `buckleyDyadicBound1D p K` uniformly for `1 ≤ K`. -/
noncomputable def buckleyDyadicUpperBound1D (p : ℝ) : ℝ :=
  (p * (2 : ℝ) ^ p / leftOpenLowerConst p) ^ ((1 : ℝ) / p) * (2 : ℝ) ^ ((p - 1) / p)

theorem buckleyDyadicUpperBound1D_def (p : ℝ) :
    buckleyDyadicUpperBound1D p =
      (p * (2 : ℝ) ^ p / leftOpenLowerConst p) ^ ((1 : ℝ) / p) * (2 : ℝ) ^ ((p - 1) / p) :=
  rfl

/-- Positivity of `buckleyDyadicUpperBound1D p` whenever `1 < p`. -/
theorem buckleyDyadicUpperBound1D_pos {p : ℝ} (hp : 1 < p) : 0 < buckleyDyadicUpperBound1D p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hlow : 0 < leftOpenLowerConst p := leftOpenLowerConst_pos hp
  rw [buckleyDyadicUpperBound1D_def]
  positivity

/-- Uniform upper bound `buckleyDyadicBound1D p K ≤ buckleyDyadicUpperBound1D p` for `1 < p` and
`1 ≤ K`. -/
theorem buckleyDyadicBound1D_le_upper {p : ℝ} (hp : 1 < p) {K : ℝ≥0} (hK : 1 ≤ K) :
    buckleyDyadicBound1D p K ≤ buckleyDyadicUpperBound1D p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : 0 < (K : ℝ) := zero_lt_one.trans_le hK1
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hq : 1 < q := hpq.symm.lt
  have hq1 : 0 < q - 1 := hpq.symm.sub_one_pos
  have hq1_eq : q - 1 = 1 / (p - 1) := by
    dsimp [q]; field_simp [hp1.ne']; ring
  let Kq : ℝ≥0 := Real.toNNReal ((K : ℝ) ^ (q - 1))
  have hKq_coe : (Kq : ℝ) = (K : ℝ) ^ (q - 1) :=
    Real.coe_toNNReal _ (Real.rpow_nonneg hK_pos.le _)
  have hKq_pos : 0 < Kq :=
    NNReal.coe_pos.mp (hKq_coe ▸ Real.rpow_pos_of_pos hK_pos _)
  let δ : ℝ := reverseHolderExponent q Kq
  have hδ_pos : 0 < δ := reverseHolderExponent_pos q hKq_pos
  let r : ℝ := 1 + (p - 1) / (1 + δ)
  have hpr_pos : 0 < p - r := by
    dsimp [r]
    rw [show p - (1 + (p - 1) / (1 + δ)) = (p - 1) * δ / (1 + δ) by
      field_simp [show 1 + δ ≠ 0 by linarith]; ring]
    positivity
  have hpr_lower : leftOpenLowerConst p * (K : ℝ) ^ (-(1 / (p - 1))) ≤ p - r := by
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hlog4_ge : (1 : ℝ) ≤ Real.log 4 := by
      have hhalf : Real.exp (1 / 2) ≤ 2 := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        rw [Real.exp_neg] at h1
        rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1
        linarith
      have hexp1 : Real.exp 1 ≤ 4 := by
        rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos (1 / 2)]
      exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hexp1)
    let u : ℝ := (2 ^ q * (Kq : ℝ))⁻¹ / 2
    have hu_pos : 0 < u :=
      div_pos (inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos two_pos q)
        (NNReal.coe_pos.mpr hKq_pos))) two_pos
    have hu_le_one : u ≤ 1 := by
      have hKq1 : (1 : ℝ) ≤ (Kq : ℝ) := hKq_coe ▸ Real.one_le_rpow hK1 hq1.le
      have h2q1 : (1 : ℝ) ≤ (2 : ℝ) ^ q := Real.one_le_rpow (by norm_num) (zero_lt_one.trans hq).le
      have hprod1 : (1 : ℝ) ≤ (2 : ℝ) ^ q * (Kq : ℝ) := one_le_mul_of_one_le_of_one_le h2q1 hKq1
      have hinv1 : ((2 : ℝ) ^ q * (Kq : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hprod1
      dsimp [u]
      linarith
    have hlog_lower : u / 2 ≤ Real.log (1 + u) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + u))
      rw [Real.log_inv] at h1
      have h2 : u / (1 + u) ≤ Real.log (1 + u) := by
        have : u / (1 + u) = 1 - (1 + u)⁻¹ := by
          field_simp [show 1 + u ≠ 0 by linarith]; ring
        linarith
      have h3 : u / 2 ≤ u / (1 + u) := by
        rw [div_le_div_iff₀ two_pos (by linarith)]
        nlinarith [mul_pos hu_pos hu_pos]
      exact h3.trans h2
    have hδ_le_one : δ ≤ 1 := by
      have hlog_le : Real.log (1 + u) ≤ u :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans_eq (by ring)
      dsimp [δ]
      rw [reverseHolderExponent_def, div_le_one (by positivity)]
      nlinarith
    have hu_eq : u = ((2 : ℝ) ^ (p / (p - 1) + 1))⁻¹ * (K : ℝ) ^ (-(1 / (p - 1))) := by
      have h2_add : (2 : ℝ) ^ (p / (p - 1) + 1) = (2 : ℝ) ^ q * 2 := by
        dsimp [q]; rw [Real.rpow_add two_pos, Real.rpow_one]
      dsimp [u]
      rw [h2_add, hKq_coe, hq1_eq, div_eq_mul_inv, mul_inv, mul_inv, Real.rpow_neg hK_pos.le]
      ring
    have hpr_eq : p - r = (p - 1) * δ / (1 + δ) := by
      dsimp [r]; field_simp [show 1 + δ ≠ 0 by linarith]; ring
    rw [hpr_eq, leftOpenLowerConst_def]
    have h1 : (p - 1) * (u / (2 * Real.log 4)) / 2 ≤ (p - 1) * δ / (1 + δ) := by
      have hδ_ge : u / (2 * Real.log 4) ≤ δ :=
        (div_div u 2 (Real.log 4)).symm.trans_le (div_le_div_of_nonneg_right hlog_lower hlog4.le)
      rw [div_le_div_iff₀ two_pos (by linarith)]
      nlinarith [mul_nonneg hp1.le (sub_nonneg.mpr hδ_ge),
        mul_nonneg hp1.le (mul_nonneg hδ_pos.le (sub_nonneg.mpr hδ_le_one))]
    refine le_trans ?_ h1
    rw [hu_eq]
    have h2pos : (2 : ℝ) ^ (p / (p - 1) + 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    field_simp [hlog4.ne', h2pos]
    norm_num
  have hlow_pos : 0 < leftOpenLowerConst p := leftOpenLowerConst_pos hp
  have hdiv_le : p * (2 : ℝ) ^ p / (p - r) ≤
      (p * (2 : ℝ) ^ p / leftOpenLowerConst p) * (K : ℝ) ^ (1 / (p - 1)) := by
    rw [div_le_iff₀ hpr_pos]
    calc p * (2 : ℝ) ^ p
        = (p * (2 : ℝ) ^ p / leftOpenLowerConst p) *
            (leftOpenLowerConst p * ((K : ℝ) ^ (-(1 / (p - 1))) * (K : ℝ) ^ (1 / (p - 1)))) := by
          rw [← Real.rpow_add hK_pos, neg_add_cancel, Real.rpow_zero, mul_one,
            div_mul_cancel₀ _ hlow_pos.ne']
      _ = ((p * (2 : ℝ) ^ p / leftOpenLowerConst p) * (K : ℝ) ^ (1 / (p - 1))) *
            (leftOpenLowerConst p * (K : ℝ) ^ (-(1 / (p - 1)))) := by ring
      _ ≤ ((p * (2 : ℝ) ^ p / leftOpenLowerConst p) * (K : ℝ) ^ (1 / (p - 1))) * (p - r) :=
          mul_le_mul_of_nonneg_left hpr_lower (by positivity)
  have hfactor1 : (p * (2 : ℝ) ^ p / (p - r)) ^ ((1 : ℝ) / p) ≤
      (p * (2 : ℝ) ^ p / leftOpenLowerConst p) ^ ((1 : ℝ) / p) *
        (K : ℝ) ^ (1 / (p * (p - 1))) := by
    refine (Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hK_pos.le]
    congr 2
    field_simp [hp_pos.ne', hp1.ne']
  have hfactor2 : (2 : ℝ) ^ ((p - 1) / (p * (1 + δ))) ≤ (2 : ℝ) ^ ((p - 1) / p) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [div_le_div_iff₀ (by positivity) hp_pos]
    nlinarith [mul_nonneg (mul_nonneg hp1.le hp_pos.le) hδ_pos.le]
  rw [buckleyDyadicBound1D_def, buckleyDyadicUpperBound1D_def]
  dsimp only [q, Kq, δ, r]
  calc (p * (2 : ℝ) ^ p / (p - r)) ^ ((1 : ℝ) / p) * (2 : ℝ) ^ ((p - 1) / (p * (1 + δ))) *
        (K : ℝ) ^ (1 / p - 1 / (p - 1))
      ≤ ((p * (2 : ℝ) ^ p / leftOpenLowerConst p) ^ ((1 : ℝ) / p) *
          (K : ℝ) ^ (1 / (p * (p - 1)))) *
          (2 : ℝ) ^ ((p - 1) / p) * (K : ℝ) ^ (1 / p - 1 / (p - 1)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hfactor1 hfactor2 (by positivity) (by positivity))
          (by positivity)
    _ = ((p * (2 : ℝ) ^ p / leftOpenLowerConst p) ^ ((1 : ℝ) / p) * (2 : ℝ) ^ ((p - 1) / p)) *
          ((K : ℝ) ^ (1 / (p * (p - 1))) * (K : ℝ) ^ (1 / p - 1 / (p - 1))) := by ring
    _ = (p * (2 : ℝ) ^ p / leftOpenLowerConst p) ^ ((1 : ℝ) / p) * (2 : ℝ) ^ ((p - 1) / p) := by
        rw [← Real.rpow_add hK_pos,
          show 1 / (p * (p - 1)) + (1 / p - 1 / (p - 1)) = 0 by
            field_simp [hp_pos.ne', hp1.ne']; ring,
          Real.rpow_zero, mul_one]

/-- One-dimensional dyadic strong-type `(p, p)` bound with characteristic-independent prefactor
`buckleyDyadicUpperBound1D p`. -/
theorem eLpNorm_dyadicMaximal1D_withDensity_le_const {G : DyadicGrid} {p : ℝ} (hp : 1 < p)
    {w : ℝ → ℝ≥0∞} (hw : IsDyadicMuckenhouptWeight1D G p w)
    {F : Type*} [NormedAddCommGroup F] (f : ℝ → F) :
    eLpNorm (dyadicMaximal1D G f) (ENNReal.ofReal p) (volume.withDensity w) ≤
      ENNReal.ofReal (buckleyDyadicUpperBound1D p) *
        dyadicMuckenhouptConst1D G p w ^ (1 / (p - 1)) *
        eLpNorm f (ENNReal.ofReal p) (volume.withDensity w) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨K, hK⟩ := WithTop.ne_top_iff_exists.mp hw.2.2.ne
  have hK1 : 1 ≤ K :=
    ENNReal.coe_le_coe.mp ((one_le_dyadicMuckenhouptConst1D hp hw.1 hw.2.1).trans hK.symm.le)
  refine (eLpNorm_dyadicMaximal1D_withDensity_le hp hw hK.symm.le f).trans
    (mul_le_mul_left ?_ (eLpNorm f (ENNReal.ofReal p) (volume.withDensity w)))
  rw [← hK]
  change ENNReal.ofReal (buckleyDyadicBound1D p K * (K : ℝ) ^ (1 / (p - 1))) ≤
    ENNReal.ofReal (buckleyDyadicUpperBound1D p) * (K : ℝ≥0∞) ^ (1 / (p - 1))
  rw [← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_pos (NNReal.coe_pos.mpr (zero_lt_one.trans_le hK1)),
    ← ENNReal.ofReal_mul (buckleyDyadicUpperBound1D_pos hp).le]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (buckleyDyadicBound1D_le_upper hp hK1) (by positivity))

end BuckleyUpper

/-! ### 2. Exponents and Iterated-Pair Strong-Type `(p, p)` Bound -/

section IteratedPairStrong

/-- Improved strong-type `(p, p)` exponent
`α(d, p) = d / (p - 1) - ⌊d / 2⌋ / (2p(p - 1))` (`arXiv:2609.17246v1`, Theorem 1.1 and
Corollary 2.8). -/
noncomputable def strongAllDimsExponent (d : ℕ) (p : ℝ) : ℝ :=
  (d : ℝ) / (p - 1) - ((d / 2 : ℕ) : ℝ) / (2 * p * (p - 1))

theorem strongAllDimsExponent_def (d : ℕ) (p : ℝ) :
    strongAllDimsExponent d p =
      (d : ℝ) / (p - 1) - ((d / 2 : ℕ) : ℝ) / (2 * p * (p - 1)) :=
  rfl

/-- At `d = 2, p = 2`, `strongAllDimsExponent 2 2 = 7 / 4`. -/
theorem strongAllDimsExponent_two_two : strongAllDimsExponent 2 2 = 7 / 4 := by
  rw [strongAllDimsExponent_def]
  norm_num

/-- Improved weak-type `(p, p)` exponent
`β(d, p) = 1 / p + (d - 1) / (p - 1) - ⌊d / 2⌋ / (2p(p - 1))` (`arXiv:2609.17246v1`, Theorem 1.2
and Corollary 2.9). -/
noncomputable def weakAllDimsExponent (d : ℕ) (p : ℝ) : ℝ :=
  1 / p + ((d : ℝ) - 1) / (p - 1) - ((d / 2 : ℕ) : ℝ) / (2 * p * (p - 1))

theorem weakAllDimsExponent_def (d : ℕ) (p : ℝ) :
    weakAllDimsExponent d p =
      1 / p + ((d : ℝ) - 1) / (p - 1) - ((d / 2 : ℕ) : ℝ) / (2 * p * (p - 1)) :=
  rfl

/-- At `d = 2, p = 2`, `weakAllDimsExponent 2 2 = 5 / 4`. -/
theorem weakAllDimsExponent_two_two : weakAllDimsExponent 2 2 = 5 / 4 := by
  rw [weakAllDimsExponent_def]
  norm_num

/-- Relation between `strongAllDimsExponent` and `weakAllDimsExponent`:
`weakAllDimsExponent d p * p = (2 + 1 / (2 * (p - 1))) + strongAllDimsExponent (d - 2) p * p`
for `2 ≤ d`. -/
theorem weakAllDimsExponent_mul_eq {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 1 < p) :
    weakAllDimsExponent d p * p =
      (2 + 1 / (2 * (p - 1))) + strongAllDimsExponent (d - 2) p * p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [weakAllDimsExponent_def, strongAllDimsExponent_def, Nat.add_sub_cancel_left]
  have hdiv : (2 + m) / 2 = m / 2 + 1 := by omega
  have hcast_d : ((2 + m : ℕ) : ℝ) = 2 + (m : ℝ) := by push_cast; ring
  rw [hdiv, hcast_d]
  push_cast
  field_simp [hp_pos.ne', hp1.ne']
  ring

/-- Recursive prefactor `C_strong(d, p) > 0` for the `d`-dimensional iterated-pair dyadic maximal
operator (`arXiv:2609.17246v1`, Corollary 2.8). -/
noncomputable def iteratedPairStrongConst : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, p => buckleyDyadicUpperBound1D p
  | d + 2, p => strongDyadicTwoDimConst p * iteratedPairStrongConst d p

/-- Strict positivity of `iteratedPairStrongConst d p` for every `d : ℕ` and `1 < p`. -/
theorem iteratedPairStrongConst_pos :
    ∀ (d : ℕ) {p : ℝ}, 1 < p → 0 < iteratedPairStrongConst d p
  | 0, _, _ => zero_lt_one
  | 1, _, hp => buckleyDyadicUpperBound1D_pos hp
  | d + 2, _, hp =>
    mul_pos (strongDyadicTwoDimConst_pos hp) (iteratedPairStrongConst_pos d hp)

private lemma eLpNorm_iteratedPairDyadicMaximal_one_le
    (𝒟 : Fin 1 → DyadicGrid) {p : ℝ} (hp : 1 < p)
    {w : (Fin 1 → ℝ) → ℝ≥0∞} (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w)
    {f : (Fin 1 → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    eLpNorm (iteratedPairDyadicMaximal 𝒟 f) (ENNReal.ofReal p) (volume.withDensity w) ≤
      ENNReal.ofReal (iteratedPairStrongConst 1 p) *
        dyadicStrongMuckenhouptConst 𝒟 p w ^ strongAllDimsExponent 1 p *
        eLpNorm f (ENNReal.ofReal p) (volume.withDensity w) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hpt : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hexp : strongAllDimsExponent 1 p = 1 / (p - 1) := by
    rw [strongAllDimsExponent_def]; norm_num
  have h1 : iteratedPairDyadicMaximal 𝒟 f = dyadicStrongMaximal 𝒟 f :=
    funext (iteratedPairDyadicMaximal_one 𝒟 f)
  have hC1 : iteratedPairStrongConst 1 p = buckleyDyadicUpperBound1D p := rfl
  rw [h1, hC1, hexp]
  let ν : Measure (Fin 1 → ℝ) := volume.withDensity w
  rcases eq_or_ne (∫⁻ x, f x ^ p ∂ν) ∞ with hftop | hffin
  · have hfnorm : eLpNorm f (ENNReal.ofReal p) ν = ∞ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
          (hf.aemeasurable.mono_ac (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable,
        ENNReal.toReal_ofReal hp_pos.le]
      simp only [eNorm_eq_self]
      change (∫⁻ x, f x ^ p ∂ν) ^ (1 / p) = ∞
      rw [hftop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos)]
    have hAw_pos : 0 < dyadicStrongMuckenhouptConst 𝒟 p w :=
      zero_lt_one.trans_le (one_le_dyadicStrongMuckenhouptConst hp hw.1 hw.2.1)
    have hCpos : (0 : ℝ≥0∞) < ENNReal.ofReal (buckleyDyadicUpperBound1D p) *
        dyadicStrongMuckenhouptConst 𝒟 p w ^ (1 / (p - 1)) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (buckleyDyadicUpperBound1D_pos hp)).ne'
        (ENNReal.rpow_pos hAw_pos hw.2.2.ne).ne'
    change eLpNorm (dyadicStrongMaximal 𝒟 f) (ENNReal.ofReal p) ν ≤
      ENNReal.ofReal (buckleyDyadicUpperBound1D p) *
        dyadicStrongMuckenhouptConst 𝒟 p w ^ (1 / (p - 1)) *
        eLpNorm f (ENNReal.ofReal p) ν
    rw [hfnorm, ENNReal.mul_top hCpos.ne']
    exact le_top
  have hf_fin_ν : ∀ᵐ x ∂ν, f x ≠ ∞ := by
    filter_upwards [ae_lt_top (hf.pow_const p) hffin] with x hx htop
    rw [htop, ENNReal.top_rpow_of_pos hp_pos] at hx
    exact lt_irrefl ∞ hx
  have hf_fin_vol : ∀ᵐ x ∂volume, f x ≠ ∞ :=
    ae_of_ae_withDensity_all hw.1 (hw.2.1.mono fun _ h ↦ h.1) hf_fin_ν
  have hw1 : IsDyadicMuckenhouptWeight1D (𝒟 0) p (fun t : ℝ ↦ w (fun _ ↦ t)) :=
    (isDyadicStrongMuckenhouptWeight_fin_one_iff 𝒟 p w).mp hw
  have hK1 : dyadicMuckenhouptConst1D (𝒟 0) p (fun t : ℝ ↦ w (fun _ ↦ t)) =
      dyadicStrongMuckenhouptConst 𝒟 p w :=
    (dyadicStrongMuckenhouptConst_fin_one_eq 𝒟 p w).symm
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hf_slice_fin : ∀ᵐ t : ℝ ∂volume, f (fun _ ↦ t) ≠ ∞ :=
    he.symm.quasiMeasurePreserving.ae hf_fin_vol
  let f_real : ℝ → ℝ := fun t ↦ (f (fun _ ↦ t)).toReal
  have hf_real_meas : Measurable f_real := (hf.comp e.symm.measurable).ennreal_toReal
  have hnorm_eq : ∀ g : (Fin 1 → ℝ) → ℝ≥0∞, Measurable g →
      eLpNorm g (ENNReal.ofReal p) (volume.withDensity w) =
        eLpNorm (fun t : ℝ ↦ g (fun _ ↦ t)) (ENNReal.ofReal p)
          (volume.withDensity fun t : ℝ ↦ w (fun _ ↦ t)) := by
    intro g hg
    change eLpNorm g (ENNReal.ofReal p) (volume.withDensity w) =
      eLpNorm (g ∘ e.symm) (ENNReal.ofReal p) (volume.withDensity fun t : ℝ ↦ w (fun _ ↦ t))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
        (hg.aemeasurable.mono_ac (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
        ((hg.comp e.symm.measurable).aemeasurable.mono_ac
          (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le]
    simp only [eNorm_eq_self]
    congr 1
    rw [lintegral_withDensity_eq_lintegral_mul₀ hw.1 (hg.pow_const p).aemeasurable,
      lintegral_withDensity_eq_lintegral_mul₀ hw1.1
        ((hg.comp e.symm.measurable).pow_const p).aemeasurable,
      ← he.symm.lintegral_comp_emb e.symm.measurableEmbedding]
    rfl
  have hM_meas : Measurable (dyadicStrongMaximal 𝒟 f) := measurable_dyadicStrongMaximal 𝒟 f
  have hM_slice : (fun t : ℝ ↦ dyadicStrongMaximal 𝒟 f (fun _ ↦ t)) =
      dyadicMaximal1D (𝒟 0) f_real := by
    ext t
    rw [dyadicStrongMaximal_fin_one_eq]
    simp only [dyadicMaximal1D_def, setLAverage_eq]
    congr 1; ext k; congr 1
    refine lintegral_congr_ae ((ae_restrict_of_ae hf_slice_fin).mono fun s hs ↦ ?_)
    dsimp [f_real]
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hs]
  have hf_slice_norm :
      eLpNorm (fun t : ℝ ↦ f (fun _ ↦ t)) (ENNReal.ofReal p)
          (volume.withDensity fun t : ℝ ↦ w (fun _ ↦ t)) =
        eLpNorm f_real (ENNReal.ofReal p)
          (volume.withDensity fun t : ℝ ↦ w (fun _ ↦ t)) := by
    have hcomp_f : (fun t : ℝ ↦ f (fun _ ↦ t)) = f ∘ e.symm := rfl
    rw [hcomp_f]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
        ((hf.comp e.symm.measurable).aemeasurable.mono_ac
          (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf_real_meas.aestronglyMeasurable]
    rw [ENNReal.toReal_ofReal hp_pos.le]
    simp only [eNorm_eq_self]
    congr 1
    have hf_slice_w : ∀ᵐ s ∂(volume.withDensity fun t : ℝ ↦ w (fun _ ↦ t)),
        f (fun _ ↦ s) ≠ ∞ :=
      ae_iff.mpr (withDensity_absolutelyContinuous _ _ (ae_iff.mp hf_slice_fin))
    refine lintegral_congr_ae (hf_slice_w.mono fun s hs ↦ ?_)
    dsimp [f_real]
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hs]
    rfl
  rw [hnorm_eq _ hM_meas, hnorm_eq _ hf, hM_slice, hf_slice_norm, ← hK1]
  exact eLpNorm_dyadicMaximal1D_withDensity_le_const hp hw1 f_real

private lemma eLpNorm_iteratedPairDyadicMaximal_succ_succ_le {d : ℕ}
    (ih : ∀ (𝒟' : Fin d → DyadicGrid) {p : ℝ}, 1 < p →
      ∀ {w' : (Fin d → ℝ) → ℝ≥0∞}, IsDyadicStrongMuckenhouptWeight 𝒟' p w' →
        ∀ {f' : (Fin d → ℝ) → ℝ≥0∞}, Measurable f' →
          eLpNorm (iteratedPairDyadicMaximal 𝒟' f') (ENNReal.ofReal p) (volume.withDensity w') ≤
            ENNReal.ofReal (iteratedPairStrongConst d p) *
              dyadicStrongMuckenhouptConst 𝒟' p w' ^ strongAllDimsExponent d p *
              eLpNorm f' (ENNReal.ofReal p) (volume.withDensity w'))
    (𝒟 : Fin (d + 2) → DyadicGrid) {p : ℝ} (hp : 1 < p)
    {w : (Fin (d + 2) → ℝ) → ℝ≥0∞} (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w)
    {f : (Fin (d + 2) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    eLpNorm (iteratedPairDyadicMaximal 𝒟 f) (ENNReal.ofReal p) (volume.withDensity w) ≤
      ENNReal.ofReal (iteratedPairStrongConst (d + 2) p) *
        dyadicStrongMuckenhouptConst 𝒟 p w ^ strongAllDimsExponent (d + 2) p *
        eLpNorm f (ENNReal.ofReal p) (volume.withDensity w) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hpt : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hAw_ge1 : 1 ≤ dyadicStrongMuckenhouptConst 𝒟 p w :=
    one_le_dyadicStrongMuckenhouptConst hp hw.1 hw.2.1
  have hAw_pos : 0 < dyadicStrongMuckenhouptConst 𝒟 p w := zero_lt_one.trans_le hAw_ge1
  have hexp_nonneg : 0 ≤ strongAllDimsExponent d p := by
    rw [strongAllDimsExponent_def]
    have hhalf : ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.div_le_self d 2
    have h1 : ((d / 2 : ℕ) : ℝ) / (2 * p * (p - 1)) ≤ (d : ℝ) / (p - 1) := by
      rw [div_le_div_iff₀ (by positivity) hp1]
      have h2p : 1 ≤ 2 * p := by linarith
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (d / 2)) hp1.le,
        mul_nonneg (sub_nonneg.mpr hhalf) hp1.le]
    linarith
  let ν : Measure (Fin (d + 2) → ℝ) := volume.withDensity w
  rcases eq_or_ne (∫⁻ x, f x ^ p ∂ν) ∞ with hftop | hffin
  · have hfnorm : eLpNorm f (ENNReal.ofReal p) ν = ∞ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
          (hf.aemeasurable.mono_ac (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable,
        ENNReal.toReal_ofReal hp_pos.le]
      simp only [eNorm_eq_self]
      change (∫⁻ x, f x ^ p ∂ν) ^ (1 / p) = ∞
      rw [hftop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos)]
    have hCpos : (0 : ℝ≥0∞) < ENNReal.ofReal (iteratedPairStrongConst (d + 2) p) *
        dyadicStrongMuckenhouptConst 𝒟 p w ^ strongAllDimsExponent (d + 2) p :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (iteratedPairStrongConst_pos (d + 2) hp)).ne'
        (ENNReal.rpow_pos hAw_pos hw.2.2.ne).ne'
    change eLpNorm (iteratedPairDyadicMaximal 𝒟 f) (ENNReal.ofReal p) ν ≤
      ENNReal.ofReal (iteratedPairStrongConst (d + 2) p) *
        dyadicStrongMuckenhouptConst 𝒟 p w ^ strongAllDimsExponent (d + 2) p *
        eLpNorm f (ENNReal.ofReal p) ν
    rw [hfnorm, ENNReal.mul_top hCpos.ne']
    exact le_top
  let h_inner : (Fin (d + 2) → ℝ) → ℝ≥0∞ := fun x ↦
    iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
      (fun y : Fin d → ℝ ↦ f (Fin.cons (x 0) (Fin.cons (x 1) y)))
      (Fin.tail (Fin.tail x))
  have hh_meas : Measurable h_inner := by
    have hparam_eq : (fun q : (Fin 2 → ℝ) × (Fin d → ℝ) ↦
        iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
          (fun y : Fin d → ℝ ↦ f (Fin.cons (q.1 0) (Fin.cons (q.1 1) y))) q.2) =
        fun q ↦ iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
          (fun y : Fin d → ℝ ↦ (f ∘ (piFinTwoProdEquiv d).symm) (q.1, y)) q.2 := by
      ext q
      simp only [Function.comp_apply, piFinTwoProdEquiv_symm_apply]
    have hparam : Measurable fun q : (Fin 2 → ℝ) × (Fin d → ℝ) ↦
        iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
          (fun y : Fin d → ℝ ↦ f (Fin.cons (q.1 0) (Fin.cons (q.1 1) y))) q.2 := by
      rw [hparam_eq]
      exact measurable_iteratedPairDyadicMaximal_param_all (Fin.tail (Fin.tail 𝒟))
        (hf.comp (piFinTwoProdEquiv d).symm.measurable)
    have hcomp : h_inner = (fun q : (Fin 2 → ℝ) × (Fin d → ℝ) ↦
        iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
          (fun y : Fin d → ℝ ↦ f (Fin.cons (q.1 0) (Fin.cons (q.1 1) y))) q.2) ∘
        piFinTwoProdEquiv d := by
      ext x
      dsimp [h_inner]
      rw [piFinTwoProdEquiv_apply]
      rfl
    rw [hcomp]
    exact hparam.comp (piFinTwoProdEquiv d).measurable
  have hinner_bound :
      eLpNorm h_inner (ENNReal.ofReal p) (volume.withDensity w) ≤
        ENNReal.ofReal (iteratedPairStrongConst d p) *
          dyadicStrongMuckenhouptConst 𝒟 p w ^ strongAllDimsExponent d p *
          eLpNorm f (ENNReal.ofReal p) (volume.withDensity w) := by
    let w₀ : (Fin (d + 2) → ℝ) → ℝ≥0∞ := hw.1.mk w
    have hw₀_m : Measurable w₀ := hw.1.measurable_mk
    have hw₀_ae : w =ᵐ[volume] w₀ := hw.1.ae_eq_mk
    have hconst_w₀ : dyadicStrongMuckenhouptConst 𝒟 p w₀ = dyadicStrongMuckenhouptConst 𝒟 p w := by
      refine le_antisymm ?_ ?_
      · refine dyadicStrongMuckenhouptConst_le_iff.mpr fun k m₀ ↦ ?_
        have h1 : ⨍⁻ x in dyadicRect 𝒟 k m₀, w₀ x ∂volume =
            ⨍⁻ x in dyadicRect 𝒟 k m₀, w x ∂volume := by
          simp only [setLAverage_eq]
          congr 1; exact lintegral_congr_ae (ae_restrict_of_ae hw₀_ae.symm)
        have h2 : ⨍⁻ x in dyadicRect 𝒟 k m₀, w₀ x ^ (-(1 / (p - 1))) ∂volume =
            ⨍⁻ x in dyadicRect 𝒟 k m₀, w x ^ (-(1 / (p - 1))) ∂volume := by
          simp only [setLAverage_eq]
          congr 1
          exact lintegral_congr_ae
            ((ae_restrict_of_ae hw₀_ae.symm).mono fun x hx ↦ by dsimp only; rw [hx])
        rw [h1, h2]
        exact mul_rpow_setLAverage_dyadicRect_le 𝒟 p w k m₀
      · refine dyadicStrongMuckenhouptConst_le_iff.mpr fun k m₀ ↦ ?_
        have h1 : ⨍⁻ x in dyadicRect 𝒟 k m₀, w x ∂volume =
            ⨍⁻ x in dyadicRect 𝒟 k m₀, w₀ x ∂volume := by
          simp only [setLAverage_eq]
          congr 1; exact lintegral_congr_ae (ae_restrict_of_ae hw₀_ae)
        have h2 : ⨍⁻ x in dyadicRect 𝒟 k m₀, w x ^ (-(1 / (p - 1))) ∂volume =
            ⨍⁻ x in dyadicRect 𝒟 k m₀, w₀ x ^ (-(1 / (p - 1))) ∂volume := by
          simp only [setLAverage_eq]
          congr 1
          exact lintegral_congr_ae
            ((ae_restrict_of_ae hw₀_ae).mono fun x hx ↦ by dsimp only; rw [hx])
        rw [h1, h2]
        exact mul_rpow_setLAverage_dyadicRect_le 𝒟 p w₀ k m₀
    have hw₀ : IsDyadicStrongMuckenhouptWeight 𝒟 p w₀ := by
      refine ⟨hw₀_m.aemeasurable, ?_, hconst_w₀ ▸ hw.2.2⟩
      filter_upwards [hw.2.1, hw₀_ae] with x hx heq
      rwa [← heq]
    have hcons_meas : ∀ (z : Fin 2 → ℝ),
        Measurable fun y : Fin d → ℝ ↦
          Fin.cons (α := fun _ ↦ ℝ) (z 0) (Fin.cons (α := fun _ ↦ ℝ) (z 1) y) := by
      intro z
      have heq : (fun y : Fin d → ℝ ↦
          Fin.cons (α := fun _ ↦ ℝ) (z 0) (Fin.cons (α := fun _ ↦ ℝ) (z 1) y)) =
          fun y : Fin d → ℝ ↦ (piFinTwoProdEquiv d).symm (z, y) := by
        ext y; rw [piFinTwoProdEquiv_symm_apply]
      rw [heq]
      exact (piFinTwoProdEquiv d).symm.measurable.comp (measurable_const.prodMk measurable_id)
    have h_fubini_z : ∀ {g : (Fin (d + 2) → ℝ) → ℝ≥0∞}, Measurable g →
        ∫⁻ x, g x ∂(volume.withDensity w₀) =
          ∫⁻ z : Fin 2 → ℝ,
            ∫⁻ y : Fin d → ℝ, g (Fin.cons (z 0) (Fin.cons (z 1) y))
              ∂(volume.withDensity fun y ↦ w₀ (Fin.cons (z 0) (Fin.cons (z 1) y))) ∂volume := by
      intro g hg
      rw [lintegral_withDensity_eq_lintegral_mul _ hw₀_m hg]
      rw [← (volume_preserving_piFinTwoProdEquiv d).symm.lintegral_comp_emb
        (piFinTwoProdEquiv d).symm.measurableEmbedding]
      rw [Measure.volume_eq_prod,
        lintegral_prod (fun q : (Fin 2 → ℝ) × (Fin d → ℝ) ↦ (w₀ * g) ((piFinTwoProdEquiv d).symm q))
          ((hw₀_m.mul hg).comp (piFinTwoProdEquiv d).symm.measurable).aemeasurable]
      congr 1; ext z
      symm
      refine (lintegral_withDensity_eq_lintegral_mul _ (hw₀_m.comp (hcons_meas z))
        (hg.comp (hcons_meas z))).trans ?_
      congr 1; ext y
      simp only [Pi.mul_apply, Function.comp_apply, piFinTwoProdEquiv_symm_apply]
    let C : ℝ≥0∞ := ENNReal.ofReal (iteratedPairStrongConst d p) *
      dyadicStrongMuckenhouptConst 𝒟 p w₀ ^ strongAllDimsExponent d p
    have hC_meas : Measurable fun z : Fin 2 → ℝ ↦
        ∫⁻ y : Fin d → ℝ, f (Fin.cons (z 0) (Fin.cons (z 1) y)) ^ p
          ∂(volume.withDensity fun y ↦ w₀ (Fin.cons (z 0) (Fin.cons (z 1) y))) := by
      have hprod_m : Measurable fun q : (Fin 2 → ℝ) × (Fin d → ℝ) ↦
          w₀ ((piFinTwoProdEquiv d).symm q) * f ((piFinTwoProdEquiv d).symm q) ^ p :=
        (hw₀_m.mul (hf.pow_const p)).comp (piFinTwoProdEquiv d).symm.measurable
      have heq : (fun z : Fin 2 → ℝ ↦
          ∫⁻ y : Fin d → ℝ, f (Fin.cons (z 0) (Fin.cons (z 1) y)) ^ p
            ∂(volume.withDensity fun y ↦ w₀ (Fin.cons (z 0) (Fin.cons (z 1) y)))) =
          fun z : Fin 2 → ℝ ↦
            ∫⁻ y : Fin d → ℝ,
              w₀ ((piFinTwoProdEquiv d).symm (z, y)) *
                f ((piFinTwoProdEquiv d).symm (z, y)) ^ p ∂volume := by
        ext z
        refine (lintegral_withDensity_eq_lintegral_mul _ (hw₀_m.comp (hcons_meas z))
          ((hf.pow_const p).comp (hcons_meas z))).trans ?_
        congr 1; ext y
        simp only [Pi.mul_apply, Function.comp_apply, piFinTwoProdEquiv_symm_apply]
      rw [heq]
      exact hprod_m.lintegral_prod_right'
    have hslice_int : ∀ᵐ z : Fin 2 → ℝ ∂volume,
        ∫⁻ y : Fin d → ℝ, h_inner (Fin.cons (z 0) (Fin.cons (z 1) y)) ^ p
          ∂(volume.withDensity fun y ↦ w₀ (Fin.cons (z 0) (Fin.cons (z 1) y))) ≤
        C ^ p * ∫⁻ y : Fin d → ℝ, f (Fin.cons (z 0) (Fin.cons (z 1) y)) ^ p
          ∂(volume.withDensity fun y ↦ w₀ (Fin.cons (z 0) (Fin.cons (z 1) y))) := by
      filter_upwards [ae_slice_tail_cons 𝒟 hp hw₀] with z ⟨hz_const, hz_wt⟩
      have hfz_meas : Measurable fun y : Fin d → ℝ ↦ f (Fin.cons (z 0) (Fin.cons (z 1) y)) :=
        hf.comp (hcons_meas z)
      have hrec := ih (Fin.tail (Fin.tail 𝒟)) hp hz_wt hfz_meas
      have hslice_eq : (fun y : Fin d → ℝ ↦ h_inner (Fin.cons (z 0) (Fin.cons (z 1) y))) =
          iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
            (fun y : Fin d → ℝ ↦ f (Fin.cons (z 0) (Fin.cons (z 1) y))) := by
        ext y
        dsimp [h_inner]
        simp only [Fin.cons_zero, Fin.cons_one, Fin.tail_cons]
      have hle_C :
          eLpNorm (fun y : Fin d → ℝ ↦ h_inner (Fin.cons (z 0) (Fin.cons (z 1) y)))
              (ENNReal.ofReal p)
              (volume.withDensity fun y ↦ w₀ (Fin.cons (z 0) (Fin.cons (z 1) y))) ≤
            C * eLpNorm (fun y : Fin d → ℝ ↦ f (Fin.cons (z 0) (Fin.cons (z 1) y)))
              (ENNReal.ofReal p)
              (volume.withDensity fun y ↦ w₀ (Fin.cons (z 0) (Fin.cons (z 1) y))) := by
        rw [hslice_eq]
        refine hrec.trans (mul_le_mul_left (mul_le_mul_right ?_ _) _)
        exact ENNReal.rpow_le_rpow hz_const hexp_nonneg
      have hpow := ENNReal.rpow_le_rpow hle_C hp_pos.le
      have hh_y_meas : Measurable fun y : Fin d → ℝ ↦
          h_inner (Fin.cons (α := fun _ ↦ ℝ) (z 0) (Fin.cons (α := fun _ ↦ ℝ) (z 1) y)) :=
        hh_meas.comp (hcons_meas z)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
            (hh_y_meas.aemeasurable.mono_ac
              (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
            (hfz_meas.aemeasurable.mono_ac
              (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable,
          ENNReal.toReal_ofReal hp_pos.le,
          ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
          ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
          ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
      simpa only [eNorm_eq_self] using hpow
    have hint_all :
        ∫⁻ x, h_inner x ^ p ∂(volume.withDensity w₀) ≤
          C ^ p * ∫⁻ x, f x ^ p ∂(volume.withDensity w₀) := by
      rw [h_fubini_z (hh_meas.pow_const p), h_fubini_z (hf.pow_const p),
        ← lintegral_const_mul _ hC_meas]
      exact lintegral_mono_ae hslice_int
    have hnorm_w₀ :
        eLpNorm h_inner (ENNReal.ofReal p) (volume.withDensity w₀) ≤
          C * eLpNorm f (ENNReal.ofReal p) (volume.withDensity w₀) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
            (hh_meas.aemeasurable.mono_ac
              (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
            (hf.aemeasurable.mono_ac
              (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable,
          ENNReal.toReal_ofReal hp_pos.le]
      simp only [eNorm_eq_self]
      refine (ENNReal.rpow_le_rpow hint_all (one_div_nonneg.mpr hp_pos.le)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
        ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
    have hwd_eq : volume.withDensity w = volume.withDensity w₀ := withDensity_congr_ae hw₀_ae
    rw [hwd_eq]
    simpa only [C, hconst_w₀] using hnorm_w₀
  have hh_lt_top : ∫⁻ x, h_inner x ^ p ∂ν < ∞ := by
    have hinner_lp := hinner_bound
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
        (hh_meas.aemeasurable.mono_ac (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
        (hf.aemeasurable.mono_ac (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le] at hinner_lp
    simp only [eNorm_eq_self] at hinner_lp
    have hrpow := ENNReal.rpow_le_rpow hinner_lp hp_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hrpow
    refine lt_of_le_of_lt hrpow (ENNReal.rpow_lt_top_of_nonneg hp_pos.le ?_)
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hexp_nonneg hw.2.2.ne))
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hffin)
  have hh_fin_ν : ∀ᵐ x ∂ν, h_inner x ≠ ∞ := by
    filter_upwards [ae_lt_top (hh_meas.pow_const p) hh_lt_top.ne] with x hx htop
    rw [htop, ENNReal.top_rpow_of_pos hp_pos] at hx
    exact lt_irrefl ∞ hx
  have hh_fin_vol : ∀ᵐ x ∂volume, h_inner x ≠ ∞ :=
    ae_of_ae_withDensity_all hw.1 (hw.2.1.mono fun _ h ↦ h.1) hh_fin_ν
  let h_inner_real : (Fin (d + 2) → ℝ) → ℝ := fun x ↦ (h_inner x).toReal
  have hh_real_meas : Measurable h_inner_real := hh_meas.ennreal_toReal
  have hnorm_h_real :
      eLpNorm h_inner_real (ENNReal.ofReal p) ν = eLpNorm h_inner (ENNReal.ofReal p) ν := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hh_real_meas.aestronglyMeasurable]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
        (hh_meas.aemeasurable.mono_ac (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable]
    rw [ENNReal.toReal_ofReal hp_pos.le]
    simp only [eNorm_eq_self]
    congr 1
    refine lintegral_congr_ae (hh_fin_ν.mono fun x hx ↦ ?_)
    dsimp [h_inner_real]
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hx]
  have hM_pair_ae :
      dyadicCoordPairMaximal 𝒟 0 1 h_inner =ᵐ[volume]
        dyadicCoordPairMaximal 𝒟 0 1 h_inner_real := by
    let badY : Set (Fin d → ℝ) :=
      toMeasurable volume {y : Fin d → ℝ | ¬ ∀ᵐ z : Fin 2 → ℝ ∂volume,
        h_inner (Fin.cons (α := fun _ ↦ ℝ) (z 0) (Fin.cons (α := fun _ ↦ ℝ) (z 1) y)) ≠ ∞}
    have hbadY_m : MeasurableSet badY := measurableSet_toMeasurable _ _
    have hbadY_0 : volume badY = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.mp (ae_ae_slice_piFinTwoProd hh_fin_vol)
    have hbadX_0 : volume {x : Fin (d + 2) → ℝ |
        ¬ ∀ᵐ z : Fin 2 → ℝ ∂volume,
          h_inner (Fin.cons (α := fun _ ↦ ℝ) (z 0)
            (Fin.cons (α := fun _ ↦ ℝ) (z 1) (piFinTwoProdEquiv d x).2)) ≠ ∞} = 0 := by
      refine measure_mono_null
        (t := (piFinTwoProdEquiv d) ⁻¹' ((univ : Set (Fin 2 → ℝ)) ×ˢ badY))
        (fun x hx ↦ ?_) ?_
      · simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_univ, true_and] at hx ⊢
        exact subset_toMeasurable _ _ hx
      · rw [(volume_preserving_piFinTwoProdEquiv d).measure_preimage
          (MeasurableSet.univ.prod hbadY_m).nullMeasurableSet,
          Measure.volume_eq_prod, Measure.prod_prod, hbadY_0, mul_zero]
    have hpush : ∀ᵐ x : Fin (d + 2) → ℝ ∂volume,
        ∀ᵐ z : Fin 2 → ℝ ∂volume,
          h_inner (Fin.cons (α := fun _ ↦ ℝ) (z 0)
            (Fin.cons (α := fun _ ↦ ℝ) (z 1) (piFinTwoProdEquiv d x).2)) ≠ ∞ :=
      ae_iff.mpr hbadX_0
    filter_upwards [hpush] with x hx
    simp only [dyadicCoordPairMaximal_def, dyadicStrongMaximal_def, setLAverage_eq]
    congr 1; ext k; congr 1
    refine lintegral_congr_ae ((ae_restrict_of_ae hx).mono fun z hz ↦ ?_)
    have hupd : Function.update (Function.update x 0 (z 0)) 1 (z 1) =
        Fin.cons (α := fun _ ↦ ℝ) (z 0)
          (Fin.cons (α := fun _ ↦ ℝ) (z 1) (piFinTwoProdEquiv d x).2) := by
      ext r
      refine Fin.cases ?_ (fun j ↦ ?_) r
      · simp
      · refine Fin.cases ?_ (fun s ↦ ?_) j
        · simp
        · rw [Function.update_of_ne (by simp [Fin.ext_iff]),
            Function.update_of_ne (by simp [Fin.ext_iff]), piFinTwoProdEquiv_apply]
          rfl
    dsimp only
    rw [hupd]
    dsimp [h_inner_real]
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hz]
  have houter :
      eLpNorm (dyadicCoordPairMaximal 𝒟 0 1 h_inner) (ENNReal.ofReal p) (volume.withDensity w) ≤
        ENNReal.ofReal (strongDyadicTwoDimConst p) *
          dyadicStrongMuckenhouptConst 𝒟 p w ^ strongDyadicTwoDimExp p *
          eLpNorm h_inner (ENNReal.ofReal p) (volume.withDensity w) := by
    rw [eLpNorm_congr_ae (withDensity_absolutelyContinuous _ _ hM_pair_ae), ← hnorm_h_real]
    refine eLpNorm_dyadicCoordPairMaximal_withDensity_le_of_slice 𝒟 hp_pos hw.1
      (hw.2.1.mono fun _ h ↦ h.1) hh_real_meas.aestronglyMeasurable ?_
    filter_upwards [ae_slice_two_cons 𝒟 hp hw] with y ⟨hy_const, hy_wt⟩
    have h2d := eLpNorm_dyadicStrongMaximal_two_le (𝒟 := ![𝒟 0, 𝒟 1]) hp hy_wt
      (fun z : Fin 2 → ℝ ↦ h_inner_real (Fin.cons (z 0) (Fin.cons (z 1) y)))
    have h22 : strongDyadicTwoDimExp p = strongAllDimsExponent 2 p := by
      rw [strongDyadicTwoDimExp_def, strongAllDimsExponent_def]
      norm_num
      field_simp [hp_pos.ne', hp1.ne', show -2 + p * 2 ≠ 0 by linarith]
      ring
    have hexp2 : 0 ≤ strongAllDimsExponent 2 p := by
      rw [strongAllDimsExponent_def]
      norm_num
      rw [div_eq_mul_inv (2 : ℝ) (p - 1), mul_comm (2 : ℝ) (p - 1)⁻¹]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hp1.le)
      nlinarith [inv_nonneg.mpr hp_pos.le, mul_inv_cancel₀ hp_pos.ne']
    refine h2d.trans (mul_le_mul_left (mul_le_mul_right ?_ _) _)
    rw [h22]
    exact ENNReal.rpow_le_rpow hy_const hexp2
  have hfun_eq : iteratedPairDyadicMaximal 𝒟 f = dyadicCoordPairMaximal 𝒟 0 1 h_inner :=
    funext (iteratedPairDyadicMaximal_succ_succ_eq_dyadicCoordPairMaximal 𝒟 f)
  have hexp_add : strongDyadicTwoDimExp p + strongAllDimsExponent d p =
      strongAllDimsExponent (d + 2) p := by
    rw [strongDyadicTwoDimExp_def, strongAllDimsExponent_def, strongAllDimsExponent_def,
      show (d + 2) / 2 = d / 2 + 1 by omega]
    push_cast
    field_simp [hp_pos.ne', hp1.ne']
    ring
  have hC_succ : iteratedPairStrongConst (d + 2) p =
      strongDyadicTwoDimConst p * iteratedPairStrongConst d p := rfl
  calc eLpNorm (iteratedPairDyadicMaximal 𝒟 f) (ENNReal.ofReal p) (volume.withDensity w)
      = eLpNorm (dyadicCoordPairMaximal 𝒟 0 1 h_inner) (ENNReal.ofReal p)
          (volume.withDensity w) := by rw [hfun_eq]
    _ ≤ ENNReal.ofReal (strongDyadicTwoDimConst p) *
          dyadicStrongMuckenhouptConst 𝒟 p w ^ strongDyadicTwoDimExp p *
          eLpNorm h_inner (ENNReal.ofReal p) (volume.withDensity w) := houter
    _ ≤ ENNReal.ofReal (strongDyadicTwoDimConst p) *
          dyadicStrongMuckenhouptConst 𝒟 p w ^ strongDyadicTwoDimExp p *
          (ENNReal.ofReal (iteratedPairStrongConst d p) *
            dyadicStrongMuckenhouptConst 𝒟 p w ^ strongAllDimsExponent d p *
            eLpNorm f (ENNReal.ofReal p) (volume.withDensity w)) :=
        mul_le_mul_right hinner_bound _
    _ = ENNReal.ofReal (iteratedPairStrongConst (d + 2) p) *
          dyadicStrongMuckenhouptConst 𝒟 p w ^ strongAllDimsExponent (d + 2) p *
          eLpNorm f (ENNReal.ofReal p) (volume.withDensity w) := by
        rw [hC_succ, ENNReal.ofReal_mul (strongDyadicTwoDimConst_pos hp).le, ← hexp_add,
          ENNReal.rpow_add _ _ hAw_pos.ne' hw.2.2.ne]
        ring

/-- **Iterated-pair dyadic maximal strong-type `(p, p)` bound.** For every `d : ℕ`, `1 < p`,
`𝒟 : Fin d → DyadicGrid`, `w ∈ IsDyadicStrongMuckenhouptWeight 𝒟 p`, and Borel measurable
`f : (Fin d → ℝ) → ℝ≥0∞`,
`eLpNorm (iteratedPairDyadicMaximal 𝒟 f) (ENNReal.ofReal p) (volume.withDensity w) ≤
ENNReal.ofReal (iteratedPairStrongConst d p) *
dyadicStrongMuckenhouptConst 𝒟 p w ^ strongAllDimsExponent d p *
eLpNorm f (ENNReal.ofReal p) (volume.withDensity w)`. -/
theorem eLpNorm_iteratedPairDyadicMaximal_withDensity_le :
    ∀ {d : ℕ} (𝒟 : Fin d → DyadicGrid) {p : ℝ}, 1 < p →
      ∀ {w : (Fin d → ℝ) → ℝ≥0∞}, IsDyadicStrongMuckenhouptWeight 𝒟 p w →
        ∀ {f : (Fin d → ℝ) → ℝ≥0∞}, Measurable f →
          eLpNorm (iteratedPairDyadicMaximal 𝒟 f) (ENNReal.ofReal p) (volume.withDensity w) ≤
            ENNReal.ofReal (iteratedPairStrongConst d p) *
              dyadicStrongMuckenhouptConst 𝒟 p w ^ strongAllDimsExponent d p *
              eLpNorm f (ENNReal.ofReal p) (volume.withDensity w)
  | 0, 𝒟, p, _, _, _, f, _ => by
    have h0 : iteratedPairDyadicMaximal 𝒟 f = f := funext (iteratedPairDyadicMaximal_zero 𝒟 f)
    have hC0 : iteratedPairStrongConst 0 p = 1 := rfl
    rw [h0, hC0, strongAllDimsExponent_def]
    simp
  | 1, 𝒟, _, hp, _, hw, _, hf => eLpNorm_iteratedPairDyadicMaximal_one_le 𝒟 hp hw hf
  | _ + 2, 𝒟, _, hp, _, hw, _, hf =>
    eLpNorm_iteratedPairDyadicMaximal_succ_succ_le
      (fun 𝒟' {p'} hp' {w'} hw' {f'} hf' ↦
        eLpNorm_iteratedPairDyadicMaximal_withDensity_le 𝒟' hp' hw' hf')
      𝒟 hp hw hf

end IteratedPairStrong

end Papers.arxiv_2609_17246
