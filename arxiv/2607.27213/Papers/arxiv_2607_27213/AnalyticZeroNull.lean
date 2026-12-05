module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Souza, Wagner da Rocha, Carlile
   Lavor, "A Rank-Count Theory for the Combinatorial Discretizable Distance Geometry Problem",
   arXiv:2607.27213, https://arxiv.org/abs/2607.27213. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Topology

/-!
# Lebesgue Nullity of Real-Analytic Zero Sets

This module proves that the zero locus of a real-analytic function that is not identically zero on
an open preconnected subset of `EuclideanSpace ℝ (Fin p)` has Lebesgue measure zero.

## Main declarations

- `Papers.arxiv_2607_27213.volume_zeroSet_eq_zero_of_analyticOnNhd`: The zero set of a
  non-identically-zero real-analytic function on an open preconnected subset of
  `EuclideanSpace ℝ (Fin p)` has `MeasureTheory.volume` equal to zero.
-/

public section

namespace Papers.arxiv_2607_27213

open MeasureTheory Set

/-- One-dimensional case: the zero locus of a non-identically-zero real-analytic function on an
open preconnected subset of `ℝ` has Lebesgue measure zero. -/
private lemma volume_zeroSet_eq_zero_of_analyticOnNhd_real {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) {g : ℝ → ℝ}
    (hg : AnalyticOnNhd ℝ g I) (hnonzero : ∃ t ∈ I, g t ≠ 0) :
    volume {t ∈ I | g t = 0} = 0 := by
  have hcod : ∀ᶠ t in Filter.codiscreteWithin I, g t ≠ 0 := by
    rcases hg.eqOn_zero_or_eventually_ne_zero_of_preconnected hI_conn with hzero | hne
    · rcases hnonzero with ⟨t, ht, hgt⟩
      exact absurd (hzero ht) hgt
    · exact hne
  have hae : ∀ᵐ t ∂(volume.restrict I), g t ≠ 0 :=
    hcod.filter_mono (ae_restrict_le_codiscreteWithin hI_open.measurableSet)
  have hres : volume.restrict I {t | g t = 0} = 0 := by
    simpa only [ne_eq, not_not] using ae_iff.mp hae
  have hpre : {t | g t = 0} ∩ I = {t ∈ I | g t = 0} := by
    ext t
    simp [and_comm]
  rw [Measure.restrict_apply' hI_open.measurableSet, hpre] at hres
  exact hres

/-- Continuous linear inclusion `t ↦ Fin.cons t 0` from `ℝ` into `Fin (p + 1) → ℝ`. -/
private def consZeroCLM (p : ℕ) : ℝ →L[ℝ] (Fin (p + 1) → ℝ) where
  toFun t := Fin.cons t (0 : Fin p → ℝ)
  map_add' t₁ t₂ := by
    ext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp
  map_smul' c t := by
    ext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp
  cont := continuous_pi fun i => by
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      fun_prop
    | succ j =>
      simp only [Fin.cons_succ]
      exact continuous_const

/-- Continuous linear inclusion `y ↦ Fin.cons 0 y` from `Fin p → ℝ` into `Fin (p + 1) → ℝ`. -/
private def consTailCLM (p : ℕ) : (Fin p → ℝ) →L[ℝ] (Fin (p + 1) → ℝ) where
  toFun y := Fin.cons (0 : ℝ) y
  map_add' y₁ y₂ := by
    ext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp
  map_smul' c y := by
    ext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp
  cont := continuous_pi fun i => by
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact continuous_const
    | succ j =>
      simp only [Fin.cons_succ]
      exact continuous_apply j

private lemma piFinSuccAbove_symm_eq_consZero_add_consTail (p : ℕ) (t : ℝ)
    (y : Fin p → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => ℝ) 0).symm (t, y) =
      consZeroCLM p t + consTailCLM p y := by
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero, Fin.consEquiv_apply]
  ext i
  cases i using Fin.cases with
  | zero => simp [consZeroCLM, consTailCLM]
  | succ j => simp [consZeroCLM, consTailCLM]

private lemma analyticOnNhd_piFinSuccAbove_symm_fst {p : ℕ} (t₀ : ℝ) (s : Set (Fin p → ℝ)) :
    AnalyticOnNhd ℝ
      (fun y : Fin p → ℝ =>
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => ℝ) 0).symm (t₀, y)) s := by
  have hfun :
      (fun y : Fin p → ℝ =>
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => ℝ) 0).symm (t₀, y)) =
        fun y => consZeroCLM p t₀ + consTailCLM p y :=
    funext fun y => piFinSuccAbove_symm_eq_consZero_add_consTail p t₀ y
  rw [hfun]
  exact analyticOnNhd_const.add ((consTailCLM p).analyticOnNhd s)

private lemma analyticOnNhd_piFinSuccAbove_symm_snd {p : ℕ} (y₀ : Fin p → ℝ) (s : Set ℝ) :
    AnalyticOnNhd ℝ
      (fun t : ℝ =>
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => ℝ) 0).symm (t, y₀)) s := by
  have hfun :
      (fun t : ℝ =>
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => ℝ) 0).symm (t, y₀)) =
        fun t => consZeroCLM p t + consTailCLM p y₀ :=
    funext fun t => piFinSuccAbove_symm_eq_consZero_add_consTail p t y₀
  rw [hfun]
  exact ((consZeroCLM p).analyticOnNhd s).add analyticOnNhd_const

/-- Box inductive step on `Fin (p + 1) → ℝ`: if the zero-set nullity theorem holds on open
preconnected subsets of `Fin p → ℝ`, then it holds on any open coordinate box in
`Fin (p + 1) → ℝ`. -/
private lemma volume_zeroSet_box_pi_succ {p : ℕ}
    (ih : ∀ {U' : Set (Fin p → ℝ)}, IsOpen U' → IsPreconnected U' →
      ∀ {g : (Fin p → ℝ) → ℝ}, AnalyticOnNhd ℝ g U' → (∃ y ∈ U', g y ≠ 0) →
      volume {y ∈ U' | g y = 0} = 0)
    {a b : Fin (p + 1) → ℝ} {f : (Fin (p + 1) → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f (Set.pi Set.univ fun i => Set.Ioo (a i) (b i)))
    (hnonzero : ∃ x ∈ Set.pi Set.univ fun i => Set.Ioo (a i) (b i), f x ≠ 0) :
    volume {x ∈ Set.pi Set.univ fun i => Set.Ioo (a i) (b i) | f x = 0} = 0 := by
  let B : Set (Fin (p + 1) → ℝ) := Set.pi Set.univ fun i => Set.Ioo (a i) (b i)
  let I₀ : Set ℝ := Set.Ioo (a 0) (b 0)
  let B' : Set (Fin p → ℝ) := Set.pi Set.univ fun j : Fin p => Set.Ioo (a j.succ) (b j.succ)
  let e : (Fin (p + 1) → ℝ) ≃ᵐ ℝ × (Fin p → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => ℝ) 0
  have he_mp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (p + 1) => ℝ) 0
  have hI₀_open : IsOpen I₀ := isOpen_Ioo
  have hI₀_conn : IsPreconnected I₀ := isPreconnected_Ioo
  have hB'_open : IsOpen B' := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hB'_conn : IsPreconnected B' :=
    (convex_pi fun _ _ => convex_Ioo _ _).isPreconnected
  have he_symm_mem : ∀ z : ℝ × (Fin p → ℝ), e.symm z ∈ B ↔ z ∈ I₀ ×ˢ B' := by
    intro ⟨t, y⟩
    simp only [B, I₀, B', e, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_zero, Fin.consEquiv_apply, Set.mem_univ_pi, Fin.forall_fin_succ,
      Fin.cons_zero, Fin.cons_succ, Set.mem_prod]
  have he_mem : ∀ x : Fin (p + 1) → ℝ, e x ∈ I₀ ×ˢ B' ↔ x ∈ B := by
    intro x
    simpa only [e.symm_apply_apply] using (he_symm_mem (e x)).symm
  obtain ⟨x₀, hx₀, hfx₀⟩ := hnonzero
  let t₀ : ℝ := (e x₀).1
  let y₀ : Fin p → ℝ := (e x₀).2
  have h_xy_mem : e x₀ ∈ I₀ ×ˢ B' := (he_mem x₀).mpr hx₀
  have ht₀ : t₀ ∈ I₀ := h_xy_mem.1
  have hy₀ : y₀ ∈ B' := h_xy_mem.2
  have hf_slice_y₀ : f (e.symm (t₀, y₀)) ≠ 0 := by
    simpa only [t₀, y₀, Prod.mk.eta, e.symm_apply_apply] using hfx₀
  have h_slice_analytic :
      AnalyticOnNhd ℝ (fun y : Fin p → ℝ => f (e.symm (t₀, y))) B' := by
    refine hf.comp (analyticOnNhd_piFinSuccAbove_symm_fst t₀ B') ?_
    intro y hy
    exact (he_symm_mem (t₀, y)).mpr ⟨ht₀, hy⟩
  have hN_null : volume {y ∈ B' | f (e.symm (t₀, y)) = 0} = 0 :=
    ih hB'_open hB'_conn h_slice_analytic ⟨y₀, hy₀, hf_slice_y₀⟩
  let Z : Set (ℝ × (Fin p → ℝ)) := {z ∈ I₀ ×ˢ B' | f (e.symm z) = 0}
  have hZ_cont : ContinuousOn (fun z : ℝ × (Fin p → ℝ) => f (e.symm z)) (I₀ ×ˢ B') := by
    refine hf.continuousOn.comp ?_ fun z hz => (he_symm_mem z).mpr hz
    have hcont : Continuous (fun z : ℝ × (Fin p → ℝ) => e.symm z) := by
      have hfun : (fun z : ℝ × (Fin p → ℝ) => e.symm z) =
          fun z => consZeroCLM p z.1 + consTailCLM p z.2 :=
        funext fun z => piFinSuccAbove_symm_eq_consZero_add_consTail p z.1 z.2
      rw [hfun]
      exact ((consZeroCLM p).continuous.comp continuous_fst).add
        ((consTailCLM p).continuous.comp continuous_snd)
    exact hcont.continuousOn
  have hIB_open : IsOpen (I₀ ×ˢ B') := hI₀_open.prod hB'_open
  have hZ_comp_open : IsOpen ((I₀ ×ˢ B') ∩ (fun z => f (e.symm z)) ⁻¹' ({0}ᶜ)) :=
    hZ_cont.isOpen_inter_preimage hIB_open isOpen_compl_singleton
  have hZ_eq_sdiff : Z = (I₀ ×ˢ B') \ ((I₀ ×ˢ B') ∩ (fun z => f (e.symm z)) ⁻¹' ({0}ᶜ)) := by
    ext z
    simp [Z]
  have hZ_meas : MeasurableSet Z := by
    rw [hZ_eq_sdiff]
    exact hIB_open.measurableSet.diff hZ_comp_open.measurableSet
  have hae_y : ∀ᵐ y : Fin p → ℝ ∂volume,
      volume ((fun t : ℝ => (t, y)) ⁻¹' Z) = 0 := by
    have hae_not_mem : ∀ᵐ y : Fin p → ℝ ∂volume,
        y ∉ {y ∈ B' | f (e.symm (t₀, y)) = 0} :=
      compl_mem_ae_iff.mpr hN_null
    filter_upwards [hae_not_mem] with y hy
    by_cases hyB' : y ∈ B'
    · have hfy_ne : f (e.symm (t₀, y)) ≠ 0 := fun hzero => hy ⟨hyB', hzero⟩
      have h_line_an :
          AnalyticOnNhd ℝ (fun t : ℝ => f (e.symm (t, y))) I₀ := by
        refine hf.comp (analyticOnNhd_piFinSuccAbove_symm_snd y I₀) ?_
        intro t ht
        exact (he_symm_mem (t, y)).mpr ⟨ht, hyB'⟩
      have h_line_null :=
        volume_zeroSet_eq_zero_of_analyticOnNhd_real hI₀_open hI₀_conn h_line_an
          ⟨t₀, ht₀, hfy_ne⟩
      have hpre_eq : (fun t : ℝ => (t, y)) ⁻¹' Z = {t ∈ I₀ | f (e.symm (t, y)) = 0} := by
        ext t
        simp [Z, hyB']
      rw [hpre_eq]
      exact h_line_null
    · have hpre_empty : (fun t : ℝ => (t, y)) ⁻¹' Z = ∅ := by
        ext t
        simp [Z, hyB']
      rw [hpre_empty, measure_empty]
  have hZ_prod_null : (volume.prod volume) Z = 0 := by
    rw [Measure.prod_apply_symm hZ_meas]
    rw [lintegral_congr_ae hae_y, lintegral_zero]
  have h_pre_eq : e ⁻¹' Z = {x ∈ B | f x = 0} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_sep_iff, Z, he_mem x, e.symm_apply_apply]
  rw [← h_pre_eq]
  exact he_mp.quasiMeasurePreserving.preimage_null hZ_prod_null

/-- Real-analytic zero-set nullity on `Fin p → ℝ` by induction on `p`. -/
private lemma volume_zeroSet_eq_zero_of_analyticOnNhd_pi :
    ∀ {p : ℕ} {U : Set (Fin p → ℝ)}, IsOpen U → IsPreconnected U →
      ∀ {f : (Fin p → ℝ) → ℝ}, AnalyticOnNhd ℝ f U → (∃ x ∈ U, f x ≠ 0) →
      volume {x ∈ U | f x = 0} = 0
  | 0, U, _hU_open, _hU_conn, f, _hf, ⟨x₀, _hx₀, hfx₀⟩ => by
    have h_empty : {x ∈ U | f x = 0} = ∅ := by
      ext x
      simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hx
      have hxeq : x = x₀ := Subsingleton.elim x x₀
      exact hfx₀ (hxeq ▸ hx)
    rw [h_empty, measure_empty]
  | p + 1, U, hU_open, hU_conn, f, hf, hnonzero => by
    let box : (Fin (p + 1) → ℚ) × (Fin (p + 1) → ℚ) → Set (Fin (p + 1) → ℝ) :=
      fun q => Set.pi Set.univ fun i => Set.Ioo (q.1 i : ℝ) (q.2 i : ℝ)
    let Q : Set ((Fin (p + 1) → ℚ) × (Fin (p + 1) → ℚ)) :=
      {q | (∀ i, q.1 i < q.2 i) ∧ box q ⊆ U}
    have hcover : (⋃ q ∈ Q, box q) = U := by
      refine Set.Subset.antisymm ?_ ?_
      · exact Set.iUnion₂_subset fun _ hq => hq.2
      · intro x hx
        obtain ⟨u, hu, hu_sub⟩ := isOpen_pi_iff'.mp hU_open x hx
        have hex : ∀ i : Fin (p + 1), ∃ a b : ℚ,
            (a : ℝ) < x i ∧ x i < (b : ℝ) ∧ Set.Ioo (a : ℝ) (b : ℝ) ⊆ u i := by
          intro i
          obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp (hu i).1 (x i) (hu i).2
          obtain ⟨a, ha_lt, ha_gt⟩ := exists_rat_btwn (sub_lt_self (x i) hε_pos)
          obtain ⟨b, hb_lt, hb_gt⟩ := exists_rat_btwn (lt_add_of_pos_right (x i) hε_pos)
          refine ⟨a, b, ha_gt, hb_lt, ?_⟩
          refine (Set.Ioo_subset_Ioo ha_lt.le hb_gt.le).trans ?_
          simpa only [Real.ball_eq_Ioo] using hε_sub
        choose a b hab using hex
        have hq_mem : (a, b) ∈ Q := by
          refine ⟨fun i => Rat.cast_lt.mp ((hab i).1.trans (hab i).2.1), ?_⟩
          exact (Set.pi_mono fun i _ => (hab i).2.2).trans hu_sub
        refine Set.mem_iUnion₂.mpr ⟨(a, b), hq_mem, ?_⟩
        intro i _
        exact ⟨(hab i).1, (hab i).2.1⟩
    have hzero_eq : {x ∈ U | f x = 0} = ⋃ q ∈ Q, {x ∈ box q | f x = 0} := by
      ext x
      simp only [Set.mem_sep_iff, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨hxU, hfx⟩
        have hx' : x ∈ ⋃ q ∈ Q, box q := hcover ▸ hxU
        obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp hx'
        exact ⟨q, hq, hxq, hfx⟩
      · rintro ⟨q, hq, hxq, hfx⟩
        exact ⟨hq.2 hxq, hfx⟩
    rw [hzero_eq, measure_biUnion_null_iff (Set.to_countable Q)]
    intro q hq
    have hbox_open : IsOpen (box q) :=
      isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    have hbox_ne : (box q).Nonempty := by
      refine Set.univ_pi_nonempty_iff.mpr fun i => Set.nonempty_Ioo.mpr ?_
      exact Rat.cast_lt.mpr (hq.1 i)
    have hbox_nz : ∃ z ∈ box q, f z ≠ 0 := by
      by_contra h_all_zero
      push Not at h_all_zero
      obtain ⟨z₀, hz₀⟩ := hbox_ne
      have hev : f =ᶠ[nhds z₀] 0 :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨box q, hbox_open.mem_nhds hz₀, h_all_zero⟩
      have hU_zero : Set.EqOn f 0 U :=
        hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn (hq.2 hz₀) hev
      obtain ⟨x, hx, hfx⟩ := hnonzero
      exact hfx (hU_zero hx)
    exact volume_zeroSet_box_pi_succ
      (fun {U'} hU'open hU'conn {g} hf' hnz' =>
        volume_zeroSet_eq_zero_of_analyticOnNhd_pi hU'open hU'conn hf' hnz')
      (hf.mono hq.2) hbox_nz

/-- The zero locus of a real-analytic function that is not identically zero on an open
preconnected subset of `EuclideanSpace ℝ (Fin p)` has Lebesgue measure zero. -/
theorem volume_zeroSet_eq_zero_of_analyticOnNhd {p : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin p))} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf : AnalyticOnNhd ℝ f U)
    (hnonzero : ∃ θ ∈ U, f θ ≠ 0) :
    MeasureTheory.volume {θ ∈ U | f θ = 0} = 0 := by
  let eLp : EuclideanSpace ℝ (Fin p) ≃L[ℝ] (Fin p → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p => ℝ)
  let U' : Set (Fin p → ℝ) := eLp '' U
  let f' : (Fin p → ℝ) → ℝ := f ∘ eLp.symm
  have hU'_open : IsOpen U' := eLp.toHomeomorph.isOpen_image.mpr hU_open
  have hU'_conn : IsPreconnected U' := hU_conn.image eLp eLp.continuous.continuousOn
  have hf' : AnalyticOnNhd ℝ f' U' := by
    refine hf.comp (eLp.symm.analyticOnNhd U') ?_
    rintro y ⟨θ, hθ, rfl⟩
    simpa only [eLp.symm_apply_apply] using hθ
  have hnonzero' : ∃ y ∈ U', f' y ≠ 0 := by
    obtain ⟨θ, hθ, hfθ⟩ := hnonzero
    refine ⟨eLp θ, Set.mem_image_of_mem eLp hθ, ?_⟩
    simpa only [f', Function.comp_apply, eLp.symm_apply_apply] using hfθ
  have hnull' : volume {y ∈ U' | f' y = 0} = 0 :=
    volume_zeroSet_eq_zero_of_analyticOnNhd_pi hU'_open hU'_conn hf' hnonzero'
  have hpre : (@WithLp.ofLp 2 (Fin p → ℝ)) ⁻¹' {y ∈ U' | f' y = 0} = {θ ∈ U | f θ = 0} := by
    ext θ
    change eLp θ ∈ U' ∧ f (eLp.symm (eLp θ)) = 0 ↔ θ ∈ U ∧ f θ = 0
    simp only [U', eLp.injective.mem_set_image, eLp.symm_apply_apply]
  rw [← hpre]
  exact (PiLp.volume_preserving_ofLp (Fin p)).quasiMeasurePreserving.preimage_null hnull'

end Papers.arxiv_2607_27213
