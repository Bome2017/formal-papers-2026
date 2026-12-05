module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan J.S. Isneri, Piero Montecchiari,
   "Prescribed–energy connecting orbits for quasilinear conservative systems", arXiv:2606.22031,
   https://arxiv.org/abs/2606.22031, DOI: https://doi.org/10.1016/j.jde.2026.114667. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22031.OrbitExtensions

/-!
# Heteroclinic, Reflected, and Homoclinic Connecting Orbits

Section 3.3 of `Piero-Renan_2026_.tex`: heteroclinic global
properties (`α = ⊥`, `ω = ⊤`), reflected-extension regularity and weak Euler–Lagrange
identities, homoclinic entire weak solutions, and symmetry witnesses.

## Main declarations

* `Papers.arxiv_2606_22031.IsCConnection.heteroclinic_properties`.
* `Papers.arxiv_2606_22031.IsCConnection.reflectLeft_properties`,
  `Papers.arxiv_2606_22031.IsCConnection.reflectRight_properties`.
* `Papers.arxiv_2606_22031.IsCConnection.homoclinic_left`,
  `Papers.arxiv_2606_22031.IsCConnection.homoclinic_right`.
* `Papers.arxiv_2606_22031.reflect_and_brakeOrbit_witness`.

## Source correspondence

* `\label{l13}`, `\label{p:homoclinic}`: Section 3.3.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2606_22031

section ReflectedAndHomoclinic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- Heteroclinic-type properties when `α = ⊥` and `ω = ⊤`. -/
theorem IsCConnection.heteroclinic_properties {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : ContDiff ℝ 1 V) {c : ℝ}
    {VcMinus VcPlus : Set E} (hsep : IsSublevelSeparated V c VcMinus VcPlus)
    {q : ℝ → E} (hc : IsCConnection ϕ V c VcMinus VcPlus ⊥ ⊤ q) :
    ContDiff ℝ 2 q ∧
      IsW1PhiCurve ϕ q ∧
      IsWeakEulerLagrangeOn ϕ V ⊤ q (deriv q) ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ momentumField ϕ (deriv q s)) (gradient V (q t)) t) ∧
      (∀ t : ℝ, energy ϕ V q (deriv q) t = -c) ∧
      (∀ t : ℝ, c < V (q t)) ∧
      Tendsto (fun t ↦ Metric.infDist (q t) VcMinus) atBot (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (q t) VcPlus) atTop (𝓝 0) ∧
      Tendsto (deriv q) atBot (𝓝 0) ∧
      Tendsto (deriv q) atTop (𝓝 0) := by
  have hcd2 : ContDiff ℝ 2 q :=
    contDiffOn_univ.1 (openInterval_bot_top ▸ hc.contDiffOn_two)
  refine ⟨hcd2, isW1PhiCurve_of_contDiff_one hϕ.isNFunction (hcd2.of_le (by norm_num)), ?_,
    fun t ↦ hc.hasDerivAt_momentumField t (by simp), fun t ↦ hc.energy_eq_neg t (by simp),
    fun t ↦ hc.lt_potential t (by simp), ?_, ?_, ?_, ?_⟩
  · simpa [show (⟨openInterval (⊥ : EReal) ⊤, isOpen_openInterval _ _⟩ : Opens ℝ) = ⊤ from
      SetLike.coe_injective openInterval_bot_top] using hc.isWeakEulerLagrangeOn hϕ hV
  · simpa [rightAt_bot] using hc.tendsto_infDist_rightAt
  · simpa [leftAt_top] using hc.tendsto_infDist_leftAt
  · simpa [rightAt_bot] using
      hc.tendsto_deriv_rightAt_zero hϕ hV.continuous hsep.nonempty_left hsep.subset_sublevel_left
  · simpa [leftAt_top] using
      hc.tendsto_deriv_leftAt_zero hϕ hV.continuous hsep.nonempty_right hsep.subset_sublevel_right

/-- Properties of the left reflection `reflectLeft a q` across a finite left contact time
`α = (a : EReal)` (`\label{l13}`(a)). -/
theorem IsCConnection.reflectLeft_properties {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : ContDiff ℝ 1 V) {c : ℝ}
    {VcMinus VcPlus : Set E} (hsep : IsSublevelSeparated V c VcMinus VcPlus)
    {a : ℝ} {ω : EReal} {q : ℝ → E}
    (hc : IsCConnection ϕ V c VcMinus VcPlus (a : EReal) ω q) :
    let q_ := reflectLeft a q
    let I_ref := openInterval (reflectLeftLower a ω) ω
    ContDiffOn ℝ 2 q_ (I_ref \ {a}) ∧
      (∀ t ∈ I_ref \ {a},
        HasDerivAt (fun s ↦ momentumField ϕ (deriv q_ s)) (gradient V (q_ t)) t) ∧
      ContDiffOn ℝ 1 q_ I_ref ∧
      deriv q_ a = 0 ∧
      q_ a ∈ VcMinus ∧
      V (q_ a) = c ∧
      (∀ t ∈ I_ref \ {a}, c < V (q_ t)) ∧
      Tendsto (deriv q_) (rightAt (reflectLeftLower a ω)) (𝓝 0) ∧
      Tendsto (deriv q_) (leftAt ω) (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (q_ t) VcPlus) (rightAt (reflectLeftLower a ω)) (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (q_ t) VcPlus) (leftAt ω) (𝓝 0) ∧
      IsWeakEulerLagrangeOn ϕ V ⟨I_ref, isOpen_openInterval _ _⟩ q_ (deriv q_) ∧
      (∀ t ∈ I_ref, energy ϕ V q_ (deriv q_) t = -c) := by
  intro q_ I_ref
  have hmem_ref_pos : ∀ {t : ℝ}, t ∈ I_ref → a < t → t ∈ openInterval (a : EReal) ω :=
    fun ht hta ↦ ⟨EReal.coe_lt_coe_iff.2 hta, ht.2⟩
  have hmem_ref_neg : ∀ {t : ℝ}, t ∈ I_ref → t < a → 2 * a - t ∈ openInterval (a : EReal) ω := by
    intro t ht hta
    refine ⟨EReal.coe_lt_coe_iff.2 (by linarith), ?_⟩
    cases ω using EReal.rec with
    | bot => exact absurd hc.lt not_lt_bot
    | top => exact EReal.coe_lt_top _
    | coe b =>
      have h1 := ht.1
      rw [reflectLeftLower_coe, EReal.coe_lt_coe_iff] at h1
      exact EReal.coe_lt_coe_iff.2 (by linarith)
  have hI_open_R : IsOpen (openInterval (a : EReal) ω) := isOpen_openInterval _ _
  have hI_open_L : IsOpen (openInterval (reflectLeftLower a ω) (a : EReal)) :=
    isOpen_openInterval _ _
  have hq_eq_R : ∀ t ∈ openInterval (a : EReal) ω, q_ t = q t := fun t ht ↦
    reflectLeft_of_ge a q (EReal.coe_lt_coe_iff.1 ht.1).le
  have hq_eq_L : ∀ t ∈ openInterval (reflectLeftLower a ω) (a : EReal),
      q_ t = q (2 * a - t) := fun t ht ↦
    reflectLeft_of_le a q (EReal.coe_lt_coe_iff.1 ht.2).le
  have hq_cd2_R : ContDiffOn ℝ 2 q_ (openInterval (a : EReal) ω) :=
    hc.contDiffOn_two.congr hq_eq_R
  have hq_cd2_L : ContDiffOn ℝ 2 q_ (openInterval (reflectLeftLower a ω) (a : EReal)) := by
    have hmap : ContDiff ℝ 2 (fun t : ℝ ↦ 2 * a - t) := contDiff_const.sub contDiff_id
    refine (hc.contDiffOn_two.comp hmap.contDiffOn
      (fun t (ht : t ∈ openInterval (reflectLeftLower a ω) (a : EReal)) ↦ hmem_ref_neg
        ⟨ht.1, ht.2.trans hc.lt⟩ (EReal.coe_lt_coe_iff.1 ht.2))).congr hq_eq_L
  have hq_cd2_diff : ContDiffOn ℝ 2 q_ (I_ref \ {a}) := fun t ht ↦ by
    rcases lt_or_gt_of_ne ht.2 with hlt | hgt
    · have htL : t ∈ openInterval (reflectLeftLower a ω) (a : EReal) :=
        ⟨ht.1.1, EReal.coe_lt_coe_iff.2 hlt⟩
      exact (hq_cd2_L.contDiffAt (hI_open_L.mem_nhds htL)).contDiffWithinAt
    · have htR : t ∈ openInterval (a : EReal) ω := hmem_ref_pos ht.1 hgt
      exact (hq_cd2_R.contDiffAt (hI_open_R.mem_nhds htR)).contDiffWithinAt
  have hderiv_at_L : ∀ t ∈ openInterval (reflectLeftLower a ω) (a : EReal),
      deriv q_ t = -deriv q (2 * a - t) := fun t ht ↦ by
    have hta : t < a := EReal.coe_lt_coe_iff.1 ht.2
    have hev : q_ =ᶠ[𝓝 t] fun s ↦ q (2 * a - s) :=
      Filter.Eventually.mono (Iio_mem_nhds hta) fun s (hs : s < a) ↦ reflectLeft_of_le a q hs.le
    rw [hev.deriv_eq]
    have h2t := hmem_ref_neg ⟨ht.1, ht.2.trans hc.lt⟩ hta
    have hdiff :=
      (hc.contDiffOn_two.differentiableOn (by norm_num) (2 * a - t) h2t).differentiableAt
        (hI_open_R.mem_nhds h2t)
    have href : HasDerivAt (fun s : ℝ ↦ 2 * a - s) (-1) t :=
      ((hasDerivAt_const t (2 * a)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    exact ((hdiff.hasDerivAt.scomp t href).congr_deriv (by simp)).deriv
  have hderiv_at_R : ∀ t ∈ openInterval (a : EReal) ω, deriv q_ t = deriv q t := fun t ht ↦
    EventuallyEq.deriv_eq (Filter.Eventually.mono (hI_open_R.mem_nhds ht) hq_eq_R)
  have hEL_diff : ∀ t ∈ I_ref \ {a},
      HasDerivAt (fun s ↦ momentumField ϕ (deriv q_ s)) (gradient V (q_ t)) t := fun t ht ↦ by
    rcases lt_or_gt_of_ne ht.2 with hlt | hgt
    · have htL : t ∈ openInterval (reflectLeftLower a ω) (a : EReal) :=
        ⟨ht.1.1, EReal.coe_lt_coe_iff.2 hlt⟩
      have h2t := hmem_ref_neg ht.1 hlt
      have hev : (fun s ↦ momentumField ϕ (deriv q_ s)) =ᶠ[𝓝 t]
          fun s ↦ -momentumField ϕ (deriv q (2 * a - s)) :=
        Filter.Eventually.mono (hI_open_L.mem_nhds htL) fun s hs ↦ by
          dsimp only; rw [hderiv_at_L s hs, momentumField_neg]
      have href : HasDerivAt (fun s : ℝ ↦ 2 * a - s) (-1) t :=
        ((hasDerivAt_const t (2 * a)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have hd := ((hc.hasDerivAt_momentumField (2 * a - t) h2t).scomp t href).neg
      dsimp only [q_]
      rw [reflectLeft_of_le a q hlt.le]
      exact (hd.congr_deriv (by simp)).congr_of_eventuallyEq hev
    · have htR : t ∈ openInterval (a : EReal) ω := hmem_ref_pos ht.1 hgt
      have hev : (fun s ↦ momentumField ϕ (deriv q_ s)) =ᶠ[𝓝 t]
          fun s ↦ momentumField ϕ (deriv q s) :=
        Filter.Eventually.mono (hI_open_R.mem_nhds htR) fun s hs ↦ by
          dsimp only; rw [hderiv_at_R s hs]
      dsimp only [q_]
      rw [reflectLeft_of_ge a q hgt.le]
      exact (hc.hasDerivAt_momentumField t htR).congr_of_eventuallyEq hev
  have hda : HasDerivAt q_ 0 a := hasDerivWithinAt_reflectLeft rfl hc.lt
    ((hc.derivWithin_eq_zero_of_coe hϕ hV.continuous hsep).1 a rfl)
    (hc.contDiffOn_one.differentiableOn one_ne_zero)
  have hlim_R : Tendsto (deriv q) (𝓝[>] a) (𝓝 0) := by
    simpa [rightAt_coe] using
      hc.tendsto_deriv_rightAt_zero hϕ hV.continuous hsep.nonempty_left hsep.subset_sublevel_left
  have hlim_q_R : Tendsto (deriv q_) (𝓝[>] a) (𝓝 0) :=
    hlim_R.congr' (Filter.Eventually.mono
      (by simpa [rightAt_coe] using eventually_mem_openInterval_rightAt hc.lt)
      fun t ht ↦ (hderiv_at_R t ht).symm)
  have hlim_q_L : Tendsto (deriv q_) (𝓝[<] a) (𝓝 0) := by
    have hcont_sub : Continuous (fun t : ℝ ↦ 2 * a - t) := continuous_const.sub continuous_id
    have hmap : Tendsto (fun t : ℝ ↦ 2 * a - t) (𝓝[<] a) (𝓝[>] a) :=
      tendsto_nhdsWithin_iff.2
        ⟨by simpa [show 2 * a - a = a by ring] using
            (hcont_sub.continuousWithinAt (s := Iio a) (x := a)).tendsto,
          eventually_nhdsWithin_of_forall fun t ht ↦ by
            have ht' : t < a := ht; exact show a < 2 * a - t by linarith⟩
    have hev : ∀ᶠ t in 𝓝[<] a, t ∈ openInterval (reflectLeftLower a ω) (a : EReal) := by
      simpa [leftAt_coe] using eventually_mem_openInterval_leftAt (reflectLeftLower_lt hc.lt)
    have hlim_neg : Tendsto (fun t : ℝ ↦ -deriv q (2 * a - t)) (𝓝[<] a) (𝓝 0) := by
      simpa [Function.comp_def, neg_zero] using hlim_R.neg.comp hmap
    exact hlim_neg.congr' (hev.mono fun t ht ↦ (hderiv_at_L t ht).symm)
  have hcont_deriv_a : ContinuousAt (deriv q_) a := by
    rw [ContinuousAt, hda.deriv, ← nhdsWithin_univ, ← Iic_union_Ioi (a := a), nhdsWithin_union,
      tendsto_sup]
    have hIic : 𝓝[Iic a] a = 𝓝[<] a ⊔ pure a := by
      rw [← insert_Iio, nhdsWithin_insert, sup_comm]
    refine ⟨?_, hlim_q_R⟩
    rw [hIic, tendsto_sup]
    exact ⟨hlim_q_L, by simpa only [hda.deriv] using tendsto_pure_nhds (deriv q_) a⟩
  have hcd1 : ContDiffOn ℝ 1 q_ I_ref := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen (isOpen_openInterval _ _)]
    refine ⟨fun t ht ↦ ?_, fun h ↦ absurd h (by simp), ?_⟩
    · rcases lt_trichotomy t a with hlt | rfl | hgt
      · exact ((hq_cd2_L.differentiableOn (by norm_num) t
          ⟨ht.1, EReal.coe_lt_coe_iff.2 hlt⟩).differentiableAt
          (hI_open_L.mem_nhds ⟨ht.1, EReal.coe_lt_coe_iff.2 hlt⟩)).differentiableWithinAt
      · exact hda.differentiableAt.differentiableWithinAt
      · exact ((hq_cd2_R.differentiableOn (by norm_num) t
          (hmem_ref_pos ht hgt)).differentiableAt
          (hI_open_R.mem_nhds (hmem_ref_pos ht hgt))).differentiableWithinAt
    · rw [contDiffOn_zero]
      intro t ht
      rcases lt_trichotomy t a with hlt | rfl | hgt
      · exact ((hq_cd2_L.continuousOn_deriv_of_isOpen hI_open_L (by norm_num)).continuousAt
          (hI_open_L.mem_nhds ⟨ht.1, EReal.coe_lt_coe_iff.2 hlt⟩)).continuousWithinAt
      · exact hcont_deriv_a.continuousWithinAt
      · exact ((hq_cd2_R.continuousOn_deriv_of_isOpen hI_open_R (by norm_num)).continuousAt
          (hI_open_R.mem_nhds (hmem_ref_pos ht hgt))).continuousWithinAt
  have hqa_mem : q_ a ∈ VcMinus := by
    dsimp only [q_]; rw [reflectLeft_self]
    exact hc.mem_vcMinus_of_coe hsep.isClosed_left hsep.nonempty_left rfl
  have hVqa : V (q_ a) = c := by
    refine le_antisymm (hsep.subset_sublevel_left hqa_mem) ?_
    have hV_cont : ContinuousOn (V ∘ q) (closedInterval (a : EReal) ω) :=
      hV.continuous.comp_continuousOn hc.contDiffOn_one.continuousOn
    have hnhds : 𝓝[>] a ≤ 𝓝[closedInterval (a : EReal) ω] a := le_inf nhdsWithin_le_nhds
      (le_principal_iff.2 ((by simpa [rightAt_coe] using
        eventually_mem_openInterval_rightAt hc.lt :
        ∀ᶠ t in 𝓝[>] a, t ∈ openInterval (a : EReal) ω).mono fun _ ht ↦
        openInterval_subset_closedInterval _ _ ht))
    have hlim_V : Tendsto (fun t ↦ V (q t)) (𝓝[>] a) (𝓝 (V (q a))) :=
      (hV_cont a ⟨le_rfl, hc.lt.le⟩).tendsto.mono_left hnhds
    have hev_V : ∀ᶠ t in 𝓝[>] a, c ≤ V (q t) :=
      (by simpa [rightAt_coe] using eventually_mem_openInterval_rightAt hc.lt :
        ∀ᶠ t in 𝓝[>] a, t ∈ openInterval (a : EReal) ω).mono fun t ht ↦
        (hc.lt_potential t ht).le
    dsimp only [q_]; rw [reflectLeft_self]
    exact ge_of_tendsto hlim_V hev_V
  have hpot_diff : ∀ t ∈ I_ref \ {a}, c < V (q_ t) := fun t ht ↦ by
    rcases lt_or_gt_of_ne ht.2 with hlt | hgt
    · dsimp only [q_]; rw [reflectLeft_of_le a q hlt.le]
      exact hc.lt_potential (2 * a - t) (hmem_ref_neg ht.1 hlt)
    · dsimp only [q_]; rw [reflectLeft_of_ge a q hgt.le]
      exact hc.lt_potential t (hmem_ref_pos ht.1 hgt)
  have hlim_end_R : Tendsto (deriv q_) (leftAt ω) (𝓝 0) :=
    (hc.tendsto_deriv_leftAt_zero hϕ hV.continuous hsep.nonempty_right
      hsep.subset_sublevel_right).congr'
      ((eventually_mem_openInterval_leftAt hc.lt).mono fun t ht ↦ (hderiv_at_R t ht).symm)
  have hlim_dist_R : Tendsto (fun t ↦ Metric.infDist (q_ t) VcPlus) (leftAt ω) (𝓝 0) :=
    hc.tendsto_infDist_leftAt.congr'
      ((eventually_mem_openInterval_leftAt hc.lt).mono fun t ht ↦
        congrArg (fun x ↦ Metric.infDist x VcPlus) (hq_eq_R t ht).symm)
  have hlim_end_L : Tendsto (deriv q_) (rightAt (reflectLeftLower a ω)) (𝓝 0) := by
    have ht1 : Tendsto (fun t ↦ -deriv q (2 * a - t))
        (rightAt (reflectLeftLower a ω)) (𝓝 0) := by
      simpa [Function.comp_def] using
        ((hc.tendsto_deriv_leftAt_zero hϕ hV.continuous hsep.nonempty_right
          hsep.subset_sublevel_right).comp (tendsto_reflect_rightAt_reflectLeftLower hc.lt)).neg
    exact ht1.congr' ((eventually_mem_openInterval_rightAt (reflectLeftLower_lt hc.lt)).mono
      fun t ht ↦ (hderiv_at_L t ht).symm)
  have hlim_dist_L : Tendsto (fun t ↦ Metric.infDist (q_ t) VcPlus)
      (rightAt (reflectLeftLower a ω)) (𝓝 0) :=
    (hc.tendsto_infDist_leftAt.comp (tendsto_reflect_rightAt_reflectLeftLower hc.lt)).congr'
      ((eventually_mem_openInterval_rightAt (reflectLeftLower_lt hc.lt)).mono fun t ht ↦
        congrArg (fun x ↦ Metric.infDist x VcPlus) (hq_eq_L t ht).symm)
  have hEL_R : IsWeakEulerLagrangeOn ϕ V
      ⟨openInterval (a : EReal) ω, hI_open_R⟩ q_ (deriv q_) :=
    (hc.isWeakEulerLagrangeOn hϕ hV).congr_ae
      ((ae_restrict_iff' hI_open_R.measurableSet).2
        (Eventually.of_forall fun t ht ↦ (hq_eq_R t ht).symm))
      ((ae_restrict_iff' hI_open_R.measurableSet).2
        (Eventually.of_forall fun t ht ↦ (hderiv_at_R t ht).symm))
  have hEL_L : IsWeakEulerLagrangeOn ϕ V
      ⟨openInterval (reflectLeftLower a ω) (a : EReal), hI_open_L⟩ q_ (deriv q_) :=
    IsWeakEulerLagrangeOn.of_classical
      (hϕ.continuous_momentumField.comp_continuousOn
        ((hcd1.continuousOn_deriv_of_isOpen (isOpen_openInterval _ _) le_rfl).mono
          fun t ht ↦ ⟨ht.1, ht.2.trans hc.lt⟩))
      ((continuous_gradient_of_contDiff hV).comp_continuousOn
        (hcd1.continuousOn.mono fun t ht ↦ ⟨ht.1, ht.2.trans hc.lt⟩))
      fun t ht ↦ hEL_diff t ⟨⟨ht.1, ht.2.trans hc.lt⟩, (EReal.coe_lt_coe_iff.1 ht.2).ne⟩
  have hEL : IsWeakEulerLagrangeOn ϕ V ⟨I_ref, isOpen_openInterval _ _⟩ q_ (deriv q_) :=
    isWeakEulerLagrangeOn_glue_openInterval ⟨reflectLeftLower_lt hc.lt, hc.lt⟩
      (hϕ.continuous_momentumField.comp_continuousOn
        (hcd1.continuousOn_deriv_of_isOpen (isOpen_openInterval _ _) le_rfl))
      ((continuous_gradient_of_contDiff hV).comp_continuousOn hcd1.continuousOn) hEL_L hEL_R
  have hen : ∀ t ∈ I_ref, energy ϕ V q_ (deriv q_) t = -c := fun t ht ↦ by
    rcases lt_trichotomy t a with hlt | rfl | hgt
    · have htL : t ∈ openInterval (reflectLeftLower a ω) (a : EReal) :=
        ⟨ht.1, EReal.coe_lt_coe_iff.2 hlt⟩
      rw [energy_apply, hderiv_at_L t htL, norm_neg, hq_eq_L t htL]
      simpa [energy_apply] using hc.energy_eq_neg (2 * a - t) (hmem_ref_neg ht hlt)
    · rw [energy_apply, hda.deriv, norm_zero, energyDensity_zero, zero_sub, hVqa]
    · have htR : t ∈ openInterval (a : EReal) ω := hmem_ref_pos ht hgt
      rw [energy_apply, hderiv_at_R t htR, hq_eq_R t htR]
      exact hc.energy_eq_neg t htR
  exact ⟨hq_cd2_diff, hEL_diff, hcd1, hda.deriv, hqa_mem, hVqa, hpot_diff,
    hlim_end_L, hlim_end_R, hlim_dist_L, hlim_dist_R, hEL, hen⟩

/-- Properties of the right reflection `reflectRight b q` across a finite right contact time
`ω = (b : EReal)` (`\label{l13}`(b)). -/
theorem IsCConnection.reflectRight_properties {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : ContDiff ℝ 1 V) {c : ℝ}
    {VcMinus VcPlus : Set E} (hsep : IsSublevelSeparated V c VcMinus VcPlus)
    {α : EReal} {b : ℝ} {q : ℝ → E}
    (hc : IsCConnection ϕ V c VcMinus VcPlus α (b : EReal) q) :
    let q_ := reflectRight b q
    let I_ref := openInterval α (reflectRightUpper α b)
    ContDiffOn ℝ 2 q_ (I_ref \ {b}) ∧
      (∀ t ∈ I_ref \ {b},
        HasDerivAt (fun s ↦ momentumField ϕ (deriv q_ s)) (gradient V (q_ t)) t) ∧
      ContDiffOn ℝ 1 q_ I_ref ∧
      deriv q_ b = 0 ∧
      q_ b ∈ VcPlus ∧
      V (q_ b) = c ∧
      (∀ t ∈ I_ref \ {b}, c < V (q_ t)) ∧
      Tendsto (deriv q_) (rightAt α) (𝓝 0) ∧
      Tendsto (deriv q_) (leftAt (reflectRightUpper α b)) (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (q_ t) VcMinus) (rightAt α) (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (q_ t) VcMinus) (leftAt (reflectRightUpper α b)) (𝓝 0) ∧
      IsWeakEulerLagrangeOn ϕ V ⟨I_ref, isOpen_openInterval _ _⟩ q_ (deriv q_) ∧
      (∀ t ∈ I_ref, energy ϕ V q_ (deriv q_) t = -c) := by
  intro q_ I_ref
  let q_neg : ℝ → E := fun u ↦ q (-u)
  have hc' := hc.neg_comp
  rw [show -(b : EReal) = ((-b : ℝ) : EReal) from rfl] at hc'
  obtain ⟨hcd2, hEL_diff, hcd1, hdb, hqb_mem, hVqb, hpot, hlimL, hlimR, hdistL, hdistR, hEL, hen⟩ :=
    hc'.reflectLeft_properties hϕ hV hsep.symm
  let p_ := reflectLeft (-b) q_neg
  let J_ref := openInterval (reflectLeftLower (-b) (-α)) (-α)
  have hq_eq : q_ = fun t ↦ p_ (-t) := funext fun t ↦ reflectRight_eq_reflectLeft_neg b q t
  have hI_iff : ∀ t : ℝ, t ∈ I_ref ↔ -t ∈ J_ref := fun t ↦ by
    dsimp only [I_ref, J_ref]
    rw [reflectRightUpper_eq_neg_reflectLeftLower α b]
    have h := mem_openInterval_neg_iff (α := reflectLeftLower (-b) (-α)) (ω := -α) (t := t)
    rwa [neg_neg] at h
  have hI_diff_iff : ∀ t : ℝ, t ∈ I_ref \ {b} ↔ -t ∈ J_ref \ {-b} := fun t ↦ by
    simp only [Set.mem_sdiff, mem_singleton_iff, hI_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 (by linarith)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 (by linarith)⟩⟩
  have hderiv_eq : ∀ t : ℝ, deriv q_ t = -deriv p_ (-t) := fun t ↦ by
    rw [hq_eq]; exact deriv_comp_neg p_ t
  have hlow_lt : reflectLeftLower (-b) (-α) < ⊤ := (reflectLeftLower_lt hc'.lt).trans_le le_top
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hq_eq]
    exact hcd2.comp contDiff_neg.contDiffOn fun t ht ↦ (hI_diff_iff t).1 ht
  · intro t ht
    have ht' := (hI_diff_iff t).1 ht
    have hd := ((hEL_diff (-t) ht').scomp t (hasDerivAt_neg t)).neg
    rw [hq_eq]
    dsimp only [p_, q_neg]
    exact (hd.congr_deriv (by simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by
        dsimp only [Function.comp_def]
        rw [← hq_eq, hderiv_eq s, momentumField_neg]; rfl)
  · rw [hq_eq]
    exact hcd1.comp contDiff_neg.contDiffOn fun t ht ↦ (hI_iff t).1 ht
  · rw [hderiv_eq b, hdb, neg_zero]
  · rw [hq_eq]; simpa [p_, q_neg] using hqb_mem
  · rw [hq_eq]; simpa [p_, q_neg] using hVqb
  · intro t ht; rw [hq_eq]; exact hpot (-t) ((hI_diff_iff t).1 ht)
  · have ht_map : Tendsto Neg.neg (rightAt α) (leftAt (-α)) := by
      simpa [neg_neg] using tendsto_neg_rightAt_neg (-α)
    have hlim0 : Tendsto (fun t ↦ -deriv p_ (-t)) (rightAt α) (𝓝 0) := by
      simpa [Function.comp_def, neg_zero] using (hlimR.comp ht_map).neg
    exact hlim0.congr fun t ↦ (hderiv_eq t).symm
  · have ht_map : Tendsto Neg.neg (leftAt (reflectRightUpper α b))
        (rightAt (reflectLeftLower (-b) (-α))) := by
      rw [reflectRightUpper_eq_neg_reflectLeftLower α b]
      exact tendsto_neg_leftAt_neg hlow_lt
    have hlim0 : Tendsto (fun t ↦ -deriv p_ (-t)) (leftAt (reflectRightUpper α b)) (𝓝 0) := by
      simpa [Function.comp_def, neg_zero] using (hlimL.comp ht_map).neg
    exact hlim0.congr fun t ↦ (hderiv_eq t).symm
  · have ht_map : Tendsto Neg.neg (rightAt α) (leftAt (-α)) := by
      simpa [neg_neg] using tendsto_neg_rightAt_neg (-α)
    simpa [Function.comp_def, hq_eq] using hdistR.comp ht_map
  · have ht_map : Tendsto Neg.neg (leftAt (reflectRightUpper α b))
        (rightAt (reflectLeftLower (-b) (-α))) := by
      rw [reflectRightUpper_eq_neg_reflectLeftLower α b]
      exact tendsto_neg_leftAt_neg hlow_lt
    simpa [Function.comp_def, hq_eq] using hdistL.comp ht_map
  · have hU_eq : (⟨I_ref, isOpen_openInterval _ _⟩ : Opens ℝ) =
        ⟨Neg.neg ⁻¹' J_ref, continuous_neg.isOpen_preimage _ (isOpen_openInterval _ _)⟩ :=
      SetLike.coe_injective (Set.ext hI_iff)
    rw [hU_eq, hq_eq]
    exact hEL.neg_comp.congr_ae EventuallyEq.rfl
      (Eventually.of_forall fun t ↦ (deriv_comp_neg p_ t).symm)
  · intro t ht
    rw [energy_apply, hderiv_eq t, hq_eq, norm_neg]
    simpa [energy_apply] using hen (-t) ((hI_iff t).1 ht)

/-- Homoclinic-type properties when `α = (a : EReal)` is finite and `ω = ⊤`
(`\label{p:homoclinic}`(a)). -/
theorem IsCConnection.homoclinic_left {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : ContDiff ℝ 1 V) {c : ℝ}
    {VcMinus VcPlus : Set E} (hsep : IsSublevelSeparated V c VcMinus VcPlus)
    {a : ℝ} {q : ℝ → E}
    (hc : IsCConnection ϕ V c VcMinus VcPlus (a : EReal) ⊤ q) :
    let q_c := entireConnectingOrbit (a : EReal) ⊤ q
    ContDiff ℝ 1 q_c ∧
      IsW1PhiCurve ϕ q_c ∧
      ContDiffOn ℝ 2 q_c ({a}ᶜ) ∧
      IsWeakEulerLagrangeOn ϕ V ⊤ q_c (deriv q_c) ∧
      (∀ t ≠ a, HasDerivAt (fun s ↦ momentumField ϕ (deriv q_c s)) (gradient V (q_c t)) t) ∧
      (∀ t : ℝ, energy ϕ V q_c (deriv q_c) t = -c) ∧
      deriv q_c a = 0 ∧
      q_c a ∈ VcMinus ∧
      V (q_c a) = c ∧
      (∀ t ≠ a, c < V (q_c t)) ∧
      (∀ t : ℝ, q_c (a - t) = q_c (a + t)) ∧
      Tendsto (deriv q_c) atBot (𝓝 0) ∧
      Tendsto (deriv q_c) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (q_c t) VcPlus) atBot (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (q_c t) VcPlus) atTop (𝓝 0) := by
  intro q_c
  dsimp only [q_c]; rw [entireConnectingOrbit_coe_top]
  obtain ⟨hcd2, hEL_diff, hcd1, hda, hqa_mem, hVqa, hpot, hlimL, hlimR, hdistL, hdistR, hEL, hen⟩ :=
    hc.reflectLeft_properties hϕ hV hsep
  have hI_eq : openInterval (reflectLeftLower a ⊤) ⊤ = univ := by simp
  have hcd1' : ContDiff ℝ 1 (reflectLeft a q) :=
    contDiffOn_univ.1 (hI_eq ▸ hcd1)
  refine ⟨hcd1', isW1PhiCurve_of_contDiff_one hϕ.isNFunction hcd1',
    by simpa [hI_eq, ← compl_eq_univ_sdiff] using hcd2, ?_,
    fun t ht ↦ hEL_diff t ⟨hI_eq.symm ▸ mem_univ t, ht⟩,
    fun t ↦ hen t (hI_eq.symm ▸ mem_univ t), hda, hqa_mem,
    hVqa, fun t ht ↦ hpot t ⟨hI_eq.symm ▸ mem_univ t, ht⟩, reflectLeft_symm a q,
    by simpa [reflectLeftLower_top, rightAt_bot] using hlimL,
    by simpa [leftAt_top] using hlimR,
    by simpa [reflectLeftLower_top, rightAt_bot] using hdistL,
    by simpa [leftAt_top] using hdistR⟩
  simpa [show (⟨openInterval (reflectLeftLower a ⊤) ⊤, isOpen_openInterval _ _⟩ : Opens ℝ) = ⊤ from
    SetLike.coe_injective hI_eq] using hEL

/-- Homoclinic-type properties when `α = ⊥` and `ω = (b : EReal)` is finite
(`\label{p:homoclinic}`(b)). -/
theorem IsCConnection.homoclinic_right {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : ContDiff ℝ 1 V) {c : ℝ}
    {VcMinus VcPlus : Set E} (hsep : IsSublevelSeparated V c VcMinus VcPlus)
    {b : ℝ} {q : ℝ → E}
    (hc : IsCConnection ϕ V c VcMinus VcPlus ⊥ (b : EReal) q) :
    let q_c := entireConnectingOrbit ⊥ (b : EReal) q
    ContDiff ℝ 1 q_c ∧
      IsW1PhiCurve ϕ q_c ∧
      ContDiffOn ℝ 2 q_c ({b}ᶜ) ∧
      IsWeakEulerLagrangeOn ϕ V ⊤ q_c (deriv q_c) ∧
      (∀ t ≠ b, HasDerivAt (fun s ↦ momentumField ϕ (deriv q_c s)) (gradient V (q_c t)) t) ∧
      (∀ t : ℝ, energy ϕ V q_c (deriv q_c) t = -c) ∧
      deriv q_c b = 0 ∧
      q_c b ∈ VcPlus ∧
      V (q_c b) = c ∧
      (∀ t ≠ b, c < V (q_c t)) ∧
      (∀ t : ℝ, q_c (b - t) = q_c (b + t)) ∧
      Tendsto (deriv q_c) atBot (𝓝 0) ∧
      Tendsto (deriv q_c) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (q_c t) VcMinus) atBot (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (q_c t) VcMinus) atTop (𝓝 0) := by
  intro q_c
  dsimp only [q_c]; rw [entireConnectingOrbit_bot_coe]
  obtain ⟨hcd2, hEL_diff, hcd1, hdb, hqb_mem, hVqb, hpot, hlimL, hlimR, hdistL, hdistR, hEL, hen⟩ :=
    hc.reflectRight_properties hϕ hV hsep
  have hI_eq : openInterval ⊥ (reflectRightUpper ⊥ b) = univ := by simp
  have hcd1' : ContDiff ℝ 1 (reflectRight b q) :=
    contDiffOn_univ.1 (hI_eq ▸ hcd1)
  refine ⟨hcd1', isW1PhiCurve_of_contDiff_one hϕ.isNFunction hcd1',
    by simpa [hI_eq, ← compl_eq_univ_sdiff] using hcd2, ?_,
    fun t ht ↦ hEL_diff t ⟨hI_eq.symm ▸ mem_univ t, ht⟩,
    fun t ↦ hen t (hI_eq.symm ▸ mem_univ t), hdb, hqb_mem,
    hVqb, fun t ht ↦ hpot t ⟨hI_eq.symm ▸ mem_univ t, ht⟩, reflectRight_symm b q,
    by simpa [rightAt_bot] using hlimL,
    by simpa [reflectRightUpper_bot, leftAt_top] using hlimR,
    by simpa [rightAt_bot] using hdistL,
    by simpa [reflectRightUpper_bot, leftAt_top] using hdistR⟩
  simpa [show (⟨openInterval ⊥ (reflectRightUpper ⊥ b), isOpen_openInterval _ _⟩ : Opens ℝ) = ⊤ from
    SetLike.coe_injective hI_eq] using hEL

end ReflectedAndHomoclinic

/-! ### Positive witness -/

section Witnesses

/-- Positive witness for `reflectLeft`, `reflectRight`, and `brakeOrbit` symmetry and periodicity
on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`). -/
theorem reflect_and_brakeOrbit_witness (d : ℕ) [NeZero d] :
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
    let q : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ Real.sin (Real.pi * t / 2) • e₀
    (∀ t : ℝ, reflectLeft 0 q (-t) = reflectLeft 0 q t) ∧
      (∀ t : ℝ, reflectRight 1 q (1 - t) = reflectRight 1 q (1 + t)) ∧
      Function.Periodic (brakeOrbit 0 1 q) 2 ∧
      Set.range (brakeOrbit 0 1 q) = q '' Icc 0 1 := by
  intro e₀ q
  refine ⟨fun t ↦ by simpa using reflectLeft_symm 0 q t,
    reflectRight_symm 1 q, by simpa using brakeOrbit_periodic 0 1 q,
    range_brakeOrbit zero_lt_one q⟩

end Witnesses

end Papers.arxiv_2606_22031
