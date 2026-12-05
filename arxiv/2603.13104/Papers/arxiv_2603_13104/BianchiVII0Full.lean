module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ester Beatriz, Everaldo M. Bonotto,
   Phillipo Lappicy, "The Bianchi IX attractor in modified gravity", arXiv:2603.13104,
   https://arxiv.org/abs/2603.13104, DOI: https://doi.org/10.1063/5.0333743. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_13104/README.md.
-/

public import Papers.arxiv_2603_13104.BianchiVII0Super
import Papers.arxiv_2603_13104.BianchiVI0

/-!
# Full `ℤ₂ × D₃` Equivariant Bianchi Type VII₀ Classification in Hořava Gravity

Complete `ℤ₂ × D₃`-equivariant limit-set classification across all of `BianchiVII0Five` in the
subcritical (`v ∈ (0, 1 / 2)`), critical (`v = 1 / 2`), and supercritical (`v ∈ (1 / 2, 1)`)
regimes under standard Lean axioms (`main.tex`), together with the
backward-unboundedness and forward-boundedness corollaries for supercritical type `VII₀` orbits.

## Main declarations

* **Full `ℤ₂ × D₃` classification on `BianchiVII0Five`**:
  `bianchiVII0_subcritical_limitSets`, `bianchiVII0_critical_limitSets`,
  `bianchiVII0_supercritical_limitSets`.
* **Supercritical boundedness & backward blowup corollaries**:
  `alphaLimitSet_eq_empty_of_mem_bianchiVII0Five_supercritical`,
  `not_isBounded_atBot_of_mem_bianchiVII0Five_supercritical`,
  `isBounded_atTop_of_mem_bianchiVII0Five_supercritical`.

## Source correspondence

* `main.tex`: `\label{lem:genVIVIIalpha}`. Errata: none.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2603_13104

/-! ### Full `ℤ₂ × D₃` Equivariant Classification on `BianchiVII0Five` -/

section FullClassification

private theorem alphaLimitSet_comp_equiv
    (e : EuclideanSpace ℝ (Fin 5) ≃L[ℝ] EuclideanSpace ℝ (Fin 5))
    (γ : ℝ → EuclideanSpace ℝ (Fin 5)) :
    ODE.alphaLimitSet (e ∘ γ) = e '' ODE.alphaLimitSet γ := by
  rw [ODE.alphaLimitSet_eq_omegaLimitSet_neg, ODE.alphaLimitSet_eq_omegaLimitSet_neg]
  exact omegaLimitSet_comp_equiv e (fun t ↦ γ (-t))

private theorem mem_lrsPlus5_negN5_iff {y : EuclideanSpace ℝ (Fin 5)} :
    negN5 y ∈ LRSPlus5 ↔ y ∈ LRSPlus5 := by
  simp only [mem_lrsPlus5_iff, negN5_apply, Matrix.cons_val, neg_eq_zero, neg_inj, neg_ne_zero]

private theorem mem_lrsMinus5_negN5_iff {y : EuclideanSpace ℝ (Fin 5)} :
    negN5 y ∈ LRSMinus5 ↔ y ∈ LRSMinus5 := by
  simp only [mem_lrsMinus5_iff, negN5_apply, Matrix.cons_val, neg_eq_zero, neg_inj, neg_ne_zero]

private theorem mem_bianchiVII0Slot1Five_iff_negN5 {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ BianchiVII0Slot1Five ↔ y ∈ BianchiVII0Pos1Five ∨ negN5 y ∈ BianchiVII0Pos1Five := by
  simp only [mem_bianchiVII0Slot1Five_iff, mem_bianchiVII0Pos1Five_iff, constraint5_negN5,
    negN5_apply, Matrix.cons_val, neg_eq_zero, neg_pos, mul_pos_iff]; tauto

private theorem mem_bianchiVII0Five_iff_cycle5 {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ BianchiVII0Five ↔
      y ∈ BianchiVII0Slot1Five ∨ cycle5 y ∈ BianchiVII0Slot1Five ∨
        cycle5.symm y ∈ BianchiVII0Slot1Five := by
  simp only [mem_bianchiVII0Five_iff, mem_bianchiVII0Slot1Five_iff, constraint5_cycle5,
    constraint5_cycle5_symm, cycle5_apply, cycle5_symm_apply, Matrix.cons_val]; tauto

private theorem not_mem_slot1_cycle_of_slot1 {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ BianchiVII0Slot1Five) :
    cycle5 y ∉ BianchiVII0Slot1Five ∧ cycle5.symm y ∉ BianchiVII0Slot1Five := by
  have h34 := mul_ne_zero_iff.mp hy.2.2.ne'
  exact ⟨fun hc ↦ h34.1 (by simpa [cycle5_apply] using hc.2.1),
    fun hc ↦ h34.2 (by simpa [cycle5_symm_apply] using hc.2.1)⟩

private theorem cycle5_cycle5_eq_symm (y : EuclideanSpace ℝ (Fin 5)) :
    cycle5 (cycle5 y) = cycle5.symm y :=
  cycle5.injective (by rw [cycle5.apply_symm_apply, cycle5_cycle5_cycle5])

private theorem cycle5_symm_symm_eq (y : EuclideanSpace ℝ (Fin 5)) :
    cycle5.symm (cycle5.symm y) = cycle5 y := by
  apply cycle5.injective
  rw [cycle5.apply_symm_apply, cycle5_cycle5_eq_symm]

private theorem lrs_iff_of_slot1 {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ BianchiVII0Slot1Five) :
    (y ∈ LRSPlus5 ∪ cycle5 ⁻¹' LRSPlus5 ∪ cycle5.symm ⁻¹' LRSPlus5 ↔ y ∈ LRSPlus5) ∧
    (y ∈ LRSMinus5 ∪ cycle5 ⁻¹' LRSMinus5 ∪ cycle5.symm ⁻¹' LRSMinus5 ↔ y ∈ LRSMinus5) :=
  ⟨⟨by rintro ((h | h) | h)
       · exact h
       · exact absurd (lrsPlus5_subset_bianchiVII0Slot1Five h) (not_mem_slot1_cycle_of_slot1 hy).1
       · exact absurd (lrsPlus5_subset_bianchiVII0Slot1Five h)
           (not_mem_slot1_cycle_of_slot1 hy).2,
    fun h ↦ Or.inl (Or.inl h)⟩,
   ⟨by rintro ((h | h) | h)
       · exact h
       · exact absurd (lrsMinus5_subset_bianchiVII0Slot1Five h) (not_mem_slot1_cycle_of_slot1 hy).1
       · exact absurd (lrsMinus5_subset_bianchiVII0Slot1Five h)
           (not_mem_slot1_cycle_of_slot1 hy).2,
    fun h ↦ Or.inl (Or.inl h)⟩⟩

private theorem tendsto_kasner_comp_negN5 {l : Filter ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {p : EuclideanSpace ℝ (Fin 5)} (hp : p ∈ kasnerCircle5)
    (hlim : Tendsto (negN5 ∘ γ) l (𝓝 p)) : Tendsto γ l (𝓝 p) := by
  have heq : γ = negN5 ∘ (negN5 ∘ γ) := funext fun t ↦ (negN5_negN5 (γ t)).symm
  rw [heq, ← negN5_eq_self_of_mem_kasnerCircle5 hp]
  exact negN5.continuous.tendsto p |>.comp hlim

private theorem tendsto_equiv_symm {l : Filter ℝ}
    (e : EuclideanSpace ℝ (Fin 5) ≃L[ℝ] EuclideanSpace ℝ (Fin 5))
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {p : EuclideanSpace ℝ (Fin 5)}
    (hlim : Tendsto (e ∘ γ) l (𝓝 p)) : Tendsto γ l (𝓝 (e.symm p)) := by
  have heq : γ = e.symm ∘ (e ∘ γ) := funext fun t ↦ (e.symm_apply_apply (γ t)).symm
  rw [heq]; exact e.symm.continuous.tendsto p |>.comp hlim

private theorem alphaLimitSet_empty_of_comp_equiv
    (e : EuclideanSpace ℝ (Fin 5) ≃L[ℝ] EuclideanSpace ℝ (Fin 5))
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (h : ODE.alphaLimitSet (e ∘ γ) = ∅) :
    ODE.alphaLimitSet γ = ∅ := by
  rw [alphaLimitSet_comp_equiv, image_eq_empty] at h; exact h

private theorem omegaLimitSet_empty_of_comp_equiv
    (e : EuclideanSpace ℝ (Fin 5) ≃L[ℝ] EuclideanSpace ℝ (Fin 5))
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (h : ODE.omegaLimitSet (e ∘ γ) = ∅) :
    ODE.omegaLimitSet γ = ∅ := by
  rw [omegaLimitSet_comp_equiv, image_eq_empty] at h; exact h

private theorem norm_atBot_of_sum34_atTop {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (h : Tendsto (fun t ↦ γ t 3 + γ t 4) atBot atTop) :
    Tendsto (fun t ↦ ‖γ t‖) atBot atTop := by
  have hle (t : ℝ) : γ t 3 + γ t 4 ≤ 2 * ‖γ t‖ := by
    have h3 : γ t 3 ≤ ‖γ t‖ := (le_abs_self _).trans (PiLp.norm_apply_le (γ t) 3)
    have h4 : γ t 4 ≤ ‖γ t‖ := (le_abs_self _).trans (PiLp.norm_apply_le (γ t) 4)
    linarith
  have h2 : Tendsto (fun t ↦ 2 * ‖γ t‖) atBot atTop := tendsto_atTop_mono hle h
  rw [tendsto_atBot_atTop] at h2 ⊢
  intro B; obtain ⟨T, hT⟩ := h2 (2 * B); exact ⟨T, fun t ht ↦ by linarith [hT t ht]⟩

private theorem norm_atBot_of_comp_equiv
    (e : EuclideanSpace ℝ (Fin 5) ≃L[ℝ] EuclideanSpace ℝ (Fin 5))
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (h : Tendsto (fun t ↦ ‖(e ∘ γ) t‖) atBot atTop) :
    Tendsto (fun t ↦ ‖γ t‖) atBot atTop := by
  let C : ℝ := ‖e.toContinuousLinearMap‖
  have hC : 0 < C := norm_pos_iff.mpr fun hc ↦ by
    have h1 : e (WithLp.toLp 2 ![1, 0, 0, 0, 0]) = 0 :=
      congrArg (fun (f : EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5)) ↦ f _) hc
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 5) ↦ z 0)
      (e.injective (h1.trans e.map_zero.symm))
    simp at h0
  have hC_top : Tendsto (fun t ↦ C * ‖γ t‖) atBot atTop :=
    tendsto_atTop_mono (fun t ↦ e.toContinuousLinearMap.le_opNorm (γ t)) h
  rw [tendsto_atBot_atTop] at hC_top ⊢
  intro B; obtain ⟨T, hT⟩ := hC_top (C * B)
  exact ⟨T, fun t ht ↦ le_of_mul_le_mul_left (hT t ht) hC⟩

private theorem isBounded_of_comp_equiv
    (e : EuclideanSpace ℝ (Fin 5) ≃L[ℝ] EuclideanSpace ℝ (Fin 5))
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {S : Set ℝ}
    (hbdd : Bornology.IsBounded ((e ∘ γ) '' S)) : Bornology.IsBounded (γ '' S) := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hbdd
  refine isBounded_iff_forall_norm_le.mpr ⟨‖e.symm.toContinuousLinearMap‖ * B, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  calc ‖γ t‖ = ‖e.symm ((e ∘ γ) t)‖ := by simp [Function.comp_apply]
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖(e ∘ γ) t‖ :=
        e.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * B :=
        mul_le_mul_of_nonneg_left (hB _ ⟨t, ht, rfl⟩) (norm_nonneg _)

private theorem bianchiVII0Slot1_subcritical_limitSets {v : ℝ} (hv : v ∈ Ioo 0 (1 / 2))
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (h0 : γ 0 ∈ BianchiVII0Slot1Five) :
    ((γ 0 ∈ LRSPlus5 → Tendsto (fun t ↦ |γ t 3|) atBot atTop ∧ ODE.alphaLimitSet γ = ∅) ∧
      (γ 0 ∉ LRSPlus5 → ∃ p_α ∈ kasnerArc2 v ∩ kasnerArc3 v,
        Tendsto γ atBot (𝓝 p_α) ∧ ODE.alphaLimitSet γ = {p_α})) ∧
    ((γ 0 ∈ LRSMinus5 → Tendsto (fun t ↦ |γ t 3|) atTop atTop ∧ ODE.omegaLimitSet γ = ∅) ∧
      (γ 0 ∉ LRSMinus5 → ∃ p_ω ∈ kasnerStableSetVIVII5 v,
        Tendsto γ atTop (𝓝 p_ω) ∧ ODE.omegaLimitSet γ = {p_ω})) := by
  rcases mem_bianchiVII0Slot1Five_iff_negN5.mp h0 with hpos | hneg
  · have hmem := mem_bianchiVII0Pos1Five_of_isSolution5On convex_univ (mem_univ 0) hγ hpos
    have hfwd := bianchiVII0Pos1_subcritical_forward hv.1 hv.2 hγ fun t ↦ hmem t (mem_univ t)
    have hbwd := bianchiVII0Pos1_subcritical_backward hv.1 hv.2 hγ fun t ↦ hmem t (mem_univ t)
    exact ⟨⟨fun h ↦ let r := hbwd.1 h; ⟨tendsto_abs_atTop_atTop.comp r.2.1, r.2.2⟩, hbwd.2⟩,
      ⟨fun h ↦ let r := hfwd.1 h; ⟨tendsto_abs_atTop_atTop.comp r.2.1, r.2.2⟩, hfwd.2⟩⟩
  · have hγn := isSolution5On_comp_negN5_iff.mpr hγ
    have hmem := mem_bianchiVII0Pos1Five_of_isSolution5On convex_univ (mem_univ 0) hγn hneg
    have hfwd := bianchiVII0Pos1_subcritical_forward hv.1 hv.2 hγn fun t ↦ hmem t (mem_univ t)
    have hbwd := bianchiVII0Pos1_subcritical_backward hv.1 hv.2 hγn fun t ↦ hmem t (mem_univ t)
    refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · obtain ⟨_, htop, hα⟩ := hbwd.1 (mem_lrsPlus5_negN5_iff.mpr h)
      exact ⟨(tendsto_abs_atTop_atTop.comp htop).congr fun t ↦ by
          simp [negN5_apply],
        alphaLimitSet_empty_of_comp_equiv negN5 hα⟩
    · obtain ⟨p_α, hp_α, hlim, _⟩ := hbwd.2 (mt mem_lrsPlus5_negN5_iff.mp h)
      have hlim' := tendsto_kasner_comp_negN5 hp_α.1.1 hlim
      exact ⟨p_α, hp_α, hlim', ODE.alphaLimitSet_eq_singleton_of_tendsto hlim'⟩
    · obtain ⟨_, htop, hω⟩ := hfwd.1 (mem_lrsMinus5_negN5_iff.mpr h)
      exact ⟨(tendsto_abs_atTop_atTop.comp htop).congr fun t ↦ by
          simp [negN5_apply],
        omegaLimitSet_empty_of_comp_equiv negN5 hω⟩
    · obtain ⟨p_ω, hp_ω, hlim, _⟩ := hfwd.2 (mt mem_lrsMinus5_negN5_iff.mp h)
      have hlim' := tendsto_kasner_comp_negN5 hp_ω.1 hlim
      exact ⟨p_ω, hp_ω, hlim', ODE.omegaLimitSet_eq_singleton_of_tendsto hlim'⟩

/-- Full `ℤ₂ × D₃`-equivariant subcritical limit-set classification on `BianchiVII0Five`
(`v ∈ (0, 1 / 2)`). -/
theorem bianchiVII0_subcritical_limitSets {v : ℝ} (hv : v ∈ Ioo 0 (1 / 2))
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (h0 : γ 0 ∈ BianchiVII0Five) :
    ((γ 0 ∈ LRSPlus5 ∪ cycle5 ⁻¹' LRSPlus5 ∪ cycle5.symm ⁻¹' LRSPlus5 →
        (∃ i : Fin 5, (i = 2 ∨ i = 3 ∨ i = 4) ∧ Tendsto (fun t ↦ |γ t i|) atBot atTop) ∧
          ODE.alphaLimitSet γ = ∅) ∧
      (γ 0 ∉ LRSPlus5 ∪ cycle5 ⁻¹' LRSPlus5 ∪ cycle5.symm ⁻¹' LRSPlus5 →
        ∃ p_α ∈ (kasnerArc2 v ∩ kasnerArc3 v) ∪ (kasnerArc3 v ∩ kasnerArc1 v) ∪
            (kasnerArc1 v ∩ kasnerArc2 v),
          Tendsto γ atBot (𝓝 p_α) ∧ ODE.alphaLimitSet γ = {p_α})) ∧
    ((γ 0 ∈ LRSMinus5 ∪ cycle5 ⁻¹' LRSMinus5 ∪ cycle5.symm ⁻¹' LRSMinus5 →
        (∃ i : Fin 5, (i = 2 ∨ i = 3 ∨ i = 4) ∧ Tendsto (fun t ↦ |γ t i|) atTop atTop) ∧
          ODE.omegaLimitSet γ = ∅) ∧
      (γ 0 ∉ LRSMinus5 ∪ cycle5 ⁻¹' LRSMinus5 ∪ cycle5.symm ⁻¹' LRSMinus5 →
        ∃ p_ω ∈ kasnerStableSetVIVII5 v ∪
              (kasnerCircle5 \ (kasnerArcInt3 v ∪ kasnerArcInt1 v)) ∪
              (kasnerCircle5 \ (kasnerArcInt1 v ∪ kasnerArcInt2 v)),
          Tendsto γ atTop (𝓝 p_ω) ∧ ODE.omegaLimitSet γ = {p_ω})) := by
  rcases mem_bianchiVII0Five_iff_cycle5.mp h0 with h1 | h2 | h3
  · obtain ⟨hL, hnot⟩ := lrs_iff_of_slot1 h1
    obtain ⟨hb, hf⟩ := bianchiVII0Slot1_subcritical_limitSets hv hγ h1
    exact ⟨⟨fun h ↦ let r := hb.1 (hL.mp h); ⟨⟨3, Or.inr (Or.inl rfl), r.1⟩, r.2⟩,
        fun h ↦ let ⟨p, hp, l, s⟩ := hb.2 (mt hL.mpr h); ⟨p, Or.inl (Or.inl hp), l, s⟩⟩,
      ⟨fun h ↦ let r := hf.1 (hnot.mp h); ⟨⟨3, Or.inr (Or.inl rfl), r.1⟩, r.2⟩,
        fun h ↦ let ⟨p, hp, l, s⟩ := hf.2 (mt hnot.mpr h); ⟨p, Or.inl (Or.inl hp), l, s⟩⟩⟩
  · have hns := not_mem_slot1_cycle_of_slot1 h2
    have hL : γ 0 ∈ LRSPlus5 ∪ cycle5 ⁻¹' LRSPlus5 ∪ cycle5.symm ⁻¹' LRSPlus5 ↔
        cycle5 (γ 0) ∈ LRSPlus5 :=
      ⟨by rintro ((h | h) | h)
          · exact absurd (lrsPlus5_subset_bianchiVII0Slot1Five h)
              (by simpa [cycle5.symm_apply_apply] using hns.2)
          · exact h
          · exact absurd (lrsPlus5_subset_bianchiVII0Slot1Five h)
              (by rw [← cycle5_cycle5_eq_symm] at *; exact hns.1),
       fun h ↦ Or.inl (Or.inr h)⟩
    have hM : γ 0 ∈ LRSMinus5 ∪ cycle5 ⁻¹' LRSMinus5 ∪ cycle5.symm ⁻¹' LRSMinus5 ↔
        cycle5 (γ 0) ∈ LRSMinus5 :=
      ⟨by rintro ((h | h) | h)
          · exact absurd (lrsMinus5_subset_bianchiVII0Slot1Five h)
              (by simpa [cycle5.symm_apply_apply] using hns.2)
          · exact h
          · exact absurd (lrsMinus5_subset_bianchiVII0Slot1Five h)
              (by rw [← cycle5_cycle5_eq_symm] at *; exact hns.1),
       fun h ↦ Or.inl (Or.inr h)⟩
    obtain ⟨hb, hf⟩ := bianchiVII0Slot1_subcritical_limitSets hv
      (isSolution5On_comp_cycle5_iff.mpr hγ) h2
    refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · obtain ⟨htop, hα⟩ := hb.1 (hL.mp h)
      exact ⟨⟨4, Or.inr (Or.inr rfl), by simpa [cycle5_apply] using htop⟩,
        alphaLimitSet_empty_of_comp_equiv cycle5 hα⟩
    · obtain ⟨p_α, hp_α, hlim, _⟩ := hb.2 (mt hL.mpr h)
      have hlim' := tendsto_equiv_symm cycle5 hlim
      exact ⟨cycle5.symm p_α, Or.inl (Or.inr ⟨mem_kasnerArc3_cycle5_symm_iff.mpr hp_α.1,
        mem_kasnerArc1_cycle5_symm_iff.mpr hp_α.2⟩), hlim',
        ODE.alphaLimitSet_eq_singleton_of_tendsto hlim'⟩
    · obtain ⟨htop, hω⟩ := hf.1 (hM.mp h)
      exact ⟨⟨4, Or.inr (Or.inr rfl), by simpa [cycle5_apply] using htop⟩,
        omegaLimitSet_empty_of_comp_equiv cycle5 hω⟩
    · obtain ⟨p_ω, hp_ω, hlim, _⟩ := hf.2 (mt hM.mpr h)
      have hlim' := tendsto_equiv_symm cycle5 hlim
      exact ⟨cycle5.symm p_ω, cycle5_symm_mem_kasnerStable_union hp_ω, hlim',
        ODE.omegaLimitSet_eq_singleton_of_tendsto hlim'⟩
  · have hns := not_mem_slot1_cycle_of_slot1 h3
    have hL : γ 0 ∈ LRSPlus5 ∪ cycle5 ⁻¹' LRSPlus5 ∪ cycle5.symm ⁻¹' LRSPlus5 ↔
        cycle5.symm (γ 0) ∈ LRSPlus5 :=
      ⟨by rintro ((h | h) | h)
          · exact absurd (lrsPlus5_subset_bianchiVII0Slot1Five h)
              (by simpa [cycle5.apply_symm_apply] using hns.1)
          · exact absurd (lrsPlus5_subset_bianchiVII0Slot1Five h)
              (by rw [← cycle5_symm_symm_eq] at *; exact hns.2)
          · exact h,
       fun h ↦ Or.inr h⟩
    have hM : γ 0 ∈ LRSMinus5 ∪ cycle5 ⁻¹' LRSMinus5 ∪ cycle5.symm ⁻¹' LRSMinus5 ↔
        cycle5.symm (γ 0) ∈ LRSMinus5 :=
      ⟨by rintro ((h | h) | h)
          · exact absurd (lrsMinus5_subset_bianchiVII0Slot1Five h)
              (by simpa [cycle5.apply_symm_apply] using hns.1)
          · exact absurd (lrsMinus5_subset_bianchiVII0Slot1Five h)
              (by rw [← cycle5_symm_symm_eq] at *; exact hns.2)
          · exact h,
       fun h ↦ Or.inr h⟩
    obtain ⟨hb, hf⟩ := bianchiVII0Slot1_subcritical_limitSets hv
      (isSolution5On_comp_cycle5_symm_iff.mpr hγ) h3
    refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · obtain ⟨htop, hα⟩ := hb.1 (hL.mp h)
      exact ⟨⟨2, Or.inl rfl, by simpa [cycle5_symm_apply] using htop⟩,
        alphaLimitSet_empty_of_comp_equiv cycle5.symm hα⟩
    · obtain ⟨p_α, hp_α, hlim, _⟩ := hb.2 (mt hL.mpr h)
      have hlim' := tendsto_equiv_symm cycle5.symm hlim
      exact ⟨cycle5 p_α, Or.inr ⟨mem_kasnerArc1_cycle5_iff.mpr hp_α.1,
        mem_kasnerArc2_cycle5_iff.mpr hp_α.2⟩,
        hlim', ODE.alphaLimitSet_eq_singleton_of_tendsto hlim'⟩
    · obtain ⟨htop, hω⟩ := hf.1 (hM.mp h)
      exact ⟨⟨2, Or.inl rfl, by simpa [cycle5_symm_apply] using htop⟩,
        omegaLimitSet_empty_of_comp_equiv cycle5.symm hω⟩
    · obtain ⟨p_ω, hp_ω, hlim, _⟩ := hf.2 (mt hM.mpr h)
      have hlim' := tendsto_equiv_symm cycle5.symm hlim
      exact ⟨cycle5 p_ω, cycle5_mem_kasnerStable_union hp_ω, hlim',
        ODE.omegaLimitSet_eq_singleton_of_tendsto hlim'⟩

private theorem bianchiVII0Slot1_critical_limitSets {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hγ : IsSolution5On (1 / 2) γ univ) (h0 : γ 0 ∈ BianchiVII0Slot1Five) :
    ((γ 0 ∈ LRSPlus5 → Tendsto (fun t ↦ |γ t 3|) atBot atTop ∧ ODE.alphaLimitSet γ = ∅) ∧
      (γ 0 ∉ LRSPlus5 → ∃ p_α ∈ LRSMinus5,
        Tendsto γ atBot (𝓝 p_α) ∧ ODE.alphaLimitSet γ = {p_α})) ∧
    ((γ 0 ∈ LRSMinus5 → (∀ t : ℝ, γ t = γ 0) ∧ ODE.omegaLimitSet γ = {γ 0}) ∧
      (γ 0 ∉ LRSMinus5 → ∃ p_ω ∈ kasnerStableSetVIVII5 (1 / 2),
        Tendsto γ atTop (𝓝 p_ω) ∧ ODE.omegaLimitSet γ = {p_ω})) := by
  rcases mem_bianchiVII0Slot1Five_iff_negN5.mp h0 with hpos | hneg
  · have hmem := mem_bianchiVII0Pos1Five_of_isSolution5On convex_univ (mem_univ 0) hγ hpos
    have hfwd := bianchiVII0Pos1_critical_forward hγ fun t ↦ hmem t (mem_univ t)
    have hbwd := bianchiVII0Pos1_critical_backward hγ fun t ↦ hmem t (mem_univ t)
    exact ⟨⟨fun h ↦ let r := hbwd.1 h; ⟨tendsto_abs_atTop_atTop.comp r.2.1, r.2.2⟩,
        fun h ↦ let ⟨p, hp, _, l, s⟩ := hbwd.2 h; ⟨p, hp, l, s⟩⟩,
      hfwd⟩
  · have hγn := isSolution5On_comp_negN5_iff.mpr hγ
    have hmem := mem_bianchiVII0Pos1Five_of_isSolution5On convex_univ (mem_univ 0) hγn hneg
    have hfwd := bianchiVII0Pos1_critical_forward hγn fun t ↦ hmem t (mem_univ t)
    have hbwd := bianchiVII0Pos1_critical_backward hγn fun t ↦ hmem t (mem_univ t)
    refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · obtain ⟨_, htop, hα⟩ := hbwd.1 (mem_lrsPlus5_negN5_iff.mpr h)
      exact ⟨(tendsto_abs_atTop_atTop.comp htop).congr fun t ↦ by
          simp [negN5_apply],
        alphaLimitSet_empty_of_comp_equiv negN5 hα⟩
    · obtain ⟨p_α, hp_α, _, hlim, _⟩ := hbwd.2 (mt mem_lrsPlus5_negN5_iff.mp h)
      have hlim' := tendsto_equiv_symm negN5 hlim
      exact ⟨negN5 p_α, mem_lrsMinus5_negN5_iff.mpr hp_α, by simpa using hlim',
        ODE.alphaLimitSet_eq_singleton_of_tendsto (by simpa using hlim')⟩
    · obtain ⟨hconst, _⟩ := hfwd.1 (mem_lrsMinus5_negN5_iff.mpr h)
      have hconst' : ∀ t : ℝ, γ t = γ 0 := fun t ↦ negN5.injective (hconst t)
      have hlim' : Tendsto γ atTop (𝓝 (γ 0)) := tendsto_const_nhds.congr fun t ↦ (hconst' t).symm
      exact ⟨hconst', ODE.omegaLimitSet_eq_singleton_of_tendsto hlim'⟩
    · obtain ⟨p_ω, hp_ω, hlim, _⟩ := hfwd.2 (mt mem_lrsMinus5_negN5_iff.mp h)
      have hlim' := tendsto_kasner_comp_negN5 hp_ω.1 hlim
      exact ⟨p_ω, hp_ω, hlim', ODE.omegaLimitSet_eq_singleton_of_tendsto hlim'⟩

/-- Full `ℤ₂ × D₃`-equivariant critical limit-set classification on `BianchiVII0Five` (`v = 1 / 2`).
-/
theorem bianchiVII0_critical_limitSets {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hγ : IsSolution5On (1 / 2) γ univ) (h0 : γ 0 ∈ BianchiVII0Five) :
    ((γ 0 ∈ LRSPlus5 ∪ cycle5 ⁻¹' LRSPlus5 ∪ cycle5.symm ⁻¹' LRSPlus5 →
        (∃ i : Fin 5, (i = 2 ∨ i = 3 ∨ i = 4) ∧ Tendsto (fun t ↦ |γ t i|) atBot atTop) ∧
          ODE.alphaLimitSet γ = ∅) ∧
      (γ 0 ∉ LRSPlus5 ∪ cycle5 ⁻¹' LRSPlus5 ∪ cycle5.symm ⁻¹' LRSPlus5 →
        ∃ p_α ∈ LRSMinus5 ∪ cycle5 ⁻¹' LRSMinus5 ∪ cycle5.symm ⁻¹' LRSMinus5,
          Tendsto γ atBot (𝓝 p_α) ∧ ODE.alphaLimitSet γ = {p_α})) ∧
    ((γ 0 ∈ LRSMinus5 ∪ cycle5 ⁻¹' LRSMinus5 ∪ cycle5.symm ⁻¹' LRSMinus5 →
        (∀ t : ℝ, γ t = γ 0) ∧ ODE.omegaLimitSet γ = {γ 0}) ∧
      (γ 0 ∉ LRSMinus5 ∪ cycle5 ⁻¹' LRSMinus5 ∪ cycle5.symm ⁻¹' LRSMinus5 →
        ∃ p_ω ∈ kasnerStableSetVIVII5 (1 / 2) ∪
              (kasnerCircle5 \ (kasnerArcInt3 (1 / 2) ∪ kasnerArcInt1 (1 / 2))) ∪
              (kasnerCircle5 \ (kasnerArcInt1 (1 / 2) ∪ kasnerArcInt2 (1 / 2))),
          Tendsto γ atTop (𝓝 p_ω) ∧ ODE.omegaLimitSet γ = {p_ω})) := by
  rcases mem_bianchiVII0Five_iff_cycle5.mp h0 with h1 | h2 | h3
  · obtain ⟨hL, hM⟩ := lrs_iff_of_slot1 h1
    obtain ⟨hb, hf⟩ := bianchiVII0Slot1_critical_limitSets hγ h1
    exact ⟨⟨fun h ↦ let r := hb.1 (hL.mp h); ⟨⟨3, Or.inr (Or.inl rfl), r.1⟩, r.2⟩,
        fun h ↦ let ⟨p, hp, l, s⟩ := hb.2 (mt hL.mpr h); ⟨p, Or.inl (Or.inl hp), l, s⟩⟩,
      ⟨fun h ↦ hf.1 (hM.mp h),
        fun h ↦ let ⟨p, hp, l, s⟩ := hf.2 (mt hM.mpr h); ⟨p, Or.inl (Or.inl hp), l, s⟩⟩⟩
  · have hns := not_mem_slot1_cycle_of_slot1 h2
    have hL : γ 0 ∈ LRSPlus5 ∪ cycle5 ⁻¹' LRSPlus5 ∪ cycle5.symm ⁻¹' LRSPlus5 ↔
        cycle5 (γ 0) ∈ LRSPlus5 :=
      ⟨by rintro ((h | h) | h)
          · exact absurd (lrsPlus5_subset_bianchiVII0Slot1Five h)
              (by simpa [cycle5.symm_apply_apply] using hns.2)
          · exact h
          · exact absurd (lrsPlus5_subset_bianchiVII0Slot1Five h)
              (by rw [← cycle5_cycle5_eq_symm] at *; exact hns.1),
       fun h ↦ Or.inl (Or.inr h)⟩
    have hM : γ 0 ∈ LRSMinus5 ∪ cycle5 ⁻¹' LRSMinus5 ∪ cycle5.symm ⁻¹' LRSMinus5 ↔
        cycle5 (γ 0) ∈ LRSMinus5 :=
      ⟨by rintro ((h | h) | h)
          · exact absurd (lrsMinus5_subset_bianchiVII0Slot1Five h)
              (by simpa [cycle5.symm_apply_apply] using hns.2)
          · exact h
          · exact absurd (lrsMinus5_subset_bianchiVII0Slot1Five h)
              (by rw [← cycle5_cycle5_eq_symm] at *; exact hns.1),
       fun h ↦ Or.inl (Or.inr h)⟩
    obtain ⟨hb, hf⟩ := bianchiVII0Slot1_critical_limitSets
      (isSolution5On_comp_cycle5_iff.mpr hγ) h2
    refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · obtain ⟨htop, hα⟩ := hb.1 (hL.mp h)
      exact ⟨⟨4, Or.inr (Or.inr rfl), by simpa [cycle5_apply] using htop⟩,
        alphaLimitSet_empty_of_comp_equiv cycle5 hα⟩
    · obtain ⟨p_α, hp_α, hlim, _⟩ := hb.2 (mt hL.mpr h)
      have hlim' := tendsto_equiv_symm cycle5 hlim
      exact ⟨cycle5.symm p_α, Or.inl (Or.inr (by simpa [mem_preimage, cycle5.apply_symm_apply]
        using hp_α)), hlim', ODE.alphaLimitSet_eq_singleton_of_tendsto hlim'⟩
    · obtain ⟨hconst, _⟩ := hf.1 (hM.mp h)
      have hconst' : ∀ t : ℝ, γ t = γ 0 := fun t ↦ cycle5.injective (hconst t)
      have hlim' : Tendsto γ atTop (𝓝 (γ 0)) := tendsto_const_nhds.congr fun t ↦ (hconst' t).symm
      exact ⟨hconst', ODE.omegaLimitSet_eq_singleton_of_tendsto hlim'⟩
    · obtain ⟨p_ω, hp_ω, hlim, _⟩ := hf.2 (mt hM.mpr h)
      have hlim' := tendsto_equiv_symm cycle5 hlim
      exact ⟨cycle5.symm p_ω, cycle5_symm_mem_kasnerStable_union hp_ω, hlim',
        ODE.omegaLimitSet_eq_singleton_of_tendsto hlim'⟩
  · have hns := not_mem_slot1_cycle_of_slot1 h3
    have hL : γ 0 ∈ LRSPlus5 ∪ cycle5 ⁻¹' LRSPlus5 ∪ cycle5.symm ⁻¹' LRSPlus5 ↔
        cycle5.symm (γ 0) ∈ LRSPlus5 :=
      ⟨by rintro ((h | h) | h)
          · exact absurd (lrsPlus5_subset_bianchiVII0Slot1Five h)
              (by simpa [cycle5.apply_symm_apply] using hns.1)
          · exact absurd (lrsPlus5_subset_bianchiVII0Slot1Five h)
              (by rw [← cycle5_symm_symm_eq] at *; exact hns.2)
          · exact h,
       fun h ↦ Or.inr h⟩
    have hM : γ 0 ∈ LRSMinus5 ∪ cycle5 ⁻¹' LRSMinus5 ∪ cycle5.symm ⁻¹' LRSMinus5 ↔
        cycle5.symm (γ 0) ∈ LRSMinus5 :=
      ⟨by rintro ((h | h) | h)
          · exact absurd (lrsMinus5_subset_bianchiVII0Slot1Five h)
              (by simpa [cycle5.apply_symm_apply] using hns.1)
          · exact absurd (lrsMinus5_subset_bianchiVII0Slot1Five h)
              (by rw [← cycle5_symm_symm_eq] at *; exact hns.2)
          · exact h,
       fun h ↦ Or.inr h⟩
    obtain ⟨hb, hf⟩ := bianchiVII0Slot1_critical_limitSets
      (isSolution5On_comp_cycle5_symm_iff.mpr hγ) h3
    refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · obtain ⟨htop, hα⟩ := hb.1 (hL.mp h)
      exact ⟨⟨2, Or.inl rfl, by simpa [cycle5_symm_apply] using htop⟩,
        alphaLimitSet_empty_of_comp_equiv cycle5.symm hα⟩
    · obtain ⟨p_α, hp_α, hlim, _⟩ := hb.2 (mt hL.mpr h)
      have hlim' := tendsto_equiv_symm cycle5.symm hlim
      exact ⟨cycle5 p_α, Or.inr (by simpa [mem_preimage, cycle5.symm_apply_apply] using hp_α),
        hlim', ODE.alphaLimitSet_eq_singleton_of_tendsto hlim'⟩
    · obtain ⟨hconst, _⟩ := hf.1 (hM.mp h)
      have hconst' : ∀ t : ℝ, γ t = γ 0 := fun t ↦ cycle5.symm.injective (hconst t)
      have hlim' : Tendsto γ atTop (𝓝 (γ 0)) := tendsto_const_nhds.congr fun t ↦ (hconst' t).symm
      exact ⟨hconst', ODE.omegaLimitSet_eq_singleton_of_tendsto hlim'⟩
    · obtain ⟨p_ω, hp_ω, hlim, _⟩ := hf.2 (mt hM.mpr h)
      have hlim' := tendsto_equiv_symm cycle5.symm hlim
      exact ⟨cycle5 p_ω, cycle5_mem_kasnerStable_union hp_ω, hlim',
        ODE.omegaLimitSet_eq_singleton_of_tendsto hlim'⟩

private theorem bianchiVII0Slot1_supercritical_limitSets {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (h0 : γ 0 ∈ BianchiVII0Slot1Five) :
    (Tendsto (fun t ↦ ‖γ t‖) atBot atTop ∧ ODE.alphaLimitSet γ = ∅) ∧
    ((γ 0 0 = -1 / (2 * v) → (ODE.omegaLimitSet γ).Nonempty ∧
        ODE.omegaLimitSet γ ⊆ period2CycleVII05 v ∪ negN5 '' period2CycleVII05 v) ∧
      (γ 0 0 ≠ -1 / (2 * v) → ∃ p_ω ∈ kasnerStableSetVIVII5 v,
        Tendsto γ atTop (𝓝 p_ω) ∧ ODE.omegaLimitSet γ = {p_ω})) := by
  have hv_pos : 0 < v := by linarith [hv.1]
  have hR_disc : 0 < 4 * v ^ 2 - 1 := by nlinarith [hv.1]
  let qPlus : EuclideanSpace ℝ (Fin 5) :=
    WithLp.toLp 2 ![-1 / (2 * v), Real.sqrt (4 * v ^ 2 - 1) / (2 * v), 0, 0, 0]
  have hqPlus_mem : qPlus ∈ period2CycleVII05 v := by
    refine mem_period2CycleVII05_iff.mpr ⟨?_, rfl, rfl, le_rfl, le_rfl, zero_mul 0⟩
    rw [constraint5_def, sigmaSq5_def, omegaK5_def]
    simp only [qPlus, Matrix.cons_val, div_pow, Real.sq_sqrt hR_disc.le]
    field_simp [hv_pos.ne']; ring
  rcases mem_bianchiVII0Slot1Five_iff_negN5.mp h0 with hpos | hneg
  · have hfwd := bianchiVII0Pos1_supercritical_forward hv hγ hpos
    have hbwd := bianchiVII0Pos1_supercritical_backward hv hγ hpos
    have hsum : Tendsto (fun t ↦ γ t 3 + γ t 4) atBot atTop := by
      by_cases hLRS : γ 0 ∈ LRSPlus5 ∪ LRSMinus5
      · obtain ⟨h34, h3, _⟩ := hbwd.1 hLRS
        exact (h3.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).congr
          fun t ↦ by rw [← h34 t]; ring
      · exact (hbwd.2 hLRS).2.1
    have hα : ODE.alphaLimitSet γ = ∅ := by
      by_cases hLRS : γ 0 ∈ LRSPlus5 ∪ LRSMinus5
      · exact (hbwd.1 hLRS).2.2
      · exact (hbwd.2 hLRS).2.2.1
    exact ⟨⟨norm_atBot_of_sum34_atTop hsum, hα⟩,
      ⟨fun hsl ↦ by rw [hfwd.2.2.2 hsl]; exact ⟨⟨qPlus, hqPlus_mem⟩, subset_union_left⟩,
        hfwd.2.2.1⟩⟩
  · have hγn := isSolution5On_comp_negN5_iff.mpr hγ
    have hfwd := bianchiVII0Pos1_supercritical_forward hv hγn hneg
    have hbwd := bianchiVII0Pos1_supercritical_backward hv hγn hneg
    have hsum : Tendsto (fun t ↦ (negN5 ∘ γ) t 3 + (negN5 ∘ γ) t 4) atBot atTop := by
      by_cases hLRS : (negN5 ∘ γ) 0 ∈ LRSPlus5 ∪ LRSMinus5
      · obtain ⟨h34, h3, _⟩ := hbwd.1 hLRS
        exact (h3.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).congr
          fun t ↦ by rw [← h34 t]; ring
      · exact (hbwd.2 hLRS).2.1
    have hα : ODE.alphaLimitSet (negN5 ∘ γ) = ∅ := by
      by_cases hLRS : (negN5 ∘ γ) 0 ∈ LRSPlus5 ∪ LRSMinus5
      · exact (hbwd.1 hLRS).2.2
      · exact (hbwd.2 hLRS).2.2.1
    refine ⟨⟨norm_atBot_of_comp_equiv negN5 (norm_atBot_of_sum34_atTop hsum),
        alphaLimitSet_empty_of_comp_equiv negN5 hα⟩, ⟨fun hsl ↦ ?_, fun hsl ↦ ?_⟩⟩
    · have hω := hfwd.2.2.2 (by simpa [negN5_apply] using hsl)
      have hω' : ODE.omegaLimitSet γ = negN5 '' period2CycleVII05 v := by
        rw [← hω, omegaLimitSet_comp_equiv, ← image_comp]
        ext x; simp [negN5_negN5]
      rw [hω']; exact ⟨⟨negN5 qPlus, qPlus, hqPlus_mem, rfl⟩, subset_union_right⟩
    · obtain ⟨p_ω, hp_ω, hlim, _⟩ := hfwd.2.2.1 (by simpa [negN5_apply] using hsl)
      have hlim' := tendsto_kasner_comp_negN5 hp_ω.1 hlim
      exact ⟨p_ω, hp_ω, hlim', ODE.omegaLimitSet_eq_singleton_of_tendsto hlim'⟩

/-- Full `ℤ₂ × D₃`-equivariant supercritical limit-set classification on `BianchiVII0Five`
(`v ∈ (1 / 2, 1)`). -/
theorem bianchiVII0_supercritical_limitSets {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (h0 : γ 0 ∈ BianchiVII0Five) :
    (Tendsto (fun t ↦ ‖γ t‖) atBot atTop ∧ ODE.alphaLimitSet γ = ∅) ∧
    ((((γ 0 ∈ BianchiVII0Slot1Five ∧ γ 0 0 = -1 / (2 * v)) ∨
        (cycle5 (γ 0) ∈ BianchiVII0Slot1Five ∧ (cycle5 (γ 0)) 0 = -1 / (2 * v)) ∨
        (cycle5.symm (γ 0) ∈ BianchiVII0Slot1Five ∧ (cycle5.symm (γ 0)) 0 = -1 / (2 * v))) →
        (ODE.omegaLimitSet γ).Nonempty ∧ ODE.omegaLimitSet γ ⊆ period2CycleVII0All5 v) ∧
      (¬((γ 0 ∈ BianchiVII0Slot1Five ∧ γ 0 0 = -1 / (2 * v)) ∨
          (cycle5 (γ 0) ∈ BianchiVII0Slot1Five ∧ (cycle5 (γ 0)) 0 = -1 / (2 * v)) ∨
          (cycle5.symm (γ 0) ∈ BianchiVII0Slot1Five ∧ (cycle5.symm (γ 0)) 0 = -1 / (2 * v))) →
        ∃ p_ω ∈ kasnerStableSetVIVII5 v ∪
              (kasnerCircle5 \ (kasnerArcInt3 v ∪ kasnerArcInt1 v)) ∪
              (kasnerCircle5 \ (kasnerArcInt1 v ∪ kasnerArcInt2 v)),
          Tendsto γ atTop (𝓝 p_ω) ∧ ODE.omegaLimitSet γ = {p_ω})) := by
  have hsub_all : ∀ {e : EuclideanSpace ℝ (Fin 5) ≃L[ℝ] EuclideanSpace ℝ (Fin 5)},
      (∀ z ∈ period2CycleVII05 v ∪ negN5 '' period2CycleVII05 v,
        e.symm z ∈ period2CycleVII0All5 v) →
      ∀ S : Set _, S.Nonempty → S ⊆ period2CycleVII05 v ∪ negN5 '' period2CycleVII05 v →
        (e.symm '' S).Nonempty ∧ e.symm '' S ⊆ period2CycleVII0All5 v :=
    fun hmap _ ⟨x, hx⟩ hS ↦ ⟨⟨_, x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmap y (hS hy)⟩
  rcases mem_bianchiVII0Five_iff_cycle5.mp h0 with h1 | h2 | h3
  · have hns := not_mem_slot1_cycle_of_slot1 h1
    have hSl : ((γ 0 ∈ BianchiVII0Slot1Five ∧ γ 0 0 = -1 / (2 * v)) ∨
        (cycle5 (γ 0) ∈ BianchiVII0Slot1Five ∧ (cycle5 (γ 0)) 0 = -1 / (2 * v)) ∨
        (cycle5.symm (γ 0) ∈ BianchiVII0Slot1Five ∧ (cycle5.symm (γ 0)) 0 = -1 / (2 * v))) ↔
        γ 0 0 = -1 / (2 * v) :=
      ⟨by rintro (⟨_, h⟩ | ⟨hs, _⟩ | ⟨hs, _⟩)
          · exact h
          · exact absurd hs hns.1
          · exact absurd hs hns.2,
       fun h ↦ Or.inl ⟨h1, h⟩⟩
    obtain ⟨hα, hω1, hω2⟩ := bianchiVII0Slot1_supercritical_limitSets hv hγ h1
    refine ⟨hα, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · obtain ⟨hne, hsub⟩ := hω1 (hSl.mp h)
      refine ⟨hne, hsub.trans ?_⟩
      rintro y (hy | ⟨z, hz, rfl⟩)
      · exact mem_period2CycleVII0All5_iff.mpr (Or.inl hy)
      · exact mem_period2CycleVII0All5_iff.mpr (Or.inr (Or.inl (by simpa [negN5_negN5] using hz)))
    · obtain ⟨p_ω, hp_ω, hlim, hset⟩ := hω2 (mt hSl.mpr h)
      exact ⟨p_ω, Or.inl (Or.inl hp_ω), hlim, hset⟩
  · have hns := not_mem_slot1_cycle_of_slot1 h2
    have hSl : ((γ 0 ∈ BianchiVII0Slot1Five ∧ γ 0 0 = -1 / (2 * v)) ∨
        (cycle5 (γ 0) ∈ BianchiVII0Slot1Five ∧ (cycle5 (γ 0)) 0 = -1 / (2 * v)) ∨
        (cycle5.symm (γ 0) ∈ BianchiVII0Slot1Five ∧ (cycle5.symm (γ 0)) 0 = -1 / (2 * v))) ↔
        (cycle5 ∘ γ) 0 0 = -1 / (2 * v) :=
      ⟨by rintro (⟨hs, _⟩ | ⟨_, h⟩ | ⟨hs, _⟩)
          · exact absurd hs (by simpa [cycle5.symm_apply_apply] using hns.2)
          · exact h
          · exact absurd hs (by rw [← cycle5_cycle5_eq_symm] at *; exact hns.1),
       fun h ↦ Or.inr (Or.inl ⟨h2, h⟩)⟩
    obtain ⟨⟨htop, hα⟩, hω1, hω2⟩ := bianchiVII0Slot1_supercritical_limitSets hv
      (isSolution5On_comp_cycle5_iff.mpr hγ) h2
    refine ⟨⟨norm_atBot_of_comp_equiv cycle5 htop, alphaLimitSet_empty_of_comp_equiv cycle5 hα⟩,
      ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · obtain ⟨hne, hsub⟩ := hω1 (hSl.mp h)
      have hω_img : ODE.omegaLimitSet γ = cycle5.symm '' ODE.omegaLimitSet (cycle5 ∘ γ) := by
        rw [omegaLimitSet_comp_equiv, ← image_comp]
        ext x; simp [cycle5.symm_apply_apply]
      rw [hω_img]
      refine hsub_all (e := cycle5) (fun z hz ↦ ?_) _ hne hsub
      rcases hz with hz | ⟨w, hw, rfl⟩
      · exact mem_period2CycleVII0All5_iff.mpr (Or.inr (Or.inr (Or.inl
          (by simpa [cycle5.apply_symm_apply] using hz))))
      · exact mem_period2CycleVII0All5_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl
          (by simpa [cycle5.apply_symm_apply, negN5_negN5] using hw)))))
    · obtain ⟨p_ω, hp_ω, hlim, _⟩ := hω2 (mt hSl.mpr h)
      have hlim' := tendsto_equiv_symm cycle5 hlim
      exact ⟨cycle5.symm p_ω, cycle5_symm_mem_kasnerStable_union hp_ω, hlim',
        ODE.omegaLimitSet_eq_singleton_of_tendsto hlim'⟩
  · have hns := not_mem_slot1_cycle_of_slot1 h3
    have hSl : ((γ 0 ∈ BianchiVII0Slot1Five ∧ γ 0 0 = -1 / (2 * v)) ∨
        (cycle5 (γ 0) ∈ BianchiVII0Slot1Five ∧ (cycle5 (γ 0)) 0 = -1 / (2 * v)) ∨
        (cycle5.symm (γ 0) ∈ BianchiVII0Slot1Five ∧ (cycle5.symm (γ 0)) 0 = -1 / (2 * v))) ↔
        (cycle5.symm ∘ γ) 0 0 = -1 / (2 * v) :=
      ⟨by rintro (⟨hs, _⟩ | ⟨hs, _⟩ | ⟨_, h⟩)
          · exact absurd hs (by simpa [cycle5.apply_symm_apply] using hns.1)
          · exact absurd hs (by rw [← cycle5_symm_symm_eq] at *; exact hns.2)
          · exact h,
       fun h ↦ Or.inr (Or.inr ⟨h3, h⟩)⟩
    obtain ⟨⟨htop, hα⟩, hω1, hω2⟩ := bianchiVII0Slot1_supercritical_limitSets hv
      (isSolution5On_comp_cycle5_symm_iff.mpr hγ) h3
    refine ⟨⟨norm_atBot_of_comp_equiv cycle5.symm htop,
        alphaLimitSet_empty_of_comp_equiv cycle5.symm hα⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · obtain ⟨hne, hsub⟩ := hω1 (hSl.mp h)
      have hω_img : ODE.omegaLimitSet γ = cycle5 '' ODE.omegaLimitSet (cycle5.symm ∘ γ) := by
        rw [omegaLimitSet_comp_equiv, ← image_comp]
        ext x; simp [cycle5.apply_symm_apply]
      rw [hω_img]
      refine hsub_all (e := cycle5.symm) (fun z hz ↦ ?_) _ hne hsub
      rcases hz with hz | ⟨w, hw, rfl⟩
      · exact mem_period2CycleVII0All5_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (by simpa [cycle5.symm_symm, cycle5.symm_apply_apply] using hz))))))
      · exact mem_period2CycleVII0All5_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (by simpa [cycle5.symm_symm, cycle5.symm_apply_apply, negN5_negN5] using hw))))))
    · obtain ⟨p_ω, hp_ω, hlim, _⟩ := hω2 (mt hSl.mpr h)
      have hlim' := tendsto_equiv_symm cycle5.symm hlim
      exact ⟨cycle5 p_ω, cycle5_mem_kasnerStable_union hp_ω, hlim',
        ODE.omegaLimitSet_eq_singleton_of_tendsto hlim'⟩

/-- Every supercritical orbit in `BianchiVII0Five` (`v ∈ (1 / 2, 1)`) has empty backward
`α`-limit set. -/
theorem alphaLimitSet_eq_empty_of_mem_bianchiVII0Five_supercritical {v : ℝ}
    (hv : v ∈ Ioo (1 / 2) 1) {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hγ : IsSolution5On v γ univ) (h0 : γ 0 ∈ BianchiVII0Five) :
    ODE.alphaLimitSet γ = ∅ :=
  (bianchiVII0_supercritical_limitSets hv hγ h0).1.2

/-- Every supercritical orbit in `BianchiVII0Five` (`v ∈ (1 / 2, 1)`) is backward unbounded. -/
theorem not_isBounded_atBot_of_mem_bianchiVII0Five_supercritical {v : ℝ}
    (hv : v ∈ Ioo (1 / 2) 1) {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hγ : IsSolution5On v γ univ) (h0 : γ 0 ∈ BianchiVII0Five) :
    ¬ Bornology.IsBounded (γ '' Iic 0) := fun hbdd ↦ by
  obtain ⟨x, hx⟩ := ODE.nonempty_alphaLimitSet_of_isBounded hbdd
  rw [alphaLimitSet_eq_empty_of_mem_bianchiVII0Five_supercritical hv hγ h0] at hx
  exact hx

/-- Every supercritical orbit in `BianchiVII0Five` (`v ∈ (1 / 2, 1)`) is forward bounded. -/
theorem isBounded_atTop_of_mem_bianchiVII0Five_supercritical {v : ℝ}
    (hv : v ∈ Ioo (1 / 2) 1) {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hγ : IsSolution5On v γ univ) (h0 : γ 0 ∈ BianchiVII0Five) :
    Bornology.IsBounded (γ '' Ici 0) := by
  have hv_pos : 0 < v := by linarith [hv.1]
  have hpos_bdd : ∀ {δ : ℝ → EuclideanSpace ℝ (Fin 5)},
      IsSolution5On v δ univ → δ 0 ∈ BianchiVII0Pos1Five → Bornology.IsBounded (δ '' Ici 0) := by
    intro δ hδ_sol hδ0
    have hmem := mem_bianchiVII0Pos1Five_of_isSolution5On convex_univ (mem_univ 0) hδ_sol hδ0
    by_cases hm : δ 0 ∈ LRSMinus5
    · obtain ⟨hlim, _⟩ := lrsMinus5_asymptotics_supercritical hv hδ_sol.isODE5On hm
      obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds taubPoint1
        zero_lt_one))
      have hc_δ : Continuous δ := continuousOn_univ.mp fun t ht ↦ (hδ_sol t ht).1.continuousWithinAt
      refine isBounded_Ici_of_tail hc_δ T (isBounded_iff_forall_norm_le.mpr ⟨‖taubPoint1‖ + 1, ?_⟩)
      rintro _ ⟨t, ht, rfl⟩
      have hdist : dist (δ t) taubPoint1 < 1 := hT t ht
      rw [dist_eq_norm] at hdist
      calc ‖δ t‖ ≤ ‖δ t - taubPoint1‖ + ‖taubPoint1‖ := norm_le_norm_sub_add _ _
        _ ≤ ‖taubPoint1‖ + 1 := by linarith
    · exact isBounded_forward_bianchiVII0Pos1_of_not_lrsMinus hv_pos hv.2 hδ_sol
        (fun t ↦ hmem t (mem_univ t)) hm
  have hslot_bdd : ∀ {δ : ℝ → EuclideanSpace ℝ (Fin 5)},
      IsSolution5On v δ univ → δ 0 ∈ BianchiVII0Slot1Five → Bornology.IsBounded (δ '' Ici 0) := by
    intro δ hδ_sol hδ0
    rcases mem_bianchiVII0Slot1Five_iff_negN5.mp hδ0 with hpos | hneg
    · exact hpos_bdd hδ_sol hpos
    · exact isBounded_of_comp_equiv negN5 (hpos_bdd (isSolution5On_comp_negN5_iff.mpr hδ_sol) hneg)
  rcases mem_bianchiVII0Five_iff_cycle5.mp h0 with h1 | h2 | h3
  · exact hslot_bdd hγ h1
  · exact isBounded_of_comp_equiv cycle5 (hslot_bdd (isSolution5On_comp_cycle5_iff.mpr hγ) h2)
  · exact isBounded_of_comp_equiv cycle5.symm
      (hslot_bdd (isSolution5On_comp_cycle5_symm_iff.mpr hγ) h3)

end FullClassification

end Papers.arxiv_2603_13104
