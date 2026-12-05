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

public import Papers.arxiv_2603_13104.GlobalBoundedness
public import Papers.arxiv_2603_13104.BianchiVII0Full
public import Papers.arxiv_2603_13104.LRSInvariant

import PaperLib.Analysis.ODE.TwoSidedLimit

/-!
# Supercritical Bianchi IX Attractor and Generic Exclusion

Exclusion of Bianchi type `VII₀` and the `LRS^±` boundary sets from supercritical (`v ∈ (1 / 2, 1)`)
`ω`-limit sets of Bianchi types `VIII` and `IX`, the main Bianchi type `IX` attractor theorem in
both 5D Misner and 6D variables, Taub-point convergence on the locally rotationally symmetric
(`LRS`) invariant strata, and a concrete joint non-vacuity witness under standard Lean axioms
(`main.tex`).

## Main declarations

* **Generic exclusion & localization**:
  `omegaLimitSet_disjoint_bianchiVII0Five`, `omegaLimitSet_disjoint_lrsPlus_lrsMinus5`,
  `lem_generic_5d`, `omegaLimitSet_disjoint_bianchiVII0Six`, `lem_generic_6d`,
  `omegaLimitSet_subset_bianchiI_union_bianchiII5`,
  `omegaLimitSet_subset_bianchiI_union_bianchiIIPos5`,
  `omegaLimitSet_subset_bianchiI_union_bianchiII6`,
  `omegaLimitSet_subset_bianchiI_union_bianchiIIPos6`.
* **Supercritical Bianchi IX attractor**:
  `bianchiIX5_attractor_supercritical`, `bianchiIXPos5_attractor_supercritical`,
  `bianchiIX6_attractor_supercritical`, `bianchiIXPos6_attractor_supercritical`,
  `mainthm_bianchiIX5`, `mainthm_bianchiIX6`,
  `lrs5_attractor_supercritical`, `lrs6_attractor_supercritical`.
* **Joint non-vacuity witness**: `bianchiIX_supercritical_nonvacuity_witness`.

## Source correspondence

* `main.tex`: `\label{lem:generic}` (lines 2071–2073),
  `\label{mainthm}` (lines 335–342).

## Formalization Notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2603_13104

/-! ### Private Helpers -/

section Helpers

private lemma mem_omegaLimitSet_comp_of_continuous {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [FirstCountableTopology X] [FirstCountableTopology Y] {f : X → Y}
    (hf : Continuous f) {γ : ℝ → X} {x : X} (hx : x ∈ ODE.omegaLimitSet γ) :
    f x ∈ ODE.omegaLimitSet (f ∘ γ) := by
  obtain ⟨t, ht, hlim⟩ := ODE.mem_omegaLimitSet_iff_exists_seq.mp hx
  exact ODE.mem_omegaLimitSet_iff_exists_seq.mpr
    ⟨t, ht, (hf.tendsto x |>.comp hlim).congr fun _ ↦ rfl⟩

private lemma lrsBoundary5_subset_bianchiVII0Five :
    LRSPlus5 ∪ LRSMinus5 ∪ cycle5 ⁻¹' LRSPlus5 ∪ cycle5 ⁻¹' LRSMinus5 ∪
      cycle5.symm ⁻¹' LRSPlus5 ∪ cycle5.symm ⁻¹' LRSMinus5 ⊆ BianchiVII0Five := by
  rintro y (((((h | h) | h) | h) | h) | h)
  · exact bianchiVII0Slot1Five_subset_bianchiVII0Five (lrsPlus5_subset_bianchiVII0Slot1Five h)
  · exact bianchiVII0Slot1Five_subset_bianchiVII0Five (lrsMinus5_subset_bianchiVII0Slot1Five h)
  · exact mem_bianchiVII0Five_cycle5_iff.mp
      (bianchiVII0Slot1Five_subset_bianchiVII0Five (lrsPlus5_subset_bianchiVII0Slot1Five h))
  · exact mem_bianchiVII0Five_cycle5_iff.mp
      (bianchiVII0Slot1Five_subset_bianchiVII0Five (lrsMinus5_subset_bianchiVII0Slot1Five h))
  · exact mem_bianchiVII0Five_cycle5_symm_iff.mp
      (bianchiVII0Slot1Five_subset_bianchiVII0Five (lrsPlus5_subset_bianchiVII0Slot1Five h))
  · exact mem_bianchiVII0Five_cycle5_symm_iff.mp
      (bianchiVII0Slot1Five_subset_bianchiVII0Five (lrsMinus5_subset_bianchiVII0Slot1Five h))

private lemma constraint5_eq_zero_of_mem_bianchiVIII_IX_limit
    {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ BianchiI5 ∪ BianchiII5 ∪ BianchiVI0Five ∪ BianchiVII0Five) :
    constraint5 y = 0 := by
  rcases hy with ((h | h) | h) | h <;> exact h.1

private lemma traceConstraint6_eq_zero_of_mem_omegaLimitSet {v : ℝ} {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 6)} (hγ : IsSolution6On v γ (Ici t₀))
    {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ ODE.omegaLimitSet γ) :
    traceConstraint6 x = 0 := by
  let c := PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ)
  have hcont : Continuous traceConstraint6 := ((c 0).add (c 1)).add (c 2)
  exact ODE.omegaLimitSet_subset_of_isClosed (isClosed_eq hcont continuous_const)
    (fun t ht ↦ (hγ t ht).2.2) hx

private lemma attractor_of_bounded_and_subset {X : Type*} [MetricSpace X] [ProperSpace X]
    {γ : ℝ → X} {t₀ : ℝ} {T : Set X} (hbdd : Bornology.IsBounded (γ '' Ici t₀))
    (hcont : ContinuousOn γ (Ici t₀)) (hsub : ODE.omegaLimitSet γ ⊆ T) :
    (ODE.omegaLimitSet γ).Nonempty ∧ IsCompact (ODE.omegaLimitSet γ) ∧
      IsConnected (ODE.omegaLimitSet γ) ∧ ODE.omegaLimitSet γ ⊆ T ∧
      Tendsto (fun t ↦ Metric.infDist (γ t) (ODE.omegaLimitSet γ)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (γ t) T) atTop (𝓝 0) := by
  have hne : (ODE.omegaLimitSet γ).Nonempty := ODE.nonempty_omegaLimitSet_of_isBounded hbdd
  have hdist_ω : Tendsto (fun t ↦ Metric.infDist (γ t) (ODE.omegaLimitSet γ)) atTop (𝓝 0) :=
    ODE.tendsto_infDist_omegaLimitSet_zero_of_isBounded hbdd
  have hdist_le : ∀ t : ℝ, Metric.infDist (γ t) T ≤ Metric.infDist (γ t) (ODE.omegaLimitSet γ) :=
    fun t ↦ Metric.le_infDist hne |>.mpr fun y hy ↦ Metric.infDist_le_dist_of_mem (hsub hy)
  exact ⟨hne, ODE.isCompact_omegaLimitSet_of_isBounded hbdd,
    ODE.isConnected_omegaLimitSet_of_isBounded hcont hbdd, hsub, hdist_ω,
    squeeze_zero (fun _ ↦ Metric.infDist_nonneg) hdist_le hdist_ω⟩

private lemma cycle5_taubPoint1 : cycle5 taubPoint1 = taubPoint3 := by
  refine euclidean_fin5_ext ?_ ?_ rfl rfl rfl
  · simp [cycle5_apply, taubPoint1_apply, taubPoint3_apply]
  · simp [cycle5_apply, taubPoint1_apply, taubPoint3_apply]

private lemma cycle5_symm_taubPoint1 : cycle5.symm taubPoint1 = taubPoint2 := by
  refine euclidean_fin5_ext ?_ ?_ rfl rfl rfl
  · simp [cycle5_symm_apply, taubPoint1_apply, taubPoint2_apply]
  · simp [cycle5_symm_apply, taubPoint1_apply, taubPoint2_apply]

private lemma taubPoints_subset_bianchiI5 :
    ({taubPoint1, taubPoint2, taubPoint3} : Set (EuclideanSpace ℝ (Fin 5))) ⊆ BianchiI5 := by
  rintro y (rfl | rfl | rfl)
  · exact kasnerCircle5_eq_bianchiI5 ▸ taubPoint1_mem_kasnerCircle5
  · exact kasnerCircle5_eq_bianchiI5 ▸ taubPoint2_mem_kasnerCircle5
  · exact kasnerCircle5_eq_bianchiI5 ▸ taubPoint3_mem_kasnerCircle5

end Helpers

/-! ### 1. Generic Exclusion of Bianchi `VII₀` and `LRS^±` -/

section GenericExclusion

/-- **Supercritical exclusion of `BianchiVII0Five` (`\label{lem:generic}`, 5D)**: for
`v ∈ (1 / 2, 1)`, the `ω`-limit set of any constrained Bianchi type `VIII` or `IX` solution is
disjoint from `BianchiVII0Five`. -/
theorem omegaLimitSet_disjoint_bianchiVII0Five {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ (Ici t₀))
    (hm : γ t₀ ∈ BianchiVIII5 ∪ BianchiIX5) :
    Disjoint (ODE.omegaLimitSet γ) BianchiVII0Five := by
  rw [Set.disjoint_left]
  intro y hyω hy7
  have hbdd : Bornology.IsBounded (γ '' Ici t₀) :=
    bddAbove_norm_of_isSolution5On_supercritical hv hγ
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 5))).mp hbdd
  let K : Set (EuclideanSpace ℝ (Fin 5)) := Metric.closedBall 0 R
  have hK : IsCompact K := isCompact_closedBall 0 R
  have hγ_K : ∀ t ≥ t₀, γ t ∈ K ∧ HasDerivWithinAt γ (bianchi5VF v (γ t)) (Ici t₀) t :=
    fun t ht ↦ ⟨hR ⟨t, ht, rfl⟩, (hγ t ht).1⟩
  obtain ⟨z, hz0, hz_sol⟩ := ODE.exists_completeSol_mem_omegaLimitSet_of_isCompact
    hK (contDiff_bianchi5VF v).continuous.continuousOn hγ_K hyω
  have hv01 : v ∈ Ioo 0 1 := ⟨by linarith [hv.1], hv.2⟩
  have hω_loc :
      ODE.omegaLimitSet γ ⊆ BianchiI5 ∪ BianchiII5 ∪ BianchiVI0Five ∪ BianchiVII0Five := by
    rcases hm with _ | h9
    · exact omegaLimitSet_subset_of_isSolution5On hv01 hγ
    · exact (omegaLimitSet_subset_of_mem_bianchiIX5 hv01 hγ h9).trans fun _ h ↦ by
        rcases h with (hI | hII) | h7
        · exact Or.inl (Or.inl (Or.inl hI))
        · exact Or.inl (Or.inl (Or.inr hII))
        · exact Or.inr h7
  have hz_sol5 : IsSolution5On v z univ := fun t _ ↦
    ⟨(hz_sol.hasDerivAt t).hasDerivWithinAt,
      constraint5_eq_zero_of_mem_bianchiVIII_IX_limit (hω_loc (hz_sol.mem t))⟩
  have hnot_bdd : ¬ Bornology.IsBounded (z '' Iic 0) :=
    not_isBounded_atBot_of_mem_bianchiVII0Five_supercritical hv hz_sol5 (hz0 ▸ hy7)
  have hω_sub : ODE.omegaLimitSet γ ⊆ K :=
    ODE.omegaLimitSet_subset_of_isCompact hK fun t ht ↦ hR ⟨t, ht, rfl⟩
  exact hnot_bdd (Metric.isBounded_closedBall.subset (by
    rintro _ ⟨t, _, rfl⟩; exact hω_sub (hz_sol.mem t)))

/-- **Supercritical exclusion of `LRS^±` boundary sets (`\label{lem:generic}`, 5D)**: for
`v ∈ (1 / 2, 1)`, the `ω`-limit set of any constrained Bianchi type `VIII` or `IX` solution is
disjoint from all six `LRS^±` boundary lines. -/
theorem omegaLimitSet_disjoint_lrsPlus_lrsMinus5 {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ (Ici t₀))
    (hm : γ t₀ ∈ BianchiVIII5 ∪ BianchiIX5) :
    Disjoint (ODE.omegaLimitSet γ)
      (LRSPlus5 ∪ LRSMinus5 ∪ cycle5 ⁻¹' LRSPlus5 ∪ cycle5 ⁻¹' LRSMinus5 ∪
        cycle5.symm ⁻¹' LRSPlus5 ∪ cycle5.symm ⁻¹' LRSMinus5) :=
  (omegaLimitSet_disjoint_bianchiVII0Five hv hγ hm).mono_right lrsBoundary5_subset_bianchiVII0Five

/-- **Lemma `\label{lem:generic}` (`main.tex:2071–2073`, 5D Misner variables)**: for
`v ∈ (1 / 2, 1)`, the `ω`-limit set of any constrained Bianchi type `VIII` or `IX` solution is
disjoint from `BianchiVII0Five` and from all six `LRS^±` boundary lines (generalizes the
paper statement by omitting the superfluous non-`LRS` hypothesis). -/
theorem lem_generic_5d {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ (Ici t₀))
    (hm : γ t₀ ∈ BianchiVIII5 ∪ BianchiIX5) :
    Disjoint (ODE.omegaLimitSet γ) BianchiVII0Five ∧
      Disjoint (ODE.omegaLimitSet γ)
        (LRSPlus5 ∪ LRSMinus5 ∪ cycle5 ⁻¹' LRSPlus5 ∪ cycle5 ⁻¹' LRSMinus5 ∪
          cycle5.symm ⁻¹' LRSPlus5 ∪ cycle5.symm ⁻¹' LRSMinus5) :=
  ⟨omegaLimitSet_disjoint_bianchiVII0Five hv hγ hm,
    omegaLimitSet_disjoint_lrsPlus_lrsMinus5 hv hγ hm⟩

/-- **Supercritical exclusion of `BianchiVII0Six` (`\label{lem:generic}`, 6D)**: for
`v ∈ (1 / 2, 1)`, the `ω`-limit set of any constrained 6D Bianchi type `VIII` or `IX` solution is
disjoint from `BianchiVII0Six` (including all 6D `LRS^±` boundary lines). -/
theorem omegaLimitSet_disjoint_bianchiVII0Six {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 6)} (hγ : IsSolution6On v γ (Ici t₀))
    (hm : γ t₀ ∈ BianchiVIII6 ∪ BianchiIX6) :
    Disjoint (ODE.omegaLimitSet γ) BianchiVII0Six := by
  rw [Set.disjoint_left]
  intro x hxω hx7
  have hxω5 : sixToMisner x ∈ ODE.omegaLimitSet (sixToMisner ∘ γ) :=
    mem_omegaLimitSet_comp_of_continuous sixToMisner.continuous hxω
  have hx75 : sixToMisner x ∈ BianchiVII0Five := by
    rw [← mem_bianchiVII0Six_misnerToSix_iff, misnerToSix_sixToMisner hx7.2.1]
    exact hx7
  have hm5 : (sixToMisner ∘ γ) t₀ ∈ BianchiVIII5 ∪ BianchiIX5 := by
    have htr0 : traceConstraint6 (γ t₀) = 0 := (hγ t₀ le_rfl).2.2
    rcases hm with h8 | h9
    · exact Or.inl (mem_bianchiVIII6_misnerToSix_iff.mp
        (by simpa [misnerToSix_sixToMisner htr0] using h8))
    · exact Or.inr (mem_bianchiIX6_misnerToSix_iff.mp
        (by simpa [misnerToSix_sixToMisner htr0] using h9))
  exact Set.disjoint_left.mp
    (omegaLimitSet_disjoint_bianchiVII0Five hv (isSolution5On_comp_sixToMisner_of_isSolution6On hγ)
      hm5) hxω5 hx75

/-- **Lemma `\label{lem:generic}` (`main.tex:2071–2073`, 6D variables)**: for `v ∈ (1 / 2, 1)`,
the `ω`-limit set of any constrained 6D Bianchi type `VIII` or `IX` solution is disjoint from
`BianchiVII0Six` (generalizes the paper statement by omitting the superfluous non-`LRS`
hypothesis). -/
theorem lem_generic_6d {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 6)} (hγ : IsSolution6On v γ (Ici t₀))
    (hm : γ t₀ ∈ BianchiVIII6 ∪ BianchiIX6) :
    Disjoint (ODE.omegaLimitSet γ) BianchiVII0Six :=
  omegaLimitSet_disjoint_bianchiVII0Six hv hγ hm

/-- Supercritical `ω`-limit localization for 5D Bianchi type `IX`:
`ω(γ) ⊆ BianchiI5 ∪ BianchiII5`. -/
theorem omegaLimitSet_subset_bianchiI_union_bianchiII5 {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ (Ici t₀))
    (hm : γ t₀ ∈ BianchiIX5) :
    ODE.omegaLimitSet γ ⊆ BianchiI5 ∪ BianchiII5 := by
  intro y hy
  have hloc := omegaLimitSet_subset_of_mem_bianchiIX5 ⟨by linarith [hv.1], hv.2⟩ hγ hm hy
  rcases hloc with (hI | hII) | h7
  · exact Or.inl hI
  · exact Or.inr hII
  · exact absurd h7 (Set.disjoint_left.mp
      (omegaLimitSet_disjoint_bianchiVII0Five hv hγ (Or.inr hm)) hy)

/-- Supercritical `ω`-limit localization for the positive 5D Bianchi type `IX` cone:
`ω(γ) ⊆ BianchiI5 ∪ BianchiIIPos5`. -/
theorem omegaLimitSet_subset_bianchiI_union_bianchiIIPos5 {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ (Ici t₀))
    (hm : γ t₀ ∈ BianchiIXPos5) :
    ODE.omegaLimitSet γ ⊆ BianchiI5 ∪ BianchiIIPos5 := by
  intro y hy
  rcases omegaLimitSet_subset_bianchiI_union_bianchiII5 hv hγ
      (bianchiIXPos5_subset_bianchiIX5 hm) hy with hI | hII
  · exact Or.inl hI
  · have hc := PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ)
    have hclosed : IsClosed {z : EuclideanSpace ℝ (Fin 5) | 0 ≤ z 2 ∧ 0 ≤ z 3 ∧ 0 ≤ z 4} :=
      (isClosed_le continuous_const (hc 2)).inter
        ((isClosed_le continuous_const (hc 3)).inter (isClosed_le continuous_const (hc 4)))
    have hnn : 0 ≤ y 2 ∧ 0 ≤ y 3 ∧ 0 ≤ y 4 :=
      ODE.omegaLimitSet_subset_of_isClosed hclosed (fun t ht ↦ by
        have hp := mem_bianchiIXPos5_of_isSolution5On (convex_Ici t₀)
          (le_rfl : t₀ ∈ Ici t₀) hγ hm t ht
        exact ⟨hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩) hy
    refine Or.inr ⟨hII.1, ?_⟩
    rcases hII.2 with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
    · exact Or.inl ⟨lt_of_le_of_ne hnn.1 h2.symm, h3, h4⟩
    · exact Or.inr (Or.inl ⟨h2, lt_of_le_of_ne hnn.2.1 h3.symm, h4⟩)
    · exact Or.inr (Or.inr ⟨h2, h3, lt_of_le_of_ne hnn.2.2 h4.symm⟩)

/-- Supercritical `ω`-limit localization for 6D Bianchi type `IX`:
`ω(γ) ⊆ BianchiI6 ∪ BianchiII6`. -/
theorem omegaLimitSet_subset_bianchiI_union_bianchiII6 {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 6)} (hγ : IsSolution6On v γ (Ici t₀))
    (hm : γ t₀ ∈ BianchiIX6) :
    ODE.omegaLimitSet γ ⊆ BianchiI6 ∪ BianchiII6 := by
  intro x hx
  have htr : traceConstraint6 x = 0 := traceConstraint6_eq_zero_of_mem_omegaLimitSet hγ hx
  have hm5 : (sixToMisner ∘ γ) t₀ ∈ BianchiIX5 := mem_bianchiIX6_misnerToSix_iff.mp
    (by simpa [misnerToSix_sixToMisner (hγ t₀ le_rfl).2.2] using hm)
  have h5 := omegaLimitSet_subset_bianchiI_union_bianchiII5 hv
    (isSolution5On_comp_sixToMisner_of_isSolution6On hγ) hm5
    (mem_omegaLimitSet_comp_of_continuous sixToMisner.continuous hx)
  rw [← misnerToSix_sixToMisner htr]
  exact h5.elim (fun h ↦ Or.inl (mem_bianchiI6_misnerToSix_iff.mpr h))
    (fun h ↦ Or.inr (mem_bianchiII6_misnerToSix_iff.mpr h))

/-- Supercritical `ω`-limit localization for the positive 6D Bianchi type `IX` cone:
`ω(γ) ⊆ BianchiI6 ∪ BianchiIIPos6`. -/
theorem omegaLimitSet_subset_bianchiI_union_bianchiIIPos6 {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 6)} (hγ : IsSolution6On v γ (Ici t₀))
    (hm : γ t₀ ∈ BianchiIXPos6) :
    ODE.omegaLimitSet γ ⊆ BianchiI6 ∪ BianchiIIPos6 := by
  intro x hx
  have htr : traceConstraint6 x = 0 := traceConstraint6_eq_zero_of_mem_omegaLimitSet hγ hx
  have hm5 : (sixToMisner ∘ γ) t₀ ∈ BianchiIXPos5 := mem_bianchiIXPos6_misnerToSix_iff.mp
    (by simpa [misnerToSix_sixToMisner (hγ t₀ le_rfl).2.2] using hm)
  have h5 := omegaLimitSet_subset_bianchiI_union_bianchiIIPos5 hv
    (isSolution5On_comp_sixToMisner_of_isSolution6On hγ) hm5
    (mem_omegaLimitSet_comp_of_continuous sixToMisner.continuous hx)
  rw [← misnerToSix_sixToMisner htr]
  exact h5.elim (fun h ↦ Or.inl (mem_bianchiI6_misnerToSix_iff.mpr h))
    (fun h ↦ Or.inr (mem_bianchiIIPos6_misnerToSix_iff.mpr h))

end GenericExclusion

/-! ### 2. Main Supercritical Bianchi IX Attractor Theorem -/

section MainTheorem

/-- **Main Supercritical Bianchi IX Attractor Theorem (`\label{mainthm}`, 5D Misner variables)**:
for `v ∈ (1 / 2, 1)`, every constrained Bianchi type `IX` solution `γ` on `[t₀, ∞)` has nonempty,
compact, connected `ω`-limit set `ω(γ) ⊆ BianchiI5 ∪ BianchiII5`, with both
`dist(γ t, ω(γ)) → 0` and `dist(γ t, BianchiI5 ∪ BianchiII5) → 0` as `t → ∞`. -/
theorem bianchiIX5_attractor_supercritical {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ (Ici t₀))
    (hm : γ t₀ ∈ BianchiIX5) :
    (ODE.omegaLimitSet γ).Nonempty ∧ IsCompact (ODE.omegaLimitSet γ) ∧
      IsConnected (ODE.omegaLimitSet γ) ∧ ODE.omegaLimitSet γ ⊆ BianchiI5 ∪ BianchiII5 ∧
      Tendsto (fun t ↦ Metric.infDist (γ t) (ODE.omegaLimitSet γ)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (γ t) (BianchiI5 ∪ BianchiII5)) atTop (𝓝 0) :=
  attractor_of_bounded_and_subset
    (bddAbove_norm_of_isSolution5On_supercritical hv hγ)
    (fun t ht ↦ (hγ t ht).1.continuousWithinAt)
    (omegaLimitSet_subset_bianchiI_union_bianchiII5 hv hγ hm)

/-- **Positive-cone 5D Supercritical Bianchi IX Attractor Theorem**: for `v ∈ (1 / 2, 1)` and
`γ t₀ ∈ BianchiIXPos5`, `γ` converges to `BianchiI5 ∪ BianchiIIPos5`. -/
theorem bianchiIXPos5_attractor_supercritical {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ (Ici t₀))
    (hm : γ t₀ ∈ BianchiIXPos5) :
    (ODE.omegaLimitSet γ).Nonempty ∧ IsCompact (ODE.omegaLimitSet γ) ∧
      IsConnected (ODE.omegaLimitSet γ) ∧ ODE.omegaLimitSet γ ⊆ BianchiI5 ∪ BianchiIIPos5 ∧
      Tendsto (fun t ↦ Metric.infDist (γ t) (ODE.omegaLimitSet γ)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (γ t) (BianchiI5 ∪ BianchiIIPos5)) atTop (𝓝 0) :=
  attractor_of_bounded_and_subset
    (bddAbove_norm_of_isSolution5On_supercritical hv hγ)
    (fun t ht ↦ (hγ t ht).1.continuousWithinAt)
    (omegaLimitSet_subset_bianchiI_union_bianchiIIPos5 hv hγ hm)

/-- **Main Supercritical Bianchi IX Attractor Theorem (`\label{mainthm}`, 6D variables)**: for
`v ∈ (1 / 2, 1)`, every constrained 6D Bianchi type `IX` solution `γ` on `[t₀, ∞)` has nonempty,
compact, connected `ω`-limit set `ω(γ) ⊆ BianchiI6 ∪ BianchiII6`, with both
`dist(γ t, ω(γ)) → 0` and `dist(γ t, BianchiI6 ∪ BianchiII6) → 0` as `t → ∞`. -/
theorem bianchiIX6_attractor_supercritical {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 6)} (hγ : IsSolution6On v γ (Ici t₀))
    (hm : γ t₀ ∈ BianchiIX6) :
    (ODE.omegaLimitSet γ).Nonempty ∧ IsCompact (ODE.omegaLimitSet γ) ∧
      IsConnected (ODE.omegaLimitSet γ) ∧ ODE.omegaLimitSet γ ⊆ BianchiI6 ∪ BianchiII6 ∧
      Tendsto (fun t ↦ Metric.infDist (γ t) (ODE.omegaLimitSet γ)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (γ t) (BianchiI6 ∪ BianchiII6)) atTop (𝓝 0) :=
  attractor_of_bounded_and_subset
    (bddAbove_norm_of_isSolution6On_supercritical hv hγ).1
    (fun t ht ↦ (hγ t ht).1.continuousWithinAt)
    (omegaLimitSet_subset_bianchiI_union_bianchiII6 hv hγ hm)

/-- **Positive-cone 6D Supercritical Bianchi IX Attractor Theorem**: for `v ∈ (1 / 2, 1)` and
`γ t₀ ∈ BianchiIXPos6`, `γ` converges to `BianchiI6 ∪ BianchiIIPos6`. -/
theorem bianchiIXPos6_attractor_supercritical {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 6)} (hγ : IsSolution6On v γ (Ici t₀))
    (hm : γ t₀ ∈ BianchiIXPos6) :
    (ODE.omegaLimitSet γ).Nonempty ∧ IsCompact (ODE.omegaLimitSet γ) ∧
      IsConnected (ODE.omegaLimitSet γ) ∧ ODE.omegaLimitSet γ ⊆ BianchiI6 ∪ BianchiIIPos6 ∧
      Tendsto (fun t ↦ Metric.infDist (γ t) (ODE.omegaLimitSet γ)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (γ t) (BianchiI6 ∪ BianchiIIPos6)) atTop (𝓝 0) :=
  attractor_of_bounded_and_subset
    (bddAbove_norm_of_isSolution6On_supercritical hv hγ).1
    (fun t ht ↦ (hγ t ht).1.continuousWithinAt)
    (omegaLimitSet_subset_bianchiI_union_bianchiIIPos6 hv hγ hm)

/-- **Initial-value Main Theorem (`\label{mainthm}`, 5D Misner variables)**: for `v ∈ (1 / 2, 1)`
and any `y₀ ∈ BianchiIX5`, there exists a unique global forward solution `γ` on `[t₀, ∞)` starting
at `y₀`, remaining in `BianchiIX5`, bounded forward, with `ω(γ)` nonempty, compact, connected,
contained in `BianchiI5 ∪ BianchiII5`, disjoint from `BianchiVII0Five`, and attracting `γ t` in
distance as `t → ∞`. -/
theorem mainthm_bianchiIX5 {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1) (t₀ : ℝ)
    {y₀ : EuclideanSpace ℝ (Fin 5)} (hy₀ : y₀ ∈ BianchiIX5) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 5),
      γ t₀ = y₀ ∧ IsSolution5On v γ (Ici t₀) ∧
      (∀ t ∈ Ici t₀, γ t ∈ BianchiIX5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t) ∧
      (∀ δ : ℝ → EuclideanSpace ℝ (Fin 5), δ t₀ = y₀ →
        IsODE5On v δ (Ici t₀) → EqOn δ γ (Ici t₀)) ∧
      Bornology.IsBounded (γ '' Ici t₀) ∧
      (ODE.omegaLimitSet γ).Nonempty ∧ IsCompact (ODE.omegaLimitSet γ) ∧
      IsConnected (ODE.omegaLimitSet γ) ∧ ODE.omegaLimitSet γ ⊆ BianchiI5 ∪ BianchiII5 ∧
      Disjoint (ODE.omegaLimitSet γ) BianchiVII0Five ∧
      Tendsto (fun t ↦ Metric.infDist (γ t) (ODE.omegaLimitSet γ)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (γ t) (BianchiI5 ∪ BianchiII5)) atTop (𝓝 0) := by
  have hv01 : v ∈ Ioo 0 1 := ⟨by linarith [hv.1], hv.2⟩
  obtain ⟨γ, hγ0, hγ_sol, hγ_props, huniq⟩ :=
    existsUnique_globalForward_bianchi5 hv01 t₀ (Or.inr hy₀)
  have hm0 : γ t₀ ∈ BianchiIX5 := hγ0.symm ▸ hy₀
  obtain ⟨hne, hcomp, hconn, hsub, hdist_ω, hdist_T⟩ :=
    bianchiIX5_attractor_supercritical hv hγ_sol hm0
  refine ⟨γ, hγ0, hγ_sol, fun t ht ↦
    ⟨mem_bianchiIX5_of_isSolution5On (convex_Ici t₀) (le_rfl : t₀ ∈ Ici t₀) hγ_sol hm0 t ht,
      (hγ_props t ht).2.1⟩, huniq, bddAbove_norm_of_isSolution5On_supercritical hv hγ_sol,
    hne, hcomp, hconn, hsub, omegaLimitSet_disjoint_bianchiVII0Five hv hγ_sol (Or.inr hm0),
    hdist_ω, hdist_T⟩

/-- **Initial-value Main Theorem (`\label{mainthm}`, 6D variables)**: for `v ∈ (1 / 2, 1)` and any
`x₀ ∈ BianchiIX6`, there exists a unique global forward solution `γ` on `[t₀, ∞)` starting at `x₀`,
remaining in `BianchiIX6`, bounded forward, with `ω(γ)` nonempty, compact, connected, contained in
`BianchiI6 ∪ BianchiII6`, disjoint from `BianchiVII0Six`, and attracting `γ t` in distance as
`t → ∞`. -/
theorem mainthm_bianchiIX6 {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1) (t₀ : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : x₀ ∈ BianchiIX6) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 6),
      γ t₀ = x₀ ∧ IsSolution6On v γ (Ici t₀) ∧
      (∀ t ∈ Ici t₀, γ t ∈ BianchiIX6 ∧ HasDerivAt γ (bianchi6VF v (γ t)) t) ∧
      (∀ δ : ℝ → EuclideanSpace ℝ (Fin 6), δ t₀ = x₀ →
        IsODE6On v δ (Ici t₀) → EqOn δ γ (Ici t₀)) ∧
      Bornology.IsBounded (γ '' Ici t₀) ∧
      (ODE.omegaLimitSet γ).Nonempty ∧ IsCompact (ODE.omegaLimitSet γ) ∧
      IsConnected (ODE.omegaLimitSet γ) ∧ ODE.omegaLimitSet γ ⊆ BianchiI6 ∪ BianchiII6 ∧
      Disjoint (ODE.omegaLimitSet γ) BianchiVII0Six ∧
      Tendsto (fun t ↦ Metric.infDist (γ t) (ODE.omegaLimitSet γ)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (γ t) (BianchiI6 ∪ BianchiII6)) atTop (𝓝 0) := by
  have hv01 : v ∈ Ioo 0 1 := ⟨by linarith [hv.1], hv.2⟩
  obtain ⟨γ, hγ0, hγ_sol, hγ_props, huniq⟩ :=
    existsUnique_globalForward_bianchi6 hv01 t₀ (Or.inr hx₀)
  have hm0 : γ t₀ ∈ BianchiIX6 := hγ0.symm ▸ hx₀
  obtain ⟨hne, hcomp, hconn, hsub, hdist_ω, hdist_T⟩ :=
    bianchiIX6_attractor_supercritical hv hγ_sol hm0
  refine ⟨γ, hγ0, hγ_sol, fun t ht ↦
    ⟨mem_bianchiIX6_of_isSolution6On (convex_Ici t₀) (le_rfl : t₀ ∈ Ici t₀) hγ_sol hm0 t ht,
      (hγ_props t ht).2.1⟩, huniq, (bddAbove_norm_of_isSolution6On_supercritical hv hγ_sol).1,
    hne, hcomp, hconn, hsub, omegaLimitSet_disjoint_bianchiVII0Six hv hγ_sol (Or.inr hm0),
    hdist_ω, hdist_T⟩

/-- **Supercritical `LRS` Taub-point convergence (5D)**: for `v ∈ (1 / 2, 1)`, any constrained 5D
solution starting on `IsLRS5` converges to one of the three Taub equilibria
`{taubPoint1, taubPoint2, taubPoint3} ⊆ BianchiI5`. -/
theorem lrs5_attractor_supercritical {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ (Ici t₀))
    (hm : IsLRS5 (γ t₀)) :
    ({taubPoint1, taubPoint2, taubPoint3} : Set (EuclideanSpace ℝ (Fin 5))) ⊆ BianchiI5 ∧
      ∃ p ∈ ({taubPoint1, taubPoint2, taubPoint3} : Set (EuclideanSpace ℝ (Fin 5))),
        Tendsto γ atTop (𝓝 p) ∧ ODE.omegaLimitSet γ = {p} := by
  refine ⟨taubPoints_subset_bianchiI5, ?_⟩
  rcases hm with h1 | h2 | h3
  · obtain ⟨hlim, hω⟩ := lrs1Set5_forward_supercritical hv hγ h1
    exact ⟨taubPoint1, Or.inl rfl, hlim, hω⟩
  · obtain ⟨hlim, _⟩ := lrs1Set5_forward_supercritical hv
      (isSolution5On_comp_cycle5_iff.mpr hγ) h2
    have hlim' : Tendsto γ atTop (𝓝 taubPoint2) := by
      have ht := cycle5.symm.continuous.tendsto taubPoint1 |>.comp hlim
      simpa [Function.comp_def, cycle5.symm_apply_apply, cycle5_symm_taubPoint1] using ht
    exact ⟨taubPoint2, Or.inr (Or.inl rfl), hlim', ODE.omegaLimitSet_eq_singleton_of_tendsto hlim'⟩
  · obtain ⟨hlim, _⟩ := lrs1Set5_forward_supercritical hv
      (isSolution5On_comp_cycle5_symm_iff.mpr hγ) h3
    have hlim' : Tendsto γ atTop (𝓝 taubPoint3) := by
      have ht := cycle5.continuous.tendsto taubPoint1 |>.comp hlim
      simpa [Function.comp_def, cycle5.apply_symm_apply, cycle5_taubPoint1] using ht
    exact ⟨taubPoint3, Or.inr (Or.inr rfl), hlim', ODE.omegaLimitSet_eq_singleton_of_tendsto hlim'⟩

/-- **Supercritical `LRS` Taub-point convergence (6D)**: for `v ∈ (1 / 2, 1)`, any constrained 6D
solution starting on `IsLRS6` converges to one of the three 6D Taub equilibria
`misnerToSix '' {taubPoint1, taubPoint2, taubPoint3} ⊆ BianchiI6`. -/
theorem lrs6_attractor_supercritical {v : ℝ} (hv : v ∈ Ioo (1 / 2) 1) {t₀ : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 6)} (hγ : IsSolution6On v γ (Ici t₀))
    (hm : IsLRS6 (γ t₀)) :
    misnerToSix '' {taubPoint1, taubPoint2, taubPoint3} ⊆ BianchiI6 ∧
      ∃ q ∈ misnerToSix '' {taubPoint1, taubPoint2, taubPoint3},
        Tendsto γ atTop (𝓝 q) ∧ ODE.omegaLimitSet γ = {q} := by
  have hsub6 : misnerToSix '' {taubPoint1, taubPoint2, taubPoint3} ⊆ BianchiI6 := by
    rintro _ ⟨p, hp, rfl⟩
    exact mem_bianchiI6_misnerToSix_iff.mpr (taubPoints_subset_bianchiI5 hp)
  have hm5 : IsLRS5 ((sixToMisner ∘ γ) t₀) :=
    isLRS6_misnerToSix_iff.mp (by simpa [misnerToSix_sixToMisner hm.2.1] using hm)
  obtain ⟨_, p, hp, hlim5, _⟩ := lrs5_attractor_supercritical hv
    (isSolution5On_comp_sixToMisner_of_isSolution6On hγ) hm5
  have hlim6 : Tendsto γ atTop (𝓝 (misnerToSix p)) :=
    (misnerToSix.continuous.tendsto p |>.comp hlim5).congr'
      (eventually_atTop.mpr ⟨t₀, fun t ht ↦ misnerToSix_sixToMisner (hγ t ht).2.2⟩)
  exact ⟨hsub6, misnerToSix p, ⟨p, hp, rfl⟩, hlim6, ODE.omegaLimitSet_eq_singleton_of_tendsto hlim6⟩

end MainTheorem

/-! ### 3. Concrete Joint Non-Vacuity Witness -/

section NonVacuityWitness

/-- **Concrete joint non-vacuity witness**: at `v = 3 / 4 ∈ (1 / 2, 1)`, the non-`LRS` positive
Bianchi type `IX` initial state `y₀ = (3 / 5, 4 / 5, 1, 4, 9)` (and `x₀ = misnerToSix y₀`) lies in
`BianchiIXPos5` (resp. `BianchiIXPos6`), is not `IsLRS5` (resp. `IsLRS6`), and spawns global
forward solutions `γ₅` and `γ₆` converging to `BianchiI5 ∪ BianchiIIPos5` and
`BianchiI6 ∪ BianchiIIPos6` with `ω`-limit sets disjoint from `BianchiVII0Five` and
`BianchiVII0Six`. -/
theorem bianchiIX_supercritical_nonvacuity_witness :
    let v : ℝ := 3 / 4
    let y₀ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![3 / 5, 4 / 5, 1, 4, 9]
    let x₀ : EuclideanSpace ℝ (Fin 6) := misnerToSix y₀
    v ∈ Ioo (1 / 2) 1 ∧ y₀ ∈ BianchiIXPos5 ∧ ¬ IsLRS5 y₀ ∧
      x₀ ∈ BianchiIXPos6 ∧ ¬ IsLRS6 x₀ ∧
      (∃ γ₅ : ℝ → EuclideanSpace ℝ (Fin 5),
        γ₅ 0 = y₀ ∧ IsSolution5On v γ₅ (Ici 0) ∧
        (ODE.omegaLimitSet γ₅).Nonempty ∧ IsCompact (ODE.omegaLimitSet γ₅) ∧
        IsConnected (ODE.omegaLimitSet γ₅) ∧
        ODE.omegaLimitSet γ₅ ⊆ BianchiI5 ∪ BianchiIIPos5 ∧
        Disjoint (ODE.omegaLimitSet γ₅) BianchiVII0Five ∧
        Tendsto (fun t ↦ Metric.infDist (γ₅ t) (ODE.omegaLimitSet γ₅)) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ Metric.infDist (γ₅ t) (BianchiI5 ∪ BianchiIIPos5)) atTop (𝓝 0)) ∧
      (∃ γ₆ : ℝ → EuclideanSpace ℝ (Fin 6),
        γ₆ 0 = x₀ ∧ IsSolution6On v γ₆ (Ici 0) ∧
        (ODE.omegaLimitSet γ₆).Nonempty ∧ IsCompact (ODE.omegaLimitSet γ₆) ∧
        IsConnected (ODE.omegaLimitSet γ₆) ∧
        ODE.omegaLimitSet γ₆ ⊆ BianchiI6 ∪ BianchiIIPos6 ∧
        Disjoint (ODE.omegaLimitSet γ₆) BianchiVII0Six ∧
        Tendsto (fun t ↦ Metric.infDist (γ₆ t) (ODE.omegaLimitSet γ₆)) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ Metric.infDist (γ₆ t) (BianchiI6 ∪ BianchiIIPos6)) atTop (𝓝 0)) := by
  intro v y₀ x₀
  have hv : v ∈ Ioo (1 / 2) 1 := ⟨by norm_num, by norm_num⟩
  have hv01 : v ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hy₀_IX : y₀ ∈ BianchiIXPos5 := by
    refine mem_bianchiIXPos5_iff.mpr ⟨?_, by simp [y₀], by simp [y₀], by simp [y₀]⟩
    simp [y₀, constraint5_def, sigmaSq5_def, omegaK5_def]; norm_num
  have hy₀_not_lrs : ¬ IsLRS5 y₀ := by
    rintro (h | h | h)
    · have : y₀ 3 = y₀ 4 := h.2.2.2.1
      simp [y₀] at this
    · have : (cycle5 y₀) 3 = (cycle5 y₀) 4 := h.2.2.2.1
      simp [y₀, cycle5_apply] at this
    · have : (cycle5.symm y₀) 3 = (cycle5.symm y₀) 4 := h.2.2.2.1
      simp [y₀, cycle5_symm_apply] at this
  have hx₀_IX : x₀ ∈ BianchiIXPos6 := mem_bianchiIXPos6_misnerToSix_iff.mpr hy₀_IX
  have hx₀_not_lrs : ¬ IsLRS6 x₀ := mt isLRS6_misnerToSix_iff.mp hy₀_not_lrs
  obtain ⟨γ₅, hγ₅0, hγ₅_sol, -, -⟩ := existsUnique_globalForward_bianchi5 hv01 0
    (Or.inr (bianchiIXPos5_subset_bianchiIX5 hy₀_IX))
  obtain ⟨hne₅, hcomp₅, hconn₅, hsub₅, hdist₅, hdistT₅⟩ :=
    bianchiIXPos5_attractor_supercritical hv hγ₅_sol (hγ₅0.symm ▸ hy₀_IX)
  have hdisj₅ : Disjoint (ODE.omegaLimitSet γ₅) BianchiVII0Five :=
    omegaLimitSet_disjoint_bianchiVII0Five hv hγ₅_sol
      (Or.inr (bianchiIXPos5_subset_bianchiIX5 (hγ₅0.symm ▸ hy₀_IX)))
  obtain ⟨γ₆, hγ₆0, hγ₆_sol, -, -⟩ := existsUnique_globalForward_bianchi6 hv01 0
    (Or.inr (bianchiIXPos6_subset_bianchiIX6 hx₀_IX))
  obtain ⟨hne₆, hcomp₆, hconn₆, hsub₆, hdist₆, hdistT₆⟩ :=
    bianchiIXPos6_attractor_supercritical hv hγ₆_sol (hγ₆0.symm ▸ hx₀_IX)
  have hdisj₆ : Disjoint (ODE.omegaLimitSet γ₆) BianchiVII0Six :=
    omegaLimitSet_disjoint_bianchiVII0Six hv hγ₆_sol
      (Or.inr (bianchiIXPos6_subset_bianchiIX6 (hγ₆0.symm ▸ hx₀_IX)))
  exact ⟨hv, hy₀_IX, hy₀_not_lrs, hx₀_IX, hx₀_not_lrs,
    ⟨γ₅, hγ₅0, hγ₅_sol, hne₅, hcomp₅, hconn₅, hsub₅, hdisj₅, hdist₅, hdistT₅⟩,
    ⟨γ₆, hγ₆0, hγ₆_sol, hne₆, hcomp₆, hconn₆, hsub₆, hdisj₆, hdist₆, hdistT₆⟩⟩

end NonVacuityWitness

end Papers.arxiv_2603_13104
