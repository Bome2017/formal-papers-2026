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

public import Papers.arxiv_2603_13104.LRSInvariant

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Maximal `LRS₁` Flow and Right-Cone Backward Blowup in Hořava Gravity

Maximal two-sided existence/uniqueness on `LRS1Set5`, backward-time coordinate equations and
barrier utilities, and sharp finite-time backward blowup in the right cone `Σ₊ ≥ max 1 (1 / (4 v))`
under standard Lean axioms (`main.tex`). Left-cone backward
dynamics, intermediate/separatrix backward classification, and errata disproofs reside in
`Papers.arxiv_2603_13104.LRSBackwardLeftCone`,
`Papers.arxiv_2603_13104.LRSBackwardClassification`, and `Papers.arxiv_2603_13104.Errata`.

## Main declarations

* **Maximal two-sided flow**: `existsUnique_maximal_lrs1Set5`.
* **Backward ODE & barrier utilities**: `rev_coords_hasDerivAt`,
  `barrier_le_of_hasDerivAt_neg_at_eq`, `barrier_ge_of_hasDerivAt_pos_at_eq`,
  `exp_le_of_hasDerivAt_le_mul_Ico`, `tendsto_atTop_nhdsLT_of_monotone_unbounded`,
  `tendsto_sub_nhdsGT_nhdsLT`, `false_of_bdd_coords_on_finite_backward`, `hasDerivAt_neg_inv`.
* **Right-cone finite-time backward blowup**: `lrs1Set5_backward_rightCone_blowup`.

## Source correspondence

* `main.tex`: `\label{LRS1IXdef}`,
  `\label{lem:LRS3d}` (backward right-cone regime).
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2603_13104

/-! ### 1. Maximal Two-Sided Existence, Uniqueness, and Compact Escape on `LRS1Set5` -/

section MaximalLRSFlow

private lemma existsUnique_Ico_eqOn_forward {v : ℝ} {γ δ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {t₀ T : ℝ} (hT : 0 < T)
    (hγ : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun τ ↦ γ (t₀ + τ))
      (bianchi5VF v (γ (t₀ + s))) (Ici 0) s)
    (hδ : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun τ ↦ δ (t₀ + τ))
      (bianchi5VF v (δ (t₀ + s))) (Ici 0) s)
    (h0 : δ t₀ = γ t₀) :
    EqOn (fun τ ↦ δ (t₀ + τ)) (fun τ ↦ γ (t₀ + τ)) (Ico 0 T) := by
  have hv_c1 : ContDiffOn ℝ 1 (bianchi5VF v) univ :=
    (contDiff_bianchi5VF v).contDiffOn.of_le le_top
  obtain ⟨_, _, -, -, -, -, -, -, huniq_Ico, -⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hv_c1 (mem_univ (γ t₀))
  have h1 := (huniq_Ico T (fun τ ↦ δ (t₀ + τ)) hT (by simpa using h0)
    fun s hs ↦ ⟨mem_univ _, hδ s hs⟩).2
  have h2 := (huniq_Ico T (fun τ ↦ γ (t₀ + τ)) hT (by simp)
    fun s hs ↦ ⟨mem_univ _, hγ s hs⟩).2
  exact h1.trans h2.symm

/-- **Maximal two-sided solution on `LRS1Set5`**: for `v ∈ (0, 1)`, `t₀ : ℝ`, and `y₀ ∈ LRS1Set5`,
there exist a unique maximal open interval `I ⊇ [t₀, ∞)` (`I = univ` or `I = Ioi T_min` with
`T_min < t₀`) and a constrained solution `γ` on `I` staying in `LRS1Set5`, escaping every compact
subset as `t → T_min⁺` when `I ≠ univ`, and extending every solution `δ` on any convex interval
`I' ∋ t₀`. -/
theorem existsUnique_maximal_lrs1Set5 {v : ℝ} (hv : v ∈ Ioo 0 1) (t₀ : ℝ)
    {y₀ : EuclideanSpace ℝ (Fin 5)} (hy₀ : y₀ ∈ LRS1Set5) :
    ∃ (I : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 5)),
      IsOpen I ∧ I.OrdConnected ∧ Ici t₀ ⊆ I ∧ γ t₀ = y₀ ∧
      IsSolution5On v γ I ∧
      (∀ t ∈ I, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t) ∧
      (I = univ ∨ ∃ T_min < t₀, I = Ioi T_min) ∧
      (I ≠ univ → ∀ T_min < t₀, I = Ioi T_min → ∀ K : Set (EuclideanSpace ℝ (Fin 5)),
        IsCompact K → ∀ᶠ t in 𝓝[>] T_min, γ t ∉ K) ∧
      (∀ (I' : Set ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 5)), Convex ℝ I' → t₀ ∈ I' →
        δ t₀ = y₀ → IsODE5On v δ I' → I' ⊆ I ∧ EqOn δ γ I') := by
  have hv_neg : ContDiffOn ℝ 1 (fun y ↦ -bianchi5VF v y) univ :=
    (contDiff_bianchi5VF v).neg.contDiffOn.of_le le_top
  obtain ⟨J, η, hJ_open, hJ_ord, h0J, hη0, hη_sol, -, hη_uniq_Ico, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hv_neg (mem_univ y₀)
  obtain ⟨γ_fwd, hγf0, hγf_sol, hγf_props, -⟩ := existsUnique_globalForward_lrs1Set5 hv t₀ hy₀
  classical
  let γ : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ if t₀ ≤ t then γ_fwd t else η (t₀ - t)
  have hγt₀ : γ t₀ = y₀ := by simp [γ, hγf0]
  have hJ_fwd_sub : ∀ s : ℝ, (BddAbove J → s < sSup J) → 0 ≤ s → s ∈ J := by
    intro s hs h0s
    by_cases hbdd : BddAbove J
    · have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
      obtain ⟨u, hu, hsu, -⟩ := hlub.exists_between (hs hbdd)
      exact hJ_ord.out h0J hu ⟨h0s, hsu.le⟩
    · obtain ⟨u, hu, hsu⟩ := not_bddAbove_iff.mp hbdd s
      exact hJ_ord.out h0J hu ⟨h0s, hsu.le⟩
  let I : Set ℝ := if BddAbove J then Ioi (t₀ - sSup J) else univ
  have hI_open : IsOpen I := by by_cases h : BddAbove J <;> simp [I, h, isOpen_Ioi]
  have hI_ord : I.OrdConnected := by
    by_cases h : BddAbove J <;> simp [I, h, ordConnected_Ioi, ordConnected_univ]
  have hI_form : I = univ ∨ ∃ T_min < t₀, I = Ioi T_min := by
    by_cases hbdd : BddAbove J
    · refine Or.inr ⟨t₀ - sSup J, ?_, by simp [I, hbdd]⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
      have hhalf : ε / 2 ∈ J := hball ⟨by linarith, by linarith⟩
      linarith [le_csSup hbdd hhalf]
    · exact Or.inl (by simp [I, hbdd])
  have hIci_sub : Ici t₀ ⊆ I := fun t ht ↦ by
    rcases hI_form with hU | ⟨T_min, hT, hI⟩
    · simp [hU]
    · rw [hI]; exact lt_of_lt_of_le hT ht
  have ht_mem_J : ∀ t ∈ I, t ≤ t₀ → t₀ - t ∈ J := fun t ht hle ↦ by
    refine hJ_fwd_sub (t₀ - t) (fun hbdd ↦ ?_) (sub_nonneg.mpr hle)
    simp only [I, hbdd, ite_true, mem_Ioi] at ht
    linarith
  let I_bwd : Set ℝ := I ∩ Iic t₀
  have hI_bwd_conv : Convex ℝ I_bwd := hI_ord.convex.inter (convex_Iic t₀)
  have ht₀_bwd : t₀ ∈ I_bwd := ⟨hIci_sub le_rfl, le_rfl⟩
  have hη_rev_ode : IsODE5On v (fun t ↦ η (t₀ - t)) I_bwd := fun t ht ↦ by
    have hsJ : t₀ - t ∈ J := ht_mem_J t ht.1 ht.2
    have hη_d := (hη_sol (t₀ - t) hsJ).2
    have hsub_d : HasDerivAt (fun r : ℝ ↦ t₀ - r) (-1) t :=
      ((hasDerivAt_id' t).const_sub t₀).congr_deriv (by simp)
    have hc := hη_d.scomp t hsub_d
    exact (hc.congr_deriv (by rw [neg_one_smul, neg_neg])).hasDerivWithinAt
  have hη_rev_sol : IsSolution5On v (fun t ↦ η (t₀ - t)) I_bwd :=
    isSolution5On_of_isODE5On hI_bwd_conv ht₀_bwd hη_rev_ode (by simpa [hη0] using hy₀.1)
  have hη_rev_lrs : ∀ t ∈ I_bwd, η (t₀ - t) ∈ LRS1Set5 :=
    mem_lrs1Set5_of_isSolution5On hI_bwd_conv ht₀_bwd hη_rev_sol (by simpa [hη0] using hy₀)
  have hγ_deriv : ∀ t ∈ I, HasDerivAt γ (bianchi5VF v (γ t)) t := fun t ht ↦ by
    rcases lt_trichotomy t t₀ with hlt | heq_t | hgt
    · have hnhds : I ∩ Iio t₀ ∈ 𝓝 t := (hI_open.inter isOpen_Iio).mem_nhds ⟨ht, hlt⟩
      have heq : γ =ᶠ[𝓝 t] fun r ↦ η (t₀ - r) :=
        mem_of_superset hnhds fun r hr ↦ by simp [γ, not_le.mpr hr.2]
      have hsJ : t₀ - t ∈ J := ht_mem_J t ht hlt.le
      have hsub_d : HasDerivAt (fun r : ℝ ↦ t₀ - r) (-1) t :=
        ((hasDerivAt_id' t).const_sub t₀).congr_deriv (by simp)
      have hc : HasDerivAt (fun r ↦ η (t₀ - r)) (bianchi5VF v (γ t)) t := by
        rw [show γ t = η (t₀ - t) by simp [γ, not_le.mpr hlt]]
        exact ((hη_sol (t₀ - t) hsJ).2.scomp t hsub_d).congr_deriv
          (by rw [neg_one_smul, neg_neg])
      exact hc.congr_of_eventuallyEq heq
    · rw [heq_t]
      have hleft : HasDerivWithinAt γ (bianchi5VF v y₀) (Iic t₀) t₀ := by
        have hnhds : I_bwd ∈ 𝓝[Iic t₀] t₀ := by
          simpa [I_bwd, inter_comm] using
            inter_mem_nhdsWithin (Iic t₀) (hI_open.mem_nhds (hIci_sub le_rfl))
        have heq : EqOn γ (fun r ↦ η (t₀ - r)) (Iic t₀) := fun r hr ↦ by
          rcases eq_or_lt_of_le hr with heq_r | hlt
          · simp [γ, heq_r, hγf0, hη0]
          · simp [γ, not_le.mpr hlt]
        have hd := (hη_rev_ode t₀ ht₀_bwd).mono_of_mem_nhdsWithin hnhds
        simpa [hη0] using hd.congr heq (by simp [hγt₀, hη0])
      have hright : HasDerivWithinAt γ (bianchi5VF v y₀) (Ici t₀) t₀ := by
        have hd := (hγf_props t₀ le_rfl).2.hasDerivWithinAt (s := Ici t₀)
        rw [← hγf0]
        exact hd.congr (fun r hr ↦ by simp [γ, mem_Ici.mp hr]) (by simp [γ])
      have hun := hleft.union hright
      rwa [Iic_union_Ici, hasDerivWithinAt_univ, ← hγt₀] at hun
    · have hnhds : Ioi t₀ ∈ 𝓝 t := isOpen_Ioi.mem_nhds hgt
      have heq : γ =ᶠ[𝓝 t] γ_fwd := mem_of_superset hnhds fun r hr ↦ by
        simp [γ, le_of_lt hr]
      simpa [γ, hgt.le] using (hγf_props t hgt.le).2.congr_of_eventuallyEq heq
  have hγ_lrs : ∀ t ∈ I, γ t ∈ LRS1Set5 := fun t ht ↦ by
    by_cases hle : t₀ ≤ t
    · simpa [γ, hle] using (hγf_props t hle).1
    · have hlt : t < t₀ := lt_of_not_ge hle
      simpa [γ, hle] using hη_rev_lrs t ⟨ht, hlt.le⟩
  have hγ_sol : IsSolution5On v γ I := fun t ht ↦
    ⟨(hγ_deriv t ht).hasDerivWithinAt, (hγ_lrs t ht).1⟩
  have hescape_out : I ≠ univ → ∀ T_min < t₀, I = Ioi T_min →
      ∀ K : Set (EuclideanSpace ℝ (Fin 5)), IsCompact K → ∀ᶠ t in 𝓝[>] T_min, γ t ∉ K := by
    intro hne T_min hT_lt hI_eq K hK
    have hbdd : BddAbove J := by
      by_contra hnot
      exact hne (by simp [I, hnot])
    have hT_eq : T_min = t₀ - sSup J := by
      have hI' : Ioi T_min = Ioi (t₀ - sSup J) := by
        rw [← hI_eq]; simp [I, hbdd]
      by_contra hne_T
      rcases lt_or_gt_of_ne hne_T with h1 | h2
      · have hmem : (T_min + min (t₀ - sSup J) (T_min + 1)) / 2 ∈ Ioi T_min := by
          dsimp [Ioi]; linarith [lt_min h1 (by linarith : T_min < T_min + 1)]
        have hnot : (T_min + min (t₀ - sSup J) (T_min + 1)) / 2 ∉ Ioi (t₀ - sSup J) := by
          simp only [mem_Ioi, not_lt]; linarith [min_le_left (t₀ - sSup J) (T_min + 1)]
        exact hnot (hI' ▸ hmem)
      · have hmem : (t₀ - sSup J + min T_min (t₀ - sSup J + 1)) / 2 ∈ Ioi (t₀ - sSup J) := by
          dsimp [Ioi]; linarith [lt_min h2 (by linarith : t₀ - sSup J < t₀ - sSup J + 1)]
        have hnot : (t₀ - sSup J + min T_min (t₀ - sSup J + 1)) / 2 ∉ Ioi T_min := by
          simp only [mem_Ioi, not_lt]; linarith [min_le_left T_min (t₀ - sSup J + 1)]
        exact hnot (hI'.symm ▸ hmem)
    have hmap : Tendsto (fun t : ℝ ↦ t₀ - t) (𝓝[>] T_min) (𝓝[<] (sSup J)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ ↦ t₀ - t) (𝓝[>] T_min) (𝓝 (t₀ - T_min)) :=
          (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
        rwa [show t₀ - T_min = sSup J by linarith [hT_eq]] at this
      · filter_upwards [self_mem_nhdsWithin] with t (ht : T_min < t)
        change t₀ - t < sSup J; linarith [hT_eq]
    have hnot_K := hmap.eventually (hescape hbdd K hK (subset_univ _))
    have hlt_ev : ∀ᶠ t in 𝓝[>] T_min, t < t₀ :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hT_lt)
    filter_upwards [hnot_K, hlt_ev] with t htK hlt0
    simpa [γ, not_le.mpr hlt0] using htK
  have huniq : ∀ (I' : Set ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin 5)), Convex ℝ I' → t₀ ∈ I' →
      δ t₀ = y₀ → IsODE5On v δ I' → I' ⊆ I ∧ EqOn δ γ I' := by
    intro I' δ hI'_conv ht₀I' hδ0 hδ
    have hfwd_eq : ∀ t ∈ I', t₀ ≤ t → t ∈ I ∧ δ t = γ t := by
      intro t ht hle
      refine ⟨hIci_sub hle, ?_⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hδ0.trans hγt₀.symm
      · let T : ℝ := t - t₀
        have hT : 0 < T := sub_pos.mpr hlt
        have hmaps : MapsTo (fun τ : ℝ ↦ t₀ + τ) (Ico 0 T) I' := fun τ hτ ↦
          hI'_conv.ordConnected.out ht₀I' ht
            ⟨by linarith [hτ.1], by dsimp [T] at hτ; linarith [hτ.2]⟩
        have hmapsγ : MapsTo (fun τ : ℝ ↦ t₀ + τ) (Ici 0) I := fun τ hτ ↦
          hIci_sub (le_add_of_nonneg_right hτ)
        have hd_δ : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun τ ↦ δ (t₀ + τ))
            (bianchi5VF v (δ (t₀ + s))) (Ici 0) s := fun s hs ↦ by
          have hnhds : Ico 0 T ∈ 𝓝[Ici 0] s := by
            by_cases hs0 : s = 0
            · subst hs0; exact Ico_mem_nhdsGE hT
            · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
              exact mem_nhdsWithin_of_mem_nhds (Ico_mem_nhds hs_pos hs.2)
          have hadd : HasDerivWithinAt (fun τ : ℝ ↦ t₀ + τ) 1 (Ico 0 T) s :=
            ((hasDerivAt_id' s).const_add t₀).congr_deriv (by ring) |>.hasDerivWithinAt
          have hd_s := ((hδ (t₀ + s) (hmaps hs)).scomp s hadd hmaps).congr_deriv (by rw [one_smul])
          exact hd_s.mono_of_mem_nhdsWithin hnhds
        have hd_γ : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun τ ↦ γ (t₀ + τ))
            (bianchi5VF v (γ (t₀ + s))) (Ici 0) s := fun s hs ↦ by
          have hadd : HasDerivAt (fun τ : ℝ ↦ t₀ + τ) 1 s :=
            ((hasDerivAt_id' s).const_add t₀).congr_deriv (by ring)
          exact ((hγ_deriv (t₀ + s) (hmapsγ hs.1)).scomp s hadd).congr_deriv
            (by rw [one_smul]) |>.hasDerivWithinAt
        have heq_Ico := existsUnique_Ico_eqOn_forward hT hd_γ hd_δ (hδ0.trans hγt₀.symm)
        have hc_δ : ContinuousOn (fun τ ↦ δ (t₀ + τ)) (Icc 0 T) := fun τ hτ ↦ by
          have hmaps_cc : MapsTo (fun r : ℝ ↦ t₀ + r) (Icc 0 T) I' := fun r hr ↦
            hI'_conv.ordConnected.out ht₀I' ht
              ⟨by linarith [hr.1], by dsimp [T] at hr; linarith [hr.2]⟩
          exact ((hδ (t₀ + τ) (hmaps_cc hτ)).continuousWithinAt).comp
            (continuousWithinAt_const.add continuousWithinAt_id) hmaps_cc
        have hc_γ : ContinuousOn (fun τ ↦ γ (t₀ + τ)) (Icc 0 T) := fun τ hτ ↦
          ((hγ_deriv (t₀ + τ) (hmapsγ hτ.1)).continuousAt.comp
            (continuousAt_const.add continuousAt_id)).continuousWithinAt
        have hlim_δ : Tendsto (fun τ ↦ δ (t₀ + τ)) (𝓝[<] T) (𝓝 (δ t)) := by
          have h := (hc_δ T ⟨hT.le, le_rfl⟩).mono_left (nhdsWithin_le_of_mem
            (mem_of_superset (Ioo_mem_nhdsLT hT) fun τ hτ ↦ ⟨hτ.1.le, hτ.2.le⟩))
          simpa [T] using h
        have hlim_γ : Tendsto (fun τ ↦ γ (t₀ + τ)) (𝓝[<] T) (𝓝 (γ t)) := by
          have h := (hc_γ T ⟨hT.le, le_rfl⟩).mono_left (nhdsWithin_le_of_mem
            (mem_of_superset (Ioo_mem_nhdsLT hT) fun τ hτ ↦ ⟨hτ.1.le, hτ.2.le⟩))
          simpa [T] using h
        have hev : (fun τ ↦ δ (t₀ + τ)) =ᶠ[𝓝[<] T] fun τ ↦ γ (t₀ + τ) :=
          mem_of_superset (Ioo_mem_nhdsLT hT) fun τ hτ ↦ heq_Ico ⟨hτ.1.le, hτ.2⟩
        exact tendsto_nhds_unique hlim_δ (hlim_γ.congr' hev.symm)
    have hbwd_eq : ∀ t ∈ I', t < t₀ → t ∈ I ∧ δ t = γ t := by
      intro t ht hlt
      let T : ℝ := t₀ - t
      have hT : 0 < T := sub_pos.mpr hlt
      have hmaps : MapsTo (fun τ : ℝ ↦ t₀ - τ) (Icc 0 T) I' := fun τ hτ ↦
        hI'_conv.ordConnected.out ht ht₀I' ⟨by dsimp [T] at hτ; linarith [hτ.2], by linarith [hτ.1]⟩
      have hd_rev : ∀ s ∈ Ico 0 T, (fun τ ↦ δ (t₀ - τ)) s ∈ (univ : Set _) ∧
          HasDerivWithinAt (fun τ ↦ δ (t₀ - τ)) (-bianchi5VF v (δ (t₀ - s))) (Ici 0) s := by
        intro s hs
        refine ⟨trivial, ?_⟩
        have hs_cc : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
        have hsub_d : HasDerivWithinAt (fun τ ↦ t₀ - τ) (-1) (Icc 0 T) s :=
          ((hasDerivAt_id' s).const_sub t₀).congr_deriv (by simp) |>.hasDerivWithinAt
        have hc := ((hδ (t₀ - s) (hmaps hs_cc)).scomp s hsub_d hmaps).congr_deriv
          (by rw [neg_one_smul])
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · exact hc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hT)
        · exact (hc.hasDerivAt (Icc_mem_nhds hs_pos hs.2)).hasDerivWithinAt
      obtain ⟨hIco_sub, heq_rev⟩ := hη_uniq_Ico T (fun τ ↦ δ (t₀ - τ)) hT (by simp [hδ0]) hd_rev
      have ht_mem : t ∈ I := by
        by_cases hbdd : BddAbove J
        · simp only [I, hbdd, ite_true, mem_Ioi]
          have hT_le : T ≤ sSup J := by
            by_contra hgt
            push Not at hgt
            have hs_gt : sSup J < (sSup J + T) / 2 ∧ (sSup J + T) / 2 ∈ Ico 0 T := by
              have h0s : 0 ≤ sSup J := le_csSup hbdd h0J
              exact ⟨by linarith, ⟨by linarith, by linarith⟩⟩
            have := le_csSup hbdd (hIco_sub hs_gt.2)
            linarith [hs_gt.1]
          rcases hT_le.lt_or_eq with hT_lt | hT_eq
          · dsimp [T] at hT_lt; linarith
          · exfalso
            have hc_rev : ContinuousOn (fun τ ↦ δ (t₀ - τ)) (Icc 0 T) := fun τ hτ ↦
              ((hδ (t₀ - τ) (hmaps hτ)).continuousWithinAt).comp
                (continuousWithinAt_const.sub continuousWithinAt_id) hmaps
            let K : Set (EuclideanSpace ℝ (Fin 5)) := (fun τ ↦ δ (t₀ - τ)) '' Icc 0 T
            have hK_comp : IsCompact K := isCompact_Icc.image_of_continuousOn hc_rev
            obtain ⟨s, hs_Ioo, hs_notK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT (hT_eq ▸ hT))
              (hescape hbdd K hK_comp (subset_univ _))).exists
            have hs_Ico : s ∈ Ico 0 T := ⟨hs_Ioo.1.le, hT_eq ▸ hs_Ioo.2⟩
            exact hs_notK ⟨s, Ico_subset_Icc_self hs_Ico, heq_rev hs_Ico⟩
        · simp [I, hbdd]
      have hTJ : T ∈ J := ht_mem_J t ht_mem hlt.le
      have hc_rev : ContinuousOn (fun τ ↦ δ (t₀ - τ)) (Icc 0 T) := fun τ hτ ↦
        ((hδ (t₀ - τ) (hmaps hτ)).continuousWithinAt).comp
          (continuousWithinAt_const.sub continuousWithinAt_id) hmaps
      have hlim_rev : Tendsto (fun τ ↦ δ (t₀ - τ)) (𝓝[<] T) (𝓝 (δ t)) := by
        have h := (hc_rev T ⟨hT.le, le_rfl⟩).mono_left (nhdsWithin_le_of_mem
          (mem_of_superset (Ioo_mem_nhdsLT hT) fun τ hτ ↦ ⟨hτ.1.le, hτ.2.le⟩))
        simpa [T] using h
      have hlim_η : Tendsto η (𝓝[<] T) (𝓝 (η T)) :=
        ((hη_sol T hTJ).2.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      have hev : (fun τ ↦ δ (t₀ - τ)) =ᶠ[𝓝[<] T] η :=
        mem_of_superset (Ioo_mem_nhdsLT hT) fun τ hτ ↦ heq_rev ⟨hτ.1.le, hτ.2⟩
      have hδt_eq : δ t = η T := tendsto_nhds_unique hlim_rev (hlim_η.congr' hev.symm)
      refine ⟨ht_mem, ?_⟩
      simpa [γ, not_le.mpr hlt, T] using hδt_eq
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rcases le_or_gt t₀ t with hle | hlt
      · exact (hfwd_eq t ht hle).1
      · exact (hbwd_eq t ht hlt).1
    · rcases le_or_gt t₀ t with hle | hlt
      · exact (hfwd_eq t ht hle).2
      · exact (hbwd_eq t ht hlt).2
  exact ⟨I, γ, hI_open, hI_ord, hIci_sub, hγt₀, hγ_sol, fun t ht ↦ ⟨hγ_lrs t ht, hγ_deriv t ht⟩,
    hI_form, hescape_out, huniq⟩

end MaximalLRSFlow

/-! ### 2. Backward Coordinate Equations and Barrier Helpers -/

section ReversedEquations

/-- Backward-time (`s ↦ γ (t₀ - s)`) coordinate and invariant derivatives on `LRS1Set5`. -/
theorem rev_coords_hasDerivAt {v : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    {t₀ s : ℝ} (hmem : γ (t₀ - s) ∈ LRS1Set5)
    (hd : HasDerivAt γ (bianchi5VF v (γ (t₀ - s))) (t₀ - s)) :
    let u := fun τ ↦ γ (t₀ - τ) 0
    let w := fun τ ↦ γ (t₀ - τ) 2
    let z := fun τ ↦ γ (t₀ - τ) 3
    let U := fun τ ↦ lrsInvariant (γ (t₀ - τ))
    HasDerivAt u ((u s ^ 2 - 1) * (4 * v * u s - 1) + 3 * w s ^ 2) s ∧
    HasDerivAt w (4 * (v * u s - 1) * u s * w s) s ∧
    HasDerivAt z (2 * (2 * v * u s + 1) * u s * z s) s ∧
    HasDerivAt U (2 * u s * (4 * v * u s - 1) * U s) s := by
  have hsub : HasDerivAt (fun τ : ℝ ↦ t₀ - τ) (-1) s :=
    ((hasDerivAt_id' s).const_sub t₀).congr_deriv (by simp)
  have hcomp : HasDerivAt (fun τ ↦ γ (t₀ - τ)) (-bianchi5VF v (γ (t₀ - s))) s :=
    (hd.scomp s hsub).congr_deriv (by rw [neg_one_smul])
  have hd0' : HasDerivAt (fun τ ↦ γ (t₀ - τ) 0)
      ((γ (t₀ - s) 0 ^ 2 - 1) * (4 * v * γ (t₀ - s) 0 - 1) + 3 * γ (t₀ - s) 2 ^ 2) s := by
    refine ((hasDerivAt_euclidean_iff.mp hcomp) 0).congr_deriv ?_
    rw [PiLp.neg_apply, bianchi5VF_zero_eq_of_mem_lrs1Set5 hmem]; ring
  have hd2' : HasDerivAt (fun τ ↦ γ (t₀ - τ) 2)
      (4 * (v * γ (t₀ - s) 0 - 1) * γ (t₀ - s) 0 * γ (t₀ - s) 2) s := by
    refine ((hasDerivAt_euclidean_iff.mp hcomp) 2).congr_deriv ?_
    rw [PiLp.neg_apply, bianchi5VF_apply_two_of_mem_lrs1Set5 hmem]; ring
  have hd3' : HasDerivAt (fun τ ↦ γ (t₀ - τ) 3)
      (2 * (2 * v * γ (t₀ - s) 0 + 1) * γ (t₀ - s) 0 * γ (t₀ - s) 3) s := by
    refine ((hasDerivAt_euclidean_iff.mp hcomp) 3).congr_deriv ?_
    rw [PiLp.neg_apply, bianchi5VF_apply_three_of_mem_lrs1Set5 hmem]; ring
  have hdU' : HasDerivAt (fun τ ↦ lrsInvariant (γ (t₀ - τ)))
      (2 * γ (t₀ - s) 0 * (4 * v * γ (t₀ - s) 0 - 1) * lrsInvariant (γ (t₀ - s))) s := by
    have hp := (((hd0'.pow 2).add (hd2'.pow 2)).sub_const 1)
    refine (hp.congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ lrsInvariant_apply (γ (t₀ - τ)))).congr_deriv ?_
    rw [lrsInvariant_apply]; ring
  exact ⟨hd0', hd2', hd3', hdU'⟩

/-- Forward upper barrier on an order-connected domain when `f' < 0` on the boundary `f = B`. -/
theorem barrier_le_of_hasDerivAt_neg_at_eq {f f' : ℝ → ℝ} {I : Set ℝ} {a B : ℝ}
    (ha : a ∈ I) (hI_ord : I.OrdConnected) (hd : ∀ s ∈ I, HasDerivAt f (f' s) s)
    (hfa : f a ≤ B) (hneg : ∀ s ∈ I, a ≤ s → f s = B → f' s < 0) :
    ∀ s ∈ I, a ≤ s → f s ≤ B := by
  intro t ht hat
  by_contra hgt
  push Not at hgt
  have hsub : Icc a t ⊆ I := hI_ord.out ha ht
  have hf_cont : ContinuousOn f (Icc a t) := fun s hs ↦
    (hd s (hsub hs)).continuousAt.continuousWithinAt
  let S : Set ℝ := {s ∈ Icc a t | f s ≤ B}
  have hS_closed : IsClosed S := hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_bdd : BddAbove S := ⟨t, fun _ h ↦ h.1.2⟩
  let sstar : ℝ := sSup S
  have hs_mem : sstar ∈ S := hS_closed.csSup_mem ⟨a, ⟨le_rfl, hat⟩, hfa⟩ hS_bdd
  have hs_lt : sstar < t :=
    lt_of_le_of_ne hs_mem.1.2 fun h ↦ by linarith [h ▸ hs_mem.2]
  have hf_eq : f sstar = B := by
    refine le_antisymm hs_mem.2 (not_lt.mp fun hlt ↦ ?_)
    have hcont : Tendsto f (𝓝[>] sstar) (𝓝 (f sstar)) :=
      (hd sstar (hsub hs_mem.1)).continuousAt.continuousWithinAt
    obtain ⟨s, hs_ltB, hs_Ioo⟩ :=
      ((hcont.eventually (Iio_mem_nhds hlt)).and (Ioo_mem_nhdsGT hs_lt)).exists
    have hle := le_csSup hS_bdd ⟨⟨hs_mem.1.1.trans hs_Ioo.1.le, hs_Ioo.2.le⟩, hs_ltB.le⟩
    linarith [hs_Ioo.1]
  have hderiv := hd sstar (hsub hs_mem.1)
  have hdn : f' sstar < 0 := hneg sstar (hsub hs_mem.1) hs_mem.1.1 hf_eq
  have hslope : Tendsto (slope f sstar) (𝓝[>] sstar) (𝓝 (f' sstar)) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono sstar fun _ (hr : sstar < _) ↦ ne_of_gt hr)
  obtain ⟨s, hs_neg, hs_Ioo⟩ :=
    ((hslope.eventually (Iio_mem_nhds hdn)).and (Ioo_mem_nhdsGT hs_lt)).exists
  have hfs_lt : f s < B := by
    rw [slope_def_field] at hs_neg
    have := mul_neg_of_neg_of_pos hs_neg (sub_pos.mpr hs_Ioo.1)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hs_Ioo.1))] at this
    linarith
  have hle := le_csSup hS_bdd ⟨⟨hs_mem.1.1.trans hs_Ioo.1.le, hs_Ioo.2.le⟩, hfs_lt.le⟩
  linarith [hs_Ioo.1]

/-- Forward lower barrier on an order-connected domain when `0 < f'` on the boundary `f = B`. -/
theorem barrier_ge_of_hasDerivAt_pos_at_eq {f f' : ℝ → ℝ} {I : Set ℝ} {a B : ℝ}
    (ha : a ∈ I) (hI_ord : I.OrdConnected) (hd : ∀ s ∈ I, HasDerivAt f (f' s) s)
    (hfa : B ≤ f a) (hpos : ∀ s ∈ I, a ≤ s → f s = B → 0 < f' s) :
    ∀ s ∈ I, a ≤ s → B ≤ f s := by
  have h := barrier_le_of_hasDerivAt_neg_at_eq (f := fun s ↦ -f s) (f' := fun s ↦ -f' s)
    ha hI_ord (fun s hs ↦ (hd s hs).neg) (neg_le_neg hfa)
    fun s hs has hfeq ↦ neg_lt_zero.mpr (hpos s hs has (by linarith))
  exact fun s hs has ↦ neg_le_neg_iff.mp (h s hs has)

/-- Grönwall exponential upper bound from `u' ≤ c * u` on an order-connected interval. -/
theorem exp_le_of_hasDerivAt_le_mul_Ico {u u' : ℝ → ℝ} {I : Set ℝ} {a c : ℝ}
    (ha : a ∈ I) (hI_ord : I.OrdConnected) (hd : ∀ s ∈ I, HasDerivAt u (u' s) s)
    (hle : ∀ s ∈ I, a ≤ s → u' s ≤ c * u s) :
    ∀ s ∈ I, a ≤ s → u s ≤ u a * Real.exp (c * (s - a)) := by
  intro t ht hat
  have hsub : Icc a t ⊆ I := hI_ord.out ha ht
  let g : ℝ → ℝ := fun s ↦ u s * Real.exp (-c * (s - a))
  have hg_anti : AntitoneOn g (Icc a t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a t)
      (fun s hs ↦ ((hd s (hsub hs)).continuousAt.mul (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)))).continuousWithinAt)
      (f' := fun s ↦ (u' s - c * u s) * Real.exp (-c * (s - a)))
      (fun s hs ↦ ?_) fun s hs ↦ ?_
    · have hs' : s ∈ I := hsub (interior_subset hs)
      have he : HasDerivAt (fun r ↦ Real.exp (-c * (r - a)))
          (Real.exp (-c * (s - a)) * (-c)) s :=
        (((hasDerivAt_id' s).sub_const a).const_mul (-c)).exp.congr_deriv (by ring)
      exact ((hd s hs').mul he).hasDerivWithinAt.congr_deriv
        (show u' s * Real.exp (-c * (s - a)) + u s * (Real.exp (-c * (s - a)) * (-c)) =
          (u' s - c * u s) * Real.exp (-c * (s - a)) by ring)
    · have hs_cc := interior_subset hs
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle s (hsub hs_cc) hs_cc.1))
        (Real.exp_pos _).le
  have hga := hg_anti ⟨le_rfl, hat⟩ ⟨hat, le_rfl⟩ hat
  dsimp [g] at hga
  rw [sub_self, mul_zero, Real.exp_zero, mul_one] at hga
  have hexp : Real.exp (-c * (t - a)) * Real.exp (c * (t - a)) = 1 := by
    rw [← Real.exp_add]; simp
  calc u t = u t * (Real.exp (-c * (t - a)) * Real.exp (c * (t - a))) := by rw [hexp, mul_one]
    _ = g t * Real.exp (c * (t - a)) := by dsimp [g]; ring
    _ ≤ u a * Real.exp (c * (t - a)) := mul_le_mul_of_nonneg_right hga (Real.exp_pos _).le

/-- Monotone unbounded function on `Ico a S` diverges to `+∞` along `𝓝[<] S`. -/
theorem tendsto_atTop_nhdsLT_of_monotone_unbounded {f : ℝ → ℝ} {a S : ℝ}
    (hmono : MonotoneOn f (Ico a S)) (hunb : ∀ M : ℝ, ∃ s ∈ Ico a S, M < f s) :
    Tendsto f (𝓝[<] S) atTop := by
  rw [tendsto_atTop]
  intro M
  obtain ⟨s, hs, hMs⟩ := hunb M
  filter_upwards [Ioo_mem_nhdsLT hs.2] with τ hτ
  have hτ_mem : τ ∈ Ico a S := ⟨hs.1.trans hτ.1.le, hτ.2⟩
  exact hMs.le.trans (hmono hs hτ_mem hτ.1.le)

/-- Time-reversal `t ↦ t₀ - t` maps `𝓝[>] T_min` to `𝓝[<] (t₀ - T_min)`. -/
theorem tendsto_sub_nhdsGT_nhdsLT (t₀ T_min : ℝ) :
    Tendsto (fun t : ℝ ↦ t₀ - t) (𝓝[>] T_min) (𝓝[<] (t₀ - T_min)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t (ht : T_min < t)
    change t₀ - t < t₀ - T_min; linarith

/-- Bounded `(Σ₊, N₁, N₂)` coordinates near a finite backward blowup time `T_min` contradict
compact escape on `LRS1Set5`. -/
theorem false_of_bdd_coords_on_finite_backward
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {t₀ T_min s₁ M₀ M₂ M₃ : ℝ}
    (hs₁ : s₁ ∈ Ico 0 (t₀ - T_min))
    (hescape : ∀ K : Set (EuclideanSpace ℝ (Fin 5)),
      IsCompact K → ∀ᶠ t in 𝓝[>] T_min, γ t ∉ K)
    (hlrs : ∀ s ∈ Ico s₁ (t₀ - T_min), γ (t₀ - s) ∈ LRS1Set5)
    (hbdd : ∀ s ∈ Ico s₁ (t₀ - T_min),
      |γ (t₀ - s) 0| ≤ M₀ ∧ |γ (t₀ - s) 2| ≤ M₂ ∧ |γ (t₀ - s) 3| ≤ M₃) :
    False := by
  let M : ℝ := max 0 (max M₀ (max M₂ M₃))
  have hM : 0 ≤ M := le_max_left _ _
  let K : Set (EuclideanSpace ℝ (Fin 5)) := Metric.closedBall 0 (3 * M)
  have ht₁_gt : T_min < t₀ - s₁ := by linarith [hs₁.2]
  obtain ⟨t, ht_Ioo, ht_notK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT ht₁_gt)
    (hescape K (isCompact_closedBall 0 (3 * M)))).exists
  let s : ℝ := t₀ - t
  have hs_mem : s ∈ Ico s₁ (t₀ - T_min) := by
    dsimp [s]; constructor <;> linarith [ht_Ioo.1, ht_Ioo.2]
  have hmem := hlrs s hs_mem
  have hbd := hbdd s hs_mem
  have hcoord : ∀ i : Fin 5, |γ t i| ≤ M := fun i ↦ by
    have hts : t = t₀ - s := by dsimp [s]; ring
    rw [hts]
    match i with
    | 0 => exact hbd.1.trans ((le_max_left _ _).trans (le_max_right _ _))
    | 1 => rw [hmem.2.1, abs_zero]; exact hM
    | 2 => exact hbd.2.1.trans ((le_max_left _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _)))
    | 3 => exact hbd.2.2.trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _)))
    | 4 => rw [← hmem.2.2.2.1]; exact hbd.2.2.trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
  apply ht_notK
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_euclidean_fin5_le_three_mul hM hcoord

/-- Derivative of `-u⁻¹` at a nonvanishing point. -/
theorem hasDerivAt_neg_inv {u u' : ℝ → ℝ} {s : ℝ}
    (hu : HasDerivAt u (u' s) s) (hu0 : u s ≠ 0) :
    HasDerivAt (fun τ ↦ -(u τ)⁻¹) (u' s / u s ^ 2) s :=
  show HasDerivAt (fun τ ↦ -(u τ)⁻¹) (u' s / u s ^ 2) s from
    (hu.inv hu0).neg.congr_deriv (by rw [div_eq_mul_inv]; ring)

end ReversedEquations

/-! ### 3. Branch 1: Right-Cone Finite-Time Backward Blowup (`Σ₊ ≥ max 1 (1 / (4v))`) -/

section RightConeBlowup

private lemma poly_neg_right_cone {v u w : ℝ} (hv : v < 1) (hu : 1 ≤ u) :
    -3 * u ^ 2 + 4 * v * u - 1 - 3 * w ^ 2 < 0 := by
  have h1 : 0 ≤ (3 * u - 1) * (u - 1) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 < 4 * (1 - v) * u := mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hid : -3 * u ^ 2 + 4 * v * u - 1 = -((3 * u - 1) * (u - 1) + 4 * (1 - v) * u) := by ring
  nlinarith [sq_nonneg w]

private lemma right_cone_lower_bound {v u w : ℝ} (hv : 0 < v)
    (hu2 : 2 ≤ u) (hu4v : 1 / (2 * v) ≤ u) :
    3 / 2 * v * u ^ 3 ≤ (u ^ 2 - 1) * (4 * v * u - 1) + 3 * w ^ 2 := by
  have h1 : 3 / 4 * u ^ 2 ≤ u ^ 2 - 1 := by nlinarith
  have h2 : 1 ≤ 2 * v * u := by
    have := mul_le_mul_of_nonneg_left hu4v (by linarith : 0 ≤ 2 * v)
    rwa [mul_one_div_cancel (by linarith : 2 * v ≠ 0)] at this
  have h3 : 2 * v * u ≤ 4 * v * u - 1 := by linarith
  have hmul : (3 / 4 * u ^ 2) * (2 * v * u) ≤ (u ^ 2 - 1) * (4 * v * u - 1) :=
    mul_le_mul h1 h3 (by nlinarith) (by nlinarith)
  nlinarith [sq_nonneg w]

/-- **Branch 1 (Right-cone finite-time backward blowup)**: if `v ∈ (0, 1)` and a maximal
`LRS1Set5` solution `γ` on `I` satisfies `max 1 (1 / (4 * v)) ≤ γ t₁ 0` at some `t₁ ∈ I` with
`t₁ ≤ t₀`, then `I = Ioi T_min` with `T_min < t₁` (`T_min < t₀`), `γ t 0 ≥ max 1 (1 / (4 * v))`
for all `t ∈ Ioc T_min t₁`, and `(Σ₊, N₁, N₂, N₃) → (+∞, +∞, +∞, +∞)` as `t → T_min⁺`. -/
theorem lrs1Set5_backward_rightCone_blowup {v : ℝ} (hv : v ∈ Ioo 0 1) {t₀ t₁ : ℝ}
    {I : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hI_ord : I.OrdConnected) (ht₁_le : t₁ ≤ t₀) (ht₁I : t₁ ∈ I)
    (hI_form : I = univ ∨ ∃ T_min < t₀, I = Ioi T_min)
    (hγ_prop : ∀ t ∈ I, γ t ∈ LRS1Set5 ∧ HasDerivAt γ (bianchi5VF v (γ t)) t)
    (hescape : I ≠ univ → ∀ T_min < t₀, I = Ioi T_min →
      ∀ K : Set (EuclideanSpace ℝ (Fin 5)), IsCompact K → ∀ᶠ t in 𝓝[>] T_min, γ t ∉ K)
    (hx₁ : max 1 (1 / (4 * v)) ≤ γ t₁ 0) :
    ∃ T_min < t₀, I = Ioi T_min ∧ T_min < t₁ ∧
      (∀ t ∈ Ioc T_min t₁, max 1 (1 / (4 * v)) ≤ γ t 0) ∧
      Tendsto (fun t ↦ γ t 0) (𝓝[>] T_min) atTop ∧
      Tendsto (fun t ↦ γ t 2) (𝓝[>] T_min) atTop ∧
      Tendsto (fun t ↦ γ t 3) (𝓝[>] T_min) atTop ∧
      Tendsto (fun t ↦ γ t 4) (𝓝[>] T_min) atTop := by
  have hv_pos : 0 < v := hv.1
  let c₁ : ℝ := max 1 (1 / (4 * v))
  have hc₁_ge1 : 1 ≤ c₁ := le_max_left _ _
  have hc₁_ge4v : 1 / (4 * v) ≤ c₁ := le_max_right _ _
  let I_s : Set ℝ := {s : ℝ | 0 ≤ s ∧ t₀ - s ∈ I}
  have hI_s_ord : I_s.OrdConnected := ⟨fun a ha b hb _ hc ↦
    ⟨ha.1.trans hc.1, hI_ord.out hb.2 ha.2 ⟨by linarith [hc.2], by linarith [hc.1]⟩⟩⟩
  have hI_s_conv : Convex ℝ I_s := hI_s_ord.convex
  let s₁ : ℝ := t₀ - t₁
  have hs₁_mem : s₁ ∈ I_s := ⟨sub_nonneg.mpr ht₁_le, by simpa [s₁] using ht₁I⟩
  let u : ℝ → ℝ := fun s ↦ γ (t₀ - s) 0
  let w : ℝ → ℝ := fun s ↦ γ (t₀ - s) 2
  let z : ℝ → ℝ := fun s ↦ γ (t₀ - s) 3
  let u' : ℝ → ℝ := fun s ↦ (u s ^ 2 - 1) * (4 * v * u s - 1) + 3 * w s ^ 2
  let w' : ℝ → ℝ := fun s ↦ 4 * (v * u s - 1) * u s * w s
  let z' : ℝ → ℝ := fun s ↦ 2 * (2 * v * u s + 1) * u s * z s
  have hd_s : ∀ s ∈ I_s, HasDerivAt u (u' s) s ∧ HasDerivAt w (w' s) s ∧
      HasDerivAt z (z' s) s := fun s hs ↦ by
    obtain ⟨hmem, hd⟩ := hγ_prop (t₀ - s) hs.2
    obtain ⟨hd0, hd2, hd3, -⟩ := rev_coords_hasDerivAt hmem hd
    exact ⟨hd0, hd2, hd3⟩
  have h_ge_c1 : ∀ s ∈ I_s, s₁ ≤ s → c₁ ≤ u s := by
    refine barrier_ge_of_hasDerivAt_pos_at_eq hs₁_mem hI_s_ord (fun s hs ↦ (hd_s s hs).1)
      (show c₁ ≤ u s₁ by dsimp [c₁, u, s₁]; rw [sub_sub_cancel]; exact hx₁) fun s hs _ hseq ↦ ?_
    have hw_pos : 0 < w s := (hγ_prop (t₀ - s) hs.2).1.2.2.1
    have h4v : 0 ≤ 4 * v * c₁ - 1 := by
      have := mul_le_mul_of_nonneg_left hc₁_ge4v (by linarith : 0 ≤ 4 * v)
      rw [mul_one_div_cancel (by linarith : 4 * v ≠ 0)] at this; linarith
    have h1u : 0 ≤ c₁ ^ 2 - 1 := by nlinarith [hc₁_ge1]
    dsimp [u']; rw [hseq]
    nlinarith [mul_nonneg h1u h4v, sq_pos_of_pos hw_pos]
  have hu_pos_d : ∀ s ∈ I_s, s₁ ≤ s → 0 < u' s := fun s hs hss ↦ by
    have hsc := h_ge_c1 s hs hss
    have hw_pos : 0 < w s := (hγ_prop (t₀ - s) hs.2).1.2.2.1
    have h4v : 0 ≤ 4 * v * u s - 1 := by
      have := mul_le_mul_of_nonneg_left (hc₁_ge4v.trans hsc) (by linarith : 0 ≤ 4 * v)
      rw [mul_one_div_cancel (by linarith : 4 * v ≠ 0)] at this; linarith
    have h1u : 0 ≤ u s ^ 2 - 1 := by nlinarith [hc₁_ge1.trans hsc]
    dsimp [u']; nlinarith [mul_nonneg h1u h4v, sq_pos_of_pos hw_pos]
  let J_s : Set ℝ := I_s ∩ Ici s₁
  have hJ_s_conv : Convex ℝ J_s := hI_s_conv.inter (convex_Ici s₁)
  have hu_strict : StrictMonoOn u J_s := by
    refine strictMonoOn_of_deriv_pos hJ_s_conv
      (fun s hs ↦ (hd_s s hs.1).1.continuousAt.continuousWithinAt) fun s hs ↦ ?_
    have hsJ : s ∈ J_s := interior_subset hs
    rw [(hd_s s hsJ.1).1.deriv]
    exact hu_pos_d s hsJ.1 hsJ.2
  let C₀ : ℝ := w s₁ / u s₁
  have hC₀_pos : 0 < C₀ :=
    div_pos (hγ_prop (t₀ - s₁) hs₁_mem.2).1.2.2.1 (by linarith [h_ge_c1 s₁ hs₁_mem le_rfl, hc₁_ge1])
  have hq_anti : AntitoneOn (fun s ↦ w s / u s) J_s := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos hJ_s_conv
      (fun s hs ↦ ((hd_s s hs.1).2.1.div (hd_s s hs.1).1
        (by linarith [h_ge_c1 s hs.1 hs.2, hc₁_ge1])).continuousAt.continuousWithinAt)
      (f' := fun s ↦ (w' s * u s - w s * u' s) / u s ^ 2)
      (fun s hs ↦ ?_) fun s hs ↦ ?_
    · have hsJ : s ∈ J_s := interior_subset hs
      exact ((hd_s s hsJ.1).2.1.div (hd_s s hsJ.1).1
        (by linarith [h_ge_c1 s hsJ.1 hsJ.2, hc₁_ge1])).hasDerivWithinAt
    · have hsJ : s ∈ J_s := interior_subset hs
      have hu1 : 1 ≤ u s := hc₁_ge1.trans (h_ge_c1 s hsJ.1 hsJ.2)
      have hw_pos : 0 < w s := (hγ_prop (t₀ - s) hsJ.1.2).1.2.2.1
      have hid : w' s * u s - w s * u' s =
          w s * (-3 * u s ^ 2 + 4 * v * u s - 1 - 3 * w s ^ 2) := by
        dsimp [w', u']; ring
      rw [hid]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hw_pos.le (poly_neg_right_cone hv.2 hu1).le)
        (sq_nonneg _)
  have hw_le_Cu : ∀ s ∈ I_s, s₁ ≤ s → w s ≤ C₀ * u s := fun s hs hss ↦ by
    have hq := hq_anti ⟨hs₁_mem, le_rfl⟩ ⟨hs, hss⟩ hss
    exact (div_le_iff₀ (by linarith [h_ge_c1 s hs hss, hc₁_ge1])).mp hq
  have hu_unb : ∀ M : ℝ, ∃ s ∈ I_s, s₁ ≤ s ∧ M < u s := by
    intro M
    by_contra hnot
    push Not at hnot
    let M₁ : ℝ := max M c₁
    have hM₁_bdd : ∀ s ∈ I_s, s₁ ≤ s → c₁ ≤ u s ∧ u s ≤ M₁ := fun s hs hss ↦
      ⟨h_ge_c1 s hs hss, (hnot s hs hss).trans (le_max_left _ _)⟩
    rcases hI_form with hU | ⟨T_min, hT_lt, hI_eq⟩
    · have hs₂_mem : s₁ + 1 ∈ I_s := ⟨by linarith [hs₁_mem.1], by simp [hU]⟩
      have ha_gt : c₁ < u (s₁ + 1) := by
        have hlt := hu_strict ⟨hs₁_mem, le_rfl⟩ ⟨hs₂_mem, mem_Ici.mpr (by linarith)⟩
          (by linarith)
        exact lt_of_le_of_lt (h_ge_c1 s₁ hs₁_mem le_rfl) hlt
      let a : ℝ := u (s₁ + 1)
      have ha1 : 1 < a := lt_of_le_of_lt hc₁_ge1 ha_gt
      have ha4v : 1 < 4 * v * a := by
        have := mul_lt_mul_of_pos_left (lt_of_le_of_lt hc₁_ge4v ha_gt) (by linarith : 0 < 4 * v)
        rwa [mul_one_div_cancel (by linarith : 4 * v ≠ 0)] at this
      let κ : ℝ := (a ^ 2 - 1) * (4 * v * a - 1)
      have hκ_pos : 0 < κ := mul_pos (by nlinarith) (by linarith)
      have hlin_mono : MonotoneOn (fun s ↦ u s - κ * s) (Ici (s₁ + 1)) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (s₁ + 1))
          (fun s hs ↦ ((hd_s s ⟨by linarith [hs₁_mem.1, hs.out], by simp [hU]⟩).1.sub
            ((hasDerivAt_id' s).const_mul κ)).continuousAt.continuousWithinAt)
          (f' := fun s ↦ u' s - κ) (fun s hs ↦ ?_) fun s hs ↦ ?_
        · have hs' : s ∈ I_s := ⟨by linarith [hs₁_mem.1, (interior_subset hs).out], by simp [hU]⟩
          exact ((hd_s s hs').1.sub ((hasDerivAt_id' s).const_mul κ)).hasDerivWithinAt.congr_deriv
            (by ring)
        · have hs_ge : s₁ + 1 ≤ s := interior_subset hs
          have hs' : s ∈ I_s := ⟨by linarith [hs₁_mem.1], by simp [hU]⟩
          have ha_le : a ≤ u s := hu_strict.monotoneOn ⟨hs₂_mem, mem_Ici.mpr (by linarith)⟩
            ⟨hs', mem_Ici.mpr (by linarith)⟩ hs_ge
          have h1 : a ^ 2 - 1 ≤ u s ^ 2 - 1 := by nlinarith
          have h2 : 4 * v * a - 1 ≤ 4 * v * u s - 1 := by nlinarith
          have hmul : κ ≤ (u s ^ 2 - 1) * (4 * v * u s - 1) :=
            mul_le_mul h1 h2 (by linarith) (by nlinarith)
          dsimp [u']; linarith [sq_nonneg (w s)]
      let s_bad : ℝ := s₁ + 1 + max 0 ((M₁ - a + 1) / κ)
      have hsb_ge : s₁ + 1 ≤ s_bad := le_add_of_nonneg_right (le_max_left _ _)
      have hsb_mem : s_bad ∈ I_s := ⟨by linarith [hs₁_mem.1], by simp [hU]⟩
      have hle := hlin_mono (le_rfl : s₁ + 1 ∈ Ici (s₁ + 1)) hsb_ge hsb_ge
      have hk_ge : M₁ - a + 1 ≤ κ * (s_bad - (s₁ + 1)) := by
        rw [mul_comm κ, ← div_le_iff₀ hκ_pos]
        simp [s_bad]
      linarith [(hM₁_bdd s_bad hsb_mem (by linarith)).2]
    · let S_max : ℝ := t₀ - T_min
      have hI_s_eq : I_s = Ico 0 S_max := by
        ext s; simp only [I_s, hI_eq, mem_Ioi, mem_Ico, S_max]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
      let cz : ℝ := 2 * (2 * v * M₁ + 1) * M₁
      have hz_bdd : ∀ s ∈ I_s, s₁ ≤ s → z s ≤ z s₁ * Real.exp (cz * S_max) := by
        intro s hs hss
        have hle := exp_le_of_hasDerivAt_le_mul_Ico (c := cz) hs₁_mem hI_s_ord
          (fun τ hτ ↦ (hd_s τ hτ).2.2) (fun τ hτ hτs ↦ ?_) s hs hss
        · have hS : s - s₁ ≤ S_max := by
            have hs_lt : s < S_max := (hI_s_eq ▸ hs).2
            linarith [hs₁_mem.1]
          have hcz_pos : 0 ≤ cz := by
            have hM₁_nn : 0 ≤ M₁ := (zero_le_one.trans hc₁_ge1).trans (le_max_right M c₁)
            dsimp [cz]; positivity
          have hexp : Real.exp (cz * (s - s₁)) ≤ Real.exp (cz * S_max) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS hcz_pos)
          exact hle.trans (mul_le_mul_of_nonneg_left hexp
            (hγ_prop (t₀ - s₁) hs₁_mem.2).1.2.2.2.2.le)
        · have hbd := hM₁_bdd τ hτ hτs
          have hu_pos : 0 ≤ u τ := (zero_le_one.trans hc₁_ge1).trans hbd.1
          have hz_pos := (hγ_prop (t₀ - τ) hτ.2).1.2.2.2.2
          have hu_le : u τ ≤ M₁ := hbd.2
          have hrate : 2 * (2 * v * u τ + 1) * u τ ≤ cz := by
            dsimp [cz]
            exact mul_le_mul (by nlinarith [hv.1, hu_le]) hu_le hu_pos
              (by nlinarith [hv.1, hu_pos, hu_le])
          exact (mul_le_mul_of_nonneg_right hrate hz_pos.le).trans_eq (by ring)
      have hs₁_Ico : s₁ ∈ Ico 0 (t₀ - T_min) := hI_s_eq ▸ hs₁_mem
      refine false_of_bdd_coords_on_finite_backward (M₀ := M₁) (M₂ := C₀ * M₁)
        (M₃ := z s₁ * Real.exp (cz * S_max)) hs₁_Ico (hescape ?_ T_min hT_lt hI_eq)
        (fun s hs ↦ (hγ_prop (t₀ - s) (by rw [hI_eq, mem_Ioi]; linarith [hs.2])).1)
        (fun s hs ↦ ?_)
      · intro hU; rw [hU] at hI_eq; exact absurd (hI_eq ▸ mem_univ T_min) (by simp)
      · have hs' : s ∈ I_s := hI_s_eq ▸ ⟨hs₁_Ico.1.trans hs.1, hs.2⟩
        have hbd := hM₁_bdd s hs' hs.1
        have hw_pos := (hγ_prop (t₀ - s) hs'.2).1.2.2.1
        have hz_pos := (hγ_prop (t₀ - s) hs'.2).1.2.2.2.2
        exact ⟨abs_le.mpr ⟨by linarith, hbd.2⟩,
          (abs_of_pos hw_pos).trans_le ((hw_le_Cu s hs' hs.1).trans
            (mul_le_mul_of_nonneg_left hbd.2 hC₀_pos.le)),
          (abs_of_pos hz_pos).trans_le (hz_bdd s hs' hs.1)⟩
  let A₀ : ℝ := max 2 (1 / (2 * v))
  obtain ⟨s₂, hs₂_mem, hs₁₂, hu_A₀⟩ := hu_unb A₀
  have hA₀_pos : 0 < A₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hs₂_ge : ∀ s ∈ I_s, s₂ ≤ s → A₀ ≤ u s := fun s hs hss ↦
    hu_A₀.le.trans (hu_strict.monotoneOn ⟨hs₂_mem, hs₁₂⟩ ⟨hs, hs₁₂.trans hss⟩ hss)
  let c₀ : ℝ := 3 / 2 * v * A₀
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hinv_mono : ∀ s ∈ I_s, s₂ ≤ s →
      1 / u s₂ - 1 / u s ≥ c₀ * (s - s₂) := fun s hs hss ↦ by
    have hsub : Icc s₂ s ⊆ I_s := hI_s_ord.out hs₂_mem hs
    have hlin : MonotoneOn (fun τ ↦ -(u τ)⁻¹ - c₀ * τ) (Icc s₂ s) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s₂ s)
        (fun τ hτ ↦ ?_) (f' := fun τ ↦ u' τ / u τ ^ 2 - c₀) (fun τ hτ ↦ ?_) fun τ hτ ↦ ?_
      · have hτI := hsub hτ
        have hu0 : u τ ≠ 0 :=
          (hA₀_pos.trans_le (hs₂_ge τ hτI hτ.1)).ne'
        exact ((hd_s τ hτI).1.inv hu0 |>.neg.sub
          ((hasDerivAt_id' τ).const_mul c₀)).continuousAt.continuousWithinAt
      · have hτI := hsub (interior_subset hτ)
        have hu0 : u τ ≠ 0 :=
          (hA₀_pos.trans_le (hs₂_ge τ hτI (interior_subset hτ).1)).ne'
        have hd_diff : HasDerivAt (fun ρ ↦ -(u ρ)⁻¹ - c₀ * ρ) (u' τ / u τ ^ 2 - c₀) τ :=
          ((hasDerivAt_neg_inv (hd_s τ hτI).1 hu0).sub
            ((hasDerivAt_id' τ).const_mul c₀)).congr_deriv (by ring)
        exact hd_diff.hasDerivWithinAt
      · have hτcc := interior_subset hτ
        have hτI := hsub hτcc
        have huA := hs₂_ge τ hτI hτcc.1
        have hu2 : 2 ≤ u τ := (le_max_left _ _).trans huA
        have hu4v : 1 / (2 * v) ≤ u τ := (le_max_right _ _).trans huA
        have hlow := right_cone_lower_bound (w := w τ) hv_pos hu2 hu4v
        have hu_pos : 0 < u τ := hA₀_pos.trans_le huA
        have hge1 : c₀ * u τ ^ 2 ≤ u' τ := by
          dsimp [c₀, u']
          calc (3 / 2 * v * A₀) * u τ ^ 2
              ≤ (3 / 2 * v * u τ) * u τ ^ 2 := by gcongr
            _ = 3 / 2 * v * u τ ^ 3 := by ring
            _ ≤ (u τ ^ 2 - 1) * (4 * v * u τ - 1) + 3 * w τ ^ 2 := hlow
        rw [sub_nonneg, le_div_iff₀ (sq_pos_of_pos hu_pos)]
        exact hge1
    have hle := hlin ⟨le_rfl, hss⟩ ⟨hss, le_rfl⟩ hss
    rw [one_div, one_div]
    linarith
  have hI_ne_univ : I ≠ univ := by
    intro hU
    let s_big : ℝ := s₂ + 1 / (c₀ * u s₂) + 1
    have hsb_ge : s₂ ≤ s_big := by
      have hu2_pos : 0 < u s₂ := hA₀_pos.trans_le hu_A₀.le
      have hterm := one_div_pos.mpr (mul_pos hc₀_pos hu2_pos)
      dsimp [s_big]; linarith
    have hsb_mem : s_big ∈ I_s := ⟨hs₂_mem.1.trans hsb_ge, by simp [hU]⟩
    have hbound := hinv_mono s_big hsb_mem hsb_ge
    have hu_big_pos : 0 < u s_big := hA₀_pos.trans_le (hs₂_ge s_big hsb_mem hsb_ge)
    have hu2_pos : 0 < u s₂ := hA₀_pos.trans_le hu_A₀.le
    have hcalc : c₀ * (s_big - s₂) = 1 / u s₂ + c₀ := by
      dsimp [s_big]
      have : c₀ * (1 / (c₀ * u s₂) + 1) = c₀ / (c₀ * u s₂) + c₀ := by ring
      rw [show s₂ + 1 / (c₀ * u s₂) + 1 - s₂ = 1 / (c₀ * u s₂) + 1 by ring, this]
      congr 1; field_simp [hc₀_pos.ne', hu2_pos.ne']
    have hpos_inv : 0 < 1 / u s_big := one_div_pos.mpr hu_big_pos
    linarith
  rcases hI_form with hU | ⟨T_min, hT_lt, hI_eq⟩
  · exact absurd hU hI_ne_univ
  · let S_max : ℝ := t₀ - T_min
    have hI_s_eq : I_s = Ico 0 S_max := by
      ext s; simp only [I_s, hI_eq, mem_Ioi, mem_Ico, S_max]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    have hs₂_lt : s₂ < S_max := (hI_s_eq ▸ hs₂_mem).2
    have hT_lt_t₁ : T_min < t₁ := by
      have hs₁_lt : s₁ < S_max := (hI_s_eq ▸ hs₁_mem).2
      dsimp [s₁, S_max] at hs₁_lt; linarith
    have hu_lim : Tendsto u (𝓝[<] S_max) atTop := by
      refine tendsto_atTop_nhdsLT_of_monotone_unbounded (a := s₁) ?_ fun M ↦ ?_
      · refine hu_strict.monotoneOn.mono fun s hs ↦ ?_
        exact ⟨hI_s_eq ▸ ⟨hs₁_mem.1.trans hs.1, hs.2⟩, hs.1⟩
      · obtain ⟨s, hs, hss, hMs⟩ := hu_unb M
        exact ⟨s, ⟨hss, (hI_s_eq ▸ hs).2⟩, hMs⟩
    let K_w : ℝ := (8 + 3 * C₀ ^ 2) / (3 / 2 * v) + 1
    have hKw_pos : 0 < K_w := by dsimp [K_w]; positivity
    let g : ℝ → ℝ := fun s ↦ Real.log (w s / u s) - K_w / u s
    have hg_mono : MonotoneOn g (Ico s₂ S_max) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico s₂ S_max)
        (fun s hs ↦ ?_) (f' := fun s ↦ (w' s / w s - u' s / u s) + K_w * u' s / u s ^ 2)
        (fun s hs ↦ ?_) fun s hs ↦ ?_
      · have hsI : s ∈ I_s := hI_s_eq ▸ ⟨hs₂_mem.1.trans hs.1, hs.2⟩
        have hu_pos : 0 < u s := hA₀_pos.trans_le (hs₂_ge s hsI hs.1)
        have hw_pos : 0 < w s := (hγ_prop (t₀ - s) hsI.2).1.2.2.1
        have hq_ne : w s / u s ≠ 0 := (div_pos hw_pos hu_pos).ne'
        have hd_g := (((hd_s s hsI).2.1.div (hd_s s hsI).1 hu_pos.ne').log hq_ne).sub
          ((hasDerivAt_const s K_w).div (hd_s s hsI).1 hu_pos.ne')
        exact hd_g.continuousAt.continuousWithinAt
      · have hs_mem := interior_subset hs
        have hsI : s ∈ I_s := hI_s_eq ▸ ⟨hs₂_mem.1.trans hs_mem.1, hs_mem.2⟩
        have hu_pos : 0 < u s := hA₀_pos.trans_le (hs₂_ge s hsI hs_mem.1)
        have hw_pos : 0 < w s := (hγ_prop (t₀ - s) hsI.2).1.2.2.1
        have hq_d := ((hd_s s hsI).2.1.div (hd_s s hsI).1 hu_pos.ne').log
          (div_pos hw_pos hu_pos).ne'
        have hq_d' : HasDerivAt (fun τ ↦ Real.log (w τ / u τ)) (w' s / w s - u' s / u s) s := by
          refine hq_d.congr_deriv ?_
          dsimp; field_simp [hw_pos.ne', hu_pos.ne']
        have hinv_d : HasDerivAt (fun τ ↦ K_w / u τ) (-K_w * u' s / u s ^ 2) s := by
          have hd := (hasDerivAt_const s K_w).div (hd_s s hsI).1 hu_pos.ne'
          refine hd.congr_deriv ?_; ring
        exact ((hq_d'.sub hinv_d).congr_deriv (by ring)).hasDerivWithinAt
      · have hs_mem := interior_subset hs
        have hsI : s ∈ I_s := hI_s_eq ▸ ⟨hs₂_mem.1.trans hs_mem.1, hs_mem.2⟩
        have huA := hs₂_ge s hsI hs_mem.1
        have hu2 : 2 ≤ u s := (le_max_left _ _).trans huA
        have hu4v : 1 / (2 * v) ≤ u s := (le_max_right _ _).trans huA
        have hu_pos : 0 < u s := hA₀_pos.trans_le huA
        have hw_pos : 0 < w s := (hγ_prop (t₀ - s) hsI.2).1.2.2.1
        have hw_le : w s ≤ C₀ * u s := hw_le_Cu s hsI (hs₁₂.trans hs_mem.1)
        have hlow_u := right_cone_lower_bound (w := w s) hv_pos hu2 hu4v
        have hdiff_id : w' s / w s - u' s / u s =
            (-3 * u s ^ 2 + 4 * v * u s - 1 - 3 * w s ^ 2) / u s := by
          dsimp [w', u']; field_simp [hw_pos.ne', hu_pos.ne']; ring
        have hnum_ge : -(8 + 3 * C₀ ^ 2) * u s ^ 2 ≤
            -3 * u s ^ 2 + 4 * v * u s - 1 - 3 * w s ^ 2 := by
          have hw_sq : w s ^ 2 ≤ C₀ ^ 2 * u s ^ 2 := by
            nlinarith [hw_pos, hw_le, hC₀_pos, hu_pos]
          nlinarith [hv_pos, hv.2, hu2]
        have hlog_ge : -(8 + 3 * C₀ ^ 2) * u s ≤ w' s / w s - u' s / u s := by
          rw [hdiff_id, le_div_iff₀ hu_pos]
          nlinarith
        have hinv_ge : (8 + 3 * C₀ ^ 2) * u s ≤ K_w * u' s / u s ^ 2 := by
          have hKw_ge : 8 + 3 * C₀ ^ 2 ≤ K_w * (3 / 2 * v) := by
            dsimp [K_w]; rw [add_mul, div_mul_cancel₀ _ (by positivity)]
            linarith [show 0 ≤ (3 / 2 * v) by positivity]
          rw [le_div_iff₀ (sq_pos_of_pos hu_pos)]
          calc (8 + 3 * C₀ ^ 2) * u s * u s ^ 2
              = (8 + 3 * C₀ ^ 2) * u s ^ 3 := by ring
            _ ≤ (K_w * (3 / 2 * v)) * u s ^ 3 :=
                mul_le_mul_of_nonneg_right hKw_ge (by positivity)
            _ = K_w * (3 / 2 * v * u s ^ 3) := by ring
            _ ≤ K_w * u' s := mul_le_mul_of_nonneg_left hlow_u hKw_pos.le
        linarith
    let cw : ℝ := Real.exp (g s₂)
    have hcw_pos : 0 < cw := Real.exp_pos _
    have hw_ge_u : ∀ s ∈ Ico s₂ S_max, cw * u s ≤ w s := fun s hs ↦ by
      have hg_le : g s₂ ≤ g s := hg_mono ⟨le_rfl, hs₂_lt⟩ hs hs.1
      have hsI : s ∈ I_s := hI_s_eq ▸ ⟨hs₂_mem.1.trans hs.1, hs.2⟩
      have hu_pos : 0 < u s := hA₀_pos.trans_le (hs₂_ge s hsI hs.1)
      have hw_pos : 0 < w s := (hγ_prop (t₀ - s) hsI.2).1.2.2.1
      have hlog_ge : g s₂ ≤ Real.log (w s / u s) := by
        dsimp [g] at hg_le; linarith [div_pos hKw_pos hu_pos]
      have hexp := Real.exp_le_exp.mpr hlog_ge
      rw [Real.exp_log (div_pos hw_pos hu_pos)] at hexp
      exact (le_div_iff₀ hu_pos).mp hexp
    have hw_lim : Tendsto w (𝓝[<] S_max) atTop := by
      have hcu : Tendsto (fun s ↦ cw * u s) (𝓝[<] S_max) atTop :=
        hu_lim.const_mul_atTop hcw_pos
      refine tendsto_atTop_mono' _ ?_ hcu
      filter_upwards [Ioo_mem_nhdsLT hs₂_lt] with s hs
      exact hw_ge_u s ⟨hs.1.le, hs.2⟩
    have hz_ge_u : ∀ s ∈ Ico s₂ S_max, (3 / (16 * C₀)) * u s ≤ z s := fun s hs ↦ by
      have hsI : s ∈ I_s := hI_s_eq ▸ ⟨hs₂_mem.1.trans hs.1, hs.2⟩
      have hmem := (hγ_prop (t₀ - s) hsI.2).1
      have hinv := lrsInvariant_eq_of_mem_lrs1Set5 hmem
      rw [lrsInvariant_apply] at hinv
      have huA := hs₂_ge s hsI hs.1
      have hu2 : 2 ≤ u s := (le_max_left _ _).trans huA
      have hu_pos : 0 < u s := hA₀_pos.trans_le huA
      have hw_pos : 0 < w s := hmem.2.2.1
      have hz_pos : 0 < z s := hmem.2.2.2.2
      have hw_le : w s ≤ C₀ * u s := hw_le_Cu s hsI (hs₁₂.trans hs.1)
      have h4wz : 3 / 4 * u s ^ 2 ≤ 4 * w s * z s := by
        have h1 : 3 / 4 * u s ^ 2 ≤ u s ^ 2 - 1 := by nlinarith
        dsimp [u, w, z] at hinv ⊢; linarith [sq_nonneg (w s)]
      have h4Cu : 4 * w s * z s ≤ 4 * C₀ * u s * z s := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hw_le (by norm_num : (0 : ℝ) ≤ 4)) hz_pos.le
        linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have hz_lim : Tendsto z (𝓝[<] S_max) atTop := by
      have hcu : Tendsto (fun s ↦ (3 / (16 * C₀)) * u s) (𝓝[<] S_max) atTop :=
        hu_lim.const_mul_atTop (by positivity)
      refine tendsto_atTop_mono' _ ?_ hcu
      filter_upwards [Ioo_mem_nhdsLT hs₂_lt] with s hs
      exact hz_ge_u s ⟨hs.1.le, hs.2⟩
    have hmap := tendsto_sub_nhdsGT_nhdsLT t₀ T_min
    have hcomp_eq : ∀ (k : Fin 5) (f : ℝ → ℝ), (∀ s, f s = γ (t₀ - s) k) →
        Tendsto f (𝓝[<] S_max) atTop → Tendsto (fun t ↦ γ t k) (𝓝[>] T_min) atTop := by
      intro k f hf hflim
      exact (hflim.comp hmap).congr fun t ↦ by simp [hf (t₀ - t)]
    have hz_gt : Tendsto (fun t ↦ γ t 3) (𝓝[>] T_min) atTop := hcomp_eq 3 z (fun _ ↦ rfl) hz_lim
    have hw4_gt : Tendsto (fun t ↦ γ t 4) (𝓝[>] T_min) atTop := by
      refine hz_gt.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hT_lt] with t ht
      exact (hγ_prop t (by rw [hI_eq]; exact ht.1)).1.2.2.2.1
    refine ⟨T_min, hT_lt, hI_eq, hT_lt_t₁, fun t ht ↦ ?_,
      hcomp_eq 0 u (fun _ ↦ rfl) hu_lim, hcomp_eq 2 w (fun _ ↦ rfl) hw_lim, hz_gt, hw4_gt⟩
    have hs_mem : t₀ - t ∈ I_s := ⟨by linarith [ht.2, ht₁_le], by rw [hI_eq]; simpa using ht.1⟩
    have hle := h_ge_c1 (t₀ - t) hs_mem (by dsimp [s₁]; linarith [ht.2])
    simpa [c₁, u] using hle

end RightConeBlowup

end Papers.arxiv_2603_13104
