module

/- Source paper attribution (adapted work):
Title: Pure-swirl loss of boundedness under $L^1_tL^2_x$ forcing: exact mixed-norm ranges
Authors: Hugo Beirão da Veiga, Jiaqi Yang
Source: arXiv:2608.11553 (August 2026), https://arxiv.org/abs/2608.11553
Copyright: Copyright (c) 2026 Hugo Beirão da Veiga, Jiaqi Yang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2608_11553.TerminalProfile
public import Papers.arxiv_2608_11553.WeakFormulation

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Terminal Extension, Strong $L^2$ Trace, and Energy Equality

Extension of the classical pure-swirl velocity $v(x, t) = W(r, t)e_\theta$ to $t = T$ via
$v(\cdot, T) = v_T = W_T e_\theta$, strong $L^2(D)$ trace `\eqref{eq:strong-trace}`, continuity
$v \in C([0, T]; L^2(D))$, energy-space regularity $v \in L^2(0, T; V)$, and exact energy equality
`\eqref{eq:energy-equality}` on $[0, T]$.

## Main declarations

* `swirlVelExt`, `swirlVel0`: extended velocity field on $D \times [0, T]$ and smooth initial datum
  $v_0 = v(\cdot, 0)$.
* `swirlVelExtL2`, `tendsto_eLpNorm_two_sub_terminalSwirlVel`, `swirlVelExtL2_continuousOn`:
  strong $L^2(D)$ terminal trace `\eqref{eq:strong-trace}` and $v \in C([0, T]; L^2(D))$.
* `swirlVelExtV`, `swirlVelExtV_integrable_norm_sq`: membership $v \in L^2(0, T; V)$.
* `swirlVelExt_energy_equality`: energy equality `\eqref{eq:energy-equality}` on $[0, T]$.

## Source correspondence (`main.tex`)

* Section 4, Proposition `\label{prop:extension}`
  (`\eqref{eq:terminal-profile}`--`\eqref{eq:energy-equality}`):
  `swirlVelExt`, `tendsto_eLpNorm_two_sub_terminalSwirlVel`, `swirlVelExtL2_continuousOn`,
  `swirlVelExtV_integrable_norm_sq`, `swirlVelExt_energy_equality`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_11553

open EuclideanSpace Filter IncompressibleNavierStokes InnerProductSpace Laplacian MeasureTheory
  Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### 1. Extended velocity field on $[0, T]$, smooth initial datum, and `scriptV` membership -/

/-- Extended pure-swirl velocity on $D \times [0, T]$ setting $v(\cdot, T) = v_T$
(`prop:extension`). -/
def swirlVelExt (P : AnnularBump) (α : ℝ) (z : Spacetime3) : Vec3 :=
  if z.2 < P.T then swirlVel P α z else terminalSwirlVel P α z.1

theorem swirlVelExt_of_lt {P : AnnularBump} {α : ℝ} {x : Vec3} {t : ℝ} (ht : t < P.T) :
    swirlVelExt P α (x, t) = swirlVel P α (x, t) := by
  simp [swirlVelExt, ht]

theorem swirlVelExt_at_T (P : AnnularBump) (α : ℝ) (x : Vec3) :
    swirlVelExt P α (x, P.T) = terminalSwirlVel P α x := by
  simp [swirlVelExt]

/-- Smooth initial velocity field $v_0(x) = v(x, 0)$. -/
def swirlVel0 (P : AnnularBump) (α : ℝ) : Vec3 → Vec3 :=
  fun x ↦ swirlVel P α (x, 0)

theorem swirlVel0_def (P : AnnularBump) (α : ℝ) (x : Vec3) :
    swirlVel0 P α x = swirlVel P α (x, 0) := rfl

theorem swirlVelExt_at_zero (P : AnnularBump) (α : ℝ) :
    (fun x ↦ swirlVelExt P α (x, 0)) = swirlVel0 P α :=
  funext fun _ ↦ swirlVelExt_of_lt P.T_pos

theorem contDiff_swirlVel0 (P : AnnularBump) (α : ℝ) :
    ContDiff ℝ ∞ (swirlVel0 P α) :=
  contDiff_swirlVel_space α P.T_pos

theorem swirlVel_mem_scriptV (P : AnnularBump) (α : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (htT : t < P.T) :
    (fun x ↦ swirlVel P α (x, t)) ∈ scriptV := by
  obtain ⟨_, hStokes⟩ := swirl_isClassicalNS_and_Stokes (P := P) (α := α)
  obtain ⟨hSt, hBdry⟩ := hStokes
  obtain ⟨_, hdiv, _, _⟩ := hSt t ⟨ht0, htT⟩
  obtain ⟨hV, hH⟩ := hBdry t ⟨ht0, htT⟩
  refine ⟨⟨univ, isOpen_univ, subset_univ _, (contDiff_swirlVel_space α htT).contDiffOn⟩,
    hdiv.2, hV, fun x hx ↦ (hH x hx).2.1⟩

/-! ### 2. Strong $L^2(D)$ terminal trace `\eqref{eq:strong-trace}` and $C([0, T]; L^2(D))$ -/

theorem swirlVelExt_memLp_slice (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℝ} (ht : t ≤ P.T) :
    MemLp (fun x ↦ swirlVelExt P α (x, t)) 2 cylDomainMeas := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · have heq : (fun x ↦ swirlVelExt P α (x, t)) = fun x ↦ swirlVel P α (x, t) :=
      funext fun _ ↦ swirlVelExt_of_lt hlt
    rw [heq]
    simpa using swirlVel_memLp_slice P α 2 hlt (by norm_num)
  · have heq : (fun x ↦ swirlVelExt P α (x, P.T)) = terminalSwirlVel P α :=
      funext (swirlVelExt_at_T P α)
    rw [heq]
    simpa using (terminalSwirlVel_memLp_iff P hα0 hα1 (m := 2) (by norm_num)).mpr
      (by norm_num; linarith)

/-- $L^2(D; \mathbb{R}^3)$-valued trajectory $t \in [0, T] \mapsto v(\cdot, t)$. -/
def swirlVelExtL2 (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℝ} (ht : t ≤ P.T) : CylL2 :=
  (swirlVelExt_memLp_slice P hα0 hα1 ht).toLp _

theorem swirlVelExtL2_coeFn_ae (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℝ} (ht : t ≤ P.T) :
    (swirlVelExtL2 P hα0 hα1 ht : Vec3 → Vec3) =ᵐ[cylDomainMeas]
      fun x ↦ swirlVelExt P α (x, t) :=
  (swirlVelExt_memLp_slice P hα0 hα1 ht).coeFn_toLp

/-- Strong $L^2(D)$ convergence $v(t) \to v_T$ as $t \uparrow T$ (`\eqref{eq:strong-trace}`). -/
theorem tendsto_eLpNorm_two_sub_terminalSwirlVel (P : AnnularBump) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto
      (fun t ↦ (eLpNorm (fun x ↦ swirlVel P α (x, t) - terminalSwirlVel P α x)
        2 cylDomainMeas).toReal)
      (𝓝[<] P.T) (𝓝 0) := by
  simpa using tendsto_eLpNorm_sub_terminalSwirlVel P hα0 hα1 (by norm_num : (1 : ℝ) ≤ 2)
    (by linarith)

/-- Continuity $v \in C([0, T]; L^2(D))$ (`prop:extension`). -/
theorem swirlVelExtL2_continuousOn (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ContinuousOn
      (fun t : ℝ ↦ if ht : t ≤ P.T then swirlVelExtL2 P hα0 hα1 ht else 0)
      (Icc 0 P.T) := by
  let γ : ℝ → CylL2 := fun t ↦ if ht : t ≤ P.T then swirlVelExtL2 P hα0 hα1 ht else 0
  change ContinuousOn γ (Icc 0 P.T)
  have hIco : ContinuousOn γ (Ico 0 P.T) := by
    intro t₀ ht₀
    let T' : ℝ := (t₀ + P.T) / 2
    have hT'_lt : T' < P.T := by dsimp [T']; linarith [ht₀.2]
    have ht₀_lt : t₀ < T' := by dsimp [T']; linarith [ht₀.2]
    have hT''_lt : (T' + P.T) / 2 < P.T := by linarith
    have hcd : ContinuousOn (swirlVel P α) (cylinderClosure ×ˢ Icc (-1) T') := by
      intro z hz
      have hz_lt : z.2 < (T' + P.T) / 2 := lt_of_le_of_lt hz.2.2 (by linarith)
      exact ((contDiffOn_swirlVel_spacetime α hT''_lt).continuousOn.continuousAt
        (((isOpen_univ : IsOpen (univ : Set Vec3)).prod isOpen_Iio).mem_nhds
          ⟨mem_univ _, hz_lt⟩)).continuousWithinAt
    have huc : UniformContinuousOn (swirlVel P α) (cylinderClosure ×ˢ Icc (-1) T') :=
      (isCompact_cylinderClosure.prod isCompact_Icc).uniformContinuousOn_of_continuous hcd
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let M : ℝ := (cylDomainMeas univ).toReal ^ ((1 : ℝ) / 2)
    have hM_nonneg : 0 ≤ M := Real.rpow_nonneg ENNReal.toReal_nonneg _
    let η : ℝ := ε / (M + 1)
    have hη_pos : 0 < η := div_pos hε (by linarith)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc η hη_pos
    let δ : ℝ := min δ₁ (min 1 (T' - t₀))
    have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min zero_lt_one (by linarith))
    refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
    have ht_lt_T' : t < T' := by
      have h1 : |t - t₀| < T' - t₀ :=
        lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _))
      linarith [(abs_lt.mp h1).2]
    have ht_gt_neg1 : -1 < t := by
      have h1 : |t - t₀| < 1 :=
        lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _))
      linarith [(abs_lt.mp h1).1, ht₀.1]
    have ht_le_T : t ≤ P.T := (ht_lt_T'.trans hT'_lt).le
    have ht₀_le_T : t₀ ≤ P.T := ht₀.2.le
    rw [dist_eq_norm]
    have hγ_t : γ t = swirlVelExtL2 P hα0 hα1 ht_le_T := by simp [γ, ht_le_T]
    have hγ_t₀ : γ t₀ = swirlVelExtL2 P hα0 hα1 ht₀_le_T := by simp [γ, ht₀_le_T]
    rw [hγ_t, hγ_t₀, Lp.norm_def]
    have hsub_ae : ((swirlVelExtL2 P hα0 hα1 ht_le_T -
        swirlVelExtL2 P hα0 hα1 ht₀_le_T : CylL2) : Vec3 → Vec3) =ᵐ[cylDomainMeas]
        fun x ↦ swirlVel P α (x, t) - swirlVel P α (x, t₀) := by
      filter_upwards [Lp.coeFn_sub (swirlVelExtL2 P hα0 hα1 ht_le_T)
        (swirlVelExtL2 P hα0 hα1 ht₀_le_T),
        swirlVelExtL2_coeFn_ae P hα0 hα1 ht_le_T,
        swirlVelExtL2_coeFn_ae P hα0 hα1 ht₀_le_T] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, swirlVelExt_of_lt (ht_lt_T'.trans hT'_lt),
        swirlVelExt_of_lt ht₀.2]
    rw [eLpNorm_congr_ae hsub_ae]
    have haes : AEStronglyMeasurable (fun x ↦ swirlVel P α (x, t) - swirlVel P α (x, t₀))
        cylDomainMeas :=
      ((contDiff_swirlVel_space α (ht_lt_T'.trans hT'_lt)).continuous.sub
        (contDiff_swirlVel_space α ht₀.2).continuous).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self
    have hbound : eLpNorm (fun x ↦ swirlVel P α (x, t) - swirlVel P α (x, t₀)) 2 cylDomainMeas ≤
        cylDomainMeas univ ^ ((1 : ℝ) / 2) * ENNReal.ofReal η := by
      have h0 := eLpNorm_le_of_ae_bound haes (p := 2) (C := η) ?_
      · simpa [one_div] using h0
      · filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x hx
        have hmem1 : (x, t) ∈ cylinderClosure ×ˢ Icc (-1) T' :=
          ⟨cylinderSet_subset_cylinderClosure hx, ⟨ht_gt_neg1.le, ht_lt_T'.le⟩⟩
        have hmem2 : (x, t₀) ∈ cylinderClosure ×ˢ Icc (-1) T' :=
          ⟨cylinderSet_subset_cylinderClosure hx, ⟨by linarith [ht₀.1], ht₀_lt.le⟩⟩
        have hd_prod : dist (x, t) (x, t₀) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
          exact lt_of_lt_of_le hdist (min_le_left _ _)
        exact (hδ₁ (x, t) hmem1 (x, t₀) hmem2 hd_prod).le
    have hfin : cylDomainMeas univ ^ ((1 : ℝ) / 2) * ENNReal.ofReal η ≠ (∞ : ℝ≥0∞) :=
      ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
        ENNReal.ofReal_ne_top
    calc (eLpNorm (fun x ↦ swirlVel P α (x, t) - swirlVel P α (x, t₀)) 2 cylDomainMeas).toReal
        ≤ (cylDomainMeas univ ^ ((1 : ℝ) / 2) * ENNReal.ofReal η).toReal :=
          ENNReal.toReal_mono hfin hbound
      _ = M * η := by
          rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hη_pos.le]
      _ < ε := by
          dsimp [η]
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith
  have hT_within : ContinuousWithinAt γ (Icc 0 P.T) P.T := by
    have hunion : Icc 0 P.T = Ico 0 P.T ∪ {P.T} := (Ico_union_right P.T_pos.le).symm
    rw [hunion, continuousWithinAt_union]
    refine ⟨?_, continuousWithinAt_singleton⟩
    change Tendsto γ (𝓝[Ico 0 P.T] P.T) (𝓝 (γ P.T))
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hlim := Metric.tendsto_nhdsWithin_nhds.mp
      (tendsto_eLpNorm_two_sub_terminalSwirlVel P hα0 hα1) ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hlim
    refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
    have ht_lt : t < P.T := ht.2
    have ht_le : t ≤ P.T := ht.2.le
    have hT_le : P.T ≤ P.T := le_rfl
    have hγ_t : γ t = swirlVelExtL2 P hα0 hα1 ht_le := by simp [γ, ht_le]
    have hγ_T : γ P.T = swirlVelExtL2 P hα0 hα1 hT_le := by simp [γ]
    rw [hγ_t, hγ_T, dist_eq_norm, Lp.norm_def]
    have hsub_ae : ((swirlVelExtL2 P hα0 hα1 ht_le -
        swirlVelExtL2 P hα0 hα1 hT_le : CylL2) : Vec3 → Vec3) =ᵐ[cylDomainMeas]
        fun x ↦ swirlVel P α (x, t) - terminalSwirlVel P α x := by
      filter_upwards [Lp.coeFn_sub (swirlVelExtL2 P hα0 hα1 ht_le)
        (swirlVelExtL2 P hα0 hα1 hT_le),
        swirlVelExtL2_coeFn_ae P hα0 hα1 ht_le,
        swirlVelExtL2_coeFn_ae P hα0 hα1 hT_le] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, swirlVelExt_of_lt ht_lt, swirlVelExt_at_T]
    rw [eLpNorm_congr_ae hsub_ae]
    simpa [Real.dist_eq] using hδ ht_lt hdist
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · exact hT_within
  · refine (hIco t ⟨ht.1, hlt⟩).mono_of_mem_nhdsWithin ?_
    have heq_inter : Icc 0 P.T ∩ Iio P.T = Ico 0 P.T := by
      ext x
      simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.le⟩, h3⟩⟩
    rw [← heq_inter]
    exact inter_mem_nhdsWithin _ (Iio_mem_nhds hlt)

theorem swirlVelExtL2_mem_H (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ P.T) :
    swirlVelExtL2 P hα0 hα1 htT ∈ HSubmodule := by
  rcases lt_or_eq_of_le htT with hlt | rfl
  · let ψ : scriptV := ⟨fun x ↦ swirlVel P α (x, t), swirlVel_mem_scriptV P α ht0 hlt⟩
    have heq : swirlVelExtL2 P hα0 hα1 htT = toCylL2ₗ ψ := by
      apply Lp.ext
      filter_upwards [swirlVelExtL2_coeFn_ae P hα0 hα1 htT, toCylL2ₗ_coeFn_ae ψ] with x h1 h2
      rw [h1, h2, swirlVelExt_of_lt hlt]
    rw [heq]
    exact Submodule.mem_closure_iff.2 (Submodule.le_topologicalClosure _ ⟨ψ, rfl⟩)
  · let γ : ℝ → CylL2 := fun s ↦ if hs : s ≤ P.T then swirlVelExtL2 P hα0 hα1 hs else 0
    have hcont : ContinuousWithinAt γ (Ioo 0 P.T) P.T :=
      (swirlVelExtL2_continuousOn P hα0 hα1 P.T ⟨P.T_pos.le, le_rfl⟩).mono Ioo_subset_Icc_self
    have hmem_pre : Ioo 0 P.T ⊆ γ ⁻¹' (HSubmodule : Set CylL2) := by
      intro s hs
      change γ s ∈ HSubmodule
      rw [show γ s = swirlVelExtL2 P hα0 hα1 hs.2.le by simp [γ, hs.2.le]]
      let ψ : scriptV := ⟨fun x ↦ swirlVel P α (x, s), swirlVel_mem_scriptV P α hs.1.le hs.2⟩
      have heq : swirlVelExtL2 P hα0 hα1 hs.2.le = toCylL2ₗ ψ := by
        apply Lp.ext
        filter_upwards [swirlVelExtL2_coeFn_ae P hα0 hα1 hs.2.le, toCylL2ₗ_coeFn_ae ψ] with x h1 h2
        rw [h1, h2, swirlVelExt_of_lt hs.2]
      rw [heq]
      exact Submodule.mem_closure_iff.2 (Submodule.le_topologicalClosure _ ⟨ψ, rfl⟩)
    have hcl : P.T ∈ closure (Ioo 0 P.T) := by
      rw [closure_Ioo P.T_pos.ne]
      exact right_mem_Icc.mpr P.T_pos.le
    have himg : γ P.T ∈ closure (HSubmodule : Set CylL2) :=
      closure_mono (Set.image_subset_iff.mpr hmem_pre)
        (hcont.mem_closure hcl fun s hs ↦ Set.mem_image_of_mem γ hs)
    simpa [γ, HSubmodule.isClosed.closure_eq] using himg

/-! ### 3. Energy-space regularity $v \in L^2(0, T; V)$ (`prop:extension`) -/

/-- $V$-valued velocity trajectory $t \mapsto v(\cdot, t) \in V$ on $[0, T)$ (extended by $0$). -/
def swirlVelExtV (P : AnnularBump) (α : ℝ) (t : ℝ) : CylV :=
  if ht : 0 ≤ t ∧ t < P.T then
    ⟨toCylH1ₗ ⟨fun x ↦ swirlVel P α (x, t), swirlVel_mem_scriptV P α ht.1 ht.2⟩,
      Submodule.le_topologicalClosure _ ⟨_, rfl⟩⟩
  else 0

theorem swirlVelExtV_def (P : AnnularBump) (α : ℝ) (t : ℝ) :
    swirlVelExtV P α t =
      if ht : 0 ≤ t ∧ t < P.T then
        ⟨toCylH1ₗ ⟨fun x ↦ swirlVel P α (x, t), swirlVel_mem_scriptV P α ht.1 ht.2⟩,
          Submodule.le_topologicalClosure _ ⟨_, rfl⟩⟩
      else 0 := rfl

theorem swirlVelExtV_coeFn_ae (P : AnnularBump) (α : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (htT : t < P.T) :
    ((h1ToL2 (swirlVelExtV P α t)).1 : Vec3 → Vec3) =ᵐ[cylDomainMeas]
      fun x ↦ swirlVelExt P α (x, t) := by
  let ψ : scriptV := ⟨fun x ↦ swirlVel P α (x, t), swirlVel_mem_scriptV P α ht0 htT⟩
  have hval : h1ToL2 (swirlVelExtV P α t) = ⟨toCylL2ₗ ψ,
      Submodule.mem_closure_iff.2 (Submodule.le_topologicalClosure _ ⟨ψ, rfl⟩)⟩ := by
    apply Subtype.ext
    change cylH1Value (swirlVelExtV P α t).1 = toCylL2ₗ ψ
    have hw : (swirlVelExtV P α t).1 = toCylH1ₗ ψ := by simp [swirlVelExtV, ht0, htT, ψ]
    rw [hw]
    exact cylH1Value_toCylH1ₗ ψ
  rw [hval]
  filter_upwards [toCylL2ₗ_coeFn_ae ψ] with x hx
  rw [hx, swirlVelExt_of_lt htT]

theorem cylH1GradSq_swirlVelExtV (P : AnnularBump) (α : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (htT : t < P.T) :
    cylH1GradSq (swirlVelExtV P α t).1 =
      ∫ x in cylinderSet, velGradNormSq (velGradOfField (fun y ↦ swirlVel P α (y, t)) x) := by
  let ψ : scriptV := ⟨fun x ↦ swirlVel P α (x, t), swirlVel_mem_scriptV P α ht0 htT⟩
  have hw : (swirlVelExtV P α t).1 = toCylH1ₗ ψ := by simp [swirlVelExtV, ht0, htT, ψ]
  rw [hw, cylH1GradSq_eq_integral]
  refine setIntegral_congr_ae measurableSet_cylinderSet ?_
  filter_upwards [(ae_restrict_iff' measurableSet_cylinderSet).mp (weakGrad_toCylH1ₗ_ae ψ)]
    with x hx hx_mem
  rw [hx hx_mem]

private lemma continuousOn_velGradOfField_swirlVel {P : AnnularBump} (α : ℝ) {T' : ℝ}
    (hT' : T' < P.T) (i j : Fin 3) :
    ContinuousOn (fun z : Spacetime3 ↦ velGradOfField (fun y ↦ swirlVel P α (y, z.2)) z.1 i j)
      (univ ×ˢ Iio T') := by
  have hopen : IsOpen (univ ×ˢ Iio T') :=
    (isOpen_univ : IsOpen (univ : Set Vec3)).prod isOpen_Iio
  have hv_cd : ContDiffOn ℝ 1 (fun z : Spacetime3 ↦ swirlVel P α z i) (univ ×ˢ Iio T') :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
      (contDiffOn_swirlVel_spacetime α hT')).of_le (WithTop.coe_le_coe.mpr le_top)
  have hfderiv_s : ContinuousOn
      (fun z : Spacetime3 ↦ fderiv ℝ (fun q : Spacetime3 ↦ swirlVel P α q i) z
        (single j (1 : ℝ), (0 : ℝ)))
      (univ ×ˢ Iio T') :=
    (hv_cd.continuousOn_fderiv_of_isOpen hopen le_rfl).clm_apply
      (continuousOn_const (c := (single j (1 : ℝ), (0 : ℝ))))
  refine hfderiv_s.congr fun z hz ↦ ?_
  rw [velGradOfField_def, gradient]
  have hproj_j : ((toDual ℝ Vec3).symm (fderiv ℝ (fun y ↦ swirlVel P α (y, z.2) i) z.1)) j =
      fderiv ℝ (fun y ↦ swirlVel P α (y, z.2) i) z.1 (single j (1 : ℝ)) := by
    have h1 : ⟪(toDual ℝ Vec3).symm (fderiv ℝ (fun y ↦ swirlVel P α (y, z.2) i) z.1),
        single j (1 : ℝ)⟫_ℝ =
        fderiv ℝ (fun y ↦ swirlVel P α (y, z.2) i) z.1 (single j (1 : ℝ)) := by
      rw [toDual_symm_apply]
    rw [← h1, PiLp.inner_apply, Fin.sum_univ_three]
    fin_cases j <;> simp
  rw [hproj_j]
  have hdiff_q : DifferentiableAt ℝ (fun q : Spacetime3 ↦ swirlVel P α q i) (z.1, z.2) :=
    (hv_cd.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds ⟨mem_univ _, hz.2⟩)
  have hslice : HasFDerivAt (fun y : Vec3 ↦ (y, z.2))
      (ContinuousLinearMap.inl ℝ Vec3 ℝ) z.1 :=
    (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
  have hcomp := hdiff_q.hasFDerivAt.comp z.1 hslice
  exact congrArg (fun L : Vec3 →L[ℝ] ℝ ↦ L (single j (1 : ℝ))) hcomp.fderiv

private lemma continuousWithinAt_swirlVelExtV_Ioo (P : AnnularBump) (α : ℝ) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo 0 P.T) :
    ContinuousWithinAt (swirlVelExtV P α) (Ioo 0 P.T) t₀ := by
  let T' : ℝ := (t₀ + P.T) / 2
  have hT'_lt : T' < P.T := by dsimp [T']; linarith [ht₀.2]
  have ht₀_lt : t₀ < T' := by dsimp [T']; linarith [ht₀.2]
  have hT''_lt : (T' + P.T) / 2 < P.T := by linarith
  have hcd : ContinuousOn (swirlVel P α) (cylinderClosure ×ˢ Icc (-1) T') := by
    intro z hz
    have hz_lt : z.2 < (T' + P.T) / 2 := lt_of_le_of_lt hz.2.2 (by linarith)
    exact ((contDiffOn_swirlVel_spacetime α hT''_lt).continuousOn.continuousAt
      (((isOpen_univ : IsOpen (univ : Set Vec3)).prod isOpen_Iio).mem_nhds
        ⟨mem_univ _, hz_lt⟩)).continuousWithinAt
  have huc_v : UniformContinuousOn (swirlVel P α) (cylinderClosure ×ˢ Icc (-1) T') :=
    (isCompact_cylinderClosure.prod isCompact_Icc).uniformContinuousOn_of_continuous hcd
  have huc_g (i j : Fin 3) :
      UniformContinuousOn
        (fun z : Spacetime3 ↦ velGradOfField (fun y ↦ swirlVel P α (y, z.2)) z.1 i j)
        (cylinderClosure ×ˢ Icc (-1) T') :=
    (isCompact_cylinderClosure.prod isCompact_Icc).uniformContinuousOn_of_continuous
      ((continuousOn_velGradOfField_swirlVel α hT''_lt i j).mono
        fun _ hz ↦ ⟨mem_univ _, lt_of_le_of_lt hz.2.2 (by linarith)⟩)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let Vvol : ℝ := (cylDomainMeas univ).toReal
  have hVvol : 0 ≤ Vvol := ENNReal.toReal_nonneg
  let η : ℝ := ε / (Real.sqrt (10 * Vvol) + 1)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  obtain ⟨δv, hδv_pos, hδv⟩ := Metric.uniformContinuousOn_iff.mp huc_v η hη_pos
  have hδg_ex (i j : Fin 3) : ∃ δ > 0, ∀ z₁ ∈ cylinderClosure ×ˢ Icc (-1) T',
      ∀ z₂ ∈ cylinderClosure ×ˢ Icc (-1) T', dist z₁ z₂ < δ →
        dist (velGradOfField (fun y ↦ swirlVel P α (y, z₁.2)) z₁.1 i j)
          (velGradOfField (fun y ↦ swirlVel P α (y, z₂.2)) z₂.1 i j) < η :=
    Metric.uniformContinuousOn_iff.mp (huc_g i j) η hη_pos
  choose δg hδg_pos hδg using hδg_ex
  let δg_min : ℝ := Finset.univ.inf' Finset.univ_nonempty fun p : Fin 3 × Fin 3 ↦ δg p.1 p.2
  have hδg_min_pos : 0 < δg_min :=
    (Finset.lt_inf'_iff _).mpr fun p _ ↦ hδg_pos p.1 p.2
  let δ : ℝ := min δv (min δg_min (min 1 (T' - t₀)))
  have hδ_pos : 0 < δ := lt_min hδv_pos (lt_min hδg_min_pos (lt_min zero_lt_one (by linarith)))
  refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
  have ht_lt_T' : t < T' := by
    have h1 : |t - t₀| < T' - t₀ :=
      lt_of_lt_of_le hdist ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith [(abs_lt.mp h1).2]
  have ht_gt_neg1 : -1 < t := by
    have h1 : |t - t₀| < 1 :=
      lt_of_lt_of_le hdist ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith [(abs_lt.mp h1).1, ht₀.1]
  have ht_lt_T : t < P.T := ht_lt_T'.trans hT'_lt
  rw [dist_eq_norm]
  let ψt : scriptV := ⟨fun x ↦ swirlVel P α (x, t), swirlVel_mem_scriptV P α ht.1.le ht_lt_T⟩
  let ψt₀ : scriptV := ⟨fun x ↦ swirlVel P α (x, t₀), swirlVel_mem_scriptV P α ht₀.1.le ht₀.2⟩
  have hw_sub : (swirlVelExtV P α t - swirlVelExtV P α t₀).1 = toCylH1ₗ (ψt - ψt₀) := by
    change (swirlVelExtV P α t).1 - (swirlVelExtV P α t₀).1 = _
    rw [map_sub]
    have hvt : (swirlVelExtV P α t).1 = toCylH1ₗ ψt := by simp [swirlVelExtV, ht.1.le, ht_lt_T, ψt]
    have hvt₀ : (swirlVelExtV P α t₀).1 = toCylH1ₗ ψt₀ := by
      simp [swirlVelExtV, ht₀.1.le, ht₀.2, ψt₀]
    rw [hvt, hvt₀]
  have hnorm_sq : ‖swirlVelExtV P α t - swirlVelExtV P α t₀‖ ^ 2 =
      ‖toCylL2ₗ (ψt - ψt₀)‖ ^ 2 +
        ∫ x in cylinderSet,
          velGradNormSq (velGradOfField ((ψt - ψt₀ : scriptV) : Vec3 → Vec3) x) := by
    change ‖(swirlVelExtV P α t - swirlVelExtV P α t₀).1‖ ^ 2 = _
    rw [hw_sub, norm_sq_eq_norm_cylH1Value_sq_add_cylH1GradSq, cylH1Value_toCylH1ₗ,
      cylH1GradSq_eq_integral]
    congr 1
    refine setIntegral_congr_ae measurableSet_cylinderSet ?_
    filter_upwards [(ae_restrict_iff' measurableSet_cylinderSet).mp
      (weakGrad_toCylH1ₗ_ae (ψt - ψt₀))] with x hx hx_mem
    rw [hx hx_mem]
  have hL2_sq : ‖toCylL2ₗ (ψt - ψt₀)‖ ^ 2 ≤ η ^ 2 * Vvol := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae_eq : ∀ᵐ x ∂cylDomainMeas,
        ⟪(toCylL2ₗ (ψt - ψt₀) : Vec3 → Vec3) x, (toCylL2ₗ (ψt - ψt₀) : Vec3 → Vec3) x⟫_ℝ =
          ‖swirlVel P α (x, t) - swirlVel P α (x, t₀)‖ ^ 2 := by
      filter_upwards [toCylL2ₗ_coeFn_ae (ψt - ψt₀)] with x hx
      rw [hx, real_inner_self_eq_norm_sq]
      rfl
    rw [integral_congr_ae hae_eq]
    have hint_lhs : Integrable (fun x ↦ ‖swirlVel P α (x, t) - swirlVel P α (x, t₀)‖ ^ 2)
        cylDomainMeas := by
      refine ((scriptV_memLp (ψt - ψt₀)).integrable_norm_pow two_ne_zero).congr ?_
      filter_upwards with _
      rfl
    have hle_pt : ∀ᵐ x ∂cylDomainMeas,
        ‖swirlVel P α (x, t) - swirlVel P α (x, t₀)‖ ^ 2 ≤ η ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_cylinderSet] with x hx
      have hmem1 : (x, t) ∈ cylinderClosure ×ˢ Icc (-1) T' :=
        ⟨cylinderSet_subset_cylinderClosure hx, ⟨ht_gt_neg1.le, ht_lt_T'.le⟩⟩
      have hmem2 : (x, t₀) ∈ cylinderClosure ×ˢ Icc (-1) T' :=
        ⟨cylinderSet_subset_cylinderClosure hx, ⟨by linarith [ht₀.1], ht₀_lt.le⟩⟩
      have hd_prod : dist (x, t) (x, t₀) < δv := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact lt_of_lt_of_le hdist (min_le_left _ _)
      have h1 : ‖swirlVel P α (x, t) - swirlVel P α (x, t₀)‖ ≤ η := by
        simpa [dist_eq_norm] using (hδv (x, t) hmem1 (x, t₀) hmem2 hd_prod).le
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc ∫ x, ‖swirlVel P α (x, t) - swirlVel P α (x, t₀)‖ ^ 2 ∂cylDomainMeas
        ≤ ∫ _, η ^ 2 ∂cylDomainMeas := integral_mono_ae hint_lhs (integrable_const _) hle_pt
      _ = η ^ 2 * Vvol := by rw [integral_const, smul_eq_mul, mul_comm]; rfl
  have hgrad_sq :
      ∫ x in cylinderSet,
        velGradNormSq (velGradOfField ((ψt - ψt₀ : scriptV) : Vec3 → Vec3) x) ≤
        9 * η ^ 2 * Vvol := by
    have hdiff_cd : ContDiffOn ℝ 1 ((ψt - ψt₀ : scriptV) : Vec3 → Vec3) univ :=
      (((contDiff_swirlVel_space α ht_lt_T).sub
        (contDiff_swirlVel_space α ht₀.2)).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
    have hcd_gnorm := (continuousOn_velGradNorm_of_contDiffOn isOpen_univ hdiff_cd).pow 2
    have hint_g : Integrable
        (fun x ↦ velGradNormSq (velGradOfField ((ψt - ψt₀ : scriptV) : Vec3 → Vec3) x))
        cylDomainMeas := by
      have hgn : IntegrableOn
          (fun x ↦ velGradNorm (velGradOfField ((ψt - ψt₀ : scriptV) : Vec3 → Vec3) x) ^ 2)
          cylinderSet volume :=
        integrableOn_cyl_of_continuousOn (subset_univ _) hcd_gnorm
      have hgn' : IntegrableOn
          (fun x ↦ velGradNormSq (velGradOfField ((ψt - ψt₀ : scriptV) : Vec3 → Vec3) x))
          cylinderSet volume := by
        simpa only [velGradNorm_sq] using hgn
      exact hgn'
    have hle_pt : ∀ x ∈ cylinderSet,
        velGradNormSq (velGradOfField ((ψt - ψt₀ : scriptV) : Vec3 → Vec3) x) ≤ 9 * η ^ 2 := by
      intro x hx
      have hmem1 : (x, t) ∈ cylinderClosure ×ˢ Icc (-1) T' :=
        ⟨cylinderSet_subset_cylinderClosure hx, ⟨ht_gt_neg1.le, ht_lt_T'.le⟩⟩
      have hmem2 : (x, t₀) ∈ cylinderClosure ×ˢ Icc (-1) T' :=
        ⟨cylinderSet_subset_cylinderClosure hx, ⟨by linarith [ht₀.1], ht₀_lt.le⟩⟩
      have hd_prod (i j : Fin 3) : dist (x, t) (x, t₀) < δg i j := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact lt_of_lt_of_le hdist ((min_le_right _ _).trans ((min_le_left _ _).trans
          (Finset.inf'_le (f := fun p : Fin 3 × Fin 3 ↦ δg p.1 p.2) (Finset.mem_univ (i, j)))))
      have hentry (i j : Fin 3) :
          velGradOfField ((ψt - ψt₀ : scriptV) : Vec3 → Vec3) x i j ^ 2 ≤ η ^ 2 := by
        have heq_sub : velGradOfField ((ψt - ψt₀ : scriptV) : Vec3 → Vec3) x i j =
            velGradOfField (fun y ↦ swirlVel P α (y, t)) x i j -
              velGradOfField (fun y ↦ swirlVel P α (y, t₀)) x i j := by
          rw [velGradOfField_def, velGradOfField_def, velGradOfField_def]
          have hf_eq : (fun y : Vec3 ↦ ((ψt - ψt₀ : scriptV) : Vec3 → Vec3) y i) =
              (fun y : Vec3 ↦ swirlVel P α (y, t) i) - (fun y : Vec3 ↦ swirlVel P α (y, t₀) i) :=
            rfl
          have hd1 : DifferentiableAt ℝ (fun y : Vec3 ↦ swirlVel P α (y, t) i) x :=
            ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x
              ((contDiff_swirlVel_space α ht_lt_T).differentiable (by simp)).differentiableAt)
          have hd2 : DifferentiableAt ℝ (fun y : Vec3 ↦ swirlVel P α (y, t₀) i) x :=
            ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x
              ((contDiff_swirlVel_space α ht₀.2).differentiable (by simp)).differentiableAt)
          rw [hf_eq, gradient, fderiv_sub hd1 hd2, map_sub]
          rfl
        have habs : |velGradOfField ((ψt - ψt₀ : scriptV) : Vec3 → Vec3) x i j| ≤ η := by
          rw [heq_sub, ← Real.dist_eq]
          exact (hδg i j (x, t) hmem1 (x, t₀) hmem2 (hd_prod i j)).le
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [velGradNormSq_apply, Fin.sum_univ_three]
      simp_rw [Fin.sum_univ_three]
      have h00 := hentry 0 0; have h01 := hentry 0 1; have h02 := hentry 0 2
      have h10 := hentry 1 0; have h11 := hentry 1 1; have h12 := hentry 1 2
      have h20 := hentry 2 0; have h21 := hentry 2 1; have h22 := hentry 2 2
      linarith
    have hint_rhs : IntegrableOn (fun _ : Vec3 ↦ 9 * η ^ 2) cylinderSet volume :=
      integrableOn_const (hs := by
        rw [← Measure.restrict_apply_univ]
        exact measure_ne_top cylDomainMeas univ)
    calc ∫ x in cylinderSet,
          velGradNormSq (velGradOfField ((ψt - ψt₀ : scriptV) : Vec3 → Vec3) x)
        ≤ ∫ _ : Vec3 in cylinderSet, (9 * η ^ 2) :=
          setIntegral_mono_on hint_g hint_rhs measurableSet_cylinderSet hle_pt
      _ = 9 * η ^ 2 * Vvol := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
          dsimp [Measure.real, Vvol]
          rw [cylDomainMeas_def, Measure.restrict_apply_univ]
  have htot_sq : ‖swirlVelExtV P α t - swirlVelExtV P α t₀‖ ^ 2 < ε ^ 2 := by
    have hle_sum : ‖swirlVelExtV P α t - swirlVelExtV P α t₀‖ ^ 2 ≤ η ^ 2 * (10 * Vvol) := by
      linarith
    have hsq_eq : η ^ 2 * (10 * Vvol) = (η * Real.sqrt (10 * Vvol)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hlt_eps : η * Real.sqrt (10 * Vvol) < ε := by
      dsimp [η]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [Real.sqrt_nonneg (10 * Vvol)]
    calc ‖swirlVelExtV P α t - swirlVelExtV P α t₀‖ ^ 2
        ≤ (η * Real.sqrt (10 * Vvol)) ^ 2 := by linarith
      _ < ε ^ 2 := pow_lt_pow_left₀ hlt_eps (by positivity) two_ne_zero
  nlinarith [norm_nonneg (swirlVelExtV P α t - swirlVelExtV P α t₀)]

theorem swirlVelExtV_aestronglyMeasurable (P : AnnularBump) (α : ℝ) :
    AEStronglyMeasurable (swirlVelExtV P α) (timeIntervalMeas P.T) := by
  have : SecondCountableTopologyEither ℝ CylV := ⟨Or.inl inferInstance⟩
  have hcont : ContinuousOn (swirlVelExtV P α) (Ioo 0 P.T) :=
    fun _ ht₀ ↦ continuousWithinAt_swirlVelExtV_Ioo P α ht₀
  exact hcont.aestronglyMeasurable measurableSet_Ioo

/-- Energy-space membership $v \in L^2(0, T; V)$ (`prop:extension`). -/
theorem swirlVelExtV_integrable_norm_sq (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Integrable (fun t ↦ ‖swirlVelExtV P α t‖ ^ 2) (timeIntervalMeas P.T) := by
  obtain ⟨C₁, hC₁, hL2⟩ := velocity_eLpNorm_two_uniform P hα0 hα1
  obtain ⟨C₂, hC₂, hGrad⟩ := enstrophy_upper P hα0 hα1
  have haes : AEStronglyMeasurable (fun t ↦ ‖swirlVelExtV P α t‖ ^ 2) (timeIntervalMeas P.T) :=
    (continuous_norm.pow 2).comp_aestronglyMeasurable (swirlVelExtV_aestronglyMeasurable P α)
  have hint_dom : IntegrableOn (fun t : ℝ ↦ C₁ ^ 2 + C₂ * (P.T - t) ^ (α - 1))
      (Ioo 0 P.T) volume :=
    (integrableOn_const (C := C₁ ^ 2) (hs := measure_Ioo_lt_top.ne)).add
      (((integrableOn_sub_rpow_Ioo_iff P.T_pos).mpr (by linarith)).const_mul C₂)
  refine hint_dom.mono' haes (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hnorm_sq : ‖swirlVelExtV P α t‖ ^ 2 =
      (eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal 2) cylDomainMeas).toReal ^ 2 +
        ∫ x in cylinderSet, velGradNormSq (velGradOfField (fun y ↦ swirlVel P α (y, t)) x) := by
    let ψ : scriptV := ⟨fun x ↦ swirlVel P α (x, t), swirlVel_mem_scriptV P α ht.1.le ht.2⟩
    have hw : (swirlVelExtV P α t).1 = toCylH1ₗ ψ := by simp [swirlVelExtV, ht.1.le, ht.2, ψ]
    change ‖(swirlVelExtV P α t).1‖ ^ 2 = _
    rw [hw, norm_sq_eq_norm_cylH1Value_sq_add_cylH1GradSq, cylH1Value_toCylH1ₗ,
      Lp.norm_def, eLpNorm_congr_ae (toCylL2ₗ_coeFn_ae ψ), ENNReal.ofReal_ofNat]
    congr 1
    rw [cylH1GradSq_eq_integral]
    refine setIntegral_congr_ae measurableSet_cylinderSet ?_
    filter_upwards [(ae_restrict_iff' measurableSet_cylinderSet).mp (weakGrad_toCylH1ₗ_ae ψ)]
      with x hx hx_mem
    rw [hx hx_mem]
  have h1 : (eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal 2) cylDomainMeas).toReal ^ 2 ≤
      C₁ ^ 2 :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg (hL2 t ⟨ht.1.le, ht.2⟩) 2
  have h2 := hGrad t ⟨ht.1.le, ht.2⟩
  linarith

theorem swirlVelExtV_integrable_gradSq (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Integrable (fun t ↦ cylH1GradSq (swirlVelExtV P α t).1) (timeIntervalMeas P.T) := by
  have hcont : Continuous (fun w : CylV ↦ cylH1GradSq w.1) := by
    have heq : (fun w : CylV ↦ cylH1GradSq w.1) = fun w : CylV ↦ ‖w‖ ^ 2 - ‖h1ToL2 w‖ ^ 2 := by
      ext w
      change cylH1GradSq w.1 = ‖w.1‖ ^ 2 - ‖cylH1Value w.1‖ ^ 2
      linarith [norm_sq_eq_norm_cylH1Value_sq_add_cylH1GradSq w.1]
    rw [heq]
    exact (continuous_norm.pow 2).sub ((continuous_norm.comp h1ToL2.continuous).pow 2)
  refine (swirlVelExtV_integrable_norm_sq P hα0 hα1).mono'
    (hcont.comp_aestronglyMeasurable (swirlVelExtV_aestronglyMeasurable P α))
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (cylH1GradSq_nonneg _)]
  have hsq : ‖(swirlVelExtV P α t).1‖ ^ 2 =
      ‖cylH1Value (swirlVelExtV P α t).1‖ ^ 2 + cylH1GradSq (swirlVelExtV P α t).1 :=
    norm_sq_eq_norm_cylH1Value_sq_add_cylH1GradSq _
  change cylH1GradSq (swirlVelExtV P α t).1 ≤ ‖(swirlVelExtV P α t).1‖ ^ 2
  linarith [sq_nonneg ‖cylH1Value (swirlVelExtV P α t).1‖]

/-! ### 4. Energy equality on $[0, T]$ (`\eqref{eq:energy-equality}`) -/

lemma integral_norm_mul_norm_le_eLpNorm_two {F G : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup G] {μ : Measure Vec3} {f : Vec3 → F} {g : Vec3 → G}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  let A : ℝ := (eLpNorm f 2 μ).toReal
  let B : ℝ := (eLpNorm g 2 μ).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hf_sq : ∫ x, ‖f x‖ ^ 2 ∂μ = A ^ 2 := by
    have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero (by simp)
      hf.aestronglyMeasurable
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h1
    have h2 : (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow two_ne_zero)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
    dsimp [A]
    rw [h1, h2, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
      ← Real.rpow_natCast (_ ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul
      (integral_nonneg fun _ ↦ sq_nonneg _)]
    norm_num
  have hg_sq : ∫ x, ‖g x‖ ^ 2 ∂μ = B ^ 2 := by
    have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero (by simp)
      hg.aestronglyMeasurable
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h1
    have h2 : (∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hg.integrable_norm_pow two_ne_zero)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
    dsimp [B]
    rw [h1, h2, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
      ← Real.rpow_natCast (_ ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul
      (integral_nonneg fun _ ↦ sq_nonneg _)]
    norm_num
  have hint_fg : Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μ := by
    refine ((hf.integrable_norm_pow two_ne_zero).add
      (hg.integrable_norm_pow two_ne_zero)).mono'
      (hf.aestronglyMeasurable.norm.mul hg.aestronglyMeasurable.norm)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    change ‖‖f x‖ * ‖g x‖‖ ≤ ‖f x‖ ^ 2 + ‖g x‖ ^ 2
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]
  change ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ A * B
  rcases eq_or_lt_of_le hA with hA0 | hA_pos
  · have hzero : ∫ x, ‖f x‖ ^ 2 ∂μ = 0 := by rw [hf_sq, ← hA0]; ring
    have hae0 : (fun x ↦ ‖f x‖ ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (hf.integrable_norm_pow two_ne_zero)).mp hzero
    have hfg0 : ∫ x, ‖f x‖ * ‖g x‖ ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae0] with x hx
      have hfx : ‖f x‖ = 0 := sq_eq_zero_iff.mp hx
      simp [hfx]
    rw [hfg0, ← hA0, zero_mul]
  · rcases eq_or_lt_of_le hB with hB0 | hB_pos
    · have hzero : ∫ x, ‖g x‖ ^ 2 ∂μ = 0 := by rw [hg_sq, ← hB0]; ring
      have hae0 : (fun x ↦ ‖g x‖ ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
          (hg.integrable_norm_pow two_ne_zero)).mp hzero
      have hfg0 : ∫ x, ‖f x‖ * ‖g x‖ ∂μ = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae0] with x hx
        have hgx : ‖g x‖ = 0 := sq_eq_zero_iff.mp hx
        simp [hgx]
      rw [hfg0, ← hB0, mul_zero]
    · have hnonneg : 0 ≤ ∫ x, (B ^ 2 * ‖f x‖ ^ 2 + A ^ 2 * ‖g x‖ ^ 2 -
          2 * A * B * (‖f x‖ * ‖g x‖)) ∂μ := by
        refine integral_nonneg fun x ↦ ?_
        change 0 ≤ B ^ 2 * ‖f x‖ ^ 2 + A ^ 2 * ‖g x‖ ^ 2 - 2 * A * B * (‖f x‖ * ‖g x‖)
        have hsq : (0 : ℝ) ≤ (B * ‖f x‖ - A * ‖g x‖) ^ 2 := sq_nonneg _
        linarith
      have hlin : ∫ x, (B ^ 2 * ‖f x‖ ^ 2 + A ^ 2 * ‖g x‖ ^ 2 -
          2 * A * B * (‖f x‖ * ‖g x‖)) ∂μ =
          B ^ 2 * A ^ 2 + A ^ 2 * B ^ 2 - 2 * A * B * ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
        have h1 : Integrable (fun x ↦ B ^ 2 * ‖f x‖ ^ 2) μ :=
          (hf.integrable_norm_pow two_ne_zero).const_mul (B ^ 2)
        have h2 : Integrable (fun x ↦ A ^ 2 * ‖g x‖ ^ 2) μ :=
          (hg.integrable_norm_pow two_ne_zero).const_mul (A ^ 2)
        have h3 : Integrable (fun x ↦ 2 * A * B * (‖f x‖ * ‖g x‖)) μ :=
          hint_fg.const_mul (2 * A * B)
        rw [integral_sub (f := fun x ↦ B ^ 2 * ‖f x‖ ^ 2 + A ^ 2 * ‖g x‖ ^ 2)
          (g := fun x ↦ 2 * A * B * (‖f x‖ * ‖g x‖)) (h1.add h2) h3,
          integral_add (f := fun x ↦ B ^ 2 * ‖f x‖ ^ 2) (g := fun x ↦ A ^ 2 * ‖g x‖ ^ 2) h1 h2,
          integral_const_mul, integral_const_mul, integral_const_mul, hf_sq, hg_sq]
      rw [hlin] at hnonneg
      nlinarith [mul_pos hA_pos hB_pos]

lemma integrable_force_inner_swirlVelExt (P : AnnularBump) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    Integrable (fun z : Spacetime3 ↦ ⟪swirlForce P α z, swirlVelExt P α z⟫_ℝ)
      (cylDomainMeas.prod (timeIntervalMeas P.T)) := by
  obtain ⟨C₁, hC₁, hL2⟩ := velocity_eLpNorm_two_uniform P hα0 hα1
  have hf_unpack := memMixedLp_cyl_mp
    (by simp [ENNReal.ofReal_one]) (by simp [ENNReal.ofReal_one])
    (force_memMixedLp_one_two P hα0 hα1)
  have haes_f : AEStronglyMeasurable (swirlForce P α)
      (cylDomainMeas.prod (timeIntervalMeas P.T)) :=
    hf_unpack.1
  have haes_v : AEStronglyMeasurable (swirlVelExt P α)
      (cylDomainMeas.prod (timeIntervalMeas P.T)) := by
    refine (aestronglyMeasurable_swirlVel P α).congr ?_
    have hae_prod : ∀ᵐ z ∂(cylDomainMeas.prod (timeIntervalMeas P.T)), z.2 < P.T :=
      (Measure.quasiMeasurePreserving_snd (μ := cylDomainMeas)
        (ν := timeIntervalMeas P.T)).ae ((ae_restrict_mem measurableSet_Ioo).mono fun _ ht ↦ ht.2)
    filter_upwards [hae_prod] with z hz
    exact (swirlVelExt_of_lt hz).symm
  have haes_inner : AEStronglyMeasurable
      (fun z : Spacetime3 ↦ ⟪swirlForce P α z, swirlVelExt P α z⟫_ℝ)
      (cylDomainMeas.prod (timeIntervalMeas P.T)) :=
    haes_f.inner haes_v
  have haes_swap : AEStronglyMeasurable
      (fun p : ℝ × Vec3 ↦ ⟪swirlForce P α (p.2, p.1), swirlVelExt P α (p.2, p.1)⟫_ℝ)
      ((timeIntervalMeas P.T).prod cylDomainMeas) :=
    haes_inner.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
  have hint_swap : Integrable
      (fun p : ℝ × Vec3 ↦ ⟪swirlForce P α (p.2, p.1), swirlVelExt P α (p.2, p.1)⟫_ℝ)
      ((timeIntervalMeas P.T).prod cylDomainMeas) := by
    rw [integrable_prod_iff haes_swap]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, hf_unpack.2.1]
        with t ht hft_slice
      have hvt_slice : MemLp (fun x ↦ swirlVelExt P α (x, t)) 2 cylDomainMeas :=
        swirlVelExt_memLp_slice P hα0 hα1 ht.2.le
      have hft_2 : MemLp (fun x ↦ swirlForce P α (x, t)) 2 cylDomainMeas := by
        simpa [ENNReal.ofReal_ofNat] using hft_slice
      refine ((hft_2.integrable_norm_pow two_ne_zero).add
        (hvt_slice.integrable_norm_pow two_ne_zero)).mono'
        (hft_2.aestronglyMeasurable.inner hvt_slice.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      change ‖⟪swirlForce P α (x, t), swirlVelExt P α (x, t)⟫_ℝ‖ ≤
        ‖swirlForce P α (x, t)‖ ^ 2 + ‖swirlVelExt P α (x, t)‖ ^ 2
      rw [Real.norm_eq_abs]
      calc |⟪swirlForce P α (x, t), swirlVelExt P α (x, t)⟫_ℝ|
          ≤ ‖swirlForce P α (x, t)‖ * ‖swirlVelExt P α (x, t)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖swirlForce P α (x, t)‖ ^ 2 + ‖swirlVelExt P α (x, t)‖ ^ 2 := by
            nlinarith [sq_nonneg (‖swirlForce P α (x, t)‖ - ‖swirlVelExt P α (x, t)‖)]
    · have hf_t := hf_unpack.2.2
      have hf_t_int : Integrable
          (fun t ↦ (eLpNorm (fun x ↦ swirlForce P α (x, t)) 2 cylDomainMeas).toReal)
          (timeIntervalMeas P.T) := by
        rw [← memLp_one_iff_integrable]
        simpa [ENNReal.ofReal_one, ENNReal.ofReal_ofNat] using hf_t
      have haes_int : AEStronglyMeasurable
          (fun t ↦ ∫ x in cylinderSet, ‖⟪swirlForce P α (x, t), swirlVelExt P α (x, t)⟫_ℝ‖)
          (timeIntervalMeas P.T) :=
        haes_swap.norm.integral_prod_right'
      refine (hf_t_int.mul_const C₁).mono' haes_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hf_unpack.2.1]
        with t ht hft_slice
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hvt_slice : MemLp (fun x ↦ swirlVelExt P α (x, t)) 2 cylDomainMeas :=
        swirlVelExt_memLp_slice P hα0 hα1 ht.2.le
      have hft_2 : MemLp (fun x ↦ swirlForce P α (x, t)) 2 cylDomainMeas := by
        simpa [ENNReal.ofReal_ofNat] using hft_slice
      have hle_norm : ∫ x in cylinderSet, ‖⟪swirlForce P α (x, t), swirlVelExt P α (x, t)⟫_ℝ‖ ≤
          ∫ x in cylinderSet, ‖swirlForce P α (x, t)‖ * ‖swirlVelExt P α (x, t)‖ := by
        refine integral_mono_ae
          (((hft_2.integrable_norm_pow two_ne_zero).add
            (hvt_slice.integrable_norm_pow two_ne_zero)).mono'
            (hft_2.aestronglyMeasurable.inner hvt_slice.aestronglyMeasurable).norm
            (Filter.Eventually.of_forall fun x ↦ by
              change ‖‖⟪swirlForce P α (x, t), swirlVelExt P α (x, t)⟫_ℝ‖‖ ≤
                ‖swirlForce P α (x, t)‖ ^ 2 + ‖swirlVelExt P α (x, t)‖ ^ 2
              rw [norm_norm]
              calc ‖⟪swirlForce P α (x, t), swirlVelExt P α (x, t)⟫_ℝ‖
                  ≤ ‖swirlForce P α (x, t)‖ * ‖swirlVelExt P α (x, t)‖ :=
                    abs_real_inner_le_norm _ _
                _ ≤ ‖swirlForce P α (x, t)‖ ^ 2 + ‖swirlVelExt P α (x, t)‖ ^ 2 := by
                    nlinarith [sq_nonneg (‖swirlForce P α (x, t)‖ - ‖swirlVelExt P α (x, t)‖)]))
          (((hft_2.integrable_norm_pow two_ne_zero).add
            (hvt_slice.integrable_norm_pow two_ne_zero)).mono'
            (hft_2.aestronglyMeasurable.norm.mul hvt_slice.aestronglyMeasurable.norm)
            (Filter.Eventually.of_forall fun x ↦ by
              change ‖‖swirlForce P α (x, t)‖ * ‖swirlVelExt P α (x, t)‖‖ ≤
                ‖swirlForce P α (x, t)‖ ^ 2 + ‖swirlVelExt P α (x, t)‖ ^ 2
              rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
              nlinarith [sq_nonneg (‖swirlForce P α (x, t)‖ - ‖swirlVelExt P α (x, t)‖)]))
          (Filter.Eventually.of_forall fun x ↦ abs_real_inner_le_norm _ _)
      have hcs := integral_norm_mul_norm_le_eLpNorm_two hft_2 hvt_slice
      have hv_bdd : (eLpNorm (fun x ↦ swirlVelExt P α (x, t)) 2 cylDomainMeas).toReal ≤ C₁ := by
        have heq_v : (fun x ↦ swirlVelExt P α (x, t)) = fun x ↦ swirlVel P α (x, t) :=
          funext fun _ ↦ swirlVelExt_of_lt ht.2
        rw [heq_v]
        simpa using hL2 t ⟨ht.1.le, ht.2⟩
      calc ∫ x in cylinderSet, ‖⟪swirlForce P α (x, t), swirlVelExt P α (x, t)⟫_ℝ‖
          ≤ ∫ x in cylinderSet, ‖swirlForce P α (x, t)‖ * ‖swirlVelExt P α (x, t)‖ := hle_norm
        _ ≤ (eLpNorm (fun x ↦ swirlForce P α (x, t)) 2 cylDomainMeas).toReal *
              (eLpNorm (fun x ↦ swirlVelExt P α (x, t)) 2 cylDomainMeas).toReal := hcs
        _ ≤ (eLpNorm (fun x ↦ swirlForce P α (x, t)) 2 cylDomainMeas).toReal * C₁ :=
              mul_le_mul_of_nonneg_left hv_bdd ENNReal.toReal_nonneg
  have hmp : MeasurePreserving (MeasurableEquiv.prodComm : Spacetime3 ≃ᵐ ℝ × Vec3)
      (cylDomainMeas.prod (timeIntervalMeas P.T))
      ((timeIntervalMeas P.T).prod cylDomainMeas) :=
    Measure.measurePreserving_swap
  exact (hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hint_swap

private lemma integrable_force_inner_swirlVelExt_t (P : AnnularBump) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    Integrable
      (fun t ↦ ∫ x in cylinderSet, ⟪swirlForce P α (x, t), swirlVelExt P α (x, t)⟫_ℝ)
      (timeIntervalMeas P.T) := by
  have hmp : MeasurePreserving (MeasurableEquiv.prodComm : Spacetime3 ≃ᵐ ℝ × Vec3)
      (cylDomainMeas.prod (timeIntervalMeas P.T))
      ((timeIntervalMeas P.T).prod cylDomainMeas) :=
    Measure.measurePreserving_swap
  have hint_swap : Integrable
      (fun p : ℝ × Vec3 ↦ ⟪swirlForce P α (p.2, p.1), swirlVelExt P α (p.2, p.1)⟫_ℝ)
      ((timeIntervalMeas P.T).prod cylDomainMeas) :=
    (hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mp
      (integrable_force_inner_swirlVelExt P hα0 hα1)
  exact hint_swap.integral_prod_left

/-- Exact energy equality `\eqref{eq:energy-equality}` on $[0, T]$ (`prop:extension`):
for every $t \in [0, T]$,
$\frac{1}{2}\|v(t)\|_{L^2(D)}^2 + \int_0^t \|\nabla v(s)\|_{L^2(D)}^2\,ds =
\frac{1}{2}\|v_0\|_{L^2(D)}^2 + \int_0^t \int_D f \cdot v\,dx\,ds$. -/
theorem swirlVelExt_energy_equality (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ P.T) :
    (1 / 2 : ℝ) * (∫ x in cylinderSet, ‖swirlVelExt P α (x, t)‖ ^ 2) +
      (∫ s in Ioo 0 t, cylH1GradSq (swirlVelExtV P α s).1) =
    (1 / 2 : ℝ) * (∫ x in cylinderSet, ‖swirlVel0 P α x‖ ^ 2) +
      (∫ s in Ioo 0 t, ∫ x in cylinderSet, ⟪swirlForce P α (x, s), swirlVelExt P α (x, s)⟫_ℝ) := by
  have h_Ico : ∀ t₁ ∈ Ico 0 P.T,
      (1 / 2 : ℝ) * (∫ x in cylinderSet, ‖swirlVelExt P α (x, t₁)‖ ^ 2) +
        (∫ s in Ioo 0 t₁, cylH1GradSq (swirlVelExtV P α s).1) =
      (1 / 2 : ℝ) * (∫ x in cylinderSet, ‖swirlVel0 P α x‖ ^ 2) +
        (∫ s in Ioo 0 t₁, ∫ x in cylinderSet,
          ⟪swirlForce P α (x, s), swirlVelExt P α (x, s)⟫_ℝ) := by
    intro t₁ ht₁
    let T' : ℝ := (t₁ + P.T) / 2
    have hT'_lt : T' < P.T := by dsimp [T']; linarith [ht₁.2]
    have ht₁_lt : t₁ < T' := by dsimp [T']; linarith [ht₁.2]
    have hT''_lt : (T' + P.T) / 2 < P.T := by linarith
    let E : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ∫ x in cylinderSet, ‖swirlVel P α (x, s)‖ ^ 2
    let dE : ℝ → ℝ := fun s ↦
      ∫ x in cylinderSet, ⟪deriv (fun τ ↦ swirlVel P α (x, τ)) s, swirlVel P α (x, s)⟫_ℝ
    have hv_cd : ContDiffOn ℝ 1 (swirlVel P α) (univ ×ˢ Iio ((T' + P.T) / 2)) :=
      (contDiffOn_swirlVel_spacetime α hT''_lt).of_le (WithTop.coe_le_coe.mpr le_top)
    have hopen : IsOpen (univ ×ˢ Iio ((T' + P.T) / 2)) :=
      (isOpen_univ : IsOpen (univ : Set Vec3)).prod isOpen_Iio
    have hdt_cont : ContinuousOn
        (fun z : Spacetime3 ↦ deriv (fun τ ↦ swirlVel P α (z.1, τ)) z.2)
        (univ ×ˢ Iio ((T' + P.T) / 2)) := by
      have hfd := (hv_cd.continuousOn_fderiv_of_isOpen hopen le_rfl).clm_apply
        (continuousOn_const (c := ((0 : Vec3), (1 : ℝ))))
      refine hfd.congr fun z hz ↦ ?_
      have hdiff_q : DifferentiableAt ℝ (swirlVel P α) (z.1, z.2) :=
        (hv_cd.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds ⟨mem_univ _, hz.2⟩)
      have hline : HasDerivAt (fun τ : ℝ ↦ (z.1, τ)) ((0 : Vec3), (1 : ℝ)) z.2 :=
        (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
      exact (hdiff_q.hasFDerivAt.comp_hasDerivAt z.2 hline).deriv
    have hderiv_E : ∀ s ∈ uIcc 0 t₁, HasDerivAt E (dE s) s := by
      intro s hs
      rw [uIcc_of_le ht₁.1] at hs
      have hs_lt : s < T' := lt_of_le_of_lt hs.2 ht₁_lt
      have hs_gt : -1 < s := by linarith [hs.1]
      let K : Set Spacetime3 := cylinderClosure ×ˢ Icc (-1) T'
      have hK_comp : IsCompact K := isCompact_cylinderClosure.prod isCompact_Icc
      have hF'_cont : ContinuousOn
          (fun z : Spacetime3 ↦ ⟪deriv (fun τ ↦ swirlVel P α (z.1, τ)) z.2, swirlVel P α z⟫_ℝ) K :=
        (hdt_cont.mono fun (z : Spacetime3) (hz : z ∈ cylinderClosure ×ˢ Icc (-1) T') ↦
          ⟨mem_univ _, lt_of_le_of_lt hz.2.2 (by linarith)⟩).inner
          (hv_cd.continuousOn.mono fun (z : Spacetime3) (hz : z ∈ cylinderClosure ×ˢ Icc (-1) T') ↦
            ⟨mem_univ _, lt_of_le_of_lt hz.2.2 (by linarith)⟩)
      obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hF'_cont
      have hmul := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := cylDomainMeas) (x₀ := s) (s := Ioo (-1) T')
        (F := fun τ x ↦ ‖swirlVel P α (x, τ)‖ ^ 2)
        (F' := fun τ x ↦ 2 * ⟪deriv (fun u ↦ swirlVel P α (x, u)) τ, swirlVel P α (x, τ)⟫_ℝ)
        (Ioo_mem_nhds hs_gt hs_lt)
        (Filter.eventually_of_mem (Iio_mem_nhds hs_lt) fun τ hτ ↦
          (((contDiff_swirlVel_space α (hτ.trans hT'_lt)).continuous.norm.pow 2
            ).aestronglyMeasurable).mono_measure Measure.restrict_le_self)
        (integrableOn_cyl_of_continuousOn (subset_univ _)
          ((contDiff_swirlVel_space α (lt_of_le_of_lt hs.2 ht₁.2)).continuous.norm.pow 2
            ).continuousOn)
        ((continuousOn_const.mul
          ((hdt_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun _ _ ↦ ⟨mem_univ _, by change s < (T' + P.T) / 2; linarith [hs_lt, hT'_lt]⟩)).inner
            (contDiff_swirlVel_space α (lt_of_le_of_lt hs.2 ht₁.2)).continuous.continuousOn
          )).aestronglyMeasurable measurableSet_cylinderSet)
        (ae_restrict_mem measurableSet_cylinderSet |>.mono fun x hx τ hτ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
          have hmem : (x, τ) ∈ K := ⟨cylinderSet_subset_cylinderClosure hx, ⟨hτ.1.le, hτ.2.le⟩⟩
          exact mul_le_mul_of_nonneg_left ((hM (x, τ) hmem).trans (le_max_right 0 M)) zero_le_two)
        (integrable_const (2 * max 0 M))
        (ae_restrict_mem measurableSet_cylinderSet |>.mono fun x _ τ hτ ↦ by
          have hdiff_τ : DifferentiableAt ℝ (fun u ↦ swirlVel P α (x, u)) τ :=
            (((contDiffOn_swirlVel_spacetime α hT''_lt).differentiableOn (by simp)).differentiableAt
              (hopen.mem_nhds ⟨mem_univ _, lt_trans hτ.2 (by linarith)⟩)).comp τ
                ((differentiableAt_const x).prodMk differentiableAt_id)
          have hsq := hdiff_τ.hasFDerivAt.norm_sq
          have hd1 := hsq.hasDerivAt
          convert hd1 using 1
          have heval :
              (2 • ((innerSL ℝ (swirlVel P α (x, τ))).comp
                (fderiv ℝ (fun u ↦ swirlVel P α (x, u)) τ))) 1 =
              2 * ⟪deriv (fun u ↦ swirlVel P α (x, u)) τ, swirlVel P α (x, τ)⟫_ℝ := by
            rw [smul_apply, ContinuousLinearMap.comp_apply,
              innerSL_apply_apply, real_inner_comm, nsmul_eq_mul]
            norm_num
          rw [heval])
      have hhalf := hmul.2.const_mul (1 / 2 : ℝ)
      convert hhalf using 1
      · rfl
      · dsimp only [dE]
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_cylinderSet fun x _ ↦ by ring
    have hdE_eq : EqOn dE
        (fun s ↦ -cylH1GradSq (swirlVelExtV P α s).1 +
          ∫ x in cylinderSet, ⟪swirlForce P α (x, s), swirlVelExt P α (x, s)⟫_ℝ) (Ioo 0 t₁) := by
      intro s hs
      have hs_lt : s < P.T := hs.2.trans ht₁.2
      obtain ⟨_, hStokes⟩ := swirl_isClassicalNS_and_Stokes (P := P) (α := α)
      obtain ⟨hSt, hBdry⟩ := hStokes
      obtain ⟨_, _, _, hEq⟩ := hSt s ⟨hs.1.le, hs_lt⟩
      have hgrad0 : ∀ x : Vec3, ∇ (fun _ : Vec3 ↦ (0 : ℝ)) x = 0 := fun _ ↦ by simp [gradient]
      have hpt : ∀ x ∈ cylinderSet,
          ⟪deriv (fun τ ↦ swirlVel P α (x, τ)) s, swirlVel P α (x, s)⟫_ℝ =
            ⟪laplacian (fun y ↦ swirlVel P α (y, s)) x, swirlVel P α (x, s)⟫_ℝ +
              ⟪swirlForce P α (x, s), swirlVel P α (x, s)⟫_ℝ := by
        intro x hx
        have h1 := (hEq x hx).2
        rw [hgrad0, add_zero] at h1
        have h2 : deriv (fun τ ↦ swirlVel P α (x, τ)) s =
            laplacian (fun y ↦ swirlVel P α (y, s)) x + swirlForce P α (x, s) := by
          rw [sub_eq_iff_eq_add.mp h1, add_comm]
        rw [h2, inner_add_left]
      let ψs : scriptV := ⟨fun x ↦ swirlVel P α (x, s), swirlVel_mem_scriptV P α hs.1.le hs_lt⟩
      have hlap_ibp := setIntegral_inner_laplacian_eq_neg_velGradPairing_of_scriptV
        isOpen_univ (subset_univ _)
        ((contDiff_swirlVel_space α hs_lt).contDiffOn.of_le (by norm_num))
        (hBdry s ⟨hs.1.le, hs_lt⟩) ψs
      have hlap_int : ∫ x in cylinderSet,
          ⟪laplacian (fun y ↦ swirlVel P α (y, s)) x, swirlVel P α (x, s)⟫_ℝ =
          -cylH1GradSq (swirlVelExtV P α s).1 := by
        rw [cylH1GradSq_swirlVelExtV P α hs.1.le hs_lt]
        have hpair : ∀ x ∈ cylinderSet,
            velGradPairing (velGradOfField (fun y ↦ swirlVel P α (y, s)) x)
              (velGradOfField (ψs : Vec3 → Vec3) x) =
              velGradNormSq (velGradOfField (fun y ↦ swirlVel P α (y, s)) x) := by
          intro x _
          simp [velGradPairing_apply, velGradNormSq_apply, sq, ψs]
        rw [setIntegral_congr_fun measurableSet_cylinderSet hpair] at hlap_ibp
        exact hlap_ibp
      have hint_lap : IntegrableOn
          (fun x ↦ ⟪laplacian (fun y ↦ swirlVel P α (y, s)) x, swirlVel P α (x, s)⟫_ℝ)
          cylinderSet volume :=
        integrableOn_cyl_of_continuousOn (subset_univ _)
          ((((contDiff_swirlVel_space α hs_lt).contDiffOn.of_le
            (by norm_num)).continuousOn_laplacian isOpen_univ).inner
            (contDiff_swirlVel_space α hs_lt).continuous.continuousOn)
      have hint_f : IntegrableOn
          (fun x ↦ ⟪swirlForce P α (x, s), swirlVel P α (x, s)⟫_ℝ) cylinderSet volume :=
        integrableOn_cyl_of_continuousOn (subset_univ _)
          (((contDiffOn_swirlForce_spacetime α
            (show (s + P.T) / 2 < P.T by linarith)).continuousOn.comp
            (continuous_id.prodMk continuous_const).continuousOn
            (fun _ _ ↦ ⟨mem_univ _, show s < (s + P.T) / 2 by linarith⟩)).inner
              (contDiff_swirlVel_space α hs_lt).continuous.continuousOn)
      dsimp only [dE]
      rw [setIntegral_congr_fun measurableSet_cylinderSet hpt,
        integral_add hint_lap hint_f, hlap_int]
      congr 1
      refine setIntegral_congr_fun measurableSet_cylinderSet fun x _ ↦ ?_
      rw [swirlVelExt_of_lt hs_lt]
    have hgrad_on : IntegrableOn (fun s ↦ -cylH1GradSq (swirlVelExtV P α s).1)
        (Ioo 0 P.T) volume :=
      (swirlVelExtV_integrable_gradSq P hα0 hα1).neg
    have hforce_on : IntegrableOn
        (fun s ↦ ∫ x in cylinderSet, ⟪swirlForce P α (x, s), swirlVelExt P α (x, s)⟫_ℝ)
        (Ioo 0 P.T) volume :=
      integrable_force_inner_swirlVelExt_t P hα0 hα1
    have hint_dE : IntervalIntegrable dE volume 0 t₁ := by
      have htot_ioo : IntegrableOn dE (Ioo 0 t₁) volume :=
        ((hgrad_on.add hforce_on).mono_set (Ioo_subset_Ioo_right ht₁.2.le)).congr_fun
          (fun s hs ↦ (hdE_eq hs).symm) measurableSet_Ioo
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁.1).mpr
        ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr htot_ioo)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_E hint_dE
    rw [intervalIntegral.integral_of_le ht₁.1, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hdE_eq,
      integral_add (hgrad_on.mono_set (Ioo_subset_Ioo_right ht₁.2.le))
        (hforce_on.mono_set (Ioo_subset_Ioo_right ht₁.2.le)),
      integral_neg] at hftc
    simp_rw [swirlVelExt_of_lt ht₁.2]
    have h0_eq : (∫ x in cylinderSet, ‖swirlVel P α (x, 0)‖ ^ 2) =
        ∫ x in cylinderSet, ‖swirlVel0 P α x‖ ^ 2 := rfl
    dsimp only [E] at hftc
    rw [h0_eq] at hftc
    linarith
  rcases lt_or_eq_of_le htT with hlt | rfl
  · exact h_Ico t ⟨ht0, hlt⟩
  · let lhs : ℝ → ℝ := fun s ↦
      (1 / 2 : ℝ) * (∫ x in cylinderSet, ‖swirlVelExt P α (x, s)‖ ^ 2) +
        (∫ τ in Ioo 0 s, cylH1GradSq (swirlVelExtV P α τ).1)
    let rhs : ℝ → ℝ := fun s ↦
      (1 / 2 : ℝ) * (∫ x in cylinderSet, ‖swirlVel0 P α x‖ ^ 2) +
        (∫ τ in Ioo 0 s, ∫ x in cylinderSet, ⟪swirlForce P α (x, τ), swirlVelExt P α (x, τ)⟫_ℝ)
    have heq_lt : lhs =ᶠ[𝓝[<] P.T] rhs := by
      filter_upwards [Ioo_mem_nhdsLT P.T_pos] with s hs
      exact h_Ico s ⟨hs.1.le, hs.2⟩
    have hlim_kin : Tendsto
        (fun s ↦ (1 / 2 : ℝ) * (∫ x in cylinderSet, ‖swirlVelExt P α (x, s)‖ ^ 2))
        (𝓝[<] P.T)
        (𝓝 ((1 / 2 : ℝ) * (∫ x in cylinderSet, ‖swirlVelExt P α (x, P.T)‖ ^ 2))) := by
      let γ : ℝ → CylL2 := fun s ↦ if hs : s ≤ P.T then swirlVelExtL2 P hα0 hα1 hs else 0
      have hcont_γ : ContinuousWithinAt γ (Ioo 0 P.T) P.T :=
        (swirlVelExtL2_continuousOn P hα0 hα1 P.T ⟨P.T_pos.le, le_rfl⟩).mono Ioo_subset_Icc_self
      have htend_γ : Tendsto γ (𝓝[<] P.T) (𝓝 (γ P.T)) := by
        rw [← nhdsWithin_Ioo_eq_nhdsLT P.T_pos]
        exact hcont_γ
      have htend_sq : Tendsto (fun s ↦ (1 / 2 : ℝ) * ‖γ s‖ ^ 2) (𝓝[<] P.T)
          (𝓝 ((1 / 2 : ℝ) * ‖γ P.T‖ ^ 2)) :=
        (continuous_const.mul (continuous_norm.pow 2)).continuousAt.tendsto.comp htend_γ
      have heq_norm (s : ℝ) (hs : s ≤ P.T) :
          ‖γ s‖ ^ 2 = ∫ x in cylinderSet, ‖swirlVelExt P α (x, s)‖ ^ 2 := by
        rw [show γ s = swirlVelExtL2 P hα0 hα1 hs by simp [γ, hs],
          ← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [swirlVelExtL2_coeFn_ae P hα0 hα1 hs] with x hx
        rw [hx, real_inner_self_eq_norm_sq]
      rw [heq_norm P.T le_rfl] at htend_sq
      refine htend_sq.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT P.T_pos] with s hs
      rw [heq_norm s hs.2.le]
    have hlim_grad : Tendsto (fun s ↦ ∫ τ in Ioo 0 s, cylH1GradSq (swirlVelExtV P α τ).1)
        (𝓝[<] P.T) (𝓝 (∫ τ in Ioo 0 P.T, cylH1GradSq (swirlVelExtV P α τ).1)) := by
      have hgrad_on : IntegrableOn (fun τ ↦ cylH1GradSq (swirlVelExtV P α τ).1)
          (Ioo 0 P.T) volume :=
        swirlVelExtV_integrable_gradSq P hα0 hα1
      have hint_icc : IntegrableOn (fun τ ↦ cylH1GradSq (swirlVelExtV P α τ).1)
          (Icc 0 P.T) volume :=
        (integrableOn_Icc_iff_integrableOn_Ioo).mpr hgrad_on
      have hcont_p : Tendsto (fun x ↦ ∫ τ in Icc 0 x, cylH1GradSq (swirlVelExtV P α τ).1)
          (𝓝[<] P.T) (𝓝 (∫ τ in Icc 0 P.T, cylH1GradSq (swirlVelExtV P α τ).1)) := by
        rw [← nhdsWithin_Ioo_eq_nhdsLT P.T_pos]
        exact (intervalIntegral.continuousOn_primitive_Icc hint_icc P.T
          ⟨P.T_pos.le, le_rfl⟩).mono Ioo_subset_Icc_self
      rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo] at hcont_p
      refine hcont_p.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT P.T_pos] with s hs
      rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
    have hlim_force : Tendsto
        (fun s ↦ ∫ τ in Ioo 0 s, ∫ x in cylinderSet,
          ⟪swirlForce P α (x, τ), swirlVelExt P α (x, τ)⟫_ℝ)
        (𝓝[<] P.T)
        (𝓝 (∫ τ in Ioo 0 P.T, ∫ x in cylinderSet,
          ⟪swirlForce P α (x, τ), swirlVelExt P α (x, τ)⟫_ℝ)) := by
      have hforce_on : IntegrableOn
          (fun τ ↦ ∫ x in cylinderSet, ⟪swirlForce P α (x, τ), swirlVelExt P α (x, τ)⟫_ℝ)
          (Ioo 0 P.T) volume :=
        integrable_force_inner_swirlVelExt_t P hα0 hα1
      have hint_icc : IntegrableOn
          (fun τ ↦ ∫ x in cylinderSet, ⟪swirlForce P α (x, τ), swirlVelExt P α (x, τ)⟫_ℝ)
          (Icc 0 P.T) volume :=
        (integrableOn_Icc_iff_integrableOn_Ioo).mpr hforce_on
      have hcont_p : Tendsto
          (fun x ↦ ∫ τ in Icc 0 x, ∫ x_1 in cylinderSet,
            ⟪swirlForce P α (x_1, τ), swirlVelExt P α (x_1, τ)⟫_ℝ)
          (𝓝[<] P.T)
          (𝓝 (∫ τ in Icc 0 P.T, ∫ x_1 in cylinderSet,
            ⟪swirlForce P α (x_1, τ), swirlVelExt P α (x_1, τ)⟫_ℝ)) := by
        rw [← nhdsWithin_Ioo_eq_nhdsLT P.T_pos]
        exact (intervalIntegral.continuousOn_primitive_Icc hint_icc P.T
          ⟨P.T_pos.le, le_rfl⟩).mono Ioo_subset_Icc_self
      rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo] at hcont_p
      refine hcont_p.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT P.T_pos] with s hs
      rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
    have hlim_lhs : Tendsto lhs (𝓝[<] P.T) (𝓝 (lhs P.T)) := hlim_kin.add hlim_grad
    have hlim_rhs : Tendsto rhs (𝓝[<] P.T) (𝓝 (rhs P.T)) :=
      tendsto_const_nhds.add hlim_force
    exact tendsto_nhds_unique (hlim_lhs.congr' heq_lt) hlim_rhs

end Papers.arxiv_2608_11553
