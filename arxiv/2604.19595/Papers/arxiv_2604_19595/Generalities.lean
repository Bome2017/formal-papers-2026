module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Berti, Andrea Corli, Luisa Malaguti,
   "Shock wavefronts for parabolic equations with sign-changing diffusivity", arXiv:2604.19595,
   https://arxiv.org/abs/2604.19595. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2604_19595.FluxRegularity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Generalities on Traveling Waves: Interior Regularity and Monotonicity

Level-set constancy, sharp interior $C^2$ regularity on $\mathrm{int}(I_0) \cup I_+ \cup I_-$,
classical equivalence, corner counterexample on $\partial I_0 \cap I_*$, and nonvanishing
derivative of monotone profiles for $u_t = P(u)_{xx} + g(u)$ in Lean with standard axioms.

## Main declarations

- `IsTravelingWave.reaction_eq_zero_of_eqOn_const`,
  `IsTravelingWave.subsingleton_levelSet_of_reaction_ne_zero`,
  `IsWaveProfile.eq_of_isPreconnected_subset_zeroDiffLocus`,
  `IsTravelingWave.eqOn_const_of_isConnected_subset_interior_zeroDiffLocus`,
  `IsTravelingWave.diffusivity_and_reaction_eq_zero_of_mem_interior_zeroDiffLocus`: constancy and
  common-zero properties on level sets and $\mathrm{int}(I_0)$.
- `regLocus`, `IsTravelingWave.contDiffOn_regLocus`,
  `IsTravelingWave.contDiffOn_potential_comp_regLocus`,
  `IsTravelingWave.deriv_potential_comp_eq_of_mem_regLocus`,
  `IsTravelingWave.ode_of_mem_regLocus`,
  `IsClassicalTravelingWave.isRegularTravelingWave`,
  `isRegularTravelingWave_iff_isClassicalTravelingWave_of_contLocus_eq_regLocus`: sharp $C^2$
  regularity on $\mathrm{int}(I_0) \cup I_+ \cup I_-$ and classical equivalence.
- `counterexamplePotential`, `counterexampleReaction`, `counterexampleProfile`,
  `not_contDiffOn_interior_contLocus_counterexample`: regular traveling wave under condition `(R)`
  whose profile is not differentiable at $0 \in \mathrm{int}(I_*)$.
- `IsTravelingWave.deriv_ne_zero_of_reaction_ne_zero`,
  `IsTravelingWave.deriv_pos_of_monotoneOn`,
  `IsTravelingWave.deriv_neg_of_antitoneOn`: nonvanishing derivative of monotone profiles on
  $I_+ \cup I_-$ away from zeros of $g$.

## Source correspondence

- `\label{r:I0}` and `\label{r:I0_2}`: level-set and degenerate-locus constancy.
- `\label{p:Pconditions}` (part (iii)): repaired $C^2$ locus `regLocus`, classical equivalence,
  and corner counterexample.
- `\label{l:Dphine0}`: `IsTravelingWave.deriv_ne_zero_of_reaction_ne_zero`.

## Formalization Notes

In `arXiv:2604.19595`, the interior regularity item states that
$\varphi \in C^2(\mathrm{int}(I_*))$, whereas the proof establishes $C^2$ regularity separately on
$\mathrm{int}(I_0)$ and on $I_\pm$, which leaves out $\partial I_0 \cap I_*$ (since $I_*$ is
open). At points of $\partial I_0 \cap I_*$ where $D(\varphi)$ vanishes without vanishing
identically on a neighborhood, $P \circ \varphi$ can remain smooth while $\varphi$ has a corner:
under condition `(R)` with $P(u) = (u - 1/2)^2$, $g(u) = 8u(u - 1)$, $I = (-1/2, 1/2)$, and
$c = 0$, the continuous profile $\varphi(\xi) = 1/2 + 2^{-1/2}|\sin(\sqrt{2}\,\xi)|$ is a regular
traveling wave with $I_* = I$, yet $\varphi$ is not differentiable at $0 \in \mathrm{int}(I_*)$
(`not_contDiffOn_interior_contLocus_counterexample`). The sharp locus where $\varphi$ is $C^2$ and
solves the traveling-wave ODE classically is $\mathrm{int}(I_0) \cup I_+ \cup I_-$ (`regLocus`).
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Interval Pointwise Topology

namespace Papers.arxiv_2604_19595

noncomputable section

/-! ### 3. Level Sets and Degenerate Locus Constancy -/

/-- If a traveling-wave profile $\varphi$ is constant equal to $\varphi_0$ on a nondegenerate open
subinterval $(a, b) \subseteq I$, then $g(\varphi_0) = 0$. -/
theorem IsTravelingWave.reaction_eq_zero_of_eqOn_const {P g : ℝ → ℝ} {I : Set ℝ}
    {c φ₀ a b : ℝ} {φ : ℝ → ℝ} (htw : IsTravelingWave P g I c φ) (hab : a < b)
    (hsub : Ioo a b ⊆ I) (hconst : ∀ ξ ∈ Ioo a b, φ ξ = φ₀) : g φ₀ = 0 := by
  have hm_mem : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hφ₀_Icc : φ₀ ∈ Icc 0 1 := hconst _ hm_mem ▸ htw.2.1.1 _ (hsub hm_mem)
  have htw_c : IsTravelingWave P g (Ioo a b) c (fun _ ↦ φ₀) := by
    have hemp : jumpPoints (Ioo a b) (fun _ ↦ φ₀) = ∅ := by
      ext ξ; simp only [mem_jumpPoints_iff, mem_empty_iff_false, iff_false, not_and]
      intro _ ⟨_, _, hne, hl, hr⟩
      exact hne ((tendsto_nhds_unique hl tendsto_const_nhds).trans
        (tendsto_nhds_unique hr tendsto_const_nhds).symm)
    refine ⟨isOpenInterval_Ioo hab, ⟨fun _ _ ↦ hφ₀_Icc, by rw [hemp]; exact finite_empty,
      fun _ _ ↦ continuousAt_const, fun _ _ ↦ tendsto_const_nhds⟩, fun ψ hψd hψs hψIoo ↦ ?_⟩
    have h1 : (fun ξ ↦ P φ₀ * iteratedDeriv 2 ψ ξ) = fun ξ ↦ P (φ ξ) * iteratedDeriv 2 ψ ξ := by
      ext ξ
      by_cases hξ : ξ ∈ Ioo a b
      · rw [hconst ξ hξ]
      · have hn : ξ ∉ tsupport ψ := fun hm ↦ hξ (hψIoo hm)
        rw [iteratedDeriv_succ, iteratedDeriv_one,
          deriv_of_notMem_tsupport (fun hm ↦ hn (tsupport_deriv_subset hm)), mul_zero, mul_zero]
    have h2 : (fun ξ ↦ φ₀ * deriv ψ ξ) = fun ξ ↦ φ ξ * deriv ψ ξ := by
      ext ξ
      by_cases hξ : ξ ∈ Ioo a b
      · rw [hconst ξ hξ]
      · have hn : ξ ∉ tsupport (deriv ψ) := fun hm ↦ hξ (hψIoo (tsupport_deriv_subset hm))
        rw [image_eq_zero_of_notMem_tsupport hn, mul_zero, mul_zero]
    have h3 : (fun ξ ↦ g φ₀ * ψ ξ) = fun ξ ↦ g (φ ξ) * ψ ξ := by
      ext ξ
      by_cases hξ : ξ ∈ Ioo a b
      · rw [hconst ξ hξ]
      · rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hξ (hψIoo hm)), mul_zero, mul_zero]
    dsimp only; rw [h1, h2, h3]
    exact htw.2.2 ψ hψd hψs (hψIoo.trans hsub)
  exact ((isTravelingWave_const_iff (isOpenInterval_Ioo hab)).mp htw_c).2

/-- For a monotone or antitone traveling-wave profile $\varphi$ on $I$, any level $\sigma$ with
$g(\sigma) \neq 0$ is attained at most once in $I$. -/
theorem IsTravelingWave.subsingleton_levelSet_of_reaction_ne_zero {P g : ℝ → ℝ} {I : Set ℝ}
    {c σ : ℝ} {φ : ℝ → ℝ} (htw : IsTravelingWave P g I c φ)
    (hmono : MonotoneOn φ I ∨ AntitoneOn φ I) (hgσ : g σ ≠ 0) :
    {ξ ∈ I | φ ξ = σ}.Subsingleton := by
  intro ξ₁ hξ₁ ξ₂ hξ₂
  by_contra hne
  have hconst_between : ∀ {x y : ℝ}, x ∈ I → y ∈ I → φ x = σ → φ y = σ → x < y → False := by
    intro x y hx hy hφx hφy hxy
    have hsub : Ioo x y ⊆ I := Ioo_subset_Icc_self.trans (htw.1.ordConnected.out hx hy)
    have heq : ∀ ξ ∈ Ioo x y, φ ξ = σ := fun ξ hξ ↦ by
      rcases hmono with hm | ha
      · exact le_antisymm (hφy ▸ hm (hsub hξ) hy hξ.2.le) (hφx ▸ hm hx (hsub hξ) hξ.1.le)
      · exact le_antisymm (hφx ▸ ha hx (hsub hξ) hξ.1.le) (hφy ▸ ha (hsub hξ) hy hξ.2.le)
    exact hgσ (htw.reaction_eq_zero_of_eqOn_const hxy hsub heq)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hconst_between hξ₁.1 hξ₂.1 hξ₁.2 hξ₂.2 hlt
  · exact hconst_between hξ₂.1 hξ₁.1 hξ₂.2 hξ₁.2 hgt

/-- Under `IsConditionR P g`, a wave profile $\varphi$ is constant on any preconnected subset
$J \subseteq I_0$. -/
theorem IsWaveProfile.eq_of_isPreconnected_subset_zeroDiffLocus {P g : ℝ → ℝ} {I J : Set ℝ}
    {φ : ℝ → ℝ} (hR : IsConditionR P g) (hφ : IsWaveProfile I φ) (hJ : IsPreconnected J)
    (hsub : J ⊆ zeroDiffLocus P I φ) {ξ₁ ξ₂ : ℝ} (h₁ : ξ₁ ∈ J) (h₂ : ξ₂ ∈ J) :
    φ ξ₁ = φ ξ₂ := by
  have hcontJ : ContinuousOn φ J :=
    hφ.continuousOn_contLocus.mono fun _ hx ↦ (mem_zeroDiffLocus_iff.mp (hsub hx)).1
  have him_pre : IsPreconnected (φ '' J) := hJ.image φ hcontJ
  have him_sub : φ '' J ⊆ {u ∈ Icc 0 1 | diffusivity P u = 0} := by
    rintro _ ⟨ξ, hξ, rfl⟩
    have hz := mem_zeroDiffLocus_iff.mp (hsub hξ)
    exact ⟨hφ.1 ξ (mem_contLocus_iff.mp hz.1).1, hz.2⟩
  by_contra hne
  set u := min (φ ξ₁) (φ ξ₂)
  set v := max (φ ξ₁) (φ ξ₂)
  have huv : u < v := by
    rcases lt_or_gt_of_ne hne with h | h
    · simp [u, v, min_eq_left h.le, max_eq_right h.le, h]
    · simp [u, v, min_eq_right h.le, max_eq_left h.le, h]
  have hu : u ∈ φ '' J := by
    rcases min_choice (φ ξ₁) (φ ξ₂) with h | h
    · exact ⟨ξ₁, h₁, h.symm⟩
    · exact ⟨ξ₂, h₂, h.symm⟩
  have hv : v ∈ φ '' J := by
    rcases max_choice (φ ξ₁) (φ ξ₂) with h | h
    · exact ⟨ξ₁, h₁, h.symm⟩
    · exact ⟨ξ₂, h₂, h.symm⟩
  exact Set.Icc_infinite huv (hR.2.2.1.subset ((him_pre.ordConnected.out hu hv).trans him_sub))

/-- Under `IsConditionR P g`, $\varphi$ is constant on any connected subset
$J \subseteq \mathrm{int}(I_0)$. -/
theorem IsTravelingWave.eqOn_const_of_isConnected_subset_interior_zeroDiffLocus {P g : ℝ → ℝ}
    {I J : Set ℝ} {c : ℝ} {φ : ℝ → ℝ} (hR : IsConditionR P g) (htw : IsTravelingWave P g I c φ)
    (hJ : IsConnected J) (hsub : J ⊆ interior (zeroDiffLocus P I φ)) :
    ∃ φ₀ ∈ Icc 0 1, EqOn φ (fun _ ↦ φ₀) J := by
  obtain ⟨ξ₀, hξ₀⟩ := hJ.nonempty
  have hz₀ := mem_zeroDiffLocus_iff.mp (interior_subset (hsub hξ₀))
  refine ⟨φ ξ₀, htw.2.1.1 ξ₀ (mem_contLocus_iff.mp hz₀.1).1, fun ξ hξ ↦ ?_⟩
  exact htw.2.1.eq_of_isPreconnected_subset_zeroDiffLocus hR hJ.isPreconnected
    (hsub.trans interior_subset) hξ hξ₀

/-- Under `IsConditionR P g`, at every $\xi \in \mathrm{int}(I_0)$ one has both
$D(\varphi(\xi)) = 0$ and $g(\varphi(\xi)) = 0$. -/
theorem IsTravelingWave.diffusivity_and_reaction_eq_zero_of_mem_interior_zeroDiffLocus
    {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ} (hR : IsConditionR P g)
    (htw : IsTravelingWave P g I c φ) {ξ : ℝ} (hξ : ξ ∈ interior (zeroDiffLocus P I φ)) :
    diffusivity P (φ ξ) = 0 ∧ g (φ ξ) = 0 := by
  have hz := mem_zeroDiffLocus_iff.mp (interior_subset hξ)
  refine ⟨hz.2, ?_⟩
  obtain ⟨r, hr, hsub⟩ := exists_Icc_subset_of_isOpen isOpen_interior hξ
  have hIoo_sub : Ioo (ξ - r) (ξ + r) ⊆ interior (zeroDiffLocus P I φ) :=
    Ioo_subset_Icc_self.trans hsub
  have hIoo_I : Ioo (ξ - r) (ξ + r) ⊆ I := fun x hx ↦
    (mem_contLocus_iff.mp (mem_zeroDiffLocus_iff.mp (interior_subset (hIoo_sub hx))).1).1
  have hconst : ∀ x ∈ Ioo (ξ - r) (ξ + r), φ x = φ ξ := fun x hx ↦
    htw.2.1.eq_of_isPreconnected_subset_zeroDiffLocus hR isPreconnected_Ioo
      (hIoo_sub.trans interior_subset) hx ⟨by linarith, by linarith⟩
  exact htw.reaction_eq_zero_of_eqOn_const (by linarith : ξ - r < ξ + r) hIoo_I hconst

/-! ### 4. Sharp $C^2$ Regularity Locus, Classical Equivalence, and Counterexample -/

/-- The sharp interior $C^2$ regularity locus
$\mathrm{int}(I_0) \cup I_+ \cup I_- \subseteq I_*$. -/
def regLocus (P : ℝ → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) : Set ℝ :=
  interior (zeroDiffLocus P I φ) ∪ posDiffLocus P I φ ∪ negDiffLocus P I φ

theorem regLocus_def (P : ℝ → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) :
    regLocus P I φ =
      interior (zeroDiffLocus P I φ) ∪ posDiffLocus P I φ ∪ negDiffLocus P I φ := rfl

@[simp, grind =] theorem mem_regLocus_iff {P : ℝ → ℝ} {I : Set ℝ} {φ : ℝ → ℝ} {ξ : ℝ} :
    ξ ∈ regLocus P I φ ↔
      (ξ ∈ interior (zeroDiffLocus P I φ) ∨ ξ ∈ posDiffLocus P I φ) ∨
        ξ ∈ negDiffLocus P I φ := Iff.rfl

theorem isOpen_regLocus {P : ℝ → ℝ} {I : Set ℝ} {φ : ℝ → ℝ} (hI : IsOpen I)
    (hφ : IsWaveProfile I φ) (hP : ContDiffOn ℝ 2 P (Icc 0 1)) :
    IsOpen (regLocus P I φ) :=
  (isOpen_interior.union (isOpen_posDiffLocus hI hφ hP)).union (isOpen_negDiffLocus hI hφ hP)

theorem regLocus_subset_contLocus {P : ℝ → ℝ} {I : Set ℝ} {φ : ℝ → ℝ} :
    regLocus P I φ ⊆ contLocus I φ := by
  intro ξ hξ
  rcases mem_regLocus_iff.mp hξ with (h0 | hp) | hn
  · exact (mem_zeroDiffLocus_iff.mp (interior_subset h0)).1
  · exact (mem_posDiffLocus_iff.mp hp).1
  · exact (mem_negDiffLocus_iff.mp hn).1

/-- Global $C^2(\mathbb{R})$ extension of any potential $P \in C^2([0, 1])$. -/
lemma exists_contDiff_two_eqOn_Icc {P : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Icc 0 1)) :
    ∃ Q : ℝ → ℝ, ContDiff ℝ 2 Q ∧ EqOn Q P (Icc 0 1) ∧
      EqOn (deriv Q) (diffusivity P) (Icc 0 1) := by
  have hd₁ : ContDiffOn ℝ 1 (diffusivity P) (Icc 0 1) := contDiffOn_diffusivity hP
  set d₂ : ℝ → ℝ := derivWithin (diffusivity P) (Icc 0 1)
  have hd₂_cont : ContinuousOn d₂ (Icc 0 1) :=
    hd₁.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
  set proj : ℝ → ℝ := fun u ↦ max 0 (min 1 u)
  have hproj_cont : Continuous proj := continuous_const.max (continuous_const.min continuous_id)
  have hproj_mem : ∀ u : ℝ, proj u ∈ Icc (0 : ℝ) 1 := fun u ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 u)⟩
  have hproj_eq : ∀ u ∈ Icc (0 : ℝ) 1, proj u = u := fun u hu ↦ by
    simp [proj, min_eq_right hu.2, max_eq_right hu.1]
  set D₂ : ℝ → ℝ := fun u ↦ d₂ (proj u)
  have hD₂_cont : Continuous D₂ := hd₂_cont.comp_continuous hproj_cont hproj_mem
  set D₁ : ℝ → ℝ := fun u ↦ diffusivity P 0 + ∫ s in (0 : ℝ)..u, D₂ s
  have hD₁_hd : ∀ u : ℝ, HasDerivAt D₁ (D₂ u) u := fun u ↦
    (intervalIntegral.integral_hasDerivAt_right (hD₂_cont.intervalIntegrable 0 u)
      (hD₂_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hD₂_cont.continuousAt).const_add _
  have hD₁_deriv : deriv D₁ = D₂ := funext fun u ↦ (hD₁_hd u).deriv
  have hD₁_c1 : ContDiff ℝ 1 D₁ := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun u ↦ (hD₁_hd u).differentiableAt, by simp, contDiff_zero.mpr (hD₁_deriv ▸ hD₂_cont)⟩
  have hD₁_eq : EqOn D₁ (diffusivity P) (Icc 0 1) := by
    intro u hu
    have hsub : uIcc 0 u ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hu
    have hcongr : ∫ s in (0 : ℝ)..u, D₂ s = ∫ s in (0 : ℝ)..u, d₂ s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        change d₂ (proj s) = d₂ s; rw [hproj_eq s (hsub hs)]
    have hftc : ∫ s in (0 : ℝ)..u, d₂ s = diffusivity P u - diffusivity P 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right (hd₁.continuousOn.mono hsub)
        (fun s hs ↦ ?_) (hd₂_cont.mono hsub).intervalIntegrable
      have hsIoo : s ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_lt (le_min le_rfl hu.1) hs.1,
          lt_of_lt_of_le hs.2 (max_le zero_le_one hu.2)⟩
      exact (((hd₁.differentiableOn one_ne_zero s
        (Ioo_subset_Icc_self hsIoo)).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds hsIoo.1 hsIoo.2)).hasDerivWithinAt
    dsimp only [D₁]
    rw [hcongr, hftc]; ring
  set Q : ℝ → ℝ := fun u ↦ P 0 + ∫ s in (0 : ℝ)..u, D₁ s
  have hQ_hd : ∀ u : ℝ, HasDerivAt Q (D₁ u) u := fun u ↦
    (intervalIntegral.integral_hasDerivAt_right (hD₁_c1.continuous.intervalIntegrable 0 u)
      (hD₁_c1.continuous.stronglyMeasurableAtFilter volume (𝓝 u))
      hD₁_c1.continuous.continuousAt).const_add _
  have hQ_deriv : deriv Q = D₁ := funext fun u ↦ (hQ_hd u).deriv
  have hQ_c2 : ContDiff ℝ 2 Q := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun u ↦ (hQ_hd u).differentiableAt, by simp, hQ_deriv ▸ hD₁_c1⟩
  have hQ_eq : EqOn Q P (Icc 0 1) := by
    intro u hu
    have hsub : uIcc 0 u ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hu
    have hcongr : ∫ s in (0 : ℝ)..u, D₁ s = ∫ s in (0 : ℝ)..u, diffusivity P s :=
      intervalIntegral.integral_congr fun s hs ↦ hD₁_eq (hsub hs)
    dsimp only [Q]
    rw [hcongr, integral_diffusivity_eq_sub hP ⟨le_rfl, zero_le_one⟩ hu]; ring
  exact ⟨Q, hQ_c2, hQ_eq, hQ_deriv ▸ hD₁_eq⟩

/-- Bootstrap regularity on $I_+ \cup I_-$ under $P \in C^2([0, 1])$ and $g \in C^0([0, 1])$:
$\varphi \in C^2(I_+ \cup I_-)$, $P \circ \varphi \in C^2(I_+ \cup I_-)$, $(P \circ \varphi)' =
D(\varphi)\varphi'$, and $(P \circ \varphi)'' + c\varphi' + g(\varphi) = 0$ on $I_+ \cup I_-$. -/
private theorem regularity_on_pos_union_negDiffLocus {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    {φ : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (htw : IsTravelingWave P g I c φ) :
    let U := posDiffLocus P I φ ∪ negDiffLocus P I φ
    ContDiffOn ℝ 2 φ U ∧ ContDiffOn ℝ 2 (P ∘ φ) U ∧
      (∀ ξ ∈ U, deriv (P ∘ φ) ξ = diffusivity P (φ ξ) * deriv φ ξ) ∧
      (∀ ξ ∈ U, iteratedDeriv 2 (P ∘ φ) ξ + c * deriv φ ξ + g (φ ξ) = 0) := by
  intro U
  have hU_open : IsOpen U :=
    (isOpen_posDiffLocus htw.1.isOpen htw.2.1 hP).union
      (isOpen_negDiffLocus htw.1.isOpen htw.2.1 hP)
  have hU_sub : U ⊆ contLocus I φ := by
    rintro ξ (h | h)
    · exact (mem_posDiffLocus_iff.mp h).1
    · exact (mem_negDiffLocus_iff.mp h).1
  have hD_ne : ∀ ξ ∈ U, diffusivity P (φ ξ) ≠ 0 := by
    rintro ξ (h | h)
    · exact (mem_posDiffLocus_iff.mp h).2.ne'
    · exact (mem_negDiffLocus_iff.mp h).2.ne
  obtain ⟨Q, hQ_c2, hQ_eq, hQd_eq⟩ := exists_contDiff_two_eqOn_Icc hP
  have hPφ_c1 := htw.contDiffOn_potential_comp_contLocus hP hg
  have hPφ_open := htw.2.1.isOpen_contLocus htw.1.isOpen
  -- Step 1: Differentiability of `φ` on `U` via `HasDerivAt.of_comp_left`
  have hφ_hd : ∀ ξ ∈ U, HasDerivAt φ (deriv (P ∘ φ) ξ / diffusivity P (φ ξ)) ξ := by
    intro ξ hξ
    have hξc := hU_sub hξ
    have hξI := (mem_contLocus_iff.mp hξc).1
    have hQ_at : HasDerivAt Q (diffusivity P (φ ξ)) (φ ξ) := by
      rw [← hQd_eq (htw.2.1.1 ξ hξI)]
      exact ((hQ_c2.differentiable (by simp)) (φ ξ)).hasDerivAt
    have hPφ_at : HasDerivAt (P ∘ φ) (deriv (P ∘ φ) ξ) ξ :=
      ((hPφ_c1.differentiableOn one_ne_zero ξ hξc).differentiableAt
        (hPφ_open.mem_nhds hξc)).hasDerivAt
    have hcomp : Q ∘ φ =ᶠ[𝓝 ξ] P ∘ φ := by
      filter_upwards [htw.1.isOpen.mem_nhds hξI] with x hx
      exact hQ_eq (htw.2.1.1 x hx)
    exact HasDerivAt.of_comp_left (htw.2.1.2.2.1 ξ hξc) hQ_at hPφ_at (hD_ne ξ hξ) hcomp
  have hchain : ∀ ξ ∈ U, deriv (P ∘ φ) ξ = diffusivity P (φ ξ) * deriv φ ξ := by
    intro ξ hξ
    rw [(hφ_hd ξ hξ).deriv, mul_div_cancel₀ _ (hD_ne ξ hξ)]
  -- Step 2: `φ` is `C^1` on `U`
  have hdPφ_cont_U : ContinuousOn (deriv (P ∘ φ)) U :=
    (hPφ_c1.continuousOn_deriv_of_isOpen hPφ_open (by simp)).mono hU_sub
  have hφ_c1 : ContDiffOn ℝ 1 φ U := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hU_open]
    refine ⟨fun ξ hξ ↦ (hφ_hd ξ hξ).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    rw [contDiffOn_zero]
    have hD_cont_U : ContinuousOn (fun ξ ↦ diffusivity P (φ ξ)) U :=
      (continuousOn_diffusivity hP).comp (htw.2.1.continuousOn_contLocus.mono hU_sub)
        fun ξ hξ ↦ htw.2.1.1 ξ (mem_contLocus_iff.mp (hU_sub hξ)).1
    exact (hdPφ_cont_U.div hD_cont_U hD_ne).congr fun ξ hξ ↦ (hφ_hd ξ hξ).deriv
  -- Step 3: `P ∘ φ` is `C^2` on `U` and satisfies the classical ODE on `U`
  obtain ⟨H, _, _, hH_eq, hH_hd⟩ := htw.exists_continuousOn_flux_add_convection hP hg
  have hdPφ_hd : ∀ ξ ∈ U, HasDerivAt (deriv (P ∘ φ)) (-c * deriv φ ξ - g (φ ξ)) ξ := by
    intro ξ hξ
    have hξc := hU_sub hξ
    have hsub_hd : HasDerivAt (fun x ↦ H x - c * φ x) (-g (φ ξ) - c * deriv φ ξ) ξ :=
      (hH_hd ξ hξc).sub (((hφ_hd ξ hξ).const_mul c).congr_deriv (by rw [(hφ_hd ξ hξ).deriv]))
    have hev : deriv (P ∘ φ) =ᶠ[𝓝 ξ] fun x ↦ H x - c * φ x := by
      filter_upwards [hPφ_open.mem_nhds hξc] with x hx
      have h := hH_eq hx; dsimp only at h ⊢; linarith
    exact (hsub_hd.congr_of_eventuallyEq hev).congr_deriv (by ring)
  have hode : ∀ ξ ∈ U, iteratedDeriv 2 (P ∘ φ) ξ + c * deriv φ ξ + g (φ ξ) = 0 := by
    intro ξ hξ
    rw [iteratedDeriv_succ, iteratedDeriv_one, (hdPφ_hd ξ hξ).deriv]; ring
  have hdφ_cont_U : ContinuousOn (deriv φ) U :=
    hφ_c1.continuousOn_deriv_of_isOpen hU_open (by simp)
  have hdPφ_c1 : ContDiffOn ℝ 1 (deriv (P ∘ φ)) U := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hU_open]
    refine ⟨fun ξ hξ ↦ (hdPφ_hd ξ hξ).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    rw [contDiffOn_zero]
    have hg_cont_U : ContinuousOn (fun ξ ↦ g (φ ξ)) U :=
      hg.comp (htw.2.1.continuousOn_contLocus.mono hU_sub)
        fun ξ hξ ↦ htw.2.1.1 ξ (mem_contLocus_iff.mp (hU_sub hξ)).1
    exact ((continuousOn_const.mul hdφ_cont_U).sub hg_cont_U).congr fun ξ hξ ↦ (hdPφ_hd ξ hξ).deriv
  have hPφ_c2 : ContDiffOn ℝ 2 (P ∘ φ) U := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hU_open]
    exact ⟨(hPφ_c1.differentiableOn one_ne_zero).mono hU_sub, fun h ↦ by simp at h, hdPφ_c1⟩
  -- Step 4: `φ` is `C^2` on `U` since `deriv φ = deriv (P ∘ φ) / (deriv Q ∘ φ)` on `U`
  have hdQ_c1 : ContDiff ℝ 1 (deriv Q) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hQ_c2
    exact hQ_c2.2.2
  have hdQφ_c1 : ContDiffOn ℝ 1 (fun ξ ↦ deriv Q (φ ξ)) U := hdQ_c1.comp_contDiffOn hφ_c1
  have hdQφ_ne : ∀ ξ ∈ U, deriv Q (φ ξ) ≠ 0 := fun ξ hξ ↦ by
    rw [hQd_eq (htw.2.1.1 ξ (mem_contLocus_iff.mp (hU_sub hξ)).1)]
    exact hD_ne ξ hξ
  have hquot_c1 : ContDiffOn ℝ 1 (fun ξ ↦ deriv (P ∘ φ) ξ / deriv Q (φ ξ)) U :=
    hdPφ_c1.div hdQφ_c1 hdQφ_ne
  have hφ_c2 : ContDiffOn ℝ 2 φ U := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hU_open]
    refine ⟨fun ξ hξ ↦ (hφ_hd ξ hξ).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    refine hquot_c1.congr fun ξ hξ ↦ ?_
    rw [(hφ_hd ξ hξ).deriv, hQd_eq (htw.2.1.1 ξ (mem_contLocus_iff.mp (hU_sub hξ)).1)]
  exact ⟨hφ_c2, hPφ_c2, hchain, hode⟩

private lemma contDiffOn_union_of_isOpen {n : ℕ∞ω} {U₁ U₂ : Set ℝ} {f : ℝ → ℝ}
    (h₁ : IsOpen U₁) (h₂ : IsOpen U₂) (hf₁ : ContDiffOn ℝ n f U₁) (hf₂ : ContDiffOn ℝ n f U₂) :
    ContDiffOn ℝ n f (U₁ ∪ U₂) := by
  intro ξ hξ
  rcases hξ with hξ₁ | hξ₂
  · exact ((hf₁ ξ hξ₁).contDiffAt (h₁.mem_nhds hξ₁)).contDiffWithinAt
  · exact ((hf₂ ξ hξ₂).contDiffAt (h₂.mem_nhds hξ₂)).contDiffWithinAt

/-- Repaired interior regularity: under `IsConditionR P g`, $\varphi$ is $C^2$ on
`regLocus P I φ`. -/
theorem IsTravelingWave.contDiffOn_regLocus {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hR : IsConditionR P g) (htw : IsTravelingWave P g I c φ) :
    ContDiffOn ℝ 2 φ (regLocus P I φ) := by
  have hU₂ := (regularity_on_pos_union_negDiffLocus hR.1 hR.2.1 htw).1
  have hU₁ : ContDiffOn ℝ 2 φ (interior (zeroDiffLocus P I φ)) := by
    intro ξ hξ
    obtain ⟨r, hr, hsub⟩ := exists_Icc_subset_of_isOpen isOpen_interior hξ
    have hev : φ =ᶠ[𝓝 ξ] fun _ ↦ φ ξ := by
      filter_upwards [Ioo_mem_nhds (by linarith : ξ - r < ξ) (by linarith : ξ < ξ + r)] with x hx
      exact htw.2.1.eq_of_isPreconnected_subset_zeroDiffLocus hR isPreconnected_Ioo
        ((Ioo_subset_Icc_self.trans hsub).trans interior_subset) hx ⟨by linarith, by linarith⟩
    exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  have heq_set : regLocus P I φ = interior (zeroDiffLocus P I φ) ∪
      (posDiffLocus P I φ ∪ negDiffLocus P I φ) := by rw [regLocus_def, union_assoc]
  rw [heq_set]
  exact contDiffOn_union_of_isOpen isOpen_interior
    ((isOpen_posDiffLocus htw.1.isOpen htw.2.1 hR.1).union
      (isOpen_negDiffLocus htw.1.isOpen htw.2.1 hR.1)) hU₁ hU₂

/-- Under `IsConditionR P g`, $P \circ \varphi$ is $C^2$ on `regLocus P I φ`. -/
theorem IsTravelingWave.contDiffOn_potential_comp_regLocus {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    {φ : ℝ → ℝ} (hR : IsConditionR P g) (htw : IsTravelingWave P g I c φ) :
    ContDiffOn ℝ 2 (P ∘ φ) (regLocus P I φ) := by
  have hU₂ := (regularity_on_pos_union_negDiffLocus hR.1 hR.2.1 htw).2.1
  have hU₁ : ContDiffOn ℝ 2 (P ∘ φ) (interior (zeroDiffLocus P I φ)) := by
    intro ξ hξ
    obtain ⟨r, hr, hsub⟩ := exists_Icc_subset_of_isOpen isOpen_interior hξ
    have hev : (P ∘ φ) =ᶠ[𝓝 ξ] fun _ ↦ P (φ ξ) := by
      filter_upwards [Ioo_mem_nhds (by linarith : ξ - r < ξ) (by linarith : ξ < ξ + r)] with x hx
      change P (φ x) = P (φ ξ)
      have hx_mem : x ∈ Ioo (ξ - r) (ξ + r) := hx
      have hξ_mem : ξ ∈ Ioo (ξ - r) (ξ + r) := ⟨by linarith, by linarith⟩
      rw [htw.2.1.eq_of_isPreconnected_subset_zeroDiffLocus hR isPreconnected_Ioo
        ((Ioo_subset_Icc_self.trans hsub).trans interior_subset) hx_mem hξ_mem]
    exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  have heq_set : regLocus P I φ = interior (zeroDiffLocus P I φ) ∪
      (posDiffLocus P I φ ∪ negDiffLocus P I φ) := by rw [regLocus_def, union_assoc]
  rw [heq_set]
  exact contDiffOn_union_of_isOpen isOpen_interior
    ((isOpen_posDiffLocus htw.1.isOpen htw.2.1 hR.1).union
      (isOpen_negDiffLocus htw.1.isOpen htw.2.1 hR.1)) hU₁ hU₂

/-- Chain rule $(P \circ \varphi)'(\xi) = D(\varphi(\xi))\,\varphi'(\xi)$ at every
$\xi \in \text{`regLocus P I φ`}$. -/
theorem IsTravelingWave.deriv_potential_comp_eq_of_mem_regLocus {P g : ℝ → ℝ} {I : Set ℝ}
    {c : ℝ} {φ : ℝ → ℝ} (hR : IsConditionR P g) (htw : IsTravelingWave P g I c φ)
    {ξ : ℝ} (hξ : ξ ∈ regLocus P I φ) :
    deriv (P ∘ φ) ξ = diffusivity P (φ ξ) * deriv φ ξ := by
  rcases mem_regLocus_iff.mp hξ with (h0 | hp) | hn
  · obtain ⟨r, hr, hsub⟩ := exists_Icc_subset_of_isOpen isOpen_interior h0
    have hev_φ : φ =ᶠ[𝓝 ξ] fun _ ↦ φ ξ := by
      filter_upwards [Ioo_mem_nhds (by linarith : ξ - r < ξ) (by linarith : ξ < ξ + r)] with x hx
      exact htw.2.1.eq_of_isPreconnected_subset_zeroDiffLocus hR isPreconnected_Ioo
        ((Ioo_subset_Icc_self.trans hsub).trans interior_subset) hx ⟨by linarith, by linarith⟩
    have hev_Pφ : (P ∘ φ) =ᶠ[𝓝 ξ] fun _ ↦ P (φ ξ) :=
      hev_φ.mono fun x hx ↦ congrArg P hx
    rw [((hasDerivAt_const ξ (P (φ ξ))).congr_of_eventuallyEq hev_Pφ).deriv,
      (htw.diffusivity_and_reaction_eq_zero_of_mem_interior_zeroDiffLocus hR h0).1, zero_mul]
  · exact (regularity_on_pos_union_negDiffLocus hR.1 hR.2.1 htw).2.2.1 ξ (Or.inl hp)
  · exact (regularity_on_pos_union_negDiffLocus hR.1 hR.2.1 htw).2.2.1 ξ (Or.inr hn)

/-- Pointwise traveling-wave ODE $(P \circ \varphi)''(\xi) + c\,\varphi'(\xi) + g(\varphi(\xi)) = 0$
at every $\xi \in \text{`regLocus P I φ`}$. -/
theorem IsTravelingWave.ode_of_mem_regLocus {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hR : IsConditionR P g) (htw : IsTravelingWave P g I c φ) {ξ : ℝ}
    (hξ : ξ ∈ regLocus P I φ) :
    iteratedDeriv 2 (P ∘ φ) ξ + c * deriv φ ξ + g (φ ξ) = 0 := by
  rcases mem_regLocus_iff.mp hξ with (h0 | hp) | hn
  · obtain ⟨r, hr, hsub⟩ := exists_Icc_subset_of_isOpen isOpen_interior h0
    have hev_φ : φ =ᶠ[𝓝 ξ] fun _ ↦ φ ξ := by
      filter_upwards [Ioo_mem_nhds (by linarith : ξ - r < ξ) (by linarith : ξ < ξ + r)] with x hx
      exact htw.2.1.eq_of_isPreconnected_subset_zeroDiffLocus hR isPreconnected_Ioo
        ((Ioo_subset_Icc_self.trans hsub).trans interior_subset) hx ⟨by linarith, by linarith⟩
    have hev_Pφ : (P ∘ φ) =ᶠ[𝓝 ξ] fun _ ↦ P (φ ξ) :=
      hev_φ.mono fun x hx ↦ congrArg P hx
    have hderiv_φ : deriv φ ξ = 0 :=
      ((hasDerivAt_const ξ (φ ξ)).congr_of_eventuallyEq hev_φ).deriv
    have hderiv2_Pφ : iteratedDeriv 2 (P ∘ φ) ξ = 0 := by
      have hev_d : deriv (P ∘ φ) =ᶠ[𝓝 ξ] fun _ ↦ 0 := by
        filter_upwards [Ioo_mem_nhds (by linarith : ξ - r < ξ) (by linarith : ξ < ξ + r)] with y hy
        have hev_y : (P ∘ φ) =ᶠ[𝓝 y] fun _ ↦ P (φ ξ) := by
          filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
          change P (φ z) = P (φ ξ)
          have hz_mem : z ∈ Ioo (ξ - r) (ξ + r) := hz
          have hξ_mem : ξ ∈ Ioo (ξ - r) (ξ + r) := ⟨by linarith, by linarith⟩
          rw [htw.2.1.eq_of_isPreconnected_subset_zeroDiffLocus hR isPreconnected_Ioo
            ((Ioo_subset_Icc_self.trans hsub).trans interior_subset) hz_mem hξ_mem]
        exact ((hasDerivAt_const y (P (φ ξ))).congr_of_eventuallyEq hev_y).deriv
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        ((hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq hev_d).deriv]
    rw [hderiv2_Pφ, hderiv_φ,
      (htw.diffusivity_and_reaction_eq_zero_of_mem_interior_zeroDiffLocus hR h0).2]; ring
  · exact (regularity_on_pos_union_negDiffLocus hR.1 hR.2.1 htw).2.2.2 ξ (Or.inl hp)
  · exact (regularity_on_pos_union_negDiffLocus hR.1 hR.2.1 htw).2.2.2 ξ (Or.inr hn)

/-- Every classical traveling-wave solution under $P \in C^2([0, 1])$ and $g \in C^0([0, 1])$ is a
regular traveling-wave solution. -/
theorem IsClassicalTravelingWave.isRegularTravelingWave {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    {φ : ℝ → ℝ} (hP : ContDiffOn ℝ 2 P (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hcl : IsClassicalTravelingWave P g I c φ) :
    IsRegularTravelingWave P g I c φ := by
  obtain ⟨hI, hrng, hdiff, hac_dPφ, hode⟩ := isClassicalTravelingWave_iff.mp hcl
  have hdiffAt : ∀ ξ ∈ I, DifferentiableAt ℝ φ ξ := fun ξ hξ ↦
    (hdiff ξ hξ).differentiableAt (hI.isOpen.mem_nhds hξ)
  have hcont : ContinuousOn φ I := hdiff.continuousOn
  have hemp : jumpPoints I φ = ∅ := by
    ext ξ; simp only [mem_jumpPoints_iff, mem_empty_iff_false, iff_false, not_and]
    intro hξ ⟨_, _, hne, hl, hr⟩
    have hc := (hdiffAt ξ hξ).continuousAt.tendsto
    exact hne ((tendsto_nhds_unique hl (hc.mono_left nhdsWithin_le_nhds)).trans
      (tendsto_nhds_unique hr (hc.mono_left nhdsWithin_le_nhds)).symm)
  have hprof : IsWaveProfile I φ :=
    ⟨hrng, by rw [hemp]; exact finite_empty,
      fun ξ hξ ↦ (hdiffAt ξ (mem_contLocus_iff.mp hξ).1).continuousAt,
      fun ξ hξ ↦ (hdiffAt ξ hξ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
  obtain ⟨Q, hQ_c2, hQ_eq, _⟩ := exists_contDiff_two_eqOn_Icc hP
  have hdiff_Pφ : ∀ ξ ∈ I, DifferentiableAt ℝ (P ∘ φ) ξ := by
    intro ξ hξ
    have hQφ : DifferentiableAt ℝ (Q ∘ φ) ξ :=
      ((hQ_c2.differentiable (by simp)) (φ ξ)).comp ξ (hdiffAt ξ hξ)
    exact hQφ.congr_of_eventuallyEq <| by
      filter_upwards [hI.isOpen.mem_nhds hξ] with x hx using (hQ_eq (hrng x hx)).symm
  refine isRegularTravelingWave_iff.mpr ⟨isTravelingWave_iff.mpr ⟨hI, hprof, ?_⟩, hcont⟩
  intro ψ hψd hψc hψI
  by_cases hne_supp : (tsupport ψ).Nonempty; swap
  · rw [not_nonempty_iff_eq_empty] at hne_supp
    have hψ0 : ψ = 0 := funext fun x ↦ image_eq_zero_of_notMem_tsupport (by simp [hne_supp])
    simp [hψ0]
  have ha_mem : sInf (tsupport ψ) ∈ I := hψI (hψc.sInf_mem hne_supp)
  have hb_mem : sSup (tsupport ψ) ∈ I := hψI (hψc.sSup_mem hne_supp)
  obtain ⟨r₁, hr₁, hsub₁⟩ := exists_Icc_subset_of_isOpen hI.isOpen ha_mem
  obtain ⟨r₂, hr₂, hsub₂⟩ := exists_Icc_subset_of_isOpen hI.isOpen hb_mem
  set a := sInf (tsupport ψ) - r₁
  set b := sSup (tsupport ψ) + r₂
  have haI : a ∈ I := hsub₁ ⟨le_rfl, by linarith⟩
  have hbI : b ∈ I := hsub₂ ⟨by linarith, le_rfl⟩
  have hab : a < b := by
    have hle : sInf (tsupport ψ) ≤ sSup (tsupport ψ) :=
      csInf_le_csSup hne_supp hψc.isBounded.bddBelow hψc.isBounded.bddAbove
    dsimp only [a, b]; linarith
  have hψs : tsupport ψ ⊆ Ioo a b := fun x hx ↦
    ⟨lt_of_lt_of_le (by dsimp only [a]; linarith) (csInf_le hψc.isBounded.bddBelow hx),
      lt_of_le_of_lt (le_csSup hψc.isBounded.bddAbove hx) (by dsimp only [b]; linarith)⟩
  have hsubIcc : Icc a b ⊆ I :=
    (uIcc_of_le hab.le) ▸ hI.ordConnected.uIcc_subset haI hbI
  have hψa : ψ a = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hψs h).1.ne rfl
  have hψb : ψ b = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hψs h).2.ne rfl
  have hdψa : deriv ψ a = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ (hψs (tsupport_deriv_subset h)).1.ne rfl
  have hdψb : deriv ψ b = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ (hψs (tsupport_deriv_subset h)).2.ne rfl
  -- Step A: `∫ P(φ) ψ'' = ∫ (P ∘ φ)'' ψ` on `a..b`
  have hdPφ_ac := hac_dPφ a haI b hbI
  have hψ_ac : AbsolutelyContinuousOnInterval ψ a b :=
    ((hψd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn).absolutelyContinuousOnInterval
  have hPφ_ibp : ∫ ξ, P (φ ξ) * iteratedDeriv 2 ψ ξ =
      ∫ ξ in a..b, iteratedDeriv 2 (P ∘ φ) ξ * ψ ξ := by
    have h1 : ∫ ξ, P (φ ξ) * iteratedDeriv 2 ψ ξ =
        ∫ ξ in a..b, P (φ ξ) * deriv (deriv ψ) ξ := by
      have heq_fn : (fun ξ ↦ P (φ ξ) * iteratedDeriv 2 ψ ξ) =
          fun ξ ↦ P (φ ξ) * deriv (deriv ψ) ξ := by
        ext ξ; rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [heq_fn, intervalIntegral.integral_of_le hab.le]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by
        have hnot : ξ ∉ tsupport ψ := fun hm ↦ hξ ⟨(hψs hm).1, (hψs hm).2.le⟩
        rw [deriv_of_notMem_tsupport (fun h ↦ hnot (tsupport_deriv_subset h)), mul_zero]).symm
    have hprod_hd : ∀ ξ ∈ uIcc a b, HasDerivAt (fun x ↦ P (φ x) * deriv ψ x)
        (deriv (P ∘ φ) ξ * deriv ψ ξ + P (φ ξ) * deriv (deriv ψ) ξ) ξ := fun ξ hξ ↦ by
      rw [uIcc_of_le hab.le] at hξ
      exact ((hdiff_Pφ ξ (hsubIcc hξ)).hasDerivAt).fun_mul
        ((((contDiff_infty_iff_deriv.mp hψd).2.differentiable (by simp)) ξ).hasDerivAt)
    have hint1 : IntervalIntegrable (fun ξ ↦ deriv (P ∘ φ) ξ * deriv ψ ξ) volume a b :=
      (hdPφ_ac.continuousOn.mul (hψd.continuous_deriv (by simp)).continuousOn).intervalIntegrable
    have hint2 : IntervalIntegrable (fun ξ ↦ P (φ ξ) * deriv (deriv ψ) ξ) volume a b :=
      (((hP.continuousOn.comp (hcont.mono (hI.ordConnected.uIcc_subset haI hbI))
        fun x hx ↦ hrng x (hI.ordConnected.uIcc_subset haI hbI hx))).mul
        (((contDiff_infty_iff_deriv.mp hψd).2.continuous_deriv
          (by simp)).continuousOn)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_hd (hint1.add hint2)
    rw [intervalIntegral.integral_add hint1 hint2, hdψb, hdψa, mul_zero, mul_zero, sub_self] at hftc
    have hstep1 : ∫ ξ in a..b, P (φ ξ) * deriv (deriv ψ) ξ =
        -∫ ξ in a..b, deriv (P ∘ φ) ξ * deriv ψ ξ := by linarith
    have hstep2 := hdPφ_ac.integral_mul_deriv_eq_deriv_mul hψ_ac
    rw [hψb, hψa, mul_zero, mul_zero, sub_self, zero_sub] at hstep2
    have hstep3 : ∫ ξ in a..b, deriv (deriv (P ∘ φ)) ξ * ψ ξ =
        ∫ ξ in a..b, iteratedDeriv 2 (P ∘ φ) ξ * ψ ξ := by
      congr 1; ext ξ; rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h1, hstep1, hstep2, neg_neg, hstep3]
  -- Step B: `c * ∫ φ ψ' = -∫ c φ' ψ` on `a..b`
  have hcφ_ibp : c * (∫ ξ, φ ξ * deriv ψ ξ) = -∫ ξ in a..b, (c * deriv φ ξ) * ψ ξ := by
    by_cases hc0 : c = 0
    · simp [hc0]
    have h1 : ∫ ξ, φ ξ * deriv ψ ξ = ∫ ξ in a..b, φ ξ * deriv ψ ξ := by
      rw [intervalIntegral.integral_of_le hab.le]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by
        have hn : ξ ∉ tsupport (deriv ψ) := fun hm ↦
          hξ ⟨(hψs (tsupport_deriv_subset hm)).1, (hψs (tsupport_deriv_subset hm)).2.le⟩
        rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]).symm
    have hode_ab : ∀ᵐ ξ ∂volume, ξ ∈ uIoc a b →
        deriv φ ξ * ψ ξ = (-c⁻¹) * (deriv (deriv (P ∘ φ)) ξ + g (φ ξ)) * ψ ξ := by
      have hm := (ae_restrict_iff' hI.measurableSet).mp hode
      filter_upwards [hm] with ξ hξ hmem
      have hu : ξ ∈ uIcc a b := uIoc_subset_uIcc hmem
      rw [uIcc_of_le hab.le] at hu
      have h0 := hξ (hsubIcc hu)
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h0
      have hd_eq : deriv φ ξ = (-c⁻¹) * (deriv (deriv (P ∘ φ)) ξ + g (φ ξ)) := by
        field_simp; linarith
      rw [hd_eq]
    have hint_rhs : IntervalIntegrable
        (fun ξ ↦ (-c⁻¹) * (deriv (deriv (P ∘ φ)) ξ + g (φ ξ)) * ψ ξ) volume a b := by
      have hi_d2 : IntervalIntegrable (deriv (deriv (P ∘ φ))) volume a b :=
        hdPφ_ac.intervalIntegrable_deriv
      have hi_g : IntervalIntegrable (fun ξ ↦ g (φ ξ)) volume a b :=
        (hg.comp (hcont.mono (hI.ordConnected.uIcc_subset haI hbI))
          fun x hx ↦ hrng x (hI.ordConnected.uIcc_subset haI hbI hx)).intervalIntegrable
      have hrew : (fun ξ ↦ (-c⁻¹) * (deriv (deriv (P ∘ φ)) ξ + g (φ ξ)) * ψ ξ) =
          fun ξ ↦ ((-c⁻¹) * (deriv (deriv (P ∘ φ)) ξ + g (φ ξ))) * ψ ξ := by ext ξ; ring
      rw [hrew]
      exact ((hi_d2.add hi_g).const_mul (-c⁻¹)).mul_continuousOn hψd.continuous.continuousOn
    have hint_dφψ : IntervalIntegrable (fun ξ ↦ deriv φ ξ * ψ ξ) volume a b :=
      hint_rhs.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
        (hode_ab.mono fun _ h hm ↦ (h hm).symm))
    have hint_φdψ : IntervalIntegrable (fun ξ ↦ φ ξ * deriv ψ ξ) volume a b :=
      ((hcont.mono (hI.ordConnected.uIcc_subset haI hbI)).mul
        (hψd.continuous_deriv (by simp)).continuousOn).intervalIntegrable
    have hprod_hd : ∀ ξ ∈ uIcc a b, HasDerivAt (fun x ↦ φ x * ψ x)
        (deriv φ ξ * ψ ξ + φ ξ * deriv ψ ξ) ξ := fun ξ hξ ↦ by
      rw [uIcc_of_le hab.le] at hξ
      exact ((hdiffAt ξ (hsubIcc hξ)).hasDerivAt).fun_mul
        (((hψd.differentiable (by simp)) ξ).hasDerivAt)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_hd (hint_dφψ.add hint_φdψ)
    rw [intervalIntegral.integral_add hint_dφψ hint_φdψ, hψb, hψa,
      mul_zero, mul_zero, sub_self] at hftc
    have hstep : ∫ ξ in a..b, φ ξ * deriv ψ ξ = -∫ ξ in a..b, deriv φ ξ * ψ ξ := by linarith
    have hmul_rew : (fun ξ ↦ (c * deriv φ ξ) * ψ ξ) = fun ξ ↦ c * (deriv φ ξ * ψ ξ) := by
      ext ξ; ring
    rw [h1, hstep, hmul_rew, intervalIntegral.integral_const_mul]; ring
  have hg_eq : ∫ ξ, g (φ ξ) * ψ ξ = ∫ ξ in a..b, g (φ ξ) * ψ ξ := by
    rw [intervalIntegral.integral_of_le hab.le]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hξ ⟨(hψs hm).1, (hψs hm).2.le⟩,
        mul_zero]).symm
  -- Step C: Combine via the a.e. ODE on `I`
  have hint_d2ψ : IntervalIntegrable (fun ξ ↦ iteratedDeriv 2 (P ∘ φ) ξ * ψ ξ) volume a b := by
    have heq_fn : (fun ξ ↦ iteratedDeriv 2 (P ∘ φ) ξ * ψ ξ) =
        fun ξ ↦ deriv (deriv (P ∘ φ)) ξ * ψ ξ := by
      ext ξ; rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [heq_fn]
    exact hdPφ_ac.intervalIntegrable_deriv.mul_continuousOn hψd.continuous.continuousOn
  have hint_gψ : IntervalIntegrable (fun ξ ↦ g (φ ξ) * ψ ξ) volume a b :=
    ((hg.comp (hcont.mono (hI.ordConnected.uIcc_subset haI hbI))
      fun x hx ↦ hrng x (hI.ordConnected.uIcc_subset haI hbI hx)).mul
      hψd.continuous.continuousOn).intervalIntegrable
  have hae_sum : ∀ᵐ ξ ∂volume, ξ ∈ uIoc a b →
      -(c * deriv φ ξ) * ψ ξ - g (φ ξ) * ψ ξ = iteratedDeriv 2 (P ∘ φ) ξ * ψ ξ := by
    have hm := (ae_restrict_iff' hI.measurableSet).mp hode
    filter_upwards [hm] with ξ hξ hmem
    have hu : ξ ∈ uIcc a b := uIoc_subset_uIcc hmem
    rw [uIcc_of_le hab.le] at hu
    have h0 := hξ (hsubIcc hu)
    have h1 : -(c * deriv φ ξ) - g (φ ξ) = iteratedDeriv 2 (P ∘ φ) ξ := by linarith
    calc -(c * deriv φ ξ) * ψ ξ - g (φ ξ) * ψ ξ
        = (-(c * deriv φ ξ) - g (φ ξ)) * ψ ξ := by ring
      _ = iteratedDeriv 2 (P ∘ φ) ξ * ψ ξ := by rw [h1]
  have hint_cdφψ : IntervalIntegrable (fun ξ ↦ -(c * deriv φ ξ) * ψ ξ) volume a b := by
    have hcongr : ∀ᵐ ξ ∂volume.restrict (uIoc a b),
        iteratedDeriv 2 (P ∘ φ) ξ * ψ ξ + g (φ ξ) * ψ ξ = -(c * deriv φ ξ) * ψ ξ := by
      filter_upwards [(ae_restrict_iff' measurableSet_uIoc).mpr hae_sum] with ξ hξ
      linarith
    exact (hint_d2ψ.add hint_gψ).congr_ae hcongr
  have hneg_int : -∫ ξ in a..b, (c * deriv φ ξ) * ψ ξ =
      ∫ ξ in a..b, -(c * deriv φ ξ) * ψ ξ := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext ξ; ring
  rw [hPφ_ibp, hcφ_ibp, hneg_int, hg_eq, ← intervalIntegral.integral_sub hint_cdφψ hint_gψ]
  exact (intervalIntegral.integral_congr_ae hae_sum).symm

/-- Equivalence between `IsRegularTravelingWave` and `IsClassicalTravelingWave` whenever
`contLocus I φ = regLocus P I φ`. -/
theorem isRegularTravelingWave_iff_isClassicalTravelingWave_of_contLocus_eq_regLocus
    {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ} (hR : IsConditionR P g)
    (hloc : contLocus I φ = regLocus P I φ) :
    IsRegularTravelingWave P g I c φ ↔ IsClassicalTravelingWave P g I c φ := by
  refine ⟨fun hreg ↦ ?_, fun hcl ↦ hcl.isRegularTravelingWave hR.1 hR.2.1⟩
  have htw := hreg.1
  have hemp : jumpPoints I φ = ∅ :=
    (htw.2.1.jumpPoints_eq_empty_iff_continuousOn htw.1.isOpen).mpr hreg.2
  have hI_eq : I = regLocus P I φ := by
    rw [← hloc, contLocus_def, hemp, sdiff_empty]
  have hφ_c2 : ContDiffOn ℝ 2 φ I := hI_eq ▸ htw.contDiffOn_regLocus hR
  have hPφ_c2 : ContDiffOn ℝ 2 (P ∘ φ) I := hI_eq ▸ htw.contDiffOn_potential_comp_regLocus hR
  have hdPφ_c1 : ContDiffOn ℝ 1 (deriv (P ∘ φ)) I := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen htw.1.isOpen] at hPφ_c2
    exact hPφ_c2.2.2
  refine isClassicalTravelingWave_iff.mpr ⟨htw.1, htw.2.1.1, hφ_c2.differentiableOn (by simp),
    fun a ha b hb ↦ (hdPφ_c1.mono (htw.1.ordConnected.uIcc_subset ha hb)
      ).absolutelyContinuousOnInterval, ?_⟩
  refine ae_restrict_of_forall_mem htw.1.measurableSet fun ξ hξ ↦ ?_
  exact htw.ode_of_mem_regLocus hR (hI_eq ▸ hξ)

/-- Equivalence between `IsRegularTravelingWave` and `IsClassicalTravelingWave` when
$I_+ \cup I_- = I$. -/
theorem isRegularTravelingWave_iff_isClassicalTravelingWave_of_pos_union_neg_eq {P g : ℝ → ℝ}
    {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ} (hR : IsConditionR P g)
    (hpm : posDiffLocus P I φ ∪ negDiffLocus P I φ = I) :
    IsRegularTravelingWave P g I c φ ↔ IsClassicalTravelingWave P g I c φ := by
  refine isRegularTravelingWave_iff_isClassicalTravelingWave_of_contLocus_eq_regLocus hR ?_
  refine Subset.antisymm ?_ regLocus_subset_contLocus
  intro ξ hξ
  have hmem : ξ ∈ posDiffLocus P I φ ∪ negDiffLocus P I φ := hpm.symm ▸ (mem_contLocus_iff.mp hξ).1
  rcases hmem with hp | hn
  · exact mem_regLocus_iff.mpr (Or.inl (Or.inr hp))
  · exact mem_regLocus_iff.mpr (Or.inr hn)

/-- Counterexample potential $P(u) := (u - 1/2)^2$ satisfying condition `(R)`. -/
def counterexamplePotential (u : ℝ) : ℝ := (u - 1 / 2) ^ 2

theorem counterexamplePotential_def : counterexamplePotential = fun u : ℝ ↦ (u - 1 / 2) ^ 2 := rfl

@[simp, grind =] theorem counterexamplePotential_apply (u : ℝ) :
    counterexamplePotential u = (u - 1 / 2) ^ 2 := rfl

/-- Counterexample reaction $g(u) := 8u(u - 1)$ satisfying condition `(R)`. -/
def counterexampleReaction (u : ℝ) : ℝ := 8 * u * (u - 1)

theorem counterexampleReaction_def : counterexampleReaction = fun u : ℝ ↦ 8 * u * (u - 1) := rfl

@[simp, grind =] theorem counterexampleReaction_apply (u : ℝ) :
    counterexampleReaction u = 8 * u * (u - 1) := rfl

/-- Continuous stationary wave profile $\varphi(\xi) := 1/2 + 2^{-1/2}|\sin(\sqrt{2}\,\xi)|$ on
$(-1/2, 1/2)$ with a corner at $\xi = 0 \in \partial I_0 \cap \mathrm{int}(I_*)$. -/
noncomputable def counterexampleProfile (ξ : ℝ) : ℝ :=
  1 / 2 + (Real.sqrt 2)⁻¹ * |Real.sin (Real.sqrt 2 * ξ)|

theorem counterexampleProfile_def :
    counterexampleProfile = fun ξ : ℝ ↦ 1 / 2 + (Real.sqrt 2)⁻¹ * |Real.sin (Real.sqrt 2 * ξ)| :=
  rfl

@[simp, grind =] theorem counterexampleProfile_apply (ξ : ℝ) :
    counterexampleProfile ξ = 1 / 2 + (Real.sqrt 2)⁻¹ * |Real.sin (Real.sqrt 2 * ξ)| := rfl

/-- Explicit counterexample showing that under condition `(R)`, a regular traveling-wave profile
need not be differentiable (hence need not be $C^2$) on all of $\mathrm{int}(I_*)$. -/
theorem not_contDiffOn_interior_contLocus_counterexample :
    IsConditionR counterexamplePotential counterexampleReaction ∧
      IsRegularTravelingWave counterexamplePotential counterexampleReaction
        (Ioo (-1 / 2) (1 / 2)) 0 counterexampleProfile ∧
      (0 : ℝ) ∈ interior (contLocus (Ioo (-1 / 2) (1 / 2)) counterexampleProfile) ∧
      ¬ DifferentiableAt ℝ counterexampleProfile 0 ∧
      ¬ ContDiffOn ℝ 2 counterexampleProfile
          (interior (contLocus (Ioo (-1 / 2) (1 / 2)) counterexampleProfile)) := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := hsqrt2_pos.ne'
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  -- 1. `IsConditionR`
  have hP_cd : ContDiff ℝ ∞ counterexamplePotential := by
    rw [counterexamplePotential_def]
    exact (contDiff_id.sub contDiff_const).pow 2
  have hg_cd : ContDiff ℝ ∞ counterexampleReaction := by
    rw [counterexampleReaction_def]
    exact (contDiff_const.mul contDiff_id).mul (contDiff_id.sub contDiff_const)
  have hD_eq : ∀ u ∈ Icc (0 : ℝ) 1, diffusivity counterexamplePotential u = 2 * (u - 1 / 2) := by
    intro u hu
    have hhd : HasDerivAt counterexamplePotential (2 * (u - 1 / 2) ^ (2 - 1) * 1) u := by
      rw [counterexamplePotential_def]
      exact ((hasDerivAt_id u).sub_const (1 / 2)).pow 2
    rw [diffusivity_eq_deriv_of_differentiableAt hu hhd.differentiableAt, hhd.deriv]
    ring
  have hR : IsConditionR counterexamplePotential counterexampleReaction := by
    refine isConditionR_iff.mpr ⟨(hP_cd.of_le (by simp)).contDiffOn, hg_cd.continuous.continuousOn,
      ?_, ?_⟩
    · refine (finite_singleton (1 / 2 : ℝ)).subset fun u hu ↦ ?_
      have h0 := hu.2; rw [hD_eq u hu.1] at h0
      simp only [mem_singleton_iff]; linarith
    · refine ((finite_singleton (0 : ℝ)).insert 1).subset fun u hu ↦ ?_
      have h0 := hu.2; rw [counterexampleReaction_apply] at h0
      have hmul : u * (u - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with rfl | h1
      · simp
      · simp [sub_eq_zero.mp h1]
  -- 2. Range, continuity, and weak solution property of `counterexampleProfile` on `(-1/2, 1/2)`
  set I₀ : Set ℝ := Ioo (-1 / 2) (1 / 2)
  have hφ_cont : Continuous counterexampleProfile := by
    rw [counterexampleProfile_def]
    exact continuous_const.add (continuous_const.mul
      (continuous_abs.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))))
  have hφ_rng : ∀ ξ ∈ I₀, counterexampleProfile ξ ∈ Icc (0 : ℝ) 1 := by
    intro ξ hξ
    rw [counterexampleProfile_apply]
    have hnonneg : 0 ≤ (Real.sqrt 2)⁻¹ * |Real.sin (Real.sqrt 2 * ξ)| :=
      mul_nonneg (inv_nonneg.mpr hsqrt2_pos.le) (abs_nonneg _)
    have hbound : (Real.sqrt 2)⁻¹ * |Real.sin (Real.sqrt 2 * ξ)| < 1 / 2 := by
      have h1 : |Real.sin (Real.sqrt 2 * ξ)| ≤ |Real.sqrt 2 * ξ| := Real.abs_sin_le_abs
      have h2 : |Real.sqrt 2 * ξ| = Real.sqrt 2 * |ξ| := by
        rw [abs_mul, abs_of_pos hsqrt2_pos]
      have h3 : |ξ| < 1 / 2 := abs_lt.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
      calc (Real.sqrt 2)⁻¹ * |Real.sin (Real.sqrt 2 * ξ)|
          ≤ (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * |ξ|) := by
            gcongr; exact h2 ▸ h1
        _ = |ξ| := inv_mul_cancel_left₀ hsqrt2_ne |ξ|
        _ < 1 / 2 := h3
    exact ⟨by linarith, by linarith⟩
  have hemp : jumpPoints I₀ counterexampleProfile = ∅ := by
    ext ξ; simp only [mem_jumpPoints_iff, mem_empty_iff_false, iff_false, not_and]
    intro _ ⟨_, _, hne, hl, hr⟩
    exact hne ((tendsto_nhds_unique hl (hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ).trans (tendsto_nhds_unique hr
        (hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).symm)
  have hcontLocus_eq : contLocus I₀ counterexampleProfile = I₀ := by
    rw [contLocus_def, hemp, sdiff_empty]
  have hprof : IsWaveProfile I₀ counterexampleProfile :=
    ⟨hφ_rng, by rw [hemp]; exact finite_empty,
      fun ξ _ ↦ hφ_cont.continuousAt,
      fun ξ _ ↦ hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
  -- `P ∘ φ` equals `(1/2) * sin(√2 ξ)^2` everywhere on `ℝ`
  have hPφ_eq : counterexamplePotential ∘ counterexampleProfile =
      fun ξ : ℝ ↦ (1 / 2 : ℝ) * Real.sin (Real.sqrt 2 * ξ) ^ 2 := by
    ext ξ
    simp only [Function.comp_apply, counterexamplePotential_apply, counterexampleProfile_apply]
    have hsq_abs : |Real.sin (Real.sqrt 2 * ξ)| ^ 2 = Real.sin (Real.sqrt 2 * ξ) ^ 2 :=
      sq_abs _
    calc (1 / 2 + (Real.sqrt 2)⁻¹ * |Real.sin (Real.sqrt 2 * ξ)| - 1 / 2) ^ 2
        = ((Real.sqrt 2)⁻¹) ^ 2 * |Real.sin (Real.sqrt 2 * ξ)| ^ 2 := by ring
      _ = (Real.sqrt 2 ^ 2)⁻¹ * Real.sin (Real.sqrt 2 * ξ) ^ 2 := by rw [inv_pow, hsq_abs]
      _ = (1 / 2 : ℝ) * Real.sin (Real.sqrt 2 * ξ) ^ 2 := by rw [hsqrt2_sq]; ring
  have hgφ_eq : ∀ ξ : ℝ, counterexampleReaction (counterexampleProfile ξ) =
      4 * Real.sin (Real.sqrt 2 * ξ) ^ 2 - 2 := by
    intro ξ
    have hid : ∀ u : ℝ, counterexampleReaction u = 8 * counterexamplePotential u - 2 := fun u ↦ by
      simp only [counterexampleReaction_apply, counterexamplePotential_apply]; ring
    rw [hid]
    have hp := congr_fun hPφ_eq ξ
    simp only [Function.comp_apply] at hp
    rw [hp]; ring
  set F : ℝ → ℝ := fun ξ ↦ (1 / 2 : ℝ) * Real.sin (Real.sqrt 2 * ξ) ^ 2
  have hsin_hd : ∀ ξ : ℝ, HasDerivAt (fun x : ℝ ↦ Real.sin (Real.sqrt 2 * x))
      (Real.cos (Real.sqrt 2 * ξ) * Real.sqrt 2) ξ := fun ξ ↦
    ((Real.hasDerivAt_sin (Real.sqrt 2 * ξ)).comp ξ
      (((hasDerivAt_id ξ).const_mul (Real.sqrt 2)).congr_deriv (by ring)) :
      HasDerivAt (Real.sin ∘ (fun x : ℝ ↦ Real.sqrt 2 * x)) _ ξ)
  have hcos_hd : ∀ ξ : ℝ, HasDerivAt (fun x : ℝ ↦ Real.cos (Real.sqrt 2 * x))
      (-Real.sin (Real.sqrt 2 * ξ) * Real.sqrt 2) ξ := fun ξ ↦
    ((Real.hasDerivAt_cos (Real.sqrt 2 * ξ)).comp ξ
      (((hasDerivAt_id ξ).const_mul (Real.sqrt 2)).congr_deriv (by ring)) :
      HasDerivAt (Real.cos ∘ (fun x : ℝ ↦ Real.sqrt 2 * x)) _ ξ)
  have hF_hd1 : ∀ ξ : ℝ,
      HasDerivAt F (Real.sqrt 2 * Real.sin (Real.sqrt 2 * ξ) * Real.cos (Real.sqrt 2 * ξ)) ξ :=
    fun ξ ↦ (((hsin_hd ξ).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hF_d1 : deriv F =
      fun ξ ↦ Real.sqrt 2 * Real.sin (Real.sqrt 2 * ξ) * Real.cos (Real.sqrt 2 * ξ) :=
    funext fun ξ ↦ (hF_hd1 ξ).deriv
  have hF_hd2 : ∀ ξ : ℝ,
      HasDerivAt (deriv F) (2 - 4 * Real.sin (Real.sqrt 2 * ξ) ^ 2) ξ := by
    intro ξ
    rw [hF_d1]
    have hprod := ((hsin_hd ξ).const_mul (Real.sqrt 2)).fun_mul (hcos_hd ξ)
    refine hprod.congr_deriv ?_
    have hsc := Real.sin_sq_add_cos_sq (Real.sqrt 2 * ξ)
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc Real.sqrt 2 * (Real.cos (Real.sqrt 2 * ξ) * Real.sqrt 2) * Real.cos (Real.sqrt 2 * ξ) +
          Real.sqrt 2 * Real.sin (Real.sqrt 2 * ξ) * (-Real.sin (Real.sqrt 2 * ξ) * Real.sqrt 2)
        = (Real.sqrt 2 * Real.sqrt 2) *
            (Real.cos (Real.sqrt 2 * ξ) ^ 2 - Real.sin (Real.sqrt 2 * ξ) ^ 2) := by ring
      _ = 2 * (1 - 2 * Real.sin (Real.sqrt 2 * ξ) ^ 2) := by rw [hsq]; linarith
      _ = 2 - 4 * Real.sin (Real.sqrt 2 * ξ) ^ 2 := by ring
  have hF_cd : ContDiff ℝ ∞ F :=
    contDiff_const.mul ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2)
  have htw : IsRegularTravelingWave counterexamplePotential counterexampleReaction I₀ 0
      counterexampleProfile := by
    refine isRegularTravelingWave_iff.mpr
      ⟨isTravelingWave_iff.mpr ⟨isOpenInterval_Ioo (by norm_num), hprof, ?_⟩,
        hφ_cont.continuousOn⟩
    intro ψ hψd hψc hψI
    have hψs : tsupport ψ ⊆ Ioo (-1 / 2) (1 / 2) := hψI
    have hψa : ψ (-1 / 2) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hψs h).1.ne rfl
    have hψb : ψ (1 / 2) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hψs h).2.ne rfl
    have hdψa : deriv ψ (-1 / 2) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ (hψs (tsupport_deriv_subset h)).1.ne rfl
    have hdψb : deriv ψ (1 / 2) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ (hψs (tsupport_deriv_subset h)).2.ne rfl
    have hF_ac : AbsolutelyContinuousOnInterval F (-1 / 2) (1 / 2) :=
      ((hF_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn).absolutelyContinuousOnInterval
    have hdF_ac : AbsolutelyContinuousOnInterval (deriv F) (-1 / 2) (1 / 2) :=
      ((((contDiff_infty_iff_deriv.mp hF_cd).2).of_le
        (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn).absolutelyContinuousOnInterval
    have hdψ_ac : AbsolutelyContinuousOnInterval (deriv ψ) (-1 / 2) (1 / 2) :=
      (((contDiff_infty_iff_deriv.mp hψd).2.of_le
        (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn).absolutelyContinuousOnInterval
    have hψ_ac : AbsolutelyContinuousOnInterval ψ (-1 / 2) (1 / 2) :=
      ((hψd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn).absolutelyContinuousOnInterval
    have hL : ∫ ξ, counterexamplePotential (counterexampleProfile ξ) * iteratedDeriv 2 ψ ξ =
        ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), F ξ * deriv (deriv ψ) ξ := by
      have heq : (fun ξ ↦ counterexamplePotential (counterexampleProfile ξ) * iteratedDeriv 2 ψ ξ) =
          fun ξ ↦ F ξ * deriv (deriv ψ) ξ := by
        ext ξ
        have hp := congr_fun hPφ_eq ξ; simp only [Function.comp_apply] at hp
        rw [hp, iteratedDeriv_succ, iteratedDeriv_one]
      rw [heq, intervalIntegral.integral_of_le (by norm_num)]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by
        have hn : ξ ∉ tsupport ψ := fun hm ↦ hξ ⟨(hψs hm).1, (hψs hm).2.le⟩
        rw [deriv_of_notMem_tsupport (fun h ↦ hn (tsupport_deriv_subset h)), mul_zero]).symm
    have hR_int : ∫ ξ, counterexampleReaction (counterexampleProfile ξ) * ψ ξ =
        ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), (4 * Real.sin (Real.sqrt 2 * ξ) ^ 2 - 2) * ψ ξ := by
      have heq : (fun ξ ↦ counterexampleReaction (counterexampleProfile ξ) * ψ ξ) =
          fun ξ ↦ (4 * Real.sin (Real.sqrt 2 * ξ) ^ 2 - 2) * ψ ξ := by
        ext ξ; rw [hgφ_eq]
      rw [heq, intervalIntegral.integral_of_le (by norm_num)]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hξ ⟨(hψs hm).1, (hψs hm).2.le⟩,
          mul_zero]).symm
    rw [hL, zero_mul, zero_sub, hR_int,
      hF_ac.integral_mul_deriv_eq_deriv_mul hdψ_ac, hdψb, hdψa, mul_zero, mul_zero,
      sub_self, zero_sub, hdF_ac.integral_mul_deriv_eq_deriv_mul hψ_ac, hψb, hψa,
      mul_zero, mul_zero, sub_self, zero_sub, neg_neg]
    have hcongr : ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), deriv (deriv F) ξ * ψ ξ =
        -∫ ξ in (-1 / 2 : ℝ)..(1 / 2), (4 * Real.sin (Real.sqrt 2 * ξ) ^ 2 - 2) * ψ ξ := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      rw [(hF_hd2 ξ).deriv]; ring
    exact hcongr
  -- 3. Non-differentiability of `counterexampleProfile` at `0 ∈ int(I_*)`
  have h0_mem : (0 : ℝ) ∈ interior (contLocus I₀ counterexampleProfile) := by
    rw [hcontLocus_eq, interior_Ioo]; norm_num
  have hsqrt2_lt_two : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hnot_diff : ¬ DifferentiableAt ℝ counterexampleProfile 0 := by
    intro hd
    have hd_right : HasDerivWithinAt counterexampleProfile 1 (Ioi 0) 0 := by
      have hpos_f : HasDerivAt (fun ξ : ℝ ↦ 1 / 2 + (Real.sqrt 2)⁻¹ * Real.sin (Real.sqrt 2 * ξ))
          1 0 := by
        refine (((hsin_hd 0).const_mul (Real.sqrt 2)⁻¹).const_add (1 / 2 : ℝ)).congr_deriv ?_
        rw [mul_zero, Real.cos_zero, one_mul, inv_mul_cancel₀ hsqrt2_ne]
      refine hpos_f.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp)
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ξ hξ
      rw [counterexampleProfile_apply, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hsqrt2_pos.le hξ.1.le)
        (by linarith [Real.two_le_pi, hξ.2, mul_lt_mul_of_pos_left hξ.2 hsqrt2_pos])
    have hd_left : HasDerivWithinAt counterexampleProfile (-1) (Iio 0) 0 := by
      have hneg_f : HasDerivAt (fun ξ : ℝ ↦ 1 / 2 - (Real.sqrt 2)⁻¹ * Real.sin (Real.sqrt 2 * ξ))
          (-1) 0 := by
        refine ((((hsin_hd 0).const_mul (Real.sqrt 2)⁻¹).neg).const_add
          (1 / 2 : ℝ)).congr_deriv ?_
        rw [mul_zero, Real.cos_zero, one_mul, inv_mul_cancel₀ hsqrt2_ne]
      refine hneg_f.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp)
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with ξ hξ
      have hneg_arg : 0 ≤ Real.sqrt 2 * (-ξ) := mul_nonneg hsqrt2_pos.le (by linarith [hξ.2])
      have hle_pi : Real.sqrt 2 * (-ξ) ≤ Real.pi := by
        have h1 : Real.sqrt 2 * (-ξ) < Real.sqrt 2 * 1 :=
          mul_lt_mul_of_pos_left (by linarith [hξ.1]) hsqrt2_pos
        linarith [Real.two_le_pi]
      have hsin_nonpos : Real.sin (Real.sqrt 2 * ξ) ≤ 0 := by
        have hnn := Real.sin_nonneg_of_nonneg_of_le_pi hneg_arg hle_pi
        rw [mul_neg, Real.sin_neg] at hnn; linarith
      rw [counterexampleProfile_apply, abs_of_nonpos hsin_nonpos]; ring
    have h1 := (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv (Ioi 0)
      hd.hasDerivAt.hasDerivWithinAt hd_right
    have h2 := (uniqueDiffWithinAt_Iio (0 : ℝ)).eq_deriv (Iio 0)
      hd.hasDerivAt.hasDerivWithinAt hd_left
    linarith
  have hnot_c2 : ¬ ContDiffOn ℝ 2 counterexampleProfile
      (interior (contLocus I₀ counterexampleProfile)) := by
    intro hc2
    exact hnot_diff ((hc2.differentiableOn (by simp) 0 h0_mem).differentiableAt
      (isOpen_interior.mem_nhds h0_mem))
  exact ⟨hR, htw, h0_mem, hnot_diff, hnot_c2⟩

/-! ### 5. Nonvanishing Derivative of Monotone Profiles on $I_+ \cup I_-$ -/

/-- Under `IsConditionR P g`, if $\varphi$ is monotone or antitone on $I$, then
$\varphi'(\xi) \neq 0$ at every $\xi \in I_+ \cup I_-$ with $g(\varphi(\xi)) \neq 0$. -/
theorem IsTravelingWave.deriv_ne_zero_of_reaction_ne_zero {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    {φ : ℝ → ℝ} (hR : IsConditionR P g) (htw : IsTravelingWave P g I c φ)
    (hmono : MonotoneOn φ I ∨ AntitoneOn φ I) {ξ : ℝ}
    (hξ : ξ ∈ posDiffLocus P I φ ∪ negDiffLocus P I φ) (hgξ : g (φ ξ) ≠ 0) :
    deriv φ ξ ≠ 0 := by
  intro hd0
  obtain ⟨hφ_c2, hPφ_c2, hchain, hode⟩ := regularity_on_pos_union_negDiffLocus hR.1 hR.2.1 htw
  set U := posDiffLocus P I φ ∪ negDiffLocus P I φ
  have hU_open : IsOpen U :=
    (isOpen_posDiffLocus htw.1.isOpen htw.2.1 hR.1).union
      (isOpen_negDiffLocus htw.1.isOpen htw.2.1 hR.1)
  have hdPφ_zero : deriv (P ∘ φ) ξ = 0 := by rw [hchain ξ hξ, hd0, mul_zero]
  have hd2_val : deriv (deriv (P ∘ φ)) ξ = -g (φ ξ) := by
    have h := hode ξ hξ
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd0, mul_zero, add_zero] at h
    linarith
  have hdPφ_hd : HasDerivAt (deriv (P ∘ φ)) (-g (φ ξ)) ξ := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hU_open] at hPφ_c2
    have hdiffAt := (hPφ_c2.2.2.differentiableOn one_ne_zero ξ hξ).differentiableAt
      (hU_open.mem_nhds hξ)
    exact hd2_val ▸ hdiffAt.hasDerivAt
  -- Choose `r > 0` so `(ξ - r, ξ + r)` stays inside the same component (`I_+` or `I_-`)
  have hex_same : ∃ r > 0, Ioo (ξ - r) (ξ + r) ⊆ U ∧
      ∀ x₁ ∈ Ioo (ξ - r) (ξ + r), ∀ x₂ ∈ Ioo (ξ - r) (ξ + r),
        0 < diffusivity P (φ x₁) * diffusivity P (φ x₂) := by
    rcases hξ with hp | hn
    · obtain ⟨r, hr, hsub⟩ :=
        exists_Icc_subset_of_isOpen (isOpen_posDiffLocus htw.1.isOpen htw.2.1 hR.1) hp
      refine ⟨r, hr, (Ioo_subset_Icc_self.trans hsub).trans subset_union_left,
        fun x₁ hx₁ x₂ hx₂ ↦ mul_pos
          (mem_posDiffLocus_iff.mp (hsub (Ioo_subset_Icc_self hx₁))).2
          (mem_posDiffLocus_iff.mp (hsub (Ioo_subset_Icc_self hx₂))).2⟩
    · obtain ⟨r, hr, hsub⟩ :=
        exists_Icc_subset_of_isOpen (isOpen_negDiffLocus htw.1.isOpen htw.2.1 hR.1) hn
      refine ⟨r, hr, (Ioo_subset_Icc_self.trans hsub).trans subset_union_right,
        fun x₁ hx₁ x₂ hx₂ ↦ mul_pos_of_neg_of_neg
          (mem_negDiffLocus_iff.mp (hsub (Ioo_subset_Icc_self hx₁))).2
          (mem_negDiffLocus_iff.mp (hsub (Ioo_subset_Icc_self hx₂))).2⟩
  obtain ⟨r, hr, hsubU, hD_same⟩ := hex_same
  -- Slope of `deriv (P ∘ φ)` at `ξ` tends to `-g (φ ξ) ≠ 0`, forcing opposite signs left and right
  have hslope := hdPφ_hd.tendsto_slope_zero
  simp only [hdPφ_zero, sub_zero, smul_eq_mul] at hslope
  have hpos_sq : 0 < (-g (φ ξ)) * (-g (φ ξ)) := mul_self_pos.mpr (neg_ne_zero.mpr hgξ)
  have hev_sign : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < (t⁻¹ * deriv (P ∘ φ) (ξ + t)) * (-g (φ ξ)) :=
    (hslope.mul tendsto_const_nhds).eventually (Ioi_mem_nhds hpos_sq)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev_sign
  set t := min (r / 2) (δ / 2)
  have ht : 0 < t := lt_min (half_pos hr) (half_pos hδ)
  have ht_r : t < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have ht_δ : t < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hp_sign := hball ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]; exact ht_δ,
    ht.ne'⟩
  have hm_sign := hball (a := -t)
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht]; exact ht_δ,
      neg_ne_zero.mpr ht.ne'⟩
  set x₁ := ξ - t
  set x₂ := ξ + t
  have hx₁ : x₁ ∈ Ioo (ξ - r) (ξ + r) := ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩
  have hx₂ : x₂ ∈ Ioo (ξ - r) (ξ + r) := ⟨by dsimp [x₂]; linarith, by dsimp [x₂]; linarith⟩
  have hF_opp : deriv (P ∘ φ) x₁ * deriv (P ∘ φ) x₂ < 0 := by
    have hp_val : 0 < t⁻¹ * deriv (P ∘ φ) x₂ * -g (φ ξ) := hp_sign
    have hm_val : 0 < (-t)⁻¹ * deriv (P ∘ φ) x₁ * -g (φ ξ) := by
      have h : (-t)⁻¹ * deriv (P ∘ φ) (ξ + -t) * -g (φ ξ) =
          (-t)⁻¹ * deriv (P ∘ φ) x₁ * -g (φ ξ) := by
        have hx1 : ξ + -t = x₁ := by dsimp [x₁]; ring
        rw [hx1]
      exact h ▸ hm_sign
    rw [inv_neg] at hm_val
    have hprod := mul_pos hp_val hm_val
    have hrew : (t⁻¹ * deriv (P ∘ φ) x₂ * -g (φ ξ)) *
        (-(t⁻¹) * deriv (P ∘ φ) x₁ * -g (φ ξ)) =
        -(t⁻¹ ^ 2 * (-g (φ ξ)) ^ 2 * (deriv (P ∘ φ) x₁ * deriv (P ∘ φ) x₂)) := by ring
    rw [hrew] at hprod
    have hpos_c : 0 < t⁻¹ ^ 2 * (-g (φ ξ)) ^ 2 :=
      mul_pos (pow_pos (inv_pos.mpr ht) 2) (sq_pos_of_ne_zero (neg_ne_zero.mpr hgξ))
    nlinarith
  rw [hchain x₁ (hsubU hx₁), hchain x₂ (hsubU hx₂)] at hF_opp
  have hD_pos := hD_same x₁ hx₁ x₂ hx₂
  have hdφ_neg : deriv φ x₁ * deriv φ x₂ < 0 := by
    by_contra! hnn
    have hge : 0 ≤ (diffusivity P (φ x₁) * deriv φ x₁) * (diffusivity P (φ x₂) * deriv φ x₂) := by
      calc 0 ≤ (diffusivity P (φ x₁) * diffusivity P (φ x₂)) * (deriv φ x₁ * deriv φ x₂) :=
            mul_nonneg hD_pos.le hnn
        _ = (diffusivity P (φ x₁) * deriv φ x₁) * (diffusivity P (φ x₂) * deriv φ x₂) := by ring
    linarith
  have hx₁I : x₁ ∈ I :=
    (mem_contLocus_iff.mp (regLocus_subset_contLocus (by
      rcases hsubU hx₁ with h | h
      · exact mem_regLocus_iff.mpr (Or.inl (Or.inr h))
      · exact mem_regLocus_iff.mpr (Or.inr h)))).1
  have hx₂I : x₂ ∈ I :=
    (mem_contLocus_iff.mp (regLocus_subset_contLocus (by
      rcases hsubU hx₂ with h | h
      · exact mem_regLocus_iff.mpr (Or.inl (Or.inr h))
      · exact mem_regLocus_iff.mpr (Or.inr h)))).1
  have hderiv_sign : ∀ x ∈ U, x ∈ I →
      (MonotoneOn φ I → 0 ≤ deriv φ x) ∧ (AntitoneOn φ I → deriv φ x ≤ 0) := by
    intro x hx hxI
    have hda := ((hφ_c2.differentiableOn (by simp) x hx).differentiableAt
      (hU_open.mem_nhds hx)).hasDerivAt
    have hmem_add : ∀ᶠ s in 𝓝[>] (0 : ℝ), x + s ∈ I :=
      nhdsWithin_le_nhds ((continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (by simpa using htw.1.isOpen.mem_nhds hxI : I ∈ 𝓝 (x + 0)))
    refine ⟨fun hm ↦ ?_, fun ha ↦ ?_⟩
    · refine ge_of_tendsto hda.tendsto_slope_zero_right ?_
      filter_upwards [self_mem_nhdsWithin, hmem_add] with s hs hsI
      have hspos : (0 : ℝ) < s := hs
      rw [smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hspos.le)
        (sub_nonneg.mpr (hm hxI hsI (by linarith)))
    · refine le_of_tendsto hda.tendsto_slope_zero_right ?_
      filter_upwards [self_mem_nhdsWithin, hmem_add] with s hs hsI
      have hspos : (0 : ℝ) < s := hs
      rw [smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hspos.le)
        (sub_nonpos.mpr (ha hxI hsI (by linarith)))
  rcases hmono with hm | ha
  · exact hdφ_neg.not_ge (mul_nonneg ((hderiv_sign x₁ (hsubU hx₁) hx₁I).1 hm)
      ((hderiv_sign x₂ (hsubU hx₂) hx₂I).1 hm))
  · exact hdφ_neg.not_ge (mul_nonneg_of_nonpos_of_nonpos ((hderiv_sign x₁ (hsubU hx₁) hx₁I).2 ha)
      ((hderiv_sign x₂ (hsubU hx₂) hx₂I).2 ha))

/-- Directional corollary: if $\varphi$ is monotone nondecreasing on $I$, then
$\varphi'(\xi) > 0$ at every $\xi \in I_+ \cup I_-$ with $g(\varphi(\xi)) \neq 0$. -/
theorem IsTravelingWave.deriv_pos_of_monotoneOn {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hR : IsConditionR P g) (htw : IsTravelingWave P g I c φ) (hmono : MonotoneOn φ I) {ξ : ℝ}
    (hξ : ξ ∈ posDiffLocus P I φ ∪ negDiffLocus P I φ) (hgξ : g (φ ξ) ≠ 0) :
    0 < deriv φ ξ := by
  have hne := htw.deriv_ne_zero_of_reaction_ne_zero hR (Or.inl hmono) hξ hgξ
  have hξI : ξ ∈ I := by
    rcases hξ with hp | hn
    · exact (mem_contLocus_iff.mp (mem_posDiffLocus_iff.mp hp).1).1
    · exact (mem_contLocus_iff.mp (mem_negDiffLocus_iff.mp hn).1).1
  have hreg : ξ ∈ regLocus P I φ := by
    rcases hξ with hp | hn
    · exact mem_regLocus_iff.mpr (Or.inl (Or.inr hp))
    · exact mem_regLocus_iff.mpr (Or.inr hn)
  have hopen := isOpen_regLocus htw.1.isOpen htw.2.1 hR.1
  have hda := (((htw.contDiffOn_regLocus hR).differentiableOn (by simp) ξ hreg).differentiableAt
    (hopen.mem_nhds hreg)).hasDerivAt
  have hnn : 0 ≤ deriv φ ξ := by
    refine ge_of_tendsto hda.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (by simpa using htw.1.isOpen.mem_nhds hξI : I ∈ 𝓝 (ξ + 0)))] with s hs hsI
    have hspos : (0 : ℝ) < s := hs
    rw [smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hspos.le)
      (sub_nonneg.mpr (hmono hξI hsI (by linarith)))
  exact lt_of_le_of_ne hnn hne.symm

/-- Directional corollary: if $\varphi$ is antitone (nonincreasing) on $I$, then
$\varphi'(\xi) < 0$ at every $\xi \in I_+ \cup I_-$ with $g(\varphi(\xi)) \neq 0$. -/
theorem IsTravelingWave.deriv_neg_of_antitoneOn {P g : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ}
    (hR : IsConditionR P g) (htw : IsTravelingWave P g I c φ) (hanti : AntitoneOn φ I) {ξ : ℝ}
    (hξ : ξ ∈ posDiffLocus P I φ ∪ negDiffLocus P I φ) (hgξ : g (φ ξ) ≠ 0) :
    deriv φ ξ < 0 := by
  have hne := htw.deriv_ne_zero_of_reaction_ne_zero hR (Or.inr hanti) hξ hgξ
  have hξI : ξ ∈ I := by
    rcases hξ with hp | hn
    · exact (mem_contLocus_iff.mp (mem_posDiffLocus_iff.mp hp).1).1
    · exact (mem_contLocus_iff.mp (mem_negDiffLocus_iff.mp hn).1).1
  have hreg : ξ ∈ regLocus P I φ := by
    rcases hξ with hp | hn
    · exact mem_regLocus_iff.mpr (Or.inl (Or.inr hp))
    · exact mem_regLocus_iff.mpr (Or.inr hn)
  have hopen := isOpen_regLocus htw.1.isOpen htw.2.1 hR.1
  have hda := (((htw.contDiffOn_regLocus hR).differentiableOn (by simp) ξ hreg).differentiableAt
    (hopen.mem_nhds hreg)).hasDerivAt
  have hnp : deriv φ ξ ≤ 0 := by
    refine le_of_tendsto hda.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (by simpa using htw.1.isOpen.mem_nhds hξI : I ∈ 𝓝 (ξ + 0)))] with s hs hsI
    have hspos : (0 : ℝ) < s := hs
    rw [smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hspos.le)
      (sub_nonpos.mpr (hanti hξI hsI (by linarith)))
  exact lt_of_le_of_ne hnp hne

end

end Papers.arxiv_2604_19595
