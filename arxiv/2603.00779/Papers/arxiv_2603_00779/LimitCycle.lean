module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogna Jaszczak-Dyka, Łukasz Płociniczak,
   "A Unified Model for Blood and Lymph Flow with Coupled Nonsmooth Biochemical Dynamics",
   arXiv:2603.00779, https://arxiv.org/abs/2603.00779. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.FilippovStability
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2603_00779.OrbitBranches

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Poincaré Return Map and Global Periodic Limit Cycle for `arXiv:2603.00779v1`

This module formalizes the Poincaré return map, its fixed point via the Intermediate Value Theorem,
and the explicit global periodic relaxation-oscillation limit cycle on `ℝ` for the nonsmooth
biochemical $\mathrm{Ca}^{2+}$–$\mathrm{NO}$ system of Jaszczak-Dyka and Płociniczak
(`arXiv:2603.00779v1`).

## Main declarations

1. **Poincaré half-maps and return map**:
   - `existsUnique_poincareHalfMap`, `poincareHalfMap`, `poincareHalfMap_mem_Ioo`,
     `lowerPotential_poincareHalfMap`, `lowerBranchC_poincareHalfMap_eq_one`,
     `lowerBranchC_lt_one_on_Ioo`, `strictAntiOn_poincareHalfMap`, `continuousOn_poincareHalfMap`.
   - `existsUnique_poincareUpperMap`, `poincareUpperMap`, `poincareUpperMap_mem_Ioo`,
     `upperPotential_poincareUpperMap`, `upperBranchC_poincareUpperMap_eq_one`,
     `upperBranchC_gt_one_on_Ioo`, `strictAntiOn_poincareUpperMap`,
     `continuousOn_poincareUpperMap`.
   - `poincareReturnMap`, `poincareReturnMap_def`, `poincareReturnMap_apply`,
     `poincareReturnMap_mapsTo`, `strictMonoOn_poincareReturnMap`,
     `continuousOn_poincareReturnMap`.
2. **Fixed point of the Poincaré return map**:
   - `exists_poincareFixedPoint`, `poincareFixedPoint`, `poincareFixedMid`,
     `poincareFixedMid_def`, `poincareFixedMid_apply`, `poincareFixedPoint_mem_Ioo`,
     `poincareFixedMid_mem_Ioo`, `poincareFixedPoint_eq`, `lowerBranchC_fixed_eq_one`,
     `upperBranchC_fixed_eq_one`, `lowerBranchC_fixed_lt_one_on_Ioo`, and
     `upperBranchC_fixed_gt_one_on_Ioo`.
3. **Explicit global periodic limit cycle, Filippov inclusion, and existence theorem**:
   - `limitCycleTimeMinus`, `limitCycleTimePlus`, `limitCyclePeriod`, positivity theorems,
     `limitCycleFund`, `limitCycleOrbit`, `filippovConvexField`, `limitCycleOrbit_periodic`,
     `limitCycleOrbit_continuous`, `limitCycleOrbit_mem_openQuadrant`,
     `limitCycleOrbit_hasDerivAt_minus`, `limitCycleOrbit_hasDerivAt_plus`,
     `limitCycleOrbit_switching_crossings`, `limitCycleOrbit_isAutFilippovSol`,
     `limitCycleOrbit_isDiffInclusionSol`, `limitCycleOrbit_minimalPeriod`,
     `exists_limitCycle_of_oscillationRegime`, and `physiologicalParams_limitCycle`.

## Source correspondence

- Specification source: `main.tex` (`arXiv:2603.00779v1`),
  Section 3.3 (Poincaré cross-section map on `C = 1`, fixed-point existence on
  `[(β + γ) / α - 1, ζ]`, and global limit cycle existence).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Pointwise Topology

namespace Papers.arxiv_2603_00779

/-! ### Private Helpers -/

section Helpers

private lemma lt_of_strictAntiOn_lt {φ : ℝ → ℝ} {T : Set ℝ} (hφ : StrictAntiOn φ T)
    {x y : ℝ} (hx : x ∈ T) (hy : y ∈ T) (hxy : φ y < φ x) : x < y :=
  lt_of_not_ge fun hle ↦ (eq_or_lt_of_le hle).elim
    (fun heq ↦ hxy.ne (heq ▸ rfl))
    (fun hlt ↦ (hφ hy hx hlt).asymm hxy)

private lemma existsUnique_Ioo_of_strictAntiOn {φ : ℝ → ℝ} {a b u v y : ℝ}
    (hanti : StrictAntiOn φ (Set.Ioo a b)) (huv : u < v) (hsub : Set.Ioo u v ⊆ Set.Ioo a b)
    (hcont : ContinuousOn φ (Set.Icc u v)) (hvy : φ v < y) (hyu : y < φ u) :
    ∃! x ∈ Set.Ioo a b, φ x = y := by
  obtain ⟨x, hxIcc, hxy⟩ := intermediate_value_Icc' huv.le hcont ⟨hvy.le, hyu.le⟩
  have hux : u < x := lt_of_le_of_ne hxIcc.1 fun h ↦ hyu.ne (hxy.symm.trans (congrArg φ h.symm))
  have hxv : x < v := lt_of_le_of_ne hxIcc.2 fun h ↦ hvy.ne ((congrArg φ h).symm.trans hxy)
  exact ⟨x, ⟨hsub ⟨hux, hxv⟩, hxy⟩, fun x' ⟨hx'mem, hx'y⟩ ↦
    hanti.injOn hx'mem (hsub ⟨hux, hxv⟩) (hx'y.trans hxy.symm)⟩

private lemma strictAntiOn_comp_inv {ψ φ g : ℝ → ℝ} {S T : Set ℝ}
    (hψ : StrictMonoOn ψ S) (hφ : StrictAntiOn φ T)
    (hg_mem : ∀ x ∈ S, g x ∈ T) (hg_eq : ∀ x ∈ S, φ (g x) = ψ x) :
    StrictAntiOn g S := by
  intro x hx y hy hxy
  have hlt : φ (g x) < φ (g y) := by rw [hg_eq x hx, hg_eq y hy]; exact hψ hx hy hxy
  exact lt_of_strictAntiOn_lt hφ (hg_mem y hy) (hg_mem x hx) hlt

private lemma continuousOn_of_strictAntiOn_comp {φ h g : ℝ → ℝ} {a b : ℝ} {S : Set ℝ}
    (hφ : StrictAntiOn φ (Set.Ioo a b)) (hh : ContinuousOn h S)
    (hg_mem : ∀ x ∈ S, g x ∈ Set.Ioo a b) (hg_eq : ∀ x ∈ S, φ (g x) = h x) :
    ContinuousOn g S := by
  intro x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ha, hb⟩ := hg_mem x hx
  set y₁ : ℝ := max ((a + g x) / 2) (g x - ε / 2)
  set y₂ : ℝ := min ((g x + b) / 2) (g x + ε / 2)
  have hy₁_mem : y₁ ∈ Set.Ioo a b :=
    ⟨lt_max_of_lt_left (by linarith), max_lt (by linarith) (by linarith)⟩
  have hy₂_mem : y₂ ∈ Set.Ioo a b :=
    ⟨lt_min (by linarith) (by linarith), min_lt_of_left_lt (by linarith)⟩
  have hy₁_lt : y₁ < g x := max_lt (by linarith) (by linarith)
  have hy₂_gt : g x < y₂ := lt_min (by linarith) (by linarith)
  have hφ₁ : h x < φ y₁ := hg_eq x hx ▸ hφ hy₁_mem ⟨ha, hb⟩ hy₁_lt
  have hφ₂ : φ y₂ < h x := hg_eq x hx ▸ hφ ⟨ha, hb⟩ hy₂_mem hy₂_gt
  have hnhds : h ⁻¹' Set.Ioo (φ y₂) (φ y₁) ∈ 𝓝[S] x :=
    (hh x hx).preimage_mem_nhdsWithin (Ioo_mem_nhds hφ₂ hφ₁)
  filter_upwards [hnhds, self_mem_nhdsWithin] with x' hx' hmem
  have hx'_mem := hg_mem x' hmem
  rw [Set.mem_preimage, Set.mem_Ioo, ← hg_eq x' hmem] at hx'
  have h1 : y₁ < g x' := lt_of_strictAntiOn_lt hφ hy₁_mem hx'_mem hx'.2
  have h2 : g x' < y₂ := lt_of_strictAntiOn_lt hφ hx'_mem hy₂_mem hx'.1
  rw [Real.dist_eq, abs_lt]
  have hle1 : g x - ε / 2 ≤ y₁ := le_max_right _ _
  have hle2 : y₂ ≤ g x + ε / 2 := min_le_right _ _
  constructor <;> linarith

private lemma hasDerivWithinAt_Iic_of_Icc {f g : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {a b : ℝ}
    (hab : a < b) (heq : ∀ x ∈ Set.Icc a b, f x = g x) (hg : HasDerivAt g v b) :
    HasDerivWithinAt f v (Set.Iic b) b ∧
      HasDerivWithinAt f v (Set.Iio b) b ∧ derivWithin f (Set.Iio b) b = v := by
  have hIic : HasDerivWithinAt f v (Set.Iic b) b :=
    hg.hasDerivWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhdsLE hab) heq) (heq b (right_mem_Icc.mpr hab.le))
  have hIio : HasDerivWithinAt f v (Set.Iio b) b := hIic.mono Set.Iio_subset_Iic_self
  exact ⟨hIic, hIio, hIio.derivWithin (uniqueDiffWithinAt_Iio b)⟩

private lemma hasDerivWithinAt_Ici_of_Icc {f g : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {a b : ℝ}
    (hab : a < b) (heq : ∀ x ∈ Set.Icc a b, f x = g x) (hg : HasDerivAt g v a) :
    HasDerivWithinAt f v (Set.Ici a) a ∧
      HasDerivWithinAt f v (Set.Ioi a) a ∧ derivWithin f (Set.Ioi a) a = v := by
  have hIci : HasDerivWithinAt f v (Set.Ici a) a :=
    hg.hasDerivWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhdsGE hab) heq) (heq a (left_mem_Icc.mpr hab.le))
  have hIoi : HasDerivWithinAt f v (Set.Ioi a) a := hIci.mono Set.Ioi_subset_Ici_self
  exact ⟨hIci, hIoi, hIoi.derivWithin (uniqueDiffWithinAt_Ioi a)⟩

private lemma hasDerivAt_of_Ioo_subset_Icc {f g : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Ioo a b) (heq : ∀ x ∈ Set.Icc a b, f x = g x) (hg : HasDerivAt g v t) :
    HasDerivAt f v t :=
  hg.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2)
      fun x hx ↦ heq x (Set.Ioo_subset_Icc_self hx))

end Helpers

/-! ### 1. Poincaré Half-Maps and Return Map -/

section PoincareMap

private lemma lowerPotential_pos_of_mem_Icc {p : BiochemicalParams} (hp : OscillationRegime p)
    {N₀ : ℝ} (hN₀ : N₀ ∈ Set.Icc ((p.β + p.γ) / p.α - 1) p.ζ) :
    0 < lowerPotential p N₀ := by
  have ha₀ : p.β / p.α - 1 ∈ Set.Ici (p.β / p.α - 1) := Set.mem_Ici.mpr le_rfl
  have hlt : p.β / p.α - 1 < N₀ := (beta_div_alpha_sub_one_lt_add_gamma p).trans_le hN₀.1
  have hN₀_mem : N₀ ∈ Set.Ici (p.β / p.α - 1) := hlt.le
  have hmono := strictMonoOn_lowerPotential hp ha₀ hN₀_mem hlt
  rwa [lowerPotential_self] at hmono

private lemma upperPotential_neg_of_mem_Ioo {p : BiochemicalParams} (hp : OscillationRegime p)
    {N_half : ℝ} (hN_half : N_half ∈ Set.Ioo 0 (p.β / p.α - 1)) :
    upperPotential p N_half < 0 := by
  have ha₁ : (p.β + p.γ) / p.α - 1 ∈ Set.Iic ((p.β + p.γ) / p.α - 1) := Set.mem_Iic.mpr le_rfl
  have hlt : N_half < (p.β + p.γ) / p.α - 1 :=
    hN_half.2.trans (beta_div_alpha_sub_one_lt_add_gamma p)
  have hmem : N_half ∈ Set.Iic ((p.β + p.γ) / p.α - 1) := hlt.le
  have hmono := strictMonoOn_upperPotential hp hmem ha₁ hlt
  rwa [upperPotential_self] at hmono

/-- Unique lower-branch return coordinate `N_half ∈ (0, β / α - 1)` satisfying
`lowerPotential p N_half = lowerPotential p N₀` for `N₀ ∈ [(β + γ) / α - 1, ζ]`. -/
theorem existsUnique_poincareHalfMap {p : BiochemicalParams} (hp : OscillationRegime p)
    {N₀ : ℝ} (hN₀ : N₀ ∈ Set.Icc ((p.β + p.γ) / p.α - 1) p.ζ) :
    ∃! N_half ∈ Set.Ioo 0 (p.β / p.α - 1), lowerPotential p N_half = lowerPotential p N₀ := by
  set a₀ : ℝ := p.β / p.α - 1
  have hy : 0 < lowerPotential p N₀ := lowerPotential_pos_of_mem_Icc hp hN₀
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      δ ∈ Set.Iio a₀ ∧ lowerPotential p N₀ + 1 ≤ lowerPotential p δ :=
    Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds hp.zero_lt_beta_div_alpha_sub_one))
      ((tendsto_lowerPotential_nhdsGT_zero hp) (mem_atTop (lowerPotential p N₀ + 1)))
  obtain ⟨δ, hδ0, hδa₀, hδy⟩ := (eventually_mem_nhdsWithin.and hev).exists
  refine existsUnique_Ioo_of_strictAntiOn
    ((strictAntiOn_lowerPotential hp).mono Set.Ioo_subset_Ioc_self)
    hδa₀ (Set.Ioo_subset_Ioo hδ0.le le_rfl)
    ((continuousOn_lowerPotential hp).mono fun _ hs ↦ hδ0.trans_le hs.1) ?_ (by linarith)
  simpa [a₀, lowerPotential_self] using hy

/-- Equivalent `lowerBranchC p N₀ N_half = 1` formulation of `existsUnique_poincareHalfMap`. -/
theorem existsUnique_poincareHalfMap_lowerBranchC {p : BiochemicalParams} (hp : OscillationRegime p)
    {N₀ : ℝ} (hN₀ : N₀ ∈ Set.Icc ((p.β + p.γ) / p.α - 1) p.ζ) :
    ∃! N_half ∈ Set.Ioo 0 (p.β / p.α - 1), lowerBranchC p N₀ N_half = 1 := by
  have hN₀_pos : 0 < N₀ :=
    (hp.zero_lt_beta_div_alpha_sub_one.trans (beta_div_alpha_sub_one_lt_add_gamma p)).trans_le hN₀.1
  obtain ⟨N_half, ⟨hmem, hpot⟩, huniq⟩ := existsUnique_poincareHalfMap hp hN₀
  refine ⟨N_half, ⟨hmem, (lowerBranchC_eq_one_iff hp hN₀_pos hmem.1).mpr hpot⟩, ?_⟩
  rintro x ⟨hxmem, hxC⟩
  exact huniq x ⟨hxmem, (lowerBranchC_eq_one_iff hp hN₀_pos hxmem.1).mp hxC⟩

/-- Lower-branch Poincaré half-map sending `N₀ ∈ [(β + γ) / α - 1, ζ]` to the unique
`N_half ∈ (0, β / α - 1)` with `lowerPotential p N_half = lowerPotential p N₀`. -/
noncomputable def poincareHalfMap (p : BiochemicalParams) (N₀ : ℝ) : ℝ :=
  Classical.epsilon fun N_half ↦
    N_half ∈ Set.Ioo 0 (p.β / p.α - 1) ∧ lowerPotential p N_half = lowerPotential p N₀

theorem poincareHalfMap_def (p : BiochemicalParams) (N₀ : ℝ) :
    poincareHalfMap p N₀ = Classical.epsilon fun N_half ↦
      N_half ∈ Set.Ioo 0 (p.β / p.α - 1) ∧ lowerPotential p N_half = lowerPotential p N₀ := rfl

theorem poincareHalfMap_mem_Ioo {p : BiochemicalParams} (hp : OscillationRegime p)
    {N₀ : ℝ} (hN₀ : N₀ ∈ Set.Icc ((p.β + p.γ) / p.α - 1) p.ζ) :
    0 < poincareHalfMap p N₀ ∧ poincareHalfMap p N₀ < p.β / p.α - 1 :=
  (Classical.epsilon_spec (existsUnique_poincareHalfMap hp hN₀).exists).1

theorem lowerPotential_poincareHalfMap {p : BiochemicalParams} (hp : OscillationRegime p)
    {N₀ : ℝ} (hN₀ : N₀ ∈ Set.Icc ((p.β + p.γ) / p.α - 1) p.ζ) :
    lowerPotential p (poincareHalfMap p N₀) = lowerPotential p N₀ :=
  (Classical.epsilon_spec (existsUnique_poincareHalfMap hp hN₀).exists).2

theorem lowerBranchC_poincareHalfMap_eq_one {p : BiochemicalParams} (hp : OscillationRegime p)
    {N₀ : ℝ} (hN₀ : N₀ ∈ Set.Icc ((p.β + p.γ) / p.α - 1) p.ζ) :
    lowerBranchC p N₀ (poincareHalfMap p N₀) = 1 := by
  have hN₀_pos : 0 < N₀ :=
    (hp.zero_lt_beta_div_alpha_sub_one.trans (beta_div_alpha_sub_one_lt_add_gamma p)).trans_le hN₀.1
  have hmid := poincareHalfMap_mem_Ioo hp hN₀
  exact (lowerBranchC_eq_one_iff hp hN₀_pos hmid.1).mpr (lowerPotential_poincareHalfMap hp hN₀)

/-- Along the lower-branch orbit segment from `N₀` down to `poincareHalfMap p N₀`,
`0 < lowerBranchC p N₀ N < 1` on the entire open interval `(poincareHalfMap p N₀, N₀)`. -/
theorem lowerBranchC_lt_one_on_Ioo {p : BiochemicalParams} (hp : OscillationRegime p)
    {N₀ : ℝ} (hN₀ : N₀ ∈ Set.Icc ((p.β + p.γ) / p.α - 1) p.ζ) :
    ∀ N ∈ Set.Ioo (poincareHalfMap p N₀) N₀,
      0 < lowerBranchC p N₀ N ∧ lowerBranchC p N₀ N < 1 := by
  intro N hN
  obtain ⟨hmid_pos, hmid_lt⟩ := poincareHalfMap_mem_Ioo hp hN₀
  have hN_pos : 0 < N := hmid_pos.trans hN.1
  have hN₀_pos : 0 < N₀ := hN_pos.trans hN.2
  refine ⟨lowerBranchC_pos hN₀_pos hN_pos hN.2.le, ?_⟩
  rw [lowerBranchC_lt_one_iff hp hN₀_pos hN_pos]
  rcases le_total N (p.β / p.α - 1) with hle | hge
  · have hlt := strictAntiOn_lowerPotential hp ⟨hmid_pos, hmid_lt.le⟩ ⟨hN_pos, hle⟩ hN.1
    rwa [lowerPotential_poincareHalfMap hp hN₀] at hlt
  · exact strictMonoOn_lowerPotential hp hge
      ((beta_div_alpha_sub_one_lt_add_gamma p).le.trans hN₀.1) hN.2

/-- Strict antitonicity of `poincareHalfMap p` on `[(β + γ) / α - 1, ζ]`. -/
theorem strictAntiOn_poincareHalfMap {p : BiochemicalParams} (hp : OscillationRegime p) :
    StrictAntiOn (poincareHalfMap p) (Set.Icc ((p.β + p.γ) / p.α - 1) p.ζ) :=
  strictAntiOn_comp_inv
    ((strictMonoOn_lowerPotential hp).mono fun _ hx ↦
      (beta_div_alpha_sub_one_lt_add_gamma p).le.trans hx.1)
    ((strictAntiOn_lowerPotential hp).mono Set.Ioo_subset_Ioc_self)
    (fun _ hx ↦ poincareHalfMap_mem_Ioo hp hx)
    (fun _ hx ↦ lowerPotential_poincareHalfMap hp hx)

/-- Continuity of `poincareHalfMap p` on `[(β + γ) / α - 1, ζ]`. -/
theorem continuousOn_poincareHalfMap {p : BiochemicalParams} (hp : OscillationRegime p) :
    ContinuousOn (poincareHalfMap p) (Set.Icc ((p.β + p.γ) / p.α - 1) p.ζ) :=
  continuousOn_of_strictAntiOn_comp
    ((strictAntiOn_lowerPotential hp).mono Set.Ioo_subset_Ioc_self)
    ((continuousOn_lowerPotential hp).mono fun _ hx ↦
      (hp.zero_lt_beta_div_alpha_sub_one.trans (beta_div_alpha_sub_one_lt_add_gamma p)).trans_le
        hx.1)
    (fun _ hx ↦ poincareHalfMap_mem_Ioo hp hx)
    (fun _ hx ↦ lowerPotential_poincareHalfMap hp hx)

/-- Unique upper-branch return coordinate `N₁ ∈ ((β + γ) / α - 1, ζ)` satisfying
`upperPotential p N₁ = upperPotential p N_half` for `N_half ∈ (0, β / α - 1)`. -/
theorem existsUnique_poincareUpperMap {p : BiochemicalParams} (hp : OscillationRegime p)
    {N_half : ℝ} (hN_half : N_half ∈ Set.Ioo 0 (p.β / p.α - 1)) :
    ∃! N₁ ∈ Set.Ioo ((p.β + p.γ) / p.α - 1) p.ζ,
      upperPotential p N₁ = upperPotential p N_half := by
  set a₁ : ℝ := (p.β + p.γ) / p.α - 1
  have hy : upperPotential p N_half < 0 := upperPotential_neg_of_mem_Ioo hp hN_half
  have hev : ∀ᶠ η in 𝓝[<] p.ζ,
      η ∈ Set.Ioi a₁ ∧ upperPotential p η ≤ upperPotential p N_half - 1 :=
    Filter.inter_mem
      (nhdsWithin_le_nhds (Ioi_mem_nhds hp.beta_add_gamma_div_alpha_sub_one_lt_zeta))
      ((tendsto_upperPotential_nhdsLT_zeta hp) (mem_atBot (upperPotential p N_half - 1)))
  obtain ⟨η, hηζ, ha₁η, hηy⟩ := (eventually_mem_nhdsWithin.and hev).exists
  refine existsUnique_Ioo_of_strictAntiOn
    ((strictAntiOn_upperPotential hp).mono Set.Ioo_subset_Ico_self)
    ha₁η (Set.Ioo_subset_Ioo le_rfl hηζ.le)
    ((continuousOn_upperPotential hp).mono fun _ hs ↦ hs.2.trans_lt hηζ) (by linarith) ?_
  simpa [a₁, upperPotential_self] using hy

/-- Equivalent `upperBranchC p N_half N₁ = 1` formulation of `existsUnique_poincareUpperMap`. -/
theorem existsUnique_poincareUpperMap_upperBranchC {p : BiochemicalParams}
    (hp : OscillationRegime p) {N_half : ℝ} (hN_half : N_half ∈ Set.Ioo 0 (p.β / p.α - 1)) :
    ∃! N₁ ∈ Set.Ioo ((p.β + p.γ) / p.α - 1) p.ζ, upperBranchC p N_half N₁ = 1 := by
  have hN_half_lt : N_half < p.ζ :=
    hN_half.2.trans ((beta_div_alpha_sub_one_lt_add_gamma p).trans
      hp.beta_add_gamma_div_alpha_sub_one_lt_zeta)
  obtain ⟨N₁, ⟨hmem, hpot⟩, huniq⟩ := existsUnique_poincareUpperMap hp hN_half
  refine ⟨N₁, ⟨hmem, (upperBranchC_eq_one_iff hp hN_half_lt hmem.2).mpr hpot⟩, ?_⟩
  rintro x ⟨hxmem, hxC⟩
  exact huniq x ⟨hxmem, (upperBranchC_eq_one_iff hp hN_half_lt hxmem.2).mp hxC⟩

/-- Upper-branch Poincaré half-map sending `N_half ∈ (0, β / α - 1)` to the unique
`N₁ ∈ ((β + γ) / α - 1, ζ)` with `upperPotential p N₁ = upperPotential p N_half`. -/
noncomputable def poincareUpperMap (p : BiochemicalParams) (N_half : ℝ) : ℝ :=
  Classical.epsilon fun N₁ ↦
    N₁ ∈ Set.Ioo ((p.β + p.γ) / p.α - 1) p.ζ ∧ upperPotential p N₁ = upperPotential p N_half

theorem poincareUpperMap_def (p : BiochemicalParams) (N_half : ℝ) :
    poincareUpperMap p N_half = Classical.epsilon fun N₁ ↦
      N₁ ∈ Set.Ioo ((p.β + p.γ) / p.α - 1) p.ζ ∧
        upperPotential p N₁ = upperPotential p N_half := rfl

theorem poincareUpperMap_mem_Ioo {p : BiochemicalParams} (hp : OscillationRegime p)
    {N_half : ℝ} (hN_half : N_half ∈ Set.Ioo 0 (p.β / p.α - 1)) :
    (p.β + p.γ) / p.α - 1 < poincareUpperMap p N_half ∧ poincareUpperMap p N_half < p.ζ :=
  (Classical.epsilon_spec (existsUnique_poincareUpperMap hp hN_half).exists).1

theorem upperPotential_poincareUpperMap {p : BiochemicalParams} (hp : OscillationRegime p)
    {N_half : ℝ} (hN_half : N_half ∈ Set.Ioo 0 (p.β / p.α - 1)) :
    upperPotential p (poincareUpperMap p N_half) = upperPotential p N_half :=
  (Classical.epsilon_spec (existsUnique_poincareUpperMap hp hN_half).exists).2

theorem upperBranchC_poincareUpperMap_eq_one {p : BiochemicalParams} (hp : OscillationRegime p)
    {N_half : ℝ} (hN_half : N_half ∈ Set.Ioo 0 (p.β / p.α - 1)) :
    upperBranchC p N_half (poincareUpperMap p N_half) = 1 := by
  have hN_half_lt : N_half < p.ζ :=
    hN_half.2.trans ((beta_div_alpha_sub_one_lt_add_gamma p).trans
      hp.beta_add_gamma_div_alpha_sub_one_lt_zeta)
  have hup := poincareUpperMap_mem_Ioo hp hN_half
  exact (upperBranchC_eq_one_iff hp hN_half_lt hup.2).mpr
    (upperPotential_poincareUpperMap hp hN_half)

/-- Along the upper-branch orbit segment from `N_half` up to `poincareUpperMap p N_half`,
`1 < upperBranchC p N_half N` on the entire open interval `(N_half, poincareUpperMap p N_half)`. -/
theorem upperBranchC_gt_one_on_Ioo {p : BiochemicalParams} (hp : OscillationRegime p)
    {N_half : ℝ} (hN_half : N_half ∈ Set.Ioo 0 (p.β / p.α - 1)) :
    ∀ N ∈ Set.Ioo N_half (poincareUpperMap p N_half), 1 < upperBranchC p N_half N := by
  intro N hN
  obtain ⟨hup_gt, hup_lt⟩ := poincareUpperMap_mem_Ioo hp hN_half
  have hN_lt : N < p.ζ := hN.2.trans hup_lt
  have hN_half_lt : N_half < p.ζ := hN.1.trans hN_lt
  rw [upperBranchC_gt_one_iff hp hN_half_lt hN_lt]
  rcases le_total N ((p.β + p.γ) / p.α - 1) with hle | hge
  · exact strictMonoOn_upperPotential hp
      (hN_half.2.trans (beta_div_alpha_sub_one_lt_add_gamma p)).le hle hN.1
  · have hlt := strictAntiOn_upperPotential hp ⟨hge, hN_lt⟩ ⟨hup_gt.le, hup_lt⟩ hN.2
    rwa [upperPotential_poincareUpperMap hp hN_half] at hlt

/-- Strict antitonicity of `poincareUpperMap p` on `(0, β / α - 1)`. -/
theorem strictAntiOn_poincareUpperMap {p : BiochemicalParams} (hp : OscillationRegime p) :
    StrictAntiOn (poincareUpperMap p) (Set.Ioo 0 (p.β / p.α - 1)) :=
  strictAntiOn_comp_inv
    ((strictMonoOn_upperPotential hp).mono fun _ hx ↦
      (hx.2.trans (beta_div_alpha_sub_one_lt_add_gamma p)).le)
    ((strictAntiOn_upperPotential hp).mono Set.Ioo_subset_Ico_self)
    (fun _ hx ↦ poincareUpperMap_mem_Ioo hp hx)
    (fun _ hx ↦ upperPotential_poincareUpperMap hp hx)

/-- Continuity of `poincareUpperMap p` on `(0, β / α - 1)`. -/
theorem continuousOn_poincareUpperMap {p : BiochemicalParams} (hp : OscillationRegime p) :
    ContinuousOn (poincareUpperMap p) (Set.Ioo 0 (p.β / p.α - 1)) :=
  continuousOn_of_strictAntiOn_comp
    ((strictAntiOn_upperPotential hp).mono Set.Ioo_subset_Ico_self)
    ((continuousOn_upperPotential hp).mono fun _ hx ↦
      hx.2.trans ((beta_div_alpha_sub_one_lt_add_gamma p).trans
        hp.beta_add_gamma_div_alpha_sub_one_lt_zeta))
    (fun _ hx ↦ poincareUpperMap_mem_Ioo hp hx)
    (fun _ hx ↦ upperPotential_poincareUpperMap hp hx)

/-- Full Poincaré return map `F(N₀) = poincareUpperMap p (poincareHalfMap p N₀)` on the switching
cross-section `C = 1`. -/
noncomputable def poincareReturnMap (p : BiochemicalParams) (N₀ : ℝ) : ℝ :=
  poincareUpperMap p (poincareHalfMap p N₀)

theorem poincareReturnMap_def (p : BiochemicalParams) :
    poincareReturnMap p = fun N₀ ↦ poincareUpperMap p (poincareHalfMap p N₀) := rfl

@[simp, grind =]
theorem poincareReturnMap_apply (p : BiochemicalParams) (N₀ : ℝ) :
    poincareReturnMap p N₀ = poincareUpperMap p (poincareHalfMap p N₀) := rfl

/-- `poincareReturnMap p` maps `[(β + γ) / α - 1, ζ]` strictly inside `((β + γ) / α - 1, ζ)`. -/
theorem poincareReturnMap_mapsTo {p : BiochemicalParams} (hp : OscillationRegime p) :
    Set.MapsTo (poincareReturnMap p)
      (Set.Icc ((p.β + p.γ) / p.α - 1) p.ζ) (Set.Ioo ((p.β + p.γ) / p.α - 1) p.ζ) :=
  fun _ hx ↦ poincareUpperMap_mem_Ioo hp (poincareHalfMap_mem_Ioo hp hx)

/-- Strict monotonicity of `poincareReturnMap p` on `[(β + γ) / α - 1, ζ]`. -/
theorem strictMonoOn_poincareReturnMap {p : BiochemicalParams} (hp : OscillationRegime p) :
    StrictMonoOn (poincareReturnMap p) (Set.Icc ((p.β + p.γ) / p.α - 1) p.ζ) :=
  fun _ hx _ hy hxy ↦
    strictAntiOn_poincareUpperMap hp (poincareHalfMap_mem_Ioo hp hy)
      (poincareHalfMap_mem_Ioo hp hx) (strictAntiOn_poincareHalfMap hp hx hy hxy)

/-- Continuity of `poincareReturnMap p` on `[(β + γ) / α - 1, ζ]`. -/
theorem continuousOn_poincareReturnMap {p : BiochemicalParams} (hp : OscillationRegime p) :
    ContinuousOn (poincareReturnMap p) (Set.Icc ((p.β + p.γ) / p.α - 1) p.ζ) :=
  (continuousOn_poincareUpperMap hp).comp (continuousOn_poincareHalfMap hp)
    fun _ hx ↦ poincareHalfMap_mem_Ioo hp hx

end PoincareMap

/-! ### 2. Fixed Point of the Poincaré Return Map -/

section PoincareFixedPoint

/-- Existence of a fixed point `N* ∈ ((β + γ) / α - 1, ζ)` of `poincareReturnMap p` in
`OscillationRegime p`. -/
theorem exists_poincareFixedPoint {p : BiochemicalParams} (hp : OscillationRegime p) :
    ∃ NStar ∈ Set.Ioo ((p.β + p.γ) / p.α - 1) p.ζ, poincareReturnMap p NStar = NStar := by
  set a₁ : ℝ := (p.β + p.γ) / p.α - 1
  have ha₁ζ : a₁ < p.ζ := hp.beta_add_gamma_div_alpha_sub_one_lt_zeta
  have hmaps := poincareReturnMap_mapsTo hp
  have ha₁_img := hmaps (Set.left_mem_Icc.mpr ha₁ζ.le)
  have hζ_img := hmaps (Set.right_mem_Icc.mpr ha₁ζ.le)
  have hcont : ContinuousOn (fun N₀ ↦ poincareReturnMap p N₀ - N₀) (Set.Icc a₁ p.ζ) :=
    (continuousOn_poincareReturnMap hp).sub continuousOn_id
  have hle_left : poincareReturnMap p p.ζ - p.ζ ≤ 0 := sub_nonpos.mpr hζ_img.2.le
  have hle_right : 0 ≤ poincareReturnMap p a₁ - a₁ := sub_nonneg.mpr ha₁_img.1.le
  obtain ⟨NStar, hNStar_Icc, hzero⟩ :=
    intermediate_value_Icc' ha₁ζ.le hcont ⟨hle_left, hle_right⟩
  have hfix : poincareReturnMap p NStar = NStar := sub_eq_zero.mp hzero
  have hNStar_Ioo : NStar ∈ Set.Ioo a₁ p.ζ := by
    rw [← hfix]
    exact hmaps hNStar_Icc
  exact ⟨NStar, hNStar_Ioo, hfix⟩

/-- Fixed point `N* ∈ ((β + γ) / α - 1, ζ)` of `poincareReturnMap p`. -/
noncomputable def poincareFixedPoint (p : BiochemicalParams) : ℝ :=
  Classical.epsilon fun NStar ↦
    NStar ∈ Set.Ioo ((p.β + p.γ) / p.α - 1) p.ζ ∧ poincareReturnMap p NStar = NStar

theorem poincareFixedPoint_def (p : BiochemicalParams) :
    poincareFixedPoint p = Classical.epsilon fun NStar ↦
      NStar ∈ Set.Ioo ((p.β + p.γ) / p.α - 1) p.ζ ∧ poincareReturnMap p NStar = NStar := rfl

/-- Half-cycle turning coordinate `N_mid = poincareHalfMap p (poincareFixedPoint p)` on `C = 1`. -/
noncomputable def poincareFixedMid (p : BiochemicalParams) : ℝ :=
  poincareHalfMap p (poincareFixedPoint p)

theorem poincareFixedMid_def (p : BiochemicalParams) :
    poincareFixedMid p = poincareHalfMap p (poincareFixedPoint p) := rfl

@[simp, grind =]
theorem poincareFixedMid_apply (p : BiochemicalParams) :
    poincareFixedMid p = poincareHalfMap p (poincareFixedPoint p) := rfl

theorem poincareFixedPoint_mem_Ioo {p : BiochemicalParams} (hp : OscillationRegime p) :
    (p.β + p.γ) / p.α - 1 < poincareFixedPoint p ∧ poincareFixedPoint p < p.ζ :=
  (Classical.epsilon_spec (exists_poincareFixedPoint hp)).1

theorem poincareFixedPoint_mem_Icc {p : BiochemicalParams} (hp : OscillationRegime p) :
    poincareFixedPoint p ∈ Set.Icc ((p.β + p.γ) / p.α - 1) p.ζ :=
  Set.Ioo_subset_Icc_self (poincareFixedPoint_mem_Ioo hp)

theorem poincareFixedPoint_eq {p : BiochemicalParams} (hp : OscillationRegime p) :
    poincareReturnMap p (poincareFixedPoint p) = poincareFixedPoint p :=
  (Classical.epsilon_spec (exists_poincareFixedPoint hp)).2

theorem poincareFixedMid_mem_Ioo {p : BiochemicalParams} (hp : OscillationRegime p) :
    0 < poincareFixedMid p ∧ poincareFixedMid p < p.β / p.α - 1 :=
  poincareHalfMap_mem_Ioo hp (poincareFixedPoint_mem_Icc hp)

theorem poincareFixedMid_lt_poincareFixedPoint {p : BiochemicalParams} (hp : OscillationRegime p) :
    poincareFixedMid p < poincareFixedPoint p :=
  (poincareFixedMid_mem_Ioo hp).2.trans
    ((beta_div_alpha_sub_one_lt_add_gamma p).trans (poincareFixedPoint_mem_Ioo hp).1)

theorem lowerBranchC_fixed_eq_one {p : BiochemicalParams} (hp : OscillationRegime p) :
    lowerBranchC p (poincareFixedPoint p) (poincareFixedMid p) = 1 :=
  lowerBranchC_poincareHalfMap_eq_one hp (poincareFixedPoint_mem_Icc hp)

theorem upperBranchC_fixed_eq_one {p : BiochemicalParams} (hp : OscillationRegime p) :
    upperBranchC p (poincareFixedMid p) (poincareFixedPoint p) = 1 := by
  have h := upperBranchC_poincareUpperMap_eq_one hp (poincareFixedMid_mem_Ioo hp)
  rw [poincareFixedMid_apply, ← poincareReturnMap_apply, poincareFixedPoint_eq hp] at h
  exact h

theorem lowerBranchC_fixed_lt_one_on_Ioo {p : BiochemicalParams} (hp : OscillationRegime p) :
    ∀ N ∈ Set.Ioo (poincareFixedMid p) (poincareFixedPoint p),
      0 < lowerBranchC p (poincareFixedPoint p) N ∧ lowerBranchC p (poincareFixedPoint p) N < 1 :=
  lowerBranchC_lt_one_on_Ioo hp (poincareFixedPoint_mem_Icc hp)

theorem upperBranchC_fixed_gt_one_on_Ioo {p : BiochemicalParams} (hp : OscillationRegime p) :
    ∀ N ∈ Set.Ioo (poincareFixedMid p) (poincareFixedPoint p),
      1 < upperBranchC p (poincareFixedMid p) N := by
  have h := upperBranchC_gt_one_on_Ioo hp (poincareFixedMid_mem_Ioo hp)
  rw [poincareFixedMid_apply, ← poincareReturnMap_apply, poincareFixedPoint_eq hp] at h
  exact h

end PoincareFixedPoint

/-! ### 3. Explicit Global Periodic Limit Cycle `limitCycleOrbit` on `ℝ` -/

section LimitCycle

/-- Sub-threshold half-period `T₁ = log(N* / N_mid)` spent in `Σ⁻`. -/
noncomputable def limitCycleTimeMinus (p : BiochemicalParams) : ℝ :=
  Real.log (poincareFixedPoint p / poincareFixedMid p)

theorem limitCycleTimeMinus_def (p : BiochemicalParams) :
    limitCycleTimeMinus p = Real.log (poincareFixedPoint p / poincareFixedMid p) := rfl

/-- Supra-threshold half-period `T₂ = log((ζ - N_mid) / (ζ - N*))` spent in `Σ⁺`. -/
noncomputable def limitCycleTimePlus (p : BiochemicalParams) : ℝ :=
  Real.log ((p.ζ - poincareFixedMid p) / (p.ζ - poincareFixedPoint p))

theorem limitCycleTimePlus_def (p : BiochemicalParams) :
    limitCycleTimePlus p =
      Real.log ((p.ζ - poincareFixedMid p) / (p.ζ - poincareFixedPoint p)) := rfl

/-- Fundamental period `T = T₁ + T₂` of the closed relaxation-oscillation orbit. -/
noncomputable def limitCyclePeriod (p : BiochemicalParams) : ℝ :=
  limitCycleTimeMinus p + limitCycleTimePlus p

theorem limitCyclePeriod_def (p : BiochemicalParams) :
    limitCyclePeriod p = limitCycleTimeMinus p + limitCycleTimePlus p := rfl

theorem limitCycleTimeMinus_pos {p : BiochemicalParams} (hp : OscillationRegime p) :
    0 < limitCycleTimeMinus p := by
  rw [limitCycleTimeMinus_def]
  exact Real.log_pos ((one_lt_div (poincareFixedMid_mem_Ioo hp).1).mpr
    (poincareFixedMid_lt_poincareFixedPoint hp))

theorem limitCycleTimePlus_pos {p : BiochemicalParams} (hp : OscillationRegime p) :
    0 < limitCycleTimePlus p := by
  rw [limitCycleTimePlus_def]
  have hsub : 0 < p.ζ - poincareFixedPoint p := sub_pos.mpr (poincareFixedPoint_mem_Ioo hp).2
  exact Real.log_pos ((one_lt_div hsub).mpr
    (by linarith [poincareFixedMid_lt_poincareFixedPoint hp]))

theorem limitCyclePeriod_pos {p : BiochemicalParams} (hp : OscillationRegime p) :
    0 < limitCyclePeriod p :=
  add_pos (limitCycleTimeMinus_pos hp) (limitCycleTimePlus_pos hp)

/-- Fundamental-domain parameterization of the closed limit cycle on `[0, limitCyclePeriod p]`. -/
noncomputable def limitCycleFund (p : BiochemicalParams) (t : ℝ) : ℝ × ℝ :=
  if t ≤ limitCycleTimeMinus p then
    (poincareFixedPoint p * Real.exp (-t),
      lowerBranchC p (poincareFixedPoint p) (poincareFixedPoint p * Real.exp (-t)))
  else
    (p.ζ - (p.ζ - poincareFixedMid p) * Real.exp (-(t - limitCycleTimeMinus p)),
      upperBranchC p (poincareFixedMid p)
        (p.ζ - (p.ζ - poincareFixedMid p) * Real.exp (-(t - limitCycleTimeMinus p))))

theorem limitCycleFund_def (p : BiochemicalParams) (t : ℝ) :
    limitCycleFund p t =
      if t ≤ limitCycleTimeMinus p then
        (poincareFixedPoint p * Real.exp (-t),
          lowerBranchC p (poincareFixedPoint p) (poincareFixedPoint p * Real.exp (-t)))
      else
        (p.ζ - (p.ζ - poincareFixedMid p) * Real.exp (-(t - limitCycleTimeMinus p)),
          upperBranchC p (poincareFixedMid p)
            (p.ζ - (p.ζ - poincareFixedMid p) * Real.exp (-(t - limitCycleTimeMinus p)))) :=
  rfl

/-- Global periodic extension `limitCycleOrbit p : ℝ → ℝ × ℝ` with period `limitCyclePeriod p`. -/
noncomputable def limitCycleOrbit (p : BiochemicalParams) (t : ℝ) : ℝ × ℝ :=
  limitCycleFund p (t - (Int.floor (t / limitCyclePeriod p) : ℝ) * limitCyclePeriod p)

theorem limitCycleOrbit_def (p : BiochemicalParams) (t : ℝ) :
    limitCycleOrbit p t =
      limitCycleFund p (t - (Int.floor (t / limitCyclePeriod p) : ℝ) * limitCyclePeriod p) :=
  rfl

private noncomputable def limitCycleMinusN (p : BiochemicalParams) (t : ℝ) : ℝ :=
  poincareFixedPoint p * Real.exp (-t)

private noncomputable def limitCycleMinusBranch (p : BiochemicalParams) (t : ℝ) : ℝ × ℝ :=
  (limitCycleMinusN p t, lowerBranchC p (poincareFixedPoint p) (limitCycleMinusN p t))

private noncomputable def limitCyclePlusN (p : BiochemicalParams) (s : ℝ) : ℝ :=
  p.ζ - (p.ζ - poincareFixedMid p) * Real.exp (-s)

private noncomputable def limitCyclePlusBranch (p : BiochemicalParams) (s : ℝ) : ℝ × ℝ :=
  (limitCyclePlusN p s, upperBranchC p (poincareFixedMid p) (limitCyclePlusN p s))

private lemma limitCycleMinusN_pos {p : BiochemicalParams} (hp : OscillationRegime p) (t : ℝ) :
    0 < limitCycleMinusN p t := by
  have hNStar : 0 < poincareFixedPoint p :=
    (poincareFixedMid_mem_Ioo hp).1.trans (poincareFixedMid_lt_poincareFixedPoint hp)
  exact mul_pos hNStar (Real.exp_pos (-t))

private lemma limitCycleMinusN_zero (p : BiochemicalParams) :
    limitCycleMinusN p 0 = poincareFixedPoint p := by
  simp [limitCycleMinusN]

private lemma limitCycleMinusN_timeMinus {p : BiochemicalParams} (hp : OscillationRegime p) :
    limitCycleMinusN p (limitCycleTimeMinus p) = poincareFixedMid p := by
  have hNMid : 0 < poincareFixedMid p := (poincareFixedMid_mem_Ioo hp).1
  have hNStar : 0 < poincareFixedPoint p := hNMid.trans (poincareFixedMid_lt_poincareFixedPoint hp)
  rw [limitCycleMinusN, limitCycleTimeMinus_def, Real.exp_neg,
    Real.exp_log (div_pos hNStar hNMid), inv_div, mul_div_cancel₀ _ hNStar.ne']

private lemma limitCycleMinusN_mem_Ioo {p : BiochemicalParams} (hp : OscillationRegime p)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (limitCycleTimeMinus p)) :
    limitCycleMinusN p t ∈ Set.Ioo (poincareFixedMid p) (poincareFixedPoint p) := by
  have hNMid : 0 < poincareFixedMid p := (poincareFixedMid_mem_Ioo hp).1
  have hNStar : 0 < poincareFixedPoint p := hNMid.trans (poincareFixedMid_lt_poincareFixedPoint hp)
  have hexp1 : Real.exp (-limitCycleTimeMinus p) < Real.exp (-t) :=
    Real.exp_lt_exp.mpr (neg_lt_neg ht.2)
  have hexp2 : Real.exp (-t) < Real.exp (-0) := Real.exp_lt_exp.mpr (neg_lt_neg ht.1)
  have h1 : limitCycleMinusN p (limitCycleTimeMinus p) < limitCycleMinusN p t :=
    mul_lt_mul_of_pos_left hexp1 hNStar
  have h2 : limitCycleMinusN p t < limitCycleMinusN p 0 :=
    mul_lt_mul_of_pos_left hexp2 hNStar
  rw [limitCycleMinusN_timeMinus hp] at h1
  rw [limitCycleMinusN_zero] at h2
  exact ⟨h1, h2⟩

private lemma limitCyclePlusN_lt_zeta {p : BiochemicalParams} (hp : OscillationRegime p) (s : ℝ) :
    limitCyclePlusN p s < p.ζ := by
  have hlt : poincareFixedMid p < p.ζ :=
    (poincareFixedMid_lt_poincareFixedPoint hp).trans (poincareFixedPoint_mem_Ioo hp).2
  have hpos : 0 < (p.ζ - poincareFixedMid p) * Real.exp (-s) :=
    mul_pos (sub_pos.mpr hlt) (Real.exp_pos (-s))
  rw [limitCyclePlusN]
  linarith

private lemma limitCyclePlusN_zero (p : BiochemicalParams) :
    limitCyclePlusN p 0 = poincareFixedMid p := by
  simp [limitCyclePlusN]

private lemma limitCyclePlusN_timePlus {p : BiochemicalParams} (hp : OscillationRegime p) :
    limitCyclePlusN p (limitCycleTimePlus p) = poincareFixedPoint p := by
  have hNStar : poincareFixedPoint p < p.ζ := (poincareFixedPoint_mem_Ioo hp).2
  have hNMid : poincareFixedMid p < p.ζ :=
    (poincareFixedMid_lt_poincareFixedPoint hp).trans hNStar
  have h1 : 0 < p.ζ - poincareFixedPoint p := sub_pos.mpr hNStar
  have h2 : 0 < p.ζ - poincareFixedMid p := sub_pos.mpr hNMid
  rw [limitCyclePlusN, limitCycleTimePlus_def, Real.exp_neg, Real.exp_log (div_pos h2 h1),
    inv_div, mul_div_cancel₀ _ h2.ne']
  ring

private lemma limitCyclePlusN_mem_Ioo {p : BiochemicalParams} (hp : OscillationRegime p)
    {s : ℝ} (hs : s ∈ Set.Ioo 0 (limitCycleTimePlus p)) :
    limitCyclePlusN p s ∈ Set.Ioo (poincareFixedMid p) (poincareFixedPoint p) := by
  have hNMid : poincareFixedMid p < p.ζ :=
    (poincareFixedMid_lt_poincareFixedPoint hp).trans (poincareFixedPoint_mem_Ioo hp).2
  have hsub : 0 < p.ζ - poincareFixedMid p := sub_pos.mpr hNMid
  have hexp1 : Real.exp (-limitCycleTimePlus p) < Real.exp (-s) :=
    Real.exp_lt_exp.mpr (neg_lt_neg hs.2)
  have hexp2 : Real.exp (-s) < Real.exp (-0) := Real.exp_lt_exp.mpr (neg_lt_neg hs.1)
  have h1 : (p.ζ - poincareFixedMid p) * Real.exp (-limitCycleTimePlus p) <
      (p.ζ - poincareFixedMid p) * Real.exp (-s) := mul_lt_mul_of_pos_left hexp1 hsub
  have h2 : (p.ζ - poincareFixedMid p) * Real.exp (-s) <
      (p.ζ - poincareFixedMid p) * Real.exp (-0) := mul_lt_mul_of_pos_left hexp2 hsub
  have hlo : poincareFixedMid p < limitCyclePlusN p s := by
    rw [← limitCyclePlusN_zero p, limitCyclePlusN, limitCyclePlusN]
    linarith
  have hhi : limitCyclePlusN p s < poincareFixedPoint p := by
    rw [← limitCyclePlusN_timePlus hp, limitCyclePlusN, limitCyclePlusN]
    linarith
  exact ⟨hlo, hhi⟩

private lemma limitCycleMinusBranch_zero {p : BiochemicalParams} (hp : OscillationRegime p) :
    limitCycleMinusBranch p 0 = (poincareFixedPoint p, 1) := by
  have hNStar : 0 < poincareFixedPoint p :=
    (poincareFixedMid_mem_Ioo hp).1.trans (poincareFixedMid_lt_poincareFixedPoint hp)
  rw [limitCycleMinusBranch, limitCycleMinusN_zero, lowerBranchC_self hNStar]

private lemma limitCycleMinusBranch_timeMinus {p : BiochemicalParams} (hp : OscillationRegime p) :
    limitCycleMinusBranch p (limitCycleTimeMinus p) = (poincareFixedMid p, 1) := by
  rw [limitCycleMinusBranch, limitCycleMinusN_timeMinus hp, lowerBranchC_fixed_eq_one hp]

private lemma limitCyclePlusBranch_zero {p : BiochemicalParams} (hp : OscillationRegime p) :
    limitCyclePlusBranch p 0 = (poincareFixedMid p, 1) := by
  have hNMid : poincareFixedMid p < p.ζ :=
    (poincareFixedMid_lt_poincareFixedPoint hp).trans (poincareFixedPoint_mem_Ioo hp).2
  rw [limitCyclePlusBranch, limitCyclePlusN_zero, upperBranchC_self hNMid]

private lemma limitCyclePlusBranch_timePlus {p : BiochemicalParams} (hp : OscillationRegime p) :
    limitCyclePlusBranch p (limitCycleTimePlus p) = (poincareFixedPoint p, 1) := by
  rw [limitCyclePlusBranch, limitCyclePlusN_timePlus hp, upperBranchC_fixed_eq_one hp]

private lemma limitCycleMinusBranch_hasDerivAt {p : BiochemicalParams} (hp : OscillationRegime p)
    (t : ℝ) :
    HasDerivAt (limitCycleMinusBranch p) (fieldMinus p (limitCycleMinusBranch p t)) t := by
  have hNStar : 0 < poincareFixedPoint p :=
    (poincareFixedMid_mem_Ioo hp).1.trans (poincareFixedMid_lt_poincareFixedPoint hp)
  have hNt : 0 < limitCycleMinusN p t := limitCycleMinusN_pos hp t
  have hdN : HasDerivAt (limitCycleMinusN p) (-limitCycleMinusN p t) t := by
    have h0 : HasDerivAt (fun s : ℝ ↦ poincareFixedPoint p * Real.exp (-s))
        (poincareFixedPoint p * (Real.exp (-t) * (-1))) t :=
      ((hasDerivAt_id t).neg.exp).const_mul (poincareFixedPoint p)
    exact h0.congr_deriv (by rw [limitCycleMinusN]; ring)
  have hdC : HasDerivAt
      (fun s : ℝ ↦ lowerBranchC p (poincareFixedPoint p) (limitCycleMinusN p s))
      ((-p.α * (limitCycleMinusN p t + 1) *
        lowerBranchC p (poincareFixedPoint p) (limitCycleMinusN p t) + p.β) /
        (-limitCycleMinusN p t) * (-limitCycleMinusN p t)) t :=
    (lowerBranchC_hasDerivAt hNStar hNt).comp t hdN
  have hne : -limitCycleMinusN p t ≠ 0 := neg_ne_zero.mpr hNt.ne'
  have hdC' : HasDerivAt
      (fun s : ℝ ↦ lowerBranchC p (poincareFixedPoint p) (limitCycleMinusN p s))
      (-p.α * (limitCycleMinusN p t + 1) *
        lowerBranchC p (poincareFixedPoint p) (limitCycleMinusN p t) + p.β) t :=
    hdC.congr_deriv (div_mul_cancel₀ _ hne)
  rw [limitCycleMinusBranch, fieldMinus_apply]
  exact hdN.prodMk hdC'

private lemma limitCyclePlusBranch_hasDerivAt {p : BiochemicalParams} (hp : OscillationRegime p)
    (s : ℝ) :
    HasDerivAt (limitCyclePlusBranch p) (fieldPlus p (limitCyclePlusBranch p s)) s := by
  have hNMid : poincareFixedMid p < p.ζ :=
    (poincareFixedMid_lt_poincareFixedPoint hp).trans (poincareFixedPoint_mem_Ioo hp).2
  have hNs : limitCyclePlusN p s < p.ζ := limitCyclePlusN_lt_zeta hp s
  have hdN : HasDerivAt (limitCyclePlusN p) (-limitCyclePlusN p s + p.ζ) s := by
    have h0 : HasDerivAt (fun u : ℝ ↦ p.ζ - (p.ζ - poincareFixedMid p) * Real.exp (-u))
        (-((p.ζ - poincareFixedMid p) * (Real.exp (-s) * (-1)))) s :=
      (((hasDerivAt_id s).neg.exp).const_mul (p.ζ - poincareFixedMid p)).const_sub p.ζ
    exact h0.congr_deriv (by rw [limitCyclePlusN]; ring)
  have hdC : HasDerivAt
      (fun u : ℝ ↦ upperBranchC p (poincareFixedMid p) (limitCyclePlusN p u))
      ((-p.α * (limitCyclePlusN p s + 1) *
        upperBranchC p (poincareFixedMid p) (limitCyclePlusN p s) + p.β + p.γ) /
        (p.ζ - limitCyclePlusN p s) * (-limitCyclePlusN p s + p.ζ)) s :=
    (upperBranchC_hasDerivAt hNMid hNs).comp s hdN
  have hne : p.ζ - limitCyclePlusN p s ≠ 0 := (sub_pos.mpr hNs).ne'
  have hdC' : HasDerivAt
      (fun u : ℝ ↦ upperBranchC p (poincareFixedMid p) (limitCyclePlusN p u))
      (-p.α * (limitCyclePlusN p s + 1) *
        upperBranchC p (poincareFixedMid p) (limitCyclePlusN p s) + p.β + p.γ) s :=
    hdC.congr_deriv (by
      rw [show -limitCyclePlusN p s + p.ζ = p.ζ - limitCyclePlusN p s by ring,
        div_mul_cancel₀ _ hne])
  rw [limitCyclePlusBranch, fieldPlus_apply]
  exact hdN.prodMk hdC'

/-- Periodicity of `limitCycleOrbit p` with period `limitCyclePeriod p`. -/
theorem limitCycleOrbit_periodic (p : BiochemicalParams) :
    Function.Periodic (limitCycleOrbit p) (limitCyclePeriod p) := by
  intro t
  set T : ℝ := limitCyclePeriod p
  by_cases hT : T = 0
  · simp [T, hT]
  · rw [limitCycleOrbit_def, limitCycleOrbit_def]
    change limitCycleFund p ((t + T) - (Int.floor ((t + T) / T) : ℝ) * T) =
      limitCycleFund p (t - (Int.floor (t / T) : ℝ) * T)
    have hdiv : (t + T) / T = t / T + 1 := by rw [add_div, div_self hT]
    rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]
    congr 1
    ring

private lemma floor_div_eq_of_mem_Ico {T : ℝ} (hT : 0 < T) (k : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ico ((k : ℝ) * T) (((k + 1 : ℤ) : ℝ) * T)) :
    Int.floor (t / T) = k := by
  rw [Int.floor_eq_iff, le_div_iff₀ hT, div_lt_iff₀ hT]
  refine ⟨ht.1, ?_⟩
  simpa using ht.2

private lemma limitCycleOrbit_eq_minus_on_Icc {p : BiochemicalParams} (hp : OscillationRegime p)
    (k : ℤ) {t : ℝ}
    (ht : t ∈ Set.Icc ((k : ℝ) * limitCyclePeriod p)
      ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p)) :
    limitCycleOrbit p t = limitCycleMinusBranch p (t - (k : ℝ) * limitCyclePeriod p) := by
  set T : ℝ := limitCyclePeriod p
  set T₁ : ℝ := limitCycleTimeMinus p
  have hT : 0 < T := limitCyclePeriod_pos hp
  have hT₂ : 0 < limitCycleTimePlus p := limitCycleTimePlus_pos hp
  have hT_eq : T = T₁ + limitCycleTimePlus p := rfl
  have hlt : (k : ℝ) * T + T₁ < ((k + 1 : ℤ) : ℝ) * T := by
    rw [Int.cast_add, Int.cast_one]
    nlinarith
  have hfloor : Int.floor (t / T) = k :=
    floor_div_eq_of_mem_Ico hT k ⟨ht.1, ht.2.trans_lt hlt⟩
  rw [limitCycleOrbit_def]
  change limitCycleFund p (t - (Int.floor (t / T) : ℝ) * T) =
    limitCycleMinusBranch p (t - (k : ℝ) * T)
  rw [hfloor, limitCycleFund_def]
  split_ifs with hle
  · rfl
  · exact absurd (sub_le_iff_le_add'.mpr ht.2) hle

private lemma limitCycleOrbit_eq_plus_on_Icc {p : BiochemicalParams} (hp : OscillationRegime p)
    (k : ℤ) {t : ℝ}
    (ht : t ∈ Set.Icc ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p)
      (((k + 1 : ℤ) : ℝ) * limitCyclePeriod p)) :
    limitCycleOrbit p t =
      limitCyclePlusBranch p (t - (k : ℝ) * limitCyclePeriod p - limitCycleTimeMinus p) := by
  set T : ℝ := limitCyclePeriod p
  set T₁ : ℝ := limitCycleTimeMinus p
  have hT : 0 < T := limitCyclePeriod_pos hp
  have hT₁ : 0 < T₁ := limitCycleTimeMinus_pos hp
  have hT_eq : T = T₁ + limitCycleTimePlus p := rfl
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hper := limitCycleOrbit_periodic p ((k : ℝ) * T)
    have hT_def : limitCyclePeriod p = T := rfl
    have heq_shift : ((k + 1 : ℤ) : ℝ) * T = (k : ℝ) * T + T := by
      rw [Int.cast_add, Int.cast_one]; ring
    rw [hT_def] at hper
    rw [← heq_shift] at hper
    have h0 : limitCycleOrbit p ((k : ℝ) * T) = (poincareFixedPoint p, 1) := by
      have hmem0 : (k : ℝ) * T ∈ Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T₁) :=
        ⟨le_rfl, (lt_add_of_pos_right _ hT₁).le⟩
      rw [limitCycleOrbit_eq_minus_on_Icc hp k hmem0, sub_self, limitCycleMinusBranch_zero hp]
    have harg : ((k + 1 : ℤ) : ℝ) * T - (k : ℝ) * T - T₁ = limitCycleTimePlus p := by
      rw [heq_shift, hT_eq]; ring
    rw [hper, h0, harg, limitCyclePlusBranch_timePlus hp]
  · have hgt_left : (k : ℝ) * T < t := (lt_add_of_pos_right _ hT₁).trans_le ht.1
    have hfloor : Int.floor (t / T) = k := floor_div_eq_of_mem_Ico hT k ⟨hgt_left.le, hlt⟩
    rw [limitCycleOrbit_def]
    change limitCycleFund p (t - (Int.floor (t / T) : ℝ) * T) =
      limitCyclePlusBranch p (t - (k : ℝ) * T - T₁)
    rw [hfloor, limitCycleFund_def]
    split_ifs with hle
    · have heq : t = (k : ℝ) * T + T₁ := by linarith [ht.1]
      rw [heq, add_sub_cancel_left, sub_self]
      change limitCycleMinusBranch p T₁ = limitCyclePlusBranch p 0
      rw [limitCycleMinusBranch_timeMinus hp, limitCyclePlusBranch_zero hp]
    · rfl

private lemma limitCycleOrbit_shifted_minus_hasDerivAt {p : BiochemicalParams}
    (hp : OscillationRegime p) (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ limitCycleMinusBranch p (s - c))
      (fieldMinus p (limitCycleMinusBranch p (t - c))) t := by
  have hsub : HasDerivAt (fun s : ℝ ↦ s - c) 1 t := by simpa using (hasDerivAt_id t).sub_const c
  exact ((limitCycleMinusBranch_hasDerivAt hp (t - c)).scomp t hsub).congr_deriv (one_smul ℝ _)

private lemma limitCycleOrbit_shifted_plus_hasDerivAt {p : BiochemicalParams}
    (hp : OscillationRegime p) (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ limitCyclePlusBranch p (s - c))
      (fieldPlus p (limitCyclePlusBranch p (t - c))) t := by
  have hsub : HasDerivAt (fun s : ℝ ↦ s - c) 1 t := by simpa using (hasDerivAt_id t).sub_const c
  exact ((limitCyclePlusBranch_hasDerivAt hp (t - c)).scomp t hsub).congr_deriv (one_smul ℝ _)

private lemma limitCycleOrbit_at_period_mul {p : BiochemicalParams} (hp : OscillationRegime p)
    (k : ℤ) :
    limitCycleOrbit p ((k : ℝ) * limitCyclePeriod p) = (poincareFixedPoint p, 1) := by
  have hT₁ : 0 < limitCycleTimeMinus p := limitCycleTimeMinus_pos hp
  have hmem : (k : ℝ) * limitCyclePeriod p ∈
      Set.Icc ((k : ℝ) * limitCyclePeriod p)
        ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p) :=
    ⟨le_rfl, (lt_add_of_pos_right _ hT₁).le⟩
  rw [limitCycleOrbit_eq_minus_on_Icc hp k hmem, sub_self, limitCycleMinusBranch_zero hp]

private lemma limitCycleOrbit_at_switching_mid {p : BiochemicalParams} (hp : OscillationRegime p)
    (k : ℤ) :
    limitCycleOrbit p ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p) =
      (poincareFixedMid p, 1) := by
  have hT₁ : 0 < limitCycleTimeMinus p := limitCycleTimeMinus_pos hp
  have hmem : (k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p ∈
      Set.Icc ((k : ℝ) * limitCyclePeriod p)
        ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p) :=
    ⟨(lt_add_of_pos_right _ hT₁).le, le_rfl⟩
  rw [limitCycleOrbit_eq_minus_on_Icc hp k hmem, add_sub_cancel_left,
    limitCycleMinusBranch_timeMinus hp]

private lemma limitCycleOrbit_deriv_at_period_mul {p : BiochemicalParams} (hp : OscillationRegime p)
    (k : ℤ) :
    (HasDerivWithinAt (limitCycleOrbit p) (fieldPlus p (poincareFixedPoint p, 1))
        (Set.Iic ((k : ℝ) * limitCyclePeriod p)) ((k : ℝ) * limitCyclePeriod p) ∧
      HasDerivWithinAt (limitCycleOrbit p) (fieldPlus p (poincareFixedPoint p, 1))
        (Set.Iio ((k : ℝ) * limitCyclePeriod p)) ((k : ℝ) * limitCyclePeriod p) ∧
      derivWithin (limitCycleOrbit p) (Set.Iio ((k : ℝ) * limitCyclePeriod p))
        ((k : ℝ) * limitCyclePeriod p) = fieldPlus p (poincareFixedPoint p, 1)) ∧
    (HasDerivWithinAt (limitCycleOrbit p) (fieldMinus p (poincareFixedPoint p, 1))
        (Set.Ici ((k : ℝ) * limitCyclePeriod p)) ((k : ℝ) * limitCyclePeriod p) ∧
      HasDerivWithinAt (limitCycleOrbit p) (fieldMinus p (poincareFixedPoint p, 1))
        (Set.Ioi ((k : ℝ) * limitCyclePeriod p)) ((k : ℝ) * limitCyclePeriod p) ∧
      derivWithin (limitCycleOrbit p) (Set.Ioi ((k : ℝ) * limitCyclePeriod p))
        ((k : ℝ) * limitCyclePeriod p) = fieldMinus p (poincareFixedPoint p, 1)) := by
  set T : ℝ := limitCyclePeriod p
  set T₁ : ℝ := limitCycleTimeMinus p
  have hT₁ : 0 < T₁ := limitCycleTimeMinus_pos hp
  have hT₂ : 0 < limitCycleTimePlus p := limitCycleTimePlus_pos hp
  have hT_eq : T = T₁ + limitCycleTimePlus p := rfl
  constructor
  · have hab : ((k - 1 : ℤ) : ℝ) * T + T₁ < (k : ℝ) * T := by
      rw [Int.cast_sub, Int.cast_one]
      nlinarith
    have heq : ∀ s ∈ Set.Icc (((k - 1 : ℤ) : ℝ) * T + T₁) ((k : ℝ) * T),
        limitCycleOrbit p s = limitCyclePlusBranch p (s - (((k - 1 : ℤ) : ℝ) * T + T₁)) := by
      intro s hs
      have hs' :
          s ∈ Set.Icc (((k - 1 : ℤ) : ℝ) * T + T₁) ((((k - 1 : ℤ) + 1 : ℤ) : ℝ) * T) := by
        simpa [sub_add_cancel] using hs
      simpa [sub_sub] using limitCycleOrbit_eq_plus_on_Icc hp (k - 1) hs'
    have hg : HasDerivAt (fun s : ℝ ↦ limitCyclePlusBranch p (s - (((k - 1 : ℤ) : ℝ) * T + T₁)))
        (fieldPlus p (poincareFixedPoint p, 1)) ((k : ℝ) * T) := by
      have harg : (k : ℝ) * T - (((k - 1 : ℤ) : ℝ) * T + T₁) = limitCycleTimePlus p := by
        rw [Int.cast_sub, Int.cast_one, hT_eq]; ring
      have hd := limitCycleOrbit_shifted_plus_hasDerivAt hp (((k - 1 : ℤ) : ℝ) * T + T₁)
        ((k : ℝ) * T)
      rwa [harg, limitCyclePlusBranch_timePlus hp] at hd
    exact hasDerivWithinAt_Iic_of_Icc hab heq hg
  · have hab : (k : ℝ) * T < (k : ℝ) * T + T₁ := lt_add_of_pos_right _ hT₁
    have heq : ∀ s ∈ Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T₁),
        limitCycleOrbit p s = limitCycleMinusBranch p (s - (k : ℝ) * T) :=
      fun s hs ↦ limitCycleOrbit_eq_minus_on_Icc hp k hs
    have hg : HasDerivAt (fun s : ℝ ↦ limitCycleMinusBranch p (s - (k : ℝ) * T))
        (fieldMinus p (poincareFixedPoint p, 1)) ((k : ℝ) * T) := by
      have hd := limitCycleOrbit_shifted_minus_hasDerivAt hp ((k : ℝ) * T) ((k : ℝ) * T)
      rwa [sub_self, limitCycleMinusBranch_zero hp] at hd
    exact hasDerivWithinAt_Ici_of_Icc hab heq hg

private lemma limitCycleOrbit_deriv_at_switching_mid {p : BiochemicalParams}
    (hp : OscillationRegime p) (k : ℤ) :
    (HasDerivWithinAt (limitCycleOrbit p) (fieldMinus p (poincareFixedMid p, 1))
        (Set.Iic ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p))
        ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p) ∧
      HasDerivWithinAt (limitCycleOrbit p) (fieldMinus p (poincareFixedMid p, 1))
        (Set.Iio ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p))
        ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p) ∧
      derivWithin (limitCycleOrbit p)
        (Set.Iio ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p))
        ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p) =
        fieldMinus p (poincareFixedMid p, 1)) ∧
    (HasDerivWithinAt (limitCycleOrbit p) (fieldPlus p (poincareFixedMid p, 1))
        (Set.Ici ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p))
        ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p) ∧
      HasDerivWithinAt (limitCycleOrbit p) (fieldPlus p (poincareFixedMid p, 1))
        (Set.Ioi ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p))
        ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p) ∧
      derivWithin (limitCycleOrbit p)
        (Set.Ioi ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p))
        ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p) =
        fieldPlus p (poincareFixedMid p, 1)) := by
  set T : ℝ := limitCyclePeriod p
  set T₁ : ℝ := limitCycleTimeMinus p
  have hT₁ : 0 < T₁ := limitCycleTimeMinus_pos hp
  have hT₂ : 0 < limitCycleTimePlus p := limitCycleTimePlus_pos hp
  have hT_eq : T = T₁ + limitCycleTimePlus p := rfl
  constructor
  · have hab : (k : ℝ) * T < (k : ℝ) * T + T₁ := lt_add_of_pos_right _ hT₁
    have heq : ∀ s ∈ Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T₁),
        limitCycleOrbit p s = limitCycleMinusBranch p (s - (k : ℝ) * T) :=
      fun s hs ↦ limitCycleOrbit_eq_minus_on_Icc hp k hs
    have hg : HasDerivAt (fun s : ℝ ↦ limitCycleMinusBranch p (s - (k : ℝ) * T))
        (fieldMinus p (poincareFixedMid p, 1)) ((k : ℝ) * T + T₁) := by
      have hd := limitCycleOrbit_shifted_minus_hasDerivAt hp ((k : ℝ) * T) ((k : ℝ) * T + T₁)
      rwa [add_sub_cancel_left, limitCycleMinusBranch_timeMinus hp] at hd
    exact hasDerivWithinAt_Iic_of_Icc hab heq hg
  · have hab : (k : ℝ) * T + T₁ < ((k + 1 : ℤ) : ℝ) * T := by
      rw [Int.cast_add, Int.cast_one]; nlinarith
    have heq : ∀ s ∈ Set.Icc ((k : ℝ) * T + T₁) (((k + 1 : ℤ) : ℝ) * T),
        limitCycleOrbit p s = limitCyclePlusBranch p (s - ((k : ℝ) * T + T₁)) := by
      intro s hs
      simpa [sub_sub] using limitCycleOrbit_eq_plus_on_Icc hp k hs
    have hg : HasDerivAt (fun s : ℝ ↦ limitCyclePlusBranch p (s - ((k : ℝ) * T + T₁)))
        (fieldPlus p (poincareFixedMid p, 1)) ((k : ℝ) * T + T₁) := by
      have hd := limitCycleOrbit_shifted_plus_hasDerivAt hp ((k : ℝ) * T + T₁) ((k : ℝ) * T + T₁)
      rwa [sub_self, limitCyclePlusBranch_zero hp] at hd
    exact hasDerivWithinAt_Ici_of_Icc hab heq hg

/-- On every sub-threshold open interval `(k * T, k * T + T₁)`, `limitCycleOrbit p` remains in
`sigmaMinus` and solves both `fieldMinus p` and `nonsmoothField p`. -/
theorem limitCycleOrbit_hasDerivAt_minus {p : BiochemicalParams} (hp : OscillationRegime p)
    (k : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ioo ((k : ℝ) * limitCyclePeriod p)
      ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p)) :
    limitCycleOrbit p t ∈ sigmaMinus ∧
      HasDerivAt (limitCycleOrbit p) (fieldMinus p (limitCycleOrbit p t)) t ∧
      HasDerivAt (limitCycleOrbit p) (nonsmoothField p (limitCycleOrbit p t)) t := by
  set T : ℝ := limitCyclePeriod p
  set T₁ : ℝ := limitCycleTimeMinus p
  have hmem_Icc : t ∈ Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T₁) := Set.Ioo_subset_Icc_self ht
  have heq_t : limitCycleOrbit p t = limitCycleMinusBranch p (t - (k : ℝ) * T) :=
    limitCycleOrbit_eq_minus_on_Icc hp k hmem_Icc
  have hsub_Ioo : t - (k : ℝ) * T ∈ Set.Ioo 0 T₁ := ⟨sub_pos.mpr ht.1, sub_lt_iff_lt_add'.mpr ht.2⟩
  have hN_Ioo : limitCycleMinusN p (t - (k : ℝ) * T) ∈
      Set.Ioo (poincareFixedMid p) (poincareFixedPoint p) :=
    limitCycleMinusN_mem_Ioo hp hsub_Ioo
  have hC_bounds := lowerBranchC_fixed_lt_one_on_Ioo hp _ hN_Ioo
  have hN_pos : 0 < limitCycleMinusN p (t - (k : ℝ) * T) :=
    (poincareFixedMid_mem_Ioo hp).1.trans hN_Ioo.1
  have hsigma : limitCycleOrbit p t ∈ sigmaMinus := by
    rw [mem_sigmaMinus_iff, mem_positiveQuadrant_iff, switchingFn_apply, heq_t,
      limitCycleMinusBranch]
    exact ⟨⟨hN_pos.le, hC_bounds.1.le⟩, sub_neg.mpr hC_bounds.2⟩
  have hd : HasDerivAt (limitCycleOrbit p) (fieldMinus p (limitCycleOrbit p t)) t := by
    rw [heq_t]
    exact hasDerivAt_of_Ioo_subset_Icc ht
      (fun s hs ↦ limitCycleOrbit_eq_minus_on_Icc hp k hs)
      (limitCycleOrbit_shifted_minus_hasDerivAt hp ((k : ℝ) * T) t)
  have hns : nonsmoothField p (limitCycleOrbit p t) = fieldMinus p (limitCycleOrbit p t) :=
    nonsmoothField_eq_fieldMinus (sub_neg.mp (mem_sigmaMinus_iff.mp hsigma).2)
  exact ⟨hsigma, hd, hns ▸ hd⟩

/-- On every supra-threshold open interval `(k * T + T₁, (k + 1) * T)`, `limitCycleOrbit p`
remains in `sigmaPlus` and solves both `fieldPlus p` and `nonsmoothField p`. -/
theorem limitCycleOrbit_hasDerivAt_plus {p : BiochemicalParams} (hp : OscillationRegime p)
    (k : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ioo ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p)
      (((k + 1 : ℤ) : ℝ) * limitCyclePeriod p)) :
    limitCycleOrbit p t ∈ sigmaPlus ∧
      HasDerivAt (limitCycleOrbit p) (fieldPlus p (limitCycleOrbit p t)) t ∧
      HasDerivAt (limitCycleOrbit p) (nonsmoothField p (limitCycleOrbit p t)) t := by
  set T : ℝ := limitCyclePeriod p
  set T₁ : ℝ := limitCycleTimeMinus p
  have hT_eq : T = T₁ + limitCycleTimePlus p := rfl
  have hmem_Icc : t ∈ Set.Icc ((k : ℝ) * T + T₁) (((k + 1 : ℤ) : ℝ) * T) :=
    Set.Ioo_subset_Icc_self ht
  have heq_t : limitCycleOrbit p t = limitCyclePlusBranch p (t - ((k : ℝ) * T + T₁)) := by
    simpa [sub_sub] using limitCycleOrbit_eq_plus_on_Icc hp k hmem_Icc
  have hsub_Ioo : t - ((k : ℝ) * T + T₁) ∈ Set.Ioo 0 (limitCycleTimePlus p) := by
    refine ⟨sub_pos.mpr ht.1, ?_⟩
    have hlt2 : t < (k : ℝ) * T + T₁ + limitCycleTimePlus p := by
      have hcast : ((k + 1 : ℤ) : ℝ) * T = (k : ℝ) * T + T₁ + limitCycleTimePlus p := by
        rw [Int.cast_add, Int.cast_one, hT_eq]; ring
      linarith [ht.2]
    linarith
  have hN_Ioo : limitCyclePlusN p (t - ((k : ℝ) * T + T₁)) ∈
      Set.Ioo (poincareFixedMid p) (poincareFixedPoint p) :=
    limitCyclePlusN_mem_Ioo hp hsub_Ioo
  have hC_gt := upperBranchC_fixed_gt_one_on_Ioo hp _ hN_Ioo
  have hN_pos : 0 < limitCyclePlusN p (t - ((k : ℝ) * T + T₁)) :=
    (poincareFixedMid_mem_Ioo hp).1.trans hN_Ioo.1
  have hsigma : limitCycleOrbit p t ∈ sigmaPlus := by
    rw [mem_sigmaPlus_iff, mem_positiveQuadrant_iff, switchingFn_apply, heq_t, limitCyclePlusBranch]
    exact ⟨⟨hN_pos.le, (zero_lt_one.trans hC_gt).le⟩, sub_pos.mpr hC_gt⟩
  have hd : HasDerivAt (limitCycleOrbit p) (fieldPlus p (limitCycleOrbit p t)) t := by
    rw [heq_t]
    exact hasDerivAt_of_Ioo_subset_Icc ht
      (fun s hs ↦ by simpa [sub_sub] using limitCycleOrbit_eq_plus_on_Icc hp k hs)
      (limitCycleOrbit_shifted_plus_hasDerivAt hp ((k : ℝ) * T + T₁) t)
  have hns : nonsmoothField p (limitCycleOrbit p t) = fieldPlus p (limitCycleOrbit p t) :=
    nonsmoothField_eq_fieldPlus (sub_pos.mp (mem_sigmaPlus_iff.mp hsigma).2).le
  exact ⟨hsigma, hd, hns ▸ hd⟩

private lemma limitCycleOrbit_cases {p : BiochemicalParams} (hp : OscillationRegime p) (t : ℝ) :
    ∃ k : ℤ,
      t = (k : ℝ) * limitCyclePeriod p ∨
      t ∈ Set.Ioo ((k : ℝ) * limitCyclePeriod p)
        ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p) ∨
      t = (k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p ∨
      t ∈ Set.Ioo ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p)
        (((k + 1 : ℤ) : ℝ) * limitCyclePeriod p) := by
  set T : ℝ := limitCyclePeriod p
  set T₁ : ℝ := limitCycleTimeMinus p
  have hT : 0 < T := limitCyclePeriod_pos hp
  set k : ℤ := Int.floor (t / T)
  refine ⟨k, ?_⟩
  have hk_le : (k : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
  have hk_lt : t < ((k + 1 : ℤ) : ℝ) * T := by
    rw [Int.cast_add, Int.cast_one]
    exact (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
  rcases eq_or_lt_of_le hk_le with h0 | h0
  · exact Or.inl h0.symm
  · rcases lt_trichotomy t ((k : ℝ) * T + T₁) with h1 | h1 | h1
    · exact Or.inr (Or.inl ⟨h0, h1⟩)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, hk_lt⟩))

/-- Global continuity of `limitCycleOrbit p` on `ℝ`. -/
theorem limitCycleOrbit_continuous {p : BiochemicalParams} (hp : OscillationRegime p) :
    Continuous (limitCycleOrbit p) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases limitCycleOrbit_cases hp t with ⟨k, rfl | hIoo | rfl | hIoo⟩
  · obtain ⟨⟨hL, _⟩, ⟨hR, _⟩⟩ := limitCycleOrbit_deriv_at_period_mul hp k
    exact continuousAt_iff_continuous_left_right.mpr ⟨hL.continuousWithinAt, hR.continuousWithinAt⟩
  · exact (limitCycleOrbit_hasDerivAt_minus hp k hIoo).2.1.continuousAt
  · obtain ⟨⟨hL, _⟩, ⟨hR, _⟩⟩ := limitCycleOrbit_deriv_at_switching_mid hp k
    exact continuousAt_iff_continuous_left_right.mpr ⟨hL.continuousWithinAt, hR.continuousWithinAt⟩
  · exact (limitCycleOrbit_hasDerivAt_plus hp k hIoo).2.1.continuousAt

/-- `limitCycleOrbit p` stays strictly inside the open positive quadrant `0 < N ∧ 0 < C` for all
`t : ℝ`. -/
theorem limitCycleOrbit_mem_openQuadrant {p : BiochemicalParams} (hp : OscillationRegime p) :
    ∀ t : ℝ, 0 < (limitCycleOrbit p t).1 ∧ 0 < (limitCycleOrbit p t).2 := by
  intro t
  have hNMid : 0 < poincareFixedMid p := (poincareFixedMid_mem_Ioo hp).1
  have hNStar : 0 < poincareFixedPoint p := hNMid.trans (poincareFixedMid_lt_poincareFixedPoint hp)
  rcases limitCycleOrbit_cases hp t with ⟨k, rfl | hIoo | rfl | hIoo⟩
  · rw [limitCycleOrbit_at_period_mul hp k]
    exact ⟨hNStar, zero_lt_one⟩
  · have hmem := limitCycleOrbit_eq_minus_on_Icc hp k (Set.Ioo_subset_Icc_self hIoo)
    have hsub : t - (k : ℝ) * limitCyclePeriod p ∈ Set.Ioo 0 (limitCycleTimeMinus p) :=
      ⟨sub_pos.mpr hIoo.1, sub_lt_iff_lt_add'.mpr hIoo.2⟩
    have hN := (limitCycleMinusN_mem_Ioo hp hsub).1
    have hC := (lowerBranchC_fixed_lt_one_on_Ioo hp _ (limitCycleMinusN_mem_Ioo hp hsub)).1
    rw [hmem, limitCycleMinusBranch]
    exact ⟨hNMid.trans hN, hC⟩
  · rw [limitCycleOrbit_at_switching_mid hp k]
    exact ⟨hNMid, zero_lt_one⟩
  · have hsig := (limitCycleOrbit_hasDerivAt_plus hp k hIoo).1
    have hC : 1 < (limitCycleOrbit p t).2 := sub_pos.mp (mem_sigmaPlus_iff.mp hsig).2
    have hmem : limitCycleOrbit p t =
        limitCyclePlusBranch p (t - ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p)) := by
      simpa [sub_sub] using limitCycleOrbit_eq_plus_on_Icc hp k (Set.Ioo_subset_Icc_self hIoo)
    have hsub : t - ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p) ∈
        Set.Ioo 0 (limitCycleTimePlus p) := by
      have hcast : ((k + 1 : ℤ) : ℝ) * limitCyclePeriod p =
          (k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p + limitCycleTimePlus p := by
        rw [limitCyclePeriod_def, Int.cast_add, Int.cast_one]; ring
      exact ⟨sub_pos.mpr hIoo.1, by linarith [hIoo.2]⟩
    have hN := (limitCyclePlusN_mem_Ioo hp hsub).1
    refine ⟨?_, zero_lt_one.trans hC⟩
    rw [hmem, limitCyclePlusBranch]
    exact hNMid.trans hN

theorem limitCycleOrbit_mem_positiveQuadrant {p : BiochemicalParams} (hp : OscillationRegime p)
    (t : ℝ) : limitCycleOrbit p t ∈ positiveQuadrant := by
  obtain ⟨h1, h2⟩ := limitCycleOrbit_mem_openQuadrant hp t
  exact ⟨h1.le, h2.le⟩

private lemma hasDerivAt_left_right_convexHull {f : ℝ → ℝ × ℝ} {S : Set (ℝ × ℝ)}
    {v : ℝ × ℝ} {t : ℝ} (hf : HasDerivAt f v t) (hv : v ∈ convexHull ℝ S) :
    HasDerivWithinAt f (derivWithin f (Set.Iio t) t) (Set.Iio t) t ∧
      HasDerivWithinAt f (derivWithin f (Set.Ioi t) t) (Set.Ioi t) t ∧
      derivWithin f (Set.Iio t) t ∈ convexHull ℝ S ∧
      derivWithin f (Set.Ioi t) t ∈ convexHull ℝ S := by
  have hL : HasDerivWithinAt f v (Set.Iio t) t := hf.hasDerivWithinAt
  have hR : HasDerivWithinAt f v (Set.Ioi t) t := hf.hasDerivWithinAt
  have hdL : derivWithin f (Set.Iio t) t = v := hL.derivWithin (uniqueDiffWithinAt_Iio t)
  have hdR : derivWithin f (Set.Ioi t) t = v := hR.derivWithin (uniqueDiffWithinAt_Ioi t)
  rw [hdL, hdR]
  exact ⟨hL, hR, hv, hv⟩

/-- Transversal switching-manifold crossings of `limitCycleOrbit p` and global Filippov
differential inclusion `ẋ(t) ∈ convexHull ℝ {F₁(x(t)), F₂(x(t))}` for all `t : ℝ`. -/
theorem limitCycleOrbit_switching_crossings {p : BiochemicalParams} (hp : OscillationRegime p) :
    (∀ k : ℤ,
      limitCycleOrbit p ((k : ℝ) * limitCyclePeriod p) = (poincareFixedPoint p, 1) ∧
      (poincareFixedPoint p, 1) ∈ ODE.filippovCrossingRegion sigmaBoundary (fun _ ↦ switchingNormal)
        (fieldPlus p) (fieldMinus p) ∧
      HasDerivWithinAt (limitCycleOrbit p) (fieldPlus p (poincareFixedPoint p, 1))
        (Set.Iio ((k : ℝ) * limitCyclePeriod p)) ((k : ℝ) * limitCyclePeriod p) ∧
      HasDerivWithinAt (limitCycleOrbit p) (fieldMinus p (poincareFixedPoint p, 1))
        (Set.Ioi ((k : ℝ) * limitCyclePeriod p)) ((k : ℝ) * limitCyclePeriod p)) ∧
    (∀ k : ℤ,
      limitCycleOrbit p ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p) =
        (poincareFixedMid p, 1) ∧
      (poincareFixedMid p, 1) ∈ ODE.filippovCrossingRegion sigmaBoundary (fun _ ↦ switchingNormal)
        (fieldPlus p) (fieldMinus p) ∧
      HasDerivWithinAt (limitCycleOrbit p) (fieldMinus p (poincareFixedMid p, 1))
        (Set.Iio ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p))
        ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p) ∧
      HasDerivWithinAt (limitCycleOrbit p) (fieldPlus p (poincareFixedMid p, 1))
        (Set.Ioi ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p))
        ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p)) ∧
    (∀ t : ℝ,
      HasDerivWithinAt (limitCycleOrbit p)
        (derivWithin (limitCycleOrbit p) (Set.Iio t) t) (Set.Iio t) t ∧
      HasDerivWithinAt (limitCycleOrbit p)
        (derivWithin (limitCycleOrbit p) (Set.Ioi t) t) (Set.Ioi t) t ∧
      derivWithin (limitCycleOrbit p) (Set.Iio t) t ∈
        convexHull ℝ {fieldMinus p (limitCycleOrbit p t), fieldPlus p (limitCycleOrbit p t)} ∧
      derivWithin (limitCycleOrbit p) (Set.Ioi t) t ∈
        convexHull ℝ {fieldMinus p (limitCycleOrbit p t), fieldPlus p (limitCycleOrbit p t)}) := by
  have hNMid : 0 < poincareFixedMid p := (poincareFixedMid_mem_Ioo hp).1
  have hNStar : 0 < poincareFixedPoint p := hNMid.trans (poincareFixedMid_lt_poincareFixedPoint hp)
  have hcross_star : (poincareFixedPoint p, 1) ∈
      ODE.filippovCrossingRegion sigmaBoundary (fun _ ↦ switchingNormal)
        (fieldPlus p) (fieldMinus p) := by
    rw [mem_filippovCrossingRegion_iff, mem_sigmaBoundary_iff, mem_positiveQuadrant_iff,
      switchingFn_apply]
    exact ⟨⟨⟨hNStar.le, zero_le_one⟩, sub_self 1⟩, Or.inr (poincareFixedPoint_mem_Ioo hp).1⟩
  have hcross_mid : (poincareFixedMid p, 1) ∈
      ODE.filippovCrossingRegion sigmaBoundary (fun _ ↦ switchingNormal)
        (fieldPlus p) (fieldMinus p) := by
    rw [mem_filippovCrossingRegion_iff, mem_sigmaBoundary_iff, mem_positiveQuadrant_iff,
      switchingFn_apply]
    exact ⟨⟨⟨hNMid.le, zero_le_one⟩, sub_self 1⟩, Or.inl (poincareFixedMid_mem_Ioo hp).2⟩
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨⟨_, hL, _⟩, ⟨_, hR, _⟩⟩ := limitCycleOrbit_deriv_at_period_mul hp k
    exact ⟨limitCycleOrbit_at_period_mul hp k, hcross_star, hL, hR⟩
  · obtain ⟨⟨_, hL, _⟩, ⟨_, hR, _⟩⟩ := limitCycleOrbit_deriv_at_switching_mid hp k
    exact ⟨limitCycleOrbit_at_switching_mid hp k, hcross_mid, hL, hR⟩
  · have hmemMinus : fieldMinus p (limitCycleOrbit p t) ∈
        convexHull ℝ {fieldMinus p (limitCycleOrbit p t), fieldPlus p (limitCycleOrbit p t)} :=
      subset_convexHull ℝ _ (by simp)
    have hmemPlus : fieldPlus p (limitCycleOrbit p t) ∈
        convexHull ℝ {fieldMinus p (limitCycleOrbit p t), fieldPlus p (limitCycleOrbit p t)} :=
      subset_convexHull ℝ _ (by simp)
    rcases limitCycleOrbit_cases hp t with ⟨k, rfl | hIoo | rfl | hIoo⟩
    · obtain ⟨⟨_, hL, hdL⟩, ⟨_, hR, hdR⟩⟩ := limitCycleOrbit_deriv_at_period_mul hp k
      have hat := limitCycleOrbit_at_period_mul hp k
      rw [← hat] at hL hR hdL hdR
      rw [hdL, hdR]
      exact ⟨hL, hR, hmemPlus, hmemMinus⟩
    · exact hasDerivAt_left_right_convexHull
        (limitCycleOrbit_hasDerivAt_minus hp k hIoo).2.1 hmemMinus
    · obtain ⟨⟨_, hL, hdL⟩, ⟨_, hR, hdR⟩⟩ := limitCycleOrbit_deriv_at_switching_mid hp k
      have hat := limitCycleOrbit_at_switching_mid hp k
      rw [← hat] at hL hR hdL hdR
      rw [hdL, hdR]
      exact ⟨hL, hR, hmemMinus, hmemPlus⟩
    · exact hasDerivAt_left_right_convexHull
        (limitCycleOrbit_hasDerivAt_plus hp k hIoo).2.1 hmemPlus

/-- Filippov convexified set-valued vector field `x ↦ convexHull ℝ {fieldMinus p x, fieldPlus p x}`
associated with the nonsmooth biochemical system. -/
def filippovConvexField (p : BiochemicalParams) (x : ℝ × ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ {fieldMinus p x, fieldPlus p x}

theorem filippovConvexField_def (p : BiochemicalParams) (x : ℝ × ℝ) :
    filippovConvexField p x = convexHull ℝ {fieldMinus p x, fieldPlus p x} := rfl

@[simp, grind =]
theorem filippovConvexField_apply (p : BiochemicalParams) (x : ℝ × ℝ) :
    filippovConvexField p x = convexHull ℝ {fieldMinus p x, fieldPlus p x} := rfl

private lemma limitCycleOrbit_solOn_minus {p : BiochemicalParams} (hp : OscillationRegime p)
    (k : ℕ) :
    ODE.IsNonautDiffInclusionSolOn (fun _ x ↦ filippovConvexField p x)
      ((k : ℝ) * limitCyclePeriod p) ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p)
      (limitCycleOrbit p) := by
  set T : ℝ := limitCyclePeriod p
  set T₁ : ℝ := limitCycleTimeMinus p
  let b : ℝ → ℝ × ℝ := fun s ↦ limitCycleMinusBranch p (s - (k : ℝ) * T)
  let v : ℝ → ℝ × ℝ := fun s ↦ fieldMinus p (b s)
  have hb_deriv : ∀ s : ℝ, HasDerivAt b (v s) s :=
    fun s ↦ limitCycleOrbit_shifted_minus_hasDerivAt hp ((k : ℝ) * T) s
  have hb_cont : Continuous b := continuous_iff_continuousAt.mpr fun s ↦ (hb_deriv s).continuousAt
  have hv_cont : Continuous v := by
    have hfm : fieldMinus p = fun x : ℝ × ℝ ↦ (-x.1, -p.α * (x.1 + 1) * x.2 + p.β) :=
      funext (fieldMinus_apply p)
    change Continuous (fun s ↦ fieldMinus p (b s))
    rw [hfm]
    exact (continuous_fst.neg.prodMk (((continuous_const.mul
      (continuous_fst.add continuous_const)).mul continuous_snd).add continuous_const)).comp hb_cont
  have heq : ∀ s ∈ Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T₁), limitCycleOrbit p s = b s := by
    intro s hs
    simpa [T, T₁, b] using limitCycleOrbit_eq_minus_on_Icc hp (k : ℤ) (by simpa using hs)
  refine ⟨v, hv_cont.intervalIntegrable _ _, fun t ht ↦ ?_, ?_⟩
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (k : ℝ) * T) (b := t)
      (fun s _ ↦ hb_deriv s) (hv_cont.intervalIntegrable _ _)
    have ha : (k : ℝ) * T ∈ Set.Icc ((k : ℝ) * T) ((k : ℝ) * T + T₁) :=
      ⟨le_rfl, (lt_add_of_pos_right _ (limitCycleTimeMinus_pos hp)).le⟩
    rw [heq t ht, heq ((k : ℝ) * T) ha, hftc]
    abel
  · refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht ↦ ?_)
    dsimp only
    have hvt : v t = fieldMinus p (limitCycleOrbit p t) := by dsimp [v]; rw [heq t ht]
    rw [hvt, filippovConvexField_apply]
    exact subset_convexHull ℝ _ (by simp)

private lemma limitCycleOrbit_solOn_plus {p : BiochemicalParams} (hp : OscillationRegime p)
    (k : ℕ) :
    ODE.IsNonautDiffInclusionSolOn (fun _ x ↦ filippovConvexField p x)
      ((k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p)
      (((k + 1 : ℕ) : ℝ) * limitCyclePeriod p) (limitCycleOrbit p) := by
  set T : ℝ := limitCyclePeriod p
  set T₁ : ℝ := limitCycleTimeMinus p
  let b : ℝ → ℝ × ℝ := fun s ↦ limitCyclePlusBranch p (s - ((k : ℝ) * T + T₁))
  let v : ℝ → ℝ × ℝ := fun s ↦ fieldPlus p (b s)
  have hb_deriv : ∀ s : ℝ, HasDerivAt b (v s) s :=
    fun s ↦ limitCycleOrbit_shifted_plus_hasDerivAt hp ((k : ℝ) * T + T₁) s
  have hb_cont : Continuous b := continuous_iff_continuousAt.mpr fun s ↦ (hb_deriv s).continuousAt
  have hv_cont : Continuous v := by
    have hfp : fieldPlus p = fun x : ℝ × ℝ ↦ (-x.1 + p.ζ, -p.α * (x.1 + 1) * x.2 + p.β + p.γ) :=
      funext (fieldPlus_apply p)
    change Continuous (fun s ↦ fieldPlus p (b s))
    rw [hfp]
    exact ((continuous_fst.neg.add continuous_const).prodMk (((((continuous_const.mul
      (continuous_fst.add continuous_const)).mul continuous_snd).add continuous_const).add
      continuous_const))).comp hb_cont
  have heq : ∀ s ∈ Set.Icc ((k : ℝ) * T + T₁) (((k + 1 : ℕ) : ℝ) * T),
      limitCycleOrbit p s = b s := by
    intro s hs
    have hs' : s ∈ Set.Icc (((k : ℤ) : ℝ) * T + T₁) ((((k : ℤ) + 1 : ℤ) : ℝ) * T) := by
      simpa [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one] using hs
    simpa [T, T₁, b, sub_sub] using limitCycleOrbit_eq_plus_on_Icc hp (k : ℤ) hs'
  refine ⟨v, hv_cont.intervalIntegrable _ _, fun t ht ↦ ?_, ?_⟩
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (k : ℝ) * T + T₁) (b := t)
      (fun s _ ↦ hb_deriv s) (hv_cont.intervalIntegrable _ _)
    have ha : (k : ℝ) * T + T₁ ∈ Set.Icc ((k : ℝ) * T + T₁) (((k + 1 : ℕ) : ℝ) * T) := by
      refine ⟨le_rfl, ?_⟩
      rw [Nat.cast_add, Nat.cast_one, show T = T₁ + limitCycleTimePlus p from rfl]
      nlinarith [(limitCycleTimePlus_pos hp).le]
    rw [heq t ht, heq ((k : ℝ) * T + T₁) ha, hftc]
    abel
  · refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht ↦ ?_)
    dsimp only
    have hvt : v t = fieldPlus p (limitCycleOrbit p t) := by dsimp [v]; rw [heq t ht]
    rw [hvt, filippovConvexField_apply]
    exact subset_convexHull ℝ _ (by simp)

private lemma limitCycleOrbit_solOn_period {p : BiochemicalParams} (hp : OscillationRegime p)
    (k : ℕ) :
    ODE.IsNonautDiffInclusionSolOn (fun _ x ↦ filippovConvexField p x)
      ((k : ℝ) * limitCyclePeriod p) (((k + 1 : ℕ) : ℝ) * limitCyclePeriod p)
      (limitCycleOrbit p) := by
  have h1 : (k : ℝ) * limitCyclePeriod p ≤ (k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p :=
    (lt_add_of_pos_right _ (limitCycleTimeMinus_pos hp)).le
  have h2 : (k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p ≤
      ((k + 1 : ℕ) : ℝ) * limitCyclePeriod p := by
    rw [Nat.cast_add, Nat.cast_one,
      show limitCyclePeriod p = limitCycleTimeMinus p + limitCycleTimePlus p from rfl]
    nlinarith [(limitCycleTimePlus_pos hp).le]
  have hc := (limitCycleOrbit_solOn_minus hp k).concat h1 h2 (limitCycleOrbit_solOn_plus hp k) rfl
  rwa [show (fun t ↦ if t ≤ (k : ℝ) * limitCyclePeriod p + limitCycleTimeMinus p then
      limitCycleOrbit p t else limitCycleOrbit p t) = limitCycleOrbit p from
    funext fun _ ↦ ite_self _] at hc

private lemma limitCycleOrbit_solOn_zero_mul {p : BiochemicalParams} (hp : OscillationRegime p) :
    ∀ n : ℕ, ODE.IsNonautDiffInclusionSolOn (fun _ x ↦ filippovConvexField p x)
      0 (((n + 1 : ℕ) : ℝ) * limitCyclePeriod p) (limitCycleOrbit p)
  | 0 => by simpa using limitCycleOrbit_solOn_period hp 0
  | n + 1 => by
      have h0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * limitCyclePeriod p :=
        mul_nonneg (Nat.cast_nonneg _) (limitCyclePeriod_pos hp).le
      have h1 : ((n + 1 : ℕ) : ℝ) * limitCyclePeriod p ≤ ((n + 2 : ℕ) : ℝ) * limitCyclePeriod p :=
        mul_le_mul_of_nonneg_right (by norm_cast; omega) (limitCyclePeriod_pos hp).le
      have hc := (limitCycleOrbit_solOn_zero_mul hp n).concat h0 h1
        (limitCycleOrbit_solOn_period hp (n + 1)) rfl
      rw [show (fun t ↦ if t ≤ ((n + 1 : ℕ) : ℝ) * limitCyclePeriod p then
          limitCycleOrbit p t else limitCycleOrbit p t) = limitCycleOrbit p from
        funext fun _ ↦ ite_self _] at hc
      rwa [show ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) by norm_cast]

/-- `limitCycleOrbit p` is a global forward autonomous Filippov solution
(`ODE.IsAutFilippovSol`) of `filippovConvexField p` from `(poincareFixedPoint p, 1)`. -/
theorem limitCycleOrbit_isAutFilippovSol {p : BiochemicalParams} (hp : OscillationRegime p) :
    ODE.IsAutFilippovSol (filippovConvexField p) (poincareFixedPoint p, 1) (limitCycleOrbit p) := by
  refine ⟨by simpa using limitCycleOrbit_at_period_mul hp 0,
    (limitCycleOrbit_continuous hp).continuousOn, fun T hT ↦ ?_⟩
  have hP : 0 < limitCyclePeriod p := limitCyclePeriod_pos hp
  obtain ⟨n, hn⟩ := exists_nat_gt (T / limitCyclePeriod p)
  have hT_le : T ≤ ((n + 1 : ℕ) : ℝ) * limitCyclePeriod p := by
    have h1 : T < (n : ℝ) * limitCyclePeriod p := (div_lt_iff₀ hP).mp hn
    have h2 : (n : ℝ) * limitCyclePeriod p ≤ ((n + 1 : ℕ) : ℝ) * limitCyclePeriod p :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hP.le
    exact (h1.trans_le h2).le
  exact (limitCycleOrbit_solOn_zero_mul hp n).mono le_rfl hT.le hT_le

/-- `limitCycleOrbit p` solves the global differential inclusion
`ODE.IsDiffInclusionSol (fun x ↦ -filippovConvexField p x)` on `[0, ∞)`. -/
theorem limitCycleOrbit_isDiffInclusionSol {p : BiochemicalParams} (hp : OscillationRegime p) :
    ODE.IsDiffInclusionSol (fun x ↦ -filippovConvexField p x) (limitCycleOrbit p) :=
  (ODE.isAutFilippovSol_iff_isDiffInclusionSol.mp (limitCycleOrbit_isAutFilippovSol hp)).2

/-- Minimality of `limitCyclePeriod p`: no `t ∈ (0, limitCyclePeriod p)` satisfies
`limitCycleOrbit p t = limitCycleOrbit p 0`. -/
theorem limitCycleOrbit_minimalPeriod {p : BiochemicalParams} (hp : OscillationRegime p) :
    ∀ t ∈ Set.Ioo 0 (limitCyclePeriod p), limitCycleOrbit p t ≠ limitCycleOrbit p 0 := by
  intro t ht heq
  have h0 : limitCycleOrbit p 0 = (poincareFixedPoint p, 1) := by
    simpa using limitCycleOrbit_at_period_mul hp 0
  rcases lt_trichotomy t (limitCycleTimeMinus p) with hlt | rfl | hgt
  · have hIoo : t ∈ Set.Ioo ((0 : ℤ) * limitCyclePeriod p)
        ((0 : ℤ) * limitCyclePeriod p + limitCycleTimeMinus p) := by
      simpa using ⟨ht.1, hlt⟩
    have hsig := (limitCycleOrbit_hasDerivAt_minus hp 0 hIoo).1
    have hc : (limitCycleOrbit p t).2 < 1 := sub_neg.mp (mem_sigmaMinus_iff.mp hsig).2
    have hc0 : (limitCycleOrbit p 0).2 = 1 := by rw [h0]
    linarith [congrArg Prod.snd heq]
  · have hmid : limitCycleOrbit p (limitCycleTimeMinus p) = (poincareFixedMid p, 1) := by
      simpa using limitCycleOrbit_at_switching_mid hp 0
    have hn : (limitCycleOrbit p (limitCycleTimeMinus p)).1 = poincareFixedMid p := by rw [hmid]
    have hn0 : (limitCycleOrbit p 0).1 = poincareFixedPoint p := by rw [h0]
    linarith [congrArg Prod.fst heq, poincareFixedMid_lt_poincareFixedPoint hp]
  · have hIoo : t ∈ Set.Ioo ((0 : ℤ) * limitCyclePeriod p + limitCycleTimeMinus p)
        (((0 + 1 : ℤ) : ℝ) * limitCyclePeriod p) := by
      simpa using ⟨hgt, ht.2⟩
    have hsig := (limitCycleOrbit_hasDerivAt_plus hp 0 hIoo).1
    have hc : 1 < (limitCycleOrbit p t).2 := sub_pos.mp (mem_sigmaPlus_iff.mp hsig).2
    have hc0 : (limitCycleOrbit p 0).2 = 1 := by rw [h0]
    linarith [congrArg Prod.snd heq]

/-- Existence of a periodic relaxation-oscillation limit cycle in `OscillationRegime p`:
there exists a continuous `T`-periodic trajectory `γ : ℝ → ℝ × ℝ` with minimal period `T > 0`
and switching time `T₁ ∈ (0, T)` remaining in the open positive quadrant, solving `fieldMinus p`
on `(k * T, k * T + T₁)` inside `sigmaMinus`, solving `fieldPlus p` on `(k * T + T₁, (k + 1) * T)`
inside `sigmaPlus`, crossing `ODE.filippovCrossingRegion` transversally at each switching time,
and realizing both a global autonomous Filippov solution (`ODE.IsAutFilippovSol`) and a
differential-inclusion solution (`ODE.IsDiffInclusionSol`) on `[0, ∞)`. -/
theorem exists_limitCycle_of_oscillationRegime {p : BiochemicalParams}
    (hp : OscillationRegime p) :
    ∃ (γ : ℝ → ℝ × ℝ) (T T₁ : ℝ),
      0 < T₁ ∧ T₁ < T ∧
      Function.Periodic γ T ∧
      (∀ t ∈ Set.Ioo 0 T, γ t ≠ γ 0) ∧
      Continuous γ ∧
      (∀ t : ℝ, 0 < (γ t).1 ∧ 0 < (γ t).2) ∧
      (∀ k : ℤ, ∀ t ∈ Set.Ioo ((k : ℝ) * T) ((k : ℝ) * T + T₁),
        γ t ∈ sigmaMinus ∧ HasDerivAt γ (nonsmoothField p (γ t)) t) ∧
      (∀ k : ℤ, ∀ t ∈ Set.Ioo ((k : ℝ) * T + T₁) (((k + 1 : ℤ) : ℝ) * T),
        γ t ∈ sigmaPlus ∧ HasDerivAt γ (nonsmoothField p (γ t)) t) ∧
      (∀ k : ℤ,
        γ ((k : ℝ) * T) ∈ ODE.filippovCrossingRegion sigmaBoundary (fun _ ↦ switchingNormal)
          (fieldPlus p) (fieldMinus p) ∧
        γ ((k : ℝ) * T + T₁) ∈ ODE.filippovCrossingRegion sigmaBoundary (fun _ ↦ switchingNormal)
          (fieldPlus p) (fieldMinus p)) ∧
      (∀ t : ℝ,
        HasDerivWithinAt γ (derivWithin γ (Set.Iio t) t) (Set.Iio t) t ∧
        HasDerivWithinAt γ (derivWithin γ (Set.Ioi t) t) (Set.Ioi t) t ∧
        derivWithin γ (Set.Iio t) t ∈ filippovConvexField p (γ t) ∧
        derivWithin γ (Set.Ioi t) t ∈ filippovConvexField p (γ t)) ∧
      ODE.IsAutFilippovSol (filippovConvexField p) (γ 0) γ ∧
      ODE.IsDiffInclusionSol (fun x ↦ -filippovConvexField p x) γ := by
  refine ⟨limitCycleOrbit p, limitCyclePeriod p, limitCycleTimeMinus p,
    limitCycleTimeMinus_pos hp, ?_, limitCycleOrbit_periodic p, limitCycleOrbit_minimalPeriod hp,
    limitCycleOrbit_continuous hp, limitCycleOrbit_mem_openQuadrant hp, ?_, ?_, ?_,
    (limitCycleOrbit_switching_crossings hp).2.2, ?_, limitCycleOrbit_isDiffInclusionSol hp⟩
  · rw [limitCyclePeriod_def]
    exact lt_add_of_pos_right _ (limitCycleTimePlus_pos hp)
  · intro k t ht
    obtain ⟨h1, _, h3⟩ := limitCycleOrbit_hasDerivAt_minus hp k ht
    exact ⟨h1, h3⟩
  · intro k t ht
    obtain ⟨h1, _, h3⟩ := limitCycleOrbit_hasDerivAt_plus hp k ht
    exact ⟨h1, h3⟩
  · intro k
    obtain ⟨h1, h2, _, _⟩ := (limitCycleOrbit_switching_crossings hp).1 k
    obtain ⟨h3, h4, _, _⟩ := (limitCycleOrbit_switching_crossings hp).2.1 k
    exact ⟨h1 ▸ h2, h3 ▸ h4⟩
  · have hsol := limitCycleOrbit_isAutFilippovSol hp
    have h0 : limitCycleOrbit p 0 = (poincareFixedPoint p, 1) := by
      simpa using limitCycleOrbit_at_period_mul hp 0
    rwa [h0]

/-- Existence of the periodic relaxation-oscillation limit cycle at the physiological parameter
set `physiologicalParams`. -/
theorem physiologicalParams_limitCycle :
    ∃ (γ : ℝ → ℝ × ℝ) (T T₁ : ℝ),
      0 < T₁ ∧ T₁ < T ∧
      Function.Periodic γ T ∧
      (∀ t ∈ Set.Ioo 0 T, γ t ≠ γ 0) ∧
      Continuous γ ∧
      (∀ t : ℝ, 0 < (γ t).1 ∧ 0 < (γ t).2) ∧
      (∀ k : ℤ, ∀ t ∈ Set.Ioo ((k : ℝ) * T) ((k : ℝ) * T + T₁),
        γ t ∈ sigmaMinus ∧ HasDerivAt γ (nonsmoothField physiologicalParams (γ t)) t) ∧
      (∀ k : ℤ, ∀ t ∈ Set.Ioo ((k : ℝ) * T + T₁) (((k + 1 : ℤ) : ℝ) * T),
        γ t ∈ sigmaPlus ∧ HasDerivAt γ (nonsmoothField physiologicalParams (γ t)) t) ∧
      (∀ k : ℤ,
        γ ((k : ℝ) * T) ∈ ODE.filippovCrossingRegion sigmaBoundary (fun _ ↦ switchingNormal)
          (fieldPlus physiologicalParams) (fieldMinus physiologicalParams) ∧
        γ ((k : ℝ) * T + T₁) ∈ ODE.filippovCrossingRegion sigmaBoundary (fun _ ↦ switchingNormal)
          (fieldPlus physiologicalParams) (fieldMinus physiologicalParams)) ∧
      (∀ t : ℝ,
        HasDerivWithinAt γ (derivWithin γ (Set.Iio t) t) (Set.Iio t) t ∧
        HasDerivWithinAt γ (derivWithin γ (Set.Ioi t) t) (Set.Ioi t) t ∧
        derivWithin γ (Set.Iio t) t ∈ filippovConvexField physiologicalParams (γ t) ∧
        derivWithin γ (Set.Ioi t) t ∈ filippovConvexField physiologicalParams (γ t)) ∧
      ODE.IsAutFilippovSol (filippovConvexField physiologicalParams) (γ 0) γ ∧
      ODE.IsDiffInclusionSol (fun x ↦ -filippovConvexField physiologicalParams x) γ :=
  exists_limitCycle_of_oscillationRegime physiologicalParams_oscillationRegime

end LimitCycle

end Papers.arxiv_2603_00779

end
