module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Dooley, Camden Kilton, Brynley
   Needham, Graham Walther, Todd R. Young, "Population Structures with Positive Feedback and
   Asymmetric Division", arXiv:2608.03604 (v1), https://arxiv.org/abs/2608.03604v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.EnestromSharpness
public import PaperLib.Dynamics.DifferenceEquation.Stability
public import PaperLib.Dynamics.DiscreteStability.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Papers.arxiv_2608_03604.Defs

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Cluster Dynamics, Periodic PCS Extension, Event Cohorts, and Stability Bridges

This module establishes the shared analytical and dynamical-systems framework for
*Population Structures with Positive Feedback and Asymmetric Division* by Gabriel Dooley,
Camden Kilton, Brynley Needham, Graham Walther, and Todd R. Young (`arXiv:2608.03604v1`) under
standard Lean axioms:

1. **Piecewise-smooth calculus**: `lower_growth_of_hasDerivAt_except_finset`,
   `upper_growth_of_hasDerivAt_except_finset`, `affine_eq_of_hasDerivAt_const_except_finset`,
   and `strictMonoOn_Icc_of_hasDerivAt_pos` for continuous functions with finite exceptional
   switching sets.
2. **Cluster ODE and periodic Mode $p:q$ PCS**: `IsClusterODESolutionOn` (`Eq. 3`),
   `HasPositiveClusterSpeed`, `periodicClusterExtend`, `IsModePCSCycle`, and `IsModePCS`
   (`Definition 2.4`), together with `Poincaré` section membership and `fixedClusterShift` /
   `switchingClusterShift` return invariance.
3. **Cohort-grouped event neighborhoods (`Definition 2.7`)**: `CohortEventSpec`,
   `FollowsCohortSpec`, `IsEventClose`, `eventSmallNeighborhood`, and
   `exists_pos_ball_subset_eventSmallNeighborhood`, faithfully permitting synchronized clusters to
   split arbitrarily under perturbation while maintaining strict inter-cohort event ordering.
4. **Polynomial root bounds & Schur stability bridges (`Sections 2.3 & 2.5`)**:
   `anderson_enestrom_kakeya_annulus`, `anderson_enestrom_kakeya_strict_upper`,
   `anderson_enestrom_kakeya_half_open_annulus`, `norm_lt_one_of_enestromUpper_le_one_of_strict`,
   and `isDiscreteLocallyAsymptoticallyStable_of_isJacobianAsymptoticallyStable`.
-/

public section

open Filter Polynomial
open scoped Topology

namespace Papers.arxiv_2608_03604

/-! ### Piecewise-Smooth Calculus Helpers -/

/-- If `f` is continuous on `[a, b]` and has derivative bounded below by `c` on `(a, b) \ E`
for a finite exceptional set `E`, then `c * (t₂ - t₁) ≤ f t₂ - f t₁` for all
`a ≤ t₁ ≤ t₂ ≤ b`. -/
theorem lower_growth_of_hasDerivAt_except_finset {f : ℝ → ℝ} {a b c : ℝ} {E : Finset ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, t ∉ E → ∃ v : ℝ, HasDerivAt f v t ∧ c ≤ v) :
    ∀ ⦃t₁ t₂ : ℝ⦄, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b → c * (t₂ - t₁) ≤ f t₂ - f t₁ := by
  classical
  have hmain : ∀ N : ℕ, ∀ t₁ t₂ : ℝ,
      a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b →
      (E.filter fun x ↦ t₁ < x ∧ x < t₂).card = N →
      c * (t₂ - t₁) ≤ f t₂ - f t₁ := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro t₁ t₂ ha₁ h₁₂ hb₂ hcard
      rcases eq_or_lt_of_le h₁₂ with rfl | hlt
      · simp
      · set S : Finset ℝ := E.filter fun x ↦ t₁ < x ∧ x < t₂
        by_cases hS : S.Nonempty
        · set m : ℝ := S.min' hS
          have hmS : m ∈ S := Finset.min'_mem S hS
          have hmE : m ∈ E := (Finset.mem_filter.mp hmS).1
          have hm₁ : t₁ < m := (Finset.mem_filter.mp hmS).2.1
          have hm₂ : m < t₂ := (Finset.mem_filter.mp hmS).2.2
          have hS₁ : (E.filter fun x ↦ t₁ < x ∧ x < m) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro x hx hxm
            have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hx, hxm.1, hxm.2.trans hm₂⟩
            exact (Finset.min'_le S x hxS).not_gt hxm.2
          have hS₂_ssub : (E.filter fun x ↦ m < x ∧ x < t₂) ⊂ S := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
            · rcases Finset.mem_filter.mp hx with ⟨hxE, hxm, hxt₂⟩
              exact Finset.mem_filter.mpr ⟨hxE, hm₁.trans hxm, hxt₂⟩
            · have hm_mem : m ∈ E.filter fun x ↦ m < x ∧ x < t₂ := heq ▸ hmS
              exact (Finset.mem_filter.mp hm_mem).2.1.false
          have hcard₁ : (E.filter fun x ↦ t₁ < x ∧ x < m).card = 0 := by simp [hS₁]
          have hlt₂ : (E.filter fun x ↦ m < x ∧ x < t₂).card < N := by
            rw [← hcard]; exact Finset.card_lt_card hS₂_ssub
          have h1 := ih 0 (by omega) t₁ m ha₁ hm₁.le (hm₂.le.trans hb₂) hcard₁
          have h2 := ih _ hlt₂ m t₂ (ha₁.trans hm₁.le) hm₂.le hb₂ rfl
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hS
          have hfderiv : ∀ x ∈ Set.Ioo t₁ t₂, ∃ v : ℝ, HasDerivAt f v x ∧ c ≤ v := by
            intro x hx
            have hxab : x ∈ Set.Ioo a b := ⟨lt_of_le_of_lt ha₁ hx.1, lt_of_lt_of_le hx.2 hb₂⟩
            refine hderiv x hxab fun hxE ↦ ?_
            have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hxE, hx.1, hx.2⟩
            rw [hS] at hxS
            exact Finset.notMem_empty x hxS
          choose g hg using fun x : {x // x ∈ Set.Ioo t₁ t₂} ↦ hfderiv x.1 x.2
          let derivFn : ℝ → ℝ := fun x ↦ if hx : x ∈ Set.Ioo t₁ t₂ then g ⟨x, hx⟩ else 0
          have hcont_sub : ContinuousOn f (Set.Icc t₁ t₂) :=
            hcont.mono (Set.Icc_subset_Icc ha₁ hb₂)
          have hderiv_sub : ∀ x ∈ Set.Ioo t₁ t₂, HasDerivAt f (derivFn x) x := by
            intro x hx
            dsimp [derivFn]
            split_ifs
            exact (hg ⟨x, hx⟩).1
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f derivFn hlt hcont_sub hderiv_sub
          have hge : c ≤ derivFn ξ := by
            dsimp [derivFn]
            split_ifs
            exact (hg ⟨ξ, hξ⟩).2
          have hpos : 0 < t₂ - t₁ := sub_pos.mpr hlt
          rw [eq_div_iff hpos.ne'] at hslope
          nlinarith
  exact fun t₁ t₂ ha₁ h₁₂ hb₂ ↦ hmain _ t₁ t₂ ha₁ h₁₂ hb₂ rfl

/-- If `f` is continuous on `[a, b]` and has derivative bounded above by `C` on `(a, b) \ E`
for a finite exceptional set `E`, then `f t₂ - f t₁ ≤ C * (t₂ - t₁)` for all
`a ≤ t₁ ≤ t₂ ≤ b`. -/
theorem upper_growth_of_hasDerivAt_except_finset {f : ℝ → ℝ} {a b C : ℝ} {E : Finset ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, t ∉ E → ∃ v : ℝ, HasDerivAt f v t ∧ v ≤ C) :
    ∀ ⦃t₁ t₂ : ℝ⦄, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b → f t₂ - f t₁ ≤ C * (t₂ - t₁) := by
  have hneg := lower_growth_of_hasDerivAt_except_finset (f := fun t ↦ -f t) (c := -C) (E := E)
    hcont.neg fun t ht htE ↦ by
      obtain ⟨v, hv, hvC⟩ := hderiv t ht htE
      exact ⟨-v, hv.neg, neg_le_neg hvC⟩
  intro t₁ t₂ ha₁ h₁₂ hb₂
  have := hneg ha₁ h₁₂ hb₂
  linarith

/-- If `f` is continuous on `[a, b]` and has constant derivative `c` on `(a, b) \ E` for a
finite exceptional set `E`, then `f t₂ - f t₁ = c * (t₂ - t₁)` for all `a ≤ t₁ ≤ t₂ ≤ b`. -/
theorem affine_eq_of_hasDerivAt_const_except_finset {f : ℝ → ℝ} {a b c : ℝ} {E : Finset ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, t ∉ E → HasDerivAt f c t) :
    ∀ ⦃t₁ t₂ : ℝ⦄, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b → f t₂ - f t₁ = c * (t₂ - t₁) := by
  intro t₁ t₂ ha₁ h₁₂ hb₂
  have hlo := lower_growth_of_hasDerivAt_except_finset hcont
    (fun t ht htE ↦ ⟨c, hderiv t ht htE, le_rfl⟩) ha₁ h₁₂ hb₂
  have hhi := upper_growth_of_hasDerivAt_except_finset hcont
    (fun t ht htE ↦ ⟨c, hderiv t ht htE, le_rfl⟩) ha₁ h₁₂ hb₂
  linarith

/-- If `f` is continuous on `[a, b]` and has derivative everywhere on `(a, b)` equal to `c`, then
`f t = f a + c * (t - a)` for all `t ∈ [a, b]`. -/
theorem eq_add_mul_sub_of_continuousOn_of_hasDerivAt_Ioo {f : ℝ → ℝ} {a b c : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt f c t) :
    ∀ t ∈ Set.Icc a b, f t = f a + c * (t - a) := by
  intro t ht
  have heq := affine_eq_of_hasDerivAt_const_except_finset hcont (E := ∅)
    (fun s hs _ ↦ hderiv s hs) le_rfl ht.1 ht.2
  linarith

/-- If `f` is continuous on `[a, b]` and has derivative bounded below by `cmin > 0` outside a
finite exceptional set `E`, then `f` is strictly increasing on `[a, b]`. -/
theorem strictMonoOn_Icc_of_hasDerivAt_pos {f : ℝ → ℝ} {a b cmin : ℝ} {E : Finset ℝ}
    (hc : 0 < cmin) (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, t ∉ E → ∃ v : ℝ, HasDerivAt f v t ∧ cmin ≤ v) :
    StrictMonoOn f (Set.Icc a b) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hgrow := lower_growth_of_hasDerivAt_except_finset hcont hderiv ht₁.1 hlt.le ht₂.2
  have hpos : 0 < cmin * (t₂ - t₁) := mul_pos hc (sub_pos.mpr hlt)
  linarith

/-! ### Cluster ODE Solutions and Positive Velocity -/

/-- Piecewise-smooth solution predicate for the $(p, q)$ cluster ODE (`Eq. 3`) on `[a, b]`:
every daughter and mother cluster phase is continuous on `[a, b]` and satisfies
`clusterPointVelocity` on `(a, b)` outside a finite set `E` of threshold-crossing times. -/
@[expose] def IsClusterODESolutionOn (P : RegionParams) (ρ : ℝ → ℝ) {p q : ℕ}
    (X : ℝ → ClusterState p q) (a b : ℝ) : Prop :=
  (∀ i : Fin q, ContinuousOn (fun t ↦ (X t).daughter i) (Set.Icc a b)) ∧
  (∀ j : Fin p, ContinuousOn (fun t ↦ (X t).mother j) (Set.Icc a b)) ∧
  ∃ E : Finset ℝ, ∀ t ∈ Set.Ioo a b, t ∉ E →
    (∀ i : Fin q, HasDerivAt (fun s ↦ (X s).daughter i)
      (clusterPointVelocity P ρ (X t) ((X t).daughter i)) t) ∧
    (∀ j : Fin p, HasDerivAt (fun s ↦ (X s).mother j)
      (clusterPointVelocity P ρ (X t) ((X t).mother j)) t)

/-- Definitional unfolding of `IsClusterODESolutionOn`. -/
theorem isClusterODESolutionOn_def (P : RegionParams) (ρ : ℝ → ℝ) {p q : ℕ}
    (X : ℝ → ClusterState p q) (a b : ℝ) :
    IsClusterODESolutionOn P ρ X a b =
      ((∀ i : Fin q, ContinuousOn (fun t ↦ (X t).daughter i) (Set.Icc a b)) ∧
        (∀ j : Fin p, ContinuousOn (fun t ↦ (X t).mother j) (Set.Icc a b)) ∧
        ∃ E : Finset ℝ, ∀ t ∈ Set.Ioo a b, t ∉ E →
          (∀ i : Fin q, HasDerivAt (fun s ↦ (X s).daughter i)
            (clusterPointVelocity P ρ (X t) ((X t).daughter i)) t) ∧
          (∀ j : Fin p, HasDerivAt (fun s ↦ (X s).mother j)
            (clusterPointVelocity P ρ (X t) ((X t).mother j)) t)) :=
  rfl

/-- Characterization of `IsClusterODESolutionOn`. -/
@[grind =]
theorem isClusterODESolutionOn_iff (P : RegionParams) (ρ : ℝ → ℝ) {p q : ℕ}
    (X : ℝ → ClusterState p q) (a b : ℝ) :
    IsClusterODESolutionOn P ρ X a b ↔
      (∀ i : Fin q, ContinuousOn (fun t ↦ (X t).daughter i) (Set.Icc a b)) ∧
      (∀ j : Fin p, ContinuousOn (fun t ↦ (X t).mother j) (Set.Icc a b)) ∧
      ∃ E : Finset ℝ, ∀ t ∈ Set.Ioo a b, t ∉ E →
        (∀ i : Fin q, HasDerivAt (fun s ↦ (X s).daughter i)
          (clusterPointVelocity P ρ (X t) ((X t).daughter i)) t) ∧
        (∀ j : Fin p, HasDerivAt (fun s ↦ (X s).mother j)
          (clusterPointVelocity P ρ (X t) ((X t).mother j)) t) :=
  Iff.rfl

/-- Standing positive-velocity condition for the $(p, q)$ cluster model: at every attainable
signaling fraction $I = k / (p + q)$ ($0 \le k \le p + q$), the responsive-region velocity
$1 + \rho(k / (p + q))$ is strictly positive. -/
@[expose] def HasPositiveClusterSpeed (ρ : ℝ → ℝ) (p q : ℕ) : Prop :=
  ∀ k : ℕ, k ≤ p + q → 0 < 1 + ρ ((k : ℝ) / ((p + q : ℕ) : ℝ))

/-- Definitional unfolding of `HasPositiveClusterSpeed`. -/
theorem hasPositiveClusterSpeed_def (ρ : ℝ → ℝ) (p q : ℕ) :
    HasPositiveClusterSpeed ρ p q =
      (∀ k : ℕ, k ≤ p + q → 0 < 1 + ρ ((k : ℝ) / ((p + q : ℕ) : ℝ))) :=
  rfl

/-- Characterization of `HasPositiveClusterSpeed`. -/
@[grind =]
theorem hasPositiveClusterSpeed_iff (ρ : ℝ → ℝ) (p q : ℕ) :
    HasPositiveClusterSpeed ρ p q ↔
      ∀ k : ℕ, k ≤ p + q → 0 < 1 + ρ ((k : ℝ) / ((p + q : ℕ) : ℝ)) :=
  Iff.rfl

/-- Every positive feedback function satisfies `HasPositiveClusterSpeed` for all $(p, q)$. -/
theorem IsPositiveFeedback.hasPositiveClusterSpeed {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ)
    (p q : ℕ) : HasPositiveClusterSpeed ρ p q := fun k _ ↦ by
  linarith [hρ.one_le_one_add_of_nonneg
    (show 0 ≤ (k : ℝ) / ((p + q : ℕ) : ℝ) by positivity)]

/-- Any feedback function bounded strictly below by $-1$ on $[0, 1]$ satisfies
`HasPositiveClusterSpeed` for all $(p, q)$. -/
theorem hasPositiveClusterSpeed_of_gt_neg_one {ρ : ℝ → ℝ}
    (hρ : ∀ I ∈ Set.Icc (0 : ℝ) 1, -1 < ρ I) (p q : ℕ) :
    HasPositiveClusterSpeed ρ p q := by
  intro k hk
  have hmem : (k : ℝ) / ((p + q : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rcases Nat.eq_zero_or_pos (p + q) with hpq0 | hpq_pos
    · simp [hpq0]
    · rw [div_le_one (Nat.cast_pos.mpr hpq_pos)]
      exact Nat.cast_le.mpr hk
  linarith [hρ _ hmem]

/-- Under `HasPositiveClusterSpeed`, there is a uniform positive lower bound `cmin > 0` for
`clusterPointVelocity P ρ X pos` over all cluster states `X` and all positions `pos`. -/
theorem exists_pos_lower_bound_clusterPointVelocity (P : RegionParams) {ρ : ℝ → ℝ}
    {p q : ℕ} (hspeed : HasPositiveClusterSpeed ρ p q) :
    ∃ cmin : ℝ, 0 < cmin ∧ ∀ (X : ClusterState p q) (pos : ℝ),
      cmin ≤ clusterPointVelocity P ρ X pos := by
  classical
  let speeds : Finset ℝ :=
    insert (1 : ℝ) ((Finset.range (p + q + 1)).image fun k : ℕ ↦
      1 + ρ ((k : ℝ) / ((p + q : ℕ) : ℝ)))
  have hne : speeds.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨speeds.min' hne, ?_, fun X pos ↦ ?_⟩
  · rw [Finset.lt_min'_iff]
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv_img
    · exact zero_lt_one
    · rcases Finset.mem_image.mp hv_img with ⟨k, hk, rfl⟩
      exact hspeed k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  · rw [clusterPointVelocity_def]
    split_ifs
    · apply Finset.min'_le speeds
      apply Finset.mem_insert_of_mem
      rw [clusterSignalingFraction_def]
      set m : ℕ :=
        (Finset.univ.filter fun i : Fin q ↦ X.daughter i ∈ P.signalingRegion).card +
          (Finset.univ.filter fun j : Fin p ↦ X.mother j ∈ P.signalingRegion).card
      have hm_le : m ≤ p + q := by
        have hd : (Finset.univ.filter fun i : Fin q ↦ X.daughter i ∈ P.signalingRegion).card ≤
            q := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin q)
        have hm' : (Finset.univ.filter fun j : Fin p ↦ X.mother j ∈ P.signalingRegion).card ≤
            p := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin p)
        omega
      exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le), by
        push_cast; ring⟩
    · exact Finset.min'_le speeds 1 (Finset.mem_insert_self _ _)

/-- Under `HasPositiveClusterSpeed`, every coordinate of an `IsClusterODESolutionOn` is
strictly increasing on `[a, b]`. -/
theorem strictMonoOn_of_clusterODESolution {P : RegionParams} {ρ : ℝ → ℝ} {p q : ℕ}
    {X : ℝ → ClusterState p q} {a b : ℝ} (hspeed : HasPositiveClusterSpeed ρ p q)
    (hODE : IsClusterODESolutionOn P ρ X a b) :
    (∀ i : Fin q, StrictMonoOn (fun t ↦ (X t).daughter i) (Set.Icc a b)) ∧
    (∀ j : Fin p, StrictMonoOn (fun t ↦ (X t).mother j) (Set.Icc a b)) := by
  obtain ⟨cmin, hcmin_pos, hcmin_le⟩ :=
    exists_pos_lower_bound_clusterPointVelocity P hspeed
  rcases hODE with ⟨hcontD, hcontM, E, hderiv⟩
  refine ⟨fun i ↦ strictMonoOn_Icc_of_hasDerivAt_pos hcmin_pos (hcontD i) (E := E)
      fun t ht htE ↦ ?_,
    fun j ↦ strictMonoOn_Icc_of_hasDerivAt_pos hcmin_pos (hcontM j) (E := E)
      fun t ht htE ↦ ?_⟩
  · exact ⟨_, (hderiv t ht htE).1 i, hcmin_le _ _⟩
  · exact ⟨_, (hderiv t ht htE).2 j, hcmin_le _ _⟩

/-! ### Periodic Cluster Extension and Mode $p:q$ PCS -/

/-- Periodic `τ`-extension of a one-cycle trajectory `X_cycle : ℝ → ClusterState p q` across
all real times via `toIcoMod hτ 0 t ∈ [0, τ)`. -/
@[expose] noncomputable def periodicClusterExtend (τ : ℝ) (hτ : 0 < τ) {p q : ℕ}
    (X_cycle : ℝ → ClusterState p q) (t : ℝ) : ClusterState p q :=
  X_cycle (toIcoMod hτ 0 t)

/-- Definitional evaluation of `periodicClusterExtend`. -/
theorem periodicClusterExtend_apply (τ : ℝ) (hτ : 0 < τ) {p q : ℕ}
    (X_cycle : ℝ → ClusterState p q) (t : ℝ) :
    periodicClusterExtend τ hτ X_cycle t = X_cycle (toIcoMod hτ 0 t) := rfl

@[simp]
theorem periodicClusterExtend_eq_self {τ : ℝ} (hτ : 0 < τ) {p q : ℕ}
    (X_cycle : ℝ → ClusterState p q) {t : ℝ} (ht : t ∈ Set.Ico 0 τ) :
    periodicClusterExtend τ hτ X_cycle t = X_cycle t := by
  unfold periodicClusterExtend
  rw [(toIcoMod_eq_self (hp := hτ)).mpr (by simpa [zero_add] using ht)]

@[simp]
theorem periodicClusterExtend_add_period (τ : ℝ) (hτ : 0 < τ) {p q : ℕ}
    (X_cycle : ℝ → ClusterState p q) (t : ℝ) :
    periodicClusterExtend τ hτ X_cycle (t + τ) = periodicClusterExtend τ hτ X_cycle t := by
  unfold periodicClusterExtend
  rw [toIcoMod_add_right]

/-- A trajectory `X` paired with a fundamental period `τ > 0` and continuous cycle segment
`X_cycle` on `[0, τ]` forms a mode $p:q$ Perfectly Clustered Solution (`Definition 2.4` and
`Eq. 3`): `1 ≤ p ≤ q`, `g ∈ [0, 1)`, cluster synchronization
$M_j(t) = D_{q-p+j}(t)$ for all $t \ge 0$ and on `[0, τ]`, Poincaré section initial conditions
$D_1(0) = 0, M_1(0) = g$ with strictly ordered initial phases in $[0, 1)$, `τ`-periodicity
$X(t + \tau) = X(t)$ for all $t \ge 0$, ODE satisfaction of `X_cycle` on `[0, τ]`, and exact
cluster return shift relations at `τ`. -/
@[expose] def IsModePCSCycle (P : RegionParams) (ρ : ℝ → ℝ) (p q : ℕ) (g τ : ℝ)
    (X X_cycle : ℝ → ClusterState p q) : Prop :=
  1 ≤ p ∧
  p ≤ q ∧
  g ∈ Set.Ico (0 : ℝ) 1 ∧
  0 < τ ∧
  (∀ t : ℝ, 0 ≤ t → X (t + τ) = X t) ∧
  (∀ t ∈ Set.Ico (0 : ℝ) τ, X_cycle t = X t) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ (j : Fin p) (hj : q - p + j.val < q),
    (X t).mother j = (X t).daughter ⟨q - p + j.val, hj⟩) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) τ, ∀ (j : Fin p) (hj : q - p + j.val < q),
    (X_cycle t).mother j = (X_cycle t).daughter ⟨q - p + j.val, hj⟩) ∧
  (∀ hq : 0 < q, (X 0).daughter ⟨0, hq⟩ = 0) ∧
  (∀ hp₀ : 0 < p, (X 0).mother ⟨0, hp₀⟩ = g) ∧
  StrictMono (X 0).daughter ∧
  (∀ i : Fin q, (X 0).daughter i ∈ Set.Ico (0 : ℝ) 1) ∧
  (∀ j : Fin p, (X 0).mother j ∈ Set.Ico g 1) ∧
  IsClusterODESolutionOn P ρ X_cycle 0 τ ∧
  (∀ (k : ℕ) (hk : k + 1 < q),
    (X_cycle τ).daughter ⟨k, by omega⟩ = (X 0).daughter ⟨k + 1, hk⟩) ∧
  (∀ _ : p < q, (X_cycle τ).daughter ⟨q - p - 1, by omega⟩ = g) ∧
  (∀ hq : 0 < q, (X_cycle τ).daughter ⟨q - 1, by omega⟩ = 1) ∧
  (∀ _ : 0 < p, (X_cycle τ).mother ⟨p - 1, by omega⟩ = 1)

/-- A trajectory `X : ℝ → ClusterState p q` is a mode $p:q$ Perfectly Clustered Solution (PCS)
with mother reset phase `g` if there exist a fundamental period `τ > 0` and a continuous
one-cycle cluster ODE solution `X_cycle` on `[0, τ]` satisfying `IsModePCSCycle`. -/
@[expose] def IsModePCS (P : RegionParams) (ρ : ℝ → ℝ) (p q : ℕ) (g : ℝ)
    (X : ℝ → ClusterState p q) : Prop :=
  ∃ τ : ℝ, ∃ X_cycle : ℝ → ClusterState p q, IsModePCSCycle P ρ p q g τ X X_cycle

/-- Helper constructing `IsModePCSCycle` and `IsModePCS` from a one-cycle `X_cycle` extended
via `periodicClusterExtend`. -/
theorem isModePCSCycle_periodicClusterExtend {P : RegionParams} {ρ : ℝ → ℝ} {p q : ℕ}
    {g τ : ℝ} (hτ : 0 < τ) {X_cycle : ℝ → ClusterState p q}
    (hp : 1 ≤ p) (hpq : p ≤ q) (hg : g ∈ Set.Ico (0 : ℝ) 1)
    (hsync : ∀ t ∈ Set.Icc (0 : ℝ) τ, ∀ (j : Fin p) (hj : q - p + j.val < q),
      (X_cycle t).mother j = (X_cycle t).daughter ⟨q - p + j.val, hj⟩)
    (hd0 : ∀ hq : 0 < q, (X_cycle 0).daughter ⟨0, hq⟩ = 0)
    (hm0 : ∀ hp₀ : 0 < p, (X_cycle 0).mother ⟨0, hp₀⟩ = g)
    (hstrict : StrictMono (X_cycle 0).daughter)
    (hdIco : ∀ i : Fin q, (X_cycle 0).daughter i ∈ Set.Ico (0 : ℝ) 1)
    (hmIco : ∀ j : Fin p, (X_cycle 0).mother j ∈ Set.Ico g 1)
    (hODE : IsClusterODESolutionOn P ρ X_cycle 0 τ)
    (hshift_d : ∀ (k : ℕ) (hk : k + 1 < q),
      (X_cycle τ).daughter ⟨k, by omega⟩ = (X_cycle 0).daughter ⟨k + 1, hk⟩)
    (hshift_g : ∀ _ : p < q, (X_cycle τ).daughter ⟨q - p - 1, by omega⟩ = g)
    (hlast_d : ∀ hq : 0 < q, (X_cycle τ).daughter ⟨q - 1, by omega⟩ = 1)
    (hlast_m : ∀ _ : 0 < p, (X_cycle τ).mother ⟨p - 1, by omega⟩ = 1) :
    IsModePCSCycle P ρ p q g τ (periodicClusterExtend τ hτ X_cycle) X_cycle := by
  have h0_mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) τ := ⟨le_rfl, hτ⟩
  have hX0 : periodicClusterExtend τ hτ X_cycle 0 = X_cycle 0 :=
    periodicClusterExtend_eq_self hτ X_cycle h0_mem
  refine ⟨hp, hpq, hg, hτ, fun t _ ↦ periodicClusterExtend_add_period τ hτ X_cycle t,
    fun t ht ↦ (periodicClusterExtend_eq_self hτ X_cycle ht).symm, ?_, hsync, ?_, ?_, ?_, ?_, ?_,
    hODE, ?_, ?_, hlast_d, hlast_m⟩
  · intro t _ j hj
    have hmem : toIcoMod hτ 0 t ∈ Set.Icc (0 : ℝ) τ := by
      have hm := toIcoMod_mem_Ico hτ 0 t
      rw [zero_add] at hm
      exact ⟨hm.1, hm.2.le⟩
    exact hsync (toIcoMod hτ 0 t) hmem j hj
  · simpa [hX0] using hd0
  · simpa [hX0] using hm0
  · simpa [hX0] using hstrict
  · simpa [hX0] using hdIco
  · simpa [hX0] using hmIco
  · intro k hk
    simpa [hX0] using hshift_d k hk
  · intro hpq_lt
    simpa [hX0] using hshift_g hpq_lt

namespace IsModePCSCycle

variable {P : RegionParams} {ρ : ℝ → ℝ} {p q : ℕ} {g τ : ℝ} {X X_cycle : ℝ → ClusterState p q}

/-- Every `IsModePCSCycle` yields `IsModePCS`. -/
theorem isModePCS (h : IsModePCSCycle P ρ p q g τ X X_cycle) :
    IsModePCS P ρ p q g X :=
  ⟨τ, X_cycle, h⟩

/-- The initial state `X 0` coincides with `X_cycle 0`. -/
theorem cycle_zero (h : IsModePCSCycle P ρ p q g τ X X_cycle) : X_cycle 0 = X 0 :=
  h.2.2.2.2.2.1 0 ⟨le_rfl, h.2.2.2.1⟩

/-- Mother clusters shift cleanly across `τ`: `(X_cycle τ).mother j = (X 0).mother (j + 1)`. -/
theorem mother_shift_eq (h : IsModePCSCycle P ρ p q g τ X X_cycle) (j : ℕ)
    (hj : j + 1 < p) :
    (X_cycle τ).mother ⟨j, by omega⟩ = (X 0).mother ⟨j + 1, hj⟩ := by
  have hp : 1 ≤ p := h.1
  have hpq : p ≤ q := h.2.1
  have hsync_τ := h.2.2.2.2.2.2.2.1 τ ⟨h.2.2.2.1.le, le_rfl⟩ ⟨j, by omega⟩ (by omega)
  have hsync_0 := h.2.2.2.2.2.2.1 0 le_rfl ⟨j + 1, hj⟩ (by omega)
  have hshift := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (q - p + j) (by omega)
  have hidx1 : (⟨q - p + j + 1, by omega⟩ : Fin q) = ⟨q - p + (j + 1), by omega⟩ := by
    ext; simp; omega
  rw [hsync_τ, hshift, hidx1, ← hsync_0]

/-- Applying `fixedClusterShift g` to `X_cycle τ` returns exactly to `X 0`. -/
theorem fixedClusterShift_eq_zero (h : IsModePCSCycle P ρ p q g τ X X_cycle) :
    fixedClusterShift g (X_cycle τ) = X 0 := by
  have hp : 1 ≤ p := h.1
  have hpq : p ≤ q := h.2.1
  have hq : 0 < q := by omega
  ext i
  · by_cases h0 : i.val = 0
    · have hd := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hq
      have hid : i = ⟨0, hq⟩ := Fin.ext h0
      rw [hid, fixedClusterShift_daughter_zero_of_eq_one g hq (X_cycle τ) hd,
        h.2.2.2.2.2.2.2.2.1 hq]
    · have hi_lt := i.isLt
      have hi1 : (i.val - 1) + 1 < q := by omega
      have hshift := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (i.val - 1) hi1
      have hid : (⟨i.val - 1 + 1, hi1⟩ : Fin q) = i := by ext; simp; omega
      rw [fixedClusterShift_daughter_of_ne_zero g (X_cycle τ) h0, ← hid]
      exact hshift
  · by_cases h0 : i.val = 0
    · have hid : i = ⟨0, hp⟩ := Fin.ext h0
      rw [hid, fixedClusterShift_mother_zero g hp (X_cycle τ), h.2.2.2.2.2.2.2.2.2.1 hp]
    · have hi_lt := i.isLt
      have hj1 : (i.val - 1) + 1 < p := by omega
      have hid : (⟨i.val - 1 + 1, hj1⟩ : Fin p) = i := by ext; simp; omega
      rw [fixedClusterShift_mother_of_ne_zero g (X_cycle τ) h0, ← hid]
      exact h.mother_shift_eq (i.val - 1) hj1

/-- Applying `switchingClusterShift g` to `X_cycle τ` returns exactly to `X 0`. -/
theorem switchingClusterShift_eq_zero (h : IsModePCSCycle P ρ p q g τ X X_cycle) :
    switchingClusterShift g (X_cycle τ) = X 0 := by
  have hp : 1 ≤ p := h.1
  have hpq : p ≤ q := h.2.1
  have hq : 0 < q := by omega
  ext i
  · by_cases h0 : i.val = 0
    · have hm := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hp
      have hid : i = ⟨0, hq⟩ := Fin.ext h0
      rw [hid, switchingClusterShift_daughter_zero_of_eq_one g hp hq (X_cycle τ) hm,
        h.2.2.2.2.2.2.2.2.1 hq]
    · have hi_lt := i.isLt
      have hi1 : (i.val - 1) + 1 < q := by omega
      have hshift := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (i.val - 1) hi1
      have hid : (⟨i.val - 1 + 1, hi1⟩ : Fin q) = i := by ext; simp; omega
      rw [switchingClusterShift_daughter_of_ne_zero g (X_cycle τ) h0, ← hid]
      exact hshift
  · by_cases h0 : i.val = 0
    · have hid : i = ⟨0, hp⟩ := Fin.ext h0
      rw [hid, switchingClusterShift_mother_zero g hp (X_cycle τ), h.2.2.2.2.2.2.2.2.2.1 hp]
    · have hi_lt := i.isLt
      have hj1 : (i.val - 1) + 1 < p := by omega
      have hid : (⟨i.val - 1 + 1, hj1⟩ : Fin p) = i := by ext; simp; omega
      rw [switchingClusterShift_mother_of_ne_zero g (X_cycle τ) h0, ← hid]
      exact h.mother_shift_eq (i.val - 1) hj1

end IsModePCSCycle

namespace IsModePCS

/-- For any `IsModePCS`, the initial configuration `X 0` lies on the Poincaré section
`Σ = {M₁ = g}`. -/
theorem mem_poincareSection_zero {P : RegionParams} {ρ : ℝ → ℝ} {p q : ℕ} {g : ℝ}
    {X : ℝ → ClusterState p q} (h : IsModePCS P ρ p q g X) :
    X 0 ∈ poincareSection (by obtain ⟨_, _, hcyc⟩ := h; exact hcyc.1) g := by
  obtain ⟨_, _, hcyc⟩ := h
  exact hcyc.2.2.2.2.2.2.2.2.2.1 hcyc.1

/-- When `p = q`, the mother reset position of a mode $p:q$ PCS satisfies `g = 0`. -/
theorem g_eq_zero_of_eq {P : RegionParams} {ρ : ℝ → ℝ} {p q : ℕ} {g : ℝ}
    {X : ℝ → ClusterState p q} (h : IsModePCS P ρ p q g X) (heq : p = q) : g = 0 := by
  obtain ⟨_, _, hcyc⟩ := h
  subst heq
  have hp : 0 < p := hcyc.1
  have hsync := hcyc.2.2.2.2.2.2.1 0 le_rfl ⟨0, hp⟩ (by omega)
  have hm0 := hcyc.2.2.2.2.2.2.2.2.2.1 hp
  have hd0 := hcyc.2.2.2.2.2.2.2.2.1 hp
  have hid : (⟨p - p + 0, by omega⟩ : Fin p) = ⟨0, hp⟩ := by ext; simp
  linarith [hm0, hd0, hid ▸ hsync]

/-- When `p < q`, the mother reset position of a mode $p:q$ PCS satisfies `0 < g`. -/
theorem g_pos_of_lt {P : RegionParams} {ρ : ℝ → ℝ} {p q : ℕ} {g : ℝ}
    {X : ℝ → ClusterState p q} (h : IsModePCS P ρ p q g X) (hlt : p < q) : 0 < g := by
  obtain ⟨_, _, hcyc⟩ := h
  have hp : 0 < p := hcyc.1
  have hq : 0 < q := by omega
  have hsync := hcyc.2.2.2.2.2.2.1 0 le_rfl ⟨0, hp⟩ (by omega)
  have hm0 := hcyc.2.2.2.2.2.2.2.2.2.1 hp
  have hd0 := hcyc.2.2.2.2.2.2.2.2.1 hq
  have hstrict := hcyc.2.2.2.2.2.2.2.2.2.2.1
  have hlt_idx : (⟨0, hq⟩ : Fin q) < ⟨q - p + 0, by omega⟩ := by
    simp only [Fin.lt_def]; omega
  linarith [hstrict hlt_idx, hm0, hd0, hsync]

end IsModePCS

/-! ### Cohort-Grouped Event Neighborhoods (`Definition 2.7`) -/

/-- Reference cohort-grouped event specification on `(ε₀, T + ε₁)` for a clustered reference
solution: `K` strictly ordered reference event times `tRef : Fin K → ℝ`, threshold labels
`ev : Fin K → ClusterEvent`, and nonempty daughter/mother cohorts `dCohort r`, `mCohort r` of
clusters crossing `(ev r).threshold P` simultaneously in the reference trajectory. -/
structure CohortEventSpec (P : RegionParams) (p q K : ℕ) (ε₀ ε₁ T : ℝ) where
  /-- Strictly increasing reference event times in `(ε₀, T + ε₁)`. -/
  tRef : Fin K → ℝ
  /-- Membership of all reference event times in `(ε₀, T + ε₁)`. -/
  tRef_mem : ∀ r : Fin K, tRef r ∈ Set.Ioo ε₀ (T + ε₁)
  /-- Strict temporal ordering of the reference cohorts. -/
  tRef_strictMono : StrictMono tRef
  /-- Threshold event label occurring at cohort `r`. -/
  ev : Fin K → ClusterEvent
  /-- Daughter clusters belonging to cohort `r`. -/
  dCohort : Fin K → Finset (Fin q)
  /-- Mother clusters belonging to cohort `r`. -/
  mCohort : Fin K → Finset (Fin p)
  /-- Each cohort contains at least one daughter or mother cluster. -/
  cohort_nonempty : ∀ r : Fin K, (dCohort r).Nonempty ∨ (mCohort r).Nonempty

/-- A cluster trajectory `X : ℝ → ClusterState p q` realizes `spec` when every cluster in
`dCohort r` and `mCohort r` attains `(spec.ev r).threshold P` at `spec.tRef r`. -/
@[expose] def FollowsCohortSpec {P : RegionParams} {p q K : ℕ} {ε₀ ε₁ T : ℝ}
    (spec : CohortEventSpec P p q K ε₀ ε₁ T) (X : ℝ → ClusterState p q) : Prop :=
  ∀ r : Fin K,
    (∀ i ∈ spec.dCohort r, (X (spec.tRef r)).daughter i = (spec.ev r).threshold P) ∧
    (∀ j ∈ spec.mCohort r, (X (spec.tRef r)).mother j = (spec.ev r).threshold P)

/-- **Event-closeness for cluster trajectories (`Definition 2.7`)**: `Y` is event-close to
reference trajectory `X` with respect to `spec` on `(ε₀, T + ε₁)` when `X` realizes `spec` and
there exist event-crossing times `tD r i` and `tM r j` in `(ε₀, T + ε₁)` for every member of
every cohort such that every cluster in cohort `r₁` crosses before any cluster in cohort `r₂` for
`r₁ < r₂` (allowing clusters synchronized in `X` within the same cohort to split in any order). -/
@[expose] def IsEventClose {P : RegionParams} {p q K : ℕ} {ε₀ ε₁ T : ℝ}
    (spec : CohortEventSpec P p q K ε₀ ε₁ T) (X Y : ℝ → ClusterState p q) : Prop :=
  FollowsCohortSpec spec X ∧
  ∃ (tD : Fin K → Fin q → ℝ) (tM : Fin K → Fin p → ℝ),
    (∀ r : Fin K, ∀ i ∈ spec.dCohort r,
      tD r i ∈ Set.Ioo ε₀ (T + ε₁) ∧ (Y (tD r i)).daughter i = (spec.ev r).threshold P) ∧
    (∀ r : Fin K, ∀ j ∈ spec.mCohort r,
      tM r j ∈ Set.Ioo ε₀ (T + ε₁) ∧ (Y (tM r j)).mother j = (spec.ev r).threshold P) ∧
    (∀ ⦃r₁ r₂ : Fin K⦄, r₁ < r₂ →
      (∀ i₁ ∈ spec.dCohort r₁, ∀ i₂ ∈ spec.dCohort r₂, tD r₁ i₁ < tD r₂ i₂) ∧
      (∀ i₁ ∈ spec.dCohort r₁, ∀ j₂ ∈ spec.mCohort r₂, tD r₁ i₁ < tM r₂ j₂) ∧
      (∀ j₁ ∈ spec.mCohort r₁, ∀ i₂ ∈ spec.dCohort r₂, tM r₁ j₁ < tD r₂ i₂) ∧
      (∀ j₁ ∈ spec.mCohort r₁, ∀ j₂ ∈ spec.mCohort r₂, tM r₁ j₁ < tM r₂ j₂))

/-- The **event-small neighborhood** of a reference configuration `X₀` along a trajectory map
`traj : ClusterState p q → ℝ → ClusterState p q` with respect to `spec`. -/
@[expose] def eventSmallNeighborhood {P : RegionParams} {p q K : ℕ} {ε₀ ε₁ T : ℝ}
    (spec : CohortEventSpec P p q K ε₀ ε₁ T)
    (traj : ClusterState p q → ℝ → ClusterState p q) (X₀ : ClusterState p q) :
    Set (ClusterState p q) :=
  {Y₀ | IsEventClose spec (traj X₀) (traj Y₀)}

@[simp, grind =]
theorem mem_eventSmallNeighborhood_iff {P : RegionParams} {p q K : ℕ} {ε₀ ε₁ T : ℝ}
    (spec : CohortEventSpec P p q K ε₀ ε₁ T)
    (traj : ClusterState p q → ℝ → ClusterState p q) {X₀ Y₀ : ClusterState p q} :
    Y₀ ∈ eventSmallNeighborhood spec traj X₀ ↔ IsEventClose spec (traj X₀) (traj Y₀) :=
  Iff.rfl

/-- If every cluster event time varies continuously (Lipschitz or boundedly) with initial
`clusterDist X₀ Y₀`, and the reference cohorts have strictly increasing times `spec.tRef` inside
the open interval `(ε₀, T + ε₁)`, then the event-small neighborhood contains an open
`clusterDist`-ball of strictly positive radius `δ > 0` around `X₀`. -/
theorem exists_pos_ball_subset_eventSmallNeighborhood {P : RegionParams} {p q K : ℕ}
    {ε₀ ε₁ T : ℝ} (spec : CohortEventSpec P p q K ε₀ ε₁ T)
    (traj : ClusterState p q → ℝ → ClusterState p q) (X₀ : ClusterState p q)
    (hX : FollowsCohortSpec spec (traj X₀))
    (tD : ClusterState p q → Fin K → Fin q → ℝ)
    (tM : ClusterState p q → Fin K → Fin p → ℝ)
    (hcrossD : ∀ Y₀ r, ∀ i ∈ spec.dCohort r,
      (traj Y₀ (tD Y₀ r i)).daughter i = (spec.ev r).threshold P)
    (hcrossM : ∀ Y₀ r, ∀ j ∈ spec.mCohort r,
      (traj Y₀ (tM Y₀ r j)).mother j = (spec.ev r).threshold P)
    (htD_cont : ∀ r, ∀ i ∈ spec.dCohort r, ∃ L > 0, ∀ Y₀,
      |tD Y₀ r i - spec.tRef r| ≤ L * clusterDist X₀ Y₀)
    (htM_cont : ∀ r, ∀ j ∈ spec.mCohort r, ∃ L > 0, ∀ Y₀,
      |tM Y₀ r j - spec.tRef r| ≤ L * clusterDist X₀ Y₀) :
    ∃ δ : ℝ, 0 < δ ∧
      {Y₀ : ClusterState p q | clusterDist X₀ Y₀ < δ} ⊆
        eventSmallNeighborhood spec traj X₀ := by
  classical
  have hmargin : ∃ η : ℝ, 0 < η ∧
      (∀ r : Fin K, spec.tRef r - η > ε₀ ∧ spec.tRef r + η < T + ε₁) ∧
      (∀ r₁ r₂ : Fin K, r₁ < r₂ → spec.tRef r₁ + η < spec.tRef r₂ - η) := by
    let bndSet : Finset ℝ :=
      insert (1 : ℝ)
        ((Finset.univ.image fun r : Fin K ↦ spec.tRef r - ε₀) ∪
         (Finset.univ.image fun r : Fin K ↦ (T + ε₁) - spec.tRef r) ∪
         ((Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2).image
           fun p ↦ (spec.tRef p.2 - spec.tRef p.1) / 2))
    have hne : bndSet.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
    have hm_pos : 0 < bndSet.min' hne := by
      rw [Finset.lt_min'_iff]
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact zero_lt_one
      · rcases Finset.mem_union.mp hv' with hv12 | hv3
        · rcases Finset.mem_union.mp hv12 with hv1 | hv2
          · rcases Finset.mem_image.mp hv1 with ⟨r, _, rfl⟩
            exact sub_pos.mpr (spec.tRef_mem r).1
          · rcases Finset.mem_image.mp hv2 with ⟨r, _, rfl⟩
            exact sub_pos.mpr (spec.tRef_mem r).2
        · rcases Finset.mem_image.mp hv3 with ⟨p, hp, rfl⟩
          exact half_pos (sub_pos.mpr (spec.tRef_strictMono (Finset.mem_filter.mp hp).2))
    refine ⟨bndSet.min' hne / 2, half_pos hm_pos, fun r ↦ ?_, fun r₁ r₂ hr ↦ ?_⟩
    · have h1 : bndSet.min' hne ≤ spec.tRef r - ε₀ := Finset.min'_le bndSet _
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩))))
      have h2 : bndSet.min' hne ≤ (T + ε₁) - spec.tRef r := Finset.min'_le bndSet _
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩))))
      constructor <;> linarith
    · have h3 : bndSet.min' hne ≤ (spec.tRef r₂ - spec.tRef r₁) / 2 := Finset.min'_le bndSet _
        (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(r₁, r₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩)))
      linarith
  obtain ⟨η, hη_pos, hη_bnd, hη_gap⟩ := hmargin
  let ld : Fin K → Fin q → ℝ := fun r i ↦
    if hi : i ∈ spec.dCohort r then Classical.choose (htD_cont r i hi) else 1
  let lm : Fin K → Fin p → ℝ := fun r j ↦
    if hj : j ∈ spec.mCohort r then Classical.choose (htM_cont r j hj) else 1
  have hld_pos : ∀ r i, 0 < ld r i := fun r i ↦ by
    dsimp [ld]; split_ifs with hi
    · exact (Classical.choose_spec (htD_cont r i hi)).1
    · exact zero_lt_one
  have hlm_pos : ∀ r j, 0 < lm r j := fun r j ↦ by
    dsimp [lm]; split_ifs with hj
    · exact (Classical.choose_spec (htM_cont r j hj)).1
    · exact zero_lt_one
  let lSet : Finset ℝ :=
    insert (1 : ℝ)
      ((Finset.univ.biUnion fun r : Fin K ↦ Finset.univ.image fun i : Fin q ↦ ld r i) ∪
       (Finset.univ.biUnion fun r : Fin K ↦ Finset.univ.image fun j : Fin p ↦ lm r j))
  have hlne : lSet.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let Lmax : ℝ := lSet.max' hlne
  have hLmax_pos : 0 < Lmax := lt_of_lt_of_le zero_lt_one
    (Finset.le_max' lSet 1 (Finset.mem_insert_self _ _))
  have hld_le : ∀ r i, ld r i ≤ Lmax := fun r i ↦
    Finset.le_max' lSet _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
        Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)))
  have hlm_le : ∀ r j, lm r j ≤ Lmax := fun r j ↦
    Finset.le_max' lSet _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
        Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩)))
  refine ⟨η / Lmax, div_pos hη_pos hLmax_pos, fun Y₀ hY₀ ↦ ?_⟩
  have hY₀_dist : clusterDist X₀ Y₀ < η / Lmax := hY₀
  have hcloseD : ∀ r, ∀ i ∈ spec.dCohort r, |tD Y₀ r i - spec.tRef r| < η := fun r i hi ↦ by
    have hsp := (Classical.choose_spec (htD_cont r i hi)).2 Y₀
    have hleL : Classical.choose (htD_cont r i hi) ≤ Lmax := by
      simpa [ld, hi] using hld_le r i
    have hcd : 0 ≤ clusterDist X₀ Y₀ := clusterDist_nonneg X₀ Y₀
    calc |tD Y₀ r i - spec.tRef r|
        ≤ Classical.choose (htD_cont r i hi) * clusterDist X₀ Y₀ := hsp
      _ ≤ Lmax * clusterDist X₀ Y₀ := mul_le_mul_of_nonneg_right hleL hcd
      _ < Lmax * (η / Lmax) := mul_lt_mul_of_pos_left hY₀_dist hLmax_pos
      _ = η := mul_div_cancel₀ _ hLmax_pos.ne'
  have hcloseM : ∀ r, ∀ j ∈ spec.mCohort r, |tM Y₀ r j - spec.tRef r| < η := fun r j hj ↦ by
    have hsp := (Classical.choose_spec (htM_cont r j hj)).2 Y₀
    have hleL : Classical.choose (htM_cont r j hj) ≤ Lmax := by
      simpa [lm, hj] using hlm_le r j
    have hcd : 0 ≤ clusterDist X₀ Y₀ := clusterDist_nonneg X₀ Y₀
    calc |tM Y₀ r j - spec.tRef r|
        ≤ Classical.choose (htM_cont r j hj) * clusterDist X₀ Y₀ := hsp
      _ ≤ Lmax * clusterDist X₀ Y₀ := mul_le_mul_of_nonneg_right hleL hcd
      _ < Lmax * (η / Lmax) := mul_lt_mul_of_pos_left hY₀_dist hLmax_pos
      _ = η := mul_div_cancel₀ _ hLmax_pos.ne'
  refine ⟨hX, tD Y₀, tM Y₀, ?_, ?_, ?_⟩
  · intro r i hi
    have habs := abs_lt.mp (hcloseD r i hi)
    have hb := hη_bnd r
    exact ⟨⟨by linarith, by linarith⟩, hcrossD Y₀ r i hi⟩
  · intro r j hj
    have habs := abs_lt.mp (hcloseM r j hj)
    have hb := hη_bnd r
    exact ⟨⟨by linarith, by linarith⟩, hcrossM Y₀ r j hj⟩
  · intro r₁ r₂ hr
    have hgap := hη_gap r₁ r₂ hr
    refine ⟨fun i₁ hi₁ i₂ hi₂ ↦ ?_, fun i₁ hi₁ j₂ hj₂ ↦ ?_,
      fun j₁ hj₁ i₂ hi₂ ↦ ?_, fun j₁ hj₁ j₂ hj₂ ↦ ?_⟩
    · have a1 := (abs_lt.mp (hcloseD r₁ i₁ hi₁)).2
      have a2 := (abs_lt.mp (hcloseD r₂ i₂ hi₂)).1
      linarith
    · have a1 := (abs_lt.mp (hcloseD r₁ i₁ hi₁)).2
      have a2 := (abs_lt.mp (hcloseM r₂ j₂ hj₂)).1
      linarith
    · have a1 := (abs_lt.mp (hcloseM r₁ j₁ hj₁)).2
      have a2 := (abs_lt.mp (hcloseD r₂ i₂ hi₂)).1
      linarith
    · have a1 := (abs_lt.mp (hcloseM r₁ j₁ hj₁)).2
      have a2 := (abs_lt.mp (hcloseM r₂ j₂ hj₂)).1
      linarith

/-! ### Section 2.5: Eneström–Kakeya Root Bounds -/

/-- **Eneström–Kakeya / Anderson–Saff–Varga root annulus (`Theorem 2.8`)**: for any real
polynomial $p(z) = \sum_{j=0}^n a_j z^j$ ($n \ge 1$) with strictly positive coefficients
$a_j > 0$ ($0 \le j \le n$), every complex zero $z \in \mathbb{C}$ lies in
`[enestromLower n p, enestromUpper n p]`. -/
theorem anderson_enestrom_kakeya_annulus {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hdeg : ∀ k > n, p.coeff k = 0) (hpos : ∀ k ≤ n, 0 < p.coeff k)
    {z : ℂ} (hz : aeval z p = 0) :
    Polynomial.enestromLower n p ≤ ‖z‖ ∧ ‖z‖ ≤ Polynomial.enestromUpper n p :=
  Polynomial.enestromLower_le_norm_and_norm_le_enestromUpper hn hdeg hpos hz

/-- **Strict outer Eneström–Kakeya bound (`Corollary 2.9`)**: if $p$ has strictly positive
coefficients through degree $n \ge 1$ and $a_0 / a_1 < \beta_n(p)$, then every complex root
$z \in \mathbb{C}$ of $p$ satisfies `‖z‖ < Polynomial.enestromUpper n p`. -/
theorem anderson_enestrom_kakeya_strict_upper {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hdeg : ∀ k > n, p.coeff k = 0) (hpos : ∀ k ≤ n, 0 < p.coeff k)
    (hstrict : p.coeff 0 / p.coeff 1 < Polynomial.enestromUpper n p)
    {z : ℂ} (hz : aeval z p = 0) :
    ‖z‖ < Polynomial.enestromUpper n p := by
  have hle : ‖z‖ ≤ Polynomial.enestromUpper n p :=
    Polynomial.norm_le_enestromUpper hn hdeg hpos hz
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hd_gt : 1 < Polynomial.enestromSharpnessGcd n p :=
    (Polynomial.exists_aeval_eq_zero_norm_eq_enestromUpper_iff hn hdeg hpos).mp ⟨z, hz, heq⟩
  have hn_mem : n ∈ Polynomial.enestromSharpnessSet n p := by
    rw [Polynomial.mem_enestromSharpnessSet_iff]
    refine ⟨hn, Nat.le_succ n, Or.inr ?_⟩
    simpa [Nat.sub_self, Nat.add_sub_cancel_left] using hstrict
  have hdvd_n : Polynomial.enestromSharpnessGcd n p ∣ n :=
    Polynomial.enestromSharpnessGcd_dvd_of_mem hn_mem
  have hdvd_succ : Polynomial.enestromSharpnessGcd n p ∣ n + 1 :=
    Polynomial.enestromSharpnessGcd_dvd_succ n p
  have hdvd_one : Polynomial.enestromSharpnessGcd n p ∣ 1 := by
    have hsub : (n + 1) - n = 1 := Nat.add_sub_cancel_left n 1
    rw [← hsub]
    exact Nat.dvd_sub hdvd_succ hdvd_n
  have hd_le_one : Polynomial.enestromSharpnessGcd n p ≤ 1 :=
    Nat.le_of_dvd one_pos hdvd_one
  omega

/-- **Half-open Eneström–Kakeya annulus**: under the hypotheses of
`anderson_enestrom_kakeya_strict_upper`, every complex zero $z \in \mathbb{C}$ satisfies
`enestromLower n p ≤ ‖z‖ ∧ ‖z‖ < enestromUpper n p`. -/
theorem anderson_enestrom_kakeya_half_open_annulus {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hdeg : ∀ k > n, p.coeff k = 0) (hpos : ∀ k ≤ n, 0 < p.coeff k)
    (hstrict : p.coeff 0 / p.coeff 1 < Polynomial.enestromUpper n p)
    {z : ℂ} (hz : aeval z p = 0) :
    Polynomial.enestromLower n p ≤ ‖z‖ ∧ ‖z‖ < Polynomial.enestromUpper n p :=
  ⟨Polynomial.enestromLower_le_norm hn hdeg hpos hz,
   anderson_enestrom_kakeya_strict_upper hn hdeg hpos hstrict hz⟩

/-- **Unit-disk root confinement criterion**: if $p \in \mathbb{R}[X]$ ($n \ge 1$) has strictly
positive coefficients through degree $n$, `enestromUpper n p ≤ 1`, and
`p.coeff 0 / p.coeff 1 < enestromUpper n p`, then every complex root satisfies `‖z‖ < 1`. -/
theorem norm_lt_one_of_enestromUpper_le_one_of_strict {p : ℝ[X]} {n : ℕ} (hn : 1 ≤ n)
    (hdeg : ∀ k > n, p.coeff k = 0) (hpos : ∀ k ≤ n, 0 < p.coeff k)
    (hβ : Polynomial.enestromUpper n p ≤ 1)
    (hstrict : p.coeff 0 / p.coeff 1 < Polynomial.enestromUpper n p)
    {z : ℂ} (hz : aeval z p = 0) :
    ‖z‖ < 1 :=
  (anderson_enestrom_kakeya_strict_upper hn hdeg hpos hstrict hz).trans_le hβ

/-! ### Schur Stability & Nonlinear Discrete Asymptotic Stability Bridge -/

/-- Any Jacobian matrix satisfying `IsJacobianAsymptoticallyStable` is Schur stable
(`Matrix.IsSchurStable`). -/
theorem IsJacobianAsymptoticallyStable.isSchurStable {d : ℕ} {J : Matrix (Fin d) (Fin d) ℝ}
    (hJ : IsJacobianAsymptoticallyStable J) : J.IsSchurStable := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro μ hμ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map] at hμ
  change (J.charpoly.map (algebraMap ℝ ℂ)).eval μ = 0 at hμ
  rw [Polynomial.eval_map, ← Polynomial.aeval_def] at hμ
  exact hJ μ hμ

/-- Any Jacobian matrix satisfying `IsJacobianAsymptoticallyStable` gives a discrete-time
attracting linear map `Matrix.toLin' J`. -/
theorem IsJacobianAsymptoticallyStable.isDiscreteAttracting {d : ℕ}
    {J : Matrix (Fin d) (Fin d) ℝ} (hJ : IsJacobianAsymptoticallyStable J) :
    Dynamics.IsDiscreteAttracting (Matrix.toLin' J) := by
  rw [Dynamics.isDiscreteAttracting_iff]
  intro z hz
  rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly] at hz
  exact hJ z hz

/-- Nonlinear discrete-time local asymptotic stability from Fréchet differentiability and
`IsJacobianAsymptoticallyStable`. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_isJacobianAsymptoticallyStable {d : ℕ}
    {F : (Fin d → ℝ) → (Fin d → ℝ)} {xstar : Fin d → ℝ} {J : Matrix (Fin d) (Fin d) ℝ}
    (hfix : F xstar = xstar)
    (hf : HasFDerivAt F (Matrix.toLin' J).toContinuousLinearMap xstar)
    (hJ : IsJacobianAsymptoticallyStable J) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable F xstar :=
  Dynamics.isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_of_isSchurStable
    hfix hf (fun _ ↦ rfl) hJ.isSchurStable

/-- Nonlinear discrete-time attracting fixed point from Fréchet differentiability and
`IsJacobianAsymptoticallyStable`. -/
theorem isDiscreteAttractingPt_of_isJacobianAsymptoticallyStable {d : ℕ}
    {F : (Fin d → ℝ) → (Fin d → ℝ)} {xstar : Fin d → ℝ} {J : Matrix (Fin d) (Fin d) ℝ}
    (hfix : F xstar = xstar)
    (hf : HasFDerivAt F (Matrix.toLin' J).toContinuousLinearMap xstar)
    (hJ : IsJacobianAsymptoticallyStable J) :
    Dynamics.IsDiscreteAttractingPt F xstar := by
  rw [Dynamics.isDiscreteAttractingPt_iff]
  refine ⟨hfix, hf.differentiableAt, ?_⟩
  rw [hf.fderiv]
  exact hJ.isDiscreteAttracting

/-- If `F` fails `IsJacobianAsymptoticallyStable` at its Fréchet derivative `J` at `xstar`,
then `xstar` is not a `Dynamics.IsDiscreteAttractingPt` of `F`. -/
theorem not_isDiscreteAttractingPt_of_not_isJacobianAsymptoticallyStable {d : ℕ}
    {F : (Fin d → ℝ) → (Fin d → ℝ)} {xstar : Fin d → ℝ} {J : Matrix (Fin d) (Fin d) ℝ}
    (hf : HasFDerivAt F (Matrix.toLin' J).toContinuousLinearMap xstar)
    (hnot : ¬ IsJacobianAsymptoticallyStable J) :
    ¬ Dynamics.IsDiscreteAttractingPt F xstar := by
  intro hattr
  rw [Dynamics.isDiscreteAttractingPt_iff, hf.fderiv] at hattr
  apply hnot
  intro z hz
  exact hattr.2.2 z ((Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly J z).mpr hz)

end Papers.arxiv_2608_03604
