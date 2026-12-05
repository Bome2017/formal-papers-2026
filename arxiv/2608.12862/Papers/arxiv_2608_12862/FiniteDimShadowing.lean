module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Yang, C. A. Morales, "Topological
   shadowing for linear operators", arXiv:2608.12862 (v1), https://arxiv.org/abs/2608.12862v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.TopologicalShadowing
public import Papers.arxiv_2608_12862.HyperbolicShadowing
public import Papers.arxiv_2608_12862.LinearIsometry
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.Dynamics.Hyperbolic.Splitting
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Finite-Dimensional Linear Operators with Topological Shadowing

This module formalizes the characterization of the topological shadowing property for invertible
continuous linear operators on finite-dimensional complex Banach spaces (Theorem A of Y. Yang and
C. A. Morales, *"Topological shadowing for linear operators"*, `arXiv:2608.12862v1`).

## Main declarations

- `Papers.arxiv_2608_12862.finiteDimensional_hasTopologicalShadowing_iff`: an invertible linear
  operator `L : X ≃L[ℂ] X` on a finite-dimensional complex normed space has the topological
  shadowing property if and only if its complex spectrum lies entirely inside `Metric.ball 0 1` or
  entirely inside `(Metric.closedBall 0 1)ᶜ`.

## Source correspondence

Corresponds to Theorem A (`\label{c0}`, lines 608–702) of
`topological_shadowing_for_linear_operators_arxiv1.tex`
(`arXiv:2608.12862v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12862

open Dynamics Filter Metric Set Topology
open scoped NNReal Topology

section ForwardDirection

private lemma cle_one_apply {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] (x : X) : (1 : X ≃L[𝕜] X) x = x :=
  rfl

private lemma cle_mul_apply {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] (T S : X ≃L[𝕜] X) (x : X) : (T * S) x = T (S x) :=
  rfl

private lemma cle_pow_symm_pow_cancel {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] (T : X ≃L[𝕜] X) (n : ℕ) (x : X) : (T ^ n) ((T.symm ^ n) x) = x := by
  induction n generalizing x with
  | zero => simp [cle_one_apply]
  | succ k ih =>
    rw [pow_succ', cle_mul_apply, pow_succ, cle_mul_apply, ih, T.apply_symm_apply]

private theorem spectrum_subset_of_hasTopologicalShadowing {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    {L : X ≃L[ℂ] X} (hs : HasTopologicalShadowing L.toEquiv) :
    spectrum ℂ (L : X →L[ℂ] X) ⊆ Metric.ball (0 : ℂ) 1 ∨
      spectrum ℂ (L : X →L[ℂ] X) ⊆ (Metric.closedBall (0 : ℂ) 1)ᶜ := by
  have hcomp : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
  have hcl : IsClosed (boundedOrbitSet L.toEquiv) := by
    have heq : (boundedOrbitSubmodule (𝕜 := ℂ) L : Set X) = boundedOrbitSet L.toEquiv := by
      ext x
      exact mem_boundedOrbitSubmodule_iff
    rw [← heq]
    exact Submodule.isClosed_of_finiteDimensional (𝕜 := ℂ) (boundedOrbitSubmodule (𝕜 := ℂ) L)
  have hexp : IsExpansiveCLM L := isExpansiveCLM_of_hasTopologicalShadowing hs hcl
  have hhyp : IsHyperbolicCLM L := by
    rw [isHyperbolicCLM_iff_forall_norm_ne_one]
    intro z hz hnorm
    rw [ContinuousLinearMap.spectrum_eq, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
    obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hv
    rcases hv with ⟨hv_eig, hv_ne⟩
    have hv_apply : L v = z • v := hv_eig
    have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
    let x : X := ((‖v‖ : ℂ))⁻¹ • v
    have hx_norm : ‖x‖ = 1 := by
      dsimp [x]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
    have hx_eig : L x = z • x := by
      dsimp [x]
      rw [map_smul, hv_apply, smul_comm]
    have hx_symm : L.symm x = z⁻¹ • x := by
      apply L.injective
      rw [L.apply_symm_apply, map_smul, hx_eig, smul_smul, inv_mul_cancel₀ hz_ne, one_smul]
    have hx_zpow : ∀ n : ℤ, (L ^ n) x = z ^ n • x := fun n ↦ by
      induction n using Int.induction_on with
      | zero => rw [zpow_zero, zpow_zero, cle_one_apply, one_smul]
      | succ k ih =>
        rw [zpow_add, zpow_one, cle_mul_apply]
        change (L ^ (k : ℤ)) (L x) = _
        rw [hx_eig, map_smul, ih, smul_smul, zpow_add₀ hz_ne, zpow_one, mul_comm]
      | pred k ih =>
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, cle_mul_apply]
        change (L ^ (-(k : ℤ))) (L.symm x) = _
        rw [hx_symm, map_smul, ih, smul_smul, zpow_add₀ hz_ne, zpow_neg_one, mul_comm]
    obtain ⟨n, hn⟩ := (isExpansiveCLM_iff_forall_norm_eq_one L).mp hexp x hx_norm
    rw [hx_zpow n, norm_smul, norm_zpow, hx_norm, mul_one, hnorm, one_zpow] at hn
    linarith
  exact spectrum_subset_ball_or_compl_closedBall_of_isHyperbolicCLM hhyp hs

end ForwardDirection

section PositiveShadowingContraction

private lemma continuous_finset_sup' {ι α : Type*} [TopologicalSpace α] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ j ∈ s, Continuous (f j)) :
    Continuous (fun a ↦ s.sup' hs (fun j ↦ f j a)) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert j s hj ih =>
    by_cases hs_ne : s.Nonempty
    · have heq : (fun a ↦ (insert j s).sup' (Finset.insert_nonempty j s) (fun k ↦ f k a)) =
          fun a ↦ Max.max (f j a) (s.sup' hs_ne (fun k ↦ f k a)) := by
        ext a
        exact Finset.sup'_insert hs_ne (fun k ↦ f k a)
      rw [heq]
      refine (hf j (Finset.mem_insert_self j s)).max (ih hs_ne fun k hk ↦ ?_)
      exact hf k (Finset.mem_insert_of_mem hk)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs_ne
      subst hs_ne
      simpa using hf j (Finset.mem_insert_self j ∅)

private lemma symm_pow_norm_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Q : Y ≃L[ℝ] Y) {lam : ℝ} (hlam : 0 ≤ lam) (hsymm : ∀ y : Y, ‖Q.symm y‖ ≤ lam * ‖y‖)
    (k : ℕ) (y : Y) : ‖(Q.symm ^ k) y‖ ≤ lam ^ k * ‖y‖ := by
  induction k generalizing y with
  | zero => rw [pow_zero, cle_one_apply, pow_zero, one_mul]
  | succ k ih =>
    rw [pow_succ', cle_mul_apply, pow_succ']
    calc ‖Q.symm ((Q.symm ^ k) y)‖ ≤ lam * ‖(Q.symm ^ k) y‖ := hsymm _
      _ ≤ lam * (lam ^ k * ‖y‖) := mul_le_mul_of_nonneg_left (ih y) hlam
      _ = (lam * lam ^ k) * ‖y‖ := by ring

private lemma exists_radial_delta {Y : Type*} [NormedAddCommGroup Y] [ProperSpace Y]
    (εBar : PositiveContinuousMap Y) {m K lamInv1 : ℝ}
    (hm_pos : 0 < m) (hK_pos : 0 < K) (hlamInv1_pos : 0 < lamInv1) :
    ∃ δ : PositiveContinuousMap Y,
      (∀ x : Y, δ x < m) ∧
      (∀ x : Y, δ x < lamInv1 * εBar x) ∧
      (∀ x : Y, x ∉ Metric.closedBall (0 : Y) (εBar 0) → δ x < ‖x‖ / K) ∧
      (∀ u v : Y, ‖u‖ ≤ ‖v‖ → δ v ≤ δ u) := by
  let g : Y → ℝ := fun x ↦
    Min.min (m / 2) (Min.min (lamInv1 * εBar x / 2) (Max.max ‖x‖ (εBar 0) / (2 * K)))
  have hg_cont : Continuous g := by
    refine continuous_const.min ((continuous_const.mul εBar.continuous).div_const 2 |>.min ?_)
    exact (continuous_norm.max continuous_const).div_const (2 * K)
  have hg_pos : ∀ x : Y, 0 < g x := fun x ↦ by
    have h1 : 0 < m / 2 := half_pos hm_pos
    have h2 : 0 < lamInv1 * εBar x / 2 := half_pos (mul_pos hlamInv1_pos (εBar.pos x))
    have h3 : 0 < Max.max ‖x‖ (εBar 0) / (2 * K) :=
      div_pos (lt_max_of_lt_right (εBar.pos 0)) (by positivity)
    exact lt_min h1 (lt_min h2 h3)
  have hmin_ex : ∀ n : ℕ, ∃ y ∈ Metric.closedBall (0 : Y) ((n : ℝ) + 1),
      IsMinOn g (Metric.closedBall (0 : Y) ((n : ℝ) + 1)) y := fun n ↦
    (isCompact_closedBall (0 : Y) ((n : ℝ) + 1)).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self (by positivity)⟩ hg_cont.continuousOn
  choose y_min hy_mem hy_min using hmin_ex
  let a : ℕ → ℝ := fun n ↦ g (y_min n)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ hg_pos (y_min n)
  have ha_anti : Antitone a := fun k n hkn ↦ by
    apply hy_min n
    have hle : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by gcongr
    exact Metric.closedBall_subset_closedBall hle (hy_mem k)
  let ψ : ℕ → ℝ → ℝ := fun k t ↦ a k * Max.max 0 (Min.min 1 ((k : ℝ) + 1 - t))
  have hψ_cont : ∀ k : ℕ, Continuous (ψ k) := fun k ↦
    continuous_const.mul
      (continuous_const.max (continuous_const.min (continuous_const.sub continuous_id)))
  have hψ_le_a : ∀ k : ℕ, ∀ t : ℝ, ψ k t ≤ a k := fun k t ↦ by
    have hcap : Max.max (0 : ℝ) (Min.min 1 ((k : ℝ) + 1 - t)) ≤ 1 :=
      max_le zero_le_one (min_le_left _ _)
    calc ψ k t ≤ a k * 1 := mul_le_mul_of_nonneg_left hcap (ha_pos k).le
      _ = a k := mul_one _
  have hψ_eq_a : ∀ k : ℕ, ∀ t : ℝ, t ≤ (k : ℝ) → ψ k t = a k := fun k t ht ↦ by
    have h1 : 1 ≤ (k : ℝ) + 1 - t := by linarith
    dsimp [ψ]
    rw [min_eq_left h1, max_eq_right zero_le_one, mul_one]
  have hψ_eq_zero : ∀ k : ℕ, ∀ t : ℝ, (k : ℝ) + 1 ≤ t → ψ k t = 0 := fun k t ht ↦ by
    have h0 : (k : ℝ) + 1 - t ≤ 0 := by linarith
    have hmin0 : Min.min 1 ((k : ℝ) + 1 - t) ≤ 0 := (min_le_right _ _).trans h0
    dsimp [ψ]
    rw [max_eq_left hmin0, mul_zero]
  let f : ℝ → ℝ := fun t ↦ sSup (Set.range fun k : ℕ ↦ ψ k t)
  have hf_bdd : ∀ t : ℝ, BddAbove (Set.range fun k : ℕ ↦ ψ k t) := fun t ↦
    ⟨a 0, by rintro _ ⟨k, rfl⟩; exact (hψ_le_a k t).trans (ha_anti (Nat.zero_le k))⟩
  have hf_pos : ∀ t : ℝ, 0 < f t := fun t ↦ by
    obtain ⟨k, hk⟩ := exists_nat_ge t
    calc 0 < a k := ha_pos k
      _ = ψ k t := (hψ_eq_a k t hk).symm
      _ ≤ f t := le_csSup (hf_bdd t) ⟨k, rfl⟩
  have hf_anti : Antitone f := fun s t hst ↦ by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨k, rfl⟩
    have hψ_st : ψ k t ≤ ψ k s := by
      dsimp [ψ]
      gcongr
      exact (ha_pos k).le
    exact hψ_st.trans (le_csSup (hf_bdd s) ⟨k, rfl⟩)
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro t₀
    obtain ⟨N, hN⟩ := exists_nat_gt t₀
    have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    have heq : ∀ t ∈ Set.Iio (N : ℝ),
        f t = (Finset.range (N + 1)).sup' hne (fun k ↦ ψ k t) := fun t ht ↦ by
      rw [Set.mem_Iio] at ht
      apply le_antisymm
      · refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨k, rfl⟩
        by_cases hk : k ≤ N
        · exact Finset.le_sup' (fun j ↦ ψ j t) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
        · push Not at hk
          have hkt : t ≤ (k : ℝ) := ht.le.trans (by exact_mod_cast hk.le)
          have hNt : t ≤ (N : ℝ) := ht.le
          calc ψ k t = a k := hψ_eq_a k t hkt
            _ ≤ a N := ha_anti hk.le
            _ = ψ N t := (hψ_eq_a N t hNt).symm
            _ ≤ (Finset.range (N + 1)).sup' hne (fun j ↦ ψ j t) :=
                Finset.le_sup' (fun j ↦ ψ j t) (Finset.mem_range.mpr (Nat.lt_succ_self N))
      · obtain ⟨k, _, hk_eq⟩ := Finset.exists_mem_eq_sup' hne (fun j ↦ ψ j t)
        rw [hk_eq]
        exact le_csSup (hf_bdd t) ⟨k, rfl⟩
    have hcont_sup : Continuous (fun t : ℝ ↦ (Finset.range (N + 1)).sup' hne (fun k ↦ ψ k t)) :=
      continuous_finset_sup' hne ψ fun k _ ↦ hψ_cont k
    exact hcont_sup.continuousAt.congr
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hN) fun t ht ↦ (heq t ht).symm)
  have hf_le_g : ∀ x : Y, f ‖x‖ ≤ g x := fun x ↦ by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨k, rfl⟩
    by_cases hk : (k : ℝ) + 1 ≤ ‖x‖
    · change ψ k ‖x‖ ≤ g x
      rw [hψ_eq_zero k ‖x‖ hk]
      exact (hg_pos x).le
    · push Not at hk
      have hx_mem : x ∈ Metric.closedBall (0 : Y) ((k : ℝ) + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hk.le
      exact (hψ_le_a k ‖x‖).trans (hy_min k hx_mem)
  let δ : PositiveContinuousMap Y :=
    { toContinuousMap :=
        { toFun := fun x ↦ f ‖x‖ / (1 + ‖x‖)
          continuous_toFun :=
            (hf_cont.comp continuous_norm).div (continuous_const.add continuous_norm)
              fun x ↦ (by positivity) }
      pos' := fun x ↦ div_pos (hf_pos ‖x‖) (by positivity) }
  have hδ_le_g : ∀ x : Y, δ x ≤ g x := fun x ↦ by
    change f ‖x‖ / (1 + ‖x‖) ≤ g x
    exact (div_le_self (hf_pos ‖x‖).le (by linarith [norm_nonneg x])).trans (hf_le_g x)
  refine ⟨δ, fun x ↦ (hδ_le_g x).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hm_pos)),
    fun x ↦ (hδ_le_g x).trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt
      (half_lt_self (mul_pos hlamInv1_pos (εBar.pos x)))),
    fun x hx ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hle : δ x ≤ Max.max ‖x‖ (εBar 0) / (2 * K) :=
      (hδ_le_g x).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [max_eq_left hx.le] at hle
    have hlt : ‖x‖ / (2 * K) < ‖x‖ / K := by
      have hx_pos : 0 < ‖x‖ := lt_trans (εBar.pos 0) hx
      rw [show ‖x‖ / (2 * K) = (‖x‖ / K) / 2 by ring]
      exact half_lt_self (div_pos hx_pos hK_pos)
    exact hle.trans_lt hlt
  · change f ‖v‖ / (1 + ‖v‖) ≤ f ‖u‖ / (1 + ‖u‖)
    exact div_le_div₀ (hf_pos ‖u‖).le (hf_anti huv) (by positivity) (by linarith)

private lemma hasTopologicalPositiveShadowing_of_symm_contract {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (Q : Y ≃L[ℝ] Y) {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1) (hsymm : ∀ y : Y, ‖Q.symm y‖ ≤ lam * ‖y‖) :
    HasTopologicalPositiveShadowing Q := by
  have hproper : ProperSpace Y := FiniteDimensional.proper ℝ Y
  have hcomp : CompleteSpace Y := FiniteDimensional.completeSpace ℝ Y
  have hlam_inv_gt : 1 < lam⁻¹ := (one_lt_inv₀ hlam_pos).mpr hlam_lt
  let lamInv1 : ℝ := lam⁻¹ - 1
  have hlamInv1_pos : 0 < lamInv1 := sub_pos.mpr hlam_inv_gt
  have hQ_expand : ∀ y : Y, lam⁻¹ * ‖y‖ ≤ ‖Q y‖ := fun y ↦ by
    have h1 := hsymm (Q y)
    rw [Q.symm_apply_apply] at h1
    exact (inv_mul_le_iff₀ hlam_pos).mpr h1
  rw [hasTopologicalPositiveShadowing_iff]
  intro ε
  obtain ⟨εBar, hεBar⟩ := exists_posContinuousMap_dist_lt ε
  have h0_mem : (0 : Y) ∈ Metric.closedBall (0 : Y) (εBar 0) :=
    Metric.mem_closedBall_self (εBar.pos 0).le
  obtain ⟨x_min, _, hx_min⟩ :=
    (isCompact_closedBall (0 : Y) (εBar 0)).exists_isMinOn ⟨0, h0_mem⟩
      εBar.continuous.continuousOn
  let m : ℝ := lamInv1 * εBar x_min
  have hm_pos : 0 < m := mul_pos hlamInv1_pos (εBar.pos x_min)
  let M : ℝ := Max.max ‖(Q : Y →L[ℝ] Y)‖ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hQ_norm_le : ‖(Q : Y →L[ℝ] Y)‖ ≤ M := le_max_left _ _
  let K : ℝ := 2 * M / lamInv1
  have hK_pos : 0 < K := by positivity
  obtain ⟨δ, hδ_lt_m, hδ_lt_εBar, hδ_lt_div_K, hδ_anti⟩ :=
    exists_radial_delta εBar hm_pos hK_pos hlamInv1_pos
  refine ⟨δ, fun x hx_po ↦ ?_⟩
  rw [isPositiveTopologicalPseudoOrbit_iff] at hx_po
  let r : ℕ → Y := fun n ↦ x (n + 1) - Q (x n)
  have hr_lt_δ : ∀ n : ℕ, ‖r n‖ < δ (Q (x n)) := fun n ↦ by
    have hn := hx_po n
    dsimp [r]
    rwa [dist_eq_norm, norm_sub_rev] at hn
  have hr_lt_m : ∀ n : ℕ, ‖r n‖ < m := fun n ↦ (hr_lt_δ n).trans (hδ_lt_m _)
  let u : ℕ → Y := fun i ↦ (Q.symm ^ (i + 1)) (r i)
  have hu_norm_le : ∀ i : ℕ, ‖u i‖ ≤ m * lam * lam ^ i := fun i ↦ by
    have h1 := symm_pow_norm_le Q hlam_pos.le hsymm (i + 1) (r i)
    have h2 : lam ^ (i + 1) * ‖r i‖ ≤ lam ^ (i + 1) * m :=
      mul_le_mul_of_nonneg_left (hr_lt_m i).le (pow_nonneg hlam_pos.le _)
    calc ‖u i‖ ≤ lam ^ (i + 1) * ‖r i‖ := h1
      _ ≤ lam ^ (i + 1) * m := h2
      _ = m * lam * lam ^ i := by rw [pow_succ']; ring
  have hgeom : Summable (fun i : ℕ ↦ lam ^ i) :=
    summable_geometric_of_lt_one hlam_pos.le hlam_lt
  have hu_summable : Summable u :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hu_norm_le
      (hgeom.mul_left (m * lam)))
  let xbar : Y := x 0 + ∑' i : ℕ, u i
  have hxbar_orbit : ∀ l : ℕ,
      (Q ^ l) (x 0) + ∑ i ∈ Finset.range l, (Q ^ l) (u i) = x l := fun l ↦ by
    induction l with
    | zero => rw [pow_zero, cle_one_apply, Finset.range_zero, Finset.sum_empty, add_zero]
    | succ l ih =>
      have hsum : ∑ i ∈ Finset.range (l + 1), (Q ^ (l + 1)) (u i) =
          Q (∑ i ∈ Finset.range l, (Q ^ l) (u i)) + (Q ^ (l + 1)) (u l) := by
        rw [Finset.sum_range_succ, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ', cle_mul_apply]
      have hcancel : (Q ^ (l + 1)) (u l) = r l := cle_pow_symm_pow_cancel Q (l + 1) (r l)
      rw [hsum, hcancel, pow_succ', cle_mul_apply]
      calc Q ((Q ^ l) (x 0)) + (Q (∑ i ∈ Finset.range l, (Q ^ l) (u i)) + r l)
          = Q ((Q ^ l) (x 0) + ∑ i ∈ Finset.range l, (Q ^ l) (u i)) + r l := by rw [map_add]; abel
        _ = Q (x l) + (x (l + 1) - Q (x l)) := by rw [ih]
        _ = x (l + 1) := by abel
  have hxbar_diff : ∀ l : ℕ,
      Q^[l] xbar - x l = ∑' j : ℕ, (Q.symm ^ (j + 1)) (r (j + l)) := fun l ↦ by
    have hiter : Q^[l] xbar = (Q ^ l) xbar := by
      induction l with
      | zero => rw [Function.iterate_zero_apply, pow_zero, cle_one_apply]
      | succ l ih => rw [Function.iterate_succ_apply', ih, pow_succ', cle_mul_apply]
    have hu_mapped : Summable (fun i : ℕ ↦ ((Q ^ l : Y ≃L[ℝ] Y) : Y →L[ℝ] Y) (u i)) :=
      hu_summable.map (((Q ^ l : Y ≃L[ℝ] Y) : Y →L[ℝ] Y)) (ContinuousLinearMap.continuous _)
    have hsplit : ∑' i : ℕ, (Q ^ l) (u i) =
        (∑ i ∈ Finset.range l, (Q ^ l) (u i)) + ∑' j : ℕ, (Q ^ l) (u (j + l)) :=
      (hu_mapped.sum_add_tsum_nat_add l).symm
    have htail : ∀ j : ℕ, (Q ^ l) (u (j + l)) = (Q.symm ^ (j + 1)) (r (j + l)) := fun j ↦ by
      dsimp [u]
      rw [show j + l + 1 = l + (j + 1) by omega, pow_add, cle_mul_apply]
      exact cle_pow_symm_pow_cancel Q l _
    have hmap_tsum : (Q ^ l) (∑' i : ℕ, u i) = ∑' i : ℕ, (Q ^ l) (u i) :=
      ContinuousLinearMap.map_tsum ((Q ^ l : Y ≃L[ℝ] Y) : Y →L[ℝ] Y) hu_summable
    calc Q^[l] xbar - x l
        = (Q ^ l) (x 0 + ∑' i : ℕ, u i) - x l := by rw [hiter]
      _ = ((Q ^ l) (x 0) + ∑' i : ℕ, (Q ^ l) (u i)) - x l := by rw [map_add, hmap_tsum]
      _ = ((Q ^ l) (x 0) + ∑ i ∈ Finset.range l, (Q ^ l) (u i)) +
            (∑' j : ℕ, (Q ^ l) (u (j + l))) - x l := by rw [hsplit]; abel
      _ = x l + (∑' j : ℕ, (Q ^ l) (u (j + l))) - x l := by rw [hxbar_orbit l]
      _ = ∑' j : ℕ, (Q.symm ^ (j + 1)) (r (j + l)) := by
          rw [add_sub_cancel_left]
          exact tsum_congr htail
  have hgeom_shift : ∑' j : ℕ, lam ^ (j + 1) = lamInv1⁻¹ := by
    have h1 : ∑' j : ℕ, lam ^ (j + 1) = lam * ∑' j : ℕ, lam ^ j := by
      simp_rw [pow_succ']
      exact tsum_mul_left
    rw [h1, tsum_geometric_of_lt_one hlam_pos.le hlam_lt]
    dsimp [lamInv1]
    field_simp [hlam_pos.ne', (sub_pos.mpr hlam_lt).ne']
  refine ⟨xbar, positiveTopologicalShadows_iff.mpr fun l ↦ ?_⟩
  have hlt_εBar : dist (Q^[l] xbar) (x l) < εBar (x l) := by
    rw [dist_eq_norm, hxbar_diff l]
    let s : ℕ → ℝ := fun j ↦ lam ^ (j + 1) * ‖r (j + l)‖
    have hs_summable : Summable s :=
      Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (pow_nonneg hlam_pos.le _) (norm_nonneg _))
        (fun j ↦ by
          calc lam ^ (j + 1) * ‖r (j + l)‖ ≤ lam ^ (j + 1) * m :=
              mul_le_mul_of_nonneg_left (hr_lt_m (j + l)).le (pow_nonneg hlam_pos.le _)
            _ = (m * lam) * lam ^ j := by rw [pow_succ']; ring)
        (hgeom.mul_left (m * lam))
    have htail_norm : Summable (fun j : ℕ ↦ ‖(Q.symm ^ (j + 1)) (r (j + l))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun j ↦ symm_pow_norm_le Q hlam_pos.le hsymm (j + 1) (r (j + l))) hs_summable
    have hle_tsum : ‖∑' j : ℕ, (Q.symm ^ (j + 1)) (r (j + l))‖ ≤ ∑' j : ℕ, s j := by
      calc ‖∑' j : ℕ, (Q.symm ^ (j + 1)) (r (j + l))‖
          ≤ ∑' j : ℕ, ‖(Q.symm ^ (j + 1)) (r (j + l))‖ := norm_tsum_le_tsum_norm htail_norm
        _ ≤ ∑' j : ℕ, s j :=
            htail_norm.tsum_le_tsum
              (fun j ↦ symm_pow_norm_le Q hlam_pos.le hsymm (j + 1) (r (j + l))) hs_summable
    have htsum_m : ∑' j : ℕ, lam ^ (j + 1) * m = m * lamInv1⁻¹ := by
      rw [tsum_mul_right, hgeom_shift, mul_comm]
    by_cases hxl : x l ∈ Metric.closedBall (0 : Y) (εBar 0)
    · have hm_le : m * lamInv1⁻¹ ≤ εBar (x l) := by
        have hmin : εBar x_min ≤ εBar (x l) := hx_min hxl
        calc m * lamInv1⁻¹ = (lamInv1 * εBar x_min) * lamInv1⁻¹ := rfl
          _ = εBar x_min := by rw [mul_assoc, mul_comm (εBar x_min), ← mul_assoc,
              mul_inv_cancel₀ hlamInv1_pos.ne', one_mul]
          _ ≤ εBar (x l) := hmin
      have hm_sum : Summable (fun j : ℕ ↦ lam ^ (j + 1) * m) :=
        (hgeom.mul_left (m * lam)).congr fun j ↦ by rw [pow_succ']; ring
      have hs_split : ∑' j : ℕ, s j = s 0 + ∑' j : ℕ, s (j + 1) :=
        hs_summable.tsum_eq_zero_add
      have hm_split : ∑' j : ℕ, lam ^ (j + 1) * m =
          lam ^ (0 + 1) * m + ∑' j : ℕ, lam ^ (j + 1 + 1) * m :=
        hm_sum.tsum_eq_zero_add
      have hs0_lt : s 0 < lam ^ (0 + 1) * m := by
        dsimp [s]
        rw [zero_add, pow_one]
        exact mul_lt_mul_of_pos_left (hr_lt_m l) hlam_pos
      have hs_tail_le : ∑' j : ℕ, s (j + 1) ≤ ∑' j : ℕ, lam ^ (j + 1 + 1) * m := by
        have hs1 : Summable (fun j : ℕ ↦ s (j + 1)) := (summable_nat_add_iff 1).mpr hs_summable
        have hm1 : Summable (fun j : ℕ ↦ lam ^ (j + 1 + 1) * m) :=
          (summable_nat_add_iff 1).mpr hm_sum
        exact hs1.tsum_le_tsum
          (fun j ↦ mul_le_mul_of_nonneg_left (hr_lt_m (j + 1 + l)).le (pow_nonneg hlam_pos.le _))
          hm1
      calc ‖∑' j : ℕ, (Q.symm ^ (j + 1)) (r (j + l))‖
          ≤ ∑' j : ℕ, s j := hle_tsum
        _ < ∑' j : ℕ, lam ^ (j + 1) * m := by
            rw [hs_split, hm_split]
            exact add_lt_add_of_lt_of_le hs0_lt hs_tail_le
        _ = m * lamInv1⁻¹ := htsum_m
        _ ≤ εBar (x l) := hm_le
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxl
      let P_rate : ℝ := lam⁻¹ - M / K
      have hP_gt1 : 1 < P_rate := by
        have hMK : M / K = lamInv1 / 2 := by
          dsimp [K]
          field_simp [hM_pos.ne', hlamInv1_pos.ne']
        dsimp [P_rate, lamInv1] at *
        linarith
      have hgrow : ∀ j : ℕ, εBar 0 < ‖x (j + l)‖ ∧ ‖x l‖ ≤ ‖x (j + l)‖ := fun j ↦ by
        induction j with
        | zero => simpa only [zero_add] using And.intro hxl le_rfl
        | succ j ih =>
          have hQx_ge : lam⁻¹ * ‖x (j + l)‖ ≤ ‖Q (x (j + l))‖ := hQ_expand (x (j + l))
          have hQx_gt : εBar 0 < ‖Q (x (j + l))‖ := by
            calc εBar 0 < ‖x (j + l)‖ := ih.1
              _ = 1 * ‖x (j + l)‖ := (one_mul _).symm
              _ ≤ lam⁻¹ * ‖x (j + l)‖ :=
                  mul_le_mul_of_nonneg_right hlam_inv_gt.le (norm_nonneg _)
              _ ≤ ‖Q (x (j + l))‖ := hQx_ge
          have hQx_out : Q (x (j + l)) ∉ Metric.closedBall (0 : Y) (εBar 0) := by
            rw [Metric.mem_closedBall, dist_zero_right, not_le]
            exact hQx_gt
          have hstep_lt : ‖Q (x (j + l)) - x (j + 1 + l)‖ < (M / K) * ‖x (j + l)‖ := by
            have hpo : ‖Q (x (j + l)) - x (j + 1 + l)‖ < δ (Q (x (j + l))) := by
              have hjn := hx_po (j + l)
              rwa [dist_eq_norm, show j + l + 1 = j + 1 + l by omega] at hjn
            have hdivK := hδ_lt_div_K (Q (x (j + l))) hQx_out
            have hnorm_Q : ‖Q (x (j + l))‖ ≤ M * ‖x (j + l)‖ :=
              ((Q : Y →L[ℝ] Y).le_opNorm (x (j + l))).trans
                (mul_le_mul_of_nonneg_right hQ_norm_le (norm_nonneg _))
            calc ‖Q (x (j + l)) - x (j + 1 + l)‖
                < δ (Q (x (j + l))) := hpo
              _ < ‖Q (x (j + l))‖ / K := hdivK
              _ ≤ (M * ‖x (j + l)‖) / K := div_le_div_of_nonneg_right hnorm_Q hK_pos.le
              _ = (M / K) * ‖x (j + l)‖ := by ring
          have htri : ‖Q (x (j + l))‖ ≤
              ‖Q (x (j + l)) - x (j + 1 + l)‖ + ‖x (j + 1 + l)‖ := by
            simpa only [sub_add_cancel] using
              norm_add_le (Q (x (j + l)) - x (j + 1 + l)) (x (j + 1 + l))
          have hnext_gt : P_rate * ‖x (j + l)‖ < ‖x (j + 1 + l)‖ := by
            dsimp [P_rate]
            linarith
          have hnext_ge : ‖x (j + l)‖ < ‖x (j + 1 + l)‖ := by
            have hx_pos : 0 < ‖x (j + l)‖ := lt_trans (εBar.pos 0) ih.1
            calc ‖x (j + l)‖ = 1 * ‖x (j + l)‖ := (one_mul _).symm
              _ < P_rate * ‖x (j + l)‖ := mul_lt_mul_of_pos_right hP_gt1 hx_pos
              _ < ‖x (j + 1 + l)‖ := hnext_gt
          exact ⟨ih.1.trans hnext_ge, ih.2.trans hnext_ge.le⟩
      have hr_le_δ : ∀ j : ℕ, ‖r (j + l)‖ ≤ δ (x l) := fun j ↦ by
        have hnorm_le : ‖x l‖ ≤ ‖Q (x (j + l))‖ := by
          calc ‖x l‖ ≤ ‖x (j + l)‖ := (hgrow j).2
            _ = 1 * ‖x (j + l)‖ := (one_mul _).symm
            _ ≤ lam⁻¹ * ‖x (j + l)‖ :=
                mul_le_mul_of_nonneg_right hlam_inv_gt.le (norm_nonneg _)
            _ ≤ ‖Q (x (j + l))‖ := hQ_expand (x (j + l))
        exact (hr_lt_δ (j + l)).le.trans (hδ_anti (x l) (Q (x (j + l))) hnorm_le)
      have hδ_sum : Summable (fun j : ℕ ↦ lam ^ (j + 1) * δ (x l)) :=
        (hgeom.mul_left (δ (x l) * lam)).congr fun j ↦ by rw [pow_succ']; ring
      have hcancel_inv : (lamInv1 * εBar (x l)) * lamInv1⁻¹ = εBar (x l) := by
        rw [mul_assoc, mul_comm (εBar (x l)), ← mul_assoc, mul_inv_cancel₀ hlamInv1_pos.ne',
          one_mul]
      calc ‖∑' j : ℕ, (Q.symm ^ (j + 1)) (r (j + l))‖
          ≤ ∑' j : ℕ, s j := hle_tsum
        _ ≤ ∑' j : ℕ, lam ^ (j + 1) * δ (x l) :=
            hs_summable.tsum_le_tsum
              (fun j ↦ mul_le_mul_of_nonneg_left (hr_le_δ j) (pow_nonneg hlam_pos.le _))
              hδ_sum
        _ = δ (x l) * lamInv1⁻¹ := by rw [tsum_mul_right, hgeom_shift, mul_comm]
        _ < (lamInv1 * εBar (x l)) * lamInv1⁻¹ :=
            mul_lt_mul_of_pos_right (hδ_lt_εBar (x l)) (inv_pos.mpr hlamInv1_pos)
        _ = εBar (x l) := hcancel_inv
  rw [dist_comm] at hlt_εBar
  simpa only [dist_comm] using hεBar (x l) (Q^[l] xbar) hlt_εBar

end PositiveShadowingContraction

section BackwardAndMain

private theorem hasTopologicalShadowing_of_spectrum_subset_compl_closedBall {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    (L : X ≃L[ℂ] X) (hspec : spectrum ℂ (L : X →L[ℂ] X) ⊆ (Metric.closedBall (0 : ℂ) 1)ᶜ) :
    HasTopologicalShadowing L.toEquiv := by
  have hcomp : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
  have hsymm_spec : spectrum ℂ (L.symm : X →L[ℂ] X) ⊆ Metric.ball (0 : ℂ) 1 :=
    spectrum_symm_subset_ball_of_subset_compl_closedBall L hspec
  obtain ⟨C, lam, hC1, hlam_pos, hlam_lt, hpow⟩ :=
    exists_norm_pow_le_of_spectrum_subset_ball (L.symm : X →L[ℂ] X) hsymm_spec
  let T : X ≃L[ℝ] X := L.restrictScalars ℝ
  have hT_symm_pow : ∀ (n : ℕ) (v : X),
      (T.symm ^ n) v = ((L.symm : X →L[ℂ] X) ^ n) v := fun n v ↦ by
    induction n generalizing v with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', cle_mul_apply, ih, pow_succ', mul_apply_eq_comp]
      rfl
  have hDich : HasDiscreteDichotomyWith T (0 : X →L[ℝ] X) C lam := by
    refine hasDiscreteDichotomyWith_iff.mpr
      ⟨by simp [IsIdempotentElem], Commute.zero_right _, hC1, hlam_pos, hlam_lt,
        fun n v ↦ ?_, fun n v ↦ ?_⟩
    · simp only [zero_apply, map_zero, norm_zero]
      positivity
    · rw [zero_apply, sub_zero, hT_symm_pow n v]
      exact (ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right (hpow n) (norm_nonneg v))
  have hfin_real_X : FiniteDimensional ℝ X := Module.Finite.trans ℂ X
  have hfin_adapted : FiniteDimensional ℝ (MatherAdaptedSpace hDich) :=
    Module.Finite.equiv (matherAdaptedLinearEquiv hDich)
  have hproper : ProperSpace (MatherAdaptedSpace hDich) := FiniteDimensional.proper ℝ _
  let Q : MatherAdaptedSpace hDich ≃L[ℝ] MatherAdaptedSpace hDich := matherAdaptedLiftCLE hDich
  have hQ_symm_le : ∀ y : MatherAdaptedSpace hDich, ‖Q.symm y‖ ≤ lam * ‖y‖ := fun y ↦ by
    have hstep := matherAdaptedNorm_symm_apply_sub_proj_le hDich le_rfl y.val
    rw [matherAdaptedSpace_norm_eq, matherAdaptedSpace_norm_eq,
      matherAdaptedLiftCLE_symm_apply_val]
    simpa only [zero_apply, sub_zero] using hstep
  have hQ_pos : HasTopologicalPositiveShadowing Q :=
    hasTopologicalPositiveShadowing_of_symm_contract Q hlam_pos hlam_lt hQ_symm_le
  have hQ_ts : HasTopologicalShadowing Q.toEquiv :=
    (hasTopologicalShadowing_iff_hasTopologicalPositiveShadowing Q.toHomeomorph).mpr hQ_pos
  have hconj_eq : (((matherAdaptedLinearEquiv hDich).toEquiv.symm.symm.trans Q.toEquiv).trans
      (matherAdaptedLinearEquiv hDich).toEquiv.symm) = L.toEquiv := by
    have hT_eq : T.toEquiv = L.toEquiv := by ext x; rfl
    exact (matherAdaptedLiftCLE_conj_eq hDich).trans hT_eq
  rw [← hconj_eq]
  exact (hasTopologicalShadowing_conj_iff_of_isLipeomorphism
    (isLipeomorphism_matherAdaptedEquiv hDich).symm Q.toEquiv).mpr hQ_ts

end BackwardAndMain

/-- A continuous linear automorphism `L : X ≃L[ℂ] X` of a finite-dimensional complex normed space
has the topological shadowing property if and only if its spectrum lies either inside the open
unit disk `Metric.ball 0 1` or outside the closed unit disk `(Metric.closedBall 0 1)ᶜ`. -/
theorem finiteDimensional_hasTopologicalShadowing_iff {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    (L : X ≃L[ℂ] X) :
    HasTopologicalShadowing L.toEquiv ↔
      spectrum ℂ (L : X →L[ℂ] X) ⊆ Metric.ball (0 : ℂ) 1 ∨
        spectrum ℂ (L : X →L[ℂ] X) ⊆ (Metric.closedBall (0 : ℂ) 1)ᶜ := by
  refine ⟨fun hs ↦ spectrum_subset_of_hasTopologicalShadowing hs, fun hspec ↦ ?_⟩
  rcases hspec with hball | hcompl
  · have hsymm : spectrum ℂ (L.symm : X →L[ℂ] X) ⊆ (Metric.closedBall (0 : ℂ) 1)ᶜ :=
      spectrum_symm_subset_compl_closedBall_of_subset_ball L hball
    have hts_symm : HasTopologicalShadowing L.symm.toEquiv :=
      hasTopologicalShadowing_of_spectrum_subset_compl_closedBall L.symm hsymm
    exact (hasTopologicalShadowing_symm_iff L.toHomeomorph).mp hts_symm
  · exact hasTopologicalShadowing_of_spectrum_subset_compl_closedBall L hcompl

end Papers.arxiv_2608_12862
