module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suki Shergill and JF Williams,
   "Energy-rate equidistribution for adaptive SSAV--BDF2 integration of gradient flows",
   arXiv:2610.30454 (v1), https://arxiv.org/abs/2610.30454v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30454.Equidistribution
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.UniformSpace.Compact

/-!
# Discrete Asymptotic Minimax Equidistribution and Mesh-Regularity Sharpness

This module formalizes the discrete minimax equidistribution and mesh-regularity theory of
Section 3.2 of Shergill and Williams, *Energy-rate
equidistribution for adaptive SSAV--BDF2 integration of gradient flows* (`arXiv:2610.30454v1`),
building on `Papers.arxiv-2610.30454.Equidistribution`: the continuous mesh flux and its minimax
characterization (`\eqref{eq:continuous-equidist}`), the sharp $O(N^{-2})$ discrete asymptotic
expansion for $C^2$ mesh maps and $o(N^{-1})$ leading-order limit for $C^1$ mesh maps
(`\label{prop:equidist-optimal}`, `\eqref{eq:minimax-value}`), and a Hilbert-space gradient-flow
counterexample showing that $C^1$ mesh regularity alone does not yield an $O(N^{-2})$ remainder.

## Main declarations

* `Papers.arxiv_2610_30454.meshFlux`, `Papers.arxiv_2610_30454.meshFluxSup`,
  `Papers.arxiv_2610_30454.maxSymEnergyDiscrepancy`,
  `Papers.arxiv_2610_30454.meshFluxSup_eq_sSup_Icc`,
  `Papers.arxiv_2610_30454.integral_meshFlux_eq_monitorTotal`,
  `Papers.arxiv_2610_30454.monitorTotal_le_meshFluxSup`,
  `Papers.arxiv_2610_30454.meshFluxSup_eq_monitorTotal_iff`,
  `Papers.arxiv_2610_30454.meshFluxSup_equidistMeshMap`,
  `Papers.arxiv_2610_30454.monitorTotal_abs_derivWithin_of_nonpos`: continuous mesh flux,
  conservation under
  reparametrization, and minimax optimality of `equidistMeshMap`.
* `Papers.arxiv_2610_30454.exists_maxSymEnergyDiscrepancy_sub_le_inv_sq`,
  `Papers.arxiv_2610_30454.exists_maxSymEnergyDiscrepancy_equidistMeshMap_sub_le`,
  `Papers.arxiv_2610_30454.tendsto_mul_maxSymEnergyDiscrepancy`,
  `Papers.arxiv_2610_30454.not_bigO_inv_sq_maxSymEnergyDiscrepancy_c1_witness`: discrete
  $O(N^{-2})$ minimax
  expansion under $C^2$ meshes, $o(N^{-1})$ limit under $C^1$ meshes, and the Hilbert-space
  counterexample to $O(N^{-2})$ under $C^1$-only mesh regularity.

## Source correspondence

* `\label{prop:equidist-optimal}`, `\eqref{eq:continuous-equidist}`, `\eqref{eq:minimax-value}`:
  `meshFlux`, `meshFluxSup`, `maxSymEnergyDiscrepancy`, `meshFluxSup_eq_sSup_Icc`,
  `integral_meshFlux_eq_monitorTotal`, `monitorTotal_le_meshFluxSup`,
  `meshFluxSup_eq_monitorTotal_iff`, `meshFluxSup_equidistMeshMap`,
  `monitorTotal_abs_derivWithin_of_nonpos`, `exists_maxSymEnergyDiscrepancy_sub_le_inv_sq`,
  `exists_maxSymEnergyDiscrepancy_equidistMeshMap_sub_le`, `tendsto_mul_maxSymEnergyDiscrepancy`,
  `not_bigO_inv_sq_maxSymEnergyDiscrepancy_c1_witness`.

## Formalization Notes

* In `\label{prop:equidist-optimal}` (`arXiv:2610.30454v1`, lines 578--590), the mesh map
  $t : [0, 1] \to [0, T]$ is assumed $C^1$, while the intermediate step expansion
  $t_{n+1} - t_n = N^{-1} t'(\xi_n) + O(N^{-2})$ (lines 547--550) and the stated $O(N^{-2})$
  remainder in the discrete maximum discrepancy require $C^2$ (or $C^{1,1}$) regularity of $t$
  (which holds automatically for the optimal equidistributing map when $E \in C^2([0, T])$ and
  $|\dot E| > 0$). For general $C^1$ strictly increasing mesh maps, the leading-order asymptotic
  limit $N \max_n |E_{\mathrm{sym}}^n - E(u(t_n))| \to \frac{1}{2}\|g(t)t'\|_{L^\infty(0,1)}$ holds
  (`tendsto_mul_maxSymEnergyDiscrepancy`), whereas an $O(N^{-2})$ remainder need not hold, as
  witnessed on any nontrivial real Hilbert space by
  `not_bigO_inv_sq_maxSymEnergyDiscrepancy_c1_witness`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace Papers.arxiv_2610_30454

/-! ### Asymptotic Minimax Equidistribution and Mesh-Regularity Sharpness -/

section AsymptoticMinimax

/-- Continuous mesh flux `q(ξ) = g(t(ξ)) * derivWithin t [0, 1] ξ`. -/
noncomputable def meshFlux (g t : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  g (t ξ) * derivWithin t (Icc 0 1) ξ

theorem meshFlux_def (g t : ℝ → ℝ) (ξ : ℝ) :
    meshFlux g t ξ = g (t ξ) * derivWithin t (Icc 0 1) ξ :=
  rfl

/-- Essential supremum of `meshFlux g t` over `(0, 1)`, written `sSup (meshFlux g t '' Ioo 0 1)`
(`\eqref{eq:continuous-equidist}`). -/
noncomputable def meshFluxSup (g t : ℝ → ℝ) : ℝ :=
  sSup (meshFlux g t '' Ioo 0 1)

theorem meshFluxSup_def (g t : ℝ → ℝ) :
    meshFluxSup g t = sSup (meshFlux g t '' Ioo 0 1) :=
  rfl

/-- Discrete maximum symmetric-energy discrepancy over an `N`-step mesh induced by `t(n / N)`:
`max_{1 ≤ n ≤ N} |symEnergy E (u (t (n / N))) (u (t ((n - 1) / N))) - E (u (t (n / N)))|`,
defaulting to `0` when `N = 0`. -/
noncomputable def maxSymEnergyDiscrepancy {X : Type*} [AddCommGroup X]
    (E : X → ℝ) (u : ℝ → X) (t : ℝ → ℝ) (N : ℕ) : ℝ :=
  if hN : 1 ≤ N then
    (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN) fun n ↦
      |symEnergy E (u (t ((n : ℝ) / N))) (u (t (((n - 1 : ℕ) : ℝ) / N))) -
        E (u (t ((n : ℝ) / N)))|
  else 0

theorem maxSymEnergyDiscrepancy_def {X : Type*} [AddCommGroup X]
    (E : X → ℝ) (u : ℝ → X) (t : ℝ → ℝ) (N : ℕ) :
    maxSymEnergyDiscrepancy E u t N =
      if hN : 1 ≤ N then
        (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN) fun n ↦
          |symEnergy E (u (t ((n : ℝ) / N))) (u (t (((n - 1 : ℕ) : ℝ) / N))) -
            E (u (t ((n : ℝ) / N)))|
      else 0 :=
  rfl

@[simp, grind =]
theorem maxSymEnergyDiscrepancy_zero {X : Type*} [AddCommGroup X]
    (E : X → ℝ) (u : ℝ → X) (t : ℝ → ℝ) :
    maxSymEnergyDiscrepancy E u t 0 = 0 := by
  simp [maxSymEnergyDiscrepancy_def]

private lemma maxSymEnergyDiscrepancy_of_one_le {X : Type*} [AddCommGroup X]
    {E : X → ℝ} {u : ℝ → X} {t : ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N) :
    maxSymEnergyDiscrepancy E u t N =
      (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN) fun n ↦
        |symEnergy E (u (t ((n : ℝ) / N))) (u (t (((n - 1 : ℕ) : ℝ) / N))) -
          E (u (t ((n : ℝ) / N)))| := by
  rw [maxSymEnergyDiscrepancy_def]; split_ifs; rfl

private lemma mapsTo_mesh_Icc {T : ℝ} {t : ℝ → ℝ} (ht_mono : StrictMonoOn t (Icc 0 1))
    (ht0 : t 0 = 0) (ht1 : t 1 = T) : MapsTo t (Icc 0 1) (Icc 0 T) := fun _ hξ ↦
  ⟨ht0 ▸ ht_mono.monotoneOn (left_mem_Icc.mpr zero_le_one) hξ hξ.1,
    ht1 ▸ ht_mono.monotoneOn hξ (right_mem_Icc.mpr zero_le_one) hξ.2⟩

private lemma continuousOn_meshFlux {g t : ℝ → ℝ} {T : ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (ht : ContDiffOn ℝ 1 t (Icc 0 1))
    (ht_mono : StrictMonoOn t (Icc 0 1)) (ht0 : t 0 = 0) (ht1 : t 1 = T) :
    ContinuousOn (meshFlux g t) (Icc 0 1) :=
  (hg.comp ht.continuousOn (mapsTo_mesh_Icc ht_mono ht0 ht1)).mul
    (ht.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)

/-- When `g` is continuous on `[0, T]` and `t` is `C¹` and strictly increasing on `[0, 1]` with
`t 0 = 0`, `t 1 = T`, `meshFluxSup g t` coincides with `sSup (meshFlux g t '' Icc 0 1)`. -/
theorem meshFluxSup_eq_sSup_Icc {g t : ℝ → ℝ} {T : ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (ht : ContDiffOn ℝ 1 t (Icc 0 1))
    (ht_mono : StrictMonoOn t (Icc 0 1)) (ht0 : t 0 = 0) (ht1 : t 1 = T) :
    meshFluxSup g t = sSup (meshFlux g t '' Icc 0 1) := by
  have hcont := continuousOn_meshFlux hg ht ht_mono ht0 ht1
  have hbdd_cc : BddAbove (meshFlux g t '' Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  have hbdd_oo : BddAbove (meshFlux g t '' Ioo (0 : ℝ) 1) :=
    hbdd_cc.mono (image_mono Ioo_subset_Icc_self)
  apply le_antisymm
  · exact csSup_le_csSup hbdd_cc ⟨meshFlux g t (1 / 2), ⟨1 / 2, by norm_num, rfl⟩⟩
      (image_mono Ioo_subset_Icc_self)
  · refine csSup_le ⟨meshFlux g t 0, ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩⟩ ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    by_contra! hlt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hcont ξ hξ) _
      (half_pos (sub_pos.mpr hlt))
    set d : ℝ := min (δ / 2) (1 / 4)
    have hd_pos : 0 < d := lt_min (half_pos hδ_pos) (by positivity)
    have hd_le : d ≤ 1 / 4 := min_le_right _ _
    have hd_lt : d < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    set η : ℝ := if ξ ≤ 1 / 2 then ξ + d else ξ - d
    have hη_oo : η ∈ Ioo (0 : ℝ) 1 := by
      dsimp only [η]; split_ifs <;> exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    have hdist : dist η ξ < δ := by
      dsimp only [η]; split_ifs <;>
        · rw [Real.dist_eq]; simp only [add_sub_cancel_left, sub_sub_cancel_left, abs_neg,
            abs_of_pos hd_pos]; exact hd_lt
    have hval := hδ (Ioo_subset_Icc_self hη_oo) hdist
    rw [Real.dist_eq] at hval
    have hle_M : meshFlux g t η ≤ meshFluxSup g t := le_csSup hbdd_oo ⟨η, hη_oo, rfl⟩
    linarith [(abs_lt.mp hval).1]

/-- **Change-of-variables conservation for `meshFlux`**: for continuous `g` on `[0, T]` and any
`C¹` strictly increasing mesh map `t` with `t 0 = 0`, `t 1 = T`,
`∫ ξ in 0..1, meshFlux g t ξ = monitorTotal g T`. -/
theorem integral_meshFlux_eq_monitorTotal {g t : ℝ → ℝ} {T : ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (ht : ContDiffOn ℝ 1 t (Icc 0 1))
    (ht_mono : StrictMonoOn t (Icc 0 1)) (ht0 : t 0 = 0) (ht1 : t 1 = T) :
    ∫ ξ in (0 : ℝ)..1, meshFlux g t ξ = monitorTotal g T := by
  have ht_diff : DifferentiableOn ℝ t (Icc 0 1) := ht.differentiableOn one_ne_zero
  have ht_oo : ∀ ξ ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
      HasDerivWithinAt t (derivWithin t (Icc 0 1) ξ) (Ioi ξ) ξ := fun ξ hξ ↦ by
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hξ
    exact ((ht_diff ξ (Ioo_subset_Icc_self hξ)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hξ.1 hξ.2)).hasDerivWithinAt
  have hsub := intervalIntegral.integral_comp_mul_deriv''
    (by simpa [uIcc_of_le zero_le_one] using ht.continuousOn) ht_oo
    (by simpa [uIcc_of_le zero_le_one] using
      ht.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
    (by rw [uIcc_of_le zero_le_one]; exact hg.mono ((mapsTo_mesh_Icc ht_mono ht0 ht1).image_subset))
  rwa [ht0, ht1, ← monitorTotal_def] at hsub

/-- **Minimax lower bound**: `monitorTotal g T ≤ meshFluxSup g t` for every `C¹` strictly
increasing mesh map `t` with `t 0 = 0` and `t 1 = T`. -/
theorem monitorTotal_le_meshFluxSup {g t : ℝ → ℝ} {T : ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (ht : ContDiffOn ℝ 1 t (Icc 0 1))
    (ht_mono : StrictMonoOn t (Icc 0 1)) (ht0 : t 0 = 0) (ht1 : t 1 = T) :
    monitorTotal g T ≤ meshFluxSup g t := by
  rw [← integral_meshFlux_eq_monitorTotal hg ht ht_mono ht0 ht1,
    meshFluxSup_eq_sSup_Icc hg ht ht_mono ht0 ht1]
  have hcont := continuousOn_meshFlux hg ht ht_mono ht0 ht1
  have hbdd := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  have hconst : IntervalIntegrable (fun _ : ℝ ↦ sSup (meshFlux g t '' Icc 0 1)) volume 0 1 :=
    intervalIntegrable_const
  simpa using intervalIntegral.integral_mono_on zero_le_one
    (hcont.intervalIntegrable_of_Icc zero_le_one) hconst
    fun ξ hξ ↦ le_csSup hbdd ⟨ξ, hξ, rfl⟩

/-- **Minimax optimality characterization** (`\eqref{eq:continuous-equidist}`): among `C¹` strictly
increasing mesh maps `t` with `t 0 = 0` and `t 1 = T`, `meshFluxSup g t = monitorTotal g T` holds
if and only if `IsEquidistributing g T t`. -/
theorem meshFluxSup_eq_monitorTotal_iff {g t : ℝ → ℝ} {T : ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (ht : ContDiffOn ℝ 1 t (Icc 0 1))
    (ht_mono : StrictMonoOn t (Icc 0 1)) (ht0 : t 0 = 0) (ht1 : t 1 = T) :
    meshFluxSup g t = monitorTotal g T ↔ IsEquidistributing g T t := by
  have hcont := continuousOn_meshFlux hg ht ht_mono ht0 ht1
  have hbdd := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  rw [meshFluxSup_eq_sSup_Icc hg ht ht_mono ht0 ht1]
  constructor
  · intro hsup
    refine ⟨ht0, ht1, ht_mono, fun ξ₀ hξ₀ ↦ ?_⟩
    have hle : ∀ ξ ∈ Icc (0 : ℝ) 1, meshFlux g t ξ ≤ monitorTotal g T := fun ξ hξ ↦
      hsup ▸ le_csSup hbdd ⟨ξ, hξ, rfl⟩
    by_contra hne
    set ε : ℝ := (monitorTotal g T - meshFlux g t ξ₀) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr (lt_of_le_of_ne (hle ξ₀ hξ₀) hne))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hcont ξ₀ hξ₀) ε hε
    set a : ℝ := max 0 (ξ₀ - δ / 2)
    set b : ℝ := min 1 (ξ₀ + δ / 2)
    have hab : a < b := by
      dsimp only [a, b]
      rcases lt_or_ge (ξ₀ - δ / 2) 0 with h1 | h1
      · rw [max_eq_left h1.le]; exact lt_min zero_lt_one (by linarith [hξ₀.1])
      · rw [max_eq_right h1]; exact lt_min (by linarith [hξ₀.2]) (by linarith)
    have ha0 : 0 ≤ a := le_max_left _ _
    have hb1 : b ≤ 1 := min_le_left _ _
    have hint : IntervalIntegrable (meshFlux g t) volume 0 1 :=
      hcont.intervalIntegrable_of_Icc zero_le_one
    have hint1 : IntervalIntegrable (meshFlux g t) volume 0 a :=
      hint.mono_set (uIcc_subset_uIcc_left
        (by rw [uIcc_of_le zero_le_one]; exact ⟨ha0, hab.le.trans hb1⟩))
    have hint2 : IntervalIntegrable (meshFlux g t) volume a b :=
      hint.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le zero_le_one]; exact ⟨ha0, hab.le.trans hb1⟩)
        (by rw [uIcc_of_le zero_le_one]; exact ⟨ha0.trans hab.le, hb1⟩))
    have hint3 : IntervalIntegrable (meshFlux g t) volume b 1 :=
      hint.mono_set (uIcc_subset_uIcc_right
        (by rw [uIcc_of_le zero_le_one]; exact ⟨ha0.trans hab.le, hb1⟩))
    have hsub_ab : ∀ ξ ∈ Icc a b, meshFlux g t ξ ≤ monitorTotal g T - ε := fun ξ hξ ↦ by
      have hd := hδ ⟨ha0.trans hξ.1, hξ.2.trans hb1⟩ (by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [(le_max_right 0 (ξ₀ - δ / 2)).trans hξ.1],
          by linarith [hξ.2.trans (min_le_right 1 (ξ₀ + δ / 2))]⟩)
      rw [Real.dist_eq] at hd; dsimp only [ε] at hd ⊢; linarith [(abs_lt.mp hd).2]
    have hi1 : ∫ ξ in (0 : ℝ)..a, meshFlux g t ξ ≤ (a - 0) * monitorTotal g T := by
      simpa using intervalIntegral.integral_mono_on ha0 hint1 intervalIntegrable_const
        fun ξ hξ ↦ hle ξ ⟨hξ.1, hξ.2.trans (hab.le.trans hb1)⟩
    have hi2 : ∫ ξ in a..b, meshFlux g t ξ ≤ (b - a) * (monitorTotal g T - ε) := by
      have hm := intervalIntegral.integral_mono_on hab.le hint2
        (intervalIntegrable_const (c := monitorTotal g T - ε)) hsub_ab
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      exact hm
    have hi3 : ∫ ξ in b..1, meshFlux g t ξ ≤ (1 - b) * monitorTotal g T := by
      simpa using intervalIntegral.integral_mono_on hb1 hint3 intervalIntegrable_const
        fun ξ hξ ↦ hle ξ ⟨(ha0.trans hab.le).trans hξ.1, hξ.2⟩
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3
    have htot := integral_meshFlux_eq_monitorTotal hg ht ht_mono ht0 ht1
    linarith [mul_pos (sub_pos.mpr hab) hε]
  · rintro ⟨_, _, _, heq⟩
    have himg : meshFlux g t '' Icc (0 : ℝ) 1 = {monitorTotal g T} := by
      ext y; simp only [mem_image, mem_singleton_iff]
      exact ⟨fun ⟨ξ, hξ, hy⟩ ↦ hy ▸ heq ξ hξ, fun hy ↦
        ⟨0, left_mem_Icc.mpr zero_le_one, (heq 0 (left_mem_Icc.mpr zero_le_one)).trans hy.symm⟩⟩
    rw [himg, csSup_singleton]

/-- The canonical equidistributing map `equidistMeshMap g T` achieves `monitorTotal g T`. -/
theorem meshFluxSup_equidistMeshMap {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hg : ContinuousOn g (Icc 0 T)) (hpos : ∀ s ∈ Icc 0 T, 0 < g s) :
    meshFluxSup g (equidistMeshMap g T) = monitorTotal g T :=
  (meshFluxSup_eq_monitorTotal_iff hg (contDiffOn_one_equidistMeshMap hT hg hpos)
    (strictMonoOn_equidistMeshMap hT hg hpos) (equidistMeshMap_zero hT hg hpos)
    (equidistMeshMap_one hT hg hpos)).mpr (isEquidistributing_equidistMeshMap hT hg hpos)

/-- **Monotone-decaying energy minimax value** (`\eqref{eq:minimax-value}`): if `e : ℝ → ℝ` is `C¹`
on `[0, T]` (`0 < T`) with nonpositive derivative `(e)' ≤ 0` everywhere on `[0, T]`, then
`monitorTotal (fun s ↦ |derivWithin e (Icc 0 T) s|) T = e 0 - e T`, so the optimal leading-order
value is `(e 0 - e T) / (2 * N)`. -/
theorem monitorTotal_abs_derivWithin_of_nonpos {e : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (he : ContDiffOn ℝ 1 e (Icc 0 T))
    (hnonpos : ∀ s ∈ Icc 0 T, derivWithin e (Icc 0 T) s ≤ 0) :
    monitorTotal (fun s ↦ |derivWithin e (Icc 0 T) s|) T = e 0 - e T ∧
      ∀ N : ℕ, (1 / (2 * (N : ℝ))) * monitorTotal (fun s ↦ |derivWithin e (Icc 0 T) s|) T =
        (e 0 - e T) / (2 * (N : ℝ)) := by
  have he_diff := he.differentiableOn one_ne_zero
  have hcongr : ∫ s in (0 : ℝ)..T, |derivWithin e (Icc 0 T) s| =
      ∫ s in (0 : ℝ)..T, -derivWithin e (Icc 0 T) s :=
    intervalIntegral.integral_congr fun s hs ↦ abs_of_nonpos (hnonpos s (uIcc_of_le hT.le ▸ hs))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
    (f := fun r ↦ -e r) he.continuousOn.neg
    (fun s hs ↦ ((he_diff s (Ioo_subset_Icc_self hs)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)).neg)
    ((he.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl).neg.intervalIntegrable_of_Icc hT.le)
  have htot : monitorTotal (fun s ↦ |derivWithin e (Icc 0 T) s|) T = e 0 - e T := by
    rw [monitorTotal_def, hcongr, hftc]; ring
  exact ⟨htot, fun N ↦ by rw [htot]; ring⟩

private lemma finset_sup_sub_le_of_pointwise {N : ℕ} (hN : 1 ≤ N) {a b : ℕ → ℝ} {S R : ℝ}
    (hb_le : ∀ n ∈ Finset.Icc 1 N, b n ≤ S)
    (hdiff : ∀ n ∈ Finset.Icc 1 N, |a n - b n| ≤ R)
    (happrox : ∃ n ∈ Finset.Icc 1 N, S - R ≤ b n) :
    |(Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN) a - S| ≤ 2 * R := by
  have hR_nn : 0 ≤ R := (abs_nonneg _).trans (hdiff 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩))
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · obtain ⟨n₀, hn₀, hbn₀⟩ := happrox
    have hsup_ge := Finset.le_sup' a hn₀
    linarith [(abs_le.mp (hdiff n₀ hn₀)).1]
  · have hsup_le : (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN) a ≤ S + R :=
      Finset.sup'_le (Finset.nonempty_Icc.mpr hN) a fun n hn ↦ by
        linarith [(abs_le.mp (hdiff n hn)).2, hb_le n hn]
    linarith

private lemma exists_grid_node_close {N : ℕ} (hN : 1 ≤ N) {ξ : ℝ} (hξ : ξ ∈ Icc (0 : ℝ) 1) :
    ∃ n ∈ Finset.Icc 1 N, (n : ℝ) / N ∈ Icc (0 : ℝ) 1 ∧ |(n : ℝ) / N - ξ| ≤ 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set n : ℕ := min N (max 1 ⌈ξ * N⌉₊)
  have hn_mem : n ∈ Finset.Icc 1 N :=
    Finset.mem_Icc.mpr ⟨le_min hN (le_max_left _ _), min_le_left _ _⟩
  have hn_Icc : (n : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le,
      (div_le_one hN_pos).mpr (by exact_mod_cast min_le_left N (max 1 ⌈ξ * N⌉₊))⟩
  have hn_le : (n : ℝ) ≤ ξ * N + 1 := by
    have hceil_lt := (Nat.ceil_lt_add_one (mul_nonneg hξ.1 hN_pos.le)).le
    have hmax_le : ((max 1 ⌈ξ * N⌉₊ : ℕ) : ℝ) ≤ ξ * N + 1 := by
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith [mul_nonneg hξ.1 hN_pos.le]) hceil_lt
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans hmax_le
  have hn_ge : ξ * N ≤ n := by
    dsimp only [n]; rw [Nat.cast_min]
    exact le_min (by nlinarith [hξ.2, hN_pos])
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
  refine ⟨n, hn_mem, hn_Icc, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hdiv := div_le_div_of_nonneg_right (show -1 ≤ (n : ℝ) - ξ * N by linarith) hN_pos.le
    field_simp [hN_pos.ne'] at hdiv ⊢; linarith
  · have hdiv := div_le_div_of_nonneg_right (show (n : ℝ) - ξ * N ≤ 1 by linarith) hN_pos.le
    field_simp [hN_pos.ne'] at hdiv ⊢; linarith

private lemma grid_node_interval_props {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    ((n - 1 : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 ∧ (n : ℝ) / N ∈ Icc (0 : ℝ) 1 ∧
      (n : ℝ) / N - ((n - 1 : ℕ) : ℝ) / N = 1 / (N : ℝ) ∧
      ((n - 1 : ℕ) : ℝ) / N < (n : ℝ) / N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h1 : ((n - 1 : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le,
    (div_le_one hN_pos).mpr (by exact_mod_cast (Nat.sub_le n 1).trans hnN)⟩
  have h2 : (n : ℝ) / N ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le,
    (div_le_one hN_pos).mpr (by exact_mod_cast hnN)⟩
  have h3 : (n : ℝ) / N - ((n - 1 : ℕ) : ℝ) / N = 1 / (N : ℝ) := by
    rw [Nat.cast_sub hn1, Nat.cast_one]; field_simp [hN_pos.ne']; ring
  exact ⟨h1, h2, h3, by linarith [div_pos one_pos hN_pos]⟩

private lemma abs_sub_le_of_derivWithin_le {f : ℝ → ℝ} {b C x y : ℝ}
    (hf : DifferentiableOn ℝ f (Icc 0 b))
    (hC : ∀ s ∈ Icc 0 b, |derivWithin f (Icc 0 b) s| ≤ C)
    (hx : x ∈ Icc 0 b) (hy : y ∈ Icc 0 b) :
    |f x - f y| ≤ C * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (f x), abs_sub_comm x]; exact this hy hx (le_of_not_ge hxy)
  have hm := norm_sub_le_of_derivWithin_le hf (fun s hs ↦ by simpa [Real.norm_eq_abs] using hC s hs)
    hx hy hxy
  rw [Real.norm_eq_abs, abs_sub_comm] at hm
  rwa [abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr hxy)]

/-- **Sharp `C²` asymptotic minimax expansion**: along a `C²`
trajectory `u : [0, T] → X` (`0 < T`) with energy `E` that is `C²` with bounded second Fréchet
derivative on an open neighborhood `U` of `u([0, T])`, any `C²` strictly increasing mesh map
`t : [0, 1] → [0, T]` with `t 0 = 0`, `t 1 = T` satisfies
`|maxSymEnergyDiscrepancy E u t N - (1 / (2 * N)) * meshFluxSup g t| ≤ C / N²` for all sufficiently
large `N`. -/
theorem exists_maxSymEnergyDiscrepancy_sub_le_inv_sq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {E : X → ℝ} {u : ℝ → X} {U : Set X} {t : ℝ → ℝ} {T M₂ : ℝ}
    (hT : 0 < T) (hu : ContDiffOn ℝ 2 u (Icc 0 T)) (hU : IsOpen U) (huU : u '' Icc 0 T ⊆ U)
    (hE : ContDiffOn ℝ 2 E U) (hM₂ : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ E) x‖ ≤ M₂)
    (ht : ContDiffOn ℝ 2 t (Icc 0 1)) (ht_mono : StrictMonoOn t (Icc 0 1))
    (ht0 : t 0 = 0) (ht1 : t 1 = T) :
    ∃ N₀ : ℕ, ∃ C ≥ 0, ∀ N ≥ max 1 N₀,
      |maxSymEnergyDiscrepancy E u t N -
          (1 / (2 * (N : ℝ))) * meshFluxSup (fun s ↦ |derivWithin (E ∘ u) (Icc 0 T) s|) t| ≤
        C / (N : ℝ) ^ 2 := by
  obtain ⟨h₀, hh₀_pos, C₀, hC₀_nn, hlink⟩ :=
    exists_symEnergy_dissipation_linkage hT hu hU huU hE hM₂
  set g : ℝ → ℝ := fun s ↦ |derivWithin (E ∘ u) (Icc 0 T) s|
  have he_cd : ContDiffOn ℝ 2 (E ∘ u) (Icc 0 T) := hE.comp hu (mapsTo_iff_image_subset.mpr huU)
  have he'_cd : ContDiffOn ℝ 1 (derivWithin (E ∘ u) (Icc 0 T)) (Icc 0 T) :=
    he_cd.derivWithin (uniqueDiffOn_Icc hT) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le)
    (continuous_abs.comp_continuousOn
      (he'_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl))
  set Lg : ℝ := |derivWithin (derivWithin (E ∘ u) (Icc 0 T)) (Icc 0 T) s₀|
  have hLg_nn : 0 ≤ Lg := abs_nonneg _
  have hLg : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, |g x - g y| ≤ Lg * |x - y| := fun x hx y hy ↦
    (abs_abs_sub_abs_le _ _).trans (abs_sub_le_of_derivWithin_le
      (he'_cd.differentiableOn one_ne_zero) (fun _ hs ↦ isMaxOn_iff.mp hs₀ _ hs) hx hy)
  have hg_cont : ContinuousOn g (Icc 0 T) := continuous_abs.comp_continuousOn he'_cd.continuousOn
  have ht1_cd : ContDiffOn ℝ 1 t (Icc 0 1) := ht.of_le (by norm_num)
  have ht'_cd : ContDiffOn ℝ 1 (derivWithin t (Icc 0 1)) (Icc 0 1) :=
    ht.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  obtain ⟨ξ₁, _, hT₁_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (continuous_abs.comp_continuousOn ht'_cd.continuousOn)
  obtain ⟨ξ₂, _, hT₂_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (continuous_abs.comp_continuousOn
      (ht'_cd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl))
  obtain ⟨s_g, _, hG_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hg_cont
  set T₁ : ℝ := |derivWithin t (Icc 0 1) ξ₁| + 1
  set T₂ : ℝ := |derivWithin (derivWithin t (Icc 0 1)) (Icc 0 1) ξ₂|
  set G_max : ℝ := g s_g
  have hT₁_pos : 0 < T₁ := by positivity
  have hT₂_nn : 0 ≤ T₂ := abs_nonneg _
  have hG_nn : 0 ≤ G_max := (abs_nonneg _).trans (isMaxOn_iff.mp hG_max 0 (left_mem_Icc.mpr hT.le))
  have hT₁ : ∀ ξ ∈ Icc (0 : ℝ) 1, |derivWithin t (Icc 0 1) ξ| ≤ T₁ := fun ξ hξ ↦ by
    have hmax := isMaxOn_iff.mp hT₁_max ξ hξ
    dsimp only [Function.comp_apply] at hmax
    dsimp only [T₁]; linarith
  have hT₂ : ∀ ξ ∈ Icc (0 : ℝ) 1, |derivWithin (derivWithin t (Icc 0 1)) (Icc 0 1) ξ| ≤ T₂ :=
    fun ξ hξ ↦ isMaxOn_iff.mp hT₂_max ξ hξ
  have hmaps := mapsTo_mesh_Icc ht_mono ht0 ht1
  set Lq : ℝ := Lg * T₁ ^ 2 + G_max * T₂
  have hLq_nn : 0 ≤ Lq := by positivity
  have hq_lip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |meshFlux g t x - meshFlux g t y| ≤ Lq * |x - y| := fun x hx y hy ↦ by
    have htxy := abs_sub_le_of_derivWithin_le (ht1_cd.differentiableOn one_ne_zero) hT₁ hx hy
    have ht'xy := abs_sub_le_of_derivWithin_le (ht'_cd.differentiableOn one_ne_zero) hT₂ hx hy
    have hgxy : |g (t x) - g (t y)| ≤ Lg * T₁ * |x - y| :=
      (hLg _ (hmaps hx) _ (hmaps hy)).trans (by
        calc Lg * |t x - t y| ≤ Lg * (T₁ * |x - y|) := by gcongr
          _ = Lg * T₁ * |x - y| := by ring)
    calc
      |meshFlux g t x - meshFlux g t y|
          = |(g (t x) - g (t y)) * derivWithin t (Icc 0 1) x +
              g (t y) * (derivWithin t (Icc 0 1) x - derivWithin t (Icc 0 1) y)| := by
            simp only [meshFlux_def]; ring_nf
      _ ≤ |g (t x) - g (t y)| * |derivWithin t (Icc 0 1) x| +
          |g (t y)| * |derivWithin t (Icc 0 1) x - derivWithin t (Icc 0 1) y| := by
            simpa only [abs_mul] using abs_add_le
              ((g (t x) - g (t y)) * derivWithin t (Icc 0 1) x)
              (g (t y) * (derivWithin t (Icc 0 1) x - derivWithin t (Icc 0 1) y))
      _ ≤ (Lg * T₁ * |x - y|) * T₁ + G_max * (T₂ * |x - y|) := by
            gcongr
            · exact hT₁ x hx
            · rw [abs_of_nonneg (abs_nonneg _)]; exact isMaxOn_iff.mp hG_max _ (hmaps hy)
      _ = Lq * |x - y| := by dsimp only [Lq]; ring
  set R_const : ℝ := C₀ * T₁ ^ 2 + (1 / 4) * G_max * T₂ + (1 / 2) * Lq
  set N₀ : ℕ := ⌈T₁ / h₀⌉₊ + 1
  refine ⟨N₀, 2 * R_const, by positivity, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left 1 N₀).trans hN
  have hNN₀ : N₀ ≤ N := (le_max_right 1 N₀).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hq_cont := continuousOn_meshFlux hg_cont ht1_cd ht_mono ht0 ht1
  have hsup_eq := meshFluxSup_eq_sSup_Icc hg_cont ht1_cd ht_mono ht0 ht1
  have hbdd := (isCompact_Icc.image_of_continuousOn hq_cont).bddAbove
  set a : ℕ → ℝ := fun n ↦
    |symEnergy E (u (t ((n : ℝ) / N))) (u (t (((n - 1 : ℕ) : ℝ) / N))) -
      E (u (t ((n : ℝ) / N)))|
  set b : ℕ → ℝ := fun n ↦ (1 / (2 * (N : ℝ))) * meshFlux g t ((n : ℝ) / N)
  set S : ℝ := (1 / (2 * (N : ℝ))) * meshFluxSup g t
  set R : ℝ := R_const / (N : ℝ) ^ 2
  have hb_le : ∀ n ∈ Finset.Icc 1 N, b n ≤ S := fun n hn ↦ by
    have hξ : (n : ℝ) / N ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le,
      (div_le_one hN_pos).mpr (by exact_mod_cast (Finset.mem_Icc.mp hn).2)⟩
    dsimp only [b, S]; rw [hsup_eq]
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨(n : ℝ) / N, hξ, rfl⟩) (by positivity)
  have hdiff : ∀ n ∈ Finset.Icc 1 N, |a n - b n| ≤ R := fun n hn ↦ by
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
    set ξPrev : ℝ := ((n - 1 : ℕ) : ℝ) / N
    set ξCurr : ℝ := (n : ℝ) / N
    obtain ⟨hξPrev, hξCurr, hstep_eq, hξ_lt⟩ := grid_node_interval_props hn1 hnN
    have ht_le : t ξPrev ≤ t ξCurr := (ht_mono hξPrev hξCurr hξ_lt).le
    obtain ⟨hdt_le, hdt_rem⟩ := backward_step_taylor_le zero_lt_one ht
      (fun ξ hξ ↦ by simpa [Real.norm_eq_abs] using hT₁ ξ hξ)
      (fun ξ hξ ↦ by simpa [Real.norm_eq_abs] using hT₂ ξ hξ) hξPrev hξCurr hξ_lt.le
    rw [Real.norm_eq_abs, hstep_eq] at hdt_le
    rw [Real.norm_eq_abs, hstep_eq, smul_eq_mul] at hdt_rem
    have hdt_pos_le : t ξCurr - t ξPrev ≤ T₁ / N :=
      (le_abs_self _).trans (hdt_le.trans_eq (by ring))
    have hdt_h₀ : t ξCurr - t ξPrev ≤ h₀ := by
      have hceil : T₁ / h₀ < N := lt_of_le_of_lt (Nat.le_ceil _)
        (by exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hNN₀)
      have hmul := (div_lt_iff₀ hh₀_pos).mp hceil
      exact hdt_pos_le.trans ((div_le_iff₀ hN_pos).mpr (by linarith))
    have h1 : |a n - (1 / 2) * (t ξCurr - t ξPrev) * g (t ξCurr)| ≤ C₀ * (T₁ / N) ^ 2 :=
      (abs_abs_symEnergy_sub_le ht_le (hlink (hmaps hξPrev) (hmaps hξCurr) ht_le hdt_h₀)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr ht_le) hdt_pos_le 2) hC₀_nn)
    have h2 : |(1 / 2) * (t ξCurr - t ξPrev) * g (t ξCurr) - b n| ≤
        ((1 / 4) * G_max * T₂) / (N : ℝ) ^ 2 := by
      have heq : (1 / 2) * (t ξCurr - t ξPrev) * g (t ξCurr) - b n =
          (1 / 2) * g (t ξCurr) *
            ((t ξCurr - t ξPrev) - (1 / (N : ℝ)) * derivWithin t (Icc 0 1) ξCurr) := by
        dsimp only [b]; rw [meshFlux_def]; ring
      rw [heq, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (abs_nonneg _)]
      calc
        (1 / 2) * g (t ξCurr) *
            |(t ξCurr - t ξPrev) - (1 / (N : ℝ)) * derivWithin t (Icc 0 1) ξCurr|
            ≤ (1 / 2) * G_max * ((1 / 2) * T₂ * (1 / (N : ℝ)) ^ 2) := by
              gcongr; exact isMaxOn_iff.mp hG_max _ (hmaps hξCurr)
        _ = ((1 / 4) * G_max * T₂) / (N : ℝ) ^ 2 := by ring
    calc
      |a n - b n| ≤ |a n - (1 / 2) * (t ξCurr - t ξPrev) * g (t ξCurr)| +
          |(1 / 2) * (t ξCurr - t ξPrev) * g (t ξCurr) - b n| := by
            simpa only [sub_add_sub_cancel] using abs_add_le
              (a n - (1 / 2) * (t ξCurr - t ξPrev) * g (t ξCurr))
              ((1 / 2) * (t ξCurr - t ξPrev) * g (t ξCurr) - b n)
      _ ≤ C₀ * (T₁ / N) ^ 2 + ((1 / 4) * G_max * T₂) / (N : ℝ) ^ 2 := add_le_add h1 h2
      _ = (C₀ * T₁ ^ 2 + (1 / 4) * G_max * T₂) / (N : ℝ) ^ 2 := by ring
      _ ≤ R := by
            dsimp only [R, R_const]
            exact div_le_div_of_nonneg_right (by linarith [hLq_nn]) (sq_nonneg _)
  have happrox : ∃ n ∈ Finset.Icc 1 N, S - R ≤ b n := by
    obtain ⟨ξ_star, hξ_star, hmax_q⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hq_cont
    have hsup_val : meshFluxSup g t = meshFlux g t ξ_star := by
      rw [hsup_eq]
      refine le_antisymm (csSup_le ⟨meshFlux g t 0, ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩⟩ ?_)
        (le_csSup hbdd ⟨ξ_star, hξ_star, rfl⟩)
      rintro _ ⟨ξ, hξ, rfl⟩
      exact isMaxOn_iff.mp hmax_q ξ hξ
    obtain ⟨n_cand, hn_mem, hξ_cand, hn_dist⟩ := exists_grid_node_close hN1 hξ_star
    refine ⟨n_cand, hn_mem, ?_⟩
    have hq_diff : meshFlux g t ξ_star - meshFlux g t ((n_cand : ℝ) / N) ≤ Lq / N := by
      have hlip := hq_lip ξ_star hξ_star ((n_cand : ℝ) / N) hξ_cand
      rw [abs_sub_comm ξ_star] at hlip
      have h1 := hlip.trans (mul_le_mul_of_nonneg_left hn_dist hLq_nn)
      linarith [(le_abs_self _).trans h1, show Lq * (1 / (N : ℝ)) = Lq / N by ring]
    have hS_sub : S - b n_cand ≤ (1 / 2) * Lq / (N : ℝ) ^ 2 := by
      dsimp only [S, b]; rw [hsup_val]
      calc
        (1 / (2 * (N : ℝ))) * meshFlux g t ξ_star -
            (1 / (2 * (N : ℝ))) * meshFlux g t ((n_cand : ℝ) / N)
            = (1 / (2 * (N : ℝ))) * (meshFlux g t ξ_star - meshFlux g t ((n_cand : ℝ) / N)) := by
              ring
        _ ≤ (1 / (2 * (N : ℝ))) * (Lq / N) := by gcongr
        _ = (1 / 2) * Lq / (N : ℝ) ^ 2 := by ring
    have hR_ge : (1 / 2) * Lq / (N : ℝ) ^ 2 ≤ R := by
      dsimp only [R, R_const]
      have hnn : 0 ≤ C₀ * T₁ ^ 2 + (1 / 4) * G_max * T₂ := by positivity
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  rw [maxSymEnergyDiscrepancy_of_one_le hN1]
  exact (finset_sup_sub_le_of_pointwise hN1 hb_le hdiff happrox).trans_eq (by dsimp only [R]; ring)

/-- **Asymptotic optimality of `equidistMeshMap`** (`\eqref{eq:minimax-value}`): along a `C²`
dissipative trajectory where `(E ∘ u)'(s) < 0` on `[0, T]`, `equidistMeshMap g T` is `C²` and
achieves `(E (u 0) - E (u T)) / (2 * N) + O(N⁻²)`. -/
theorem exists_maxSymEnergyDiscrepancy_equidistMeshMap_sub_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {E : X → ℝ} {u : ℝ → X} {U : Set X} {T M₂ : ℝ}
    (hT : 0 < T) (hu : ContDiffOn ℝ 2 u (Icc 0 T)) (hU : IsOpen U) (huU : u '' Icc 0 T ⊆ U)
    (hE : ContDiffOn ℝ 2 E U) (hM₂ : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ E) x‖ ≤ M₂)
    (hdiss : ∀ s ∈ Icc 0 T, derivWithin (E ∘ u) (Icc 0 T) s < 0) :
    ∃ N₀ : ℕ, ∃ C ≥ 0, ∀ N ≥ max 1 N₀,
      |maxSymEnergyDiscrepancy E u
          (equidistMeshMap (fun s ↦ |derivWithin (E ∘ u) (Icc 0 T) s|) T) N -
        (E (u 0) - E (u T)) / (2 * (N : ℝ))| ≤ C / (N : ℝ) ^ 2 := by
  set g : ℝ → ℝ := fun s ↦ |derivWithin (E ∘ u) (Icc 0 T) s|
  have he_cd : ContDiffOn ℝ 2 (E ∘ u) (Icc 0 T) := hE.comp hu (mapsTo_iff_image_subset.mpr huU)
  have hg_cd : ContDiffOn ℝ 1 g (Icc 0 T) :=
    (he_cd.derivWithin (uniqueDiffOn_Icc hT)
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).neg.congr fun s hs ↦ abs_of_neg (hdiss s hs)
  have hg_pos : ∀ s ∈ Icc 0 T, 0 < g s := fun s hs ↦ abs_pos.mpr (hdiss s hs).ne
  obtain ⟨N₀, C, hC, hbound⟩ := exists_maxSymEnergyDiscrepancy_sub_le_inv_sq hT hu hU huU hE hM₂
    (contDiffOn_two_equidistMeshMap hT hg_cd hg_pos)
    (strictMonoOn_equidistMeshMap hT hg_cd.continuousOn hg_pos)
    (equidistMeshMap_zero hT hg_cd.continuousOn hg_pos)
    (equidistMeshMap_one hT hg_cd.continuousOn hg_pos)
  refine ⟨N₀, C, hC, fun N hN ↦ ?_⟩
  have hsup := meshFluxSup_equidistMeshMap hT hg_cd.continuousOn hg_pos
  have hval := (monitorTotal_abs_derivWithin_of_nonpos hT (he_cd.of_le (by norm_num))
    fun s hs ↦ (hdiss s hs).le).2 N
  simpa only [g, hsup, hval, Function.comp_apply] using hbound N hN

/-- **`C¹` leading-order asymptotic limit**: when the strictly increasing mesh map `t` is `C¹` on
`[0, 1]` with `t 0 = 0` and `t 1 = T`, `N * maxSymEnergyDiscrepancy E u t N` converges as `N → ∞`
to `(1 / 2) * meshFluxSup g t`. -/
theorem tendsto_mul_maxSymEnergyDiscrepancy {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : X → ℝ} {u : ℝ → X} {U : Set X} {t : ℝ → ℝ} {T M₂ : ℝ}
    (hT : 0 < T) (hu : ContDiffOn ℝ 2 u (Icc 0 T)) (hU : IsOpen U) (huU : u '' Icc 0 T ⊆ U)
    (hE : ContDiffOn ℝ 2 E U) (hM₂ : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ E) x‖ ≤ M₂)
    (ht : ContDiffOn ℝ 1 t (Icc 0 1)) (ht_mono : StrictMonoOn t (Icc 0 1))
    (ht0 : t 0 = 0) (ht1 : t 1 = T) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * maxSymEnergyDiscrepancy E u t N) atTop
      (𝓝 ((1 / 2) * meshFluxSup (fun s ↦ |derivWithin (E ∘ u) (Icc 0 T) s|) t)) := by
  obtain ⟨h₀, hh₀_pos, C₀, hC₀_nn, hlink⟩ :=
    exists_symEnergy_dissipation_linkage hT hu hU huU hE hM₂
  set g : ℝ → ℝ := fun s ↦ |derivWithin (E ∘ u) (Icc 0 T) s|
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    continuous_abs.comp_continuousOn
      ((hE.comp hu (mapsTo_iff_image_subset.mpr huU)).continuousOn_derivWithin
        (uniqueDiffOn_Icc hT) (by norm_num))
  have ht'_cont := ht.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨ξ₁, _, hT₁_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (continuous_abs.comp_continuousOn ht'_cont)
  obtain ⟨s_g, _, hG_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hg_cont
  set T₁ : ℝ := |derivWithin t (Icc 0 1) ξ₁| + 1
  set G_max : ℝ := g s_g + 1
  have hT₁_pos : 0 < T₁ := by positivity
  have hG_pos : 0 < G_max := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  have hT₁ : ∀ ξ ∈ Icc (0 : ℝ) 1, |derivWithin t (Icc 0 1) ξ| ≤ T₁ := fun ξ hξ ↦ by
    have hmax := isMaxOn_iff.mp hT₁_max ξ hξ
    dsimp only [Function.comp_apply] at hmax
    dsimp only [T₁]; linarith
  have hmaps := mapsTo_mesh_Icc ht_mono ht0 ht1
  have hq_cont := continuousOn_meshFlux hg_cont ht ht_mono ht0 ht1
  have hsup_eq := meshFluxSup_eq_sSup_Icc hg_cont ht ht_mono ht0 ht1
  have hbdd := (isCompact_Icc.image_of_continuousOn hq_cont).bddAbove
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous ht'_cont) (ε / (4 * G_max))
    (div_pos hε (by positivity))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hq_cont) (ε / 2) (half_pos hε)
  set N₁ : ℕ := max 1 (max (⌈1 / min δ₁ δ₂⌉₊ + 1)
    (max (⌈T₁ / h₀⌉₊ + 1) (⌈4 * C₀ * T₁ ^ 2 / ε⌉₊ + 1)))
  refine ⟨N₁, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_δ : 1 / (N : ℝ) < min δ₁ δ₂ := by
    have hge : ⌈1 / min δ₁ δ₂⌉₊ + 1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have hlt : 1 / min δ₁ δ₂ < N := lt_of_le_of_lt (Nat.le_ceil _)
      (by exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hge)
    have hmul := (div_lt_iff₀ (lt_min hδ₁_pos hδ₂_pos)).mp hlt
    exact (div_lt_iff₀ hN_pos).mpr (by linarith)
  have hN_h₀ : T₁ / (N : ℝ) ≤ h₀ := by
    have hge : ⌈T₁ / h₀⌉₊ + 1 ≤ N :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
    have hlt : T₁ / h₀ < N := lt_of_le_of_lt (Nat.le_ceil _)
      (by exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hge)
    have hmul := (div_lt_iff₀ hh₀_pos).mp hlt
    exact (div_le_iff₀ hN_pos).mpr (by linarith)
  have hN_C₀ : C₀ * T₁ ^ 2 / (N : ℝ) < ε / 4 := by
    have hge : ⌈4 * C₀ * T₁ ^ 2 / ε⌉₊ + 1 ≤ N :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
    have hlt : 4 * C₀ * T₁ ^ 2 / ε < N := lt_of_le_of_lt (Nat.le_ceil _)
      (by exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hge)
    rw [div_lt_iff₀ hN_pos]; linarith [(div_lt_iff₀ hε).mp hlt]
  set A : ℕ → ℝ := fun n ↦ (N : ℝ) *
    |symEnergy E (u (t ((n : ℝ) / N))) (u (t (((n - 1 : ℕ) : ℝ) / N))) -
      E (u (t ((n : ℝ) / N)))|
  set B : ℕ → ℝ := fun n ↦ (1 / 2) * meshFlux g t ((n : ℝ) / N)
  set S : ℝ := (1 / 2) * meshFluxSup g t
  have hB_le : ∀ n ∈ Finset.Icc 1 N, B n ≤ S := fun n hn ↦ by
    have hξ : (n : ℝ) / N ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le,
      (div_le_one hN_pos).mpr (by exact_mod_cast (Finset.mem_Icc.mp hn).2)⟩
    dsimp only [B, S]; rw [hsup_eq]
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨(n : ℝ) / N, hξ, rfl⟩) (by positivity)
  have hAB_diff : ∀ n ∈ Finset.Icc 1 N, |A n - B n| ≤ (3 / 8) * ε := fun n hn ↦ by
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
    set ξPrev : ℝ := ((n - 1 : ℕ) : ℝ) / N
    set ξCurr : ℝ := (n : ℝ) / N
    obtain ⟨hξPrev, hξCurr, hstep_eq, hξ_lt⟩ := grid_node_interval_props hn1 hnN
    have ht_le : t ξPrev ≤ t ξCurr := (ht_mono hξPrev hξCurr hξ_lt).le
    have ht_diff := ht.differentiableOn one_ne_zero
    have hsub_ξ : Icc ξPrev ξCurr ⊆ Icc 0 1 := Icc_subset_Icc hξPrev.1 hξCurr.2
    obtain ⟨η, hη, hmvt⟩ := exists_deriv_eq_slope t hξ_lt (ht.continuousOn.mono hsub_ξ)
      fun x hx ↦ ((ht_diff x (hsub_ξ (Ioo_subset_Icc_self hx))).differentiableAt
        (Icc_mem_nhds (hξPrev.1.trans_lt hx.1) (hx.2.trans_le hξCurr.2))).differentiableWithinAt
    have hη_cc : η ∈ Icc (0 : ℝ) 1 := hsub_ξ (Ioo_subset_Icc_self hη)
    have hderiv_η : deriv t η = derivWithin t (Icc 0 1) η :=
      ((ht_diff η hη_cc).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds (hξPrev.1.trans_lt hη.1) (hη.2.trans_le hξCurr.2))).deriv
    rw [hderiv_η, hstep_eq, eq_div_iff (one_div_ne_zero hN_pos.ne')] at hmvt
    have hdt_eq : t ξCurr - t ξPrev = (1 / (N : ℝ)) * derivWithin t (Icc 0 1) η := by linarith
    have hdt_le : t ξCurr - t ξPrev ≤ T₁ / N := by
      rw [hdt_eq]
      calc (1 / (N : ℝ)) * derivWithin t (Icc 0 1) η
          ≤ (1 / (N : ℝ)) * T₁ := mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans (hT₁ η hη_cc)) (by positivity)
        _ = T₁ / N := by ring
    have hlink_n := abs_abs_symEnergy_sub_le ht_le
      (hlink (hmaps hξPrev) (hmaps hξCurr) ht_le (hdt_le.trans hN_h₀))
    have h1 : |A n - (1 / 2) * (N : ℝ) * (t ξCurr - t ξPrev) * g (t ξCurr)| ≤ ε / 4 := by
      have heq : A n - (1 / 2) * (N : ℝ) * (t ξCurr - t ξPrev) * g (t ξCurr) =
          (N : ℝ) * (|symEnergy E (u (t ξCurr)) (u (t ξPrev)) - E (u (t ξCurr))| -
            (1 / 2) * (t ξCurr - t ξPrev) * g (t ξCurr)) := by dsimp only [A, ξCurr, ξPrev]; ring
      rw [heq, abs_mul, abs_of_pos hN_pos]
      calc
        (N : ℝ) * |(|symEnergy E (u (t ξCurr)) (u (t ξPrev)) - E (u (t ξCurr))| -
            (1 / 2) * (t ξCurr - t ξPrev) * g (t ξCurr))|
            ≤ (N : ℝ) * (C₀ * (T₁ / N) ^ 2) := by
              gcongr; exact hlink_n.trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (sub_nonneg.mpr ht_le) hdt_le 2) hC₀_nn)
        _ = C₀ * T₁ ^ 2 / N := by field_simp [hN_pos.ne']
        _ ≤ ε / 4 := hN_C₀.le
    have hdist_η : dist η ξCurr < δ₁ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hη.2)]
      linarith [hη.1, hN_δ.trans_le (min_le_left _ _)]
    have hd_diff : |derivWithin t (Icc 0 1) η - derivWithin t (Icc 0 1) ξCurr| ≤ ε / (4 * G_max) :=
      (by simpa [Real.dist_eq] using hδ₁ η hη_cc ξCurr hξCurr hdist_η : _ < _).le
    have h2 : |(1 / 2) * (N : ℝ) * (t ξCurr - t ξPrev) * g (t ξCurr) - B n| ≤ ε / 8 := by
      have heq : (1 / 2) * (N : ℝ) * (t ξCurr - t ξPrev) * g (t ξCurr) - B n =
          (1 / 2) * g (t ξCurr) * (derivWithin t (Icc 0 1) η - derivWithin t (Icc 0 1) ξCurr) := by
        rw [hdt_eq]; dsimp only [B, ξCurr]; rw [meshFlux_def]; field_simp [hN_pos.ne']
      rw [heq, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (abs_nonneg _)]
      have hg_le : g (t ξCurr) ≤ G_max :=
        (isMaxOn_iff.mp hG_max _ (hmaps hξCurr)).trans (by dsimp only [G_max]; linarith)
      calc
        (1 / 2) * g (t ξCurr) * |derivWithin t (Icc 0 1) η - derivWithin t (Icc 0 1) ξCurr|
            ≤ (1 / 2) * G_max * (ε / (4 * G_max)) := by gcongr
        _ = ε / 8 := by field_simp [hG_pos.ne']; ring
    calc
      |A n - B n| ≤ |A n - (1 / 2) * (N : ℝ) * (t ξCurr - t ξPrev) * g (t ξCurr)| +
          |(1 / 2) * (N : ℝ) * (t ξCurr - t ξPrev) * g (t ξCurr) - B n| := by
            simpa only [sub_add_sub_cancel] using abs_add_le
              (A n - (1 / 2) * (N : ℝ) * (t ξCurr - t ξPrev) * g (t ξCurr))
              ((1 / 2) * (N : ℝ) * (t ξCurr - t ξPrev) * g (t ξCurr) - B n)
      _ ≤ ε / 4 + ε / 8 := add_le_add h1 h2
      _ = (3 / 8) * ε := by ring
  have happrox : ∃ n ∈ Finset.Icc 1 N, S - (3 / 8) * ε ≤ B n := by
    obtain ⟨ξ_star, hξ_star, hmax_q⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hq_cont
    have hsup_val : meshFluxSup g t = meshFlux g t ξ_star := by
      rw [hsup_eq]
      refine le_antisymm (csSup_le ⟨meshFlux g t 0, ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩⟩ ?_)
        (le_csSup hbdd ⟨ξ_star, hξ_star, rfl⟩)
      rintro _ ⟨ξ, hξ, rfl⟩
      exact isMaxOn_iff.mp hmax_q ξ hξ
    obtain ⟨n_cand, hn_mem, hξ_cand, hn_dist⟩ := exists_grid_node_close hN1 hξ_star
    have hq_close := hδ₂ ((n_cand : ℝ) / N) hξ_cand ξ_star hξ_star
      (by rw [Real.dist_eq]; exact hn_dist.trans_lt (hN_δ.trans_le (min_le_right _ _)))
    rw [Real.dist_eq] at hq_close
    exact ⟨n_cand, hn_mem, by dsimp only [S, B]; rw [hsup_val]; linarith [(abs_lt.mp hq_close).1]⟩
  have hsup_mul : (N : ℝ) * maxSymEnergyDiscrepancy E u t N =
      (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN1) A := by
    rw [maxSymEnergyDiscrepancy_of_one_le hN1]
    simpa [A, Function.comp_def] using
      (Finset.apply_sup'_eq_sup'_comp (Finset.nonempty_Icc.mpr hN1)
        (f := fun n ↦ |symEnergy E (u (t ((n : ℝ) / N))) (u (t (((n - 1 : ℕ) : ℝ) / N))) -
          E (u (t ((n : ℝ) / N)))|) (g := fun r ↦ (N : ℝ) * r)
        (fun _ _ ↦ mul_max_of_nonneg _ _ hN_pos.le))
  rw [Real.dist_eq, hsup_mul]
  linarith [finset_sup_sub_le_of_pointwise hN1 hB_le hAB_diff happrox]

private lemma hasDerivAt_mul_sqrt_max_zero (x : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ max 0 ξ * Real.sqrt (max 0 ξ))
      ((3 / 2) * Real.sqrt (max 0 x)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun ξ : ℝ ↦ max 0 ξ * Real.sqrt (max 0 ξ)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [gt_mem_nhds hx] with ξ hξ; simp [max_eq_left hξ.le]
    simpa [max_eq_left hx.le] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope]
    simp only [max_self, Real.sqrt_zero, mul_zero]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨ε ^ 2, sq_pos_of_pos hε, fun y _ hy_dist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hy_dist ⊢
    rw [slope_def_field]
    simp only [max_self, Real.sqrt_zero, mul_zero, sub_zero]
    rcases le_or_gt y 0 with hy0 | hy0
    · simp [max_eq_left hy0, hε]
    · rw [max_eq_right hy0.le, mul_div_cancel_left₀ _ hy0.ne', abs_of_nonneg (Real.sqrt_nonneg y)]
      rw [abs_of_pos hy0] at hy_dist
      exact (Real.sqrt_lt_sqrt hy0.le hy_dist).trans_eq (Real.sqrt_sq hε.le)
  · have hev : (fun ξ : ℝ ↦ max 0 ξ * Real.sqrt (max 0 ξ)) =ᶠ[𝓝 x] fun ξ ↦ ξ * Real.sqrt ξ := by
      filter_upwards [lt_mem_nhds hx] with ξ hξ; simp [max_eq_right hξ.le]
    have hd1 := (hasDerivAt_id x).mul (Real.hasDerivAt_sqrt hx.ne')
    have hpos_sq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have halg : 1 * Real.sqrt x + x * (1 / (2 * Real.sqrt x)) = (3 / 2) * Real.sqrt x := by
      have hsq := Real.mul_self_sqrt hx.le; field_simp [hpos_sq.ne']; linarith
    rw [max_eq_right hx.le]
    exact (hd1.congr_deriv halg).congr_of_eventuallyEq hev

/-- **Hilbert-space gradient-flow counterexample to the `O(N⁻²)` remainder under `C¹`-only mesh
regularity**: on any nontrivial real inner product space `H`, there exist `T > 0`, a smooth energy
`E : H → ℝ`, a smooth gradient-flow trajectory `u : ℝ → H` solving `u'(s) = -∇E(u(s))` (i.e.,
`∀ s w, fderiv ℝ E (u s) w = -inner ℝ (deriv u s) w`) with strictly positive dissipation rate
`|(E ∘ u)'(s)| > 0` on `[0, T]`, and a `C¹` strictly increasing mesh map `t : [0, 1] → [0, T]` with
`t 0 = 0`, `t 1 = T`, for which
`|maxSymEnergyDiscrepancy E u t N - (1 / (2 * N)) * meshFluxSup g t|` is *not* `O(N⁻²)`. -/
theorem not_bigO_inv_sq_maxSymEnergyDiscrepancy_c1_witness
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (T : ℝ) (E : H → ℝ) (u : ℝ → H) (t : ℝ → ℝ),
      0 < T ∧ ContDiff ℝ ⊤ E ∧ ContDiff ℝ ⊤ u ∧
      (∀ s : ℝ, ∀ w : H, fderiv ℝ E (u s) w = -inner ℝ (deriv u s) w) ∧
      ContDiffOn ℝ 2 (E ∘ u) (Icc 0 T) ∧
      (∀ s ∈ Icc 0 T, 0 < |derivWithin (E ∘ u) (Icc 0 T) s|) ∧
      ContDiffOn ℝ 1 t (Icc 0 1) ∧ StrictMonoOn t (Icc 0 1) ∧ t 0 = 0 ∧ t 1 = T ∧
      ¬ ∃ C > 0, ∀ᶠ N : ℕ in atTop,
        |maxSymEnergyDiscrepancy E u t N -
            (1 / (2 * (N : ℝ))) *
              meshFluxSup (fun s ↦ |derivWithin (E ∘ u) (Icc 0 T) s|) t| ≤
          C / (N : ℝ) ^ 2 := by
  obtain ⟨v_raw, hv_raw⟩ := exists_ne (0 : H)
  let v₀ : H := (‖v_raw‖⁻¹ : ℝ) • v_raw
  have hv₀_norm : ‖v₀‖ = 1 := norm_smul_inv_norm hv_raw
  have hv₀_inner : inner ℝ v₀ v₀ = 1 := by rw [real_inner_self_eq_norm_sq, hv₀_norm, one_pow]
  let L : H →L[ℝ] ℝ := -(innerSL ℝ v₀)
  let E : H → ℝ := fun v ↦ L v
  let u : ℝ → H := fun s ↦ s • v₀
  let t : ℝ → ℝ := fun ξ ↦ (3 / 2) * ξ - (1 / 2) * (max 0 ξ * Real.sqrt (max 0 ξ))
  have hE_smooth : ContDiff ℝ ⊤ E := L.contDiff
  have hu_smooth : ContDiff ℝ ⊤ u := contDiff_id.smul contDiff_const
  have hu_deriv : ∀ s : ℝ, HasDerivAt u v₀ s := fun s ↦ by
    simpa only [one_smul, id_eq] using (hasDerivAt_id s).smul_const v₀
  have hgrad : ∀ s : ℝ, ∀ w : H, fderiv ℝ E (u s) w = -inner ℝ (deriv u s) w := fun s w ↦ by
    rw [L.fderiv, (hu_deriv s).deriv]; simp [L, innerSL_apply_apply]
  have hEu_eq : ∀ s : ℝ, (E ∘ u) s = -s := fun s ↦ by
    change L (s • v₀) = -s
    rw [map_smul, smul_eq_mul]
    simp only [L, neg_apply, innerSL_apply_apply, hv₀_inner, mul_neg, mul_one]
  have hEu_cd : ContDiffOn ℝ 2 (E ∘ u) (Icc 0 1) :=
    (hE_smooth.comp hu_smooth).contDiffOn.of_le le_top
  have hEu_deriv : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin (E ∘ u) (Icc 0 1) s = -1 := fun s hs ↦
    (((hasDerivAt_id s).neg.hasDerivWithinAt).congr (fun r _ ↦ hEu_eq r) (hEu_eq s)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one s hs)
  have hEu_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < |derivWithin (E ∘ u) (Icc 0 1) s| := fun s hs ↦ by
    rw [hEu_deriv s hs]; norm_num
  have ht_deriv_all : ∀ ξ : ℝ, HasDerivAt t ((3 / 2) - (3 / 4) * Real.sqrt (max 0 ξ)) ξ :=
    fun ξ ↦ by
      have hd1 : HasDerivAt (fun r : ℝ ↦ (3 / 2) * r) (3 / 2) ξ := by
        simpa using (hasDerivAt_id ξ).const_mul (3 / 2 : ℝ)
      exact (hd1.sub ((hasDerivAt_mul_sqrt_max_zero ξ).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  have ht_c1 : ContDiffOn ℝ 1 t (Icc 0 1) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
    refine ⟨fun ξ _ ↦ (ht_deriv_all ξ).differentiableAt.differentiableWithinAt, ?_⟩
    have hrhs : ContinuousOn (fun ξ ↦ (3 / 2) - (3 / 4) * Real.sqrt (max 0 ξ)) (Icc 0 1) :=
      continuousOn_const.sub (continuousOn_const.mul
        (Real.continuous_sqrt.comp (continuous_const.max continuous_id)).continuousOn)
    exact hrhs.congr fun ξ hξ ↦
      (ht_deriv_all ξ).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one ξ hξ)
  have ht_mono : StrictMonoOn t (Icc 0 1) := fun ξ₁ hξ₁ ξ₂ hξ₂ hlt ↦ by
    obtain ⟨η, hη, hmvt⟩ := exists_deriv_eq_slope t hlt
      (fun x _ ↦ (ht_deriv_all x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (ht_deriv_all x).differentiableAt.differentiableWithinAt)
    have hη_le1 : max 0 η ≤ 1 := max_le zero_le_one (hη.2.le.trans hξ₂.2)
    have hsq_le1 : Real.sqrt (max 0 η) ≤ 1 :=
      (Real.sqrt_le_sqrt hη_le1).trans_eq Real.sqrt_one
    rw [(ht_deriv_all η).deriv] at hmvt
    have hpos_slope : 0 < (t ξ₂ - t ξ₁) / (ξ₂ - ξ₁) := by linarith
    linarith [(div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hpos_slope]
  have ht0 : t 0 = 0 := by simp [t]
  have ht1 : t 1 = 1 := by
    dsimp only [t]; rw [max_eq_right zero_le_one, Real.sqrt_one]; ring
  refine ⟨1, E, u, t, zero_lt_one, hE_smooth, hu_smooth, hgrad, hEu_cd, hEu_pos, ht_c1, ht_mono,
    ht0, ht1, ?_⟩
  rintro ⟨C, hC_pos, hev⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  set g : ℝ → ℝ := fun s ↦ |derivWithin (E ∘ u) (Icc 0 1) s|
  have hg_eq : ∀ s ∈ Icc (0 : ℝ) 1, g s = 1 := fun s hs ↦ by
    dsimp only [g]; rw [hEu_deriv s hs]; norm_num
  have hg_cont : ContinuousOn g (Icc 0 1) := continuousOn_const.congr fun s hs ↦ hg_eq s hs
  have hmaps := mapsTo_mesh_Icc ht_mono ht0 ht1
  have hflux_eq : ∀ ξ ∈ Icc (0 : ℝ) 1, meshFlux g t ξ = (3 / 2) - (3 / 4) * Real.sqrt ξ :=
    fun ξ hξ ↦ by
      rw [meshFlux_def, hg_eq (t ξ) (hmaps hξ), one_mul,
        (ht_deriv_all ξ).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one ξ hξ),
        max_eq_right hξ.1]
  have hsup_val : meshFluxSup g t = 3 / 2 := by
    rw [meshFluxSup_eq_sSup_Icc hg_cont ht_c1 ht_mono ht0 ht1]
    apply le_antisymm
    · refine csSup_le ⟨meshFlux g t 0, ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩⟩ ?_
      rintro _ ⟨ξ, hξ, rfl⟩; rw [hflux_eq ξ hξ]; linarith [Real.sqrt_nonneg ξ]
    · have h0 : meshFlux g t 0 = 3 / 2 := by
        rw [hflux_eq 0 (left_mem_Icc.mpr zero_le_one), Real.sqrt_zero, mul_zero, sub_zero]
      exact h0 ▸ le_csSup
        ((isCompact_Icc.image_of_continuousOn
          (continuousOn_meshFlux hg_cont ht_c1 ht_mono ht0 ht1)).bddAbove)
        ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩
  set m : ℕ := max 2 (max N₀ (⌈4 * C + 1⌉₊))
  have hm_ge2 : 2 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  set N : ℕ := m ^ 2
  have hm_le_N : m ≤ N := by dsimp only [N]; nlinarith [hm_ge2]
  have hN1 : 1 ≤ N := by omega
  have hN_ge_N₀ : N₀ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hm_le_N
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsym_step : ∀ sPrev sCurr : ℝ, sPrev ≤ sCurr →
      |symEnergy E (u sCurr) (u sPrev) - E (u sCurr)| = (1 / 2) * (sCurr - sPrev) :=
    fun sPrev sCurr hle ↦ by
      have haff := symEnergy_affine_sub L.toLinearMap 0 (u sCurr) (u sPrev)
      simp only [ContinuousLinearMap.coe_coe, add_zero] at haff
      have hLu : L (u sCurr - u sPrev) = -(sCurr - sPrev) := by
        dsimp only [u]; rw [← sub_smul, map_smul, smul_eq_mul]
        simp only [L, neg_apply, innerSL_apply_apply, hv₀_inner, mul_neg, mul_one]
      change |symEnergy (fun x ↦ L x) (u sCurr) (u sPrev) - L (u sCurr)| = _
      rw [haff, hLu, mul_neg, abs_neg, abs_of_nonneg (by linarith)]
  have hsqrt_invN : Real.sqrt (1 / (N : ℝ)) = 1 / (m : ℝ) := by
    dsimp only [N]; rw [Nat.cast_pow, one_div, Real.sqrt_inv, Real.sqrt_sq hm_pos.le, one_div]
  have hterm_upper : ∀ n ∈ Finset.Icc 1 N,
      |symEnergy E (u (t ((n : ℝ) / N))) (u (t (((n - 1 : ℕ) : ℝ) / N))) -
          E (u (t ((n : ℝ) / N)))| ≤
        3 / (4 * (N : ℝ)) - 1 / (4 * (N : ℝ) * m) := fun n hn ↦ by
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
    set ξPrev : ℝ := ((n - 1 : ℕ) : ℝ) / N
    set ξCurr : ℝ := (n : ℝ) / N
    obtain ⟨hξPrev, hξCurr, hstep_eq, hξ_lt⟩ := grid_node_interval_props hn1 hnN
    rw [hsym_step _ _ (ht_mono hξPrev hξCurr hξ_lt).le]
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · have h0 : ((1 - 1 : ℕ) : ℝ) / N = 0 := by simp
      have h1N : ((1 : ℕ) : ℝ) / N = 1 / (N : ℝ) := by simp
      rw [h0, ht0, sub_zero, h1N]
      dsimp only [t]
      rw [max_eq_right (by positivity : (0 : ℝ) ≤ 1 / N), hsqrt_invN]
      exact le_of_eq (by ring)
    · obtain ⟨η, hη, hmvt⟩ := exists_deriv_eq_slope t hξ_lt
        (fun x _ ↦ (ht_deriv_all x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (ht_deriv_all x).differentiableAt.differentiableWithinAt)
      rw [(ht_deriv_all η).deriv, hstep_eq, eq_div_iff (one_div_ne_zero hN_pos.ne')] at hmvt
      have hη_ge : 1 / (N : ℝ) ≤ max 0 η := by
        have hprev_ge : 1 / (N : ℝ) ≤ ξPrev := by
          dsimp only [ξPrev]
          exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_sub_one_of_lt hn2) hN_pos.le
        exact (hprev_ge.trans hη.1.le).trans (le_max_right 0 η)
      have hsq_ge : 1 / (m : ℝ) ≤ Real.sqrt (max 0 η) := hsqrt_invN ▸ Real.sqrt_le_sqrt hη_ge
      have hdt_eq : t ξCurr - t ξPrev = (1 / (N : ℝ)) * ((3 / 2) - (3 / 4) * Real.sqrt (max 0 η)) :=
        by linarith
      rw [hdt_eq]
      have hmul := mul_le_mul_of_nonneg_left hsq_ge
        (show (0 : ℝ) ≤ 3 / (8 * (N : ℝ)) by positivity)
      have hsub_pos : 0 ≤ 1 / (8 * (N : ℝ) * m) := by positivity
      linarith [show (1 / 2) * ((1 / (N : ℝ)) * ((3 / 2) - (3 / 4) * Real.sqrt (max 0 η))) =
          3 / (4 * (N : ℝ)) - (3 / (8 * (N : ℝ))) * Real.sqrt (max 0 η) by ring,
        show (3 / (8 * (N : ℝ))) * (1 / (m : ℝ)) =
          1 / (4 * (N : ℝ) * m) + 1 / (8 * (N : ℝ) * m) by ring]
  have hmax_le : maxSymEnergyDiscrepancy E u t N ≤
      3 / (4 * (N : ℝ)) - 1 / (4 * (N : ℝ) * m) := by
    rw [maxSymEnergyDiscrepancy_of_one_le hN1]
    exact Finset.sup'_le (Finset.nonempty_Icc.mpr hN1) _ hterm_upper
  have hclaimed := hN₀ N hN_ge_N₀
  rw [hsup_val, show (1 / (2 * (N : ℝ))) * (3 / 2) = 3 / (4 * (N : ℝ)) by ring] at hclaimed
  have hgap : 1 / (4 * (N : ℝ) * m) ≤ C / (N : ℝ) ^ 2 := by
    linarith [(abs_le.mp hclaimed).1]
  have hle_mult := mul_le_mul_of_nonneg_right hgap
    (show (0 : ℝ) ≤ 4 * (N : ℝ) ^ 2 * m by positivity)
  have hlhs : 1 / (4 * (N : ℝ) * m) * (4 * (N : ℝ) ^ 2 * m) = N := by
    field_simp [hN_pos.ne', hm_pos.ne']
  have hrhs : C / (N : ℝ) ^ 2 * (4 * (N : ℝ) ^ 2 * m) = 4 * C * m := by field_simp [hN_pos.ne']
  rw [hlhs, hrhs, show (N : ℝ) = (m : ℝ) ^ 2 by dsimp only [N]; push_cast; rfl] at hle_mult
  have hm_le_C : (m : ℝ) ≤ 4 * C := by nlinarith [hm_pos]
  have hceil_ge : ⌈4 * C + 1⌉₊ ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  linarith [Nat.le_ceil (4 * C + 1), (by exact_mod_cast hceil_ge : (⌈4 * C + 1⌉₊ : ℝ) ≤ m)]

end AsymptoticMinimax

end Papers.arxiv_2610_30454
