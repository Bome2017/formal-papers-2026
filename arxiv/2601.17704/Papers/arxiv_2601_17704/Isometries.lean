module

/- Source paper attribution (adapted work):
Title: A variant of Tingley's problem for positive unit spheres of continuous functions
that vanish at infinity
Authors: Kazuki Ezumi, Min-Ruei Lin, Takeshi Miura
Source: arXiv:2601.17704 (https://arxiv.org/abs/2601.17704)
Journal/DOI: J. Math. Anal. Appl. (2026-11-01), https://doi.org/10.1016/j.jmaa.2026.130766
Copyright: Copyright © 2026 Kazuki Ezumi, Min-Ruei Lin, Takeshi Miura
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The authors do not endorse this adapted work or its maintainers. -/

public import Papers.arxiv_2601_17704.Preliminaries

import PaperLib.Topology.ContinuousMap.BanachStone
import PaperLib.Topology.ContinuousMap.Cocompact.Density
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Surjective Isometries Between Positive Unit Spheres of $C_0(X, \mathbb{R})$

This module proves the main theorem and corollary for surjective isometries
$\Phi \colon S(C_0(X))^+ \to S(C_0(Y))^+$ between the canonical positive unit spheres
`NormedSpace.positiveUnitSphere C₀(X, ℝ)` and `NormedSpace.positiveUnitSphere C₀(Y, ℝ)` on
locally compact Hausdorff spaces $X$ and $Y$ under standard Lean axioms:

1. **Preservation of unit-ball neighborhoods and finite/arbitrary peak intersections**:
   $\Phi(D_X(f)) = D_Y(\Phi(f))$, $\bigcap_{j=1}^n M_Y(\Phi(f_j)) \neq \emptyset$ for finite
   families in $P_X(x_0)$, and $\bigcap_{f \in P_X(x_0)} M_Y(\Phi(f)) \neq \emptyset$ by
   compactness.
2. **Peak-set correspondence and lifting construction**: for each $x_0 \in X$ there exists a unique
   $y_0 \in Y$ with $\Phi(P_X(x_0)) = P_Y(y_0)$, together with the perturbative peak-lifting
   construction for $v \in S(C_0(Y))^+$ with $v(y_0) < 1$.
3. **Composition representation and unique linear isometric extension**: every surjective isometry
   $\Phi \colon S(C_0(X))^+ \to S(C_0(Y))^+$ is given by $\Phi(f) = f \circ \sigma$ for a
   homeomorphism $\sigma \colon Y \simeq_t X$, and extends uniquely to a surjective real-linear
   isometry $C_0(X, \mathbb{R}) \simeq_{\ell i} C_0(Y, \mathbb{R})$.

## Main declarations

- `Papers.arxiv_2601_17704.image_openUnitBall_eq`: $\Phi(D_X(f)) = D_Y(\Phi(f))$.
- `Papers.arxiv_2601_17704.nonempty_iInter_maxSet_finset` and
  `Papers.arxiv_2601_17704.nonempty_iInter_maxSet_Icc`: nonemptiness of finite intersections of
  maximum sets $\bigcap M_Y(\Phi(f_j))$ for peak functions at $x_0$.
- `Papers.arxiv_2601_17704.nonempty_iInter_maxSet_peakSet`: nonemptiness of
  $\bigcap_{f \in P_X(x_0)} M_Y(\Phi(f))$.
- `Papers.arxiv_2601_17704.existsUnique_peakSet_eq`: unique $y_0 \in Y$ with
  $\Phi(P_X(x_0)) = P_Y(y_0)$.
- `Papers.arxiv_2601_17704.exists_add_scale_mem_peakSet`: peak-lifting perturbation
  $v + (1 - v(y_0)) u_0 \in P_Y(y_0)$ for $v(y_0) < 1$.
- `Papers.arxiv_2601_17704.exists_homeomorph_comp_of_surjective_isometry`: composition
  representation $\Phi(f) = f \circ \sigma$ with $\sigma \colon Y \simeq_t X$.
- `Papers.arxiv_2601_17704.existsUnique_linearIsometryEquiv_of_isometry`: unique extension of
  $\Phi$ to a surjective real-linear isometry
  $C_0(X, \mathbb{R}) \simeq_{\ell i} C_0(Y, \mathbb{R})$.

## Source correspondence

- Source file: `2508v16.tex` (`arXiv:2601.17704v1`)
- Lemma 3.4: `Papers.arxiv_2601_17704.image_openUnitBall_eq`.
- Lemma 3.5: `Papers.arxiv_2601_17704.nonempty_iInter_maxSet_finset`,
  `Papers.arxiv_2601_17704.nonempty_iInter_maxSet_Icc`.
- Lemma 3.6: `Papers.arxiv_2601_17704.nonempty_iInter_maxSet_peakSet`.
- Lemma 3.7: `Papers.arxiv_2601_17704.existsUnique_peakSet_eq`.
- Lemma 3.8: `Papers.arxiv_2601_17704.exists_add_scale_mem_peakSet`.
- Theorem 3.1: `Papers.arxiv_2601_17704.exists_homeomorph_comp_of_surjective_isometry`.
- Corollary 3.2: `Papers.arxiv_2601_17704.existsUnique_linearIsometryEquiv_of_isometry`.
-/

public section

namespace Papers.arxiv_2601_17704

open Filter Metric Set ZeroAtInftyContinuousMap
open scoped Topology ZeroAtInfty

section Helpers

private noncomputable def toIsometryEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (Φ : NormedSpace.positiveUnitSphere C₀(X, ℝ) → NormedSpace.positiveUnitSphere C₀(Y, ℝ))
    (hΦ_iso : Isometry Φ) (hΦ_surj : Function.Surjective Φ) :
    NormedSpace.positiveUnitSphere C₀(X, ℝ) ≃ᵢ NormedSpace.positiveUnitSphere C₀(Y, ℝ) where
  toEquiv := Equiv.ofBijective Φ ⟨hΦ_iso.injective, hΦ_surj⟩
  isometry_toFun := hΦ_iso

private lemma openUnitBall_eq_metricBall {K : Type*} [TopologicalSpace K]
    (f : NormedSpace.positiveUnitSphere C₀(K, ℝ)) :
    openUnitBall f = Metric.ball f 1 := by
  ext h
  rw [mem_openUnitBall_iff_dist, Metric.mem_ball]

end Helpers

section IsometryLemmas

/-- Every surjective isometry
`Φ : NormedSpace.positiveUnitSphere C₀(X, ℝ) → NormedSpace.positiveUnitSphere C₀(Y, ℝ)` maps
`openUnitBall f` onto `openUnitBall (Φ f)`. -/
theorem image_openUnitBall_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {Φ : NormedSpace.positiveUnitSphere C₀(X, ℝ) → NormedSpace.positiveUnitSphere C₀(Y, ℝ)}
    (hΦ_iso : Isometry Φ) (hΦ_surj : Function.Surjective Φ)
    (f : NormedSpace.positiveUnitSphere C₀(X, ℝ)) :
    Φ '' openUnitBall f = openUnitBall (Φ f) := by
  let Φₑ := toIsometryEquiv Φ hΦ_iso hΦ_surj
  change Φₑ '' openUnitBall f = openUnitBall (Φₑ f)
  rw [openUnitBall_eq_metricBall, openUnitBall_eq_metricBall]
  exact Φₑ.image_ball f 1

/-- Any nonempty finite family of functions peaking at `x₀ : X` has images under a surjective
isometry `Φ : NormedSpace.positiveUnitSphere C₀(X, ℝ) → NormedSpace.positiveUnitSphere C₀(Y, ℝ)`
whose maximum sets have nonempty intersection in `Y`. -/
theorem nonempty_iInter_maxSet_finset {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    {Φ : NormedSpace.positiveUnitSphere C₀(X, ℝ) → NormedSpace.positiveUnitSphere C₀(Y, ℝ)}
    (hΦ_iso : Isometry Φ) (hΦ_surj : Function.Surjective Φ)
    (x₀ : X) {s : Finset (NormedSpace.positiveUnitSphere C₀(X, ℝ))} (hs_ne : s.Nonempty)
    (hs : ↑s ⊆ peakSet X x₀) :
    (⋂ f ∈ s, maxSet ((Φ f : NormedSpace.positiveUnitSphere C₀(Y, ℝ)) : C₀(Y, ℝ))).Nonempty := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs_ne.card_pos
  let g₀ : C₀(X, ℝ) := (s.card : ℝ)⁻¹ • ∑ f ∈ s, (f : C₀(X, ℝ))
  have hg₀_apply : ∀ t : X, g₀ t = (∑ f ∈ s, (f : C₀(X, ℝ)) t) / s.card := by
    intro t
    change ((s.card : ℝ)⁻¹ • ∑ f ∈ s, (f : C₀(X, ℝ))) t = _
    rw [_root_.smul_apply, smul_eq_mul, coe_sum, Finset.sum_apply, div_eq_inv_mul]
  have hg₀_Icc : ∀ t : X, g₀ t ∈ Icc (0 : ℝ) 1 := by
    intro t
    rw [hg₀_apply t]
    refine ⟨div_nonneg (Finset.sum_nonneg fun f _ ↦
        apply_nonneg_of_mem_positiveUnitSphere f.2 t) hcard_pos.le, ?_⟩
    rw [div_le_one hcard_pos]
    calc
      ∑ f ∈ s, (f : C₀(X, ℝ)) t ≤ ∑ _f ∈ s, (1 : ℝ) :=
        Finset.sum_le_sum fun f _ ↦ apply_le_one_of_mem_positiveUnitSphere f.2 t
      _ = s.card := by simp
  have hg₀_x₀ : g₀ x₀ = 1 := by
    rw [hg₀_apply x₀]
    have hsum : ∑ f ∈ s, (f : C₀(X, ℝ)) x₀ = s.card := by
      calc
        ∑ f ∈ s, (f : C₀(X, ℝ)) x₀ = ∑ _f ∈ s, (1 : ℝ) :=
          Finset.sum_congr rfl fun f hf ↦ mem_peakSet.mp (hs hf)
        _ = s.card := by simp
    rw [hsum, div_self hcard_pos.ne']
  let g : NormedSpace.positiveUnitSphere C₀(X, ℝ) :=
    ⟨g₀, mem_positiveUnitSphere_of_mem_Icc hg₀_Icc hg₀_x₀⟩
  have hMg_sub : ∀ f ∈ s, maxSet (g : C₀(X, ℝ)) ⊆ maxSet (f : C₀(X, ℝ)) := by
    intro f hf t htM
    have hgt : g₀ t = 1 := mem_maxSet.mp htM
    rw [hg₀_apply t, div_eq_one_iff_eq hcard_pos.ne'] at hgt
    have hsum_eq : ∑ h ∈ s, (h : C₀(X, ℝ)) t = ∑ _h ∈ s, (1 : ℝ) := by simpa using hgt
    have hall : ∀ h ∈ s, (h : C₀(X, ℝ)) t = 1 :=
      (Finset.sum_eq_sum_iff_of_le fun h _ ↦
        apply_le_one_of_mem_positiveUnitSphere h.2 t).mp hsum_eq
    exact mem_maxSet.mpr (hall f hf)
  have hZg_sub : ∀ f ∈ s, zeroSet (g : C₀(X, ℝ)) ⊆ zeroSet (f : C₀(X, ℝ)) := by
    intro f hf t htZ
    have hgt : g₀ t = 0 := mem_zeroSet.mp htZ
    rw [hg₀_apply t, div_eq_zero_iff] at hgt
    have hsum_zero : ∑ h ∈ s, (h : C₀(X, ℝ)) t = 0 := hgt.resolve_right hcard_pos.ne'
    have hall : ∀ h ∈ s, (h : C₀(X, ℝ)) t = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun h _ ↦
        apply_nonneg_of_mem_positiveUnitSphere h.2 t).mp hsum_zero
    exact mem_zeroSet.mpr (hall f hf)
  have hMΦg_sub : ∀ f ∈ s,
      maxSet ((Φ g : NormedSpace.positiveUnitSphere C₀(Y, ℝ)) : C₀(Y, ℝ)) ⊆
        maxSet ((Φ f : NormedSpace.positiveUnitSphere C₀(Y, ℝ)) : C₀(Y, ℝ)) := by
    intro f hf
    have hDf_Dg : openUnitBall f ⊆ openUnitBall g :=
      openUnitBall_subset_of_maxSet_subset_of_zeroSet_subset (hMg_sub f hf) (hZg_sub f hf)
    have hDΦf_DΦg : openUnitBall (Φ f) ⊆ openUnitBall (Φ g) := by
      rw [← image_openUnitBall_eq hΦ_iso hΦ_surj f, ← image_openUnitBall_eq hΦ_iso hΦ_surj g]
      exact Set.image_mono hDf_Dg
    exact maxSet_subset_of_openUnitBall_subset hDΦf_DΦg
  obtain ⟨y₀, hy₀⟩ := nonempty_maxSet (Φ g).2
  exact ⟨y₀, Set.mem_iInter₂.mpr fun f hf ↦ hMΦg_sub f hf hy₀⟩

/-- For `x₀ : X`, `n : ℕ`, and `f : ℕ → NormedSpace.positiveUnitSphere C₀(X, ℝ)` with
`f j ∈ peakSet X x₀` for `1 ≤ j ≤ n`, the intersection `⋂ j ∈ Set.Icc 1 n, maxSet (Φ (f j))` is
nonempty. -/
theorem nonempty_iInter_maxSet_Icc {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    {Φ : NormedSpace.positiveUnitSphere C₀(X, ℝ) → NormedSpace.positiveUnitSphere C₀(Y, ℝ)}
    (hΦ_iso : Isometry Φ) (hΦ_surj : Function.Surjective Φ)
    (x₀ : X) (n : ℕ) (f : ℕ → NormedSpace.positiveUnitSphere C₀(X, ℝ))
    (hf : ∀ j : ℕ, 1 ≤ j → j ≤ n → f j ∈ peakSet X x₀) :
    (⋂ j ∈ Set.Icc 1 n,
      maxSet ((Φ (f j) : NormedSpace.positiveUnitSphere C₀(Y, ℝ)) : C₀(Y, ℝ))).Nonempty := by
  classical
  by_cases hn : 1 ≤ n
  · let s : Finset (NormedSpace.positiveUnitSphere C₀(X, ℝ)) := (Finset.Icc 1 n).image f
    have hs_ne : s.Nonempty := ⟨f 1, Finset.mem_image_of_mem f (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)⟩
    have hs_sub : ↑s ⊆ peakSet X x₀ := by
      intro g hg
      simp only [s, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Icc] at hg
      obtain ⟨j, ⟨hj1, hjn⟩, rfl⟩ := hg
      exact hf j hj1 hjn
    obtain ⟨y₀, hy₀⟩ := nonempty_iInter_maxSet_finset hΦ_iso hΦ_surj x₀ hs_ne hs_sub
    refine ⟨y₀, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
    have hfj : f j ∈ s := Finset.mem_image_of_mem f (Finset.mem_Icc.mpr hj)
    exact Set.mem_iInter₂.mp hy₀ (f j) hfj
  · have hIcc : Set.Icc 1 n = ∅ := Set.Icc_eq_empty (by omega)
    rw [hIcc]
    obtain ⟨g₀, -⟩ := nonempty_peakSet (K := X) x₀
    have hY_ne : Nonempty Y :=
      nonempty_of_nonempty_positiveUnitSphere ⟨(Φ g₀ : C₀(Y, ℝ)), (Φ g₀).2⟩
    obtain ⟨y₀⟩ := hY_ne
    exact ⟨y₀, by simp⟩

/-- For each `x₀ : X`, the intersection `⋂ f ∈ peakSet X x₀, maxSet (Φ f)` is nonempty. -/
theorem nonempty_iInter_maxSet_peakSet {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    {Φ : NormedSpace.positiveUnitSphere C₀(X, ℝ) → NormedSpace.positiveUnitSphere C₀(Y, ℝ)}
    (hΦ_iso : Isometry Φ) (hΦ_surj : Function.Surjective Φ)
    (x₀ : X) :
    (⋂ f ∈ peakSet X x₀,
      maxSet ((Φ f : NormedSpace.positiveUnitSphere C₀(Y, ℝ)) : C₀(Y, ℝ))).Nonempty := by
  classical
  obtain ⟨f₀, hf₀⟩ := nonempty_peakSet (K := X) x₀
  let K₀ : Set Y := maxSet ((Φ f₀ : NormedSpace.positiveUnitSphere C₀(Y, ℝ)) : C₀(Y, ℝ))
  have hK₀_comp : IsCompact K₀ :=
    isCompact_maxSet ((Φ f₀ : NormedSpace.positiveUnitSphere C₀(Y, ℝ)) : C₀(Y, ℝ))
  let t : peakSet X x₀ → Set Y := fun f ↦
    maxSet ((Φ f.1 : NormedSpace.positiveUnitSphere C₀(Y, ℝ)) : C₀(Y, ℝ))
  have ht_closed : ∀ f : peakSet X x₀, IsClosed (t f) := fun f ↦
    isClosed_maxSet ((Φ f.1 : NormedSpace.positiveUnitSphere C₀(Y, ℝ)) : C₀(Y, ℝ))
  have hfin : ∀ u : Finset (peakSet X x₀), (K₀ ∩ ⋂ f ∈ u, t f).Nonempty := by
    intro u
    let s : Finset (NormedSpace.positiveUnitSphere C₀(X, ℝ)) := insert f₀ (u.image Subtype.val)
    have hs_ne : s.Nonempty := Finset.insert_nonempty _ _
    have hs_sub : ↑s ⊆ peakSet X x₀ := by
      intro g hg
      simp only [s, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
        Finset.mem_coe] at hg
      rcases hg with rfl | ⟨⟨g, hg_mem⟩, -, rfl⟩
      · exact hf₀
      · exact hg_mem
    obtain ⟨y₀, hy₀⟩ := nonempty_iInter_maxSet_finset hΦ_iso hΦ_surj x₀ hs_ne hs_sub
    refine ⟨y₀, Set.mem_iInter₂.mp hy₀ f₀ (Finset.mem_insert_self _ _), ?_⟩
    refine Set.mem_iInter₂.mpr fun f hf ↦ ?_
    exact Set.mem_iInter₂.mp hy₀ f.1
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hf))
  obtain ⟨y₀, _, hy₀_inter⟩ := hK₀_comp.inter_iInter_nonempty t ht_closed hfin
  refine ⟨y₀, Set.mem_iInter₂.mpr fun f hf ↦ ?_⟩
  exact Set.mem_iInter.mp hy₀_inter ⟨f, hf⟩

/-- For each `x₀ : X`, there exists a unique `y₀ : Y` such that `Φ '' peakSet X x₀ = peakSet Y y₀`.
-/
theorem existsUnique_peakSet_eq {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    {Φ : NormedSpace.positiveUnitSphere C₀(X, ℝ) → NormedSpace.positiveUnitSphere C₀(Y, ℝ)}
    (hΦ_iso : Isometry Φ) (hΦ_surj : Function.Surjective Φ)
    (x₀ : X) :
    ∃! y₀ : Y, Φ '' peakSet X x₀ = peakSet Y y₀ := by
  let Φₑ := toIsometryEquiv Φ hΦ_iso hΦ_surj
  obtain ⟨y₀, hy₀⟩ := nonempty_iInter_maxSet_peakSet hΦ_iso hΦ_surj x₀
  have hsub_fwd : Φ '' peakSet X x₀ ⊆ peakSet Y y₀ := by
    rintro _ ⟨h, hh, rfl⟩
    exact mem_peakSet_iff_mem_maxSet.mpr (Set.mem_iInter₂.mp hy₀ h hh)
  obtain ⟨x₁, hx₁⟩ := nonempty_iInter_maxSet_peakSet Φₑ.symm.isometry Φₑ.symm.surjective y₀
  have hsub_bwd : peakSet Y y₀ ⊆ Φ '' peakSet X x₁ := by
    intro v hv
    refine ⟨Φₑ.symm v, ?_, ?_⟩
    · exact mem_peakSet_iff_mem_maxSet.mpr (Set.mem_iInter₂.mp hx₁ v hv)
    · change Φₑ (Φₑ.symm v) = v
      exact Φₑ.apply_symm_apply v
  have hx₀_eq : x₀ = x₁ := by
    refine eq_of_peakSet_subset fun h hh ↦ ?_
    have hmem : Φ h ∈ Φ '' peakSet X x₁ := hsub_bwd (hsub_fwd (Set.mem_image_of_mem Φ hh))
    obtain ⟨h', hh', hEq⟩ := hmem
    rwa [← hΦ_iso.injective hEq]
  have heq : Φ '' peakSet X x₀ = peakSet Y y₀ := by
    refine Set.Subset.antisymm hsub_fwd ?_
    rwa [hx₀_eq]
  refine ⟨y₀, heq, fun y₁ hy₁ ↦ ?_⟩
  have hpeak_eq : peakSet Y y₀ = peakSet Y y₁ := heq.symm.trans hy₁
  exact eq_of_peakSet_subset (le_of_eq hpeak_eq.symm)

private lemma exists_geom_interval {r d : ℝ} (hr : 0 < r) (hd_pos : 0 < d) (hd_lt : d < r / 4) :
    ∃ m : ℕ, r / 2 ^ (m + 3) ≤ d ∧ d ≤ r / 2 ^ (m + 2) := by
  have hpow : ∃ k : ℕ, r / 2 ^ (k + 3) ≤ d := by
    have hdiv : 0 < d / r := div_pos hd_pos hr
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hdiv (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨k, ?_⟩
    have hpow_le : ((1 / 2 : ℝ) ^ (k + 3)) ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hk' : (1 / 2 : ℝ) ^ (k + 3) < d / r := hpow_le.trans_lt hk
    rw [lt_div_iff₀ hr] at hk'
    calc
      r / 2 ^ (k + 3) = (1 / 2 : ℝ) ^ (k + 3) * r := by
        rw [one_div, inv_pow, div_eq_mul_inv, mul_comm]
      _ ≤ d := hk'.le
  classical
  let m : ℕ := Nat.find hpow
  have hm_spec : r / 2 ^ (m + 3) ≤ d := Nat.find_spec hpow
  refine ⟨m, hm_spec, ?_⟩
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · rw [hm0]
    have hd_le : d ≤ r / 2 ^ 2 := by linarith
    simpa using hd_le
  · have hm_lt : d < r / 2 ^ (m - 1 + 3) :=
      not_le.mp (Nat.find_min hpow (Nat.sub_lt hm_pos zero_lt_one))
    have hexp : m - 1 + 3 = m + 2 := by omega
    rw [hexp] at hm_lt
    exact hm_lt.le

private lemma summable_ite_ne_geom (m : ℕ) :
    Summable (fun n : ℕ ↦ if n = m then (0 : ℝ) else 1 / 2 / 2 ^ n) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
    (summable_geometric_two' 1)
  split_ifs
  · positivity
  · exact le_rfl

private lemma tsum_ite_ne_geom (m : ℕ) :
    ∑' n : ℕ, (if n = m then (0 : ℝ) else 1 / 2 / 2 ^ n) = 1 - 1 / 2 / 2 ^ m := by
  have hsplit := (summable_ite_ne_geom m).tsum_eq_add_tsum_ite m
  have hfull := (summable_geometric_two' 1).tsum_eq_add_tsum_ite m
  rw [tsum_geometric_two' 1] at hfull
  linarith

/-- For `v : NormedSpace.positiveUnitSphere C₀(Y, ℝ)` and `y₀ : Y` with `v y₀ < 1`, there exists
`u₀ ∈ peakSet Y y₀` such that `v + (1 - v y₀) • u₀` lies in `peakSet Y y₀`. -/
theorem exists_add_scale_mem_peakSet {Y : Type*} [TopologicalSpace Y]
    [LocallyCompactSpace Y] [T2Space Y]
    (v : NormedSpace.positiveUnitSphere C₀(Y, ℝ)) (y₀ : Y) (hv : (v : C₀(Y, ℝ)) y₀ < 1) :
    ∃ u₀ ∈ peakSet Y y₀,
      ∃ hw : (v : C₀(Y, ℝ)) + (1 - (v : C₀(Y, ℝ)) y₀) • (u₀ : C₀(Y, ℝ)) ∈
        NormedSpace.positiveUnitSphere C₀(Y, ℝ),
        (⟨(v : C₀(Y, ℝ)) + (1 - (v : C₀(Y, ℝ)) y₀) • (u₀ : C₀(Y, ℝ)), hw⟩ :
          NormedSpace.positiveUnitSphere C₀(Y, ℝ)) ∈ peakSet Y y₀ := by
  set r : ℝ := 1 - (v : C₀(Y, ℝ)) y₀
  have hr_pos : 0 < r := sub_pos.mpr hv
  let Y₀ : Set Y := {y : Y | r / 4 ≤ |(v : C₀(Y, ℝ)) y - (v : C₀(Y, ℝ)) y₀|}
  let Yn : ℕ → Set Y := fun n ↦
    {y : Y | r / 2 ^ (n + 3) ≤ |(v : C₀(Y, ℝ)) y - (v : C₀(Y, ℝ)) y₀| ∧
      |(v : C₀(Y, ℝ)) y - (v : C₀(Y, ℝ)) y₀| ≤ r / 2 ^ (n + 2)}
  have hclosed_diff : Continuous (fun y : Y ↦ |(v : C₀(Y, ℝ)) y - (v : C₀(Y, ℝ)) y₀|) :=
    ((map_continuous (v : C₀(Y, ℝ))).sub continuous_const).abs
  have hY₀_closed : IsClosed Y₀ := isClosed_le continuous_const hclosed_diff
  have hYn_closed : ∀ n : ℕ, IsClosed (Yn n) := fun n ↦
    (isClosed_le continuous_const hclosed_diff).inter (isClosed_le hclosed_diff continuous_const)
  have hy₀_notMem : ∀ n : ℕ, y₀ ∉ Y₀ ∪ Yn n := by
    intro n hy
    rcases hy with h0 | hn
    · have hle : r / 4 ≤ |(v : C₀(Y, ℝ)) y₀ - (v : C₀(Y, ℝ)) y₀| := h0
      rw [sub_self, abs_zero] at hle
      linarith
    · have hle : r / 2 ^ (n + 3) ≤ |(v : C₀(Y, ℝ)) y₀ - (v : C₀(Y, ℝ)) y₀| := hn.1
      rw [sub_self, abs_zero] at hle
      have hpos : 0 < r / 2 ^ (n + 3) := by positivity
      linarith
  have hex_u : ∀ n : ℕ, ∃ u : C₀(Y, ℝ),
      u y₀ = 1 ∧ (∀ z ∈ Y₀ ∪ Yn n, u z = 0) ∧ ∀ z : Y, u z ∈ Icc (0 : ℝ) 1 := by
    intro n
    obtain ⟨u, hu1, huz, huIcc⟩ :=
      exists_apply_eq_one_of_isOpen (hY₀_closed.union (hYn_closed n)).isOpen_compl
        (hy₀_notMem n)
    exact ⟨u, hu1, fun z hz ↦ huz z (not_notMem.mpr hz), huIcc⟩
  let u : ℕ → C₀(Y, ℝ) := fun n ↦ (hex_u n).choose
  have hu_y₀ : ∀ n : ℕ, u n y₀ = 1 := fun n ↦ (hex_u n).choose_spec.1
  have hu_zero : ∀ n : ℕ, ∀ z ∈ Y₀ ∪ Yn n, u n z = 0 := fun n ↦ (hex_u n).choose_spec.2.1
  have hu_Icc : ∀ n : ℕ, ∀ z : Y, u n z ∈ Icc (0 : ℝ) 1 := fun n ↦ (hex_u n).choose_spec.2.2
  have hu_norm : ∀ n : ℕ, ‖u n‖ ≤ 1 := fun n ↦
    (norm_le zero_le_one).mpr fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hu_Icc n z).1]
      exact (hu_Icc n z).2
  have hsum : Summable (fun n : ℕ ↦ (1 / 2 / 2 ^ n : ℝ) • u n) := by
    refine Summable.of_norm_bounded (summable_geometric_two' 1) fun n ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (hu_norm n)
  let u₀_raw : C₀(Y, ℝ) := ∑' n : ℕ, (1 / 2 / 2 ^ n : ℝ) • u n
  have hu₀_apply : ∀ y : Y, u₀_raw y = ∑' n : ℕ, (1 / 2 / 2 ^ n : ℝ) * u n y := by
    intro y
    have hev := (evalCLM (α := Y) (β := ℝ) ℝ y).map_tsum hsum
    simpa only [evalCLM_apply, _root_.smul_apply, smul_eq_mul] using hev
  have hu₀_y₀ : u₀_raw y₀ = 1 := by
    rw [hu₀_apply y₀]
    simp_rw [hu_y₀, mul_one]
    exact tsum_geometric_two' 1
  have hu₀_Icc : ∀ y : Y, u₀_raw y ∈ Icc (0 : ℝ) 1 := by
    intro y
    rw [hu₀_apply y]
    have hsum_y : Summable (fun n : ℕ ↦ (1 / 2 / 2 ^ n : ℝ) * u n y) := by
      refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (hu_Icc n y).1)
        (fun n ↦ mul_le_of_le_one_right (by positivity) (hu_Icc n y).2)
        (summable_geometric_two' 1)
    refine ⟨tsum_nonneg fun n ↦ mul_nonneg (by positivity) (hu_Icc n y).1, ?_⟩
    calc
      ∑' n : ℕ, (1 / 2 / 2 ^ n : ℝ) * u n y ≤ ∑' n : ℕ, (1 / 2 / 2 ^ n : ℝ) :=
        hsum_y.tsum_le_tsum (fun n ↦ mul_le_of_le_one_right (by positivity) (hu_Icc n y).2)
          (summable_geometric_two' 1)
      _ = 1 := tsum_geometric_two' 1
  let u₀ : NormedSpace.positiveUnitSphere C₀(Y, ℝ) :=
    ⟨u₀_raw, mem_positiveUnitSphere_of_mem_Icc hu₀_Icc hu₀_y₀⟩
  have hu₀_peak : u₀ ∈ peakSet Y y₀ := mem_peakSet.mpr hu₀_y₀
  let w₀ : C₀(Y, ℝ) := (v : C₀(Y, ℝ)) + r • u₀_raw
  have hw₀_y₀ : w₀ y₀ = 1 := by
    change (v : C₀(Y, ℝ)) y₀ + r * u₀_raw y₀ = 1
    rw [hu₀_y₀, mul_one]
    have hr_def : r = 1 - (v : C₀(Y, ℝ)) y₀ := rfl
    linarith
  have hw₀_Icc : ∀ y : Y, w₀ y ∈ Icc (0 : ℝ) 1 := by
    intro y
    have hv_Icc := apply_mem_Icc_of_mem_positiveUnitSphere v.2 y
    have hu_y := hu₀_Icc y
    refine ⟨by
      change 0 ≤ (v : C₀(Y, ℝ)) y + r * u₀_raw y
      exact add_nonneg hv_Icc.1 (mul_nonneg hr_pos.le hu_y.1), ?_⟩
    change (v : C₀(Y, ℝ)) y + r * u₀_raw y ≤ 1
    by_cases hy0 : y ∈ Y₀
    · have hu_zero_all : ∀ n : ℕ, u n y = 0 := fun n ↦ hu_zero n y (Or.inl hy0)
      have hu₀_zero : u₀_raw y = 0 := by
        rw [hu₀_apply y]
        simp [hu_zero_all]
      rw [hu₀_zero, mul_zero, add_zero]
      exact hv_Icc.2
    · by_cases hym : ∃ m : ℕ, y ∈ Yn m
      · obtain ⟨m, hym⟩ := hym
        have hum_zero : u m y = 0 := hu_zero m y (Or.inr hym)
        have hu₀_le : u₀_raw y ≤ 1 - 1 / 2 / 2 ^ m := by
          rw [hu₀_apply y, ← tsum_ite_ne_geom m]
          have hsum_y : Summable (fun n : ℕ ↦ (1 / 2 / 2 ^ n : ℝ) * u n y) :=
            Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (hu_Icc n y).1)
              (fun n ↦ mul_le_of_le_one_right (by positivity) (hu_Icc n y).2)
              (summable_geometric_two' 1)
          refine hsum_y.tsum_le_tsum (fun n ↦ ?_) (summable_ite_ne_geom m)
          by_cases hnm : n = m
          · subst hnm
            simp [hum_zero]
          · simp only [hnm, ↓reduceIte]
            exact mul_le_of_le_one_right (by positivity) (hu_Icc n y).2
        have hvy_le : (v : C₀(Y, ℝ)) y ≤ (v : C₀(Y, ℝ)) y₀ + r / 2 ^ (m + 2) := by
          have hdiff := (le_abs_self ((v : C₀(Y, ℝ)) y - (v : C₀(Y, ℝ)) y₀)).trans hym.2
          linarith
        have hmul_le : r * u₀_raw y ≤ r * (1 - 1 / 2 / 2 ^ m) :=
          mul_le_mul_of_nonneg_left hu₀_le hr_pos.le
        have hr_def : r = 1 - (v : C₀(Y, ℝ)) y₀ := rfl
        have hpow_le : r / 2 ^ (m + 2) ≤ r * (1 / 2 / 2 ^ m) := by
          have h2 : 2 * (r / 2 ^ (m + 2)) = r * (1 / 2 / 2 ^ m) := by
            rw [pow_add]
            ring
          have hr2_pos : 0 ≤ r / 2 ^ (m + 2) := by positivity
          linarith
        linarith
      · push Not at hym
        have hd_eq : (v : C₀(Y, ℝ)) y = (v : C₀(Y, ℝ)) y₀ := by
          by_contra hne
          have hd_pos : 0 < |(v : C₀(Y, ℝ)) y - (v : C₀(Y, ℝ)) y₀| :=
            abs_pos.mpr (sub_ne_zero.mpr hne)
          have hd_lt : |(v : C₀(Y, ℝ)) y - (v : C₀(Y, ℝ)) y₀| < r / 4 := not_le.mp hy0
          obtain ⟨m, hm1, hm2⟩ := exists_geom_interval hr_pos hd_pos hd_lt
          exact hym m ⟨hm1, hm2⟩
        have hr_def : r = 1 - (v : C₀(Y, ℝ)) y₀ := rfl
        have hmul_le : r * u₀_raw y ≤ r := mul_le_of_le_one_right hr_pos.le hu_y.2
        linarith
  have hw_mem : w₀ ∈ NormedSpace.positiveUnitSphere C₀(Y, ℝ) :=
    mem_positiveUnitSphere_of_mem_Icc hw₀_Icc hw₀_y₀
  exact ⟨u₀, hu₀_peak, hw_mem, mem_peakSet.mpr hw₀_y₀⟩

end IsometryLemmas

section MainTheorems

private lemma apply_le_comp_of_peakSet_eq {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    (Φₑ : NormedSpace.positiveUnitSphere C₀(X, ℝ) ≃ᵢ NormedSpace.positiveUnitSphere C₀(Y, ℝ))
    (σ : Y → X)
    (hσ : ∀ y : Y, Φₑ.symm '' peakSet Y y = peakSet X (σ y))
    (f : NormedSpace.positiveUnitSphere C₀(X, ℝ)) (y : Y) :
    (Φₑ f : C₀(Y, ℝ)) y ≤ (f : C₀(X, ℝ)) (σ y) := by
  have hle := apply_le_one_of_mem_positiveUnitSphere (Φₑ f).2 y
  rcases lt_or_eq_of_le hle with hlt | heq
  · obtain ⟨u₀, -, hw_mem, hw_peak⟩ := exists_add_scale_mem_peakSet (Φₑ f) y hlt
    let w : NormedSpace.positiveUnitSphere C₀(Y, ℝ) :=
      ⟨(Φₑ f : C₀(Y, ℝ)) + (1 - (Φₑ f : C₀(Y, ℝ)) y) • (u₀ : C₀(Y, ℝ)), hw_mem⟩
    have hwin : Φₑ.symm w ∈ peakSet X (σ y) := by
      rw [← hσ y]
      exact Set.mem_image_of_mem Φₑ.symm hw_peak
    have hwin_val : (Φₑ.symm w : C₀(X, ℝ)) (σ y) = 1 := mem_peakSet.mp hwin
    have hdist_eq : ‖(Φₑ.symm w : C₀(X, ℝ)) - (f : C₀(X, ℝ))‖ =
        ‖(w : C₀(Y, ℝ)) - (Φₑ f : C₀(Y, ℝ))‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, ← Subtype.dist_eq, ← Subtype.dist_eq]
      have hiso := Φₑ.symm.dist_eq w (Φₑ f)
      rwa [Φₑ.symm_apply_apply] at hiso
    have hw_sub : (w : C₀(Y, ℝ)) - (Φₑ f : C₀(Y, ℝ)) =
        (1 - (Φₑ f : C₀(Y, ℝ)) y) • (u₀ : C₀(Y, ℝ)) := by
      change (Φₑ f : C₀(Y, ℝ)) + (1 - (Φₑ f : C₀(Y, ℝ)) y) • (u₀ : C₀(Y, ℝ)) -
          (Φₑ f : C₀(Y, ℝ)) = _
      abel
    have hw_norm : ‖(w : C₀(Y, ℝ)) - (Φₑ f : C₀(Y, ℝ))‖ = 1 - (Φₑ f : C₀(Y, ℝ)) y := by
      rw [hw_sub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hle),
        norm_eq_one_of_mem_positiveUnitSphere u₀.2, mul_one]
    have hpt : 1 - (f : C₀(X, ℝ)) (σ y) ≤ ‖(Φₑ.symm w : C₀(X, ℝ)) - (f : C₀(X, ℝ))‖ := by
      have h1 : 1 - (f : C₀(X, ℝ)) (σ y) ≤
          |(Φₑ.symm w : C₀(X, ℝ)) (σ y) - (f : C₀(X, ℝ)) (σ y)| := by
        rw [hwin_val]
        exact le_abs_self _
      have h2 : |(Φₑ.symm w : C₀(X, ℝ)) (σ y) - (f : C₀(X, ℝ)) (σ y)| ≤
          ‖(Φₑ.symm w : C₀(X, ℝ)) - (f : C₀(X, ℝ))‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_coe_le_norm ((Φₑ.symm w : C₀(X, ℝ)) - (f : C₀(X, ℝ))) (σ y)
      exact h1.trans h2
    linarith
  · have hmem : Φₑ f ∈ peakSet Y y := mem_peakSet.mpr heq
    have hfin : f ∈ peakSet X (σ y) := by
      rw [← hσ y]
      exact ⟨Φₑ f, hmem, Φₑ.symm_apply_apply f⟩
    rw [heq, mem_peakSet.mp hfin]

private lemma continuous_of_apply_eq_comp {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [TopologicalSpace Y]
    (Φₑ : NormedSpace.positiveUnitSphere C₀(X, ℝ) → NormedSpace.positiveUnitSphere C₀(Y, ℝ))
    (σ : Y → X)
    (hcomp : ∀ (f : NormedSpace.positiveUnitSphere C₀(X, ℝ)) (y : Y),
      (Φₑ f : C₀(Y, ℝ)) y = (f : C₀(X, ℝ)) (σ y)) :
    Continuous σ := by
  refine continuous_def.mpr fun U hU_open ↦ isOpen_iff_mem_nhds.mpr fun y₀ hy₀ ↦ ?_
  obtain ⟨u, hu_val, hu_zero, hu_Icc⟩ := exists_apply_eq_one_of_isOpen hU_open hy₀
  let f₁ : NormedSpace.positiveUnitSphere C₀(X, ℝ) :=
    ⟨u, mem_positiveUnitSphere_of_mem_Icc hu_Icc hu_val⟩
  let V : Set Y := {y : Y | (1 / 2 : ℝ) < (Φₑ f₁ : C₀(Y, ℝ)) y}
  have hV_open : IsOpen V := isOpen_lt continuous_const (map_continuous (Φₑ f₁ : C₀(Y, ℝ)))
  have hy₀_V : y₀ ∈ V := by
    change (1 / 2 : ℝ) < (Φₑ f₁ : C₀(Y, ℝ)) y₀
    rw [hcomp f₁ y₀]
    change (1 / 2 : ℝ) < u (σ y₀)
    rw [hu_val]
    norm_num
  have hV_sub : V ⊆ σ ⁻¹' U := by
    intro y hyV
    by_contra hyU
    have hzero : (Φₑ f₁ : C₀(Y, ℝ)) y = 0 := by
      rw [hcomp f₁ y]
      exact hu_zero (σ y) hyU
    have hlt : (1 / 2 : ℝ) < 0 := hzero ▸ hyV
    norm_num at hlt
  exact Filter.mem_of_superset (hV_open.mem_nhds hy₀_V) hV_sub

/-- Every surjective isometry
`Φ : NormedSpace.positiveUnitSphere C₀(X, ℝ) → NormedSpace.positiveUnitSphere C₀(Y, ℝ)` between
locally compact Hausdorff spaces is a composition operator `Φ f = f ∘ σ` induced by a homeomorphism
`σ : Y ≃ₜ X`. -/
theorem exists_homeomorph_comp_of_surjective_isometry
    {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    (Φ : NormedSpace.positiveUnitSphere C₀(X, ℝ) → NormedSpace.positiveUnitSphere C₀(Y, ℝ))
    (hΦ_iso : Isometry Φ) (hΦ_surj : Function.Surjective Φ) :
    ∃ σ : Y ≃ₜ X, ∀ f : NormedSpace.positiveUnitSphere C₀(X, ℝ),
      (Φ f : C₀(Y, ℝ)) = (f : C₀(X, ℝ)).comp σ.toCocompactMap := by
  let Φₑ := toIsometryEquiv Φ hΦ_iso hΦ_surj
  let τ : X → Y := fun x ↦ (existsUnique_peakSet_eq hΦ_iso hΦ_surj x).choose
  have hτ_spec : ∀ x : X, Φₑ '' peakSet X x = peakSet Y (τ x) := fun x ↦
    (existsUnique_peakSet_eq hΦ_iso hΦ_surj x).choose_spec.1
  let σ : Y → X := fun y ↦
    (existsUnique_peakSet_eq Φₑ.symm.isometry Φₑ.symm.surjective y).choose
  have hσ_spec : ∀ y : Y, Φₑ.symm '' peakSet Y y = peakSet X (σ y) := fun y ↦
    (existsUnique_peakSet_eq Φₑ.symm.isometry Φₑ.symm.surjective y).choose_spec.1
  have hστ : Function.LeftInverse σ τ := by
    intro x
    have hpeak : peakSet X x = peakSet X (σ (τ x)) := by
      calc
        peakSet X x = Φₑ.symm '' (Φₑ '' peakSet X x) := by
          ext h
          exact ⟨fun hh ↦ ⟨Φₑ h, ⟨h, hh, rfl⟩, Φₑ.symm_apply_apply h⟩,
            fun ⟨y, ⟨a, ha, hya⟩, hyh⟩ ↦ by rwa [← hyh, ← hya, Φₑ.symm_apply_apply]⟩
        _ = Φₑ.symm '' peakSet Y (τ x) := by rw [hτ_spec x]
        _ = peakSet X (σ (τ x)) := hσ_spec (τ x)
    exact (eq_of_peakSet_subset (le_of_eq hpeak)).symm
  have hτσ : Function.RightInverse σ τ := by
    intro y
    have hpeak : peakSet Y y = peakSet Y (τ (σ y)) := by
      calc
        peakSet Y y = Φₑ '' (Φₑ.symm '' peakSet Y y) := by
          ext v
          exact ⟨fun hv ↦ ⟨Φₑ.symm v, ⟨v, hv, rfl⟩, Φₑ.apply_symm_apply v⟩,
            fun ⟨a, ⟨w, hw, hwa⟩, hav⟩ ↦ by rwa [← hav, ← hwa, Φₑ.apply_symm_apply]⟩
        _ = Φₑ '' peakSet X (σ y) := by rw [hσ_spec y]
        _ = peakSet Y (τ (σ y)) := hτ_spec (σ y)
    exact (eq_of_peakSet_subset (le_of_eq hpeak)).symm
  have hcomp_pt : ∀ (f : NormedSpace.positiveUnitSphere C₀(X, ℝ)) (y : Y),
      (Φₑ f : C₀(Y, ℝ)) y = (f : C₀(X, ℝ)) (σ y) := by
    intro f y
    refine le_antisymm (apply_le_comp_of_peakSet_eq Φₑ σ hσ_spec f y) ?_
    have hrev := apply_le_comp_of_peakSet_eq Φₑ.symm τ
      (fun x ↦ by simpa [IsometryEquiv.symm_symm] using hτ_spec x) (Φₑ f) (σ y)
    rw [Φₑ.symm_apply_apply, hτσ y] at hrev
    exact hrev
  have hσ_cont : Continuous σ := continuous_of_apply_eq_comp Φₑ σ hcomp_pt
  have hτ_cont : Continuous τ := by
    refine continuous_of_apply_eq_comp Φₑ.symm τ fun u x ↦ ?_
    have h := hcomp_pt (Φₑ.symm u) (τ x)
    rw [Φₑ.apply_symm_apply, hστ x] at h
    exact h.symm
  let σₕ : Y ≃ₜ X :=
    { toFun := σ
      invFun := τ
      left_inv := hτσ
      right_inv := hστ
      continuous_toFun := hσ_cont
      continuous_invFun := hτ_cont }
  refine ⟨σₕ, fun f ↦ ?_⟩
  ext y
  exact hcomp_pt f y

/-- Every surjective isometry
`Φ : NormedSpace.positiveUnitSphere C₀(X, ℝ) → NormedSpace.positiveUnitSphere C₀(Y, ℝ)` between
locally compact Hausdorff spaces extends uniquely to a surjective real-linear isometry
`C₀(X, ℝ) ≃ₗᵢ[ℝ] C₀(Y, ℝ)`. -/
theorem existsUnique_linearIsometryEquiv_of_isometry
    {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    (Φ : NormedSpace.positiveUnitSphere C₀(X, ℝ) → NormedSpace.positiveUnitSphere C₀(Y, ℝ))
    (hΦ_iso : Isometry Φ) (hΦ_surj : Function.Surjective Φ) :
    ∃! T : C₀(X, ℝ) ≃ₗᵢ[ℝ] C₀(Y, ℝ),
      ∀ f : NormedSpace.positiveUnitSphere C₀(X, ℝ),
        T (f : C₀(X, ℝ)) = (Φ f : C₀(Y, ℝ)) := by
  obtain ⟨σ, hσ⟩ := exists_homeomorph_comp_of_surjective_isometry Φ hΦ_iso hΦ_surj
  let T : C₀(X, ℝ) ≃ₗᵢ[ℝ] C₀(Y, ℝ) := congrLeft ℝ ℝ σ.symm
  have hT_ext : ∀ f : NormedSpace.positiveUnitSphere C₀(X, ℝ),
      T (f : C₀(X, ℝ)) = (Φ f : C₀(Y, ℝ)) := by
    intro f
    ext y
    rw [hσ f, coe_comp_to_continuous_fun, Function.comp_apply]
    exact congrLeft_apply (R := ℝ) (E := ℝ) σ.symm (f : C₀(X, ℝ)) y
  refine ⟨T, hT_ext, fun T' hT' ↦ ?_⟩
  let φ : Y ≃ₜ X := banachStoneHomeomorph T'
  let u : C(Y, ℝ) := banachStoneWeight T'
  have hu_pos : ∀ y : Y, u y = 1 := by
    intro y
    obtain ⟨fᵧ, hfᵧ⟩ := nonempty_peakSet (K := X) (φ y)
    have hu_nonneg : 0 ≤ u y := by
      have h1 : u y = u y * (fᵧ : C₀(X, ℝ)) (φ y) := by rw [mem_peakSet.mp hfᵧ, mul_one]
      have h2 : T' (fᵧ : C₀(X, ℝ)) y = u y * (fᵧ : C₀(X, ℝ)) (φ y) :=
        apply_eq_banachStoneWeight_mul T' (fᵧ : C₀(X, ℝ)) y
      rw [h1, ← h2, hT' fᵧ]
      exact apply_nonneg_of_mem_positiveUnitSphere (Φ fᵧ).2 y
    have hu_norm : |u y| = 1 := by
      rw [← Real.norm_eq_abs]
      exact norm_banachStoneWeight T' y
    rwa [abs_of_nonneg hu_nonneg] at hu_norm
  have hφ_eq : φ = σ := by
    refine Homeomorph.ext fun y ↦ ?_
    by_contra hne
    obtain ⟨v, hv_one, hv_zero, hv_Icc⟩ :=
      exists_apply_eq_one_of_isOpen (isOpen_compl_singleton (x := σ y))
        (mem_compl_singleton_iff.mpr hne)
    let fᵥ : NormedSpace.positiveUnitSphere C₀(X, ℝ) :=
      ⟨v, mem_positiveUnitSphere_of_mem_Icc hv_Icc hv_one⟩
    have hL : T' (fᵥ : C₀(X, ℝ)) y = 1 := by
      rw [apply_eq_banachStoneWeight_mul T' (fᵥ : C₀(X, ℝ)) y, hu_pos y, one_mul]
      exact hv_one
    have hR : T' (fᵥ : C₀(X, ℝ)) y = 0 := by
      rw [hT' fᵥ, hσ fᵥ, coe_comp_to_continuous_fun, Function.comp_apply]
      exact hv_zero (σ y) (by simp)
    linarith
  ext f y
  rw [apply_eq_banachStoneWeight_mul T' f y, hu_pos y, one_mul]
  change f (φ y) = T f y
  rw [hφ_eq]
  exact (congrLeft_apply (R := ℝ) (E := ℝ) σ.symm f y).symm

end MainTheorems

end Papers.arxiv_2601_17704
