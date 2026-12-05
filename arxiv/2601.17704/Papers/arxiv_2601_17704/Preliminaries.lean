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

public import PaperLib.Analysis.Normed.PositiveSphere.Basic
public import PaperLib.Topology.ContinuousMap.Cocompact.Order

import PaperLib.Topology.ContinuousMap.Cocompact.Density

/-!
# Positive Unit Spheres, Maximum Sets, Zero Sets, and Peak Sets on $C_0(K, \mathbb{R})$

This module works on the canonical positive unit sphere
`NormedSpace.positiveUnitSphere C₀(K, ℝ)` ($S(C_0(K))^+$) of continuous real-valued functions
vanishing at infinity on a topological space $K$, introduces maximum sets $M_K(f)$, zero sets
$Z_K(f)$, open unit-distance neighborhoods $D_K(f)$, and peak sets $P_K(t_0)$, and proves the
preliminary characterizations needed for Tingley's problem on $S(C_0(X))^+$ under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2601_17704.maxSet`, `Papers.arxiv_2601_17704.zeroSet`,
  `Papers.arxiv_2601_17704.openUnitBall`, `Papers.arxiv_2601_17704.peakSet`: maximum sets,
  zero sets, unit-ball neighborhoods inside `NormedSpace.positiveUnitSphere C₀(K, ℝ)`, and peak
  sets at points of $K$.
- `Papers.arxiv_2601_17704.exists_norm_eq_norm`, `Papers.arxiv_2601_17704.isCompact_maxSet`,
  `Papers.arxiv_2601_17704.nonempty_maxSet`, `Papers.arxiv_2601_17704.nonempty_peakSet`:
  norm attainment, compactness and nonemptiness of maximum sets, and nonemptiness of peak sets.
- `Papers.arxiv_2601_17704.mem_openUnitBall_iff`: characterization of $h \in D_K(f)$ via
  disjointness $M_K(h) \cap Z_K(f) = \emptyset = Z_K(h) \cap M_K(f)$.
- `Papers.arxiv_2601_17704.eq_of_peakSet_subset`: point separation
  $P_K(t_0) \subseteq P_K(t_1) \implies t_0 = t_1$ on locally compact Hausdorff spaces.
- `Papers.arxiv_2601_17704.openUnitBall_subset_of_maxSet_subset_of_zeroSet_subset` and
  `Papers.arxiv_2601_17704.maxSet_subset_of_openUnitBall_subset`: inclusions between
  $D_K(f), D_K(g)$ and $M_K(g), M_K(f), Z_K(g), Z_K(f)$.

## Source correspondence

- Source file: `2508v16.tex` (`arXiv:2601.17704v1`)
- `\label{sect2}`: `NormedSpace.positiveUnitSphere`,
  `Papers.arxiv_2601_17704.maxSet`, `Papers.arxiv_2601_17704.zeroSet`,
  `Papers.arxiv_2601_17704.openUnitBall`, `Papers.arxiv_2601_17704.openUnitBall_nonempty`.
- `\label{lem3.1}`: `Papers.arxiv_2601_17704.mem_openUnitBall_iff`.
- `\label{lem3.2}`: `Papers.arxiv_2601_17704.peakSet`,
  `Papers.arxiv_2601_17704.eq_of_peakSet_subset`.
- `\label{lem3.3}`:
  `Papers.arxiv_2601_17704.openUnitBall_subset_of_maxSet_subset_of_zeroSet_subset`,
  `Papers.arxiv_2601_17704.maxSet_subset_of_openUnitBall_subset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_17704

open Filter Metric Set ZeroAtInftyContinuousMap
open scoped Topology ZeroAtInfty

section PositiveUnitSphere

variable {K : Type*} [TopologicalSpace K]

/-- Any function in `NormedSpace.positiveUnitSphere C₀(K, ℝ)` has supremum norm `1`. -/
theorem norm_eq_one_of_mem_positiveUnitSphere {f : C₀(K, ℝ)}
    (hf : f ∈ NormedSpace.positiveUnitSphere C₀(K, ℝ)) : ‖f‖ = 1 :=
  ((NormedSpace.mem_positiveUnitSphere_iff C₀(K, ℝ)).mp hf).1

/-- Any function in `NormedSpace.positiveUnitSphere C₀(K, ℝ)` is pointwise nonnegative. -/
theorem nonneg_of_mem_positiveUnitSphere {f : C₀(K, ℝ)}
    (hf : f ∈ NormedSpace.positiveUnitSphere C₀(K, ℝ)) : 0 ≤ f :=
  ((NormedSpace.mem_positiveUnitSphere_iff C₀(K, ℝ)).mp hf).2

/-- Pointwise nonnegativity of an element of `NormedSpace.positiveUnitSphere C₀(K, ℝ)`. -/
theorem apply_nonneg_of_mem_positiveUnitSphere {f : C₀(K, ℝ)}
    (hf : f ∈ NormedSpace.positiveUnitSphere C₀(K, ℝ)) (t : K) : 0 ≤ f t :=
  ZeroAtInftyContinuousMap.le_def.mp (nonneg_of_mem_positiveUnitSphere hf) t

/-- Pointwise upper bound `1` for an element of `NormedSpace.positiveUnitSphere C₀(K, ℝ)`. -/
theorem apply_le_one_of_mem_positiveUnitSphere {f : C₀(K, ℝ)}
    (hf : f ∈ NormedSpace.positiveUnitSphere C₀(K, ℝ)) (t : K) : f t ≤ 1 := by
  have hnorm : |f t| ≤ 1 := by
    rw [← Real.norm_eq_abs, ← norm_eq_one_of_mem_positiveUnitSphere hf]
    exact norm_coe_le_norm f t
  exact (le_abs_self (f t)).trans hnorm

/-- Every value of an element of `NormedSpace.positiveUnitSphere C₀(K, ℝ)` lies in `[0, 1]`. -/
theorem apply_mem_Icc_of_mem_positiveUnitSphere {f : C₀(K, ℝ)}
    (hf : f ∈ NormedSpace.positiveUnitSphere C₀(K, ℝ)) (t : K) : f t ∈ Icc (0 : ℝ) 1 :=
  ⟨apply_nonneg_of_mem_positiveUnitSphere hf t, apply_le_one_of_mem_positiveUnitSphere hf t⟩

/-- A function `u : C₀(K, ℝ)` taking values in `[0, 1]` and attaining `1` at some point belongs to
`NormedSpace.positiveUnitSphere C₀(K, ℝ)`. -/
theorem mem_positiveUnitSphere_of_mem_Icc {u : C₀(K, ℝ)} (hIcc : ∀ t : K, u t ∈ Icc (0 : ℝ) 1)
    {t₀ : K} (ht₀ : u t₀ = 1) : u ∈ NormedSpace.positiveUnitSphere C₀(K, ℝ) := by
  have hu_nonneg : 0 ≤ u := ZeroAtInftyContinuousMap.le_def.mpr fun t ↦ (hIcc t).1
  have hu_le : ‖u‖ ≤ 1 := (norm_le zero_le_one).mpr fun t ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hIcc t).1]
    exact (hIcc t).2
  have hu_ge : 1 ≤ ‖u‖ := by
    have hpt : ‖u t₀‖ ≤ ‖u‖ := norm_coe_le_norm u t₀
    rwa [ht₀, norm_one] at hpt
  exact (NormedSpace.mem_positiveUnitSphere_iff C₀(K, ℝ)).mpr ⟨le_antisymm hu_le hu_ge, hu_nonneg⟩

/-- If `NormedSpace.positiveUnitSphere C₀(K, ℝ)` is nonempty, then `K` is nonempty. -/
theorem nonempty_of_nonempty_positiveUnitSphere
    (hK : (NormedSpace.positiveUnitSphere C₀(K, ℝ)).Nonempty) : Nonempty K := by
  obtain ⟨f, hf⟩ := hK
  by_contra hEmpty
  rw [not_nonempty_iff] at hEmpty
  have hf0 : f = 0 := eq_of_empty f 0
  have h1 : (1 : ℝ) = 0 := by rw [← norm_eq_one_of_mem_positiveUnitSphere hf, hf0, norm_zero]
  exact one_ne_zero h1

/-- Every nonzero `g : C₀(K, ℝ)` attains its supremum norm at some point of `K`. -/
theorem exists_norm_eq_norm (g : C₀(K, ℝ)) (hg : 0 < ‖g‖) :
    ∃ t₀ : K, ‖g t₀‖ = ‖g‖ := by
  set r : ℝ := ‖g‖ / 2
  have hr_pos : 0 < r := half_pos hg
  obtain ⟨L, hL_comp, hL_ball⟩ :=
    mem_cocompact.mp (zero_at_infty g (Metric.ball_mem_nhds 0 hr_pos))
  let S : Set K := {t : K | r ≤ ‖g t‖}
  have hS_closed : IsClosed S := isClosed_le continuous_const (map_continuous g).norm
  have hSL : S ⊆ L := by
    intro t ht
    by_contra htL
    have hlt : ‖g t‖ < r := by
      simpa only [mem_preimage, Metric.mem_ball, dist_zero_right] using hL_ball htL
    exact not_lt_of_ge ht hlt
  have hS_comp : IsCompact S := hL_comp.of_isClosed_subset hS_closed hSL
  have hS_ne : S.Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    have hle : ‖g‖ ≤ r := (norm_le hr_pos.le).mpr fun t ↦ by
      have ht : t ∉ S := by rw [hEmpty]; exact notMem_empty t
      exact (not_le.mp ht).le
    have hr_def : r = ‖g‖ / 2 := rfl
    linarith
  obtain ⟨t₀, -, ht₀_max⟩ := hS_comp.exists_isMaxOn hS_ne (map_continuous g).norm.continuousOn
  have hall : ∀ t : K, ‖g t‖ ≤ ‖g t₀‖ := by
    intro t
    by_cases htS : t ∈ S
    · exact ht₀_max htS
    · have ht_lt : ‖g t‖ < r := not_le.mp htS
      have ht₀_ge : r ≤ ‖g t₀‖ := by
        obtain ⟨t₁, ht₁S⟩ := hS_ne
        exact ht₁S.trans (ht₀_max ht₁S)
      exact ht_lt.le.trans ht₀_ge
  refine ⟨t₀, le_antisymm (norm_coe_le_norm g t₀) ?_⟩
  exact (norm_le (norm_nonneg (g t₀))).mpr hall

/-- On a locally compact Hausdorff space `K`, `NormedSpace.positiveUnitSphere C₀(K, ℝ)` is nonempty
if and only if `K` is nonempty. -/
theorem nonempty_positiveUnitSphere_iff [LocallyCompactSpace K] [T2Space K] :
    (NormedSpace.positiveUnitSphere C₀(K, ℝ)).Nonempty ↔ Nonempty K := by
  refine ⟨nonempty_of_nonempty_positiveUnitSphere, fun ⟨t₀⟩ ↦ ?_⟩
  obtain ⟨u, hut₀, -, hu_Icc⟩ := exists_apply_eq_one_of_isOpen isOpen_univ (mem_univ t₀)
  exact ⟨u, mem_positiveUnitSphere_of_mem_Icc hu_Icc hut₀⟩

end PositiveUnitSphere

section SetsAndNeighborhoods

/-- The peak set `P_K(t₀) = {h ∈ S(C₀(K))⁺ | h t₀ = 1}` of positive unit-sphere functions
peaking at `t₀ : K`. -/
def peakSet (K : Type*) [TopologicalSpace K] (t₀ : K) :
    Set (NormedSpace.positiveUnitSphere C₀(K, ℝ)) :=
  {h : NormedSpace.positiveUnitSphere C₀(K, ℝ) | (h : C₀(K, ℝ)) t₀ = 1}

variable {K : Type*} [TopologicalSpace K]

/-- The maximum set `M_K(f) = {t : K | f t = 1}` of `f : C₀(K, ℝ)`. -/
def maxSet (f : C₀(K, ℝ)) : Set K :=
  {t : K | f t = 1}

/-- Definitional unfolding of `Papers.arxiv_2601_17704.maxSet`. -/
lemma maxSet_def (f : C₀(K, ℝ)) : maxSet f = {t : K | f t = 1} := by
  ext t
  rfl

/-- Membership characterization for `Papers.arxiv_2601_17704.maxSet`. -/
@[simp, grind =]
theorem mem_maxSet {f : C₀(K, ℝ)} {t : K} : t ∈ maxSet f ↔ f t = 1 :=
  Iff.rfl

/-- The maximum set `maxSet f` is closed in `K`. -/
theorem isClosed_maxSet (f : C₀(K, ℝ)) : IsClosed (maxSet f) := by
  rw [maxSet_def]
  exact isClosed_singleton.preimage (map_continuous f)

/-- The maximum set `maxSet f` of any `f : C₀(K, ℝ)` is compact. -/
theorem isCompact_maxSet (f : C₀(K, ℝ)) : IsCompact (maxSet f) := by
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨L, hL_comp, hL_ball⟩ :=
    mem_cocompact.mp (zero_at_infty f (Metric.ball_mem_nhds 0 hr))
  have hsub : maxSet f ⊆ L := by
    intro t ht
    by_contra htL
    have hlt : ‖f t‖ < 1 / 2 := by
      simpa only [mem_preimage, Metric.mem_ball, dist_zero_right] using hL_ball htL
    have hft : f t = 1 := mem_maxSet.mp ht
    rw [hft, norm_one] at hlt
    norm_num at hlt
  exact hL_comp.of_isClosed_subset (isClosed_maxSet f) hsub

/-- Every element of `NormedSpace.positiveUnitSphere C₀(K, ℝ)` attains the value `1`, so its
maximum set is nonempty. -/
theorem nonempty_maxSet {f : C₀(K, ℝ)} (hf : f ∈ NormedSpace.positiveUnitSphere C₀(K, ℝ)) :
    (maxSet f).Nonempty := by
  have hf1 : ‖f‖ = 1 := norm_eq_one_of_mem_positiveUnitSphere hf
  obtain ⟨t₀, ht₀⟩ := exists_norm_eq_norm f (by rw [hf1]; exact zero_lt_one)
  rw [hf1, Real.norm_eq_abs, abs_of_nonneg (apply_nonneg_of_mem_positiveUnitSphere hf t₀)] at ht₀
  exact ⟨t₀, mem_maxSet.mpr ht₀⟩

/-- The zero set `Z_K(f) = {t : K | f t = 0}` of `f : C₀(K, ℝ)`. -/
def zeroSet (f : C₀(K, ℝ)) : Set K :=
  {t : K | f t = 0}

/-- Definitional unfolding of `Papers.arxiv_2601_17704.zeroSet`. -/
lemma zeroSet_def (f : C₀(K, ℝ)) : zeroSet f = {t : K | f t = 0} := by
  ext t
  rfl

/-- Membership characterization for `Papers.arxiv_2601_17704.zeroSet`. -/
@[simp, grind =]
theorem mem_zeroSet {f : C₀(K, ℝ)} {t : K} : t ∈ zeroSet f ↔ f t = 0 :=
  Iff.rfl

/-- The zero set `zeroSet f` is closed in `K`. -/
theorem isClosed_zeroSet (f : C₀(K, ℝ)) : IsClosed (zeroSet f) := by
  rw [zeroSet_def]
  exact isClosed_singleton.preimage (map_continuous f)

/-- For any `f : C₀(K, ℝ)`, the maximum set and zero set of `f` are disjoint. -/
theorem disjoint_maxSet_zeroSet (f : C₀(K, ℝ)) : Disjoint (maxSet f) (zeroSet f) := by
  refine Set.disjoint_left.mpr fun t hM hZ ↦ ?_
  have h1 : f t = 1 := mem_maxSet.mp hM
  have h0 : f t = 0 := mem_zeroSet.mp hZ
  linarith

/-- For any `f : C₀(K, ℝ)`, `maxSet f ∩ zeroSet f = ∅`. -/
theorem maxSet_inter_zeroSet_eq_empty (f : C₀(K, ℝ)) : maxSet f ∩ zeroSet f = ∅ :=
  (disjoint_maxSet_zeroSet f).inter_eq

/-- For any `f : C₀(K, ℝ)`, `zeroSet f ∩ maxSet f = ∅`. -/
theorem zeroSet_inter_maxSet_eq_empty (f : C₀(K, ℝ)) : zeroSet f ∩ maxSet f = ∅ :=
  (disjoint_maxSet_zeroSet f).symm.inter_eq

/-- The open unit-distance neighborhood `D_K(f) = {h ∈ S(C₀(K))⁺ | ‖h - f‖ < 1}` around
`f ∈ S(C₀(K))⁺`. -/
def openUnitBall (f : NormedSpace.positiveUnitSphere C₀(K, ℝ)) :
    Set (NormedSpace.positiveUnitSphere C₀(K, ℝ)) :=
  {h : NormedSpace.positiveUnitSphere C₀(K, ℝ) | ‖(h : C₀(K, ℝ)) - (f : C₀(K, ℝ))‖ < 1}

/-- Definitional unfolding of `Papers.arxiv_2601_17704.openUnitBall`. -/
lemma openUnitBall_def (f : NormedSpace.positiveUnitSphere C₀(K, ℝ)) :
    openUnitBall f =
      {h : NormedSpace.positiveUnitSphere C₀(K, ℝ) | ‖(h : C₀(K, ℝ)) - (f : C₀(K, ℝ))‖ < 1} := by
  ext h
  rfl

/-- Membership characterization for `Papers.arxiv_2601_17704.openUnitBall`. -/
@[simp, grind =]
theorem mem_openUnitBall {f h : NormedSpace.positiveUnitSphere C₀(K, ℝ)} :
    h ∈ openUnitBall f ↔ ‖(h : C₀(K, ℝ)) - (f : C₀(K, ℝ))‖ < 1 :=
  Iff.rfl

/-- Distance characterization of membership in `openUnitBall f`. -/
theorem mem_openUnitBall_iff_dist {f h : NormedSpace.positiveUnitSphere C₀(K, ℝ)} :
    h ∈ openUnitBall f ↔ dist h f < 1 := by
  rw [mem_openUnitBall, Subtype.dist_eq, dist_eq_norm]

/-- Every element `f : NormedSpace.positiveUnitSphere C₀(K, ℝ)` lies in `openUnitBall f`. -/
theorem mem_openUnitBall_self (f : NormedSpace.positiveUnitSphere C₀(K, ℝ)) :
    f ∈ openUnitBall f := by
  rw [mem_openUnitBall, sub_self, norm_zero]
  exact zero_lt_one

/-- For every `f : NormedSpace.positiveUnitSphere C₀(K, ℝ)`, `openUnitBall f` is nonempty. -/
theorem openUnitBall_nonempty (f : NormedSpace.positiveUnitSphere C₀(K, ℝ)) :
    (openUnitBall f).Nonempty :=
  ⟨f, mem_openUnitBall_self f⟩

/-- Definitional unfolding of `Papers.arxiv_2601_17704.peakSet`. -/
lemma peakSet_def (t₀ : K) :
    peakSet K t₀ = {h : NormedSpace.positiveUnitSphere C₀(K, ℝ) | (h : C₀(K, ℝ)) t₀ = 1} := by
  ext h
  rfl

/-- Membership characterization for `Papers.arxiv_2601_17704.peakSet`. -/
@[simp, grind =]
theorem mem_peakSet {t₀ : K} {h : NormedSpace.positiveUnitSphere C₀(K, ℝ)} :
    h ∈ peakSet K t₀ ↔ (h : C₀(K, ℝ)) t₀ = 1 :=
  Iff.rfl

/-- An element `h : NormedSpace.positiveUnitSphere C₀(K, ℝ)` peaks at `t₀` if and only if
`t₀ ∈ maxSet (h : C₀(K, ℝ))`. -/
theorem mem_peakSet_iff_mem_maxSet {t₀ : K} {h : NormedSpace.positiveUnitSphere C₀(K, ℝ)} :
    h ∈ peakSet K t₀ ↔ t₀ ∈ maxSet (h : C₀(K, ℝ)) := by
  rw [mem_peakSet, mem_maxSet]

/-- On a locally compact Hausdorff space `K`, the peak set `peakSet K t₀` is nonempty at every
point `t₀ : K`. -/
theorem nonempty_peakSet [LocallyCompactSpace K] [T2Space K] (t₀ : K) :
    (peakSet K t₀).Nonempty := by
  obtain ⟨u, hut₀, -, hu_Icc⟩ := exists_apply_eq_one_of_isOpen isOpen_univ (mem_univ t₀)
  exact ⟨⟨u, mem_positiveUnitSphere_of_mem_Icc hu_Icc hut₀⟩, mem_peakSet.mpr hut₀⟩

end SetsAndNeighborhoods

section PreliminaryLemmas

variable {K : Type*} [TopologicalSpace K]

/-- For `f, h : NormedSpace.positiveUnitSphere C₀(K, ℝ)`, `h ∈ openUnitBall f` if and only if
`maxSet h ∩ zeroSet f = ∅` and `zeroSet h ∩ maxSet f = ∅`. -/
theorem mem_openUnitBall_iff (f h : NormedSpace.positiveUnitSphere C₀(K, ℝ)) :
    h ∈ openUnitBall f ↔
      maxSet (h : C₀(K, ℝ)) ∩ zeroSet (f : C₀(K, ℝ)) = ∅ ∧
        zeroSet (h : C₀(K, ℝ)) ∩ maxSet (f : C₀(K, ℝ)) = ∅ := by
  rw [mem_openUnitBall]
  refine ⟨fun hlt ↦ ⟨?_, ?_⟩, fun ⟨hMZ, hZM⟩ ↦ ?_⟩
  · refine Set.eq_empty_iff_forall_notMem.mpr fun t₀ ⟨ht₀h, ht₀f⟩ ↦ ?_
    have hh1 : (h : C₀(K, ℝ)) t₀ = 1 := mem_maxSet.mp ht₀h
    have hf0 : (f : C₀(K, ℝ)) t₀ = 0 := mem_zeroSet.mp ht₀f
    have hle : 1 ≤ ‖(h : C₀(K, ℝ)) - (f : C₀(K, ℝ))‖ := by
      have hpt := norm_coe_le_norm ((h : C₀(K, ℝ)) - (f : C₀(K, ℝ))) t₀
      have hsub : ((h : C₀(K, ℝ)) - (f : C₀(K, ℝ))) t₀ = 1 := by
        change (h : C₀(K, ℝ)) t₀ - (f : C₀(K, ℝ)) t₀ = 1
        rw [hh1, hf0, sub_zero]
      rwa [hsub, norm_one] at hpt
    exact not_lt_of_ge hle hlt
  · refine Set.eq_empty_iff_forall_notMem.mpr fun t₁ ⟨ht₁h, ht₁f⟩ ↦ ?_
    have hh0 : (h : C₀(K, ℝ)) t₁ = 0 := mem_zeroSet.mp ht₁h
    have hf1 : (f : C₀(K, ℝ)) t₁ = 1 := mem_maxSet.mp ht₁f
    have hle : 1 ≤ ‖(h : C₀(K, ℝ)) - (f : C₀(K, ℝ))‖ := by
      have hpt := norm_coe_le_norm ((h : C₀(K, ℝ)) - (f : C₀(K, ℝ))) t₁
      have hsub : ((h : C₀(K, ℝ)) - (f : C₀(K, ℝ))) t₁ = -1 := by
        change (h : C₀(K, ℝ)) t₁ - (f : C₀(K, ℝ)) t₁ = -1
        rw [hh0, hf1, zero_sub]
      rwa [hsub, norm_neg, norm_one] at hpt
    exact not_lt_of_ge hle hlt
  · have hbound : ‖(h : C₀(K, ℝ)) - (f : C₀(K, ℝ))‖ ≤ 1 := by
      refine (norm_le zero_le_one).mpr fun t ↦ ?_
      have hht := apply_mem_Icc_of_mem_positiveUnitSphere h.2 t
      have hft := apply_mem_Icc_of_mem_positiveUnitSphere f.2 t
      rw [Real.norm_eq_abs, abs_le]
      change -1 ≤ (h : C₀(K, ℝ)) t - (f : C₀(K, ℝ)) t ∧
        (h : C₀(K, ℝ)) t - (f : C₀(K, ℝ)) t ≤ 1
      exact ⟨by linarith [hht.1, hft.2], by linarith [hht.2, hft.1]⟩
    refine lt_of_le_of_ne hbound fun heq ↦ ?_
    obtain ⟨s₀, hs₀⟩ := exists_norm_eq_norm ((h : C₀(K, ℝ)) - (f : C₀(K, ℝ)))
      (by rw [heq]; exact zero_lt_one)
    rw [heq, Real.norm_eq_abs] at hs₀
    rcases (abs_eq zero_le_one).mp hs₀ with hpos | hneg
    · have hh_Icc := apply_mem_Icc_of_mem_positiveUnitSphere h.2 s₀
      have hf_Icc := apply_mem_Icc_of_mem_positiveUnitSphere f.2 s₀
      have hdiff : (h : C₀(K, ℝ)) s₀ - (f : C₀(K, ℝ)) s₀ = 1 := hpos
      have hh1 : (h : C₀(K, ℝ)) s₀ = 1 := by linarith [hh_Icc.2, hf_Icc.1]
      have hf0 : (f : C₀(K, ℝ)) s₀ = 0 := by linarith [hh_Icc.2, hf_Icc.1]
      have hmem : s₀ ∈ maxSet (h : C₀(K, ℝ)) ∩ zeroSet (f : C₀(K, ℝ)) :=
        ⟨mem_maxSet.mpr hh1, mem_zeroSet.mpr hf0⟩
      rw [hMZ] at hmem
      exact hmem
    · have hh_Icc := apply_mem_Icc_of_mem_positiveUnitSphere h.2 s₀
      have hf_Icc := apply_mem_Icc_of_mem_positiveUnitSphere f.2 s₀
      have hdiff : (h : C₀(K, ℝ)) s₀ - (f : C₀(K, ℝ)) s₀ = -1 := hneg
      have hh0 : (h : C₀(K, ℝ)) s₀ = 0 := by linarith [hh_Icc.1, hf_Icc.2]
      have hf1 : (f : C₀(K, ℝ)) s₀ = 1 := by linarith [hh_Icc.1, hf_Icc.2]
      have hmem : s₀ ∈ zeroSet (h : C₀(K, ℝ)) ∩ maxSet (f : C₀(K, ℝ)) :=
        ⟨mem_zeroSet.mpr hh0, mem_maxSet.mpr hf1⟩
      rw [hZM] at hmem
      exact hmem

/-- On a locally compact Hausdorff space `K`, if `peakSet K t₀ ⊆ peakSet K t₁`, then `t₀ = t₁`.
-/
theorem eq_of_peakSet_subset [LocallyCompactSpace K] [T2Space K] {t₀ t₁ : K}
    (hsub : peakSet K t₀ ⊆ peakSet K t₁) : t₀ = t₁ := by
  by_contra hne
  have hmemU : t₀ ∈ ({t₁}ᶜ : Set K) := mem_compl_singleton_iff.mpr hne
  obtain ⟨u, hut₀, hu_zero, hu_Icc⟩ :=
    exists_apply_eq_one_of_isOpen (isOpen_compl_singleton (x := t₁)) hmemU
  let f₀ : NormedSpace.positiveUnitSphere C₀(K, ℝ) :=
    ⟨u, mem_positiveUnitSphere_of_mem_Icc hu_Icc hut₀⟩
  have hf₀_t₀ : f₀ ∈ peakSet K t₀ := mem_peakSet.mpr hut₀
  have hf₀_t₁ : f₀ ∈ peakSet K t₁ := hsub hf₀_t₀
  have hut₁ : u t₁ = 0 := hu_zero t₁ (by simp)
  have hf₀_val : (f₀ : C₀(K, ℝ)) t₁ = 1 := mem_peakSet.mp hf₀_t₁
  change u t₁ = 1 at hf₀_val
  rw [hut₁] at hf₀_val
  exact zero_ne_one hf₀_val

/-- For `f, g : NormedSpace.positiveUnitSphere C₀(K, ℝ)`, if `maxSet g ⊆ maxSet f` and
`zeroSet g ⊆ zeroSet f`, then `openUnitBall f ⊆ openUnitBall g`. -/
theorem openUnitBall_subset_of_maxSet_subset_of_zeroSet_subset
    {f g : NormedSpace.positiveUnitSphere C₀(K, ℝ)}
    (hM : maxSet (g : C₀(K, ℝ)) ⊆ maxSet (f : C₀(K, ℝ)))
    (hZ : zeroSet (g : C₀(K, ℝ)) ⊆ zeroSet (f : C₀(K, ℝ))) :
    openUnitBall f ⊆ openUnitBall g := by
  intro h hh
  obtain ⟨hMZ, hZM⟩ := (mem_openUnitBall_iff f h).mp hh
  refine (mem_openUnitBall_iff g h).mpr ⟨?_, ?_⟩
  · refine Set.eq_empty_iff_forall_notMem.mpr fun t ⟨htMh, htZg⟩ ↦ ?_
    have ht_in : t ∈ maxSet (h : C₀(K, ℝ)) ∩ zeroSet (f : C₀(K, ℝ)) := ⟨htMh, hZ htZg⟩
    rw [hMZ] at ht_in
    exact ht_in
  · refine Set.eq_empty_iff_forall_notMem.mpr fun t ⟨htZh, htMg⟩ ↦ ?_
    have ht_in : t ∈ zeroSet (h : C₀(K, ℝ)) ∩ maxSet (f : C₀(K, ℝ)) := ⟨htZh, hM htMg⟩
    rw [hZM] at ht_in
    exact ht_in

/-- On a locally compact Hausdorff space `K`, if `openUnitBall f ⊆ openUnitBall g`, then
`maxSet g ⊆ maxSet f`. -/
theorem maxSet_subset_of_openUnitBall_subset [LocallyCompactSpace K] [T2Space K]
    {f g : NormedSpace.positiveUnitSphere C₀(K, ℝ)} (hD : openUnitBall f ⊆ openUnitBall g) :
    maxSet (g : C₀(K, ℝ)) ⊆ maxSet (f : C₀(K, ℝ)) := by
  intro y₀ hy₀g
  by_contra hy₀f
  have hMf_comp : IsCompact (maxSet (f : C₀(K, ℝ))) := isCompact_maxSet (f : C₀(K, ℝ))
  have hMf_sub : maxSet (f : C₀(K, ℝ)) ⊆ ({y₀}ᶜ : Set K) := fun t ht heq ↦
    hy₀f (mem_singleton_iff.mp heq ▸ ht)
  obtain ⟨v₀, hv₀_one, hv₀_supp, hv₀_Icc⟩ :=
    exists_eqOn_one_of_isCompact_subset_isOpen hMf_comp (isOpen_compl_singleton (x := y₀)) hMf_sub
  have hv₀_y₀ : v₀ y₀ = 0 :=
    Function.notMem_support.mp fun hsup ↦ (hv₀_supp hsup) rfl
  let w₀ : C₀(K, ℝ) := v₀ * (f : C₀(K, ℝ))
  have hw₀_Icc : ∀ t : K, w₀ t ∈ Icc (0 : ℝ) 1 := by
    intro t
    have hv := hv₀_Icc t
    have hf := apply_mem_Icc_of_mem_positiveUnitSphere f.2 t
    change v₀ t * (f : C₀(K, ℝ)) t ∈ Icc (0 : ℝ) 1
    exact ⟨mul_nonneg hv.1 hf.1, (mul_le_of_le_one_left hf.1 hv.2).trans hf.2⟩
  obtain ⟨x₁, hx₁⟩ := nonempty_maxSet f.2
  have hw₀_x₁ : w₀ x₁ = 1 := by
    change v₀ x₁ * (f : C₀(K, ℝ)) x₁ = 1
    rw [hv₀_one hx₁, Pi.one_apply, mem_maxSet.mp hx₁, mul_one]
  let w : NormedSpace.positiveUnitSphere C₀(K, ℝ) :=
    ⟨w₀, mem_positiveUnitSphere_of_mem_Icc hw₀_Icc hw₀_x₁⟩
  have hMw_eq : maxSet (w : C₀(K, ℝ)) = maxSet (f : C₀(K, ℝ)) := by
    ext t
    simp only [mem_maxSet]
    refine ⟨fun hwt ↦ ?_, fun hft ↦ ?_⟩
    · have hv := hv₀_Icc t
      have hf := apply_mem_Icc_of_mem_positiveUnitSphere f.2 t
      change v₀ t * (f : C₀(K, ℝ)) t = 1 at hwt
      nlinarith [hv.1, hv.2, hf.1, hf.2]
    · change v₀ t * (f : C₀(K, ℝ)) t = 1
      rw [hv₀_one hft, Pi.one_apply, hft, mul_one]
  have hy₀_Zw : y₀ ∈ zeroSet (w : C₀(K, ℝ)) := by
    rw [mem_zeroSet]
    change v₀ y₀ * (f : C₀(K, ℝ)) y₀ = 0
    rw [hv₀_y₀, zero_mul]
  have hw_in_Df : w ∈ openUnitBall f := by
    refine (mem_openUnitBall_iff f w).mpr ⟨?_, ?_⟩
    · rw [hMw_eq]
      exact maxSet_inter_zeroSet_eq_empty (f : C₀(K, ℝ))
    · rw [← hMw_eq]
      exact zeroSet_inter_maxSet_eq_empty (w : C₀(K, ℝ))
  have hw_in_Dg : w ∈ openUnitBall g := hD hw_in_Df
  have hZM := ((mem_openUnitBall_iff g w).mp hw_in_Dg).2
  have hmem : y₀ ∈ zeroSet (w : C₀(K, ℝ)) ∩ maxSet (g : C₀(K, ℝ)) := ⟨hy₀_Zw, hy₀g⟩
  rw [hZM] at hmem
  exact hmem

end PreliminaryLemmas

end Papers.arxiv_2601_17704
