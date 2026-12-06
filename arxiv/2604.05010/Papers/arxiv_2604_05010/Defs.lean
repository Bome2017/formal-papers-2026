module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Mekhontsev, "The aspect ratio of the
   Twin Dragon is 1/φ", arXiv:2604.05010, https://arxiv.org/abs/2604.05010
   (DOI: https://doi.org/10.5281/zenodo.19440753). Original paper copyright (c) 2026 Dmitry
   Mekhontsev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import Mathlib.Probability.ProductMeasure
import PaperLib.Dynamics.IteratedFunctionSystem.OpenSetCondition.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-!
# Similarity Iterated Function Systems on $\mathbb{C}$ and Self-Similar Measures

This module develops equal-contraction similarity and anti-similarity iterated function systems
(IFS) on $\mathbb{C}$ and their unique invariant self-similar probability measures:
1. **Branches and attractors**: `Papers.arxiv_2604_05010.simBranch`,
   `Papers.arxiv_2604_05010.simIFS`, and `Papers.arxiv_2604_05010.ifsAttractor`.
2. **Coding maps and self-similar measures**: `Papers.arxiv_2604_05010.ifsCodingMap`,
   `Papers.arxiv_2604_05010.ifsSelfSimilarMeasure`, fixed-point equations, and uniqueness.

## Main declarations

- `Papers.arxiv_2604_05010.simBranch`, `Papers.arxiv_2604_05010.simIFS`,
  `Papers.arxiv_2604_05010.ifsAttractor`: similarity/anti-similarity IFS.
- `Papers.arxiv_2604_05010.ifsCodingMap`, `Papers.arxiv_2604_05010.ifsSelfSimilarMeasure`,
  `Papers.arxiv_2604_05010.ifsSelfSimilarMeasure_eq_sum_map`,
  `Papers.arxiv_2604_05010.integral_ifsSelfSimilarMeasure_eq_sum`,
  `Papers.arxiv_2604_05010.eq_ifsSelfSimilarMeasure_of_eq_sum_map`: coding map and invariant
  probability measure.

## Source correspondence

- `sec:family`: `Papers.arxiv_2604_05010.simBranch`, `Papers.arxiv_2604_05010.simIFS`,
  `Papers.arxiv_2604_05010.ifsAttractor`, `Papers.arxiv_2604_05010.ifsCodingMap`,
  `Papers.arxiv_2604_05010.ifsSelfSimilarMeasure`
- `eq:fp`: `Papers.arxiv_2604_05010.ifsSelfSimilarMeasure_eq_sum_map`,
  `Papers.arxiv_2604_05010.integral_ifsSelfSimilarMeasure_eq_sum`,
  `Papers.arxiv_2604_05010.eq_ifsSelfSimilarMeasure_of_eq_sum_map`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_05010

open Dynamics

section SimilarityBranchesAndAttractor

open Set TopologicalSpace Metric
open scoped NNReal

variable {ι : Type*}

/-- A similarity (`pres = true`) or anti-similarity (`pres = false`) branch map on $\mathbb{C}$:
$z \mapsto a(s z + t)$ when `pres = true` and $z \mapsto a(s \bar{z} + t)$ when `pres = false`. -/
@[expose]
def simBranch (a s t : ℂ) (pres : Bool) (z : ℂ) : ℂ :=
  if pres then a * (s * z + t) else a * (s * starRingEnd ℂ z + t)

/-- Definitional unfolding of `Papers.arxiv_2604_05010.simBranch`. -/
lemma simBranch_def (a s t : ℂ) (pres : Bool) (z : ℂ) :
    simBranch a s t pres z =
      if pres then a * (s * z + t) else a * (s * starRingEnd ℂ z + t) := rfl
/-- Orientation-preserving specialization of `Papers.arxiv_2604_05010.simBranch`. -/
@[simp, grind =] lemma simBranch_true (a s t z : ℂ) : simBranch a s t true z = a * (s * z + t) :=
  rfl
/-- Orientation-reversing specialization of `Papers.arxiv_2604_05010.simBranch`. -/
@[simp, grind =] lemma simBranch_false (a s t z : ℂ) :
    simBranch a s t false z = a * (s * starRingEnd ℂ z + t) := rfl

/-- Exact Euclidean distance scaling
$\mathrm{dist}(f(z_1), f(z_2)) = \|a\|\,\|s\|\,\mathrm{dist}(z_1, z_2)$. -/
theorem dist_simBranch (a s t : ℂ) (pres : Bool) (z₁ z₂ : ℂ) :
    dist (simBranch a s t pres z₁) (simBranch a s t pres z₂) = ‖a‖ * ‖s‖ * dist z₁ z₂ := by
  cases pres
  · simp only [simBranch_false, dist_eq_norm]
    have hsub : a * (s * starRingEnd ℂ z₁ + t) - a * (s * starRingEnd ℂ z₂ + t) =
        a * s * starRingEnd ℂ (z₁ - z₂) := by rw [map_sub]; ring
    rw [hsub, norm_mul, norm_mul, Complex.norm_conj]
  · simp only [simBranch_true, dist_eq_norm]
    have hsub : a * (s * z₁ + t) - a * (s * z₂ + t) = a * s * (z₁ - z₂) := by ring
    rw [hsub, norm_mul, norm_mul]

/-- `Papers.arxiv_2604_05010.simBranch a s t pres` is $\|a\|\,\|s\|$-Lipschitz on $\mathbb{C}$. -/
lemma lipschitzWith_simBranch (a s t : ℂ) (pres : Bool) :
    LipschitzWith ⟨‖a‖ * ‖s‖, mul_nonneg (norm_nonneg a) (norm_nonneg s)⟩
      (simBranch a s t pres) :=
  LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ (dist_simBranch a s t pres z₁ z₂).le

/-- Every branch `Papers.arxiv_2604_05010.simBranch a s t pres` is continuous on $\mathbb{C}$. -/
lemma continuous_simBranch (a s t : ℂ) (pres : Bool) : Continuous (simBranch a s t pres) :=
  (lipschitzWith_simBranch a s t pres).continuous

/-- When $0 < \|a\| < 1$ and $\|s\| = 1$, `Papers.arxiv_2604_05010.simBranch a s t pres` is a
contracting
similarity on $\mathbb{C}$ with ratio $\|a\|$. -/
theorem isContractingSimilarity_simBranch {a s : ℂ} (ha₀ : 0 < ‖a‖) (ha₁ : ‖a‖ < 1)
    (hs : ‖s‖ = 1) (t : ℂ) (pres : Bool) :
    IsContractingSimilarity ‖a‖ (simBranch a s t pres) :=
  ⟨ha₀, ha₁, fun z₁ z₂ ↦ by rw [dist_simBranch, hs, mul_one]⟩

/-- Equal-contraction similarity/anti-similarity IFS on $\mathbb{C}$ indexed by $\iota$. -/
@[expose]
def simIFS (a : ℂ) (s t : ι → ℂ) (pres : ι → Bool) (k : ι) (z : ℂ) : ℂ :=
  simBranch a (s k) (t k) (pres k) z

/-- Definitional unfolding of `Papers.arxiv_2604_05010.simIFS`. -/
lemma simIFS_def (a : ℂ) (s t : ι → ℂ) (pres : ι → Bool) :
    simIFS a s t pres = fun k z ↦ simBranch a (s k) (t k) (pres k) z := rfl
/-- Pointwise evaluation of `Papers.arxiv_2604_05010.simIFS`. -/
@[simp, grind =] lemma simIFS_apply (a : ℂ) (s t : ι → ℂ) (pres : ι → Bool) (k : ι) (z : ℂ) :
    simIFS a s t pres k z = simBranch a (s k) (t k) (pres k) z := rfl

/-- Distance scaling for a branch of `Papers.arxiv_2604_05010.simIFS` with unit rotations $\|s_k\|
= 1$. -/
theorem dist_simIFS {a : ℂ} {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool)
    (k : ι) (z₁ z₂ : ℂ) :
    dist (simIFS a s t pres k z₁) (simIFS a s t pres k z₂) = ‖a‖ * dist z₁ z₂ := by
  rw [simIFS_apply, simIFS_apply, dist_simBranch, hs k, mul_one]

/-- Continuity of each branch of `Papers.arxiv_2604_05010.simIFS`. -/
lemma continuous_simIFS (a : ℂ) (s t : ι → ℂ) (pres : ι → Bool) (k : ι) :
    Continuous (simIFS a s t pres k) :=
  continuous_simBranch a (s k) (t k) (pres k)

/-- Exact distance scaling
$\mathrm{dist}(F_w(z_1), F_w(z_2)) = \|a\|^{|w|}\,\mathrm{dist}(z_1, z_2)$ for finite-word
compositions of `Papers.arxiv_2604_05010.simIFS`. -/
theorem dist_wordMap_simIFS {a : ℂ} {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ)
    (pres : ι → Bool) (w : Word ι) (z₁ z₂ : ℂ) :
    dist (wordMap (simIFS a s t pres) w z₁) (wordMap (simIFS a s t pres) w z₂) =
      ‖a‖ ^ w.length * dist z₁ z₂ := by
  induction w with
  | nil => simp
  | cons k u ih =>
    rw [wordMap_cons, Function.comp_apply, Function.comp_apply, dist_simIFS hs, ih,
      List.length_cons, pow_succ', mul_assoc]

/-- When $0 < \|a\| < 1$ and $\|s_k\| = 1$, each branch of `Papers.arxiv_2604_05010.simIFS`
satisfies
`Dynamics.IsContractingSimilarity ‖a‖`. -/
theorem isContractingSimilarity_simIFS {a : ℂ} (ha₀ : 0 < ‖a‖) (ha₁ : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool) (k : ι) :
    IsContractingSimilarity ‖a‖ (simIFS a s t pres k) :=
  isContractingSimilarity_simBranch ha₀ ha₁ (hs k) (t k) (pres k)

/-- When $\|a\| < 1$ and $\|s_k\| = 1$, `Papers.arxiv_2604_05010.simIFS a s t pres` is hyperbolic
with factor
$\|a\|$. -/
theorem isHyperbolicIFSWith_simIFS {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    (t : ι → ℂ) (pres : ι → Bool) :
    IsHyperbolicIFSWith ⟨‖a‖, norm_nonneg a⟩ (simIFS a s t pres) :=
  isHyperbolicIFSWith_of_dist_le (norm_nonneg a) ha fun k z₁ z₂ ↦
    (dist_simIFS hs t pres k z₁ z₂).le

/-- When $\|a\| < 1$ and $\|s_k\| = 1$, `Papers.arxiv_2604_05010.simIFS a s t pres` is hyperbolic.
-/
theorem isHyperbolicIFS_simIFS {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    (t : ι → ℂ) (pres : ι → Bool) :
    IsHyperbolicIFS (simIFS a s t pres) :=
  (isHyperbolicIFSWith_simIFS ha hs t pres).isHyperbolicIFS

/-- The unique nonempty compact Hutchinson attractor $A \subseteq \mathbb{C}$ of
`Papers.arxiv_2604_05010.simIFS a s t pres`. -/
@[expose]
noncomputable def ifsAttractor [Fintype ι] [Nonempty ι] {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool) : NonemptyCompacts ℂ :=
  (isHyperbolicIFSWith_simIFS ha hs t pres).attractor

/-- Definitional unfolding of `Papers.arxiv_2604_05010.ifsAttractor`. -/
lemma ifsAttractor_def [Fintype ι] [Nonempty ι] {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool) :
    ifsAttractor ha hs t pres = (isHyperbolicIFSWith_simIFS ha hs t pres).attractor := rfl

/-- Self-similarity identity $\bigcup_{k \in \iota} f_k(A) = A$ for
`Papers.arxiv_2604_05010.ifsAttractor`. -/
@[simp]
theorem iUnion_image_ifsAttractor [Fintype ι] [Nonempty ι] {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool) :
    (⋃ k : ι, simIFS a s t pres k '' (ifsAttractor ha hs t pres : Set ℂ)) =
      (ifsAttractor ha hs t pres : Set ℂ) := by
  have heq := (isHyperbolicIFSWith_simIFS ha hs t pres).attractor_eq
  simpa only [ifsAttractor_def, heq] using
    iUnion_image_attractor (isHyperbolicIFS_simIFS ha hs t pres)

/-- Each branch maps `Papers.arxiv_2604_05010.ifsAttractor` into itself. -/
lemma image_ifsAttractor_subset [Fintype ι] [Nonempty ι] {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool) (k : ι) :
    simIFS a s t pres k '' (ifsAttractor ha hs t pres : Set ℂ) ⊆
      (ifsAttractor ha hs t pres : Set ℂ) :=
  (subset_iUnion (fun j ↦ simIFS a s t pres j '' (ifsAttractor ha hs t pres : Set ℂ)) k).trans
    (iUnion_image_ifsAttractor ha hs t pres).subset

/-- Any nonempty compact set $B \subseteq \mathbb{C}$ satisfying $\bigcup_k f_k(B) = B$ equals
`Papers.arxiv_2604_05010.ifsAttractor`. -/
theorem eq_ifsAttractor_of_iUnion_image_eq [Fintype ι] [Nonempty ι] {a : ℂ} (ha : ‖a‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool) {B : NonemptyCompacts ℂ}
    (hB : (⋃ k : ι, simIFS a s t pres k '' (B : Set ℂ)) = (B : Set ℂ)) :
    B = ifsAttractor ha hs t pres := by
  have heq := (isHyperbolicIFSWith_simIFS ha hs t pres).attractor_eq
  rw [ifsAttractor_def, heq]
  exact eq_attractor_of_iUnion_image_eq (isHyperbolicIFS_simIFS ha hs t pres) hB

end SimilarityBranchesAndAttractor

section CodingMapAndSelfSimilarMeasure

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace Metric
open scoped NNReal ENNReal Topology

variable {ι : Type*}

/-- The canonical symbolic coding map $\pi : (\mathbb{N} \to \iota) \to \mathbb{C}$ onto
`Papers.arxiv_2604_05010.ifsAttractor`. -/
@[expose]
noncomputable def ifsCodingMap [Fintype ι] [Nonempty ι] {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool) : (ℕ → ι) → ℂ :=
  (existsUnique_codingMap (isHyperbolicIFSWith_simIFS ha hs t pres)).choose

/-- Definitional unfolding of `Papers.arxiv_2604_05010.ifsCodingMap`. -/
lemma ifsCodingMap_def [Fintype ι] [Nonempty ι] {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool) :
    ifsCodingMap ha hs t pres =
      (existsUnique_codingMap (isHyperbolicIFSWith_simIFS ha hs t pres)).choose := rfl

/-- `Papers.arxiv_2604_05010.ifsCodingMap` satisfies `Dynamics.IsCodingMap` onto
`Papers.arxiv_2604_05010.ifsAttractor`. -/
theorem isCodingMap_ifsCodingMap [Fintype ι] [Nonempty ι] {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool) :
    IsCodingMap (simIFS a s t pres) (ifsAttractor ha hs t pres : Set ℂ)
      (ifsCodingMap ha hs t pres) :=
  (existsUnique_codingMap (isHyperbolicIFSWith_simIFS ha hs t pres)).choose_spec.1

/-- The range of `Papers.arxiv_2604_05010.ifsCodingMap` equals
`Papers.arxiv_2604_05010.ifsAttractor`. -/
@[simp]
theorem range_ifsCodingMap [Fintype ι] [Nonempty ι] {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool) :
    Set.range (ifsCodingMap ha hs t pres) = (ifsAttractor ha hs t pres : Set ℂ) :=
  (isCodingMap_ifsCodingMap ha hs t pres).range_eq

/-- Prepending symbol $k$ intertwines `Papers.arxiv_2604_05010.ifsCodingMap` with branch $f_k$. -/
@[simp, grind =]
theorem ifsCodingMap_seqPrepend [Fintype ι] [Nonempty ι] {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool) (k : ι) (ω : ℕ → ι) :
    ifsCodingMap ha hs t pres (seqPrepend k ω) =
      simIFS a s t pres k (ifsCodingMap ha hs t pres ω) :=
  (isCodingMap_ifsCodingMap ha hs t pres).map_seqPrepend k ω

/-- Every coded point belongs to `Papers.arxiv_2604_05010.ifsAttractor`. -/
lemma ifsCodingMap_mem_ifsAttractor [Fintype ι] [Nonempty ι] {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool) (ω : ℕ → ι) :
    ifsCodingMap ha hs t pres ω ∈ (ifsAttractor ha hs t pres : Set ℂ) :=
  (isCodingMap_ifsCodingMap ha hs t pres).mem_attractor ω

private lemma tendstoUniformly_wordMap_seqRestrict_zero [Fintype ι] [Nonempty ι] {a : ℂ}
    (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool) :
    TendstoUniformly (fun n (ω : ℕ → ι) ↦ wordMap (simIFS a s t pres) (seqRestrict ω n) 0)
      (ifsCodingMap ha hs t pres) atTop := by
  let K : Set ℂ := (ifsAttractor ha hs t pres : Set ℂ)
  let M : ℝ := sSup ((fun y : ℂ ↦ dist 0 y) '' K)
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  have htend : Tendsto (fun n : ℕ ↦ ‖a‖ ^ n * M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg a) ha).mul_const M
  refine (htend.eventually (gt_mem_nhds hε)).mono fun n hn ω ↦ ?_
  rcases (isCodingMap_ifsCodingMap ha hs t pres).mem_ifsCell_seqRestrict ω n with ⟨y, hyK, hy_eq⟩
  rw [dist_comm, ← hy_eq, dist_wordMap_simIFS hs, length_seqRestrict]
  exact (mul_le_mul_of_nonneg_left
    (le_csSup ((ifsAttractor ha hs t pres).isCompact.image
      (continuous_const.dist continuous_id)).bddAbove ⟨y, hyK, rfl⟩)
    (pow_nonneg (norm_nonneg a) n)).trans_lt hn

/-- Finite-prefix iterates $f_{[\omega]_n}(0)$ converge to `Papers.arxiv_2604_05010.ifsCodingMap`.
-/
theorem tendsto_wordMap_zero_ifsCodingMap [Fintype ι] [Nonempty ι] {a : ℂ} (ha : ‖a‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool) (ω : ℕ → ι) :
    Tendsto (fun n : ℕ ↦ wordMap (simIFS a s t pres) (seqRestrict ω n) 0)
      atTop (𝓝 (ifsCodingMap ha hs t pres ω)) :=
  (tendstoUniformly_wordMap_seqRestrict_zero ha hs t pres).tendsto_at ω

private lemma continuous_wordMap_seqRestrict_zero [TopologicalSpace ι] [DiscreteTopology ι]
    (a : ℂ) (s t : ι → ℂ) (pres : ι → Bool) :
    ∀ n : ℕ, Continuous (fun ω : ℕ → ι ↦ wordMap (simIFS a s t pres) (seqRestrict ω n) 0)
  | 0 => continuous_const
  | n + 1 => by
    refine continuous_iff_continuousAt.mpr fun ω ↦ ?_
    have hshift : Continuous (seqShift : (ℕ → ι) → ℕ → ι) :=
      continuous_pi fun m ↦ continuous_apply (m + 1)
    have hcont := (continuous_simIFS a s t pres (ω 0)).comp
      ((continuous_wordMap_seqRestrict_zero a s t pres n).comp hshift)
    have hnhds : (fun τ : ℕ → ι ↦ τ 0) ⁻¹' {ω 0} ∈ 𝓝 ω :=
      ((isOpen_discrete ({ω 0} : Set ι)).preimage (continuous_apply 0)).mem_nhds rfl
    refine hcont.continuousAt.congr (Filter.mem_of_superset hnhds fun τ hτ ↦
      Set.mem_ofPred.mpr ?_)
    dsimp only [seqRestrict_succ, wordMap_cons, Function.comp_apply]
    rw [mem_singleton_iff.mp (mem_preimage.mp hτ)]

/-- `Papers.arxiv_2604_05010.ifsCodingMap` is continuous on $\mathbb{N} \to \iota$ with discrete
$\iota$. -/
theorem continuous_ifsCodingMap [Fintype ι] [Nonempty ι] [TopologicalSpace ι] [DiscreteTopology ι]
    {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool) :
    Continuous (ifsCodingMap ha hs t pres) :=
  (tendstoUniformly_wordMap_seqRestrict_zero ha hs t pres).continuous
    (Eventually.of_forall (continuous_wordMap_seqRestrict_zero a s t pres)).frequently

private lemma measurable_wordMap_seqRestrict_zero [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (a : ℂ) (s t : ι → ℂ) (pres : ι → Bool) :
    ∀ n : ℕ, Measurable (fun ω : ℕ → ι ↦ wordMap (simIFS a s t pres) (seqRestrict ω n) 0)
  | 0 => measurable_const
  | n + 1 => by
    classical
    cases nonempty_fintype ι
    have hshift : Measurable (seqShift : (ℕ → ι) → ℕ → ι) :=
      measurable_pi_iff.mpr fun m ↦ measurable_pi_apply (m + 1)
    have hrec : (fun ω : ℕ → ι ↦ wordMap (simIFS a s t pres) (seqRestrict ω (n + 1)) 0) =
        fun ω ↦ ∑ k : ι,
          if ω 0 = k then
            simIFS a s t pres k (wordMap (simIFS a s t pres) (seqRestrict (seqShift ω) n) 0)
          else 0 := by ext ω; simp [seqRestrict_succ, wordMap_cons]
    rw [hrec]
    refine Finset.measurable_sum _ fun k _ ↦ Measurable.ite ?_ ?_ measurable_const
    · change MeasurableSet ((fun ω : ℕ → ι ↦ ω 0) ⁻¹' {k})
      exact measurable_pi_apply 0 MeasurableSet.of_discrete
    · exact (continuous_simIFS a s t pres k).measurable.comp
        ((measurable_wordMap_seqRestrict_zero a s t pres n).comp hshift)

private lemma measurable_ifsCodingMap [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    (t : ι → ℂ) (pres : ι → Bool) :
    Measurable (ifsCodingMap ha hs t pres) :=
  measurable_of_tendsto_metrizable (measurable_wordMap_seqRestrict_zero a s t pres)
    (tendsto_pi_nhds.mpr (tendsto_wordMap_zero_ifsCodingMap ha hs t pres))

/-- The canonical equal-weight self-similar Borel probability measure $\mu$ on $\mathbb{C}$
associated with `Papers.arxiv_2604_05010.simIFS a s t pres`. -/
@[expose]
noncomputable def ifsSelfSimilarMeasure [Fintype ι] [Nonempty ι] {a : ℂ} (ha : ‖a‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool) : Measure ℂ :=
  let _ : MeasurableSpace ι := ⊤
  (Measure.infinitePi fun _ : ℕ ↦
    ∑ i : ι, ((Fintype.card ι : ℝ≥0∞)⁻¹) • Measure.dirac i).map (ifsCodingMap ha hs t pres)

/-- Definitional unfolding of `Papers.arxiv_2604_05010.ifsSelfSimilarMeasure`. -/
lemma ifsSelfSimilarMeasure_def [Fintype ι] [Nonempty ι] {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ}
    (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool) :
    ifsSelfSimilarMeasure ha hs t pres =
      let _ : MeasurableSpace ι := ⊤
      (Measure.infinitePi fun _ : ℕ ↦
        ∑ i : ι, ((Fintype.card ι : ℝ≥0∞)⁻¹) • Measure.dirac i).map
        (ifsCodingMap ha hs t pres) := rfl

private lemma isProbabilityMeasure_uniformDirac [Fintype ι] [Nonempty ι] [MeasurableSpace ι] :
    IsProbabilityMeasure (∑ i : ι, ((Fintype.card ι : ℝ≥0∞)⁻¹) • Measure.dirac i) := by
  refine ⟨?_⟩; rw [finset_sum_measure_apply]
  simp only [smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

/-- `Papers.arxiv_2604_05010.ifsSelfSimilarMeasure` is a Borel probability measure on
$\mathbb{C}$. -/
instance isProbabilityMeasure_ifsSelfSimilarMeasure [Fintype ι] [Nonempty ι] {a : ℂ} (ha : ‖a‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool) :
    IsProbabilityMeasure (ifsSelfSimilarMeasure ha hs t pres) := by
  let _ : MeasurableSpace ι := ⊤
  have _ : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (∑ i : ι, ((Fintype.card ι : ℝ≥0∞)⁻¹) • Measure.dirac i) :=
    isProbabilityMeasure_uniformDirac
  rw [ifsSelfSimilarMeasure_def,
    Measure.isProbabilityMeasure_map_iff (measurable_ifsCodingMap ha hs t pres).aemeasurable]
  infer_instance

/-- `Papers.arxiv_2604_05010.ifsSelfSimilarMeasure` assigns zero mass to the complement of
`Papers.arxiv_2604_05010.ifsAttractor`. -/
theorem ifsSelfSimilarMeasure_attractor_compl [Fintype ι] [Nonempty ι] {a : ℂ} (ha : ‖a‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool) :
    ifsSelfSimilarMeasure ha hs t pres ((ifsAttractor ha hs t pres : Set ℂ)ᶜ) = 0 := by
  let _ : MeasurableSpace ι := ⊤
  have _ : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  rw [ifsSelfSimilarMeasure_def, Measure.map_apply (measurable_ifsCodingMap ha hs t pres)
    (ifsAttractor ha hs t pres).isCompact.isClosed.measurableSet.compl,
    show ifsCodingMap ha hs t pres ⁻¹' (ifsAttractor ha hs t pres : Set ℂ)ᶜ = ∅ by
      ext ω; simp [ifsCodingMap_mem_ifsAttractor ha hs t pres ω], measure_empty]

private lemma memLp_of_continuous_ifsSelfSimilarMeasure [Fintype ι] [Nonempty ι]
    {E : Type*} [NormedAddCommGroup E] {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    (t : ι → ℂ) (pres : ι → Bool) {f : ℂ → E} (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p (ifsSelfSimilarMeasure ha hs t pres) := by
  obtain ⟨C, hC⟩ := ((ifsAttractor ha hs t pres).isCompact.image hf.norm).bddAbove
  have hae : ∀ᵐ z ∂(ifsSelfSimilarMeasure ha hs t pres),
      z ∈ (ifsAttractor ha hs t pres : Set ℂ) := by
    rw [ae_iff]; exact ifsSelfSimilarMeasure_attractor_compl ha hs t pres
  exact MemLp.of_bound hf.aestronglyMeasurable C (hae.mono fun z hz ↦ hC ⟨z, hz, rfl⟩)

/-- Every continuous function $f : \mathbb{C} \to E$ into a normed group is Bochner-integrable with
respect to `Papers.arxiv_2604_05010.ifsSelfSimilarMeasure`. -/
theorem integrable_of_continuous_ifsSelfSimilarMeasure [Fintype ι] [Nonempty ι]
    {E : Type*} [NormedAddCommGroup E] {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    (t : ι → ℂ) (pres : ι → Bool) {f : ℂ → E} (hf : Continuous f) :
    Integrable f (ifsSelfSimilarMeasure ha hs t pres) :=
  (memLp_of_continuous_ifsSelfSimilarMeasure ha hs t pres hf 1).integrable le_rfl

/-- The identity map on $\mathbb{C}$ belongs to $L^p(\mu)$ for every $p \in [0, \infty]$ with
respect to `Papers.arxiv_2604_05010.ifsSelfSimilarMeasure`. -/
theorem memLp_id_ifsSelfSimilarMeasure [Fintype ι] [Nonempty ι] {a : ℂ} (ha : ‖a‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool) (p : ℝ≥0∞) :
    MemLp id p (ifsSelfSimilarMeasure ha hs t pres) :=
  memLp_of_continuous_ifsSelfSimilarMeasure ha hs t pres continuous_id p

private lemma measurable_seqPrepend_local [MeasurableSpace ι] (k : ι) :
    Measurable (seqPrepend k : (ℕ → ι) → ℕ → ι) :=
  measurable_pi_iff.mpr fun n ↦ by
    cases n with
    | zero => simp [seqPrepend]
    | succ m => simpa [seqPrepend] using measurable_pi_apply m

private lemma uniformInfinitePi_eq_sum_map_seqPrepend [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] :
    (Measure.infinitePi fun _ : ℕ ↦ ∑ i : ι, ((Fintype.card ι : ℝ≥0∞)⁻¹) • Measure.dirac i) =
      ∑ k : ι, ((Fintype.card ι : ℝ≥0∞)⁻¹) •
        (Measure.infinitePi fun _ : ℕ ↦
          ∑ i : ι, ((Fintype.card ι : ℝ≥0∞)⁻¹) • Measure.dirac i).map (seqPrepend k) := by
  classical
  let p : ι → ℝ := fun _ ↦ (Fintype.card ι : ℝ)⁻¹
  have hp_ofReal : ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹) = (Fintype.card ι : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]
  have hbern : (Measure.infinitePi fun _ : ℕ ↦
      ∑ i : ι, ((Fintype.card ι : ℝ≥0∞)⁻¹) • Measure.dirac i) = bernoulliSymMeasure p := by
    simp only [bernoulliSymMeasure_def, p, hp_ofReal]
  have hp0 : ∀ i : ι, 0 ≤ p i := fun _ ↦ by positivity
  have hp1 : ∑ i : ι, p i = 1 := by simp [p]
  have hw1 : wordsOfLengthFinset ι 1 = Finset.univ.image (fun k : ι ↦ [k]) := by
    ext w
    simp only [mem_wordsOfLengthFinset_iff, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hw ↦ by
        cases w with
        | nil => simp at hw
        | cons k u =>
            exact ⟨k, congrArg (k :: ·) (List.length_eq_zero_iff.mp (Nat.succ.inj hw)).symm⟩,
      by rintro ⟨k, rfl⟩; rfl⟩
  rw [hbern]
  conv_lhs => rw [bernoulliSymMeasure_eq_sum_wordsOfLength hp0 hp1 1]
  rw [hw1, Finset.sum_image fun _ _ _ _ h ↦ List.cons.inj h |>.1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hseq : (seqAppendWord [k] : (ℕ → ι) → ℕ → ι) = seqPrepend k := funext fun _ ↦ rfl
  simp [wordProd_cons, wordProd_nil, p, hp_ofReal, hseq]

/-- Exact self-similarity measure fixed-point equation:
$\mu = \sum_{k \in \iota} |\iota|^{-1} (f_k)_* \mu$. -/
theorem ifsSelfSimilarMeasure_eq_sum_map [Fintype ι] [Nonempty ι] {a : ℂ} (ha : ‖a‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool) :
    ifsSelfSimilarMeasure ha hs t pres =
      ∑ k : ι, ((Fintype.card ι : ℝ≥0∞)⁻¹) •
        (ifsSelfSimilarMeasure ha hs t pres).map (simIFS a s t pres k) := by
  let _ : MeasurableSpace ι := ⊤
  have _ : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  have hmeas : Measurable (ifsCodingMap ha hs t pres) := measurable_ifsCodingMap ha hs t pres
  ext A hA
  rw [ifsSelfSimilarMeasure_def, Measure.map_apply hmeas hA, finset_sum_measure_apply]
  have hP := congrArg (fun m : Measure (ℕ → ι) ↦ m (ifsCodingMap ha hs t pres ⁻¹' A))
    (uniformInfinitePi_eq_sum_map_seqPrepend (ι := ι))
  rw [hP, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfk : Measurable (simIFS a s t pres k) := (continuous_simIFS a s t pres k).measurable
  simp only [smul_apply, smul_eq_mul]
  rw [Measure.map_apply (measurable_seqPrepend_local k) (hmeas hA), Measure.map_apply hfk hA,
    Measure.map_apply hmeas (hfk hA),
    show seqPrepend k ⁻¹' (ifsCodingMap ha hs t pres ⁻¹' A) =
        ifsCodingMap ha hs t pres ⁻¹' (simIFS a s t pres k ⁻¹' A) by
      ext ω; simp [ifsCodingMap_seqPrepend ha hs t pres k ω]]

/-- Expectation fixed-point equation for `Papers.arxiv_2604_05010.ifsSelfSimilarMeasure`: for any
continuous map
$h : \mathbb{C} \to E$ into a real normed space,
$\int h(z)\,d\mu(z) = |\iota|^{-1} \sum_{k \in \iota} \int h(f_k(z))\,d\mu(z)$. -/
theorem integral_ifsSelfSimilarMeasure_eq_sum [Fintype ι] [Nonempty ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℂ} (ha : ‖a‖ < 1) {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) (t : ι → ℂ) (pres : ι → Bool)
    {h : ℂ → E} (hh : Continuous h) :
    ∫ z, h z ∂(ifsSelfSimilarMeasure ha hs t pres) =
      (Fintype.card ι : ℝ)⁻¹ •
        ∑ k : ι, ∫ z, h (simIFS a s t pres k z) ∂(ifsSelfSimilarMeasure ha hs t pres) := by
  let μ := ifsSelfSimilarMeasure ha hs t pres
  have h_map_int : ∀ k : ι,
      Integrable h (((Fintype.card ι : ℝ≥0∞)⁻¹) • μ.map (simIFS a s t pres k)) := fun k ↦ by
    refine Integrable.smul_measure ?_
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    rw [integrable_map_measure hh.aestronglyMeasurable
      (continuous_simIFS a s t pres k).aemeasurable]
    exact integrable_of_continuous_ifsSelfSimilarMeasure ha hs t pres
      (hh.comp (continuous_simIFS a s t pres k))
  conv_lhs => rw [ifsSelfSimilarMeasure_eq_sum_map ha hs t pres]
  rw [integral_finsetSum_measure fun k _ ↦ h_map_int k, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_map (continuous_simIFS a s t pres k).aemeasurable hh.aestronglyMeasurable]

private lemma sum_wordsOfLengthFinset_succ_local [Fintype ι] {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : Word ι → M) :
    ∑ w ∈ wordsOfLengthFinset ι (n + 1), f w =
      ∑ k : ι, ∑ u ∈ wordsOfLengthFinset ι n, f (k :: u) := by
  classical
  let g : ι × Word ι → Word ι := fun p ↦ p.1 :: p.2
  have hg_inj : Set.InjOn g
      (((Finset.univ : Finset ι) ×ˢ wordsOfLengthFinset ι n : Finset _) : Set (ι × Word ι)) := by
    rintro ⟨i₁, u₁⟩ _ ⟨i₂, u₂⟩ _ h; obtain ⟨rfl, rfl⟩ := List.cons.inj h; rfl
  have himg : ((Finset.univ : Finset ι) ×ˢ wordsOfLengthFinset ι n).image g =
      wordsOfLengthFinset ι (n + 1) := by
    ext w
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
      mem_wordsOfLengthFinset_iff, g]
    exact ⟨fun ⟨⟨k, u⟩, hu, hw⟩ ↦ hw ▸ by simp [hu], fun hw ↦ by
      cases w with | nil => simp at hw | cons k u => exact ⟨⟨k, u⟩, Nat.succ.inj hw, rfl⟩⟩
  rw [← himg, Finset.sum_image hg_inj, Finset.sum_product]

private lemma measure_eq_sum_wordsOfLength_uniform [Fintype ι] {F : ι → ℂ → ℂ}
    (hF : ∀ k, Continuous (F k)) {ν : Measure ℂ}
    (hν : ν = ∑ k : ι, ((Fintype.card ι : ℝ≥0∞)⁻¹) • ν.map (F k)) (n : ℕ) :
    ν = ∑ w ∈ wordsOfLengthFinset ι n,
      (((Fintype.card ι : ℝ≥0∞)⁻¹) ^ n) • ν.map (wordMap F w) := by
  induction n with
  | zero =>
    rw [wordsOfLengthFinset_zero, Finset.sum_singleton, pow_zero, one_smul]
    have hid : (wordMap F ([] : Word ι) : ℂ → ℂ) = id := funext fun _ ↦ rfl
    rw [hid, Measure.map_id]
  | succ n ih =>
    conv_lhs => rw [hν]
    rw [sum_wordsOfLengthFinset_succ_local]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_lhs => rw [ih]
    ext A hA
    have hk : Measurable (F k) := (hF k).measurable
    rw [smul_apply, smul_eq_mul, Measure.map_apply hk hA, finset_sum_measure_apply,
      finset_sum_measure_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply (continuous_wordMap hF u).measurable (hk hA),
      Measure.map_apply (continuous_wordMap hF (k :: u)).measurable hA, pow_succ', mul_assoc,
      show wordMap F u ⁻¹' (F k ⁻¹' A) = wordMap F (k :: u) ⁻¹' A by ext z; simp [wordMap_cons]]

/-- **Uniqueness of the equal-weight self-similar probability measure**: any Borel probability
measure $\nu$ on $\mathbb{C}$ satisfying $\nu = \sum_{k \in \iota} |\iota|^{-1} (f_k)_* \nu$
coincides with `Papers.arxiv_2604_05010.ifsSelfSimilarMeasure`. -/
theorem eq_ifsSelfSimilarMeasure_of_eq_sum_map [Fintype ι] [Nonempty ι] {a : ℂ} (ha : ‖a‖ < 1)
    {s : ι → ℂ} (hs : ∀ k, ‖s k‖ = 1) {t : ι → ℂ} {pres : ι → Bool} {ν : Measure ℂ}
    [IsProbabilityMeasure ν]
    (hν : ν = ∑ k : ι, ((Fintype.card ι : ℝ≥0∞)⁻¹) • ν.map (simIFS a s t pres k)) :
    ν = ifsSelfSimilarMeasure ha hs t pres := by
  let μ := ifsSelfSimilarMeasure ha hs t pres
  let F := simIFS a s t pres
  have hF : ∀ k, Continuous (F k) := continuous_simIFS a s t pres
  have hμ_eq := ifsSelfSimilarMeasure_eq_sum_map ha hs t pres
  have hint_eq : ∀ (f : ℂ → ℝ) (L : ℝ≥0), LipschitzWith L f → (∀ z, |f z| ≤ 1) →
      ∫ z, f z ∂ν = ∫ z, f z ∂μ := fun f L hfL hfb ↦ by
    have hf_cont : Continuous f := hfL.continuous
    have hmin_bd : ∀ (n : ℕ) (p : ℂ × ℂ),
        ‖min (2 : ℝ) ((L : ℝ) * ‖a‖ ^ n * dist p.1 p.2)‖ ≤ 2 := fun n p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by norm_num)
        (mul_nonneg (mul_nonneg L.coe_nonneg (pow_nonneg (norm_nonneg a) n)) dist_nonneg))]
      exact min_le_left _ _
    have hdiff_le : ∀ n : ℕ, |∫ z, f z ∂ν - ∫ z, f z ∂μ| ≤
        ∫ p : ℂ × ℂ, min (2 : ℝ) ((L : ℝ) * ‖a‖ ^ n * dist p.1 p.2) ∂(ν.prod μ) := fun n ↦ by
      have hc_ne_top : ((Fintype.card ι : ℝ≥0∞)⁻¹) ^ n ≠ ⊤ :=
        ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      have hc_toReal : (((Fintype.card ι : ℝ≥0∞)⁻¹) ^ n).toReal = ((Fintype.card ι : ℝ)⁻¹) ^ n := by
        rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      have hsplit : ∀ (m : Measure ℂ) [IsProbabilityMeasure m],
          m = ∑ w ∈ wordsOfLengthFinset ι n,
            (((Fintype.card ι : ℝ≥0∞)⁻¹) ^ n) • m.map (wordMap F w) →
          ∫ z, f z ∂m = ∑ w ∈ wordsOfLengthFinset ι n,
            ((Fintype.card ι : ℝ)⁻¹) ^ n * ∫ z, f (wordMap F w z) ∂m := fun m _ hm ↦ by
        conv_lhs => rw [hm]
        rw [integral_finsetSum_measure fun w _ ↦
          (Integrable.of_bound hf_cont.aestronglyMeasurable 1
            (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hfb z)).smul_measure
            hc_ne_top]
        exact Finset.sum_congr rfl fun w _ ↦ by
          rw [integral_smul_measure, hc_toReal, smul_eq_mul,
            integral_map (continuous_wordMap hF w).aemeasurable hf_cont.aestronglyMeasurable]
      rw [hsplit ν (measure_eq_sum_wordsOfLength_uniform hF hν n),
        hsplit μ (measure_eq_sum_wordsOfLength_uniform hF hμ_eq n), ← Finset.sum_sub_distrib]
      have hwt_nn : 0 ≤ ((Fintype.card ι : ℝ)⁻¹) ^ n := by positivity
      have hterm : ∀ w ∈ wordsOfLengthFinset ι n,
          |((Fintype.card ι : ℝ)⁻¹) ^ n * ∫ z, f (wordMap F w z) ∂ν -
            ((Fintype.card ι : ℝ)⁻¹) ^ n * ∫ z, f (wordMap F w z) ∂μ| ≤
          ((Fintype.card ι : ℝ)⁻¹) ^ n *
            ∫ p : ℂ × ℂ, min (2 : ℝ) ((L : ℝ) * ‖a‖ ^ n * dist p.1 p.2) ∂(ν.prod μ) :=
        fun w hw ↦ by
          rw [← mul_sub, abs_mul, abs_of_nonneg hwt_nn]
          refine mul_le_mul_of_nonneg_left ?_ hwt_nn
          have hFw := continuous_wordMap hF w
          have hbd2 : ∀ p : ℂ × ℂ, |f (wordMap F w p.1) - f (wordMap F w p.2)| ≤ 2 :=
            fun p ↦ (abs_sub _ _).trans ((add_le_add (hfb _) (hfb _)).trans (by norm_num))
          have hint_w : ∀ (m : Measure ℂ) [IsProbabilityMeasure m],
              Integrable (fun z ↦ f (wordMap F w z)) m := fun m _ ↦
            Integrable.of_bound (hf_cont.comp hFw).aestronglyMeasurable 1
              (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hfb _)
          have hint_prod :
              Integrable (fun p : ℂ × ℂ ↦ f (wordMap F w p.1) - f (wordMap F w p.2)) (ν.prod μ) :=
            Integrable.of_bound (((hf_cont.comp hFw).comp continuous_fst).sub
              ((hf_cont.comp hFw).comp continuous_snd)).aestronglyMeasurable 2
              (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hbd2 p)
          rw [show ∫ z, f (wordMap F w z) ∂ν - ∫ y, f (wordMap F w y) ∂μ =
              ∫ p : ℂ × ℂ, (f (wordMap F w p.1) - f (wordMap F w p.2)) ∂(ν.prod μ) by
            rw [integral_prod _ hint_prod]
            simp_rw [integral_sub (integrable_const _) (hint_w μ), integral_const,
              Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
            rw [integral_sub (hint_w ν) (integrable_const _), integral_const, Measure.real_def,
              measure_univ, ENNReal.toReal_one, one_smul]]
          have hint_min := Integrable.of_bound (μ := ν.prod μ)
            (continuous_const.min (continuous_const.mul continuous_dist)).aestronglyMeasurable 2
            (Eventually.of_forall (hmin_bd n))
          refine abs_integral_le_integral_abs.trans
            (integral_mono hint_prod.abs hint_min fun p ↦ le_min (hbd2 p) ?_)
          have h1 : |f (wordMap F w p.1) - f (wordMap F w p.2)| ≤
              (L : ℝ) * dist (wordMap F w p.1) (wordMap F w p.2) := by
            simpa [Real.dist_eq] using hfL.dist_le_mul (wordMap F w p.1) (wordMap F w p.2)
          rw [dist_wordMap_simIFS hs, mem_wordsOfLengthFinset_iff.mp hw] at h1
          exact h1.trans_eq (by ring)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
      rw [Finset.sum_const, card_wordsOfLengthFinset, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc,
        ← mul_pow, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_pow, one_mul]
    have htend0 : Tendsto (fun n : ℕ ↦
        ∫ p : ℂ × ℂ, min (2 : ℝ) ((L : ℝ) * ‖a‖ ^ n * dist p.1 p.2) ∂(ν.prod μ)) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : ℂ × ℂ, (0 : ℝ) ∂(ν.prod μ) by simp]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ))
        (fun n ↦ (continuous_const.min (continuous_const.mul continuous_dist)).aestronglyMeasurable)
        (integrable_const 2) (fun n ↦ Eventually.of_forall (hmin_bd n))
        (Eventually.of_forall fun p ↦ ?_)
      have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg a) ha).const_mul
        (L : ℝ)).mul_const (dist p.1 p.2)
      rw [mul_zero, zero_mul] at ht
      simpa [min_eq_right (by norm_num : (0 : ℝ) ≤ 2)] using
        (tendsto_const_nhds (x := (2 : ℝ))).min ht
    exact sub_eq_zero.mp <| abs_nonpos_iff.mp <|
      le_of_tendsto_of_tendsto' tendsto_const_nhds htend0 hdiff_le
  refine ext_of_generate_finite _
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed)
    isPiSystem_isClosed (fun C hC ↦ ?_) (by simp)
  let fs : ℕ → ℂ → ℝ :=
    fun m z ↦ (thickenedIndicator (δ := (1 : ℝ) / (m + 1)) (by positivity) C z : ℝ)
  have hfs_eq : ∀ m : ℕ, ∫ z, fs m z ∂ν = ∫ z, fs m z ∂μ := fun m ↦
    hint_eq (fs m) _ (NNReal.isometry_coe.lipschitzWith.comp
      (lipschitzWith_thickenedIndicator (δ := (1 : ℝ) / (m + 1)) (by positivity) C)) fun z ↦
      abs_le.mpr ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (NNReal.coe_nonneg _),
        by exact_mod_cast thickenedIndicator_le_one (by positivity) C z⟩
  have ht_ν : Tendsto (fun m : ℕ ↦ ∫ z, fs m z ∂ν) atTop (𝓝 (ν.real C)) :=
    tendsto_integral_thickenedIndicator_of_isClosed ν hC (δs := fun m ↦ (1 : ℝ) / (m + 1))
      (fun _ ↦ by positivity) tendsto_one_div_add_atTop_nhds_zero_nat
  have ht_μ : Tendsto (fun m : ℕ ↦ ∫ z, fs m z ∂μ) atTop (𝓝 (μ.real C)) :=
    tendsto_integral_thickenedIndicator_of_isClosed μ hC (δs := fun m ↦ (1 : ℝ) / (m + 1))
      (fun _ ↦ by positivity) tendsto_one_div_add_atTop_nhds_zero_nat
  have hreal : ν.real C = μ.real C := tendsto_nhds_unique ht_ν (by simpa only [hfs_eq] using ht_μ)
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν C), ← ENNReal.ofReal_toReal (measure_ne_top μ C)]
  exact congrArg ENNReal.ofReal hreal

end CodingMapAndSelfSimilarMeasure

end Papers.arxiv_2604_05010
