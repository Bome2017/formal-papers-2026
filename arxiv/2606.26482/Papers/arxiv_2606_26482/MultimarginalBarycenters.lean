module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songyan Luo, Yunxin Zhang, "Minkowski-Type
   Wasserstein Metrics and Barycenters for Location-Scale Mixtures with Application to Domain
   Adaptation", arXiv:2606.26482v1, https://arxiv.org/abs/2606.26482. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26482.MixtureMetrics
public import Papers.arxiv_2606_26482.OptimalCouplings
public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.MeasureTheory.Constructions.BergeMaximum
public import Mathlib.Analysis.Convex.StrictConvexSpace

import PaperLib.MeasureTheory.OptimalTransport.MixtureWasserstein.MatkowskiMinkowski.Generators
import Mathlib.Analysis.Convex.Uniform
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.MeasureTheory.OptimalTransport.Gluing
import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Existence

/-!
# Borel Barycenter Maps and Multimarginal Equivalence for Finite Mixtures

This module formalizes Section 4.2 (Part 1: Lemma 4.2, Assumption 3, and Theorem 4.3) of Luo
and Zhang (*Minkowski-Type Wasserstein Metrics and Barycenters for Location-Scale Mixtures with
Application to Domain Adaptation*, `arXiv:2606.26482v1`), together with explicit errata
counterexamples and sharp repairs, all proved under standard Lean axioms inside
`namespace Papers.«arxiv-2606.26482»`.

## Main declarations

- **Borel barycenter maps (repaired Lemma 4.2)**:
  `Papers.«arxiv-2606.26482».barycenterPointObj`,
  `Papers.«arxiv-2606.26482».IsBorelBarycenterMap`,
  `Papers.«arxiv-2606.26482».IsUniqueContinuousBarycenterMap`,
  `Papers.«arxiv-2606.26482».UniqueContinuousBarycenter`,
  `Papers.«arxiv-2606.26482».barycenterPointMinVal`,
  `Papers.«arxiv-2606.26482».barycenterArgminSet`,
  `Papers.«arxiv-2606.26482».continuous_barycenterPointMinVal`,
  `Papers.«arxiv-2606.26482».exists_borelBarycenterMap`,
  `Papers.«arxiv-2606.26482».continuous_of_unique_borelBarycenterMap`,
  `Papers.«arxiv-2606.26482».uniqueContinuousBarycenter_of_strictConvex_dist`,
  `Papers.«arxiv-2606.26482».uniqueContinuousBarycenter_of_strictConvexOn_Ici`,
  `Papers.«arxiv-2606.26482».uniqueContinuousBarycenter_euclidean_rpow`,
  `Papers.«arxiv-2606.26482».erratum_barycenterMap_not_properSpace`.
- **Barycenter and multimarginal equivalence (repaired Theorem 4.3)**:
  `Papers.«arxiv-2606.26482».barycenterMultiCost`,
  `Papers.«arxiv-2606.26482».IsPhiWassersteinBarycenter`,
  `Papers.«arxiv-2606.26482».exists_isMultiCoupling_isMinOn_barycenterMultiCost`,
  `Papers.«arxiv-2606.26482».isPhiWassersteinBarycenter_map_borelBarycenter`,
  `Papers.«arxiv-2606.26482».exists_isMultiCoupling_isMinOn_map_eq_of_isPhiWassersteinBarycenter`,
  `Papers.«arxiv-2606.26482».erratum_thm43_iInf_outside_integral`.

See `Papers/arxiv-2606.26482/MultimarginalEquivalence.lean` for Definitions 4.4–4.5,
Theorem 4.6, and the remaining multimarginal errata.

## Source correspondence

- `ex_article_my.tex` (`arXiv:2606.26482v1`),
  Section 4.2 (`\label{pro:Borel barycenter map}`,
  `\label{thm:Barycenter and multimarginal problem}`,
  `\label{ass:unique continuous barycenter}`, Definitions 4.4–4.5, and
  `\label{thm:multimarginal equivalent}`, lines 700–856).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_26482

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

/-! ### 1. Borel Barycenter Maps (Repaired Lemma 4.2 and Erratum 1) -/

section BorelBarycenterMap

/-- Pointwise $\varphi$-barycenter objective $y \mapsto \sum_{k} \tau_k \varphi(d(y, x_k))$. -/
def barycenterPointObj {X : Type*} [PseudoMetricSpace X] (φ : ℝ → ℝ) {K : ℕ}
    (τ : Fin K → ℝ) (X_vec : Fin K → X) (y : X) : ℝ :=
  ∑ k, τ k * φ (dist y (X_vec k))

theorem barycenterPointObj_def {X : Type*} [PseudoMetricSpace X] (φ : ℝ → ℝ) {K : ℕ}
    (τ : Fin K → ℝ) (X_vec : Fin K → X) :
    barycenterPointObj φ τ X_vec = fun y ↦ ∑ k, τ k * φ (dist y (X_vec k)) := by
  rfl

@[simp, grind =]
theorem barycenterPointObj_apply {X : Type*} [PseudoMetricSpace X] (φ : ℝ → ℝ) {K : ℕ}
    (τ : Fin K → ℝ) (X_vec : Fin K → X) (y : X) :
    barycenterPointObj φ τ X_vec y = ∑ k, τ k * φ (dist y (X_vec k)) := by
  rfl

/-- A map `T : (Fin K → X) → X` is a **Borel barycenter map** for `(φ, τ)` if it is Borel
measurable and selects a global minimizer of `barycenterPointObj φ τ X_vec` at every point
configuration `X_vec`. -/
def IsBorelBarycenterMap {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (φ : ℝ → ℝ) {K : ℕ} (τ : Fin K → ℝ) (T : (Fin K → X) → X) : Prop :=
  Measurable T ∧ ∀ X_vec y, barycenterPointObj φ τ X_vec (T X_vec) ≤ barycenterPointObj φ τ X_vec y

theorem isBorelBarycenterMap_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (φ : ℝ → ℝ) {K : ℕ} (τ : Fin K → ℝ) (T : (Fin K → X) → X) :
    IsBorelBarycenterMap φ τ T =
      (Measurable T ∧
        ∀ X_vec y, barycenterPointObj φ τ X_vec (T X_vec) ≤ barycenterPointObj φ τ X_vec y) := by
  rfl

@[simp, grind =]
theorem isBorelBarycenterMap_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (φ : ℝ → ℝ) {K : ℕ} (τ : Fin K → ℝ) (T : (Fin K → X) → X) :
    IsBorelBarycenterMap φ τ T ↔
      Measurable T ∧
        ∀ X_vec y, barycenterPointObj φ τ X_vec (T X_vec) ≤ barycenterPointObj φ τ X_vec y := by
  rfl

/-- A map `T : (Fin K → X) → X` is a **unique continuous barycenter map** for `(φ, τ)` if it is
continuous and `T X_vec` is the unique global minimizer of `barycenterPointObj φ τ X_vec` for
every `X_vec`. -/
def IsUniqueContinuousBarycenterMap {X : Type*} [PseudoMetricSpace X]
    (φ : ℝ → ℝ) {K : ℕ} (τ : Fin K → ℝ) (T : (Fin K → X) → X) : Prop :=
  Continuous T ∧
    (∀ X_vec y, barycenterPointObj φ τ X_vec (T X_vec) ≤ barycenterPointObj φ τ X_vec y) ∧
    (∀ X_vec y,
      (∀ z, barycenterPointObj φ τ X_vec y ≤ barycenterPointObj φ τ X_vec z) → y = T X_vec)

theorem isUniqueContinuousBarycenterMap_def {X : Type*} [PseudoMetricSpace X]
    (φ : ℝ → ℝ) {K : ℕ} (τ : Fin K → ℝ) (T : (Fin K → X) → X) :
    IsUniqueContinuousBarycenterMap φ τ T =
      (Continuous T ∧
        (∀ X_vec y, barycenterPointObj φ τ X_vec (T X_vec) ≤ barycenterPointObj φ τ X_vec y) ∧
        (∀ X_vec y,
          (∀ z, barycenterPointObj φ τ X_vec y ≤ barycenterPointObj φ τ X_vec z) →
            y = T X_vec)) := by
  rfl

@[simp, grind =]
theorem isUniqueContinuousBarycenterMap_iff {X : Type*} [PseudoMetricSpace X]
    (φ : ℝ → ℝ) {K : ℕ} (τ : Fin K → ℝ) (T : (Fin K → X) → X) :
    IsUniqueContinuousBarycenterMap φ τ T ↔
      Continuous T ∧
        (∀ X_vec y, barycenterPointObj φ τ X_vec (T X_vec) ≤ barycenterPointObj φ τ X_vec y) ∧
        (∀ X_vec y,
          (∀ z, barycenterPointObj φ τ X_vec y ≤ barycenterPointObj φ τ X_vec z) →
            y = T X_vec) := by
  rfl

/-- **Assumption 3** (`\label{ass:unique continuous barycenter}`): for every `K ≥ 1` and every
weight vector `τ : Fin K → ℝ` (`IsWeightVec τ`), `(X, φ)` admits a unique continuous barycenter
map `T : (Fin K → X) → X`. -/
def UniqueContinuousBarycenter (X : Type*) [PseudoMetricSpace X] (φ : ℝ → ℝ) : Prop :=
  ∀ {K : ℕ} [NeZero K] (τ : Fin K → ℝ), IsWeightVec τ →
    ∃ T : (Fin K → X) → X, IsUniqueContinuousBarycenterMap φ τ T

theorem uniqueContinuousBarycenter_def (X : Type*) [PseudoMetricSpace X] (φ : ℝ → ℝ) :
    UniqueContinuousBarycenter X φ =
      (∀ {K : ℕ} [NeZero K] (τ : Fin K → ℝ), IsWeightVec τ →
        ∃ T : (Fin K → X) → X, IsUniqueContinuousBarycenterMap φ τ T) := by
  rfl

@[simp, grind =]
theorem uniqueContinuousBarycenter_iff (X : Type*) [PseudoMetricSpace X] (φ : ℝ → ℝ) :
    UniqueContinuousBarycenter X φ ↔
      ∀ {K : ℕ} [NeZero K] (τ : Fin K → ℝ), IsWeightVec τ →
        ∃ T : (Fin K → X) → X, IsUniqueContinuousBarycenterMap φ τ T := by
  rfl

/-- Minimal pointwise $\varphi$-barycenter objective value
$\inf_{y \in X} \sum_k \tau_k \varphi(d(y, x_k))$. -/
def barycenterPointMinVal {X : Type*} [PseudoMetricSpace X] (φ : ℝ → ℝ) {K : ℕ}
    (τ : Fin K → ℝ) (X_vec : Fin K → X) : ℝ :=
  sInf (Set.range (barycenterPointObj φ τ X_vec))

theorem barycenterPointMinVal_def {X : Type*} [PseudoMetricSpace X] (φ : ℝ → ℝ) {K : ℕ}
    (τ : Fin K → ℝ) (X_vec : Fin K → X) :
    barycenterPointMinVal φ τ X_vec = sInf (Set.range (barycenterPointObj φ τ X_vec)) := by
  rfl

/-- Set of global minimizers of `barycenterPointObj φ τ X_vec`. -/
def barycenterArgminSet {X : Type*} [PseudoMetricSpace X] (φ : ℝ → ℝ) {K : ℕ}
    (τ : Fin K → ℝ) (X_vec : Fin K → X) : Set X :=
  {y | ∀ z, barycenterPointObj φ τ X_vec y ≤ barycenterPointObj φ τ X_vec z}

theorem barycenterArgminSet_def {X : Type*} [PseudoMetricSpace X] (φ : ℝ → ℝ) {K : ℕ}
    (τ : Fin K → ℝ) (X_vec : Fin K → X) :
    barycenterArgminSet φ τ X_vec =
      {y | ∀ z, barycenterPointObj φ τ X_vec y ≤ barycenterPointObj φ τ X_vec z} := by
  rfl

@[simp, grind =]
theorem mem_barycenterArgminSet_iff {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ} {K : ℕ}
    {τ : Fin K → ℝ} {X_vec : Fin K → X} {y : X} :
    y ∈ barycenterArgminSet φ τ X_vec ↔
      ∀ z, barycenterPointObj φ τ X_vec y ≤ barycenterPointObj φ τ X_vec z := by
  rfl

private lemma exists_pos_of_isWeightVec {K : ℕ} {τ : Fin K → ℝ} (hτ : IsWeightVec τ) :
    ∃ k₀ : Fin K, 0 < τ k₀ := by
  by_contra h
  push Not at h
  have hzero : ∀ k, τ k = 0 := fun k ↦ le_antisymm (h k) (hτ.nonneg k)
  linarith [hτ.sum_eq_one, Finset.sum_eq_zero (s := Finset.univ) fun k _ ↦ hzero k]

private lemma barycenterPointObj_nonneg {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} {τ : Fin K → ℝ} (hτ : IsWeightVec τ)
    (X_vec : Fin K → X) (y : X) :
    0 ≤ barycenterPointObj φ τ X_vec y :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hτ.nonneg k) (hφ.bijOn.mapsTo dist_nonneg)

private lemma continuous_barycenterPointObj_prod {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} (τ : Fin K → ℝ) :
    Continuous fun p : (Fin K → X) × X ↦ barycenterPointObj φ τ p.1 p.2 := by
  simp_rw [barycenterPointObj_apply]
  refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
  refine continuous_const.mul ?_
  have hd : Continuous fun p : (Fin K → X) × X ↦ dist p.2 (p.1 k) :=
    continuous_snd.dist ((continuous_apply k).comp continuous_fst)
  exact hφ.continuousOn_Ici.comp_continuous hd fun _ ↦ dist_nonneg

private lemma dist_le_baryRadius {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} {τ : Fin K → ℝ} (hτ : IsWeightVec τ)
    {k₀ : Fin K} (hk₀ : 0 < τ k₀) {X_vec : Fin K → X} {y : X}
    (hy : barycenterPointObj φ τ X_vec y ≤ barycenterPointObj φ τ X_vec (X_vec k₀)) :
    dist y (X_vec k₀) ≤
      Real.invNonneg φ (barycenterPointObj φ τ X_vec (X_vec k₀) / τ k₀) := by
  have hterm : τ k₀ * φ (dist y (X_vec k₀)) ≤ barycenterPointObj φ τ X_vec y :=
    Finset.single_le_sum
      (fun k _ ↦ mul_nonneg (hτ.nonneg k) (hφ.bijOn.mapsTo dist_nonneg))
      (Finset.mem_univ k₀)
  have hdiv : φ (dist y (X_vec k₀)) ≤ barycenterPointObj φ τ X_vec (X_vec k₀) / τ k₀ :=
    (le_div_iff₀ hk₀).2 (by linarith)
  have hle := hφ.monotoneOn_invNonneg (hφ.bijOn.mapsTo dist_nonneg)
    (div_nonneg (barycenterPointObj_nonneg hφ hτ X_vec (X_vec k₀)) hk₀.le) hdiv
  rwa [Real.invNonneg_apply_self hφ.bijOn hφ.strictMonoOn dist_nonneg] at hle

private lemma isContinuousCorrespondence_const {X A : Type*} [TopologicalSpace X]
    [TopologicalSpace A] {K₀ : Set A} (hK_ne : K₀.Nonempty) (hK_comp : IsCompact K₀) :
    IsContinuousCorrespondence (fun _ : X ↦ K₀) := by
  refine ⟨fun _ ↦ hK_ne, fun _ ↦ hK_comp,
    UpperHemicontinuous.of_forall_isOpen fun _ _ _ hsub ↦ Filter.Eventually.of_forall fun _ ↦ hsub,
    lowerHemicontinuous_iff.mpr fun _ ↦
      lowerHemicontinuousAt_iff.mpr fun _ _ hne ↦ Filter.Eventually.of_forall fun _ ↦ hne⟩

private lemma continuous_neg_barycenterPointObj_prod {X : Type*} [MetricSpace X]
    {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} (τ : Fin K → ℝ)
    (V : Set (Fin K → X)) :
    Continuous (Function.uncurry (fun (p : V) (y : X) ↦ -barycenterPointObj φ τ p.1 y)) :=
  ((continuous_barycenterPointObj_prod hφ τ).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).neg

private lemma local_berge_barycenter {X : Type*} [MetricSpace X] [ProperSpace X] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} {τ : Fin K → ℝ} (hτ : IsWeightVec τ)
    (X_vec₀ : Fin K → X) :
    ∃ (V : Set (Fin K → X)) (K₀ : Set X),
      IsOpen V ∧ X_vec₀ ∈ V ∧ K₀.Nonempty ∧ IsCompact K₀ ∧
      ∀ (X_vec : Fin K → X) (hXV : X_vec ∈ V),
        barycenterArgminSet φ τ X_vec =
          argmaxCorrespondence (fun _ : V ↦ K₀)
            (fun p y ↦ -barycenterPointObj φ τ p.1 y) ⟨X_vec, hXV⟩ ∧
        barycenterPointMinVal φ τ X_vec =
          -correspondenceSup (fun _ : V ↦ K₀)
            (fun p y ↦ -barycenterPointObj φ τ p.1 y) ⟨X_vec, hXV⟩ := by
  obtain ⟨k₀, hk₀⟩ := exists_pos_of_isWeightVec hτ
  let R : (Fin K → X) → ℝ := fun X_vec ↦
    Real.invNonneg φ (barycenterPointObj φ τ X_vec (X_vec k₀) / τ k₀)
  have hR_cont : Continuous R := by
    have hM_cont : Continuous fun X_vec : Fin K → X ↦
        barycenterPointObj φ τ X_vec (X_vec k₀) / τ k₀ :=
      ((continuous_barycenterPointObj_prod hφ τ).comp
        (continuous_id.prodMk (continuous_apply k₀))).div_const (τ k₀)
    exact hφ.continuousOn_invNonneg_Ici.comp_continuous hM_cont fun X_vec ↦
      div_nonneg (barycenterPointObj_nonneg hφ hτ X_vec (X_vec k₀)) hk₀.le
  let K₀ : Set X := Metric.closedBall (X_vec₀ k₀) (R X_vec₀ + 1)
  let V : Set (Fin K → X) :=
    {X_vec | dist (X_vec k₀) (X_vec₀ k₀) < 1 / 2 ∧ R X_vec < R X_vec₀ + 1 / 2}
  have hR0_nn : 0 ≤ R X_vec₀ := Real.invNonneg_nonneg hφ.bijOn _
  have hK₀_ne : K₀.Nonempty := ⟨X_vec₀ k₀, Metric.mem_closedBall_self (by linarith)⟩
  have hK₀_comp : IsCompact K₀ := isCompact_closedBall _ _
  have hV_open : IsOpen V :=
    (isOpen_lt ((continuous_apply k₀).dist continuous_const) continuous_const).inter
      (isOpen_lt hR_cont continuous_const)
  have hX₀_mem : X_vec₀ ∈ V := ⟨by simp, by linarith⟩
  refine ⟨V, K₀, hV_open, hX₀_mem, hK₀_ne, hK₀_comp, fun X_vec hXV ↦ ?_⟩
  have h_sub_K₀ : ∀ y : X,
      barycenterPointObj φ τ X_vec y ≤ barycenterPointObj φ τ X_vec (X_vec k₀) → y ∈ K₀ := by
    intro y hy
    have h1 : dist y (X_vec k₀) ≤ R X_vec := dist_le_baryRadius hφ hτ hk₀ hy
    have htri := dist_triangle y (X_vec k₀) (X_vec₀ k₀)
    rw [Metric.mem_closedBall]
    linarith [hXV.1, hXV.2]
  have hk₀_mem : X_vec k₀ ∈ K₀ := by
    rw [Metric.mem_closedBall]
    linarith [hXV.1, hR0_nn]
  have hΓ : IsContinuousCorrespondence (fun _ : V ↦ K₀) :=
    isContinuousCorrespondence_const hK₀_ne hK₀_comp
  have hF := continuous_neg_barycenterPointObj_prod hφ τ V
  have harg_eq : barycenterArgminSet φ τ X_vec =
      argmaxCorrespondence (fun _ : V ↦ K₀) (fun p y ↦ -barycenterPointObj φ τ p.1 y)
        ⟨X_vec, hXV⟩ := by
    ext y
    simp only [mem_barycenterArgminSet_iff, mem_argmaxCorrespondence_iff, isMaxOn_iff,
      neg_le_neg_iff]
    refine ⟨fun hy ↦ ⟨h_sub_K₀ y (hy (X_vec k₀)), fun z _ ↦ hy z⟩, fun ⟨_, hyK⟩ z ↦ ?_⟩
    by_cases hz : z ∈ K₀
    · exact hyK z hz
    · have hlt : barycenterPointObj φ τ X_vec (X_vec k₀) < barycenterPointObj φ τ X_vec z :=
        lt_of_not_ge fun hle ↦ hz (h_sub_K₀ z hle)
      exact (hyK (X_vec k₀) hk₀_mem).trans hlt.le
  refine ⟨harg_eq, ?_⟩
  obtain ⟨y₀, hy₀⟩ := argmaxCorrespondence_nonempty hΓ hF.continuousOn ⟨X_vec, hXV⟩
  have hy₀_min : ∀ z : X,
      barycenterPointObj φ τ X_vec y₀ ≤ barycenterPointObj φ τ X_vec z := by
    have hy₀' : y₀ ∈ barycenterArgminSet φ τ X_vec := harg_eq ▸ hy₀
    exact (mem_barycenterArgminSet_iff.mp hy₀')
  have hmin_val : barycenterPointMinVal φ τ X_vec = barycenterPointObj φ τ X_vec y₀ := by
    rw [barycenterPointMinVal_def]
    exact IsLeast.csInf_eq ⟨⟨y₀, rfl⟩, fun r ⟨z, hz⟩ ↦ hz ▸ hy₀_min z⟩
  have hsup_eq := eq_correspondenceSup_of_mem_argmaxCorrespondence
    (F := fun (p : V) (y : X) ↦ -barycenterPointObj φ τ p.1 y) (hΓ.isCompact ⟨X_vec, hXV⟩)
    ((hF.comp (continuous_const.prodMk continuous_id)).continuousOn) hy₀
  dsimp only at hsup_eq
  linarith

private lemma upperHemicontinuous_barycenterArgmin {X : Type*} [MetricSpace X] [ProperSpace X]
    {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} {τ : Fin K → ℝ}
    (hτ : IsWeightVec τ) :
    UpperHemicontinuous (barycenterArgminSet (X := X) φ τ) := by
  refine UpperHemicontinuous.of_forall_isOpen fun X_vec₀ U hU hsub ↦ ?_
  obtain ⟨V, K₀, hV_open, hX₀_mem, hK₀_ne, hK₀_comp, hloc⟩ :=
    local_berge_barycenter hφ hτ X_vec₀
  have huhc := upperHemicontinuous_argmaxCorrespondence
    (isContinuousCorrespondence_const (X := V) hK₀_ne hK₀_comp)
    (continuous_neg_barycenterPointObj_prod hφ τ V)
  have hsub' : argmaxCorrespondence (fun _ : V ↦ K₀) (fun p y ↦ -barycenterPointObj φ τ p.1 y)
      ⟨X_vec₀, hX₀_mem⟩ ⊆ U := by
    rwa [← (hloc X_vec₀ hX₀_mem).1]
  have hev := huhc.forall_isOpen ⟨X_vec₀, hX₀_mem⟩ U hU hsub'
  rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hev
  filter_upwards [hev, hV_open.mem_nhds hX₀_mem] with X_vec h1 hXV
  rw [(hloc X_vec hXV).1]
  exact h1 ⟨X_vec, hXV⟩ rfl

private lemma nonempty_and_compact_barycenterArgmin {X : Type*} [MetricSpace X] [ProperSpace X]
    {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} {τ : Fin K → ℝ} (hτ : IsWeightVec τ)
    (X_vec : Fin K → X) :
    (barycenterArgminSet φ τ X_vec).Nonempty ∧ IsCompact (barycenterArgminSet φ τ X_vec) := by
  obtain ⟨V, K₀, _, hX_mem, hK₀_ne, hK₀_comp, hloc⟩ := local_berge_barycenter hφ hτ X_vec
  have hΓ : IsContinuousCorrespondence (fun _ : V ↦ K₀) :=
    isContinuousCorrespondence_const hK₀_ne hK₀_comp
  have hF : ContinuousOn
      (Function.uncurry (fun (p : V) (y : X) ↦ -barycenterPointObj φ τ p.1 y))
      (SetValuedMap.graph (fun _ : V ↦ K₀)) :=
    (continuous_neg_barycenterPointObj_prod hφ τ V).continuousOn
  rw [(hloc X_vec hX_mem).1]
  exact ⟨argmaxCorrespondence_nonempty hΓ hF ⟨X_vec, hX_mem⟩,
    isCompact_argmaxCorrespondence hΓ hF ⟨X_vec, hX_mem⟩⟩

/-- Continuity of the pointwise minimal barycenter objective `barycenterPointMinVal φ τ` on any
proper metric space. -/
theorem continuous_barycenterPointMinVal {X : Type*} [MetricSpace X] [ProperSpace X]
    {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} {τ : Fin K → ℝ}
    (hτ : IsWeightVec τ) :
    Continuous (barycenterPointMinVal (X := X) φ τ) := by
  refine continuous_iff_continuousAt.mpr fun X_vec₀ ↦ ?_
  obtain ⟨V, K₀, hV_open, hX₀_mem, hK₀_ne, hK₀_comp, hloc⟩ :=
    local_berge_barycenter hφ hτ X_vec₀
  have hcont := (continuous_correspondenceSup
    (isContinuousCorrespondence_const (X := V) hK₀_ne hK₀_comp)
    (continuous_neg_barycenterPointObj_prod hφ τ V)).neg
  have hcongr : (fun p : V ↦ barycenterPointMinVal φ τ p.1) =
      fun p : V ↦ -correspondenceSup (fun _ : V ↦ K₀)
        (fun p y ↦ -barycenterPointObj φ τ p.1 y) p :=
    funext fun p ↦ (hloc p.1 p.2).2
  have hcont_res : Continuous (Set.domRestrict V (barycenterPointMinVal (X := X) φ τ)) := by
    change Continuous (fun p : V ↦ barycenterPointMinVal φ τ p.1)
    rw [hcongr]
    exact hcont
  exact (hV_open.continuousOn_iff.mp
    (continuousOn_iff_continuous_domRestrict.mpr hcont_res)) hX₀_mem

/-- **Repaired Lemma 4.2 (Part 1, Borel barycenter map)**: on any proper metric space `X` equipped
with its Borel $\sigma$-algebra, any Matkowski–Minkowski generator `φ`, and any weight vector
`τ : Fin K → ℝ`, there exists a Borel measurable barycenter map `T : (Fin K → X) → X` selecting a
global minimizer of `barycenterPointObj φ τ X_vec` at every `X_vec`. -/
theorem exists_borelBarycenterMap {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    {K : ℕ} {τ : Fin K → ℝ} (hτ : IsWeightVec τ) :
    ∃ T : (Fin K → X) → X, IsBorelBarycenterMap φ τ T := by
  have heff := (upperHemicontinuous_barycenterArgmin (X := X) hφ hτ).isEffrosMeasurable
  have hne : ∀ X_vec, (barycenterArgminSet (X := X) φ τ X_vec).Nonempty := fun X_vec ↦
    (nonempty_and_compact_barycenterArgmin hφ hτ X_vec).1
  have hcl : ∀ X_vec, IsClosed (barycenterArgminSet (X := X) φ τ X_vec) := fun X_vec ↦
    (nonempty_and_compact_barycenterArgmin hφ hτ X_vec).2.isClosed
  obtain ⟨T, hT⟩ := exists_everywhereMeasurableSelection_of_isEffrosMeasurable hne hcl heff
  exact ⟨T, (isEverywhereMeasurableSelection_iff.mp hT)⟩

/-- **Lemma 4.2 (Part 2, uniqueness and continuity)**: on any proper metric space `X`, if `T`
selects the unique minimizer of `barycenterPointObj φ τ X_vec` at every `X_vec`, then `T` is
continuous (hence `IsUniqueContinuousBarycenterMap φ τ T`). -/
theorem continuous_of_unique_borelBarycenterMap {X : Type*} [MetricSpace X] [ProperSpace X]
    {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} {τ : Fin K → ℝ}
    (hτ : IsWeightVec τ) {T : (Fin K → X) → X}
    (hmin : ∀ X_vec y, barycenterPointObj φ τ X_vec (T X_vec) ≤ barycenterPointObj φ τ X_vec y)
    (huniq : ∀ X_vec y,
      (∀ z, barycenterPointObj φ τ X_vec y ≤ barycenterPointObj φ τ X_vec z) → y = T X_vec) :
    IsUniqueContinuousBarycenterMap φ τ T := by
  refine ⟨?_, hmin, huniq⟩
  rw [← upperHemicontinuous_singleton_iff]
  have heq : (fun X_vec ↦ ({T X_vec} : Set X)) = barycenterArgminSet φ τ := by
    ext X_vec y
    exact ⟨fun hy ↦ (mem_singleton_iff.mp hy) ▸ hmin X_vec,
      fun hy ↦ mem_singleton_iff.mpr (huniq X_vec y hy)⟩
  rw [heq]
  exact upperHemicontinuous_barycenterArgmin hφ hτ

private lemma unique_min_of_strictConvexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : StrictConvexOn ℝ Set.univ f) {y₁ y₂ : E}
    (h₁ : ∀ z, f y₁ ≤ f z) (h₂ : ∀ z, f y₂ ≤ f z) : y₁ = y₂ := by
  by_contra hne
  have hlt := hf.2 (mem_univ y₁) (mem_univ y₂) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  linarith [h₁ ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂),
    h₂ ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂)]

private lemma strictConvexOn_sum_weight {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : ℕ} {τ : Fin K → ℝ} (hτ : IsWeightVec τ) {g : Fin K → E → ℝ}
    (hg : ∀ k, StrictConvexOn ℝ Set.univ (g k)) :
    StrictConvexOn ℝ Set.univ (fun y ↦ ∑ k, τ k * g k y) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ hne a b ha hb hab ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := exists_pos_of_isWeightVec hτ
  simp only [smul_eq_mul]
  have hle : ∀ k ∈ Finset.univ,
      τ k * g k (a • y₁ + b • y₂) ≤ τ k * (a * g k y₁ + b * g k y₂) := fun k _ ↦
    mul_le_mul_of_nonneg_left
      (by simpa [smul_eq_mul] using
        (hg k).convexOn.2 (mem_univ y₁) (mem_univ y₂) ha.le hb.le hab) (hτ.nonneg k)
  have hlt : τ k₀ * g k₀ (a • y₁ + b • y₂) < τ k₀ * (a * g k₀ y₁ + b * g k₀ y₂) :=
    mul_lt_mul_of_pos_left
      (by simpa [smul_eq_mul] using (hg k₀).2 (mem_univ y₁) (mem_univ y₂) hne ha hb hab) hk₀
  have hsum := Finset.sum_lt_sum hle ⟨k₀, Finset.mem_univ k₀, hlt⟩
  refine hsum.trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
    (Finset.sum_congr rfl fun k _ ↦ by ring)

/-- If every slice `y ↦ φ (dist y x)` is strictly convex on a proper real normed space `E`, then
`UniqueContinuousBarycenter E φ` holds. -/
theorem uniqueContinuousBarycenter_of_strictConvex_dist {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    (hstrict : ∀ x : E, StrictConvexOn ℝ Set.univ (fun y ↦ φ (dist y x))) :
    UniqueContinuousBarycenter E φ := by
  intro K _ τ hτ
  have hex : ∀ X_vec : Fin K → E, ∃ y,
      ∀ z, barycenterPointObj φ τ X_vec y ≤ barycenterPointObj φ τ X_vec z := fun X_vec ↦
    (nonempty_and_compact_barycenterArgmin hφ hτ X_vec).1
  choose T hT using hex
  refine ⟨T, continuous_of_unique_borelBarycenterMap hφ hτ hT fun X_vec y hy ↦ ?_⟩
  have hsc : StrictConvexOn ℝ Set.univ (barycenterPointObj φ τ X_vec) :=
    strictConvexOn_sum_weight hτ fun k ↦ hstrict (X_vec k)
  exact unique_min_of_strictConvexOn hsc hy (hT X_vec)

/-- If `φ` is strictly convex on `[0, ∞)` and `E` is a proper strictly convex real normed space
(such as `EuclideanSpace ℝ ι`), then `y ↦ φ (dist y x)` is strictly convex for all `x`, so
`UniqueContinuousBarycenter E φ` holds. -/
theorem uniqueContinuousBarycenter_of_strictConvexOn_Ici {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [StrictConvexSpace ℝ E] [ProperSpace E] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) (hφ_sc : StrictConvexOn ℝ (Ici 0) φ) :
    UniqueContinuousBarycenter E φ := by
  refine uniqueContinuousBarycenter_of_strictConvex_dist hφ fun x ↦ ?_
  refine ⟨convex_univ, fun y₁ _ y₂ _ hne a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, dist_eq_norm]
  have hdiff : a • y₁ + b • y₂ - x = a • (y₁ - x) + b • (y₂ - x) := by
    calc a • y₁ + b • y₂ - x = a • y₁ + b • y₂ - (a + b) • x := by rw [hab, one_smul]
      _ = a • (y₁ - x) + b • (y₂ - x) := by simp only [add_smul, smul_sub]; abel
  rw [hdiff]
  let u := y₁ - x; let v := y₂ - x
  have huv : u ≠ v := fun h ↦ hne (sub_left_inj.mp h)
  have hle : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
  rcases ne_or_eq ‖u‖ ‖v‖ with hn | hn
  · calc φ ‖a • u + b • v‖ ≤ φ (a * ‖u‖ + b * ‖v‖) :=
          hφ.monotoneOn (norm_nonneg _)
            (add_nonneg (mul_nonneg ha.le (norm_nonneg u)) (mul_nonneg hb.le (norm_nonneg v))) hle
      _ < a * φ ‖u‖ + b * φ ‖v‖ := by
          simpa only [smul_eq_mul] using
            hφ_sc.2 (mem_Ici.mpr (norm_nonneg u)) (mem_Ici.mpr (norm_nonneg v)) hn ha hb hab
  · have hlt : ‖a • u + b • v‖ < ‖u‖ := norm_combo_lt_of_ne le_rfl hn.symm.le huv ha hb hab
    calc φ ‖a • u + b • v‖ < φ ‖u‖ :=
          hφ.strictMonoOn (norm_nonneg _) (norm_nonneg u) hlt
      _ = a * φ ‖u‖ + b * φ ‖v‖ := by rw [← hn, ← add_mul, hab, one_mul]

/-- Concrete specialization of Assumption 3: `EuclideanSpace ℝ ι` with `φ x = x ^ p` (`1 < p`)
admits a unique continuous barycenter map for every `K ≥ 1` and `τ ∈ Δ^K`. -/
theorem uniqueContinuousBarycenter_euclidean_rpow {ι : Type*} [Fintype ι] {p : ℝ}
    (hp : 1 < p) :
    UniqueContinuousBarycenter (EuclideanSpace ℝ ι) (fun x : ℝ ↦ x ^ p) :=
  uniqueContinuousBarycenter_of_strictConvexOn_Ici
    (Real.isMatkowskiMinkowski_rpow hp.le) (strictConvexOn_rpow hp)

/-- **Erratum 1 counterexample (Lemma 4.2 without `[ProperSpace X]`)**: the punctured real line
`X := {x : ℝ // x ≠ 0}` is a locally compact Polish metric space that is not proper, and for
`K = 2`, `τ = ![1/2, 1/2]`, `φ x = x ^ 2`, and `X_vec = ![⟨-1, _⟩, ⟨1, _⟩]`, `barycenterPointObj`
has no minimizer in `X`, so no Borel barycenter map `(Fin 2 → X) → X` exists. -/
theorem erratum_barycenterMap_not_properSpace :
    let X := {x : ℝ // x ≠ 0}
    let φ : ℝ → ℝ := fun x ↦ x ^ 2
    let τ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    LocallyCompactSpace X ∧ PolishSpace X ∧ ¬ ProperSpace X ∧
      Real.IsMatkowskiMinkowski φ ∧ IsWeightVec τ ∧
      ¬ ∃ T : (Fin 2 → X) → X, ∀ Y_vec y,
        barycenterPointObj φ τ Y_vec (T Y_vec) ≤ barycenterPointObj φ τ Y_vec y := by
  intro X φ τ
  let X_vec : Fin 2 → X := ![⟨-1, by norm_num⟩, ⟨1, by norm_num⟩]
  have hlc : LocallyCompactSpace X := isOpen_ne.locallyCompactSpace
  have hpol : PolishSpace X := isOpen_ne.polishSpace
  have hnot_prop : ¬ ProperSpace X := by
    intro hprop
    have hcomp : IsCompact (Metric.closedBall (⟨1, by norm_num⟩ : X) 2) := isCompact_closedBall _ _
    have hseq : ∀ n : ℕ, (⟨1 / ((n : ℝ) + 1), by positivity⟩ : X) ∈
        Metric.closedBall (⟨1, by norm_num⟩ : X) 2 := fun n ↦ by
      rw [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq]
      have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hcl : IsClosed (Subtype.val '' Metric.closedBall (⟨1, by norm_num⟩ : X) 2) :=
      (hcomp.image continuous_subtype_val).isClosed
    have htend : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨y, hy, hy0⟩ := hcl.mem_of_tendsto htend (Filter.Eventually.of_forall fun n ↦
      ⟨_, hseq n, rfl⟩)
    exact y.2 hy0
  have hφ : Real.IsMatkowskiMinkowski φ := by
    convert Real.isMatkowskiMinkowski_rpow (by norm_num : (1 : ℝ) ≤ 2) using 2
    norm_num [φ]
  have hτ : IsWeightVec τ := ⟨fun i ↦ by fin_cases i <;> norm_num [τ], by norm_num [τ]⟩
  refine ⟨hlc, hpol, hnot_prop, hφ, hτ, fun ⟨T, hT⟩ ↦ ?_⟩
  let y₀ : X := T X_vec
  have hy₀_ne : y₀.1 ≠ 0 := y₀.2
  let y₁ : X := ⟨y₀.1 / 2, div_ne_zero hy₀_ne two_ne_zero⟩
  have hle := hT X_vec y₁
  have hd0 : dist y₀ (X_vec 0) = |y₀.1 - (-1)| := by
    dsimp [X_vec]; rw [Subtype.dist_eq, Real.dist_eq]
  have hd1 : dist y₀ (X_vec 1) = |y₀.1 - 1| := by
    dsimp [X_vec]; rw [Subtype.dist_eq, Real.dist_eq]
  have hd10 : dist y₁ (X_vec 0) = |y₀.1 / 2 - (-1)| := by
    dsimp [X_vec, y₁]; rw [Subtype.dist_eq, Real.dist_eq]
  have hd11 : dist y₁ (X_vec 1) = |y₀.1 / 2 - 1| := by
    dsimp [X_vec, y₁]; rw [Subtype.dist_eq, Real.dist_eq]
  simp only [barycenterPointObj_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, φ, τ] at hle
  change 1 / 2 * dist y₀ (X_vec 0) ^ 2 + 1 / 2 * dist y₀ (X_vec 1) ^ 2 ≤
    1 / 2 * dist y₁ (X_vec 0) ^ 2 + 1 / 2 * dist y₁ (X_vec 1) ^ 2 at hle
  rw [hd0, hd1, hd10, hd11, sq_abs, sq_abs, sq_abs, sq_abs] at hle
  have hsq : 0 < y₀.1 ^ 2 := sq_pos_of_ne_zero hy₀_ne
  linarith

end BorelBarycenterMap

/-! ### 2. Repaired Theorem 4.3: Barycenters and Multimarginal Equivalence -/

section BarycenterMultimarginal

/-- Multi-marginal cost of a coupling `γ` on `Fin K → X` for the barycenter problem:
$\int_{X^K} \inf_{y \in X} \sum_k \tau_k \varphi(d(y, x_k)) \, d\gamma(x)$. -/
def barycenterMultiCost {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (φ : ℝ → ℝ) {K : ℕ} (τ : Fin K → ℝ) (γ : Measure (Fin K → X)) : ℝ≥0∞ :=
  ∫⁻ X_vec, ⨅ y : X, ∑ k, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist y (X_vec k)) ∂γ

theorem barycenterMultiCost_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (φ : ℝ → ℝ) {K : ℕ} (τ : Fin K → ℝ) (γ : Measure (Fin K → X)) :
    barycenterMultiCost φ τ γ =
      ∫⁻ X_vec, ⨅ y : X, ∑ k, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist y (X_vec k))
        ∂γ := by
  rfl

/-- `ν` is a **$\varphi$-Wasserstein barycenter** of `μ : Fin K → Measure X` with weights `τ`
if `ν` is a probability measure (having finite $\varphi$-moment when `μ k` have finite
$\varphi$-moments) minimizing `ν' ↦ ∑ k, τ k * φ(W_φ(μ k, ν'))` among all probability measures
`ν' : Measure X`. -/
def IsPhiWassersteinBarycenter {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (φ : ℝ → ℝ) {K : ℕ} (τ : Fin K → ℝ) (μ : Fin K → Measure X) (ν : Measure X) : Prop :=
  IsProbabilityMeasure ν ∧
    ∀ ν' : Measure X, IsProbabilityMeasure ν' →
      ∑ k, ENNReal.ofReal (τ k) * phiTransportCost φ (μ k) ν ≤
        ∑ k, ENNReal.ofReal (τ k) * phiTransportCost φ (μ k) ν'

theorem isPhiWassersteinBarycenter_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (φ : ℝ → ℝ) {K : ℕ} (τ : Fin K → ℝ) (μ : Fin K → Measure X) (ν : Measure X) :
    IsPhiWassersteinBarycenter φ τ μ ν =
      (IsProbabilityMeasure ν ∧
        ∀ ν' : Measure X, IsProbabilityMeasure ν' →
          ∑ k, ENNReal.ofReal (τ k) * phiTransportCost φ (μ k) ν ≤
            ∑ k, ENNReal.ofReal (τ k) * phiTransportCost φ (μ k) ν') := by
  rfl

@[simp, grind =]
theorem isPhiWassersteinBarycenter_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (φ : ℝ → ℝ) {K : ℕ} (τ : Fin K → ℝ) (μ : Fin K → Measure X) (ν : Measure X) :
    IsPhiWassersteinBarycenter φ τ μ ν ↔
      IsProbabilityMeasure ν ∧
        ∀ ν' : Measure X, IsProbabilityMeasure ν' →
          ∑ k, ENNReal.ofReal (τ k) * phiTransportCost φ (μ k) ν ≤
            ∑ k, ENNReal.ofReal (τ k) * phiTransportCost φ (μ k) ν' := by
  rfl

private lemma applyENNReal_barycenterPointMinVal {X : Type*} [MetricSpace X] [ProperSpace X]
    {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} {τ : Fin K → ℝ} (hτ : IsWeightVec τ)
    (X_vec : Fin K → X) :
    ENNReal.ofReal (barycenterPointMinVal φ τ X_vec) =
      ⨅ y : X, ∑ k, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist y (X_vec k)) := by
  obtain ⟨y₀, hy₀⟩ := (nonempty_and_compact_barycenterArgmin hφ hτ X_vec).1
  have hy₀_min : ∀ z : X, barycenterPointObj φ τ X_vec y₀ ≤ barycenterPointObj φ τ X_vec z :=
    mem_barycenterArgminSet_iff.mp hy₀
  have hval : barycenterPointMinVal φ τ X_vec = barycenterPointObj φ τ X_vec y₀ := by
    rw [barycenterPointMinVal_def]
    exact IsLeast.csInf_eq ⟨⟨y₀, rfl⟩, fun r ⟨z, hz⟩ ↦ hz ▸ hy₀_min z⟩
  have hterm (y : X) :
      (∑ k, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist y (X_vec k))) =
        ENNReal.ofReal (barycenterPointObj φ τ X_vec y) := by
    rw [barycenterPointObj_apply, ENNReal.ofReal_sum_of_nonneg (fun k _ ↦
      mul_nonneg (hτ.nonneg k) (hφ.bijOn.mapsTo dist_nonneg))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.ofReal_mul (hτ.nonneg k), edist_dist, Real.applyENNReal_ofReal φ dist_nonneg]
  simp_rw [hterm]
  rw [hval]
  exact le_antisymm (le_iInf fun y ↦ ENNReal.ofReal_le_ofReal (hy₀_min y)) (iInf_le _ y₀)

private lemma continuous_iInf_barycenterMultiCost {X : Type*} [MetricSpace X] [ProperSpace X]
    {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} {τ : Fin K → ℝ}
    (hτ : IsWeightVec τ) :
    Continuous (fun X_vec : Fin K → X ↦
      ⨅ y : X, ∑ k, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist y (X_vec k))) := by
  have heq : (fun X_vec : Fin K → X ↦
      ⨅ y : X, ∑ k, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist y (X_vec k))) =
      fun X_vec ↦ ENNReal.ofReal (barycenterPointMinVal φ τ X_vec) :=
    funext fun X_vec ↦ (applyENNReal_barycenterPointMinVal hφ hτ X_vec).symm
  rw [heq]
  exact ENNReal.continuous_ofReal.comp (continuous_barycenterPointMinVal hφ hτ)

private lemma lintegral_sum_comp_borelMap {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} {τ : Fin K → ℝ}
    (hτ : IsWeightVec τ) {T : (Fin K → X) → X} (hT : IsBorelBarycenterMap φ τ T)
    (γ : Measure (Fin K → X)) :
    (∫⁻ X_vec, ∑ k, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist (T X_vec) (X_vec k)) ∂γ) =
      barycenterMultiCost φ τ γ := by
  rw [barycenterMultiCost_def]
  refine lintegral_congr fun X_vec ↦ ?_
  have hterm (y : X) :
      (∑ k, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist y (X_vec k))) =
        ENNReal.ofReal (barycenterPointObj φ τ X_vec y) := by
    rw [barycenterPointObj_apply, ENNReal.ofReal_sum_of_nonneg (fun k _ ↦
      mul_nonneg (hτ.nonneg k) (hφ.bijOn.mapsTo dist_nonneg))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.ofReal_mul (hτ.nonneg k), edist_dist, Real.applyENNReal_ofReal φ dist_nonneg]
  simp_rw [hterm]
  exact le_antisymm (le_iInf fun y ↦ ENNReal.ofReal_le_ofReal (hT.2 X_vec y)) (iInf_le _ (T X_vec))

private lemma exists_glue_phiTransportCost_eq {X : Type*} [MetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ)
    {K : ℕ} (μ : Fin K → Measure X) [∀ k, IsProbabilityMeasure (μ k)]
    (ν : Measure X) [IsProbabilityMeasure ν] :
    ∃ Γ : Measure (X × (Fin K → X)),
      Γ.fst = ν ∧
      TauCeti.Measure.IsMultiCoupling Γ.snd μ ∧
      ∀ k : Fin K,
        (∫⁻ q, Real.applyENNReal φ (edist q.1 (q.2 k)) ∂Γ) = phiTransportCost φ (μ k) ν := by
  choose π hπ using fun k ↦ exists_isOptimalPhiCoupling hφ ν (μ k)
  have hπ_opt (k : Fin K) := (isOptimalPhiCoupling_iff φ _ _ _).mp (hπ k)
  have hfst (k : Fin K) : (π k).fst = ν := (hπ_opt k).1.fst_eq
  obtain ⟨Γ, hΓfst, hΓk⟩ := Measure.exists_glue_pi_of_fst_eq hfst
  refine ⟨Γ, hΓfst, ⟨fun k ↦ ?_⟩, fun k ↦ ?_⟩
  · have hproj : ((Function.eval k : (Fin K → X) → X) ∘ Prod.snd) =
        Prod.snd ∘ Prod.map (id : X → X) (Function.eval k) := rfl
    have hmap_comp : (Γ.map (Prod.map (id : X → X) (Function.eval k))).map Prod.snd =
        Γ.map (Prod.snd ∘ Prod.map (id : X → X) (Function.eval k)) :=
      Measure.map_map measurable_snd (measurable_id.prodMap (measurable_pi_apply k))
    rw [Measure.snd, Measure.map_map (measurable_pi_apply k) measurable_snd, hproj,
      ← hmap_comp, hΓk k]
    exact (hπ_opt k).1.snd_eq
  · have hc_meas : Measurable fun z : X × X ↦ Real.applyENNReal φ (edist z.1 z.2) :=
      ((Real.continuous_applyENNReal hφ.bijOn hφ.strictMonoOn).comp continuous_edist).measurable
    have hmap_int : ∫⁻ z : X × X, Real.applyENNReal φ (edist z.1 z.2)
          ∂(Γ.map (Prod.map (id : X → X) (Function.eval k))) =
        ∫⁻ q : X × (Fin K → X), Real.applyENNReal φ (edist q.1 (q.2 k)) ∂Γ :=
      lintegral_map hc_meas (measurable_id.prodMap (measurable_pi_apply k))
    rw [← hmap_int, hΓk k, (hπ_opt k).2, phiTransportCost_eq_transportCost,
      phiTransportCost_eq_transportCost,
      TauCeti.transportCost_comm (fun x y ↦ by simp [edist_comm])]

private lemma sum_mul_phiTransportCost_map_le {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} (τ : Fin K → ℝ) {μ : Fin K → Measure X}
    {γ : Measure (Fin K → X)} (hγ : TauCeti.Measure.IsMultiCoupling γ μ)
    {T : (Fin K → X) → X} (hT : Measurable T) :
    ∑ k, ENNReal.ofReal (τ k) * phiTransportCost φ (μ k) (γ.map T) ≤
      ∫⁻ X_vec, ∑ k, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist (T X_vec) (X_vec k))
        ∂γ := by
  have hed (k : Fin K) :
      Measurable fun X_vec : Fin K → X ↦ Real.applyENNReal φ (edist (T X_vec) (X_vec k)) :=
    (Real.continuous_applyENNReal hφ.bijOn hφ.strictMonoOn).measurable.comp
      (hT.edist (measurable_pi_apply k))
  rw [lintegral_finsetSum Finset.univ fun k _ ↦ (hed k).const_mul _]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [lintegral_const_mul _ (hed k)]
  gcongr
  let ζ : Measure (X × X) := γ.map fun X_vec ↦ (X_vec k, T X_vec)
  have hm_pair : Measurable fun X_vec : Fin K → X ↦ (X_vec k, T X_vec) :=
    (measurable_pi_apply k).prodMk hT
  have hζ : IsCoupling ζ (μ k) (γ.map T) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst hm_pair]
      exact hγ.marginal_eq k
    · rw [Measure.snd, Measure.map_map measurable_snd hm_pair]
      rfl
  rw [phiTransportCost_def]
  refine (iInf₂_le ζ hζ).trans_eq ?_
  have hc_meas : Measurable fun z : X × X ↦ Real.applyENNReal φ (edist z.1 z.2) :=
    ((Real.continuous_applyENNReal hφ.bijOn hφ.strictMonoOn).comp continuous_edist).measurable
  rw [lintegral_map hc_meas hm_pair]
  exact lintegral_congr fun X_vec ↦ by simp only [edist_comm]

/-- **Repaired Theorem 4.3 (Part 1, existence of optimal multimarginal plan)**: on any proper
Polish metric space `X`, for any `φ` in `MI`, `K ≥ 1`, simplex weights `τ`, and Borel probability
measures `μ : Fin K → Measure X`, there exists a multi-marginal coupling `γ` minimizing
`barycenterMultiCost φ τ`. -/
theorem exists_isMultiCoupling_isMinOn_barycenterMultiCost {X : Type*} [MetricSpace X]
    [ProperSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} [NeZero K] {τ : Fin K → ℝ} (hτ : IsWeightVec τ)
    (μ : Fin K → Measure X) [∀ k, IsProbabilityMeasure (μ k)] :
    ∃ γ : Measure (Fin K → X), TauCeti.Measure.IsMultiCoupling γ μ ∧
      IsMinOn (barycenterMultiCost φ τ) {γ' | TauCeti.Measure.IsMultiCoupling γ' μ} γ := by
  have hc := continuous_iInf_barycenterMultiCost (X := X) hφ hτ
  exact exists_isMultiCoupling_isMinOn_lintegral (fun _ ↦ isTightMeasureSet_singleton)
    hc.lowerSemicontinuous

/-- **Repaired Theorem 4.3 (Part 2, pushforward of optimal multi-coupling is a barycenter)**: if
`γ` minimizes `barycenterMultiCost φ τ` among multi-couplings of `μ` and `T` is any Borel
barycenter map, then `γ.map T` is a $\varphi$-Wasserstein barycenter of `(μ, τ)`, and the
barycentric infimum equals `barycenterMultiCost φ τ γ`. -/
theorem isPhiWassersteinBarycenter_map_borelBarycenter {X : Type*} [MetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {φ : ℝ → ℝ}
    (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} [NeZero K] {τ : Fin K → ℝ} (hτ : IsWeightVec τ)
    {μ : Fin K → Measure X} [∀ k, IsProbabilityMeasure (μ k)]
    {γ : Measure (Fin K → X)} (hγ : TauCeti.Measure.IsMultiCoupling γ μ)
    (hmin : IsMinOn (barycenterMultiCost φ τ) {γ' | TauCeti.Measure.IsMultiCoupling γ' μ} γ)
    {T : (Fin K → X) → X} (hT : IsBorelBarycenterMap φ τ T) :
    IsPhiWassersteinBarycenter φ τ μ (γ.map T) ∧
      ∑ k, ENNReal.ofReal (τ k) * phiTransportCost φ (μ k) (γ.map T) =
        barycenterMultiCost φ τ γ := by
  have hprob_γ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure 0
  have hprob_map : IsProbabilityMeasure (γ.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.1.aemeasurable).mpr hprob_γ
  have hle_map :
      ∑ k, ENNReal.ofReal (τ k) * phiTransportCost φ (μ k) (γ.map T) ≤
        barycenterMultiCost φ τ γ := by
    rw [← lintegral_sum_comp_borelMap hφ hτ hT γ]
    exact sum_mul_phiTransportCost_map_le hφ τ hγ hT.1
  have hbound : ∀ ν' : Measure X, IsProbabilityMeasure ν' →
      barycenterMultiCost φ τ γ ≤ ∑ k, ENNReal.ofReal (τ k) * phiTransportCost φ (μ k) ν' := by
    intro ν' _
    obtain ⟨Γ, _, hΓsnd, hΓcost⟩ := exists_glue_phiTransportCost_eq hφ μ ν'
    have hΓle : barycenterMultiCost φ τ Γ.snd ≤
        ∑ k, ENNReal.ofReal (τ k) * phiTransportCost φ (μ k) ν' := by
      have hm₀ (k : Fin K) : Measurable fun q : X × (Fin K → X) ↦
          Real.applyENNReal φ (edist q.1 (q.2 k)) :=
        (Real.continuous_applyENNReal hφ.bijOn hφ.strictMonoOn).measurable.comp
          (measurable_fst.edist ((measurable_pi_apply k).comp measurable_snd))
      calc barycenterMultiCost φ τ Γ.snd
          ≤ ∫⁻ q, ⨅ y : X, ∑ k, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist y (q.2 k))
              ∂Γ := lintegral_map_le _ measurable_snd.aemeasurable
        _ ≤ ∫⁻ q, ∑ k, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist q.1 (q.2 k)) ∂Γ :=
            lintegral_mono fun q ↦ iInf_le _ q.1
        _ = ∑ k, ENNReal.ofReal (τ k) * phiTransportCost φ (μ k) ν' := by
            rw [lintegral_finsetSum Finset.univ fun k _ ↦ (hm₀ k).const_mul _]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [lintegral_const_mul _ (hm₀ k), hΓcost k]
    exact (hmin hΓsnd).trans hΓle
  have hge_map :
      barycenterMultiCost φ τ γ ≤
        ∑ k, ENNReal.ofReal (τ k) * phiTransportCost φ (μ k) (γ.map T) :=
    hbound (γ.map T) hprob_map
  refine ⟨⟨hprob_map, fun ν' hν' ↦ hle_map.trans (hbound ν' hν')⟩, le_antisymm hle_map hge_map⟩

/-- **Repaired Theorem 4.3 (Part 3, uniqueness characterization)**: if `T` is a unique continuous
barycenter map (`IsUniqueContinuousBarycenterMap φ τ T`), `μ k` all have finite $\varphi$-moments,
and `ν` is any $\varphi$-Wasserstein barycenter of `(μ, τ)`, then there exists an optimal
multi-coupling `γ'` minimizing `barycenterMultiCost φ τ` such that `ν = γ'.map T`. -/
theorem exists_isMultiCoupling_isMinOn_map_eq_of_isPhiWassersteinBarycenter {X : Type*}
    [MetricSpace X] [ProperSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {φ : ℝ → ℝ} (hφ : Real.IsMatkowskiMinkowski φ) {K : ℕ} [NeZero K] {τ : Fin K → ℝ}
    (hτ : IsWeightVec τ) {μ : Fin K → Measure X} (hμ : ∀ k, HasFinitePhiMoment φ (μ k))
    {T : (Fin K → X) → X} (hT : IsUniqueContinuousBarycenterMap φ τ T)
    {ν : Measure X} (hν : IsPhiWassersteinBarycenter φ τ μ ν) :
    ∃ γ' : Measure (Fin K → X), TauCeti.Measure.IsMultiCoupling γ' μ ∧
      IsMinOn (barycenterMultiCost φ τ) {γ'' | TauCeti.Measure.IsMultiCoupling γ'' μ} γ' ∧
      ν = γ'.map T := by
  have : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦ ((hasFinitePhiMoment_iff φ _).mp (hμ k)).1
  have : IsProbabilityMeasure ν := hν.1
  obtain ⟨γ₀, hγ₀, hmin₀⟩ := exists_isMultiCoupling_isMinOn_barycenterMultiCost hφ hτ μ
  have hT_borel : IsBorelBarycenterMap φ τ T := ⟨hT.1.measurable, hT.2.1⟩
  have hopt_T := (isPhiWassersteinBarycenter_map_borelBarycenter hφ hτ hγ₀ hmin₀ hT_borel).2
  obtain ⟨Γ, hΓfst, hΓsnd, hΓcost⟩ := exists_glue_phiTransportCost_eq hφ μ ν
  have hm₀ (k : Fin K) :
      Measurable fun q : X × (Fin K → X) ↦ Real.applyENNReal φ (edist q.1 (q.2 k)) :=
    (Real.continuous_applyENNReal hφ.bijOn hφ.strictMonoOn).measurable.comp
      (measurable_fst.edist ((measurable_pi_apply k).comp measurable_snd))
  let f : X × (Fin K → X) → ℝ≥0∞ :=
    fun q ↦ ∑ k, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist q.1 (q.2 k))
  let c : (Fin K → X) → ℝ≥0∞ :=
    fun X_vec ↦ ∑ k, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist (T X_vec) (X_vec k))
  have hf_meas : Measurable f := Finset.measurable_sum Finset.univ fun k _ ↦ (hm₀ k).const_mul _
  have hc_meas : Measurable c := by
    have hc_k (k : Fin K) :
        Measurable fun X_vec : Fin K → X ↦ Real.applyENNReal φ (edist (T X_vec) (X_vec k)) :=
      (Real.continuous_applyENNReal hφ.bijOn hφ.strictMonoOn).measurable.comp
        (hT.1.measurable.edist (measurable_pi_apply k))
    exact Finset.measurable_sum Finset.univ fun k _ ↦ (hc_k k).const_mul _
  have hΓf : ∫⁻ q, f q ∂Γ = ∑ k, ENNReal.ofReal (τ k) * phiTransportCost φ (μ k) ν := by
    rw [lintegral_finsetSum Finset.univ fun k _ ↦ (hm₀ k).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [lintegral_const_mul _ (hm₀ k), hΓcost k]
  have hfin : ∫⁻ q, f q ∂Γ ≠ ⊤ := by
    rw [hΓf]
    have hle_bary := hν.2 (μ 0) inferInstance
    have hlt_0 : ∑ k, ENNReal.ofReal (τ k) * phiTransportCost φ (μ k) (μ 0) < ⊤ :=
      ENNReal.sum_lt_top.mpr fun k _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (phiTransportCost_lt_top hφ (hμ k) (hμ 0))
    exact (hle_bary.trans_lt hlt_0).ne
  have hcf (q : X × (Fin K → X)) : c q.2 ≤ f q := by
    dsimp only [c, f]
    have hle : barycenterPointObj φ τ q.2 (T q.2) ≤ barycenterPointObj φ τ q.2 q.1 := hT.2.1 q.2 q.1
    have hof := ENNReal.ofReal_le_ofReal hle
    have hterm (y : X) :
        ENNReal.ofReal (barycenterPointObj φ τ q.2 y) =
          ∑ k, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist y (q.2 k)) := by
      rw [barycenterPointObj_apply, ENNReal.ofReal_sum_of_nonneg (fun k _ ↦
        mul_nonneg (hτ.nonneg k) (hφ.bijOn.mapsTo dist_nonneg))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ENNReal.ofReal_mul (hτ.nonneg k), edist_dist, Real.applyENNReal_ofReal φ dist_nonneg]
    rwa [hterm (T q.2), hterm q.1] at hof
  have hΓc : ∫⁻ q, c q.2 ∂Γ = barycenterMultiCost φ τ Γ.snd := by
    rw [Measure.snd, ← lintegral_map hc_meas measurable_snd,
      ← lintegral_sum_comp_borelMap hφ hτ hT_borel (Γ.map Prod.snd)]
  have hprob_γ₀ : IsProbabilityMeasure γ₀ := hγ₀.isProbabilityMeasure 0
  have hprob_map0 : IsProbabilityMeasure (γ₀.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.1.aemeasurable).mpr hprob_γ₀
  have hle_f_c : ∫⁻ q, f q ∂Γ ≤ ∫⁻ q, c q.2 ∂Γ := by
    have hν_le := hν.2 (γ₀.map T) hprob_map0
    rw [← hΓf, hopt_T] at hν_le
    rw [hΓc]
    exact hν_le.trans (hmin₀ hΓsnd)
  have hae : (fun q : X × (Fin K → X) ↦ c q.2) =ᵐ[Γ] f :=
    ae_eq_of_ae_le_of_lintegral_le (.of_forall hcf) (ne_top_of_le_ne_top hfin (lintegral_mono hcf))
      hf_meas.aemeasurable hle_f_c
  have h_ae_eq : (fun q : X × (Fin K → X) ↦ q.1) =ᵐ[Γ] fun q ↦ T q.2 := by
    filter_upwards [hae] with q hq
    refine hT.2.2 q.2 q.1 fun z ↦ ?_
    have hmin_T : barycenterPointObj φ τ q.2 (T q.2) ≤ barycenterPointObj φ τ q.2 z := hT.2.1 q.2 z
    have hc_eq : barycenterPointObj φ τ q.2 q.1 = barycenterPointObj φ τ q.2 (T q.2) := by
      have hterm (y : X) :
          ENNReal.ofReal (barycenterPointObj φ τ q.2 y) =
            ∑ k, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist y (q.2 k)) := by
        rw [barycenterPointObj_apply, ENNReal.ofReal_sum_of_nonneg (fun k _ ↦
          mul_nonneg (hτ.nonneg k) (hφ.bijOn.mapsTo dist_nonneg))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ENNReal.ofReal_mul (hτ.nonneg k), edist_dist, Real.applyENNReal_ofReal φ dist_nonneg]
      have hof : ENNReal.ofReal (barycenterPointObj φ τ q.2 q.1) =
          ENNReal.ofReal (barycenterPointObj φ τ q.2 (T q.2)) := by
        rw [hterm q.1, hterm (T q.2)]
        exact hq.symm
      exact (ENNReal.ofReal_eq_ofReal_iff (barycenterPointObj_nonneg hφ hτ q.2 q.1)
        (barycenterPointObj_nonneg hφ hτ q.2 (T q.2))).mp hof
    linarith
  have hmin_snd : IsMinOn (barycenterMultiCost φ τ) {γ'' | TauCeti.Measure.IsMultiCoupling γ'' μ}
      Γ.snd := by
    intro γ'' hγ''
    have hΓle := le_antisymm hle_f_c (lintegral_mono hcf)
    rw [hΓc] at hΓle
    have h1 : barycenterMultiCost φ τ Γ.snd ≤ barycenterMultiCost φ τ γ₀ := by
      rw [← hΓle, hΓf, ← hopt_T]
      exact hν.2 (γ₀.map T) hprob_map0
    exact h1.trans (hmin₀ hγ'')
  refine ⟨Γ.snd, hΓsnd, hmin_snd, ?_⟩
  calc ν = Γ.fst := hΓfst.symm
    _ = Γ.map Prod.fst := rfl
    _ = Γ.map (T ∘ Prod.snd) := Measure.map_congr h_ae_eq
    _ = Γ.snd.map T := (Measure.map_map hT.1.measurable measurable_snd).symm

/-- **Erratum 2 counterexample (Theorem 4.3 literal `\inf_{x \in X}` outside the integral)**:
with `K = 2`, `τ = ![1/2, 1/2]`, `φ(t) = t^2`, and `μ₀ = μ₁ = (1/2) δ_{-1} + (1/2) δ_1` on `ℝ`,
the literal objective `γ ↦ ⨅ x : ℝ, ∫ z, (1/2) * (z 0 - x)^2 + (1/2) * (z 1 - x)^2 ∂γ` attains
value `1` on BOTH the diagonal coupling `γ_diag` (whose pushforward `(1/2) δ_{-1} + (1/2) δ_1` is
NOT the `W₂`-barycenter) and the antidiagonal coupling `γ_anti` (whose pushforward `δ_0` is the
unique `W₂`-barycenter), whereas the repaired integrand `∫ ⨅ x, ... dγ` gives `0` on `γ_diag` and
`1` on `γ_anti`. -/
theorem erratum_thm43_iInf_outside_integral :
    let φ : ℝ → ℝ := fun t ↦ t ^ 2
    let τ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let μ₀ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)
    let μ : Fin 2 → Measure ℝ := fun _ ↦ μ₀
    let T : (Fin 2 → ℝ) → ℝ := fun z ↦ (z 0 + z 1) / 2
    let γ_diag : Measure (Fin 2 → ℝ) := (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ (-1 : ℝ)) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ (1 : ℝ))
    let γ_anti : Measure (Fin 2 → ℝ) := (1 / 2 : ℝ≥0∞) • Measure.dirac ![(-1 : ℝ), 1] +
      (1 / 2 : ℝ≥0∞) • Measure.dirac ![1, (-1 : ℝ)]
    let litObj : Measure (Fin 2 → ℝ) → ℝ≥0∞ := fun γ ↦
      ⨅ x : ℝ, ∫⁻ z, ∑ k : Fin 2,
        ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist x (z k)) ∂γ
    TauCeti.Measure.IsMultiCoupling γ_diag μ ∧
      TauCeti.Measure.IsMultiCoupling γ_anti μ ∧
      IsBorelBarycenterMap φ τ T ∧
      litObj γ_diag = 1 ∧ litObj γ_anti = 1 ∧
      barycenterMultiCost φ τ γ_diag = 0 ∧
      barycenterMultiCost φ τ γ_anti = 1 ∧
      γ_diag.map T = μ₀ ∧ γ_anti.map T = Measure.dirac 0 ∧ γ_diag.map T ≠ γ_anti.map T := by
  intro φ τ μ₀ μ T γ_diag γ_anti litObj
  have hτ : IsWeightVec τ := ⟨fun i ↦ by fin_cases i <;> norm_num [τ], by norm_num [τ]⟩
  have hm_ev (k : Fin 2) : Measurable (Function.eval k : (Fin 2 → ℝ) → ℝ) := measurable_pi_apply k
  have hc_diag : TauCeti.Measure.IsMultiCoupling γ_diag μ := ⟨fun k ↦ by
    change γ_diag.map (Function.eval k) = μ₀
    rw [Measure.map_add _ _ (hm_ev k), Measure.map_smul _ (hm_ev k).aemeasurable,
      Measure.map_smul _ (hm_ev k).aemeasurable,
      Measure.map_dirac' (hm_ev k), Measure.map_dirac' (hm_ev k)]⟩
  have hc_anti : TauCeti.Measure.IsMultiCoupling γ_anti μ := ⟨fun k ↦ by
    change γ_anti.map (Function.eval k) = μ₀
    rw [Measure.map_add _ _ (hm_ev k), Measure.map_smul _ (hm_ev k).aemeasurable,
      Measure.map_smul _ (hm_ev k).aemeasurable,
      Measure.map_dirac' (hm_ev k), Measure.map_dirac' (hm_ev k)]
    fin_cases k <;> [rfl; exact add_comm _ _]⟩
  have hT_borel : IsBorelBarycenterMap φ τ T := by
    refine ⟨by fun_prop, fun z y ↦ ?_⟩
    simp only [barycenterPointObj_apply, Fin.sum_univ_two, τ, φ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.dist_eq, sq_abs, T]
    linarith [sq_nonneg (y - (z 0 + z 1) / 2)]
  have hφ : Real.IsMatkowskiMinkowski φ := by
    convert Real.isMatkowskiMinkowski_rpow (by norm_num : (1 : ℝ) ≤ 2) using 2
    norm_num [φ]
  have hf_meas' (x : ℝ) : Measurable fun z : Fin 2 → ℝ ↦
      ∑ k : Fin 2, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist x (z k)) := by
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    exact ((Real.continuous_applyENNReal hφ.bijOn hφ.strictMonoOn).measurable.comp
      (measurable_const.edist (measurable_pi_apply k))).const_mul _
  have hsum_eval (x a b : ℝ) :
      (∑ k : Fin 2, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist x (![a, b] k))) =
        ENNReal.ofReal (1 / 2 * (x - a) ^ 2 + 1 / 2 * (x - b) ^ 2) := by
    rw [Fin.sum_univ_two]
    have h0 : edist x a = ENNReal.ofReal |x - a| := by rw [edist_dist, Real.dist_eq]
    have h1 : edist x b = ENNReal.ofReal |x - b| := by rw [edist_dist, Real.dist_eq]
    simp only [τ, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1,
      Real.applyENNReal_ofReal φ (abs_nonneg _), φ, sq_abs]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two]
    simp
  have hdiag_int (x : ℝ) :
      (∫⁻ z, ∑ k : Fin 2, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist x (z k)) ∂γ_diag) =
        ENNReal.ofReal (x ^ 2 + 1) := by
    have h0' : (fun _ : Fin 2 ↦ (-1 : ℝ)) = ![-1, -1] := by ext i; fin_cases i <;> rfl
    have h1' : (fun _ : Fin 2 ↦ (1 : ℝ)) = ![1, 1] := by ext i; fin_cases i <;> rfl
    have hγ_diag' : γ_diag = (1 / 2 : ℝ≥0∞) • Measure.dirac ![-1, -1] +
        (1 / 2 : ℝ≥0∞) • Measure.dirac ![1, 1] := by
      dsimp only [γ_diag]; rw [h0', h1']
    rw [hγ_diag', lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (hf_meas' x), lintegral_dirac' _ (hf_meas' x)]
    change (1 / 2 : ℝ≥0∞) * (∑ k : Fin 2, _) + (1 / 2 : ℝ≥0∞) * (∑ k : Fin 2, _) = _
    rw [hsum_eval x (-1) (-1), hsum_eval x 1 1, hhalf,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hanti_int (x : ℝ) :
      (∫⁻ z, ∑ k : Fin 2, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist x (z k)) ∂γ_anti) =
        ENNReal.ofReal (x ^ 2 + 1) := by
    dsimp only [γ_anti]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (hf_meas' x), lintegral_dirac' _ (hf_meas' x)]
    change (1 / 2 : ℝ≥0∞) * (∑ k : Fin 2, _) + (1 / 2 : ℝ≥0∞) * (∑ k : Fin 2, _) = _
    rw [hsum_eval x (-1) 1, hsum_eval x 1 (-1), hhalf,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hlit_diag : litObj γ_diag = 1 := by
    dsimp only [litObj]
    simp_rw [hdiag_int]
    refine le_antisymm ((iInf_le _ (0 : ℝ)).trans_eq (by norm_num))
      (le_iInf fun x ↦ by
        have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
        rw [h1]
        exact ENNReal.ofReal_le_ofReal (by linarith [sq_nonneg x]))
  have hlit_anti : litObj γ_anti = 1 := by
    dsimp only [litObj]
    simp_rw [hanti_int]
    refine le_antisymm ((iInf_le _ (0 : ℝ)).trans_eq (by norm_num))
      (le_iInf fun x ↦ by
        have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
        rw [h1]
        exact ENNReal.ofReal_le_ofReal (by linarith [sq_nonneg x]))
  have hcost_diag : barycenterMultiCost φ τ γ_diag = 0 := by
    rw [← lintegral_sum_comp_borelMap hφ hτ hT_borel γ_diag]
    have hm : Measurable fun z : Fin 2 → ℝ ↦
        ∑ k : Fin 2, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist (T z) (z k)) :=
      Finset.measurable_sum Finset.univ fun k _ ↦
        ((Real.continuous_applyENNReal hφ.bijOn hφ.strictMonoOn).measurable.comp
          (hT_borel.1.edist (measurable_pi_apply k))).const_mul _
    dsimp only [γ_diag]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hm, lintegral_dirac' _ hm]
    simp [T, edist_self, Real.applyENNReal_zero hφ.bijOn hφ.strictMonoOn]
  have hcost_anti : barycenterMultiCost φ τ γ_anti = 1 := by
    rw [← lintegral_sum_comp_borelMap hφ hτ hT_borel γ_anti]
    have hm : Measurable fun z : Fin 2 → ℝ ↦
        ∑ k : Fin 2, ENNReal.ofReal (τ k) * Real.applyENNReal φ (edist (T z) (z k)) :=
      Finset.measurable_sum Finset.univ fun k _ ↦
        ((Real.continuous_applyENNReal hφ.bijOn hφ.strictMonoOn).measurable.comp
          (hT_borel.1.edist (measurable_pi_apply k))).const_mul _
    have hT0 : T ![-1, 1] = 0 := by norm_num [T]
    have hT1 : T ![1, -1] = 0 := by norm_num [T]
    dsimp only [γ_anti]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hm, lintegral_dirac' _ hm]
    change (1 / 2 : ℝ≥0∞) * (∑ k : Fin 2, _) + (1 / 2 : ℝ≥0∞) * (∑ k : Fin 2, _) = 1
    simp_rw [hT0, hT1]
    rw [hsum_eval 0 (-1) 1, hsum_eval 0 1 (-1), hhalf,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num
  have hmap_diag : γ_diag.map T = μ₀ := by
    have hT0 : T (fun _ ↦ (-1 : ℝ)) = -1 := by norm_num [T]
    have hT1 : T (fun _ ↦ (1 : ℝ)) = 1 := by norm_num [T]
    dsimp only [γ_diag, μ₀]
    rw [Measure.map_add _ _ hT_borel.1, Measure.map_smul _ hT_borel.1.aemeasurable,
      Measure.map_smul _ hT_borel.1.aemeasurable,
      Measure.map_dirac' hT_borel.1, Measure.map_dirac' hT_borel.1, hT0, hT1]
  have hmap_anti : γ_anti.map T = Measure.dirac 0 := by
    have hT0 : T ![-1, 1] = 0 := by norm_num [T]
    have hT1 : T ![1, -1] = 0 := by norm_num [T]
    dsimp only [γ_anti]
    rw [Measure.map_add _ _ hT_borel.1, Measure.map_smul _ hT_borel.1.aemeasurable,
      Measure.map_smul _ hT_borel.1.aemeasurable,
      Measure.map_dirac' hT_borel.1, Measure.map_dirac' hT_borel.1, hT0, hT1,
      ← add_smul, ENNReal.add_halves 1, one_smul]
  have hne : γ_diag.map T ≠ γ_anti.map T := by
    intro h
    rw [hmap_diag, hmap_anti] at h
    have h0 := congrArg (fun m : Measure ℝ ↦ m ({0} : Set ℝ)) h
    simp [μ₀, Measure.dirac_apply' _ (measurableSet_singleton _)] at h0
  exact ⟨hc_diag, hc_anti, hT_borel, hlit_diag, hlit_anti, hcost_diag, hcost_anti,
    hmap_diag, hmap_anti, hne⟩

end BarycenterMultimarginal

end Papers.arxiv_2606_26482

end
