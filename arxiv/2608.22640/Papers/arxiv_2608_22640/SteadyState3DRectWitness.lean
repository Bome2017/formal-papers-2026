module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Li, Mykhailo Potomkin, "Kinetics of an
   Expanding Bacterial Colony: Continuum Modeling and Analysis", arXiv:2608.22640 (v1),
   https://arxiv.org/abs/2608.22640. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22640.SteadyState3DWitness
public import TauCeti.Analysis.Sobolev.W1p.Basic

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.BoundedVariation.BlowUp
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Positive 2D Mixed Dirichlet–Neumann Split-Rectangle Interface Witness

Constructs an explicit, non-zero, strictly positive 2D mixed Dirichlet–Neumann classical elliptic
interface solution witness (`exists_pos_isClassicalInterfaceSolution_with_neumann`) for Theorem
`\ref{t:3Dminimizer}` (`arXiv:2608.22640v1`, Section 2.2) on the split rectangle
`Ω = (-1, 1) × (0, 1)`, `ΩPlus = (0, 1) × (0, 1)`, `ΩMinus = (-1, 0) × (0, 1)`,
`ΓD = {-1} × [0, 1]`, with diffusivity ratio `d₀ = 1 / 2 ≠ 1` and homogeneous Neumann boundary
conditions on `frontier Ω \ ΓD`, under standard Lean axioms only.

## Main declarations

* `exists_pos_isClassicalInterfaceSolution_with_neumann`: non-zero, strictly positive 2D mixed
  Dirichlet–Neumann classical interface solution witness verifying positive Dirichlet and Neumann
  boundary surface measures, boundary-separation conditions, continuity along the reduced boundary,
  and equivalence `(i) ↔ (ii) ↔ (iii)`.

## Source correspondence

* `li2026bacterial.tex` (`arXiv:2608.22640v1`):
  `\label{t:3Dminimizer}` (lines 992–1220).

## Formalization notes

None in this file (see `SteadyState3DInterface.lean` and `SteadyState3DRegularity.lean` for
Theorem `\label{t:3Dminimizer}` notes).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_22640

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set TauCeti
open TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

/-! ### Private 2D open rectangle geometry and convex-Lipschitz helpers -/

section RectDomainHelpers

private def openRect (a₁ b₁ a₂ b₂ : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | a₁ < x 0 ∧ x 0 < b₁ ∧ a₂ < x 1 ∧ x 1 < b₂},
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (0 : Fin 2))).inter <|
      (isOpen_lt (PiLp.continuous_apply 2 _ (0 : Fin 2)) continuous_const).inter <|
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (1 : Fin 2))).inter
          (isOpen_lt (PiLp.continuous_apply 2 _ (1 : Fin 2)) continuous_const)⟩

private theorem coe_openRect (a₁ b₁ a₂ b₂ : ℝ) :
    (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | a₁ < x 0 ∧ x 0 < b₁ ∧ a₂ < x 1 ∧ x 1 < b₂} :=
  rfl

private theorem mem_openRect_iff {a₁ b₁ a₂ b₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ openRect a₁ b₁ a₂ b₂ ↔ a₁ < x 0 ∧ x 0 < b₁ ∧ a₂ < x 1 ∧ x 1 < b₂ :=
  Iff.rfl

private lemma convex_openRect (a₁ b₁ a₂ b₂ : ℝ) :
    Convex ℝ (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
  fun x hx y hy a b ha hb hab ↦ by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp_all [coe_openRect]
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp_all [coe_openRect]
    rw [SetLike.mem_coe, mem_openRect_iff] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by rw [← one_mul a₁, ← hab, add_mul]; nlinarith [ha_pos, hb_pos, hx.1, hy.1],
      by rw [← one_mul b₁, ← hab, add_mul]; nlinarith [ha_pos, hb_pos, hx.2.1, hy.2.1],
      by rw [← one_mul a₂, ← hab, add_mul]; nlinarith [ha_pos, hb_pos, hx.2.2.1, hy.2.2.1],
      by rw [← one_mul b₂, ← hab, add_mul]; nlinarith [ha_pos, hb_pos, hx.2.2.2, hy.2.2.2]⟩

private lemma isBounded_openRect (a₁ b₁ a₂ b₂ : ℝ) :
    IsBounded (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
  (isBounded_iff_subset_closedBall 0).mpr
    ⟨max |a₁| |b₁| + max |a₂| |b₂|, fun x hx ↦ by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        simpa [Fin.sum_univ_two] using EuclideanSpace.norm_sq_eq x
      have hsum : ‖x‖ ≤ |x 0| + |x 1| := by
        nlinarith [norm_nonneg x, sq_abs (x 0), sq_abs (x 1), abs_nonneg (x 0), abs_nonneg (x 1)]
      exact hsum.trans (add_le_add
        (abs_le.mpr ⟨by linarith [hx.1, neg_abs_le a₁, le_max_left |a₁| |b₁|],
          by linarith [hx.2.1, le_abs_self b₁, le_max_right |a₁| |b₁|]⟩)
        (abs_le.mpr ⟨by linarith [hx.2.2.1, neg_abs_le a₂, le_max_left |a₂| |b₂|],
          by linarith [hx.2.2.2, le_abs_self b₂, le_max_right |a₂| |b₂|]⟩))⟩

private theorem closure_openRect_eq {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    closure (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | a₁ ≤ x 0 ∧ x 0 ≤ b₁ ∧ a₂ ≤ x 1 ∧ x 1 ≤ b₂} := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | a₁ ≤ x 0 ∧ x 0 ≤ b₁ ∧ a₂ ≤ x 1 ∧ x 1 ≤ b₂}
  have hS_closed : IsClosed S :=
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ (0 : Fin 2))).inter <|
      (isClosed_le (PiLp.continuous_apply 2 _ (0 : Fin 2)) continuous_const).inter <|
        (isClosed_le continuous_const (PiLp.continuous_apply 2 _ (1 : Fin 2))).inter
          (isClosed_le (PiLp.continuous_apply 2 _ (1 : Fin 2)) continuous_const)
  refine Subset.antisymm (closure_minimal (fun x hx ↦
      ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩) hS_closed) fun x hx ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(a₁ + b₁) / 2, (a₂ + b₂) / 2]
  let t : ℝ := min (1 / 2) (ε / (2 * (‖x - m‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
  let y : EuclideanSpace ℝ (Fin 2) := (1 - t) • x + t • m
  have hm0 : m 0 = (a₁ + b₁) / 2 := rfl
  have hm1 : m 1 = (a₂ + b₂) / 2 := rfl
  have hy_mem : y ∈ (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_openRect, mem_ofPred_eq]
    simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hm0, hm1]
    exact ⟨by nlinarith [hx.1, h₁], by nlinarith [hx.2.1, h₁],
      by nlinarith [hx.2.2.1, h₂], by nlinarith [hx.2.2.2, h₂]⟩
  refine ⟨y, hy_mem, ?_⟩
  rw [dist_eq_norm, show x - y = t • (x - m) from by dsimp only [y]; module,
    norm_smul, Real.norm_of_nonneg ht_pos.le]
  have ht_le : t ≤ ε / (2 * (‖x - m‖ + 1)) := min_le_right _ _
  calc t * ‖x - m‖
      ≤ ε / (2 * (‖x - m‖ + 1)) * ‖x - m‖ := mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
    _ = ε / 2 * (‖x - m‖ / (‖x - m‖ + 1)) := by field_simp
    _ ≤ ε / 2 * 1 := by
        gcongr
        exact (div_le_one (by positivity)).mpr (by linarith)
    _ < ε := by linarith

private theorem frontier_openRect_eq {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    frontier (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | (a₁ ≤ x 0 ∧ x 0 ≤ b₁ ∧ a₂ ≤ x 1 ∧ x 1 ≤ b₂) ∧
        (x 0 = a₁ ∨ x 0 = b₁ ∨ x 1 = a₂ ∨ x 1 = b₂)} := by
  rw [(openRect a₁ b₁ a₂ b₂).isOpen.frontier_eq, closure_openRect_eq h₁ h₂]
  ext x
  simp only [Set.mem_sdiff, mem_ofPred_eq, coe_openRect]
  constructor
  · rintro ⟨hx, hnot⟩
    refine ⟨hx, ?_⟩
    by_contra! hne
    exact hnot ⟨lt_of_le_of_ne hx.1 hne.1.symm, lt_of_le_of_ne hx.2.1 hne.2.1,
      lt_of_le_of_ne hx.2.2.1 hne.2.2.1.symm, lt_of_le_of_ne hx.2.2.2 hne.2.2.2⟩
  · rintro ⟨hx, heq⟩
    refine ⟨hx, fun hmem ↦ ?_⟩
    rcases heq with h | h | h | h <;> linarith [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2]

private def rectBottomEdge (a₁ b₁ a₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | a₁ < x 0 ∧ x 0 < b₁ ∧ x 1 = a₂}

private def rectTopEdge (a₁ b₁ b₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | a₁ < x 0 ∧ x 0 < b₁ ∧ x 1 = b₂}

private def rectLeftEdge (a₁ a₂ b₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 = a₁ ∧ a₂ < x 1 ∧ x 1 < b₂}

private def rectRightEdge (b₁ a₂ b₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 = b₁ ∧ a₂ < x 1 ∧ x 1 < b₂}

private lemma measurableSet_coord_eq {c : ℝ} (i : Fin 2) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x i = c} :=
  (isClosed_eq (PiLp.continuous_apply 2 _ i) continuous_const).measurableSet

private lemma measurableSet_coord_Ioo {a b : ℝ} (i : Fin 2) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | a < x i ∧ x i < b} :=
  ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)).inter
    (isOpen_lt (PiLp.continuous_apply 2 _ i) continuous_const)).measurableSet

private lemma measurableSet_rectLeftEdge (a₁ a₂ b₂ : ℝ) :
    MeasurableSet (rectLeftEdge a₁ a₂ b₂) := by
  rw [show rectLeftEdge a₁ a₂ b₂ =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = a₁} ∩ {x | a₂ < x 1 ∧ x 1 < b₂} by
    ext x; simp [rectLeftEdge]]
  exact (measurableSet_coord_eq 0).inter (measurableSet_coord_Ioo 1)

private lemma measurableSet_rectRightEdge (b₁ a₂ b₂ : ℝ) :
    MeasurableSet (rectRightEdge b₁ a₂ b₂) := by
  rw [show rectRightEdge b₁ a₂ b₂ =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = b₁} ∩ {x | a₂ < x 1 ∧ x 1 < b₂} by
    ext x; simp [rectRightEdge]]
  exact (measurableSet_coord_eq 0).inter (measurableSet_coord_Ioo 1)

private lemma rectLeftEdge_subset_frontier {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    rectLeftEdge a₁ a₂ b₂ ⊆
      frontier (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx
  rw [frontier_openRect_eq h₁ h₂]
  exact ⟨⟨hx.1.ge, hx.1.le.trans h₁.le, hx.2.1.le, hx.2.2.le⟩, Or.inl hx.1⟩

private theorem rectRightEdge_subset_frontier {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    rectRightEdge b₁ a₂ b₂ ⊆
      frontier (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx
  rw [frontier_openRect_eq h₁ h₂]
  exact ⟨⟨h₁.le.trans hx.1.ge, hx.1.le, hx.2.1.le, hx.2.2.le⟩, Or.inr (Or.inl hx.1)⟩

private lemma euclideanSurfaceMeasure_vertical_edge
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {c a b : ℝ}
    (hsub : {x : EuclideanSpace ℝ (Fin 2) | x 0 = c ∧ a < x 1 ∧ x 1 < b} ⊆ frontier Ω)
    (hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 0 = c ∧ a < x 1 ∧ x 1 < b}) :
    PDE.euclideanSurfaceMeasure Ω
        {x : EuclideanSpace ℝ (Fin 2) | x 0 = c ∧ a < x 1 ∧ x 1 < b} =
      ENNReal.ofReal (b - a) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = c ∧ a < x 1 ∧ x 1 < b}
  let ι_v : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![c, t 0]
  have hι_iso : Isometry ι_v := by
    refine Isometry.of_dist_eq fun t₁ t₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [ι_v]
  have hS_img : S = ι_v '' {t : EuclideanSpace ℝ (Fin 1) | a < t 0 ∧ t 0 < b} := by
    ext x
    constructor
    · intro hx
      refine ⟨WithLp.toLp 2 ![x 1], ⟨hx.2.1, hx.2.2⟩, ?_⟩
      ext i
      fin_cases i
      · simpa [ι_v] using hx.1.symm
      · simp [ι_v]
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by simp [ι_v], by simpa [ι_v] using ht.1, by simpa [ι_v] using ht.2⟩
  have hpre_Ioo : {t : EuclideanSpace ℝ (Fin 1) | a < t 0 ∧ t 0 < b} =
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) ⁻¹' Ioo a b := by
    ext t
    simp [EuclideanSpace.proj]
  rw [PDE.euclideanSurfaceMeasure_apply Ω hmeas, inter_eq_left.2 hsub]
  change μHE[1] S = ENNReal.ofReal (b - a)
  rw [hS_img, hι_iso.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume 1, hpre_Ioo,
    (volume_preserving_euclideanSpace_proj (0 : Fin 1)).measure_preimage
      measurableSet_Ioo.nullMeasurableSet,
    Real.volume_Ioo]

private lemma euclideanSurfaceMeasure_rectLeftEdge_pos {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    0 < PDE.euclideanSurfaceMeasure (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2)))
      (rectLeftEdge a₁ a₂ b₂) := by
  rw [show rectLeftEdge a₁ a₂ b₂ =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = a₁ ∧ a₂ < x 1 ∧ x 1 < b₂} from rfl,
    euclideanSurfaceMeasure_vertical_edge (rectLeftEdge_subset_frontier h₁ h₂)
      (measurableSet_rectLeftEdge a₁ a₂ b₂),
    ENNReal.ofReal_pos]
  linarith

private lemma euclideanSurfaceMeasure_rectRightEdge_pos {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    0 < PDE.euclideanSurfaceMeasure (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2)))
      (rectRightEdge b₁ a₂ b₂) := by
  rw [show rectRightEdge b₁ a₂ b₂ =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = b₁ ∧ a₂ < x 1 ∧ x 1 < b₂} from rfl,
    euclideanSurfaceMeasure_vertical_edge (rectRightEdge_subset_frontier h₁ h₂)
      (measurableSet_rectRightEdge b₁ a₂ b₂),
    ENNReal.ofReal_pos]
  linarith

private lemma isBoundedLipschitzDomain_of_image_isLipschitzDomainWith {d : ℕ} (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hbdd : IsBounded Ω) {L : ℝ≥0}
    (hLip : (PDE.euclideanSplitEquiv hd '' Ω).IsLipschitzDomainWith L) :
    IsBoundedLipschitzDomain Ω := by
  let g := (PDE.euclideanSplitEquiv hd).toAffineIsometryEquiv
  let U : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) := g '' Ω
  obtain ⟨hU_open, hU_at⟩ := (Set.isLipschitzDomainWith_iff U L).1 hLip
  have hopen : IsOpen Ω := by rwa [← g.toHomeomorph.isOpen_image]
  have hU_bdd : IsBounded U := g.lipschitzWith.isBounded_image hbdd
  have hK_cpt : IsCompact (frontier U) :=
    isCompact_of_isClosed_isBounded isClosed_frontier
      (hU_bdd.closure.subset frontier_subset_closure)
  obtain ⟨t, e, φ, a, b, hcharts, hcov⟩ :=
    hK_cpt.exists_finset_isLipschitzChartWith_cover hU_at
  have hopen_cov : ∀ i : {p // p ∈ t}, IsOpen ((e i.1) ⁻¹' normalCylinder (a i.1) (b i.1)) :=
    fun i ↦ (isOpen_normalCylinder _ _).preimage (e i.1).continuous
  have hsub_cov : frontier U ⊆ ⋃ i : {p // p ∈ t},
      (e i.1) ⁻¹' normalCylinder (a i.1) (b i.1) := fun z hz ↦ by
    obtain ⟨p, hpt, hzp⟩ := mem_iUnion₂.1 (hcov hz)
    exact mem_iUnion.2 ⟨⟨p, hpt⟩, hzp⟩
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric hK_cpt hopen_cov hsub_cov
  let M : ℝ := max (L : ℝ) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hL_le_M : (L : ℝ) ≤ M := le_max_left _ _
  let r₀ : ℝ := δ / (2 * M + 3)
  have hr₀_pos : 0 < r₀ := div_pos hδ_pos (by positivity)
  refine isBoundedLipschitzDomain_iff.2 ⟨hbdd, r₀, M,
    hasLipschitzBoundary_iff.2 ⟨hd, hr₀_pos, hM_pos, hopen, fun z hz ↦ ?_⟩⟩
  have hgz_fr : g z ∈ frontier U := by
    change g.toHomeomorph z ∈ frontier (g.toHomeomorph '' Ω)
    rw [← g.toHomeomorph.image_frontier]
    exact ⟨z, hz, rfl⟩
  obtain ⟨⟨p, hpt⟩, hball_sub⟩ := hleb (g z) hgz_fr
  obtain ⟨-, -, hchart⟩ := hcharts p hpt
  let q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) := e p (g z)
  let e' := (e p).trans (AffineIsometryEquiv.constVAdd ℝ _ (-q))
  let ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ := fun w ↦ φ p (w + q.snd) - q.fst
  have hψ0 : ψ 0 = 0 := by
    have hq_cyl : q ∈ normalCylinder (a p) (b p) := hball_sub (mem_ball_self hδ_pos)
    have hq_fst : q.fst = φ p q.snd :=
      hchart.toIsLipschitzChart.fst_apply_eq_of_mem_frontier hgz_fr hq_cyl
    simp [ψ, hq_fst]
  have hψ_lip : ∀ u v : EuclideanSpace ℝ (Fin (d - 1)), |ψ u - ψ v| ≤ M * ‖u - v‖ := by
    intro u v
    have hsub : ψ u - ψ v = φ p (u + q.snd) - φ p (v + q.snd) := by simp only [ψ]; ring
    rw [hsub, ← Real.dist_eq, ← dist_eq_norm]
    have hd1 := hchart.lipschitzWith.dist_le_mul (u + q.snd) (v + q.snd)
    rw [dist_add_right] at hd1
    exact hd1.trans (mul_le_mul_of_nonneg_right hL_le_M dist_nonneg)
  let Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (PDE.euclideanSplitEquiv hd).trans
      ((e p).linearIsometryEquiv.trans (PDE.euclideanSplitEquiv hd).symm)
  let C : BoundaryGraphChart d :=
    { center := z, rotation := Q, profile := ψ }
  have hto_e' : ∀ x : EuclideanSpace ℝ (Fin d),
      PDE.euclideanSplitEquiv hd (C.toCoord x) = e' (g x) := fun x ↦ by
    rw [BoundaryGraphChart.toCoord_apply]
    have hrot : Q (x - z) =
        (PDE.euclideanSplitEquiv hd).symm ((e p).linearIsometryEquiv (g x - g z)) := by
      simp only [Q, LinearIsometryEquiv.trans_apply]
      have hg_sub : PDE.euclideanSplitEquiv hd (x - z) = g x - g z :=
        map_sub (PDE.euclideanSplitEquiv hd) x z
      exact congrArg (PDE.euclideanSplitEquiv hd).symm
        (congrArg (e p).linearIsometryEquiv hg_sub)
    rw [hrot, LinearIsometryEquiv.apply_symm_apply]
    have hlin : (e p).linearIsometryEquiv (g x - g z) = e p (g x) - q := by
      have hsub := (e p).map_vsub (g x) (g z)
      simpa [q, vsub_eq_sub] using hsub
    rw [hlin]
    simp [e', sub_eq_add_neg, add_comm]
  have hfrom_e' : ∀ y : EuclideanSpace ℝ (Fin d),
      C.fromCoord y = g.symm (e'.symm (PDE.euclideanSplitEquiv hd y)) := fun y ↦ by
    apply (PDE.euclideanSplitEquiv hd).injective
    have hg_id : PDE.euclideanSplitEquiv hd (g.symm (e'.symm
        (PDE.euclideanSplitEquiv hd y))) =
        e'.symm (PDE.euclideanSplitEquiv hd y) :=
      g.apply_symm_apply _
    have h1 := hto_e' (C.fromCoord y)
    rw [C.toCoord_fromCoord] at h1
    have h2 : g (C.fromCoord y) = e'.symm (PDE.euclideanSplitEquiv hd y) :=
      e'.injective (by simpa [e'.apply_symm_apply] using h1.symm)
    have h3 : PDE.euclideanSplitEquiv hd (C.fromCoord y) = g (C.fromCoord y) := rfl
    rw [h3, h2, hg_id]
  have hcyl_in_ball : ∀ y : EuclideanSpace ℝ (Fin d), y ∈ boundaryCylinder d r₀ M →
      (e p).symm (q + PDE.euclideanSplitEquiv hd y) ∈ ball (g z) δ := by
    intro y hy
    rcases mem_boundaryCylinder.mp hy with ⟨htang, hvert⟩
    rw [mem_ball, dist_eq_norm]
    have heq : (e p).symm (q + PDE.euclideanSplitEquiv hd y) - g z =
        (e p).linearIsometryEquiv.symm (PDE.euclideanSplitEquiv hd y) := by
      have hsub := (e p).symm.map_vsub (q + PDE.euclideanSplitEquiv hd y) q
      rw [vsub_eq_sub, add_sub_cancel_left] at hsub
      have hgz : (e p).symm q = g z := (e p).symm_apply_apply (g z)
      rw [hgz] at hsub
      change (e p).symm (q + PDE.euclideanSplitEquiv hd y) - g z =
        (e p).linearIsometryEquiv.symm (PDE.euclideanSplitEquiv hd y)
      exact hsub.symm
    rw [heq, LinearIsometryEquiv.norm_map, (PDE.euclideanSplitEquiv hd).norm_map]
    have hsq := norm_sq_euclideanSplitJoin hd (tangentialCoord y) (verticalCoord y)
    rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsq
    have hle : ‖y‖ ≤ ‖tangentialCoord y‖ + |verticalCoord y| := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hsq]
      nlinarith [norm_nonneg (tangentialCoord y), abs_nonneg (verticalCoord y),
        sq_abs (verticalCoord y)]
    have hmul : (2 * M + 3) * r₀ = δ := by
      dsimp only [r₀]
      have hne : (2 * M + 3 : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    linarith
  have h_iff : ∀ y ∈ boundaryCylinder d r₀ M,
      (C.fromCoord y ∈ Ω ↔ C.profile (tangentialCoord y) < verticalCoord y) ∧
      (C.fromCoord y ∈ frontier Ω ↔ verticalCoord y = C.profile (tangentialCoord y)) := by
    intro y hy
    have hball_pt := hcyl_in_ball y hy
    have h_cyl_orig : q + PDE.euclideanSplitEquiv hd y ∈ normalCylinder (a p) (b p) := by
      have hm := hball_sub hball_pt
      simpa using hm
    have hfrom_g : g (C.fromCoord y) = (e p).symm (q + PDE.euclideanSplitEquiv hd y) := by
      rw [hfrom_e', g.apply_symm_apply]
      have hconst : (AffineIsometryEquiv.constVAdd ℝ
          (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) (-q)).symm
          (PDE.euclideanSplitEquiv hd y) =
          q + PDE.euclideanSplitEquiv hd y := by
        rw [AffineIsometryEquiv.symm_apply_eq]
        simp [add_comm]
      change (e p).symm ((AffineIsometryEquiv.constVAdd ℝ _ (-q)).symm
        (PDE.euclideanSplitEquiv hd y)) = _
      rw [hconst]
    have hmem_U : g (C.fromCoord y) ∈ U ↔
        φ p (q.snd + tangentialCoord y) < q.fst + verticalCoord y := by
      have hm := hchart.toIsLipschitzChart.mem_iff (x := g (C.fromCoord y))
        (by simpa [hfrom_g] using h_cyl_orig)
      simpa [hfrom_g, add_comm] using hm
    have hmem_Ω : C.fromCoord y ∈ Ω ↔ ψ (tangentialCoord y) < verticalCoord y := by
      have hg_img : C.fromCoord y ∈ Ω ↔ g (C.fromCoord y) ∈ U :=
        (g.injective.mem_set_image).symm
      rw [hg_img, hmem_U]
      simp only [ψ]
      rw [add_comm (tangentialCoord y) q.snd]
      constructor <;> intro h <;> linarith
    have hmem_fr_U : g (C.fromCoord y) ∈ frontier U ↔
        verticalCoord y = ψ (tangentialCoord y) := by
      have hfr_cyl := hchart.toIsLipschitzChart.image_frontier_inter_normalCylinder
      have h_eq : g (C.fromCoord y) ∈ frontier U ↔
          e p (g (C.fromCoord y)) ∈
            {w | w.fst = φ p w.snd} ∩ normalCylinder (a p) (b p) := by
        constructor
        · intro hx
          have hmem : e p (g (C.fromCoord y)) ∈
              e p '' frontier U ∩ normalCylinder (a p) (b p) :=
            ⟨⟨_, hx, rfl⟩, by simpa [hfrom_g] using h_cyl_orig⟩
          rwa [hfr_cyl] at hmem
        · intro hx
          rw [← hfr_cyl] at hx
          exact (e p).injective.mem_set_image.mp hx.1
      rw [h_eq]
      have he_pt : e p (g (C.fromCoord y)) = q + PDE.euclideanSplitEquiv hd y := by
        simp [hfrom_g]
      rw [he_pt]
      simp only [mem_inter_iff, mem_ofPred_eq, h_cyl_orig, and_true, WithLp.add_fst,
        WithLp.add_snd, PDE.fst_euclideanSplitEquiv,
        PDE.snd_euclideanSplitEquiv, ψ]
      rw [add_comm q.snd (tangentialCoord y)]
      constructor <;> intro h <;> linarith
    have hmem_fr : C.fromCoord y ∈ frontier Ω ↔
        verticalCoord y = C.profile (tangentialCoord y) := by
      have hfr_img : C.fromCoord y ∈ frontier Ω ↔ g (C.fromCoord y) ∈ frontier U := by
        change C.fromCoord y ∈ frontier Ω ↔
          g.toHomeomorph (C.fromCoord y) ∈ frontier (g.toHomeomorph '' Ω)
        rw [← g.toHomeomorph.image_frontier]
        exact (g.injective.mem_set_image).symm
      exact hfr_img.trans hmem_fr_U
    exact ⟨hmem_Ω, hmem_fr⟩
  refine ⟨C, rfl, hψ0, hψ_lip, ?_⟩
  rw [BoundaryGraphChart.matchesCylinder_iff]
  refine ⟨Set.ext fun y ↦ ?_, Set.ext fun y ↦ ?_⟩
  · constructor
    · rintro ⟨hy_im, hy_cyl⟩
      rw [C.mem_image_toCoord] at hy_im
      exact ⟨hy_cyl, (h_iff y hy_cyl).1.mp hy_im⟩
    · rintro ⟨hy_cyl, hlt⟩
      exact ⟨C.mem_image_toCoord.mpr ((h_iff y hy_cyl).1.mpr hlt), hy_cyl⟩
  · constructor
    · rintro ⟨hy_im, hy_cyl⟩
      rw [C.mem_image_toCoord] at hy_im
      exact ⟨hy_cyl, (h_iff y hy_cyl).2.mp hy_im⟩
    · rintro ⟨hy_cyl, heq⟩
      exact ⟨C.mem_image_toCoord.mpr ((h_iff y hy_cyl).2.mpr heq), hy_cyl⟩

private theorem isBoundedLipschitzDomain_openRect (a₁ b₁ a₂ b₂ : ℝ) :
    IsBoundedLipschitzDomain (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
  let g := (PDE.euclideanSplitEquiv (by decide : 0 < 2)).toAffineIsometryEquiv
  have hbdd := isBounded_openRect a₁ b₁ a₂ b₂
  obtain ⟨L, hLip⟩ := (convex_openRect a₁ b₁ a₂ b₂).exists_isLipschitzDomainWith_image_of_isBounded
    (openRect a₁ b₁ a₂ b₂).isOpen hbdd g
  exact isBoundedLipschitzDomain_of_image_isLipschitzDomainWith (by decide : 0 < 2) hbdd hLip

end RectDomainHelpers

/-! ### Non-zero, strictly positive 2D mixed Dirichlet–Neumann rectangle witness -/

section Mixed2DWitness

private theorem grad_comp_proj_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0)) x =
      deriv f (x 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
  ext_inner_right ℝ fun _ ↦ by
    let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    have hhd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0))
        (deriv f (x 0) • p₀) x :=
      (hf.differentiable two_ne_zero (x 0)).hasDerivAt.comp_hasFDerivAt x p₀.hasFDerivAt
    rw [inner_gradient_left, hhd.fderiv]
    simp [p₀, real_inner_smul_left]

private theorem laplacian_comp_proj_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0)) x = deriv (deriv f) (x 0) := by
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2); let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hfeq : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (y 0)) =
      fun y ↦ deriv f (y 0) • p₀ := funext fun y ↦
    ((hf.differentiable two_ne_zero (y 0)).hasDerivAt.comp_hasFDerivAt y p₀.hasFDerivAt :
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ f (z 0)) (deriv f (y 0) • p₀) y).fderiv
  have hhd2 : HasFDerivAt (deriv f ∘ p₀) (deriv (deriv f) (x 0) • p₀) x :=
    (hf.differentiable_deriv_two (x 0)).hasDerivAt.comp_hasFDerivAt x p₀.hasFDerivAt
  rw [laplacian_eq_sum_fderiv_fderiv_apply b (by
      rw [hfeq]; exact ((hf.differentiable_deriv_two (x 0)).hasDerivAt.comp_hasFDerivAt x
        p₀.hasFDerivAt).differentiableAt.smul_const p₀),
    Fin.sum_univ_two, hfeq, show (fun y : EuclideanSpace ℝ (Fin 2) ↦ (deriv f (y 0) • p₀) (b 0)) =
      deriv f ∘ p₀ from funext fun _ ↦ by simp [p₀, b, EuclideanSpace.basisFun_apply],
    show (fun y : EuclideanSpace ℝ (Fin 2) ↦ (deriv f (y 0) • p₀) (b 1)) =
      Function.const _ (0 : ℝ) from funext fun _ ↦ by simp [p₀, b, EuclideanSpace.basisFun_apply],
    hhd2.fderiv, fderiv_const]
  simp [p₀, b, EuclideanSpace.basisFun_apply]

private theorem rect_blowup_ae_eq {R F : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ reducedBoundary volume ⊤ R) (hF : IsOpen F)
    (hloc : ∀ M > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) M,
      (x + r • y ∈ R ↔ y ∈ F)) :
    F =ᵐ[volume] {y : EuclideanSpace ℝ (Fin 2) | ⟪y, outerNormal volume ⊤ R x⟫_ℝ < 0} := by
  refine ae_eq_setOf_inner_lt_of_tendsto_measure_symmDiff_inter (r := id) (by norm_num) hx
    tendsto_id hF.measurableSet.nullMeasurableSet fun K hK ↦ ?_
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0; refine tendsto_const_nhds.congr' ?_
  filter_upwards [hloc (max M 1) (by positivity)] with r hr
  have hem : (symmDiff ((fun y ↦ x + r • y) ⁻¹' R) F ∩ K) = ∅ := by
    ext y; simp only [mem_inter_iff, mem_symmDiff, mem_preimage, mem_empty_iff_false, iff_false,
      not_and]
    intro hsd hyK; have hyM := (hM.trans (closedBall_subset_closedBall (le_max_left M 1))) hyK
    rcases hsd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      [exact h2 ((hr y hyM).mp h1); exact h2 ((hr y hyM).mpr h1)]
  dsimp only [id_eq]; rw [hem, measure_empty]

private theorem rect_coord_blowup_iff {c l u r M y0 : ℝ} (hlu : l < u) (hr0 : 0 < r)
    (hrM : r * M < u - l) (hy0 : |y0| ≤ M) (hc : c = l ∨ c = u) :
    (l < c + r * y0 ∧ c + r * y0 < u) ↔ 0 < (if c = l then (1 : ℝ) else -1) * y0 := by
  have hrx : |r * y0| ≤ r * M := by
    rw [abs_mul, abs_of_pos hr0]; exact mul_le_mul_of_nonneg_left hy0 hr0.le
  rcases hc with rfl | rfl
  · simp only [↓reduceIte, one_mul]
    exact ⟨fun h ↦ by nlinarith, fun hy ↦ ⟨by nlinarith, by linarith [(abs_le.mp hrx).2]⟩⟩
  · simp only [hlu.ne', ↓reduceIte, neg_mul, one_mul, Left.neg_pos_iff]
    exact ⟨fun h ↦ by nlinarith, fun hy ↦ ⟨by linarith [(abs_le.mp hrx).1], by nlinarith⟩⟩

private theorem rect_not_mem_reducedBoundary_corner {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ < b₁)
    (ha₂ : a₂ < b₂) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ reducedBoundary volume ⊤ (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hx0 : x 0 = a₁ ∨ x 0 = b₁) (hx1 : x 1 = a₂ ∨ x 1 = b₂) : False := by
  let E := EuclideanSpace ℝ (Fin 2); let R : Set E := (openRect a₁ b₁ a₂ b₂ : Set E)
  let s₀ : ℝ := if x 0 = a₁ then 1 else -1; let s₁ : ℝ := if x 1 = a₂ then 1 else -1
  have hs0 : s₀ * s₀ = 1 := by dsimp [s₀]; split_ifs <;> norm_num
  have hs1 : s₁ * s₁ = 1 := by dsimp [s₁]; split_ifs <;> norm_num
  let F : Set E := {y | 0 < s₀ * y 0 ∧ 0 < s₁ * y 1}; let ν := outerNormal volume ⊤ R x
  have hae := rect_blowup_ae_eq hx (F := F) ((isOpen_lt continuous_const (continuous_const.mul
    (PiLp.continuous_apply 2 _ 0))).inter (isOpen_lt continuous_const (continuous_const.mul
    (PiLp.continuous_apply 2 _ 1)))) fun M hM ↦ by
    filter_upwards [Ioo_mem_nhdsGT (div_pos (lt_min (sub_pos.mpr ha₁) (sub_pos.mpr ha₂))
      (by positivity : 0 < 2 * M))] with r ⟨hr0, hrδ⟩ y hyM
    have hD : r * (2 * M) < min (b₁ - a₁) (b₂ - a₂) := (lt_div_iff₀ (by positivity)).mp hrδ
    have hy0 : |y 0| ≤ M := by
      simpa using (PiLp.norm_apply_le y 0).trans (mem_closedBall_zero_iff.mp hyM)
    have hy1 : |y 1| ≤ M := by
      simpa using (PiLp.norm_apply_le y 1).trans (mem_closedBall_zero_iff.mp hyM)
    have h0 := rect_coord_blowup_iff ha₁ hr0 (by linarith [min_le_left (b₁ - a₁) (b₂ - a₂)]) hy0 hx0
    have h1 := rect_coord_blowup_iff ha₂ hr0 (by linarith [min_le_right (b₁ - a₁) (b₂ - a₂)])
      hy1 hx1
    dsimp only [R, F]; rw [SetLike.mem_coe, mem_openRect_iff, mem_ofPred_eq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; dsimp only [s₀, s₁]
    exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨h0.mp ⟨a, b⟩, h1.mp ⟨c, d⟩⟩,
      fun ⟨p, q⟩ ↦ ⟨(h0.mpr p).1, (h0.mpr p).2, (h1.mpr q).1, (h1.mpr q).2⟩⟩
  let Q : Set E := {y | 0 < s₀ * y 0 ∧ s₁ * y 1 < 0}
  have hQ : IsOpen Q := (isOpen_lt continuous_const (continuous_const.mul (PiLp.continuous_apply 2 _
    0))).inter (isOpen_lt (continuous_const.mul (PiLp.continuous_apply 2 _ 1)) continuous_const)
  have hae' : ∀ᵐ y ∂volume, (y ∈ F ↔ ⟪y, ν⟫_ℝ < 0) :=
    hae.mono fun _ hy ↦ by simpa [ν, R] using hy
  have hzero_on : ∀ z ∈ Q, ⟪z, ν⟫_ℝ = 0 := fun z hzQ ↦ le_antisymm
    (not_lt.mp fun hgt ↦ (((hQ.preimage continuous_neg).inter (isOpen_lt (continuous_id.inner
      (continuous_const : Continuous fun _ : E ↦ ν)) continuous_const)).measure_pos volume
      ⟨-z, by simpa, by simpa only [mem_ofPred_eq, id_eq, inner_neg_left, neg_lt_zero] using
        hgt⟩).ne' (measure_mono_null
      (show (fun y ↦ -y) ⁻¹' Q ∩ {y | ⟪y, ν⟫_ℝ < 0} ⊆ {y | y ∈ F ↔ ⟪y, ν⟫_ℝ < 0}ᶜ from
        fun w ⟨hyQ, hyH⟩ heq ↦ by
          simp only [Q, mem_preimage, mem_ofPred_eq] at hyQ
          have hy0 : 0 < s₀ * w 0 := (heq.mpr hyH).1
          rw [PiLp.neg_apply, mul_neg] at hyQ; linarith [hyQ.1]) (ae_iff.mp hae')))
    (not_lt.mp fun hlt ↦ ((hQ.inter (isOpen_lt (continuous_id.inner
      (continuous_const : Continuous fun _ : E ↦ ν)) continuous_const)).measure_pos volume
      ⟨z, hzQ, hlt⟩).ne' (measure_mono_null
      (show Q ∩ {y | ⟪y, ν⟫_ℝ < 0} ⊆ {y | y ∈ F ↔ ⟪y, ν⟫_ℝ < 0}ᶜ from fun _ ⟨hyQ, hyH⟩ heq ↦ by
        linarith [(heq.mpr hyH).2, hyQ.2]) (ae_iff.mp hae')))
  have h1' := hzero_on (WithLp.toLp 2 ![s₀, -s₁]) ⟨by simp [hs0], by simp [hs1]⟩
  have h2' := hzero_on (WithLp.toLp 2 ![2 * s₀, -s₁])
    ⟨by change 0 < s₀ * (2 * s₀); nlinarith [hs0], by simp [hs1]⟩
  rw [PiLp.inner_apply, Fin.sum_univ_two] at h1' h2'
  change ν 0 * s₀ + ν 1 * (-s₁) = 0 at h1'; change ν 0 * (2 * s₀) + ν 1 * (-s₁) = 0 at h2'
  have hsq : ‖ν‖ ^ 2 = 0 := by
    have h0 : s₀ * ν 0 = 0 := (by linarith); have h1 : s₁ * ν 1 = 0 := by linarith
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      show ν 0 = 0 by rw [← one_mul (ν 0), ← hs0, mul_assoc, h0, mul_zero],
      show ν 1 = 0 by rw [← one_mul (ν 1), ← hs1, mul_assoc, h1, mul_zero]]; norm_num
  rw [norm_outerNormal hx] at hsq; norm_num at hsq

private theorem rect_reducedBoundary_subset_edges {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ < b₁)
    (ha₂ : a₂ < b₂) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ reducedBoundary volume ⊤ (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2)))) :
    x ∈ rectBottomEdge a₁ b₁ a₂ ∨ x ∈ rectTopEdge a₁ b₁ b₂ ∨
      x ∈ rectLeftEdge a₁ a₂ b₂ ∨ x ∈ rectRightEdge b₁ a₂ b₂ := by
  have hxfr := reducedBoundary_subset_frontier hx; rw [frontier_openRect_eq ha₁ ha₂] at hxfr
  rcases hxfr with ⟨⟨hx0L, hx0R, hx1L, hx1R⟩, hbd⟩
  have hne := fun h0 h1 ↦ rect_not_mem_reducedBoundary_corner ha₁ ha₂ hx h0 h1
  rcases hbd with h | h | h | h <;> [exact .inr (.inr (.inl ⟨h, lt_of_le_of_ne hx1L fun e ↦ hne
    (.inl h) (.inl e.symm), lt_of_le_of_ne hx1R fun e ↦ hne (.inl h) (.inr e)⟩)); exact .inr (.inr
    (.inr ⟨h, lt_of_le_of_ne hx1L fun e ↦ hne (.inr h) (.inl e.symm), lt_of_le_of_ne hx1R fun e ↦
    hne (.inr h) (.inr e)⟩)); exact .inl ⟨lt_of_le_of_ne hx0L fun e ↦ hne (.inl e.symm) (.inl h),
    lt_of_le_of_ne hx0R fun e ↦ hne (.inr e) (.inl h), h⟩; exact .inr (.inl ⟨lt_of_le_of_ne hx0L
    fun e ↦ hne (.inl e.symm) (.inr h), lt_of_le_of_ne hx0R fun e ↦ hne (.inr e) (.inr h), h⟩)]

private theorem rect_horizEdge_zero_and_cont {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf1 : ∀ y, (∇ f y) 1 = 0) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ reducedBoundary volume ⊤ (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))))
    (hx0 : a₁ < x 0 ∧ x 0 < b₁) (hx1 : x 1 = a₂ ∨ x 1 = b₂) :
    ⟪∇ f x, outerNormal volume ⊤
      (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) x⟫_ℝ = 0 ∧
    ContinuousWithinAt (fun y ↦ ⟪∇ f y, outerNormal volume ⊤
      (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) y⟫_ℝ)
      (reducedBoundary volume ⊤ (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2)))) x := by
  let E := EuclideanSpace ℝ (Fin 2); let R : Set E := (openRect a₁ b₁ a₂ b₂ : Set E)
  have hν0 : ∀ y ∈ reducedBoundary volume ⊤ R, a₁ < y 0 ∧ y 0 < b₁ → y 1 = a₂ ∨ y 1 = b₂ →
      (outerNormal volume ⊤ R y) 0 = 0 := fun y hy hy0 hy1 ↦ by
    let s₁ : ℝ := if y 1 = a₂ then 1 else -1; let u : E := WithLp.toLp 2 ![0, -s₁]
    have hs1 : s₁ * s₁ = 1 := by dsimp [s₁]; split_ifs <;> norm_num
    have hae := rect_blowup_ae_eq hy (F := {z : E | ⟪z, u⟫_ℝ < 0})
      (isOpen_lt (continuous_id.inner (continuous_const : Continuous fun _ : E ↦ u))
        continuous_const) fun M hM ↦ by
      filter_upwards [Ioo_mem_nhdsGT (div_pos (lt_min (lt_min (sub_pos.mpr hy0.1)
        (sub_pos.mpr hy0.2)) (sub_pos.mpr ha₂)) (by positivity : 0 < 2 * M))] with r ⟨hr0,
          hrδ⟩ z hzM
      have hD : r * (2 * M) < min (min (y 0 - a₁) (b₁ - y 0)) (b₂ - a₂) :=
        (lt_div_iff₀ (by positivity)).mp hrδ
      have hz0 : |z 0| ≤ M := by
        simpa using (PiLp.norm_apply_le z 0).trans (mem_closedBall_zero_iff.mp hzM)
      have hz1 : |z 1| ≤ M := by
        simpa using (PiLp.norm_apply_le z 1).trans (mem_closedBall_zero_iff.mp hzM)
      have hrz0 : |r * z 0| ≤ r * M := by
        rw [abs_mul, abs_of_pos hr0]; exact mul_le_mul_of_nonneg_left hz0 hr0.le
      have h1 := rect_coord_blowup_iff ha₂ hr0
        (by linarith [min_le_right (min (y 0 - a₁) (b₁ - y 0)) (b₂ - a₂)]) hz1 hy1
      have h2 : (z ∈ ({z : E | ⟪z, u⟫_ℝ < 0} : Set E)) ↔ 0 < s₁ * z 1 := by
        rw [mem_ofPred_eq, PiLp.inner_apply, Fin.sum_univ_two]; simp [u]
      dsimp only [R]; rw [SetLike.mem_coe, mem_openRect_iff]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [h2]; dsimp only [s₁]
      exact ⟨fun h ↦ h1.mp h.2.2, fun h ↦ ⟨
        by linarith [(abs_le.mp hrz0).1, hD.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
          mul_pos hr0 hM],
        by linarith [(abs_le.mp hrz0).2, hD.trans_le ((min_le_left _ _).trans (min_le_right _ _)),
          mul_pos hr0 hM], h1.mpr h⟩⟩
    by_contra hne; let ν := outerNormal volume ⊤ R y
    let w : E := WithLp.toLp 2 ![(1 - s₁ * ν 1) / ν 0, s₁]
    have hwu : ⟪w, u⟫_ℝ < 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      change 0 * ((1 - s₁ * ν 1) / ν 0) + (-s₁) * s₁ < 0; nlinarith [hs1]
    have hwν : 0 < ⟪w, ν⟫_ℝ := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      change 0 < ν 0 * ((1 - s₁ * ν 1) / ν 0) + ν 1 * s₁; rw [mul_div_cancel₀ _ hne]; linarith
    exact ((isOpen_lt (continuous_id.inner (continuous_const : Continuous fun _ : E ↦ u))
      continuous_const).inter (isOpen_lt continuous_const (continuous_id.inner
      (continuous_const : Continuous fun _ : E ↦ ν))) |>.measure_pos volume ⟨w, hwu, hwν⟩).ne'
      (measure_mono_null (show {z : E | ⟪z, u⟫_ℝ < 0} ∩ {z | 0 < ⟪z, ν⟫_ℝ} ⊆
        {z | (⟪z, u⟫_ℝ < 0) ↔ ⟪z, ν⟫_ℝ < 0}ᶜ from fun _ ⟨h1, h2⟩ heq ↦
          not_lt.mpr h2.le (heq.mp h1)) (ae_iff.mp (hae.mono fun _ hz ↦ hz)))
  let U : Opens E := openRect a₁ b₁ (if x 1 = a₂ then a₂ - 1 else (a₂ + b₂) / 2)
    (if x 1 = a₂ then (a₂ + b₂) / 2 else b₂ + 1)
  have hxU : x ∈ U := ⟨hx0.1, hx0.2, by
    rcases hx1 with h | h <;> [simp only [h, ↓reduceIte]; simp only [h, ha₂.ne', ↓reduceIte]]
    all_goals exact ⟨by linarith, by linarith⟩⟩
  have hzero : ∀ y ∈ reducedBoundary volume ⊤ R ∩ U, ⟪∇ f y, outerNormal volume ⊤ R y⟫_ℝ = 0 :=
    fun y ⟨hyrb, hyU⟩ ↦ by
    have hyfr := reducedBoundary_subset_frontier hyrb; rw [frontier_openRect_eq ha₁ ha₂] at hyfr
    rw [PiLp.inner_apply, Fin.sum_univ_two, hν0 y hyrb ⟨hyU.1, hyU.2.1⟩ (by rcases hyfr.2 with
      h | h | h | h <;> [linarith [hyU.1, h]; linarith [hyU.2.1, h]; exact .inl h; exact .inr h]),
      hf1 y]; simp
  exact ⟨hzero x ⟨hx, hxU⟩, (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
    (eventually_nhdsWithin_iff.mpr (eventually_of_mem (U.isOpen.mem_nhds hxU)
      fun y hyU hyrb ↦ hzero y ⟨hyrb, hyU⟩)) (hzero x ⟨hx, hxU⟩)⟩

private theorem perimeter_openRect_lt_top {a₁ b₁ a₂ b₂ : ℝ} :
    perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
      (openRect a₁ b₁ a₂ b₂ : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ :=
  (convex_openRect a₁ b₁ a₂ b₂).perimeter_lt_top (isBounded_openRect a₁ b₁ a₂ b₂)

/-- Non-zero, strictly positive 2D mixed Dirichlet–Neumann classical elliptic interface witness
on `Ω = (-1, 1) × (0, 1)`, `ΩPlus = (0, 1) × (0, 1)`, `ΩMinus = (-1, 0) × (0, 1)`,
`ΓD = {-1} × [0, 1]`, with `d₀ = 1 / 2 ≠ 1`, positive Dirichlet/Neumann measures, separated
boundary closures, continuous interface flux jump along the reduced boundary, strictly positive
subdomain representatives with nonzero interface gradients, and `(i) ↔ (ii) ↔ (iii)`. -/
theorem exists_pos_isClassicalInterfaceSolution_with_neumann :
    let E := EuclideanSpace ℝ (Fin 2)
    let Ω : Opens E :=
      ⟨{x | (-1 : ℝ) < x 0 ∧ x 0 < 1 ∧ (0 : ℝ) < x 1 ∧ x 1 < 1},
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (0 : Fin 2))).inter <|
          (isOpen_lt (PiLp.continuous_apply 2 _ (0 : Fin 2)) continuous_const).inter <|
            (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (1 : Fin 2))).inter
              (isOpen_lt (PiLp.continuous_apply 2 _ (1 : Fin 2)) continuous_const)⟩
    let ΩPlus : Opens E :=
      ⟨{x | (0 : ℝ) < x 0 ∧ x 0 < 1 ∧ (0 : ℝ) < x 1 ∧ x 1 < 1},
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (0 : Fin 2))).inter <|
          (isOpen_lt (PiLp.continuous_apply 2 _ (0 : Fin 2)) continuous_const).inter <|
            (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (1 : Fin 2))).inter
              (isOpen_lt (PiLp.continuous_apply 2 _ (1 : Fin 2)) continuous_const)⟩
    let ΩMinus : Opens E :=
      ⟨{x | (-1 : ℝ) < x 0 ∧ x 0 < 0 ∧ (0 : ℝ) < x 1 ∧ x 1 < 1},
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (0 : Fin 2))).inter <|
          (isOpen_lt (PiLp.continuous_apply 2 _ (0 : Fin 2)) continuous_const).inter <|
            (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (1 : Fin 2))).inter
              (isOpen_lt (PiLp.continuous_apply 2 _ (1 : Fin 2)) continuous_const)⟩
    let ΓD : Set E := {x | x 0 = -1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
    let d₀ : ℝ := 1 / 2
    ∃ (hΩ : IsBoundedLipschitzDomain (Ω : Set E)) (c₀ c : W1p volume Ω 2) (gPlus gMinus : E → ℝ),
      d₀ ≠ 1 ∧ 0 < PDE.euclideanSurfaceMeasure (Ω : Set E) ΓD ∧
      0 < PDE.euclideanSurfaceMeasure (Ω : Set E) (frontier (Ω : Set E) \ ΓD) ∧
      0 < PDE.euclideanSurfaceMeasure (Ω : Set E)
        {x ∈ ΓD | 0 < partialBoundaryTraceL (by decide : 0 < 2) hΩ ΓD c₀ x} ∧
      (∀ x ∈ reducedBoundary volume Ω (ΩPlus : Set E), ContinuousWithinAt (fun y ↦
        interfaceFluxJump d₀ gPlus gMinus (outerNormal volume Ω (ΩPlus : Set E) y) y)
        (reducedBoundary volume Ω (ΩPlus : Set E)) x) ∧
      (reducedBoundary volume ⊤ (ΩPlus : Set E) ∩ (frontier (Ω : Set E) \ ΓD) ⊆
        (closure (frontier (ΩPlus : Set E) ∩ (Ω : Set E)) ∪
          closure (ΩMinus : Set E) ∪ closure ΓD)ᶜ) ∧
      (reducedBoundary volume ⊤ (ΩMinus : Set E) ∩ (frontier (Ω : Set E) \ ΓD) ⊆
        (closure (frontier (ΩMinus : Set E) ∩ (Ω : Set E)) ∪
          closure (ΩPlus : Set E) ∪ closure ΓD)ᶜ) ∧
      IsClassicalInterfaceSolution (by decide : 0 < 2) ΩPlus ΩMinus hΩ d₀ ΓD c₀ c gPlus gMinus ∧
      IsSteadyWeakSolution (by decide : 0 < 2) hΩ d₀ (ΩPlus : Set E) ΓD c₀ c ∧
      IsSteadyMinimizer (by decide : 0 < 2) hΩ d₀ (ΩPlus : Set E) ΓD c₀ c ∧
      ((IsSteadyMinimizer (by decide : 0 < 2) hΩ d₀ (ΩPlus : Set E) ΓD c₀ c ↔
          IsSteadyWeakSolution (by decide : 0 < 2) hΩ d₀ (ΩPlus : Set E) ΓD c₀ c) ∧
        (IsSteadyWeakSolution (by decide : 0 < 2) hΩ d₀ (ΩPlus : Set E) ΓD c₀ c ↔
          IsClassicalInterfaceSolution (by decide : 0 < 2) ΩPlus ΩMinus hΩ d₀ ΓD c₀ c
            gPlus gMinus)) ∧
      (∀ x ∈ ΩPlus, 0 < gPlus x) ∧ (∀ x ∈ ΩMinus, 0 < gMinus x) ∧
      (∀ x ∈ reducedBoundary volume Ω (ΩPlus : Set E), ∇ gPlus x ≠ 0 ∧ ∇ gMinus x ≠ 0) := by
  let E := EuclideanSpace ℝ (Fin 2); let Ω : Opens E := openRect (-1) 1 0 1
  let ΩPlus : Opens E := openRect 0 1 0 1; let ΩMinus : Opens E := openRect (-1) 0 0 1
  let ΓD : Set E := {x | x 0 = -1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}; let d₀ : ℝ := 1 / 2
  have hΩ : IsBoundedLipschitzDomain (Ω : Set E) := isBoundedLipschitzDomain_openRect (-1) 1 0 1
  have hΓD_closed : IsClosed ΓD := (isClosed_eq (PiLp.continuous_apply 2 _ 0)
    continuous_const).inter ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)).inter
    (isClosed_le (PiLp.continuous_apply 2 _ 1) continuous_const))
  let c1D := verticalSteadySol 1 (1 / 2) 2 1; let φ₁ : ℝ → ℝ := derivWithin c1D (Icc 0 1)
  have hφ₁_cd : ContDiffOn ℝ 1 φ₁ (Icc 0 1) := (contDiffOn_verticalSteadySol_colony zero_lt_one
    (by norm_num) (by norm_num) zero_lt_one).derivWithin (uniqueDiffOn_Icc zero_lt_one)
      (by norm_num)
  have hφ₁ : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt φ₁ (monodRate (c1D s)) s := fun s hs ↦ by
    have hd := ((hφ₁_cd.differentiableOn one_ne_zero s (Ioo_subset_Icc_self hs)).differentiableAt
      (Icc_mem_nhds hs.1 hs.2)).hasDerivAt
    rwa [(verticalSteadySol_spec zero_lt_one (by norm_num) (by norm_num)
      zero_lt_one).deriv_derivWithin_colony hs] at hd
  have hφ₂ : ContinuousOn (fun s ↦ monodRate (c1D s)) (Icc 0 1) :=
    contDiffOn_monodRate.continuousOn.comp (continuous_verticalSteadySol zero_lt_one (by norm_num)
      (by norm_num) zero_lt_one).continuousOn fun _ hs ↦ mem_Ioi.mpr (by
        linarith [verticalSteadySol_pos (a := 1) (d₀ := 1 / 2) (c₀ := 2) (h := 1) zero_lt_one
          (by norm_num) (by norm_num) zero_lt_one ⟨by linarith [hs.1], hs.2⟩])
  let cPlusExt : ℝ → ℝ := fun s ↦ if s < 0 then quadTaylor 0 (c1D 0) (φ₁ 0) (monodRate (c1D 0)) s
    else if 1 < s then quadTaylor 1 (c1D 1) (φ₁ 1) (monodRate (c1D 1)) s else c1D s
  obtain ⟨hcP_cd, hcP_eq, hcP_d1, hcP_d2⟩ := contDiff_two_piecewise (φ := c1D) (φ₁ := φ₁)
    (φ₂ := fun s ↦ monodRate (c1D s)) (fun _ hs ↦
      hasDerivAt_verticalSteadySol_colony zero_lt_one (by norm_num) (by norm_num) zero_lt_one hs)
    ((hasDerivWithinAt_verticalSteadySol_colony zero_lt_one (by norm_num) (by norm_num) zero_lt_one
      ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one))
    ((hasDerivWithinAt_verticalSteadySol_colony zero_lt_one (by norm_num) (by norm_num) zero_lt_one
      ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE zero_lt_one)) hφ₁
    (hasDerivWithinAt_Ici_of_tendsto hφ₁_cd.continuousOn hφ₁ (hφ₂.continuousWithinAt ⟨le_rfl,
      zero_le_one⟩)) (hasDerivWithinAt_Iic_of_tendsto hφ₁_cd.continuousOn hφ₁
      (hφ₂.continuousWithinAt ⟨zero_le_one, le_rfl⟩)) hφ₂
  have hcP_eq' : ∀ s ∈ Icc 0 1, cPlusExt s = c1D s := hcP_eq
  have hcP_d1' : ∀ s ∈ Icc 0 1, deriv cPlusExt s = φ₁ s := hcP_d1
  have hcP_d2' : ∀ s ∈ Icc 0 1, deriv (deriv cPlusExt) s = monodRate (c1D s) := hcP_d2
  let fMinus : ℝ → ℝ := fun s ↦ (c1D 0 - 2) * s + c1D 0
  have hfM_cd : ContDiff ℝ 2 fMinus := ((contDiff_const.mul contDiff_id).add
    contDiff_const).of_le le_top
  let gPlus : E → ℝ := fun x ↦ cPlusExt (x 0); let gMinus : E → ℝ := fun x ↦ fMinus (x 0)
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2); let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
  have hgP_cd : ContDiff ℝ 2 gPlus := hcP_cd.comp p₀.contDiff
  have hgM_cd : ContDiff ℝ 2 gMinus := hfM_cd.comp p₀.contDiff
  have hgP_grad : ∀ x : E, ∇ gPlus x = deriv cPlusExt (x 0) • e₀ := grad_comp_proj_zero hcP_cd
  have hfM_d : ∀ s, deriv fMinus s = c1D 0 - 2 := fun s ↦
    (((hasDerivAt_id' s).const_mul (c1D 0 - 2)).add_const (c1D 0)).deriv.trans (by ring)
  have hgM_grad : ∀ x : E, ∇ gMinus x = (c1D 0 - 2) • e₀ := fun x ↦ by
    rw [grad_comp_proj_zero hfM_cd x, hfM_d]
  have hgP_pos : ∀ x ∈ ΩPlus, 0 < gPlus x := fun x hx ↦ by
    dsimp [gPlus]; rw [hcP_eq' _ ⟨hx.1.le, hx.2.1.le⟩]; exact verticalSteadySol_pos zero_lt_one
      (by norm_num) (by norm_num) zero_lt_one ⟨by linarith [hx.1], hx.2.1.le⟩
  have hgM_pos : ∀ x ∈ ΩMinus, 0 < gMinus x := fun x hx ↦ by
    have hagar : c1D (x 0) = gMinus x := (verticalSteadySol_agar_eq zero_lt_one (by norm_num)
      (by norm_num) zero_lt_one hx.2.1.le).trans (by dsimp [gMinus, fMinus, c1D]; ring)
    rw [← hagar]; exact verticalSteadySol_pos zero_lt_one (by norm_num) (by norm_num) zero_lt_one
      ⟨hx.1.le, by linarith [hx.2.1]⟩
  have hgP_pde : ∀ x ∈ ΩPlus, Δ gPlus x - monodRate (gPlus x) = 0 := fun x hx ↦ by
    dsimp [gPlus]; rw [laplacian_comp_proj_zero hcP_cd x, hcP_d2' _ ⟨hx.1.le, hx.2.1.le⟩,
      hcP_eq' _ ⟨hx.1.le, hx.2.1.le⟩, sub_self]
  have hgM_pde : ∀ x ∈ ΩMinus, d₀ * Δ gMinus x = 0 := fun x _ ↦ by
    rw [laplacian_comp_proj_zero hfM_cd x, funext hfM_d, deriv_const, mul_zero]
  have hflux_zero_on : ∀ x : E, x 0 = 0 → ∇ gPlus x = ((1 / 2 : ℝ) * (c1D 0 - 2)) • e₀ ∧
      ∇ gMinus x = (c1D 0 - 2) • e₀ ∧ ∀ ν : E, interfaceFluxJump d₀ gPlus gMinus ν x = 0 :=
    fun x hx0 ↦ by
      have hgradP : ∇ gPlus x = ((1 / 2 : ℝ) * (c1D 0 - 2)) • e₀ := by
        rw [hgP_grad x, hx0, hcP_d1' 0 ⟨le_rfl, zero_le_one⟩]; dsimp [φ₁]
        rw [derivWithin_verticalSteadySol_colony_zero zero_lt_one (by norm_num) (by norm_num)
          zero_lt_one]; norm_num; rfl
      exact ⟨hgradP, hgM_grad x, fun ν ↦ by rw [interfaceFluxJump_def, hgradP, hgM_grad x,
        real_inner_smul_left, real_inner_smul_left]; dsimp [d₀]; ring⟩
  let cFun : E → ℝ := fun x ↦ (c1D 0 - 2) * min (x 0) 0 + cPlusExt (max (x 0) 0)
  have hcFun_cont : Continuous cFun := (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).min
    continuous_const)).add (hcP_cd.continuous.comp ((PiLp.continuous_apply 2 _ 0).max
    continuous_const))
  obtain ⟨MP, hMP⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (hcP_cd.continuous_deriv (by norm_num)).continuousOn
  let Knn : ℝ≥0 := ⟨max (max MP |c1D 0 - 2|) 0, le_max_right _ _⟩
  have hcP_lip1D : LipschitzOnWith Knn cPlusExt (Icc (-2) 2) := (convex_Icc (-2 : ℝ)
    2).lipschitzOnWith_of_nnNorm_deriv_le (fun s _ ↦ hcP_cd.differentiable two_ne_zero s)
    fun s hs ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact (hMP s hs).trans ((le_max_left MP
      _).trans (le_max_left _ 0))
  have hcFun_lip : LocallyLipschitzOn (Ω : Set E) cFun := fun _ hxΩ ↦ ⟨2 * Knn, (Ω : Set E),
    mem_nhdsWithin_of_mem_nhds (Ω.isOpen.mem_nhds hxΩ),
    lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ by
    have hn0 : |x 0 - y 0| ≤ dist x y := by
      rw [← Real.norm_eq_abs, dist_eq_norm, ← PiLp.sub_apply]; exact PiLp.norm_apply_le (x - y) 0
    have h1 : |(c1D 0 - 2) * (min (x 0) 0 - min (y 0) 0)| ≤ Knn * dist x y := by
      rw [abs_mul]
      exact mul_le_mul ((le_max_right MP _).trans (le_max_left _ 0))
        ((abs_min_sub_min_le_max (x 0) 0 (y 0) 0).trans (by simpa [sub_self] using hn0))
        (abs_nonneg _) Knn.coe_nonneg
    have h2 : |cPlusExt (max (x 0) 0) - cPlusExt (max (y 0) 0)| ≤ Knn * dist x y := (Real.dist_eq _
      _).symm ▸ (hcP_lip1D.dist_le_mul _ ⟨by linarith [le_max_right (x 0) 0], max_le (by linarith
      [hx.2.1]) (by norm_num)⟩ _ ⟨by linarith [le_max_right (y 0) 0], max_le (by linarith [hy.2.1])
      (by norm_num)⟩).trans (mul_le_mul_of_nonneg_left ((Real.dist_eq _ _).trans_le
      ((abs_max_sub_max_le_abs (x 0) (y 0) 0).trans hn0)) Knn.coe_nonneg)
    rw [Real.dist_eq, show cFun x - cFun y = (c1D 0 - 2) * (min (x 0) 0 - min (y 0) 0) +
      (cPlusExt (max (x 0) 0) - cPlusExt (max (y 0) 0)) from by dsimp [cFun]; ring]
    exact (abs_add_le _ _).trans (by push_cast; linarith)⟩
  let G : E → E := fun x ↦ if x 0 < 0 then ∇ gMinus x else ∇ gPlus x
  have hhyper_null : volume {x : E | x 0 = 0} = 0 := by
    let e₂ := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
    rw [show {x : E | x 0 = 0} = e₂ ⁻¹' (({0} : Set ℝ) ×ˢ univ) from by
        ext x; simp [e₂, MeasurableEquiv.finTwoArrow],
      show (⇑e₂) = (⇑MeasurableEquiv.finTwoArrow ∘ WithLp.ofLp) from rfl,
      ((volume_preserving_finTwoArrow ℝ).comp
        (PiLp.volume_preserving_ofLp (Fin 2))).measure_preimage
        ((measurableSet_singleton 0).prod .univ).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  obtain ⟨c, hc_val, hc_grad⟩ := w1p_of_locallyLipschitz_bounded hΩ hcFun_cont hcFun_lip (G := G)
    (Measurable.ite (measurableSet_lt (PiLp.continuous_apply 2 _ 0).measurable measurable_const)
      (hgM_cd.continuous_gradient two_ne_zero).measurable
      (hgP_cd.continuous_gradient two_ne_zero).measurable) ⟨Knn, fun x hx ↦ by
      by_cases hlt : x 0 < 0
      · rw [show G x = ∇ gMinus x from ite_eq_left_iff.mpr fun h ↦ absurd hlt h, hgM_grad,
          norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
        exact (le_max_right MP _).trans (le_max_left _ 0)
      · rw [show G x = ∇ gPlus x from ite_eq_right_iff.mpr fun h ↦ absurd h hlt, hgP_grad,
          norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
        exact (hMP (x 0) ⟨by linarith [hx.1], by linarith [hx.2.1]⟩).trans
          ((le_max_left MP _).trans (le_max_left _ 0))⟩ (by
      filter_upwards [compl_mem_ae_iff.mpr hhyper_null] with x hns _
      have hfd : ∀ {f : E → ℝ} {y : E}, ContDiff ℝ 2 f → HasFDerivAt f (innerSL ℝ (∇ f y)) y :=
        fun hf ↦ (hf.differentiable two_ne_zero _).hasFDerivAt.congr_fderiv
          (by ext v; simp [innerSL_apply_apply, inner_gradient_left])
      rcases lt_or_gt_of_ne (hns : x 0 ≠ 0) with hlt | hgt
      · rw [show G x = ∇ gMinus x from ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        exact (hfd hgM_cd).congr_of_eventuallyEq (eventuallyEq_of_mem ((isOpen_lt
          (PiLp.continuous_apply 2 _ 0) continuous_const).mem_nhds hlt) fun y (hy : y 0 < 0) ↦ by
            dsimp only [cFun, gMinus, fMinus]
            rw [min_eq_left hy.le, max_eq_right hy.le, hcP_eq' 0 ⟨le_rfl, zero_le_one⟩])
      · rw [show G x = ∇ gPlus x from ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le)]
        exact (hfd hgP_cd).congr_of_eventuallyEq (eventuallyEq_of_mem ((isOpen_lt continuous_const
          (PiLp.continuous_apply 2 _ 0)).mem_nhds hgt) fun y (hy : 0 < y 0) ↦ by
            dsimp only [cFun, gPlus]; rw [min_eq_right hy.le, max_eq_left hy.le]; ring))
  obtain ⟨c₀, hc₀_val, _⟩ := w1p_of_locallyLipschitz_bounded hΩ continuous_const (fun _ hx ↦ ⟨0,
    (Ω : Set E), mem_nhdsWithin_of_mem_nhds (Ω.isOpen.mem_nhds hx), LipschitzOnWith.of_dist_le_mul
    fun _ _ _ _ ↦ by simp⟩) (measurable_const : Measurable fun _ : E ↦ (0 : E))
    ⟨0, fun _ _ ↦ by simp⟩ (Eventually.of_forall fun x _ ↦ (hasFDerivAt_const (2 : ℝ)
      x).congr_fderiv (by ext v; simp))
  have hcP_eq0 : cPlusExt 0 = c1D 0 := hcP_eq' 0 ⟨le_rfl, zero_le_one⟩
  have hc_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ W1p.value c x := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hc_val, ae_restrict_of_ae
      (compl_mem_ae_iff.mpr hhyper_null)] with x hx hval (hne : x 0 ≠ 0)
    rw [hval]; rcases lt_or_gt_of_ne hne with h | h <;> [simpa [cFun, gMinus, fMinus, min_eq_left
      h.le, max_eq_right h.le, hcP_eq0] using (hgM_pos x ⟨hx.1, h, hx.2.2⟩).le; simpa [cFun,
      gPlus, min_eq_right h.le, max_eq_left h.le] using (hgP_pos x ⟨h, hx.2.1, hx.2.2⟩).le]
  let σ := PDE.euclideanSurfaceMeasure (Ω : Set E)
  let tr := partialBoundaryTraceL (by decide : 0 < 2) hΩ ΓD
  have htr_c₀ : (tr c₀ : E → ℝ) =ᵐ[σ.restrict ΓD] fun _ ↦ 2 := (partialBoundaryTraceL_ae_eq
    (by decide) hΩ ΓD c₀).trans ((frontierTraceEuclidL_ae_eq_of_continuousOn (by decide) hΩ
    continuous_const.continuousOn hc₀_val).filter_mono (ae_mono (Measure.restrict_le_self)))
  have hbc : cFun =ᵐ[σ.restrict ΓD] fun _ ↦ 2 := by
    rw [EventuallyEq, ae_restrict_iff' hΓD_closed.measurableSet]
    exact Eventually.of_forall fun x hx ↦ by simp [cFun, hx.1, hcP_eq0]
  have htr_eq : tr c = tr c₀ := Lp.ext (((partialBoundaryTraceL_ae_eq (by decide) hΩ ΓD
    c).trans ((frontierTraceEuclidL_ae_eq_of_continuousOn (by decide) hΩ hcFun_cont.continuousOn
    hc_val).filter_mono (ae_mono (Measure.restrict_le_self (μ := σ) (s := ΓD))))).trans
    (hbc.trans htr_c₀.symm))
  have hsubP : ΩPlus ≤ Ω := fun _ hx ↦ ⟨by linarith [hx.1], hx.2.1, hx.2.2⟩
  have hsubM : ΩMinus ≤ Ω := fun _ hx ↦ ⟨hx.1, by linarith [hx.2.1], hx.2.2⟩
  have hdisj : Disjoint (ΩPlus : Set E) ΩMinus :=
    disjoint_left.mpr fun _ hxP hxM ↦ by linarith [hxP.1, hxM.2.1]
  have hnull : volume ((Ω : Set E) \ (↑ΩPlus ∪ ↑ΩMinus)) = 0 := measure_mono_null (fun x ⟨hΩ, hn⟩ ↦
    by by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;>
      [exact hn (.inr ⟨hΩ.1, h, hΩ.2.2⟩); exact hn (.inl ⟨h, hΩ.2.1, hΩ.2.2⟩)]) hhyper_null
  have hvalP : W1p.value c =ᵐ[volume.restrict (ΩPlus : Set E)] gPlus := by
    filter_upwards [ae_restrict_mem ΩPlus.isOpen.measurableSet,
      ae_restrict_of_ae_restrict_of_subset hsubP hc_val] with x hx hv
    simp [hv, cFun, gPlus, min_eq_right hx.1.le, max_eq_left hx.1.le]
  have hgradP : W1p.gradient c =ᵐ[volume.restrict (ΩPlus : Set E)] ∇ gPlus := by
    filter_upwards [ae_restrict_mem ΩPlus.isOpen.measurableSet,
      ae_restrict_of_ae_restrict_of_subset hsubP hc_grad] with x hx hg
    rw [hg]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx.1.le)
  have hvalM : W1p.value c =ᵐ[volume.restrict (ΩMinus : Set E)] gMinus := by
    filter_upwards [ae_restrict_mem ΩMinus.isOpen.measurableSet,
      ae_restrict_of_ae_restrict_of_subset hsubM hc_val] with x hx hv
    simp [hv, cFun, gMinus, fMinus, min_eq_left hx.2.1.le, max_eq_right hx.2.1.le, hcP_eq0]
  have hgradM : W1p.gradient c =ᵐ[volume.restrict (ΩMinus : Set E)] ∇ gMinus := by
    filter_upwards [ae_restrict_mem ΩMinus.isOpen.measurableSet,
      ae_restrict_of_ae_restrict_of_subset hsubM hc_grad] with x hx hg
    rw [hg]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx.2.1 h
  have hrb_x0 : ∀ x ∈ reducedBoundary volume Ω (ΩPlus : Set E), x 0 = 0 := fun x hx ↦ by
    have hΩm := reducedBoundary_subset hx; rw [SetLike.mem_coe, mem_openRect_iff] at hΩm
    have hfr := reducedBoundary_subset_frontier hx
    rw [frontier_openRect_eq zero_lt_one zero_lt_one] at hfr
    rcases hfr.2 with h | h | h | h <;> first | exact h | linarith [hΩm.2.1, hΩm.2.2.1, hΩm.2.2.2,
      h]
  have hiface_rb : ∀ x ∈ reducedBoundary volume Ω (ΩPlus : Set E),
      interfaceFluxJump d₀ gPlus gMinus (outerNormal volume Ω (ΩPlus : Set E) x) x = 0 :=
    fun x hx ↦ (hflux_zero_on x (hrb_x0 x hx)).2.2 _
  have hcontFlux : ∀ x ∈ reducedBoundary volume Ω (ΩPlus : Set E), ContinuousWithinAt (fun y ↦
      interfaceFluxJump d₀ gPlus gMinus (outerNormal volume Ω (ΩPlus : Set E) y) y)
      (reducedBoundary volume Ω (ΩPlus : Set E)) x := fun x hx ↦
    (continuousWithinAt_const (b := (0 : ℝ))).congr (fun y hy ↦ hiface_rb y hy) (hiface_rb x hx)
  have hsepP_mem : ∀ x ∈ reducedBoundary volume ⊤ (ΩPlus : Set E) ∩ (frontier (Ω : Set E) \ ΓD),
      x ∈ rectBottomEdge 0 1 0 ∪ rectTopEdge 0 1 1 ∪ rectRightEdge 1 0 1 :=
    fun x ⟨hrb, hfr, _⟩ ↦ by
      rcases rect_reducedBoundary_subset_edges zero_lt_one zero_lt_one hrb with h | h | h | h <;>
        [exact .inl (.inl h); exact .inl (.inr h);
         (rw [frontier_openRect_eq (by norm_num) zero_lt_one] at hfr;
          rcases hfr.2 with e | e | e | e <;> linarith [h.1, h.2.1, h.2.2, e]); exact .inr h]
  have hsepM_mem : ∀ x ∈ reducedBoundary volume ⊤ (ΩMinus : Set E) ∩ (frontier (Ω : Set E) \ ΓD),
      x ∈ rectBottomEdge (-1) 0 0 ∪ rectTopEdge (-1) 0 1 := fun x ⟨hrb, hfr, hxD⟩ ↦ by
    rcases rect_reducedBoundary_subset_edges (by norm_num) zero_lt_one hrb with h | h | h | h <;>
      [exact .inl h; exact .inr h; exact absurd ⟨h.1, h.2.1.le, h.2.2.le⟩ hxD;
       (rw [frontier_openRect_eq (by norm_num) zero_lt_one] at hfr;
        rcases hfr.2 with e | e | e | e <;> linarith [h.1, h.2.1, h.2.2, e])]
  have hsep_aux (S T : Opens E) (hfr0 : ∀ y ∈ frontier (S : Set E) ∩ (Ω : Set E), y 0 = 0) {x : E}
      (hx : x ∈ frontier (Ω : Set E) \ ΓD) (hx0 : x 0 ≠ 0) (hxT : x ∉ closure (T : Set E)) :
      x ∉ closure (frontier (S : Set E) ∩ (Ω : Set E)) ∪ closure (T : Set E) ∪ closure ΓD := by
    rintro ((h1 | h2) | h3) <;> [exact hx0 (closure_minimal (fun y hy ↦ hfr0 y hy) (isClosed_eq
      (PiLp.continuous_apply 2 _ 0) continuous_const) h1); exact hxT h2;
      exact hx.2 (hΓD_closed.closure_eq ▸ h3)]
  have hsepP : reducedBoundary volume ⊤ (ΩPlus : Set E) ∩ (frontier (Ω : Set E) \ ΓD) ⊆
      (closure (frontier (ΩPlus : Set E) ∩ (Ω : Set E)) ∪ closure (ΩMinus : Set E) ∪
        closure ΓD)ᶜ := fun x hx ↦ hsep_aux ΩPlus ΩMinus (fun y ⟨hyP, hyΩ⟩ ↦ by
      rw [frontier_openRect_eq zero_lt_one zero_lt_one] at hyP; rcases hyP.2 with h | h | h | h <;>
        first | exact h | linarith [hyΩ.2.1, hyΩ.2.2.1, hyΩ.2.2.2, h]) hx.2
    (by rcases hsepP_mem x hx with (h | h) | h <;> linarith [h.1]) (by
      rw [closure_openRect_eq (by norm_num) zero_lt_one]; intro h
      rcases hsepP_mem x hx with (k | k) | k <;> linarith [h.2.1, k.1])
  have hsepM : reducedBoundary volume ⊤ (ΩMinus : Set E) ∩ (frontier (Ω : Set E) \ ΓD) ⊆
      (closure (frontier (ΩMinus : Set E) ∩ (Ω : Set E)) ∪ closure (ΩPlus : Set E) ∪
        closure ΓD)ᶜ := fun x hx ↦ hsep_aux ΩMinus ΩPlus (fun y ⟨hyM, hyΩ⟩ ↦ by
      rw [frontier_openRect_eq (by norm_num) zero_lt_one] at hyM; rcases hyM.2 with h | h | h | h
        <;> first | exact h | linarith [hyΩ.1, hyΩ.2.2.1, hyΩ.2.2.2, h])
    hx.2 (by rcases hsepM_mem x hx with h | h <;> linarith [h.2.1]) (by
      rw [closure_openRect_eq zero_lt_one zero_lt_one]; intro h
      rcases hsepM_mem x hx with k | k <;> linarith [h.1, k.2.1])
  have hgP_right : ∀ y : E, y 0 = 1 → ∇ gPlus y = 0 := fun y hy1 ↦ by
    rw [hgP_grad y, hy1, hcP_d1' 1 ⟨zero_le_one, le_rfl⟩]; dsimp only [φ₁, c1D]
    rw [derivWithin_verticalSteadySol_at_height zero_lt_one (by norm_num) (by norm_num)
      zero_lt_one, zero_smul]
  have he₀1 : e₀ 1 = 0 := by simp [e₀]
  have h1_zero (r : ℝ) : (r • e₀) 1 = 0 := by rw [PiLp.smul_apply, he₀1, smul_eq_mul, mul_zero]
  have hneuP : ∀ x ∈ reducedBoundary volume ⊤ (ΩPlus : Set E) ∩ (frontier (Ω : Set E) \ ΓD),
      ⟪∇ gPlus x, outerNormal volume ⊤ (ΩPlus : Set E) x⟫_ℝ = 0 ∧ ContinuousWithinAt (fun y ↦
        ⟪∇ gPlus y, outerNormal volume ⊤ (ΩPlus : Set E) y⟫_ℝ)
        (reducedBoundary volume ⊤ (ΩPlus : Set E)) x := fun x hx ↦ by
    have h1P : ∀ y, (∇ gPlus y) 1 = 0 := fun y ↦ by rw [hgP_grad y]; exact h1_zero _
    rcases hsepP_mem x hx with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | h
    · exact rect_horizEdge_zero_and_cont zero_lt_one zero_lt_one gPlus h1P hx.1 ⟨h1, h2⟩ (.inl h3)
    · exact rect_horizEdge_zero_and_cont zero_lt_one zero_lt_one gPlus h1P hx.1 ⟨h1, h2⟩ (.inr h3)
    · exact ⟨by rw [hgP_right x h.1, inner_zero_left], (continuousWithinAt_const (b :=
          (0 : ℝ))).congr_of_eventuallyEq (eventually_nhdsWithin_iff.mpr (eventually_of_mem
          ((openRect (1 / 2) 2 0 1).isOpen.mem_nhds ⟨by linarith [h.1], by linarith [h.1], h.2.1,
            h.2.2⟩) fun y hy hr ↦ by
            have hfr := reducedBoundary_subset_frontier hr
            rw [frontier_openRect_eq zero_lt_one zero_lt_one] at hfr; dsimp only
            rw [hgP_right y (by rcases hfr.2 with e | e | e | e <;> first | exact e |
              linarith [hy.1, hy.2.1, hy.2.2.1, hy.2.2.2, e]), inner_zero_left]))
          (by rw [hgP_right x h.1, inner_zero_left])⟩
  have hneuM : ∀ x ∈ reducedBoundary volume ⊤ (ΩMinus : Set E) ∩ (frontier (Ω : Set E) \ ΓD),
      ⟪∇ gMinus x, outerNormal volume ⊤ (ΩMinus : Set E) x⟫_ℝ = 0 ∧ ContinuousWithinAt (fun y ↦
        ⟪∇ gMinus y, outerNormal volume ⊤ (ΩMinus : Set E) y⟫_ℝ)
        (reducedBoundary volume ⊤ (ΩMinus : Set E)) x := fun x hx ↦ by
    have h1M : ∀ y, (∇ gMinus y) 1 = 0 := fun y ↦ by rw [hgM_grad y]; exact h1_zero _
    rcases hsepM_mem x hx with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      exact rect_horizEdge_zero_and_cont (by norm_num) zero_lt_one gMinus h1M hx.1 ⟨h1, h2⟩
        (by first | exact .inl h3 | exact .inr h3)
  have hcl : IsClassicalInterfaceSolution (by decide : 0 < 2) ΩPlus ΩMinus hΩ d₀ ΓD c₀ c
      gPlus gMinus := (isClassicalInterfaceSolution_iff (by decide) ΩPlus ΩMinus hΩ d₀ ΓD c₀ c
        gPlus gMinus).mpr ⟨(mem_admissibleConc_iff (by decide) hΩ ΓD c₀ c).mpr ⟨hc_nonneg, htr_eq⟩,
        hgP_cd, hgM_cd, hvalP, hgradP, hvalM, hgradM, hgP_pde, hgM_pde, hiface_rb,
        fun x hx ↦ (hneuP x hx).1, fun x hx ↦ by rw [(hneuM x hx).1, mul_zero]⟩
  have hiff := isClassicalInterfaceSolution_iff_of_contDiff (by decide : 0 < 2) hΩ hsubP hsubM
    hdisj hnull perimeter_openRect_lt_top perimeter_openRect_lt_top (by norm_num : (0 : ℝ) ≤ d₀)
    hΓD_closed.measurableSet hgP_cd hgM_cd hvalP hgradP hvalM hgradM hcontFlux hsepP hsepM
    (fun x hx ↦ (hneuP x hx).2) (fun x hx ↦ (hneuM x hx).2) (c₀ := c₀) (c := c)
  have hΓD_meas_pos : 0 < σ ΓD := (euclideanSurfaceMeasure_rectLeftEdge_pos (a₁ := -1) (b₁ := 1)
    (a₂ := 0) (b₂ := 1) (by norm_num) zero_lt_one).trans_le (measure_mono fun _ h ↦ ⟨h.1,
    h.2.1.le, h.2.2.le⟩)
  exact ⟨hΩ, c₀, c, gPlus, gMinus, by norm_num, hΓD_meas_pos,
    (euclideanSurfaceMeasure_rectRightEdge_pos (a₁ := -1) (b₁ := 1) (a₂ := 0) (b₂ := 1)
      (by norm_num) zero_lt_one).trans_le (measure_mono fun _ h ↦ ⟨rectRightEdge_subset_frontier
      (by norm_num) zero_lt_one h, fun d ↦ by linarith [h.1, d.1]⟩),
    trace_pos_measure_of_ae_const hΩ hΓD_closed.measurableSet hΓD_meas_pos c₀ continuous_const
      hc₀_val (v := 2) (by norm_num) (fun _ _ ↦ rfl), hcontFlux, hsepP, hsepM, hcl,
    hiff.2.mpr hcl, hiff.1.mpr (hiff.2.mpr hcl), hiff, hgP_pos, hgM_pos, fun x hx ↦ by
      obtain ⟨hgP_x, hgM_x, _⟩ := hflux_zero_on x (hrb_x0 x hx)
      have hlt : c1D 0 - 2 < 0 := by linarith [(verticalSteadySol_bounds (a := 1) (d₀ := 1 / 2)
        (c₀ := 2) (h := 1) zero_lt_one (by norm_num) (by norm_num) zero_lt_one).2.2]
      have he₀ : e₀ ≠ 0 := fun h ↦ by have h0 := congrArg (fun v : E ↦ v 0) h; simp [e₀] at h0
      rw [hgP_x, hgM_x]; exact ⟨smul_ne_zero (by linarith) he₀, smul_ne_zero hlt.ne he₀⟩⟩

end Mixed2DWitness

end Papers.arxiv_2608_22640
